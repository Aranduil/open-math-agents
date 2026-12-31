import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
private theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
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


private def edgeBit (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private lemma edgeBit_symm (w i j : Nat) : edgeBit w i j = edgeBit w j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (i != j) = true := bne_iff_ne.mpr hij
    have h2 : (j != i) = true := bne_iff_ne.mpr (Ne.symm hij)
    simp only [edgeBit, h1, h2, Nat.max_comm, Nat.min_comm]

private lemma edgeBit_self (w i : Nat) : edgeBit w i i = false := by
  simp [edgeBit]

private def m8Word : Nat := 206327905
private def aWord : Nat := 1714691

private def ev (u v : Nat) : Nat :=
  let a := min u v; let b := max u v
  if a == 1 && 2 ≤ b && b < 10 then b - 2
  else if 1 ≤ a && a < 10 && 10 ≤ b && b < 24 then 8 + (a - 1) * 14 + (b - 10)
  else 134 + (a - 10) * 7 + (b - 17)

private lemma ev_comm (u v : Nat) : ev u v = ev v u := by
  unfold ev; rw [Nat.min_comm u v, Nat.max_comm u v]

private lemma ev_lt_183 {u v : Nat} (huv : u < v) (hv : v < 24)
    (hfree : ¬ u = 0 ∧ ¬ (2 ≤ u ∧ v < 10) ∧ ¬ (10 ≤ u ∧ v < 17) ∧ ¬ (17 ≤ u)) :
    ev u v < 183 := by
  unfold ev
  rw [min_eq_left huv.le, max_eq_right huv.le]
  dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> omega

private def isFixed (bw u v : Nat) : Option Bool :=
  let a := min u v; let b := max u v
  if a == 0 then
    if b == 1 then some true else if b < 10 then some false else if b < 17 then some true else some false
  else if 2 ≤ a && a < 10 && b < 10 then some (edgeBit m8Word (a - 2) (b - 2))
  else if 10 ≤ a && a < 17 && b < 17 then some (edgeBit aWord (a - 10) (b - 10))
  else if 17 ≤ a && a < 24 && b < 24 then some (edgeBit bw (a - 17) (b - 17))
  else none

private lemma isFixed_none_iff {bw u v : Nat} (huv : u < v) (hv : v < 24) :
    isFixed bw u v = none ↔ (¬ u = 0 ∧ ¬ (2 ≤ u ∧ v < 10) ∧ ¬ (10 ≤ u ∧ v < 17) ∧ ¬ (17 ≤ u)) := by
  unfold isFixed
  rw [min_eq_left huv.le, max_eq_right huv.le]
  dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

private lemma isFixed_none_of {bw u v : Nat} (huv : u < v) (hv : v < 24)
    (h1 : u ≠ 0) (h2 : ¬ (2 ≤ u ∧ v < 10)) (h3 : ¬ (10 ≤ u ∧ v < 17)) (h4 : ¬ 17 ≤ u) :
    isFixed bw u v = none :=
  (isFixed_none_iff huv hv).mpr ⟨h1, h2, h3, h4⟩

private lemma isFixed_01 (bw : Nat) : isFixed bw 0 1 = some true := rfl

private lemma isFixed_0M (bw : Nat) (j : Nat) (hj : j < 8) :
    isFixed bw 0 (2 + j) = some false := by
  unfold isFixed; rw [min_eq_left (by omega), max_eq_right (by omega)]; dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

private lemma isFixed_0A (bw : Nat) (j : Nat) (hj : j < 7) :
    isFixed bw 0 (10 + j) = some true := by
  unfold isFixed; rw [min_eq_left (by omega), max_eq_right (by omega)]; dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

private lemma isFixed_0B (bw : Nat) (j : Nat) (hj : j < 7) :
    isFixed bw 0 (17 + j) = some false := by
  unfold isFixed; rw [min_eq_left (by omega), max_eq_right (by omega)]; dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

private lemma isFixed_M8 (bw i j : Nat) (hij : i < j) (hj : j < 8) :
    isFixed bw (2 + i) (2 + j) = some (edgeBit m8Word i j) := by
  unfold isFixed; rw [min_eq_left (by omega), max_eq_right (by omega)]; dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> try omega
  simp only [Nat.add_sub_cancel_left]

private lemma isFixed_A7 (bw i j : Nat) (hij : i < j) (hj : j < 7) :
    isFixed bw (10 + i) (10 + j) = some (edgeBit aWord i j) := by
  unfold isFixed; rw [min_eq_left (by omega), max_eq_right (by omega)]; dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> try omega
  simp only [Nat.add_sub_cancel_left]

private lemma isFixed_B7 (bw i j : Nat) (hij : i < j) (hj : j < 7) :
    isFixed bw (17 + i) (17 + j) = some (edgeBit bw i j) := by
  unfold isFixed; rw [min_eq_left (by omega), max_eq_right (by omega)]; dsimp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> try omega
  simp only [Nat.add_sub_cancel_left]

private lemma card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]

private lemma card_five {α : Type*} [DecidableEq α] {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset α).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      card_four hbc hbd hbe hcd hce hde]

private def degWordAux (w x : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => degWordAux w x i + (if edgeBit w x i then 1 else 0)

private def bitCount (m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => bitCount m i + (if m.testBit i then 1 else 0)

private def countTrue (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => countTrue p i + (if p i then 1 else 0)

private def countFalse (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => countFalse p i + (if p i then 0 else 1)

private lemma countTrue_add_countFalse (p : Nat → Bool) :
    ∀ n, countTrue p n + countFalse p n = n
  | 0 => rfl
  | n + 1 => by
    simp only [countTrue, countFalse]
    have ih := countTrue_add_countFalse p n
    cases p n <;> simp <;> omega

private lemma degWordAux_eq_countTrue (w x : Nat) :
    ∀ n, degWordAux w x n = countTrue (fun i => edgeBit w x i) n
  | 0 => rfl
  | n + 1 => by simp [degWordAux, countTrue, degWordAux_eq_countTrue]

private lemma bitCount_le_countTrue (m : Nat) (p : Nat → Bool) :
    ∀ n, (∀ i < n, m.testBit i = true → p i = true) → bitCount m n ≤ countTrue p n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    simp only [bitCount, countTrue]
    have ih := bitCount_le_countTrue m p n (fun i hi hmi => h i (Nat.lt_succ_of_lt hi) hmi)
    by_cases hm : m.testBit n = true
    · have hp := h n (Nat.lt_succ_self n) hm
      simp [hm, hp]; omega
    · have hmf : m.testBit n = false := Bool.eq_false_iff.mpr hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases p n <;> simp <;> omega

private lemma exists_true_of_countFalse_lt_bitCount (m : Nat) (p : Nat → Bool) :
    ∀ n, countFalse p n < bitCount m n → ∃ i < n, m.testBit i = true ∧ p i = true
  | 0, h => by simp [countFalse, bitCount] at h
  | n + 1, h => by
    simp only [countFalse, bitCount] at h
    by_cases hm : m.testBit n = true
    · by_cases hp : p n = true
      · exact ⟨n, Nat.lt_succ_self n, hm, hp⟩
      · simp [hm, hp] at h
        obtain ⟨i, hi, him, hip⟩ := exists_true_of_countFalse_lt_bitCount m p n (by omega)
        exact ⟨i, Nat.lt_succ_of_lt hi, him, hip⟩
    · have hmf : m.testBit n = false := Bool.eq_false_iff.mpr hm
      simp [hmf] at h
      obtain ⟨i, hi, him, hip⟩ := exists_true_of_countFalse_lt_bitCount m p n (by omega)
      exact ⟨i, Nat.lt_succ_of_lt hi, him, hip⟩

private def orMaskAux (m : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let rest := orMaskAux m f i
    if m.testBit i then rest ||| f i else rest

private lemma testBit_orMaskAux {m : Nat} {f : Nat → Nat} {i n w : Nat}
    (hi : i < n) (hm : m.testBit i = true) (hf : (f i).testBit w = true) :
    (orMaskAux m f n).testBit w = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold orMaskAux
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · split
      · rw [Nat.testBit_or, ih hlt]; simp
      · exact ih hlt
    · rw [hm, if_pos rfl, Nat.testBit_or, hf]; simp

private lemma land_bit_orMaskAux {m : Nat} {f : Nat → Nat} {n w : Nat}
    (hf : ∀ i < n, (f i).testBit w = false) :
    orMaskAux m f n &&& (1 <<< w) = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases hj : w = j
  · subst hj; simp only [decide_true, Bool.and_true]
    induction n with
    | zero => simp [orMaskAux]
    | succ k ih =>
      unfold orMaskAux; split
      · rw [Nat.testBit_or, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]; rfl
      · exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
  · simp [hj]

private lemma testBit_one_shl_ne {v w : Nat} (h : v ≠ w) : ((1 <<< v : Nat)).testBit w = false := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false_iff_not]
  exact h

private lemma testBit_one_shl_self (v : Nat) : ((1 <<< v : Nat)).testBit v = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self]

private lemma countTrue_eq_card_fin (p : Nat → Bool) :
    ∀ n, countTrue p n = ((Finset.univ : Finset (Fin n)).filter (fun i => p i.val = true)).card
  | 0 => by simp [countTrue]
  | n + 1 => by
    have hsplit : (Finset.univ : Finset (Fin (n + 1))).filter (fun i => p i.val = true) =
        ((Finset.univ : Finset (Fin n)).filter (fun i => p i.val = true)).map Fin.castSuccEmb ∪
        (if p n = true then {Fin.last n} else ∅) := by
      ext x; refine Fin.lastCases ?_ (fun j => ?_) x
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, Finset.mem_union,
          Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false, exists_false, false_or]
        cases hpn : p n <;> simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Finset.mem_union,
          Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
        cases hpn : p n
        · simp
        · simp [Fin.castSucc_ne_last]
    have hdis : Disjoint
        (((Finset.univ : Finset (Fin n)).filter (fun i => p i.val = true)).map Fin.castSuccEmb)
        (if p n = true then {Fin.last n} else ∅) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx1
      cases hpn : p n <;> simp_all [Fin.castSucc_ne_last]
    rw [hsplit, Finset.card_union_of_disjoint hdis, Finset.card_map, countTrue, countTrue_eq_card_fin p n]
    cases hpn : p n <;> simp

private lemma card_finset_subset_le (S : Finset (Fin 24)) {n : Nat} (f : Fin n ↪ Fin 24)
    (hf : ∀ i, f i ∈ S) (P : Fin 24 → Prop) [DecidablePred P] :
    countTrue (fun i => if h : i < n then decide (P (f ⟨i, h⟩)) else false) n ≤ (S.filter P).card := by
  rw [countTrue_eq_card_fin]
  refine Finset.card_le_card_of_injOn f ?_ (fun a _ b _ h => f.injective h)
  intro i hi
  rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
  simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq] at hi
  exact ⟨hf i, hi.2⟩

private lemma card_finset_eq_countTrue (S : Finset (Fin 24)) {n : Nat} (f : Fin n ↪ Fin 24)
    (hbij : ∀ x ∈ S, ∃ i, f i = x) (hf : ∀ i, f i ∈ S) (P : Fin 24 → Prop) [DecidablePred P] :
    (S.filter P).card = countTrue (fun i => if h : i < n then decide (P (f ⟨i, h⟩)) else false) n := by
  rw [countTrue_eq_card_fin]
  refine Finset.card_bij (fun x hx => Classical.choose (hbij x (Finset.mem_filter.mp hx).1)) ?_ ?_ ?_
  · intro x hx
    have hmem := (Finset.mem_filter.mp hx).1
    have hadj := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Fin.isLt, ↓reduceDIte, decide_eq_true_eq]
    rw [Classical.choose_spec (hbij x hmem)]; exact hadj
  · intro x hx y hy hxy
    have h1 := Classical.choose_spec (hbij x (Finset.mem_filter.mp hx).1)
    have h2 := Classical.choose_spec (hbij y (Finset.mem_filter.mp hy).1)
    rw [← h1, ← h2, hxy]
  · intro i hi
    rw [Finset.mem_filter] at hi
    simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq] at hi
    refine ⟨f i, Finset.mem_filter.mpr ⟨hf i, hi.2⟩, f.injective (Classical.choose_spec (hbij (f i) (hf i)))⟩

private lemma countTrue_congr {p q : Nat → Bool} {n : Nat}
    (h : ∀ i < n, p i = q i) : countTrue p n = countTrue q n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countTrue]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma atmost_neg_sound {a : Nat → Bool} {m n bound : Nat} {f : Nat → Nat} {p : Nat → Bool}
    (hle : countTrue p n ≤ bound) (hbit : bitCount m n = bound + 1)
    (hfit : ∀ i < n, m.testBit i = true → (∀ w, (f i).testBit w = true → a w = true) → p i = true) :
    validCl a (0, orMaskAux m f n) := by
  refine ⟨Nat.zero_and _, ?_⟩
  by_contra hnsat
  have hneg : ∀ w, (orMaskAux m f n).testBit w = true → a w = true := by
    intro w hw; by_contra hwa
    exact hnsat ⟨w, Or.inr ⟨hw, Bool.eq_false_iff.mpr hwa⟩⟩
  have hbc : bitCount m n ≤ countTrue p n := bitCount_le_countTrue m p n fun i hi hm =>
    hfit i hi hm (fun w hw => hneg w (testBit_orMaskAux hi hm hw))
  omega

private lemma atleast_pos_ex {a : Nat → Bool} {m n need : Nat} {f : Nat → Nat} {p : Nat → Bool}
    (hge : need ≤ countTrue p n) (hneed : 0 < need) (hbit : bitCount m n = n - need + 1)
    (hnle : need ≤ n)
    (hfit : ∀ i < n, m.testBit i = true → p i = true → ∃ w, (f i).testBit w = true ∧ a w = true) :
    ∃ w, (orMaskAux m f n).testBit w = true ∧ a w = true := by
  have htot := countTrue_add_countFalse p n
  have hlt : countFalse p n < bitCount m n := by omega
  obtain ⟨i, hi, hm, hp⟩ := exists_true_of_countFalse_lt_bitCount m p n hlt
  obtain ⟨w, hfw, haw⟩ := hfit i hi hm hp
  exact ⟨w, testBit_orMaskAux hi hm hfw, haw⟩

private def addPair (bw u v : Nat) (want : Bool) (acc : Nat) : Option Nat :=
  match isFixed bw u v with
  | some b => if b == want then none else some acc
  | none => some (acc ||| (1 <<< ev u v))

private def addPairs (bw : Nat) : List (Nat × Nat) → Bool → Nat → Option Nat
  | [], _, acc => some acc
  | (u, v) :: rest, want, acc =>
    match addPair bw u v want acc with
    | none => none
    | some acc' => addPairs bw rest want acc'

private lemma addPair_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    {u v : Nat} (huv : u < v) (hv : v < 24) {want : Bool} {acc acc' : Nat}
    (hadd : addPair bw u v want acc = some acc')
    (hacc' : ∀ w, acc'.testBit w = true → a w = !want) :
    (∀ w, acc.testBit w = true → a w = !want) ∧ decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩) = !want := by
  unfold addPair at hadd
  have hm := hmatch u v huv hv
  cases hfx : isFixed bw u v with
  | some b =>
    rw [hfx] at hadd hm
    by_cases hbw : b = want
    · simp [hbw] at hadd
    · simp only [beq_iff_eq, hbw, ↓reduceIte, Option.some.injEq] at hadd
      subst hadd
      refine ⟨hacc', ?_⟩
      rw [← hm]; cases b <;> cases want <;> simp_all
  | none =>
    rw [hfx] at hadd hm
    simp only [Option.some.injEq] at hadd
    subst hadd
    constructor
    · intro w hw
      exact hacc' w (by rw [Nat.testBit_or, hw, Bool.true_or])
    · rw [← hm]
      exact hacc' (ev u v) (by rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true])

private lemma addPairs_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩)) :
    ∀ (ps : List (Nat × Nat)) (want : Bool) (acc res : Nat),
      (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < 24) →
      addPairs bw ps want acc = some res →
      (∀ w, res.testBit w = true → a w = !want) →
      (∀ w, acc.testBit w = true → a w = !want) ∧
        ∀ p ∈ ps, ∀ (huv : p.1 < p.2) (hv : p.2 < 24), decide (G.Adj ⟨p.1, by omega⟩ ⟨p.2, hv⟩) = !want
  | [], _, acc, res, _, hadd, hres => by
    simp only [addPairs, Option.some.injEq] at hadd; subst hadd
    exact ⟨hres, by simp⟩
  | (u, v) :: rest, want, acc, res, hps, hadd, hres => by
    have hp0 := hps (u, v) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < p.2 ∧ p.2 < 24 := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    unfold addPairs at hadd
    cases h1 : addPair bw u v want acc with
    | none => rw [h1] at hadd; cases hadd
    | some acc' =>
      rw [h1] at hadd
      obtain ⟨hacc', hrestAdj⟩ := addPairs_sound bw a G hmatch rest want acc' res hrest hadd hres
      obtain ⟨hacc, huvAdj⟩ := addPair_sound bw a G hmatch hp0.1 hp0.2 h1 hacc'
      refine ⟨hacc, fun p hp huv hv => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact huvAdj
      · exact hrestAdj p hmem huv hv

private def decodeK4 (bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := (tag >>> 3) % 32; let v1 := (tag >>> 8) % 32
  let v2 := (tag >>> 13) % 32; let v3 := (tag >>> 18) % 32
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < 24 then
    match addPairs bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] false 0 with
    | none => none
    | some neg => some (0, neg)
  else none

private def decodeI5 (bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := (tag >>> 3) % 32; let v1 := (tag >>> 8) % 32
  let v2 := (tag >>> 13) % 32; let v3 := (tag >>> 18) % 32; let v4 := (tag >>> 23) % 32
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < v4 && v4 < 24 then
    match addPairs bw [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)] true 0 with
    | none => none
    | some pos => some (pos, 0)
  else none

private def decodeI4R (bw tag : Nat) : Option (Nat × Nat) :=
  let v0 := 10 + (tag >>> 3) % 16; let v1 := 10 + (tag >>> 7) % 16
  let v2 := 10 + (tag >>> 11) % 16; let v3 := 10 + (tag >>> 15) % 16
  if v0 < v1 && v1 < v2 && v2 < v3 && v3 < 24 then
    match addPairs bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] true 0 with
    | none => none
    | some pos => some (pos, 0)
  else none

private lemma decodeK4_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4)
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    {tag : Nat} {cl : Nat × Nat} (hd : decodeK4 bw tag = some cl) : validCl a cl := by
  unfold decodeK4 at hd; dsimp only at hd
  split at hd
  · rename_i hord
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨⟨h01, h12⟩, h23⟩, h3⟩
    set v0 := (tag >>> 3) % 32
    set v1 := (tag >>> 8) % 32
    set v2 := (tag >>> 13) % 32
    set v3 := (tag >>> 18) % 32
    cases hadd : addPairs bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] false 0 with
    | none => rw [hadd] at hd; cases hd
    | some neg =>
      rw [hadd] at hd; injection hd with hcl; subst hcl
      refine ⟨Nat.zero_and _, ?_⟩
      by_contra hnsat
      have hneg : ∀ w, neg.testBit w = true → a w = true := by
        intro w hw; by_contra hwa
        exact hnsat ⟨w, Or.inr ⟨hw, Bool.eq_false_iff.mpr hwa⟩⟩
      have hps := (addPairs_sound bw a G hmatch _ false 0 neg (by simp; omega) hadd hneg).2
      set x0 : Fin 24 := ⟨v0, by omega⟩
      set x1 : Fin 24 := ⟨v1, by omega⟩
      set x2 : Fin 24 := ⟨v2, by omega⟩
      set x3 : Fin 24 := ⟨v3, by omega⟩
      have g01 : G.Adj x0 x1 := of_decide_eq_true (hps (v0, v1) (by simp) h01 (by omega))
      have g02 : G.Adj x0 x2 := of_decide_eq_true (hps (v0, v2) (by simp) (by omega) (by omega))
      have g03 : G.Adj x0 x3 := of_decide_eq_true (hps (v0, v3) (by simp) (by omega) h3)
      have g12 : G.Adj x1 x2 := of_decide_eq_true (hps (v1, v2) (by simp) h12 (by omega))
      have g13 : G.Adj x1 x3 := of_decide_eq_true (hps (v1, v3) (by simp) (by omega) h3)
      have g23 : G.Adj x2 x3 := of_decide_eq_true (hps (v2, v3) (by simp) h23 h3)
      have hcard : ({x0, x1, x2, x3} : Finset (Fin 24)).card = 4 :=
        card_four (by simp [Fin.ext_iff, x0, x1]; omega) (by simp [Fin.ext_iff, x0, x2]; omega)
          (by simp [Fin.ext_iff, x0, x3]; omega) (by simp [Fin.ext_iff, x1, x2]; omega)
          (by simp [Fin.ext_iff, x1, x3]; omega) (by simp [Fin.ext_iff, x2, x3]; omega)
      apply hK4 {x0, x1, x2, x3}
      refine ⟨?_, hcard⟩
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals first
        | exact (huv rfl).elim | exact g01 | exact g02 | exact g03 | exact g12 | exact g13 | exact g23
        | exact g01.symm | exact g02.symm | exact g03.symm | exact g12.symm | exact g13.symm | exact g23.symm
  · cases hd

private lemma decodeI5_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hI5 : Gᶜ.CliqueFree 5)
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI5 bw tag = some cl) : validCl a cl := by
  unfold decodeI5 at hd; dsimp only at hd
  split at hd
  · rename_i hord
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h4⟩
    set v0 := (tag >>> 3) % 32
    set v1 := (tag >>> 8) % 32
    set v2 := (tag >>> 13) % 32
    set v3 := (tag >>> 18) % 32
    set v4 := (tag >>> 23) % 32
    cases hadd : addPairs bw [(v0,v1),(v0,v2),(v0,v3),(v0,v4),(v1,v2),(v1,v3),(v1,v4),(v2,v3),(v2,v4),(v3,v4)] true 0 with
    | none => rw [hadd] at hd; cases hd
    | some pos =>
      rw [hadd] at hd; injection hd with hcl; subst hcl
      refine ⟨Nat.and_zero _, ?_⟩
      by_contra hnsat
      have hpos : ∀ w, pos.testBit w = true → a w = false := by
        intro w hw; by_contra hwa
        exact hnsat ⟨w, Or.inl ⟨hw, Bool.eq_true_of_not_eq_false hwa⟩⟩
      have hps := (addPairs_sound bw a G hmatch _ true 0 pos (by simp; omega) hadd hpos).2
      set x0 : Fin 24 := ⟨v0, by omega⟩
      set x1 : Fin 24 := ⟨v1, by omega⟩
      set x2 : Fin 24 := ⟨v2, by omega⟩
      set x3 : Fin 24 := ⟨v3, by omega⟩
      set x4 : Fin 24 := ⟨v4, by omega⟩
      have n01 : ¬ G.Adj x0 x1 := of_decide_eq_false (hps (v0, v1) (by simp) h01 (by omega))
      have n02 : ¬ G.Adj x0 x2 := of_decide_eq_false (hps (v0, v2) (by simp) (by omega) (by omega))
      have n03 : ¬ G.Adj x0 x3 := of_decide_eq_false (hps (v0, v3) (by simp) (by omega) (by omega))
      have n04 : ¬ G.Adj x0 x4 := of_decide_eq_false (hps (v0, v4) (by simp) (by omega) h4)
      have n12 : ¬ G.Adj x1 x2 := of_decide_eq_false (hps (v1, v2) (by simp) h12 (by omega))
      have n13 : ¬ G.Adj x1 x3 := of_decide_eq_false (hps (v1, v3) (by simp) (by omega) (by omega))
      have n14 : ¬ G.Adj x1 x4 := of_decide_eq_false (hps (v1, v4) (by simp) (by omega) h4)
      have n23 : ¬ G.Adj x2 x3 := of_decide_eq_false (hps (v2, v3) (by simp) h23 (by omega))
      have n24 : ¬ G.Adj x2 x4 := of_decide_eq_false (hps (v2, v4) (by simp) (by omega) h4)
      have n34 : ¬ G.Adj x3 x4 := of_decide_eq_false (hps (v3, v4) (by simp) h34 h4)
      have hcard : ({x0, x1, x2, x3, x4} : Finset (Fin 24)).card = 5 :=
        card_five (by simp [Fin.ext_iff, x0, x1]; omega) (by simp [Fin.ext_iff, x0, x2]; omega)
          (by simp [Fin.ext_iff, x0, x3]; omega) (by simp [Fin.ext_iff, x0, x4]; omega)
          (by simp [Fin.ext_iff, x1, x2]; omega) (by simp [Fin.ext_iff, x1, x3]; omega)
          (by simp [Fin.ext_iff, x1, x4]; omega) (by simp [Fin.ext_iff, x2, x3]; omega)
          (by simp [Fin.ext_iff, x2, x4]; omega) (by simp [Fin.ext_iff, x3, x4]; omega)
      apply hI5 {x0, x1, x2, x3, x4}
      refine ⟨?_, hcard⟩
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact (huv rfl).elim
        | exact (G.compl_adj _ _).mpr ⟨huv, n01⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n02⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, n03⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n04⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, n12⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n13⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, n14⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n23⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, n24⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n34⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n01 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n02 h.symm⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n03 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n04 h.symm⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n12 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n13 h.symm⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n14 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n23 h.symm⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n24 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n34 h.symm⟩
  · cases hd

private lemma decodeI4R_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (outR : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI4R bw tag = some cl) : validCl a cl := by
  unfold decodeI4R at hd; dsimp only at hd
  split at hd
  · rename_i hord
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hord
    rcases hord with ⟨⟨⟨h01, h12⟩, h23⟩, h3⟩
    set v0 := 10 + (tag >>> 3) % 16
    set v1 := 10 + (tag >>> 7) % 16
    set v2 := 10 + (tag >>> 11) % 16
    set v3 := 10 + (tag >>> 15) % 16
    cases hadd : addPairs bw [(v0,v1),(v0,v2),(v0,v3),(v1,v2),(v1,v3),(v2,v3)] true 0 with
    | none => rw [hadd] at hd; cases hd
    | some pos =>
      rw [hadd] at hd; injection hd with hcl; subst hcl
      refine ⟨Nat.and_zero _, ?_⟩
      by_contra hnsat
      have hpos : ∀ w, pos.testBit w = true → a w = false := by
        intro w hw; by_contra hwa
        exact hnsat ⟨w, Or.inl ⟨hw, Bool.eq_true_of_not_eq_false hwa⟩⟩
      have hps := (addPairs_sound bw a G hmatch _ true 0 pos (by simp; omega) hadd hpos).2
      set x0 : Fin 24 := ⟨v0, by omega⟩
      set x1 : Fin 24 := ⟨v1, by omega⟩
      set x2 : Fin 24 := ⟨v2, by omega⟩
      set x3 : Fin 24 := ⟨v3, by omega⟩
      have n01 : ¬ G.Adj x0 x1 := of_decide_eq_false (hps (v0, v1) (by simp) h01 (by omega))
      have n02 : ¬ G.Adj x0 x2 := of_decide_eq_false (hps (v0, v2) (by simp) (by omega) (by omega))
      have n03 : ¬ G.Adj x0 x3 := of_decide_eq_false (hps (v0, v3) (by simp) (by omega) h3)
      have n12 : ¬ G.Adj x1 x2 := of_decide_eq_false (hps (v1, v2) (by simp) h12 (by omega))
      have n13 : ¬ G.Adj x1 x3 := of_decide_eq_false (hps (v1, v3) (by simp) (by omega) h3)
      have n23 : ¬ G.Adj x2 x3 := of_decide_eq_false (hps (v2, v3) (by simp) h23 h3)
      have hcard : ({x0, x1, x2, x3} : Finset (Fin 24)).card = 4 :=
        card_four (by simp [Fin.ext_iff, x0, x1]; omega) (by simp [Fin.ext_iff, x0, x2]; omega)
          (by simp [Fin.ext_iff, x0, x3]; omega) (by simp [Fin.ext_iff, x1, x2]; omega)
          (by simp [Fin.ext_iff, x1, x3]; omega) (by simp [Fin.ext_iff, x2, x3]; omega)
      apply outR {x0, x1, x2, x3}
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases hz with rfl | rfl | rfl | rfl <;> dsimp [x0, x1, x2, x3] <;> omega
      refine ⟨?_, hcard⟩
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals first
        | exact (huv rfl).elim
        | exact (G.compl_adj _ _).mpr ⟨huv, n01⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n02⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, n03⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n12⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, n13⟩ | exact (G.compl_adj _ _).mpr ⟨huv, n23⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n01 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n02 h.symm⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n03 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n12 h.symm⟩
        | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n13 h.symm⟩ | exact (G.compl_adj _ _).mpr ⟨huv, fun h => n23 h.symm⟩
  · cases hd

private def decodeCombSub (bw : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, mask, b => if a < b && b < 8 && edgeBit m8Word a b then some (0, (1 <<< ev 1 (2 + a)) ||| (1 <<< ev 1 (2 + b))) else none
  | 1, a, mask, b => if bitCount mask 8 == 4 then some (0, orMaskAux mask (fun i => 1 <<< ev 1 (2 + i)) 8) else none
  | 2, a, mask, b => if bitCount mask 7 == 4 then some (0, orMaskAux mask (fun i => 1 <<< ev 1 (10 + i)) 7) else none
  | 3, a, mask, b => if a < 7 && bitCount mask 9 == 8 then some (0, orMaskAux mask (fun k => 1 <<< ev (1 + k) (10 + a)) 9) else none
  | 4, a, mask, b => if 1 ≤ a && a < 10 && bitCount mask 14 == 9 then some (0, orMaskAux mask (fun k => 1 <<< ev a (10 + k)) 14) else none
  | 5, a, mask, b => if a < 7 && bitCount mask 9 == 8 then some (orMaskAux mask (fun k => 1 <<< ev (1 + k) (17 + a)) 9, 0) else none
  | 6, a, mask, b => if a < 7 && bitCount mask 9 == 9 then some (orMaskAux mask (fun k => 1 <<< ev (1 + k) (10 + a)) 9, 0) else none
  | 7, a, mask, b =>
    if a < 8 then
      let dm := degWordAux m8Word a 8
      let need := 7 - (dm + 1)
      if need > 0 && bitCount mask 14 == 14 - need + 1 then some (orMaskAux mask (fun k => 1 <<< ev (2 + a) (10 + k)) 14, 0) else none
    else none
  | 8, a, mask, b =>
    if a < 8 then
      let dm := degWordAux m8Word a 8
      let need := 7 - dm
      if need > 0 && bitCount mask 14 == 14 - need + 1 then some ((1 <<< ev 1 (2 + a)) ||| orMaskAux mask (fun k => 1 <<< ev (2 + a) (10 + k)) 14, 0) else none
    else none
  | 9, a, mask, b =>
    if a < 7 then
      let da := degWordAux aWord a 7
      let need := 5 - da
      if need > 0 && bitCount mask 7 == 7 - need + 1 then some (orMaskAux mask (fun k => 1 <<< ev (10 + a) (17 + k)) 7, 0) else none
    else none
  | 10, a, mask, b =>
    if a < 7 then
      let da := degWordAux aWord a 7
      let need6 := 6 - da; let su := 183 + a
      if need6 > 7 && bitCount mask 9 == 8 then some (orMaskAux mask (fun k => 1 <<< ev (1 + k) (10 + a)) 9, 0)
      else if need6 > 0 && need6 ≤ 7 && bitCount mask 9 == 8 then some (orMaskAux mask (fun k => 1 <<< ev (1 + k) (10 + a)) 9, 1 <<< su)
      else none
    else none
  | 11, a, mask, b =>
    if a < 7 then
      let da := degWordAux aWord a 7
      let need6 := 6 - da; let su := 183 + a
      if need6 > 0 && need6 ≤ 7 && bitCount mask 7 == 7 - need6 + 1 then some ((1 <<< su) ||| orMaskAux mask (fun k => 1 <<< ev (10 + a) (17 + k)) 7, 0)
      else none
    else none
  | 12, a, mask, b =>
    if a < 7 then
      let db := degWordAux bw a 7
      let need := 5 - db
      if need > 0 && bitCount mask 7 == 7 - need + 1 then some (orMaskAux mask (fun k => 1 <<< ev (17 + a) (10 + k)) 7, 0) else none
    else none
  | 13, a, mask, b =>
    if a < 7 then
      let db := degWordAux bw a 7
      let need6 := 6 - db; let su := 190 + a
      if need6 > 7 && bitCount mask 9 == 7 then some (orMaskAux mask (fun k => 1 <<< ev (1 + k) (17 + a)) 9, 0)
      else if need6 > 0 && need6 ≤ 7 && bitCount mask 9 == 7 then some (orMaskAux mask (fun k => 1 <<< ev (1 + k) (17 + a)) 9, 1 <<< su)
      else none
    else none
  | 14, a, mask, b =>
    if a < 7 then
      let db := degWordAux bw a 7
      let need6 := 6 - db; let su := 190 + a
      if need6 > 0 && need6 ≤ 7 && bitCount mask 7 == 7 - need6 + 1 then some ((1 <<< su) ||| orMaskAux mask (fun k => 1 <<< ev (17 + a) (10 + k)) 7, 0)
      else none
    else none
  | 15, _, _, _ => none
  | 16, a, mask, b =>
    if a < b && b < 8 && edgeBit m8Word a b && bitCount mask 7 == 4 then
      some (0, orMaskAux mask (fun k => (1 <<< ev (2 + a) (10 + k)) ||| (1 <<< ev (2 + b) (10 + k))) 7) else none
  | 17, a, mask, b =>
    if a < b && b < 8 && edgeBit m8Word a b && bitCount mask 7 == 4 then
      some (0, orMaskAux mask (fun k => (1 <<< ev (2 + a) (17 + k)) ||| (1 <<< ev (2 + b) (17 + k))) 7) else none
  | _, _, _, _ => none

private lemma decodeCombSub_ge_18 {bw sub a mask b : Nat} (h : 18 ≤ sub) :
    decodeCombSub bw sub a mask b = none := by
  rcases sub with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first | omega | rfl

private def decodeComb (bw tag : Nat) : Option (Nat × Nat) :=
  decodeCombSub bw ((tag >>> 3) % 32) ((tag >>> 8) % 16) ((tag >>> 12) % 16384) ((tag >>> 26) % 8)

private lemma card_filter_partition {S T U : Finset (Fin 24)} (hdis : Disjoint T U) (hunion : S = T ∪ U)
    (P : Fin 24 → Prop) [DecidablePred P] :
    (S.filter P).card = (T.filter P).card + (U.filter P).card := by
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy =>
    Finset.disjoint_left.mp hdis (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1

private lemma decodeCombSub_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4)
    (outL : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (outR : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (hLdeg : ∀ v : Fin 24, v.val < 10 →
      (Finset.univ.filter (fun u : Fin 24 => u.val < 10 ∧ G.Adj v u)).card ≤ 4 ∧
      7 ≤ G.degree v ∧
      (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj v u)).card ≤ 8)
    (hRdeg : ∀ u : Fin 24, 10 ≤ u.val →
      5 ≤ (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val ∧ G.Adj u v)).card ∧
      (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card ≤ 8 ∧
      2 ≤ (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card ∧
      8 ≤ G.degree u)
    (h01R : (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3)
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    (hsuA : ∀ i : Fin 7, a (183 + i.val) =
      decide (countTrue (fun k => if h : k < 7 then decide (G.Adj ⟨10 + i.val, by omega⟩ ⟨17 + k, by omega⟩) else false) 7 < 6 - degWordAux aWord i.val 7))
    (hsuB : ∀ i : Fin 7, a (190 + i.val) =
      decide (countTrue (fun k => if h : k < 7 then decide (G.Adj ⟨17 + i.val, by omega⟩ ⟨10 + k, by omega⟩) else false) 7 < 6 - degWordAux bw i.val 7))
    (sub a_v mask b_v : Nat) {cl : Nat × Nat} (hd : decodeCombSub bw sub a_v mask b_v = some cl) : validCl a cl := by
  have hadj : ∀ u v (hu : u < 24) (hv : v < 24) (_hne : u ≠ v),
      isFixed bw u v = none → a (ev u v) = decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
    intro u v hu hv hne hfx
    by_cases huv : u < v
    · have hm := hmatch u v huv hv; rw [hfx] at hm; exact hm
    · have hvu : v < u := by omega
      have hfx' : isFixed bw v u = none := by
        unfold isFixed at hfx ⊢; dsimp only at hfx ⊢; rw [Nat.min_comm, Nat.max_comm]; exact hfx
      have hm := hmatch v u hvu hu; rw [hfx', ev_comm] at hm
      dsimp only at hm; rw [hm]; exact decide_eq_decide.mpr (G.adj_comm _ _)
  have hadjF : ∀ x y : Fin 24, x.val ≠ y.val → isFixed bw x.val y.val = none →
      a (ev x.val y.val) = decide (G.Adj x y) := fun x y hne hfx => hadj x.val y.val x.isLt y.isLt hne hfx
  have hm_fx : ∀ u v (huv : u < v) (hv : v < 24) b, isFixed bw u v = some b →
      decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩) = b := by
    intro u v huv hv b hfx
    have hm := hmatch u v huv hv; rw [hfx] at hm; exact hm.symm
  have h01 : G.Adj 0 1 := of_decide_eq_true (hm_fx 0 1 (by omega) (by omega) true (isFixed_01 bw))
  have h0M : ∀ j : Fin 8, ¬ G.Adj 0 ⟨2 + j.val, by omega⟩ := fun j =>
    of_decide_eq_false (hm_fx 0 (2 + j.val) (by omega) (by omega) false (isFixed_0M bw j.val j.isLt))
  have h0A : ∀ j : Fin 7, G.Adj 0 ⟨10 + j.val, by omega⟩ := fun j =>
    of_decide_eq_true (hm_fx 0 (10 + j.val) (by omega) (by omega) true (isFixed_0A bw j.val j.isLt))
  have h0B : ∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩ := fun j =>
    of_decide_eq_false (hm_fx 0 (17 + j.val) (by omega) (by omega) false (isFixed_0B bw j.val j.isLt))
  have hm8_adj : ∀ i j : Fin 8, decide (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩) = edgeBit m8Word i.val j.val := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | heq | hji
    · exact hm_fx (2 + i.val) (2 + j.val) (by omega) (by omega) _ (isFixed_M8 bw i.val j.val hij j.isLt)
    · have hieq : (⟨2 + i.val, by omega⟩ : Fin 24) = ⟨2 + j.val, by omega⟩ := Fin.ext (by simp [heq])
      rw [hieq, decide_eq_false (G.loopless.irrefl _), heq, edgeBit_self]
    · rw [decide_eq_decide.mpr (G.adj_comm _ _), edgeBit_symm]
      exact hm_fx (2 + j.val) (2 + i.val) (by omega) (by omega) _ (isFixed_M8 bw j.val i.val hji i.isLt)
  have ha7_adj : ∀ i j : Fin 7, decide (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩) = edgeBit aWord i.val j.val := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | heq | hji
    · exact hm_fx (10 + i.val) (10 + j.val) (by omega) (by omega) _ (isFixed_A7 bw i.val j.val hij j.isLt)
    · have hieq : (⟨10 + i.val, by omega⟩ : Fin 24) = ⟨10 + j.val, by omega⟩ := Fin.ext (by simp [heq])
      rw [hieq, decide_eq_false (G.loopless.irrefl _), heq, edgeBit_self]
    · rw [decide_eq_decide.mpr (G.adj_comm _ _), edgeBit_symm]
      exact hm_fx (10 + j.val) (10 + i.val) (by omega) (by omega) _ (isFixed_A7 bw j.val i.val hji i.isLt)
  have hb7_adj : ∀ i j : Fin 7, decide (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩) = edgeBit bw i.val j.val := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | heq | hji
    · exact hm_fx (17 + i.val) (17 + j.val) (by omega) (by omega) _ (isFixed_B7 bw i.val j.val hij j.isLt)
    · have hieq : (⟨17 + i.val, by omega⟩ : Fin 24) = ⟨17 + j.val, by omega⟩ := Fin.ext (by simp [heq])
      rw [hieq, decide_eq_false (G.loopless.irrefl _), heq, edgeBit_self]
    · rw [decide_eq_decide.mpr (G.adj_comm _ _), edgeBit_symm]
      exact hm_fx (17 + j.val) (17 + i.val) (by omega) (by omega) _ (isFixed_B7 bw j.val i.val hji i.isLt)
  let L : Finset (Fin 24) := Finset.univ.filter (fun v : Fin 24 => v.val < 10)
  let M8 : Finset (Fin 24) := Finset.univ.filter (fun v : Fin 24 => 2 ≤ v.val ∧ v.val < 10)
  let L19 : Finset (Fin 24) := Finset.univ.filter (fun v : Fin 24 => 1 ≤ v.val ∧ v.val < 10)
  let R : Finset (Fin 24) := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  let A7 : Finset (Fin 24) := Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val ∧ v.val < 17)
  let B7 : Finset (Fin 24) := Finset.univ.filter (fun v : Fin 24 => 17 ≤ v.val ∧ v.val < 24)
  let embM8 : Fin 8 ↪ Fin 24 := ⟨fun i => ⟨2 + i.val, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  let embL19 : Fin 9 ↪ Fin 24 := ⟨fun i => ⟨1 + i.val, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  let embR : Fin 14 ↪ Fin 24 := ⟨fun i => ⟨10 + i.val, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  let embA7 : Fin 7 ↪ Fin 24 := ⟨fun i => ⟨10 + i.val, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  let embB7 : Fin 7 ↪ Fin 24 := ⟨fun i => ⟨17 + i.val, by omega⟩, fun a b h => Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩
  have embM8_val : ∀ i : Fin 8, (embM8 i).val = 2 + i.val := fun _ => rfl
  have embL19_val : ∀ i : Fin 9, (embL19 i).val = 1 + i.val := fun _ => rfl
  have embR_val : ∀ i : Fin 14, (embR i).val = 10 + i.val := fun _ => rfl
  have embA7_val : ∀ i : Fin 7, (embA7 i).val = 10 + i.val := fun _ => rfl
  have embB7_val : ∀ i : Fin 7, (embB7 i).val = 17 + i.val := fun _ => rfl
  have hM8_sub : ∀ i, embM8 i ∈ M8 := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 2 ≤ 2 + i.val ∧ 2 + i.val < 10; omega⟩
  have hL19_sub : ∀ i, embL19 i ∈ L19 := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 1 ≤ 1 + i.val ∧ 1 + i.val < 10; omega⟩
  have hR_sub : ∀ i, embR i ∈ R := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 10 ≤ 10 + i.val; omega⟩
  have hA7_sub : ∀ i, embA7 i ∈ A7 := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 10 ≤ 10 + i.val ∧ 10 + i.val < 17; omega⟩
  have hB7_sub : ∀ i, embB7 i ∈ B7 := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 17 ≤ 17 + i.val ∧ 17 + i.val < 24; omega⟩
  have hM8_bij : ∀ x ∈ M8, ∃ i, embM8 i = x := fun x hx => ⟨⟨x.val - 2, by have := (Finset.mem_filter.mp hx).2; omega⟩, Fin.ext (by have := (Finset.mem_filter.mp hx).2; change 2 + (x.val - 2) = x.val; omega)⟩
  have hL19_bij : ∀ x ∈ L19, ∃ i, embL19 i = x := fun x hx => ⟨⟨x.val - 1, by have := (Finset.mem_filter.mp hx).2; omega⟩, Fin.ext (by have := (Finset.mem_filter.mp hx).2; change 1 + (x.val - 1) = x.val; omega)⟩
  have hR_bij : ∀ x ∈ R, ∃ i, embR i = x := fun x hx => ⟨⟨x.val - 10, by have := (Finset.mem_filter.mp hx).2; omega⟩, Fin.ext (by have := (Finset.mem_filter.mp hx).2; change 10 + (x.val - 10) = x.val; omega)⟩
  have hA7_bij : ∀ x ∈ A7, ∃ i, embA7 i = x := fun x hx => ⟨⟨x.val - 10, by have := (Finset.mem_filter.mp hx).2; omega⟩, Fin.ext (by have := (Finset.mem_filter.mp hx).2; change 10 + (x.val - 10) = x.val; omega)⟩
  have hB7_bij : ∀ x ∈ B7, ∃ i, embB7 i = x := fun x hx => ⟨⟨x.val - 17, by have := (Finset.mem_filter.mp hx).2; omega⟩, Fin.ext (by have := (Finset.mem_filter.mp hx).2; change 17 + (x.val - 17) = x.val; omega)⟩
  have hdeg_split : ∀ v : Fin 24, G.degree v = (L.filter (G.Adj v)).card + (R.filter (G.Adj v)).card := by
    intro v
    have hdis : Disjoint L R := Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega
    have hunion : (Finset.univ : Finset (Fin 24)) = L ∪ R := by
      ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true trivial (by omega)
    rw [← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
      ext x; simp [SimpleGraph.mem_neighborFinset]
    rw [hnf, card_filter_partition hdis hunion]
  have hR_split : ∀ P : Fin 24 → Prop, [DecidablePred P] → (R.filter P).card = (A7.filter P).card + (B7.filter P).card := by
    intro P _
    have hdis : Disjoint A7 B7 := Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega
    have hunion : R = A7 ∪ B7 := by
      ext x; simp only [R, A7, B7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    exact card_filter_partition hdis hunion P
  have hL_split : ∀ v : Fin 24, (L.filter (G.Adj v)).card = (if G.Adj v 0 then 1 else 0) + (L19.filter (G.Adj v)).card := by
    intro v
    have hdis : Disjoint ({0} : Finset (Fin 24)) L19 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_singleton] at hx1; subst hx1; exact absurd (Finset.mem_filter.mp hx2).2 (by decide)
    have hunion : L = {0} ∪ L19 := by
      ext x; simp only [L, L19, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.ext_iff]; simp; omega
    rw [card_filter_partition hdis hunion (G.Adj v)]
    congr 1; split_ifs with h <;> simp [Finset.filter_singleton, h]
  have hL19_split : ∀ v : Fin 24, (L19.filter (G.Adj v)).card = (if G.Adj v 1 then 1 else 0) + (M8.filter (G.Adj v)).card := by
    intro v
    have hdis : Disjoint ({1} : Finset (Fin 24)) M8 := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [Finset.mem_singleton] at hx1; subst hx1; exact absurd (Finset.mem_filter.mp hx2).2 (by decide)
    have hunion : L19 = {1} ∪ M8 := by
      ext x; simp only [L19, M8, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.ext_iff]; simp; omega
    rw [card_filter_partition hdis hunion (G.Adj v)]
    congr 1; split_ifs with h <;> simp [Finset.filter_singleton, h]
  rcases (by omega : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 ∨ sub = 4 ∨ sub = 5 ∨ sub = 6 ∨
      sub = 7 ∨ sub = 8 ∨ sub = 9 ∨ sub = 10 ∨ sub = 11 ∨ sub = 12 ∨ sub = 13 ∨ sub = 14 ∨
      sub = 15 ∨ sub = 16 ∨ sub = 17 ∨ 18 ≤ sub) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h18
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hab, hb8⟩, hedge⟩
      injection hd with hcl; subst hcl
      refine ⟨Nat.zero_and _, ?_⟩
      by_contra hnsat
      have ha1 : G.Adj 1 ⟨2 + a_v, by omega⟩ := of_decide_eq_true (by
        rw [← hadjF 1 ⟨2 + a_v, by omega⟩ (by dsimp; omega) (isFixed_none_of (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))]
        by_contra hwa
        exact hnsat ⟨ev 1 (2 + a_v), Or.inr ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.true_or], Bool.eq_false_iff.mpr hwa⟩⟩)
      have hb1 : G.Adj 1 ⟨2 + b_v, by omega⟩ := of_decide_eq_true (by
        rw [← hadjF 1 ⟨2 + b_v, by omega⟩ (by dsimp; omega) (isFixed_none_of (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))]
        by_contra hwa
        exact hnsat ⟨ev 1 (2 + b_v), Or.inr ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.or_true], Bool.eq_false_iff.mpr hwa⟩⟩)
      have g_ab : G.Adj ⟨2 + a_v, by omega⟩ ⟨2 + b_v, by omega⟩ := of_decide_eq_true (by
        have h := hm8_adj ⟨a_v, by omega⟩ ⟨b_v, hb8⟩; rw [hedge] at h; exact h)
      apply outL {1, ⟨2 + a_v, by omega⟩, ⟨2 + b_v, by omega⟩}
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rcases hz with rfl | rfl | rfl <;> simp <;> omega
      refine ⟨?_, by
        rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_pair (by simp [Fin.ext_iff]; omega)]⟩
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first | exact (huv rfl).elim | exact ha1 | exact hb1 | exact g_ab | exact ha1.symm | exact hb1.symm | exact g_ab.symm
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hbc; simp only [beq_iff_eq] at hbc; injection hd with hcl; subst hcl
      have hL1 := (hLdeg 1 (by simp)).1
      have hL1' : (L.filter (G.Adj 1)).card = (Finset.univ.filter (fun u : Fin 24 => u.val < 10 ∧ G.Adj 1 u)).card := by
        congr 1; ext x; simp [L, Finset.mem_filter]
      rw [← hL1', hL_split 1, if_pos h01.symm, hL19_split 1, if_neg (G.loopless.irrefl 1)] at hL1
      have hle : (M8.filter (G.Adj 1)).card ≤ 3 := by omega
      refine atmost_neg_sound (p := fun i => if h : i < 8 then decide (G.Adj 1 (embM8 ⟨i, h⟩)) else false) ?_ hbc ?_
      · exact (card_finset_subset_le M8 embM8 hM8_sub (G.Adj 1)).trans hle
      · intro i hi hm hneg
        simp only [hi, ↓reduceDIte, decide_eq_true_eq]
        exact of_decide_eq_true (by
          rw [← hadjF 1 (embM8 ⟨i, hi⟩) (by rw [embM8_val]; dsimp; omega) (isFixed_none_of (by rw [embM8_val]; dsimp; omega) (embM8 ⟨i, hi⟩).isLt (by dsimp; omega) (by rw [embM8_val]; dsimp; omega) (by rw [embM8_val]; dsimp; omega) (by dsimp; omega))]
          rw [embM8_val]
          exact hneg (ev 1 (2 + i)) (testBit_one_shl_self _))
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hbc; simp only [beq_iff_eq] at hbc; injection hd with hcl; subst hcl
      have hle : (A7.filter (G.Adj 1)).card ≤ 3 := by
        refine le_trans ?_ h01R
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx ⊢
        have hx10 : 10 ≤ x.val := (Finset.mem_filter.mp hx.1).2.1
        have hx17 : x.val < 17 := (Finset.mem_filter.mp hx.1).2.2
        have h0x : G.Adj 0 x := by
          have h := h0A ⟨x.val - 10, by omega⟩
          have hEq : (⟨10 + (x.val - 10), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
          rwa [hEq] at h
        exact ⟨Finset.mem_univ _, hx10, h0x, hx.2⟩
      refine atmost_neg_sound (p := fun i => if h : i < 7 then decide (G.Adj 1 (embA7 ⟨i, h⟩)) else false) ?_ hbc ?_
      · exact (card_finset_subset_le A7 embA7 hA7_sub (G.Adj 1)).trans hle
      · intro i hi hm hneg
        simp only [hi, ↓reduceDIte, decide_eq_true_eq]
        exact of_decide_eq_true (by
          rw [← hadjF 1 (embA7 ⟨i, hi⟩) (by rw [embA7_val]; dsimp; omega) (isFixed_none_of (by rw [embA7_val]; dsimp; omega) (embA7 ⟨i, hi⟩).isLt (by dsimp; omega) (by rw [embA7_val]; dsimp; omega) (by rw [embA7_val]; dsimp; omega) (by dsimp; omega))]
          rw [embA7_val]
          exact hneg (ev 1 (10 + i)) (testBit_one_shl_self _))
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨ha7, hbc⟩; injection hd with hcl; subst hcl
      set u : Fin 24 := ⟨10 + a_v, by omega⟩
      have hR := (hRdeg u (by simp [u])).2.1
      have hL' : (L.filter (G.Adj u)).card = (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card := by
        congr 1; ext x; simp [L, Finset.mem_filter]
      rw [← hL', hL_split u, if_pos (h0A ⟨a_v, ha7⟩).symm] at hR
      have hle : (L19.filter (G.Adj u)).card ≤ 7 := by omega
      refine atmost_neg_sound (p := fun k => if h : k < 9 then decide (G.Adj u (embL19 ⟨k, h⟩)) else false) ?_ hbc ?_
      · exact (card_finset_subset_le L19 embL19 hL19_sub (G.Adj u)).trans hle
      · intro k hk hm hneg
        simp only [hk, ↓reduceDIte, decide_eq_true_eq]
        exact (G.adj_comm _ _).mp (of_decide_eq_true (p := G.Adj ⟨1 + k, by omega⟩ ⟨10 + a_v, by omega⟩) (by
          rw [← hadj (1 + k) (10 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
          exact hneg (ev (1 + k) (10 + a_v)) (testBit_one_shl_self _)))
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨h1a, ha10⟩, hbc⟩; injection hd with hcl; subst hcl
      set v : Fin 24 := ⟨a_v, by omega⟩
      have hL_R := (hLdeg v (by simp [v]; omega)).2.2
      have hR' : (R.filter (G.Adj v)).card = (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj v u)).card := by
        congr 1; ext x; simp [R, Finset.mem_filter]
      rw [← hR'] at hL_R
      refine atmost_neg_sound (p := fun k => if h : k < 14 then decide (G.Adj v (embR ⟨k, h⟩)) else false) ?_ hbc ?_
      · exact (card_finset_subset_le R embR hR_sub (G.Adj v)).trans hL_R
      · intro k hk hm hneg
        simp only [hk, ↓reduceDIte, decide_eq_true_eq]
        exact of_decide_eq_true (by
          rw [← hadjF v (embR ⟨k, hk⟩) (by rw [embR_val]; dsimp [v]; omega) (isFixed_none_of (by rw [embR_val]; dsimp [v]; omega) (embR ⟨k, hk⟩).isLt (by dsimp [v]; omega) (by rw [embR_val]; dsimp; omega) (by rw [embR_val]; dsimp [v]; omega) (by dsimp [v]; omega))]
          rw [embR_val]; dsimp [v]
          exact hneg (ev a_v (10 + k)) (testBit_one_shl_self _))
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨ha7, hbc⟩; injection hd with hcl; subst hcl
      set u : Fin 24 := ⟨17 + a_v, by omega⟩
      have hRL := (hRdeg u (by simp [u]; omega)).2.2.1
      have hL' : (L.filter (G.Adj u)).card = (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card := by
        congr 1; ext x; simp [L, Finset.mem_filter]
      rw [← hL', hL_split u, if_neg (fun h => h0B ⟨a_v, ha7⟩ h.symm), Nat.zero_add] at hRL
      rw [card_finset_eq_countTrue L19 embL19 hL19_bij hL19_sub (G.Adj u)] at hRL
      refine ⟨Nat.and_zero _, ?_⟩
      obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hRL (by omega) hbc (by omega) (fun k hk _ hp => by
        simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
        refine ⟨ev (1 + k) (17 + a_v), testBit_one_shl_self _, ?_⟩
        rw [hadj (1 + k) (17 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
        exact decide_eq_true hp.symm)
      exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨ha7, hbc⟩; injection hd with hcl; subst hcl
      set u : Fin 24 := ⟨10 + a_v, by omega⟩
      have hRL := (hRdeg u (by simp [u])).2.2.1
      have hL' : (L.filter (G.Adj u)).card = (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card := by
        congr 1; ext x; simp [L, Finset.mem_filter]
      rw [← hL', hL_split u, if_pos (h0A ⟨a_v, ha7⟩).symm] at hRL
      have hge1 : 1 ≤ (L19.filter (G.Adj u)).card := by omega
      rw [card_finset_eq_countTrue L19 embL19 hL19_bij hL19_sub (G.Adj u)] at hge1
      refine ⟨Nat.and_zero _, ?_⟩
      obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hge1 (by omega) hbc (by omega) (fun k hk _ hp => by
        simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
        refine ⟨ev (1 + k) (10 + a_v), testBit_one_shl_self _, ?_⟩
        rw [hadj (1 + k) (10 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
        exact decide_eq_true hp.symm)
      exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha8; split at hd
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hneed, hbc⟩; injection hd with hcl; subst hcl
        set dm := degWordAux m8Word a_v 8
        set need := 7 - (dm + 1)
        set x : Fin 24 := ⟨2 + a_v, by omega⟩
        have h7 := (hLdeg x (by simp [x]; omega)).2.1
        rw [hdeg_split x, hL_split x, if_neg (fun h => h0M ⟨a_v, ha8⟩ h.symm), hL19_split x] at h7
        have hM8eq : (M8.filter (G.Adj x)).card = dm := by
          rw [card_finset_eq_countTrue M8 embM8 hM8_bij hM8_sub (G.Adj x)]
          dsimp [dm]; rw [degWordAux_eq_countTrue]
          exact countTrue_congr fun i hi => by
            simp only [hi, ↓reduceDIte]
            exact hm8_adj ⟨a_v, ha8⟩ ⟨i, hi⟩
        have hRge : need ≤ (R.filter (G.Adj x)).card := by
          have : (if G.Adj x 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        rw [card_finset_eq_countTrue R embR hR_bij hR_sub (G.Adj x)] at hRge
        refine ⟨Nat.and_zero _, ?_⟩
        obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hRge hneed hbc (by dsimp [need]; omega) (fun k hk _ hp => by
          simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
          refine ⟨ev (2 + a_v) (10 + k), testBit_one_shl_self _, ?_⟩
          rw [hadj (2 + a_v) (10 + k) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
          exact decide_eq_true hp)
        exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
      · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha8; split at hd
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hneed, hbc⟩; injection hd with hcl; subst hcl
        set dm := degWordAux m8Word a_v 8
        set need := 7 - dm
        set x : Fin 24 := ⟨2 + a_v, by omega⟩
        refine ⟨Nat.and_zero _, ?_⟩
        by_cases hx1 : G.Adj 1 x
        · refine ⟨ev 1 (2 + a_v), Or.inl ⟨?_, ?_⟩⟩
          · rw [Nat.testBit_or, testBit_one_shl_self, Bool.true_or]
          · rw [hadj 1 (2 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
            exact decide_eq_true hx1
        · have h7 := (hLdeg x (by simp [x]; omega)).2.1
          rw [hdeg_split x, hL_split x, if_neg (fun h => h0M ⟨a_v, ha8⟩ h.symm), hL19_split x, if_neg (fun h => hx1 h.symm)] at h7
          have hM8eq : (M8.filter (G.Adj x)).card = dm := by
            rw [card_finset_eq_countTrue M8 embM8 hM8_bij hM8_sub (G.Adj x)]
            dsimp [dm]; rw [degWordAux_eq_countTrue]
            exact countTrue_congr fun i hi => by
              simp only [hi, ↓reduceDIte]
              exact hm8_adj ⟨a_v, ha8⟩ ⟨i, hi⟩
          have hRge : need ≤ (R.filter (G.Adj x)).card := by omega
          rw [card_finset_eq_countTrue R embR hR_bij hR_sub (G.Adj x)] at hRge
          obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hRge hneed hbc (by dsimp [need]; omega) (fun k hk _ hp => by
            simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
            refine ⟨ev (2 + a_v) (10 + k), testBit_one_shl_self _, ?_⟩
            rw [hadj (2 + a_v) (10 + k) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
            exact decide_eq_true hp)
          exact ⟨w, Or.inl ⟨by rw [Nat.testBit_or, hmw, Bool.or_true], haw⟩⟩
      · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha7; split at hd
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hneed, hbc⟩; injection hd with hcl; subst hcl
        set da := degWordAux aWord a_v 7
        set need := 5 - da
        set u : Fin 24 := ⟨10 + a_v, by omega⟩
        have hR5 := (hRdeg u (by simp [u])).1
        have hR' : (R.filter (G.Adj u)).card = (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val ∧ G.Adj u v)).card := by
          congr 1; ext x; simp [R, Finset.mem_filter]
        rw [← hR', hR_split (G.Adj u)] at hR5
        have hA7eq : (A7.filter (G.Adj u)).card = da := by
          rw [card_finset_eq_countTrue A7 embA7 hA7_bij hA7_sub (G.Adj u)]
          dsimp [da]; rw [degWordAux_eq_countTrue]
          exact countTrue_congr fun i hi => by
            simp only [hi, ↓reduceDIte]
            exact ha7_adj ⟨a_v, ha7⟩ ⟨i, hi⟩
        have hB7ge : need ≤ (B7.filter (G.Adj u)).card := by omega
        rw [card_finset_eq_countTrue B7 embB7 hB7_bij hB7_sub (G.Adj u)] at hB7ge
        refine ⟨Nat.and_zero _, ?_⟩
        obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hB7ge hneed hbc (by dsimp [need]; omega) (fun k hk _ hp => by
          simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
          refine ⟨ev (10 + a_v) (17 + k), testBit_one_shl_self _, ?_⟩
          rw [hadj (10 + a_v) (17 + k) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
          exact decide_eq_true hp)
        exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
      · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha7
      set da := degWordAux aWord a_v 7
      set need6 := 6 - da
      set su := 183 + a_v
      have hneed6_le : need6 ≤ 7 := by dsimp [need6]; omega
      split at hd
      · rename_i hbad; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad; omega
      · split at hd
        · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨_, _⟩, hbc⟩; injection hd with hcl; subst hcl
          have hland : orMaskAux mask (fun k => 1 <<< ev (1 + k) (10 + a_v)) 9 &&& (1 <<< su) = 0 := by
            refine land_bit_orMaskAux fun k hk => testBit_one_shl_ne ?_
            have hlt : ev (1 + k) (10 + a_v) < 183 := ev_lt_183 (by omega) (by omega) (by omega)
            omega
          refine ⟨hland, ?_⟩
          by_cases hsu : a su = false
          · exact ⟨su, Or.inr ⟨testBit_one_shl_self _, hsu⟩⟩
          · have hsut : a su = true := Bool.eq_true_of_not_eq_false hsu
            rw [hsuA ⟨a_v, ha7⟩, decide_eq_true_eq] at hsut
            dsimp only at hsut
            set u : Fin 24 := ⟨10 + a_v, by omega⟩
            have h8 := (hRdeg u (by simp [u])).2.2.2
            rw [hdeg_split u, hL_split u, if_pos (h0A ⟨a_v, ha7⟩).symm, hR_split (G.Adj u)] at h8
            have hA7eq : (A7.filter (G.Adj u)).card = da := by
              rw [card_finset_eq_countTrue A7 embA7 hA7_bij hA7_sub (G.Adj u)]
              dsimp [da]; rw [degWordAux_eq_countTrue]
              exact countTrue_congr fun i hi => by
                simp only [hi, ↓reduceDIte]
                exact ha7_adj ⟨a_v, ha7⟩ ⟨i, hi⟩
            have hB7eq : (B7.filter (G.Adj u)).card = countTrue (fun k => if h : k < 7 then decide (G.Adj ⟨10 + a_v, by omega⟩ ⟨17 + k, by omega⟩) else false) 7 :=
              card_finset_eq_countTrue B7 embB7 hB7_bij hB7_sub (G.Adj u)
            have hL19ge : 2 ≤ (L19.filter (G.Adj u)).card := by omega
            rw [card_finset_eq_countTrue L19 embL19 hL19_bij hL19_sub (G.Adj u)] at hL19ge
            obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hL19ge (by omega) hbc (by omega) (fun k hk _ hp => by
              simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
              refine ⟨ev (1 + k) (10 + a_v), testBit_one_shl_self _, ?_⟩
              rw [hadj (1 + k) (10 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
              exact decide_eq_true hp.symm)
            exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
        · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha7; split at hd
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hneed_pos, hneed_le7⟩, hbc⟩; injection hd with hcl; subst hcl
        set da := degWordAux aWord a_v 7
        set need6 := 6 - da
        set su := 183 + a_v
        refine ⟨Nat.and_zero _, ?_⟩
        by_cases hsu : a su = true
        · exact ⟨su, Or.inl ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.true_or], hsu⟩⟩
        · have hsuf : a su = false := Bool.eq_false_iff.mpr hsu
          rw [hsuA ⟨a_v, ha7⟩, decide_eq_false_iff_not, not_lt] at hsuf
          obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hsuf hneed_pos hbc hneed_le7 (fun k hk _ hp => by
            simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
            refine ⟨ev (10 + a_v) (17 + k), testBit_one_shl_self _, ?_⟩
            rw [hadj (10 + a_v) (17 + k) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
            exact decide_eq_true hp)
          exact ⟨w, Or.inl ⟨by rw [Nat.testBit_or, hmw, Bool.or_true], haw⟩⟩
      · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha7; split at hd
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨hneed, hbc⟩; injection hd with hcl; subst hcl
        set db := degWordAux bw a_v 7
        set need := 5 - db
        set u : Fin 24 := ⟨17 + a_v, by omega⟩
        have hR5 := (hRdeg u (by simp [u]; omega)).1
        have hR' : (R.filter (G.Adj u)).card = (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val ∧ G.Adj u v)).card := by
          congr 1; ext x; simp [R, Finset.mem_filter]
        rw [← hR', hR_split (G.Adj u)] at hR5
        have hB7eq : (B7.filter (G.Adj u)).card = db := by
          rw [card_finset_eq_countTrue B7 embB7 hB7_bij hB7_sub (G.Adj u)]
          dsimp [db]; rw [degWordAux_eq_countTrue]
          exact countTrue_congr fun i hi => by
            simp only [hi, ↓reduceDIte]
            exact hb7_adj ⟨a_v, ha7⟩ ⟨i, hi⟩
        have hA7ge : need ≤ (A7.filter (G.Adj u)).card := by omega
        rw [card_finset_eq_countTrue A7 embA7 hA7_bij hA7_sub (G.Adj u)] at hA7ge
        refine ⟨Nat.and_zero _, ?_⟩
        obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hA7ge hneed hbc (by dsimp [need]; omega) (fun k hk _ hp => by
          simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
          refine ⟨ev (17 + a_v) (10 + k), testBit_one_shl_self _, ?_⟩
          rw [ev_comm, hadj (10 + k) (17 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
          dsimp only [embA7] at hp
          exact decide_eq_true hp.symm)
        exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
      · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha7
      set db := degWordAux bw a_v 7
      set need6 := 6 - db
      set su := 190 + a_v
      have hneed6_le : need6 ≤ 7 := by dsimp [need6]; omega
      split at hd
      · rename_i hbad; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad; omega
      · split at hd
        · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨_, _⟩, hbc⟩; injection hd with hcl; subst hcl
          have hland : orMaskAux mask (fun k => 1 <<< ev (1 + k) (17 + a_v)) 9 &&& (1 <<< su) = 0 := by
            refine land_bit_orMaskAux fun k hk => testBit_one_shl_ne ?_
            have hlt : ev (1 + k) (17 + a_v) < 183 := ev_lt_183 (by omega) (by omega) (by omega)
            omega
          refine ⟨hland, ?_⟩
          by_cases hsu : a su = false
          · exact ⟨su, Or.inr ⟨testBit_one_shl_self _, hsu⟩⟩
          · have hsut : a su = true := Bool.eq_true_of_not_eq_false hsu
            rw [hsuB ⟨a_v, ha7⟩, decide_eq_true_eq] at hsut
            dsimp only at hsut
            set u : Fin 24 := ⟨17 + a_v, by omega⟩
            have h8 := (hRdeg u (by simp [u]; omega)).2.2.2
            rw [hdeg_split u, hL_split u, if_neg (fun h => h0B ⟨a_v, ha7⟩ h.symm), Nat.zero_add, hR_split (G.Adj u)] at h8
            have hB7eq : (B7.filter (G.Adj u)).card = db := by
              rw [card_finset_eq_countTrue B7 embB7 hB7_bij hB7_sub (G.Adj u)]
              dsimp [db]; rw [degWordAux_eq_countTrue]
              exact countTrue_congr fun i hi => by
                simp only [hi, ↓reduceDIte]
                exact hb7_adj ⟨a_v, ha7⟩ ⟨i, hi⟩
            have hA7eq : (A7.filter (G.Adj u)).card = countTrue (fun k => if h : k < 7 then decide (G.Adj ⟨17 + a_v, by omega⟩ ⟨10 + k, by omega⟩) else false) 7 :=
              card_finset_eq_countTrue A7 embA7 hA7_bij hA7_sub (G.Adj u)
            have hL19ge : 3 ≤ (L19.filter (G.Adj u)).card := by omega
            rw [card_finset_eq_countTrue L19 embL19 hL19_bij hL19_sub (G.Adj u)] at hL19ge
            obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hL19ge (by omega) hbc (by omega) (fun k hk _ hp => by
              simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
              refine ⟨ev (1 + k) (17 + a_v), testBit_one_shl_self _, ?_⟩
              rw [hadj (1 + k) (17 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
              exact decide_eq_true hp.symm)
            exact ⟨w, Or.inl ⟨hmw, haw⟩⟩
        · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i ha7; split at hd
      · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hneed_pos, hneed_le7⟩, hbc⟩; injection hd with hcl; subst hcl
        set db := degWordAux bw a_v 7
        set need6 := 6 - db
        set su := 190 + a_v
        refine ⟨Nat.and_zero _, ?_⟩
        by_cases hsu : a su = true
        · exact ⟨su, Or.inl ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.true_or], hsu⟩⟩
        · have hsuf : a su = false := Bool.eq_false_iff.mpr hsu
          rw [hsuB ⟨a_v, ha7⟩, decide_eq_false_iff_not, not_lt] at hsuf
          obtain ⟨w, hmw, haw⟩ := atleast_pos_ex (a := a) hsuf hneed_pos hbc hneed_le7 (fun k hk _ hp => by
            simp only [hk, ↓reduceDIte, decide_eq_true_eq] at hp
            refine ⟨ev (17 + a_v) (10 + k), testBit_one_shl_self _, ?_⟩
            rw [ev_comm, hadj (10 + k) (17 + a_v) (by omega) (by omega) (by omega) (isFixed_none_of (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
            exact decide_eq_true hp.symm)
          exact ⟨w, Or.inl ⟨by rw [Nat.testBit_or, hmw, Bool.or_true], haw⟩⟩
      · cases hd
    · cases hd
  · simp only [decodeCombSub] at hd; cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨hab, hb8⟩, hedge⟩, hbc⟩; injection hd with hcl; subst hcl
      set xa : Fin 24 := ⟨2 + a_v, by omega⟩
      set xb : Fin 24 := ⟨2 + b_v, by omega⟩
      have gab : G.Adj xa xb := of_decide_eq_true (by have h := hm8_adj ⟨a_v, by omega⟩ ⟨b_v, hb8⟩; rw [hedge] at h; exact h)
      have hle3 : (A7.filter (fun u => G.Adj xa u ∧ G.Adj xb u)).card ≤ 3 := by
        by_contra! h4
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
        apply outR T (hTsub.trans (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1; omega⟩))
        refine ⟨?_, hTcard⟩
        intro u hu v hv huv
        refine (G.compl_adj u v).mpr ⟨huv, fun huv_adj => ?_⟩
        have hu' := Finset.mem_filter.mp (hTsub hu)
        have hv' := Finset.mem_filter.mp (hTsub hv)
        have hu10 : 10 ≤ u.val := (Finset.mem_filter.mp hu'.1).2.1
        have hv10 : 10 ≤ v.val := (Finset.mem_filter.mp hv'.1).2.1
        have hxau : xa ≠ u := by intro h; rw [← h] at hu10; simp [xa] at hu10; omega
        have hxbu : xb ≠ u := by intro h; rw [← h] at hu10; simp [xb] at hu10; omega
        have hxav : xa ≠ v := by intro h; rw [← h] at hv10; simp [xa] at hv10; omega
        have hxbv : xb ≠ v := by intro h; rw [← h] at hv10; simp [xb] at hv10; omega
        have hxab : xa ≠ xb := by simp [Fin.ext_iff, xa, xb]; omega
        apply hK4 {xa, xb, u, v}
        refine ⟨?_, card_four hxab hxau hxav hxbu hxbv huv⟩
        intro y hy z hz hyz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
        rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hyz rfl).elim | exact gab | exact gab.symm
          | exact hu'.2.1 | exact hu'.2.1.symm | exact hu'.2.2 | exact hu'.2.2.symm
          | exact hv'.2.1 | exact hv'.2.1.symm | exact hv'.2.2 | exact hv'.2.2.symm
          | exact huv_adj | exact huv_adj.symm
      refine atmost_neg_sound (p := fun k => if h : k < 7 then decide (G.Adj xa (embA7 ⟨k, h⟩) ∧ G.Adj xb (embA7 ⟨k, h⟩)) else false) ?_ hbc ?_
      · exact (card_finset_subset_le A7 embA7 hA7_sub (fun u => G.Adj xa u ∧ G.Adj xb u)).trans hle3
      · intro k hk hm hneg
        simp only [hk, ↓reduceDIte, decide_eq_true_eq]
        constructor
        · exact of_decide_eq_true (by
            rw [← hadjF xa (embA7 ⟨k, hk⟩) (by rw [embA7_val]; dsimp [xa]; omega) (isFixed_none_of (by rw [embA7_val]; dsimp [xa]; omega) (embA7 ⟨k, hk⟩).isLt (by dsimp [xa]; omega) (by rw [embA7_val]; dsimp; omega) (by rw [embA7_val]; dsimp [xa]; omega) (by dsimp [xa]; omega))]
            rw [embA7_val]; dsimp [xa]
            exact hneg (ev (2 + a_v) (10 + k)) (by rw [Nat.testBit_or, testBit_one_shl_self, Bool.true_or]))
        · exact of_decide_eq_true (by
            rw [← hadjF xb (embA7 ⟨k, hk⟩) (by rw [embA7_val]; dsimp [xb]; omega) (isFixed_none_of (by rw [embA7_val]; dsimp [xb]; omega) (embA7 ⟨k, hk⟩).isLt (by dsimp [xb]; omega) (by rw [embA7_val]; dsimp; omega) (by rw [embA7_val]; dsimp [xb]; omega) (by dsimp [xb]; omega))]
            rw [embA7_val]; dsimp [xb]
            exact hneg (ev (2 + b_v) (10 + k)) (by rw [Nat.testBit_or, testBit_one_shl_self, Bool.or_true]))
    · cases hd
  · simp only [decodeCombSub] at hd; split at hd
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨hab, hb8⟩, hedge⟩, hbc⟩; injection hd with hcl; subst hcl
      set xa : Fin 24 := ⟨2 + a_v, by omega⟩
      set xb : Fin 24 := ⟨2 + b_v, by omega⟩
      have gab : G.Adj xa xb := of_decide_eq_true (by have h := hm8_adj ⟨a_v, by omega⟩ ⟨b_v, hb8⟩; rw [hedge] at h; exact h)
      have hle3 : (B7.filter (fun u => G.Adj xa u ∧ G.Adj xb u)).card ≤ 3 := by
        by_contra! h4
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
        apply outR T (hTsub.trans (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1; omega⟩))
        refine ⟨?_, hTcard⟩
        intro u hu v hv huv
        refine (G.compl_adj u v).mpr ⟨huv, fun huv_adj => ?_⟩
        have hu' := Finset.mem_filter.mp (hTsub hu)
        have hv' := Finset.mem_filter.mp (hTsub hv)
        have hu17 : 17 ≤ u.val := (Finset.mem_filter.mp hu'.1).2.1
        have hv17 : 17 ≤ v.val := (Finset.mem_filter.mp hv'.1).2.1
        have hxau : xa ≠ u := by intro h; rw [← h] at hu17; simp [xa] at hu17; omega
        have hxbu : xb ≠ u := by intro h; rw [← h] at hu17; simp [xb] at hu17; omega
        have hxav : xa ≠ v := by intro h; rw [← h] at hv17; simp [xa] at hv17; omega
        have hxbv : xb ≠ v := by intro h; rw [← h] at hv17; simp [xb] at hv17; omega
        have hxab : xa ≠ xb := by simp [Fin.ext_iff, xa, xb]; omega
        apply hK4 {xa, xb, u, v}
        refine ⟨?_, card_four hxab hxau hxav hxbu hxbv huv⟩
        intro y hy z hz hyz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy hz
        rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
        all_goals first
          | exact (hyz rfl).elim | exact gab | exact gab.symm
          | exact hu'.2.1 | exact hu'.2.1.symm | exact hu'.2.2 | exact hu'.2.2.symm
          | exact hv'.2.1 | exact hv'.2.1.symm | exact hv'.2.2 | exact hv'.2.2.symm
          | exact huv_adj | exact huv_adj.symm
      refine atmost_neg_sound (p := fun k => if h : k < 7 then decide (G.Adj xa (embB7 ⟨k, h⟩) ∧ G.Adj xb (embB7 ⟨k, h⟩)) else false) ?_ hbc ?_
      · exact (card_finset_subset_le B7 embB7 hB7_sub (fun u => G.Adj xa u ∧ G.Adj xb u)).trans hle3
      · intro k hk hm hneg
        simp only [hk, ↓reduceDIte, decide_eq_true_eq]
        constructor
        · exact of_decide_eq_true (by
            rw [← hadjF xa (embB7 ⟨k, hk⟩) (by rw [embB7_val]; dsimp [xa]; omega) (isFixed_none_of (by rw [embB7_val]; dsimp [xa]; omega) (embB7 ⟨k, hk⟩).isLt (by dsimp [xa]; omega) (by rw [embB7_val]; dsimp; omega) (by rw [embB7_val]; dsimp [xa]; omega) (by dsimp [xa]; omega))]
            rw [embB7_val]; dsimp [xa]
            exact hneg (ev (2 + a_v) (17 + k)) (by rw [Nat.testBit_or, testBit_one_shl_self, Bool.true_or]))
        · exact of_decide_eq_true (by
            rw [← hadjF xb (embB7 ⟨k, hk⟩) (by rw [embB7_val]; dsimp [xb]; omega) (isFixed_none_of (by rw [embB7_val]; dsimp [xb]; omega) (embB7 ⟨k, hk⟩).isLt (by dsimp [xb]; omega) (by rw [embB7_val]; dsimp; omega) (by rw [embB7_val]; dsimp [xb]; omega) (by dsimp [xb]; omega))]
            rw [embB7_val]; dsimp [xb]
            exact hneg (ev (2 + b_v) (17 + k)) (by rw [Nat.testBit_or, testBit_one_shl_self, Bool.or_true]))
    · cases hd
  · rw [decodeCombSub_ge_18 h18] at hd; cases hd

private def getAt : List Nat → Nat → Nat
  | [], d => d
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAt xs k

private def applyPermV (kind : Nat) (perm : List Nat) (x : Nat) : Nat :=
  if kind == 0 && 2 ≤ x && x < 10 then 2 + getAt perm (x - 2)
  else if kind == 1 && 10 ≤ x && x < 17 then 10 + getAt perm (x - 10)
  else if kind == 2 && 17 ≤ x && x < 24 then 17 + getAt perm (x - 17)
  else x

private def takePairs (kind : Nat) (perm : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | _, 0 => []
  | (x, y) :: rest, d + 1 =>
    let u := ev x y
    let v := ev (applyPermV kind perm x) (applyPermV kind perm y)
    if u == v then takePairs kind perm rest (d + 1)
    else (u, v) :: takePairs kind perm rest d

private def symChain : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => 1 <<< e
    let c0 := (1 <<< v, pneg ||| (1 <<< u))
    match rest with
    | [] => ([c0], nv)
    | _ :: _ =>
      let e := nv
      let c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
      let c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
      let (more, nv') := symChain (some e) rest (nv + 1)
      (c0 :: c1 :: c2 :: more, nv')

private def getAutList : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getAutList xs k

private def symClauses (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat)) (dLim : Nat) :
    List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (kind, idx) :: rest, nv =>
    let auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    let perm := getAutList auts idx
    let pairs := takePairs kind perm freeEdges dLim
    let (cls, nv') := symChain none pairs nv
    cls ++ symClauses autsM autsA autsB freeEdges dLim rest nv'

private def cubeHas : List (Nat × Nat × Bool) → Nat → Nat → Bool → Bool
  | [], _, _, _ => false
  | (u0, v0, b0) :: rest, u, v, b =>
    if u0 == u && v0 == v && b0 == b then true else cubeHas rest u v b

private def decodeCube (bw : Nat) (cube : List (Nat × Nat × Bool)) (tag : Nat) : Option (Nat × Nat) :=
  let u := (tag >>> 3) % 32
  let v := (tag >>> 8) % 32
  let want := (tag >>> 13) % 2 == 1
  if u < v && v < 24 && isFixed bw u v == none && cubeHas cube u v want then
    if want then some (1 <<< ev u v, 0) else some (0, 1 <<< ev u v)
  else none

private lemma decodeCube_sound (bw : Nat) (a : Nat → Bool) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    (cube : List (Nat × Nat × Bool))
    (hcube : ∀ p ∈ cube, ∃ (h1 : p.1 < p.2.1) (h2 : p.2.1 < 24), decide (G.Adj ⟨p.1, Nat.lt_trans h1 h2⟩ ⟨p.2.1, h2⟩) = p.2.2)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeCube bw cube tag = some cl) : validCl a cl := by
  have hmem : ∀ c u v want, cubeHas c u v want = true → (u, v, want) ∈ c := by
    intro c u v want h
    induction c with
    | nil => simp [cubeHas] at h
    | cons x xs ih =>
      rcases x with ⟨u0, v0, b0⟩
      unfold cubeHas at h
      split at h
      · rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  unfold decodeCube at hd; dsimp only at hd
  split at hd
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨huv, hv⟩, hfx⟩, hc⟩
    obtain ⟨_, _, hAdj⟩ := hcube _ (hmem cube _ _ _ hc)
    dsimp only at hAdj
    have hm := hmatch ((tag >>> 3) % 32) ((tag >>> 8) % 32) huv hv
    rw [hfx] at hm
    have ha_eq : a (ev ((tag >>> 3) % 32) ((tag >>> 8) % 32)) = ((tag >>> 13) % 2 == 1) := by
      dsimp only at hm; rw [hm, hAdj]
    split at hd
    · rename_i hw
      injection hd with hcl; subst hcl
      refine ⟨Nat.and_zero _, ?_⟩
      exact ⟨_, Or.inl ⟨testBit_one_shl_self _, by rw [ha_eq, hw]⟩⟩
    · rename_i hw
      injection hd with hcl; subst hcl
      refine ⟨Nat.zero_and _, ?_⟩
      exact ⟨_, Or.inr ⟨testBit_one_shl_self _, by rw [ha_eq]; exact Bool.eq_false_iff.mpr hw⟩⟩
  · cases hd

private def getClAt : List (Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => getClAt xs k

private lemma getClAt_mem : ∀ {cs : List (Nat × Nat)} {k : Nat} {c : Nat × Nat},
    getClAt cs k = some c → c ∈ cs
  | [], _, _, h => by simp [getClAt] at h
  | x :: _, 0, _, h => by simp [getClAt] at h; subst h; exact List.mem_cons_self
  | x :: xs, k + 1, c, h => List.mem_cons_of_mem x (getClAt_mem h)

private def decodeOne (bw : Nat) (symCls : List (Nat × Nat)) (cube : List (Nat × Nat × Bool)) (tag : Nat) : Option (Nat × Nat) :=
  match tag % 8 with
  | 0 => decodeK4 bw tag
  | 1 => decodeI5 bw tag
  | 2 => decodeI4R bw tag
  | 3 => decodeComb bw tag
  | 4 => getClAt symCls (tag >>> 3)
  | 5 => decodeCube bw cube tag
  | _ => none

private def unpackWordTags (bw : Nat) (symCls : List (Nat × Nat)) (cube : List (Nat × Nat × Bool)) :
    Nat → Nat → BTree (Nat × Nat) → Nat → Option (BTree (Nat × Nat) × Nat)
  | 0, _, t, idx => some (t, idx)
  | k + 1, w, t, idx =>
    let tag := w % 4294967296
    if tag == 0 then some (t, idx)
    else match decodeOne bw symCls cube tag with
      | none => none
      | some cl => unpackWordTags bw symCls cube k (w >>> 32) (t.set idx cl) (idx + 1)

private def loadPackedTags (bw : Nat) (symCls : List (Nat × Nat)) (cube : List (Nat × Nat × Bool)) :
    List Nat → BTree (Nat × Nat) → Nat → Option (BTree (Nat × Nat))
  | [], t, _ => some t
  | w :: ws, t, idx =>
    match unpackWordTags bw symCls cube 4 w t idx with
    | none => none
    | some (t', idx') => loadPackedTags bw symCls cube ws t' idx'

private lemma unpackWordTags_all {P : (Nat × Nat) → Prop} {bw : Nat}
    {symCls : List (Nat × Nat)} {cube : List (Nat × Nat × Bool)}
    (hdec : ∀ tag cl, decodeOne bw symCls cube tag = some cl → P cl) :
    ∀ k w t idx t' idx', t.All P → unpackWordTags bw symCls cube k w t idx = some (t', idx') → t'.All P
  | 0, _, t, idx, t', idx', ht, h => by simp [unpackWordTags] at h; rcases h with ⟨rfl, _⟩; exact ht
  | k + 1, w, t, idx, t', idx', ht, h => by
    unfold unpackWordTags at h
    dsimp only at h
    split at h
    · injection h with hp; rcases hp with ⟨rfl, _⟩; exact ht
    · cases h1 : decodeOne bw symCls cube (w % 4294967296) with
      | none => rw [h1] at h; cases h
      | some cl =>
        rw [h1] at h
        exact unpackWordTags_all hdec k (w >>> 32) (t.set idx cl) (idx + 1) t' idx'
          (t.set_all ht idx cl (hdec _ cl h1)) h

private lemma loadPackedTags_all {P : (Nat × Nat) → Prop} {bw : Nat}
    {symCls : List (Nat × Nat)} {cube : List (Nat × Nat × Bool)}
    (hdec : ∀ tag cl, decodeOne bw symCls cube tag = some cl → P cl) :
    ∀ ws t idx t', t.All P → loadPackedTags bw symCls cube ws t idx = some t' → t'.All P
  | [], t, _, t', ht, h => by simp [loadPackedTags] at h; subst h; exact ht
  | w :: ws, t, idx, t', ht, h => by
    unfold loadPackedTags at h
    cases h1 : unpackWordTags bw symCls cube 4 w t idx with
    | none => rw [h1] at h; cases h
    | some res =>
      rw [h1] at h
      exact loadPackedTags_all hdec ws res.1 res.2 t' (unpackWordTags_all hdec 4 w t idx res.1 res.2 ht h1) h

private def checkCore (bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (freeEdges : List (Nat × Nat)) (cube : List (Nat × Nat × Bool))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  let symCls := symClauses autsM autsA autsB freeEdges 12 specs 197
  match packedTags with
  | [] => false
  | w0 :: _ =>
    match decodeOne bw symCls cube (w0 % 4294967296) with
    | none => false
    | some c0 =>
      match loadPackedTags bw symCls cube packedTags (BTree.mkD c0 depth) 0 with
      | none => false
      | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

private def graphScore (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest =>
    (if h : u < 24 ∧ v < 24 then (if G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then 1 <<< rest.length else 0) else 0) +
    graphScore G rest

private lemma graphScore_lt : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (es : List (Nat × Nat)),
    graphScore G es < 1 <<< es.length
  | G, _, [] => by simp [graphScore]
  | G, _, (u, v) :: rest => by
    have ih := graphScore_lt G rest
    simp only [graphScore, List.length_cons]
    have hpow : 1 <<< (rest.length + 1) = 1 <<< rest.length + 1 <<< rest.length := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    rw [hpow]
    split_ifs <;> omega

private def SymPred (bw : Nat) (σ : Equiv.Perm (Fin 24)) : Prop :=
  σ 0 = 0 ∧ σ 1 = 1 ∧
  (∀ i : Fin 8, 2 ≤ (σ ⟨2 + i.val, by omega⟩).val ∧ (σ ⟨2 + i.val, by omega⟩).val < 10) ∧
  (∀ i : Fin 7, 10 ≤ (σ ⟨10 + i.val, by omega⟩).val ∧ (σ ⟨10 + i.val, by omega⟩).val < 17) ∧
  (∀ i : Fin 7, 17 ≤ (σ ⟨17 + i.val, by omega⟩).val ∧ (σ ⟨17 + i.val, by omega⟩).val < 24) ∧
  (∀ i j : Fin 8, edgeBit m8Word ((σ ⟨2 + i.val, by omega⟩).val - 2) ((σ ⟨2 + j.val, by omega⟩).val - 2) = edgeBit m8Word i.val j.val) ∧
  (∀ i j : Fin 7, edgeBit aWord ((σ ⟨10 + i.val, by omega⟩).val - 10) ((σ ⟨10 + j.val, by omega⟩).val - 10) = edgeBit aWord i.val j.val) ∧
  (∀ i j : Fin 7, edgeBit bw ((σ ⟨17 + i.val, by omega⟩).val - 17) ((σ ⟨17 + j.val, by omega⟩).val - 17) = edgeBit bw i.val j.val)

private lemma symPred_refl (bw : Nat) : SymPred bw (Equiv.refl (Fin 24)) := by
  refine ⟨rfl, rfl, fun i => by simp; omega, fun i => by simp; omega, fun i => by simp; omega,
    fun i j => by simp, fun i j => by simp, fun i j => by simp⟩

private lemma symPred_trans {bw : Nat} {τ σ : Equiv.Perm (Fin 24)}
    (hτ : SymPred bw τ) (hσ : SymPred bw σ) : SymPred bw (τ.trans σ) := by
  rcases hτ with ⟨hτ0, hτ1, hτM, hτA, hτB, hτm, hτa, hτb⟩
  rcases hσ with ⟨hσ0, hσ1, hσM, hσA, hσB, hσm, hσa, hσb⟩
  have hM : ∀ i : Fin 8, 2 ≤ (σ (τ ⟨2 + i.val, by omega⟩)).val ∧ (σ (τ ⟨2 + i.val, by omega⟩)).val < 10 := by
    intro i; have hi := hτM i
    have heq : (⟨2 + ((τ ⟨2 + i.val, by omega⟩).val - 2), by omega⟩ : Fin 24) = τ ⟨2 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [← heq]; exact hσM ⟨(τ ⟨2 + i.val, by omega⟩).val - 2, by omega⟩
  have hA : ∀ i : Fin 7, 10 ≤ (σ (τ ⟨10 + i.val, by omega⟩)).val ∧ (σ (τ ⟨10 + i.val, by omega⟩)).val < 17 := by
    intro i; have hi := hτA i
    have heq : (⟨10 + ((τ ⟨10 + i.val, by omega⟩).val - 10), by omega⟩ : Fin 24) = τ ⟨10 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [← heq]; exact hσA ⟨(τ ⟨10 + i.val, by omega⟩).val - 10, by omega⟩
  have hB : ∀ i : Fin 7, 17 ≤ (σ (τ ⟨17 + i.val, by omega⟩)).val ∧ (σ (τ ⟨17 + i.val, by omega⟩)).val < 24 := by
    intro i; have hi := hτB i
    have heq : (⟨17 + ((τ ⟨17 + i.val, by omega⟩).val - 17), by omega⟩ : Fin 24) = τ ⟨17 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [← heq]; exact hσB ⟨(τ ⟨17 + i.val, by omega⟩).val - 17, by omega⟩
  refine ⟨by simp [hτ0, hσ0], by simp [hτ1, hσ1], hM, hA, hB, ?_, ?_, ?_⟩
  · intro i j
    have hi := hτM i; have hj := hτM j
    have ei : (⟨2 + ((τ ⟨2 + i.val, by omega⟩).val - 2), by omega⟩ : Fin 24) = τ ⟨2 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    have ej : (⟨2 + ((τ ⟨2 + j.val, by omega⟩).val - 2), by omega⟩ : Fin 24) = τ ⟨2 + j.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    change edgeBit m8Word ((σ (τ ⟨2 + i.val, _⟩)).val - 2) ((σ (τ ⟨2 + j.val, _⟩)).val - 2) = _
    rw [← ei, ← ej, hσm ⟨(τ ⟨2 + i.val, _⟩).val - 2, by omega⟩ ⟨(τ ⟨2 + j.val, _⟩).val - 2, by omega⟩]
    exact hτm i j
  · intro i j
    have hi := hτA i; have hj := hτA j
    have ei : (⟨10 + ((τ ⟨10 + i.val, by omega⟩).val - 10), by omega⟩ : Fin 24) = τ ⟨10 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    have ej : (⟨10 + ((τ ⟨10 + j.val, by omega⟩).val - 10), by omega⟩ : Fin 24) = τ ⟨10 + j.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    change edgeBit aWord ((σ (τ ⟨10 + i.val, _⟩)).val - 10) ((σ (τ ⟨10 + j.val, _⟩)).val - 10) = _
    rw [← ei, ← ej, hσa ⟨(τ ⟨10 + i.val, _⟩).val - 10, by omega⟩ ⟨(τ ⟨10 + j.val, _⟩).val - 10, by omega⟩]
    exact hτa i j
  · intro i j
    have hi := hτB i; have hj := hτB j
    have ei : (⟨17 + ((τ ⟨17 + i.val, by omega⟩).val - 17), by omega⟩ : Fin 24) = τ ⟨17 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    have ej : (⟨17 + ((τ ⟨17 + j.val, by omega⟩).val - 17), by omega⟩ : Fin 24) = τ ⟨17 + j.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    change edgeBit bw ((σ (τ ⟨17 + i.val, _⟩)).val - 17) ((σ (τ ⟨17 + j.val, _⟩)).val - 17) = _
    rw [← ei, ← ej, hσb ⟨(τ ⟨17 + i.val, _⟩).val - 17, by omega⟩ ⟨(τ ⟨17 + j.val, _⟩).val - 17, by omega⟩]
    exact hτb i j

private lemma symPred_block_iff {bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : SymPred bw σ) :
    (∀ x : Fin 24, (σ x).val < 10 ↔ x.val < 10) ∧
    (∀ x : Fin 24, 10 ≤ (σ x).val ↔ 10 ≤ x.val) ∧
    (∀ x : Fin 24, (2 ≤ (σ x).val ∧ (σ x).val < 10) ↔ (2 ≤ x.val ∧ x.val < 10)) ∧
    (∀ x : Fin 24, 17 ≤ (σ x).val ↔ 17 ≤ x.val) := by
  rcases hσ with ⟨h0, h1, hM, hA, hB, _⟩
  have hlt10 : ∀ x : Fin 24, x.val < 10 → (σ x).val < 10 := by
    intro x hx
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ (2 ≤ x.val ∧ x.val < 10)) with hx0 | hx1 | ⟨h2, _⟩
    · have : x = 0 := Fin.ext hx0; rw [this, h0]; decide
    · have : x = 1 := Fin.ext hx1; rw [this, h1]; decide
    · have heq : (⟨2 + (x.val - 2), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
      rw [← heq]; exact (hM ⟨x.val - 2, by omega⟩).2
  have hge10 : ∀ x : Fin 24, 10 ≤ x.val → 10 ≤ (σ x).val := by
    intro x hx
    rcases (by omega : (10 ≤ x.val ∧ x.val < 17) ∨ (17 ≤ x.val ∧ x.val < 24)) with ⟨_, _⟩ | ⟨_, _⟩
    · have heq : (⟨10 + (x.val - 10), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
      rw [← heq]; exact (hA ⟨x.val - 10, by omega⟩).1
    · have heq : (⟨17 + (x.val - 17), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
      rw [← heq]; exact le_trans (by omega) (hB ⟨x.val - 17, by omega⟩).1
  have hlt17 : ∀ x : Fin 24, x.val < 17 → (σ x).val < 17 := by
    intro x hx
    by_cases hx10 : x.val < 10
    · exact lt_trans (hlt10 x hx10) (by omega)
    · have heq : (⟨10 + (x.val - 10), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
      rw [← heq]; exact (hA ⟨x.val - 10, by omega⟩).2
  have hge17 : ∀ x : Fin 24, 17 ≤ x.val → 17 ≤ (σ x).val := by
    intro x hx
    have heq : (⟨17 + (x.val - 17), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
    rw [← heq]; exact (hB ⟨x.val - 17, by omega⟩).1
  have hlt2 : ∀ x : Fin 24, x.val < 2 → (σ x).val < 2 := by
    intro x hx
    rcases (by omega : x.val = 0 ∨ x.val = 1) with h0' | h1'
    · have hx0 : x = 0 := Fin.ext h0'; rw [hx0, h0]; decide
    · have hx1 : x = 1 := Fin.ext h1'; rw [hx1, h1]; decide
  refine ⟨fun x => ⟨fun hs => by by_contra hx; exact absurd hs (not_lt.mpr (hge10 x (by omega))), hlt10 x⟩,
    fun x => ⟨fun hs => by by_contra hx; exact absurd hs (not_le.mpr (hlt10 x (by omega))), hge10 x⟩,
    fun x => ⟨fun ⟨h2, h10⟩ => ⟨by by_contra hx; exact absurd h2 (not_le.mpr (hlt2 x (by omega))),
      by by_contra hx; exact absurd h10 (not_lt.mpr (hge10 x (by omega)))⟩,
      fun ⟨h2, h10⟩ => have heq : (⟨2 + (x.val - 2), by omega⟩ : Fin 24) = x := Fin.ext (by simp; omega)
        by rw [← heq]; exact hM ⟨x.val - 2, by omega⟩⟩,
    fun x => ⟨fun hs => by by_contra hx; exact absurd hs (not_le.mpr (hlt17 x (by omega))), hge17 x⟩⟩

private lemma graphScore_congr {G1 G2 : SimpleGraph (Fin 24)} [DecidableRel G1.Adj] [DecidableRel G2.Adj]
    (h : ∀ u v, G1.Adj u v ↔ G2.Adj u v) : ∀ es, graphScore G1 es = graphScore G2 es
  | [] => rfl
  | (u, v) :: rest => by
    unfold graphScore
    by_cases hlt : u < 24 ∧ v < 24
    · rw [dif_pos hlt, dif_pos hlt]
      by_cases h1 : G1.Adj ⟨u, hlt.1⟩ ⟨v, hlt.2⟩
      · have h2 := (h _ _).mp h1
        rw [if_pos h1, if_pos h2, graphScore_congr h rest]
      · have h2 : ¬ G2.Adj ⟨u, hlt.1⟩ ⟨v, hlt.2⟩ := fun hh => h1 ((h _ _).mpr hh)
        rw [if_neg h1, if_neg h2, graphScore_congr h rest]
    · rw [dif_neg hlt, dif_neg hlt, graphScore_congr h rest]

private lemma exists_lexmin_orbit (bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (freeEdges : List (Nat × Nat)) :
    ∃ σ : Equiv.Perm (Fin 24), SymPred bw σ ∧
      ∀ τ : Equiv.Perm (Fin 24), SymPred bw τ →
        graphScore (G.comap σ) freeEdges ≤ graphScore ((G.comap σ).comap τ) freeEdges := by
  classical
  let S : Finset (Equiv.Perm (Fin 24)) := Finset.univ.filter (SymPred bw)
  have hne : S.Nonempty := ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, symPred_refl bw⟩⟩
  obtain ⟨σ, hσmem, hσmin⟩ := S.exists_min_image (fun ρ => graphScore (G.comap ρ) freeEdges) hne
  have hσ := (Finset.mem_filter.mp hσmem).2
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  rw [graphScore_congr (G1 := (G.comap σ).comap τ) (G2 := G.comap (τ.trans σ)) (fun _ _ => Iff.rfl)]
  exact hσmin (τ.trans σ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, symPred_trans hτ hσ⟩)

private def validAutList (w n : Nat) (perm : List Nat) : Bool :=
  perm.length == n &&
  (List.range n).all (fun i => getAt perm i < n && (List.range n).any (fun j => getAt perm j == i)) &&
  (List.range n).all (fun i => (List.range n).all (fun j => edgeBit w (getAt perm i) (getAt perm j) == edgeBit w i j))

private def validAutsList (w n : Nat) (auts : List (List Nat)) : Bool :=
  auts.all (validAutList w n)

private def validSpecs (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) : Bool :=
  specs.all (fun (kind, idx) =>
    (kind == 0 && idx < autsM.length) ||
    (kind == 1 && idx < autsA.length) ||
    (kind == 2 && idx < autsB.length))

private def validFreeEdges (bw : Nat) (fe : List (Nat × Nat)) : Bool :=
  fe.all (fun (u, v) => u < v && v < 24 && isFixed bw u v == none)

private lemma validAutList_spec {w n : Nat} {perm : List Nat} (hv : validAutList w n perm = true) :
    (∀ i < n, getAt perm i < n) ∧
    (∀ i < n, ∃ j < n, getAt perm j = i) ∧
    (∀ i < n, ∀ j < n, edgeBit w (getAt perm i) (getAt perm j) = edgeBit w i j) := by
  unfold validAutList at hv
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨_, h1⟩, h2⟩
  exact ⟨fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2, fun i hi j hj => h2 i hi j hj⟩

private lemma applyPermV_lt_24 {wM wA bw kind : Nat} {perm : List Nat}
    (hv : (kind == 0 && validAutList wM 8 perm) || (kind == 1 && validAutList wA 7 perm) || (kind == 2 && validAutList bw 7 perm) = true) :
    ∃ τ : Equiv.Perm (Fin 24), (∀ x : Fin 24, (τ x).val = applyPermV kind perm x.val) := by
  have hk : (kind = 0 ∧ validAutList wM 8 perm = true) ∨ (kind = 1 ∧ validAutList wA 7 perm = true) ∨ (kind = 2 ∧ validAutList bw 7 perm = true) := by
    by_cases hk0 : kind = 0
    · left; subst hk0; exact ⟨rfl, by simpa using hv⟩
    · by_cases hk1 : kind = 1
      · right; left; subst hk1; exact ⟨rfl, by simpa using hv⟩
      · right; right
        have hbn0 : (kind == 0) = false := beq_false_of_ne hk0
        have hbn1 : (kind == 1) = false := beq_false_of_ne hk1
        rw [hbn0, hbn1] at hv
        simpa using hv
  have hlt : ∀ x : Fin 24, applyPermV kind perm x.val < 24 := by
    intro x
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have h1 := (validAutList_spec h).1
      unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with c1
      · have := h1 (x.val - 2) (by omega); omega
      · exact x.isLt
    · have h1 := (validAutList_spec h).1
      unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with c2
      · have := h1 (x.val - 10) (by omega); omega
      · exact x.isLt
    · have h1 := (validAutList_spec h).1
      unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with c3
      · have := h1 (x.val - 17) (by omega); omega
      · exact x.isLt
  have hsurj : Function.Surjective (fun x : Fin 24 => (⟨applyPermV kind perm x.val, hlt x⟩ : Fin 24)) := by
    intro y
    rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · have h2 := (validAutList_spec h).2.1
      by_cases hy : 2 ≤ y.val ∧ y.val < 10
      · obtain ⟨j, hj8, hj⟩ := h2 (y.val - 2) (by omega)
        refine ⟨⟨2 + j, by omega⟩, Fin.ext ?_⟩
        unfold applyPermV
        simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]; rw [hj]; omega
      · refine ⟨y, Fin.ext ?_⟩
        unfold applyPermV
        simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_neg hy]
    · have h2 := (validAutList_spec h).2.1
      by_cases hy : 10 ≤ y.val ∧ y.val < 17
      · obtain ⟨j, hj7, hj⟩ := h2 (y.val - 10) (by omega)
        refine ⟨⟨10 + j, by omega⟩, Fin.ext ?_⟩
        unfold applyPermV
        simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]; rw [hj]; omega
      · refine ⟨y, Fin.ext ?_⟩
        unfold applyPermV
        simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_neg hy]
    · have h2 := (validAutList_spec h).2.1
      by_cases hy : 17 ≤ y.val ∧ y.val < 24
      · obtain ⟨j, hj7, hj⟩ := h2 (y.val - 17) (by omega)
        refine ⟨⟨17 + j, by omega⟩, Fin.ext ?_⟩
        unfold applyPermV
        simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]; rw [hj]; omega
      · refine ⟨y, Fin.ext ?_⟩
        unfold applyPermV
        simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_neg hy]
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩), fun _ => rfl⟩

private lemma applyPerm_symPred {bw kind : Nat} {perm : List Nat} {τ : Equiv.Perm (Fin 24)}
    (hτ : ∀ x : Fin 24, (τ x).val = applyPermV kind perm x.val)
    (hv : (kind == 0 && validAutList m8Word 8 perm) || (kind == 1 && validAutList aWord 7 perm) || (kind == 2 && validAutList bw 7 perm) = true) :
    SymPred bw τ := by
  have hk : (kind = 0 ∧ validAutList m8Word 8 perm = true) ∨ (kind = 1 ∧ validAutList aWord 7 perm = true) ∨ (kind = 2 ∧ validAutList bw 7 perm = true) := by
    by_cases hk0 : kind = 0
    · left; subst hk0; exact ⟨rfl, by simpa using hv⟩
    · by_cases hk1 : kind = 1
      · right; left; subst hk1; exact ⟨rfl, by simpa using hv⟩
      · right; right
        have hbn0 : (kind == 0) = false := beq_false_of_ne hk0
        have hbn1 : (kind == 1) = false := beq_false_of_ne hk1
        rw [hbn0, hbn1] at hv
        simpa using hv
  rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have ⟨h1, _, h3⟩ := validAutList_spec h
    have hM : ∀ i : Fin 8, (τ ⟨2 + i.val, by omega⟩).val = 2 + getAt perm i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]
    have hA : ∀ i : Fin 7, (τ ⟨10 + i.val, by omega⟩).val = 10 + i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by omega)]
    have hB : ∀ i : Fin 7, (τ ⟨17 + i.val, by omega⟩).val = 17 + i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by omega)]
    refine ⟨Fin.ext (by rw [hτ]; rfl), Fin.ext (by rw [hτ]; rfl),
      fun i => by rw [hM i]; have := h1 i.val i.isLt; omega,
      fun i => by rw [hA i]; omega,
      fun i => by rw [hB i]; omega,
      fun i j => by rw [hM i, hM j]; simp only [Nat.add_sub_cancel_left]; exact h3 i.val i.isLt j.val j.isLt,
      fun i j => by rw [hA i, hA j]; simp only [Nat.add_sub_cancel_left],
      fun i j => by rw [hB i, hB j]; simp only [Nat.add_sub_cancel_left]⟩
  · have ⟨h1, _, h3⟩ := validAutList_spec h
    have hM : ∀ i : Fin 8, (τ ⟨2 + i.val, by omega⟩).val = 2 + i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by omega)]
    have hA : ∀ i : Fin 7, (τ ⟨10 + i.val, by omega⟩).val = 10 + getAt perm i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]
    have hB : ∀ i : Fin 7, (τ ⟨17 + i.val, by omega⟩).val = 17 + i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by omega)]
    refine ⟨Fin.ext (by rw [hτ]; rfl), Fin.ext (by rw [hτ]; rfl),
      fun i => by rw [hM i]; omega,
      fun i => by rw [hA i]; have := h1 i.val i.isLt; omega,
      fun i => by rw [hB i]; omega,
      fun i j => by rw [hM i, hM j]; simp only [Nat.add_sub_cancel_left],
      fun i j => by rw [hA i, hA j]; simp only [Nat.add_sub_cancel_left]; exact h3 i.val i.isLt j.val j.isLt,
      fun i j => by rw [hB i, hB j]; simp only [Nat.add_sub_cancel_left]⟩
  · have ⟨h1, _, h3⟩ := validAutList_spec h
    have hM : ∀ i : Fin 8, (τ ⟨2 + i.val, by omega⟩).val = 2 + i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by omega)]
    have hA : ∀ i : Fin 7, (τ ⟨10 + i.val, by omega⟩).val = 10 + i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_neg (by omega)]
    have hB : ∀ i : Fin 7, (τ ⟨17 + i.val, by omega⟩).val = 17 + getAt perm i.val := fun i => by
      rw [hτ]; unfold applyPermV
      simp only [Nat.reduceBEq, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [if_pos (by omega)]; simp only [Nat.add_sub_cancel_left]
    refine ⟨Fin.ext (by rw [hτ]; rfl), Fin.ext (by rw [hτ]; rfl),
      fun i => by rw [hM i]; omega,
      fun i => by rw [hA i]; omega,
      fun i => by rw [hB i]; have := h1 i.val i.isLt; omega,
      fun i j => by rw [hM i, hM j]; simp only [Nat.add_sub_cancel_left],
      fun i j => by rw [hA i, hA j]; simp only [Nat.add_sub_cancel_left],
      fun i j => by rw [hB i, hB j]; simp only [Nat.add_sub_cancel_left]; exact h3 i.val i.isLt j.val j.isLt⟩

private def lexOk (a0 : Nat → Bool) : List (Nat × Nat) → Prop
  | [] => True
  | (u, v) :: rest => (a0 u = true → a0 v = true) ∧ (a0 u = a0 v → lexOk a0 rest)

private lemma takePairs_lexOk (bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] (a0 : Nat → Bool)
    (kind : Nat) (perm : List Nat) (τ : Equiv.Perm (Fin 24))
    (hτ : ∀ x : Fin 24, (τ x).val = applyPermV kind perm x.val)
    (hSym : SymPred bw τ)
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a0 (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩)) :
    ∀ freeEdges dLim,
      validFreeEdges bw freeEdges = true →
      graphScore G freeEdges ≤ graphScore (G.comap τ) freeEdges →
      lexOk a0 (takePairs kind perm freeEdges dLim)
  | [], _, _, _ => trivial
  | fe, 0, _, _ => by cases fe <;> exact trivial
  | (x, y) :: rest, d + 1, hfe, hlex => by
    unfold validFreeEdges at hfe
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfe
    rcases hfe with ⟨⟨⟨hxy, hy⟩, hfx⟩, hrest_fe⟩
    have hx24 : x < 24 := by omega
    have hau : a0 (ev x y) = decide (G.Adj ⟨x, hx24⟩ ⟨y, hy⟩) := by
      have hm := hmatch x y hxy hy; rw [hfx] at hm; exact hm
    have hneq_xy : (⟨x, hx24⟩ : Fin 24) ≠ ⟨y, hy⟩ := by simp [Fin.ext_iff]; omega
    have hneq_τ : τ ⟨x, hx24⟩ ≠ τ ⟨y, hy⟩ := fun h => hneq_xy (τ.injective h)
    have hne_val : (τ ⟨x, hx24⟩).val ≠ (τ ⟨y, hy⟩).val := Fin.val_ne_of_ne hneq_τ
    have hxy_τ_fx : isFixed bw (min (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val) (max (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val) = none := by
      have hfree_xy := (isFixed_none_iff hxy hy).mp hfx
      have ⟨hb1, hb2, hbM, hbB⟩ := symPred_block_iff hSym
      rw [isFixed_none_iff (by omega) (by have h1 := (τ ⟨x, hx24⟩).isLt; have h2 := (τ ⟨y, hy⟩).isLt; omega)]
      rcases hfree_xy with ⟨h1, h2, h3, h4⟩
      have hτx : (τ ⟨x, hx24⟩).val ≠ 0 := fun h => by
        have hx0 : (τ ⟨x, hx24⟩) = 0 := Fin.ext h
        have h0 : τ 0 = 0 := hSym.1
        rw [← h0] at hx0; exact h1 (congrArg Fin.val (τ.injective hx0))
      have hτy : (τ ⟨y, hy⟩).val ≠ 0 := fun h => by
        have hy0 : (τ ⟨y, hy⟩) = 0 := Fin.ext h
        have h0 : τ 0 = 0 := hSym.1
        rw [← h0] at hy0
        have heqy : y = 0 := congrArg Fin.val (τ.injective hy0)
        omega
      have hmin0 : ¬ min (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val = 0 := by omega
      have hnotM : ¬ (2 ≤ min (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val ∧ max (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val < 10) := by
        intro ⟨hlo, hhi⟩
        have hxM : 2 ≤ (τ ⟨x, hx24⟩).val ∧ (τ ⟨x, hx24⟩).val < 10 := ⟨by omega, by omega⟩
        have hyM : 2 ≤ (τ ⟨y, hy⟩).val ∧ (τ ⟨y, hy⟩).val < 10 := ⟨by omega, by omega⟩
        exact h2 ⟨((hbM ⟨x, hx24⟩).mp hxM).1, ((hbM ⟨y, hy⟩).mp hyM).2⟩
      have hnotA : ¬ (10 ≤ min (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val ∧ max (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val < 17) := by
        intro ⟨hlo, hhi⟩
        have hxa10 : 10 ≤ (τ ⟨x, hx24⟩).val := by omega
        have hya17 : (τ ⟨y, hy⟩).val < 17 := by omega
        have hy17 : y < 17 := by
          by_contra hyge
          exact absurd hya17 (not_lt.mpr ((hbB ⟨y, hy⟩).mpr (by dsimp; omega)))
        exact h3 ⟨(hb2 ⟨x, hx24⟩).mp hxa10, hy17⟩
      have hnotB : ¬ (17 ≤ min (τ ⟨x, hx24⟩).val (τ ⟨y, hy⟩).val) := by
        intro hlo
        exact h4 ((hbB ⟨x, hx24⟩).mp (by omega))
      exact ⟨hmin0, hnotM, hnotA, hnotB⟩
    have hav : a0 (ev (applyPermV kind perm x) (applyPermV kind perm y)) = decide ((G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩) := by
      rw [← hτ ⟨x, hx24⟩, ← hτ ⟨y, hy⟩]
      rcases (by omega : (τ ⟨x, hx24⟩).val < (τ ⟨y, hy⟩).val ∨ (τ ⟨y, hy⟩).val < (τ ⟨x, hx24⟩).val) with hlt | hgt
      · have hm := hmatch _ _ hlt (τ ⟨y, hy⟩).isLt
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hxy_τ_fx
        rw [hxy_τ_fx] at hm; exact hm
      · have hm := hmatch _ _ hgt (τ ⟨x, hx24⟩).isLt
        rw [min_eq_right hgt.le, max_eq_left hgt.le] at hxy_τ_fx
        rw [hxy_τ_fx, ev_comm] at hm
        dsimp only at hm; rw [hm]
        exact decide_eq_decide.mpr (by simp only [SimpleGraph.comap_adj]; exact G.adj_comm _ _)
    have hscore_hd :
        (if G.Adj ⟨x, hx24⟩ ⟨y, hy⟩ then 1 else 0) ≤
        (if (G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩ then 1 else 0) := by
      have h1 := graphScore_lt G rest
      have h2 := graphScore_lt (G.comap τ) rest
      simp only [graphScore, hx24, hy, and_self, ↓reduceDIte] at hlex
      have hl : graphScore G rest < 1 <<< rest.length := h1
      have hr : graphScore (G.comap τ) rest < 1 <<< rest.length := h2
      by_cases hA : G.Adj ⟨x, hx24⟩ ⟨y, hy⟩ <;> by_cases hB : (G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩ <;>
        simp only [hA, hB, ↓reduceIte, Nat.zero_add] at hlex ⊢ <;> omega
    have hscore_tl : (G.Adj ⟨x, hx24⟩ ⟨y, hy⟩ ↔ (G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩) →
        graphScore G rest ≤ graphScore (G.comap τ) rest := by
      intro heq
      simp only [graphScore, hx24, hy, and_self, ↓reduceDIte, propext heq] at hlex
      omega
    unfold takePairs; dsimp only
    by_cases huv : ev x y = ev (applyPermV kind perm x) (applyPermV kind perm y)
    · rw [if_pos (beq_iff_eq.mpr huv)]
      have heq_adj : G.Adj ⟨x, hx24⟩ ⟨y, hy⟩ ↔ (G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩ := by
        rw [← decide_eq_decide, ← hau, ← hav, huv]
      exact takePairs_lexOk bw G a0 kind perm τ hτ hSym hmatch rest (d + 1) hrest_fe (hscore_tl heq_adj)
    · rw [if_neg (mt beq_iff_eq.mp huv)]
      unfold lexOk; constructor
      · intro htu
        rw [hau, decide_eq_true_eq] at htu
        rw [hav]; rw [if_pos htu] at hscore_hd
        by_contra hnc
        have hnf : decide ((G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩) = false := Bool.eq_false_iff.mpr hnc
        have hna : ¬ (G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩ := of_decide_eq_false hnf
        rw [if_neg hna] at hscore_hd; omega
      · intro heq_u
        have heq_adj : G.Adj ⟨x, hx24⟩ ⟨y, hy⟩ ↔ (G.comap τ).Adj ⟨x, hx24⟩ ⟨y, hy⟩ := by
          rw [← decide_eq_decide, ← hau, ← hav, heq_u]
        exact takePairs_lexOk bw G a0 kind perm τ hτ hSym hmatch rest d hrest_fe (hscore_tl heq_adj)

private lemma takePairs_bounds (bw kind : Nat) (perm : List Nat)
    (hSym : (kind == 0 && validAutList m8Word 8 perm) || (kind == 1 && validAutList aWord 7 perm) || (kind == 2 && validAutList bw 7 perm) = true) :
    ∀ freeEdges dLim, validFreeEdges bw freeEdges = true →
      ∀ p ∈ takePairs kind perm freeEdges dLim, p.1 ≠ p.2 ∧ p.1 < 183 ∧ p.2 < 183
  | [], _, _, p, hp => by unfold takePairs at hp; cases hp
  | fe, 0, _, p, hp => by cases fe <;> simp [takePairs] at hp
  | (x, y) :: rest, d + 1, hfe, p, hp => by
    unfold validFreeEdges at hfe
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfe
    rcases hfe with ⟨⟨⟨hxy, hy⟩, hfx⟩, hrest⟩
    have hx24 : x < 24 := by omega
    obtain ⟨τ, hτ⟩ := applyPermV_lt_24 hSym
    have hSp := applyPerm_symPred hτ hSym
    have hfree_xy := (isFixed_none_iff hxy hy).mp hfx
    have hu183 : ev x y < 183 := ev_lt_183 hxy hy hfree_xy
    have hv183 : ev (applyPermV kind perm x) (applyPermV kind perm y) < 183 := by
      rw [← hτ ⟨x, hx24⟩, ← hτ ⟨y, hy⟩]
      have hneq_xy : (⟨x, hx24⟩ : Fin 24) ≠ ⟨y, hy⟩ := by simp [Fin.ext_iff]; omega
      have hneq_τ : τ ⟨x, hx24⟩ ≠ τ ⟨y, hy⟩ := fun h => hneq_xy (τ.injective h)
      have hne_val : (τ ⟨x, hx24⟩).val ≠ (τ ⟨y, hy⟩).val := Fin.val_ne_of_ne hneq_τ
      have ⟨_, hb2, hbM, hbB⟩ := symPred_block_iff hSp
      have hτ0 : ∀ z : Fin 24, z.val ≠ 0 → (τ z).val ≠ 0 := fun z hz h => by
        have hze : τ z = 0 := Fin.ext h
        rw [← hSp.1] at hze
        exact hz (congrArg Fin.val (τ.injective hze))
      rcases (by omega : (τ ⟨x, hx24⟩).val < (τ ⟨y, hy⟩).val ∨ (τ ⟨y, hy⟩).val < (τ ⟨x, hx24⟩).val) with hlt | hgt
      · refine ev_lt_183 hlt (τ ⟨y, hy⟩).isLt ⟨hτ0 ⟨x, hx24⟩ (by dsimp; omega), fun ⟨hm1, hm2⟩ => hfree_xy.2.1 ?_, fun ⟨ha1, ha2⟩ => hfree_xy.2.2.1 ?_, fun hb1 => hfree_xy.2.2.2 ?_⟩
        · exact ⟨((hbM ⟨x, hx24⟩).mp ⟨hm1, by omega⟩).1, ((hbM ⟨y, hy⟩).mp ⟨by omega, hm2⟩).2⟩
        · exact ⟨(hb2 ⟨x, hx24⟩).mp ha1, by by_contra hge; exact absurd ha2 (not_lt.mpr ((hbB ⟨y, hy⟩).mpr (by dsimp; omega)))⟩
        · exact (hbB ⟨x, hx24⟩).mp hb1
      · rw [ev_comm]
        refine ev_lt_183 hgt (τ ⟨x, hx24⟩).isLt ⟨hτ0 ⟨y, hy⟩ (by dsimp; omega), fun ⟨hm1, hm2⟩ => hfree_xy.2.1 ?_, fun ⟨ha1, ha2⟩ => hfree_xy.2.2.1 ?_, fun hb1 => hfree_xy.2.2.2 ?_⟩
        · exact ⟨((hbM ⟨x, hx24⟩).mp ⟨by omega, hm2⟩).1, ((hbM ⟨y, hy⟩).mp ⟨hm1, by omega⟩).2⟩
        · exact ⟨(hb2 ⟨x, hx24⟩).mp (by omega), by by_contra hge; exact absurd (by omega : (τ ⟨y, hy⟩).val < 17) (not_lt.mpr ((hbB ⟨y, hy⟩).mpr (by dsimp; omega)))⟩
        · exact (hbB ⟨x, hx24⟩).mp (by omega)
    unfold takePairs at hp; dsimp only at hp
    split at hp
    · exact takePairs_bounds bw kind perm hSym rest (d + 1) hrest p hp
    · rename_i hne
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨mt beq_iff_eq.mpr hne, hu183, hv183⟩
      · exact takePairs_bounds bw kind perm hSym rest d hrest p hmem

private def chainAssign (a0 : Nat → Bool) : Bool → List (Nat × Nat) → Nat → Nat → Bool
  | _, [], _, x => a0 x
  | prev, (u, v) :: rest, nv, x =>
    match rest with
    | [] => a0 x
    | _ :: _ =>
      if x == nv then prev && (a0 u == a0 v)
      else chainAssign a0 (prev && (a0 u == a0 v)) rest (nv + 1) x

private lemma symChain_snd_ge : ∀ po ps n, n ≤ (symChain po ps n).2
  | _, [], n => Nat.le_refl n
  | _, [_], n => Nat.le_refl n
  | po, _ :: c :: cs, n => by
    unfold symChain; dsimp only
    have := symChain_snd_ge (some n) (c :: cs) (n + 1)
    cases hsc : symChain (some n) (c :: cs) (n + 1) with
    | mk _ nv' => rw [hsc] at this; dsimp only at this ⊢; omega

private lemma chainAssign_lt {a0 : Nat → Bool} :
    ∀ prev ps nv x, x < nv → chainAssign a0 prev ps nv x = a0 x
  | _, [], _, _, _ => rfl
  | prev, (u, v) :: rest, nv, x, hlt => by
    unfold chainAssign
    cases rest with
    | nil => rfl
    | cons _ _ =>
      dsimp only
      rw [if_neg (mt beq_iff_eq.mp (by omega))]
      exact chainAssign_lt (prev && (a0 u == a0 v)) _ (nv + 1) x (by omega)

private lemma symChain_cons2_snd (po : Option Nat) (u v : Nat) (x : Nat × Nat) (xs : List (Nat × Nat)) (nv : Nat) :
    (symChain po ((u, v) :: x :: xs) nv).2 = (symChain (some nv) (x :: xs) (nv + 1)).2 := by
  simp [symChain]

private def pnegOf : Option Nat → Nat
  | none => 0
  | some e => 1 <<< e

private lemma symChain_sound (a0 a : Nat → Bool)
    (hagree_low : ∀ x, x < 183 → a x = a0 x) :
    ∀ (po : Option Nat) (qs : List (Nat × Nat)) (nv : Nat) (prev : Bool),
      (∀ q ∈ qs, q.1 ≠ q.2 ∧ q.1 < 183 ∧ q.2 < 183) →
      197 ≤ nv →
      (match po with
       | none => prev = true
       | some e => 197 ≤ e ∧ e < nv ∧ (a e = true → prev = true)) →
      (prev = true → lexOk a0 qs) →
      (∀ x, nv ≤ x → x < (symChain po qs nv).2 → a x = chainAssign a0 prev qs nv x) →
      ∀ cl ∈ (symChain po qs nv).1, validCl a cl
  | _, [], _, _, _, _, _, _, _ => by simp [symChain]
  | po, (u, v) :: rest, nv, prev, hqlt, hnv, hpo, hlex, ha_win => by
    have hmem0 := hqlt (u, v) List.mem_cons_self
    dsimp only at hmem0
    obtain ⟨huv_ne, hu183, hv183⟩ := hmem0
    have hau : a u = a0 u := hagree_low u hu183
    have hav : a v = a0 v := hagree_low v hv183
    let pneg : Nat := pnegOf po
    have hpneg_low : ∀ z, z < 197 → pneg.testBit z = false := by
      intro z hz
      cases po with
      | none => simp [pneg, pnegOf]
      | some e =>
        have he : 197 ≤ e := hpo.1
        dsimp [pneg, pnegOf]; exact testBit_one_shl_ne (by omega)
    have hpneg_ge : ∀ z, nv ≤ z → pneg.testBit z = false := by
      intro z hz
      cases po with
      | none => simp [pneg, pnegOf]
      | some e =>
        have he : e < nv := hpo.2.1
        dsimp [pneg, pnegOf]; exact testBit_one_shl_ne (by omega)
    have hpo_neg : ¬ prev = true → ∃ e, pneg = 1 <<< e ∧ a e = false := by
      intro hpr
      cases po with
      | none => simp at hpo; exact absurd hpo hpr
      | some e => exact ⟨e, rfl, Bool.eq_false_iff.mpr fun h => hpr (hpo.2.2 h)⟩
    have hdis0 : (1 <<< v : Nat) &&& (pneg ||| 1 <<< u) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_or]
      by_cases hjv : v = j
      · subst hjv; rw [testBit_one_shl_self, hpneg_low v (by omega), testBit_one_shl_ne huv_ne]; rfl
      · rw [testBit_one_shl_ne hjv, Bool.false_and]
    have hc0 : validCl a (1 <<< v, pneg ||| 1 <<< u) := by
      refine ⟨hdis0, ?_⟩
      by_cases hpr : prev = true
      · have himp := (hlex hpr).1
        by_cases hu : a0 u = false
        · exact ⟨u, Or.inr ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.or_true], by rw [hau, hu]⟩⟩
        · have hut : a0 u = true := Bool.eq_true_of_not_eq_false hu
          exact ⟨v, Or.inl ⟨testBit_one_shl_self _, by rw [hav, himp hut]⟩⟩
      · obtain ⟨e, hpv, he⟩ := hpo_neg hpr
        exact ⟨e, Or.inr ⟨by rw [Nat.testBit_or, hpv, testBit_one_shl_self, Bool.true_or], he⟩⟩
    cases rest with
    | nil =>
      intro cl hcl; unfold symChain at hcl; dsimp only at hcl
      simp only [List.mem_singleton] at hcl; subst hcl
      cases po with
      | none => exact hc0
      | some _ => exact hc0
    | cons hd tl =>
      have hsc_ge := symChain_snd_ge (some nv) (hd :: tl) (nv + 1)
      have ha_nv : a nv = (prev && (a0 u == a0 v)) := by
        have hlt : nv < (symChain po ((u, v) :: hd :: tl) nv).2 := by
          rw [symChain_cons2_snd]; omega
        rw [ha_win nv (Nat.le_refl _) hlt]
        simp [chainAssign]
      have hdis1 : (1 <<< nv : Nat) &&& (pneg ||| 1 <<< u ||| 1 <<< v) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_or, Nat.testBit_or]
        by_cases hj : nv = j
        · subst hj
          rw [testBit_one_shl_self, hpneg_ge nv (Nat.le_refl _), testBit_one_shl_ne (by omega), testBit_one_shl_ne (by omega)]
          rfl
        · rw [testBit_one_shl_ne hj, Bool.false_and]
      have hc1 : validCl a (1 <<< nv, pneg ||| 1 <<< u ||| 1 <<< v) := by
        refine ⟨hdis1, ?_⟩
        by_cases hpr : prev = true
        · by_cases hu : a0 u = false
          · exact ⟨u, Or.inr ⟨by rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl_self, Bool.or_true, Bool.true_or], by rw [hau, hu]⟩⟩
          · by_cases hv : a0 v = false
            · exact ⟨v, Or.inr ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.or_true], by rw [hav, hv]⟩⟩
            · have hut : a0 u = true := Bool.eq_true_of_not_eq_false hu
              have hvt : a0 v = true := Bool.eq_true_of_not_eq_false hv
              exact ⟨nv, Or.inl ⟨testBit_one_shl_self _, by rw [ha_nv, hpr, hut, hvt]; rfl⟩⟩
        · obtain ⟨e, hpv, he⟩ := hpo_neg hpr
          exact ⟨e, Or.inr ⟨by rw [Nat.testBit_or, Nat.testBit_or, hpv, testBit_one_shl_self, Bool.true_or, Bool.true_or], he⟩⟩
      have hdis2 : (1 <<< u ||| 1 <<< v ||| 1 <<< nv : Nat) &&& pneg = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hj : j < 197
        · rw [hpneg_low j hj, Bool.and_false]
        · rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl_ne (by omega), testBit_one_shl_ne (by omega)]
          simp only [Bool.false_or]
          by_cases hjn : nv = j
          · subst hjn; rw [testBit_one_shl_self, hpneg_ge nv (Nat.le_refl _)]; rfl
          · rw [testBit_one_shl_ne hjn, Bool.false_and]
      have hc2 : validCl a ((1 <<< u ||| 1 <<< v ||| 1 <<< nv), pneg) := by
        refine ⟨hdis2, ?_⟩
        by_cases hpr : prev = true
        · by_cases hu : a0 u = true
          · exact ⟨u, Or.inl ⟨by rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl_self, Bool.true_or, Bool.true_or], by rw [hau, hu]⟩⟩
          · by_cases hv : a0 v = true
            · exact ⟨v, Or.inl ⟨by rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl_self, Bool.or_true, Bool.true_or], by rw [hav, hv]⟩⟩
            · have huf : a0 u = false := Bool.eq_false_iff.mpr hu
              have hvf : a0 v = false := Bool.eq_false_iff.mpr hv
              exact ⟨nv, Or.inl ⟨by rw [Nat.testBit_or, testBit_one_shl_self, Bool.or_true], by rw [ha_nv, hpr, huf, hvf]; rfl⟩⟩
        · obtain ⟨e, hpv, he⟩ := hpo_neg hpr
          exact ⟨e, Or.inr ⟨by rw [hpv, testBit_one_shl_self], he⟩⟩
      have hrest_lex : (prev && (a0 u == a0 v)) = true → lexOk a0 (hd :: tl) := by
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact (hlex h.1).2 h.2
      have hrest_win : ∀ x, nv + 1 ≤ x → x < (symChain (some nv) (hd :: tl) (nv + 1)).2 →
          a x = chainAssign a0 (prev && (a0 u == a0 v)) (hd :: tl) (nv + 1) x := by
        intro x hx1 hx2
        have hlt_outer : x < (symChain po ((u, v) :: hd :: tl) nv).2 := by
          rw [symChain_cons2_snd]; exact hx2
        rw [ha_win x (by omega) hlt_outer]
        dsimp only [chainAssign]; rw [if_neg (mt beq_iff_eq.mp (by omega))]
      have hrest_cl := symChain_sound a0 a hagree_low (some nv) (hd :: tl) (nv + 1) (prev && (a0 u == a0 v))
        (fun q hq => hqlt q (List.mem_cons_of_mem _ hq)) (by omega)
        ⟨hnv, by omega, fun h => by rw [ha_nv] at h; exact h⟩ hrest_lex hrest_win
      intro cl hcl
      unfold symChain at hcl; dsimp only at hcl
      cases hsc : symChain (some nv) (hd :: tl) (nv + 1) with
      | mk more nv' =>
        rw [hsc] at hcl hrest_cl; dsimp only at hcl
        simp only [List.mem_cons] at hcl
        rcases hcl with rfl | rfl | rfl | hmem
        · cases po with | none => exact hc0 | some _ => exact hc0
        · cases po with | none => exact hc1 | some _ => exact hc1
        · cases po with | none => exact hc2 | some _ => exact hc2
        · exact hrest_cl cl hmem

private def symAssign (a0 : Nat → Bool) (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (dLim : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, x => a0 x
  | (kind, idx) :: rest, nv, x =>
    let auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    let perm := getAutList auts idx
    let pairs := takePairs kind perm freeEdges dLim
    let nv' := (symChain none pairs nv).2
    if x < nv' then chainAssign a0 true pairs nv x
    else symAssign a0 autsM autsA autsB freeEdges dLim rest nv' x

private lemma symAssign_lt {a0 : Nat → Bool} {autsM autsA autsB : List (List Nat)}
    {freeEdges : List (Nat × Nat)} {dLim : Nat} :
    ∀ specs nv x, x < nv → symAssign a0 autsM autsA autsB freeEdges dLim specs nv x = a0 x
  | [], _, _, _ => rfl
  | (kind, idx) :: rest, nv, x, hlt => by
    unfold symAssign; dsimp only
    by_cases hx : x < (symChain none (takePairs kind (getAutList (if kind == 0 then autsM else if kind == 1 then autsA else autsB) idx) freeEdges dLim) nv).2
    · rw [if_pos hx]; exact chainAssign_lt true _ nv x hlt
    · exact absurd hlt (not_lt.mpr (le_trans (symChain_snd_ge none _ nv) (not_lt.mp hx)))

private lemma getAutList_mem {auts : List (List Nat)} {idx : Nat} (h : idx < auts.length) :
    getAutList auts idx ∈ auts := by
  induction auts generalizing idx with
  | nil => simp at h
  | cons a bs ih =>
    cases idx with
    | zero => exact List.mem_cons_self
    | succ k => exact List.mem_cons_of_mem _ (ih (by simp at h; omega))

private lemma symClauses_sound (bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (a0 : Nat → Bool)
    (autsM autsA autsB : List (List Nat)) (freeEdges : List (Nat × Nat))
    (hmM : validAutsList m8Word 8 autsM = true)
    (hmA : validAutsList aWord 7 autsA = true)
    (hmB : validAutsList bw 7 autsB = true)
    (hfe : validFreeEdges bw freeEdges = true)
    (hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a0 (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩))
    (hlex : ∀ τ : Equiv.Perm (Fin 24), SymPred bw τ → graphScore G freeEdges ≤ graphScore (G.comap τ) freeEdges) :
    ∀ specs nv a,
      validSpecs autsM autsA autsB specs = true →
      197 ≤ nv →
      (∀ x, x < 183 → a x = a0 x) →
      (∀ x, nv ≤ x → a x = symAssign a0 autsM autsA autsB freeEdges 12 specs nv x) →
      ∀ cl ∈ symClauses autsM autsA autsB freeEdges 12 specs nv, validCl a cl
  | [], _, _, _, _, _, _ => by simp [symClauses]
  | (kind, idx) :: rest, nv, a, hsp, hnv, hlow, hwin => by
    unfold validSpecs at hsp
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsp
    rcases hsp with ⟨hk_idx, hrest_sp⟩
    set auts := if kind == 0 then autsM else if kind == 1 then autsA else autsB
    set perm := getAutList auts idx
    set pairs := takePairs kind perm freeEdges 12
    have hperm_ok : (kind == 0 && validAutList m8Word 8 perm) ||
        (kind == 1 && validAutList aWord 7 perm) ||
        (kind == 2 && validAutList bw 7 perm) = true := by
      rcases hk_idx with (⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩
      · simp [auts, perm, List.all_eq_true.mp hmM _ (getAutList_mem h)]
      · simp [auts, perm, List.all_eq_true.mp hmA _ (getAutList_mem h)]
      · simp [auts, perm, List.all_eq_true.mp hmB _ (getAutList_mem h)]
    obtain ⟨τ, hτ⟩ := applyPermV_lt_24 hperm_ok
    have hSp := applyPerm_symPred hτ hperm_ok
    have hp_lex : lexOk a0 pairs := takePairs_lexOk bw G a0 kind perm τ hτ hSp hmatch freeEdges 12 hfe (hlex τ hSp)
    have hp_lt : ∀ p ∈ pairs, p.1 ≠ p.2 ∧ p.1 < 183 ∧ p.2 < 183 :=
      takePairs_bounds bw kind perm hperm_ok freeEdges 12 hfe
    have hsc1 : ∀ cl ∈ (symChain none pairs nv).1, validCl a cl := by
      refine symChain_sound a0 a hlow none pairs nv true hp_lt hnv rfl (fun _ => hp_lex) ?_
      intro x hx1 hx2
      rw [hwin x hx1]; unfold symAssign; dsimp only; rw [if_pos hx2]
    have hnv'_ge : nv ≤ (symChain none pairs nv).2 := symChain_snd_ge none pairs nv
    have hrest_win : ∀ x, (symChain none pairs nv).2 ≤ x →
        a x = symAssign a0 autsM autsA autsB freeEdges 12 rest (symChain none pairs nv).2 x := by
      intro x hx
      rw [hwin x (le_trans hnv'_ge hx)]
      change (let auts' := auts; let perm' := perm; let pairs' := pairs; let nv' := (symChain none pairs' nv).2;
        if x < nv' then chainAssign a0 true pairs' nv x else symAssign a0 autsM autsA autsB freeEdges 12 rest nv' x) = _
      rw [if_neg (not_lt.mpr hx)]
    have hsc2 := symClauses_sound bw G a0 autsM autsA autsB freeEdges hmM hmA hmB hfe hmatch hlex rest (symChain none pairs nv).2 a hrest_sp (le_trans hnv hnv'_ge) hlow hrest_win
    unfold symClauses; dsimp only
    cases hsc : symChain none pairs nv with
    | mk cls nv' =>
      intro cl hcl
      rw [hsc] at hsc1 hsc2
      rcases List.mem_append.mp hcl with h1 | h2
      · exact hsc1 cl h1
      · exact hsc2 cl h2

private lemma m8_i4_has_witness :
    ∀ a : Fin 8, ∃ b c : Fin 8, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      edgeBit m8Word a.val b.val = false ∧
      edgeBit m8Word a.val c.val = false ∧
      edgeBit m8Word b.val c.val = false := by
  decide

private theorem refute_core (bw : Nat)
    (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (outL : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (outR : ∀ S ⊆ Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (hLdeg : ∀ v : Fin 24, v.val < 10 →
      (Finset.univ.filter (fun u : Fin 24 => u.val < 10 ∧ G.Adj v u)).card ≤ 4 ∧
      7 ≤ G.degree v ∧
      (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj v u)).card ≤ 8)
    (hRdeg : ∀ u : Fin 24, 10 ≤ u.val →
      5 ≤ (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val ∧ G.Adj u v)).card ∧
      (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card ≤ 8 ∧
      2 ≤ (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card ∧
      8 ≤ G.degree u)
    (h01R : (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3)
    (h01 : G.Adj 0 1)
    (h0M : ∀ i : Fin 8, ¬ G.Adj 0 ⟨2 + i.val, by omega⟩)
    (h0A : ∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩)
    (h0B : ∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩)
    (hM8 : ∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ edgeBit m8Word i.val j.val = true))
    (hA7 : ∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ edgeBit aWord i.val j.val = true))
    (hB7 : ∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ edgeBit bw i.val j.val = true))
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (freeEdges : List (Nat × Nat)) (cube : List (Nat × Nat × Bool))
    (hlex : ∀ τ : Equiv.Perm (Fin 24), SymPred bw τ → graphScore G freeEdges ≤ graphScore (G.comap τ) freeEdges)
    (hcube : ∀ p ∈ cube, ∃ (h1 : p.1 < p.2.1) (h2 : p.2.1 < 24), decide (G.Adj ⟨p.1, Nat.lt_trans h1 h2⟩ ⟨p.2.1, h2⟩) = p.2.2)
    (hmM : validAutsList m8Word 8 autsM = true)
    (hmA : validAutsList aWord 7 autsA = true)
    (hmB : validAutsList bw 7 autsB = true)
    (hsp : validSpecs autsM autsA autsB specs = true)
    (hfe : validFreeEdges bw freeEdges = true)
    {depth bits mask perChunkM1 steps fuel : Nat} {packedTags chunks : List Nat}
    (hchk : checkCore bw autsM autsA autsB specs freeEdges cube depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  let a0 : Nat → Bool := fun n =>
    if h : n < 8 then decide (G.Adj 1 ⟨2 + n, by omega⟩)
    else if h2 : n < 134 then decide (G.Adj ⟨1 + (n - 8) / 14, by omega⟩ ⟨10 + (n - 8) % 14, by omega⟩)
    else if h3 : n < 183 then decide (G.Adj ⟨10 + (n - 134) / 7, by omega⟩ ⟨17 + (n - 134) % 7, by omega⟩)
    else if h4 : n < 190 then
      decide (countTrue (fun k => if hk : k < 7 then decide (G.Adj ⟨10 + (n - 183), by omega⟩ ⟨17 + k, by omega⟩) else false) 7 < 6 - degWordAux aWord (n - 183) 7)
    else if h5 : n < 197 then
      decide (countTrue (fun k => if hk : k < 7 then decide (G.Adj ⟨17 + (n - 190), by omega⟩ ⟨10 + k, by omega⟩) else false) 7 < 6 - degWordAux bw (n - 190) 7)
    else false
  let a : Nat → Bool := symAssign a0 autsM autsA autsB freeEdges 12 specs 197
  have ha_low : ∀ x, x < 197 → a x = a0 x := fun x hx => symAssign_lt specs 197 x hx
  have ha_suA : ∀ i : Fin 7, a (183 + i.val) =
      decide (countTrue (fun k => if h : k < 7 then decide (G.Adj ⟨10 + i.val, by omega⟩ ⟨17 + k, by omega⟩) else false) 7 < 6 - degWordAux aWord i.val 7) := by
    intro i; rw [ha_low (183 + i.val) (by omega)]
    dsimp [a0]; split_ifs <;> try omega
    simp only [Nat.add_sub_cancel_left]
  have ha_suB : ∀ i : Fin 7, a (190 + i.val) =
      decide (countTrue (fun k => if h : k < 7 then decide (G.Adj ⟨17 + i.val, by omega⟩ ⟨10 + k, by omega⟩) else false) 7 < 6 - degWordAux bw i.val 7) := by
    intro i; rw [ha_low (190 + i.val) (by omega)]
    dsimp [a0]; split_ifs <;> try omega
    simp only [Nat.add_sub_cancel_left]
  have hmatch0 : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a0 (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩) := by
    intro u v huv hv
    cases hfx : isFixed bw u v with
    | some b =>
      unfold isFixed at hfx; rw [min_eq_left huv.le, max_eq_right huv.le] at hfx; dsimp only at hfx
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfx
      split_ifs at hfx with h1 h2 h3 h4 h5 h6 h7
      · simp at hfx; subst b; subst h1; subst h2; exact (decide_eq_true h01).symm
      · simp at hfx; subst b; subst h1
        have := h0M ⟨v - 2, by omega⟩
        have hveq : (⟨2 + (v - 2), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [hveq] at this; exact (decide_eq_false this).symm
      · simp at hfx; subst b; subst h1
        have := h0A ⟨v - 10, by omega⟩
        have hveq : (⟨10 + (v - 10), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [hveq] at this; exact (decide_eq_true this).symm
      · simp at hfx; subst b; subst h1
        have := h0B ⟨v - 17, by omega⟩
        have hveq : (⟨17 + (v - 17), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [hveq] at this; exact (decide_eq_false this).symm
      · injection hfx with hb; subst hb
        have h := hM8 ⟨u - 2, by omega⟩ ⟨v - 2, by omega⟩ (by simp; omega)
        have hueq : (⟨2 + (u - 2), by omega⟩ : Fin 24) = ⟨u, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨2 + (v - 2), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [hueq, hveq] at h; dsimp only at h
        cases h_eb : edgeBit m8Word (u - 2) (v - 2)
        · exact (decide_eq_false (mt h.mp (by rw [h_eb]; decide))).symm
        · exact (decide_eq_true (h.mpr h_eb)).symm
      · injection hfx with hb; subst hb
        have h := hA7 ⟨u - 10, by omega⟩ ⟨v - 10, by omega⟩ (by simp; omega)
        have hueq : (⟨10 + (u - 10), by omega⟩ : Fin 24) = ⟨u, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨10 + (v - 10), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [hueq, hveq] at h; dsimp only at h
        cases h_eb : edgeBit aWord (u - 10) (v - 10)
        · exact (decide_eq_false (mt h.mp (by rw [h_eb]; decide))).symm
        · exact (decide_eq_true (h.mpr h_eb)).symm
      · injection hfx with hb; subst hb
        have h := hB7 ⟨u - 17, by omega⟩ ⟨v - 17, by omega⟩ (by simp; omega)
        have hueq : (⟨17 + (u - 17), by omega⟩ : Fin 24) = ⟨u, by omega⟩ := Fin.ext (by simp; omega)
        have hveq : (⟨17 + (v - 17), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [hueq, hveq] at h; dsimp only at h
        cases h_eb : edgeBit bw (u - 17) (v - 17)
        · exact (decide_eq_false (mt h.mp (by rw [h_eb]; decide))).symm
        · exact (decide_eq_true (h.mpr h_eb)).symm
    | none =>
      have hfree := (isFixed_none_iff huv hv).mp hfx
      unfold ev; rw [min_eq_left huv.le, max_eq_right huv.le]; dsimp only
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      split_ifs with h1 h2
      · rcases h1 with ⟨⟨rfl, _⟩, _⟩
        dsimp [a0]; split_ifs <;> try omega
        have heq2 : (⟨2 + (v - 2), by omega⟩ : Fin 24) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
        rw [heq2]
      · dsimp [a0]; split_ifs <;> try omega
        have he1 : (⟨1 + (8 + (u - 1) * 14 + (v - 10) - 8) / 14, by omega⟩ : Fin 24) = ⟨u, by omega⟩ :=
          Fin.ext (by simp; omega)
        have he2 : (⟨10 + (8 + (u - 1) * 14 + (v - 10) - 8) % 14, by omega⟩ : Fin 24) = ⟨v, hv⟩ :=
          Fin.ext (by simp; omega)
        rw [he1, he2]
      · dsimp [a0]; split_ifs <;> try omega
        have he1 : (⟨10 + (134 + (u - 10) * 7 + (v - 17) - 134) / 7, by omega⟩ : Fin 24) = ⟨u, by omega⟩ :=
          Fin.ext (by simp; omega)
        have he2 : (⟨17 + (134 + (u - 10) * 7 + (v - 17) - 134) % 7, by omega⟩ : Fin 24) = ⟨v, hv⟩ :=
          Fin.ext (by simp; omega)
        rw [he1, he2]
  have hmatch : ∀ u v (huv : u < v) (hv : v < 24),
      (match isFixed bw u v with | some b => b | none => a (ev u v)) = decide (G.Adj ⟨u, by omega⟩ ⟨v, hv⟩) := by
    intro u v huv hv
    cases hfx : isFixed bw u v with
    | some b => have hm := hmatch0 u v huv hv; rw [hfx] at hm; exact hm
    | none =>
      have hfree := (isFixed_none_iff huv hv).mp hfx
      have hlt : ev u v < 183 := ev_lt_183 huv hv hfree
      rw [ha_low (ev u v) (by omega)]
      have hm := hmatch0 u v huv hv; rw [hfx] at hm; exact hm
  have hsym : ∀ cl ∈ symClauses autsM autsA autsB freeEdges 12 specs 197, validCl a cl :=
    symClauses_sound bw G a0 autsM autsA autsB freeEdges hmM hmA hmB hfe hmatch0 hlex specs 197 a hsp (le_refl _) (fun x hx => ha_low x (by omega)) (fun _ _ => rfl)
  have hdec : ∀ tag cl, decodeOne bw (symClauses autsM autsA autsB freeEdges 12 specs 197) cube tag = some cl → validCl a cl := by
    intro tag cl hd
    unfold decodeOne at hd
    split at hd
    · exact decodeK4_sound bw a G hK4 hmatch hd
    · exact decodeI5_sound bw a G hI5 hmatch hd
    · exact decodeI4R_sound bw a G outR hmatch hd
    · exact decodeCombSub_sound bw a G hK4 outL outR hLdeg hRdeg h01R hmatch ha_suA ha_suB _ _ _ _ hd
    · exact hsym cl (getClAt_mem hd)
    · exact decodeCube_sound bw a G hmatch cube hcube hd
    · cases hd
  unfold checkCore at hchk
  dsimp only at hchk
  cases packedTags with
  | nil => simp at hchk
  | cons w0 ws =>
    dsimp only at hchk
    cases h0 : decodeOne bw (symClauses autsM autsA autsB freeEdges 12 specs 197) cube (w0 % 4294967296) with
    | none => rw [h0] at hchk; cases hchk
    | some c0 =>
      rw [h0] at hchk; dsimp only at hchk
      cases hl : loadPackedTags bw (symClauses autsM autsA autsB freeEdges 12 specs 197) cube (w0 :: ws) (BTree.mkD c0 depth) 0 with
      | none => rw [hl] at hchk; cases hchk
      | some t =>
        rw [hl] at hchk; dsimp only at hchk
        have hall : t.All (validCl a) :=
          loadPackedTags_all hdec (w0 :: ws) (BTree.mkD c0 depth) 0 t (BTree.all_mkD (hdec _ c0 h0) depth) hl
        exact runSteps_sound steps t (.mk 0 0 chunks) fuel hall hchk

private def autsM_g : List (List Nat) := [[0,1,2,3,4,5,6,7], [0,1,3,2,4,6,5,7], [1,0,2,3,7,5,6,4], [1,0,3,2,7,6,5,4], [2,3,0,1,5,4,7,6], [2,3,1,0,5,7,4,6], [3,2,0,1,6,4,7,5], [3,2,1,0,6,7,4,5]]
private def autsA_g : List (List Nat) := [[0,1,2,3,4,5,6], [0,2,1,4,3,6,5]]
private def freeEdges_g : List (Nat × Nat) := [(10,17), (11,17), (12,17), (13,17), (14,17), (15,17), (16,17), (2,17), (3,17), (4,17), (5,17), (6,17), (7,17), (8,17), (9,17), (1,17), (10,18), (11,18), (12,18), (13,18), (14,18), (15,18), (16,18), (2,18), (3,18), (4,18), (5,18), (6,18), (7,18), (8,18), (9,18), (1,18), (10,19), (11,19), (12,19), (13,19), (14,19), (15,19), (16,19), (2,19), (3,19), (4,19), (5,19), (6,19), (7,19), (8,19), (9,19), (1,19), (10,20), (11,20), (12,20), (13,20), (14,20), (15,20), (16,20), (2,20), (3,20), (4,20), (5,20), (6,20), (7,20), (8,20), (9,20), (1,20), (10,21), (11,21), (12,21), (13,21), (14,21), (15,21), (16,21), (2,21), (3,21), (4,21), (5,21), (6,21), (7,21), (8,21), (9,21), (1,21), (10,22), (11,22), (12,22), (13,22), (14,22), (15,22), (16,22), (2,22), (3,22), (4,22), (5,22), (6,22), (7,22), (8,22), (9,22), (1,22), (10,23), (11,23), (12,23), (13,23), (14,23), (15,23), (16,23), (2,23), (3,23), (4,23), (5,23), (6,23), (7,23), (8,23), (9,23), (1,23), (2,10), (3,10), (4,10), (5,10), (6,10), (7,10), (8,10), (9,10), (1,10), (2,11), (3,11), (4,11), (5,11), (6,11), (7,11), (8,11), (9,11), (1,11), (2,12), (3,12), (4,12), (5,12), (6,12), (7,12), (8,12), (9,12), (1,12), (2,13), (3,13), (4,13), (5,13), (6,13), (7,13), (8,13), (9,13), (1,13), (2,14), (3,14), (4,14), (5,14), (6,14), (7,14), (8,14), (9,14), (1,14), (2,15), (3,15), (4,15), (5,15), (6,15), (7,15), (8,15), (9,15), (1,15), (2,16), (3,16), (4,16), (5,16), (6,16), (7,16), (8,16), (9,16), (1,16), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9)]

private theorem hmM_g : validAutsList m8Word 8 autsM_g = true := by decide
private theorem hmA_g : validAutsList aWord 7 autsA_g = true := by decide
private theorem hfe_0 : validFreeEdges 0 freeEdges_g = true := by decide

private theorem hfe_all (bw : Nat) : validFreeEdges bw freeEdges_g = true := by
  have h0 := hfe_0
  unfold validFreeEdges at h0 ⊢
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0 ⊢
  intro p hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := h0 p hp
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [isFixed_none_iff h1 h2] at h3 ⊢
  exact h3

private lemma filter_card_eq_of_equiv_loc {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) {S : Finset α} (hS : ∀ x, σ x ∈ S ↔ x ∈ S)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x ↔ Q (σ x)) :
    (S.filter P).card = (S.filter Q).card := by
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(hS x).mpr hx'.1, (hPQ x).mp hx'.2⟩
  · intro a _ b _ h; exact σ.injective h
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    refine ⟨σ.symm y, Finset.mem_filter.mpr ⟨(hS (σ.symm y)).mp (by simpa using hy'.1), ?_⟩, by simp⟩
    exact (hPQ (σ.symm y)).mpr (by simpa using hy'.2)

private lemma degree_comap_loc {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] (σ : Equiv.Perm α) (v : α) :
    (G.comap σ).degree v = G.degree (σ v) := by
  rw [← G.card_neighborFinset_eq_degree, ← (G.comap σ).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hx
  · intro a _ b _ h; exact σ.injective h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨σ.symm y, (SimpleGraph.mem_neighborFinset _ _ _).mpr (by simpa using hy), by simp⟩

private lemma isNClique_comap_loc {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) {k : ℕ} {S : Finset α}
    (h : (G.comap f).IsNClique k S) : G.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact h.1 ha hb (fun hab => hxy (congrArg f hab))

private lemma isNClique_compl_comap_loc {α β : Type*} {G : SimpleGraph β} (f : α ↪ β) {k : ℕ} {S : Finset α}
    (h : (G.comap f)ᶜ.IsNClique k S) : Gᶜ.IsNClique k (S.map f) := by
  refine ⟨fun x hx y hy hxy => ?_, by rw [Finset.card_map]; exact h.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have hne : a ≠ b := fun hab => hxy (congrArg f hab)
  have hadj := h.1 ha hb hne
  rw [SimpleGraph.compl_adj] at hadj ⊢
  exact ⟨hxy, hadj.2⟩

private def CaseProp (w : Nat) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ 7 ≤ G.degree v ∧ (R.filter (G.Adj v)).card ≤ 8) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  G.Adj 0 1 → (∀ i : Fin 8, ¬ G.Adj 0 ⟨2 + i.val, by omega⟩) →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) → (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (206327905 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1714691 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

private def CaseOblig (w : Nat) (cube : List (Nat × Nat × Bool)) : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ 7 ≤ G.degree v ∧ (R.filter (G.Adj v)).card ≤ 8) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  G.Adj 0 1 → (∀ i : Fin 8, ¬ G.Adj 0 ⟨2 + i.val, by omega⟩) →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) → (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (206327905 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1714691 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ τ : Equiv.Perm (Fin 24), SymPred w τ → graphScore G freeEdges_g ≤ graphScore (G.comap τ) freeEdges_g) →
  (∀ p ∈ cube, ∃ (h1 : p.1 < p.2.1) (h2 : p.2.1 < 24), decide (G.Adj ⟨p.1, Nat.lt_trans h1 h2⟩ ⟨p.2.1, h2⟩) = p.2.2) →
  False

private lemma edgeBit_of_lt {w i j : Nat} (hij : i < j) :
    edgeBit w i j = w.testBit (j * (j - 1) / 2 + i) := by
  unfold edgeBit
  have hne : (i != j) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij)
  rw [hne, Bool.true_and, Nat.max_eq_right hij.le, Nat.min_eq_left hij.le]

private lemma caseProp_of_caseOblig (w : Nat) (h : CaseOblig w []) : CaseProp w := by
  classical
  intro G _ hK4 hI5 L R noTri outR hLdeg hRdeg h01R h01 h0M h0A h0B hM8 hA7 hB7
  obtain ⟨σ, hσ, hlex⟩ := exists_lexmin_orbit w G freeEdges_g
  have hσ0 := hσ.1
  have hσ1 := hσ.2.1
  have hσM := hσ.2.2.1
  have hσA := hσ.2.2.2.1
  have hσB := hσ.2.2.2.2.1
  have hσ_m := hσ.2.2.2.2.2.1
  have hσ_a := hσ.2.2.2.2.2.2.1
  have hσ_b := hσ.2.2.2.2.2.2.2
  have ⟨hσL_iff, hσR_iff, _, _⟩ := symPred_block_iff hσ
  have hσ_in_L : ∀ v : Fin 24, σ v ∈ L ↔ v ∈ L := fun v => by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hσL_iff v
  have hσ_in_R : ∀ v : Fin 24, σ v ∈ R ↔ v ∈ R := fun v => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; exact hσR_iff v
  let G' : SimpleGraph (Fin 24) := G.comap σ
  have hG'K4 : G'.CliqueFree 4 := hK4.comap (SimpleGraph.Embedding.comap σ.toEmbedding G).isContained
  have hG'I5 : G'ᶜ.CliqueFree 5 := hI5.comap (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap σ.toEmbedding G)).isContained
  have hG'noTri : ∀ S ⊆ L, ¬ G'.IsNClique 3 S := by
    intro S hSL hS
    refine noTri (S.map σ.toEmbedding) ?_ (isNClique_comap_loc σ.toEmbedding hS)
    intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx; exact (hσ_in_L v).mpr (hSL hv)
  have hG'outR : ∀ S ⊆ R, ¬ G'ᶜ.IsNClique 4 S := by
    intro S hSR hS
    refine outR (S.map σ.toEmbedding) ?_ (isNClique_compl_comap_loc σ.toEmbedding hS)
    intro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx; exact (hσ_in_R v).mpr (hSR hv)
  have hG'Ldeg : ∀ v ∈ L, (L.filter (G'.Adj v)).card ≤ 4 ∧ 7 ≤ G'.degree v ∧ (R.filter (G'.Adj v)).card ≤ 8 := by
    intro v hv
    have hLcard : (L.filter (G'.Adj v)).card = (L.filter (G.Adj (σ v))).card :=
      filter_card_eq_of_equiv_loc σ hσ_in_L (fun _ => Iff.rfl)
    have hRcard : (R.filter (G'.Adj v)).card = (R.filter (G.Adj (σ v))).card :=
      filter_card_eq_of_equiv_loc σ hσ_in_R (fun _ => Iff.rfl)
    rw [hLcard, hRcard, degree_comap_loc σ v]
    exact hLdeg (σ v) ((hσ_in_L v).mpr hv)
  have hG'Rdeg : ∀ u ∈ R, 5 ≤ (R.filter (G'.Adj u)).card ∧ 2 ≤ (L.filter (G'.Adj u)).card ∧ (L.filter (G'.Adj u)).card ≤ 8 ∧ 8 ≤ G'.degree u := by
    intro u hu
    have hLcard : (L.filter (G'.Adj u)).card = (L.filter (G.Adj (σ u))).card :=
      filter_card_eq_of_equiv_loc σ hσ_in_L (fun _ => Iff.rfl)
    have hRcard : (R.filter (G'.Adj u)).card = (R.filter (G.Adj (σ u))).card :=
      filter_card_eq_of_equiv_loc σ hσ_in_R (fun _ => Iff.rfl)
    rw [hLcard, hRcard, degree_comap_loc σ u]
    exact hRdeg (σ u) ((hσ_in_R u).mpr hu)
  have hG'01R : (R.filter (fun u => G'.Adj 0 u ∧ G'.Adj 1 u)).card ≤ 3 := by
    have hcard : (R.filter (fun u => G'.Adj 0 u ∧ G'.Adj 1 u)).card =
        (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
      refine filter_card_eq_of_equiv_loc σ hσ_in_R fun u => ?_
      change G.Adj (σ 0) (σ u) ∧ G.Adj (σ 1) (σ u) ↔ G.Adj 0 (σ u) ∧ G.Adj 1 (σ u)
      rw [hσ0, hσ1]
    rw [hcard]; exact h01R
  have hG'01 : G'.Adj 0 1 := by simpa [G', hσ0, hσ1] using h01
  have hG'0M : ∀ i : Fin 8, ¬ G'.Adj 0 ⟨2 + i.val, by omega⟩ := by
    intro i; have hi := hσM i
    have heq : (⟨2 + ((σ ⟨2 + i.val, by omega⟩).val - 2), by omega⟩ : Fin 24) = σ ⟨2 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    change ¬ G.Adj (σ 0) (σ ⟨2 + i.val, by omega⟩)
    rw [hσ0, ← heq]; exact h0M ⟨(σ ⟨2 + i.val, by omega⟩).val - 2, by omega⟩
  have hG'0A : ∀ i : Fin 7, G'.Adj 0 ⟨10 + i.val, by omega⟩ := by
    intro i; have hi := hσA i
    have heq : (⟨10 + ((σ ⟨10 + i.val, by omega⟩).val - 10), by omega⟩ : Fin 24) = σ ⟨10 + i.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    change G.Adj (σ 0) (σ ⟨10 + i.val, by omega⟩)
    rw [hσ0, ← heq]; exact h0A ⟨(σ ⟨10 + i.val, by omega⟩).val - 10, by omega⟩
  have hG'0B : ∀ j : Fin 7, ¬ G'.Adj 0 ⟨17 + j.val, by omega⟩ := by
    intro j; have hj := hσB j
    have heq : (⟨17 + ((σ ⟨17 + j.val, by omega⟩).val - 17), by omega⟩ : Fin 24) = σ ⟨17 + j.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    change ¬ G.Adj (σ 0) (σ ⟨17 + j.val, by omega⟩)
    rw [hσ0, ← heq]; exact h0B ⟨(σ ⟨17 + j.val, by omega⟩).val - 17, by omega⟩
  have hG'M8 : ∀ i j : Fin 8, i < j →
      (G'.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (206327905 : Nat).testBit (j.val * (j.val - 1) / 2 + i.val) = true) := by
    intro i j hij
    have hi := hσM i; have hj := hσM j
    let i' : Nat := (σ ⟨2 + i.val, by omega⟩).val - 2
    let j' : Nat := (σ ⟨2 + j.val, by omega⟩).val - 2
    have hne : i' ≠ j' := by
      intro heq
      have hfin : (⟨2 + i.val, by omega⟩ : Fin 24) = ⟨2 + j.val, by omega⟩ :=
        σ.injective (Fin.ext (by dsimp [i', j'] at heq; omega))
      have hval := congrArg Fin.val hfin; dsimp at hval; exact absurd (Fin.ext (by omega) : i = j) hij.ne
    have hei : (⟨2 + i', by omega⟩ : Fin 24) = σ ⟨2 + i.val, by omega⟩ := Fin.ext (by dsimp [i']; omega)
    have hej : (⟨2 + j', by omega⟩ : Fin 24) = σ ⟨2 + j.val, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    change G.Adj (σ ⟨2 + i.val, by omega⟩) (σ ⟨2 + j.val, by omega⟩) ↔ m8Word.testBit (j.val * (j.val - 1) / 2 + i.val) = true
    rw [← hei, ← hej, ← edgeBit_of_lt (show i.val < j.val from hij), ← hσ_m i j]
    dsimp only [m8Word]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hM8 ⟨i', by omega⟩ ⟨j', by omega⟩ hlt, edgeBit_of_lt hlt]; try rfl
    · rw [G.adj_comm, hM8 ⟨j', by omega⟩ ⟨i', by omega⟩ hgt, ← edgeBit_of_lt hgt, edgeBit_symm]; try rfl
  have hG'A7 : ∀ i j : Fin 7, i < j →
      (G'.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (1714691 : Nat).testBit (j.val * (j.val - 1) / 2 + i.val) = true) := by
    intro i j hij
    have hi := hσA i; have hj := hσA j
    let i' : Nat := (σ ⟨10 + i.val, by omega⟩).val - 10
    let j' : Nat := (σ ⟨10 + j.val, by omega⟩).val - 10
    have hne : i' ≠ j' := by
      intro heq
      have hfin : (⟨10 + i.val, by omega⟩ : Fin 24) = ⟨10 + j.val, by omega⟩ :=
        σ.injective (Fin.ext (by dsimp [i', j'] at heq; omega))
      have hval := congrArg Fin.val hfin; dsimp at hval; exact absurd (Fin.ext (by omega) : i = j) hij.ne
    have hei : (⟨10 + i', by omega⟩ : Fin 24) = σ ⟨10 + i.val, by omega⟩ := Fin.ext (by dsimp [i']; omega)
    have hej : (⟨10 + j', by omega⟩ : Fin 24) = σ ⟨10 + j.val, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    change G.Adj (σ ⟨10 + i.val, by omega⟩) (σ ⟨10 + j.val, by omega⟩) ↔ aWord.testBit (j.val * (j.val - 1) / 2 + i.val) = true
    rw [← hei, ← hej, ← edgeBit_of_lt (show i.val < j.val from hij), ← hσ_a i j]
    dsimp only [aWord]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hA7 ⟨i', by omega⟩ ⟨j', by omega⟩ hlt, edgeBit_of_lt hlt]; try rfl
    · rw [G.adj_comm, hA7 ⟨j', by omega⟩ ⟨i', by omega⟩ hgt, ← edgeBit_of_lt hgt, edgeBit_symm]; try rfl
  have hG'B7 : ∀ i j : Fin 7, i < j →
      (G'.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val * (j.val - 1) / 2 + i.val) = true) := by
    intro i j hij
    have hi := hσB i; have hj := hσB j
    let i' : Nat := (σ ⟨17 + i.val, by omega⟩).val - 17
    let j' : Nat := (σ ⟨17 + j.val, by omega⟩).val - 17
    have hne : i' ≠ j' := by
      intro heq
      have hfin : (⟨17 + i.val, by omega⟩ : Fin 24) = ⟨17 + j.val, by omega⟩ :=
        σ.injective (Fin.ext (by dsimp [i', j'] at heq; omega))
      have hval := congrArg Fin.val hfin; dsimp at hval; exact absurd (Fin.ext (by omega) : i = j) hij.ne
    have hei : (⟨17 + i', by omega⟩ : Fin 24) = σ ⟨17 + i.val, by omega⟩ := Fin.ext (by dsimp [i']; omega)
    have hej : (⟨17 + j', by omega⟩ : Fin 24) = σ ⟨17 + j.val, by omega⟩ := Fin.ext (by dsimp [j']; omega)
    change G.Adj (σ ⟨17 + i.val, by omega⟩) (σ ⟨17 + j.val, by omega⟩) ↔ _
    rw [← hei, ← hej, ← edgeBit_of_lt (show i.val < j.val from hij), ← hσ_b i j]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hB7 ⟨i', by omega⟩ ⟨j', by omega⟩ hlt, edgeBit_of_lt hlt]; try rfl
    · rw [G.adj_comm, hB7 ⟨j', by omega⟩ ⟨i', by omega⟩ hgt, ← edgeBit_of_lt hgt, edgeBit_symm]; try rfl
  exact h G' hG'K4 hG'I5 hG'noTri hG'outR hG'Ldeg hG'Rdeg hG'01R hG'01 hG'0M hG'0A hG'0B hG'M8 hG'A7 hG'B7 hlex (fun _ hmem => by cases hmem)

private lemma caseOblig_split (bw u v : Nat) (huv : u < v) (hv : v < 24) (cube : List (Nat × Nat × Bool))
    (hT : CaseOblig bw ((u, v, true) :: cube))
    (hF : CaseOblig bw ((u, v, false) :: cube)) :
    CaseOblig bw cube := by
  intro G _ hK4 hI5 L R noTri outR hLdeg hRdeg h01R h01 h0M h0A h0B hM8 hA7 hB7 hlex hcube
  by_cases hadj : G.Adj ⟨u, Nat.lt_trans huv hv⟩ ⟨v, hv⟩
  · refine hT G hK4 hI5 noTri outR hLdeg hRdeg h01R h01 h0M h0A h0B hM8 hA7 hB7 hlex ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨huv, hv, decide_eq_true hadj⟩
    · exact hcube p hmem
  · refine hF G hK4 hI5 noTri outR hLdeg hRdeg h01R h01 h0M h0A h0B hM8 hA7 hB7 hlex ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨huv, hv, decide_eq_false hadj⟩
    · exact hcube p hmem

private lemma refute_core_from_oblig (bw : Nat) (autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat × Bool)) (depth bits mask steps fuel : Nat) (packedTags chunks : List Nat)
    (hmB : validAutsList bw 7 autsB = true)
    (hsp : validSpecs autsM_g autsA_g autsB specs = true)
    (hchk : checkCore bw autsM_g autsA_g autsB specs freeEdges_g cube depth bits mask 63 steps fuel packedTags chunks = true) :
    CaseOblig bw cube := by
  intro G _ hK4 hI5 L R noTri outR hLdeg hRdeg h01R h01 h0M h0A h0B hM8 hA7 hB7 hlex hcube
  have hLdeg' : ∀ v : Fin 24, v.val < 10 →
      (Finset.univ.filter (fun u : Fin 24 => u.val < 10 ∧ G.Adj v u)).card ≤ 4 ∧
      7 ≤ G.degree v ∧
      (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj v u)).card ≤ 8 := by
    intro v hv
    have := hLdeg v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    simpa only [L, R, Finset.filter_filter] using this
  have hRdeg' : ∀ u : Fin 24, 10 ≤ u.val →
      5 ≤ (Finset.univ.filter (fun v : Fin 24 => 10 ≤ v.val ∧ G.Adj u v)).card ∧
      (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card ≤ 8 ∧
      2 ≤ (Finset.univ.filter (fun v : Fin 24 => v.val < 10 ∧ G.Adj u v)).card ∧
      8 ≤ G.degree u := by
    intro u hu
    have h := hRdeg u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    simp only [L, R, Finset.filter_filter] at h
    exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  have h01R' : (Finset.univ.filter (fun u : Fin 24 => 10 ≤ u.val ∧ G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 := by
    simpa only [L, R, Finset.filter_filter] using h01R
  have hM8' : ∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ edgeBit m8Word i.val j.val = true) := by
    intro i j hij; rw [edgeBit_of_lt hij]; exact hM8 i j hij
  have hA7' : ∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ edgeBit aWord i.val j.val = true) := by
    intro i j hij; rw [edgeBit_of_lt hij]; exact hA7 i j hij
  have hB7' : ∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ edgeBit bw i.val j.val = true) := by
    intro i j hij; rw [edgeBit_of_lt hij]; exact hB7 i j hij
  exact refute_core bw G hK4 hI5 noTri outR hLdeg' hRdeg' h01R' h01 h0M h0A h0B hM8' hA7' hB7'
    autsM_g autsA_g autsB specs freeEdges_g cube hlex hcube hmM_g hmA_g hmB hsp (hfe_all bw) hchk


private def autsB_of : Nat → List (List Nat)
  | 466056 => [[0,1,2,3,4,5,6], [3,1,2,0,4,6,5]]
  | 694472 => [[0,1,2,3,4,5,6], [0,2,1,3,6,5,4]]
  | 466120 => [[0,1,2,3,4,5,6], [6,5,4,3,2,1,0]]
  | 472264 => [[0,1,2,3,4,5,6]]
  | 1677512 => [[0,1,2,3,4,5,6], [5,4,3,2,1,0,6]]
  | 433288 => [[0,1,2,3,4,5,6]]
  | 702664 => [[0,1,2,3,4,5,6], [0,2,1,3,6,5,4], [4,2,3,1,6,5,0], [4,3,2,1,0,5,6], [6,1,3,2,4,5,0], [6,3,1,2,0,5,4]]
  | 963784 => [[0,1,2,3,4,5,6]]
  | 472280 => [[0,1,2,3,4,5,6], [1,0,2,3,4,6,5], [5,6,4,3,2,0,1], [6,5,4,3,2,1,0]]
  | 1416392 => [[0,1,2,3,4,5,6]]
  | 826760 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6], [6,1,2,3,5,4,0], [6,2,1,3,5,4,0]]
  | 734408 => [[0,1,2,3,4,5,6], [4,3,2,1,0,6,5]]
  | 990600 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6]]
  | 466376 => [[0,1,2,3,4,5,6], [0,1,2,3,5,4,6], [0,2,1,3,4,5,6], [0,2,1,3,5,4,6], [6,4,5,3,1,2,0], [6,4,5,3,2,1,0], [6,5,4,3,1,2,0], [6,5,4,3,2,1,0]]
  | 368008 => [[0,1,2,3,4,5,6], [6,5,4,3,2,1,0]]
  | 1781128 => [[0,1,2,3,4,5,6], [3,1,2,0,4,5,6]]
  | 891272 => [[0,1,2,3,4,5,6], [0,4,5,3,1,2,6], [3,1,2,0,4,5,6], [3,4,5,0,1,2,6]]
  | 1782984 => [[0,1,2,3,4,5,6], [4,3,2,1,0,6,5]]
  | 892296 => [[0,1,2,3,4,5,6]]
  | 1520856 => [[0,1,2,3,4,5,6], [1,0,2,3,4,6,5]]
  | 437640 => [[0,1,2,3,4,5,6], [0,2,1,3,4,6,5], [3,1,2,0,4,5,6], [3,2,1,0,4,6,5]]
  | 988296 => [[0,1,2,3,4,5,6], [0,4,2,3,1,5,6], [5,1,3,2,4,0,6], [5,4,3,2,1,0,6]]
  | 1514632 => [[0,1,2,3,4,5,6], [3,1,2,0,4,6,5]]
  | 891080 => [[0,1,2,3,4,5,6]]
  | 1006984 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6], [3,1,2,0,4,6,5], [3,2,1,0,4,6,5]]
  | 507272 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,2,1,3,4,5,6], [0,2,1,3,4,6,5], [3,1,2,0,4,5,6], [3,1,2,0,4,6,5], [3,2,1,0,4,5,6], [3,2,1,0,4,6,5]]
  | 504968 => [[0,1,2,3,4,5,6], [3,1,2,0,4,5,6]]
  | 900232 => [[0,1,2,3,4,5,6], [3,1,2,0,4,5,6]]
  | 1416584 => [[0,1,2,3,4,5,6]]
  | 834952 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6], [3,1,2,0,4,5,6], [3,2,1,0,4,5,6]]
  | 1882568 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6], [3,1,2,0,5,4,6], [3,2,1,0,5,4,6]]
  | 961672 => [[0,1,2,3,4,5,6], [3,1,2,0,4,5,6]]
  | 966104 => [[0,1,2,3,4,5,6], [0,2,1,6,5,4,3]]
  | 1682568 => [[0,1,2,3,4,5,6], [1,0,2,4,3,6,5]]
  | 1047896 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,2,1,4,3,5,6], [0,2,1,4,3,6,5]]
  | 1816776 => [[0,1,2,3,4,5,6]]
  | 765064 => [[0,1,2,3,4,5,6]]
  | 900296 => [[0,1,2,3,4,5,6]]
  | 499080 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6]]
  | 957576 => [[0,1,2,3,4,5,6]]
  | 956616 => [[0,1,2,3,4,5,6]]
  | 765128 => [[0,1,2,3,4,5,6]]
  | 965832 => [[0,1,2,3,4,5,6]]
  | 1030488 => [[0,1,2,3,4,5,6]]
  | 769240 => [[0,1,2,3,4,5,6], [0,1,2,4,3,6,5], [1,0,2,3,4,5,6], [1,0,2,4,3,6,5]]
  | 965976 => [[0,1,2,3,4,5,6]]
  | 507848 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,1,2,3,5,4,6], [0,1,2,3,5,6,4], [0,1,2,3,6,4,5], [0,1,2,3,6,5,4], [0,2,1,3,4,5,6], [0,2,1,3,4,6,5], [0,2,1,3,5,4,6], [0,2,1,3,5,6,4], [0,2,1,3,6,4,5], [0,2,1,3,6,5,4], [3,1,2,0,4,5,6], [3,1,2,0,4,6,5], [3,1,2,0,5,4,6], [3,1,2,0,5,6,4], [3,1,2,0,6,4,5], [3,1,2,0,6,5,4], [3,2,1,0,4,5,6], [3,2,1,0,4,6,5], [3,2,1,0,5,4,6], [3,2,1,0,5,6,4], [3,2,1,0,6,4,5], [3,2,1,0,6,5,4]]
  | 978264 => [[0,1,2,3,4,5,6], [0,1,2,5,6,3,4], [0,2,1,4,3,6,5], [0,2,1,6,5,4,3]]
  | 1043928 => [[0,1,2,3,4,5,6], [0,1,2,5,6,3,4], [1,0,2,3,4,5,6], [1,0,2,5,6,3,4]]
  | 974024 => [[0,1,2,3,4,5,6], [4,3,2,1,0,6,5]]
  | 1940872 => [[0,1,2,3,4,5,6]]
  | 1678536 => [[0,1,2,3,4,5,6], [5,4,3,2,1,0,6]]
  | 507864 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,1,2,3,5,4,6], [0,1,2,3,5,6,4], [0,1,2,3,6,4,5], [0,1,2,3,6,5,4], [1,0,2,3,4,5,6], [1,0,2,3,4,6,5], [1,0,2,3,5,4,6], [1,0,2,3,5,6,4], [1,0,2,3,6,4,5], [1,0,2,3,6,5,4]]
  | 1027272 => [[0,1,2,3,4,5,6]]
  | 1686728 => [[0,1,2,3,4,5,6]]
  | 1817736 => [[0,1,2,3,4,5,6], [1,0,2,4,3,6,5]]
  | 1025416 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6], [3,1,2,0,4,5,6], [3,2,1,0,4,5,6]]
  | 896200 => [[0,1,2,3,4,5,6], [6,5,2,4,3,1,0]]
  | 1479816 => [[0,1,2,3,4,5,6], [0,4,2,3,1,5,6], [5,1,3,2,4,0,6], [5,4,3,2,1,0,6]]
  | 507352 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [1,0,2,3,4,5,6], [1,0,2,3,4,6,5], [5,6,4,3,2,0,1], [5,6,4,3,2,1,0], [6,5,4,3,2,0,1], [6,5,4,3,2,1,0]]
  | 1043848 => [[0,1,2,3,4,5,6], [3,1,2,0,4,5,6]]
  | 1752264 => [[0,1,2,3,4,5,6], [6,1,3,2,4,5,0]]
  | 507080 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5]]
  | 1750216 => [[0,1,2,3,4,5,6], [6,1,3,2,4,5,0]]
  | 1815768 => [[0,1,2,3,4,5,6]]
  | 1043800 => [[0,1,2,3,4,5,6]]
  | 2039176 => [[0,1,2,3,4,5,6], [0,2,1,3,4,5,6]]
  | 1813960 => [[0,1,2,3,4,5,6]]
  | 1547464 => [[0,1,2,3,4,5,6]]
  | 1047752 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [4,3,2,1,0,5,6], [4,3,2,1,0,6,5]]
  | 1554632 => [[0,1,2,3,4,5,6]]
  | 1817816 => [[0,1,2,3,4,5,6], [0,1,2,4,3,6,5], [1,0,2,3,4,5,6], [1,0,2,4,3,6,5]]
  | 1043656 => [[0,1,2,3,4,5,6], [4,3,2,1,0,5,6]]
  | 1045976 => [[0,1,2,3,4,5,6], [0,2,1,5,6,3,4]]
  | 1818072 => [[0,1,2,3,4,5,6], [1,0,2,3,4,5,6]]
  | 1027528 => [[0,1,2,3,4,5,6]]
  | 1890696 => [[0,1,2,3,4,5,6], [0,1,2,3,5,4,6], [0,2,1,3,4,5,6], [0,2,1,3,5,4,6], [3,1,2,0,4,5,6], [3,1,2,0,5,4,6], [3,2,1,0,4,5,6], [3,2,1,0,5,4,6]]
  | 768456 => [[0,1,2,3,4,5,6], [0,1,2,3,6,5,4], [0,2,1,3,4,5,6], [0,2,1,3,6,5,4]]
  | 888968 => [[0,1,2,3,4,5,6], [0,1,5,3,4,2,6], [0,4,2,3,1,5,6], [0,4,5,3,1,2,6], [1,0,2,4,3,5,6], [1,0,5,4,3,2,6], [1,3,2,4,0,5,6], [1,3,5,4,0,2,6], [3,1,2,0,4,5,6], [3,1,5,0,4,2,6], [3,4,2,0,1,5,6], [3,4,5,0,1,2,6], [4,0,2,1,3,5,6], [4,0,5,1,3,2,6], [4,3,2,1,0,5,6], [4,3,5,1,0,2,6]]
  | 2071752 => [[0,1,2,3,4,5,6], [5,4,3,2,1,0,6]]
  | 1023176 => [[0,1,2,3,4,5,6]]
  | 1047768 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,1,2,4,3,5,6], [0,1,2,4,3,6,5], [1,0,2,3,4,5,6], [1,0,2,3,4,6,5], [1,0,2,4,3,5,6], [1,0,2,4,3,6,5], [3,4,2,0,1,5,6], [3,4,2,0,1,6,5], [3,4,2,1,0,5,6], [3,4,2,1,0,6,5], [4,3,2,0,1,5,6], [4,3,2,0,1,6,5], [4,3,2,1,0,5,6], [4,3,2,1,0,6,5]]
  | 2074824 => [[0,1,2,3,4,5,6], [0,5,2,4,3,1,6], [1,0,2,5,4,3,6], [1,3,2,4,5,0,6], [3,1,2,0,5,4,6], [3,4,2,5,0,1,6], [4,3,2,1,0,5,6], [4,5,2,0,1,3,6], [5,0,2,1,3,4,6], [5,4,2,3,1,0,6]]
  | 1048008 => [[0,1,2,3,4,5,6], [0,1,2,3,4,6,5], [0,2,1,3,4,5,6], [0,2,1,3,4,6,5]]
  | 1029256 => [[0,1,2,3,4,5,6], [0,4,2,3,1,5,6], [3,1,2,0,4,5,6], [3,4,2,0,1,5,6]]
  | 299144 => [[0,1,2,3,4,5,6], [0,1,2,6,4,5,3], [0,1,5,3,4,2,6], [0,1,5,6,4,2,3], [0,2,1,3,5,4,6], [0,2,1,6,5,4,3], [0,2,4,3,5,1,6], [0,2,4,6,5,1,3], [0,4,2,3,1,5,6], [0,4,2,6,1,5,3], [0,4,5,3,1,2,6], [0,4,5,6,1,2,3], [0,5,1,3,2,4,6], [0,5,1,6,2,4,3], [0,5,4,3,2,1,6], [0,5,4,6,2,1,3], [3,1,2,0,4,5,6], [3,1,2,6,4,5,0], [3,1,5,0,4,2,6], [3,1,5,6,4,2,0], [3,2,1,0,5,4,6], [3,2,1,6,5,4,0], [3,2,4,0,5,1,6], [3,2,4,6,5,1,0], [3,4,2,0,1,5,6], [3,4,2,6,1,5,0], [3,4,5,0,1,2,6], [3,4,5,6,1,2,0], [3,5,1,0,2,4,6], [3,5,1,6,2,4,0], [3,5,4,0,2,1,6], [3,5,4,6,2,1,0], [6,1,2,0,4,5,3], [6,1,2,3,4,5,0], [6,1,5,0,4,2,3], [6,1,5,3,4,2,0], [6,2,1,0,5,4,3], [6,2,1,3,5,4,0], [6,2,4,0,5,1,3], [6,2,4,3,5,1,0], [6,4,2,0,1,5,3], [6,4,2,3,1,5,0], [6,4,5,0,1,2,3], [6,4,5,3,1,2,0], [6,5,1,0,2,4,3], [6,5,1,3,2,4,0], [6,5,4,0,2,1,3], [6,5,4,3,2,1,0]]
  | 1808776 => [[0,1,2,3,4,5,6], [0,1,2,3,5,4,6], [0,2,1,3,4,5,6], [0,2,1,3,5,4,6], [0,4,5,3,1,2,6], [0,4,5,3,2,1,6], [0,5,4,3,1,2,6], [0,5,4,3,2,1,6]]
  | 763016 => [[0,1,2,3,4,5,6], [0,1,2,5,4,3,6], [0,4,2,3,1,5,6], [0,4,2,5,1,3,6]]
  | 1025160 => [[0,1,2,3,4,5,6], [0,4,2,3,1,5,6], [3,1,2,0,4,5,6], [3,4,2,0,1,5,6]]
  | 2070920 => [[0,1,2,3,4,5,6], [0,1,2,3,5,4,6], [0,2,1,3,4,5,6], [0,2,1,3,5,4,6], [0,4,5,3,1,2,6], [0,4,5,3,2,1,6], [0,5,4,3,1,2,6], [0,5,4,3,2,1,6], [3,1,2,0,4,5,6], [3,1,2,0,5,4,6], [3,2,1,0,4,5,6], [3,2,1,0,5,4,6], [3,4,5,0,1,2,6], [3,4,5,0,2,1,6], [3,5,4,0,1,2,6], [3,5,4,0,2,1,6]]
  | 2068616 => [[0,1,2,3,4,5,6], [0,1,5,3,4,2,6], [0,2,1,3,5,4,6], [0,2,4,3,5,1,6], [0,4,2,3,1,5,6], [0,4,5,3,1,2,6], [0,5,1,3,2,4,6], [0,5,4,3,2,1,6], [1,0,2,4,3,5,6], [1,0,5,4,3,2,6], [1,2,0,4,5,3,6], [1,2,3,4,5,0,6], [1,3,2,4,0,5,6], [1,3,5,4,0,2,6], [1,5,0,4,2,3,6], [1,5,3,4,2,0,6], [2,0,1,5,3,4,6], [2,0,4,5,3,1,6], [2,1,0,5,4,3,6], [2,1,3,5,4,0,6], [2,3,1,5,0,4,6], [2,3,4,5,0,1,6], [2,4,0,5,1,3,6], [2,4,3,5,1,0,6], [3,1,2,0,4,5,6], [3,1,5,0,4,2,6], [3,2,1,0,5,4,6], [3,2,4,0,5,1,6], [3,4,2,0,1,5,6], [3,4,5,0,1,2,6], [3,5,1,0,2,4,6], [3,5,4,0,2,1,6], [4,0,2,1,3,5,6], [4,0,5,1,3,2,6], [4,2,0,1,5,3,6], [4,2,3,1,5,0,6], [4,3,2,1,0,5,6], [4,3,5,1,0,2,6], [4,5,0,1,2,3,6], [4,5,3,1,2,0,6], [5,0,1,2,3,4,6], [5,0,4,2,3,1,6], [5,1,0,2,4,3,6], [5,1,3,2,4,0,6], [5,3,1,2,0,4,6], [5,3,4,2,0,1,6], [5,4,0,2,1,3,6], [5,4,3,2,1,0,6]]
  | _ => []

private def specs_of : Nat → List (Nat × Nat)
  | 466056 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 694472 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 466120 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 472264 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1677512 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 433288 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 702664 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5)]
  | 963784 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 472280 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1416392 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 826760 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 734408 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 990600 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 466376 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
  | 368008 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1781128 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 891272 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1782984 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 892296 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1520856 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 437640 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 988296 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1514632 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 891080 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1006984 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 507272 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
  | 504968 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 900232 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1416584 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 834952 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1882568 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 961672 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 966104 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1682568 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1047896 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1816776 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 765064 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 900296 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 499080 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 957576 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 956616 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 765128 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 965832 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1030488 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 769240 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 965976 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 507848 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23)]
  | 978264 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1043928 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 974024 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1940872 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1678536 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 507864 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
  | 1027272 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1686728 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1817736 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1025416 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 896200 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1479816 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 507352 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
  | 1043848 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1752264 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 507080 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1750216 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1815768 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1043800 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 2039176 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1813960 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1547464 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1047752 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1554632 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1817816 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1043656 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1045976 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1818072 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1027528 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1890696 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
  | 768456 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 888968 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
  | 2071752 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1)]
  | 1023176 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1)]
  | 1047768 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
  | 2074824 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9)]
  | 1048008 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1029256 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 299144 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24), (2,25), (2,26), (2,27), (2,28), (2,29), (2,30), (2,31), (2,32)]
  | 1808776 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7)]
  | 763016 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 1025160 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3)]
  | 2070920 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15)]
  | 2068616 => [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18), (2,19), (2,20), (2,21), (2,22), (2,23), (2,24), (2,25), (2,26), (2,27), (2,28), (2,29), (2,30), (2,31), (2,32)]
  | _ => []

private def uniqueWords : List Nat := [466056, 694472, 466120, 472264, 1677512, 433288, 702664, 963784, 472280, 1416392, 826760, 734408, 990600, 466376, 368008, 1781128, 891272, 1782984, 892296, 1520856, 437640, 988296, 1514632, 891080, 1006984, 507272, 504968, 900232, 1416584, 834952, 1882568, 961672, 966104, 1682568, 1047896, 1816776, 765064, 900296, 499080, 957576, 956616, 765128, 965832, 1030488, 769240, 965976, 507848, 978264, 1043928, 974024, 1940872, 1678536, 507864, 1027272, 1686728, 1817736, 1025416, 896200, 1479816, 507352, 1043848, 1752264, 507080, 1750216, 1815768, 1043800, 2039176, 1813960, 1547464, 1047752, 1554632, 1817816, 1043656, 1045976, 1818072, 1027528, 1890696, 768456, 888968, 2071752, 1023176, 1047768, 2074824, 1048008, 1029256, 299144, 1808776, 763016, 1025160, 2070920, 2068616]

private theorem uniqueWords_ok :
    uniqueWords.all (fun bw => validAutsList bw 7 (autsB_of bw) && validSpecs autsM_g autsA_g (autsB_of bw) (specs_of bw)) = true := by
  decide +kernel

private def obligList_0 : List (Nat × List (Nat × Nat × Bool)) := [
  (466056, [(2, 19, true), (8, 22, false), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(4, 18, false), (8, 22, false), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (1520856, []),
  (466056, [(4, 18, false), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(3, 20, true), (8, 21, true), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466120, [(3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(8, 21, false), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(4, 19, true), (2, 22, true), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (433288, []),
  (734408, []),
  (1750216, []),
  (1677512, []),
  (466056, [(9, 20, true), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (990600, []),
  (1682568, [])]
private def obligList_1 : List (Nat × List (Nat × Nat × Bool)) := [
  (466056, [(9, 22, false), (6, 18, false), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (702664, []),
  (368008, []),
  (466376, []),
  (769240, []),
  (466056, [(6, 20, true), (5, 21, true), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(12, 17, false), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (1547464, []),
  (466120, [(12, 17, true), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (694472, [(5, 21, true), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (965976, []),
  (694472, [(2, 17, true), (5, 17, true), (4, 17, true)]),
  (466056, [(9, 22, true), (6, 18, false), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (472264, [(4, 17, false)]),
  (2039176, [])]
private def obligList_2 : List (Nat × List (Nat × Nat × Bool)) := [
  (466056, [(4, 18, true), (8, 22, false), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(3, 20, false), (8, 21, true), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (1027528, []),
  (694472, [(5, 23, true), (5, 21, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(6, 21, true), (6, 20, true), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (499080, []),
  (472264, [(4, 17, true)]),
  (694472, [(5, 23, false), (5, 21, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(4, 18, false), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (1815768, []),
  (466056, [(2, 22, false), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(6, 20, false), (5, 21, true), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(2, 19, true), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (963784, []),
  (826760, [])]
private def obligList_3 : List (Nat × List (Nat × Nat × Bool)) := [
  (466056, [(9, 17, false), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (472280, []),
  (466120, [(4, 17, false)]),
  (466120, [(12, 17, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (1416392, []),
  (466056, [(5, 20, true), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (891272, []),
  (1781128, []),
  (892296, []),
  (1782984, []),
  (437640, []),
  (988296, []),
  (1514632, []),
  (466056, [(4, 23, false), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (1006984, [])]
private def obligList_4 : List (Nat × List (Nat × Nat × Bool)) := [
  (891080, []),
  (507272, []),
  (504968, []),
  (1416584, []),
  (900232, []),
  (834952, []),
  (1882568, []),
  (966104, []),
  (961672, []),
  (1816776, []),
  (1047896, []),
  (765064, []),
  (957576, []),
  (900296, []),
  (956616, [])]
private def obligList_5 : List (Nat × List (Nat × Nat × Bool)) := [
  (965832, []),
  (765128, []),
  (1030488, []),
  (694472, [(3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (974024, []),
  (978264, []),
  (1940872, []),
  (507848, []),
  (1678536, []),
  (1043928, []),
  (507864, []),
  (1027272, []),
  (1025416, []),
  (1817736, []),
  (1686728, [])]
private def obligList_6 : List (Nat × List (Nat × Nat × Bool)) := [
  (896200, []),
  (507352, []),
  (1479816, []),
  (1752264, []),
  (1043848, []),
  (507080, []),
  (466120, [(2, 17, true), (5, 17, true), (4, 17, true)]),
  (694472, [(4, 17, false)]),
  (1043800, []),
  (1813960, []),
  (1554632, []),
  (1047752, []),
  (1043656, []),
  (1045976, []),
  (1817816, [])]
private def obligList_7 : List (Nat × List (Nat × Nat × Bool)) := [
  (1818072, []),
  (466056, [(2, 17, true), (5, 17, true), (4, 17, true)]),
  (768456, []),
  (1890696, []),
  (1023176, []),
  (888968, []),
  (2071752, []),
  (1047768, []),
  (466056, [(7, 17, false), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (2074824, []),
  (1048008, []),
  (466056, [(5, 17, false), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (1029256, []),
  (1808776, []),
  (299144, [])]
private def obligList_8 : List (Nat × List (Nat × Nat × Bool)) := [
  (466056, [(6, 17, true), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (763016, []),
  (466056, [(4, 19, false), (2, 22, true), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (1025160, []),
  (466056, [(2, 19, false), (8, 22, false), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(5, 23, true), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(9, 22, true), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(6, 21, false), (6, 20, true), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(9, 21, false), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(6, 18, true), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(5, 18, false), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (2068616, []),
  (2070920, []),
  (466056, [(6, 21, false), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(8, 21, false), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)])]
private def obligList_9 : List (Nat × List (Nat × Nat × Bool)) := [
  (466056, [(3, 18, true), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(8, 21, false), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(8, 20, true), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(8, 22, true), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(8, 22, true), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(6, 17, true), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(3, 22, false), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(2, 22, false), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(6, 17, true), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(5, 22, false), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(6, 20, false), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(2, 20, false), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(6, 20, false), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(2, 20, false), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(8, 17, false), (2, 17, false), (5, 17, true), (4, 17, true)])]
private def obligList_10 : List (Nat × List (Nat × Nat × Bool)) := [
  (694472, [(8, 17, false), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466120, [(8, 17, false), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(8, 22, true), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(4, 22, true), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(5, 20, true), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(5, 20, true), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(9, 17, false), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(8, 17, false), (2, 17, false), (4, 17, false)]),
  (466056, [(2, 21, false), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(2, 18, false), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(5, 22, false), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(5, 19, false), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)]),
  (466056, [(6, 17, false), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)]),
  (466056, [(5, 17, false), (4, 17, true)]),
  (466056, [(2, 17, true), (4, 17, false)])]
private def obligList_11 : List (Nat × List (Nat × Nat × Bool)) := [
  (694472, [(5, 17, false), (4, 17, true)]),
  (466120, [(5, 17, false), (4, 17, true)])]

private def obligList : List (Nat × List (Nat × Nat × Bool)) :=
  obligList_0 ++ obligList_1 ++ obligList_2 ++ obligList_3 ++ obligList_4 ++ obligList_5 ++ obligList_6 ++ obligList_7 ++ obligList_8 ++ obligList_9 ++ obligList_10 ++ obligList_11

private theorem obligs_in_unique : obligList.all (fun p => uniqueWords.contains p.1) = true := by
  decide +kernel

private def RefutedAt (i : Nat) : Prop :=
  match obligList[i]? with
  | none => True
  | some p => CaseOblig p.1 p.2

private def RefuteRange (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → RefutedAt i

private theorem joinRanges {lo mid hi : Nat} (hlo : RefuteRange lo mid) (hhi : RefuteRange mid hi) :
    RefuteRange lo hi := by
  intro i hl hh
  by_cases h : i < mid
  · exact hlo i hl h
  · exact hhi i (Nat.le_of_not_gt h) hh

private theorem obligList_length : obligList.length = 167 := by decide +kernel

private theorem obligList_valid_at {bw : Nat} {cube : List (Nat × Nat × Bool)}
    (hmem : (bw, cube) ∈ obligList) :
    validAutsList bw 7 (autsB_of bw) = true ∧ validSpecs autsM_g autsA_g (autsB_of bw) (specs_of bw) = true := by
  have hu : uniqueWords.contains bw = true := by
    have h := List.all_eq_true.mp obligs_in_unique (bw, cube) hmem
    exact h
  have hmem_u : bw ∈ uniqueWords := by
    simpa using hu
  have hok := List.all_eq_true.mp uniqueWords_ok bw hmem_u
  simp only [Bool.and_eq_true] at hok
  exact hok

private theorem refuteAt_of_checkCore (idx bw : Nat) (cube : List (Nat × Nat × Bool))
    (depth bits mask steps fuel : Nat) (packedTags chunks : List Nat)
    (hloc : obligList[idx]? = some (bw, cube))
    (hchk : checkCore bw autsM_g autsA_g (autsB_of bw) (specs_of bw) freeEdges_g cube depth bits mask 63 steps fuel packedTags chunks = true) :
    RefutedAt idx := by
  unfold RefutedAt
  rw [hloc]
  dsimp only
  have hmem := List.mem_of_getElem? hloc
  obtain ⟨hmB, hsp⟩ := obligList_valid_at hmem
  exact refute_core_from_oblig bw (autsB_of bw) (specs_of bw) cube depth bits mask steps fuel packedTags chunks hmB hsp hchk

private theorem caseOblig_at (idx bw : Nat) (cube : List (Nat × Nat × Bool))
    (hloc : obligList[idx]? = some (bw, cube)) (hr : RefutedAt idx) : CaseOblig bw cube := by
  unfold RefutedAt at hr
  rw [hloc] at hr
  exact hr

def H1 : Prop := RefuteRange 0 15
def H2 : Prop := RefuteRange 15 30
def H3 : Prop := RefuteRange 30 40
def H4 : Prop := RefuteRange 40 167

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  have hAll : RefuteRange 0 167 := joinRanges (joinRanges (joinRanges (h1) h2) h3) h4
  intro w hw
  change w ∈ uniqueWords at hw
  simp only [uniqueWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine caseProp_of_caseOblig 466056 ?_
    refine caseOblig_split 466056 4 17 (by omega) (by omega) [] ?_ ?_
    · refine caseOblig_split 466056 5 17 (by omega) (by omega) [(4, 17, true)] ?_ ?_
      · refine caseOblig_split 466056 2 17 (by omega) (by omega) [(5, 17, true), (4, 17, true)] ?_ ?_
        · exact caseOblig_at 106 466056 [(2, 17, true), (5, 17, true), (4, 17, true)] (by rfl) (hAll 106 (by omega) (by omega))
        · refine caseOblig_split 466056 8 17 (by omega) (by omega) [(2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
          · refine caseOblig_split 466056 3 17 (by omega) (by omega) [(8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
            · refine caseOblig_split 466056 5 20 (by omega) (by omega) [(3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
              · exact caseOblig_at 50 466056 [(5, 20, true), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 50 (by omega) (by omega))
              · refine caseOblig_split 466056 12 17 (by omega) (by omega) [(5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                · refine caseOblig_split 466056 5 21 (by omega) (by omega) [(12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                  · refine caseOblig_split 466056 6 20 (by omega) (by omega) [(5, 21, true), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                    · exact caseOblig_at 20 466056 [(6, 20, true), (5, 21, true), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 20 (by omega) (by omega))
                    · exact caseOblig_at 41 466056 [(6, 20, false), (5, 21, true), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 41 (by omega) (by omega))
                  · refine caseOblig_split 466056 2 22 (by omega) (by omega) [(5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                    · refine caseOblig_split 466056 3 22 (by omega) (by omega) [(2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                      · refine caseOblig_split 466056 4 22 (by omega) (by omega) [(3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                        · exact caseOblig_at 153 466056 [(4, 22, true), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 153 (by omega) (by omega))
                        · refine caseOblig_split 466056 5 19 (by omega) (by omega) [(4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                          · refine caseOblig_split 466056 5 22 (by omega) (by omega) [(5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                            · refine caseOblig_split 466056 8 22 (by omega) (by omega) [(5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                              · exact caseOblig_at 152 466056 [(8, 22, true), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 152 (by omega) (by omega))
                              · refine caseOblig_split 466056 2 19 (by omega) (by omega) [(8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                · exact caseOblig_at 42 466056 [(2, 19, true), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 42 (by omega) (by omega))
                                · refine caseOblig_split 466056 2 18 (by omega) (by omega) [(2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                  · refine caseOblig_split 466056 2 21 (by omega) (by omega) [(2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                    · refine caseOblig_split 466056 3 18 (by omega) (by omega) [(2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                      · exact caseOblig_at 135 466056 [(3, 18, true), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 135 (by omega) (by omega))
                                      · refine caseOblig_split 466056 4 18 (by omega) (by omega) [(3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                        · refine caseOblig_split 466056 5 18 (by omega) (by omega) [(4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                          · refine caseOblig_split 466056 5 23 (by omega) (by omega) [(5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                            · exact caseOblig_at 125 466056 [(5, 23, true), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 125 (by omega) (by omega))
                                            · refine caseOblig_split 466056 6 18 (by omega) (by omega) [(5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                              · exact caseOblig_at 129 466056 [(6, 18, true), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 129 (by omega) (by omega))
                                              · refine caseOblig_split 466056 9 22 (by omega) (by omega) [(6, 18, false), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                                                · exact caseOblig_at 27 466056 [(9, 22, true), (6, 18, false), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 27 (by omega) (by omega))
                                                · exact caseOblig_at 15 466056 [(9, 22, false), (6, 18, false), (5, 23, false), (5, 18, true), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 15 (by omega) (by omega))
                                          · exact caseOblig_at 130 466056 [(5, 18, false), (4, 18, true), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 130 (by omega) (by omega))
                                        · exact caseOblig_at 3 466056 [(4, 18, false), (3, 18, false), (2, 21, true), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 3 (by omega) (by omega))
                                    · exact caseOblig_at 158 466056 [(2, 21, false), (2, 18, true), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 158 (by omega) (by omega))
                                  · exact caseOblig_at 159 466056 [(2, 18, false), (2, 19, false), (8, 22, false), (5, 22, true), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 159 (by omega) (by omega))
                            · exact caseOblig_at 160 466056 [(5, 22, false), (5, 19, true), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 160 (by omega) (by omega))
                          · exact caseOblig_at 161 466056 [(5, 19, false), (4, 22, false), (3, 22, true), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 161 (by omega) (by omega))
                      · exact caseOblig_at 141 466056 [(3, 22, false), (2, 22, true), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 141 (by omega) (by omega))
                    · exact caseOblig_at 142 466056 [(2, 22, false), (5, 21, false), (12, 17, true), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 142 (by omega) (by omega))
                · exact caseOblig_at 21 466056 [(12, 17, false), (5, 20, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 21 (by omega) (by omega))
            · refine caseOblig_split 466056 9 17 (by omega) (by omega) [(3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
              · refine caseOblig_split 466056 8 20 (by omega) (by omega) [(9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                · refine caseOblig_split 466056 2 20 (by omega) (by omega) [(8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                  · refine caseOblig_split 466056 5 20 (by omega) (by omega) [(2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                    · exact caseOblig_at 155 466056 [(5, 20, true), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 155 (by omega) (by omega))
                    · refine caseOblig_split 466056 6 17 (by omega) (by omega) [(5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                      · exact caseOblig_at 140 466056 [(6, 17, true), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 140 (by omega) (by omega))
                      · refine caseOblig_split 466056 6 20 (by omega) (by omega) [(6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                        · refine caseOblig_split 466056 6 21 (by omega) (by omega) [(6, 20, true), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                          · exact caseOblig_at 34 466056 [(6, 21, true), (6, 20, true), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 34 (by omega) (by omega))
                          · exact caseOblig_at 127 466056 [(6, 21, false), (6, 20, true), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 127 (by omega) (by omega))
                        · exact caseOblig_at 147 466056 [(6, 20, false), (6, 17, false), (5, 20, false), (2, 20, true), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 147 (by omega) (by omega))
                  · exact caseOblig_at 148 466056 [(2, 20, false), (8, 20, true), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 148 (by omega) (by omega))
                · refine caseOblig_split 466056 8 21 (by omega) (by omega) [(8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                  · refine caseOblig_split 466056 3 20 (by omega) (by omega) [(8, 21, true), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                    · exact caseOblig_at 4 466056 [(3, 20, true), (8, 21, true), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 4 (by omega) (by omega))
                    · exact caseOblig_at 31 466056 [(3, 20, false), (8, 21, true), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 31 (by omega) (by omega))
                  · exact caseOblig_at 134 466056 [(8, 21, false), (8, 20, false), (9, 17, true), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 134 (by omega) (by omega))
              · exact caseOblig_at 45 466056 [(9, 17, false), (3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 45 (by omega) (by omega))
          · exact caseOblig_at 149 466056 [(8, 17, false), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 149 (by omega) (by omega))
      · exact caseOblig_at 163 466056 [(5, 17, false), (4, 17, true)] (by rfl) (hAll 163 (by omega) (by omega))
    · refine caseOblig_split 466056 2 17 (by omega) (by omega) [(4, 17, false)] ?_ ?_
      · exact caseOblig_at 164 466056 [(2, 17, true), (4, 17, false)] (by rfl) (hAll 164 (by omega) (by omega))
      · refine caseOblig_split 466056 8 17 (by omega) (by omega) [(2, 17, false), (4, 17, false)] ?_ ?_
        · refine caseOblig_split 466056 9 17 (by omega) (by omega) [(8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
          · refine caseOblig_split 466056 5 17 (by omega) (by omega) [(9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
            · refine caseOblig_split 466056 3 17 (by omega) (by omega) [(5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
              · refine caseOblig_split 466056 9 20 (by omega) (by omega) [(3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                · exact caseOblig_at 12 466056 [(9, 20, true), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 12 (by omega) (by omega))
                · refine caseOblig_split 466056 9 21 (by omega) (by omega) [(9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                  · refine caseOblig_split 466056 9 22 (by omega) (by omega) [(9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                    · exact caseOblig_at 126 466056 [(9, 22, true), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 126 (by omega) (by omega))
                    · refine caseOblig_split 466056 7 17 (by omega) (by omega) [(9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                      · refine caseOblig_split 466056 8 20 (by omega) (by omega) [(7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                        · refine caseOblig_split 466056 2 20 (by omega) (by omega) [(8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                          · refine caseOblig_split 466056 4 23 (by omega) (by omega) [(2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                            · refine caseOblig_split 466056 5 20 (by omega) (by omega) [(4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                              · exact caseOblig_at 154 466056 [(5, 20, true), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 154 (by omega) (by omega))
                              · refine caseOblig_split 466056 5 22 (by omega) (by omega) [(5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                · refine caseOblig_split 466056 6 17 (by omega) (by omega) [(5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                  · exact caseOblig_at 143 466056 [(6, 17, true), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 143 (by omega) (by omega))
                                  · refine caseOblig_split 466056 6 20 (by omega) (by omega) [(6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                    · refine caseOblig_split 466056 6 21 (by omega) (by omega) [(6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                      · refine caseOblig_split 466056 8 22 (by omega) (by omega) [(6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                        · exact caseOblig_at 139 466056 [(8, 22, true), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 139 (by omega) (by omega))
                                        · refine caseOblig_split 466056 4 18 (by omega) (by omega) [(8, 22, false), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                          · exact caseOblig_at 30 466056 [(4, 18, true), (8, 22, false), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 30 (by omega) (by omega))
                                          · exact caseOblig_at 1 466056 [(4, 18, false), (8, 22, false), (6, 21, true), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 1 (by omega) (by omega))
                                      · exact caseOblig_at 133 466056 [(6, 21, false), (6, 20, true), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 133 (by omega) (by omega))
                                    · exact caseOblig_at 145 466056 [(6, 20, false), (6, 17, false), (5, 22, true), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 145 (by omega) (by omega))
                                · exact caseOblig_at 144 466056 [(5, 22, false), (5, 20, false), (4, 23, true), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 144 (by omega) (by omega))
                            · exact caseOblig_at 58 466056 [(4, 23, false), (2, 20, true), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 58 (by omega) (by omega))
                          · exact caseOblig_at 146 466056 [(2, 20, false), (8, 20, true), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 146 (by omega) (by omega))
                        · refine caseOblig_split 466056 8 21 (by omega) (by omega) [(8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                          · refine caseOblig_split 466056 6 17 (by omega) (by omega) [(8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                            · exact caseOblig_at 120 466056 [(6, 17, true), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 120 (by omega) (by omega))
                            · refine caseOblig_split 466056 4 18 (by omega) (by omega) [(6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                              · refine caseOblig_split 466056 2 22 (by omega) (by omega) [(4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                · refine caseOblig_split 466056 4 19 (by omega) (by omega) [(2, 22, true), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                                  · exact caseOblig_at 7 466056 [(4, 19, true), (2, 22, true), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 7 (by omega) (by omega))
                                  · exact caseOblig_at 122 466056 [(4, 19, false), (2, 22, true), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 122 (by omega) (by omega))
                                · exact caseOblig_at 40 466056 [(2, 22, false), (4, 18, true), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 40 (by omega) (by omega))
                              · exact caseOblig_at 38 466056 [(4, 18, false), (6, 17, false), (8, 21, true), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 38 (by omega) (by omega))
                          · exact caseOblig_at 6 466056 [(8, 21, false), (8, 20, false), (7, 17, true), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 6 (by omega) (by omega))
                      · exact caseOblig_at 113 466056 [(7, 17, false), (9, 22, false), (9, 21, true), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 113 (by omega) (by omega))
                  · exact caseOblig_at 128 466056 [(9, 21, false), (9, 20, false), (3, 17, true), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 128 (by omega) (by omega))
              · refine caseOblig_split 466056 6 17 (by omega) (by omega) [(3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                · refine caseOblig_split 466056 8 20 (by omega) (by omega) [(6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                  · exact caseOblig_at 137 466056 [(8, 20, true), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 137 (by omega) (by omega))
                  · refine caseOblig_split 466056 8 21 (by omega) (by omega) [(8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                    · refine caseOblig_split 466056 8 22 (by omega) (by omega) [(8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                      · exact caseOblig_at 138 466056 [(8, 22, true), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 138 (by omega) (by omega))
                      · refine caseOblig_split 466056 2 19 (by omega) (by omega) [(8, 22, false), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] ?_ ?_
                        · exact caseOblig_at 0 466056 [(2, 19, true), (8, 22, false), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 0 (by omega) (by omega))
                        · exact caseOblig_at 124 466056 [(2, 19, false), (8, 22, false), (8, 21, true), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 124 (by omega) (by omega))
                    · exact caseOblig_at 136 466056 [(8, 21, false), (8, 20, false), (6, 17, true), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 136 (by omega) (by omega))
                · exact caseOblig_at 162 466056 [(6, 17, false), (3, 17, false), (5, 17, true), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 162 (by omega) (by omega))
            · exact caseOblig_at 116 466056 [(5, 17, false), (9, 17, true), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 116 (by omega) (by omega))
          · exact caseOblig_at 156 466056 [(9, 17, false), (8, 17, true), (2, 17, false), (4, 17, false)] (by rfl) (hAll 156 (by omega) (by omega))
        · exact caseOblig_at 157 466056 [(8, 17, false), (2, 17, false), (4, 17, false)] (by rfl) (hAll 157 (by omega) (by omega))
  · refine caseProp_of_caseOblig 694472 ?_
    refine caseOblig_split 694472 4 17 (by omega) (by omega) [] ?_ ?_
    · refine caseOblig_split 694472 5 17 (by omega) (by omega) [(4, 17, true)] ?_ ?_
      · refine caseOblig_split 694472 2 17 (by omega) (by omega) [(5, 17, true), (4, 17, true)] ?_ ?_
        · exact caseOblig_at 26 694472 [(2, 17, true), (5, 17, true), (4, 17, true)] (by rfl) (hAll 26 (by omega) (by omega))
        · refine caseOblig_split 694472 8 17 (by omega) (by omega) [(2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
          · refine caseOblig_split 694472 3 17 (by omega) (by omega) [(8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
            · refine caseOblig_split 694472 5 21 (by omega) (by omega) [(3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
              · exact caseOblig_at 24 694472 [(5, 21, true), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 24 (by omega) (by omega))
              · refine caseOblig_split 694472 5 23 (by omega) (by omega) [(5, 21, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
                · exact caseOblig_at 33 694472 [(5, 23, true), (5, 21, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 33 (by omega) (by omega))
                · exact caseOblig_at 37 694472 [(5, 23, false), (5, 21, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 37 (by omega) (by omega))
            · exact caseOblig_at 78 694472 [(3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 78 (by omega) (by omega))
          · exact caseOblig_at 150 694472 [(8, 17, false), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 150 (by omega) (by omega))
      · exact caseOblig_at 165 694472 [(5, 17, false), (4, 17, true)] (by rfl) (hAll 165 (by omega) (by omega))
    · exact caseOblig_at 97 694472 [(4, 17, false)] (by rfl) (hAll 97 (by omega) (by omega))
  · refine caseProp_of_caseOblig 466120 ?_
    refine caseOblig_split 466120 4 17 (by omega) (by omega) [] ?_ ?_
    · refine caseOblig_split 466120 5 17 (by omega) (by omega) [(4, 17, true)] ?_ ?_
      · refine caseOblig_split 466120 2 17 (by omega) (by omega) [(5, 17, true), (4, 17, true)] ?_ ?_
        · exact caseOblig_at 96 466120 [(2, 17, true), (5, 17, true), (4, 17, true)] (by rfl) (hAll 96 (by omega) (by omega))
        · refine caseOblig_split 466120 8 17 (by omega) (by omega) [(2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
          · refine caseOblig_split 466120 3 17 (by omega) (by omega) [(8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
            · refine caseOblig_split 466120 12 17 (by omega) (by omega) [(3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] ?_ ?_
              · exact caseOblig_at 23 466120 [(12, 17, true), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 23 (by omega) (by omega))
              · exact caseOblig_at 48 466120 [(12, 17, false), (3, 17, true), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 48 (by omega) (by omega))
            · exact caseOblig_at 5 466120 [(3, 17, false), (8, 17, true), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 5 (by omega) (by omega))
          · exact caseOblig_at 151 466120 [(8, 17, false), (2, 17, false), (5, 17, true), (4, 17, true)] (by rfl) (hAll 151 (by omega) (by omega))
      · exact caseOblig_at 166 466120 [(5, 17, false), (4, 17, true)] (by rfl) (hAll 166 (by omega) (by omega))
    · exact caseOblig_at 47 466120 [(4, 17, false)] (by rfl) (hAll 47 (by omega) (by omega))
  · refine caseProp_of_caseOblig 472264 ?_
    refine caseOblig_split 472264 4 17 (by omega) (by omega) [] ?_ ?_
    · exact caseOblig_at 36 472264 [(4, 17, true)] (by rfl) (hAll 36 (by omega) (by omega))
    · exact caseOblig_at 28 472264 [(4, 17, false)] (by rfl) (hAll 28 (by omega) (by omega))
  · exact caseProp_of_caseOblig 1677512 (caseOblig_at 11 1677512 [] (by rfl) (hAll 11 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 433288 (caseOblig_at 8 433288 [] (by rfl) (hAll 8 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 702664 (caseOblig_at 16 702664 [] (by rfl) (hAll 16 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 963784 (caseOblig_at 43 963784 [] (by rfl) (hAll 43 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 472280 (caseOblig_at 46 472280 [] (by rfl) (hAll 46 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1416392 (caseOblig_at 49 1416392 [] (by rfl) (hAll 49 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 826760 (caseOblig_at 44 826760 [] (by rfl) (hAll 44 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 734408 (caseOblig_at 9 734408 [] (by rfl) (hAll 9 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 990600 (caseOblig_at 13 990600 [] (by rfl) (hAll 13 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 466376 (caseOblig_at 18 466376 [] (by rfl) (hAll 18 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 368008 (caseOblig_at 17 368008 [] (by rfl) (hAll 17 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1781128 (caseOblig_at 52 1781128 [] (by rfl) (hAll 52 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 891272 (caseOblig_at 51 891272 [] (by rfl) (hAll 51 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1782984 (caseOblig_at 54 1782984 [] (by rfl) (hAll 54 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 892296 (caseOblig_at 53 892296 [] (by rfl) (hAll 53 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1520856 (caseOblig_at 2 1520856 [] (by rfl) (hAll 2 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 437640 (caseOblig_at 55 437640 [] (by rfl) (hAll 55 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 988296 (caseOblig_at 56 988296 [] (by rfl) (hAll 56 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1514632 (caseOblig_at 57 1514632 [] (by rfl) (hAll 57 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 891080 (caseOblig_at 60 891080 [] (by rfl) (hAll 60 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1006984 (caseOblig_at 59 1006984 [] (by rfl) (hAll 59 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 507272 (caseOblig_at 61 507272 [] (by rfl) (hAll 61 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 504968 (caseOblig_at 62 504968 [] (by rfl) (hAll 62 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 900232 (caseOblig_at 64 900232 [] (by rfl) (hAll 64 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1416584 (caseOblig_at 63 1416584 [] (by rfl) (hAll 63 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 834952 (caseOblig_at 65 834952 [] (by rfl) (hAll 65 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1882568 (caseOblig_at 66 1882568 [] (by rfl) (hAll 66 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 961672 (caseOblig_at 68 961672 [] (by rfl) (hAll 68 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 966104 (caseOblig_at 67 966104 [] (by rfl) (hAll 67 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1682568 (caseOblig_at 14 1682568 [] (by rfl) (hAll 14 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1047896 (caseOblig_at 70 1047896 [] (by rfl) (hAll 70 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1816776 (caseOblig_at 69 1816776 [] (by rfl) (hAll 69 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 765064 (caseOblig_at 71 765064 [] (by rfl) (hAll 71 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 900296 (caseOblig_at 73 900296 [] (by rfl) (hAll 73 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 499080 (caseOblig_at 35 499080 [] (by rfl) (hAll 35 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 957576 (caseOblig_at 72 957576 [] (by rfl) (hAll 72 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 956616 (caseOblig_at 74 956616 [] (by rfl) (hAll 74 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 765128 (caseOblig_at 76 765128 [] (by rfl) (hAll 76 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 965832 (caseOblig_at 75 965832 [] (by rfl) (hAll 75 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1030488 (caseOblig_at 77 1030488 [] (by rfl) (hAll 77 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 769240 (caseOblig_at 19 769240 [] (by rfl) (hAll 19 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 965976 (caseOblig_at 25 965976 [] (by rfl) (hAll 25 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 507848 (caseOblig_at 82 507848 [] (by rfl) (hAll 82 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 978264 (caseOblig_at 80 978264 [] (by rfl) (hAll 80 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1043928 (caseOblig_at 84 1043928 [] (by rfl) (hAll 84 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 974024 (caseOblig_at 79 974024 [] (by rfl) (hAll 79 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1940872 (caseOblig_at 81 1940872 [] (by rfl) (hAll 81 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1678536 (caseOblig_at 83 1678536 [] (by rfl) (hAll 83 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 507864 (caseOblig_at 85 507864 [] (by rfl) (hAll 85 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1027272 (caseOblig_at 86 1027272 [] (by rfl) (hAll 86 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1686728 (caseOblig_at 89 1686728 [] (by rfl) (hAll 89 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1817736 (caseOblig_at 88 1817736 [] (by rfl) (hAll 88 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1025416 (caseOblig_at 87 1025416 [] (by rfl) (hAll 87 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 896200 (caseOblig_at 90 896200 [] (by rfl) (hAll 90 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1479816 (caseOblig_at 92 1479816 [] (by rfl) (hAll 92 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 507352 (caseOblig_at 91 507352 [] (by rfl) (hAll 91 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1043848 (caseOblig_at 94 1043848 [] (by rfl) (hAll 94 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1752264 (caseOblig_at 93 1752264 [] (by rfl) (hAll 93 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 507080 (caseOblig_at 95 507080 [] (by rfl) (hAll 95 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1750216 (caseOblig_at 10 1750216 [] (by rfl) (hAll 10 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1815768 (caseOblig_at 39 1815768 [] (by rfl) (hAll 39 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1043800 (caseOblig_at 98 1043800 [] (by rfl) (hAll 98 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 2039176 (caseOblig_at 29 2039176 [] (by rfl) (hAll 29 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1813960 (caseOblig_at 99 1813960 [] (by rfl) (hAll 99 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1547464 (caseOblig_at 22 1547464 [] (by rfl) (hAll 22 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1047752 (caseOblig_at 101 1047752 [] (by rfl) (hAll 101 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1554632 (caseOblig_at 100 1554632 [] (by rfl) (hAll 100 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1817816 (caseOblig_at 104 1817816 [] (by rfl) (hAll 104 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1043656 (caseOblig_at 102 1043656 [] (by rfl) (hAll 102 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1045976 (caseOblig_at 103 1045976 [] (by rfl) (hAll 103 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1818072 (caseOblig_at 105 1818072 [] (by rfl) (hAll 105 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1027528 (caseOblig_at 32 1027528 [] (by rfl) (hAll 32 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1890696 (caseOblig_at 108 1890696 [] (by rfl) (hAll 108 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 768456 (caseOblig_at 107 768456 [] (by rfl) (hAll 107 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 888968 (caseOblig_at 110 888968 [] (by rfl) (hAll 110 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 2071752 (caseOblig_at 111 2071752 [] (by rfl) (hAll 111 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1023176 (caseOblig_at 109 1023176 [] (by rfl) (hAll 109 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1047768 (caseOblig_at 112 1047768 [] (by rfl) (hAll 112 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 2074824 (caseOblig_at 114 2074824 [] (by rfl) (hAll 114 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1048008 (caseOblig_at 115 1048008 [] (by rfl) (hAll 115 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1029256 (caseOblig_at 117 1029256 [] (by rfl) (hAll 117 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 299144 (caseOblig_at 119 299144 [] (by rfl) (hAll 119 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1808776 (caseOblig_at 118 1808776 [] (by rfl) (hAll 118 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 763016 (caseOblig_at 121 763016 [] (by rfl) (hAll 121 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 1025160 (caseOblig_at 123 1025160 [] (by rfl) (hAll 123 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 2070920 (caseOblig_at 132 2070920 [] (by rfl) (hAll 132 (by omega) (by omega)))
  · exact caseProp_of_caseOblig 2068616 (caseOblig_at 131 2068616 [] (by rfl) (hAll 131 (by omega) (by omega)))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
