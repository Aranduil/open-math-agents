import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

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


private def vertex (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

private theorem vertex_val (i : Fin 24) : vertex i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private def edgeBit (w i j : Nat) : Bool :=
  (i != j) && w.testBit (max i j * (max i j - 1) / 2 + min i j)

private def m8Word : Nat := 11836064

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

private def freeEdgeList : List (Nat × Nat) :=
  ((List.range 8).map fun i => (1, 2 + i)) ++
  ((List.range 9).flatMap fun i => (List.range 14).map fun j => (1 + i, 10 + j)) ++
  ((List.range 7).flatMap fun i => (List.range 7).map fun j => (10 + i, 17 + j))

private theorem ev_lt (u v : Fin 24) (h : isFreePair u.val v.val = true) : ev u.val v.val < 183 := by
  have chk : ∀ u v : Fin 24, isFreePair u.val v.val = true → ev u.val v.val < 183 := by decide +kernel
  exact chk u v h

private theorem ev_spec (u v : Fin 24) (h : isFreePair u.val v.val = true) :
    freeEdgeList[ev u.val v.val]? = some (min u.val v.val, max u.val v.val) := by
  have chk : ∀ u v : Fin 24, isFreePair u.val v.val = true →
      freeEdgeList[ev u.val v.val]? = some (min u.val v.val, max u.val v.val) := by decide +kernel
  exact chk u v h

private theorem ev_symm (u v : Nat) : ev u v = ev v u := by
  simp only [ev, min_comm, max_comm]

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

private def nonemptyB (bw : Nat) : Bool :=
  (List.range 7).any fun i =>
    (List.range 7).any fun j =>
      (i < j) && !edgeBit bw i j &&
      (List.range 7).any fun k =>
        (j < k) && !edgeBit bw i k && !edgeBit bw j k

private def decodeComb (aw bw tag : Nat) : Option (Nat × Nat) :=
  let sub := (tag >>> 3) % 32
  let a := (tag >>> 8) % 16
  let mask := (tag >>> 12) % 16384
  let b := (tag >>> 26) % 8
  match sub with
  | 0 => if a < b && b < 8 && edgeBit m8Word a b then some (0, (1 <<< ev 1 (2 + a)) ||| (1 <<< ev 1 (2 + b))) else none
  | 1 => if popCount 8 mask == 4 then some (0, orMask 8 mask (fun i => 1 <<< ev 1 (2 + i))) else none
  | 2 => if popCount 7 mask == 4 then some (0, orMask 7 mask (fun i => 1 <<< ev 1 (10 + i))) else none
  | 3 => if a < 7 && popCount 9 mask == 8 then some (0, orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a))) else none
  | 4 => if 1 ≤ a && a < 10 && popCount 14 mask == 9 then some (0, orMask 14 mask (fun k => 1 <<< ev a (10 + k))) else none
  | 5 => if a < 7 && popCount 9 mask == 8 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (17 + a)), 0) else none
  | 6 => if a < 7 && popCount 9 mask == 9 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a)), 0) else none
  | 7 => if a < 8 then
      let dm := degWord 8 m8Word a
      let need := if 7 > dm + 1 then 7 - dm - 1 else 0
      if need > 0 && popCount 14 mask == 14 - need + 1 then some (orMask 14 mask (fun k => 1 <<< ev (2 + a) (10 + k)), 0) else none
    else none
  | 8 => if a < 8 then
      let dm := degWord 8 m8Word a
      let need := if 7 > dm then 7 - dm else 0
      if need > 0 && popCount 14 mask == 14 - need + 1 then some ((1 <<< ev 1 (2 + a)) ||| orMask 14 mask (fun k => 1 <<< ev (2 + a) (10 + k)), 0) else none
    else none
  | 9 => if a < 7 then
      let da := degWord 7 aw a
      let need := if 5 > da then 5 - da else 0
      if need > 0 && popCount 7 mask == 7 - need + 1 then some (orMask 7 mask (fun k => 1 <<< ev (10 + a) (17 + k)), 0) else none
    else none
  | 10 => if a < 7 then
      let da := degWord 7 aw a
      let need6 := if 6 > da then 6 - da else 0
      let su := 183 + a
      if need6 > 7 && popCount 9 mask == 8 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a)), 0)
      else if need6 > 0 && need6 ≤ 7 && popCount 9 mask == 8 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (10 + a)), 1 <<< su)
      else none
    else none
  | 11 => if a < 7 then
      let da := degWord 7 aw a
      let need6 := if 6 > da then 6 - da else 0
      let su := 183 + a
      if need6 > 0 && need6 ≤ 7 && popCount 7 mask == 7 - need6 + 1 then some ((1 <<< su) ||| orMask 7 mask (fun k => 1 <<< ev (10 + a) (17 + k)), 0)
      else none
    else none
  | 12 => if a < 7 then
      let db := degWord 7 bw a
      let need := if 5 > db then 5 - db else 0
      if need > 0 && popCount 7 mask == 7 - need + 1 then some (orMask 7 mask (fun k => 1 <<< ev (17 + a) (10 + k)), 0) else none
    else none
  | 13 => if a < 7 then
      let db := degWord 7 bw a
      let need6 := if 6 > db then 6 - db else 0
      let su := 190 + a
      if need6 > 7 && popCount 9 mask == 7 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (17 + a)), 0)
      else if need6 > 0 && need6 ≤ 7 && popCount 9 mask == 7 then some (orMask 9 mask (fun k => 1 <<< ev (1 + k) (17 + a)), 1 <<< su)
      else none
    else none
  | 14 => if a < 7 then
      let db := degWord 7 bw a
      let need6 := if 6 > db then 6 - db else 0
      let su := 190 + a
      if need6 > 0 && need6 ≤ 7 && popCount 7 mask == 7 - need6 + 1 then some ((1 <<< su) ||| orMask 7 mask (fun k => 1 <<< ev (17 + a) (10 + k)), 0)
      else none
    else none
  | 15 => if a < 8 && nonemptyB bw && popCount 7 mask == 7 then some (orMask 7 mask (fun k => 1 <<< ev (2 + a) (17 + k)), 0) else none
  | 16 => if a < b && b < 8 && edgeBit m8Word a b && popCount 7 mask == 4 then
      some (0, orMask 7 mask (fun k => (1 <<< ev (2 + a) (10 + k)) ||| (1 <<< ev (2 + b) (10 + k)))) else none
  | 17 => if a < b && b < 8 && edgeBit m8Word a b && popCount 7 mask == 4 then
      some (0, orMask 7 mask (fun k => (1 <<< ev (2 + a) (17 + k)) ||| (1 <<< ev (2 + b) (17 + k)))) else none
  | _ => none

private def freeEdgesSym : List (Nat × Nat) :=
  let B := (List.range 7).map (17 + ·)
  let A := (List.range 7).map (10 + ·)
  let M := (List.range 8).map (2 + ·)
  let uSeq := B ++ A ++ M ++ [1]
  let vSeq := A ++ B ++ M ++ [1]
  let raw := uSeq.flatMap fun u => vSeq.flatMap fun v => if u == v then [] else [(min u v, max u v)]
  let clean := raw.filter fun pr =>
    !((pr.1 == 0) || (2 ≤ pr.1 && pr.1 < 10 && 2 ≤ pr.2 && pr.2 < 10) ||
      (10 ≤ pr.1 && pr.1 < 17 && 10 ≤ pr.2 && pr.2 < 17) ||
      (17 ≤ pr.1 && pr.1 < 24 && 17 ≤ pr.2 && pr.2 < 24))
  clean.eraseDups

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

private def symSpecClauses (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim : Nat) (nv : Nat) : List (Nat × Nat) × Nat :=
  let pairs := takePairs kind perm freeEdges dLim
  let rec go : List (Nat × Nat) → Option Nat → Nat → List (Nat × Nat) → List (Nat × Nat) × Nat
    | [], _, nv, acc => (acc.reverse, nv)
    | (u, v) :: rest, prev, nv, acc =>
      let pneg := match prev with | none => 0 | some p => 1 <<< p
      let c0 := (1 <<< v, pneg ||| (1 <<< u))
      match rest with
      | [] => ((c0 :: acc).reverse, nv)
      | _ :: _ =>
        let e := nv
        let c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
        let c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
        go rest (some e) (nv + 1) (c2 :: c1 :: c0 :: acc)
  go pairs none nv []

private def symClauses (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) (freeEdges : List (Nat × Nat)) (dLim : Nat) (nv0 : Nat) : List (Nat × Nat) :=
  (specs.foldl (fun (st : List (Nat × Nat) × Nat) (pr : Nat × Nat) =>
    let auts := if pr.1 == 0 then autsM else if pr.1 == 1 then autsA else autsB
    let perm := auts.getD pr.2 []
    let (cls, nv') := symSpecClauses pr.1 perm freeEdges dLim st.2
    (st.1 ++ cls, nv')) ([], nv0)).1

private def isAutWord (n w : Nat) (p : List Nat) : Bool :=
  p.length == n &&
  (List.range n).all (fun i => p.getD i n < n) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    (i == j || p.getD i n != p.getD j n) &&
    (edgeBit w i j == edgeBit w (p.getD i n) (p.getD j n)))

private def decodeOne (aw bw : Nat) (symTree : BTree (Option (Nat × Nat))) (cubeCls : List (Nat × Nat)) (tag : Nat) : Option (Nat × Nat) :=
  match tag % 8 with
  | 0 => decodeK4 aw bw tag
  | 1 => decodeI5 aw bw tag
  | 2 => decodeI4R aw bw tag
  | 3 => decodeComb aw bw tag
  | 4 => let idx := tag >>> 3; if idx < 2048 then symTree.get idx else none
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
  let symTree := loadTreeAux (BTree.mkD (none : Option (Nat × Nat)) 11) 0 (symCls.map some)
  let tags := (packed.foldl (fun acc w => unpackTagsAux 4 w acc) []).reverse
  tags.mapM (decodeOne aw bw symTree cubeCls)

private def checkLeaf (aw bw : Nat) (symCls cubeCls : List (Nat × Nat))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  match decodeTags aw bw symCls cubeCls packedTags with
  | none => false
  | some cs =>
    match loadTree depth cs with
    | none => false
    | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

private def checkCore (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat) : Bool :=
  autsM.all (isAutWord 8 m8Word) &&
  autsA.all (isAutWord 7 aw) &&
  autsB.all (isAutWord 7 bw) &&
  let symCls := symClauses autsM autsA autsB specs freeEdgesSym 12 197
  checkLeaf aw bw symCls cube depth bits mask perChunkM1 steps fuel packedTags chunks

private inductive CTree where
  | leaf (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat)
  | node (v : Nat) (pos neg : CTree)

private def checkTreeAux (aw bw : Nat) (symCls : List (Nat × Nat)) (cube : List (Nat × Nat)) : CTree → Bool
  | .leaf d b m pc st fl pt ch => checkLeaf aw bw symCls cube d b m pc st fl pt ch
  | .node v pos neg =>
    checkTreeAux aw bw symCls ((1 <<< v, 0) :: cube) pos &&
    checkTreeAux aw bw symCls ((0, 1 <<< v) :: cube) neg

private def checkTree (aw bw : Nat) (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (cube : List (Nat × Nat)) (tr : CTree) : Bool :=
  autsM.all (isAutWord 8 m8Word) &&
  autsA.all (isAutWord 7 aw) &&
  autsB.all (isAutWord 7 bw) &&
  let symCls := symClauses autsM autsA autsB specs freeEdgesSym 12 197
  checkTreeAux aw bw symCls cube tr

-- Basic bit/orMask/popCount helpers
private lemma shiftLeft_one_eq_bit (v : Nat) : (1 <<< v) = bit v := rfl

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

private lemma validCl_pos {a : Nat → Bool} {p : Nat} (h : ∃ w, p.testBit w = true ∧ a w = true) :
    validCl a (p, 0) :=
  ⟨by simp, let ⟨w, hw1, hw2⟩ := h; ⟨w, Or.inl ⟨hw1, hw2⟩⟩⟩

private lemma validCl_neg {a : Nat → Bool} {n : Nat} (h : ∃ w, n.testBit w = true ∧ a w = false) :
    validCl a (0, n) :=
  ⟨by simp, let ⟨w, hw1, hw2⟩ := h; ⟨w, Or.inr ⟨hw1, hw2⟩⟩⟩

private lemma land_orMask_shift_zero {k : Nat} {m : Nat} {f : Nat → Nat} {v : Nat}
    (h : ∀ i < k, m.testBit i = true → (f i).testBit v = false) :
    orMask k m f &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
  by_cases hw : v = w
  · subst hw
    have hfm : (orMask k m f).testBit v = false := by
      rw [Bool.eq_false_iff]; intro hm
      rw [orMask_testBit] at hm
      rcases hm with ⟨i, hi, hmi, hfi⟩
      have := h i hi hmi
      simp [this] at hfi
    simp [hfm]
  · simp [hw]

private lemma val_vertex (x : Nat) (hx : x < 24) : (vertex x).val = x :=
  Nat.mod_eq_of_lt hx

private lemma if_some_eq_some {c : Bool} {v cl : Nat × Nat}
    (h : (if c = true then some v else none) = some cl) : c = true ∧ v = cl := by
  by_cases hc : c = true
  · rw [if_pos hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h; cases h

private lemma if_prop_some_eq_some {P : Prop} [Decidable P] {o : Option (Nat × Nat)} {cl : Nat × Nat}
    (h : (if P then o else none) = some cl) : P ∧ o = some cl := by
  by_cases hp : P
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

private lemma getD_lt_eq {α : Type} (l : List α) (i : Nat) (h : i < l.length) (d1 d2 : α) :
    l.getD i d1 = l.getD i d2 := by
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]

-- Model & Graph soundness
private structure Model (aw bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj] : Prop where
  noK4 : G.CliqueFree 4
  noI5 : Gᶜ.CliqueFree 5
  noTri : ∀ S ⊆ univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S
  outR : ∀ S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S
  adj01 : G.Adj 0 1
  not0M : ∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x
  degL : ∀ v : Fin 24, v.val < 10 →
    ((univ.filter (fun u : Fin 24 => u.val < 10)).filter (G.Adj v)).card ≤ 4 ∧
    ((univ.filter (fun u : Fin 24 => 10 ≤ u.val)).filter (G.Adj v)).card ≤ 8 ∧
    7 ≤ G.degree v
  degR : ∀ u : Fin 24, 10 ≤ u.val →
    5 ≤ ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ∧
    2 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ∧
    ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ≤ 8 ∧
    8 ≤ G.degree u
  common01 : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3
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
  simp only [isFixed, min_eq_left hle, max_eq_right hle] at hf
  split_ifs at hf with h0 hv1 hv10 hv17 hM8 hA hB
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    have hv1' : v = 1 := beq_iff_eq.mp hv1
    subst hv1'
    injection hf with hb; subst hb
    simpa [vertex] using hM.adj01
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    have hvne : v ≠ 1 := fun h => hv1 (beq_iff_eq.mpr h)
    injection hf with hb; subst hb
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
    have ev' : vertex v = ⟨10 + (v - 10), by omega⟩ := by ext; simp [vertex]; omega
    rw [e0, ev']
    simpa using hM.yes0A ⟨v - 10, by omega⟩
  · have hu0 : u = 0 := beq_iff_eq.mp h0
    subst hu0
    injection hf with hb; subst hb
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
  simp only [isFixed, min_eq_left hle, max_eq_right hle] at hf
  unfold isFreePair
  rw [min_eq_left hle, max_eq_right hle]
  by_cases h0 : u = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hf
    split_ifs at hf
  · by_cases hu1 : u = 1
    · subst hu1
      by_cases hv10 : v < 10
      · simp [hv10]; omega
      · simp [show ¬ v < 10 by omega, hv, show 10 ≤ v by omega]
    · have hne0 : (u == 0) = false := beq_false_of_ne h0
      rw [if_neg (by simp [hne0])] at hf
      by_cases hv10 : v < 10
      · have hM' : (2 ≤ u && u < 10 && v < 10) = true := by simp; omega
        rw [if_pos hM'] at hf; cases hf
      · have hM' : (2 ≤ u && u < 10 && v < 10) = false := by simp; omega
        rw [if_neg (by simp [hM'])] at hf
        by_cases hu10 : u < 10
        · have : (1 ≤ u && u < 10 && 10 ≤ v && v < 24) = true := by simp; omega
          simp [this]
        · by_cases hv17 : v < 17
          · have hA' : (10 ≤ u && u < 17 && v < 17) = true := by simp; omega
            rw [if_pos hA'] at hf; cases hf
          · by_cases hu17 : u < 17
            · have : (10 ≤ u && u < 17 && 17 ≤ v && v < 24) = true := by simp; omega
              simp [this]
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
  · simp only [Option.map_eq_some_iff] at hd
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
      have h01 : G.Adj (vertex v0) (vertex v1) := by by_contra hf; exact hno ⟨(v0,v1), by simp, by omega, by omega, by omega, by simp [hf]⟩
      have h02 : G.Adj (vertex v0) (vertex v2) := by by_contra hf; exact hno ⟨(v0,v2), by simp, by omega, by omega, by omega, by simp [hf]⟩
      have h03 : G.Adj (vertex v0) (vertex v3) := by by_contra hf; exact hno ⟨(v0,v3), by simp, by omega, by omega, by omega, by simp [hf]⟩
      have h12 : G.Adj (vertex v1) (vertex v2) := by by_contra hf; exact hno ⟨(v1,v2), by simp, by omega, by omega, by omega, by simp [hf]⟩
      have h13 : G.Adj (vertex v1) (vertex v3) := by by_contra hf; exact hno ⟨(v1,v3), by simp, by omega, by omega, by omega, by simp [hf]⟩
      have h23 : G.Adj (vertex v2) (vertex v3) := by by_contra hf; exact hno ⟨(v2,v3), by simp, by omega, by omega, by omega, by simp [hf]⟩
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
        · exact absurd rfl hxy
        · exact h01
        · exact h02
        · exact h03
        · exact (G.adj_comm _ _).mp h01
        · exact absurd rfl hxy
        · exact h12
        · exact h13
        · exact (G.adj_comm _ _).mp h02
        · exact (G.adj_comm _ _).mp h12
        · exact absurd rfl hxy
        · exact h23
        · exact (G.adj_comm _ _).mp h03
        · exact (G.adj_comm _ _).mp h13
        · exact (G.adj_comm _ _).mp h23
        · exact absurd rfl hxy
      exact hM.noK4 S ⟨hp, hcard⟩
    exact validCl_neg (addPairs_foldlM_sound hM ha _ 0 neg hadd hps)

private theorem decodeI5_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI5 aw bw tag = some cl) : validCl a cl := by
  unfold decodeI5 at hd
  dsimp only at hd
  split_ifs at hd with hlt
  · simp only [Option.map_eq_some_iff] at hd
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
      have h01 : ¬ G.Adj (vertex v0) (vertex v1) := fun h => hno ⟨(v0,v1), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h02 : ¬ G.Adj (vertex v0) (vertex v2) := fun h => hno ⟨(v0,v2), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h03 : ¬ G.Adj (vertex v0) (vertex v3) := fun h => hno ⟨(v0,v3), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h04 : ¬ G.Adj (vertex v0) (vertex v4) := fun h => hno ⟨(v0,v4), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h12 : ¬ G.Adj (vertex v1) (vertex v2) := fun h => hno ⟨(v1,v2), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h13 : ¬ G.Adj (vertex v1) (vertex v3) := fun h => hno ⟨(v1,v3), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h14 : ¬ G.Adj (vertex v1) (vertex v4) := fun h => hno ⟨(v1,v4), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h23 : ¬ G.Adj (vertex v2) (vertex v3) := fun h => hno ⟨(v2,v3), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h24 : ¬ G.Adj (vertex v2) (vertex v4) := fun h => hno ⟨(v2,v4), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h34 : ¬ G.Adj (vertex v3) (vertex v4) := fun h => hno ⟨(v3,v4), by simp, by omega, by omega, by omega, by simp [h]⟩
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
        · exact absurd rfl hxy
        · exact h01
        · exact h02
        · exact h03
        · exact h04
        · exact fun h => h01 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
        · exact h12
        · exact h13
        · exact h14
        · exact fun h => h02 ((G.adj_comm _ _).mp h)
        · exact fun h => h12 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
        · exact h23
        · exact h24
        · exact fun h => h03 ((G.adj_comm _ _).mp h)
        · exact fun h => h13 ((G.adj_comm _ _).mp h)
        · exact fun h => h23 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
        · exact h34
        · exact fun h => h04 ((G.adj_comm _ _).mp h)
        · exact fun h => h14 ((G.adj_comm _ _).mp h)
        · exact fun h => h24 ((G.adj_comm _ _).mp h)
        · exact fun h => h34 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
      exact hM.noI5 S ⟨hp, hcard⟩
    exact validCl_pos (addPairs_foldlM_sound hM ha _ 0 pos hadd hps)

private theorem decodeI4R_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool} (ha : ∀ v < 183, a v = assignment0 G v)
    {tag : Nat} {cl : Nat × Nat} (hd : decodeI4R aw bw tag = some cl) : validCl a cl := by
  unfold decodeI4R at hd
  dsimp only at hd
  split_ifs at hd with hlt
  · simp only [Option.map_eq_some_iff] at hd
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
      have h01 : ¬ G.Adj (vertex v0) (vertex v1) := fun h => hno ⟨(v0,v1), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h02 : ¬ G.Adj (vertex v0) (vertex v2) := fun h => hno ⟨(v0,v2), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h03 : ¬ G.Adj (vertex v0) (vertex v3) := fun h => hno ⟨(v0,v3), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h12 : ¬ G.Adj (vertex v1) (vertex v2) := fun h => hno ⟨(v1,v2), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h13 : ¬ G.Adj (vertex v1) (vertex v3) := fun h => hno ⟨(v1,v3), by simp, by omega, by omega, by omega, by simp [h]⟩
      have h23 : ¬ G.Adj (vertex v2) (vertex v3) := fun h => hno ⟨(v2,v3), by simp, by omega, by omega, by omega, by simp [h]⟩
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
        · exact absurd rfl hxy
        · exact h01
        · exact h02
        · exact h03
        · exact fun h => h01 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
        · exact h12
        · exact h13
        · exact fun h => h02 ((G.adj_comm _ _).mp h)
        · exact fun h => h12 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
        · exact h23
        · exact fun h => h03 ((G.adj_comm _ _).mp h)
        · exact fun h => h13 ((G.adj_comm _ _).mp h)
        · exact fun h => h23 ((G.adj_comm _ _).mp h)
        · exact absurd rfl hxy
      exact hM.outR S hsub ⟨hp, hcard⟩
    exact validCl_pos (addPairs_foldlM_sound hM ha _ 0 pos hadd hps)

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
    exact (edgeBit_adj_iff n start w hsz hpin ha hy).symm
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
  push_neg at hno
  let T := ((Finset.range n).filter (fun i => mask.testBit i)).image f
  have hsub : T ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hmem i hi.1 hi.2 (hno i hi.1 hi.2)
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
  have hbad : (D.filter (fun x => ¬ Q x)).card ≤ D.card - need := by
    have hsum := Finset.card_filter_add_card_filter_not (s := D) (p := Q)
    omega
  have hfle := Finset.card_filter_le D Q
  have hlt' : D.card - need < popCount n mask := by omega
  by_contra hno
  push_neg at hno
  have h1 := exists_false_of_card_le (Q := fun x => ¬ Q x) hf hbad hlt'
    (fun i hi _ hnq => Finset.mem_filter.mpr ⟨hD_mem i hi, hnq⟩)
  rcases h1 with ⟨i, hi, hm, hnnq⟩
  exact hnnq (hno i hi hm)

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
    (hsuA : ∀ i < 7, a (183 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (10 + i)))).card))
    (hsuB : ∀ i < 7, a (190 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (17 + i)))).card))
    {tag : Nat} {cl : Nat × Nat} (hd : decodeComb aw bw tag = some cl) : validCl a cl := by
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
      · have hx1 : 1 ≤ x.val := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
        refine Or.inr ⟨x.val - 1, by omega,
          Fin.ext (by simp only [vertex, Nat.mod_eq_of_lt (by omega : 1 + (x.val - 1) < 24)]; exact Nat.add_sub_cancel' hx1)⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · decide
      · simp only [vertex, Nat.mod_eq_of_lt (by omega : 1 + k < 24)]; omega
  have h0L' : (0 : Fin 24) ∉ L' := by
    simp only [L', mem_image, mem_range]; rintro ⟨k, hk, h⟩
    have := congrArg Fin.val h; simp [vertex] at this; omega
  have hL'card : L'.card = 9 := card_image_vertex_range 1 9 (by omega)
  have hR_eq : R = R_img := by
    ext x; simp only [R, R_img, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hx; exact ⟨x.val - 10, by omega, Fin.ext (by simp [vertex]; omega)⟩
    · rintro ⟨k, hk, rfl⟩; simp only [vertex, Nat.mod_eq_of_lt (by omega : 10 + k < 24)]; omega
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
    ext x; simp only [L, R, mem_union, mem_filter, mem_univ, true_and]; exact (iff_true_intro (Nat.lt_or_ge x.val 10)).symm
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
  revert hd
  generalize (tag >>> 8) % 16 = ai
  generalize (tag >>> 12) % 16384 = mask
  generalize (tag >>> 26) % 8 = bi
  intro hd
  split at hd
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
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
              exact (G.adj_comm _ _).mp hG1 | exact (G.adj_comm _ _).mp hG2 | exact (G.adj_comm _ _).mp hadjM
          exact hM.noTri S hsubL ⟨hpw, hcard⟩
        · exact validCl_neg ⟨ev 1 (2 + bi), by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or], by simp [ha2, hG2]⟩
      · exact validCl_neg ⟨ev 1 (2 + ai), by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or], by simp [ha1, hG1]⟩
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [beq_iff_eq] at hc
      have hdeg := (hM.degL 1 (by decide)).1
      change (L.filter (G.Adj 1)).card ≤ 4 at hdeg
      let S := (L.filter (G.Adj 1)).erase 0
      have h0in : (0 : Fin 24) ∈ L.filter (G.Adj 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, (G.adj_comm _ _).mp hM.adj01⟩
      have hScard : S.card ≤ 3 := by dsimp only [S]; rw [Finset.card_erase_of_mem h0in]; omega
      have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj 1 x)
        (vertex_range_inj 2 8 (by omega)) hScard (by omega)
        (fun i hi _ hadj => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [vertex] at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj⟩⟩)
      rcases h1 with ⟨i, hi, hm, hna⟩
      have hf : isFreePair 1 (2 + i) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + i), max_eq_right (by omega : 1 ≤ 2 + i)]; omega
      have hae := ev_free_val 1 (2 + i) (by omega) (by omega) hf
      refine validCl_neg ⟨ev 1 (2 + i), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨i, hi, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · have : ¬ G.Adj (vertex 1) (vertex (2 + i)) := hna; simp [hae, this]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [beq_iff_eq] at hc
      have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj 1 x)
        (vertex_range_inj 10 7 (by omega)) hM.common01 (by omega)
        (fun i hi _ hadj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩,
          (by ext; exact val_vertex _ (by omega) : vertex (10 + i) = ⟨10 + i, by omega⟩) ▸ hM.yes0A ⟨i, hi⟩, hadj⟩)
      rcases h1 with ⟨i, hi, hm, hna⟩
      have hf : isFreePair 1 (10 + i) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 10 + i), max_eq_right (by omega : 1 ≤ 10 + i)]; omega
      have hae := ev_free_val 1 (10 + i) (by omega) (by omega) hf
      refine validCl_neg ⟨ev 1 (10 + i), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨i, hi, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · have : ¬ G.Adj (vertex 1) (vertex (10 + i)) := hna; simp [hae, this]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hai, hpc⟩
      have hdeg := (hM.degR (vertex (10 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.2.1
      change (L.filter (G.Adj (vertex (10 + ai)))).card ≤ 8 at hdeg
      let S := (L.filter (G.Adj (vertex (10 + ai)))).erase 0
      have h0in : (0 : Fin 24) ∈ L.filter (G.Adj (vertex (10 + ai))) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, (G.adj_comm _ _).mp ?_⟩
        simpa [vertex, Nat.mod_eq_of_lt (by omega : 10 + ai < 24)] using hM.yes0A ⟨ai, hai⟩
      have hScard : S.card ≤ 7 := by dsimp only [S]; rw [Finset.card_erase_of_mem h0in]; omega
      have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
        (vertex_range_inj 1 9 (by omega)) hScard (by omega)
        (fun k hk _ hadj => Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [vertex] at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, (G.adj_comm _ _).mp hadj⟩⟩)
      rcases h1 with ⟨k, hk, hm, hna⟩
      have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
      have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
      refine validCl_neg ⟨ev (1 + k) (10 + ai), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hna]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨ha1, ha10⟩, hpc⟩
      have hdeg := (hM.degL (vertex ai) (by rw [val_vertex _ (by omega)]; omega)).2.1
      change (R.filter (G.Adj (vertex ai))).card ≤ 8 at hdeg
      have h1 := exists_false_of_card_le (mask := mask) (Q := fun x => G.Adj (vertex ai) x)
        (vertex_range_inj 10 14 (by omega)) hdeg (by omega)
        (fun k hk _ hadj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [vertex]; omega⟩, hadj⟩)
      rcases h1 with ⟨k, hk, hm, hna⟩
      have hf : isFreePair ai (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : ai ≤ 10 + k), max_eq_right (by omega : ai ≤ 10 + k)]; omega
      have hae := ev_free_val ai (10 + k) (by omega) (by omega) hf
      refine validCl_neg ⟨ev ai (10 + k), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hna]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hai, hpc⟩
      have hdeg := (hM.degR (vertex (17 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.1
      change 2 ≤ (L.filter (G.Adj (vertex (17 + ai)))).card at hdeg
      have h0not : ¬ G.Adj (vertex (17 + ai)) 0 := by
        intro h
        have h' : G.Adj 0 ⟨17 + ai, by omega⟩ := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + ai < 24)] using (G.adj_comm _ _).mp h
        exact hM.not0B ⟨ai, hai⟩ h'
      have hL'deg : 2 ≤ (L'.filter (G.Adj (vertex (17 + ai)))).card := by
        rw [hL_eq, Finset.filter_insert, if_neg h0not] at hdeg; exact hdeg
      have h1 := exists_true_of_ge (mask := mask) (Q := fun x => G.Adj x (vertex (17 + ai)))
        (vertex_range_inj 1 9 (by omega))
        (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
        (by simpa only [G.adj_comm] using hL'deg)
        (by rw [hL'card]; omega)
      rcases h1 with ⟨k, hk, hm, hadj⟩
      have hf : isFreePair (1 + k) (17 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 17 + ai), max_eq_right (by omega : 1 + k ≤ 17 + ai)]; omega
      have hae := ev_free_val (1 + k) (17 + ai) (by omega) (by omega) hf
      refine validCl_pos ⟨ev (1 + k) (17 + ai), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hadj]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hai, hpc⟩
      have hdeg := (hM.degR (vertex (10 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.1
      change 2 ≤ (L.filter (G.Adj (vertex (10 + ai)))).card at hdeg
      have h0nL' : (0 : Fin 24) ∉ L'.filter (G.Adj (vertex (10 + ai))) := fun h => h0L' (Finset.mem_filter.mp h).1
      have hL'deg : 1 ≤ (L'.filter (G.Adj (vertex (10 + ai)))).card := by
        rw [hL_eq, Finset.filter_insert] at hdeg
        split_ifs at hdeg
        · rw [Finset.card_insert_of_notMem h0nL'] at hdeg; omega
        · omega
      have h1 := exists_true_of_ge (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
        (vertex_range_inj 1 9 (by omega))
        (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
        (by simpa only [G.adj_comm] using hL'deg)
        (by rw [hL'card]; omega)
      rcases h1 with ⟨k, hk, hm, hadj⟩
      have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
      have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
      refine validCl_pos ⟨ev (1 + k) (10 + ai), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hadj]
  ·
    · obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd; obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hneed_pos, hpc⟩
      set dm := degWord 8 m8Word ai
      set need := if 7 > dm + 1 then 7 - dm - 1 else 0
      have hdeg := (hM.degL (vertex (2 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.2
      have hMcard := degWord_eq_card 8 2 m8Word G (by omega) hM.pinM hai
      have h0not : ¬ G.Adj (vertex (2 + ai)) 0 := by
        intro h
        have h' : G.Adj 0 ⟨2 + ai, by omega⟩ := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using (G.adj_comm _ _).mp h
        exact hM.not0M ⟨2 + ai, by omega⟩ (show 2 ≤ 2 + ai by omega) (show 2 + ai < 10 by omega) h'
      have huniv : G.degree (vertex (2 + ai)) = (L.filter (G.Adj (vertex (2 + ai)))).card + (R.filter (G.Adj (vertex (2 + ai)))).card := by
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        have hdisj : Disjoint (L.filter (G.Adj (vertex (2 + ai)))) (R.filter (G.Adj (vertex (2 + ai)))) :=
          Finset.disjoint_filter_filter hLR_disj
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, ← hLR_univ]
      have hLpart : (L.filter (G.Adj (vertex (2 + ai)))).card =
          (if G.Adj (vertex (2 + ai)) 1 then 1 else 0) +
          (M_set.filter (G.Adj (vertex (2 + ai)))).card := by
        have hnot1 : (1 : Fin 24) ∉ M_set.filter (G.Adj (vertex (2 + ai))) := by
          intro h; exact h1_M (Finset.mem_filter.mp h).1
        rw [hL_01M, Finset.filter_insert, if_neg h0not, Finset.filter_insert]
        by_cases h1adj : G.Adj (vertex (2 + ai)) 1
        · rw [if_pos h1adj, if_pos h1adj, Finset.card_insert_of_notMem hnot1, Nat.add_comm]
        · rw [if_neg h1adj, if_neg h1adj, Nat.zero_add]
      have hneedR : need ≤ (R.filter (G.Adj (vertex (2 + ai)))).card := by
        change degWord 8 m8Word ai = (M_set.filter (G.Adj (vertex (2 + ai)))).card at hMcard
        dsimp only [dm, need] at hneed_pos ⊢; split_ifs at hLpart hneed_pos ⊢ <;> omega
      have hneedR_pos : 0 < need := by dsimp only [dm, need] at hneed_pos ⊢; omega
      have h1 := exists_true_of_ge (mask := mask) (Q := G.Adj (vertex (2 + ai)))
        (vertex_range_inj 10 14 (by omega))
        (fun k hk => by rw [hR_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
        hneedR (by rw [hRcard]; omega)
      rcases h1 with ⟨k, hk, hm, hadj⟩
      have hf : isFreePair (2 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 10 + k), max_eq_right (by omega : 2 + ai ≤ 10 + k)]; omega
      have hae := ev_free_val (2 + ai) (10 + k) (by omega) (by omega) hf
      refine validCl_pos ⟨ev (2 + ai) (10 + k), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hadj]
  ·
    · obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd; obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hneed_pos, hpc⟩
      set dm := degWord 8 m8Word ai
      set need := if 7 > dm then 7 - dm else 0
      have hf1 : isFreePair 1 (2 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 ≤ 2 + ai), max_eq_right (by omega : 1 ≤ 2 + ai)]; omega
      have hae1 := ev_free_val 1 (2 + ai) (by omega) (by omega) hf1
      by_cases hG1 : G.Adj (vertex 1) (vertex (2 + ai))
      · refine validCl_pos ⟨ev 1 (2 + ai), by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or], by simp [hae1, hG1]⟩
      · have h1not : ¬ G.Adj (vertex (2 + ai)) 1 := fun h => hG1 ((G.adj_comm _ _).mp h)
        have hdeg := (hM.degL (vertex (2 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.2
        have hMcard := degWord_eq_card 8 2 m8Word G (by omega) hM.pinM hai
        have h0not : ¬ G.Adj (vertex (2 + ai)) 0 := by
          intro h
          have h' : G.Adj 0 ⟨2 + ai, by omega⟩ := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using (G.adj_comm _ _).mp h
          exact hM.not0M ⟨2 + ai, by omega⟩ (show 2 ≤ 2 + ai by omega) (show 2 + ai < 10 by omega) h'
        have huniv : G.degree (vertex (2 + ai)) = (L.filter (G.Adj (vertex (2 + ai)))).card + (R.filter (G.Adj (vertex (2 + ai)))).card := by
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hLR_disj), ← Finset.filter_union, ← hLR_univ]
        have hLpart : (L.filter (G.Adj (vertex (2 + ai)))).card = (M_set.filter (G.Adj (vertex (2 + ai)))).card := by
          rw [hL_01M, Finset.filter_insert, if_neg h0not, Finset.filter_insert, if_neg h1not]
        have hneedR : need ≤ (R.filter (G.Adj (vertex (2 + ai)))).card := by
          change degWord 8 m8Word ai = (M_set.filter (G.Adj (vertex (2 + ai)))).card at hMcard
          dsimp only [dm, need] at hneed_pos ⊢; split_ifs at hneed_pos ⊢ <;> omega
        have hneedR_pos : 0 < need := by dsimp only [dm, need] at hneed_pos ⊢; omega
        have h1 := exists_true_of_ge (mask := mask) (Q := G.Adj (vertex (2 + ai)))
          (vertex_range_inj 10 14 (by omega))
          (fun k hk => by rw [hR_eq]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedR (by rw [hRcard]; omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (2 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 10 + k), max_eq_right (by omega : 2 + ai ≤ 10 + k)]; omega
        have hae := ev_free_val (2 + ai) (10 + k) (by omega) (by omega) hf
        refine validCl_pos ⟨ev (2 + ai) (10 + k), ?_, ?_⟩
        · rw [Nat.testBit_or, Bool.or_eq_true, orMask_testBit]; exact Or.inr ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
        · simp [hae, hadj]
  ·
    · obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd; obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hneed_pos, hpc⟩
      set da := degWord 7 aw ai
      set need := if 5 > da then 5 - da else 0
      have hdeg := (hM.degR (vertex (10 + ai)) (by rw [val_vertex _ (by omega)]; omega)).1
      change 5 ≤ (R.filter (G.Adj (vertex (10 + ai)))).card at hdeg
      have hAcard := degWord_eq_card 7 10 aw G (by omega) hM.pinA hai
      have hRpart : (R.filter (G.Adj (vertex (10 + ai)))).card =
          (A_set.filter (G.Adj (vertex (10 + ai)))).card + (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
      have hneedB : need ≤ (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
        change degWord 7 aw ai = (A_set.filter (G.Adj (vertex (10 + ai)))).card at hAcard
        dsimp only [da, need] at hneed_pos ⊢; split_ifs at hneed_pos ⊢ <;> omega
      have hneedB_pos : 0 < need := by dsimp only [da, need] at hneed_pos ⊢; omega
      have h1 := exists_true_of_ge (mask := mask) (Q := G.Adj (vertex (10 + ai)))
        (vertex_range_inj 17 7 (by omega))
        (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
        hneedB (by rw [hBcard]; omega)
      rcases h1 with ⟨k, hk, hm, hadj⟩
      have hf : isFreePair (10 + ai) (17 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 10 + ai ≤ 17 + k), max_eq_right (by omega : 10 + ai ≤ 17 + k)]; omega
      have hae := ev_free_val (10 + ai) (17 + k) (by omega) (by omega) hf
      refine validCl_pos ⟨ev (10 + ai) (17 + k), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hadj]
  ·
    obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd
    by_cases hc1 : (decide ((if 6 > degWord 7 aw ai then 6 - degWord 7 aw ai else 0) > 7) && popCount 9 mask == 8) = true
    · rw [if_pos hc1] at hd
      have hda := degWord_eq_card 7 10 aw G (by omega) hM.pinA hai
      have : (A_set.filter (G.Adj (vertex (10 + ai)))).card ≤ 7 :=
        (Finset.card_filter_le _ _).trans (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
      have hc1_l := hc1.1
      split_ifs at hc1_l <;> omega
    · rw [if_neg hc1] at hd
      obtain ⟨hc2, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
      rcases hc2 with ⟨⟨_, _⟩, hpc⟩
      have hdisj : (orMask 9 mask fun k => 1 <<< ev (1 + k) (10 + ai)) &&& (1 <<< (183 + ai)) = 0 :=
        land_orMask_shift_zero fun k hk _ => by
          have hklt : ev (1 + k) (10 + ai) < 183 := ev_lt ⟨1 + k, by omega⟩ ⟨10 + ai, by omega⟩
            (by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega)
          simp only [testBit_one_shiftLeft, decide_eq_false_iff_not]; omega
      refine ⟨hdisj, ?_⟩
      have hsu := hsuA ai hai
      by_cases h3 : 3 ≤ (L.filter (G.Adj (vertex (10 + ai)))).card
      · have h0nL' : (0 : Fin 24) ∉ L'.filter (G.Adj (vertex (10 + ai))) := fun h => h0L' (Finset.mem_filter.mp h).1
        have hL'deg : 2 ≤ (L'.filter (G.Adj (vertex (10 + ai)))).card := by
          rw [hL_eq, Finset.filter_insert] at h3
          split_ifs at h3
          · rw [Finset.card_insert_of_notMem h0nL'] at h3; omega
          · omega
        have h1 := exists_true_of_ge (mask := mask) (Q := fun x => G.Adj x (vertex (10 + ai)))
          (vertex_range_inj 1 9 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          (by simpa only [G.adj_comm] using hL'deg)
          (by rw [hL'card]; omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (1 + k) (10 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 10 + ai), max_eq_right (by omega : 1 + k ≤ 10 + ai)]; omega
        have hae := ev_free_val (1 + k) (10 + ai) (by omega) (by omega) hf
        refine ⟨ev (1 + k) (10 + ai), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
        · simp [hae, hadj]
      · refine ⟨183 + ai, Or.inr ⟨by simp only [testBit_one_shiftLeft, decide_true], ?_⟩⟩
        simpa [L, h3] using hsu
  ·
    · obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd; obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨hpos, hle7⟩, hpc⟩
      have hsu := hsuA ai hai
      by_cases h3 : 3 ≤ (L.filter (G.Adj (vertex (10 + ai)))).card
      · refine validCl_pos ⟨183 + ai, by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or], ?_⟩
        simpa [L, h3] using hsu
      · set da := degWord 7 aw ai
        set need6 := if 6 > da then 6 - da else 0
        have hdeg := (hM.degR (vertex (10 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.2.2
        have huniv : G.degree (vertex (10 + ai)) = (L.filter (G.Adj (vertex (10 + ai)))).card + (R.filter (G.Adj (vertex (10 + ai)))).card := by
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hLR_disj), ← Finset.filter_union, ← hLR_univ]
        have hAcard := degWord_eq_card 7 10 aw G (by omega) hM.pinA hai
        have hRpart : (R.filter (G.Adj (vertex (10 + ai)))).card =
            (A_set.filter (G.Adj (vertex (10 + ai)))).card + (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
        have hneedB : need6 ≤ (B_set.filter (G.Adj (vertex (10 + ai)))).card := by
          change degWord 7 aw ai = (A_set.filter (G.Adj (vertex (10 + ai)))).card at hAcard
          dsimp only [da, need6] at hpos hle7 ⊢; split_ifs at hpos hle7 ⊢ <;> omega
        have hneedB_pos : 0 < need6 := by dsimp only [da, need6] at hpos ⊢; omega
        have h1 := exists_true_of_ge (mask := mask) (Q := G.Adj (vertex (10 + ai)))
          (vertex_range_inj 17 7 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedB (by rw [hBcard]; omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (10 + ai) (17 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 10 + ai ≤ 17 + k), max_eq_right (by omega : 10 + ai ≤ 17 + k)]; omega
        have hae := ev_free_val (10 + ai) (17 + k) (by omega) (by omega) hf
        refine validCl_pos ⟨ev (10 + ai) (17 + k), ?_, ?_⟩
        · rw [Nat.testBit_or, Bool.or_eq_true, orMask_testBit]; exact Or.inr ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
        · simp [hae, hadj]
  ·
    · obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd; obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨hneed_pos, hpc⟩
      set db := degWord 7 bw ai
      set need := if 5 > db then 5 - db else 0
      have hdeg := (hM.degR (vertex (17 + ai)) (by rw [val_vertex _ (by omega)]; omega)).1
      change 5 ≤ (R.filter (G.Adj (vertex (17 + ai)))).card at hdeg
      have hBcard := degWord_eq_card 7 17 bw G (by omega) hM.pinB hai
      have hRpart : (R.filter (G.Adj (vertex (17 + ai)))).card =
          (A_set.filter (G.Adj (vertex (17 + ai)))).card + (B_set.filter (G.Adj (vertex (17 + ai)))).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
      have hneedA : need ≤ (A_set.filter (G.Adj (vertex (17 + ai)))).card := by
        change degWord 7 bw ai = (B_set.filter (G.Adj (vertex (17 + ai)))).card at hBcard
        dsimp only [db, need] at hneed_pos ⊢; split_ifs at hneed_pos ⊢ <;> omega
      have hneedA_pos : 0 < need := by dsimp only [db, need] at hneed_pos ⊢; omega
      have h1 := exists_true_of_ge (mask := mask) (Q := G.Adj (vertex (17 + ai)))
        (vertex_range_inj 10 7 (by omega))
        (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
        hneedA (by rw [hAcard]; omega)
      rcases h1 with ⟨k, hk, hm, hadj⟩
      have hf : isFreePair (17 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_right (by omega : 10 + k ≤ 17 + ai), max_eq_left (by omega : 10 + k ≤ 17 + ai)]; omega
      have hae := ev_free_val (17 + ai) (10 + k) (by omega) (by omega) hf
      refine validCl_pos ⟨ev (17 + ai) (10 + k), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hadj]
  ·
    obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd
    by_cases hc1 : (decide ((if 6 > degWord 7 bw ai then 6 - degWord 7 bw ai else 0) > 7) && popCount 9 mask == 7) = true
    · rw [if_pos hc1] at hd
      have hdb := degWord_eq_card 7 17 bw G (by omega) hM.pinB hai
      have : (B_set.filter (G.Adj (vertex (17 + ai)))).card ≤ 7 :=
        (Finset.card_filter_le _ _).trans (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
      have hc1_l := hc1.1
      split_ifs at hc1_l <;> omega
    · rw [if_neg hc1] at hd
      obtain ⟨hc2, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
      rcases hc2 with ⟨⟨_, _⟩, hpc⟩
      have hdisj : (orMask 9 mask fun k => 1 <<< ev (1 + k) (17 + ai)) &&& (1 <<< (190 + ai)) = 0 :=
        land_orMask_shift_zero fun k hk _ => by
          have hklt : ev (1 + k) (17 + ai) < 183 := ev_lt ⟨1 + k, by omega⟩ ⟨17 + ai, by omega⟩
            (by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 17 + ai), max_eq_right (by omega : 1 + k ≤ 17 + ai)]; omega)
          simp only [testBit_one_shiftLeft, decide_eq_false_iff_not]; omega
      refine ⟨hdisj, ?_⟩
      have hsu := hsuB ai hai
      by_cases h3 : 3 ≤ (L.filter (G.Adj (vertex (17 + ai)))).card
      · have h0not : ¬ G.Adj (vertex (17 + ai)) 0 := by
          intro h
          have h' : G.Adj 0 ⟨17 + ai, by omega⟩ := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + ai < 24)] using (G.adj_comm _ _).mp h
          exact hM.not0B ⟨ai, hai⟩ h'
        have hL'deg : 3 ≤ (L'.filter (G.Adj (vertex (17 + ai)))).card := by
          rw [hL_eq, Finset.filter_insert, if_neg h0not] at h3; exact h3
        have h1 := exists_true_of_ge (mask := mask) (Q := fun x => G.Adj x (vertex (17 + ai)))
          (vertex_range_inj 1 9 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          (by simpa only [G.adj_comm] using hL'deg)
          (by rw [hL'card]; omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (1 + k) (17 + ai) = true := by unfold isFreePair; simp [min_eq_left (by omega : 1 + k ≤ 17 + ai), max_eq_right (by omega : 1 + k ≤ 17 + ai)]; omega
        have hae := ev_free_val (1 + k) (17 + ai) (by omega) (by omega) hf
        refine ⟨ev (1 + k) (17 + ai), Or.inl ⟨?_, ?_⟩⟩
        · rw [orMask_testBit]; exact ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
        · simp [hae, hadj]
      · refine ⟨190 + ai, Or.inr ⟨by simp only [testBit_one_shiftLeft, decide_true], ?_⟩⟩
        simpa [L, h3] using hsu
  ·
    · obtain ⟨hai, hd⟩ := if_prop_some_eq_some hd; obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨hpos, hle7⟩, hpc⟩
      have hsu := hsuB ai hai
      by_cases h3 : 3 ≤ (L.filter (G.Adj (vertex (17 + ai)))).card
      · refine validCl_pos ⟨190 + ai, by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or], ?_⟩
        simpa [L, h3] using hsu
      · set db := degWord 7 bw ai
        set need6 := if 6 > db then 6 - db else 0
        have hdeg := (hM.degR (vertex (17 + ai)) (by rw [val_vertex _ (by omega)]; omega)).2.2.2
        have huniv : G.degree (vertex (17 + ai)) = (L.filter (G.Adj (vertex (17 + ai)))).card + (R.filter (G.Adj (vertex (17 + ai)))).card := by
          rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hLR_disj), ← Finset.filter_union, ← hLR_univ]
        have hBcard := degWord_eq_card 7 17 bw G (by omega) hM.pinB hai
        have hRpart : (R.filter (G.Adj (vertex (17 + ai)))).card =
            (A_set.filter (G.Adj (vertex (17 + ai)))).card + (B_set.filter (G.Adj (vertex (17 + ai)))).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj), ← Finset.filter_union, ← hR_AB]
        have hneedA : need6 ≤ (A_set.filter (G.Adj (vertex (17 + ai)))).card := by
          change degWord 7 bw ai = (B_set.filter (G.Adj (vertex (17 + ai)))).card at hBcard
          dsimp only [db, need6] at hpos hle7 ⊢; split_ifs at hpos hle7 ⊢ <;> omega
        have hneedA_pos : 0 < need6 := by dsimp only [db, need6] at hpos ⊢; omega
        have h1 := exists_true_of_ge (mask := mask) (Q := G.Adj (vertex (17 + ai)))
          (vertex_range_inj 10 7 (by omega))
          (fun k hk => Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
          hneedA (by rw [hAcard]; omega)
        rcases h1 with ⟨k, hk, hm, hadj⟩
        have hf : isFreePair (17 + ai) (10 + k) = true := by unfold isFreePair; simp [min_eq_right (by omega : 10 + k ≤ 17 + ai), max_eq_left (by omega : 10 + k ≤ 17 + ai)]; omega
        have hae := ev_free_val (17 + ai) (10 + k) (by omega) (by omega) hf
        refine validCl_pos ⟨ev (17 + ai) (10 + k), ?_, ?_⟩
        · rw [Nat.testBit_or, Bool.or_eq_true, orMask_testBit]; exact Or.inr ⟨k, hk, hm, by simp only [testBit_one_shiftLeft, decide_true]⟩
        · simp [hae, hadj]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨hai, hnb⟩, hpc⟩
      unfold nonemptyB at hnb
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hnb
      rcases hnb with ⟨i, hi, j, hj, ⟨hij, heb_ij⟩, k, hk, ⟨hjk, heb_ik⟩, heb_jk⟩
      have hadj : ∃ m < 7, mask.testBit m = true ∧ G.Adj (vertex (2 + ai)) (vertex (17 + m)) := by
        by_contra hno; push_neg at hno
        have hfull : ∀ m < 7, mask.testBit m = true := by
          have : ((Finset.range 7).filter (fun m => mask.testBit m)).card = 7 := by
            rw [← popCount_eq_card]; exact hpc
          have hsub_r : (Finset.range 7).filter (fun m => mask.testBit m) = Finset.range 7 :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [this, Finset.card_range 7])
          intro m hm
          have : m ∈ (Finset.range 7).filter (fun m => mask.testBit m) := by
            rw [hsub_r]; exact Finset.mem_range.mpr hm
          exact (Finset.mem_filter.mp this).2
        have hni := hno i hi (hfull i hi)
        have hnj := hno j hj (hfull j hj)
        have hnk := hno k hk (hfull k hk)
        have h0M : ¬ G.Adj (vertex 0) (vertex (2 + ai)) := by
          simpa [vertex, Nat.mod_eq_of_lt (by omega : 2 + ai < 24)] using hM.not0M ⟨2 + ai, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have h0i : ¬ G.Adj (vertex 0) (vertex (17 + i)) := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + i < 24)] using hM.not0B ⟨i, hi⟩
        have h0j : ¬ G.Adj (vertex 0) (vertex (17 + j)) := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + j < 24)] using hM.not0B ⟨j, hj⟩
        have h0k : ¬ G.Adj (vertex 0) (vertex (17 + k)) := by simpa [vertex, Nat.mod_eq_of_lt (by omega : 17 + k < 24)] using hM.not0B ⟨k, hk⟩
        have hij' : ¬ G.Adj (vertex (17 + i)) (vertex (17 + j)) := fun h => by
          have := (edgeBit_adj_iff 7 17 bw (by omega) hM.pinB hi hj).mpr h; simp [heb_ij] at this
        have hik' : ¬ G.Adj (vertex (17 + i)) (vertex (17 + k)) := fun h => by
          have := (edgeBit_adj_iff 7 17 bw (by omega) hM.pinB hi hk).mpr h; simp [heb_ik] at this
        have hjk' : ¬ G.Adj (vertex (17 + j)) (vertex (17 + k)) := fun h => by
          have := (edgeBit_adj_iff 7 17 bw (by omega) hM.pinB hj hk).mpr h; simp [heb_jk] at this
        let S : Finset (Fin 24) := {vertex 0, vertex (2 + ai), vertex (17 + i), vertex (17 + j), vertex (17 + k)}
        have hn0 : vertex 0 ∉ ({vertex (2 + ai), vertex (17 + i), vertex (17 + j), vertex (17 + k)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 0 < 2 + ai),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 0 < 17 + i),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 0 < 17 + j),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 0 < 17 + k)]
        have hn1 : vertex (2 + ai) ∉ ({vertex (17 + i), vertex (17 + j), vertex (17 + k)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 17 + i),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 17 + j),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 17 + k)]
        have hn2 : vertex (17 + i) ∉ ({vertex (17 + j), vertex (17 + k)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 17 + i < 17 + j),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 17 + i < 17 + k)]
        have hn3 : vertex (17 + j) ∉ ({vertex (17 + k)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 17 + j < 17 + k)]
        have hcard : S.card = 5 := by
          simp only [S, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
            Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn3, Finset.card_singleton]
        have hpw : (S : Set (Fin 24)).Pairwise Gᶜ.Adj := by
          intro x hx y hy hxy
          refine ⟨hxy, ?_⟩
          simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact h0M
          · exact h0i
          · exact h0j
          · exact h0k
          · exact fun h => h0M ((G.adj_comm _ _).mp h)
          · exact absurd rfl hxy
          · exact hni
          · exact hnj
          · exact hnk
          · exact fun h => h0i ((G.adj_comm _ _).mp h)
          · exact fun h => hni ((G.adj_comm _ _).mp h)
          · exact absurd rfl hxy
          · exact hij'
          · exact hik'
          · exact fun h => h0j ((G.adj_comm _ _).mp h)
          · exact fun h => hnj ((G.adj_comm _ _).mp h)
          · exact fun h => hij' ((G.adj_comm _ _).mp h)
          · exact absurd rfl hxy
          · exact hjk'
          · exact fun h => h0k ((G.adj_comm _ _).mp h)
          · exact fun h => hnk ((G.adj_comm _ _).mp h)
          · exact fun h => hik' ((G.adj_comm _ _).mp h)
          · exact fun h => hjk' ((G.adj_comm _ _).mp h)
          · exact absurd rfl hxy
        exact hM.noI5 S ⟨hpw, hcard⟩
      rcases hadj with ⟨m, hm, hmask, hGm⟩
      have hf : isFreePair (2 + ai) (17 + m) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 17 + m), max_eq_right (by omega : 2 + ai ≤ 17 + m)]; omega
      have hae := ev_free_val (2 + ai) (17 + m) (by omega) (by omega) hf
      refine validCl_pos ⟨ev (2 + ai) (17 + m), ?_, ?_⟩
      · rw [orMask_testBit]; exact ⟨m, hm, hmask, by simp only [testBit_one_shiftLeft, decide_true]⟩
      · simp [hae, hGm]
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hcommon : ∀ (base : Nat), 10 ≤ base → base + 7 ≤ 24 →
          ai < bi → bi < 8 → edgeBit m8Word ai bi = true → popCount 7 mask = 4 →
          validCl a (0, orMask 7 mask (fun k => (1 <<< ev (2 + ai) (base + k)) ||| (1 <<< ev (2 + bi) (base + k)))) := by
        intro base hb1 hb2 hab hb8 heb hpc
        have hadjM : G.Adj (vertex (2 + ai)) (vertex (2 + bi)) :=
          (edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (by omega) hb8).mp heb
        have hex : ∃ k < 7, mask.testBit k = true ∧ (¬ G.Adj (vertex (2 + ai)) (vertex (base + k)) ∨ ¬ G.Adj (vertex (2 + bi)) (vertex (base + k))) := by
          by_contra hno; push_neg at hno
          let S : Finset (Fin 24) := ((Finset.range 7).filter (fun k => mask.testBit k)).image (fun k => vertex (base + k))
          have hScard : S.card = 4 := by
            rw [Finset.card_image_of_injOn (fun i hi j hj h =>
              vertex_range_inj base 7 hb2 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h)]
            rw [← popCount_eq_card]; exact hpc
          have hSsub : S ⊆ R := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
            have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            simp only [R, mem_filter, mem_univ, true_and, vertex, Nat.mod_eq_of_lt (by omega : base + k < 24)]
            omega
          have hnoI4 : ¬ Gᶜ.IsNClique 4 S := hM.outR S hSsub
          have : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
            by_contra hni; push_neg at hni
            exact hnoI4 ⟨fun x hx y hy hxy => ⟨hxy, hni x hx y hy hxy⟩, hScard⟩
          rcases this with ⟨x, hx, y, hy, hxy, hadjxy⟩
          rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
          have hkx' := Finset.mem_filter.mp hkx
          have hky' := Finset.mem_filter.mp hky
          have hkx7 : kx < 7 := Finset.mem_range.mp hkx'.1
          have hky7 : ky < 7 := Finset.mem_range.mp hky'.1
          have hax := (hno kx hkx7 hkx'.2).1
          have hbx := (hno kx hkx7 hkx'.2).2
          have hay := (hno ky hky7 hky'.2).1
          have hby := (hno ky hky7 hky'.2).2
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
            · exact absurd rfl hpq
            · exact hadjM
            · exact hax
            · exact hay
            · exact (G.adj_comm _ _).mp hadjM
            · exact absurd rfl hpq
            · exact hbx
            · exact hby
            · exact (G.adj_comm _ _).mp hax
            · exact (G.adj_comm _ _).mp hbx
            · exact absurd rfl hpq
            · exact hadjxy
            · exact (G.adj_comm _ _).mp hay
            · exact (G.adj_comm _ _).mp hby
            · exact (G.adj_comm _ _).mp hadjxy
            · exact absurd rfl hpq
          exact hM.noK4 K ⟨hKpw, hKcard⟩
        rcases hex with ⟨k, hk, hmask, hna | hnb⟩
        · have hf : isFreePair (2 + ai) (base + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ base + k), max_eq_right (by omega : 2 + ai ≤ base + k)]; omega
          have hae := ev_free_val (2 + ai) (base + k) (by omega) (by omega) hf
          refine validCl_neg ⟨ev (2 + ai) (base + k), ?_, by simp [hae, hna]⟩
          rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or]⟩
        · have hf : isFreePair (2 + bi) (base + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + bi ≤ base + k), max_eq_right (by omega : 2 + bi ≤ base + k)]; omega
          have hae := ev_free_val (2 + bi) (base + k) (by omega) (by omega) hf
          refine validCl_neg ⟨ev (2 + bi) (base + k), ?_, by simp [hae, hnb]⟩
          rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or]⟩
      exact hcommon 10 (by omega) (by omega) hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
  ·
    · obtain ⟨hc, heq⟩ := if_some_eq_some hd; subst heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hadjM : G.Adj (vertex (2 + ai)) (vertex (2 + bi)) :=
        (edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (by omega) hc.1.1.2).mp hc.1.2
      have hex : ∃ k < 7, mask.testBit k = true ∧ (¬ G.Adj (vertex (2 + ai)) (vertex (17 + k)) ∨ ¬ G.Adj (vertex (2 + bi)) (vertex (17 + k))) := by
        by_contra hno; push_neg at hno
        let S : Finset (Fin 24) := ((Finset.range 7).filter (fun k => mask.testBit k)).image (fun k => vertex (17 + k))
        have hScard : S.card = 4 := by
          rw [Finset.card_image_of_injOn (fun i hi j hj h =>
            vertex_range_inj 17 7 (by omega) i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h)]
          rw [← popCount_eq_card]; exact hc.2
        have hSsub : S ⊆ R := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          simp only [R, mem_filter, mem_univ, true_and, vertex, Nat.mod_eq_of_lt (by omega : 17 + k < 24)]
          omega
        have hnoI4 : ¬ Gᶜ.IsNClique 4 S := hM.outR S hSsub
        have : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y := by
          by_contra hni; push_neg at hni
          exact hnoI4 ⟨fun x hx y hy hxy => ⟨hxy, hni x hx y hy hxy⟩, hScard⟩
        rcases this with ⟨x, hx, y, hy, hxy, hadjxy⟩
        rcases Finset.mem_image.mp hx with ⟨kx, hkx, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨ky, hky, rfl⟩
        have hkx' := Finset.mem_filter.mp hkx
        have hky' := Finset.mem_filter.mp hky
        have hkx7 : kx < 7 := Finset.mem_range.mp hkx'.1
        have hky7 : ky < 7 := Finset.mem_range.mp hky'.1
        have hax := (hno kx hkx7 hkx'.2).1
        have hbx := (hno kx hkx7 hkx'.2).2
        have hay := (hno ky hky7 hky'.2).1
        have hby := (hno ky hky7 hky'.2).2
        let K : Finset (Fin 24) := {vertex (2 + ai), vertex (2 + bi), vertex (17 + kx), vertex (17 + ky)}
        have hn0 : vertex (2 + ai) ∉ ({vertex (2 + bi), vertex (17 + kx), vertex (17 + ky)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 2 + bi),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 17 + kx),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + ai < 17 + ky)]
        have hn1 : vertex (2 + bi) ∉ ({vertex (17 + kx), vertex (17 + ky)} : Finset (Fin 24)) := by
          simp [vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + bi < 17 + kx),
                vertex_ne_of_lt (by omega) (by omega) (by omega : 2 + bi < 17 + ky)]
        have hn2 : vertex (17 + kx) ∉ ({vertex (17 + ky)} : Finset (Fin 24)) := by simp [hxy]
        have hKcard : K.card = 4 := by
          simp only [K, Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
            Finset.card_insert_of_notMem hn2, Finset.card_singleton]
        have hKpw : (K : Set (Fin 24)).Pairwise G.Adj := by
          intro p hp q hq hpq
          simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
          · exact absurd rfl hpq
          · exact hadjM
          · exact hax
          · exact hay
          · exact (G.adj_comm _ _).mp hadjM
          · exact absurd rfl hpq
          · exact hbx
          · exact hby
          · exact (G.adj_comm _ _).mp hax
          · exact (G.adj_comm _ _).mp hbx
          · exact absurd rfl hpq
          · exact hadjxy
          · exact (G.adj_comm _ _).mp hay
          · exact (G.adj_comm _ _).mp hby
          · exact (G.adj_comm _ _).mp hadjxy
          · exact absurd rfl hpq
        exact hM.noK4 K ⟨hKpw, hKcard⟩
      rcases hex with ⟨k, hk, hmask, hna | hnb⟩
      · have hf : isFreePair (2 + ai) (17 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + ai ≤ 17 + k), max_eq_right (by omega : 2 + ai ≤ 17 + k)]; omega
        have hae := ev_free_val (2 + ai) (17 + k) (by omega) (by omega) hf
        refine validCl_neg ⟨ev (2 + ai) (17 + k), ?_, by simp [hae, hna]⟩
        rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or]⟩
      · have hf : isFreePair (2 + bi) (17 + k) = true := by unfold isFreePair; simp [min_eq_left (by omega : 2 + bi ≤ 17 + k), max_eq_right (by omega : 2 + bi ≤ 17 + k)]; omega
        have hae := ev_free_val (2 + bi) (17 + k) (by omega) (by omega) hf
        refine validCl_neg ⟨ev (2 + bi) (17 + k), ?_, by simp [hae, hnb]⟩
        rw [orMask_testBit]; exact ⟨k, hk, hmask, by simp only [Nat.testBit_or, testBit_one_shiftLeft, decide_true, Bool.or_true, Bool.true_or]⟩
  · cases hd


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
    have hi := htM (vertex (2 + i.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
    have hj := htM (vertex (2 + j.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
    have ei : vertex (2 + ((τ (vertex (2 + i.val))).val - 2)) = τ (vertex (2 + i.val)) := by ext; rw [val_vertex _ (by omega)]; omega
    have ej : vertex (2 + ((τ (vertex (2 + j.val))).val - 2)) = τ (vertex (2 + j.val)) := by ext; rw [val_vertex _ (by omega)]; omega
    change edgeBit m8Word i.val j.val = edgeBit m8Word ((σ (τ (vertex (2 + i.val)))).val - 2) ((σ (τ (vertex (2 + j.val)))).val - 2)
    rw [hteM i j, hseM ⟨(τ (vertex (2 + i.val))).val - 2, by omega⟩ ⟨(τ (vertex (2 + j.val))).val - 2, by omega⟩, ei, ej]
  · intro i j
    have hi := htA (vertex (10 + i.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
    have hj := htA (vertex (10 + j.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
    have ei : vertex (10 + ((τ (vertex (10 + i.val))).val - 10)) = τ (vertex (10 + i.val)) := by ext; rw [val_vertex _ (by omega)]; omega
    have ej : vertex (10 + ((τ (vertex (10 + j.val))).val - 10)) = τ (vertex (10 + j.val)) := by ext; rw [val_vertex _ (by omega)]; omega
    change edgeBit aw i.val j.val = edgeBit aw ((σ (τ (vertex (10 + i.val)))).val - 10) ((σ (τ (vertex (10 + j.val)))).val - 10)
    rw [hteA i j, hseA ⟨(τ (vertex (10 + i.val))).val - 10, by omega⟩ ⟨(τ (vertex (10 + j.val))).val - 10, by omega⟩, ei, ej]
  · intro i j
    have hi := htB (vertex (17 + i.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
    have hj := htB (vertex (17 + j.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
    have ei : vertex (17 + ((τ (vertex (17 + i.val))).val - 17)) = τ (vertex (17 + i.val)) := by ext; rw [val_vertex _ (by omega)]; omega
    have ej : vertex (17 + ((τ (vertex (17 + j.val))).val - 17)) = τ (vertex (17 + j.val)) := by ext; rw [val_vertex _ (by omega)]; omega
    change edgeBit bw i.val j.val = edgeBit bw ((σ (τ (vertex (17 + i.val)))).val - 17) ((σ (τ (vertex (17 + j.val)))).val - 17)
    rw [hteB i j, hseB ⟨(τ (vertex (17 + i.val))).val - 17, by omega⟩ ⟨(τ (vertex (17 + j.val))).val - 17, by omega⟩, ei, ej]

private lemma PermOK_mem_L {aw bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) (x : Fin 24) :
    (σ x).val < 10 ↔ x.val < 10 := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin 24)) (hτ0 : τ 0 = 0) (hτ1 : τ 1 = 1)
      (hM : ∀ y : Fin 24, 2 ≤ y.val ∧ y.val < 10 → 2 ≤ (τ y).val ∧ (τ y).val < 10)
      (hA : ∀ y : Fin 24, 10 ≤ y.val ∧ y.val < 17 → 10 ≤ (τ y).val ∧ (τ y).val < 17)
      (hB : ∀ y : Fin 24, 17 ≤ y.val ∧ y.val < 24 → 17 ≤ (τ y).val ∧ (τ y).val < 24)
      (y : Fin 24), y.val < 10 → (τ y).val < 10 := by
    intro τ h0 h1 hM hA hB y hy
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
  · exact hfwd σ h0 h1 hM hA hB x

private lemma PermOK_mem_M {aw bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) (x : Fin 24) :
    (2 ≤ (σ x).val ∧ (σ x).val < 10) ↔ (2 ≤ x.val ∧ x.val < 10) := by
  rcases hσ with ⟨h0, h1, hM, hA, hB, _⟩
  constructor
  · intro ⟨h2, h10⟩
    by_contra hnx
    by_cases hx0 : x = 0; · subst hx0; rw [h0] at h2; simp at h2
    by_cases hx1 : x = 1; · subst hx1; rw [h1] at h2; simp at h2
    by_cases hx17 : x.val < 17
    · have := (hA x ⟨by omega, hx17⟩).1; omega
    · have := (hB x ⟨by omega, x.isLt⟩).1; omega
  · exact hM x

private lemma PermOK_mem_A {aw bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) (x : Fin 24) :
    (10 ≤ (σ x).val ∧ (σ x).val < 17) ↔ (10 ≤ x.val ∧ x.val < 17) := by
  rcases hσ with ⟨h0, h1, hM, hA, hB, _⟩
  constructor
  · intro ⟨h10, h17⟩
    by_contra hnx
    by_cases hx0 : x = 0; · subst hx0; rw [h0] at h10; simp at h10
    by_cases hx1 : x = 1; · subst hx1; rw [h1] at h10; simp at h10
    by_cases hx10 : x.val < 10
    · have := (hM x ⟨by omega, hx10⟩).2; omega
    · have := (hB x ⟨by omega, x.isLt⟩).1; omega
  · exact hA x

private lemma PermOK_mem_B {aw bw : Nat} {σ : Equiv.Perm (Fin 24)} (hσ : PermOK aw bw σ) (x : Fin 24) :
    (17 ≤ (σ x).val ∧ (σ x).val < 24) ↔ (17 ≤ x.val ∧ x.val < 24) := by
  rcases hσ with ⟨h0, h1, hM, hA, hB, _⟩
  constructor
  · intro ⟨h17, h24⟩
    by_contra hnx
    by_cases hx0 : x = 0; · subst hx0; rw [h0] at h17; simp at h17
    by_cases hx1 : x = 1; · subst hx1; rw [h1] at h17; simp at h17
    by_cases hx10 : x.val < 10
    · have := (hM x ⟨by omega, hx10⟩).2; omega
    · have := (hA x ⟨by omega, by omega⟩).2; omega
  · exact hB x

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
      yes0A := fun i => by
        change G.Adj (σ 0) (σ ⟨10 + i.val, by omega⟩); rw [h0]
        have hi := hAblk ⟨10 + i.val, by omega⟩ ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
        have heq : σ ⟨10 + i.val, by omega⟩ = ⟨10 + ((σ ⟨10 + i.val, by omega⟩).val - 10), by omega⟩ := by
          ext; simp only [Fin.val_mk]; omega
        rw [heq]; exact hM.yes0A ⟨(σ ⟨10 + i.val, by omega⟩).val - 10, by omega⟩
      not0B := fun j => by
        change ¬ G.Adj (σ 0) (σ ⟨17 + j.val, by omega⟩); rw [h0]
        have hj := hBblk ⟨17 + j.val, by omega⟩ ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
        have heq : σ ⟨17 + j.val, by omega⟩ = ⟨17 + ((σ ⟨17 + j.val, by omega⟩).val - 17), by omega⟩ := by
          ext; simp only [Fin.val_mk]; omega
        rw [heq]; exact hM.not0B ⟨(σ ⟨17 + j.val, by omega⟩).val - 17, by omega⟩
      pinM := fun i j hij => by
        have vi : (⟨2 + i.val, by omega⟩ : Fin 24) = vertex (2 + i.val) := by ext; exact (val_vertex _ (by omega)).symm
        have vj : (⟨2 + j.val, by omega⟩ : Fin 24) = vertex (2 + j.val) := by ext; exact (val_vertex _ (by omega)).symm
        change G.Adj (σ ⟨2 + i.val, by omega⟩) (σ ⟨2 + j.val, by omega⟩) ↔ _
        rw [vi, vj]
        have hi := hMblk (vertex (2 + i.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
        have hj := hMblk (vertex (2 + j.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
        have := heM i j
        have hijv : i.val ≤ j.val := hij.le
        have eb : edgeBit m8Word i.val j.val = m8Word.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          unfold edgeBit; rw [bne_iff_ne.mpr (by omega : i.val ≠ j.val), Bool.true_and, max_eq_right hijv, min_eq_left hijv]
        have eb' := edgeBit_adj_iff 8 2 m8Word (by omega) hM.pinM (x := (σ (vertex (2 + i.val))).val - 2) (y := (σ (vertex (2 + j.val))).val - 2) (by omega) (by omega)
        have ei : vertex (2 + ((σ (vertex (2 + i.val))).val - 2)) = σ (vertex (2 + i.val)) := by ext; rw [val_vertex _ (by omega)]; omega
        have ej : vertex (2 + ((σ (vertex (2 + j.val))).val - 2)) = σ (vertex (2 + j.val)) := by ext; rw [val_vertex _ (by omega)]; omega
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm
      pinA := fun i j hij => by
        have vi : (⟨10 + i.val, by omega⟩ : Fin 24) = vertex (10 + i.val) := by ext; exact (val_vertex _ (by omega)).symm
        have vj : (⟨10 + j.val, by omega⟩ : Fin 24) = vertex (10 + j.val) := by ext; exact (val_vertex _ (by omega)).symm
        change G.Adj (σ ⟨10 + i.val, by omega⟩) (σ ⟨10 + j.val, by omega⟩) ↔ _
        rw [vi, vj]
        have hi := hAblk (vertex (10 + i.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
        have hj := hAblk (vertex (10 + j.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
        have := heA i j
        have hijv : i.val ≤ j.val := hij.le
        have eb : edgeBit aw i.val j.val = aw.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          unfold edgeBit; rw [bne_iff_ne.mpr (by omega : i.val ≠ j.val), Bool.true_and, max_eq_right hijv, min_eq_left hijv]
        have eb' := edgeBit_adj_iff 7 10 aw (by omega) hM.pinA (x := (σ (vertex (10 + i.val))).val - 10) (y := (σ (vertex (10 + j.val))).val - 10) (by omega) (by omega)
        have ei : vertex (10 + ((σ (vertex (10 + i.val))).val - 10)) = σ (vertex (10 + i.val)) := by ext; rw [val_vertex _ (by omega)]; omega
        have ej : vertex (10 + ((σ (vertex (10 + j.val))).val - 10)) = σ (vertex (10 + j.val)) := by ext; rw [val_vertex _ (by omega)]; omega
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm
      pinB := fun i j hij => by
        have vi : (⟨17 + i.val, by omega⟩ : Fin 24) = vertex (17 + i.val) := by ext; exact (val_vertex _ (by omega)).symm
        have vj : (⟨17 + j.val, by omega⟩ : Fin 24) = vertex (17 + j.val) := by ext; exact (val_vertex _ (by omega)).symm
        change G.Adj (σ ⟨17 + i.val, by omega⟩) (σ ⟨17 + j.val, by omega⟩) ↔ _
        rw [vi, vj]
        have hi := hBblk (vertex (17 + i.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
        have hj := hBblk (vertex (17 + j.val)) (by rw [val_vertex _ (by omega)]; exact ⟨by omega, by omega⟩)
        have := heB i j
        have hijv : i.val ≤ j.val := hij.le
        have eb : edgeBit bw i.val j.val = bw.testBit (j.val * (j.val - 1) / 2 + i.val) := by
          unfold edgeBit; rw [bne_iff_ne.mpr (by omega : i.val ≠ j.val), Bool.true_and, max_eq_right hijv, min_eq_left hijv]
        have eb' := edgeBit_adj_iff 7 17 bw (by omega) hM.pinB (x := (σ (vertex (17 + i.val))).val - 17) (y := (σ (vertex (17 + j.val))).val - 17) (by omega) (by omega)
        have ei : vertex (17 + ((σ (vertex (17 + i.val))).val - 17)) = σ (vertex (17 + i.val)) := by ext; rw [val_vertex _ (by omega)]; omega
        have ej : vertex (17 + ((σ (vertex (17 + j.val))).val - 17)) = σ (vertex (17 + j.val)) := by ext; rw [val_vertex _ (by omega)]; omega
        rw [ei, ej] at eb'
        rw [← eb, this]
        exact eb'.symm }

private def wordForKind (aw bw kind : Nat) : Nat :=
  if kind == 0 then m8Word else if kind == 1 then aw else bw

private def sizeForKind (kind : Nat) : Nat :=
  if kind == 0 then 8 else 7

private lemma getD_lt_of_bound {p : List Nat} {n i : Nat} (hb : ∀ k < n, p.getD k n < n) (hi : i < n) (d : Nat) :
    p.getD i d < n := by
  have hlen : i < p.length := by
    by_contra hnl
    have hd : p.getD i n = n := List.getD_eq_default p n (Nat.le_of_not_lt hnl)
    have hlt := hb i hi
    omega
  rw [getD_lt_eq p i hlen d n]
  exact hb i hi

private lemma applyPermV_lt24 {kind : Nat} {p : List Nat} {n : Nat}
    (hn : n = sizeForKind kind) (hb : ∀ i < n, p.getD i n < n) {x : Nat} (hx : x < 24) :
    applyPermV kind p x < 24 := by
  unfold applyPermV
  split_ifs with h0 h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0
    have hn8 : n = 8 := by subst hn; simp [sizeForKind, h0.1.1]
    rw [hn8] at hb
    have := getD_lt_of_bound hb (by omega : x - 2 < 8) (x - 2); omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    have hn7 : n = 7 := by subst hn; simp [sizeForKind, h1.1.1]
    rw [hn7] at hb
    have := getD_lt_of_bound hb (by omega : x - 10 < 7) (x - 10); omega
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    have hn7 : n = 7 := by subst hn; simp [sizeForKind, h2.1.1]
    rw [hn7] at hb
    have := getD_lt_of_bound hb (by omega : x - 17 < 7) (x - 17); omega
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

private lemma applyPermV_0 (p : List Nat) (x : Nat) :
    applyPermV 0 p x = if 2 ≤ x ∧ x < 10 then 2 + p.getD (x - 2) (x - 2) else x := by
  unfold applyPermV
  simp [show (0 == 1) = false from rfl, show (0 == 2) = false from rfl]

private lemma applyPermV_1 (p : List Nat) (x : Nat) :
    applyPermV 1 p x = if 10 ≤ x ∧ x < 17 then 10 + p.getD (x - 10) (x - 10) else x := by
  unfold applyPermV
  simp [show (1 == 0) = false from rfl, show (1 == 2) = false from rfl]

private lemma applyPermV_2 (p : List Nat) (x : Nat) :
    applyPermV 2 p x = if 17 ≤ x ∧ x < 24 then 17 + p.getD (x - 17) (x - 17) else x := by
  unfold applyPermV
  simp [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl]

private lemma sizeForKind_0 : sizeForKind 0 = 8 := rfl
private lemma sizeForKind_1 : sizeForKind 1 = 7 := rfl
private lemma sizeForKind_2 : sizeForKind 2 = 7 := rfl
private lemma wordForKind_0 (aw bw : Nat) : wordForKind aw bw 0 = m8Word := rfl
private lemma wordForKind_1 (aw bw : Nat) : wordForKind aw bw 1 = aw := rfl
private lemma wordForKind_2 (aw bw : Nat) : wordForKind aw bw 2 = bw := rfl

private lemma applyPermV_inj {kind n w : Nat} {p : List Nat}
    (hp : isAutWord n w p = true) (hn : n = sizeForKind kind)
    (hk : kind = 0 ∨ kind = 1 ∨ kind = 2) :
    ∀ x y : Nat, x < 24 → y < 24 → applyPermV kind p x = applyPermV kind p y → x = y := by
  subst hn
  rcases isAutWord_props hp with ⟨hlen, hlt, hinj, _⟩
  intro x y hx hy hxy
  rcases hk with rfl | rfl | rfl
  · rw [sizeForKind_0] at hlen hlt hinj
    simp only [applyPermV_0] at hxy
    split_ifs at hxy with hxM hyM hyM'
    · rw [getD_lt_eq p (x - 2) (by omega) (x - 2) 8, getD_lt_eq p (y - 2) (by omega) (y - 2) 8] at hxy
      have := hinj (x - 2) (by omega) (y - 2) (by omega)
      by_cases he : x - 2 = y - 2; · omega
      · exact absurd (by omega) (this he)
    · rw [getD_lt_eq p (x - 2) (by omega) (x - 2) 8] at hxy
      have := hlt (x - 2) (by omega); omega
    · rw [getD_lt_eq p (y - 2) (by omega) (y - 2) 8] at hxy
      have := hlt (y - 2) (by omega); omega
    · exact hxy
  · rw [sizeForKind_1] at hlen hlt hinj
    simp only [applyPermV_1] at hxy
    split_ifs at hxy with hxA hyA hyA'
    · rw [getD_lt_eq p (x - 10) (by omega) (x - 10) 7, getD_lt_eq p (y - 10) (by omega) (y - 10) 7] at hxy
      have := hinj (x - 10) (by omega) (y - 10) (by omega)
      by_cases he : x - 10 = y - 10; · omega
      · exact absurd (by omega) (this he)
    · rw [getD_lt_eq p (x - 10) (by omega) (x - 10) 7] at hxy
      have := hlt (x - 10) (by omega); omega
    · rw [getD_lt_eq p (y - 10) (by omega) (y - 10) 7] at hxy
      have := hlt (y - 10) (by omega); omega
    · exact hxy
  · rw [sizeForKind_2] at hlen hlt hinj
    simp only [applyPermV_2] at hxy
    split_ifs at hxy with hxB hyB hyB'
    · rw [getD_lt_eq p (x - 17) (by omega) (x - 17) 7, getD_lt_eq p (y - 17) (by omega) (y - 17) 7] at hxy
      have := hinj (x - 17) (by omega) (y - 17) (by omega)
      by_cases he : x - 17 = y - 17; · omega
      · exact absurd (by omega) (this he)
    · rw [getD_lt_eq p (x - 17) (by omega) (x - 17) 7] at hxy
      have := hlt (x - 17) (by omega); omega
    · rw [getD_lt_eq p (y - 17) (by omega) (y - 17) 7] at hxy
      have := hlt (y - 17) (by omega); omega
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
  · rw [sizeForKind_0] at hlen hlt hedge
    rw [wordForKind_0] at hedge
    refine ⟨Fin.ext (by rw [hval, applyPermV_0]; simp), Fin.ext (by rw [hval, applyPermV_0]; simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval, applyPermV_0, if_pos (by omega)]
      have := getD_lt_eq p (x.val - 2) (by omega) (x.val - 2) 8
      have := hlt (x.val - 2) (by omega); omega
    · intro x hx; rw [hval, applyPermV_0, if_neg (by omega)]; exact hx
    · intro x hx; rw [hval, applyPermV_0, if_neg (by omega)]; exact hx
    · intro i j
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_0, applyPermV_0, if_pos (by omega), if_pos (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [getD_lt_eq p i.val (by omega) i.val 8, getD_lt_eq p j.val (by omega) j.val 8]
      exact hedge i.val i.isLt j.val j.isLt
    · intro i j
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_0, applyPermV_0, if_neg (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_0, applyPermV_0, if_neg (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
  · rw [sizeForKind_1] at hlen hlt hedge
    rw [wordForKind_1] at hedge
    refine ⟨Fin.ext (by rw [hval, applyPermV_1]; simp), Fin.ext (by rw [hval, applyPermV_1]; simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval, applyPermV_1, if_neg (by omega)]; exact hx
    · intro x hx; rw [hval, applyPermV_1, if_pos (by omega)]
      have := getD_lt_eq p (x.val - 10) (by omega) (x.val - 10) 7
      have := hlt (x.val - 10) (by omega); omega
    · intro x hx; rw [hval, applyPermV_1, if_neg (by omega)]; exact hx
    · intro i j
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_1, applyPermV_1, if_neg (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_1, applyPermV_1, if_pos (by omega), if_pos (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [getD_lt_eq p i.val (by omega) i.val 7, getD_lt_eq p j.val (by omega) j.val 7]
      exact hedge i.val i.isLt j.val j.isLt
    · intro i j
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_1, applyPermV_1, if_neg (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
  · rw [sizeForKind_2] at hlen hlt hedge
    rw [wordForKind_2] at hedge
    refine ⟨Fin.ext (by rw [hval, applyPermV_2]; simp), Fin.ext (by rw [hval, applyPermV_2]; simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hval, applyPermV_2, if_neg (by omega)]; exact hx
    · intro x hx; rw [hval, applyPermV_2, if_neg (by omega)]; exact hx
    · intro x hx; rw [hval, applyPermV_2, if_pos (by omega)]
      have := getD_lt_eq p (x.val - 17) (by omega) (x.val - 17) 7
      have := hlt (x.val - 17) (by omega); omega
    · intro i j
      have hv1 : (vertex (2 + i.val)).val = 2 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (2 + j.val)).val = 2 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_2, applyPermV_2, if_neg (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hv1 : (vertex (10 + i.val)).val = 10 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (10 + j.val)).val = 10 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_2, applyPermV_2, if_neg (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · intro i j
      have hv1 : (vertex (17 + i.val)).val = 17 + i.val := val_vertex _ (by omega)
      have hv2 : (vertex (17 + j.val)).val = 17 + j.val := val_vertex _ (by omega)
      rw [hval, hval, hv1, hv2, applyPermV_2, applyPermV_2, if_pos (by omega), if_pos (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [getD_lt_eq p i.val (by omega) i.val 7, getD_lt_eq p j.val (by omega) j.val 7]
      exact hedge i.val i.isLt j.val j.isLt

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
  rcases isAutWord_props hp with ⟨_, hlt, _, _⟩
  refine ⟨applyPermV_lt24 hn hlt hx, applyPermV_lt24 hn hlt hy, ?_⟩
  have hblk : ∀ z < 24,
      (z = 0 → applyPermV kind p z = 0) ∧
      (z = 1 → applyPermV kind p z = 1) ∧
      ((2 ≤ z ∧ z < 10) → 2 ≤ applyPermV kind p z ∧ applyPermV kind p z < 10) ∧
      ((10 ≤ z ∧ z < 17) → 10 ≤ applyPermV kind p z ∧ applyPermV kind p z < 17) ∧
      ((17 ≤ z ∧ z < 24) → 17 ≤ applyPermV kind p z ∧ applyPermV kind p z < 24) := by
    intro z hz
    rcases hk with rfl | rfl | rfl
    · rw [sizeForKind_0] at hn; subst hn
      refine ⟨fun h => by subst h; rw [applyPermV_0, if_neg (by omega)], fun h => by subst h; rw [applyPermV_0, if_neg (by omega)], ?_, ?_, ?_⟩
      · intro h; rw [applyPermV_0, if_pos h]; have := getD_lt_of_bound hlt (by omega : z - 2 < 8) (z - 2); omega
      · intro h; rw [applyPermV_0, if_neg (by omega)]; exact h
      · intro h; rw [applyPermV_0, if_neg (by omega)]; exact h
    · rw [sizeForKind_1] at hn; subst hn
      refine ⟨fun h => by subst h; rw [applyPermV_1, if_neg (by omega)], fun h => by subst h; rw [applyPermV_1, if_neg (by omega)], ?_, ?_, ?_⟩
      · intro h; rw [applyPermV_1, if_neg (by omega)]; exact h
      · intro h; rw [applyPermV_1, if_pos h]; have := getD_lt_of_bound hlt (by omega : z - 10 < 7) (z - 10); omega
      · intro h; rw [applyPermV_1, if_neg (by omega)]; exact h
    · rw [sizeForKind_2] at hn; subst hn
      refine ⟨fun h => by subst h; rw [applyPermV_2, if_neg (by omega)], fun h => by subst h; rw [applyPermV_2, if_neg (by omega)], ?_, ?_, ?_⟩
      · intro h; rw [applyPermV_2, if_neg (by omega)]; exact h
      · intro h; rw [applyPermV_2, if_neg (by omega)]; exact h
      · intro h; rw [applyPermV_2, if_pos h]; have := getD_lt_of_bound hlt (by omega : z - 17 < 7) (z - 17); omega
  unfold isFreePair at hf ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf ⊢
  have hx0 := hblk x hx; have hy0 := hblk y hy
  rcases hf with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · have hm : min x y = 1 ∧ max x y = max x y := ⟨h1, rfl⟩
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy] at h1; rw [max_eq_right hxy] at h2 h3
      have ax := hx0.2.1 h1; have ay := hy0.2.2.1 ⟨h2, h3⟩
      left; left; rw [min_eq_left (by omega), max_eq_right (by omega)]; omega
    · rw [min_eq_right (by omega)] at h1; rw [max_eq_left (by omega)] at h2 h3
      have ay := hy0.2.1 h1; have ax := hx0.2.2.1 ⟨h2, h3⟩
      left; left; rw [min_eq_right (by omega), max_eq_left (by omega)]; omega
  · by_cases hxy : x ≤ y
    · rw [min_eq_left hxy] at h1 h2; rw [max_eq_right hxy] at h3 h4
      have ax : 1 ≤ applyPermV kind p x ∧ applyPermV kind p x < 10 := by
        by_cases hx1 : x = 1; · rw [hx0.2.1 hx1]; omega
        · have := hx0.2.2.1 ⟨by omega, h2⟩; omega
      have ay : 10 ≤ applyPermV kind p y ∧ applyPermV kind p y < 24 := by
        by_cases hy17 : y < 17; · have := hy0.2.2.2.1 ⟨h3, hy17⟩; omega
        · have := hy0.2.2.2.2 ⟨by omega, h4⟩; omega
      left; right; rw [min_eq_left (by omega), max_eq_right (by omega)]; omega
    · rw [min_eq_right (by omega)] at h1 h2; rw [max_eq_left (by omega)] at h3 h4
      have ay : 1 ≤ applyPermV kind p y ∧ applyPermV kind p y < 10 := by
        by_cases hy1 : y = 1; · rw [hy0.2.1 hy1]; omega
        · have := hy0.2.2.1 ⟨by omega, h2⟩; omega
      have ax : 10 ≤ applyPermV kind p x ∧ applyPermV kind p x < 24 := by
        by_cases hx17 : x < 17; · have := hx0.2.2.2.1 ⟨h3, hx17⟩; omega
        · have := hx0.2.2.2.2 ⟨by omega, h4⟩; omega
      left; right; rw [min_eq_right (by omega), max_eq_left (by omega)]; omega
  · by_cases hxy : x ≤ y
    · rw [min_eq_left hxy] at h1 h2; rw [max_eq_right hxy] at h3 h4
      have ax := hx0.2.2.2.1 ⟨h1, h2⟩; have ay := hy0.2.2.2.2 ⟨h3, h4⟩
      right; rw [min_eq_left (by omega), max_eq_right (by omega)]; omega
    · rw [min_eq_right (by omega)] at h1 h2; rw [max_eq_left (by omega)] at h3 h4
      have ay := hy0.2.2.2.1 ⟨h1, h2⟩; have ax := hx0.2.2.2.2 ⟨h3, h4⟩
      right; rw [min_eq_right (by omega), max_eq_left (by omega)]; omega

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
  have hge : ∀ (xs acc : List (Nat × Nat)), acc.length ≥ dLim →
      xs.foldl (fun acc pr =>
        if acc.length ≥ dLim then acc
        else
          let u := ev pr.1 pr.2
          let v := ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2)
          if u != v then acc ++ [(u, v)] else acc) acc = acc := by
    intro xs; induction xs with
    | nil => intro acc _; rfl
    | cons _ rest ih => intro acc h; simp only [List.foldl_cons, if_pos h]; exact ih acc h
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
      intro acc; simp only [List.foldl_cons]; unfold takePairsAux; dsimp only
      split_ifs with hlen huv
      · exact hge rest acc hlen
      · exact ih _
      · exact ih _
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
    unfold takePairsAux at hq; dsimp only at hq
    split_ifs at hq with hlen huv
    · exact hacc q hq
    · have hpr := hxs pr List.mem_cons_self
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
    · exact takePairsAux_lt183 hp hn hk dLim rest acc (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hacc q hq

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
    unfold takePairsAux at ht hpj ⊢; dsimp only at ht hpj ⊢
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
    split_ifs at ht hpj ⊢ with hlen huv
    · exact hacc t ht hpj
    · let q := (ev pr.1 pr.2, ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2))
      have hacc_left : ∀ j < acc.length, (acc ++ [q])[j]! = acc[j]! := fun j hj => by
        rw [getElem!_pos (acc ++ [q]) j (by simp; omega), List.getElem_append_left hj, getElem!_pos acc j hj]
      have hacc' : ∀ t' < (acc ++ [q]).length,
          (∀ j < t', a (acc ++ [q])[j]!.1 = a (acc ++ [q])[j]!.2) →
          ¬ (a (acc ++ [q])[t']!.1 = true ∧ a (acc ++ [q])[t']!.2 = false) := by
        intro t' ht' hj' ⟨hpt1, hpt2⟩
        simp only [List.length_append, List.length_singleton] at ht'
        by_cases hlt : t' < acc.length
        · have hj'' : ∀ j < t', a acc[j]!.1 = a acc[j]!.2 := fun j hj => by
            have := hj' j hj; rwa [hacc_left j (by omega)] at this
          rw [hacc_left t' hlt] at hpt1 hpt2
          exact hacc t' hlt hj'' ⟨hpt1, hpt2⟩
        · have heqt : t' = acc.length := by omega
          subst heqt
          have hall : ∀ r ∈ acc, a r.1 = a r.2 := by
            intro r hr
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
            have := hj' j hj
            rw [getElem!_pos (acc ++ [q]) j (by simp; omega), List.getElem_append_left hj] at this
            exact this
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
      dsimp only [q] at hacc' ⊢
      refine takePairsAux_lex hp hn hk hσ ha dLim rest (acc ++ [q])
        (2 * accS + (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0))
        (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ hacc' t ht hpj
      intro hall'
      have hall : ∀ r ∈ acc, a r.1 = a r.2 := fun r hr => hall' r (List.mem_append_left _ hr)
      have hqeq : a q.1 = a q.2 := hall' q (List.mem_append_right _ List.mem_cons_self)
      have hsc0 := hsc hall
      unfold scoreFromPerm at hsc0
      have hiff : G.Adj (vertex pr.1) (vertex pr.2) ↔ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
        rw [← decide_eq_true_eq (p := G.Adj (vertex pr.1) (vertex pr.2)),
            ← decide_eq_true_eq (p := G.Adj (σ (vertex pr.1)) (σ (vertex pr.2))), ← hau, ← hav, hqeq]
      have hbit : (if G.Adj ((1 : Equiv.Perm (Fin 24)) (vertex pr.1)) ((1 : Equiv.Perm (Fin 24)) (vertex pr.2)) then 1 else 0) =
          (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) := by
        change (if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) = _
        by_cases hG : G.Adj (vertex pr.1) (vertex pr.2)
        · simp [hG, hiff.mp hG]
        · simp [hG, mt hiff.mpr hG]
      conv_lhs at hsc0 => rw [hbit]
      exact hsc0
    · refine takePairsAux_lex hp hn hk hσ ha dLim rest acc
        (2 * accS + (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0))
        (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) ?_ hacc t ht hpj
      intro hall
      have hsc0 := hsc hall
      unfold scoreFromPerm at hsc0
      have hev_eq : ev pr.1 pr.2 = ev (applyPermV kind perm pr.1) (applyPermV kind perm pr.2) := by
        by_contra hne; exact huv (bne_iff_ne.mpr hne)
      have hiff1 := adj_of_ev_eq (G := G) hpr.1 hpr.2.1 hpr.2.2 hap.1 hap.2.1 hap.2.2 hev_eq
      have hiff : G.Adj (vertex pr.1) (vertex pr.2) ↔ G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) := by
        rw [hσ pr.1 hpr.1, hσ pr.2 hpr.2.1]; exact hiff1
      have hbit : (if G.Adj ((1 : Equiv.Perm (Fin 24)) (vertex pr.1)) ((1 : Equiv.Perm (Fin 24)) (vertex pr.2)) then 1 else 0) =
          (if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) := by
        change (if G.Adj (vertex pr.1) (vertex pr.2) then 1 else 0) = _
        by_cases hG : G.Adj (vertex pr.1) (vertex pr.2)
        · simp [hG, hiff.mp hG]
        · simp [hG, mt hiff.mpr hG]
      conv_lhs at hsc0 => rw [hbit]
      exact hsc0

private def symSpecGo : List (Nat × Nat) → Option Nat → Nat → List (Nat × Nat) → List (Nat × Nat) × Nat
  | [], _, nv, acc => (acc.reverse, nv)
  | (u, v) :: rest, prev, nv, acc =>
    let pneg := match prev with | none => 0 | some p => 1 <<< p
    let c0 := (1 <<< v, pneg ||| (1 <<< u))
    match rest with
    | [] => ((c0 :: acc).reverse, nv)
    | _ :: _ =>
      let e := nv
      let c1 := (1 <<< e, pneg ||| (1 <<< u) ||| (1 <<< v))
      let c2 := ((1 <<< u) ||| (1 <<< v) ||| (1 <<< e), pneg)
      symSpecGo rest (some e) (nv + 1) (c2 :: c1 :: c0 :: acc)

private lemma symSpecClauses_go_eq :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (acc : List (Nat × Nat)),
      symSpecClauses.go ps prev nv acc = symSpecGo ps prev nv acc
  | [], _, _, _ => by unfold symSpecClauses.go symSpecGo; rfl
  | (u, v) :: [], _, _, _ => by unfold symSpecClauses.go symSpecGo; rfl
  | (u, v) :: r :: rs, prev, nv, acc => by
    unfold symSpecClauses.go symSpecGo
    exact symSpecClauses_go_eq (r :: rs) (some nv) (nv + 1) _

private lemma symSpecClauses_eq_go (kind : Nat) (perm : List Nat) (freeEdges : List (Nat × Nat)) (dLim nv : Nat) :
    symSpecClauses kind perm freeEdges dLim nv =
      symSpecGo (takePairs kind perm freeEdges dLim) none nv [] :=
  symSpecClauses_go_eq (takePairs kind perm freeEdges dLim) none nv []

private def symSpecAssignGo (a : Nat → Bool) : List (Nat × Nat) → Option Nat → Nat → (Nat → Bool) × Nat
  | [], _, nv => (a, nv)
  | (_, _) :: [], _, nv => (a, nv)
  | (u, v) :: rest@(_ :: _), prev, nv =>
    let e := nv
    let pval := match prev with | none => true | some p => a p
    let a' := fun x => if x == e then pval && (a u == a v) else a x
    symSpecAssignGo a' rest (some e) (nv + 1)

private lemma symSpecAssignGo_preserves :
    ∀ (ps : List (Nat × Nat)) (prev : Option Nat) (nv : Nat) (a : Nat → Bool),
      nv ≤ (symSpecAssignGo a ps prev nv).2 ∧
      (∀ x < nv, (symSpecAssignGo a ps prev nv).1 x = a x)
  | [], _, nv, a => by unfold symSpecAssignGo; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
  | (u, v) :: [], _, nv, a => by unfold symSpecAssignGo; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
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
  | [], _, nv, _, _ => by unfold symSpecGo symSpecAssignGo; rfl
  | (u, v) :: [], _, nv, _, _ => by unfold symSpecGo symSpecAssignGo; rfl
  | (u, v) :: r :: rs, prev, nv, acc, a => by
    unfold symSpecGo symSpecAssignGo
    exact symSpecGo_nv_eq (r :: rs) (some nv) (nv + 1) _ _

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
      simpa [getElem!_pos ((u, v) :: rs) (k + 1) (by simp; omega), getElem!_pos rs k (by omega),
        heq _ hmem.1, heq _ hmem.2] using he
  have hmemt := hrs rs[t] (List.getElem_mem ht)
  simp only [getElem!_pos rs t ht] at hbad
  have hbad' : a ((u, v) :: rs)[t + 1]!.1 = true ∧ a ((u, v) :: rs)[t + 1]!.2 = false := by
    simpa [getElem!_pos ((u, v) :: rs) (t + 1) (by simp; omega), heq _ hmemt.1, heq _ hmemt.2] using hbad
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
    set pval := match prev with | none => true | some p => a p
    set pneg := match prev with | none => 0 | some p => 1 <<< p
    set c0 := (1 <<< v, pneg ||| (1 <<< u))
    have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
      cases prev with
      | none => simp [pneg]
      | some p => intro w hw; simp only [pneg, testBit_one_shiftLeft, decide_eq_true_eq] at hw; subst hw; exact hinv.2.1
    have hpneg_disj : ∀ x, (∀ p, prev = some p → x ≠ p) → (1 <<< x) &&& pneg = 0 := by
      intro x hx
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (hx p rfl)
    have hc0_disj : c0.1 &&& c0.2 = 0 :=
      land_bit_lor (hpneg_disj v fun p hp => by rw [hp] at hinv; omega) (land_shift_zero_of_ne huv.2.2.symm)
    have hc0_bd : ∀ w, (c0.1.testBit w = true ∨ c0.2.testBit w = true) → w < nv := by
      intro w hw; rcases hw with h1 | h2
      · simp only [c0, testBit_one_shiftLeft, decide_eq_true_eq] at h1; subst h1; omega
      · rcases testBit_eq_or_lt h2 with hp | rfl
        · exact hpneg_lt w hp
        · omega
    have hc0_val : validCl a c0 := by
      refine ⟨hc0_disj, ?_⟩
      have hpval : pval = true → ¬ (a u = true ∧ a v = false) := by
        intro hp
        have hlex : LexOK a [(u, v)] := by
          cases prev with
          | none => exact hinv
          | some p => exact hinv.2.2 hp
        simpa [LexOK] using hlex 0 (by simp) (fun j hj => by omega)
      by_cases hpr : pval = true
      · by_cases hau : a u = true
        · have hav : a v = true := by cases h : a v <;> first | rfl | exact absurd ⟨hau, h⟩ (hpval hpr)
          exact ⟨v, Or.inl ⟨by simp [c0, testBit_one_shiftLeft], hav⟩⟩
        · have hauF : a u = false := Bool.eq_false_iff.mpr hau
          exact ⟨u, Or.inr ⟨by simp [c0, Nat.testBit_or, testBit_one_shiftLeft], hauF⟩⟩
      · cases prev with
        | none => simp [pval] at hpr
        | some p =>
          have hap : a p = false := Bool.eq_false_iff.mpr hpr
          exact ⟨p, Or.inr ⟨by simp [c0, pneg, Nat.testBit_or, testBit_one_shiftLeft], hap⟩⟩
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
    have hrs : ∀ q ∈ r :: rs, q.1 < 183 ∧ q.2 < 183 ∧ q.1 ≠ q.2 := fun q hq =>
      hps q (List.mem_cons_of_mem _ hq)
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
    have hpneg_disj : ∀ x, (∀ p, prev = some p → x ≠ p) → (1 <<< x) &&& pneg = 0 := by
      intro x hx
      cases prev with
      | none => simp [pneg]
      | some p => exact land_shift_zero_of_ne (hx p rfl)
    have hc0_disj : c0.1 &&& c0.2 = 0 :=
      land_bit_lor (hpneg_disj v fun p hp => by rw [hp] at hinv; omega) (land_shift_zero_of_ne huv.2.2.symm)
    have hc1_disj : c1.1 &&& c1.2 = 0 :=
      land_bit_lor
        (land_bit_lor (hpneg_disj e fun p hp => by rw [hp] at hinv; omega) (land_shift_zero_of_ne (by omega : e ≠ u)))
        (land_shift_zero_of_ne (by omega : e ≠ v))
    have hc2_disj : c2.1 &&& c2.2 = 0 :=
      land_lor_bit
        (land_lor_bit
          (hpneg_disj u fun p hp => by rw [hp] at hinv; omega)
          (hpneg_disj v fun p hp => by rw [hp] at hinv; omega))
        (hpneg_disj e fun p hp => by rw [hp] at hinv; omega)
    have hlex_step : pval = true → LexOK a ((u, v) :: r :: rs) := by
      intro hp
      cases prev with
      | none => exact hinv
      | some p => exact hinv.2.2 hp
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
      exact LexOK_tail (by omega) (by omega) (fun q hq => let h := hrs q hq; ⟨by omega, by omega⟩) ha'_lt he.2 (hlex_step he.1)
    exact symSpecGo_sound (r :: rs) (some e) (nv + 1) (c2 :: c1 :: c0 :: acc) a' (by omega) hrs hinv' hbd' hacc'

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
      unfold takePairsAux; dsimp only; split_ifs with hlen huv
      · rfl
      · rw [hfix, hfix] at huv; simp at huv
      · exact ih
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
      unfold applyPermV; split_ifs with h0 h1 h2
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
            · simp only [auts, OfNat.one_ne_ofNat, ↓reduceIte, beq_self_eq_true, sizeForKind, wordForKind] at hmem ⊢; exact hAa perm hmem
            · simp only [auts, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, beq_iff_eq, sizeForKind, wordForKind] at hmem ⊢; exact hAb perm hmem
          intro q hq
          exact takePairsAux_lt183 hp rfl hk dLim freeEdges [] hfe (fun _ h => by cases h) q (takePairs_eq_aux kind perm freeEdges dLim ▸ hq)
        · have hp0 : pairs = [] := by
            change takePairs kind (auts.getD idx []) freeEdges dLim = []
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
            · simp only [auts, OfNat.one_ne_ofNat, ↓reduceIte, beq_self_eq_true, sizeForKind, wordForKind] at hmem ⊢; exact hAa perm hmem
            · simp only [auts, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, beq_iff_eq, sizeForKind, wordForKind] at hmem ⊢; exact hAb perm hmem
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
          rw [show pairs = takePairsAux kind perm dLim [] freeEdges from takePairs_eq_aux kind perm freeEdges dLim] at ht hpj ⊢
          exact takePairsAux_lex hp rfl hk hτApp ha dLim freeEdges [] 0 hfe (fun _ => hτScore)
            (fun _ h => by simp at h) t ht hpj
        · have hp0 : pairs = [] := by
            change takePairs kind (auts.getD idx []) freeEdges dLim = []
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

private lemma mapM_some_forall {α β : Type} {f : α → Option β} {P : β → Prop}
    (hf : ∀ a b, f a = some b → P b) :
    ∀ (xs : List α) {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, P y
  | [], _, h, y, hy => by injection h with h'; subst h'; cases hy
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some b =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; cases h
      | some bs =>
        rw [hxs] at h
        change pure (b :: bs) = some ys at h
        injection h with heq; subst heq
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hf x _ hx
        · exact mapM_some_forall hf xs hxs y hy'

private lemma decodeTags_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    (hsuA : ∀ i < 7, a (183 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (10 + i)))).card))
    (hsuB : ∀ i < 7, a (190 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (17 + i)))).card))
    {symCls cubeCls : List (Nat × Nat)}
    (hSym : ∀ cl ∈ symCls, validCl a cl) (hCube : ∀ cl ∈ cubeCls, validCl a cl)
    {packed : List Nat} {cs : List (Nat × Nat)}
    (hd : decodeTags aw bw symCls cubeCls packed = some cs) :
    ∀ cl ∈ cs, validCl a cl := by
  unfold decodeTags at hd
  dsimp only at hd
  have hSymTree : (loadTreeAux (BTree.mkD (none : Option (Nat × Nat)) 11) 0 (symCls.map some)).All
      (fun x => ∀ cl, x = some cl → validCl a cl) := by
    refine loadTreeAux_all (symCls.map some) (BTree.mkD none 11) 0
      (BTree.all_mkD (fun _ h => by cases h) 11) (fun x hx cl hcl => ?_)
    obtain ⟨cl', hcl', rfl⟩ := List.mem_map.mp hx
    injection hcl with h'; subst h'; exact hSym cl' hcl'
  refine mapM_some_forall (fun tag cl hdec => ?_) _ hd
  unfold decodeOne at hdec
  split at hdec
  · exact decodeK4_sound hM ha hdec
  · exact decodeI5_sound hM ha hdec
  · exact decodeI4R_sound hM ha hdec
  · exact decodeComb_sound hM ha hsuA hsuB hdec
  · dsimp only at hdec; split_ifs at hdec
    exact BTree.get_all _ hSymTree _ cl hdec
  · dsimp only at hdec; split_ifs at hdec with hc
    injection hdec with heq; subst heq; exact hCube _ hc
  · dsimp only at hdec; split_ifs at hdec with hc
    injection hdec with heq; subst heq; exact hCube _ hc
  · cases hdec

private lemma checkLeaf_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    (hsuA : ∀ i < 7, a (183 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (10 + i)))).card))
    (hsuB : ∀ i < 7, a (190 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (17 + i)))).card))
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
        (loadTree_all (decodeTags_sound hM ha hsuA hsuB hSym hCube hd) hl) h

private lemma checkTreeAux_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) {a : Nat → Bool}
    (ha : ∀ v < 183, a v = assignment0 G v)
    (hsuA : ∀ i < 7, a (183 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (10 + i)))).card))
    (hsuB : ∀ i < 7, a (190 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (17 + i)))).card))
    {symCls : List (Nat × Nat)} (hSym : ∀ cl ∈ symCls, validCl a cl) :
    ∀ (tr : CTree) (cube : List (Nat × Nat)),
      (∀ cl ∈ cube, validCl a cl) → checkTreeAux aw bw symCls cube tr = true → False
  | .leaf _ _ _ _ _ _ _ _, cube, hCube, h =>
    checkLeaf_sound hM ha hsuA hsuB hSym hCube h
  | .node v pos neg, cube, hCube, h => by
    unfold checkTreeAux at h
    simp only [Bool.and_eq_true] at h
    cases hv : a v
    · exact checkTreeAux_sound hM ha hsuA hsuB hSym neg ((0, 1 <<< v) :: cube)
        (fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact validCl_neg ⟨v, by simp only [testBit_one_shiftLeft, decide_true], hv⟩
          · exact hCube cl hrest) h.2
    · exact checkTreeAux_sound hM ha hsuA hsuB hSym pos ((1 <<< v, 0) :: cube)
        (fun cl hcl => by
          rcases List.mem_cons.mp hcl with rfl | hrest
          · exact validCl_pos ⟨v, by simp only [testBit_one_shiftLeft, decide_true], hv⟩
          · exact hCube cl hrest) h.1

private lemma symSetup_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    {autsM autsA autsB : List (List Nat)} {specs : List (Nat × Nat)}
    (hAm : autsM.all (isAutWord 8 m8Word) = true)
    (hAa : autsA.all (isAutWord 7 aw) = true)
    (hAb : autsB.all (isAutWord 7 bw) = true) :
    ∃ (G' : SimpleGraph (Fin 24)) (_ : DecidableRel G'.Adj) (a : Nat → Bool),
      Model aw bw G' ∧
      (∀ v < 183, a v = assignment0 G' v) ∧
      (∀ i < 7, a (183 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G'.Adj (vertex (10 + i)))).card)) ∧
      (∀ i < 7, a (190 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G'.Adj (vertex (17 + i)))).card)) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 197, validCl a cl) := by
  classical
  obtain ⟨σ0, hσ0_ok, hσ0_min⟩ := exists_lexmin_orbit hM
  let G' := G.comap σ0
  have hM' : Model aw bw G' := Model_comap hM hσ0_ok
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G' 1 0 freeEdgesSym ≤ scoreFromPerm G' τ 0 freeEdgesSym := by
    intro τ hτ
    have h1 := hσ0_min τ hτ
    have heq1 : scoreFromPerm G' 1 0 freeEdgesSym = scoreFromPerm G σ0 0 freeEdgesSym := by
      have hg : ∀ (xs : List (Nat × Nat)) (acc : Nat),
          scoreFromPerm G' 1 acc xs = scoreFromPerm G σ0 acc xs := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons pr rest ih => intro acc; simp only [scoreFromPerm]; exact ih _
      exact hg freeEdgesSym 0
    have heq2 : scoreFromPerm G' τ 0 freeEdgesSym = scoreFromPerm G (σ0 * τ) 0 freeEdgesSym := by
      have hg : ∀ (xs : List (Nat × Nat)) (acc : Nat),
          scoreFromPerm G' τ acc xs = scoreFromPerm G (σ0 * τ) acc xs := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons pr rest ih => intro acc; simp only [scoreFromPerm]; exact ih _
      exact hg freeEdgesSym 0
    rw [heq1, heq2]; exact h1
  let a0 : Nat → Bool := fun v =>
    if v < 183 then assignment0 G' v
    else if v < 190 then decide (3 ≤ ((univ.filter (fun x : Fin 24 => x.val < 10)).filter (G'.Adj (vertex (10 + (v - 183))))).card)
    else if v < 197 then decide (3 ≤ ((univ.filter (fun x : Fin 24 => x.val < 10)).filter (G'.Adj (vertex (17 + (v - 190))))).card)
    else false
  let aFinal := (symSpecsAssign autsM autsA autsB freeEdgesSym 12 a0 197 specs).1
  have hpres := (symSpecsAssign_preserves autsM autsA autsB freeEdgesSym 12 specs 197 a0).2
  have ha0_183 : ∀ v < 183, a0 v = assignment0 G' v := fun v hv => by simp [a0, hv]
  have hsym : ∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 197, validCl aFinal cl :=
    symClauses_foldl_sound autsM autsA autsB freeEdgesSym 12 freeEdgesSym_ok
      (List.all_eq_true.mp hAm) (List.all_eq_true.mp hAa) (List.all_eq_true.mp hAb)
      hMin' specs 197 [] a0 (by omega) ha0_183 (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨G', inferInstance, aFinal, hM', ?_, ?_, ?_, hsym⟩
  · intro v hv; exact (hpres v (by omega)).trans (ha0_183 v hv)
  · intro i hi; change (symSpecsAssign autsM autsA autsB freeEdgesSym 12 a0 197 specs).1 (183 + i) = _; rw [hpres (183 + i) (by omega)]; simp [a0, show ¬ (183 + i < 183) by omega, show 183 + i < 190 by omega]
  · intro i hi; change (symSpecsAssign autsM autsA autsB freeEdgesSym 12 a0 197 specs).1 (190 + i) = _; rw [hpres (190 + i) (by omega)]; simp [a0, show ¬ (190 + i < 183) by omega, show ¬ (190 + i < 190) by omega, show 190 + i < 197 by omega]

private theorem refuteCore_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat)
    (h : checkCore aw bw autsM autsA autsB specs [] depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  unfold checkCore at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hAm, hAa⟩, hAb⟩, hleaf⟩
  obtain ⟨G', _, a, hM', ha, hsuA, hsuB, hsym⟩ := symSetup_sound hM hAm hAa hAb
  exact checkLeaf_sound hM' ha hsuA hsuB hsym (fun _ hc => by cases hc) hleaf

private theorem refuteTree_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) (tr : CTree)
    (h : checkTree aw bw autsM autsA autsB specs [] tr = true) :
    False := by
  unfold checkTree at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hAm, hAa⟩, hAb⟩, htr⟩
  obtain ⟨G', _, a, hM', ha, hsuA, hsuB, hsym⟩ := symSetup_sound hM hAm hAa hAb
  exact checkTreeAux_sound hM' ha hsuA hsuB hsym tr [] (fun _ hc => by cases hc) htr


private def mkModel (aw bw : Nat) (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (hI5 : Gᶜ.CliqueFree 5)
    (noTri : ∀ S ⊆ univ.filter (fun v : Fin 24 => v.val < 10), ¬ G.IsNClique 3 S)
    (outR : ∀ S ⊆ univ.filter (fun v : Fin 24 => 10 ≤ v.val), ¬ Gᶜ.IsNClique 4 S)
    (h01 : G.Adj 0 1)
    (h0M : ∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x)
    (hdegL : ∀ v ∈ univ.filter (fun v : Fin 24 => v.val < 10),
      ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj v)).card ≤ 4 ∧
      ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v)
    (hdegR : ∀ u ∈ univ.filter (fun v : Fin 24 => 10 ≤ v.val),
      5 ≤ ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (G.Adj u)).card ∧
      2 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ∧
      ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u)
    (h01le3 : ((univ.filter (fun v : Fin 24 => 10 ≤ v.val)).filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3)
    (hA : ∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩)
    (hB : ∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩)
    (hMadj : ∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true))
    (hAadj : ∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ aw.testBit (j.val*(j.val-1)/2+i.val) = true))
    (hBadj : ∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ bw.testBit (j.val*(j.val-1)/2+i.val) = true)) :
    Model aw bw G :=
  { noK4 := hK4, noI5 := hI5, noTri := noTri, outR := outR, adj01 := h01, not0M := h0M,
    degL := fun v hv => hdegL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩),
    degR := fun u hu => hdegR u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
    common01 := h01le3, yes0A := hA, not0B := hB, pinM := hMadj, pinA := hAadj, pinB := hBadj }

private def feCanon : List (Nat × Nat) :=
  let g := fun k n => (List.range n).map (k + ·)
  (g 2 8).map (1, ·) ++ (g 1 9).flatMap (fun u => (g 10 14).map (u, ·)) ++ (g 10 7).flatMap (fun u => (g 17 7).map (u, ·))

private theorem feCanon_eq : feCanon = freeEdgeList := by decide +kernel

private def fsCanon : List (Nat × Nat) :=
  let r := List.range; let g := fun k n => (r n).map (k + ·); let m := g 2 8 ++ [1]
  ((g 17 7 ++ g 10 7 ++ m).flatMap fun u => (g 10 7 ++ g 17 7 ++ m).flatMap fun v =>
    let x := min u v; let y := max u v
    if x < y && (x < 2 || (x < 10 && 10 ≤ y) || (x < 17 && 17 ≤ y)) then [(x, y)] else []).eraseDups

private theorem fsCanon_eq : fsCanon = freeEdgesSym := by decide +kernel

private theorem filter_01_card (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (R : Finset (Fin 24)) :
    ((R.filter (G.Adj 0)).filter (G.Adj 1)).card = (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card := by
  rw [Finset.filter_filter]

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
      (∀ i < 7, a (183 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (10 + i)))).card)) ∧
      (∀ i < 7, a (190 + i) = decide (3 ≤ ((univ.filter (fun v : Fin 24 => v.val < 10)).filter (G.Adj (vertex (17 + i)))).card)) ∧
      (∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 197, validCl a cl) := by
  let a0 : Nat → Bool := fun v =>
    if v < 183 then assignment0 G v
    else if v < 190 then decide (3 ≤ ((univ.filter (fun x : Fin 24 => x.val < 10)).filter (G.Adj (vertex (10 + (v - 183))))).card)
    else if v < 197 then decide (3 ≤ ((univ.filter (fun x : Fin 24 => x.val < 10)).filter (G.Adj (vertex (17 + (v - 190))))).card)
    else false
  let aFinal := (symSpecsAssign autsM autsA autsB freeEdgesSym 12 a0 197 specs).1
  have hpres := (symSpecsAssign_preserves autsM autsA autsB freeEdgesSym 12 specs 197 a0).2
  have ha0_183 : ∀ v < 183, a0 v = assignment0 G v := fun v hv => by simp [a0, hv]
  have hsym : ∀ cl ∈ symClauses autsM autsA autsB specs freeEdgesSym 12 197, validCl aFinal cl :=
    symClauses_foldl_sound autsM autsA autsB freeEdgesSym 12 freeEdgesSym_ok
      (List.all_eq_true.mp hAm) (List.all_eq_true.mp hAa) (List.all_eq_true.mp hAb)
      hMin specs 197 [] a0 (by omega) ha0_183 (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨aFinal, ?_, ?_, ?_, hsym⟩
  · intro v hv; exact (hpres v (by omega)).trans (ha0_183 v hv)
  · intro i hi; change (symSpecsAssign autsM autsA autsB freeEdgesSym 12 a0 197 specs).1 (183 + i) = _; rw [hpres (183 + i) (by omega)]; simp [a0, show ¬ (183 + i < 183) by omega, show 183 + i < 190 by omega]
  · intro i hi; change (symSpecsAssign autsM autsA autsB freeEdgesSym 12 a0 197 specs).1 (190 + i) = _; rw [hpres (190 + i) (by omega)]; simp [a0, show ¬ (190 + i < 183) by omega, show ¬ (190 + i < 190) by omega, show 190 + i < 197 by omega]

private theorem refuteCubeTree_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (hMin : ∀ τ : Equiv.Perm (Fin 24), PermOK aw bw τ →
      scoreFromPerm G 1 0 freeEdgesSym ≤ scoreFromPerm G τ 0 freeEdgesSym)
    {pos_h neg_h : Nat}
    (hCube : ∀ x ∈ freeEdgeList.zipIdx,
      (Nat.testBit pos_h x.2 = true → G.Adj (vertex x.1.1) (vertex x.1.2)) ∧
      (Nat.testBit neg_h x.2 = true → ¬ G.Adj (vertex x.1.1) (vertex x.1.2)))
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (posVs negVs : List Nat) (tr : CTree)
    (hVs : posVs.all (fun v => decide (v < 183) && pos_h.testBit v) = true ∧
           negVs.all (fun v => decide (v < 183) && neg_h.testBit v) = true)
    (hChk : checkTree aw bw autsM autsA autsB specs
      (posVs.map (fun v => (1 <<< v, 0)) ++ negVs.map (fun v => (0, 1 <<< v))) tr = true) :
    False := by
  unfold checkTree at hChk
  simp only [Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨hAm, hAa⟩, hAb⟩, htr⟩
  obtain ⟨a, ha, hsuA, hsuB, hsym⟩ := symSetup_of_min hM hMin hAm hAa hAb
  have hlen183 : freeEdgeList.length = 183 := by decide +kernel
  have hCubeEdge : ∀ (v : Nat) (hv : v < 183),
      ∃ p, freeEdgeList[v]? = some p ∧
        (pos_h.testBit v = true → G.Adj (vertex p.1) (vertex p.2)) ∧
        (neg_h.testBit v = true → ¬ G.Adj (vertex p.1) (vertex p.2)) := by
    intro v hv
    have hv_lt : v < freeEdgeList.length := hlen183 ▸ hv
    have hget : freeEdgeList[v]? = some freeEdgeList[v] := List.getElem?_eq_getElem hv_lt
    have hmem : freeEdgeList.zipIdx[v]'(by simp [List.length_zipIdx, hv_lt]) ∈ freeEdgeList.zipIdx :=
      List.getElem_mem _
    have hspec := hCube _ hmem
    simp only [List.getElem_zipIdx, Nat.zero_add] at hspec
    exact ⟨freeEdgeList[v], hget, hspec⟩
  have hCubeCls : ∀ cl ∈ posVs.map (fun v => (1 <<< v, 0)) ++ negVs.map (fun v => (0, 1 <<< v)), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp hcl with hp | hn
    · obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hp
      have hvp := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hVs.1) v hv_mem)
      have hvlt : v < 183 := decide_eq_true_eq.mp hvp.1
      obtain ⟨p, hp_get, hp_adj, _⟩ := hCubeEdge v hvlt
      have ha_eq : a v = decide (G.Adj (vertex p.1) (vertex p.2)) := by
        rw [ha v hvlt]; simp [assignment0, hp_get]
      exact validCl_pos ⟨v, (testBit_one_shiftLeft v v).trans (decide_eq_true rfl), ha_eq.trans (decide_eq_true (hp_adj hvp.2))⟩
    · obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hn
      have hvn := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hVs.2) v hv_mem)
      have hvlt : v < 183 := decide_eq_true_eq.mp hvn.1
      obtain ⟨p, hp_get, _, hn_adj⟩ := hCubeEdge v hvlt
      have ha_eq : a v = decide (G.Adj (vertex p.1) (vertex p.2)) := by
        rw [ha v hvlt]; simp [assignment0, hp_get]
      exact validCl_neg ⟨v, (testBit_one_shiftLeft v v).trans (decide_eq_true rfl), ha_eq.trans (decide_eq_false (hn_adj hvn.2))⟩
  exact checkTreeAux_sound hM ha hsuA hsuB hsym tr _ hCubeCls htr

private theorem ofNat_eq_vertex (i : Nat) : Fin.ofNat 24 i = vertex i := rfl

private theorem model_of_compact {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) :
    (∀ p ∈ [(2,8,11836064),(10,7,aw),(17,7,bw)], ∀ i j : Fin p.2.1, i < j →
      (G.Adj (Fin.ofNat 24 (p.1 + i.1)) (Fin.ofNat 24 (p.1 + j.1)) ↔
        ((i.1 != j.1) && p.2.2.testBit (max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1)) = true)) := by
  intro p hp i j hij
  have hij' : i.val < j.val := hij
  have hne : (i.1 != j.1) = true := bne_iff_ne.mpr (Nat.ne_of_lt hij')
  have hm : max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1 = j.1 * (j.1 - 1) / 2 + i.1 := by
    rw [max_eq_right (Nat.le_of_lt hij'), min_eq_left (Nat.le_of_lt hij')]
  rw [hne, Bool.true_and, hm]
  rcases List.mem_cons.mp hp with rfl | hp1
  · have hi' : i.1 < 8 := i.2
    have hj' : j.1 < 8 := j.2
    have hi : Fin.ofNat 24 (2 + i.1) = ⟨2 + i.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hj : Fin.ofNat 24 (2 + j.1) = ⟨2 + j.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hi, hj]; exact hM.pinM ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij
  · rcases List.mem_cons.mp hp1 with rfl | hp2
    · have hi' : i.1 < 7 := i.2
      have hj' : j.1 < 7 := j.2
      have hi : Fin.ofNat 24 (10 + i.1) = ⟨10 + i.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hj : Fin.ofNat 24 (10 + j.1) = ⟨10 + j.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hi, hj]; exact hM.pinA ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij
    · rcases List.mem_cons.mp hp2 with rfl | hp3
      · have hi' : i.1 < 7 := i.2
        have hj' : j.1 < 7 := j.2
        have hi : Fin.ofNat 24 (17 + i.1) = ⟨17 + i.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hj : Fin.ofNat 24 (17 + j.1) = ⟨17 + j.1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hi, hj]; exact hM.pinB ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij
      · cases hp3

private theorem permOK_of_compact {aw bw : Nat} {s : Equiv.Perm (Fin 24)}
    (hs0 : s 0 = 0) (hs1 : s 1 = 1)
    (hblk : ∀ p ∈ [(2,8,11836064),(10,7,aw),(17,7,bw)],
      (∀ i : Fin p.2.1, p.1 ≤ (s (Fin.ofNat 24 (p.1 + i.1))).1 ∧ (s (Fin.ofNat 24 (p.1 + i.1))).1 < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1,
        ((i.1 != j.1) && p.2.2.testBit (max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1)) =
        ((((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) != ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)) &&
          p.2.2.testBit (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) *
            (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) - 1) / 2 +
            min ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)))) :
    PermOK aw bw s := by
  have hM := hblk (2,8,11836064) (by simp)
  have hA := hblk (10,7,aw) (by simp)
  have hB := hblk (17,7,bw) (by simp)
  dsimp only at hM hA hB
  refine ⟨hs0, hs1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have heq : x = Fin.ofNat 24 (2 + (x.1 - 2)) := Fin.ext (by change x.1 = (2 + (x.1 - 2)) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [heq]; exact hM.1 ⟨x.1 - 2, by omega⟩
  · intro x hx
    have heq : x = Fin.ofNat 24 (10 + (x.1 - 10)) := Fin.ext (by change x.1 = (10 + (x.1 - 10)) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [heq]; exact hA.1 ⟨x.1 - 10, by omega⟩
  · intro x hx
    have heq : x = Fin.ofNat 24 (17 + (x.1 - 17)) := Fin.ext (by change x.1 = (17 + (x.1 - 17)) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [heq]; exact hB.1 ⟨x.1 - 17, by omega⟩
  · intro i j; exact hM.2 i j
  · intro i j; exact hA.2 i j
  · intro i j; exact hB.2 i j

private theorem compact_permOK {aw bw : Nat} {s : Equiv.Perm (Fin 24)}
    (hs : PermOK aw bw s) :
    (∀ p ∈ [(2,8,11836064),(10,7,aw),(17,7,bw)],
      (∀ i : Fin p.2.1, p.1 ≤ (s (Fin.ofNat 24 (p.1 + i.1))).1 ∧ (s (Fin.ofNat 24 (p.1 + i.1))).1 < p.1 + p.2.1) ∧
      ∀ i j : Fin p.2.1,
        ((i.1 != j.1) && p.2.2.testBit (max i.1 j.1 * (max i.1 j.1 - 1) / 2 + min i.1 j.1)) =
        ((((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) != ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)) &&
          p.2.2.testBit (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) *
            (max ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1) - 1) / 2 +
            min ((s (Fin.ofNat 24 (p.1 + i.1))).1 - p.1) ((s (Fin.ofNat 24 (p.1 + j.1))).1 - p.1)))) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp1
  · refine ⟨fun i => ?_, fun i j => ?_⟩
    · have hi : i.1 < 8 := i.2
      exact hs.2.2.1 _ ⟨by change 2 ≤ (2 + i.1) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega, by change (2 + i.1) % 24 < 10; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
    · exact hs.2.2.2.2.2.1 i j
  · rcases List.mem_cons.mp hp1 with rfl | hp2
    · refine ⟨fun i => ?_, fun i j => ?_⟩
      · have hi : i.1 < 7 := i.2
        exact hs.2.2.2.1 _ ⟨by change 10 ≤ (10 + i.1) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega, by change (10 + i.1) % 24 < 17; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · exact hs.2.2.2.2.2.2.1 i j
    · rcases List.mem_cons.mp hp2 with rfl | hp3
      · refine ⟨fun i => ?_, fun i j => ?_⟩
        · have hi : i.1 < 7 := i.2
          exact hs.2.2.2.2.1 _ ⟨by change 17 ≤ (17 + i.1) % 24; rw [Nat.mod_eq_of_lt (by omega)]; omega, by change (17 + i.1) % 24 < 24; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
        · exact hs.2.2.2.2.2.2.2 i j
      · cases hp3

private theorem scoreFromPerm_foldl_eq (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (s : Equiv.Perm (Fin 24)) : ∀ xs acc,
    scoreFromPerm G s acc xs = xs.foldl (fun q p => 2 * q + if G.Adj (s (Fin.ofNat 24 p.1)) (s (Fin.ofNat 24 p.2)) then 1 else 0) acc
  | [], _ => rfl
  | pr :: rest, acc => by
    simp only [scoreFromPerm, List.foldl_cons]
    exact scoreFromPerm_foldl_eq G s rest _

private lemma model_not0M {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) (i : Nat) (hi : i < 8) : ¬ G.Adj (Fin.ofNat 24 0) (Fin.ofNat 24 (2 + i)) := by
  have hi' : Fin.ofNat 24 (2 + i) = ⟨2 + i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [hi']; exact hM.not0M ⟨2 + i, by omega⟩ (by change 2 ≤ 2 + i; omega) (by change 2 + i < 10; omega)

private lemma model_0AB {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) (i : Nat) (hi : i < 7) :
    G.Adj (Fin.ofNat 24 0) (Fin.ofNat 24 (10 + i)) ∧ ¬ G.Adj (Fin.ofNat 24 0) (Fin.ofNat 24 (17 + i)) := by
  have ha : Fin.ofNat 24 (10 + i) = ⟨10 + i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hb : Fin.ofNat 24 (17 + i) = ⟨17 + i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [ha, hb]; exact ⟨hM.yes0A ⟨i, hi⟩, hM.not0B ⟨i, hi⟩⟩

private lemma model_common01 {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G) :
    (((univ.filter (fun v : Fin 24 => 10 ≤ v.1)).filter (G.Adj 0)).filter (G.Adj 1)).card ≤ 3 := by
  rw [Finset.filter_filter]; exact hM.common01


set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem split_part : ∀ w ∈ ([104096, 432800, 251552, 235168, 255648, 580256, 121504, 1676960, 772896, 775600, 117536, 457376, 382384, 1493792, 514720, 249632, 759456, 372640, 249760, 1534752, 518944, 113568, 259744, 775840, 1675168, 784032, 513968, 237488, 572320, 1620896, 517280, 771504, 1309344, 510752, 1751968, 1480624, 1291936, 129184, 915104, 1691424, 782240, 898720, 973472, 257904, 891552, 1300400, 260256, 1947296, 1290144, 1814432, 1304496, 1568544, 1039728, 637856, 1046176, 1040096, 1374880, 255920, 507376, 1548208, 1684640, 913184, 515744, 1305376, 1543968, 1560352, 522912, 1285792, 1945504, 846624, 1566640, 1560480, 1808032, 2071920, 2072288, 1286000, 1039864, 1048288, 1824416, 1041568, 2090144, 1686432, 1039008, 1045664, 2072048, 778160, 1029280, 1033376, 1112224, 1542944, 2065840] : List Nat),
    w ∈ ([104096] : List Nat) ∨ w ∈ ([432800, 235168, 1808032] : List Nat) ∨ w ∈ ([251552, 255648, 580256, 129184, 1285792, 1945504, 846624, 1566640, 1560480, 2071920, 2072288, 1286000, 1039864, 1048288, 1824416, 1041568, 2090144, 1686432, 1039008, 1045664, 2072048, 778160, 1029280, 1033376, 1112224, 1542944, 2065840] : List Nat) ∨ w ∈ ([121504, 1676960, 772896, 775600, 117536, 457376, 382384, 1493792, 514720, 249632, 759456, 372640, 249760, 1534752, 898720, 518944, 113568, 259744, 775840, 1675168, 784032, 513968, 237488, 572320, 1620896, 517280, 771504, 1309344, 510752, 1751968, 1480624, 1291936, 915104, 1691424, 782240, 973472, 257904, 891552, 1300400, 260256, 1947296, 1290144, 1814432, 1304496, 1568544, 1039728, 637856, 1046176, 1040096, 1374880, 255920, 507376, 1548208, 1684640, 913184, 515744, 1305376, 1543968, 1560352, 522912] : List Nat) := by
  decide +kernel

def H1 : Prop :=
  ∀ w ∈ ([104096] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (666115 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

def H2 : Prop :=
  ∀ w ∈ ([432800,235168,1808032] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (666115 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

def H3 : Prop :=
  ∀ w ∈ ([251552,255648,580256,129184,1285792,1945504,846624,1566640,1560480,2071920,2072288,1286000,1039864,1048288,1824416,1041568,2090144,1686432,1039008,1045664,2072048,778160,1029280,1033376,1112224,1542944,2065840] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (666115 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

def H4 : Prop :=
  ∀ w ∈ ([121504,1676960,772896,775600,117536,457376,382384,1493792,514720,249632,759456,372640,249760,1534752,898720,518944,113568,259744,775840,1675168,784032,513968,237488,572320,1620896,517280,771504,1309344,510752,1751968,1480624,1291936,915104,1691424,782240,973472,257904,891552,1300400,260256,1947296,1290144,1814432,1304496,1568544,1039728,637856,1046176,1040096,1374880,255920,507376,1548208,1684640,913184,515744,1305376,1543968,1560352,522912] : List Nat), ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
  G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
  let L := univ.filter (fun v : Fin 24 => v.val < 10)
  let R := univ.filter (fun v : Fin 24 => 10 ≤ v.val)
  (∀ S ⊆ L, ¬ G.IsNClique 3 S) → (∀ S ⊆ R, ¬ Gᶜ.IsNClique 4 S) →
  G.Adj 0 1 → (∀ x : Fin 24, 2 ≤ x.val → x.val < 10 → ¬ G.Adj 0 x) →
  (∀ v ∈ L, (L.filter (G.Adj v)).card ≤ 4 ∧ (R.filter (G.Adj v)).card ≤ 8 ∧ 7 ≤ G.degree v) →
  (∀ u ∈ R, 5 ≤ (R.filter (G.Adj u)).card ∧ 2 ≤ (L.filter (G.Adj u)).card ∧ (L.filter (G.Adj u)).card ≤ 8 ∧ 8 ≤ G.degree u) →
  (R.filter (fun u => G.Adj 0 u ∧ G.Adj 1 u)).card ≤ 3 →
  (∀ i : Fin 7, G.Adj 0 ⟨10 + i.val, by omega⟩) →
  (∀ j : Fin 7, ¬ G.Adj 0 ⟨17 + j.val, by omega⟩) →
  (∀ i j : Fin 8, i < j → (G.Adj ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ ↔ (11836064 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ↔ (666115 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
  (∀ i j : Fin 7, i < j → (G.Adj ⟨17 + i.val, by omega⟩ ⟨17 + j.val, by omega⟩ ↔ w.testBit (j.val*(j.val-1)/2+i.val) = true)) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 w hw G _ hK4 hI5 L R noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  have hsplit := split_part
  rcases hsplit w hw with hw' | hw'
  · exact @h1 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  rcases hw' with hw' | hw'
  · exact @h2 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  rcases hw' with hw' | hw'
  · exact @h3 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj
  · exact @h4 w hw' G _ hK4 hI5 noTri outR h01 h0M hdegL hdegR h01le3 hA hB hMadj hAadj hBadj

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
