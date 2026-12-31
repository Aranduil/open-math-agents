import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

namespace PC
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

private theorem refuteCore_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat))
    (depth bits mask perChunkM1 steps fuel : Nat) (packedTags chunks : List Nat)
    (h : checkCore aw bw autsM autsA autsB specs [] depth bits mask perChunkM1 steps fuel packedTags chunks = true) :
    False := by
  unfold checkCore at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hAm, hAa⟩, hAb⟩, hleaf⟩
  exact refuteLeaf_sound hM specs hAm hAa hAb hleaf

private theorem refuteTree_sound {aw bw : Nat} {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hM : Model aw bw G)
    (autsM autsA autsB : List (List Nat)) (specs : List (Nat × Nat)) (tr : CTree)
    (h : checkTree aw bw autsM autsA autsB specs [] tr = true) :
    False := by
  unfold checkTree at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hAm, hAa⟩, hAb⟩, htr⟩
  exact refuteTreeSep_sound hM specs tr hAm hAa hAb htr



private def autsM_s : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,2,1,4,3,6,5,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,7,4,6],[2,0,4,1,6,3,7,5],[2,4,0,6,1,7,3,5],[3,1,5,0,7,2,6,4],[3,5,1,7,0,6,2,4],[4,2,6,0,7,1,5,3],[4,6,2,7,0,5,1,3],[5,3,7,1,6,0,4,2],[5,7,3,6,1,4,0,2],[6,4,7,2,5,0,3,1],[6,7,4,5,2,3,0,1],[7,5,6,3,4,1,2,0],[7,6,5,4,3,2,1,0]]
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (148, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7a04b0006e04b0005e04b0003e04b, 0x2906300019063000230630000b063, 0x38063000620630002a0630001a063, 0x1c06918b1806918b0005716300068063, 0x1802738b1800f38b1c06928b1406928b, 0x1402b48b1401748b1802b38b1801b38b, 0x4d471000494710002d47101404b48b, 0x5d4710005947100055471000514710, 0x516710004967100039671000356710, 0x4d871000498710003d871000556710, 0x41a710003da7100055871000518710, 0x3dc7100051a710004da7100049a710, 0x55c7100051c710004dc7100049c710, 0x5de7100059e7100051e7100049e710, 0x56071000520710004e0710004a0710, 0x5e671000526710005e4710005a4710, 0x494810002d4810005aa71000568710, 0x5948100055481000514810004d4810, 0x5168100049681000356810005d4810, 0x4d881000498810005d681000596810, 0x41a810003da8100055881000518810, 0x55a8100051a810004da8100049a810, 0x51c810004dc8100049c8100059a810, 0x51e8100049e8100059c8100055c810, 0x4e0810004a0810005de8100059e810, 0x5e4810005a48100056081000520810, 0x5aa81000568810005e681000526810, 0x5549100051491000494910002d4910, 0x49691000356910005d491000594910, 0x3d8910005d69100059691000516910, 0x41a910005989100051891000498910, 0x3dc9100051a910004da9100049a910, 0x51c910004dc9100049c9100041c910, 0x49e910005dc9100059c9100055c910, 0x4a0910005de9100059e9100051e910, 0x5a49100056091000520910004e0910, 0x568910005e691000526910005e4910, 0x596a1000516a1000496a10005aa910, 0x558a1000518a1000498a10005d6a10, 0x5e6a10005e4a10005d8a1000598a10, 0x51ab100049ab10005aaa1000568a10, 0x55cb100051cb10004dcb100049cb10, 0x526b10005e4b10005dcb100059cb10, 0x59ec100051ec100049ec1000568b10, 0x520c10004e0c10004a0c10005dec10, 0x49ed10005e4c10005a4c1000560c10, 0x4e0d10004a0d100059ed100051ed10, 0x5aad1000526d10005a4d1000520d10, 0x5dee100051ee10004dee100049ee10, 0x5e4e1000560e10004e0e10004a0e10, 0x5e4f10005a4f10005e6e1000526e10, 0x5aaf1000568f10005e6f1000526f10, 0x5e701000527010005e5010005a5010, 0x45461800569310005ed210005ab010, 0x4d6618004566180055461800514618, 0x45a618004586180055661800516618, 0x45c6180055a6180051a618004da618, 0x55e6180051e618004de6180045e618, 0x5e6618005666180052661800460618, 0x454818005ec618005aa61800568618, 0x458818005168180045681800514818, 0x45e8180045c8180051a8180045a818, 0x4608180055e8180051e818004de818, 0x568818005e68180056681800526818, 0x51491800454918005ec818005aa818, 0x59691800516918004d691800456918, 0x45c9180051a9180045a91800458918, 0x59e9180051e9180045e9180051c918, 0x5e6918005669180052691800460918, 0x456a18005ec918005aa91800568918, 0x568a1800518a1800458a1800516a18, 0x45cb180051ab180045ab18005aaa18, 0x5ecb1800568b1800526b180051cb18, 0x460c180055ec180051ec180045ec18, 0x59ed180051ed180045ed1800568c18, 0x526d1800520d18004e0d1800460d18, 0x5dee180051ee180045ee1800568d18, 0x5e6f1800566f1800526f1800460e18, 0x527018005ecf18005aaf1800568f18, 0x2d452000569318005ab01800567018, 0x456520003565200055452000454520, 0x3da5200045852000596520004d6520, 0x55a5200051a520004da5200045a520, 0x51e520004de5200045e5200045c520, 0x526520004605200059e5200055e520, 0x5aa52000568520005e652000566520, 0x51472000454720002d4720005ec520, 0x456720003567200059472000554720, 0x3da7200045872000516720004d6720, 0x55a7200051a720004da7200045a720, 0x51e720004de7200045e7200045c720, 0x52672000460720005de7200055e720, 0x5aa72000568720005e672000566720, 0x51492000454920002d4920005ec720, 0x4d6920004569200059492000554920, 0x45a920003da9200045892000516920, 0x45c920003dc9200051a920004da920, 0x55e9200051e920004de9200045e920, 0x52692000460920005de9200059e920, 0x5aa92000568920005e692000566920, 0x458a2000516a2000456a20005ec920, 0x5aaa2000568a2000566a2000518a20, 0x45cb20005dab200051ab200045ab20, 0x45ec20005aab200051cb20004dcb20, 0x460c200055ec200051ec20004dec20, 0x59ed200055ed200051ed200045ed20, 0x520d20004e0d2000460d20005ded20, 0x5e6d2000526d20005a0d2000560d20, 0x4dee200045ee20005aad2000568d20, 0x566e2000460e20005dee200051ee20, 0x5aaf2000568f20005e6f2000526f20, 0x5693200056702000527020005ecf20, 0x554628005146280049462800454628, 0x458628005166280049662800456628, 0x55a6280049a6280045a628003da628, 0x4de6280049e6280045e6280045c628, 0x4606280059e6280055e6280051e628, 0x56662800526628005e4628005a4628, 0x2d4828005aa62800568628005e6628, 0x514828004d48280049482800454828, 0x516828004968280045682800594828, 0x49a8280045a8280045882800596828, 0x45e8280045c828005da8280051a828, 0x55e8280051e828004de8280049e828, 0x5a482800460828005de8280059e828, 0x5e68280056682800526828005e4828, 0x456a28005ec828005aa82800568828, 0x498a2800458a2800516a2800496a28, 0x5aaa2800568a28005a4a2800518a28, 0x59ab280051ab280049ab280045ab28, 0x4dcb280049cb280045cb28005dab28, 0x55ec280051ec280049ec280045ec28, 0x51ed280049ed280045ed2800460c28, 0x5e4d28004e0d28004a0d2800460d28, 0x4dee280049ee280045ee2800526d28, 0x5e4e2800460e28005dee280059ee28, 0x568f28005e6f28005e4f28005e6e28, 0x569328005ed22800567028005aaf28, 0x554730005147300049473000454730, 0x516730004d67300049673000456730, 0x45a730003da7300045873000556730, 0x45c7300051a730004da7300049a730, 0x4de7300049e7300045e7300049c730, 0x5a4730004607300055e7300051e730, 0x5e67300056673000526730005e4730, 0x456a30005ec730005aa73000568730, 0x498a3000458a3000516a3000496a30, 0x5aaa3000568a30005e4a30005a4a30, 0x49cb300045cb300049ab300045ab30, 0x45ec3000526b30005e4b30005a4b30, 0x5a4c3000460c300051ec300049ec30, 0x5ded300051ed300049ed300045ed30, 0x560d30004e0d30004a0d3000460d30, 0x568d3000526d30005e4d30005a4d30, 0x460e300051ee300049ee300045ee30, 0x5a4f30005e4e30004e0e30004a0e30, 0x5e703000567030005a5030005e4f30, 0x456a3800569330005ed230005ab030, 0x518a3800458a3800516a3800496a38, 0x566a38005e4a38005a4a3800558a38, 0x45ab38005aaa3800568a38005e6a38, 0x55ab380051ab38004dab380049ab38, 0x51cb38004dcb380049cb380045cb38, 0x49ec380045ec38005aab38005e6b38, 0x460c380055ec380051ec38004dec38, 0x4ded380049ed380045ed38005e6c38, 0x4a0d3800460d380055ed380051ed38, 0x5a4d3800560d3800520d38004e0d38, 0x5e6d3800566d3800526d38005e4d38, 0x4dee380049ee380045ee38005aad38, 0x460e380059ee380055ee380051ee38, 0x5e4e38005a4e38004e0e38004a0e38, 0x5e4f38005a4f3800566e3800526e38, 0x5aaf3800568f38005e6f3800526f38, 0x56933800567038005e5038005a5038, 0x556a4000516a4000496a4000456a40, 0x5a4a4000518a4000498a4000458a40, 0x45ab4000568a4000566a40005e4a40, 0x59ab400055ab400051ab400049ab40, 0x59cb400051cb400049cb400045cb40, 0x45ec4000526b40005e4b40005a4b40, 0x5e6c4000460c400051ec400049ec40, 0x59ed400051ed400049ed400045ed40, 0x4e0d40004a0d4000460d40005ded40, 0x5a4d40005a0d4000560d4000520d40, 0x45ee4000568d4000526d40005e4d40, 0x55ee400051ee40004dee400049ee40, 0x4e0e40004a0e4000460e400059ee40, 0x526f40005e4f40005a4f4000520e40, 0x567040005a5040005ecf4000568f40, 0x456a4800569340005ed240005e7040, 0x498a4800458a4800516a4800496a48, 0x45ab4800568a48005a4a4800518a48, 0x5dab480059ab480051ab480049ab48, 0x5e4b480051cb480049cb480045cb48, 0x55ec480051ec480049ec480045ec48, 0x49ed480045ed4800460c48005dec48, 0x460d48005ded480059ed480051ed48, 0x560d4800520d48004e0d48004a0d48, 0x568d4800526d48005e4d48005a4d48, 0x51ee48004dee480049ee480045ee48, 0x460e48005dee480059ee480055ee48, 0x526e4800520e48004e0e48004a0e48, 0x568f4800526f48005e4f48005a4f48, 0x5a4b5000569348005ed248005ab048, 0x5aab5000568b5000566b50005e4b50, 0x5e6c5000566c50005e4c50005ecb50, 0x5ed250005ecc50005aac5000568c50, 0x526d58005e4d58005a4d5800569350, 0x5aad5800568d58005e6d5800566d58, 0x566e5800526e58005e4e58005a4e58, 0x5ece58005aae5800568e58005e6e58, 0x5e4f60005a4f6000569358005ed258, 0x5aaf6000568f60005e6f6000526f60, 0x56706000527060005e5060005ecf60, 0x569360005ed060005ab060005e7060, 0x566f6800526f68005e4f68005a4f68, 0x5a5068005aaf6800568f68005e6f68, 0x569068005e706800527068005e5068, 0x5a4f7000569368005ed268005ab068, 0x568f70005e6f7000526f70005e4f70, 0x5e5070005a5070005ecf70005aaf70, 0x5ab070005e70700056707000527070, 0x569378005ed27800569370005ed270, 0xb1062010910620100569380005ed280, 0xa9462010a146201099462010b906201, 0xa988201099882010b9462010b146201, 0xb5222010b4e22010b9882010b188201, 0xa48830109c883010bd622010bd22201, 0xa1ca301099ca301091ca3010ac88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0x9c8e3010b50a3010ac8a3010a48a301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xa20c4010920c4010bd4e3010bd0e301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xb50c4010b4cc4010ac8c4010a48c401, 0xac904010a49040109c904010bd0c401, 0xbd504010bd104010b5104010b4d0401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd0e5010b50e5010b4ce5010ba4e501, 0xac925010a49250109c925010bd4e501, 0xbd525010bd125010b5125010b4d2501, 0xaa506010a25060109a5060109250601, 0xb5106010b4d06010ba506010b250601, 0xa49260109c926010bd506010bd10601, 0xbd126010b5126010b4d26010ac92601, 0xa25070109a50701092507010bd52601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xa49270109c927010bd507010bd10701, 0xbd127010b5127010b4d27010ac92701, 0xac928010a49280109c928010bd52701, 0xbd528010bd128010b5128010b4d2801, 0x828831107a883110728831106a88311, 0x6b08311082c831107ac8311062c8311, 0x6a8a311083c83110734831107308311, 0x62ca3110828a31107a8a3110728a311, 0x730a31106b0a311082ca31107aca311, 0x9b5431107354311083ca3110734a311, 0x9b1631109bd43110b3943110bb54311, 0xac1631109c163110abd6311083d6311, 0x728c41106a8c4110bb5831107358311, 0x7acc411062cc4110828c41107a8c411, 0x734c4110730c41106b0c411082cc411, 0xb3944110bb544110b40c411083cc411, 0x83d64110bc1441109bd4411083d4411, 0x7354511073584110ac164110abd6411, 0xbb9451109b945110bb545110ab54511, 0x7358511083d65110bc14511083d4511, 0xbb5461109b54611073546110b41e511, 0xabd461109bd4611083d46110b394611, 0xbc146110b4146110bbd46110b3d4611, 0xb41661109bd6611083d66110b316611, 0xbb9a6110b358611073586110bc16611, 0x939441909354419073544190b41e611, 0xb41441909414419093d4419083d4419, 0x9416419093d6419083d641909316419, 0x939841909358419073584190bc16419, 0x6a8e5190941e4190939a4190bb98419, 0x9a8e5190828e51907a8e5190728e519, 0x6b0e519082ce51907ace519062ce519, 0x7354519083ce5190734e5190730e519, 0xb3945190a3945190939451909354519, 0xa41451909414519093d4519083d4519, 0x9bd6519093d6519083d651909316519, 0xa49651909c965190a41651909416519, 0x93985190a3585190935851907358519, 0x941e5190a49a5190939a5190a398519, 0x939471909354719073547190a49e519, 0x9bd4719093d4719083d471909b94719, 0x93167190bc1471909c1471909414719, 0xb41671909416719093d6719083d6719, 0x939871909b58719073587190bc16719, 0xa49e7190ac1e7190941e7190bb9a719, 0x829062107a906210729062106a90621, 0x6b10621082d062107ad0621062d0621, 0x7354621083d06210735062107310621, 0xa3d4621083d46210a39462109b54621, 0xa3166210bc146210b4146210a414621, 0x9bd6621083d66210b3166210ab16621, 0xb4166210a4166210b3d66210abd6621, 0xab986210a398621073586210bc16621, 0x73548210bd206210a39a6210b398621, 0x83d48210a39482109b9482109394821, 0x9c148210941482109bd4821093d4821, 0xab16821093168210bc148210a414821, 0xb4168210941682109bd6821083d6821, 0x939882109358821073588210bc16821, 0x6a927290bb988210ab988210a398821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0x83d2729073527290bb127290b312729, 0x9bd4729083d472909b5472907354729, 0x9b5872907358729083d67290b414729, 0x9b5492909354929073549290ab58729, 0xab949290a39492909b9492909394929, 0x9bd4929093d4929083d49290bb94929, 0xbc149290a41492909c1492909414929, 0x9bd6929083d69290ab1692909316929, 0xac169290a416929094169290abd6929, 0x9b58929073589290bc169290b416929, 0xbb989290b3989290a39892909398929, 0xb5209290a41e9290941e9290ac9c929, 0x829283107a928310729283106a92831, 0x6b12831082d283107ad2831062d2831, 0xa412831083d28310735283107312831, 0xbb548310b354831073548310b412831, 0xb4148310bbd4831083d48310b394831, 0xb4168310abd683109bd6831083d6831, 0xb35883109b58831073588310bc16831, 0xb51c8310a39a83109b9a8310a398831, 0xbc1e8310b41e8310ac1e8310a41e831, 0x9b949310bb5493109b5493107354931, 0x9bd4931083d49310b3949310a394931, 0xb4149310a41493109c149310abd4931, 0x83d69310b3169310ab169310bc14931, 0xac169310a4169310abd693109bd6931, 0x9b58931073589310bc169310b416931, 0xb3989310bb589310b3589310ab58931, 0x729283906a928390bc1e9310bb98931, 0x7ad2839062d28390829283907a92839, 0x73528390731283906b12839082d2839, 0x73548390a4128390abd2839083d2839, 0xa39483909b948390a35483909b54839, 0x9bd4839093d4839083d48390b394839, 0xbc148390b4148390a4148390a3d4839, 0xab168390a31683909b1683909316839, 0x9bd6839083d68390bb168390b316839, 0x73588390bc168390b4168390abd6839, 0xab588390a35883909b5883909358839, 0xac1e8390b51c8390b3988390b358839, 0x83d493909b54939073549390b520839, 0xac949390ac149390941493909bd4939, 0x94169390abd6939083d693909316939, 0xb3589390ab58939073589390b416939, 0x9c989390ab98939093989390bb58939, 0xb41e9390bb9a9390ac989390a498939, 0x83d494109b54941073549410bc1e939, 0x83d694109b169410bc1494109c14941, 0xb3989410ab9894109b5894107358941, 0x421820003a1820ac1e9410b518941, 0x621820005a182000521820004a182, 0x6b982000639820004b9820006a182, 0x6d1820005c182000541820004c182, 0x5c202000542020004c2020006d982, 0x6da020006d2020006520200064a02, 0x5b282000532820004b28200043282, 0x542820004c2820006b28200063282, 0x4c3020006d28200064a820005c282, 0x6d3020006530200064b0200054302, 0x64b82000543820004c3820006db02, 0x5c10a0005410a0004c10a0006db82, 0x4328a0006d90a0006510a0006490a, 0x6328a0005b28a0005328a0004b28a, 0x63a8a0005ba8a0004ba8a0006b28a, 0x5c28a0005428a0004c28a0006ba8a, 0x6da8a0006d28a0006528a00064a8a, 0x6530a00064b0a0005c30a0005430a, 0x5438a0004c38a0006db0a0006d30a, 0x6d38a0006538a00064b8a0005c38a, 0x521920004a192000421920006db8a, 0x4c1920006a192000621920005a192, 0x542120006d9920005c19200054192, 0x4ba1a0006d212000652120005c212, 0x5c21a0005421a0004c21a0005ba1a, 0x6da1a0006d21a0006521a00064a1a, 0x64b9a0005c39a0005439a0004c39a, 0x653a20006db9a0006d39a0006539a, 0x5432a0004c32a0006dba20006d3a2, 0x6db2a0006d32a0006532a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x40006dbaa0006d3aa000653aa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0x104000000f4000000e4000000cc, 0x101400000ffc00000ff40000010c, 0x1044000010340000102c00001024, 0x110c00001104000010540000104c, 0x11340000112c0000112400001114, 0x115c00001154000011440000113c, 0x123c000012240000121400001164, 0x13440000132c0000125c0000124c, 0x1374000013640000135c00001354, 0x13a40000139c000013940000138c, 0x13ec000013dc000013c4000013b4, 0x1574000015640000154c000013fc, 0x15ac000015940000158c0000157c, 0x15fc000015e4000015c4000015bc, 0x176c000017640000161c0000160c, 0x17940000178c0000177c00001774, 0x188c000018840000187c00001874, 0x18ac000018a40000189c00001894, 0x18cc000018c4000018bc000018b4, 0x18ec000018e4000018dc000018d4, 0x198400001904000018fc000018f4, 0x19a40000199c000019940000198c, 0x19c4000019bc000019b4000019ac, 0x19e4000019dc000019d4000019cc, 0x1a04000019fc000019f4000019ec, 0x31d000000ee0000015d00001a14, 0x1d6000004a5000003fd0000023d]
private def sub_c_0_0 : List Nat := [0xd2588310000c798fb1e000c8cc4b2d699b3ba680000bcb7a640069665196c0000bbdb968006966317b40000b01ac4800696d2ec4806800c6402c0680b0018cb2e00bbd802c00697cb596ef6000bd97aef5800bd77b5a95eb, 0x39472800622d288d34e000d25888700e000188b4a6974648c800692c45a5c6fe9b001a57116973918f800622d288e311800d2b88711e22001a4b10621c4588400692c4188710800c41a5b4b97e2fc00310694d2e58cb1800, 0xd44003232acd415d350800017a8350000d28a6f50000016ab156000d28ab1560000166df4f800c406dcdb800c41a54a694d0018834a1692d2003234ce2c65faabe23a2b28b4ee9e0018fb4da321c1a70e5464d3a0034ae22, 0x61baa354d9dd540034b321d520034b313d500034b69761ac3400692d2c428850000164d753800d244d49a800c7da6d19623d49a9632ea6001a57111cdd4a003496221c9a900000b4b7a8c00622d2e96d2d800d25a5b4b909, 0x1a5711621c4b88400695c458871262100002ca9eae0018834a9532a6000a0eacd5a000ad9779adab000620d2c5dcbb800c41a50ad95b0018834a941282003491322640034a296d56003101b3366003116974b096000646, 0xd2e92d25800d5a507586b1d64000ad9779afac4006aec4b898a76afd60000e71ec947abc00695c487b0f6000d2b888e71ce0018834a94e29c000059d4c4c0034ae223a87500000b3e789400695c487ccf9800c43a5313624, 0xc37546a9a8fad8006224ba974006224d3ad400692c4439472800c45a511d23a00058116cafd680031169445a8b400620d28580b0000ccf72ae65cd681734005cab96d06e5000cced05a08004b1a8f5924b94facc00622, 0xc49a5d6a2d400002d4a6bd001a534ba9452800005ebcd780034912dd7800005928d76003496972504a00000b01b96ef6d47d7400005ad7d70b7a936b90018916f2de001891776b80018934bad75ae00323258d6a9775b6b7, 0xd7a58f5fec0d87b1362c79d8c00005a1fd8a0034aa1f43e00005a11d880034ae97422844006c1395b0a506c30018834a949d840034ae243cfb04004e0ab27b3600005a9afb5ea8fab3afc00694d2ea3d47800016b5f5f000, 0xd6a9616a6c85b349b64800c48b656c800c48ba364000c8dad52c25dd75ae75ba3ad77af353ec6d8fb01566a0925b1800646d4faf35dec4d8a8563cec700002d0aa15001a550aa1500191b53ebcd77ad52c25dd75ae75ba3a, 0xc483c879000d258886d8db001a033766e0018834b18430800365b0d625b3366ece001b1106cf2d9a0034ae9741a83400695d2e7ff66000d2da5d7fecb001a57121eb3d6003496241ea3d400646d7aab350492d940012ee46, 0xc43a61c1b83001a4dc7ed00018874c39576840714800d30ed314000d31885cae270017c34c629c4200312694be18a2f8000c49a5310e27be00034c3b3766002f5df0bded46f78001b63c882d13d9e0034969620a41400692, 0xd26e4b6c000c558af69ed4dabb59efed7000e0c48ed6000e0c1f6d5000e0c346d4001a61d3ed3001885cb62b0017c31662a0018874c5f0c577c000621d317c3155f0000e401fed2000e406bed1001a4dc1b90722359c8000, 0x2a9b7c0069875ceb8006d1db1b4f6a62ac57b55ef893dacf4de13d478675f6f000c558af69edcdb3b6b6c3de12bb74003831adb700062ac57b4f6bed8da3b436cedadb6f7b6b8007062436d8007060f76d00070619f6c800, 0xdca457730ea2abb836e800c42e7b73000d30eb772800c55b8b7198f3aef5372000c42e7771800d31885ca6e2001b77686d1db1b4f6a62ac57b55ef893dacf4de162775c45475edfdc1b8400698c42e4f70000d31885ca39d, 0xd26359c906c726254480eb1fcf55daa76322e3b75000707a4c6b3920d8e4435841084f93748007baf3121ee8000e4035ee7000630896e0dc8001c8092dc20031562bda7b77686d1db1b536abdf127b59e13d3dbdb84c7ee4, 0x7c8105213bb7a27d5e16eddd800310be476c908abbcb73a44b76800707a4ef838671e359c90956644508bbc27358b0eabaa2b0645ddb8e2e2911c5eec000e0f498d67241b04a8903b07ddeabb54ec645c76eb001a6310b83, 0x17c316e2edde0034c621707a4dc7b8b1ace484aee87761b1c886b120fa41ebe4484f4375b93dd9bb9da8fe74c3b07fbd1dd8000ac191734e148beee000e0f49b8f1ace484ab910cecc9c36ec70ae28b91917169137406b, 0x121ba5f483d7c8909e83bb793bb9caeea792001c1e93c43a61c78d6724255c5ee8dd2eec36090755ba9caeec793baf76bc9001a4f4c621706e3dc58d67242577406c755ba9cab910d6e4c483bb7d3bb01ee2fddef0b76eed, 0x1a61d63ac001b77156d7788f57699d84eef09ea6e5dc3bb3686d9dca00315ee1da1b69ef6dcdb0cccc66e4dc0e2f71957c4e3add73a9dce3f9f23e3484f25e83d94edbb000383d278874c38f1ace484ab8bdd01b1c886b, 0xddc561f6b9a2e4e39c28ef1de0036e6e975ceedd70002ab89f716d8dce7ddf23a87c63b5213ae79e9d9c73d931ceb8006dcdb010b6d3e9de000372bacdbb8ab6bbc47aa8a0aabc3c4eeb776800c43a61e998c728eb476bad, 0x7bdb736c095776f77738ef7c67ddc33be1fd89ce015876c3bc006d0db9b61ef0957bbb9df23bb2e1b89db0ef3eee189fe27ddcfb4b938576e3fc77800da1b736c3de12af7773be42e0ea1213b6dc4eede7bca75ce189fe27, 0x27fbc9caba27101a00abcede69d9f5b8d2e9bcc005f07078874c6f11acfb01f396742f831613f0d09d9cabf471a643798007061001f3e0de4001c1e93720359c783f080fb378800d26e0c200d671e10000390082eb8006d0, 0x71e358486f4deae89e693f4edbd9c76f3001a6310b93740e18b9156450f077b000d26e0dc8b921aee3c3386c7c5bd4006931aee3c208427d7bd0005f0d26e434c6217078934abe8774e85cb62c72435848ef171efb1d0069, 0xd0f75ddef902af1f7d000707886f83df79c0f9cb62c3adbe400698c42e4dd0170df0002f8621721a4dc1ef372d8b09f9007400fd5e38f7c43584806779a9d8eab8e78dbdb7b800be1a4dc1b90c42e5b163a1774fa3798d7, 0x201bf400698c43bcf7bb94df1beb7defcdf400310df0d26e41cb62c725bd435bcd7ba75489bc67e2f14fb6fc001a4dc1b9172435dc789012afa77d800d3188749b907078934aef3deee537c3961ac245c7ef10d2f6df0113, 0x320e577b800be18874c383d26e4379b96c59bddca6f8df4104b9abc724e306b09148a3adc7bd80d3bf53b1d67b6f3de391302c05800383c438934a8d60d0f7dfa03e202e59c481602c001c8621d301a5d93e007e5c5d0bb4, 0x78ee340a9742b1bddde6fa0017c1c8693d31885c1e24d2bbcdcb62c02ce55d10412e6af1c9388728e806b0911faf6df006879dbe53b3c771a054ba158deeef00b000d277c1c1e21d30359c789372cf83160684ecfd1c6913, 0x71e35b7defcdf400310b90707a4f12695df4059ed6f372c1055e3927ce3583411371e24f7cbf478ef200aefe0017c1c8698c42e0f49e24d2a059ed6f372d8b1caba20825cd5e392710e51f3ba01ac1a07eb8f126f3b7ca76, 0x7ae9d9e91fb1fee2b7b000d3188749b901aee3c9fb940d61b07f3e4796f8d21170717bcc005f0c42e4349b8372d8b3798167b5be9d003f578e3c6b067df6f353b1d571cf1b7b016000e4349b83df405b79efe7d244df383f, 0x7a9bf920ba57d845c1e80071cf60c8efe0017c1e262cdf47d4eb3ce7566477e000714f208befa000e4349ef31aee3f7b3dd12bbd800621721a4dc1e981aee3c6b13f728f79de3eb0ce1b1d3bb47ba70089b8b764fa875a42, 0xd30e4dc31713ecf8f79800707a4dc85f0c581046bb8fde8241f40427b8ee81eb863ec769e79d51dce69ea000707a4c6b39208490df19da001a4dc838327e35dc78d607bbcf7b041de8e91cc09012af31f80ee0ceeab7e1da, 0x7077c310e9877635c20ef471eee9ee0901ac109f83c40cf8b1ea395de6e787e9f6728e90e06fa71689d21bbe08200349e98c42e55c7b9e7c6e2cb8b9e001a4f10df0706359c939973c10921e2d7c78b833e2f7c0e7800621, 0x7abb4f686dcdb3bc36c0efdd2eb9f23957c6eb5ca800da1b736c3867723f77139e3187001ee2775a00310ba173c0036e6d8c558af6d3dedb6255eeabc2e389c20bad72a00310bcc7ba059dd3d40820f5ce228082001c8693, 0xda6f6b17eef759b5df73c23eceb0003d4dc0f547e913dc589f73157dae0034c3b27aa000c6e27c5040089edf7a6f5000621738f4c006d37b58bf77bc47e07e5d6000dafb95cab95000f4dcaededc2e54006eddcaeb36eed7, 0xddfb91f73c2dbc455e23f03efb94006d37b58bf77bc27dceb1f7bb3c4fb98c79f77e1b78006d37b58bf77bac787b79d6000dbdb8599ed07e1b7373ed8dbc001f76d75f7b41f86dcdbbb636f0007202536e8007201a76b800, 0x3acfbc006d1db1b48203e57b4001c8069124f29d6000da6f6b17eef758ecdf7ee5dc7b799998c788fc3703d52ae3fb13b33001b4ded62fddfb9771bac7deecdf73c2dbc8a0aa3c4dc063c7f628dbc001d63ef767b4ded62f, 0x72aea1e8a7675ef58093b82e6048001f71fce236f00072accf6a3e57bef2b6e3ef750f45f81c04ed89dc6bd6024ee0fb9017127d36fbc422bb4c00620d2c0480900072af45e82767e0001caa457cc7ddccbc11da55b6fbab, 0xdaaf7c0938c75e7df6f388dc0703713b722af1369a407d4e8f728120018ab77e2fdabb51ef917736758ab3abdca001c6bd6323b4c00395798f48c7a7676ee35eb19175e00199ed8da8f95efbcada7b836f3e602491409000, 0x7b8f69f9be7772ebf69bb7ddbb7b703ef380e31f78007ccee0b9eed000e576c3af772f2b6e6d34ec901f519170845dcd956dc1b79e93e648bb4c00040dabb73686d6126f9dd780072accf68ed8da9b7370bac794f69f3bb9, 0x7d7bd800622d2805c0b80072bb476c093daef6f693af0247e5c4100dc4e94766e0380551c63c27de759e0ed3000f29dca437de00199ed1db1b50093ef126fcc0900072afcde73df02c905f9800024ccf68ed8da8f2b6bbcb, 0xdfce35c224022efac0b800322565f8b89203bf800395db1b700bb8c2e3bf9c23b520205c001912e8faf7f0007a4f9921ef6000e5768ed8667b51f9893daef6f693ba02cebc096dc4ece3769be6dd005f7b38cda6000ba190, 0x4ec765c6b9b1d9b80e015576ef04c89747d405c0038cdb0fcdd7edc756f48fbede711b80ab3c1737b4dc23a32e9b4c0010122efcb6980072bb476c333da8fcc49baf025b736b8167b7b49dd6d3757bd8fcb88200e940bbc1, 0xde25c44938c79490c49000d26e0dc8621d30e486b38f0d224449bee794f6df8868487ba01f840718400b8ba5726ed476191756244006d1db005df9ed676e001ca812667b476c6d4db8fcdd789302ef2ded2777b6ee5c66d3, 0x72fbdc1f3df0d0e9dda27671a560ba3be0d00034c3b471840076bcb756001c8693707a6310b921ace3c34b88776245e46f90d0e9dd96fdc5fbbc493e3480e35e7974768e30800eb728e75cb95473a001c1e93720e486b38f, 0x22a05f78ed60d2001caed1db005ddbed6da81ab78be07abbc9ede2f77bbbcfdbe3480f35e78680d0000343cb7669dce038c0d00036c3d473afb4ac38c7569dc346e30d0001c8693707a606b38f7961a5141f97de24dec6f1, 0xda3b608a98d02ef6f6b06a7e6fbc006e2381b8368ed87645cddd91331ef6c0b86adacfcdf7000da3b61cf6d5757b85eded70d4f95d9000da3b600bbecdaceac006d20d056034ee274863cba3bb0d20009fee0da3b60b8bbb, 0x3f4f237c9fbdee001ca868dc3b476bbac7b7b4834b8cda63af7139e731b80aa3d3dde7d317869001b476c6d72018a36a3b7dc2455d63dbdd1b4c001580d2fb89fbef746eecba3ee001b476c1157de05f78ed67de0009fee0, 0xc56ee76aedf7bfb836b0eb0241a4006d1db0ccf146d6dfaf6f793da77a7ef7f00072bb476c06a1fcf69e73df7409077e800c42e81d000072bb45c66d827e45476ef7da87d1e8e2b7a6905efed6024f10ec6f7000ccf146d6, 0xdb0ccf6dbde085b6b7f3e2e01b9dd9be1df03f9eabf1319c0400390dffc00006931aee3f7a3e20d61b1f96ff001885d16fe0018a313e297ddb70366d8dee003683847121a5f7000da2fb9c6068dc3b6034ef7dfdb50fa3da, 0x7a7c20006e276640383800da18a3829c07dfb8b830007baf30ba24671bc14003de667c07686d1db1b5b793e3e07b4b78bed22a459d2704001b476c3e31245c449b8c79490f81800667b476c6d6daeecf7e9c0c51c08006dc, 0x73ce60aa3d3dde89f17bc1da8055f3015001a571201502a001caee2da2e336c6d7e11b85d63db1d7b4820243dc0e79cc3a52a8f4f77e2fda8f99ef90122efc78400072bb5f68b8c1ddb600b3b7da98bdeae29ddef3f6f8eb, 0xe03b4368ed8dadc0b82706e0e701c60150d1b85e5ef14eef81e7a400d0001caed1719b6199e28dadbf5edbcada49ddf23e17a090034000da1b4f843847121a00a815000e5768b8cdc3b636bbacda6f6c75ee2da410121ee0, 0x7163af8480072af31e96dd483c0380000da2f7df33aede8f976ef08e100037038b7abba07ebea74a45384000721bd37a000e087edc5706001b81ea8ffe080036e6d8085b6b7af0200189f146f70d1b81ea8fedee001cab33, 0xdb0f95efbe62e7b5b713a80243ab86800dc04ff716d1db0ccdeaed60d43f9fa3b731fc30003d5dc0ccf6bafb1fbb41c5edce05b6f6c3bce0dc23807094efc2b7ab9e75dc2c00395c5e90777bd1dcc3f7716e32afc28006e0, 0xdb9c0b6ded87781b383708e01c253bf0adeaf85d7700001b47866d8e1fb738780072bb4368ed8666f576b6d70d4f39ed3b74edb85c6f0ee1e00368b88c4e5636c3db773b5caa9f7dc1c376abafdfcfd0ba190779c38006d1, 0xe300038a6dae2e0000b3dce2c0038a6d9e2a00368714001c49dbf13001c476a712001b6368f110019c72ae73e20002f7debd00af95ff0ae16001d9ef7e11c28001c0e0dc2000700e1fc0768706000f5770333e17c3f6838b, 0xda3b638e3e3e07b48203e4200f75f3115da9bc599ed6e3800368ed87bdb5c353e4da4e81d1ed5dca459efed622ef11cd9553ee559dc71c000f75dd9f7e3600368ed8381b88203da2e2401f371a001c6373f19001b636e6d0, 0x20001c53852adc70003deda3b436db3312bb88e038b7c8e61d26e72aef75e66e844ef10ed3be02604c00695c4804c09800db9b604aedb789be913a27000703716d17dfb636a3b7dc3c69edbb9dafc6f8e3b62e9c680013f, 0x85b6b7dbbbe3fb778d00002cfcb8f800da1b736c3de1dfbcc4aee9e3afd38f000db1b4477bae7c8f78b88137c6eb47e955e387e1d1bc822fc74006d8da23bdd73e47bc5c409be31faeb779ba3e38ee8086f3001a4b4b010, 0x2e9c88006e87cc640ba3bce1a001dbee17b6ee76b9553efb83869f7000e57686d171189f6c6d5080ebf906fe4ece35e69583205d1f1bbe0d47ddfa721001b476c3af79db50356f2e40000e06e227fc6b68386db85576c71e, 0x128f7435800da3b61edbd5dc224f6a3f3e340038d117da1c7b6e6dadb1bf821117001c6b68ed8711b736a72176ef7cfbee17b45c76bba67e245f9138422e003686d1db0f7f6b012c4ee20fbbdada4561c4f0d22e7e5d33bf, 0xdc005b926dcdb1b477386b716108099da001b736c3de12af75e63ae3b4f90098fd0260000b117da1b476bee1db1c69dabf1da810391990e44f7c48f24000e0f49b90c42059d106b724359c783f7424008abdde46001c806b, 0xe2fc64ed3dec4fc9392f26001c6020f25001c538c095e480008bee03b5c936c6d1dcfb41c5813db4768001da22fb836e6d4dabb41dbed7e49b85da93f7e3c8b92000dc445f68ed7db1c6b6a6d276ee60c795773bc9000117, 0xe3389de5f2d485cb800714e5bcb4006dcdb0f7809be3db625774f1b776ee5df158754edb96157dd8f0f9680072a75796000e300f795800e27c9b93f15e3fca795000e51bef94800db9b4394000e30ebb93800e27c578b3dc, 0xdafbc9deee27defb4b883e07c00349b83d30359c7bdb126e9df003e480f7dc69fb2e8e25da10107c00310199332003376808a532767debbdfc2f2af10b30c0180b33e5dcbc00713e4dcab8af27e2ef7877f24dc0e2deef2b, 0x188b4a01803000368b88c4e5636c01776fb5b6a06a205bc7793d574c554ba3bee6000370e27da3b6199ed6768f7f6a840de4e81dced7dbcecdfa18f76800313ed1db01a8816f27aaf6dd317176800368ed8667b58e03b3, 0x78bc89da000da045782901708e2434bb4001b401f627c52e11c486907c003686d1db0ccf6b1c0767b5f793df77a7edc483e769cc00c38d07c001caa76da2e2313ed8666ed36b3b7757bc5ec3bd0d5c69f00183f6555df018, 0x80ebf903ea7e89d8c838d028003686d1db1b51dbee17bef9b6b1713eefa9edbe7772e21ec014dcae240a000d2b8900a014001b7de21157b0001caed0da3b601f6d476fb84e06e2768e20aabb9080f68b8f237cc900fd38d, 0xe55e73f44ec641c6ef2000f6ddcededbc0036e6d8da38a40011776845c006d9768051da000da1b476c6d4381b880a629710554fd6df77c050006d27b4efcfcedf0004049f900746f6b1480072bb4368ed8da8edf70814, 0x798fd075ed6024f4800395da1b45c46f2dedc89c6a76480f4b7f24648c001dbee1da3b6387174080f9b9100072bb41dbee1da3b61de3ea2b0101ed38d7589db7b6f6000e57686d1711b63793afdac7df91012dece353b6f2, 0x1ddcd1cd3c43b676c000ee3aae6b9a000db0e336e6d4dabb41f83df4efb5809733001c5374f32001cc1c6731001b479800022fb80756f6717c8800629de5bd8006d0da3b636a3da76fb876f24627ef4b7118fde400368ed8, 0x2ac5c8c8b867be4fc7fba51fe0039c172322ef79c000715b6373ed171cee1208ff780e18fb738001b63688ef75cf91f1f3675af00fb737001b63688ef75cf91f1bade6bcd80015670bcd4006d8da2e15dc1f81fee19c2800, 0xdb7c07688efdd2f3020bdfde789ddc1db322ea82080072bb63688ef75cf91e63dee3b89c209dbe6e90c7fbcfc56e78fab857807d82080070c4489fbb9c4e5c5c280072bb61d72431fe3fc00627db1b45c5ee7754f3f9c385, 0x72a9042080072bb736c6d17bdb6c4a84171604f13ba53b69d9d4bd9dd404c00627da3b81c58eb753b9c7f3e47a0f8d213a5001b736c6d1082e2f703de12a04f74bbb7dbbb9e4baadd7ba9dcba622804c00395db9b61ef095, 0xd26af1d113f70e0fdc78d6724e50b839f120f184a3dd2023f9da890001885c1e93578e888b13f7d2e1c4803f71e24000728dd5ba8006f5df6f7b75000c4fccf68ed0db4f7809be412a105d70ef7bae2f84ba57b3bab74800, 0x488e85c703f4845d433bdd1fc1b1da83f001a4f4c621706e4dc8b921aee3c4a095227bfde5bc50ce7d9da8670017c310e98d26e0f162bc7444fdc3b9407e5c1c7b8b1ac911c938e2ea240eabaa0d819df103f001a6310b83, 0x1dbb8398ba9e2ae1b996e9e37bab94ba007ef35f8bed0ce63848094001ca1c7090000e553b067001886f8693080e45c90d771ee5b16042debbede6a473aae381f97207e00349e98c42101c93911aee3c213a272ce4dc593f, 0xd01b10bf0d6b3835e79201401b8c8f907cedcb9e1f0a0f2c29fee033aa358003900b8754003830f21e400680bdf7ad7eafe667cb86b800bdfa0385cc0b3064c4aee21e63580070a129cb8bc095001b8b973a8e4589c9f915, 0x2fc7af61ca08cb37f626ce30972b4066ee5e666f5defcabc406b4724ed67385d98600c0599f2e1ac002f7e80d8835ecc4f2402800a06e389a91f85094e5c5f53b0004883c6e568048e003496241e0910005efcdd7af38e74, 0xd96e45c9000d7cb056a59872200312697582b040000b4148690fe5bd52e3e7da1f001a5984b8f001a550d21a001a550520a001a57126973cce1c0023ac8dad52c25dd75adf5cec9ab3b28850f5d40ab35eec639c396ab526, 0xd2a720f351572c003496241eee4c00692d2c4308600047591b5aa584bbaeb5beb9d93567502acd7bb287a90a1ace1e329eb29b45a5121fd857aef7cdbcaae4ae5680cddc4161d98600c0599f2e1ac003402c2587c2961800, 0x17c6f7351dd60028aca12fda4c0066ed01cbdd15ebbdf95788300602ccf9762c000510bd9609b2e8800620d2c5ecbd800c41a54a2144000e59d0ba100191aa3cdc214600a6c64945b05d0800c41a58c018000188b4be24, 0x676cdb3466ccd79ac0066766dbb800336cd19a99b000d019bf05000c778f71fe09c8380322e0000182705e0900182b04b6fc12002e45c770391000635b7390c0000bc678d000633c698cc00641c8591321000c8190f20e41, 0xc660030536fbe79ada3e6c6b6cdadd355b8187719000bab8cb19e35c6d8e30e800c3b879bfdd50019b6e05c0000cdb1d5ba0016eaeae6766ccd8006eec1383db7e0cbe6da335b476919b2f3b5bde600338672b9f9cf36000, 0x6f36dad9b7d0060034037b6f0cdad9b736e570c02000c016c34000300982ad4ef3c798cb19b7ddf6de2db5c0b7d9bd9b363be6cedab5fb006001a0e6dcdeda9bcdf36779adade6c68ed3afae6f000de1b8dbedf6002d2640, 0xc21845bee1000191b04f1dc81c7400646e3b8ff8e800c8d8f78e800694d36ef6ff0019b740e8100170dab5bec64dcee1800b856fdbfe320016d6d937db86001bddbab8ce071ae37c72d58005a9d0190f220030096f9b9b36, 0x168ff32800c45a511fa3f000e40698d3001c44650ca000e404d89b001c6050e64000e40508a100199731674cc998f31800ced9df31000cc398b3080001798b31000017987308000179772e800ce177f99800e3b84308800, 0x41a869094e7e7a0034aa1242400092f3b26524b9e000d244ab9d800d25a5c92925001a51532a600002f9ba614b60372ddeda8fce80000b4c3ce4006224c29840000be6fce0006224d9cdc0000b1d39dc00692c443a474800, 0x5dcba290ae800188928a5100002fa0c9c3546de52742001880d51aa00002f5c2dea35d0400695c48777a0000d2b888e0f3f001a8f9ef39e702e62373e000e405c8b900199751e77c4dce39cf3ad73adb6028fd56a9b9e40a, 0xc41a50b2a69001a574be22d2d8ece6e4bbd894f2665cc9a9b134b095d0c858231862750129800c49a566fd583cec8400696612ca190d4061200311253e8600005f424a29757449a3386dcd9caf5dc0031019c338003122cd, 0x1ae75b6baa2eb516cec8a4dd1000623d49a962eb28001a70701ca8b8c840023a1ca73a2f31800188b4a229452003496221b0c4c00141e7fd01642ee00002d77623d6bd0d29a69d392656f2d94d948564000c48b2136000, 0x23000005f484a3d07a4d1e01b96ef6ad45b3b22ceded001443a0f4900002d84ae8a1dd200000bc47a975af439aac27a38002a65bcc5cd7e8c0031069631662c00620d285bcb7800c40648c90006268a525b18642ca3a2745, 0x8cfd0400379c239904d8ca1a7cf9777455901102370acb6001c804608c001c1844088001645ed2b6b200000b5905dca0992e8dd1ef6a3a1ca7392ec5e9add248c18522314af6800d25a58889110018834b18530a00349118, 0x88110000714e3030060000e2232064000706320640005ddd1564244e9056e0d6aed3f00dfb6a7e9000177745590913a3b216510ea1b0b9e90003a0aeebdac63a3800488c4ef6ded00002c74a3ae83d040000b3a88fc729ce, 0x642ca21b748000e0c628c5000e405e8bd000bbba2ac84896f9bb5a8e90320604400ce9bfa495b2efd1d90c3aa7996b4cd31e8e0029bd3c1154f0007141142280041ad5c6aa01bf5d79d240000b3546a8003954de9bc00728, 0xbbba2ac8489d1c5e8c5e902cba515be97d3215ca7e8e0034f9aa8570ac001b334b0afa6000c40694d2800016650d21a094fd2c00620d2e680d0000c41a5cd21a40018834b9943280012c6b54bb11ba50007062c859000, 0xe8f99751e77c4dd079ca61e75ce3a774fd73ada0cec0172a3d536ab86d05f9e0c5354666293f823066400313e9fd3c0000b3a83a51ff3f45317fa78002b6504bbf4de9c00332e269afd340000be6e9852d9a034a6ce5b261, 0x6997d5a2b5bbdf7b339379cf38473365dcbf98330e63bf19d0cce783320031a3416ad6f9b9dc26ff70f373367057277fdea66f9c2ef66c67ad32fab456b7999bce79ce5846f7deccbb97f30661cc77e399dcccb6664cc800, 0x8a5144941b7000680d9c1fcc200005deb465a6f1f24b4b6963a5e5f241144a21608c398000621d3114628800d2448090000810ff4a6e5f000e405a0b40018d1a0b56b7cdcee137fb879b99b382b93bfef5337ce177b3633d, 0xd45447a3800d258934b8f4ccc00005e632fc650d21a08107af52a1fa2ab056bad4980b5c00620d2ba5ca3e6300002f305eb218e4f5212026a4cb309b72fc650d251589ab0481b13a1c4d400692d2c40c8180001707cce1b7, 0x6126dc00694d2e9ed3d8000164949411a4228376646dea4000a0f3fe8126fa88008e51b4fe2d7001a54fe1fc001a4b4b91a2340009ae60bd6b5f2fbfd70e673a845126a000791051b7d1c905112fd275fe99cea00034de66, 0x17a6f336a22344a092d15c4755d4a27b51f2194a00089b148c973700002ef5e6026b99ba81252504696b94e36f1362919236e00005deb26a46894125cc199ba82d73d8738a7751435d4b5116f34917cdba7bc47cdfa1cdc, 0x738f614e937d400074fe8291081a62a1f26cc2e6000098b64262001d079c6a3934610d9d0e937b2d6a5154c4001caa6236e0005a0c52504d40000bbd79809ae662344a092f5036e750a9f37cc3ad7a1b095d0a5094000, 0xc6bd580039015e2bc0073836fd3faa8bb18b0dbaa8007062ec5d800c4d9dfaa14132864a01918235147aa800e9fd0713677cc0fe201f404c5d424df532d5d5000620d285a8b500001662cb7ce08ce43ba9800d25a588710e, 0x16c2584800c4492124000875ad7ad41a831a7fad80039c3951d634282650c96ac8046148c11aeb3d6800451ead14fabf586f0da1b8dd8b7b7659cf59001beed4b696c56fbac0006c2d4db85f6eae00310e988a714c005d4, 0x8c2583ae0002502bfadb13e7e8a525a48630ca184ae8eb9d754a4a1d7ce1d6a75ea423c8f14518c2583ad800d2b890f11e2001af560a7bebdd78006be5a8a3eb175e001a7cd9c21eba000059a4341087ae000016ba174000, 0xd5dd77aff608150c4c2f61e80fdfb1103eb4002a9510453d880000b1f9d8400692c483f07e00001654cb798b9c1d800000b2dfd7c0000b317d7400313e7e8a525a48630ca184ae8eb9d754a4a1d7ce1d6a75ea423c8f1451, 0x112000a095b631d9800761c4bd4e01c1a283d94001ce1ca9611d244206463ae6beec3897a9c72834717b1994ec8000f114493bd8c00695c44714e2800a414438ae996674db6df5c001c536dedb001d721d23a1ca73bad41a, 0x6c0d800714de1bc000519a8bc0916d89b120038a702e040034b2fc5f80034f9b394fd900023a4b073bb2765ecd06baef5fec0c3754889115d9fb4519af81b2be000e31c503606c001c637a768000b5364515ece001c8089, 0x57aab144f15ae55ec00694512a240062457aaf40000b223ae000611ec906b5775debf4f17e57bec362601c9ae815ec0000bd7162400611b13c90456dbd8145f782a606db2030061af75ec007140c2184003900c018000390, 0xeb9d7000313453177ae0007060c41880072a758eb000e510ca19000ec389601d7c001846df37688019d37d7ce975ed2210323046bae451b12648ce49aaf600308d7b28256cbbd3cd71a6601d36c4bb17926dbeb935599ef0, 0x45232201c32d708844852ea32eab9208adb6564def65de139510800ccbd7ea04af2f7d94007150d818599d2ea2fb6d278897af4b800379c23a9c641d6c57c5c18841eb804d10f1570dbdc9e708dc48840071402604c0073f, 0xe7f5f2df37366ce0ae4dc26ffbfef5337bde92064379c22887576c59cafe0ca1928a327c79221000d06e6248453ae353d2eeb94928caac57bc936dd67de139400341b98c4f9fd7cb7cdcd9b382b93709bfeffbd4cdef7a48, 0x1faf6f1700076605b716d77598b5f070722bba3168007ab89f7f3e02e38b4005f0c5b7c000395c5d8b4005f0be0001cadf0be0002f862dbe00038a52ea5c001c18bea5c002be403d5cfe0ca1928a327c794e5000d06e6313, 0x3ea4b292c8e1e50b80062191d2380072885d0b8003e1c5f8b40062dc4f8a383ee77c3be07f3d57c05c1f0800c4e05773edcdb1b9c00700e03b4387e2d3818b400700380ecf16ed0db9b637abae2e38bb80000e2ce79d0112, 0x9c67b236000b538d001b416ad6f9b9b366f3846e6382b93709bfeffbd4cdef7dc3cdd9c336672cf398b3a135eaac4f9fa48452c6184ae852939753867af8ddad4733eb6322976c5eb8a9944831c577c396216c5b1b20042e, 0xbead21b3f33bdfd57ad8c8eb55ed89f3f45292d24318650c2574294af888672eb8d4f0ba19220a42b53b3c6c2fc4d40049da265ee36000528c4f9fa296503c8f12bd8d9d72a8220d971c5cb22000188638c71000a9956562, 0xcdcd5adf37366ce0ae4dc26ffbfef5337cd99c339379cf3846e6199c1398b3a135cc826c651282500031a003683732d4b56b7cdcd9b379c2370f37382b93709bfeffbd4cdf3866cce59e4cce09cc59d09ab76b50cf6ef34c, 0x3320039d754e9c4d4007141a2344003831a234400379c22328698b915fcf5777455910e9220e539d0085c800e7cbbba2ac84884d757215d8b06a167661730e85c800807aef53ebc8030550d0b98624d4005a9c6800da0dc3]
private def sub_c_0_1 : List Nat := [0x66d70f375cc6f2e0b08e79b937a99bdefce19cb36733bbcd6d9eb4cbead1494368c137e33a678cb62e4688c026abb9100b9001d156444057a91137d7ce9256cbb992eccc84ccc9fe8836ce2a2d465a6f1f46144000005f46, 0x26abb910135001cffa02ee28298ba0a61ea3054005f16a4d22f735b000dfd9b5de250d2da966a6ce886f5345bfcde99edf569800333e6968a001acb58bf6884005debc0d4894000b538d001b416ad6f9b9dc26ffbfdbb5a8, 0x44123a72e551655ee15dfb001d2ba2f4b591d3215a4494fd20adc2b001a8f9cf3888d5ec004e5af73940000bca95ec0000bca739400646c9d9461748e00002f2842e00088217220001a5f2642e00088110000d2f92d10000, 0x6e7709bfeffbd2ddad45c3cdd730945b166e4d6f8a2091d397885debc0d2d10dfe250002df3736ffbfd9b33767b7aaf8b7a4417d647367181396f065526a2c862d7b5dd0ac9a800b7cdfdb38c0250d6e0a935bf631494000, 0xcb5aa29bd7b000884d9c2b856000a6e9f339d92008e5d4e4822942b001061fb6a4442003888b716e001c18b716e00332ea3cef89b9ca61e75ce3a7eb9d6dd3b60660830a3d536abd3fcf2269350016a71a003682d585cdbe, 0xb984a065135af76c5adc15e8ab212242b2b65dfb33216510e433dfba674c593e99a6e4a00065ad514defd800c530e61c80026acdef8a2082b23a72f10caacf6e98b7e8ab212242b32856cbbf66642ca3a269bc7d97c86531, 0xe5529252000da2df0bba5c28e1d41d82a36c33bfbd714de9e88b87e0038888b11600314c3f82a001c18a3146000a096a30a53b562c800182706e0e6dc4d4006340076a5a0b56b7cdcee1376b50dff7f8b9bd2d32e1e6e, 0xebfab8cc9037ed17f53e0d00002cd257b000504ad97732466564533626923b34afa66001641412b65dccc992a668e92c1ced6ac635624461baa68753deceb3664d3300189166acd001afac4d15a7a0021fcafe8694a1b533, 0xc47d0e87d379acc25742d46249eeabe500006cca716a6268a5fb45e2659400075daf7a7f06a294f10ae0c60e207a9ba1f63c9d834006be58344327000d3fd7faeeae9b44157e463ec3a9fb13f6489838006944f09e00069f, 0x1cff06e0d001abb12e26283d024e60d001837280e5d6b0ad221186272720c7613666722942b00194215b184530ac0060dca194f2800094f9458999c7eda9c9944dca600253caf4919440016a30a538d9e5085706122103, 0x33317dfd918c1c00299c2be7fd00fe653d3f83a0c22145aa253c6b5206ba184d50a6600215f3fe81d4306c1a939d8431b33c5a232f862b0739432996a30b3832980047439633e50000e0c1c839000e0c4608c000e0c31863, 0x881951fd867cd3ae12253cecd0a0002481b796f5c75d938fecc9669000921169c5a205dd7e49cd5dd7e6d65b001d8712c06ca8003aa60eca6001c18a514a00299f3836fd3e1b0bb147d530753300189b3be652b65dca0992, 0x2f7502a288a250003ae9bf333c557e3cda8022b9e800e51116228001911020d0674dfd7f4f9bfe01c564d3cd57bd0122724db75f378524ae48b78380070616b80000defc18df9bf000504ad977324b20ccc2883a9206d9c5, 0xa2344d896530014cf23601c0200308e006fd4cc0063b012024006340076a5a0b56b7cdcee1376b50dff7f8b9bd2d319b5cc2518249ae0f6d0d09a3b5bbd54cc640c514b94e14707627cfd14a4863111621067e7afe20eeb8, 0xc4f9fa296315f12424bb7d94f83c4283b514c917b888fe033eb8a8151845d450018a622444000c4f9fa2963092214445885075fc0672f7ae2a05451155140004b099c2b838007201302600070612c25800a4327d6a17b, 0x8891178a88a0cef37a30001e47895eaceca9440bbafcea13ee19c4488bc5433a6fa3bd100075febbab8a217b2c136b9f000b7cc4f9fa294915f18c545eba6fcccafca2750383c428891179e867a8a0022271211619de7444, 0x38a8b7a36549b5aef34afc57bd026ba7b8c283766c339cdd220af1211619de753c001c541bd72e900038a03706e000e2f44e8c0006da2d8c7d1000376e89d197e64e93a9621d5378894f222867a7800289ebe93a9621d540, 0x37f4f0538a4097d27a626f8810578974aa4ab7e8e7404895f137800e936a1a136886dd2a1cf15e98bbe8ef404895f3a6000e2a12e9274c000e5532f4a00095129436e92001caa544a8001c80a4148001c80a714e0029e0db, 0x324b220ac1d85036ce2a544a432b2a436cd30fd227664de000538a4e0fd264fcafd7c9624ec150018d001b41b996a5ab5be6e6cdae137fdfe2e6f4b76b50d3094009c8d825b4342c024d5a3b67baf51708eaeebbd7ebdf3e, 0x3245ecb049c582af689b12a2354d1942800127c792bd9385dd6451095fae072c528500012474982a00094601b538d001b416ac2e6df373b84dff7fde9c8c4d5a3b76b50d9eebb4cc12d09b4611012cdae65454df068ca177, 0xe2bc5eb975b00002403a78eb4003aad10e8091236f5500040d7e2d7a263cbaa800a3d2795ef4c0015029bafce9200214761c4a18d99e2d1197c31583987f5165796a30a53a7066900073b28545000510bd9609b50fc00428, 0xe0c5f2656dd0e05f000e2422f7cd02ed600388ef9df2003aff5dd5d91b04809eb74417e513ed2b3964a78514a16ae76a001368f1553a228cbb4800ebfd7404e4657bd0289afc333d6badf64e255cfad800e23b57b2000, 0xa272757e64ea4000004f3eaf7d7757646c13055a174921c6160e74c61a7b16a755d77dab15a65a2727482afc4658fa88740333d6a30a064170b216000b7c7895ed105f9daf8ad200ce2f932800e29ca05f0be000e545f0be, 0x452c60b518529d5026b2fce7a0035775debfcf8df9990c6bf289d401e47895e90e30afebb5f15115cf6b3d01e2fcb315c2c000027236091763160ab68cd3abbaed7be7c6fc31c2c474960729ceec1480791e24cb01532800, 0x2d48a6b176f000648bd960edb367b700021c61626f6d00128f9b8f8ed80039fb13452c6125863ca67887973d95f28cbd9603d83e2a04058bcc3547cd8d890ffb58390780df7576a001c601e03c001a4b120f81f00039fb13, 0x3d8a3e2f265001cfd89a2963092c31e531e47895ef6a625ae04676c2d4680a776e8bd06c7c0b2edfaf41cd921662341d590b200035eb1211e2d41e592b240038c0b516a0038c08f11e003b7a3aac48a4adc9cede00251d1e, 0xe4fca5328007201d43a8007061d03a000cd2c4f9fa29496c6329f61c4a18e2fe2d0737c315c2c000027236091763160ab426d16f932b13e7e8a58c42cb20ccf1688cbe1cf715caf072510bd96087f50312ec461a43a51cd8, 0xed4001c18550aa0005d8c586c9bc003954da9b400128c036a71a003682d585cdbe6e7709bfeffbd39189ab476ed6a1b3dd7699825a1368012cdae626f1763160aa65e0f0b3aef5f37e18e89afc0e81d7b1017eb7c55f471f, 0xcef899369b7e9fd1937d1ca3a29c5243625000313677c1cfe08c3fb80c5128e800b516a6bdf3e37f470640a5e014bb8af6a87127433ac1a3b470007288710e0005a886d4b851855e250e7b506793b47160d1c0003c8f1406, 0x8ce5a9ad800c1d89b3bf6accbd1ba0ea32885ee1fc0662446288f6d5a9449ad800be2d6d9bdb14ca001c189612c0031a003b52d05ab5be6e7709bb5a86ffbfc5cde9698cdae6128c8c02708e01c124d5b3b47bae99732ea3, 0xd6d23ba743fd813973028f54daaf8873c1371360dd7bee000313677d47997a376a6b7d76bdf3e93ab5160d1cc1cd6c00741e9fd3a4de0e000b535f16a30b5668e000e8389b3be65e8ddab0735b7f646082f6da247b07c44d, 0x66611031f72a1e9ec0e81b0df646c88007201bc3780070606c0d8007200740e800a3d58b32f720019df32e26e8dd3f51f5daf7cf8dff4e089d43a996ac1c3e16a49dec63ca397710019df32e26e8da8d10646e729879d6b9, 0x47e000059d43a80011f8e93a918cea000e9fd0713677ccbdd046333089dd4a095b2ef17c8c45221c3e287f76001dce4d8f8eea0033be65c4dd1ba0f4eee63e30749e57bdd00044d8a4463b98002d4614a74679c03e18908c, 0x47529fbb80048846189c9c8c5d84a2452eec00022046e15dc0005c9bd4cdec880012d9bb32ea3cef89ba0a6de9fd19ad8c5ee18249ae0f36e2edb3b4788d75c5909bee3647bb1922885ecb043f3a8c488c0f2a23db6892d4, 0x1f1de287d3708823199c2c001cfd14cd6ef0000e29e283b0b2160002885ecb07762d4614a74d9eec000b0192ef08e8729ce89bddbbb000eee5ecc94a7946c4d24625edb5028976a0c623199f78000580c91ec1f1137bb313, 0xef3de87290e1f129e51caf2ee36e9bbfb11818d99c2c00114bb98db231d9a57f7a000c4f9fa29490c6257f79001ddadf16a30a53a1622d83b9a79ef781181bd99817b21992e4c2c000538c296aeed0b26c9055f8fee310e5, 0xacfdf38bf29e3fc7c00714e3010bbe0007061b837000ee16fa16761d7196e14313e7e8a525f3d63194fbcca31e4788bd9603d83e202c62a81dec31038116f7e16000e220e01c000e22188310000c20dc453deef6003bb42c, 0xb7cdcee137fdfeddad4336b877305cde96984a04b26547f646166aeebbd7ebdf3e37fc7f5f7610c7517a3442ed527525f4930b278f6753ef61881c08b7be2e4007706837332df620de1b97e017a279938a9e2b63369b6a78, 0x2825dccc92800092d245118580004bf700ded30947496264a000762ec38949415b453d429bce04744a000185113071a600072025c4b800c4bd87a3545a81d257e3134524a11f800b0117d1d73fa6e4a0005a9c6800da0b56, 0xa8bcfbbef7e33317c81f7f001897b0f46d7c56d3c76920b236319e293ddee0e41912fdf800185ec3897afd45e80507a8f50ea7dee0e41912fdf40075f47e61586e25ec3d1aa2f3ed7da0741928112d3383875859da60ca78, 0xe93cf7c20004907169bcfb5f9e0c007818b6397b2a48a6f29cbbf82000438c2c5bf0200310e988b716c00625ec30fea2f4647f2bcc2f80001897b0e81d07d7cdfa3f251c4fbfb13e7e8a62f9280006148730dc4bd87aff46, 0xd89b3366cfb5f9e240022d2c10a3bcf880005a8a773d1b671516c62f0e0021473de7a000728f8a2fe180014438a78a4ff82000e0b0a5d4d7dd8712928f01e07c11a029de112c0e5f0a717b19280011ca7d905f0a000a7783, 0xec50092278e001b3eea782f18438c2f81f11aef57c62f148eb1f387cc7b3251f8d80a25f83c028d89132df8c000183c6f8d0000d844bdcf1a003c16cff0de1e2debbf11e2ce71eca2fe3000789f15e2c004628c2a3fc5000, 0x5f9d89224020c022789861114fc9f90005a86148730dd9f1cb5df8e45be3da641c7f3c4c3008a15e2c030da1f1c0038a0b01600038382304944f8b075f1e001c8024048001c18230460036790e8e5aee6d4e6f14bf3c6ecc, 0xac5d03c90004529e2904e63c5e44001c545b18bc800030a439f9751f1de4116e5b9cc91201089e27c54450377bcfc800185ea243ba65216268a783c5e804d3389f151140ddef790000714f1521f1c0008778e38a7f0f1513, 0xe8d1875dda100148783b4c839c4f8a88a06ef7ad0800161b011d3f2160003c1f49a81cfd7e4f27e400367b0d21c615f923a4b19435df90f2338fc973fe807f16a520aa5c1d7e3fa7f3dac3008915e2c03088ab422c0004e3, 0x38a8b7a3461d7a4a0005a9c6800da0b56b7cdcee137f172cdb7fdc3d0375341d91705851bb5a84cb730946cff19abbafd7be7c6ff8f8b039c834f614ea2f687c1f4ca428a55ed6216000116e5badeaf7c1800f1ca3ed0a2d, 0xf2800312ebeebbae1891922885ecb04d92d4a3fbbca7aa7d4589a29e0fdaa2ff8c11a1901d3dbf260004783c0ccf77c6000e301983300039c834f614e947d462de2524a4a2579922885ecb04a79b0c4d14ebd8bf684000db, 0xe31c506a8d50004146dd12e4a00383d120ea1d199817e2a23c333dde4ef73929dac4e05c0078c11a1901d3dbf18003ca097f2b5f3cb3132b706bcb000f035f12210362735a8796a1f116fcb000e7e5060d795001075fd8db, 0xb84ddae649da25c9525afc7f343fa0244ee138d3c0c0194234323dbf2f2449d93481de600062981d03800711081e5c0075dd716a5bb5a81aa2d6fa8c08471409d92c81a3000072881b034001bd35108e11800e5108e11800, 0x57afe673278aa240c9a08f0cc301eec0e0dfdf393acee2bc5ab0a8af2c0038533308c1baa8c0e000d06e6103d716f9b9dc26eccd86508d0c8f6f6979775722c3793b2690389a000b536f9b9b36f198975c467e8daf9bd341, 0x1f1de8b52c892d2700db1390de640062192d2580045b9463e3cc000c6800da0dccb52d5adf373b84dfc5cb76b51bfee1e81ba9a0d328b0625ae3aeda1f02cdac8b7ac4be4fcb78ce8d2bcb51a059119c928f802fe60791e2, 0x18127e0df07f38003aef82683731896b8b43e0740dd4d0625fb879411fe641e79a7bbc643670af363e251d1e2d48a52477893ebf0372ce9b3bc1f4a8aac3e640077a2d4b224e31345317bcd800ebf9979f941939e680076f, 0x6ad6f9b9dc26fe2e5bb5a8dff70f40dd4d0699458312d71d76d0f9cef5e6cb560df3519fce000c6800ed4b41b86d5adf373b84dd9bf8b9b51bff40dd4d06996c88b0f2de67aeeb866cdeae60f8947478d02c862692d243f8, 0xf05731896b8b43e059b5916f5e67ce2bd48927d240db45a953a5f6c2d4b23c84d98344947c0c011f5bdfc83c14a1d43a3dd831bc1f4f190d86d809be47962400c819000e540c81900188b4a019032003cb634006d06e65a9, 0x956ede6306f36c6f6121b60018a612424001c44354ab00032b1a3416ad6f9b9dc26ed70ee62bd489dc24fa481b6953b643959019e0c4ab36d0e4006340076a5a0b56b7cdcee1376b50dff7fdc3d022e6ea6834ca2c3aef96, 0x2c13640c800b538d001b416ad6f9b9dc26fe2e4586b8ebbe5bcc5cc6ed6a37fdc3d0375341a65625687c08198726d80c8001958d1a0dc3d03a0dab5be6e7709bb336b985a96449ce7e8a524778f3727c7c707edfe501d564, 0x1cb16cd03a236d09116a788730a189f3f8bc064006bec4b276390f2872002314d920b090001c5f05d8f5f1b60018d001b41b996a5ab5be6e7709bf8b96ed6a37fdc3d0375341a65160c4b5c75db43e07cb782f305a80c97b, 0xde1b9eef1559dbc393d61e2ca2ab0800f03d1a2d8f8ea22c3cb4634f117d22103a1fe64001443c527bcb0001e5c9458000c6800ed4b416ad6f9b9dc26ed6a1bfeffb87a045cdd4d06996e60b0625ae3aef81b420651d258, 0xac3398f149eade6835f49dac20000ce65c4d9de338f8c6800ed4b416ad6f9b9dc26ed6a1bfeffb87a045cdd4d06997c0ba29c173356f46e83a8d9b5916f49e3c94e3d7dd03a8d5134040e4e8f2e0f06dfd93418023c3340e, 0x93caf7cd800c6800da0dcc033d3fa0e26cef996d4b56b7cdcee1376b50dff7fdc3d022e6ea6834cbe64b514eac3584005a9c6800da0b56b7cdcee137f1720673bf816ed6a37fdc3d0375341a65ccb89ba3741d46e8a338f8, 0x172002d4e34006d05ab5be6e7709bb5a86fecdae1e81b99bfc5cdd4d06996c8b82c2806732ea3cef89ba0f4fe8d587aed7be7ddc7a779bea65aa0cf9c1f0b53c6f63f0a06400665cef89ba3741c1d2795ef9c0007b0a7750, 0xb87731c9d893d6ba166f5c45b96fa1d55489dc17e402802310450baa6c19c5f438c129445d000e282e85d000e2231062000d3f5efaeeae54ca3cf62d4d90995f96a3e71286b080061baa6aba650016a6f5def4cad35a8dee, 0x21daa45d265529af960ecff1d96e29c7293da0f38ea7e0e31339c388b106c5d0005a9afb51a4b4b147a2c00009e14785438000e4028851000e0c2784f0018874c4581880000cf1dd5243ad4e34006d05ab5be6e7709bb5a8, 0xd5fe7800125264a9a32f9d0005a80cf1dc6800da0dccebbd7f9f561f382ebb8d1747e2e80021a41aa9947b0dd53373b8800c6800da0dcce7dd74b5019e3b587ce751d3f5efafeae54ca3ed4b56b7cdcee137fb879bb40bf2, 0xebba6651d57d7de8400160288648b57a089b9dfb0eb8d77b3fc5fa0000580a228f2d44608d7a0f17e800000b423e800018b222036291442f71ca6c2114220014796a41a7b10d0b0f3be7a2973732491189c9bf3e0033bf61, 0x4b74440680001a84479105aa684400774ca3de4bbd37f480007c7a2ee8fcbc3625f460035c7a1ccb89ba7f4693caf687f752efe8800312947e86c4fa1001e7d5328f2d4510b07a024a3e0581d48c328f67789b13e87d0000, 0x9b0e1d32d5359a2e800211ee92bf28f7a1b671516f4328256cbbebbf15355cb1eb4b60035c00d8a5af96a0f2992844002a651e5abcffa0222444007a3f48037d12d42220000580d01a00006911316844b022d8a52bc79105, 0xd7cc4d14a4b490ca2a8b09a2bb2fd18002c05eca230d21de7d196bdebde823148df3de88000db1e5447d000021cc34b017b289361c3a0daa71887979f0000678ee34006d06e616a51ea985d11161a43b54f714b6510bd960, 0xee6507567a70003947c4a7ea3ab3d3800f49a675c1ec435d4458452265e97d31c5f2de98006b88a449506e9962475230eaf95e8ca9ef43f4c0013c2898bb35481fa5000648a217b2c1e89d11ecea22c2aa1d457ab3757ca7, 0xd468c984d57aa6a27d1800f47e998690e42284400211f3ddebb9c52cca56c8c48642200108f7495e36fc8211001ae108c52465d7882fa0422003d1fa4625ae34cfa6f4fab732ea3c4dd3f9c775e8dd9d5ec9ef4c003bcfa7, 0xa7be493c1d4ade78bd300042253b9ee65cef89a33f3d000844a779030ae88d9ac8340ba3d31b68489e3d4761d71cf79e80036de421cc7285183589c5ef5000125ea685126bb0e25e8091236fa600036c79105160b53647a0, 0xc5706af8669c5b75025fad000e0c13827000d06e6103b7d6a5b9dc26fecdbd67948378549a09a6f43009a0007062684d0007f6fe4597ac000da1b6e15f5600287550c47ea8006b8ec23947c517f5200332ea3c4dce270699, 0x264311d12c8b52d5adf373b84ddad437f66d70cdb4634f0a2671f92e7fd03662eed7deab04935c1f276abb67f564d3d6e5f1942f84b664955725c1134001782ef34769b7a655000b52ddad452e8472a8338be17c0001389a, 0x57a913b85128348857e66919575341817c2ad9f078c05bdeb40b800ae85a667180d854c6320e0f5a00134e9c948b780000b5bc300005a96e6cd9bd017180fe40b80030b8d001b41b980678e94e1f1e9bd4f46d32494d99a0, 0xa3c913b822117c3285f000559af75f589aafeb4006bd62596b5058a2680000cf1dc6800da0dcc174844a7185f47cf47c7a67e5a67d49257446cd641a0b52d5adf373b84ddad437fb87a07a32e82688cb1f24bd4d0a24d6be, 0x3404c8623a25916a5ab5be6e7709bb5a86fecdae1bf2d3205d56134f5b8249ae0f6cfeac5f31345292d2477893f0360706f135c4e0de640977265538202e002d4b76b50fd86552e8471409d92c81b03400341b52dcee15cc, 0x2ec4b65f7817d997134e002e00253d3730a2f800634006d06e6019e3a2e90894e30be8f9e9251f04cbd3017c4bb1306ec5f05e1b4cfa58c33653dafc9ac05c00634006d06e6019e3a2e908985f47cf4a70f8f4dea4929b3, 0xbbaf6c5e5dc000a095b9c7ebc0040de7dd7faeeae3d853ba8c2393caf62879b2b65dcccfae000c4d14c5fac5d8628000f07d1bb0c23001cfbaff5dd5d9dfa7f4eea7d1bcdc0d0002e80cf1dc6800da0dcc422614a72c8, 0x6ffcf8c2c53d07aef4fd7bd4e31354b0d6ed6a19b2ee9c7e4b04935c1fcffa01fc5a8d1db3d1093539aeb9035f9a9bc79bfa2706e0e71f592886ce8ca62c1845b5a05dc0038a0b616c001c18b616c00177665cef89a33aee, 0xd9e313c82e8f5ebb93da29f23d33532d4934913b85ed4430646508a0c34dad025c02e001caa5c4b80013c2fc57b54ef6800c6800da0dcc17405f5775ff5debc0cf1d81bd808775dea7d8767f905d16a6e1e816ad6f9b9dc2, 0x5dc000e70e5475d06a2f61d71e0bc3ce6f10970006aeebbd7ebdf3eea7d83b0b0dd53b3fb3f90f25e445d000033c76d4e34006d05ab5be6e7709bb5c3b982e80beaeebbd7ebdf3ed3f037d7753ec1d875dea761a438c2ea9, 0x4b9897626c55dcc4b5c699ecf4dbb7abd4895be4327802e0035eaac9b94d800741474960729ced6a2e92e6bd5594d9896b8d33eb7c14721b64607976e93e970002eed7dd86c4a65f0ae8bd39b63414d8006cff05e1e31788, 0xbd77bda55f102ecd19c643ccf6c77db78b7f706df3646e76940c800be37b9a90170018d2d480368205f005a5b6b915bee42c784d707b6f0060031a003683732d4b56b7cdcee1376b500678e8b902fd051d2581ca73b5a8ba, 0x475aeb5beb9d935675eaacd40358863937425fb631ce1cb8f34066e683cbf163a2b317aef7f0bcabc42ce2c3a4da4f618f58c9b13676cd4ed736e62014011c99bb40dc77c775922dc0676d2e4568d9080c8ba00000f1a5a9, 0xccd91a8ad477267ac854669b8524f3800c45a5f12695c4051cf31c83ce52650149001ab48d44d1ac0011d646d6a9612eebad6fae764d59d40ab35eec639c3946b10c726e845d5cad5bb2fbc44d9389105d0004b191b5aa5d, 0x4548a800395384708005cad00d06e620148e367853d05889340039549a804004f2d9bb1673a00001a8b33646cc63d0849eb1e80028aca1308424006632932da331801ea37c7a000c458934be96d2437c7a109a2837c006a2, 0x7a0b11ab000395b0a522c3001918c25ca475ad52c25dd75adf5cec9ab3a81566bd39d39e6da1f301c2e5259c1ae8013b276001729269c24ec9d8005cac57b8d151c39ac9d8005cad00d06e6201386783853d058870c00395, 0x2b5c2b7bac72bb5b1bb000f05e15ab0004b191b5aa5d475aeb5beb9d93565566a0d7a79c861841e8394e76c61ad72b5144d9809d90ab566c9e0bc2a76001c2c6bd9c6c8002e56806837310aac39e4709009c3dc691c6cf0a, 0x214426f5defe20cf4caee22371b641376b302546bd9c9f63cca045217400337680d4599b60ec342b55885356bd77bf8833d32bb888dc826ed1b6cc0951af6727d8f3281149ab000d017bd9bf0b6c9326ce4f22811c883f2e, 0x19d739b76000790a01fd8a5b8c79b560018adf09e34ec003626c59ce654006ad89b301220d60008eb236b54b09775d6b7d73b26acea0559af7631ce1ca2eb336a21ad72ae6e80cdc79c861841e89d9ab4e79b7b14f5a1f, 0xbdf7af37671d03a1350646559af48e104c4fcb8bcb33c5ac0af83c6dcc3d1bece13d6535d08f5d9519086387d263d00070ba35571153a10009f8aebde7ba7e9be800c8d998f391b218613433761e939cf5d265959dafc8f4, 0x667bdf1697c3c0c30a15f0774fcde3ee67a67e0343db3c3b49e36db28000340341c8daeb5cd59d7aab3501956c835e6059cd5b736e60f41e80006be8012b7bef5e46d753ed3b1e46ad1b47a6e2dc665cf1ef71e800340095, 0xd017be26cc0e17326ce17ddc43c7850941e2003236bad735675eaacd40656f7debd003d2cc200e17d0264d9cb9acdef8eeb281134beee21e3c284a0f40005f7976f7e105f400341e81732e6993281b8a39107245cbb7070a, 0x3c8d59d0c6d7267ad67c653ce7e3716e332e78f7b8ba0017ac8211be5da1999dfc104d280ca0978e7e1861f8001c476b30c001ca2181f8000e0c41082001a003706f667cb8f08001e3a02f7debe16d9264d9c9e4500f0000, 0x1e88b917000e2c059e5a2e45c0011822dbde8b80039545c3d000646474960729ced6a9775beb9d75b1b64d59d7aab3500ba9cb239105ebbde35ae55cdd01a047a337d09b04a4a15be3bad9a8f13c1660f08d712b6727da76, 0xc5a8baf7e8046129e9b8952ee5e2e6ee266ea3af8eeb741c8d46a2f759c57be01345e002f58f4c577c316a2e27e4487ee27dfcf6de51da45fc557d1f4bddbad24b8851db7d47000e60e21c4000c529192480072a92518000, 0xbe041f16f2e8ae002c35371af0c000696608c10006b3b95a02e6a58d4791b1e6b445f7aef7d401aecde9bdf1498cd5e5640686065f9800c43a622bbca000e552624c0002eb2322fb95aca53f3fe8a8bc006b4bd63d315df0, 0x9b91957f8e41ef4387b8007e78670db800100024765e01001b2edec00c0031d80c91c0030d5d57e600085646d4fa72506a3d3fa6b55258367aac996b3b94fcec348d60915d82000bdf7aec34301ae8c2c04af4545f715ee2, 0x6a8dc6fbdc3000fcf0e380b62002f5808382d09a4b51ad97dad45dd89ed89b8f58beecfed0000c43a6227c4f000cd1a1349b515b0005efbd6022ee0176e0d85a1b4ab517dafbda967e70400695d2fa5b11624d24704ee9ff, 0x2b6912eae40be58652cd3761cc3d99f2e608003203cab49a1b40e84c32002f7deb00c92f658087e7a8cbf6a2b40f2aeaa59a6ec3987b33e5d754003954b296400008b87a1a25e84d0375400621d3112e25800eaf6c70fb62, 0x1af502c325245cf2980e73602002d2e45c340013dce1ab9d00e6800d29a4b11695470390e6c661c80032369ed3e534b4e9ac79a86ba557d39a88bf4a0d478fb53465a2da9c853047e60180464dd963dd25a209ab43af5def, 0x8a4c040068051e58f5edebbde9f180d80a6e8a918337c57502f8df0384d2b168196113c4fa9d679c9f0005efbd7a88b1ebdc818cf21619d00d070d337dd6c06c05376968a93e230c07c5aa03064f8002f7e6ebd79c751680, 0xd4faf35df61602883c164dd5f8b32ee5e8c5e412c6b54baa273ac9f924b35366bfa4d974006945099d40045295fe7bc865e00191b53ebcd76a3d536ab92597400646d53ade51ec89e38b0002d461baa16cd9d9e20035c75d, 0x9903cd3e800a6f6011815a95e568006464f860134d9dab05fb11969a2d2874ea7c001a6b2363cd3c5a4a6e9f6088c8b1ca0d87ce47069c1c919aac51539b734036aa3664c92edcad00d06e63404f86709065d4f800323452, 0x6096037122a4f44706ce2be2d89f7f3a8be0a0f1762d51a76b8a9f45f4eb1c470ddbec100066ddc436500bb0608000b1ebdd017aef7b342b4cdef70951af5007a22ec565e2f86e2c5aa38826e07412188bf232c3b9d3ec52, 0xd849a72369d1c128472253001b09349aad3591b9c623d4a94c72574bdfaf35e9cdb9573403680d54a3cd2eb5e76d06e63048ae8bd3ecafa81134be919dc4734005ebbdfa019beebbe2a3f5ec5291a8bd3ed4094f1346b97d, 0x68096351debbdecd2f701760914a46a2fa8035cbee5db0056b7124c4549ea268d9188ea00ce2e68ca2ed28d900096186d37cba002f7debd0115d17cafa8035cbe95adc51348cb0400191aab59d4d3a70c2514945a993e800, 0x10896800390108210003900f41e80022106230715c02cbd9d40039539f97800383182304006464f8611299cda4c8cb611801be9a71f464d789f6ba6a13544334d6aa54c6979d8d9512e3ec30d9001919536b3b95a01a0dcc, 0x72a718e300070617c2f80094d2a5bcb6ab4b99f37f0d000fcef7b4b6e576b64800d016b8d36e294dadf5c800e5dacf139da22fc57703ac1d5adc00115d3dacc001001daf334f000e1496b3b000e5c250d35f90f4969fed2b, 0x34ff52d336476aa6d7dfa6c78b84e5ad03807000718138270003954768ec0036fb4b7cda0e67cd7829a3e704b4002932591888caba6a3b0ca2b15d75cbd3cb12d590bf0082201a4b411ad71a6dc447e02a7638d44c0d000, 0x1bdf8401c000018ada4421861293008497b2f51d374b2312d0740bdf7adf9a32ae91373a81c6675d5852a7034068003f3a4c01925ecbd474dc04259cec11b405ae34db88ada44e817bef5a32ae9cbb5ceb761621364f0d, 0x731c7c001dac4e05786000e301ac35800c520540a800dc4073971c03b5b838aafa0d3b85c4249cea55f69398cec003986decea003148690d2003706d0da3b609fee2e19b51db98f7a44047f6757121a434800708ed480e75, 0x39cbb3b627dceea40af150d7df397f6ee699d800395e69cd00071975389f8486be4ef7b7139ee3e6307fbb9edc003940ff1fe0037172ec5676b86627dcfc5dd4bdee13b6f8f98c785cbc00718e3fc7c006e2da23bcaa3ae, 0x3c07800676dc407397680b5cfcf13f91e25b8798bda1d0f6f0d845c396b5b184500186f0fb7fc360033b6e2039cbb8af88dd2e7b93bdddd411c0f801f2200336e670020040071403e07c0071808e11c00718dbbe20006e2, 0x10fccc210c08a1180ef0af4ef7315b9ecbc39c95cf2a577e7628840f451dee000d2fa57103fd81051ca3800f4fc4bb23e5f4e0038af177c9e9c003f3d016b895ee2039cbb3b04536263ce05afdc1bd80f0477ba11400718, 0xe5dc57d8f277c876b13f6e27e48c94c10edc0036db33e2bcbb926f0dd41ac77fa7dd2f437038b485cb7d8800e300d01a000d00d048b9dadc1c556213606570adab70b84003d86e1da4f9fd8000f11c9df4fb000001ba06cb, 0xb8589f7391502a4e5e66f006976f9a4d2820068003526c1db9e6f15e0490b7be2ded1c23835f0dc45c5c2bea2aa44b7312325304208000e2b8b6f86f7e0dc2b8106c7ba1adea3d77d6f59f5242484001b0352db7c9199ef0, 0xdbe901d817474c3b1d898ac3f6c4de410000e55202400005f99130e188f70000062b6912f7deba4c92f658087e68caba6a33084329ba591896800d3dc8348841888218a29715d7589fcb8427b073c39c95d2bbf38b83d723, 0xe5c61f71094d6f04313ee727e4540abcc7bbb838af7c7bc04f6d8413b6241d81ba3138720800037534b0f1ba000e00dd61f9a4001ca9db3b6000c2bf3e5c61f71094d6e7688bf155f5b8370bacdae1a524b88ec8f6cfd3df]
private def sub_c_0_2 : List Nat := [0x1043159857e7cb8c3ee2129adebae27dce4fc8a815798f777071570ddf39a14f7bcec30e189b8400315f2e0107688bf155f5b8669069492e21f39f92a3b4bcbbc0c3e88aba800e5dc4b70ed7618f6deff979a4000c2bf3, 0xd468cb1f6a1ae89f6326bc1b2fcc03008c9bb2d25a20a1bd01224d42b6069ee333e5cc930f6e230f29e26a59189683b77b0063ec82281d034000861847edec800676f4ee7bb7000e5c22487c4db8461e0109408dade5361e, 0x2e7b83d8ef639a0032327c30806a671632fc9f48510c1b3128e6cbc4880186c800e735ecd025d94e73400739329728036804bb7ec4a8d900060134ec203598cb197e9b6068001cdd849a4c01aac8c9f0c210cd3494c6fd26, 0xc8c9f0c201a99c58f50e9adc59d80e76e39a652e5006d01aa95315c12b600e68000359193e184c4728b3b0d9dc4073b772e99c58cbf27d215a848669a8952f1225ca00da03552a6683731622017a0f3515d80605ec3749c0, 0x4a312a5e24448e9346c8d90019193e184035338b197e4fa42b31d74c47288e5464d77ce750d7bd34652e5006d546815325d24a94d28deb6092351795aa805d9288004bbce7232516129440025de732be2925145f15d29800, 0x2b4002f5b0491a8bcad5402ec56800646d6bce257c52e868be2ba2b00172b40341b9912a5e4a740293771676039cbbb72c47a0f3515d80605ec3749c02e7b83d8ef639a0032327c30806a671632fc9f48510cae988e511cd, 0x2b400194321d74364006464f8430c201a99d98cb197e4fa4286ce9c94588f52c652b46508d44a0340032301a4f86106ce9c94588c864cecc658f52c65d77ce0bf27d215a86bde9ab9401b551a0d57ad4929cd45656984f43, 0xc577c316c4be5c13f408d746107b425130ffa1b83a76d0ea4a0268b73c487466034f8001c807f0fe00160ebe45f21928ad54a6003856f71f5c23712510008aeb149c4528bc0074e2efd8915800c81680e6800627cfd148d9, 0x9bec100027c034b05c3e66c8d2f0c2169ab15708527b4531924c9ca4fa0000d2c170f99b5f646c79a8134e9c979264c216929ba7fa7a4b627cfd14f5c2b5d1594550d4efcc0464da2db2d1010a9b97aef796339af2929a90, 0x1682a3f39bf7d74ad49cbf6002a39ca1c1ce7b1103bf7455c99eb8d140f665fb00072b4e0e0ccce1e325034f67ad90c9ae7f7ec003122fdb2fb174fe732da98980b400034ea4bc7c8ca98977586b7a6dc57000610b494d, 0x30fb884a6b7f6789f7393f22a055e63dddc0e838ab86ef9cd1ef3b0313870a796b8bded00018721fb8bd9800c465a64d6aa0019193e27d301b098201a583afacb558d9788d56457d35a8400547bf7a70e51412b65de6a69a, 0x823ed4005efbd7a04f08d7d0900ace686e0e9d94940473c47c798e7a57ed400410c56615f9f2e30fb884a6b7f67ed0ed117e2abeb70cd20d2925c43e7dfc7e769797780f7ceb3b131587ca896d8bded000410c56615f9f2e, 0x50a4efc61b6c787014000ccc4ae269a6129ade5b8517fa0c0528c5823044004017f0317db000bdf7acb1ebe583d89c3e664a6a4315df0c5bcb827ad57fb30042030f6945f2f7b589f8cc5288218bec1fc39e0df6b89591f, 0x7ba3ec295dbbf4d1fdc000e30148290007e7c9d5babcdc386dede1c1f3edc0018f2ae5cdddc1100113c046662c631153e2bbe18b7975efbd6fcc95c4d34c2508fc115538bb91828050002f59637e621364c1f4b56befd09c, 0x257502958e7f74002f862d89b00bda65ea81ee400008ccc58c622a7c577c316f2e7e6e1f5f44ff6c1bed7028dc5db8d3292553ec37c4c089b1f44141183f89fdbfb8da43e414000bdfb85ed8f90a176afc3441f2002f7f88, 0xe4fee2358007e6947976d21f23e400251e5c21018882f60e787d12babd4ad7f24af74928006662c6312f7deb010fcdc3ebe54f8aef862de5c0a0f08d74610068988406029441276f60e7bdc92bf757e479851809eec0010f, 0x44117cb1def39bb17da8c4f768be43251e5c92bd941f3c21bed712bdc59dbb746b0a5b87690f97b7b80281afbf01400072ee2be2393ee97ba6c4295fa0a4001f9a51eddb8b975efbd6023d86f8644c2ac328c8d7047138f9, 0x2b606960e46559a82ae05200006960b87ccd9193e27d301b09826a1218142ae27b4531964d6a50a0003236a1d324313e27d301b09821aa034b05c3e66d7d8f311aacd55d3d25b13e7e8a7b17458b8c8765bf30119375e4db, 0x2643e400646e75a672d75d624068280065a8e1f5f69cd5745b526a5d6b40c294a34243e4d9a4a4f8000d0125e766962b24a001ae233aac2683e400312d888572d5030a40000d6bec8cb04281770a48af2d699b2c14000050, 0x61bd9cc290ed51adb9ca5d39528f5727d8ce8350d5038d6000d569faf7aef53ebc8ac9f4002ac54cb52aca7c000068280065a8e1f336bec8cc4baee5ad33ce93e558c465a5535161c07292ec64a0728cb1ec54346947cc56, 0x4747392ef609442e8d9ea1001ce35ad17abc00028006c8daa354d1ca560007c81a0a00196a387d7d91a95d58d41a7355d1ca2d5679c6a561b8b281eae4fa84ba9d1c0003e428006035afb23623558a993e5168d7a7695800, 0xd00e1f336bec8c42b546bf4f96604ae76abda8732e77c4dce6acd1ad571939e55c4248ab1581638441236ea10003e40d05000cb535f646a2fa851d1ce4bb473b0184175288d2fb50019180d6be0a00196a0f9d51578c0517, 0xe73ce25b6a10003e40d05000cb52e5387ccdafb236a1a3843354ebf4f9662af465d8a87d0d5eb1af3eece276f7145d2eec6ca0e87503a10019180d6be0a00196a0f9abc9f2e5665e73565d0eabf700007c81a0a00196a5ca, 0xbd77bf85b6466967264cf2bdc05ca01400019187c81a0a001b5febe4f8b53dae65ab3aaf9e6a14c3ce71367774372b40341b98e1f3310c3091965121f435b0af5defe16d919a59c992802f701728080000646d3e6aabdea3, 0xcb507cd2bd7e9f2af7b54019973be26e8298750d59d57cf078c3f1611480d0007423e4285cad00d06e601a00cb51c3e66d7d91b5fa7cf6b9973be264c3a86aceabe788028e10a8c8848a0205f0a8000069540a81400680, 0xcefb1a8ba000000696cec1181919896b8ebb96b4cf3a0a0e5a81ec529a86aa2ca32d519c9924a2680016c8f5d8230323738d49a975ad5e1c9ae3aee990a1aae5185229c6cd254671f20032313455814000646035af8285ca, 0x29a86aa2ca32d519c9924a7420016c8c0400d9102ba1d5dd7f50d45a2ee84000c09809b2268f1489729d08001809b2ce4c92f69b0002d91ea30323125265b2aaca8f54daaf9e364001918d01a54c26ce8ba584bb2d902800, 0xb98475cc800c4e574ed3995f5b65da246da0becfd71adbe918005efbd7a07426808cd2490d140b302546be769f7671ab2ca8da46f43688bf3a2695800a2e2ea8e000034b67608c0c8ce85896b8ebb96b4cf3a0a0e5a81ec5, 0xd00d06e652b21879e3238741ba4ca014db302546be769f76713b3568db3848e27e48d89d999792bac09ddb7d778500005cacdad06e65cd48c9f941efee46473176e22b8918005cacdad06e6a46732473713a42b8918005cd, 0xe73ce35b13400191b5727dea69b00020d43540d23000c8ca3d536abb145000001a5b23007c9344005035775fd435168b934000068602d91f24d102b64400e847aec1c8c9b2f5defa3999751e26e9dce6acdcab9aa3d536ab, 0xd89273d7d2b001a4b126951e0776341dd0004d00301a1ebb046064672d40ca6c57a2b51db2666d39a6a326bd74200160f40489455c99eb8d0d9000646d47ce79c5472800000d6c11819189a30d30baa35494048c9b3166a3, 0x42a9127545c2148d000620d2988b1d9654688e25b165001a7525d318afb2f8d000e81cfe876c60004d0036cbd44c480d0f5d8230323738d49a97651ddec58b00013400c0687aec1181918a03a1d4988f528e4a06777ae6a0, 0x214601c9c564700012274058388c6cecba2b51dc99eb1c072a340d9000913a02c12d2ab311a3447036514ac3a633a8701eb6c9284bf0d90003666b8d9001b150acea470000b4aac2b66506c9654688d0001412b7ac515ec5, 0x26801b65e2cd8c5fb5101a1ebb07236c529bed6872c1d268cb1f69d8c9293507aff7000125b134532d990fb50004d00301ad823032352b2fdb2f166c69d45378d4a1470b06a850e4534ac0016955988f5117eb40b046cca1, 0x861d772d4a35a9b216cd9df7a002f58f4d46024b4aacc46c4bdddca00c8c15365d1af61bde0006258fb4da32d4692f65d37cba0200523bb0056d61ade8c838085531f760009a006d978b36301a18191925a29471357dd000, 0x2d2ab311fbdf7ff01537bed81abbde800497a8c0400ad3b15cc04a42b65de9bd80477f000024bc7c8c804969c47d77df00acb5a7698977586b7a6dfbf00092f51aa64b1abe53eadf7c003518095597aee500600a8c153258, 0xc18d86ca000667c2bb034108d06a1b40218b6c863701e05b6c688cbb2832c0071419632c0038319632c00714e03c04003900ae15c00135c137bef5b0560cccf977c10018863746e000b21259a5d3b293df800f797ac7a009, 0x1ae351c9cc698fa376431f02318cd6f8343cc21aca7f7674a19eba07f0c0070baa635fe0d31f840009ae09ec12731a009bd7e1aacd86861b2237643c6d8e2dd7c1a2cb6b852db0ae32eddb6ac19651a1368bb032c00609, 0xaa7c355ffc5001bdf846e2667c2b5c6a39398d31f6351198d98cc1ac7011add70d1bb2347c56f086b29fdd9d2867ae81fc4001a8e4e14e2d5f0e373331f04cb976b7adf1315faca59d702ce9a66372a7e1800c43a622644c, 0xbde027e1ee33c881ea9d6ff823e281c6dd8bf0c006344657ace362b1e9a8e4e6094a5f0b21eb89484d4b55ef013f0fe2636e5dadf1c5baf8bf1aa9d6f20e3e246fc30003cd6548db3a4c96744cf8c0009aa32d477bfe0982, 0x3c94787c6e391a3ce18000aa75bd6a7c30005a8a77604b17ace362b1e88cb51def496b224e2c1e80913dfe0926a94a520cbf87c284a7a7e5c698b3982aad4c564d53adebf96d5c0f7e0035c13529c5aaf59c6c563d31f232, 0xd9369722fc4001bdf846e2e1521ab78faf7e00310c698d200333996f7a002f59c6c56024b4aacc47ef3dec3000c02be065a8af0c0005eb38d8ac7a232d477bcb5258f7f72802e804610c0d2e5ad3bae298ca41ae257e1f0b, 0xc431fe3f8002d388f2002d063083e28007060b416800c570437bf06667c280569d0138f00324b010fcf4dea32d2ab311e5a2fe4298a4a4282650ad977d63ef62b64ea20855c9ea74891a667680e1611a00057f7ea9f21603, 0x2ee56c043f3c577bd5383190deff9731521fa2f7147fd19b27e399731e55e7837469d76e3f800d01dc1a0e2785fba78aaf2589f1b98c3d1ddf1c0062987b0f4006297ddf1800627e5db9dd4815e13c5435f7c85fc7e17800, 0x214603e24a4282650ad977d63158cce4ea20855c9ea7489172677c57951a52ce80d0328da0f70d09003436870a70863fe42c35b2701b155b60bc5ed5b05e001c802f05e000031414880288565a012ab358a158d3c2f406c5, 0x305f0c002c9595c2aad8002b65dcccc5e90de7a78000a3db224d50e2ef1fc0025861a8cb51809bd790319e09461aa34ed311aff0f85d1e5a9b216cd9d17a00315e9bd46024b4aacc477bef5bf300c0200524bc79a778d65a, 0x21cc36f59c6c563d1196a3bde0245ee3cc124d402a524971fd60f40489f0a784a7949133e1eaeebae4f53db38db234f6121adfb8b71d5b3c871ece9aca314b58a8bd00129e5244cd5ce4f53c6d3d95bd5fd5be14252cef2e, 0x70622044000c43a622744e0017ace362bbdfc2a8c1c7dc7c8be1ee9e2a71c0052d0249dc75731dc045fe1800619d93893dfa5a003855efbd74600ba565a4f468c00072a9592b000e14955e82d1a30001caa554aa0012c185, 0x334c56541dc0002f52c18521cc36f59c6c563d31f6a3bde02651d6fd5dd77839c73c9b8c79c8d4fb8249a8054a556d25f51d631fe522c1489c2d5fc4ef88ccde1aced6f6758a9829502f400088628feace9433d740fe2000, 0xdefc18d5e0cb28d09b45d817a002f5a5238d8ac7a63ed477bc04f0738e793718f391b56e5170b3b91b999fc43b8002f59c6bde71cf26e3d6fcb879f0701291cee70b57f17ae546e45256c2fca77f49f7049354a556e5259d, 0x4b4a2e78800c7c8cb7139e304a1e6dc3000139ab79ec3b8001196a30125a556623bd671b158f48600bf1a30d21c6155325817a7b16a6c89e38249a8054a492e3ff404893c2539dcf8513a5275daab90f1b7c1c71676dd2da, 0x861f109fe27f93831b72e4c1e768d8894f920009ae096de4c307c0008990e277c86c5f2400609c1ff1fe40006d2d0eecfc70018af04df0c5a7a09ae3ed368cb703a09e3830d79661291907b7c40004d704deb6dcd0b07dee, 0xc56c57e51820ff7c37162d129ade54046800a3b703a022f3c791e27c18054a538595000085982dc5f280025800a92cc2ea3012ab0872a6e80912784a7d5d7af04a522d388e5213561b8d2f7d5b3b83d11762bbe18b42a9e8, 0xc5c4ff13efe22fbdb8ab8bef9cb7e5800bde4d543df0c5b82678e0c6de59b07e0bdc0861473c012852fe6000c1783db72a4c1982c00005488b0704fc29cd13909fcb0017af04a520125a711ca400a913a0135f833607a22e, 0x4b0025530bdc7da6d196a32d2ab311defbd782402a524971fd60f404893c253eaef932a2ced567267af64503f963d230fc2adf1316770adee3cf846e2950002f5e094a4024b4e239484d5565efc577c316fcb50ee7be63a0, 0x5b20032d180ab3b216cca2f920012c0bdc7c8cb518092d388ef7deb61a6165463cd51a762bdcab9ba011834166f4c6e65f1dd635da04d81e88bbe48952f1b89473a051769722b46c840665400094f290d57c90006148730d, 0x5b35658975d9466962ba305b200004e232d3c6ae569dc7c8caf5d311af3607a45794915c006806838aef862de5da7404e3c2d388ef7deb8af4c6e6dcc12a5e19bb40dc57c775a8e740a2ed2e4568d9080cc57001b216cd16, 0x27ea3b13efededc57be3e4860002f58f4c577c316805497825290092d388e98977949b2c9ae3e4657beced563d6a1e81b9ef98e831713fc4fbf88bef6e2ae2fbe72d8ae00254258012a985eea32d2ab311debd3bf278d5ca, 0xa0685b15c6e1e98d96d461c71c2999ef7b747a446708dc70686e846e1bf1000461adf56eceb93898b3b856f71e7c237145700001525debc1294804969c474c4bbca4d964d71f232bde3d11762bbe18b62b9e886136fe2287, 0xc18ea5a2231dd68c4002c82b65dfdf1998600016c80501388cb4ea34b092e3fa44e80b06f5e094a44d6542a6c682f71f69b464ab2f7d31d965de187c28af90cf64e6f89b1465d0342c32c00634c87d775c0f8d9119eceec5, 0xd477ae9bfbb4b38ade55f05938b56c80017b8f9196a30125a556623bd6a992c4a85b382402a524971ffa00cbf830c2524579b1619890cb0004d6f5a2e46260a2b800bd63d315df0c5a4d6f7ee2128a3b703a022f3c791ee7, 0x57e48610dad1294623d913063e9e10411dd3c557d7640acf7d22913001c2b8a8937b4f6d22800e2224c49800860e7862ef884044ccb98f2e761089800c4e915f4913f10f9c1711300091793f3148a00310c8986000125e9b, 0x48b2a000680d052240069b4642f71f46119602b4e809c465a40371a30042925ca4329159c9ca2cb4505566b142b19353ea32ef4412215b3338f0043f3bdf7af85e335b20bef862de5cb27da315112c3de55aebe8c392cb41, 0x9486522b39394450758a158c9b1751977a218f1f9defbd7ef3e282f7957c316f2e62a41d87df4dc51ef0ce86d920c742420d03225a0dad95011a179973b463cabc11b5fc55ddbb2546a8c0072ef4f04774f155f5d902b3df, 0xbe18b797107dc4e7b7c5ebe2be2393f297baf347f2557e37b8831060018aef862de5d463138150d7c9e8c000c577c316f2e3b463cb9f157d334a8c000012ab06580ac465a40371acb444eaae9b4642f71f461d3a6008524b, 0x80e9642abca5460006580a01388cb4806e359685ee3ed368c9565ef8c244eaaaa3c577c316f2e20fb89cf6f8a30378b9ef6dfc41889800bdf8aef862de5c41dcf5ebc4e41b896e1e63b486f3e7be2c312b3ce1bc002f7e2b, 0xbb4a6089800be9b240480ac78022f7debb8790744e1ad10d0742489d0400125e9bd477bd83315a6eb652cd9c794b696c800bd63d315df0c5a45f7039e27ea3b7f6f6ef9c55f2584000a3143df4a300031f69bd46c3c3d537, 0xdc68c069b21492e521948ace4e51232c7d968a0aacd62856326a7d465de882442b66671e0087e77bef59131e88bb15df0c5aa8f0cd1873d6131393fdc0e816cdf4d9248499c86d04f292ce86a6fa13da4898a4d04b0da5, 0xdc51ee8c0338230806f4a808d0bd518007200cc19800dc4d05cf031f4e11a179172ae76b8a869711460005ebbdfa1b42681013a9cb4aacc463d28c43073c314591218408b810aa3001a6f1f40445c0006580ad3a02711969, 0xb0160006e1da4159ed856001a02d742f001cb80569d01388cb4e9b00c92e521948ace4e51232c7c505566b142b191226c52ee56ccce3c010fcf51defbd7866fa682d92f292ce86a6fa13da089913085a0da554736230921, 0x8f600315be1be07b7183e1000f8718be1000e628c47b001cb804969c477bd460339b11861005585ed06d28561b9c9c836fe1b8003975efbd615b8af88e2fc9c0986b7ba3bd586e90b1b81c5f2d1b8a9375b4ec1037000718, 0x2d388e52177a20a8f4d9948ace4e51232c7c505566b142b191226c52b78f0043f3d923723de41c35917775f3bb4d546e000e5c024b4e9b8ada8e88199c7c8caf7deb7950bd2cd37f6822651c7b2424ce308f47c301601097, 0x6836b6f7856f11c9dee858b5ecdccbddbc4e3ec2c0000aad06d6f2ec7c8caf789708c26d172860ade2393e647bb6bc2c22e001cbaf7debf4ee7883cd8b0989c9f923741bad43286000ff20009b8f60000324bd4602b4e809, 0x329159c9ca24658f8a0aacd62856322442b6664043f3bdf7ac6e68cb4cd063d855795a2d2ce87a6fa13da089d0328e34dad3da8ba0110fdc4161cf0f49b11847d82e7640b80072e7e643dcf715e2ef79d21102117707d800, 0x5e0b80000ad3a027119802d3a6c85006497290ca456727288bbe5a010fcf51defbd7cb81730662b4dd2cbcaab6b6ace02e0000240563c05d9032160385fb25a0e1a05c0000324bd4602b4e8092d388e52177a20a8f9769b, 0x1388d5616905c018055a0c798aef5e5a2146011582fec440e253939341639fa29461b062e3218d3f145e800a2b28960f39979d88bb858001d3f9cca405e0000496955988ef58bd1960180571acb444c1762dbe18ac7a7c0, 0x2d2ab3118d9cb5aa085180f9232f9ca5de8b4dc6e00005c024b4e2300c0285eac1e809106c90a30032d1a44a7274565097e17a00365977a2b129c98cb0000280302e0125a556623b402f6a3e9c3957eca095b2ef3505e800, 0x151d8930dd96420840000138b6f80bd54d7af158f46660b9566231b9825290fba8ec4986908d963ec0053145360084000c12913a0009f823ef85d55adec4bb38fb0018d321b19b0c438c2b149e11387d800489d0160aa6, 0x6849559a5a8a36b408800001388d5602ec5b7c05eaa6bd6948847c126a3ef158f46677bd15d55b0d56d86985629d9c88230d542e5a25ee6849559a5a8a36b4088000d00d06f7debc19695b734217205d9a8b9001a6260910, 0x1f644304da0ecf588addfbcb5aa2ac8fb00002716df017aa981716955988ef5a52210443547c922000004e235580bb16df017aa9af5a522103ef1a62b1e8ccef7935220c4baeb19ecfdbf21d6fac5d3c5cd5b2b7aa9a25ee, 0xe9f17b578fb0000b804aacc477af16df0c563d05eaa61f772802a3022044d86eb6ecfce52ed6fa3dc2c5e80054c5a5566234f9567b3ec82fd28489800012c4b9d6baece976b7d1ee1644000009c5b7c05eaa605c5a556623, 0x2586f67adf1ac02debc12948847c126a6148772ebdf28fa8eaeaf7ac66d4b638e60b710f391ba9d172c1489c2e8ac4c59c8b80047f8a08b800009bd6b07a0244e174567839359d1308800096d5ecca4c0949d0122229, 0xac37b398521d5bc8860eede8b91700045c73804b0decf5bef5c6bc12b2402a52211f049af2ebdfababdf539b5ebfc94b6d4e71d14982dc5add1a762a3440d6744c172d12f73424aab459a51b45c00160abfa2b29967a34, 0x48844385d151ca494992ce9471331315b46844000141d5917d0d20dd7aab232a3400158a6015b45c00004aa617bcb81716955988ef7deb61a438c2f678d78249a8054a44207dc573055bd176e2129ae079c8d1f600004c6b, 0x4a44225b45746800004f67220539642558cf89bb7ac1469455c9910000b2004f67bdf7ac9924ac124d5292c946958bb7a29cc14696744c172d12f73424aab459a51b4aa002f5ac1489c2e8ac4c59c8d000009ecf7ad172c1, 0xe5c5a5565efbd6442b78f44688ba64ac148837304935462948b119a210e792a90b1b80025b17e329456253934aa00004aac54c0bb118fb226c4bb396917bae3ae910ade68164234cb4372fda340000255316955988ef5e09, 0xec527081a3089512dc9ada0b03ec000bd05c024b4aacc477ad530fb226c4baef671b972802a30e75ae92e8e04a528e8f1a034a4228ae66584f286e00029dae1c99eb49414a339080000b804e231f644d89767ebbae1530bd, 0x5829106c90a300d912a9ca1b20000482e1b801805238c780205e96955988ef58fb5823668a90a300e4d74e402203ec00621d3116888000d35968851801f68ac17d7bec52d881a5289512dc9a309343ec0065a2146011582f, 0x5c2f46e0060158f11c0fb1b3a6b2d10a3008ac17f6220632e2566670ee4f53c9a0b1cfd14a30d82c848844bc672db572c90ab01c89cc005c0000565a7e7cbaf7fb4b38c1b411a20a2250898008bf35c819100008e0b4e23, 0x10fcc604a42b7ab6434d505c161e525961cccf972d921f0bf71193f682f4658002b65dfa719995e2f4006a030196b26a20bd60232363cc807058a7c5684d25a8d6cbed6a2eed826c4dc7ac5f767e160005eb01388d56169, 0x35b047ad2b301ee0eeea7489b2f166c62fda8b2d64d4417bef58087e78f3518cb2d3354ad9cdbaaf2b0ca59a6ec3987b33e5c32c0001ad83a8b1f0f54651935069dc8c4d003180f7077753a44d978b36317ecb5935105ef, 0xd09003436871b93cb13195a6fa82ac8538049479707a0ffa2c7de8cd924ced2ee2ceddb82b1b533c9eb8ac9fb0c1d5fc8e622fba46f0cb001b81c5c261cc39800642c0786b648fb000021f9b0e61eccf970dc0019189a006, 0xf670bf710bd3268c4006a4d4a77489800a566009a006d978b3dc7baa1c32c65800c8c4d00301ad823d695980f7077753a44583b2f166c62fda8b2d64d4417bef5bf31818f065e934713553d95b39af2a25e80d03c2fb8341, 0xec55415624a0004d00301a1ebb07231136c88d125a340004d003244e80b04c065ac9a882f78087e60687aec1181919cb364d468cb4de9d8c955cb482e948650adead8bc161e5259463cbb16a51be148634f0b4680018a90f, 0x50c00310c7a4f80009a006a5632d1a1032ee60326a20010fcc0d0f518191b1e49cd5599751e77c4dce0179cd8cee5a8a94d9b9998b1a7b7955896aa514aa0032d13400c068606464689291a00049543a88738494003a7a29, 0x73c43c99d401ceb42d8b704e0bca96255000e55382700017ac0461bc3f77179ad17e0b4000094e5c020b17b0df12bd436271cdc498673179c3a138e1f546001caa714e2003c47271ccf74c61701fcf6c730001287037b0e6, 0x4d00352b1968d08197730196b26a20bdf7ac043f30343d7608c0c8c957a7a4be7e8a59445e8b8e5a8aea0ccc8be71a51d8bcb96aada0bf1a2f927c896f2b402303c235cb1b41a26fd66e1e30ff362fca8a5ac250d12a3, 0x5a326ba7177a2095400313e7f17168800c8c6134c90c2680180d0f5180955566a0d952088d2550008aea944a206954002292b726a4e7384680009a0060343d760e46a5660065a342ee955609136c88cb4ea4baaf290b48cb, 0x30895560c261960009a0060343d760e46e80910eeec5765128adfaf8b9a8213000c8c06b608f526801889a44e8060134c5c4f6b675117e8c92871f3b200136f1f663212b6400646309a649a0060343d7608c0468955348e4, 0x180eca13693d468cb4de3ed3bc6925c64cb5293501942b65df58d80d8bb1e6ac8605c161e5259463cbb16a51be148634f0b0b00009a006582ec9227400343d760e46219a64eec4ad8a56f58c5cd410980013400d9186590c, 0x121c24b93e35e98730da258d2000043e1e2fe2393bdd7761acf806ce1425374e1f1de7b608af3dc0e2f71bf01d47c00052de2bb6f8bbde8b400089ac16c955d194570019180d6c11ea4d003113489d0160e4d4417bc043f3, 0x78088cf8000e513066080072b8a36c1c076730520be275c5c7174c1000e39e717231cfaa60800e51c7254000e311ea3f800381b89f53a331a449eeef48f4000043e1e2efccf6f15f4ef7809f193b47bf6d84175389ddfbc4, 0x7e756634f0a4a39d96dc8d1f7a2c90e8c8d20000465ec57cba2d07f3e03ef45ee1025a31e11d0d92cdad28bc8d2000043e17e7e238b9f08d3c2999ef7c5bc0435f193dfb6f835f02e3b8ddfc7f70b2a0f8902c396c660e1f, 0xe4fb6d210674e02430e1ba0fc001db87e957b49ed87e0000232f62b00d3553d87f1f7a2f466c9b4b3078bd18c38dc1a9d7abec16660800e281642c800010fcdc061f6e2d51b2df7a30002d2ee11794d2773363a1304005ef, 0x488534eeea7c9a883a06cb9aa56ce6bcabdf7ae25e81d09a1b438dcd01dc1fabf86829ee757ba62444d608cb010fcc6065ec569e634ea08c883f71cc1e5dc282b8fbd17a3364933b4b1343f07e001bdf83333010ee83f701, 0xa6f997135598d2f86c34c11f7a2d6e68cb4bb243f0000114619b61c178dc1a9f17af57d96e2dc00015d8370ae5d30400006d96c48043f3d009e53d3e173dc5a36cf221f1a400646035b047a93400c160c21698ae5fb5163c, 0xc0687aec1c8dd002c1842d25362becb9d41f8c005800191b1e13400c9100d6c11ea160a69ddd4f935107403085a62becb9aa56ce6a7b9d5ee8bf6a2624b0465defbd60206044b795a0340f70683a11fc3f5d0c3734387e, 0xd4b273ae3a10004d003238d965dd2a81a181919d0940d4988f52c9ceb8b70002552680180d0c0c8c9298965ae74e8752623d4b543ae15b9388e0002552680180d0f5d82303231804d2391823a1469c6b65a38aa01f800134, 0xb08e0819770fc0687aec1181919d0c69d8a5351a44a935a9f9fad18bfa82348002680182c238d969572301a1805ddd0b962061fb26a20010fcc7aec1c793729b2322c69ee8ad62ccd1e7539cd90cf2928ad58d20039c6a4, 0x7e6b584a1a2546e7887933a8039d685b16e09c17952c1960009a64d440020033f30343d7608c0c8d8f0658584aa1f91c177d9640d6e65a8d388d56169d54e591a44a05e92eb16a7a2a736436664a69453e1ed0b00009a006, 0x546b56601a25a032c006e2e0fed04a5401e68ee022765a00000470ac5a15ef80fbc56a9d51800a26fd625e80683998b1c4abd6021f9df24f8a9ef87b94ed8b66c72e0ff7e465cc0f6868aa06e21ce4ce5d0cb001cbaf7808, 0x33da30cf000d8a5362fc4ad4ea8c002dccb44d003238207b2cbb87e4aa16326a20bdf7ac043f30343d7608c0c8d8f311969d540b9cb2348940bd25f3ff6ab4753d156427373344bd01a04f08d7683a11fad1305632f43438, 0x343d4607b433c8c225ada593670cf00026801b9f903f69b2d25d15ccdcb9cb65a2ef935105efbd60200d0f518191b1e513a81c1d64a3b8978ad3b680d027872f4fb683a11faec50ff3707d963f6af2b4304fd0f06d6868b, 0x3fba30999218091cb83dc2b386780013400c8e365a55c8c06860177196e85cb1035b81f82c64d4400207aec1c7927125f3f5a345750666547373ae163d4e73625bca1aeb54cf4c033c0009a006e7f96881977c9a882f5808, 0x5b80009a006471b2d2ae46034300bb8cb742e596e65a2061f82c64d4417bef58087e63d760e3ce5c67b32ea3cef89817d1539b17ca6e668973723ce80d027846b963683a11fabcad0c1fd482d509ea4b438fbc57301cf68b, 0x4ab9180d0c02ee32dd0b962061f82c0081ebb04cf62dbe18ad6e24be7eb468aea052f99951a7c9b8a403f000c564d003238d969572301a1805dc65ba172c40c2c64d4400207aec1c7926a4e14dd479de6e51539aa433327c, 0x2fcc4b2301ad823d489a44e80b076294d470b792a80000d23914a4b65135e50aac3085366aa380008c93de939aa534cf000c8c612130cb0004d00301a1819192aa382efb2c65ba172c1f93da349b85343f0002680191c6cb, 0xdfc1580062bbe18b6f78087e6f872f59c8333047de8bd19b24dada5dc42528c133aeacdb138bc27f03c5e000bdf7af40e84d0da1f403410109e6aacc11f7a2f466c9b4b4619b61c178dc1a9ab3af57d82c8590004d0036cb, 0xd44c4889a44e80b042c64d4417bef5bf31818f2326a04d3a712a9dd9d5eea6aea794873625bcad01a0785f70683a11fabf8d0c0ac6e6870b38aef862de5c2f03fc029e43ef45e26d194df64933b4bb8bb71b5df015b938e6, 0xbd60206063c8aec4b5117ed966782b6c4c7c2f34994d3bb3aa6aea730073625bcad01a0785f70d08fd5fc6861b93c90762b4761669be650ac001c3e631782f000006d99b1189a381780009a006c8c06b608f50fd15f6597e]
private def sub_c_0_3 : List Nat := [0x46200351a59a6e678005eb011900e0a97684d25a8d6cbed6a2eec306c4dc7ac5f767e1640007e1964d003244e800687aec1c8d15c2b312d9656e6ac5cd8ba83588560019180d6c11ea4d00307e226913a02c10b1935105ef, 0xb01f960f4048844c658565585a4170d9765a8d1969bc7da778d24b8c996a521942b65df58ec70b2f292c99e462a9f19e19d01c2e3db41a273047d85600056d22740c577c316f2ef688c58a8899462f617be13270084a046, 0x1ea4d003056d5d5ecd569f0b016560f4022632f49fb5d3b2900d0002680182b6ae0b1a872369f3555efaff5d0343d46076220712b5249ae7fed42c800ebfd74a0eb10b00009a64d4417bef580800cfcc0d0f5d823032363c, 0x91c44c6c80001792489800c8c367240d900191b238d900002f250cb001919532acc4606b64589d75adaac87e0019180d589d53a676455e40a8028e517d5dd7ce76500b2003236a9d3206b64589e729768b8560019180d6c1, 0x79783deca682dc003b0808e2ef78098efe481053fee07ba2412af2b0ccdfcb7497b625b80072887c954000cb26836518800c9a4d09a000c9f94a17134001a883c08028e1e0001e238bd1d055114658faa9c6551244c000d9, 0x1963675324bb1326922135c12021f9e55b86c392cc4cd039bb41f1061ecccb746840c81de196e000018658d9b1326922135c12021f9844af906789f15e4dc9f957172dcf780992be481053fee27ba2412a9a6e32d88c54a4, 0x89929b338020020c4c653a7fabe43dd46adace400800e281ec3d80029e54b0e152001ca39b27c001c578b813082f7b6df2ef10717b1e3e0d6eec77ee99a3b81c5f2d30e55de4c7d7b2448879d88daf0b2f1edf2c62800006, 0x1b2788e2d13d7c44d878062fdd8f5324bb13894fe232415d1f1f465559ac64d244d9735d44f61011c5def013db61044818ae4fcc9f23cc3b589cedf097543fd3e1917c6f21fa3ad3ec7638fbbf21fa7a369527ee1102301e, 0xd7c44cbf763465d1f1f46555989758ecb9ae5bb5324bb1326922289010fcf8af88003bc0013de00200315f2ef11c5712f6138bb6f94d88de1c9c31be473d5f0ed10f08d89e36e9e7c397a5379630e0080072ef11c55f98cb, 0x740fa9d19d8dcaf607f800dae1ededee8dce5c434b88dbe7e8498007baeef8cee761824d99bdb3b5b7cfd07b001cbb70812e258adf3ed2dd0f69cf6e7200769c41f4dbe0080072e441934031fc463394658d9414788e2d13, 0x9a2f68b99f777624c007127bfcbb7089348b345ed3e5773c6cb9e27e63f1875901dc005020000c520500a000da1b440a38cc4fb636a3b7dc23ff6a84075f8adf53f43e8459c4814000edf70ed1db0f7df36d60243ad21b97, 0x7e6c3d9217e196364c204066187c3d891daef6fcbbdf64ec46ff840001b8668bda31efab13fc622c2440072edc3c4b864d17b463df3ee90f600009712005d91ef840127b5c3d9da12389c20000e6024448800ec9c49f26e9, 0xf8d6c5c03302024eaca3367a5dcd706e035733820000c52e347f800e5db87893f361ec909a808daef6fcbbdf12387ed8b806cccc2ca2f266d83f7436bdcf765da3460d3329c47b32a31b44980064ec46ff891001cbb70f12, 0xe25b842070c0f7345ed3e77b6ee7b26e9e36f94b9801001af8658d9b12e3c86113010610f11c5e8ef702072edc204b893f361ec900317eec7a9925c9a489897b09fc441934a20939a2f68c3be77b7d91203df1fe2478761f, 0xec68cb1f24b8caab1448019e5d26c365e4778ac00800196365c790c3c471689ebe227d1cc20087b800599801000020658d9218610f11c571fd1e89ebe226f710507800d894fe17eec68cb1f465559ac6c4bf3e5cc9187801, 0x1ca6dbbd1a0126003b2f841260012c24be922440000138a5f82038f0f001dc8f634979743d800c7601c0380071ebf31d8070f0000f11c5a275035f258ec6100001e238a32c030081b27f1c7a0a219d1e89ebec4a44cbf6cb, 0xc1854800601c8c4d5b795200024f8eb7b6f16eb1ae37c724e800533c2424c00144f05debb0891000004f11c50f624689d40d7c9628887b000004f11c5288e3c3c0077222464ed7bf05e03b0e251262440075f38a51049a58, 0x230667aca782ddda599b0a2dc00312f61d7d8d0e294421c61754e46c0001f8ee111265489d6093f9de9a5342ebf5eeecd45ec6dcfcb24b66c7b1bcc678db7a481b4b3337853c769617c4fbdf7e815a02e28632dc000a9646, 0xd635ef23609c698009d1521278478e9e238a513b1e9b2ddb3e89f590f0c29a57626677652272e6e313985e6ece05b8000010f7aa4039c521c61448d7bec6963571fcebfac4a224bf37a6f236092a424f8eb0dc69d8636903, 0xcca628006a33c4714a27741235ee4e96e001e716a0910007f000e653c4828860785129e3a6c5d2061ec0069971f5543c0003c47140087b21c61754807123d7cb76be58344fb10780020000087bd5201c87185123ab8fe75f, 0x1f1e583d8003c4714a2001d461ef5f49daf65fa88b8fc8c01c0677434000400001c4da8f329e238a5103d80600ee3d056a92181e3a3ec0b38a2547ad48cb2773187b0000071307bc8c033a096e2d46283d80030a539f94e0, 0xeb43e26b45e206a8c00699c0191806634275824a9093c23c74c8b33e5cc2d959f4bd2d2b7ff566c3d61b45bd3f4644005e9bd0ce4fd000127845b9b72c2e7d000699c8c0331a71d652c2b1add4322000e2944328683b98e5, 0xe3abe5bcb36b74dcf0edc012f77ef1b4a622002dddd612ebe40016a29d3656e000288714f1001625ae3aee99c8c01c0607b322a8f5f2d4f05327a0985a24004000073f9918061e238a513b1ea34649625796a30a53aa9d12, 0xc86da1d95c8b8ef0eec594b7f704503ca7640038c3ca794003688a2da0f2800711140280006116e4cd9bc8936f64d704b6ec1ed9b8eb427192a9e1800127c7704b4112f6fef45947196f5d9000eb0dc59cdd971800049e11, 0xb74d1fc9dea7860034c8073259180663426b805b7952e3b803aeeb8653dd999bb20c6fe1e18001278478ee096dd83c9ab116e4d999b37b6f2ec84b756954da2ca758b7ad01d9000c22c45b93366f224dbd935c12dbb07b66, 0xdd17aaa0b4d04a0038c02504a003006106590b800665e9f58a8796a2efdd613000d338032300cc684e89a893c03c7403991ebbae1890b0002648b01d45b929e607516268a712c5fd7b36106bc3c878d71bf56d038e5a5683, 0xc878d6ea681d06b3967f0a87c003006460198d09d1f466cccc03b1326b824a9093c03c75b4025f59e5228b4a685766f4dd868f642f5025000cd999f2ec01918066342744d700b6f2a424dd93f8072f9c1d7887d2aef99025, 0xab91ec005bebb2cd634800d3201faeebec8c03214666003d79c3c61eb4af62c600c684e89ae09c038478e991d70ccf9742e6567d19b025c6b7530a43e59212db379483785427c5750aa2aae457000f9ec903a8ae00308f1d, 0x7f16e9a5b796555070a55b8f643715f2ebe18b62b800c019180663427424f8eb4a26b805a3dea00eb23ad609c231ee4bd5c518ab9cf62e740434753f67506d486800c8c4d700e1153e0b143efe73c4c486c0b92e00142a8a, 0xccbe32144a3627640b514ec87853bc68021a1bc40800d338032300cc684e803991a24af49ae091278478ef5dd702c000ebeccce1faf461eb509a144a3edec4cb514e591de22bb2910590f1add4c6f0fb40c690dd8e741b73, 0x3b125c0062bbe18b589712166191edd9e7b4c7391d4248725c00426ede43400699e3b91b048073234495ef5a26a24da56000198d09d611bb2dcd9b379bd356e3de2bbe18b7970812a4d09a5de165550700b47bd5c1db8f5d, 0xbb2dcf04b42c22cd9bcde9697785b38b0d71d74c8d12e0efec9ab47bd556d95371eb515c03abd6dec4800c7bc577c31688121b89431c9729d687ccf4f10200312e2bbe18b7976b8ebafeea0b368e53f092bf992fe227ed42, 0xd07c296510d000b7d94b3321a0032375a00f4495e80c16109886c2894692cb514e591ea01292504a0034ce00c8c0331a13a32344849e11e3ad2aecb7366cde6f488159eb3b85081001a64a96011278032300cc684eb8eb4a, 0x9b209400699c8c0331a0073234495e935c02dbf04952c23c770075dd702c000f5a103d5994b33e5d0b995825c4a43431b2a80ceca1374f4da6de8d0250012bfca96a80754481c26000bbd94b3365400086e43c6b75340ac9, 0x3a8e3c8618443fce166c525133ec92a0d8ca58f5fca121a000128cb00c365c7984a8144ba7f4ee70af566c9a1020035c75dd3264723007a240315ebc304a650d04afeebd3c12800d3391806191eba2c0008253a92bcb514e, 0x21a5a8a732accb89a7010d0000968bb09c4a01fc232a0000945849eeca4375757b654cae8b90d001897b0d4547ec2403b2b00000751f9c3a801d44b8f2186110ff3859b3ee50a0dccdafe32b2a000007d24af00fa8f3be26, 0x61b47332e26e73b0147eab103248a490a6083c4006460347adc9cdc8cba8840800c8c068036c8b956274cea9401579028560b399751e26e83a86ac87e51faaf9e0f1e8c0942b0000022c01288121a5ecb05403a809400025, 0x8ce3c4000bac8c06b641ebb12e4e3cec2425159361a09463c400646035b22c4b933085a4788bae75ce0a0665d4642b5455951faae497393ce2e800646367a7c0d6c8b122ea518ba001918d9e9f2d26100d6c8b12e4d896a2, 0xc8c068f5ebc215cec86d0342a84a339e70002eb2301ad907aec4b931038f9c3e6341a52486c664d3aae5b4a04d9ce35a8f99466147c80070f8f87a90aa28434006460347ad562a60fda8f4de3e4b03c75e10ae7740d0aa12, 0x1c1a70e525d1c9199562a68d745fae9089462e8000bac8c068f5b931e23e5196bd2c6a3cf3a6c8cc9a5952468ad40f5d925d8919c7880051faf72301ad916272d6a8ab2ca800646034e4f616c38ad999360001e23e547ebd, 0x1ea380854a4497ed68a17e1f20032301ab1201b64056174c49868e4ab28e878d17e72158000bad459180d1eb726a3d536ab103248a490a9be3c4006460356276455e40b997afd1c1c80005d646035b20f5d897263c79ce9d, 0x440736f7deb010fccc06cb9d49a47a8e021037ec4bdc667cba0830f6497d30f6e233479f19ace5d3324f3800bdf7af2301ab13a0785e84993a1974df23ce0035e1aae76696269a500092d14d149a9b2c84000c8c069c9c4a, 0xb13c016741fb381e985df434db884a4b7d6eca80072ec9a882f7deb7e65fb230e0d75af00d589c791360c844c67c016741f9936703d17d6177d37112b4d8001c183506a0032363c488b07a00f9354068f5b93d847775e64d, 0xf64fe07de1ad0c69b7109478719507a0e4ffb87b26d718cf09edb36da4e01e061f4470980023b06bc5f8a8130829fd5a2554fe0039732be2a1aced034c4f81098bc3001b876b8327b6cac0072ec9a882f7deb7e65fb2301a, 0xd847775e64d440734c07409d5cba2d2e93e13af216e1025a03b83c2683ec9fc1d0c343199b42e00116b97646c786ab5e64d440736f7deb010fcc706ba3003d46f81a3d7625c9d5906a8ed3632abe513321680d03dc1a0e84, 0x3ba3807a980a2879f1e1aad79935101cd010fcd34ecb9a89ee75108e5d16a132e985c7c02f9ed89990b70f64d01dc1e1341f64fe20c8fbc346982d8c6128f6d9b1efda4e01e061f44709800008cbd91b1e244354068f5b93, 0x7f0208eadf289990b01879d01c2d3c92b23ed06aac4d91b18f0d0747f315f8bf19db71acc697c7bb76bb438529e5f0005ef7d45aeed34428b3b235800defc1b85083dae319edb362d715c006460347adc9ac1e809107cec2, 0x61420895c1f89a1e4d3dafbf4273b230c7be1277ddb759ebaece17c001c44248490017bda39a7bb669c0070acedbdf83333c8d8f1221aa0347adc9ec23bbaf326a2039b7bef5bf3e8060134ecb9a93a8bf0f51c037ec4fb2, 0xdc4251e1c6b0018aef862de5c021f9a44e80f71927b0c3ce7a2b800c8d8f1222c1e803e4d501a3d6e4f611ddd79935101cdbdf7ac043f33009a4700f5a29b2e6a4ea2fdaeac49e79e509b85333def9d8be01b08d8ce27dae, 0x4f73a8bf6ba21037ec497cc5715ef84f2c5af872f5598d71353603673c4ae17b411f7c03d941f08c26ebb97c0017c316e46c786ab5e64d440734043f31c1aeb612690347adc9b2abe51332120ed0011273b41f643ef0d1a6, 0xc3483f7192b89a6984a1d2025b84633c266c740e8000e5dc578cf880d6769d4bc407874ad11d200002365f40c5715e79537cbc9b000646c7891160f401f26a80d1eb727b08eeebcc9a880e68087e6601348e01eb45365cd4, 0xdcd1ac0071810a2140008318ccda7b14f3a4000042c1e8060134ec2c8c068f5b933ba3d470108ccb4df2f4d44f637d56465c78910d56bcc9a880e6defbd6fce75589e5d16a174ebd01a0422341d09ec9fc700be59087de86, 0x256d0626e1a34f810e9717e33b6c42bdd2e3da1c2bea8d653c8949781e21400497e33e20358cf07968a4b800e3033c6780072033c6780018c3359b497000e40668cd0019d8f86e1ec8c336bbdf77af6cf9171c3efb4a8bef, 0x2f9995361e79e54df2f1d0e14ccf7bf0610a06c2363389f6b8228826151360f9a70f36befd09cec8c31ef849df76dd67aebb38270006769e591b1e1aad79935101cd7e66000d1ebd853aac4b93f64fe0411d589990b01e80, 0xc8cab35e01ab12e4f85333c5b9d9ee5f0a6f8ad1dd594a2bacbe44cc069e48fc8d34e0018528ab0c5f000646c7891160f401f26a80d1eb727b08eeebcc9a880e6defbd6021f99804d23807ad14d973527517ed744206fd89, 0xd97ae84e626a6e37e754d47e602326a20bd77bf1e1aad787353d99534eab2c49d284d5657485f89990b40044683eca010fbc344af7167634c917749c050db8136000e2abebb205b7be915228004774de53bdc820ccce9000, 0x10fccc00f51c037e1304403b6b8229a689b09800094df18af975efbd66ab2301ab12e4fd970010913301e80e16698cd3414f513664c9faaa17ce32868c237a13000583d01220f93009a7616460347adc99dd1ea38084514, 0x3591b1e680088d07d9700c843ef0d3c392e0032363c355af326a2039afcc706ba034e4c4a42673d25e266806823ec959a689b0980064d4417bef58083559180d58959cba6ce32a9925f64b80012991b1e1aad79935101cd, 0x21037f5e1aa13915cf389c0009132301a3d6e4d60f401f3b08ee9801ea3806fa69211aea8a6cb9d5351f9808c9a882f5defc786ab5e1cd1398993d99534eab3625374d909a4be3389eba7db32a08d1342289c0019db26a20, 0x32b7d0d309408dae43d000616c92ce195001cb8bf646c786a8d2ebcc9a880e6ea3010fccc00f51c037c0d39394f1352cdf2e01ec9fe8450f4076fcf6e256114002c1e809107c980c8c068f5ec2726774700f5a29b2e75269, 0x3bb12b6107a000913a02c1c8c068f5b93c783e4d51804d3b08eeebc1ea3806f90834afcc0464d13888351a32c7dc6af5def39b55a73e99d97350d38450f57c8cf4573ce1140072e2fd91b4c81ab12e4f802ce5d3ec9fe87a, 0x210000043f3583d00c0269d859180d1eb7267747a8e0211af0d5244b1356670537cbd0bb85333defc19289ef89b1addd09ce03b6f93a420ce9c04861c3743e40000876ec31e39f2c3f6c5381bc1fe27000244c8c068f5b93, 0xe80068f5ec3d973ab9c589210b392a1a75d34848400072a9a8d3800c8d8f3205f2c9a882f7deb034e4d2244cd03a1343699011d0022b284f67af11f5cd4dce1608f51c14506f97ed9637232ca0a6fb127965ec56748e80f9, 0xc8c1175307a1eab047010aa285fa501aa034e4f11a44e80ca13d9eb1bf197626c3d973a98975ce700208470a667bdf16f067b97c29be2b34e74a260f903621442800c9a882f5808c8c1175307a1eab047010aa285fa501aa, 0xede1402800030a5a8a776010a0032301ad9015822d8998126fa8ea1e8a1e8006460347adc9ac1e80910229842d31753d881c7d98f619dd1ea380855149d5b2c22800488b0723045d4c1e87a8e0215450bf4a010a69422800, 0xe7ec4e25468d843e40005608b9180d589ebbcea4e24b2b41f8005eb011900e0b42692d46fb5a8bbad89b8da9beecfc3d0000ac1172301a3d6e4c287414b1ad52e87ee85d7028000c8c06b6405608b6243d1854c22168b859, 0x211abb509a53a479c0007e0ac1172301ab134424e1033a07480005608b9180d393355a7e250f51c1264e80000fc15b2301a3d6e4f9fa29eb8441561a500015822e460356273ba7dd792707c9080019182b01a3d6e4fae169, 0x65151ef7deb010fcd34cdb051a01181e11aed0600d13e017c87d84f34cb40140002c791b1e050c9a8835e1cd2d21582281a3d6e4f19828e0013e0f828001c580b3cb47a984006460ac068f5b93eb85a58990a3011292e800, 0x73d8b9f3894dc89b00064d4417bef58087e79180d1ebb12e4f40a303c235f42401a27c02f904fd0cb40d126a00191b1e05662614326a201f3af0e681a3d6e4fae2ac453cfe2fa1564362422a4b2b5d8b65a5d1eb4506f90d, 0x2b5d8b65a5d1eb4506f90d65151cb4850c9a882f7deb7e78f0e682896c58e6da6ac6713d677b632b67037b0ab5c9b1685adccfbb995028001baef732a65400336db3670d26db32a0017bd4c344bb4b400062bbe18b7977b0, 0x509ab16a51be121b15a3b0500016aae9be49a8000566279180d1eb727d7156229e7e3e75e45fd5c140043f308b626b123b4c3300140280018aef862d0ac8a79fb13f699180d1eb727d7156045b135887cebc8be85590a4b, 0xd2437e3c9c83cc7fe8a4685fe3607850d1b00002b045c8c06ac4b93051273ae9aad3f44081c4a1ea3824c82800014326a20010fcc2b045c8c068f5d897278f125b13e7e8a7ae15a642ab3b16cb4ba3e75e0f58bf453571cd, 0x3fad067dc721f661c8fee22b40002b045c8c06ac4ea1981ce332ea33009a761304bf78f33b850c9a880e6f4fe757bef5bf3e00b3bd91953c21bed76b934c25078000010fcd3562d4a37c24362b47638000695d2fa5b11624, 0xadd3f9cf3ac4da8f32deb010fcc2281a3d7625c9c993009a76150d6083636590da2936d3d9101c158a6023b4c38aef865ec5a3c22615a1ae7f7d9cfb1c00032363ccee14326a20d427379d626bdf7adf981a727133400d7, 0xbdf7ac043f328061017ade8cd36d3dd52ac48ed30e2b21b7c32f680d027846b9fdc5ad07423f69b53ec78030f6661ef96428e5b884a686c343cd95a92e8f8b9472a881e0c00062190643400646c780a33b850c9a883509cd, 0x8ccd053dd52ac47846ba3b4c305f1582b0ff7c32f1fd1f78b66d4fb59deccc3f47dc4251476e074045cb5e2781e054158000ac1172301ab120a350cc03d6e4c700f5d831a366479d458f33b850c9a880e6f4fe71ceb13665, 0x4a3cb97487f1f60c00064d440021f981ac8d8f11da61c561fef80fbc5aba418000c8c068f5b931c03d7608568d1b323cea2c780a33b850c9a883509cde9fce39cf3ac4d996f58087e6116c4cc006060017c4b3085a7404dc, 0x8363d37c286c4e3982d832dc2f6c110007200a414800c431f8ad0000579180d1eb7263807aec10ad1a366479d458f0146770a1935106a139bd3f9c739e75994043f308b624c002f896610b4e809b8d053dd523c305c18486, 0xd827adc98f58d1b323cea2061ce3a7940308b7a6da7baa458e3302f0578f33b850c9a883509cdc4da8ef7deb010fce43251e5cba42fdf2899908ad680d027872f1fd683a11fb4e09cc3ef0d686f6643c112dbdc5db8cd029, 0x4417bef58087e61140d1ebb12e4f1e1cd1c1b047ac68d991e75102b060500c22de9b69eea902247698715be121b7c0fee80d0235f16cfb683a11748fbbe4b6f4309452461fb744d21e0880005608b9180d589051ceb328e0, 0xdc231acc8d800015822e460356241473acca08881d524f646ba7f38e73898283f33d6610b4d311eec5679030001935105eb010fcc0d646c78d0733eeed00cab19aeb5d3c28158000ac0a3a7ea1c8dce39d626cef9942864d, 0xb1216f708c6b3216c00646c78068280084778aef862d5d390b19e806838682fbe17e69842b045b120a39d66504440ea927b235d3f9c739c4c7adc982f5bcb0cc04641b1b316dcf2129ecc87f6e03bbe218c18f6fbf87305b, 0x356241473acca08881d52e9fa879c739c4d9dc2864d4417bc043f3c788ed30e2b7c37c316ae90bf8cf216806823ef0d03005e602868f55b63604a40a34c66a29119edc0751ec180b7c55f83d05e69c30fdb10b60032301a, 0x6191aeccbdb124fb5debdf7fe380f961fb2acc073000e2235070000e60248490000a0021f0e5e0b615811103051d3f23738e73ceb32e4d4417ac2281a3d6e4c17ade58660286d311eb198ad2e9666c88be0d800015822e46, 0x4f7d3f9c7390a0020f5b933085a418081a63978a490a2b42040005b0ac1172301ab120a39d66504440ea927be9fa879c739c4d9dc280087e67adc9c67cbcf84f8764dc2360c21691034c4a490a2b4ba785333defc18306d7, 0x2075493df4fe71ce7136a30a1935105efbd6021f99eb7278f0732515d29aaf96331f7a0340e84d0c20417ade586360c04e0a1ac3c878f59b7b8bb715acc66693d4e63c671a4e8e600015822e460356241473acca08881d52, 0xb6d89b8f58beecfc15800d3130c2d8000a00ac2b045c8c06ac4828e7599411103aa49ec8d626cef935105ef7e67ac2d8e6e5dc2928e765d719c6c1ef3085a5dd0f79de4653d48d0560002d85608b9180d589051ceb32822, 0xa9a568005ef6a57aed7dad66ecab64b4ebe77d59d940000d8db2e07c10d3886800680ce2d78e60017dad433f680ce2fbe676cb6b46c000051a842864d4417ac0405608b9180d589c780af201c15d2d09a4b51ad97dad45dd, 0xbfcd56fc3542b4398000086ff772d8ddb6e3872f5b491b0d20735bdbde5034066e682cdf38db5b79b25af5fa2b4ce8ca800cf2021bfe1c4e2dc5f9dffce83733c15a667cbae1410f66cbd8ac674d94c91e15a000dc59132e, 0xc0bb2473000010dff0e3711cd6a5b2debbb8d26d8ddbbde5034066e668d059be71b7b6d6de6c92b57eafc35e6c17f8ad000010d50ad15a0017ac0437fbb8d26d8ddbc38dc6f7bf31b0d207310d2806574066e6839c6daec9, 0xddd69764e8c0116c5b815a32b7faf7debb5ba07426806a59a9a2b3dbf5a1f45c6966dcbb805c2113ece050301c106332030000d4dac5fa32a001b3367c0c568005efbd6021b8b7fc396c6ee5db69239ad4b652b4d1da4606, 0xd420ae6073ab3039b0fb80bb4d4b35345ddc022d8b704e16b6d2e80d92568cadfe67b7e86e030666c8996d4c0600002864d440fcf2363c0f40a332ea3cef89b9cf380add3c1110308a06ac4ea10573039d5981cd87dc05da, 0xd43303a7f38e7389b3bea3ccb8f02864d4401eaf7deb010fcc7361fbbb6c5c034a6e176b77030688d1ad4df7c0fb25ba5b5c10cfdb3df60600002864d4417bdf9e46c781e814665d479df13739e7015ba78222061140d589, 0x3780bd6f2c39726026de6338200340341bdf7ac043f3bb786f0fb37c3977138dbc668deade8e6667bdf8332e374619e7090b332acd5000e5d70844fb330ecbe05094b323576b8e60001581110308b9181473a03562415d98, 0xe7389b3bea37e6d5ce0f2eb85ecd8ab3010319ea4ade47d62c408000a00232363cc9a8803d030be56c5a9a700ac08881845051ce80d589057662f7debc67a07426861b990b40341c35a8660665aa49efa7f38d47bdf831b8, 0xd00d070d05604440c22828e7406ac482bb31a8660626cee14326a200f5810d55b16ea2041100006191b1e050c9a8803d6040ac08881845051ce80d589057662f95efbd78cf40e84d0c373403411f7a8660665aa49efa7f38, 0x19c0ac003f31cdc2999ef7c5bc1b3b5f037461b15d99dae3f78bf01db6241e9bbc0ce0a121028001c5014028000554b8ba37d489c14000c8d8f02864d4401eaf7bf30618cf403411f6089a3b66bb608800646c780c321633, 0xa09008a7881001ecc95f2edc5bdf840ce00014326a20bb77bf2363cc67a019bdbcc84d070d07a1f6d1f0237ac377aeee334b7b8730f87e0441582281ab120a0819e134a7424e3f81aa0ac1843d4ea204007308780c000711, 0xa81d886b8ce0001430de1c7e791b1e64d4401eaf95efbd78cf40e84d0cd57403411f6d8f2161a2101f80405608a068f5d8972637040e26d89ab90ae0d93892d89a29eb89747cb28643ed15654719cccf7bf06ec4c8c441e1, 0xc377719a61cc3e420113f30ac1140d589102338d29d2e73ce350830a1ebaa621b93680bcc050d5b7c284a0810016f2de9033c2fe06a82b0610f53a8300001f811050c9a882f585608b9180d1ebb12e4f136ae939d71182ac, 0xd42ba8184c4b3354856f0ac5a944305f01cd8ac0d8ad001065fbb131cc001a972e22fb84c662715a3577113f24704c56800e302b4568007202b4568000a1935105dbbdf91b1e633d00cdede6426838683d0fb68f811bd5eb, 0xc67a07426861022b7a7a4b627cfd14a5d1f2695908f5d5c33a51c4d1b89468a26a10200040850c9a882eddefc8d8f319e8066f6f321341c341e87db47c08deb0ddebbb8cd2dee1cc3e4203f0227e61582281ab1274a4de65, 0xd1848d9bdbcb4edeade87e0ac1140d589051661752e9989c28da2db05f434c00280017d345b55d0f7e091800bdefcc869401b0001a3b4885e36303337b70d385680021008b2363c0a19351007abdf7ac043f30ac06ac4df2, 0xbdf772f5b4915a3608407e044fcc2b045035624d29d2ccb548144c05d3c2b16a510c17c07362b0360a000646210694e9738e72141f9e3cc9a8803d61bc397bf0f808102dc6edddcbd6d245690d1b1a0742334d00d06daec9, 0x3a5ce79764d44186eee61cc3f76f1e07abdf7ac818f09323d625e80668cdc180f00013031360d93945d89a29f684340007e0ac1172301a3d7625c9828c4d273b175c5580a000050c9a8832363c0f576f0fe1bc3802040b71, 0x600002864d4417bf2363c0f576f0fe1bc39770040816e37ada48ad1b1a019bda7668d06da9080441580d1eb7260a0818f03c3bdf16f063717c1fb62b063d70e9030050000846460356242b0450441f840850010ba4869a5, 0xe18500003510ce958919230018a62092300040c780f0000e019b46966a785fc0e019f0ed2aa741e0001f9b80bb5bb83d5ad0618cc408000116c5bfddd7e6e02ed346bded13775eb6e0d2ad4df7c0fb25ba5b5c10cfdb3df6, 0x8326f0d41aa05f294ce82f001cc2151aa000e0c570ae001c44558ab000e0c558ab000e019b0cf8769553a0cf000e019b3f81c033e1da554e86000035366ba000d89603a26b15df0c5a50332140000dff89123a3fc81793e5, 0x1cc20a12300014326a20bd6020f3828b62dff2363c1031a5f9b8066c08aed6eebbacd4e905608b7bda966a68ba8c0d5890fd994840f0aa41eaf914019e38055b531f6d9b02375bed90b0d37a689ce39c8674e848c7f8ae, 0x356243f1d2cca141f9e4d4417ac111083ce0a0045b16ff775c05daddd8f0408f0aa5a8d9ac69d017bda966a68acd83d5f2c843ef0d366c08de8a018019e2ac7002fe4048f7101ce25dba8fa825d8f981780023247091923, 0x3ce0a2d8b7fbbb7af2363c102cd634e80bdefcdc05da6a59a9a2eee66c4203f0220f41582281ab1274b32ea31e154817b700616976495a32b7f9abdfabea501bd18019e2ac70123dc4073972e9981660c382f00015822e46, 0x667c059105dc08568ea822001c502f05d00015817f3f6268a5908f91ea97525e460356242287ee9e7adc9f5c559d8b65d14210694f3822c7814326a200f402086a6a04400192830068f7418000e30174180000a193510008, 0x347aec4b934574415675c05e0032301a3d7a64290280019180d1ebb12e4f1e05608a141f9808c9a882f587a0fc420f3828b62e01bfb361031a417f4f496c4f9fa29eb8974d2b285585a6fd8ceec4785fc4011c00c01170a, 0x110c8b19e421f7a03b861a257006434025321436b883064f6c22800c5b7c315ef7667c2af7edbe2efacf806b9460d0b6e04bb6d1c28000d3133c22800d29a5f4964bc999354b5eccb8a6d4211e25a4aa46830000088bbe46, 0x347adc9e260500bcee90a9a89a52245d6438f316df0c56117e284500008b7bf06f7bc2b3b3332b6507236260500bd223280347adc9c5d2d26510a9773ba42a6a269f6b3a82c8087e60c0b2aac1eab0763d89c78114cf259, 0x2d265134fb5010fccb2aac062212f9633c8580d2c99ed01ed044b4184386922ee932e63ce017368bb82c1852dec159a3e040bc0038c0c70ac002f5eebcd41480064655806ac4a8a59ca9d74d6f0a00001114142a5dcade46, 0x3ba42a750592b73501807abd69119445d2d265134fb5010fccb2850be58cf2119ed01dc19234180380f0d05ececf0c2800008be9c4a72ec8d8f3130222825dc0d1eb42ae4c1402f3ba42a750592b73501807abde9119445d, 0xbd66512245d2d2595193284d3ed4043f36423d46faacd89626f96334b267b40770e17ed19208994780cf6c02257b8b3b76e326a1f7c0bdaaa71a308de2e7bdb7f1060a000022f2ec8d8f3130222825dc0d1eb42ae4c1402f, 0x2b65072301a3d6e4f1e62642a0a017a443ba42a754d40b20c0045ebbde1143d050e0100422081bb786f0fe1cbb8dc46c34915a0a000050c5611797646c79898111412ee068f5a157260a0179dd2153a82c95b9a80c03d5ef, 0x1c956755aa651e7ad06a129ce1400074604a11400646625a645d03000191986ea91740bc0002228256cbb82806091189845e9c0bc14000c8c068f5e5ad333ab609caa1a114006460347adc9c5d55917e6beb806000011177]
private def sub_c_0_4 : List Nat := [0xb22573b1e11c95679c8f151ea9b55f3c400d06e6340cdda06e69eb726848a4c652379b19b9198a51c8bb43fb397aef8acf3c9a10fc05e0019180d589d900bc72559d56a99479ebd9b3ca73a120b20032301ab120c36402f, 0xb393edab0598da0a00002800c0bee56806837332301ad91734111ebb135787255940aa9b55d1cc4c1644ae7623841313f2e02c5e599e2d6057c37305e9c29f9bebbc0b200011028b95a000364603562417ec8abc8168e626, 0x35824140000344d411000c8c06ac4822051abbaef5f4fba842c006d900bea2d1703400011646035624145ca00da0364341b980bc18200abc392aca05474a3d536aba39cf3137391e2116f5def6697b80b8503c16604a8d7, 0xfcc04089111cb99985900006811028b95a01a0daa060d1003634b98d02d602fead779b4b65b7c1400001a05008803634b95a01a0dcc6816b017daacdda0741f33eacd8db4b36bbcda9a35e90600031ab626d36f817800, 0x103662792bfe15e9cef62b106000185cad00254408810000681102800e01566dcad00d06e6340b58b2943afee2dcb95087e666fb28b31e102001caa350fc0033368057fc295f2c28a21e80005006172b402fe5fbcb99985e, 0x15a0000d5cad016604a80700ab340323aa2e2c0ea677f0b3ec418ad1060000d0280459d803806264a9947e34b95a01a0dcc6816b017e6e9243d895d58ab9ccc85a7ae5c05999a7e604fac5680004401c0355e06172b40287, 0xf39de9f51b0001caa661ae0000d5cad00d06d55cc945468b3201dc0ec09f8cec4e33c005cab9b9b4cc341b9833800028d0139eae27a4f38af170bae47468aea2cdceea46380072a72c5d000bd6483539328a6510b0463, 0xb95a01a0daa060d131a5cc6816b017805e7da7c42dcdaf757a8b8b0d479dfa3045f2d278ea2cd943999c387ab3025441e7659486a328ad18ea1c40a85c5605b175f02f0a615262d66dadc67a631aeeb2a0cb0120360c7081, 0xb95a01a0dcc6816b017805e7c216bd88319ee3d7f557e5cccd800de5fa20c0069898e3780001a00a01abdf5fd5d5567da2d081d8f518cf001a00791e28a73ed7f2fde5cccc41800034088146ae0b001803f5fd80a9947a3a, 0x66da9ebf2989143c00001a0440a316df0c57c2b3b005e7c01b1a5cad00d06e6340b580bc42c5300f5ef57785cefa9e9b8e0460a164ef8ac7c39000492ae83d87000023865f710df0000681400600fabbafec054ca3c18634, 0x51e01d536c871f55f510839e48eae6d7be15bdf1681ccec18067142be1b9b158df27e390e28f0ec7acf51e5d7608046f80003408b516ae9e401803aa651e0c2e56806836a802d7bebe715051feec742f51e3ecbadaa32a2a, 0xd5c16002f3e00d8d2e5680683731a05ac05e214408f83d8b50679058a601f640839e437e2d62b3bc7f4e1785a219dc6f80005006b5705800c214408f800bcf8f62d419e4171a5cad00d06e6340b580be298747f4c17afec0, 0x71e416abc53d44d0c6fb33e5cc18721c53fbd8f15d0ad47a99b4d374555f942aa10fd5ce8b2e519e0000d02800bcf803634b95a01a0dcc6816b0178858a7aba7957bf0b9de9ba3038527715e3e455186bf2851c80001401a, 0x10a01fafec0474a98409ec1f0b53640839e433c791e28a7e167de7771f4dce162b4555415fabee142040001a0440a35705800c204f60f85a801f640839e5d7f602a651e8e818634b95a01a0dcc6816b017805e7c216bd8cf, 0x687a7c02d7bebfafbb0d8919eb7fa34ceb3a6ad8bee0a8c4fc33e2776033872000035ab82c007d3e0140357bebe207b08cfa8bd1aa00df0016275f6a3e71284678000340a35705806001b1a5cad00d06e6340b580bc02f3e, 0x6836a818344b981419a340b58d96f080621cd0c02f3e10bd7f576cf1e155689a2d1e2001999e2e0efebb5f15de0229ef0f0000068146ae0b172b40341b55731a05ac0a1f1db2b366d3cb8bc095cedadc030070bc37f54b0d, 0xcefd079c746699d9f83c9e1f20001101a051ab82c5cdb95a0199f2e6060180385e1bfaa48730d683731a05ac0a0d0d9a5aa060d1002f3e10bd7db4fc76cb784720f1d479dfa0f38e8dd9e4f0f21e03d40002803408ae5680, 0x45ab82c00600e1786fea961b72b400950a00c31a341b98d02d602fb540179f085b9bd7d99f2e6063d71be39b74da9b5e148d2c547c8f1d7dd86c4d9da8bd1aadadb93c3c40001a00c01f54b0d0a00c002f3e10bd7f576a3, 0xb95a004a85006001403f5fd7dd86c4f46ed2a2532a32a2356d5f8e4c5b7c315a7950b5707200005006b5705800daf82f0df00f62402f5f61bd87a3769512995478f121d8d2e5680683731a05ac05f168724961c80000d028, 0xab83d4002ac5133687d800aab44d168f900006803007d52c3402f3e10bd7f57545e8c3d689c9ed47ce3b38f50000680310e0a00c2e568000a01fafeae1e47895fc729b47b3b8a79ac43d40001a0440a35705800c1786fb0d, 0xe14339626e91c8002e566db9a338cbbb6db2ed3796e019c00357058b95a01a0dcc12a1786f8f16043907ae2b02d7c316cd2e2a1afbe3de1be0000d022050140185cad0001403f5fd5c3d73b8f959a78aadabf1f73693ca85, 0xab6afacb10600006811028d5c1600290500dd7fb0d45e8c01ebde9f19ec26c4ebe061cfb1a5cad012864ef63c47a96318e49aa8a93d62be2d7c03ab06c5b952750633d1d5acb2be1e2000185cad00d06e61c2c568aaa82bf, 0x51f3cbaf805e8d516c4ebe0618d2e5680683731a05ac05f6a842d7bf0a00505763d47a6f1f6a60814de329c215b8ac843436d3f1ec8b6566c6ff972df60d5d28b07e08000310c8021000011028be070b16cf2e5c7b18349e, 0xb58141a1806c680bed57c7bb38ddb5e39b742b40001ad5c16002f5f103d87a3006a8b5ec03e9f19f50082b09b120c39f085b954dc78e9b4991448362b454666c02a61c9278f60f80802040001a0440a003007d5dd87a9aa6, 0x27fc25e797270c7d8483bf1ae808cca2c215a8f9c4b6a8ff28a507f800428000f9a20afc85000e3028450800b95737368a1142003974d2e2a1afbe6db7bc3c4005551f28b751f41e7127bb38e4000068145cad00d06e6340, 0x1bfab82c5cad00d06e65cdebe3c5367b0e4642b8aac47595492195de624280001a05008af862d1e39db976ae0b0018038df103aa586830b95a01a0dcc6816b2d569f00b736bdf5fe1876850f19f11bc313ba9dd1cd00991c, 0x59b72b40341b98d02d65cdc577c316f2e2143384a62721a5708cb9e27e455d03e957d6598f3ed07fe5f7510a0018aef862d128a0cae3e473dc557d13f7b4e808c800be18b46feae0b172baf999aa477886800c577c316f2e, 0x1204281f800e304288500031cf15f8956e36f076ea2878c4280001ad5c160030071be20754b0d0a00179f085b95d7c721e29b44293c8f5aa5c295f0f500006811028d5c16018050ebe0180380510bcf86f88161baa47255b, 0x10243802f3e1ea4141872e0eafeae56806836a9a25cc0a0cd1a05ac15ad96f083f1e3c33c46f0114f781f800e5dab82c5cad00d06e65cd19c25313ee9c56434ae11973cf909f9152bdb81d03e97540fc33f2c7cafb789332, 0x7fd87a3007b13afb970061be20586f3eaf61d783f6993aa251926519c0000d6ae0b00147a905b95a01a0daab98d02d60ad6cacd9b58061be20487030e7c217970757f40ff8aac45f422ecd03f0000880d6ae0b0018428df, 0x102c37548ad6cacdaf0b6a6d7644dff2e07fafbb0d8919f517a30ce838d330a2df0c73387ad9d8886097b894e180fc00715114f36228671ea0001401aebfab82c005b95a01a0daab98d02d60ad6cacd828343060daec89bf, 0x442e5b7e0ff90d885c8000340a306594684da2ec0b90000880d028bdfa005cb6f68983ef76eb6dccd19bda8b4ed3c408000340a01157bebfab82c5ca00c01c02e80c682174ff3e683732d5340b580bc183440a0cd1a18df, 0x1b134cb12d8b4db12e26ebbae11d2581cbad7b3f6f57a912b7c864f04280001a21cc3442e3407fd7c04805d52207218b989c91081b13cc1d8ac48ce1be37c0024420793aa85574f637c00589c47aaa9ea4b19c0001401a, 0x246003b6adced91347291e001cf8a217b2c06488c91bec3ae36791b0004639f1442f6580c9119edab7226f771ca2c08d800ccba8f3be26e827526d118625db7d00b05a84640010d4b8434001ce1ca8eb57625c4c4297710d, 0x2a44eb23142c6b8df0a6396f36e8a100021d8249ab686dd6f401b616cf13b37140285ccca100068f7819af07a8d017bdc691165080039549c50000318612ca3b392d0012712211ed7048e53eaf4743957712a000617c3f86, 0x622fe03188c66646400699ebac48b528f54c4448777101a96f5f2d458264a601560011866c6a22920008c92a23cc4c8f000237cf8a217b2c06488ce34ec3ae095123627cfd14a4b491e798c653a8128d86fa225b80308e01, 0x18d39f1442f6580c911b28447b12c63d7a52506c721ca43bc4ba22ac4671a95a23200308e00c6f8531cb79b745680016028846cbdf3e32447b12c63d7a52506c7221de2472ba22ad8007c2dcd7db3aa9abd936c4c8cf76, 0xeba4671a1104f68a53c79bea647a36f553c5e588c6beaa758629e46c01c7708e011265489d60926ad29b736868576401dbdb8cdcf19379bacd1fbfdea13e6ff970630eb4f0a1000e2227c4f80070627c4f8008e51b48c11e, 0x284002e034121c163aff46a8bd748ce34285cfcfe751f371cba9f5520a462b0c4ec8d8038ee11c0224ca913acdd8249ab6e6d1ccc01dbdb8ddf5a3b676f227eebde0c2f064dfb4aed6508005c068243986858ebfd1aa2d7b, 0xc698009d15212780708f1df0bd4cb5058284576e015a89cda337340e676f9a3b7366dbfdbcdeac2c6ffbf863ed7028a1000c8d8270013a2a424f8ee356c2e31b45d82ba003236092a58d0a16356c2da2de9420018d0a115a, 0x2bc003b0ebe07fd7f570582209ed14d57f36a9ba9942001cffa0058ea18d0fe73eaf7d7faed45e8dd4cb57511f0b52b0c72f0b91b006012a43c88c1356df27751942f1b071fbbb20b0003aef5fe8dd5723135c131c88c105, 0xebfabaa2f53937def8908b070f7cbc0000500882c8dfc69728b2e00e3b847008932a44e9a53426d1766ec3736cecdadfb796837a6ddb4711375f971bf2ec00081a44e7c0ffafeaecc0437b1761b1257ba3165000c3754942, 0xc28b7c31d9d1eac7f89038070003b0eae05622d9b3dff2e0e1edf530c87b3b549e07000011028d03a0c2ce3407fd7f00007e3b847008932a44e9221036275b1a5b47694da234de7bd5760df978cefd87b1178000167a8085, 0xe0f2764f2323d955fa9aa60700000d028d00d041c33311002186ea92842b6e65aa6816b1a1b6566cdacdfd910700000d028045a01a0d7bd3e33f5f72e112fcf1a30dd5250856dccb54d019a344b580bda1b6566d785b5b6a, 0x2f3daf8af881143c1ef3cd8b5df100efeea04f6390f00000897f306b2c5e400022051cb842d7bebfab87249e60cb52cec9d5cba8d1963ea4b55d532893b95cd05041a078acf414200016754b0d10b5ef576beec257ae5038, 0xc4e4fc98ba0f2f4ba06142000068140226df831a0eaeb23dacd6d2ec4e4fc98c0c2840000d0220500e02cea9d3e4398688507fabae50add00d06e65aa680cd1a25ac686d959b5e16d7644dff2e2843c8f155b57d2f0d5ee0, 0xe2bb809fe27dfc76bbe3e43000000d0280451a740341c577c316eaec1ed1db7e0c284cd6f576b35b4bb1393f263030a10000340881460f6df8312d3478d3a01a0e2bbe18b42cf5fb5200d9a373284b49a6d68bc2d9eeb9ad, 0x44068c060f6df8334034166d6eb0e995703762f3dc66ced02d4b7369b790ce800c6f8e4ca800050069b7369c198d71bb6bc736e8c0000050069cf469284db8c060c66cd94a100005006b15df0c5ae7b5736e687833b59ab, 0x4b5831a119d6f76a6fbb356ba695b3dd86d0db4d735f9657479666a68ac0e801aac6b851f49ac1e2250a1000044069b7e0c54aa69dffae8bc80cd50000340a01136fc1975ef21ad16389e9713f263030d2800e222c458800, 0xd32c4b626c5214a3d534dc214002e510ad89a65896c5a6d8971375d422615641b3f47cf47c132edf1312210a00006814022d5dd7cf12fc9b4a1715df0c5aa1f8b08973c9e081abd0b243842e34d00785a094230183da3b6f, 0xd3ea9947bf221daa4d2ac148955e2639334a002e5751936c4e36c4cd4e694005ca4b8428c5211ebfa7e06faeea7ebfb0ea789891081b13a20674005ca625d748525c2ac844c2ac8367e8f9e8f82651312210362743c85000, 0x2d469586911ebfcfab0f9ca2e8fcce80033aa994796ab94970851a522243b54f714b6510bd96087f36332fad70f28eabec834a000ce96ab949708575fe7d587ce1a5ee28fe8b9a50017288575f4b8674b5561ea3ac79f79c, 0x1e0a501c69f21cc344283faf7d7f572bd1e478b83d5b4952f1fc9035f83ee6d278ab8a1543e2be2d7c044e2d284676270c1cf817cd2d62ea3e733128f85755c37e0ab779c4d6376128144a1000cf39e8d28002157292e19d, 0x5c9d29d55246d06bb0a45625e0e000621902530000220340a340341e14ccf7be2dcecc16f859da6340c298f67ea6d307b6f299833731b2e944fc7fc0c0a60001434330035e34d255ba6d0000880becccd50000500882cea9, 0x1c1c3a8e40a60000d02804416754e9f21cc3442e3407f5efafeae0703c14a1421c927882afc3d8b52b0a4aea727606f40489a9f1f6a64966653c78a4146aa27680ee014f9708960d67698d033687a103e0f298dbf06342, 0x7f5efafeae071d052c6b521b5169eca1b9573456ebbd4fb3f4066e66ed0738dccb54d019a36f6896b017b43300d96c8b36bc26fdb572e11214f0a3f9cfe13f3f0c434b989bb09b67b7d6e98b1e2a2287a85679b06100838, 0x2858ac3f279afc53000547a062e8a1000051d0d29230a623d40073e10bd7f57677e83d1a4f0f000008814059d52c37afeae071d0fa30db38a94916b96d7736a30a32a8ec1982f2e6660e00001a0440a02cea9d3ec3442e34, 0xe01c49fb0a12f00001102860cc17973332ec0000d0220501646ff3e61a2171a57bebe5db40681683a0cbc6a92ca0e056dccb55624f5ec859ad00725ac0bcd0cc0365b22cd8dff2e60c3c07aae84749635ad6f93b51d44b87, 0x10bcfac4acd1c85db640f0d00d047aae821b730bc3401e00000d028045b21668f0ebe2179f5891c8e4f4fe81d07a01a0e3407f5ef570adb556b1a19806cb6459b1bfe5c14d830f55d09635ad45837276a3ebb09e98062525, 0xe3a24da560168e1671a13abd46feec0071bfd7f572bd3c556e6d76beb5c544547b79b40715f2c1e000177ace1f35575189145b44472000d03a0c2c8dfe7cc3442f5fd520e2c4acd1c83c0bc038000bf02f178001a0741f5f, 0x859517a3058f371b4720000440a340e8307180308b4be3b5b0a9368bce24da560168e1671a13abd46fe348071bfcf986885ebfab8bc1e11c83c0d2f610c6162019ae0003e6aaea31228b6889a50000880d028c01845a5de7, 0x3d13a8e080041482f8e9b8001cf842f5fd5d517a32d793c7b0da000582247b10910000a35f2ef5bf674780000440a300611696549b45e7e3a24da560168e1671a13abd46fc038dfe7c4398688507fd7f570e41e06975f761, 0xc7d8ae309b840d3a8488000509492a53139000011028c01845a5de7e3a24da560168f8d09d5ea37e01fafd9dab66d33bebbec5d00cca293829492a5313820000d02800fd00ccf5a4f7c7449b4ae7d5ee4ef5bc7d8ae309b8, 0x6957a8449bfe5c390000220340a02c8dfe7c43986885c680febdf5f29913b40e8307180003f1dc23804499522755b1a5b47694da234deabce6ff971ae1c8415859761e0244e0ace3699df5df62e806653da29eb47224ef5b, 0x3585db137fc1f859b7b68c1824400059c680e31a8b90700001101a0501646fe3412390ccae80d036e9a0e831c80e0b2dccb54d01b55acc28d0cc0089b23cb8df8380000882ce34c87a0741995b758038ee011264e8ad347, 0x3328a64dabd93dd0fa3531ec3d2a979b80016f42c8380a17ac86f3e10be70d72e82bd51297f4c4a06d00075fd5c71516cda35c003888cc198001c18cc198002dedd8690ce6f514c001862ecdbe6cf6f6ec3391c800011028, 0x4f126f272bd93d54fa30db0ebaee28bf915c530000280340882c8380a17ac86ea9110ccf97089c69d5b1b638b75cf8429aaf380fc48b6a705832ca36e6d183c72347298332e4f15f106d0bc30637033000028ea3cfbafeae, 0x35cba0af294d9fd3228a4b4522b9ad32883f7dc60b7b33a00da00cc00000f1a1b4b4b7cf01341ccf9af20680c156c19c63cc8783f06368de6d1ef40030019172163c26b83db79b4000143a8debe7c0febdf5fd5c6653da29, 0x8a292d14c5015c4419403583fec060b9e33a4f097e80680785a0da900703065003000e0c5c0b80000880d0380a0164429aabd6437a8965d53a7f1a756c6d8e2dd088667cbb9f79c61b5ef570cc300e0707b6fb296f4a6178, 0x847aef53aa606bec13639e2784bf7049237ca684a7230060000d0280441671a038ead8db1c5ba110ccf97089199759b560c6d1652deb6e0a0214d55eb21bd44b2ea9d3fcfbce0b8af7d7f5717835cba0af49e529b3fa62bd, 0x1671a038eac2231b333c71cbadd0890078030893a6f22440180005006811088667cb844859c680e3ab636c716eaf5f3e0a0214d579c07fd7f5710dea2332eb36a705832ca36ebc583da45d70066653da29936af64f746, 0x681173e10b8d3afeaea8b27bcdc1c1cdd4eb0e00c02549d936f1220039f00810bd7f570f23c4fea2984b6678b43a5f09b58ac11838001d7f5705910ac3487038bd61439f0038a63c86d90534bafbb0f690b04413c003, 0x3b996d1d2441cd1384b0b80000e0660b8e7e4f0cc978170003a7c2ca27af89e000e7c02042f5fd5c8a53c0b81e4789fd4539b41d025b331980039f00810a0febdf5f1239dfb0d20d9e6952c3fa8a65e073096ec5139220b8, 0x6816b1a19806cb7a99b1bfe5c33029c1c7f5d052c6b5d9f4f41c000006214870ccd53cf986d7bebfab83a853d7d627b4c9d5128c932853001cf86d9ae7f41d466000071cf80408507fd7f570b8e8c36ce2a2dcefd85fd453, 0x51c7449952eb22e000038c698d45c85021c14f9f00307fd7f575450b044114891f367888f09100006af580a1be14c000080717ac6f8380000681400821cc3442e34007cf81c0b8b95734038300a02b740337d52d06e65aa, 0x6c7764d28cc0000880d028c18dbf07b46eaf7859cda8b7addcd28000518d7ac0b98a2dbbac94cbeed69aa5d92bc001b4361b7b7619c94c001d873be80ee0787b10df00043842853e7c00fafeae838feba0d45d9fd8466000, 0xbb2694488000718d31a8b90a043842853e7c00c1fd7b1239dfb0ebbd9e2e0b28cc7ee2440001a05008abd853e7d8d04290e0718d45c891d779dfb0ecf17114466636c716e82875fd5c37ccef582bd831b7b6ac1ebe4c0362, 0xaf7d7f577461b79dfb0ebbd4e3332ddc3489131fbe80ee0578006558a23300001a05008829f3e07000c1fd7bebfabb1a08521d8d45ce360a18e2dd091e8c36f5dbfa171144b2bf71be677ac15ec18dbdb560f5f2601b1363, 0x37c003888991320030de1fc38d89aa373bee6e00010c727a928716500006814091019a7c29a204633940373e0700febdf5fcefd875dea71bfb3c665c389891081f621be0000d0281220334f8534408c672806e7c0e00183f, 0x6c783d9b61c6c4dadb561b6a76faecdc56e97d84c9b7b68aae98bca03cc54e0fb17d6704003953827040066db8b71d391c10000a00d022b86fcda0897b646e2d8b66700d86ca37f6a783d9b36abecdaef4b75b7c266da664, 0xcdc2580d81de2c72d8a9cd36f51ce08000eac3f361cd001886479cb0000a2e19be38382ad99ca3820001401a044fcdb7361c1f871b7b72b657cf33e6b6aad1f361ca000068140227e770cdf5b35520339c00662640f0636f, 0xebfab8e0f38d4d938e87633a518ce08005129e2a81d200123ac4806cb6b36361d00000681102812203003244206c4cb2853e7d5ed102319ca3306fe9f7e60e01ff5f935624f5acdec554b51a7b4f127646d5570f194e0e80, 0x3cc003159e041c790006219187800075194f28d89a29497afbb0e25b1317d946bd94398cbf4d83b80039f1602f60058690e30baa403fa251f3636263e70e8366d7a08e5997b0ca33a00000d09100cc4c81a441be03029d7b, 0x198f1f4cea285fcbf800196366c4ebe308fcf8572e64861e689fd001b3331ebdd45b2dee333e5cc9187fb330f1cb714d11c079f2ae8641d8ad4e4f5d03a0f421f800198f5e9e45387990765618995f2ce583ce00310c75, 0x41c80c003333fcc89000007e7ece39315649af4a4e3e1963655618421802003574a2879c3f11ac567fd075fcb0ac88f3800011956e1e86899a0741e843fe000041e7cab70d0762b0fc5fd649fecdd56f361e7001a625e9fe, 0x538ab2492050015d28a07e406000658d9b13d875f6bd29398d561840107f4f3f2e02d8b5005f0cdd9b3882ca3cd5d14e1e7001af4a4e633fa32c6cd89ec3af8c20087e7ece391e759480cf3800ec39b337200592b7ee79e6, 0x1cbb896e11a6f699b3a06aad8c755481a60000dbf8077e9d140007200ec1d800dc43887b3a844e000862acd4bd72c4ebed7a61385333def8b7842006297c37166ec5680d652e11ed9c2f283940b0688d01b650848006bd, 0xd7d6275e949c7d98e50ea5eb9d87662c95be79af29e841cb872b4bf75195da0e58cb20386211a6511a113a28b0a34d1a83b03b06869800e5dc57c43e4ef9bf8989291db5251a800e5dc4b708d37b5069d006e1d44c2990d3, 0x55843069cceae945101948c5683b2a9e0b0a469913288d1130713a8450fe031865bca34c003900ca19400680683cb83701dc5c8a370bacdae8dacba28001c54216db7bc8a000714084108006dcdb1b6821723084003712ac, 0x427954f011a8d08d51a80046bc49ed3a027fbdb13a3500038b9778846bc9f7f1312523b6a4a35001cbb1f2ca4078ad07655b0b34b8a86bdb7df1ef228001af4a4e3ed99afac4984cc72850972e30fb8bb0fb38e4c55926a5, 0x1a6000030012f65826d6bd293b3331e3e1963655618421888118ce5c9a4d704992010fcf9f6beec362650ea53f14455e9e7425cbbd9b1530f1cb710d3450ea11a8d30008d7e1f15e2fba78f6e07163a91a800d998fb15a0e, 0xb661cae1c029f25451161f0d2003888720e40038888710e0037172e97eea1a086f805c8b1393f1dbb8398b8681e53c768000025ecb073e04a740030cb1b2648c21dc21936b5eaac2938fb318d370f44d5eacda3d287ae6a5, 0x30fb8876eb796e14549404cbe12c34e27dce4fc8a8157baf3370715ef8f7809edb3b6ec0c4e1cb62cbcb5e1f7cead034800e5c01b658cb1b2610041da22fc557d6e1daf34834a49710f6cfc832f2f2f9efbc068221f405b7, 0x2f65839f0253a0018658d9324610ee10c441937048081a7897626c5c1b44ca4abd59a8cb5e9634f747bb1562627d71944a1ccc1a599e2d6457c06262b5201a400163196364c223200c9ed944a1ccc430043f3e5cc93d9889, 0x23f128a4468d4b298234038000b034800ec382b3704689efe0318d300032c6caacd7a01843f3fd9926a32ea510e0035e8cb1b2ab0700084711b64d6a58ca21f15a0e42773e3411f10e0014e07e9fd435098f68d021c00001, 0x9361a400069ccb89a1f869000094e80cb1b26108622046339726935c12018c90087e7cf8b017b002770348f2231b3fa3ebeec3896c4cdad7aab2a997ed96f7199f2e648c3fd9b1530e7f4ffee21c1adc43f401a68e236e6c, 0xc6843a5793ad5dd7ebdeb1936c4d149998bebf35dcdaeb2d2aecb736e2c9d9b44ea8d409bce8028075af4d91c5756cdfc7b59c34c0006904ba672300c21c6164f3011e421c00025e7c1a75c699c8c01c0619230bdb522313, 0x871e3e0d8ae001aa4037510106108649b6268a525f4f6512bf5775faf66662fca1d76e1c665c3899a005765f100fdc3706f667cb8400001342b9fb8ae0001a64f0f210e09400e46c0001f8ee1112654b04935019e73a8abd, 0x7e7cb98a808cd862548297ab936cf41d03d3e9cee61f6ccd5d982b7b1674000297520d89aa2b4bef635939dc0018863c1d00018adcf2925335726d9e83120037be2de117c37162b256a414bc921da000045c3899a04ffe83, 0x4a0051049e1e434dc7ea921861166bf300c02326a31ea2af7049359ca2f64d8806268a525f4f6512bf5775faf66662fcda8a128765f61d76a25c38ccb862ba2666e1da13ce841b100001f9f2e21e74026024f4ee78e8000, 0x64879c002e13d33fd1e000bcba451a8000440a35f72e5bec5476a22000e552f1fd000088146be1a6798ee72e5bec54769e70000881470a666b6d8a0ed3b8002ae5140fc3b4005f03db8b469800c56f872f08015c00043869, 0x206c4cb29c171e0066d4724f0666a96ccb1326b52ea63ce6f8ff5b3e5cc90e08000340a0110ae0196275f00171e3eee1bf3d01a073709612f9b3428dcd0fa28f3880cbc7f4f3222e14ccf3b314a28b847b2358f3a411e68e, 0x1be5780669f00c14c1ff5fd5c9e14491090dd036673f3cf130f0d5247b6245749a521a9632a450009e2a91d2b128f400393d49268f38000340a01c0910a7cfabda20463394665c3006fe86f95e019a7c033f307fd7f57244, 0x756ef5272a97b6635f6ab7c3e7ca01046d016cd26000e23bc527000011cbb8501654f8b6f86f7e0cfcc30251667c5f80f19db7da1de3eb7baaa5ea3ea56b870f8c0208da02d9a4c0018adf0e5e93c9240001a0500e048dc3, 0x5ae91631c8d3c4004fe20a2209ed14a490368ee261bef2c79f055b358272bb1e0cc7cdbdb1e0f66d871b136bc376faecb741336d2fa84703c7c1eea4c621370e0800010fcf9770a667bdd2886002dc1953a4c76fd936bb0c, 0x7e614f9f03807f5efafeae383a6f336a2235d8e4ead78c6af566a785124424373f3b926d1de5ec56704000287c27714badaab8770000220340a029f3e006fe86f95e1220334fa20463394033f30700febdf5fd5c332e19c1, 0xd5c44243740d99cfcfe23b9b50724f24504634cee6a3d4db3e4d58948a0000d02812203029920d3e3c882f47af63101c2204633972b657cb19640373eebf2775f6cfaa5ce0dbecb9f2c51915473b80000d0df2bc24406006, 0x415afac48cfb87d8c89e55cad8fb536cb1bd95e32c9ae5d96018b15cb2ff675531eb018ce4c42f2c7c02489913c082b71c9001c4410020001c444f09e0000681c053e7c578e08f2492417a389100c4606f80cd3e00c1ff5f, 0x4f1360a4cda2fdb2c79665f3593922c9d49200351a4548a0032ec8ed4d6268749a3089140001a0440a0299c11e457882f4712203090006231a7d102319cafcf9f0380060febdf5fd5c92522a7b4529e00dcdaaab130009fc, 0xe21cb897977be1c40072ee2be2068ef0acef7838871001c50388710000a01c091b87abbaf85320b3687973e0068ee0e49e046ba7169dcbe09380001a1220334f8060a60ff576a3d4dd564d589498000a0e0dd99d039fa7b, 0x45cb96fb15a1a7040001a050088af091019a7c29a20463394033f3e7c0e00183faf7d7f570df3824608292039302a33c6de81b339f9fc4929321cecfaa5ce3659e1935132e1a4ecaa772185f0eb06df16f2e62b51d9126c, 0xaf688118ce52343312cdc37f403122313206594fe95ed3efcfafeae33354b661fcd7dd86c4c728c727650eaaf5597b52b8f15c08cf31c1e14cccff676098c51ee66ecd99c876e741ecb8731479cfe8f33eb24cf62b800028, 0x4414d10091463394060067e7cf81c00307f5efaf95e0e2fdc73244206c4c8d1183fa3312c8ae4f070400f63c9d9df9c48da628ed8aa610e2003afeae8c6753b0f623820000d0280440fc0189100c1c4730380a6fdc8c73e, 0xe14ccc0b31461ca5ce4db1c3ed89aa32e569634e4800051cbb8501652eccd873146c2d4d59b2db187240057b0a62b8488063f878838a204633979f75fd5d9546611820b1b6aadc2d7c378af00038ba6f3376315c0000d028, 0xebfab8af24c8cf236e1105667555876beaa69380002205001914a7b7e67258acea4938aef80bac5b434f424c000088143f3392c5608297666c3924e1fb62d85a9ab365b63124800050c394bb626a8cb95a58d4920001472e, 0x10fccc1801d445f9ee333e5d70bd9c394a0000488060a7d7f5727849d368829783829380009100c14d3c27bebe789276cb2f154eaaebe49c00048806ebe93b3bf61ec49380001a12203029a0a00c7f0009e24f09ec38838, 0x2c89780055c9043d92e8004b7bdf846e244061726935e143d82be2dbe18af5f2551e5d84658d91f68c672bf38ca33013c1b09901e2b23c291ece1ca5c001d84c2bf3e5d70bd9c394b600288c9d2fc9540076130a32c6c90c, 0xaa5b339ff61b13d1a4d7aad4ba992825c000940c28cb1b2e3f5f2551e5627b08011f64311064d26b824040067e660d2df0a667bdf16f086297c37162b1da3d92e20059446b40e6ed079b12ea5e3cc4994e4864a000225482, 0x2c89a4006a53d726933000034088140531220335707149c970bc0fb35c01881ecbd3fcf81c03faf7d7f5f761b12442436cce7e79e4d25ed4ba992825be14ccf3b0f6629675308000342440669f00c14f9f03faf7d7f57199, 0x4649a79c49a59bd1cee5f02858b58af2e4d40011905344024518ce5e7c0e2bde2b521954661dc3b80000d0221220334f8060e29392e10307e14f571781f7d7e43110e7e79d2f26135dcfabdd20eaab36e170acec3d92ecbc]
private def sub_c_0_5 : List Nat := [0x5afb884a11fd6f2b253051682ff7800c4899a0741e85d0fa2b4769046a9cb0f9b86c5694da26a000068113f3b62e02ca3366d49c80001a05008848806d5dd7d27110e7fb3038a5c2072182980c2f03ecd76cbd3efcc1fcdc, 0x5170c0661f370d8ad29b44d40000d0910189ab9c6a64d29a40001a0440a01f891019a7c036aeebe9388873f4cc9a838a5c20614cbc0fb90c79d2f6cc4c26b9f9f3e0715ee4d2cde8e3e6329dcd477c24ee2de5d70992187, 0xe29392e1781220188180cd3e88118ce57e7cf81c00307f5efafa614d39df5dea71f3b3d668ccb871334066e6829aad8b66700d86ca35366d7d9badf56af9b13a70adeeb2b834bc3569840072eb8461e028940989d00001a, 0x78a6400075fd5d1b646dc24938b715df04c2000299c5122019272c1af7d8f51abd489d0038838ebfab87cf612211b53c5c2ed257999b0e2bc0003889100c14fafeae49c970bc2613c47f088677ec23e52700005006811053, 0x21f09f0ec9b85f98923dbe9e693c2e187bd793c0c396c511e1f124000043e13e1d9370bf3e14ccf7be2d4a3c3f6b9ef6197c246bdbdc6f00493df7dbae0f93efaab87f732fcb62cc0c85371fe9c0490002b0554c818d, 0xe5dc28f7bbadefc19998087c24d5dbf64daec33693bd7b67c8c6e1f7db6c5c03665eb6519b60f3dcdaf81d953f6cb5e31ee0018a7829ee000021f09f0dc224b693b97b7b5e559eee15870f6d2d5e404b74bf03afc8b71892, 0xaac1c40002803414c4880649caf5227405821c40669f4408c672f3e07000c1fd7bebe71457763d468c92595e20a5e066199b869653c261ec3a9c6ff8e899009f0e80b84925a0b33dee249351ee2a26236df68776578003f3, 0x35d3692aa78d464407cf610e20000d0220505782989100c9395ea44e80b0438a20463394063f3e7c0e001d7bebfab88297871e6653da294f118cea761d7637c664618058f9075c293b8af85333e869258a30ef074c56d87e, 0xa867c8006989a06200001a05008b5f05335d5ef9f091019a7c1f806d5dd7fb0910e7f627a049ad4d275336aa3f9b3038bf3071ecd2e2504b7b2f8533302cc5076d035948f0af00012201829f3eebfab9272c1e80af4af071, 0xbcdba56598f2e6f74b980018182712b335be7a164cfe1800000d02804457b5f05335d5ef9f091019a7c1f806d5dd7fb0910e7f627a049ad4d277550cf0e2fcc1c70a6678b528e766297c24d90fc5639cd398861c3b5652e1, 0xdc4c54af6be0a66babdf3e019a7c1f806d5dd7fb0910e7f627a049ad4d274fe4da4cdaab660381da8896d2c918126e819a76485cef2a8704936e0d8270537f060000034088142c9e5cfcd3961bc3f871b1363c1f831b62e4, 0xd3e0fc036aeebfd848873fb13d024d6a693a3c8fe4da4cc79f556cc4408c672838006303516cb61f194667aa04ec920dc7d04904736627dd382b377156826fb98a6a8323a0600000340a0111f28b4245f9871e5c43fb7676, 0xcac46b2be58cb37f11e28704936e0d82947800014022d7d5ecfe9a7a288896f855d01794d641783c26d1e000c43211110000452f2ae1672e60035130e1983a00001a3e4245f9871e5c43fb7676dc457829ebe35d5ef9f00c, 0x7e7cf81c03faf7d7f57110e81b339f9fcd55268f3a669b5a9a4e8f22bc7cb9710f62bb8bb70c0c57ec0741735beb68f449ba067f59223c49d6c70fb6265c9c5aa54b180000141fd6c2d4d96a70a94938000280455ef2a8cc, 0x463394033f3e7c0e2bdf5fd5dafac48c04529e26d7693c47f105763d97a98a5b3361d9546f0c00000a011001e5c43d8afb3dc54c6751fd175e5b71ada297338a580003408814091019627b0ebe0a66b838e9f4408c672806, 0xa66babdf3eebe3007cea393ae1c4880c2bca27a383fd3e01ba7ac14cc79e329f24f01c5f9e2d4a37c2b11dc478000488060a6300af278ebfab8f11fc1f24433b9f2001d7f574daaaa788af00003414cd70711220334fa20, 0x5aa310ee0000340881423c122fcc38f2e21fdbbd9b1500c14c6015e4f1d7cd757be7c3e751c9d58354881ecb70e03144f4707fa7fa7a663cf1979c1f207158a4f1dc5248eca17b0648c8afe22249da02d8b414d47700001a, 0xd963c8f91aee7d5ef574a1934e1c27f3f836440126a78999bb361d0525628e8000497a9a4d25b0000a128adae5c43f7176e2e68f00001a18014cd7091019a7c0373e0700febdf5fe8e3e751f38e9f27560c9a3ce8f0ee2e9, 0xa6018ee2bd1805793c03f019a7d44acd47958aa9103d9674352328899d474023b683ec13524eb627400001a0500881c091b867701f80cd3e14d668061805793c2bd512fcc38f2e21fb8bb7173593d7d1e562532c56a9103, 0xa67715eacd4b7d7c6015e4f00e1f98715128f2b1552d963c9102319cbcfabdeaee5c43d8afb3dc5db8b99d019999b5dca1221a976675147669f159893d17f281b243120000d0220500e048dc37e61c79710feddecd8af5f, 0xebe8f4e09e23f82b8cc8cc4f6726b7ebeb1233aab989000068140220e22440669f00cfcc2983807fd7f570c02bc9e1449dc57ab36a9103479588c4f0ac5b9daf862b52e977539e7221cfc600000340881403f1220180669f, 0x9ca415998e86289440638fd3e0ff5759daae15f11ca172d4c751e9b8c27f43f0ccf1d36d709e99eed042326a7eb6c5c059466c6ace8000034245f9871e159d887d7b07014f9f220463394601056663a12880c71e5e00303f, 0x2f01c510091463394060067e7cf81c57bebfc2928e7621e62560f4057a6653da783a1626b79c9caa378c48000500880d09100c14c60178313d00cca784529ed222c1c5b7c315bf30e3c2b3b12b21fbdf8357b071cf910231, 0xa60306038f2f04174fa204633940373e07000c1fd7bebfab960f40488af4cca29392332e19d083237c2201de8d1330549e838e4d6d1cdb3a00c000283fa96698c9de867400073eaf7d7f5769bd77277a31c9000068298c0, 0x122fcc03231019394388c020a5e1c7989e5cc57d980347a704e29e23f82b8cc8cc45237e4ee4e5abce24f5313fa00c0001a00614c601781220334f80607fd7f51a5bec56246f80003408814189122fcc38f2e21fdbbd9b15, 0x774d040ea6a1cd6c4a8b616a7b9afb0685da2b8006763e1acdd66e61d4555e9891001af801f5fd5c2156a6c093c8e838800ebfabb2df46cee14c006be007d7f570855a9b030723aa2e0e00001a0440a2bdf5f07014d1073e, 0x905954660c45d3c2b3b2d623f73c600000340a34fe66d7c00c1fd7bebfab9c8d52b31d89f98080148a53c6a3cefce1102660f057a4d23120b394661d45aa7f3856f7c5a07128cf25acbacf7860e0d7c246be196e8ec48cef, 0x9f673c6f8000341c45700c15c0000d071014021f9b87ccdaf80183faf7d7f5769f15db2c819782bc3e6ce13c4f0a273bf383ce9988849a8ca7f27dbe118121928ad55d2310570000340a01100a4408c6728087e79994ba90, 0x4622ba728f23c4b34660e6e71d3e4d05300006814022070022e180cd3faf8050537e600c1ff5fd5dd88819782bd3ec7dd401be9e315a3bab2b5785333dee944ff2d65b6180f7f06cdc786ae66c7eea1e35bba1cc00315540, 0xd7c14ee55cd00c01c028300a02b74063410ab536069f68357acc23ab996a82f517680d10d759cb5809566d5b6ca601a1cbc66d644d59bf9852c3972634e6c0e8b3cc304bec4a05300006b336be07f5ec1c00a01888029e9f, 0xb226ff970ae1cdd86c4d45e8cc26a01782f2b264f1ec1f01002000000e01ae5003ebfabb6023af0d45cf66c810754a884f245470b158e600006803e9f00b5efafeaed479df9c746943275668ae000068140220060ffafeae, 0xf4e62400003ebfab8e0a7847b601c7a3b1bf8acaf000c47a9352f5c0060ff5763410bad7a8537936fc8818f8bd6206276431723980001a05014c01f5fd5d7280300700a0c0280add018d042b41b996a9a05ac6ca601a1b36, 0x7d0fa49a7ec7275f9f5fd5db2c819788993686fe80cdc9e315b416508ef66189d7721928f2e5b52f076982dc42507d1ae000068110280143c9102319ca021f9c6519809d3541bb62d99b0b53becdd6fab57cd81301270a, 0xec3218e0f0adee6233b7064d44aed8b808956519b1ab2bc00014761c563c8e0894f4e5cd64adf3cc70400022051d87158f2cec97493285cd879826063ed47040001a0500882069faf614c1fa5b9423980400ac47a9352f5c, 0x8000fafeae2bd627b1189015b23605174745780058959a5e07c9890000880d69f08014c0183faf7d7f5725b943a9311ea5eb8399f9808015d0fa4c9dec669c7915e2065e0d744c9b437f4066e4f18ada0b28477b32ac989, 0xaf7d7f570532bda8f3b858d3fce250840015d1966c9d0800002c0402bdd3c1f885c1c98820000034100af74fcee0ff570090182170716e0b1d407c11e0b00000d040007d7f5715e0120311fe5bd81d891d178a805780001a, 0x8bfd44730004f6a3f5e90e30b19e431ce207d466b8e600002c2004000054cb798b8be3a47e5170800000d00307f5efafeae081cf80480a00ba7c428380a63982c589d91b028ba3a0700012dca10b0003a7e0e4c414c0001a, 0x38eafee01532dd6fcb7936655b81e9945316000115bf6c6dcad296f0000a2f595eddc14af7342692ce2d416e00199f3415e00199ee0dbf70054c0030a2faccf71094e5dadd7f30b94c3a40027b51faf4735809c040ce714e, 0xe5c18c37c0335c000110280386696fcce3560000d028045a7c0183800a91042deb1020ff1a64317313bc3589af6b0650e3e1cbd007c0404534df65eaef523989944cbdea9bced574343a6a04fb4a471a5262b3343d371553, 0xec086a329ab383700a99ad2dc5bcc5800050068116e2bd6206260b9bdfab8a992b2dd12adfb63701831b760f68f75ce39addefcb83186f8066b400022dc529895c4a35bbdc4a6b738e000d770ac5a11af8418c560c4e0800, 0xc18071b73426d0b7c319aec1f7ba6740368e6c4d65c77942b0669c73580039842938e001c80ac1580000d69f0060e002a4410b7ac4083fc6990c5cc4ef0d626bdac19438f872f401f010114d37d5dea473132898496f798b, 0x3ba4ac2000003401401838488216f588107f8d3218b989c397a00f80808a69becbf0d627577a91cda7c9944c58262cd65c035c70785333aae118414183160001401a0457ac40c4c17313af7d7bd5c54cb75bf2ded8dc01ad, 0x45a62cd600038a36cea248aab4dd7e18b0000681402210b8d34f8380060ff575eb00a20560f4048990c5cc4e1ca3e0997a9f0c102260e6b128a69becb31788f52ea64a955ea07c1614ccf972df35d45101dc0c57ec05d76e, 0x37eeebd3ac40ebc3009c1c06e6c4000220340a02063407000fafeae35972818050d00d06e65aa680d8ed6336686602c89bf57c6b7b0d45e8d4dea005e35c00001f5fd5db007ca3a2f14dcd68000800e001f5f21a8fd5ef49, 0x3838ad26bf70c00db857a735c002e51c3385b8ce0800034088141ae081cf842e3407000fafeaeec36251fd45e8d72818050a80c27401782ec419a0e2bb996a915334680d8da25803336b19b5e154c70da1980afd6454caa1, 0x3d8b52b0ec8b940c0280ad107a01184f2683501849c2b996a8bb62b6808aad657e6cad0cc02a150a1f99b59137eafa4ed73d4cb968b083000100428380060ffafeae35c6c76078647545cf62d4ac3b22e5083d01dc2791c2, 0xaf7d7f57083d7dd86c4a3fa8bd1ae50300a02b6a0309d00414bc17620cd0715dccb548a9a0580b58a99b1365686602bf336b22a143f36a37f18f0a7635bfa9a8b08300006814040e7d8d01c003af7d7f576c0f0c8e953517, 0xebfabba3110e932753c259198417b4d86d968ee7962bcbc20c0001a0500e001f5fd5d8d0200833597281805015ba01a0dccb54d02d63656866019b59137eaf8d6f61a8bd1a9bd400bc1000001a0440a0d7040e7c2171a003, 0x5827279f244e800234f80307f5efafeae107d8753ecf1f2330bc5c333d4de791998992772f278d01dc3a1e2b68288650a3b4d5566d88926c2d4f971eebedc042e883000068052204633941c00657ab04e4f3ee8002001d7b, 0x800e001d7be9f7280300506014118741e7c2b96a0711601e8418000340e001d7bebe10004807019cf960a3f57a6b525a4893a1000001a0715ec20006014b055ef3e10692d2449d0800001401a080029102319ca0e0032bd, 0xd819dc8827bbd620442a4407f8d3218b989de7766ece727133641b7bde20e4ed9cf823a6a387a0001033bea30715efafeaee7dd1838ac157b27438800ebe1033beaee8dcfba08380075eee503015cb50388b00f41c40001a, 0x2209eef588110a9101fe34c862e62779dd9c835c9c4c36f2daf7f410f5c1eadacea29c2be0e7659eafe7de79c1570331671256dda3414383906c5787a0000a00d0380e2017a0003013a7c206a3af7ce160ca13d7abbaf8cf, 0x60039444820c0000d028044015225eb102025c9c4c5837beadacee1407167abfcf382ae04a6cc59c4a9b766545b9a22d34af6fe93b5515c0000d0280441c402809d3e10351d7be700e160ca13d7abbaf80319fb033bf40, 0x7f5efafeaec6821438deb0137bc02881d3fce160f4048990c67ca12202e4dbec07267af6427b89d13092f9dd9db343d0aeb39f06a3d14614ccf977000aac2d7f2217fb700a9b2a2dcd49a25f1b4ad0da6a560337dc8309e, 0x7e79541fdb16cce02ca37fc1ecd9b5b43bb210000028044068045c37e786d3561c682d8f4060ac196cce503f00000fae83800006b5775faf60e0206a3cee00c0300a582af79f74693a00c0001a0440a041840cefa8c1c003, 0x89fa01a0a6ab62d99c05946ff83d9b4696d66b000665c4d0fc428001b67163088300006803244e80031942c1c7ce5b49ecb2d25366a87a00006803244e80031942c1a2ba4f6596929b354388000440681400a4408c672808, 0xc5a382f829dc5679ab51240c83f5d1f1724800312f61010fcd87333e5c18c87cfe8da838d70000340a011003834032c48087e733a2b1ad3fa89e9bca703861f971ad00133a0b85435a0001101a01488118ce5010fcc5ce55, 0x835d84d643fd7ba97b18fb8ca580043f36ded11b1e0f66d871b73626d786edf5d96816a1b837518969efab53674cdcd70dfc560e6f335cba2490920000340a01136fc1edb9a05a86a0d135ee25ec2668cdee29a716562f0a, 0x68200c0500693a64842c6cec2910d6740018672c4ca1d4ba90bdf474408c672808ee0492ca5b14d595862657f6d9672c1240000880d02893a0300519c00c648bdf47a23b2c42c6cb1328752244c4bd011c77035a66b71003, 0x87faf7b18fbe8e580043f3249a0227c4c35770cd3ee2a6f29c2c99be155a47029c24800312f61e5c18ee110f81466c0001a00c913a000c015274ce0858d962650ea5d49d84c900324913e261abf6c11b850942480000d028, 0xe8e580041ae8983134066eee19b20d0dc07237f158dc00006811028019a935e806d96021f9dc334f73e9bb0fe5dc2ab4e761c0a70d70000340881400301401a4e99210b1b3b0a44359894bdd11d97d000658947067250ea4, 0x340a00600a93a67042c6cb13287527612f7d1c031924408c672808006910d61241b913ef2e804e4d053565618995f2ce581b80000d1240060280349d324216367614886b31297ba23b2fa000cb128e0ce4a1d49d8c7dc3f, 0xbecdadbadbebb369efab3a66ed5ef335cba2d42ff9b1e9237d3826bc573f91dc5aaa9bdc0e251761134de1b100008814006d96021f9b0e6673fb9732462b65a751e83620000d02801488118ce501170f2ce56cb195c92000, 0xd019b9a0a6ab62d99b0b53becdd6fab57cd86af711bfc577c06fa0ec5a47b9710f3820000d8398346fc00028034088019ac0140307dea400da97ae747010fce27e806824906226ab62d99c02726c3651bfb53c1ecdaf2b44, 0xc4b0ff5e97be8e030ce589943a97b18fbd491976675c1b9d8688ecb2c0648043f30066b22e9b138370cd39aea6f29cd5859dc466f855691c0a70cd80003408814006d9802b12c3f019627b08852f6648ce0087e600e260c4, 0x3c97c06f91ec5ac3b977b021fdb8d700005008aba2dfe159d8701b1000068140220102e4066a400da97ae00ac4b0ff5ed8910bb2cb019233800ee19a735c7829bca7356a72086e21c1c28d70000340881400693a02842c6c, 0xc5bcb8e090f23d97ae14a73820000d62bbe18b79700cd48021f9ee2edc61fd84a761c69c621c10000681400a00c66c8c49d10b1b312c3fd7a5efa380c33962650ea5ec63ef52465d99d8688960010fcc5c9ae1886c54e62b, 0x9fd3d462554d01a056d1f0683a0e5e7c34d4669d45b1e18bc8e180003516b9700a0183ef52006d4bd73658087e600e0830f21f29c8f1a7cbc3127f4f5d0da0741e843860000d00a0183ef52006d4bd70043f30078aef80df, 0x5c0a8ab21dc0013fa7ae81d07a10e480003401b6600a4408c6728087e637e7dcfe9ebb8f40e6e41fa0f881c700006814022018028ce0063245efa388587faf7528fbd49197661c18b5cbbae6cb2c0020e1f491bf3ecd3a3b, 0x22f2e854e5225353413e40001101a050021f99dcd07a0644b414d5712d8b664e565307b436d77a4ee0000340880300ac4b0ff5ec65d99d7042992018671102319ca021f9f1033582b371ad6837100ea6a9c36c5c0594, 0x10b1b3b0e25b132861febdd4a3ef52465d98704d775c1b9b2cb00087e600f9745a387b8bb71c7820c3d8aca73fa69d1dd0d1881556d6863927a2753243b87c8cd1ad83c26ad9b4103a9aae24e1b62e02ca3445c0a8ab81ad, 0xb85cb88f7b333600014022034029102319ca030040067e7d8e4e99c32421636761c4b6246e19b2306b8d6e2dbe079b2adc33fda01a0a6ab62d99c05946ff83d9b4696d63700002803408805763019274ce0063245ee88f47, 0xc37125e3ed368cb5180c014021f9803338648bd96028944ea9c61ec3896c4ecb48a4609043f1f7d00d6465336310921b15398aeb48df437cb98791eb9e43cd5ee23360000d006d9692f5180a010fcc0199e4b2c3a53b33, 0xcbc8ef1594b0000680600a414021f994b89b1b6e114b00006814022e5c032c4e25ec2028040067e63ee329b135ca73158df43647887ee2edc59ce0800035897b080a00d3688827835c0031f69b4645a4a6c6535a0000d028, 0x3820000d00c0063735199b93f627530064978fb4da3201488118ce5caa3306f11820a480d694be805052d94b0000681400a4408c672e5501962712f61010018018c4248b7e671c100282889fa58cbb2d566b1297d26c34f2, 0x3c3d8913800c431a8ee00030a019f9f2ef67ed081918627d36e1244a3dd8712c72392003975c2f671b4e380003401925a32018021f99842d26b6abecb61c59599a44e5d70bd9c6d3860000d00c00dd00a0eaa0b0610a68f7, 0x10e200e4e2dbe18af7bf08dc4880c2e4dc1202199b14110c8b850cb1b2431c793500c60d1391ecefd875dd1357ab368f3138051794ba3f2ee78500088001d8aa7ebd5583da4923f00189b12ec5a26af68f313eb8772012ac, 0x7797f8a7a1dc382d8006f7e0dc2b70ed716ef6eff96619569465000defc1999f010d0e2126b0c16e5466f5ffc3e8790f000c53c8526800895000a42450018ad4ba5d558a266d6c4d8b18513a9047e00310c7c44e00000825, 0x43c00316df0c560b4c280819636486183667aedee3f3649bdf846e2629c2803177401a00f0b41f649147b0b6406e1d0e800c5b7c35de2b8c2a1638ef7e11b8b83333e143d897cbc407794264048708786506be05b6c5b385, 0x19636486183666f71f9b246288034034147026bd924516c2d80062dbe18ac3f02dd771185b44a80e5211c00030a2f0658d921801bae6c5496c4c04183666f7316df0c57bdf846e2629c291c2033283d90044a48a5204d407, 0xfc8745e46150b1c50f0b6329ef65b1481d501e004381352ded96b3371b98a88b60018b6f86bb8e3bdf846e2e0dc28040f625f794264048712df59ee62aa545e99b81fa3a89852a1d400316df0d778ae30a858e20b4c2808, 0x8bb21b62ebd17852475000c56a154e1e61780001288030afcfd9888648004439c9c5b7c315ef7e11b8804333645c1b850cb1b2431c7a20c9a4d7048063079dfb0ebba27b3d5eacda3cc4d25b2847f58b5eaaceb89754e02d, 0x1963648638f26a018c18ea582af5227478baf73629eba2317d191491c02f0750001d48747500043b1752e9eb43a00081b13235d366a54fa3d938a40f6b123822b16343a00315a971d440d89f4da3d8966bebd17852475000, 0x70f98e4eabd59a876509880fdce352b2861c5ffae1032343d96551e33335d02ae142487a59fbdd07acf40ee6b64544dc0ea0018874c45443c0005b025100615f9fb3110004439c9defc237162dbe088326e09010ccd8a70a, 0x43a11abe065bca47d22c003285222b08800126a8d1941ec3122b14880f0004d21d0018863797f0002d81288030afcfd988800221ce4e2dbe18af7bf08dc488326e09010ccd8a322e0dc28658d92184d4031830d23ab6263e, 0x1100000348e57aa243c0ea0002d81288030afcfd988800221ce4e2dbe18af7bf08dc402199b22e1432c6c90c71e88326935c12018c18ea1e4463a3b288baf73629eb8bf9975ed21d7de82165531c18f94282d0fca70bfe80, 0xac43a80069bccda888d32821258cca149934a27ae25dd8b17c5e0b60000041288710072716df0c56614658d971e88118ce5010019f9869f662d844623558a266d626c4bb1289ecf1d452566c8dec48c8b1a90d9642466666, 0xa3c525898bc4ba2d80070ac5b7c37bf08dc42d90ea382128c925949934a27588e017887400623d4aca232903d7b35d1c000c5b7c315ef7e11b8b85163328525448e08caa5c5e6a58a12690e800c4d89762d1e627d711faac, 0xfc0218a1357e76c5c05946c2cb5a9b36a94da9205e57d6a1d0e80000209443880392880c2e4d26b824658d9010018c18b6b12b3690e65c4c4405b000defc237162dbe0ccd9170a218e3c008b67b83a90eebe1f644332ebd, 0x10072716df0c57bdf846e230a02199b22e1432c6c90c71e88326935c12019f998316d9dfb0ebba27479ee2cd62692c7523f1f75892eebd53852542c7143b86cdc61c6c665ad28b6001bdf83341cce65b4020032c00304a85, 0xc1202199b14645c1b850cb1b2431c793500cfccc186916db131f387cc63ee4eacd32d284c4738d4aca18775c20646a8f1999afd875e8e0406a5d4e0f659487a2b683d03712d91b8b62e02ca2e02cd5905b00011000412887, 0x71e88326935c12018009969345dfa7510c4a3ed2ea970fc664cc80026b824040067e7dca4d51a3283d8624563716c5c059466cb80b3564332002c49ebd9f177130fb1d40000082510e200e4e2dbe18af7bf08dc4880c2e4d, 0xdefc2371706667c28c28cb1b2431c7a20c9a4d70480800c60c5b0f2231d1d943dc2783a8cb49a332650bbf4ea218947da5d0fc6e28d4561ec2d8005a52cd57e428fd37000316df0c57bdf846e2010ccd91706e1432c6c90c, 0xc562205b2c157a913a3b287b944751a32c7d44e6c761c4b625449101c0a5c1687e538a145e17fd00d042357c0cb7948fa87800ee90a1e99443ab062a07d7b6dd5f64110001b194a2cd39075000002094438803938b6f862b, 0x278000c28cb1b2431c780800cfccc1ac157a9105b17e7b927599ea3e5d70a89fb3ec38963693c0000193dc8e71eaf53c55316c0001288030a32c6c90c71e88326935c12020033f330621c009c9e14ccf7be2de0dc22f86e2, 0x16d363d049ad8998cea4daa3dd7d0972eb85ece1c8690000944018500c2213c15b4529ec658d9218e3d102319cb9349ae09010fccc18870d20049e49ad55ce352ea6a3d1975f761c4b98e6d49debe3c8fc212e5d70bd9c39, 0x50aa705e46d99c5fca41ef8d7a03b840077447d4f5e51100001288030a32c6cb8f00c21c442780d362566d55a279943480004a200c28061109e0ada294f632c6cb8f4419349ae09010fccc18870d20049e69bccda8b5df47, 0x6a741afb3576eb7d44400000d2397e2bd51354c9a8000340a0113f30063735199b93fd87128064960280414b4b3d2657a32d3603353589382910e3e2dbe18af7bf06666c3b8567638755c8638f0021a47055335c9456d82d, 0x7a8ccdc9fec3894065892960192580a010967a4caf465a6f531c13878f9f9a4438fc2999e2dcecc398a5f0c56924442ac5124d4886b1aa62d882d9da63236318f65c21f887a0a8c87a67bbba68211935418b62d9819b61, 0x4b74446e0000340300500800cfcc018dcd468cb4da4bd4c66e4ff61c4b624a5a59e932bce09c311096cad977d62596872ac0021a49e72ef6970bd99188e422000022051c2b16e765b77c07051ac561f89e000034088140dc, 0x5b260c0017ecc78ae7cc5a3320001100300c650d617ecc6021f99c734c37c4a4f91e26580001a014019f9803e932bce398300006806589015a6fa3b8faaf4f71194b0000680658900c370675571b80000d00c014018c238f, 0xc38dbc9b5a57a6870cd8000340280344d23c914cb000044068143ba4283ab062a07d7b6fb23ab1d40000d022051a8c051632fd55c0080c71e610018063286b0043f3e5c60cfea5994865a269991bec5487ee2edc59eba1e8, 0xcc6028043f3aae430c238f0022da32d1185954cd73282c060f85333def8b73b706be03831587e05aa5d4e0bc9485ff4077068300c32de550e47e000ea32c43e7d99bc18598a53b97a644875000050068110087e6db9b0e0f, 0x389cb86e1f66cd89b8b636e57ded2df367870400022c14c18c166ce1b2999b3636e4d56f999b0001180ef0af4e65800022e14f2c4a182306001ca9ce39e020bf8000500880d00300c220ca7612c65f86e244358032c4e25, 0x20a879f9b33dee0703ef0694cd042340386d00032a14966c18e1b632946059b61c9dc319386db7ae70c0001a051832ca36863b76286208386001c187d0fa0001402200c8a522194cc6021f980344fd63db196337cba9dd35, 0x306744cd8000340a011006452020bf00ca7ba8c057493fb4c4ca4a4c4b3c8bf99e41400fb0a443584150f3f325639cc19c126670f9706333700c2319b00006814022010018057493fb29298983c4b3c80620a007d85221ac, 0x44068143f35b6020feb6f6c6b9933e0fa44d89b4b46bb270c00022050021f9b15629cb9999c10000681417e0194f751f61c4a02882c6300c44114c3f006651221ac2c6021f9f499e4678fe97f3c129298a3b91a66f3b6e3, 0xd4666ce0d9da62b7f856f70399d87b0575c3c18e19c9952fd4230ea0000880d028393831b7e0f6d235cd84bb3920001401a6ddd2b07bb036472400028034089f9adb0107f4e1e0cb28db9b45b1c1f761342e769148ce1800, 0x992944e78002c798f52623d4b194e4800aaf370f599b00144689ea3296000030883285f8b18dc297d00750ea0000681402200601844194ec258cbf0dc4886b006589c4a028756235585a54493587e442a9a2916c4169ea1e, 0x358e4d0f1b79494c4e0cf23a3cb8c17cadc4251b214889b3247d13500006814022018028b1e635131850516955801922194010fcf856f7c5b9daf862b39e520ee92b91aa5d53a27899a01a0a6a6cc68ca896d9d27440044d, 0xf87e9c4a1832cf558c180004540e3cfca3f00001474d00dd3f136a3010164e0942a638acdb9fd82116a7ac190367440001a05008803244018220e48ea3285f8b1e63014fcc0199b2d2a249ad5320a5ee4fea3cef89ba7d15, 0xb315bd24aa744e8000001a01866cb4806e9e998b2a4ac4d9dc043f3007cb8e8cf2b30ba4f83e11a689e2d4ed025a01a0a6ab62e02ca3364c7290fc1833e00000d028045cb80500800cfcd099484298afb9cc0dc6b68f80fa, 0x2ca998f862dbe18ad0025143914a33cf2492a9d1393500006814022c5b7c315ef7e0cccf8500a01998cb197e336a24043f34a2b6d759ef8a523635a9754f3bd13b414d4d997a9a32db5e10e0000358ac0500c51202001cc0, 0xa01100632858c043f3e15bdce7a515b7c1a46a973e186f0e3635e8684b5d763e0000112db2c6d997a9a32db5e0f8000034030446632c65f8050ea296e3ccd96900c00cbdc9fe9f89b3be652f0414ca0087e67249aa4a, 0xc5a73f835f02918acf855952e5af0e594c36dbcd19512db3a49a80004458f31b6329e684b5ce82d60000d022018028033f3e5df28c1364dc4250a47739923e91c000044704031942fc58c04003b30f84f872e307f2a3421c, 0x2c65f87514b20a5edc7c9f3379973be2651318c9a9fc1100001401a044030018ea014220bf14b2f727f9c38fd47455c9e632c666d44e65cee417134634145a40374f2f0650043f326a468d621e36f292989c19e48711c6f7, 0x7c2999ef7c5b9db835f0c568016b0fa5d714a46aa744e926791ef8d7418b5800034e1f3300c014018fe14b8ca3dc8614b000069c3e66018029448fb8c2414a580029a9989a8002f6216898ea0000680600a00c00c44663, 0x9f234c0001a018223331c900c650bf163582e1f5f00a01000e4fe65cef89ba79352964413c078aab370bc6aa2ca5ace8cf2b30b5469ae944e1e00001a015af8031632964413c5552f0415c397e0181e26e194583998043f3, 0xbe06df15d473836727dadb5ad1acf7d1aa0cbacb5800d3132cd08000340a001806e9d9df5f66558202aaaa78aa440cd66262207f36580ce9e4d79c6a370e020699c128551f159b78b53f8b580070faface4fb5aaf8469c5a, 0x155553c552206a27330086678b6f862b181672b132252031060000c5b7c315bf34a2302430c00000681402200601ba7677d7d9956080aaaa9e2a9103359898881fcd96033a7935e71a8dc3bf32d7c2999ef7c5a73cd0f06]
private def sub_c_0_6 : List Nat := [0x7e600eaaa78513548886cb2067f0a59ac2d6430c249a181cb869b240b268e6056230f043d9a5edc42535b8f194c9b1a086fe47ecb800c44d56c5c03305716500113081e300006665aaba4621a30000680618421801b5f2c1, 0x297194b48d35aa947856f7c5a0722948d5acbaf835f04992de790913df3bda0a6ab62545b0b53dcd7d8342ed0f00000d00a00c0311ed5201000e60598ade9306980003408806006583d3ba7935e7189b3be65ccdaf805008, 0x57a88118ce50102e42de81cdda0f8804c0a30102d800034030052cd00caf4bc38f4942200001a050029102319ca030040067e600c446beccce1d608ea93e1e332ea3cef89ba774fe704d4601052f0e3c66165aa49291ea7b, 0x340a3158062065dc0600a59a788792bd0106b10f4711a75714ba9c90c52c0001a0147887900c010ab144c86292a40698000340a0031032ee030052cd1e4af64e677e706b28d21e36e3000001ae14e1f336be01478879006, 0x3c4e1e38dc347f1796b6865b6183659772d65a5448fb9787fac36c53c270681bf72905ac0001a045c29f99ef5b618128e2dbe18af7bf0666601881977018029669e257b5722eec529b368ff6813c3a15fba878d6ee8b5800, 0xdefc1b3b33300c030052cd57baf925103d965dc44387ccc788790088e370f4323f8bc7bcb5ebd5594da30d5c29aa70ff1f23c2a1dfbbba8d65ac000280440680300c014b355eebe49440df9a51011c2b3b62dbe0223330f2, 0x2a2916d8b80dcc4ac7b59427f2f0b348839e0000d0220518b6f870a00c030052cd57baf9251032ee221c3e664408c672bf30069456b2db1808a79f94bd4e5acff96929b174a58000340a01170a7e6b6c302d64a38b6f862b, 0x3fc784a5800010a411da49a80744000280440680300c014b355eebe49440f9fa2965092cbb803980020f162dbe0e1f330f20b71c6e1e2bdefc1b85676d96221f9a3fac4ab29b25dd8a5343f02d3fd51f401e1382d067da6a, 0xc57b2ca5935d543026e1cf2960035f0064f7af4043f35215896aadbdeeecf841cf0000a00d6be00c0283c2bd018b352517700652e600083c58b6f8387ccc3c82dc71b878ac81ecb111d3d149cfd4e878e8d62a6c0e4a6bf8, 0xdc6540a80000340180600a0f0b355eebe49440cbb88870f998f10f2010fcc01e2dbe18ac2dc71296670b00854685264e6bd521cfeb12532d7a9ca5800034088050783c58b6f8387ccc3c801806018b355eebe4945dc2dc71, 0xe9e220a5977006b56607b4a807f427f2ed9751c3fc461e5999c39e280812ee1bf38b4746b16bda6d1876294d2c037e7dcfe072a70a810b40b193539487f12d8f086fc156cc539cacd9830d1363128cdb5bb6a9665ac006e2, 0x440180600a59aaf75f24ad96e1e9b72e49640d14f3f65151c3f8f2ccc78a0204b110fcc019cf293620b18f183c250d31cf0000680600a00c583d2a1ed4e73c000280340880300c0141e166abdd7c92881a29e7eca125808, 0x34e1f3300a3c43c8064dc8c2a24e78000340a0110060180283c2cd57baf925103453cfd9424be9e52f976cb2ee221c3e663c4021f980309eb56607b4a807f6a387f2d78ac6fec5a6c8bce7a1680e42f7139e2d85ac0001a, 0x497d3ca5f2ed965dc44008007b169b142383500fee5e39e58c661d12c1f29d1182dc4250789f042c8eec41d10000680322970f99b5f00a1e4af4063f33f0b4753964e6f3007d1f000006805220463394060cc96c670e8800, 0x141e166abdd7c92881ecb110e1f331e21e488118ce501000fa7a4b453cfd9416bcab1c4e88df383ed2a39fd95fad21f949d7a5ac0001a0440a0050783c45adc3e661e488118ce5cab1c40300c59aaf75f24a2068a79fb28, 0x2efd3a8814b000068140220f1af844387ccc030052cd3c43c8032bd4408c672808006928bbecb20652f9716b9384d751e77c4dce0429cf3588786016336e1556d0cca8f300279c183d3efe514880e3000001a05052c0300c, 0xb62d99c0361b28dfda9e0f66d7d9b5b75b7d7d4a0357cd8747856f7cec974262cae0d076024bc1346e0d87b218c240e8800d7c00d6acc0b31ed0e8800034028034da9ae9e0d6000034030052cd00caf40194b743268b5800, 0x5b48f0f6d5c7f51791da993e0c8936200439c49ed1d1001cbb8af88de0f910e0005ac132e7a000018864a1f00000a00d02200c1e35f00c180610b5f3f627d3c0180a57ab351a10c70f998f10f2010fcee1c4cd019b9a0a6a, 0x1bf8b42cfb4e5d301922da4787b6ae3f780b17837a00533580f80000340a0110060f1af8060c0308028441e21f65af9fb13e9e00d5eacd468431c3e661e488118ce5010fccd66bd8c2580e8e558e37c06fe2d0b3ed260651, 0x6c2d4efb006e7e92dc3e66015cb827ad510901034dff4e0d405553f10c2180071410c218007111542a80001a050088e88060f1af8060c0308028441e21f65af9fb13e9e00d5eacd468e1f330f24408c6728087e795638df0, 0x1e4021f99d13e170e26680cdc785a0fb24d56c5b33806c3651bfb53c1ecdafb36b6eb6faecdf5674501abe6c10dc2b7be2dcec974262cae0d7c2024bc3718ac139b05431844828775632855086000e40648aa00006814008, 0xc568fd3507e538a16d8b804e52daf2d94370131439668090e064a1d7756627d9ef1920033b0c996facf731557a6ee4890c9000c91965811920000d0280440183c6be018300c200a1107887d96b62600d5eacd468431c3e66, 0xb629a9a0e80b66218000283fad85a9a70bed529930ca0000a01101a011998031940143c9102319ca648665c370e78b5f00c3082207d96be7fac75ec612eec4c01abd59a8d19424b218fcf85333def8b40e6764bbc1af87bd, 0xccc13e0204c049e9ca0000d01829115c5cd80e60e84c049c2bd38c9000068140060f1af8060c0308028441e21f65ad8980357ab351a73f65092f330f24408c67280810c650bb99219970c64f2e09eb560fd980d2210e08ca, 0x9ca332e183f4e4fcdb35b16c2d4efb375bead5c64e86c1edfeca38066cdaeecb434446c0f90395388160ed5c37c12a0192edc03db8509409eb54d786983c7f4648000459d87b0f6000e1f33140e14ccc260798086c000387, 0x700d86ca37f6a783d9b5f66d6dd6ecdf5686d5f430c9d03a14d862bbe037f16fb461dcb8278bdf61010fea700982909721c10c00314c4725c0000d022050030866be00c0295eacd3088d3333873c43cb5ec610105f910231, 0x1920000d022050030c200a010fce6006934c7f65b0bd000018b5f5c1480000d02804403001ebe00c0283c2bd59a300c2234110e1f331e21e488118ce5010fcc7d96be9e92d89f3f10c5fb659ac3a3af4c94611980fed8b66, 0x978668921a6b9e324379ac063e9dfe82917a0000d028e5c018052bdc4c03086184d8a29156762206a270680359a8d0440087e78ad0b468359ec149322b0c6b00001a0440287900657afcfb75662564bf9b9ac001eca128c5, 0x193872ca61b6ded5d555f5358000113636aaaa2f98c900006814022e5ce1c3c6be110028f10f20183008618410db145228929258c032cd57aab115a5bc4dd8881e23c1b999102319ca021f98031282f56a85f5b5954660c4, 0xd8a291449492c601966abd5588ad2de26ec440f11e0d0068d333220463394043f3b87956388cc24885a340f62572f0d65cf3341325bc04649502c365e04d01413000034088062ac70f99b5f0087e61456b408ac40c536723, 0x110028f10f20183008618410db145228929258c032bdc4cab3b1103457998043f317a0986244c07e13f375b16cd011b0b530997db363756af7d4130000340a0110bd1e39db5bf2e70e1e35f0880147887900c180430c2086, 0xec2028f10f2018ab144c630b60000d0280141e0f10f200caf4060087e600f5f66670e2206010c30821b136c5148ab144f6245652481826e158b42ddf0c571c5485c304e8be264045ad9b82666c04c0000d022050e1c3c6be, 0x696cffc4ccdd9b026404d8998f664a1837ce311ea56510ffae3a137fd84f30bd0000680600a010019f999428256cbb8c46512851963e49696630d0e0d2a249e0880000680600a59a0195e95b2ef5412505b10c0000d625, 0x1e40195ea20463394018884b67fe260bdcdd9b0262ca181b13318c40b188dd0f61ca87985908800006811028c579d80600a00d1c413c614f0a2632a5dd4a1fa930c00000681462b04c0300507859a7887900657a88118ce5, 0x680600a01001b9c1a7e9230000008382c8ace8bd0000681462dbe18ac1300c0141e1669e21e488118ce5010222e1e558e373c926c4c7d98c264a119988f52c3f1480e72a08800006814022c5b7c01300c0141e1669e2, 0xdb7c5df59af0000681400c01528749d26cc658dc787e2935d1449ac0000681102804c0300507859a88118ce501001ae1e55b9eb285e93ce9e8a79fb28d27499c79fda802f40001a04c0300507859a0195e8c0943268ca13c, 0xbe18ac4469b35988f528a4c4accf510bdd77bdf8367600caf5102319ca021f9b284ba3b4a0a973827fe264bc3cda033729c6839b231d8090c6e1439e17ec6befe03fb624e6ca6e6302598aabb935e00316df0c56ccc420aa, 0x87fd24c423b04f21a0d8e70992b0d78000340a03c00c0143c8f12cd04d8b6f862b111a6cd6623d4a29312806eb9ce199ea217baed102319ca00dc79af2b69e0ffc4ced2798df9af0000a01101a0f0030050f23c4b341362d, 0x9342f40001a044ccc1300c0141e166806111a6f510bd35eb2b3666e898650a095b942ca044000034ccc4469bd442f75de2dbe18ac0e67604c0300507859a7887900800cfccd6738c47a945275cc4a6beced57f5a704b1a7b, 0x6cce02ba5946fed4f07b36539749b59af6a3764d7800bd66488c21e35e0000d022c5b7c315b330180296680657a021f9aca5b79b3371fe3285046206907e9651ddb1aa2705870ca1940000d006234c4c0600a59aaf4ca1c9, 0x1dba02ae1c1302d054b966b026040001ac560283c1e21e40195e803283d38c914b35d077b0e25072798d800004406814006234c4f16df0c560980600a0f0b34f12bd010fcc01e6ccdc7f8ca141296310d776107faf5565b1, 0xf36c5b338033cfe6025946ff83d9b4a132458042ec46d788cff4daa2157234a9cec2798650000440681400a0180183c2bd59bea9c7e2dbe18af7bf0604c021f98c499c0fed8b66701651bfe0f66cdaeecb4336096cff6aa, 0x681400611046989903c5b7c19980c0141e1669e21e4af5102319ca023d50cab86c8b2a93c8e38f8650000440681400a0180183c2bd59a22081b13f54e3c5e91ac5b7c315b3304c788790087e6328d784c1886041fbdc, 0x701651bfe0f66cdad4edd94d8d0d4e1e643c838bdcfb8e443c650000340881467604c0300507859a7887900657a88118ce501000f16df0c562218991a1949ecada78469aabb0e251c118d4e1e6cab70f431fed03a0f42088, 0xc4bd84050783c43c8ea0881e3cbb3b026018b35102319ca020033f3195a888d5573ff131c7e6e2939b0266540c67986f85938243d144051940001101a0500283c0f23c518f3b026018b34043f3007184701c91880fed8b66, 0xb62e02ca33653a6c000063ca86bc0001a0180296680657a5aca5eaa2960000d028111cbb3b00c0141e1669e21e40195ea20463394043f30069ecada7846896f5549a3a832ae193c34f956e785921f29d3a18100006811028, 0xc66bcd804c2219b2e7941c159ba4d1bee71068650000341e04418129602879761c4a78a319b0d7a16c062cd00caf40192443c64a4d0ca1940001401a0b63c40600a59a7887900657a021f98b95be6beae04c53973d3603f, 0xf68fe8440000500681100c014b3650e632c678b49b8f2fd360031941e4af420008b860ff4344cb63a06ca685594a1cd65269798b91b166024e2cc08000342200600a0f0b34f10f200caf420008006604a58caec3894b021e, 0x32864866181000088140087e60fed8b666aed85a9df5becdd46500003408b3b0260180283c2cd3c43c8032bd080021f9888e5c3c46574f4968a589f3f65128749e632c65f9c7cd82c0a27ae25dd8a606e7cf909837c2c90f, 0x10fcc01f2e33237ce090ff69ad39b9fdec3452602da3320000d02804c0300507859a7887900657a101102319ca40d8991a17bea8a58c4198e3c2d9ae2485835e9b13c0a70d6000034030052cd1e40195ea204633974da5b, 0x141e1669e200caf5944a1d2798cb197e328e3e6c49a513d3fae25dd8a664cc8000340a3319630141e0f117e9b03c8200087e666716df0c571c54bebb24d2185e199000068146632c60283c1e22fd3600319404c3c95e840, 0x110328c09e2010fccd86a224dcdce8c86a6ca71c7a50c5637cd80000459d92ea5e2c83da5e1d100006805220463396328ccd7b0fcd80003c43c8bd96087e5275e9ac0001e0440ca3026b0cc999000068110881959d81300c, 0x59bcfe4d738297d875560dd982233b0263c43c8043f3006974d81632fc726ab92671fcde391493a32185e5f01bf8b6e11b00000880d028cec0180507857a03166999e7e5075525d297d8479003081b33069ac43d26b9c135, 0x1be71cc40000440a33b040188780701245386c00001a0440a33b00c014b347904000c4685e8c43c03809229c17a0000d0881940283c0f24408c672806333b33069ac3604685e8cc3320000d022050030031992820283c2bd, 0x4f003114abd59a56f550f20068d3129e2ec318c5e9d49346073b0087e66c351126aafcde3938f293b30c417f37ea7226574278b7d0908800006805008c56f84bf8692fe0000d0260180283c2cd3c43c8200087e6490f3188, 0x129cb8442df17a798bd9e81bf3a98a888001d8564adf43c2f40002299d658c10880000680600a0f0b34f10f200caf4019994f68a4ada784684d7b0e258c62233197e2934d9c7803000068110280f0098440ca00c6653d80a, 0x500683c086014af4f10f204c030200087e6749251d4ec38942dc63aa1af7d6a29d445f8b29351ef1844419c43d144d883f5396c5c01e4b28cda7929d61c9b0440000340e014022c4bd84050783c43c813040010fcc01f0a, 0x55b6d2102a001c601502a0000881c2e15952ccc4000080fcc651268a25fc000380340881400c0b755d19515d49d84050f2081897d6c3f43c788043f338367681adfe158b73b25d5c2b28f4df09ff8ac87a9790c4f000038, 0x2c68c82d9e27e79d87397f055cb85e9af9323b4261829580a80001a0700a33b0083fbd84050f2080878b1a320b7895f9b33dee073831889332b02676a836194594a9bf8d04dc37e6e4d2efeb36c39739b0e1b4e02cdac528, 0x18100043f3ec38942dfadaaf0fcd72324f687b9fecca2a4d79c6a42795006f8c0c568ee4302a90557095adfdc4070150000340e0140220107f4050f2055c284a7a717a59e4c82a0000681c028044020fef610143c82021e, 0x625ae2a9c5f2f7894430880000e1cb515d468cb4df8293e36d16c6110c0000d00c0141e0132bd10c2236582a1800a8000c0c465a68aa5b1800001c3a1aaf455190c00000681c02205002844178d9640c3c08657a78879026, 0xca304044000051b1020008c56792791c19d54c45d07a00001960871464222ab87ad961c40001a0e3a6d1907a00cb07a000c01555e6ab124140a86da2d8c21e80001a0e3a6d1907a00c913a000c650b04052bd558a244182a, 0x452ccf7b9a161c1e783039a6efe43441a4e02640f6db4841e40001a3a8028033f3adf3984972e3ddc2999f01db67bcf8bc62780000d03800c9ecada290140211dd37ca2924738000340e0036cb2fc03005008382c38e8333, 0x3a839c9e3f36cc021b0b53becdd6fa8cad0d70cad80c41c84373079e5d16a76d09d026fd986859fd4dd831d00f20000d0280440e1f9840d445fa2883f6cd6c4043616a77d9bada76ff651c0336c1edaedf5d900db2d8915b, 0xb860fed8b66700dfeca3616a783d9b5f66d6dd6ecdbebeb69c3d088a6f3c8fea7041c8403cd26dcdd85707463cdeb01c9bf5bf06a76bd5132078346db484620000280340e0110064520293c312d881035117e8a20fed8ecb, 0x4f14574d883054af6a99052f61004376143da8ef695b453c299981c118c660d59da62118e1ca93320001101a0500e00300a0e29e13d95b452b055ef40018100043f3625a88bf6cb055d0c6d9c51067536263ed26670a6c51, 0x100fc656864e46679706383b0683a996d0b224cc8000700681402200c028c400c0e29ed60d57c46e593c515d3620c152bdaa6414bd84010dd850f70a6666658cae1b3a6c00001a0500e00300a31003038a7b58355f11b96, 0x6d6dd5ba5d9b7d6dafb5b3132c200fb3f13a0c78ac340268255850803e0038a09d13a000059f31f97ae031448a2fecd200b0000681c00a00c1c53c2c14f6af4c455320a5ec2000caaf88c4376143ce5a8ae9b107a8cada29, 0x7e7cb831adf01706ace87508865839dcf03f86f0fe1c6c4d8daae0cbe6da1b9373bb16f6d9db7beec1c4c03167e27a1a208a0f3755780b001c504c0980000881401a0e60300520a010fced8b66700d5dbfd946c383d9b5f5, 0xaa788cbd90572d454436a3d37d8441a1e361cb83180b83b068f0075195a180fe8591202c0004603b5ac0f8000700880d028332030050060e29e160a7b57a622a9905aaf88dcb515d371850517b08021bb0a1ed4656d14808, 0xd7c21a8ad11c465eeabc9d2c62180001aec202b1280cf5bd1b5f00b00c8cb530dca1c5dc43000c4bd8589f3f45317c3980003402c0600a00cc4b6582a491d0e870710000681c00c014100032bd5821c51495b4f69e0c4557, 0x42697a048a8129580da8a8001cb820575c4fb9c94ed322b742cf8a81500038c0a81500000d022ec202b1280cf5bd1b5f00b00c13183511465a986e50e2ee3700021ce24f687e000d47ce28a89d00006bb080ac4a033d6f46, 0x8bfb309a9632c1d18152dfb3ac67d839e4d83f35b90b6378ac6e4b3305280fe8baca31e7360a81500001101a0500335f00601633aaba32a2ba913d963e5cb7ecef61015897d6f46054c67d839e2161ff158087e649a1cc86, 0x71897b0ebe01802820006f5a1cc430f23c4276318a82c08785400003418f12f610142185476a1500000d0220500e00400601421879625ec2033d69e28c69e02debeaae8ca8aea4016748818632eefe0f0a22b87cb837e0a, 0x9c001c80bf17e000043f32538b528df0ac58ad48129000088143f307ed9ad88086c2d4efb375beae1d8972e5ab58948293c57bf8a1139632e7bd812900006806006625b2d250dc000300ad977aa1eab11a4ba2a3000001a, 0x7e6648a09942b65dea87aa3a588d56313497d3e2fc9fd8a3c8e7a1e8a20ffd65b16ccdfeca3616a783efb3696eb766df5f525323555a9317ea40c40000500898962bdd45090b09917e1398cc0076fec085b9e17e0038884e, 0xb62d99bfe0f6d235d72d303320001c0220340a18900cd8a73cb180a1e4e1f336b8080021f9a1e8a20ffd6290b62d99bfd946c2d4f07df66d2dd555dd9b7d7d45fa9317e0001c0220340a00602a624301c3e66d7002820008, 0x36042e2e21642713ef2c05805a004b8bf001b8bb716c3600000d02804458c062acd7117f6280a5125a589040c5672ef814242d8b58cf2ef609b1cf10b8b85925b4bc4666670de1c522a61545f33480001101a0500216d3f3, 0x18917099a16bf9795497a7098146021b8000e1f330400118ae38a901a60000d0220500e18900c5585a51a6aae7fae189c5fd8a300e780a1e5d3fc125b512e1f33040010fcf9bc8d17e5ecd20d352e0d638df02858b79731b, 0x39e34ca1169010fcf971b8dc46c0c14c0978b68dc0000340e014022e5cc48062acd7117f629cf0143cbc116970e021f9b1b370692600fa5b42525e1823700000d022050fcc959630143c80616970f99820008520a9d4bc71, 0x62717f6280ae9fe092da89624301c3e66080021f98f239e58c5f9b8ac49456ac518e25eca11ed3833645f8000700698900c559ae22fec539e028797821a66e2f862d3700000d0220700a18900c559ae22fec570e02bc10f2, 0x54ea5c1ad21188b68f692097860be56e21291707d2d642d016015cf89e25f401c90001000462b52116a7c9c7000e1c200087e75bfdfad53718ae7cc5a386000140082847b4e0cd93700001c01a05003156169469aab9feb8, 0x2171e462216cb26900001a0440e014008080030052202693972b657cb0c49566b88bfb14a172e2c65a5f9ada97860be56e21283ea269a42c84822e0c442d964e880003408814038e5c02bc100c55917cb4e66080021f9a3b, 0xe5c71ca107f3480fd4804f5ab6c5b35216c2d4d381fdbec4b9baaabdd57d5499a40000681c022050c48062acd7117f62b87015e0a4f97b513360e19c7285cb8b1969ccc8809a4e5080021f9e56caf960e49d1980690d8120, 0x4906900001a0706200602a624301c3e66d70028042ac2d2a275525b468c4f9ff4f8bfe0b628bf93e5ee6c16338669316df0c5634d482a72403105f80007006811028625ae0062ac014a27c145fd8b27cbd9c370f360043f3, 0xa11da97a435716d1e40000a0d20083a35714b9d100006811028070030030c070e029f9d5074357081a9973c4ac85d1617540ca6935978920b202a89bae0e8800034030032294f64d66e1c90000680600a00d88f550bf, 0x142fcc449c453540bc73f627e080602a624301c3eb80800224f99c2c13635e9638bfb17ae1201a77c0a162de5c1fd8d9e43968598cce1f60e7885c000df598f74c0a42590fecb63c800014038010fcd6d0fa979134b21ee, 0x633832a3b633338730d9ca0000a01105570f9987b2ca80e13c28dcf3e00001c01a050088050f201801aa86cb180e1f3317774240f97040a6d370a11630fec6c85bfc7ea13c37c51acc67028cbcb9eb28f70000340881c028, 0xe94b92979f10000e01401a04410006006aa1b2c6000a4905ddd0a4be9e790b262b054fccd82993dc5365e1e83e1ae07917870fe0881f3fd8b17f5e9492c08782ae66e5c0212f3f580e7843784fc1558099c7243797ac71ca, 0x3d13862e6c521717ec56bd3e20001c0220340a1f9806aa05de601b0014920063a1497d3cf20f2055ae3c173fd96301c39782078af97040010a64b21eed8a5362fcbcd7a524b021e3944ac85c72a8f978cce1bc38d8f06368, 0x141009ac9a9b91e4ce163241144f90000340a01c022be18b7971a4018019d0b96392021f99d15b47a07b4c01286c0b610bf4f40cf89353a20000d0380500880300a4900ab5c73faa05df65903c57cb8063f39806c0f8d5c, 0x3e2728157823c9ae07944d1f4250ff9ee304508e50000340881c028018028046c529b17e5e6bd3045268b6b43fa7fc000380340a0e8df0c5a69006006742e58e48c0ccc0216d0553d101c279f23e2b454b9f3000069cb00c, 0x9b917c699fc3a20000d03805008806006181998d23a172d7c316f2e3a27cce549c26b46b519421741fcf940709e7280001a07008814008348030033a172c724f9d5c52efcd4cb9e3a37c316f2e015540bc103e7e92d2474f, 0x241a9ce8f3f496923a782af0479069c719b8526c503f195b16d8b6670117cf337fb28d85a9e0f66c0e58cdf66d7da9fc333bb36f82504f2806644cc46ba42a425000e282a4548000340e0066a7014480e48069384d732e26, 0x18028030dc09456cbb988f54920250000340a01c00c00c691d08087e6e58e4d5020672b15a97ab812a410f6e14253d3ada2d93002500004406814038348030033a172c724041cac56a5eae23b015540bc103181998203f3, 0x1b80000d03805008806071016018540c070f9982562be5c028200087e7438819782ee6909ac9c9347269b4dcd479df1319c90d58a2ff462c65096abe15b47f0151c16371466cd5ca344805d1b78f379495a87edc3700001a, 0xa6d372b11635aa330b60000340e00504093e878791400000e00d00a0160186e2296260339fb280e22a1240bfaa05e0156b8e9fe09258c070e12b15cd8d7b58a2f9b8d8a4800001a0701c45400b018028030dce71d0e4e188, 0xe7eca05fd502f00ab5c782310301c384ae5c021f9be15b5178e56e21283e8e88000340880580c29b2f1943f334c7fce5000070068050711500186e248e9e480b049f1e48a58980ce7eca0058bf180e1f3304a4404d272808, 0x70f99b973f3256793b53f809808437cb3c14c6ea3e6c174146039e40003c4f203a024cd921936e63b808b9e4000068117150840f009e0b6cca22eb9e40000e00d0282d8028388a800c3712474f2405824f8f20168a58980c, 0x453cfd8980a4900ab5c00c2d9b162febd0e22a3a79202c127c7900b6502fea8178f04621258c070f9982562be5c022ae1cadc42535b8f14d9c8cf245e4376381f84f4e50125984c2d80000d0380440a371094d6e028b06b8, 0xcd8328d14511b80001c0220340a03880b0180282000800cfcf158a818037189f3f45292d2474f6500ab5c1202c127ca01d12d87a0f81ca63351cfe999c37871b1e0c6d0b93a552f150003977b04d83f0e50000340e0030dc, 0xcb686e0c0ec3897d68bd8c6580900000e202c036be70e370ad9c93483700001a07002f5f04a70f998051e21e42a3d3894e5c1c40604000cfceb1665d7aab29b461aa1b14b022d2065dc154c0d705001cf6a7f009037e0a, 0x2e63700001accdaf8050f20e202c0604000c58116a894f1144c41632e673ca696c00006811028014788790a8e5c1c40580c00c302cef61c4beb42d9828c755d3c2322c75725007e2800000d038050028f10f20e202c06008, 0x24056ce49200000681402207002c0600a00d542ae1770fc59cb9c99338923a7c9f2400000d07101801bd68860e62180001a151e9c4a00b018029101349ca020030f23c4480a06beccce1c6e2d52d9184b1a7b198648ce1a4, 0xd7aab29b78229a8d2a81789b058116c9f17e0000d00a00d5beb12782400000d0dc151e9c4a00b018028036be24188c5f8db5125b05f80003402f5f04accc03005040010019561a4ade648ca2d58a25b000387d7c1c405806, 0xd9df5c02acb673c0001a0160300500645a9e0e902a207ae24316c0000681c00c0e202c03086180e1c05665d7aab29b78229a8d2a81789b058116c9f1b80000d0280701c40580c014020030dc10c1286038717eb6890665, 0xe202c030c070f998e784a014218f10f2cecfcc6e2782d95887d04a0019d8033f38c32353d8faac43700001acec1c40580c00cfcc4304a180e1c6e1201f45b0e79d12b6690e48860000680500691b2188c1d10000680580a, 0xe8d18eab82a2c09e1190bd43c3b4a01af6372cc260a80000681c0220500285f8863c43c85472e0e202c0604000c300e7e6670e12b5eaac8c258116a783a4878c41035380e6ae3f83e0b28379e8c151c7360ca1b80000d00c, 0x160302000800dafbb0e25f5a16cf37468c755c151604f07491916311840cbbd15ed4fe35204c0dc9754b96c2ff73f361bec1416c0001a0500881c0710160300504000dcb8540bfcedadc430f23c43735f761c4beb42d89d, 0xb12e4c03665559e6bae49c2b65de6a82a0000681400c0141000300b0e22a385333c5a21af80f23c416c601cf095999c3ebd5594da30ec545a7985e02ab14c64058000340e0110281518b6f862b015c28431e21e59d999871, 0x3f875082918d47e80e1f47d99370200087e79d82d871afd20885f2e02cccf16a906337c11392410c00011028ceca5cb262b02d7c0a110bc5b1e4f40ba9321c400038ced302268fa0b6000a09779aa1280001a070030059eb, 0x6c42e3c9e8175264430000340a01c1630196264e677726028200087e7db8d8036525300d1ad55b4672e7c993fa6de0cc1c89e25f400360000e00d0220500300500b59a7adc9806eb96242549ccee0ab137460f0c49d0cd5, 0xd4658e4ee660f0c48f5d890800210f45136eb5494d472411c8e08d3cbd43c540000700681102801802805acd3d6e4c0375cb1212a4e67705589ba3078625357664dc3f9a8dd09d4230417d074738621b85094e5c71ca1182, 0xd461e1894d5d99370b18862c1277333a1010fcc6e12090cba56aada25689e3c94217460a4c8dc0000a05fd7e284a5f158dc0000881470ae5c250c110b9051e54be2b3d02ea4c8bf0000681c02801802805acdcee0ab13746, 0x5b489ca1182637264fe9b7bca0920dc1c0526d6fe0dc0000e00d028045cb80600a016b36c4c9ccee0ab137460f0c4b519eb38e0d8a11821da0001c01a05008b8572e1280300500b59a7adc9806eb96242549ccee0ab13746, 0x6323700001acec030052cdb12fcc904861f44a4000380340881400c01402d669eb72601bae5890952733b82ac4dd1b51878625357664dc2c6218b049dccc7f1d0840010fcf85094e5c2a08c1051b9db8769205d268d6a85f, 0xd46e84204d5d987f26e0862c03708c21e1506dd99d476322180001a0440e0140dccec0300500b59a7adc9806eb96242549ccee0ab13746d461e1894d5d99370b18862c1277333a1080021f985b2521c6bf482217cb9999a1, 0xc4dd183c0862065e3a3c5fd983dc5472e625a8dd08087e79d82d9292161c6410710000681400c3d6e4c20008e14ccf169296337c09262b44ea40540000340e01400c01402d669eb72601bae5890952733b82ac4dd183c312, 0xf0c4b51d113d6e4c043f38b43c71589430505dfa9fd21744bb70ed37068d6a85f0485820cc1b36a0a6fe0bf0000681172e128608061eb72601bae00817e0d81b0000340e01100b054030f5b9300dd72c484a9399dc052cd, 0xc4d9de2fecc0147f166f460f1d1c540bfe5c1fce0963625a8e889eb726021f989439460bd3c177ea7f485d121da68d6a85f3866720c82436b06efe0290520001c01a05008b9707f38258c0600a016b36c4c9ccee0ab13746]
private def sub_c_0_7 : List Nat := [0x4a20a40001a0440a01c02a01802cf5b9300dd72c484a93989b3b88620717c052cde8c5e3a38f7d981e1896a3a22e8420008151cb98d8711286081b1205d2b6a4c9b789f794f08290520000d0380500880302a01802ec4c9c, 0xeb80a4ada7b4f127351e77c4dd183c312392e1f31d5393a5ec148000340e01400c0167adc9806eb80a8052cdb12100043f3094e864e6a3cef89ba3078624218819788bfd1e88ecc1ee0a4a1547c566dc92227520482432d5, 0xcef18cfe2cde8c1e18927b3d6e4c200087e71a0c1ad71f448287a3b10c782e792617e00014008b8632a2666ccdc2180001a01802966d897e6482468fa0e2001c3e63aa7274bd8360000681c02a01802805acd3d7625c9806, 0x88d0604d8ed000d06d972e657c54359da06989eda11c0680000d00854fcb80315b452028062892d388d66d890369fe0c0dcec9c4995d737bf694da3081b8003888d21b8001c18d21a40000d03800c0291480cb1256e4e626, 0xcdd8281a4468302c8df3fb17e000140380340880600a59a01914d892b72733be26e8c1e0bd84020a8798cb33e5cc1ae7a894f6468f0169c466de52182dc42535b87f3825e3518087e6a9d1d835a1ebac7d4a6814d046e034, 0x9f9b20466ec140d07b800044068140380160a80500c052a2403229b1256e4e67720a5a71197b080878dbca4d46b37137460f0c4aa3b19667cb8c16e21281c5837ca0fe704bc27b06c7adc980817e468fc1831db70c6566c, 0xb9e8ed6b50f17e000110380340a33300a018a2403229b1256e4e67720a5a71197b080878dbca459b89ba3078632ccf97182dc425038b064f7a8d890363d6e4c040f73c03b553a1344e3b40001a051998061eb726022e18ca, 0xa248eec2a6c07fc8c9c96dc4e16c0001a0700a01100a01802d668295120193da29b1256e4e6a3cee0ab137460f0c481b169c467adc9840010fccbd9052f0878dbd479487058cb33e5cc18c16e21281c45fe663f03b4431e0, 0xf0c4a88d89010fcc1fad509f6c5c04c0a25022ca3616a69c0a405a63f7d9d812e6833d1559bce2a5282e0ed001c61d285c000e41c1e6d0b816ad985a00006b3b00c014b37a3078625625c9840010fcc2dc4a2911b47d120, 0x1403166a89b1327351e77c4dd183c31206d360fe144a23d1cb4e233d6e4c200087e79d87890b8f216c8c10343c1c4dbca41da78153a3ba1ebad6b5fc0b60001c01a05008b97182018e4cf580a59bd1f3b10b8f3adc3f9c1, 0x447040300a018b3544a7b453624adc9cd479df137460f0c481b4d83f851288969c467adc9840010fcf9705b12860a521fd36f4489221e5aa17cd191801d12b4010bedc07600c1906668afe03300006811038051cb8e0806, 0x45256d3dc9cd479df137460f0c481b0bfe8f4466c14406650aa3e2b3fa6dc921a144eb54904c0a24924198000340e01400a018b35448064f68a6c495b939a8f3be26e8c1e1890369b0510200336666858c83300006814038, 0xb12b36aaeb86240cf119eb4642fe319d4d89270a131385834ce18bf0000681423201403014a8905402ec4acdaabae189033c467ac03118f40e1ce194238e2fc0001a0500e00500c052a271182a016b34f5d8972610004006, 0x700a00500c052a241500bb12b36aaeb86240cf119eb0800190f0db23127f51e26a2317dc39fc285360e19c71a60000d00a0180a54482a01762566d556245105fd539b0e1c5f8000340e01400a288018c900c052a241500b, 0x10019f99a11db27d240db9381c4bba3b52f47aa7adb1a60000d038050028060295120a805d8959b5575c31206788cf580800c2fc698ed93e923a349cd885de81d3142c7f715d1e0fcb6aa78bf0000a3519b7a8e3b40001a, 0x1dbd188c7a0249d1fdfb8744f361480bf00006b16df0c5602806289b12b36aaeb86247adc980800cfcd89a48859effa3b8754e89e6c2901ee0000d03805008b16df0c57c2b3b6b86240cc0500c052a271182a016b36c4840, 0x500e00500c51362566d55d70c4820006666c64d09922883de4e6a3c4c753a3118f41d1dc3cd81502a00001a070028060295120a805d8959b5575c31206788cf5b93080020033f317f8b6f862b1a6648a20f7939a8f131d4, 0x288018c900b0540a4198bf151cb8e080c51362566d55d70c48b4e233d6e4c043f3d4789ba79d4e8c463d0387387360b19a3981448fea3b9486084a0f14d9c8c9761bc38d8d48aa8be64e4001632daa4d5523e9704b80001a, 0x540a4198bf151cb80500c51362566d55d70c48b4e233d6e4c2000800cfccc914427327189f3f4969221645fe8ee1ce1cd82c671cd1cc0a426c0fea3b2172da3c98242c250920f11889b01ff2325c4b80001a0700a01100a, 0x3408814006018e4cf5d89014b36aaeb893fd18200db43cc649cb12f05b126c24893865306f2e4404d272808cec42c389c752ea410b45c198468a000005008b06ec4e5d8ace5216cec42e3cc682344e40001a0700881400b, 0x160a81483317e2a3971c101403144d8959b5575c3122d388cf5b930800200378293e9206df4693887b6260d3285dd8ccd84644e4a0094f4e528fed1e5d25926b092280000043f3520aa5495fc2c800298cb630452800038, 0xb12b36aaeb8e8c2a0e0969726020031298be8eca0d120b668cb185b001d3f51ca496c650c18000340a01c00c014b36c4d55625a8f5c626e8d445c3b93080020031fd36f4490f1a323058e2fcd83f85b00001a0700881412e, 0xb63c53672325248264d122db86c1fe1cb0ad8d48aa8be616c0016d47db9dd496d000021f9ae95d6b596adfc2520000d00a018a26c4acdaabae3a30a8382020033f30b646038aa747744975ad65ab7f02d80003402806289, 0x476a5e82d0f3d0bad6b4a66822a30e594c36dbdabaf5bfb5e155071000089b18c95e9574540000340e01103301403014a892d388c1500b59b624200067e7555896b817e7045472e25c50351e26e9fd1a8896c30660b71094, 0x8302c8df3fb0680001c02803408b9700c05388c1500bb120cc0505b2f1549891052f61035c21e1da018b49b730660b71094d6ea2438e263a87f22f91af94c198c9c1e9e7adc9a20269394043f319973f319633291e4f02a7, 0x34030052cdb1202153ae92401c40001a0440a01c72e01416c8297b0800a80600bb120ccbc552d70879890295125a711acd01001a4fea3c4dd3c769d436e1fd831fc30717cc16e2129adc38dc31952b336194cdd8281a446, 0x340880302a01802ec483301416cbc552d700d3a360dd887179731220a0a4f5840c5716838d059da0fc65686d022a342d0360c2fc00022034100043f3b62d99c037fb2983d9b36bbb2d190b8a878444854000c431dc54000, 0xaf0bb0970000500216d29707f6c5b0b53566bcabc9290000680600a59b624031209ac248900000700681402200c0a80600bb120cc0505b2f154b5c034e8d8376272e20a5ec2021e6247adc98bf42d40c85c688f24685f800, 0x3fa85a8f62b5b41faa78290000681c0280440180658993865306f2e014414bd8402f154b5c21e5125a4f5b93010fcce0b1960c4e438920476a5cb251e5b468c94dcf25d86f0e36356ad56bb5f35d41c4000226ccd5d5bdfd, 0xf0c4aa9fa04640a80001a0700a00600bb120282002a06616cbd9052f154b5c21e052ccc69b190520001c01a0500282d9052f61001500c01762419978aa5ae10f02951388cf580800c0d1241c5e8c753068bfedc1c698cea, 0x89b18c929f3882d80003403005b9300c028f5829e81e9566d890101e2c018b4760d00001a0700a19980c01402d66d89080510e2f823421e351f3836ec498cd470660000d00c016e4c0300a3d60a7a07a5582b346d905, 0x66602bd2acdb12100043f33821f41a312d70c67dfc5f2486841aa3b52fb10ee1922885ee6c680ee03dcb22906830060cc713ab7f09340248a42ddd2140b6cdb0e594c36dbdb51306ae892f2c0fba01c59b871001cc216871, 0x1802cf5806053d0038ceac5b7c199f0a72602bd2a4459b624200087e75bfdfa515d79df5c6bb8bde083c5809ae851246c41251c46530ea0c2fc000380500681100c00c0a7a000b3d6e4d2245d2d38b6f862bdefc1b85676, 0x80fce38dfc24dcde01120c396c5b18c929f87ebf8d36c4634c36e6c1e7329cbcc58e4a40001a045bdf8362dbe1c28043f3b2986db195166db990b8d32400034c62174e701ca13f200e5dce171ddef8b178d30000681c022, 0x3b9a03b84013aaa5c1acea650ccfd2acd080fce98c3a2520fd485b16cce00a4c616ff651b0b5356783d9b17bd45631b58d7342cc99688ca9c4a4000380440a00d6c46838b6f862b010a5c1aaa7defc1b8567600c913a000a, 0xb1210004071cefae35df829afb1230c715201c40001a0701c403029e80030059eb7269122e80a59b6262fe26f044a5240f793e5ec388000440681403801403005d89c4de0b6270a00c0a7a03934887af16df0c57174042a7, 0x24c3da012451760000d03800c9ecada2901802dc980a3d60a7a07a559b625101349ca0233beb8d77e0a53878aaa62e3097b49398c660bf0018b6f862b0102fd1d8710e20000d038c5b7c31580c016e4c0300a3d60a7a07a5, 0xf34c6ab07e1760000d0380518b6f862b0e22fc0429706a0193d95b453c2b3b33301802dc980a3d60a7a07a558291166d89080fccea46394fb1230949d445ee6e1a193e5a5539dcd01dc200c3a3aa2ec4618b1ce706fe556, 0xb12100043f30e28a53d8bb4775bd28c8dd71aeeaac612f7b133193c1bd6c41f8710000681102800c1c53da290678b6f862be1403005b930147ac14f40f4ab0566d897e62eeb7a515b7236316b8d761e2aa98b8c3d0cbd9c1, 0x583b2ea9a7bf7e0222eaa73b9a03b80358c7b10202908e3c2b3b4013ab7f0934026830b0bba3b94e2ef0e1203bb40c858bb001bdf8370acec324a7bb98c04485d8000340cf16df0c5603005b9300c028f5829e81e9560acd, 0xaa70b35c27b8c7177dfec454e0d51da972c8a40ee4a78e3a03b8341802756fe1268042eddd2143ba16f0e59426103fb23ab0b60001c01a0440a403244e80030059eb7278b6f862b06602bd282a3a81c4c4eb87e762566978, 0x5475316df0c56b0566d890800229b553cc65ecd08de37f70cee0bb000068032c1015b2ef68710000a01c01a0440cc0600b726018051eb053d03d282a3a98b6f862bdefc1b8567658291166d89080021f9871d965e0bb989, 0xe159d80e33359a8809a4e5080021896a22fc1e29b8e8e86164e0b0e3394c46207e2492481c8e287465a54f0d4e4cdb0f9ba6c4cb9b8bb1b261042c8000340e014006053d000600b3d6e4d2205b559174adf5cd7a0cc057a5, 0x4a2bac301ef17e490ee0c4d01dc01fb417ee916d8b808d6272ca40f2600cc000280700881ca0583442ccb4ef17e0000d0380440a01980c016e4c0300a3d60a7a07a50547502daaceb89122e95b94faf438e2dbe18af7bf06, 0x2b6b04200798a33c8440590000a00d02205403005b9300c028f5829e81e9560a4459b624200087e7c2999e2ddef9daf8706c560ccea05bd7aab3ae45d2b61c45db12d445f82c8788c27f7a1ec4a627043ecf20f25ecce59c, 0x53d000600b3d6e4d5675cd7a02bd2a448ba1c4152cd0f1d0e3087a8b5b10200082493f86220e9f67067553117416c0003803401814f4001802cf5b93559d735e80af4ac492245d0e20a966878e87a8ac4f828c21eb6217e, 0x1b2ab35eec4d8b3705b00ad408567385b0000681c028053af40374001802cf5b93488ab22e8712b7d7005589f040cc157a559a021896a22fc1e230f430f4164bd99c0b66fe262e9b387060853194e7f42c8000340a019806, 0x8a2328045c3c7c0dba1a445591742d871eb80cf9707a8b41e69bcf23a0839834edcd99b83c8000340e00500c016e4c031eb053d03d2ebd582b342cd532f74db31a445591743895beb80cc041c182074253879000019608cb, 0xa6d98d222ac8ba56fae033e5c0a8200087e7146e183f195a1ad8b806c2d4d9b5f60f3ae10f7ac0eba16e9681912d040fdb2803068630a90f20001401a0440280600b726018f5829e81e975eac159a166a997b0800aa9b663, 0x801e75da1ea6d8f81b743488ab22e85b0e256fae033e5c7710746d24f89c0fb069d54c45d01f0000e35ee85912d040fdb28030686305d072230ed1ca03e0000d0280700280600b726018f5829e81e975eac159a166a997b, 0x801e75da1ea6d8f81b743488ab22e8712b7d7019f2e195a180fe8137fa1715b069d54c45d01f0000e00d022050fcc1fb66b62021b0b53becdd6fab8066c32b435c30540280600b726018f5829e81e975eac159a166a997b, 0xd7687819f2e00c0a7a000c0167ac043f3c561e98cb0639573f3b126216479b22130fa000144eaa622e83d0000711775ee80ee06ffdb41ab1c2302e8000340e0110280540280600b726018f5829e81e975eac159a166a997b, 0xb2986db836f44b6db07b6bbb27e84cab9e2aefc77f2716c00014022067cb815006052b05227400102e8f42139411b4c117fdc42a40072edc5dba38411c4fe44096e1da5cc475bb9dc05504400007006811028054028bd840, 0x24cd918091e1525210a4ed8942d84a4a9d6e07c000220340a0047588b5cb9f9ee436af085b627dcc6ef0de1fc38d8d11e0c6d17a2e39fa130aeb891f7781b485b0000500880d008eb116b973f327e457703c4372cdb0e37f, 0x6c4dc538df720c2782e8000340a0110380540280600b726018f5829e81e975eac159a166a997b0801e75da1ea6d8f81b743cc69115645d0b61c4adf5cb13e0819f2e7e607c2e87d8b4a701cd8a835e518db0632d73c4410b, 0x582b342cd532f61003cebb43d4db1f036e8798d222ac8ba16c3895beb80cf97589010fcce087f60d4de791fdcbc8e2524a083d8ae0bada8b40e4df9969933b7ca60a2a1c03ac66c41e1770fa7216d2a44a6b703e000141fd, 0x53d03d2ac1488b36c4f436501e24fa7b6245eea98360000681400c016e4c0300a3d60a7a07a5488b375eaaceb917438859a6d8f81b74303f4c6c507a0fd8ac0f8000340881403803e0a80500c016e4c031eb053d03d2ebd, 0x3e0280600bb13e081539300c7ac14f40f4ab05668402b69ee53c10a6ec4b5c553b1555a3197b5b5b110f56f332a9c1fd050b60000d03800c0a56080c01402d66d894901e24fb122f70b02c8000340e00600b726018051eb, 0x589cc47743d0be0000d0280718ac3f0083fa0ce2d01f01403005d89f040a9c98063d60a7a07a5582b3420553aad184bdadad7687ab799954e0fe8287d00118e6beb80f200153ae9ade1740001a0500e31587e0107f419c5a, 0x8b407c0500c017627c172e054e4c031eb053d03d2a4459a022829dc07ea42b789202b38c54015001cbb15ee2dc6057d3f2fe2a17e690a902a000c79577882a40072e82389c2fee902bc9c3581500189f407700bfc55797c6, 0x15627c1033e5c0a9c9fa5488b34043f33fa16e2e9690ba77337079d88055896a22fc1e2aa98b8c2310e682780816c000280340200580cb1202966b9300c7ac14f40f4a0cc0fe2b4891742e9fd0fa0540a80007006819e2b, 0x9b22482d8000700681403603e0280600bb13e081539300c7ac14f40f4ab056685bd965e0c4d53d708c93dc63a8fb128194202a0540001a06c01814f4001802cf5d310f416c2d8000700681400c0167ac03029e813ab1581f, 0x42c84e549243960d5480c40f21181a800dc5006011d524d2dc3c8000340e0110280b20541b033e5c0a40600800cfccfeca736042c5d3640be0001c01a0b2054e081f01403005d89f040cf9702a726018f5829e81e9566d6f, 0xb671c1a99243cc650b1393ba174b210bedc0d40001a0440a01c00c016e4c0300a3d60a7a07a5055627c101fd7118f62312582b36a98330b671d2227b8ba5a4b1a320b20579731b06c100043f30bf290c17cadc4251b26b7, 0x6607c2c815055ae0200352f687bc14636324e52227b8ba174bc1c1e5c858ee90bedc592b7cd63da16c0001a0700a01100c016e4c0300a3d60a7a07a5055627c101fd7118f623120b205419f2e5829116684001154d3dc5d, 0x88140380340180600b7267ac2c8150660ab5c0400140d4bda1e053d03d2d89f0407e31b19273cb9836c4624911668084f71742e85b3b9417408cad0da142d8000700681402201002c06589014b35c98063d60a7a07a5, 0x59a4e42dcdc0ba17d0b1dd2179db717ca8c3a6cb4836488fcc1f8ca10d6c5b3380cd8651bfd946c2d4f07b36c152dafb36b1aedd6ecda761065de76e95f41e40001a00c0a52274001802cf5b9308077282e81195a1b4285f, 0xcd4cf5a287d000068140220107f79710bcec705f9db16cce02ca60f63e35e9c2671c2f47702fa22fba43e8000700880d0280b205419f2e00c0a40600b7267ac05740f4a0aac4f8203fae23184006a5ed0f312d88c198c808, 0xd7118c200352f6879896c460cc64042cd27216e6e05d0be858ee90beddf2a30e9b2d25e18d9c106cfccca15b96c1f7405b35535be6b1ed1500001101a050102e78087e6d043ee1bc3f871b13636ab83f065ce6d17a1a45d0, 0xf040cf9702a726018f5829e81e95222cd080021896b863718f620352f65e18321e6324e42dcdc2d21742fa163bbf283c8a88992934007d06a0001c0280340883c8330b20579700605203005b933d602ba07a5055627c101f, 0x101640f80b0180281a98902a7069b9fd067cb9c98063d60a7a07a5b12b36aab062f60dbc102a0811681a23b2b69eeb7ae912539b62461d45aee6e05f43c5a50b4a43bbf281a0000340e0140220b20541b01f01403005d89, 0x8a5214a3281e400232d371842f8000700880d05902a70403029e8007c0580c0140d4c4808a6e0d315e5e9e5b1019f2e7267afd2d8959b5558317bf040a9101349ca100e5de5d769ca3083f2c63302d8000340e014022, 0x24c3e8f056f0bb1334077068300c6e00b0000681c0280440cf9702a01802dc98060147ac14f40f4ab0522589011e080f8360b2054e08353134dcfe834c5797a796c40b64e50b0f13ba253e505f0f25a62ea7b8c266f51015, 0xe9fd3ba307859aaf64d0150000681403804403005040010019f980b727624f5acd053d01222c1f4a0a819f2e02b99751e77c4dce3a79d48bfd18a215b4f61e3b1a5543cc4b319b79b83b4b4b069482191c182b9f1b771094, 0x5b47f69302a0005266c6cf2fdafa508290000680601fc4b6241481f0000680500b002031c7984d320187dcda45a1e15e96b9346b8a08290000680a80a01802dc7984d3252c7c81f0000680600b309a6405006ccb9df13738, 0x45292d240730f000c132cd57bc284a4a1457cbb31963052a27ae6c505461cd30dfa812f315ada4775880f8000340e01400a01802cc2015002e3c0301f497a652407859a09a50963cc60a4b007357a8ac86003e14022604af, 0x1802cc26990140572d82603eab03c16b497284ca10c007c2b970a4d8a253cd00171e021f9cbc5b415434cc03fa61cd14201bf3ec4262b2a14a7e1f22e2bba4148000340881401501402c0080c71e6134c90c010019f981f, 0xd320576781fd7a005c798400c0a55eac10f08b6a99492fd8fa50829000068110380500300faac02a02cc2699218028040067e796c3c00304c5ac5270a12892f62ca1cc6650d602934d30257ada3fb498148000340e014006, 0x77890ad89d30660000d029e14fcc0600a59a02dc7e9901007f5e87845a0180ae5b58354cc26a2218ccdee59c5d618128e2dbe18ac00ecf293b127def7e0c073a01eb5589122e95beb91ac48bf794c658150000340280600b, 0xd89d70c20087e7c2999e2ddef9d9ee5f0e0d4dece4fbc56944f782a7740cccb4f753c9ca4961bc3e4bf0e271e6e6e84e0900540000d3f3e147bddd0604a38b6f862bdeeccc0600b308433d93f710427062701e2fb6f9383f, 0x7e669a53833993670cd30f10d73c1a0000340a0041fd01802cc210c5d2b686203fb62d85a9a705e54a0198000340881c01fd7a0280600b71fa6414acd0f08b403015cb6b06a9ea2e807ac862ac4891743895b003b3ca4e63, 0x29398f1f75ce5c0d371094d6e0d69bd9c0660cc0001a03faf40500c016e3f4c82959a1e11680602b96d60d53003b3ca4e63c7c611f9b2461f2dc1a8000340e01172ed440180501501802f4cacd0f196d60a4471e61086040, 0xcfcf678293d6b37ae07845b96ca4f40488b071f6638bb54cad871055cb819c4a9487f69bca7648c3cc3cb7dc43881480003407f5e80a01802dc7e99052b343c22d00c0572dac1aa7a8ba01eb218ab12245d0e256c00ecf, 0x9b08b43c2bd4b63c8860032c0054043f31282f65e52634c7f6578340000680600b3080a75f589055897b0e9901401a50858d36af4940780660031f6639420a80001a0500e01100c03eab35e81501402c00b8f309a6486008, 0x3e648ca177943a6d259280f000cc0f0a1286792cf2e30f2bc0f80003403005984053afac482a03faf40500171fa64860332fd36116803069c280f8000340881403801802cc20060536240569971faf81501fd7a0041997e, 0x3084300501fe8600f8572ec4601b52f5c0f05af12f61128af4792cd04c05400b8f080021f9992282650adeb143c2f6ae4ce53859cd362b73d1486f90f0520000d03802a03005984d324300500800cfcc14ebeec3896c482a, 0x440a40600bd326108600a03fd0c01f0ae5c2500307857ab3413623d4bd73534bc3054368a6cb04c0000d03805203005e993084300501fe8600f8572e12988c036a5eb8055c7bf394f500c38330000681402207003005e99, 0xb660d0000280340881c00c017a64c210c01407fa1803e15cb9f9e2300da97ae0782d789479001ec2020201fd04cb7cf365e8e4055c78df21fdb8f40bd359b321f9a7052250cd167bcb3853903b07f0680701dd000380001a, 0x2180280ff43007c2b9762300da97ae0782d7897b0abd1e5a980a80171e100043f33fa69c132da0aa2f56f9ac87e79b6665e3d037e3932421fdb80741783c0d1a081d137386fe29907e26ad8b80b896514eae0ac803800680, 0xd6a96186ea9a7bd9c02a3ae8327cb079fadfaf40400000673872a3a1b7e40030000340e0140060100280600b219a64c201fc47a97a1f5c0f000c7916be15894199fd01c09b318bd35800c000380500880d02901802f4c984, 0xc031ce1ca9635f761c4b5175eaac0183c8f147201c0024ea55cc65f9c799b0180000183839c3952c741ec3de8d01b687202c00038006018e70e54b08eba0f82849189868f220be824f808ebde7c050000340e001807, 0x6f2cd81b00004406814828c02dbca9635b28575b45bd06a0001493a06600001e3405200001838e837ac2800601407cb042802a09800003627cfd14b1803e000019ce47401805761c4a056a2ba2d7be7c0500001603803815, 0xe3b8444983307616da5dd908017400611c000eda583306a24f00952e3ad2b7f83f0807d02a8e40b216c000226d8164000286d0154003736e377820000053d581f800c000cc1a893c23c741b34adff77db903b001766f4b73, 0x60e0b066983a244000290060e0118f40f3d044096083a2100395a03f9a4430000060e0110281025807a74151203a4fd5b59a1f442000050a153cd5c0fa00014e351721e4000033d81e0000031f01c4000035a818000600, 0x3e24404eb5137ab4ad97761baa7b3faa1387ad5604a10c0000183839c8eba0fafc4bdbc4e0000060e00ff411252704d800007ad40fd8912491081c9aa1c6104900007000ec4e25ec3ad40f9ce1cb136369b3e8126849000, 0x10c000018380463d03cdc0e822184e0811485824f81510c0015f2bfe142900000339c3952c741b956e40ff40488b0448c6eeccc6004df089c65b5ae2d36668110ca1e00e4e2609c00000c118f40f27392c23ae8221ae55b9, 0xe002180000307007f5aa58474c34c2ea9ece2a3b315b2ee913d522e3d6ab0250a900000c1c01f1cbd064e44e4882a00001a006014049ce475afbb0e25b1224aa2eadd7aab13289c00000c1c7411e821af78302c00540fc28, 0x3f0a05f800c432605d8007409b09f8b617200315df0c5a3c713efededdf38aedb7bc2d80001a07000ce70e54b08eba0879b802180500900a2075a81f1382a756c9c151d01222c1366682373189437c0cb3933d78b600c4c, 0x19402402881139ad40f8a9d5b27054740488b04d99a01972840eb933d70062670017600310c871960000183805009ba08060145800ac9f5922fee500706029144acd1923280002250e9eaae0c900000c1c0060145800af41, 0xec389431c0a1b8000018380f2397a0c9ca26afae544e48836400003070614e70e5475d06f58505dde8bbd7611980001400361a960035eb01294b5aea9a8e3280001a07000c1307939c3952c23ae8221ae062b1737c05de2d, 0xbe0370000030703303c98539c397a08d9e158b6f862b1b837a4e761c4b941ff8391b20033b2477ef138236801bc000018380f2397a0c5bb73d874068193944d5fe831b8000018381981e4c28d9ec2373c08d900000ce70e5, 0xf3f14a4f8f21c40001c00305261472eb87ff8946e545c6a0e44626c1be0000183830a397a08cc0f23646e49c1bdc284a0df85091040c4e1b20001c5ca060af8bec9f1be0000183830a73872f61c4b941fff810c60e716e2b, 0x1d00001c00330a8eba0f79f4439c0001abd6014408796271387100003400c1c18561a3952c23ae823675c76d1bf27071244d7b7280385000bad754879ece37b852be93f5bcb00d900006801838eda61472a3ae8327122005, 0x70c34e70e54b1d04038300a00175aea9a7be08047071e50146f0000060880d028194615868e54b0364710e7b9401c568e8d6baa5a0f67a8f7312fa016816b06f3621b20000183830a3946e4c01bcf43852c41bc003405cb, 0xc0054b08e011264e9b93686cccd9bccaa2bad86de8cc00008801838e822258a8ca1b237bb33132ee9106e079bd6332140df194000018381bc615868e54b1d046e510851ae004bfff03ad75488cece9b3b78391b80000d003, 0xe01101a05000c0f8cc0f27391d6ad1ca963a0809bde2075a953125273a0244582c623744ebe06ccd062d942e4f6444c2ddc02dfc18cc2d8dc060c6dcd080c8176957dc4f78803c11ead04700000c110290517afab10d, 0x1ca8eba080900a2044e01f153ab64e7404891b8650000060681c02205073872a3ae8232805dca00e0c0280e800ae880300ef0527e1255b59a291448c90fae785c84700011c0300b0160000183803e7391d7417450a00580b, 0xe33da1ee86a001bdf8370ae021a3b26d77101a9f18ff4801a0006d1db0ccf6b3df0d4f54c83ed2e9c0c350000060e3a082617611f9770ac5a05af80ca00c0285f960b9401c180e802b27c5208408e0000181a0700983c9ce, 0x1b876bbdb1b20000d02207000c346f7e0cccee50501d0d06e63340616a9a20ad6816b1b2de108e2efb230c76e0f9deaf63f747a51bbc4545a8c2b02aa23300062907c0f8006f7e0cccf8106adb6635f50bb000ccf856db, 0x1980039403d07a001de6281bc7ec8103d07a0036c6d11b9bd5eebc1dba0f7703862aa0f4003957798a36c1fb71440b820de8f45c8b8b8edfc9046f00072a703716d81b84ff7aba34825c9c70de000eb9d213fdc0e8cb88dc, 0x3b23fdcdf0e1d9b808bbd8e627606e000c5716b976e178404be19d7dc63700001a0520e315dca1d0d06e6340b58602e6f0a667bdc0e676e0c1a0660d9e05e236df190d71fdf53cc70a556546e607bacc773f4760638cc4c6, 0x5422406f676e32769730fd79989f703d374637c774a827703dd508a37bad251eaf849b216a28f54d5d066000b94e6736b411be00315c5ae5de21e2715129e9f76727785c6c6f000c5716b97764e2404b708d9784371e8867, 0x950e8c481bd1ce7d91313bd6928f57bbf81fb216a2021151b6126bbd4ea3d530e01c0003946fc1ce0000d0280440e001f82b9414074341b98cd0185aa6882b5a05ac6cb78403847c56333970dce2a287c47177bcf8c09841, 0xa3c254ae6c8a21eab4c8ef0000681482807000c115f0c5bcbbc40a1e2be0ae50e8683731a05ac3000c028343b22cd2d534415ad96f0b3600f73423e761e3c64359da173bc1e6727c4ef79f1813e69c249f91c082a85d53ad, 0xd7aab3642d401a997b2a309394404a814001b65f70fa00045f7b6e01f2000665f0c5bc54700efe2fba47b91770ce2f968ef001cbbc4715e2fe9df1f27e363dc000380062538a8e868373003dca08e9b05cedbedcf3500c9c, 0x28003888fb1f6001d79757e8fa88b0fb0000a40d0220060e2f862d1f3cc713894e25728280e86837319a030b54d1056b40b58d96f098000f16bd3f64025ba47d2771d6404773d1dc0053768ff3ac9f8deb9bad128f5793b, 0x60a2e50e8683731a05ac3000c028343b22cd2d534415ad96f0b360f201ee68471997c316f2e1dfc4b708d91f389f988147409b33a93d1d6c31e93b87bef3981867b343fdeb69937a3ed98ca3f303eb64319b2c3d564d24, 0x340a401838e5d72874341b98d02d6180060141a1d9115b6a9b2b36b9a11f896e11b2fc04a0f9c4fba798ba04ee93c9e8cc6074e08718594e64e294af1b63bc0013f76fb8768bd2dbdb49ed39873a7e46600004406814838, 0x1bc000110280340a401838e5d72874341b98051620eff11dc1a05ac3000c028343b22cd2d534415ad96f0b360f211dd026c1722d89eedbedcf3793867402f74484401fcf6cc63b537b28fcc4a71f0230c9ecf8a440400028, 0x48e2e7783cce4f89de23de7c604f849db27e105d6ca84f8ea9d18903ec8989d9bd77f03f5a6af20222a36c328484f81e7481bc003a01dfb997350210100172874341b98051620ef1284078bfa71eef79f1f2777c37bd8f2c]
private def sub_c_0_8 : List Nat := [0xb58d96f0847e042ec35edb70afaa3fca82244ee07861947484b514e1b7e40700000440a00d02907000ee50e8029dc018050149e09a0dcc6816b0c0343b22cd2d534415ad96f0b3608fcb9620eff1037b3b0f1e321aced0e0, 0x7728280e86837319a030b54d1056b40b58d96f08470282906f70acec2e4340e01b3b5ddbaf6947484b522dae00500001a0440e0018dee159d85c868defc1ae68141d0b1d23b33b95dc018050148d06e6334b54d1056b40, 0x7453341e80079bc5781242deeef3b47062b0567c4171790fa8c70ef001c2b3b0b90d1bdf8362dbe0ccc6ced7619d901f3b77b6ef5f618d3f6fb46f3be50403caac8bdcc47470000d258900780f0018a5c48de00006811038, 0xa01481a04400c1c014cef996e50501d0d06e63340616a9a20ad6816b1b2de1300d0ee6f0a6678b77b81cced7c3830b90d03838106c1761af6df8870b1fde6155951b981e93bd663b88e3b01de6626344deda290b514e, 0x173b907bbb921e00001f2ef11c5713665cefd19a0847cec3c78c86b3b42e7783cce4f89def3e3027c25d693f3b6470fb1010832a1d1baa77e4084813b4086f607c5f8da2293c9ec161e58ea101001ca37d102001ca39a901, 0x60e393f88143728280e86837319a030b54d1056b40b58d96f09806877359b997823065cf8d006e37e45f6d4f561e4890506e0038c7141a03400072871445400620d2804408800e2a3df74f1770c45f96b8b1ee0004a72e, 0xb98cd0185aa6882b5a05ac6cb784c0343b9acdc23f15143e208089421fdbb93bdd1ef8add06fee53ba87f3cd7b619f96201318241daf0937a045ec91422a7d41b8df2c009258c1c1a00dc005739223c86f8000500a40d022, 0xd479df1373807bcb81bf121b2373708941f2f6f13f314e604a2d30c7402e5efbcedfbbe5e976e0ce35ddc3031fe0447db9a1f4809f84f849ec4b4cd38a8fe058c8110000a01481a0440f797014c4d9973bf46b9414074341, 0xebbae328f73ccbd3c7c746eeb2795e8df00000e3396a51e0341e8000067b07c4672d4a3c068370000e001e26ccb0ffba16a3140500001a05200c1c02808f72ae6807060140568e80f2d06e65aa6816b1b2b43300cdac8814, 0xcefd1b51d115a8b047f5122020008718598064a4f4521e43f800003ccb9df1301406fd181e90e16037cb51a0f243a13c03d001a8f329d43c5d8eb7ebe1d0000018b002989b32e77e8dd3fcb1d42c12786fabd2ef43c6f800, 0x232569a0368b7cdcd9b6ff6f3daf0b77b1be0001c78207a0001c003ccb9df1374606eb51608fe16037cb51a029de487427806e0000183802989b32e77e8c0dc1e94e1be4387f2bd4884079b90506e00001838028c4b13665, 0x695765b9b366f37a585b063902e0000380060881481a06fae091eb4f05aef67eaf9463e3c56ced998fb6278b8c50a257b134524b700152c02dbc6fc0280aec86f8000060a41460027424f08952e3a648bd8f8e5c6a844c4e, 0x1e4af7b676f2d43e2430e800000c1c746850c4f9fa298be37c00038007cb81bf82d71aef67923d6928f578f85a9e2a3163ecc7b336728f1be9232dca757a910ad97732554c5c328d904245c00005208b0071dc2224c9d0b8, 0x60dfc10dfd89837580e849036d16f4b0be3f8b52c82024523149c4f64955eac122a37c001052f71864e9c522a0000196a30a4066b178228000019855b8404000030700de51f771f11487f00007000c1bc28496c4d14e53, 0xe3aba0d9932180310279190000e00182908e0446febd06fe09240db45a3f8b518529c48d641018c5270bc19124bd01224d6107b100ec031d18d6dcf56d03a0cbb0f5391c748a800072231360e8000074cb76e17207400038, 0x1be4561424b627cfd14e531e4af47f16a30a680a7123590451d17788bc1bc92bf81d18d6dcf56d0212d64e837f24656747b173db864aac5198447f00007000cc2837851cfd89a2929c5aa2f0f804a49491b1234092f29abd, 0xbb36e8d2b6a6c76ec17800045a02e0363bbd6ff771200000a40d022c0054b00bb26de47800003070538c296af0509116a78850c4f9fc5e23a0001c0379464548c80007000fbb8f8ef4454000030700a41472e08e0441bf82, 0x18a61a8e40000a41436ed0190c538e4b537ddad120298d52ec8a7001a02e016f6e5bbaef1200000a41401a044dbb07e80c86da1bc03669a100725be6d87eae38e400006814828045a0321e0c6df83cc0120c6cd8817e38, 0x8ba13f62e6105edb9b40a7c1edbed28c1be799f775c0cd7779a3b55cd8094000290340a011680c872270536e6d183db78a7d19a2860dc06cd781a3e85cd9a1c5380003411eca0c1bb16f44c0dc1c8493960c10018a624924, 0x1a02e01202df7cf77355bbc30400680b67a30538000520e00182803408823811170464c283723a3e05812529c5a9d10df1fda03219231d1e51892c834182a1449f04a92d89f3f452af425bf88a247974328264ab0850c0, 0x50068110470220dfc172e17037c7f6bdd0182a44e432325a8c29a029c48d643a21d1e508e9251f02c012a4845a20c9541ad881d48f19dd07a1736451d0e0bf4536e6d029f46e0f6de306ca68fd21761b369169175db6025, 0xd5e3e17778af17b3072152c02da1b78fe8dd650aedbd182001221036274407f000006a3d6a6c854c9947200005200c1c028c860dc6f919d7aa7091b12182c66c52ac55bc7460800d32ca71de3dc7f693200c10000a41c003, 0xd020dfc16cf2463fb5a4a3d5e4647c6bb5dde2bc5ecc1c9800a96111264e81a9206851a741b736977857b124619dee0140512c480003df79c10492000c431cc9000007000c140220340a41bf82c863075c6bbd9e48f5a4a3, 0x7f03a3ab43e8f7a0ead8e80000e00191d24baf7c146125db30928000060e01482859053bc11012285e0c8a2937f0a3ab1c860a4b80000324a4b4000035904a80000329c4a40000330a49c000032d4498000380060a4140c1, 0x8e04412b33c5b7c3856761721a0906b82326141b91d1f02c06f8c1e3a495168e8850c4c740000060e014822051c740884706e09599e2dbe1c2b3b0b90d04835c11923a3e0a71852d4e89640df183a074022d4f127e072bd, 0x220001430527a0001c1bf2780006faac06e4648e92e24e1c45812924ce8b3b03d45a9e097932268c4fae2bd275b145e0bc0000a05e0bc0000892e93a00000d741340000e24f9320000e001c2825e0000193225c00001838, 0xf464f80000336648000003e964500000307084474000006a501b8000065581280008e0441b83d04bc2999e2dced7c05c8681824835c0df233af4931272524a88e92d0e22c07469917840630978d99de08a12f2780fc9e8f5, 0x2b457570570290000113442ba000113632b40000d60c2b2000a594c5c653ca8151364550000389685440001ac1e54000028e9453c00028684530000286dc52c000222564ac0002932a52800029c6a5200003836c50000003, 0xc53088b6800e281202400004415c2b800044b84b6000070fecb5800071ed8b5000050c64b3800007c74ce9640000a721954001c2b3b0b90d1bdd99871625afb4081baf82303294807e52b0a68327b6e895d9da63158aa159, 0xc4fcc4a4277949129e88e31ae5407180005035c6b800044608a40002f0c4808e25ec3afb85333def9d85c868290550b208c2ce0c4b516bb3b4c4230742d83d82bc517fc0bca5ae329e542e39b20905b4240000705b4b6800, 0x75b2a1d18e7020490b959da633a8c09cc2a0040000285ca6040072e2e45d0bf972001cbb3b6b72165d62b1482fe0001c4b32ea0001110b2160001131b2e8000113062e40007bee91f25b40072e5f5c546c8dc1f20484a07a, 0xc4a3a094c6725c49dd113e2404aac4ebe13a1cc8a037e8d18cfe1e241450089ce3465a992d978aae910240100200000862b4d81e89e96707e0400072e6251687196dcec364ed6e7f101af8be2775276f93bde7c61709fbaa, 0x2d81306c86f09a0bef42e309a0038a04d09a000111e91ce0001c3f81c600023914023af9895574652753c72e0912f2ae59d2905d3710942fe2e4260bd1220fc24000050a145e8000500e05e84800011c12b12023a67d6f61, 0x13a11c128370e63a08a1272524a89013e74519c3892e0209e144ce3aafd0366232a1e4d64e903091c2999e761724e8340bd07f1444616712209c71d9da061320406e2d839cb204d176c31db8c878e138f55e9beed6808000, 0xec211f85333c5bbdc0e0e0ced7c383701e041b05df880d7b6de63858fe556546e6277acc773b03301b8931298ce3200003894e1b800028686138000293001340001ab581200001ab5409c00011c4bd8589699f5bd1ac4ebe, 0xa702d8005cad000c2e6b370a0d06e634009013826dea143e239393d7ba198a00000710689e800e5c142e56806837319a03004e57456b40090d96f0e761b22e78af190d7c5ced3a9e4ef8f13f0975a3f6543a327649000625, 0x683731a004809a1419a03004e575b2de1191cb99b625ec211c3712624e4a6338712482db8aac4dc343ded9e10c84f45b00008e1b893f2e15b72b4034104f731a00486cb734b6ba04d82e45b76e281c4b708f9e6233075b03, 0x3b02d80002263e600000225cc5700068008e2504a8f721e64f15f6e198570931299c7ea8ef10f001cb9b2b36b13af823f121b3b847c8947b664d7c2e0198ee0a0120353338b6800006680a00000712bc66000b9a2b6e5680, 0x38817000050b95a01a0dcc6680c01395d15ad0024365bc37359b84e09b7abd6d89d7c27712847191cb85b16de2a287c410fcec3c4927190d676b783a9e4f89def3e3e12eb48e13f3b65713e40f746eaace88a2045e8c0538, 0x1b4322431260200001c44d19000340625ec3cb82e7121b2373708f9e623fce13dbc4e93d7c0da7e0ee22f8fa4583edf305c001cbb40625ec3c57c43cddb7ec5366f0e4fcc87ba2a7c7db9e61da1fb89c2e3a32389f08145f, 0x29de8fd30b600004712f61625a67d6f4602172ae68300a02b74033768373013b406685742404d09cd96f5336bc22d90085ce14ccf16ef70383833b719db77c383701e042efc40b979890a3fb8545493caaca8761b989d998, 0x8fe93dc2bb02ab2a0cc0efdcc4ec810da1900f2431260780001c10220400394427204002c4ebe16c1cd25a48627cfd148fad7aab1940fbd27d94900fa00000d328fb00000d848fa0000e001814625a8f9c6992add9d08985, 0x1c03fd867645ed9975eaac77a3ecfdd40eca2c06f17b37a03c6d00f0000e22a8da000142e56806837319a03004e57456b40090d96f0dcd66e13826dea403c2b3b0b94541a37bf06c5b7c00e333143c08360bbf11b6de606b, 0x4021202684e6cb7a99b05cccbaf5560fba81d942f17b0ea4a41e4f20c670a8562b8b403c0003883a0f00070acec2e434333020046c4f61d7c11ee55cd06014056e80460d06e6027680cd10095d09013427365bc20f06cbb7, 0x71dd09200020443c4e91c00000f5490f00000d86902000498939299c03bc00665d7aab07dd372f15006d9c545b3eca485c1bc00001a0d0b800008011b138975f0471f572ae68300a02b407e80460cdc3cf2e68373013b40, 0x6004712f6108fafac481001e37ba343f1de3339c6a32da1e0228b093de5b499d4148570b487d1922e7b716d00172b40050061cba1fce029c558061e21485727d97971e5b4000285925700000354c5580000351e53800003, 0x2003c6f74687e3bc6611c2485b6e55cd06014056f0a667bdf40337cedc19a08b9b9809c343406685742404d09cd96f50e066d78450f020d82efc46db798f763fa7370b0ee540612762c0bd00f0000e22917a00172b40050, 0xa2a9b41f8e0aae58d3df6393a3c95e8f83a8490700000511ec9200005008aad8f8000e551c8e0000417d007b0001b3b186c00000c1c07b0d800001b1210e644009ec1f0b52397a00c20001134702000008e25ec3af823d89, 0x8b6600003124da3b5779676665b400011d7dd8407807d461b0238146241ecea160c4a187000331278478ed154da0fcaa34ad000d87062b1737c1cf62d2da3800016d3a8a30b6800d4755cb1f6393a7515e95c1925b4006a3, 0x8fa8c0a0611c05b41fb4a3000d81b0001c003c03811d7dd875186c08e0518907b3a89e0b06250c3800198351278478eb4abb2dcd9b2f0301c29f02cf5142f52a9782ed5f8c0000ec3af977ace93a500c049e0e260000038, 0x30c380bdd40a22c48c38000530f8c300007000fc0985000380bd960237447a3b123006063098200000f6718100000cc0180000a3d3debdd96c36c018000000c8d91b0003324e9401c000007e0006624f08807e3a04712f61, 0xd0062a31924172e7864a8c06a0013c12424800312f8cecafc89498a001897b09af310ccc6608c24c624c4000006628c480007000fbb188001af803f610d860b0003306a24f08f1d30ebbf852f159e7d2f4eff30e0001a985, 0x3c4af7838f80bfda8c389124c49c9498631262a339246241c45c84573d55d460450000e35a1870000d807e001260cc2ddd96e6cdb0883b697c74206010217a81a807023897b0ebe08e1b0c10f257a61f838f8ed4620aa185, 0x2584eee898d6b24b00072882c634000e32d6478c6000070a8cc5800c7c17cc3a7824c49c94c720e3448bc5519add002f80001e01c1aa4bc7c8c81b6001260cc2ddd96e6cdb0883b697c74206010217a808e25ec3af8238f2, 0x2883309492624e92c8a6be312c48c59789ac9e01de11c00d2f8e89306616eec8402ec4a800e9b2a5804a6373bc2d9d9b010bd4db5bf46d0e35c1782f8b3b5c4c618a2584b0002f862452fb0ebe0c815047f7cb3f241ae0b5, 0xe3ca12c0001142380f00e0d81aa4b229800498330b7765b9b36c020ec085ea023897b0ebe0be510fe0cc24c49c9492a312c48c59789ac9e096244a1e1c646f8c27a5ac8f03500003c03847023d871283606a1142f9fc, 0x82a4ec0002814628c0000321c43800746d7a8b4e28db8e41709488306c46822800071cdc1b00001f800498330b7765b9b36c020ec085ea00e04712f6108e0d8228352364606612624e4a495189e4a1c633f8c1c64b08f035, 0x2ee913d503500000e7818a00000fb883500000d0d0110000680280500011c08f61c4a03f0071d00f847008930660eda58100b7766f50406e6cd81a8db38a8b7a31d4d7a1148712d106171f978c80c478518a527603c00028, 0x944301a80001e0142398fa6e5dcc9800071e84c800001e01423878253d4712f610e60d4c795b2ef17e87a4406a00094deb0f22040298d89c910c7800007d40c680001e014398470f04a7a8809b13af88791c06a1b8c515b, 0xf31b4a0f40d984d6271203ce1622625b8ca95351037d33500c9b0a6669b0ca99732e0001420332e000142df32a0000d7c132600312f61627cfe3699000003c04d89d7c014238782520441ae65d7aab07d9903268a7ae0e2, 0x6a0000780501211c81cf2a6e504cc99c00000f30199000558a7589d7cc4b4cd573300000780506a64004d89d7c11f32ebd5583eccb903a6ec4b4cfad32e0002380f00b9941a990229af75f009b12ab07de25ec37ac40954, 0xd7d7ac4080508f8fb31ecc30242711ea54a9d70ee24420743ccf0000e24380780508ec4b65cf2e7fd028799c0001c48700f00a11d2210362743ccb80001e026c4e25ec3af80283532065e3392629c5587d9983391b464141, 0xa4c3e0cad53666c28d200001e014399970124bb12f61bd6204d1f403b917ca695b89868c0019701e0249707121d7ac4080508f43cbbc4c936480d1800d7daf4d09b13440001429c342000142523400000780925c1c487589, 0x500b4168000060640c800051988d3800044698d3000c5603ef59a032e0249707125b62712f61102550028473441ccd1a5434917ca0f40ea3268901a500003c0287301362712ebebd6204aa5ef08e56d3dd57d323bc376a3, 0x21d62712f61d7c1e440805bde11cd29565585a711ce0f5e1ccd1c9a949a6418f4013b4f510c5f2281b919196cbf82ae06712a6698b76e22df6fc9b12bcf2ca8ad1a76a4565bb5f1296d55a52560337de4989e05a41816800, 0x102552f782dbe071b1699e35e3d0120b973c6940000f0124b89690eb13897b0ebebd6204aa0058c7af556461362604d0fadc569b34cdf09f78b43a1af33c0031299c01f7af1582d1e80b40019ec5603ef59a032e0249712d, 0x1726843f0731df453a8ea3d621b8d70000501f83f00001f7ac40954be18b4ca86334b894ce07121c026c4f61d7c014239aa17a08f2a1e3a2464eced56d32398d70000063987300001f7bc5cee273c090b116b35400007deb, 0x3473807330a2ad55cd90000124b896d89bd6204aa2ac3446880007121c03ef7deb08fc1c3a512360000d2e253381c48700f013627b0ebebd6204aa005bde11ef862de5c18cca9ae33c78e891930eb674b5e992fa39b71556, 0x36755d1914e4f74f7d7c5fd4a1bb6647924050e2b057000026c4e25d7d7ac3c88100b7bcab169c460c7d785872d02f2f846c157033895315e5b9bb16f34f9e4d9800c57894ce07121c03c04d89ec3afaf58812a80141c88c, 0xcecf33938fdc4fb81cb9db3ecea9df9462d7c1c3ad121b8000a2946bdc518001aec5716b851a536003cd17613645af2a0570ae000d900f3266c315e2533865c0492e25b627b0ebe00b7ac23873346c284ed9d2291087b057, 0x18a40c018001b41c6b840ce063900180019d807deb2aa517735eedd64009f9e533ee8dde116db6f307f8ee1dc0037bf06e2e0f81f00035d8acd287121dd8407deb102552f7847e5c18c6e45ae2fc547bf88e321adf19da, 0x102550d805717701a7d88c0ae000d762b1b81a01f1a56666c03890e01e026c4f61d7d7ac40954bde11e890f80305ac46540d47ce033d26176000141b70ce0037bf06e159db158686663b869bb972eefb731122b02ec0c018, 0xdd194699dcd47ce0b4e93d325f06e000007e746980001e01423871ea265c04d89c4bd875f5eb10255199a6c32a68839c5f2b61bb51f380cf4985d80001f7ac4095435d8ac2bb331b8678d78230ae000d290ec4bd8407deb, 0x1f7ac40954012438968710ae170948111b98ac5cdf0dc58b4319aa1dd18e30ebd0ae002f862d01f7bef584738c78e8949e2fa3b8000bb01e01423871ea265c0492e25a43ac4e25ec3afaf588134516839c5fc5a56d3ddf0, 0x1e0275f62500a0d438f611cd624ce55730865c9710ebd6204238bbea33c8bbc4c6153ec7ed4005a7181680001e0275f62500a0d438f611cd626ab98425d7ac4095425a6c732f380ce440151a48ca2f505e2b1fa00312f61, 0xd4619c6e5261726577101c05a00001eb21760031280f00a0d438f611cc0249712d05a17008c6505a0031280f00a0d438f611cc65c0492e21d6275f5eb10211cce5573080b4a012a1de33e261a2c569b1854fba8071816800, 0x3c0482dd32c4af58812a98ad365f02cf8b4780cf00003c0282d6240274cfad0e76275f09d06a65c38e25ec211fa886e8be56c5d80006a43807809b138975f5eb1025500284705a55956169c462ec398ef9c00a837011, 0x624026c4ebed32277d68732286601a99725c4b712deb1025a46744ce8138c678317fa3f5108cf0017ac409540f37bccb5c02a65b8b7dbf1b8ca8ad3522b37c6eb94b0aad28a8019bee1644f5c77943f40066db816fdc00dc, 0xae0b589699330277d68732282ec9492a19e482265574649ec84ea54a844a4ef0707818c4633305a00002f61c4b17f66009b13afaf58812a97bcd5ee21ff1e62b48228657e731120000888f8ff00003c028bb2544a42382d, 0x22400007805302c48c06cb2040b4048470e22efa8e65c4d3c8678111a644800003d8033c00003f0c2ec0000f00bb2c8131208e49894f78a6f997130ef0ae00001b9206a00007deb10255002def01211f5f58906a4b497197, 0xdf176e002ea423e2671a6dc4250a36b72aa0001c4a928c001c808e11c0009ebf618a47c0003893815c0002d01e014048476245f8816cb06a15c891412b7d3994517a6e45925ca106a00001ec822c00007deb0f22048944e, 0xbde02423f929adb162e82ea4210c7c03c99d674ac167dc4ccf970942e81bf5b9462aa0001119a2b00009382d1761c49680f00a4a82bac1e817ac4095489847c9494024c1e6f780908e23062b334d8ff7970fd11de4a6b6c5, 0xbd611c1752159dc2b3b0b90623f5fe95f00049c168bb0e24b40780525415d60deb1025522611f2817bc239554f755c175211f1674b3a6c0623f5fe9550005549382d1761c40780525415d60f40bd6204aa44c23e4a4a0126, 0x6679d9678461182e73ce0ab81108189a7ce2ff5bb0af2aa000078055820b6f58812a802423a7b2be66f1f07ea435bcd02541e951d361672be000078093378faf58812a97bc7c2cee14ccf3b16717362a8a07e0fc0001680f, 0x3b700a996e2df6fc6e32a2b4d48acdd7296154a80190b371de57121b23e79882012989def9b9619b80090eb1d6000078052540b42bf40bd6204aa44c23e500939260f37bc0484725a1c45d9553d657e2e82ea4210d6770a, 0x1e80001680fbd6204aa00501211c9312725513075ea3c4dce0768ef1f2554c99676669b16756fa243d075800a2ab068749a2ee55400003ece3e40000fbd62040292a8984a49302d2a81e6f785723fd00aac5e8dd7c316f2e, 0x1d60b407deb1025503c80501211f51e77c4dce0338ed1f2554c9f513d717cada7b1e913a2649b25a5a8af967ab36706984359c2bb3185cc5b3eef82760d03f41f41b0300600000f0127ad99a6ce003f4a395f0000e001f6d, 0x58356671909899ae36296aeb80ba9084359dc2999e7659e118460b9cf382ae044206269f388ae6ec2bc0c0000079845700007000fb78680000b40780501211c7581807c1b83886022c504c514e2ad55c0c00007128c1f000, 0x34010c00022f943ac0002840a2b80000f00a0b423e650123e41f12ad26b05566bdbd6204aa5efb1551cd09a01734877139e1f05cc2180005a03ef58812a81e402def01211c0c24be9fcfd14b281f20f83412624e5009492a, 0xa2f1335c07e2d5484af9a04a859ea381800000fa91800000b40780508e18160d1e2e600007809030ab33282dbd6204aa005bde11d25f3f453d71941eb1f20df4983e58249ca051708659d99a6ce5c6845755c1d63e25b521, 0xbdf4dcbbc4e89815c9311fe8117a375f0c5a076e01532dc5bedf8dc654569a9159bae52c2a950032166e3bcae24080393df0400001680fbd6204aa00501211c0c665d7aab021973aae66c8b1ebc7c6036603ea3d1749392a, 0x1760000780921fa6416defbd7670298e90fc0001c4c90a6000018530860000780903043f4c82dbd61e44080508f45c5d8780c04581024be7e8a59445e212498ca44e0400001684701e0274c90fa2e1e05ddeb1025503c805, 0xc4dd38778cf190538ab12d08617008c6503000010677ccb898078050120634cf4e1de10fa045f5823203892dbd6206261540cfce3a7ea321f7be7907e1f1498f5ace1765a999cfb1049d8a38fd086002f5f0b898c2967333, 0x8ce1f80000f0120d40c12ed4f7ac3c88100b138a095b0879971345f086000078050120d40c12ebd61e440c4e2b6507523932180b42383e0401807cc5e46455aab84300000c1c6af0400001680f00a0240c69921e08332e77, 0x26554cb1018001cb807deb1025503c81db800d0a996f2bdbb8295ee6719105001e1ee1ac0e80000a8a4048314430d07e9800000883f87f0000a10b15f00010c9492601e0241a81825da9c168058db19fa079a19e00332e26, 0x713001a0002b61280f00005a03ef58812a81e402def01211c1a818218e4f526a725ce582192624e5009492a0fc33f06ec58bd1b914a7bbe057cb99e7aaf8b68182ee5c64c3fd402ce5d13618003b0007590b99db8bb70f8, 0xb7e3719515a6a4566eb94b0aa5400c859b8ef2824bb70fe3662370ae0010c0000f0120140c1842d25340f02d2417ac3c88189c1c41a2c122411fa892e8ba9eccd85c07dce0aa0ed3278988762b4d82e4b3ee29f63b81a800, 0x25c0d4219dcbe18b41683458244a2ea7b3361701f7382a83b4c9e2621d6727d9e309400007805012060c216929a07823920bd61e440c4e0e3d441683ecee4b8aa16a2240d16089de703b433c5d35b7bccb0fdb8054cb716f, 0xbde024238183085a4a692003c44a2712d0e24b81f751069d722ef380ce3b560a7b3262741a8433b97c316f2e0fe128ba01d80305c759489242505e85aaa6afc0c00001e01423809030482f5879102610b494d03d13838f51, 0x70bb80e80007000c9181800003c0480505a0612210362607688199e9c03c0000f00a0612202d012c4b4c81d0c04586001d00003c0281862640d2202d01211e8f738333438ad9ebee4078ab01d0000b407deb1025503c805, 0x559e6a884f2eb9b142380045754bb122908611c000034c410c0024a181b2c1a80001e1c43c600013c74a9007c2224c1983b0b6d2c5fdd9028101b981807bb3f2d81d2997846617b1d550383c05ef7e5c458627be0b400003, 0x1c43c22df20524a704700000d0f84300018038878ccba8f3be2610a1fba378529c558061e20180003003521843c2183500011c819771361682b84308600038878e7e8a62f1260943882d00007000c8884a0001e023e65, 0x9f751b624792162e9825968e88d981a269fa3418601217400011130174000140ba172000300710f0611c78430033ef136c4d9e11ea00620fc22c053a2942a24b19408ca5eb5d84700000f5a88b00000d2c07e00000d1d062, 0xf0e8bc8132a803e02f176b2c33c0000f06a0176783d08e142e56806837319a03004e57456b40090d96f0b3609b7359b84ebd4180388780c41f845806014e887ce93109e3d44932d4453715c051f149864a60173c59cf179, 0xa180388780180f767847219a9353f85d882e9d10cf2f41f89069308e0009306229c61cbd1492f62e80003500a11c28030b941803c03dd9e2e86792629c558c3d57d45187624fb0bc5ecbb0cc1ea11c00005d9e14018071, 0x22c0b4300710f049c7211c06b7ac028810f3d012244e8bc56c1a80024e0b43887803a0f767dca060143c8462d00290c380806a0001691606a0b4000600e21e01a80508e4089390f1c84701eecf8c461c3f08b1f20d400035, 0x1031baf862d89c480aa03522c1829becb08e433526a70e4e5a36d40d8a57cc9d0319e002ab82e0e400007f2ebd6204aa079bdf1308f86fb8054cb75bf1b85bcad32a2b2d48a5855bae5400c859b8ef2bcbf120e4f7c23800, 0x148341185370bc5267dec4094000660ea1a00001a82d0e21e06781dd9ee8ae50300a1e409968014833c0003522c0b4300710f17ac028810f3d01226ac8bd13914a7b2804806787e117284678000e20b402f404897ac3c878, 0x2ecc28e401d0000b4388350959971300c1df7ac028810f2913a744e06a0001a91605a1803887819e498311560957ac028810f3d012244e32856cbbb28a6f3c925ec5943354c204a0005383112607bb3c25187b940c028680, 0x5b19f5eaac1f7e15d11c502a3301680003bd848a807c4a1c43c0621c9e14a21c51980b4000600e21e016835c000278e807c2224c1983b0b6d2d220bf57b7640a04003bb3c0c14e06c61c686bb17092041b330dc604bbd53, 0xd7aab081ecb8db55fa010c0b113023a546675018503500007712f610e21e01692624e3bfc2ba238a0040ad407e417ae50070614de792ac3858ad150350a00b40062b0f25d8841a1afc0d40001dc4bd84300710f045403916, 0x180000ee2505b99477871bd6024028810f3d38ccc4e03a00001f4106a0000ee250c01c43c02d0120144e1163200d4371412efac69bebd5583ec1680003a0b44e0050e21e0c811401245af5881c4bd84301271de48095537, 0xa02b4792cde0e3e3400a4e701e4ea17a682a243e90e25a4bae60271938ada071673d7c024179c5ad967db360b80440ec6529c0b6acd2635e2e70a47925605000003d7e0b4000226d40740006005a0d40e81400e4588e00c, 0xc562f4428000280279c005c4d9947780c05ab0751deb10255033d26cefd38cc8c825c4b47a0e60b804469c65ab25a4cae93898ccf1697cbe18ac2500000783816800c4d99477835cefa8c06085e8c053cb49e10172803830, 0x1a62e3a7f38bde14ece0e90a600001ecd1700000a009cef89b328ef00bd38cc8c825c4b47a5eb1025503380c05ab041af511cdd3f9c5efd474987c04a9c13c8ab6cb13a612260850a76707484a0006c4cab33c5ac2af8553, 0xcca3bc0a005e9c024cc8c80183d025589ab2398f58d30b84b896835ea2442f58812a80b4c244c2d414d670bb6673ec4127628e3f4298000280273be26cca3bc02f4e332320975eb102612260f406a033a884ab13564731eb, 0x103ce3a70e605bd44aa199582440338c81e84b8255893d756469e630b860429d473276727d8f8940208ee5f03c78b40a000bd69daf7f070127ac9712d1025503c8052d4b38cb0fde157033b0f3256fe5b21431040033be26, 0xd7dd8712faded3d1841000014038b005300003c56dcad00d0413dcc680121b2b3606001f128142f05ecbb00e1ea0b4661272523be792ac53a70abf62b454128000030702f81680001999751e77c4c0d477814bd6026f7805, 0x2643e0522cdb2c33c000140182fc0c03e0300000a761c4a1285f8bb17c1b989a481e9d942500017e498c48be0000e001f8017600312f61d7d72803d8909414c5c23038bd106f04a000052a0082170000939020280301f187, 0x5f5ca5e68150000e2630ea00000c868e900000ce70e50000500612625248080cfb45aa2712ec4d8b5006cd590fda4f5ee668ca39000003abc364000031ca34c0001800e050065171043400017b2f00500c5ca061a00bb0f5]
private def sub_c_0_9 : List Nat := [0x3172803830d0033c680d300d44c522cd06849c72015d4e1280000f1e4050060621ca3a40300a74572ae683015a054bd68066fc1c7c0a4ab2481a092c0ae2125e5cc04e80715b40be01231684d09cd94d4dea66c3a95d83a, 0xd002901a761c4a3227d8d325a172a01280b80000a00c17f45c7d06e1dc0038e87900a2062616929a483ae44e0dc34c75800e3a1e40a00cb12b35c9d1700a204540fe241130750000283f881b131240b4680000280302503d, 0x1d5c740a05c1b20147f10362624a9b85c000050061e21c83bae5030d002901a6259f6394c6d40460364000eae3a050060eb3c4170931292404067da2d513897626c5a80366ac87ed27af7334650b8000f10140183bae5030, 0x1c740a00c1d4173526a725c364f1015a2f5035f625e883906f23002a0000199d1c8000065ef00a3e06c8620fc3944d8921acb04906931b20001c0d61ac0000281401945ea06bec4a6829324b05a63e8d1038dbd006c800, 0x1b2248791e21c40f8c3f61c4beb6318150001f8458e9a7b72818034d0029071000e3a050028eb1c43f8370921240009390e204e4f526a772c3d06c8051c491081d0e1b20000a0f23c45e85d1603591882e0d900000f5805c, 0x2a0038e814018054040051a03adc9ea4d4e4b87a0c8b3850094920d7d89636858e800200071d0280300459cd7dd8712d891c820aa01c5e888c06f0080001887280e744208000821d201804008001c740a00c02a40887127, 0x2f633f1280e1c80b7406811f48c1a0e8315a332e60272ec49c948ef6813c956048384d9715b36454a76bf008001c740a00c00a34075b93d49a9c970f419050090015a2e1f84dca1582160000c82404a4a06bec4a16236f40, 0x343b08f4c4a050931291dfeb76582def0208000140180200700800145c1f12701c0002500501234040def0101e40a00c0fc22c5481f1942a04ddf0240b07a062dd26b38f5b93b3811cbb07a01000007814e3a0202c178, 0x1f68c3b28a80000505d8bfc4bafac48fa1bc24800014e8d0fc66082001897b0ebe01802402d892825dc736b15580787d8119e412800014018128048051a00235f7611396244106eea232039a4b452ca0972acd27d70a6808, 0x8a49c9492a1df7280383015ba02c4aac1bcd05185cc04e2e1a01782ec12279365384cdb15a9d4555f854000c4bd840a08200e5dcc90cc1501169b90e08a00001838ef22a000761c4a20b5f5891242a2e5082001af5560de, 0xd89b1444d59b31af54e89518e120006c5d8840893889a2a2a0bd614ccc42f5395f8f2224000282842a0005f0c5a0300a00e1cb3efb5f151aa22a8cd01e58228000080942a05f8531701280001ab462e00000f01012b12ebe, 0x900147f08901000001f661120000780c028128070e51a61f8310080f20f76781800c02ae55cd00e0c056960513e3f4033711633c9903c80ad047c0a459b73013884192d019a15dc57c59cf04809a139b2dea66d7840e88a, 0x21e611c78432655667dacdd7bb1232e66d77284bd14001c0000601401c3946987e0c40203c80900a2046508b21843cc20fe03e552f86ad89847e27057c5a50160f2e94202d67086b816702330a394120000140180202500e, 0x21e4300709c00b8940a15b2efac69bcf2558c4c08c5d022000076250100500600100e2fc5f08008a920370010000200080ec4a14c4110f71e4a67d8010000200a00c01c1883f0d31ca1201eecf030018050072c0a244590c, 0xb03403704389c1cd14d401986895630a2fb8ae2eb33dc482f9706320e1d603011000680008812a803b1280cec201473008012610865891397bf5f0790281606806e4a913839a4ba4c4b5564a11f0214bf04300002000809, 0x1d894088ef558014950d00b050040954019d847300830843c865891397bf5f014a80c2999f2e32a18c3ad7499c0f0d0958c57b88839af417d7016847018000008812a80200490f2180384e005bdf897b0879028033a8811, 0xe3d600e0000058900c0000075c008000006f585003024b0071dc2224c1983b0b6d2eec8400020000a00801dafbb0e250020240289cb12430c20112804a8778581a00312a01594268925e2b05b7c023e2d00200000809, 0x8c4aca345629004400001011cb8ba03f2ce141227400ba658570882160540000c0020202efad5581413da44e800981fdebc566589e1a115c306c5333e5c42cba08802800013050bd61d44bf2ed01c2999e2d02d7c060811, 0x3000014022d1405400003214050000080180042e850bd69206d8260dc4a4937900e249ce2a2d2025e287ac12404b7a04d64f620fa182a3d664762744f5a4b9d103f229144070110297c03d62d2cfcb8ba5d602a72b3b6b7, 0xd0e057476900317a4168d10537a00880001fc54210297bc0a40000ff2fc4816bdf05a0038887705a0000080f118ccf97075702062f47150840a5ef018001c503b0290000a40c018001b476c0d21a98dc0c6390300031d613, 0x2e42500c000010006f585de86098282482288b4e28db07e1b893127252407c83a22f064496871a1f14560f4048803a6b27b107b13a212025c0a8f58111c65a9fb08c07205199e2b395a073772e0f47543a974d0b9b2eb235, 0x2d1c577060f758385b760c05a0000080c0bba641febd558686c502a0000040605dd320ff5f195b3a0a4000080180079705dd32142f582604a3a0950112680dc94927744480a003f2f1de097ebec4beb4cac6799d67497148, 0x224d01b83f27c5022880e2400a41e8df23a4c897cd9d7aab0152bd09892d89f3f4522f2abd8ae46ca1c384f04351c5c9f080f2f09582dbad77f0ee27b741000e9502b252c168000444c4200000340b416800e5d824ed117, 0xba140135eb04a3a09014007faf8cacce0860000400c003cb816974bd61401305d04a3a094927745a64950112680dc1f93e2811440712023a4c89704c2fe1000000101003c066760317ac280260ba0947412924ee8b4c92a, 0x27c5022880e2e85202183d1be47497cd9d7aab0d092eeb8092496c58ec42c200000100040672ebd61401305d04a3a094927745a64950112680dc1f93e28114407676d6e0b4ba040f5a18c3984327a520a317512e0b400001, 0xda410c4c5e8086000112870860000080f0100339705dbd6098280251d04a808934d320fc4a1ca1f9b495e715f10eef749570800a86febe32b6742000001800404018e5d7ac280260ba0947412924ee8b4c92a0224d01b83f, 0x6e0fc9f1408a203b9701805a100b388c8b40a71583d1be4749912f9b3af55607125caf525b13e7e8a7bc75caaf62871b283c21bf62b8709e086a396405e2e42ac07086115cf5652560600002253c1140000f5f371c95b9e, 0x2540449a037241c2b5f59d1ed1583896c1181cc9eef7e0c49dd113e8a203823097d5496e87935aae3808186f4f738e416cc2cd40cac8e70aaeeaf46d2599c0410800002020065eb0a00982e8251d04a493ba2d324a808934, 0xd7d674b62f90438974016405e52ca802d0ab22705691cd99cb42de8ce9a1da41a702b7833ce8dd20100000226cc0b4000225ce0a4000080020300785dbd61401302507e06199967c5b7c31582a1d04a46fe258ce4b8a0699, 0x5437f5f6250e76763393d2d81c57c821d005901794b2a00a416840098040705714658f94499b01c000060080020fc0c3331181402e826bd60947412a2cf8b6f862b05437c3993d25249dd16990224d01b93e2811440770a, 0x6820a4000224b4098000226de08400035bde0c01d8b603000007079022002f585004c174070b601c0000080f010032f58260ba140128e824e4f894ba22545034c83f0224d01bc5101c06385333c5bbdcb388cbe1c1b15971, 0xd7c1ec365113a81d43a023048fa0178000ce9b61b03f001a02e5dc5e9e19d36c36060000070112965401682a2980d41791e12c25c5b153b8e0640bbca1320bc0001a05e0bc005ca1436b04f82f0000a3d582a00172813e80, 0xc22d2c30f4f02175c1098530c4928ad9dc569b8bb31cbe1506a162d11a993974370fe10c0000106ba8e4e940603278388400000e28e8300000200600e29654010835c4da8f328a3e0e2941783068209fa783f2a82046ff46, 0x2cf17d99a44e5d43c250430000898a84a00000faa04800000dad84300003ba782606ba0040b4116c0c0199f408619d368450600001426f08a0000880801803800e26ccbd181a8dfd7da8c3d86c3a8580200f857acd8130b6, 0x1f21bc76967094ccc7e50f08c1300000e018023a7835c4da8f32e80103dc04d0dfe8daf83d86c3a85820d940328114228000060e3ba8450000300080805a0d7136a3ccbd3c181540ce9b422843013a64240f91da504ad977, 0x56a10c0002802a054005ebbded09a5dee02a000070112965401682a0420a7a782605e10c229542a69b42660a91371f38e847959cf4381514e5bc505a9b90010020000220300080f2a65501aea3683990b7f97da5845d5e99, 0xbae0138ef38d322da9e88102b7b80b954b67bb8338ed0996fcc9967638ccf9704a0fe10c5581200800007b33da4334090fceddba0806e722fb80911360a0048007308241400000f667bbb8ac37de1ba009f32e32a36bed87, 0x2980130a055bb0d9c33821053d3c08026d46026f7017e71a65a6922a357dcf5b936b42df0bc460560c82801e271265d34952d00ac000285c810c000333e80480000c0220040714b2a008414f4f020098a6035d479941682a, 0x56d61c158000020300880e01fe5f693ab29654013004b76d06df812e718534c8ed0fe040a6055bb0d9eebb1c06a084148b6b83c4bb73da75842f74100dceb1c1582b0000440700101e45f707127b5c3021ed2edde5ca5950, 0x420a41a82b1021145b030e3a0ac0000e0220300080f2965400814c0098502add86cf75eddb410ce08414f4f04c0d6e0dbf025ce34c8b61db7b80b993638d36fbb5a2cf85d99f2e0561ff8ae6486fbc1ef6e8026c5b9928d, 0x1c0300080f29654010829e9e0401314c06ba8f32804c296ec33855bb0d9eeb82b147c1c4b832e3bce34c8b686d4f476dee02e298b3b1cde0ccf8a813ae4a340200001c28c1f8a50640000880e296540a6004c28156ec367, 0x53d3c22f1d23c0bc1961405e0000700c00203f8394b2a0084148102980d751e65e71a645b53d1037b80b95415815476dd82ced9d99dd7e2ac7378013ae4a34228000020335f6a34da5b68a8430000203c0718e40ac00011, 0x1803b4cea313b445670300000040601101052ca8021053d3c1ae26d4799404f1d1bfd1b5f0610f61b231960080af4158432a861417d0f05e0000714b2a05301361169604af0b67e3a0bc108290607841780002252ca8021, 0xd47d3f9c032d32275cb0439b811400003ebc10c00001019a64f594d2aa0c80000c0020381a8b61025539c6991da59d999760cfa8e9e8f9e9f994182c1065448938342b65deb17aa2ac7ac0f0300000387c2cea340c800001, 0x2a9ce34c8ed2ceccf971760cfa8e9e8f9cca558b4a8b56460ec3d6f29043b7109491a3cc1f80001800407738d320d4a80210522d8409541da59d99f2e0ff6a6fb867d474f7a783005c95822f0007f1188309e0600000080c, 0xb7f761b3dd76380c2fe5b367b7f41f845090e4c0200001c0040400cd47d3f9c032d320d45b0812a83b4b3b33e5c1fc33d3d1f389b3281e33313090034ea317d3dd8e32d0d8244190ac308240000180040700f0100d45b081, 0xe5d99cb76a3e9e0ca9e8f9c4d9942281e72666626120ea20d22fac1502a0017bdd7cde238902f00003333ac058d66c1780001c0300880106a52ca6150042098080290080bf9c69916c2040adee02e148aa6ee69ad142a8ed, 0x85641095009a13aecb6566da8ca9738d334f4ae8f906bd3c5b081be2552df8671dad07339762cec6ae05c8654ccda772ebea1299d82f2d20b8c1955a245216789405e0000600101c0200783516c204aa738d323b4b3b33, 0x900000700101802313665e8ccdb4cf3806ba8f838f23c4b37b546313ae58b06668082cc47d3e4e7504871272f412000001019a8f9c699a7a3e7329565135bc791e23a81140033e6b97441f8000356ac180000020440700c, 0xcccb60931402524802546737a6a49704c95d1590092ba1fb896201c0800001c4cc0980001c4cd0940000400e00203313665e8c084a804d09d765b2b36d47ce34cd3d2ba3e41a97663412288d1270e49fcb49e2c15be6c14e, 0x8a12076d4730b851318d727c103839e259bda87c0a48c6275cb07dab165b33404c56a902f0b3be1505c5890c5a6386c0040000040700c0100d49f33409a13aecde16b374713665e8da8f9c699a7a3e6895222f05ec2049e, 0xd33ce00c0041da59cba333e5c0c000018009803008330b60402cdea05e000008110100300700f06b89b51e65008548acf38d32084ae95009a13aecb6566c0bee55cd00a0c340746680cd19bd91bc20fefadd36b37dae8b7c, 0xce63d60d8b403a0000080e010010408bf04a3a093929254e88960961c64f5898270002b41382103a5419b36503a0030060106616c08059bd40600001101c0d40c00405e0c0aa14ad00206dd34116c074138040000300082f, 0xd33afac496cb3a0bc0000103a5504708ce5cccc138000180200200101da0340e6e102d0741e71031a640e8bf04e094470e8e5c49ca0129241c2999e2d27ce880b065be037c1e91d179af49292d25c406308c42f05d83a63e, 0x2b2d48a5dd72a0164228000100100882703b72ba024408c38e0192a0b80fa3707108600000804019a64aa5ca06a300300430d0ab0d0d8a080000021163d6e4c3451e559d701a800b942fc608300000040601d2a8cccb3f0a, 0x298120a804a2b2cd9b28450000040880e03a5539770a6678b40b167be00bc180ca0817bc21dc02a6114af6ee0a57b995010298120a804a2b2cd9b283000006be404a00008b378480000440701db8054ef7dbf1b85bcad32a, 0x32b6742400000203018174d3210421ebeb125b2ce84300000418041c565d00e84008610c0000fc57c284a7a78b5b48b8717f11c55c5bde78804f763c9082f09ec9d80820000880ebde074aa5c008a54caf6ee0a57b995010, 0xa0000008080605d34c82703b72871c032efb167505300000d230520000a0f40500000040400401c074aa0302e811421df0c5a1234c827b94459c983507c910931272524a8718eb0deb3bbc52139013000001019a675f589, 0x2010040450605d01381d2a972821df0c5a120260500c0b041f51e24c49c9492a627de07186f0860000080e0100300201d2a80c0ba0450877c316848d337286059de80910ae0500a414c37cead4bb168ac6d4641c439521, 0x862fc128e825249c0a0302e9a64aa7783904d097d9d05e654178000020300e8430280c0ba6992a80bc780450000040880c0080c0ba69904e076e50450861883f0e513822c5481f195ab6a393d06426c5c86fe813a821800, 0x3a0ec0c018000004040110080381381db940c0ba04317e09474127252e889604523a1c417840a3c8a52456326412c0e8000020102184507a076e50bf04a3a093929744b055e82f2f04c880a2d05e0000080e0080300edca, 0x3ab055e93245a922a99783225d8e401d0000600400401e0380080c00e0245f91924e474388b024c4a5d112d0778040860006616ef501266c37d5daaed7a4a8a06116fd47bcd3134901a4c6132075c1c47bf9b1e2d40e800, 0x35d68180000080201380900eaf40ee25d7c2fca211b30417c1780003000404007489d000ee25c000499b03bc020401985bbd40246d9c5e8de320340323c09c000080080300080e00e0245f83be3a4646f92624e4a75eba2, 0x16748acf2e2a475c5218300000600700800800407807e800245f82705e3309312924eaf52201dc4b1b438d122f13581812a160630a06be2a5804a603bc01845a5812bc2d9c080330b77a83308f16bba2b8cc87165c421800, 0xa240c1fc84304e000070750e9cb999843000060070080080040600f00fd00048bf04e0bc6612625249d5ea4403b89636871a245e26b0300765d8950b0319af8a960129980308b4b025785b3b360200cc2ddea04210c3208d, 0xa2519c3882f0000300200801c07712ebe00e0245f83bc23c745191e14bc1c2193b8594448a232c7c62e6c05f0460908c39e1fe486058240000100401dc4baf80380917e0efa024457a09c178cc1c049ca0129d371b4388b0, 0x72030c22800030004060040100bc1201dc4bafb0001266c0ef0081006616ef50070122fe16114317953c6746a2217c180000300100080804807712e00024cd81de010200cc2ddea00e0245f8db1e446c6612c24c49c94f8c, 0xc5bcb82284c266e7864ab105600205bf62166d77104c000044020180100300700101e0ef00810c000cc2ddea0603e00eebe013894179e205601c5f81266c093b578ce8c21cc4186b3ac730a6116962a822866887ba022800, 0x24e4a633d0f0e201c000040220600600e0100040782404e07712ebec000499b03bc020401985bbd401c048bfc23c74178303c5da87c02bf181cfa346331021cc395430b850c31262524ab4050fb3a492339033c21f315df0, 0x80ac05cb0c91097a99b5e1d8a5029b62b92c0fe6e41bbe0232e9e2d1f8d6458dd1e2a1094a81302400003801d32024000180020100460001201f0083307616c090bf0217a99b01dc4a09c1202b2f05ec9678c0e7d1866126, 0xe024061548db1bb626c52bf40c0e800009cfca0f400ae04c0000401c01c088080180240080f1161fa9e8e51a618b40681102d07418bf00c0281edcd15a0a6e6160512cdc1095d6684c8a87071e4b347c0a409a139b2c72, 0x280482f82c148842716c5e03b1b5c9f2e4f659c3fec42be4e47599b300048000090220040600800e0384587e1f34f4728d30c404ae515415207c0988cd5835819333136503972c14884240581d8dae4c4313901600004011, 0x1f0292cb012000024060070104a493625f5b19c05800018024038080080383f08ba7a02c09681103a0c0300a2c04b09970701400008808002010070070180244587e1f34f4728d30c5728aa0a917e07c09eac1ac3281909b, 0x10264caa08c66618c120c0a2b677a02322b955c395212acab03c4678ddb14afd0300a000020070221816083ea3c10093229196090000070020109739320a5e0bdb0124c4a7c800b23a4c8095ca03e00007009d01a0741976, 0x100380901c09340881d065e0bd9761ea4d0990120480000200700b728aa0200e20f89012a7ed13062824000020025ca02607c0e99320a0d88e8200000109482003e0000080e00802008807012031c9ea425ce580f805, 0xd7d6742a00b24050312fad103d189507305f4c4188c416585095bf50665401082d2b20a8a614fbb0544d402a0000380204d09c35e348303520cc0003896a0c0000072404a493926255de20c02f0000890382b0000a103027, 0x2f05efa3176086048660e0b3a5009480b465a6f1f6a67f21c6aba899cc82a818270578af7182ab9a2b414dcc66e084aeb342a013427365bd4cdaf083f5c174e91359ba22cc3308fdd00a80000801801c0481802203802589, 0x1002406007008038463330c60f8951202804980981f07237c340fd582ca271cd6d8a11e2ea4b05c42690ace05400000824054550460636660900000800801c0480c01c00407824b13eb4cc625d7c01740681102d0741905, 0x1c060040120381007107c482e512a89864c16d21340952a3a4b08e7201680001c0100480c00e044c9defcedadee512a240503970f859d675c3ac105a144bc8689797029b1a62a7a965b96e2de0b4000038b00b400001, 0x2524cb5f625f5a02c700714658f815557036a2715ce641409e8180500103aa8844054000008070080240702400b728aa08c66618c0f82021c4b43883e24c5009012a898315fe82a3940b4bc778a1e4bc231c8c145db38005, 0x1da0440e832f05ecbb0f52683300912624e4a4996bec4beb4058e00e28cb1f5575133990550304e0af15ee303691e87d514540900070a083cb80d8000180240700700809002e80d02204f0e832f65d87a93419804893127, 0xaae0ac0000c01201c125ca23491081b132ca0aa877aac47a953dc65aaee1c1200000f6241a82a00003804681103a0c8297b0865ac1380001201c0200100a092e515448840d8988c66618c2b8352b7ea80280000801c0480c, 0xbde3d015a4be7e1699453d72d51c100340d0100d012e24cab29b62bac68881e521d8a82f9717d80cbfb7102f1e60bc0003898a0bc0000c01201c15faaaa092cab2acc461cc7cd6205a000020070120313da292b615c676be, 0x2a80a81b82b05a5dcbc5ef3260bc8a18d0dc15f5513524c4835f625f5a02c2425b3cf26acece30e3c2ab19fe1f1b333b0f62749524ed038ac2f4a1ce60540000480c0220100380e010062e502a05a090029771c61b4bc193, 0x2c2f4f624e628a0cc0000800e0240700403172960f402585ac1e02f45256c7186e2524800e92e1d672023f0a0399d8230dd28c0700000e01801c04808340ca2a3a32c7c66d5602e8bf8941780000801c08809018038125ca, 0x680038c0700680000400701c0100c6e2b95d011495b22838c371262524800e92e1d60cc4a046d6e518198000220380380c01203c9712db949ed60954e158b77b846be1c1ae062b2a64ac7e96e15cff4b7dbf062ca89b19b, 0x7fadd85781c00001c0480cb95d01942c10680d80f1eb06555d1903200001c0415655921a2f90e0b9ab01b00001001c0700401e046e57401e838c371262524826b01d25c3ac23f0adee11b835c02e254cb75bf19a0d03586a, 0x441e741b42d03832dfb63048000020070100240601101c01413dca054b07a00242ec10c0e17b2fa0cd9402f8840c925d3da2a3e4105213d6e4c1f12deb85009012a5591322faced89c28542cf57f8af3ce0ab800c4d3e71, 0x1b7e40030000180240700400e0143f08ba7a070409782f6018992cd02401400009018044038051161fa9e8e51a618ae50a904091009eac1360700001801c044028272a8073385d6c14d06df8242b57a0ac85500a0001401a, 0xa03487071a2471516901aa80f8cc00d000030028040140200380901bafb12fad017d18c3d11aa68c8068000080280081f024498a703e01a180068000140100f8060244c9193a203804800003f3e0700003800794c09000, 0x1e5953400a41f1897d6c6359aa243ee2bbe18b43194ab7585064f16d7d674c3940241338a4094e4755d19160e8cd06e68ad0537319b8212bac68ad3342a15042684e35290ef50da0600fc764addc045c0900000201c05004, 0x38568100120000380080f00a204069e2d03a0c1095d634540104fc048f00138200000890c8270000a10c02400006b0582000003ed28c6e33e221bee80380000c0070180240880100a0280700f01001340e83102037839e2, 0x1c0440c0070120309712d21da0741e80102034520f859a78879707683afb12998f5b952cec630f8a24c38c9aae1f4a0129241c591962b21333af86a52918b44a063295852dd01205674b56873f4b570819e17edb30fc0b9, 0x1c02002336d03a0f4008101a2907c1e20e20481f10159aa243ee2bbe18b464f1625c5009692073c42e2b148129c8c8701f24ce8a8f2301e4084aeb1a2a15042684e4871a4d48da0603b370117dceea40e00001000405004, 0x1fa0741e80102034520f83c41c40903e202b354487dc577c3168c9e2c4b8a012d240e7885c5629025391f0721c07c933a22581f28f34166c070ac82929637c159d26265401d55c3c25a20662727e070000070020140500f, 0x7c40566a890fb8aef862d193c589714025a481cf10b8ac5204a7231e3c1c8701f24ce889607ca3cd04ac82929637c159d2626542ae1e10200814f96854b75f1380226f03001000044c80100000020100280e01402004807, 0x9e312cb1e1192e7b8b104ab1478e112c1be0af56a4b058ca1fb54718a2e70a40025608000028ad80700000e0300440e002042568a86146ca128010000020100280e01e0280400900e07340e83d00204068a41f078838812, 0xbed745ba8b3a85c5527a2c7a1c8c01000022060070212b45430a3650940900000501c0100500800e024060110301c40903e2804809692ed03a0f4008101a2907c1e2202b354487dc577c316f071e44380f926744fe40159d, 0x102034520f859a788797076824389687125c0480f83ea3c498a01202028c1d13f95123249607de2d8aef862d005562cb59d09e3100e020b9a2b414dcc66ec0c1095d048d0100950bc2cd8a584d09ca76c8d6207f7d6e9b59, 0x5a0741e80102034520f859a7887959dd7d999c381f1751c801ec55134da8187dc57258af80300000fc50030000380080901801c0400a0080084080d1e4663d680b91a61c0900000e0200200c0120380280a01fa0741e80, 0x66c00d8d0212a01363484ed03a0cae802d00204068a41f0b34f10f2e0ed040fc7280bb13628baa6c01a310df2c0a24c38c9b9b7303ecdc24e5038b3376688ca7e5ea8368981fdd39f42c7c40030000100380901803808808, 0x1803af862d20354cf1820000010050070120300400302607c1f06022c3012245e19056c0e000004550090000057280180001c204010120060a40300200002803801008474128e800c0000080800e0280200901c03002824, 0x80380e12a00c04c0fac148917a3701d8da9eef815fd89b166e62d05c08010837e8ee4d670eb00c000018010240080880f01dcb8b3a7bbde068ac95d0496fda0e67654a014676e1f842f91c6417a0840001a9e206800005, 0x16000008090180200380a00601b12998f5b62405c670e63a03c18fea25dcc502d4880180000c01201c0500400c498a715607c1808b55700c0000380a00604c0f80606a0b4159038bc018000110040200900c01200c02807, 0x19c9122674025388e9ea32b126635f5ef04f6fc12159035550100f89e7674b382000199cb702700000c06abd04a0000380c0120740200a007eb439d89ea21b8ad97706c0b5220210000183881d0000180392e0380000310e, 0x667674b382000001c018020220100e01200203c0600900a0740580ef5a1cec4998d7c5a41092a19c91226025bde09c105bf08e091999592ce06aced541f00680000303801c0780503a03808802016030048120025a41092a, 0x4649ee9eea503c1b8949209c7d0016903898952890202264044884b04758c0d0000060080380b00a07405004038038060090240075f58903555d1953df5a1cf5281e0dc4813d998c4a4a671f4005a40e26254a257bc238f8, 0x260000d01f03e0000f02103808c0144c0500001000724008c000200064a8108000340280201d07c0800000703402801a442060d41681e0000040480a0160300381c00a0480180401c0440e802d7d894cc7adb121cc0d557, 0x1ab341282d2063012dba227c37c0a167667cb82595c258fe4924bc18bec0e51487eddbb5b8510df2dee015304ccd81d3ca1a371c1780001c091b915904c52ca8026000080a002c0000189682a0000809302900006801813, 0x258fe65e08c18bec0e53f6eddadc2886fb8054cd34b704ccd81d3ca1a371c008000440580b000e2c0591bbcb02c0000501f0160a40601a00a0800980900e0040400405400c0701c0420b01181100403c0901807a407d2ea5, 0xa044015bf0040001400104e0140000b03e0140980300e068050090180741480e01001015001038084088020400b01180f0240600a00d07a37c9f3a204ab3480ebd5580b415a5b181e9481ea505e102c5547ac60582595c, 0x3c084090281c6fd862825000090140010320640001068a040000220219a80800004a09808010000006f7826000090a8025000034a582400005800dee0440000680e2980580000d0241540a0000185640680000409006000, 0x1c098010150320100502a0460701601205171ee06a54a85aa90816e0e3344f4427fa31404000e31c5051016000054125f702a0000680e050d280a80002c0980081701a0000280d00205406000018016d28050000200e023, 0x44008035c702c279fe8c5b8033455813d8b0cce320c036f4f3b136004000088180280680e82601c040010150320100502a0460701601205148783dc7b800586689e884ff4628130000440c01400e078098210100740d010, 0x400008814030040070010120700180a03a0100d01904a0800782104603011026b8171c04016027e5f693ab3400b80175ca3d290249a67b5299d6257002000068110200600a0250320541601c0460a81401200e07c07005, 0x200100403ded00100000c1280108c0040000304a0080c8490080000200a03a02c01d0f0060000200305207c05f78006000020250021bc0200000401002bab0080000100fda40140000201fe5c0200000209408664]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 11 11 2047 63 4229 86 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 946323 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

private lemma scoreFromPerm_eq_foldC (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin 24)) :
    ∀ (xs : List (Nat × Nat)) (acc : Nat),
      scoreFromPerm G σ acc xs = xs.foldl (fun a pr =>
        2 * a + if G.Adj (σ (vertex pr.1)) (σ (vertex pr.2)) then 1 else 0) acc
  | [], _ => rfl
  | _ :: xs, acc => scoreFromPerm_eq_foldC G σ xs _

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
