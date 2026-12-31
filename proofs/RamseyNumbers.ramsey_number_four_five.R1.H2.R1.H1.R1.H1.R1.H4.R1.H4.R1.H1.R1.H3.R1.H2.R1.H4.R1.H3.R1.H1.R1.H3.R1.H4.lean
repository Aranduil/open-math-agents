import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,6,1,4],[0,5,3,2,6,1,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 477984) = true := by decide
private def sub_pt_0 : List Nat := [0x130630000b063000070630003e14b, 0x150630000d0630004306300023063, 0x51063000310630001906300045063, 0x1802d18b1007118b1006518b00061063, 0x1c06928b1c06528b1c06918b1c02d18b, 0x1805338b1801b38b1801738b1800f38b, 0x1401b48b1401748b1400f48b1802d38b, 0x49671000594710005547101406948b, 0x498710004187100059671000556710, 0x49c7100049a7100059871000558710, 0x4a07100055e7100049e7100055c710, 0x5e671000566710005e4710005a4710, 0x554810005aa710005e871000568710, 0x596810005568100049681000594810, 0x49a810005988100055881000498810, 0x49e8100055c8100049c8100055a810, 0x560810004a08100059e8100055e810, 0x5e681000566810005e4810005a4810, 0x3d4910005aa810005e881000568810, 0x59a910005989100059691000594910, 0x5a49100059e9100049e9100059c910, 0x5e8910005e691000566910005e4910, 0x5a4a100059ea100059aa10005aa910, 0x4a0b100059cb100049cb10005aaa10, 0x59ec100049ec10005aab10005a4b10, 0x4a0d10005aac10005a4c10005a0c10, 0x5aae10005a4e10005aad10005a4d10, 0x5e931000569310005a5010005a4f10, 0x5946180051461800454618003d4618, 0x4d861800458618004d661800456618, 0x45e6180045c6180045a61800598618, 0x5e6618005666180052661800460618, 0x3d4818005aa618005e861800568618, 0x5d4818005948180051481800454818, 0x5d881800458818004d681800456818, 0x4608180045e8180045c8180045a818, 0x568818005e68180056681800526818, 0x55491800454918005aa818005e8818, 0x596918004d69180045691800594918, 0x59a9180045a9180059891800458918, 0x59e9180045e9180059c9180045c918, 0x56691800526918005a091800460918, 0x5aa918005e891800568918005e6918, 0x59ea180045ea180059aa180045aa18, 0x59cb180045cb18005aaa18005e8a18, 0x45ec18005aab18005a0b1800460b18, 0x5e8c18005e6c18005a0c1800460c18, 0x460d180059cd180045cd18005aac18, 0x5aae180045ee18005aad18005a0d18, 0x354520005e931800569318005ab018, 0x456520005945200051452000454520, 0x4d85200045852000516520004d6520, 0x45e5200045c5200059a5200045a520, 0x56652000526520005a052000460520, 0x5aa520005e852000568520005e6520, 0x456720005547200051472000454720, 0x55872000458720003d872000556720, 0x45e7200045c7200045a720005d8720, 0x5e6720005667200052672000460720, 0x454920005aa720005e872000568720, 0x55692000456920005d492000594920, 0x59892000458920005d692000596920, 0x45c9200059a9200045a920005d8920, 0x4609200059e9200045e9200059c920, 0x56692000526920005e0920005a0920, 0x5aa920005e892000568920005e6920, 0x45ea20005daa200059aa200045aa20, 0x5aaa20005e8a2000568a200059ea20, 0x5a0b2000460b200059cb200045cb20, 0x59ec200045ec20005aab20005e6b20, 0x5e8c20005e6c20005a0c2000460c20, 0x5dcd200059cd200045cd20005aac20, 0x45ee20005aad20005a0d2000460d20, 0x5ab020005aae20005e6e200059ee20, 0x49462800454628005e932000569320, 0x498628004586280049662800456628, 0x49c6280045c6280049a6280045a628, 0x5a4628004a0628004606280045e628, 0x5aa6280056862800566628005e4628, 0x496828004568280049482800454828, 0x49a8280045a8280049882800458828, 0x49e8280045e8280049c8280045c828, 0x526828005e4828004a082800460828, 0x5e882800568828005e682800566828, 0x45ea280049aa280045aa28005aa828, 0x45cb28005e4a28005a4a280049ea28, 0x5a4b28004a0b2800460b280049cb28, 0x4a0c2800460c280049ec280045ec28, 0x460d280049cd280045cd28005a4c28, 0x49ee280045ee28005a4d28004a0d28, 0x5e932800569328005a5028005a4e28, 0x496730004567300049473000454730, 0x49a7300045a7300049873000458730, 0x4607300045e7300049c7300045c730, 0x56673000526730005e4730004a0730, 0x45aa30005aa73000568730005e6730, 0x5a4a300049ea300045ea300049aa30, 0x4a0b3000460b300045cb30005e4a30, 0x49ec300045ec30005a4b30004e0b30, 0x45cd30005a4c30004a0c3000460c30, 0x5a4d30004a0d3000460d300049cd30, 0x5a5030005a4f300049ee300045ee30, 0x49aa380045aa38005e933000569330, 0x5e4a380055ea380049ea380045ea38, 0x49cb380045cb38005e8a3800568a38, 0x4a0b3800460b380055cb38004dcb38, 0x5e8b38005e6b3800566b38005e4b38, 0x460c380055ec380049ec380045ec38, 0x566c38005e4c3800560c38004a0c38, 0x460d380049cd380045cd3800568c38, 0x49ee380045ee38005e4d38004a0d38, 0x569338005e5038005e4f38005e4e38, 0x51aa400049aa400045aa40005e9338, 0x49ea400045ea400059aa400055aa40, 0x45cb4000568a40005e4a400055ea40, 0x4a0b4000460b40004dcb400049cb40, 0x45ec4000566b40005e4b4000560b40, 0x5e4c40004a0c4000460c400049ec40, 0x45cd4000568c40005e6c4000566c40, 0x460d40005dcd400055cd400049cd40, 0x49ee400045ee40005e4d40004a0d40, 0x45aa48005e934000569340005e4e40, 0x45ea48005daa480059aa480049aa48, 0x5e4a48005dea480059ea480049ea48, 0x5dcb480059cb480049cb480045cb48, 0x5e4b48005e0b48005a0b4800460b48, 0x460c480059ec480045ec48005e6b48, 0x45cd4800566c48005a0c48004a0c48, 0x5693480045ee4800460d480059cd48, 0x5e8d5000568d50005a4d50005e9348, 0x5e8f50005e4f50005a4f50005aad50, 0x566e58005a4e58005e935000569350, 0x5e5058005a5058005aae58005e6e58, 0x5e935800569358005ab058005e7058, 0x5e5060005a5060005e4f60005a4f60, 0x5a4e68005e936000569360005ab060, 0x5aae68005e6e6800566e68005e4e68, 0x5e936800569368005e5068005a5068, 0x5e937000569370005e4f70005a4f70, 0x5e938000569380005e937800569378, 0x99462010b9062010b10620109106201, 0x99882010b9462010a9462010a146201, 0xb4c82010b9882010a9882010a188201, 0xbda22010bd622010b5222010b4e2201, 0xbd883010ac883010a48830109c88301, 0xa9ca3010a1ca301099ca301091ca301, 0xac8a3010a48a30109c8a3010b1ca301, 0xbd8a3010bd4a3010b50a3010b4ca301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x920c4010bd8e3010bd4e3010b50e301, 0xb20c4010aa0c4010a20c40109a0c401, 0xb4cc4010a48c40109c8c4010ba0c401, 0x9c904010bd8c4010bd4c4010b50c401, 0xb5104010b4d04010ac904010a490401, 0xa24e50109a4e5010bd904010bd50401, 0xb4ce5010ba4e5010b24e5010aa4e501, 0x9c925010bd8e5010bd4e5010b50e501, 0xb5125010b4d25010ac925010a492501, 0xa25060109a506010bd925010bd52501, 0xb4d06010ba506010b2506010aa50601, 0x9c926010bd906010bd506010b510601, 0xb5126010b4d26010ac926010a492601, 0x9a50701092507010bd926010bd52601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd907010bd507010b510701, 0xb5127010b4d27010ac927010a492701, 0xa49280109c928010bd927010bd52701, 0xbd528010b5128010b4d28010ac92801, 0x72883110628831105a883110bd92801, 0x7ac831106ac8311062c831108288311, 0x838831107b483110730831106b08311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x83ca3110838a3110730a31106b0a311, 0x6b163110839431107314311062d4311, 0x728c4110628c41105a8c41107b56311, 0x7acc41106acc411062cc4110828c411, 0x62d4411083cc4110730c41106b0c411, 0x6b1641109b944110839441107314411, 0xbb1451107314511062d451107b56411, 0xbb9851107b5651106b1651108394511, 0x73146110bad4611062d46110bbda511, 0xbc1c61106b16611083946110bb14611, 0x931441907314419092d4419062d4419, 0x6b16419094144190939441908394419, 0x93d64190935641907b5641909316419, 0x941c419093da4190939841909358419, 0x628e51905a8e5190b41e4190941e419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0xaad4519062d4519083ce5190838e519, 0xab1651906b165190839451907314519, 0x9ad4719062d47190ab9851907b56519, 0x7b5671906b167190839471907314719, 0x629062105a906210a35871909356719, 0x6ad0621062d06210829062107290621, 0x7b506210731062106b1062107ad0621, 0xaad4621062d4621083d062108390621, 0x6b166210ab946210839462107314621, 0x7314821062d48210b3d662107b56621, 0x7b5682106b1682109b9482108394821, 0x9398821093588210b3d6821093d6821, 0x629272905a927290b41e8210b41c821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0xaad4729062d4729083d272908392729, 0xb31672906b167290839472907314729, 0x62d49290bbda7290b3da72907b56729, 0x6b1692908394929073149290aad4929, 0xab989290ab5892907b569290ab16929, 0x629283105a928310ac1c9290abda929, 0x6ad2831062d28310829283107292831, 0x7b528310731283106b1283107ad2831, 0x7314831062d4831083d283108392831, 0x6b168310bc148310b39483108394831, 0x62d49310b41c8310b3da83107b56831, 0x83949310ab14931073149310aad4931, 0xab1693106b169310ab9493109b94931, 0xb3989310ab989310b35893107b56931, 0x629283905a928390ac1c9310b3da931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0xb2d4839062d4839083d283908392839, 0xb31683906b168390839483907314839, 0xb3588390b3d68390b35683907b56839, 0xb41c8390b3da839093da8390b398839, 0x839493907314939062d49390b41e839, 0xa35693907b5693906b1693909c14939, 0x839494107314941062d49410a358939, 0x4108207b569410ab1694106b16941, 0x4b882000610820005908200049082, 0x5c0820006b8820005b88200053882, 0x4b9020006a1020006210200042102, 0x5c1020006b9020005b90200053902, 0x6b202000632020004b20200043202, 0x4c2020005ba0200053a020004ba02, 0x53b020004bb020005c20200054202, 0x4c3820006e3020005c3020006bb02, 0x4190a0006e3820006db8200064b82, 0x6e10a0005c10a0006990a0006190a, 0x6298a0005a98a0005298a0004298a, 0x5c18a0005418a0004c18a0006a98a, 0x6e28a0005c28a0006e18a0006498a, 0x6db8a0006538a0005c38a0005438a, 0x5b992000539920004b9920006e38a, 0x6e2120006e1920005c1920006b992, 0x6539200064b92000543920004c392, 0x6e29a0005c29a0006e3920006db92, 0x64b9a0005c39a0005439a0004c39a, 0x5c3220006e39a0006db9a0006539a, 0x5c3a2000543a20004c3a20006e322, 0x6e3a20006dba2000653a200064ba2, 0x5c3aa000543aa0004c3aa0006bb2a, 0x4c3b20006e3aa000653aa00064baa, 0x653b200064bb20005c3b2000543b2, 0xc000000040006e3b20006dbb2, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xcc000000c4000000bc000000a4, 0x104000000fc000000f4000000e4, 0x100400000ffc00000ff40000010c, 0x10240000101c000010140000100c, 0x1054000010440000103c0000102c, 0x107c00001074000010640000105c, 0x10a4000010940000108c00001084, 0x111400001104000010b4000010ac, 0x12240000121c000012140000111c, 0x12440000123c000012340000122c, 0x132c000013240000125c0000124c, 0x134c000013440000133c00001334, 0x136c000013640000135c00001354, 0xee0000015d0000138400001374, 0x1d6000003fd0000023d0000031d]
private def sub_c_0_0 : List Nat := [0x80c21442800807118648c900100e228dd1ba002031cc81000221c0611d01c0044680c514a280080911604c0600111a02c048110100044680b01203c0400111a0240680a00221c038090160200088700e0240400110e01c03, 0x406002229bb376002031e3896002229a334600202c452ea5d4000c91bb05a0414580ebd598c493e3128004473e27c40008512f05a04b732df1240040588a5bcb78000e4215a7c0900110e028720e400221c4712e25c00443, 0x7ca0021720640c001f13e87c4001f4beb450f88003e57ccf9d13be00008b916bdf432f75ef0007bcf750fbdd0008790fbe143e001f03df7c487def8007ecfddfc22d45a001fdbf97f48b9170008966ed01b7989800223a03, 0x7e8fc9f8a2c7e20020298d31a0022340525e4bc0044380a1ddfb80080b114b8bf6000fa1f4be07c4895f58007fcff1fea2f7d2002014007fe8c1f40007ccef1f380041a839df3e60010ad0720e0010ad06a0d000f81f1206, 0x1662cc0044380c224448008870143abf800110e2389a7e8001f2be77d6374780c95e8cc8390857e0d49f900088d018a4bf000100e238f01e000201c451c03800044534e69c003e27c0fc5f72207de001f83ef7dc8adf7000, 0x7eefd897afb7fa00201c471f83f00040388c34c698007d6635fbbe57cf059fdae112e1c842b0f6a473dfe00080c73ce780082cfd1fc089166fe971897812fec0009d7f2fdda9bfa00110e0308b7f200221c4713a27400443, 0x12e21601408646e5879c0200100e238f31e6001923971f9008004001bb000000f0192cc20000088e7f0fe00080711c803ff000fd9fb92f7d6635f2be782c69df916f346ff0698fc7fa52603bfe00101a2337d672524a4800, 0x7ecff59bc4d89c00221c47143134000d31f8cde158008064648c80080711c7b8f7000fbdf2be782c68c7012f7ecfadff3ff3f9002158d31f8cddff0007d6635fbbef7caf9dfdae10e4216013123ad0ac004063ac75800416, 0x80644c898002665d6274510001c8b6c4f5e9140003eb31a4bdfb3ef7caf9e0b1a7346ff87b9198010ae2713328ac798c8722db13df82f6120ff80044380c2404800088d01495c4f0010162296d2da002234052664cc0012f, 0x82c39c699111f8ff62a0b36d025c782e18aa00221c050f7150004032224440012f7ecfbe298e785714c0040388a39c738007df145f2be725efda003f78a0ff9f598d82cc79ff919226ff1fdc525ef14c0044680a4b629000, 0x7d6fd9fb92f31affa284533f8ff06e8f0192bd19d88527ed49bf9d67f80022340627e4fc004557d714cfe0f77fc4bdfbbf67def95f3c167f6bde2b4527f8ff00040388c3322b0007d714cfe0f77caf9dfb3f725f140c6bef, 0x7fc504afc535ec6c0d3b8e7fc000390856a114c004462be57c0044680c504a08007d67f1f2be782c7d4528c91e0376003443605689fc525ed025ff00088c568ad00088a6c0d800088e7d4fa80088711c528a5000f95f3c16, 0x8c41704652e8f80040a8908c5188008889011ea3e0e08f40040a8910120740400102a2440481b01000448814906058008091220640a00101a22c048170100040688b01205404000f95f38c91e0375fe4167d6294fa9fc, 0x4bc0011e9994b0002022318891220525881e1152282d51e8f82a23f0b29d9432855090312f2413321fc53a5f48692c6d1990010122440a81e40d2fa4210229d21a4a1b10300040481e9d14213a5080020240f4eaa149da85, 0x2ff0346309146c99c6c0eb4d6a445390408c9f53501720a9b144a9003a0c91c81d001122052414a23ae068004628f422c0c00102d2fc12124799422855243b5430008909954280081494d420008909912f80080896208411, 0x3a0011ea310a84214d40f0011220525880d119298c64a290522894526a38820aa0649f9511384ee9e00ac0e0008f62223151ca4c2a0595328fce084652c0c8004488148f62223180d11a22c054840b5228331de8fd2e268, 0x8148fc2312948224929a361de3b40b25c4d4a352917f20e41853a895209acbe830470058000ef1da9714697f20c9f6070004628f6054484b00b522a4203a94c6324181c9693408181e9f9519381549b46c27740aa253d139, 0x52c154e0a9802c0022444446302894a4147e1180b1e612294876a8e52c4207726a02c0022223147e1180b40e51ca58841064d4a34770160008c62440a47a4a52082d48a948630914a70394903302c0c0004488888c603446, 0x5129e89c8160008c51ec488149620344605a91494a410603b529892526a38830a802c8c93f2a32709dd3c01502c00205253124a382c9081588c91900047b122054444624a52082d0603b52989251c2a149a4547e058232a5, 0x4a68c84923f51c42077a9308c8c8002974d43b877800814a552909106000118a3d8149612281651e15129c0f534970561384920740023d4631220525805a9140e92902c9052ca671df03d29a7e5441fc9c0a84da3693c205, 0x11220523225290476a3c51c9b44914d53024d4b8ef382371380ef0008c52b02e1dc8cd4c0008888c947929210a6077a3c4801211e0008888c416a8f0a81648323f05c8f94baa03cea600044881511118a8f252904180ed, 0x5169149c0dc49e4e4a5a834780020544803b0340b1994849a048a944ce3ad1900002c4a477a673320022440a8888c494a4151e8c877a953cc79c48a9748e0b86d14c47e900cc8540b25e93b28e4faa0c9c2702f80bd1c0ef, 0x479038e00eb52a0c138a592f81f93ea3902e1251b0300008c51ec48814908638c651e15145a455289c0488304b45f83f27d4805351c23608f0380025829a93c9c94b1b2975200008148c51ea5803b034638c646405947854, 0x1122052424640022223f06000118a3d81501a2325802ca3c2a24551607606a322100c0948ef1da9654a2954a45f0630c74789f53881749e4e4a58db4ba0740023147b02a2440688c05947a3221007606854516915210c6, 0x8b4001194581b51640040a4971600023147a0b4168008149162b8004bca1a0601681ca51338dc81e7054ba738ab0380044680c0622a80052a9c4a7c0f0010300b01d47c0c0f30ef08e8c92d23c81c002054484828e03f23c, 0x124a5d330458c000118c4447a15148093518a7ce004653a8fc2cc5f0008f518a5718e95524c5c152151480938baa74e029408aa84a8a765170492f45e00102a2410815090e2e8004aea7854c5c001122052438b60011e84b, 0x4c824d4b04b2a22491b45e0011220523d46311223c0318e9082a45f8c11854b893518a7d3d9c008c5ec4028e4da8fd1d8144f853c24a358be0011ea3108aa2e092a14bc5453b46100102a2423d4624202ca434741fd3d893, 0x4cc9a423093467188002318888f42a28b53f0481725e47e9d02caa14ec5363000047a8c6054488bc92547a9b08a7052a8c6486371262484bc3ae092645242462f8008148c62423d49295c63a424ab17a2fa8f536114e00ea, 0x8aa3e318548ba0746e23e2f49d89c2832968dd3c8a98c00011ea314b102a2445e49317c2a46008b18c0e9081b88f8bd2764da4e14194b46e31d212551db17c0040a89090c632424aa704772948c518c0040a8908c521892, 0x20881124264539194488ed4cb1980040a4b08f524a6d8ca31853a4c46ca709c04b5109f4bf46600102a242424aa3b63280047a8c42a45d8c31740023d4631822fc5e51f18c2a45d03a9da0925e8c80011ea314b117e2f249, 0x496002054482523a921a951291800023d463120229514cd17c0040a8909092a8ea8bc002242498bd1822e8dc4cd18ca8c5d00102a2423d8888c63045f8bc9263245d8cc90d330c612412d2aa3f3820b948c5d001122330a8, 0x1d895d4b8958c600118a6908c25519c640011220523d88f00d248dc8bea3d21c5d4a89063009452a968e097b10295d1d0820b2a25310134f653423a348c600118a3d815121478544869053328b8249792516b4971804a265, 0x3803ac17a954e29051c0c70361f91ba334fa36c24a398d00020544847a8c62f2434cc96c228818cea552d0ea8ce0022423147a99822c5e8c83b12ba9712b19c0040a89117520a548bc9246e2438be92e31a5b1024f140c64, 0x8210460923e47e1640b9384b8371368eb48231d1b939296a0c0b8008089622223d80d1180b28f03b04208c1247c8fc2cc68490a380b9c152e9cc0c01700101a232954e205c0b8008888f60544888a9620281651e8fc2c81d, 0x2e9300e8161b86653401847e0b94b8953ce959338eb03000118a3d8143712e13c3329a00b28f0a81653e94f0927993aa394ce0606c07e49406000448814909341e64f6964538d8494060004048888f6054484b00740b28f, 0x252a3d24a73158a39368941b09952514b0300022223d8910280b28f02e9300c07e47f1a02ca8e81e7052b0c74829286c0170008c60544803a0581723e52e1f920a641223bd3287e001120948eb4ca9584a87e00102a22231, 0x2102a932a9c38295d4b095030002054484629600e81718c9040c02e2f43b11d8170011220501718c9047592902ca3d4b8180fc9b4840ac4d095c4a818001122052584823606e24a4b84e03f0008910280b29702e319208eb, 0x301f921894484a3e302954b470040a6d4741640c0008911111ea3112811425a6547e3a946a921540ba308540aaa792100047a8c6241291d605d240451289943f0008148f518c488c717520a548bd19c948eb02e92136845, 0x88e044088008870180801000036075a708ba00205a4a1b10440040a4949280023105d0400023147a152078008183184b094816909429298080022d8c68169240c2548ce251212688c09080040a8908f524c5d4829522f463, 0x8080000b0175289c0778911b89a0a880081d15c16c5902005d4a0113cc3bd340110011211ea311b89c0a68d8528990228110010322d40406116d1b1514dc92607a8b8250412f41118e95a2ea5f0205355027402204000443, 0x1b48ca2e80081703c2aa6e53c372084575084e1452602fa6694da618b23b5308008149494e0a78b20012c138270001188550aa00076a93531044000da8b291d2f0ed824a4e0700002302c0b28f2a28c8cc8da21091d470ed, 0x8c94289180800205c0481897d30a3250a245308008090312f811817038638c61230454928d05a29c832614d6a393e83005e5f11c2610010312fc0b4c2a2e2ec12020979194581b49840028b5430492f274408a813a891, 0x526250a88002a205d2313a00102c08a612d703a0601d02ca3d1f030822a393e93a470964378ef46b17448811000a552d17e8ba0011e8598220013096b02302d2fc0481c31c63091822a494682d20c9c53e8dc2784e93040e, 0x818258538d8001121330a70010292881c000044948d84644ea0615118e31a02256518a44820a705a0413828e5429f49e40f510a700e0110010152c445038070000eb50895a080ec4669580012950a8c9252464bc3ae09284, 0x29a11d1a2840010301681606716c1823a08c5fd34a6103870129081128a0533000814949290008b71883fa804c20011884608c0011e8330660022d8c65022544a2975069a4bd25100102c9d0ec0385e8002582f44e80045b, 0x47a8c40c40e2523ac0b87e08a12c4b0dc4ca8fd29a6e29e79a0902e0a84214fa5e53a8153a82e0010291ea3189111e018184863184a09651f1814a8541589952d1c1380a754d17b1029b51f23a5089ec09a6246620a07000, 0x1ea00078008870140780f0010300ea521291906d0004cd0301823e08c075352698b68e80c0834c2070e002e4a42580023147b1220502e48231863a4302e11425a6446c7986e2654dc3682a2715167014c02e0011222240a, 0x2593340c05e03e2d81d1d68fa05a384768cc4000f001031331c052a25817a8f8223691f23b4664e94b9e712a8c92aa472a09cc07a7d29e1149c28010102d1a0d701e00118c0a47b1102285448a9d91f05947e1140017c, 0x48c0b5210d851ea505614d14e96d1f0811069451ba8e01e3642a0008189984b00f5281523140b0389191f23b4664e94b9e729ca55378310b28c91a8d701e000410ab4f81640040c03a3bd1f2324768cc4113a4b4a5cf3854, 0x38003cbf8302543b13f04647303d482990b01600005905b16d2d88118d02c41a7e50303c5646451c4a8199c04720c14c858094a904b0008b696c408c681690947883158a05474642f83b1402973ce164000118b631a0581c, 0x1283184b23a50837207c11534258002a34fca890293854a9ea2a8dc0000462d89418d02c40a5a4f8a045510327820d4d24d81e5355109600015008c5b18d02d2d8810b20b44b05851c2a8192882789353c16b06400016833, 0x462d8c68161501940c8be36053a491280b542a921d40c80005402316c6340b06429d2589405aa15490ea0640002a0118b631a0583212825a3002e4d00c80005402316c6340b05a25819a3a1021604b0008ae0462d832, 0x6440cf314f12d1620925e206000088a70a80c91945b206248a6a464963a816a922060002a03246425816a955283a881800464949488ea12c0001923202316e0645f1b029d2745a2d653d1d24d0fe4ec4927b4f897c81854, 0x1b903e08a9a0667014a00e0000462d87f47440c2a0324640b51f28f52806208a95034700e0a7c502a7483a62466038070008870140700e0010152c4450340680003229e1251a9080000462d8a720702d2f892206000088a7, 0x2d71888185446415d2902d47c1c0000ee52ca40e00574d615c0040b02316c0725b0fe966310540648c89d8db4f8a048393c1069bd248ee05a948378000de1c01801a00102c818540640462d8924b299c3fa3a21003a2ba52, 0x534638828164a92d23912a124bd2965200cc188ab52ea720640f822a84248004644aa05880470964238932763b89d25229a0014b2900660bc54a9753703207c115424ec0040b02316c0725b0fe964192380348d4379e7, 0x518a00540a9270a693d40f1040012c1390e0000818324640389500f0a80462da8f822a38842951d4a50492840de0002a0324640462dc0b01c96c3fa384b31880d2351b61bcf38700608dc2493b5063b89e0834a49241680e, 0x8b715d290701d4072312615184e0418a84a0a6854c0f54a038001030648c80712a01e15008c5b0de0b62ba521043a82301c4d31888428c1b82a207a9a0de0001923201c4a91da3320603c2a0118b715d290701d407231080, 0x5462a83780001c3189512981e1512102d038a2c7500f1b4a35368aa0a8000070811b02b041a6d50203c4a0a70a8000070110640020524c0220002a1030de0c00702d47c03800032464038951030de0c02325d0228e807854, 0x5a4a4950ea8b61be060d814f0492a45a4bd1881828c8202a22e27681e1bc0000e8b60b547a9481f1892a0ac4ec9b52f00f8241bc001290a81bc16a8f4843602a00018c4a89481c1d41bc53a921281bc0000e81803c6d26d, 0x381647605852c1600040c05a8f84100001c8d8181294741504b25205a2092a8d81568f92f4120a80000701181e2b13b0ab000a3c6c2558bc208410002523a84109600003a2da322541bc0e46212ca30078a84da2080000e, 0x81e5f841a395100c50283053d040408004a8a6c558580000391b054464318180814b48e44a04a0b016416c10104a59484121d69792a0ac156128000c64a8a6c822054fa20441a881580000ec0d818a4c2c80014e9a606082, 0x22318409e71b895055a9b158411520100003ace0a961b80000740c82497837a320223192502d02029d428811d670536a7252c4106c89553e8ce0785553c2040000e0de8ca064124bc0446302d02029d2a28c2089d936a7d, 0x8163191945703a9492f40c1daa194984a0000391b0544643182523a0220702c87e0220000704a4748d82a23218c0c016c10104a14a8c121289793e9041541600b8eb0209c93616c0220000706f4640b606010824a1453a5e, 0x2fe5f9408110000391b011816319190300940b60808282497d2f0920a83b6328ab53ca702a9065421280000e46c046058c60940c0414124bd1612f8928208c936a964e4418541e70905b135a7c51a8e0bd8540000391b011, 0x102a847500009415c3f27e102370000118222040000e4da1f80002d0941502b8000230322d2930a80000883309400008c5a0900000703046c046058c64641291d07f4709640d0488c42491a8a7818209290571dc5314ba96, 0x20e4ed2925552a208419e746ea0c2493b000044198ee2fca5d3e1e727600008c5a0663b4e045b528248490000220393ec5a51f03d45a76824978840008170312fc0409029c750dc1504194da8751a9f0bd9030001220640f, 0xfc4204193c8169507594d00003a3313c0010409d23b8180407740b4bf010770008163b44901a276000070118b702c632324b629c3fc0c4709640d46246a36c9da6d4e50447728f4a40b40d00001c04606232066a3e08a79, 0x1d437205a5f80840c54106536a1d4e2882f640c0040c4be40cf3c0b8083a8240dc0fc4215213b0fea7143a0520600205c0c4bf010630ea1b840c3f1082761fd2928d50e53502903001030240a71d415d4f13a5143b94e204, 0x2102c634048b04180caa0032002234060320640040c09029c8187e21020e328c68169507594f000372060481d429c819294643182cc120209783f0eb0b02b0a6903001030240a71d415c94810464a7055010001030240a7, 0x2d65eca880001c114bd80081e204b5a5e824a2cb580001c9d8b58008ae0b547c0c09029ca781081697c630a88091614d81920ca70771c053ca58a805512636d19951000039391500000ca2b8571d49ba0604814ea853a29f, 0xad02c0e2a34f08d06b96c4645404a1c11d829c6d0d70000442b056000a3c2507e02c0b551277298538552324a425883c0b8c48fc002a54f4538a70005469e0a614c0000392423a0005fd2f2350000c8a897f00115c16951, 0x27492053a3a4944102b40d1008e12100001c93d250001d415d4da872fa9200000e4f2914002352fe1c13f94b2d704945293270129372420005fd4826f2961c0b5a9e5141282b93847435d2080051e8fc1684a02c1f854204, 0x818a3e08a6d01e4a9190451d8a50f31e71229f4bd0155065e80013849220e2d8151d80bcbe23802a002062944e03be2e8154e20c4bf23902a0022340602a0540017f4fc35c9c24a0005fd20a4248a2053d1384fca2a06103, 0x27420544a4b00012120a4a1028e14493a4960004087e08d02c632522f48e00023212c24a0597a0002043f04a81ea2c07845254a55191c018c0702300002203a0628f8229b4078452548c8bd29708c52c4aa3708a00007011, 0x8b43b4538ed0001200ec5b4948e1258004dc9342ba420005fd20a4209092c0aa7e1025ad2294b0e0a0d208002fe4e1268812d61f82501502a000bf81501e0540001102a0540028f1ae1291d24d00012120a4b8b60580ea8f, 0x8249092593852629c6e40d0aa2a463a9b4a47002a80046a904bf96b4844e06e412516155258a75268dd1987020aa6d438eb3805f12fa9250479c2a80046a9060924b52629e06a0520a3b52fc0420a0000883351703d47a9c, 0xfc128b58ea52e9cca5a540009442a80f4a60012807e4a2001270814a00012524d51e938000558189340010505a92800055153054828001524145480046b05125c0c03b16c0d24a08c4140023582504c5480046a5fd2096b, 0x466900a59394d69fc098130004152824d49411d4a8913cc8c80d0ef2fc000488c652916c0b89100003808a6d0667014a0312768c81823908e8f02380001c0b547c0f4daa853ea3e2fc0c11c8310600008285510496800081, 0x4a206c2292a8ba06c0024d49494482c0b026a512c81b03600202a5888a06c0d80049c96926a5020a945252530aa5f82292a52a8c9341c006031863813026000070130260011ec4881496223c0349897921a360960760924f, 0x65f1589fc5246c8f8003136a63e11b0001ee3e1ef8f8000514bf2330004cc69b172fc00201c4619e33c0017f49c92926a534b84e12a13952899c7613900012d26a5302679a05a682544e40001b4a09f4258000aa94d2524d, 0x16a001f2be71923c06ec167d71417a085486cecd3bf26644d92600088d0149b136000f95f38c91e0fbe0b3eb2b44fe2924068ed3cf8a43001118ac2400009389cbe57ce324780dd7f8fbe0b3eb19e504afb3234e8cda39f1, 0x80c708e10007f8fbdf2be782cfac6e8f0192ff91f24c7f2276000e33608cd993462b47c5a223e00100e228e31c6001f2be71923c06ebef82cfad1f24c360cc9f815a6ec2157fbf449ecbcd1a4c0002cc5ab0a49e002218b5, 0x23c00130c1683698400419834984004032124240040388e3e87d000807114730e600100e230d11a2001b9b2f4b69740044680c4f52d80082d128d18dd8107c5b9c4c7bc8f8e11b6400de12600088e8010000088a6d8db000, 0x2129860e26623c2f8908c05ca9a400443180300004032424840044317c2f8003eb8409953300083907532a6500107a0fa6500110c568ad0003f86a3384c800201c461a83500040388e3f87f0001e63822b3344c40020191e, 0x558ac4302720008c43006000102a242e74de00221c050fa1f40041682e985333f47f0224598b56aab94f64094d8002239ec3d8002231542a8002231672ce0022340628e51c0044680a4d49a8001a23997e26a00105a0b8ad, 0x82e9860e30c1c05bcd3b1527f020e7b25634214e107d26c9bd7b2724e8a995b81f06a16c2d38b0b40011e85a0b40011e85b0b60011e81f03e0001b0200c092d548a706a0753a00047a0d41a800462080100004620d81b000, 0x8390219288534e4d97b16d5cb1513785a8730c21d061558a990984c75ed1d07ba531cd98fea7405b04a0628f71a14c2600047a14c2980015305545a74000960c718e00083e18a0f0010e82d8610008c51e8610b6001f3c16, 0x6364fc97b034d8000718f719ecd8fe8007cf05a0ba61838478848fa1cc345322694cc9a89093528e59caa26c618380b7b1581073d92885384df10184c0b41300040a890b882d00046af9e0b30c2de3818a9cf6341f60ba61, 0x4c30708f109098f78febfb4d8fddfc89d4f2c30b7b1b626602043566487082600080a600c00000f49d5ab27900110e0308d4ea00221c050f41e80041682e9860e3fb4d8b8d708be1c0c313600082c2b439085618380b7b0f, 0x18630c0044388e28c518008870143e27c00110c578af000f75efbe97d086d3d80082c98a0ba618387f5fda6c5c22b43931b7ec4bd7d26c00105a0ba61838fddfc89d636c4cc04086acc90e126c000344730fa7cf05931417, 0x3b8a300044380c23c47800098f9e0b4174c30708f1091f43986896f3469b1ef27b15e9f0518c3242ce14216750ca24000722db13d7aa8600105a0ba614cca0172a840001f4480a562471dad31a1fca000040638e71c00443, 0x45a8b90528900082a1ba0a0003e8730d17cf05a0b9094c30708f262512130fea6c7f71497c07a4ea2b570bf77f2275ab04c000131f3c1682e9860e11e2123e8733de4f623c519216f87094628d64a130004063c0a3400406, 0x5340020298630c0011ea3185c1702e00085d0e14c000098a247d0e61a257548338522000262893f428c7d12f2ba50535279520002239fa3f40022315d2ba000688e61f47f60b4172129a530c1c23c9b1fd96f8a4be147000, 0x4ec9240c1384b89240023d0700e0000110c4b880023d0c418800231048090002582dc5b80043d436ac40040a890ba552800815121762a4000fa1f4a13874a800012153a73d8d29f001014c3a9d0009609612c0003e99a0d1, 0x7f0619a0a9a5f04d4a39672ba7c53ab7c70acfc519fa7ec9e58ebf9258b85a329f7d2fa1502a454a7b558a748785b81226d5989b4002e20702654784a0fc8e9368984da0000733c4da00124899132000070118229b419c0f, 0x3faa253242e6f8e1451a033f42249faa4682554b395d68ccfcf6bf64e8c6c16c122dd03179a8f132b9c0004c5123e8730d128e75047a6a6707e93cb7a7ec9d8004063a87500017f1a23987d2623fa13144a640b8a6217452, 0x584b30909f539e1e85f1352ce574961845d2c69a30dc2f0634a4b562eafe57620f5dc3a81db705ce0011e83b076001478995dc002054485dcbb00040588a5e0bc0000cd0d1748004628f433066000960c21840005fd1aa62, 0x830b9c000d11cc3e8262894c898936ae74eacf1fa08972628d3513528ec55368005f0c309f88f4f8c559e0002fe9b4688e61f4988fe84c5129921742f0b8a613b37c70ab9c51a033f42249fc088741855030c682a6a192a6, 0x5fca015c2d69ba0880080a648c9000098a247d0e61a29a99c0a381c000bfa351cc4b8c529a1b8ff947c0c091049498a781a1d84da870ec00075249138ff8002583146280025825c4b8002657e4fc800266842fc800416, 0x32000188328af030240a729a7c1508a820902c198000ae3a93740c09029d2f13882415145c0d3e0a794507048a920822040ad164198920620c4000110620c4002324728f0490000220ce058ed818a3c0ec0f034a6449033, 0x8220c94d37e3f8ff9479c66e2db8198320008f432033000a621d2894067e9a336b062a3d2489c0640011aa41818066093a35167e01880081815c750318ae0c819a9b0327c14f4102749fd1d8ec81697c630938091611b8db, 0x64000bf84c85c1714c28951c9b4032e7836fca11c250c2b08c212c1a23987d1fd5984853aa8c51ac96071470640c80004c512a380328d1b8a6173c1b7e508e12861874484688e61f4992171352ce5758aac86345e0c918d, 0x38f12ca3b826742484980088a674490008071186a87000100e228e90c8002029950a8000bf84c530a254726d00cb9e0dbf284709430c3a0b90b87d0e61a2b08961841b80c93b37c70a80cfd411682a68b395d7fcd1947831, 0x8064908200082d05d30a6650c25c42b4f39e3a5403122f04d97e8ed000191ff8706a4bf43e8e9001058889332eb15143054226a017289710ad3ce7c0864a3540041682e985330548a85d4998647fe1c19cafd4061f44835a, 0x82d05d432614cc3546e8f0192bd442b4f39f0209fb8265e69c6a80012705a0ba614cc4ccbac5450c1506a8ed500a10821245fac08bc25b27ac3ce78d500101a02c4627a4ad8913d00105a0ba614cc4d9f831263471c92000, 0x1cca3d3740c0905720929314ea6945c0d3f026dea29b50e3d0be1081e8000bf96b7fc6419a3932807e9bc392518a35fb3196d6648ca8001aaf9df28ed8a85d4999907fadacc80003f4151b6990001014c80ed001150ba933, 0x836fca11c258750b87d0e61a29089c1562b89f9a0a9a5f04d4a39672ba0c43d2756b080cfd3461e800026298512a39368065cf06df942384b0e890be67403e8730d10ec0c8ca8f4064000bf8f42709087a0002fe8d5208dc, 0xcb9e0dbf2847094190f42d665607a7405a3a924a988744853242e4eaa3146c0e618c949a9472ce574518c31704f98d3012f02c1bf38d3ec654004431702e00017f668e4ca00a36f0c313a9950005fc26298512a38032e7, 0x242fca11c258740c87a40f1d45ad3a02d32a9d9be19d14680cfd411618d043d0be18059caeae567ebb9fb3466ac4f9fc9d63f0c95761cd0640001c83656c7e0002310720e4000e64ece14ce8002fe344730fa098a254726d, 0x17c1ea0a82d818131448e64ec3e9be1fa40628d470d13fa9914c42e26a59caeb367ecd59fcae35dcd18961556cc5d47a00654098952195000484601b03acbf58d1361e8000bf84c512a38688e61f47f54c42e4dab9c0341b, 0x3acbf98c9361e8000032a04c4a911c8001525fc5f07a81905416a8f492131448e64ec3e9be1fa40628d470d13fa9914c42e66cfd9ab3f95c6bb8573467164b1053660a85d47a006540989520f40004bca0b5639a0005497f, 0x7cca603d0f432ad21b596f25ce81e93d142e8ec003e67e8ff9d043a7a6f490b9950002a60641505aa3d2484c5123993b0fa6f87e851a8e1a27f53229885c1e85f19539acd87a3f6266514bf3f95c62b9c5a0a472484601b0, 0x4b83d51d8001cc3447d04c5129d9be1fa520cd9fb28e4c8b9c0341b242759f931a84664a12a482e09b4002582e05c0003606c2751240004c45bd8aa3c0002a4bfc0c82a0b5478e61a23e8262894ecdf0fd29066cfd81928e, 0x5aa3df313f280e8136bd142e9fc000810fc128b58ea7a4f50e91a952e9b4000a9098a251dc0e26b0320a82d51e398688fa4ecdf0fd29066cfd81928e3fa9914c42e478b9c0341b4dafc9ab3998463b612b1d8745c0c2315, 0x1a30320a82d51e8ed3f8f46906547a0001525fc2628951c0c93fc0c82a0b5478810fc3993b0fa6f87e9018d13fa172170f481c59caeb367ecc0dfcb561dac75ab92c810d1936899042ac87a000022084108001525fe06415, 0x1362294da5f1d62280017f1a23e9a42422709f82642e2ac3999b3f6512a38fec2f0b8a6173806836fca11c25874186190315a4d197493328a59cbf26a7f20ec5f2ec6e083d1d8001523993b0fa6f8a40262893f40c947298, 0x520cd9018a351c9914c08a81026df4be84721b8b520a0a47b55634607060cb3bc86449a95e0181820e00025830660c002310a41480023147a1b83700036073cfab7d136000bfa3582492d498a781a5ad211381b8f99fa3a0, 0x1f4a253b37c3f4a419b3f640628c191fd4c81714c348476988b79a36360e18ab1326a60d3508a1821e830a065a4db81d96a0008d60938a182002243291140011a97f1a23987d2622d69089c27e1b813217156824a2d449fa, 0x4fd1e0f40000c82628951c344730fa3fa9914c2766f87e9483367ec3d0b5a422d47b612a3b4c44fd4523c11460c450008ad1498da8a000b9c0341b846fc91d8002ff0e8ae1ed0005fc7a16b4844e13f04c85c558730d1]
private def sub_c_0_1 : List Nat := [0x5fc262894eb038b394726aa30688e61f49914c42e1e80191d92151b09592b1a25c7b4bc07d26c9092a40f1023a8b5a494e81f93f93e352c55ea3a31c2728d045b2d4cf97b083164610ba9a663e698000dc52ea0c9d16a, 0x1cc3e8fea645300191d92151b09592b1a2f06483e93631a9fda403132ac0dfcb178a85d57e8310005fd1aa988750ba17c320c2171211382ac9f96940c38cba60928b6dc0c41db465207c818800890cb1480003f47f1bf27f, 0x3087c62a0ed136d191ca0a521054b58384fcdc4e30310005fd1ac2e308370964122dd0317aaee520001f29f26ae3b5b5b201f4908003e55123f101a0062e15076b6d3e40002628951c0c8451a64eb038ae96728e4d5460d1, 0x1140000734b0d60000882504a001d8a0d41cef81c00082c010020004628f4358320005fc5484c512a38688e61f47f53229885c0c8452755190389a9472ce574d30314c45bcd1a3c112c0dfbbf91702758da42648c5d9b12c, 0x51c0e1030257861ac453f3442ecdfb0044c4990d30a25502c8e33f91709e60713528ea84f9b484443d1860f4000905e43ce4147d152222542001fc0896a68880000e60c7180000e6986980024e49a9244d800424841113cd, 0x530cd9fb1b0048f01030257861ac453f31e84d0a316963ac5d2a16e302fe4eb1bd704a94e1995112fe1aa0f4000960c09810009609a13400094482a5013693818bee0990ba17bf141e398688fa66c170fe83259a091e0289, 0x5ecbb8b48003f42759c1476f89d546afa4fe6c07a00052213144a8e1f4398688310183d0fd09d67051dbe27551abe93f9b006200128a502fe4142aa4e098170688e61f47f418bf17dc0c9668044c50ba17a0f512a381c00c, 0x682d20b799538cc6d522a1062000391837cea84003f41e6b84e30001f4130688e63fa0c48f004512a38062625223d19b3f63605a490a6426a51d8d28d39e6751e1bd0005fc82a4d4950b94e9920fa4d98db6b2585b8fab32, 0x32c60c122dc37a0012c19632c000730d11f4a459b3f6098a24a39d481c9e4b480049ca442628951c344730fa3fa9921742f5300c48f3f17dc0100620f4c44847a3367ec6c0b49bd67103851a754f23013b3f93acbf98d15a, 0x3a11a0581a18c5e9291970002a5e2c0c82a0b5478814921383f02179830a2d9234b8ca8cb923000960cb9970008f42704e000f9c56909542af0003f41e6169508004b0630c600020aa253e42e85e171f8bee41e0c9522a5, 0x318af21705c30631d6d2ac0c618c002310c618c002352fe48cb5c12496a4c5384a04207606a6e7984e0cbb008ca4f063a9b50e95d2b1c02f85f52fa9250479c638002fe2b904ba45985598000001cc01660002069f84087e, 0x5403013a921874c546393c4263060641505ae3547853182002054485e24f0002354825fd4c0610b8148c1a745840b6090822150312e28f27020524a540fc2b89d1a901eac96d8f227cd48638000f43e93ab547e8c55e2bc0, 0x98a247a336360fd890a8e3fa9914c27c26ace2072754f2301fcafe26c569a0b4832a7d4de91e0a8c660406371682829aa42789c8608002de344730fa4c413144a6485c818318c10c600054a980c2a25f28d11cc3e9322ac, 0x5fc7f61711e407020b39492ea68d8bb0c7f29d45f17d548828aab8b5fe2b8be80049c9352509b2fea2451a9885d0e830ac80a6e35c5a1315c4f1809552fa001be28d6fcc68faa9d324dac6380049a929270d11cc3e931291, 0x63431d4e9920fa4d851b156d6bf84497d7e2fb81c20f064a91051552d0b4c12025780f0c35a06114f20d31f3114000bfa4d49426c908d11cc3e8262894c83058d1925223d19b3f653adacfaa6262a2249f9b018e28c3e936, 0x62f150baafd18e000bfa4e49a929449675301855643a0b90b90185371a84c9e15568c3c57725c56462a08b1518e0012517f8224b98a8c10005fc82a514a0938730d11f4a44262891e8cd8d83f6242a393242e85e171310c1, 0x270610bea172163c92a025742f240a86b418d9de32073180014c06187417217184314b68be80049ca621d2894c8305a419518e28c5c37c6069d46380020a154bfb367ec7f544a645fc59c63b7c4eaa318617062a50181bf9, 0x7c0f80017f690dac971a60005fc2628951c2291dc25008478730d11f4a447a336360fd8908314c8c68c907d26c31cc63486d64b86380048294cbfa4e4a2935282985128ee12c3a7cce80730d11f4cda170f51ec971ea3a3, 0x98a247a336360fd89083151c7f53205c5310b84500447647a12c3a0c231d3e1350a8ce20707a4ea9e4600be7f2bf89b31928a698ca98c558aa82982404ae35c5aec0d684cfb0ae4120f89e2b477c60c9f0f26a422800231, 0x6f8cda1d061182d20caaac618adc29970716b18350250d61ac000110d41a80023d0d41a80004c5123e8688e65223d19b3f62d2228eb27981c4d546a6439e6751e0c700041528a4d4949412709b2fe15520a531cc3447d291, 0x33a8f06380049a9282aa896f828c44c08548829c5a0678075dab3171da2280024a062a442628951c344730fa3fa9914c0f466cfd8b488a3aca353cb7c81c28c9a8c74770961d06b318d21ccc110d60012710549a92928a50, 0x518786073c02ce75d58c3c2d24fc448f46065bcd1bf713a9099b1f13ec6c59c8c7000344730fa4c48f18a8f48a45a4000e61a2a697c3f41e8000688e61f413144a8e0d60193100c23ca61503e95227f53237c3f4cd9fb08a, 0x49c344730fa098a254706b00c9880611e530a81f49fd4c831c9a98b671038fd07a4ea9e4453f93ae6755296f32ad504500080a62cc58002fe155271050d6fa4a50d11cc3e82628951c01931298540031f42913fa99063a75, 0x780971588242470f0271f658cd64c30c7000960cc12300093882a4d494154730d11f4a44262896f87e99b3f6146a38358064c4a61501fd4c8170ce96f478c4c9abf981c1e9aa195548a9505183048e2d6d20624631c00055, 0x2de68dfbbf9170275212a43e2555a30f11e4971dc9382469518d1bf204df41880049493482a4e114344730fa098a254706b00c9894c2a0018fa1f48315227f53242e6f828cfd20366cfd86393f113021a42a4414e2d0310a, 0x52c3b80025831e31c0006b83802130c171140020b0020d60002628906251d3b40e4ea0c40024d2fe93882a414a6344730fa098a254706b00c9894c2a0018fa1f48315227f53242e11431d3aa8c81c4d4b396927e2247a303, 0x218001eebdf0ccf98813be75443c5eaaa2465ad478d825247605a604c61fccd108510418c600010a21df310277c9f88796b24621c0040c01e9f83f081246001d43a943e408002321b80612aa5c12d0302425f276a4cf38ee, 0x8aef99debe703a2662da8f4fc1289c07e31ea893b94c1548c92914e12c41e05c621540003f0a84081580e2784685b0a827a3827c14c98f000171610dc0d70b84398f69e224438007caa24c610915a43057aea31e0020190c, 0x3182ccd18b534e43d851231bc5ad2928f5386806c10653c4a4842058161fd4387f000f954485c82e37464a61838998d19a749eac92015a67c2a80005c5850b8590870323c1df0870008384bbe777a0644c8aa51e0b40c800, 0x14ea3c2cc120209783f0eb0b02b0a68100001703596f1c0b09efbdd18e370332321dc21c553e67504083f90e1b09f84096b1561f8228de27702c0d2473cc3292cab30f02ac00258260378002321b81ac703e601040804bbe, 0x6607689f374156001f31027baf7c3306b0b8ef9d50b13942f5a7abd1122b00005c0d65bc702c27baf7c330c9154b484293f69e2ac00011092124002582e41640040c090a14539290b0001efbdd18e370558c612902c2296b, 0x100001190dc4fca54408960fc4ec4b0000201703596f1c0b09efbdd18e3703342e18d02c2c27e4b8a544096b2f6924230f10fc48c6f0820b27014a2461b28dc24a83156f98043a8204024d19a71582c8d0a4f57a2f44f3e1, 0xe4121432a616616000072154120003df7ba31c358e02def954485c584040558968181202c0a70fe3c08490c1542b4428af69eba8448100008c82e06b2de381613e6204439df10f10021c3f87f00102c6e0184c691130080, 0x444d4d5940839e2c9c13be08c72941846000960c2846000900ad33e03400035be511468deebdf0cc170638dc02040d3f0812d65ec3f0de258b492005801269cad33e2dc0742340b034318bd25202000035be511468c7005c, 0x7be1982e42e020b196d1841b840d3f25c2d65ec7c0460e41202c2a60fe888a1010001016234162565616907f0001acb7bdd7be1982e0105b50b8c21972dc37081a7e2d65ec960e058c9707c2497ca228d180934e06969142, 0xa83b55f3206da17c851fb79021c0023d0be17c00447404200003756624f83f8004bd048a5a49102f99eebdf0cc172171423b0f85d58bd3409cc232b31322c824058000039a2848000ef1de95608c001f288a0d6380b7bdd, 0x154001f288a0d7020d196f512354768096d669ce7880400df4048007ca2283596f1c08da04249346f75ef8660b90b84f0f854e3c4bf1f20fe374049a739edf4ff08071821d8b91e640ba03d0870001707c2a77caa2617454, 0x4c305e17058158264593be090680ab2731b00012f4122962094c0617ca228358e02def75ef8665121711b13f81021c04b57406801b58aa156d29a415e2c2f15399816b8728e1add6f46cc5600080b114b98ab00111a02931, 0x1b81adf2a894f6a600806184b08e10a654c305c451a37bb0b844c081b03ace53ab77c760590ac158000d39cf7043ac0006b27e2252f19782448c4116a2968dc248104fc2043f0214929706e3e55129ed4c06184b08e10a65, 0x5129ed4c06184b08e10a654c305cd388a346380b7bdd85c2b11b1d81b0eac4c8b2394d3c9616e090068560002968dc24bdd7be1982e1423b0f845eab32584f96eb4f61e3c86c0004bc65e091231045a8a5a370929f924a5c, 0x7be4197a0ee17a278840ee000039a490800065dee8ac0b23780827e1021f810a497ca2283596f85c2645934f2581207710600068d2033d1dc001a7b0f1e23600027e102978cbc122d452d228100fc08491a4910497035be5, 0x84708532a6182ef98811a711468def8660b90b87713e394eaddf1d8164acc5e89e734420e581a52a684770004b89f8cb86b1c05be170d81dc5b87700085c1acb78e04fc9706c12c32ef74560591bc0404087e042925f288a, 0x20c438ab12c27c9cc75858340ef8591a152a9c44aa32194b847c37b1f913588afb26616000249102172172b31322c82410e0002045e89e210418003dd158378cb96a0209f84087e0429252f4121b81adf2a894f6a6030c25, 0x5d62b00044388e27c4f8006d6d2055095000128d0bbe34455d3988200097835be55129ed4c0100c309611c214ca9860bbe6204228d18e07baf7c3342e1b865d3f25c82420840a490fc084b514b46e2b06f0591dc2249fc08, 0xd64fc8316b27c16041a7d094f9445408112f746393885c61144a7b53018612c2384299530c177cc4087016f0cc1714aa7108a7984a267464329618f80123706e000258f96173641e2c448f09513ec0c561531b800205448, 0x1ba681df0dc0002042c2491069f43f04a2d6f944506b810f7dee8c72710b8c22894f6a600806184b08e10a654c305df31023461982e13e1d62094aa711b8114f309428499d1935c194025618f8194001efa490202043f021, 0x4f6a600806184b08e10a654c305df31023463adae0091dc700d097a4e0ef8631a28169cc6c8090002042c2491069f4b587e01e129efbdd18e4e2171840201982e2954e2114f30944ce8c9290f810e36d618b24e637077000, 0x18f0b8c22894f6a6030c2584708532a6182ef98810e02de48d4a8ee08a72cf32426c8db13391d1e2c70770001021f82516b342ef8e51a252e48c000810b092441a7d2d61f80784a7ca22835c08112f7dee8c72710b8c2289, 0xfc0842516b7ca22835c08112f7dee8c785c61144a7b53018612c2384299530c177cc409d41a32de114e59e677cea9b2a944ce2f4da01961221e26b7b012000048810b092441a7d0201f81084a2d6f944506b810225efbdd, 0x2042c2491069f4b587e01e129f288a0d7021efbdd18e4e2171845129ed4c0100c309611c214ca9860bbe675068cb78660b85087700952a700bd27018d02c950d04d05f8f92c30fe3c4048001dc0244085849220d3e810, 0x19502c0e2a34f08d10496c7985401b9c11d829c6d0090000441b8370001f9f33a877cea8c79ff6c8328002987baf7e1d43c78b0f8438c600081a200870008f4110220001ac9f8107baf7c330814921f8108ca01241887009, 0x2d61f80784a49219a171c02f411d4a0942549a11b0d82847649f1236d80684f10e02c001efbdd0b031c9c42e3081adf2a894f6a600806184b08e10a654c305cb780951e0b42502202c1fa1e0c687c82843bc847e2a102056, 0x34e228d18e02def75ef8660b90b82c18427031c048d71025ad2487e106128078214fa0594aa7108a7984a2674643606d9cb48aef9d501c21e475618090005bc7001c6cac71df0f2038000b78e06cac707801c0002053ea38, 0x2fe3442628928e3981886b27ed053d88a34673e258fa67080cd3b7d3ea0262dc0e4d24848f1c864a3ac6fbbe1b842d05a9768652c0780001215c751034dc4e0048000d6f9544a7b53004030c2584708532a6182ef98813a8, 0x27e225a09a75fc03d5213c0c20400b9605a414da115601e000bfa8f4922b840a980b881830aa62149709c25402a9f40b3e318516ccca324d005cf329402e0000884102c0014c2890c299047aac020001289054a692926855, 0x82e42530c1c4cc4785f121180b9416800462100200002fea60308660b90b8ab1613dab481100034e5bcd1afe6a8fc0fab7d03800126a4e4945fc18a7b098a24a3c0e1803e8688e667023c9086b4c4f75ef8664c81714c42e, 0x200011a97f1f43986882d2d704925a8b52629c2501d4dc1051726411e51d353380a49a5f33e708ca602e43a0c2a80ae121180ac89e0ae426061790180008f4210410002a6064150800b516a8f11e51d24a6a15c05df3c16, 0x7ba13144a6453051c47c4b6710390187a4ea9a46000f038de1a09958a4041521d5706d802c80f0009392504c530a24a3c0e4d203d3a8e61f40c43588a4f623e258d167080c3d0c0038de0caa627baf7e1702202006029b42, 0x49c03c18a7b2422288f0d11cc3e835a62098a25322986710385187a4ea9a46001068269cb7afe26cfc18d054633021aa1953ea18dc5a0a0a6a909e2720200009f95a70abf8d38100009382a9051a23987d0310d69893d88a, 0x49426e1720a2aae2d810ae038000bfa4a49a9394496726a9893229834e5bcd1a3c11273e0431a3241f49b2fd89a30dbe9f56da0615220a2bce35a41fe0300012524d49c5fe1d06155814dc6a133fc4f1a415e03000126a4a, 0x98a25320310d69880781026a0609fc5262a03c0024a49a9381888a098a240816726a03d3d9211a23987d06b4c4f75efa645300607a3344ea9a4600be32adf1c28a339ec68bc136038a909e0c64269c9c6853030000bfa4d, 0x3f42757d07a4ead602600001e3e8730d14c44fe290317bca25f3c172129853641c23c1080001c05ac541880080b114bb82d00100e228e80380020b00400a008dd9670205759b09d5f4bec5f018001114d68100003e8730d1, 0xae0004da4e606d204f0580008d4bf9051a803c168d11cc3e82627b24214845167376f740c07a4ea9a45f0c06b0f9c51afd2f069d8d1cf0ac4f0aa99e2bc6b99e8570006c6093833ae158001367e0c682900005a040aeb36, 0x15a2f8319c63785a1fba8663a15c0040a890b98318000aa5fd2724d1a23987d00f0301086a02d098f7dee88a4f6478dd9672421482b9691e82254fc0839e69d8d1920fabf62a44d6727d5b68581bc509b5b173f67f87c32e, 0x1cc34516bde5127f5f3c1682e42530c1c23c9b0b7c5230c3d19a0ad17c18ce31e47eefe58b88300015c408570005fc2a9472908b44080020a5fc688e61f403c0c0420ae8b5ef2893faf9e0b9094c30708f26c2de6187a334, 0x5dc8d83f9f1184000e38921282a4001050aa20c078a77ba228541ae3aaf9ce389212829c001050aa678e43dd1146b8ea9bb896e045400020a1544180f020a38ea3e73906784a3ee378791c08a70006ee25b811280002a8fa, 0x4c44784180f37712c908a97cef99de894184a608108f0aec147a1951122d459bf834ed2804b0a40716dbd89e5f43791b1994649a0430090009352524e0aa5fc9f13f8a49000d33d2f069c6f38351a70d8cbc58a85f57aa5c, 0x694a690196f0fed509988939ea918c82031caa8be8f84b80240009b2fe93926bdf13cf9c632987ba198ca84e548ad8430de1f05f52e0ca000f75ef8660d6fd079aaa10c0004d97f49c934730a77ba1ac4527b7be198688fa, 0x20a94128a4e246a5422c0b026a512c97c4fa72ddf1a0394a5c4a0001369282a97f20a9392680f10622854be677af9d3d9218966ec8f0d11cc3e835a627baf7c330a711e0702b8941840243d27517c301bd13c13cc25770ca, 0x4a6f98813e71285b9d421f18ca61eebdf0cc1ac22c0b08e04c48a6746491c838db46e309520610450ed5625487c0acd0087756ef9f18bb40eaa9ca8f91a00000882b056001273e7530f99de995112fe06c0c200093525055, 0x4d22f97da4067e328b7b541127e1520090009292825149a414bfa4e1a23987d06b4c4229eebdf14e20c4780f0382a5f33e7204024b70941a0a542386f3429a1df0c2340a912a0220120002aa504949352d17f49c94482a41, 0x494934ec1b352e1bc0017f49c945251054a093529be6750f9dee8597be1981117d4a85a8d9be1368a50099e73b302d4a8302540c00017f1369382a88301e228dd8d11cc3e835a627baf7c5388f038024a133613cbe83d275, 0x57aa98be89e17a42cb52798b6f09828e43a5149898df000939f3a9832a225fc2361b40008289b4a2f9c633dd0b2f7c3306b060a91fc06f7c26bde78d016eb1a2d8e41b00014c0617baf7de2bcf10eb8a1f43c1a00002a905, 0x11e03c0e3e71b037cd9a542700892e2a41b40880024a4b49384da5320a9352885501e20c0e08f14e344730fa0d6988048d87ce171f3102750f742cbdf0cc15df0bab35e6d06829402702d230452543651926846e2c46d2a4, 0x11e03c0e0571a2f743588a4f6478ddc4b2420242c8222129a4e389264a241469cf2786c4eb8d860b148663603000240040380b1186612d61e330003f849ed6c390d80004152717f49af74048591a23987d06b4c4f7c53883, 0x49a9281100f106070688e61f49884780951cf9d4c0a7548185563e677a750082754f205c27b880440011e84f09e0004180951cf9d4c08f01e070538d11cc3e9312a40c2750feaaa58c274b7c524f23d01100020a15453883, 0x5310ea190048a85fa0892e3da921899904a83d47b25c746610be815340d6d74a7d27c70d7aaee6627cdc486709ef69b39c51b0000088670ce0011e8670ce000418093a8344730fa3fa23c2ba62044c149fc526260880024e, 0xae0880223b23c6ee25c2562e5fa1d0618a83b46c3055709d4602792787e84ea13694becafafd350e0ce80df1ea05d5538809e0880024d5310ea1925c65a5f507ae95d837c002414a6414bf855494935272507ccef5f3c2f, 0x1ea3d92e3d47464e0c221735495162ba152805487a7d4d07980a80046210c2180049c9352513c530a9030a7255405c27b8802e0008285549a929270d11cc3e84180951cf9d4c00f03823c53a39242f99dec2f3a87f40802d, 0x25c8ee1281700015482a414a25fd2724a4a694126883012a39f385c530f99de9d41a23987d1fd01e0405388f0388e4908227ee4bcc6b365f41e93a8c027805d31004476e808f1bb8962fa12bfd8744cd8c9d0086e0cb8354, 0xec000829700ec08800262112fe18a8150009388285701e3e8730d11060b4048103faa38ea3e7530054ca8170440111d91e37712e12b171da360c83342e002400262112fe1898220005fdf3bf725ecd97d1fa0f4d29b6c52, 0x47608a128220004152709b4a01552524d4a2f9d4c43a32a03d4481005af98048fa1cc345d00220ec20d368b735516d4a0ef02674e05a7d08b174110006aa7e99b35328220c000552fe03c0802d0123e87329a724500fd355, 0x4306ad35c2d796a5216208026b66058d91be00082a4d4941554481005a071632c8054a91e28b840ca941c8667109d41e2b714e0011883c0780011882a0540003d2756b07e99b1cd0ec00007be75120b40e0091f439868815, 0xaa935253e753013a1e0095130951d8421a23987d26201e041f33bd3fa15d828f417008552afa87a5861f25410ef15e602a4146f9e43d00d4825df39e1bee7400bca43c6b113a9561c11448c0b00200120a4d494969299f9, 0x49a9292701005a070fe8c160abe15b8b82e0be9552c82820ac4886a07ae21bd04f07a0000883d07a0000734d122000688e61f4025f3a8901e0b4080760447f42bc25476988213051e828cb7b4a14e004008004a25fd27105, 0x305a0b9090849860e11e7f69b0c316f63a1c8b6c4f5e60040024e2720242b80f1f439868be7530a24168100441d800c3a0c20f47a86a60ad2851801000154bf94025c20c3500005a0706083d60a28c1e80020a9452804b, 0x27293926a4a136e089f33e5ec4cd773323ead29b58a313c3e0fd9fe60aaa96538c15c17de403d000344730fa01203def02d0d60700aa7b242228dd8420ae249349691e8c14e79a715e30d8d30a0fa088000091f4398689fd, 0x20002a97f0d6989ee8ca5489e4a103066c0c0001054a29389c81b4a0f9c2e3e677a409ef01c05a9ec2906b02a228dda627bef743316f47869e041cf6346483e83d2dc6784a2da1a03199282133e13878b6507a000bf855, 0x614b686e021412f30108007ecfdc978765f40c0001050aa5fc4da4e01215c078fa1cc34400bdf7baf783588a4f60701684223c4840a8227ccf9dde83d5343d03d2756b028c1802a414678d72b867e138a13c84f22b84f307, 0x414bf89b49c93407a8905aa60008091f439868bdf7ba1ac4527b18e1982c8de084478dd92166ccfc4f16f34ebe95b07a4ea2f8600616b0084fdb620420004da4d2fe93882a510cc1721720615cb948525c27061063a54, 0x2be8f807af35c269c10af6044002218b9042001271397e8225fc23601e0022b13f8a4c4c048001a23987d00900203df3c1682e424110424c2fd897c1c67e478b7a6c0020000080901e3e8730d1512070168300d60840a80f, 0xb8d8ec54084001f2be77f88f8a08cf044c412d8857de8cdf595f82cc6c079865c2c744e8211f8c09abc0707a001f2be782cff0679410128f9f78722db13c110e0222bcdfd822000f95f3c4f2da1ca0b3fc19e50404beb, 0x7caf9e0b3eb2b41a8d81a76761a8003e57cf059f595a7e0fbdbb08507ad119789d346bfd2786a000fbdf2be782cfd0f8af372068c1e80047cff1f7be57cf059f58cf2820898808507a4458e8428a815c1100022608572857, 0x82cd10f8b466cc4cc4880047cff1f7be57cf059f59367e05683806a2dac484288a6887c5a33662661a80023e7f8fbdf2be782c3dc4eaff7f62cc418d3114001fc0897e81d84b88569e20c0041660232627b1b5c64443b000, 0x1a91f3fc7def95f3c161431492028a68e3dcf8b641420003523e7f8fbdf2be782cfac488f71142143db103acd48bc29d0fac6c470f3226d3d92c08142000738d35fa2380044780b01a218a10f6239a887b000fbdf2be7, 0x7c0240eb26f3c2de9ab0b91940012c1741720011f3fc7def95f3c167d61aa27a5b0f6284eb3522f0a743e93611c29d8e8f76c8d98f886a0004ccbaafd14e001883501ee284003e57cefac350a10e45b5991b0660bd04e86a, 0x222b858dbf819400000a3e7d6464653122f037c6500027293800beb2323dd1f3fc7def95f3c167c43edf029d0fa9bc6836b3e23cd87c0839edf5928e71be0012c1931a00009ca4e0aa41400beb2323dc71a3e7f8f887dbe5, 0x47d0594508a7c4f807391123e3f215b1b360fe0b7a9d672169798704de895d781f58aa983001f0000d426a8f03e07c0023d09a134003fc47cf95f3c16514fbc212ff1a62cc418df0000051f3fc7def95f3c16194c41fc842, 0x47a1a4348007defad80ae52661f58f0df000fac8c8f747cff1f7bf9042b962a44d80ed5c1a800002f95f386a12e3292da3e7f8fbe0b3eb1be07d8ec5430c15d8d81f0004e400bef7f8f95f386a12e3292d8df7f28cdf5821, 0x1c63dc6f8e785607c003eb232f95f389747cfbe0b0351be2cd7fc528ac3986f80049cf95f389747cff1f7c167c0f8834beb8a82cd8f05a0fa9bd128d01c81361cc3075f0e830a20864b7dd2ae91cc001612a90c039000231, 0x34001f7a3e7caf9dfdbfc82cfac0d2ff5e6fe4108e02dec4d7b30a81073c9b0708a8c640d0007caf9e2796d7defac738d31f8a199ec07360524740007def95f38e31ef1401a8e7856328000017caf9c350977de3292d81f, 0x1d00009ca4e0aa5fc00beb044068fe3fc7c43edf001f288d58740004b04c80f800002ff1f2be782cfac3509703e5b6278ca1d0068d81a78a0cedfcc5627f1498981a000fbd1f3e57cefee0b3eb03468d7995a8acbd970821, 0x80eb85928ca4b637db30ef0004e5270552fe005f58220347f1f2be782c7d5ff8a547cff1f7be21f6f822b111690b940f9448a901db5b5653a7598c8ee0004e5270017d60880d1fc7caf9e0b1f57f8f887d8e86904fe29353, 0x7d6ff11f022034ffcfa9fc1d0758770970e4215b231253a068000e8002fac1101a3f8ffc528ee1de3b80002247cff1f7be57cf059fc8ef1ce34e158e35c2fe0598761de001f59d67f20891f3fc7def95f3c165cb152268b3, 0x1900009ca4e002f95f387212efbe0b3e21f6fadb245230ca75a40916cc3207e31e190000648dd82cdcd2ec498ad1487727b2b4c09a38a51dc0006ec491920691f0e87f470993b012823b8000f719ed1874000002f95f3c16, 0x64ad447e0c8001148b7b331ee001f2be710a1c84bbef82cfacf89f51e63bd8798653ada07a0007d6f95f3c163eafbcf888512f020e7b981de00000be57ce214390977df059f58c83e27d479b66266619a30c961f020e7b98, 0x7c03e62916f53a3dda43520de510691cf7b2951bc1ba1a4000828017de069ef3e57ce320498850e425deec166c90242cc08800d45888fc1f2000828017caf9c4287212e069ef3dd7df059f58c80b30007a0f7812356041cf, 0x3ea3bc7a0862143746484e1a4e01f81a7664218003526ec5e0690002fe1548281a7ba50800be57ce1c84bbde7df058640931a47c47a366800164640000aa4e4bfa4e20a005f581a7ba508643ff7caf9c4287212f059f10fb, 0x3627edc689a00101623c430ea269a7875000d45888fc2060000d3de002fbdf2be782c6186a8fa000f95f388512efbe0b3eb1ba3262493f810cbcd18eb1f20004d93949c935250f8034f7c4f0017caf9c4287212f059f5be2, 0x82c3e47d103811025cb0751985bc4f0f86201646f2f7190000bf89b0aa4152724a49a005f2be70e425df78850f6069eebdf0ccf7a0b3e27c05086409e10c3e47d10328b02225aba8121d46644907c5bc493ad5eede5129d7, 0x10cfbc6e8c91349001eaf334e268000017caf9c648dd7d7058fabef3e2fd04333168e68cad2f31340008281a7ba005f2be712e2144d0c81e82186ec536e8164430001364e5271052fe26800be57ce21439097034f75efbef, 0x3eafbcf88c81a40f5a395a07a001f2be782c3cdf59f57de7c627a5b1a473d8798653ada069000134005f7be57cf058998d328a9001ec4f4b6c4464000002fadf2be782c7d5fa08607abccd383d000005f5be57cf058fabf4, 0x3eafbcf8b68206a760430f1f4000640017caf9c0d3de07a248b6beb82c7d5f79f126659db41780fabf99d0a31a400000be57ce0f4b689a7d7058fabef3e22180d3de26c1c1b44540a8a10921041900004d0017d6f95f3c16, 0x134000ad1f568e3200040728b05a0444a3469307703d1e6fd064a3e1d0a3193bf9282ba1808ad13400000be57cf05879beb3eafbcf881a7bc2681e96d190349a3a5b1f45d4c3093672c3cbc1cf27a0f4003e57cf05879beb, 0x50cc08738705ca418000850e49edef09a82d020798f461e348c31041f44000040588f00cc3b6863c4007d0001a40046900080c730ee1e365034800416810516038dd193128ba9a34983b9fa09a4f67d4643475e64d839368, 0x4cc429ff9130c81c187b025fa2394e9541f442d0190e00039cddb1e0c81c19d10b000b9537911208f946910a0006c0eb1cf34e424848003ea7f1bb9090010222594580effc320706d0bf4f8a03376de48380028b01c3944f, 0x60442caa10900105d30a6681101d8796f53a41d8931e7e03f08208e6d034884be07caf74871232521588380046a4142b056000414dc929000154f092300112c87086650485d690e000154ee92100105881c0828a1ee0ba61, 0x82d02039085201024c329d1f4da0888a520e400004174c299a0414580e419879862dea74838973d84257290a62439c823f0086bf4692bb7c0f941f129246e942b1070001541f03e00015421843000418a2c077fe190382fd, 0x13c4900024e1362784f00082d149fc16f53a97485b68124295ffb79604490519355f24380001c1fc3519a90b0009edef09a82d021a790753a295b410a00026a0b40828b01cb6c4f50c418d18a54bad1cad1090009edef09a, 0x1151420542140013dbde82c424851861aa424001004f626a0b40721444c88b1e5ca1f485000200f7a25a7b7baf7c4d4168105160390a4b64389212b25a4c0850002729391b1300005fc2a94225a000bf8de256001a3301]
private def sub_c_0_2 : List Nat := [0xe45b627a861d068c84af37eefe404931000b8d709112120004d41628b01def27b200425fa0f33ea428873682db13d430c8346bcc8000082c5160387d26c41d8125b21c00225c168105160397530c24c2a28662a4288210a, 0x6cc22c0007713a1dc0040580d10c3b88b6a01dc004167e84c47990003426a0414580e50884ae81e82b4a400082c3e0718cf1d0cdd2d9a31984eca1000264bddfa13b00033c71b33264001271391f03e000100135058a2c07, 0x212216048cc30c5bca712f7ecbdca700010a06a0b366142c74a09115d02b5f586a3f8538000777ee274458854b6530a680082c4ccba9865ead90b694c0004004d41628afd0799312901ddfb88b4b66187431b290001fb89d, 0x29c0020b1003e23f04d40828b01c3916d50c68d2ec527f44c5718cf2900003944f6024c40009a28a400a416d89e4c4a68e87f6400000e71f8cc4a68002904004d4168105160394d284539fc3fb1ce445feb1b290000a6c16, 0x80f131bc8925eadcd2d94e00105a24c091245bdbc94c001058801f11f826a0414580e520a714c290000a80777ee27442a5b298c74a60007f705971885812330c316f63a4bdfb2f72a00020b0f81c633c7bb4f812fe92db01, 0x4770961d1001ea0c58a37c1565200013949c3d47a80020a5c08000028b01e0b4081344007e1f1290f793dc4b406530a70e02de69cd190a21cd54189352a0a198f09a000ffc3833a2a00020b4082007c4a43de89680ca6145, 0x2b0df97e15c2bc002229b82b8002231642b0000aa93e69e55c000552fe4f89f0002fe4b0aa800002ca0a63141a845cc90aa156c9d322fc3ac2013e35a29c0020191722e0003d275628530003e77ca00544a98406801cd9f1, 0x28a5787016f346348a63141a82a855afc4f8d54b496c4f645c5c2e82bc000b7b551c0004fa9a72d6d699cbf02d80014e9926285ac0024e32a5a4003e77caa254c06b00c8ee12c3a2005387ab9b6aa27c4027c26a55da3bf0, 0x6ecdb3852d80004d3e77caa3000a89896a60a29482bc3f9940e00d68ecfd4258744007a95768c4bca0b532bc0004d3e77caa3000a89896a60af01c05aca07023b84b0e8800f56aa5780009a7cea2625be551852000a98, 0x7e3e94e97a6d044052c5b2f62c8923022c05ec0017f2c05800009b1642c80040a890bc0bd80027244088000036941b517a00012c1f83f0000441f83f000d19b31742ee0009792b7ba5d0001052dc5cc000010a83b58c172, 0x5125d1b30f83f4f75d592d30ac59c18ab30e000829b330a000829a02fa0012717f4a85f00017f08c1180009a7cea25f2c4b5183f8b92032bc5b1f33bd28b01d989732ee3e0fd3df7ba1ad3d9020cc27889911128ab9a783e, 0x7f0c0cc98006cccddfe98f7ba630001732aacc4c3800134f9d44be5896a30af16c7cc516038fe4065c8bd8462aa4f8be3732fa61cc636666eff4c7bdd2f60008285931e001f3a893f4f7deebab13c6157d98c000f9df2801, 0x5ec7a8f60003d4798f67aa3d4002534823d87b000134f9d44be5896a30af16c0025160397b6f2e6c0e02d13e800b93186aa2a85598731864c35c567f0be0bd800282041c1993000630c988b020becc60007be1ac4f456, 0x1fc351c2b791565a58a17b3e3148c61875f29f1ac09f32a9ecfa96b6d03d800117116ba0ca8001da6198a18c000f9df2801512ca00e385156c514c0fe6f25a46a06b47645e12b2725cfe57cae84f827dac17b0005fc9712e, 0x33200016935316cd5019fa6cc5b80017f20a4b0960002585b99792c000578bd9953305780024a49aa50cc00009674cca8004a26a8bd80049c4153695e0005fc2a9402800004d3e77caa3000a89896a60a295e2d83d99401c, 0x5d49f18c0ab340684000aa0f4be0d00007cef9544a9833a42cb499f00045c6a0015d0fddfc8b862cc145519d000f9df2a895301e84f9990383f86a10b6b05a53e2f9334001f3be5002a254c1726300b53e1355f25a49616e, 0x896a307b4080d60191dba084a500af19a2dc3d48592c2e46a8cc8aa156cd1000806d0268003e77ca00544a9833e5c8d09692586a8b73181542ad9a200100da0b70000025e03e9363246898c1aa0000b53e1355fc68800001, 0x156f9d4c1a02d2cd04020000b12d461aa134f99de8f61e21aca2c07376041fe99f67e1498d14119e2418830227c684000640e0ce4cf80005a4d5a0999000938f516e00092926aee1ec0009ca4e1e23c40009a7ccf9d44be5, 0x6e46bc0024d20a5a8b500020aa40d680082c00c030aa156f9d4c1a02d2cd04009a7ccef4b7005896a30d51721e21ae039a16826acae9ac67ed69fb1b01c6241f831d11c6840024e3dc6b00024a49ae2cd580082c00c030aa, 0x105802803896a30031aa2e4269f33bd1ecf9c2e29828b01c550ab3405a59a2002dc200cc9a12aa6b4c22b43765a81f9ab35e6b1ad1b32d8684004167ce00c02a3b84a6cdea1b8366000259d13700002a9d23660012801b, 0x2f8e8cd49af000414d49a9000905271af35e000f71ef3d67a9f21af00105802803896a30031aa134f99de8f61e2f9d4c06b034516039a16300b53e135316be4b4b354067e8993167f2504eb2e360239caa93e624ffccf9a1, 0x200ef47b42685001816a7c26a62cd7b9b13e5b8dc8ab2b8d80eb0806fc6e40005c356bf1051b38546e01f2b4372000bf953370002054485de6cc0006b82cf9c01805477094803e6740579fd3bd1ec7e9a9941602254231af, 0x477094d497b7a86bc0019835e04c66c0b19a0012527035e0020b3e6740f9c018054770954644b0d60684d14580e6848015e6503d5fd1b9630d545507a1566bcba3f65f46840006b035059f33a02bcca07abe70060151dc25, 0x77a3d878be7530e80018054770954644b0d60680314580e6a8d094025c7b59417c1eafe8669af2d8ff4d69b96c0d50de9413ac800cfb016244f8d08003f8201b59bd0002a83d0ab70a040c9afa3720020b3e6740f9c01805, 0x518f81f29210c66f800117034c9c7b0e02166f8000f338cc9dfc8f600025c7b3e786e3c8000f01e43c5df8f100094d208f21e40004d40782c1ac028067ccef4788f63420707f0d420845d718215ca190a81a100026a0b3e6, 0x74a18c832191cf0ac929cc74cb0ce8906000938269d1000414121cc0004e492925000275fc81a1343c8789a181101d938f622215dccbeb37e704004473d06fc003f97ee268791a122e6f8049be0004104d0f1343022039be, 0x80e3e0718cf22ebed80a89346f9c9dc504b63308c0001343c878c0713a6f916a2e512418718cf2307483183e452aa1d31d120c00073c2b3a40009c918230000df2897ce8b91689d7ee268790f180e705463e07d608890821, 0x28b01c833de4f712c0e0fe1a84108c2e50fa24052b5a6fc150d3b1e2a0f9c039ad5185b08300080a608a80000c85408c0001343c8789a128b01c831185c642473911208fe1fea89636f9d431060004184d0f21e268604145, 0x6f20b41f0002729387d8fb0010e5d7c3a4270edd6c3e885104e9000134f78c13e73d912c831a1810a30691bf1eae6cdf0007bd12d3d9061343c4d0c0828b01df2a8c1a45c8d50e022244d8f16c35a6080009a1e43c4d0c08, 0x6bc134000660d231cca2df3a60012c1943280009ca4e002f95f3c167e82187983d1e01680d3de7defadf13e08a86182a093508a013791f44a391d784d1c8001f39ec1e43c43183e55074490a203a4a85cd8fb65044c70284, 0x89e4f5628900869bcee00000206803be57d6f884343975f0e9099224de4f4481da0004e4911220004e48f91f0001549ca4e49a005f2be789e3912dc167e82187983d1e01680d3dd7befbdf13e061f0201b31158474c8f84d, 0x500a0002510520a4000110520a4000017ca06835bf410c3cc038f00b4f78f63ef3e2facfac4f4b6550268e453a7698f3110c81c0a2b3a6726ec26800002068038f07def95f5be210c39c6991f3b4744ee0640e0ce4ed000, 0x1e07b1f03e20d23edf2beb0c81c09133a10259c9ab7e67224073b020887461cbaf0c28805fbad56e48c0fb58244000bf81f03e0004d8bf17e001622b50520a0218447d81100004b08811000011088110001050500a000231, 0x3b400000be510c068038f00b41adeebdf7defadf13e08a4618b7a9d5e65b49131e1a647ce91d154cb14ed060244001d6a6f2a824203b593b40015a2b20bc550002310bc1780000103401def0860d7148b7af31245b5f7986, 0x3c0012881e03c0000881e03c000258340680000883406800000be510c068038f00b4f75efbef7d6f89f00e71a647ce91d154c67cee86075a9bc2f07d120ad22a4076b2774001da552a183e8908a901dac9dd000b155487d, 0x7caface8c393a41861d2203a6eb43196a80e30c5fac103ced862212448b31f53c73da784158162f8df0dd016000414dd1ba00012c0b0160009441582b000154f11e100026c620c40000d00f325120fc0e79235ec69c94856, 0x6746ec4937d5ec240158007ca3c02d1ec0ccfbdf581654c0ac10133480bccb69da5881802f3ad02c000828200400002d2a603c179d68630c115203aa90fa241ac82b000b35542d31f11520392b25ad5c0f0007c0f8834bef, 0x22213490bad2463c87890e1f841d890a533e310003e044c871ec886000ca00b0fb73613400001034219f13eb7def7deebde0d601c7d9f53e27b1fa0f309a488ee8160c81c01599f376ce8408d426adf98a9cf02c000a2967, 0x2fe154a2120000f8090be223eebdf69207d4824e2bb623e000259de38a00129920240001f116e776ebc83bea448489db12b00012ce2922000904f59070006f9f009a343020833de896609f39ec7c501defbdd4f65154303e, 0x7efa96e1df18e5a81f8007baf8090bad10c48df120d412ed1f512645877d1184776a511eb1d327487ce5b5f7ae8209300009672ce580020a4e89d00049a9294a9d30009352529728800126a5020a11c238004a649893000, 0x10c481f10661e43c4e883f7da1b1db2097d4784b514418e650dd2c31f0dacb7c526680fc003e27baf7c332240d8499ec2be8b62f4360001362f45e80027249c930000221b03600047a1b0360007c0485eebdf0cc499db1c5, 0x7c01903809333e39cddb3a102351bf090604bd86196d5d41105f9d13a4110003dd7c0485d68867be86c8fbe207eebc363ea448489db03f000480348663c25a8a20c73286e9648f86d65be293340d8001efbdd7c0485d6a1b, 0x17e69df2be27c0d693e1500a8be5acb1e27e411942ea2404845033875a4a48f80049c26c500a00002046a1356342fc003e50b4f81f10697d6241f83024de10d549d1872748308bf5561b0003de3d8f75ef8f07ca169f5be2, 0x1e0fd0739753461b0b68ca5e671804bf91be000113fc1bec74360007d63c1efbdd7bc7b02206c23e6ec492f58a901dac9492f0110003eb23edf8e3c4b64a5247391f000facbc11f38f12d92b126b239d4345423e001f5978, 0xce9bf0812740012704e09c000828b9172001f2beb1e0498910e72ea49c31c076b25e14e87d26c3997b16d1cc000829bc24e000829ae24c000110f03d847cdd810124cf48f800044ff19eb372da3e04528a244000113fc, 0x3e2059fa0f308837c78122360525f00e338cfe604327242e9410a6f2463987300002cfd0799f108847d1722d7d63c06f92236038dfe3e50b4f81f1069432398e62c95a007c5c84e040651cf9ac1cc001bf13a102569a0994, 0x37cf81f103f1ce68cdd83e6f313cfa8df07c000df3e27c0269ef1827ce7b225a7b7baf7c830f21e26860414580ea181f11121c4282692175a2190d8c44b64ac1f9f51be0fc001f11e6fd00b3eb08837c7319f1be001f2beb, 0x7c068d0c0813439cd183f5186d826a898965b01f8001e43c5f3c4f2da6fcc03781eafd150b145e64b82680007c268790f128b01df03e5044f9c318ca262484e083f0004184d0f2343020a2c077bef75ef27b896609f39ec, 0x20c3c8789a181101c318e61c03499422d214398000553c84280028c07e0f84d0f1343021bc0ab6a9148c331d1f04c87300007c0684d0f21e2686041453e2134620001ec3e0718cf66e1340009a28b01c1fa8635af9c1f800, 0x810ca225a2d214e948739964e3e09100007c089f589a1e43c4d094580e4442bae35f638c8f8007cf01c1f1457fa068831a1810269461bf188398888d26508b4853a521ce65938f81cc0002a9d521c001f389a37ea301f01a, 0x8570e4e60615ac310002a63b4180300001f038e1592b000ffccf9220003988fbe07c41a60383e28aff40d1061343c8789a1810311941228965b916a2e8721b4852d174a1848705a01e3100023147a1b43680007c068831a1, 0x3470222596c1a40001f83e20c268789a128b01dfe8c4512f96258d25183807ac562225c98e8f82643100040707c515fe83f1343c8789a11ccf81f13eb0441a48f8c4242481d286375a3f09112b514c6dfc1090b41804e9d1, 0x7c3e0718351944ed88a404b61b18094289a0d40009a343020788f207c0fc620e72ea68c693e57f8088363e763a96c7c0e306a3309d83e000684621a31ce268790f181101d461b61a48b54486321449dc28d2000a30d08c4, 0x1940003e89014ad64620000ccf95f5be27c018d810284401f44809a5942e8638ba000935b18ba00026c5d09a000b8d708b307e001f2be782c5d47383e7f80881ab177f6c75fcc4f5c2bfe2b035000089f2be782c68cba8e7, 0xccf95f3c163465d473c4f2da34979bf416618d7182813cb282c8d2000414bf8590b20006f059666164003e57cf13c1abdd7bf058d1beb7c05d47383e8ac900ad03f175134620ca0c85e137b1925248c2b0d20005b627af6, 0x2b40fc5d09e89ad18f63791be7d45d00006af74739751a4c74c79747caf9def03e62271d2d9bb7bf058d1beb7c03787306375b134598c331cbfd7cb1e13c59dff85968c37c6f00020a6dc7300070acfc900de0000d5eebdf, 0x4800d5ee9a37c05d47383e188348650642f09bd8c9292461586f0001743e01abde376f95f3c16346facba8e707cc452d9773d8de46f9f51a40001abde376f75efbe57cf058d1beb2ea39c1f0d2622c752d9c72e837a2b240, 0x12050937945000154eb9420000f9ab9303e247c0016d7baf7cba18f18e5a88310a8a0dfc463e123a2f62d8c70004e48e91d0009691b90a0005fc2a94b20c0001abde376f95f3c16346379019f16f2378003e57cf059f595a, 0x38e3306391f2624b4638002eaf95f3c161743e22b4523460d5ef0de38e3306391f2db13c478817d6569201bb7baf7c7383e28a1bdf094b263134622fe0c85b137931000414d896c0004745ec5b296001f3b306fe7b08c325, 0x6af75ef1bb1743e0638de62271c989453e2310691675f230c51ae52300d4000596f27b101b6628a0020b3f47f0165b23793d84c40041689e5b5798b316ab9432070194378000ba1f00d5ef3dd7caf9e0b1a32eb15a290de, 0x2eebd87c09e60e63cb62ca75a0a01a8007caf9e0b2407d62cc690d20002d4ad3021a4001fa1f15e6900640c70003c5f2be782c0f8390851f2d44f88ba000f95f397507c0d47907210a40c1a8007caf9e0b1a37d65d47383e, 0x1a407c5cb477bc59cddb4107a0014e98d6363e0718cf276d5dfc8d20001541b0360003246eaf318e001f2be782c68df59751ce0f81a8f11928f86ebdf7baf78331bb2182e863a5d6e715a292402b4348e3b156f2541018c4, 0x7d637988a5b172f7def0f92ee3e04f31d5fe5d05c8007caf9e0b0351124fcd19bb2cecd57c8a31f2001fe022114d985c8007caf9c1f4163460d49f88918e39cbabeb1bcc452dbe07c41a47a9f15427d41e8fa06cda163936, 0x1f4f79fe0221142441e80089af95f3c1606a2249f9a37c0f8834beb37642d01b357264d4500fb1f2aac7d000226444e7c0864a214e3ae56341f47c8000960dc1b8004a01202400007af95f383e82c68c1a93f11231c73975, 0x2ea0f988a5b0d8f78f61bb89a7c41a10b66a3e49a8340003c04b85a0c60a1541d10690e61843a41eebdd32137748590eb9e068001f2be707d058d183527e224638e72eafac6f3114b6f801e8b989a18c140e65500d024037, 0x44a218c72df6da3ecb72c9872ebddd8f80c222883bea7b28904891d8b62f45cc07166d5c2d12d0df158702f710c0017288e1720000da506de2440024e402228003ff0c8df82400007af95f38e77d7058d183527e224638de, 0x2ea39c1f3e57ce0d039085174c441a0007caf9e0b0351124fdf59cf346f80ba8e707c31c6f3114b60f4363de37671cf60341881218f26f2f04d94e8d0274218fa834000f75ef866344fbc6abe07c41a5f2c1612e3c0f626f, 0x80c50c5e8001023509ab15174000ba3e727ca25f332f128408459fa7eccd57b881112de45c8003466ec1a1b610c900b3b411140022316210c000dd83436c80101b930d80022d83d1640f40001b63e0f40007210ac441a800, 0x27ca24dda981e40d0db0013461b0bd08a2ee3e18e8b98ac4fe2914c5841845d0d01f23e9e2bcf40c4c5711431720012524d70c50c000553864c40004b3923e8000551f23e400085390f9c7c8006f2e14518bd5f834000446, 0x1059ea3a0430514003e75300d144a3b84a185f33a00b85d473ac40520f98892e3dab08be0cd1f40b8d79d328a8c8360ce2f4e84e58ce0009293894500012c9ca4a05c0b8002513803e80003e1ce5d41abe70b8b1014b11, 0x3942e4000642f0c78238001ce5d41f0357ccef5f385c5880a41eb1127ca254c0f20682e51dba084a1846714574225197847200b081e8007cce80a2ba12f4f51d111539611ce984700094c8a9150009447097a0005150b945, 0x1eaf9c9f2890b8a61f3006476e8023c2528a1861d3a1584250c516a172ef9d19cb19c74c7d17a760845d7182664ffcc736963c624670004827d0c700026c1c18f1820003388aa157225e8002413ee454002413f233800055, 0xe81d00003e1ce5d41abe7512a61f30f20680058893e07a3d4b48ce346228f89771f0c74ba17a12840845bf65d0bdc3d27527f1498a03d000c74ba0f50025e93d88b7ecba19d87a4ea4fe293142f4000239f5304cc8bd000, 0x2f4be4408d426ac60c48000e228c47b582f400144801618be05188f1602f4670e8000a61be1ab40c140562ab0c23380024e0a01400023d0a01400009b1602c000452190320000f50024fc6414c4f6c30740b85d03200009b, 0x49a2584b00049aa04c700007c39cba8357ce0f4aa9735126ec7903436c004d198965f1589fc522982e86808f5f82a85eb143120001f0e72ea0d5f3a8911468c1e955376a61f33bd1e40d0db0011ea5a4f88c83403a04fa75, 0x25e505a99a50009384d89c138001c288111e7517e383154fd9b01a1000638cc0457cc650d2bbe64c72cca0002d4418850881628c84b12a31c661931a53280012992a2540012505508a1140004b3cc6380018e12c1cc39800, 0x5307b4be0c135e6a4cc3a331c2c44b0960000f87397506af9c1a2893128ee1292e280a621d06b07a6ec790011381c45188f170de47a969182ba08b8c10000d0db2893766845eb0c5f8270409670d8de4d29fa138000abb46, 0x2804b9bc14c1ea0f4003e75304b0cd169102be46080007c39cba8357ccef41e874312e80a2ba10e6651f3a89376a607903436c258960f52d23a04b0003120f87397506af99d0145742f9c1a289477095de83d0e85a88310a, 0x31c440003e6740e84a290f0003051902e162660850138169186c8b100094c6c8d900094c878c10004405945b12c0007903436c004ba8e707c0d5f33e777aa24dd83d0e862435a3b741094a2ba10e66504b07a13e9d4bd0c1, 0x21e84fa752f4624961695f22046a1356305e8000344ea27df3a8936c625bc13f2808ee12989000f9d449bb5300d0db0f52d25ee12a3b1147c464189000004a012e2985ec003e677a1d01e896346e81d11452f6e84cc073, 0x2d2c30388a311e2c0670bd356c858a9812802b0388000686d8ddb0c1ea005322003561ac5c1175d06ac001bb0686d8450c8356001f3a898a44b91dc25328001f3a987ccef47912c1ea5a47418e000f9caaa89376a6079034, 0x7cce81d114532ae84cc0c105c8c8670007cea24dd83436c440388742f4638388007cea249f9404770943a0007ccef43a16a20c4281e89677c221f39731e41c5b98710000d0db3e75126ecbd18e3285554c3e677a3c8008f5, 0x4eae15bc08111e5a57c8ce0001c41ebe677a259f3a893763c81a1b62ea0f83a0ce1123a0423513e21b0420003400044fa75108be4408d426ac604200010828dbe084000681448016183a17c27c11e3d45e90b6303a0003be, 0x1081c5f3a89376a601e8f20686d80097507c2285c9948ac5305d0ce5f828c47b386f2800b4b511904f8388000022a85eb1419c001f33bd12cef9f38f219c3a1fa3f80ea55c5cb2f2883705c80020a3706e0007cea254c09f, 0x1ba3c41a1b67e82cdb98ee384801bc0b90001c46e8f182c97463bf412e0020b13f11231c388002ea0f87903d0e305839085108324d1b513e31259793f07a000b68dd12e214818840000f5f33bd12cef85890f3461c438800, 0x5c6fe46e00089e96d888b9001058d183d0686d80097507c3c4648dd0e225e2b4524805305c8c81b8800f8b786e6708388000025dda31802e8c81ab8cf25af746e0001f0ba04f0c80002744f3df13c0020b03d34625d20071, 0x7bc63c453666af13c96b461dc0006e4162ea39c1f0ee7baf78c788a6ccc5e2792d68c3b8000dc0e3058d183d2ea39c1f3f66ccc5e2796d7f2bcc1fc561dc00038c163460f41a1b62ea39c1f44d4007c4363927bcfd871b17, 0x6ae5100007182c68c1e83436c5d47383e7bc9ecdd9f5188c30618a35ca190381102880009d33a51a73c40b85220000770dc0e3058d183436c5d47383e724e384f96d616c4445a5b7bc5dc4508b0003720b17507c3b871bdd, 0x29451000445336490002583103b8000dc82c68c1e83436c3b8458f52882f83d09f4eade8bd3df7baf789688a66c490a908b001118a9152000de9fc9cd5eecd89fc5219c5e80008b1dc3720b1a30686d8ba83e616511fcbf7, 0x67e041cf2924f4bc14a00054a0ba614ca96e278f01e6fd00b3e97d09ee1006e512169504393a2a981b02061e330c30ee5bc179d294a1ce6d831af817c3b8001f17e81353aa8c5f0d6492144284ce5c096c2940002a97f, 0xe046883195576719938f6214194463dd3364b4328004b4b60cd80047a194328000aa794ca8002724688d0004b713cf88f3294c3cc318831c6200028d518525ac97831c000cf96f53a4f4483f039e9bd9c84d2b8f742b188, 0x4b713cf88f01e6fd00b05a31039cba8656227460428c54c5ac4606500096e278f00c30e4e89dc33e39d88ac480e1783188c000fd07985a8730ea180e72ea68cdb31180f0214606361e330b5a0f0506297c31e75ee98b50c0, 0x9a39d88b1e80e18d0792175ee98e911a7ba3d8268004b713c79b0f53a5bccf93d120fc137b392464a4268567ba1340025b89e3c01b30f30ca744608c00105d308f01e6fd07706553017144aa67e418611c250ca00077152, 0x2205e18f16d3005417993f8a4c51908bd4c82300016b63c5b4c02f362914832800384a354632509a000f88f01e6fd00b44f4b6195f03e27d6f942d08c54c74426c0829439cbab1102c002183f41e61692dc4f3e2c3cc329d, 0x2ea39ca208c1a4d66038632a83b80017f2b63480017f1182300025826e230001f10c81c0cf9191ce5d4e33f7042c757b16d0ca000780e72ea68c2686527f020e7af36325b4691367bc2302680036c68cba8e737e3c0f61bb, 0x5864400024a680418001391ac3580002006c84c373395aa179d2a1b2d83b896bf9072acc7b0000aa0e41c80049a929c20ee0001b8772d556a0a47b0c520d16c628002724a083000136314628004a03d87b00001cd387b000, 0x1a40006f9f118af793d9ec0c81c0cf9a336c6ec9d33a51a73c40b8518a0020ba611be994781f11e6fd032be97d1080372890b4a8109c393a2a98100c51ec2306b0d25e65b4883a52a817a2a2de18a0010d96020cfd8719cc, 0x3460d0db1751ce0f9d28634322f83298f1c6d5ce33f90ca0007730b7f2194000d21ea1c60b03d068004fa84d0ca134000d21ea1c60b4174c20f41a001114998fa81609a1940b0001eb0581e834002f793d88a3ea058268c5, 0x3460f4db1751ce058432403fabcce316d7eec740b00007b058388dc11605944aa11ce135f4be85401ba1c9d10ca0a1670d618a0580013949c4046b00007b058388dc11605944aa11eaa821c9d154c0d9f4be84268b9168d2, 0x7c39cba871173058d183d0686d8459bf02c135c922d45cf79448e37ec195abb937f227571b0c17c0580009b49c2904e80036c68c7392774a18c930be166c2dc909d0ca0020b1a33d86edc984d000370458d20686fc38c16, 0xf4ba8e707d058d18711720587c09e5c60fc59c565e6bfcb69740840580003e1ce5d4388b982c0f40b0b309af793d88a16ab958107002c0020b016166fe044bf407c39cba87117268c1ebfb7f433c99301480134000dc, 0x1ce1861d2bd5650ca1d8715d30fc4384d17c625760421160012704f0e20004f0f802cf9d449bb7ccef61785c5300f41a1b600239d71aa717c30d861a3477096130428750a21942a5d2134328008151217684d000414d2042, 0x4ea3d5be17b10223d7c865000059f3a893467c4360a4000059f3a893761701e83436c5d47383e1170951d9a31140a05f0c361822c0009e1f0c055a174050c5d7612d050000328f113c3e00b3e677af9e1785c5300f41a001, 0x5f2314002752f6df04088f5f23140030c1162e0458005d0c2c7188b000059f3a89376f99dec2f0b8a601e83436c004ba8e707c3e04f0651e222caa93e0f6d45002031488ee12861874af61943b0e2ba61faec10e1082686c, 0x4a20bc178000220bc1780002cf9d4c0345128ee12c3a0d6194ba83e18a3d4360d22aa4b0ca0743122713e0a311ed546280021e1adf3b516cc251fb38e1a40000b3e7068a251dc250d66ecdb00111627d3a97b18a66851881, 0x1ce0f8628f154c3d4360c403611cc131127c2517b01b000f9d4c2894770943085c54c3d5f33a00d65ccaaab23281d0f6bfa2f83355eb0705e34812bf603624414a1059e06c00250036db00d8004a2094128004a63b069000, 0x3da244be14c352ba1d18e319e5f57a0c50007b4be0cd35e244000167ce554ab8291e20bc0001621e019f3a893760f4ba8e707c11cc131127c2517b09014a3109d2030520000b3e75300d144a3b84a184878060ca1701e975, 0x340004a63145f02f4690002aa4f988b511e2314000167cea24ddbe60686d80086b476e821281b2bc400628f52983385d2fc4f823c5c3155d045c0d80002cf9c1a2894770940d9007cce80af2980c21ac2e03d002fe817ab2, 0x18a68d449bb0b80f41a1b6002ac8ca0748ac530672a6618cf078a7c14623cd5b551a4001f3a890b8a61f33bd0c2ac8ca0748ac141530500001840094c19c2e8692ab6787b5320dc0a03b028000494d08760002724346e000, 0x1a4370d02f32e65dc78b11128408760f511627d3a97a1c6fd98e81b0004c98e9747ecccc760007ccef5f3c2f512004ca0748ac370a620661822e1b0a311ef7deeb7986a13a198dc000530560dc0000f87397502cf9c0d8a4, 0x166314140658ac530670ba5f834047828000fe044a8921614032a7b16a44d8108b2b0194001996822042908b000694993fa1e2b8c3280019c2e9a0850000059f3a89376f981e83436c004ba8e707c1940d9a311429062850, 0x7ccef41e9b617c30cd089c17aa3478afc0522046a135174574b9b795f46b0d808a5ec22c2908a0004e48a08b0009352538d1140009b3f00e0c643280002cf9d4c01b2d2a24dd85c07a0d0db0012ea39c1f1a311429044bf8, 0x5c64644500002cf9d4483d0501ac030340e8a600d9693280bdfd17507c1b06208a14859d1dc258746ecdb1891383404789c000c058115f1480000b02800c5d41f3e7512a600d9690d83101a0740d6651fd02f4770961d1bb, 0x6c05e0eb3591a00003d09f4ead504e00002cf9c1a2890508ee12be6740a600d9693766d8009940e82284894c19c2e97e27c14623daa88a0000d00b0747cea600d9690501acca3fa00ca241e9751ce0f8360c411427078ae5, 0x53006cb486b068a251dc25200fe81783e1ce5d40306507a2a85e8861a0d50ea200100d81a39747ec3c57a0292e6340000167ce0d144828477094803e67405781f0e72ea0183286b53006cb48aa17ad50a4361100310c59a2, 0x460a57b173046000450167ce0d144828477095f33bd85ea621d43284d0a030ba00d606cb49bb0b86d80095e0844021502f7f4270680d25f8575692fa5d238c2682f00023c690d20009f051b551a40000b3e6050e80af3e7, 0x10cc08618290c85e0d83193ac1099a9fa666d5cba0160002049ab18084000d12fe6302041480007c39cba8167cea254c01b2d20bc360c50500183283d0b83115a88a0688ee128610d66ecdb334682200b395d68eb499f8f1, 0x2161506a95d7ccf9d9abbd5310bd503c58660a845acb0540008282a0540010dc34050000828230460012c1790460020b0060360001f0e72ea0d00083d02cf9d4c28937606cb48280d60183288a05e1b0858c518808c550bd, 0x2c0f9f380d53062d503c50680f5aa9fa406dec360000aa7201e80002c0f9c0b242e63c5a783400006c448b37e8fe13dbeb02c0f8ba0cf466d4c0791162e3b41536001aa18e135b05e0000d8e08ac3d4c33e97d01b93d9fa, 0x854229faa1c44cf6c450004528a90ca1a7b82280001b7f0fd13d8897f42cdf581607c0bd7da4010c2287c37b690800178007d606dfa3f81122713dbfa02c2cd7d8865f434d1986c7f649064af48922280001b112fd1fc27b]
private def sub_c_0_3 : List Nat := [0x7d0fa43706e000fac0dbf47f02244e27b7f4fa411be82d80a10d82f252894450d04ca2f530afa1b85d067be71b44c48883405e0009c8da1b400173c171b80012524d7103400042045a8b905422848fa1f4a1978284e13c29, 0x1122713dbfa166005f481609a4a4771747fabe8430ee000fa5f43eb00206dfc3f44f6225fd09c09a8945986e02c0f9a980f1c0445c1aec078ab4388ec7820c85b08b5603b80009b16c2d80024d494e24760000aa0f01e000, 0x4f6fe800be87d20f8178ee7ec38da980f09a44512b171dad801e2ad0e2095e0a137862dc7845b05e0009c9161e00004d8b716e0000dbf87e89ec44bfa166fac0b03e1dc3e067b7b5f6801200866903b80002f7d606dfa3f8, 0x1b236c6c8001dc36c6d8001ec36c6d8004a636c6d8004640b8cc0131ec000770f348e3b8000fa33004c7980005c660098ee0003b86c8d90003c06c8d900102c7800016e9187700005c8c89540b16e001f581b7e8fe04489c, 0xa643429800494935c390d00093829853000fa5f58012d806dfc3f44f6225fd09c1c613494901738a24080d2342380670ba5f8428003e97d0894948ee42650c8080020a6a0770001b6124248004a6124248001b24286d800, 0x252894850bd2460f029a2d45ca240686d74ae71099107ea8a8419334804508b2d70bc14c0025a5c04580017f2d0450000b302ca18418830008990a3ce220001f589c00206d3dbe83a8040692fc26a3505d0bf6aaabc7008b, 0x2c0f9fc3f4166225fd09c05e50429afb26634c432fa2521b5f380d53059d503c0284c646b3590dc80c17800400218f8a406941b800124613124368000929ec179417d606dfa3f8112271fd3e9046004373e82d8fd87184d, 0x7f0444280500005e00b2032440f98c8c522c1ac5991a604d1c7911a0007d4d39cf51a570403782340010181607c7e8eb11422c00222c056aedecb8914001158702f7214001f58014f6ba1751170a6001f48230369edf43eb, 0x6721acb911a0a0000ac20314642c430aa0020a4ae0508a85c88d3dd0d6225fc3781382009090e3666e1813471e4140003836c063c908004060581f1fa360751bd91a0005710181607c4682806b3f46c19991428214000089, 0x24e4ca273162500007c09e62cbdcba12700099930ae74f605844bf8166921fe91a00042c4301666a28d01af90a09ed331fa4c24ca272e7444225fc0b33a8694671721e26b488b1d0a00010190b10c0581f1580a02945a8c4, 0x5ac604781607c040ea0a926e3e0fe12762cff4c6c5489a2cc62359244ce51d8022b90949e383286520000553a050c0005520b058020027ce6ee258103a8720cf3810040000b13289cc589b8002160b58c0164f6040ea11a, 0x846fc930c177cc408aa0f11e40795aab205810c2f95b03c0012524d71856c001050580b0002310580b00044d02ccc49607b1285500015810c2a8008b5112fe05989c6a86cd00080370c09a38f2294000008aa10c4a0ac10b, 0x7c4882189014a3106018c30c354d99117cc408dc3471e23c992af512810c002fd278570b637870627c96b0b6662782180018cf7dee8660d65602e2982162180081607d152268be188489751b3278444439b84370fa1dc25, 0x1ac2e29802c0f8788f22a84f8dc32578a44430aa62a8000d68f21e2c097a87d500c49f31021285500010b0d6528ac0861540040b03e0863f1003546f06194e95c5fa240603195d444c218002161aca53dd2b021800816, 0x1505280f04339e5507e200406db4c329d63244c322ea5fa3000f0002901ac008aa10c4a08582d63023c5414a03c10ce7bdd2b00581f1222a81fc493e6204251cc0a5100bf49e15c2d8e484f1275ee4b4aa0002fe1543f87f, 0x4fe2b45219c1400008602c079f3c162a4140598c35f224997af31e407800286086248923353d814051af90a00020b0890ea1402800012471dc2850000bd5978f2086000858861540040b03e0a00b58c08f250560a406b, 0x2c0b094152124cc41600089b1504301607cf9cca07430e1fc673518ac250879280000040e0aa05ac6061c4d8a82180b03e1e23c8943e73281d02e0ce6a9158030022b031091080278aa59c82c0580020b1ec37f149b6928, 0x3634829c562145758282c0a60005e8f51c00781600002c0f85508603c1420b06b00c6503a1586a80b1000807face5b02482f07582a35903c0000f05082c018ac0743281ac1f45489a2f86182c1886857f15c05800226886, 0x6f6d5cc794a000fac0081b4f6059fd09c0a6034a510a19c32181afa4801b59bc4d0a60002980d7d62713dbfa00206cba14119ed4c04b131c04a1859272945280001607c7089238129400055c561c0680940007d62713dbfa, 0x1c05ac000010382a8168bd63023c4301607d05835806476009f38103a8560914256f63e0fe316672ff4c695c8a8d646213c1dc50dc196800038dfb3162a80000b03e0023b43d128294321ee9142940000b03e0023b43d0c8, 0x2d60000b03e05a070008aa17a2182131811e5a0b5bdd4f65609102c6425bdfc18653a079750c43ea2f97eb592b873c2b13c21c499c19680005a0280010382a8168bd6302180b03e020751bd8f813cc58ba3fd17c2cc642f7, 0x11587016b2e2000009547ba0b0c78f862c0b00001607c005eebde4f663dabb56266150c309f100489b014927e73cae1a72f02fd7c02c2d05c5860fe11ed681600007cc84b7c5230c5acc7b5762c3e0b880002c0f893b7b, 0x580008282704e0011882704e0002a840080000c69cf3f8d64bb8001362b85700017c05856b0907e3741f8004f6f780081607c0b1bd8f862c5d04f0c864e2f84f8c027e73d7d96b26634cd396f0ca689beb213ea3f9b6975, 0x581f37b22838dfb1866401000001607c0041637b1f02798b1742e23219397517c27c9fbfd2d64cc698862de0fdf33e777aa61448c53f462cb3aff6dad61908ae11e071321777d2fa1502a5436f04272b858e10013bc5, 0x30d148b79771eebdc4f05300006d3dbeb07c5d0a08cf62e4447e1752ee000a502c4ea0581f001190dec203dd7bc9ecc7b572666182a3212e2570a49f5100dacba8001a83f80e28d4ea2f40b03e4c8bf04008f292d68bc171, 0x17ad80a40007d2fac00a7b05e14c7196c09a4a5818bd2023a1ce101000fac5ea7b85ca24a41b81d0bfc74000002ba0a617a000fac0081b4f6058298f53e25d4a0bf92f2338a60c8606cdd20053001148b7af72f20000d853, 0xc0da409f318001f580154aba1502987ce2b4c4097312002054485c86200003e13cfe5abb171f86080027b05e14c71bf6290fe9fc8f56265200027b05e14c71bf67d25b1f58010365e87ac561c04a04e04d2524057c141, 0x6f46d9bdbfd89a16c003e55123f901b1866e750db37a1320014c43a85d0be1905b56cba5f298c10c3457b89f400cdc26c2a34915ca9aff6887a545c0c03a2662da7e1ae4e02d8007ca2a868a892de38190ae81fc27db6995, 0x398200e000f945e8aa7baa6030c3a512db5ac17031423ca39d432eae22d81d8183a8208996e281820800890cac4c8007ec4bd7ba89316f94c60d11542f4cac165ce0100341b10c99610c2384b09a1405b132d62259d4, 0xb67e8073030f49d44fb4a6b051c0700085d0bd4c43a8641855b2e97baa802d9fc5127e9fb2f73170edf29952b10580208608227d002e809a21e1f86709e038a89535fed1c0cbbe1301f82528f29e0380045b4740387080e, 0x5121e93a89f85d0be1906156cba5ee8193a830016a7c26abe57f1702de570d8197008df22d88617c1510181d5f63a81d8e76e0bb107804000758ea1fa3f8d6016b7e6f85700c80085d0bd4c43a8641855b2e97baf954498b, 0x5efac0081b4f6fa42996c7ec38ca41868a45bcbb9823123d480a7513ede094bc0008f9c5698812e0380042e85ea621d4320c2ad974bdd7ca27d3a87a540a24073163a8064c636b008d618c0fe0080014c43a314a81f2958, 0x1c4fdf58017d0fa4bc96c3123d40230309a4a5128e87cee70a921306cbfde0ab61e41c5a2004000fac0d82f01c4fcb7be930c5dcbc96c3124a07a8014f69d40ea8900804085bc00844a40f341008001f38ad31025c0e800, 0x252f00a13196b23582000002cbed9bc4d0940013d8cf1f00100d80e27efac1f3f97eed5d001f112a1040001b01c4fc17a7b7d6618b79770083e0718f72763d4f8bf92ea0100001b30c9ec023f73040100002f036618bb96f, 0x1c11587abe96d66304f84d2523a1f3a8637ed902080000806c0713f4f6fac0b0f81c633c201338a2cdd001f112a1000027b02c33c958e31f006c0713f05efa411beb002fa01f0415ee4287704a10cc0cc607a13e7c420336, 0x1f02798184d0505b01500d384491c087e00006c023eb1da0042013302c9ee2a3fd6403807a80e27e0bdf4b6b66627cb60417f2c585eaf8252f01502987cea18df9c20ee16c0001b30d1500b1334f6ff5f58011dabec71b20, 0x820000d9868a805899a7b7fafac008ed7f25057d8e36403d5f49427cee703b1431e50244c80003661a2a0162669edfebeb1dafa41f1750583d49187e6f6d4cb61437802600001b1c0fac5ea758acbe1f4823002fa00b03e, 0x50c709ad82800006cc33f44f6225fd3eb1383b400be98a84cc0b1412842657da891c61508d04d2462600001b30d1500b1334f6ff5f58ed002fa44c3f92825097d8e36403d62b0e00822654c289540040fd10b66a109e0123, 0x6403802d89e5ee5b07a8237d08004f8286061349482a1d0f9ca907650c6fc2188568e375890d6046000bf965054001f482303661a2a0162669edfebeb1da005f4041112fd04e3fa13088807b601f048c268282d8bec1500d, 0x3841dc11800036011f58ed002100998164f7151feb202223807a80e27e0bdf43e90b62797b96c5d808cc822d45ca24cb39c03adb50984d050895e0823000938fd828000fa40d80e27e0bc023eb1da0042013302c9ee2a3fd, 0x27efac00be907c27d81ae81c0428b604d2523a1f39bf2a4cbd7f884082001fb982054000200040360389f82f7d60053dbe902c0f8769338a8ff5900f51c008ca0b1617a9d57c1290fcdad0037b2d8f0026aa0530f9d431bf, 0x806c0713f7d6005f4af72d8fd8c489525016d3a81d512040859fa084cd40e800008104178232ee06c0713f7d69ec2002a5eefd84abe92d8005f430309a4a5128e873884c1b3c156c1c42d8004f61001182a05e5dc0d80e, 0x540747a9f15d05d45f07a640ff5fb0d35ee0fc773e754aa6158839878ad8270040009ec200230540bcbb81b01c4fdf58017d20582081d1c03b9742a517c5b17d8d310c0fcc600d3f459da501d0001053d8400460a817977, 0x5c208c6e97c7ceee4be82f0004e4658230002940ebe803a0012709b14c074003eb00206dfa0f55d027c3d0be4ea7c4baa7b02cc81febf61a60fc0698b3a8c85ac0fe01c001f58010369edf43e902c0bc0713f00810011977, 0x206d903f8082034568975c216c003eb0029ed3a87a2a8040859d4084c617ca7c082001fc0896a8100000047d60040dbe87d20581f0f57e87c57417517c038b79793121bd0d9cc284ad9be84e03af05cfbc415c455852ff, 0x480011e82604c00008beb60634516a2e414fa1f484d432f050985b048ad95d2c30c417dd23a60ba0900023d0ba1740040a61a16c0002f036fad3a8be0f427c202f708216c069110fc104000ad12eb8c3f0004f6fd9f587a, 0x36ba0888867ec0bdf43e907c8b51728901a370a92615fe994790850e4cbda207b1084906e899048c951288b09a86c9339f6182c01200002308116a2e414fa1f4824114e7109bc18750e48840143aeb02eac309e0ec1328f, 0x9efed2e8dd0480000d8167ce0981dbb80823c4279111a6c6cd685b0003c4792e309e001f392c2aed3d9789408200117a308020ec003e676e0980004105efac00b0317a2a81210b03c108120007d60053d8416062a85e954, 0x1c03380094c5f42ad90314316d54ea06c0684c41a000036380b78ba7d63380094c4f6fd8083205f82ac2f80005e06df5816048bddfc0b3112bec6988609ecfc368260820eddc0240000bc0da7b7ec091fc0b311216c418d3, 0x13a0a0003eb00206df43e90dcbf01412678213512828000e6d940620c40009ca4e1fe1880001b1669ec0b0837fa17c0001b1122cc1216f05e058068d20bebec1a0d306800006a7b05e06c5984f7ce2241216f2aed10fd3eb, 0x2de0a1740be0f427d903fd7ec34c4303f318034fd1676940900001b0485bc7002f008fac00a7b7d0058598892983381a0dc4c299916a2e0be34c27bfb81237464b09614d11fb01d16cc81c80ab3008003a9c20c420437028, 0x2c0f8e112464810c6482f000090ba01b4f650404bf87e82cc4480f1c04442d84f7f69746e828000fac0081b4f6058124568a49009f85001c5e8a60b30bebedfe80d020c80690ba156bf0120007d60040da7b02c0bc120e0, 0x4000bc1a00d03a3585c0a760a510460bf008000023eb00206d3dbe902c0f812174282025198282ee61876c5401cc818b0e02222f53a84f5f00bdf39f20681fc0e84314e134b000e000414ce0430000581f37d6725101a000, 0x2c4ac1f0c55fe3c9b338f2e60a0000ad248c24120004f6010678e31f006df581607cfe5fbb7b4007c5110f70a62549f80e000011f58010369edf43e901c279fcbf7054025199861db151903161ea380888bd4ea889b5af8, 0x400be836be704c3141db447703c98497312809002000272308120000369ec020e301c3e06784a4804ecb78e07d6218008166062f83d09f3fa091f380d05045cc5b2101a0000dbeb4f6010678e31f003825086480630f8933, 0x6d0e40b98280000100b03e1f04649584a6f64cceb3196fa5e0130000082004fa0002c0f82537b10c7597d37d2b8038003e677a0340001607cfad3d81b0020107c0e319e4ac0704a2669004313b1c05bc06bf4166225a414c, 0xc40012897f104188001d308b02c2f8000022f45501e08416c0017f2ac14c0009b1680ec0001607c7f0ae149068001f3be54000104002613e0581f1331a621862afa2b8df4eb23331a0a0788f209ec917a0b312843c13000, 0x6a8188000862ced21a51fa0a6001f3a982d2f954485c01a0100b03e40027c4000e04c0d17d9495f51505997847643dacc253ad0e83083b1d81c56905318a4f8be10470216c3107b04c000361af0f6000cc0130d80002f862, 0x1a6218b3afa0caae45595c04ebf8d101c6426cc70062082c2479026000414cf062000f9d4c1697caa240b0260a6bec3144d04c001f3a982d2f9544be6008058250345f67e8fe45417c2ccc72fa476e805516884ae4caf100, 0x5f634defbdd7bc198b387b03e480200fb140c51568e01f0ccc3d800572281a434a1f07b204ae36123743d80002cbec4e06d10cbe8368000080581f3e77cca254c3e52d2004133df7ba1ac8106616afe0598895f627069133, 0x34e93c3d80082c22459bf47f00105a83e26634c3281636038c3684f1bb0252786d00105859bfb11c1b40000402c0f81341616afe1fa0b3112bec998d30da1ed1f3fb06a4657282600009a0b3f87e82cc4486d7c0f8834816, 0x7e82cc4486d7bc348b387b1f01f8458355ca1b4000040c8ffd7f08b116000410161142498508511622c0003e1e421081b3219222c000ca0e42280045414e208000f1192d103f00082c22459bf47f00100b04f812b8c4b8dd, 0x1f0f9c2e00d7ccf7deeba82041c4c7ac34666102286f0d8f84228000d81cc360004a26d03980008a1cc2280008b02c228007ca1701f2e31f038da43dd40073062ab311c000d80105fc2300003e2660106986504d0585abf8, 0xdaf9d44a987ca5a42286b360fd871853466800401d66fa1140006d7cea60b4a892ce17006be607c4cc020d30ca0985abf81662246908c7ba408e60451e255d59896162ef8228007cef94430d3266238790452aed1022800, 0x47709420000008758ea27f12ed204a90021616c4c0000080581f200100df44b8000022f45515412c000023480e67f0483f011c238000165face62688e000d20fd27f694204398000080581f2001005243680004c0100b03e, 0x11cc04790416883807c3130def843609d04c0004c89d13a000259d913a000cc02e4644aa0589900022459bf80082d5f3a982d25549f1570483c479111226b94470007cea60b4be5512010d83f60201b4470bd15425820098, 0x204104538007e85d07c0cf444f74968a60004b4a0bdd08a0000b04504d059fc3f4166225430756023ca04826001058448b37f00105aa5b1921d5878f222244d72875000114133e77cca60b48407ba1add410231efe059889, 0x340581f3171db1518b04f17aa345807f168250fe39716c001f381607c1fdcc094168001002036942c0003e75305a51980407cfe059a2201e238f91fc222d1c278ae000098229740d6fe1fa0b3112298078e022213c3dbe6, 0xfe2d0d80960da525a501d146230570001e2f9c2e0f254e8cc0b03e6f61c47603b35ac2588094168001f3a330340100b03e0fe61c4a3976a27f0768b462ca343f80004c5d0228a719e010af8ae21ef9d4c16951257519822, 0x5c3008fe06a00006a0b03f4ea1e8aa03f001058020162223f0ba82247c4ad70c021e47f03507b000098ba04514e33c574160f603c88826000098ba04514e33d198042be0880b03e7cea254c15d2d22b91d90f84b0e85b0fc, 0x983d81a82c0f81f9740448cd8b8ed30d1518b32017a9d47a8e05f00bc178000f70580201607c0fc7a90a360fd919b1730d15027a860ed025b208539e7f1bb0a11ba0fc0007b034ba01fa3e0d4b847903f0000111f06a, 0x9ea19feafb0ec6c042b821d2c946e84f000010179d62820980b03e0d4bfc42872108d75c11780f6000648b90d40001794104c0581f0f825638c254002660d45caff07e0001303e0f60bc7c0cf1c612a0013306a2e57f82f, 0x3a213c0029887213c002987ca185f94258460fc0041604c0f80d02f2820fc279111a63f1740760f6bfd708c905e000790850e4d443d80082c058c345450cff43b31b15a8f83b00007e010179d62830580b03e0f661899c54, 0x1f8410279868a83542a06050cbecfabe01c85259096c0eceb4278004b06443b0001da15030060000478823210c0000020161a63f0914162223713082f7bc099eebdf0ccad81f83e1881ed7fa5b89e325a8a6f0b41843004f, 0x31e178a49a71083b5903211c44306a2f90b42bc508001eaf803b3212181687a08400013e0b0260080581f06a5fe3c8428840f67c450b2f1d613c0003e892210508000083713082f7bc099eebdf0ccad81fc1602c0f8888d3, 0x26c28c5fb0514e000bf96114200017bdd7be199ef0dc4c30581300402c0f95b03f09e61899c541aa2857d9f13eaeb4a496c09e000020dc4c20bdef0267baf7c332b607f0580b03e30c4ce2a0d50a8a197daba1ea7c4fa8e4, 0x1088803b45b77474990adf0ba2c88605e3b8ad02e8000221742e8004a26c8568001eac6d898c71de29c001751c0528160bd4eb1597c1111ea0581f3df7bc9ec89a8d2b8df40e8800b05d053b5762e3e02c00030c1504136d, 0x981784f2e8115efbdd1425f02ec160080581f0f53e27d43db571f08cd7094918e69c3b0007baf7c333de82c0100b03e30c4ce2a0d50a824d430f53e27d472058292f81f13e52f069c348a71f0decc296c7c2eb48e8ad, 0x34ebd99901d04000034c160c629da50a0580c153e0ad5e63801005a040000b6892508460568002fe58c5380007c1a80206502ca19ae085604bd40e8901ba2482393a1260020b03e0f6d5c7c317466445708f11ba324a6884, 0x108001273fe0ec002268163e20bdb695d2ce3dd7d89e09e000f8b4a6db1481780004c0101f41605ef7deebde0cc13cba0451425f02e8761091347e2030ca1a98b8f812659c373e07c4f94100f28a6080004160403c46e8c7, 0x3aca350002d0022b9a536d3282bc003e75310e80802d0383d43b0846422b48012739ad597bbf715c001f3a988741d87abe50020581f1940e85ec5033a67029c5595b628a345680049c7d8538000380c57508f140001271f3, 0x89a3f00b03e05a070008ed0f46498cbff6b423c5906b0dc9897eaea16a2bc000103fa7518b9747eebe8590004011340b03e120a357e86e0d6040eb0af0f42adbd1fd13c5f97d17415e00226816120bf4374167ce8ee1286b, 0x2f0954c2758742b87a876108c85750ad2002e17bae819e05c0034a6da650570004000b400817156d6017c160d68edf39d484a2b9a536d32805c0020005a00457b5805f05835a3b7ce040fe9d484ac585701702e00057a00, 0x2c0f81681c00204027c1600c8edf395c84aa600bc3a26cfc03815f0a41945f88f3a84cc573fd5f63d43b09e5d49e40b8000208022681605a05cae9675fabec4f0210367c5b68f702e0000820005a0700082f82c0191dbe7, 0x84aa607a969642400972f867e9d4a09cd24e06c000174000b40e001102060211f102a9d5b696f8a4be00d8004011347e01607c0b40e00115605c35a7b3e20bcae36d10259c2118653aa3432b5a5fa0740b800156802268fc, 0xfe8d81935f42d80000102c9ed333fa4c2b9e2b240628ff4dc9303a82b8003786a82ac278000361e8768174003f01f02d82c1ac031fd1646483283015ec5c321d66320c0000174000b40e0010360be0b06b476f9c57010, 0x188308400ca6fafc0650001a4270008165fa6897f24003905835a3b7cefea12c2618f0a2151b3004c60dc8ca0005fcac8c70000f8620d2138078321782b8de17e0800380b5ac8b67ba1ac2b456278c545410e24cf9c548c2, 0x138571a08b615c00027a0002c0f86908013800457454188308a4b7d480fc20b06b4766897f3e722d0961301c6aa31e140028546cc0100009e2b8400d21380780081607c328998ed292c50ae4565f81ac5b0ae00013c0b03e, 0x1a6fc17f0c21246fd2e8c2000f99f390218a2d8b98946a2c44788c2000cbd7b0f216c00027a0007c3100110b02c3484009c0022b8a4b7d1a6fc08b1d6344bf9aa9140203e054b832fcf9cba0c5676188219b31520000101e, 0x9e2004e03e02c8000f002216c142b1331da354b9122292f9cae0ae682f74358a82422d49e12d2d8cfc0100000442c0f04f4000f8690801882a5ee8c20c85e0ae3596821589e126706cfc968560008001f0c402c200a4b7d, 0x3059c260154c49ecc90650acbf40e8906b40540019200269c321a00ac4fc2b00080d01621b283c02358d2ea0f81580001b0f43b40ba001f80f81681c0607c53134a27f1498a8b24f6648328af34e1900131951a0c0000d2, 0x51a06c0e0106f42ace6b56642fdc802f700c000d13385fc2ac47b580360000b02d03800626a0002a2a85e886084d600b86b7fa751ab3161f0054000bd154800f8b6d03c5bc0b8004011347e01607c0b40e0170363b418081, 0x80581f3fd360beceb0cf62e130002fd674074180007cea25f2a0302a8007e00407c4ccb38860ca2c19c15c6740740301e00080c0b44d5fa59df3be510c800370064770954c43a1082b43b0f50d60041f1a23f829cad9d6, 0x2e5701815805e1acafb035f69d4aa3583a805c002897ca80c0aa0089a0040b33817a05dbe06b3a8ff58b3561f005c000207cea2501be502a0108c01e4003f22682602c0f8328302f05718ca8d098df03588f34ebe426000, 0x2f05718d28d0842a83d1a060669cae86b090000103e77caa240201689a80d0001503c05c409351a80bc483f051abf5be15c02e00002016090c682907d2f0bf417800040079f3a897ca80c0aa0089a0041300402c1302a0ed, 0x69456024168186bf82400088c588b22fd0900000201602e488103e77ca0054482607c2049a8d40a4120a486d03abf45f0c35d40605eb0308a574260180001603584c000350408010842a855928030df00c0001a84d440801, 0x1ea2706930517a2a98b17456c1c574c3f09a21c3e00002e081f3be50020997bb0b3401153a96b0ec0021bc2f0b00000c017040f9df2a897cc098023dd0d6ea02604509069d7b86f7c21b04e8560000100b03e2921b40e9f5, 0x202607aae84ea1e9ac3204f84017c8180001580c017040f9c2c3e5530a25f300402c0f8bc15c3601d8d3ae78368edd003f84a57a1d1008770c83e1413acbec254543f8d643b00002e081f3be5002a241301607cdec7c17a, 0x7cef941300402c0f9bd9144f2258413032be12000017040f9df28260080581f0560ec5243681d3f91380c37b2289e44b08260657c0c000040f9df2a8902e0603b0484770940b0560080f8a49fc89c1b400826282750250e3, 0x7cea240201607c7e8149b0094dec22818000058103e7512060fd44e1fc28c0bbe5002f981300407c5243681d090504ea04a0200a581b484ea1e87a9f5650109d015e5f20a4002891fc28df280117a2a8ac0290520000b820, 0x7cef94432892ce005f302602c1add404c08a0a58190a5ee5e53a89f0f469d8a1a239ec85be8fe3ead282400002e081f3be5002f98130160301add404c08a0a4252fb2143e05f2e8030001ee86f7c21b04e8290000600b820, 0x4ea27c0c9b00202300d8a302e000240207cea25f281810c0998189f0a63d43d27507c4cc020d30ca05c620017cc0597b8196f60b07c3a064e5780c8000027500cb362b86898c3581fc0640003e0304cc020d30ca05c62020, 0x7c5d02282219e8cc04c1600a8ec87be77cc1d0ca425530e8189c3a1ea2444e3533e47f01a07f2926c1858b40300020b00500a0000c04802e5d0228cf46605c0004807c060998041a61940b8c4040f9df288651259c13303, 0x89cff22a44d17c7f01a18e5f41420b005476f9df307484aa61d038364e2440c80002e0100b03e0130580180547643df3be60e865212a98740c4e1d0f5122271a99f23f80d03f949360c2c5a0190010580180300005c02016, 0x400ab9b682015a06c0024e0400800023d0a2080000170329020b3e753000c02a3b84b0ea1d81a84d0a063c2a09b0f4330040308cdfb0865f45702e18d1a64cc0b03e228314fe2b30503c80d8000300680b80402c065febf6, 0x2a5719d01d5fc0186900600005c0ca4082c00c02a3b7ce1d0ca4250365ec4e0f50320000b819481059f380300a8ee12c2685031e152988750ecb3a33316218ca3f607c4cc020d30ca0600d2fa09a2acae43d0cc06e26a03, 0x7cea607a9692f40640000400c7580c01a02e0581f0f82324ac7184a26690032b1982c00c0287d2f0634c919401c45cd136b6423d40700003005c0201607c0647c12b1c6dec251334801960b00300a1d0ca08601c59d019fd, 0x240000a012024000130120240004da4e4820480900088711c090120008c89540b04c0007b0140280009ca414a69380a01400100e238140280005b8cd0440006909c034010188ce174bf05595c64025cc5b216da3f80d800, 0x2b86c05fafa0042f4090000240100b03e12e640278bd0282acc9028068d75c1173024000161c4068000e98fa33004c160001e6e5014000008050c582d6d69fc0a0000080581f36d1fc80cfd37d34cffcc6b1a0280006d812, 0xe40180000e03005c0b006512015f3c568a49009f97a1062cdfe806000038020063ac05cea01282d15a2913f2f406dfa006000018ea00e0087580c0177cef983a1945300644e01b8ac8ec87ba084a514f689104404832178, 0x3ca048140000480b8060d69000b1091ba3257a81200005c0306b4811580b03e8a91343dae11e237464b310240000b8060d69022b01650c1c8b6c4f89ab85988f101c0000b81801c019f28037f88f9f3c5648020d452e1, 0x40701883c0246cc049262e8bec010000aa0480900011e51cea9b30383f97e15c674bf8528120000100b8060d65689fa408a40580380e7e82d459814604a183a80e000018038170d64fe2900401c0484281419890cfa80e, 0x240000b8060d64fe2b452002530280027bc2e80215a480f740b0a67e82d459afb1a4bf4b60642b8bf00e1262780380001700c1ac9fbde8a51585d0042b4901efbdd0cc058070010a05e8a63f416a2cd568d25fa570d3afc, 0x7c2f65143d70300640d8000be0640c8004a26d40c8000580600c00009676c0c00002e0183593f7bd14a2b0ba00856920016002140a600e14004851a7c18623c6903062a7c4ae1a72e2e1407000002ba97e0fe2b8ce97f01d, 0x4de2406213d8a8c04010001e2325a302c0000100306b3ea7c4070070043e00b95a27e9022945602c5d02291f8a8a19ad8e44b6215a3844050000070021f005c0306b27e9022901b0945d022b53044001ee98f6a60a437bd6, 0x244524bc3370585b07a26f1204f5a30df01c00035bdd7be0084f01607c5d0228a16aedecbe05d30a025f094b00c0000306b044fd001002000018070077ca0087c0170d6901ee80402c0f8f89f5244524bc0280945b0160f4, 0x81acfa9f17bc0084f03e00e018071331a6900b387b188194350178000602382b5ec28c492fe00c0000208a1bc69c0c0007ba0084f03e31ed5c1486f7acf85eca287ae0600c81700001df28040d67d4f8bdd0042780b03e, 0x1ea0084f01607ccde15933480218328c401cf9c2e29818ab482706118d0f08743e10e2b13a89f0f4cd8ae1a26b0c607f00e0000f8020160042799b9331890ac32a400030003507b03011d8882b6fa71ce10fe39eca007000, 0x640018000dc4c20101f0c40f69bc2e03f54c0a00000407c4cc69a4010c59c3507b044570d3b415e62481100007c4cc3d8d30d4010328c40042784502b6cc7b0110007ccea00c8000d67c40304c08a004021f57bef74333de, 0x3600a9198827e01c09b00e82c00c02a3b7ce258368ed1702fe12a79640c149700e0000100b03e3e27d4a480e0003d40109e0080581f3df7baf78359f13ea0180084c08a038c78290def84a5819044488a482c2d80a076986]
private def sub_c_0_4 : List Nat := [0x7f20680309e0080f8152333e43b42a12e2004dc85af951a0bc4080e0000084f01607c3d40301a7f2fdc0737b3e305801805476f9d000b884a9e5751171a80a87685462c3605eb0500c000010067eefe4020210343d44f0e3, 0x1e4c6c2b8220000084f3f902c0f9bdbf700cf9d44be51708013c80e84a8ec1102a3e46180700003433c8b8f75d42562b022000f95000027ee0184f00e19e089fd0952800380012e2004c811000512f95018150042e226bf7, 0x3280bc0000400438c15021360208afbf08a8fddfc83e1f8089f3a897ca7c8080964006503982b000009fbbf90080840309e02c0f9bdc4d1f8038110cf233001728f28a603800416004fddfc89e0080581523330ca19b20f1, 0x9408402b00003835bde00c6186a8220000180109e00805810bf97ee038719b00548cc414542be0ac17c16044a1816186222c6c07000004fddfc8e34660101f1b002c0aca482a042208afbf013cf9df28961da25da41bd, 0xc0084f03e05661a2916f6ae1fa268fc4060d45c8935e659c49335056000073dd31ef7c3306b7bc0180109e07cd4c6a93f6af1347e20362e24ca59677c20ac3702f06ef81f117c0d20d16b02b0005fcb303400094c7282f, 0x4060f80206508a1ac0309e02c900b387e0dc0d58e81b1bc060e79a713456c0d800044038358060042780203e8a45bc3f03563a37817800044039ee98f7be0084f03e056d5c508fc2f8c5cc294b7c20ac0000e7ba63c35bde, 0x4463c3580613c0101f02f0363100b87b0401f8162400360000083e0081958e980030c822b0200011340100e7bef741586f7c252c1118f00c2780b01b50cd918e8f1036000073dd31e089ef8660040ac37be1296b28103de, 0x296f84100bb040000780200400012991b040000073dd31e1adef3df00c0084f00402c088158450def84a581b22234c7e1042440b00b8282d81b4104522ded202d81b0000059031b3000800000201cf7dee82b0def84a5845, 0x6c0706b00c0084f03e8ac38088b3362e114148000040380c82000e00435bde00c2780213330c3b59036b8ac3804f86d21616d7c15c0500000706b7ba0180103e31e06df38070320a4260fc040c5cf91860360006dbdf, 0x2604c0012a4640b8cc0130580004d8790560000100e0320800381b0d60184f03e0500ac7b845098c5c7e028000008070190400a014807002f9d4c01b7bef743300613c0581f24258cc80228610f50ac561816c8c747882b, 0x2d404c1704c4068001a02f0cadb42a0130000383580213c06c030282e83dc03bde00805a26a0340005417b6d26a1b81815c34ee481a0001542ad9b02f000f741609d7c20b8000553b00b0000130f004c0002c02696409800, 0xb47481b1d15640740001301cf78e383e0440100109e036059bd8fc0ca1a90186b40070817b7a6b05709213567c1b80e80005a4d4a811808eb959d01d0320000d80e0d6f79ef8060042780201607c01c0c8282e80ae158f7, 0x4c0007b0280500012991c0500000109e0360581f37b1f804c1117480007588b812da0740000401cf78098220042780d81607cdee268fc406194ba40006a064358061ee1a9eebdf38e075f03e27ca18d1035527e165a20e0, 0x3a116158650d4038358061eef781745627e00400800002270670ba1a428009001000255a21bf05c0006d81304406c0706b7bcf7c0109e02c0f9bdc4d1f880c0eb1712652c101677c21b9eb3d844ef5c1402603a000130bc, 0xca038358010240818ec4d66e311200180020001f01304406c0b00213c07422c2b8000d40706b00c3ddefbdd0ccf9431812052b296305a0bc080000db7be52c103e17b0f5913bd70500980900007c04c110040360580109e, 0xd60187bbde4811589fa8666ecf45d047406248180180000041f01304406c0b00213c07422c2b8000d4020650d403835bde7ba01a268c366e311201670b269d7f2f61240480003e0260880d8160042780e8458570001a804, 0x37e06417b6d002000073dd03af7c010010565a8163d97c0f940d81613c116158138000f81103502418d10ba70081943506b00c3ddef3443d841c0cb6d69007c008000240f80982200806c0b00213c07422c2b0ca1aa0000e, 0x7e8fe0448140082d40b00e50cc083a80e0000060b0897e8fe0013fa7bc3480a00416a34cb3ae5116038000010040105a8210d60180000213c0100b03e00c039ef06b03604c1101d08b0ac7bc000d41941a812030d10009ec, 0x16a2392015a8ac141812fd1743c8ae3465f880c0a8130000040201682cfd05abf8112050092402b4a198107502400000c167f0fd0010897f4f786abdd13c0100b03e0fc039f807026c1949e8fc85605cc782e02400000c16, 0x480054ba04544405400002002fe1fa0897f40184f00402c049a23e77cc40878ae5226191279731280900a8002660084f01607d05835bf90544506781e02605000001024f9d4c1697caa240109e0080583a1947f43484e06b, 0x5fa0620b06b0060151dbe77ccfe4d815c84aa61d037b2d2801c91002bcfe80a8001e4004010047e8fe0449a7812fe9f310208204e2b17408a3680c0000020084f0147e8901a217408a8880b80000c0040109e60434c0a3f4, 0x7e0c480a80000c0040100402c0540c00e7ce238aa93e0d60500bbf97eebf478b100c8b946792b01c0000a80e192038000010043c80bbf47f0224474090300020b06b7ce5549f07702e000030010042780201607c05479017, 0x7e00180080213c0f9fa3f8112569fd3de17e05c0934400e3c4791585ca2c1a4111100181ac806000005fa00213c5d022a2202e0000081502e0540008e89e1d40b8000080383800202d0580a0177ce6b47893e02a05400136, 0x43700180000498401000002008010007df0700100007c0580109e00200e2a44d1661adfc9140020000080213c0100b03e01cfc03813600d0583580300a051f3bf92be5605fa980265a4200b06f600c000150080389b070, 0xc0680d00004c0600b41e050000070b004c000070b80480000b0180c807000002fc406000002fb8058000060040600a00000c0080a01000001be700e00001801016018000025ce008000040340140000300202002000, 0x26c568ac3481000600c9a52dcf21051ac78a0697d3371cc0600000a004018023f4360fd8082226fc7500d0002fe154a301900002c0200a6b20580b94966e6c00c00020a05c0b8004b05d80b8002fe4d00b00013693851015, 0x3a0000180107006c0000a008018038027e8fe0448d216a2300d0ba2aed122b01a00002802006004035fa3f81123485a9b0020230d1081174d54701ac21a0680000c0040200500400e0340a00b076055fc3f4112271fd3f0, 0xe00c0103b7e80600d01d2aa4f8120e06671580c00000800403803004fe1fa0897f4074788f25e85cc4a0241983819981d00000403803004fd1a23308ac5cc4a02403a0000e801006ec8008000360040e81d0008ad163f3, 0x1e4080672fa156c519028d31ad640f800004004018897f0fd22b0e00820800000403c01c018020243e1fc3f4112fe82315527c55c120f11e5158702a720c1c40f800006f980f00002605003c330e2ba5e0bc040c0680000c, 0x1e4a9c0c00000c010010897e80607c1fa03efd8080228ac3819ab791020600000200c014043f47f02246909c174339902fc156088000020180380900b00a0200200a0760600d1fc1f0055fc3f4112271fd01f5a6acc0b019, 0x8ac44c700202163c4792e5552af80fc3304cba5e02067908281993c55e0a00f8004621a01400004c01c0a43c7830f5033c004c00003a9804c0009c91203e00006004004049fc3f4112fe81d8182e81146780f4440800d0f1, 0x1c0480101302801c0600a00c010028b50303c95fbf87e8225fd2be1e2aa00f8d21390cc132e9780819e420a066495578280784f1941193a8c9c098000080200500200c0380900c02605003805030fd1fc0891a4271fd0b5, 0x1a42718a0ab5f8040188d03a80a00000800401c0300440c225fc01f19c2e9fa0d21380f013afc0200c4681d404c000070040040500900700a04dfc3f4112fe80c0f257c3c40f8660cef01e1ae25846058a2c707808000008, 0x7f4060792be03e81813028262090aa973302b1d710117860e4e600f5e85d008800024038020070045ccaabf87e8225fd01857c07c0882501ebd0ba01100012c088110000441d0110000080280800c01044bf803e3385d3f4, 0x1e55c0c0b5148bd00b0192e6251ae811000038090140040200280600801c44bf803e3380c3f4138fe8788f257c045e03c507273007974316be855b211fc45daab2307a03c0001201c0100180700a05001020026fe1fa089, 0x1567e98a35502204c7c93178a0440000400a0280400300401c44bf803efd8673f4138fe8ba2fa156c514680f2ae074fe15c048dd8b9813000014010080140100580300201c44bf803efd8673f4138fe8ba2fa156c514698d, 0x801c0080300403c028081284f9fc8452f2bd0793301f03219007a0220000100700c011fa3f811207c079570224c0229d40620887c0e303a03c000020100180200500e05044bf87e803cab81f19c271fd1747ec62d7d01d, 0x30000020120160280100e01875822ad36880580c9f5594e60098160004e5270fd0260000201401e02c0701201a01dfc84527c04471aa50721bd69ab30260580c2dc2d4610088001b62200c0001b204c098004b4b5009800, 0x1c66c0082e854a9fc3d0390dec822916f53a05970abe5663c4118152aa5f1b33520305f40b9f5032dcdba81d03e0340009939c07c000b7610074000f618206400007024004790162aab0c0c0b102c000248180300012d2dd, 0x2f20487c11922e05990a7c5d4a913a89f354dacfa817306034003121e2d480b800008021fc8451541e855afa02c00007805010ba19007a0240000a0060080200280e01a030090070160280100103c03c0d8113a8759fc845, 0x6340bdb68fe0240000200200c03c028082e8fddfb17931628c7f2ea6421e80880000803c02806004020050457f2758ea00d7ec634c597902cc847f35a3ea201b680d0000100281401e0200300a00401cea1d67f21140880d, 0x300000200200c03c0280802423cba3f77ec5e4c5b215d41e80b00001e00803008008028089747eefd8bc81251a73c1894e02400003004014008c598d6b47d40901200000807804014020031747eefd8bc98b31affcfe080, 0x34ab8058000060040380f03605c9f0945fecc07901b00001c079552e6bfd980f20360000100a0100180200f00a048479747eefd8bc80d51a73d9394c22eba80c8000040200300401e0140908f2e8fddfb1792f45308baea, 0x1605caa9735fedd87900b000020030020140100180100e03c0a00b00a030071747eefd8c68190304fc090810220580e1180f462cbc89f6da7d40daf734e23c602fe2b09908b93e07a2517fbc51e409c732c77201380a813, 0x642c545513f606030000080160344fa7901c0000780800a02c06ae84ea1e98b00c0000180200f00afdc0b117016ba0058000080180400a00401c078121020440b01c230fd9fb9740304fd7b9a70325e4c598d13e1e9b69f5, 0x140088981100002c0200c01a3e09900e000024010e001a000048f5018000048028ac02c000050040180200f0100340580c13c2e0072ea22e35004b0533a2f40480001e0080400500c010060f819e38c8b97901cba93e08f, 0x60040380b01a03010bf97ee2e18b0bd60abe0409352ba5702901527c2505b015000028038047eefe4108152aa1dd880f102a0000580d01801da20b61e25cd88015000024078020104a00980001a0180600b21604800009, 0x6341f4008036e8c1c7900700001c0a062086f14018000060040380b01a0309f09416c0040000201203c058040100140981200c4298181017a1080b0020000180680b01e0319aaf91460580001300a03c020060100440900a, 0x1e034088120100180580400a04c0389e3f8008ba0452be5758b01617aa340802d60abe04795c006c698387d1e4005bb00100003c0680a022048040060160100281302a008ba0452be5758b01617aa340802d60abe04795c, 0xa04c9380100000802006020008000072e801c000030020140980e62c01c00003008018ea00300000c028130240058c0030000080302d006000010160040000080602404c02842004000008084ea0040000e0020040000a, 0x1c0080201603006b330020000180d01e0040100b]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2344 77 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 477984 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 477984 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 477984 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
