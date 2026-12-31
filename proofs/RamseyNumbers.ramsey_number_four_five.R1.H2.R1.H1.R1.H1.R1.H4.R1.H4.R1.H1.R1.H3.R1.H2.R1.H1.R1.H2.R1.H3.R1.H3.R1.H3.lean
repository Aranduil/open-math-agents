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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (148, true), (58, true), (162, true), (141, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x100001031c0000031800000314000003, 0x140002030c0002031c00010318000103, 0x1400040318000303100003031c000203, 0x1d672230276722301d1f2230271f223, 0x29063001ff43301d5d2230275d223, 0x1806518b000573630005716300068063, 0x35610000314100002d41001405948b, 0x3da10000418100003d810000396100, 0x4942080041c100003dc1000041a100, 0x518208004982080051620800514208, 0x4a02080051c2080049c2080051a208, 0x56820800526208005a420800520208, 0x496308004563080051430800494308, 0x51c3080049c3080051a3080049a308, 0x494408004a03080051e3080049e308, 0x498408005164080045640800514408, 0x51c4080049c4080051a4080049a408, 0x51450800494508004a04080049e408, 0x4a0508004605080051650800456508, 0x45c6080051460800494608005aa508, 0x516708004967080051470800494708, 0x4a07080051c7080049c70800498708, 0x498808004588080051480800494808, 0x4a08080049e8080049c8080051a808, 0x45c908005189080051490800494908, 0x5ecb08005e4a08004a090800460908, 0x5aaf08005a4f08005e6c0800526c08, 0x514710004d47100049471000569308, 0x49671000356710005d471000554710, 0x498710003d8710005d671000516710, 0x51a7100049a7100041a71000518710, 0x49e7100051c7100049c710003dc710, 0x4e0710004a0710005de7100051e710, 0x5e4710005a47100056071000520710, 0x5aa71000568710005e671000526710, 0x5d4810005148100049481000314810, 0x5d6810005168100049681000356810, 0x5d88100051881000498810003d8810, 0x51a8100049a8100041a810003da810, 0x49e8100051c8100049c810003dc810, 0x4a0810005de8100059e8100051e810, 0x5a48100056081000520810004e0810, 0x568810005e681000526810005e4810, 0x4d49100049491000314910005aa810, 0x356910005d49100055491000514910, 0x498910003d89100051691000496910, 0x51a9100049a9100041a91000518910, 0x49e9100051c9100049c910003dc910, 0x4e0910004a0910005de9100051e910, 0x5e4910005a49100056091000520910, 0x5aa91000568910005e691000526910, 0x5d6a1000596a1000516a1000496a10, 0x598a1000518a10004d8a1000498a10, 0x5aaa1000568a10005a4a10005d8a10, 0x4dcb100049cb100051ab100049ab10, 0x5e6b1000526b100059cb100051cb10, 0x59ec100051ec100049ec1000568b10, 0x520c10004e0c10004a0c10005dec10, 0x5e6c1000526c10005e4c1000560c10, 0x4a0d100051ed100049ed1000568c10, 0x49ee10005e6d1000526d10005e4d10, 0x4e0e10004a0e100059ee100051ee10, 0x5e4f10005aae1000560e1000520e10, 0x5ab010005e5010005a5010005aaf10, 0x5546180045461800569310005ed210, 0x3da618004586180045661800594618, 0x51a618004da6180049a6180045a618, 0x45c618005da6180059a6180055a618, 0x4606180051e6180049e6180045e618, 0x5ec618005aa618005e661800526618, 0x458818004568180059481800454818, 0x4da8180049a8180045a818003da818, 0x45e8180045c818005da8180051a818, 0x59e8180055e8180051e8180049e818, 0x454918005ec818005e481800460818, 0x45a918003da9180045891800456918, 0x45c918005da9180051a9180049a918, 0x4609180051e9180049e9180045e918, 0x458a1800456a1800566918005e4918, 0x5aaa1800568a18005e4a18005a4a18, 0x45cb18005dab180051ab180049ab18, 0x51ec180049ec180045ec18005ecb18, 0x49ed180045ed1800460c180059ec18, 0x4a0d1800460d18005ded180051ed18, 0x5a0d1800560d1800520d18004e0d18, 0x5e6d1800526d18005e4d18005a4d18, 0x51ee180049ee180045ee18005aad18, 0x5a4f18005aae1800460e180059ee18, 0x5aaf1800568f1800526f18005e4f18, 0x454520005ed21800567018005ecf18, 0x45a520004585200045652000554520, 0x45e5200045c5200051a5200049a520, 0x5a4520004605200051e5200049e520, 0x4547200056852000566520005e4520, 0x3da720004587200045672000554720, 0x45e7200045c7200051a7200049a720, 0x5a4720004607200051e7200049e720, 0x568720005e672000526720005e4720, 0x5549200049492000454920005aa720, 0x49a9200045a9200045892000456920, 0x45e9200045c9200051a920004da920, 0x5a4920004609200051e9200049e920, 0x5aa9200056692000526920005e4920, 0x5e4a20005a4a2000458a2000456a20, 0x45cb200051ab200049ab2000568a20, 0x51ec200049ec200045ec2000568b20, 0x49ed200045ed20005e6c2000460c20, 0x4a0d2000460d20005ded200051ed20, 0x526d20005e4d20005a4d20004e0d20, 0x51ee200049ee200045ee2000568d20, 0x5e4f20005a4f20005aae2000460e20, 0x569320005ed22000567020005aaf20, 0x3da628004586280045662800454628, 0x55a6280051a6280049a6280045a628, 0x45e6280045c628005da6280059a628, 0x5e4628004606280051e6280049e628, 0x458828004568280055482800454828, 0x4da8280049a8280045a828003da828, 0x45c828005da8280055a8280051a828, 0x55e8280051e8280049e8280045e828, 0x5e482800460828005de8280059e828, 0x456a28005ec82800568828005e6828, 0x5a4a2800458a2800516a2800496a28, 0x49ab280045ab28005aaa2800568a28, 0x45cb28005dab280059ab280051ab28, 0x55ec280051ec280049ec280045ec28, 0x49ed280045ed28005e6c2800460c28, 0x4a0d2800460d28005ded280051ed28, 0x526d28005e4d2800520d28004e0d28, 0x45ee28005aad2800568d28005e6d28, 0x59ee280051ee28004dee280049ee28, 0x5e6f2800526f28005a4f2800460e28, 0x567028005ecf28005aaf2800568f28, 0x5547300045473000569328005ed228, 0x3da730004587300045673000594730, 0x45c7300051a7300049a7300045a730, 0x4607300051e7300049e7300045e730, 0x5e673000526730005e4730005a4730, 0x458a3000516a3000496a3000456a30, 0x49ab300045ab30005aaa30005a4a30, 0x45ec300045cb30005dab300051ab30, 0x460c300055ec300051ec300049ec30, 0x51ed300049ed300045ed30005e6c30, 0x4e0d30004a0d3000460d30005ded30, 0x526d30005e4d30005a4d3000520d30, 0x45ee30005aad3000568d30005e6d30, 0x55ee300051ee30004dee300049ee30, 0x5a4f30005aae3000460e300059ee30, 0x569330005ed23000567030005ecf30, 0x458a3800516a3800496a3800456a38, 0x5aaa3800568a38005e4a38005a4a38, 0x5dab380051ab380049ab380045ab38, 0x49ec380045ec38005ecb380045cb38, 0x49ed380045ed3800460c380051ec38, 0x4a0d3800460d38005ded380051ed38, 0x5e4d38005a4d3800520d38004e0d38, 0x49ee380045ee3800568d3800526d38, 0x5aaf38005a4f3800460e380051ee38, 0x496a4000456a4000567038005ecf38, 0x568a40005e4a4000458a4000516a40, 0x51ab400049ab400045ab40005aaa40, 0x45ec4000526b400045cb40005dab40, 0x45ed4000460c400051ec400049ec40, 0x55ed400051ed40004ded400049ed40, 0x4a0d4000460d40005ded400059ed40, 0x5e4d4000560d4000520d40004e0d40, 0x51ee400049ee400045ee4000526d40, 0x5aae4000460e400059ee400055ee40, 0x456a48005ed24000567040005a4f40, 0x5e4a48005a4a4800458a4800496a48, 0x5dab480051ab480049ab480045ab48, 0x51ec480049ec480045ec480045cb48, 0x49ed480045ed4800460c480055ec48, 0x4e0d48004a0d4800460d480051ed48, 0x45ee4800526d48005e4d4800520d48, 0x59ee480055ee480051ee480049ee48, 0x526f48005e4f48005a4f4800460e48, 0x5a4b500056934800568f48005e6f48, 0x5ecb5000568b5000566b50005e4b50, 0x5aac5000568c5000566c50005e4c50, 0x5e4d58005a4d5800569350005ed250, 0x5aad5800568d58005e6d5800526d58, 0x569358005ece5800566e5800526e58, 0x5e6f6000526f60005e4f60005a4f60, 0x5e5060005ecf60005aaf6000568f60, 0x5ed060005ab060005e706000567060, 0x526f68005e4f68005a4f6800569360, 0x5a5068005aaf6800568f68005e6f68, 0x569068005e706800527068005e5068, 0x5a4f7000569368005ed268005ab068, 0x5e6f7000566f7000526f70005e4f70, 0x5e5070005ecf70005aaf7000568f70, 0x569370005ab070005e707000567070, 0x569380005ed28000569378005ed278, 0xb9062010b1062010a90620109906201, 0x99882010b9462010a94620109946201, 0x9ca22010b9882010b1882010a988201, 0xb5222010b4e22010aca22010a4a2201, 0xbd083010b5083010bd622010bd22201, 0xb9ca3010a9ca3010a1ca301091ca301, 0xa48e3010b50a3010ac8a3010a48a301, 0xbd4e3010bd0e3010b50e3010ac8e301, 0xba0c4010b20c4010a20c40109a0c401, 0x924e5010bd104010b5104010b4d0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010ac8e5010a48e50109c8e501, 0xa49250109c925010bd0e5010b50e501, 0xbd525010bd125010b5125010ac92501, 0xba506010aa506010a25060109250601, 0x9c926010ac906010a49060109c90601, 0xbd126010b5126010ac926010a492601, 0xa25070109a50701092507010bd52601, 0x9c907010ba507010b2507010aa50701, 0x9c927010b5107010ac907010a490701, 0xbd127010b5127010ac927010a492701, 0xac928010a49280109c928010bd52701, 0x51062090bd528010bd128010b512801, 0x7106209069062090610620905906209, 0x5946209051462090810620907906209, 0x7946209071462090694620906146209, 0x5988209051882090734620908146209, 0x7988209071882090698820906188209, 0x7a8a20906a8a20907a8820908188209, 0x6a8c2090734a20906b0a20907aca209, 0x6b0c20907acc209062cc20907a8c209, 0xbb9420909b9420908b5420907354209, 0xbc5e20909c5e2090b45a2090ac5a209, 0x828830907a883090728830906a88309, 0x6b08309082c830907ac8309062c8309, 0xa388309073483090a30830907308309, 0x59ca309051ca3090a408309083c8309, 0x728a309081ca309071ca309061ca309, 0x62ca3090928a3090828a30907a8a309, 0x6b0a309092ca309082ca30907aca309, 0xa38a3090938a3090734a3090730a309, 0x7a8e3090728e3090940a309083ca309, 0x62ce3090a28e3090928e3090828e309, 0x940e3090938e3090730e309082ce309, 0x83d430909394309073543090a40e309, 0x73583090a416309083d630909316309, 0x620c40905a0c4090520c4090a4a0309, 0x6a8c4090820c40907a0c4090720c409, 0x62cc4090828c40907a8c4090728c409, 0xa30c4090730c40906b0c409082cc409, 0x6a90409083cc4090a38c4090734c409, 0x7ad0409062d04090829040907290409, 0x7354409083d040907310409082d0409, 0xbc1e40907358409083d6409083d4409, 0x6a4e5090624e50905a4e5090524e509, 0xb24e5090824e50907a4e5090724e509, 0x7ace5090828e50907a8e5090728e509, 0x6b0e5090a2ce509092ce509082ce509, 0x734e5090a30e5090930e5090730e509, 0x940e509083ce5090a38e5090938e509, 0x7ad2509062d25090829250907292509, 0x931250907312509092d2509082d2509, 0xa412509083d2509093925090a312509, 0x83d4509093945090b35450907354509, 0x83d65090a316509093165090a414509, 0x73585090a4165090941650909bd6509, 0x5a50609052506090a49c50909398509, 0x7a506090725060906a5060906250609, 0x7a906090729060906a9060908250609, 0x82d060907ad0609062d060908290609, 0xa3106090731060906b10609092d0609, 0xa41060909410609083d06090a390609, 0x82d2609062d26090829260907292609, 0x93926090a31260907312609092d2609, 0x73546090a412609083d26090a392609, 0xa41460909414609083d460909394609, 0x9416609083d66090a31660909316609, 0xa39860909398609073586090a416609, 0x625070905a50709052507090a49c609, 0x825070907a507090725070906a50709, 0x82d0709062d07090829070907290709, 0xab107090a31070909b1070907310709, 0xa41070909410709083d07090a390709, 0xb3d270907312709082d270907292709, 0x9316709083d47090939470907354709, 0x941670909bd6709083d67090a316709, 0xa398709073587090a4967090a416709, 0x7312809082d2809072928090a498709, 0x931680909414809083d480907354809, 0xa398809073588090a416809083d6809, 0x83d6909083d4909073549090a49c809, 0x6a883110a4989090b35890907358909, 0x62c83110828831107a8831107288311, 0x6b0831109ac8311082c831107ac8311, 0xbb8831109b883110734831107308311, 0x828a31107a8a3110728a31106a8a311, 0x82ca31107aca311062ca3110b28a311, 0x734a3110730a31106b0a3110baca311, 0xbb9431109b9431107354311083ca311, 0xb3583110b3163110ab163110bc14311, 0x6a8c4110bb9a3110b39a31109b9a311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0xab5441107354411083cc4110734c411, 0x83d44110bb9441109b944110bb54411, 0xabd6411083d64110bbd441109bd4411, 0xbc1e4110b41e4110b35841107358411, 0xbb9451109b945110ab5451107354511, 0xb358511083d651109bd4511083d4511, 0x9bd46110bb9461109b9461107354611, 0x73544190b35861109bd66110b316611, 0xa4144190b3d441909bd4419083d4419, 0xb3164190ab164190a31641909b16419, 0xabd641909bd6419083d64190bb16419, 0xbc164190b4164190a4164190b3d6419, 0xbb984190a3984190b35841907358419, 0x828e51907a8e5190728e51906a8e519, 0x6b0e519082ce51907ace519062ce519, 0x83ce5190a38e5190734e5190730e519, 0x9394519073545190a40e519093ce519, 0x83d45190b3945190ab945190a394519, 0x94145190abd45190a3d4519093d4519, 0xab165190a316519093165190a414519, 0x94165190abd651909bd6519083d6519, 0xac965190bc165190b4165190a416519, 0xa398519093985190b35851907358519, 0x9394719073547190bd205190a49c519, 0x83d47190bb947190a39471909b94719, 0xa316719093167190a41471909414719, 0x93d6719083d67190b3167190ab16719, 0x94167190b3d67190abd671909bd6719, 0x735871909c967190bc167190a416719, 0xbb987190a398719093987190ab58719, 0x729062106a906210a4a07190a498719, 0x7ad0621062d06210829062107a90621, 0xa3106210731062106b10621082d0621, 0x73546210b410621083d062107350621, 0xa41462109bd4621083d46210a394621, 0xb3166210ab166210a31662109b16621, 0xb3d66210abd662109bd6621083d6621, 0x73586210bc166210b4166210a416621, 0xb5206210bc1e6210ab9a6210a398621, 0xa3948210ab54821073548210bd20621, 0xa41482109bd4821083d48210bb94821, 0x83d68210bb168210b3168210ab16821, 0xb4168210a4168210abd682109bd6821, 0xb3988210a398821073588210bc16821, 0x7a927290729272906a927290b520821, 0x82d272907ad2729062d272908292729, 0x73527290731272906b12729092d2729, 0x93947290735472909412729083d2729, 0xa4947290941472909bd4729083d4729, 0x9bd6729083d67290b31672909316729, 0xac967290bc167290a41672909416729, 0x941e729093987290b35872907358729, 0xb5207290bc1e7290b41e7290a41e729, 0xa39492909b949290939492907354929, 0xa4149290941492909bd4929083d4929, 0x9416929083d69290a31692909316929, 0x9398929073589290b4169290a416929, 0x729283106a928310a4a09290a398929, 0x7ad2831062d28310829283107a92831, 0x73528310731283106b12831082d2831, 0x83d48310939483107354831083d2831, 0x93168310a4948310a41483109414831, 0x94168310abd683109bd6831083d6831, 0xbc168310b4168310ac1683109c16831, 0x73588310ac968310a49683109c96831, 0xab9a8310a49883109c9883109398831, 0xb354931073549310a4a08310ac9e831, 0x9bd4931083d49310a39493109394931, 0xa316931093169310a41493109414931, 0x94169310bbd693109bd6931083d6931, 0xa39893109398931073589310a416931, 0x7a928390729283906a928390a4a0931, 0x7ad2839062d28390a29283908292839, 0x73528390731283906b12839082d2839, 0x9b948390939483907354839083d2839, 0x9bd4839083d48390bb948390a394839, 0xa316839093168390a41483909414839, 0x9bd6839083d68390b3168390ab16839, 0xac168390a41683909c1683909416839, 0x9398839073588390bc168390b416839, 0x73549390b5208390b4d88390a398839, 0x9414939083d49390a39493909394939, 0x83d693909b16939093169390bc14939, 0x9398939073589390ac9693909c96939, 0x73549410bc1e9390b41e9390bb98939, 0xa4949410a414941083d49410a394941, 0xa39894107358941083d694109316941, 0x621820005a1820004a1820a41e941, 0x639820005b9820004b9820006a182, 0x5c202000542020004c2020006b982, 0x5b282000532820004b28200043282, 0x542820004c2820006b28200063282, 0x6da820006d2820006528200064a82, 0x6530200064b02000543020004c302, 0x543820004c3820006db020006d302, 0x5410a0004c10a0006db8200064b82, 0x4328a0006d90a0006490a0005c10a, 0x6b28a0006328a0005b28a0004b28a, 0x6d28a00064a8a0005c28a0004c28a, 0x5c30a0005430a0004c30a0006da8a, 0x4a1920006db0a0006d30a0006530a, 0x4c2120006a192000621920005a192, 0x4c39a0006d2120005c21200054212, 0x6539a00064b9a0005c39a0005439a, 0x5432a0004c32a0006db9a0006d39a, 0x4c3aa0006d32a0006532a0005c32a, 0x653aa00064baa0005c3aa000543aa, 0x40006d3b20006dbaa0006d3aa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xd4000000c4000000b40000009c, 0xffc00000ff4000000f4000000ec, 0x10340000102c0000102400001014, 0x105c000010540000104c00001044, 0x13440000132c0000108400001074, 0x1394000013740000136400001354, 0x13c4000013bc000013b4000013a4, 0x13ec000013e4000013dc000013d4, 0x1574000015640000154c000013fc, 0x177c000017740000176c00001764, 0x187c00001874000017940000178c, 0x189c000018940000188c00001884, 0x18d4000018c4000018ac000018a4, 0x198400001904000018f4000018e4, 0x19a40000199c000019940000198c, 0x19d4000019bc000019b4000019ac, 0x1a1400001a04000019f4000019e4, 0x23d0000031d000000ee0000015d, 0x515000001d5000004a5000003fd, 0x46d]
private def sub_c_0_0 : List Nat := [0xcb196400657d4ca2f2c000caba8f2d657001a932b655cb3954006a4cad9572c655001a932ae57cac00350e54cab95b2a800d439532ae55001a872a65400198f3f815cfe0033f680cfe00354ea6cfd9ff3f000d53a9b3f67e, 0xcdf9c337800d53a9b37e6f00195351ea82fe5fc00656d47aa1106b2001a8f54ea84c3ac40067fd5fac0006a3d509db57800cffab757000d4995cf1ead0019ff55eac001a872b929d560033fe5ad540032bea853f9680067f, 0xcafaa5416bc00195d466bb00195d49eba0019ff5a6b3d6dadf5c5bed720032b6a849dae00065647dadc00656d4c8e35b000cdfa9b54656ce28e91a248b7dad4006a5d52aa75a000d4baa7542add6600337e71ce000354ea6, 0xd89b14006a9d51a9556abcb73b10006a5d50b0761800cada991a6c200195b51ea6437b0400670d67ad35aeb9d7bafaceebfd817ff5c800cafaa14d6c000195f53288d7e0033fe58cb57ff5f000cff9c35d6bbd796775e800, 0xd93ad7656c8bfdaf4006a556db280067fd73af6c7e58ce1b1ec859dd91adf5c5bed920033fe70d73b1f5b6c2d7b676c86bed91af4006a5567b20006bfb1fb0762ec6b8fac763800d4daa32ba8853572f63000cffadb616c3, 0xcafa015967155ca6b66ece001aa75465750ca7eff6cd001a97532b2d9800352ea655db2c00654d4ba98c76c7001a8752ea625daf40067fce1ae763ebdd87b2762dfeb1f9635c800d4baa15e6c90019ff386b9d8faf6c7e58, 0xd85b4f2c6bada9b50005a8da9b1f67523dabb5000654d4baa4c6ed500164ac7eb4da80032b6a8491b4c00656475b480066fcfdaa751e80ce297535a67be1b4400663d63b3f57df0da000351ea84e7b3c0066fd4ba9b3f6a8, 0xb99b70006a3d529776d800d4995b531c3db400350e57249b640067fd73b33386cbd8fb3b686d1da9aff5dde3d83b5b6bd23be1b636a000ca9a8f5497adb000351ea64c7b5c006a3d4c99b6b000cffae766670d97642ff6d2, 0xdce0032a6a3301b9800654d485c372800cada8d126e4001a932b1cfdc600350e56229b88006a4cafa98ea6e1001a872b6a920db80006a1cafaa48dedf001a8752ea925bb78006a1d53aa0a26dd0019c35dec0d69acf58edb, 0xdc549376eee9c9ba000656d4688777000d49958e66ed001a8752935dd80032a6a3307bac00654d485cf75000ca9a94cbee90019ff5fe58dbdb7f70525a99b8b71ee4dcbb9b73ce4b2044774000d439588891100195352994, 0xb07bcc0067fdd1b7b6feefb8fb2f665fede40036f6dfdc163ee3ec1de20033fededbfb872c6bfdd1b6377ef0ab5b2f665fedd00032a6a4d525ab78000cffb5b6bddbdde0033febfcb1b7b6fee0dd1ba7756ebbfd647766e7, 0xcafa908daad25a636afd2525c74e6eef7001aa72bea4d4da9750d9123674e6ed5a25c46c006a4d4c7e77b000d49aa106ef5001a932b9ddde80033fee8db1bc7786f2de9ab779000dbdb7f706cbde764376ef40019ff65ecc, 0xd4c41c83800cffbcb746dedbfb8363ecbd9948f616b6b73bc80067fdd1b7b786d8de3b2f666d0de5bd379d5bdebb8f56ef6dd5b5f7bef2001a9754ea8d43a9b52656dee418e14dd25d56aafaaddee00354654d4da9750ea9, 0xdbdb7f706e8de563f78ec120fb6b58ce1df1beb74000d49aa7541f4df40033fededc1b0483ec2d6db177c6fad97b32dcef8001b776f55ad63386e5ef9df400352657d507737c800cffadb616dfdc19635fd9ddf000350e56, 0xda9ad36aeb3d73b1f5ee70d7fb036cebba47b076d6b6d85b737e97faa46acd7d35dfa0032a1af35e0032a1ab3560033fe70dd1733796f8df7bf287efd001a875415edf800351a67df600351a6bdf000270cdddf5bc8006dd, 0xde5b06ca000e01bda6ff01001aa72b6a4385bff80000d5395b2bea6d49950b51d3386750b5d23dfe00350e56d5044088000cada8d0eefe0019ff7eed4dabae766670d97b1cbfeafd9f7372c65aa4754b611aba486ac0067f, 0x19fcd5efdd73af7386e8b2848f2d6fedde44776eeede537b805940019feceee4d97b32c85cddabb9a926fe001a872bea824648c0067f357bf76a6b4dabacf5ceccce1b2f63ebddd17337c6fbdfd736ca658d5644291f01, 0xd4395c8f11e0019ff7eed4d69b5759eb9d8f9c0d5d94db773091ef9cb4426716fe2d9b0b69d3c3726daa6109001953541b636c0032a6a83726e400654d485b0b6000d4ba8671560261388006a4d43a8f2b1c521287671109, 0x9ba4b8a314aab53d556a08abe4b800656d53aa119ce2001a932b6a93846ac00656d528bcb6000cada8f54a1a23c0033fe70d73af763ecbd99b536aefd213ae88f16cdfdb0b77523b9bb876b6f89c0424006a4cae758b6000, 0xddfae75d1abbb7abf75ef8a55b9773d5bb2bacf5a6ccbe7b50001abdc047b716e3dc937f5d00035647b74111ddbbba6f6b90019fcb61ab9c447b386e8cb196b55eadd756a26fec1db5abc97594001a9b50ea9d4baa352663, 0xd50a18b6000ce04248f5942d86bf5fec0d77b3f6befbbc642400656d53a872bea4384418921dd9bc6bc0067fce04275c96cd746ae7111edd1bbf6a6cfdcd4a8d7eeadfa6e69e12edb45b000654d4c6a77e800cff9c08491e, 0xdf7be084d94dd137ab5946e053777d800cffbdb81000d43a98a31460019ff7c6f8000426ca670dd1b5370cdddfc00350e57d4c4736a000213af2ca16cce1ba35fed9de937b67ed7df778f5d800d4995f549d3b280032bea9, 0xd5064f7d800dfc4275e16cdf178f7c000213653386e8df1bef81cdde0bc1f7c000cffc1f83800e03af7834dfab5bd759d5fe0e0035eed420e6aeca6fab1f57f59f060019ff82705001a875314ae08003526a63ebc0c00670, 0xdd5bdf87000d4995b541cbe1a0038497bd8f56b85f0c00195b2bea4d4d953546a9d4a5a8e99c2a4663b855c755bc2c006a8d4795ac9dcb441c2800654d47a98bd97b001953526a62d7c24006b32d996b61dc9e100032a6a5, 0xdafbfb5df11d9173789000cffb2b88800df1bf884d94ce1ba3566ae9bfc400067fdadbf800109b285b3386e8dfdbe0bfeb2d61c3e6eedae1349f7c00020faf787593e1e0033fefbe11acf86527d71c37596c3e1757356ef6, 0xb9bb2765d87e340038bf18b0fc640067fd87c600067fd99c5c00670df1b5f7f109b29c5b8bd6be2c0033ff17e2e003521ffe2e003521fbe2c003386f8dafbf884d94e27c52b5f15001a9354208e280033fef5e26003386f8, 0x19ff71712001a8752ea8269be0001092d9aef58edbd7978f70ed4ce1c475a6c8df1c42706b40019bf3f6a9d49a03389ef3f67fec1f10001a8752930df000084d94ce1aef7c6fedafc4389715e2dc6b81703ad7aec00719, 0xdb7af2f1ec12f79c37df1aa4fc6c0067fd7138b61ec4da7c680067fcb5963666c3d957ff65000d77b6c8f6b1213af2ca16cce1ba3776d7bc7b5370eb4b99be38c6c4a3138789715e2dc527af16001a84a5f160019ff71f15, 0xd624275e16cce1b2ae6718d9373765000ce1c47645cdd940035dedb23db6358909d785b338659d5db2af197bd83c6ee66c8e3958693552dcbbb75bf1da6badc0067f373c740067fd6fadc00654d4a63f8e0002125b35deb1, 0x19c08496cb29af35deb123db6f8b6b7dfdb22f1eb4da9b86e66b3df1c6364ec49c3bb789d832120033fee4d900035dedb23dac484ebc2d99c35becad7fbd36e5e3e365ef60dcce23b238e561a4dc57695b9d6e0035dedb, 0x3c5757419e2fb4b60efedaf056296bfdb60033fed2da400361eccdedbd6afed2000084106b1d61b3e2f6ca00000c00eb3e31aedf13fd23dc56166bc00000c011abb290535d800cffbaf756e9ab9726ca6b70004240a6b4, 0x3400b6d9abb29c460f659d7f1b76d8000420836e6c2877c440067fd6db700001b00206b656db0420836e40ce23b6c0002104000c01001ddbbd20c6cb7c7b077f6d782b14b2cf1100008410702e070336e00004208001802, 0x1a875292ce4000350e56207c7c006a1d4c4f38f000d43aa49d93b00000c01107da9af60af1c0004272071b001907206425ef90000003005b836fede829c5800109c8391400644c839157b6410019c00a7110000841001b, 0xe01c9b93f28e53bc9f1eb0e2ef9f93800d47a992c729001a8f54a55e5000001001b29beaabeb1d65ac22658cd55c9c006f0e47c9793000e2babb927250006aeca525e480033feeae4600088123df163391000d4395c8cf21, 0x628c558b1026280033fe72ce600354675ce40033fe50ca200354673ca000337e72c9c00326650ca2c1726800c9993727306c980033feebe58002abdc3df3cac00002003ac7596b07db6335716c899ca80072203606801801, 0xe118a3e0d31a3196310006283446880062a34c69800d0e334674628c40018a8ce19c0018a0cd19a0018a8700e00018a82504a0018ab16632c5400314202c64006a2632c58006a2630c54003140dc1b800314048090006a2, 0xc54ba9782d8c578a400670c83935762f2595838002cac1da07412ca00183b14e81595a11650002d82d849df968492e3280062a24c4980062a2d85b000e079340d81a002094380ce8bafbcfbbef00006c0d001d0e09037025, 0xc9d9433a672ced89320641c9b8cd6d6465ed90d792ec594b680064cce19000ae4eca19d339676cf19eb3e67d5a590726af75dcbd321e02c218d1752cfc9f8f96fadac46b68006815a4b4800670c8190726e4c5eebb97a643, 0xc86bd975646c9ebbb292dec76bf3016385a4b7f44e8dd19cb800670c819372660ec86bab27e75d0fa2705afac70b7f4568cc49a3796800c9b9c320e40c1d90d7b6465dd94b14e4c5d593d692dac04b797e63bcea00338015, 0x420800d007e0503381e4c7dbc240dd189009b020bee8b87db98800d4e1042080062a0a41480087b03ce773000186b4a61a00138b2601b03583b96f2e4930e415043903cbc006a708610c003140540a800670c8190726e4c, 0xe660018a8b917200084f1bc9d9473a673c9983b21f2e5ed9e32367ac539f398f320019f40b73100191744e960400840d00400e007797027dbb227143b819c0f26f09db5a5f4672fc35cc014f3106d3e4fbe8dc49cbc0071b, 0xe034e27c5d50829afc2ab8090cce745d000c54530a60000100381a043af395ef2e1200c00be2dab188107027dbb227143b819c0f2681b005b862244b7dfa5b44c65d2fa3397f32e67a3712734001c0f26f17e042e4fbd80, 0xc8bcdb0d60ec86bdb232f45af8d39b800e37bcb84ee1036068418e614917285de408210c1acd5e6c0018a0a41480018a0831060034b703d2fccb0d7331cd8939a80062839873000c8a06c018020031138b81a8965b35e025, 0x4279100400e06810ebc04006c01802003c9f9572be51ca7793e2dc3c27816d5897111f6c0c2d9c5f966c8e07632c764cc9b93a716acca30ef3a6738c5cd23e4a28bbcd79be763ec2e07357fe680018a0b81700038d909, 0xdfc1e073096babd000031412c258003140f01e00001b03409068e768150e4b89cd943cfc006a72e25c40064dceb1ba079dfe7c0033feb8e7a0033fee9e780033ff3ae7600350ea5271ce8006a4d527a39c800d49a98f5f38, 0xcedd0c0071be2e0100d021d7806f3c67acf9cc4618f08153cac402a06bd0ba18003586de41742001a9cdb9b7001a9cd61ac000c50780f0000c50618c30019178bf41802aaed7f19389d0400645e2e7f4e771985eaafa0800, 0xd0f82f0580062a0ac158002120841001a009af3955c3d540080096ce45be670efe899b6001c48e7847a92f158191b76064eca39d339f3d2f7b0691c14e779372601b04bcf86747c8fc25469f3fe81d0650971e87d1000743, 0xe8a0037f07912f75ba300062a25c4b80062a1e43c800c8bc6f0d687d2da5e92d230400840d0028da06e47e90c48a2aa7c6e0840a415ca3c160a91fc39e8a00322f1bd0fa5b4be89d1800b46e8e515a3e3702bc17a4348000, 0x39c7799e5fc001b0326ef953877c93500e92000b8f43e8600074746e900018a8e81d0002e1ec0c9a1d45b5c6bd4a73a380062a1d43a800d0fa581081a0040077f44cdb05ef6091ea4600e2473cc9ba5f4cf32e8bd1b1269a, 0xd79cab9102000600800dc32d9be7554e18da5ef60efed811322464cc9b93b6c11ee77cf328c14a474973a73de2b9ce06744d0fd17a3c7c8fc257a0676cf19eb3e731187d23a1ca18fbd26fe2abb5fc64e25fc001a1da15fc, 0xd007e7389f54408ceb06ff4ba99d35d6be9e00353656b7d6bd1674e00195b5322ce9a0032b6a342fd30006a5d52a93a580000801c0d021d784ef8f71fe41c8791734e71ce7955fce51ca77974a0004278de4500e06810804, 0x553ad552680ce3d390ea2f47c717a79dcea164d3f2885177e2cea8243a00351ea6cada910d9c3abdd40006a4d4d9bf3f656d53aa32bd873a870f38e80e9f6fac9a3e45e8e94329a53f677a7800cdf9fb526a6d5195b54ea3, 0xcdf9fb51e56d53aa32be80ce288119a4eb98a194d29fb3bd44006a9d4baa32b6a4d4da8d522a943a880e5f4f45f7a2f9a5843a00337ea3cfdaa7526804d79c533a5d3de7ecffd6b45e00337e7ed4ba8f2b6a8d49a9b54e57, 0xd51a934067138a97535a6745fd3cfa20d4115ace2800cdf9fb2b6a8d4995f536a343ba03389c5e9fd40e59dcb269f8ea28851757931a664b174ce2800cafa9b2b6a4d51aa751eb538a7bceb751b7c86ce1df3ab4984e2800, 0x43ba00e2ab6ce2acf689303969ccc02214c7b18eb5cb4fca2ee75c950475800654d4795b546a9cae954bd21aa489ed41286b9c7580066fcfdaa751ea5d51a8768e80ce37c12aa61bd64b28195e2b5420e5800cdf9fb51ea9, 0x261b44c02664edb1b66dcb2387528c4e0288578ad1ef3f67fe7a9440019fb37ea1d4baa353657cada8f2a1c52619c559e8056c874e5a634e660110ec6d9b72ceb27e42e5e29098000195b2a6a1d47aa337ea5cfda9b54e57, 0x38aa31445e338a0033f6a5d4d9bf54e57ce2abb402b2da2a98c05e3504a4eff1c5001a9b2ba7e5177e8c0000cdf9fb52ea6d46a9b402b2ce2ab931a664b17acaf000cdf9fb52ea3d4d95f546a1d53a934067143a7155b2b3, 0xcada012723eb5e7580066fcfda9b52ea9d51a8f2b1442bcaa5536805659c5572204e69daf5a17b5e8e91f5b338a00337ea5d4d9fb54ea8d4657b402b2ce2abb671c54c29cd3b5f02bc0033f6a5cdfa9b2be7155da01596d1, 0x5839c55e1f53f27aebe9c50019bf3f6a6d53a9751e56d51a9340671288ab9592a62bcaa4e29d638285eabde841a820ee1440019bf51e7ed4da974026bce299d572b2ac27700066fd5195b389d6b668e9245af3ac0033f6a8, 0xd4ba9b50ea4ca8714a22adce2af3402c1e21b44c99343ac7709818f9c04f26ccc42d04f0006a9d4baa33f66fd4da9338e80288af1609d655bc40af6d1aad578f59dc001a9b51a634cd7aceb000cdfa975467ed4da9340144, 0xce2af3402c1e2057b689344aa962ad55e3e87a0984e726000350ea5ca84c0c7cc42780033f66fd47aa354ea4d4ba9b2bea1288ab738abcd00b078815eda24d0e293c4aa962ad55e3a67d0985c79fa4708e000cfd9bf54ea8, 0xd5395b52671d0051156abc582470fa9f9b0670b7f91c0019fb37ea9ca9a97546a6d47a84a21343264709618a278ab738abcd00b078815eda24c2af2634cc72ca594fa104700067ecdfa9b51ea8d53a9352ea12384b0a22ad, 0xcb548f63f0ab1facc98000cad95f5214b27073cf1d2529e00352ea19b95649c138001a9352e542e665eac94b0004709874b27963f2c525b23ba4a2000d4ba995313c001b8b71ee49b84d00066302a4c00066fcfdaa352ea6, 0xcadaa51499700006c0d003003d2c9e3e27f647b6d42b3260000d6bc037c70010013576537d6bbe73d2caf7272e707b60c4bd63ca2ab98f00195f5327e2e60039cef0b286afa674d2605780011c2604d0a214fdadbae92e58, 0x62a31462800e379163bc2f0828f29e1ef0019178df17036068018010483473b43947688adf460556ade3b9dc0019373ac3d8c288ce5800cfe53ca7800cfe52ca5800cfe4d09a0002de5ff7dd5738a0032a6a4d505bcb7800, 0xe3800c01001e6865fa674d38bcac9a6b1d65ac21dbe28bc52df6ed5d9fabb8114fc99937274199ba5b328f172f749f3a67339633a5147c1a6773a0676cf19eb3e7311867bd558c53f6770006452d97e3a72844790a0fd800, 0xe59b1f8ba0d19d28a3e0d389e97c42de8557012199ce43a0018a88510a00326e75e608340001b0340080091e9c512cbdec1dfd49e266aa4100018a88f11e0032bea94f67fc00109e379141280400e087a518f035af01001b, 0xe89ca394cdd3b800352656382884006a4cae7450e80000801c10f4a31e06c0d002002770ff97311e877947298967700064504a06810ebc04006f8e003004004e29344110520f43b841b5760edad85ab8a7be3897936066b0, 0xd6117b67e87d2da5f996332f7935f6f02d640100df1c9480ac0be0b4ca1f81550a7dc0d90048e4740018a07e0fc0021ec614468bc0017fd6564fa6d20b1862914800ca9a94c518a00001003821e9463c0df1c3b9ce10ea21, 0xb109d12e8002d9b3f268b612771afca75490000b648a9482d8498ddbf28f8003151ba3740002100800801eb1034007583edd5d0679d8208bdb3f26c3bd0fa5b4be99e648bd1d746c49a691d000c8bc6c1482004206800eb1, 0x3cd395997e9bac7596b0876f88a5bed8bdb5789eaee05b3ca7c199bb9332716ce2e5ef28a29ce99cd1d23e49128ba4740ced9e33d67ce6230d2ea00e32aad30b594e888adfa67001b3f26eb24ea88ee0261001b3f26330, 0x4d6a0946624d34a4c00717d859351b0b9b6ca300071b03406c0141ed85933554b1aa40ad4a60b0551b210a355040038de4535810a674d2a7244d35800213c6f22f4a2680100382131e64ce29dcd0e06b5e020037c7001802, 0xc68ad80071b04208003eae819aa8730831491b2f20414133c81a8379aaacc006b10ea2d998dea416aa40064503601c0180103400810a0883db6b60be3d8e082106ae8190ef6164dc99ab20a6d5d0fa5b4be99e6586b98029, 0x27149a2673fe5cd0441e877052106c1db5d37616d5d5cf8e25e4cc9b938a7c0cd8fac728f2caaf9d386e73526aa65147c56d0873b67c46a2e07367db6277000676cef9e610800e3642722e4c56786b076435ed9197a2d7, 0xc3eb4a27800d0f881338000420100df1c00fd28c79933b9ce10ea21bf9ca394cdd3b800002007043d28c7993037c700d002002773a6728e53cd0ff97389677000109e3601003821e9463cc99dcd0e06b5e020037c7001802, 0x191484f1b5ef91b0faebc5b88000645212bdd76e46c3e00322f1b212bdef5646bf800179af1b8d7a800666cd19aae35c60019af23dc6000c506b0d60019ff32c770019ff3246c001a1f4446100042533e065a518000267, 0xe05c0e061dc001bc38047c9c25ef3f0000420837d713e290333c8005c6b4313e77001a898d66a001a898be68000c546be650004278de454cf13e302d25ef7f310e465a384b0faebc40b2b23ad55e58db320005acb5316e47, 0x31fd2f8ff21e4e63c00109e379141082000806f8e01a00e004ee26789fc46302d28c31b17be218ef91b03ad11ad992fe2f65a99970966819ba296466ac3eb5565acac5f8df3be3ac4cb9713e391d925e4b15fd959e73f48a, 0x7b1e01b108a2b338c11cb0000801081a0090ef6ae4d00317b8b01be391f24b0b6126d41a122392c003228200420680243bc9b93000c5ee2c06f8e1cbcea0a535ca39008f01b108a734566718292c0000d6bce2c06f8e6bb, 0x2da0032296caf37e3a71c450921d9510807a10a3c67e0019178d97b0360691e223b7d4f155841320d643c2228739e4006a7320640000b6126d41a122392e003228200420680243bc9b93000c5ee2c72f3a8294d74f11e539, 0x26125e3f0772d88a727651ce99ccbdf130539f955b4250825ee02610572d74053cd6a8efa0349cf0adf3d731cf99f80071b0354f2a123b078d261e2b7d6a0035383c0780038d81b03401c209902dad6605078d000035396d, 0x85e25e2a000c8bc6cbd82100600800a3c4474f22a19012e7bdac8788a800084e45e3601c0d021d7863cc99c5e57ac801801d62f88106b08bdb2b2664de5465fa6bede2b0ef8b01be39c0a6e802d5d0678be79297cef6af1f, 0x4479f80001ae2c01c1098f327af395eb0297ac400bede2a00801eae833cedf16d504117b6564de5465fa6f1f2610ee4bc7e2d9c5d1481be39c0a6ee4cd647173ce7e8a83147442f8a80032282100400e0cf173f6aae2a428, 0x327caf95197e9bc7c01801d62f8b6a9302d9ac1f6f15005aba0cf17453b2b27651ce99cf8b01be39c0a6e97be760821de4dc99178a5eb238a7724b1cb92f1fa2a6760f03984b7408a60f020d3ca848ed4267e396001aab46, 0xdabc4f8aeaee059449843b8333773a16ce2fcecbde7345272f43a3a4908fa3f748e819db3c679cf59f3988c31e07bd2ea00e332d55582bb8072c0064504200801c19e2e7bd558c53f67bc00109e379140381a0420135e18f, 0x568cf11f0004466059b23a001a9cc09810019141082003401e060369f33481e972939338841ef0004278de4500801c1098f3267140d7163b9af01001be3800c01001e57ac7596b0d95ca9f114b8bcfb72664dc9c65f8ff4d, 0x63b150005afbd08722980062a3686d0000ea2d83a0b56b29200031416a2d4003140e81d000645e360841001a00f03326e4c0090ef5e71600600800e7541a0a535d523df1e24283d3887f4fe1d59a54e6d791399c8ea23ab5, 0x10688b3cdc1d9c1073c800c992c64e03c0558640b60ad003e327e684efb29adece000c5063eca0019c320641c9b93176306c8780b292f65f8b7b1de8000020d1143ccf20038db596484c64b000e368ec8434999c4c4b8981, 0x8767140df1c00600800c7c4903685b0756a0cc4531df39c7f619c8506d9e623eceb5f2589788399c5c67c40e06b9e40071b476421a4cce32bb38006a732a6540071bc9a0801081a876cc4e772cd6193003ebce2d14e2a496, 0x567c9f3c485cf47f33e40ee620f393800e360685c1902633ca4e20939a05a1e03ce4e001a49cd444cc38800038915242eff00073911b31da200322f1b00801c0d021d79ac2abf0de580835740ce2c77356488c9b9336a934, 0xfb69f1ec7e2eb4b8b1dcd55ab35772cd79ac2abf0d47d9e606488c9b9338e453557b45a10a68660a77ff10e4eaab9a000213c6cc849c1700680d80483c08010c3bd8593b28e74ce7b1f58007841aba066ac9119336d6c1, 0x877b0b26e4c003b0625803db4f8f55414dabaf38e23c39d6bd55b314bf78c4d744678aab93f48001c6c018020027f0b8c8599c4bc8ec47e8800322f1b0427150401a00800c014142690800dc1e0410ef616d529e00760c4b, 0xe1bcb3576ac911933551c500600800dafbd08ece207a90a4226717135954ba544732ad059829423e97a7c74f0019c320641c9b93146a8f68dd2800645e37c37966b00420800d00700800904420d5d0338b1dcd592200dc1e, 0xe69d23a7aab68429a19829ea28d4e6a3b5679d91f000e3791763eb00420800d0070090835740cd592200dc1e877b0b26e4cdb5b0559c0a9f1c9c1ab3c90a7f559800e3793001802002d24c82b4aa511fa5751001c6f58557, 0xce99cd1f687526aa6452b6cec8d45c0e6b6a72c00109c8bc6c0d01b008008109c541107810134877b0b27651ce99cc03ebc0070536a94fd6155f86801db5b05f1f17d8fcb2106ae819c58ee6ac91193225eaae38b491f679, 0x819b8401003db505743f2fe6a8f800654d465e0bc0002120100382131e64c0d7163b9af01001be3800c0100138a72cff973e428209a41483d0ee106d5d83b6ba6ec2d59ab8a7be389793326e4e9110335872cd8fc5f28d57, 0x82bc5ec76ac2f07739649fc9b933916b0e12f8b6aa3ecea834148324d73e4f7c9c3fb2011da93553cd8736765660038de33d14aaa30db5552003536a4d53a94f5aa4af2a4c0002103401c00804e2c06f8e4dde04fb758020, 0x3ec7344943956c0018a0921240038d803004006bcdf83f87559e32188e4d95b0002139178d804035c58e5f29037c700382131fca26e820e0503381e4eca39d3398017dbb23a66bc005b86259ff3265b2c64e2877c3401eda, 0x49644e71b2144653223d1826c5f5984e3001a9cbe97d0019178d820042068026c8877c0f26e4ce585b37081b00400f6d415e2fc0b84ed500faf38b71c8f83685b09392ed41a108547873a024a30646b020cce56c6419e35f, 0x7b6a0af17e0401d1e1ce66221602029938104c833c3ec7373b439e4e0038de4500e06810ebc2d963386eace4406c0100382a0838b71caf37e0e21fd3f87554209a9386b2674e3684ca85c8428499e40071be1a00c01001, 0xc54758eb000c54553e8000c541782f00000c0082ee6bb2a2c3e841c0b80031410fcd40031405c0b8002aa556d279a000e365f4c8349660737978002139178df03c9d9473a6730400840d6c8877cb24fe4dc99b840d802, 0x7b6a0af17b1dab38b1dce5927f81e4dc99c8b58709dabc715b679557c9da128414d78e1987a065cbea949c4767110e349e692d45c2b4e6c0ae1cc4708677f1e8166620c680d0b05d9a017be81d62262702e000c5444889, 0xce6005f6ec8e99af0016e18967fcc996cb1938a1d9783b9cb24fe4dc99c8801eda82bc5ec76b0e12f8b6aab305da1e32ca0cf3cdf3b2aa3ec39abf82e0019178d820042068026c800faf00d802003b862596cb1938a1df0d, 0xe07937266b02d9b840d802007b6a0af17e13b5400aabe4ed09420a6bc70cc3d72f05754a4e478477bfc846ce06cd26674472625c4db9dfa02acc00109e360100d716397ca40df1c00e084c7f289ba0838140ce0793b28e74, 0x3401364007d785b2c64e2877c377081b00400f6d415e2f63b567163b9cb24ff03c9b933916b0e13b578e2b3af37e33c9c43fa7f0eaa841351f2518b6358d0a674e356600322f1b00806b8b1dc90c08010ec8877ab39649f, 0x2d05a00064500806b8b1dc00e0875e020037c700180200263cc99cbe99ca3949787c53776aedadc3c0a0ac4b818fb78b96c3ffc0f966c8b1d6339164cc9b27f564e28760b959a3ecea83414a6b3df1e017000c8bc6c10021, 0xdf66d8dcd93a8dafcdc800cc7ba761ecfdcd518bc18ab86ad80016cdf3b0159ed7d9f57d59800bb774f942b3001aab575c37dbca135800e45bfb966c89bb384e5f0db188f80067f39672c0011edb05b32d5253960032a6a4, 0x198f74ec3d986aeca6fade1c0292d5f372accb9ab300198f9d6c3d99ac7596cfd5e86ee3ddbdbdb6687ab3001a8f2b6a6d5195d31a1bbb6a214d59343600331ec3d99adb5c6e456764f5fab6ba7d30bc1b937200331d20, 0x3a870ec1c58ab85e92a97a001a9b52e54d4795b546a9caf60d5e2aeacb5713997a43572e91a862f4003536a5d5195f54ea3ca86515e2aecc69d8c1dcbd8ca194fdc7a985ea2c000d49a9b51e633f27d4f5a634cc962b2a63, 0x87790ed6e53370e1800cc7ceb662b39bfb78b5d5a2f40032a6a4d4da9754657d53a8f2b2632d6750e1e632f4ac960f0a50d71cf5a1a2d600354ea5ca963e9198d3d60032b657ca9a93536a9d4698f319f93ebc00f596b, 0x4347fcb9a1b3d73890d800e53b5f31ee9e74752e99f53f3b650d21a001c7c9dd2299c6750d000ca9aa4ce99d001bd36cee6dcf36eac7203f2002e9ed9de936cfa8002d0886911d400198f9d17adafca4e1dd3db3bd27217a, 0x2f447b6c6b1cc7ba761eccd8c86cb66f9a4b532afeb6565b84f5a1b001953531a6564000bd6b1cc7b3361ec6e5172cb9dd356c86c00663e75b0f6617adedbd50dab3abf56b67ede9bb43ca317a00198cbd6e3d87b30bdec1, 0xd79c5b8e1b955686e3e0756a0cc4efa1b0019177cf1700400c00be3d830550d23c39ccc43cf41b120a415cbd436001a129c12f7010d000b5fc64e21b900198f6617a23c86cbdec13727fcb99eb2f40010da63372868dc800, 0x9fa7f598c780eab063f501cf20038b81b008008018017c7b060a81ae2dc73a1f40a020038df3b034aa95bc0e9f00c5608006282ec5d800df2cc1598785376215b0006becf0efab30019177c81b0060078bbe32f7b540d021, 0xdabcef9109593c5c4d6679bd1c652f9fd66ccc43c07b4bc2da054f28fc0d680c7806286c003140f61ec0071bc8a6b010820035030b88022d91b77c81b007c5dfded5002f8f9e73b009af38b71c556ad9552b717703a7c035, 0x9af3955c32d91b40df1ce2c8f800803891cf2917157db0338bbe32f6fef6aa1b8f82d83ab5066277d0d800c8bc6c0201be3806b8b021d79ca91f00200200e247177f7cf29173db860838ac0c7da5b236a1bdf2f8f60c15, 0x19178def90420800d007819cf39df173739e4211320653f681c783f85f4c83303de0032282104006803c0c9f3348fe8429fa7bc21000c8bc6d0d23c39d27280990cf20019e5013bd4040034139aace808000400840d002, 0x2f51b77cf223b993326e4eca39d339a1be8bcf814e75d830579ebfbdabcec4a9ef93c5c4d6035d87c64fecf90640da3c035001c6d552b7c67b0c0071b03600c00be300806810ebce2dc7198078ced02a7958806a0aba1035, 0x16a30f198290019178d83206d202475033f85f5980360000841001a00f0327ccd20845ca4f0420004278de4500401c0d02105dce50e804327af110f2a03600c00f38e39c591f26b891c5df1f29b865b010168e7948b8ac0c, 0x5c00084e4500806b8b1dc00e0875e020037c70018020020b8b473843bce510993e45ca91f26b891c5f9df3c2f4fedf1d22c99937276d52f7ca78ae51b870333a16cdf39ce36a1be8bcfb3a82906b1f24789d0840c81b47b]
private def sub_c_0_1 : List Nat := [0x5e00322c7c1b424da14a34787bc001ce3bed08ee000af37e0ea842001ac7945c3b964f01b0000360680100183d12c8f0350000680380400600800821d79b6f8882905dac7596b082e5b35544c05200001802002f96236f9, 0x4408c0d43bcb206c0100382bc5f26e4c0022e1551909388ed1e1c4872d0a5a82a14c77e19b310578f417e686339a90d8301da8fa2802f000c545623e000c54768ed000c5418030000c5445a1b0000080082f7d03ac44c4e, 0xe59ac37f65903600801c15e2fabb566aac9b93011822035c5b8e001b1970c1b4e2e1a5e225c3b084aacee501662640f78300e1196c047e10a0c00049f0600c000645e360881181a877937262ab3b94045d82f0600038de45, 0xca39d339e4dc9800c010013ec5c4e6e76cf1339a4c396839e91e6d11499f24e42288fcc7a212f0634628597d89c00322f1b684d254223b844fa00071bc9b930018020022ed5a19088f27368a1c8a9460f7800c8bc6f6aec8, 0x50826a4e1ac99d38d956cc29b460be97e66d14000645e37ac37f31e6425f8a6518d9800322804cb3b681aed5d599372601ae2c06f8e0025567bdf423c39d0899e09a89d14000109c8bc6c0201be3806b8b6ac3dfb6b2ce4e, 0x568fa1259ce6635f0383e8001aa80d6bcd5c00401be7d6170f6aec8e59bfb56659e2d25f68c7e685174535b68ba0038de45d5563386ce2e440132cedadfc0d76aec8e59ac35664dc9806b8b01be3927e28579bf07f4fe1c4, 0xc9d9473a673c9b930018020022e33b678cf59f398a941077918ea49cfd11cca93699db6c003316841c125df98ba00322f1b04408c0d6ae00200f2c81b0050578bbe7d91af35558c9c50ef86eb0b87bf81ae4dc98aae2ec47, 0xe380c2284627d11f1f7c650600038de4504408c0d6ae00200f2c81b0050578bbe7d91af35558c9c50ef86eb0b87bf81aed5e59ab326e4ce2cfa2bcdf83fa7f14245d16d1fb6dd7f66020df4000213c6f966b0dfdab355659, 0x350ef6aefed5993726716037c70ee331a022145daaa3200bf19ca390020c8413199cc74b882f0000881181a009ab800803cb206c016da82bc5df3ec8d79aa8c9efe06a7fec64e2877ac2e197806cff76af38e1303326f16, 0x400e0af17d5dab326716e3927c17bef8a0cc041d7fd0f1873ae8ac660bc001cd3bcd0628000c8bc6c5e72cd9127f6aaaa321271f44802104c66717163b3e041bef0002e05ce247d00018a8bc1780038df2cd9127c11023, 0x493bfda0a8d05e00352ea9cafaa32b6a6d46a9156a7b50d631105c3bc69637f800e379145e6d5c9aaa8c83e8e6528e4023c2104ca9ccce9f25cb74800e37937261dc663404382aab01ccb6d80004408c0d6c8877cb32c81b, 0xc9a06b8b71c3df1399e33039c20da157f14d18719e8a3de0032c87a135bff6d800e360881181ad91aab2cefe06a7fec64e2877c37585c32f00db6af2c03600801c15e2fabb5664ce2dc702102f8c5b6f74c506615eabfa6c, 0xc99c5b8e0013dead5f7c4789ccc041a22afeaa743e753de00084f1b04408c0d43bcb206c01003db50578be4eca39d339e4c3ec7f0e6e768732d5a082a149cb554c4e001cb36449fd61bfb2c81b00800801eda82bc5f576ac, 0x6db57966acc9b9338b01be3927f6d9efaf27f4fe1c49386b2674e37dec799b14d2fb460f7800c8bb23966b0dfdabb560859f34e4a697ea30fbc00645e59b224f8220460680243bdab9640d802007b6a0af17e13abb5664d, 0x2e27373b44e99cd27991f72273e76d800ced89227000e360881181a00200df3ec8876ff60664dc98009552b4e6511f986d104b6d9f7800c8bc6c026dae13ce01782204606b646aacb3bf81a9ffb1938a1df0de45ac2e1978, 0x88fb6f7f9cd4935e9f7800e36d06daa94dfe00355659bc70890e6db0000881181ad5c00401e5903600b6d415e2ef9f644e2877c35feed5e590335664dc99af38b3efdb75e99e24939cd25f780021393b28e74ce7937261f6, 0x4004d64ce9c64dca6d3988f4613417e66dba400675e65a27456db001917576aa8bacc54b070b011740064504408c0d6ae00200f2c81b005b6a0af177cfb227143be1bcb3586fe7fbc26066acc9b9335e716e38fbd5aee9, 0x6a7fc1b193d6170dfeed5d91cb39c7090450335664eca39d339e4dc99c5b8e722b1938b86c3b0600bcf7c627df5e6fc1fd3f87122eedbe613e412e96d2fa6774f2717313b4d02f0011f251891e4e0038de459c593726003, 0xdb196726daf8a68f3a79ef0008741803000047b6c1ffe424c018000d5daab2c80432606811ebc03600c01001db50578bbe7dfdac01a9ffb860bfa602f00042722f1b00806811ebccb3aab5700100606c016da82bc5df3efe, 0x7e1228e20b89392f60503c0540594a083bc9cd800645e37b6001801dfcf8f63f2cc9b930fe17139afc26725f0f4cc6429ce298537a8b244d1cc8006457dfba52ff2d00077198ee9001ac37f5e37e0755f7800c8bac2abf0d, 0xd59aab2ce4dc9800a441ef557cb79973639c7f5a13f04be1eb97c85aa44864b0834d097a074f888e4c76757f9380f396800c8bc6f5702303401c0181b003bf9f1f177faaae6eeb004503355659662cf12f875176aa8c85e3, 0xe6e00326e4c66cc78ef1266abcd800645db006c01801dfcf8f8bf2ce6497c3abf08fc7f442c04b0009799000e1acc5a820b39c23ed97320019178deb0aafc34e2eae046068038030360077f3e3e2eff66eed8d8fcb01140c, 0x5571fa455afbd114c5ca3b47897f9bc47e7c82ef288f14d82f0d209106cc18e99526d33853000e3606c018017c7c5f63eacd5596726e4c7e6c7812937d0f338d6195aa5bff9f000e379372674aaa46b0beccee6c82cefde5, 0x3bf9f1ec7e59937263ef3b9ba53707aa029a555190c67548419d5e892158e931e5a0033aedbd29b6c0071bc8bac2abf0d38bab81181a00e00c0d801dfcf8f8bbfd9bbb6363ec8e5808a066acd5596726e4c005cb7990b6, 0x37c737f4dd23d0ef6c007006005f1f17e59ac2066aacb39372600266221798580e6578df809a3f87119e2b432111e4e6d107b4e799000c8bc6d98f2cc9b930018020021e934c47568cf0fe17190b33897f320019178d803, 0x3205f598675001917576ac911c3411023035b238b01be39bfa6e91e87601c018017c7c5dfeed8e5903355659c9b9335e72de6482ce71fdb64fc33aa0d0f5cbe9cc8507a5ca964ce2108340071bd5dab24402204606b64716, 0x35b221dec7e5801e0601be3821511f30a720acc94808f02e41e81710a00364083444aa73a800c8a2f3576ac911cb355659c9b931f7e7590a4cb969ce3beca8c9172aa53388ebef001abb564f963c21796800e367f0ead52, 0x2f8f8bbfddb1b1f9640cd59937260029107bd06ab5178fbe23e7510a738fed397e1214b92692653399214c10a00322f1b179abb5648804408c0d6c887601e0664dc99c5b9693290a7f0e233697a21442800c8a2f011023, 0xe6021412e87d2d86b4be993de8351b0b9a731f1f7dafbd071039c8e504420d64ce10a00322e59178a08c93ef00113b4d20d001602db1ce3de00322f1bdb601c0d023d79ac2abf0d38a08b64716037c737f4dd23d0ef57003, 0x7cfac78ba6b7c62981780023db636097b3fe5ce918a60004278d82304406803eae819ab355659c9d9473a673c9b930c9ebce2c06f8e003003bfb5872cd90f8e6eec7e2fb608f72806d0ecfff2143a0c0e2d57e9bc34536db, 0x7c7b060a81a7f7b54bdf3ce77c58dcaab3b9ba680875176aa95bca08fd9e44af3fe819e398e7acf8a0800003005b6b70c154d600001802003bfb64419e2ef8e226e110a0000200732606811ebc05206c01801d5c0bc42bed, 0x7da47a06003891c5d35be3d83055fded52f7cf39debce2ccc43aca08fc2543c8ba943626009713580ad5b49d554adcdbcf82631e160f4002cb0400645d637a38ca5f3facc5f7800c8bc6f58dc3df247b8b81b00400c00a6b, 0xe639f33a800c8bc6c11023034008b646ddf248c0201b10a005f691e81800e247174d6f8f60c157f7b54bdf3bd79c5b8e2c13fa77e7eb500eb2804aca12e2ad9552b72633e160800e360881181a0045b236ef900806c42801, 0xd479572dac10000100d023d780080080303621624022818fb758dc32d91b5416f923dc5d35bfb7deb073a8cee8ea080071be2e06c010030029adf1ec182a069fded52f7cf39df169411f84aca1e7e5c7a02b6ced9e15be7a, 0x66c1e12f21e9e4fbf2ae60cc39894dd8827221c6380062a21c43800d44c532db1a204c5c438a818ed48438001102a5a9e5b000c509c939001a9ccc939190c309c800d4f97b2a800d4eb072ebef00195f51ac1cb8b0400657, 0xe20a104bdf84c264198d3c3fa8722a4d950400322f1b0460080080300806c42c48e2e9adf1ec182a5cc0d3fbdabca4bdf3c327af011716e39031f6eb123dcaee1968442750b66f9e7b1b5410b6557282d7de8e3297cfe9fc, 0x92f280b66b2e2f151a8284cb97e33ae5c0019178dec12f630d55190a788f35af40e639e33e67acea0022a6b2d82d643c2744456ff2e000d829843cc54001916abeb22e7b55412abaf3d38e2282001c6f2296cd6471768b42, 0xce99cf26e4c327af01171618fc4f8a9d438b55f58eb2e5517a26197e3e5b21dc979411f83ba82917971558c5af37e3a71fb5088ed1e108654d1ba50963ae26d2e8c3c340941ec78a8c6b06380062826c4d800c8bb04bded5, 0xe2d17a6fc4ce27c54b61d4b87ca8cbc3b3f6cc5a8261d875e6fc1d9504003596c16b29913a222b7e984006c14c2994fd8002139178d82f0460080080300801c0d885891c5d35be3d83054b981a7f7b579497be79cef27651, 0xb5f7a38c9fd3f8cc607ab643f23da102b51562541000c8bbe760f17434adb61de8e3287cfeb3156c0037c923cb877dafa9b51277ac465c001c6f22cf96787f0b8cfd99c5372e000c8bca41180200200e2473ce77c5f5e022, 0x3245ca7ecce23a4228fab6001c6f229329fa710ead1f35864a6754f24cad80071bc8a08c0100100606c42c48e2e9adf1ec182a5cc0d3fbdabca79e73b327af011716e38a0b58f2bb86884ea16c247be79ef158db0332e6c3, 0x93d75812ab60001e43c44ed6a0038def92471f24787413a0af19c9e47e095a0e0b5379e40031d69c77b3a800c8bc6c5e17b00e4ca7e9fc661972404d50f1002c40438000038de4535864a6754f24d9700064556d3e6691fd, 0x9aa1100b8250651e02200062a1f03e000e3791726e4c4d09a59b4000019178d8220460680116c8dbbe491807002fb606003891c5c0dbfbdaaf8cbdf3ce77b0d5b4009f3348ef9fd3245ca374fd99c474a651fceb9e44aeb5, 0x4d6f8f60c157f7b54bdf3ce77c5b8e07c0891f2478b50571ba4014da100cb05e9005502815000e37914d617e99d53c9346e0019178da1f0f848f6097bd6a1e58ec4ea64258bf04429a42a84346064a700b8440000100df1c, 0x682a6d44d880540038d8220460680116c8da4780080300801c0d885891c5d35be3d83054153364bd8cc61844d0fa5aeb69951483415000e79cec128328f61100064504408c0d0022d91b77c92300200c0200703621624717, 0x4c811000109c8bc6c02007c99934178c7db6a081180200200c0d885891c5d35be3d83054b9f29e79cef27651ce99ccc981ad7808b8b71c818fb758f2bb865a1109d42d9be79ec6d56d6bef47193fa7f207cf98000a99821e, 0x2da8029e61a4799e69cd4207aad8001c63aed073c800c8a0881181a00317801003891c5c0d804d83054bda6be79cef8b2b6a2b349349923053669e4ce210ad8006451780100df1c2653f642c8e070097a301756c0012eb30, 0x2b80ae4782b001c6f2296d40075f0d34604a0f44e1218f1cc000315138270002754ca6080bd4607ba4000645e360040201a047c57588070362141145e8768bc0144c2d9acb89ed50071238ba6b7c7b04bdf3cd79b0c222b6, 0xe2fcef9e26b7c6fef60f29dab054b98c7db6a0815713e2a750e2d57d63acb9545e89865f8f96c8768bd5b579bf1d391da3ca73d2b48515e600ad8eb363b25bb3f5d613647c1283d8f00a8002744c8606274cea8c0f705f46, 0x5400011822036068038040060081502b819c575741910a5e81500004608801802003c0f76ef4831b2df1ec1dfdb5e0ac52cb20ac00109c8bc6c0200732606811ebc045c580df1c00600800e4cc9b93b28e74ce60bc42c48, 0xd648a76393ca4f633a6a8200198f2d65850570fa6729b1972f5c6d3d976cd41000cc7aaf2d658e964f3905cbd83b5f6b729b27422716b8da7bb2dca820019fce18c7001aab2c802003bfb5844d05e000038040460ab9c98f, 0x56c0015b6ee505acf64ed0cc7ab75591ee51b10966b6d705a110f2ad700032c65aa41beee1d93279ca800282d93bef59e63d5baaf2d5f0ac247b946ed259b10b4221d714815b000d4ba86accdc2584b000663cb59614117f, 0xe61cc89b35f528a0ec2730000c743c6769e5cc80071b685bef7c16d3af355af91d57a65557e3da4292f9800000600800ebc05dac7596b082e5b35544cd70001416b3d93b40b5ef8cc7ab72d65856db5f5c55cdf5c2e70907, 0x26f1c2a9d002dc65a6a91da4242393f379183683ac9cba233b9b8000360684d02d9380970d60b1cc0b124e76873cdc003140580b00031505a0b400645e37c6359eaeb07ab27aa84d55bef60e592f749c8f6d86a01d650079, 0x5afcfb21f3fc9fd0400109e36bdb232ea5df8bb9f8005d99db1ee245f4b5f01638c4ba056773e0019140d003005abb8b6ac0360be6f91ed5400758c46d67051426fbcb31376097ba4fc360af18df1b638e4f5b07cc15f2b0, 0xdb1ac40df4257c30558470aa7400cb137a111f419075ba31c000315182304007282797afa1000e3791484e4c3f9934fee4eca39d339ec12f647b6c3506781d65048c0f22e33b6789e502b3d1390599f19fb62cfa76f232f7, 0x50996760c152f7c637def8db1ac7550754cb283a2418a42af8c1553e8a00040a23655d10c147de880038deae036068a6112a06d194a283b082e33c40acf40c73e731e880018a8811020018ea64ced3cba1800e31bef7c728, 0xce7937266fbd825ee93f0de5064eaca21e705a20aef8d71c70ea9fd3f9d0638400e86fbf2af4566c990c0e76cf102a90e7a4459f330661cc4a53a3f31063d14005cea0647fa3800c8a0100df1c035c5ba180300447b59c14, 0xcc3cc731031e8f1c0006a708c11800645509b04bdf18df7be35991edb1ac7556590ea99650744b1b4855f182aa7d1000109c8bc6c0d00400600b57716d5806c17cdf23daa800eb188dace0a284e31966268c756d93b28e74, 0x9bfac623718cb313463ab6c9d9473a673df7b04bdd27e1a0a403f283275679c410c9b9311096882a47b59c14df1b6237eb8e38a139b9d53fa7f3a0f458e1003a1befcabd119b2643039db3c40aa439e81ca22cf933b30046, 0x21393b28e74ce793760f2823dac40d81a0084dc89f4280099681c3a41a0cb43e96d2fa661d000d4e6c0d8000e365ef6c6b1c67a2a10a838c39f33edcfd6a1d23e42100042722f1b055aa801001007ab80201ae2dab00d82f, 0x26efd80b832a10fd800109e37917261fcc9a7f4eaedbc9d9473a673d825ef946d88430e89094de6fd07939c421963690b2a32d0e80071b3586c2677410002e75ac4e6602e39b800e37930bded89aa6b0d852199d0ea1d000, 0x42722f1be31ab3570c756db6f27651ce99cf26e4cd55bef60e592f749f86cdfe5156510f382d1be3599d53fa7f2c2cf9874cd9fb181e6f485fb000e37d0d322227df9db2ae33cc0a5330e62e6e0038c728d63d095f2b0, 0x1916c2b503b3ad40071bc8baab7dec1cb25ee93f3de1bbe08f6d8d5dab210a94874af9581379af13a7c96e32cabe6ab4e23bad690f272110e800645e37b04bdf18df1aceded8538e765afabd55e4da274ff0f25b793c3a, 0xe3800c01001cb3aab566ae8de0be6feb1db047b9444689bacf7c6fbe305ef608c782956693c1556c5a39c221e1b93326e4e8219473a6738e1b6dfb4f5b070eb5aabe5604de6bc4e9f25b8cb4d523a53290b242101e393bf6, 0xa7a433a2800cfe600c0000caf95b521d138363b9b800037c700d002003cdcb6123df312c1aeb1db53841a8000360680180200313758eb27c505f59f370004273a4700004272743a00042722f1b00801cc982a05206b8b01b, 0xe9bcb37dec7dc206c0398057c30558137a7afcccb5468fa0f449dd1e9e0038d973b1dd377081b00efc786efbdf19372635066224d059df9406004bc64a37d16a353539c8ee9eb4907aaf705f48001c6f22e4dc986b0b94d5, 0xca39d339e4dc9806c0d751682d1849f529405c4d60b866d50b3b6788729b01e67ae639f3a900012649850c7dea40018a8a114200084f1bd91b8727651ce99cf261de512cdb3b26c9e56f09c887ea20018f173e2f7176458e, 0xdc33752f973e2fca2e2ec8b1dd37966fbdf1acf6391edb19372631ee9f6e69aabe5606b0cb4d5a7a433a7800e3791770cdd4be5cf8bf28b8bb22c774ddf7acc8f6d8d639372623b479d3fa5752e9e00084f1b63dc5f63e4e, 0xe51717966c8e9163ba6f1fdf3c377def8c987391dc5130030558464a374f7a2937a8d1f41e893ba3d4800109dc393b28e74ce79372600200277da332a8a3744ef2891405c81e825ced1ea791258a20018a0a01400038de45, 0x35c580df1c00e0d770cdd4be5ccc9803002f8f8bf28b8bb22c774d00447b5882ed67053963f1df3c377def8d8fb6326f48e9e82fa95b9a6aac3a2d1be8a0038de4ddc206c038019bbac5f8a0bdb047801be3d8fc5c17173, 0xe1a0bb7def8d67b1c8f6d8c9b9312ff45b07d3e9a9ac32b357a935957cac0cb51ba7a433a2800e37b208f26c4bc87ade752001c6f7def8d8f9372621c9b64226a97de90d655f2b026f46fa7800df0af557936a35d2000645, 0xd2da5f4cc0b001c6f6defbdf1b1f26e4c172a2a3e48168c2485f9dec670953603d66182c5f753000c505f0be000c545f8bf001c6f2280706a5ccc981b00600770be3e2e06b8b71c9bbca2e2ec8b1dd378ff37e59ac5f8f13, 0xd8f9378b01be3887eded392fd357a9abe182ac0cb0178814d41283d2111eba98002139178dedbe59b210fd392fdacf8bdbddf7b8727651ce99cf26e4cbf56e51df4aa85d4e2740b51277da375300006c0d00741b02c1ee87, 0x7e682e28bf30004278dedbe59b2370cdddb047a9cf4adf7be35981b00e00c00be3e2fb1f27651ce99cf26e4c63dd45a0b4624ca2850c4e7e702c5c5429026b05fc7a02e095f9800c8bb6c0d003005ace0a6c8e59bef7c717, 0x5dacc8f6d8c9b933a9bf304a8f29a97132bd49983f300001c176f8d67c5c0d801b7b4e55f0c156065a8d8178c84dc1283d8f40940071bc8a06c03803003b85f1f17b8bb226eeb17e3be4176b323d937265fab73ba51da3c, 0xdf1bef86f13e59b22c7737e3fd361f745db6fcec1c0be9e0969a9ac32b357a910c6b2af95851b04a00322a6943f36eded392fc65a6ad3521102c00645db606c038030020d770be3e2f7176472c035c5b8e4ddd62fc77cf0d, 0xa5d9db3c40acf40b01e67ce63d1400645e37937262b5568cf2320003fe876e4d59e9714400003e2fc6135c2e7ffc35f9800e3791726e4c00e64c0d716037c700180106bb84b9cdd7c7ac76c11ee51b1f8b82e8c6fc6e2eb3, 0x32a605987510004249181a00e00c00be2dabbfb6097bc9d9473a673c9b932005dbe8a2d860ab0915ccba7c7d32d4f69429cea20038d94c24a4da6ab4e2fbd3c00109e3793b28e74ce79372601b03401da133c14265557ca6, 0xe265ec01802002d09a4f53662808ecdb688a23cc84869aa1f484487ea600322b42d825ec40a654eb6ca9e88f30521ea61262114026a96eea600322f1b03401c018017c5b577f64dc98008fe9fc3896ce3275188a756a65db, 0x2db5339974ae9f117a9800e368ef8117b693d4d57cdecec4d8844f29aa5b7a9800c8bc6f59f13aafb57816fe2967149a5c52f793726003004006d9deb476873a98b655722a22877e9522ea6108359357aa000c8bc6d0e702, 0xead706452af0f39d99207e87e0581e431001c6c0da0038d705578b5cf19eb3e731cfa0f21ff56001c6d8ea1e0fcd267faafeaa00084e45e37b5759f022f793b28e74ce7937260030040051df5316caac60c8a9164226a9ac, 0xe00c01001a5d4a947a9c88b6c95a08f693218e33300fd5ea0103cb820038dc3132ad250f1c66610c40071b68448f59f02e27b04bd807035ae38b01be3800e9752a142a7253431b640b41e88fa7b21a43926e9fd55001c6, 0xe3606f3b678cf59f398e7d0790fee0800213c6c91ec10370fb81007e270400d003002f8b5997bc9d9473a673c9b9338b71c863704d61959aad24851c6e64c77a1c8f0fcfb2010458620035384508a00322f1b68448f26e4c, 0x9340018a87f0fe0038dab0247c0b89efe2967149a5c5d825eee09ac32a65a6ad3da505304fa9ce6521aeda0011e9a2f6694a500018a89f13e0038d923e05bfb6097ba5d4aba7f3240071ae0aaf0f17b1a083c5370c2e0800, 0xe2c06f8e48ad825ef27651ce99cf26e4c0054ba954afe94475479c69aacaa127322dc0b41e936a00c7b43e1a0ff5e8784861aa5840064dc999c24d64f5d8c1b21e525ecbe4b0e3bc0b26c6a8d5000ba97c160c098ea4d0d4, 0xe05388cbeb3dab042abc2387c48d18f51ea9d4e188b65563055848a9164de944452c26b24dcd52c200326195ce190320e4d29a5324d49b0019c320424642718ebb4193400338641c9a764e3b2a68465a120002139178d81a, 0x43f76e229d595e00326745679530cacaf00113957e8d6601e24787eaf51874568c86200084e45e3609794efed825ef27651ce99cf26e4c00e64c0d6b8e2c06f8e003004006e29ff2e7c850e8a68a307a0a93438a52df1713, 0xce79300d81a00600800f4a88aaa500743a50cc1a08804c89d092e768155ea438240480018a0801000038d99026335694000213c6f2281a00e00c00be2dabacf7f64eca39d339e4dc98008fe9fc3896ce32431560cc657a65, 0x2967149a6db2f793b28e74ce793726003004006d9deb4768f10e024a986b0c0cd5b83d0d9813188a47da31d9242cda79a650480038df0200600800a00c66aa73b445cf22d45c48ab8200084f1bd67c0b89edb2f793b28e74, 0x6d0adb08f90dd4da4b304601fb19d7a8040f01649fea60038da3046000157f51ced3cba98001804da43f51000c50600c0001706f6633d159da30aafb6bd140071b38d7b00071b40170400109e3791759f13aafb57816fe, 0x37c700180200393326c3aca31c339825d83bfb94bf3b8a584ff973e4287453451db707a0a934296f8b89f029c465f59c10aaf08e1f12395e093a2c31561d4ce3b3167899557bec9bd9da054f20720900064538e71c00007, 0x23db63736eea6afcc001d63ffc850eddbdb3bd26d9d600174ee2ebfdb3bd0d793c3d7b7eca4de3ac00394e63dadb04bd9d6b8bb2cff9733d65840019303600c00835dc3afdf1980d96094003f600801cc981a055ae014f16, 0x35f376e694a5784d483000d4da9750ea8d46ab89ad5fa1e9cc9a800d4daa351a664edbdd3300023db6358f28a4a5b0ffbf33a92bf8ff53e97d52dcd35dcfd5800111ddb36faa000b87b2762558ddbd4c0058ea4462a57800, 0xdfdca4b09d623c094001d6dae9da28dc5e964f0b5dc9ab5650eb000cc7b8f7b6f5dd5d58d7a7600195352ea8d5395f51e56cc699b7ba204e64188daad31aa9292a7b50d632e2a1735e00354e56d49a9b50ea8d4b98c831c2, 0xe155314d12400195353656d4395f52663a4b638d4a7e23348d1a59d24877676119001aa752e56cafa87536a3ab84b5524df2284a4a57379bb5652c0250000a8038047ec090128240000978c17a05dac012800326094bdec1, 0x38446545a9fe168b11a238d884d6d9db954849000654d49aa72b657d4da97546a3cc6094f416a3e874ce15c955aa92aca172328e09227e5117eaedaae4e757c8c800cada9354ea5d4d953546572d474ce1663a46638d31a9, 0x19150f9a600048da128a538287a4db2a7b43c3818293c2840071b3f8638006453fa58400276cc652ae4edee96492c76e22940013b663dbf6509255cdc5d2ec714a0004926ff00248003526a8cafa9b2b6a9d4b98c129f4, 0x191499132001937260030040045b1dd9411144ac0094343cd64d5298535909f4001914a694d001c6ca614c001c6cd61ac001915559dd00048c01802002cc59e0a134d116941a9643354861d60019148610c001c6cc81a9, 0x1b6f63803004004fe44580087e879fd9aa8b319e1a5b42d45c4a043e0038d9b04580036de4dc99002879fd9aa5f79b21f43e0023717e9a487c006452fc5f80071b2fa5f40064dc98530a6b213fa002941a9643354991fc, 0x2c2638e21d53ac7d36da1f6608e222a734fd43cfecd54598cebfe8a8c27d000330d62200c0a7493d5ea3127e001b6f26e4c4b1354c965c9a49cc00645324648006dbc9a7f49950f99cc7a691824b00020017da1f354fea38, 0x182a21434a13aa2da22a1f470cc0eb000c99ac0bfeb13586566aa7e3fb43d44000388638b0f00678655431d53ac758001abb29bc292286001c5f5558ee25b7326e4c03406c01001d6312c91eb0ab3b1f5917fd6600ebedfa, 0xc8abb9fb00062832064000d4e664cc800c8a48490800e36ad15a000c8a8f15e000c8a7c557000e365b54d000e367c10f800c9b932ca01a03600800eb1897aa891f26d61c5eacec7d645ff59ef0df46ac0196131c712321d6, 0x17b326e4c00600800abc210d09a4ce456887222921586cfd01a158dccf991ee3d946637531221c66000109c87ba8006a7330660006455efb8c0071b40680c0064dc98b0ccc8c8ca4c3189bf621f1b96180021391a37000, 0xcf2d05209a6b011143812f93b3927607d13d2e64f5b18600b0c0831a28cf80031413c278006454829040071bcf39e40043aca31c339e4ce2fb1c6019555eb0e50c9ecf0cfe310cecf480ec02158ddcc714b3e001c6f3e215, 0x942654cb34112d0e422c1f5376c71ec625392759507f218c799f000006008009089c91f50e19588b9e73e000c8aad55a800d8e01001003d6505c9181be385fd4d4d5db90faf6712c99ac38bd59d6206b8b0016626619f349, 0x3b2000126fae000a80d8070060100d6bbd66fff6380205daca0b923e385fc14c10535357936b0e97ce78bd59e99aaaca001d63ca625973b1db721f5ec43fc58bc14ae246af781f43ad937266b855ccf95a8c15602da5067c, 0xe2fc98cc6f538ed09a499555ea1a2728adea002f655900400e0b8016636003849dcf8d273cb4134c27a22c3025e0b2724b9103bd4000c032b27b3e000bd9937260030040055e108330d09a4ce43b2ad10e445330003229d9, 0x5aca0bf26d61c5eacf4ce525e3556b1b280062597329563b6e71287c6af781f43ad0eb28c70ce793726123d8e5ff5c21f5357b26ab3edeaac2272afd1ad07460968c323ed889e67c0036da1fc677b21d6518e19cf26e4c, 0x2fc75800195d61acb58ddba989d4235b2e639f4384ffea20c7ab800c990eb28c70ce79db3c67a42b9355e1fdd9d3b023731cfa0c67fece001c6d1def50000100df1c035c5814824d77ce78002a00fbea0874bd660b801bff, 0xe73beb8001b006fff8bd59e5200b59417d55d3358d9400312cb994ac990eb28c70ce7c738b029357bc208178b1db721f1f4deb9355e34955f9db3c67a42b0e55a34267dc48eb123d8e5ff5c331d9d357aba8ae94a729ec45, 0xe720a803c10e97acc170037fe00b59417d61c5eacf4ce525e000eb18965cf5514ab1db721f1f487594638673c9b9335c6f5578d09a499555f9da1c9d655db6f19c4e08ca2aa61d6000093930070540100d6bbd660bb5874b, 0x2ffc03786fa357c5b8e0c032aabf3e2869439db3c462cf485798a3f87211a6713663b3fc3f481d9db6e2728a1a77ef67000e4cab867321b0049920b42d9c0038da3f47e0000201be3806b8b0290486aeca6fade1c03936bb, 0x5aca0beb0e2f567a67292f000758c4b2e7aa8a558edb90f8fa64dc9848f63eb83adb399e27e55c71eededb684d254e23fb658cebfe95d2e7580043aca31c339f17b1dc4b6e64dc996500d01b00400758c4be4dac2acec7, 0xd605ff58ef0b286ac01802002ab85b2389411144b74abb66053a47dc7a4dd3ab1e470001580c1de065557c4e55c2da3e93726cc876700067c0100df1c035c58148243576537d6f0e01c9b5df3905401e0874bd660b801bff, 0x3ac305586ce4709fa87ddb26ea22274ca512659a0c9e47f18abf82400193460eb3de1be8d5aae16ca2250a88000cc21d6518e19cf26e4cd61ac759efab29bd55e34147113b46a89bb69d2bd461d15a311c000c9a3055ae4c, 0x54000018014d6f8f6082e85dac8148000520100d716037c7003803004004150243576537d6f0e01c9b5df39821acfa582e7ffac7596b0d8fc5e0bd59247aaba67292f112cb994ab1d93326c3adb9c4b28c3e8e19ccfa33e, 0xd55b02eda7e00000f7d700e4daeceb6b33e9c5f65a3805c08811c033e8003586cfac28e000003002ffdf1822047bfb6bbf73e800378594357b9776ef4a487580000300400764ecb4d6f8f60efedaf0572cebf05208811c52, 0x360a80d1f4e380093f28806b18b70835001acf7c6c97ef3877d713e2960e31000d67c6364ed07ee0038d6b3510cfb60efedaf73611e595100033fecd67c003606bfd825ef7df1aa4ea20000030040bb58eb2d61b3e0b96c, 0x32a6608ea863300033ff0806a0000180205daca0bc29df2885fc82b00000c01001884f850e82a00001c0200300206c127110540d78bf184d6f8c14ed70440adf30240000680d9f40060081a8220460ae06715d5d0641a800]
private def sub_c_0_2 : List Nat := [0xdf56509bd009aeab8ecc242ddb6c0bdd89aa1c08449ee100032296e2dc003936fadf7be359f17d8faf7261983e8cf0caecd9d8710eaa863300037c6bd57aabc9b4ffd9a000d5aae38fb6ede9f4001c9b2618e5359e6764d5, 0xe985e2917570004f015efbdf1acf8bec7d7b93726003004004d5d94df5bc3936bbe72071f0c05e99ca394978827384b9f21d65ac291c3406b7276e46fd586615f2b0e113b0b09c43ab401431ac32d356a9921330003268c1, 0x9bd357a417deb80014d5ec9aad27ad195a5dd6c0010843937bad00046271f6dd85eb200322a31462000018022780aba64132e7ca415eb3e2e004cc7587e31377c99800000c00eb1d615738aeaee47cdee4be13ffd5fac000, 0x3894b8cb53d9ae430cc000eb54b8cb53d9ae433ae8005345f59875c000af557e3deb6003706b3e2f93726759eb6584c71c46794b8caf59001bef7c6c7d7bd6fae33069287bad800e368790f000df7be363ebd32b4b90e75a, 0x357beb78700e4cfc608523afbacb6e434b66713af0002780af5980300400415728e9904cffc43038874b9978e53bef7c717d8faf726e4c331b6b80702e1dd63966c805f18e26d91df338b70405869d655f2b0eb7d726af5d, 0x600b8b93c055d3209a1d33007dfd42ae2a6600013c057acc018020020ab9474c8267fe2181c43a5cf94f17d8e663af75889bbe41ab3e7e3017646daec36ccea9c484466000760279d840067febfd8000738ded5f7af800, 0x69287af633085e00326e4c18065690ca185f0bc00002007055a128ab710bc1342f000c541302600071cd3331ec80037ce59578871a14e4ba6a294e10824d4f66ad002ddd8c006b1d640d60df620006aeca6f0e724c211000, 0x8a27a9ed2d8830d413461d2bb6f45699c67a6f5069cd3fa7a0e000e379174e69c0019dadbf6700087af6330ecc0015ee7cc162c7b280062a2c458800439392e9908e9f3554d17d63bd8c0000200705535f1cc9bd8fb242f, 0x838000038030029adf1efe053c60016c182b96624021869d8a2483523db637cc108b25ef7def8d67c7326e4c85eafbb1f65eb9357b341c38e6988631e8380037c96c87594638673c9b93001341ecea244b52483928247996, 0xe9510400546ba6654c0e796610bc000073309ac14eb3006005f1ec1e520ab904227f7bfb8c00282b966240213145ccbdefbdf1c7326e4cec51662496cdf20d6086d823c5139ef12e2b070b098e801422e9f4f3fac766a97d, 0x43be38e43aca31c339e4d0484dba1b219d1cca793ead0f23c1d2d20ff04b4064fed0b0835add8ec1ac0071b5d5da00071b344688006a7344688006b123a4326f2654eb40350000c8aa3f4f800e36a374f000c9b9337aabc, 0x8900875943e8839334f64dd3facf58d5ce270435b934b23b7dfd97bdf7be38e3426bed40e38c032b4d7504d553468835cde916996c140104c1ac0064c5680100382957a00c00a6b7c7bfb8c6b3d6357389802d830572cc48, 0x91fa481d07ed2340203d828c3a3b4602c001c6f22e8fb040021d6518e19cf2611d21537ba1c12001c6c8510a00193460abedf7be3262bdc162c7a8c8723a4de6ab212dd004000070060040226b7c7b077f029e3000a0ae59, 0xc9a3055f64c57b82c58f5190ec849bc010004335031e074003268c157d1072669ed3fbfb8c6b3d6357389eb22685ef7def804801c02002003d2995425bd865a9aca607e0b600b4e825354d116eb038cd320e6d260b1f54db, 0x43aca1f441c99a7b26e9fd67ac6ae713821adc9a591dbe5b1fd97bdf7be38e0240d6af86082c38e0ea6a9ac5354d6531a2802d3ac0a640f0faa6dc8f9144dc3f321a000e638c0705a09a30e33d19a4f47692b05a4413000, 0x19152f82c00001c01801008090cc26b7c7b079482ae4108b7f029e3000a0ae59890084c5173d679320e1974424d2c896c8931a758eb2d6f5721f7138210bc131d504c0000380300201135be3d83bf814f180050572cc48, 0x1c6c8f91f0017041cdd568d18435e8adb78cceb800c8aa1035800e3675c1c800e4108b8c6fbdf1acf26e4c2d9be41ab3e821ac76c11e8b2fa4a2221e7bc4b8ac34b06584c7400a107f66a97de6c0b0d317ea64ca94502d, 0x8e19cf26e4c00600800f1c4d60a5f1eb3df1bef8c17bd83bfb94c15055964b9f2031512010c2204c0b624c69d63acbb16b7b93572f843e32fb7f89f158216e77aabc883518d61819aa75fa191f68c1acec92166d3cd32826, 0x4e49c80071b2aa5540071b5ed070006d4df248f26a8a539400a16db02e2c6440c3c66507454f08c30040071b28250400645284508006f9684a294e5894be00394f28e9800c0102b827accb9dc705a000020070486621d651, 0x10ecd8aa942db713b198c39102c604e0b0501fe47828000c5414028001934aaeeac1d094aa80066db8d03a718dcb299aaf366e81681425001c6cab33700191538a7100191576207000cda0e1558dcc8d3920766e55400645, 0xecc42a22b212650940043aca31c339e4c683d9d44c2f0019300f81e81063b269613fa00401be73aa5ff6a1230047f222c00a1f0041434643c4298ec250019300f81e81063b26961da9be491c3aca31c339a895379da7f939, 0x642c78851a685f11498d02001c6c989310000d40f81e810754bfe4d2c3b53556b72479300180200297e12cd535931638b2a325114be97ee6d094006d4246a2ba4c710019340f81e8105841aa5f3ab930c700300400612c2f, 0x2d90041434647e87aee828001a9cd39a700007c0f40838800b5546a3aa5ff2618ec9a5875bd22d91c4b9eedcda848c0180184a906814d535931638d8288a6a59e192a902c64ec9e13b0940017d34dcdac10000060080090c, 0x3e07a04161d900d52f9d5c9863b896dcd55ade1d6518e19cc018020027f6629a7cec0a22293264242898c2f0500032681f03d020b0ec806a97f6e02885fd9814000d919300f81e81063b269613fbc4a0050f00200df3eaa, 0x80b386356dce7bc48b098e2fe7561a1c484a0a120d029886b262c71b05114d4b3c32552058c9d93c27414000d900d40f81e810754bfe4d2c3c4b556b72479300180200297c144c435931638b2a325114be97ee6c0a00064d, 0x5d3394729051096811ff05b71fa582800000c01413837d2f59110e1b56b834e1a040032c97383b06f9ec250005e394f28e9807f5c01c03c66326e4c0060080096c247be75502de97c82ad5c7d6e6af93739da85ce91408, 0x2ffbe49190898b5210168eb8386b478b111ed0b4880093b21c4ee8f0010eb28c70ce793022743263a380064540480800425264cc4fdd480005ecbfb1e3049953acd784a003556f9004006256b0e59b21f49d405a0000f998, 0xa9080a9861a30570685743d1d1149091fcfd5200000300400612d4888a4859567e3040e59b5480002c447b42d260035917f93b21c3ee92000870bd97fdf248f2600300400620c45d233554d1a9089a44001c4c9aaf3936b2, 0xd825ef9e6b22fe9953ad3d3478cc0b8c3d2727fb480010f98ba4800345cf3586b1c9aca8d1edbbbf8cd32a7518605e4fe93d40003229a3346000e221cc9aaf3266f5e4d36b58134875946386730060080090898a60749693, 0x9d29d7488004399355e64cdebc98bdf3ce77c6091ef99b45fc9a6aa2d90eb28c70ce600c01001d235226a9ac53553022743352fbc9cc45cab98330ea0e93da4ecb36a900036097bd645ff26a654ebda69eedb347da4001a2, 0x4e89922763dcf068c4fe7a90c857498afe634c307629dd51ba0e548000c50578af0007110e64d5799337acdad6042262e92303a4f43e91b8397e84befcaa0032abef7de00326e4c0060080084463a4c62291f68c76490b36, 0x5462b9074bd70070cc43aca31c339e4dc9800c010012d848f7ceaa05a5cd0e9349b50160ceb12ffacb58718e77cf2e3ef18b6facbdec13d665e1b434578872a46559886b14d4c50886a622c41a9868b507693b2c799b148, 0xed7cc743ada2853c89cbefe9398330f6c001c6d3676b001930d391edb1cb21d6518e19cf2682c4dd4e6271a8ed400322a6e4dc003a9330d400035897fd6571cbdec1a4fa440000300400624eb2d6105e25718d5cf9f2a800, 0xf40a00017d23db639664dc9800c01001d40c749b44724ad18931df63db301626ea729b80021cc9aaf3266f5e5800c01001211314b89acd4065623c41aa469fb576c3be5c99576c0019321d6518e19cf3b678cf48558f336, 0x52c9b80001fd700700f198c9b930018020020a01574be4062aa46553fe5cd0e934d220ba2cbe9df1bef8c70ddf5c4e0cc087d7ab37f72cb8e0c083f4d86d0d37aabc438713b64c43585f662a6ecbe825f7d04d0fa4e42c9f, 0x5209bdb86841afb68002fbd718e936ed80035673d2d993726003004004fecc5358a5aa423a49711ccab3c32d51058c9f93826b66000c9b93001802002ca9a119688e604c1336a9000356702e001ad371219f2a5800645, 0xcfba1c57ad25b51e45fe3da8fbaa0e7688dd93fb82dfee388fb9000c4ba13b8f71000b4967e83ee200322ad7ee000103f6f59551d4ad47001914da76f001c6d4a2940010eb28c70ce79372676ca31db59093628e44bb3f6e, 0x8f33a05f772001a1f4b776001a5f4cf75001ab381700ee6a5043cf8273dd00071b507dcc006ace05c021d6518e19cf26e4c63a51c897720d69ba274f9291dc80064c87594638673ced9e33d215359bef26b2a6859f94a731, 0x64288ca391288fd9c9b4e3001b6b7096ce15bee62718e05c0326003004007b7447801463b9330444d07b9a94b09dd0006ace31bef8170087594638673c9b933b9222ee8d1b3106b4dd986c2cf9cc0521f7a0deebdd858e95, 0x19ff5d4e300138c16e5505a0039c702811b876d6b80386621d6518e19cf26e4c00600800f4ce51ca4bc413de3d2f905c72d91a60df0ad653888870de7bbef8740583b0db9616131c710eaeacd99310d64c5ee844e71b1e, 0xb29d2df16ba00008c0e8020025b091ef9d540b41544ae41ac3966c89b47532a80000600800f4ce5104e21f4b05a000120070086601301e03fae00e028db5b8784f02e71020169ff3d738a719978690d8e2405df25be93826, 0xef40038dab756e0018eb30263de4006aed59937260022c2638e21fd835314eaa3aa901ad371219f3de0005ce834873bb800cffcab950000040060ec4ad91dd00013483b967566aeb973737f6cc00000c01001e99ca016c13, 0x8e19cf26e4cef161fbd17139b97e62bef210537bdf67682993b9a9485a09e503240ebb6f19f780006a45dab793928c57c3704f9db3c731cf4857bd80062809c13800e362ec5d800e79b07bc9814c888a62e76ece5327c2b7, 0x325c4000645572ae4006451782f00064dc99b47883f8001cf400b303522ed5bf7b8f128dfc24915e09c0b67604e00326e4c2c263a0077c001c6d3426800191534a690010db9e6c12f7abb5600300447a0a6d8d77c5a1d651, 0x9f3520006bb006fef9ec36e1a44000ebc7c5ac7ba659b97bfa2deae7fbcf36097b819ab00111e8290eb28c70ce793726777ef140d0e2694d1df2c38272e27372fcc5ef6fbdfc3416482f15cf7352844f0d6331621ae4e32a, 0xe79b04bdc0cd580088f414e2d0eb28c70ce793726548b0fde8b89cdcbf315f790829bdedfc7676822f15ca646489a6e77735290b70d041163272a4000e3610420800d5dab326e4c2c263bbe1fdb9d314eaa3aa901ad37121, 0x4d29a3be5879fa09cb89cdcbf317bdbef7f1d9da0b24178ae4a4113d1b0de3c51f162a530d02700001f573fd572d079e6ac08264a16d39d1624a30c8c86e2921b800d7601c01bfb86c0075e3e2d63dd32cdcbdfd16f573fd, 0x1c01801d740aba5ebb7c5ac4c5720279af0016ccee9966e5ec1e5409f9c027001cf61b70d22000403ebc007aedf16b1ee9966e5efe8b7ab9fef3cd825ee066ac00447a0a6d8e2d0eb28c70ce7937263fbe2152281a1c, 0x263c40001aca913166c91da9000358dcea855236600035931679d4839b140ef346352af2df5480005f58eb3024a448d4b5568d6f8d3548001b876a28a24c77d8f4f30593cc001c43ab6fa94dceeb86a6948002dfbeeafc37, 0xc99a7b9e73b87594638673e21381ff3fe00001c018017c400bba0408d6cc1ff25e7fc0038da5e4bc0005dab790b1ac57c6b001a9c200400010eb28c70ce79333b678b039e85dab742b217988afee80008ecc534f9dac0cf2, 0x3ae81574bd76f888f72004e8849a42ce79cee1d93ce9b0af5898ad79c5a1d6518e19cf26e4c0051aa256fe06db4b6a6e181957e1bf0da53b334f441b7d5229e3fe2e273504c5098a2ed5b91d90b09c5784002d9d820000, 0x9f31ac0073b389bd55e5799ce42262971080d255bbfe84e001f59319f0ff80071b554fac0073bdaaae4991dd9f3348b904000001c1181dd7808801801cabae81574b279aedf16b104e88420659d5d72df5efe04e00003803, 0xe59b2292f2486d06671717e77b4aafc0cdb5c2613dbe8d739ea41718a1314d491da4ddd00073bc9b93280d26d3fa788ecc5080d7d5bbfea9000326e4c359314fe9ce3b877cc932aa020039ded52c2756931a9a02ae4eee5c, 0xe1572c83edadb85ff596b09bb0da2f1abdf46e7bdd2c3586a662bf8572774c95399a444fba0003888727010898a5c4c0f79ef600001802003133586c8b970678bf7800000c01001887b575e716c9b93091ef9d551b6266b0, 0x600ba6728e53aea0981de964f13f16ba05c6364ec067d4080002400e010018020020980e82204609cff973e42877ba02ae9710e0a11e04c0035e716c9b93001802003d33947292f110f6af4bee9de3566ae810feb8bf3c, 0x44077556c08dbdf400729e5000c010012d771e21ebde2e0763127ecaa00001801a040aba593cefa07411023cabaf35dbe2d63dfb2cdcbdfdb5e2dd0200000800c6a895b1b7f77e00000800a7ee31b25fbc49d80cfbbe800, 0x4801c02003004004135023ffc850ee55055d2fbc27e03b10e0a11e04c0037c718d92fde6d6fae27c52c1f780014090e9733ffba001001e51ca72aeb34fc07411023efbde357408efdc0ceb12ecaa003586cf8bddf800023, 0xdd1b677a4ce7f9b9dfe000b97b1b2cc6aefe000010014fdc6364bf7a05dfc0ff1c51118a26ee15100013f7180060072aeae7cfb23bf82f03ddfc006c9e3100e196edefe00001802003066246c8caa00364f18d80cfa81000, 0xefddff7f6d78bde040073ce77ba001801db3bd2676e6dcef9bc00002d9df7be80000600800a8803a08811ebcd76f888f4142d8ff32abfdd5cff000003002f8b6c6b1dd000b8bf3be79dff6bbfc88fbb373cce7f80039e73b, 0x511dfc00461d149f13eb555100013f288d669f800003004005fe6b34fc08811f7df03957573e7dfdac36477fd9700e196ed7f8000013fcd669fbbe8230440776af17f011ab2cf81d6247bbfec1b27cf769c3bf0200001001, 0xdfdb5fc0c528bddff2c91ea47e0400717f0572eca6598dbe10006b1efddf80027e0460775e002efa089fe003003aedf16b123d053bff81f05955feeaef060038bed2b9703370f14abfe08006fedaf16fc0800d2ba5d2b257, 0x48010010012d9aab2af17e78f1f6e4e3d9163cb9bd68945e01300000800c0100100e0901326789fc4636477cc8ff13f01d04408fbeebcf07b57bf781cab967573e7dfdb22e5ecb8070cb76824000007bf002f01e10bdec1, 0xd545b358eb0b93e0c006dadc3c25e27810000740d02400800c010267f9be37df1878b9575970de7b966019ffe428766d74cd790a813000e53ca3a593cb8faf00001d03400800c497aa5e20180000600800c1788dac9fe000, 0xe789afc3457d83ca617455e7bc80ea4daf0e00358eb285db076e55ade1c93c3000d545b01301f03a06802003003e0fc26c1dfdca6e4c55db04789e14485dcf7c2800df248c0271c04800c010018af38763edadc2f13c2000, 0xd82f10130000040101202603fe078e01d2d848f7ceaaf0bbef8c783f13384bdec179fe14004e2e7b647c4800d540980f81d00800fc2f17e79e1d35f88f0de14006f924687790d5f9b5ca7c4000d55be49181d03400c00f17, 0xd4b9bf2bea1d4995b54ea3ce20515212d02a744f473722873d124dfb8a957c60009c465e14f8b00009002002caaf1f9e78a001cf614f1f443d309a785000074120040040980ff1cf03e15fe6f8df6f175970d807384b997b, 0x78baca7170de7b0b00ff1cf03384bdec1dfdca5ed42bcb24f2e2f8e00000c010018870508f78d001c44120040060080d01d04dacf6af4b7f85b091ef9d55e17c501fe39e07c5d25e79c8f9678cab3d3394c299c3ac813000, 0x4de34ff96cd77c5812717e77cf3c7e59d5c8a6e5ec1dfd64e6fce2e7bb61e6f8f001cef8bf8e047c4402026f1a7ff5df1600600800f8adb938f8aec885737c0df28895e3c0071100809bc69ff2d8090018027f9be37df18, 0x4de34ff96cd77c5812002f1f9572ceacd5d15bc801be39e07c897bd82f13c780006d377c88003fe5b012004005e409e18ab96f0b7f7294424b3c80003fe5b001802b8704fa679000000c00eb1d6115a2b000f1c08f88804, 0x3ffe3811f8fdf1bef8c6558ad967c8792a4fe50bdec70371122b000f2949fca000f2667b863c2db047b9471f442f349a7940019535319e33c0033fefdf2600083edadb90b08f6c1de5e48004e2e7b0b3c8000f1c08f88804, 0x49c450e7a24b1840d0bcdc20600388c56e97b575980404dc58120030045b35578e78607c1191e9c46ae71997e39e066e97bd82f5e17173e2f63bc70000480100116cd55955ecf3cf1c00002026e2dc4412003004007c696c, 0xe23d2f6a803002f0d0402d8840b4006d5d67c478bf3be78450ff973786f648f1abd5d37c63eb0b9673c00711e97b575990379b388cbd8c22800388f4bd67cf481d8c44240c006a5cdfaa7546a4d43a8f2b671028a9156815, 0xd67b57a5f8e7f808ce7e55cb3ab35702d3fe31de191e9c665e25c2a036098000048adacfc73fc04600812026e2c73f2aeaed59c47a5914e580b6ca4dfd63ca2e182d000010120268ade3b59bfc0464538e802e2c73f2ae59, 0x2d801001802002823c5655d67b576e73de2fcf2a642edcdb9c0f4474100001302400800c01001d55b028178acabb739eec8e2fcf21701e8a4f6f7320800009812004004ff37df1a78a0b40002400800c01001e2209b8b456, 0xa4be38006aad83b73921cb9bb1580071d36d5311200041007c1302dd81aa8b60040074090bf83bfde27c26cb85db050b80004c0b6810020080910401ff03b035516c007c5f9e786f09b0777c2e397cf50b80004c0b7606aa, 0x800c1696cd55b010401f42facf6aa2420de127173dda76741680085cf3f63f8400000c02026dd00b50401fe380081278142facf6af8ed81aab7c96cd83b7361456f09677966b1d9e41883000d545b38bf3c8ad0ba7173d, 0x5a074110234100135d906003df80177d42fe132ca0800164ee5ec1f080000102605bdf41182203bba012004003e2b2aedce7bc4b8aec8e2fcf26fd93db1afdef452dcc85c00717d971d1040009c5cf769c3b20c00013024, 0x6008008040480981681d04408fbef7e20c82359ed542f967c26c7e2fb2fc5527db9b0a19024001c74db3def14001046d5d660b41181d0480100178a42f38eca3c342e0001682304407413003411c6364c7441000001826, 0xe2fcf3c3a6bf11e1816800d55c440e81a0480041300a05dac758783e2fcedcff02e4d56b94bb1055c8014800e220740d02400600b2af17e77cf01300778fe179018a7200980071103a0681200105c0a75802873fc0813000, 0x4c0281702a7f3ac3a617843be339df3c73f48b8a826001be78881d0060a40f82d0140bb58eb0f07c5f9dbffdc2823788290019ff80a08001aa89196c03a06812003003c7016f83f12edb60f2985d1549e02d001aa80e803, 0xd83ca6c9c4a2e60ac00024003ab35739f0520038881d03400c0096c247be755029dabd2c1301f056028153f9e53ce3c63e3e2e0980001d03409001f1c057e17c5807a4be4f8eb9505600388829e97aab7c81d03409001801, 0x400401c46d61ac8bfbfc01406812717e771a36a6e12e6e75ffc66e53c4f9018a9b94811082d0000740100100711b586b2d62ff00501a0480a62402be77d2dcfc66e26875fc82b000090018020031238bf3b73fc0b9355a, 0x9c2e54bd82b001c440e81a04800c0100104cff22300ad625ff596b005607c16a17865d2e3302a2e7ca63470fd8ee7693eda04c003586b103a06801d5ceb1c4f8113c7ff0c80001d035beb807397fefe49e2170000ac0f81d, 0x4c0af7def8e220681200173c0a386edae1349c1400004dacf8c01d0560b7576accb3be38881a048004fff2118f71dd7f2886400357659d63ac348d5cb280b400718df7be3598240040077ceaaf06e780380acaa07fc0f1c, 0x7f5af21900003a09815f1103400800c49eaf0c80001d04c0af8c6fbdf1c440d02400600800e550506609e00778bacb9ec03855c87a63af8060032c81d04c0af8c6fbd67c440d0020020b619449807ca403c4d0500a00001d, 0x7530c8007110340920180a865ab357455e42875d140300009b7c403014074120018640a75839ee1a0af7df1103400a24f4c2f14822a80080602813718df1c440e81a04800c01001891ac3966c873dc4e191ff2e7c850eb9b, 0x8cc00012001d63ac35bdc9b287feae758e2bc83ab9d47371540040303e0741302bdf1c440d0240040078e43276dca5d7c49e430c80040303fc700e826057c637def8d67c440d024005ac7596b078b72403d9433157135f13, 0x10ca0181f04dbef7c71103a0681271c051b1ccc39500e0a00040303e0741302be31acf8881a04800800c3201515633173e42875cdf2989b0c800026df10c80501d0480040d711d67c622ab9ee1a0af7d802893d30bc520, 0xe2e0980ea7e00e0af60003004005e3edce7bb221701e7b714b733db001b00b66b1d61b3eed8280000741200200209b59ef8df7c6015c0303f0cb2c82f050028cc39e89bc34bdec1a4e098006aed620b6ae6bddf5c01d4998, 0x4ff13f6fbe3401de2a7e0000980e82b050f6c1700a7b600013028d8048cb601d0480053f0077b79540ff1c76c5ef77b95db0891ed80004c0753f0070500af6016cdd000c01001e2ef6c0ff1cf0315fc76efdb0f6c0073c, 0xd63ac1fbecf8071200fc328abb2ee6ed9de88e26f726806000018028d0fff70c55001b3f586b1df5c4f8a56b864000136cf7efac358bdb4fc02b7401d00600800f17e7682287ed9dd976e23d9403d37dfff138060001301d, 0x73dbeb8a58304c001edeaa4fc02b56026dd0074126b1d61b3e1920805343c0f9462b4ea601800d43aa0ad15a0000980e82400600800bdb4fc02a01c46d67be38c6c973dbeb89f14b06f6c003db4fc028136e803a00c01001, 0x4005fe3c5d6601f5dbe27b6003586b104c00c010012d848f7c82b8871336f01f4fdaf782f1c410029ffa7e0005ff58826048005da17b72a01dce3a9e009f8000240060080081d04cf6f556ae4fc02a01c46d67be38c6c9, 0x56000130030040075897fd65ac13f3db01500c0fc57b29beb80726e7310f6f74b8ccfff59bdb00009812001d7bc5dda559e531980002604800c00be2739b7a2b800d61ac41302400600800c48899cef6fbb580600013003, 0xdc3c2693f7e001c6359efae26ff7ac0007b60080080305711b8c6fbdf1acc13024f1baef2a9ff03fc71db17bdfdca5cac49b8a01cc9c6600009812003004004b6123df20adcf007015c5bc6ed5e96f0fc581be38ed9c897b, 0x40078b78dcabb57a5f17e77cf1ec8077b606f8e26b10ae91cff2610a0038882ad747fcb9f2143bdd1ed80004c09001802002f6c15c46d67be37df188cc029cf70ddf5d622b81fe51df9fdebd278ed8536feb8a0ac006da, 0x1ca35d6ba0005ef84ebdda841f5891e8cf63f5d000d67d2eaff0ddf364ee19738ce00135ed5dbc09812002002e72261abe59b2292c660000981200300400621c67db047b9df3ca4bc576439f4d60038882b04608813024, 0x4e01dc9bc7db1b21da827001c44429ffb280ac11e55e79cef8c026e2ddd201824004e9a2bf15e50f1ee182732609c0071105608e018260485b37c8850149af59ededabd2e3311ee500aaab81be71ce5d2107da9aea91f74, 0xa80d82b04700c130240069af6fd943ff15f945c3278fef813fd74dcec1500005608c42a6b8cdd2f9402a0540001582380609001001b287fe2bf28b8712b9072cd90e6cea085001c441582304c09001001e2d9579df3c, 0xd71aef9c822e9663ded82a001c441300300400415823807dd01380a055acf7c718eb09ae241ffe59b2257f573a9c7e6d0270000ac11c03055b7b6af4b10a47b945c33ffc850e94f269cb29282a0000981200173919aca085, 0xd5596412003002ed77f72cb96e4f5ef1731f377c877e3260032a6a9d50690c780004c09000eb1d60ed41580004dc5813eaa0480041501f0460bf8e3fcd67be37df18d76661cf3a4e1bdf81500004dc5813eaed59c44123a6, 0x78770cff82b00009f56026e2c0ac15007d5596788803004007c69ff327be37df18f25e4293f942f7b1c0dc4432600388826f1a7fc15007e2c09f566aacb209001993db00d9c997bd83cf38ed27f2064c00026d77ab38b02b, 0x140a7586feb964f38beae04c00c010017fb6537d73988755f9402b00009f556590480080082a00e0ac0f823e38ff37c6fb72af14bdeb289a0a80002a00e09b8b027d59aab8882400400415993d67b57a5b93e58ed48f728, 0x2ffacb5eec7a4fdfb60b9d3260001500a04fab813003053bfb5802bd67be38c7587fbc03834e10560001382a0140a7586fed5dab355659e220981200300372f5ef172780af6f3a6e01ce5cebfa0360ac0071104f9675502a, 0xf01e0b7f6d78a40bc0002704800800923df3aabbe82873c0ac006b08060a41500004800800827cb3aa81500a05607c1182f327acf7c6fbe30661cf44de1a5ef60d2704e0001582303e0a805027d559641200300400623468, 0x520001502e04409f7402604800c0100110bb608f02f891cb3647247e664f766e774b4d77682f00009c0180200311df36f432600013ee810bb601502e0440980178005f1b6ca02f00009f74085db00a81702205609801001, 0x4ef888ed9dd90601700005202803827dd009812002cabcef9e39378fbc36c715d9137c1500004e098120030020a814eb3df1c6364f588e8e78110290000a813ee804c0901702205fab35702977ce9b7f1462b5beb804e1, 0x7acf7c718d92fddcf6fae27c52c18030000ac1482303e09c0180200311b58c328af157931d6e2fb2d1c0030000a40380a055aa8170227f80bf59829000098018027f9bef8c3c5f200bc0002ad580a405027dd009812003, 0x8f2e044e824001a87548330060000e80500c0120bef9034fe614a210040000102705208c01807014005fe6fbe34f140080005207c0180ae3801c11827dd0098120012d848f5527ef1aedb6a97b7220040002904609c12001, 0x34c1c0a125fd2db6f4cc01812835a30a0512a6f0587f9020ab0563c1a4b7c3482b05c0035138b05600326e4c5f4c1327e3e60ab872902a0001b857b300520036e71785ecf11ff66c351155c8270001c058b3104c00000923, 0xc980bf88973dc3b509df3b247004fe44543c69acd833001b876a6f9246a254d8879fe4e417800003be40e01d03501726717d63bc770bff03d020c7029c9a584eaed4e224ef9d9232ff0eb28c70ce7de58eb3688a55485141, 0xc9bc578beb1de3b85ff81e810584eaf112f04ef9e73b2465ff2602e9886b0d4cc588b1c6c117e6540b8006f90380740d405c9bc578beb1de3b85ff81e8105841364c31c0a4eaf11e984ef9d97f05c0cd2fa412193c417000, 0xadd5ce1a06600370f174be907b261a88aadc17000df20700e81a80b9378af17d63bc770bff03d020b0826c98638149d5e23d30b9ed4277cec9197f05ccc58f3363f80be2297d43d3560090cb360a4006f90380740d405, 0x1a51158f3362fb31086085006000ea83388a698690d2001930c764d2c3b878893be79cec918859886b0bf4c56551c469000dc3c449df3ce770eb28c70ce7937261fd803315951a7351138a13217de5549c90acc1d2730885, 0x67117be50f8e27f66217db05cd99517e04800002eb000d1239e717d6407402417df248c0e01a2ffac788e4dc99b809d803de3b84b9bff89407ba67292f1d5e3541386956b8af3980b020e21d52c26381202604e0a417033, 0x1c5d5b833c347ed01331052000009238f2df04e827001c44c5720d640740280600905f7ceb0891c5f9deb1006821ff81ee7848cb601c0345ff26e4ce99ca75e434ab46af78726e73c9202c08388754b098e0480981382e, 0x5c0000097f8f2df03e827001ac80e80500c0120bef9d611238bf3bd6200d043ff03c5b00e01a2ffc4726e4ce406281245b8945cd0edc79b84d20297bd827accbc3486d104e26f557887222827d260a422349b82ae70d024, 0xc354c21c5df68d704b703f9895308f98163a0a40017f63c0cd4d039988d1890885000cd93a4e87de4e730749cc20cc0064d579c44bd973e2fb04f5997e41af10e934d63ac2ed98ae79cef5917f4eb4b4c154c98bda4844c4, 0x2f7b06131eb32f0d0e26f557887013e93052111a4dc1cf386a22ab900600343eb203b05cb66b1d6176c0e01ae225ecb9c48e2fb04f599786887326abcc99bd79e720d788749a3c7e77370c56f92465fc14c4505c215011d9, 0x43a75013800279ac1cff02e4c09012000d61ac7a5f20ab4ec794824001acb88802007d2c01800e23ac80118ae4001758006891cef8b81d00905f7c9232d80700d6b1c9b93001a087fe078125db8d45cd0edc7d793709a405]
private def sub_c_0_3 : List Nat := [0x6afb8d7ea9ec738e97108500081d7d602326003586b1bbb7573b0cd1a322869000db78cd1868ab3318442800d63374bfc3aca31c339e4c3aa63bbe5c2089d0e9403f001b075917fb7d4f14d1a90880b80039b7205e014800, 0x4ca9d68060b5a5a016564fed1ba95c26bafc348006454089ac0064dc989a134b24348000b66b19bbc88bfc3aca31c339e4dc994a0a61259aa214692642fa9d33b5c202da7f43ad219d22869e3d4ea64f27f6860a9df75652, 0x3a070bfc3aca31c339e4dc9830c42f435357b1cb91d29a692e12b41a49913a67602da1d692da46233a450d3c7aa713a8f93276bb27aa14eed5c4280062a3e47c8002d9ac66ef3bd610eb28c70ce7937260d2a28c914de76, 0xeaefe40483f6e0df04283f001c5f89f02e4dc8b88f15e79d5e9119e07fac66eec1d656301381d0385ff26e4c10a112e0a9abd997f3cb97682fbca6a9b3496fee126425e34842800e23cf29119d2d9494cf6b19bbd5f91027, 0x73e09389f15e05c9813bf980a025b5029e3fc849df1ee4563291757753375b796c33c6740f45b0fa0b81fd4cb306b0e23976e0420148000039338bf13e040700e81ae23cf38a82780bac7934dda44678177226de1f5d481e, 0x1ac3596b1f07724ffd8cb8bd30690001a4090048240000740d17fe406281238e10a0900001d035ac358f4be41adc12712e76215f3dc9e267fdd01d41a40033fefc10a0000080303a0700d6b0d645ff58f11c99c5f9df3c, 0xe985e1e4824001ac388803052090696de1f3e313f71fe436380180003a06b586b2d62e6fa67292f09f8b9a9ee27c0b933a09ba48f87a7e0000740d6b02fee7df3885012e394f00003a06ac6722df2e813f000e25c55cf8f9, 0x6781f95c992af5623438d194033a69539226a84006c120f3754f000cfe4e09c000d645fcb42217929f80017fd63d2f9018ad6ee39c80851a40001201d035ac8bfeb100a00ba5f20315adde4bc74424d01480003a06b5917f, 0x358f4f7aabc692df000001e2ede726e4cd3da7e20e7969cd7de987e18a4dccb57ab1134b438d119d281be000e239315a195bf1d39e9c4160800000f17e23ac8bfd272e7630cbb79c9b930b098e0847f45d3673586a5e9b30, 0x2b6df000001e2fc475917fd63c0b9329ea4e5cec619779e07b89b77c9b9318237cb7cf455aa9a8c8cc10116e0fd5eac46871a2a265035f19c49a69304000007597112ff49cb9f17609630cbb79c9b931be5f81744bd5ab67, 0xd63374429236f3ac21d6518e19cf26e4c186df2fc0ba352d9c8414d298f4cc0b24a1345132c61ceda2b45e8d6f800000eddd6337442eb087594638673c9b9334f69f882475e99ac302d9eeab551229953ac8a1a39db1ed14, 0x6aa71c4db2a6ce5b982000e3626c4d800003c5c9a6b0297c4491eb22ffac49c702e4db754f5272e7630cbd25da9375e781e10bc4dbbc3aca31c339e4c542c12ac02e6f8112e0deccbed05f7a89ced6fe8a27454200000edd, 0xb800000f1174048cbfeb2d63b754f5272e7b5042c056d7ac3263046f9756848390b856e0385c001a1c68ca019c3376de336f800000885dbbac358c3aca31c339e4dc999da8a14c2b605b43ada19c1ae450d3c7a5713ab1e, 0x352d9c8414c7a660684d146f99d82e000269ac3888d22964e389ba010ae40ced25d64678bfeb1e05c9b6ea9e79e079de123a4fb526ec0578f0eb28c70ce79372605c4c86053a6767a605b7aabcd0eb6835b4607221fa1939, 0x6ce421e9981a13451be6760b800000e4ce2fac3888030180201201a03a0a469138e27c080e405741b77936b12465ff5914b10ae40cf29ea4fb526e9736d6675e781e778a86e982eb1865c9a37987594638673186172fc0ba, 0xb97142e000003c440e81a00602006029d6009069138e26e8091eb22fe52c42b9033dac781726dbaa7a93973b1865de781e779b526e99d0390149a3796d70eb28c70ce79338baa1ba60b82e044b82a6af665fcf2fbefc0ba, 0x31c711bc1ac72e7f687f7c302cc3bc995b85634eab8b0005b3586b10fa276edb040000740d6b0d645ff8ff21793714bc2a1001c440d01d006020060291a4093586b22ffac4a5938e27c0b933a0247b7442b9033ca7a93973, 0xc9b9300d01c03a00c0400c6ee090148d24fc52c2e71fe424ef8f2a1868f26c6722e76678ce96cdf2da9cac0503cc11c5c086e1c561b6f55784226a9ac5355301fc41ab1db2e12b456ad2401800003c8b5817fd6393726161, 0xb9a2950800c8bc6f9a05c00001802804d61ac75b83f010f1e71f12e2b0536fd949be0fc0000600bac358c4c7c56501f800d6801802804d63ac36fee0dbd7275bc14e300740d00300e091e3a7e2680a400001d61ac8bff11, 0xefdac6ca4dd2f7c44ffeb087594638673c9b930d61819aa75fa191f68c76490c257b600326abcc99bd76f6b19ba5ef89ed52fea86671089aaa68d48445420036f6b19ba5ef89eb02ff930d61819aba3ae0e5f7df4268a461, 0xca31c3399c45437e220bdba8d338844d5534113a1bef27398330f49067229be8770660014d64d5799337aeb1d6002002c4cb28fb78983f2d9c44ff90300d1239e6d500925c5aedb45f4e5f76902dc0f0198330005ff5916c, 0x542d255c9dd2654e5921820660039deded61ac55bbeba28a8400001c9bc475800300bac40444c2d9ac81ff4b3ff630cb90300801a0b822876af3266f5dbc5ffbf594891c5d14ed49ba5efa62217c3179f6f13e79cef6ac3a, 0x7f89855c9dda2a0cc0017b2fe7ed3aa6532535dfe0000060ff6f17fd65ac002eb1011130b677eb2801a24717e227fd14ed49ba0120b8228bdd2ec61972070edf6f13e79cef6ae4dc99bd55e033b0f3f48468e99d97cc0bef, 0x92e34e27403001930c0e4d0d67676dd3966c60a008000060ff6f17fd65ac002eb1011130b677eb2801a24717e227fd14ed49ba5ec0241704517ba5d8c32e40e1dbede26a7b9e73bdab93726033b7d4f0171ac3533f66714d, 0xe87a395bbeb176fba400370797540b0968060036f6b0d637072fbefa134523085cd1502400001389930c09acc9aaf37a97bda85b3889ff2076536aede875946386733afd0e00e7e65447c4d982900cd83b896404df643dd6, 0x30300ec3cd9d1d97df7aa1692ae4ee932a72c90c12a10019339ded5dbdcf2671813599355e6f52ffac8b677ed636538bf113fe8a76a4dd2f6023a5806b19d3110be132fc4c0280482e08b5843aca31c339c03bf150a04844, 0xb29b561d6518e19cf26e4c3590073f32a13660a403360ee2590137d85175a4b83d89d1e069a020000064537d0ef00c0021cc9aaf3266f5dbc5ff5916cefdac6ca717e227fd14ed49bbd2ec674c44265f89903e79cef6acce, 0x11130b67113fe40c02022876af22f6deb285ff5977eda9374e240392fb6c03448e79b569ca2fc99bd5f6f3b883a428a8384046053a546c160f41c000e227fceba0266d518ec83dbac80800001e227fceb97b2d840e1ded4, 0x700001980307fb78bfeb2d60017588088985b3bf59400d1238bf113fe8a76a4dde97633a62217c20120b8228bc65c81c3b7dbc4f26e4cdea871509089b271201c97db60e2fc6c3088d06e0892c660cc0064d07fac002eb1, 0x3ffc5f9df3c82fdf9f6a9eb188a481822e2665d10f4cda90ee2f4dd2f60cedf53c05c6b0d4cce07044ca6cd94d09a5acab93247769c8330006a79df17dbdac358e4dc980e130ab93bb4541c0002f7b576f1fb4ca648eecca, 0x9ac8bfeb1d600cf59f1806a0fe2401d010f141c000007ac35880400a0181fededaa0cc1c4199c7c4b8abc39bf65019800dabb7b9e1cf7b25b01c000e2200c1ff4bdabb7803005009ac35917fd6393726008899120b6594, 0x7b38f8af1282937eca029001ad014f21009c7c02806e4104c0d6b2d63ac359ed5b185b22600807af0e71838001ad002804d63ac01483800e0f671edce2bc4a6fd94de1089e182405200003005008f1e0cf3c07a00003005, 0xd67c637c035d6f727bf5943fe0e389f153a92bdd071f07e0033f825070003596b1d6001002806053ba367bf705105c1101d8bc0201ece3e2bc4a6fd94de0f0c1480000c014026b1d61ad014f1fe43c809dc130340e01f807, 0x792679ca81e8d45b271f12e2a4b38bedc3d66775893b41137c0e434df27ed8264dc9959687c717173f48414d45e5c4fe972654905cd54f094128000016f08bc000016d4808000016ee7ec0001a03bad014eb22ffac758003, 0xa28e04007173d7937266b1d60a25a70c3bbb75630b7cd14ddf45ef5cfda3545378000005c0b770013391790854200130c704c200328c3a4c20000d03f017ad00e80a00e9f8126b0052348a5bc7269c84bfeb278a48f8f71f, 0xcfafbc851317db97ec3b3655d004002754cb8f5f6800e25ac358a08e2b37f8bedc9c698739e4c6f19db3c50b7039e9f7a15cbfde59858718777798e9ed297096d40055ce2c0038b42a8540071bcf6e2c00712d63ac08523f, 0x8d412950cd59faa68d622f439bd620dc2352975a0a8907e00358712e2bac66ff17db938c1aef92d898739e4cd64a84c0b787179d9c0c01b7ed054daa100098739e76cf19e90ae4d1870076de33802003586b1411c5c61d14, 0x36e893f27e001ac358808012f89cff261a400000b71094003266b4053ac8bfeb1d600740e01a07e01c0500b1a4090fda7e78a52d8216c247be41abc79c7b738af122684b10171fe424ef8f7177930d10419d33c7adca81e, 0xcfbcc74a3745b52746ee3d6f0b7070e32c4639e008007163847080062a38470800cd4c673438b001897b8ae9c46de00068719c334698d1c48dd0000016e8dc4000016dadb400712e2ae41d1168542003580f9019c4b8aba9, 0x9ab3f4d61c445f02400717d6356930e73c98420a622f7065c58e878ced606008c381200000b8370600370f17db938f266b4d645ff58978e53d32ad6f06e2f31ef1a73594b200a3f1870be018004c39cf3b678cf48575917f, 0x1ac7586dfdbd7278bef1da9b8414eb4d6fc481f8d254206db6edd4fc0887c80ce2a12b8c6dc9c79335917fbb625601cdc845420b4221ad7568bdbcc8134f2df1ac3446a517c50abb6043c426001c5f58d5a2f7930bfc09, 0xa796f8d48448a15193f000d63c5f78ee1dbd568bded4e31b74bfeb03026b0b8cd5088c7461941adb0a0006b4d63ac36fedeb93c5f78973dc3adf6e4e307e98739e4c2f1ca7a6403ab551b781816e2f30d3e768037b861c03, 0xa110269e5be358688d4a2f8a1576c087880600000b756ea0035a6b1d61b7f6f5c9e2fbc4b9ee1da9c635bedde25c576e4e307f93014eb22fe3e4250d20189f8112a1036db6134039b9088b4221819568bd87785131517c09, 0xe8177630941d1450b45b24d1a1e613000d688840d80ae2bb7271a61ce793358eb0ced006eed6d706a6f7a81687211e13000e2fb7271a3f1870be04800d69c57896b0e2fac77855ae533711097b33bc636e4e3c99ac8bfd6b, 0x8830bd0d4d5352314d15c2c67868311a37a0ca9453d0001b7b586dfd637278bef1813b86ad17bda9b772617f3026b2134d584c0036e00701406f58eb0dbfb7ae4f17de3b86ad17b6ea2575917f79e08b5a7292e793213289, 0x7a14f2df02e3586a67ecc545f0bca614d444c91fe3d0001b7b6eeb0dbfac6e4f17de3b5370ef900e02b6e01bde1568bdb75d645fde782212b00f8af12d69ca66e19d9c602e0a173e31adf26e4c81309a62a2f439bd55e108, 0xdb938c1f829d645fc7c8d24fc03150efa037568bdf29799370cea21a409f8006b1d61b7f6f5c9e2fbc770ed4e31adf6ef12db938c1fe4dc99ad014eb22ffbe53f00701402d013d9de0676ad3902f606dbabcf0451b44ac03, 0x53ac75827e9beed6ca6f0e7202006393787e4c05bcc74406d3f000e25c541feb4d645ff58eb0dbfb7b5bdc9e2fbc7709737a09f80380b7b3bc0ced5aa41ca510cdc4fc001e86b4d63ac36fedeb93c5f78973dc3adf89715, 0xbec784f08007a03f87f0006283f87f0007a1cd6018007a1b29ec800cd0f4000633c343383480003d93475adf0d20ac158000020ac1580016c33afdb7300195f5305b0b600000b736ca00000b6554200389715db938c1feb4, 0x9aa7f4a614d2c25c98ed876544bd20b7399577ddf8570e182c3f48112a0ac7061a5368fda0857000fac348e6c46784700ffc6c380004281fe3fc003141fe3fc004281c03800066a84d0a000315205098003d98063f9a9333, 0xe43c8b8f057794420e24fd0ae00326f12d61ac75a27e2768239083f052ed4047159bfbc1c9eb7207ce671edc019e4de601eb28f0c0581b81148ddf5db8e3c80a5978e3ed975917f79216c256b3e78a877d722e3d930d6171, 0x19c7e71edcf26f300db6503cf0c05c08d6facf9e64cd645fc2bd3cb7c6b1161a9795142bfd620dc15c006b4d61c4b8aeb14fc4ee6ff399c7bc01fedc052ed40400c727e4de601eb28f0c0581b810efb9014b2f1be90471f, 0x9c7b700679379807aca3c301606e0452377d76e38f3ce40fe8a5978e3ed9550f22e3d930bf9ac2e3354a69fd2e4ca920b7399577ddf8700c77ec2b800d61c4b8aeb1d689f89dcdfb2976c1f82976a0239cf20de0e4ca5978, 0xd69ac389715d629f89dcdfe7338f7803fdb80a5da808018e4fc9bcc03d651e180b037021df7202965e37d208e3fc879171e0aef28841c49fa15c00057c9bc4b586b1d689f89da08e420fc14bb5011c566fef0727adc81f39, 0x2107127e863000604d617163b354a605b001ac01f829e25ac75a27e276ed4047159bfce7906f072652cbc00ce3f38f6e79379806db281eb28f0c05c08d6facf9e64cd645feed857a796bcd622c352f2a2857f6601b82b800, 0xc9b9335a029d645ff58eb09c7b738af124fdc7f90f20277c7b914df410ed6ca6fade1ce40400c726a85e1f3cf2652f5b80ba46f30bc6b303c06ddf4086ca15c2dbca0c74f2d7a2c352fe15a9dd301b6f19c5019b5fc2b800, 0xd825ec116b08bc0321db73c9818f7a908ab70be7e936186a698ec3c0f015a7fbbf001ac8bfd3c9aa421b9800002d993f00007e0a758eb000e020048e076ae739df267ce380000070ae0fc14edfdc1b7ac88d2e763800003f, 0xdc16478bef1da83835beb42760a79dd2533ae400dee1de1568bdb9504409f58173eaf37389a7ed8280b8c03fd6517aedd080190edb99a277f6f8d4c389faa69985810f0efc001a9c984beadc50a030e0006d4dc3c5f58d5a, 0x4fcefc3b827d605cfabcdce2680b8c64c439bd62ab732106b0d14fda8ca6a20c2f35230ee1457b410f030a7424b3a210000d61ac58eddd24b15c004c5886604d6171389356c3f798aa00000b70886000bfeddd6215f6fede, 0x4409f58173eaf37389ec1e300ff26e4cd650ee1053c05d6f8d64fd353316a314c29b0bdfe222648ff00005707fb836fc200165ff6eeb1dbd6478bef1da83835beb42760a79dd2533ae400dee1de1568bdb950450ef60c2b, 0x8bc1ddf17112e7adc7cf57e27131b56e0c98e65b81ac3025c66a84463bde46190a283c65f75a0ef847c4b05eb8405830c20000efcbfeddd6215f6fededc16478bef1da83835beb42760a79dd2533ae400dee1de1568bdb95, 0x4e99da7f98eb82a6af637d02d68217e876e821d6d199190aa06d4ae95319954000e36bae33000c8a3686d00063b706f65097710bc30c5500000758eb0dbdb7ee4f17de3b879db9fe4d568bded40063480db662ffb75ca822, 0x5f0280b4ffb404482743b8aa00000eb0dbdac76fdc9e2fbc770f3b73fc4f8cf26ab45ef6a0d2e225cf5b8f9eae09dcd81b6cc5ff6eb950451783bec1dc1494cebe287594638673c9b9308414d299674d211db8515532181, 0xbd7773b68dd15a2e3400012c17b1e85e00000419f11d63ac36f6dfb93c5f78973d6e3e7ab8277370800197fdbbb500df3b1a5b85cff26ab45edca8228bdb829299da45c4db564ce32aa26a9ac53468aa304418715d32274, 0x8e19cf26e4c210534a659d8d09913a6769fe63ae0dec6fa05a17da06e9a1c43c795b4ae8640dd8dd9ab1ef701db89634000e36ae95d000d63ac36f6dfb93c5f78ee1e4d56b9dc3aca31c339e4d63ac92e0a754cb425dc461, 0x84000cbfeddda806f9d8d2dc2e7f9355a2f6e541145ee27932344d55346a42245500000758eb0dbdb7ee4f17de3b879db9fe4d568bded41a5c44b9eb71f3d5c13b9b036d98bfedd72a08a2f077d83b829299de271321d651, 0xc9bb6e275df514ee0006b0dbdac76fdc987594638673c9b931922754ca178618e669d8f54d85e001ac7586dedbf7278bef1e77425dc4610bd7773b68ad17a342f0008aa0cf88eb1d61b7b6fdc9e2fbc4b9eb71f3d5c13b9b, 0x4e8fb5dc128c174294e0c56a06940064dc98b48d2e3d53864f27a7764cd5c941280010eb28c70ce79db8899d2e79372628a1d0de1dcf7059613e37603655198d19a5ca550d4e9a5001ac7586dedbf7278bef187594638673, 0x4e90edf6bb825182e8529c18ad402f00000200f586b12ffb776f6dfb93c5f78ed4e225cf5b8331f3d5c13b9b037cec696e173fc9aad17b72a08a2f366dc1494ced22e27131b564dc990822acfd210534a659d8764742f264, 0x186506ee8c500000401eb0d625ff6eededbf7278bef1da9c44b9eb70663e7ab82773606f9d8d2dc2e7f9355a2f6e541145e6cdb829299da45b0789c4c6d5acb26e4c34b6fa9e02e3586a67ecc5a8d0bca694c23a17911264, 0xe7634b70b9fe4d568bdb95045179b36e0a4a6761d6518e19cf26e4c210534a62a8b3ac908ea754cb50a6b9a9346d3a270962500000097bd63b7b5beb0dbf7279db6ae2fbc770ed4dba5fdccb70358604b8cd5a841118e91f, 0xb93c5f78973007cec6939fe27b879355ad6fb807cd2533a5ff6eed4eae09dcd81b2f6e541145e6cc1dc2f0c56d44a273cd5358a68d154608915c61928000007586b12ffb776f6dfb93c5f78ed4e225cf5b8f9eae09dcd81b, 0x5b469443da04ef1bb71f70dd5cff27b7853a69400645e7ca74006dedc19372641c8cc90f755bb40e50d653275e66169fa77001a9cc2985001c6d21a43000ae86446ecd4fdbb862ac4a3a4d280000393019f11d63ac36f6df, 0x72a089b36b073fc987463d72c13d951df6fa3763c8ce09e001450e8654ee4278e80000076a01b72a089b3016d0e1393be3d72c13d951df6fadd06ec794ee001450e8654f0427a770010eb28c70ce79db6fee0c9aadc0b687, 0xa4a674bfeddda9d5c13b9b037cec696e173fc9aad17b72a08a2f64c3035193264d4e8fb5dc43aca31c339e766cc1de916c16d4420a694c5504761db1e25f508d29a385e9dc27d0ac1d8a77546e8383a00000163c5ff6a01b, 0xdc3c9aad6b7dc03e69299d2ffb776a75704ee6c0d97b72a08a2f3660ee17862d226d50eb28c70ce64a1321814e99daa30e89cf3554d0448153fc6192502d6808904e87600c00001e23ac7586dedbf7278bef12e7adf700f9, 0x35868a7e9a9a8c530a6c2f0669d1323ed770c78d1a7709f42b070d2006000276291a40023741cdd4138001a22f7b5326e4c2fed39922890f29d7124d73460cc00001c980cf88eb1d61b7b6fdc9e2fbc4b9803e76349cff13, 0x9e0000500c7380cc006f0e480b8000e00ae0ff26e4cd680a75917fd63ac36fee0dbdb749dd91d6fcef8bf1804f495016f1de06776a6e12e756a91390eafb04bd81b9b89f9caf13044efc3bbfc0140302f00318b4f0175be, 0xdaa5fe73cc4534688690c31cd60469000c990062b8781a400000b6c18a0035803f05200f58bb501882070057d6813f91f3cd6f37fc612cdabd2eca1abe98f0dc8d8e01606f90ba20bc001c9bc7de067405ba4036e41e5f1f, 0x29a3a13b878ced7f6c0c013bd706add8725e3a0006b1d6143ca64df06bbe5046b2ceac75a7324ab6a6c3c92fb0f7b2e0dbfa294274d12834a9dc00698eea69400694d2a4a00064cd6265461d5b8025c43c31d1d00035a19d, 0xa4e5b091ef9bb67acd59979bfc8dc9827404f1f6a99d01771fc1b9018a06dba8d223a3a29e5923590e2970d2001ac358cdfe4743c74108a5c3a0006b4d625b2e3f29f07ac26f835df248e87a084c39cf26e4c2fe6b26214c, 0x7ac66e97b53dadc7005707f93014eb22fef1c05ba403c06e1dbdd3586569e42fdea3a0000031c00fc14eb1d608206917bf27b1dc9ed5de156869000d600fc14803d62ed40650f4103802be4cd69ac8bf85e20fb535ef1e, 0x8bcf78061ac79a65de5caf86c5e390938bd7c0b8999553d4f1b9ef5579379a49c456b5e53b8001a5c179d8030ae0ff5a029d645ff58eb0d6fe0ee4df0efd650ffa9e9bbd5e57dd32f7714cbd273144f07400a018e7074000, 0x388e4abc971ef21b82b3262636d42b000e36541930009d0e8c2b056000005b22a80003a36a8d2e0a00c2beb1e489dcbdf099ba9dc000571d1b57920d2e77e335a74bd66217828031c00ff26e4c053ac8bfeb1d60e440f01b, 0x3588b1c9364b5e6a62857fac41b9b300021071273b64001c17c9b9103c06c06436551ac0a5f2310bcef591abdf5c01e180b810158d622c72418ed79a98a15feb106e0ac00382b910365fc42b8e55007b9deb29ab4b0846f5, 0xdabd2fc6277e47e4ca5b912f1d300f01bb1d178fff2101976d544360ad5ac1c6daefdbe5b34d5a58dcf7aabc388e4949971ef21b9b55b1682a6c2b000df3ad390e4dc994a27429b68ca70ef88f3f95f1b5000d6052f91eb2, 0x32f2bcfff21b93acfa58d22f7c266e8d2001ac419bcd32ee4c42f05d645ff5839103c06def3cb86c604d61789aa4e38171353d4f1b9ba52e2713bcd791a4000018e00ae0ff26e4cd680a75917fd63ac06973be0a214746b3, 0xd645fe6252c210d9800718e2f930220c380251d3231d0880035917fd60604d64c4a58530a6b240f29d4c153d463139068e6eeb42494277000005bc8e80003802beb10520fc0182e066f1c05eb404e15b266b0727cef82bcd, 0xe77c5f8c2089be1794f55ae27b538f527e52e40b612303763de7b7532e08a913be4ef4b82236653539f8c94c29a6a4c8192573321cd05a65488d922744c888adf844001c6e2a6b2d825ee4b1080f09d11153cb7e640c8000, 0x2ffac022783b93df8ffa9eeaf2bee2d2732fc7f6a11b0bce904281e0370edeeaa83026b26ad426e6e94b8f43660c988f8afbaa110006b41a46776a82907e15c170031c1ac419bc7016314740270ac98739e4dc99ac8bfeb0, 0xd64f0e1d80b810349c93666c88b2d79a97f07776de1a552b691a990001ac8bf9813585c66ad2cef2712bc8d200015f5882e1a5b542217be13b1ead044001ad06919ddaa3802beb10520fc0182e066f1c058564c39cf266b2, 0xbc0032636c9faa69b82740dd3a2bf9366d80018eb3026cdc00064d25f5e54d1613fadb00017f9aad98a614db664bebc96131cc85b50003025c469330b666553b800f27b5483b9103607b5a6b0e9652fa6178d67cf391e4c, 0xac0018a08e11c0035a057d621135bf4be79ac3c614be99638b9f213fe5e36aeb3f27c8c2b0031c00ff26e4c053ac8d5efae0148c8385e7222140f01b550640054084eee49b522c6d96cdb25af352fe0eeedbc34aa56d235, 0xd687ff58eb0db78683808fbbe34800044f263800183f053ac75bed5d61c8c2f4dfe0ae440f6b4e79e33a594be980cc2b81b86c5e2c77215505ff59038efdbe4429ffd6615b261ac1a54b3b0408dea65405b418daa6c475b1, 0xd63ac35a64d07e15c70003089c8f9e793d6fb57a5f8c54252cbc74cb1dc842f0339be0e382885db4e440f01b5510d82b3926e68b0690cec35838c82776d98a80180009ddc1b600009cfd93b80009c640c8000c8abd0c8000, 0x6f200084e086f20020e46edc6380004601a43480005e1a434800109c0e348006e30bc000176ec22356e956e50ae00376ee5a5415800028d9fba35917fd63ac36e715e2549e6febfb2976c2200007f1dc1f8008d80fc00029, 0xcd10e00038b1f50800038bccaff0004281d8fd80009316a2485b35f7da0002f63977e0007063a772001cb2ed77000322ad576a001cb3a37460038ddea746001cb3997320038dad4732002376e372c002303796f200070379, 0x5958bf3bbb9c4cbfd72bbfc4ec0df6c8a8fcfd9fe4208a934cb2c55a2d15e3418527a5d58ec55001a9cba9750010e246c680010e24a4570010e2424550010e226454000b44df99f957130006a733e67c006a737e6fc00319, 0xe9b0221b00a8dc00000b696d200000b686d00039e72300e02004be78d00002217fd640a3bf6cf07fba358eb005ca7a93ed4d7f76c2b4dedd85682bdcddabcecbd44f8c0349bce64d29185ccba35a2b234562c76ab2ddc637, 0x3cda63744f8c0349bce64d29185ccba3591a2b163b5596ee31bacac5f9dddce26908b9461496c4ed11a9a3992f4da889be2cd2b822000952c2a5700084d2a40042811525c0042814725800428184308003d01ed21000739, 0xd6000e2ac68d63adf6af3ce460a367ee8053ac8bfd943ad76d1c6bfdb3b9e93907088e45c901e08800001ee8d63ac367d94bb7b66878850505ff596bfa4fb0883c55e79c8ceb238dce6ae346b7daa1101f82903a069b4395, 0xb261100017fd6400c1477ed9e0ff74029d63ac22af23e79adf6ac6808937eb5838e0a2177a6e589f18069379cc976ee6e948c2e65d1ac8dd9a2b163b5596fb5dc6379151f550acac5e0773bb6877389a422e57ed89c14800, 0x528eb861000d6000f57659d63bc78b829d59ce49dcdcde06ade682408800003808012f9c148000140100639f0500035917fd6200f743f7051df81497bf27b1c2229e9bb64f6a0030000a1fbecfd65ac75859405d76f6e6bf, 0x16e880db950450efbf36d094dc4bc044e9a4f326e4c16e309b322c8028d45c5b5b784a0d2e9a5608d9a48c20005ff58003d5c0a7563a2036e541139f9b9aab59659a4fb72763692e26b0cacd5aa54b1986f5dfed042891f, 0x62a03c0780062803c07800d545ff59659d63bc763d27d83af76eedf3026b0b8b1d9ab5499814123e2e2ebbae001ac001eaecb3ac778f17053ab0146b4277b7aae7399b80935517fd65b1e93edcdc1af76ec2c00db7f783c3, 0x89370bc0246e30b1e1806016129d101b6dae541143b1855f6f83ae01eda5b322c8028d45c5b57f16f0940b934ba6807800d645fc3ec9d01e03c0000f02003c003d07160400800062a040080006280400800085003c07800, 0x7aa8bfeb2cb349fa6907d61ab3576b101f37f9cef03576501473c8d04b01217878748005805e42e89c881b020003266b4d6000f566ae0505ff596aaefd96758edfdc1b7b6e93bde3b1f5ef1727949eae029db9d3778739, 0xcb21138bf180fb71d14f4be424e0613930481f400007010e7c6100000c01758003d59abb5880f9bf650146aacb3acb8bf18b8f05c1101d8bc73c0407d001ad358003d59abb5880f9bfce7781ab0500a4963cd048110006b4, 0xd5dab35880f9bfce6ca6c1b8fd2c9c1780fbd3483ef0df46af26e4c051df80280682e0880ec3b39e01c043e3037020dcf7ba586b0d4cce7f0ae4ee9929a54e489bae001b7360eb4d6000f566aed6203e6ff39de1650146aa, 0x226110006700280572c65ad57ab514cdc43aeb8006b4d6000f566aed6203e6ff39de1650146aacb3ac8bfd27d83b7008044e2fc62e3a29e97c849c3ae184e4c12010001ad358003d545ff59659a4fb7008044e2fc6114f21, 0x4803c006b402067b5917f007aab586acd5dac407cdfcb25ef85f4da41c87c9edc08965363dc7e97acc3ef0fe73bc37d1abc9b9301477e00a01a0b82203b0ece7807010f8c0dc08373dee961ac353339fc2b93ba64a69539, 0x732e8d6468ac587a9daacb7701131bacac5f1f33be265ca39ddfc200060005b0b56781100000500d05e0c02202000358003d59ab8146aacb3ac8bfeb1d6803e6fd94de0040bdf93d8e67b85dc7e9bace9072175c11061393, 0xd60f17c0eaa06be0fc371701e0035917fd63ac001e59d55ab35702801fba01fecf7ef37e87d94de075b6ceec222518ad5c8470a1b9e71756564f6e010184e4d0101d034da1cabc503c02e3740889f18069379cc87a74a461, 0x560afb841b9001930d649b9aa73c006bdd684ef6ee4dc993b26296131c654d633c9aa659582bea0154c909b90000176f6e0009b7c0341400608c0feb2d63c5f8c6f185c85f70ec1ab41f40000600a0100182303fac8bfeb1, 0xcb3ab89e52737357360f4de73d783e800dbdad03ef832ffacb586dfd637272cd27db800c1080503e08e3782dd7bab00200682fdfb704140344ef6ee4dc995737d7392bdd8a084dc86831cbc1b939f4bb7aabc6cca6b66b49, 0xdeaaf2de34934b9d95869a8aa000bfcd56cc475431ea001af7806fac9b930ea96131c71143195358cf26a996560afa805532426e400005dbdb80026df00d0500d6b400608c1081fd645ff58eb001e01c0407df0772416ec7, 0xbb7b70004dbe01a0a01a00608f5a13bd63ac03ef3ce47570af793f07adc1693ce739675917f78a0200f82100f49f60f5ee01bea086f029e5e36e4348dfaf60bedd4c39cf26e4c39e7a91629a6e1b36bf9280dd2185ec9e, 0x2ffac003808752e777cf13e53370b4221a41154006b4277b776f6e0dbe00c1182103fac8bfeb1d60010028068280683ef23e79e4f5bd5cf060b72ceacdf5c039c95e78b05c9e5278df0d003808d83043af1b98ab3b03e800, 0x9bbbdb80d5ce741f4006b400608c0f97fd63ac36fededba1f62af83b920b4cc6c7d7a01dca82d0004ef6eededc1b7c0182303e5ff58f3be2fbc76a6e12e7155ca97b33d569c76fade0069d480a016f0e2a80000608c0feb2, 0xe79ad01181fd645fcb66aa246e5483ed4e3cf3cf580c35738dce027034e823700004607c038097ff178006b1d61beb89cdf8aa003586b1e768238c71700608c0feb20080140342e82fb0483f8e0fa6600067fd5fac7786d5]
private def sub_c_0_4 : List Nat := [0xe5325a114df749c540d02773725c0071fe41c8a4b000d8241dcec8400000f8bf1805bac358f3b4111562f198e79ad01181fd645fde7ec120fb714f07d7220b81265975c8a790bae00000f8bf1805bac358f3b4111562f198, 0xd61ac79da088ab17b9e02303fac8bfc6e014f3dd76c120f1583ebae0000b4cc6b0d63ced0400303fac8bfc6e75c03242527cb325e370008dceb806003e2fc6016eb0d63ced044558bc6639e6b404607cbfed42e6e55ceec1, 0x9885362b2ae16c3746d1fd9d2c79d6589bd8de21cd9c6d8b707085f40ee244486d8be17c004a9002179c4b89000425c4b89001a89c4b89001930d3a61ce79376dc4e9a46a22b000cfe19432800d4a19432800007c5f8c02d, 0x9d20018f07f0e13a64b80063a1f8374e88dc0035516cd63ac2ed82de7743c91803047ad1d719e2fe6638bf184111562f01f753c79c701a2f7b52e3ed5356f0f9ceb204241e1f2a16d0ffc32c10e7898739e4dc9869cd6676, 0xce79323714724b9daebd9c0fc1b91f816a020035a15e845ce4d5eaa2fe00c1182d331c5f8c6b0d63ced044558bc48db43042d8eb8cf64dc99311b314c29b27a3721fbd925d576dba2a1fc3877602f82f4ca9bd3b6734e69b, 0x82067b26e4ca1f76c2fce95354064f441deaaf28b14763a5f6e51a9692ae4ee992cb93482f8002d898739e4cced6714d925b7ec74d497db95458006b4e3db508397f00608c16998e2fc63586b1e768222ac5e6d0eb8bda61, 0x33c5ef8bf3ce7698739e4c2ffac6764c531ddf0c09a7358cc18ee769884c6ebdca23f4b4006b405a6600182303fcee2aeb0d6282091ba9e3c57883c22e73cf35502e357ac810c3e2d8eb8bdf17da971f6a97fe31179b4304, 0xcb93482f800cffaf76a1072f7aeae3eb3dabc2aa665a8b800091803047ad1d719e2fe0b4cc717e31ac358f3b4111562f38e034da0b617b4c39cf2601fd64604d39acced3122e5d7298e044f514b7e199c0800d69ce7933ae, 0xa1f4b696800d680b4cc00304607f9dc55d61ac504123753c78af107845ce79e6aa05c6af5902187c5b1d717be2fb52e3ed52ffc622f368609041ff99ec9b9302fd2d70317274a9aa0327a20ef5578872e51a9692ae4ee992, 0x28ec743f4e8756146ae8000060841182dd61ac79da088aa07e0816c246661d4ed4d69c7a96907845ce78bf188bceb8bddc7daa678bfb8e034a87a5b68e79937261ac9885362b2ae16c3758f57c75814aa1800e760b758eb0, 0xd61ac50412375241e1f16c75dcf35a05fa875762e05f00150c018210460b7586b1e768222a81f8205b091998753b535a71ea5a57883c22e73cf35502e356eb8cf17fe2fc622f38e6d0c10bde4cd653a54d50193d1077ad16, 0xcd509acc80072d19a33000c9b930b098e3fb588006b0e760b758cdfd68eb8cf17b411cf130e73c9943e6298134f9db3c569baf9e8b8dc142b21f9888eaba0033fd43a8600291d25dfb50c006b200607c1182105a6639dc55, 0xdab50ccbd22abbaca1f38e034a87a5bff0ca98739e4dc9869cd6676988536b14564622d86e8dab816c8d4378730db16e0e18cc81dc5389ca4b2b2786c0da80606b98001664008e0714e2800109714e28006a2714e2800319, 0x81a51d8e87e9d0eac28c0d00006b8c71700607f596b1ced9e205569cf41443f215e636fc3340d00000c1082305bac358f3b4111540fc102d9aa8bf998e2fc622f1236d0c11d4ed4d69c782ff3c9bfc5413bae33c41cbddc7, 0xa45575cc45ca5cd9a20b64deaaf14d40db375610e5ca352d255c9dd3259726905f000a6b26e4ced9728d4ab569366c00003047ad1d719e2fe0b4cc717e31ac358f3b4111562f01f753c79c701a73841db43ff2f698739e4c, 0x1b4c7ac4d7c758de1b62dc1c319903b8a7122272964f0d81b62f865001ad0b66b175c5ef8b82d33000c1181fe7715758208246ea76a5c7e97b578f107d545ff8c45e6d0c1010c1033dcf326e4cd650f82fcdfe2a09ea1997, 0xa593a4368000060841182dd61ac79da088aa07e0816c246661d4ed4d69c79d719e2ffc5f8c45e71c0682f833a5a57b9cf3cd540b80617bb8fb5550f4b20eda1ff8654c39cf26e4cd6469cd66769894b0a6b818acab85b0dd, 0x81a00375398001ad0b63aee791735897be2fb52e3ed520faa8bf8030460b4cc718d61ced044558bc48db430433d937266b2a0327a20ef5579458a3b1d2fb728d4b49572774c965c9a4e040016c2474b75a15e75c67b5917f, 0x2fe5b3551236d0ea483ed4e3d71dc774b03417c199ab05dce61115ea5a1962e06d534e06df1a96601fac457ad28b4b402cac9f03582ab88becef166129d34052d3340be001cb2aca02001cb2059d2001cb2f38be001cc768, 0x8ab178cc73c4c39cf26021a1f3b26298131c69cd631d6619daebb81d7c47c4d86d844000988b40dae04000016ce1b4006b22ffc7f90d200ca000018210460b7586b1e768222a81f821ad1d719e2f7c5f8c45e331cf3266b2, 0xcbefbe85bbd0fc14798db10cce04006b1e2f71c01f188bc08696b1d66175ca63810dbaf84db81001ac8bf803e2fc622f0230187ec0fbff0fd622088510cdcc696800b29ac5d717be2f71f5a739e4c67801f1805bac39da08, 0x43ac8bfd2cdeaaf08406d169af84d89c68cef40064513827000003e2fc6016eb0d63ced044558bdad00f9980bfac9d719e2ff480b9d93908030120237927ef5e17be1e086083ff4c39cf261a73599db3c52ccf4855c0dec, 0x1c4388006b22fe17c01823e2fc6016eb0d63ced044558bc07ccc6b42e764e4200c78aeb8bdf0f752ffd30e73c999db3c67a42b4b58eb30bae56e088590cdcc42c800d68eb8cf003e2fc6016eb0d63ced044558bc66326e4c, 0x8712d25a00072d6eedd800e366cedd800d4e6ccd9800c9b93206b05c1d5f32963377eab85b0dd5c3626d700072d5f2be000e37916be57c000bdb2664d5d6bb32964f5fcb771d57c00193503e805a5a5305f2e1bb4b400314, 0x5a52b3400a459593e06b05b5d17dcce2c0b20038c717e799305ad2d59593e06b05b5d6ee2f8c39698b30949f1a17580029ae31c5f9e64c63acc0ad8b5a5ab2b27c0d60b6baddc5f1872d31661293e342e100085034068000, 0xda8164006b4e73c9b785940be00c1082305bac358f3b4111540fc1075c678bdf17e31178cc73cc99ac8bf95e9b9480b9d93e1f71f5e6dc908db5d482e0187ede4824543089c0d2e77aa682ca351c57083f5d66835eb4a06e, 0x2044a8ac309a2e61cf20006282a61100072c90d2180072cef5de800e36bc5de800cfe12c25800d4812c25800357bc1e1b8100000c11eb22fee39e4f1f0be0035a3ae33c5ec16eb0d63ced04718e2fac82f8650b2a7a6ed93, 0xc1627c4f8008510898b0007301396c2ac000f40678cf001a9cde1bc0001394ea9d000e6100200001c6d78200001199dea43c58790f200072c790f2000e36790f20005adb7b59b4e660802c3aac689088f2316cd4c3d89b34, 0x24617c0d3819bfc579e29e03e5ee6eed483c65e9155adaaa841382187c7ed82261ce79372650f98b574c09a79cfc673b678ef375f3d17113c8564388ee621315bc3f3c90353ba00c9f94b08e2b53a6f067aac350c59bc32f, 0xab5b5550f3cd5537f8a827e960861f1fb4c39cf26e4c34e6b33b4c429b159188b61bb702d92d219cde24fb6c1c281d650c41f0806bd8c4001ac8bf85901400c11f17e300b7586b1e768222ac5e016f175516cd68661d719e, 0x46f14b66b43306789185f034e066eed43f698739e4ccec6a0be87eb95620d49bc000c76eb9253500004feb40b202816998007c5f8c6b0d63ced044558bceb8cf6b22fe08c05bc524617c0d16c702a780f97b9bbb520f197, 0x4602de29230be068b638153c07cbdcddda9078cbd5adab37f8a82187daab9e64dc983122e52e882d9b7aabc5346f0a3b1d2fb728d4b49572774c965c9a43100002dd61ac79da0875c5ec01f17e311562f05901402f5917f, 0x1bb702d937819cdb16e2cb1c319903e23378ae5c5389ca593c759bd09ad1211149096002cc8e097908800599616d10004a90bd2d95c80095217a541bc00027f5a0590140b4cc003e2fc63586b1e768222ac5e75c67b5917f, 0xd681640502d33000f8bf18d61ac79da088ab179d719ed645fc1180b78a48c2f81a2d8e054f01f2f73776a41e32f56b6aaa1e79aaa6ff1504fd2c2582187c7ed30e73c9b9304f8c49cfc64a69081694b8d39ac8ad9d9188b6, 0x4607f58eb02460d5d4bff00c27c006f035765083ed4a461640004bd69ac8bfeb1d61be77d713efc0e02680005bad001823d645ff58eb0e77c5f8c2083311562f3ae2f66782c80a016f14b61230be069c0cdd097c7825800, 0x195352ea9cae63552525b8a9ecde000d62a780182303fac8bfeb02460d5ffc5e00cf3dc70330345240004b05bad00182303fac8bfeb0b29bc3937392bc1644fd202e749f48eb3e96ffe2f55900ce464202401831000003, 0x57a6a4601369d1d0f994f2d282bdf548a9034b56909159593e06b055bab0900e525732e8363890d8000704765720032a6a907c0f80004bc985fcd61cf6e76e53d800d62a780182303fac8bfbff8bc019e7ba4018069cd9bd, 0x8d203c0443eb937166ec10c989eea344123a756dcd359aa0f8d129a6e01b217d810f122a4087ea5ab2b27c0d60b6ee2fa43a7e03c0000304208c0fc105340b75a04bd61ac41c723d5dc54139bddf0ea4034dd4c39cf2617f, 0x32b6e436000c986075804bd69ac41c6aee47c54de5c905b37530e73c9bd0d9810a32af6edcabc07c00001821d620b46229e2ffac8a4d27da808c0feb4097ac01c723d5dc5413973eae6f77c3a900a0125799737801a1581a, 0x38e0e81d000d6012f5a6b1071abb91f15eaf2bccb9bcb939372617f359354c083ebd875f3cabc32b6e41f000ba736ceaa43001ac025eb4d620e357723e2bd5e5799737972416e4dc985fe87cc53026b26a83ebd875f3cabc, 0x95fd5ccbdc53786f77c3a90080140343e85606a3480f0d890c1f546883a78eadb9a6a0ea6aa9a345d0cebb30b029900780000608f582bdea22be0383bbaa059321d700075416eb19ba0eba5412bd80e8001d505bac66ee4d, 0xb9447c3600005bad001823d645ff58eb001fb6b80208e71df84283507c01019ba003403c0000304607f5917f79f0b80483e00012c16a61ce79335a0030460840feb22ffac758410188a781c6aee2bc8c13949a4fb50b9cdd, 0x188000a61088dd27862000e0bb535a74be73c9b787932f612c16e4dc985fcd39ac9881b0a6d628ad5f5570b625e6564d9fd63d72af61a66921b000261ce79db82ed4d69ce79359405b93358eb09d943cc777c302c77bcdd7, 0x93cd937aabcafb66ca4800d54c1358eb006a98739e4cd659da8b1a847fbd43f01693c1b8a4800d54c1091eb42bdce4d5d9405b9372617fd63ac2623661885364f21fbd925d576dba2a1fc3877602f82fbaa9bd3b6734e69b, 0x1aa9826b4e73e4c17134e0bb508384bf07d2f58eb006a48caf726b285ef2606c98b1706229a29275620d7d93cdc23706e0fc4dabd06c00041f6a705d69ce49a0c4535aa98204bf07d2c9195ee4c6aeca64dc98524a3c6e, 0x1ad0af739de000c1082303e03f84c10f2612c16e4cd645ff58eb0d5448c1af8313e0b9ffc5ee9641c9a0066d0e380d2a10d94b2df29a352cc03f588af5a516968059593e06b058bf8b3095011889699a06c000e58f98c4, 0x3ae8eceb80032adc2c407e4760002582dc99ac7584eca1e7112edb332a75c006acd674ba629082921b75f0da1b226c4e1bd37a0038de454768f2d31bd001c6c6c8d9000c506c8d90002d03690825f6cca4800b675f4e20c4, 0x1d63ac0067002b93b28674ce59db20641c9b9317be29c86ba97864fc6ab7d6c623ee23ac002dc1c388c758e1001ab001f09d6717b5a74bf2612f26e4c043ac8bfd2c1886f4ca9d72e39e6766be2926f40004b189c27261a7, 0x8206af93739de00b75804be97564122a137a6b262a9a188dc03f52edeb9355e59b78af2787b6d75298739e76b11044601360a33c14a3464dc765909372b96dac4ad21a6169bc60a958f48708eb40fdbd654ad1f075c0004e, 0xdeaaf1b859b0fc75d1e0b5693bfc5b461d1475c0064c1c46b359d2dc9f03582daeb76ef4734b4c5984a4f8d04780035917f00603f84d94d625ef5a15e0d9480b9dc7d671781181fe16ffc034840187ef26793db80bb56021, 0xe9c6a59807eb115e91e461d14ab82206c00003fc986c2f7ac75a6b22fe57a90173e17b70176acc9800c1082303fc2608594357c9b9cdc7d66ffc0345e908030fdef005bac025f4bab2091509bd3593169729ae1edb7268c4, 0x5bc275897b9bbc17c9a61ce79335850f98a604d3e76ad26f40000304208c0f80fe13043c997b0960b75a6b22ffac758594357bc3937392bc1b290173e1fc2ee3edcd67d2c173ff8bd5640336d908030fd8245426f54d1d7, 0x3af7b2e0e5f7de8edb314db674ba2b1954622d9a4a3b001e4c16a61ce793358eb0a1f314c09a7a299d91d800d685ef84eb1ab5b5425eb0071c575779305b377596d4e1e5b292997247d2f59e4c37ad9ad9d2e34e8eceb800, 0x4766b14d52e98b1737aabc8828f0a3b1d2fb728d4b493ba64b6dcd2cb803c00261ce7933596b1cec6a0be87eb956fcd4a3c001ad0bdf09d6356b6a84bd600e38aeaef260b66eeb2da9c3cb652532e48fa5f05c9b930bfcc4, 0x325b6e6965c37a0035917f01400c11807016f14b615e702f240d06c00012c16e4dc99ad00182304207f5917fd63ac00797be13e4e0806c53c0e26ed5ad5dc576a705d67b5787bff8bc5b091806a4ada1c71970340cd50c3e, 0x6b27913ae3dc163ac6704c0000b40181f09a03c05007017e0758eb40d9ac35917f046f141aa9e07c5ee6ef05da812fc1ed52d9aa81c715e47494cb82187c7ef26e4c37a75cd652e8b9bd55e44147851d8e97db946a5a49dd, 0x608c05bc5f07b5758eb006a07fc082dd681b14f42e00c48c2f81a543aa81c715e465b292997a440f8bdcdde0bb5010c3ee97e30fda61ce79372650f98a604d39ac2e39da6223bd2575ec389e11c0582643fdeb6cd5a995, 0x37a1302f9ac5354ba7390801e0002604d01e01c25eb22fe02801823016f17c1ed5d63ac01a81ff020b75a06c53d0b8031230be0695096cd540e38af23a4a65c10c3e07dd2cfda3b29361c2f80037a13407807097ac8bf80a, 0x608c0feb2d6305d0beaa897638b9949001af76382dd6800c0fc84010031c88240be0032c973b1c1300004d0960b7266b400608c1081fd645ff58eb001e01c0500b78be04b66aa247e0f6af8c0d8a781c43ee2bc8e92997, 0xe73650d594fe5200c1082309a07f804102bdc9b6384bd645ff5884ca4617c0200500c6f759ef806b7260a3c58dfab00d0089d90d3af1b93ae00003005009ad02593c099bc2ca6c700607f590027ae524041bd00165025eb4, 0xd626b2963df010025ce8053c8310cab3030343f56591b1daccb9a17896790000030460840fec72ff930d63df0120235a13cd7a12c16eb1d61b73895239d943cb9f7c303c898eb309aa6549898088a754f2000d684f3786b0, 0xd6457a961e409b0439302dc99ac76e712a473b287cc5cb25cfbe1c4d6fc8a90eb39aa75622f794e82023d06e9d15ea9423b001ad00793cde1ac39cd9435653f9480304208c2686c03fc020815ee4daf76384b05b9335917f, 0x35653f9480304208c2686c03fc020815ee4daf76384bd645ff58d2c7be02004b9d0080151d8c4293acf7c035b93967565529d86e4a480000607c07ebde01ad09e6f0d61ce6ca1ab29fca436023043b1cbfbdf010e7402809, 0x461375a06c03fc020800f279bc358739b286aca795ee4daf76384b05b933596b1db9c4a91ceca1f317a0e592e7df35bf22d66ea40100400a019e643e010712909d588a6a59857f1001ba3d149001ad00793cde1ac39cd94, 0x88a87817b41512a6e7f82f00098739e4dc980bd57b4689ca281780063b96426e4c00608758eb0848604cac45bb6879a0a895373fcdc8000060841184dd681b00ff00821ce79300fc9875f891499d8638a480029279001821, 0x1937266b42fbdb0c057d2c31c59b5826545f8dc800d6400c0f80fd8e08cbfebdd681b026f002bc4f2ca6f035748cb9f22752011e78080430f803005a4052608739e4c12f263669aa532b11fd63b5f5571c725e6e4f5521, 0x2c2638319fd50d354d61e4001930d66b4279b1eca6f035748cb9f22e73c9b269a93af1915aaae2dc71da1349a65bd5455213ae000d4eb0097ac72cdc9d684f35eec705b934bf980afa5859e1dddb69cd16633affa5c941d7, 0xc9b93220e9ed3ed05afa3f1835fe4f06e478003266b4e724f025f262ffb1f806bdb29bc0d5edca465cf911e4afadc3586b1cb37242682d4c39cf26eb255e4db674ff4e81faedc9dd3ed09a82410e17ed1d800df5937261d5, 0xd8e12f26e4cd645ff58edce2548f2c973b93483916b37520100280679f0f80402f3586e4ebc453c95f5b823b47976ea62864e88b37aabcaf4d05a4e942501b89bab090c1fc4b69a941dd45b02f000b6b1eaae0fec783f800, 0xd8e12f266b22ffac41784ca4617c0200500c6f759835828f163781a0110d3af6cd0fe7d19e02f001be35a729e01af763e4d2ffac5582bee101fc001490060841184dd681b00ff0082003c9e6f0d61ce6ca1ab29e57b936bd, 0x35653f94bdf010e7402d2cbd997df780943e0b530e7332a30157ac33d548650d0b10f1142ff6468ca294e44ea00ab83f8004c39cf26ab016d1382f800293ad00793cde1ac39cd9435653f9480304208c2686c03fc020815e, 0x9aa068a692f0ff9e5a0c4534976d4da891416c61850b0dd27822b830bed27b207f0005275a73901e4f025f260060841184d0d807f80410c980bcc757d5345ff5eec72bc5cf914d525f934a6b66d6548358594d63966e4ef0, 0xa1fe25a17df00d6379ea39e0bc0000303e03f5ef00d684f3786b0e73650d594fe521b011821d8e5fc26c1005ea69ef80873a014026b22bd4b2f665f7de02425f26c9863abea1f2920b726eb1cb25cee4d20e4504f59b66, 0x3512dda0052920035eec700608c0f97f012019ca87f00012f5a6b1d61b8426038e2a1b0006b401e4f35eec709a12f260030460840feb22ffac758594357bc380726e725783614f821ca4a482f31ca6abed2c7be02004b9d, 0x3d40001181f016015d49bd00000c1181fd645fc0380a79e578006bdd8e0b40182303fac8bfeb1d61b6904085292e55e780429200016eb0d628204287fd684f39c04be055679497fd65df81a96cd7a1340182303e01c043f9, 0x9ab4b025f83dabac01c723d5dc5413d8e06a5b26ef294c39cf265b3bd67137af43d24fbf306613d4cc1a0a7411d5e8f5000d620b4e275ac99bd75a04bd600e391eae9ba137268030424c49cc45e920e88fe7ea98484ecc25, 0xce7937266b22fe6066da412c2cf0cb2b08628c59553d53890c005dba1fab12080005b93001821d626555a52ea98713ad44188a7d00000fd7bad09e02f0d85ff596c7d620b54f52724600c1181f09a085ef80775201404808, 0xd65b1f5882d53d49fc1ed5d600e391f15d5daf66ef2937809c9196c09b937260030460840fd2c7bf35403808012ea4029ea3e890e9754c389bd55e75a692ad620c453d4001986b1d600d49196cd69ca49e6bdd8e13416a61, 0xd85ff596c7d620b54f5272466f43f84bf07b5758038e47ab8b664c3d46b2a6715a5c09ec7035389bd620e8f9bc871219a9660d053a08eaf47a8000230431c92181a4860001081f88af5c0424300012f5a00f2780bc3617f, 0xe47abb8a8272d937530e73c9b931b53669ab6ce9714c6e04bcfa49be87cca22bec903d982287e86090c006b401e4f01786cd7bb1c2682d00608c1081fd645ff58a9ea4e48cf543e014011d49ea00000c2680fd7bad09e02f, 0xce7937261ea4866b29754cdeaaf220a5d88a6a5a0b4924aad7a1deb3d4003b621cbd69740000304208c2680fd684f01786c29207f63eb105aa78af4103d5ac8bfebda4e48dd480479e0221f6b006a00825f83daa6f43f838, 0xc9a00c10eb1579d69a1346073115549dd48600326e0edb66413bb6cc54640006b200607c07ec7d620bc16eb42781b0a4a9e0465ff5ed27246134af3a9008f3c0402187c12fc1ed537a1fe0816c9bbca758038e47c5757261, 0xe465b091835f06ea6080270fe6f40200279f0f8041ea31ca6ae0dec9ab97df79f490cc1243b6629b6ce9767c9344bda0c4513c692183ec08a0bc00190c357b36a84bb1c23d21db33e8d06da88e3e8002f664c31c6402582d, 0x33dabae2973a4e48caf04d00608c0200c740e700d02f00012f5a6b1d6003c9e02f32e887a614bab24d3575c53787fee480f0000bf5a00f279af76384d0960b726e4c00608c1081fd645ff58eb00d85254f038a4e57b57715, 0xcf102a7967a0760f10af312920035804bd68628b4178ab3abb58dc53ff72759f2605bc094f17fd64678b9d272bc52cce84dc9800c1182103e27e2f7057bf338d606c001ac75a00f3145a35804b2f15679302de04a78bfeb2, 0xe4c0b78129e0465ff575c52e749c9184d2bc1b35eba9008f3c0402187c7fee4eb30041fdfc9bd9ba674a79978204d0a5a61ce793726149b677ace26f5579d6ba193188a0e88fd4c68c484ecc250740035e81f32aabe67676, 0x3145a35804b2f15679302de04a781197fd5d714b9d27246134af6bd752011e79ffb93acc0107f7f337530e73c989913a6768155e81e1ea0013759e16138f379a4f432146f0006b200607f5a00f33dac4c5168d6012cbc559, 0xd6400c0f823043ac75a00f3145a35804b2f15679302de04a78bf99ed5d714b9d27246134af06cd7aea40243e9ba7fee4eb3820674a7a61ce7937261819b6904b0b3c56065a18a316554f54e1f4000cc35900303fad0cf6b1, 0xb8a5ce9392309a578366bd7520121f4104c39cf26e4c0746f0f55eb3e89b81d00005bad0c5168d6012cbc559e4dac78106cd7b3754f17fd6467b575c52e749c919ffb93accce84d4c39cf26e4c182ac23ec3116c9b800330, 0x2ffac8cf173a4e48c366bd075354d654c00607c1184d2bcea4023cf0100861f5c9d660083fbf937a53ccb9344c39ccd4949b677ad0e44188a524006b200607c11821d63ad00798a2d1ac025978ab3c9816f0253c5fccf6ae, 0x1ac75a00f3145a35804b2f15679302de04a78bfeb233dabae2973a4e48c018210461340f95e8219372606cd7a0ea6a9ac2927aa6ddeb2c29b99e03a001ad00799dd605a0c517829612eaceaeb8a7ff266b1e4c0b78129e, 0xd7a6f40f82379e0240402187c57a0825d883114360000740b75a00f3145a35804b2f1567936b1e04a78cf6aeb8a7fee4eb305e0fb5ecdd2ffac8b9d27246674a799726813530e73c99355b994cb67cc98eaaf9021fa7f86c, 0xe4c0b78129e33dabae29ffb93acc1783ed7a674a799726898739e4c0d96cd57936ced3c836000d6803cceeb02d0628bc14b097567575c53ff930361aca986a41d00309bac79302de04a78bfeb233c5ce93923b93acc1783e, 0x3ffac79302de04a78cf5c9d660bc1f06c3d576ef583a006134bfeb22e749c91ebd37b3740f82379e0240402187c57a08261ce79372614c3fa47497f3238f11645481eaa2d9584312920001d6b1d6803cc5168d6012cbc559, 0x33a53c9a14b09a98739e4c0741b1981eabd776ca4cd53586f03f29b903219a087816fcc9186788143573d03c42bcc77aca61e00e80071b1e03c00071bc8a3546a8000135ea0103c3780035a00f3145a35804b2f1567575c5, 0xce61b047a43b67d15188ce292d1ada88e0d8000ca8c08fa5240012390d21d8206c001ad0079783145a0cf6b1d6012eacf2605bc094f15ed6400c0f8232fe0bde7809010f840d6aeb8a7fee4eb307daf66e82187c5ce93923, 0xd659db3c67a42b9f798c3f0786f000190d6803cc5168d6012cbc5590060841184de0407ccf6b1e4c0b54f15e8200eae0e1a2ffacb575c52e749c919ffb93acc1783ed7aa6a6ac3ebd9930c71bd79e0240419d29e65c9a261, 0xd645ff58eb001e5a0bc18a33a67aac934d5dc0b935c553c7fcb995eb9253e93c10d6665c9182f79e0fa1f008013af5f09bd074a6ae0dec9ab97df786c6e6536d992f378abf3cdb56831141e1a486176d4d80f00000c1181f, 0x2182841e000d63ac35a00fe41ce425f26ab25e03283500613790c96e3dc00ded9413f17805024702090006b401fc7b907210960b758eb007137757729b8a0e8006ace256381780009a12c16a61ce7937266b400608c1081f, 0x3e8fc2343907c0035900303e09363eb401fc7f9004be43ce758726ab25e032eaab1db701197f92dc0026f1e2bcea4023cf0100861f410b29bc0d5d230ffc4b5883537a0b726980afa587be1c43ab114d4d283f935590b31, 0x5bac7586b401fc7f9004be43ce7935592f01975558ee2543f5900303e08c10edc92dc0026f1e049b1caf3a90090f8bfbcf06a1fdfca17f07bc0d5a61ce79301e14932aabc5accecf19e90a83ecfbcc67fc110620f0006dc, 0x460875a00fe3fc8025f21e73ac3935592f01975558edb925b8004de3c0936395e7520121f410d620d43fbf9e25e0f7802dc9b9328783c660200c0a748fb5ea014610dc0c64f4ff389bd55e57d692ac05b68dd15a301e000, 0xac47f6beaae38fb38caaaf89cd0a90a8a13e0001e6b200607c126c7d6803f8ff20097c879ceb0e4d564bc065d5563b6e0232ff25b8004de3c579d480479e02010c3e821653781aba461ff891bd37275e2286c001ac80181f, 0xe001378f024d8e579d480487d040bf9e4ac41b26a8a10000f35900303e08c10eb401fc7f9004be43ce758726ab25e032eaab1db724b70009bc78126c72bcea40243e821653781aba47e0c16a61ce79372617f4761b26ab73, 0xd8fc7f90eb0ab25e032eaab1db701197f92dc0026f1e2bcea4023cf0100861f410b29bc0d5d230fe6f758c9b303116edf66682a254dcff3000001e6b200607c11821d6803f8ff20097c879ceb0e4d564bc065d5563b6e496, 0x3e09363f1fe43ac2ac9780cbaaac76dc0465fe4b70009bc78af3a9008f3c0402187d042ca6f035748c3f9bdc9853097980a428f222f66682a254dcff3000001e6b4e7203f9004be4c286be92fc985304fb30d6400c0f824, 0x62c855716ea640c4006b4e7203f9004be4c286be89f661ac80181f0460878ff21d61564bc065d5563b6e496e001378f024d8e579d480487d930bf9809aa6b036521478600006b4e7203f9004be4c286be89f6600f359003, 0xd8001cb2030780035a00fe4325b8f720e3e13425e4dc9800c1182103facb58eb0b286af78700e4dce6ac9780cbaa81ad8edb80936387f2bcfe6083a90090f81e09f660286be9806e7bd55e06c693d289bab0bb69d2bd402, 0x60841184d03e09363f39e4d564bc065d5563b6e15e821ac8bfa9aa597b32fbef92dc7a6abdfc9863abeba900887c3f83542fe0f94ef0356640ca8c055eb0ca4cce92342c2f83e8029d30d633902ab86eb3fc7a0f1bc36c, 0x3e09363f39e4d564bc065d5563b6e15e821ac8bfa9aa597b036341a1f97df7bdf92dc79d480443e1fc1aa17b286af78523e526f726181a16a244b41f9021144f43013e00016eb1d6012f5a00fe3fc879002fa1e8201d031, 0x9a07c126c7e73c9aac9780cbaaac76dc2bd0435917f5354b2f606c682f7e4b71e7520110f87f06a85eca1abde148cc864c13f33a90a891400fa3ec9e0d20f80002dd61ac425eb401fc7f90f2005e8201d0310060841184d, 0xd6803f8ff21e400bd0403a049b1cbf83109bce7935592f01975558edb857a0829a7be0235952cbd9930c757d92c1ff8f1bdc9b43c3667907caf10e34988aad41f00005bac35884bd6803f8ff21e400bd0403a06200c10823, 0xab25e032eaab1db70af4105353572618eafa0f897e4d29adcf5952cbd997df7bdf01087eca1abde148fc1f290fe6f530e7332a30157ac3a432868588723a17e22f6468ca294e44ea00ab83600000608c1081f05bac35884b, 0x75285d0f98e534012bed2c7bf356f6008cbefbc1f37329a4bc36679683114d25db5122814dc39a176c43749e08ae0c2fb49ec803c006b401fc864b17fe3c0b7586b1097c7f9002f4100e8126c706200c1082309a07f9cf26, 0xd6143d20eace25cef82885d7fb0292a3837be4f65bda8bc090000030460840feb22ffac7586b4c999341684b09a03f8ff21e41c7a4b02f4106f41d594357bc3937390480c6acec70fe5e394865d540d7c1d8edb857a91c10, 0x10bbd381eeddcb4aae6a9ef27b2caf3ff7520181680001f0c9fbecf00608c0f97fd63ac2ca700e4c758126d9dd8444a315abb6a191c1bdcb3aa9597177b51781200001e75b93700de06aeca4327efb3f7400304607cbfeb1, 0xd61ac407ecf04800f81703ad600c0003101e0b4ad1460490cb7400304607f58a9e9baea4bd95e0060000782d223bb36cbf7d9fba3596b0008660085cdd540c40002401f0c9fbecfdd000c1181fd63ac287cded59c4b9df05, 0x8ae45da0080960000200500d05422800e07c0b806e8e0a51a7a83e001b808f6da53c0e8006f9247aa8b66d5db140b77ddbb900c62c6e106a00001ce1abfaf418800223b675602405a0038973b01e0900052ab2bb9c07800, 0x89f18069379cc9a5230a2a732e8d6468ac58ed565a2b7718dc2e2cac5f7cf3ba6d77389aee56c5feb95dfe276067ea7d9659a66fea88657f81b22a07f000f41c58fb0d8002140ab0ca0000200500c1160c01e09a0000d81a, 0x7aa8176f924627c50807010579cf01d30000001807010025f2823045030af000796f24118a100000c0500c066e780e89f00000cb66aa06b53373ddbd914975cd95e2fcef7ceef24772359831e05ba37282e9bc8901f997]
private def sub_c_0_5 : List Nat := [0xe040facaf3be2e12c2687fb30600cc21d3725e03f800abf55cb5f4b3720001f702dc3ba372cde5640fe27c601a4de7326948c2e65d199f591a2b163b5596ee31bacac5f9df1354a998b9540965c4f7667da7a3f55b0cc000, 0x76ab2d243b8c6f1fa502cac5f9dddce265feb9473bbf7f81b0800c6603152a8534540d0d1725297c1fc0038b18c318003d0716400800000065b355035a98acb72ee7449be491ee8ddf76ee46c8d67494170319c5ae41d6e1, 0x6a001e819837200168b191ad9aa130fb9272fc829980010e189980001bfb940a6ba6a0853000d545b01aa2407fba2a66e7dcaac83f91e397b736473de2bc4ab0ce42f444627c601a4de732590d29185ccba3590b4b4562c, 0xffcb391f3cf2776ee691edd9b9f64d24da7b0b76d239c9b5370f129c36445344f8c0349bce64d29185ccba3590b4b4562c76ab2d243b8c6f2816562fceeee7132ff5caeff13b017ecff036454a69331289803736eca8cd5, 0xa9d764df4cfa9a5468c1bcbc55bc32aa33c879c328007a0e2c461e7000f40eb9e4000c67350ad3ceccf650cc6c075c003964d46f00072350d38f895240ffb6053000e79cb2ae4dfdbc1fc00003df248f5516c07fba01aa24, 0x7dc0f70a86e461ff76793e580ff7444f8c0349bce64d29185ccba3591a2b163b5596ee31bacac5f9dddce265caeff13afe0cb52aed279ade7ea7b1669a1434c486500000ddfe2c770b2b1beaad6fb579187fe5848cb62a0, 0x3cfb841f1f43f827de4bca04480c006d5dbc06c0d3d7722014fe00007a7a80f9f400001002bc43d400001f2c00e02004c687ca08cf3800e585a0bc18a2966f0006aa2d80d7776e614d6748f6b7dabbe76b923e7965764831, 0x4060014354ca55b6364715e2537c32800dd05b355035dcdbb943065a994ab6c6c8e2bc4a6f8350000d7776e6d545b38e8a6b3b3883299737880c32800007bbb73286dafbe49196cdd1c8f9e79314d676ca91e075b275b92e, 0x62a3c879000d4e62cc5800007ba097703b8fbcd21800dd0214ad4f5478003566ae9ea8ec0065950d38f6e73da48890c7a38001aaa93ec7407acd0fd8f4480008f6e007485f8621f00196755527efca790b8000065ef63dcb, 0x7738dddc2ca5caefd7f6270ca8e356659a5d6cccf98ba95330b2cd4b769a937273319538c58007a0e2c56a73000f413726e001a898a1016342a056b604dc002cca5d4d400084f1bc8abdf232f6cd10987966a9643b12e800, 0x1a9cba174000e58a727500000e30e8a76ab21cce2c7718bf4a2cbceeee71bacac4cb95dfafec4ebfe332d1dabacea54cc2cb352dda6a7f81b13a2738aed06d6dd9234a950c5c3430001e80a84e80018a0a815000316677, 0x479bb121eb3dabc2a92717ec338a27c601a4de73277ed29185ccba3591a2b163b5596ee31bacac5f9dddce265caefd81afe3168a90c1bf375352a71654eaa8a7d50ea305d0c22794dacc18eb542724a9a992a001a9cc2184, 0x509654b7f0da786ce9da51130cbcda30999333e132e535b9ab13e01632b8c760b69822600071b5ec489864cd6323c571898986260003141e23c40000306a0ff746e6dddb5d43065cb3ab3572387e737c976dae13c0c1f23b, 0xc24bad76e47594bc8a8e365aab2f16e375918bc4c23da766fcd98f1cef8eb134cc5feb971ce27602663344261e59aa590ec1300008f6d8d91cb29d5345ceb8f138f1001c6f22aed5d791d652f2c6cb5717e37d91cb32cd25, 0xb725d00011ed63ca331f2143b3736b6eb7e7d53620f1b97b2c79000d53a9752654b7263552535afa5c078800213c6f22f0d23db6379ec8e59b2f63c6c8efba32cebfead65533c4fd84445694f5c4381968af7c138897b5ea, 0x23db636472c37e67e9da399843da55a380019fe3e70428d3d4da000d91cb0e5f562e9ab0d68001e447b6c6b1e50fccba1684426b6e1836e964f360d93da74d6dcee72e80037dec4a41b4cd6800cc64b3a9ed6e97c822c754, 0xcd0976131b3cd5350766ac8f9494490b56823b0003191ad9aa130fb9292f882a3d00191484f1b5ef9197b63ac24bb575aca5e587569613c8e47b6c6c8e594ecd9a5d632358cc66a2b03ee5fc9420a660006681acc67092ff, 0xc7384b232f6c74bfd76aebc8eb29796365ab89b16a48c3ab4b0996fe1a47b6c6c8e598df13b016068e29d0ec1d800084e45e36bdf236125dabaf23aca5e58d96ae265ed8eb0ead2c278b48f6d8d91cb26619847246129a3d, 0x2dfc376472c397bcf63898a4e6b533c4f5a5884762d113000084f1bc8a99d69621c0d13f6111edb1b239646c8efba304e22bd584975aedc8eb29796365aab2f16e37490b22511b4c5f9df132e51ce3b076000213c6f22af7, 0x5a391b03af6bd584975aedc8eb29796365aab2cf8e2dc6e7c1242c89451f317e77c75899728e7c4f9a11c319a959a8540ad10cd45ab1984ac20ec55e854a6b400315196660006c8e5918af9ee89ba72ee623c9c226076000, 0x1e3b8078800cada9354ea51e2732bed835483c4006a9d5195f2b6a4ca9a9b52e6338474cb51e8a4aa2d4ff0b469b129adcb2e06515357d2d400084e45e366af78594d91cb392659a47b0a36477dd06b533c4f5a581b10af7, 0xcb196b55ead1e4a095b6b3df7b1078ce22d1480b8000cc670d0ef213fe3ca6e728249b7b6e96bb8f5735eecbdf5387680f200198ce1a1dd5fbaf720f22d43c759edee9772c976cbe075f479000cc7abf75ee42d45ae2c12e, 0xcfe3c4e10002e1adba6eeb1e32bc78800cc7b593b17343a708788f1001d2f6aeb33fe5cd0e994cc7abf75dcbd8de22a6703dcfd7ce10004ed98f63ecb2795f781eedde97facaed5d6db8b72523232478ca000d6db0ba6ec1, 0xe59b20761abb29beb78724ae33872ceac2b548e676c236d6e4d69c24cf13d69606c42bdd68e46c0f7ab092eb5db91d652f2c6cb55659f1c5b8dcf82c8c5f9df130449451f0e18ec000b972c8e7cd0c673508614f764e1800, 0xe379157be465ec2176c4cee3a47b162ed3fcbad654fb5e45631b2d55978b667e37490b20df1b191922a50e2f1359df1363a5ca39f1cccbcd057c6b0f699929ccf9d30000d8791cc00042722f1b8c57cf65ec78d91df74561, 0x3a6ca07600030a61daa1d300191484f1b8c57cf65ec78d91df740ece29b9776ef4ae33848812310a56ae62869bbb608f4cee59c76e6e59a4fb72dc9cc4cf13d69606c42bdd68e46c0f7a8e9e125a8b5976aebc5a3b000109, 0x89fb608f5cc5a533a92f24c0d887729b65eeb47236075ed7ab092ed5d6b2b23af24038d96aacbc5b3db1ba83590480ac157c5f3533b9bf36789b1d4cc5cb89f1ca5d5fcc04afb191ad32e7be6a84c3ee5b9ed2d2c7a5521b, 0x5aa7c565e2d99f4471b9f05906c4c3844c5f52e50c7ccee3944ce26c759a9862e584c43f1ce6894a3ece9800df5ba392d6126bc4b5672424000084e45e3718a36477dd17cf638ece27c5757723ae33853b6f7246214ad267, 0x3e15d03749e146917a72ab554cf051800b48c4c518a3001903232f6c8790576aec4028d000646c84bcd7b64bc88bc9008002139178de2cb29ab2edf12f266ad33c4f5a581b10af7c8d81d7b2eb524bb6d25e2594bc8a8e36, 0xb3bb67606de2f1bf17ba34c8f869690a3a59312a9151525446635e2b4861c87b0c63222b340a3000473202f6c879057961a5a4baf06e4c3576777a6d9e97b78bc6f0df4bcf29efc5ee8d323e36c5a6ccd8ccfa5e546739f1, 0xd6c5c13b0f1294464129ff2e7c850ec51df86af7d6f0b92650bc59dd89384d7edee97b036c97fd65b3f7edb3dce28cd852c989548a8a92a2333ef15a430e43d863191159a0128002399017b643c82bc979e53dfabaf261ab, 0x356b70f8e37088bd4a9ca18f98ad77a919a144af0da331243aa530b1c843c0071bc2628d82af0c563c40060dccc28c00109c8b8b17baf2c8d8d812ad504a0008e6405ed90f20af7468baf23e4c5e4bcf29ec120fb6ba6ec2, 0x357653565dbd7f48f6146c8efba1698f11c9a1f4468a1c800084f1bc8ab4cf82f6c8d653565dbe246acf8ad721e1131be2f9431f17a9535dea4668512bc368cc490ea94c2c720e40004278de455a67c17b646b29ab2edf12, 0x3e58dd7a3012a646668512c5cc1546e15aec970c4cea390769a3a4238cc498ef351c80038d909c8abdb232ee5df9288c80021f8ac87800e37ab2edf125d4a47141505e1442f0da3e6a6108730b21e003336281e20038de2c, 0x2a05c00071b213916364771e38b3742f65e191887ad8c6ebd08ce2e60a4732566bcd99bb3694a00199f3491c00042722f1be738b0d5d94d5976f5fd2310b58773eecdf51b23bee859409721e025ed918720f12a0bc087ad8, 0xc5a4670e51260a972bb14a001c6cf82d39db8ad829940004278de45c59653565dbd7f587761ab8d91dc7261fc878097b14a5f9918f82d3c765c1782f51478df43ad7d11a2872000e37ab2ede2b5d4a4571de1a9461272d74, 0x424d5f93b29ac358eacbb7afe91ec2d81c8eb0ee7dd9b2f5917fdd18b0e9a29e97ce790c51e9c39340ad2d0452b21825c3eb2812800e3642722c6c8efa1c51950c59650d5ee85ecbc32319429443d6c1f2c6fa117a153, 0xc05a10d7acacd64730a62e60c52800302c76b917362335e00340e832fe000a562e60b846bb25c2940038d909c8abdb232ee5df85abb25c2940038d9095ed91b565db1c98aaf02901c80038d909c8abdb232f42a6466890e4, 0xaec9711e800c8a2177d1ab5f98ed722e0c47dc7426242fe7c56ca5ba01624a90b6aeb284609d3001c6eca1f05a65c0b80005f8c09651940004278dc6c8ef7f321af6c8d650d5ee8d0e28d8395032843d6c1f21c852b4097f, 0x1463c724ad13e0b4d77cc7ae9438c214a0004278dc6c8ef7f321af65a5808ca63bc8c6aeca6acbb7afe91ec2dcfbb365ee82e043d6c0f135e5c000109e37650722f6c8c6ac879f23a6b28d7e842fe8f5752efc5c6bc00611, 0x5d0553330f13e0b4eba4cca1c610b8000213c6e36477bf990d7b646d61ba358cddb2918b7d07d241c8eb0935d5976f606bf357c488decbb0fb9f76793d648a7a5f39e43147a7178294b4b01194c77814b82f05eaba0aa666, 0xe7390d7b646b29ab2edf12357ba0b81945a6b60f90f1c62541722905de46685d765e86139ada262491cd78002139178daf6c8d650d5c6c8efba087e2b3e0ba977e315afa2b440a39da540ca000213c6e36477bf990f742f0, 0xd1443c12800e3642722af6c8cbb88ce302a47c6771520004278dc6c8ef7f230739c86bdb23594dd0b4b011afc76c09655c6cd6c1ca83002386530dad35b07cb175101c8bbd7dd7647a967061940004278de458d91defe460, 0x3280038d909c8abdb232d75b1a2887952001c6c84e45d61ba358cddb2918b7d07d241c8eb0935d5976f606bf357c488decbb0fbb3c9eb28d91dc12dfcc86bdb23460453d2f9c94ae43147a7194d0e28f44b072a58c56bad8, 0x390435814ea594bec86800e3642722af6c8d650d5e87d12548721945dcbbf0be16c56b30ca000e3642722e87d12bdb235613578a97a60fc38650f8d8016c3065099400042722f1b5ed91b152f4d158d7172cc3e4bab0c23d, 0xbb6217890e421a6bf08e1b5d4c0b176053e0b267690d001c6eca0e4d5976cd59af21f8acf82ea522c7676de14b26bc0071b5a6b30f962ec30ba91e9af001c6c84e455ed91b7d594356a4177919c578457a2cc3e568b02a3d, 0xe43147a710d5e05c2e30a3c77a1d812d2c0443400109e371b23bdfc8c1ce7a5e435ed58773eecdd06516960221a542e30a31e2c0964e0521a00084f1b5a4bdb235943564356c15221f8af441f05d53b486800e36bdaca6ac, 0x21c726759520004278daf6c8d1b23bee85e0bd4aa6661e3924f82d35df5d268d1330852800109e36097746b19ba6ae316b00fa483c9d94df5c8eb0935d5976f5fd23d85b038911bd9761f5946c8ef7f321c605ec8a7a594a, 0x5f2720ed60c68e964e331d1c800084e45e36bdb232f78c1ce6ca1ab3e0b4d8ee2b5d4a4676de1b461b92cf3521c7264490e00042722f1b5ed9197bc60e73652edefa357998518f15927c169e12c0b5d315aff523786d1a59, 0x628220870002139178deb0b29ac7565dbd81afc42f12ac3b9f766cb357aca36477dd0bdb232f78c08a7a5f39e43147a714a2a45408710f5b07c87273fc235d91eaccd025ff0f612c0b80b422f42a6bf08cacac5b3bd80a8d, 0x2a280667d1151e61ca535530ccbc9108a618094006a26284058b8ab15222045354114002ca1ab21d9a989c2644c8a186da53b0528001094699ac8c800c8bc6c84af7c8cb596a5dbc8f4414723421c616ef5a16268a087800, 0x4cc1f4006e81d9ac43ecdd35765012ee5ddbbd292025001c6c84e45dd03b358cdddf5650d587dd6118a36477241c8eb0ecbdd9b9c9ad87e25ab08dddbd7f7281290d1c990d7be465a87cd6b0f12a1882bb90f238a348caca, 0x2139178def0df5650d5c6c8efba35872cd901f79296a4cf13e302d25ef7f310e46c0eb470961f5d6b2b23af2c6cb54f8acbc418dcf82c80898be5147ccee70f130a9001bc37d594dd0a1888a41e59b203ecced582280067f, 0xc54718e3001a9cd90e40004278de458d91dcd80a3d0fa2078e8ab8d99b73ed9de06af742f7bf86c5792d5c8c8d29b4cfc90b51478c1c58cf1a129222ad8990939156000eb6f0b29188456e756572054920ac3c8c45000, 0xe47e4f8eeac10b5848dd189abb2f73eb22da6c2e56661463c6ba687d11a2b459f10892863e09915790e302f61c8b4d14f4bc8dc8628f4e5ae1ba4907e1eb9217a649520bbed153848e110000e31d9a371e8f5000c547a8ec, 0xe481fb2cec2a46110006c83561fadc87e001ac7781abe59c969a9ad36c1f8001ab04b3823108ad7fb0385edcd84113585f3d8fb2c54db90880038d909c8a0967008ad7fb0385ec2db9b64eb6f0b286ae3146c8efba09050f, 0x5ed84b0faeb59591d79636508b5565e20c6ea0d6462fcef8eb132ff5cb89f1cb030fd28a4548b1ce3973466a1ac3d8435192bf34cdf99f9561f8000750e8d543f00004b382311abb29bc0eb044d637cf63ecbe4d587966c8, 0x56842923221ba0454cedca6d91e715d5d6e6e6ec2d7f49c45000e47c76b0eedde96e6e6edccb349c450002139178dee89bbac68c15a10a47b6c46c8efcb3644cedca6d91e6ae4ed49533c4f8c0b497bdfcc4391b03ad1, 0x1320038d909c8abdf232d48d91defe62cc3eb29796365aabd8ad085dd08f245f15d5dc8d3b5cda4b33a5126789f81f0428436cb2d64637c5f9df1d6265feb9473e27c739a072b031ac2887b66a89934cafd19436232f3899, 0xc6cb557b07edd137758d182b42149191edb13823148a133c5372eedde87fa674a1b9bc8f8ee5991873133c4fc0f82165ad15918df17e77c758997fae51cf89f1ce681cac0c6b0f6cd52e2264cc2bf4667a21b1187b4f7578, 0x8c4094224ddd637ce8c6c7d9648ee607ee8499e27c60114b497bdfcc4391968e12c3ebaf102cac8eb557963604a003744dddb047b58d180fc22933c4f8c1a204ce8a4902280071bc8a4257be465a91b23bdfcc5987d652f2, 0x4906148f4a26502183f0005955b286a7a0fc003354959283e822000dd009483ed4d7bc14a3044a1fac03f70604a003744deab5c5359d5f0fc003746b1db047af9c37d67c6ac796ca4fe4d594ce08800084f1bc8b1b23bee8, 0x479c2636477dd13d776561b07ac3966c8d67b568c5f3ec299e27c60cc8b4b442f7bf988745646c0eb45642d5596bd96a612c6f87ca72cac5f3527de7737e6ccbae3ac4d3317fae5c4f8e52eb191ad9a8221fa27a5018e87e, 0xc4cb971cb015ed8e97fad2dabacf966b0479ba08f1cb491732504a213039eb066861a815023191ad9aa468fb2ad24e5c14027ec8d909ec14600088ed9b2a264006e8d93b2f765f39bdac4450002139178d82507dc0381703, 0x479c276d6e8ac360f586b3dab462f9ccb2a3d8627ac8c5f9df130a99bc4476cd951520036af2c23c922504a21cf9a186b096325db3531f10c2a400109c8bc6e36477bf8bdf232d4d11a2965e375a384b0faca5aab2317e77, 0x115586c1eb0d67462f9f614cf13f322d2d11a284cc60c42b566f2f7bf8b4564646c0f8496a2cbc3f8dd6562f2a39dc51e26152b9412800e3642722af7c8cbaf0fe478d91defe2ca5e58d96ae200fdab38902507dc0381703, 0x449acf7f16fe140c501f17e07d8627c601a4de7326948c2e65d1ac8d158b1daacb7718dd6562fceeee7132e5316efd1522b5fc8602e1ba04b53936aa2bb809400645213c6e36477dd00976d709e01c0b81a3c07c1fb896ac, 0xe2bc4a7207e001b576c6f0ab61940012add0096a6065db1bc088eed9bc094006e8d5809488eed99c8ef78025001abb56659dd0a1812ed5db137d21efe04a001436aed599649503507fba2924ce23d3881d6ec28c56ae44df, 0x6f39934a461732e8d68ac8d158b1daacb490ee31bc7e940b2b17e777738997fae51ceefdfe06c20031a2a534999540b2a6e8aea948291ab182280008a146228004e49ebb23920a3001c579359d9bc47845000223ae692ec8, 0x1140000192a04bb9f728650fc22ace80f15247b696ef0fc0000192a04bb97738650fc6d81aee805d6748f4e2ddfdf8970a9001ba095025dcbb9c3287e048228ad1465646d81a83f9c7b736473db2176ee697ad6713e300d2, 0x2ce0618ed453d246a76018001a872b81803000001e2c7718bddce3759589972bbf5fcc0f2c88aa47b076d107de5ab26653a2bf4493d5dc52b54addcd4a764606b000e1a4436d0a915600001ec120f3845480023d388d5a17, 0xcaacb2cee836c22a91ec1d8b72f8bd61db441f5603f53c70b7944f8c0349bce642b5a5230b99746b456468ac58ed565bb8c6eb2b17e777738997fae5c4e358df99f9a94ed1cd9e544a56a4dd9aa578cc4a7a2fb43aed511, 0x305d227c601a4de7326948c2e65d1ad1591a2b163b5596921dc6378fd1f16562fceeee7132e51ceeff13bfc0d840053886470bfaa4d9f6a34e9175b393a6300c0007162184300071629c538000060977287ed5db9c95035, 0x5958bf3bbb9c4cb9473e27471330b2cd404b54a6a8980fc001cb1ae04a0037412a04a6db73ee55641943f65911548f6e6c20300600000304bb9f741b65641f845590dcbab8950350cb96691ec1d8b72f8bd6115641f5603f, 0x2ea4f4a031d65061472800870c3c6b000e31b104c000006062ca03507fba360907db5b154f5cb407b61f9f17d974d407db9dcbab35723b2e88f2b0c4f8c0349bce64153a5230b99746b456468ac58ed565a487718de3f47c, 0x5b78f500008c1101d0510ec7880028d4d772ee7dcd49c886aed580ff745b92e958627c601a4de7326948c2e65d1ad1591a2b163b5596921dc6378fd2816562fceeee7132ff5ca39ddfbfc0d821a2a4cc2cb3506b457, 0x3c5ca81f03c0a21b10f00001c04009752f980f10d001abb5671f4433707d80089f18069379cc9a5230b99746b234562c76ab2ddc6375958bf3bbb9c4cb95dfe270d8fda500740ea24849b551f4003869106d03d4038f6, 0x7e3978bdcb09bbf8788f61f47ff94263aca3eee210d2d043fa59351ca00001935d8241e70935000482c792adbe4d400003036069e639101403382ba673c08c9500000c4648e12000006c0d3fb8560288e000008015e1119, 0xe2fd8627c601a4de7326948c2e65d1ad1591a2b163b5596fb5dc6378fd2816562fceeee7132ff5ca39ddfbfc84021a2a50d998500b28441ca0021c04408800001818b29ba29aee547651b73ee60fc0d693f1ae1a443576ac, 0xaefd9f6ca009a00032ee80460880e906726028060097cc418006aed581f80c59406bba293f1a1cbb576c4dfdfd163855b9e2e394000030fc0d693f1ae1a443576ac0316501fee8a6bb9b73ee547651872cdfab7bfa70f0a, 0x9bddfa93ed82f6ac901ccee31c163104d00000c0c03507fba03f09840749c7285601f4a812717dcdb9ee584d0cbbf8bd44f8c0349bce64d29185ccba3591a2b163b5596ee31bacac5f9dddce265caeff139061ec3e83650f, 0x1cb0822a0efa776ecd548299e5448300000621782f3bdd05ef84ec756518b796c623d4aa9d2511de00078098c9039400645130260003151de260000740ea24849b550fc00322af20ae0000c59406bba026911da7b0b776ed, 0x29400227e648c3a283f13f00000f771ffeac09f94718e57d539010d001b62ca03fdd0aca6773b10bd5a27c601a4de7326948c2e65d1ac8d158b1daacb8ccee31bacac5e15f3bbb9c4cbfd72bbfc4ec0c3f4a29151f473bfc, 0x29c00001ce1dfd7378c0130460880ebbe00a0f6290080260001fba3d85b4e526d8dd1cec42f5689e349bce64d2918568ac8732b4b4561276ab2ddc6375958bf3bbb9c4cbfd728e777eff180c54a69331289b9a76546ddcd5, 0x96e5a4a7000716f407e8fd00000c1fba38ccee0a72ca0af8d9dae20d85b4e526d2dfc5ea278d26f3a5165ad15918df17e777738997f8e77f831a2a5344a25429da2d45cd29a69992a00021c4bf2a0001cb14e29c0038de47, 0x92dd5009800e2bc8c13950001ba088eee9bc52a7af13db13381fba3d85b4e52466770b28a7057c6c395dae202a1d5a278d26f3a5165ac85a58df17e777738997fae51ceefdfe0fd6031529a4cc4a257e9dccb9ee0950a4a7, 0x96e4365ace921a0021c4b821a00026e590adb876a018b280ff74111d85bba6f6d820c4363013f0263e80980007ee8c0c04dcb3b5370911dddba2ca0569bc41b6c6d306b28a4594a9eb33b89ee702653b16399cc8540fff28, 0xc5f8dd656770aeee7130e55feb9473bbf7f831980c54a693308694a3da7b8a75d3a104693e9d220a5019734399668527c9d0ae00230e8ad285392bd98672864a700023ddfe9294e0013d19911728057e99d088f25e4a5000, 0x280c76cc40330a4693eb576505288000071686ca50000061372c8560274ab736e70caac81200fdc3b500c59407fba26f4f5e27b4b60efe2f513e300d26f39907d13fd29185d1ad1590e67454a294122d6961276ab2e333b8, 0x36d33a9a91129c0002b95a09b9642b013a55b9b738655640936a01807fba227c601a4de73213fd29185d1ad1590e67454a28f9849daacb7718bf1bacaceeee7132ff5ca39ddfbfc2010822a4cca745966a0d68ae5d48293d, 0x8fc47b32460732e8c6944fd29187452cbc6ede568e12770b21dae2fceeee5656265caefd81affb280d4db6e55644036e73de2a3ea505279ea39c46ed48a935669dbb2cb350a98008c3a2b4a25e058a20a9000db047b74100, 0xceeee5656265caefd81ee89a86feddcd32a85580073ddb9b608f4606f313d68ba3c24ee16566473234b4a461d14b2f1bac876b8bf3be265caefd80e27772bfd690faa689a9fe04420b2fa5ea402a80037403f0307fc9fed8, 0xc6eb21dae2fcef89972bbf602ee57f3035fec22332d2a0654e6711128d4d650d18db9cf47297b1f528073bfc2ac59669c543754dd294cb97c410a9800db00ff32460732e8c6944fd29187452cbc6ede568e12770b21dae2f, 0x4eb3527d9bf3325d4414d327ac74c2ded54aa9ec1d8642603c00003c2541cb38827f820800003c24112838822ce0021408210400001ee807e060ff93fdb11fa27e642a5a53bf91e8c0de568ba3c24ee1653991a5187452cb, 0x30a6fe69940234ca195b2e44ad5cc414a95c03c0000307f9923039974634a27e948c3a2965e376f2b47093b8590ed717e77772b2b132e577ec0d7f818b29ba088eec28c568078249c7b238adcd9bfb5f6c13feff284a9518, 0xa792f92002500000fc21eb2d82080000fdcdb9ee680f000060ffc4fd280ff3277f27fb608f460732e8c69461d14b2f1bb795a3849dc2c876b8bf3bbb959589972bbf606bfd3ea7cdd133888eec01e9d650dcd682d3a6a082, 0x6ae52807800e31c5f7403f0307fc9fed88fc47a3037989eb45d1e12770b2b323991a5a5230e8a5978dd643b5c5f9df132e577ec05dcb035feb4aca1b6dcaac8806dce7bc54410fa9413d47388d4eb150224d49a74d012905, 0x7e060ff93fdb11fb32460732e8c6944fd29187452cbc6ede568e12770b21dae2fceeee5656265caefd81aff4fb6501a80fe2fc6012cce2225193ad2a9a9cf78a9bff093ee69ee12eb2287388d0884f4a011a63a61601b28, 0xdb11f88f6648c0e65d18d289fa5230e8a5978ddbcad1c24ee1643b5c5f9dddcacac4cb95dfb036111981acce2225193ad35943350729bfb7734caa17be1280e3108d00000f6c11e06bc5f8c025f09cf769d3504a00001ee8, 0x5caefd80bb9606bfd696e8a54158db6e6564196adbed8fd1f073bfc841152699650885008d4cb65c684e04aa2a4003647159be0940015adb2538a9ec801e03c000183fe03f2ceae04a237736e7dcb58407800dd00fc0c13f, 0x31e6db85535de7389f6c7e8f839c538866a254dafb427d6a9518a2bb5e03c0038b33054c00659dd01344504d0000b407c4fd291841fe64d149f4ad146dd84476cd948c0de568ba3c24ee1653991a4b2f1bac876b8bf3be26, 0x2a4d0835da8460d242e2a5bf0170004e2cb28c515da897a268a900005a51888ed9b285b1bcc4f07f991644608c3a29da8d2d28b2d68ba3c24e65dc62fcef89965637dd09f13e80f04a54b2ceae9bfbfa6eedae13c0c26efb, 0x15822dab88b001ba2ca02d04a03ca3111db25b23003fcc8e65d18d289fa5230e8a5978ddbcad1c24ee1652c876b8bf3be265caeff2ceae9bfbfa6eedae13c0c26efb31e6db85535de7389f6c7e8f839dfe42014e219a8953, 0x590ed717e77772b2b132e577ec0d7fee804a1704cd2a0ad660db6e6564196adbed8fd1f073bfc84031a2a4d32cb3506b0442ea4f482b1da5700cc2a744dc29ccc85c000f40458a7000c559a3536339a8ebb52d94331b035d, 0x8c3a2965e376f2b47093b8590ed717e77772b2b132e577ec0d7f9b6dcdb95595d33683e92b0e77f9152699659a83582217527ac746300001e0b4ad146dd84476cd9407f9923039974634a27e948c3a2965e376f2b47093b8, 0xc6ede568e12770b21dae2fceeee5656265caefd81e276111986354694267c72cd32cb350ab5bb2f7c27639aa9150de9b0e7481082528c6001b641685c29dc57646dcdd1b601f93f8fc4780795ab299923039974634a27e94, 0xdb9cf4636591adbed01d938f9c5c7d0e77f86d846ca11ca55a491659a667cdd5219974dc8200f001dfa9397b407c62310d600000f6c82d0b853b9eee8db00fc9fc7e23c03cad14622365332460732e8c6944fd29187452cb, 0x27a502a931d997dcd4aa56806614df32d234792e908d0010e18605c000568a3111db25b23037989eb441fba3c24ee3322c88c3a29dae2f1a5a5165b99ceeee71bacac4cb95dfafe606c22336e805a03c2e11edb04fca747e, 0x1ceff22a4cc2ca170aa5bb01e0000180fe3be4f9195a28d650b646007f991ccba31a513f4a461d14b2f1bb795a3849dc2ca590ed717e77c4cb95dfbb95ffba32ceac0ffb609fc8c8f839dfe4208a9330b285c9f6112dd975, 0x28129d914d02d2110005942d8de627ad107f181d1e1277199164461d14ed7178d2d28b2dcce77772bff132cac6ec22336e8db2447761462b403f96723e79e4f8e88d13373671edce7bc4812ee6efdb609fca19143ea460e5, 0x954110007230ffb6168e127718bf3bc8cc6eb2b132e577f1f073c20772bff4a3fc8a933180ad28ccc223e8e521a4797f0a9a681108c180b7735446c7f9266f8a04cb088001cb15811a0034a3fcc6eb442e4fb0896ecba93d, 0xdcdb9f72d6118c0039180fb29181bcc4f5a20fdd1e12770b2b323991a5a5230e8a5978dd643b5c5f9df132e577ec05dcafe5fec22332d2dd01fe7aed827fc0f72f148fb2323e0e51ceff21045421b3302215f9a13d0df169, 0xd6e4100062620b1f1fb105000b2b132e577eee74a2d27f81b22a1059984348280010aefd809b137d3566595128124c8680010ab2a679519ab6ec2e18020a414003106124588280089f1873268a27efb75b904001cf391f2c, 0xad3d66f702daf37486800db1b5774712e7615a6f6eedae0926eebfe0560eae45821a0037a0560ac000078d289fa523083fcc9a2965c60732e8f1bb795a3849dc2ca590ed717e77c4cb9713bb95ffba0220c62084176aed8, 0x772bfdfe454d7e5b181b08aaa3bc35dbbaa4400002cbc6ec0f743fc300170361189a7c1477ccc1de0008c52ba814e895a319c48aea8b2f97a5b04e27db2c460003d0144288004a72356ec9e8008712ac8d000dd1b6086825, 0x916fda100e57f915269d3a27a400d0ccb2be45c54d3320000007d94dd041086ccedca0ff734de27f22c8f0a3e2a4023037989eb45d1e1277199164461d14ed7178d2d28b2dcce77c4d8dd652e5c4fc0a453f6144efe51420, 0xb76468779a11de0027b4832ec460000852cc502499170016500790421a0ff32460732e8c6944fd29187452cbc6ede568e12770b21dae2fceeee5656265caefd81e275fec22336e899db9b728a39bdc0b89f1523c4fe454a2, 0xac3bdfb47c27f37b736eedaf4d66ece2efc3bc00104201c482b085b2803c86c606f313d6883f747849dc2cacc8e64696948c3a2965e37590ed717e77c4cb95dfb01772bf97fb085a5ba1fe06c8a93308bccb9ee460a8cd5, 0xe0a0fa93ce2221c379eed3e3440018efedaf43f6c0fa1ec014031f488c020778000460880ebbe8760108000001f650b60d289fa523083fcc9a2965c60732e8f1bb795a3849dc2ca590ed717e77c4cb9713ee820843480712, 0x705e2300c230000c7efb2de08c1101df145788b800007becb797be13b1eaf90600003eca16cdd03bcbdf09f26ac8824dd21a478834cee243bc006c7f265ec83ed4e0bc2a676b3db1c308200000603cb603fdd03bc83ed4]
private def sub_c_0_6 : List Nat := [0xd14b2dbcad1747849ccbb8590ed717e777738dd656265caeff13906e0a5b370dcbde6fb63e3f60d8ff23eeda61119a9aca2da63948d0f500e4a95092b0384f40000170a4ac00702dc3b6aca16c00a018fa1182bc0748d000, 0x732e8f1bb795a3849dc2ca590ed717e77c4cb9713bbf7720c770f02b97bcdf6c7c7ec1b08b93d23d3888d09f1ea01c05f8178e07c8d00000765077f1ddd06d80798f99dc482b085df65bc18f0222f1806944fd291841fe64, 0x23c4fc7d5359452823eed31ca39dfe1400460880ebde00e020048c58900147280027a3d403aa1038068959400000140311827a000018ef20dc77741b601e63e677120ac21782efb2df650b60d289fa523083fcc9a2965c60, 0x1f549f9ef1a1e279c7b00400a7a9e301e0880038e98f99c3bc0000fb285b1bcc4f07f991644608c3a29da8d2d28b2d68ba3c24e65dc62fcef8996563761119b740efe3a5bf7d98f36d33b8973b10a1588311ad83bfb6bcde, 0x31aff6c90d9bdaf76bdc7088003786d8dabba32ceae48737f7f04400000f7459401e397566ae477bd381ee51de1136c07f04a4b82697b01e0037400f1cbab2ca23bdca3bf8a6edde9abb2c96c07f33b967930881fc45107, 0xdd0397960fa06b76f77eee9bb677bf4e21ca00382f12d58113746bfd81b677a4dedaf3776d77ea873887d000e0bc4b560440314975fec09c40e86b0e5001b576c6f0089ab382eb721a0b422000de1b636aee804a1135b856, 0x1a513f4a46107f993452cb8c0e65d1e376f2b47093b8594b21dae2fcef89972e27772bff746ace25cef828e523d64692a48f2631882eec1323e80000310bc17896ac089ba0729abdf5c03790a9ddf50f5f8e5001c17896ac, 0x5a3181d1e12732ee1643b5c5f9df5f8a2a94288006eeddb390a0000dd82649f8009c46ac1d105031aff600d625c000226e820fb50a311a03133b602b2a4f48e7111a001b5083f9320b48c8d00035647b9187f20a00007844, 0x3e078143ad78a02caa0003f64ac140212a4000078441a513f4a46107f993452cb8c0e65d1e376f2b47093b8594b21dae2fcef89972e2777eee57fee88f91f5fb0a27f81b22a14e00003c220d289fa523083fcc9a2965b79, 0xd7fb006b1560003e8078441a513f4a46107f993452cb8c0e65d1e376f2b47093b8594b21dae2fcef89972e2777eee774525e59c8f9e79318d6475993f281674806bfd81bd291cf5157be89e9e73f8538668d92a41b1fb27e, 0x772bfc668d909270dfb4910d9150510490007f13f01f03ce4dd681c09257c2480000257caf80021257caf800d44e18af800d49aa42484900000c03808012f94ac0001f403c97154db9b239ef152ac060630a6222500aa000, 0x931f23f1c30920000180f031b647d11a2a9ba37a23bdf44bb2c84499caca91ec5d5db9a726c8d84400ac6e7d542afc2717b724f77f0d289fa523083fcc9a2965c60732e8f1bb795a3849dc2ca590ed717e77c4cb9713bbf, 0x4911f23f2a17ed0800e3fc14457cfd92b0d40303d46309200000c3871057c0000170e2880000f031b677a0fa234553576e808933b734e4dfcac9bcc4f07f991644608c3a29da8d2d28b2d68ba3c24e65dc62fcef89965637, 0x603c7d11a2a9abb5565925c1123037989eb441fba3c24ee16566473234b4a461d14b2f1bac876b8bf3be265caefd80e27772bfd696e8031b677a4ce477b9b73ab2df539291efed902af616c5201e109ef17b72560fe049, 0x597181ccba3c6ede568e12770b29643b5c5f9df132e5c4eefddcee81f446897154cb3aab57049e59cf3c98c6a47b7055ec2d8b49078f84db3bd0a713dd968ec668d9b73be8f39fc2a41b1fb27e03e078143ad78a02c24800, 0x5959dddce265caeff1380f0881278e96fdf66d883018d7fb036cef499dab38973be0a2169282e23d38b5c83a9bdb5f7bf0222e4f4ac09f0d4f113f00b7ec3d43600f00007c0f3d30d40000180f08834a27e948c20ff3268a, 0x40749c17000df3c378652705a0000180fdd1ab38973b10a0b42b02eeac4366f6e6dddb5e9a824de5388cbec0efd4b81f8240005a0bc18a38a0fc0000307fba227c601a4de7326948c2b45d1b99d14b23092cb76aee31be2f, 0x1fb67760183fe1a8cf1782d062826934b1bc7c36000cb20ba908560d40007df4c0ac00007ee836c0fc77ed9222060ffd46a439675771f443d30174dc09200001ec8e594b8cbf4de3e887a6535dabb60c782d9b448c886f8, 0x100801000000c9e720abfb86e596c247af26d0a20000900786c145b646952a0d800374712031653647159be7fcbd72825974cb46e6a8c34800024dd133b7810d1440002480fdd19675706c99db637819d9be0b836000, 0x147c57931509bc47b940573f20400006cdcbb9b738655640902480fdd1b64ad03503034aca1ff27e09fabd98e2fc60bd55832fc7fa6efee966285116be1a0407d007010025cd91c0200006cb9172607c7d00003a069c70d9, 0xae558098d2020000120490d9b9559010cb3aa82bed909bb739e8d602000001eae01fba11defae000639cce19d9c864b05700000f9cf26de1be8d5d94d83bfb94930e41566abf18030000366e5dcdb9c3282409203f74010, 0x713d4fff28de94866e2210480000873ce47cb007ee8e51ca49201300003c08107da9c178f14607c1248d16c02749c8870de340c77f6d7e5342008000021c142491a2d851b742b220804c0000f04812408111da7b0b5ceed, 0xb8a15c00013021c8f9600f9b815f9c05700009007810379c779e723e594226e6d74428763103e09a15c00049063c88268000064f05155fe70124006f9e1b4801f00001e040de0c6e3be4f9e723e59ba382f1e07c1648d140, 0xb336b86f78e25cf08f5912d9b601203d27a08c360000ae1644282401e040de0c6e3be4f740d9722e480f024001c4b56010e79cb007dc5b1dd3032800e25ab00873c01fc7f90f20b1c16400010e79cb0078130afc87902b6, 0xddd48469000a4551b646e6ba634800003db5b050e8a32780f854d5fdf028c0021ddb5cdf916aa153483868a300003c2beac020197a5eb7e505ac9e059e587d76b86c00e02004c687c607c3600000603c2beac021adf94085, 0xb2090ffa1d0883948f728b2253fa582400015c42f12d5803c081bce3be4f9e065e964f0b5eb723db63945912d9650362211460f8690d6d7e7d01202400000f960070100263401f046fedcf01a00b1246b0001a5cb2e9ee6, 0x4800001db3188872b881300003f5a01000003c0872ce47cf0126d906a04f2ceac56c3c807800049b641aeec22203c081bc18dc779e099e7bc48530440267fc9a0d244204c0071fe4348022000021c779e72c01e15f56712, 0xc9804ed78357f02f02b98e39a5c6b8e5f68331534a687dfc759252c265d0642db511c0d4003301006063d4c50ddc76bfd2c45815c000039c2214881a9a59c76629b7302090b883500000c5d9a99c3be2afec7ae7de45c480, 0x36069c886c00148f6e0590460880ebbe8e60100281b79b12c0406500000c8c00b00af95fc808036069c885900000f7d6b4031c0270ef8abfc5f9c93caafd32ca6c7357bc088123b185ce91edcb66217937219d85e36ee4d, 0xb66af3266f5e42214bc6dde500d687f2c98a6b276171e4898739990883721f5880ed7869549dd68423c360590460880ebbe008015e6c47010200000031773877c55fd8fde4124801719e2ebe7a5288573e880000024032a8, 0xb66af3266f5dba5e390885e500d687f2c0ca1b2629ac9d85c4c8080aa46dc1276bc34264400000dc23e7834627221c4c800007ad37d018e013877c55f279ce78bd94d8e6af7811024755fa658c2e748f6e7261895e6b8e4d, 0xe724f2ab97822048fa658ce43650d5885e2fca0b9835a1fcb03286cc99c9a764c52e348f6e0c4ae22019876b0dd5fc40000007ad37d018e013877c55f279ce78bd94d8e6af7811024755fa658c2e748f6e7261895e6b8e4d, 0xe59314b89ac0ca0240306c1016be961b714ccc2bd06e06a00001f2c9c3be2af885176090370a6ed620d0101f042318060238c6298000016ec318000bbd8f3c098c801719d80b0a600000f786fae01ad00c4e1dbbbe2afec7, 0x22048eaf93caafd32c67219d85cf94178dbb93726195569316d7d79e58638b09c4a1f001435e33aa19400003df5c035a0189c221793739df044091d5f27955fa658ce433b0b9f282f1c5f63eddde06aeca261ce79301ad0f, 0xd86dc3757a10000001f2c66155c2c80900c1b03757f1068080f8217be34800003d69be80c700abe4f39ce4dc987137aabcaf2d255a8a600000f806fa3029a2f1d713aa7114308000000c1aefae01ad00c4e110bc9b9cef8, 0xc98cc0405af0af19287961ae3dac3d97daff27037057001c6c3d87b00000c32b3006b6537d6b4031c0270ef8abfb1cd5ef022048c9e739aafd32c6173a47b7042f26e433b394178e2fb7726080a1fcb2629ac14c4002c8d2, 0x31ce793700df5937264e1247b7488085df157c9e5572f1ca3a658ce433b01a8650ae638b8d71af33155af2ca1e9a134b5906a0000186506bbeb806b403138442f26e73be088123abe4f2abf4cb19c86767282f1c5f6ee4d, 0xce79349bab06431395708000000eca6fad68063807069c3be2afec7357bc088123279ce6abf4cb185ce91edce43ca38b835e4c64326db3afa310099085795e6f81a9177202428573ded0847865000faceebe80ae00001eb4, 0x68423e3c07b13978c53000007ad37d018e01c1a70ef8abe4f39ce4c5695e4cad94d8e6af7811024755fa658c2e748f6e178e2fc98c864dcf8a1a9771daa5a7da83420e071ec00a600000f7d6b4031c03834e1df157c1aa61, 0xe0d3877c55f55f9d860195b29b1cd5ef022048c9e739aafd32c6173a47b70bc190cf94ba50a2c0d234800003b29beb5a018e01c1a70ef8abfb1cd5ef022048c9e739aafd32c6173a47b7390978e2e0d4c864d14c4215e5b6, 0xde04409193ce7355fa658c2e748f6e7212f1c5c42edd06bc98c864dc981949b19556830157b70af22005317dbc63495e441b6cd084786c0b208c1101d0500a472bd886616869000002de87280000698739e4cdf5ad00c700, 0x420800e3de1ca0001182203a0a5ef0f200000eca6fad68063807069c3be2afec7357bc088123279ce6abf4cb185ce91edce2fc98c864d3decc4380e500000e70b1d04856c120000076537d6b4031c03834e1df157f639ab, 0xe7355fa658c2e748f6e717e4c643269ef0e023da80fa00000f5a739df4063807069c3be2aff17279c9b262b4afb55fa6594d8e6af78110247630b9d23db96cc5d9a9e51b741ae4dac4586400e50af7c0c08f20b20240306d, 0x79337d700d68063834e1df157c9e739aafd30880d2b5ead39471706a090d49781772729671d1cb5c5345f0e4d5f442eddde0643268573bb238a6a589a45c87d8000076537d6b4031c03834e1df157f639abde04409193c, 0xed78684c89900000eca6fad68063807069c3be2afec7357bc088123279ce6abf4cb185ce91edce505e38bedd06bc9b260d2b5e6a55a0bb0494b2d9d7d939c7472d714d17c07d0571f63c82c80900c9f80f81e036f7469000, 0x22048eabf4cb185ce91edc2f0640e267c50d4ba509d5e3a1a6a922c1ca000018d2b29beb5a018e01c1a70ef8abfb1cd5ef022048c9e739aafd32c6173a47b7390f1710a0d793190c9b932d98c4211bd55e571af22ec12485, 0xe2fb741af263219372609926c6555a2af6e03969ad79578200535b66845f447de30d87642c823044075ef0070110220201b0b512c4000000698739e4cdf5ad00c700e0d3877c55f55f9d89e7395695e460195b29b1cd5ef0, 0x29958a78571ed6090000bb353cb38bec79002e02be76cf19e90af31106264048060da808108990001641182203b1d04c80000634b96594df5ad00c700e0d3877c55fd8e6af781102464f39cd57e99630b9d23db9c8794178, 0x188194846f5af397c5dbef90b2387d0b8ced42c370990ca00001d94df5ad00c700e0d3877c55fd8e6af781102464f39cd57e99630b9d23db9c84bc71710bb741af264c39cf260d21016bcd4ab4176092d9d7d9381b87d099, 0x56830157d79ced42d4d5ec14c4dd5844e55cc7a7887093d220844781e01eef183913568032800006092ca6fad68063807069c3be2afec7357bc088123279ce6abf4cb185ce91edce43ca38b885dba0d793261ce7932d9d7d, 0x12fe80dbb4896014120000b202403080722070634100142980001f03c06dee88000000c12594df5ad00c700e0d3877c55fd8e6af781102464f39cd57e99630b9d23db9c879417810bb741af264c39ccc864dc981949b195, 0x14010063fa73a06c690000b208c0e828052f0e15005036e4432800007ad37d700031c1a70ef822048eaf93ce7355fa658c2e7ca0bc717d8fb77936f0b2993012065b5e6a55a0bba595f78e98e2e22981182203af7803808, 0xc996cebe8c40264237aabcae35e5a0b491792164708e1736d6d895b1ca776f85c8ed79d40980041bdd7bb07011f760728000073877c55fd8f48f6e71710a4436e9230b21941181de5834a153cd03601c0439d89601432800, 0xd68063834e106a0937c55f279ce6abb300dd5e8ad910247d32c6173e5165130e73c9a4dd583211caab87d800006092ca6fad68063807069c3be2afec7357bc088123279ce6abf4cb185ce91edce43ca38b835e4c98739e4d, 0xc980240306c1f6a6b3cdecaa4d078e88ee496d6d88a436e80840535042421ca0fb00000c09824b29beb5a018e01c1a70ef8abfb1cd5ef022048c9e739aafd32c6173a47b738b9901f6cf0e3db668423c7d8000079337d700, 0xc9a04c7dd71af24bd5a90d6b21b90f111b6bdac0980043c5f43db490daaf0108200390ec141110001c0d35b621a00001824b29beb5a018e01c1a70ef8abfb1cd5ef022048c9e739aafd32c6173a47b7390978e2e2176e835, 0xac45847d3301781babd57f2b6c84898fb3248b29832a11e4440052c0dbc741081c7263ec00003de1c035a018e0dbea70edddf157f63f3927955cbc110247d32c6721b286af937282e61943600601209291edce2e2141a990, 0x46c46800118a586b1165352340038e9b7a5c460005b668423c8b800007beb806b4031c1a70ef8abe4f39cd57e9844009dafde1b776397824763390d94357c9b941730ca1b00300904948f6e71710a0d4c864dc996cebe98e, 0x13800001b4e6b20e43e5e32480032287c0f800001990df5ad00c700e0d3877c55fe2e4f39cd57e9844091d8cb29b1cd5ef02e748f6e6dd2f1c87937280ca1b326813b5e4455a91704898739e4c661190372aeaf55fc7291a, 0xaaecc03707b2fb5eabfd2c36fdaf8e8a61e444400003df5c035a018e0d3877c55f279ce6abf4c22004ed7d94357bc393728247630b986500c0241217810bb741ae4d2224bd5a91a5343ec4e09c00000c9207bbc60e44e35f, 0xe72063834e1247b74886f8abfb1f8b93caae5e3a6024b19c86ca1abe505cc3286c026272b8911b5e01804d23db96cebe9cd1f45c5a08bc11d6d45322ce482037fb9103a0720846f0162980052ce3a2984001d72229800003, 0xe01c9b9c818e0d3841a923dba44042ef8abfb1f8b93caae5e39474cb19c84b9d23db80903280900c1b009daf1395c45312f56a45c7d0fb3585f5ac8702fd8691653599044c098000f61f1ac8fa00000f266fade1c03936b4, 0x2e613395f1823400007e4d2220000799014c00001810e7087510968d55caa906c12dfbec2689c00004001a1d4425a36e73de541940000fc980d400024ce60900000f4c20900000f02606000003321937266b4b286af7d6f0, 0x2800008c9ea0364fc00003027ad2971682f0628ce99e38b4d48f4e2dc085c1d11aa4e48f7ccda257c878c58e25c00001924aae4ac00003279c80c50a2d83bfb94cda26848c88085b273732c973e4748892000006628bc168, 0xe1a0c77f71d0ca884b46aed584b8791581004d49f94028cebc1080c774f11ba94e29a02de44105347f4a796eb9d34a6406b16234da160049653c001ac2fb3158e94c29e00262d2e210538002a86ca010a30002d0e4013eac, 0xb864f39074b20c63f8e89c157c34884e20cbce110968d5d9649a93f28055010823210ebde400c2ac0008c940042e34aa0008bc0a4a90000300400783500629888e5920c27055ce231f48f6feaa43bbeee193ce41d2c88738, 0xd6e09cad0000300408880306a03f5521ddf770c9e720e9627088738e1a0c77f10631fc7455ce20ca884b46aed59964a79ac2a44d49f95628055078db903e084a614d75e6549780cbff61de749a29e0000c010007aa90eefb, 0x44076063bc0c7589e54d53585a40000323208cdebaf784030b380000757cbdefed83cef9e5229c657cb291972008cdebaf784030b300000757f7f0088bc30a250052ca0000d81a238024033cc0140a1d48232be0008f4e3, 0x358a6aa37322b6496cb970000470b5b902da0000f8210471d4b5800007c4a71d5fd82024b291c2d400001eb42784939c55fd826290ef29e545ef7f720e9604f2616c24659aae11e289c48af96523259c14390785c7405bc9, 0xeed86ba323f0cd0d4dbcc523a536e650a058837ba97600000f8eeb4e53bfb9018a02698739e4ca113d66298eef8604dbf32b9d73c8f97400000cbd81f4fc0876eeb4d83ca795520e3b48b890134c39cf266f53893d484394, 0x7226fa1b672985e40000312a2bf5a6c1315ca795520e3b48a7193ce9604f26e4c2ec2c469d6223a530a6dccec96e06702c9432ed921b7187d012f0162ec00001823d69b04c5729e554838ed22e25bfb90261ce664326e4c, 0x98b487990952b649650dcfb2e1d11f8692ec00001813d69d2cc513cd83ca795520e3b48a71920da85ef8972072007d3f0212da1b057efe9bf937263942e85d8a614dba7518d218136f73ae79792ec00000c3aca31c339e4c, 0x150000438c88062a0438007a02a054000d942a1a90a80010a0640c800000c09d089ebdf0eadce2f400001813d69d2cc513cd83ca795520e3b48a71920da85ef8972072007d3f16ddba1b057efe9be98739990c985d8d629a, 0x5345f79915b24b73c5400000625410eb4e5208e2ced4dfc04d30e73c9b930a614de657b0541b79426003c1841a633a270a8001ad394efe4c39ccc8746a1513816184001425d906630000130e73c9965d44e7602c199d9087, 0x7b5009eb4e9662b9013cd834838ef29e5548a71f122405b4bdedd0d82bf7f64c72007c108232e05d80645915174ea317cef89a1ca4f5300530540000060875a7290471676a17b03e9fb7f013dbb37d30e73c985e854394, 0xc9b930ba562298536c19951814865091db985d99250a0f034c6744e2e80036082c34c1e6dc20d163dd7bb17600000c09eb4e966289e12443bce2afec1e53cab6a169a41c76914e32d4480bdf202cdb745401b034e4454000, 0xd69d2cc513c2488779c55fd83ca795169a41c76914e32d44838917be4098739e4c550e405781f04259cb827edba5d1ca1ac53531690f3226c56c92d83b9e754bedcc2e0000018af027bfb5a74bab9ca49e72031498739990, 0xa0060000633d145f0003ef28242b2fd6d2f40000198fdb135681a9a3445f6b6974000e40b397000000f6a6b42784939c55fd826290ef29e545ef7f74b0265a69071da4538f8916a2402a0b801b03457dc8edd15000001813, 0xc35ad09e738abfbf809838e760a00d4df2465b3a5eb7da9ca4bdec1e4062b26e4ca113143b9ac303354bd31d31d10c05d0908f1b6309802f8e0ca12bc782868310620006430d6fed69ce326c610c25f0a10dda3cf0532848, 0x9c65a89017ba4048f6a7202e006dca82340430c1127e2d9274311800c400001eb42784939c55fdfc04c1c73b051d2cc521dd824836a17b0369f80d4dfe53c8326108ac45333e590ad70304aa2f706604c050930000001990, 0xe7157f6098a43bca79517bdfdc83a58134c39cf6a0a8db063c1c6b7a41cee911239c65a89016d2e006d3f395046808619740c42bfa0676cf1cc73d21515000001eb42784939c55fdfc04c1c73be97b04c521de53cab5bd22, 0xced9e398e7a42a5a400003d684f092738abfb04bdf4b31487794f2a2b4208a80a8353b537f720026987399232d3b60c7838d6f3579dab7a445a8901700364713f3950c408c57a02e819db3c731cf485431000007ad09e124, 0xabfca4bda1de4062809a61ce6e40b801f043b753f394e644c4b480000604f5a74b3144f09221de7157f6095ae525429116a241c48bdf204c39cd5b966dba5a40d81a722598001a92f7bf95439015e07c10a7e7284c684878, 0xb305a40073d9c56e6c19c42cc00001d5fdfd17a340a800000f5a13c249ce2aff292f7bfb60a1d315d2c09e4ce54568416d42a02a15a062a41c74c7d22e245a890166b06638b481b03457dc8edd0c4000019a9d684f092738, 0xe79adfc4ed8dbe2a09016632a6000d81a72261000003dbe5b35a74bd6fb638ef3ce525ef9018ac98aa1c702203aa85c91695348b3b616db9c600006df2d9ad394f4b02698739990c99868588ce843ad4b68009ab5088411d, 0xf5a7200274227a987ef9738c3800007ad39018a027932844f598a604c71b763b73c8f98700000eafefe00e02004c5e7ca0880e8f1818710c300000618b9e9109c5ad09e124e7157cbdec143a62ba5813c999676a027, 0x3144f09221de7157f608629c5cf6916ac30c4837f17b3087af6fcdfdb05b088729e419315439015e07c1082375eee9c700c784f31ba80b7fe61c84053b734b8ca85300000c10823774ebc8414c231411dd8780a61980b053, 0x5002de1053001c776fefed69c80c501371c6001181de0a0a1d341d01660000003d684f092738abe5ef608629c4610f5edfe7a4437f21d315d2c09d22d5937f6c18624014c0d81a726f301180a018e782980000604f5a74b, 0xc98654d65839abdf2b150815000001f203fe5cd0eebc9b4188006b424814f571500a600001862e7a442716b42784939c55f2f7bfb60a1de4062ba5813c98610f5edf0a7cf38e8a8ab8598906d832a4a9c7180046077563a6, 0x5345f7b65832c31c79b5826545f8c3800007be38c6b4e4062ba5813c9b93084562298536c18c057b9f2508afa0821d0f18438e6998f184001ad0c564ccf8af49e74b2d963f26b46514a7305f6519d6e0c2000d6804eae728, 0xdb9b239ef12ab94836c7282d936ac7f38da861e709892f661c001202e057cc480000602404007df1c637deb4279c80c574b027937264afdb9b239ef1223957014d20db1ca00f8210465b1f1c59b1e5ef6a0a898b530c24d5, 0x7ad3a5f20df7c637c72c8d00875bf2801008e2cf9323c5b2c8f12151b60c5013321930c5d83ec63015ee7ca4328457984a109a28245a2821183498c001df2b150831600001eb40a7be031718df64f39018ae9604e57ce3, 0x124f00feb7e5136b9c3e3d820160aed404204dfd81a8b3e4c8f0628925b2c8f12151b60c5190c986326aa9a4585f58e994180af7b63f5a111e81a21c0d32841a0002faa6809e4db06cf8b0f7c66d420d317e8e2ca8ca000, 0x4208dfdbe373c06b6080400b16624c152d9b52c8f120682a26aa9a329db2844f5ef80d0006b4e97c837df18df05b2c8f1215062809e4c3173d6c1f6330948454000007ad3a5f200a7bef8c6f830fcb0038088d008dcf004, 0x6847a70ec1241e4f96718df7930b38a8e25644b65202cc654c0184000e380e822027930143bc78402e061c4ac4f2a6a9ac15000001eb40a7be39074b30fadf944dae71b608f793e5818b8c6fb27804f260070100263401f, 0x30841f6a70524163f6f92a71c08c0e82874cf080583400000c1a6b40a7be39074b30fadf944dae71b608f793e5818b8c13c31404e70ec12406109515fdbfc4ac898400000c09eb4e966289e053df018b90187d6fca26d738, 0x388f0a0600b30e00001e4c32bad09e720315d2c09990c9b31697108deaaf26229aed8dc281887e51ca75e346de356a8c59b0d67676d76d9f261000003d6814f7c062df64f39018ae9604cc3f2cf27adc8f6d8e5136b9c034, 0x27ad39673cb8a0bf944dfd6fb7829800d6862829ef80c40d357715e474881a000007ad029ef80c5c637d93ce4062ba5813069967556aca4138b9e966309cb3c9d5cdb1ca26d7381ac61c9a834000465c702304407478828, 0xe45b51d4eb49c3ca77f5c5e31cecbdec1c9b930e218e2c3634c65e8263de67fbab0aa154000139be63043a1e4bd98a7c6617df980c600032186b6c64c66c0b16d2896f9754c600030807c11b95308001c982803af24c2000, 0x1f20a1b2dc3d839342acf5210530a6d8d328662450781a61531ece65386e0e3b2a0a8000348743300036c6d43219328f054512df2ea994001930db990c35b61c98134c39cf26e765b41a42a48a73434cdc63d0a800001834, 0x24044088008500440880062a0440880062804408800716f4009012000c5409012000c500901200000f26034e45b5270efe2f7ad394dc5e77c62ab96804fcf4b813b02737f6c1847ac02dc981d752200db99532080861e1a, 0x45e04800003d680d3916d49c3ca77f5c5e3155cb401103e08cdeba9784028088000060d3916d49c3bf809eb4e537179df18aae5a0b813b9bfb63263d6404e4c1400b03a071b28f5752200d60540da2eaf407391404408800, 0xe2e5ef6095fdb137c9df292e8068b6718aaf937260548195ac059818da5ea84b1d8c211cbe142349479e0de80f26082450053864d952cac9eaf206ab8480ed6dd04700000f2618eac462e845e8303de42a00098b51884095, 0xd9012000003027ad394729ab53875e84700000c1a7220279335a6d49c3b077f17be537179df17e3155ee196804e5a89001103657d3f6d831f37dca93b046089010281865d00919508e0480000332186969013d693877f73b, 0x24a8ff30346cc269ba4f360a80004c07370626000003069c88096b30625ef60ed5d69ca6e196ca4755cb46feb8bc5f9d965232044088000060d39101208e1238bf180ab57c09000007b077f58fb8a5b38c5c30aa002e2d8e, 0xa062604e98c47e2ea407327de4e492e6068d984d3749e6c1500064cb045f5a331d24a2e80049293c2744e800007934b0e4c31c7136a013dfdad394dc5e7737ee197bd82987399ac0a940e005088e226240478e64631f7939, 0xc78b7d74e4fc7cc157ee5205400001eded6604cc861a7fd7a04e88743c97b314f8cc2fbf300ba0000680999063acd8aa82c06503c4e800007934b0e4c31c7136a013dfdad394dc5e7737ee197bd83c8930e730a9316b1471, 0xda82ef61c803ba25598b830ea0a800003027b780d6d4036e938bf3bd66643268ba47eadc61de89180a843e62cc3981f7b2121897da30b6538a2a0781706405c00261ce79372633613a0b0d3776eea83545346512a6f0582a, 0x7bfb9d828027b780d6d4036e926feb4e525ef59a61ce66432682abd02604ec8047e30f9948c7de4e45ae60cc3d259b02c0f33e607c4ed1a0cb460ba05400230e891740036a190c9a262400957062d71982c16ccc44e800, 0x254f300201100000c0881a0360d391012d660c4bdec1dabad394dc32d948f6a6de027bfae2f3b9bf55c13968e2f937260070100262f3a47ca0a0028228db030e218e2c21500b82a3586a6675e88e3608beb2a66c5f80b800, 0x6e005c00003069ad0298119c763813f57e3155c08800069ad008edadc204b8c58e091b2394729e1c04400003e71c2770edaaafca3abec8e7bc4904082dbfb7b8bdc90240001a72202604b59ededaa0c76097b02206c0d017, 0x7ad394f282f0047566aacb20d3910134c39ccc864dc980c6c65cbdb5ce39eebde2e310caab455f4bafc676deaaf0e20174764209b518a1621ece3460d737fb5e3302e00130e73ced930caeaccb3ad36f93bb393141c887, 0x26c1500d81a1301149503378802dce3a604208defa9a344dc27c3ab0b015000007010025f1098001c8809eb40544644003204208de038ee3c15000080720f778f02272a0c80000300e02004be27f40740fb9e89a01415000, 0xe71b20b3195a5c7102a6bd13a06c0d0983d4e541182281802805bc402e00391013d680a88c880064e541189d001ad0bc01302fc63946b3ab9b2326011d55bee9016632b4b8e22bd069c8823f38e13b6b94eaccb3bc51d908, 0x2e000001f18d675737f4e1ab5af4aa8000060d008eaab87c637deb3d59c8809e4cd69368b4520e7a598cad2e98a42281cc40a82e80076c53415000011d59aab2c834e4404f266b42f1ca394817d67bef8c047ab94836d709, 0x33a05c00003027930e223b2114626a8542e800001eb402e2eb8f13b068047555c3e31bef59eaccb3c8809990c9b930aaed89c3b077f17b25949e91968e7a598cad2e99dbd55e1089aaa682a370b9c21da306b3b33e6de937, 0xe3be4d30e73c987111d90826d3554d22c6e1cca7c48a0e85c00071da41cf75a0130ffca36c793e59af78f0d630e4d45d00000604755034e4404f266b402f70f59efbe302e89df1e2e1c279c77eab3cf4b36fe32a5d297535, 0xb19becaaf7e02200001811d59aab2c834e4404cc864cd6805f9673cf27c743fed8e5052ee1968e71ace9016632a3015e8ba9c3b0691edf2e14873e4a12f48b03499819a24ae7817001aaaa14d53aa4751d97a00004f5607f, 0x27930f5d23d7bc5f6a98fab9b206259132baab5652722024b960cd00000e974c52114626a85412400001eb4e53ca009817d67b7aafcddd7a05c006b4e53ca0b99ff02611ee3eddd7b3740b80006804f91011d5405c8f4e2, 0x630c78200360684c3913d408000003316200f538f04008a31ba001802de20200006300d81a1307a9cab690446300018b1007a9c738f04463000007012261fc81d3160000190826d462858540f7dae3c67d02c1b8b8000]
private def sub_c_0_7 : List Nat := [0x4048c42ef898a4da85887b52d1b3ef6b1077324f9d922e23e7893704000130e73c99ad0b9f283ffca6e3aafced9e33d2152f1cb0cad2e3899355e0c0e2faf40bf09db487790834026640b84de90e8708bab0040afbad820, 0x86500021d2e7c84b839003e08dd000a016f10c60009c60100303df1608cb80000060d35a0113ffc84b9a1d2f1ca394817db5c2466ce3dc138809a61ce664326e4cb8faf78bd5c189cb0caab455f4bb3b678deaaf33d215, 0xce26e00279335a70a0977cf5575a4393782a16b1005c1c8b8d03867c00007012fe8b596b00000e71ee0d68874b9f21027cef8bf0ad5412cc6007010024ca3e538808c1101d8186640000300e02004be5046089d1436, 0xe51ca40bedae1233671ee0c98664621955694b8cf949036068d68083d4e44a4800896ed0029ad00193157e4d32b4b95e6d5d67ad10e973e42640d50803d4e455401d03845ddd05f210524a480000601c040097cafe8119aa, 0x1c034068008500340680062a03406800628034068007a0e2c0700e000c540700e000c500700e00001c0439c33200001ce3d688779081331801c04009328f94e20230440760618c0000836aeb3069ad0089ffe425cd0e978, 0x4646c0006b39c408e170b5dc004cd706674f0fc851af001ace71190c34b69188b61bb70070b7835c00001813e0b37f5ee4c3893d48406d358a68d4d4cbe65f4071a828e67c0031d9f1dac070000062eef987a93e03406800, 0x9d8638b0957be62ed5b86d7fc55c00021027b80cc9570da1ec3e3362ae002006d5dc004cccaa116a0ce6f990c986be96acac9f03582c5f4db8b0d81b2a2255d8f3219f26989c8b669855c006452ae55c003965ac6c800396, 0x9c464326e4c34803af6066a5ab2b27c0d60b17d36d7cca58b1df9b25c35b135cf163d3e4d30521bb10029000d6738811c2e16a6ba1f8660cc00001e4dc98638b0d620da2eef987b0f8cd8d780000608409ee0333acf26e4c, 0xf5a17302fb680d845e1206b6a9ff027ca3701997ae02c118f5738a845a8336ebacf94a1de4264326e4c298534295f356fb0ceee1a35c8c46eb425a54b42d2cac9eeb206a6b5715f82900016a08c0dee0027ad3944df, 0x462d47a80d33f4b829195188034006b42f1ca41a0113ffc84b9a1de5005f6d70919b38c106b3293af770013e0b37f856aa31806c22ed5034665508336eaf5c05b930463d406ce279e0872652e230654d61570da6bc29052, 0xd7bc5c6219555f4ba62e76cf1bd55e136cf542d0a887b539f441c8c93e17c8b80d0000836aeb3069ad0089ffe425cd0e978e51ca40bedae1233671ee0027930a4f05d7b37f856aa31806c0d045066665ebb93542dd405821, 0x3c06c2fb6522eaf11780d00000e718c4dc004f266b40977ccb597071c08c1101d6d20cc2a4369aa713ad04b00000c106b3069ad0089ffe425cd0e978e51ca40bedae1233671ee09c404d30e733219372600d246216e5cdf, 0x1c8f8af02d5dad00bf5702200001834d6804790a1d01b36aabef801a0035a01143a5cf909ff06804cc864dc985e39472902fb6b848cddc138c106b3daa0379e71d0fe3135670510a6555a0c0096abcf39f41b2e4550833, 0x848cc27633c10614ac2142282c842d000213c5f27651ce99cf260b989c7d87368daff1874568c0a4001c802374002805bc20960004c18b0340d0004e29c7633abeaa04000001eb40680375715002355f8c6f809136b9080d, 0xd685e023edadc3c2409f28e71ca45103427e034096aad5972ec66bde2fcf4b304b0360682d39106663de239501608dd3066001af75a178db5b878493f4fc04f94717ab9ce394e4cdbf48cc789272a6b011d429aa80b3c9cf, 0xcdaab5613be3d72ec67172cc27c6681b0344a9e218f016e55d30230cc00009eb4e5027f948a2b19cf4bc00dc98d95e581f04208de039531e334849b7231338840cd000cc2bd06e21200009e4c31d9e67adf825e33400003, 0xf5a729e505e009849e4408018866025b6b70f09e71b7b6aeaad5972c81ebde2e310a493f2543340900000601c04009354f940d023044666060043890eca4800007ad394f282f004c23edadc3c279c0a20684fc10012, 0xdf7ad0bc013d67ca38c55cd91d5f555209c5ab37c047e71c2770edae5203726720279bc43313f13e3642581b254f1005ba604208def9ac535d70d152ebc76137aa94682198000071300740d3a00081140f81e86d020e2066, 0xdc3b6b9497801b9304f92a78802dd3021046f7cd629aeb868a975e3b09bd54a34113a0035a17808fb6b70f09027ca394f38ab9b23abeaa0544ff5664c0964ef8f09f13af2cd601f04208def84b0002601501a05400001812, 0x25cb39e07fab80bfa5812001ad394f282f003409812d67bef8c6f808f5736d6e1e13ce364757d55482711660cc0a89f84b0362749d85a0240035a757d59aab70f28de21682d0000060680deacd5404f5a728ab9b2023f09, 0xd79b206272c01b93291d9131faab5609272a274d6023aa53550167939f091984ec67820c2958428450590852001b239605a0cc07c11ba001402de2066000e41e5eac13f64770066001b23960043d4f2c0f85a001ad394013, 0x189cb35e817e13b6b9097801a98739e4dc981980d81a3d414b7009f722f10c780b72a08c110e8818638b0b3067820d5857fb084a33b1a5d34148006b40245cf941ffe5371f5e817db5c2409978e428778bd5c0cc06cf527e, 0xe507ff94dc7e2e8775e013ab9b206272cd7a05f84eda2f00372685200e020048980680a80e81c035bef553fab23e240fee08c7d73accd557cac3ae9c4a5c65a9ecd7218148006b40245cf941ffe5371f8ba1dd7804eae6c8, 0x36068f53910a40000181722048fbf085d91cb384edad685ccffebc43bc879497801b9372605a720aa01086636e46262ef5578420adb4971a4dd4d75c64378cb71d9654198006f8220426f6341b6223833000007ad009173, 0x53640c000cd13ef2c0f823788e80058cd000010f53cb03e3340000300e02004be50460880ec0c3327100200586d12c0d89d0000480bf09db5ad0b99ffd7887794f2802771f5ef17ab9b2062052247b74886f8efc0d0c7866, 0xe5137f59990c9b930c7161660426bd33c9111845b0832f850400013d69ca3948123fe5cc296b3dbc05f6d709dab48e7189d9c5af10ef212f0037260cde3a1fe93eac3e8aa04f8d971c08c11436dea711a0c0c11c02ed8c6d, 0x9c47a80d0337ae02dc8f0574c08de782173937c3febd6eaa875e21de425e006990c994b88c1ac2833d428dec6836fed8c6111d2207317c4622d9a4851000643263302135ea444610a220cbe3ab1b453036851001b7809eb4, 0xe13b5691ce313b38b5e21de42034c864dc9840c0d81a3d40cdc8aa17aedd782ebd016e9ae58231ea1477aabc682d244f0b6b7f6c63088e2f92207305100004f5a728e52048ff9730a5acf6f017db5c276ad239c62748181b, 0x7ca08c0e8987fa47b9df17abe61b60f3d2d5ca82880000604f5a728e52048ff97343a05f5e6dae1214b59ededab48e7189d0a248c42dcb9bfaf78b8c40cc06c0d1ea72204800003027ad3947290247fcb9852d67b780beda, 0x9ab9e61216d678c9858b21218486cd1030005ef7f6c102738f9ef1224020b6a0664fc07c0db90e3b4805412313a00360a61ce614af6341ece2583300002698739b300f19dac085200000f5a012257ce10e96802601c04009, 0xe3a5986c987543ab38298035950a6ae798485b59e326162c8486121b34508006f1ab937f9d941001ad0b421d233c815417bdfdb049e73802664326659da9488ad73ce3badec8866db05b13f4a0a4007c88166150600d6542, 0x27bf8a091e3d7b7cb616843a467902a8e7098739e4dc9850813940d5807c10823774ebc063750a463b3cdeccbf3d6e77677de534bb07864850800103d825ef5a13c027bf8a091e3d7b7cb66d82d08748cf205506432673c, 0xe70874b400d0264f024ec1dfc5ec8181b2925048f6d81044d4881030005ef60eb4e70874b4013cb3b50ad1200cc9f8a4800d685a10ef38e404f04e97bdfdb040990328247841142206000a111028400001903d825ef5a13c, 0xdfc5ec2995ab8a09f9df17e7a2742a920277c78a48669be07c0d880915b6014202358611b29b72aecc2f498ebd997f4a4612513d617bef19c5f2e9f751e08364026529ac9028800321930c0998ba7024ab8000a3ad00912b, 0x8da710c7161660cf02a8950f0e0f3b58816d8cd4da3f682154003302d80c76097b9c67af6a6de0266432648f9141d05b63347ed044f289b1015400003d6804895f3843a5a0068134c39ccc864dc9814481f22b860c7556c1, 0x19da2b460f0303a364026529ac9078000da9bf809990c98cc2c41810f174e45289330d051f89d00000f5a74bb865b018ec12f738f7f6aab8bc5cf5ede027cee6fa61ce664326e4c00e020049658bcf947c81a05008802c0c, 0x1402de10f000000f5a0122565a10e80de70147a5f22b87aa8298270aa46418efeb8bcecbdededaa5b360ce3e2e7af6a73d30804e6fe4dc9807c400284046b0dbb6513a63af665f9ead06dfdb17dea244b6948c2df2e9c8a, 0xc0900d027ad095a1de701476f6d5e97c8ae1831d55b04bd85304f38c2a8f0036068953cc0081440000301a04b5a12b43bce028f4be4570f5505304e154b6031d825ee71efeb8bc5cf5ed4dabb78b41191e0e440eba9, 0xa115a0f6785f1272ced40cccfae996c91f2813421c4d25105e89e0e7491acabec16b4858e8059593e068f05ba90081cc013c002cc8e096440c006a73763c00000301202003ce17c641f6a01fb1eff4b601d75f12402855, 0xa3be38c6fbd6604809eb413cf84b421d88412002eaa73d4801181d2062780073d9c50b1fe80a206000018080a3be38c6b302403409a61ce7937266b4e404f0314dae705548f6d80abb077f17b05207c108238b2ebfae766, 0xdfc5ed9842b8475675ef3d2cc5a39c16d2e0d077ad35a425eb4fa2c6bf6106087494227800294ee7610b8000d7b9e77c6fbc9b930d64249aacf15f2b032d402a99212da00001813d69c809e4da7f7ce0b580000602404007, 0xc404b904dae705548f09e1524836c6fb01b63ca26d4d91c4a7097b29257c0f8a815000001851df1c637deb302403409e4dc99ad0038080122780d81a130ff48f6d804208dcf00400b050b66df3fe5ac246598df1373cec1, 0xe0a2e9c9821046e389514929c69f3b166150002c0db7bd859800003a06e5fae14900000c28efbd69be03118a1505b29073ddbe04f5993c025c826d7382aa4784f0a9241b600697b2844a8a100000604c28eb3d686289e6f8, 0x601239573dd5596417ed813dacc06a61ce79335e8ba26a538d3e762cc5240000325936b7f71e9c25080000313c1477c6fbd66048068134c39cf266b4315c809e0629b5ce0aa91edb02a4900d91505b36fd20e7a50a70ed4, 0xc28efbdf02786c8129b5ad0548a8e3004caa830091cab9eeaacb20bf6c6b32cc08cb5ce1174524a00ba001bf8bd98705006de616b00000c4f051df1bedc701b293385ca97b2cc00001eb40a3be0548a8025c6009955, 0xcb2508b40ba2404ff638ba00000c540120a3c6009ef82abad054830091aab2c82fdb027b7deb301b9339573d1744ef8f4e1dfc5ee9192a21fbd4e23414764226aa9aeb85c2e70ba00000c28ef8df6048068baa07313ae0ba, 0x9b55679093be3dbfb966c80900bc626aa2e8524ced23a6a6b26ad52cf3090b833c52cd04cb32a2144324d00d0019309fd2e359356a949b200e540f81e036ef9ee01c2920005409e0a3be38c6b302404f5a1551520c02402f, 0xb2247b7029ee1949c09000007ad006eaee2bc8c08950257c637c4af9b5c840680000604f5a0120a3bef8c6f81500348f4e22abdfb9c6aa9b41239080d00000c5409e0a3be38c6fbd6604806813c9b9335a0badb5b8784f38, 0x218ca85400023e429a089e00000f5a1733fe5bf7cf0defdc4c09851e51ca41c6c8025acf6f784de5af428800007ad10e973e427fcb7ef9e1bdfb8981326804b59ededabd2fc2559d7bbfb966f2a4a478288002dfbe786f7e, 0x27ad06274b27956ac191e3896e46200000603789eb40a3ab063a1d2e67fcb7ef9e1bdf809978e51af01c07fd903105455ab97acc5d00001bc4f5a0c72e7c84b7ef9c9b93363ebd124654d64c4aa59e61233c32c27a4d121, 0xb0263b3cdeccbf3b2f1bef29bd499276a34c42800003175ad00980de26147560c743a4b3967212682a0b7ef9e1bdf8b9dcbd6756818107c9b93049195359312a96798482799e49a32c4848632a1240000696fdf3c37bf713, 0x2c34d4ca9ac679356a919613d2689090c6542a000003d6887406851d59c4c5d12ce59c849a16fc982a04910aa07310d605498a2480000302603789eb418e5bf7cf0defc5cee5eb3ab5cb10ef214c39cf26e4c29c69ccae76, 0xe77c5f8c0c7b96248006b443a5cf9080d2dfbe786f7ee2604c28eac18e2e89a12ce583104919d33d49c8394923db814f09200000f5a72143a4d0b9e4c1513b08553521140e6a854292003261ac39f54885000c9b930e218e, 0x1a5bf7cf0defdc4c09eb4125480b4178314674cf72be30122ac82fcb3bfb966c8a4e310838a823db814f09200196409eb41502e89d9744774d4850a800000c5464c9d842a9a908a073542a0ba00000c06f13df3ad0b9892, 0x682d277fa945604df4a4612f8b481631e3b3794c9acac9f03536a6bacc5980064dc98ad15ab4929200001eb4e5004cc864dc98654d6552cf30923233cbd04dd8f4f905842800003a402a05d000df048cbc18ab862a000003, 0xe2e8779412ce584f0621ffa4a8ec855355799337af214c39ccc821c2ccabc9b6769e40e5a31d92d65709bdb222ecc64402c89d8cc758832da9c5aa1660019154c96d00004cc84f963c0b0b5800007ad39413ce2e64326e4c, 0xefc21789eb417431f7c173f09af66e91ed8f49f6e1ffdb1c5d0ef28259cb2928c42799372623b2154d77aabc2937a02a166aa442800003c9a0378696fd69be4490ba2e7be3c26c7a4fb736e813efc217898c7d7b3776c11e, 0x2cc81ddaaca52b67a3c17430c1ec0064548861800190c9b932332072dab299d45f2e984aa09802e8003539a0300001cb1ca2e8001cb16d2da0038da702da00326e4c81b80b27a0a588cecb300000624b6e81301a5bf7cf0d, 0x604cc864dc99ad006ef9e1bc4cb7f7e125b7442ef81747ff9097343a31fc26c7d7bc5c9e5279bbb708f6d8e503109672ca4a428e218e2c34d6321953597a19833caa5d9bb587b4bc658eaeff68386b19cf811cb481611f, 0x170414d0523fac74b70789a53233b0ce9f11f8618ba0000d40c01000603f5521ddf770c9e720e9627088738e1a0c77f10631fc7455ce20ca884b46aed59964970f13585609a93f280ebc0f821018f11e700b0f704049000, 0xc34558000017004280000f00758bbe5031880000800306a444078a60480604914fcb24184e0ab9c463e91edfd548777ddc3279c83a5910e71c3418f1d0ca884b46aed584d49f9562805180f821046ee9d794c29a031e2375, 0x22229b9c14f139c34886aa43bbeee1f20063bf85d1580444f22f008e973885580923916f5701d2bc3138c892352fe0c90bc359ab003b9f00a0a38e8654425a3bb956a06538a690a9902c4ab00006a2993421c69c4294a0b1, 0x31f48f6ff1d0ca884b41a97f0648ab0412e93f681a68660737b3c2d28e598d22d22274c0ab0002220900c0a606a03f576ac29bdea641cd5a50b4b317400098739e4cceda016564f81ac162fb99c585980003501e06008003, 0x3178cc35987001b45a118b000040078a6e40fe1a70bc5291e30d0b130e0000c0100060901a80f22229b9c14f139c34886aa43bbeee1f20063bf85d1580444f22f008e973885580923916f5701d2bc3138ceac05024b2c906, 0x8b6578627192ac61c8477aa3e734c5bf86822f14a49cc342c45d00002003c888a62d087510d1f176ade4e61a5a42c4b318bc661acc580002000c1a80f22229b9009c22087510968a069a10e51f30e2ed5bc78c34b4858966, 0xe708775765929faccaad8fdb1b1e9194f00000c086aacb280ee19eb27853c000030200900c03501e2984e0abe1a4427173843a884b46aed59aab2cefb31e41818dc3a47bfba5f20279b7ca789217402004c5e2b04701101d, 0x3e680d280004208def9a00000d408168d5c6b1160f2064e3b8f19f0000439c21d2d1abb566aa0643c8debd50640000382903e08411c103180005300fc358cd6916630e00008003d67d2ee19560000400c09c157c34884e2, 0x682d39111b00000600814fdbfab3574dfdb02e84e0abe1a44271065e7087510968cb3c60c613f25467cd71081e243dc771e35e00008018e7087510968d5dab32cf182abb6291edf3184fc951a5050f09e400b038e98d7000, 0x30444536aa43bab8a694fdbfab035cf93b261cd7dc3279c83a5cdfdb02e84e0abe1a44271065e70884b46593196e6c193f26a694841ce1b20a21ebc2790174da000c8a1742e8000200d50ea212d06c1a75213026cc00035, 0x27937ca96d827e4d46cb8e0460a1d33c20166e400018dbfabb56091135230db00006a4440781003029801a1dd54534a61a4b9c474a7edf139c379c6aed581ae7c9d9ae3bf8bd9875286beb012f3666a55b9b436800001810, 0x9a53e0670758f7794733781c26fc0000332186b26e4ce1a441167412fb5c681a9a3fa534b74c837c00088b5068488cdd800002e10dd0000060400c6aa43a558a7edf1382af869109c5ce110968d5dab32ca0306370f7f720, 0x7846fc0001006a03c888a603000ca7edf43a5a3551561382af9c2219c5c34884e1d7a48357155db1c785d0d9542534a61a4ae2034da5ce36c197566590364abc9b9304208e3180c374318d629a25c7f58e9bb2dc6f83a2be, 0xd48880302003c0c0ba372534a61a4d54874ab09c157c34884e2e71aba70d71d7bc7ab158337e0242a91c37e00001810031ce04e70d2213878f6bdd54874ab14fdbe2e855ce24425a3576ac240364dfb8e046e980500b, 0x4425a3576ac1b2e381182874cf08059c200003c018180480408883537fbf85d1b93688775514d298692e711d2ac53f6f89c157c34887382d1abb2c80701063014d6203e08ec1b9e08baf7a1839366654351bb560afbad9c0, 0x6a00c07ad22cc884b421dd55738d809b938a504e4e20cbabb561c3072c767c0b1445b7ae19c6e3071c00190c356f16916638c000080031382af869109c5ce10ea212d1aaab8efe2f66bae1d601622f24e1c30000400c21d, 0x43baa8a694c349738d829438f868e380006a4440800f14c00d109682108775514d298692e71b01372714a0ba1382af869109c5ce32cad22cd8cce39bb0d6722b8efe2f66ba519ebb862b8e380001e0e4ec9fd39000008018, 0xd5dce05d1b92abb60a7edf3802acdf97b9c4874b46594424fc956fe369aa8a694c3497388e9560cbab35e90f376ac15f553eb66c0e3a94c34719692493938f4e5000c986b326d47d01bab27f683920001a91101e00c080a6, 0x9398681cad2ae270cb36fe2f66ef199ae9461aee18ae3d62b8001110060405303501e2eb2ceaa3686fcbdd5343a534a61a4b9c474ab09c9c4194b41b038ea530d1c65a4924e4e3d398000018100304445303501e27386910, 0x3860000811106a03c018ba3726d0ddabe2106fcbda1dd54534a61a4b9c53cdb11d1382ad10968cb354ce62bdc178f569264393272518ae1a373c5700002003c5300343baaae709c157c34884e2e70884b465910e26d4a31d, 0x255bf8da6aa29a530d25ce36c55832eac21e420ddabe15c995925d130288932032cedd9dbc2bd3868b3198166d873e3365202c00326e4c60c9dd70acac9f199dfc5f5fd848e62d139e00070604398000082212d1272518d3, 0x50e781181600004007ad243a884b46aacb2d95e10ce017281b88d303a070190bf17d54f1e9c906400000b7f0640000801822200c120a606a03ce509ce1a443577381746e4aaed829fb7ce00ab37e5ee7121d2d19651093f, 0x78402c190002220401201806a298078033688775514d298692e714f36c474ab6df17427055f0d22138832f384425a3576accb26e4aaed837fbf8bd9c027e4a8e171ee8643c0b10837760eb11cd35e6bb0d18738c0c80500c, 0x29fb7f5521d2ad96501dc3e700c77f6acd5d37f6c0322b0074af562ac06d0328f13764238bc5e0500248e720e79738db2212d06a4c91749901045890a15c00008018279c839c21d4425a3576accb24fc9a8d971c08c143a6, 0x200d48881801e00ca694cd54874ab14fdbe2e84e0abe1a44271065e71abb5665934805b8c20306370f7f4dfdb00c8ac01d1e257884562ac02b8e398b02c000080180060d48880f14c2738694d2986900b7189c4440558ba, 0x2220900c0a6d7bb7f9c21d4425a3576ac32a5d1aff303b33e4d7000d7bb1f7c2be56065a6b97400004001818d54874ab14fdbe27055f0d22138b9c6aed599678bf184060c6e1efe9bfb60190080125622f11c04516c57000, 0x4926fcd79c3c7b1395f7303800036c11ed825ec3c4a037e00008035048884b449c2785ec559b4682d392487835e70c6744e36800008035048884b449c2782ad5eaaf35e70c6744e368000888a6c1692d5f5b635e00008035, 0x52036b101f04208ec1b9e25e0100284582daf49e11d36c6eb9929a0726b8351b4380af5579af387d6e272bee606b80000f0200601a91104853cdb13cd7baa90e956d5d60c4e70d442034bd910e705576f8ab0ca5a1a0b4e, 0x2003d0e968d55966a9e3d39271c00111496af9a11c300000f86910d5dab00500c050e78119c000003c018100300d4888242f7bf84e110d5dce3868ba02c2b8dc95529a5335521d2ac53f6f8ab0ca884b465900e0200498c, 0x1e270886aee71c345d01615c6e4aaed8d54874ab14fdbe2ae710654425a356659dfc5ecd713f0644aaf59c225fc7887908b16474e036578402cdeba67960740e0f57908b30d1875a41ac674a01a670ce38be492718d7000, 0x3608ce90c6374a84a694ccb35894d5833fac74ec96e37c1d0e1cd29f01d4675e58f6399bc0e137c0000180a018fc4e90000205a06ceac384e3b96023726728000030200639c4e1e3daf50e8090aa470e480002006053035, 0x4425a3561201b27280d92af26e4c108233a4318df5712fac901617e9a46f800035222040078a603000f5621d2d1aa8ab09c157ce110ce2e1a440d74e1d7a4838f0ba1b253f6feae02c2b8dc955db072895793726084db108, 0x3944abc994d298197566592106fac91d3a844bcbe96bb06c90e702c2fd4e4df0000067fcb65cebc7ca4e980006a44408018006298a79b6211ce04e70d2206ba70f1ed7bab85d01615c6e4aaed829a5335521d2adb7c55ce2, 0xd7bc78e49201b27295081b255e4dc98210466f8e952eb726b0ca9a78add9c3a8da6483183da1eae205800035006040078182222984e70d221abb9c0ba02c2b8dc955db053f6fce2157aa90e95635c724b42219c3af49071e, 0xf27c8f9615f37c6f8000039c3b078ed20e7be4f960d624043cdf00002000f9c168989c7a70cd52f66b8001110200601a82401e00f5521d2ac53f6f8ba1382af869109c41979c2212d1abb5614c29a058571b92abb60d74e1, 0x43a5a32ca2127fab8951ca3840000801829fb7c4e0abe1a4427106543a884b46aed599641752ef2737f6c13f25470887ebd21e0000c01043a5a3551561382af9c2219c4483c994fdbfc34886aed59964df135e3c708e1000, 0x2d1abb5665927e74e70cfddfc0354d4df381b60950326caf0ae180b37bc61d319f03b868c38f65a4338b34a09f161069d2817c4dac5d83bd61acea9bb38e2fc7b0000200639c6aed59af78f1c2db137ead6fe3a600008018, 0xd580b0498dd0fcd56f2dd12903399247b7de448a38a4cbf6f2b98be0fc00000b7233e002916acd5596409b93008451e691e075c309f914000040018a601e0d40c0ba1384438681635c6b087eaa43a558a7edf15738b9c221, 0xc9fa00e380006a0900c0037de448a3e5fced606b98be2900000c00f0204441a8030ca8847b79343b9644e0abd5455b866d82d053f6ff389c5b1c900ba221c34bdce1e3c3648a02104605a81aa10e667cd717d407c60d610f, 0xcb243c7b17bf27b1d01f0c9c2200906d8e3d40c6c97d5424503982104667c3f187290c754d3aa0171bd4a34e17d4134a12838fdd50687e001184c864d2f871f293064eeb8727bbd77f8497f2d139871c002d2c99199828eb, 0x6b2734c965f7de69089d396554c0358935a506a461660822921e04100000c046aecb20a47901f75e1147900002000f9c55f393c607b00006a0600800301e0904e110e1a2e80b1ae359aa90e95629fb7c55ce20cbce110968, 0x1890305700002000c1a91114c0600787e0120200389c221c345d01635c6b35521d2ac53f6f8ab9c41979c2212d1abb566bde3c3588e503a5c5f47b6fe9bfb607971815cf962f21c4d20880e8c2051030028c4b0e6a4d8330, 0x3aa58690912cc1984611b02e0308000100300d48882427853f6feacd5dbfa6ff3843a884b4139171d259b26589c1afa21bb1840000181003027386816221ce020cfd0fc02404007174877576aab866e5f2f2015c08c1101d, 0x18560db81364c85c33b1b0b094b9160c20000900181001e4441a8180822708870d174058d77389faa6a7094fdbfaab576fe0fc2bb8c02937a07c11e590431bcdb0ab44203403ba90086eb993ef08a87404449358558b477c, 0x8a6e89e7321857adb81360f05c33b341b084491652e02c000078030200d4120180822708870d174058d77389faa6a7094fdbfaab576fe0fc2bb8c02937a07c11e590431bcdb0ab44203403ba90086eb991ac43a55832968, 0x83af49e4dde45b782396f07c05800018007aab2cd5ab97acc2080000603c080240300d79c21d4425a3576aacb21944e110e1a2ac5d14fdbe5580b1ae3581f8038419c33f77f00d5342bb8c02903e084119bd8deea4db004, 0x68c520000a601e0d6642d2d003cb27add2c0ee591a0c2900032668081b93c79000222cd9aa9df18400008024e53ca33b5d71740000874c2f13129610815c00001eaacb3c5f8c5cb0fc0000801801e5a110a1de7005b94729, 0x91d322a9ad23263c965466b7717f1631c2865c00039628650c0001802003c01835223ca75ef289bbb742396f277b7c9e07ed5dab03f97802d965f794c2254626265f2fadc19857db904945d0b81845f83e48e2c252093113, 0x1e0d5a7659e53af7944dddbe2e85c13b02dabb561703be49b9b4f12fc1f16948ed003c965466b7717f1631c2865c0000180202988880f06ad3b2cf29d7bca26eedf1742e11a93bd8fabb5607f2f1aa9aab462fc1f089a36, 0x46089013de10668cc39bb000010cf81d03806a1a1ba001b836f80400a01a0a19f0000600800f06a00ca4659d55ca75ef289bbb742396fd8fc3693edf2781f80b6ae63ad394d748afb720b8518bc6474b8000030040888a6, 0xbc65348411db906e8ddcc85a4598a1a07d0064e6bab046cde2deb6c2e00000783559593e06b05b7717f1631c28650c00018021ca75ef289ba4ef6e87f2f06ec0f81b100e88039bb001af4dd807010e74dd800d7bb1c6cb95, 0x46b9e28d67acfa854e98000202988880f277b775eec799050d69207d0064cb34d76f0db0c38eb3980000c01000603c888a6e521fb57728ab9964bc02ed55af66eedd08e5bf63f0da4e4ef706dfd91ab03ff4c02c5c0bed18, 0xd7bd209bb593ae0001ad7db90778eb000030040888a601e0d412003e53af7944dddba4ec23f0d2de1fb5755ccb25e0170ae2e0523556c7a4fb836fec8d581ffa601629a420dd1cc376c90bf5e323aa52e461ae90b48e3166, 0x42a74c0000f030040018a6e53af7944dddba4ec23f0d2de1fb5755ccb25e0170aee980fb6fec8279ab03f8162905c0e9d182fac754d1d63b0c90bf07c99121438170000040888a627844ceb9370f845e429d80000d401911, 0x2cd5a45c6801e523965466b7717c7707a1e72d07700072d0a0798f3001c6c770ee000c50770ee00000c07835d7adc3a41d3348fbc8965f3b00005303501e09001b4e0fdaab2cd18bc65314a61a38cb491a966cf146b3d67d, 0x10288e8d0b890279169070d003ca4464fede269072dd95b0884080014d82edb0bf3c80000801801e0d48880314c5bf5ecdddbbb209e6c74d3df0d231e7de5308920bcbf46d980ee5a582d460be9027680001801e0d5986bd, 0xd5d5732c97805c2bb5607fe980584097da30420e61ba376204000180204440180f06a5c394ebde513776e93b08fc34b787ed5d5732c97805c2bb556c7a4fb836413cd581ffa60163b15f4ed518bc674ca61ccac4c7592209, 0x5bb8b3291bb2c8c953c56a670ce4a2a160b874ca2800952c38e98001c13f8dd80000603c88824031af66eedda31df0be96fd8ecc2000ee416b4b058be9022e33b5691dc0000781802000f94ebde513776e93b08fc34b787e, 0x3b458800599966768003981c83900071b1c83900000f06ab2b27c0d60b6ee2f9649686ecec00062a324dd800e36590b20004da9b1ac1640004440800306a03c0c729e513776ed18ef89a4bee801e4b2b27c66b769b62fa0e, 0xa61469691451020000c0100062981211106bca75ef289bbb749df0d2de5e0170ae29b460be913e980fb706dfd904f363a0939b97df7d1a28ab4b0d60bb6c79240c79170a30710e61ca68e510da3b081cb12fa81a39100499, 0x6619372646640e61b2964f690b18ddb3d8068499c945000060078102220d453003cb3aab94ebde513776e8472dfb1f86d272761fb5755cd904f35607fe985e00b02e15c5c04094d227460bea693af5f47720939b97cb13ef]
private def sub_c_0_8 : List Nat := [0x42254d9ec03198d6cb80007a0e2c660cc0010a065153001937261452a793d82e5258c8459e945000b1107b3b2a60019864dc9851606a772c593f2934a58854d9d90e420ce8a28008504388700009c588b1000c8a918b1000, 0xa8739d1890cadd430fb94500069b26e4c32a5c59821e6825159e170c9ec1903a0fca4588c333b694d6d628cc3ae330004283ae75c00314cb675c0039830c6180071b4de6180033c660878d364dc990358296d30d949ae348, 0x71c08c110f186ce3f8280ce9f3f62d90c34858800003d686f38ef3ce47cb009945e97c82ae11edb1ca0181442585b042d209b5c34a2800e79c8f9607b02664326eb4ab2133947290fe0e2ae6ace0a21417ededaa144fff21, 0xd4b9bf50e57d49aa32b6a9d47953388143827a0e8aa431a4b55681553e4a4f1d8c4408cd275c3a6a954c1cdf0280035a64d5784bb9e72c027c8c1c728db0478de521e3be4c3de4ce97c809e1442d9b7e90110e1a3589012a, 0xf5a1bce79cb009f23071ca39570dd55b608f64d57833290f1df261ec0acfdd7a3589013571c054006aad686f38ef93e47cb0661a6c9aaf0c864c21939a851df5a4d40b30c193d28434a2caa44754a5086aa9a00a800, 0x2800001eb4c9aaf06612e379c77c9f3ce47cb0d307b0266432614543bce29083823db6394162099cdf9102fd55ca80a0f1b87c340af1e9fa432731df6a03055f49e943744672d22cd8cd16552528d550f34137cac3ad814, 0xd66a4d342b456ad640a800d686f38ef3ce47cb00983e02b56417f280fe30400003e79c8f96013d69d2f90124ab9be3944da02a00326abc027ad06612ee59c8f9e71d3780536d03a071ca051d59259d2f56085b222a4ff83e, 0xc99d2f9013c288588b66df32a6b29054222035a62120218278951a471c08c114368b603066000e3bcf391f2c027ad0609ff2e60577cf0defc0e394559259d2f5601202a00060f3ce47cb009e4dc99ad00ad59e5005eae56b, 0x25350896f1e9fa4304f32443c979a0dbc5284a4006aa23c69aa14c42182799221e4bcd06de29425a00326e4c3585f690b4e6b24949bb242520035a73ce5804f9187b34c0500af38071ca36c11ee3a6f10e83e147e4f26abc, 0xe440be91eaa1e3b7ee1a3bd664a4ca936a424b67eebde3c3589013571c054001a6218475925422fa4b400003199ad39e72c027c8c3d9a60280579c038e508779beaab87acc8f793e3a6f051ed809948f6fa3be440fb26abc, 0xaf24b4006b35264a400003d55508d3190d6828c8612f649c650f34152986969166b79acfa5831b87ca4660009fb3138f0a300000c0a1a6c9aaf03d813c99ad396723e79e4f8e9bc02a8779c0a307c0e08f6d8e5033026737, 0xdbfb789dcec989ce0860a934963e726bddfd3846600002b48b5552022138b2664d5784b8d654207c6543deb4199c2496cd5989c7866000d69ce32664d5780549719534c1ecc810c25ec910f341529869691662536f38c124, 0xaa46540a013d69b6bbf4e2e1b48e6d6dfe3c8ee6a89e25a3300064cc9aaf00a92e3586543deb4a440fb55520a844406609e98828f8f7099aa28c0000302b48b5552022138b576accb20fb2664d5784b8d6014027ad0664f5, 0x288003911aa232d944f8cc00000f2664d578054971ac32a69809990d6828cb4178314674cf11a151caf59f1895e0bf556aeaa44b066142e1b49c8383a9aa4304f32443ddaede61a2ccb485180000793326abc02a4b8d66aa, 0xcb263f7d96fc999355e12e3586540a1a60f604cc8124257c8abcf28e520815a831b963e9a8359db5c275ef1730287a91d6bdbfdad1ddb525f184374802f82dc498cc03451003808012515f282228a00000b7d28a0009faa1, 0xd5413794dc327961f906fed5dab32612e35804d1d9629be4787892f2a801c040097ca55000522cb3aa8b16ae02606c0d15e22808411c1001402de24232f64401896200004f5a6c153c0d8b10000060575a0a307f48b576aa, 0x43a5ccffe4c32a6983d813321934b798f36e49095d79e500440bab5db5c25acd2330287a71231ad76c7b5c612f8514000150299355e07bd6828cb7efb31e0fe91659d545179c20309a55360edfdc148c51800007ad39c522, 0xd0a5e181d2c40000a64d578054970a328bc08aa6f9e1bdf8aa000d6828d0ef213ff93326abc02a4b8ca81434c1ec099902484aebcf2856a3e9a83593035afb5e1a5a423cb3485c664bd18cec9bdab39dedeb22550006b4, 0x40749c1d784279c5d0ef213ff931a0e9eb3bbfd4a69411cb48b35bcdbca7b94162012618b1000007b04038087c206c0d4840080160fc4d04461800003dabe135ea033f8588c180a016f15e181d2c400000b6b30600002005, 0x146874aa14525605ca28000065500a64d578054970a328bad10e973e427ff261ac32a6983d813df3c3789a03f0954a93ebd2780e8b121e69cd644de9eb3bab27613764827a6ac85dba56c4729ebd3ca0a280000604f5a173, 0x32a6983d81332018a73cda219ca394811ab971f5e92ddc08c6862b06b287bb5e1ab6a71c9680000628f5a72143a5177c4da02fc240887b9cfc637deb32e67ff2664d578054971ac32a052c8eaad5954a7609e25a4b4006b4, 0xe31be096ef9e1bc4c0977ed5831e7621f2a80e2e3ec7d7b3548614c64887bb5dbcc3459969014001ad10ef21c9b933944dc061d4883b5926ec90a64d5988678aa0000065177c718d67ad051a1d2e7c84ffe4cc9aaf00a92e, 0x5bd92d001c377c80a016ddde28222180035eec7df006c0d3d7016017ac3950462f40019043ddaede61a2ccb4851800d7bb1f7c0bd16f2040a80002664326e4cd68af0d301402a4b8ca9ac1467ff9097343a51759efb, 0x9d845ca69740260035a13cd7bb1f7c71843bc84098bd33a5180d81a1a4680033950450321d80a17a0000d81a34034a160d2001af763ef817a0188601b034e55eb82304402e060bd000430c190c001c605e90c7f44b4108bd, 0x3001c04009130f900e0d2000040078a6031573645b90f65bc9e0140263e88b8a302600003898038068968a300004f8c012d59be40aeb4279af763f2cdfdbe10ef210281ecc864dc984b8ca9ac147356a934e66026cb88bd, 0xe023da81450000401a91114c06007881e521fb57728ab9b235ecdddc1b749d847e1a5bcd60aeb726540af4c2f14b03dcc429a5301f6dfd581fc0b65991028c5e9713fac74b90839916116916617a000d2a021d001086000, 0x36068cfb950450ee0600a1020000c01001e0d4888a6e99ca75ef289bbb74239782de0fb8693bdc1b7c3f6aeab9b2363eac0fe05b556591026b262552a582b8a687bb724bcca9740263488609a17a5170d294106d3809800, 0xd55b1ea91a521820441e1a5a459ac217117ae40508041020000c6dddc1af76381b03467dca822877030050bd00003c0803514c0639487ed5dca2ae6c8d7b377705b932bb742396f277b1fa617863ac91a717152986838146, 0x6a4440c013e53af7944dddba11cb7f0d277b803f6aeab9b209e1789882b8a614db724bc408091300740e01a8e42040001014c03c0c035e53af7944dd2765e36e8472df3103f6aeab9b235607fe99c369614edc16e4cae59, 0x2600aae6c82dfab03ff4c2f0204d608017a2840d6e0d8e67dca82379b964176df278534841ccb5e68cc912f353615fc1dcb903480000a008031ce8bd00006008003279af4038080122600e81a004fe9db01f0040000800f, 0x17a2840d6e0d8e67dca82379a6887427ecb20b81f13bdbe4f0695182fa1e8b11a91716bc5d5694387589b209a34348000352fbc37ae33069d215049cd11d6c4b100006a0400c0a601e44757016e51ca43f6bd9bbb7423f0d, 0x26008400bdd91b1cb7f4c142068cfb950463a28c07a27634ac185490a5f72c82e07c4f15e21c22e5209bb242fc1c26414800003c0801806a00c40eae02dca39487ed7b3776e847e1a04c0155cd905bf5607fe985e0d6080, 0x2f0204d60169bbb7423f0d026008400bdab9b236396fe982840d19f72a08c7403e2764f28c17d0f415242948b5e6a55ab4e28a2930d14800000c07835020060888a6e521fb57728ab9af75607f2f0204d60169bbb7423f0d, 0x16f104080002000fa672987d6bc0500c35301631f5c102000078350200639487ed5dca2ae13cd7bd30bc6599bbb7423f0d026204d602e1a560ca410825f6bc0980001e0400c00306a444536aee521f869583d7bab39407f, 0x184bee44633480d00000f0f6636bc99000042097db331a0035eec7726e440f986001af763b8d72806ca4000042071c98d2000043a61783d41680d85a0000401a80f279af763f4c2f06b0401ea7220740e01a1021ee0280a, 0x34c00338640c98bad42af1c58698003141b636c000180200d48880301e04f6d7290fdabb9455cd904f363eac0ffd30bc016d55967bf16fdf663ec60343ffc8691ee010216869148298534c301d034e400f990b510fad791d, 0x29a642b13c8ec06b14d12f05c7f6fc1d92dcca9258db0e034e8d8db0002980c6df2dd348eca9a63b86b058838fc36cd30e46d86f98dcfc2b236c0004e730564ac80009c6f8df000c8a818df00001f6ecd332f34c001cb1a6, 0x37c71ac21cd3820005208369c6f80000a016f10ac8000300d40800f22200f2cec7e521fb57728ab804f6d034e1a4f3550162200a82d4e2d91af75607fe985e291edf3fe348c309f254075e58cc78407c05a7e7803d60294c, 0x200608880301e0d46d98fcb3b1f9487ed5dca2ae013db40d38693cd540588802a0b538b5eeac0fe5e0d61a205c2013f3950460880ea022b2e9a066df3826a45c579535588b0d188005f42a5c83507440000f0300d7646ae, 0x938530f18b81cc346c261a3ecb48387601e58658f12faf8a56bc9e73b20e5fe3506bc6ecf18000bd80cf3800021ca7946593c6290418baa17b7cf180002009001e78cf4857949d7cfa1ba8d1e300009398e7842b9e8eb800, 0x27b6aae6c8d7bb1f5607fe9836cc79d1aa53548609a32128cf1966cecb487361a1b60008881814c0d40800f0684435eec71b663ce8cd529a05ba67290fc4f357728ab9b2386990027b6b5607fd559641510caa426a51978, 0x3a280b5e9782cd9d96961a1cc78d3f14c101354d61e80000401200f14c00c1a9665a586b3b13cd7a1f80b6ae1066f98ef483ed5f4f1800d7bb1c0f82372a7440001003003c120a6069c375713cd55ca43f659e500588802a, 0x3dc0032c8a41062e8f680006a0605c0e63ed610f6000d4baa03206400006007810e521fb576ace501ffa6178096e43909e90000400c00f0482981aeacd5dca03fe59d8fca43f55c027b681a70d279aa80b1100541686defb, 0x3d206dca822034566066ac74db7c9d87f4049f8f6678cf4854f6e7d3dc7c0d431de90532e45189cfdf0d40000200d401f292f005b2c97131c0ba739cd2996728d0873e00000c035021ca43f6aee51570bc659b08704b882e, 0x3fa7df1e9931d8b2b27c0d60b17ddae12c4619c739f20260021c0013e47c8006a27187c800003d7bb1e8c4d52fa7c4000240200601a80301faf79487ed5dca2ae013db40d271110e1a7a363e59279aa80b02a0b436f7d9d1, 0x40120a60304441a80f279af763f290fdabb567280fe05b55659ab804f6d0349c44438682a0b436f7d9d14047a0f481b0349f9ca959206088323a6819b7c9d9eccf19e90a9edc3461cebe7d3dcb48f840e3501b8f8c86, 0x25f13a4fc7eb66774671ceb6c19c0001001facd49daf01a1900002414c0d407911ced9e33d215c3461f3ead20698f4c9acac9f03582bb5ca588d7e9e777eb2f1a2e50680005302401e0d73b1d730f868e7b78ca4db233034, 0xd59abb6f4dfe525e0c39d70dd220ee89a90b1e0b09a967836c00003d559643d09abc62680001006a03c0c02422229809eded8e228b7ce2cedca75ef289bbab3574df04bb575993c0fc1ffa617802c530c81fd9f16bcfb883, 0x230ad084867000444531dd19c7bc760000200900781822229ba613c027ca75ef28dbd3772cec7db5b5691ce21145bc326b3d5dab03f82004a1f8bc0e53ef1927cdb322645c5cc803254c19508f1ce0000c0100484473b728, 0x419d81287e02daa8371d7107dae3f5e31d9bfc72ab43ef3e4a691313245c4c8000300401af4c27804f94ebde51b7a6ee59d8fb6b6ad239c4228b7864d67abb5607f041c866f8250fc5e00b0671b620e4fc7e16839c765b3, 0x2daab2cd239c42281016fe421903397131c2664406c1341664282304407497c737bc06c041ad0b20000800306a0608882414c19f946acd5c04f6f4dfcb25e0b882e39bd309e729d7b37763edadab48e7108a2de1935987f, 0x8fddaf94ebd9ba0975993c0fdd30bc016d54164fff22b19c3433d1829b5889492fb663b2274f93ee164006aed596536ff28e9937f6408393e19c000180200d794ebde5004f6f4dddb5ab3574dfdabacc9e6c70fc1ffa6178, 0xd8e058ff891e456328c70d29a64097a9313233849c656be0b8ca8990000900c0a606a4441a294d5dab35544e9f3348b71d9946d7da10d31c6656fcca64962640000301e0401201814c44409eded5dab39407fdab37c1a083, 0x306a8af01a2bc0000c01006a44453728d59aba6f8250ffd30bc65905c4630595c3713206d80003003c019110200d409eded5dab39407fdab37c1a0838fc4f394ebd9ba1f82cf600bfd301297893faab2cf6bbc6a536d6b3, 0x1e2989e0140be45c2f80003003c080a60064441a729d7bca009ede9bbb6b566ae9be0976aeb3279b1c3f07fe985e00b659107dae3f05993fd802f899a47388450202dfc848b9450c82d097d181b65782d0811f6af02c800, 0xe662d00001006a0bad99716e02640001804804001835027b7b5ef28cedca42cd0b298fbc1a4dddb5ab3574df04bb575993c0fc1ffa617802daab2cd8c0c87fcf68ba93f1f94a0b4b5178c2fd7db663b0890e7cbe17c00010, 0xcb3b1f94ebde5004f6f4dddb5b542fce2a467ff3b059a16530885187dfab012eb32781fb5707fe985e00b6aa22597d980b45277e00696166d174380b67d13e7939132fd4c05a0000200905313cd7bb1c5a0ec35313a400d3, 0xbf38a919ff2984428c034d661ff550b493e2904d5e41b724006961938cd8d497ebf039c499a64ee3ddb662a6ac6a05a00009ca5cd400009c9c87b80003029888f2da7244c738006283dc6d80004800c1a81001e060888a6, 0xd5d37c12eb32781fba617802daa84c912cbe2d2464a014826af20db1aa3300d14400e020ac0437dc10c0001806a0900800301e4442c813dbdaf794676e5342df7e592f1d303f13cd58097574df13244b2fb30d8f3776d6d5, 0xe521668594c0693776d6acd5d37f6aeb3279b1c3f07f02d964b785f22010fb015e26c168df0d230c8080e81f78010c000240200d40180f03196763f29d7bca009ede9bbb6b6a96f0bf38a919ff2219d82cd0b298fbc1a6ac, 0xd5d37c12ed5d664f36387e0fe5e00b6aacb39d81a059a16fbca6043115dfa91910e1a7fe8c4d53580b88965f660dc29457d5277e05a161918cd8bf0e70d6ca8d324b226db2a24d76f010c000180480401a813dbdaf794676, 0x2003f94f28d59abb6f4df1347d83f74c2f06fabfb30c3461c3717d5a52734007b43d93c949dd2e0d245a00014c06007eaed58c7441e1a9f0b48b305f001c34b7f7e0b20001200306a0400c111e53af794013dbd3776d6ac, 0x601a81022203f94f28d59ab809ede9be26b5ecdd0867db6d025dabacc9e6c70fc1ffa66aacb22e1579398f9202d997d352a4c321619c4cda9197e3fe39efc09316d1959fb625a43dc790e7000e58ed8f70000d40c0a6, 0x279b1fa617802c2d28c110e441939095b16a39cc39dd28b2163c161352cf05a0001cc6fa401a91ce00053694c355e8731a99002d40003502006394ebde5004f6f4dd0867db566ae9bfb549e6c702c2d05c0e78f80385a8b4, 0xe5d19abe65277eb847380006a03d690ce1e461e3357c77b8b3091e71a0ff05a8000300401af29d7bca009ede9ba10cfb6aa0b3ab3574df0be2d0a60b40000600181006a44409edee51ab3574dfe53af66e8433ec17c4d6b3, 0x5d6cc4c995ed75ea8c118221df87b80006a0600781022204f6f6aed59ca03fed51691fba60252f127f94ebd9ba10cfb6aa0b24f03f01629b588fe9293ee4bf4d5b31d9433ba870eec3dc0002406a03c88f76d29dd74ba0d, 0x27b7a6e859087ab012ed5d664f03f6ae0ffd30bc01616927e3f0b51ce3dc5b293b005845a0000302980800306a3dc09eded5dab39407fdaa2d23f74c04a5e24ff29d7b374219f6d541666feb32781f80b659d29868738ec, 0xfe04f6f016e521f89e6b3d55af66e85916857b6ae59d8f37f6d05a30c07469043ec0abfa661a1ce6fa3f2021b42d80f9591ee1904092f0da36800010d5596671110a463d4ff8931bb7e47b80003004053111d55ca75ef28, 0xec05795785a30c0686d2d2d003c96564f8cd5f22faddc59848f3bb95f0330380b57f8426460f714a2103929369e0f0a9b34026002140720e400088ab5a02d65ae10e1ee0000c01028c333908cc0000d40801814dab357728, 0xaf879ddfacf3ffca26f8250ffd339497805412c2d01b0340cc951596ea315d30b50466964fb681cc61c499a31bb54c1e00001e0d40c010e521fb576ace501ffa617802daab2cec7d7a4f009eb3dbdb566fcdddb410c2c8b4, 0xffd30bc49f13410c2d0d919a28c0d8c52b228c000100305e23cf4ce500943fc9f9be1686c8cd0664a80db752b2399d318734a24cd18ddaa628c0001801e00c0380813028c0e81c034035cf10a00810c0001001e061690f2, 0xa8828c0000fd023cabe1e70e40000803501e22b9487ed5dab3556595a5a00792ca8cd5f22fe123ce0f0518b10e0ff0390b36b80f0004281662cc0000f0200632ceaad59abb9487e1140f3902d21e55f0f3bbf59fca26f825, 0x16760d602be6c21c40038b47c2cc0038b0e21c40038b1642c80003522206103aca77b19b0962cd5dab06848c106290528846a82940001001e060fff289be1ffa67292f00a82585a0360689515918ae984982334ada0d18dd, 0xe53966e5eb3e50107788711e5035b6200165847420b4d0a2c037def59da18378007a0e2c6c0b40005ff410b20000405300f06a06088e1ad67ca3566ae9bfca43f46640f5f32964f77eb89dcaf8c1629459071664d44fc273, 0x86000018a602006394659de3ca420f09d5572f7d88ad6771c2cedadf1ab3574df04a1f83ff4c2f00f30d0e70e428f9006f93f1e44d0e61b610f0585a19a3646e8330361c41e000002e08388000060405300f06a39f0d6aa, 0xde1c705e3d1a61c40011114dacc6e8bf4976f43880006a093598be493d9c3780003e06de586700004001818069be37deb3e51ab3574df04a1ffa67292f1aab2cc9f0ce268df0a40877902d0be13eda1b282303a06dd3159, 0xedd11fbe1b0a31dc80980000606007810e53ca32ceaab97acee39ff083befbf059e13b6b7c6acd5dbc66f8250fc1ffa61780b427c3387103436425f200e20000c035021bec456f8d5dab32c9596ea315d302334ada0d602e, 0x600803514c4440180f02dabb566aacb25e394729e981f809ef1b9610412eb3df7be36d7090b371c451ff0780d02187100e0200482a131c800e81c034e7a0280400a1163481f03ca521b408ac4638b09d598809a78913, 0xd4048087de4db2fc4724a308af0000060d68220963a3dc006c8e59bfa4f92d134368000100060600480800e4b37f1429b5b6b9071e7c206c0d04576cff4118b4000040960b000000c086aacb372fc26fee1a158958a3, 0x7362d00000302003c8883514c0140200901001c09816d5dab355659d67bef8c08a259bfb966c888807c0f01b7f50b20472003a0726d4498b3c3693f4d86d0d03d908438af37acc42fa36b49e94a605f87bbef2bd97d98170, 0x596b2b27c66af96eddae348beb771661277ef8172bb9c4c83166068350638b0b360d0000704063500000500b78a6980001f046e54b8000021abb5601302c28f8c12cdfdacf5565900e020048b40b2f8c0f81b7f462b90170, 0xd20b24551b1a61a00076b3506a0006ae811aa82cf0de585f4340db3501a00000303003f7f09ad55964525e4b9e39b4a48a5a42d7400f225ab293687b6a96594a9a8000298078352225f4d661a30e0d16902c0e459b400f2, 0x20fb237f3937440779039503d020345188b358806750868634340000200d48880f14c06001816d5d0237deac027c609672cdb0e4c0eb68745c877f20213434b55059e1a1a1cb94c29b5882f96b25a82505e0b5a4598d4187, 0xd67aab2cf0da4e1a00200500cf141181df241a0000100319675501602628f7df0da4e41d0bed8169abb56718259cb0b839303a6980d0680d00000c01000603f566ae02605851f18259cb37df0d42fb605a0d2cb3aaa93f4d, 0x2108722086db885f5b806f3ec6a00001006a00f576ac147c60966fe135aab7df7edb42286310a2fa1bcfb33017d5934a0d116b1f0c6800007aab2c8340df7905206f000010028063d504c0d92d00000c5a01602628f8c6fb, 0x1e4b2936a95ba876c0000fd90718df1d700029b8c61a35e36ce780000604007835d59ab809816147c609672ccb22d034142db536b8ff21e404b7647810ce6746901bd55bef8f17072607634b6803d0db7f202135df84518d, 0x25bb23c086733a3480deaadf7c78b839303b1a5b401e86c80bbf08adfdaccd45832140d037f6b0de00007803d9073d696fe135aa8391db214ff3400f25949b54a8f8ba04280003501fb238c6b3439bd6209d717c6bd69680, 0x400180f06babb5601302c28f8c12cdfdcb32c8b40d050b6d4dae3fc879012ddf7c78b8202135b23c086733a34837d63a30034a60c60bea68378000060400c6acd5c04c0b0a3e304b3966591681a0a16da9b5c7f90f20, 0xe599645a068285b6a6d71fe43c8096efbe3c5c10109ad91aa83780b74c0740e01a6d0e5602bcb03c034cec36810428c6de301a0000811100603c1a81602736b8f720e43c7f5740880a036b118e2c275463518800152e210a, 0x2140000c3a618a0000c0c516800008044088000081420de0000819e0d000008018006058098a3e31bef576accb22d0341429b5b6b8ff21e41c789697001a028063a673c0740680003003c08003d5dab009816147c60966fe, 0x161bfb84841061be037f0d0d1bef59eaacb36a2a118d05c420cf1a8358710ed9e73d00000c5833ce00007d9b3b600000b6e3580001aef535000088abc33c0000802e05c0001a9ac31a00001c6328400008030060000086ba, 0xd591ef8fc9fdb9cf7951f900000ddb9f50000d4a394700000ee79f300000ef21f2001aab2c9e930e0d16902c0d6374390f23d47b967bbf3e000007d7c3dc00001de53d4000078f21e40005361a3d200009eaed5805851f18, 0x1ba1c8791ea3dcb3ddf9fb001be19234e0582f8ff1f2d284a0e3f75d344a00000f38e71c00003a087f80000f2d65ac0011129a53400035298530001fa3aa31036dc40a87ec000350a81500000fac47e8000103f27e400003, 0x3e651f4a1f516a184fc9fb0c200039ef8df6da3576ac02605b8c0b0dfdaab2c9fb358530a69f0ed6290941fb0001cf7c6fb6d1abb5601302dc60586fed67aab2c9fb3ce151cb94c29a17cb58393b24a0419e930e0d16902c, 0x34e51c1731d2101b4d629a0da0001a9a734e0000c3a41680035501602628f7def801a1a3566aee31c2437f0d0882c37f041e5996405004018e6c0d81a17b211f18b418a4281800904208ca13680e67a0f876b528d385f1f2, 0xdb047b6472cd67964690d9726dc40f8236d06985a1070610f83690a28e420175b925e7a2af06d00003e4d9e800000e8194700000ee710a001abb5601302c28f8c0b0dfdc242090a20e1a3556590e67a0f876b528d385f1f2, 0x21d34fd800007124fc800007164fa800030ff4f80000c204f56016d5c28f8c6f801bc2437f0d161bf820ed823db23966fbd541b402bc5046075e686d0001875501602628f7def801a1a3566aee31c2437f0d0882c37f041, 0xe302c36472cdfdbef59eaa01bc24340410dfc34220610da01c040097c607c0f01b3e1021fd3a203a070029f53f20c0fdc368684210e19e3501ee620da2fba4f4a2011ee5f9f795ecbecc00680014d4c10080001e1ec3d800, 0xe302c36472cdfdbef55007010025f181f03c06cf84087f4e880e81c276010029ba8367d61b07b210870cf1a81b53134997dd288047b97e7de57b2fb303140000818a27600001cda0da0000813b0c20000b013147be3576ac, 0x2a88340a00001fda90680001e550aa00006a654ca80001e0500a00003e06dd120a0000305eb9b0368180002303af34050bd74406d02800008014cfbc503a8100000ddc0058098a3d679676fd8f3f62af6d6f80c21b7576ac, 0x42600007e8042400088a364200005353941e000534c82a8003566ae02c04c51f18161bfb966c801bb8030e59de3b6359edfb1e41f6d18ad55bec55a0440bbe0d320a40ce54340d979a085e006d3f60f88414eb726340a195, 0x1ce3985ac9f428003566ae02c04c51f18161bfb966c801bb8030e59de3b6359edfb1e41f6d18ad55bec55a0440bbe0d320a40ce54340d979a085e014d298051e898d2fa0b99217e058550a1a0f5a4841092130280001244e, 0x3cfe9fd001b619231e0e886107a192dc64ba821800029adea1900037470a160e4b49678f277e7b90c0000074190b0001c3895748edc4637c7080062a37c6f8007163b4768004281d46ea1542800001d1b42a000c3a13, 0x211d42dc92f01a003576ac02605851f18161bfb966c8df196406ef1dc1acf6fd8f20e7ecc56fbd542ad02061db1b6902b6834c829b6b950d08186cb7179a085e014d428050a618d05c8410c07541e864c955e5345b8fea14, 0xe1b49de29fb00a19dcaa14001b608f6c8e5808c0ebcd3140000813c02800009816d5dab355659147acf7df18161bfb966c8df00376fee00c3bc6c7ed820fb68559fb314811029a640c829ca8681b2f3410bc00288529607b, 0xb3dfa91910dbe868c301d43600001b9e4340036c717161b239601438baf76398a429b682cf7e06044036a180ce4fdcaa140000438fa18001c5c5872c0287175eec7429b74886f8a4e4f4fd9867920690a000161b239606f, 0x22055bc802343687802a2000000e26a1e00000ddb21b0000105eeda0b3df8181102ac868818232060000c1032060036c717161cb37f01438baf50a00a0080310d8bd40c07c0d8800c2314c68d203af710a000db047b63eda, 0xd6689b86eaed59c5c586fed55964a614d2116bc979a94548ac8ec473608b54a1dd30e8a80000f7f08b400003bc68ac001a42fb11d1522a0000d73aa2a00003cd21a400004390a2900000eaba2600006206225001b6bbf030, 0x90a2e08ba347d00b0af31d46c8251c00006a825048000074691b0000499d91a00014c45c8b8000e61e9192330000624623200000e29a300008a4d49621783e85e00002c04c0681438baf763cd5a58421170000260340a016, 0x648c74ae209c7a570001112b857000013d540340a016cb3ab35721401001c04be1035c5c0d8b0dfdaf4e2903440e7402a1e0467c0ab0303f7acd1370d453b7b6411e0450ed12a2e45451cf88bcb5e8c03d99e3508ccb148e, 0x77a0af000cb3aab566ae02c04c06a14010024038147c206f5ef17161bf8e281a206881ce80543c088119f044bb208f43b2ac0c0fda2a471acd1370d453b78be8bc4676bd181620f6678d448e90a2e08ba347d02e41615e, 0x4f5500d02805b2ceacd5c85004007012f840d7170362c37f6bd38a40d1039d00a878119f02ac0c0fda29d67b208f0228768951515c45657a6c9d5352a68b0a3867911cee9b030ea50ae00001f1911c000222584b0800, 0xd67b78ab2264520c3869fb2b954a9622a0f6420cf1a89c08cd0e48e90b11c8b9374725ad05a3c1704d91a63d01c824ae0000300380700006a4d89b000dfed044723c00044505a0b000445582390004449b93700003e20a2a, 0xb5e6788bbe826e0b1922410000d55a23e0000d4ad95b000860fd830a4e2a38686d47a000080031502a00011ed5dab00981601bc5c586c8dfc050e2ebdd8faab2ca1400e02004be103606881a2073a0150f0230447c112c3b, 0x31c8d01a242528fbcad912273980f9661e928f800035224448000189e49080003531c6380015c1508a40980d02805b7c226d547148877edbbabb56717161b237f6bdcb338119c8e90a2e11a034ed6a50f915b01c826bea3e, 0x2f80001aa3546a0037c110d5dab00981601bc5c586c802856c895b16831854a17c38c774be00001e718e300014c5f0be000d540580980d0287175eec79aa443bf6f8dbb966a96aed59c5c586fe4821eed78bb47d202be8b8, 0x8bf8b1b150148c001cb24548a0038da9848a0001ac664880036c07594490c0011156a904006f82200340a07bb5e57054229cb3aa80b01338bb1e93f7edba47b576ace2e2c3646bd31c5859833c2f817e442324781d11aa42, 0x68a53b5b4e47c000ae0a8453967550160260340a1c5d8e44293ef8d5dab38b8b00f76bcbe57d482918eca3848e0e447b419108d4df0342f80005358048e0008f6c8e58d41afa943d261c1a2d24868d5090f23aeb2922245, 0xd5dab27023390a920f4987068b484782c0e4848793507f8b2936a95376d3d27000529dada724800003c9712e00057006ebdd8e0580981438b35454229cb3aa888527efdb76a96aed59c5c586c8dfc8f8be4e04672151e235, 0x9abb74886f8151df914a3e25d6cccaa4e0f76bd20a4f5a43c01a1be529221af88f1e00035eec74243c928a521e0ee52a95d1e0000704d64aa0001a8f01e00001aadd4a400007e4f4a2003571e948ea50ecb5f49e00114efe]
private def sub_c_0_9 : List Nat := [0x6a604c080001f9492b000d5c0538bd7ddb047b560b0d91cb0e29be5289225115ed665d00ab5f9727646723e4aa00053018b0a8f8001112e85d00000f2cc57400659d540580980d02871763d522b9abb56717161b23966bd, 0xf67eabe92f1125d1135afe1a2240000dd5c0500b7173f55f56901329a4bd2a8341e47b9dfa444acac5092ca52a1c8c395d112d41af82c07257859eb31120000c5841660016911d390765a7360662605400b3ba822444800, 0xef2720b918165483ee208f3ba8a6441c1376000889722e4000889ce3900001a9712e20016915ddfd965241870680b0392121e4c9165aca4a27b94aa6dc68949dfb4f5ca6ed63a6e807798dd80029a0580980d0287178beae, 0xba8d3dae2b1452a00479536a322043089001abb5601302c0378b8b0d90052d9d7d2e28b4fedc43908a4181176932211a9be068704000895a45748e94d299b608f6aed5804c0b00de2e2c36472c0286eeab12fb675f4b89fd, 0x2e421cc0b2a41f71035a2906023e440830681c879235596a01221eeb4e959dfa371120016915d23a534a66aed5804c0b00de2e2c00a08937670497d56490690c38340581c9090f26a0d6565aca4887b94aa6d2db8d12b3bf, 0xb675f4b896d3f47f58e9c82e420fb5b2a41e430ddd560d677403808012165f081b0342f5cec1400a70400003ac66ec000a62227bcb680023a5336c11ed5dab00981601bc5c586c8e580516915d112656d9d7d2e27f58e9c8, 0x206881ce80543c08c111f088facc9795e2060007814dcb3aa80b01301a050e2ec7aa5abb56717160224f49c125e655245562bc93cba089001967550160260340a1c5d8f548780893d25336c11ed5dab38b8b0d91cb37f6bd, 0xa4e93d2aa4742076509b50486764000a6b6c9540011157c93c0003557a7bc0000306bd20e700006aabce0800cb3aa80b01301a050e2ec7aa4a53576ace2e2c3966c81124b87811ddfdaf4df24836043003808012f840d81a, 0xed6691925c40581f0180e7d2efa0559f29636bc5f2470007a4846aed5804c0b00de2e2c37f014d7a4bcecf6b39c89ad7f0d3b2000069c13d247b576ac02605b8b8b0d91cb37f01438baf763eaacb3558af1ce3de20cd7e0b, 0x23c714ffa294b082f05a091b6c765110c0e801c040097c206c0d0bd73a0160a6de16c90873a5800029a78a58000040ff9ff0007a7bb6fe02871763f6b63ac90160e7d2efa0f94b14122f9132570007a7bb6fe02871763d56, 0x6ec03808012f840d81a7e1d6010a470003c3576ac02605806f17161cb36408925c4232ceaa02871763d5223a534a66fed7a7a54a1033b35f4b69fa48e2ed2b9bbe1a16652a584b22f85fe0b3b200001f2b4b2000f4ed8, 0x38baf763eb3df02f92390c106c751b0b84243c928a4477a95d2920ec58962110fe7b222c462621160000c586118001e808b1160018ab4e63222f6566a118d75ab0cb1582b5b088b000382b92580000d50720e000e595d257, 0x445038cb000c74f920915a0032ceaad8fc36938595a5548390b84243c91aaca4a2910f72954a4959dfb457728dd0608c68e962111a150100d953246a889c560000bd4f8460000200d81b0000295585df17161b23966fe, 0x4243c96526d52ad5045800cb3aa80a1c5d8f5494a2d2db047b576ace2e2c36472cdfd558dd8bbe1a1665288b06c8a4560ad10728a440ce42629c7588b00003c758eb00091065bbd4ae95b166124a23407ec0396829cc28a7, 0xb88c79a79ff060722a68ab46e29c46280336d0c53800684ca8cd0a70003c35700d02805b8bd7d3f4765696ac0262c3966c81124b884659d5471763d5223a534a615cdfca508188bed6691925c40f88a4180ab94a4a1130ad, 0x1e4b2d652514887b9dae348bea5529256c59849dfbb95cb89853d56377c342ca0ca4e9611ba6211868456320638c9cc01754873c02f861116000561226a62b000396266488003962442b0003bf488959daacadb06901626d, 0x25e23359efe38baf76390339c20fb590c00e02004be1036068f80210465085380044d6bf8688c0007656915d1e1abb5601302c0378b8b0e59b204492e2119675501438bb1ea911d29a530ae11edfd5f4fd08b30e0d039212, 0x14e0d0560f2112001220cb59517f161b2c249456915d029c5cc38340e4704f7252596efddce34158b956662615800359ac038c2b0818ac0000d528103000382d80ac0000580980d0283c3576ace2e2c3966c81124b88408b, 0x1f8001c58e91d20036c11e94490c499ea2ea0001aa4926600088993244001cc1032060038dad3206000f48345a48487800006b034538002229dc4580023dabb5601302c0378b8b0d91cb00a0f01124b8841d95a422c9788c, 0xc566680008b14e94478200c56ab3151034ad9676c11e15748c886aa5a43cb01122c4ade1252fcc7e84f1eae026788f4217f2ea2906ddaa902a1c74d531be3f0c01a130a00254cb03000001a8fc1f8002140fc1f80018a0fc, 0x31baa90997514836ed548150e3a6a98df1f86002704e000138bf84e001914da97f00003cb31660005fcb364dc9881cc9b06d0103705e10ca46697ce8434388d701660006871d9a1001073751a1000139cc19a3340016c2f5, 0x266b831184e1bf28871c8117c371a0a741bd550270007a03786f0001c63b4ed0e3000444718e30000538bebdd8fab8df0db3df206be8df1be000537331be00053a511e080315903c46ab31288bc5495b2ced823c2ae91910, 0xe48486e0b2343a117e685c71a196704e0000d56f0dc00029d288f04018ad56103c4a13b408b259da131184e00029d288f04018ac81aacc4b84445a561c8440c6ed823db23966fed7bb1f55659c04488b324a5f982d681a1, 0x27c5c5801438a5732ceaad8e8f444f2cd9063497110e1a1bd1304e1969477f2527722c8d7d7d1b837cbe9f13767e8718000075906f80006a7d86e00006abe05900031bb23966fed7bb1c458a74ac94478200c56ab0c284e, 0x2889b2ceaad8e714ae23dd5dab38b8b0e59b204498d25dbfb5e9afc175f4749e41da40cf8a331bf2414d0e900000e8c103001c34886aed5804c0b00de2e2c37f6bd2987e91b1bb2fa3b4001114963a40069402c037576ac, 0x2d7710e418030a64ed58e3000444ef9930000d4ef185000444fb980000637966fe2068ccbac9017c3d06d9d82fe0001a8f41e80018a0f41e80003df5c2cc6a6e258b3aa5d40000fef8598000e3d2805888013e1a1b43080d, 0x4a29112b0e91644cddcae277e930719ef57ed2871800cb3aa80b01301bb1c0a1c52b88f7576ace2e2c3966c8112634970e926638cf4910e1a1bd1304e48832d6545fc58e64368611560c35ed7d2da5fca614d3f46ec071a4, 0xb769108806d0c2637576ace2e2c3966fed7a704e70343e220c76cb497229476800196945222561644ccf7bb95c4efd262bf6943a40001601babb56013e2e2c00a1c52b9967556c747a227966c831a4b88870d0de898270cb, 0xdfc050e28942a6038f89bb3f4590000356e054c0003539a25000244196b2a2fe2cdb047b6472cdfdaab2c9c637cd06514b45282503b22b6a6590a98760010a03b0760010a04a0940000340b01302871786a2602a32d6545f, 0x113cb36418d25c4438686f44c139220cb59517f16399b761b430eb3db047855d23dfc054748ed0ec448d41642fe6f82f987158a6897a413767c4163591c60030962c9452d25c8d02fe000890160261b430eaed580378b8b0, 0x196b2a2fe2c73238ebe8e90da18455830298534fd1bb01c690b58dcb88720c01853276ac7680002c04c36861d5dab006f17161bf80a1c52242518e80e3e26ecfd0e900038c0b00dd5dab009f17160050e295ccb3aab63a3d, 0x3e29b4b22332eb2403b1937df97d980df66a4e49f3346a6170f2b166a8138006fe01c8d86e193001acc5f0f40ec1d8003964c059000659d540580980dd8e050e295c47babb56717161cb36408931a4b88870d0de89827244, 0x6b038c768e30019155d8ed0000d7978e30001bd136f80ec0032ceaa02c04c06ec7028714ae23dd5dab38b8b0e59b204498d25db608f6fed7a443868ab0de89836830a46184272441976ed6545fc59849cc8e3afa3a476903, 0x1967550160260376381438a5711e88909dbe3576ace2e2c3966c831a4b8845af352d04a68a83ffb776c11edfc91065dbb59517f161b21c68ad4a11d48aa54e332ca9b404c8b53690d3d140ed00032d651a92fa5ad369c8, 0x38a8f7576ace2e2c3966c8112634976fe6605f515cd92f83b40015c1508a77c04ecb3aa80b01301bb1c0a1c547babb56717161cb36408931a4bb6c11e2116bcd48ed11629c722564a23c1001bec578465148819e3f0ed08b, 0xd7a6a49c88c2bc1ecb223390ad4e470901703f46a0349683f84800014c3506a0007a0178700d41a80018ab19cd43530261c5fc35f018d4000c67350d41b18eb01afe1a800214090120000ae0a84539675501602603763814, 0xdf1b77550160260340a1c509ddfb2cec747babb56717161cb36408931a4bb5ebef2b797c769a9120230af0a70f667919a5191d2145c1171a82e46b8000484454e8d400091065aca8bf84b162514ad6ed1498de2e2c396014, 0x968294000a74a28a78b8140ec2c3966c831a4bb5e8bc46603846162534824cf48e90a2e08b8d41722f00015c1508a77c659d540580980dd8e050e2a3dd5dab38b8b0e59b204498d25dbf915cd92bc5f0d48d800057054229, 0x1ae3605297d4668d18e962170a6a4708b00057054229df1b77566ae02c04c06f17029aa8e284eefc1db2cec747a2c3966c8112634976fed7a35c6c17d4660385e16253491065dbb91d2152b2ca4a22e22f83415a294520fd, 0x1ce2e34a1e90581cd4d161ad01cc006d823db239648e15a1ce51073001bf84d0e691c2b4006d823db23960730f528852800d59ab80b01301bc5c0a6aa38a13bbf076cb3b1cae23d161cb36408931a4bb5eedddf02a11488b, 0x41e8405e00002c04c06e59d55b1c0a1c52b88f44484eefdaf7576ace2e2c37f1033e21ccd4d27e59b20c692edb04783da9a2c36bd9b6b30585f91f20f7d084056c819ae2fc5680022244c56800d5dab38b8b0d7a5751a2d2, 0x4ad2d0720eb3a6390001112c63ac001114223900018d14e391001dac57844678cf00003c6a8d5000444930d70002e01a11ee2e2c3640147d084d2aa191d7acf6f1561202400065f412fbd1b0d4001b608f6c8e580b0bf213, 0xd5804c0b00de2e2c39611ed91b6251659d55b1c0a1c52b88f44498d25c13a93ebddfc40fbf0ad14b2385c0bc0687c43987663a54d9b1c841624070e3d42a7a86b8e49108a52cdc417c8725e8730006346a8f419e912ddbbd, 0x6e8354006b32ac8a4b10ad0000d471090001abb5601302c0378b8b0d7bbf84590314a050e29f1d5413bbf076cb3b1e9395c47bcb36408931a4b856c8e1700d05e0d463a54c398a43e43086d8d597b2150e229b881cc006ae, 0x22f566ae02c04c06f17029aa8e284eefc1db2cec72b88f45872cd90224c692edb047b7f6bd2067c452873683d719818591d97d048d4120fbc569c63ae922510d5452966cb19e438d26e21d849e84b05ad20e60007bc85, 0x23c2c36472cdfdaf763ca21aa6a6ab17d63ac91048d40585f85c0e71af205691431c25746a80001f4b47080014d3486b800d59abb551c5efc1d8586c8dfd965a08ad4532211e08e4563dcbe8d5000d0755156b2c7194a0ad, 0x8be3892920e1c67b9dae34c598492c3bfa029fd72b53c4c9883980006ac1471000db1abb56717161cb37f01438baf763eaacb26a4465562fac75920d40585f85c1871af20452061250384006acd5dc5c0a6aa38bdf83b6d8, 0xd5c75ce34a297233d225bb77a5fc45800d59ab80b01301bc5c0a6aa38a13bbf076cb3b1cae23d161cb36408931a4b88f6fe1161cca614d2107e86a8e16822b4df1d73d261c1a0f0b6bacf6f2d20e4b2928daf0be574792cb, 0x77a5fc6580006a30060000d5c0340a016e2e1cebeeaa0267142777ecb3b1cae23dd582c3966c8112634976d823dbfb5e94c29a4209788cd66054459c139c8d01a17d10755a514b953433cfea421965b8a18ad0006376472c, 0x161bfb5e9031b0360000add5c0340a016e2e1cebee59d5404ce2ec709d49cae23dd582c3966c8112634976d823dbfb5e9a91804d8e083419626841b1d39ca681b5af2bc8a4cf0bc90a45d921371aa000c6ca297233d225bb, 0x1126349707346a448be8bc660d659209426f5f445800d540580980d0287142777ecb3b1cae23d113b608f6aed59c5c586c8e59af439d7d15a355a08d814a152470b711655914c8511d6d4df0cb0e6003576ac02605806f17, 0xb8845cc920f4863390b08b00022c6c6aed5804c0b00de2e2c32ceaa0287176384ea4e5711ef2cd90224c692e0e68d41a1be351b608f57d1964bc0adaf11c0032ceaa02c04c0681438bb1c275272b88f7576ace2e2c3966c8, 0xdb047b7f6bdafa300e70cb10623800659d540580980d0287176384ea4e5711eeaed59c5c5872cd90224c692e0e68d41a234225df83b6d823dbfb5e9be94422d158d8528474a69b011c250fd1fd485558e420bdba18497c88, 0x1282b58e9f109c0032ceaa02c04c06ec7028714ae23d11222cd4eaed59c5c5872cd9063497073224250fd31daac5f456800cb3aa80b01301bb1c0a1c52b88f4276aed59c5c5872cd90224c692e0e66a0459a9b5f49d1a834, 0xec2c37f0893e3cb35e88c0041ecd42042e08084d48e1708d0458d411c0000c5691160036e9100e62240001842e1cc006aed5804c0b00de2e2c36472cdfc050e2ec7d55964ae23d1126349704e0e6448d408b3536bf7c08e, 0x9032385f07b3aa2f1690f2424910f72514acefd290bf46e3002f14a3c049d8f85e00017ad605e001664704981800001a96017e000b6e0b17e2f00023411622c0003524a2b400659d54050e2ec7a4e7ec39eded59abb8bf7e, 0x161bf8e29f1d7a40d4d65f412351f79fe0e42e34a48e5a41e8794881e6ff03d000d5dab00981601bc5c586fe0287176384e1127c75e98de59b232ceaaa4e7ec971a911c73839ededbfdf83b10363a3bae40ad1841f0458b8, 0x9c1cc30ededc1df83b6fe1127c75e9030bdd7198094cbe8246a1d77de7f839488d28345fe2d291c3cc7905e000637576ac02605806f17161cb364659d54050e2ec7a4e7ec9704e0e6187bf0890bc2503d05e001c5c0a076, 0xc24340470000312ec3e0001f41f09bb240f4000270160260340a1c5d8e1cf6f6df113abb56717161cb37f6bdd55964e71c10048d01a2042e175c52202004000c6eaed5804c0b00de2e2c3966c8cb3aa80a1c5d8f49cfd92e, 0x11c4491a87a06923a428a416e1f067a44b76ef65a62cc243402f000d5dab00981601bc5c586fe0287176384e1127c42f57d2a797df7ebd20615039861dbdb835577e31bb23961d738d2203d48e16e1f067a44b76ef65a62c, 0x69397c0cb4a6224e8cdb2922c4558e18864b9772f019001a8f2b0194a8d699493a336c280c8000300a815000d5dab00981601bc5c586fe0287176384e1127c75e90331bb23966aacb3df839d270c27ec9705eafa1500134e, 0xbe45298b0190320021401903200351314202c5c65353110c6064b621544099633003294ce833f0f44e83e30a032000cdb2922c1f03e000d44c498c3171924089d19c61cd2cbb9156381f0003636807983d000583a9dacb30, 0xe2e2c37f72cd8e050e284e113aab2c85ee1a89b5982a0da86055a2925baf4b82021346376412e0c21be711f1206150e749069c75cdf1cf2246a0c38341e0b48f18721e47b9652cb4896ec563b577e9b52b2415637c68bb59, 0xb76ef528e124a42fc9f0c00b8064002d22bbabb5601302c0378b8b0dfc2680a1c5d8e138449f1d7a61c1a0f00e42e0791ee4a2b2d223bf4a42ff1a2563f03003e0860f80000c5700f8001981d71281e8006aed5804c0b00d, 0x626e85e00063406ec702c04c0a1c509c227576ace2e2c36472cdfdaf7556592067c42f4e2e1a2ac37a260dbacd0c2290c20a89712d2e08084d019afa5d64807a17c2f16915d1d264df7e5f1be1f0521f21703c909244, 0x113abb56717161b237f6bdd55966be9fa0f48acddd5623bc34d4873dbfb836f5b9b906c116a943243c0a187a0015f4586fe2fa6918e87646942f6fedebae7583d0002fac90bf31d161bf86e05e0ec184a18f7425a5169076, 0xb5e0577007629a530beb240045f8e61430f83c0659be0040000819d0f80000c87a25e534a600dd8e0580981438a13844eaed59c5c586fed7a7eaab17d0ecc751a50b46c1850486d0ec0000c94d29803763816026050e284e, 0x26050e284e113abb56717161b2396659dc1b783086de1a0b4fd92e2116bc0a802aaca698e9fd2dc730a187c1e032c418020000340b0130287143d659dbc13b638890c21b4169fbe1a0649798dd5dab38b8b0e59b2097108, 0xd8e0580981438a13844eaed59c5c586c8e59bfb5eeaacb26340c94c0f44bc0108a0e617b868ab44c1b759a184520a89712d2105c2c5a020be78d4d5562fa73a85a483d2b48560f20040003b0190f44bca694c31a03763816, 0x683c1692ca1e49b54add40ec0000980201baf763816028714270899ab9675555223a1cf8686d452530a69a4b89abb56717161bf82f226e59b235982a21878ce750b4907a4782d25943c936a95ba81d80001813e0640000d, 0xd5dab38b8b0d91cb37f6aacb21cf868ab44c1b759a184520a8861a525a2680c8763761ec6301c1a43143e1590ce1cc0001601bb1c0981438a13844873e1a1b514802d7b3572ceaaaa4474a694cd5dab38b8b03481dbb59e9, 0xdfdcb36404e11200839ee0dbc18436f0d0b20b4fd87a34a8104307c45c365c801b17ae561d82200400043007010e7505086000815ca9a6414218000070100243b3e10341e8000181301d80000201bb1c0b01302871427089, 0xdc1b780981609c1cf8bdc9b23b2009800dbdbc406ee10e60000872909c0000872802c00030edddbdb836f9340db6477cf130b3cef9e7179b94977f6d801a04c00018ab403400659d55ab35701602603763ebde2e050581c5, 0xd8e27c4c0b7036068acb9118a63ce88bf000060668b700006009012000043ab8ac000062ae0aa000043a609f000040bc098001b7364715e240940b1340602c0447184b223800010e402200071204a0940001804a094006df, 0x58556c813e260175b3132654b88833d22cd6915d05c0000171702c13809ebd0bdc08556c8dc3adc561ff025e2514ec7db41680a09f1302fc91ef8efc63c69081290642935af23a4beff0c00001380b6bd0bdc0b70eda, 0xb8fb20ff8ac0240000c14105c00001016d6e27c27098027b1f5ef1702817b6d6e1e042ab6405a1587fd14f89024300428b703206c0d1594fce44c7f7e2e0e547402244a0b8571a23d80d041d0b174530569039cecf82a012, 0x194000732b719432800003be8328004e2d667a4c38345a42d9188dd0e43cae01ee59eefc5b00006a46064800007c1c6100001e0440880000772c6000009c05b6a6e10bc2e800010e962640004e02c00b5b81201bb878102e, 0x2460c78496cdabb6a91ce20c8008098163e80640889815819d149596ea2dc0d1fc543c14610d218a08c7abcf87c1ee7394d210640a70c916c32a440cb0e023c698cebb01c00015419632c000352226dcdc60b196000418ca, 0x87c5bc3dc0516c0000c07f0fe00009099dabacc4f84e02c260010131805b091ef90620476d709a467d2710190e1c7429905453c146c9fc2e0e4550aa803d0d85722c3d20d05a87000003c2985300027c0909909dacc606f9, 0x3a2365e4aa10450d85722c3d20d05a81200003c28851000008098ba02c094386c70242644ff17b1c7ff6a84ed7a17b6d5239c47f0fa229e05acc4c07f1a4e400f8232b22d80621b2461643208180a520fd12fafa308000a1, 0xb230400070e76304610c1000042578c2001cb0570c118200008451182000078c115c00042f3b452144368700000080989802c1384f812daa2645d0250e1b1f5ef170bd63b6d1ff45348cfa1fc9c4aa0610850a22dc0cf1d, 0x1aa000080038ce340000189be33c00713e4632836a1845230865f1819a0000812b19600091910df164d130141940000c29e19200009f3be0a214380c10bdbf81c5c5e26220368c10000400c03807000042f0218286036ef9, 0x205cc6c0001823576d7020fe3638b8dc195be42c8d5000328368ca000861148c21b8000608131aa8237f7020ffb686c5c72d87fc2c8c01941b78c218184360006b3132301136f91b00006081319233467efe0bdaf4068d0, 0x19fc8ca61083f438e9adc132a0d2848e41d2390000354c83a400018ab639000024031cc87180001e1983300009ee400d04f0000402784f00002806033736068198000300cc19800df04409183d27a08c7080002065c6e800, 0x34974c36000a6b519150e4000008090d5da804f7085e2f636060efe19fc4c368a822038419ef81929640a72309e08c0fc2e79e63c3602187c9f8658dd246558330af1c8e50c6a9aa6b51871a2a2b64286f97d0d80002f6fe, 0x263046aed4dc23602f6fe19fc8c362181d7488360000204687580000404c090c11abb876a05edfc33f91f132f63246c06d2464437c0a81963747083309e07c1082379f0f8c7bcc0341b0ddc050171a47218d728530a691d, 0x2ac4229a8faba6474853d41f802d924100f17041a0fc000090bb0fc0013738986ddf02880a1a43026ec335c115f4247d000014031cd8f5000040510a200007c7703d1e80000f81b7203b8001fb431b842c8ca1da00009002, 0x2b63f00000f85e3f4000020d9b608f5253ff4890c0129b9c4c369103f604c708d2df09645117b7220687ac3e4fce50a60fc1c63f00014d298008366d823d494ffd2243004a6e7130da385546f84b22880a0131a47ec669cb, 0x43004809cdce261b77c0e14b2288bd8ee7223f00e8fc000008366d823d494ffd2243004a6e7130dbbe12c8a22f6050098e11a4440fd8cd3965593f391034aa07ac3e1f86369ad461c86a0854691fa5f4058af820a68718df, 0x73848100017a008366d823d494ffd223f6860e58122ac04c886f887c3f92c8142026985a01a550f70c6d35a8c390841a8214ea07e97d5342bd8e95b15a7cc7f0000070dc80800030043c88fe000008366d823d494ffd22, 0x5b608f5253fe72cc6d351c8420cf1a8456294d61db38879c89800007e107f0001f9bf8361cb0042f4c50fe00a3848170d2def147e0001f81b37f0bd31400b6c11ea4a7fe9121839604c690fe205c34b79a61b22d07f000, 0x46698725a887c24406142227310d618d0a9518f39d51c80036c0022985348ed4634e4541a075ed6c9089800dfc00b6c11ea4a7fe9121839644e62542298534840e4b72454979e832a1d6af7526483900000f8ac454006fe, 0x2de3f08980400a0f5e28231c80006c8b4014699e6823226002929ffa448603696f03e06c1e8f51b2f347e0000041b36c11ea4a7fe912181e87ece58122ac04c7e6d4d7a32866845e1a5be6e0d21fd49f7f718df036550b93, 0x810ee8fd14c29a4588c53c2114d6dc97132ba801f800db05f47bb24d280b0bf1c799446000259e300088555623a4befd116001bf85ebcf3144540001007e0fc000020d9b608f5253fe72c09013a44860768e4e0a21436f0d, 0x10a52c4406de1bc147271df261b08f1a59ab4f01e9081b23d5c743b044458000103783900006cdb04780900202672e929ff2ac3903403f2762a12cf181b830ae286d3f68f476f0de27b508a81f03c06c1e8f5314f34d301c, 0x15c5b02c9fb22c06c0d11a7220181f8000304708d0000041b08f03fe7804b9614b133644b67231601c0428881c9c776c01322c8b0f4834230e39ea80522c0001181d07aa85540b52300001f802025cf3967231601c0571fb, 0xd81b00000fe6c1b00001311c8611488815c308567184b20fc0001311c27c560ae060000010130240ff6e6c8e2bc489a0250602c0447184b20480001200404c3611edb00ff96723e79e4ca58b01322200a70510a1c2c886d, 0xe27cb36c11e026238a614d21003992535b720b0b88ac22c000531118162b0000a5d7bb1f966fedb047b7c718d6661c1606c9aa530a69086494d6dcf5232a1b000034d7bc635980231a5f69a908350718e70b83cf7ea47161, 0x87c1b3b58a5d8f49f966d823cb48ae9169aa6369a99e35034cf3dfa24ad185698501c498001110313cc9280002401c040097c7af40103f0a854ce748500397da73491a6fbc4b137427474160d3000005bf0010000081f86d, 0x46086e2efedf2165f1ebd17b0f8d419e28404c471c5d661eb8986ced7b1e939e7bf43dc928ad68c2b40001201201c043e10349640103fdf01b7ac023037c62e2efe0425080988e38bacc3d713df2165f1f0d0907ef5e8bd, 0xdfc084a101311c7175987ae27be42cbe3e1a120fdebd17b0f83676b14bb1e93f2cdb0478c6d3533c6a0568542a673800e5f69cd25f78964724dd09b240581500000207e9677c06de1bc60241fb024024040077c206c0d758, 0xe021f081a4b20081fef80dbd601181be317177f02128404c471c5d661eb89ef90b2f8f868483f7af45ec3e0d9daf63926d29dd82a4d52985348b324d2e0b056800024024038087c20692c80207fbe036f5804606f8c5c5, 0x26238a69086494d6dc82c2e22b056000024024038087c20692c80207fbe036f5804606f8c5c5dfc084a101311c7175987ae27be42cbe3e1a120fdebd17b0f83676bd8fcb36c11e0a83de6a9e729ac90160ac1ee00009009, 0x4606f8c5c5dfc084a101311c7175987ae27be42cbe3e1a120fdebd17b0f83676b14bb1e93f2cdb04798e8f7d282b26a98d5354d64291633c6a10e2091a7560560005a48d8ff0721e4345fe48e1e64580031ddb04780103f, 0xdf006c0d07ab8a1203691edb1bfb961fbdf3c3789859eb0f8c10823d8faf4a15274362f452c3e0d9dac568ac7de5301dcd531a1529ae9433c6a069e5f3cecc1f91c41700042a000024024038087c20692c80207fbe036f58, 0x4474f9160000d74f0f700000e948d300006088835d982b400003da42b00003007e04c4700901001f96723e791a35b8ae9b808c8f1fb10b6443696c0b2469cd9f900a1b00000207e04c47012012020039c54b2f8759f18, 0x601509d81311c0484c8140d9488fd8dd07e024040073963b48d39b008014fc8230440760cc4a8771ab9df18dfc2881b101159c36040ad1a6475150f722d366df0a590a497b59e930e2c4163500d8001a735556e0b0c3925, 0x6f9493800e260440880001006c0d07089601493000030664380001b07fc1f81311c1c06a91edb1497967239b81b0000020262380900800e0c02a0990d83046a876da9b840e81a0bc34f7f71319e150000037d234c00002, 0xd67be3c487603a0700d21a80a0103dc3425c0000480800e04f9df0510a4acd53fad6607c10823f130150d87b0090d095800036068d692b00003c0b8170000435e1280007fc0480800e33f9d88505372428823d6649c93800, 0x9c49808927e584a04f89807e23803817db5c249592ee2fc62e39eb180560ca4e224608c1101d0c8e8a040056c91b49b4e723a4de9313a352048000358a04e80001801f5209b8000304441ac6b26c000971aa25c00004007, 0x29452c000182aa5280001009a1340013624e150b783e2820000815027c0000873826e0000821d26c0000822124e000081680a8000010130a836036016025be78696f0b23269382d407acc0900000404c090543fe36036016, 0x2824dc26ec10a96fa9618d3528bc2913a274000078520a40037f1e9068b484b0782bb774aa000030624a9800030480900000305a8a800002009c138000245040113e26fbe0a514e000048a080227c4dc9b12702c13826ef8, 0x2c00000c56b2b8000a70122820089b13727c49c26efe071c5f9d8cfdbc52f9e0272a015030ec1dc04807717bde3b513f095dba54cc7b950445c101028e7a4e83d95b0c73f41a22f2981e0b8b1d27400007c092b600093936, 0x4e5402a061d83b80900ee2f7bc76a27edba54cc7970405b7caa0c30a4399ca822051cf690095274570add2c1fa6354d22f9fa6c08916029a589921fe2c7a5109e3d5a468c9114312a00088a652c60001aa9b2c40001aa22, 0x27c4dc9b1270a853826ec1dfc5ec1c73be79c5c67827de3b7f706dedba1879e950da8480a98ee4fc63cb82022a830c730952255191f98da5825400024ece4480001224e4d8a093729c1377f00227c0e39d8cfdbdc5ca5f3c, 0x241509b127a3e008a5efeba7b049b89523c4836c14127c148d989b0723ec6314c29a0280602834808c9d03900000dfa13a001c5f9e73b2f7bfb60895db0478a58122820089f13726c49c2a6dd0c254c91000296048a0802, 0x2740038c002025cf013f3dd83c5edf17bdfc2576c14b26c49c2a54cba6634c0d1f27528c5d89b36626c0071800404b9e027e7bb078bdbee762576c05426e49c8f136241b50910d2dfc52c1cab71760d24e0961a37549d000, 0x4704092800e762576c6c10241509b92723c4db8b920e79b50910d200409f9ef182f7bf8a5941b7c26c9d39103a06a1f00a018868fa923b2c4747b916728494be89b0002576c0d200404813f3d27c49c0f81b7260a21a01d, 0x12bb63608120a84dc9391e26dc5c9073cda84886909b0f6494a0f1900409cbd94b03e06c772026ca50e7e90825f640ad9e930e0d0a70cee80570a7000031228ae00001edf0a7000021258a18000245040113e26e0281401f, 0x23c4d89017bdfdb60a59410044f8a98eedbae446901d24a56c91000da85ef7f6c112bb608f01226e4d893854e77cf38b9202443484d87b24a539c895b03a26c00095db0048a093726c49c2a39182006805bc22b60037f73b]
private def sub_c_0_10 : List Nat := [0x2f7b60a093e0f648b8ed202464967e9671b2519c714c2100a1b8bc3044f2805a250945c42db1dba65391f8fd32a320250003c23fc6410ebeed4d9a1e21900005319829c0001a85b0b60000c15f24a003608120a84dc93895, 0x1b040905426e49c4a91e26c480bdefedb052ca080227dc742dd203d248d691252ce364ae946050dc43485b0002983486900049c2a71d4594b02d800d820482a13724e2548f13629600b7f09bb8a05090591e24223c4ed4, 0x245040113e26e4d893854137716c8f891100538912009416ca98ee0a5b777c54cbfc34adf18d25ee5025000d820482a13724e2548f1362405ef7f6d82965040113e2a63b891123dbbbe13f5961a56f88eb94352a6829052, 0xe861a400018254148006c10241509b92712a4789b014240220bdefedb052c01027e7bc4a905961a43b8910524fce46a35d30346342d98128c1a41c9f315e0e40001801e5e43480006a6dc2d800da85ef7f6c112bb608f14b, 0xd822576c11e2965040113e26f74ecc46a016894624fd298534349a41284284db2463c538e40fd459c9c4a000d821e06411268c21c7e80012e1ad098c80000536091e2c626c3adb84262c47389b0004451189b0000901a818, 0x241509b92712a4789b014240220256df2d9b50bded82965040113e073c7690110e7a148b38d928ce3950822128311161e90684601c8000244d8938549ab47c8e8c4000048939362d81538ed20e7a4400a088dbfb50bdefe, 0x128000256df2d9b50bdec112a4780913726c49c2a002110050900390f62538ed201fa4439e8802d20e40018d12bb60091270a8e455081b100519161e90682d44000026c49c2a5201b24407e80002400813922e24250006c1, 0x940508d0ff052630a901f04208c3def87526f4021f987c5b3c483900052c091410044f89b936e77c60b28ff00052c091410044f89b93624e14c24027e2fc60a804a00052c0913624e0082516c0721204a71807200001dc3, 0x44f84c85312bb60c91dd2144280001226c52cab16c24e0089f0990a62576c05431c584ead1f352cf0c91dd214438000a6a9e428001118e23fc0000ff18128006d4dfdb044a91e296048a080227c4dc9b12707201c04009, 0x480ae2da0630008fd5bb4121c0036a14126e6148c1629fe4280001226e4d8a59561fe0089393e13214c13f3d095c5f916b3da85042a5be21d3f4a611da3e6a48535f30a460b14ff1fe0001aa8923000009136296558b6127, 0x7520287f80012bb608f01226c49c2a00400a465e181a1f20000101224e4f89b03913214c1394b2ac5b025717e45acf6a6fed825049b8070105622f0f904407402a258da3fc3d863e333f4a612f214438f48341e0b49650f2, 0x2c40d11fab7b7e4740000202449c9f1360a609f9114126e1ef8ccfd21c420979e90683c1692ca1e49015c5b421c0003180202449c9f13607226429827e7a12b9df22dbdb50bdefed822576c11e2824dc290d2274e440ec34, 0x26a3fc000181ac358000103a83e40009523c5ef60ed807348cb614b0244da93efb1282080a063001b04a58122820089f13726c49f6a039d6626425156e4414cb60270c63e47f87b21dc667e90825e476c6839001cf78b918, 0x22052c4a91e2f7b076c039a465b0ab6dfdfc5049b8540f66307f8fd71c08c847050503160e80b2100000900227c4dca0efe24e1ec9b063e7a3e79e18c12a478bdec1db00e69196ce3a14c440fd221b7c2a16910042000018, 0xa0140000c62441742e80014d0f49100002449c0113e26c18f9e8f90a6220880542962548f17bd83b601cd232d85589b94102835b8e8ff71c08c7eedfdfc0a062c1d0164380001224e0089f1360c7cf47c8530282238ef3c, 0x4608887705100e46a94d5e4e3104894c29b74ecc46a1361dc05b2463c8943c07429c580e411210ed1835a194262c50b05d018141d982bc4648853e384a24a815800222be895000488ef4d962c2440000782b0560032b6a8, 0x12bb608f14b0245040113e26e4d893ec12f60e69196c2ac18c8873d1f214c0a0d60567d0158000244d82a14b12a478bdec1db00e69196c2ac0089f13724e18f9e8f90a6050a09101ac3fc4471de79b7f7f1081fae3954144, 0x25af409000030fec090000040482a12726c4dc9f1412962548f6d805613759efbe31be0241021522200a039da9c16c79201b25b36fd20e7a3e7967931fee381182818b074058020000400c13ce41ce10e8090aa4701c800, 0xac8edf0a849c9b93e2821548100d111c176c0d91fee381182277c17400010e6e15400718df60fc36f0da4e7ec570c20a0000ab01226e4f8a08f90562a79e1c90240000815a0560000480800e0fdcd86d0360682cb9d, 0x78e3a0c53cd016da00e183774174318830e81e0000db64c398ff15cd282d43a0000e47a4782d27f8b28790841f05443186300000e828630000d0418db64c8d82e8000bbc5c0a0940aa140280002ac3037df180a00ac2e85d, 0x2e1c4f868860ba1740073b2045040985edb04781f96f1eaf1c743cd0160740e0d9306da1dd13bb8a174318830e81740001b034e44400000a1b876a10228204c2f6d823c0fcb7970e27c378b814091714fdf2c22a2180d8f5, 0xb0218c000189ea174000020a1b5370902e1bc4cb79412e004c1f85e23db603c0801ea177960e415c365c71fb044e3e1d98da79356a122aba71a8c0a1c016894b89c4ef3578280000a1b537090228204c2f6d81004781f96f, 0x8ab0120a1c27c9ec70d04181380d0260fc8f6d80da3647e70de2644f6a70520880c2ecdc726348c69a72e208ea14c44680d031b6834c2f83a078284160f931d23e0480003446803bb591f3e41e0000188141d000018, 0x1a61e80018d18d0d83d89e4546eccadc44382440001847621c000cbdf61b442061111b603e07a0325c033bcb2b20686287a0000438f084000048b66f90a04dc1f86d02400018902d67c635e850b2247828000ab446cd5850, 0xde00001d7112a00007914122003576acd55b6b849371da1b4580610f401c0421a0460746287a00000836861197bec45659d59abb5515615c1ea91cce31b548db0849aa21cb88880a4348b810c72617c0eb9503c2440500c, 0x1360000813012a0000c21f0f400001012d545583f6aed599643d0a906240837efb295af44205424e53c8f6d8dbe724e10873943f7c99040362446918d34e5c411d4235c8d01a1d26d06d831a9418c2f8f907b30225684078, 0xb5707ed585045872ccb3c37551562de1e82cec70d080c0684407d3176c4ec3f6634d397112b5091a034dbe18d4a09b00e02004b9b23426c000020688d02272c98a636620d91a43b9c98236d06985f0740f07c82c142, 0xbe075b40ae3ea0306307b13d55a94012000008439710be47c3f6ae15c6f9a70b34bc2b80000223efbc439713f61fb576acd55964ca93917d6e43c0bc46ab4b300f24259856574952a9b5aa0ae00001c04009908f840d8a7, 0x3487bac0230f400003005008811e282303a0f72c87ea4e1bc37800007e483780000404b2ceaad59ab83f1560dfc34b78592821e85872c13749c839fb07c1f09d8861281842f08799c634b8d529aa29c400d22e0431c989a, 0xd11a2420e80ec1d8000042976c11e28396409ef90b25bf89f0d0bb338b8ea032b6e4cf1c40022e01a76b12e84c163364165ca9e89700025c5cb4212e000b783e1d62680016fe1bbe40300500949cfd83e2762520981b, 0x2340120c8210470f8a1097035b604a834ed60ec4dcdb3ce8700ad3515d21cca893162d6509a3917200088a69162000160ce126d6458a4f12600001dd11620000c48b15c0037c859da85072c8130bdb608f1711a94d4d409b, 0xb22f0621c11716e4009c4178001a733012c638008c400000b8c6f92ac504b7f133ce054e08ae90e24c5a8e7178000016f92ac04b8696f0de01c0407a0b3b50a0e590261784d1fb1c9c4c1f93b2702538c00500d1080d91e, 0x25be78696f2ac1bc038080f4268fd859da85072c8130bc4781ff1300c0140213b1291089c71803646a0c8210470f8a10a51722f3a90c43822e26ddb90027100080006a9a062000e305072c83fdb04784d1fb12a04f7c956, 0xda85072c8130bc478ab16fe1af8f8b814b8b0644a0210470f8a10a5179d48be8c438350ae25b94542e4000021347ef6c11e2839641f8132dfc4f86ef903e0780dc198111a8fcf3be79c5f8c10099c2b4c6a2aa782b400002, 0x2ac5042c96fe27c340900600a010378070101eb2ced40260fc2f11edb0268fd8950022b5f18b9e2e0501a5c58322522172c04208c0d43e28425fb583b13736cf3a1c1620569a8ae90e65449b594268e4008001347ef7c859, 0x9be786f132de164a0956003e4f6386801a1101f11edb07ec4a91adbe0ec1182203b0ee1673be301f82ecce06d1a8b8ed40f4634008000d011363f93a853103d22ab7c1e8000180480d78807a000f54fc808076000016f9, 0xc20480001200801403001063b6b70f09e044dc36a181102101f8cb38a4b609eaa0fdacc0401b0340a9100010000040900600a01054831205acf8c6d4d7a2102280d0da07c0d91e0a849e0c919d5c3d81880000404803005, 0x3a0721b1f51b46790e6a0d26654f4a0188fdacb922a66d5490684400006c0d0bd828f0c0483e0000601d03a000028022060760000c22406c00000ce3db9cf40905424e4dca084d205acf7ded4d7b482c796c00200047134, 0x3f74b00a4ec2e20e83f01210c82853b6ddb0f146c9701d008a1d9a845475cca8b8b9022cc084d000008ff8d826c1b01b1070740376c03e3f68a7576ac9b9cb26298da581ee761710fdaa8090a100e02004be17c70500f81e, 0x450ecd422a3ae6545c5c8116604220000024d91486de1a5bc366aa0b2360ff83620e0ec22014d8e0e80904d00c1be0a008034f84268000040046c1360d9aa91486d2dfabb564dce59314c6f0d0b27fc1b10707611363d52, 0x6c0e883eaed59373966aa0b2048220680f84ec1f08600c1bc038087c2110000020024d91486d0d9aa82c8d8e1a7fcb783620e0ecfd83ad5dab26e72c9d81f8094c5088634b8ec7a595482680734c1bc338d92e08507427e, 0x415aa82cc8401036483b6d0760e83f01210c5c1cad52219b60110418766a1151d732a2e2e408b3021a0000011b04d91486de1a1b0ff96f06c0e883eaed59373966aa0b20483407c10c134000011b04d91486de1a1b0ff96f, 0x6c41c1d83ad5dab26e72c9d80482200b00a82a4200809b3146c9710d1b1d019a701a8d01a074db062831bcd6d01802c0be3e4110000020024d91486d2de1100284d1b1c34361ff06c7ef576ac9b9cb26298da593b0b880b, 0x9a16003808012fe80fb9d43c014268002dfc376f6dd08805839ebdd8e0443f8980c21bcb83900b00036f6dd08805839ebdd8e06c0d07633ee542680001e11c23800020130260000040049b2290da1b3550591b1c34ff96f, 0x2bab48268000687b42c000005b836fededba1100b073e2f644088aa0c22603fcc531baf76389f08fc34b7d2c09a08c1101d0ec67c860ee4fc2f61d9a83ae2e01a1ed09a0036f6dd08811ca096f02c1cf8b89f0281335e811, 0x1fc3af570d8a44180006dfdc1b783084ddfc1382c013b2209f9e04d001ab8a7cdc0b000001061dbbb7b706df0882600b09f0221fc39cc5d8faf78b81431a2aac884c09bb689b859a473b01518f0b44307727e0b0398f61e9, 0xe31c5c276fed8202004c5e234ec6250050d00038c73c04e13836259277bf81fcdce27b60199580ec0742780000463f6c02707f314c684ed83bfa6e0cdda9c4c36f022f63d0709a006613c19800e31c5f9e04d23d3886e8cf, 0x19a4ec36ed498a440c698109e254340f41c234837b91100e503b81d5503d5efc3e0b6198ddc10e322c405f797a85c4573743e62588f8c81f4d4099073001c4f8104e0cc2bc6f9f3b822581a0660005ef60a7e6ea01037800, 0xb9e6aee2fbfb2c82edb1338c6888221c60270a32824dc2a07a0ac21cbdec12403487f8321dc701c80922b2f20119c48201f00001018e1e8000100ac15800002e31c5f9e04e2f7bfb6084d04e0fc365089b896781713, 0xe31c5f9e04e2f7bfb6084d0e7967570870ac28ec78fe05c1e89b941221b604a4ce110634b8d08302cc03e1581e222e9318b36dc6651961124cd83c8936554c83582e000444c10930004441aa3a1240003da1ce3251fbc88b, 0x2f7b049f8d27b8148458000460741402979a1f0000100f41e800594dbfab3574df259ca03d000b23ab8a78b00e6000ffa29b221602c00009db076a9563fe4d9148950c00002717bdfdb078b86005c558ff8d83d60b800002, 0x2824dc2a05609a21f2c97bd83338c69719ab5483e08b3181ecb0f271c647c4b097b721ac3c800302248d83361701e449a136541ac35800021d084b800df6636a91956785d04b24f472486a9896000444cb09600000a6718d, 0x440a5b493f0e80000104627ee55b481e0e80001a23400e0201481f042118fa874034118000100d41a8006fe0c1ab8556592f62584bdb90d61ac000182f422c00002dfc138170600b02204a6fb1081cc3d09c221ab8556d8, 0x380f08058c503a071ee06a00000b2c84e1102537d97baa46d8426fe0f4270884d50c1ab8556d826e1502b087d821ec4598e2c3c9c7191f0d61a83a5eb02a6d23e86a0006382717bdfdb04b30773602e03a0740000083a023, 0xb8001293b9138440a0937d5c6327e90f11a42d2685c9b03cc3a0770b8002cc8e09861dc004280e81d0003141d41d000079dfc138170600b02204a6fb0e61e84e110d5c2ab6c14126e1502b6592f7b042686a3184fcd2852, 0xb02204a6fb1081cc3d09c221ab8556d82824dc2b17bd821343c86a31a8b0f49870683c169072594944ae8f25966c62f8e24a47b9dadbbc6933f163b977eb9698e265b61703da9a1666a45c1c1b1657247db936c37926877, 0xdfc0b8300730f4270886ae155b60a09370a81582c17bd8213444084129bec2e1250d4480b81c06caf08058c503a071cabdc03c6343a3693d261c1a0ce1205702e00006bd043a00001002414c4237a1a800002dfc13817060, 0xf6638b096604728c348770d66ce628b808c118000030ee1dc0071be8e1dc00002dfc13a8409c220183570aadb05049b85410e5ef6098d0e83be629e930e0d0e12d21d2358c615dd7a638b08b366c2e03a95c0e80000104e, 0x200600193c13844357738e1a6e4aaed8d54874ab14fdbe2ae710320100241491c04208e2c8320000082682edfc138300580e61e82e074a10270886ae155b60a09370a815843e592f7b040a094df7310e15523180a4db1d5, 0x155b60a09370a8158268870b05ef6084624a0c8a99c2e3a0c80009c2205049beae31854835166df60c8190000300409e72013844357738e1a6e4aaed8d54874ab0ab9c419510968cb20cb7f72c0724fc9a94071c08c19000, 0x9bab84387a1544dca089cdb04402e5080e80cb5e8390100246b18c0524683e1660427d419000221ab8556d82824dc2a056cb24807f9c2381c75e10670f834805c1079c1ec1c800005bf82705ca100b8300730f4270886ae, 0x79e16c331bbb0e87058db932a905ac85600002004c5e235121d880508c0000104edfc0b8300580657140a0882765ef6084d9b82a89393728209f6c71da404406b1200a4e38118227780e400002dfc138170600e6160bdec1, 0x5c0001704edfdb04268600b00cae293b1100501cf02e27c8c9f06ddf011819856064000016fe09c0b830058065714445082760e791cc53026349f7130dbbe0886c119bb53810142f61347a0e11a41bdc88801eaf380eaa8, 0x56611800002d5dab2766d5e59b7a67171133acccac474556bc98beb0be90a3f4881d82d473839000cc3bc9951188c11544706600357713e464f8088dc0da1b37c0941440c80004ddfc1381703223c374828cfd5c4f86106c, 0x7215a2385c2bc233b5a5e13c180008000313e0300000047ed14eae26dab276241470918b69c811e162442351060d02e00001e5242c000005b576f4ce2e226759a2a1ee11ad79dd2641586b9720ac000530189f215800111, 0x31bb608804d1e83846918a7b86980d0b40240000804900c000010013fe3609b2290d804836eaad59ab83f70d2de1666e4ec06dcb08383a3f60ec226b3dbdb544ca030bd3384318d2e20140313d9ab5481118a20002019981, 0x30c9f8ac8803065200e8b680a4240607b17050ad40780740009712601a000031360d80180002e003be0880322ac2a0a18940280187f16f2821676a09a1600341d8dd3f604803808012469f1b9b03e0160c80600000b964c5, 0x13e2e83f8cf1b809c614c53fe6349403a0a205c06edae122dc7a05a0345645f8c51806977d8060000080304d17427c1703202c1fc611ff2501744c0dc98a5c4c682719e4437c0fe407af42f6da0b3df8c785b01a3d0708d2, 0xb505083c0490000409204400001b2cf0909a0b81901619fb682d07f036068ac8c5083be0448c031e6182080009a104420802e063c208000042601704d98a2fcc68c034bbec2080008217b5e83a0000081703209a0184c016, 0xb4104248b70328a4423c20cef2cb800b04208c77c0531a1ede704100000820806cb3c242682e06405867eda0b41fc4f8980ba4437c089088302c60cc31e3bc2debd452348c30812e23b9c681d2125653f4051702d83d80c, 0xd4108001113b81a8001118ba1980007b45417e23f793021940001025217c0009f1301464fc9c0be2782880066027c8486e267bfc288000200801000001001c3821a03a12400002e13b682682e0640586787f13e26003659, 0xdbc2e80b6b3181af42f6daa467fc181b60b3c5c0885d0ff338b898d19e2644f8980460880e900122ef80400900a144ca865e4f2705c03452810a23981ef27cabc9332c21994b0420004473f0660000c38b899d661082b866, 0x3fe0802885bb18174b898d181af41104900a024046da1301ee931b63aa10a4e103212598cac470a4000010010220583f89f131acf6f6d51322ea670c031baf66ad520bdb682cf7ea467fc2115825a348293dc0a2000016d5, 0x1c0005310d0e000088ee90d60003d99e35017c2c06a001acc4c89f3ff63017659181af76af09db426026d26e4e6d82149c2064245c034529dacf90650000082682e0640583f84103a1db6accee13acc4c89f00d964d5126, 0x1c000011a833c134170320ba0583fed599c5c467a1c88e03998349ed6774c380e000008d404d05c0c82e8160ffb566717131a01b2ceb3181af44c8cf13e261f58bb01cfbc98939cc1203308b80afd241a06b3e41c05249f, 0x20444f8164522204203f0fc1081501b0b4e542480001e12c210000041340b04109201404808e120b8190cf0fe27c036590ba0880e876d67b544c8c099c6ab5e98d2e2498ffd8c0404002885b0a417c3286a01c8ac81842, 0x16e108000029abdf82ceda0020442e8ba0a20583f89f13171c601ffe300c02103c1100d021cc516ea50038080121d9d001c00801422c0503e0784596186c0994b04b88e654e1912c164cc290003027c8331330960002ceda, 0x780d021a940e201c040090541d90d01c0340100284580a07c0f1613ab0d81329609711cca9c322582c9981c001b680081602233c5d05108406c0d0760b4e54210000b3b68008ba0a20440b07f13e2602971702810815229, 0x24c03800041e120181704d01c5637d88a038038000510020585d01c08e3241681c0000080081602233c5d0510fe26024cc531b5480e01c00000bbf059db40040885d1741440b07f13e260216bd10971c604c59887ff8c030, 0x1460512c9ff38a0d8fdebd0f68a80e21c88e655273304902792f060038001151a833c1ec00ef8221380af0330b06062381c0000181704d02c0e82c80e01c0000713701c0004f81600d9641703209a104076f8089c88d51ff, 0x77c11027a0884e0a3028f840d805cb280ce298daa4964ff8363f7df844ebd14a0a98eb300672005c0347e4a501b9f2054000c0f6b88e61c8b1dd058d401500032acc02e0260000082ef2cdb1338b8e590024404e6f8, 0x3fe0d8fdf7e1148a75e80701002453be100a4f41f022200072d782605406cc0c473ab3801c85603600000ef82204f41109c146051f081b00b965019c531b5492c9ff06c7efbf6bd63acc0198bb9002e01a3f25280dcf901b, 0x757c070000040b82683200d96407001221be04e0a34062c35e814e58964e2a29113dfb6c03b99c6340d98a34a4f4d33a21000180000200d9641700e003be10191013828c0a1c509a0c85872c113b626718daa4174b8a59, 0x240036fee0dbd6440700000413417006e79c5f8c07e15809c6005d07fb53708d81744042f03b01c558188a8a453708f70d98a048fd98d2e201c04009a84f8c8d01f03c8280293d15b1a8801a74548d01a5be0c6adc03000, 0x55800ec10100248d01b3f20140d800006ebc0d80000401842801dfdcef5606cb8a4ec1f86d0b25bf89f0d183b608f17bd83c141182203a0a41eb92100635540f59ab50a9e43b45574e35181016e84b8869660c9857d67, 0x8768ab938e36e8c9aea94e00800042801dfdc17561810d2cc19311f15f7540d800030e9409000894f0806005000018428012f7bfb82f3bd580fc6086c0da47b6c5c5e1a5bc2c93b0280480d804100e3802000008015e2804, 0x3e80fc4c6b7f122de9388031e02c000100c40140000200c2140097bdfdb0782f3bd580102a12726c4dca082727c1282a838e3a0ac44014db16446b120100365c897028ca840f39231b356a1005016048b881bba6ec07b80c, 0xb7d61c3d80500000c0872a00a000036ace77c144280e0082600b04e13e0445d05edb5c249b85907e0c0ff80525602f6a9fca862de7171da4e01000006e0bab39d80e0081380b05ee122eb6d1370607fc4f8590222140292b, 0xe7bb236e4e30261509393626e50690047e3bbecc790612948c0a6d42a054c0300000401389715e7bb236e4e311c0942e85424e4d89b941db005802956a41c777d9061de250c697111005284150104604906d41a4201c6f79, 0x27c184a9925e3a59dc73bc04406c0000c0160176f01326e11c00efe26dc5c0a5c501c000026f9018000021230160000216c00c000026aa00a000024e3db9cf402edf00d9641b18f20d48c0200000a1876eededbe01389715, 0x1600802806e25cf77001326e2a76f0470025ec071ebda9bf89f13624e15030920037b60c787f1545c2628ee40463437d3c2a88fc730c322406c0000600a030058020264dc5485424fb7b7013601c480238012f67af6a6fe, 0xd63c8f4e305771c6a84e0260000580cdb42a40700000c017706de026006c8827e780040000600a02c066e00264dc54ede08e004bd80e3d7b537f13e26c49c30f3de2406c038080121a1f398c03e08c3dba93740040000c, 0xb1e23b8bd9100e0000100100a0300580901001c238a92041b77f17b26c4fa840680ba33df3dc531859b6c021046050929f500e0000580100a0180611e0561d83681d0340445d1282b04bb8c01c00041f6a6bd02606c00005, 0x201403591e77cf027d250100000300720fb535e884b1e3740e0070000206ea1800e01c0000501802c042291100fc9b93e08e14c24027e2fc60a80080000700380800001802807e25ceec88070000180280100fb6b70937, 0x27b8481008e25c542e825db1cf26717111c1537f17b24a01c6c127241cf4c205b1a5c605d00905080a1a3650f602b8ccfd187de41a00f37e0240000f2ae03c0000f13a0280000b0183637081b00e07cdeba978402804800, 0x402c0d813dc2408bdefe17436003808e2bc48470250a849f6c12024a026e28882a659f8ebbc71c088040000160300700103604f709020102382a0071b049c90025db1c4b9e009046075c9809000038010010160300281b, 0xc02c0600501c00401007011b1f8bce30283742611ed6e0ac1f8ca1317242d0190ce5645b81af1206c4018f79e088091701d09f80887d3d20d1691ec2ba0240000b0180140080e0262e80402b07e1b4040000020140700c, 0x1407006002030058020080238bf89029b1c0d80723d38c6e82bd6f7242603f195bf82d09817e0645b8671009f8c797079e3a0110091cc20d1a5d7a16c9a739039aa1efae18d352da6d7815014cf80380006a28005000, 0x156fac387b0260000380100c0200280e01e1281f88e12b50c2609f0240000389901e0000380100a0180400ed8fc5e9184a1740fc4a80a00001f5980900001f6a80800001800805011c5c0a007b222381292726c05824007, 0x201409812e79494128160142389b8d02f748f6a73b99dc542e97126c49c2a18dd901ecb0d1f3ab74cc0b30ef2cd80a2b71772003a8349388cba00d1028000536c30280000300800a0040700c01204b9e52511c4dc93f3d, 0x36adc2310a23a47e8f8040000300700b0040180400500e0040973ca4a2389b02502db239dcce027c542e9710144dc6817ba47b500a4fdef2606e98150680688c0460360000c3fe0340000c1110800540000200c03804007, 0x2a0000c11106b09c0a8000084780a00000938c0980000837409000009388050000040200300c00201c0280b01c0240200a025cef9e52599db238a88e04a6342e85424e4d89b8162e2340bdd23da804c0a4fd02bde4c0dd3, 0x4c028040040200080f0120300590599c09c1fa260233b0b8f799101b80a85b2133a0988150000200100401c02802806028004078070160300900902641413a2609c1438483f0233b05d09899c6369e10c01a4980a994, 0x1e0240590599c09c1fa260233b0b88cf09dde40a8833d261c1a0f0034b48392ca4a2574792cb8be389290603dced40b634c59849dcbbfa022c972d7ac4c96966adb03000f5e80300000e8e00300000efa818000e599b816, 0x739c3da2609c1438481119e2e84c4ce31aadc5d80d1f6168068000240200080b01e030048040260140100720a09c1fa260233b001ce72c3338b8820130634f49873ba5159e47817605400014026014020020100040380c, 0x642004000241ca03400010ec0010000040100140100102802c0600f0120480990599c09cc683f44c26008cec19e5c401cc40b605406b3021220e4f8030000080480b00804c0781400a018060010140200900e02a4141383f, 0x40000080f012028095af004000028020020200580e0140300901301e01c0a006007cef8282f0941311486c02e26027011e124acfa1fc0322dca371d2e0365c70227250d8c6cc4a78678351170087749917130e03593180, 0x180100a01c2500100000806001009c64008000020300380a01e048320040000080600900203ebc8030000080907b]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 4364 91 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
