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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (148, true), (58, true), (162, true), (141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x100001031c0000031800000314000003, 0x140002030c0002031c00010318000103, 0x1400040318000303100003031c000203, 0x2a063000230630000b063001ff233, 0x2d41001800f38b1400f28b00062063, 0x3d8100003961000035610000314100, 0x3dc1000041a100003da10000418100, 0x49c2080051a208005142080041c100, 0x45a4080045c3080051a3080045a308, 0x49c4080045c4080051a4080049a408, 0x4a050800454508004e0408004a0408, 0x4de6080045e6080049c60800454608, 0x5147080049470800454708004a0608, 0x45c7080051a7080045a708005d4708, 0x494808004548080051c7080049c708, 0x45a808005d48080059480800514808, 0x51c8080045c8080051a8080049a808, 0x45c9080049a9080045a90800454908, 0x494710002d471000568a08004a0908, 0x356710005d47100055471000514710, 0x3d8710005167100049671000396710, 0x49a710003da7100051871000498710, 0x4dc7100049c710003dc7100051a710, 0x51e710004de7100059c7100051c710, 0x520710004e0710004a07100059e710, 0x526710005e4710005a471000560710, 0x2d4810005aa71000568710005e6710, 0x5d4810005548100051481000494810, 0x516810004968100039681000356810, 0x3da8100051881000498810003d8810, 0x59a8100051a8100049a8100041a810, 0x4de8100051c8100049c810003dc810, 0x4e0810004a08100059e8100051e810, 0x5e4810005a48100056081000520810, 0x5aa81000568810005e681000526810, 0x514910004d491000494910002d4910, 0x39691000356910005d491000554910, 0x498910003d89100051691000496910, 0x51a9100049a910003da91000518910, 0x51c910004dc9100049c910003dc910, 0x59e9100051e9100049e9100059c910, 0x56091000520910004e0910004a0910, 0x5e691000526910005e4910005a4910, 0x516a1000496a10005aa91000568910, 0x5d8a1000558a1000518a1000498a10, 0x49ab10005aaa1000568a10005e6a10, 0x5a4b100051cb100049cb100051ab10, 0x49ec1000568b1000526b10005e4b10, 0x520c10004a0c100059ec100051ec10, 0x51ed100049ed10005e6c10005e4c10, 0x5a4d1000520d10004e0d10004a0d10, 0x4dee100049ee1000568d1000526d10, 0x520e10004a0e100059ee100051ee10, 0x5aaf10005e6f1000526f1000560e10, 0x5ed21000569010005e5010005a5010, 0x35661800454618002d461800569310, 0x458618005d66180051661800496618, 0x55a6180051a6180049a6180045a618, 0x51e6180049e6180045e6180045c618, 0x5aa618005e6618005a461800460618, 0x3568180059481800454818002d4818, 0x45a818004588180051681800496818, 0x45c8180059a8180055a8180051a818, 0x5e6818004608180049e8180045e818, 0x3569180059491800454918002d4918, 0x45a918004589180051691800496918, 0x55a9180051a918004da9180049a918, 0x4609180051e9180045e9180045c918, 0x5e691800566918005e4918005a4918, 0x558a1800458a1800516a1800496a18, 0x49cb180051ab180049ab1800598a18, 0x5e4b18005a4b180051cb18004dcb18, 0x5e4c1800460c180045ec18005e6b18, 0x59ed180051ed180049ed180045ed18, 0x560d1800520d18004a0d1800460d18, 0x5aad1800568d1800526d18005a4d18, 0x45452000460e180049ee180045ee18, 0x516520004965200051452000494520, 0x51a5200049a5200045a52000458520, 0x49e5200045e5200045c5200055a520, 0x5aa52000566520005a452000460520, 0x516720004967200049472000454720, 0x51a7200049a7200045a72000458720, 0x4607200049e7200045e7200045c720, 0x454920005aa720005e4720005a4720, 0x496920005549200051492000494920, 0x49a9200045a9200045892000516920, 0x45e9200045c9200051a920004da920, 0x5a4920004609200051e9200049e920, 0x498a2000458a2000496a20005e4920, 0x49ab2000568a20005a4a2000518a20, 0x51cb20004dcb200049cb200051ab20, 0x45ec2000526b20005e4b20005a4b20, 0x5e6c20005e4c2000460c200049ec20, 0x460d200051ed200049ed200045ed20, 0x45ee20005e4d20005a4d20004a0d20, 0x567020005a502000460e200049ee20, 0x3566280045462800569320005ed220, 0x45a628004586280051662800496628, 0x45c6280059a6280055a6280049a628, 0x4606280051e6280049e6280045e628, 0x3568280051482800454828005aa628, 0x458828005d68280051682800496828, 0x59a8280051a8280049a8280045a828, 0x4608280049e8280045e8280045c828, 0x5ec828005e6828005e4828005a4828, 0x458a28005d6a2800556a2800516a28, 0x49ab28005eca2800568a2800566a28, 0x51cb28004dcb280049cb280051ab28, 0x568b2800526b28005e4b28005a4b28, 0x460c280051ec280049ec280045ec28, 0x460d280059ed280051ed280045ed28, 0x45ee28005a4d2800520d28004a0d28, 0x454730005a4f2800460e280049ee28, 0x516730004d67300049673000356730, 0x51a7300049a7300045a73000458730, 0x45e7300045c7300059a7300055a730, 0x5a4730004607300051e7300049e730, 0x5e67300056673000526730005e4730, 0x556a3000516a3000496a30005aa730, 0x49ab30005e6a3000458a30005d6a30, 0x4dcb300049cb30005dab300051ab30, 0x45ec30005e4b30005a4b300051cb30, 0x5ecc3000460c300051ec300049ec30, 0x460d300059ed300051ed300045ed30, 0x5a4d3000560d3000520d30004a0d30, 0x49ee300045ee30005aad3000526d30, 0x5ed23000526f3000460e30004dee30, 0x458a38005d6a3800516a3800496a38, 0x51ab380049ab38005eca3800568a38, 0x51cb38004dcb380049cb38005dab38, 0x45ec3800526b38005e4b380059cb38, 0x49ed380045ed3800460c380049ec38, 0x4a0d3800460d38005ded380051ed38, 0x568d3800560d3800520d38004e0d38, 0x5e6f3800460e380049ee380045ee38, 0x516a4000496a4000569338005ed238, 0x568a40005a4a4000458a40005d6a40, 0x51ab400049ab40005eca40005aaa40, 0x51cb40004dcb400049cb400059ab40, 0x45ec4000526b40005e4b400059cb40, 0x4ded400049ed400045ed4000460c40, 0x4a0d4000460d400059ed400051ed40, 0x49ee400045ee4000560d40004e0d40, 0x5ed240005e504000460e40004dee40, 0x556a4800516a4800496a4800569340, 0x598a4800558a4800458a48005d6a48, 0x49ab48005eca48005aaa4800568a48, 0x51cb48004dcb480049cb480051ab48, 0x49ec480045ec48005e4b48005a4b48, 0x49ed480045ed4800460c480051ec48, 0x4a0d4800460d480059ed480051ed48, 0x45ee48005e4d4800560d4800520d48, 0x460e480051ee48004dee480049ee48, 0x568b50005e4b50005a4b5000569348, 0x5aac5000568c5000566c50005aab50, 0x5a4d5800569350005ed250005ecc50, 0x568d58005e6d5800526d58005e4d58, 0x526e58005e4e58005a4e58005aad58, 0x5ed258005aae5800568e58005e6e58, 0x5a506000568f6000526f6000569358, 0x5e4f68005a4f68005ed260005e5060, 0x5a5068005aaf68005e6f6800526f68, 0x5ed2680056906800527068005e5068, 0x526f70005e4f70005a4f7000569368, 0x569378005ed27800568f7000566f70, 0xb1062010a90620109906201005ed280, 0xb9462010b1462010a9462010b906201, 0xb9882010b1882010a98820109988201, 0xb4e22010aca22010a4a220109ca2201, 0xb5083010bd622010bd222010b522201, 0xa9ca3010a1ca301099ca301091ca301, 0xa48e30109c8e3010a48a3010b1ca301, 0xa20c4010bd0e3010b50e3010ac8e301, 0xb5104010bd4c4010ba0c4010b20c401, 0xa24e5010924e5010bd504010bd10401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xa49250109c925010bd0e5010a48e501, 0xa25060109a50601092506010ac92501, 0x9c906010ba506010b2506010aa50601, 0x9c926010b5106010ac906010a490601, 0xbd526010bd126010ac926010a492601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd107010b5107010b4d07010ac90701, 0xb4d27010a49270109c927010bd50701, 0xa49280109c928010bd127010b512701, 0x6106209059062090b5128010ac92801, 0x5146209081062090790620907106209, 0x7946209071462090614620905946209, 0x598820905188209062c620908146209, 0x7988209071882090698820906188209, 0x6b0820907ac8209062c820908188209, 0x62cc2090bc0a20907aca209062ca209, 0x9c5a2090ac5620908bd6209082cc209, 0x62c83090828830907a8830907288309, 0x730830906b08309082c830907ac8309, 0xa3c8309083c8309073483090a308309, 0x71ca309061ca309051ca3090a408309, 0x728a30906a8a309081ca309079ca309, 0x7aca309062ca3090828a30907a8a309, 0x734a3090930a3090730a30906b0a309, 0xa40a3090940a309093ca309083ca309, 0x930e3090730e30906b0e309062ce309, 0xa494309083d4309083ce3090a30e309, 0xa4983090939830907358309083d6309, 0x620c4090520c4090a4a03090a41e309, 0x820c40907a0c4090720c40906a0c409, 0x828c40907a8c4090728c40906a8c409, 0x6b0c409082cc40907acc409062cc409, 0xa40c409083cc4090734c4090730c409, 0x731040906b10409062d040908290409, 0xb416409083d6409083d4409083d0409, 0x6a4e5090624e5090bb9a40907358409, 0x7a8e5090824e50907a4e5090724e509, 0x734e5090730e50906b0e5090828e509, 0x7312509082d250908292509083ce509, 0x73545090a41250909412509083d2509, 0xa41e50907358509083d6509083d4509, 0x725060906a506090625060905250609, 0x62d0609082906090825060907a50609, 0x83d0609073506090931060907310609, 0x6b12609062d26090829260906a92609, 0x9392609073526090a31260907312609, 0x83d6609083d460909412609083d2609, 0x62507090a49e6090a49860907358609, 0x62d0709082907090825070907250709, 0x83d07090a3107090731070906b10709, 0x7312709082d2709062d270908292709, 0xa41270909412709083d27090a312709, 0x7358709083d67090ab16709083d4709, 0x9412809083d2809082d280908292809, 0xa49880907358809083d6809083d4809, 0x7358909083d6909083d49090a4a0809, 0x7a883110728831106a8831109398909, 0x82c831107ac8311062c831108288311, 0x728a31106a8a3110730831106b08311, 0x7aca3110b28a3110828a31107a8a311, 0x83ca3110734a3110730a311082ca311, 0x7a8c4110728c41106a8c41109b54311, 0x82cc41107acc411062cc4110828c411, 0x83cc4110734c4110730c41106b0c411, 0xb3164110b35441109b5441107354411, 0x73584110bc164110b416411083d6411, 0xab5451109b54511073545110bb9a411, 0x9b165110b3d45110bb945110b394511, 0x9c1461109b54611083d65110ab16511, 0x73586110b41661109bd6611083d6611, 0x83d44190a3944190735441909b58611, 0xa39841907358419083d64190a414419, 0x7a8e5190728e51906a8e5190b398419, 0x6b0e519062ce5190928e5190828e519, 0x83ce5190934e5190734e5190730e519, 0xa394519093945190935451907354519, 0x83d65190a414519093d4519083d4519, 0xa49c5190a3985190939851907358519, 0x83d47190a3947190939471907354719, 0xb4147190a4147190a3d4719093d4719, 0x73587190abd6719083d67190b316719, 0xa4987190b3987190939871909358719, 0x6a906210b5207190a41e71909c9a719, 0x62d06210829062107a9062107290621, 0xa3106210731062106b10621082d0621, 0xa4106210abd0621083d062107350621, 0xa414621083d46210a39462107354621, 0xbb9a6210a39862107358621083d6621, 0xab168210a414821083d482107354821, 0x73588210b416821083d68210b316821, 0xbb9a8210b3988210ab988210a398821, 0x829272907a927290729272906a92729, 0x6b12729082d272907ad2729062d2729, 0x83d2729073527290931272907312729, 0x73547290a41272909412729093d2729, 0x83d47290bb947290939472909b54729, 0x939872907358729083d6729093d4729, 0xbb9a7290a39a7290939a7290b398729, 0x9354929073549290bd207290a41e729, 0x93d4929083d49290b39492909394929, 0x7358929083d69290a41492909414929, 0xb3989290a3989290939892909358929, 0x6a928310ac9e9290bc1e9290a41e929, 0x62d28310829283107a9283107292831, 0x73528310731283106b12831082d2831, 0x93548310735483109412831083d2831, 0x9c94831093d4831083d48310bb94831, 0x939883109b5883107358831083d6831, 0x939a83109c988310ab988310a398831, 0x73549310ac9e8310a41e8310a49c831, 0x83d49310b3949310a39493109354931, 0x83d69310a41493109414931093d4931, 0x93989310b3589310935893107358931, 0x72928390a41e9310a4989310b398931, 0x6b12839082d2839062d283908292839, 0xa392839093928390735283907312839, 0x9b548390935483907354839083d2839, 0x9c94839093d4839083d483909394839, 0xabd6839083d68390b3168390ab16839, 0x93988390a358839073588390b416839, 0xbb988390b3988390ab988390a398839, 0x83d6939083d49390ac9e83909c9e839, 0x9b58939073589390b4169390abd6939, 0xa4989390b3989390a39893909398939, 0xa4a09390ac9e93909c9e9390bb9a939, 0xb3169410ab16941083d49410b520939, 0x9398941073589410abd6941083d6941, 0x9c9a9410b3989410ab989410a398941, 0x4a182000421820ac9e9410a49c941, 0x6a182000621820005a18200052182, 0x4c2020005c182000541820004c182, 0x6520200064a020005c20200054202, 0x5b282000532820004b28200043282, 0x4c302000542820004c28200063282, 0x6d3020006530200064b0200054302, 0x6db8200064b82000543820004c382, 0x6b28a0006328a0005b28a0004b28a, 0x6ba8a00063a8a0005ba8a0004ba8a, 0x64b8a0005c38a0005438a0004c38a, 0x421920006db8a0006d38a0006538a, 0x621920005a192000521920004a192, 0x65192000541920004c1920006a192, 0x6521200064a120005c21200054212, 0x6d21a0006521a0005421a0004c21a, 0x5c39a0005439a0004c39a0006da1a, 0x6db9a0006d39a0006539a00064b9a, 0x5c3aa000543aa0004c3aa0006d32a, 0x40006d3aa000653aa00064baa, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xd4000000c4000000b40000009c, 0xffc00000ff4000000f4000000ec, 0x11240000110c0000102400001014, 0x1154000011440000113c00001134, 0x176c00001764000011640000115c, 0x187c000018740000177c00001774, 0x18ac000018a40000189400001884, 0x18cc000018c4000018bc000018b4, 0x1904000018f4000018dc000018d4, 0x194c00001944000019240000190c, 0x19bc000019a40000199400001984, 0xee0000015d000019e4000019d4, 0x4a5000003fd0000023d0000031d, 0x46e00000515000001d5]
private def sub_c_0_0 : List Nat := [0x2c74780054fa360447fd1d00154a8d81134947000557a4e04408800a335468f51b00154a8d519a3b46400552a354668e51900154a8cd1ba34002a7d18a3346a8c800a9f4628cd1900153e8c51800155c0855900155c07558, 0x149e94529a180028550ea1ea4285800a1543285a91a14002ad55bab9576af55f9875800055302297eaf800a360451dd5e00146eaa01146b5740051baac0452155c00154eaa0114b556c00553aac0453455a001462a9811, 0xaad5440725f4d096807a1043a84e59d6200154eaa5560235452fa684b48490fa1796758400553aae046aa556a360392fa684b403d1a23f46d30e94800ab556eae55da1d43e4ad28001546ab01143f43c00551aa80450950e, 0x4be4412d19d3811aab20f724af9eb2800aa55468c13f29cfd2b2000aa755e8dd52aa3552a7811a3555a8c1a11f95880725f2c64413425a01f0fe599bd3804e8c614939afd2449221d4494ff3e783c602b1800aa755c08d54, 0x3fc3e09141e7ce602b1800aa755ea8d1aaad46008d52a37552a780e39c528d08fc4be58c882684b403ca49cd9127ecff41e3015962e19c3791aab20f8244f9eb3000aa746aa8d18aad55c08d52aa946ea780f300038e714a, 0x3a6534d08fcac40392f9632209a12d00f29473a449ec3de390c5c1e8b85d09f9c07cefd092d6600154eabd51aa40468d51baa953eab5183423f2b100e4be58c882684b403eb194a39d59a1e98b3386e4de1399131a9fa1fb, 0x3e8394c641e8b85d09f979378f9dfa122ac6002a9d57a3755aa8d1aaa946008d52a9f59ab194d1f95880725f2c64412d00f39a7b0f78e431707a1e17427e5e4e03e77e8496b3000aa755e8dd56aa346aaa51802354aa7d63, 0xad1078ba1797cf5a400556aa755008d1a4be9a12d1ef3e9226b4000aa955aa91b9389172b3800aa8046ab55237871a2e56600154eabd1baad5468d51802354aaa54fac40392f9632209a12d00f1f8686b194d3a759a449f1, 0x1d55a62e18b273226b59fe30107ab4800aa955aa7922262f9eb5800aa6046abd1baa5552ab51aa9e03ab0d63ac497c882684b403e4b0f833b59ab3c3f7e8488988eaad35a800557aa60468d556aa55528c16301e038c813e, 0xa36046a7d56aa5462aa551a3403ab0d634be58d3425a01f5a8e75699871b0ce1fb3fc3a4c843d83d170a49cdacb59400553aa355e8dd4faa954808d1aaad460071ce295586b125f2c64413425a01e3e0ced66acefd091131, 0x2e85e6b5d6200154c08d56aaf46ea7d1aaa5552a8d18ad203ab29d3ad0536b0d634be58c882684b403e61c6c3387c47298c87907ab31492f3592b5d6300155eab518aa346ab29d329a03ab0d6329473ab4c1dad2002a9d57, 0xaaf3c67acf65013c8005579e33ca79a819e2002abd53aa955808d1b01c9693425fa535891aa4247730d2d000aa6046abd56aa346ea951aa9f5528c00eac35892f9632209a12d00faca534e9d68ac63e0ced66acefd07541e, 0x9ea002a8d1aaad46d531d78cf3d5212a600155a8d552aaf46ea8aa63af19cd221f54f3cc0823b42f26a7a800aad54e8d5524c92122b9919e6002ab551a35196481d354e0028dd52871244d22a600154152aa654e37552800, 0x1ca6324b14d836734c5bf04e600272ce64be9a0005334e697c0054fa3146eab551aae046a9d1aaa43c86f9022685155326854e6861b21f3a73d40825f90114cc60100014628dd52aad5469393428aa9d1fa4234327a1b21d, 0xaab3ca9b946404ad0a3000a3755ea9d4faac0468c552aa95468d00e476691212354b403e61a5720e569399d31d26424b21342e528e74408346e4e6bf192c0028d811aa753eab518aa35528d5524768d5214c32b441e361ce, 0xa30046aa551a9f3caaacf13207f80800f3f674d3210d01c8ec7fa4246a9a29ba5f9ce5a8b325a274528bc97c94cfc90821224b095f30de22c456421012ab2c0a344426aab5591ca26cb28cbc9a9ca0029b99757889ccb800, 0x23462aa551a349091a94939b06e7a800aad46c08d18aa34691da4229473a0ece600146eab811aad54aa9d18aa953ea8d1a021258af90d01c8ed212353a664272c30272524ad3f1928390e746a9ca0028dd53aaf46aab552, 0x7cc4586f46f9083c4aa9572d65592622944f0b176a4b4e000279518aa7550ad26c85a9c12642c5dc8a1260009e3556790104d14dd2fce74e53a13616a4d4599560f3206ae55e42d5ba8a13842c2aeb356e1dd2ae0028dd56, 0x3050c272800aa955a8c1743010c2168009e346eabd56aa7552a9011a3146aa7cf2aaa0400723b1fe9091aa68a6e97e73a729d09b0b526a2cc96807c962be99272ce69eb2508395a8370c0f61ef3164e8bc97c7e109472925, 0xa9f3caaa81001c9c0ad80f4b68ec7fa4246a9a29ba5f9ce9ca7426c2d49a8b325a83b1d89f14d2be600c11cd3d87bc7218b84b255f895a262f988b0de8df210789552ae5acab24c45289e162ed49689c0055402355a8c176, 0xaa95449f14d94c841094b028c4da221360015567896aa6e4d556ab23944d96519726c0028d811aad53eaa552a309091a9222628a6184f5272fc125800aa555aa8d1827c535f92290013c68dd57aa20468d552aa954e8c556, 0x226b54f2cffa7c44c0051aaa355e78cf21e29a08ad3722c038e725f9ce9ca7426c4d53d0f21ca9fead13b1e541f045662e6450aa48991897e44c0024c536ad4352a900154152aa955437126000a774f4cb800aa555a8c011, 0x84a96d2d1131bd21089800aad46ea7d5102346aabcf1aa5552a9d18aab3c8788104d04569b9164bf39d394e82d60391398c3e803cf89ce4e056c8425b4769091ad38a74968809552ad2209b4309ea4e4ad1682d2fc249197, 0x85a3fe72a682cc421139ce31892df325a3e27d12dc251bd21080d3722c97e7396a4d43c489aac2ae3cc8193929256a603f02323c4005559e3462a9d56a3755008d1aaae0400780e44e7c51aa424769c0adc2d4d0598fa4e5, 0x960518799134f682a682bf5689dcf313541f1164e47123069c442a0230002795579e2a067b920242acc8c000a5b3e0898009e2b65651ca1e60027951aaab3c6a7d56a36046abd52aa3552a9d1802003d1aa4201c8ed3815b, 0x4e056e7280f85a4212d8ff4d14dd2fce74e53a1364f74d53d0b325aa574b1139ce3e27d0c6425496f988b1151bd210809551e24621814d94d2690821228d2c078800aa946008d56aa33c6aacf254b4dd2f9492d12990fa1d, 0x412554f3aca2d4221222ab5723755411955a1996e90349cac56b2c932a40c0055526a69a2391900155ea9011aa95452d00f01cfca531bd42084a2011800153ea9d57a3746aa94f29e3556ab518023552a8a354840400723b, 0xa3755008d579e4932a82a50209a29b80f46a9080723b4e056e168ff9ca5992d1a44b6420789d31d26408c217427100dc9bd7fa489f311622a7ecff4251bd21080cb028c97e73a729d09b27bd2ba587387241a2d044d3dcd0, 0x3f67f87499084a46109a1739d100dc9bd7fa3909141a7cc524b40de2272113d9e7202556684b04ea9dd04ccc9fc7a16a103958b78718dc158aa007000aa0931558dd5425e15229d1c638c0051aaa354aaacf1a9f462a9d56, 0xa39474070de1c6fb478800a31544a28e3001462a91341bc00279557a3754eab011aa546aa7d54aa3462aacf154b54008268a6e97e73a729d09b27ba6a9e85992d00ea574b007a354843fcd223b4e096c8415b85b394789d3, 0xaaf3d0aa8009e49e0a30009e49b09b0009e4a049a800ab556eae55d22c4663592000146aab0113fc4640051aaa8044f79160014a12d51ca3a4046f9037da45400552a3461c81800a9f4686f8df00146aa89c82020029425a, 0x9d86900052a9b26540050aa165a0b40002d05a4b516b2f0556681874fb330b40009e49d8c38009e29d4bc0009e29acb58009e2a00b5000aaf3dcb4800a6e4d49b1462ab338ab1574ff33cb40009e29d0ab8009e29a8ab000, 0x13c6abd334bf4d29b9e69ab3d13d2809b13dd369fe0013c8f79ef0013a66d1e6a674d0f78005034d8f3000ab343285d0a2d1378ca9a4a20a44d3d0d5187200050ba1451948969a1a5a943ceb34e001469a4348000bc288, 0x4fc8ec000831b22951388414cbad1a800aa0aa11380054a2945280054a3646c80054a20c418009e287d4021f00155e7b4f74f09f936cce43e000f318741283e662120014ce9a20f0013c93e2090013c8f31e60013c8ff1fe, 0xaa35510220400146aa8d563a674c0055aab7572aec6b82a734a6c9549c0028c551aac534a6800a35546aa1cd39a001528dc1b800121244a174294cce416b3794650d523440bc2889d892c005505569100024c1ba908004f2, 0xd41a8004f23d27a40024c1a23440054faa848891000a31558c0180001462a913f27e002a95543586b000518aa3550a494900146aab1fb3f6002a951aaac640c8000a9f46aab0e91d200152cf11782f00054faa640881000, 0x1b8912b050b3907f9091551795668625fa6e654f7a1fa1455e86a8e9c68d66d96a2d34cd2d51eab556e8e51dab9574e98e93207ee4abeb847438a49ac27e602b2122774345eebda3d26aa122c12f61a9f3c0724e9a80024c, 0x2624c400518aa85d0ba000a35550f61ec00153e8d5541c8390001961e4fb535800a9f46c790f200154a8d99632c0006e244ac072299d0b3fc848aa96a2d25191dcfb16696aad55bab9575271d392a811539021229a935000, 0x51d38d1a96a2d25191dcfb99f4ce9425aa3d56aadd1ca3b572aebc149689c6e26a4881bc59a6b40813a4aadc29a74e358e43d908cba564262ec82e85e4d88d40024244e2b4572e94d8001260ad15a0012605d0ba002a7d56, 0xa6f37d3a000ab34329b995a1742a6dce3512a3286a720009305b0b6001462a99602c0002acd0c4d465685d0a2d455cb4d0d28d44146a8a9d89c0005372d097d35000ac1566861c84bf4dcca9ef3fd42d0915543f428abd0d, 0x2ab3ae88187517434b400054a1993a800ab343299cdc2d065469cd49aca54b400054a34c698001b8912acd0ca174285b0b7a6e65539275a1aa31484dda20a2ca328f9d49c800559a194dccad0ba14a4544d104e86913a800, 0x4b4938792354e05549ad0a2d25e28850b30f4368626a32aa3275a8b9d479907d351b8911393c1106294433ab2d0bb4b4000ac04547892046a371220a82d15668650ba14654698831b22956ca754d81766a9362d33a8b5178, 0x154a8d55431662c0054fa363f47e800484911e087009e2d16f3b24ec248684858b0f75ed1894f000278989312001528aa4ec001264f217c2f800560ab34a28ed1c2403c48ad1eab956aadd5d8d67b211d642627364a94d, 0xabb1acf6423ac83f4b013f316390e6a354e05549ad0a2d25e28850b30f4368626a32aa3275a8b9d469c418a55b33291f42d2965f951a9c1e04a1f813b27b18c78000aaa4ec9d800536a88780f0001554bf17e001554a594b, 0x4849116ca7c5d6298ec0ac9c4b896f22a14c0006e2270d01a4560ab5d47600024c1562ac000dc0d289c348004981a0340002a276151951001554a8951000a9433a7c0005a113a42ac15669451da3848078915a3d572ad55b, 0x49c734721ec32c9ae4ac2329a4fcb0174ac84c4b42274842f922278106294782ca5b29893e4c347c54453089114761762e45ca9a502a1c9ab2d02d8c6764298002a50b616c000dc44e1a034889114b90ec00049822444800, 0xa1aa32ae55d1068f2168f02fcf38b4000aab3c4b60f0001546aa21018c002b01151e24811aa702aa4d6851692f144285987a1b5668626a32aa3275a8b9d469cf320f9989f67ecd0a6a84a9425aa3d56aadd1ca3b572aec6b, 0x2a327d3b2604f8b0e5c9ab2d9128a88009e281cb6000594544a880044e909222d92d89f0a892853f020d7ac315893d75ae83b0544004017ce52cb6000ac04547892046a9c0aaa2717d47aac8a63f708e8550c4d465685987, 0x14a218544ca14c0012d528a3b472add5aab9574531d392a81135c90205582ac9201e24568f1fb8475907e92218c4fe241802923a68550c4d465685a354e0554c3d0d5184d4b4978a2069cf320f9989f6684eb44e90922168, 0xabd29890000aa20450b91500146aa88113ae3c400518aa2044a80a80014728ed1eac15668550ba194a0789152408d5351954e05549a9e630e5a507d35a1a5e1465109d669d45cea14c7ee11960ac83f4a88dc4e4911e0883, 0xa1661e6627d9fb340e416aa6a9c913aa34842f92207016824967bcc3e06bc005552f45e800518aa2538a7000a3154caa15400153ea990e21c002ae55d3f67b23b16800154aab1c42a20028c552aac4f89f000ab943e87115, 0x2a9428780f2ab34313519543142c5450fa1d476ae1353cc61cb4a0fa1b330b51785185f93ed109d73f545cea4366bddfbad1a620e542e150c30c432441b82f5e61af000a96788bd17a001528c3186002851352d25e0f320f, 0x14d4728e99027c54637c7683a658790f07f24387ec842a908ca71742f46bcaa96a2ae9c0b4d0d3de720a328e4334cd2fd104daa34bfce3388eb525a271b82f1e79d70007bc418d995a89c421c4001554bf97f00157490558, 0xa174289a9e630e5a507d35a1a5a8e428c2fc9ca75a9c250840005552b8570001d89084046f9033e081c004367d6434f8000a9f54eab10d21a002a9d544947600055d241564b450c4d46568550ea1f57253218a17560788a8, 0x378d64147e257083c6a42e002a7d53aa841c83800aba482ac102ab343135195a1543a87d5c94c8605451ca3afe4913f13171a8ae2bf5b24ec41bf575a840aa9574e1434f79c84332e8ae90a11ea6885000ab343135195, 0x75aef0479553cc61d07d35a1a7214617e4e489de70be11e00285559a189a8caa1857e4eeac1022f4538b050b15055d3850d3de721472194be7fa5d2742ba23cbd8c81a2a69f2bbb25c23c0024c190320001ac42efc472217, 0x21b2550390a11e002a9d544ae428001d7aba482ac968ab143c4780e1bc38df588f00157490559a189a8cad0aa1d43eae4a643142eac0f115029a8e51d8465821693f29d211038f02f44088519635885df8ad91c848841c6a, 0x2a908cbd55929c40a8626a32a86285d1d2d455d38169a1a7bce428e4334cd2f9fe4da9d27197b389091d69e9910f104696800154eab2642be0028c553aac57cae80040e42897000aba482ac5591e343e870a6ab85a0eb88f, 0x3cc61cb4a0fa1b330bc28c2fc9f6884eb9faa2e7521b31eeb5d58831a72a257286186219220dc17af30b4000a1542cc3d0d2fc799079c8a6a841393f5538a8c9d98f3a4afd56ac222263c0055d241428780f115156053484, 0x9989f67e8a8a1f43a8ed5c75aeac418d3950b85430c310c9106e0bd79863c0055d241428780f115156053559a1d43eae12e92a57e421548465e8ba14e27e408ae90da189a8caa18a174728ebf92443f5f898b8365a0aa935, 0x30e5a507d35a1b330bc1c85185f93ed109d73427ea8b9d486cc7a7244ea8d210be3f0911e70b4106f31e11d23d138a3a084108002684fd4e27480015526b5749050a2d25e28850b30f436acd0c4d4655464eb5173a8f320f, 0x27e5d0bd0f02d0658d64157e2390910842ae9c2869ef390a392f9fe4e85ee123e53d27424441831eb6d600f6334ff0420009e4668cd0009e43d87b0009e4950c7800ab9056ae920a143c2acd0c4d46550c50b1505549a9e6, 0x32c6bdfc9551fa5a8aba702d3434f79c851c86699a5f4da9d27197b389091d69d7910f104688f0013c8f29d7001576ae41b2d000047d5da1d43eae4a624142e85558ab23c4540a6a394749749521a574afc8420455211c2d, 0xab8210c813e11e04079415108002ae920ab2210a8d581e22a05351ca3a23e119541bd15dfc90e11e002ae920ab2210a893e32023e8626a32b42a8750fab92990c50bab03c4540a6a39474b042d29c5d0bd4841e05a0aa415, 0xa3afe5f213f42e000478ea3c4fb0f2800a35544ea1e200146aaa1e2388002ae920ab15645451ca3b570421fb11e3a8d7bf91bc659f2415300210000101e440a0ac652ba6bc00552a3464475000a9f4687508f00157490558, 0xa944424e0013c52924a0013c4d91b20008d6aad21a448d40051baa28d69023500146ea8d19a3e8d4004f13c87900055d24156287d5c20237c819c48ec3a4c83eb4380028c553aa8568ad000aba482ac1031bf5645451c, 0x26a798c396941f4d686ccc2f0a313ed109d669e6828b8933a90da4f911094781582e50d16ccbb49c20d223ad122938005559e25c8b9000aab3c4ac158000790e49d73c348d1ac023650e9252495b32ed6aacf15a9392224f, 0x32b42e8516a2ae9c0b49c828d4ce8826d34933e24a4fa470091aa520013c53d24f00143a87d5caba482ac08438840c6f901ab285c98beb3204fa0d95a92a5d28e10e14c5462b9e543943135195a152990c50b1e22a28e955, 0x154000788a8911094c79585ce9480055d241566ac084389570818dfa1e4050b9317d66409f41b2e87950e50c4d46568550e94c860788a849c5a8aba704a45a4e41e4a67095368f099ef89278e6804938005597d65468626a, 0x92a5d0a890e3ca8728626a32b42a53218a1629a8e50d30ea44aad102d49c1469693de7227628ea6697cff2164db36e67a1549f0091aa523c948d5fac51544497545b31e6d0004f2368448002a51542a8005552ca4485529d, 0xa38438531518af2990c51d492b5c4b2169b73550aa4a806afd6c90636420ddc8960013c8831060013c923a160009327909612c0028c552aa84e49c80049d43a87d5caba482ac08438840c6f901ab285c98beb3204fa0d95a, 0x148cd9235804948002bf5b2665238009e2664cc800aba48285d0a368a42881462d255caaa913cc83e6627d9a0210f0a1c3af5668626a32aa3275a8b9d4a3d0924ea1d43eae55838840c6f90142e4c5f599027d06cad495, 0x41f3313ecd0a1d43eae4a6ab3431351955193ad45cea437560421c420637c80a17262facc813e8365689ca1c430790e49d73c225a4943936691d293ee5882a967a32336b8568ac31161a5220960009304588b0013c519232, 0xa163c4540a6a3885c871317d66409f15183715cad17492a938da2902af440aa946522798b4a0f3913313ecd012d22212a494a63c0ac1725cd0d15fad934c90d61c624402580055d241428da2902ae55685d1028c5a5489e6, 0x2d466caaa129aa858d32d7336002791df34c002789eb33600278a5012c002ae920ab143c421011be40ce20962a859cf819027c5a042000a31550b396700157490559ab0210808df206794e250c4d46568550ea1f57253218, 0xa164d4a3155a2055d3828da1a7bce423d51d4cd2fad0490782721e35b077c0050a12d560e21d8ab343135195a16790cd96926a554aba7036877e869ef39122d475334bea1136ce3336002789ea3be00278a553680013550b, 0x212002791b1362001291893be002ae920a155668626a32a2111e2d9a1d43eae5583b1256858f1150928ac4029510945519b3be5a4b51782aa798c3a1241f3566621634c9f56bcd03c266c0055d24142aacd0c4d46544223c, 0x91116cefbee2125a49a9552ae9c2869ef3908f54725f3fcb7e6d912432fee06127212002ae920a155668626a32a2111e2d9a1743e8716a2f0556881353cc61d07d0d998a30d9ceb588a2e7523e5c286d1140c58a424d8c3c, 0xa1a5e0e428ca209ca759a744ea2c6b4ea4e8a3cd309091e66c0024c1202400024c1ac358002a50c41880055d2415649f55c321560e241b2e84e68e15114d475fc90e8ae760989223cb42a8626a32a2111e50b1e343e8719b, 0x27276285d0a33655d381a6a1a7bce445b51c97cff08d9b6ee4688c824e380823e57f6f1e1e13c278002ac951a3b471fcd0ba1455d3850d3de7214725f3fd36c891277f669800559a189a8cad0ba145549a9e630e5a507d35, 0xa1d43c9140cab87624ad0aa189a8ca88447942caba7034d434f79c8772a392f9fe20846cc7c3c7f6bb0cf99b0013c88d91b001574905592a34768e3f926343a879228184faae190ab07120d9741e22a1e40a621d15caa3ad, 0x32142a8626a32a2111e50b1e22a2ae1c48364e4ba1090c4861d693c911094468f02b0b28cd95526a798c396941f4d6869782e47226628c4e49f5ef9f84010a084800151476ae920ab1472ac95114cfe4874572a8eb446931, 0x2781896ca4a12a562014a820a30dd713c0013c4829050013c55289512a002851352d25e2859873cc83e6627d9fb340e4535ab0551d6a7211a89deea421a0911d90b4278002ae920ab1472ac95114d475fc90e8ae550f293e, 0x26a5a4bc51010942cc3d0da189a8caa8c9d6a2e7523e34e640b418b29c7607ea3ca1f438312d98932b8efa1b0cb16e0624412c4a06e43c53e70ccd800a1d43eae55d241560ec495a155668626a32a2111e0f115029a8ec88, 0xa1742a8795526a798c396941f4d686978391331465104fa69e684fd27866dd6a7244e9085f2441241c05a2de7649f0684497b477c9e00027d574905593ca5468ed1c7f24389113114d15c78d582a82a084c232e85549e50a, 0xc6424001c83fc97e99d59a189a8caa4b44e3712206f1222cd76adc76466c3586a140ba4cf8004982805000054a2a4cd800aba482ac8f1ab1470a88a6a3afe4874572a82a0f29098465d0a719027d5720a93124543135195, 0x20665a0a909001574905592a24f8c850aa189a8ca88447942eac0f115143e870a6a39476ae1e57f2438911318ae550ec495213056119742785a8aba702d3434f79c828c8f5475334be7f936a3b9c73eccfbad0c43656fa27, 0x27e6b084d0fa1c3a5f8922a15431351951088f285d1ca3a5a8aba702d3434f79c828ca3a99a5f3fd44136cdb476a3671ccf9f693e4e86275aef1258d119089c6e0bc4882cde80f02fef3c9e000aba482ac55c3204f8848de, 0xa189a8cad0d51869ce4535425560d60de1088f0540a6a39475d6bbc4e489d210be1ac9113a0b41ae24288c6150a5fcd745b7b294d37d01494bad7608933e002791a92fe002ae920ab23c6ac0de15040ccb55c82a7ee11974, 0x2f07226628ca209f6759a79a13f545cea51e8f8cf862192b664ec055c29284f21b0cb2222dbab80312d221884e44b45a3c55385f89e00054a2784f00054a32464800aba482851352d25e2859873cc83e6627d9fb34288559, 0x92a4240055d24156287d0eab840ccb13c2bb255539d8278002ae920ab06b0cb1031bc42685559a189a8ca88447942c788a8a1f4385351cab9054749fb7e24ba118e4245254b013f29c5d24213c2aa4d4f31872d283e9ad0d, 0x142cb516928c9c0e41fe4773ee85157a669b667d0d3dea392fce32ba436acd0c4d465525a271b891027091166b71d908b11828050aee1160028e51d11e3a9fc93c00157490558ab23c687d0e14d5708493c3cafac9710d, 0xa1c18864cae436196062442503714e29f2fc509568e678aef85a1a6001554a11420015749055821238e85559a189a8ca88447942c5451d2d455d38169a1a7bce414647aa3a99a5fa209b4d24e3116eb4310d995a89c318a1, 0xab0424718a820308cba41b1fa488a710da15431351951088f285d1d2aa4d4f31872d283e9ad0d2f07226628ca209f6759a79a13f545c739d48f8d33ad4e489d210be4882485a04f764b786809f114f75659e813e00145d0f, 0x4d4655464eb5173a91f1e641f3313ecfd9a069ce45352be57486a3c13e699d6a7244e2f93c09f000a2e87d0e0c4324d34ae5a486c32c0c4884a06e29c53e5f8a20e878aef85a1a6000a6d4f144288000aed5caba482ac8f1, 0x2e83f45095526a5a4bc50b30e79907ccc4fb3f668510a189a8cad0d51869ce45352beeb53922717c9e0d3000aba4828551c1e229aac109203566798e315108ca7174a3a4fdfc9221fa284aa9352d25e288084a1661e86d0c, 0x2d3434bc28ca213acd3a8b9d48f84f98b7e2640d306295c86c32c0c4884a06e29c53e5f8a1144842ab4740e68fe27c0055d241560848e32ba406ae10dab34768e0f115108c9fbf924543e8709f316fc4c8415a1429a7994e, 0x8cb210fd8a10015749055821240471d591e22a287d0e14d472ae13c84627cb013f92b15cec09f001470788a6aba482ac1092035667995d21a38e8550c4d46544223ca162a287d0ea3b08c9f94e2e8fe4910fd1425549a987, 0x1684b40029c53e4f0a21a059cb75001dd2a6aeca9800aaa590a2000aaa6149e000aba482acd0c4d46543150a1088f0aba70a1a7bd1e8635be18c000e320305474000aba482ac09f32c42480d591e343e870a6ab9254ec10a, 0x9d48f970a1b8963b96947347444477000222a70a22ce5ba7748880044e909221117c44c14f18e78aef85a1110005f89daa355a77488add22200113a422a64b5f117e276a8d568ee1dc0012213025aa6d4f2ad27a635e2bbe, 0xa17429138632aa61c7750d50ea32758630015749050aab3431351951088f0312d91923c6ac1091c62a08089f32d5705095d1d07ee1197421a6b287d0e320fc47250b26a798c396941f434b5178998a328827d9d73427ea8b, 0x9d6518cfa8b51f3a832800aba482acd0c4d4656858631b836522065a1a61caa96a4e05a4f79c851d4cd2fa6d9c618c0055d2415668626a32a18a8508447942d48157a213aca328b9d48f832ae10ca002ae920ab343135195, 0xab06b285987522554b52701785a4e45333fc13848a3b5833ecd51ad4dc2cdec08400018eae920ab23c6ac1091c62a08089f32d5705095d1d07ee1193f21a6b287d0e320fc49115f14d2128626a32b42e8528c52055e88155, 0x241566ac06302037c811af3f708e421600c6002ae920ab343135195a1742aac0f115029a8ed5c21238c8089f32c284ae95f1d07ee4206375a19686987522210aad1044e9c146a423de7212228e4be2d67206300037122242, 0x1e4408d78ee232640fd92e90857e4aaa74084240014d3a705477000a674d4e41e64e05545a8000c74728e88f13e28400551a35548ea1917e827c0051ca3a4046f9037da210000a6a385506f0e3870194000a6ab9574540f1, 0x4881bc270b35c2b713aa6c15a17643bd03ae321ee945001554c1944000426ac5590c7474632048084f4005552fa4d000518aac044c1130001462aa0112ec4b400552aa3461f213428afb4888000c756042065ab229aae55d, 0x28a3246cbcb44e92ca2800a16a44c39552d45a5381c83fc8ee7d9ef51c97e99a6d9c736c31d1dab1472ae0651095648515faba4389ec951dc9accb1092c04449850c4d4656851343a708672a3c25a27c533b649689c6e0bc, 0x9a0848278b42ecf426a8d32fa0003806e09ab90bb000498134268004981b837000aa546cd1164001546ab21d2a6002acd0c4d46568551c2135608751d0c6580889340cb42e869872aa5a9381693de721475334be9b671944, 0x489340318a6ab9574e950498e9bd154c65ca2b43586a97a60c004e2906610fd41f30400285d0a521441489572aa79907ccc3909092217d77eeb06817d0015668626a32b42864a902ae55685d1028c5a5489e641f3313ecfd, 0xa189a8ca9349caa3275a8b9d48f9479c8a6a8488515f27b254a9bf42a2590969303a65a0c58651083b93599684227c530c92fa89c6e272488efdd63aa79434c6a8a41a5354c11d230718101a0637f02a594532085f4000dc, 0x28aa3148157a20556759465227994596941f4d6751c8998a3d3ecd02faed9392274842f92207009eb78bb2769b6b286b1e47ba5140050a52055caad0ba20518b4a913cc83e6627d9a147084d58ab243a8e8632c0446ae55d, 0x28892de58cd000930668cd000426ac5590c74728ed5caba428af90e2c04449693027b254e996828a458a28000c7476ac51cab81944255921457eae90e27b2547726b32c424b011126143135195a144d0e9c219ca8f04fd0b, 0xa1418eac065a38426acd1dac8444669fe3909c0aa9352d25e288187a1b431351955193ad45cea51e89d21244758ed86b8d61b54446b80054a3686d00044f5668626a32b4289a50b424554aba7043f434f79c819aa392fce3, 0xa08a18c10001b89113a86b5c25f40025f3fc3446a4db288001260d41a80004886f09cb706d000a1418eac065a38426acd1dac8444669fe3909c0aa9352d25e2859879989f668227484910cb26b1ae1c0278925bc35c0050b, 0x2be5164a9d31dc54e0d9964d635dfa18b1b8545222421b4eb1dfbb619236469944755350e42702ab3ac9a987424360690a42d3435e54d59d45e13e8861ab4427e97d304b09379bf865319e9c5c4d850c8620556043000501, 0x25a2d04905f4f81a427ad993b2804f0807a0ef03c85f0004d4b48be4849105351c5bcb0c451ab8b694d75acb5b4560f405f78617c0050aab343135195a38426ac063a3b59088d5caba4d272a3c2604b49e8b51081968590a, 0x19a7f8e42702aa61e660d782a3a42fbac7563402f8002134768e5590c7592ac0841421946bc162c8fe5fa13d3b1572ae8ee92a44498415a14334ff1c84e05549a9692f142cc3ccc4fb3f6682274849128626a32a4d272a3c, 0x2693949850b2c81e1fa3c90f255d3850d3de7214725f3fd36c688790003712250aab34313519547942caa93530e5a68697851944275a8b474186752dd47c66c572ed0f20028e109ab156431d1dac8444980840cb42eae227, 0x2ca594000dc4885a56f2e50d61a97226c1b6bb66114330600278a56286002792241b6002ae55d9541a9364ab89ab34d01d189635c0024c1b622800552aa86e440000ab218e8ed1cac956032909758446ae55da189a8cad0a, 0x81446c7a4a1944816098fb0f2000be8dc48879907d352d260d129005da9b1029849484000019b200b0d612dd350400000dc4885a4318a6154594a1a9d961308c220b4d84013aab3200000801145b4400004f240461000555]
private def sub_c_0_1 : List Nat := [0xc7476b2111ab95749a4e54784c09e8a110819685bac0f3058cb26b7f2ed840151192365e4bbe75434ca21c89a89c0aaceb26a798c3a121b0348b4d35a1b356751784fa228430d5a213427e97d3049be812861ae54c80203, 0x3fc848aa96a2ae5a686946476a3a7dce316736c6c8d77785908a41609c1bd6e05f0009ac7513f1f6fb4080df82c450000de2070587d800190345e80d700097c5b1c8a6a9c0f31551140006e244a155668626a32b47084d58, 0x2d4554f327d41f3304880014d4709f94e8801e400109ab156431d1ca3b5908892d2604302f9162325a02f800ab343135195a1547084d580c7476b21112684c0968b514221032d0b14d2102f8dc4881e4452721222dcf79c8, 0xabb1ae329072b465935c1b21915d0214d26020088bf12624f40055b2a242a2b90c00023c788b713e35c00552a34044ca0b70002d6acd0c4d465685d0a1225e146a902d33b286936515390f7a8e12200285d109a051948969, 0xaab462a8812024002aa9522860011397d1b89103526c5dab34cd9f75d0f6ced8cc000a94660ac000171dfbc01a0170002424881c0278b45bc5d9dd2761593542e05b5cc1700011922c18eac9450f2426ac08414d4728ed5c, 0x24af55e13c024001528870d200121068488b90348680005493e14344260cee24457a90913aa13366196eabe118230002ca5b2764a1aba3060017206844489d728dc4ea910462dd336b29002b95a64f0ed2bd542048a9000, 0x4d465685d0a14ca3148157a20556759465227990928b2d283e9acea3913313ecd09fa171138dc1589c9223bf75a218418d39aa5f48020396094c662e15b9290a18ae15a8946daa45d0048090001181a16dacc44e76834aa1, 0x4e05a4f79c851d4cd2f9fe4db36d1dce399f3ec27227496efde00d109c0006e0d9488eb43784e166b71dd0ae15a1742f2e909c002ac916232574b413921b3d68e109ab018c3cd1d25a444913f12a61944255c82a9ac6bd0c, 0x1b41712205c0001c0278925bc170005590be43850863ab02105304e90813800063ab25143c909a189a8cad58108196858a6a39476ae11623235c9e90d2bb3d60a96832c9ac9c92d8ae444b2151244fc40950d30ea44aa96a, 0x4deac68128681efa4a99420de400a8a037ef0243808c0013c48d0700000443786f00154aa8d53a30504a81638801bc000b5a174286d2441b8334ff1c84e05549a9872d3330bc27d9a01c0278925bc1a0001162325a02f000, 0xa189a8ca8630be4383cd580ca2844205e847572ae9349ca8f2b5d1da383f60b26b4086589892216a42685bc077eed8699449a87206827044e5546e0d926a61d092449d65a686cd51b0348941784fb3aa684fd10c354c117d, 0x4d6810cb1312442d484d0c4d465685d0a14c17a11c842695ac343c076ceac460d328874cc84d4390fc5380d010055513c4026a61d090dc1b25a686cd54893acbc27d1b04a0690619fb3a8c140f1aa9bd4350211800285559, 0x4e0340aaa2726a61d090dc1b25a686cd54893acbc27d024360695109fa546751828802186aa6f2a61863d5023eea18493db81e2b0943bd0240014eaa41de2b0005552ee248005580c74768e5590be4383c8841421947ec16, 0xab0194420a116a17c870fd0f305935a04122138ec05c024534aec95024002ae063ab217c87079ab0194508841184b6119162b55748cc6ba3b4707ec164d68109892216a4268626a32b42e850a675af01d58c91a65126a1c8, 0x6e4e287880e00045687d0e1242b056c0c15c002a78112522b40054faac044998ac00153eaa0112462480004e0be21a2588c001548089c010c002a95560227182f800aa5550089bc09c002ab80f01e00031d1ca3b572aed59, 0x4004789162322ddadd5b4b429ab436e1be6beac8cc200e40800001b43bc7e0f718c54df890000153e8dd541ee3dc00552a37550ce0fc00153e8dd561f83bc00552a37558d08da00146eaa234198000018020020380825a, 0x17c2755aab757c4345c27a000e98e97d64cc0051baa889894800a9f54c089102460000d80300400407100212469c551e4b43c86fc1720000001801a38299ad91a00000c01001a1c18db955b710d5c7e10900006c0d003, 0x1bd05cb180003600800803234e2aad81a09c4f5abd5939a319b73901985480025aa3c48ead80300400480903388fb5b704e0be4a5ab93327b564a18c628a5400049e1c64060b94500156aad8cc2851aca1800a375591f942, 0x6c9564e68c6038db9c80cc2ee00001802002e21ab8fc2a4000018020020680d9001e24588c8b7234d6eadd686dd5647e0cc6aee40631000004000d8030040048491a71556c91d1e4b4540a9163408e21ab8fc200001f6a6b, 0x1f80380eb7d6c86400700000600aad95239adb85355a0020388cd686fb5640e0c6198e4007000246968bbd5b2a4811358a6a3c540070df82e0380025aab6549020a6a3c48ca81632a00005355aab600c0100109c17c9eb57, 0x2000042705f6d621aacd582fa568ec10a306d7ca69d32a7266578cc2844060dc843d86140020418d2bcc1800ab1564018022a4735020c66dc5dc6617d00157494c9e2ee00001802002469c515000000c0155bab4548e6b6e, 0x1f0d79f394a3220028c5512945280054fa363e07c000aa546cce994000dadaf93a318534e9c21322002a951a31863000518aa44e89d0009230e0cb18e0006180790a18d1024c96430c000ec2049230e0cb186000038a801d, 0x20643000100004644c599c33a6406d3753220000100133a74c74b9c7ea67ca50f88346740051aaa2738cf80070add4728ef7ea6740054fa34394728001f862cca13a319068ce00020000c010013226406d13e6e0e8c86994, 0x4cdb5b853186740018501c5400e9000026188655801e428c8c99880590860002a64b9ce1910015450992e000038c29862b441ca801d3b0638719018ce4a4cb0f23235648510c8812107510c000760851533c44ba4210c, 0x1c5400e900006008c290c2a45f4e6b6e33a03c630cc93257cd0ba8218002a9a5b3420007e1cd4084a4c71022a867481c172605f0d036b32036a0a99d000630ca4143400028c0112f85f0003ed15a674c838531867df519d, 0x2000080715003a432aed5c025579d180e000038a801d2000080090c22c464c28b770a68aacd582fa35c851d830c638809a66ea368a14998cc54ccb35f8ae200860001984a6331a6001468089f4344002a7d1a0223b4c2800, 0x2a00800b73716404848004b547891819030054018020024588c8d7286e41b8ba129c438791112000000100120003a8750f1e218ca9109ab6075ce115ab3560851d8218e386d2076be3a8d645709c038000cc2532f886000, 0xab46a8d5000ab757e449aa00157ead55b87b170a693a319084d4800abf56aad9d31d264259c3d33e528c5939339069fa8f83500008cd6834c000070192a096a8f1232340600a90021265935b691c64047513f8465f400019, 0x2844ce359090000640c0020027ecf61e2286e40d400001c064a825a24756aad91a2fb566af9a62124a4cb0f24d6810719013506a46d13e9871acca18b87867ca54212fa000d455aab66a4c59393391acd50ef1cafd4d4800, 0x40380a8180324268750f1e218db955bab448d2d561ab246a4a8da2850f5bc3a109c200d608f1e4fe4070000320600a8cc252e848d00001c0640c015004468a855bab4968be8b70be4f484d59252658791a8706de0809c4, 0x2a86e40000e00f42aacd0c4d465401001006049c501b03a426ac1a835a3309494529c78a0f1ae00000c01001710db8e69ad001562ac90a3b05f4e21ec9086a000012ab1564ad10a3b0cf08617d0004b4981346aa42400003, 0x155a959bf0005f4018020024588c9a235ce2aaed5cabd1d8de000036075c29ae0006b85b97d2fa00001001006049c501dab15640700722c464c28d72fadb9be8cc2bf264a71293725f4000fb3724046fbed3720020b466, 0x40049f14d71cfc4779db00000800bf071a3e0ec8002746519e9d4000394c619f7e07440046782e550e700020237c819c47da2b4e19ae3204cce300031867df51c30000740d92d2605f1aa9c00006fce01bf00155a961c0, 0x8467a00051b46c78c0055c3bb57a16c233c20028c5532b656c001291995748b1c43d91c8f000002557aae55d2f9394ee8003785f40700700600800b8a036074e01c639c4a4d69072b46199e18b3a2750ec94a3b6d54ee000, 0x3d8780c58e422c734f51802c05e4ba42d32878c7c3f08db5ac8ad5bab448eb25663d40028c1792f2000f61c43c0458e6c1e8463f4b21e302037871bec2a64ba531ea0007b0e21e022d57cad9a1908550f0c6d28478e16ce5, 0x38862c7211639a3bc6d1427e2f9e369d31ca57e10c802a87ac00518aa4044a09410007a0f61c43163908b1cd3d43bc6d1427e31ca0f50f29a54ccb0f22c05e49f974932f9eadd5a2464962e3f910c7a80054f24a494001e8, 0x3e80000d81d7467ac00512a274514c1ea000458f01c43d87a0319dd0ca786119793d0000f41ec3c062c7211639a7a8a08a8a3c4b49817c3d7394ca1e31f0fc236be7ad64b88515f158fd2b39e80007a8be13025b478f41ec, 0x40c002aa940280000a7b9b40080665a020013c5052010013c500a00001554a794f001554b09610007aa8b51752e7e800002002e35a794a3f000032884abc7d20a14a3ee002ae0651dc7d24d1f4001572aea0494c534e98e8, 0x2aa84cb521f49ea24b4cd79f28eca35334dd3ed0c8003f48254a21342e002abced4260000f21303c000010010dc1345938f426001260b21640012601e03c001528200400000100176cf683604b7188280010d20e2744bbba, 0x42e86eac9bf3f54e50ecd24414b8cbd30a648867ca0f50479909a200013329922100134a9f2200013c67953a43a0029ba5f99886caa9352d29dd0ea1b0005ad0e4d043a00278a7b4380029ba5f2ac93e6ba1b00085cfd212, 0x90908dc21612f48095fad9280fe503221a6e1b5113bf718611738a021e964b13e814000278a234440015286d0da0028e9ea57e501fcad92f4050fd55d00600665c8131282841b97040ed1dd01e441348bd9277c688400219, 0x26e4dc002a519e33c002a59e22e85d000768ee80f22400132cfd2209a47fa6898751284d11800ab85f4add5d35a41c070070045699e1cd316746af14a94c74e3610d29ad409d3f03f0068019bc3d6de80a1fa3d47768e801, 0x14dc3686e09ab81130000027a80155dab85f6af1eb0066f1bd01401c01cd695a678734fc01a295298bd2022b641cc59d13a71b08694d6a04e9f81dd99688d1209e17433c102bf5b2885cb94068e20c9bbda442002aacf1, 0x6f4050fd1ea3ba6fc0097a4048869bd38448875133c145444d1953b3da8d0f747c42e88841d06718d38bd984570215a60225688d691c422c2561d3a36000930428850014ca82a340014c697a3200000c0089e04034dcba2a, 0x46b48e212582b0e9d1e0000988991300054a1302600021a050f54cb4468902d89e19e8a95fc8126e6490523a0000105055c2fa56eae9ad20e038038022b4cf0e698b3a3578a54a63a71b08694d6a04e9f81f803400cde1eb, 0x32c760420033787adbd0143d07a8329dd37e00450236222d4c7823aa6e891133c147851dc6393736888ac1d55948d8005559e251ca3800a6e00aaed5c3d67e8f51cd006005151134647b51a47c42e88841d0671849cc22b4, 0x2808290500021a74ca68143d532d11a3e13c33c2da2a57e6c8e2a0a38a001dfbb203c8f80017a1e0d4d1e800008772ae17d2b7574d690701c01c0115a678734c59d1abc52a531d38d8434a6b50274fc0fc01aa3a7dd358f2, 0x78282a119116a68f0a3b8c726e6d111583aab291b000a6f4e10e95a004535a81d33d67340180140482889d3b47e585d3c842b07b5a747c444828005370040055fad928088a2bb8c4b261173a3f00033c4f0014048a95f9b2, 0x486002aacf12dc5b8005553026040000401c01cbe9dcabb578d695a004cf0e69f80354748398b3a27dd358f232c76042003379570f5b7a0287a0fd1ea0ca774df801274528adbf094c534e9b508d84351b23d38b4dd1323e, 0x108194d69072b47619e1cd3167a0e89ea3d6de80a1f74d67e00d2368604f8a695d7e329874c6c4874b5194cb4688990bbc177d4184e0cb03e165cc2360009302c8590009300f81f000930658cb0009304e09c000604b7353, 0x2fa00c0100146d4702705f282219c501b03a9212712939c4046f9032666b8729c346c000070070046b59e15a49c0000700739a390e21ce2526b4ec9db2b4529aaa48000010de17d37e03803803004004ee55dab9474eed5e, 0x2148d8000fc1ee744ed9ae4a40007e0f73a63a4c83f13b6001281ec3b23320f46d2c07640000201c01c7218b39a744ea1ad3b6764ad3552947640000e00e00c0155dab9578509ad49c7acad10a39ae04fc01a4a0000021bc, 0x6fe9580000401c01c018020028d80a818032e2aaed5c0255792a91623268a3b2360007752a00f142e05a59604aa000ee8840cad112a00000803803803004004be9bc46c03d2838a036074e01d949c331290c693257cd0ba8, 0x1e496df68ea27e2dca0c1e4b6002ac204a1d564cb0f27d8fb49885f7d696c0055b35a95891d5a01c01c01802232699bed5903835c6637167e5812b8001f83dc5325aa3d56807007006008e69163c076da0559036076af9d1, 0x4ace708a9a87286b48695d1ee3f0edb3e7e2368800000080380380246d47853256032d005b9a62015648000014d47891d5aab6038038030046b52b25768006c0eba86fb57ce99dbab23192d8cc4ac002ac204ab343a4f196, 0x43af0515113a767b51fc7c2c2889d3b4e2b0808001d31d2641f8a570000680b1ea37e00c0095b86053521ca6a5a8ca65a3444c85de0bbea0c2706581f0b2e611b0000060080080401c01c8050ea1e2a0788636800640d81d, 0x7828f0a3b8c726e6d111583aab2850000a3b47080001005576ae012abc7ad8f00a378940078840ca6b4ec10749c62ce69d13ee6587926b2bb074500073ba7a8ad1f802c0691ece694c4352a1fa37e00d10a02a6f4e113224, 0x718e4dcda222b0755650a00015768ed1c2000040155c025578f5b1e0146b483a4e39a5767318b3a30749d3f000e774de2503d4568fc0160348f4adca621a03cfba6b1e4658ec2540ca210df80314080888b534754dd13224, 0x46c281398a00014768e10000200aaed5c025578f5b1e0146f12800f35a41d2718b39a744fba6b1e46580395a3f00680b1d84a8194421fa3d46fcee80321a5767341d94c4e91ebf01407169ba2647cf05051116a6d2d1e147, 0x3576ae51da38048eed5e3d6c780380a3786b52725020e568e698b01e7e0e88840ca7dd35a364ae9cc5015d6a02800055dab8048eed5e0047ae8ed1c2000058f0070146f1281ad2b4938e69f820e62ce880f108194fba6b, 0x35a9392900e01e3306349921457cd0ba801c000d697d004004018a07149392900e00e700de1dc2528102f9ce1be40c999ae1ca70c0700001c01c01001006281c517d3806f00e81b39a390c59d93a203cea24835a00080002, 0x3b2000a915a20000483b1b3386b40190d2bacd87290884cd60a51c500153ea9908210000800013a63a5979c0000400008e533ecb8de000200004e68e4316c6cd6800200004e98e9320c70be800004004018a07140740d97d, 0x380714079913b2644000cc28478e3b1d9000618851919326440000200200c5038a03a0380515220e7008031b09c06cec18e38a404e28002a441cde100002c6c7e15a35a714ec9c500040001001900420adb3684c3bca6b8e, 0x31c550813ed4d640cd61ce2605f20a9a01b4dacee00030c318e2c99880590e280003a06caf9a1750714000923807000001d0362b056b363800002705f10cdacde00001c028d680200200c5038a03a06c8015220ec6c271bc, 0x25488390a3b0c6c271ac10115ce0000004004018a07140740700a2fa6b40d900322524de18638071407a0431c9ac811547da770819ac3447e0aec1584c3689d36b32200001802002d906d3891dc7e0002043b8770001bc, 0x428ec183306000c8d59ab07006320438a52401001006281c501d01c028be98631c408ee1f812448a022020006b4800033f0d92358da3f00008695d64d06c6d1f80006b0404483b80006617738a000c8d58ab203805100, 0x46532d1a53742e612832b424e7e0002654b044ce0000200004a91076363f00138d65c3e0c8800214201b28a000000c01001140e280e80e0145f4c8d59ab0700a48c64087150104e3067e04911724501007000a9f5508b917, 0x3438a91076363f0ad1ad83719cf50a848080a9ba2647cf0410062740828002ca01c3c431c6700400c0eb7201440000d0e2a441d8d8fc2b42a111c5447c4dcc48ba040f11d0062404000fd1ea0040056ca474803f9c652d, 0x79a31c4e8977c07e0002a518e31c000020021b025b8c442002aa82504a000070f10c719cfd002006075b900a2000068715220ec6c7e01741444e65d37a708010eb8ca768886da595d88280000e0c63c40100303adc805100, 0x44c8f9e08200c4e81010009e28b90500037e03a870631e20080181d6e4028a91ea03943c8a88c6ca7000bb6a15cfe4d695d2b441c86c0c1cb09884100002c6c7e41b8ced88ce0a83f082a96a3d2f43c012a40740189db221, 0x2f43c012a0a740189db22179a31c4e8977c07e00000e1e218e339faa1c0080181d6e4028a920222732e9bd3844436d0eaeca769650100048e038318f100400c0eb7201440000d0e2a441d8d8fc2b46b60dc6715082901537, 0x47cf04100627408a8000f1150500c94234480015fad93468080000e0c63c40100303adc8051ad2bb438a915a22b43c8390d818396131082000058d8fc83719cf508c6c46700e01715c6fc543656d4700fc3a248e80a96a3d, 0x45c000f520201c3c431c673f40080181d6e402880001a1c54883b1b1f805d151139974de9c20043ae329d8db4449657622e000808070631e20080181d6e402880001a1c54883b1b1f8568d6c1b8ce2a1202ca4491529ba26, 0x400015fad937482889a360006fc0750e0c63c40100303adc8051523d4700fc1ad2ba5688ad0f20e436060e584c420800016363f20dc67118d88ce01c02e2b85420245d4b51e97a1e0095203a00c4ed910bcd18e2744bbe0, 0x1e20080181d6e402880001a1c54883b1b3d43f0ad1ad8368da339fa04044e65d37a708886da1d5d94ed2c820000038318f100400c0eb7201440000d0e2a441d8d8fc2b46b60dc67150829652248a94dd1323e782080313a0, 0x3748b8001f801c18c78802006075b900a35a576871522b44568790721b03072c2621040000b1b1f906e339ea118d88ce01c02e2b8df8a83808b9d12360414b51e97a1e0095053a00c4ed910bcd18e2744bbe004000007063, 0x3748d29bd3844c8010ba3e43af05c632da0c1ca9d86244436c8d9bb8dcbb1590991d6385f23c22f68bcaa97123eab08f8009e247c8f800aab3c4b897100061d29a2f9908bc004f11c23840024c132264002024954b489c4e, 0x18288266906748fa01311f000930608c1000a94600c00009304088100003a879bf22a18c78802006075b900a2000068715220ec6cad19c3d43f0d695d8363691710d818396130f821119cfd08c6c405c570a845444d194cb, 0x1302600000ea1e6fc8a8631e20080181d6e402880001a1c54883b1b2b4670f50fc35a5760d8da038081cf9f802ee9d1710d818396134673f4231b10ae15047e96a3d2f43c012a40740189db22179aec06788178c8f9760c0, 0x1c3c68706300400c0eb72014548ec1018ce3c8719fa3d4400009076366b07e15a35a0700b91537f43c8695d81906c6d1f804081dd391f4945604ad2d2268ca659ba1308d29bd3875c85d0e905a0d4ec8d9bb800080002a5, 0x7c80a0991f8346fd9b32260c4f0515000a1d43c8a88c15c18c01802594e81120627eced9131f80015541402800000800a329968d11320042eea9c65060f68884e4c92e20012607b0f60008ad0fa1c3bc6d40c8a64208f800, 0x46f4b5651812dc90d120286cc189db22179a1e040bb15d80791b22099a8a8004f24a28d8001ea0380740180201c18dcf8f16e402a8750f22a231b2a022b6548ad10000241d8d99c27c3f2530f87ea05c571bf1505c4c0a43, 0x762ea80f01e0007e8ad10700644d194cb1308d29bd3844cec50ba1d78341a9d89c19607cddb671960000e81c02e00dd380e0c63c40137201543a87915118d95cf95b200004a91076363f2530f83f47a8ad0ae37e2a10122a, 0x2aa84cb524f2d28f26ba3b526a28e950947f4013ca3f00085cfd1ea47e4d4aaa132d493d4123c9af40d499d247e0010b9fa3d45a51f16a438a5941a3a9f6a4945cd79f87491f800aaf3b91f000aaf3c11e000aaf3bd1d000, 0x3d43291399b4eab096e9c70f88ea8aa4f51341ce92170f8002661ea3a48fcb4a3c26aa4d09d085147480021c2f14211f8003f47a91f9352d28f8b521c2f0a591d509524a2e6bcfc3a47480016a2aa9dcbc4d12f0000f54cc, 0x1e22a00153744c86d003c175485dc60621b6cacdd1925a23b0c9aaf0c8e940fcfa47484d411ff9fd1ed1c23800097cfd1353cc8fa9aa8340a129cd23a000930320640002a2872237ec97e6881e0f0f343107c9c071c001fa, 0x118d880e01715c6fc5439f6cae9e4222a12c5604a8cb30290df202826471e06bf33748a8000a815cf907c50e2a45688000120ec6cce0fc00471d00238718888e38001f07e8f5100003438a91076363f0d6d0f22a23057063, 0xf89200000e0c63c4010036e402880001a1c54883b1b1f82e84aa217a4e7838a3e000a94510a20005688389a12eec51c00001d438318f100400c0eb72014548ad10000241d8d99c27d14cadd0f1f84548fca61f0fd6339ea, 0x1502b9f213284656c7e50f22a2312e2581450351f1c779ae883132b32492111193326000311fa3d418e870020034dd0da0003c36d0bad11d864d5786474a07e7d23a2aa84cb52824793f949a8aa1064c002234be07a68ce0, 0x11800801b72014d88a915a20000483b1b3383f0fc1c7346649d107344488e4301e0c4269e69f80013c5528730e60028750f22a2305732b7ec189133b638e000f500ea1c18c78802006dc8051522b4400009076366707c3f5, 0x2a441d8d8fc2b543c8a88c15c2a11bba00c4ed910bcd0f025dd8a4800143a879151182b8543b679a8851f0003d4038318f100400db900a2000068715220ec6c8a9f881aafcdd1f8000038540f184656c31c673d543a87915, 0x2a43e0ada382b4400009076366709f3f58ce7aa87915118d887e01c02e2b8541812dc90df202826464cfc23e490afd981ba3260000706300600924062744e8115a480013c515a2b0003e0070631e200801b7201440000d0e, 0x26a4d8aaa4fa0e55d3ccd336a002789b53260011500ea1c18c78802006075b900a2a45688000120ec6cce13e8a656e878fc22a47e530f88ce7a80b88c37e2a0c9d2d22632cdd17157e32c0000ea1c18c78802006075b900a, 0xa1c00800a5c1954dd1321b4000790bb8c1b67e03223f444e94aa81f4753e80f0003d45a8ab24f3268f22b297336f5d1f800a1f43a54adb4b27e0002234be07a68ce019489ccda7558464caa9873a46d50b8ca00097d1f969, 0x7188dc0f984a6e88c0f0005cead08781f0007a80750e0c63c4010036e4028a915a20000483b1b33943c7e11523f2987c3f515c231fc9328a656e33b6235a1899581e7406660c38c3128024301e0001891c1fa3d456883863, 0x9969629b9715b291dd138c1fc6100f81e0000700e81701c18c78802006dc80550ea1e454460cb6d42b9fc95220000483b1b1f8568ce11f94c3e09f4532b68a91c3f58ce7e8f50a83025b92193247c0a00f3304b0b6523ba2, 0x20a8bd09a89482a08fec77194001201fc494b281000001c3c68706300400c0eb72014548ec1018ce3c8719fa3d4400009076366b0ad19c1f86b40e017a1e454460ae37e0808fc1b94c4f87c4532b68a865bf96d407a96913, 0x2e20012020a74432c0000ea1e18c78802006dc805100003438a91076363f08a8e98183e2531081ca6423388c1407e8f515a3386b4dfb9f6cae9e4222e0414b489a329966e91a537a708010ba1d718cb68353b44446cddab2, 0x2b46b47e0e98183e072c1a1506fcce19021114c0b8ca38129865aca3f908cbd02e7405c6338ae3ceda8313b6442131e245426e79c000f10c719c0501da1d43c8a88c15c2a0fe22405d08db317a0c5151db2263ce002789e7, 0x44436d761f80006fc0750e0c63c40100303adc805152a1e4544601c20000483b1b1407a8ad19c3203a6061088a605c651c01f83e2530cb3ceb64f380000603a8750f22a2300e01d0c63c4013720145488000120ec6c501ea, 0x3689f41b1940000180ea1d43c8a88c038074318f1004dc80515220000483b1b1407e8f5191358568ce0fc3b005cdf8e320207a338e93203ca061088a6328e01e7a5a44e65d37a708769da593f0e31001845ce07800537, 0x60080081c03adc80515220ec6c270a0322000070631e343e871000060080091503ce700db7201454883b1b65e3f077b8e03c000071150c63c687d0e20000c0100103adc8051ad2a441cad31b1f8670d601e8886406501e, 0x1d43a878f10c607aac00f22a6444639c03406db900a2a441c5031b01c0000750fa1c4000180200207aac9913cee51c410d1eecbc0f00003d564c880e0c743e87100004004839d8214cbc860ef71c79c0000e0c63c687100, 0x35a54a87149408078be991ab2318a19c593c32935b6409c0380001e01d56d2b00a2a543891d5a20000c00d5f27aea18f01b3220000755b4ac028a950e14c48c800020020700eb1e27b564633906643f40f00020000c01001, 0xa3a18cee8840cac3d9d8f22a40000701900600800b8a6e43c4be80001c0640a9002a007a878a81e218c571152042319110332c738a900001c0640a8030045428786322ae74461966c40780000301d56ead1234b42992b00a, 0x35a078001ad2a66b400012abd572ae8c625d298d680003c03c8500e032060018022a143c3191573e230b23653220000701902a400018023b00780380a2fb474319dd108195b6b0f1e40780000e032054800022a401c0517d, 0x2a403c0f0070145f431a5535a4588c9a272c6440f0002be644c8800214686449910005480781e01c0640c0030045428786322a230c8b9f6ca5900f00022b43caf9a19666440000e0320600180103c03c851910145f431b96, 0xab15648d01802a401d339d2be438cb0f292ad89998ef1b4138493f12a40000f558ab20380c81802a00c851d874c5400000e0320600a8030040040f50e39ae28a855dab95780380a4aa464d147603c0000701903005401801, 0x2a4408f395f21d255998ef1b4249f89ac100c840180003d560a91022a0048be80a01c06401001006e2a87d0eab24680c015200e7ca10fd2c925599b6521a2482705f7e279c0015003c048be80a01c06401001006e2a87d0e, 0xab246aad55b92b0f46d15200007aac80314c48c0701903040001001a1e54d993901fa5400000314d4789180e03240001001ac24f4d331e00e029a001e0000380c81802a4000180200207aacd58024469c517da1d43c05150, 0x3d5640150e18c811cc8010005400100e0062992d01eab246a8f123ab556c0c81802a4024a9522846b0beba100e3c9879e71c6008000ef1b4facf380003d56401a5a01c0640c01509c6b0403692fa0000100e0062992d01e, 0x1e2404e755915cdc8022f9a1e7a81400e404189d03663460380000101e38eac95b1f0568839fa3d42584a8030f0205d8baa180305134ff4468d90c84d93003800550aaec2801800a31558138020000040701503006401a5a, 0x8a706c4636202adc80638e028010df9ea74ed94072f04874b489a329966e84c23489c85d005067188d8fc00e000005cfba701e2a07890139c38eac95b1f06fc0100ea5b32d133aa0f024c0180e0000040136573ee9c078a8, 0x600978243a5a44d194cb4b009d1a53775485e8325d0f67e24c38c308038002a516209c0001e73ce304984b7540780006c0e2ea80f0000035648380f3b06b0ad19c23e456878fc94c3e2060e931632a2210135e2a0789ce, 0x8a8899df8cf17400c4a800a5b32c360000022503e8030480028c02403c0000080f3b143eac9151186b1b1015028568ce0fc3163c5b900c0082a0839bf3f47a88fb8e94c3e2060e983632a29c442b638c809ce35e0391c01e, 0x77e85dc632d19e2e8fc106132fa29dcff2f6401819500013c8ac90000044e65898a6f4e10021d7194ecfc099162000078f21b457486d5937e7a80f0247688983624a0402544a8000035640f00f20238cf50cb594e80c9025, 0x21b030844352027387e0f894c369b900c6b062c72c1a118d880a81415c0117c9bf3d4e9dcfb6540e8b83109547abc0588202a00800000100841cad2f001e4047195d21a030ec1fa3d492865aca3251529bd3844c86d0021d, 0x13a00c3909473c54000001ab2078df9ea38003c540f12027386d15d21a32d6c8627400945809d17400ca800000203c7915a20eed1d922612e88c01895160001264f21602540000101e2a0789ac2b5564ce1d822b43c8380e, 0x42ee31969f84b241a9dcff7d05ec803032b200000d5915cbe4df9ea380b64312ca2ba4345400f3b0568839fa4471651236a26ed39a9b121b6bb12ca6720c589f4152000004078a81e2404e70da2ba436ac9bf03c542968b0, 0x15003cec15a20e7e911c591b68909baec652d4d2ca6721e589f4159001564df9ea380b645423d01e40471915a1e41c86c0c1f1298ae80c008230a9226400565dfb8c0e45480000100841cad2f012e030fd537a7086d0021d]
private def sub_c_0_2 : List Nat := [0x2a08f4df9c02027387181565e57465ad9594189d002e2a4e79b195944c5f5df87205c0000080420e569780970187e90da003f085d96a599f446df417b2dac0cbe8009e45b4b6800003564572f937e7a8e02d90c4b28ae90d, 0x8350d5ac4a6202368e70203805411eaf005c44e658b12a4b64dd2226d4d389b80e000afe272652a40000095a3163f2ac915a1e41c0710d8183e072c1a3d42a0079d81186b1b101415c3c5b90045f267084435018d6253020, 0x75541817020000932790b905c002a984604000287d5922a2307880f3b041db90040180398d81573ad88cb00e00000687d5922a230570f16e40117c80c15003cec15a20e6fcf518b1f8670d63620280540710d818394840f8, 0x62e4001fa44c88d2f84d1641ba68ca730ea250984800154eab04808c0000080900c41cad2f001e3c8d65593383f0c591515143cec1bf3d447e530f865d031f50e91c632a0dc5348656c1052d2268ca658c046889801a17, 0x3e064065020000004079ac2b5564ce0fc3160240350f22a230570a83b041cdf9ea1e4c880a0155e00808695d65f030230e52103e21aca683438c6d23d090eac5c9139962c44c44e5b26e91136a69c4dc100000027a8678ba, 0x18d0007000a1f5648a88c15c3c45400f3b041c07006012d000602063695c5d0151b433d9130f1bc038000df35e33c003f18963bc8699494c4a6484672022e8000f115003804b4001943c079d82b462c7e1ac04119c808df, 0x146c200400015648a8f1a1e03cec1073a22e86d02094c4a4acc9a174001021db2024a47e0f78de5407c194294fc0ac80020238d0242127c534aec3d8ca760a80003283e1f80200015648a8f115143c07018034071ce008, 0x2a050462f93f4e9db28930061e06442e9f5501110db3774f227c0d0c8610311c7448b29688ec6748e8aaa133466d06b22d44eb753a8ec00055927ccf3460000080f1c7564df9faa5a8ca65a3444c85dd55061900b80197d, 0x2dc3b11c0031260b9b1cfaa814f2069c717a2f4001a32aa4d4b4a1c2d62f4da3d617a002789b6368000ab24f17864dea9a30000050da17a8203e87d5922b110718f82b62a07890139c899d5537a70874f540c15cf9099423, 0x287a9133aa17a2e06380317a00152cf11702e00000143685ea080fa1e56aac99c22a3f0c590794c3e2060e9195110719d821b14cad8cf1503c4809ce44ceaa9bd3843a7a85741b302f909908c6c40500701500acb8200b9, 0x2b462e0d9817c84c88095b1183c4ec1fa470d95121ba81a18a704860f8ec5d50c109a1ba7fca94321f00000101e2a078d0f2b5564ce1151f862c83ca61f1030748ca888404e70e33b04362995b19e0384636202a01597040, 0x4f555922b43c838fc94c3e2060a801e568ce18b1d232a220e315c33e0d9817c84c8ec10d8a656c4636202888dfb25f0f800c4abaa05c748daa170f800111a5f9a27aaac915a1e41c7e4a61f10305400f1c62b8748cf, 0x8360384636202a015970400282b97c9ea3020a1f213217a1f076003170ec5d5095a7288266a1da834fccbd3c188cc0b586205000270d492d6001260c41880000a8141e2568838c7470ec5d3b65180259980626cd219120ec, 0x3383f0c580f3b143c8a88c6c40540a00e00a3c4541073d52987c32e8181007490d19506c67c5388856c809ce2fa90c14028000004078a81e343cad5593384547e18b20f2987c40c1d232a2210139c38cec10d8a656dac8cf, 0x768ec9130482f4095f212612e00c4ad39a9488266a1d17b506a753fa9a65ea60c46605ac310970013c67954b17a0000a8141e241c60097660e9db2862494d9a4322412e0028dd5608610c000da1de6507c3f20f8000ad559, 0x210d607298b02a0528788c15c03802af920e7e8f500313a3006436540ebe8dd1bb23713957a000c8cb11d02607a84e102891a0a08ffbe117a0000080f1e44047195dab2456879078187604636202a050572f9150568f50b9, 0x932790530a600152cf10a4148004f2314628001fa594bb0c4ac817c555098bc51299913cc81125ac0002e30e2f8763d317c002791b71d800000d5937e44e96ccba6f4e10ed3b4648d10bd0601e2a07890139c568ce115, 0x4be875d5d06a762f43909474ed8e349c04b2274b583c178549b306212e00000d37a708769d81502943eac9151182b97c9fa3d46e8c4b29a46b5493a3531468d600646588e8aa96a2ac2f0c9a3c7aea5c5e0000a414d5a1a3, 0xa0d4edd3b638d2264b58bc078d981400000203c540f1a1e56aac99c22a0a06d444202738791071df030843583163f03e0e583438c071d8118d880a80565e10c8f95d0282b97c9bf3f47a84bd2d2268ca65a34a6f4e113217, 0x760ec000012b5564ce0fc31603cec50f22a231b10150282b8070055f23c45410737e7a8140ef1b41f08fb2f819110ae8431ca42071901834738790975e08f4243ab17244d194cb18026061a34a6f4e001a174be87439094, 0xa0d4ec170997667e0840f894c3bc6d11f768251d3b638d25ac1e3667046241400001e3c87e18bab24545450f2b441cf524317225c778da0f879e063b41ca1220d23d17a0007e18b22b43cad10794d06c7c0e981825c0051b, 0x7690cbe9560003c68780f3b0568c58fc05119c808df3e064065028000004079d8a1f5648a88c6c40540700520e568140085e0030ce0fc0282b97c8f137e7a87903b17b4b489a329963004c0c34694de9c02700685d2fa1d, 0xa708769d9b66d4054079ac8882b8f50bc2a4b2195a00314cb56a8e1178000fd1ea3746ed641b60002e8079ac050024ad5593383f007005a1e454460ae1e22a0ec1073d425e5313e2ba3e222453818404ad8e939c6bd91014, 0x47abc05e8482268ca65bb418026061a34a6f4e001a174be87439094a0d4ee348991886d9b53298ae5ac9383c1785496432b314b55660e107ac498c96d0500000a137312d4d6a97b314c65600342a40000a50fab245446537, 0x1de47d8a15d01c000ad19c1f84568790712f2989f15d1f114d8995b0780000080f1746b0ad5593383f0c5d0f22a2305700e00abe4788a83b041cdf9fa3d40a0049561de3683e11f81911072908203068e70f26440500a83b, 0x2b441cc28ac8cef9c7913e7ea25c00008012d6c1e80001e76083d59206658d64679227448b02829456c1046407800083a572b5098a813e29a3bdf882800003cec15a20f5668791501c0145d19c3580a00c01a038e700403c, 0x685cab50605c5580014a33eef8ab00001e56aac99c20225c271d81785748fc678ca464a900001e3c85eb626440188f8002607a80781406490cbe8bd001544190320003f0c595a20f06df38e91780018f35b00c2b8001d8, 0x3f47a8cf94a8343e04b8ae01854877be72605597db526826040b036a5a44d194cb46809c57a1776200e830c812e00152cf115e2bc0055106c0d800001260030079011c7564df9ea028054192435fb4b489a329963011a027, 0x280541923d5fa121da0b922732c60098a6f4e001a1d0e42529dc9313214829ae72d60001e80f203566530f88183a4868ac19506c67c658a656c570bd6c4c88031520000042703d01e760c71011c656aac99c1f862c839bf, 0x4fd53704e2bc590039fe320db000ab203cc28ad8cefd4791520000382703d01e760c71012b5564ce0fc31641ca90ef1b41f2060e52102b60d4648a62b87916b6c4c880307c0000040600f1e5564be0da1de568df9ea, 0x9974de9c04c09a87562d3b3766dc0015a20eec8db1ba001546ab03807000000d592f8030779d329a03c808e337e7a80a0150648f57e9b617244c600030a21c84a49336e000009fa3d4efddd9b6446254590031803227f9b6, 0x12e1f0a69d319506c7795215c6dc729081f109a29c642d63c9b132200c1f00000109c03cec15aab2670c71011f862ce98ca29b06c7795215c0301e8e320e6fcfd1ea7ce56cbe45336eda57db52684500bd0170706e85c913, 0x2e0098d97d02abd1d333344c8e09900312a12d1022399ae6d0a25c42a07c2580001c03cec107ab2638570e3202614560ad8cefc6060f227c529f116b0012461c0f20be7c04b80001c03cec15aab262c7e04e3386388083d, 0x36ec3da20040960012b80f203564e88e3842fc47795019e7a80a015486c6daf97d0466dc0054faac08c1180000241c3e25701e5ac2f9d87e24361b101ab2230a51d11c70847795010d14c840cf158038fd1ea012e29ac805, 0x23e52825800018022ac9073a295c079d81c64061093e260fc4778ac19e5405e91f6882dc8f800ab27440788c041030c70ef2b3298b580020e1f12b80f3b1564b58b70be5044308c7e25287790d15833e29c3621038c8084b, 0x95e5ac0015000cc6d8d0152a0001c539100a0558d95000041ce8a572b4081f813a83af9c7791f0015648387c3a295c0700f3b025c719010964207c4808c8434ae9297e30846d14a94c12c0000f3b00384b84b0f841eac96b, 0x63ebd00b0362d6ec5e38b9a5a44e658272d60000080501f564a515a84c712108e320ef9c77c1d32876086c808ca33cdf81402a0ed7b16b766f1c5cd2d22732c139b7000006ac94a01e760b58030a01c449c932d60011c057, 0x5e8c8004a2602ed61d306c03c8185c8031602541292644133493be36680981280000a019c51b70000042594dab241c3e1d14ae038079d82b46fc8f94a7cf0987790d22c71067c1d901084ca0e3870504a8008018d00029b7, 0x2434078f225238ca6d5937e7a8243ab17244e658c01314de9c00343a1444a53b926264fc026000006ac96b21003cec1070f87452b9019004347184b29b084be14a2743e2320f215a038df9fa3d42b82f9b763605587b33, 0x12a2e1118260008182bcaf04c002ac96b15a3e08404b29a41c3e1d14ae038079d81c6406324219003c8be0250100301330f6880185bb6204a0000080c011564be14a2b441cf500f0280541923d04cbc17e80522cd0013000, 0x83a014e21ba5e8c81c18170700985cd2d22732cf6d37a701b43721d5a34ecf70250000040280f3b12447914d20f564df9ea0280541daf604c2e4898c0006144390949266e800001ab25288680f3b10e02fbb478e098018af, 0x6284f8aec530960007490d19514c3e00004c671aab1327c574844530960007e18b0080159e0260000040700f3b056883d5937e7e8f507c4ae7442594d2d64207c0259230e0790b70be504431508a70d40400c21a529a0426, 0x4a002ac80f20e568ec00e0780940c01a0386f0c703d20212d2b9d10f84e8a515b6d6082400da27c434acba362801407000ab27452b80f202d549f14d2bafc5b5c801de65084159746c4c0287c00062c7e19c04c12cad87c, 0x3b60000655937e7e8f53e72608a4ab35238ed04c081606d4b489a329968d0138af42eec401d061905580000100600c000015f671c0001154c6e8001391f862cc80ca2d60007e18b1d23bc86c6b2a00007e18b1ca4207c46a, 0x2b65f114c0c9127f1a91c7684da4bd017070500febb217244e65d37a7013026a1d58b4ecdd84c001564df9b617244e658273fa002ac94a4525f0061bf3d403c0a0150648f4ed9b617244c600030a21c84a4923f800000afd, 0x22a55a87a573a2080d79ba3760006d13e83a6e80043d7e2434d780027456e1e1560004f8a695d87a5480000eab26fcfd1ea01e62c7e04e272670d60252a05adfa8f21be4088b81037519ca90f12326885703d35e030ab14a, 0x22a558dd8e41ee45cfe0e93210f62595d3186520d46a2ce421f11fc00003eac9bb22e3dc721152ad43cfe0da27c32a534952ce3e086be23f800007d5937645c7b8e422a55a87c3d896434ae98c32909a35167210f88fe000, 0x15b0f24a086252802131678424046f9037da8000055901e458e2467340551000001c6406109ff001564e8a573f803cd78da0be4f8dd0cf1f07f4868ac92a4a4acc917da55081c212b2001f39677c50846f9fd00156407d0f, 0x328800df81402a81c0634000a0ed0ca21766f1c5cd2d22732c13a24000884018571341e24ca2100014038893924884000015ec864001b763681c000080126dd8d35702a818005593a295cfe00f0406e8d794d83a3bcfe908, 0x63e0591080001f098e2116842552339291bd564fe8ef83a650679bf442ec5d9bc71734b489ccb04e88400036070da11500036ec68db80001c130fe00f4af564e895929a7f4778cf3890846f0e340c5521c14122d19c94c1d, 0x18d0002b254320d838bb378e2e69691399609c1b00001e890018500e224e498710001d42b9774480000700f09895eac9d12b2534fe90d1df074ca45c19e800fe42622c712109541bc38e1c14140c890db80c6808a802a21, 0x3d431c600c11913fc3880001c130ac94dab27452b9fc01e7f47790d15833e0e9948b888496967842404819c440d1ac9483669ac3c02836000038261fc01e95eac9d12b2534fe8ac1de33df68b740d074ca20037e0500aa07, 0x5e831c0000f01c130ac94dab27452bc211bc7fcfe1548705045b8362103e23212902081a0e8ef37e7a80a01540e031a0005076864388b9226300018510e42524903b00003c6f010768f1c388031700b8578959a41c4001fa, 0x12a88c3680001d5641b108099170ac94d3a295c7c41d1de03cffa003f86fcfd1ea842040aa0de2cf1921c42616e0ecdb80c454de9c180664031c0b8711734b489ccb3db4de9c06d0dc87568d3b3dc0ec003ba0e21c400001, 0x4af564e880e2b25341d9c484c59c1b1081f11a8949fc15a37cff9037da5045ba068b907477a0037e7a80a01540e031a000564c8641c06d17244c388c085400c120510e524c36800aaa5d43880001e7fdd5bc744800c5c0af, 0x1f0550fec2115840df683600003c26257ab27440715929a7fcfe03615a0ec4318e204551f6c212060d80055906c2b47c10801e1312b9d101c564a69ff3f80ec6f903388fb50346a84c504949670dad35878050760000784c, 0x1ca2e01b0001ee390840f88d42e0001541bc38c4b87100003c8b8f71c95641d86d1caf886f0e33861b40055901f098b3be22103e23506d0003dc720ef21b1ac1d80001c130fe55901e95ce895929a7fc1b0da0be6e86798e, 0x17031c0055901e4e4ce1ac04a540b5bf51900001b0180355640e1bc01c130fe1524ae7441ea07694030638003163f01295066c010028066dc1300000eab21301b14a2ac0d80000e098548fe55901e0d88b86d3a63a438be2, 0x7b566af55cabb0c0a695d94c67cfbc1a1e49ac8b18b4a895c0aa732102f40d01c0f80d80055901e0381b0180340706394a2ac1306411701c0001b0180355640e1bc01c03c639171907f0a903d0dad54749902cedadf118c, 0x2268ca658981808d29bd3800685d0e85112941a9dc3b1323105f4435900d09bb2c62446c5f80005c97c5f1552d45a49b14617e31dea0be0013c8dc0c7000932790bf17e00000b010f8000079d82b441c0751da3818c5700c, 0x2b5564df9fa3d41444a43b74e2f8e02593f0b21a713718e0000751c0c60f4f51dd06c03e8e8ae01856aacd5eab9574a54a629a1792a01447a41c9d1d32d062df80843e89ac190152b69cc8687c1e4658329bf432121d58b9, 0x4694de9c22642e8768353b18e00cba8c02ea0028e06307a03e8e8ae0189500a03217332eac9bf226054c59dd0f8212af55c3d400cac97513a4ddd3c842b07b55fc7c06620db317500000582975000005811590014dc07996, 0x94c534ad1d32d062ce8d1c0c60f407d1d15c0302f25402856d3990d1087d1358f2274194ee9ea47a2fc028062eaec9d584817e00007d1da3818c5726b07a030ad14d0bc9501901502874cb41d8abb564df9ea17244d194cb, 0x83b0c1f118c272435f846b1c85d40014a2b72505f800ab9574a695d92a1780000ea3b470318ae0180f6acd5eab9574079072b40d8a515b94c534e985e4e69508681517e0680e3a36280141b000ab241c0755eab95741b14a, 0x3585ac644532046dc0055901e4f8a91393386b0644532040d80055901e03aaed5c0c7578328360bc2fe149751e41b4e98e994cf88cf8b801c0002f0630cb572aec308524e4792572ea5d40005e02557aae55d9cd2508415b, 0x1bc38cf820600042840200400000271d835915d0000001f5640755bab557c1b1b735445c368c83a66421e80e0006989ed61abe29a8f123ab556cdc2573a26a8ff9c42c7200811aa0004e4129507ce6e00055901e4e8a5156, 0x1385020600c8180008009c2b098b2940c0004004e22a4ba20200000428ad107ab0048ec10c40095d0322119506c779427e343ca9c992180008b1ec3892111080020e95c9f14d260601f88ef1584c50320600076067be4, 0x4540100280645cdc5cf8a145e001169d922ce05170003f67b0f89d945a0028d1f13e20018bb320108a80000e11912cdeb6565201912000aa46f4de8002ba5349f10a2b441cce20087e42114a060300680e36001009989a06, 0x3d88de0ed5c2851b503000abc78e36a3700056883a377ce2f0778bc0003f0c58e51f10691b80001c428ad10727c534ae9303008192b9d17e23bc5613145e0600d01c6bedac0400c32875236005210c4d0300001c8908a92e, 0x214568b441b284282879539322800015a3163f00710c40c4e8a515b2d68e11d107818394569251400600d01c6c0e14060a0000200270a0652018500001d23be0da3a000534aec3f4700000710a2b441d030bc4ae74613116, 0x2748e1f812515a428ad3f1118368a8a3e0300680e35e0100318a33e00a230003656520191f00027c8e11c0001de4363623c000038862062944287e0a03a6464fda3794d570a146d1400000710c40c4e8a515b2d68e07e18b, 0x2ba4c02f180453254cfa002846448c9fb83c1780000e20e42886206274528be17914095ce8bf015a4944650f2a68b80c01a038dacde1517e82300022a0080140322e932dc450a2e000038862062b641c502573a25281023c, 0xa944d89b0005aca8080272138ce0250bc282b5be7124819f911525cfd02f00010013a879537e881800025272670b59501001387e18b2945f0bc8bf7e5578f1d0f3a654e201913447c60f0a00000949c99c2a03f0c594d, 0x300048980e38543c85a89110013a2b85c7684068626a32b42c9c98b7c8eb4478d38daf007894407a2ba201c89a8031380d038e5551381530e364edd0d9d6308940d20c303c4d800834ef84d87a1381ed7607a000a943d07a, 0x2a10328626a32a6b0488b5a17428b5880272138c5c570b8ed03d09b30a4aa0f3c111e788648d3759100a2062391352072701a030caa9877945be170a00e48b8003ae78438050000118540b580e0bd560d60fc29a5764a942, 0x38c01306d20500ab6a490d4c04009710c7402a4e0005b89bbf7490001fcbf41e437c810f18ce9040014d01c2302f5583585aca808009d15d171027d68fc0000e11817aac0fc29a5764a942300048980e38543c880cb3, 0x1e261438bf98543c929000002bdd2880001c3f04614d2bb254a118026017aac1ac0242009c84e6d2055281e283c3c4c283d6520992800001d4304605e4d4656ac1ac025428b59501001387e24130a4a9270f21be40a33a50, 0x4d4656851508184aa59939316959b4a620280f5b53532dc4ddfba56000da40a0154c4010028066dc9880000e21c6009814d4b0c744d008018f143e353186188b740e4c400000af84b0000b598b0300680e36070a0312b000, 0x4ac9380c01a038da1ce014010030132620f8944618d381cfdc3126426e51e2522e0004e41318b620d1470264000005782620000384605e0243f0a695d92a508c0130ab06b0b5c441c70a87908009c8b8873f930b078f150c, 0x4c46b0b584e4826149507c18634e070620e3120a29011e4d11fb814360992251474ac002789b03600004615029b030070fc2bb254a11802614302f26a32b560d6012a145ac4013909d11071c2a1e48b8873f930a4aa0f1e2, 0x2a90a8489023ce17080a2e8daf007898588026c2bbaa47e000070fc118534aec952846009850c0bc9a8cad5835804a8516b2a02009c84e3170311f90e4a00600d01c738020060266909452941e3f67891725645c0009c826, 0xab06b00909116b428b59501004e427457204550f3c2a202171da23f11e789293f9880f050c0c91a6ea92812a0300680e40e186998040096b28fc000016089980000e1181785a8fc29a5764a9423000489855835820027457, 0xa145b1042c54dc00279208410001b48146d4021a993743111871c2a1e4fd5d51b10b8b150d03709adb22d0a34d8001260a31460007e18b00a019b72690000100631d4cc0011700e1f8230a695d92a508c0130a1817935195, 0x28a3c9faa4e7546c51a85c8aa2a85126e9466620d08758a134e84d54e8220548c1838134004f24602a4004f22e02200006639f49a9252510e001260660cc002a82a50ceaac6eaa80cc21c54add0cc000338885bc19c0050b, 0x10e0004615009a0600d01c66c0113484d0000384605e0243f0a695d92a508c013009c202ac1ac47e4392941e3c48ba8626a32a2445ad0ba145aca8139316da53301402ada934a5863a0203e1db6a6c4c6496e26e9b038c48, 0x4d4656ac1ac025428b59501004e4270fc316534ae930301254a122e47e4392941e3c490426a502540600d01c10ecbd288aa0100310c16c690516252561e4921b42640281340032f4a20200607c3b630c69c0e15400002269, 0x9cda40a0156a621c0431d1ba000070fc118534aec9528417a8504d1e060098558358048b5950100138c5c57204fac5501803407043b2f66cc800400c136050c2a6483ce14fd89b000da5b2814012d4c5500001d4304605e, 0xa17428d251052269e86a8c3480004004ea1e54e2017000003a8608c0bc9a8cad5835804a8516b2a0200270fc316534ae9303001364a8f028426c8725283c7ecf10dd0300680e08765e9459b008018e1532256028da04d800, 0x27254026be7a189a8ca8121222d6858fc31623c7e90e8db15db28f1232614811540122ba2041b34e79d3100c29c860dc85c75634ca21c89a89c06815544e61c6cd0d9d64a06906118503c26800002c010c000002be4d3800, 0x4cc134004570df100811540f8189f58c381c404699ce756170f3800ab0404aa09116a9aa8594292b0c07a078830381df08b2aa4d4f31872d283cbc1c89989c93ea279fa9085a2441160004604e01c17aac1ac100da40a887, 0x55a22c0009b1185409c80e2e01340c01a03821daab2f0101340000e100139b280611817aac1ac6d20549c8094c4051b545720426ca83e7a189a8ca9a40242445ad0a2d63f0c5beb09a8f92c185254fe89bb101171b4f11e7, 0x47e002a85576168fc001843989d16a8a3460002791cc398000b286645c00285d0a4ec98cb2d107a25190e1692ca0015287e0fc0029ca7443a3069d9760002444524409e5d827800025560791028ce79c000a80f8d4c31137, 0x849d0518c16fc938001843989d1688a3182109bf24e000904c52d10dc1fe9ca74a8287460d3f32e9200024c0fe1fc002af3089d1fc0d14820004d01416b4283f04145c8c15798a5aa28d3a3871144d82523f45c00000a3f, 0x4e828cc4a6aa1619a6aa1219a7a4aaa755aa64ccdac20cc0013504f2ec68c0ad0ba148b9652480cc1980009aa17428511650cc93823a5055e6296886e0849d19c0c10cc000c21cc4e8b446084270c9400024e55e6296886e, 0x2542cb598b4ccc7404262628cf0458430e2770809e77f44dd880dd4c8d148dc26834d20fd8f48e528c214b32d88215a0470006260d426ab04040aa6aa174283d04f4e85d8518c10cd040e62305981099c37e08e1080004f, 0x74416027a740c028c60adb96ccc42204400093030060000ef83d058966160002a50b0160000977d64083300001c3f04604d2bf254a150c0bc9a8cad0a1364e4a83e709c20087558358da40a8876524a8c2a58028da8b01a4, 0x4be36c279c87569c0b295596661ce7857998b44681d07a6abc76044000690b2a5f3fc9d06896500142e851c84e0554c3d0d998a30684eb44e3492f0611852dcb28000c028d57adb3342880050b23756080c9502542a0d0f4, 0xb0ef83d2b40b32cc2b80062898a853e7254614d20b54d542eac1013cefe89bb102361115a0604e897c9b2053905a55aa702f0556881872594367528c5173ac22000a16f9c8dd0a36004aac1018e4690220e08ea66451274, 0x32b4284d9392a0f9c2708009a43aac1ac6d205443b292546152c0146d4580af9a402542cb58fc317254a10473c50785403d0e29883310108879e3900c064fe9bc38426e6c188264237069a40f40ae1a22990408524821000, 0x136230a813909c1080c01a03821daa80807acbe878420000382690e1364e4461507ce17a8626a32a692ac1aca142002718b6d20500ab6a10eca4c292a08543ce995307a77213266202990f39377f41080000ea182302f26a, 0x843c28626a32a4d04d9a40242445ad0b2d65409c8fc31715c55365204550a70097d7101313102023c4e705c756f04618d30c50383840c7ea6c0d8c414dc57082c920886625446a28462236b4511e998238009e23d422000, 0x3007043b140840004d88c2a04e42381803821d8a32f01011c0000e11817a850421e143135195269560d60121001387e36902a21c2395f21c5824ab291ba508c29e283c11c0008c09c0382f558358201b481510e051b550a, 0x8da3c48b185880328a712937215c002572a55700955e3a211e0e84d000558a50470002300704e10017aac1ac084248911177f21080000ea182302f26a32b560d650a2a02009c84e1361089a0f008f43ca997007a438b00dd, 0x2a54309888f1fa4382b92d2e8d2d0c0f130b100d3858ab142d350b512233cb39b932af88cb26b8ae171d58d32887226a2701a0555139871b3436759281a41846140f0ae0009892525d0302c00021c3f447951ad6496ac012, 0x6526142c26a32a3692bd5819f428561528801bc3e062186164ba1677c4d48950146d422c2c80001d43135195a142b0a8b147ce05c9536a81cab4d90590005446d2572a4744ddc1d8808dcf10580000384604235e5446d257, 0xbc0000708c0846bca8a19636020060576522b28e9851b495ca950c0b15628526a19e654d205929c789a5c6d1504b466071628f9c65017254711b538482b08470196620fe89b85900003a8608c0846bca8a1963602006057, 0x180210c80e1186bca88da4ae54a860576526168e8ac0b257cb049519817aac50a4d433cf012932a3a0d24902a8f898742a82a4a80a12d206daa133fa3ca4ddc23101c015c00160158614060084ae744569917ce7b096b4b, 0xf9100312191865484d9968ae5505a8917d8171d58d381c8d494ca819342d8a0176d4d1d88070088386063b3a466c61f26e20b2485100019e3a0e73ec20626c0008f1fb1b4458001e26162007161e5380a3530b20002131b, 0x105442c8a229c789a58590000382108c0ae11c091af2a2c6c045581b495c67d0a1e14313519526816445952136658510aa2e82880000e118108d79510ae11c0931b0115606d25719f4287850c4d46549a059116ca45600c, 0x6aed940415f2c1256ae8cc6e4cfcc28d70ae0000708c0846bca88da4ae54a8605708f5628526a0246549a0592be438b04956523309498583c26cf105700015c2108c08f4280750c4d46549a0f035e3692bd5819e0498d80c, 0x1c0790514781281cc2949215400000aef14400000af10bc000238580b00000708c0846bca88da4ae5482b8156d2166ac1d137611e0e82025cd862010e0bcfd02b8001bc40ccb4150b20000708c0846bca88da0ae01002806, 0x7bc1b8002160dcb6d6a9d00dc000699a44d542c7a0f576a19d3a4d542a8e4c7adb0ce000488b526c228b4a4449219c3380054a19c338000c434c0926a2887226a2701a089c6c8694eb2947a800879250c699e8f037400347, 0x1428e795828e32469d582a81b9d612c1ea558000914d542dd6144391351380d02aa4d4c3a122d2f2a6a97244a4146dabd2580027917320a0004a0d33489aa85d0a0dc9d26aa1231e3446a1555aa9c0aba1fa1b38cfca4b, 0xb1560a89524ae3682cc572a8048458cf7f22b28626a32a692850570380680c31b432cd80400c254c508485e61afe8ba07c1a605061c0e0c5100f146d846330e249570a2a89b9478b6c8c820e01ba73e3c0671e10a4ab0aa, 0x1544b4d1005ab142d350b5122864d38cf0b21c4889951a715df69312023a02e336780510e44d44e0340aaa2730e36686ceb250348308c281e160000015fe2a80008c0846bc070580242a80200500cdc82c00001c230211af, 0x32a3a0f296c4a50782b8001504241e96c000230211af1b40382c15f92b5742b81c0340612b9523a26ec2383d40ed280616500015c0e01a0300384604235e5446d2572a54302c0f122c6141ec401ae2b8d694e018d25c2b3e, 0x1c6638b98002c0438af84d4ae548e88473426448b1ec2cafd0560ad7ce4b60f1423c7074b6000ace6f4b2800881264b20580001092b88c2a403a861af1b45442b8180340702c15f21c5824ad5d198596ac50a4d433c2c929, 0x146fc2411be418479578160013c88f11e0013c90620c00142e8522b458b45170009e48b11600084c7fce218e842550fc800034070849e700106cc9929376002358cc93c51474130326000cb0fb1f6002ac0df3ce63400154, 0x2c001c23351c08c00000e2c82302104d1d415e879530b05b2ac1524ae57cb041e25a6ece2472a189a8cad0a268782728cf40e030fc9a4a164381ebe76262b00b01a22869d0c38466a38c649e43aeea91706809f28d3a1c9, 0x2c7100a8187060100630e6ba38c0b0001181082680e1d415e87a070185901e9530b05b28550c4d4654b041e3cede0029524af560969343f342c8715f376780e24e57060500b2307084a8701e43aec4191a2e26f28d56947]
private def sub_c_0_3 : List Nat := [0x4300158a017460e10950e03c875d8832326e62156d6728e6ee51816000ab477b26432fdc2d839414ed193ad12ec2a4cd0b28beffc859bb000038b20ea11810826857a1e54c2c16083c4b4b65581f6438af83d4ae548679bb, 0x1c5907508c0841342bd0f2a6160b65582e65808703d31a0580a81861c01002b7802c0000708c08415e8795309a160b618d2a45907516083c4b68626a32b4289a0161def9d2bd583f23eca89a4a16438af83d40e79c06378, 0x2c845080c161e4f909a25725b098fa95f2531ac77be715c0307d951a160f4f3b496780340b80566a69c3811b1c030da31489466ecac43926eab5fbb270720340048c594828dd80028ead0a420c308f8ca40009e4520a4000, 0x5792390011acc9929326000028066e40580008c0841342bd0f01c54c2c16cab05ccb003d1d45900b18515c4500610101a0540c34301a0000b00ea1823021057a1e54c268582d89a8cad0a2a4458c2d582e6438b00ea, 0x25646caad1030e9f497d0d9faa3062a859d6941458358171490283500000583a50000a94628c500143ca9c9e49c00188b451c092c000ac30a515a99961e04ddf13fa2549240024825a4d213248000515a99961e1120ffa48, 0x54e87bf4158616ac1931b4509930350380d40000c2a743dfa0ac30b431351953482445ad0ba155610ca3964cc380bb6a490924969347ce4a9259377f4ab59519628e0e5273fe1865d92f9362fe7226a1695649c0bc1ab, 0x1afd0c298d06a0540c26661c0580680001c23021057a1e54c268582d843806bf430a634565582e743135195349428b015f07a95ca92070180581a9ec38908c969343cef9d8a1f925405db53841c0c409bbfa0b23eca1035, 0x1822064747931e4bc0000e1181082680d16e5041a85f35e54e8780801281dad01825600026a572a47442385783c508f1c1d18a000f622d3232642b8001d45909fc1e06a0004604209a0382bd0f2a60f42c10e2c05b2ac173, 0x2ab350c39051a0f287a8001822063cacc31e4bc00158a155620d9677c91ac868f07c44a8ff87c186324d226aa16b2897a744be13ce43ab4e034caa92c9a861d092531ea341e55015ccb515a1051887681a34c1ea002359f2, 0x28223c5b85f35f43ca98c531b560a941b2cef90268350b2fb08689ba189a8ca9a4a174293335202c1f00a015432c751c8c96a63c0ffbe2254fe8e093764846ca443a2090f07a9cf56874097a744be13c1a1c8756c61380d3, 0x1df4313519534942e851524cc0598eb21010051a9a491e0c91f1070236fe8a41c18735988212f000038f608c0840342f9afa1e2dc26a5719850a3590d1ea0600e20764c0300b0f5000038212571987b0461428d657c9580d, 0x2843f42cbec1c6406118c50000384604201a2dca085f35f43ca98c5ab01352b9ec1eb264af9931de4bc0c01c6c8c98030f5000034a080e11e2dc460420be6be8795318a636ac04d06a3d4a29967d838df22573d9264af993, 0x28830e6a1c81a09c1139551b83649aa124893ae6ad011b09be755021aa63c00440a382dc37caf204551f610332d05c9780028495ca91d108e78e0e8f50000384604209a0345b94106a17cd7953a1e95ca90c5ab06347ac1e, 0x1164ac661428363d6ac50a4d42d44898d25e1644d9c44426547185c77e63de0bb51a65100c01a039350e436b6a0341381c100a89d0cb261b230c86ceb8bc208610d233731c0680031a2d53550b4cc0583e2586420550c8d3, 0x7c85506f0e386e4ac0000e2c8034910921ee4b44d818034070629bc256fd095800a1e508f191594c4ac0012dab0634b3be418a0013301663ac5c0409b0002302115201d4312b84d01a2dc2f94135f43ca983518a580ba499, 0x2a663e4ad58a149a8c68c52be6560d990356f90a08a847c0f40c1e7256000aa0de1c67c0d580025c54c661423c7298c780001c590a100d2442487b8e4118108a912b83674cc843d2be1bc4d818034071af8086aa11eac18d, 0x2a678a1ec6d2be7680012b01a3dc4600e13674cfdc958da57c4d800256038069221243dc7208c08454a0dc6b25a314af83583c788f889b9320600d01ca1e455c2b9c01826c0000e01a488490f71c823021152a18508b212b, 0x2cc880a01546079c6280087a6acafbe49322a1240001363689580d1c81084600e40f1b4f122f93343d178001363689580e01a488490e40842321e95f8db264f88a845e0600d01c70ad7c0622f00057cd09918b863103800, 0x7564b06992b000508b241b7e84b4c7d5819e444628000842300712b136368ed0c53a67ee1ec6d2be26c0000ea188bd3519501a248910c531b42aac09b1b43bc9588c0845492450f80838df214126827cfc83d15cf887d80c, 0x15c0301eb43430cfc0a01500a92d9a9db34e1c08d8c329128c959bb09e5629ca748728746093732efdd5953f414668962d1a887d8ed000a1742aa0d42a864b1079e62aa55d0fa4f99e4b0004de512a526612c001428780c9, 0x1363c48c8b718a0f6864997e854503d58a149a88b9952227680c1e73b40004d80ea182302100d1c83c4a90f71244888c8b718b265fa15140e9a8cad0aab045c8892d269098fa973076f886b914203058d20fba1657e35c3d, 0x300680e38543e0005b9191e2038069221243dc7208c08454a0d92d329560679113280000711901a3dc7208c8d657ca98921e22dc5700c244108d112e8ec6522595147c0600d01c70a6500000e118108a900d1c83dc49122, 0xa141c0d22244d512d17bf756434cdf3b44e813d17800a1646e85070348548d822f873304a392b56813c3027445e000ac104595250cf22f0010f5f590d448000071530842321e95f01a248788b715c0308c9221c868897224, 0x34e3803811b45e4ac3404f90b4e53a15843a85460cc1568abccb947a7f0e49b99a270fdd5c12c3ed510340009e44e09c0003489aa85bbf25634ca24c19a8720ac0d04e1215652272ac1a46cab49d682030ca52560028591b, 0x4d445cca9110d0060f386800026c0750c3b46506d21f4d46568508c0845488cd581e20349109216e45c889342a635c720f718a3ed121ff3ea5cc1dbe22024b4d23f987a57cdcd0b15c0301eb43430cfc0a01500a92d9a9db, 0x39c65895c4b7ea1c08dab4434531f2b190684ac001a44d542e8543d382fea2643e1c25712546a9826602222e4590e4e62e02560008199639c3140015208e7c61309b000038069221254304d8f116e0f4ed1941b487eac50a, 0x872530802cc2ac9d24385c77e34c68cd50c80005aa5f26c0d1028db4507219cca4530558000087cac641a14c0000203e0153b630c3101402d43c6518dab03151250a2a48ea130f0256d149580001143eac18d35742e85101, 0x63a961998080280543e3353b61886192b0c8f89fa8f0382d162643e3c875cc415c4953061d22e393250320000101f03118d6660519a815ab143d121013486ac488b54d542e851521c01c08db457f4ad0e09370c912d041d0, 0x1c1a0ba14e2c00347b8e4118108a941b19450a4cd0f0c80600e35f010031a48640000384604201a390341742c05487bc1b2851b44dd5829c4fc37c99a1e328c68c5448404e71aba189a8cad0ba150f51d1221249991f016, 0x31a314ca9ab448404e74840b8ed1e0bb51a65126a1c81a09c1139551b83649a98742491275969a1b3546c0821a45e13eceaa213f46a9824df409434339564f0bf2750d6a7616be29544907d2b50c8000a10473c70b44d800, 0xac8590a89bd0182311533f00a03400018034071b588c0015768ed1c240fd03400001c034910920d0190788b7ac81900000d1c83dc460422a403834174474538b013f0de48a860643a6640fdc6d28426eac50aa169a85a891, 0xa1e514793e480838c800004b448c6d05f0b233dfc8fa000330a10fd92b43ce995319ef92020e30d00001a84e35810a0f08f7f23c80842a0c80007e1421fb255030420000382100d1244883251c0c6048ee8a135a1a01e8ae, 0xa17428e9bf076652c2e04f90a9d07097b182206188d123c2a95a3150745300055aab6fea2f11c2780027891c238000040096b44ac000a64b5478790df02105c9200014d4781aa5a24756aad8642a41a20f1fb11e7887d43d, 0x2848d9ad0a1922940aa5aab556e4a9d3a1e33e020e81c66907d0594d542e8f13c383598a611b2ac9d0bd8c1102f958ac314c23456d8aa074530000c3a1697c279c877e9c069955425404620c16730481a1560002445aa6a, 0x747fd181e47552142e03a00030c0a12366a0552d55aab7254e9d0f19f010740e33483e82c89116a9aa85d0aa3c5318a194383599fa91b2ac9d0bd8c1102f8df2b154c20e96d83a000296ad55b8bd1606985c768650000c3, 0x186050528f0278c481d000002bcc4080001c034801804b450aad55b199254e994ea1e48c7e8cf8083a07184213743135195348298c99c43d8392b209116b428ba160a3c0d533383028055c212b6801f0028a5192c752c219, 0x1a64de0cbb43121724294c0002992d0f21bf1c84d80001c0348017429c6005351e06a96891d5aab7430661421fa10a4a89ba1e74e8526aac864c2c8cf1f46547240434838c1d0180340704636438201804a1961e20593355, 0x244400ba180ab743ca61ad298000a801803821d97b140106b40003a01a2980708f4b543ead9503585adf59018e55868626a32a690488b52441388017429c5828f035247569b492b0280541336a34e988528621872d620a47, 0x2a0993107c708da8618a53983c1891d03131602e3b41c2fdc699cc0002952d1011c756aadc8591817069bbf3a00007e18b8d648ab5c264c87909b9bb57f28ca39cc0005402701803821d8f3140106b40000d0740384789b, 0x94629d02a7484849c9c3fb2700005ad0b4be4d90b24d1b67223f2b853049c9c4b155e8150280049829c5380026e6253248577c170ed000a186542725a3b94785314511e26c911ac2d756ca818b06a48ead3616d24ac06014, 0xa146c05aa6a4be4d8e44d42d29c0bc1b440a5562827d41c00278a0e40a002063f52966c2209da00143135195a14324529a41222d685a5a09c770808e3a3c298a288f136488d60352475aced2bf8b0171df2643c875ca3ad5, 0x3980300a01504c988e987c708da8618a52703c0ed3120e046d074587ee17069bb4136000528fc4b46b08096b1c66a4d209116a9aa85d0aab65405351e247568c4c85594170ccbb494634e5a94b41c9d26a97b1a8f9507000, 0xc477e2094c0000100631b2700000692401c29a8f0354b448c271ac136fe44d80001a968d616bab6540270fc0740388017429c580c00a6a3c0d491d0c24423c4d94c28a7707190135342a85a6a16a244ca9a435ad85b492b, 0x1c4892b80d2005d0c025aab556e87c3d1b5254f014c0300709c37d692024a600001c034801804b55684dd5ba1f0f46d1224af254948e8ac3431351953481642f88f262490a716014d4781ab692560500ab6a2701f1c20a5, 0xab70f4d4d0aa169a85a89132a690528c33284dcd8189624fd642aca0e03808d85c3327fddfca31a6350c21215686a4000b54d497c9b184391350b4aaf4e0814aaab71d882c90aae2420028f1234e9354bd8d47ca3500009b, 0x1c43880017429c60216d6b3fe8ac704a362451ce60001222d53550ba143692d1011c6658948a6a3c48ead55b26e6c8d818962531242d233321711aca377eecc7011b3fe350c21215686b40025a20238ccb12914d47891d5a, 0x4d496a8f0a628a65a2c50ba1448d359011c64a4922c814e76a519df20c389072748485ec8300016b42d2f936308934e44515305ee612b84508380026aa16968718d424277c0055aab611115ab29863d87115e570768004f2, 0xab743135b616d238c8080c028055bc07c6d4e1002a19352368654953d142a85a6a16a244ca9a414a324619ad87d1602e3bf1a7310e60f0624418891b13147fa6abb33913508da70242556519b330e669e9ac75982ac55800, 0xa3604c098009e272890800002c188900001c0345351e06a400b014e2569681d14c28a6589109b24848c0200c27005587b5c1c64180000e01a29a8f035200580a712b4b40e8a614532c4a44d9224ae23c989242e860091d5a, 0x61e0500ab844326a461b23328706b33f52081c07011b8747fcd1912026ad1061847c69d0bd8130003cd2d1011c62445aa6aa1665890a0190a171dfa41288350e44d43089c06815544e61d05a750d2f4d712e302604c00552, 0x2d27bce450d26c7f94720c80e6cc0042184c710d6800624c8c9b9a900003a8600d1564f535195a1547853035200580a712b20c1f0648a511e0e9bc0053482445ad0bab426ead85f87a968a614532c4892b931248600918e3, 0x1c046cd68f0346625651999466ccaaa1030f4354617e9d6d521792807c1a4d2bb707c0021d1a32246ccaaa1076834ce51a30009aa85d0a2887226a2701a0555139871b34367597e1a4308943e93940005ad0ba145a938157, 0x32a690833780f80145281386e5518781402ae118da1962830c1f4498bc8041cca364e694783121c21116501300142e851743006b4f21d75948b90542d34a0000292b32d0dcaa30f02a8640a50ba1417ce0d667ea6a482070, 0x247568911314ae530098180384e0558da0be418028066e004c0031e62802083000ab556db232600c2ac0000d4b40388014ea3c2981d14c28a6589489b24495c479312485d0b018006a48ead55ba184ac5585f27b0f68526a, 0x4b4404cb09116a9aa85d0a7e0ecd9294b0b813e42d394e862470a1d2f6304cbd3f06e8215a11ea833541b80014d56e51c3a46d2e01bb151ec3895c037000ccc0a38420238cffa303c8eaa4285c20c0004d80e01a400ba180, 0x20238c1d14532c4a6850c914a690e981466a2445ad0b4b0c74ba1804744f0f61c1709598830370e046cab5394e8874bd8c11c4f94cbd47a7e532a292c9aa848aaa702ae7be86a8e06e00152a4ca8c53000555a9038800219, 0x6e650e0d667ea1c08d9042ac9d0713471c07fcbdbe37ca848aaa702ae7be86a8e06e0009b9488723880000da3c0385303520053809a662c04ac3e50c246d0002b2927a9a8ca9246660544da1918696aad55b0bf0f687c04, 0x68e380ff97b7c6f95091554e055cf7d0d51c0dc0000d4b40388014e24848c09d5a13756c5351e06a998b012b6800159485f87b43e021011c60e8a299627b4313519534874d9981466a2445ad0ba140552c31d0f86010c8c3, 0x4c4d80d2480e8071002e8538b018014d4781aa5a24756aadd0c4cc4ada007c00ac7594a5866617c9e81402b0f68550b4d42d448b35a1e74cca945808690cb0e32020dc7203b3b630cca1c1accfd43811b20855871274, 0xbcd549e996a149a85a8916405e87813b32a050ca0c32b2144394a306e0001b81c0340600989b01c0348017430029a8f03524756aadd0c4ae4e07d43d118d928780601359040a196aa2a89ed0a4d44ecca8a518634e2f0e2, 0x2dc4dcd5901919154fa85c9121e81b80001a29a8f00e06a400c001306e6407d013000038069002e8388721801ee8e81b81c0340600989b2480e8a716014d4781aa5a24756aadd0c87a231b250f3a601804d6428b010c9881, 0x2d455d2796999e9b44d8001e22dcee1162323f2359392455acffa643ea4dcddabf94651c3d00034c690488b54d54285b91922c3c52d51e2466e5a9a6b1e0740ff9f5074002861951ae2dc8c9161e2534c01b96a63c9358f0, 0x57f160a58e220d031fa988363225640a72bc4b2463f71c2388000d3402ed2518907f70ac7b12c0002d53550a0e0fdc69bb4420554b515749e5a667a6d20c000e805c1c2ed1fb8d31c40005ad0a360625fac8c1a6ed108155, 0x32a2445ad0ba144588c94324635c5b8f114c96a8f55aab63f09c8802d66b1b481402ada8439a763c2940400c4c430c1b83a29c7708087a1e0c49a28e21e440a33037000968718a53482445aa6aa174285351e24756aad89b, 0x8826a49b8e068a4f0000b724669d2d0fb6d20500a83a43230c1d00021c48a861a64d46548b11928648c6b8b71e22992d51e27e45071b516a40140a01534e8641d0c32580018f39000a1e80000e21c4c49150c01a04cd326a, 0x64c05ead55b87a54ca910ea144588c9431ae3c52d51e8904049e0f0624d14710f22051987100016e48cd3d0c34c9a8ca92243230c5295321c690488b5a144588c9431ae3c45325aa3d56aadd6b3fe7d4e848c1d06ee51a01, 0xa3cc990c817186da8710591bc40ccb24e2783c189345296afe2f20107328d939bb1c20e80050ba146c0c4d237fb230dda3523634e51bbf4028415a1554189c0ff1c8296000098b701a48cd380ea186993519524486461931, 0xab6548918a61e22dc8b11928756a1e9530f40209610e1ae96a8f03a02ada46f10332cc3e331020740000700d02648c6b91623250e861a64d46549110e06f56ca90a61e22dead43d2a61e80412c0745d0d38a50184c68525a, 0x63c9445280801834d313851867d64603a00004c5b91922c3c406a5a24756aad8372a40e86d0598d633c94bed1d00dc0003701c4380681322c464a19231ae2dc788a6ab556e1e9530f40301d00500cdc41d00001c03409837, 0x2474792d0a60263c48b11916e50c1bd642223c80842a01a0000750c01a04cd326a32a2dc8c9161e296891d5aab6488988370300680e03a2a42ac6d0598d633c94bed1d00dc001a6a142dc8c9161e248ead55b2725ac439a7, 0xcb5c91040740008755b2185c092a0006e0dc001222630301b8002d64e40e81b033564ce0132a021c12b280260009cd5933803cd616b03a06c0c9073b012c0400901c2f0a515b6b004c00009010534aeb5901c0000700d, 0x90a9d0f20e624ef10a413c000144e9812a1434c534751c07907112c278002ad0a518723096000002be8710001229aa8587a2aa4d5091699aa895018db308b905300016b428b52702ae5a4e426d3fd33c2e87f4628357187a, 0x1c44dc8dc4a2905300000d0360640e8132440dc2650aa189a8ca90e26221c0432f2e0026ad3a84c1562879ac10054e241011c61bcb580e2723f0c59d38366900909116b42d9b2511fa23c921456400501d051278ed82e04f, 0x3a706cd20b5a16cd92888f2787d642aca2041f99048c0280e82894c186ed8ca0701c0411fbc680f4664aabda3cc61d07ccc39034139227278000ab3b026e51d5f9940000057a956000280711470e03822094c29800287bc2, 0x16a9aa859d02583888d8d44be4d8e44d42d29c0bc15530e9f686cfd5185f94342f7981a4a600001a06c0c81d0264881b84ca154313519521c4c44380865e5c004d5a750982ac50f358200a9c4820238c3796b01c4e47e18b, 0x16a9a99b25124851590014074144cbbb6788170278f390b1613a07e313355ed0d132e0002886fab004a87945249078719d33489aa85d0a1a629a3a8f3298486209892ac1c08d8d4568610cb8001a7428785581c669009091, 0x4d542d6512c9183883811b2986e46a25f26c610e44d42d2ad1381782aa61d3ed0d9faa30bf2869d6f309427556c350000d30a3428781d302429a1714c298002850f001a06c0c81dab4ea13055865f43e241010de69009091, 0x280e82883176c6510811b2aa5a9381570f45a4f7d0d85c4d9472747ca5ec188000a34287801b032076ad3a84c074dbea6aa1634c6a03175230c713c20e046c90ab44186126a83100034c28d0a1e156071d5a3a743cd20b5, 0x11e4c40432fa1e54e241010623c881466062000c59392d60340992226223c7e90e1000dc0c88703607426558359431351950100240732f2a65c07e1d383743e2413c3fe65e850f0ab4ea1300e30de690090b5a16cd928b20, 0x29a574c032f92a190060f12326b8dc8f24d6c80d5901028990b706f09e9d26a9271101fdf2ab83ec0c40016ea143c13550b780eb4a20c9391351380d02aa5bcc3bca0de0000681b0320740992206e132ac1ac10e200870fd, 0x6e0ddc868f80407f4a5037000022ac9073a295c079d82b556c0681d036065b580e6be4ea879ff35b0e06f0370000340e81b03262c7e1392d604e8612226223c7e90e06e21c2625166d5628550b4d4048d61953480c58a109, 0x10025ab8640015640780d03a06c0c9072b47612b9d12706b8e20370c8dac6d13e67cd540294a2b6c501023c06e0000e81b0324e8ea35500a57589c802101900000d03241c9c5593a295c0781d03602004b1b00a0dc6d13e, 0x11e0740d8080c8c6ead805218744d711646e22dbbd5c1a80000681d036066ac8372a411c6a18c3a2dac3699006e0000780d0335642381d2a406c323552ce1bc369171703a5f10d40000340e81b03295c9c34a0de00006819, 0x19e65478916854fb4d71292027d635d5a8ae1602e153780eb4a20d31867226a4784e0341138d90d33ac308c21a52ac3480024495c8708f2620740d819ab6430929d166c6b80291646e22dbbd5c250000068192444e12b90e, 0x1161340000d03a064188372444c4872572703509415209a1a402b3e1b46bc55d0f2a61601880001a064188372444e12b81d1a84a0a90aa09a4387e88f2634300db26432cd98a0da2a249496974ab1429350b51223ee0f167, 0x2d64e47e18b03a06c0cd5b214430ce2006c00200602609afc98a108470098000191d23bcd74a63447c51b84d0000340e81b0320c45bd1c09c17cde5592444c4478fd21c2ae368310000341884d0260dc18800247474c290e, 0x62898884c172ba6002e495846f04a11e21a630e4cc0e0c4108000102460340990a04c5c01300001a04c4050c2721381881d036065030262a021c2632fab1429350120106b0cab147f2424ae9801e40402142a02000006813, 0x24a002ac1011222d68585c09e9d0f925d904b303f8d40014681782f0004dca41562361a40050fa155609a0f02b8516170a60fc16d6c84d0014302626a32b560d618d1222d6850871005ac9c84e1f85c22bb2f7d66ac04101, 0x391350b49b03689c06820358c554761877a61ac0026aa161f82db302ec97cc21c8568b813810b2aa1a8c3adf99882c350005b222522a275c2370cda440d41ad7486a00155414829001560809d3a1e690a2c2e1a8299e08d3, 0x32a040c2d1d1585ac43a51246cda8512a08457cb000865e025d4153ab06b0c6b200280e82750f2e6770e998b3265080713909a7e685880062691fd0510d2494148a01222d47e0d4758268350a666f060bb0e04be4d8c2156, 0x5400000889112002a830c11200028d0a254690c292331b42c560d30fc16c352d975ef684b11b1c0ad008a0c308fe13a19a3e4975660110000444481100146a8dd53a9e3b47f9108d22240000d0274300d81903a0982626a, 0x3b864ca104d3f342c40031348fe8b98691404058eb7d05e4941486b8ce0459b8c30540c13a4d53e49743facc0220000a0b526c610450b21208fdca84a0600013550b036eb04d1764be7226a2701a0554c3bca1120a8183dc, 0x308558e44d42d26c0da2701a080d631551d861de9811000ebde18e0054000c593901a064080ac03a0984380865e5ad2881b66c024265583586149198d64005009d1da1543135195254108afba80741468780e3a6138b0153, 0x158098b58874a2cd82650aa189a8ca92a084580af880063560d618d348fe9900141222d68593909c62c0400901ccbdd450f3a654c1d1733b864c28901284134fc8691400460f4720520a84d06a14ccde3a9761c097c9b04f, 0x4d4634d6195640690950147f4108af960022c513110929acbdf59ab92a03080c178467ecf11ae4c85b89b82909ef046182a81d128a381000030c3140e054000b72749aa7c84407f5700a40000d0260640d81d0206168e923, 0x400681d036066ac8373780440003101a1380988002041c49011ab06b08bbf90200000c8872a05ac9c81d03667012b2802200006813101430b593909c3f0c583103a06c0c81030b474918ac04c21c2625166d5628550b, 0xab643014800020744129520c811c37825000044068190204e12b9d135c7a12d1ec22c0740d95a2148dc1282600addeae1428da0940001001a0740cb1b64c0209f31404c0000e81b0323bd1e37721056c029ba83ac4c07025, 0x5ed248b0357f2434f0495388d547833e00a2a8d250b2005387d3ec6d638c7413b684fe80a3100e04701804f4e9354bd91e0baf95579c206e0013550ba14f05da8c92887226a2701a0554c391d77a0c0001742cef9017800, 0xa15431351952122a8d20121222d418b556923c08b1c43c08841a9ce92a551fcd0f2a6d082f92f028dac2e310276f05fd0d30e00c01800004b560082571de33c188110525482c8ac01a0740c81ba15431351950c842409138, 0x2a23e81b80001a0740c81b04b42808d0c4d4654080290c8424a9012ab04e12b8311de4345605919e0bda49163c00d64a8372a60c1f61601c6f901800002095c08825052548068192701900e8ef67c016ac0cf0b22b08681b, 0x1a13ad138820c2308694ab0940013a0601a300c210002023a02e4237827886982a0b00a800030020044128290c85480955801a0649c25703ad24131163d878002c6d6a05081d000060040088250525492b83101a0740c8ab, 0xe636e3e860000932790bb09a0000880d03a0640d825a15431351950200a432109ab095c183261b433c189520b25442fbf930a048f2c1e198fb0d2336254fe90c93815542c699b2790c8c8d8424be7213815530f4366628c, 0x67d42c301378b6c8cac1041c00fddabc8186374e786e07e0028591b28f428781a41222d5350424be4d8e44d42d29c0681782e4555139874fa9d686b565180fe75c341043087a4a207e002128e03ae7905104d12814a6ac92, 0xa5248398608fa1800024c9e41d0300000220941480d03a0c00c81064c3692b83a2e806e8550c4d465432109ab033c189520b25442fbf930a0485a8912702a8b3a198aecd89502a3cb0786646b35cc340a04a804fb0d23fa, 0x54c340a04a8047960f0cc7d8691fd50b35d1ac1f8601e04dca3c298b6c8c7a15820846c213c8186374e78675940fc001a44d542e850424be7226a2701a0555139874eb435464eb10430a51042001094701d73c828826894, 0xb25442fbf92546162ba1907459cba0642124e0550121222d4151e58460fce202a000046860254d46568500d03a0640d83066d5600825764c368678310525482c9510befe4950b51220489c0641544241d1742ce8662b985, 0x8540e800030020044128290c85480900d0324e12b81d0540159f0da284fc6879539320a80003004a0480881001a0740cb260be0aa879530b00a800011a1809535195a140340e8190360c19b55802095d930da19e0c414952, 0x200340e8194ae4e0128292a41901b82a2be0980280667cd906d0250000441b82a2c057c1800d03a0640d825a15431351950200a4321092a404aac257062c98130da0be544b385919efe4c283a8d67b0e242304c00066129, 0xab5428781a41222d53550b07e98052c8975af10eb84f4e9354bd87f5701080045e8b030c2e3ad07e002878510e528c1d80025a0bc1780005441ca904762c0c01b8001703941800020e3a41d82a000010028066dc09800011, 0xa180c40681d0360642f037ab142a85a6a02445c179956aad246541b3484247800c6d6509af93ba1e54e4cc04ab438c80be461a4feb201416e5141d95908434c2dbad78910427a604e9224bd9d7844ae03f842001560cb0e3, 0xa1543135195212048488b5a160a82f0423a6464c81fb87ad7cd5d5a018f90ed83518b1b4a73ec284404e74840b8f05da8d32887226a2701a0555139871b34367597e104308694330840001282a02041c321521243dc72011, 0xa1c6b1021d88700400000d03206c0e831020046860251c83dc838920c80981bd58a149a80911732a4242115f2c01a1f20de1c67960f0f116e4440680001a0640802520e5480e8640360c4088921c83dc13037ab045c17b55, 0x10025cb02500156e8700fab2810ec01130d0e2af08432c7d0fb99f022000079d84095640855b39a526870b7a3817ca088618b2444b92929a8e9fe9081f03961ac1a2940440055ba1c1380800f100318854400200002755b, 0x9400006d0eab63188502503a070189193f610a8ed1c3ba1e45734b0181080055b01a42818919a1c60eac1fb46e3181281d038524c3499116504661422c90c133179696108000c639a526874f5932330a141b0620000e81c, 0x1992642500027c03807000ab6036870113069a29bd3843b560df90a18c0400b81c03a09421130300129a99130bc181a921902a108000551314ec4c8565ce1800024c0ac158002a50aa154005559e25982f000260600b7353, 0xa39100de88c0c3259151080c404000122262ff43100003206db58610006009813eab603687183ab04286301030d2645b8861fa5911688c4ccd2c0c81b3781800000d010038250313a66418e05e000318e6949a1c3a51d4f5, 0x8400006949a1d56c0890a0841780804a062c50e99193207ec0c019638030301dd0f2d2c08000ab642818919a1c60eac1fb46e318a4986932504661426970c0bc86000156c8505e01b438c1d5818c0409f15d2606003051d, 0x8081d4018520a014dd98af12a1b1119324b807c3200001e40aac95b2100240e81c02f43812ba70a800c468937541880000da1c48c9eb1e0c000021123a3c6989e924094178001637da40c25000a3b472af0844d67d0fb99f, 0x39b4381e8b7a38138430c50e31704bc440cc420810e91dec6a3581543218832054006141d98af12a23436223440e4d0a25c99a14d73a5d0040000480803a05c498507261400000f2522b2ac90803a0700b9bf3f47a9cdc9e, 0x3c8100903a0700bd0e04ae9c2a003128235da02500003d0255939a5247790d19f1708415b3870983100001e812ac9cd29343a2206633e52874c260a0000011302ba5349f0090100740e017ab26fc0680f4087e8f5010]
private def sub_c_0_4 : List Nat := [0x13c523069000a943b06800003caa10203a0700b9fa3d42e50f265768b645789511a1cd11b931e05e829c2e7c83f80f86700003c94d5915a0740e01737e7e8f539b93d0103a8030a214829bb415e254362234ca4980f864, 0x1580240001d03805eac9bf01a03d021ea020734a4d0e0100243003d0042de8e04e0be504430c50a074c313fd15a4207c0e58b909a3514a86ad608115403cc680aa1904a1902a0030ce44c362110d02bd6cbab0d2145c9802, 0x4981dc1280001b438a680f0e3564df8022600700e9ea02e90c8986ca6f4e10ed3ba5a8c91a217a0c5750201039a638810c801240ccb0c5232614d130f9120548415b433050138567542703dadb03c000c710229a4f8333ed, 0x368700fab28102113003c48cd313d248fb4b190303c002ac9bf0044c00e01d3d405d219130d94de9c21da76574a693e01a03d0201039b4383881e16e138628970cc408748ef1591ad878154321542b06804ab800f000, 0xea03c810c8ab26fcf5537a70874349130aa1a29d85604ab80348001b517077a400ce1a44f3ab0d20015288e0d20016caca0ab174a019243019c001130d815434537a708769d85604ab80320007da2b056be2274529f5060, 0x1e8102117331c408300592060740e0170d411421b6573e1a434800aa6114228000062e457bbf0d400007d0eab28102118e2043206d45c2e6180cb01d03805cdf9ea9331003a8690d89024d867494e9e580460a400c29000, 0x34e69490ea9016caca0ce155b545d3124dda28670000368755901e8102117331c4083005939a5261313a29456e350520a86588181d03805cf50694461ac3f0cb77e10c4a8030d20023849b3aa53d0c06b00003687559, 0x1b43aaca0403c108b998e204180cb0101900080e81c02e6fcf51cd2923148c9853441645730f84c3bc6d00c02a4e8ada3d432ff62e0f88d419034a650ce5de1514f0dcb655fb6a0d04de453453121a40014f2c25015f86e, 0x5a0000e81c01f2643a86f08a0e1cb0730000700b803172ed0578954461bc0001e01b43807d59408108c7173204180819960d25f0370e97c43e072c140d20028755901e8102117331c408301490b27e4778e57c41b80000f, 0x1e37d0250e0844a6489cd29274e1301d03805cfd1ea0e61510f06f05a115d3b81494b643448a0ec88d2fa169a2b9c2b4ff30ea25098730007e8e6949a6e86c3a21642ed15738563ad3fe1396d0ec002789de0e80028d02d, 0xe888d2fcd10ec748daa170e8000fd18751284c3b00039a1d1c237b0ec1d00000dab26fc3200f2520740e017a1c810211fa3d47364f4040ea1bc1c39b402b655fa020d03fa4501f0a6448cc93731306429800ab26fc32015, 0x8d690d0c8640120000f00203a0700b80da1c03eaca040846fcf501039a524348b709c17ca088618a140e98627fa2b4840f81cb59a354262528f4e74911be5518781543219039a650a61510f06f5b20b4228689141d001000, 0x29a574070710122dc2708618a230308970cc408748ef1591ad8781402a90d0c86401200006d0e01f5650205e0845343880201c5749f1bf3d4040e698e012408d610332c3148c9853452248415b34023030bfd61e3bc0a015, 0x41080800901c2dc2705f10c314281d30c4c980ab201e437ce700900002406d0e01f5650205e0041080818e2e64086406018a464c28590dc3bc6d13a64c1840a83d61e0380000da1c03eaca040bc008211bf3d4040e693e, 0x123a48415b3430688c19f012000f455dab818eaf0651080248c9a28ec024001ddaba786119790120000800da1c03eaca04084178010092824c0be18e2e66e0371023a63a4c831c64c0200ab0d00400006d0e01f5650205e, 0x3c000c015d18d4382c10e01d560d09657e86140f1fb83c330a11e3986038001a127c734a4a07322670cfa3803c0028720401c63a0210201c0005618529a4fa8720418a198070002ba5349f1cd293576ae012abc28635cc3, 0x8083f40700001213a8e15d27c318e6d0e01d56043566210685fec991d23bc6646b01c00004d1c16e574a693e18c7368720418a198748ef326038000c6a1c024071234b48113585e03d279fa0fd012002ac5592c84524f51d, 0x293439021c54741145b84e0be0d4628663a60c50390e31afb0228000b063887160204444c283518b1202280039a526aed5c02557a7aa3a86074cc813a29456df946a1ca0b4000c6a1c534048b7a3803891a5a27a4910225b, 0xa01382f8860623a5fe9081f0396b346a2be3324c84500073418a0706200007045ab0318a4d0e0b057c87160342595fa1851582b5f393a294140e999087e140000c639a5268705083c330a141b0a00002b9f10a0000631cd, 0x4d4654d239b72080620ad907c82a3a8620000740c98029cc50958600000540c30f25615c0000da1c0086301001c0b4229234b48102f0500be138a49cd38a8e80c81d64c14c0026b03d279fa0fd0a0000070c639b43822d58, 0x4741818781410296ce984ea189a8ca9a4ab4188063787080f8d2c499468041f00001a0400100e05a116870c62469690205e0a02dc9240421c0d47e94532d0dcaa12b29223e0f1cd38a8e83030f028206ad25b3a664c2750c, 0x28ff52d9d312342e8555a84c0f89645e3c8398d4b848ea46c0639b3665549aa122d335680a251b6159722b440a1a00000d0200080702d08b438631234b48102f05016e4920210e06a3f4a299686e5509594911f078e69c5, 0x34626dc247501891dcd8623665549aa122d335680a2540a36c2b2e40c00000100d18c0400702d08a96902123a1c178280b72490108703509c17c4612b29223c7ec1e39a7151d0601034313519528a65a1b95461e0550c8c3, 0x64ec48dd8e107c00006d0e0200080702d08a9690205ea15431351954c03189185016e4920210e06a3f4a299686e5512d9d311f0782f84e12342ca49cd38a8eaad08c7fa4ac3030f1020500aa191861a07831220c1c08d904, 0x376e10f200e0000080681001c0b6870c608a48d2d2040bc1405b835a189a8ca9a42490107e94532d428301c1892980874372a8736ad25b3a664c4785f09c524e2a3a0ae8659305502e0722f12b0c40f90080c0723c251b84, 0x7e8f9c5603e000034010c6a18040e6949a1c03816845ab448d2d20438a1791d50a4d4654d205016e1382f835249010478fd21c96ca29d332c64e1b9540a615c1f21964d59a4481703870495c4910215452c5e40218a5180c, 0x18c1608750c32a69285050268524e693038a8e8b9be2255014ee03d2c0c380aa190aa3299301483650a4f1963ca198fc985402e6c0603970892d938e026ec8c1c800a3c31a871dd2821608715f260734a497c342644b28e5, 0x6460e4001494c451d880e08ea1893a4d514683054adb0c40002a8571b684831068a02b902b06200018102868000181128620005a49a86000014c9b0570005a4b51550a6000068100040381f558409438ee941a3c6388126a, 0x3079c1c80001b4380751e2820f40800207d561021dd31c408631cd2924c0e2c1b285278cb1e51948e9f5a6a0b043a86195349428281342e6f889540584c614ee09116b42cb023961c0e40a8147ee189cd80c70892c70137, 0xd2000c80e93125c5ff0680014786350e3ba5042c15f21c4c0a497c342f9cb28ad7e81880000d00431807141260040e6949a1c0faac20438a7711d0ca0720640eb260720000150c01a0400703e4d46568551e2834381e839, 0x32074ceed1e0cc6580f05821d42a8626a32a79d3333c232634d24042604d1f392a80a9882a9dc64c05cb99603f63eca1429a1657c37b1026ec9c20aca2b124d1722c3d26295910b5b73142b06f0004107a4930de00000afe, 0x2fe1cd3a0d60ee000382720e6001138700002d685a120e01cc298779f614c000741661dc002441b889c3a0000a68ec298000a6518398000e0334380001b891121070000034e6949a1c008070100723a43155818c810e2941, 0xc55628f0c6a1c774a08582c07ecc82043a61987d97332c4c28550c4d46549a142852438f3a390f0079331dc64c05ca4a62232634d24047ce4aa02903a16ef83486f28ec408d8530ee3042b0b280c158000b54d47f9ffcde, 0x4318070100723a431141a1d561021903a67768f06632c0782c10ea15431351953ce998ee32602e464c69a4808524981347ce4aa029732c07ec7d94285342ce685649675ca3a2e9268d8ac2d50ac0000680e0200081c8e9, 0x18c7742c10eab08128619534942a021492604d1f392a80a5ccc81d30cc658b01fb1f650a1481e3b87168595f39ac99311e702e1551ca666d41e1c233c0d015a2e1b1310660d82b20d2c9c8d841620b28a39589260780000d, 0x5d4180700001b43807010004504630391d2640315584087700f01903ac980100001b438071dda3c504080020723a4315582e6464c68c60b05808703d03c0600ab0e03c00006d0e01d478a083d072464080021d2188c6a6a, 0x34071c281000143807d594081782110706045cf514939a76c7bb3c1940a80714a27456d1ebf2453224773490866d81207d00614439493020002ac9bf3d4524e69db67909a0d348486102969134641b06002746800dd5217, 0x66d82887212924c070001254380801802a0789156445404000092a1c03eaca0422e1082f30f2e60780009220e734a4d0e02048804d64454d240e010000248e6d0e01f5650211708417935bed0945ce4f103344c3c0a010, 0x180000109201a734a4d0e63c0200601018c03eac81e40845c0a81408417935bed09476cb99033441500701a038e1404000292734ed8f767943807d594081782110706045cf50ca054038a513a2b68f5f92299123b9a4843, 0xac8fd016c1e2c802000092a1c03eaca0422e1082500c000008491071ee034e6949a1c328040190360740612218c025fa168100dacded580a08100400003a06c0c89201b43807d590268108bb6b08417935bed2745cc819a0, 0x46e50a18008000034010080123189105f09c24883d0e27a2181888c3008a8080000c20740700018c4884950e40845e0200c00017c5bd1c05441c07d5922e4f41808618afd4048000042488380da1c0208c80c244318049fb, 0x441c49008283478ee810244318060587e9560af9a1100544dec5c004000eed1e2824c01510701f5648b9732f80c1f1010000008490f701a52687008a381385b85f0124886300cab09684308c01c8a808179300580fdc99, 0x1900140981a1187500980001b43807a040055642f042008058c2a6b93c6fce683d292014b9b4d02acf0ed864028638813ed344044641ea4861b82cb492944e8ada3d1deff6448671f0994290130003689f41501000006d0e, 0x4010e68422e60140b1854d6d340a9db31c409f690301004c2a1bf6781900a1a2022320f50064861b82c94a27456d1e8ef196ff5be0f803c1ac3501300153c1081e0015640100da1c03d0205e0840100b1a207a044c7102, 0x2663140880001b43807d59408178210110040180280439a04c0c81b03a6b9b71a233a0440000d02203e875594081782118e204320b980200a0100b03d30a68935bed2060200981a1187500980001a5268700fab28102f03d, 0x232cf00c0154aa0b4000110040140200d39a5268703d043576ae0242d02859e476300060d134b05a0001255caba064f582700004aaf024001438c30450420028725a0bc8100980001b43807d594081082f18e2040448c990, 0xab2810631c505a48ead92404d0100c81811e3f5bc011001438c184505a0002f8b709d4700100600a0109e8866e40381080001b438088c605b56009204042140918110000440100600a010069cd29343809821aba09c1683d, 0x283478ee98601c31816d584087142802630a065b900e0000f8310e905a000089dd2820368751e30c4c00100600a01007d594085ccbe18e3701b8811193204cdb910332c038d000e0000080280401a73687011a382dc10d58, 0x8040010020000388380d39a0087b82602a06449005a1c03eac80940804d3584207a5cda68020000388380d39a0087b82603006449005009438910c60195612d02107b5904fbf467e590020000040180280401a73687011, 0x1722c00600001e404ec5593444587e129050528ad8208c803000007008028788636800640d81d0162e8060fc0160000500700818cad0ba67862c06000ab27f02600b0000080500a00000803807000008058040000368700e, 0x272cf008800ab203c2395201a7fc818df7da038000472a50840680000801c055596806888b18523203c0597337e7a8ad1d80786388080c6783280c0156a471da6a261e41b18798100cd091d42674c05c9d15b47afd5bc81e, 0x1c018109f929456c1036f0500000200a4ae574a693e6e0fc47782100001c0e81901d2008695d62803800007036064ad9086260380000a00e0100780b2e7565a011930a458d100c01c320088f202ad340600001401c020fc, 0x67a069218bda5a44d1906c1622611a22692e85dd5222a0c271c62085ce0a000024ab95748c9163451d80680001402eac80f2e60300c81b03a7181404c4ae7440680c00001c0200a03203eac9c603a06cad1d807812d2b9d1, 0x29061093d499a407c002351d748c1e80000816c5883c00001c0255937e7a85c9134641b06023406200d0ba1da0d4ec638390015269c0310015251182e00002803804029570078cf04e092aed5937e7a8ae94d4e7298ad908, 0x35a050f555c67c0711e84877e56d1e2732752988f8cfa3a0e41c33203e07c0000400e02807d592b4cf0c59d14ae6b4f523d05c458059bf3f4e6dcb1843800f00fae721e964b12677d007c0000a00eafcfd1ea696d4c1e81f, 0x1308d01880342e87428894a0d4ec1c4b017c965641f826ed380f800abb4721dd0f1e2482acd582147622d8ea2a3210808df2067c01c00000801c0500b01e0303295aabacf0c5a57ab2108e882722c950fba62050210124e6, 0x2261b04c0c3062b650ea22a76e30620993092f01e80001401c0200fab25680655d67862ce8a570161942102722c950fba620506b40a1eaab8cf80e23d05c210124e6090efcada73275298cb1bf3f407c230b92268c8360c0, 0x287aaae33e0388f417084049398243bf2b68f139ca623e6586787ca3a6fc1e03d13c1015fb177f25001e00000e0101715a3f42796c83e4368890bb4e718611738999f449cb6be80800001725f9a21d8da9d242e0f800004, 0xab86fcf5262051398d6b3e94c4e8ad81c4e68f4243bf05c07c2d03c0642e4019130d8134288941300c68303843a2fa9d8995907e09bb4e03e0000200a00e03eac95a0195759e18b3a295c0586508409c8b2543ee988141ad, 0x704d3019822068afd5a52346a00c000b907cefd1302800001003806ab803d2b8cf04f564f515d29a4f810a737e2070ad90804690cbe8230000280380401e02eac80c2b55759e18b3a27dccb02722c9500a25708419442024, 0xab210832884049572ae9bf3f47a99e18b22c95ce8a540f87dc0a01f00c08e731ad67c47e5313a2b607139b6f47a078170282268c8362340628990ba1d77f41a9d83918e5640196d13a169c0ba772c7b4f71588f8ae041885, 0x160540a33c3b6190062430dc8f41f06a0a81d4bb80b0000280d01c70a0300055205602c0055901e00ead55babe6dc1b1aa0060000200a00f5640780b0195741202701a9500a8032ea2fc0180000801c0515a01809c0580f, 0x3880740d95a3b0038030216aa528ad8206de0380000700802aac80f007438a49cd40804c21173016064e333c25305c8c9a235c00c000020080280380fab204e872040846388117339a524df9ea680464c29a24d6fb5a6903, 0x8d007891922c688d31d9323264a73510300300980000e0100500fab200e8e04e16e17c9e8c56800640750e2927350233c2532448113335c394e180300001c0501d03695ce880e08e549a500e00001c0200a03295ce89ae, 0x67c3bc6d1427e30a8a98f20b00bc8701f0000280200701a049a011630a0999e1746a2c5c7e81e0002dc7893f2c053a2001300001c050130c62840681e6960600f80d0000101255caba0680e3a303e0003c96003c00005007, 0x52044a9185a189a8cad0aab00999e01e8d6204b3974034070060ef1b50a8551f57e2cd8790d32a60ed8792c028084710e001800000b080420000380401400c06829024d008b0112a42dcc29191e3560b9813074cf00f01c, 0x35e7d644c261e0d15890e10351789d94b7fb1288d921568830c24d5010000708a51a6829df8f38946240d2c856429c4815e1ed0ac0d000334629762b82bc0680000500cdc40280000801c0500301a049a011922c07ca1d5a, 0x22c46414d5802254806008038d24b39740740200000401401c0180dab0030948126804648b01f287568148112a46146b8b71e343135195a17429a8ba127e582b214e2e8050029312ee76dd10811c6404740c314b198041bb, 0x1c0200a2a46bd9f0da022000c58110100000200a00e00c06d58024d007891930a4585b8d70100600a80c286d45d09601e49ac028e361e0140000a00801c068126802dc78d582e604da900c0000100380a00603409340, 0x15608089116b42c2e04f4e87c8518d1904070000040140140c8084ae09c0e81b006038e8a5a35c458f601c2c042a0f0f501c0000200a46f1b5bb942038000038040140212bd0f1e2046ad9a822a744103773a836a2581a, 0x3e60a01582e06260a468324dea1a8101c0001d06a8320000c6750310004d4188000e0290170000e0348158000e01d06c028000092758240005a8b4935048000380d90460003027d044000301780400000f27003e000aa81e, 0x1540ec6d0efa189a8ca9a4a14438af9607d9078719013d8d09f238504c0519b12a7f4071da8d48b8704d83da894ee0698a61c0dd00e000ab0404719a416b42d3501c78234ca24d439007c6802004461d090239fb4366a824, 0x186625d843a2080b800028ab03c8cb0da3482445aa6a8902981fc4a3126656502b0001f82dad905000000afc048000aa0e386e08c00007014010075580060140c8084ae0741495267c5080895304e06c0d1451e44a4cb035, 0x580c40000400e008050050320200d81d03403801829a189a8caa570225499f0aa2a609c1a942ab05140e499ab448e850ef2005d18a006750981aa8f007656494b4e0480ac140f232c368d209116a2981f93b058ff5d4b80, 0x252d38acd0c4d4656ad0ef628019d4260050d24e21231e46581a8da0560b9f6031186f05d80027ee384222ca0040000100a05036877d0a0320200e93b058ff5c02102086240f43a0040000f07a03c00001019010075d4c5e, 0xe00c0281901095c0e80e0525499f14202254eac01b03409c1a94532c0724c9002e8d24e20236840080a0020000100380a01d4280281901000c149520360752b8112a6cf8a101a04e0724c9002e8d54780aa076092ac145, 0x7b46c557bf80ba0840055aab03c8808da3482445ad0b4d54280e12c75a17027c854e9355301270bb171579be038002ad5581e4368779a4a174286982875a98027c5c4e86f893aaf7f01740e000014084710e000c0000200a, 0x692140fa9672e84041d3421f70a8130141e4cd81790e9335680301c0424b1d685c09f2153a4d54c049c2e8d18b8abded1b10040000200aab5560790196dc368779a4a169aa850081a61f8143ad4c012427c5c6ec9d0bb127, 0x408d00280b70040000180218d43aae8cc00a1152d2042ee014000ccabb56c8549900a0000200a00e00e8600503206c0e82701095c0d00eab14293550b16a244149952a4044d233e15454c778da2840ec0118522c2dc6bb85, 0x214684b612e2a72cc030003bb478a08a80b11b4c7806000008985592f800c028030006e05e00500000aac97c283478541dd01e5cc969304ae744d68030000280200700600a8714939a31802b3c0320600a80d01956009123, 0x3472d6f80c000b416881a0380027923303400000b09002000a0d1e150776ac1731222d5350533fc7200f873018080074fd018000070b401c0012224201c0003021c0180012b8030044b4a09301505f0e8c2622c7b00315f, 0x3913509b81f1a0826251870e6f2a8094820a09473ab803e0003a01e03c001260ce03c0003a0b6038001090d10ae9d00d0000142a0969dd261560a0d1ea144d0fc973a16828063bf0e434c2d80155a790eb9375a31280f01c, 0x16b42d350720347fa6a9c89a815c6801c0414400f01f042004eb8010005068f0a83bb560b98b5a169a8969303fd354e44d40ae340c3bca20b09d5c0250420000112d2614289a3e7283478541ddab05cc5ad0b4d430ca23fe, 0xa189a8ca9343f279cb98291222d59e1db69264c6617703a05c778da6f04040b3a27e2f9c7509f4724a92580c002efc299fe9ab3502b81c040088074fd00200005002ab0404060da1df478c68a825a77498141a144d0fc9a4, 0x5342c2c10e2be580009c43c07b1a1b3f028590a13f49cacf82cc95158076243e702ce10951e41c075dfd31026f128a41c91f2b456619e2170f000800008028038030047768f0a8282160b015f21c4b4980084ae01aac50a, 0x2788a715367e0447e9642843300e8179ca1664ab847f2434af9e43aef9d1712a1c0d39fd1378b6fbcac1c9594b54cf2368780040000401401c0151e010018c68a825a77498257ab050685003a189a8ca9343f279cd2173, 0x11e789870582c0018000022605f00280600a0000380401400e8600225b47804006a149a8ca9e70026148b0d7026cf19f8cc002000050070080085412d3ba4c00425700d560a0d1ea1400e8626a32a4d0fc9e73480a68598d, 0x283478541ddab05cc9693031a05803378706508e241b00c000038040144b68f1303160308c9851ae04e0db3f28403000004015560d616b3165068f0a83ba5cc9693031a0580337870650880c1b266030000073bb478a08a8, 0x320600ab0e02c00400002a3c774a08a8002618969302f80b43700f3a63a4c82042e6f9c330e51f040ccb41400600003804014008ee92da3c4c0018010320600a805ab04680625700c6148b0d702706d9f9420020000200a, 0x1401003b400260000200c00e0380533c022000008e401c000008f70180000282f00c0000089200a00000922006000009170040000200701400854141a3c4b4ee80139a00eac5594085cc631c531c1602833c204438b0185, 0x3c07ce99903560080001f7c407c0000105407c000120021b40f00002411c0e0000245480d0000243200b8000020481801300000483812001562ac81200400c0301103204c788b702805c0300000a4440b80000b5900a000, 0x2820200000100600c0000200c00400800002040008000042a00300000c008010000045240881901a0200580200000404808000008068190360740400f0240080000100e0dc090000180380902601e0000980f00405c0d01c, 0x240880d0180240000e01906c060000044c008800008004a1009000024058100080100000a00801d9f80400003c0c0100000340880f0000089680d00000c0300800205005800006018040010120240000513e02400002, 0x6ac0040000140600400263c0080000a0046300c000014009530100000600300c02002805000015fa005000010009640180000480c01a0080500a0000280b00a000008ee80200000a8f00d00003c0c80c0000248c809, 0x280100b0200040180400a0040000761c0140000f02a01000009002034c68010000200680200801838802]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 1991 94 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
