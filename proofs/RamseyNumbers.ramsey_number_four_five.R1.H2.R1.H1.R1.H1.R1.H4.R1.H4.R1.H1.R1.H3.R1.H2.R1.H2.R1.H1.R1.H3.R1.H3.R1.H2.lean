import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,3,5,1,6,2,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true), (137, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x6e04b0005e04b0003e04b027b5923, 0x4c0630002c0630001c0630007a04b, 0x68063000580630003806300064063, 0x1806918b1002d18b1001b18b1000f18b, 0x1c06918b1c06518b1c02d18b1c01b18b, 0x1401728b0c02d28b0c03328b0c01728b, 0x1c01728b1c00f28b1401b28b1404728b, 0x1801b38b1800f38b1001b38b1c02d28b, 0x1806938b1805938b1802d38b1802b38b, 0x3547101402b48b1401748b1400f48b, 0x59471000554710004d4710003d4710, 0x418710005967100051671000496710, 0x55871000518710004d871000498710, 0x49c710003dc7100055a7100049a710, 0x4a07100055e7100049e710004dc710, 0x5e671000526710005e4710005a4710, 0x594810004d4810005aa71000568710, 0x5168100049681000396810005d4810, 0x4d8810004988100041881000596810, 0x39a810005d88100059881000518810, 0x49c810003dc8100051a810004da810, 0x59e8100051e810005dc8100051c810, 0x5a4810005a081000520810005de810, 0x568810005e681000526810005e4810, 0x4d4910003d491000354910005aa810, 0x498910005169100049691000594910, 0x49c9100051a9100049a91000518910, 0x4a09100051e9100049e9100051c910, 0x5e691000526910005e4910005a4910, 0x4daa10005ea910005aa91000568910, 0x4dea10005daa100059aa100055aa10, 0x5aaa10005e6a100059ea100055ea10, 0x5dcb100059cb100051cb100049cb10, 0x5e4b10005a4b1000520b10004a0b10, 0x51ec100049ec1000568b1000526b10, 0x5a4c1000520c10004a0c100059ec10, 0x49cd1000568c1000526c10005e4c10, 0x5a4d1000520d100051cd10004dcd10, 0x59ee100051ee100049ee1000526d10, 0x568e1000526e10005e4e10005a4e10, 0x569310005ed21000527010005a5010, 0x418618003d86180045661800454618, 0x598618005186180049861800458618, 0x45a6180041a6180039a618005d8618, 0x59a6180051a618004da6180049a618, 0x51c6180049c6180045c618005da618, 0x4a0618004606180045e618005dc618, 0x5a4618005a061800520618004e0618, 0x5e66180056661800526618005e4618, 0x5ec618005ea618005aa61800568618, 0x458818003d88180045681800454818, 0x5d8818005988180051881800498818, 0x51a8180049a8180045a8180041a818, 0x51c8180049c8180045c818003dc818, 0x49e8180045e818005dc8180059c818, 0x5a481800520818004608180051e818, 0x5e68180056681800526818005e4818, 0x5ec818005ea818005aa81800568818, 0x498918004589180045691800454918, 0x5d89180059891800518918004d8918, 0x49a9180045a9180041a9180039a918, 0x45e9180051c9180045c9180051a918, 0x4a0918004609180051e918004de918, 0x5e4918005a4918005a091800520918, 0x568918005e69180056691800526918, 0x45aa18005ec918005ea918005aa918, 0x51cb180045cb18005eca180045ea18, 0x5ecb18005e6b1800520b1800460b18, 0x51ec18004dec180049ec180045ec18, 0x520c18004e0c18004a0c1800460c18, 0x5e6c1800526c18005e4c18005a0c18, 0x51cd180049cd180045cd18005ecc18, 0x45ee18005a4d1800520d1800460d18, 0x5a5018005ece18005e6e180051ee18, 0x5ed518005eb31800569318005ed218, 0x498520004585200045652000454520, 0x45a520005d85200055852000518520, 0x45c5200055a5200051a5200049a520, 0x45e5200055c5200051c5200049c520, 0x5a4520004a0520004605200049e520, 0x5e65200056652000526520005e4520, 0x454720005ea520005aa52000568520, 0x4d8720004987200045872000456720, 0x49a7200045a7200055872000518720, 0x51c7200049c7200045c720004da720, 0x4607200051e7200049e7200045e720, 0x526720005e4720005a4720004a0720, 0x5aa72000568720005e672000566720, 0x4589200045692000454920005ea720, 0x55892000518920004d892000498920, 0x45c9200051a9200049a9200045a920, 0x49e9200045e9200051c9200049c920, 0x5a4920004a0920004609200051e920, 0x5e69200056692000526920005e4920, 0x45aa20005ea920005aa92000568920, 0x45cb2000566a200059ea200045ea20, 0x4a0b2000460b200055cb200049cb20, 0x49ec200045ec20005e4b2000520b20, 0x4e0c20004a0c2000460c20004dec20, 0x566c20005e4c2000560c2000520c20, 0x460d200051cd200049cd200045cd20, 0x49ee200045ee20005e4d20004a0d20, 0x566e20005e4e20005a4e200051ee20, 0x5ed220005e5020005a5020005e4f20, 0x45662800454628005eb32000569320, 0x5186280049862800458628003d8628, 0x4da6280049a6280045a6280039a628, 0x49c6280045c6280055a6280051a628, 0x4a0628004606280045e6280051c628, 0x526628005e4628005a462800520628, 0x5aa62800568628005e662800566628, 0x45682800454828005ec628005ea628, 0x518828004d88280049882800458828, 0x41a8280039a828005d882800598828, 0x45c8280051a8280049a8280045a828, 0x4608280045e828005dc8280051c828, 0x5e4828005a482800520828004a0828, 0x568828005e68280056682800526828, 0x45aa28005ec828005ea828005aa828, 0x5eaa28005aaa2800566a280045ea28, 0x460b280051cb280049cb280045cb28, 0x526b28005e4b28005a4b2800520b28, 0x460c280051ec280045ec2800568b28, 0x5e4c28005a4c2800520c28004a0c28, 0x49cd280045cd2800568c2800526c28, 0x520d28004a0d2800460d280051cd28, 0x5aad2800568d2800526d28005a4d28, 0x5a4e280051ee280049ee280045ee28, 0x5eae2800568e2800526e28005e4e28, 0x56902800527028005e5028005a5028, 0x5ed528005eb32800569328005ed228, 0x498730004587300045673000454730, 0x39a7300055873000518730004d8730, 0x55a7300049a7300045a7300041a730, 0x55c730004dc7300049c7300045c730, 0x4607300051e7300049e7300045e730, 0x5e4730005a4730005a0730004a0730, 0x568730005e67300056673000526730, 0x45aa30005ec730005ea730005aa730, 0x45ea300059aa300055aa30004daa30, 0x45cb30005eaa30005aaa30005e6a30, 0x520b3000460b300055cb300051cb30, 0x526b30005e4b30005a4b30005a0b30, 0x49ec300045ec30005aab3000568b30, 0x4a0c3000460c300059ec300051ec30, 0x526c30005e4c30005a4c3000520c30, 0x45cd30005aac3000568c30005e6c30, 0x4a0d3000460d300051cd300049cd30, 0x526d30005e4d30005a4d3000520d30, 0x45ee30005ead30005aad3000568d30, 0x5e4e30005a4e300051ee300049ee30, 0x527030005a5030005a4f3000526e30, 0x569330005ed230005ab03000569030, 0x4daa380045aa38005ed530005eb330, 0x45cb3800566a380045ea380055aa38, 0x4a0b3800460b380051cb380049cb38, 0x49ec380045ec3800526b3800520b38, 0x520c38004a0c3800460c380051ec38, 0x49cd380045cd3800526c38005a0c38, 0x460d380055cd380051cd38004dcd38, 0x4dee380045ee3800520d38004a0d38, 0x5ed238005a5038005a4e380059ee38, 0x45aa40005ed538005eb33800569338, 0x45ea40005daa400059aa40004daa40, 0x49cb400045cb40005eca40005e6a40, 0x4e0b40004a0b4000460b400051cb40, 0x5ecb40005e4b40005a4b4000520b40, 0x460c400051ec400049ec400045ec40, 0x5a0c4000520c40004e0c40004a0c40, 0x5e6c4000526c40005e4c40005e0c40, 0x51cd400049cd400045cd40005ecc40, 0x5e4d4000520d40004a0d4000460d40, 0x59ee400045ee40005e6d4000526d40, 0x5ece40005e6e4000526e40005e4e40, 0x5eb34000569340005ed24000569040, 0x59aa480055aa480045aa48005ed540, 0x5eaa48005aaa48005e6a480045ea48, 0x460b480051cb480049cb480045cb48, 0x526b48005e4b4800520b48004a0b48, 0x49ec480045ec48005eab4800568b48, 0x520c48004a0c4800460c480051ec48, 0x568c4800526c48005e4c48005a4c48, 0x460d480051cd480049cd480045cd48, 0x5e4d48005a4d4800520d48004a0d48, 0x45ee48005ead4800568d4800526d48, 0x5e4e48005a4e480051ee480049ee48, 0x5e5048005a504800568e4800526e48, 0x5ed548005eb34800569348005ed248, 0x5ead50005aad50005e6d5000566d50, 0x5ecf50005aaf50005e6f5000566f50, 0x5e4e58005a4e58005ed550005eb350, 0x5aae5800568e58005e6e5800526e58, 0x5e5058005a5058005ece58005eae58, 0x5ab05800569058005e705800527058, 0x569358005ed258005ed058005eb058, 0x526f60005e4f60005a4f60005ed558, 0x5aaf6000568f60005e6f6000566f60, 0x527060005e5060005a5060005ecf60, 0x5ed260005eb060005ab06000569060, 0x5a4e68005ed560005eb36000569360, 0x5e6e6800566e6800526e68005e4e68, 0x5e5068005a5068005aae6800568e68, 0x5ab06800569068005e706800527068, 0x5a4f70005eb36800569368005ed268, 0x5aaf7000566f7000526f70005e4f70, 0x5eb37000569370005ed270005ecf70, 0x5eb37800569378005ed278005ed570, 0x5ed580005eb38000569380005ed280, 0xb1062010a9062010a10620109906201, 0xb1462010a946201099462010b906201, 0xa988201099882010b4c62010b946201, 0xa4a220109ca22010b9882010b188201, 0xbd222010b5222010b4e22010aca2201, 0x91ca3010bd083010b5083010b4c8301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0x9c8e3010bd0a3010b50a3010b4ca301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xaa0c4010a20c40109a0c4010bd0e301, 0xb50c4010b4cc4010ba0c4010b20c401, 0xbd104010b5104010b4d04010bd0c401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd0e5010b50e5010b4ce5010ac8e501, 0xb4d25010ac925010a49250109c92501, 0x9a50601092506010bd125010b512501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac906010a49060109c90601, 0xa49260109c926010bd106010b510601, 0xbd126010b5126010b4d26010ac92601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd107010b5107010b4d07010ac90701, 0xb4d27010ac927010a49270109c92701, 0xa49280109c928010bd127010b512701, 0xbd128010b5128010b4d28010ac92801, 0x8288311072883110628831105a88311, 0x6b0831107ac831106ac8311062c8311, 0x5a8a311083c831107b4831107308311, 0x62ca3110828a3110728a3110628a311, 0x730a31106b0a31107aca31106aca311, 0xab143110aad4311083ca3110838a311, 0x7b563110ab1631109b1631106b16311, 0xbc1c3110ac1c3110ab5631109b56311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x83cc4110838c41107b4c4110730c411, 0xbb944110bb1441107314411062d4411, 0x9b984110b3564110bb1641106b16411, 0xb31451109b1451107314511062d4511, 0xb4145110bb945110b3945110bb14511, 0x9b565110bb1651109b1651106b16511, 0xbb985110b39851109b985110bb58511, 0x73146110aad4611062d46110b41c511, 0xab9461109b946110ab1461109b14611, 0xbb166110ab1661109b1661106b16611, 0xbbd66110bb566110ab5661109b56611, 0x62d44190ac1c6110ab986110ab58611, 0xbad44190b2d44190aad441909ad4419, 0x83944190ab144190a31441907314419, 0xb3944190ab944190a39441909b94419, 0xac144190a41441909c144190bb94419, 0xab5641907b5641906b164190bc14419, 0x628e51905a8e5190ac1e4190abd6419, 0x62ce5190928e5190828e5190728e519, 0x730e51906b0e51907ace51906ace519, 0x62d45190940e519083ce5190838e519, 0x73145190aad451909ad4519092d4519, 0x83945190ab1451909b1451909314519, 0x94145190a39451909b9451909394519, 0x6b165190ac145190a41451909c14519, 0x9b5651907b565190ab1651909b16519, 0xab5851909bd6519093d65190ab56519, 0x92d4719062d47190ac1e5190b41c519, 0x73147190bad47190b2d47190aad4719, 0x9394719083947190ab147190a314719, 0xa414719094147190ab947190a394719, 0x6b167190a4947190b4147190ac14719, 0xab567190935671907b567190ab16719, 0xab987190abd6719093d67190bb56719, 0x629062105a906210a41e7190941e719, 0x6ad0621062d06210829062107290621, 0x7b506210731062106b1062107ad0621, 0x62d4621083d06210b39062108390621, 0xa314621073146210bad46210b2d4621, 0xa394621083946210bb146210b314621, 0xbc146210b4146210a4146210b394621, 0xbb166210b31662106b166210bd14621, 0x9ad4821062d48210b3d662107b56621, 0x73148210bad48210b2d48210aad4821, 0xa394821083948210b3148210a314821, 0x6b168210b4148210a4148210b394821, 0xab5682107b568210ab1682109b16821, 0xab588210b3d68210bb568210b356821, 0xac1c8210bb988210ab9882109b98821, 0x5a927290b41e8210ac1e8210b41c821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x7314729062d4729083d272908392729, 0xbb147290b3147290a31472909314729, 0xa4947290b4147290b39472908394729, 0xbb987290bb587290bb1672906b16729, 0x9ad4929092d4929062d492909c1e729, 0xab1492909b149290931492907314929, 0x6b1692909c149290a39492908394929, 0x9b5692907b569290ab1692909b16929, 0xb3589290ab5892909b589290ab56929, 0xac1c92909c1c9290ab9892909b98929, 0x5a928310ac1e92909c1e9290b41c929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x93d2831083d28310839283107b52831, 0x9314831073148310aad4831062d4831, 0xab9483109394831083948310ab14831, 0x9b1683106b168310ac1483109414831, 0xab588310ab5683109b568310ab16831, 0x92d4931062d49310ac1c8310ab98831, 0xb314931073149310b2d493109ad4931, 0xa39493109394931083949310bb14931, 0xa4949310bc1493109c149310bb94931, 0x7b569310bb169310b31693106b16931, 0xbb989310b39893109b589310bbd6931, 0xbc1e9310b41e9310bc1c9310b41c931, 0x8292839072928390629283905a92839, 0x7ad283906ad2839062d283909292839, 0x839283907b528390731283906b12839, 0xaad4839092d4839062d4839083d2839, 0xab148390a3148390931483907314839, 0xab948390a3948390939483908394839, 0x6b168390b4148390a41483909414839, 0x7b568390bb168390b3168390ab16839, 0xbb988390ab988390bb5883909bd6839, 0xbb14939062d49390941e8390ac1c839, 0x7b569390b31693906b1693908394939, 0xb3989390bb589390b3589390bbd6939, 0x9ad4941092d4941062d49410bb98939, 0x9b1694106b169410839494109314941, 0x9b989410ab589410ab569410ab16941, 0x49082000410820ac1e9410b41c941, 0x4c082000690820006108200059082, 0x42102000648820005c08200054082, 0x621020005a102000521020004a102, 0x5c102000541020004c1020006a102, 0x432020006d1020006510200064902, 0x632020005b202000532020004b202, 0x5c202000542020004c2020006b202, 0x4c3020006d2020006520200064a02, 0x6530200064b020005c30200054302, 0x5990a0004990a000543820006d302, 0x4298a0006490a0006990a0006190a, 0x6a98a0006298a0005a98a0004a98a, 0x4c28a0006498a0005c18a0004c18a, 0x6b992000639920005b9920004b992, 0x4c3920006d1920006519200064992, 0x6d3920006539200064b920005c392, 0x64b9a0005c39a0005439a0004c39a, 0x4c3a200064b220006d39a0006539a, 0x6d3a2000653a200064ba20005c3a2, 0x6bb2a00063b2a0005bb2a0004bb2a, 0x6532a00064b2a0005c32a0004c32a, 0x5c3aa000543aa0004c3aa0006d32a, 0x4c3b20006d3aa000653aa00064baa, 0x6d3b2000653b200064bb20005c3b2, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xc4000000b40000009c00000084, 0xec000000e4000000d4000000cc, 0x10240000101400000ffc000000f4, 0x104c00001044000010340000102c, 0x1094000010740000105c00001054, 0x10d4000010bc000010ac0000109c, 0x111c0000111400001104000010e4, 0x114c0000113c0000113400001124, 0x15d000011640000115c00001154, 0x3fd0000023d0000031d000000ee, 0x44e0000046d000001d5]
private def sub_c_0_0 : List Nat := [0xb64001d1b7f3a76c8005adbb75c89692d001762d8572192324005b1bbf5cab9000bbf73ad8800b5d76ad9db000176ed7daeb656b8005dbb5f6bad8dae00176ed75b0b5e002ec5adb5d6bed7000bb16b6d75ae001762d6dad, 0x205781d283ebc6001a7de120d781ae8a3412d22f10006f4e78ea5e1001775a4b45283780005dd690d10a05ce000d4ed9b506a2001a78a36a0002ecb4f6a0d445234f001765aa5b3001765a9b53000e81be5b2516e91c01d4, 0xb9d7951239d6ced703b227280d31c9b552ef798005dd69e5681eb44bca001a7dddb9c28cea34e2b67500034fbbae302e9d4bc0d39bd12b1c2681aab642bc7500034fbb241977de007c28dd2b520817900034f514a2db392b, 0xbc04adaa5e2bc77902e1d418f79af3a634577a1ceb67bd2d06f5354000d705203f698da0a33782085e9d4dea000d3c82b446aa28c3892b6eb782f480025631d15b9d6ce1d913b4c7265def4000716db43b17a69979c005dd, 0xbc6d2051de4000d15a70c7bc6001a7ddd03373851de0256e65c3badbca39db3b5c2806d9b69d96f0a2944ba46d0395aa00069f76ad6dddb9c28ef012b6a8419ccb87bcad9dae140412d55bd019448d380c800bb2d3ee70a3, 0xbd2e9d14de9000d3da235c07b7b0005dd032502f235cbd256af5800732e9ef4de9001776f4940690d70211606997a40034f72ae29a20a30b9781b692b1cf798db3556dcd70d10426997a4002664c6e56f3000bbad3cd0140, 0xbdc000a095e6f57ac005dd2825040034f07b7a40034f0e2d500034fb9c28ef012b032d502e5eb6aadb6f4de669d7b4bc5e13a8064003957277b5d3ba544d7b4005e5bd8d9cde2266f17b40034fb9cd502e0196da6daf635c, 0x6a57c0005ce6a178095b55032d51ceb8bbd2d92f75f0be2ebaf1b4e7148ac73abb6e6e90ae5ee001774badf10016ccbc5e37157bc300e5698d58d0df0000ebdb981bbde002eedadbb806c0d800bc17aef1b4e7148ac73b9e, 0x2a000ae8426997e0005dd2b57dc005dd2817d8005dd3417d400019b9cd42f012b6ab7baf9b8abc77c4a0deb6f4d92fa5ee001774addf40004adaadb31cf7c2f934c18f78dc65f1be6000d09a26e8d5872df200176452061, 0xbc97b8005dd2ea40039345bc80000cdce6a178095db3bdd7d6fb5e469cd71b0b8abee39db201b6822901fb4c6ca58072b7874875913b6a036001c53546a16cefc3783ac0550534c70b7c0303ae6e806c0d800bbb6b6ed815, 0xbd77d1b636718ea2cea3a13a80000cdce6a17809581bbdd6d2dc0c1b6ae32fa9411ced55bd39cbd6a2db381b000d15a70c1b6a002da5b5b68002eedb7b6a002eedaeb6d6d0005b0bb56badadae0016c2ed5aeb696b80034f, 0x3a8002e73506cf7a545b64bc36d5c7dfa001739a81d469d78ef001b20c065aa5e26b8e75049d36f4e3dd0a24bc4002e73503a8d380d8196a97a5d0de2bf28adc5de2000d3c2e5f9001739a85e003641895df5282d55bd1a2, 0x73c31ef15e945779c0e5f344f7d5b25b4b6b6e00c8006a8d42d9de772d7c17734c7600715db6a038002eedadbb80700e0003a97380cb546a1781ae39dbed7cef1000b9cd42f001b20c4acea5e369d78afd28abc2de9c79b7, 0x361000e0e64c68aedc3a2b6838db25e7000064965e06a006c2001c1ccd4da6b8b3a8415ccba774b789458730e8e89d82bbbce001a785dbc4002ee9743a8001a783e038002ecb52036002e7350bc04ac0c81b20c75073b8c, 0xbae7aff800282d400db9e6dc1d2fd1b7726dd8dd5fe000d400ddfc73c1d2fd3a5bfa002f12bc73f7f000019259781a801b038102f3dfb7197895e39fbce001a801b0800703a5fa74b7ec0034f0e57e8005e70324b2f0350, 0xbced76fe83f6d2395d1ba47377895e1da2081cdd03787117dd13372698576f38000324b2f3b5d28239af03506a606c525fdbfcaf1cd3a20e97ddb6a23c00d5db98e5bfa001a792c18cd15a65ff0be685c7b721cd8000003e, 0x259781a801b080d74a0a09bfb809cf36ebf46ddc9e01374415c2602000064965e06a006c2fde2080d4c1fb69bcee21d5e01bf4411d5602000e29ce226c02001a801b6a60fc200730e8eaafe8000324b2f03506a606c520e6, 0xc06072fdb8cc0841703073204ec1b205eb68e7edc0e04c6e2f030000324b301603bcf782fdb8cc08415a8353036e69d46050bc8adb63b069a410bcdf56af818002664cae5b02800714e7115604001781aedfec06002f3819, 0xd3c7f8716883fc00019259781a801bbcf80b035e20bee69cf874038de904e076f24170438a69a3180c800bba414ba3adc1000301019259783035e26a006c2fb9fbcf7dda68c6446e3f03800c0579c0c92cbc0d41a981b, 0xb66d9daa94468ce041f87375581c0060203379ef2b5c714db17817a688d41aa60669cd15319be256e1dbd355bf37a2f4000bcad700cdf4344de9aa9db204dc9c09d7c0c000828c6715808003586ea3fef3800bba5d07f8ff, 0x36d4dbd6093b781c0034fc12e31cf0c707cd170480069f825a283e0ba17dd5ba25dc0fdd5609000d3c6392b69cd9c1f05d0be0fdd5baa5dd824002f003379ef2b446a0d52f1df46f581c810c3702e20ebe07000de9a2350, 0x73ad71a2b4e0e2825061be706db43b17a68ed3063e0b00181d7860a03379efae06688d303b606000d50ea344c14001aeb4903980800019bcf80af2b5cbd06f303b836a8751a25e8000066f3de56b8bc303df53a978da801c, 0xbcf7a073abd57980b049da20a319c1b543a806da9b72148d30d11a16aedcc72de8000066f38e7c04af6f2b5cc14831c1af0c0d82cad353c12002ecdddc16d11a43522b4825060a473ad1cba3832f4d330495a000d3c1e8a3, 0xc1a5ead9a2444edb707607000d3eecb87726171773446a42901fb4c7525eb070000397d1a760d0017a00cde7c19797056096b8e0d786076d85e9a236d6a17e4edb4e71ede91260c0000649610568ae0da81d469b83000019, 0xc0e001ceb793b7818005e8c0f7d5a6b6d6a97e55ebad20b81af4000bd0066f3e0cc0e4b3013453b4d42f134dc1181c0060c03379ef2e0ac12d7106607714eb6f1de2c0e0000cde7bcb80895b67c1382af42f0c0ede9b601c, 0x2544ac61b566d2dbf06609000570a237bc18002fab446a17a00ce07743793041dbc0ca2f0492a256409b4b8451275dcfe070017d5b0b552898240037a692a294592b6cf8200034f6b0dd6f25e40017a2f2df4c0d809bd106, 0x70840b03800beaa2d14b6c344d54953566d257f04000bead11a85e8c1383dcee06c0eeb5ce5f1c1181c005f56897a5d0a8b452db0d13552544adab3692bf83c005f5688d42f401971781dd6b9c7157c7041dbc0d7b304a8b, 0x6bad414501b73e17f07800256d9d4537a20ceb5c55fabc783c00607bd0065ce608bcae77032bac04419bd01cc1b78d1238fc12001d0b58bc4385a2e080017a00cdf5688d4303aba73ae2ef4b581c2d270437d73882d06361, 0xc12d15a4df53b4d11b937d08468914b4c1ce002fe5fdc120000ce07c1f795ac609bc4385a2e0700182707a8b033796f237a6b181ef4610bc76d5c7e09000d400db480be76dcfbaebfb84000609c0f7a1cee0657583f01345, 0xbb804408800bc8dedc2289754da48087368d84000019bc97a3035f51ce4b1c58c6714db0d11476e4df4eba8b6f6a25d536920983c005f51cf7a15eabc716eb9b90c63457bda6060c0e002f4019c0e39d5eabc73ae2dd75e5, 0xc200f5bc871c22eb7080000ec415a1b4728f844005ddbb2681a6b5214983c6338f71488c82b79c20001a1b4728f83c005e81ce4b1a4e06b66065ac375bc981f07aba3b6e8545e1028875db539fc02a25d536902381c005d8, 0x69a2902f8c6698689b92bd71e301ac602c220f4005f51ce4b2f45b369381b03de9c2206da68a418cd30d13725781781eb7307a002eeb4fbb2681b68c6714db0829a22f2e75d7b7207a179a903d000ae95e9dbc218440034f, 0xbfa0fc203ae710ea9b4abdc02044088001ce4b01eb456a0d4c0d8a4bc57a00ce02c0d7dda68c644781dc7e0057ad5db98e5c00001a79050e41d1c3b81726174dd36ec0e001a2b4e190414000e7258066fa83d6a17880db53, 0xc22001a7dd96f628da90a473e17c2f38c76098c39b4dc0aea1a61606fae84eb607000e85c7a2ac00002fa8e77425851536cbd0000705f968839c0039d7168ac1e8000337a07392c07ad15a85e2036d4c2fe006b0dd6f239f, 0x16b6ed81702e001be0a407edef09b7d2be8a1a661300029105b860e7815cd34c3ac5e5c5613000bb8bce056d984800011033791cf38cbce4a88236718aa2da637d28c314000c54cce5c628006a006c20353bc979f00607, 0x718d62f40172524ac638c16d8e3efc8e7690519bea8b514d9c0b800022066f239e719811ac5e768ad400db53148101bde111c0d21a20c56af849d80170bc8adcd36720405c00011033791c65e7760e5c2f61302e6e1b5017, 0x23791c639e07a05c733753b2d21a80613717d6f9b4928e6f5a61b8000066f3811bc8e31cf03d02e398ecb48bf2d41ac345b6a4ac62b61740e38eb102370001cfb8d44a4080038c73d8015db9f71a89c62800022066f239e, 0x45b7017033809a2b5003806dcf074bf4e05059ba706e4d7826372c6e00001103379dac5e4718e781e8171cc6e1bea8b5148a9b3ba82544ac71b9fbf239c0db53bea29039b57698d840b8002beea5d528b6c20000cde7, 0x51489c1fb6a6f0da02f1047364100034768651af98006c37d4dc12c02f7dc95b676b8045b70c7032e78833783b2831ce9d472b79860b5e3ac829c835f70089472b91bd0002fa9b825805efb92b6ce04545289748da072b61, 0x237d6fbb6e3704b0958c76b8d9db0de803889ed9e00bd4dd308abb0c0e21a61462eede1b0800696d04626110004106392b6cea2af5346682684a115c698db1ad0e50c2e8f00000bb2d71a23521497cc6392b698d9ca31a1, 0x7006f30bb4c6e6182f90006e4e88ae617000d84963446a16cc0892b6ab7c863b4cbe17a1b6a63c2c002f637920f8540036102e0440e288be983512345bc64b095b446ab7c9a65e8c28001a7b6c0c2e743887672b7a000017, 0x18600db5314986000011c28e7af91b8be205f01361032d4030db373b858300a45e0dcdc1e1741638da3618000182f83a3c2c00008e1473cd840b8192584ac83615688d55a85f2b67859b75f12f0e0dc09d9418828eb36d, 0x2b6d3071800be251cbdb832b600008e1473cd840b819be5808dc5f1c3038dc1a0c6b856c7336d1c6002ee9a02b77b30ab5dc1e51c6334c2b600008e1473d7c8dc5f102f809b08195e0bbdceb811cc511a2355bf238dd58e3, 0x6dad35a85f9b66eb70a2f05dee59c0e0575630ca239268217b0c000bba5d5d6aef5e05edcb36c4c985000017bcb7a46334dbe4000718116dc6e0830c7714d8400017022065b0e1473c38ef2de925806da9b4dc046e0520c6, 0x727828618001c605c0cb61beb7d2f88c36ba4b0835e56b8d11c538375a6f2fcb6d032000718170337d6fa5f12b6db2f961818d7b1a220c6a0e0ed9af020cbbdd4381288d54950c36d2d2c1f8c300038c0c95b6d97c6fa811, 0x32001d1b732c0064003476865140b80002205c71819718e780e288be8893025b3bc66e1c7b6c2584adb3a8a1865eaf539d0377e408800022065cf38c02f7d0dc12c5104adb3a271c6072f1b6c448e3f023446ab7e4bbb9d, 0x45a38173b0dd0ad800bf2d42d9842be0e84a20000237d5a75b36b8e76f9df00eaea420b5b28c831b6266c0ae5d779bb70c38c003a0b6430c630006a230c5201bbf2109d18c3000045a181703230c00019574e91ba161, 0x698580a337d01c002eedafbb0df1ac5b53406e1bd34970c30494b8c1c2d84068e4202e20dc0006aa571b3b9f516af1d0b61001774d0358c186e1aab411800fdc5b6f6f6380dd39f71875cdc000b5f7609500dc1ed2c521b8, 0xbbadf1ac12a7183842eaba68ad24d060c6e475dbd83f44ad2c95000bb2d3dbe358c26d485185c73ae2d15b7a73c385a2e0c696d046112a001765a7dafbb0df1ac1b8146d485203fc0e175c6263716d3470348be64a807367, 0x14675da1de36f4d24d01296c20380037c73e0fcae289682df5d09da57ae19d7101204001be00e2546e0812bc576e31d8613b657a8d095c698dec209d66fa0380034b68230af5000c0a994bb34bb64001d0b8f4506e00034f, 0x254000810750c0ebc95000022d1da19606cd7b9cf37a3b440800011bcad52fab5068ad3ad9df9288d0ef9960742d995edb418256ef70c5b70d880737401c002ecb4fbba039be35871c314812bc0bc389d0b8f6a4d182095f, 0x7164a8000111c606da9b481497cc71800022d409537d6b838ef98761c600008df56a0d15a75e56ea681b35b41836e1be8000225802134334000008df56a0d15a75b36a838ef280e7160f533263254db1c79606cd7b870b9e, 0xb684a5a292abf4df5c58c0b70e3b0436e73c0f4950000237cdbcdf7bea4082003dbf8db9c700002238da981b148d0cbd5f36f37dcb03662557d494b4568e381d0abd20456c2038573ebb8eb3846fa002da3757336e0700c0, 0x6a2044718756e6d0cbc92a000046fa8e3254d42d9b4e68a41494b7d2f4e75bcdf6be6d82f807528c831cbb6cc0a6ed77b861c60000892a2f41d9a197a000046fb9a06ccdf4000111c77d40db53148d0ef997a6f37dcb0366, 0x2bf7f0003510224a8bd041bded0db595fbe4001a8811512105143432bedcefa8e32c0dd1c53a25797bc000116b6d99ce3a7bdc3fcbd17a0005e9c738c07a5e80037a73c769c7000578769bd3ae07b825a75f56e57bcbd000, 0xc261cc0db50c30dd1a2976c238300001b6a051cd1349c2386000379708a2dbc39c3ace21cd3ae44eaf5c6613000045a8df2512105a195f6d68a1c52bd6e97d4b0b9ebe37f1d281b0e7830001a2be2e66fcb72578aedd2373, 0x7337baf8dfa6cd7814484173ed91a18e42bedd30d000734a2cb0ba86e8d530501b69a4142fe19000045a8b661cee65d0dee1fe7655eb8c708dd0eb61873e0ff09800022d46f960c6b6d99ce3a73b2af6f85ee1fed0dc738c, 0x712e6ef3de475eec15e9d757475c00351023792f3b58370e8544841450e7f03b7b686e2ada9d7c1875c0017b6f57d0b0ba1c1800008b51be583071aee0ead1da1979c26a25d2b76417865bd5e42f7869ba2babe4001a8811, 0x74f7e54481bb9ce9483874bc18640035102275dcde13c357e55d1d3037739c2b791480fc703476c8d990528b6ed80c81e13000d44089d7736ec303abd574e854484173ed1d053591c9781a805f03784c0038670a82703800, 0x1ce3830f0e70000440db481497cf0f0006a22930e800022d9b0e00018d84f0ce1ac3600008b43c34001a8841c320006315fbe4dacebdefc26000ebb9bc27865d82bd574e85cca896a9829cf81b1d017ef01d7000bb57861a, 0x31af917a000045d00c66cc39c9517a18c0030de1cc263fcebbaf3ae001bae136a1781ccdf9b68386dc0c1718e4b0f97a18d7bf09800254bc1d7e1f000dd5cc81bb9d8770d613c38e9eda0e71c76e1b68c0c26001a8df9, 0x16b6eddde25c4b8005adbb5778a49490016b6ef180300002ec5de21642c000ca14c294648e99a875c005d8bb95c8748e9001762d7d7214a294005d8b61778650ca001762d7dde14c298005adbb9778b196300075cbd17a, 0x2004dbfb8a020005c3b7f6fc005beb836fc00572bbd6fadfdbe0015caef5beb7c0008598074060c86c10be4002ec5de21a434005adbbc60cc18002c65249712d29058a503a00016b6ee5722c4588005adbb55c8a4148, 0x300329d05f2010592e0dc329433206dc3001762d80cc198002d6dda294528000ca14c58ca4cd8a2483ee1800b5f76907a0f00058ca492e949448e0dc100176ed81c1382000048eb81a590005d8bb83ac75800b5b770b2009, 0x2934526d21dc26002d7dda43a874005dc59eb3c005c000c028650a62c6524975c141e9ce6c1c153b45160cf397468ef9000bb76beb91a3346002ee572582b04005b053aa74005da4e69cc005c0014028005beb817000010b, 0x194298d19bf25b18ef9000bb76c2b91bf37e000b18a619475ee1dc00157cb0d80659ea4309dc30016c2b9290520000650a62c6524975c001401af92cfc26a74e7ca64d49ce8d61b00176ab926a4d4002eddb039e73c00163, 0x25f0931180015283e23e22001762d78a915200096e21c42000d19bfc41884001a43804ba31e2000176ed85de380700005dbb5f778d21a40004b4df9a338269897c64c36002d6ddb25e4bc005dbb5e698d3000b877caf9000, 0xbbf6c6b3e280017c8df9a3c4589b13c6430033239c0d16d898005d8b5e2d85b0003466fc96c081982a632627001886f91bf34652b11e2519989800624a35894002939c74750ce240016beed219432002d85de526a4c0014a, 0x2223e3164a6c5a0007562bc478b0000ea2c702315800bb1772ef0ea1d4002ec5dc1f03e0005d8222444005dbae4774ee800c53646c932dc54002c6d8fb1ccbb14800b8002c05800b2965ecc336b2a00314595b28cdeca000, 0x173ee85d00016c6efdcfb9e002eddaf3666cc005afbbc8dd1b80037e68cac2208cd8b8005afbb488110000b5b768ac158001772ef2c8590002d698a314002d85de52ca58005d822a454005adbb4554aa800be5884eec26, 0x73f8c5b2b5a3b18c9d0e33c68da5ab129c6a00008b432c0752f9b79c68001d0b9f5158cc0001102f8c80035107f8c40001168f8c0003510bd8bc005dd324648005d052aa5400351ba012024000ba1546e8000bbf6c6a8d51, 0xbead39ab8e3684291beb606be8310535e1898d8ea5e6c6f8e1c837a1c9811ba060c72001a33812078e00034f0b8185d6e37000831ce9d9715810de37a3598d800103188e58d6000562e34591ac68c2c8003992f587717e30, 0x6b610820b6868400008df56a17cf1cdb56ae4a5a10a4becd3871a0c28d8e9b45e8c6c104de26568ce70eb0617218d800011bead5c94df31c6d09b4636082751ce3870c0385ba636001796f25e7288de81ee3a000046fb350, 0x1a8d971a954c322cb1a5906acdc05a0b2000d3c4708e001774b696d0016c68f3420016c6299230016c6240f40005eb15629b696e1ba8f4a2a350e58d36b58d4aa01b16564091b626acd08698000237d5abb42be78e494e36, 0x1702ca8d36b165314992c54e65a116d11c2ca8a954b20d899b19a5f75d6bdc48638a15a83547e8de50488e00006df1899890001a8899132002ee99a334002cb597644d88003276407e56fcd12a8001cce1c2f570315595, 0x2f41214abb77a347671c8b06e64a0dc8115c85126a4e96a6a5e28d36b03d09188e395454593276407e6b24455802d268b972a80dc005d058e55000594b818a4c962ab20d88cd2fbaf71214287ebf2286938b2000d3c508a1, 0x69c51cb0b7a50a001c539cc3434da801bbc417dd6ba2c68575b919a000e2b021bd6f454c00160452db4698006a21cc59000bba54c470000166fe8d29625a68e331b346f8bb10ca459058e8700a43a556e062ac53656ca5f2, 0xc3b8c4596306ece69429d688a001ce38ac3434dcea8588abb5d6a8500186869ac76b911483c5368b78a2280068adbafd9bd6bb14c005f528e585b6b5d4526f083b5c88a001601bc6dab1c00011be6b000061a73854dc619a, 0x206d6dce9d9bf2e703ab432f6d38d66054c6e3e8f000022d45bd602206dd9ad907709344641bca3ce75d75e91c806c1f85e749344000116b67647439c6d8db8bdd1e000d44089076b6e2cd61d91d0db9ce0752f6d0e68800, 0x5766d9ce3965e18d80035107e06dc4a25710d2c7215c6e97d6f8b737597e68f0006a2deb0137607e06da34d1c6cd72fb51e702d5268800022d6dbd602207346f2dec68947978354738e04ecb6d3786d9cae36000d4408b50, 0xd45bd6026eca241fcd1036d19a851ec6d7d471b4e7383115db889a200008b516ec0fda351e036d4144b5bc2b8d976df173ad38ecdf9359815c7a63c6c00008b76512d6dc0e3644ae50db36d72e7657839cc6c001c4393, 0xc1b8e5a2e112b98e8002bc576dd31c800c60a140d97abd2e75aa3a23acdf9c92c7a3ce571b000c1a8928f00071d7a5ceb546a1344ed20c6b8df883b45bc17d5c0b6d2f1799a5b9244ae48003516f580a6890368cd641fcd1, 0x7146e4de36fc7a00008b5b7387671f000022d4577dfd5120fdadb9c036d04eb178286571a73430c17c1b5b9d44ad51c85e6c7a001a83ab7357e718b72c237d5a763c001836f32277218ec00636c60a140db502f4759c95f4, 0x4a003012ef2eedeb08e0dc82001061bc72e990ddb9670cbbf200006a21d71f800022d6f1d0000365eaf4b9d6a98c30d285c6d8eb1db9271c82ca1b5dc798f71b0006a204577903c7ad9c83b7973b8f820b47686766f9943, 0x3ace89c42256d6e470bde6bead3b0b8006a2183220006a038f1f876c2ae09cee423a790c000116f2e76d98a4be01d5d48416b6e850664071edb3208254c6d3b0697b6f5908003a972e0941280072cea0128250016beed025, 0x2551140db50bd2e75aa636c32e7321df4c1b479a2de6c22e54ae36d722991d1393c720740e800b5b7700e81d0017d31de392b857000636c32e731d01b2f57a5ceb54724e3905e176bb90c00350c7b8671d20ac878ddce644, 0x18771820bc8cdf9a76010bf7f5c464700004707e46000d41aa349c0d9140015c574eb5c539c1d1829ae606722dea22a8a1c8d9f1b0002b8e76fce066f581319e0d88a0000de1dc60b00de34d722001cf38cc085700017a, 0x57b8c30d1d96b8de5aa387a3d92668b8ec8c41da2db200082ca1e02c2241dc6649000d46f8648000076fc97abd2d41c53ad7398d914354be2daed934eb64001c515c574eb71b645036e470ee302a791f0135d6938cc2fe36, 0x696d40d114368b925a3649000dad12b881c8dd3248002f56c80de1dc622cb1861a6ece68eb38a7388a324b6bb64002eedadbb406b2480003a5eaf4df9b65877188b2c60dd9cd3a83acd51d6db2000076fc97abd2d42d9648, 0x2f0d2f2700073ad41a7345c9899883de46dad72fb64d000046f4b50b66e7578354bccdb6fab4520f92f05b5c7077cc52041c7185905604701930001a0becd71ce907c9600071b4469a3a0643747185ef250006d78c51281b, 0x415942fcb8775b479c037ac7b85d7861a75050cbde3169d8470b800c04e7727b7a70d8368f6041c6bb9b6b9319089c62367ca0003272f0c9e001ce38a50b8770c81b6a0109ceb54c9b7d5b69bc6b8dfc83a0abc0df9c0e01, 0x686685a3945574175b92bc20b83cbdb8073857c2e800c1a891c3b8f4cd815a6b54c92001a89d957b7c1d2288be8dfcaddb2000076d963f5dd8c30d179c92dd9cd6173ac0740017a6ec82f0164abd385dd4354c2e001a8602, 0x218002ee939272002e0006ca200105a0a7019400001d2f4a2b2485d18c001a88116b63182edf957406dd20a45117d1a1b742f205dce37f3b217400351022d6c633a3255796f4df7510e700db4d6e6e39d20a40ba1740034f, 0xb2b946ca0e81c8d71ab355418689c01bb71f6d5af139ca59507b9548426ff0de2729402623ca41987028d65500194f13c1f944690e016281033054c67ca80009794a0132a32980014c328864213466fc96c63ca4002e810c, 0x6d638eca17a11d65728b4469b9286036901ed789ce52ca9958005d8b5e03c0780003a38d7717ac604aad961a2f385c633a46d79540db4469b9282f905c0451f2a800c61942ca08e6a17a72ae45bc0e072a8005758c32861a, 0x6d65e9b9db2714e70dde55700831bfde9452d372b000c098372a800c358c00ed942f42387192a5dc5e6d936bc2e319d2650575955d5b882da991c7e56bd2d5322e061d0de9ab5eeca4309af139ca8002cae51ca595329000, 0xe41d1c13817265e4dcb952ea002ee8a4686d1ca2975c1e5edc13800e657c1fb81738e68eb17500195f196302f56c9c539ccaae91c02ba418eb5bfe34bd28a5a6e580018c0bd656beb7dd60374746de55d2bd3a8eb72b800, 0x6d98e0a13820eae0dce1bd454105c0616000e5977976738ea420e0f000d470b175000076ca17a11d65718654caf8c8b735aca44e72c3a350b7a6f2df751006da6b8e4465d4b7000022d44ba975000d3c52347686514ba905, 0x82d508038ac08da1d4b60c0a404deb5e70082b1c000714ea1bcb9dc0b805cb1bcc618740db50c6ed3af8e16000d4707e0f001765a7ddd148d4851b4569d844d0b6c4cc99707aed5e041f0b6376b8db4a060f000293089a1, 0xca9950000116c0d78eca0c4158e177ba8512a29c06540000450538ac08995c036f08250da1e38000047265e96a16cc71e381904a4839ac6f37daf9b606bc18420a0c415811c05b300004471e4cbd2d42d9b5cbed7cf1b861, 0x2b6e172c8007618c1c497a376e1576bac7057e6e7107c0514f23652000e29ce228450002ca17a11c074b761dc7e06da85e97465d71b637714e732adf15db7b8b6ba4c1ed15a7379c2c40c745b34cd951ab139ca45b800351, 0x419347290006fce88eb65a0017dc13b6dca4001cdb894505eb242bdc60ec0ece52cb2e55d6603bf380c00659c6006f18e0370456d055f56fcd3413e0300006f18b48a3d80c83b79bee09da6e030016beed02704e002f8aed, 0xc06001c4b9b2f48a301bafbdf8eb2965b72a990ddb93705971c76430e987718de058e41f2d5e558e0014401cc1b781331bd6dae1afb1076b9970002edc14751c736d0397d082e5b0017bf1d2282f547b21e31ca4e8b2d1d6, 0x1c6e25cd97a75f7bf0fb736db8e9d8643ca59730e8760377bc0063270c833235ec20b9700035003806dc705f6d8dc8d0e5200038db6a643766f13338641780f0d646342d39a5b720bf90c0061d0378fc3b3857086ed77b98, 0x5e038f0ee31c34ea0bdde9bcad3482e43000b1d77def1c6e6cbd350bf41dc0db4d688eb30d6315745edbb36e416323010770017bd638e37365e9d82ba57ae3db651e6f482d06147bd83a1a2b50036d3718a236fd87c002c7, 0x7597b1aa610036d35a76430be09dc6827000d4721e43000d3eec83e146de9a920b418df9bf83fc86001a8e10c2000320385c3e002f7ac7712e6cbd61f5e0bbc3be430377a6fcb79750eb0eca25be2e3dcb34e4c61dc002ef, 0x6535cdd6000776edc43389000d46e808610c002efd2658e002efd1f2dc0001381d03a00005a96b2b65047077a42a543b8002dc09c3b80073609f1863ac3209c005ef58e38dc4b9b2f41dd321bbc3ebc1d8386574af5061bd, 0x41910b1b641165498003797508314537a8840000de1dc6186b1a34d688414a3df4be2de94a000c7e5e70d0d7000a540e827c437c94a05d186d689041b87e4d46bc42186002ee93526a001a783a074002e83aca3e00182b18, 0x1cc1c851b836885000d000bb56b6eeb4568f78c9612b698d9c0d28a748da07281a0005eaf4ba3bf209e93630c7e75b1b392001876f4b50c91910bab9dc321d9aa63a70f479c7392416759a4e3d7567580037974609cbd5b2, 0xc603980017ab64e39d1a881ca000138d7738069a801bc3b8c32c2850e40001397a5297a5d1df903586b1f9d6c6d7c70781a0005eaf4ba36a809dc95f12f206b2c60f034001a881a034001a7ddd73ade4ecabd6f17c1a381a, 0x1ae1c9d68e60001c872e48cb01c80017a7477ddb6a29446e547280004e5eb1d05db64e1dd1df7446db4390000e43980d12cc743940d0000358e81397abe2bb5a712cb64e8dc5de520a4b0006127384b000350bf406c72e1d, 0x83c001b581dcaee71c561d0769840db9283d7a72b1bb6fe518a300002311a0f000023079c900038e7d68ab5a2584820d96a001774b515000007413b87a3c500393ad2800017763f7038c328140001774a812c0000741381a, 0x2c6b2160e2e8cc8dcd98370ef22e0829504e074b72c72a8e268f83a186399b5a519024b25a935280540b565383d11b2be1d3ac06c1b80003a09c9563fb658c2230001cc074139461c6bb89563fc938c30d650c2f33e69284, 0x4d8002d6ddc2d85b0005adbb4548a9000b5b76c9c13800176aef26c41c0010794a8e030c005afbb57790707700186f10df237e4b4d1e22c4d652e000ab2a02f14e2a3bb8b53995543b11c660eb2224568d4649494394b18a, 0x1762d78ba174002ec5af1762ec005dabbc9bd37800b5a61cc38003466fc3b92d29318c61e1b52683936526a3b6c85b0cc85178c0012d35e732935b200176ed81cc398002eddaf35e6bc001a337f19693000270548b64a8, 0xcf7c0001d61cc074bd1a337e0dc3b92d29318ef962701402ceec464de6294b46658e2ecd9b8928c5180026f2926fef91ddc4f18cc52968cc2ecd9c2a88c0007301d2f511b2be1d3ac06ceb000b5e90d2180043a2ea155ef, 0xda5ab0e828c0001bdf229389c04de30166fcd187725b18d4b18a8cc2eeca5c0c526cd3780a3bb7bcc3e2a03ab1c7336b4a3204c941091675813a43caee71c53ad28c984a80d51f1405645f0a95465eb83b076001a8dd0, 0x6d61def815459a71c359505c4e1ca02848040789035a03c002eddaf03c0780001179ca10003510d61ac0000994f3749b9c7af55d329a6da953497aa84623554e3800b0134aa94d200174182d520016c6a954a00174166acd, 0x5900794e96e2d547f29c1e03c0000e8e61c609c9517a3acbbb24ba428c480c38772932049626f012354888f884e4d4a0150a02b22f83d703d4641d0002f40781d01e000398eb027c7f8c0952eec3585c0e97a1c79272812c, 0x6fc0e837be452713809bc602d379a30ee4b631a9658e5e81398a8cc6cc051dd1777bd21987b818ab14d95b2830f0de211cc759b5a5190264a45c1007638d7712ac92e90a30f72402e27b83a87eb062338926a500a8501]
private def sub_c_0_1 : List Nat := [0x40059b915dc38e9c7f81600179c0b1d46fee9cb0016001776d6ddb02c058005dbb6008010000ba09b82e80004e0740f03b03c0002e81907406f0ee58cae3940d03b000074bd5e9bf2e8c1d00004e0742e8d7c7e0670d019, 0x6a17806abae73a3dc1ea8b69d870bd8e17183dc000e3036d42f0e502f6d18828e26ac3dc00350bc0d51783a5bc2a2b0e5b41c36e1c62631aa0030ee2f164e69c43aebce05871af06e5786f584044ed3835800bcf86b18285, 0x857870d5fc83c001c5b9d38eaef223aec61868ec35a202d05a314379c002f3b7c716e74e3e443b18c137000714e71149c70001ac0db501c6bb86be3fc618687bb58bcedf1d720a68ce107120c6acd249496a00038db681b, 0xbc2a2b02580c1a5e0000e1574d91d10e4b000031861d036d431d6199a4e75aa383bc0e8dc5107c9b92dae3686da6dac00e26ab7b4bc178000e89b96012f0e22c0000c3a06f1f876753348002bbc88059d10160017d4e3a8b, 0xc60e69c428a44d787283845e0bb5ca96a0001ac0db502d49baf03ce6a8e9ef5b6dbea68325b4e02d7870206b000d51d3b504dd782f334e83c058bc64ebc2e3145580bd60031861d036d431d6199a4e75aa3ad707780bc15c, 0x742d52f73af7540f5c634e1c251da4944000d45d7baf000e2dd78606d8998ddb9875e0030e81b753349aa63774d93b2abaabda0031863ac3b9130c81b0845e1d4cd2c6ed52f58000d77e47381bc38d6091e1dc5e2c8e9a50, 0x754bbcbdb8420a832fd35d146322f680069f765b734e57428dd5b520be28c00288c6787073e1200038dd73722ef7f0003a9289869a85e974d871d0dee1ceea81eb8c69c384a3b49bda001bbe1d036d42f6de9288109d361c, 0xc4d835b68c8c9b949c9e412ef8bdb95ed00089c62359ca4001a895ac9a001ce0e3c4d7e5a6b441918980038cc1aae9d0e26000d530534d20b87c003a6c383ff09000bd6ddcec39c1c65130d20a7537b40db4d6898befe612, 0x516df9d4e126a00700dde7c5ee89cf821c24002eddb0042084005eb6ee760a25ed5168294537e580831d4b76c34585a7345c3f813293a62ef905b562fc24002f5b773b05130d20a73838ef6af07558480e5f4a3cd170fb87, 0x73ebb95de36ca4002f5b77c4c76176df1bf4bbdc7b4ec0b494005b1a4a5a80016abd77b5bbe2674c762f22edbf4511d4e1ac65936fca855df7f07be2f1ee000b034d6888a482b8a2f7934003aac25898005edbd6ddd0528a, 0x5e03fc0d8c5c3996317abd71ae3d1365d000e6469b541fe06f0e658c5e575b965c0005e9b239f1c59600039d75caedd0b8f1a634c006307325e9b2b5abdd8c8ec62674394b1a3696ac4a72b0007323fef717a516a29ceba8, 0x8597c000c5c6186b2b65fcbd974000c55779132fe30cb8001ccba1c38af6f70c518a001cc8e3a4abbb1fe30c3595b2e65dcbd97dd0e1c57b7b862d25000e7dc6a8a44d941c7b843b397c0062f1c4d05a3143cbc001ccb54, 0x57a766f2659bc19732c8006a21cc81b46cb800292a6e716e76dc65f38f6d30d6565778732c3536e457537000022df4b001b6a6d0c52353001970698d300034dcee1acbe34c00525cb99772fe36c2d9700017ac3b9100dba1, 0x71ae3b0081e001495cc8d34dc3172ce1dc8997f2ee36752de6f25ee2028272c346515805c038d3aa34c00399c6a06daa3796a0d95d4b68252da5a4e524198eb2e8004dc31469d257338c30d656cbce7dc6a8abfb8072838e, 0x41a174001bf526a5b175212a4866930370017c8df92d3460dc3b949c4f18c04de3b29700055950178a4ee9874de6294b4661766cef781e52b4864585d11c64a408f77325a9285251a6d51768ff037871b2e58c3b8bd45630, 0xb12002add89b10c76c4000bbf6c6add5b0006fc969a346e2ee31980a4a60e080d6bc6002ec5b01ac358005c31ee6013746516d494001803068353700082122c6f20d001762d80de1bc000a492e0ba68e0f8f70016beed572, 0x5eac58d37338c30d1b8576e7f18a8903787062b50bdce381eb4ebea689b90c500186b1817ab1634dccba171e6e31a15f6e08a4de379370001cc97a6a8bb47f81bc3987717e3073ee354522671ce3ec5800b11632c5b1c, 0x37e68cdc46346962e936381ac48cc5c0d8e76332c8001522b455d8cb18002ee98b316000ac2208ef8e0002374691dec5800b5f7791a2340006fc96d2530635a081b8000d471c0d30005eac58c518a000698c5c33911d08c5, 0x16c6b6662000d3c43887000d3c4809000177498130000d442d05a00177ed8d6dada0009f1582e52a730800b5b770b91720016b6ed93e27c002e823d47a000969bf34718e8d877cc0002d8d1ba360009681eca20201bd88, 0x6ac33f33000c74e8732e66000e75bc9d9cca00008c3e87c000969a362cc723dd4f5f5990001bf03d9440412d06f78cd1c668c61df0e81b6a1626c4621adaa8c2d51a906ed0a61301016298e090a9efbd7c887aa798aa9663, 0x6f78ec4d88c437c8df9a3cb24e0a916c30118f3023d47721730e63cc96298ead73e30f93658cccc532326590005e86658919d621b28cdccd95b2fe66000e64bd0ccb1233b1a81b6a8e772ee665138671a39fc34a9cafd8a, 0x6f78ec45f237e68f0ee44cbe06dd0b9d6f2d430ce427538d9c55e4bdd7c70b60fbc06d904df669d971b80d3cb237b1716a8cc62cc1c0890799b2c800cbe5eb223a1c339772c61d036d42f06112baa29c00c503d9440412d, 0x30718d1a5261ad6cb0d63018a5eac4d88be4378b518b81120e3991619c1373361c6b18d54495f34ee7e092b654e155f23f2287990003510aa154005df8250480035109a134001522d92a49c663000315cc97a03d9440412d, 0x3457f6dad6000177e3c478000d3c3606c0016c6b03e4001774b29650004b69361ac60314bd5f237e68e044838e633826e661558d70e3582bea24d3c1273e1555b2a77e4f90a1ab600007b288082e45609f66325a68cdf837, 0xc4d99c1c8b2710034ef1306f876105633708de90600d000e7eb6e302f44b73441199f940ef633cd2ae4ef000b635bb3480099b33d8c4cf00186b1814329933734000bb16bc0680d00006ef53503456d73380044b8c5a5b88, 0x708de9062b60006fef192d3471986f1b8b1718cef000cb386b180c57325e89681eca20201bd89b106fcd198327c560b9463cc61dd1a5b2a4c35b3244f56c594c5be4ada5a89185a31aa8ef73c5a341b02ac128f1979cfd60, 0x37e68cb29304d853aabd4dcc958951ce51568461ee6800177eb15620017417fe640017411e23c000d42fd01bc5e1d1c4376756e070095d1c6bc1b9384042084005f237e4b60448319cae40017ac5ee7f18de46f876105633, 0xc66a2913abdc38e32f72b60018c15b17ac5ee21d7589ca26031aab973f8c4d19bf25b18f0d0c57337c9c21d9580830db3a1c67805aeb802badeb06021c64d39b80c44768f204b55cd03a17cc8756c00113589ca362310df2, 0x1ac3da6e66b001762ee0f61ec002efc1782e0000db50512a28aee5069780643b84418d770661169d9a8002ee5df89a43800c358c0bd62f73f8c55b0b2bdaddf1315d3b0bbdb560156c000bd62f73f8c71839975ce215b650, 0x732a2d44b8e6f8e02f89b769d9b40001e25b94404037cb26fef19a301b198ef180cc0ad80db508c61dca90dec358c1cc97ab13621d0e34cd4e7f2f6562bf05dab2a3a3520d3c16589f9ad0937020b91af89616f59b0000b6, 0x25a0def1d88be468cef16ccd0be63e44b608f917e4fdab2b0d8e54e56c00062b992f407b2880825a0def19bf3479671861a01b198ef180cc0ad80db50cd8aef32e6dc397badadf5c30689c637257a0340017a576e7cec0c5, 0x18a751a6a63c6389b0ee3071d868aeb6ac0235db8e3525a0dec4d8837e68e31e605721dd1a23a4792115b15831648d5b0006a806f17e1dc34575b52ed514de8a0e31c4d8c1c76011aedc46160a718751b90e8ca007b28808, 0x5178c1d139a3a62c9bf20b414e195b0002f407b2880825a0def1d89b106fcd1b9901ad500de3556d8b8b546630662d5c80d00007b288081bcad8c01b856c0000f65101037806de7732bb47fe1c2f4d500de2f73ea29bd141, 0x514575b2ba6bc2da80a06b5e0899aeaba72a505b71b7026002ec5dc0280500061dc605eb17ab6bcee95b20b29fa04c3a5e0026002ec5dc02604c005e1516e88e9b7e416829c34fd00179cbd3545da3fc0dde1c3987717a8a, 0x6db7986a9771aa002fa9a26e4898002b6bcf871d3db41c2bc2dc38c182380002b6bcf73809e1c74f6d071db869a3000b000c3b86b1817ac5f79c09db41c16e06036d1c658142ba202d8c409800c3b868bd62f56d79c09e31, 0xc60a26fc97a02cdb5d158057797b27b567183206a80002606efcab62f4e98358d5000d42f05f91c77d4d064b69d7870228a576e880b000bce059a85e01c004c6adf6340d700980002cd40bd62fc3b86afca2669cadaf3b72, 0x69d86a0f17b1aa0030ee2fc34899d734e0e81ac0001373a5eb0e358517786f035d6a17eaf15fe0378c5d306b02c000bd5e756c04c0db50bf3780700166da35545de15e179a0f34e0260006ade702606da85e01c18670d15f, 0xc10e117764628ee15d79a0000a2daeb9ebc4d172361d08406c70000026e2ef201fb7098c6a800026e2cbd5e40d606da80d569d872f8db474f6e0bdaef36d869d7384c7e07dc281f00176ed801f03e002f201373ae2da8042, 0x1871b93ae2ba40db20e0001785cf3581c23540001373a07dc60e1c38d6145de103e00009b9d71605ada0d51c18e8d022b719789a2b49c8c51d059da418db1ce60302c00009b9d02d6d06a8e0c74d76f0b9e71c82d0639c, 0x6f38770d6302825ece382070ae005901f0400000ee31c5ee680f800026e2dce81603e3841e8c81c6354d05e66fb7b80b0006a3878d0000026e75c597a03e0f464263688356f25b8b6987021630c3438317e5ec22d58d08e1, 0xc6088ce3b953b23845902770a76070800726e10dc8e1001877180c8c0482d0664620b7e83a5e6708bc06a8002f403409816bf2ae87381bc38d630ee2f3a773b0d3792c0a2da6de1040415b7074190e21c235d374034005e1, 0xc60571ca95b4ca6f5c339316456c0034d688414dd00069f7fcd0000037877180e11c77d6fb9a0580db9bcaed20f80a29b45416e543a38136e3840001bc3b86b1834d688355b75f1c8c5ef011071c3995bcb8a3783840061d, 0x69cadafbb9d6fae9c0d83a83d785bd39e706768a9ba700179a8f60472aaed32b9083c002fbe1dc60a156038ecb58c71d872c5ee9c001d4c3edf4005f957406f0e8e1340e31cf2245117d0dd0e358056dbc9d456c001c661d, 0x3b68250638c73c6f91203e68a5d1b0347b6c292dbb52b74172de5bd2b4001a78c7256d9d452276f1838ba34a696170d0b8f698184ba000bba2901fb4c3425e5b7ba92e85d0001a069cad9d3b6d37579af4b5473ae9c001a0, 0x6f44105205cbd0685aab4b1881700037a208d73005f3148172f41a1682d2c62060000d3dbd22a4ca999ad8600b8185c3b9c0e21d5cbb863761700034f148d2dceb900e21d9c9b9c2ec1815e3b00c0002d75ddbb2d3cad35c, 0x6fa1db1861acbce89b92272eee4c0c8006a20f81f000bca0f81f00069e569bd03e68ad39121040c01706392b6aa685a65e807c001a78606f4411ae05c68ed0ca29a170cd54bc8c4696dbc39a66726e28389d973a17000060, 0xeb56039800a9f5658107500062c38be4ab2ad439800bba63c3880081111c30061001774a58600018740de3a07d864214d22eae0ef70ff2b98182e000022d801f000340ad9a73a71c6065b69ba20a98ef4e0b07ce75bd356, 0xb8e38a3b6c4198740dde9416df9bc876738a25bf9bb288d51c0e016965d9ae03a73cadafab6d03d9440412d06f78ec45f237e68f174663064f8b9463cc735c3ba34a4d1e0308d60aaecc32c8647d214f00739071cd530ac, 0x10378638732084ac001803701cc0002703a0ec1d80001a07b288080337d1bd646c3a06c1d07318e378821803700e80000d25a07b2880806f620df9a38c720c3b860a3441000589b10a8d50d6d18e00006819be9785bd646, 0x20b7edc0650418e10ba800bd2de5cea0c3b37e5c06492ea0007181b6a17a5bcb9d418766fce02c8586b20e0cc92d39c06119a250cba000c61868ec64fc9d7f1cee2fbd206cad000c3b9100dde92f0e772794b0000ec0f651, 0x2978c30d15a6b4d7cc7abb44c1ad76af01aae8b18e3b036d42f034e20f847059439a20e8005e9bee06cdd01f0e83540014b2b463f186657177a6f281b1aa1ac35800c60a172797531e000ba61dc3438cbdaef03e5d5a6b44, 0x6a17e80d8e10e817dd59db000e7576af075a7595d94b756e8b0d5fd44cd15a7107bccd71b6ac037c002f4df769a88dc3df1bf46e89580001a07b2880825a0def1d89b117c8df9a356c0e81d92b8cc60e319040ee184670cd, 0x7c97c01c3b178a2002dc560b6001a7838070002eddb03a0740005e3be46fc969a3c5d199a398327c5c8c5c63cc70211a58c8e6d28005b19d2d1c0039cc61868698186b2ad4005ddb5b7680c018001920ece30448000959be, 0x47a186428eeb1816cef34b3869b018bd21011ee3aaa40b6001a7831062000e29c3b1470c000602609b1a580003d944d19bf25a0201b8de0e718d1a0773a00341d12b37d62310df22b05cb31db2a4d1cc6b06026062e27ca4, 0x6fc969a38cd1ee3aaa40e6000dd00d0744acdf2ed6f2892f734e68a07b2880825a0def1d89b117c8df9a371f815332655de40db7b8d7399572a20956b87707e1968cdc1c03a93aadd0a30e86ce061a50de0e718c82077, 0xd4b34a776b600008c556a400008c4969800096ab954705d5c8003584acdf379448d2932b8ac858c105175694001bca24b137c896b966debbf1eb9c714ea728176c60dc11e8803875340c31d6cf62867b4a000046051c3, 0xc61869d4b803be2cb19396c2cdc11e2b96e851874355030d31ad8ee6c0bfcf95575720000f6510106fc96837bc668c9c1522d9986330de30118c3b80db1362310df2698b3662b1daaebfda96694eed80005d060ebfeb12ff, 0x6a20fc1f8005de419d43433425e708ba907e0fc0000d03d6232898025b7c8d19bf0100de318770c378c9c1522d9986330de208d39a2aed0b698cd651e3740e8959be6f2892f7589062181083d20e6d29a335e6b3877189b7, 0x208d3931d1e3740e8959be6f2891a2d89c7cd3177e4207eea1cb0256e0894836645ff8a2b1352cd2a8c1e3746c05186b0ee78a9b04e9c5a780f00034f13a274005dfa46d800034f0780f000106a483588300002314883000, 0xa12e9c005d060ec1c005b1ad0ec0006645ff589c82a303ae93280e86b2d540c3a70000460c3900001dec4d88a955351db1db14c70f7cb66f00000681eb11944c012dbe468cdf80806f18c3b861bc64e0a916ccc3198e80de, 0x156fe0250006a374041082000ae40f6510106fc96837bc668c9c1522d9986330de30118d1a10469cd157685b4c66b006d1e0744adbcdee37d626c462141877c1e6546f0e9eabd63760c7583d8aadac70f7aa44d92e169b36, 0xc3b90b0c9b768d859d4b803e2b5d363a70000340f588ca260096df23466fc040378c61dc30de3270548b66618cc3791a10469cd157685b4c66b28f1ba0744acdf379449625d3e30c3b83da3370694ed1d884a10d58a0b882, 0x68abb42da633580368f03a2566f9bca24bdc07b2880825a0def1d89b106fcd19382a45b0c06612091995c84a8f6a92c53a7419029a335e9a3875d4b80cb98c9cb3704901ccb2b4b0940032820ac7a5d70b40a0018c31d03e, 0x5db81531b96c3a83328a340ee020b913eb65626c462125a68d8e8924911ccb2930317292b6ab959b33f30cfa6f00e4efac480d1e59bb3958a0e4005dfad6b14005dcbbcb155c8006a22484900025a68c302108e6a900034e, 0x6bcd66688397539701c8004c78740683a256bb5bca0ca3d345c06326e06f91261675207ac46510104b41b9de3077c8d19bf8c61dc30a342085caf1d89c420e6c531c3de33dab0ee948ae566cfa6f077d624798941d41c800, 0x763985a50388f2cd9d3d8a63a632ba4cecc41e578a7f64cf36c1d3a1e69fc005d8bb83cc79800638241fa3a7001741662cc00007ac400dca268cdf92d0100dcef1838c68d1522ed4c66b28f03a2566f9bca24bdc83205346, 0x8e62acd3a47494519b441296d5d1ba0cf0aa1360c3b37e8d2981479072002a75755e70600012b5db8c31d6197526f9bca24c85858d661d68d846f703eca28d03b8083076cac4d88c437c8969a32ca4c0c5ca47c97c15cacc, 0x37cbb5bca2407238dce5b35280e40000d0744acdf2ed6f2892f734e68a4b40f6510100dec4d88c437c8df9a337416e8f26335812ad91de30718c82077468186930d65480e71863a07d8772160fc326dda338a6e08f5bc27f, 0x6b6bfc1280001b4789681eca20201bd89b11886f91bf3476c8ef18327c5ca319040ee8d11e061a4ca90680ee1571cc9818b96d292b6a3b572b366785b6f0add7cd594fe002d8d500b6001bcb5c20e1280034e68a0341d12b, 0xca202096837bc7626c45f237e68da2b4e072e1e8f5b54c6129123ad1c6bc177e4207e6b1d439604aeaf1861a6e08320522568cd7b17ba428c3a1aa8184fe4e0a916c301986319048cc1dc6f0611dc2ada58733be0f28e106, 0xc818157703f0018740db50078e77216360780030e81b6a0df43b3ad078002fa37ac8c5070e85c036e39065e96b98401c800074034959be3b6096fadf1072eb724224c8d85701025000bc0bde42c340e40000d0744acdf01e, 0x6976298e8927a4a50f007fa9b55e4266433958ab0b18528000df92d34719a3e47654aa50001bd4c6e3d3f8000720f31834569c54c719066fae1e8f2636f4e79b6a0c1d0d70830000720f3181536f28301fb7a71f47883000, 0xee8d030d265483b8558cf1ad1cec5130316c74494a47c95b55cacdcc333ea68383c101a0ab38528001a801b04a0340e39e0bede81d03903d9440412d06f78ec4d88be46fcd19382a45b0c06618c64103ba3c0c23b8558cf, 0x5e29f5913246958aa9d8f34fa00008c5c694002efdb100801000589b109192458a6040000683a04a0e5b881c754d400db9e0bee21bd61ac604b40f6510100dec4d88c437c8df9a31d05186135e5296c8ef18327c5ca31904, 0xee8d11e1c409a186932a419c35a093570aa34239965948ae566e61a10d313ea7d0018c012b7a3c007b289a337e4b40403730718d1a0772e44fac4d88c437c8b298b9494d1f256d572b3561b3699e012ac33748d0198ed73, 0xbedf9ae5fdc62eadc43aa3a83ff00b4d4fedc4ddb8f528dcdb90184fa4e0a916c301986319048cc1dc6f2a30c305c6701e00007b1900d0740941cb716058c0dda0a73c4b72880806f626c4621be46fcd1db23bc60e31904, 0x208e3db8a6401a000ed38f4526f5ce34e2f217dcc38d4c84100000d0740941c81e3ad9131838ecca0728f37d70e0780000d0740941c81eca202096837bc7626c45f237e68c1e630c34419a801cc8606dbd39ec6482906606, 0x1d33585b1afca70a23820f452000979a68e07700003a2110f0eb800bb75c8ee108001762b9108074000748c914a330548eb9aa094000ea3ae0780000d0740941c81ebd37dd4401b374d35bd39ec3a88c2fe30c34e35c727f, 0x590ae4b18a51923a5a52378c6a4d4b542694000748c914ab215c9639f4c911a2968c6d28000a51923a66bb2400083ca5473548003119dc8e109107a940000970d8a50ee83861a291ec5b2145b24fa000648a58c6a4cee025, 0x4a3a4648a56b788e1220f4ed192882a06b6002d82a0540002ed2764ec000748c914a5243ba6f8c74414b35b000078528c9c400970d9d71d29f54a424468a90b6152a1ea4e86b4a01877484a7384c9f4005d8ae442484800, 0x1d260224a349a93cd49c4a01877539acf94c75c0018354122e25000549090979a68e7124000a51938800f0e9c360953e80b6b6b216917282b18e79a964871993e800c401dd1bc6654188e321a641f0920a800bb8b4969000, 0x5263d8b64288ca6bd1480025e704d34648aa00096c524fb14c000c914b88074e51010d2a86ca006f1480027d3ae9f40014914a3271001ec36096121d701477484a7384c75c000c914a07b1014904b88f0dc2441f190eb963, 0x29464e2003c3a53ec568a528012ab98a728a879cc8a4002299528a60010721989314c0012d01a9f53e8004fb14f28c564fa0022b20e8ac0003b8c914a52631a2952602137a96a43158000c914b1541287741c30e31a29, 0x5a41de6a4f338069a5d4e9000520968e9193282869c099e0025c2c899c000a40c98a517137a76440c914b2a0a352e00012d29058a51c5c0006cce83248a40000f0c91d22953ee208a594405c556b7159ad800590b4a5d456, 0xc4b09939d3400176cf51ea00148ed45a967d4900056da4748c005acb56cf6918001d2296674b899eb4a2b07734d3ce5c000740078be03a835470005adae45f0be0002904b4a500925f2867e8001923a452e5101733a5c4cf, 0x17414ca990016c6a5d4b000b7569d04a78936a8000b635529e00014a3a464cd570f39169d3b0016c6724e40016bd2c2580004e0d7d3aa74000979a63831ae9d0006b609474cfda389f65c00c3d4698e09099d2078648a5, 0xc52e99baade98f410d5d6b00174138a710000313eb5b9d2324528779c2a4e71a5841c3a687ab9c4935692629a77541ccd684ef2c6909edaa85029d8000ef49291e2ac534f2a5a4d4e141290adeaa809eb400052ca6691d54, 0xaea9e54d00065aeb2c95a8001742d4b27adb6a1d63ac001742d55ab7596a4005234e21de920e914b3d2b4270ad6e996a58000156ee956b001742b456800173ee8d680016c67a4f40001de92523c53542b5d680635400062a, 0x600016d068a794ec0034f0d01a00035b04a3a67ed1c4fb2e0060a5382324d34d559e7aa92523c558a674ba003c1dd074e15278929d50f9c6ae52c53b076122aa3b5a429c6a85805a752eb4270ad604c0b5a8b52b514d3a9, 0x49d410180004e09dea58af000d6c128e99fb4713ecb80193a4649a614a7069a0779c2a4e71a5841d43c7b2b9a758914d4d559e7aa92629740078bd0c502c122aa0e776b4866bb580601a29dd3c98f410361353eef160d0af, 0x60e1e7a56852e11eb5d2176a0cd3806974c0c0003510d21a4003510660cc0034f08e11c0035b04a3a67ed1c4fb2e0064e9192698529c1a681de70a939c69610750f5738926aacfa498a8180afa435501381d034dadb02db, 0x280d80fbadb98f5400027d6b73a549a0e1923a4bd297026059bad54bf239ce9d21037871bca71c3aa2dd3630ca02c9c25110016c688a970009f5adce9a68838648e914a698e08779c2a4e87ab9c493565c5249fa095d001e, 0xc558a674ba003c324529c134c7aa6aacfa681dd0729a9c2a4f1250f9c6ae52c030aa16002455476b35e9da50a080c00002703a069b5b6049cb6e825800009f5adce941c32474a93a1eae715629a222be2e521aa809c0e83b, 0x2d949291cfd04a9c53c8272f4d813806da96ee434279000d443686d0009f5adce9527490128e99fb473156297400786484876a1a2a5d68ad76a2d486909ac0f1351daeabb53cba94f2001ad8251d33f68e27d97003292523, 0xbb67f4fe800b5b5c8be97d0009f5adce91923a452a934f32815cd0f9ac8653c8004fad6e74a930612e074cfd04a3250750f2d8ae47b4ba4f3486aa02703ad8036bb90d01a6a5d6bad09e40027d6b73a5498c91d283a878f6, 0x66ed4e8800bbf55a9a000bbf3f27e0004fad6e748e99448669252314b3ea60a503a43165a1d13a2002d8ddf9692d0002d359352d648001d22941381d034dad4d2389f4b28005d04708e0005d0594a68005dbb5e6c8d9000, 0x97b1a50cacf9acb2964cfa4707468853b5594b249a152a1374e880003c3a452d349f81a6f83c0a76001ad8251d33f68e00c2fae8234d234fb3a55cca24322967d2385949cf1562903cabe964932585426e9d14fd3f29a5f0, 0x566a0c005da5069e40027d6b73a4648e9a1f288e62150009f5adce91923a452a793a21dd074d457343e511cc3a20013c8306b609474cfda389f65c00c2fa42692523c558a674ba003c32452ca0848ae539c263fa73cd94a2, 0x5620cc34bab6b57af132ef3b0eb558800b1b64196bacb24eb00062ac529f096628926ab1650001923a54bb75026058e9df957439dbcb4803787145b53c3b785a6e30040db9598c80e8d75c220b52e002e734d20aacc005b0, 0x5728550ca0e4f335a132935066ca34ab104e0ec7336b5348e27d2b10009f4180e96b73a4648a542a8666b1cc97a0967ed1c970031418d6526079074244f2548e897d2138ab14ba052eb2a2d52c558353145345560e1d63b9, 0x6b73a558ccf41c8547b16c97148ce88e914a3243bcd4a22a4c12cfda38030184ba59f8a81381d6c01b56dbb90d35aeb454b0630a2571fd3eb31db0000bbf2ba570006b609474cfda389f65c00c2fa42691ce9740078648a5, 0x3ca003152caa58ab314534070135dca3f0016bd1f9e1000700d212f38269a339d100176eef1e115e00012a7d6b73a4648e914b2e291d2406074558ccf0ee83a6a2155274447b360aa948457a708513d0d7a219cc0c00027d, 0x5728550ccd65071a4f0ce11ac9e507152a4948c579d197b8a91fa97593304f2b600aaab1dcd2c09b3093f4ae47e0025c55b0d213413cc200012c188687332e00034f09612c00534562136f83d56c0002efcc2562002e81e5, 0x6b73a5d001e1923a4528259fb470181a43802bce8cd45733390acbda460310c97d9aca0e349e19c28fc1381d5357c260bb53cb3094bcae0600003484d04ea5c000a51920c0e01a46b609474cfda393526700c2fae813ece9, 0x176d6c000de3a10d1648000ba520d79cc8caa5c005c31ee8fc000304fa4b8a4dc383e8540027d14a3a464b5b9d20c00421599e1dd0726f9a8a4d4b5210600032880842a854000e914aae5644528b9305101af9f48540027d, 0x3d533c000eb012324dfe2b8104ba1641f38269a6700a59e9aa8a4cf0006026740d1ad338001808d70345b4ce0016b6ed93c278000a512f9492b800183301495ada933bcd800018325c526e1c1f1ee6014bd251acb2608466, 0xbb17707d8fb00176cf61ec0004b8e8d50000856e1949c4002b28a6a8ab3a716c2ca220000598301458c660a91d6446574268c86c8e793c99f1bd4b4e900002ae18c92924b8dfc1f4d4a42e000674058e67d141f0b06134ba, 0x1022675b6000588a412d83f280755ae0005243b92fc375420416229160005a0ea756b0005ac38269a33a93a7528a108f6a74002160cc1523ae33e6b974a4e10ab99b86bed60003d89beab58000052096c5c8443eeab000, 0xbb022db455b6e01add000014b3c0300600002ae18c92924b8dfc1f4d5700031631f0b06134ba3d4018005c000c028b194925d6dc530cac2673d484a64d49ce8d5b70017000300a2c6524970f78c86fe1641f3d49aa535b7, 0xb44ceed1000b4f68ed333aa220011fa15b865249736001594688a6a8aa90f16a37bb3386160cc6c00014b1c029258cc1e2d8cd745218eb1992ba325d90007006542cb9f744005bc34d73c005ba3836f00012fc376b20fdae, 0x148e925c5b35446d130767d5ead5599656cf59659c6755ed81d4ba94c5ac32f66218a2c2b0f5e2c40005510b75857eb0f00149291daab32cf58b59c61ece99e5a6b34c4183d4a5eccc6acaf6000bdaaeafa5ec00288da4, 0x1523ac664ae8c8d80003a0679544005c325d0b3119c134d3399e0006200319533a001702dfb2a00148e925c5621446d133b663666d2d9caa55e594b2aaf8c12a585b61cc5ec3b136315dd86d4aae8bc588000674cf2d2b31, 0x16fe6c5120ef78c002b99b94590cdbf0016661642437f692d30004d8a5ed1a0eb48002544281ed68c0027d84166400408152332325870005202edc3b0b618000a619518ec280025c524b1a1547ed8005b3a0109ab16d51, 0xc009b3040001982a475915cd71c20818ac000032880800e864d7a96bcc9aafdc66bfd985725ff001771722e40004f8b94aaa3273eff000ca22d8040bb3677cefd8004326be14df30000c13ea2017708af4000440562335e6, 0x3b982305e0e2706bf006000001dc619dc41d8030840881a42f0000001262a3b8bb8203d885ca88582bf0800041c526180f6217833070000ba52329c708102a706000186770dfdf2c4f18c0498a526a593648bc16000758c3, 0x84052a0410b8610349c61e000330548eb22b9ae27e100006fcd1837c205243bc6306e0001be21be46fcd1e22c2118e7098019988e24c0d16d8400061bbe468d1a60bc4f1ccc06100008d11b94a01262936477c16000a485d, 0xc3e00013d019025ad6dc8c2d6002efc8c9180015f5019886ab08000bb76bcd51aa001772b92be57c0022a9c01954941be085298000014941c9bf00037c2187b0fc4c25e42e0403700052a0410bc3f87c0010d4ed13f0f800, 0x7a0f149491d3f04fdfa37c07c832f4b7f1ca002ee93f27e001f6cc40c46780057b128f8efc87e1392344e00069e2504a000bba678ca800bba654b58000ee524bd0272d787c6b81a0e4e732abad1cae915d0e5001231b5a4e, 0x537855cf08d0015aeb454bb12628c5d247c6001a8dd005c0b80005d0ef3cf0862ac52524a4463a4948c72848532f5dd8c8b2d662e40d3cab752d26bacb516a67233d606656bdd75139121a85f91421f846c8d8166799b119, 0x11a634c5da8b530a6a5995606461ab57523223400148762f5f156290bb18e9216b3164fe40d3cab752d26bacb516a67233d606656bdd75139121a85f91421f846b6d91b02c82b36232f40948c823a0f9ac3f48017a6fa20c]
private def sub_c_0_2 : List Nat := [0xb88270005c0138270005beb84270005ff3808d05b6006749a8469492c6603169646792b8548cc8c8234005ff4698019d258a4948c5b1af4331571562938032861e0c8505b15c8a91d6332384a430e3940e82e4e355245be3, 0x5da1ac09800bd2d51ce8c8000d630e01302d7e4e9b79516d4c3a5e13757e809800be2505bd0740005e9bab99026058e9df957439dbcb4803787145b53c3ae79a6e30040db9598c80e8d75c220b040000d95ef1ca002e009c, 0xb2b6522ae2ac52700650a91d6330889158e1354c518758319a459b332439615481836774e7a4d49c2ba8caba868b20471a9a2d310b6adb728d20000c54e20595d00056c39c100134e20001d81356c3200de1dc5f86913019, 0x49d6f82462949aae84719238032a8b16d728b6e621a98522b9db0350a5456e10006a21482900069e0d41a800076399b5dbe001762d80db1b6000d192d37f19a31a9691a000651c0848f40005ff11a02805a6abb230d4b5e6, 0x69cd3721a23c4a001a85e920d8900060025676d78642c3e0001ce1d07806ef4e00000568a595a0004e49c594b940000494a4d96504716dca7724005c8b93720005b1b95724005b1b937200034f11622c005b1b917100062a, 0xc8d8940002070f479d68e3c3f8c30d625cbceacbbaee5dedc8126250008295b03973cde8125ec1d0d15a85fd036d35bf05f4fe88dc6b9871e99012000bb76c012024000eb471b870418c30d65e756bb977b8270c0e7121b7, 0xc5c0001062556d8bb0e94b036066f4df473a5e1bd5e10ed8ed0620bc4cd71c0b46024048005d8bb804809000738a170ce3b00008312ab6c6186942e5e44d7f00caf0c5c00010387a3d8972263071c4aced9be3b212b01345, 0x28000ed36e36e6f5cae59000405c0e5041650c0fb5d0378f32a000164bbb20641416d188081b6a17932e36968a076f8e462978dc808005dd9005901b6badeb2e5e4ca17a71ee410018c1c183e0b97b9bd6400007601d9d6, 0x83c0000a2ee202e3b1b63b2020031863ac3205000020c4aad8092bbc89869130190d6bc00a60d83c048002f0c3489b1862e040051bbb821ab965aecd109450d603720280017862e0419532cb5d7000506acd1b9c50f1ee3c, 0x498bcbbb72372000102b6076568a59437058c30d18fa3d9515d9430000ec0902056c568a586b704d6b182f0202e55c0b9337250c000b20377a5a82ee02840706df4a3d955a2abbc898470d41e286d1880800206311c6819, 0x5778bb2a38228000010140727869c19b93b64adc3d1e75a5ed782ef68ae06053950000832261f75ae4c000202818c1c1e44c3ee0c0002070f479bd1b9c60170dc800040e1e8f37a280e3905badc49801c08e35dc06f0d382, 0xbf4bb6f8e65c4b8f70e10251640800630c399b4815f93744080012b56d8f400644c60bb732df1bf4d15a75eec34aec3583d1c040b128003ad8bb2263072a0001d8e66e8e0c001432806e40002070f478a01b9706e4f0d395, 0xc6207dbf0b2416e1915800c5d9954428bc3839dcfa276f9968738006b189462e54036d42da814bc85e9cfa897439130d61844ce315ee5a0005eb17e3173f950000161cf894005b4b7098c60a2772d782fea27001913185ee, 0x252d272320ccbede73000057791081040c60d69afb8e4579687fe0d07b824000125779131861a204e3915a260819941ebae510e31a7609080001aa0ffcb6df40d8160819602000071d8b95e9d971839daa1d4036d3515b7f, 0xcd805144a0a6f6dec00625cd8e7cbd626ca4e79bd606cbf8c30d650c5c833353841659b00017ac4d8955de2f3aae85a36521c4e79b48e4cd80006297ac12df1d0814cb58670d15fcbd98334000bced631a81b6a16d6fab56, 0x2041ad5b63dcdcde4baa0ccab85b20e410006e6f703e5db7c6f201d076e0ceb66e257818bab80cab9bc00395cd082af75fa5db7c5af34e68a6b13326371f9b80037bc600fb005eecd00033437bc74e871737b00179dac5e4, 0x18771839e6f48330320bbeee105902770a09268800190e740da882577df0e83973cde8dd630c34768cd05fbf8668005e43737c6fd5ee5dad141f66f2041af20ab6c7aea7373792ea8332acd18146e4001b9bdc0f976de4, 0x6355717cafaaa6c20005b1ab9570005dfae35c4005d0618c300032cb216459732c0000e66881bc499baf4e30ccb34400641c480f32fe6e0019101d9d6c82000cd61dc613471ea2b9a20015d83b3ad8f4004d1038a20834d1, 0x680cb184574af4c6b3732d64164acbd966c59bd7ed73622c20005d05fabf4002fd6455e57e800ba0bf737800b29702c8591aead897db36a95662b2af95f4c8aaad5e63b9b8005dfabd57800340618c2183d6dae2c9ebab16, 0x67ccfc005dfae157c00594b80d02c8591aead89972fb66d5d2a5598cdcc898db3f0eb5857cb3f00170314d9465ac82c9597ab1659b166fae6cb2ba54d5e6d000031e63ac6aaddd25f55a2a532c00177eafb1a00170314d94, 0xad967aceaf5ad80019fb07ae0001845c0c54cfeba54d656cbaafd905e6cfc00308b818a6ca33fb20c82cbd64b2ccb337d7367e002e062a67ed899f80067ec7d845c0c536519b320ab36459757a6295ed7dd4a5f4be6afd6f, 0xb291571562938032861b48810f421600931461ceec4691b22c7c0db1742ecd9992a332056424d49caeadf0487aef02e104dad75a2a5dc411612ee44e0b97726e65ca3526e663cd15bab7eb6d90ae0ca6b62df0016c6e6d6e, 0xb293800013429e5a653c8e0016b6ee1692d2002d6dda29e53c005adbb64d09a000bbf2396f800bfe2340500b4d4a5aecadf0ee8dda4466152330c546411a000531a481188da4000bfe2340500b4d57644e5c6b8ea5af3595, 0xc7f708005c2bd37d26939e0e98dca5dd20005e80edf4749708005f5b23912e103b1cd64400648c88dcee10000378c30d62ec30689c6341be240c105f47000771e2bbb22000105e9c6005320cd22f18deb700091d8a4c926c, 0x17e40b06bc7993f24000033786fa63c0016d2dadb8b840000db50bc0506c8dc2c6186b0c38cbe25edd6e4ebf3644005c2c32e703b5d2c3e1aee100056c0edce86b51178435800c38e8712dd200170ae90200e97c70915c, 0x8840000db50bc1645a7611c618680a9a168c3122163971040dcf0e76a80820f51e83c0001e8e71ce000d0b7402ad42e15e0c9193b1239e2b80830e1776a910945c42000d38621a1206e21bb0e22bae7071af06ac6b082e4e, 0x7038e50564e0000ec10143024e095b0196b4d7efa014c72e3b1c800c7638d770d76ace0494a0bc058e4000200377a5a85e08840755de48726eb71241e5e0392053468840000db50bc0082f4e5068c391cf41e74852e69637, 0x2566fb398001c65ddb9672000174d1c20ce2000b2809b119c00014a0c162337000040e1e8f14073c76c95de00946f8db224c28eb5c1aefc3eeae0f62fc9c0001001badd93b06df4a3ce1c1ddf9032aec1ee4f07a00221140, 0xba07a4f4800b104c328808b877cac290b21aef421c3086572a0813e3190e73b000c60081c3d1e28004b17babce6af73a3ad6bada6f00e341282f18b506fcd3511e75000500102bd1d0eb6e72efc499d00061ac619c942b8e, 0x4126d8d115d5e0e01cb0a307f9db3b9bfc43091e014905b9e04484987a16e05a4805477dfd6790001dca4c63cf000318599858ef4f482a8b2f2c168890b79dc00351ba02244480069e0b416800022f2de58000231662c800, 0x64998c7b0bb52f0a73e8000619ef3e0003487033d67b0003a46485d29118e6a163cf40030d630ce19381066e013620a0130b3252338b87a3d6273a82703a398eb657164b63280e325585dd585fbc03907464abcad71aae24, 0xba522799630cef443380048719a6b972cfe0009812fb104c00061d01362328d892601a47767903c0c33e14884883b3f6790001dc648a529318c74a2952602137a96cfa3ecb94669166ccb61389ad0a45b67e00032629518, 0x1d443472cda8d25bf40800b5b770b796f0000c0a467c03c324748a5c3b8681d8e603f95ceb63004e4ab0bb6b8481df3c5a4015944059094d462937a965bf19b3f8be36a98033cf38540a9641dd987a00003510ce19c005d0, 0xb11664a46710bf8770d630b4d884f4e20d0883a2c99086562821a91120c71f4e850005202e8c937f94536008b462bcd7c2cc703a88590d8204fb410073e7a0f420009753115f68300176cf99f300170c53681521a08000ca, 0x11e002e810e21c000a45c30bb616f90ea194298049e386042c0500b30ea41351e48d3a08f0a6fbbd45160e85000298754f3bbc002eddde3c8790005d03c678c00130b325233885fbc0392c4589d0b9d849090b159d800651, 0x1942982e94835e73057d268cb2e9482c19b5a30001e1521a2b458009b51a4b7e8a001a1c3be88a52b3744800a252b8e068800136276acdd0e002e1948b0b7c8750a686410de888998ba16b153421c79447bbfd0c001a888f, 0xd0c000530ca1d570c549a6be407907c20b0da2c0514806fa318832ad18000549a6be407907c2029029b46037019a300010b34da309c152851a30001e134c42c750ca14c174a440d013a321842837e83a31ca425da30000ea, 0xc5fa02cc948ce38770d03b1cc07f2b9d6c6009c956176d63aae1df2b0ba19de82a0890c80100458977a5d248d0b4d343000bbf6c4010020003a865599ce38770d62f0763980fe573ad8c01392ac2e57743190099a268968c, 0xd1fa3c001c03d33bf47800cdd6670ee1a6aa5773b990d1d885dec320559dc0043d78022747000cdd664a4671bd2d730ee30cee6ff10c24d1b699e067805a02c4484952c6282dc0b8cc0a8efa437f59dc001492c729346800, 0x859080e005d2919e345e940009b348692d1083ad1db215f0b349800d244b4a4420d240020469125da4800408848527488001920c33d5a47a1a40001e9380690db0679b013a811e6a94bc6bf68f4a86af154a757d5f8001a4, 0xb2a22737bb1aaa0a946800261664a4671c5e0ec7336b3ac09f0ee303484b8e0621c410c821bd11137c2b9a6851b5fb45e94014ce9360af314a8121c30d2aa34000b61ad1b74a80041e2a4d369301690c05692d10628a4c8d, 0x1d0d70db396c600fcbae171c8d54aea09ca1a0338d992919db4367751a64026092ad6f8eb454b12157a72e20afca4924b1a492000d21c0d0f5f80067185909346da637e77c3b80b9cb23521ce50004c2cc94851ba36d343d, 0x7c7a36b454b12157b3bbb10885b81530f0b75494c2df530002f8049d114083be7700058a7ee76000a3454ce50003a8650a61d63326c28d0004c317827076399b5e1d03f95c71d1e25451b376793ad8682fde0c95891785e9, 0xcec0946654caab56b37d62b2a462a926ccd798a0818bd2c002d8d5aab40029a56b2dd5a01505baab9bcb700008810eaed5d000226f84c5d0c001862cd98ba0000676c3b868aee2f04e0ec73657254758c8092d135fa9a56b, 0x1cc07f2b9d6c6009c956176d7a3740686763574b76960549f74bc1fd35701a062ab201e12a32e8045b80069841ca4e8ee9a0009f41851ad3083b4ce98000358e6421d320028d51d41da6000077d2fa5c000a634907f4b800, 0xc435fa6c31fbe0ec42182ac412c118d5d0019d812ce51998bc1383b1cd8740fe572545b8d212e3818866c5f07635771005da35a60059e44de4561116e00033054a8d83e690e0467a3452a8d000cec096728ccc3b86b1783b, 0x19d812ce51984c317827076399b5e6ecf38740fe573ad89178396c600fd04e50c344ab0ba982dc2429e54bab557746e8676210c1527d83fa6936dc00156565662a22261d003b7b2c1f17ea980018bc1d9d604e690971c0, 0xcc6d480067604b3946661dc6007f2861ac5e0ec736573ac09c956172dda5aaee8dd01a19d8b520545b8000259cba35d88cc1c69f74bca183effd8fbef960b12a530b8161134d00b67e9bc8ab526a4002a6555d2d9be9a696, 0x58262964296d39198e7a20a33a58000ca38109b4e000b7ea4f4d8002901772880857357549a6c52d19a73297cc28674b0002901766a8ccca2022aeac852d35e6b800440b21a923757258e31a9352d1968c219aba000d9a20, 0xa20031783b3ac09ebf0e66d7877183ff59b3cf0819ec538a8d69f93f73c1fed900a214400077479292171bf9afa5a6b8002901774b12fca20215cd5d526b214b4669cc5610cd18d2c000a405d849a586669b01402d35111, 0x366e263307c46110e379cf0a2002d7d724608c0000304fb3c0a49c0194028059114df0b0979ec81155b4b0001947020fcf0001875860897ff35c0062f076758138ccafc09672930cdc399b585d05535c28889be016f4402d, 0x2dc64344d7ed1a145d8889be01273be888160b6a585b63910c2ebfa5f277df48510009f650cb0588a46904430004c33762f076758138ccafda373b0259ca39828a7dd2f07e6bc2e087a680500bd2c61cc526f22aa5a112df, 0x766f944156223021a083bf27d10c000a51d23266aa98001626c4090125628b7000c5e0ec7361d03f95c71827254519b585fbc16309866ecf275b0d64ac48bc1cb630bd23a1ae03f2eb85c723552ba827280cc9ca0973b298, 0xbe0ab4e990b14c734f3e9523883433e5d3a000a405dbe588746e86762f45a5077949a78001480ba9b0740e3c60fe97cc4337f7cb109dfa403a5a54f39481df4e800d1a5202ec0b762126f8678949480003e91a0a6335d7e, 0x6953ce52077a400030e85d7f45234fc43348b1033e9f0005202ee9ea99a7d1e08925cf474f000290175e93e5cdd7c044ca40b60b74f80029017717e1dc340ec7302703f95c9564a2dd94404589b10390718e86aa75b18617, 0xd404bb101e60891c750800b138c34fbffbe00b6526a0000829862cd98b3cd8ee10c55608fdae2989a7c0023cb17530c669e00062cc6662318000a405dcdc9b2f48e86b838f0ee1ac61a78c83fad3e6fef96213be012902c4, 0xb1075b122f072d8c0bade91d0d71048e41c6d570b85d291a769069ed42642c554c619a8ab1552cc4c5ab78443bd23149d200005202ee5101118f3d180306d6cef1de00017444e6f7ecffc1531daaba880016e1c78766b85b, 0x609f74bd4d63ba8662cba1138431558165c9504cc02d420001827dca20207534c41c9bf4ce9dd3da84000de3a108b4f000ca20215cac8a31a740062fc3b8681d8e604e07f2b92a0bf7832516e260daf37679ca29b004589, 0xc358bc1d8e603f95ceb63004e4ab0b95dca038ca336bd46640c64d7d490b8f4d7ea9aaa1624b0318000b10e921a42e086a40009f650830ca2022c4d88c3b8c00fe50b15532aab1c6199be58562588462a96a187279351800, 0xd3fa84288004fb284b1030d2f8bf0ee1a0763981381fcae4ab2516eca2022c48e328cdaec6630886be548a31a9b8834fc430009f6509624d817f1783b3ac09e584431a010ebf69a95710c0027d9420c34be514d8022c461d, 0xf0951974023180031783b1cd8740fe573ad8681392a0bf783256245e17a47435c36ce5b1803f2eb85c720e36aa57504d1eca0519b5e6ecf24c124d8c0a3622c496ea409f418697942588c64433216298e4b05f2a4518e20, 0xbbf225a00000609f67869742a0b424d4b8fec71248004fb2841862f07639b0e81fcae09f18680d0d536ba3bc5e2afc21ccad347f2e05903f80001827dd2f8bc1d8e6c3a07f2bb6b04ec798fe80d0cef021e9ab80d0315590, 0x9120005b1af84310c0014825a1dc531a483e7f0000304fba5d0ae2f07639b0e81fcae75b0d02725592b122f072d8c2f48e86b80ff280e328cdae104a1b1858a38231960342338ca3813c0c61fc492f55de092086d00c6000, 0x9b86bf3c80029594e8b1cccf2000fe3a02904b4b14673813c244d800174e9075200009f7288309e083a218084dea5949c892d83da278fb17728e3693e9120013ee510613c1074430109bd4b2939454609c0fb2e508a369b3, 0x167b08aea6d4e000a48774df1c21105dd4c000978eb1982a7359490ee83b3c9dc5725b02eea38426bf528001523334d46b527a8c000cc1d62a66c07714c6928914a8e6174d1c1fd34001070772939af3cc708ce17549c21, 0x9221ef82f072d1c118d4f7be1d586843ab1536ba53f57ebce80d83459aa0005afae48b116000b634fe9f8000609f74ba158ce32a90470463566a7a9c8fe7be9e54b5f8a70000304fba5d0a8d08ce32a78249a40f54b76a5, 0xb12020b71f27ab7c354162d534cf550002c452096a0e4dfa6621d56d3c4f8d9c6d2d84e2516a90000f717e1dc340ec7302703f95c951406d79382fde0c94081c39d6c485ec518511c77a47435c36c0c13ee9742b1fcb73d5, 0x8ff1382497f8cfaa1546ac0000462744e00069cd3588d560001003dc5e0ec7336bc9ce1e8f1400bf7830ee1a04e07f2b92ac957a47435c4126d8eb6242f628c2898c0609f74ba155e0e5b181751c651ac66a7538704e2e51, 0x413478c66aad57ab0e0d50b7519c6518c0000f71783b280e1c100e66d793a8f05fbc18770d02703f95c9564abd23a1ae20936c75b1217b146144c66abd540c13ee9742b8c178175c2e39071b552bb622c496e3de7c9ead8a, 0x1d708355eaa3180001827dd2e854e08ebaa16ea338cad540010a830ca36256c0ee89c5fe0410b81b130a944e0000c13ee9742a0801ee2f076501c38e66d793813e1d03f95c9561a3ac17ef064ac485ec51851bd23a1ae1b6, 0x81113b5497f3d2d3355000d536ba270000609f74ba15bd23a1ae1c1aa0a7233ea71956e94e0000609f41003dc5e0eca03871ccdaf27027c3a07f2b92ac347582fde0c95890bd8a30a38c30b8e41c63a1aa95da3c518c644e, 0x1c838daa95da3c51b55a9cb11946c48082dc7bcf93d5b151fc24c67551aa8776a889daa4bf9e9d5ad314e000ca20201827dd5442f56c4e81b728a9421d540032890b0102bf566ad0000c13e90d3c90d356000ca20210a830, 0xd512eb436a1c20c77155823f6bc55fcc89900010530c59b3165d31dc218aac11fb5c5313540000609f74ba150400f71783b280e1c7336bc9c09f0e81fcae4ab0d1d60bf783256242f628c28af0bd23a1ae1b672d8c0bae17, 0x9403ab58800bb8b656c8000609f74bd01d5f8a6c2253d600001827d9e1a5d0ad0145885b57d13519abc005b0ae4a3146000c416160feaf0016beed21642c003288083c82bf10a0e4df2c757000be0226c48304fba5f0ee30, 0x18bc13a150609f74be1dc340ec7312ac945b9eadf0b13944720e31d0d542fb6b3ad8c0e01e9d5d19da60d02febe5f4843a1bac3596b157ec7715581b08951594ef9de00328eb1c55609716b20000c13ead957d2f457c1f, 0x8042cf5a000c558a44c099b202600034f130260000625c43d5426b30016c6a0d4100033054c679de0001827dd2e8570ee1ac5e0ec7301fcae75b1802725585c2fde01c838c743552bb929b5d892ddaa9ea8ee991ab677cc8, 0xc619430d05fbc192af48e86b8824eb6242f628d7817507e6d9cb0515393234bcef9e0702728cc1d66330b832063a03433bc087504b14cab8184359ab9994000660a91d79e759800c3b8c3156b3131ad1971fb99532800284, 0x7001827dd2e8570ee3003f47b280e37aa226f8249d0d2e98e962c211c314e2a462fa6a08621ea8b57140545a001169ab8808b4004c4a026aea08000609f50a83dc5e0eca03871ccdaf2761d03f95c71820a3c09c95146, 0xa940b57100007b8bc1d94070e399b5e4ec3a07f2b8e30414781392a28d8c32861a0bf783255e91d0d71049d6c485ec51af02ea0fcdb3960a2a72640304fba5d0a8e41d633272cef381329eaa2dbe09258d4ba522589a022d, 0xc2e391aa95d1137c1710ca8cf016203bd27210f0f162b5d4fc168430017caca59521820a183b92724e4004c2065316200000609f74ba1580a02805a9d4ec79340c050000c13e8af2170c20280042a0c13ec088585fcf4b4c, 0x4fba5d0a8ca1d519e0284e8812ea3f9625f787acb595cdeb880022d07b8bc1d94070e399b5e4ec3a07f2b8e30414781392a28d8c32861a0bf783255e91d0d71049d6c485ec51af02ea0fcdb3960a2a726418c0609f74ba15, 0xc347582fde0c95890bd8a30a2bc2f48e86b86d9cb63007e5d70b8e41c6d54aea09a3d940a34c845a10dea831a7952eb456b0d2b8a0442c2ff014f49e269802e2020e086000b114825b086510f6880000f2276aad01400030, 0x4226300002007b8bc1d94070e399b5e4e04f8740fe57255868eb05fbc192b1217b146147182f02eb85c720e31d0d54aed1e28c63021d8c41faa8218005386301827dd2e8541003dc5e0eca03871ccdaf27027c3a07f2b92a, 0x38354233dba1944e4000304fba5d0a93945af5419031ab44e4000304fba5d0a8890b60b443cf08ff19ce2a2d0000c13ee9742b0c8193d577a226f805b05a21e78553089434b140827242e1840db944e4000304fbaae10432, 0x42af54b70eb199396779c09e10b94e26c52683a35c435c40018661db29702cae29c5426337eb4b2ccb9905905380001827dd2e85516bd52dc706a84e583f4835280b3d84575318c0000c13ee9742a6d8c61398408b5ea96e, 0xab410c000304fba5d0a8e31137c2a605b0655a016887ad73c23fd531dcc7633cef553acb58162a1a111493e95240001827dd2e85471ae21137c2a605bad00b443d6b9e11fc7731d8cf3bd54ca1d6458b582e20000c13ee97, 0x23154a08434cc44fcc600014d70e381390000801ee2f076501c38e66d793813e1d03f95c9561a3ac17ef064ac485ec518515e17a47435c36ce5b1803f4123928f650c2e38ca327d0608574b843273630c62e2524f5419031, 0x30762e1b0001d20967be512d8b88005d04688d714597b30cd954800290176381633183a412cf3b123b8c60002901763818c37ea486665101077a92a93318000d19bf8c8a480047025c4e61729c3011ccd78b686d9beb1534, 0x198343288085451c0ef180306a4d4b48b5c400232568ad6c7554a3b46f1cea7dca2d85497d661aaf198ce2a2ac2a88001480bb782c613931869154a3c8e75302dd684775ac770925c50b9490cc1a10d9f118c00194404180, 0xb259bdb1573990000649bf77cef8002927a44e63812e2c6ef26c049a042429e54b102605f03d34b8970005dd3026040034f1022040062f076399b585fbc1630a405d1c809f0ee1a318226a605bad021eb5d53124f4822464, 0xc600fcbd8e41c6d568f650c2e519b5d8c272b88153d22dc094758cc52519148a5c0ee69154a3c7791cef85ca7d752c18890a254dc24a5c000826b4087ad624b435773df4f040bbe7d79ae643eb00170314d9466cc86cbd96, 0x10e8eeb5d53a9ec757d54daaf990ce562ac2c6026000348299715ba8c8325f58000ee69148e230ba522321bf1930b1710004fa0c34ba910005202e851c5e0ec7361d03f95ceb61a04e4a82fde0c95891785e91d0d70db396, 0xbc03930e81fcae38c1392a1d0d570d64a3ad8c30bc73b94133288082dd0d8b615246ef49dac08cc20aaf80e91935302dcbc8c8aa039aa20980031783b1ccdad549480bb1ccd20a6c3b869f59c187a131543c07a40a82dd68, 0x112a7107c53d230933f0730000ec7336b42292348c24b123a464949452d0005aa0cfe1cc0005fbc03930ee1ac5e0ec7301fcae75b1802725585db587714c6911e04cd570921ea110980031783b1ccdad549a414c5202e85f, 0x306a5a45aa800052497148859034c000aca29ab16aa2000a70528c9061190a429c0010b2d71a337f1914e000291aac3981ebe48ee1840db941cc0010c2176551d8002901cc9767c8101cc001480ba0ec7336b0e7a3a1e96e, 0x7700c6124cab780f40018016d1ce9b8002901763812e272aa26540d301946de2a80005202e8c9cf515728808300a4cc1a96917328001480bb1c0b194925c4e54e4245443a464e7a9e7309e93c00542265e1d7ca2020c0293, 0x7e0001003dc3b8bc0fe30c3409c1d8e63acdaf2b94070f9387192aa3c17ca3617ca1783250e41d17a71235c2f6bc0db0a307ee58288430ba5212e04c0e64e63812e292aa29bd94b81946cae29c542605c120892604c954b, 0x7a0fc0db50bd35bb1e843098049a760d8845031c943bf2829cf37a73ad1b230e40ecda71d83d0000f41f81badc082f484c5df892fc81973b8603b61a098002b702075ae70a9df9c9813000027076bb9d68430018bc59027, 0xeceb0e604e6e41ce24c0028f0d12ac9450c00655c80e28a99bb6e228c0003d280eac28b5a72aeb421c870e600010387a3c0f5d581d028e4f3984c73ce3b3ae240361440003d756080ed92b5df780253ad44813000020, 0xce3a489caa80009710a88d526029355d94b80014b5e68ab8ab148cab0e5280498a8cc8dc5d9b3bd023549d9552a0eedf0e65be9452e00a30e39640a5c0000ec735be03a5ea7012c8202e1ad0732a129c9a9b92860e5aba5c, 0xba31080500bb24856339c153aa815468a4e69d9184f359eb4a8cd92000175ae4d499f648000ea2c6d701862bba310a3380b382aa216405a7e0005b21935f085dc4420005202e93981b020c03b8000174a44706b8002cc948, 0x240eceb3ab086048005df8a3144003d525d70d0abc0b9f32a650002c47040500b53a9cd5027680b2ea2b2cfa336480027dba2856339c1c3d8ae3800a460a774553f0009f6e8a158cf4fe215920145894ec70d148c221000, 0x42b19ce0aa8a7f648b14422faa7539c694606ca79cc259f32a8a02e41daa620523a48c409c0af654f669d629c5420885e288a22040910ea961b227ad39f49dc21a5057410c0017a42a9f63f1509b331c9a9cb96810c0003d, 0xa6e02939c4208600313e2d2931080027d42b746339c155110a9f9620863aa1640501748e922b915f28a5e952984f6665082be18a158881070796a5820982b4c21800a7e9f6e8a158ce70554592086cea274050860013edd1, 0xcf99e8a435c8ab190a49633aef425d4c29941201d8e6544a4e21180918ee4410430005202e93916c35a9bad2811108000e91922966b4652d8b480000a016a7539acf52c9d9695195440002185d290d709c92eb9eaa15142c, 0x59f45229000522174138e66d6b511c4fa544001a78540a80000f03a3230681d000b5a644c88001922971001e1d20962ae2384883e3245301402c84a6a53a9d9504263bb1599251946eb3d4a4ba2c675c0004314a3a464830, 0x469109522d22705b0c003a5272f714e2a984ed5e2082c5158a9a1920a82044a3d8a96a8a292d48ad3f158deba48eb1ca9bb5a6951b638a07ada9c4177074002b11c11d32f4d207714d0914885d9833ea292386754ed4ea73, 0x10cd207714ca442e9487d6706120c93ae0e82a00a674a813b4155625c81d000cfac9149a37cf4ac4001dd2129ce130540003a421a910ba521f59c13480e805aa08ac8dd9203a0003a4219a40ee2994885d290face0c24, 0xcae4ab0bbc40018770d37a648d2482929be85870e3240017882f81cc66c900012ed1a75c0004314c6914885d290face083a8110b02a0430001dc2a00a4d58b42a0002c61dd1a1800a815000621be46fcd1c65892a4f4d054, 0x788bbc1fb9f0738770d1776d42c813c87ce438f186246886e80e39e6f40933a8e8416fadabb591845dc000e36e0faf0ee2f03f86977977730e19b927f56cfac0001b2e8d51f5800c3b86b1801f6ece690563dc5eddc1d8e6, 0x6fb828ea01b69b95c2fb2409e7380e6431641469ea867116590d84f000f101f8b2c3b86b180e35df9c938b9f0a20e4a2b8641882dbf288bd2e79a6904446144003c416409e4383fc3b86b392efc605ddcaa2b70414428800, 0xb2a2ecd9cf3212395351875910a8ee84f917508c91542db20526a4e2ee13c005b1bbf400bb800b2b650ebe2ac527006529504e5e80e83bb7c398eb2df2a97c128cbd781204d892c6b4048a84a726a6e7340399a389300383, 0x10a59498a5060b4af3219bf6ac63317211a0022a84f016a4d0c9af16c86c46a7d88613c0002539d0a01d20f436000a56538503d8e70008ab8ab149c0194a5af325c1d20c012e7f0865280498ac46a60ebda48cd056ca00a, 0x7594f2a5c1b92665581ab104e5eaf829a4f80e2244df96a284689c878a344000d4558a1958800b2b9ad3641250c0015cae4a2873d484a6c409700000b01115536310655196f184f43600027e5111b7fd0ca7d88613c00651, 0x22d440b81700005db304102e0030e81bc017a6f8e0f562002efc373900018832ac5349249d2c2580815d1504a136cca800016020a5009948ce941a93b4c2a46666b2229b0c3b106558ab14d24a471ddf198b31a5aed45a9, 0xb0b61c0494ac41156160a91992934dc63468ce93511184c73edfa6c52f9acc3b106558ab14d234716f8caaacc514d23c2ab082636080410014d0058081982a6925232307200b9161793902080072b8c9c9ab16ca05c0b800, 0x390000660a91d73723596c436000979c1d4b20e040ca3900028d61e25e706044831943440000b010ce9b005db0c9ab10455b0e52804da64d82a46611152f35560a1b52718f3c25c46909b16e533643442084100002db0008, 0x8fd484470205745b526cdc648001b027d3917031480ab28a442094a0124bcc5187b3347454915a349bf4f4229166ccc908e8cc0815d2302db2066e24d648001b000b0101053e9c808200068a0e391a6621e1e436330a551d, 0x6d675b340399a3891c1e0a6fa3fcea01b0be071a6b73165940a33886bc03d5580039e14de1053000d444b0960000c227c1011cfac0018a27d022111156cc001b027d39170314d94522105924889066494b5d19e02a475a6f, 0x9a3893003573a986b2be4a6e62580001d6b40ec7317a37250c1cb570a6000d9d9552a074bd02752c700655c0c558a40559408c25829c6f2de5566fade591310fc35a240ed896135a2eaac23000372aad561406f609c0e8e6]
private def sub_c_0_3 : List Nat := [0x3f07dcaa998000075ad01207675adf17a3739a01ccd1c48e0cea37d036d372185f446e35c7a642aa00331669b3d6757a943001774cc0960000ec0e97a0e614c4b1db2577c6f03a36d0e0c740530000ec399d61cc074bd039, 0x4fa722e062ab2a02aca041906328e029652b74678696b0e5e80e83bb7c398548eb22a9bd18340d4cd9963d1f3667b1f58460a6480cc0b811e118003d97b623c47800ae17031480ab2864a0d8962864f0cc43f33000315629, 0x61871a0289c32d91cfc1e1c8d00005b1bbf15da0000b6308d63800c558a60dc3f26c4d4a8515258d61bde2526c000091352818e4fc13682e4d80017a0a6fac091208370fca812c26b4555599800073cd946f11e00192360, 0xa1342d5a2060007dd8b20564f33103000c4ce79bd15e36e819a750c0b2f082c8000917c26c15e0018d40db50bc0d02e1129bea1d2c89421c8e7f1995e57adc8a10006ad8d4a13616b450800346682508a1000c6a06da85e0, 0xc5e2d1cf37ac6186ac81da4fed886ce736e4e20d0a546e248c00041522a566c2c85593ad3ec22366790102ba49a2c491ac7027870a13422402cf2c410512a28b68740b2bb6fd20669c3d531b970b200176dfa40cd3931b8b, 0xc536519059001402c4e5c6b8f8aab6b29ae19a6b65ccb97722e22fbaf6b1d982f5b3cb1c003e4b3acc163800a1342d5a2b4000d42f051e0e8d51a74d14c66b103000b818a6ca11f0278a81ccd1c14d50ea37d036d340e61d, 0x72e8a0ddb771b2002f89db5da4adbcdf6566825ceb4eb818ab14d95b294790b9ab4c681a53cb75b4ad102d6d712162410d9b2cd8a83e6f5fac72b9b12a975f16585800165163afb1b216db43674e4364005d04e49c8005c0, 0x206311c401500048cdc8580b0002e0629b2847c098aeb2a360ed92b5db7c48134ebc0e75bc8b54137d82c38fc0a99932aef206e35b7b9c4e4ad72e6193aad682c00004e9c4dc9db09840976df11b2d393900004f7adc5266, 0x8cc23d1846f330ab14aceb9b0b209b0597d63608f8580e69c45a9cd2b52b31e26d246118005b185a48c0001307a9c40b03b6bed6b1e06b02852cc7af0c348986ae59744d8f1881b02ad41a70b5001844dce1a83c055a30e4, 0x2b2880b53a784c3aa048662a378590009f548846382332105d129483c2c04600010c660eb9df360b1858000d813e9c8b818ab14d9501565148841648118a500925e628c3d99a1c2a67291122b46960a6fd3d088f21b3, 0xb946e41ccd1c14d50ea37d69a070488b4a7b6419b362168001a78911220015d5324a0c90000280a418a8bab5000722161bf568000a405dc40662121c80005202ee78aa8a564599800004839853090f002684bad752eb4136, 0xb800282c9dd1766cf1526abdf0a87c4aa5913cc5a0270763996fb245bd4045a0000776f8732df4a2c90000cc26c52804da6014a74c3a6ab818ab14d95b28ad0241922daec5e03d7902ad426bb6ad75a2a584b116c90475c9, 0x680000208460bad82c358731518d4b4664862d00494a8ab8a71504f9c6a4eca00ab2a61d4ac812f414c960122a145653aab26ad00005c0c21a6d6f8000821182eb60b0d61cc5009295157100cc5410920ada685919af3678, 0x55864a49b6f0006905307796b4a22d36b1a8dac002af396d85b5800bbf0e9b0800b7c14d548b38ef06cc93420002d0208460bad82c3587314024a5455c4118d4b466bcc2ecd9a439aab7f1504f9c6a4c055951caa55a0324, 0x7844e89d0008690c08abc20002d805e5101458c755aec598b488c263644f20d92023e2ba40a3702ed84e813e11ed08005d046a8d40004146f1994b1d06c0d09b5b6f49a8515d38725906e498ae5588368b16d42800271c77, 0xccb9b616800bbf1ea11800a584b0102ba2a09366db42000d802305d08361ac398a168d011bc55c17652cac1515370314e2a01461e332964d41df1011184c73db794a01245716a143647425241b8d8abd560d482ed85a120d, 0x55f5b55716b847041c9b930010dc093936c38c9c980086e4b22d1206c2e57196002577c707c37000ae9bd8b726b87216c378750dc0015fc3386a1d0006ca481e0df0bd6ddca263286e0001017a577911cfe30514e3976dfa, 0xa6aa51a8128ee64ae4c6cb94aac9d0000eeaa7444dc2a88d4000460bad82c3587083155a060b0149a83be2031505488c2639f8b51bc6652c740c3dc0c558a48a8a9b2b650a50099482d1b7a35275381c993a0016f9a1052, 0x82b7000546622245714e2a4d461ce829684d8b4e793a0769c5b581625924d57aaeada058000460bad82c3587083155a060b0149a83be2031505488c2636473f16987b818ab14915153656ca237168024a521427409cbd5be, 0x2c2962a83a2928a6e067809e0c020d9404b9f00f0e99ad38c9b4652da1180065115283cd300b290174748c903d9f33fc2452d9e02080004b9f00f6238480e90783a000d80208460bb61b10455b0e528c50b46801df05a37, 0x4984d80023446ea4d4b4e61680032880852ca4ce00ca0ba68e0fa0e4df48423000ca2a4c041910821040029607522c20800b5a6501d00002c294748308aa0e83b9494539e2e059508213e3800908d3ce7ba952a809c0b000, 0x131e821a534a002ee988310002ed5724ce930006510101754b5e64d48510c9afbf719aff6615c88d400651010a5af32938cb398c89971766ce408e5428002d699732e0032880852ca4c9b13a9cc650005af49e4e8005af, 0xc86d35cf37a4cc411b89a50019445b219011a74d2c661766cef99a50019445b1af432aeb38130011626c413e31798614be45cab645d9a568e7268a9c431f824d2800076ad86401bc3b8bf0d18f44c064c7800bb76c0e49c9, 0x2d8d4a14d16cc2b505b4175a499c001480baa5e32a1916d0a533800382712c4a4f000aeb3813037394404296bcca4ec4d8831069632ce62d8548c88bb36745a408e538944704a4131ee3f126000733473401bc34df4ea01c, 0xcdd6fac483d024e1dca6394e206498a4fbe889933b9e6f586a334e60b808f1f93e2b05c85b39ccc6ab9338002910495702b766209d8aae00070d55e6455c00008c13556002eddb004608c00651011625100bb36699c9c152, 0x14e1220dbb7762348798290af45c3186e0de5dcd28006a21bc3780069e1b8370006a215c2b800bb16c0690d20019440444e082a4e92a35b45445260ca0bb626c4188902905205be34a99cd2800ca20214b2930ba4c0dcaba, 0x4d4b06ff340000af89b5015ca000981b9ca20214b5e6527494655880400f4a06390769c40ca4fbe889a71b9e6f586afd85c047199b618b376f9133a594ce00328a930114951ada2a22930209c0195626c41a5482902045be, 0x2ce000772d42cf05cb3800ca20214b5e65269b1a04654ce00328a930114951ada252d798209a58fc99f383408cb399a955d5b9404d2800bb8b716e000ca20214b2934337ef4eb406800002ecf3ca2020a44669cc56172807, 0xbea89905372c34e04b361d5d2fc8c6800bb048490800ce00483983b0909c41e820ca20214b29338032ac4d889c71967304d2705b0a9352176f033096719b7ac5aa0a2b58f00cb816bd7d6fa2261dadeb0d3afb1483077dec, 0x1a43cc14857a2e18c3706f2ee964001a5ca2a4c0452546b68a88a96bcc10465589b111f933e700400f4090730769c4b3a1935e2dafdc288cc4f8b918bcc30a731be4ada4852c98d8370488925a16ae50ad0690db8f00c83e, 0x574123373b1810964539a500194549808a4a8d6d151108232ac4d8834a63520a40b7c121d8a5914f0212d18d000aeb375beb13946cce7129096a1242cb4c6ff3867872812034bc04b4000e06208d0a312d000b7c9320dbb7, 0xca0ae47b904c429c005dd27a4f4005dd2ac558005b19ce69400651010a59499c0195798c6a7d83f4850718d00194404296bcc10549d2546b446d118d34b1fb37020ce0d0232ce66a55756e50131a00065589b10905205be, 0x27a0032880808c2d0ca18d52d79949d25195626c44659cc8509c16c2a42ecd9d11b459866b52131025a0435c14e905205be574694241564e2ec61513d372066fadf46dadeb2305c41851d05e1dc82db00da66bd380dceb9c, 0x730e70b8aae2e2002824812e04f400046329944040b452d79949d25195626c418d14e864d78b64b17ee90d11b45198c413e2e59860435ccc64f520a40b7cae94f8ce2ad464b83945cc5c6090a7001774b817000117331c88, 0x1774ce98d000118ca041ca2a4c0452516829e40a96bcc32ac421935e2dafde9da431991a93e2e598688da2cc6b64c440d9114109e82007a0483983b4e23345a95ac780641f5f5be889b1720a6dadeb0d36c4186ed33603, 0xb718f2da15a16a104000120e69c41d83d0406e71c819beb7d11336d6ace79bd61a15817011e1dc7f2280d9c788a19411800076121389c01943345aa4f2b53131e1a00324201f5f5be863513123c5cdb5cf36c53699a0218d, 0x6c11c232e6e2ce9b0318000839440429652632ac4d88a4a11af30b432829e409718cb3990a1382d8549a90bbabb446d16619ad4856e18812d4109ec086b8f931402007a04839a443320ed38c17090915d8b940c6b44c6823, 0xb13622b6994abe6658e584650cb6b8d90644cb979582aaac74ce800b1362ac1b1db04c9579d5733200314d8862cc9ec1994001452531cf31a000298122f59bb3826c2e20000b21586c7785380002d9440408d0822d027a93, 0x128682b6a14a3f757315d3ad08d57ce69a94c1cd0000c53944040de2a44e0b666158ac84cdd8470634152c1946a002ee99b336002efdb1baf59d0a00000f8ab2899d12ef1492120836680005d82484900035112e25c00629, 0x5b8b2289a5a0006a8584254b2002ec5af1602c0002912901759531046f7011a1910751dd1a800522930d20a60ee348e4c251a4002c417a063023288083a03789c05304f62714e2a00e65d352c131ab22f86634eef90c93e1, 0xcaedcd776174d616f31552626002b6e69a94c1d7b80002317d748000230755280069e2684d000b45446b6be4b136219db13b4acc1875585ef53734b074ce002ec11e23c000cb896b442580003b3ad6f813a3d59ae2931000, 0x2f409c3ce30c6995db9aeec2e9ac0c662bd426c4d8006a22884d8006a226c4d000adaf92c4e51b1124c65b898360a48f42639f6893389a78a25d52d7a5d2c4eb45d3ba97584b800ada14c0903b3ac3980e8275ee1e718634, 0xb0b18c9c16c2a4a451bcd6cc33986f1d02e30207726c062f48d024c57c3491aa594b544dec6634eef92b6a6212d24c4b8cb428e260d82923d098e7d114ce26952d7a5d2f144de69a9ac6414800ada14c0903b3ac39adf01d, 0x256de5125f1bf4d38dcde002b908516558140540061dc0187da35fa5db7c495e16206d1451000076758bd61f056e704d800adb98aa9318a982680056dcd35358c8970005e831e780a609f10016ca2022c4d885a549632ce3, 0xe2071e49ca20211be6f56f58962d525f55bcca33d1a496974cfea26b115ce246f5429a6a7f626002e02d957d3e97480012e2684de1a340b48000530240eceb0e603a5e813e30cae4a97761705406c0ab54340000cd4d1, 0xac2c4d8c2faae2cc18bb3b001566a7afc66000192d690b754d7db1300038f24d88478c4eb0d52660beab8b1760d53d8300064a38f2880846f57c02569328cf59b0d24b4ba689ab99f4b131237aa14d353fb300016c6b3325, 0x71121061264344d19c789280c1404f8950ad8a1be86c7275d1798560008dec857f4b4c0d1d509726001a889f13e002b2d5962edbc0005badf54d81b6b00016da02faabf54d81b470015c58bb04a9ed000054c0b7626c4325, 0xa9955737d62aa414c090279fd41874e701dd8ad5b800628ccecf89500005ac4c63522b48146780a60481d9d61cd6f80e97a04f944045881378c30d65734038c952eec92e93283060b75318eb3b68ec61b5afa6deae19c2b7, 0x3737815b84abe26d9a738f4ccadc005f96a05e8eb5e9c486e6f02b70957c4db34e71e9995c00007b939d5e7456e002c4d4d63b62b2880846f6f813d55a999bd1e562aa4c66b1895af4c8ec08d24b296974d1356eb304a800, 0x5a415aa6c8563b6298b0953418770fe000377a9ce65537276c95aedbe23215b818749781a71ac1d0d9c2b000bf2ae15be41c7aaf71864e4564095b800bf2d415b8206f6316e935436c98dbcb4e5161d15b800bf2d42f4e24, 0x2f409f10016ca2022c405612ac1b148070d40d53525ca26634282c17f13dc34050000d3c3506a0008dd488d2570931830004b544d74ab80019440434abe0ec44a8008c6a46c2e780a60481d9d6b7c074bd62002d626c4028, 0x726000298122f409ec4e51b109a92e0565a4c8c74ac131b7c199b932e262e3bbab001946c44737c29b018b9300014c09027ce03bb15b330013de7d2d364600328a5cb12254c6ac19ef9c034bd20ac00231a91b0b9e029812, 0x527306b17a0c79e02981204f88004589b1161631a9146e141c9a35c5201d3525c0acb499196b1d2b063358b31a740a92c86672a6542770520032880846ea44bd027b13621d580760cd2af8095666ed9693932425c4c5c10, 0x1de9624c4fa0c34b85600120e9466e0a00000b6512f418c53c630528d01480002d9440417a0c629e31a375236173c0530240eceb5be04f882c4d880528f53136c714c1b0f8074d49702b18d340b044d3230520000b651, 0x14f18d1ba914d48d15cac89f4b05999d06959e2c4e29c54e4d51aaf90738f370d6398a0e942c925877649caa32f8e1d5800c55588ceb9300005b28808bcd19aff333000a440b589a2368803a4c1a48d42829f0ad24cab2d2, 0xca20211ba348cccccb92c19f4ebc00016ca202053c6346e8d148e78c416256926a4b8eacc6b065825bf14e2a72735a7d2832e519951aaf0a124c963ab00029e31a91b0b9e31026a7569306952c39e36e133ab00005b28808, 0x8c68d148e78b138a803b934d4971d7aa39c6a0d578550aa0033c016ca229e31a9100e9a92e393c52eac1000846e8d3104839c79c06b1cc9eea616098d666b206f1d00b4b25e29dd0ab2ab1463832425a49855000a4535016, 0x5d344cb1a35926559355a22ac000b8156040558002914985202e87746f0126f9724b5199464040006903b8a65229312c85db808d11baad9ba96974c040016c156aad0009aa961cf1b7099f900090736f3833300005b288a7, 0xc35864ab800c4005b28808b136233c0a7b0b18d48a3446eeac100554983491aa594b4c1974b4a572ccdf9511b44a7cab05692662239e2b27054b336612ae87e334235461540032a6217003ba345228de0205d4983482b25a, 0xb120a42a8ca11a1054b0b409ea4c318486c18a403de68e119671ce6574ec4b396c32e1345d9b3abb3dd360e533c55cd59359020a400358bcf790abe256f99b31d3a1c5c55c00358c4a314bd14ab12050a6e60cb4aef2f3a1, 0xbba658cb000194121d8bd743eae8552446b1184d588b33cccc000317c20d429062a2e87c002d35a8e50b8000ca2021a900732f8ab14d89b11206821922a0f931424433a9156f3942ce000eea6a2490a831800c4005b28808, 0x46002c4d88388335afbab00010403e51010a5af32939cc6cc5dc2a39f194b64d6582396ae997c558a6928b419562310324090ccdd89927c98a0ca24457469418a7133c4d4dc819beadf247b1c332ccc00629b08659be000, 0xa4351f0b65067010000aa34e941999a70016c61c3330011972896c9ad626c462ac52649f2628488674c9aba34a9153897066608c098c8bdc06c0ce1dc5e89b0d0230009c55d01272808edc63cb685685a823000049d5823, 0xc5232b10587810d72c4651b1201c9c16c2a465da955d1ca9ab30cd6852b04319242cf0a9921cf090ec5eb82383687c102ba154910d3b588c3010d588b7db02814517046003156292a01a96ebe1ada1216f027814000bd048, 0xbeb7d0cda263298b9b6c8f93ee79b7b6c5f0a6d33505808002c4d88c54f931419d48a5c0b8000c522a9223e46666490f82002547839de14e22d4ad3d7000123150687c302814052a2e87c002969cc6cef40bb46f196f362a, 0xc6490b3c2a64873c241707629b28b1a719c1355abe1324695d59c20460006562a6b859d9204876201f289244d465ec4408c52f5d5d17032506d0f83d024e1e021700009c403e5132f623148ca23e2d4ad63c032ccc1f123, 0x6209b81180019408ec3970016a4cc04652e000065023b0e855219708e65c000180015945355d92e000065620b11946c480808201d498b4a4b5754b0bb36688314e2a09e39632c088e008ef41382d8549a926acc335a14ac1, 0x2e2b0535063248120b3c2c854eddd89cf56a5c15d1a74882a9f6c6111659c002ba4886ac5542b34e00328971b12914043523662eec466e4d99c16a0120e6e5138a441542d59995ac785c0000ca04761cb804fb80ca9498b6, 0x26d972c0b35141d0d38b1000dc5319b76e0de9aedf66a6128d3800c558a4c9992c5064c001cf1b7098b800002ce4c03e2ac520a7106510116206508d52c2d027a936c179a32ce62705b0a91971766cc11d5d9ad48472c29, 0xca2971c9e2ac520209c15232e9b3309577a80a2499503244d4c9e2816350d60ac89f42c400651270ae810170011626c418d59198d410b184c776160aac3804db2e58156a283a1a71620015d0202482e9e2cdd104f0458e1c, 0x4d4971d7b93011624bd02054720f380b11d2d2a9f0b100059c5381672601e31e78ca2a453525c75f624bd2a39078a95785a0107406f23746961414e20162a5e32c77c70358b94349f477560caa1620001067000efc935170, 0x4d4971d78de3a02c4c993843f20d518c7b7c14c55c081d24255142697a7745880007631c638004d45c0cb97155efca4992c43e00135016ca20214bc658ef8e06b1729f43a560c34954774c980002c01cb38a78c79e328a91, 0xcf161631a911a4931f902902d62484ad2cdd6f829c2415642400585c4005b28808b139e231a914683498324c6958adf92d2b7c14c559090000584684108200014e2002d94404589c538a803b932cf9e053d858c6a451a237, 0x3bb9b0b38000405eb1d3a1c397b55de441ff7b9cfe1a71c89dc62bdbf8eb9e70b23ba000bd057574080200ab1bb749dbdf0bd7898a23775db7c6f75fac3482809e5869cd172f15dcd498db50893589221e96700188058841, 0x514511bb874c6469c148001ff7b9cbb984c687c00157c6a06da85e029b871b2e19513079b239f1c853400157c6a06da85e0574082f75b5252306fa874730d5b2914d3ba5340002002789509000040848b3b656b58947fdee, 0x3c8f08588003462942ea0e4dfa674f5210ae0005884105229c148001621073c029c4005b28808b13622c2c635228d069306498fca88da22125e8102ba4805594f8579074a0c41572ce848a68401bb749dbdf0bd687f2c289, 0x2163a81827d9e1a5d0adae9404255f14d9b2a30e48d194a020ab16721b13c68800bb4a00b3800bb49ecab00035485a5294d0008541827d00e030589090002c4979c134c7460f8a619519c58800c3c330548eb51b9ae0f8af, 0xcbf73b1a0c069a0f00017a081748102126f6aeb2c2895141d0d383cc649edbbe011ae0f000630c346872f36a4f60010965fc1e0f01e0003804b8d21343547263426e0008b02ea913462960f8ea1a3435182c157d41113800, 0x36d370ee2f3a98c3198e718a001c639e18a081a8354bc03070e42d514a2cae3a85dc304000c57186dcbd5ebc4ce18dde54c5ce280dc1e0ecd432fe4234e000bd040ba40810937b5740f07fdee43f9483a37a73d70b03350, 0x9169ec005b055487c004eb8d1998c8c30d2a69c001a314a1750cc431ce0010917a040deca1040c6712ee939f512a4728808b13a7956ac92cf3ac8f45dccc135e1bbd0f61ec005d8b600400800018a080bd39e71898cd38c1, 0x20003289ded30a0000651b110221818bd2a834000200521740b6510102942305744e792f40af45839d48a3f34659cac1a743e9ed0695232343e6f47e57cb23386af34e0015c8f62d8b6506d135188340065101087d462ad, 0x2f40a42e820424deca1040ba586b1865e73e5771a03c6d4309aae014c8dc944e3302c2942365101015e8daba44e792f426ed5a2bd1629147e68ec4b50bf4d3462e266f4c08081e70f669cb54b12a4834670ee50120ebf14e, 0x18a040002ba0408b00b65101015c528460baa451fd88a1aafa6ca1f55a316d124027a6441d48b18a0002ea91460b06820c5000d3c33066000174102126f65081e17a0817480b0a508ca451fd8919c2ad404839da5383d800, 0x59753c9ea3318a00008c3327a002e81e80f60001485d040849bd94207805852846ca20202bd1b2f4102e92ba44fab51f9a3c6186b1a65ec66e7c3a2892bb7a9b5264020d38dd1b72dce00f487b8410233814ed62f2c336af, 0x8110c33814cd639af578d309a5a8005f0598ff86980002084b2f97a0521741037b284102e96199a4aeb0e81b6a8de4db5f66a00f1cee36c28d3904de0752e2932396cb834c0b0a508d94404057a3668ec4d8818a2ad23a4a, 0x52177288a508c0202ba27d5a2bd48a3f347624bd020574849bd9420817481e010c3b97f0c81bbd5349a8354715781bcb9d752991049b6c6d851cb5ee69d9732c6047007543d8c52d4339404839d85300800052362728c20, 0x3ce00148e5101162633c7e09a644b483a29ef55eca7b10496a6ce28ac4ae41c2a3d33378f400052394404589b10048d3c678fc338c896907409d3d8ee9b323af80317aa79c0066ece1ac4629a70009f6564a72ac31400016, 0x95e8cc0001002d620148a547e177288080ae11913ead0c2792f426e15e8b0739a33ce14cf466e34fa601e8734e23345a95ac780641f5f544c7a71720a6db869b61c3702998de61d3768c9cc603bd8405e71c795e3bf588c5, 0x96349c7d9172a4cf587d0a8243d88b80024ecd9202820016c61aa400001cd3883d0a679c08016b100a452a3f0bb9440405708c89f56861347a60668b52b58f00c83ebea898f4e2e414db70d36c386998de232c077b0e38ac, 0x44fab4309e4bd02bc739a3b120f439a714679ba418cd18e2d4ad63c0320fafadf444c7a71720a6dadc9cf61a6d870dc0b5e4cc6f1531bb464e6301dec90c404bb39c38e2b1b4a13b15562ba2820eabe57a09aaec9dd85c22, 0x3964de7068f51b091530c90606609b8007c7624a5534544ad153000bbf1355100014c328754d951a001ca839c498000de30c5e71d1980071ee35329bb6e271c0001319a334000533ce0400b5880522951f85dca20202b846, 0xba026b5d68a966ed534248589b03b94937f6523188e2daa54246537804ecd88919d0c68f008e000024a50a51d23240f0309fb882121c8cf09b14ad9411c5b729cd6362720003e3b12024a553437723b14e2a2a04b2539ad, 0xb92174a4620c42700971a401252aca5c001402f14e2a30ea41352a03c91a6499e117472e0d93bca72f53f21a58329f1c5191e43949d800b818ab14d95b289f13f3654fc000aa2daa0329d0b93b001624a55347c672151148, 0x396b7a622aa001624a50cc49f4d1f19c85445202e937012828471a4381887101e33d30c09de0e1eca9a2ce2a32133737b22ae64ec001bf498a32940cc4fd0c08591e8b0a98000af4fc9f80024c3e72d53f00049f6269a1e3, 0xb123329a24f41483111b7e2ba30afe8c0294025f1937390a882e948276298755f2d0b2b95526cc1c42c1b9af8211dc5f8bdb542f4005f20123a927cba95c522e185db0a32ae000a0178a8c3a904d4b055010d4df24e8cc17, 0x3f8ef5ea8890b65fc3fd4a635992abd6360ec6eb887f000294748c903c0c1e01480917c044bd2a800a923000ad75a2a593b14a3240f0308485203b949cf11c02424676b5784890a634720002a226e5209d800bbf0389b800, 0x917c044e78a810931182a41ef489d80049e829062236fd7f5c40c2c63626b58ccad02f43f9a425c7a6a513b0619ec5e800ad75a2a59372765fc18a100b6f544493b0015aeb454ba6807318b69bfa72018a1048c4dc96ba0, 0xbfae206105d2918add902a0a9a44535c3b0d1c022a488e5530878540005202e9c8b870b1e01bf0a812044cd4a98c75514e2aaf990c1595824a905b05400078161804544000a50c3810298e400014a3a46481e0605233dbc0, 0xd141500027d2c56baa04ba05a5fd6c54aaaf9917fd62cd2a8d6a277a20aa80027d8583a86504554458ad74ba9780b56c17fa9555f3259558a839024404080013ec20d2e8570f0c30148c14868a544002d8c31304001b885f, 0x1774b997300070102162a81434bf82da94810006213804b8d20ccc418780529d461a29020000bf7f471e31038d79b8b88184519b984d1984edb93690a89f50ae97840609dec2c41e328753d51128115561eb0a0294ea30, 0x1984edb49bb0a8690976213d2609de8da0ba520156208e102022a488e55308785400033026a4fc42ef4e012e34817db942041ef56f80894081155116280a02e91d2415ea8cf2a776df0c2204a384449c6d1522e63fa4e8da, 0x408000dfbbd8580a8228ea0060125d2c34080002fdfd7106ed051a4c427a5dec200ba5201562008a00c022c397ec75243ff1b57c07f0009e72e8d20da00177ed88030060002fdfd1c78c40e20a6bcdc5c40c228cdcd2784d, 0x19440444e0ba4e6163c08106fc244363bca88002042cba44535c3be51c21005d40800071e32c620710535e6e217efeb88184519b984d49f8686613b0a8528048fe408150002044fb081020000ba5210258678109024678, 0x69e22044000ca2022c420425d884579e4cf90c0858f61fd020b1148aad2f660c204eeb52b68fe0019f3371651fc3f800651b117f42fa0419207818246cdc596125a440800328808b11139020605449f61610b81b0c09c204, 0xac8a8cac282d2b421202e74800018b1196669180067c15f884971a46f238cdd344036f564008911016ea52f92ff1daac85d108811412462a4865eca040019f057e216f3086590f65872f5230005aab61f9d740eb06102000, 0x48d57df6086408000a405d0371c802559054a09f53d1108aec002c35f53e55a0000bb529513f7be022281aaa0000a8228035440033e65101079057e21b10de650eae480b0da610bd58900004ac4337a13637995e91aafcb3, 0x4b6b9e8425b00177eb524000038cdd01c73c06d0537a418dfb18b5ec64dc42fdfd710309b4b79754519b9a4f09a3f8686510116230d3722ba6eda21a425c703109e915e7933e204cdc5952005d290779552b4576115f43d1, 0x5202e81c73c17efeb88605946c463175427cb2ad88ecf49ff8450907784f8000ba071cf05fbfae215a25bd44212a631363acdc4fa5d80c27c001480babe415476a9f5667cbf6cdc21074a6c7f0ecc5b0840018a120336, 0x568aec42503aa6c34420002901743ba3a948be430476576000a405d038e782fdfd710c0ac463175427c532a94790d95dab44b68e97c82a9f2fe07488276227c0005baa68e91d000290174b2ad55b11daba2f983016d1d2bb, 0x8ecf4aa6d57054a8b322ff005588852a35a93a91b8bb6a51c0dc35b13e000a405d038e782fb7a41888dbf5fd710c0b28808b118c5d537913ec31668842cb1d9e92fa5f278022a3a9791c074b5b1080000e631754b358605d, 0x7f555d516645ff58a752a3006000a454d63b5326282abe0d288510a000045e390a0005202ee51011622fee1ad3f5355531d3bd550242937ec0a801d4c0055575110aac54958cc70cd358cc599c91600c001480ba134b2ad8, 0x7ab9b9364a1956b0d0726f4b7a665669ea4280c4253131c27c000c937f944044438da6cef4084000071cf6326e2de9062236f2829bf63175493c2685fbfae21810fe1a1944045883761744209f0062991e237214b3662b1d, 0x2164348854eaea8be3f10ac53611968030006441d4102140001827dd2e071cf05f414de9062236fd7f5c4302c62ea9bc9bbd51a844fdf011340e5d61098a22314d8463a16d96d74b20bc44f8000609f74ba15ca20230d3ff, 0x72a05f0eb7a46600d3f8540018690563214638cdd01c6f4831a6a236fc06dcf05fc62d106035e6e37f5c40c228cdc8aeb736d2ea9bca4f17a1342a588ca2021810fe1a081001a7d0608574bc4e13e5956ac707ab20044123, 0xc3e1d3180bdc5e14718b5a90e05dc435631c76c959be20a33db858a4902200051ec48de9a69b7604dc4c7000036055aa0bd0019071e902c6134515e5b13e002dc5b9b76220001b96f60e6688ff6a8751beb5f07c06da681c, 0x18a0000ae300a6152dc5b417b8bdc6a644cb8343a34e6e276c0bb986b42c80f81500014f0ee41036d42f48c86a89c668b790a987c51015be28272a81469ce01329d571a0540058819b6f4298541116d04fd8971ee2a8f0e3, 0x19005067b682b6002f58bdc3b9cc1fe3190f8993904c0009c70ebc40a38c05903f04e1313962607256d141536e20fc0061dc358c1389456ee57dce63e70a56cdcaed098130002bdc3b8c13883971c8acadd1e2b6003588c5, 0xb1214c8b9a7906334440154203141362f54e06c5ed8abd23200a0cf6d009800053b103342a015a3c1d04f95b734e21320264cb8071d34e6e22f4ed8d703f89813000b5f7681302600162066853b12130592d70362f6c55e9, 0x1946c44200c39b885c3081a4e08b8007278aac4b196576081300002d944040290ae2942323f0bb626c422715fab5370100c279c1301215669edf48319c040001e702005ac402914a8fc2ee5101015c23227d5a185370af, 0x19a7785ee296a05bb126457ab7c4685f069d610dc2533ce002f4a2369a7800051eb1033714e30cd18770007403676c959bec8ad38685844a6cb4dc583be0139ea9de0011fa809503700000b0a508c17548a3f50120f3715f]
private def sub_c_0_4 : List Nat := [0xc558a7228d0b08cb570590b06ac99704e7ab7c045546408001a8dd0114228005be03a06dc8e1d6ff8c0dd9e7001620669d61cc07413e29b13479d21de17b8772b8e3254780f3b4469a33ec5583124949ea9b8be077800588, 0x3c908b56810c558a484cac4f30d06b1249184822d2814f8f9102000b10334eb5be03a779c7a6471a79d445e92577ddd201b69a0e42fa6669c79c005be4c9620669d61cc07413ba33ced53122b7be2e5977657408e0cf3800, 0x8691a47d96f9be8a00048b27c560b9204a42b053cdfe40800251d1037e8100001202c041c9e510100a42b8a508c17548a3f347626c411819c33413dbe1cc3b8559e7cdc5c655a0415e334000293462942e816ca20202bcab, 0x286b053a29e4a4334000530e60550bd385bd89895aed752948000530e627c0ab8f02a00148e51010a0f4ce8a8d29e56416f9bf4651022f0000a42e81002d944040572128c0528465228fcd1cab15e792565e82a48106b283, 0x1359a5142f9b06cc18e2520018a6c432d6416118e199ab08a000016020099c9d89c5547c1485dca20202b9094618a4738a508ca451f9a3b1045caf8cd0a6a8d1422f4085b0a9197a431a5102784ef379f22c83252049c4a2, 0x506001a88931260000b010ca2020148570ba294230cd42546d141094608fcd1a2f408a0ca92040016c6912830018ab14d89b115a2e9dd5428e4e8fa28b2160d9131cac3611982f245000315629b13622b45d3baa850133e4, 0xba774aeaa144a465114204546a0241a83b1560cccb1d65b53aac56fb0561185b26af958d892f9b3edbd9a810000e4ec4e2aa3f8a6c431cb08cb6c832e64560992d9363abc83ad7b6295e98614ec34db30e88a126991253fe, 0x415d020424def559302f405b28808b121542e8a53468fc2b94290633b15c08a1bab4858d158263606a792710841480002d94404589b100a42e8a547ea44230570218a715393a3e0986697a040849bdd1b2855a01e040, 0x71273c6683b032122fa3b173cdeb2305c28e769c849e0fa08c00007ca2490dc8083662ef149409a23347fd0466648d2822834a334001505bb06df233323e3340001002d94404020574849bd930d560a446b6008d1c05a029, 0x75e378e8193270548cbe61846169ea02ba9a8fa4bc86a549083f3dc0820001481002d944040ca3802354b293082d80235e600ee4c1304f16939a328bb36608eaeb522705b0a91971cb7a0981729ad0a5351b958218c9242a, 0x9e000118290a124c9604f0018aac0b2e08c000081303720a73702302d944045890769c40cdf5be8db5cf37ac8c170a3a0c41676b0eb6c03699af48c8c078e5ce24f2626ecf9280d3057c3b8a63488d11bad24d4154b825c, 0x5b288238c6a451a00846f9e13525c75e7406f19332f882c29700204c0209400526e6688ff07c0e5be81c6f482daf3540378770d13273d9c337589c538a9c9d8208ccb84959065b610e351209eabc138534c57c08dbcb, 0x71cde93f81b73c17f0e8e62aa71c01850000040980412800a4dccd13a8d51a68396fa0707f83e71cde93f81b73c17f0e82302d9e231a9109e01d690d2498398aa85038e00c2780004718d48d85cf18813517009e3482b04f, 0x71adc5320560000483985500070b1ce0931e13c0002902005ac4930372104a00399a23fdaa1d46fa0f80db4d038e3b0eb9e6f58682fa7f09e57c281c4c8688c8238f71adc532041000500dccd13a8d51a68396fa0707f83e, 0x28e01bca0909e0031805513e2f717856256bb42e17516585839800bf57c5a73455da09c815eb372364719bac90bbf02b8f4c66b1cb397bdcddcbaa256c8170006240360e70d6309a2751beb4d03990dcf37a4464113fb8f, 0xc3a28b0001b3e24ad768c8b14de4e28b40000ec2a9d61cc0741387ec6195c5e8e30a2bb863074700e932820c708bc1be8560be2340061fc0195495b806fe8243f00038813c2780009e1543989fc3b87f000bdcaa6e495aed, 0x3b95d770e33ac157180bd0a23189505011a7cadf1bb0baa47288080ae294d44d16f5828f80cd45889e3f6ad3d2644b483a29e1853dd1319f7c2c53ff12434800629c5560ac232d65d64066800b116242783b0a02342a9d6, 0x3ac3980e827c6186b2b8bd3767c87192a0a2bb9c78c63c01d1d20d23b6bb6f034e374de4742632dc819aabd51b28b6f86aaa1ba9c770cdd60af82b800bf0575bcb9d6d88906c80002d622c481005208c20c8309e09c1d8e6, 0x1b334712106586d342fa3a7108f0080000aa76d76b4e37498d03396318364006510108dd1a291b12c1b150074d4970c6ac19ef3e96a56233a3480005d52205b288080af622c481005208c20c8309f6f81d85011a6a02a853, 0x460410a8a70ba040000230520400b651011626c404190613c1381d0776f8731d60a61402a88d3502d31861acae15c5e9bb3e4828718515dd8809ce788c6e3c630d25228d11ba623c01d1d22c8694ae715df012b5367d1a0, 0x29370e128d90019440412123d0406300002133c041830826010a96329215c03a4c4f6afa898a7000a4160e130ae000080c947e6fe1b029082000b19a40ee8d0c033cd463ae570290004b4df810046000648300205200b000, 0xb11624043023074de39c1035e2eca03be7a8ef041086ac4500000101928fd0a82a08a26a3e47662e500000a702133c04183300854b19491926fd260c64f744c6ca5a5b241099000ca2020811f3982410005db3ec4080012e, 0x5c05c00066ece04c0eb95f0018c02a8bdc5c82b191632920e668e243a8df5a681c73cde82fa0c4fe71db89e06fc50b37670a2475c01930284000084cf082524649bf280162a88a92840002fdfd710600080c947f70c971bf, 0xd2602f4a0a51d23241867a2915533f99300075c080c9b866fc9742c1658c1056320826011fa152eb622c496e421a7c673d2a6f048156a285c630001491926fea88cc2ea00131b7037258c97146b193602c6101a18a6c2541, 0x5b060c66a4c18c9ed2d5131b2b655f1042e0000080c9b866fc9742c0aa508dc95fbe276c95aed6f37d8dd630c5cd385e9be07f8c5d48b2c0ae3d03616c93783194cf08258cebcba2e0e0cc64d8326842c417000069854a0f, 0xaa2f4a11b93b64ad76df169c6f9bc83fbed8c4dd3a9165815c7a632be5c355858b105b8f7bd28ea110a10000aa50976e30c5c4ac5e9be07f8c5d48b2c2c6e4edde002133cc0215b8658ca492e1926fe161701d63c2c4808, 0x30004064a3f42a2d86b49acc8282a6bd3056280003511402800001099e104b18c99b133877ad7b14664000101931e2090b6318002ee98630c00138e3c2b45c0001420769c4ad019be9919bd1420018c31701099e10464a3f, 0x82525279f234b544978a90b06940001099e6010a949b10020c18a0cdc1c466a4c4f74a0d280002133c04183c838740d87673860064a3f42b70cb192e37e6645040d8202b05458a846b5ea288acc8c1dde56305628000641, 0x1583be819990019070e81b0ece285019963a92ec50a00002a42c1c200004064a3f99e600a161d0369c464012c837a4bc39d0ece28dd83b296066fa83d6e45c105381be98edd517631970c971bf6d0da494923ad15adb6a26, 0xbeb7d113372702e28a9e3b6da6edd53696d05d894923ad061ab598c34b0b05066e3ae024b30efb142800001019370cdf92e8599070e81b0ec5726784142a58ca49c2140342a7d7651e666c531d5ae3365d24c57d44c50000, 0x85e7180061d618229ff1a500058cebcd84205e000589b118740d8101928fee196325c6fec531d3e2b5e631d7114841de47508857000142c3a06ef4e4102133cc00c947f70c971bf0769c4b814b1905e1ce81907a04905076, 0x4ccdc132de02bf858642727382f4515c325c040649bf1d0e0ceab8d2b8c70f78902f10b06797800004267808307626c4041300854a49785ae7592521019a9313dd282f0000080c947e856e192e37e695e91c605675800011, 0x2c64b8dfd892f0d58eb58a63a7c56bcc685822ac63bc8ea110bc000b136230e81b6a1782e196325c040649bf6387bc4842c1dd6325d1d6c20c74669d6001620a164114015558e003738740dde96a8de6fb61f714d42f8b4e, 0x1060c2b8074989ed5f5130ae000084cf082524649bf28590450055c006e4af978aa22a42c0a000050b208a00aaac7001b9c3a06ef4b546f37db0fb8a6a17c5a72666e0996f015fc2c3213939c17a288084cf0823251fdc3, 0xb116240418314e4cb1500772609a8fa904d584d2e0f82df098fe9b22f13047dc1016d4de3beab4892e8a1ad0140000e91b38de5e0004cf292324dfd51152160a1000040849bd81099e104c02152c6524971bfce04c25d4ae, 0x2f0001682d3286508000101928fe678083066005b47726401c20a90c26e4ec4e2aa3e09853d882c64b8df8205748482bb7ba6faad224ba286b402b80002133c209801928fd0adc32c6524971bf1405e8102ba424dec2b942, 0x47e58ca4a45b7c5e027977a24840eb18f2ee000ed1b9c1263c39e0031e002dc5b40261cc4fe1d0fc2f40a1da00075a7a2283ac002d8cfb3ac0016a1427045df559770003251fdc32c64b8dfc2c974b50a10122ee2a82a8b5, 0x524080c947f33c9900742a9a92e39301060c53d89140104c01631f70405b4770ae5de9bcf7ce0b501e8120aa75813deb7049c45ae3c0d652d7864fc3489adae596a180ae71290ae00003a90c26e4ec4e2aa3e09ac40c9, 0x7b00c4358000206fc64841ba23ac548cccd6600c191582015c00163292040649bf99e1042bd512ea2a475cd8082000084cf0823251fa15b86524971bf01029c9918300ea41356134b83e0b7c263fa6c82bcc13a06ce37857, 0x1d72b91f9808e66bc6666b42b70c35c1086860e91d246742809fa90582960dc9239bea64bd03b0ab3447f86b001774c20a00006fc64dd115245691b3a5209a9609114b137d4c97ab7c14c8c122a695ae2d24ead04b01ad4b, 0x27829c245547784c95a959040ae9092506f6f61ed13f1170d22f0bc2d6002ee9592b2001352c1521464990002c6040df8c908374454a3f1d73cca492e95c5eadf0314a2f4a80bd80c429c0001037e32420dd1152524b192e, 0x2f40815d0484a02f1de50156a541ec3da1175a2b59184f0d9445800b86526a5c5e11622c001630206fc64841ba22a51f8eb9e6524974ae3011cd72e29c541acd78cccd6856e1983a474919d0a02d6a41352c1222962a5ca6, 0x264a66df05317c1ac001bf1937448ab3a22285535524a478ab14dc329222d3ba81a9716ab4122ad76a2d4a78606a1ebab6823222c001bf1937448ab3a2924b90aa6a2c62a51f8eb9e6b065313c222a4292523c558a6575c3, 0x2ee000458120804605f0fc0785ac09ab10e78c8ba800bbf1d0b58002c64b8102ba424b76a0b7b1fa000138531fa22c0001037e32420dd11d62a4b1a3f9e6524974ae3011cd72e2ac5233335a150d65ae08115a46ce92c08b, 0x25c6fc1e8554e22d4ad17003248c1f5f5be8898c3303c5cdb5b6539aeb5ed33315a066100001037e4bae18c9082121de5d122b490b18a947e3ae7994995d5acb5d68a964581892333cff4d59770aa5c05a97800004cc7817, 0x42ab054826a1178aae1848778ad6531eac525e2d45a93096d05e1281f96e1ca5e56d01540a101c72829c08bc00058cc22dd026bae8089f9a2941c79b93b64aef897769cde5335f66e0610001631928fe79ac142a9aae1949, 0x25c855351630206fc64841ba22a51f8eb9e6b06531ea222a431562995c332e1915a4749045848778ad47e8bc4a34056f2dd1e41562d3c12591a8e51cb7042f0000101928fcdf841ba22a4a496325c3ae57115a47490bacf3, 0x1404fc09055a978e4298313f0121e919e1e40003581037e32420dd11d62a4b1a3f9e6524974ae3011cd72e2ac526bc6666b42a9a960ca63d42f20843430748e920fd2e62809f8120ab52f1c8530627e0243d233c2f000149, 0x25c855351630206fc64841ba22a51f8eb9e6b065313c3d52b8c04734b0a42925235cb8ab149af1999aee186b1783f47908baa91bcb98a0024156a591616a48cb806b000524b192e0206fc64841ba23ae570a947f0421a173, 0x2415429e390907d4cf06b00058c081bf192106e88a947e3ae7994925d2b90a8576749a960ca63d41ac79057000325540eb3ae330dfa6c1793bce0293d371ae5d2192c510e3805d1e4001489fc468176398bc00015d9d149, 0x86972835820424dec358000203242bd9437e106e880b22a60e08181b864b91f94942a029354e93670d2e512337352c7596300d298f51d7521703155951533ce570cc062f48358ff2db3441d84852aad4cf4dc7fa6a435800, 0xb8d71d485c0c558a6cad9419970cbd0205748487e84852adeeb6d32779506b85cd56ab6b34dcc9b972c5ba4db91871fedc40575a2b5833cac0f05c09c00015c058101928fee192e37e106e894942a029354e9366454c1c10, 0x170315595ada26ab82c7cd36599bafda621f0158bdc603f000351118230005c0c558a56ed6d1355c16f669bd6ddf135ed17a5693926b0a22dc0000a2c66fc64dd11528fc75cf342a02d4b1322924b93500694c7a8eb89c, 0x2038e9ce5313f787f32284202002b854bad15aecaa15b8686080d5cac624f32284202002e062ab2a40415d966c58c3378bdae624880800b818ab14d95b28cd990590644ca6b0af9ab2dbeb2d4b650bed82575af75f18a901, 0x16f31280d38a822b93e18f71ef30e588c1f8406311284305d70f893a8e0cc0018f13f8c30d632cbc8cce3df12ea000eb831a975a2b583313f70c9763a7397b45ea0a3f787e43892509a0094000b2970314a7cc55656e1d70, 0x5f1686be30911800183d7161353ebe312118000b181037e32420dd11528fc75cf342a15c0300a5209aae062a25d70c243bc56a02ca4ce94401ac4e09fb2aa554b13294c7a8eb9152238a6ca4ae1980c6a5d683035ae39833, 0x22aa42e062ac522a475cf309027dde2b5066679fe9ab31e2331863217a8cf17df138e0cc005c0c54324dfe1dc3e2885eb9c3f40ac460ae11800008c3b15c0018433f60f57eb130cb818a6ca590ae75e596b20b2cccad008c, 0x4401ac4e1631523ae79a9626401a531ea3ae446e062ac53656ca4ae0676f82988d2402e22d2a42580d4c0d4b06229dec56d35ab7662033000040208570163251fdc325c6fee894942a029354e94401ac4e1b32c601a531ea, 0x37f744a4a150149aa74a200d6270b18a91d73cd4b132366456e0629b292b8199b9073345be8ff6a807091b3307c06dcf38e302b770e85f8e74070d05649a514e3833000040208570163251fdc325c6fee894942a029354e9, 0x7200cc0030867f57d838a70009c429819372569ad0b51ab709d1350c6206c460000201042b80b1928fee192e37f744a4a150149aa74a200d62701983b4e204c645ee0360670ee2fc34898198000201042b80b1928fee192e, 0x3ae02805a7346f3a42b8000206fc64841ba23ac54a3f42b70cb194925d3cc2b80a0169a8c19159d28803589c0660f4090550a69c4243bc1197d6fa2266db86b0ee4129606db637a73d7a6b71bc4cc82f036030cae705382b, 0x7228c71c875dc0501228803841812000b75623288082cb6da2706b00155ea6e640ae000102ba424def55930884ee019800082854b194925c040649bfba20cc14857014018f526a94c0a4002910ba094fe1a40ef39475829, 0xcba7bc5158a3e20900001019370cdf92e8580a6c49f20ae090989451380900001181e2700020a020326e19bf25d0b029a4fc3a06f20829ca2602c4a3f319048dd9a8cd6db1c54ce0d61d89802007ae06fe1b9048090002b6, 0xaae0538e720480030d0530e69c44e03d1188985b8000769c4098c8bdc06c0ce1dc5e89b0d09c0018772081b048d680a6197397483b1740480030e81bc8204064dc337e4ba16029b136201263a0295b8213546f2e7538e68, 0x17a020c1980b10524dc8399a228c7fb7d0a248c0e22873c930632a28b013c1884f000045e404f00004064a15053946e19bf25d0b019980b136211f8530498c30d04f16f8bb1920a3e415cc64123766a335b8a8841ac9803d, 0x8580cc1201213813c4684f0001ccaa88d11a0031801019370cdf92e85810414e51010a58c1980b128ff191f20af5882793081b4dc5b69548b1e0278000536271801019370cdf92e8587c82be28c658b90ae510660900909c, 0x37904649bf0769c42439d7781d815b9c09e000080c942a0a728dc337e4ba160333016251f82402427027e1dc8387f002b10362f5c539c37276ef8814261781a707e81b4dd335b3350dc0120000203250a829ca370cdf92e, 0xb863a8650a69b119c04965b104040063011a82b1761a0769c44e17050a0f5c0e7216e0005b88d02427046800c3b9040dde909e157000bd1aa6e40a07e1f80030e81bbd3906c4d880ab800513543727c5bcd8a3de3540061d, 0x8aa88024bf586514002e2bfa8289892e381884f4e7c8cf3b404e6ed119d8c8420ce37c3103d10541155100497eb0c98800c46a709880014c328755c303d7c880b0241e2a4d342029161b4580a217a321851227059094000, 0x376b889894928a5543fc67090f5434a9885989c98800012554528e9193354aa800ced9b804ae28599c4df80d9c3692aa595016a54c548b9c7724d89550017f5051c0c427a73e4679da0273767632136210671c417c1e882a, 0x28cdcf0d131b11946c48fe0621a54c66b2ab093108af8603f800671ca2838a2c4cb48554000c937f945365a315f0b0755de28b290a2800ca2021378771926ff0842c00fa934113e28a0002fdfd7104a071e31038519b9373, 0x2aa002a6555cde672091840000463017800055497e1baa107ed705d8ab022675b700c55400588ca202018c478b2521861e959b5328902a090a4dd8bbca4a6fcaa800b135af0dd50ad048c988000bf7f5c41281c78cb1881c, 0x5276db371782a4866094f1cc85e000178a2d990b64122f00003b949b599440466b41daa60466e2f0579e5acdcc9363144125265b68b1840007c8ae8922aa1dca4dacb1194404031cd683b54c4c2f0174c202a7a2122f84d8, 0x2ca018001bb2627c80306b348700f4ced00c0030d15d3778c8f9155308019549fc3036db3745959a5e289006000a442e9fc34965328e1b691124919813020031915e7967a566dae9b05e32892f8103dedbc6400c0180066b, 0xce000e6e0560018c05b85517a2371962e3720e668e24147828ea37d69a1440e6316f4e79d527f0bedc4e39a8006018358000bf7f5c41281c78c40e632414301af0c228cdc9b98fe00c0180000614a3241829829115632588, 0x8204064a3f42b70c971bf8580cc120fcc602371763216e1545e86b2610369b8b6351aac2b5bebe38bce38240018771809c0539447b041527624080c947e0e668b543a8df5a681c6f4e79c727f0be15b191c76e26a29b930, 0x48a2acd436129600014e5101060ec484142b70c970101926fc1e8120aa14d3888c0917d6fa226778db70d61dc8252c0db6cc78deab71bc4cd8e505e033d67c9ce63b8c40adc854d60e3f80069c94c3e07e000053944c0589, 0xa6e15800029ca20205da20b136207f09c0ac06c5ede9190d53180146f2890516680fc7bcf8d8a0ac0004e029ca2021105fb1766cec48101928fcdfe1dc60158dc92b5db7c6f715fccb4dca5eabb7c63cba977c5e71c2b000, 0x28409c960350aa758aa84878285ce546c296002d8cbb2aa000100ec5a0b4e3094b0000a7288083066010adc329204064a4c18d1687f0000820a72880852c60c080c947e6fcfe93c11e6cc5dc34248158102ba424dec986ab, 0x1928fd0adc325c6fc4e6705a74deb689a48ab52df5eb09027c5ebbcc3a0a81f85150a5dc00029ca2020c1841b864b8080c937e0f4090550a62313884844cef30d3907241f4aa8007276271551f04d8a6c42c19753056a14b, 0xc0f951aa01b29600014e510102ecd9d89b10104080c947e856e192e37e4b01abba2aa270bb9d7cdd4dd22a10b7c63c2409f7785e31863217a8cf17df138e5540009c1926ff0ee1f17ae705702b2f000014d89ca362020810, 0x6ca0f055d37cd79c0aa8000539440418325c524b18411f8a589e08f176040df8c93fa6ce1a1241fc099c9e2ac523d9105fb0ac6c94823f86c856e1c5a297464aa97a040ae9090486f6ef0143c126a6ae8246c5bc72dbb85c, 0x1870bb81b6a17810942d18261319a8a1c8d90608005740803a37a69c6dcc2000036d42f00206a8848bd5eb2ee829a3181c4d86544c1e73e390bb800574082f8b4e4c66b0c0800c0e170bb8000400a6c4e510203251fe66, 0x9027dde178c601cf190bd8f00a98791f0000a7288081766cec48410203251fa15b864b8df89c2bf4dd22dbe09027dde178c602f41f85150a640000120aa14c5a97030c00010212c385572a289036305b23506a8606f0155, 0x1926fd22a44b7c63c2409f7785e31863217a8cf17df138e52c00029ca2020c192e29258c208fc52c4f0478bb0206fc649fd3670d0920fe7276271551f04d8a5105fb3008fd0adc345052c8f9232aa6184e15f3214dd22dbe, 0x7260988fbe432852c102ba4894df384ba1fa4c82b000053944040bb082a58c1a9330052c1e8120aa23138df544d2764fe1a724cd320c9c29600014e510102ecd9d89b10104080c947e856e192e2974df376703ae52c0009c, 0x6dadcc82a664c6d59c55b85debc2da3ae6c8388070006a0d16fcb9973ed50803641c86b081b7420aea07135601c038000410539440429630604064a3f86d6210a9632924b8dfa901f87f49e05611e6cd100bb8684907f629, 0x7d781a737908987c5102b6d0d68afdb341208802802715858e31055849967b38d61a570f791d120fbc11000bbf6c40280500176ed8022044000102126b18731ab6585a06c60c3a512d42f8b4e01c3880035068b7900764b, 0x37276c95aed2b4d39bc83f4c6b001534d6e0268221bb004011c52c41f92ea79eab1f800328d885a0b4e9c1045b23f0000531c42704f81037e4bae18c9082121de23f0530dac42152c606c5eb50bd2321aa624c618e80a5eb, 0xb863242084877885526651300020c18c61b28fe1b16329208b0ee2fc601cf191c76af4787e4d1c48e7b051d46fad34228e83c098d42e73744dc5c402a54450181004ce0b0e798730002704fe1dc601cf1962f38e932c49bf, 0x6f5869b63816dadc90661d3766f6f601b73180ef4976739114c602b0aec74f958a1583bf084ba07c0002b5a2053620038fe225626889141c427039df10721cc00029b1215a888071fc45029da2b104487109c13e040df92e, 0x5807bf55a635671d4b70447a41cc0013429f0942b000ca20216e2d957c41020800053944c00101928fe1b589b101050adc32c64b8df856a23688038fe224450298487783883983d0aa619388b51186e41f226c5c82afadf4, 0x86d624b19300e78bc13dbe0a66a0774739e6b94398002618c05b85517a82b1962e053944398399a3890e39d46fad368f1e04c66d9cf3716fc500398002618c05b85517b8cb17029b1004064a3f3b64ad76df137cd39bc9c7, 0x89d3b4f48fe0002d4758ef0d3622c51652383dc7e162290e80fe4898ce3f4003d28ed190228fc000174d18f7d2ef56338481ee000528c90600954c148b11190b28b50018c05b85517a0a50a82407c9a803e5130004064a3f, 0xba17efeb881f8f488e02aa98c311e0897fe450005880623dc7e31c23962889000cdc4bf2890020800080293d0e1de8952959a4000066b2005490cc129b93c57510000145a9796c5d5048800002c4520fe520ced94404489, 0x6e37f5c40c228cdc8aeb736d26ec989f21fa3f88211f015944059113d586ea81ec22ba9a0fc264d42d4003710bf7f5c40c2c3438f1881c28cdc8ae9046e6da480112c3754352c1f22824818d5a054ef0245f01135108f800, 0x17a1ccebad0a08879c79bb0736f8e3e2f0e60002adf10720e40063016e1545ee32c5c09014d89b861ccdc8399a389051e0a1fe751beb4d0a207318b7a73cea93f85f6e271cd400316a1cc000b5c3417c71e310398c90535e, 0x4084ae90fe73ea27336560782ae354dbce01cc00020424decbd61ac618bf2f01b2ee389a8652bdc6107f000c658c31701037e0a50a82407c9a803a4cca2600648083063186c8412924bae1a59b448fe1b5882c69d05b855, 0x18c3642094925d70d2ca7ba23626c41630e6234102126f63f93ad361d99507161c2ee3b839800cccd69bb83c1563ba6d8fe0018c0081bf0528541203e4d401d266513003240418318c36420949b864b82b2594f762717073, 0xc3334ac4b9d7529c71b8ee0723b0110220018740de411fc9d29b11f029865ce1740ec0500035a6ee3b88f800c823fae96191fc0030e81bc83749ce5e9c3e1d938b9d208000081bf0528541203e4d401d2665130032404183, 0xe9332898001060d3d92eb86964081bf1923186c8410299053a536044d5009055adc14db417041451077b81b14b5c0a00042a0a41203e4d401d261490206ff28980192020c18c61b2104b1d88b449d29b073c3a06c82042, 0x51d0022000040649bf25c524b1dc342a8fc14e51b120221b1803060901f26a00e930632591b210439e1d0364130c8420280810937b2ef9741e0ee1574040a0000e78740d904085864a4963053622c482407c855355a2, 0x27c1cc001bf19307c208001926fc579e48680f8000100494e01f62a00e3e22d0d416736c1200051950e6d9c029a0f8000100480a403a8c29b50ce0024000050080c937ea413521d5233c34502900136e80a8c52201d35024, 0x200904aacc0e6a326dd154b2690e04679d8530120002098673361d036d40102126f77802165d0799066917a6a85dde7636be2d3ac60eeca39ac041017148ab0b65cca17aaf76582ba040649bf7260988c03e0820ac57390, 0xed36cd58b384a1d8001cb1a90943b000028040d21c03a319ca552894ea30e5e2a0e600082619c3a06c21212cba081bd9771dd999a85e00799066917a6a8f3b1b5f169d63080e16cb8de504b8a454e00eadeecb17a932014, 0x858666938a9b74552a94aa8ef54498d90001dc080c9b80ca81bb1018c00082619c3a06c21212cba081bd9771dd999a85e00799066917a6a8f3b1b5f169d63080b79412e2915380574040120730eca312ccdb04800314e2a, 0x1926fdc982623113c158ae7204f8570002f40810937b209874bb81b6a17830c842cba0f320cd26a8f3b1b5f169d630776660481dcaf1016f2825c522a7000506362a1b2148e58d4782700e8cef94e5286c800c838740d904, 0x481dcaf3b11b36232880841c9bc5728c9b7455161aa8e04c0a658a120ff86987bd0609000104c3399b0e81b6a00810937bbc010b2e83cc83348bd3542eef3b1b5f169d63077651cd6021c522ac2d973285eabdd960ae810, 0x192120af5f011550cd229138672c6a2691b23f8000118823640028c42d36c570002098670e81b08484b2e8206f65dc776666a17801e6419a45e9aa3cec6d7c5a758c202de504b8a454e030b65cbdd962f5264028040649bf, 0x797a8106419a45e9aa37b2eef3b1b5eecb0575c501402032548a3d05670c8f8000204130ce66c3a06da8020424deef0042cba0f320cd22f4d50bbbcec6d7c5a758c15d8a880b79412e2915380c2d973285eabdd960ae814, 0x3801ee760d90005e882619c3a06c21212cba0f333350040deef06419a4d50bbbcec6d7c5a758c1dc4c480deecb0606f538a4c8c30a00360a551d8e89334a0d8003b679a544a00001a82ce6d931001874826190361090965d, 0x3037a80a01019209057629c543f9d891f2620d86c852396501e087b04800082619c3a06c21212cba081bd9771dd999a85e00799066917a6a8f3b1b5f169d63080e16cb8de504b8a454e00eae504c8aea6da1835751c6cb1d, 0x2037aaf76582bae29320140203242415ebe022aa2a9123e70d8e8930ba9adfc8520005a4a862906c00082619c3a06c21212cba081bd9771dd999a85e00799066917a6a8f3b1b5f169d63080b79412e2915380c2d972f7658, 0x280175ae4f72606be5e852000050081bf28119e76130299284a0000020324dfcf09120dca0000028040649c31b21e4988000230706c8002098670e81b08484b2e8206f65dc776666a17801e6419a45e9aa3cec6d7c5a758c, 0x48148798f5c54090000200480d882619ccd8740db50424deef0042cba0f320cd22f4d50bbbcec6d7c5a758c202040648140a4ec48f8eec2d971bca097148a9c01d5bd57bb2c15d4c86fddb06a0c58a6e032a5b2c4098b0c, 0x4962475904c3399b0e81b6a0849bdde00859741e6419a45e9aa17779d8daf8b4eb18406f55eecb05770b37902804064e29c541a87aae176d640af08a3f21dcd229138636612a690a400082619c3a06c21212cba081bd977, 0xe6964570000495aeb45891d608082619ccd8740db50424deef0042cba0f320cd22f4d50bbbcec6d7c5a758c2037b80a0101926fc1b052b80ca879ad957c31b35b101624542ea4c07d3de2da594681a8af3d60a400010036, 0xad17b95d0101923d03b0fe23e1d800010192051d891f2f58740d8206a84130c8429a4849bd97779c1132e83cbd59071b5eecb0575a85e0302e293202b05070c0130c4d1005e68b323e000570760e61d8000105182b8634db, 0x15d8a43b0772bcec42255e3dec718d0fe0b6be4e1af7cc8c5ab1d5f60e0900007b5995047f0002f44130c820424def0e81b084d51bca09c83349c53502eef3b1b5f169c8a9c0666bc19741e58c202092c48eb0a42bb1556b, 0x21713a180af0ec0000a0101926fe0423b81b0c2e50520004130c820424def0e81b084d51bca09c83349c53502f45dde7636be2d3915380cba0f2f55eecb0576f0616cb8ae80a01019399ac61010494d2c4d6b1d75a2a5852]
private def sub_c_0_5 : List Nat := [0x15d9c6c29400159474587600170c3b01ece3616f94201d442e180af27103498e8c0132b8a0000b105965268441c4c400076be407907a13ca36240413d21613486c3077a4e015c1027c562110ae0017c80f14884083f28808, 0x31519b4ac7737f0c0d78ae00093c2c8094d8a74f098715d48d8832ac5452ca7be3494eb1709fa65d32c570008df1dd4ca34b831a4a7800a4948d22a44ad752eb414b00061cf0a9d54090cc546f15c000530ca1d570c0f076, 0x1766cc9c06385218c003bd27a0ac378000b29b004589b11446d100753e904c448e29e60cb918b2ab5b533a459be3e837aa576e2282c80055aa58c183a926554000084f71b09b13a8ee53c0005949f9c404a6c15cce950243, 0xcf9090a4e78aa8121e004db128a73f80b0b200127876d259c457588b1259426a4a0b366437e210c70902c800ca20202e87737e52631a965269bd0726a0c65caff5185c818c006510101743b9bf29318d4b2934de83a3348b, 0x15c002f901e21878e180ae0000810937b209874bb8eabe047c3b0003966b49ac680c600127e195159403b15d0b283d09d8909a18c976210f79f20413d298f2aa6573114bc6ba0590010f9e008a0c6001278760b2294748c9, 0xc6d7c5a722a7017830b65cca19741e5eabdd960aeaba028040649bfba210c631302958a7150fe84018e53876a035050c0b315c3e88f88a386366bd26b2a3532bcb1129e00008c441f4002f901e15d58aca9e521c2bc85c34, 0xc82410216199a45e9aa2126f65dde7636be2d395d38a43094ec158463ac72c515c000324df8ea572b22160af3c92a4ad00002032527930b6c404aa8000ee09082619040849bde1d036109aa3794139066938a6a05e8bbbce, 0x484130ce1d0361090965d0419066917a6a8decbbbcec6d7bb2c350be2d381e5ea5740500815c2b5406a09ab4a7aba53d846b85318e58a2b80031514f0ee090080c937e572808ea0ed0b35715c0018a6c4d88c3a06da8020, 0x10228000621c364221e18f000526e041a2f902114986000298655c38d05e0005c0012528ba4273e69b8e720ec472b875174000026e014a4d8930ab1ceb6457e1001e2e8002e01f315f0f0af800c5253f288084de83ac4077, 0x140690971c015e6410794a3525f23840814a2800041a8ce330d4800b81161261569586400058831f702add4ba7988e1643c849470528e91924d107c6483458cc04ba9411cd1a0b6cf4a4e25523a4828245a9904e1a5dcbc0, 0x2f10b0c341a14a3a464d1c848158b198054883e5d4a04682da3567a52712a91d24970ee5e008209009c0ec8c14035c0d48b0e4a85d681a001740c28a0001702c40a038269897d500ad069d04ce14a3262a856001620c7dc0, 0xf006c4e8724802827a3a6732a7a49b31b3969d9ead1b37368bf25e8dc2500009d0d8b4e7d354a92e75c5a221400031409d088900390000345d0af98f878618d212e3210690797c8e1020528560005d2e01082686a8e4a6e, 0x41f7163f467459351460817b33080d000b86328534671294f2a5d5b102f543484d04e204000ea1942980f40d2c5352e1c67a4948ef91488412e1e1bbd7aa20817628a691444089421d5e227a772f4a8d7b33eaa56682dd7d, 0x1446c4ba64ea5eaf5da2b116958758a6309e9d2cb941482db1b866c840c2b00084f0812601e0017002b01ebe442e1801a270068005c00ad7c80f10b8602bce61afb863a8650a60345d19540d2c4520be5ae975081076a9, 0x4d6694e181e0017000d008b13622181383e66bc5795f1943aae190d03d13a06c100c04f8ac17207462cbd4227c95b42ea975185e09d682a23688c4493d06595ccb753fcba663ad174c9d6150dc1bb8702b28974ad907c81a, 0x9082619040849bde1d036109aa3794139066938a6a05e8bbbcec6d7c5a722a7019741e5eabdd960aede0c2d97132014020324df87729f946c480841c9bcaa95a2b9405160b03551c0a281a98853085e6bd5c1eea604d, 0x8602d86b0f6cd72f426aa35821bc14d140de0008261d1926fd640d39bcc76f406f0de0000a010192a302b40810215800010519627288141926fe161c00f69b85796a86093335d1394e136f814c794204000ea15ca34a6856, 0xcb06041e5ea4c8ae8080c937f946c48082aa15b148077261be160a61d55042b000020a40bd020424dec82619c3a06c213546f282720cd2714d40bbbcec6d7c5a722a700090aade0c2d9732865d078990649bf348700579e4, 0xc2d9732865d0797aaf76582baaeb14e2a1fc18e53876a032b90c0b315c3e88f88a386366bd26b2a3532bcb110de0000f024209864102126f78740d8426a8de504e419a4e29a817a2eef3b1b5f169c8a9c05e0c2d9732edee, 0x8604e20813e2b10882b0000480810937b020324df81e0ad7442193029508037dc054c07800024040849bd8560864c0080c937e52a1001e028d22e8904c338740d8426a8de504e419a4e29a817a2eef3b1b5f169c8a9c05e0, 0x21415800024209864102126f78740d8426a8de504e419a4e29a817a2eef3b1b5f169c8a9c065d0280406481ece010e04651b12298aab5c0ac078005f21956232880821615a181652710342b0004fa0c34b8ea2164366c0ce, 0xbdd9615d38a048de504df169c8a9c018103c16755e50028040649bfb11946c480848e9286693d51815b385470df0b0e00afa870c2f809523c0ac3cd997925304858a0ac000650eaa861bc0001051805064c0819443485c90, 0xabcc592247b102002a5d68ad78c30ee3a2903a8b1866598ec415d5c63a24d253fe3488f4e3076000324d30a9d24298650eab865034580a0de00320e1d036410216199a45e810354424decbbbcec6cd42f0616cb99741e5ea, 0xac0400f20f0df9c10937b575aac64824ce26fe10641c3a06c82042c33348bd3542eef3b1b350bc185b2e65d0797aaf7658714de504df169c8a9c01810b3941325f636c052161a43277c03b3d10880ae3893d3cc9297bbe3, 0x19a3d95f4bd0de000750ae974afb14ae00ad622c22470ac0007568c95c15800024209864102126f78740d8426a8de504e419a4e29a817a2eef3b1b5f169c8a9c065d5740400f6ab0ac83c37e701023ab460ae95c07800020, 0x6a17830b65ccba0f2f55eecb0ae9c50246f2826f8b4e454e00c0859d5607b28264bec6d80a0101926fc2b42c3481bd079938419c6f80767a211015c7127a799252f77c75798b2448f6158000c937f62328d8948e2bd25430, 0x5e62500001402170005651b2b8a94818724106e348ba102000579e3b2a1bc00014020325279302030202c8000484130ce1d0361090965d040ded5d6ab0a59c02b0560019070e81b20810b0ccd22f4081aa2126f65dde7636, 0x40849bd904c338740d842cba0902905603c0d9aa3794139066938a6a05e8bbbcec6d7c5a722a7000f2f55eecb05770b014020324dfc2c34870037c301023db35cbd57d8a71506a1eab8431bc376d6402684e115578e18d9, 0x424def0e81b084d51bca09c83349c53502f45dde7636be2d3915380cba0f00a0101926fc2909414c3287510115d2e95f629c541a87a86378613450589ce25280f000b876145304d09d4d2af10c0890c1e8dca104ecc50000, 0xb200335da6c422be180590000482a8536b45c02b0006b4dfdc00124188244e66804800320e1d036410216199a4e29a817a040849bd9776a9975e7379c6c826f8b4e454e00120560b21480f67003c0002b01e0484130c820, 0xc3a06c213546f37d958cd2714d432a87469c999b80c8ce205314e2a0c64821392c06af0ddb04d09c20aaf3d30880d40011e320204000101926fe161c03499bae05951038a7151202584d61386a0001666c5952a83605c4dc, 0x36410213546f37db2081e138ac70ccd2714d432a87469c999b83a90fd9c337014020324dfc2c34870037c300b21a85b5a34d883840e29c540d431e284f929e2c0f506a000080c937f9048261903c2703f42c0df0c0e01a4, 0x22184314e2aa820d9702e192d641470350018740d9041926fc2c82b77a1342755e0c6000010055841640061d036d5082042c3334b2081e1398030b67019004064e6ece26fe10035203778503bd0880ac010055840d40061d, 0x5600802ac297a3d8aa59500a0030e81b03c32082619c8210a696556a8de6fb09c5620d4a3368714d403a34e4ca2883f1d571a99b006167539c0080c9cdd9c4dfc20bc0050530ca1d4406ef063088ef42684ea6962681685, 0x36d5082042c3334b2081e1398030b350caa1d1a73a90fd9c0640101939bb389bf8417800a035858690e006f8600166c4f30c6111d8bbd1141369a589ad620ae4d687a75285cafa7c00d40061d0364100a01037f7c1e8844, 0x208050080c98e21660a02b7a2ecc418810000d429e1d036d5082042c3334b2081e1398030b3a90fd9c0640101939bb389bf8410b0d206f860014354f316c9b2d18631361102c86a000050080c9762f4c41038c5018c0061d, 0x28002b28e8b0d400320e1d036410216199a4e29a801ecaa1d1a72666a8de6fb09cc018583f6701902f4080c9cdd9c4dfc20bc00501a8537063a0350a61d48ec575de861728408447a2ef5d988a10531a9a09306a0030e81b, 0x1a81a86a00084107d8806a000080c903d9bb389bf8418740d90408586669641138d5064670c001f9d4e1606a1aa161a43801be180051022d87b26cb472f4318440561640280002804005651d1620400014020298650ea, 0x216436181388204f8c5b331280000a0101926fe04043ca242e06c302701f800641c3a06c82042c333480f655714d400a0101926fc2b09c0e80145107e69d0202926514c14ceab8d0d410dae65101045c8590d4de83a27805, 0xcaa6e71209c024da40cdf5c80de9065ec25260b283817540f71b3722ece2b1c9bb44ce7b030a61943a84a0099b13cc25bbd0561944d80b14e62886b900ca000080c9ce26fc85a6c860aacc6203136000081bf19260b28808, 0x858666901ecaa6e71209c024da40cdf5c80de9065ec2526081ee366e489b1ce50702ea80a07ecdd08032c2c348700f49c3056ec5dedf00962426c166013628328000203240f07ecdd9c4dfc2000b9070e81b20810b0ccd2, 0xc838740d904085866696553738904e0126d2066fae406f4832f61293058d81ea26c720edd5014858690e01e93860add8bbdbe012c3f5893260244d800c3a06c82042c3334b208691275143f0000206fc028c9c838740d904, 0x1926fc32805c57020530ca10242e06c3027001400065c838740d9040858666901ecaa014dce24138049b4819beb901bd20cbd84a71c8101926fc4d8a61943a84a081d1802485cae8601bc02800020324df81ecdd08032805, 0x247539818940018740d9040858666964103d957200243e46e71209cca0e05d503dc6c066fab722ec049b4b7a4197b094b6d7146ec080c937e7bab156da4615cf213e3667b211c17b108c886d5f246c5981d4e0ca0000a010, 0xae20ad7d3bfabe2844a000bba67c4d800a475b40f641c3a06cdce24138410216199a595720650702ea81ee360337d5b9176024da5bd20cbd84a5b68247146ec02814020324dfc0825f620c5c1717708c2ea320c357f57316, 0x899040a90a10004100a0101926fc2e82b7a2efc430a0000328531a625e1604d80000a1970e81b20810b0ccd2c8207b2ae400487c8dce24139941c0baa07b8d80cdf56e45d8090101926feb156da4615c4a10d82e5604dc22, 0x86815c9c4121420005309400a19720e1d036410216199a407b2a9b9c48270093690337d72037a4197b09483b048040649bf21accc504222b0284d30b91420001827dd2e8552792faa119ede0ca172000080c9b119453b90b, 0x9bc36400010192052041c30aec1f3498b7203785d8fb2422e731c12d2a35c0026f2cf1605c80000a1970e81b20810b0ccd2c8207b2ae400487c8dce24139941c0baa07b8d80cdf56e45d8090101926fc4de5101042c868a1, 0x1926fe1a410270374000050203240a0a18104bf0e81b20810b0ccd2c8207b2ae400487c8dce24032de8998cdca2022c466e0ca273283817540f71b5f56e45d9130121bc2ec7d92117398c6caae0c3131070dc0003587b0b6, 0x1280000f641c3a06cdce24138410216199a595720650702ea81ee360337d5b9176024da5bd20cbd84a513005048050080c937e7c8328941430233712f2676232880819a35c6e3333163748f0b9844281260778b025000010, 0x901dd48aa9a8b4482ebf8068250006412098670e81b08407a69655048050080c900a2502b1301390206a89b00a00002e41c3a06c82042c333480f655020324dce40c48eab1b650138065c083d0257d5b91761296249b92f, 0x563349c5350caa1d1a72666e178300616206995d48c817a050080c937f4d2b5d68a967beaf0447637c04508238cbe98d0947063a1b38a00bad7135aa90b6fef37894000a4524cd8140000455f0c3a06c82042c3334b2095e, 0x9ca33054b546f37d958b8a6a01d1a72666e178300616206ea4640bd028040649bf0bad711e9c6056ec5e95f01261faba048092e0e0c0e83ded9ead26b128002a80059ca330758a9c3a06c82042c320782b3546f37db2089c, 0x714d432a87469c999b83a904802805a904604554b26fd4cd98d9c6f2df37d641b835b3116f2ddada280000059ca2a4080c937f5404a41fd4a02c8a9ecd4c25000104c320782b64113828b0e81b08534b2a8241287c6a8005, 0x28040649bf1282802eb5c0ee6911e9c6056ec5e95f09493181a094000014548145233be380a01cea4d0d8a0000040649bf00a05148cef9e031b156293802a6380949ca3af0e81b20810b0c81e0acd51bcdf6c8227158cd2, 0x1926ff445f00ecef02202b8e2164e330d9f12d98e0a10019070e81b20810b0ccd2714324df8773488f7441c6be00adde0a0000016728eb1538740d9040858640f0566a8de6fb641138ac66938a6a19543a34e4ccdc1d48bd, 0x15299504e00c2c3200a0c937f7c03b3bc0880ae3885938cc367c090638fbc3b0000218740f104c321584e0bd036109aa3a96f37db20ab19a4e29a86550e8d393337000a3ac664e51299b85005d2602a532a09c0185864014, 0x190050649bf1421da5d4d8172ec44502d0939dce354b8e22418e2fa7d21240061d0364102202b0b22e400010c3a078826190ac2705e81b084d51d4b79bed90558cd2714d432a87469c999b80051d633272894cdc2802e930, 0x69c999b8600c2cea4640bd048050080c937e280249c00df362f83b11732f55c954b2a12400010c3a078826190ac2705e81b084d51d4b79bed90558cd2714d432a87469c999b80051d633272894cdc2802e93015282700616, 0x6a8ea4758a9198a44e04d8be0ec4226419a59541206f1382f5c51bf015654058a752061caa1153c8b2268469844871186380ec0000f094cdc4c002ce51983ac54e1d036410216190acd51bcdf6c8227158cd2714d432a874, 0x83e854e8e2215f3c34bcef1983ac8894aa25286565bf2c429c848d7000a4d0f956a5029c000304fb3c10a8ea216280688afd58020e8c309ca2840027d061a5d0a8db175a2850000c3a06c0f0c80203240a0059ca41021619, 0xa48ce850a9a52061d60a798d2edcd92300fb2aa699594c31dc06000a4749103a05b542840027d0602860f8af9e1a5d0ae223a235c6dc3088e370924050180300010b2c53f5d017c23c6a46e00081111ca50db0009f4180a1, 0xa78488c5c100b2000028eb0206fc0f094cdc4c024ca1523394660a9c3a06c82042c32159aa379bed9044e2b19a4e29a86550e8d3933370c01859d48a21902f41201419270037cd8b932b2f83b10881643b20e4322c406523, 0x95c022c5e7a526a5a458590000496d5945725420d8f504e350798592c45233b48901001e49ea95214342c800024b6aca16c7c94f0c5e282a106c788f3ce10402cd2333a2ec9794a22b9c705da691a2be180590005416d41b, 0x1602004930295a359d1119ca33054987cecc419562ad2f07d07679958ae43b2865b67d6620760004c3156290b21d83b000a03310599358361d8000122a106c7a827ce0b69f2628a79650c596c572164528c90619f0a4198, 0x1254881037e016728c901907f2081e2098642b09c5622530e81b08534b2a8246a8de6fb38a6a01d1a72666e0ea43b0370149bc8ac22367a78c529030f1bd185947d7657371304ca28ae4cac8ee2e10d05371a7543e800, 0xed6343b0003e87cec7d8e65c1d8002c15214666fa1d0920030e81b20810b0c81e0acd51bcdf6c8227158cd2714d432a87469c999b83a9144014120101926fe72894092a440641f0ec0deca07d14280006000b2b659010a1, 0xa3ea4160a79a28255642b908934050be4328daeb22c2672dbc62800c536211405b5852c18e583ab0c805080018a9b84a00037f28728a6c011620648af3992ad37a0ed3da744213e2e462ef43e40921d803e830fa000fa1f3, 0x4f34504aac8572112680a17c8651b5d64584ce5b78a1000078826190ac27320e1d03610a696550480306ae51011626c43546f282700616752288640bd028040649bfcdd9c25087d95883a784abd5a1ecf2094c5401dc9826, 0x958284770f05aeda0a34b0b155cea60cf5e561146156a5c2840001e2098642b09cc838740d8429a59541200c1aa040dfcacca2020f26ae1441ef569c0b13621aa3794138030b3a91902f40a0949438a803b9304d47d482c1, 0x6a01d1a72666e0ea6f000502963233bd519d7c0f3eafd6235c005891dcb5c29b68b1475467b8d8ce0d46a000c824130ce1d0361080f4d2caa0902b09c1441ec060d5b13945aa379bec82700616752ac464350bc0014081bf, 0xa0900a1c00f7ab8508311a835c298db3ab629c6b1d06b1c1eac7fbe0228f3574a9a16d172f13715f4508000a6da0ea8cf71b19c1a8db0003154881e2098642b09cc838740d8429a59541200c1ab62728b546f37d958b8a, 0x3610a69655048356c48530903506d8dcb14c746a000c3a06c82042c3334af808a98c370000ab06a14dc69d51ae00062a91019626c4641c3a06c82042c33349c535003d9542b07469c995333546f37d84e600c2cea4510c8, 0x14200062a9103c4130c8561399070e81b08534b2a824018356c4d886a8de6fb2b1714d403a34e4ccdc132e00c2cea4510c817a0140a01037e0c46bbd5be02286a0ee1b92e98ee10b038a8231fa5c332462800c824130ce1d, 0x37e28457dca39831655a6f41da7b4e88427c5caf451894636424d1100eaf8f9e831dc0046a4c70020013e830842d6a289ff1a8002ee0010020000f104c321584e641c3a06c214d2caa090060d5ca2040df8a118b2b255a0e, 0x7be22aba54d5e82840000cca26bee50010bb9070e81b20810b0ccd2714d400f6550ac1d1a72666a8de6fb0c802011015c79aaece45080003c4130c8561399070e81b08534b2a82401835728808b12d5300616752014080c9, 0x37e371e882b173300628002098640f056c822705161d03610a6965504814cea8c86a8de6fb2b128c03328a0e0ee7300085d1ab626c438a6a01d1a72666e082700616bc00140a6701e01a0adb5ca6092866a4c3e72dc50bd1, 0x18356c4b546f37d958b8a6a01d1a72666e09970061675232002814020324df8536d028462a4a126c76c50d319e3688095e172ec4508000021740f104c321584e641c3a06c214d2caa090060d56a98030b3a91902f40a010, 0x480306ad89b10d51bcdf6562e29a807469c999b8265c01859d48a2bc0014081bf0ee286c60ee18a24d8ed8a1a6c706d6101a98aac09fa14200341cc4c53611700d40001dc0085d03c4130c8561399070e81b08534b2a824, 0xce02991eca438c254158a10000042e81e2098642b09cc838740d8429a59541200c1ab625c53500e8d3932b54c01859d48148e19c062ca4126c74698dc00162456a4a19a36c000010ba078826190ac27320e1d03610a69655, 0x20324df87714caa51e9c6056ec44aca4ce03b8340537a41206db061e20000085d03c4130c8561399070e81b08534b2a82401835728b546f37d958b8a6a01d1a72666e0ea45ede000a050080c937f728d78a14fc36e398dc, 0x36410216199a4e29a801ecaa1583a34e4ccd51bcdf6190050080440571c6a6857aae901800f30000042e81e2098642b09cc838740d8429a59541200c1ab94404589b10d51bcdf6562e29a807469c999b83a917b78002814, 0x3c40085d019626c461d0364102161903c159aa379bed9044e2b19a4e29a86550e8d3933370c01858510c8bc0014120140202ac56a4a1b614ca30c5518930eae700d056e970f37a2f7c4554dae8bd06280000217720e1d, 0x290324dfa6a5823d46f1d0593040fe9729543140000103c4130c8561399070e81b08534b2a82401835728808b10050080c937e284788c56b83733826f41cd2e540f6572b265d6101ea01c508005829a864932bfc3ee080f5, 0x57d2f45c800142690008146b807806651b104130c856ce0d2f20e1d03610a696550481bce005d138355aa600c2cea46401037ea41350dc4b92f45cac17a3452f80b90001772880837e9bd074a81ecae4628da1b800328808, 0x69c999b826541228af0005028040509a43801ec5c8ab15a9286d8531e6a312626e3aaf465b88aae8cbd2bcee0f600320904c338740d84203d34b2a8241421bcd20010ac270060d5ca2050081bf6b99c05c8074989ba53ad9, 0x9a59541238a6a0050080c937e1584e35417a1d1588a26f2d3afb2664cadc006588b120042e87bcdc0c46b9396b8f48d223d056718008000021740f104c321584e641c3a06c214d2caa090060d5b12d51bcdf6562e29a8074, 0x24da40cdf5c80de9065ec2526fc0a35c34848c3be50702ea81ee366e45d9130247146eec46510100c45e2377a44e0b6152057984e1c2360f58dc8669cc83ed3be28cc68a08124c2430940600000b90482619c3a06c2101e, 0x337d72037a4197b0949bf2475a31b03d44d94012014386c30450a1ab87c81a31d7dc28400031ba77550a0573e4c75f70a10006903ba8c46a9312cc6a0f6000080c900207b3705d2739070e81b20810b0ccd2caa6e71209c, 0x36004dce24138410216199a595720650702ea81ee360337d5b9176048e28dd8050280406485d6b85ac9c9a40183303de29c542841584f762f4af808a0fc0300001019200720e1d036410216199a407b2a9b9c4827009369, 0xcdd9070e81b0026e71209c20810b0ccd2c6c050080c90960c633d4b19411dd8847000e71d6e1974613425d5b09600320e1d036078009b9c480ec8261908534b2abaa00a050085f009070803a90461a283f00003d9bb20e1d, 0x3d9b80a00c5231c320e1d036410216199a5954009b9c48270093690337d72037a4197b31b03d44ce7802e290fcf542583106811e33d3ca975704029b142475985765606597a498068002a5d3cab15397d8a10000314881e, 0x37e03148c700697019522c1cec40239c03c870af46ae3d00300001ecdc050062918e00d1160105191f8b4a8dc838740d904085866696550026e71209c024da40cdf5c80de9065ec252324dfc1f24631816d887aa0c423800, 0x83004054b8a427941a309c024da6c511c19aa3328808b124a5c0953754d400a0c937e39d162329b3562f82cc12aae5640755041e57caf4a142682dc0360811c004434320d00001ecdd9070e81b0026e71203b00a050080c9, 0x3d95400e40ca0d18dce24138049b4e360337d5b6b7a4197b05658a238335465880639440466e754050a90632ad1dc3cd130757c1f087e0019070e81b20810b0ccd20026e71b01ec48066fab6dcab901bd20cbd8014060ac, 0xca0d18dce24138049b4e360337d5b6b7a4197b05658a23833546589754e056b808cdc0f513024028703569e90de793574923875d2f40b418fac42387e963084b38d94b411c0001000a03054e41c3a06c82042c33349c5213, 0x1944df8c9d3390482619c3a06c214d2caa09210c5127080cf9c9ad062d051000020a30649bf0823a88590d1a328227a90052b055f167a2e1f8000101926fc0280c1539441a641c3a06c82042c33349c521303d95400e40, 0x1539070e81b20810b0ccd271484c0f655003903283463738904e0126d38d80cdf56dade9065ec1596288e0cdb12ea9c0ad7ca20233703d44c090080c937fa643f26fd3da74510f6a303ec5cc223dc40b418a200177e2a0b9, 0x285490cc780ae0ade8bd31042880001000a03054e41c3a06c82042c33349c521303d95400e40ca0d18dce24138049b4e360337d5b6b7a4197b05658a238335466511926fc238a241c55a780411d528289abe08e0000280c, 0x9a4e2909e6e0026e71209ccab903283817540f71b019beadc8bb0120486ec0a18c0ae0ade8bde104354000470ba014060a9ca39070e81b20810b0ccd271484c0f0013738904e655c81941c0baa07b8d80cdf56e45d8121bb, 0x924f985a047000014060a9ca23549c0470ba07ac4031c838740d9040858666938a4279b8009b9c6d8904e03d0328981d8140206fc2b82b7a222824082924f985a0d700011c2e81e00a03054d8806394720e1d03641021619, 0x1f64853bd18836a4e4849319611c000d70026e40f641c3a06f120191ab8a0cdac500a03054e5127011c2ed88062410216199a4e2909e36beadb72ae406f4832f60accdc2701ea26076050081bf056be9e8d58a9c22824083, 0xf420c0001000a03054e41c3a06c82042c33349c521303d95400e40ca0d18dce24138049b4e360337d5b6b7a4197b05658a238335466510116233703d44c050648a21aa4e0b6191cc235f1456212c11ea6b077219a4868de, 0xb14470668470ee298d2291468174419c305613c4ab060180000280c1539070e81b20810b0ccd271484c0f655003903283463738904e0126d38d80cdf56dade9065ec1596288e0cd08e8d6c4031cdc0504523e7baf86a7575, 0x14c48c3b80cc6cdb5cf6067540141584f7797c045087ae9060560ef1a5448660470019070e81b20810b0ccd20026e71b01ec48066fab6dcaa27009369c80de9065ec07a89b28346754015c5014020324060a915884f28808, 0x2ecdb5a339ec0c091c51bb2a601423d4d0af55d8623ec51654c62363365b0a9083aeeb5c8e53d08e000560ef23b42041800522174080c900269320e1d036410216199a407b2a9b9c48270093690337d72037a4197b0949bf, 0x1926fc531a452248eb456b08e7c849b1d10e70c15a6b7ce11c0061d618229f7087000040648013499070e81b20810b0ccd203d954dce24138049b4819beb901bd20cbd84a4df8a62475a2b5a910ba033283817540f71b372, 0x18a4654e56f9610232b092832c000c937ef95f3a6b9560b491ce5ca20210726f12c2880065101042c86c4f12c00320e1d036410216199a407b2a8013738904e0126d2066fae406f4832f6129ca0dfb1b03d44c0900a010, 0x9a59040f655003900121f208e033281b96f4831bf601c48270093690337d6f6129c6cdb41ea26702e7b0303b2a6ea802814020324df8a205620255caf1583bd8f8d394340f0862a19648c16a9b33d360fd9cb199251be0a2, 0xcaa007200243e4030dce36c48066fab6d6f4832f609c07a899cf60600a050080c937e2884b9c31d5396c46510116288590d1583bc65c109484f8c5ea614400328952271624f931d4d90a2c50ef19600049e1d03641021619, 0xb119440458a3c82b077b1f48c34e6c26c18e20c5d8fb1b2abb57094c52df2c2046928ac0690003c84a5b69b91926fc1f0d61ec2d841a8224d276aa9584d7088418009cb9440410b21a0f865800c3a06c82042c3334b2081e, 0xa24c511c01a42a4758cc1a7360510000299070e81b20810b0ccd20026e71b01ec482701e81944c0406480514432ce1e550481bce0093c807c82380cca0e05d55f56e45d9bd20c6fd80409369bd84a5b6b4673d818a99bf, 0xc333480f655003903281b96f4831bf601c48270093690337d6f612907ae05d5005020324df8a2b135ac548eb199396b4123381362762cc14400023e41c3a06c82042c333480f655003903281b96f4831bf601c48271c0baa, 0x54a34800047c838740d9040858666901ecaa004dce24138049b4819beb901bd20cbd84a71b03d44d941c0b467540140a0101926fc510ed238c758d589ad62a4664e5ad070c91af938016e6c2cc14400023e41c3a06c82042, 0x96234c0001000a32ce061dc8206c82042c333480f655003903283463738904e0126d2471c08ed1455d2a684707b8d80cdf56e48981dbaa028324548cc9de57a6c3b15982006905baa601185af4aec348002f1af244cc4af5, 0x8e031c5014020700696510103354626e1a75145a48e8d08611713a26d29d6e2e91680000828cca2020f200519790482619c3a06c2101e9a59541206f018004dce24076ea80a1bf12aae56402b983ab95f09449f454b3956, 0x8e03320e1d036078009b9c484102101437f23a5d683948af8f99aa41d1a146cac09e354000c937e3294d9231a6002a7d765e83480061dc8206c82042c333480f6550039032834600a6e71209c024da48e3811da28aba54d, 0x1ae3aaf82cc246ec5858800f354d78bf08026b83c80002000720e1d036078dce2420810b0ccd2caae784e0126d2066fae406f4832f612916828aa6d74ca0d180291c1a434dc08ed076092a28cc49f944668d51ae0000828c, 0x48040649bf1a648d85c181583be6c0cc49f944230d51ae002b9d4c5e22d0000a2ae953423e41c3a06c82042c333480f655003903281b96f4831bf601c48270093690337d6f6129702d19d5005714050080c937e4705a0d2, 0x4197b1cf6060760141238a0280420c0ac1df3606624f08d2394646892a9586d800c3b9040d9040858666901ecaa0072065068c6e71209c024da45154dae81e45a10f754e05660470337d5bd20cbd84a71b36d73d8181d805]
private def sub_c_0_6 : List Nat := [0x7654c02b8a028040649bfca2022c50463c82b077a8c4dc91a6c24f18e9b2470838d02ec7da1845c4d974ca708c00082619c838740d8429a407b2a801372eab1209cc81941c08a2a9b5d03c8b459811c066360337d5b6b7a, 0x70228aa6d740f22d16604700a35ce00461523ac664d808c0006b9c01b6c2ea5e412098670e81b08407a696550481bc009b97558904e640ca0e045154dae81e45a2cc08e030093690337d5bd20cbd84a71b36d6fcd19cf606, 0x6d2066fae406f4832f6129ca0e041dbaa73c0140a0101926fc5154dae81e45a2cc08c3488e8d0831628548eb9cb360af1c009eec491c1f10156257afbd4b6502300020986720e1d03610a6901ecaa004dcbaac4827320650, 0x8c7a44530c3738904e0126d20ef2863673c0152784b1a0355f70cd63a1e40004611411f20e1d036410216199a4004dce3603d8900cdf56dae280a080464f442780008e03320e1d036410216199a407b2a8013738904e012, 0x63020c0011d3322000004fc3a06c82042c3334b2081ecaa0072002408c7a4239b9c48270093690337d5bd20cbd84a71b36d73d8180281061a34ea70ac1df3603c8cc0f2002c4e51c3a06c82042c3334b2081ecaa00720024, 0x36410216199a59040f655003900120463d2c302380c3738904e0126d2066fab7a4197b094e366db941bf34673d818a9805020324df87910153aac0834d6be657d4f23962a7292383ebef52d940f200050d5e135531b5b47, 0x80153c482f9a782697db03ac8200000101920070e81b20810b0ccd2c8207b2ae40048118f49b9c48270093690337d5bd20cbd84a4df8791d448eb456b028229d882b83e13c0654eab12bd7d8657c8c0d384b30ca00027e1d, 0xcaa0072002408c7a44530c08e6e71209c024da40cdf56f4832f6129c6cdb41d9537540140a0101926fc278791d4ec49182b83e1945611d10154d7cb307c98a29e59462cd013815441da6659eb3d3a74815800ad15ada830b, 0x6e45d9bf6016da899cf6062a6d400a0c91583bc8e890800695eab1860262d8b390b543785d8fb1b3048b6152a7a1e4001e963a7c8498870ca000649bfb135ae72d6824613c006287619901d800c3a06c82042c3334b2081e, 0x6e45d80a0c922a4346f0bb1f6335d88d92421ea093b63221e80002b08d90482619c3a06c2101e9a595412001c81940080053738904e0126d2066fab7a4197b0949e909e196abaffcd215ecad62ab82282380c702ea81ee36, 0x6fd8071b03d44c54da8014193000d2bd561ac60c5d4eaeae403d310b54ca993e290f400015e412098670e81b08407a696550480072065008c040029b9c48270093690337d5bd20cbd84a4f484f0ca15eca88a702ea81ee36, 0x5fe15ecab817540f71b3722ec899c51bb1926fdc813e2b05ca116630ba630400000f20ac236412098670e81b08407a6965504800720650020014dce24138049b4819beade9065ec2527a427865aaebff34857ac557045047, 0x3d213c32857b2a0ec063817540f71b3722ecd186487a152022c50ed1002a06f0fb1b3048b61523374f43d00008c0af20904c338740d84203d34b2a8240039032801000a6e71209c024da40cdf56f4832f61293d213c32d57, 0xf20003c84608f9070e81b20810b0ccd203d95400e40ca06e5bd20c6fd8071209c024da5a30050f4472c51a51521e80007905790482619c3a06c2101e9a595412001c819402301000a6e71209c024da40cdf56f4832f6129, 0xba70a7804700004002801c838740d9040858666901ecaa6e71209c024da40cdf5c80de9065ec252090231e909eea83d069c6c12c3c82bca01942bd95ab811c0638107adc8bb346028324df91c0e3628549c250cd72786a5, 0x1003785d8fb1b3048b61523374f40080002001400e41c3a06c82042c333480f6553738904e0126d2066fae406f4832f6129048118f484f7541e834e360960af280650af6542380c7020f5b9176028324df8a950c77097ea5, 0x320005b855c60237170e3c68e70060000401545b80500004064e1dc824100de190853480f655048014009b9c81891bd3aac6d9404e019418e041e812beb7b1b4b722525d8060463d20ac1d84f0ca15eca87a0d21e423808, 0x1920c33d69029155005e7f09e002fe809d244ef3e0690fe12c00027c4cea576847000dc1b8a6308c000ddb706e29981d800073891bd1ba0380ac002126f609000005beb8d006019ba45e82001e000849bde351c406ee1350, 0x414d782fdfd710308a3373c3464cb1df059a13f49671cecf44329bf08a60a1002a54401161cbf658921e5b1a12213c006710cb18c32800d258c4e03d0858238d192d01a921e8da4055656a6555cde194001a615283c528e9, 0xc60d5ca3e0269284b1ab50036194000051576f81e08d16e033190392eadc1b8a6309e0002fa0a41888dbf5fd7104a071e310398c86035e184519b93736f38698120f1526982584f0ee6921204b00069854a0f1c78cb1881c, 0xd3c4f07a0000040663011b8b85b85517b8bce39e0a3d620346704158680a0101926fd6b31cc48de9cf58a69a830740d023898dbf285ce4dc5c43022503de383d2348a451e02a85c1e4005f56ac4a4710b70721a40061a, 0x9b25a441800002030f051eb102dc2a868ce18c05e88d4158bac4e510280431237a73c41a68b4d418b5531b7eb158c58ebaa19aa303f8457baf4af80480ba8b148c7e9b25a4400000291daac85d1ce8b03d2918fcf64c887f, 0x604e20438000020331808dc5c2dc2a8bdc5e71cf05880d19c314589020324401b93b6bb4df6155664141fa0c6e18c4ddba9714b60668830881c92020066cfd1279ef2031d47b880000041460147baf4af80480ba8b148c7e, 0x7bf8c5b71b6112120433a96e02c8dda45c2ce20442d8490336a628c463241ea03a1000000080c3c02dc2ae28c60041ceb799a23a1061b93b6387558440e4901003367e82280061ac60d5083b4d6f4e7931a0c1d0dc723e72, 0x3b698c5637a73cdc54320cc8e3a0dd9f26fcdcb18818bda40045000b10200100e21d8200000010ca1a429d62ca2022c4d88c600500808d16e033170556ac2f738068c5e71e8f1e00f220043b9d6f33444503f1d06e4edbdd, 0xbda235b89bb9a38bb179c7a3ce79bd624c51944080c937e3348000349e9b20910b1ec2da842010f52a25ebe641cb0d5141f12823800001c602371706916e14c2a8bdc5e71cf051e41562728e1a020324b709209a6e9a6d8a, 0x11b8b8348b70a61545ee2f38e7828f20aac58a2c4e51c34040649bfc48de9cf1069a2d35060e84c6df942e726e4dc5c401860496c4731d3e4c654326c0070487b0b6a108065eccd586ce2b181800014c008b7c601545ee31, 0xb4000008b7c601545e8b211a6ec29e2f4158bab1628b139440a010192c74f9319b149b067c1250c42c6b0f616c23922d4841c0e02d338936fd0578760fba1a5abed7620a01c0009e501c2d05a0003d86b51611c00000e30, 0x518168474122d85493619169693e48516526060000f616d9ad278cfa0e49d0009d7e82380001019aa302980116f8c02a8bdc5e2c9c408dc5c6edc51b9a3c82ac4e5119222355a484d90484720e2ad4ba945155c6702ba680, 0xbfade9cf3883e0340c7286070000008690300810937bc6a3880ddc26a006000001018d580c0180000071808dc5c1a45b8530aa2f7179c7c51946c4014020324f008a0306e4edaed37d8555990507e3a106370c62ea41c0cd, 0x1646ef0b05a49e4c0808f77a51d42201800000432e28020324dfa6c8243d85b50724e8004eac597b019f32c4089536a73000b400000865b100608d0e2c602371706916e14d8e58a238829a362f38f479acb5e018040649db, 0xab21ff14d8464216800014020f75e90830917c02e807522a411868a070000008650d214f28d88c6004064818234c707158a11a2dc0611c63d8b9050556acd79acb461158c7179c73c00e159b4e6fa414830c815ade5d4b70, 0x106fd1279ef2031d47b8180016218e58aa9d1d58f2fb0ba8c54885b9ae20c000010187828f63011a8285be28b10041a81db69ade9cf263418dfb18baa0701142d2c56381eac507f238d782d00066cc70f82017e61fc00651, 0x1c40661d141b22d06f75d26c639115a260300004001800219434853c5162318010192064468b70199b8188bd13ed5b1792938e0d4f005a374d39be90520c321bcb703720fd061bbc62e29d4aef070e20220724808019b2c5, 0x2924b8b7027bd64c3384a49e7840a762a00e262c11fb4d4b05f6ca609073f0985e000045a88a46866f0db05a75c764e9b8f0b40002f3a4736af02fb8abc038cbcb736aa3a02d0000020170d6300318c8d088d6b4849bde35, 0xee6911e4094d60a9d8bfa0905398eda6948de2c50ce59c476958800005202ec707a48f0154090d2000b7651011624a405d04e896f6a64bd6ddf1736c2ba60cc005e7a54de3982a82304206a5d2315882f0000ba5221b163, 0x11318e049bf4d6ef5fd0ce29d78c4188a000324dfe514d8a4c6b1cc86033841ca857336289077106000649bfca2358041cc592a4ca405d41c29d0cd1200f8e15cac89ee4c841800372310aee110d24c2c4e5129017504a64, 0x19d9c0570da861842e51af00f8e062821000574dcde02f6d3b0896eb13620a405d2c0311aae2f6e43a2f482041299034930ce02004502a05902401004619a89626284813e10009d66cc71fa069001627289480ba575d8848, 0x15601467101b10050080c91dc1a3130f70431c14885a0005202e827bd6897096504c8ddf1738a5e0bbdc25ed6d8574dc821bc05eda70c4c22168719bac90511d4de9cac081c7e51b120202f06914c3aaf95862028ec9c9c4, 0x156014671016f75888c651010050080c937e16b3585e27d0409c16c2a50842eb5c5528f26e4095260aa48bd212416800010193944041bfd4c0501f434083729ae0bc0bc00000e30c345eb2f21273e102e915d6d4a26c483c, 0x4240f0200cecbc2aee910173e576f536a18416b3866b07c1783482a83e83937c4f0b4002c4d880280406489a81262ea94160d2000080c937eef0433bf7684f82f0000300f000e30c345eb2f21273e102e915d6d430af5589, 0x203626b1018231946c401402032548869cd63bb3806804f1c07b880001944040c937e0fa0fa0e4df13c3480016f8c0028bd01986813975cbd478f004c03f899d4aed098002c4d62030463288080020170d630020324df97a, 0xc5186808175cbc781c4601115891bd39e9a2419a6a0c08a3fd5126311cb14022b41841e848b5e0fe24c005df8fa238000010187805b839c6023505005020324df9b93b6bb4df1ba7088182242eaa50e6b7a0511400000805, 0x116230d014020324df9011001773583e0bc0a84d093b7d95c95383376e3cf008ac48dea6890669b929060ff54411531c0c58a0115a2fc0f42449187f0fe00000e3011a8285b80517a130593760541740662ec920e719562, 0xca2022c4014020324df85d100690379e407cd721c8f616d9b89834b0552a0318800015880a0101926fc2f02a08b0bab0ac5818bf840000002168060b7c602371700517a060260b2c9207d05376b123b81ce32ac446314651, 0x63a8301c88dc51944040101926fc400930bd07c22a6f58b0899b07a4027b9f987a000a4400e3041558b14014020324df9e90de792a6d747ff0e6112f9830218ac2c58190659b07a614fd4498000022dc1ce3011a828028bd, 0x1241e91d8808683761ca012b0b16110455f2175fd07a000040658184763a8530010b42df1808dc5d6243f8ceb7c6edc784c1dd5888c6510100140a0c937e7b89f4ba821840b89de100000008b7c600145ed89b1424ab1318, 0x47632c404341ba1d8ac0d48444c1ae0760000042d00c16f8c046e2e0316243f8ceb7c6edc79e0072e0c2863200a2f4260b203f95c95649414dd8775622318a328808c34040649bfc48de883344c9417c67b88b143098eb18, 0x20324df8800881c92040b400cd83ac347e82d8f91c526101ac54757b26718c231ac21d400014020324dfbb177e218400000fe168008b7072062c48ce7061403d1dbbc0340260eeac4463146510100140a0101926fc530ea, 0x17a060260b203e0e446a0ac658b806589ac4463146510100403f8ceb7d95c950507066edc79e00f476d769ba69d781c26062dc8195b8e81a0e59aa8760ea7b8f205e0881c92020066cfd039000ac58a2c4e5100386b18014, 0x186e84f88dc6471cdc9b64180fe8f651011624080c937e4f8d99e482e179040440b42290282a8f72c11885a00026b3482a5f32c02d000b12004028180b42345b80cc640e4390abb7cdc5b81754c6060000010b42df18005, 0x17b944040101926fd228800ea1bc1f0b60ec0aa114b0958561189528ee1d4000c937f0e6a65520ec0004000116f8c0028bdca2022c48100e40a84d08a0ea000649bf83f0893787200014c008b7c600145ee2f7100e4edb4e, 0xc5e71c32b56a3c78043cd1372de4db3703340ff18ba9164e212458a3b6d38d61bad568301ae510116200a0101921683ad6d82ee4d8b03a316a32afc90088121d885a0016252400116e0e4edb4e373aac1ad1ec6023505005, 0x412d418e0903defc4400001658bc44848be1532a202a5b12c02baf90fe0000a010192ec4413be7677283d0001645bb17d89028040649bf088ec44abe91121217d5440aeb603a800b120040608dc642dc0285313e0e7180bd, 0x6a063288080206fc2d1191bc2ec7d8d90ea1e83f8780092c01505a00157cdd16e69d626c40140f0c32a923cade8c57cc718f75284bb0b316f883c000b1594404588029532b982a4621e1792918f76104003a354f583c000, 0x2980a01037e1103fc717de4403c000ca2020649bf95683937c4f0ea002c4801018237190b700a13c2989f0738c05ee2f38e195ab51e3c021e689b96f26d9b819a07f8c5d48b2710922c51bb110e28edb4e15a6eb55a0c, 0x9e00000d8909e14c0c651010017180101926fc468b70182f44fe320738bc32b5638f4781a9e010f344cd37937276c1fa0c36daacdd34ec62dc0b70ad7526ec5938a110e212405a19642c868750ba1e1f288277cecee505a, 0x319440a0101939c0a766b0af35c3487a812460222f9adb57eb8b3d0ea000102126f6aeae10c06a0d342d00000a849bde1ac618d47101903707af71a228e1d1a8341692584725d244c8ac0c800b136200084f0b4ae8710aa, 0x1923dc1c4705228f015409070000008190798690917ac61979cf840ba4576f516e09e016c48ce202050080c95221d47bc700ea001488010320f30d2122f58c32f39f081748aedea2dcda86126400b8d1b904fb1233880b7b, 0x18a1e0002be5189328a8780000040c83cc34848bd630cbce7c205d22bb7a802b7bc661d31a5fa3745b9b560118499144e5009f62467101031944080c937e1d4108ee0719aca707aafc0aa1723c9ae1d40000100a4040a010, 0xbf46e8b736a09f62467101028040648785221f47bc700f00002780100a5eac481919c4050937bca2040649bfce01f735c210d28388c4ab128e4c3e800b1233b288081926fc2e8211dc20edfe6b4d978c6d1c00f129003a6f, 0xea002d8c50070000008190785eb1861acbc849cf840ba4575b50c2bd4015bde330e98d027d8919c4040a0101937e8dd16e0ea1e0980381ef1c010a91042000008190798690917ac61979cf840ba4576f50056f78cc3a634, 0x424dec0c83c08033b2f5d2202e7f19e342baa243a5ea6d5941320c2c02d564385a042de9cf3aa308830db8ee7099ac3d0450ea1755102a0090255a30c4782475102100162728d881926fc34918adadbda00f441c0e210a01, 0x11a82b1962e17a0300c589ca3620081bf0982c877376c92e1335b546fabb43d34d73c1155102a4fe17c470047106ef00ab4586244f80da97eae566df063b3ddffa340ea00027818b13946c400100b86b18014020324bd2ba, 0x6e38c7239bb7541e33587a08aa88150790081d4002c3b13946c40010206fd5a31c1227c2c50da63aae566df07ff3dd54879000084008b7072d39b708dc6413ec4005ce01a03c8fc0f000000e3041813c029010ba0845b839, 0xc2d808251ba09e4042ea0a03162728d880206ff3587a0880a84d004004b127c1ef62d2feafd6f6301280004f0020148085d0422dc1ce3011a82b1962e17a0300c651020832f60750a6197179c7a3c780dbb79094df9b734e, 0x1d63f6c484a00013c008052021771802111b8b85b8bd0196240a0100eb8081592b5da6f81fe317522cb0b04ace0b607847019a1ec1f8000420045b8390198c046e2e0ea0acedb4e00abb45e92b37c0ff18ba9165815c7a63, 0x28cdc8aeb690ba452320920ea690974700ea000dfdfd0ea40018d5a054ef2f808998a1d40000aca202e641114d4a408ac263644f03a93e3a06ce378750006fc91b330ea0a822d5a6de1d4003bc77e1d43a80069e2143a800, 0x29257a386877aa174d19c0aa824891878b29946ca80b4daa548aa6fd4c2e43ca08a621d4002ea66f5203c8002921de381a30bba1c8020e52644a21a1b0f00003aa7d42ba5e784670ea0030d05f1c78c40e35e6e37f5c40c2, 0x6bd7f5c40c228cdc8aeb732475a2b5875cdc402ca5c0ca365405e2a3144560bd1fd121214abbc0f09b68b52f5d41d4004f0d100a8aa5619b89743c000c3417c71e310398c90535e6e37f5c40c228cdc8aeb736d26ec3a877, 0x6e4dccdde1aafc034b112d3f92e89195e59b5a1ffd4dad6248bfcbf01a0030d05f1c78c40e632414d79b8dfd710308a33722ba6ec3a9a301aa4b37100015944059114d58b43bc4601a003193713775fb0d05f1c78c40e20a, 0x373891a20bdc6428c2884f374071cf4d11fe40415b4d4ff8c5d50b5020325b8a0a6bd7f42fb881841942984a01ac742e8148e0448d20750f00003ba3c949530b1df0054ec43a8000be38f1881cc64829af371bfae2061146, 0xb10050080c92020fcdc8a3c4934415851374d35a20ffc62072fea7f6bcea9cf37116a17dc40c20a61942500d63b6298e078cdc1d4af3b108a0a9510045680fc000101926903a87500162400e30042237170b70720140603f, 0x940000b00103c017181b90482345bcd1c5d8c81c8bd056d51bee0a1fe0ec5188969a071c78510b753131a2373c11b18d6800611eb584b00cc74808b507e0347580d0001741080116e0e71808d4158cb1700517a03027d89, 0x65c2675a079001742d55ab60a1e00002202c08c8a90d1bc2ec7dc081b24be1842c15e1d40001604408c2e80100a04005595016a413511521a3785d8fbba30209780930e62a379e10941986d2c10934513786500016d87d52, 0x13642c8707b1861d93613f8201f4000160461da1cb18aa55ac2dd680ec000080c937e05075809ba38ac21e8b0f6000110160020641e17ac6186b2f21273e102e915d6d4309325ea620cab15629a49025860894781e193d90, 0x5b8c423d6b164eb18eb2eae87a65e2c10ff4508c0480a6194000e95838b43f87f0018b2531cf3d5452160ca0fe000110162900040c83c2f58c30d65e424e7c205d22bada861289c6794002b7b0160219d5240201743c8a6, 0x1058b81c8bd08c0ec44e2f71553028b1863b8c6b0c8766ee220325d02e000110160470209842c8602bc400000460040f005c6004032875620ce83eb2a5209a8468b7c558bb1920a0722f41d889714e3c2dd4c0a2782b4066, 0x6aa1687a2c63c4f086c0b89b8214001620200c13ec1f0e49bce81b309220c000650864bca55990ca000d320fb321940000103c0171800d0cb62328d89010268868de1763ec6c8800424608b03f03013c468b70a60540b84d, 0x2c6220000304fa194059153c908aca0eb94258800805c602345b80cc5d8c8378390772b2e4b8f4358e0438000160c13e86522a7921126fb2b65002e1ac61394660eb1525e90937b0320f02065eba4e7f19e342ba1d1b50c2, 0x7d78bb19039076e29c78513c022b188365bb06eb69205bc14dd4e265da2380050198821d0bdbea2a72c45000a03310d68870000c03280b22a028c3a7d1d728560962020a4000ce5522b204188538021c4423010a00234cda, 0x2016728cc152a450ad94b8002aca80bc538a88898722a62842cd8d107013788311c5e95d2126f606424541078ec431062000188a841b7ac2cc31000060194758a95223326c1c04fb284b100100b8c272a1511a2dc060bd, 0x73e5741e36a184d542d0101926fc664e5cd707c6320ed66247148385b40e0000c6c521dc102126f6ae8080c937f9e752ab9a8224400085020324df814c3c10c9788e000040649bf0282a4d361e10a0013e8300ca3ae50962, 0x30e44759ab918d8ab14ea519821400805c600501c08d16e0305ee2ec640e41db8a71e144f0631cdc2296d059c5014d6dba9c4cbb41c000020324df8140718782192f07000000805424decbd0190818c30d65ec661d2e9634, 0x720edc787395456510c770c40000088dc527000288b5bab28398730000040c83c2302f9f1c7711c000008304fb0421a18b3ca4fc4688510a002d8cad10a000470381d60e00008e020324df8349cb07d07699436a441bb3a, 0xb8c0468b70198bb19039076e3c4524d5bab6ab6cdc5bca54138730009f4180651d7284b1001c60040660a9522854310340719ad361c015f086f1a0e14e2c484d23a48a41609874f2220d923010a238468b70198bb191e5, 0x201cc32915016ce81c29046070234cef30e2140002252230cee0620e6000180659ca330758a95228553eca12c4040008050c4708791c05bf650055950178a715115106b20dc0732f4ae90937b52a936a0cdc5b4188001c0, 0x684346f0bb1f63644404115f084a908a81020030c472ae05c0058913562000805c600840c04f16e2085ebdb11262ea63d912422800016045946c420e111132040800c0220000602ae180000210300b42508800005811291, 0x1bc36486834b100435720e05c9bf4cc21d3b3789c08427d28c24d1100eaf8f988881020226060110002c480103c01718021030460468b73fe14f176320722f663e2f5cc71c239e01100001182202c2180801710b62328808, 0x2c08c42e510103ec5d8de1b2040868880822be109523c93c01a58910c0040f005c600840c11811a2dc41053c5d8c81c8bd7b78bc1d95838ee2a519e00a21271880708ea315f156be144c450000460880b085ca20207d8bb, 0x4240641265407999c6088a00008c6d514582220001a40ba00402e1ac600401726f2653cef80666ef89af6847c5d8c8f4df1bf5936a534ebd29ac0700e0000880b085b119440410d1bc2ec7d8d911022a0408088e18030000, 0x2c08c2e80103c0170d63002002805a904d4454868de1763eee8c0825e024c5187858f52379a03c2038445f00cc22b176323d3528458b70722f41d82a71414407000c358c109019ba597935b9f11600002e1a11addc2e2ba, 0x3fa4f0d94bd8d2b051a4dc11c23d1c1956e0ab29a5a92302fdab08e0006c89e4df11e5cc47800044abc6fbf29263889608e000058118222223ae728cc1520043bea5d66d715c9879b07002417ab7c14c468870b216400022, 0xc5416475ce51982a5350105214902e80100b8c2f806657209c4554b0918bb1911611c690579d13d230dae60ca949b2df98731686445c77098655432ac11c0001182267444475ce51982a58832ac558a53552403c016131ea, 0x2a96544a800d36a4c43cdc5b4b6f140930002180b86001c1d58832ac558a40833a5202a4660eb0b2238489a43813604700004444475ce51529a82ec2695c7a9ae088468a4d0d8910000880b06010c05c07075674c4195629, 0x6f8a715523a48ce843a6a520b04feadd12f1dcaccaa27f464e90501260005be3011b8b8ddb8f4426d6550970000880b0232941882ee760219c2160ccc10c419d32a2229a8c3a90c538a849cd88d2254d96b384c24c002b9, 0xc0174471c810c05c0700103c0143b82e3b9838579af858438a0139032d68808b707224f1901508c0540002302c024a526ccec00402e3016e2f446e2e376e2828e31018e3cf00470c4174080931d53948090bbbd2bb08430, 0x7140a8288150000880b0230c01740b8860020171801001c1d59d2904d423ae89c802ad212e1dc0f69b0498af86168e5e90b16cb068a5f00cc09c4562e3d3528458b717a18f1782a0c8e680700002d8b2520930000880b023, 0x9ee05c00016044195489c03a27083114a02a0000b0230020140b86001d946c480821a3785d8fb1b2054400240d70b2180af01c003288081f63785d8d921b6240081e00b8c01083f030460468b70722f429854c5d8c81d87a, 0x209864a206300002c1827d0ca454312768446cc9f2912947094b5c0c558a74b595015650e04e51983ac54a150a8040008c352001446a303711bc9e06052b6f8299ad1670fc318009b91acb686000058896cba0a8000548eb, 0x6b80d04180a10600011cbd0c86bcd8d950c800011cbd19805e6e05d39818c320000160c13e86522a1893b4223664f94894a384a5805273b2b650e04e51983ac5486359020e88290a325be37a309f455013deb52a18002e41, 0x7a425c00022046058f0051c6211c5951e1380e4219159cab22f8095778190b10830c60a9ae08e6f3344dc9db36c6e9cb2064790b8418006fabb44739e11c000b101008a144152a2008b0c470000c60e03180004405811aa9, 0x97425d488380c7842ca62949a6e0318000460880b4ba0a878028e3108e2ca8f09c072175ae07794825c473b17a5a1819097000088118166b81de5205d0a8783188471642701cb799a26e4ed9b6374e590323c85d31415032, 0x58218cc52216041c4e07020c00594b2a1814a883000058118226d410c662a90b0d7024062068f56ca5c0b2a0cb14e2a49ca552ec7e9326481900004608802e300873944e08d0180e45ee2ec648281db8a71e11841854, 0xbc0000a8380bc02c1c00002c19475ce5152004080723d81881914a0bc0001102302c0170d630087394661150c65e90937b0320f02065eba4e7f19a892bb942f536a1840c8419486b88f21702a0bd5883d66b1b165030032, 0x41c9be2786200005811822002017180b717a2371763203c0e41db8a0a38c5c79e008e0e328834011625488100d307c390f61ac9bce813e3667ba6f05e5a89b25d66ec211c0038600c00011829032f1bc300008ef1b42ee9e, 0x200840c04f11a2dc1c8bd1058bb1903b714e3c289e0c6211ef80603802bf571e407d08af40f62b0f6ca94a20c601d4802958345041800518af8b3d130c600011838ca20200806019442c310d1940a4014ac1a2818000016, 0x260775cfe3397a5743a36a184d542d0f40cc18c03a90052b068a08300008c1c651011624080971943a8858621a3281480295834504e0000440581180100b022161300d60904b80002c08c07038ca20d00408600207802e30, 0x781032f5d273e576f502a13a2184f09f000058113d17622984f000046059dfbb427e274000220460580700103c0170d6300200e2c4651b120204189c3802bf56eae3c80fa0406188f0887b6702f48480c8244f00f02065e, 0x38e3c28a63446e782363100611c0784b00d7c0e91011d62d4994ba0060005b83970614f1800517a237171bb7141471880c71e780238b24146e7124d120cd35a20ff0bed79c400f01e000a400100b86b1805d2f4849bd819, 0x13a5ccdc8730061f4468b72b3347176324147941c8bd6fa0ec5188971e1442d846bfa198079b59787482480300008cdc80100a4fa921730160219d01ec600404f88d16e56668e2ec647941c8bd056d51bee0a1fe0ec51b4d, 0x8ee0700000e10617401801c341dc0315e2f46801684a0260001102e0ee0384185d0060040f005c6009c45047c4d8bb195f1bdd7e81d813374d39c782f05898e388060000581188600207802e30020efdda13e0174919d008, 0xba004028100ee9bc031dc0f77c216081975363412a0264b7a621f811aae812541056000110830149a808290b818ab1480bb2b6502e801152332728eb22204e131ea2786c81914a315a22f80270911a51bc6f55f24e70342, 0x22270a6c01331461ef806677609c4504ac5c7a6a508b16e2f444e2f0541f2968130000880829001c9bc030e5be1a281580002c088118830149a82e81c056d203fe2c3b81ee5d01c0000880b023039746e062ac5202c05083, 0x1402c0e1a4380790158131069a808290b2a0382e80310c00402e30be019b15827114128c3e2e3d31a6a51b217422de30b717a2271782a0f94b409800014070d207b38020d3501052002eca80e0ba00c4300100b8c0548cc, 0x58111dcc1007000023044058098830ba0380807718c0dc030c33b98a7155246757c02c87bba30b13668b2164e60818ba960b43e89f00c000110830ba0400500b5209a80e1a4380744f207b05604c408880260000b022, 0xbe01995ce2c04e22aa58a91983ac24632cd60ae92310674ca94826a2238a7154263d47f49e1b28692f6349d25828d047cdc470655b82aca696a2d4b164735d416000046058548eb1999ac0081c469370e64343d80cb0582b, 0x58118c606f83b14e2a6741641600002620c2e80e0200181602f096ce94809100c000548eb0560725716c4691cc2580002c08800805020721a42943b8500498f20120bc00016046088030131061740700103c014080ea, 0xec034db20669a03400001c358c00817a4240641e040cbd749cfe332baa27285ea6d40a8610760f80000f005c617c03308ac5d8c8f4d4a0b22dc1c8bd076225c505b0a20a839800c6022b1702700a09045dd20b65dc44859, 0x3a204c579a401c20c2e80300207802e30020070f203e2163da0400997a1f0468b70722f406e2ec640edc538f0a2783188470ec000070830ba00c0081e00b8c00808d16e0e45ee2ec648281d8b2714e3dbb64911c78015379]
private def sub_c_0_7 : List Nat := [0x9ad12c512a19e0b000006b120384185d0060040f005c603aaf806612e22810818c5d8c85b83917a1281d82a714144098000440384185d0060040801300c690e00af3a20b039876674a413507bd162200300002c08811806, 0x8204c49f66e0f81280002302601ac4e5101c20c2e80310c0040f005c600841f81809e2345b83917a20b176324140ec44b8a71e144f063105411ea60b2058c618ecbcac20359ba0880c0445b011000045e7811001624b7092, 0x11a2dc1c8bdc5d8c81d889714e3c289e008d8c415047a982c806cf59829216a4f30060001181600d6272880e106174018010260444b90b0940cc4686b3dc4c21a40d2700440002302d946c4897216020008050210c09c40d, 0xb1148eb6a0e4de18b4c896d3d0887b5183dabb091cd11fe03800023a475b406a6f4ef2ac0680002c08e91c221724087768301a0004283800c0001180103c0171801001c20c2e80300d946c4808022690578733c80f83e0f6, 0x8424e04218b0751c23f22c01c0001180300ce4ec4e51b1148eb6d6200207802e300202701088d16e0e45ee2ec640ec44b8a71e144f063108f7c0069f20aed1d7cd716800382087e940344ab2be052b069c00e00005811e51, 0xd5b944579c0020e4d4600100b86b1803e8443d8ac1674b530431df00cc09c4562ec6505c2665e5748487a5d2078e7ef70ffac19b00880002c08c1100300ce4ec4e51b10a4691d6d020038868de1763ee0f8971b283827e99, 0x20a44036517260d14600e3802bf56eae3c97a0088de1f6366109560260e2f82b8a268b01b46801c00045632c618b80f00516e0e45e83b714e3c289e0c6211c1c000ca2004028240422000980004605801d2301c790036ae, 0xa475b43ba6f3b82043d83a975504992dd074002aa0de3a1a287283a0000382e803ac420800805c358c0755f00cc09c45038c5c8480c8240b37481e65ea945dcddb9f6199902d82a0f4ff05c0110000581182200748c00805, 0x199394759112bc1dc444263d41280017a0900440705d0200294826a0754507c04159e2a67288884c7a81d00002c0880700a4d40442eb480fe2043da94bbc1040002204604005290b818a4bd048002014122ba0220382e803, 0x380526a02200e91801153394759110952ba130323d4128000220740040f0b707223719630c5c0edc784601c174088380140414826a09403c758cc15370314803a475b4028774de7726c5419e6a596e932094000240a9, 0x748c1d07505e0e8000160820bc3b83705e0002581c0ee1040002302c0880880e0ba00e91d6d00207802e300217000503ac538a94826a11a2dc1ce2ec640edc7846095744208774de7704087b9e621e6c2c15baa828c83a, 0x1042bcd210b1ed830a93d300386b1817a4240641e040cbd749cf95dbd4da84482a1850242580004400e9183a3c8744e01a40220382e8100142054807b083a2a6c4f34de395500fb2641280005d5209a8440410000440705d, 0x2c0880880e0ba00e91d620020401d1a43807446184a0ea2bc1b81c07ca98858b61ed8a715408c18024c51528ee90c20d11b4412c46e3282e48092c582589f20dd3c3100e80002202c1281d003a460403a83e16c0382ed62, 0x1057c1f30da054afc4d33b0b74059b82d80d4d972a17c520b40002302c00c1d393b139440880e0bb5884152300207802e300ee2991a09760c0841f84f0902345b8bd070074298e6cae82844851058fe01554c85c46c0e800, 0x2cb4354c7ca0a82080002032c0082111a1bf181e90198c85b83907605027b5ccdc0145e818b12324df82dd44c76a602a762f984102d0000071802111a7a6ba06f03015c2ee2e16e0145e84fb13944081bf714e3e6bbff, 0xc600841f84f11a2dc5e8386b98c9050b2ce062e0bb760283389805005a0002e80100b8c00a01037f946c481809e0841fb5c11a2dc060bdcdd8bb1920a0722c93603b7140b016ea8d441058ebffd402082d82a7ccf4cd7814, 0x11a2dc5e8386b98c9050b2ce062e11b760284c12780f034000118160440400183a726a32c4e5101d48c0081ec600b44b90b2145e05801a0661ac468b70724c317632076d71c7eab03400011016075626c400e0075b400805, 0x440581703aca28380080503469016803a460401f10b8119c2c400eadb58b0d6302f48480c82407877419e5e081a11cf94e2ba15ef508b112d1c0e8000440eac4d8801c17401d23ada00402e3003a068868bb12e0841f84f, 0x3c8700073934980414601107c3d80ed134b4afa608110000880b003ada0eac401a3480b728d230200f885c0831600402e707264787b0b64dc2bcf21c001c931465890221750726f952b726c93a8ee0773734b84e1ac0e800, 0xbd570315629b2b65001b0ccdf6599059065c2652a40201c00000805c6004001d62adb48c4100e07562328d890342bc0890d1bc2ec7d8d9026ef8468b717a0e105089164dd81554c68ec742b80300008c1d6510342bc01d23, 0x73ea24aeb6ac0321c1e0c20060182e89ebd40ab19e5000a092e0629016028080774de7703d80e0b7532175680223ab4156b9787dc4919e022002b685bcc55a18c56b022000008190798c30d17acbc849cf840ba4575b5264, 0x52000c2e89e00386b1817a4240641e65e080e7f19dd2513940aedea6d40a86101101d0b8530ca1d426c3de8b110044000010338c30d17acbc849cf840ba4575b503c478038070000440581197a002064205d24258c30d65e, 0x8c0400529000c1743ba6f3b81ee160a96b8190c39323a0a5872c6903a0000185d13c0071800516e2f446a0a0702c9bb02a03d8b81ce32076e3cf06497140404739d9a37e8dd0440080096201a00008c0b02200c02935010, 0xaa4c82b6d9065d5d18eb2cad757aafd6862d52c0880002c088030110340040f0b707223719630c5c0edc78460701744a81dc582a4758170c8aa4ee01d000058118220020441c095016b207501e16e0e446e32c618b81db8f, 0x16790e8d940060182e89e0020170d6302f48480c82407803b2f04073f748aedea6d40a86105b8127891dbc201c00011dc0c558a6cad940060182e89e0020171801111a2dc5e8384142c9bb02a0340765e30ccdf556b0d96, 0xba4576f502a03a0be9187d03a0000b0230060182e89e4240040ce30c345eb2f39f078102e915dbd40a8088ea5721e415833858074000220460182e801014044d21c03a21ec0708d07006837cbd12a2067981100008811816, 0xc5202c0433aa488e0a5a500f74041680069e1c0158000440580081e16e0e446e32c618b81db8f08c0180d05d1d4ae4159dcb9e8d00b81700005811c2c1523ac3202b000044018060ba27800e1ac605e9090190799782039f, 0x2c08c111480baf50433bc7a229817000046c419562ac53490a40100ba0a82247b64e816c84c36520b40031065426315629a485200805d00aa68b9add0560b5ea02a0891ed93d9065cca52a36b6182251e4020560018832a, 0x3726d9ce8bd714147188471648281682e27eb927d4c135e0b80063000a2dc5e88dc5c6edc5051c62031c79e008e2c81ca0a2b34665513f3a46e429b839a24182f8ff710d786102e000088a405d05af5017086348f4416800, 0x1523681d00004602c0433a2918c0028b717a237171bb7141471880c71e780238b26f3344dc9b672c828172382966d53007b0cf30c1502e00008ca4010674a41355240161745b839018016689db3758c046e2e376e3cf0379, 0x5880ac000230198c0028b717a237190390778b9c7b8a0a211b189e008ee75bccd13726d8ed9ba164e581580b010cea921480ba828171ea3fa0e816a382966d43dcf39822540600002c08ca405d2b24ff31cc15723da18164, 0x6f6064da040cbc2fae939fc66a24aee50bd4da8150c24c10e416800a4852000805c602345bd1ec5c6ec1c8bd7142c8159ba69a76d2fb9eb5417d3038805a000a4001c600145b8bd0a20a846e2e020d506462408803002002, 0x3bf5280e800046044018060ba2780081e00b8c00801d11a2dc1c8bd07006b176324140ec5938a71eddb2484605405c17cbca474901682b0181e0dd34d5dabad9ea6373d3fc2281700008c0b52429000402e1ac600b4bd212, 0x2f587717e30c34ffc701e9bf2e001702e000824db82e05c000bd37951797f1865037ae11c79d871cddf2e02e0001342756babd5a02254a7a29ac44c09056002cce7137f88612149cf0121d8bc005413427409ad757986568, 0x55166738e50040bb577b84bf41d1a762f2bada932de06e4acef701d858690971e9c400adde82a0890ca048028e2010449e65880baa596863b3e29a02fcdf2f592ae80d8e9c010003c66c4e6dca8580bc17800a4c4b417800, 0x32102e9212c6186b2f39f512575b560190e0f06100300c1744f5ea0558cf280050481d15d01734830c088af03c040752b90f38316401c3c80f8a9219c573046b6380126284705e70890d061b6b7ede8010020005e9c024f, 0x799782039fba4576f502a00548c3e80200005811002002014120195740182e81734830ce89c002200c4f0100387901f0370a41f0858b654c024c5562adb8a71526c8ee48121a508b14041403676c00800022046058bd001, 0x2005cd21c0004068020116741ef45cf3004000110160460180101a0ba05cd20c30222bce88100380f8858f6d252f4048110000881181600c0080d01102e2bce8ab997a3ac04e2b008000018060ba27800e1ac605e909019, 0xad75a0010005dacf575cff01400291e1ac605e9090190781f72f04073f7481515dbd40240002202c08c010060ba0040800a016a408a90d1bc2ee0412f012628c3c2c8de690071e111a0e00d06f97b3cc4a8040000880305d, 0x5756200181e422c0ac534d120d41e59843d2b342e00400000c0081e00b8c0080060ba278010040eb48e923106558a80488d16e0e45e8380358bb1920a0762c80638f6ed925aa37d5da1181682a69ae79318450141e2d485b, 0x3868bd0190817480102181053802e700798c32f21273e575b50c24c97ab28808b13621640d90099ad5184dac55b5a04d70af0257c8040000880b001c345e80c840ba400810c0829c84b1865e73e575b5601c660f002824, 0xaed1d8623cd440100002202c08c00805048848bd0190818c30d65ec661d00f39fba45741e36a184d542d00204394404010522270e06add5c2bcf203e81111c7a5e88443db3813097a010318075200a560d1400800011016, 0x9b80240002302c00b288080203aa0f8690e4839378d63a1a740300004605801589ca36200180100b86b1817a424064120210799782039fc6774944e502bb7a9b52641840102e83313c1481509a86462d8e8924910598c562, 0xb02c880480004600b2880800c0246510b0c5280688295826340300004605800e3000a0105b8bd0702c80f802b116240309c09e181c980dadb9441a01e0722371962e076e3c2300802107c348724de3d86b1ed17203c670ee, 0x44010016510116200180100a04148806d5bab81f06109e027380687aa0180001604400ac46add5c18427818ca23d800e3011a7a457a91c5c2dc1ce3203c0edc500517a0e05920ab1200f3582c7aafff3731d3e53344a62a, 0x11b8b85b839c640781db8a07000b28808b12014752b9590b344b84f0139c1ae23446f3e8048000038c00208dc5c2dc1ce3203c0edc50020700145e80607e0b02781a0bae3c2320a164ddac48039eeaa5ff8143e402400016, 0xc640781db8f9753cc35eab01800186002b1201800e3000a0105b8bd11a8281c0b26ec00c2e89e0542680d62e0738c80f03b7159440458807e0602782ccdfa8992d554688dd8eb235d41b20300a0000880200603417400e30, 0x38c00280416e2f446a0a0702c9bb0030ba2781501a03c0e71962e076e3c23002b120265e00a12e298066706b86a03500900008c015890038c00280416e2f41c0b211a8280301a6ec00c2e89e0540265e00a12e29b17039, 0x4062127913e04d28d5f1f3093444ffae698e0180002300594404589b1000c0081e00b8c00800411a2dc1c8bd0718bb1920a0762c9c7b7608c0182e81a13c0a84d0093482bcf203e1ed305642d39e72f4d400400008c11006, 0x45e0280001604400b288080084346f0bb1f636409d8800dab83084f52200c00805ce01a1ea80900005811802ca20d000e30010010868de1763ec6c81316e0e446e3203c0ef17038b120404bc1f03083937e99843a768c138, 0xc5c2dc1ce3203c0edc503800a2f6c480302002803a8c4593ac0602c3e4ffc0500002c0880326e0059440400421a3785d8fb1b204ec46ae0c213c57a910060040289434e0c5ea80c0000581182200c700016510100106f230, 0x100105d8de0683ee6f0063c82be608d984254886813b11ab83084f52200446d8902002a386388ef9b82498b00f5b44a0a723093c2980a0000880b002ca20200210d1bc2ec7d8d9027620036ae0c213c00e3011a7a4e0291, 0x120000b0220038c001651010010868de1763ec6c81311b8b85b839c640781db8a0700145ed89b1000c0829100c703571e90c213c0480a573360163ff3e403003a90052034440060000894868a4600340002302c08801651, 0x978c3337ea2aaa8d18ecfa5d41b60300900005811001c6000b288080084346f0bb1f63640988dc5c2dc1ce3203c0edc503800a2f40303f05813c0c589006ec5050b26ec0a84d01a0bae3c23588572b3591aa97ffa898ed4c, 0x21a3785d8fb1b204c0301a0122bcf24c15726902e80100ad7279e700140000b02204600c0165101001086bb10038c0028de1763ec6c81316e2f446a0a0702c9bb0060540682ee2e0738c80f03b7156244b83f03013c16009, 0xc00001162008000011480060000b0230440071800503c00c01651b120200210d1bc2ec7dbb11b204c468b70722f41c62ec648281d8b271edd8230060340a84d00915e7926096c01413cd420d0040001182200594404004, 0x40849bdaba2f43333b1c2019652ca95452b2f66e1b00180001820ea740300000125a520b14a1c3a06c82619c82082b705628802405031012000b112d290e802a0309437c1ea94aca20222700a0016c65f0090000080b1fc, 0x7ab3c018d3ca96b1936d35014000218259ca33005d95b2987482001c3206cb112d2907f2900429421613b4059e0a582a456012d51d49540140328c0314db52c008002900c006651011138060002900c2d70541d4e8096962, 0x89c0240400a0140000b0039ca1940500000400c0082200805811806b5d13907008ced4e8048000040580182300801b28d950160573b065b5c708548ebb009be508328ad2e80480152a09cbd5f00140040002202c08c2c35c, 0xd1a00980001ea30088000045f00800001801c038000160240300f01a0340000e00800c0480ba1a03c0000c00602b5700e000028018150180000180100808c752b90120545780859079260809000028e000b00005801001, 0x2a0440d0100000600c80801202c072b8034000008030460581a01900005c04003bd0060000080147900b800018004040080000500095602a0000980102c00a20014000028008af026000068070200451601302000005822, 0x400000f51f03e0000658903c0000602603a000063930380000b8130460126081b00000c010080260380b801034068000304fb3c0b14409825596425aa1aa300d0000023d80a80001e0040400a07c0440001000e04000010, 0x520000f2a303c000131420500000658804c0000f2d40300000c8049ee05c000160020500c6950280000a0012a4050000020105600b00002e05804002aac008000022fa0940000b01203a8a02100003d4800f0000040a279, 0x14e240500001800c056ad014000058030122800580002a0680382001e084068250398a80f81d0360500b81805009c1e8120aaabc0f2121180a41502b0580480000c6f80b0000260e20ac0000b00c08a3382a00008805c93, 0x288008000110240540d00704003c1081c04a02c0500dc5407c0e80301c04c1a80200850c3700200006402006018024eb004000098012770040015d212732093558130000101181397a0380000401203801d330060000b022, 0x200801821002000080200060000800f00400008002002004000015c80040000203600800002006008000081f600c0001102a0680de2a00e0700e81f04003c108020300a013deb00b90482619]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 3323 87 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 1788704 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1788704 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1788704 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
