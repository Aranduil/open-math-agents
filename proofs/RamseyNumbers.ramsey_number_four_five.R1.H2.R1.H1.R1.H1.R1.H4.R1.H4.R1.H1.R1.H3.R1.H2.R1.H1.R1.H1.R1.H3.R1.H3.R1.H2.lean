import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true), (35, false), (103, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x3e14b0006e04b0005e04b0003e04b, 0x7a14b0007614b0006e14b0005e14b, 0x6e24b0005e24b0003e24b0007c14b, 0xb063000070630007c24b0007a24b, 0xd063000430630002306300013063, 0x31063000450630002506300015063, 0x1c063000460630006106300051063, 0x38063000640630004c0630002c063, 0xc02728b1005918b0007c16300058063, 0x1402d48b1805338b1801738b0c05928b, 0x39671000594710005147101406948b, 0x598710005187100059671000516710, 0x51c7100059a7100051a7100039a710, 0x5a4710005a0710005207100059c710, 0x496810003968100055481000494810, 0x49a810005588100049881000556810, 0x5688100049e8100055c8100049c810, 0x5149100049491000354910005aa810, 0x498910005169100049691000396910, 0x49c9100051a9100049a91000518910, 0x51aa100049aa10005a49100051c910, 0x5a4a100055ea100059aa100055aa10, 0x51cb100049cb10005aaa1000568a10, 0x520b10004a0b100059cb100055cb10, 0x568b10005a4b10005a0b1000560b10, 0x55ec100051ec100049ec10005aab10, 0x568c10005a4c10005a0c10004a0c10, 0x5a4e1000568d10005a4d10005aac10, 0x5a5010005a4f10005aae1000568e10, 0x5d4618005146180045461800569310, 0x59661800516618004d661800456618, 0x518618004d861800458618005d6618, 0x45c6180051a618004da6180045a618, 0x5dc6180059c6180051c618004dc618, 0x56861800566618004606180045e618, 0x4568180055481800454818005ec618, 0x418818003d8818005d681800556818, 0x45a818005d88180055881800458818, 0x55c8180045c818005da8180055a818, 0x5149180035491800566818005dc818, 0x5d691800516918004d6918005d4918, 0x39a918005d891800518918004d8918, 0x51c918004dc9180051a918004da918, 0x526918004e0918005de918005dc918, 0x55aa180051aa180045aa18005e6918, 0x568a1800566a180045ea18005daa18, 0x51cb18004dcb180045cb18005aaa18, 0x4e0b1800460b18005dcb180055cb18, 0x5aab1800568b1800566b1800560b18, 0x460c18005dec180055ec180045ec18, 0x568c1800566c1800520c18004e0c18, 0x460d180051cd180045cd18005aac18, 0x566e18005aad1800568d1800566d18, 0x45452000569318005aae1800568e18, 0x456520005d45200051452000494520, 0x458520005d6520004d652000496520, 0x5d852000518520004d852000498520, 0x5da520004da5200049a5200045a520, 0x51c520004dc5200049c5200045c520, 0x566520005a4520004a05200045e520, 0x514720004d472000454720005ec520, 0x516720004d67200045672000594720, 0x59872000518720004d872000458720, 0x59a7200051a720004da7200045a720, 0x59c7200051c720004dc7200045c720, 0x520720004e0720004607200045e720, 0x4d49200049492000354920005ec720, 0x49692000396920005d492000514920, 0x498920005d692000516920004d6920, 0x49a920005d892000518920004d8920, 0x49c920005da9200051a920004da920, 0x51e920005dc9200051c920004dc920, 0x45aa20005e692000526920005e4920, 0x59aa200051aa20004daa200049aa20, 0x568a2000566a20005a4a200045ea20, 0x49cb200045cb20005eca20005aaa20, 0x5dcb200059cb200051cb20004dcb20, 0x5e0b20005a0b20004a0b2000460b20, 0x5ecb20005aab2000568b20005a4b20, 0x460c200051ec200049ec200045ec20, 0x5ecc20005a4c2000520c20004a0c20, 0x5dcd200059cd200049cd200045cd20, 0x5a4e200045ee20005ecd20005a4d20, 0x5ed220005a5020005a4f20005ece20, 0x496628004566280049462800454628, 0x45a628004d86280049862800458628, 0x4dc6280049c6280045c6280049a628, 0x5a4628004a0628004606280045e628, 0x5548280049482800454828005e6628, 0x458828005568280049682800456828, 0x49a8280045a8280055882800498828, 0x55c8280049c8280045c8280055a828, 0x566828005e4828004a082800460828, 0x55aa280051aa280049aa280045aa28, 0x566a28005e4a280055ea28005daa28, 0x4dcb280049cb280045cb2800568a28, 0x460b28005dcb280055cb280051cb28, 0x566b28005e4b28004e0b28004a0b28, 0x55ec280045ec2800568b28005e6b28, 0x5e4c28004e0c28004a0c2800460c28, 0x45cd2800568c28005e6c2800566c28, 0x4a0d2800460d28004dcd280049cd28, 0x5e4e28005e6d2800566d28005e4d28, 0x5e502800566f28005e6e2800566e28, 0x45473000569328005ed22800567028, 0x4d6730004567300059473000514730, 0x518730004587300059673000516730, 0x59a7300051a7300045a73000598730, 0x4607300059c7300051c7300045c730, 0x4daa300045aa30005ec73000526730, 0x51ea300045ea300059aa300051aa30, 0x45cb30005eca30005a4a300059ea30, 0x59cb300051cb30004dcb300049cb30, 0x520b30004a0b3000460b30005dcb30, 0x5e6b3000526b30005a4b30005a0b30, 0x460c300051ec300049ec30005ecb30, 0x5a4c30005e0c3000520c30004e0c30, 0x45cd30005ecc30005e6c3000526c30, 0x5a4d300059cd300051cd30004dcd30, 0x5a4e300045ee30005ecd3000526d30, 0x5ed23000526f30005ece3000526e30, 0x51aa38004daa380045aa3800569330, 0x45cb380051ea380045ea380059aa38, 0x460b380059cb380051cb38004dcb38, 0x4dec380045ec3800526b3800520b38, 0x520c38004e0c3800460c380059ec38, 0x460d380051cd380045cd3800526c38, 0x49aa400045aa4000526e3800526d38, 0x49ea400045ea40005daa400055aa40, 0x49cb400045cb40005e4a400055ea40, 0x4a0b4000460b40005dcb400055cb40, 0x55ec400049ec400045ec40005e4b40, 0x5e4c40005e0c40004a0c4000460c40, 0x45ee40005e4d400049cd400045cd40, 0x51aa48004daa480049aa48005e4e40, 0x51ea48004dea480049ea48005daa48, 0x4dcb480049cb48005e6a48005e4a48, 0x4e0b48004a0b48005dcb480051cb48, 0x5e6b4800526b48005e4b48005e0b48, 0x4e0c48004a0c48004dec480049ec48, 0x5e6c4800526c48005e4c4800520c48, 0x526d48005e4d48004dcd480049cd48, 0x526e48005e4e480049ee48005e6d48, 0x569348005e7048005e6f48005e6e48, 0x5e6d5000566d50005e4d50005a4d50, 0x5a4f50005ecd50005aad5000568d50, 0x5aaf5000568f5000566f50005e4f50, 0x5a4e5800569350005ed250005ecf50, 0x5e6e5800566e5800526e58005e4e58, 0x5a5058005ece58005aae5800568e58, 0x5e70580056705800527058005e5058, 0x5a4f6000569358005ed25800569058, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x5ed260005ed060005ab06000569060, 0x526e68005e4e68005a4e6800569360, 0x5aae6800568e68005e6e6800566e68, 0x5ed268005ab0680056906800567068, 0x5ed27000568f7000566f7000569368, 0x5ed28000569378005ed27800569370, 0x99462010b9062010990620100569380, 0x9ca22010b988201099882010b946201, 0x91ca3010a4883010bd222010b4e2201, 0xac8e3010a48e30109c8e3010b50a301, 0x9c904010ac8c4010a20c4010920c401, 0xbd104010b5104010b4d04010a490401, 0x9c906010b2506010bd0e5010aa4e501, 0x9c907010b2507010aa507010bd10601, 0x5a883110bd629010b5229010b4e2901, 0x6ac8311062c83110728831106288311, 0x5a8a3110730831106b0831107ac8311, 0x62ca3110828a3110728a3110628a311, 0x838a3110730a31106b0a31106aca311, 0x9b143110bad431109ad4311062d4311, 0x9c143110bb9431109b943110bb14311, 0x9b5831109b563110bb1631109b16311, 0x628c41105a8c41109bda3110bb98311, 0x6acc411062cc4110828c4110728c411, 0x9ad44110730c41106b0c41107acc411, 0xbb1441109b14411073144110bad4411, 0x6b164110bc144110bb9441109b94411, 0xbb5641109b564110bb1641109b16411, 0xbb984110bb584110bbd641109bd6411, 0x9ad4511062d45110bc1c41109bda411, 0xbb1451109b14511073145110bad4511, 0x9b1651106b1651109c1451108394511, 0xbb985110bb5651107b565110bb16511, 0x73146110bad461109ad4611062d4611, 0xbb9461109b946110bb1461109b14611, 0xbb1661109b1661106b166110bc14611, 0x9bd66110bb5661109b5661107b56611, 0x9bda6110bb9861109b986110bb58611, 0x931441907314419092d4419062d4419, 0x931641906b164190939441908394419, 0x5a8e519093984190935841909356419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0xb314519073145190b2d4519062d4519, 0x6b165190b3945190a39451908394519, 0xa35651907b565190b3165190a316519, 0xa3985190a3585190b3d65190b356519, 0x92d4719062d47190b41c5190b398519, 0xbb1471909314719073147190bad4719, 0x94147190bb947190939471908394719, 0x7b567190bb167190931671906b16719, 0x9358719093d67190bb5671909356719, 0x941e7190bb98719093987190bb58719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0xaad4621062d4621083d062107310621, 0xab94621083946210ab1462107314621, 0x7b566210ab1662106b166210ac14621, 0xac1c6210ab986210ab586210ab56621, 0x9b148210731482109ad4821062d4821, 0xa39482109b94821083948210a314821, 0x7b568210a31682106b1682109c14821, 0x9b588210a3d68210a35682109b56821, 0x5a9272909bda8210a3988210a358821, 0x6ad2729062d27290729272906292729, 0x9ad4729062d47290731272906b12729, 0xbb1472909b14729073147290bad4729, 0x9c147290bb9472909b9472908394729, 0x7b567290bb1672909b1672906b16729, 0x9b987290bb5872909b5872909bd6729, 0x73149290b2d4929062d49290bb98729, 0x6b169290b4149290b3949290b314929, 0xb3589290b3d69290b3569290b316929, 0x629283105a928310b41c9290b398929, 0x7ad283106ad2831062d283107292831, 0x9ad4831062d48310731283106b12831, 0xbb1483109b14831073148310bad4831, 0x9c148310bb9483109b9483108394831, 0xbb1683109b1683106b168310bc14831, 0xbbd683109bd68310bb5683109b56831, 0xaad4931062d49310bc1c8310bb98831, 0xac149310ab949310ab1493107314931, 0xabd69310ab569310ab1693106b16931, 0x5a928390ac1c9310ab989310ab58931, 0x62d2839082928390729283906292839, 0x731283906b1283907ad283906ad2839, 0x73148390bad483909ad4839062d4839, 0x9b94839083948390bb1483909b14839, 0x6b168390bc1483909c148390bb94839, 0x9b5683907b568390bb1683909b16839, 0x9b588390bbd683909bd68390bb56839, 0x9bda8390bb9883909b988390bb58839, 0x73149390aad4939062d49390bc1c839, 0x6b169390ac149390ab949390ab14939, 0xab589390abd69390ab569390ab16939, 0xb2d4941062d49410ac1c9390ab98939, 0xb394941083949410b31494107314941, 0xb3569410b31694106b169410b414941, 0xb3da9410b3989410b3589410b3d6941, 0x61082000590820004908200041082, 0x4c0820006b8820004b88200069082, 0x6d882000648820005c08200054082, 0x5a102000521020004a10200042102, 0x4c1020004b9020006a10200062102, 0x65102000649020005c10200054102, 0x4b202000432020006d9020006d102, 0x6b202000632020005b20200053202, 0x542020004c2020006ba020004ba02, 0x6d2020006520200064a020005c202, 0x4c3020006bb020004bb020006da02, 0x6530200064b020005c30200054302, 0x543820004c3820006db020006d302, 0x6db820006d38200064b820005c382, 0x5990a0005190a0004990a0004190a, 0x5c10a0005410a0006990a0006190a, 0x6d90a0006d10a0006510a0006490a, 0x5a98a0005298a0004a98a0004298a, 0x5418a0004c18a0006a98a0006298a, 0x6d18a0006518a0006498a0005c18a, 0x5c28a0005428a0004c28a0006d98a, 0x6da8a0006d28a0006528a00064a8a, 0x6538a00064b8a0005c38a0005438a, 0x639920005b9920006db8a0006d38a, 0x5c192000541920004c1920006b992, 0x6d9920006d1920006519200064992, 0x542120004c2120006ba120005ba12, 0x6da120006d212000652120005c212, 0x64b920005c392000543920004c392, 0x5ba9a0006db920006d39200065392, 0x4c39a0006d29a00064a9a0005c29a, 0x6539a00064b9a0005c39a0005439a, 0x5c322000543220006db9a0006d39a, 0x4c3a20006db220006d32200065322, 0x653a200064ba20005c3a2000543a2, 0x6d32a0005c32a0006dba20006d3a2, 0x64baa000543aa0004c3aa0006db2a, 0x64bb20006dbaa0006d3aa000653aa, 0xc000000040006dbb2000653b2, 0x540000003c0000003400000024, 0xa4000000840000006c00000064, 0xdf400000de4000000c4000000bc, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0x100400000ffc00000ff400000e94, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x108c00001084000010740000105c, 0x10dc000010c4000010b4000010a4, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x121c000012140000114c0000113c, 0x123c000012340000122c00001224, 0x125c000012540000124c00001244, 0x1324000012740000126c00001264, 0x1364000013440000133c0000132c, 0x31d000000ee0000015d0000136c, 0x11e0000010d000003fe0000023d, 0x33e]
private def sub_c_0_0 : List Nat := [0x92725a51c9700125e6e4da94525c0049692725e50c9700125e6e4da94125c004de9b727e4b8009293724cc960013764ac94931250004dd92b2524bc940013764a49692a0026d4939292564a0009b524e4a49400136a49c93, 0x54537d4684508a001204e1544a88002a654a901200000a537952aa500014a6f2a654c0024c28d518148290000eb36d46a8d00125d464a59300003acdb518a300028e9be1d43a8009b73814728e00125e6dcde94925c00497, 0x50ca604f29900127c1c4e1528a500049f07125e54497000a8a6fa8e088110002409bca9d5380007125e53c9f0012614649794d25c002a351aa301c038000a8d4fcdc92a6b4d5c6d9320002285253ea7c000450a4a8d51800, 0x3566ac00499943288004a03592840049f0701d5532a754a11270299544a424b29d9baa7d51a93160a194412224668d4e28b04e6d94f4a000090270a9d53a0024f838520a4000497952a654c800528a883aaa554c1114c922, 0x945264d59ad9471b25227194b29a37ca73ad2a26dcde3ac0026ea9d92ca415129904f3780004454336c004e05132a0002a554e2c6538000eaa1a530000eaa2a5280054aa98914a40001114b4a3000a7d519ad35a0024acdc, 0x49f3b4004e79d33b0004e89d33ae748008d53aa758008dd1b5384ea0012807dce900124e6e0f99d000272ce694f39c004e050f398004e29c7392530d79ca0014a0d71ae0024fa8f9c800152aa724738c0049854e48671000, 0x13ca79cf49ea0002229c9e8002524a69e600271ca69e40014c96a2d40015129d92d3754816a2d05a63596a0012ae56cf10012f8be4f0000a74be17c0001d5444ef0013052fcee00131e64cca803004004be97f2fc004be, 0x13d404000455354000004408aa6e7f80034d3ee7ecfe0013f2174ed9fa00263c2c9f80024acdc3493ec0029f546698d30009ed3ea7d0009ef3e67d00012f3e27c800544a524b4da12c25637cf800139a71ca69ee0027acf6, 0x3c927a4d12150e2c446a86510488d1a9b5220924d80092927e4e49d9340024b4dc92926e4a00092d3724a49a9280007ad009db3f2810009fe3d68042e1ea00249cdc1e5400002a31ea3d4004ff94929a805019fe0014a2a2, 0xa1400249cdd1b9424004dd92c596840009bb254a9d0700141282d060001e4480a3727414002a614628c004da92c240480009b52543c87900126e81ce394d410004e051740c004989c0a9d4f87554ca954e845088a426ec93, 0x13fca8150000a424f51200137d4685aa2200154ac80ed440004da92a1d83b0009ff436534e8a1c3ea3650f000a8c7e50e0000e24fa92a1a0026fa8e0c94300028e9400b41680051ca982584b00141e8550b00142284b41, 0x9ed46a8d0005328528d00051aa3031863001455c3d19000149c3b870014568cd1500145e8c5190013fc77d18000a40778ef00126a89516a0738e53517000a7cf251600144e8a515000a414f960a280028949a2a139a53d13, 0x7cef9c002a545c8b80051b3e87d0004be494928004be48747222d1d2308e4272dfa3c002792df5be002702df5be0014649809c138002a554e8e51c800a2e4608c0009304608c0009c2901f351d00146cf3d1c0014368d800, 0xa46002820a3a440015a2aba134840002d0965969000092d375de36c2ca594004fa2d53be784ed9a90b2554bf8033ba5f4fea0541a85ab40960b68638662875a87d10a2346431bf9a3547a1f4324947d1173e7a3e00270a40, 0x9dc5aa7d51fa414969436d0ed41960d21a5347c0052622b4a4002a522a45400075582b0400526a4f4a0004a49c73d27316a9f2c469380094d498004d48592aa009d6a1f4843cd2259749292800a47425b652400124e6e0f6, 0x13b4b44e48613a0014a2a2138270004da92c26e968003d87ba4048490aa02960009012064000090520540c81001280f71ee001370f61ec0014a9e2d08a56001883c51214a80036d77a5aa928009df3c276cd48592aa5fc01, 0xed4d29a8009554a295d2ca66f229a000a4d4ce9980094938e7a4e694627697d32a6600298876a64000d2d306254c4004dd92a5469800034b3ee7e1a5001280d29a50014b8b7c80a5e001482992de5bc004dd92c5ba97000, 0x78adce8453b000dd9e452fa74002534e3a0745a8949a9493d2734c7a6f0348a35da713e684aaba72000b54f95694e0000446bad7400498228450004a69c740e4d8a6a6cb069b80054ca9519d36000a98530a600135216401, 0xa800014faa33546a8004959b869cd380054c895128009bb254aa9550012aa91d09a7d4fc004fb0ed4c18853e000a74c899100129a71d03a2d44a4d4ef1c54f470c691c4001480e11c200249cdd1c14f40053aa774b29e000, 0x9c00e0222a554ea503aa9f39926a4f1e451648d452863966a04f0b1542a91448273500024c4979c0a7d51aa70eb27c1c2a654a1115129092ca766e921952a2d439b63982c545288524488d19f2538a78139cc00069cd5454, 0xa8e002a2ca8a8c00253d450013ce51d440013daa154300120a43219a840014ca19432002a0bc540ee79e41b1a820024acdc3626c4001cc3d8e6de4207a820024b20740e000d3d4035514d2f9a88ac730004dd53b259482a2, 0x9df3c276cd48592aa00d1fa7838a92d2097f3ba9bac15573ae03991a494fcaacc444b50661a55a86ef9cad49a94002a21b2a92002501b2364002a2549a88002a3d49a92002a44dba920028b512934542734a7a900026f546, 0xa474aea80008f11e63aa7c8f200293080a9e00271d03937292518808d42000054e9d51aa350009c740e4dca4947538404ea9d40026d4950fd5380054ca973b606d4d0008d2a5c0ca980024c2a746552c002a554e8d11a000, 0x9407c8f900054ca9515a2b0014a6acc0cab40028b914ab2000eb50faaf56000553aab55816d57000d16aa0905615580055368b55048310aaa00284d08a0ed16aa000a0f54aa98000f269d88552001420483105600b6a8800, 0x94938e51ce62c329eaf80007127d4e87554aa9e702a353ea1891a8b36ca20d1a9236a5854f161001404134ef04c0026ea9d92ca414caa204c0980055a72d5729104babb578000755755740051bab75700022b3e4f02ad800, 0x127c1c32f65e00293566ace00040565acc000eb15562359400558aa354eab8e2abd2fe77561a52db5cb562ac957800504ac7590000a3096aa2b1800a4c432b100054a4308600004d586b0800ac0e9eb0800abf29ab0000, 0x96ac2b60005795725a3c0ad40b6aed6b0015a4f632ead40026d0baad20029104babb2d0004f209aaf0004e694f40e4dd3603c2980f84d0001d55e01f000a395304d03c0000b81b03e07a55cad9692c25901b00007257d68, 0x24d5c8001243fed8ab880092c7fcff80092649092000ad2c1d97101ae000249cdc2024040056a3d87c016ab0ada611bcd6f00148ab632bada610f61f06f35b8004dc3e07c0004dd308610004dd2fd5b400504ad95b0000a3, 0x51c166b7000abd0ba1824ead60027e42b85a93eaf00095554678d58abd53eb3b1165f3aeb40e20375ae5fceeadd5be95bc06574daa5d708655c6b95738b2d8abac590013daba575000a650bd740011e63b4744fb5cc00526, 0xa315e292d7a2d40c1c4d7b000149c4b89000a3551830060002534a49c73d2735782d54e27cb6da135e6bd000a1b29960aab1f55e4003bd72875abc000528230460009273746c5770013f2b94edaec0027e56badd5c8004df, 0xaf75fe9bc0db0045265d8165948ebd80093e0e19632c000b2d55880b0200206ccdb0000263d7e03d036bf800af95f4263eeafc000228527dcfb80028c9301302600051aa3035d7d000a314c83eaf8002534e3a0745a8949a, 0xaa738e81d16a2526a8c583a13609c4b6d3ac0c287acbb04002554a694928cd2d539c740e8b5129354629f523b04c65c4b6d1000c287acbb060025316a1c4fb9ded81061608004a69c740e8b51293526e00d20aa731e64d05, 0x22b311659913ac20188d86000a5061d8500129a71d03a2d44a4d4c7a7f4dec0c0d229610004a69c740e4dcaaa4154ec109014760cb2d23b06002534e3a0745a8949aa30facb53896da7581850f59760c004aa94d292519a5, 0xa4154e5fcee97d446534ef94938eaf92b94740e4d88caf760ebfd84147614b2cc3a4761a192fb486498eb080880d5588a4a0af61caab0003a6ec2b80092a6ecdd8000eac018000092a6dec38009be15c2b8000eabed7d800, 0xa6b41a9bd39a95536a7c11a832be3c926af71e9218b40deb0c930000eab0d618009bea383786f000a505a0b400091095d7b0015ce3ba7c25600277cf09db352164aa8035422c85724c0002bd620ae002bb4aa9db00681577, 0xabc58c0029053258cb18009bb258b158300137d5103a0740014f88daf60024992f25e0025f479ae75ee3d2430df1dd6fd4a5be0028b949a940027f94929200279b5da6a00276c019df3c26a42c9554828fcf197f3ba5f525, 0x1947218eb442e4d10002905325c8b900054aa9d11222000a7ce69cd00100663d2ea5aac9580410b9072c48009f92aa00cc7a5d4b41d5840830702e2a858e1e6c400051c1702e000518a642084100058c1d2b2b08002c1963, 0x2f93b67e4aa40e4be00cc72034ba96b12a01621a087ba0f62688b1f29901609b4460ad667cb440013fe534e3a073b67e4aaa0f006524a39361ee8b5129343be5f4ef2f939abdb1a39a50c70914283041c4b1b444ff534c29, 0x839016be2b456e172c68009db0042582d97d3bcbe50d94d3f2550f3218596c6000726d048658b00138e81c9b9db3f2554011461e5c9b412196280029454423c478009ff29a71d03a2d44a4d0ef9cd5ee4dca49e928e5f4ef, 0x9f92a897a0794d2f9a208fb1538e86cbf8033babc84bb1741ec658d6b33a2870fa8d94380052ea5a5aac696eb1a0027f90113740e8b5129343be7357ba5d4b42094c56eca41816e00136a4b4dd1365b98c09b0005aa00cc7, 0x1c4c52c64e89d76340028e9400bec600094d38e81d16a2526a5f4ef2f943676c0198e3cc8636e23907202a25098faebc8009304708e0009db3f25512f40f29a5f34411f62880d2ea5b4398c16a1c4d6555d8ca1c0027fced, 0x81a4700f58c6e5634004a69c740e8b5129352fa7797ca1b3b67e4aa80331c7990c6dc4720e225b16594d38f30012f9a208f94d38e76cfc95481c97cc72034ba8758d2d55f0b7405a1c0025358a9db3f255579682d64d3d07, 0x2d65b0b5800520a64b616c00125a6eaa253a5acb6c762d6002534e3a0745a8949a9db3f25540198f5e5a0b5934f41c7158d0995f6c741cb1edbdb9225af2002c64e89d763c004ff1de5308e391b1c0002939172200263c05, 0xa0e5b0f3c3222ac09b91e700129a71ce69493d27cd03a2d44a4d55fa1b3b67e4aa25f0066391d23907202a250a33aac59a7380f01810fa6040003ab026040024a9c0380001472a60a2144002a523a4740037d7a05acb6000, 0x54c2c0f38009db3f080d2ea5b29a524a31e61da988f300129a71ce69493d276cfc95481c97cbe2034b9a208fa1d3e479b591c479c798002033b67e4aa25f29a71ce69493d27cd7997d3bcbe50d97f0067750f6ed401a09a7, 0xa00d65a0ce934e1e5e030609743ac72a87a5444a23fcb200024c2a7455638004aa6255ddacb419d269de2d8d000a8c84909000a40d1579000a7ce550e00127d83306001402bbb12688001482992e6c080029416e2dc002a5, 0x9cd38a724aa40f31e64c01b21636c8d00b00d066587960d640002a622d644004ed9f92a903c0198f2fa9752d3cf29c5bc9b9cd2a2713029c936e98d902c60eac23120834020e05c550b1c3cd900013fe7149aa244265558d, 0x9c526a8952da5d3b67e4be16e79e4dca860536e98b44b112a903b4198e1e58350ea0e69e725798033a6c816a6293e0a2117b24ff025d115516400005271b648002a722e45c0052da5d3b67e4be16e79e4dca7950c0a6dd31, 0x9db31e7e4aa25e81c799e794e2de4dce695138a71b029352966dd12a62d12c43410f2c1a8759060ad66c98968d7652cad7c7f81fe88ac81e600236594b2a00235c6f4e1650002945442584b0009b52584ad930013fe53ce6, 0x132a1bccc99b6600029d2fa5f4004df5440fecb80052822ecb00094f39a7149aa2479e4dca860536cd2d31625578a9531000a40a9152001296535903cf29e4dca89b737ac800092aa7e6e4a05460a2c80002034ba96cbe, 0x54c122ce00040e1e5a0d9b000aa6ccd9a0001d54328a590b4c3fd990005aa98d7cb2f1aec9b05636c62c61ab6961e43e4aa8a60003c9e793729e543029b739a71ca5af33f2af56b9905f548d980f872e2987c000a7c3e07c, 0x6b4d06cfd0739669ce04c06df006b72a85e8126d000098330acf800a5b4b880d3194f39a71ca5b2c79e4dca860536e808f38a766ab94aa40f66dad34160a72ec9cf812d00635d95add672a587fb3b678002407656740028e, 0x2d479e53ce69c53927489b7c13e08bda1000a9c8f91f000a9886da00005aa96d2e2034c653ce69c7294f3ce29c83cecf4e913764e7c09622f1aecab72af81fe625a095403ecf0003cf26e53ca860536e734e394b40503d9b, 0x13f2af4c8ae479e4dca7950c0a6dce69c7296bcd2ea5ae44181ad57aaddd8a7008210a32da34e3019fd254384ffdcea0735a0023259838617165da300137d51042084002702bd57a000b559312d3ae05d94a6ce46d1000, 0x9b87d8fb00092c845088003cf26e53ca860536e734e394b6922abfe397690004aa7fcff8004518ab1512f45500129e734e3b21405039a778cef1165a4000a9553a2c4580027fca7950c0a731093cf26dffa0778ee74d3da3, 0x94f39a714e49515e4848f3b3c3d5a23129f95c86dda06665348fda1b44c60d6da3b482bd03da5458fea9b23457b5f2cb83001a2bc002a6726d0486da500129e734e3b214040980f4227d9dfbce6622bc5780054a2bc57800, 0x50c4894e20d428fcecf0009c0afd5f8007fd1462925f2700027f9e794f39a714e421338e808f32034b45792f95515409bfe01f3f2af42e4be84527456268cce0c1ad270971b08af0012807a1ad0013fcb552da5c406989e7, 0x792ec0028c5320f01e0004bd0295fc180829665d4bb9792f411270b3c0880049853e1d553aa59c0a402922a46567a4d49e3c85814592350c2c544987320e36cf00093125e702a70eaa99528440a41151922a2432a5438b1, 0x25e81ecdb5a682d65541cb34f3a6cc5917808b1fe8e46e447c24abf976002af0f385c93ab94fca5b4b880d313cf26e53ca860536e734e394b38a724ac95d154098127fc4e0083ff9608ace5cb296b2da5c4b90444d2d2ac7, 0x8020a9544a860539884ce27a43908b96c6e4dbcf411f0932f22244857ec19214bd000a324c04a978002501e83d0001474a00540a8000afa5b4b880d313cf26e53ca860536e734e394b38a725011e73f2af42eae5321274bb, 0xabd2ecbdda0b47692d2b9b458fe83f9d565d264578005205ecbd80015f4b697101a6279e4dca7950c0a6dce69c7296714e4a023cc7acbb9544bd03d9b6b4d05ac9cba0e69e74c0197a8b1e05919d70ce9e9e82d9684004ff, 0x54aa9920121935278f212350c2c544973542a2845a713aa8cddb58d000a650420800124ca29450012590aa150012590c21800124ca594b00040696d2eb42c4857d313cf26e53ca860536e734e394b38a720f325e81ec6cfc, 0x1e7685890af9552b257455026049ff1380213f2af56b97697d159cb2968610a945961320bdda0259159c9cb2996ccd044b52689525b4069716365cccd97516d22c34880d55319dd6d62bc002940eb3814c844930a9d4829f, 0x6243d6989e793729e543029b739a71ca59552b257455026049ff13802157a175724be72ca5a1842a5165824e8ad2ca5acb69712e41113458ed901e4bb0013fe96d2e2034c653ce69c7296cb1e79372a1814db9c539084d01, 0x5a6b4c004eb8c969aa5b1b0fd69c0049592d3683f09572c1f80016a2ab4f5a2da60013fd2fa2c29a95203414b1a96a334648fb1ed345a20000e81c82a056006d080051aa8c1582b000a314c83907200079901a5b4b857963, 0x1eb4c4f3ca79cd38a724fcabd5aeb94c8b08b1c20da2b30052d331ba9c1f9a5d9102c0010392f0280590a945296861b201400157a1724eae48b12f85cb4502ad3d8d8176998d87e22f6a2d1000a6c07826ad39c76a000075, 0x1385203e9b580002680e01552c070005282e2d580053a620c400080cfe929daa000a74780f0000a7551174b5200203c01b45019295a700131e004c981b32e66da2000a94528a50008b25da0725e3cc80d2da5c2bcb1b12, 0x936fea869f2803018f68f79df6a8c4408a236ac075acb62892d880054a89112000b5f6c048b96b5c6aad8800528a88488910013fd582a82555deaf5b00016b4175aeb5e000228527e76b80028d5460b8170009bea881edad, 0xa236ad2300e8bb6c8cd390b64000293907200014e99a33400152a409c28d93abe9b6400207c6c94d29251ce3a0726c463faa1a7ca008f79de3c0aad3db62fee1a35348a918d5447b62002361552d503e534e3a0745a8949a, 0xa951b23600009d1c027000a9952a384700001c49f92f3764b290544a982207553aa9553ce0546a7d204e1246a2cdb287162a20d19225387924f49a95209d4f2924fa7f5f40270013fe07d03a2d44a4d0ef937019fdc34, 0x65c2a0002a32004000016b524395a35b7001175234748f49f2db0007196ccb5db472f6d40029f5466c2da0009c2901f45b30013fe71d03a2d44a4d0ef8ba09d1b478720a487296b68ca78004939ba394728009bb254ac292, 0x3da3de77c6c81f6c6d95aa31102288dab01d6b11259205c6aad80910fca79235b546d6dadb8a8b716e6da3171500026d4951036e4005b7598d181989862f6e0004da92c2604c00051aa8c198330013fc9410058ec5cd28a8, 0xadd65277bfa80d69ad8c0c99132acc431870136d5188b59195122357196c80049846a8d4004ff94d38e81d16a2526abea7028607e7c345a9d6c4003fb8116a94f0009ff29a71d03a2d44a4d0ef936fea869f280329251c06, 0x5c6aad95b08696d522c3309b6e2dd57da9c07cd5000480edadd00081931e643fab6b0e1f2cca3e56e0004e1480f95f28007f48b115c3c8029c20643899132ada800310246d82b05510babbdb0001006534e3a0726d4f5ab, 0x80c7b47bcef355150d3db2b716c0d5000b616b6d800080329a71d03936a7ad5d6eb292925188ca1b0d2daa45866136dc5baafb5380fdb8000fea869f280329a71d03936a7ad5d6e1516528b5129352925188c80c7b47bcef, 0xa2526a00a9eadd26ed5db0b545aeca4a4b4d6c60646599132acc43109a654bb0e6b58dd9b32353d0916d9db1000111b3366000a40730e6000a40bb176000a40ca995000fea869f280329a71d03936a7ad5d6e15145a8949a, 0x9bd398b531870a25c4b8008ef1d0370e65b0b600028d5181b8370009ff40e8b5129349c0a1adab62002702da5b400151a9f36c6d8004df51a1b4d50007f5434f954080c7b6530f71506aadc5b1150001fd4ef94d38e81d16, 0x36d2927a4de4e050c4bdadb6e1bc730e78e81bc005b72d728da33666c420cb54f855c1be3d4764f91dccb27670a1bc004ff9c740e8b51293450cb5db159695275486556246b4db75b0658738976c425c004e3a066da524f4, 0x9493d26f4a3abf699a336637220c6601f32d6acebc165889b92da4e84e330004e05d0b100029f3ae75c000755ea658001769de0a829b76198658660000eab106600051814c298005283304b8009ff15671d03a2d44a4d49b, 0x990b2e061431980027fab455650e9ec69198000d53fa9de622d545594d38e81c9b80301837c0c8d3322cc097198242d6ab45574f43780080cfea534efb546a837c0c803322654312ed38e81d16a252687349bb3025e3496b, 0x2c40026ec969b4588472b11b2002534e3a0745a8949a93729251aeb0a6b8c0f9631b21dda0853000a406c8d90013fe0089612eb62cc14399103174000088d8d6c0009fe6aa2ace3a0745a8949a937004485ad19825ecc46a, 0x803018f6c0c8d3322d34ca86214c17162add67015058072bd5f12240a6000228527d8f88004e1480f897a80051aa302c0580013fe34da68186aad54a69c740e8b51293526e524a37f407ed5877ad70586ca6e4b6d061392a, 0xa98503ec0013fcd55aa94d38e81d16a2526a4dca4946fe8b101fb561deb5c164dc96e1392a11cd04b10009b52584708e0015b82c4164dc96e1396200129a523faa1a3dcf94e3a0726e8b51293550277988198ba0d55aa, 0xa1a7caa04a69c740e8b51293526e00ca4947018f68f73541bc662e80a69c0a1962abd1d80fd6eb380aa0eaf523a8f4282e00a6002702e05c0001464980a0140002a554e8f51e8007f501ad5bec0ee239c9b414483d57ac76, 0x228131705b800025ea746775e29ed900054e29c5380081957ad347672658dbb3116db4b974096a9c451a4db10013764a95a5d00014f9bf37e00240c8490aa00b100054ca951e0cc0015b82c41d0de0027fbfa9de622d50a8, 0x23b03271d03936132dc01f0a16ae0edbb001032af5aa9c740e8b51293526e734a4946fea0356eb380a837af523a3311ea240a058a109bfb62242d6a07b656e1d795556960ecbbc8b620004758363360c00503a2d44a4d54c, 0x94d38e81d16a2526a4dc0194928c7bc0647a8907787737f4c2d840ab4d531c30ef0013fe033fa4488f46655e8d9434f954094d38e81d16a2526877c9b8033987bdb2b76ebede1551de002c938605d5dd63dbc0010191eca6, 0xb653a83604c874f80170f558e3bc004df51c1b0360007f53bcc45aa94d38e81c9b94928eaf9969d45540fc761216b55a4ea00157a8b51293526cd287737f4c1f05b0a98132d32c4b64002af40f8d8fea77988b55434f9540, 0xb2e131e2372a854baa10007f529a868f73e5502364ef9c740e8b5129356c2d31888ab26e00c063db3a80fd3012eb8e1d02e9d4002533faa1a3de031ed3e5006a00a88ab3bcc40538d903ed8c0cabd38e524f49bd40e518ef, 0x9904a82c59812e1b00fdab0ef5ad63c76b5a14c0005381f1b1fd4ef3116aa869f28aa2a2a04a69c740e8b51293526e00ca49e9018f68f7abd032d88ef7d96c2d34ea0d965c26542866892d938c7e45ac7780054c872d9000, 0xa603847080059638571b76300384004ff1df3ae534e3a0745a8949a35450c0facba9d3a80043a89c99a3b00094d38e81c9b12e1b00f8ef0013fc543faa1a7caa04a69c740e8b51293526e00ca4947018f68f7b5414e078ef, 0x88d9db38005448150280052831863000a0726c461b937e6ed7eacd09e4a6a12d1458bf4004e05a2b440024076f508004932524a40028e54c13c278009be1a03400094d38e81d16a2526a524a3abf3bdfd40603f538cb1a5, 0x3da7ca51d0380326ea00a88aa14e60cc0add6ac77cebb310ce64245abd0322024b8ec0ba7540f49923470d970d0bf5638f5aee4a566db1622226d32ad12014c004da92a2244480080292e2ad4e18ce7d02aad6ce242d8800, 0x2ac0014a0c2184001528a214400253ce69c526a891e79c968093b6d1c34f5a92ad0013fe53ce69c526a891e79c926d63da01ea4babbb6d150385163af2ac001481561c2002702f3150001fd40694d3be86ca49c757ed48f7, 0x9c5390510c2b750d122c3f49673c33aad59a4809000054c48090000480ee15680051c19c338008ab29e734e394b658f3c9b950c0a6dbfa9d766219cc848b57a0657d09903cab1a50ed4c0dcaad55028861090a8569ad936d, 0x79e53ce69c5390d22f3550b1c3b2fd0016807ad776dabcc004a79cd38ec85012d569a9e955a10b34792b079223cd20009273724a8f2348d2c7900092b376499511b0d2d6680003c1b253ce69c7296cb1e79372a1814db, 0x85c939dc0a858ebc5165a0a9cae55a08fa10e4cab0009ff15691d400a729e734e2935448f3ce4950c0884c9b7f5018ab06c03c482caafdabd0b9273b8150b1d16254b403d5d7c1aa9c554f636d13658de6920000a7cdf3b8, 0xa2479e723fa2ac288484eab6357a173b8b4a58c47ab12ac000f3c9b94f2a1814db9cd38a720d9b4a6943b5306236c40054e0fcb2ec8cea00079e53ce69c5391fd1565fb64565aaba9c558004a79cd38a4d5123cf3924dd5e, 0xb228b066b96572242de8005283346680053a64cc9800520642de00094f39a7149aa252a0f3c9b7f455a34c0b8d93a9385bb5f94c173ae3312558000755ceb9c004e05f8bf00057d9d4bc6dd80053e7527500094f39a7149a, 0x66400270303b7c00253ca83cf26dfd0a21216c6a707e5e352e982fc5ceb8cc4dbd001698d2090348000ab5bd2ac002ded3d2aab2ede8002d529e734e2935448f3ce49515e64dbfa8d302e365951c36f2dd993596bf03b291, 0x2ac0022ad23a8014cf3c9b94f2a1814db9cd38e52bfa80c480ab4ebb31322af40c3496f57ed4b8768b12a4673c2a06431ecb7ead2d8d08240002af1e793729e543029b764ea73ad5e36fa969a50ec105995bf00127c1c332, 0x1d23a4001e794f39a714e49c6dcac8ad3b403d6bbb6eb7a0014a0d4b62001528ab8ec00253ca8af279dfd406b310ce1d4c848b57a0657d4e10ed162548cea06341568816b6d88cd522690beae75fa0014e9a334800125c76, 0xa2479e4dca860536e71ca59c95e5fd4062c65f6bbd30522b4da0d91a116b41e008458952c90cd289028bdc0c9d40ecf602c2c4bd0f083b0013fe53ce69c7294849e79370199f8858ed6c6df5bd90c0ec74b4307600249cdd, 0xb7a00253ca8af279c362e7348a46734e29c938dfd406b7adda3b22435ac616989619b646d7592a106b4004a7951018b10cc5036f64319eb80000f602c2c4b994099e90d6fc004ff0a75022ad232400b97e86c94f39a7149a, 0xadb4b9740e9b7a8b1124bc0116b6e089619af1236591a9cd141d8001b2ac43b395687682e08000d879e53ce69c539254579b7a36558876172d0dc3da0b7a0014a0b9172000f3ca79cd38a724a8af225866c6cb2553ac8b49, 0x14b0192a0f53cf29e734e29c92a29752db4d53ac9b4b9d245ec8da78ce0a92928156566219c68083320f440583a1301dae72d8624900000a75022ad232400b97e86c3cf29e734e29c92a2bcbfa80c0ed739a45236fee01ad, 0x5fa00253ce69c526a891e79372a1814db9c7294b55a672d3acea8e18d26b4004a79cd38a4d5123cf3929752d240c6cb55a69d76469b3458d31b27512000129e734e2935448f3ce414a48275c698d9656c8cea12cd1490000, 0x9cd38e52d963cf38a720162406b58d87e5fad2dd7b969d225a7c46bb29656625bab3e3092fcc08035b963dbd7f967a1ab06482918f4c44b676c80b0005467a4f48009bea3432dbd00129e734e293544a71ca50ff1a6364ea, 0x79e53ce69c5390904e98a6c16298003cf29e734e29c93a600d3193544a71dbfb33662298309916b98350e8a6000f3ca79cd38a724e39d3632ccdbf000dbde016a240001164bb40e4bc79901a5b4b8579636243d698ca7, 0x25e3cc80d2da5c2bcb1b121eb4c4f3c9b94f2a1814db9cd38e52ce29c88b00b1cb0f541cd3c0105514ee00a5b83666d404cb3103264016001004f3ca79cd38a724e922f6467c4eb8674f4f416cb820018db05a7b64675dc0, 0x3200026d0bf17e000b1d8e8000e5592c70937100029419632c001e793729e543029b739a71ca56365aae13050f3699a2ceb3ab70c004a89cd4f4724eb8de9c6e10003cf29e734e29c94d852ceb637702d3079b800025da07, 0x482918f4c438896cd1c5c4000fe8b1b121eb70c65ca79cd38e5287fb814c4f3ce29c81e5a5ce9b84dcae22d00fcb40001639cd38e5401b8d71bc5fb1d308480c802e4bc68a000395a00003aad0344001480524e0688c838d, 0x551196839a73817148f91e0931a0901904e16fc2f46602c0014685e0bc0015311e23c001203bab8a001fd0cb94f39a71ca50fe58d895a11eb4c6cb1e79c5391a5ce9b84dcae23960fd6ea7c46bb28b1e865bd7f967a1ac00, 0x1565f95b89500129e734e394b658f3ce29c92a2839a73817148f91e0931a0901904e16fc2f4665a00029752d15e58c79901625685590420832ed0392f1eb4c653ce69c7296cb1e79c5392540167f5702e187f196b42045c4, 0x5302c544973542a2845a938572ae56caf3f46b9dc9ac12a2540049f0eaa51514e0930a9d4829f07136a4b28c481384292a59bb26d45921935278b012350c27945293868794dabb9548756033fa8d9031298952d00f9f4b8d, 0xeaa51512a59c1261538449c2a3920495936a2c9092350c2794c0b15125cd50a8a116a4e15cab95a255f41ac05eee4db8ab5e80bc0049595e7605580007127d48075528a8952ce0930a9c224dc92a9024da8b24248d4309e, 0x940f5f982f0b70141f16971a370a997e12afa0f31fa6ec360b21516820f80003893ea403aa94544a967049854e1112049554d26d45921246a184f298162a24b9aa151422d47a931f66b1dc9b7590ebc868950000e24fa90, 0x49e0f919c067f503129a3212b1a12a03e000ff61b24712a0014f875528a967049854ea366fa8e08aa31480524813866e493544a764acdd86819032c5480332a6424f8572ae56caf0b30ea4da8b24248d4309e53126a4f160, 0x8937d5285208b2555328e48126d45921246a184f298162a24b9aa151422e1a06480332a640658a81281ec3a07d2fa0442d0bb6a9199d57e6ee4179b7090ec81780051d37d46aa554ca9e4c4340caff21a864875006654c8, 0x2c6c487ad31b1005ad0ab208410503ca79cd38e52d963cf38a725017f468ae05c30fe32e32ad06973a6d611f0931a03f5ba4e0052865bd00cff21acca48d3222b82f8367fca2a366ca0bc0028c51aa403aa945453824c2a7]
private def sub_c_0_1 : List Nat := [0x1c36f1d403e00040698b121ea4bd63ca79cd38e52d969506b58d87e9d606d7edbf72cdc84b4f823f65632dbab7a640c418463a3241e83e8f81281e8008ff1a13484a00137c3083e0001d57503d0012ec978f32034b6970af, 0x94f39a714e4950c0a4d83d07d3aed331ba9d64da5ba822e0f400591b500f800101a62c487a92f58eac8f3ca79cd38a7203d45628a5e04960d322cc03e9d36fd8283d00129e734e293544a543023cf26db95ac2d569938c69, 0x56410820cbb40e4bc7ad313cf26e53ca860536e734e394b38a7258805e0f4e587aa0e69d540618a72f024b0699166032ce96e52f4b502f00129e734e360b66adf86cb581940003e877662a64c80c2000979016243d6989e7, 0x40f6855904108405817cc081107663cc80cafea77061b303241e816000ac98950734e1e5580c91920007ad313cf29e734e29c938d3886c7f566a774e98a72f42496a6e4324005c319619400016a5d4b4579631e6405895a1, 0x3cf29e734e29c92a18103d9d2481162246e45a8723d215e0025520725e0583b0f305f29e734e3202d64b5096b2e26d69ac84e3264328009fe4241e80011e23ab582f00079e53ce69c539079901a5d4b4579636243d65d92f, 0x3cf38a72101054326d50d89893ac328cba7b3a44d8c9001311388d80003ce6056b9544be80ca79cd38d0381605ed6a774010553043b34134f41ecd9e79c53901e901a5d4b6044164b705032ce915e45ee0b3767e95064800, 0x3cf38a725012034ba96d9b682d68d39c09dd67e008c921254674b590ca5a84b597b38aad5bbbc084124b0065000901d9960000f14b5096630544004c453c424000f39815ae5512fa0329e734e340e05817b5a9dd006cfcc1, 0x95481c978160ec0bcf3c9b94f2a1814db9cd38a72101a5d4b4b55976ecade7484108507663da06dc324d3b93092b2e4cca12a200253ce69c764280bc677828824aab19200079d6b95481c978160ed30017ca79cd38e52d96, 0x9b739a71d909c539280901a5c544b259f7f4f19389a79d6e6ed31ab6ec544000f52c93a6511682c80007ab9baa869c3cbc69dd006d036e7788920337a1b0691909912d0001e2b7679269ed30d89d6590000f3ad6196bb8f5, 0x6ed3aed31640003ceb5865aee3d65520702c1da6002f3cf26e53ca860536e734e3b2138a725012034b8a8896197019fd3c99dd28a00b9bb4069db73bc448544000f3ad6196bb8f595481c978160ed300179e793729e54302, 0xb3ab98bf1ac0ca001472a651926146cdf08e120018020b46b0002a721c5f80016a213301fdcc253d29e734e394b658f3ce29c93acb4593b40adece84c0608d006969001006d116800079e4dca7950c0a6dce69c7296511d5, 0x96b9a00d6e36a0007abc605c0b601c01a23682d2ae66dc124b48000ed57a173b82a20007981605f29e734e394b65ac85012034ba96cc0ad72a83b12f40e1947ad772a2a7a043fb21210a613c634e591cd96a6ec5a69b58c, 0x4a0024c223446000d204b314795278000eab90f280053a628c50009273754e82504a00253ce69c7296cb1e79c5392d017e98f004b44114be8aea65ba36e0007ace99c7642c62cb2d26d6d04014be8aec6969000db9c9849, 0x80cfe8b4da02fd31e008034be4b5a98250013fc9692d000db9c9a242d20007a9e793729e543029b728a734e29c93a4b54e394b65ac85012d33aec99b76dce4c8f32880e69012d6e6f4d4d1224fb31322004bc446b2e02d7c, 0x955155ff42eae497d644568680c14c24686a094004ff278a60001e794f39a714e42023d4129b704a00097caa8ab3f089169b40ef0db8009403e0b480054c448890001ea79e4dca7950c0a6dca29cd38a724e99c7296cb025, 0x172a44da8003cf26e53ca860536e514e69c53927496a1e726a890162a219417901a5d4b412896b2eadc20aa41ea6dd659b5b4131e00c1c0b8094003415904beb94aa548000f3c9b94f2a1814db94539a714e49d2095a092f, 0xb26b40002e65c6125520003966a5e31a9001280d49a9001288b502f94a6d65557725f41c3cb5a397006b717d59163275b21b266dc001e793729e543029b728a734e29c93a432816af23cc129b5954b34978250013f21717d, 0x950c0a6dca29cd38a724e91e726a890162a219417ce3b21296bcd012034ba9682536eb41721cb7fcd6897825001006b72c8b195f018437875439720001ea5a8d4c018ab502d056ea0ef19b73bc23c891bd1a454963275b28, 0x4d51f8128001eb5ddbb1b70012a80780f0005a879ca79cd38a4d51202c544f3c9b950c0a6dce394b5e65102540f2aa2abfe2715c92f9cb4565981e4565e297ac657c06165ec900a01a8d012800520a64b316600079e4dca7, 0x876b90004eb94af147ab5a6b272e9ec018665b0f42e4000e6ed34a2a9c26d680001e729e734e29354480b15105e79e724e3a024069716a04a26c4b5939f13aecad366e447c8f00f25e81c0a1b7682d6a839a72408920a26c, 0x950c081ece3a02f147ab5a6b3644900af45901a0a3d2b849b13537223e47a3f2ea0004bc128f394f39a7149aa24058a882f3cf26e543029b738ec84a59c940480ceb5a141cd3ae49d3289ac8f5353006cc5a0990e52d254d, 0x93729e543029b739a71d9094b40464b417363d6511d57923240012f3cf26e53ca860536e734e3b21296714e4a02406839a7380baa74ca2b18d647ad77352f1a00d6eb40bd1ca36e77832452a2480c324001e794f39a714e4, 0x2c544179e79372a1814db9c7294808c98aaff8079cb737288aad4e136324000251e729e734e29354480b1510ca0bcf3c9b950c0a6dce42034b897ae41933f2af42e0289396850734ebaa74b591eb682d1da4192000979e7, 0x2263e08bd918ce4ca00c559da4be404862dea044e31880c2944e000528a8822aa607127c3aaa554f3826e493246a1858a89160a4c4f29a27837db78f61f11507c00054e44c898002ab5384dae400009479ca79cd38a4d512, 0x1e6ffa2aa5f8ad2aaaf42e49c4e01e1e793729e543029b739a71ca53975e40b06536b5ca7e00f04b38a4d5122a20bec84e4a02406972e47402729eb421eb681e4b94468270003761eab1da1134138270004e29c7298f3ce4, 0x41a194004dc3e6094000f32034b8f3ca793739a544e29c75e58149a9c9296c84dba24058178652a209464a07955155ff1389f957a1757236a72c1e2089902e665a9134827274ca2684bc47ad8c6f53363225202c00064a07, 0x228b51b28009c0b516a000abd0b8f9aea0013fc951f300005a534a494728a8792f40ed149e00002d29a524a394543e71cf4a1a3ce2abfe27003d2f9f2954048084564300950a9450caf4da409c1920024acdc35c27000299, 0x9817ad73b30003249e07940e4bc0b4a694928e5150f9c740e8b51293526c79901a5d4b67e56bae4baad5aa86b361182963082c48d2ac8b180c16c05c097192333650bd6b9d90009ff38a7355e9f93b61712a0b0938260a7, 0x3d5bdb6e778895f40001eb379f610b1425a1bda5243306dbd80054e2845080093042c858009407e4fc800a5c4069681694d29251bb2a643249e07940e4be5150f1e658c47312689685642a85656301805c09610632466, 0x94d29251bb2a643249e1a794543eaa20725f38e81d16a2526a4d9b69e937a734efb5357e868f3766e7da11f91ead12bbceb7d101df63946dcef11a11c8cf1911304c7d212c9e0005b4bb69ebe900138176aed000a9d13226, 0x2dd43e81c9b2034ba96c05af8adc2141db575b9a22a976400200c068367e6645982780000b4a694928e5150f9df6a6afd0d1e64069752d1924bd03bb2a644f200ad8b187e60319673e4741559c2c6db864800a5c40696816, 0x23a9ae0a3b20015b81559c9810220b2f59dc475fd4144d6fa00052e2034b40b4a694928e994e31925aa734f49f25ba5155fa1a3ce0093c23aeca64598b187e55b9960855b81559c5eaecc0001694d38c6496a9cd2927a4f9, 0x765632be5978c919421255502fee16bb200139a53d039376aeb72be85a0003aabe57c001d93b3a5c4069681694d29251d329c739a7a0c99f25aa5150fa0745a8949a93757c79ab7084fa2881961ead12bb90bb56dba04416, 0x8ca10940c2d1920027fce29cd29e86ca6abd3f276c2e49d0c281c9bb564a82c01f5523e87d00002d29a718c92d539a524f49f25ba868f3766eca63c1c836949fd1683f2ec8003b302d29a718c92d539a524f49f25b879d2d, 0x54a8c1180008cb6b1b2914098aa5d90009cd29e81c9b0a22b15f16e000a98560ac00157879c2e49c05a534e39493d1039387fe1949500002d29a71d03a2d44a4d4e69493d079d2d1925aa7c96e7653f2b58fab195f2cbc64, 0x946ff82c92f0f6d145c00053aa7e49cdd52138153aa554c11022a8e9bea503a92253648d438b1510a2cf249e934090469a35221645c2ba0b20027fce29cd29e86ca620e53c8349020c00249cdc20c418004e1480fa9d9800, 0x8f93e453915460e15febb34144185c1f24b841e118741906d16b9e2386ca9a298625e5b0081fc20c0026e1fc3f80014f9e23c4001203bb5ae0024acdc3686d0004da1903200028d5181d03a0009c0b5c838009c740e4dca4, 0x63038ad33050f24180036520e6d0005930fcf00d390700040464ceb5c957a645981e75ac0b4a69c74b616842083052035039376ae1724ea2d44a4d2eaae5462524a311939abd9b69e937a86cefa5c5b82e3b23229ac4db72, 0xa5d4b59731834a5a87110f8aa4bc0a305b4c1e4878003684bc87bfe7807c887800ac6c15e007b05ab1cda0001e75ac0b4a69c74b616841a0726ed5d5e99145a8949a5d55c864901a5d3aecc1068c93366593825e81eb19b4, 0x85b018211064e2136d610f9f26d22abfe4567c9e010600043c9555e1e70b92701694d38e81d16a25269755721933989781420e12568aa81486d0002a71482900012a1e605a534e3a0745a8949a5d55c864c9b94928e86901, 0xa5a43db28a614f1a9fec0a432952323fe7f44bc8ab591716102e0b800005a534e39cd2927a4f92543ce81d16a252697557219326e86d5b7fc4bc0a107ac643c0012a02d29a71d039363ceb5dabae4326734a49e943480d2d, 0xb5757a64516a252697557219339a524f42034ba96cf9171156cc12f09a25c87dac1c4109acd841700027190f9cd3be5390f0003ac8eb7221e0000b4a69c739a524f49f2418955039363ceb5dababd0b927516a252697552e, 0xb2b6b18e91d31f0505c00002d29a71d039363ceb5dab2544185c014024ff80814b4304c50a9456c8050000162023269752d630388950f394d38e81d16a252697512f028c16d30790280000b4a620c474954e3a0726c79d6b, 0x25f4b880d2d02d29a524a3a6432671d039373bc79b182d43885c02f7d8d647abbd78a14cd3a34322b42378b8000058808c9a5d4b58c0e22d52a90392f94d38e778f3688cb982b59b421e4b1aa9b4caca7581b084134360bf, 0x532800f3000a0e69cb61e86ecf14b19b400129a71ce69493d27ccaaa0726c17bec20cd65a08e2a0e69cb63c52547a23c906001370f312a00129a71ce69493d27ccaaa0726c7a9b777af14710a634f1a9a290600005255207, 0x9cd3d27c8e2368d04b1b12b427a15904108443e3ba7d4711eaba3d078614c8a90f00038ab9c79a1b2990027c7a11e829a4522b0220b10f4d7050878002d738e819b69493d26f1e64f906e02b833f952d0000020443cfe000, 0x17020296d2e202050798c994928e994aa25e81c833449c739a7a4f98f35cc87b592c6c48f455469669c3cbd02d75d18ac7a13243c002945442644c800ae71e696d2e2020507981619329a524a3a652a897a07170419a24e3, 0x9493d08096a9f226c5c00019205a534e39cd2927a4a31e64069752d0292aa9912f40e2e27c90668820087a1528ad88711b4682e98b189c624f42d0853564b1c8ab7272c1240a00095541cd396c254dd9e29633680000b4a6, 0x8f43495604b7804505340d3680014a0d21a40027f900200001474a00640c8004a03fa43c000149f92a90392fa5c4069681694d29251d3280338e81c9b1193bc780f368258c47312b11685a62c7a18418000c902d29a71ce6, 0x1e669cfeb5978a3d4da0000293f255079a0e3cc80d2ea5a58c47312b13684fe8000293f25520725f006638c902d29a71d03a2d44a4d49b9cd2927a50d1e6406970e21366de7c906a0e69c3c9b42d91e6b990f0651dc8027c, 0xa757ed498f7482e00050194e592733c99c7640648009bb258b88b80013764a95e02c0029752d2023cc0b4a69df4365255fb5328c648148033f25553240e2e0da1061ead1017b9c78a7c80a0001706d00a4fc95481c978c9, 0x8aaffa7e55e85cba9159f2935436891e7771390b4da51700007abc5a5d4b6919ec17157a1756b5d526a89516a28ee281b9b9c6b92531e75fa325971b51700007abc53d948da257736e1dad339b0367c1bc816170326534ef, 0x9b83f4798001703245c0001933f2af4ed1eb0b9e2a4e34f501ffbfe350324004aaa0069de28c90014ba968b897d3b600cfc955402bbbc505b48cf63446ec2dc3b5a694c389cdd8a9d6200862ab77a0785c0001eaf145c4aa, 0x2bcfb0b2a2cb1d000830003e642cb2a2c806578004ed93544a8b5039c7298f3da49c9680830009f957a76c2e5d493a4d512a2cee281ce394c79ed1da49c96807e8009540480800f4300950ace8356f4c4e0f36903d400493, 0xa0739a511b6a2d26c50b9fa246b0fcc9a80e949bd9ab0686d00028e9400d01a0000eabdcd58003cf29e4dce695138d814a59b672cd40007f45a0fcd0d78d404b880045963a0015e00141c7ed77aa4732769069c540e4d9cd, 0x94728a87cc780f072c604159e6d0000b83983d6838fdaef5483cd3e3800529710698f004da4be16f29a87ca421928cb2ca2b1ce51fc84c59e1060e225068db88300080331ce615e7785c4d44a69df436524e3abf6a651cf4, 0x1280ff1b4001260881100004185c1cc1eb41c7ed77aa41e69f1c08026d0b8a2b350ef2534a49c73d281ce69bc6d850b752e200200cc70294ba5f0b794d43e5210c94659651394368895b703459f6302640d368002534a4, 0xb5328e7a5039cd28a6f1b6936e7dbadab7d8595ca23486c2d4ff242ae64910ab485242718a9fe0007e51a43b097302774eba0745a8949a9bd000883e906013006c0543288e33b6e369050fba304d67f4ff0009c2901f19fd, 0x3cf29e4dce695138a7183daf2c0a724a5b2136de3da09d2f1a511a925c595ca20ab310ee6454c1ea002c653659f0191236e4000d50500051aa8c1a835000149c52000013fc9712e0013b69f577a5d29a77d0da1f29271d5f, 0x95528e72ca29cce6e53d3294c7b0863bc3fc00255106947289cdd320ed39681ce693729c51d0faa87b1881710012927491294cd14f3ca794526e544db9bc418000b83983d43c9c0a0e052970fdaef4faa91062e33b4ff501, 0x9be12200847819019fd2529dd0566025a0b509213c0f4d0b400052da5d4085c0f58033f2bb97198e0525f1fe9493a6531e794e2de4dca8688c08d8cdb944e59052cfb18132069fe00131c20834838828005028033f2bb971, 0x3f2e5a86d0194f39a544e207b3958149a9d241a893458aa54489d23a12f1de30db144c40ff0003fd4b6975021703d600cfcaee5c6554c7028e6dcb0766887b0d8a0a778ac9685369d70367404c59e5c40028c930a395328d, 0xa0739a4dca70ef29a86d0f68a4447bb96778136ce1fe000a94889110013b4eb39ba05292d04e994cd1653ce69c526a891515aeef2919698aab5c004a7950c0a7303da048ad160a28ab55291b1078e36d6b8003ace6e81536, 0x3226fd6232a000758ff4eb9d0d1676b9ba05019fd2d794739681ce6a2d26ebdca7a241de5350d9344447bd185d4b91cb3bcaee6d085d9ca98aca338354a8c7dfe9bf5ee001753440ecb90004ed3ace6e811fe7f4b5e51ce5, 0x1ea758b8af73fd3ae743459dae6e51ce59e940e734dea2d26ebdca7a241dc464a69df268782ea5c92aabbd54a46c41950a3222442cc400990b90001b1a2d44a4d5180294ba96b966d88d2ce2b20821081a0358c8d5d8f84c, 0x1be000b1d02a5b4b817b1298e82ac20020024b9720002c74ba96cbe9da2dec23124145c400163a5d4b65f4ed07423d593124143d4005021703d4eb1719da7fa75ce868ab92522d794d641ff501a46f185c000a5b4b85c502, 0x7f4dd1d4536324dcdc44e9b18b3d520410840e81cc1d5ee00253ce69cb68271d90950c0abc9e7937409b631014444889bfa6e9661d44c846864a0038844706e09c0547a9a5384187124b97b80095139a848df8aaffa2b25f, 0x22e39179b8300129e734e59d2c41b9b6cb84289fd37b0002e0b1d02a5b4b817b1294f39a728df5ef31e00a0a225611b60022fcbdc000b82c740817ca71bec4296d2e6246c6734e3b212a1814e53cf26c0a5a06d8bdc51113, 0x950c08f3c9b636db452d9122f019fd3a88ce951d9000a0458c17ca79cd396d03456f72a1811e7937579c1ba870a57a0032c7f2e5861189099645c54eb075699738d914adec004e1480f7dc500052061dc28009cd39674ca8, 0x2d27bad3345764434004a79cd3945c2e4b4058e8152da5c0bd894a860479e4daf768b3a5bd8395640d1d95a6b8439275bfa751645160f421a0001c07554b27e4c2a754c48491a86160a3d4990d1e8f787a00094f39a72ce9, 0x9c538e4d4a5a245c41790d39854d885520f4ff8868002a854ca980054f381482990881d552aa692b375430b09362c544973542a28a9bfe8a272ca9800520550aa00094f39a728b82c740a9752d05ec49725a021a7b22a80f, 0x924a154280086c2553b446764000293927240014605f0be0024c22f45e0003aaf25e40027f9396f6000b182f62138e81d16a25268db4a49e937a73110149001baa065ee0014ca0640c0007150f6e65c4000b82c740a53ce6, 0x3d8c42a99b1a3129251c9b11939abdcf49bd3bc7855f028d157bb966d94d91a10b2d10019559c6f6bc9594030821081a03583704e02b578cf19917a6826c17d1eb92764965428bf02cb01ac26b0be0003aac058000248491, 0x74c7e99547926c002501af6540026e1fa3f40026ecdc92690270aa253a3707b3c16e0f98b696d000a9d0eaf70008652a41b50a002a6467068acadc59c81a4d8003fa17058e8152da5c0bd8910d94d38e81d16a25269754aa, 0x13fca19360014085c16305e436534e3a0745a8949a5d52aaa9d2da5cc48f64a49e928cb8b450be445cb36c2164d826d365a017c0016305f54dcb54ca5b4b9891ec6d8c4281c9b36d3780a13650add61dc36b0abdd0116d, 0xa5a1042103406a82a09c0583a164c2936146c763300917e3292c49150a0014818530a002878e217058e8152da5c0bd894a69c740e8b512934baa551eca3139abdcef311306605840820d58f9f38370148a136780e4512143, 0x30a4d98ec6672230538a3d09412800294182304004007f40bcb1d84565670b4271810d606526a63b090c28ca0010060aa556b000017ce3a0726cb1d2ea5aa16c22b27f76704b96850a002004bc2bd38e81d16a2526a4dd2e, 0x3ad26a89516a0738e52ca60ff29d88dc21c217c3f80093ec3c2f80021b29a71d03a2d44a4d5189362e0b1d02a5d4b417aea6252a8f605faa838a87b1b286fe88abc06da42e004bc50a328208420680d50541b8270160e859, 0xb2a63ca1c2431c000eb502a5b4b9890140820d43fce2a30baa81ce69555ee539ec63f298f988082701588b2b2865558e81b17e1fc0029031c50c0049a0ff44a8b5039c72986531b21a1fc002fda9c434001551c31a465000, 0xa0ce78e02e83622e1b752444a63800526b022e00004a40e1fc005020294ba968b82c63d41784a3ac1fec22b2ad60e65518e94e4367331165f38870c9aa24128003123d875a534ef100c4595b2f2aa38a7581b55e2fc3631d, 0x83e1d0a7a84298a01c92e2764002702e25c400146a8c0e0e4800523a12c418f8009fb2aa534e3a0745a8949aa3139abd9d6a1ebf587800aa7552aab45aac2401731a5fa000c79bf50a00281ce394c63c004019a90b255520, 0x502fa4001b41996b1f4800837079283e3000fe8b45367be00200cc7a0745a8949a76694a0a41e83696940392777096140747bea11713b30013fca7bdf0013fca63bb0010060abb24b4ecc004ff98f0920e503a2d44a4d427, 0xfea16c51001302cf90998303ed54164b69ba13c2d000a314c8400800018fcaf42a4beb4b49362ba18942300161cdcc797d4002534e398eec9d9bfa7640025350d9c6eccb43df807000fca717c6fa60abb24d4ec8003e9, 0x9dd30e923a71b114dd38009db31e13c0d8209c2298009da88a08c2700075a7ecaa63e24291d092e354e78ca69c740e8b5129352927a4a3764fa9d34238f35cc205748f49153ec518ee525670308129e2044164d69ee13949, 0x12fab5d30aef29a524a39c740e4d88c9de3c16434269d65e3f80094c38a879156df1f0004e3a0745a8949a2204460046a00075a87b428a80027ecaaa4729a71d039373bed4d5faa6c7e958903ace6ca4cbf9db006c28a3, 0xad72a8485adabb2f4004bead72aabbd30a173025347c8fe7584032b121286514eeb312ec004a69c7434269f9241288004efb5329aaf879120e725080097d5ae55523aef4c285ca68d51f23f9d6100cbd54b2baf8241e2c91, 0x97d5ae55523a615de55cad94d38e81d16a2526a524a3936232778f09233225d91097b2de5892f380b25a8343084d40004af9632cc1002196b2da5880097d5ae554c09df6a65355f223285ce55d97a12e61d981b12f4004be, 0x6a12f8be3500013f5d3d77a6129a555238a8f144832b100d0a84cefb5357dd939f6a11f248cbb6a000200ca69c740e8b51293526c881118d5576645ad9672ec0059899825e1a43848b33a224d09660025311109757648800, 0x5f6002b02fb5be0028d9f931c00276cd48592aa8f926a1e75aaa4ef9e10065f40d0af535385788201da88d53aa35b1cb0570013b603926a1f47e9a9d69df3c26a42c9553c608adf95e1fcc707650a15d87b500ae00277ba7, 0xaf3fa8150ba3f15200d0697f3b9ca342a6f3907102d6284980051f9df3c276cd48592aa5fc019dd480931d6a1f5502b98e5bf2f4e62fb9c95ea9f057001410534e40012fe76c019dcb7d60afb97a002a22fb5f60028207b, 0x8592a82bcfea0542e8fc5480341a5fceea6d4de8043205b4328e31466a38a9889a8d2f42a583ca3d4e4004f6134268004f71342680009a1302663d09a0014f4aab42a62002534e3a0726e0084b1474e6800009db352164aa, 0x9c4fcbe5ae40000ad689e358c004ed9a90b255401a813fa81506a1756e2a3145680b6a0000a4d53aad80094938e7a4e61013e5ca54e0013be784ed9a90b2554bf8033b9b6d20af0758c70765bf54ea000024d53e76cd4, 0x9e9399aea71a154e1ca3ee1016515a1556ba00271d03a2d44a4d4a49e939a63c0d8204dac0b5da134e1ae8000af3fa8151fa73502988e224d2fe76c019dc12c16d0c7d75c81e4328d947abd51e00063cebd7a00146eb9572, 0xb590711292600003c0db5da140010392f26a82daf35d00125905a0b00124c9a93500129aa74019c740e4dd059de75d609d700100671d03937416524f49ccd7683d38728fb8401d7568554c8c6f3ae00200ce3a0726e82ca4, 0x52a498004ef9e13b66a42c9550068f8579fd40a8350b24d3ae9ac0da63565c355b096ad02b800a3e15e7f5028a93b66a42c955006834bf9dd2f89354fa7350071531ac7478ebac155744538d23a144bde035b5a482821041, 0x9db352164aa8032fa75c0d84f14d4ad4da234d6740e2a7947e7f04ba16b8e74000a053f86e51e780dbe8451f00073016ac7a3c0026ecdc9263707b36f1b80029312652a001532a754a1127029f92e48891a9c516850f24a9, 0x97c75ac618e5bf0c81684ba1890e9cd1da9d612c3c795be0028d90fb0800011d42a9c002a2023046002a7023046002824f731e08c118009b4a524a823046002a0596a9c00252ce39cd29ea000054a86e9c8000af58a77cf0, 0x5466ccd9800047716d180097f3b600cee97d30e1a0d84870cacd800a0825ec500080331d12c1c8408eec4800930a9d1da3b001352164019fc1da9a5880013a02bd629df3c276cd48592aa00c549fc1d96fd535be0025fcee, 0xb8e002a21da3b40017d3b508d71800526b1762c00079120d06e280097d3be780e25c744687ced9a90069158956953ec559bb5170202dc34ab6b2d1d49b880020fc2050170c0051726d700003fc81295ad65a33676a00029f, 0xac53be7850f80238a9e4fea173a1114f197cb8e88dc41b8dbee29cc56962ea7d8ab8d66ee3dc07f90252b1db73c81ea1dc40002acedc798ee09ced800a4c09c1380053e76ced8009a90b2554f17f3016e1a0873c2aced479, 0xb083faa74795f754e83caf1654f985c54654f02e380025e81dadb2a001368590b200149a8d8fe1fc0019509c8f227000544654ca800057ac53be784ed9a90b255401a1e38a9e4fea177102582d6df710004ed9a90b255057, 0x9df3c276dc7b9171c004d48592aa00dc89fc1da9a5c8000d0aa7dc8b90002e4523557716e4000a16f01b7890a62aaeb1d0ab90002e24e80af58a77cf09db352164aa9e32fe00cee97c0b68659bae562a19243a734768e09c, 0x9db352164aa0af58a77cf05bf62285ce84452fe00ceeb8971c25d22b12d0ae454fac6aad6092f4e2d6ee4aaf41410ad62c10013dae4dc90013dc4edc900149ae45c800129271cf49cd4e1a10802aaad2e4000b88b7c2bd62, 0x5be00274057ac53be784ed9a90b2554bf8033ba5f2dfb1142d60dc49c940219243a737229b82da18c528ed31a39612b1bc58f27e903bc85820026a42c95500448079b8f716a716d13972000504b0b71c00234a6d09ee2000, 0x1654f8e030b69a4bc2b8003ad3b66a4fa97a63a06c11a352f4002c12d53a02bd629df3c276cd48592aa5fc019dd2fac450ba0148ae3dc598748c6c37386547121d39a3b400004fa2d4b7d8a02da000027b2df5be0027bd38, 0x8592aa00cbe3ad43c1858c82103688d7c0994d6aa502ac55e03b553ad9545cb0fe0013be784ed9a90b2554f197f006774be0af589114e85833ea801d6a1f2f4c704b05b43219243a734768e09cb083faa74795f754e83caf, 0x9df3c07f5889a90b2554bea4b40a85b862d438a98beba6b58c36207b291adadbed97a3a48e51183904c28869286ba5748005181a434800a2e4708e000a2afba5e8007dce24b53ee0013500f04c81ab04000579df3c276cd4, 0x9a90b25550b802d36d1b431c54005652f40e732963180fd400005041582b0004ffa01400002a39bb24c7e0e06df4000048090ca0274000a2ac698d0009e4b596b0009c0b596b000a2eeeddd80031f3debdbeb0013b42bac1, 0x8310292ad49b58470282d6a230260ba6fa6e00276cd480afe42b86c8d7006cdd0cb8f0b2554ef9e03fac42e9ac542d112c17d73c65fcee97c941c93bb500b5a1040aa22955fe31a9d15ea801c03b6ed69c84613eb0e80000, 0xb875e92ada3b9400276cd480b0042b86cb37432164aa9df3c07f588ac542d112c197d4dee423b5cb446e1a55a936b29b8009eab95728009c0b95728009bd3d67a80080afe528dc800015c3659b44558a76ac11fd0065f420, 0x2aa0700e0009db0042b86cb374326a42c9553be780feb10ba6b150b444b065f3f9a014dee541881572e88dcc5ca48032d000013d83286500148e8f5cc0010260ba6fb9600276cd480b006864ef9e12fae423b5caff688c09, 0x8592a903b5b1d2405ddbc483904c288ac0d2c62989430371bd5c20b4d222a0c3a13c41440018f3c4788004da92a228450009a90b2554f180347e98d6303742903a0b58e070e33a1a6e0024a9c638c0028387934e7018a4af, 0x136a4acdd1085698c08a001456c906900015ebe2e9ac53b5608fe9a90b2550516b2f029185100015ebe2e9ac53b677cf01fd621a154fafb0043659ba1888960cbea6f445fe4094ac146404865001440057c68553d60cd4, 0xa2273296409b1695ad64e840e56a0e41315876cf139e68753c74b180a20020c40a4d276c004ed9a90b2550fe0aeb046e4ef9e162174d62a16dbce658b40f3c65fc019dc941ddb4311476ea7bb5a728d62195a0006c44508a, 0x4e0dbe368f91f200174d629da15d60cef9e03fac44d48592aa00d00af81469e0e2a6358cad2076b2f0291851000f21ad9012b40002b86cb373b66a42c9553be780feb10ba6b150b444b0600cbeaf95f4288e2a3e371b7869, 0xafd446e656c62838a98d350d88c99a8b416515d1a8002547a62c2320013b42bac11fd3be78502ac54947c8009db3be780feb1015e6a42c9550065f2e9ac542c28ceb81b14e13d7ca234d698dcc1f2144002a793137249a32, 0x684ba4004a79515e6734e53cf70a9ecebb2b1b0718cd52238c0016a94c388403425d2001bebc32d6ae0004ed80348825cbf9dd4e44fc43586138270000af5f6be4ed9a90b2554ef9e03fac40f9a1700428d225832fa92d5b, 0x40ed649ab4f3a474e149d300063ce99d3001510e91d20013b66a42c95558d1aa220af5f6be4ef9e03fac40f9a1700428d22096b065f511b995b172d8e09d161191712b4f1503a32000ae1e1ae9134cd62c0002d4ba4868e3, 0xa28d511589afb352164aaa17006912c18a7025fe06cb376a12b54fb58c52962320013b428a354456242bd7daf9352164aa9df3c07f5881f342e00d225833aeb181b0d966e37a32812ff2d4256a9f6b296101362c51a18e2, 0x8592aa77cf01fd6207cd0b8021442585797d5f11aa223a68ca8884e5cb6382700097d44676c010a34882bac19df3c07f5889a90b25550ba63732b653c62956c272b8a384a8f4c7709c00276cef9e03fac40f90af5f0e9d31]
private def sub_c_0_2 : List Nat := [0x9c00279b606c0000223606c00028b8ea1d4001480ea1d400276cd409d0342b86cb36145fcc0544763a164aa9df3c07f5881f342e0084b5832faa7d5b444b9688dc34ab6b2d1d4946a000b55314640028b9103a600276cd4, 0x2d53e693ab13f35f2068570014982885100129271cf49cc5aa7cd2756365ebe030b18028288009df3c276cd48592aa008571fd62160851a443e68584e81afe60286c3a688ecdc6b4648d58a1cca58d06d637241095475360, 0x9df3c25f04e11e0e87f50246b2fe00cee1c4c16a7b4b590b05f29aa3230ca1ca43a3916224be44730e40018f39b160004d48592aa00d231fd3fa815cc46a0026a42c8023e62c8fe0001442b8f900131e534a49c73d27350d, 0xa00480b54fa5834d61c8002c623d58d350003fa812359a90b2550900f2f0160c6d562aa471500001352a7ce4697036acc6d0013b677cf097c1384783a1fd40a00d6c46b3515850c872dbd8cac19c953e06ac8ab30e4004ed, 0x97c1381d08f9df3c276c01ad88d560ce4b10b2213d026d962c004f714f6200043997c1381d08f9df3c276c01ad88d66a42c954371b9ac1a054d6a7ce4591036acd370012f82703a11f3be784ed8035b11acd48592aa1c890, 0x9545aa7d0dc562b06e6800a6e38a5f04e07423e77cf09db006b62359a90b2554bf9dd53ec5920121546e55027cab20361aa323042192438809286318c498c5a461eab160026e1ea3d40014e98c318000485ad5617280054f, 0xa6e38ac5dcd582aa681562a490e40058ba6e38a76cef9e12f82708f075006b6439b9a8d66a42c9552fe77120121546e52b0a04f941e2a90d864619243a39115f23352308e04d369b9a00279b696d2000223696d20026a42c, 0xad88d66a42c9550e67f53e6d85c6a98f9aa3589e02c1b9aaa6a7c39001006c5cbfb893bab0dcd00135200bb2578f7ea640d80f04426252a6ea155f2f10b962c005041794dc004be09c0e847cef9e13b600d6c9a90b255439, 0xb9e00200d6c46b352164aa9fd4f9b65531f3546b0dce001004eb396b9d2fee24eeac3584001d69a9005d95cd578f7ea604c80f0452953750aaf97885cb9c0028dd62b9a00263c0d8187e6b100097c1381d08f9df3c276c01, 0x4874729cd1d43e00276c019df3c25f04e07423eb64393ad73a87dcfa04b226a58c81b5f2e82b0a188d65fcee87d0c9251f443ef9d0f80054a87d0f8009a90b2550900f3586e80008035b11acd48592a9b6310aa63e6a8d61, 0x12f82703a11f3be784ed8035b21c9d6a1f73ae7d02590b06c640743eebd7d9c3560d35d885c2382b2402b21d22b00054438670c004393ad2f82703a9db3be7808fb9d43ee7d02591352c640daf9006b6235ba0ac28621f, 0x9c23c1d0fe9fd4090fc0158f432b250846b0e5e051c0013b66a42c9542b283d099df3c25f04e11e0e87f4fea0487e00ac7a195907954f552c1560d008734000016aa053f86e51e7cadbc4b597a174d61c8003ad43da5a1f, 0x794700015060d400001509cd29ca80009a9326368009cf64456000a053fa5f04e16eaa56410d11e00276cd48592aa5f4ef9e01384783a15941e848fe9fd40a800e2a38b0636d3509c00276cd48592a856507a133be784be, 0xbaa00272d9122f046ea8009cd29eea0009db1b600cd409c2b2c04cb9d74f6764fea050b2555cc97c2de5fceea01746e2d35b26295e8dd3000099e8bd1001749e8bd100164271ce694f74800150a397440055e95424154306, 0x4454f6e9dd6a137618a0d9120e4eec0009da1385640780374eebcd48592aa84ceba7b756764fea0573278cbf9dd2f8868a55e30c9bf05c486912782e65931e9744afbb0002e937e6fc00273932bae00273912bac002ea5d5, 0x12f8270b79db352164aa80341c3cb6fbac12d545d800013847cec9fd3b600d029a90b2555cc97c2de5fcee15974eec4eb80f426eb8793874f58a2c914a171bf2b09e174c004fe9db006814d48592aae604e9d82b2eaceb, 0xbb8512ee8009fe510a200080cfeaedddc001029fea54bb600253ca860479e4db9d1500f2d682e0117680055e95548cd3b4158e2401e30634e002e984e11f3b27f4ed80340a6a42c9557325f10d1c77617884ba1947e1cdd9, 0x13826ec93512a1c700e48d71a6372718dc002ecdd309c23e765029fd2f85bced9a90b255401562366eedd61b9778004a79515e6734e59c542ee2aa8628c14e61a7a3c0b9a0cc79905eed683c9db662ed00407c8b2c6d92, 0x8592aae64be09c2de5fcee11f3b2e9dd9bbc5aa3753dbbf782f0d63036af5e8a22ba3788e01c625e4d5a788f000bc425bafbc4002a2abd57a002898e1bc2002a2dc2bc0002a35dfbbe002ea0e4bbe002a35460015163746e, 0x9557325f04e16ef95e006cba33ae03d3d38775da6dd90013b66a42c9541e6814fe97c1385bc6d80363ec658080f32ce1b4da0175ec780097c1385bced9a8436f0b4f8dd74c00150610d3c0049f610c20004fe9db006814d4, 0x50c2c5449735422c1499ae3606be3c1af0014f6ef4eb0d978c005e0a7b656ef0009db352164aa0f341cb508f5833fa00d02b992f8270b7b1f765582a82c7759193c0ac606daedd90013b600d0c0965a847ac19fd40a6a42c, 0xb9486e06c27526edc00546b78a4c005d443686c004bf98330cd80d886486c002940eb26153a9053ea9670a4097c4864d49e3c848d4528611690d0dbe676e6bcd800054c0e24f87554aa9e702905321126e495546a7d45923, 0xbacebdcb478b9563cd80cb8646c0005d43606c000023b7563c00508120c663c00076f3b447ac19fd006814d48592aae65d83ad63df30009da23d60cfe80340a6a42c9557325f04e16e5aae9dd9bc7551a134b2c7759d7b96, 0x1f6001f308fa052f8270b79db350d8597af96f0d80002a16f2de0008d6c22c9dbc000ede7688f58340a7f04e9a90b25540136075a8fdd6096b1cd800076f3b447ac19fd006814d48592aae64be09c2de5fcee685551a5963, 0x9db352164aa8037586e1b000140a7f04e9db352164aa80223d60bb77cc6c2765d8a3f75825ac711e000d83e676e23e814fe09d3b66a42c955006cbd7c81b66e862c7bac45aec0009ce3ec8b0009403ec7d80054c3ec8b0dc, 0x8db00665d800d966d60c2c9553fa814be11e0ea85d1109cf9a4040583881ebea257896a29610d628f98004be11f4441d5029fc13a76a2376e821113c4b8640ea4b437cc0027390320600250103206001042237daedc0004e, 0x9b8a8e50029052002ea03dbb000276cd48db00665d800d966d6084e9d92f847d1107540a164aaafb5fa04bfc4449412b25e7fb2020e413b589a503da823d0a5af142b86002739422840027391e23c0014ca0cb5000276cd4, 0x8d77640004ebc73b560cec9a90b2554fea052f84783aa174445bc01b8ad06803e66df4b2e1c05410f111dbdbbb1025fe250b86002ea144bb000014bdb7b6002a3bdb7b6002a2029052002ec029052000c78290520024aa9f, 0xb62ebe0fc85bd17a9c23431d2e10005d2708e1000513bd37a80029f3c17a400544bd17a0005403ab7a00002967ecfc0054567ecfc0050bb8ac66f3800bca8edb95e6001518ce5e5000a40ce19c001025fe250bc8002c9d7c, 0x11e0ea7f5c5a0142e88c0168370ecbd7cbb303602b144114b2f25d8bcd029c2222446fc1cadea708000228527e0fc0004ed803352164aa9fd40a5f08f07542cd85c56294b0270b7bcf3c1a0d0041166e88c0a8d0cfd11255, 0x66ef980004e9d93b66a42c9553fa814be11e0ea85d1116f1b600ac1bc66c2e2d00996e12e1d80398ff03636f629762c75d97a4f99c2000052f49e9000a8ef49e9000a2743ae1800a0413a764ed58378cd84d497c2de164aa, 0x7f889ee1baf8c200289a2744e00200cc7b29025fe256a1c94230b4183904d03a25b5089df7a2700126113a2700025ac9d94bdc002e2b4bbd94004b4f8b876f1383fcbda002e2b05bd8001a13941597ac000297ccf9800545, 0x97c23c1d50b6de5aae9ddf7297c1115ef00151ef85f0001521d05f00013b66a42c9541e4e604e9d92f847d1107540a7f0b780375a805c3b1cff2ec3e67fb185115ef00135236c01b8b40265d8021b7aef6896b277b85659b, 0x97f3b600ceebe50c921ca7950c0abcce69ca79e4daec56869086a91be6d088bd91741041220cd8c0bb000096b27656f98000eabb17600094e2969b2b49d77c6f90002d5708aab42be2002f79cc09d3b276cd48592aa7f502, 0x8022969b4eb80f602085f49963f18313269ac1cf0df51084c8004da92a2104200090120ef4df50013fc7e0fc000a8e6ec931f83818a0fc00131e06c109d57d0004a79cd38a4d5129cb7c97616a194d0ac8d3d9d6bb0004be, 0x97c23c1d50ba221385bcbf8033b8e6079bdebb0990aca190c921c348817daf7800ba97dafb00049538a5fced8033ba63cc9b01042a6ccb4cd0458344d488a621b5f600129e734e2935448f3c9b950c0a6dce394b39663cc9, 0x9dcbb09950c86490e1a440bec4c8000708a6750005130d61c00028e54c1220086bb441ac0049851ca9a6fa9f518a367004808f036039e48033ba6005a820948359d44e106e0f2803c01c18186b000e1276cd48592aa7f502, 0x5f8002763147cd77efb0009db352164aa9fd40a5f08f07542c27401121714905d6606002f7b8497c23e8883aa053f8274ed9a90b25540115875099090b8ae4eeb1e00013b66a42c9553fa814be11e0ea85d1109c2de5fc01, 0x7297c11114200013a761e06077bdc24ed9a90b2554fea052f84783aa174445bc6d80375825b41a0132ec7580bec43630afc44576204bfcbc920202c1340f6a12c1db850534a135e284002ea14d29a0027f94d29a002a42fc, 0x2d4780005c62b2e317584608c002a41592b20024c07554aa9e702990892566ea9051648d430b15125cd50921935279451582b31d23a9dd2b200289cea3b6000274ec9db352164aa9fd40a5f08f07542cf01426de5aae9ddf, 0x75f186e9ab43c000276c012840b66a42c9553fa814be11e0ea8584e70944691dc55d97bcf05df568118869e000088a76c012840b66a42c9553fa814be11e0ea8584e70944691dc55d82de805ef7fb0292f5c87f876c235f0, 0x9d8e12f7942a474b016dc5a00bb0f058e6bc43471c615f888aec589bc8dca4052f5d03a5a1942000ad181ddf6bc002a2ac2606002702c258400276c012840b66a42c9553fa814be11e0ea8584e70944691dc55d97bc5b9e0, 0x821025fe0a5b3771adeb4d388ebc23410000a7ce21c40013fc99dc600050a5f08fa220ea814fe09c2de76cd48592a9c25ecbda4363a8003c0d0886b84000c15ac8903c000276cd48592aa7f50297c23c1d50ba221385bc01, 0x72e5adb85fa0660cc0051571d7e80005271ce38005d42697e4005d45317e000547bef7dc00548bdf7dc005ef954ffef78000f2241cedef00013a76c018eb758a14d48592aa7f50297c23c1d50ba2243574b4212d7baf9dd9, 0x7748f00028c93011efd80097c23e88c534453b66a04ea045085bc1069e0ea7f342af85aa164aa8eb48e00dd6a172fe772b41201e6fb846bf152e9b40a8657e69cb4d60e0ccecd69bea76400513beb7d4005403b2764002fa, 0xd69c69b4e394d296cb59cbf700e0050eb748f20e41f4a0ee8002940eb3814c84453ea9d4828e51926146cdf54aa99200470910052fc005a04864d49e0d68ccf212350c2c544973542a28eaa711169560405a806f8d1e1e1, 0x702994f548e3b20024548e918a0a47000ba4e05c08004952fe76c019dd2f8be17a702e040029d2f45e8001d4b390041684ba18ee90ddfc001751dd3ba00138a4d5120d738e5359c802b41dd25f351635dd0005a138a4d512, 0x97f3b600cee987352164aa8eb48e7f50297c23c1d50b09d66c6c432487101253814ca7aa4724a00050a5f08f07540a7f3422d504276cd48592aa3ad23a17444270b797f006774533b3432fe4c3b361e46c31986490e2024a, 0x76676cd409d408a14be16f041a788f0753f9a157c2d50b255475a47006eb50c702ebdc98908f04c9251320013b600d0c9a813a8114297c2de0834f11e0ea7f342af85aa3ac2c95542c3cb1949501ce1dd70b8b3dc0800, 0x9550067f50211e0ea88d0b2851d6eb523820d3c991d6ba676d8a3fc1201e6fc3933b288847800a8e764ec800a90e74ec8009db350275022852f85bc1069f0063add68592aa7f08f07542da116aaf8764992b41201e5c9932, 0x8eb5a5a6df510b4400054010a214005137711d400234a6c296af3a8098d3e06c1075000273da0820002882bd702ea0005d42fce04005474949280054875092800553aa355eeb396284002739062640025f04e16f3b66a42c, 0x15217b6010013817b2f60017faffb81c00002a65dcbfe002fedfebfc00169c0c0997f8004e39cd29efe8009a888676ddcba6002761d614a8d1253a89a904288221a200024c2a7442884005f89d87595ec0a0617e5fe307, 0xc04002a9d513ad3b2abd542844ca9252363f44213d5ea9953678cbfb1886e7750c864bc69c9b8c00bea11840ae686c003a6782273000002653b0eb24abf174f004bf44509e7758c4370cb00d0ca726e019c27001500dc1b8, 0x2d57cd58d97af80c2c600a84e002a8d539d875899557aa850a9252363f44213d4b43735276c1080cfeb012d3c069485d8302c519897b9255486c004059a93b6a9d51aaf75929396a4919208602c06002fead35a60027383e, 0xa12c7eeb608b1f3b6864d45c7632be40dc1200253ce69c7296cb4a8af279edd59218581f04000b7a310f2a9134981c0029418831000427c09814b523414b4d806ab1af98180016a06165158d93c0a000b50cbb2eac702000, 0x139efee0fc1e003071d6c1f6ea8660f001838eb1a2c1497ecbdbac1e0011584b345838004e7c1b834004bf9db67e00e0c9874330680098f82f0540daf98300060ab1982c001d69d2b2f0500043709f02605c0c5aaa99d6, 0xc298570b000a2ae270a800ba84bb0a000a902a0540003ad63dd7d0c821833098009cf8330600094f39a71ca5b2c79e4dca860536e72ce984f81b026118038328604bb75848006107d4d4b0880024e4923ce1000008f07e0f, 0xc3690462435436000a830cc360024fb0c6180028ae1ac340006ba91c340006b8d700008da9b5300139c9661900139f0c61800075b053af09786000023b3b85c00427c0981a6260dc1f814b51d6abd84b0995e09783054410, 0x9cf82f0e0009cf82b0b000a8ce1709800a8983f07800a8072f078009a932306800abd3f63ae090013b0eb5534365aa13e06c0981662609c1b83f0b4d48218563aa4ec2785f0c22b097866c657c150d4e75d8e49f64e18e1a, 0x482918943558e98798745a14ad540015061cc380049f61cc3800544c3d878005403bb878005d41051d0002a50eb26153a9092b3694f92193527891a86514204414748ee77041000046d55aa8009fe4a0940009a116f0e800, 0x7fc4e12f60f4be8af09ccb6ab87db6410b356301862086a91a8ed4ec4286c0054835f884005b28673210d4cb8b7337100009308690d000bfb66acd0009ce5a70f8009a93b0eb34b821865d7b6c05b85b0e03009933e1ae1d, 0x9cd396714e955365ebe030b18c20054c79905eecc112c48a62f7abba1818e1c6250013815dabb0005aabe030b18036c9234c48002986239fb88c00513c4588c003b8a6157b110009d886e5555e9fb8266a60d49d3b5ffc30, 0x65af1c4862b000ef1c99ccc54002a3629c52002ea0dbc52003119639d875b12b42c4a002a28dfc50002a317bc4e003119639d875a55577a17895a1626001522a2e25c4a002734e53ad3a712ac8b2763275e250012a181579, 0x787d89c6324178c400026c658c8005d279d8c8004fdabc75afc25486b8b81e2f1b1919233630c620027ed5e49d825c95eac5f8c0005485f18bc004e05f0be00024148d117170008ad8b316800a8b8af16000950c0a7303d, 0x151013634c68002e95403538d0005d643788cb19d69db8a312e29c62ff6ee601be17e2cbe33c620028ae24c660010d963c4775a76e28c4b043151d675f5deb5e29c3f52d1a46980cfe92925fc5a95318c1806097178c22, 0x65b8e40001502e3f4e01c6746ec5d0a264178a80b80094f2a1814e63cf26d78bafb5a44dcee3800129c6f96a9cd3941ed9712d8da2ad98a469c5fd0c2568cb6d69137798dc00112a198a95c891c6c003119637297c11a635, 0x3ad2a2bc83d3cf26f1c1122d297e8662a7fc24596a98c48bdb1b2f146964f1c89100129e7e4ed1bf57a644e69cb680eb16a07a79e4dc55b3148ec6536c701e71cb2db2644d5a62ab5b8e0004e69cb3f2d04a86040f43c817, 0xc4d57a7ecd4c4f3b718c30c518d307e257fcfea0862c0f37e31a8915ed806cbe33c62000b54d49dafe91a0693200c2f72b90790c71717688d7e9900a95ec001528a9152002a31903200027e4ed94f39a72da0abd3231b8df, 0x618cda74b0c00127c1c33666c001d7b530962a2c7431c3690462435c6e002738da1b4000eb601b180c2be59701b8d8004a79cd396749d69c72967134b59165ebe46bb26c2182cc70f21ea76bfe0f40010de232c675b0fdd6, 0x2e00289dfd2a654c0021bc478c43d629c6c8d2bbc2f1b586a186198213b67ed5e9d875ac6030af965e75d93c6f8eb07bfe1b400283e3ac74002c64ebb2765ebe42f9da58ce607cc718b2c725ec678e8004e72a0c331c000, 0x53e724e480051a188310000b817a3363c00151f1de3b001521d1e3b00129e545799012c4b7cf18348ed40391c7400253ce69c526a894a860479e4d99c2de56dd196f000a40ad95b0017613861bc6e002a381702e002a4017, 0xc538dabbc2f8213b6184fdabc5a8b19d646836b0c1cc2a78d307bfe0f38b00bd9357212c1e5ad96f8dd7b63a1fa7017a3b1c761702f63c47b0513526c8fa188e49be0c4002899be37c0014fce03c90ba159be49cbe4df000, 0x5f200014af65ec002a3bcd5ec00273ad75ae002739be392000eb4e96846f80063143788cb1cec3ac1eabbe2985f0c276c10c338d8315f37f583d2fa2b6a6369d7d97a96bc41e138c36240310009cf6946d00043788f1887a, 0x8592a83c8902658309900011f2f8270b79db004b183a6221890d8003ac86cb1e23c62188e4d77c530bef84ed8218d5ca4067f552d2960f5aebe70b61c1500c2324664a98c0310004a45892f83c05a4e316a074a8e797b1b1, 0x9a90b25507912023e5f04e16f2fe00cee3ac384b1e23aef3c285dc5bad48cd83936fd7116b80094f39a7149aa2475886b2f6223847080043623e5f04e16f3b66a42c955006eb13262388ebbdc526400276c0109613aeb4d4, 0x130263c010033b815bfa2d0f7ebc0d84e330e0440e7c2d60fc9f84d543612501424f38fc000532849090009407e0fc0009c2901f0be100023e5f04e16f3b66a42c954cbd7c8dca96f34000295f2be400545660be4004ed, 0x5125cd50828160a3c4f04880211d2fbc68008f20aa6a848831e73612100a000401a232fa15da59dcd2dfd168bac9c7066182758c4004e72744e80002369d860005d4b1b830005d49c3694004c725d444014e10012fa6042b, 0x18d38cc7a1a75cfcd7e7d30160fa5021c002761d69a92f8009f8c621c1681cc4e22c1fd908001750140b0000a3147294544a9a4fce00892554fcdc54a1d551c9854ea414cca024326a4f06b5a06b087123514791430b1, 0x80c94a0e41fbd2a01c95be21c001d9ce293544a8b40198f03603d7e4a507a0dde9500e4adf20c00138a4d51298f7d2c6c0c81f3a8eb80098efe8b43df807001f190e3cf29e4dce695138a71b029352966dd123ab439d790e, 0x10066a1d69d8726f6dd6a465aa36d0b51f8a84832c6c332ec058c5d8ad1d78969f170ede190766001de32c078d84004d480243aeb22b69700201dc351e00200cc721c97dd9ce29c726a53512351458ebbafa988329b01e, 0xc597e1fe5ee69e9c2055f960ed3442085bea168005d405011c0028c51ca503ace05321124c2a7520a955324051b37d4f921935278f212350c2c544973542a284584880211d6806b4e2755198287f6ed82d1cb807000e5028, 0xc637f229e1cb1948efc108a1222c002d79db352164aa0f2240274bf8033b8235c48654e419e212b2dc0840009db352164aa0f224047cbe09c2de00b4179a1882d08b00135200d7695475a761c9211446f6d23bacecc23a22, 0x2e6002919122ca420002225af3b66a42c9541e44821b11f2f8270b780222e983110c5446fe453c3963284d23210486fc08b0000a49092100151de39210008896bced9a90b25507912023e5f04e16f004ec88baeec4676062, 0x1298eb50f6964c83ca8a000c1499080264002524e39e939982b429f24c80021b11f2f8270b79db352164aa8022403c932116e4dde53005ac44e5062a2222c00173394728004e7394728004c7c1582ebf40d39400273908, 0x2c0f3af48003626ccda48479c0011a536b310ee6415e79a0029311176c001d862a1216b56fbb300008d6bbb0000e29509cc5ae001203b054200277a8a514002930f0514002534e3a0726e524a3a1e759a5a8a2651543d87b, 0xa2abb4aaa17672b7618b2eecce9bb67f52871e84b5bf8fc005e9c7b8ff1e800a378fb1f8004e27e5f0e3e00149b1a63d00166305cc82bd8d00043b86e49b0580094d29251ce3a0726c4650d980f36033fa449306d52f5, 0x5af917228001216b72264500129251ce3a0726c464f49cd5e29c5977c3674eb64400156a948588a390c005262644c80016a94c38b20e42000d6499090c82000eb50f8a81ef1fbb2c814471f8008032fa15cee7f45a0c7640, 0xc8e0003c890942e4ddb6440015bace63faed2aa85dc5c844cb21d5baf191b22b140a74171ee4300149a82d0500138e81c9ba0b9101684ba18e2a82800a4d91722800c8b9125e64500149b22e4600129251ce3a0726c4662a, 0xc844c8fe1416c0d45039c868250400544390720000236a2d44005172825040051ba4c7f0fe0009a134a6900098f34e0e4d3000fee04255c900031fd7695567321d23c88cae7d54fab791da1529c8600013647c8e002b039f, 0x6c0002f989614b85da88002c75da984aaaef42e78cef9e18ff21c019a91b5d95118567e2772d02d0f7e004a11b09c665cc381d023244ce6b134e694d14d4976b9c148492bca0d23390cadb7ae92820029346a39000200a8a, 0xc2f65e76351bd948cb542ba1790e608c2568cb25e361c86002a202604790f21800bfb90f21800b2129685bfa8018fe5e46a120f19ad523c86003152d71216b63563f0015e0b53609d764d5a5977c3674eb46a0009c4ead9d, 0xc960000f04cb310de6454c81d0ecd525e875928004a79cd38e52d963cf26e543029b7301e6c067f489260a535ea580d99e136321324800add67276d7695590f06858b31145b064300008ea23606c0002a03606c0000e49d6, 0xc86b5f24e4a7f4ec3150c2b5aad2f900094f39a71ca5b2d2ab24e4ac54b5f26890a116b6bbdf25ae00324965a47930e664d00129e734e394b65ac84e5a02e4d50890a116b70564b792a78b5096569930004a714aaad5a5c2, 0x4d93b27000ba4f2727000856f86bc096b2e5a98a2b43980b9a0dad079304025f20015bace57695542ceb4ec3925a9a8decbe575b21bb0c544e84861856965c9d00005a12e8638ac86002ce56e3ac725a896a9db5da5550b, 0x129e7303d2262899be52001295a135c2aa75675e510010ae76963a612aabbd0bb8b93f21cee7f51ab2584c14a8d197af9c4f94000023a891aa35000a811aa3500095571676d0bbe4b5f24e4ac9d7cf2616a62873327800, 0xc92feb275f3760cac6165300148df0d786ba3704b32b12028a3165200009a31462001749e346200079e4dca7950c0a6dce69c74057496aa17945aeb5d00148e53ce607b2a2e153d1c9019fd6522402419ba548c406daeb5d, 0x94a5aaf8b949d6757290009a9006bb4aa97d0acfc4ee0e0b4200271810fedac0b04d47c4e65238498c9a0da8b50002501f13e2000a0d76aef4c0b1caa9db672b742b27594291e52ca775a7762a7f424052b2bca000276ad7, 0xa2216a00d0b21c8ac25bfa7bf94abc055b26cbd5a57e44e0026a46d80332ec057695458e98511aee43915bfa4e2f7f2904ba171ad13d7e8685e02aaeb0aa0026f8550aa0014e9782f0002a2652ca4002a2e52ca4002734e3, 0xaee507285a8a2216a6a40195542d13d23bac439ef62aafe241b0aec44e000b1d76a615dca0e50b514442d46d9a90065550bb8b40265d8044f186f632b65e2b016d7eaf0ad0b52270015dabbe509a850655163a61716805a8, 0x83e9432a000502333285a3ca6002a2650ca0002a01e1ca000045a1b11f2f8270b79db352162ec622caf11d7744ed86308002a069db080011f2f8270b79db352164aa80218a88a2739554d76000803480e51ca00058ebb530, 0xb277b84b46b812ff2cdd7c0c770d2f25608d8b2c4d2cb5995c0016a656cbc16d7c56995800384cab76204bfc4a170d2f4806838b103d2c790e1000029cab95400547795954001d49a9005685364e37a1dd22b806f8f29c1c, 0xa2314ec6521bf954f11d770b422c0046111686c47cbe09c2de76cd48592a988b2bc475de91b617097b4005a8a2216a6a401aed2aa85dc5a0195111384cac4367c657bda45dc2000ba845c8b8002d5951111d48035da5510d, 0x9a90b2554bf8033b8eb4ec0c55501d5118a76310dd53bf8b2eeb52363f8b0485f8736e5ae24323714e4198330012f84784e16f3b60086207535216623aee7250d80011f2f8270b79db352164aa80286c45c61bda75a76062, 0x8033baa9973a411869cded9d77f0004e7b897b4004e9a7ac46e20009cf7f69cd390014dac8ad9a720003aad95b200273a1b8c20029010859686c0008b2d423e5f04e16f3b66a222066cbd7ca933700011108f97c1385bced, 0x194e532b80003d64554e5600188cb196a792ba69880fa46f1595890794000133c9792002a33c9792002ea3c979200271d90aef3f276bca792f24003029ca0f46dda0794ef51a3ca0013b5609b811f2f8270b79a90b2554bf, 0x9c7294869d5acb3ae9880011613a5f0b711f3b66a32fbc26e0b542c954ef6fe623aeef29138e4740002a2d481c8390004e69c526a892e92d54c675ce5cad2a1811e0b8b708722a819595dd022134ec1a5e03c7803900016a, 0x626acc1b0378f71f5c95eac5e0d80028d5460dc1b80051d2801b036001374c698d0013526acd50012a8080100012a8088110012a8090120012a8098130012aa564ac0014c4655fc00144c650ca00079e4dca7950c0a6dce6, 0x9af84dff25f45983e1800f31b4f704dfcbb6951292938309641b0c806eacd20cba86b1071826f4989223ec4090e9166ccd84db63c0f33c5e304016b6c06c00273e566780006830e1e6acc0049f070cf0680009b43401b800, 0x9daffe184b57fc4e25b60f45897e65cb89720da03414c1897266ccf83187528a4597517065af95668d23a3af76a9b41b000c4086a18a6d0012aaaf4d49da4e009013020046564ae9612ca5acb69712e67ea4e7fe97a2acd5, 0x974002a448790e001e83a635f21c00036aa354efe16a4949be9e8e39d758c0d8acadee59e8a2c4de002a8d5728548eeb3d1a493ba5fddc442e06ff26f0017f22acaa01f2b0098120220425755e9fb8269ecb09a9835274b2, 0x2d569925524caf960005d422795c004019db1a6064bac1a79a65431cac0001b553bf85aaa8a6f52777e34d572852ea91b1fbacf44615249dd2fe15d4c403350f34108b580a2da6dc3d53937800544805008002d569a43d23, 0x5d0c4b2e00012081d583100796b4f602e7b60212a65b00058a43281cb200137c019dafe81b553bf85ab2b2934957711639609996675d630362b32d345cac0018f93525f95eb48bf613491c0e5a0013b69ee585a70432c800, 0x560c401e5ad05c0212a659cb6a4eefc0c86f0c61c60d32679b2f65f4de001a43682b31d30f324cbe0006bb24648000133686d0002feb686d000276d54aa224103d986201b0f62d3cb9975a4c7928b978004e724f97400084, 0x8c00047cbe09c2de76c0137022c312ec07422c001b81165a847cbe09c2de76cd48592aa00b2fbc2a4dd01630749bea9d51b84929a2e57a4822c004a79cd39674dc26dac4452dc20000dafe16a4df00676c067f595848508, 0x11e1385bced9a90b311d777081180008b11f2f8270b79db352164aa8021881d5115d80cef73fc08c7303cdc36580cc004ed8032f84784e16e1881d2eca2314c4583312d66e865f314a5aac64ec21b352164aa59775a84846, 0x6623c270b79db352164aa80348c23094668e8000655a78cd2efb34000386a9e55a574f1a2d2c526f2202bf9410cd0001b82d4c444b46bac606cf61f06ed4bde5a12128bb04a00093e0e19a2ec0005aac9b113700025f03a, 0x9550041d5118a6e8316384120f14b5096bdd66dfe0c4bf18682318a6e6118004bea2314c1d22209c22c8688f16f3b66a42c9559599658ec269798853e7f95def73845d2d088b3840000a72b65600151596e560012f81d222, 0x78434174d4c1b661a58040113b45622c0d3832f764e8a600284d23aa0dccb53a00000cc4588f97c1385bced9a90b2554bf8033b8e6553a0e1e72b32ca7d5de7858e5d2df9b78a57080011103311623e5f04e16f3b66a42c, 0xcc17f1cdd5180398608525cc000295ba0aa700676c10c9d4c6e13cd46955aaa2f905d8528ce6100114ecdba021a38eabc019db0432757814b98000311a7900676c10c9cdb452d9b000e82a9d0b1c8d0563de76e7746a8dad, 0xa88fab300008a71565500fabd3f66a24e9daff915e0f4be6e32ae4e4694c692d8f82032ef8b118a6002a2df1be2002a9c53cc05a98890dbe625852e61a4abc60840105a12e863e58a6000b557c6231aec9e6100114ea9d9b]
private def sub_c_0_3 : List Nat := [0xc2200229e099554ae3a8e174154e78b11a794eacdc013d974676e6037b58e57b59c9ce9a3c820b844f45296bb64d51b88ff1fe002738ff1fe002500ff1fe0024993d27a000dd9bc37b234de80053e6f4de800a886f0de000, 0x680d480b910a19920e0ff0013b60841bcc71db320002a198f3180093ec2b31800a2ae45c88008a71d704caa7414ac7fe62bc14f471e4eac606e76d6f8023fc000e1c132aaa9b45aaf74600e11cc4002a2611c2200273e11, 0x1191103311f2f8270b79db352164aa802e819a1b81fe5aab1e61cca00330d3a6ec252b6b73cc2001889eca56dcef7096adb02730ae606b98400453c132aa3a8ff2d46e188d639f17baf9896469986928946e75b573376, 0x1c755f3300008d3b66a42c95500447cbe09c2ddc2163aa20cc45dd6a1348c9037314a9bf3280008c8881988b97c1385bced9a90b2554bf8033b9c2665c475de7850b5d3999b0b7e360295c200097c1385bced9a9745a0e66, 0x9db352164aa8021184590d11ee10b1cbe16f996abdd5aa354c19cbf9dcf46438cb3fe8063cd738f599c95e68c3d9a4000237739a000240772ee40049854e8df33800ccae10b184609c22c8688f97c2de76cd48592aa0096a, 0xa460b834e6b9794033480094f39a718a2cd468b3580097828a0066a000db57337606a405c8850cc99a400666cca11a76cd48592aa0088f97c1385bb842c7546a9a2206622c86d57baae5ac4e69a58dd9e252fcca00027222, 0x2f799400455a165a84b271629660d3cc87080001988b11f2f8270b79db352164aa08ce10b1e66cca25af7593be7766b18a5cd2118006698039b2b6ae66ec0d01ac1c722143348006e6b8c16e6c000db676c10cd35b5b9ae3, 0x7b38a2ad0bb8aaa195b0539869c174c82f7661985dab2251116592cca00276ca79cd38a2ad0bb8aaa1c2665b5a0f1fdc3460d0e122cc8867112664d099ce10004a79cc0f671ce2951405a0b5a398cac529209788b18332d, 0xcdb9b4005d27999b40042f9db88cb18a21217de3156aac6065089f077ef3d14a29000a9d14a290000a5e7bcf00151de7bcf00142cb55c555199a8f04b656dbef98a5ccc000b54017093b6f9bfaccb998004a79515e6734e5, 0x950c0a6dce394b1aeca57cc72bc5d7dadb7ae761aa2c483112219dd470ee5dc8003998e71c80085f3b4b51635f28d114b2bcdd58c0ca113e0efde7e3247e8a4002a554e8fd1f800cdc7b337000136cb9f066d8ed9b800026, 0xb2629635e39af8bc5dc8009f957a644a79cd396d04ed2d538e52d963cf26e543029b7156cc1d54e34d9dcd93114ec73732b399768f63af136899d1ba300129e734e3b21404480c2ad4f1b370009f957a644ca8ab39a72da0, 0x5e36b425c34998916673b9452002224d0772002bbe298613f6af6232c673178cbc05d0d52362e746e8c004a79cd3967e5a09da5aa71d9007b405d1a5fa18ff9dcb30cdc8d195d2c65c26df0476798e8c001e793729c86896, 0x7f5019959cc7469520d08a40f8ede6000bb42a016ba30015df14c2f9db88cb1a297f4e8d15a2c39976914800be6fe9958a2746002bbe2985f04276d5ec1b0c311963452436c9dee12c296758158d75f1d1e2c4596380bc62, 0x452002a0229452002554fc9da4e1ff1cb682b1c1e22900199abbe2985f04114e2a120f311f8f46562947a000ba83d07a00085f3b5f0563032844f83bf79f8c91fa3f0007b103bbecdabd91ebe000024217ced2d588cb1df3, 0x1f2b00981202204257229abd64d08cb0c533517c88a964ffe76c1096aff89c4b645783e5c4b977e9520a4064d88d1d2baf3a03d0004953a07400054774ae940054874ae94006232c78ec1152d77e002a2822044002a2229, 0x5d0e9d2800ba4dddbb8009db2fe00d51cd93bab6bd16ec7b1088003601181984e11643447cbe16f3b66a42c955005de963074db4a10e33a00002303311623e5f04e16e5aaf98a5360db5138f4360003119632d43d22acaa, 0x5c72f01e396798002a9b1121a29508d4c6eefea033bf6e67b1bb52f33cf6ccf000a8c678cf000a10625253bf000c47348a5423531d2ba5000c4452d5321b03effb777f5853013a5a10625253a5001518c4989000dcd71e6c, 0x3626780019e74b54d8890d79e32e37c30a109283f15e79e000cf36daa6c4486b73cd948cf64016ed04297dd17b6f112507e44d0c00036daa6c4486b777f5770d23bf703869b98cda47656e8a4a0fc579e7800bb09c2aa3f9, 0xaef3c285dcc5d2df8cf00097d2fe76c019dc138459d014b0c921ac13600cc8688f16f352164aa9e3545e8d23aaf75471a44a7867a3d4af33c002a9b1121ae94cf36d798f3e768f542288a008cbaa39b23787eadb625bb39a, 0x93d2681208d346a44320c3b441642700086f0e9bd8460013b65fcbe803352164ee9541385b88f1160cc231b03a0b045299e07489e9e550a4038d088330017f56ca11000138459d014a0ce76cd48592aa5fc019dc678b1e23, 0xb1926c4634e0f619276cc781a22c004a69c739a524f49f340e8b51293543687aa9b2f5f01858cac41182743448a91a2f0640001392f84e000a754fc939baa42702a70eaa955304408aa3a6fa94244a6c91a87162a21459e4, 0xa0739a7a030a2d5ee7cd1263926a8c0c300075a811a611679e53c9b9cd2a2714e5af2c0a749be5905aa1387ab2f5f2c646bb26c2263cc849d3b6cc0df224c6712298bde23c001d694d3be87c5494938c782c894740ecbd7c, 0x5667a5528f11e00019d9c8037ef2a3ba8008accf0000678a043e2511e002811d611f3f67d8c394f39a544e5af33a4df2c82d41eacbd7c0611ae04bfcb277198e34d60e21c4380053e21c438003ad29a87c5494938d6416a, 0x3a0000149d03a0002a2b333a0000314019db154eb163c46726bbe298218d6033fa37c730e162c73c69ad21be001500e11c2000e6cd83a3c586f8001a64a881d7b63b3626c00042f9db0660d25434c00019cec3ac23ebb02a, 0x18a00ced7f5154df5539d875921c10696b218fd8c12028acc396c1b7f9220008033b5fd4068ab54eaa1d01508472b36c14490c00455a460b9a283cb5a02108800aa75512a22ccb3491b61ec68b970e82076931d874b6e, 0x8670d122b080010ccab245880910000628aa6faa9c019db3b0eb4067f4911841d066755aaaa113a00018fd24144ccc006090c5007304ed7f5154df5539d875a082d3b1966219e0db659896cb1f76a289840009db042ff2d9, 0x79e002a23cf79e0023cd73372799d33cf001511e63cc000fa8ffba6798002a3192324002e937474a0003145537d3b0eb553aa8d39a2b1f66628a883966fc00200d53120ac18803cb5a0b8020089828b215e0c610d3800244, 0x1af81e7d8009d8759a2c55aa900676c10a20e5b2ba4a3250c9640a8b199aacc60d864002761d668ae5b2bcedc13981e63cf74d1e6b9e6a2d6102d92e38600c13e3908640028ab90720002a42ff860002702ff5fe001e7bcc, 0xdd0c2190004c913e282835060003145537d54e761d6aa9006769d069cd1691b1f6fce9631432a4995de6a4a325756654bcc1a2a171d5ecc0f30183a6ae65ac204304f999dc81d00010067680600b3eeea800a2b3ee7d800, 0xbaa64a654bcc1ab8eaf58c0610ce1d4fb5070fb0f2388658545d410174000a80ba1740003aaa2520a7e702a554e1164fcda52957a5549a93c7914592350c2794d4097f894099c1b6142e86a482174001d316b3fee42b9a47, 0x1a8df899b45aad556d682e4233051642b61163169c10c294646a000aa6c7d99890144885cb2d9266000e80628aa6faa9cec3ad55200ced7f4d39a2d2363ee96310baa48e5a880d40013b0eb3458033b5fd455aa995de6a4a, 0x37ced5a9613506b64004e7ba87414180054ca9c8d11b890740004a79cd396749d69c526a891e79372a1814db771579833eac20d48df000aa2242843105600b81e5ad0d20100422c266000314019db156761d6aa86faa99d0, 0x9d8759a5b0555182730593978d4a75d636fc6fac61457f90256905e7700023cc5748adf800427c098170316a8033b0eb58f184b660834b60aaa304e609f164edebb56a51adfe283b3c6f9850008033b0eb61570cebf04e60, 0x8033b4eb30aa12c7c516086140006a427c09312cfc2bc0b81831455aa65aa00cec3acc285122c7710430ae14cacaec174bc86a4a1a94743b8c35850002a0c358680093ec3586800a26770ee00053e770ee000a8aaed5d800, 0x9d875a654bcc1b85b0e4577710eb0ccfb6a7208005fd34515c0030a1a909f02605c0c18a2ad532d5006769d6a12c7f04657bab32a5e60d5c6ee2c64338749167dc34864002be59781cee0000d484f81302e060c5156a996a, 0x80b7691197f723208002902fe5fc0040080a942ed000ac606eb4d6d17e6118e98400109f026052d500676cec3ad20a0060db31332c62b1b271ae673b9a213ee01c358ea905a5c43cbb879a94820010d1fda45a2000200ced, 0xc0b818b51d6c0f64e75d63b19872b6ae6092e4439035b47970390009bea343907200109f02605c0c5aa00cec60aac60858caf98561d61bc2818f09abbc0e00213e04c0b818b54019db15641184b26ac6c657cb310ea1be0d, 0xabd3955430697818ddad9eb647423cb463fe74000026905208005fd6b52080043261435213e04c0a18a2ad538033b6761d69041c9583109780ba0040386a6f920b4b88910c9461e6a41c8000621a9156a9b0a86520a13e04, 0x84f812c7e052d500676cec5b3041a5c8260b15e7c593b7b1ae01d1c8eab64004a79cd38a8e55e9c7296cb1e79372a1814db8033b5f51d0cd76e9da8c2b65000d14790c67fe1ad9e68cea8a551c0013fca514a0010067151c, 0x360244000628ab48c39163a1389714e2cbf195f1355ec1b662656231a98d848a344e30e0c8091000350b50628033b62acec3ad54e13e06c0981499b0a8641c96ce0830964d58d8caf966306d5eb7984a083af0e4003031d6, 0x5b20032707aa0423c000260f41e8005fd6b81e8000333ad3b0e488f6961e89d05a0540accf28f0b400019c557fd83c9d00011e2442d08f0004e82d05a0001cb119630c500676c55c4d42691e25c5304316657c54246033fa, 0x2d55d8478a56153fa193bda3967200b0a0000ccb50e311e29486d7695473291d2c1e4d15e43bd12081efd9ac90158dc0a08be34003b51c0012aa7f076a570c8000331c6434b52d9728e04d630a001510132d95b2002fee51, 0x87703149e1200032ecbb0568a243038009ce4688d00054c4688d0009cf843028000d8079f0df10000ccb557695429465be17f70220759c0e0d6104a938029aa964147b6f111edba000a8904a090000f2d6c02a38000198e3, 0xb8849da5dc40013949385459cab8411270013b684d2363f492eb649144f871263200174b12624000fe9ba3733238900056eb395da19e120a98480028e0a8150004339d63865f4aaaa6b317d605235929dab6d7c257a9ee07, 0xaed2aace56ec6438615cedaa78d709433c425663a61e0a98e6e153d7f4e09b6cc131192975b82001749c1382001551a2ab51218e400576955672b76321c25a9dc3116db712f9e3500100653ce69cb5da5555314b4da75c33, 0x1c75518502f075686a93826216e8480c27a3891d28a53251bf0930a0005aad324a72d95f09000856fee60e24b7400019b0a0750aebb4aa2d443471d54b420bea9039a46d168e2cbb74fe9684eebe300709382cc0e08004eb, 0xcc4fe8b45363f35e1b696acdc001159f22cb988001ac1425fa736540000cebb4aa2d5551853c505e0e81cb2f657556dd293184f48af635a48f7ece6510018c9cb635000730a9920c64000aade89d6e08000332d55da5510d, 0x35100201d0e3500033750d94f39a72c019d55e0b536d3ad3a5d7912096b2e75000cdd43653ce69c526a894e580331defa2b2cae4e9182d12142325da781903ec8cea5973a8004c7afd036061d503d631ca36d2d59bc00401, 0x9fd40ad0ad9ca200019de06145aabb4aa9e3553288906574f817ad9a8395257b6ca4a6a23ca34cdcf982658e66d944005d424f9b80040198f5dabbd020ec23a5566ea1a79e53c9b9cd2a2714e39c2c0a4d4a59b744b37cea, 0x7f4b4065670c9c0bc1d03965f0af38c51527306ee0c2c28c16f6d633d8cb97ac76ce00025f4c07f56aa60e710000cd8516aca2fe865670c9c0bc1d32b85630a60e510000cd684fea040aad0debb4f9c0000332d5781c1651, 0xc2da9474ce800019d769545a9a28901e40bc1d03965ec168e293556be6bee147f820b3980094f39a72cbe003146552cbce432f03d97c20d15a9090104c2c410007f702207256afb027390000675da55651a46c28b5406, 0x142691b1466800019d769545a98565139948f385e0704d1448673ce8cd33aad9ca9814d430a00144ca8e750000cd856513995da55523ce1781c116a68a2433a6731e4c1702c019a96959a675702cd000401a4b186bfe75, 0x9c7296cb1e79372a1814db97d019fd671448bd4b01e1362588f08000674098882f628596843378c59cc004a79cd3941ed024568b05140166f681b6d4b4699cd9b8008030319b4c89959cc005457079c00003339854d8a651, 0x47719f3b8000670ae81525954e4cf0bcda593b8b81b78cf4bf3be6d2e000253ce69c764272d012c48f4f76766dd9dc003fe78c7b33b000a5cba074b4372b680f7000a047b912af536eef8b8170000a75511702e000253ce6, 0xb3aada3cc3395e9c6033fa448ec5c42e8cf00028b51293526ebb0b30a8ab95b1241cd5cd5b00094d29251ce3a0726c465e92cae4d50d231216b6c0d0f22a14ec08000674098882f9554b016d3c36ead297d97af8efb24464, 0xec23a554a694938e51d039cd3d24d88ccf0732838792ca5c6f4d782d53e5b6ab63ad1e619d9d2482c938b0b7f44455b00094d29251ce3a0726c464f49cd950d456eaed5de8107611d2aa55cadb035e0b54f96da75a87baf, 0x1599ccb8508cee49f252b6001950d456e9815dabbd020ec23a554ab95aada53ce69c739652d96c9b5e0b536d3ad3a6ce89624f1e619caf2482c938c067f53073c0c2448c2dc30df24e001c41eecf00032a1a8add5dabbd02, 0xcdf9bc00540cdf9bc00033614c673ad76b072a99a56ec9f4b016d3c6ecad297d97af8efb2446447719f268000660bf3ad0b95a00019d76954c467f5a1bcf2ac00033aed2a985334ca34098882fceb952929a8add8173a670, 0x6339d73cd9c33d44415da8cf200019d76954c299a65156cc673ab4bb079e41502b8033508702d456ad2d13df807002bf06c7c776b29c1fcf200019b0a6339d6bb583ca32aa92917159936d4670a239e4004eacdf9c000544, 0x48b11624999cce9f1c867c001518cc999000a40cc99900139c30e7b00140a7f34b0f370e8067a0000cebb4aa0f22418502fceb71691b730540ae0099ebace4f3c8006155da5533456d2ae56b14cf2ad80003356cc2abb583, 0x9db156814fea1254d63e26001004154ed8ab40a7f1d69d8b22c60309d766219c3ac1b57b3d626a137e043e7b8779f15d8baaf964da78ba0011555807912075a00ced72c288f28ba1740015d8a80f2aec00063b7afe601293, 0xae71e9be9992880018ccaa9e24aa57b7dad26518de80001374ca19400151b3fe7f00100676bfa8f30fe2412a4c4df61f19bcfe002ea14428800200c33876914a2434874310a20007a45b0c967e0007a095479cfa0020082a, 0x8180aa8167babc2ea2acfe5602403cac7a46480511e5289a06f41578665b0f4144001500ab9570013f9cda4a90e648ff96c8f27a34080034986a0082a9db40b3d8ba8aa240900a2abc5aacbbb8b791aca2593cffa00f4245, 0x2f2002a3bd52f2002a31792ea000951546fa55c004dd2ea550006268020aa76d02cf757b3e8ba8ab3f9580900f2b1e91920144fe8f2e7e2d4b8ca257c2880020082a8ab40a7f3f9289424aa2c7288002899542a800200ced, 0x1200f2d6bf95277861e3e687638c362c82ee0020082a9db40b3dd5e1751567f2bbc4c510b1b612ee391ae9440019f4abb7d8f25acbb975c345e63d0904facea3b8d32ee0014a0d31a600014b3a674002a2b3a67400014979, 0x86d0ed7bde876ae30ace8100140a7f34f6964373f0004e076ebea4a5637b9ea8008033b6005000103099d000289004154eda059ec5d4552ee73291dd135b2f3355002ee000b5177240f4a5e2937f25dc00401055156814fe, 0xb26666b181bae6ce49793506e33984977001368670ce00127c1c33967200222448333a0c0037d8030da7c1992d9112d6d1c48b117410002ee5120082a9db40b3dc559fc73291b6105d744b1b3a978e1834bd5cfd032ec3fd, 0x95f21a2e47a4e62f40029417a1b4002a251b37c2904507e1b5f983f00142284bf9a015f0c22b120fa10004bccd540340800289004154eda059eeaf67d175154bbe816dedf65e66a2d6fe58a500d049c341e7c0116b5e8179, 0xd03421e06840c757b3ebe450654d82ab166b762be474875031a35e83feebe3cdb22fe000a25028ab004150ba9db9ecbbcfea1658e84e81a10f03420632a757a7898420eac6be03f7710173f3e52ff7618dbfc86b5a436a46, 0x81824c000ba8aa5de844010553b68167b28942740bc0abd9f5f24fea1654c5e97f21a1faf709675f1aed91d08f30fe3a1ff3d6ce1e9893126002501eb3d6002ea1d03a00005e944a051560082a1753b73d9779fd42cb1d09, 0xa059ee2a977a1054e84944d026b67f50b2c757b3e8ba7ab0333f0bdbb05fc003fd86d0eef43af5eeed5b895917a0005d4552ef4220082a9db40b3d944a13a05e055ecfaf927f50b2c654c49bfd86d0ee7c2f7562ebebe5e8, 0x23e849349d00fc000149d03a0002a3bdd3a0002ea11f23e0014605b0b6000a24010553b68167b8aa5de84153a13a04d689305c0feaf67d1753fabe3b8b790305edd8874ff21ade848cebed9c5cb6599e240bd001004154ed, 0x12d63eded9e321a107c000127744903c0c27a105e800ba939c7c0930002ea0082a9db156814fecf6510bbd09a1054e85963d026b44982e6745fed73fc86a2f44aab121a1f84b3afac606e35d6d3d87c1733720b799209814, 0xb665dc002a654e8710ec5f28800200ced0fc5785d09305540a7f5d1c64b1e2ab412c62f4170f82895f27c2b11f0002d73963b6510002708020aa814ed0fc5785d093ba31567f2c768258c7c5ae7800b87c0004e15f15890d, 0x55156814fe127747192c768258c5e82e1f1031fcc05cfd7230985b70c1a6ec17772c5fef443317a000f45b26e2f0cb597f001028b1b868033b60655e8ab3e30258381d1a0bbe0c0dacfd551ec207214bb8008030cca2245, 0x294b420e63438002a45be438002a39d03a0002a43ad3a000200cedc050cea640c7f372052e134bd19d58b198746aa345100e2a04368f867e40cbb800bfa3e07c0000eab547c0009bea38388710010067687e2bd57b3e8ba, 0x1751567f50b6c2c51be8900f25adc9bc1b64b54004019da2f6a607eabd9f45d02a8ab40a7f21c2c742db09576fb5ccb599943a9a40002943a874005477b2874004019db53301177098ac4868a580cfe92a6598cf940e821c, 0x56148ed6be54d2002fc67a5aa0005e87e8ab3ae1d53dbf19e9348000553b6814fec053ae9ed9a69e130bb8000fd5785d4010553b6810bda989a67c2d52c6364bbd7c17a00200ced17b53134cf805540b014330fc57aaf67d, 0x2f600d022ee9a63734f6700005e96a8033b43f15e1740aa2ad029fca4ef0a69b357829ec067f558d2a2d540f8c9cb269000f6ce81b15aa0005ede15265aa00ced0fc5785d02a8ab40abea690d91be9ed545ab6b8485d1, 0xc4f42d34ddda463718a657bee2f400401a053f85e87e2c6ba5349770fc0005d4010553b62ad029fc391aea690002f4b54019da1f8af0ba055156814fe67043471d9aaa8ce8262690fc002063f914a32e359071200f15833a, 0x9f77a32bc037b27a520d7388910edba386e2f740044688f8793ea38cd0f6400401871442673b975a0005ec019da0aa8107ec1b663014ca1751567f50bbcec646e0a2caf7559c0008033b4155020fd836cc6021751567f163, 0x1d0dc474000a8c3a074000ba83a074000a8eea9d5000a90ea9d50002b31d18bdbe001836cc4ca8033b5fd403bd0f6520d738876dd1c371b780003f60d995662660bd8020a95886c75b1563c4eda058085d3190f2289fd5d5, 0xce03f60d995662660bd8020a95886c75b1563c4eda058085d3ddc4d6f4744478889053e4038908b074000c1b32acc4cc75b89adec019da54e2ad093d16f1165be1d05acf3317ae6260740008033b4a9c55a12d19d5283, 0x8ab1e19c0e81b98c9d51e8b7cf74b59e662f5cc4c0e8000d19cb91a7ba0003f60d995662660bd8020a95886c75b3b45d4558f140b010e8c653f86e2c7b7ace25bc7988f112dba419fb00e78e7d1852c58bd83ada3398dbaa, 0x2ab2e8e607966c6b40016a9da7a19c1e67a0f0ce65232346b5b146e35a000b5573862a4ef0b3872c928d6e57670002f0a932d540a7f1ad494d2d165e07f46b4001cc0f2cd5e80986700005ec019da0aa8107ec1b663010ba, 0xb302ea0082a9db156810bd1d05a8d6890a10ac2d6bad4e21b0654067f4b4e60c6ea7b77e15cceac7771dca0748ab5622a544850d85e8008033b4155020fd836cc6021d09a6654cc1751567f1ad773112671e68dd6683646b, 0xa04c4417e75ca9494d4393adc288f0c62a6c8d0b81ad0000cebb4aa56c1e44830a1d140988b7305f9d72a525350e4eb71e1a6c8d0b80e80000cebb4aa56c1e44830acf2c4655cfeb420ac5e99ebace4c740000fd836654cc, 0x8f35ce689840012fa80402800309d50000675da5555461593a9ddc256cce0000336155da5559c0e0b40cf4014e344415d2c7f7021bb18256c0014e98230400019b0aaed2a95b0e8c506b656cab1d000019d769541e44830a, 0xa10c158cd3d67000019d769541e4484fe05568415c01b8a67aeb39356c00019d769558a0c24feb43714c20000663a2bb4aa30964f14079120c299c03a072eab09a4aa98db6ce0705a0ada00c6d4e321e65c0ec907fe674d3, 0x79e4dca7950c0a6d9a5aed2aa985539cd396901086713b915a5f9815ba63d7f3af53165a0cb22420001e793729e543029b669655530aa739a72bfa7be2969b3ea9d6ce2b2e106a53a69eb1167000253ce69c7405ad090, 0x94f2a1814db34b39a71d90a032aa91d3f2ca240513c667000084401adcce1fd42d21000084401add92a605763cf26e53ca860536df51a59554c2a98a5a6cf3675c332cb5942a5235f4ce1064c17c56b59c00005d6f5c520c, 0x95469698553211494eb4e97dc0c10dc01adcce1f1108000f89fd42d7c4002601e793729e543029b6faa734e59d2758d2caaa6154e71d01c14d4b0835ab3f304848c2196c15f100095500dad02e1214229f35a0014c0f3c9b, 0x1d0c2abb4aa308ad9b9d2334a0e81cc2b436fe8528cb6dafee0459c0e01b5ac4013e29a92ed2c6630905fc92920a105f8001853050d8000675da55090b8b208614c1857444cf10834a000f3c9b94f2a1814dbaf339a72d76, 0x1aec78d0000067052961f16ed79b2e52f33a974d01722bead8af800a8ead95b000a90eb95b000a2657caf80052057caf800a8c680d0000520680d0000ba4df12e80053a674ce800ba88f11e0000660a815cd400261000033, 0xc35400668b01590ea1da5e128001a2acbb5a2c0001846155da550a5196fee0415f6da2c2ce5fb8022529e0940000cd8536d1602c0000336155da555a1072db6ce070479005ac41c4d505212162b6257db998a304680af800, 0x6a393e9e0940000cebb4aaadd4460099e21c8adefcbd7297b85f8000663a2bb4aa1295b81d5118026788410e456f7e5eb94bdc2500003317e3a1855769550acc255363e251fd2d0be6ddd4f4519dd305b69a40b10072554c, 0x7f538d1a53622af36cc20c990628d000080740e8b5129350012f37b5b55fa075da355024c50000675d85f95f9a96940098200139d7995f0000cc52c510b1852ff8bf0000cc7430aaed2a84a02fceb2b45f984b50dcece523, 0x5f56b65e2d8c16680005539c740e8b512935461e6e4a2cae1d06586a468f0003b20555da55530aa75ba534e3a0745a8949aa3129251d0d7f500cd063ea4b3aecc4333ad3202a1b980018dbdd825f4240185a671268000403, 0x936ad94b88c1e000291d09220db15b0009df298eb5664793ae9b25d000db5f0991478001d956e9800aa534e3a0745a8949aa3129251cefaed2aa9855334167e60c2d212360c4191866150dca3ca4ae25c31d6a1e0c116111, 0x220b2dd700097d00e0025e0c7146a9ca64ba3c271b7ca984556d04c81d768d540970e002534e3a0745a8949aa313be5f45152e8f165830713024c8bfb810959be0001c543db6a97001492534ef94938c888f094740e00516, 0x3ad85b0e0820610e9f70003ad00676d6e8a30aebb660b392aaa9cefa1e680c7039866e1c2a4c17c4623253cd5f5465063e200129a71d03a2d44a4d5189df2fa28cc0b3f304c4109322e25c30302bceba1dbf94e0f88004bc, 0x8a3845d54920c700e5580098167e6090918432d82c92001006ce4ed7c44201c9d6add14615d76cc12aaa9beea1348e9fd2485a28a01ba5349868624c37f6360c8c33c2a150182fa7dc00200caaa7f491e68a27f50b4004ec, 0x12fa55509a474fe9242d144f87123e1000f8a00cedadd14615d9caed2aaa9cef3414a12ea3c07392a9b52970e3c16c4c15976b5f70009e6b616c0008035bace4edaed2aaa99d67c4422760397dd2ae9fd24cd4f88004ed, 0xa5964dbb5948129424041c5d089540da33a80026a5767c2f881d5341c32aaa99082e74965fd7f9dcb2e9cdc29d74f6f6d3cbe6fb8004be002f880057695554e00cedb395ba28be27dc421f0d31b840e708cab92420a01be1, 0x3a800019d6ea23350745e881f030ed98200144efa0e80000cd855769543a04a5023055b81d51180267a901a87dc7504a000aed2aa6a3e2074e8070c01aa600f381d45a0ee9c0d364e28ada5d0bb8b00e005e0620f8d88d3c, 0xb38db615d76954162a63e295adcce6523b8ad0727e4da393baf8d397c4000198943046118510d6220bf3a9d4b38db42c54caed2a8d6e73c299459a5ff5a14d96bd08ceef88004ed1b4764af2d00000ccc24d4004006d4614, 0xca2fbb39e772e14204a0000666b44a182308c2886b1105f9d4ea59c6daf8a28a34a6d5da554ad6e7935f7000066c284a10d3046118882faed2ab3a9d4b38db5f14515ae5ccd6dc535a000198943046118510d6220bf3a9d4, 0x8d4130d6e27800ee202bc84106b400412cab65cd68000675da550900f371691970802752eb511304ee9c99840000cebb4aa1200aab746285686cb80000675da5530a128434c11846220bf3a9d4b38db5f1451a6c8d16b9ad, 0xc4658e551ad803350ea5113046788722b2bc12dfd3dfb4500201b034e2f8ebf653bb507cd68000675d84a577c4658c151ad2d4b67275e035a00019d6e85767015576954250b1e23aef42f28b3462993da0d2cc873b95a3fa, 0xc9e608002348d4ee800023a88d79af000a818fdaf000066250b1e23aed5dcd6982add0aece02a954feb274ee2d593d9a30a0000cebb4aaa170066a1d4a22608cf10e51e8acaf04bbb100daf409afd768c10000675d84a577, 0xc3f1544a0000675d84a163c475dcc218221a1541559cadcd472757814a1540003321b5dabbe232c72aa00cd43a9444cf10ebac8adefc00728156c98550015da550942c788ebbd0b35a6081559cadcc291a6526bcee99a04b, 0x113330122c75a1a43635e562f89f1000bba609f100006643660c2b9a8c28659aa19ab4f0d0e33485f573b5e0018366a51035b0ce653ad998c28001ad4be6b40060f45763cd68008aa8a4c1000128730eb4ec69643800523, 0x9560005284c03c45c0580c3550b400033ad75df11c2b21ad46f5b946842948bc067f59c67743b4a919f280cc7dd07c000232c0fb8001cc128d0487055304392843e27c4000199cc128d042ab6158f47b06dad05c0f2cc004, 0x1f0294afd390005fcabc79a68000e6523682b1ed6d000000ceb5caac475de85c2b0aafeb274c12ff1e4ab9cca46d0563dad99000019c1fc470ac8685514b019fd5f3ce223e7742d15845e1ddd34a907633c865ab94020af4, 0x6df42a41462caf9f4abb7dae65accc97995600019dada1515e850000672ae0fe23ad75dd74caaa170ac8685599032e623fb81167e8036fa6950631480a72825cd5eabeb942424c80012011d85090a8946611e8033b60cc06, 0xff21aa41b0600071d0a9d964e7c0969d645c8b57f7cb47ac1000bfb59abf8004bf430d156600175a8550a0017f70750a0000ce15cc17f6fe865cc80000ceb5caa85615711d77a16ba655cc812d64ef9cc47f758ecfd00, 0x12d7ce625d914b67d642e36df60a5e5bd8016a2de000c1b662654558037bac9df37f90d6c1c6b9887a6b9c4487a83d2444e3d698a268c2b3f0ad22db3470469ee09861ace691da8000099ee3dc001749ee3dc000a6507a0f, 0x6b400019cc8ad72a82acfe5bb4016e8000673f974d6b95542f3ecab8564342adbc6845b2d6ae385ae51b797fa150ce1f86c27e19d4f4c44c567d6e9e5caf9fd6e800bfab756e8000eab756e8009ce4fc9f8000673f886855, 0x677cf275dd0000ce55dbca05042928a5be793ade00006732255d6b954b76de5dda16ba5b9dbc0001543b432a7e3fd545eeb7aff2ee800067322b5caa85615691d000ec3fd544516b432ecfcc4b780001335a6b4002feb5a, 0x682b1c1e07c0000cc2ad0282177452d2577b5dec99b501e3d2f3df400148de5163abd89f1665712779c52a345f379c00163abd89f164d49db88dfd406be77712a32b22f06848570c55042f3800a2a6d4da8001ae6d4da800]
private def sub_c_0_4 : List Nat := [0x24072c004a79cd38a4d512c445a8f3c9b950c0a6dce394b3b43e3fabe79968f1cb656d0563dc50784e03e0009db29e734e293544b1103d9c6e130751e0f9599f2a3414acc195a4eb8b57a5507c00025938b2bb8b2a89c07c, 0x9db156734e293544b1103d5e21e596a4e65943a1aa478849853224d89d136cfcc06fc919259548e2bac371cb000cb2000a234e00253ce69c526a896220f931e7e4c934f2aa85dc5550cad835f314a72c3e0009952f01e51e, 0x8ab48e53ce69c526a89622a170067696a9c764272d01396c503c89078c308514c11b9636600618669154c440868558308008ab48e00ced2d529e7310d12d64e7c0a58d6dbebe113c56938d3d5e97872ce5800b291ae62401, 0xb2629635d946df5f1fe113c565ecd3cbca1cbc4898000661567e9b50c21f00007c94f39a7149aa25888b54e394b65a729e79370062aceda1748c30bfabe6c503c89018428a608dc7793001f433b649168ed4235e1840007c, 0xb7977465d936fc03eecdee2d57d086855c465f685ac8c356083e1542262c85cb247f9442ded005d6df41907c0000cc2ad9301f88c86ddd19776564582226184898009fb2aabbd30ccd48e8596a94f39a7149aa252a086896, 0xa794ea651ec96f2c4bd800066156e8e81c6a550000338aaff8d691300177465dbcbe8154b55eeb2776407d630f844d8f8ff551025fe1540f80001705e6e6b9ab69540000cc2ae7595adcd71d0005d0d1fe43548c44c00033, 0x1749ed1af0013fc82104000a8c82104001200b1281207219bb5e52060002a8ff8a73f69fcaa9e2aa0aa60d2f66bcaa0009da3fe29e09954e82a996abf94af275e0aacd16abe1105cd681e5adb300230622c35e00306d2b, 0xbba294659130f96f2fa1545d79d4aa000066ba69d5dd19629486855a834ec821cca4740163d8f0594e4e5aeb0012007c162ca0a0729b9a90d4bd402e67226a8e580020720c8214d6ed2169791e7886bc52904000098d79af, 0xa210d23cc3387e5e257a626493c45a0d165b06a0ce2d87c95068800abd3f52732d000a50688d100188e8597dc3473291d0058f4421a02e88e5e069b241a600285b6f399402c7b060000cc2ad0ac6b422e636f5d60001990d, 0x8020f01730800802116306c182581d8d1abc5500060db3132a00d029fd7ada117f443112f8583bb0344005bcbe84342addd14a32c3e1132a988d74d415d742d835391a6f1468b24beae7ad1a090f8003299626480001997d, 0x296000ef94b6a852c004953be77c004953b0760000266bed7c005fd6bed7c0048a91923d413da0000cc2ad0a9fc73291d00682b1c1703c1a2020af3840000cd924af8333c5ad0000674097490d0aa73291d00b98d0563cc8, 0x3f42bd0c00004cf59eb000ba4f59eb0003f46c4b639e40ed90000336850ce1f93f8f2156032627b452c978f86be1042141b8cb836654cc773338a5800a1652ce039e40e8550c16c6c83cca5800066d0503b9e6be760a5945, 0x86652c005025ba43457dd9296000198559fcc1a8550b728d08bfc798670fd259eb6b4e10a5b6415ee79e21d84488f5fd2d54c57621f236570e673e96b9fae40f48af0000ce97a0715efe9313da4302bc0052f40e860b63d6, 0x139cf71ee00139d1b2360008b115a246e552ec8c3b46c00019cfea161550c3435e83a497b728ae1250c0000673f82a9c05d021178b729781251eaa480055f139b54308600054557e86000401a04ba48694b12c1b1ca17f, 0x8ec47800033a041568540123c2bc4b0cb789019fd22415e002812dd21a2be35d9315e00019d020ab42a00add21a862030cb15f64e7c4eb23c47800033431051afa6a4d83a5b911e23f1f88f0000ab3f9642184488d8f7218, 0x87aa4ebedae7f90d5270954917711644e89a9890c0002d479ac1d94974731e81e8c431e5a40f3430000809b168647c00033a0415685ae96df42a00add21a2be978146e4a90ab9b565a47824af15761e72baa815e0007c2aa, 0x18983f4010553b62ad029fc8d8b1e275777e2e2aa846c001580c29f68d8000bd21b0067682aa041fb06d98c0532a660ba8ab3f8b52691c658ecd5540d8eb6e5218b7aac0614fb43000306d980d85aa654019db1550c431, 0x2ae5e0dac3446c2bc0021817a43600ced0554083f60db3180a2acfec4c8d934dee12cff034dd949cbc55d879caeaa11b00046d8990c0bd21b0067682aa041fb06d98c053285d4559fc344b1ab0b941e46139658f7572ba69, 0xa4a9a400033bba32c8685560d42a0087c121714515238c4550000330ab40974d0b2a8dbc57d0a8f35ce009e85badf5229998f42bc00033a0542d7490d0aadbe854015ba52c579fa2026c5b211f6fab244b52f08568d52049, 0x1ff496a9ba01969a55fc010f8242410c214563c5780006742abfd8f57e00019a6970335001a690000cc8685515f776a08cb2d5764aa269803352161adaef00292ab8cd984dc09cc7462bc000338c4dce842b8001042fa41f, 0x34893a33e1a81e95066c3c6c800019855683744c150b7c57158a10d69789d34d825d77c08ba690000cc2add19a860a85be2b8ac51545ad9905f70d6270792df06d98999809d68af19b8e9348000664342a8af9fd9d711ddd, 0x550d05a5dd1b5a0f26a60d96e1f134b64b31333013ad6de2bca58cb12d4e658c06bd6e1278a215cc670ce000a8c670ce000903068ce19c00120020b92788e6a425497080001990d0ab609758a5c0445e16c067f4b9eee252, 0x962f6ac9cf17a4cb6ec63a304002fed997b40001985530542df15c56297466a07cc1aaa01e5ad338436cc4ccc04eb5b78af29632c4b53980cfe9c21c25e8f58000330ab42b07b6f7f429534800066154c150b7c57158a10d, 0x6bc9a4000333058a02abe22741e58a10d4d30043e07ec1b32acc4b7c043705794ba73202b1cb1b273c5c232d8330697a162bcd524ce000066155f1182a177158a19c4d3005eb07c9041fb06ccab312df0136f15e52d16563, 0x24044084aebad87eaf59396135313b2b1152ca76af97ff2d5ff1381272d91a4b880d2e45da540458ec11000066155348a5c05776cc07ec1a9a40010d3386082a8dc15e550a5e57ac61f978d93978345ca4b7b7a88402e3a, 0xc4658c52a34a6ccad7c8900f389f1532f4455f23159a18530615b27802d7aeba526bf06c7c0416bc00273b5e6bc00200c072243edaf0002885f4b6e21a9ce5cbc245132c9d938001aec9d9380079588cb1c5595403e56013, 0x9db14706e2a8c5532ff8c264e184004a79cd394b4df3656448b503d1b8241de03e98ecbebe54b552cc07da22b4e2ec004a79cd394890dc3cf3b6033fa07c9485dcee2c53009788a2fad0d9452f07c000113ca1b979ebbd23, 0xa909a53480049d7bd4c2414345a5c716b4d2000228527e85a4005108711e70ee8099f57a65e0d1f600019982c50155f126917ac522989078b188308a2176000115e7aef48de56232c6371af5f3176cad9e4010c366048079, 0xcf144ebb26c502aab1582132cb8fba1897cf2bfa6508d1be96b782cc2d919b8becf00054633666c00026660cc0005d27a8cc000033c50fe9efa343d19f6af4fd65a9a55ec5b098ca0005154d29a4005474d29a4005d4, 0x678d781f4d480e94aebc1b1f0d7c2083e0000cc5dcee85697c2ad0a33860b143e21b980a75d93628241c983e468c9cecddb814af6fc84cb2e3e1af8420831941f0000678a18a0557f4f7d942346fa5ade0b30b648e62fb5e, 0x628241cd855a143712fb8eabd5373ebd23af036fc1e93b70d4eb800ba875ceb8009a989cf467d3b31e4d308a25e7e9a189b71c0018a16c120d78000558a6185e2b3c0000cc2a9821774286e6029d6673143e2b26c5048393, 0xc058a1f103e33843452b4280cfead39174a576e33b2d4a99f61b37d4ec5aceb83e000098eb9d7001749ec1d70000cdf11820aa2ee856286282419e19c7263730135e65075d58ac10987a33ec5babd3f53499c0000cf1435e, 0x468342ed8ce06e2ed83b092680dc004932804d0005d41762ec004aa8ab3f2af4ed7fd0b92fa4e8ac4d20c4144b82ec000330ab14c30e55c9c8d0308000666082a8bba143701f4530c3938ce0a507c000198553042ee850dc, 0x954730a9879a7c0de81577aa60f8000330b41541ba329d603f010e46ba0dc000337c4154c162807d1565500f026044083fe27142aaf4fd65b5ae17a5f6df835ffe029977e266ccfc3a9162024c882904309e8a3a8e22d0a5, 0x8e82081c861afc8d05280d61765c48345104000118610c2002738610c2002bc5253ad82aced970c200276d6e8a3672e1531aed2aa84d2363f49048657bad924516176c0e96310cb8670ecc8839c2a0c13866e69e16800033, 0x3ac678846700b4208004edadd146ce5c2a635da555530b4d2c41605c8639306839b30b5db005a0014c6e157695554da9474c87471a2bb8b88ebf0be6a196c2c720009db5ba28d9cb854c6bb4aaaa6d2f0b61cc0a0c1a93fc, 0x675da761d61e4b34415112810042c616a380dcd2c82cc1248c1182000098c118200139efe982304000eb4e96a584182b5cbe660800033aed3b0eb0f259b2a89a4610e0500004be8573b9fd61c4e3431fd9340000cebb4aa, 0x21a1546e58f650aa22b8c26500001990db5b6f71abfcbdcca000033740156a996abf993af0557aa8d15a719c0000cc2c5769d875ad2e14c237c1ca54c304002bb4ec3ac3c966882a221630b51c281004c1614c22b40a0000, 0xcdaccad89080000ce7f623c132aaa9cec3acd16aa5550e5005f0d9cadc160df38676f0224041bb627b1993280000cc1bcfec47826555539e2155d00ff338c4486ddd1962955fb2815f006b187cb279acbdabf0000ce7ecaa, 0x87d1993f26291322239a7a4f4000eb4ec6a46f8004aaa10242c39598e91e6b9ab5c3c1ba3b9a50000cd5fcec3ac0de7f6230e469582e0995554eaa87aaa8d14528cb6500b6961adc396883856e210e1a644080b06f904bb7, 0x4bd0d60440eb3d00e092478c09e1fd27a4f70f93ca754fb09a0dc738be96528a6a9131f93fa7900097a1ac0881d67a302787f69ed3ba558e70cd3127b00097a1ac664c49aa3ec884f69661327b001001fd414848a052ca75, 0x86b1be092478c09e13ca4d89a8f93d4664c48ce4689e24448d4e28b3c927a4d4a941afcdfaa0e13c0024c075544a5153aa508b381480529ba8a92f28613c2c54d2875123c4c3b8d71e62c4f0004ee9562fc4e4c49e800400, 0xaed2aa761d659a3c841058a225001858c7701c1a2d1c3040dc8407a3c0696496079906fa0740813ca4d04c3b86cd6f240f18ce3c4005d42903c40049854ca9d528449c0a7d484970a41164b40081cfe9fdc084bc8aacf403, 0x48c2087880094f39a72ce93ad38e52d963cf26e543029b64a120b5688910cee8820013fb1187208e00019d769540f878d23c502081bcfea7cce0b80478037581f0000675d81f0f1c512aa91d02aee209885a52e020800033, 0x290002033fa360500000722c618a00ced8aa24084509a4789631410144ef0840008aa1e4486232c700676cec3acb35a58daabd3f6b58a2c1b865fd5984e3871a9dbd1e311a23e1ecbad48840008033b5fd60db309c665619, 0x17bb1b98200157b06cca99966200cedad78662ae1b99cee72ea456171d1a91703989c7161822805000062c8c48b0c1000046d58b8000abd836654ccb31006084ed8ab8a91fe2c2808d138baf02f64d5ce1bb5b33a883b9, 0x2e7332b0170000cc1f04706f40839577ad618a00d5ec1b32a665981a8758840919d98a71b58c2905004b5938d7339dca45be6294c14fd25b0422ae1c6a661ede9d986a8b0410820005a8eb50847f8b2d6e1656805ec9987, 0xbdc296ec95fcd33501100002e1555fd020443fe7ecaa338c46cddddb26296b18af02e0000babfa04156bbbc91e808af382200075a7603e08e0de810d412218839108803156bbe2982157b1b60db31630a4140b277cc52882, 0x5c0f2d6c1b7b700c042540be0029ed53bf935110a4e9fb9604831f60b81585b528e80f80053d9000daa9b2fc1a0ded331f25f5a41f0370005402f83e001544484ca63f86c1b8000672aa8105502e58cb51b862358c4b5f3, 0xa1081e00b2b5613b4f602e0796b60dbfa7b60212a05f000be6a9a4acb4d1456396458579e8cedadf0042f8009000daa9dfc2d54f6aa037526be41f05fb4d9618fb81ae00dc002f990154448207802c7d82b2b5613b70a1ec, 0xaa77f0b55a672d48d8fba514417c00036bf85a81bceb0bea4e34c6b4e20dc004800373aea9af98de9c42fcd4c1b3b6033fa0c492b2d22c68ae585605f0015444850840f32995ab03d80bad6bdb0109503100090017ea8890, 0x2d57f01b8e3aa9202a9a9380b35306ced0bf18e34bfa0c580e6559886264cf34ba12197f2f05f00118e02cd49daa7a32daa86880522a758f275db40f30c40014996abf838eaa23432432e3585faa2242652b08716b42f800, 0x166265553120ac1885ad05d0f3060044582080005f06c5aafe0371c7552a9c05c1a188528cb8de50a6543187079a5d090b5aac03100080b35276e0d0be0dc71836bf85aaee4637f41892760381f66066993c3418800036, 0x68b95dcb524c04e046a000aa9202a9c6dc1b3b60dbfa1235472d8910011b676ddcc1a929a2e5772d492ff3811220001b16abf80dc71d5490154c528cb2851be00cedc2424103882560c430683cb5a7b20dc00878f6d2a082, 0x32492928c677b6742a486200166306c019db6e900b088697e065c3b65ea4c310005328582f80006d7f0b548006e38c2f8621042446a551aaf758a1523a48131e8cee97f77169b8106e002aa55380366276ddc80cfeb2da4a, 0x252d1c6a00092c80c488000fee69e21b11040000b963a621541bde0284188000362d57f137de0aa80dea9c019dad39a2d2363e18a9b396cae289253a53240dc005fc2d521ef03458033b6cc60dabc7feb985f0c430a003a5, 0x5d0d247a000a041540b9631e89bd8890d104208000229554080b963a62189888821e800019822a0405cb1caaaa6155b695f703006a8b96b12208823841a820800553397041c0c019a90b2a884bbac57a788a895e080dd891, 0x3984b40003302e58e814aaaa6088414067f415537b116ee3fe00c1021a45e168ac2110eddfe14458dcd71d1905c420004a79cd39676da0707772e11080004342aa522c43d08bc2d77f9b07f800aa8dce919ec68add9038e9, 0x312ffc47800044cb68123414abe441000a041540b96395408841108a634d91a0a59d6c46f6af906f55dc0dd6a480880003310408a810172c72aaa985580cfe937b116ee4347fc01820ccc840f4aab55b2c92d4a842000211, 0xcc1155ec1acb617d020aa05cb188280cfea05a6fbb86e188b77a9623cd2598c3583d2925f1ff1909c45699694667e30c3b19a880cd1040029b0ac11e0bcb1bfa03d5d996d6bc130bf015028209be9aae721a90f36554, 0x9a904276e0d3d8dce84d6d104b9a65035999025c8cce8eaee578db209223c410007c8ed44e08f0017504108200138f0758d4bf430d10820001540b9632d40d8310620001540b963a0408996c2f820209b696a4de0d831022, 0x7a28b0840006ed4bdedbc435e8f484000066156403249064107c3922080000b963a62189888cb22754c2a9b8bdd76675d638d79a44160d6ed972b6e6c6e6b8e6502e9981a5fe3ad8eabd02e849b58208004df0ba1740036d, 0x79e4200036daa6c44869081963d4f6376a5e3a57456d7b6f111e940aa224200ab09db042d68f8b1e1247a800494e58a0140000dce8456d494e5a43b763625007aa152bd5ccf30f5000e68e8226280000841ec6e742125396, 0xadae59bb1012804203100021050a0084b21000084401b128ad113818ae508001b1734e46968355645000031121b54c7a0f5bb04cdcb36da467b1bb52f1d2f1084401b128ac16a2270315c8f0009db0408f0490a0b1f32609, 0xada501bb1040000ce2a9382754292fb968ac5992f0691ea0001986202e58c2aa6f6237cc86b777f501889a9e64954c8f373a1062243c34402208000330441540b963a6218988b6d19644ea98822083d48f0f46e776314508, 0x2e58d888a5b4f3acdc67bb30873068820000cc1105502e58c314067f49bd88b6d6ee436f99a4c34208668f5aa64cc823962074e46a3840c4000198172c61882aa6f6ee6930d311104336f990d7f501aa993323ce59b9a24, 0x5662601f0001294781b8000660882a8172c618b014eb1040dd37836bf97811a0a5aa75457ce5807cea01b00006605cb18220aa18b014eb370c4452c067f4ddc4160f4be3fe2b4aa313825b9894a3c2080003304415431602, 0x4a49533d8f50000cc2a822c053acaa8369fd4f56404c5825a80b963468294bb83e0c4f40416281a92a808bfe65b76c5db0769a21031000120ac19b03c1a80001b4fe044d2d8293a0f2208006213d0d223c8f30c4000f3573, 0x2c74f4aaac8582130314067f43d6ff252c1e97f06c646978a07f92f69b7aa331aaa2040f0eccb99e18800431870798614ba5616b481800067192551388ad32d28ccfc61876335103543fc00033044157015a77f5018b1659, 0x806939fec0abf2d358388a10b7d48f000c1a13160a5f9dd0ac81d97354410f42456fb474b5959234d208400006716e2f2414f903e2fa3420800288438c3b32e679030000cca9e286963d4000330aa0881b4fe06f80a75817, 0x32e478000330c4154110369fc0de856025903d48f4aa7fd578841080000cc110369fc3d42aac80994280b96323cce9a791e0000cc2a8369fc0896404c5821881bd0ac0405cb19087f48d052c786322081f07990f8107dcfb, 0xa210ad332458805000004c9a965cd535e2087a08f0000678366a10822e1882a82206d3f81be0202e58e55013022041ff13865a97e65ddcbb6fff00ccd99e2960a25e2078758c8c03547a2c1b7d1a0478ca0ce63a300004dd, 0xa053f9cb0dca11479b79690018088bc5f4f890a2f2bd35457c0055e2a12a8a800005540a7f55ecfac5edf09829058e3c397782730a8000a16d85be948001351229408b8904a100086b104a04464717e8b496b2800012fcee, 0xba6608005029da0a8afcec9fd3ae9e987bb117b171dc9fb9f4c9a1a729854b1987000dc5cc96b3260022f999cce9f12139057a6a8c38009d80aa76d021c632e033fa4a583d15969c0445e339774a8608003fd86c908bb800, 0x13b276938a040aa854fe871778ed9827ca3728f1820018088bc5e8be9f0c10009d93b49c50205542a7f182871778b4e0222e1322fe014845a4001697ca730b48009d93b49c02aa053f8c115f30e9c5fd60f4565a5d7ddf, 0x9d74f6761502be5a4a80009da0aa8160222f17e6cc339aa9095ec0a82413139cd88cb1926ba552d25a4004ec9da4e28102aa145a61ce0222f17e7c2422beaf61c04c2d2002764ed2714081550a2d2434c115fa3f1baf0969, 0xa158080b96385a1323c31923c3ed2fcfb80693a091428b6520a10009da0aa816029d74f48bcec9fd1e619c5f332540868a585b3e300c067f49092955e8cf2ab3ea7629075cff9480013b415502c0445e2fe673330ce85479, 0xc515fca11388ad84c60000066154110c0c515fca9e0d9a84208b86206d3f81be0202e58e8436456213081d977a521f099e6862508001080c40da7f0220aa05cb18c0284ac571b64a18300000339a845c310550440da7f037, 0xae79f4ccb7d2a000019ceb14b64e033fab4e94b3ec676fa9d8b59d7290000198c0abd2a8841170c40882ae029d605cb1953c51422bf9424950f2c9d975625080003302e58f09c007f2624262e7562294a10000660882a8c0, 0x664208b95086c0882ae028be5086055e0c40da7f03702e58e16ac1099a033ec0cb911e8afe048cf1a13b8c000157a5535ea1142de90d9c26131fc95f0000cca10c0abc4208b8620aa0881b4fe06f8080b963290ac7402c1, 0x6d3f81be028be7a084142b2f4423057f4be9f44ce287fccc2e51420004202a95f43a7984c57328400014908210002a2b3d2100000600b35402c000330c40882ae0202e58c841172a10d8602b114b019fd2524a919c60000, 0xaa0881b4fe06e05cb18fb87184c7d8000660882ad0a06d5fd2f950c517e0f467d80716eaf24133399efd1690000cc2a82206d3f81b8172c75fe8625fc50795ff37db945accdb302a0000198620aa05cb18c021aac560822, 0x6f42b0100b2845a47dd97354608af90420b5ae5547823cf43099e68624140024588147525a054c61a08d04f47199e47187256340828987b8414004939b841482800bfa61cc38000eab84c3800098b04f467d209578c1000, 0xa980f8003d27a045c1f03e0012a882905000ffd969050000cc3105502e58c6010d5621316082206d3f81be0220a45ea623407d836033fa4a497c7f8fb8f165cd53d03043ec000330c41540b9631804355884c5820881b4fe, 0x660882ae0206d3f80b96306e1886010d562b04260fb20b1e01f15f7fa50996e7d07c0001981706c0882ae029fc0dc6010d0c458d588fb20b1e01f142878540a10000675311a60d7f440d2f95f0000cc26597354609e903e, 0x121421038c0550dbd6ac3105c640600001b824284207550dbd6a82ebb160c600000660d83f60d995332cc0bd21a8601f3ad46d6f6d6da8c6a8b201bd94827a621c44c3c8e0c98620000cc1b0220ab8081f5980fd8341f000, 0x8d83ecbfc44890508f3667c42e647d800d0711224371cce5080010d18089083b86a103ec0038876230060000a80570600000660d83f60d9956605e90d4311541f0220aa189388960d9019fd2d31801880022c4a83732ce35, 0xc1b32a6659875b6b71adbd2ee346c1dd81a2000689e68033b4ae2413b900da4399458a0c688008ab55200c477b27a11616c25a5700044489111d3e1500000cf06ccab304362ac019fc154b1a7112c1b2033fa5ce6930d0cd, 0x344688005fd6d668800544338670005403c66700054733666c0054875866c0002932e65c005477ae65c000360fd8366503e4302f48686202e3ee6659875a8dadeda81a30c6d68552c6f55381cc7a45a40029940857000033, 0xaff0e5f2cc8b2eac43f00007c0da7f0178028605e87e21b836cc4ca9981887dbad46d6f6d6da800c308a817f3d185d22db32348e068d738630f4ae1697f90d52409589c984f59973982509699b61a4fcce09834418800026, 0x13043471cc8196b22033fa0d86a92960fb4f03cb146669623dd792fb64d362f084bd58bb318980000cc8283e0aa0881b4fe0c40de8507e2d4f028409002e58c6a3e6526260000330aa0881b4fe0c40de8503e02e58c6e51f, 0x1961b136dd33202f4000330440da7f10d1c63d42aac807c1881bd0a2d4f004c0172c7729f28cb0d9019fd5a74a583d2a08f75f19d49a6d6742f4000330aa0881b4fe0c40de8503e02e58c8287e2d4f00485085617281e3e5, 0x4830ae21cee104002af40248d11733a1d8f47fc718000661541bd0a95403dff13827557996c2fa7a5552fb0a11eebd6406cc4034400033130154110369fc1881bd0a07c43471ac81ea2f65513827444eaf32d85e97847baf, 0x2e58cb53c017a346840d4bc2a4c412a9a7b782b1c067f42a4410000668b12a6355aa81c5480006605cb185507c0881b4fe0c40de8516a7803445ed081a8a4ef08905600f2e5098bc75f4415f87f90d4f4be466a2a471e2e, 0x2c611c395025903d41858c70c1a52f5f82715fda5e7a0f383e6a221560c65fd63c99032e884798bcd6b171c08138bd2b8360000cc2a82206d3f81f062a140dc4c0826de1fb09938044000198980aa0881b4fe0c40de8503e, 0x756841ccaa85754e77400c26979b64030e16709a63107c0d8005451ae0f81f00097d302773fa9cd38a4d5129c764272d7695554c6fd232254fdba52434967035a71b1b023243580da9a98f41433a0f8000330453b0eb017, 0x20b0ae77062442ee2005c30c6e59580900c40001104720aaee0250c0c4000198229d87580b9630756841cd5307d49321d55c2cee01f00006605ed083a0453b0eb16333c1c2ce134c620f81f00006608a761d602e58c1b576, 0x9a8fea07e0fc5d1762f61eb64ed43f0000660880b9630e540823cec3ad9ea001ad1970192916225ed35550840e0000198223ad3b0238172c61ca812c80603d448079c10e5acb86b0000cc110479d87580b9630e54087aac8, 0x666b6c7c3c868fecb429348b0e22f5c348cff0358001201e5cb06200008a761d602e58c1b10507c11c395025903d41858c70c1a43106b560c6686063c781c26a2210fc32ec7d108f3179ad62e381025a6e2f29a0d800033, 0xe018c7a96a0fd1784c2937fb0d9270bdc1eebdcb2f7120209da96b1391d18a87e0000ce000bd000fe618cd449c79a0208248b99e24898000114293f61040004aa937f30c52087e000ff21a83f12a0f149c317f360c38000, 0x88eb4ec08e05cb1872a04b22c603006d43035870c781fa04898196352e334b60a1e43580004405cb1872a0411e761d669ac1c688851a8000198f81a200019c0f1300001b0223ad3b0238172c61ca812c80616328606b, 0x3b8c341b00038070efa9621c6000199681be00019bfa1a8000110479d87580b9630e54087a8625614316458c060d2dcb5f8078ff21a87069a1f983aaa9901712362e8cd11731a7210a00042884bea1f80012fbf375e42870, 0x65a3e217a5f4bcebe1ae203d291a8e8360000ceb58f80000cc9c0850000cdff06b000088eb4ec08e05cb1872a04b22c60301ea0d8b506256143035885c1e3506f8e369a1c182cc81970d2882018f3179ad1456c4d201e474, 0xc2cee0a680006669c9f8000676847d8000453b0eb0172c60da00c551741caa9d760740e6ce5246d8ebf08e607546f9dae135060d800036aec0fa5503600008a761d602e58c23872a04b201858c06d2a83588520a4eaaf4fd, 0x3396306c2fa9861502b0c488e3100028d0ac15800548338670005769542420083a97d302198545febe81843a18930dfdc0498b65d2399b74d1dcff99c0013193e99b0000ccaf1970000cf1416900005cb1d530453b0eb555, 0x9785358f8902d265ea98223ad006ce3331883507085a6c069219c3bc346704e61e6610f8ffa6425710862000803672bb4aa02e3ec111632d2c7d998c41c3868d20c40000cdd28e10013b5fd0391c35ba15d7695554f303e1, 0x74c694000223ad3b0238172c61ca812c8098689a78a534400019dfe34400019e02188000110172c60d862072a042e8ce0360000ce8519c0000d80bd760743ec1ccaa27f2f0a68c4bac3100057695405cb18fb0740e41b13f, 0x590130180c417469596abb0e0d343f30714a69c6a2524a919a3263034a00019c0634e000110479d87580b9630e54087aab00f224164030175818d2abb4949391a09834a0027887912008a761d602f7e03858369b5ccff8ab, 0x4405cb1872a043105d1d69d811d642c134583426103060410c14eb3383d67e8f848b1028ea050d09312591a47013e4682535e98dee1872d63b5c00ed00124e6e8ed1da0022ec5a4826bc001a204475a7604702e58c39502, 0x1880001b02202e58c3950218875a760475900c0261a22082e8ce1a5a183b6789871a8260d7e0fc3c9f51c54e188000d102202e58c390ba468294c387025e5de57d7330e000110172c61ca810479d8759a6b070fc61c00036, 0x6d861c000171740ea158391f6cb05ea1b29a00019e4a1da0005d57695405c1c8fb0740faeb04b29a0f800033a983100002202e58c390ba1892a8358ed4be2e80002202e58c390baa0411c1b4ec3ac311a5879c1ec146a0a5, 0x1880fa008edb38534c3afc3604fe9203600005c5d0391f64fe5e13f00005cb18229d87585d0fbaed2aaaa83e06c0e46203a856ff61d9a2a6d850d29b00000ce289a50000ccd11a20015329b4f87f4c16608c2344000cbe13, 0x398252761d6abc3c83959c174ebf303b537ca0c7d80002e088b1836398252761d6abc3c83903a85631076bfd87785a9b12d34a68b0a0ba0010ac1b09439808a00cee26837c1f0000447580b96306c2eabb03a1f60e655553, 0xabc3c83903a8572a87dcee05a4d06a616770d144811b14ac173a6051f6002af4aa0453b0eb0172c60d8e60941e41c81d3b8aa9671d7b86cc1845da9bec0e4688dc0e8bea4c8d800ba846c8d80054e46c8d80004405cb1836, 0x294002ea14a27e0001993426800215c037f967cd51092680000b8222c60d8e60949d8758790720740f8acc74cc046c2d05a0013b0eb058add5da55616c380c1dc55468a2415a8540ad1788d80002e088b1836398252761d6, 0x7c2151ccc302d64fc8db90132a4f3414dc0e264000338185340001704458c1b1cc1293b0eb55e1e41c81d42b9dc3501803e955815a5e07cc0fee046488cc9589a4350ac4fca514a0000cca514a001520a514a00012caf2ff, 0x1381808ba0002652f01704458c1b1cc1293b0eb55e1e41c81d42b95585b0e0308753b86a09ec0e2780003313c2780001704458c1b1cc1293b0eb55e1e41c81d03e9543ee5e616c380c1dc05a37d814a534b1750ce1da83, 0xa32278df6600b4439d78bac283902d0000677fc720000663905d00013297b0999704405cb1836398252761d6abc3c83903a07d67215e056979804f02da38d14b53b870c310d14330a8469ee8ba2d64fefd09e0015205d0ba, 0x2e58c1103607c0e42387221d4080b80006c250e60229d87580b963abc3c83903a8560face05a17aea90dd9fc0b8473a09917e32dd79e107c00019909132000110172c60d8e60949d875aaf0f20e40e81f59c13265f09a5e, 0x9d875a08502c1a05c1b0223c21691a06114b4da30e740982403905a00139c390720004181859701a1c80003379a1840009439805c1b0220c2d82905980b40000bd771f00f8238000666d41f0000679d41b0000660bc11000]
private def sub_c_0_5 : List Nat := [0xc0b2a84a1cc9d875a0850202e0d81139375e2428409ece893852d191300b8182f117e0026a605954250e64ec3ad0428101706c0882d39375e2404f0bace8938180a513016800033c982e8000337c0278004d4c0b2a84a1cc, 0x6700c8d800128732761d602e0d8115e206165e5eb5317246b0d11a0000cd2791a001816550943993b0eb410a0405c111061a88d052d360c39d2308900981c839000456890309a720c0020850202e0d81136e3dc3ec004d4, 0x9553c7029be0b52be3cd73c3c7723b85a00135302caa128732761d68214080b8360447b02d0bf1f61cabc0f11448b33a3a3bdc93a5e85a00140a6a41002e0881b578c32250e61d6c1a3508d5984e38701711b7b23c478800, 0x1f0e8c5f8f113d154358854be8ae65e134bcd542d00002e0d8111cc0b4cb5d18f812875a6a39b1b58d9160f11a88d07880065a05c1b022900044d30728345bc6a16247b941b73b1a594dacc0bf0000ce0c872000250e64d4, 0xdc002b98b2672ab81913f001836654d49830ac78a428911252291a0010062244548a3c40022b02e0d811207b5aeb5389a7448ef9ca9b117e0022a86b10a41515e136d8278001d69a90428160d02e0d8111cc12816a7eb2d, 0x4518578cca00b6b4028000671885f8009d875a6a410a058340b8360448ac5122c9956626658c5e22fdcd92165a93b0291ab7aff0a85ee27e1b9229e1294d8037000067924a500049cff19697748510a3d2671651055706e, 0x2e08a8105a17f3520809e9d875b0683600b632cc11aa402a002800060352764d482005c1132d49d8148d5731655fa5eb0e14a4680024e1a93b0eb4d482140b068170445dd212348852f524a6406112a30cca2340000b836, 0x2e0d97a02272ae782496a5c661c000332a654c004d482005c115020b4278b2cec3ad8341b06e1a82fc48005caf638a54615e3662665ad4e2eb43700002e0d81158c9d646b1c0a5b275e0a500002e0d81104caf95e08d000, 0xccda9b500129e734e293544a729cc7f48d0260a561943ac74037fa4b8da800066794d8000a053520805a13c1b8e015302e088b29d606cbd0c3d2f40e1fcd11212d4939520fb34c0d4d1000a2a800d3000067690d1000, 0xaf06880006e901352080170454082d09e2cb8341b58cb305cd158d417e240a558e44682002b9534401400513382688004d482005c115020b4278b2e0d06c1b8a98793440c2c65982e7481159b01a86d4d246a97b8685c86e, 0x2ca75b0683637183e654b79633c5968722de890b11c26dcbd01a1b800054c0286e9a90400b822a041684f165c1a0d86a0e1349868d14cab301865bb609622e6789b837000019c2e3700003c95302e0d811173a40b8f2596a, 0x5c1b0223c34905d0ba0013f47c0b937000019b770dc00019e4e0b40026a410a058340b83604475a7605a13c1ba40005371186654b79633c5968728345bcb123dca0db97a03400a0000286e901352080170454082d09e, 0x57142296164a5f5b5df0fb2c4894b20000679b47d8009a90400b822a0549706ccab312dc5653634e352ee85a2d41b8d261a3713c702cb11742e44c1c144872c7d9ec17400019b373960000b836044e4e92090c379d0ed9c1, 0x1751540788520a4e84f61305ab8d789551740026a41002e08a81005a4a2e8e61532cadccb505a3441845d0009a90400b822a04016928361745ce902f121a591c9890a10ad3258ca1740000b83604548178973456351c166c, 0x9d675cb559720697d5c52c6ed4bddf0fb47a332339d00013520850202e0d81153ccab4f4aab2d49d506aa4f19632be5bd732ef6392f5193ae0030681eb313500b8229541ad96a5f20765c2d655468740004d48214080b836, 0x36a594da800bfa740e80000eab6ce80000662e85d00094f39a71d90a033027702d174f185d000b5a0b425b8a1740026a410a058340b82200b4945d01e235660e82342be16acb80500140a6a41002e08a9291a3a18340f598, 0x37c1620015e220b6888000a0745a8949a097302773fa8067356d4365daff488191800fee0464848495a33c4383c9d8df0009a811c02d6e8573b80b822aed2aa085022e62eb028580aa0c2c611a97a4102a1d0c3c6f8e6079, 0x22400019910220002bb08e954730b284b0f341e604ee7f41d8884a79cd38e72ca522565b25d782d4db55a1d612d67488000aec23a551cc2ca12c3cd079813b9fd07694d3bcb8ca49c740e734f4a2d37a9c512af12691a536, 0x39a00019ad737c0000281706c088b523208e44a75de0bbf7aee99b50000cd6c9120000cf3a82f5b3780650470018340b84700a15489127b316300280006649c9380008e0142acec3ad5da554d4add042810170446d630910, 0x69b2dc97e3a1ea00019d7f3ae0000b8360445aaf19123a000002cd402e0d8115760ab5b82c5fb054612551d69d87248742b34a5a9a89cd1745ce7752169646ca55c32940026a56e0b0694155fbaed8340b836045660df360, 0xb86d365b92fc7478c0001795a0d811113cd85a919047a8358cee80002e0d8eb4ec59044c00017044278b289e000014e814a3398366a01706c088eb4ec3920c2c60f5b2f5f00500d2068d3199d7b7ae1889df84422a071dc3, 0x1727ac000339f67940000502e0d8a5037c1b350111e301e1ac4290546497f09b7339244ecbd7cb1840cf180000a05c1b14a06e6704f221c1b350114ad3ba741b99d69d87271b030b1965ebe00a2078ccaf9d7b7b7e0540e3, 0x7ac029d002e0d8a50373383d656b6f098078f1e0d9a857c8180b4bf430529b06bc6933ee1a37080c000053a005c1b14a06e6707acad6de07a7584cc1b35011597b2657c81b144bf430480793ca6c1c991b3488870d412, 0x4a2b263205c02200019ae71fe0000294a3398366a01706c088e80f53d60443590545297c4981e0983fd295d734e80c688a51360d07a800066d7d018001ea014e81e32946700b83606e08a56b6f03c7ad0191e21b0b5a11eb, 0x12610f1b800144ce713a00005c1b0220f2241c9805b8b2b66a26d2da7a33ec5b9fa9a45d80000a5287a9133398340b8360452a8078110d621482a29274cb4dc2324bf32f09893c34b8cd20ff46983052ddb815334450bb, 0x95a0d81b99c226dbc5db142742948b9a71a86e12932d8ce5212a43617600019ddc37000019bda2740000b80595a0d81b99c226dbf068221201e6e2b934437defc0bb99b52e65e013b760e1abfc87a7a49d1b82d8e61078bb, 0x2e0d8110a2458c5328ba31ea0006a1a7c1a6d408cca96e05c02c5595b3501b02237174d96b869e2892588bb17600273e781760000b8050232b4a50f522678cce03606eb8db7d0c1762b29b13a02200019ad32740000b805, 0xcae4580001700a6d408c5595b836654ccb305281b0221a82ec9d07ab181b2f9bada003098a0bb0000cc3d07a000353069b502332a5b81700b15656d982940d8114ec1582eeec09849d8e8578f522cdbc349cc05cb1c5d800, 0x9992b65b8bba6d7a138bada0045a7630639c2bd8a0a23c6044000178ab2b41b022b8b7572b9e30012c5924f10e47380014a02e088da8118aa0d802e0d995332cc0bb4e2eb6805e8a6d2b564342b195f2ecb0666d714515d5, 0x2389cdae0d9a932acc4cc22ceb53886c1a86e09d0f598245e15b6f07c0ec1f0000660ec1d8000aa05c02cad02389cda8360454018a5c51857dc6a6571274d88b00002e3e01f0bb0006d402e0d02e0d81114a02315665598, 0x6c0881f037338c51b78900f3716fbb93bf01c08b4809632be5bc79ae6944a0269815061395cb07c000028551ea047139b502e0d81108a68626d648410680d6324663b6132a5e0122c0000f0aca6c4e87a8000aa05c02cad, 0xcedf87a0000445dcf136a0166a01706c0882a83e21a1e8aa0afac72bec9c797285fc1f00002389c02e0d9a83d452d983701eaa595f0f400008e2700a05c111b822e4e83d5970f40002a8111773c40b80595b89cdacd4, 0xb3040c0519c22c75e866332fb7e30d0a817238e04b4db8c0280042b9dc3500299cc1b3500b83604475a761c9c6c0c2c616ab2f5f11a069c3040c8b1d722c0027f93b22c0000b82200a0d8e48119a964e7587aadd7ee0f87a, 0x9796f46c3f90140440043a8769c0050000222ec02caa00a00008e2736a0166a01706c08a5683e9d87243d00aadc162fd82a3087345d1a57754860959700a0000b82200a0d81f1c99d875a56811c4f8366a113b1965c1857c, 0x15000019bdf0f40000880502e0d8111c9227632be40d07c0000b805abd2aa56836044154c21d69d8724870113a9444cf03e02200019a8f07c000b50553ac0140b8360455b81559c856ee1a8ab4a382e85fbbc98367ccb9e1, 0x6e016af4aa95a08a758bb81a37d1960f6de31052b146bc242e2bd278ae6efc1db1d10d4f48e30000ced38bb0000f808c0133805c1b03700b57a554ad0445a9b78c40f43d67c40762894ae28a8bae3450184117400019c1b, 0x21a551ca5341c60000b805abd2aa56836044ba51904722558ef05dfbec69c6a0a91740000881700b57a554ad06c08a008373380f85d0e31eadbc902e946411c89090ac7782efbe634e3505483e0002e81f0118026700b836, 0x9552b41b0221ea3a048079b8ae6c4a5e8240350510e8000016af5770223d41f0179552b41b0221c67304a500b98b1da0d1c05c0f069808008fe53899732069c1da5408f964548e8000016af57707c05e554ad06c0885d314, 0x95405c1b0221d038ce6094a0173163b41a380b9840e3000016af57702e0d8110e89d68c88703e9552b471b141881f0529b8cfadf4b597543a38c0003e02e016af4aa95a0d811090b8a251e296ccfa43800005abd5dc08817, 0x7c05e554adcfa55dbed732f06663d0e800034c7196a00b57abb83e02f2aa568226292aec98960f8df8ab87c00038cb5005abd5dc1f01195405c1b022398252805cc58f715a0d1c05c34d8427107634c00005abd5dc1f011, 0x1203a215a1b17f9f4abb7d8f35ccb59996611e93e87c000016af4aa02e0d8115770f97143c8901a638cb503e0232b4bee1a1723a05f8c2144dbdc98c41eb3e193c0abb62a0892801d000019c1e224000698e32d4016af577, 0x9064bc68a030822fc0051564438c0007c00b57a5507917e288699b017e00019e6a1a600019e0817e00002d5e02e0d8115770220f83e1c9226ee01857c2fafe602e1abc82e43e00000b57abb83e02f2aa568221c65a86987c, 0xa111846d2d00c38525e8e80005a8eb07c00a05c1b022b1965ebe3f980a036f20c4c285bdc422370cebca98d10005a8eb005abd2a80b8360452b489d8cb2e0c2be5d97f301406de41882e70d1a417e38c31a50b8719963e53, 0x22e0000b8220f95b85fc10a04016af4aaa405a8eb03697aebf0a1979798d9d1921b5a02078e7cd071213e66772045c000170441f20850200b57a55520a6c1861d16505c45800410a053b0eb07c00b57a5501706c088a9969, 0x2762070f4771c00026d4959b9376499ae1025618ab201ec381858810007713e1708c17609d800adc2fe085022d41f002d5e95405c1b0221a23fc742e3a4045a5eb8622f850cbcbc3998d890dad0103c73e6838909f333b90, 0xf904281005abd2aa90030c33816761d632e34e5e6747f22513843b4e31be1e5bd2a09149f9702762070f4771ec0000b8220f904281005abd2aa90030c33816761d63981e44f197978fe53843b4e31be1e5bd2a09149f970, 0x6c088a9969a10bc46d6741a645c00005abd5b85fe059d875a5501706c0888b830bdc380a9969a10bc46d6741a63800007cadc5a88b8301ff7b802d5e17f816085029d92a80b836044b8c700f6c547041e0e00003800b822, 0x17f0428155e9540c0b5605bdc45d71d209d85412293f4f866620b204c05005944b29492c5b47016c0026d0b616c0024f838676528002a33ea500000d764235c0007c00b57a550170445968c82e276002761d600b57a55017, 0x3493b0eb03632e34e5e0f61af9d05ebf934e2513822486c3005b5bd1e24fd3e667332c823a0b459d100202654cc5022594a2ae3000049845a55c000450a4fe0a5000544840a00000676d49f80000afe53843602e0883e56e, 0x97a2608b0e85c6178000171c06930d0b900b57ab70bfc0b0428116a3ac1f01b030bdc45d7193b32e34e5e0f61802f4d39cc4487085b2f430e17a979a60bc0000b8220f95b85fc10a04016af4aa0605ab02dee22eb8e900e0, 0x8a149f88c0000016af4aa02e0d8112f473c1fc20c8017e0020800502e089fe09822c2dabf3f980b7905b00000b57a5501706cbc45b07916c00052a3494f3996164b5302d80056e0f805c1116a17f040701a4c342e42f0d1, 0xbc726aa5028215e0625f0c282d8180bf0fc302f50d122469b280504765886b9c014abc46a13b20c178005451ae35c004e058a35c005132b63440007c00a05c1141380a8bd340c01a25c860000a2a344688000a4e2c68800, 0x6a340802bb82d53b03e55e95408a90461a421e45b0000bd0ae761d60f8016af4aa02e0d8111c9a05042bc0c4be1850d29be9dc2f48ddc38c35f83f07e0000ce01c00ce5014d55e40fc002761d60f8016af4aa02e0d81156e, 0x40000285e0fcee05b0112260440005e00a1f9dc16a3ac1f2af01706c08a81410c0ad445b12722eb8e8e0bfc55850cb9213b27305b0000f8016af01706c088d29be6c12f5c31979790edfca7017e0002f07e02e0d8eb410, 0xc023117885e0965a949b967f20f02f0000f804400d1102e2e70d1a41fe0fb0a4013ac0141b0225e212e8660c80e37d2905c150b98b785e0000fa814010f8730a9e0f1c20080003e00a00800e140020001980100200019802, 0x441f5028033b0eb07c00b57a5501704468a308e80000cf378e00000ccd40bf0000cc018b60000441f401c2817ac60bb80e37e08a520fc969364290bc00019c140fc000088170022e70d1a40040fb0a51180275802836, 0xb57a5501706c0886a0bd23618ee1af1704b8e56d08a050431516417e0000887c00b57a5501706c0881f50270217a92e0f0f4178000339d41780007c00b57a5501706c08808c0107d4082f0b67022fce50e01d183c6a011, 0xabd2a85fa2b02e0d81160f726240088559dd0ac650370f8776569a729a2609d252bb076ef10f59d719d190fc4a85221b0e80000442a87c00b57a5501706c08a81410be949690173c54bc44850856992c650ca0000442a87c, 0x2b319ca254e4a8f045a436120cd4a40b400005c02d5e9552b40883604583275a326dedf4620a52d65118a3c11203d8000110aa05c1b0bfc1e8ae7742b1940dc02d5e9552b52f8227262407460c9d68c98a36f14a3a000005, 0x6857c2ef8470000442a87c00b57a5501706c0882f0bfc1e8ae7725f856328ee837cfa3a07b14d1304eaec1db1685a91939b9d62407a8ba0bc00307a2b4be0442a81706c0dc02d5ecfa3d8d3a529552b67742b6dedf47a96b, 0x8f2b4088550f80d8115d84e0b209d3f9704b8c1e4bc0bc3686e05e0000cf1905e0000443e01704540a0852508e0000885500b57a5501706c1785b0bf1d08ae084ad06e11db78c481576c541125000dc0001706c088b5047, 0x445a9c15e0684328004010f8016af4aa02e0d81150282011c30916c5549048508c962fc000378020442a87c00b57a5501718811e5685e7f82d149ae30c60b9b9b6fcfa65f3e1420bc001fcc05bc82d00001700b57a550c4, 0xa276ec830000bc0dc088550f8016af4aa02eff04c0bf95a328742e30c63f0000110aa1f002d5e95405c1b02295a329718e805c3d452c3b6297e2e28e8001004088550f8016af2e305cdcdb7e7d32e34f413e61d00000b836, 0xb6b997a0d11a2000088550f805c02d5e9552b4652e31f81781b83621a76ef440587616ee42e68ce35c68ac91d23b32cc86c344486b0d6000a506b0d600139c760ec0000442a87c00a05c1b063b8641971af129ae0889800, 0x15f705cd9cc2240000b805abd2aa568fc0221543e0360443297183c1ac3464041380a9a20b8d706a3b04509b6864bee2b41ca23580001100b57a55017044294578ec0000442a87c02e0d9732f45d035c000110aa1f00b836, 0x1f80146b14d3b60442a93a02f57a554ad06e1f01b0225c60f068c8082635d3441706a4488b08a3817cdcd912000016af4aa02e0d81139e68684897ba16824588b000a2671c8b0000221f002d5e95405c1b022a5e26dbb5f3, 0x1214201e64b180000088550f80140b8360445342d1db2d4344832e32a6344000fc0bc0de008110aa016af4aa02e0d8114ad22646c6b1a729a76c8916a5d28ca75d631ea45854dc57ccc0ce64bc0783686b000066d748b000, 0x19405c02d5e9552b45e8110aa0d8110f514a35a800c262836800401804c206b00006f0043e005abd2a80b83604540a080470c38aa92090a1192c9d8d10003f01bc010f8016af4aa02e0d8110d6a05040238c01a218715524, 0x17b00408855abd2a80b836044732802f105c020cba54b1f9641d8a92d42a4000c00bc0dc088550f8016af4aa02e0d8110d195a3a0652e31b4418e6500010358cbe0c194002008110f8016af3736df9f4cb8d3d04f9883000, 0x17b004088550f957a5501706c08a568a91eb3ae1da324a83ff2cc6734835c66281069868f746819ac601db14ad20ec0001700b57a554ad0221543e0a9174b8c830a900004402d5e95405c1b0222d44585d5c5174000d3805, 0xa05c1b02216c381c083b0000442a805abd2a80b8360440de0085e1f83005ebf93b6328d283ba0504302847be8168b509e398251788a92778aa84037000014cb8d38779d0560a90014080887c13c72c4f00034e015fc9db, 0xf80140b82282011c8d01e7f30144f22345646c549a67e14bc2f000067768548000f8016af4aa02e0d811165c554b1040fb77c8ec6646713c002810370f801600c1008e4686201e7f25361d861c2697a8c85e0014081b87c, 0x1d8d7b28b3405cb1c5480000a3101b83b3a005eaf4aa95a0442a87c06c089b9954398251a0ac7b8a0f0176377f82780003b06e0442a80502e0d8111cc128b1da082e078ff1fcd7d0bc0000283b08e1786203b00017a81037, 0x144794669796609d8350008030d21e2454d90ce3f26a19a002a01d119400019c241800027f93716c0014686a0d400019be315800002d5e0760f84f67d1880dce80179552b4088559e20d81157cafc9c08717f7f82623ccaf, 0x6e0ece8017abd2aa568110aa0d81136f338288a5b141580005480506e2d0d540e80a535fcd5e0760f84f67d1887400bcaa95a0442a87c06c088318ac4bd70d282c782e2506e06a4b02d9be99c180b28b594b194c5329890, 0x1201e4510c27263da1e40ab902880000506f5f4a683b3a0046af4aa02e0d81110dbdc2957594b13c0001d83e06e0442a805abd2a80b8360442785494d169760d540e0d42b0e6094a0173079308bd01a80006a236278028c4, 0x9552b40885506c08b3e86a1695f02635e296dbcce06a0002882f06a06e0ece801700b57a554ad0221543e57d354279fcb144bd0f0611e50d400002d5e0760fb3e85e0d40dce80179552b40883604446dfe57d3545344f314, 0xabd2a80b8360440eca9cada11851e29d9af984dfc83b0000dc0887c00a05c113732d47402d6147059546219252611c70c0d8029c4d683b0000443e005abd2a80b8370772b4e805e0d4dcc1b8000bc0dc1d9d007c05c02d5e, 0x3381780001700b57a5503ba052b4089d007d9f5be9592d60d8113141201e6e285e0d45e4ccd731a02c82f00007c0442a80502e0d811197126e4dcb8c41ea510350000220140b836044764cbdc81270286205e0000dc08805, 0xb57a554f102e0d81110d5ba2e70d1a41fe2947656395f64e3cb942fe178000110aa016af4aa02e0d81103ba052b41f1d0cfa17abe04c6bcdbca599c0760001dd023a00442a805abd2a80b8360445342f10d14a32ca5b06, 0x6c0882f0ba4643d67585e0000f80b805abd2aa5683b0221543e4f106c08971b73cfadf4b59590bcc5048079b8a34db7b9372e3107a89fb64510844798667651ccaf3281c19808a5ccd0eed8411501780003e06e0442a87c, 0xa058500137357054cb4d085a07660080132e6252f8b90dd8330d4074a4604352e6068004000330d41a8005d26f41a8000370bd8528103b0221540281706c088b505a78b955c10c4324a4c238027f2bc41e0020000442a817, 0x2e0d8110110aa0df0a3a300a0ee0084718839300c0a17f720ed83b000004e601706c0880885506f851d1d020f8016af4aacd94b00152f076bd81d800a8c60c1d8000666dc0100006e0442a87c00b57a5501706c0881d85e, 0xb5955c15e018864949d5473611e06bf98029c41e1ad36000800037c29408008110f8016af4aa02e0d81103b0bd0069e52caf800a0296f004000009cc02e0d8110110aa0df0a3a3a0401608047234312e440a0bc000009cc, 0xccd600200005c1103600b57a550110aa004e60940052b41f500b98d056382e079471840047f20207a997c18640d3a54cb22bcf620767ef6e3b16a3dcdc8008000027301b8110aa1f002d5e95405c1b022a058500116a, 0x80036138ccb98703a0464899d71dac4d363e9aa694d1829092b999d2c405ea7b1165650e961f16f205c005285152aaa09ff02e389bb1ec3f4dcde850802e0025f4aaaab862961f136ede4a18170013dc508110000cdd9005, 0xb080c82ac77c944016705a000c7c48523a125c6a9ba68471e6b9a45aeb1e82a8000033bc23800002fac1f000a08fb01d800002a281b8000035dace00200a04542d11057900a081706c00277c6d9a9006554be8573b9fd168, 0xabc3c0e44f1240af275d670b571c2f04c0d4645fdc340aa8044e3d00b4002b01960d4002af4f163e24284d236e74a2a84ed9df030c8c0e8681550089c7a0178004ebacf3c58f890a1348cb8d539db0ced96002d67fdb809c, 0x9db54ea8509a46c7cb88900b58342f06e0e14909007c5793aecc567b8eb202626dc005b4f309cae7538ffa01ad6168005172161f0004f71481c0000290dc1b8004f56ea1b8004f640c1780031f12142691b73a5154276cef, 0xabd83456000a092cc54800a2e29052800aeeba85200000342e9405a6e624c4f8a20000cc4f09f00038a534e3a0745a8949a39814da0ac722a0f2d689413c0028c02e05a0200222cb244da1bc384e225000526c8224c00528, 0x16caf0560001c4242842a8b5a0f04a0b600058e78d3096350459000ab438848508b5a0f0578940a62bc005171282500050f1c529a71d03a2d44a4d32c9791f1b7c0c2282bc004ef9e0294482a80796b4b1c7f264782980a9, 0x158d65e28e239814da0d29a60e59ded5e4438345c9ec7914bee48146e4aa824aa81741c0560009e4b445d000a362e45c8009956625ba719633c60cbe92c42e4004ef9e0294482a8b5a0f0560afc1b2decc0b2ad62a595853, 0xa2d44a4d4ef2f829065a7119b1786580094d38e77991354dbd6a23419a0031750d9de91622c408685d931a4c322df63910f1960028b8ca194001f2c386ca3280055e9fa93903c808342fc610009ec8645f8009df3c052963, 0x9e0294b18acac8329acbc539814dcb52915800277cf014a2b2b2163121421545ad0780b59632b96e2ca7ed6b184329273c819638a3e36fbb96206500049d3be780a52c6d6c658cd80c32c00526a3640866800c5d29a71d03, 0x1202d9828b60013be78163159155ff13819697de2c560ca2b00051b3e432c004ef9e0294b18aca9e780710b678a73029b41a534c1ded5e4438346548017306a960bf7902b0001ec79026c65000120cac29d2916c2d8004ef, 0x1410550aa000a98550aa001410690d200020edcc79106002a2083106002820831060028ab251ae00285dc56282784f0009f53be780a52c6a2982dec5521e6b8530b2f064b155e6a634706dc757966069800a36fa468800, 0x2c6294b54fa1a627a9855ec1b6615e4fd49c14c5ca71ad47b15409b65c0b86bd6d6e42b6054181b49b1e5c223e026c004f6426368004f715a2b4002a715a2b40060d9953e8b53eb1c77021897648235e238831a42ab340d7, 0x1c0fea030ef03e7f068d7c2c50e045569310aa8900d71360027d32b0f3836cc2bc9945a9f58b94e222ab4b2e202aa81a8d77bcdbeb68dab810c50d3e476a27070000a2aca46d0000e02e9fe84952b68e1c05d1ae00277cf0, 0x1375906bb2b7781e6e388fa535655e01fb2f0e21a4cb48b33f0e88f0013eac7d9703f5c847e20b649b71745eb8023c0002da58aa19756aa6f064b10d700058e77cf014a5aa7d0d313d4c2af4fd49d8345b598994af04db2b, 0x7fa9051644788c09c70800c1b329f5cef1c70d520c4404f8ba219881c00027d4ef9e0294b1b05bd8aa6b8530b2f064b155e1a226f06abc65d6629b8d300146cda09b0013be780a51593e85b16a2c634c4f530abd3f6b5e0d, 0x1d000306853ad42e470800c1b6615e4ca550cac170534e2382e057a1c30c5208e388f181228e00013814faa554c1103aa9d544a9e4c05208aa20ba286244a58b09235167915029c4f885d1bbf41c600306cca49d702bd431, 0x9f42d8b54efb313295e0e01c2369fd0ef03e3a2be070870dbcc40da0013eb06d98578386650b62d4fac5ca71ad2cb880aaa06a3a0383bc6df5b46d5c08629050d3e43f51e63b8271b4001270ba7faa56bd431870906dec35, 0x13d4c2af4fdad69386d5641aeef195879b8e3a07652903f772cbd7a01c038004f201c0380060d9f4f96cb81f4e23b265ccd99f87476000c5d17ae057a8629b62fbe4aea271cb8ec00038122db2a9c3a0005443723800060d, 0x9df6a6afc7c1b8e7c539bfbb829c0052378b29a71d03a2d44a4d0a49493d286b42a606fd9548083258a0d219368f20520008aaff89c25f0cb15856000a4623dff08f00149a8d8f711e000564fa2d53be780a52c62d8478d3, 0x1c34e918d71b4dbc510000663686d0009f4af2cc60d65f56abe2a91b4000199c81ae00277cf011e58de28ac12034d958d300153cb1b509df3c047bc5120290539d33912465dcb7ad62c8698001c529840509a4738e73503, 0x1d800000d533ad43d0fac863e35ebe04c0c430c000011451504587b186368510003ac58e87c7f9df3c0528641b4368004fda615de534e3a0745a8949a9de75a87c7f5905f2cbd7c061630233fc09cdee1c0da000006858a2, 0x1d8e58cbcbc17a021b99881ea3dde83a61383ec00201893116ba8f700008da60f5000e5a5e4ed0a60b9fe0080150d6c50d89850ad230f5b683dad9c48b640200018f1ec3d80029f3bc3d8003a6cd07fed94791ea000198af, 0x80dc2c2477a94b382640c81c644830000023f1878ff204000199491fe002930fc1f800271ce69493d27c96aa0745a8949aa315ee93b1c5620c07e00008e0dc00b2d954886ce03b14458ea98c3a5016988ac7a9ed2eacdc0, 0x9c740e8b51293526e524f4947005f53a63ff5cc205742171ea5e2017f30026040226d67edec3a21225c4b8009c0b7085800a2abf48400095542691b73a50c7c48171aa798278ced9de155e7ba67983c0e416b8f35cc905b2, 0x2cb655221b380ec7da85a603f08131121353e95d3a6a0422e03fc81242c7d8005467bc8580007c00655530aa63f330311a9e41884559b804cde639674c426b996ba94461c81090000cc4b9090014984b8970005784055e, 0x7f4cbc52d7025f5a63e52965caa8e98a30e10e2188062ed6f5be89c3f40c48747904e0180056021c438000755fc438004a69c740e4dc9114628c000019554a02d45921600000b2d954a16980fc8b240a84d236e64240003e, 0x9969148790f0015f2cb8de7cb3415e4cf21e002790de1bc002cbd7c7cb16c268de0014986f0d1000cbe77cf011ecacb1bfe7f5286984fd49c01a0c9628343444da34630ff4188060013dc5f0310013be7808f656ff83cd09, 0x2c73be7808f78aed868b6f09824aa7d882241949c0a414e24800029224448004f56fe4480032b65e2404924e954ffc490009ec248490009ee248490009df3c047cfaaf965d95b2f9a9834033b61a2dbd5e598b8efee1c434, 0x9e023c5289255207e948068aaff8518d16de018004ef9e0294490d39f4aa40fd2911ecae848dc76c72051870c1b6608927152a018030009df3c04796321ef15a80927fc24195d5da9e0f05240014f2de48cbb1655ac49000, 0x9dd0ac454801d4292032522c422800526148290004a49c73d26f5039366da73115468c1dbfd691782fa428a400023d958927783703cd091155c097d698f956aacb4365d69c7426d8f25b4fd08a0002b04809200034e7d4ef, 0x13c8b70b200000596caa4436701d8fb212228eb50f186b20b1d7c8a829c0000195442c0300e114002848069df3c0478d39f4cac529631463715e08a7f5286948a4a615c053c1900c002930eb14e0006e08f65771e84d2f, 0x2260001990b21e002b01ab2160022f435b649162c08288b126ba8fb000006e32c95547884308490a3ac0054410c2180050410c218000018cc9485f0c31997246880008a149fb8cc0000cd5f0c30000cc590be0002c8660b2, 0x4420ed0fad80f3162e52b00c747078a451f69f22491a0000062a16365b2a8eb50faa967164030b188841dd6c0d21895850c0c78f05ec021a23ad0f9c48b03ec87b4d1ee44d291166c4589cd20722e0029311d22c0027f947, 0x9846954ac8a9e48000033ab44680000165a29f3ecfe954886ce03b3ad43d6458c0615f026454aa858c8bc338756c88d5231ae474312b0b7b4760124522e0028bb7b23a000009d6b3943d64030b190ea19c542c6cb655554, 0x2fe18a3cc33551629831ff786bde2413fb5c1a68413f0000062c5bdb1e4fc000019543644f13b000005642a9a9e4e800001a3f5909b8000032aa7d57c5523644f1360000cc4f09e000aa163879266000008d71b848400001]
private def sub_c_0_6 : List Nat := [0x2864e89dcfab145fe199430015f03617f86650c0000107767196caa14f3f9109172404849993faf95f4bf9408665083613f0000badebe5284002d7069a1050000001442cb65511707767053cfe2404873e93ab804ee7d54f, 0xb64101b8accb0952a3b9170000067f530204c46a7d289553c5e64afcc245c0000165b2a910d9c07629e7f67d22e4809093326c5fc9b93f28665e5e1472a16f45380000300878d108791228d575ccef0ca38000033face03b, 0x9f553c9f8a22c754c2d2c76963b294b9627e00000b2d954a169813f7404189f80007c006a9908a52189cb2a81d84fc0000144229ca6bf965b2aace03b1ae1865e2a82662403ccfe50b4c330102a50c46a7ba62d645e3cd73, 0x29afe6554f1b380ec9983c0b650ca454f29452d8b8d0b6e39a3cb622ff4a4a9800a2e398730000036701d88372ed1ad947995e338a2aaa2960000096b134c5ca5000002d2dcb529290000e65072d850c0000129acb65532f, 0xb6e38e3cc7a48a56c005262b0564004a49c73d27316a9f2ac6cbd7c81c560001cca0e1e58a1570000063c090a1058d9a30562827caa000002cb73ea2114efe655153a1348c6e16c1881948915300000596e7d9fc88453c05, 0x874119428632664fc0051708c1180000122e8845394d65b2aace03b27f3fb3e9539f4528aa1572b7426918dc2c2f046214422e00019ca22c200000a2114efe60283bb38cb6551330b618e7d1542953c5a094b2c6c5c68159, 0x2c89c2189692ec869dab70138584003ed6b62c88e4642d2002792d42c8000702456a553a229182c20027f1092120000083e44229ca6b2d9556701d9173ad43cc713f0604e954cfe50b4c27d0ff21045c000017f2cb6550b4, 0x4e10e218a6d2ece30c8bfa80c4592939a2c4700b08009d73be780a52c743dad9d68fe5a5f691680c5b922c5e0609c0b21690011021a24b4c6318bd48e62c094b70009df3c0529630f74c27ed5e3ad43e3fe2e49c5862f030, 0xa1e1ee98359184d6e7ed5e3ad1fc482a8b5a0f3171e049ca28b098eb1501aee353870459380cc7350d4e21610013be780a52c743c3dd306b2309ad89055075a3fdadabd834f003c1520b6b24fdc5d551271612d23ec18164, 0xc1a75a87c7f5145867d0fa60b632cb879b30139a99610014982704e00145c7d0fa0013be780a52c61ee9855e9fa93b069d6a1f1fdac9e0aa8241545ad0798b85482d2c2af2c44ebbb8590b703048b178b08009df3c052963, 0xb2f19ce1886a938015516b0e2dc24367dcb8218005172604c00003314628c00001a1f670eb03b44245c84ac806029ca698e65b2aae63f92c35910f933a0f54c1e0630d39f4621446e0f04b59690013be780a52c61ee9855e, 0x20eece32d44245c848861152aae60a780a535fc8a3a12370981539f4290538000022918a0a4000006ce11765b2a81da2121373053c0529afe4eb50f31cb201816916828e8491d26022c34c3569a58c62095288036e4065, 0x683430b18f556229c9b84c11437b3e982abc6ab0690314e000a53d01bc00000d0caf90e6cbc381154403195f14f17c718a70000cc6f0a70000cd5e08a000006ce03b65a886551172122184567d14f590a9cfa2b655c43000, 0xaa7621cb0a70000a4538290013d5bc0a70000045231100c038520000033fae60a71474246e33411571c6f04c212fe4a6c0526029052000c1a1308f1032120000093a03f4a46f00006607c0f80006e0067f154b9855eb2133, 0x2c69b48496c6e0196e516b8630e28e8e6354669a458352495e3bc0948245c000010999f4c10f8354378819090000cc270de0000cc538a7001530b240a0997205380000229e84d2300cdcc03000002292a7cfaac803814d51, 0x588450004a69df38eafe411016a681915a2d26dcfd1214d3b64d4c72290345300094c4563e3c02cd42c8f45222a0014eaa22ce4780000108f6701d88600d3fae60a4a9f3e851d091b822ac43fd37102a948a7274d0b0684c, 0x14c003104cd99f874f4245a3a47800001114f02b93e59f565c0f9170000cc560ac0000044359c0762927d54f00d3fae6117ac84dc9988a14d622861637fa6e08a52909829da5d54c1b160849032d86a832d83862298004f5, 0x880270190f3b08b38185970d06bda42631344789b8891120003aac626e002b011e23c0003ab0423c00000886b380ec534aa0d62145655e1f097c65a2bc1b32c8be2099b33c8f61d48b4744e54e5f6cae7d55c78b620b1829, 0xd621482d5e9fa3e0fb0254be9784498eb1869ca22a94a90d0640c58309192cc412a6920ad80093e0e1a0153001368628c50000cc7794400000442caaabd8366586b45632d2f8f89fa0400950f3ad88266ccf20787522d1d, 0xce5a16f0000067f03b1968ac31310a7c5e2af4fd71891936c5e4e05a40000106f43ceb18eb18228d38d42884e954a524be8aec7cfe9f458aa99c02c24bd69166692108b3800046d5cb300000343ece03b95403c09812, 0x9dd0ad229692d200000d0f3ad3eaaa5889fd3aece03b1a85bc3117205ac429f1638ff57a7e96e48c914bc45e7189c1369730000ceae9720000067f59c077441fdc342d25bc3158f39954e9f178abd3f5c62464db17938170, 0x3ad38cfc84d7f4e58888190000cc0a81500143d950c202a0660c9623ec82c4dbcb02a0000083bb382984315b2cf3ae879d6274aa4b24fe9f5622aa1702e73b865a2b8561898853e9fa5a62024c496318bd48d62c094b4800, 0x27583150faa96701dcfea7cc42af4fd2c65840a8c223b8b87d8c20013b43201972c30954964b1030800030098308701118bc3080029f3744440004dc40476a743548c3080062e8631790d245a9c1340051ba4c0640c800, 0x3ad3eaaa111b10131fe9b88157208226d48b4744e1e8a9cbeea996e2dc000008a6a1e7584315baa93ba15a2b1965a41803bb3859ca0062184d08b1ab00c78f0688eb43f1607d9c41eed348791322ceedb139a90081c88800, 0xc1a9b48210348b65e8e8721387a2a75532e000000d0f2c65862a170a604c4978720e400293131262002931702e0002524e39e9399adb0713a5c00000118829dfe8a70000067742b45632c531690600eece0862b659e75d0f, 0xa948c9190000045e8a7280188319722e6002cbd7ca20fee1a1038bd835230b42dc000008a62d20c01dd9c10c56cb3cee8565b8b8111b2f5f28843420717b06a46168444000019dd0ad158cb0600eece15b2cf43c260a7, 0x8b12c5cb34b25e81c759751985d0002d65542b4ba8000022185315b2d20c2ce03b2225bcb396e280758311720c60b687973aa8309a117488a7990d399a3a270ba00000291500c798bcda472d4a71910c8c9740014988c919, 0x2df0c6c1c584af024bb24509a3a04e5cca3a134000011a90ac7c4c398a66e1f1f44c68b8babe737b730bb000046ab4ba8000020eece08614c75a8795b2d20c08896f2ce5b8b9d54280188b902d0c78f25b9741f101278d3e, 0x10c56cb3d0f3ac5a4181111a85bcb75542e7834ba04c46841081bfd8141352f0654a2ff2c1c80ae63a07c176398becbc53e69ad08979453fed882680031e714bc0001a891620263499134740000020eece167c1a40d36904, 0x2d200000d7d2725909c800a4c4e49c80008aa9952aa79c0a7d4849708848d459e493d26a54922538a6d0a2706c70e89c93900000445598c1a39053111000006948a714c00000d9c076136e3d0c4be5c8268000020eece0a6, 0x62e342db8e38f31e92294a0000041dd9c2e435026c5510d3ae19d988756cb06d5e17b2f053169a1f70083b2f2433f8bfe7d276ee0d5245b665a4004bcb3183675c552730142d96906041c90b052d200000ad25524c27d2d8, 0x23710e232412e6000008d4077670b95bdb5a5a53888a31c1362ad5e17a4865e14a2973e883bc02e7650a58009796bcb9800002c16e0140af84d958d3029600000cbc09b156af4f12420ee02c6b81c16c8395765f9f4a514b, 0xa314c843086000131792f2002b03ab2f2002b03002f0000199742ec002b02f22e8000008d4c1b6613898e99446cb982788f111209730000046a04db380ecb95bdb5a46cb498e1149c4a5e0d9945cc13c47888904a5800, 0x9fd57a981780e0302e43969f55f15897900102a0c26c4b23006000000275aa7b112f0000008d4c1b32acc18e1149c4b9dbd2ec10e1f8271c110cbc10e08010c000262f05e0005607525e0000011a8988de44a2f05e421843, 0xb915f4a58000032f2ce03b9f45655883faf85290f864302000198640c80001997d2fa0001317d2fa002b039c2fa0000083b9fd4c33017872ced6945b231d0ccbd000002350530bdabc1e448176a605e5728baa125e400001, 0x11c0084d995834a59888aa0eece5ca10d6f65e0692f2e5a7d2b107f5f41814a29400000d4faf4ac5fec0aafb720bc8000021362a886b380ec6a14b1201e421d5e17a298bcdbd97846cbd17d2c6604a0062af4ff605114, 0x62a86907f5f41846b7f30c5b7907c1a868c2319172e32b49ec6360e0ca83800127c1c33e070000198b9172000198533080002380129662026c5510d6701d94a560605729335c61c06e06906060c000014bc4745d181, 0xd4fe6189e6786e984e187000006a7cfab64029382710103e122db3cd0270350000661a81f80008e004a598809b1541dd9cb940e158cfaa9ee581c00000211cc194b3101362a83bb397281c5bd266370eb58c72d0debe038, 0x30e624bf9786961a81c000002542d903b2fec44b89840d4fe6189e6786e984e06a000006cbd283d16cd22c2b13367cc480008e0042694b0708b0c1d9c10c62172dbd2a16ca2a83bb94ed9a0a1f7fa4e958cfaa9e5fc1f971, 0x31058cb89321445844f5349f42880000108e52cc404d8ab6701d8382c7400b89836820e00003330660c00517b6060c000012c6ed9b7c541b45c40004700252cc404d8aa21ace03bb9460c1c22c76cb95fea1f6836f4a85b2, 0x3065b2de89c2a16c922e681440002380109b1541dd9c10c4441c07939852cc455e14554ee52b06336f67d187cfa5b0c70a20000041dd9c10c13488c338745fc1850f27461c0004700357826c55077670431110701e4e614b, 0x8a80fcb1d8c060ac21d5bd312000238013986222ab6f2ae8b1db54f26660cc3dbd9785b0b1950aa67a0c480006791cc380000211c1dd9c10c1348883839852cc44551458366559831c9c46c36f2af67d163b69f553e15933, 0x24462a989a50039db0dc31200000cfaa1eaa6c6030af8118511890013c8510a200140e4db05b0b0de1d0634bcb445100008e004a59880776704304d2231541c0791446267d157632368b083800011c00c550f2620c49d6, 0x211e879d62c260da2d53294000238010776704304d2960e27f1893104462a99030603aa9b732f00a5a2b964582eade94a2a01aad90e0a7464cc91ec32920241c855001a8004a03f66500051b3da6480000176c370c8000, 0xa3a52c000019830ae2ad23a133fa9f31fabc1cb06cca1521a80004706e0041dd9c10c13488c552966201c4fe3121a8eb50f29548ddb062a7cc7eaf1630e58340ad9872c63ac51a73064c4b335b38150c1c0000676a8c1800, 0x1ae475840090d265460139b90300004bead72a84803caba6540000107c0e2ce03b9830aca5cfa1b41915898906052c005156386240000107130615bb609b15691d09a1e7581dd9c10c4443106a2745c6c631f8676c8f4245, 0x4c26040051d1399f6a755332c000009335502e8700790e1538c08000c6604a5800003154b0d0f1a863acc60d17a4e5840633024e400001b318345e9952b2b609c80000343c1c03bb38218269118ab424a58d431d663068bd, 0x1e35d53e270cce208bf80054c880cc8000029c4a21440000041b83809b1544359c07675a878c02c24e4c098eb185109d3539fd54c6000000330615c55b380ee19d986116c922e0d8815792594b86f12cc082e32c8b1fec4f, 0x9830acbf99a266aa05d1bc4961c0ba97f00130615d1087e6652599ab1e5d4ce19a001510e799c0008b25e3fd8a10e226261334000008389830ac6003bb38218269118aa73283879aa655db7aa89f5629164bc2feff624438, 0xb38218269118aa5128843f3325fdfda4b334678d14bc22e5d4e617500163cba99c2ea002931a234400276890078164d100017aeb706ccc33c000009722662e83c9bc0e05d4cd0000021341c03bb385128843f33221888c55, 0x1a9660cf271012000008c00700eece08609a4462a8092c603a7f133a177149909e13f3e9b7d349795787c0a9c1a024000010700eece08609a4462a975b30607068bd296c2004c3a32a564cb9792d2188048000023001c03b, 0xf61ec00001147590530000020266a42c9550041107602342ee603810c485b784b32e2e84f8000033521607604475a8784d8a8b22be0860000cee684d000298720380000041dd9c10c1362a911070300049211b8643069d3, 0x20166a0bd7f21ec2b88a18848208a850ae00000c019a82f465c027f229a164aa6def96841447802ee1c85726d4c02b800003352164aa80275a8787b1fd3f879133274302c64070f600000a52386170878c0000004b1d30, 0x17701e068df8f8480c81712744c81857c0d21895805c1d6344348009d7264aab6f26400000d231155c8909d6b180fc3d800003004534d48592aa36857997600451441c9732b93e51a81ec2b800003352164fea603f872000, 0x120f968625f2e405c000473225105d80900000404cd485801434d110040af2001150a5040b80200000404c0113e15ee3d0c4be5c834800003352164aa0af426918699fd4c2e73730ae00000cd48592a82bd23a130045307b, 0xf600000cd48592a802c010045a81b0a60121a67f285a60392a983846b5458f817ac21a40000106c00804c0114d352164aa00a388b55cc274b040b9d6c8022ee858caa858e038df1bcac06058f0d200000cd48592aa00bc0, 0xa5f7240a2b260e12420842a9f68ed60a813e27c0051b79c27c00001a4635de00860000062a86b159570348000020087116a06d0066a42c9541a411076022219195cc07158c3da07780d646b838000005ad91f7884708b0a8, 0xb28302d70c00000041b838076008b5086c8458c1b1331c4f02b22d8288302b1caf2ab1e70c555b647a122db31c80009d4bc7f35f4cbbfd17a27c601a70fc2a1364185008ec660c0000005123c41986c46683559230000001, 0x8e007068380760087116a06c730c208fb98d1563da63233126554f05d65182973b06ff21a8e1b3f110f4c2bb64916d98e10000cc708e10000cc4788f000004238380760087116a06c21b211332c6390e618405d698c8d63, 0x24cddb1722ec1e4720000020e01d8022d40da788c0c1a385e00a69956626614475a392de93376c5c8bb079180000238010700ec1b0a6c1b660a24ca998eb40116a2e6ed916188c84540b1db20dd9f5e19e63ff5cc72000, 0x4f820870800002cb41c0021c45aad951048b6f6d9bfc86a40123b628f47fc70800856266cf89900011c00838076008b50361815787c60d1c2f00534cab31330a23ad1c96f4b9bb6458623211502c76c92286eb667a060000, 0x23e00000d08120388b513356058d1932aac63840000108e008710360700ec9d16a18088443642266385e01cc3080bad3191b5d65060000002885968380760087116a06c65c534bc5b02f5fc944afa26470c79889120ffe67, 0x3d451c00001abd3c41c0021c45a86b9317c96ca3cc3395e9490394128e002799362820002236a26c00000d5e9e2242d683ca211e657a070f658c8f932a4635df291f00000582b4ba9e4c800438abc732a9be5cfa65c53147, 0x2745a8c894435469c6a098b313052942b8cc58b172071f70d4a0932b8c5a4000470023001b0020700ec7083cb5b420480e22745aaaf51c23e2f4c894435469cc246c130cb0aae7d28ec15a58fb48d1012598c18c9318b48d, 0x4421c0371320000047116a01d54da2da6a9f58d82d70180000008380760087103618024070dad07851f069697f7440b8b052642a4e60a67ca2a400001a46f94533b6866678b880008e007068360040e01d8e10796b4480e2, 0x7c0045600eaa354c84111696a145b0000020dc238380760087116a06c1a454cfe2642428414701c2dae555362153cc23533222a40003316c2d8000011a6c7ca3800002008b50691533f81c03b06c30284d2310c34de0310, 0x86944079c7928e00122a016d2f40798f300011c008a90700ec010e22d40d85609016d48ca3cfe274384265ad0790e19b3f9323622e9932000004238ac12022a759551c45a954305b5a0f2c40b69fc4e8264380166445b000, 0x13acd85e000a4c2744e8009c740e4dca49e93984e8bc26c2740000111e74c6ecca212f05b816b2120028b8dd1ba001480dd1ba0002383700213275a3211e5547116a0166470c1471bd0ce1b86148a4762e4601c65c400001, 0x24c80116a11e2f1e28380760d8698a91143889d05a0985c62acaa0201ad1a0c414c97cafcfd1f03cd369aaa3a6bc825840200000088f2640d81c03b152228010e22d53f89d04c2e36211a0c434e35306a6d262c1c84d98, 0x2d43896c4ebb4cbed5450c398d64b18c0954cb47c10928e274000470024c8010360700ec5488a9d65547116a11e2f069bc5020419968f8222378a399121269c6a588262cad8389d020000198f321200277829bb864479800, 0x1a88852f9702640002380b01a6445e000060130230a90000049d2a99fd620b232d50b4c08109d000004238370700ec010e22d40d85488a9d6554990106b2b62d31cc5f6aa182d0cb102767f13a09802cc8e1828e04000001, 0x40803807600871036114274260302642f09b588158241828bc000004238360700ec454eb0200087116a6b2b62d3163112beeac3059fd6209d04c06002c0699126c000008360700ec45010004130548301796211a0c4, 0x26d0085e8fb1ee345b11c4226d349b0000020080858c9d76981816a1780e01d8361c4b60535ae8b04c954063112d64b1d589fd430eb2218083ec7be2e6c5024899c469a4d8000019d6388b50925b16997d9320000cc49092, 0x264aa28e1610796b6840301787587116a05cc429f0f21f7160b84af40e701a6b9a238458540f20011e6b9a454f9124b80000020d81c03b004042c61325513ac180bc3ac388b53595b1698b18a6113432ac5ae9fc18f1e458, 0x402919b4b1a81244ce234d1e40000083e0700401b03b26c2b0b0802b184c9545ada1038982ceb061470793086350d416a462e110125a4c91a3c80017004a3158b170001374c59700000049b0acabd3c41b0380760080858c, 0x1e44745608f0602f00116a1845a475d1081317b17175000004490aca105a9580e12c73fa9f81526c0001b80107c0401858c1787581c03b004388b5036264aa09b0aca116b41e1611e5836cc5519fc21da5969c310d2880fb, 0x23a2485608f021632758301780e01d8022d40dad6975abc35e8e0bda7e8c8b19798676c9229962ea0031e0d11d65e400001b5a248560f20200c2c60bcc1b6631e1751f0fee9f9692ea000008380760d80858cc1b66053221, 0x46458d881e92d3471234348811168ea4b31893333db22fe606398ae26c0027b8ae15c001538ae15c0028a9813020002938f3020028ab262fe000008ac1798b8b4bfb2d20000089215942047cfea7ec400a96302a000008f2, 0x21630181362d2758533968b03c88e8850c423edee3c2ea886020c21f63af174091f60000091dabc2f69f9792ea0021d5ae14c5a40003e0023c847810b193ac18038076008b503615942049136b5a0f0bac3a7f90d453015, 0x11e298310fb048ac27725f2c61ca15ae9a7e309968240000cc1202400149812024000a754fc939baa42702a754a11022a8e54c1d49129b246a1c58a885167924f49a048234d1a910902815d0240000041b0022d40e01d8bc, 0xabd4c2a990276aa146b997175554968480000045e0103ac0e01d8021c45a81b58c0603c8479362d247442d5404966219e0db6435df90622d6cb1b81e8048000008022d4388081d61e40d81c03b179630181362d247442d54, 0x2b6cb424000002008710360700ec1213a9fcaa45e0103ac5aa7584814c224315540e54fd8f88f2c65c00c01a25e4d46435b6137240d000002586ac072000004010e206c0e01d8242753f85e0103ac5aa2ad98867836d90e0, 0x200000083706c008b50e20700ec081d61780909d2a99fc068a218e1a81200c16129554da98020000041b9672d4388eb55428863aca8d434e23c0a93176c0643153f0d45c0c18182cc7000c0000660640c8000200e22acaa, 0xaa675a87b522491e6b982423039aa54774fb1eaba8382d53e8288d931c0c2be59701ae42a683800154e76a8aaacd16abd557336b41751c578d4e201560700028b92504800019a9e034000198a5032000198100300028baea, 0xb64101b8d848ef5284bacc096100000e2954242842b0a7d6b41e0531281d4000e252f4a6ad311b1017aee0720014a0084aaaa6a29f5b5268b556ab1080796b4172850904a1fcb5386a3cd3806a00145cf98480013b4084aa, 0xa50102a7d6762238835090a101d595ab00900b98d038000c45f5cef1214215832bb5a0ba8e053634646ca43486a9183a800ae2074dd891252d1c350009da04330038a512aaa986a1c41c98887cab41d5d33cc72c5ae3cd73, 0x34002768109540e18f890aa7982789d6080121e78fc08000284ced390100b54fa0a2ac6be5977f38cc8e8400013b4e41d663e24291d09aa73bca485572ca16a65ff0dd02a095c83221308a0400013b4084aaaa7981f5838, 0xc69422e1748cc224ed0b2b4694c3890b09c002879d66a59a08c08900143ceb5539daa2aabd56aaad14175ada38d4d2218e1de1a80000106f43ceb00203206255502aa73c41b14431d6321381a07f550206603fc156e5353, 0x9f4ac6be5970619a0068c40d400000d0f3ac0080c81895540aa987c06d55aac55568b6b41e02e1ac1a8004ed0212a8270481f8c3c27000a1e75aa9ced5141a8b54fa0a25655898e0615f2cbbf980ad4c0684ea9b0ce1d245, 0xa54759cd9bf6ea579cb54c82502aee191588131fcc054a223400001004062555090f835c0cd0206c5aa7d0515635f2cbe337f24742880000206a879d60040640c4aaa0554c3e03609d98081352250428924798ee9f43516a, 0x2487fdb4894000759cb50f8676c854e002d67fdb857313961019477a94b38468000021a8288020312a80cd0263e24a8488f3ad3c43e036081980468550aa000ac88d74e234004bead72aaa9ca694938e7a4dea066da77958, 0x312aa815539e21f00d06a11ec7c6bd09124144310c40aae6c46dc71296c84b96dc0065826584846fe60292bae64c02fc36282d26e427732921b2e01a00148e879d6b65800b69ff139610195738eeb3aa50970000040c479, 0xf80d847b1faa035e8485a6e6248833c02aa22a7585500000401019a0406a9401895554c1b4011fc8d451d5163f425b9bc0114146759550a200019d8b0a2000008020312a80cd0206c0687f5cfa1206800001a1e75801019, 0x456cde2a9ec0b40002516a21b408eb31105e79e4dca7950c0a6dce69c764252ce5a5d4b58c50198e8282d2b7af8168001d6a05579fcc0c954754f640d78cdced02f370aef2a622b876168000010a20080cd020354a00c4aa, 0x6375dc2d00094f39a7149aa2538ec84a86053942516a3ad4ba9690d63079e4dd01a04168b1d771b79da7e55e1fb680a939373a8b02d00094f39a7149aa2538ec84e50945a8eb52ea5a4358c501a04c4417951cec16ad062a, 0xa2d26e8949a0bebaa555770d47b188b730ed41dce188983302d5cc780282915ab7af965e06be503c1680016311cc6c350002d54ba96b18a052fa7690c2f931d0536d56f5f00f40d0be0002516aa5d4b48685a97d3b45bcfc, 0xa0745a8949aa1a6d0d90348286ad3503aa23095d142883c8643a14f5085317103400129a71ce69493d27cd0d80331c0a52da1f58abe2af0830720da527f45a0fc85f000128b5502a5d4b4eb05a94d3be71d5f1016a681b18, 0x5f0fe602a510500027e57798e5aa8152ea5b29a524e39e939a7c85f36e8281a2b7af965e070340013f296d2e2d538e734a49e93e58d87694757e63a0a56f5f206c058180781a58c432db6100a10680027fcc79cd29e77da9, 0x12d64e7c594a9938401b892fc00c004c72d54ba96c0d80b032c60414e2ade35d930be0002503494f39a7149aa2538ec84a8604b901e9e79374067e5779550066396aa054ba969b14147b33b22b7780a0bf2b25ccf1ca8d7c, 0xaef2aa81344a64db817e2a54812683d095960a00005a0945aa81014a5d4b663c019f92a81a5013cf29e4dce695138e72ae4af2c0a52d909b66a4141b79d217ebe0030830720d85c4a4b2de35230060027e57798e5a957ae6, 0x9f00a00056eaef2a8b55029c739653590b404b280ca70513a5c19b79f07b0356762cacdc140009c526a895169c729a53ca860536e8a50194b65ac803daef2a8b55020506c4f60356ae258356762ca8b1123c74004b814000, 0x7119daa601e4570ec01800abd5dc0185a0945aa81014a5d4b4142b75cc25ac9cf8add67235926a992965359694f675c187659ec48d881400157abb8030b4128b5014a5d4b4208428370160e828a0739a4dca7b572998d926, 0x9e35a2945530ea00c0a57103a24494b473380a2ae1747f412c16d0cae400c004f36ce0a00052b7907b00a000006128b5502a5d4b6af5770295f2cbbf980b1ae075930d4c6c3b5ab93740e71ce594d642d0501c5457911b6e, 0x68a14c175ad6a6911388140014a2a9a8aaaad16ab0140a76b538b53028002a9d5768b55acc51cc1a050000010aa14401019a0406a940189541f01b54f0075941c5630fe0500180006600c01800acf3ad5e54f622388084aa, 0xb640bde1ba61380bc004792487fc1e83d0013cdb303d0013be60d9f31036172c33b640bde1ba61380d40016b05edc41a03205e0027a834068002702ef0680027b20205e0004850815eac00e800a5154e76a8a02955eab555, 0x9c0a7d4849493e1cd41122246a6d45ade3c853a4f49c93a0bc004edab4e58af39b0200bc25cbc800fe6e000801000276853736388084ef2e832c1ac2b07a914179888810d125a054c69c41448e9d64f4178005ca0bc17800, 0x13a7681095405071311a5154e77d5a6da075cb39b2bc021b9828979000c44021eef41d309c010002768109de5d11598807b30615a458810d125a05b140a27593d91b22c178280014981782f000a35462a654ea9422844, 0x1ac074000010040600cd020354a01b0510ab3aeb38080710cb3007c8b30ced94aaaa73c6d334574d4e88d0103d864eb9820b084a4ddc776a95280a00095e854f63c8020000275289da042550141c40203e0726db91e94808, 0x8640a1a2ba61c40429d479ae67b0138208ee4a4ddd4a6a8074000370020d80e9440aa068010190312aa815530f824ae52b06a63b0140000020d80150203206a9407c0301562c8519553aeb38080710c80a092b94ac01e02e, 0x211c010189553c43e019a040daa981aa501442ac590060200ee60071422aa43274c0507111a308040a217a8f35cccb827a215d4c44368850f9320030000041b01d2882282a8510040668101aa50062555539e202330038, 0x738074000010060ee008020301da55019a040d8b54fa6e655c6582d2ec068000010060ee008020301d8114aa03340a9e1559d758c0d87f7914b0d8bc502082c4dba182a7480a0000660400800004c04008000ac0e8808000, 0x452a83e019a0541e8401d2fae6d159882d40a4622957cb034a6a7103a000238010060ee008110040603b0229541f00cd02a9e050b501a05255e840c452a5f40ec0d29a8acc45720280001981d03a002534efa1b57ed49f2, 0xa82388c8caf0420a0e602f38c1b9058260ca2f52d25c8520980003304c0980002606a098005607480d4001cca04325b996a05e0001b8010060ee008020301d811036736d4ed6a5f2ec0a00004700200c1dc010220080c076, 0x31d01c6fc114a41f93625a8520440004700200c1dc010220080c0760452a83e019a040500e82603423c6bd3c30ef14371910ca2f52fbe5a6c3120881400011c00803077004088020301d8114aa9e21f00cd0203a06a9e187, 0x343ceb502054045640140000dc00d0f3ad65ec6030c30378b7011000004014fa2d543ceb4d48580172004d955446be50659148681019a4000c0000106c0080c0030ec0ec0a1d60222ec1fd8c004000008140060ee00811, 0xa0c00e7d16aa1e75814019022b2290d6ec860440000100541801cfa2d543ceb01da403501352131d5f2cb830c2e0351a0280000cc130260014982c82600146f3101d0000cc0d01a001155ff1384be32d15c567781940d000, 0x60472004d0755f29a80300000401cfa0280447d02f9540440000200258c115539f45aa879d65635b81ce43050b2c178000663c014000002008eb57cb2f6301800d2dc57c6f617022000010010060500d01100600000802, 0xadc266040bd0ba050ce82f4a23a81a82f0000cc1a8350013cadc0350000cc1782f00146c9e02f000004010222c73e8b550f3acc6c08a5115a0524036e59e4040a0009ee63c440140013d408811001381780110000067d16a, 0x3ac58e2a8228025aa7d2b105554c1c8285975b9c38bd06c9442d8380223a81b0000029442d835070000008472d4088b1cfa5620e41506f150174ce81406c0000104700346a879d62c7154114012d53e95882aaa60e4142cb, 0xaa60e4142cbadd3ae1d997760ebd0643a05e0d8c43196d94641c01107705860a5b4dc1fa48254cb2648fb5696620440005d0daabc1d800004004111639f45a87511c636db81882c0220440006f15094c1c0000040068d50f]
private def sub_c_0_7 : List Nat := [0x8008038025a8111639f4ac6b742b0720aa87d1a0226386a1a505f3041c11c0a08ec1b0110013c97003600008c1782f00146c1782f0019c65f4065ea581e702f00011c01001a3543ceb163007154114012d53e95882a, 0x2c221c27038001412d581400000401c5580258c11011af96301859886e11a1d60d0c6ee01d133a04138088000040041116300715600cfa2d543ceb2b10540e414553596044a6bf980a63a5e05b75e3121ddc80280d875011, 0x2200e2acfa2d543ceb041a422483ce2a0841040051775c108000029780f315041000006879d6a040a96403d0000041c0038033e8b550f3ad5b80a2c85620641d80000204401c558035f2c6030b3011b06bb81695b80a08b, 0x2309cac98ec1b6601d8000021d80883885e0e0004f731e1e01c000a8804408800a081dc08800007004088380760f420844006000010018ab0042262a76742022000004004221a71a80bd120440000cf1e84400000800838, 0x70040883badc0f4b08da02200000c010775b8018119f45aa13ab131d5f21b83d00000401c010233f87c5300760f5f0d1a50a161fec0a17b0092a07e4b896e1503b00000600d6e7f30dc2c18e34a0f4000010063e298401, 0x65b0bc0a0642c20ec0003e0020081e81110a00c1c4fe9f45aa879d607754eb742bc873b85e8583120c290acba4549008800002044018389a90b002e40a614441d83d0000067d16a5635f2cbc384bf432e397207600000885, 0x1f263abe597060a1406a3407a106a9b5314406024660770d486f1248675cd228890760028bab60820022a86b2dc97c1e80000200801cfe2c60ec0d03b000008018389fc21408a270760440000100743ceb1630334c23fcfd, 0xc70cc2230508d2bca2d6960e0f400001ae752871c778f49f4230000024a0925738ee38d3ec7a0880001983d07a00338c0c80d7feee41d8428f54aa7017ea006603d0000081b80102200c1c4fe9f45aa879d607709d58902, 0x7600c02e40a2200c000010040f801cfe0700ed13d7695554c088419f45aa879d6adc0f721acb060ee0c4858006000010010073f81c03b44f5da55553a1e044209d6cc0d4ab74fa2d51e278cd67c335542bb807ab2c2118e, 0x8bd08523846001498738440000dc01001a1e75801b45a38b2c1858cc80d4e0764881013233209c2e958a0e6086a44da9042000006879d6006d144935255820c1e8000a815a2f03b00000401d0f3ac58c0cd3068404400001, 0x1cb5cc2100008e006879d6006d168e03d59624a15caaaa93b85e8650840d31cac30880d0000470030ae770bd1a80c2c60033ac20c4d10e0884641a3991881304ac058bd0d4cda5098b19a61a5508d0583f26b0680013a276, 0xaed2aaaa0280687303cd536d94f81119772861c375361881861b6432201101803b558ad4210340013dc5a84400000688e400b143ceb003aed2aaaa34512547165d8c0600ec1e8341db0cc212b510626855399068000008e6, 0xb2f8d1d705100192ac084d000004015769540441a00505543c019d6684492b982405152ab71a57288d05a435afc1129020c08c12800033bd211800001a1e7596583b8b0110004f25b40ec000020034472002b0b143ceb003, 0xb5b8d28033ace511a50f6850ac15124ae6090250300a390e77055048000198550aa0027918a0aa000008020555babb4aa24e144288000661442880094d38e81d16a2526a524a393623286d5309b5e292e3e3ad43ecebaf, 0xaa93c420b1fb8d2dc28cb156a1fcb5b9e282d20ed05500141059851000004015760220d002d6e34a00ceb39446943da118e8560aa554f10a390e7711b0aa11020d2496f2c43f92f73c504d8a2577c128000010055d808834, 0xa951403d00000800d760220d002d6e34a638154aa006759ca0240940c2bf0ed16990e831040a81541eaacaa614412000004006bb0110680142557eadc694c70033ace50180b4208152550eda0c0ab21c0926809287b42, 0x735481403d70ed167759fa383b42502400149ac304a00129a71d03a2d44a4d51894928e4d88ca1b3be5f45152eebecea3c3220f5c4c00060eb81e80097d3026083d82889129af52c0f381e80097d3026083d4b67dcfe83d, 0x480e3305527c23ff21ceeaaab2c8db87a580c1be5338128d02600d2081508719b98b30d2b03d9d0d272e0240000cc1e83d001499f403d0001301800d01a000010470035d80883400b5b8d2c2b05543ceb00395555012022, 0x6d8375543455f60f40000200209001d0f3ac0e01a4559541ac428ac45632db60dd68abec0c2a8068000008020480e08128500743ceb554aa6ac172d560e14901a00000400401d0f3ad5da555540220d002d6e0550acd298e, 0x269026f21c4900e783f856000005fcc312ef60e2c05500100430854000008008033ac0d01139407a091789765820740a0ed0a20000083d04800e879d6aa75582500000400412003a1e75a2acaa0d62145601a45606065822, 0x3ac00c1ed540681281134272861d1a0513981e5b60544561e813056076110cb91b0900ec0000100400ceb39430e1511a536a1ed081804c0ab6382b04812b0161aa50447198e1b9e7dc1fd40c830ac00000830a1e00ceb342, 0x91c4dd2883118b2018392f0620000084700743ceb1183cd99da43d38f4a4812aee91c0d01a00053a67c1a00000400412003a1e7581a03d0760a020d2476d3525b9760f354c130221f0d0a78cb10fe701cf02600000800d0f, 0x7f33c49811d69b0d523a468f47fc55ba6062000008269fc7581250fa04b2001c540444cec60e4aa8ac0310a90f25da7742b4be248181822da1316088f9d78342f104206b95228aa47013e2024b40a1a01a4318b48d131c0a, 0x4a97c6594b2d38361ad8330413081a468b7476200aa47013d25a050d06bde12344c776c9b87e15c9692e48804c000008269fc7581250fa04b201858c00715011554266391580920f2188bb04c1533ba15831abc29c5a405, 0x62000c7cf70fa0d00004f0620c400001954cb6178f84973f6af1050d71545523835e8d131ddb26e1f85725a4b92201880000209001d0f3ac09a7f5028a8b201158c0613ac18c559540483588520a2b05355e9facb47c42f, 0x6800019ac00640000100110b1565555ec1b32c0c02465a52c0781204b0bc7c4fd04d4302582d15841411003a1e75ac603099a5a61a90420691a202050d0f0818d1d13860819584201539b61af6900d06ea63134c149b8c5, 0x4a0000084700408813024a1e75a2acaa01e04c0906b10a2b01684babd3f5968183ec094a58311f4b204e8c818b3f989b6c31a614c31530fc0c92415c4a46001a03b7111ec1e8130012611d03d000114293f507600147060, 0x48274eb2c89fc0948128500604eaa5ce04c2480adca6204e496a2c04a0000080206e08a8782413a759644fe04a40942813aa600eaa5ce04cdb1cb52405d729a993998251215b0806200009822aa6098120033ad54425b96, 0x48b47624e6706400000830b1943ceb003027550110260495b25e401b310ce1d437c1b6f4261978043dc78a458929f33388206200000d0f3ac00c09d54044091644fe20554d4283104ad1447b1f0dc1c0128000020c41150f, 0x4800e879d617afe4263af1a2711a6bb121e4581d8000040b5b650ca330d44a9e90696b81e0079dd0ad2344988a9f0038000988d06210435e9f51c51d0680000080204c00e879d680366219c3a25b83431dbd6d9008f40f1, 0x4c0c816b6c9fc01c31e3c0820ee6a0070000067f50c05a0c2c60220c78f01d85e7fa0f4262343044104c1af47101122d1d082000011d675e0f4e01c438720cb103d00000800824a1e759a6bb121e4581e8000040041858c, 0x993b8a00d43221040055e1f18b81e80000200a7f50c05a0c2c60244bd8f22c03b07a87c194d4c1a130c10eb20840e18c0948a9041a440a3a031262384c71c81d800046a841900000200812831061632879d600604eaa022, 0x6470df710f5021040000148c3a23d25295e43c618840820000083e0610d6c64eba1e75801d5407a105fcc02098918a00628691022298c4989f2a517f8f47fda40c61020f40000106e11c1843500743ceb583c5d0c615e18, 0x3ac00c09d540440981202da18db27f03ba330d4f483d0785a56084c0680342085e20902928c808c82f82e0441d0948878c3108034000020020c8e1bee21ea042200000400686024a1f57ae40a780b3c633a470b62fa2f841, 0x3ace50c386101a0000100104800e879d604404eaa007a0573c2004e05023e9231f0bc1c0370070000040150f3ac00c09d5404c096c603006201c06d988758352f02e8b0fe5b604c9fcebc03800004004038250620c2c650f, 0x201c1302400743ceb01aa4100406965a487301712d68a196d68046a73061581461051002000004004130070354825e00d1a82f4c760db300340000200201c1301aa400341c003a1e759db22caaa4b40680000400600803, 0x2064b1bbd008d08c3d2900e0000100100658c0d038a6089d96c2f1a6038020000040040182400858c0c8118a957996c2f9fc0e30681a2c223c0abbc14cedacc0d431c00c0000100743ceb0070093fa8134200800001037, 0x72956f236456298f42981300000401005023444088000667e00880000600800cfa2d4cd00680e0000cf2200d000008018019f458c0d16a2ae0641c53044f57996c2fc1a01807598223328c8334288248cf04300c00001003, 0x77b3aeb1d362b461103bc50260000100100658c0d01900e5aa7d15700c03809b4b00e0000100300201e7d16a2c60680cd0b01d7144f31402261009d29026000010010355b809813000004010030274140980006604c09800, 0x19413076c809634b012bc8410094004b77f209400003002008c25364696b40d2dfaf965c76e488114b2324674128eddf024000004018022c60680cdc5a17416f901500100408dcc0220000100100601cb181a0325a871155, 0xe010020000080180200000600800807a9e58c0d0156680340380000400c0096303406685807a9f7158a1840220944f529adc0540a8000040041b8032c60640d50b00f53ee2b1402255da0dec0283e07a8159e36b412521, 0x275b8038007c30ae775769554a1c3839a574b299bc80260000100307c0040236d070c46c402965b2aa78a852f14a29e3a000e5ec8411a00e000199a000e00001003002011b6caa034cb4110296236200300002601002000, 0x18608e06d6e02600011830046001203b40600014e9a105a002820cf04c0028b94604a0026ec952ba064002903300540051702604c002901dc04c0003e004004018046da0e188d282f162014b2d50b2a80280720c1788d108, 0x2a00001847002008038046da08988978aa7392c44eb052cb42f4f105046aaa0f4696d16aac8095e25049184ae608010929122314641f0416bb18981302c055a501964620c693528f409539c67cb32181307e0e28c016835, 0x6db403008a5008803c010f4074030000040040180400c022940229f455c03b6d0280572181da0c350bed29a11485b9d97048fec0380000600800807008db409d3ca77004e618411e05694814adc24cbc0080100001984d, 0xc010010080881c01aa4a01c0a00802602000002002054231cc2ca04c0000100411c0182200e050025250340e00316a03a350c8a34a6d92237c672ab5064048450002000003002008025250350043d01d00e00001001, 0xaa33aed352414604c0000208e0040380800954c030e285790e770d43228d1fdc12b8e1798fc0e17013009800004004238370060200255300c388b552500f4add01843228d237955b4d551a98b0b955ba040ed4134b1e4007, 0xa9f59d2eb119d71b017e7180c38af8d7a47a45a0e8360a0064000011c4556d32cba3805800002006004238370260200255300c388b508a9d7660aae0daa80a2aab45309728c8b5302a0000100100e0200255300c04c1d08a, 0xaab53eb381f9d76543601600000c2380200201215a3c34e350c21a5982f78c42244580bc3728502a0000100300201c04004aa60187116a0270040ad6e0723b4140c402d3ae37d36212610d2a85aaa064098000660640c800, 0x180df80c5710300000180200204c03808008f780c828a12c7c2f0700dc064000470060040200602c6440981500e0207116aaab53eb3b2bac6df8495700315c40c800006008008070260541d0080080187116a1a8611ef3b6, 0x100100316a00e04c0a83a02c6440cd51ab8060b7a3502e01c000470020f80200602c6440381302a0e80440103206284092b94ac28843405d11d8d246032000238030020644780400c058c88070260541d008aa6388b55a6, 0x18a98c34937b114a43416401e00000b2d1f10bc0a0080000127f007000012810060000100300400000c0080200c5a87100800f1565506b10a2b03481aaeccb47c42f19697d1588a6d851c6e9092656219580600011c00803, 0xa9f41e84d542915641f80b0260000200100603c0302a2d53e852012000010018060031565500f0241ac4290515957abb4fd65a3e21780819697d15a5ec1a45e65ccd99e40f0e9e848b4762004f1548e1264414823422d4fa, 0x1c46449d04c3540304c1820680300000401e00c0080700c048155cc14c29009d4f2c661c8ab4202a0000380f00c00c02001055730533c0288292c40132d99f4f455e65a0548211435404c005176ca0540000f00c00403d88, 0x180000080707e02c260150000102380f0020180180c054510090e232269c6a2522c481ca093119a4585b3c40260000200700c11c151449d60480aa3232258c6a00c4be0300000f0060042380700c01015144b98299e0013, 0x14d47c5208aa9f6200ad296844eaaa6180984486f43828e194098000060180780400401c008120557305314401942009d1f14953ec41120ca05694b4227458cd504cb94609fc8552080c922c40a3a3183426309e2a91c137, 0x2a228260122be02c0580001e0100303700e00c0082a0263889d00c0257304504c4693ad19155c3037a1e1478701940900000800c0780700c04c06012055730533c07ca386860150000100780606e01c01801018048155cc, 0x1e01c030030020260082a1c84cdf288f0160000300400202c0282b01815c048120120000200f00200c0380601601415dcc14c5a871017274b040900000800405805057432e3a5f2e40300000400e0180082a01804c7113a, 0x989162024b318932469ea7005ac213c36908e1495b60160000200300201c030098020a87113a7f74421a43303c02c063e528473047c47696918aabfcb2802c004017f74421fa4b8672f21c19e8988b21e4504c203000004, 0x13004150e22745a8a2191355660c243ac1b6f4a68e41c2131e00130000100780700c02c04c01054386d68120000180384700203c02003013004150e22745a8059443226aa75d98866350c20982ab834f44c1aa9578a6c2b, 0x2aac16b1d94ad36b98389f2023a5e22b209205c0000700c03c018011c45aaaa34b3981e5e816b134c540b00000801c0300101e00c058e22d40260082a9d766119155c1a58eaa5ca5b02180a80000811c0080f00e0180180b, 0x7f960e1abb94587a61ea4604e06130db389f1082799c4c43d88f018000a30330180000100080300c03c038131c45a804c0105405c7091f02e0000200700203c03003013006af67d02602c7116a05421b211332c76f40b54f, 0x160000200f00e0180180102404c058098020a87113a2d40540b816b7a39099bc011e02c000042d5004b981803205b3e9e89fb11cf48160000040188f76cf000c80000800c00973133836654cc2d4556cac6f8d7652675ae, 0x48a41e2e1571c6ebe3057a0260000200700c00404c0105422888d98c1a3108d1208764e89fdc835519e34071024a046181200141009012000a506a8120000100080300e01804c010545a87113a02402c455985b1834b88c4, 0x86e02ade82e1ea3dde800a0000100783700c01c018010130041501201648499d5ecfa04cd559787450ede82e0c63d5a0bc07a065c7b8130000180200f006008038010130ce75c0105404805921267442dec3aafb0de074bc, 0x130041501201648499d5e2744eea78139782f6ad96317c891520a85d08ee42815000010010070240260082a762bd0248130000100100f00e0181b8010060260082a02402c90933abd9f6758132744ee7d107ab650ccbcbc, 0x1648499cbc17a2f91207e1509a93623b8fc0580000400c03c03847002008018098020a80514402402c90933abd9f49d13b9f553ead94375e58e5e00c7f22f4c45c0026055c452f788330d98150000080180600e01007801, 0x24342da0b6f39805c0000408e01807802006004038150130041500a2880480592126757b3e997978031fc8bdb7a622be57d2d8ff21a984a00254b18167114bde20cc3240b0d990f02c0000180600e0100780101300415012, 0x60040900b01300415121266028a201502c5080b9630311e6b98e38f4914acc0eb5d5f40500000801c0100101e00c0b01201605cb1b86a0eebea780980357b3ecf12432bedbd6d62ec6c6701800003c030070060580900b, 0x26f53da58b9b8099e18c4189d528f306768c04cec0130013dc638190010f62e261030000078032aec5edb8170004ae3d0160000100180f00e01804e0db3100415144995331d68120166406e1731c96f40a80000803c03806, 0x2676f4b9a2c2a07a04ca45b662a81381602f56e7d436884062c18130260002380600e03c020030020260082a015836cc14402532a663ad2676f4b9a2c2a009cf409948b6cc278aa8850d8c400b2d8611320162876dd8b819, 0xab65b009d4f286178c212dcceff45cc3d8b80600c95c4e113da381a49689024c8f21e77c0980000e00801812016ec5c452f788330d981a00145c9f01900000c0300f00801c0080202402c04c0101583665598054512663ad, 0x3d065e8e0f71e2915e1e67892024000060040040380f0060480580a02a04cb1b41ab655c0500000c11c0200200603c0080701202b06d988020a8a24ca998eb40900b2676f4b9899310e19161503d009d22db31540580bcfa, 0x1ea0440000a01e01803d0b0240000400f9e2030000090100200000200c01c050019f553eadb4230f4a4058000120880500000c01c07802008004018098020a805812015420491549f556cb1dca70cac25e00c28966219e0d, 0x1400804801124044b50e246558d03b5b03682d954eb03d4d9559a71a91a6d6916982fbe15a2f024050098120010966a013000a991881200002c0180f6680440880002400c020090020280780700c0dcabb140220a80a500, 0x40000300701e0280700c00003c0380100c02804dc50225a87135900c0000100a0080240084701e00c0580c00e018490112d438919342ac681d9535b024fb43d9169a869c0802a0286440e2c77f76b40480000e03c0300b, 0xc008048ee00400005004006c20010000123c8050000080200825401000003004010f480300000c00805006000010080099f4018000120300580200601800bd066a2680100000c004478060000180500701e0040100d]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 4251 75 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
