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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true), (35, false), (103, true), (86, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x7a14b0006e14b0005e14b0003e14b, 0x6e24b0005e24b0003e24b0007c14b, 0xb063000070630007a24b0007624b, 0x15063000430630002306300013063, 0x49063000290630001906300045063, 0x1c063000610630005106300031063, 0x7c3630007c1630005806300038063, 0x1401748b1802d38b0c05928b0c02728b, 0x416710003967100055471000494710, 0x558710004987100055671000496710, 0x49c7100055a7100049a7100039a710, 0x4a07100055e7100049e7100055c710, 0x354810005aa7100056871000560710, 0x596810005168100059481000514810, 0x51a810005988100051881000418810, 0x51e8100059c8100051c8100059a810, 0x5a4810005a0810005208100059e810, 0x3969100051491000494910005aa810, 0x418910005169100049691000416910, 0x49a9100039a9100051891000498910, 0x51c9100049c910003dc9100051a910, 0x5a491000520910004a09100049e910, 0x59aa100055aa100051aa100049aa10, 0x568a10005a4a100059ea100055ea10, 0x55cb100051cb100049cb10005aaa10, 0x560b1000520b10004a0b100059cb10, 0x5aab1000568b10005a4b10005a0b10, 0x59ec100055ec100051ec100049ec10, 0x5a0c1000560c1000520c10004a0c10, 0x49cd10005aac1000568c10005a4c10, 0x568d10005a4d100059cd100055cd10, 0x5aae1000568e10005a4e10005aad10, 0x569310005ab01000569010005a5010, 0x5d4618005546180051461800454618, 0x5d8618005586180045861800456618, 0x5da6180055a6180051a6180045a618, 0x5dc6180055c6180051c6180045c618, 0x566618005e0618004606180045e618, 0x594818005148180045481800568618, 0x418818005d68180051681800456818, 0x5d8818005988180051881800458818, 0x45c818005da8180051a8180045a818, 0x45e818005dc8180059c8180051c818, 0x5a081800520818004608180059e818, 0x51491800354918005ec818005e0818, 0x5d69180051691800396918005d4918, 0x51a9180039a918005d891800518918, 0x51e918005dc9180051c918005da918, 0x5e69180052691800520918005de918, 0x59aa180055aa180051aa180045aa18, 0x55ea180051ea180045ea18005daa18, 0x5eca18005aaa1800568a18005dea18, 0x59cb180055cb180051cb180045cb18, 0x5e0b1800520b1800460b18005dcb18, 0x45ec18005ecb18005aab1800568b18, 0x460c180059ec180055ec180051ec18, 0x568c18005e0c1800560c1800520c18, 0x460d180045cd18005ecc18005aac18, 0x45ee18005ecd18005aad1800568d18, 0x569018005ece18005aae1800568e18, 0x49452000454520005ed018005ab018, 0x4d65200045652000594520004d4520, 0x598520004d85200049852000458520, 0x59a520004da5200049a5200045a520, 0x45e5200059c520004dc5200045c520, 0x45472000566520004e052000460520, 0x45672000554720004d472000494720, 0x45872000418720004d672000496720, 0x45a72000558720004d872000498720, 0x45c7200055a720004da7200049a720, 0x45e7200055c720004dc7200049c720, 0x566720005e4720004a072000460720, 0x396920004d49200049492000354920, 0x498920004d69200049692000416920, 0x49c920004da9200049a920004d8920, 0x4e0920004de9200049e920004dc920, 0x49aa200045aa20005e692000526920, 0x55ea200045ea200059aa20004daa20, 0x45cb20005aaa2000566a20005a4a20, 0x59cb200055cb20004dcb200049cb20, 0x5a4b20004e0b20004a0b2000460b20, 0x49ec200045ec20005aab2000566b20, 0x4e0c20004a0c2000460c200055ec20, 0x566c20005a4c20005a0c2000560c20, 0x4dcd200049cd200045cd20005aac20, 0x5a4d20004e0d2000460d200055cd20, 0x5a4e200045ee20005aad2000566d20, 0x45462800567020005aae2000566e20, 0x458628004566280051462800494628, 0x45a6280039a6280051862800498628, 0x5da6280051a628004da6280049a628, 0x5dc6280051c6280049c6280045c628, 0x566628005e4628004606280045e628, 0x5948280051482800454828005e6628, 0x458828005968280051682800456828, 0x59a8280051a8280045a82800598828, 0x45e8280059c8280051c8280045c828, 0x5a0828004e082800460828004de828, 0x49aa280045aa28005ec82800526828, 0x45ea280059aa280051aa28004daa28, 0x5a4a280059ea280051ea28004dea28, 0x45cb28005eca28005aaa28005e6a28, 0x59cb280051cb28004dcb280049cb28, 0x520b28004e0b2800460b28005dcb28, 0x5e6b2800526b28005a4b28005a0b28, 0x59ec28004dec280045ec28005ecb28, 0x520c28004e0c28004a0c2800460c28, 0x5e6c2800526c28005a4c28005a0c28, 0x5a4d280059cd280045cd28005ecc28, 0x45ee28005ecd28005e6d2800526d28, 0x5ece28005e6e2800526e28005a4e28, 0x527028005a5028005e6f2800526f28, 0x569328005ed228005ed028005e7028, 0x456730005547300049473000454730, 0x45a730005587300045873000496730, 0x49c7300045c7300055a7300049a730, 0x4607300049e7300045e7300055c730, 0x566730005e473000560730004a0730, 0x55aa300051aa300049aa300045aa30, 0x55ea300049ea300045ea30005daa30, 0x568a3000566a30005e4a30005dea30, 0x55cb300051cb300049cb300045cb30, 0x5e0b30004a0b3000460b30005dcb30, 0x568b30005e6b3000566b30005e4b30, 0x5dec300055ec300049ec300045ec30, 0x520c30004e0c30004a0c3000460c30, 0x566c30005e4c30005e0c3000560c30, 0x49cd300045cd3000568c30005e6c30, 0x566d30005e4d30005dcd300055cd30, 0x51ee300049ee300045ee30005e6d30, 0x568e30005e6e3000566e30005e4e30, 0x5ed23000569030005e5030005e4f30, 0x55aa380049aa380045aa3800569330, 0x566a380055ea380049ea380045ea38, 0x55cb38004dcb380049cb380045cb38, 0x566b38004e0b38004a0b3800460b38, 0x55ec38004dec380049ec380045ec38, 0x560c38004e0c38004a0c3800460c38, 0x45ee380049cd380045cd3800566c38, 0x51aa40004daa400045aa4000566e38, 0x51ea400045ea40005daa400059aa40, 0x4dcb400045cb40005eca400059ea40, 0x460b40005dcb400059cb400051cb40, 0x45ec40005ecb4000526b4000520b40, 0x460c40005dec400059ec400051ec40, 0x526c40005a0c4000520c40004e0c40, 0x51cd400045cd40005ecc40005e6c40, 0x45ee40005ecd4000460d400059cd40, 0x49aa48005ece40005e6e4000526e40, 0x49ea48005daa480051aa48004daa48, 0x5e6a48005e4a480051ea48004dea48, 0x5dcb480051cb48004dcb480049cb48, 0x5e0b4800520b48004e0b48004a0b48, 0x49ec48005e6b4800526b48005e4b48, 0x4a0c48005dec480051ec48004dec48, 0x5e4c48005e0c4800520c48004e0c48, 0x51cd480049cd48005e6c4800526c48, 0x526d48005e4d48005e0d48005dcd48, 0x51ee48004dee480049ee48005e6d48, 0x5e6e4800526e48005e4e48005dee48, 0x5e5048005e6f4800526f48005e4f48, 0x5a4d5000569348005e704800527048, 0x568d50005e6d5000566d50005e4d50, 0x5e4f50005a4f50005ecd50005aad50, 0x5aaf5000568f50005e6f5000566f50, 0x5a4e5800569350005ed250005ecf50, 0x5e6e5800566e5800526e58005e4e58, 0x5a5058005ece58005aae5800568e58, 0x5e70580056705800527058005e5058, 0x5ed258005ed058005ab05800569058, 0x526f60005e4f60005a4f6000569358, 0x5aaf6000568f60005e6f6000566f60, 0x527060005e5060005a5060005ecf60, 0x5ab06000569060005e706000567060, 0x5a4e6800569360005ed260005ed060, 0x5e6e6800566e6800526e68005e4e68, 0x5a5068005ece68005aae6800568e68, 0x5e70680056706800527068005e5068, 0x5ed268005ed068005ab06800569068, 0x526f70005e4f70005a4f7000569368, 0x5aaf7000568f70005e6f7000566f70, 0x5ed27800569370005ed270005ecf70, 0x990620100569380005ed28000569378, 0x99882010b946201099462010b906201, 0xbd222010b4e220109ca22010b988201, 0x9c8e3010ac8a3010a1ca3010a488301, 0xbd0e3010b50e3010b4ce3010a48e301, 0xac904010a4904010b50c4010a20c401, 0xbd0e5010b24e5010bd504010bd10401, 0xb4e29010bd107010b2507010aa50601, 0x628831105a883110bd629010b522901, 0x6ac8311062c83110828831107288311, 0x5a8a3110730831106b0831107ac8311, 0x62ca3110828a3110728a3110628a311, 0x730a31106b0a31107aca31106aca311, 0x731431109ad4311062d431107b4a311, 0x9c1431109b943110839431109b14311, 0x9bd631109b5631109b1631106b16311, 0x9c1c31109bda31109b9831109b58311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x62d44110838c41107b4c4110730c411, 0x83944110bb14411073144110bad4411, 0xbb564110bb164110bc144110bb94411, 0xbbda4110bb984110bb584110bbd6411, 0x73145110bad4511062d45110bc1c411, 0xbc145110bb94511083945110bb14511, 0xbb5651107b565110bb1651106b16511, 0xbbda5110bb985110bb585110bbd6511, 0x731461109ad4611062d46110bc1c511, 0x9c1461109b946110839461109b14611, 0x9b5661107b5661109b1661106b16611, 0x62d441909c1c61109b5861109bd6611, 0x73144190b2d44190aad4419092d4419, 0x9394419083944190a31441909314419, 0xb3164190a31641906b164190a394419, 0xb3584190a3584190a35641909356419, 0xb3984190ab984190a39841909398419, 0x628e51905a8e5190ac1c4190b3da419, 0x6ace519062ce5190828e5190728e519, 0x7b4e5190730e51906b0e51907ace519, 0x92d4519062d4519083ce5190838e519, 0xab1451909314519073145190aad4519, 0x94145190ab945190939451908394519, 0xab165190931651906b165190ac14519, 0x93d65190ab565190935651907b56519, 0xabda5190ab985190939851909358519, 0x731471909ad4719062d47190941c519, 0x83947190b3147190a31471909b14719, 0xa41471909c147190a39471909b94719, 0xb31671909b1671906b167190b414719, 0x9bd67190b35671909b5671907b56719, 0xb3587190a35871909b587190b3d6719, 0x9bda7190b3987190a39871909b98719, 0x8290621072906210629062105a90621, 0x6b1062107ad062106ad0621062d0621, 0x83d06210839062107b5062107310621, 0xa314621073146210b2d4621062d4621, 0xb3946210a394621083946210b314621, 0x7b566210b3166210a31662106b16621, 0xb3d66210a3d66210b3566210a356621, 0xb3986210a3986210b3586210a358621, 0x62d48210a41e6210b41c6210a41c621, 0x73148210bad48210aad4821092d4821, 0x83948210bb148210ab1482109314821, 0xbc148210bb948210a39482109394821, 0xa3168210931682106b168210a494821, 0xbbd68210ab5682107b568210bb16821, 0xbb588210a358821093588210a496821, 0xbc1c8210bb988210ab988210a398821, 0x72927290629272905a927290a41e821, 0x7ad272906ad2729062d272908292729, 0x62d4729083927290731272906b12729, 0x83947290bb14729073147290bad4729, 0x6b167290bc147290bb947290a394729, 0xa35672907b567290bb167290a316729, 0xbb987290a3987290bb587290bbd6729, 0xaad4929062d49290a41e7290bbda729, 0xab94929083949290ab1492907314929, 0x7b569290ab1692906b169290ac14929, 0xab989290ab589290abd69290ab56929, 0x629283105a928310ac1c9290abda929, 0x6ad2831062d28310829283107292831, 0x83928310731283106b1283107ad2831, 0x731483109ad4831062d4831083d2831, 0x9c1483109b948310839483109b14831, 0x9c1c83109bd683107b5683106b16831, 0xb314931073149310b2d4931062d4931, 0x6b169310b4149310b39493108394931, 0xb3d69310b35693107b569310b316931, 0xb41c9310b3da9310b3989310b358931, 0x8292839072928390629283905a92839, 0x6b1283907ad283906ad2839062d2839, 0x9ad4839062d48390839283907312839, 0xa31483909b14839073148390bad4839, 0xa39483909b94839083948390bb14839, 0x6b168390bc1483909c148390bb94839, 0x7b568390bb168390a31683909b16839, 0x9b588390bbd683909bd68390bb56839, 0x9bda8390bb988390a3988390bb58839, 0xbc1c8390a41c83909c1c8390bbda839, 0xb314939073149390b2d4939062d4939, 0x6b169390b4149390b39493908394939, 0xb3d69390b35693907b569390b316939, 0xb41c9390b3da9390b3989390b358939, 0xab14941073149410aad4941062d4941, 0x6b169410ac149410ab9494108394941, 0xabd69410ab5694107b569410ab16941, 0x410820ac1c9410ab989410ab58941, 0x61082000590820005108200049082, 0x540820004c0820004b88200069082, 0x421020006d882000648820005c082, 0x621020005a102000521020004a102, 0x4c1020006b9020004b9020006a102, 0x65102000649020005c10200054102, 0x4b202000432020006d9020006d102, 0x6b202000632020005b20200053202, 0x542020004c2020006ba020004ba02, 0x6d2020006520200064a020005c202, 0x4c3020006bb020004bb020006da02, 0x6530200064b020005c30200054302, 0x543820004c3820006db020006d302, 0x6d3820006538200064b820005c382, 0x5190a0004990a0004190a0006db82, 0x4c10a0006990a0006190a0005990a, 0x6510a0006490a0005c10a0005410a, 0x4a98a0004298a0006d90a0006d10a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x4c28a0006d98a0006d18a0006518a, 0x6528a00064a8a0005c28a0005428a, 0x5c38a0005438a0006da8a0006d28a, 0x4b9920006db8a0006d38a0006538a, 0x541920004c192000639920005b992, 0x6d19200065192000649920005c192, 0x5c212000542120004c2120006d992, 0x6da120006d2120006521200064a12, 0x64b920005c392000543920004c392, 0x4c29a0006db920006d39200065392, 0x6529a00064a9a0005c29a0005429a, 0x5439a0004c39a0006da9a0006d29a, 0x6d39a0006539a00064b9a0005c39a, 0x64b220005c322000543220006db9a, 0x4c3a20006db220006d32200065322, 0x653a200064ba20005c3a2000543a2, 0x5432a0004c32a0006dba20006d3a2, 0x6d32a0006532a00064b2a0005c32a, 0x5c3aa000543aa0004c3aa0006db2a, 0x6dbaa0006d3aa000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xdc000000cc000000bc000000a4, 0xdf400000de4000000f4000000e4, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0400000ef400000e64, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0x100400000ffc00000ff400000fd4, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x108c00001084000010740000105c, 0x10b4000010ac000010a400001094, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x1164000011540000114c0000113c, 0x122c000012240000121c00001214, 0x124c000012440000123c00001234, 0x1274000012640000125c00001254, 0x135c0000134c0000132c00001324, 0x15d0000139c0000139400001374, 0x3fe0000023d0000031d000000ee, 0x2b50000033d0000011e0000010d]
private def sub_c_0_0 : List Nat := [0xdc1b800088b12b997300011162573ae7000ba2c6888110002c6ae80df65800589b1cba174000aeb5deca579b2a002bad7b93b6500056aad764c0029bb235aab5d6d55b64800575aef242c8800aeb5e2484900015a94da9b, 0xb114c298d3100162298530000a6ecd57591166c0029bb23656c956ab2c1bacbabf98732d47599b340014dd91b2d662cbd99000a6ec8d92b2c1ba6929556937ecc000ad4a554a800ad55aeb6d6f98b5c1474c3b2e00173ae6, 0x14d2c4d8ca894d000534a614cea1d340014d2c5588a854d000533a614d2a0d340014d2c5588a814d00058cb134fe9a000a6362a9b53300162e99531a6b4c40058ba654c69a53100162e98d33a64002c4530a634ca98800, 0xa8351ea0800b19626a3541000be973ae60901200005c06ebe97d0005cf63ec683706e001735340a3500002e75cc1e69f800a6b54e9b000aa55529a8005d0bf42784f000172c62fd5fa0029a2e75cc1702e000a68b9aa2d34, 0x5f8bf0002e8b1b63c1b03600150824541aa150400048a8353ea1000a82b9a9a54ea82002a0d89b19536a0800a8362299d4ca82002a0d8aa6152ea0800a834cac5d4aa82002a0d32b17526a0800a8362a98548a8200299d88, 0x442217009c000bf6c70365fcbf17b849090222c5d305f3508638c85d4bb570ae35e048c9b1c75e8ba572022138bac11000092a2d7caf9000beac6ae70921240005c06ebdd7b8005176317f2fe000bf57e28b5160002e58c, 0xb8cda1b40000daa1af8a8800063d905ca76ea1800a8363972ae50002717e2fe26d504002e3366bc000022110b89718005eebe8c0ae000162e99980246001730c70560ac0054104550824848b1e272a8aec5e849063800, 0x6cba975000b1aba03d07a0014c2c58fd1fa002c5d322d1534005479f9522a5d4c00152aa3cff57f52c004f9a93528004fa9f6afea48005e06d2a25480013fa7eabea8e00091d459fb518001235c13f15faf09ff510da545, 0xaa367acfda00000881baeeb3e0004e58f249678005445d471ea759cb3a002c4d8cb38002a12ebb18002a7d50a89546aa589000be97b98eaa800024d415ed5440009c5c642ea80005c6722a78005f2276a70005ee71ce3800, 0x1546d4daa000bead40b6b52002a0d8e5c36a0005a65372eed3800aeb2f2d300097b3065e800aeaa6e60cbe53530400530b14432d2800b44851795a4000b96c8214428002d12f1b460004e2fc5fa4d6d1000b41552d0800, 0xb213fe7d9ffb6c002c453313d6d400588a64226da00097b6cabacbcb66002c6ae80c96c800530b163ded8800b4b2f6d3dacb5b6c2d6000b5d6bed80000901257a5af00167acfdae00031c86dad0016aad5dac00163c87dab, 0xa8716e2d800a61628881100016e6da8b98a36ec005ba8a3144005438a3144005a9b740017f5a81722e4005b3b696d6dbc7cb716e40058db1e09adc000092a2e3e47c00110a0e1cfb6e0029958a5f363ce79ceb6c73c002e5, 0x4d29a4002fc13849ee00005cd4d02504a000ba17e84b096002213ef2476fc0058ba665f4be800b114cc508a10016c6d655276244225dbcb6a2f2dedbe0003ec8836fb7a0029858b1f63ec002feb502f05e000b7516ede000, 0xa2b70ee34f854371c00282b88b6ae2dc60008502e43eb8a002c82e541b710005345fca0941000a294596ddc30014568cd185b54540023b43b13ae1000b148750e800a668ed1d8004d29ae47dc1000bf17f26b4d60029a2fe, 0x5fc30ee7000b75736e6800a8718ee6800a84e09c1000a654c299d8b2e2414c2bb5b980015629c99d459515cb000be91f23e000284beb7cb94002a137c6f800173afa075724002e8073720005acb7e12c255c0b23706675c2, 0x3e27c4004e69c9740004e69cf73c004e39caab673000aa56994dc8e9ca002a948e91c002734e39caab2718004281721cc390016b2dddb1aa56f85097d6df71ee45c9b032324c5ca47d72d4e5cc43ae0a24dcdb9d71c005a8, 0xb596c6dddc787374e0f97d6df752dfdc209612a8adc3b237291ea1e89d71c000c743c878005c8b936064c5cab96a711f5cc43ae0a24dcdb9d750005d214307ee9800ba2236e9000b114c84688d00173ee81f1ba2002c82e5, 0x9312314e5da000a48f0a5b87b764002140b90f61e8005fc96d2d8005ca784f08005589a61cdd8001641729e6bae002c5d322c859000532b14726eb000b74f5deb800a82f5deb8002463fea6baebaa0004e2e31fe3fc00552, 0x8d8002ee5ddbbd77c005a65372faef0005eebe8be5dd00162e9997abb80017854438f685755481fb536a3552baaf5eda5d62c96fc25d91bb774c5dddb000bf45d8bb00175edebd02fb729b7dd8b8531e8adc3bb376aed800, 0xa9b51815d40aa571eeddb5bbf722e4d91919262f0de2bc7792dc5e5b7aec4bedd46df71c005d317779400575003790002fc5fc982f180091b26551de20014fef04989196e245c975457840053f057502365e00000dc2e46c, 0xbd16ec0053fb6b77ee4de6919262f0db8bc578ef25e80016b2d8dbbbcd6ec005b4bac592f35e7001746edde6000732ea5db000234b3b6fba8002c5d322ce59c00532b14730e60005e1676d1d4438f685755480f54fea60fd, 0xab356eaf55dbda002ab81ebd8002c0d76bd60017353409c1380003b09f65a40dea00012545c819020017403b076000469676117a4005d12cf7a0005d139971c002f0b3b68ea25a1a901ea9fd4ca8c0aea05c7bcf6eeeadc8, 0xb5979ee3d52a6d55622dbc09d706afdebbdb5eaf757c7777bca02347bd160ab217a117c000509a1141d68d0800031d0ba170014c0ab1560014c0a01400015e2f7def0015fa6b5ef001744f4dee0014c8f49e90017b2ab81d, 0xa6d556e95c7bd17a6f55f00792323884e6f957d4d5ed91b266f7264be37c0005a1b8b08c79843380c2af88005ee700e00005cebe8218430016a0798f3000bf9322640000dc2e4718e200173afa0780f0005915376d6efde6, 0x6f88d54d28c9452366b2904d72166aa7cbee0017eafc4f89f000049517216428005f48d51a8000dc13a1cdf60017d21cc1f0797d40041f8737caf9df4001742e7aacbe60005097d6117c8005dfb6a71ed0d4c1fb536a3552, 0xbee0004e2e31f83f00054ca9b6d6efd46bea3f6a9536aab6454ddf77636f8885bc179762e0dbdabf7aefc5edaf4502be3bbbde8d216c5840685e845be0014c901a03001640639cabf0002c8ddfbea284bedf20797da464c6, 0xbed231be29a944f5efe5fd0016a89fdfc001549d8c2622175a25dfb0003f6a6db4bf2eb85cdac8a37e800545a9b072fc800b62592eadf000071ed0d4c1fb536a3552b6b77ef85f5b7d79427df2610ec6fbdbe0003f07dce5, 0x16811d5fe000be91d23a0017c2fd5fd00163d0e5fa00167ef8000bbf7c2df000a7f5307ed4da8c0aea007aa90bc2a22eab3b684e3da3b496eedf5f0bf57f6dd800bfb79ef33aeb597f400552bf77f6fe8002fa286f903c, 0x1812e2e02c0a0001b85c8ed8100044984780b01800c04750ead16c040017cd8f3aa7540059018e750ea000a65628e9e02000bf531a630017d7005c7bd31141e6010011c61cdc7c00002d40d41a8002f1d6abfb7fadfdff, 0xc16002dadb4bab828005aa27d8240009c27c4f8005ba5f782000036a86bed7d8002463f4da33b1f659cbebb1c0e002c733b6760014dd91bfe35300a63c0781703dff00010f030d415cc2b038005f42b8570005eebe8c3e06, 0x92d7fe50e07c1d83efee11b6b82adfdc0bfe002f4e01c21844005e509f7c9843b1bef8400003606ebbf07800ad5536a3552c11827055e9c038345e308c1c002fbaffc178305e60d00174e0fce32fc2897560c00163aa0b2d, 0x24d85c00615b68eba0e5ac17314650e0fc2d854002fd17185800552c1d7eefadf2c298540061353764427e1400013ec8e1299b5dae0e130015e2bd612c24002bdcc9c24002f3de675d6b3070001fb536a3552ad4a6ec8ca0, 0xbfe3f6a6d46aa583ed8619be57a700e117638489592abd723f0c800a684a8950005f82709592b0016c2ff8fda9b51aa95b5b6982b0ac1cb582e70be18c0e90ee0e00c32002d02434860017d2434860021344bb8f86000534, 0xb154c69c5310014cec5531a6f4c4000bb25587b0f800a8568974e1e0015d6c8d9591f874005d74bea6a1a61c0008502e4348680029a2fe4be97c0061b91b86c000fdc0eec64492bc36001358bc62786800088044c4d89800, 0x3a0002c82e540e81c004db9a8b45594d0c48002d85381bd4f2ce6230014f31153c0016429de220018869e53c0016429e53c00164310d3dc4200063848a7d88400538c414e000542a7588000537a70002a1531a734dc00533, 0xc4c8f91dcf6c0b45d41dff000bf57e28350600227428c0589800581c2f85b0f625001867045ff1fb536a3552be57a700e1abf6ec70ddf72564430e308c3b6f247e1f2553126662346989216c5840e742846190014cac51d0, 0xe136d3da0787b89c005345fc9ed3d80009f86709576c32002b504f09d84e48abe0e13330c800bf771ef3c4b75d6b2fd800b1ab9c380700013330004fc2a0007ed4da8d54affe19b6b6d3056158396b05ce18c0f896e0e00, 0xc5d23f17800adaab7170005ceb9831e2d00128025c348d975b16000ad55b315800b658a65062a00163573865c52002a65be1fb536a3552bff8541e0700dd7eedae0109f647094c4537866f5a90b8336e6be275a18a0004c6, 0xbe009319000b214cac52f918f63c120240018c627c4f00167aa8da9c62002a917d14364ae04cb75c0f2da1646118c00041c88575b14000a7f532a6d46057502dddbec518aab562bc598b6e4e2f097072dfdd6b76002c8d95, 0x8520028450d40eb421ee34000bf12ca5900127e44e29c5d8af18000c5154afd97d1438c244c29b69758b25e7c02dbd845f6c669ac1e02a0110a40058db1e0a8150005fabf13563300125644baeb598991e42989f8ca14800, 0x8b3844006318b3164002e331a6340053fa800aea354ca9a3f6ddc29b938b24f87aad564af0cc351c96642e344658d4005334648c800552a6d556fd8a12fb8a21484bb238c2b5592b816e261bae51c964b2634aaf70ada36f, 0x575029fd52a8d532a68fdb770a6daddfc6b80708c9fc6d80f02843c0cc28575a1c6f7f99fc290016399fb3f0016812be37000be92ba570012264aa62c6c0017e2624c400300a9bb2564427df2bd3845d8e0f5d44430418d, 0x8781985611a2b55ee18c2a10fd96022fa1742a3aa7cc720001b85c8eb1d4000c745e8bc002fd18430800495c6d80f02843c0cc2b08bf615d8d71bd1ac70002f8231c6a002c7a3146200021dbb61584400588a662b2dd800, 0xc176b31f6179579053163a00123f2064100098655ca3c7eade54640000bf17f284c7e0029a2614c2001fdbef4e98f8005345fc9d13a000a86fedfd8005cd4d02be3d00162e99985c780028ad175078ec005bb1854571d000, 0x662cc4005b0b436b30be3ec8a0002663d6274386d643c880015c07663190c00088044c618c0005d01d83b000b103686d0009332a15d6420002717e131262002d860fb4377f1cc98c0b7fb1d63bc78c282663dc34cee46df7, 0x4c5924005759592b00058d5ce213240005d0bf42c647001686ef82ba814fe4c5fec8d293215c64c973a55b17c8a13305b3bbef91800088044c5d8b8000574fd31283c7e4c67b49995190b20ab7a5391322b31c8c002c7541, 0x425938005a279af340058ba645c7268007052ac6aa62627930005881aa3540062104388a9be20c960029809cb16b8d7b8210420017458d5f22214da150c87a1a586400144d5bcf89eeaff25000b42cee46df7c1791655e41, 0x672ce4002e60ea1d40061cc8b93f1f931663940004a462f90ae764f0016c2efe01c7013323e3dc917caf4e1aa2b2b324e1cbfd2ae51cad91898b1f931c9419247da4254a9325bb196f930a7adfc9af368964ec92002c82e5, 0xca8002c453212b94c005342604c0004ab91ea7329000a7f232a002bc076c300a625078fc98c8fa2a1b8955dabe57a589bb19462e8a787562cc299ce51137935dbe510016a17289b136002d00b5ca2002d40b516a002c7541, 0xbbd548d19a2925960d29c5a5a68c001c438b510e28005c6714e28005c6710e20005ee694d2800a5d4bd6fe5800162cd11a2000b8cd19a300162cce657000270a86560012ee55e54c7ad3f2a800110d3da7800bad6d0b2370, 0xcbe0015d4b496eb7b2f0000575029fccd0f59772e800aa56d0b25f2bd375a7fde2cb59720fe1a98f338f0a5b5450f67c2c7cba002a2e5bca997000588a662972d80039f966a6b70cb4002c453211d9640052ba54b7cd2800, 0xb114cc590b20000aea053fbad1b2c8d15949232efdb5aa4c232b9a367c1d4d2e5dcbd44b2fadfa8f981c238570a00325da4a9c71ea26612cc229c2b85001625c2b85000be4f4661001509c238400162072660001256522b8, 0x4c468c0053f91954aa002b8536d69b555bbf8071d603c7191b24db0c6583ee0e519492ad8be52b8d768980ba1858ce8ad91ca7955dab4fcace1438491cc369325b7ccae68d9f07534ae105965d76e68c00588a6426b2e800, 0xa242cced800b74bb5c2800a871a176800b4550ac82e506c0ded45415f4bbc5b2ed3b6ba5dac6329eade97d127d8b7c5a52c3b600063a224440029fd400570a6daddfaa58071c536aab8eb01e46c93942e09a3bfd23727e41, 0x12e25c00514a2f4696d4630004c29c61e6b34f0615ac6f94572b91c7f4e1400530b144708e000a84d65ac800c114fea002bc0298941e3f26323e8a84e4c2c4e518ba0eac59853011b59371e657b58fe10ea22b9a76d5bb85, 0x165691c264bcc6002c5d3331462800651cc2d3f310005f285728800b74fb1f6000a82fb1f6000c5722eb76490016ab236460015c0aa6460016a8aa63a000270aa15400194e8ac6312e842ce5a4c971a0002f9420840002f9, 0x3b72ad8ba6117523c95b85c8c2badde3b3b60018bc68a7f50015e0191f8cec8cabb8d292e0e6376aaeb1d646b9b33a7c64944198ade5a4b9592f23000b1e88110000949962a053f957719dae3ac8d95b24b397d99883a98a, 0x5d021843000a7f50015e01c7076f0e64f4c4a0f1f931a2b26654642662ade94dac6e039dcda21c8cfe05d65761476c0063172791800022726e4c0058a44288400631736e6c00022736e6c005a81ce39c0053fa800af00e38, 0xc881d5859a2cc8ccad66657f087722000c6399732800044e6732800b1d505993320014c2c5909cc80031ee47a1d9116fcf6a1f9232200009986a46e3dc8f4fd3163f6272a3212b7a5343b220da9ecc6324086a1f98c0058d, 0x3ec883f8cd0002ef9dbc8f8f65653fa800af0084cc358231c5ebc399131992baf15eb0960baf81eb335acbdf925f7a5a5208d242e67000bf52d25a000afeb866600198e5204cc352355d658c8573b23d150574fd898da, 0xc977f2ce4b71ea3d4005ac627456f4e6992f9af35648c7995ee6c987f0adf36222a24a91cc2b81b54b33480098ca4a6a2b253337f360007f4c2b3566b001636c7831cd4000325a4c977f2ce48c54837a5bcce574ae289669, 0x4f69f519507cde0017e2fe4fa9f400123cb6dc337000c119b67bab77d99605a52c1680017d0b4168000218429ed9b4002e8084108005426c19a40048f9472b2f4df2b599a1d8e3acd33da7be4856f2b7255120c8b7ed2318, 0x6142d0001a3a7f50015c29b6b77ea9601c7076c26647c7b7caf4e1accf2ae51a62c7e4c73187591ec4c5d0f5cd24a9d8b2129ed7c6d0b4cdea929652d5702d00048ccd99bea5e6f0016d2eb66e91b31d491e1bb30b61edbf, 0xbbf6d61482ba814fea9536aab8045a29bb2213ef49a34c72b2e34b0bc6fbed65d6c72c85841281742edb08b4001689b0b610003ecb3b21c7200301e0508781b1cb0ac1e2b8d1800bbf6d415d40a7e68c5a603c0a10f030ae, 0x11b9d33a80039859db9e7400196f38cfca978233967300168054672000be97383fce39c4002e8a676201f0a59fb9c40002ba7f9baa3cfca979c338000a8b98db86671519c0005a81502a0005a2a82bd7338005d00fb31800, 0x22073190e710002d2efdb58520aea053faa583f0f608cc79c5b8675ca8dfad6678a2b25b3ce77caea6d0eb017e41331b3212564ab2248fc39910000367559e4006476024c33bdc3cf00033b11c6ef9dc00530b164173b000, 0xcf80004434b696002dab01c7b2b14dd15bbf54aa3cf6cb79d5bf6576f79ec5de7cc259a6f5e7b0001305db21c244ac955eb91f9f0005dfb6b8033d869cf6001738690d2002a95f2bd39ea0fda5cdd9ec00639ce2fcb3d000, 0x20e41c0009c5c641883000b6b77c5a670bacc0722647c88002dab01c7b2b14dd15c882d2efc290575029fd52cf61eb31da3c119473e600cf41c33f6576fd96f394fca9791000589cfb9f80028b8279f40004cbd2c85a592b, 0x1858789a800a2b70c61130c3c42c005dfb6b0a69f8b4ce6df815e4420d9de8ad17cf041c4eda41900017ed8e5f8bf844049a6363d7cd420916410aae426cb84642e226abd29cae924842e9d09d5d8bae9f53da76274002f7, 0x1aad6190df626cb871eb85b038714dc95c9e4d8004ac537256524abc85871708002164c6345cea7f9cc15d4018591c9ae0fc1198f0a87026d2554dd81b2328c27875862d3af1e4e9504d80063ab2f2af27e1c26c0033b930, 0xc8f1a1918bf0016b339d155c235591b7bc72133000690e12627b07acc722e62e08430a457147517e2fc00037750b880058f43086000532b10254e9ae100162a9958b3a65c5bb9d300173b385ac0574ff39e75a804c485940, 0x646b90415c31aadef1ce570ce1a575ccc0f4bb0005895d2bac0028b830ba4002e80ce19c002e75cc20841000b1aba041ae4000b8464468a34b6c9b000b50b944c0c80016d6ef8b4ce16b2eb4290575029fd521904d85fa83, 0xa7200171ae52f25e4002f9b1e770ee000919318dbc0070a85a56d085194c40055210570f2bae48520aea053fbec19c34cc6999800db87a17925c04385055001d400042c86284d0d5a0e140058a42c858002f736e6dc00136, 0xa7f500158bfc0b6d6ef8b4ce16b2a9429ce79d6eb2ec6fcc0572082b8674f2bc336f6ea338b21cf44ac5e531a72a6ef1d8167778a519c056f2a1760006277a5a59dcb3e36328da42f386b1cb216765112fb0191e20895669, 0x562ff02db5bbe2d3385acce775a14d525d945570c3364620b244ac536ea1bf2eb1aa1e9bde390d38545a000c9020aa9675bbf6d72bb7b7517d834e00a622f02782a010ea0005acbad77edad52ce2c873d5312574e5d4000, 0xa62002f084bb2212a9fc98919501515979176e2f367017f8ce0fe7e2faea00049891923f295da5b72b05f8008520aea053faa54daaa8bfc0a2d176515aaf70e845c658146a85d0a58a9f31a0b40019d88e3f65d80029fd40, 0xb232624641f2fa8fb3f60355b23f295da5072b33c00093f4ea9f6440015b24ac8993f4f69dcb792f2995e53e0012264ad6ca775b6532a7a7a0014fd6da7600244c95b658a6bad31a734e8004b7968ada9c800b22a79534a5, 0x950aa6e752fcd29011094f76ee632e8b40014cd20240001262ed1bdb95a04002f737a6f4004ac96171b40000c06baf0367f0016464c48cc899e319c8fca576a56283c079f3036780016273dabf5d39f0002fd5f89d73d800, 0xd04002a002b852ea05a53fc510c739e54cf0002e3de87e4ea0004290575029fd52b6b77c5a5c99192631607abc212c2559175125edc5e6ce19e2f1d97b8178b3fe8050698e31c1f2fa8f9fc21d7f59dae664dd0328d5bcb9, 0x44314b43800aea00f4400085354aa002bd06ea05a53fd0b6c4b268675afcae1673cc6e5f046870000ddcbb970003ecb397d75ba1800540056ea33841f2fb709fc6850015aaf26840003ec883f2d060031504b0955ab15e2f, 0xd0a00015d40a7e12c254ac94770f43c98c0b8a541d6a957a240053fd041eaa002bc01a1f14c97916a8b43800a7fa083d04bb230a6a9540057a0dd4600169a12dc687b682e7445e2b2f7015be8675b2e5f923e55287697a40, 0x44145652cb09317091daa9bc62e714dac8518c247e5f96cb8729e4d57088b45e8c6c290072bd86f399346800a5f4b16f68c000bb098e8b00125e8d5b8b85a28005400570a5d40b4aa56d2eb164ce1a160fd15a345f550e7e, 0xa800ae148b40f5a26e304bb23a1746e63d1d67325da313b9cc2551594b2c170876bc78c32fab8d172d343e057998f4a7b3965793b43800428f31e6000b47822a760fd1c00025d91d04129d460083e5f73f3f255ba2950aa2, 0xc9b9c0b268717e002d8ddc75fa1c000b48520aea053faa59e025e82d136443d5c6d0ba3739e63c11a3b07d9cd0fa3f14db89306f748b975422e6cbe88d0a003482eb185a440058971fa4000497916a8747800a7f9e341552, 0x51703a070000f5a145a4290575029fa63d1f816d9629b717845fd97b80a873faebce798f03654b47674b99be75f18d760bf000b8cdf1be0001eaf0d3f919606a002bc0ba1719c29c61a232948f17f9f05cddaa2d9fc83606, 0x53971702602d2800253497573a4c002db5071fb02c33c0d809fb69200012545c7e8fc003428b40575003d0bfb22a6c25db2c5178746c97cc78b4b22dbb472ae4aa10ccd0cf24a6191e2fc006898f951746800b1303b44800, 0x17e002695725633434d800adb5be44d70ae3a6800696d31a640056ab8333655ca492ba555caba91f4bd336978ffa60000495171fe3f800a669234b8005f899933000ad525d6dcab92ba56b848fc93a5800261d29a54004cc, 0x6e6441d6a63a2ab851de87d3c0034ce9cc3c4ab4e800142235d6e9c0002ef4969900028446c1bd24003428b48520aea053f17f51f4162ac598a2b562bc5b9cf2a6929572924ae93d338cd31e8f54323f02e9a539a6e632c6, 0xa68995328009692d95ce9f0014ff1556ad0ba0aa002b8522d314673ca82fe8aae18678db1662d9ed51f19c8f4c328e55cad0eb8fc98e489efa795be9f7dece6d63bb29f8ead869e0011f344923d3e002a9675b625934369d, 0x91e984954ab75a4c51de87d3c0005fd15d0a2d21482ba814ff4162ac593db1462dce795170c33d3d3334c497916a8b4c000ad570666cc49998db15cf6a8fa634fe3f4c4ade47d12d2a99656aa2d35a6d66c7fa5fa5f4c000, 0xf5a7ac0d91959a0319ea0c53786ed5e391e2fc00591c67606b55e492f22ee0e3091e98702aa298d9b1494c7d400034c07a17f457428b48520aea053faa4a6c25db2c5178746e73cc78b6d8964ceab86d1c3313b8db33649, 0x9783e4b2323d400004e2e31f23e4005400574fe0e3efa8da780007ab2e13c5f8b48520aea053faa498d50e05cfebaf39e63ca968f42d9d2e667e19b73b819c74c0001422345dc26c1f98ed4afbd0a00015d40a7fa145fe98, 0xa7f232ed4a35492265bab89717064c04f17e2d015d40b690d30b0b9c1f87af160825590731e0bc076b11f618d420005f8b48520aea053f537a628acacd0178f14673cc795170da3c110cc4edfdc7a4c34f6a0d300014dd75, 0xcc83632f221346c098b6a75078fc7a8f50016eb536a700150e2bea6000bab07da9ccf54411d9e899a940058b5ef4cd71afa04608c0029bba4ab7516a30c9672d264bd480006e8dec1fa8c002a294da4d554b7d4400319c8f, 0xbc770340263cfebaf399a0ca9a1738b731ea0017b9a034000236434bacc580053f9312331984f0f42fc5a429057502a9536aab70644c8fca576a518755492dd5c4b8a5ba85898a1d0a3685dea4bac59185e0f99da973818a, 0xb3e37a62b2d521aa400578bdf32abd57c65a00172d90a69506c71e624ccb4f3000c6613c5f8b48520aea053faa5a15898d41738cb146a1ce7aa00048e6979d75080009e1e85f8b48520aea053faa52324c0f553765d51316, 0xa814fea9536aab6d2eb164ce068cd1800c67a6247dc11eb2242787a17e2d21482ba814fea9536aabaa2da5d62c979d89befcd19c2f966f34712d31a61a2b2b354a1dc7913b55000cc369325d9c1aae0abb1e6b5f87acf0bb, 0xc6613c3d0bf1690a415d40a7f70647eaa91b904d1eacce798f50da3ca3aa800605c079ff030437ed80b55e18b58c8f0591f2556c356000b5447c8f800b1e47c8f800aa54daaaa3b47d456abdc398d421606ab0002fe1482b, 0x5472a3212ab96fac4000d31a583f580000de19262a90bdd0a11de184310022c24f30942f578005eebe8c21840014cd27a4f000ba2c6af90de7d03206f00181701e7fc0c10dfb60223ec8f57000ce798f3ada30c9ab400698, 0xc6760756d40c392243d68562785b12e0fd0d9c5d76ae4c745757da4c976735848c931ac6f160b251ace1323bd6971b1fca4cbeaeb2b50e6641d75a800b74f6f5a000a82f6ded8003d250359323087acc001e9280ebf59000, 0x15029fdc6c7f2932fabacad43999075d6c0031984faa56d2eb16462786b346aa3cdad40061e13a376d259cc97aa80063309e2fc5a4290575029fd52d31aaac0eadc51ad6da5d62c8c4f0d66817679b0f6980014fc1584f, 0x56e39f45d29663ad31ee3c4776ef5cc26c167b0fa1f0b48efb25e647227c000542722e44002e53e07c0002f93d87b000552d6e8ee136b33e9262d26b898ca328424f42d1635c800b5452b5c0005f27d0fa000c318991deb7, 0xd4b9ad1063c89c3d400633d315a8f848fb823d42787a17e2d21482ba814ff546ac9459007a800a800ac5a6280f5a6347d15c675aa44c8b92e13c5fc29a7f54ac0e1c945ad742b13c2d89707e86ce2ebb57373d6d90a544a4, 0xc382845e48d84fa6354000b409374c000d42c8495e6b0016b2d8bef6e1858f800017f0a415d3f09f8cf4c56a1eb9cf31e54d4368f288f50001eb4c68fa2b22e4bd6ac6613c5f8b48520aea90f5b69758b21a36277c85d0bb, 0x5ee614c3d1830e0013484ec5154b5d31317323756641d76002e90a184dae8000f5b22a6c3d0bf1690a415d40a7f54b39e63ceb952d1e08d1d947079f0d0d9aefb6a8d39ae5b982ad50002c4b88d720033a92b22122647b73, 0xb68c4d8c0dad7a001a5b503dfaf4005903de7bc000886a0d400004ec50a6f30864ba4c4c5cc8dd59903560001eb5e2f584ed516454d8bf1680aea95b4bac590d1b13be49845d44b956e0941987a2b1390eebc0014cec5afa, 0xb22a6e44ea80f42fc5a4290575029fd5209c9a6bc5ebd776d0b25e7347af2f964bb49af737c8dc83af0000f5af17ac272acb22a6e44ea80f42fc5a4290575029fd52ca3ab24bc8b54581530ca39561d5522dba22ae2966bd, 0xe1afc00605c079ff572ecc918dd98e500003d6c8a9bd7923e44d400562d35462817f0a69fd52b69758b21a3cd1afc261dbca076c0059153723d89e1a00e018f3623d7e001730710e20035ecddd7c00244cdc561af4000f5, 0xc8ec8ed22b04197bb28b553b6000443556aa00015eb7b5990a54499948adc739315074a598eb4c7b8f11ddbba1d0983b5ee3dcd41df651cc9691c8e4bd82002991ee3dc002c8a9b9121335fa64c84cc652131d8000003806, 0xb174ccc118200162506417000a2e0ba0c001500158b4d518a07ad915361e85fc29a7f54a9b555913af247ebec3957c38ded3b7aeb5bdacd0cebb286c06279c70b373c1fb053263f00e01a46e0b94997d57eb6251ae15d520, 0xd6d814d1e03cff923036ab7ed863015ac647abb1911e69e3d4005f023c4780009c23c4780026bb22a6f1b262ccd29324e509b57bef5cabb8c987214d64b6b4103c3dd6c002bc57abdf5f2f78004b4a420be3490a60b28000, 0x55fad40054f4f86e50620c000b8cdc9b9001620700e000031d0d21a001620648c900131645ac69deb1548496d5000302cf64c7a58004ccc25312f5e5092f22f4b2a29ec76c000bf1690a415d40a7e1e87ad91537aa3141db, 0xd772aeda5d62c979f1fe68be59be7be41cde0030d313c3b906bb1e6c258785de410018cc27a9bc5151ebdd52bd7ad546579d75ade844cf9aac4ed60c942c86949e16d0d9c60039e74337d751821c0832245264fab7678506, 0xa2a876e86b643daf3608009e75ef5e000aa5ad671dd0af3ad8005a7b4d5db5a800a7f500158f58522d3141dbd2d8cd4d8bfd50a8950c8c98d455636b591f9bf5d9a3cde003141dbd2daa150aa25378ce4484faa570647a61, 0xab757aaea3e000fe0e642647d0a22760247c002c598f31e0029a2584b0002a95b4bac59356641cd190400581baea6e46e1ad58003141db4c74571984f53754ae0c8f4c3aef565b4bac592d25f2c9712f266c130f13b26000, 0x17f0a69fd5253676c27e33913a5b37c97cff94131cefa2b9330e641d75add89dac70b85b4367180183f0f6af3096922464b4b1672840d331f23358a3e3b6002a9553aaacecbca3eb4b82c9592a69723eafeb3bd955c0ed59, 0x432000edd400562d3140f517f0a69fd52b2325827e33d2c98f0e9a3c075aae06abc0c10dd7671c30fdafee02c118e991c595d847d2ac6323e0007ac290575029f9dbb2325b19e964c78773fd9754276c005400562d3140f5, 0xc98000e89d0a108f80059018e744e880017e2d21482ba814fea9536aab814d1e03d75aaf0304384d861fb5c7ce96b3013235d9456ab81db874210c8e023ab0117ba1c3d42e3a8c03460017e8c01800006391d23a002c5219, 0xd8680ceec28d6faad27dac8b19c762000a64774ee800a1143103ec3000fd624184d840014de364c6a0e66612989292f5a5a57370655e5299b71930abaa26b1737cdb9aeb4103c3dd76001512ad9999bc004ef4b51d61ea3e, 0xbdd86590ec525786400552bac592276c1896fe0beec8000be928a51000a6ea904fc67b16da5d6ca8c4f630bbc7583f6380014374b2de5976312c886c6000a6f5d6b76276b30b3aec1f8eb62800c51932a923ed8496a6204f]
private def sub_c_0_1 : List Nat := [0xb8c9851f2bac8523e11513172a4895ebb082b158bcdbc683ac3811860847c00530b144608c000b103ac758005cebe8208410002e9313179578f75d800c519314de36a8f54b5dd15d89b1e6225ad8508928ec8d6f0a2d6385, 0x5fe4af0c800b596c7371db0018d931a83c8f84a525eb95771b210b962e30a3461e260c8ed65b1cdc68c000f5a8e2fc5a4290575029fe283b647d4d9a3c6d9330cc98c773db4b283c8f333094c49497ad2d2b9b832af614cd, 0x89a002d13636c60036460bd900036204ed7eeb495ec80004ac9548fd8e003095ebb83332a91db289b10276bf75a4aca2000c2a0f362000c3228446e9c84c4af2dea13b9946cfda41b051180843c90209d7d165c251000313, 0x5b6b08df0cc7ece9b65dc395a8b948634288002e32c0a35421176cb0016291722e0018c5d33a6000089d33a600184af5eca9492af215c6d940017560f5b66f975bf6c74d8c50ec943b70e8d5c6d94002dd44dd92002a1c4d, 0x3b6bb170b23d960030418d5b66f975bf6c75b2ae1d1ab8db2800602aa4bb10ebbbb596c7643f82fbb2800631899b200048992aa79d3000ca8a6cd1e05c9954b3ae129897ad2d5c12882e70b60fc3cbab63ec8b59b2a4ac9f, 0xd839e479dbb8abb28005ba8ab154005438ab154006c97f05f4d1800c98a6f2a552cea68f0294409f8cdd334bc645e6a26ca949b2e55d145d8b87661dbc4a510003af64610f66000c0b952a9536aab718412c0c854205cd57, 0xc0b0cf012e17ed7b30369728af6366800a60514a280025050302c33a2b70f015c67ed46883a10b49b2c0032175bb1365000ca954b3a944a2b3d970ecad98bb09432175bb10a2000a2aa6ea95acb627c0ede0f173896e09a3, 0xc6787415c29a7e47f39e541696b2d8dc0d3db400002b8534fc8fe73ca83d6a38bf169500a26ceb596c74f6cf0005114de54aa59d69b555d944af65ecdd9cb87663239ed91f67000a2b7b6e1a61abf23f67000ca954a9b555, 0xaaf70f4b945a117188ebb0da4b028d3f6da6ade77d0a5b781b6a4b55943d4006318cdb5000532b1476369800b75b4769000a82f7368800ca954a9b555d9980970bf6bd981b4b9457b1b3400654aa5b2f66ecb0003d767d91, 0xd9600341ba8cf4eb41e6ca00150015c291eaea05fd3fb69758b25f5ce047c000bf1690a415d40a7f54a9b5551eb51c8fe73ceb95367d81b2325827e33d2c98f0eed0d0db2b38b7317783f0f2eac1063765de3943b34a05ec, 0x305b400058982b0540028b82b054003a8b233132625a52120e1c18447cfd767800092a2e41c830003d73c552a800ae148b417f4ff0011fd956c6d6670c4b7003748f0e19cc3d663cfd68f0459dc1fb2cf8591d9a001719a7, 0xaeb646564ab53c494006cfb8154b41ba8c987c307aead979f9f96d5dac4945bb6774f8e91f3a676545760984cf2e186a8b70000d9d3ba7001689b3b670010e2096c32d9b580058ba645b0b60004b4a4368634daa00241c15, 0x43d70f6b800a814ff66e1d69798f19608d9e003403a624aa7ae34a4c85b34000f5cf154aa002b8522d05fd3fc0047f655b1b599c3128b9ce77003707007923e48ecdd9e2de4b3a774ce9c0059192c4954f5c6949909d3800, 0xd956c6d6670c4a2e739dc0751b3cf860f5d582331ed755b8bb65e2b7e42df6c3a653d29255e42b8c2dc0060fa2b3db60a3bcf315479ed800123da5aac2f268d9ded7a2bb076c657dae001fd54689d0991ded800067dfd21d, 0xd06ea339ba716f644f860fc3cbab04663c993112d43847cfd4b616fa118d2d22d00fe570dc334b3837c7730416e002d40df1be002c7541668cd0002f73706e0002e75cc1fc3f80074e3d73c552a800ae148b417f4ff0011f, 0xbe44788f000b96d4532b10240474ff1ea0005fe5a1dc00172d909fd3e8ff8bf001641729ff16e0021482ba814fea90b417e3d7003a823fb2ad60b783f89b5beabc0b8ec5a000aa550015c291682fc7ad3fc0047f65678, 0x3b1b6c002fddb32914dca592c9cb6d0005fabf97e28951544b6c8005fbb5d4dca592c9cb6c0005f925652271dae0002e0375f4bddfb476303b3c004517f76873c0006e03b9d3e700003d44791fb3969325ba7000be50111f, 0xae8363b43eb6c73a1f000a6762dfb44a30a98000532b10bf57f2fcd9f45f6d6db12a8724aa754ed3dd0e0005fabf97e2f75f563c1b822d9fb6ab529b92d2be582754c13d63e9812f8dddfd0a7438bb90e000b154ca25424, 0xb9d7d541b1c0fd2732fdb8002a0d8e5f4b9d7e2fd95d2924aaba91b2659783f9ec9d55fab8945b6b6d0005ccb9e88ade550aae8743e53a1e647cc2518b0669cd89e2a4d4c2cba3bb68005345ccb96c80370b8852c5532, 0x186ddce9985856f70002e75f4bdec7049b50bfac783704562a995345ccb96c8541a6762d7e09c9519627b03f303b7197af63fe2413b1249f53cd802ee490738fc85741bb75fb3dc30a4d2126de0014cec42fa13c2825f6dd, 0x6ebfad40f5b6c5a0e74766ee30f6f8005fb4c97d2e7b1d68824ae506e08aa0d8aa60bf04e543b1ebe57f5a8a6762e4aabfb6c738c04a4cb09207aa759500ff6e32f600bd57b201498491776dd7b84849a1638af2e8e5a60, 0x219304878005f8bf42e532a6762d7f037b154c2d42faa8631ec84a492b45f6d658951b793aabf1eb6d9241ce3f2f721f6df8ed2acb890530a30dae3b77564845b6dd8afb80e50b60014ca999f94910ab70000b1762a9905c, 0x5ccb9d7f5a8a6762c24848a6831d7d2f794aa6e571ce3014468b92129c4d13005795743831a9a5bc2da540c36ee615772f424c436293ef2f89800058f13849087c52140bb800037044be97739995c28050000b1f62a9810f, 0x4ec73a7f18114addc4c0009ed3d4c01ce000bf17ed8aa654cec458ba614d1732feb5145d3aabf5703d6db511300738fca60732254563b720afd82b8c3a1d4496f1800014c299d8b6ee74c8298576ee6400532b154c17e09c, 0x43800299afa5eeb96d4532b1145ce7ecf1302b106cf6302ddc4808e9fc260002fc5eebe97e83706c9d67a9816ee29c5eaef41a000e7ecfdb08736d898130002d42e5b20bf57f2fc5f4bde99d8839e26106cac53725652275, 0xaf2b14dc95948738c018117f3cc529f93fee667b8c313400299d88a6562d7eae85cf636c5530a2e260b890530aedf6d9d83f2268bb5b617eafe4ad6a5375d65e4a595e16c32a1c8a4f608609a000be97bd33b105f04f30b, 0x894614720005ccb9d72d90a836397f5a8a6762c2484818f4d17d2f717f2ba8b9cf0af2ae798635347fd97cf7186390c2aee5e8434934527e25f072000b10de5bb8e41c80029a2e65f4bde99d88a64b96c82feb5145ce789a, 0x30bb6f6c47618d1488690c3927f1df89800163d7cc2a8a472c868005d0b9d7bd33b10bf57d03706c6041f85b2f82790e30918c29d778c60014c2c52fc138b9d7d2f7a6762c4d12121345e4aca439c6009a15007e60472098, 0x5c226925d10880a24720000b80dd7e2fd9eb1d93a89a0016897cd33130922db0bf57e80a4aaf153692a528980014d1732e7b1b4cec585c06f4c2c5532b4545ce789a2124847256a5375d65e4a592d2b2578570ca260b8905, 0x5e8bd8a993ddb8724002f918f6414da158567284539431c002c72f75f5506d117c612cf44f98e5ea60000511a54b7893000a68b9aa0da25eebe6a18365f41710a2fc5fb45ce7ca592d2b1250575eabc4c71fc404be07a96a, 0x5cf4c299d8b42968ac789c18f6404c51739e3914dc959492b924e58574a28932df5714ae7b0bf9eeb790903f30229570c400ae30e55cf36eeea831a9a20a614c018e5e47249245321e729d78e4000b9d73048a821254d063, 0x90852d10e413145ce7cf692c2fc1f98153629570c959492bb2c2ba51449a7badfa56b79094400ae30e55b77732ea831a9a30a540c00b685472a29394244224452f4982bc89f863000bf172afa5ef6202e5345fd6a01b2e6, 0xdb0a2533d29a58a215b52f910aed54866826ce8cd06500163d7c8c7b2112a121da3b34ac52800b174cac45172e225767a0d12a0024aca4cb0ae093089000be97bafc5ca1729a2feb500d9732e7a6762c4e59018f4cac4049, 0xae002c7ae8b1b4d1732e75f4bde99d8839e0c442083a2e260720631135a94dd759795de52cac95f54a480571340fcc08950cbb3c5b6d815829418800d9e8345b000b1ab9e99d8b5f8bf57f5345cca2d7b8650ae614ce0a5, 0x5f40fc1f800a214444c0a5000bf57e289130000328840c7444318005f492c420005f8bf699d8839e2544d517d9e2db6c2751592554dca50c61944180014bb6c328005f41710a5a249692a202f13f818c001235c16da7aabf, 0x5375d65e57795f54a48629cae2b1f90c6a523915b52f910aed54829cface8828c6000bdccd105000b98638290520029a2fe510390005524422d8630c3cc8edc63000b174c8bb0c300114aeb5a575e2d8002fd4ce2b0002e7, 0x6ee20c7a88f12b550e3d51b1954052800a870204a800b50b944808300145ce789a12a20f3b63c0c6294420c694aa6e4aca4112afc82db676e43c31800a647e487800138bf09a105000294426d8a2f8f33b2e007e2625256a, 0x14c0a714e00163aa0b372e20028b8570c6a08528c6b6da5c44a9b94b2be5824a24999c985a947567cb897621c3180009c21c438000368a85d8005a27b45c400048b44bcc9200057e47e4ada353692a528c600073f1e5bb, 0x96154a48629bc795f5033a0d765827c0badb9ee61a8e51e66a694db23ea554c5a49beaad563399905485b9712a40007acc531d6586ab0c3340004402263c638002e80d61ac004959482255fab8b6d44887aba76e5c4a7181, 0x5ee718e30005ee66ccd8005c00feb529baeb2f257cb0c52cf2ee9643330a8e51ce3b0bb7699d9cb14a4fc800b2031cec9d9000b94ff1d8000be9271ce001639a39ca000b8ccc99900145f3b181ad4a6eb5d759795de52caf, 0x52aa60db5259be6f1564d79b87f906c142a40029a27e41a0029a2773fc002c59bc378002c59b636c0017003f0c6a08e79523f3256524ae302ae098512b5eae96f59e932256cfa9a38e66ce30d41ece10a9000b503d87b000, 0x4247e400530b1448509000a66ba01b24807d19c1f000ad4a6f14d759792c3505e37df75ad2b233f200031a82a2e0fd70152a2144653ab892b5a94d9f9c535d65e5779619daa9490d4195d5333a98765827a8e51f34a86cdb, 0x50545ce79529313d55fdb62467e73b130b5e492cf66349967c7b4a48cd5a94de29aeb2f19e5dd2c9b82155293b23d8002b8a234487b2ba5bd2644aa9a1a871ccd9c67083d8002bfb6c48f3d9cf3f32904498157043c1f3b7, 0xcc7306d1e6118c00173ae610a18c00057a2e73c318c6958a6e4aca4112afd5c0f5b6d4468769721eb7a895ce6eee673b63c4259581f30707c00031857a2e73d410a518c3db26ae11063d447895aa871ea8d8caa031800063, 0x14cec558ba61548c299c75e4307bbf81ee0032fd6a0af45d5c2a69eb30c1fa8e67866b2b8f60016d87ad1707c4725629b92b29257089956ae34b90fc5b446870635bcd3995d1220b958635bbb9d09063000536c5d83db4, 0x65621c31952c538b65b0870019454db1769e228a9000b1ab9c43887000ede121051ee0007ad1707c4702b9cfaeb2f2bbca595f54a4821dcbf5ab14ea01ec3df31876b47944fe10c1ec000443572180019e309b696d47b8f7, 0x81c21c0055253799ed1da9ca383da7952bac2306ab922a400172da8118230005173038f2ddb10302002db0f5a2e0f88e057537256524ae112ae34b90fa223df1e5bb6200ff31924ccf68eaa5a9a8983ea7d4eb18085b6656, 0xc52877500c614e29b0783e000be8538a700145e7a83f67863b2b8d56e63180051707c4702b9cf1eb6d8630f653621e4aca495c2272fa82cf7a5c87ed9a24aea4ca9a9775490e981cc799ed1952aa88eb1484ba8907aa7966, 0x3020014dd759783e6ee16475e5980029baeb2f2a956a238875b98f62ce5f6fd392b696d5d7c1bb805480002273e3d800088044c686300014e29b0788700015e8b83139e0f8ea91c10eafc8fc959eb68eb529baeb2f257d52, 0xaeb5de484bcaa55a82bd1739eafc3d11f9eb68c4398eb763546304f2a40eccd6762806707c964ce9771d6952000cf1fd5b83380014dd759795a8b3181b696d4c299a000a6ebacbcaa4ebee05a588306ce6185000dc184db8, 0x95723f2a34f38c770ce0d5b3f3398ba9d1a9264e3000949255a79dc3f6672cfb4e99c1a94eb13932350e30005cc1a8350005ca804ce00007c15e8b83139f5a94dd6baeb5de482a1adb65d5f91f2a53d6d1ae110e5480029b, 0x3b85e0bc99cb3e7f24c9981f5631918d3cec4718becfb9c5e0002f71f43e8002f73306600058e67a7f0000f592a73e5dcab91f951a79782f2672a24ce53a9a4e567d33e7e4002e35f25e0bc00091c73c7aae192b5d65e4b5, 0xdc1805ddcadb4524000bf0a6b14d443f953ccc0fab1885445b171aa3c589392c3c0a4a9cca438002c754165e85400629aa871ea8d9eaa163045b176e16ec6addd8a6e490ea01000be44588b0012b94d62992b45ce7b4f, 0x7242690e89a00123837248b1822d8bb131aa9200006e2ca6999d248000bdcd31a6001640b296500054a5729ac5273e8b85792aafc7aae1b6d9ef2fca407c0c4bc5f8402870e72baaa34bacf13fd2f67d246ddd4db450921c, 0x54a5762939f45c2bc9557e3d570e5f07c0c5509c6cc426ad189a0000c4a91cfa2e15e4aabf1eab8657629cbe0f9509c6cc569262a9191d9ef31a4c3f2a68bc21cbf131900d44a9e922650b79327f0cc58c116c5c6adce, 0xc4208711537c40084003171aac49c902a3f20017cd8f39672c004aec5273e8bae192ad3cee17933967ed4d5127ec8f3b11c62025767dce38c003149cf92aafc7aae1cbf314e32c552336596d7697723f2a2ac69f338ce178, 0x2f0000a94aec5273e8b85792aafc7aae107c0c550d91cc40867182100054a5762939f45c2bc9557e3d57083e0632384d17804398abad77920268004aec532555f8f5cf615e8b9cfb4769331a4c38c72d00d44a9e7e445d8c, 0x4331562978c66922a25542f3546a867dcced3cd424c39739d00821000b8cd41a80018cea7ecb438920002e3438870002fc5faa2d5fa7536704d0e00095d8a4e7d170af2555f8f55c39eec8b2dcc55dad1da497798f2a1c6, 0x4c0003024754c2938e843a49c0017ea8049c002991f53ea00299a4448800291525a50b7125800aa85e4cdd5169f54025c0e2f00007ac9539f8b54d4c1945950ce34f134000e7d170ae54a4aabf1eab873dcae07c0c71489a, 0xb92938005302764ec005438049dc00495ae15b245d6e91d45d0e9100e16d9221f59a273c7ae75b22b86574bb95723e4f6545582de6d4a25249f4bc50b49c0fd302672fa52dd9a4e0014c0a594b00163aa0b334ce002c7342, 0x93c2de51570ad922eb748f07ca873dca49a2ac16bcd049693a6ccdf524a666d4f15972da90aa549c002db2443eb2b8e7d171eab86c889a9779524f0b79445e24ad70ad922eb748f91d9d43824e5589dc7d97d7664ed90bad, 0x8c0017404607c0028b83139e15c1f15292b2bb2fe7b57e3d6b82e10435b245d6e5436444d4bb91f27b2a0b79445e2a224e58b3c54920c9a1361582ac9c2a668faa45552d81080004254a4aabf06215e571cfa2e3d57089a, 0xca872e5dd7553598ad1da4c9763045b17b763c57560fc3c636d4d51b3cdc09eddd8a647198dce08e4142b963d2e43c7ba4e00196295e4e5bc548b180042817220152000270b1857000f619869707c11a96847000b9d7d047, 0xaef6532a57969f24714a7e001626571cfa2e0845f923cb6b8418e2949cd3cee65140167ed24c5b5392d62a91aa36327793f1a60fce330025a9380009c5f84b4968005f280100000b132bb14ca439f45c108bf24796d70831, 0x5fca153f0005f27dcfb80095d290e7d170422fc91e5b5c20c550a4ead922eb6a005732393f67597b951a7e2db9212e48cb65111fd24c278568ed2700039e48f2de755c2a0132e58837b811da88000bf17f28a500002bacbc, 0x9a149681aa6c66a328fcd7a00a25455204fcb2cf8e759cebb4002140b90f165800574aa246a8a000912d19cf24796d70aac54939e6dd2bceab3f4b90fa409fa12c2120a8f542bb72bea24005302be57c005a279ea1400534, 0x24796f3aae1adaa864504b5dd3355426bcb106f7023b5e20025b1cf24796f3aae116eaea44658d2fb823fa3b4cb06d7700040073e8b82117e48f2dae10635d6bb29b9492b95ce2d534d3f2a4c1cc584950cd252eac4fba98, 0x51000262d6d5db5beb95715da00176d6a5375aec8aa19a55b54acd05da00176a0039f45c108bf24796d708319492ba5dab9aa59533ab4fc53726b64b65e334247ab19a4a864504b5dd33552a69cb106f7023b5da000e78bf, 0x51123d53af15100024504bb938a70957639e2fc91e5b9c79d570a885735c24f2f216f33678a6959906f2c23bdc0a200048a537316b649eadc2de47ca299b3c5562929b0bc80048ac255da718bf96cbb9444cd8fea974be58, 0x69f946d264bb18772cfda9aa25e6574a4adcaa2b665827e34f4bb2362f9d88e2f212abcc00517b7773978af20012928b8f78499d88e6d7d9ebc4001cf0422fc91e5b49d22b09576977952622c59c72ba52517c53726b62ed, 0x4281721fa88001640fb1f600073e8b82117e48f2dae10632925724e91531271e1258b5da5dcabca8a21a79dc2f2800fd99cb3f5c262ccd5e723d4eaac9333306a03f62e7e5849cab77696eee7675e93800589a2e48f2dae1, 0x94873d708b757467279e58d2e43d78a82950a6a5de5469fb82e4af30018f2ddb105da00010a4ead4a6eb5d75aef646ca49d5435e45bd6d5dab15474f09a13554aad040e9ee6f4ef3ecaba8228850c938002fd5f8a1943000, 0x94873e8b923cb6b8588676caec1c96e565eb776e4b3a69e13d0067d5ec0028be5b246bb6574a439eb87703afcb0a00932dfa5658f272de504cad7a4ab0d63eb16b3a5ea0010a3ce5e80028b8bfcb648e7b03f5db2594dcae, 0x39eb867baf6ca92f65ddb2cc472d4d5a3b4992ec608b62e6046adcebba3e9c921543a4b72b6cf08f9d97b000a2f96c9183f5daa6e571cf5c2bdae72f8b9212e0eaf6001290e7b4fca27eed1b4e5e42101f5115f0002c4cae, 0x17e48f2dae15ecbd72a4bdb65988e5da43f392c45d8c5ea0028be5b2460fd76a9b95d290e7ae1634d3d7c1dc620c5ecfe76cafb7583af5cacbd40029bc5b72425cab83aa098d000b1345c5fe5b2473d81faed92ca6e574a4, 0x9ed2581fa9b5dabce7baf65f0ab57ad529cf3925da9daedaf2bca4e000a6e521cfa2e2fc91e5b5c384a66d765512af2c282d2e43d78af8000bce7bc965372397accdc255da55c8f53abd8005895e73de4b29b9ec0fce7d17, 0xca95a976ee0bb96d4c0a4e0000c4e7d170422ff2d92349d2567ad6a5375ac1fd7597925ac8c9d31d54b2a2a116e3573ad97adb284634c3bc613d4728f9a53c286a955689f26f83c83720d190210000845f923cb745c18a4e, 0x4f6ab94450450cbcc001cf17e48d4dd7597996f2a591aef652bcc9dad55aeb6d52aa75554728f9a535e86a955b155eac4dca4ab86ad55c21f576af561ac7592b2d67ad29381f875940d3b14af300073f2d9235c2a6ebacbc, 0x31d5704b8f2b763552759f18d3f2cf04f078b82d799a2c0bd4005895376441083154365d79abf0f447ed264bb1823cc70f21e383d79800ad55ad4dd915435b6bad77b2927650d795e73426aa959a537962ac63ed3c277a07, 0xaa4be15fab8b6c93a97d29a58b798d00018c6386aaf80000fc3d48c98cb19494f15ec002c48215372b16d51996125abacbcaa554eaad91ad55ac189cfb2f5b55f87a23f30ed228e51f92e6950db18a556c55811f4966fd5a, 0x31c0014dd755e62de4e88397954ac88315f0afeb85975eb2958d2a963c002b529bad764550d6dadebd40029bb2208418af392d296562da9614657aaa255b65954af6634bcc005896343d44791fb1969325b1a000a6ebacbc, 0x910a72c918e07e1ea632c058d3b4c70005375d5798b79280864429c5b5276c8d6a31d46550d9757f30d474d252ab626f98e000a6ebaaf316f25010c8853927441cbcaa5644189cf63d65814d9757f32cc71ce1ab5447b59e, 0x420c4e7abfcc63d6db5a32479d57b2a2916c7a670b7994a70374940c96057b000546ab247d75b65989082e1a32c780018e92aafc1f821925319632f39da2dd7b4f1932b1d7b000518b0255af30000854dd755e62de4ec94, 0x92d65a492f392a800e7c8eceb3dd6d2c7a293ce55ebc98eb86bb62daf2d3e67e543eca4e5ecdf0deac6d2506c96a1ec62cb1162f189b2f000bf17f28750e003542a2925332632a158cbce768b79e33dd63b1e00063a47495, 0x4fccde77acaa3f481662ab9b6cf4002f35812fa8a6545c2d3d9b800536a5eb633300163439873000c7a4accc98cb1997cd2562b626fb3000124979ac694925550b2f16eaea79cec5b52a28929259534158ab2a0ccbc00589, 0x6ae0013b3429eeb69a38005f8bf69a2e64ea14679b42000bf17f2764ec0001083131c0fd7b0bfcb648d982a292ac79001cf91d9d6524d2562b60fb8739a1495aad724881b81e57191f35e6e56faeb5dab6333c256c827c21, 0x62edc07599367ae340054271acf4002f732664c00552aa7952aab4faaeb858f00007e63a4a82106273e472f617f96c91b1e400cc19eac69deb1568c96a14a425ed53ca9556abae169e12da3e52c5ad5e362f6000b9863825, 0x4020033aca45959525da9a51548319ae1c535d7315a3558a9246d1c4ec9f900c21402003199cb4f85f5214124026e6a22010015ee76399001627154cc919319632f3a1335ecab1e9772a6bb2e1af3989a7d7bb4992ec608b, 0x117a5c87a7e62edc28e5bb1f418e1233220aa04002fe502a04005903bc778000bf0433496c52548863a52575aed8495356d66747f19d6c24796e4a83139f4266bb1e538ab2bcaa497d2a75e4e773347170e6269ea2500d03, 0xcdf5b6b6495d50801c6e2a57334958ad83eecce92a0166f3be81a7c50345254a9caa554d8f55faaa07aacd5babd57500800b1273c1882131d96c91b37a3f5d6524955c3989a7da4ca975cef64b97ca294458ccb148254281, 0x6273dc6a019772af2a31e5b4a71a7c885c22dea001ea332674b90f42169325d8c12ec5c5cdb57df1b20f0fa20aec10080031cbd81083fcdf5b6b6575402b19484ef4020017b18e9495d6bb61254c73c1882107e2ff2d923, 0xb12bd81f98e9492541083139e2ff2d923cdf5b75456c4018a9009cb69e75570d14952b698f5a5a320790869721f69325d8c12ec5dbbdb520eec1989051730780f000b120fcc72f60439beb6d6cc552575420017e48f2dca4, 0x6207d52210760f958a5bb85ec002db0bf57e2fc0018e92a084189cf5ec0795fe631eb6dab8667b4648eaa5443aa806c8a89ad922eb701e000a06d92890019473134faeb2f32a281000ab524201000b8508514a32b68ea800, 0x16f2659be67aa367acfb8d38e5e2c612d1e45c588130c0d074bc000a88728c6e06856e34005895b5552d49cac1e6f6a758c66e002c498e92a2ff2d92303d2901083139eb84eaca9b4954aa9e4baab632f655712fa5c8781d, 0x6273d44cbdca8d3c2581e949256e439fa88e34c69ce5dd0aea8d1930d6798859f15cbb800589ca3550e3d51b1967aa759f5d43c8c6b10857819cf800b13944e7a8997b951a784bad827551495ae15ba4962db932ae4f2da, 0xca97e25e9f91a47e4005b2c5b5b24956e754002d4d9f3b95524cdd769ee36e438d0016a6cf9dcaa92ee55e545b4d3dc6dc873e00271821544078c74a492a0c4bc2bf57333309576956bbb339ce66ebb80002131d2ad6d651, 0xb3c58acf8f2620c1f0365679d9601f64ea574a96f9f9000edd9583e08d4b41f000d2e43ddbbce0000855101e31d254189cf3f22dce748c98d331632f357f3b4fc800b5367cee60f9c7255cfd76c24afeb838d5b5451d534f, 0x59941a782d15dc0015d2b5a427e400514a32b68ea800b1338c0f18e9492541083139e7e5709d5953692a9e4baab632f655712fa5c8781d6207d52210760f958a5bb812e002c481e31d2924a821062bbad1da4c97630fcd51, 0x62058b2bb076199586ebce5d40f8c69fb856d3ee409700073e5de543b9679a7d51b64e7e4f0b7660001512ad92565b1689a65f83c6e8d2626268000f21a6c5d97800542ab5514a492aafd5cb2f66136269ad83f33dd6cd21, 0xc97630c749517f96c9181e948084189cfb523c997d51620c5e5f162c0d6d2dab1e60fb80fde5607c2680058931d2545fe5b24607a5202106273c4baad54365a471d55dab8577178b4769325d8c1352ef2a330b3f6a479551, 0x5c32a6abd52aa75544d000b120844bcc558d22d4850bb6463a4a8bfcb648c0f4a406273f315a3b4992ec609ab3f83cee59e660349a7b1eb5f5458bb09baf2fa5493db777758012dcac11f3b11c7ed739c6ca857426800589, 0x6273ea9553ca9555a7db20975b2b69785dd1fd9828021f9604b8009491ff6b9057616c6d2bef6600032d92394925524e978577b176aee001772dadc96e1249abe522f00004b98e92a2ff2d92304273e45cc558ca428589a, 0x5ec63a4a8bfcb648c0f4a40420c4e789a57e8004bcbd97d2a6d96625dad3ed1da4c976319788bb3f83d8bb09b3c3c6ee8fab5ec0096e5608f9d88e1607ed3cee70b79ee25c0018e9492544d2b940025d7b0bfcb648c0f021, 0x5f4b9ec7d8d2f40e41d370aea004130390006397b1cf92a2ff2d92312f5d65e6540620865201e956b684d34fb2399ed1d5466f5105ba4d93b0ad0097820e0005f923ca25e4fd99cb47690e560620e5c72b3ce07c26800589, 0x43c41c0f00006ee8083800b136a59be0f4ed539fb58c37a2680018e5ec73e4a8bfcb648c4bd759799501882194807a55ada134d3ea9553aab64483839dc10ad776584990aacae4e91f2d55303a0016d41c8390014cec5ae8, 0xb3f3e0075a91a7502a8c989416ad6d0d28d92af0f617074001a7b17ca822e5e83100043f2c1a5c9c084001cf062084c749503c2fc91e5b12f5d6c8cab074bb7031d56202bacfe0fb3c2b4610d6aa368c4d33716e73a4429c, 0x39f2545fe5b03d293499238c6b8540da4c976318b831116348fde0f69db741ec2a15c000e7c635c32924acf8338ae9a7ca8ca975e5d89700118d7683a074002c4c95949a4f151cf5c38f2ddb7762ee3c8e08b062c8cee19c, 0xa815ec6ce04af2e490ec8e9c8ab4bd000b503646c800b1273c5f923cb6b853b2ba5d39633b69721e3dcbc00039f2545f923cb607a31ae1949a4d6d4f49562deba8ae1e767cee34fca975e5f48d54731948ac79e22b800589, 0xb1207a4a8bfcb648e52693c5425c1d1cf8c6b8540da4c97630574ae2f4d3cee1fbb3ed386983d62ebc857000b1207a4aca4d278a85fe5b2460e84b8ae39f18d70a81b4992ec665439622e5db17aeb5daebdcec245e00748d, 0x16240f49517f96c9189739f29349c635c2a06d264bb1968ee717aca872c45cbe6e17747d30025b95974847cec5e80058939f2545fe5b03d293499238c6b8540da4c97631a79dcb3f6a479d5195c7189f8d325ac00bd000, 0x97d2ec9e9d50004fe5f4989196c4349a06747180065439622c0981b030e532b9bc15c6d91721d8066380058a4602b80058903d25652693c5473c5f923cb718d70a81b4769325d8c0742b8bd3100639d8fdb07cacf381f03a, 0x7252346e1c60016a06e0dc0007ee5f1d527f6bcfd800b63694c0bef1a585f0f1fb00073e4a8bf24796c0f4635c329349e7679d960c71c6c9d4ae952df38c0025249576eef9249c6b5f546d4d9f3b90aceadb1b6a604e3000, 0xb9863830060002c483a92a2fc9181e8c64b4e3043c793d974e4738c002c4ca492b9589683a03da4f151cf17e48f2dc635c271974b77c7b91c8e4f4957259e70b7aed963091a55bd93a96aa691c874fdbbe39622eebb5f, 0x9ec20a559fb600349776792388c0005a26d4bb80058907407a4aca4d278a8e78bf24796e31ae1c8eba73b63c2f13e1180823812aea2575aec7ef0930042a19ccf88b534ce9d7cbebb88c0004aec080c255d755347ed0aa30, 0x4ed3e17b08b661538695a3aeb2f24b4a10856d7238b983a7180008bc1ecbed48d3dbb91f33c98918108412a383b2ae46a5f66000177679238cbc003096016c47d4be5ec000e303a03d25652693c542fc91e5b8c673d18496, 0xcc30af6e97b612cc0001c6b4953b07da9aa399d7509d07407a4aca4d278a8e78bf24796e31ae165f91c211789f0cc184b00b576c5184bbcc25ef0bc1d65e0001b3964600001d01e92b29349e2a39e2fc91e5b8c6b84e3230, 0x65f9859842bc1e5ec4f98165e002bacbcb2325a506540ce67e15b3abbacbc005905ca5dcbb80007407a4aca4d278a8e78bf24796e31ae138d692a72eac1f6a733b2f25b9b59857592d2af23882061810e3000b5399cc6e51, 0x34ab7b2752d76eb7c5ab6e6d4002bac9695791e4e8820615030232f0016241d1cf92a2fc91e5b03d18d70ca4d2671ac638f2ef92f3b63ca8969197e67b5367ecf36bcacf3b2c1a55bd93a96bb75be2d5b71c60019471518d, 0x86b85dcf8006b84fed5cbe6e16c5cb000b12e3575544a9c71ec638d0016a6a898dca398615edd2f6e35b85ab71a00172da8a65621ddb5c12023a7fb8d001624e78bf24796d70e67b476a6cfe0fb3d539c7e766d7959e7658, 0xc24a9920c8e43b1336eb70bb97765f39f0016a6a8d9e72914f6ebcf00072ed5bbe740002c4da9aa207a31c95948da8e783a38ccbc5f923cb6b8749b8db4992ec639611634f6e8d2931b81d7e1e5dc20b2c1a5c8f2ad4064e]
private def sub_c_0_2 : List Nat := [0x6e04f4bdb5ccacf39afbd8cb02d4bd80017f96ecfe0fb3cdaf2b3cecb06956f64ea5aedd6f8b36dc2cc0001e8c72565236a39e2ff2d923cee0e8e332f5c3a4ed4d51b3ce7f2b3cecb06956f64ea5aedd24ba079e0c255d76, 0x1372ac410302a026c000377565400059fb3d6bce781e8c72545fe5b2479dd70ca4d265ece5dad120f39afbbecb026c4d800138b96d4532b1125652150776d704808e9fd3fd5f89000167ecf551aa9512d78bf24796ce7b97, 0x173960d2c8d514a9647b2f00043ce31a53f4002c81fa38c0027a00ec7a5e0bd800b120ea4a8bf24796c0f4631378f336b8fccf68ed4d4ec1e26c001cf03d18e4a8bfcb648f3b83a38ccbd70ca4d26da9cfe0f16634aa75a4, 0xb483cc4ee0f73f53ac639f0016245bcf8b9cba6a012d73ec25804bbb62e7c0058916f3e2e72e925b50184b001f0e7c0058965f5d5b5c35cc222ed258cc96e5c005751738590ae1ec2edac000bf24796ce7cbbca96d60eee0, 0x1efa5f2c1a5500b7a969521043ce55e0faeb5db092a691d9d46abab626190695a4b1992c1d0000d365a6348c98aa45d5800b132924a8bf3f40785bcf8b9d18edd9cf24796d70e935d3b5c96d40849a5f2c1a572eb797b152, 0x862084dcaba1fa5ebad76cb18496f52d54d23b3a97b0d219ecb4c6919af148af3af335cfd000b12191a5da411792ec617b00012545c87136002c481e92b29349e2a39e2fc91e5b8c6b841d09bb765ec5bcf8b9c7e9cfe76, 0x266002c4c95949a4f15123cb718d709fa502d3ed208bc97630fd000b1248f2dc635c3256526933f458ca96975e38f2dde6d6eee7f33830b532ae87e0faea70c6958c3f40017b9c338600145c1a73e0024aca4d278a891e5b, 0x97d26646aa554731979ac79ab3c1653dc00073e4a8bf24796c0f4635c329349a8169ec5ed1e543976ee5f4bb1375d6bb29a493a5f0965834a04c0da8a5bd9d46a9f54894b5c931348244027c2185eecc99bda0002717e133, 0x3f4f6a0169784810f1e5bbcdb2b9bbb7eccf68c185a995783ccc54eb187e80062a9492572c1a52c6ae96f082a5b2aebad76c24a9a476757b90d5a5a5f0d365a46cc6918a9548af39af008004a4aeb5db092a692aaeb2a5d7, 0xd278aa31ae15e38117911c80416a878305020c6d258cc96bc4002e6a681682d000b12a699932bcda49333da3b5b85ed4befc1e662a758c8040025f498ca810da7bda00162652495074ae50001ed278a8e78bf24796e31ae1, 0xb1973818af10012924a83a5728000f693c5473c5f923cb718d709fadaea032c6975d83df1e5bb6eef6978cbb9579501834f3f400231ae1949b5d760f750144c82c95d278a978adaa1e16a012f100162652280a264176bc95, 0xc8f3db5e4f7af37397950fceeb7a04654cc375dee4beb48f354548dc9795951d8c5dd318692915e6c4e6b8dd7b8001406a151497d4d4028100010a05c86f00800069b2d31a462915e735d79000b1395540b4fb4975f25c99, 0x3012fadaddcb4adc07d000aeaa6aee98091b5003aaa38e2d010e9c06ee6000058e680d000009c28e51c00589ca9984e5cbeb4992ec60d26e0d707d0fa0002717190a214002c4c635c325652693c55956bad76c24ae978e3d, 0xc540e9002b93f4f7289dce1f4a0418da4b1992c1d0009492541d2b903c2fc109fa39f96c91a007b944d4150f8c773b3be585c3a4f15655aeb5db096479edaf279843af22dde72f2215959770fad43b8156e3328f3933ab21, 0xaeb6c9923a0c2f1a75321d44523a71ce455a42800589aeb6cad1da479b98f25905cacbd9b5d8c1a422f07c1edba3e800495949a4e7c0b79e98f44be29b65262465755392204b800b132924a8bf04273c91e5b03d18d70e93, 0x9e82dd78e47cef97c10e58d2e3e88538fc78f39b5656166e34850005052aebac95948b872fe77b64bc7238facc22772c50ecf75397560fb5399f31b30c78f6821b7753434e88c8d6fc18d325dd214848486a6b5a42800551, 0x1f5a5f2c52d5bc3e80001e92b29349a829575d6d903a57f3d05b9cf8c62ff2d923cef97c10ae15e391e8710a5bd44696843d2ef39b50facace37078b3a9c2cc0058939f2545fe5b24607a526938c6b85414abaeb6c81d2bf, 0x5d2bb31e0f7d2f960d2d2d5bc0e800495074afc5f923cb60784bdce16625c0058939e07a31c9517f96c91e77074aff3de5f94808570e935053d2558b7aeb6c859e51b4769331e4bb187ec7d64762ec8c458b300048f2dd0e, 0xc2f9861a98000162491e5b8c6b8652495cbf9ed74aecc783df4b884a5a4280058924796e31ae19499db3baecb77b5e1269712f9616f9c573e2cc006971094b44b800b132924a8bf04273c91e5b03d18d7083acbf9ed5f897, 0x4ee2f151bf29244b54d3973f8bdaeeda4ca398615af2000b871e5bb5da10dbb9520613d287ab63f4002c483f24796e31ae192b293498971ef8f2ddaed086ddd74cae061b5c96a76c533d255952aeaa695b215a1c108925a3, 0x39e2fc91e5b03d18d708211ee9241d03fd26cc096e5671ae5235bcfc2d83d98000396e821abbeb5f85dc6800aeb6c85f821cb673dcbb946b96aed6daf6600000f495949a4d6d4abaeb6c81d03f17e084e7923cb718d70b73, 0x86a5e00058939e07a4a8bf9480841d10a07e48f2dc635c3a4cc00985be7e8bc0f79f09274be582c6b6a7a4abaeb5dad961254d238e2b9f38195d7921d6605e86a8f361967f07869b2d67a4938839353ad210a0015d64aca4, 0x8d785b0bb023000005f8211efa5f2c2ba24796ce7cbb65f950c0bbeb625e8004959482fce7923cb607a31ae10420e8598f7d2f9615d10a57258c1fe932f12ac412da2e25e0000bf04248f2dd75b64e5d7b300b4827730e17, 0xcac5532c17ab5f544e28b573edb8c743577d85cbc000b132904c49539e0785f8210742cc852b957e0fc91e5b8c6b8749dbb1efa5f2c1c573e5e096e562a96bea8da916b83cbd575aece36d961254d2386ae57618dcc35a1d, 0x2a470d5b17a2f0002c4ca492a73c0f0bf0420e85990a5720fc91e5b8c6b844c1802f18f17684373eddc18152a1ead8e197a130002a138e2f4002c49809482624a9cf03c2fc1083a1664295c83f24796e31ae1d263dcbc697, 0x9e6afc598000740fe5249517e084e7923cb607a31ae1d262cc852b913025c7be3cb76bb421b770612ba55d0fc52a68bc6d720aa002d3323005dccc1c56802600064b386bd0e2800b135d6c617a3f6ad97a18000162687b9f, 0x215630bc5a9aa236e87d0e5be36c0058995d2b2c66b09575d9bbe775c32924aab6a2397f092a691c874e292dcacbd0c03a02a6d7dc961e1b636c003965dd692a71c500167f07d9ea9c726d2178000a68bb9983f8428004f4, 0x302c5eeee3d9572b2bb18012eede15656cc2bdad218000167acfda9ccf9dd70ca492b97f091c554d95a473b774092520b94898874c0000b122601d03f9492545f82103da4c91e5b8c673f1e2ed0878f723cae9578a4598b7, 0xddce9c50000dc2e46f300001730c70680d000123cb718d70c95949a4f14980c8ec5c188d33b967c1880092b29349e2924796e31ae1301546d49ceb3e7732aaf12f18f4599800018a72d923cee0fd70ca492b67acf8d3, 0xc7b91e55cac1662d743981dba34b7042a75f87b2c084c2ea02010310016cacfe0fb3d538695afb48bd8a98b500073c5fe5b2479501f82160f959e73b707ccaddf65834a2133385a0696c6d2aba301552d48b538afec5c85a, 0x5c3a4f3b8db06363325da4ca216b2a1c9d0e604188009492572a5b58550ad249c900192ed21cf8c6b864aca4d272fa5de2950242b1ee4716e2cc2d0001b673c0f46392a2ff2d923cee2601d03f94808570e930632fb2a05a, 0x3d18ce7c959482ff2d923d26b841083a1300c6dddce0af3e15fa009ef91c612f1b718a6d94be46072418800b9c2fc5baba39d96289d515beae42bd129e8f3861130c3c15c005891300e81fca492a2fc109cf24796c0f463, 0xc7415deb8314920024ac895407ec0056a0962e4011fa0012324c5e23920005a0b78520aea053fb596c5f7dc0ce16d6da0b9c4b9e246bfb063684bc857c1123f31aacd0416ae08db000ea238b4b0521680049991aa802b800, 0x6422f095a77d425e598000adaab6b74ccae0afd97800aa56d6da68639326646e29c5b5a8014a23f47eee0c0bd242fdd465983692663193824e19792f4000324660c1a1983c652f2000bfad40c11820024cc8d3f6ab121c8f, 0x91731548b88001a1a9f8b73932664682ba815ab15ca23f6cbc3d200942dba663a8d0616b3d3ad91e0ef0468ec1f6730b198816168000b791b51f0a4a15377059862d6ae12da036e0011b21a1cf68000338e3916f9673ab73, 0x14fea002b8522d05b8db5e954adadb4d0c72646cc60b42f1b707a74ee21b982ace21680053f98c2d05b9c9aa50a46ddb5b6950015af40b4a47436837e59eb4e02a052e226b87a5a151e50d0dcb3ac064d9c70c6e02d000, 0x91a9ac5e2ac0575029fb6e0f4e9e5138dc7213c3859198b65d4848fbdf7adc7000ceadedb9ddf2219c5d683c71a002eb164ce0bd0000b416f2346dc290575029fd52b6b6d3432f40b5b285e36e74f9d5b9910ce2eb41e05a, 0x79a001ac0df1b36c0a837e6b86f9ceba00004708ed1473a002509c9945315cb397000a4148cef72c0005a0b79332361482ba814fea9536aaa1ea40d9706398cfd857c7f82247e04abf8d6f6e7ccaee3c002f73526a4000b7, 0x1b2802d0b7e79b510df38e00036e14d400575485a05a5e8e3b3d070079b2aefe8316f235565e29334fcd4d4471f51e50cf6cb2a6cfdb97400e831d3cd0af8fe47e04bd78088f61264619dc780006345e22ae143ad3f02647, 0x5e6002522f39aea45636935e600250a9b0533d833b8fa2ed3d70b8f001266a9536aaa15f1fc8fc0957d0eded71e00015c291681697a0b79332346dd40a7f54af138ed959eaef83c0e0e3f3f07aa8f2867b659536e34fd8df, 0x86aafd4dd759795aadd8c2c1f6a6a893e2a8d7ada8d48552820108471e002d135e6bc0029fb8e98c0ae148b40b4bd05b9c99332346dd40aa59ea38829054e203d5479433332ca9b3f6801c7ac79e0bcc2bc8f51935e6aad1, 0xc558a731ba0cce95d2b80093129d5b3a0000a6ebacbcaa59d72a2e1b235ab214f8bc6afd5ccf793b44d404354c791dc7e7774059aee23b836e3c00677ca8b86a93a007f503153ef647695d00002e2c4096e57816e80005e3, 0x71ea6ebacbcca8b86a9591ad57394167794725256263c8e95cb303e94378db503f0eb8a9a703e000c4183e5725b02db500039e2ff2d923ceeb855fb6acc60f983e5607c002babcecb00fb2752b96ab7c1f0005da0fc3ab4e, 0xbb906dd68fb6e69dc5e0f700073c5fe5b5375d65e123ca8b841083e6d5a5c7be3cb779df3e4a1bc70d53890581aef87c83e0003de122ec4e23dc002fc4e29c40029bcb0695402de86b4b6f1ab8942da8001cf17f96c91821, 0x81ac8ecfa3acae19ea8c0b6f6c846a8bc220d7263a772a8a48e3d9798d6306f36a000a6e50de3aeb274e7cbcca8b86a963cb768edbba1d1ef036a02ed06128ce327086ada8005344e09c0005e35375d65e552ceb9507c999, 0xcf8bb31e16671f701d7db5302dc331dfaccf67ed4b6a000a6ebacbcca95aa0ebefb6b7e8c0d9fcc76a57db8f001624e78bfcb6a6ebacbcaa448f3ae545c3646b549693b286f1b6a83b6d6ee1816e00fea05b8bf5696502ec, 0x24795170d52b235ab3dabfb2f3e2cb5ce5059de51c9495871931e474ae599e797dcae615bf5b530a00170e772cca6ebacbcaa59d72a56a7e502d0e910b80c85d7db8b6ae51e780039e2ff2da9baeb2f091e545c35a9b567b, 0x2a9a81ed677b760f8002e12cc6648e677b9d9d84abda000a6ebacbcaa59d72a2e1b235aa05bef1f65f6dc5fab4b06ecfb236436d6d4e77b2d5446ad976b0550aa000a534b0e32b60c78a9a7257000da8e78bfcb6a6ebacbc, 0x2604d4924a5cc6aa58d1850009871eae15375d65e552ad461714dda07ebb4cd0a12fac30c28005375d65e6545c2c8f505c02a8614001cf17f96d4dd7597848f2a2e1b235a81f36a30b25a4eca14c791ef1a5749c0fea062a, 0xaa5646b501e8c673c5fe5b246b872a67507c2dd3b49d910afecbd9630abb33e63ccae599c7dc075f6d4c0b706f798edc0d5248c85e792a2cc00018a9bb235d40f46307c2de4eabfb2f65a444944ec2fc91e5bb2473f1e985, 0x327049c30c01833c02d000d0c95db9b58220bcc00659cb6eb92b8000570a45a05a5e94fc5b9c99332346dd40aa54daaab8e98cbcd35a694c8dba6587a944a4678ac75a1812844d5aae8b93eac4d84598c2800062a6ebacbc, 0x37232986b6a000ba02f05e00066cc954463400015029922924002e70c0180004f09dea48c28001b62d05bc290575029fd5291b264e485a5e8616e4e29c5ba1ab54a20047eee087a0962fdd440bd2506f2caf34938ea6360f, 0xd05a1ab562bc6170597e2fd06fca05e92492c68cdb6a824e19b73581808fb07b26c7446e7891b0016a88d91b00163c8d91b00150e0336e000353079856d41786531b6d400044022636c6c000d4b3f83ecf551aa9510c285e, 0x1952664c691954a9b555cf51c41482a492e2148a009af34a86a9856355dc7d259beb850ed5cabb64aaf561ac7591604f6c08a7b2abcf00155ead55871e0005e614ce38e5b9b8e0019d646185999319494c753572714860, 0x8520aea053faa52326329a52531de787a74ee2278e75ca8a46b5497b82b1b41c714928833d604b938edd6ae1476ebc9883acbf2ae3e1350972951000016f31a4629298ea6aa95479999672a11b71cf3e65d9274c7ee7bbcf, 0x7b40020d07a5d73e31fc25000ba17e8528340020a48f99d02156db2b230500048f8116cac8aad81d9fa0a000d966a2a240e0018ae4be49a775c24ac080018b5aba5f6810180056abc6f69ee000c53785ed0000b436c5a0b7, 0xb476905be63c965e976830878002d4d9faa951345ae175e87e1bce3c67b2df94370019d51dbad1f64adf943700048f2db0c84a0005b87a55933a9fd4080cf71d382bc536e1ed498bb42e6e5aa29579c170c25d1777f033af, 0xcc79d333c31062b6d18a4d00073e8ae8b5c2ebcc3dbb6ef6a6cfe0f4630dd26a9b92c9588fd4ed208c4005a277e958005a9b3e770c39cfa2b2264743ccea8ee13a5649b3dd2680039f6edbbd9f46383d5fe7cd218fea74f8, 0xb40ae148b474f9520307a7b88806d8b7aa5a0e0a2ac0dd33a63bda92f02151489930a4ae4e86d38934259fa4b7645dfb7b824a86bc98f9595f28450bb015fd26800b035dddf800d255ab4367b57f25e3e4ffa8b96e1282b, 0xf48802d0dba814fdee40649aefe47e33811646d924d0002dc3d53fa81019ee5c199ce9c15bda92ea8a4c5c977e12e3e031cc6b6f0423177e002d02314620015159154345652cac5c22b154a6196c7195215277e0029fd40, 0x7b8001d387a16e0aea03bfcf40f0384cecfd65e409a906398f043da0dd23ded00054067a7c095c6af68002e333c678000b777ea6ecbd910e19c71cb73179a8d3bd9c38eefc005b616f705984ce0e0efc0002b8522d1d3e54, 0xb436c5a0b78520aea053faa41e9d3db6ca8935ed581bd697d4d29b93127f3343766013c3843c65b3154824d0015b245870add24a1e0000f5b2b3d5df0781c205cce9026a4d02a306398dee095c118d61b80057f9f27c63f, 0xa3515c002e1d16c8e2a000bbf6c72a3ad880002dadb417306e1f800a8f9672a57b16f54a9b555b037ad4d40653784abcc9893f57ef6ae17b59e8380696470df45a0069ef68004ced50a8e7c43700151c5be14660f6800220, 0xb7519632800a8719632800a668dd1b800a2f3d4aa1540019c0370709221a62bc76b2578efec0b340df86c4681e6d61acb23c74e766189590e6a46c00098f23547c8700125637a008ec001a7b178d11bc00454a2b70d6dada, 0x1b12627b5fe30a55247c659eaf35000d80018214f2db50764666b96468a806fc83a34ded2d65781b19400498bfd952a9536aaaa6ec95e3b2219caa4545b6a0d6155703b70e8d6049a13568521946ea5960a2f46b194aa000, 0xa0d6dd4716f705984cdd058ab1829e92f29b4fc8f2a89961a9fd000be4fe954001952a96750dc0f30a07087fa0e48bad8803621bd979032627b48f0637f8c2c651b0002a9675c280f21fe838819c0370709238ab2a3ad, 0xcb39505bd525b6a0f026023fb9ea1be82c557246a465c57a19b9e2f43eda8fe800be087d0f800b696d6a9692179236668d4d3383e32800cb3952a9675a6d55741e7ad058aae4c9794da71d6c7e2a8d611ddec480539d8437, 0xb42d7b1d0900013da4c547cb39505bd523fb45e7aca4956b841095012181176030646ef882e8286a240002e194991c9ab2377d7272b0905e6354480009ed2632a552b6a2e46a465d0d83db9a1dc08540611500013da4c547, 0x5cb6a04a094001a4b4e5c125733647e1f2a0002a3e59cea2df3d6716438e5c733077e4adb9ccd90e9dd4d8bb987685af63a20a0005bd47cb2f686c654aa52604856a53764af1e2ab239eb38e3971cefdb9c874ef1945dcc3, 0x562b5a909050018aab562bc5fa0b2c8d8ca954b3a985b93a182f1506f6dcd8d11070c7f5565c154723e48c129ef9bd3c4373fa0017ea784f0000c2e2bad533663e2e5243044a48f8eac994e11895b429512d1ae5a68fe800, 0x91f949565da98f2b466adb70d3dcc7ac458f428fe800b5033466800a7f50015c2916836c2d22049a2405bd47cb2f686c654aa44174162aad58acfed3ed4578648d6dd35a7eed652d36719524ad5872de012db9a0ae5404f7, 0x20b6d45ce863fb9eb38b306e6a6e32ca00b4002a9654b6ba185ce2aad58aca83733fb5b5c70d493fa88fe800be0891c7000b1e89112000c555ab15e2f17323db51fd71d02cfe80086976a51a6554871a0138e0012324c5e2, 0x84ac0c7da20001a485e48d99a7f74ce1e3fa00263a672552226128d3fa002c6ae70f641400675cf59ac6d8001681b814c711b00002784e9922d00057593a24000552a7f50015c291682dc6d85a440936a3e59ca8f686c090, 0x8b69deaa1fd0012227d1fd5c196e14e7575b06c7d92ab830970f4cdd327f400123cb6f6a148001425f5863da0013fb2d9143fb095818fb3fa0029858a228450004fa4ec4b4fea2049aeb9df800a9b96581b0c1f69340065b, 0x120a6e4a488bb43606de82c5446ee4e2b539a18a83bf9ecdcf1721e6d5811bda638b646c0028286f3dcc2b1a4f104a2d80091b2654ec3700122266aac998414febbf001271dfcfa3fb070e7e59a9b9d5ed41b75b7047d910, 0x7e487b0263b5c24d51dbaf26a0008d9cfa955372ce54aa59d44829b53501a4649893e6706d8b40781a61fc578deefc001cfa955372ce54aa59d44829b0180390011bbd6a6a036129192606d84f0d20f22bc6f87e46c0000e, 0xc57a189aa9c98ccbd6066ca11706abc1bd2502d70eab326ebdc36771d646c006869ec4d530e0480c87895b73d384d4002764c3a1b0121e86673c4199ca9b9d5b98a1d39a761392a802634924060000da00c01001a1b3ac1b, 0x39f9673a8905372524449c86f7686c19c1b7a0b155c993da7c9aa9c5b531a54642580760722de9494b28441eaae90170e8b75aef8a293500073ea554dcb3952a9675120a6e9b555236efe4a4889397686c19c1b7a0b155c9, 0xca82414dd52bc516cce0db8ec2d2daeca8b60006d8698af1be3b000120a6e4aba68af3cc4145b00073ea554dcb3952a9536aaa46c9abbf120a6e4649839327cce0db1681a7654578df6d603000d058b5abb4077e002a554d, 0x77f019e6cc65193086c67ace2c871cb73c3e46c001cfa955372ce54aa54daaa91b26aefef5e12120a6e2dcf674cf34ce20001cf34004f677f7af0954acb3534e789053636c5a06e07819eafbcdbdb151e680039f52aa6e59, 0x1738224a4889386361bdda1b067350bbf998ab14e1a39ec879fd1be30cf348d800c6314de6800d978bb19aadc579f9cb4d20e67dc9e32777e002d513c2780032d0bf9f24d4001cfa955372ce54aa59d69b5552364d6f5e12, 0x70c4dc81d0aa0eb4229800138b8c819030014c09b93700013814bbf836fb8bec06000730b3bee77e0004829b993333092acbd73364e27630c000e785aa955372ce54aa59d44829b2376b2d89f026b9a1f7e0f5d56d712e82, 0x53575d2fc329200010a05c8650c80048d98f14e45000afce663b000b596c49adb5aa473ea554dcd061b2ce54120a6e4a49cbb49d89680e86e615000b91a901a32da1c1fa86a20cac5db2db162b8a64ddcb50d8b600066b62, 0x1688d9868b77aebcd7d8ec73ea554dcb3952d65b126b6d6a962580d9a33a8905360300712d401a871763355b8ae0de925205f66948a0e67dd563279204f27250700168660bfb7de9da72000be08b660800b1e8b516800, 0x53d3de8c800cea2414dc8974d8ce79cf6837a4a8817d70fb04debfaa0e002a138770e0002d5acb624d6da91b30d52aa69cf120a6ea945bc4b41d3b49f912e9b17633a2b3ce7b62ba20877583fab386f62d800882fb8bed10, 0x8190300005ab596c49adb5236618e7d4aa9b9672a552cea2414dd36aab16e444c2abf896f6d074ec4b407200a32d2c5a52a836a301e4c68b60020dc320794a8005b5b59548e7db1cd19533ae33837a4a8817db8522818aa0, 0xab15640055064a73f2cd4d6e15600012d1fe451f7d500019ed5faf0d1353c0062bc5d2324c347d45a6b4dd194c74af0341058cb1677d3700162608410000a2e0841000107621e02a560020dc0c2fb464005898190300028b, 0xb6754a4f001acb9ef46d6700151ef055baca002edd59ab0fb87dd5b001912f055baea00400800b6754aeddc824999eaa5a9a8983ea7d47ab1566ad0fb7dc2ec9592ac2523ebb55b001542aca4dba8dbd928fbab4000881cc, 0xba8001dfc1b64a5f4883eeb960033dabfb6f3fe12dad0009d2ca5ab0002dd5f434b280024a48893d59ec6000bb4a7253abc5492dab3800b6754ab3abfacb52abbd5baca0024ed6bb655dc0049491127aed105ad6002d929b, 0xb3edc116e210001c01e47ac4000024a8b8f51e80006ebc324a465d6c5cafa194cd3e37e80006e0531aaf080006e1723546a000aff3343cb5a002d95b3aa4efeb2db5b690ca0de92b185f6f05abb5b3faa85d4aca002e5a4d, 0xbf5885abdd691f246d5e2eadc1c266d709190ca9c88d2cfa4d5caa8cb0df29dcb63dc6c95b402817b5f110005ee6c8d9000bc812eb66219251aab682ac4200025d50cb56cea95db0e00f31048b8197207de677636a491e5b, 0x6530cee4130249524005903d47a8002e60cc1980059ba9354abad9193b8ee4459609eafc37492403512aa1c7cce0ee40d45cb79f9bf8fb2cf6c6ee16475b924005426fedfc0057593b2733de3b0016b6a3de40975b2d9d52, 0x92b226cf057b3e35329000a684b09600086302c5fd4dc44002d929bb6754ab2e214936d68856500188aa4e2100166ed9e49b656b45a56c097526a96216af696eb494911632b5c320cd248b39f13d58ba66a768163fea6dd5, 0x86e351b538eaca002dad52a809d329679cf725644d6d0ae352cfa24cfb105f717dd50002e092b4cf9f4005b4b6b54a7f465cf37533c800b833373ce3325b2273c80091b335338d4c6767e47d9e2556bf3c8004e84b096daf, 0xcd16d62de82c558c315a76c5c03a9be2d8cb2524456586f019348d430b31c2f29219ac6d822e223516c005f02344680009c234468005b2b6754ab2dc9a2092715a9b77f6d20de922fb0331167b4ec4b7546799292224f105, 0x1c80350b6a9315dda3a63a6ed5e9b800c6754b2a686ceb4af55bad220dcf528bba6e002329fd6d400316c9d0978a64f4889295aad9d52b6b6d3434376d4414fe9fd0001688d98639f52aa6e59ca954b3a8905376b2d8935, 0x20eb82a6baedb0002cb03b8f5aa00055239e16aa554dcb39522de86d24dcf3ac1b2362414dd36aab2624fd2a68faaf38d776af4ad41ed7075292e1021bd90792067900116c2d11b30c73ea554dcb39504829b1698ce44a76, 0xc1e0e80005a2366184829b74c9d807200a6f9e4e7d4aa9b9672a552d259d60dc5bd0c43d2041edae9c42829e6a18a9b562ddb6da800620ad55b26632fb2daa247c8bcce0a6d4edadb6002cfa2ddb04b47fbf2db40012bb73, 0x76da80045b23673c2d54aa9b9672a552cea2414dd378360ea8acf65c28eda3baf83b2549883a001548e785aa955372ce548b7a1a9be926e79d60d91b30c2414dd36aaae993b36abd8b851da1d75f0773ba83b9c3081d5cd, 0x7af6f12f8df07b2326351a30ab4162d0dcf20024a48853a0f40045b0b446cc31cfa955372ce54aa59d44829ba6d5541d68217385b07e086d54de8adec74c43ca2a7625ac91d83d707a0e8002e1280ebd91e6da6e001d6b21, 0x537a0b3cedbd38c85c6b7305323263488984a31c68005c3a18881406e7b306acf66b8e9896edb00061aa5659a9a73c4829ba2b7b2abdedb86e9887a7625abcc50e9c220515d8697cf383ed80d66b85064455fcf200284515, 0x51b3b26125fbaea684829b99b76882cce9daab54849292ea7150cae9ef8fee2436db60010a05c86d0d800686ceab873c910281b6db9e301aa4b5ae679000eb74e3584764b60ebaf92a4c73c800d0c61aa554d39f9673a890, 0x1505f0be10016994dedcb4c0025f4bb535b7000508a2b70d5629d98d469682c5a1b9e40055fbb50dd4d38d00116c2d11b30c73ea554dcb39504829baa54daaa83a71b9e68adc374c9d896af3d245405e6db07400263c8d, 0x4120010a05c8770ec005b0d556f26702cdc60024682c20bb86de5dabfdb880002c20b12dfc546dc2002a566e07e0b0076df001636c782c05800266dcf14374a46da6b6b6d05cc3fd331970fe0fbb4f841fede0016e9f0be1, 0x5208d242ee70004ae4948f2556bc4e94ab49b98000487aaf540048db4d6c6d2c9491024266dcf1437489aedf7623ec8861fdc5b8f726e5000a6e444c793d33ad959655a1bed2148924a4a6c27d87678504b4bdc800172a09, 0x5247852dc3bdd40024454a83f0e32d92307e96dbfc3981669b74800dd0f41f0dfedd00007d910b79686ff277babba00054acb774ad3552143965d8c8898eaff3dc9e99d07c9592ac3f6c311bd5b238214dee65253626ca7d, 0xb682e61fe9ddc8002d3552a9596ee90a1cb2ec4884949113344829bc3fb8f7210505976b745d62c9b8b7180026b76e46cc7bae7864a488939ba60d63b25b3376fbb11f6442debeedc527a6766155baaad2148925bab71000, 0x6e1b89d8dd52217fade6e700177e259107a16c65eddeb4f698ea9988a3692ce60fa9dba4004be3aa4fed79d500154850dd2a95b7c91ddf2c866e206862209df73800a84d75ae80091169b73ccddc7b9371800aa4286e95b5, 0xb4f54850dd299b2524409098ea4b739cf059338072ad0de0fed23b1c96504a459c6b93606b8d58c73e1626eb00131d495a7aa42864454adcf75b7403f24731837671c729dce399b6ffb9c005521437484829ba95b9f74935, 0x911236d34cddc82414dc9c9fd73c50bd0dd187eeb164dc5ba0005a7aa4286e94cd910d777384e1764ab07b217c3758b26dfdce00375c9ead60b373ee70002414dccd92922375dda20b3395686f92569351e4bb39bac0035d, 0xcb35344829baa54daaad15aaf7b6e1ba64ec4b5c6c88bb50dcc2e79aeededac5f7cf20004829b91b2224a49cdbdb9771d77aee0004829b93922266cfeb9e286e948db4db937384bb655de4f5c9059ba091e54837a76bb800, 0xaf2a42bec76236000e785aa955372ce54120a6ea911b30d16c1d5b5bbf9e570ee325b227183a69e73d841323cef9d88e0d580edef6583a0000da03c07001b786ae776b9b8c0037b6b17df6f00007577edac5b0b446cc354a, 0xc4b10b73800d0d9c5b9ee50016c825b57d136deefee400152aa6e79cfd204bee790002424591bbd76ca2dd4acb3534e7a9b16970750cce3399e40063355b9fa4097dc600004829b939226f5c08c2446d56c5b00184a654c5, 0xc722d015445dd000262e54aa5baf436e56e60ab76000b587c22160f5d496b0448582e60f758008b673ea554dcb39504829baa58c33cd96dcf2524449eb64c4f50db5339b961bdac17310b74000ca8a6ea96e46276d772dac, 0xd438c9f0a69b8357ef6e5743afeb77800172242a94c9c2531266debdda9a629c1b2fbbb80049e9e2a4376800a95966a6db5bbe4d76f5acdd8000e7d4aa9b9672a090aa5ba3094c4bd727ad929098bbb2daddf26adeed617d, 0x540a6654530001681d1058b60ff7412ddd89d8e7d4aa9b9672a552ceb4daaadacb623bb3c668173bbb77c53de33c2298008b69da78890ddaa694868f9e6d1e7bef0de2002e228286dbc000668cea2414d97d83712c5a633, 0xdd16d6ee621c42002b662eb2d24a3d03cdd00001d1050b516eb803f39f52aa6e59ca82414dee84ed14ed904b93d22e515eb534eab096a2d1f3ce7bef08a60002d03a20b16c1fee825bbb0e7d4aa9b9672a5528a7a1b72b73, 0xaa54daaac65de3221bfd774d377f496f200116d3b12d120a689eca291b265ebeef53b77eafee3bdbbc400494bd784a7991b9e8a87778008b75c04829bb6412e4f48bbd7b9316baac249db10ea4d1f3ce7bef0ddc0025e84f, 0x8b69d896d4aa9a73f2ce5407f14f77552cea2414dd36aab65b552add438cb28da4c9767351c92de5bcf7a0bc07b2430bef17af6d778800aef2354d6f40013de7c2a1de60032585a0744162da7625b14c1f9cfa955372ce54, 0xceba0e22c40055bc73d5b587f6b33c6f2001536a9659ceb96ad2e39ce39e990e1a2569df50979de20022985a0744162dd52a95534e7e59cea2413b6f199384a624cdbd7bb45e2ac93ca4276ad04f681e1deed0001681d105]
private def sub_c_0_3 : List Nat := [0x5362d335b4bb596c60463326b312daeeb521bc80054aa9a73f2ce54ddd54850e75120a6f790b417933646eaa17783ede110ce3101f0dacde3bd85cef1001bd47ebefdec0008a1159f7bd4000c722a454001cfa9b9672a552, 0x178ab16827b40f0ec1d00012122e62a9098952aa6e79c619e40005aa95534e7e59ca80e88283f8a7bbaa90a18b79d44829bddbbc4ce6f2d071162002ace2d2ed640855a4d6625b5dd6a437580039f52aa6e59ca954b3a890, 0x53727a044a2bd775d4d25fc2524b79e8fd45bc279e790002414dcca91646e62cce3e37ad485c15593b2782d04f681e1dc530001684854aaa473ea6e59ceb9501d10507f16e29eeb99522c8dcc5bd6a427667925a9dabbcf0, 0xdd6a4276cf158326779a8d993336e09f1ddb14c004538b62414deed93d28af5dd753497e48612d45bcf47ef09e7bb400453121bbf75a909db3c560ad04f681f79c3b993335566ed00114e764c49e1bcd60eeb00114e2d890, 0xddc0029a12e25c001735340a8150004c45216caa9679a1bbad2d431bac59330eedaa0f0b75800b44f09e10001f6441f76ed00154a1c23e3ba5b218c1717248edf41f2fb7c9f982add60013da078719e40009053714f3ceef, 0xdee0029858b202404000fd22905f4a18207f21779000988a43095eb53754ada5d62c998778bc21fa4520be6e30521778800b7bb1c95ee6c4737d4cef100184af5a9bb833102a25a4f934095b3426e4b99089dbac591e1550, 0x7516e29a76988a4276eeb4c384af5a9bb822d2d950d9a8acb776f1de5be6df18f82fbb800552a6d556ab85aa95be491c8546509a0e5f2173be4004ed82fbe0db16c07f9ce06c3d1726e1bfef90005b37bef800060880bb4, 0x84d072f90b9df2003095eb9896c94dd52b6975b30df2b46f08c6a34221b1c95ec8b61be4004850b552aa9536aab55d1918249f7320bc7b8476f85ce02ca7be5b8dd6de20011a236c108d8005a046c8d80005a99224377d4a, 0x8b714d3b03aa95bad30eee5a09ef788fdde505e851ba373513758000b42426245b8a69d9484ed4f681c1d2d087a0fe42a36993bbd308b4c257aed954ade342b7cc174186eaa26f1000b8cdd1ba0016c93b552b7c6d2a26f9, 0x179c2d4ed8b714d3b03a1215296820787a0fe42a368382e7776f9c1c3f48a3a8df2002f3db1b7ceb9d4114df20012d1fe867bc8001eabce98777433173bc4005d2120a6ea90b4c337a6d8eee000168484c45213b664eef, 0x9936cb77c5b8a69d81d54add779cf56f1de5be77d50ddf7bac005be31f05f7d80098816a2dc534edbe77d50ddf4002f3de807416aa56fab6a2e60e40b247be8005e8b8e0e82d54aaa57a6f307042d332383f307e4537c6fa, 0x5820fe86c23aae93d1dc85de579ceec2ddd6003095eb4ed90a544a4968a95648e45bd352962b2a3cad66629c9eca0f4a5c5de380a3c6f10000dc2e4788f000114a2aa95bc4000c74548a80058a4528a40005a121311484ed, 0x8a69d81d29baa4b056827b40f90a5443d5920fd5ecb490b2def5eb0af2c4ebe8a1ba77945e6aa8ed87f0793d468f4f78800b74f4de9800a82f4de98000b424377c5b8a69d81d29baa54daaacc9988a4276eebde3719415c4, 0x58131b79000a1a9d81fc2349e8ee42854de49a4f8ef9de40020fdd807fbe4002ad0df69325d9cb2d6c94dcd4564ad6684df25fa8d9a31329034b0f6f20002717e12f25e0002d4eddd62415686fb4992ece5a3b2d6cb77c5b, 0xc0fbf20baebdf08381fe732f6dfb7e8005f2839070002283f5fb6fc00016a76eeb120ab437eef8b714d3b03a53752aa9536aab436abef24c2a08ff642948a0c98efa1fa4520bba82d90e379000b44f2f7d0004edbcae2a9c, 0xc852937e8543fdbf37f4d06a8ac9074d45d69a77c92347721b78800092a2e43486000221aa3540009f097bc9dfc002d13c97920002d09053716f77dc4c85292a9536aab55d01e53c9b7bb015b28a69d81d54adf70e134a61, 0x47737f51b13b6b6d069426c1f71e2eec9431bc4005ba8bb174005438bb1740029bc852a25a65e54ab256f3969a8ad55951ede40037585a120ab437d96ddf16e29a76074a6ea5552a6d55676ef1a1bbcaabe02bdd93501dc4, 0xc852a21eabd96f47949eff001431c7efda4a92d6e297a0bbf80055cabb57b7e800dd6168482ad0df69325d9cb2d6cb77c5b8a69d81d29baa54daaaef15213b2bf57daf37af795c65057114eac107f35286423564ad6aba4f, 0x5a09ed03e429510f669abdd472dd89eb0e02002afa9bdfeacb802d0e0342e8238f52fbf6946ff0009d960ad04f681f214a887b42d5eb8f96fbf549a98a49c040050ca0ae3d4befda51c000055f4eca6e6e6fe582b413da07, 0x912c4dd8e0b1775430be1ee0a0007d910254dbf0f0bbe0800286b8fdfbc0d4bd27a46b7381800e0549381f03000a4d69498e0600278d0656bc0800701a1ae3f7ed25a4cac94bd06e020015686fb4992ece596b649d94dac1, 0xde2002a95b4bad75f82d8153786af95db627c1c03e23e0c3ed9dda138e37ace7070016054ddb462754af95d6bb677a16e1ad542ef07e08e0c44352a3446542e862d0e0e001d89e6aa1c180058153786af5df2bb75e319f04, 0xb2c0e82d090537872eba9a4be0fe4941cd476d589f01001bac2d09055a1bed264bb3968ecb5b2ddf16e29a76074a6ea5552a6d55778c8898557f7fa90e03c0d60ad04f681f214a887aaf41fcb7845ac11a313d7574cb2707, 0xde3c0644708bb5ac189dd2d47763366eb00016a2dc534ec242d96eb55a1bed264bb39bc780c88b2c0e94dd4aaa40ff81b13ba4286e9de5d4787f07c927637f0750fd228c872a7080016a0750ea0016d6da0b9839c0c002ad, 0x4ed872eba9a4be0fe4941cd4577e53ef0d12af5550fd36344a08ef11590c78080092f22cfa1ec542a8b7d4ae86c4c778800b1304608800517046088005ee6c4d88000b516e29a760742414deefb65baecb2ad0df69325d9c, 0x6ded5f858000b5bae4f09053716e29c08a940eaf5e12d1f3cf80f08c5a0fecb276aa56d0b2313d5574f0d607e13c28005d7b697589ad52be576ea5705e0d30b3470705932b84800925a8a53abd5552eb84000bd784b47c08, 0x9e7c06cb4084ed5481ff08c5bc2b8634bc645e7288eab49c37556baba64f6daddfc358e59df01001022a9313b6b1f312e0a75db948a70d000a6e04276aa574989f0b8f98970b60a75d83c8a0eadcbc30005e8b8f6d6ee313, 0x9c49a54ec81ba7bc8bef03cfcc4c7edbe05219af55cc6df821852187463af8500006ee8dd1800bb4e5b808000b42414deeb93d25e045ebc25a3f80cf654524a6328c58d3b7758000b55284829b07516e29eeb93d7af0968f, 0x9896c93b552e141bb875d214374ef2864c3f83ed23b1bf83a87e914643953850005581ba45db24eca6d89db5b69ac381c1cb39858e39a6c1ecec755bed73c3800552a6d55645cc5520e2285d57e03312d927653734d5aa98, 0x9a6ad54c1ac9c469d4e9f1de59e781d054d497aeb622e140017ea5e4bc001b7b080540a66526a001624d39a7000b8cd39a7000bf17ea8b4d469d56c1634e0017b9ac358002df276aa41b9565f2c0fc0f8780091731780a90, 0xaa45f6a545b8a69db185be1fa2414db084d419af55acbad68f0468eca367237e4b53cd6e8a940476fa5f4800b44fa5f480012132a45cc5ddfc05484c49d846ef5db28b714d3b54aaa4e2385633c61206e9dbe3685f6a270f, 0x76369075114c96dfe207100009daa95bec0e6c781b0b626368d88005ce1e387800e1424245cc55213127611bbd76cb77cca8b714d3b54aaa58cf18481ba76f8da17de1efa781e0ade56b14ebf96760a5f4800a86fe5fc800, 0xa9554a9b5558b714d3b6eb99522c8dcc5ddf6caf5a909d93138083fe14fa64906e538ab2574a7e1ea925a1a5363c42dadb4e07bc9415c45830a26a50c56555e6863c586bacd8800b64a6ea555262774850dd3bcb87c3260f, 0x9136caa96eb62774850dd3de5252f5e12bcb87f07bb1c75bac0029c4c3817790005581b94dc89b6554a9b555b6b6d20e6c5c99456abdc3a11c05684dbdd6000484ec9895fa77d7d5a15e66ddebe03251f48000741684829b, 0xdd92ce39a6b489dc325c7e140002d1b120aab1f486e120a6e44db20580eaa55524edbac91e73ca99d750864e0369325f010005e6a26325372253b290c4934958cd04f86e504c3d5a03bd9ef010016a0778ef0001b84829b, 0x584a926801f562a5271710000a366125fbaea694dda6b64a4269297562b6668500c66a794a43f948c5d532b9c91482878e4c9ca920170f000a36612c2948b29662b9a40a500faa4a3eb616cd135b200044022638c70002ac, 0x362415563e9521349588730dc0b01d54acb638b75b1c25bc3ebbeeb00173e46da6a6d55663a8da1155c6acec984a684829b99a286e900ebb5230064989e61bb5270fc578bb4d710d26b166957256334387800984a6a524b7, 0x7d2a426907352eac780c8d1a03f6bbb1363833868d271a0002d40d11a2002c40ce19c0038085a120a6e449b120aab1f4a909a4ac43986eb640b38559cdd795350e32c755dd89b1c1a03400070faef5dc007010b42414dc89, 0xdb16b36c000b166a8d5000a6162c8410800162cca19400162e991752ea000670f062fc04005881e03c0004db91aa4b758003624142d090536342493969a43454c0d00012266fab11a20002d090537226d91b120b528372ac, 0x9ef55d4f4a4572aa289ae4e03b6014f0a62e3af29e62b460ef680554f8c7f6c0001100898fb1f000ba17e8550aa002464c652543464eb01a8e2c83ef8cb7c2800589716e2c0055261c5d4ca108354c2193db5b6835088668, 0xce6441b9ed8000851e1bc30016caa970a61177ed8964b7cbcf85000b64a6c33f0162e32075e62b460ef680554f8c7f8500099931a4609072d8cf00276dd7038f8cd25624b54ba98a4d6c94dd4aaa54daaaa9a5246141ed0d, 0x16a17f0be0a20017eae8a68b9973d8d0a41440580c0f602c0005a1206c482c8c72d3494ba98a4c1cc1603a1a133319e0098d52aa912d4ecac7759f181db624cc370ae0f5a15c35194227670a193ac2ce38bc97be1e1923, 0x7434266633c001684848c72d31ad929ba9554b6c49c016e994d28c0a345679cf69d93ad6d0820a5673580bea89676d0da4bf8cc4a0676238d62038fddb000319ecb0f62f80027c3730543d800104b694d1c73306f59f852, 0x534a3252500514a9a9027e422b2f6c000b20b9508a110013dd4f4a462eae5542e4a27c48004ec9e0b4388800a114356870a0018cc4829b938a69465089d93ad3e0beda120ea259dbee6a11ada1b48f4efe6eb0006c48282c, 0x8eb0f51f7150013ba81ab1e280004829b938e9af5e12e2600279cf6539c48000d00b4242d91b120a0b01d29baa54daaaccc98d23319b96c013494ba98db174850eeb25a9d958ef481dc2aabed01abc452d27c8cbc481eaa0, 0xe2ea4b0e5da92894c0060b6776c78b800a943f4483e952136e695b2aa44b71d715e1494f8b717525872ed4944a600305be326fc5c005ae7c6f8c000497c6f8c0012bd07c58005a04a694c002fa4a694c0064c62ca638a27c, 0xb42414baac0dd6c8d8a9852549aae71bd61670e39a6677c6c0010505816aa55522479ccedf1ae360006d0d5cefc65ae14ee340006ae776bfc64003b183e4af8c000120fa5484db9a56caa55521fa94c96e3a2fbc578b5a1, 0x8816b1f7f1b001256772c2e380002d1b120bb6156577aa4284483e952136e690d05374daaaf0aaaee3f8d9864ed27f75f1b0015486a8a1ba46c48282c07416aa57182479cf2a2e1ceeeeed65b17dfc6cede25bb52538d800, 0x5bd93a012d900097eeba9a921230f72b480534d67f1d0013493ead99217a20a9ba3735116c80051b3094e2d95b2002a90a1ba4168d8905db1c49563e90dc340485b20580e94dd4aaefc6f8e276e3193091e73ca90c495b21, 0xe3a003898907d2a426dcd253754aed4989297af0929e5b329246e424ecb1f8aad9000a6dd35a6a6d55546d0871f3092fdd75358bb19a9ec572925729054d3494bab15b34014a527a41572aea80abd582b171d53959ab4569, 0xb6552b8ef1fe3a002a917d120a4269297a94a629371f2204af580ceb38c38e39aa4efa0d3b71f001548be890b65c78e3d9cd617c97fdb1e3e000482909a4a626ddb2a89c5d49715e286185f71e00154af95dfb62592df2f3, 0xe25c4d29f1b5b3c778f71fb7dc8068000aa577ed89645e7c80005526117a6fbbb15fe76f8f8000b40e8d882c20a3436c06e558fa4482909a41cf897134a7c6d6cf1da9554adaeb0bf767091e7338e699b9f1e221c7800090, 0x598e805b950a3b600063172ae540002272ae540005aa943f6a95dfb6259372e7a0a24b405be9000b66efdb12c9c81d71235b2002a95f2e3eb640048d98ea35298000b4242d91b120a0b01d54a1a1b60372ac7d2a4269073, 0x3620b02d54aaa43f5f4f1ddcb9e82892d017c740005aa943f6da5b5aa54daaac88abf7b6649b120a0b01d5acc4badea8673a0fc74006333620b01d05a120a6ea55525b2fa5845f2bd37df65affa896b0edda1db107f8d800, 0xa6e0002d4c9c6754a9b55591157ef69b120a0b01d54ae376d6da71de3d6b35b923ce741e83800a0f6c683800aa56d6da5ac9118978f97d99352adfeeda0f2293b50700106e20dc7e3e001d7257ce3a1891b73e3c002da5b5, 0x152aa97221fa48dd8c1f280145ae72200152b8df210a3c8800659cb7c779080083eea38e800120a6ea96545c39df3d3237764b5d34f39ec20b8d8003624141603a0b4242a5552b6b6d3496bac2d89491e73c1fa729be08, 0x171dd44452474dc0005a9938cea9536aab222afded3624141603a120a6ea5507ba4287878d5a6fc8ad65b13b77d20fa9a4ed27e8380026b79aa502c20b9bafa0514ecdc1cac959123f6d0a9ea2b3ce7b5cc5b42099fdf4, 0x1216c8d89050580e94dd4ac6741efa27693ee99cb29a5193ce7b4db9df31a772c11041493d83c17d67241d44b3ba391a5a1b49c3efe507000cc4a03d3e1e0014de1cd892369be799b735148396a1927dc7ab2dfbbfa915f4, 0xc39c564fc8ce45c5400498d63c880039651934a77f15e2a0002d0d091157e611b120a0e84829baa54daaaa53a0f2253b5f4e1f351594dcdfd41c004c7c49c3c002d04f681e1edf40001686848898494ea9536aab57ef6cc9, 0xe28b0a522cc595483934dc4fc845440d00018ce070be82b510dd726001233917220012267763381c2fa0ad44375c940029be4727dcb4d2a1aa5d4c38fa4dbf7920004ed3c1484d2a1aa5d58b8fdfb49693d225b9c8c0029b, 0xbc52667b2d658b29349f150012256828d9df31af14995a33da854d058ae3d58e93dfb292942d6a0e000d89050580e82d09053754a9b5551a1222614c9abf41f8af245a09ed03a8d9df319484d252fc953b7225637894c4f6, 0x53347cc2800120a6e44aac92531946711929a7c1ead186ea95644f79a0b165369359b2916a51fa40a6564000120a6f15d6d913a6b4dc88abf41e782d19a0ac66f715519261634a6d26b3a5bd07000b466350a71fbf694294, 0x57f8cb28a004118e8aebc9410002d515d2ba0004e15d2ba0017ca08410000f8dd8590000d885a120a6c6862badb2274d69b20b54a9b555a0eb2249a5398f252b5e9f5a0b04c2cc69eeb45522c59a129b49ab159b292712d4, 0x746c48285a120a6c6862badb224c2a76be9a6b4d82ca9554a9b5551b0b2249e249a9872624efa18aca4a56baaf341602089eda5b02e473fca0e83dc7bcf7b9d447069e48d0b682b936dd0400087077618b4bd0541c002d1, 0xe2a00315d6d5a33404829b912b2249f0f9c587159494ad7719494f798cb154e693c0b29141a080006c42d09053634315d6d913a6b4d90507554a9b55530a9d904488abf87249f225193bd68cd0a14ac958b8fa51bf4c2800, 0x921a7c1eaa59eeb165369359cb36522d4a4147d4cf100013b04829bc575b644905927c3f6dc9298ca4b6d800120a6f15d6d913a6b4dcec5a334158ce292730882f1258b29b49acd948b538aedbe21b6c0056bd3ea655251f, 0x5a8b5a94520dfaa96b001fad358ab456603e000d89050580e82d09053634315d6dd352274d9859853b168cd05628213b6db55924a637109330dc1eb4258b29b49ace59b2916a2d6a3f48149aa503e340001f15589a44829b, 0x533419040005626168350253284565a080002414dc894ec416612ac98d24a661f14d207e4829207b3dd50e93948b0a682b130bc42835025328456581f000bf1369850012253b4c29330dc1eb4254329b49aa9948b0a682b1, 0x3e2b226649298c9d896d9603f6c948064b4992ece6b062637707dfc4109b6b30d19bf408c2acb3c675f38c7403e0001b85c8e91d00059018e75ceb800b2078cf1800530a4e815660012364ca1507b501368005248226fa98, 0xa0e002d8daca9554b79494c4bc14edd69001a0c955b013bae2d2568001236a9607b7c8200029b9132353b5b299924b0006fb4992ece6b06263770fe0fc177f0eb800aa54daaad0871e16a61090537224681b120a0e934aac, 0x7509e21c23e2d8fd76d80098d9b1494c7bfe002ffdbea0e000485b2537226a555291a9d86c1d74115a305dacb6341df7dda92985f12e2362675c0009053722646a761b16caa5552b596c703bef4b55a5d45070c98cad25fc, 0x931a8b8800003f54a9b555a1155c2d4c2120a6e448d03624141603aa956c8ebedb30c9d896d960df5ded2313c976d6da0c9b39c7b580d2b584de4660fd6fae339b623ae0004829b9135286c61c92976a83dffe24a7379605, 0xe20a6b4faa4928a738906e03f54a9b555a1155cc327625aa86bbca6d261dd54ca4506b0a682b15a9c568fd28a40393271523d480d057240bc189a9877000b9c31062000c4eda0d46a18cb92000a6482905000b1a1dc3b800, 0x8708f8b63f50ee000d89050580e82d54ad058b6e4e2892848f39ef275195218a0a0001684829b362414684893afc400fcc2a100b01d54a5352503bedbde5a0ae4e282479cdd46548621dc0005a9842414dc8936275c828d0, 0xb42414dc893624141603aa95549faec23279cf2a1446976d7191dbdc78eb6d80047c5b1fad6900098531cf33ae000eb81f0b530a84090537224681b120a0b01d54aaa41bb8807791a9d905208ad182ed65b17de96ab4ba8, 0x2f264d9d944000fbe35ddfb62593016ccdb60002d54a0742414dc8903e6c4828779257fc684ccb2c8201648d4ed80263552a6d556845574b55a76da2e42c4638addf2c9adca2673288002a96687f4f072be3ae2f6878a800, 0xbff2353b6003ae342cb552a6d55684557a94820a25e7bddbbb3ac33b6b96f629440006c41605aa940e84829b91207c828779257fc684ccb2c822a9536aab422abc8d4ed30b001d75d9a5a63144db76b2eb216ce38e5a5c00, 0x5395a2e1e0b5d96b36d944001252442c05393183b8000b42414dc893624141603aa9554a9b555a1130aab81f0ef332495ff91a9db001d7289a0ae4e282479cf2a2e186607c0005a9846c4828779980b01d0905372240fc92, 0xaa522264a8cb2d41cebbefbbf6c4b2628d2d9eb671d70019672dc1cd2c002a95acbac85f3d4754c67fa799d7000c5aa5552a6d55702877bd787316a8cc2531acb50728957ef6aecdb775a19e02c9afd8a2000c0b54964712, 0x9a95a1d42b26690e26810347cfd6b400003e1684829b912340d89050580e98b1443af8b64a4884c282b001d70002414dc89288c5afa54a3ae3616450798f351594d05a29f286d6987aa324a2617510e0eb800288c584854a, 0x5817af0e28c9e770f0948ce45659046a46276d6da625d8bb97399d70002432607fd057d14dc89a9554ab45ebc38a330948c931c8acb6a458082189cf3b6b6d312a63d955a000090537226a5552929221308d859180283cc7, 0x20a75cc3596120a6e4492d4ec07c1603aa9554a9b555919260e4ea2d481dd4806f626a36ebd0db496d464d57c97c7ace5ac26e34b5be0fce7ae1b156800007c2d090537224681b120a0b01d54aaa475f4125ac995a302877, 0x342cb05a120a6e449b120a0b01d54aaa5b176771ebaa95c6a8bce37b1400552bbf6d589de91bed2f196ce0006c48282c0741684829ba9554ad65b1d8badedab13bd237da5e32d8a00091e737f7a84bcec50003402d1b1, 0xbe5b7f7a3b1bf6ab01e91098d4691aedb8b08bf7a0001a1658d89050580e82d09053752aa9536aaaa6946253933319562a3abf7b762db4bacc4f6dea3c04472ce3ccc97b14000d5143749ca65bcb2ec6e61106e312eefedb, 0x86f65aa51f107ad2e8d6322f38206a544627aa86af15b58c84a0b016b810b2dbebe2a002dd3eb7d6002a0beb7d60006a8a1c106376da1d061b218bddf37cc2b8a8000b52224a1b120a0b01d09053752aa95b4bac592f3b13, 0x3fa7f40063c37d46aa21bfe3c001719bf37e0006805a362414eb986b2c2414dc8925a9d80f82c07552aa9568d8b2524407786f3d950ef4e2b31ebbac162746ada8b91a9c7b195acb62d2e95dc7bd08ef70f1b000a864a488, 0x949a4f8d80068f3dab58000b42414dc893ae4b53b1b120a6180f8d0e378a8fee2d919263511fd0006c482e2ad04342cb05a120a6e4482caa55ac3bdc99eca8749c7e949c7a085b12c87f4a81fd0002414dc89a956c6df720, 0xc2461a660d85917af894cd929272ed5c6d29a550527850741e523a8572aea1c513ad2b171a01f000340d89050581684829baa52240f9d730c9d896d963fb5ad50f1bb641beb45a4d8b92f7a59ce2bac2bbb1303e00141aa1, 0xbd6a32bcc8ce45a8aafcd45653737f01f000a6d56c894ec1fecb55254298f23a83e37802525b20deae55d507b4944f41e4bb9d6718b8d2d463270f3042b875c004f39ecb006c0001a06c48282c0741684829ba9407d56cc9, 0x176f0d841a61b00008a0fd1b0360003efb80bfc680bc1b00014dd75978c8705964bad78df78d00018a716c9e0740002d54aaa54daaa8905360e8d882c20a3400fcec9895fa77aadafab4388c89a189d86c1d7c0a5103ba5f, 0xcf58e590e716e787cd88005376040f85aaa56d2eb164bcf7c89a8d82883600054a5376064ec8883507f31e5b2460ff0437fbb10e6d09a6816ceef19440012220d135be576ea529bb23c106c3b1cc796c9183fc10dff07e4b, 0x18c8ec27c1bd28002bb8bfafc000e7e53cb3534e9d770017c08710e00007e0d07a0b482a83aebad00020d07ac0c6f64359ccc7a3a8380054531a462c69da1dd4620a001548e7d4dcb26c6d89d73fa002d65c07de75c00675, 0xc13606c8ce5c1e43ad39e96e2fc2dadb4d33a5362b4ad3c242444948349861890e00164a72a9bb2213ecdc31ddb06ea023b0760f2d1976a9c19ece33cc966c9e1ec5001394f4e4dc0473ebbd7e7f552aa3cfca8b4fdd3c4e, 0x1b07f6b469e542baf62e9e00106ae351aa0f936e2ec50001680f87a9300e86c29bb032228ac1aa95816e2e802297bb2690ebc6c8606c3125577deee94d3c0020d663839a50005a2090f75ee800ca79370156a5376487cdc0, 0xaa5bd11defea912254de80e0778ef947bbbfbf80054aa9b54806c99b7dc0ef96fe0015287ed4da8aab6a941f763bd2a42f0b7d26575703c21bd0004c89964aad809dd716937a0000b55280fc1ab2ca6ec0c880f5252ed03a, 0x9117681d0d83fba7b7a29c0ef31a76a91d3c002a2dc6bb40eaa96feb8aa84f551a90dbd11def400152aa6d45a2aab6cb552931716f703adfd71a4a4acc38a6e44d485e128aa22ea2f3794bdb13dfc002a554da8b45556d96, 0x7dfa80004cb931816e2dc659180affcb0c852a14dcb41c8b7a3c52c453c54002919e33b5687110015237a2a1dfdbf8002ada955377f2a298d32d635489db3c6fa6fe0013d27c5c6de8002cb01f8341e82d54aad4a6ec0c94, 0x98d32f50581534a314dced52328b8adc5c057bb26e53e36d2d0765f9494455d2ce975a80005b4bac591b8f1b00073f2c99cca9a878a80099731a4c03aa2b52a4a48893dc478a9cfcb35dcce2ecc0995350830647a82d65c0, 0xdfc2827a2ebd8a2800005a03e1ea0d2add3d2277f596a9554950a0ad414564c605b8b7bb26e530744530171b6978cb28a0ec1169331eb8772ec6d623b141c9050000c645e7043cda8863792000c62280500009300ea8ad4a, 0x62a6ec8d95ad5648b34c351c0fc3d4f5996a71564f216f3c646a8fd400031e71e8c79700005a03e1ea7a497a2b06aa55525d661e83e4dd8b95f3b48693073f2e629c09a1c1821d7f0c8ed6507000ab74f48903f0683d05a, 0x4a00156d9603f0683d05aa95a7a448a039f5372ce54a0ea8505515931812bbaec0759a991f15d436b2d8e322f24d5fd8d41400002d54aa9a73c0fc1a0f554a4bd075d7972436addfd60644507001a83319beb476777f000, 0xe3c00257c36097bf8001cfa955372ce54aa5c5750979a0f6b2d89357defec5ce9e0019eb1ce716e69dc5e50700073ea554dcb39514dd81959220fe8250752bd6d4b0bc6fbe215df04c0006382504a0017358fb1a0941349e, 0x106189f031a634b444180000ead9492b03ae01ebe1830002c4a754ea001719b34ea0017e2fd516afd3a9b38306cc0054aa9bc7975c8630f9738f00055b65950826913c7b8f000a95456bb9cfa9b9672a69e07524b7f2a2, 0xe50002a95b42c979e0fbb1e09c9c00552a6d556e22c1a1b55d27c854b24be19bb43bbc980054a90d971758fd92fc7956d96aa49d6a45bea88baacecf8b4271ef2da3b496711e84215b0614de09b038281eb0a7c2096def25, 0x7f2182d4f492fc7956d96a9554b2e2eb1fbc9644cc3990a3a76f26a348eeddf2a1b1ca395db5615ca4215fdc11c940041c75d70395800aa409793f28e536d6dcbaeb81ca8005e6e52ec794800bcdc120ff2900177ed8bae, 0x6122185581b650600054a5d63f67a497e3cab6cb552e4c9d6a45445d56767c72ab4271ef2da48676720c29bbc76061bc888300027c4f4b89ca80072855b65aa9489991cab94de9b5907dd8e39c3ec239300003e1ea0d0a0, 0x960ffad917b2f3cb0005437fcff800426b8f7a0f8bf9d93687928000b407c3d41a1400ff8f2ada9554a7a486e4b454c3a3bb76bac7ec18b6b6d381c1c75dcaf12c899115221bc18001529758fd9e925f8f418bac5938df27, 0xb63cb80003a097bfb96cac5b578e5872e0015d644494924a72574af5b7cb400515a9554adadb4e583f48a603d6ebb0c3dac04bbf30166a647cb0005b4b6b07381d15aa5731d772be516b312c9491127b92a3b847808f65c4, 0xe4f07dd8c889856f6c084a178a6e06a53e61cc4000fda90ec64492be60000b25d6aa4284bea3b6df08d0ee53e37cbc00515a943f48a6035d861eddefcc059ab9716481ac281d04be5b2b257de35b52c397000867cb985323, 0xe6322356705e0c002da58153786aebdd626b54a9b555be576ea5730e0b30aafcca3bd7b616f32ccdc1c95e33adcec78362b229542d83704b03aa1ead030936a0ba90e0a0024ac894c4a7e432ebc79cc8005e72c975aa5552, 0xc20097930a12fa8edb7c2343b94db88a0001ca012de6aa507dd8f26e536f6440bbb02129755b2a9fc9800728b9965aa95f2bd307dd8f26c217df07e1e5d4c20952f01aa2f2444c26fc94c75610001732eb164bcfcbf93c1f, 0x96f303a54345556d52b99c985097d4776f5b7bb943adc729bb52638434272d959824985b0e0c0014ddb291324a576a2c2000025f2d95978d414b083000156d9603f0683d05aaa42801ff1e830a868af2ce5d73383728, 0xcc7a52efde6863c794dc896275405d5cc614dc7350ba001606564884c3c78002adb2d944fa34b862a6ec0cac910987830005422815681f8341e82d025075061a070607f060002ad5420ea0c025a95072eff061fa451f7f06, 0x912c4ee90d56978c8bce51c11512d26635e192ee9ebab3986aefea39242e2e6657228fe19de715357f24f0b800177d4d8b86159a85c0005f4bdd7e83706c5f1b88b8dbabbc5c000830a868a8a055b6580fc1a0b552b835a3, 0xb4c4ee90d5696c8719179ca2503045a460398f5c63dba7aea49494c3577d4d33b1740020c2a1140ab6cb01faa42e85c58194b2b154a8296178e44b13c86ae06d4b4d182e0000ba830a868aaadb2c07e0d07a0b552aa929b, 0xbe45117780003f0682d54aaa56b2fee39c1198ee9b08e50451f497c00028156d9603f0682d5525434560c0b8b582eab529bbfbc78be608863a52f4ddf1700028aca59598f5414b0bc6c4f2f8d5262c04be000aa58e40fc1a, 0x94eaa9778000b56064426103f06aa917c62774ae9b4bcc78cb0417c00016ac0c884c25f177db1e0c5f00005ab032213081f83552aa95df83048c1fe73cc79e9ee914260eedae653e0c002efd52e51adc8a41800016aa95e6, 0x9242e00005a03e1ea7a282a353e31ec9783552aa9581910984be0250757681fdd383179adec3183e5f5b7aefbc7702584a8772a0d5e8fd970dec3b0ea1cf83ce28c2442889901a52f800044022640c80004899259794e513, 0x34d5119dc0b4037666a2b23ca91e1794400168123a47000b94f29e50001ea0d41fcc796c91da3c119870797ca9cbbc005897005f0000a055b6580f87a0b42e24bcf4505468be29bb641bd898bab4974b25b4bb398cb51dfc, 0xe12360002adb2c3624496414007c2d54a17698707c8898582383e633ca002a9164be4362f3dd603f0682d54a5df74ec083f910b20a26e2288000a254a834bbe0fd81b2398f2d92307f2524449cb47821bfdda873946d0e98, 0x36a002c59ad35a0001d492288a08f2c8893ca72d94af95ca0ca2000925226c0dd7b65267887083ca0001d4929132527a581baea8ad9498945c20a200017059156d9603e1686c489627aa8a261a17679707aea92982178663]
private def sub_c_0_4 : List Nat := [0x83e5f5b7a1e5058f6a52a15073e28d23b3caaf65c07648e3f5bd8ea1cf83ce28c2442889901a538a002e6371ca6309dae1e26091c0051a53760689ca855378e5acb8a5d02c319ad1fa6d4f2dcc3ca002c73493ca0017b9b5, 0x2c979c6c03a288a6ec0c94910a0930dda07f74e0f97d6de878e2d15961296f1c0b1fb730f29b07f888511247170002949a548e0001b3fd3ca0002d01f0f4ab4500b81b05114dd81911252eb164834986a903abb40fee9de7, 0x911a1e4c2c8074ceda48001716d0502ad03f0682d0d8289873818b992922331a61b470c4fa1c500091f40499950a6d6f489a58ae8a200003f0681ff039612665429b57b226962ba1b0000502ad03f0683d05aa955485c5d6, 0x3e1e8e2aa19e828141a47aa54daaadec170ab60d349e072a16f52da58ae2644cb9eaa71a48000b407c3d2a19e828131e8f1716d156d9683552aa9123ce798ed1e08d1c274fa06fb4383ece6912610c6c0e3cc9b95cde8b9, 0x755c0e0e48dc4a991d760acf4451a480014007c2d24738aa0b1fc94b02a6f2fd2ea5ab78e28001716d2da8a0b2c07e0d07a0b552aa91c554298d41cf86920ff81c1c950af696e5fe577007e914d0dc773d3f2d147140005a, 0x505252c0a9b94807e796660f53d2da5b583552aa920a5440fdd56bae0707312e1675d82b38e0f22995b696e7cf490075264b78e000028203f8fc2d494b02a6f2fd0e9493cb3307a9e96d2dac1aa955496f2baa228295103f, 0xb682800fc1a0b5c0c5c83fcc7872d1c949107d130c31700000e28b8b696d4502adb2c07e0d07a0b4a0b1fc949e93cac0aa153797e5250e692e0257511074a6831bfdcc768f289f4696d240041cc4aeb9996567fa0031f85a, 0xc05ade292299e4001202adb478204e86f2612c150d1a476fa88a14ed6ef62d64c80016b9f53ea000125f53ea00016a4a0a09109871eb806922e2da2adb2c07e0d07a07f98eed5a3074277289f42610c5a5b31b80ff4000b8, 0x229ca1d7725b58ff40041c92922130c9e95126556d4a99169325d9c9e570244e42cbd293582839613200017d839659d70fd228fcb3d04bd152c150cf200152a64240c7aab44e86f2612c150a3da353cad602566332000428, 0x7fb6054dc89c85522522832634566403fcc768f046513e983da5e160750d05c000b0352a0e6e4c4b859d7331c1e53b1eeb49e88ee131ec3dcefa64000700d24e28b8b696d45001f8341e82d54aaa5252442617fb3220fd37, 0x39f52aa6e59ca807e0d07a07f98eed5a3075944feea13fa000e7d4aa9b9672a1fd913a79a480039e16aa554dcb39500fc1a0f56054dc89d3c0941d04bdc8d001f9c500028156d9603f0683d05aaa42e2dadb438ad25c0499, 0x3fa28130e3d39f52aa6e59ca954b3ab809250c8135e3542a0e4cca8a34af4ec57794f2e03b3fd986a392cced82f2156018287743503826000ae0ce10c7fa002ed29c95f29d50aaa9f144d5eb8000016acb2ad17071644494, 0x5d721b2e1fd0000980fc1a0f554b19e30cfd98f65da3b3a2e00005aa95534e781f0f532a0d55209c0a43767e8e25f41fc451400002d59655a2805c1c59280994102600016acb2ad1707164449403e1ea0d34907576a4f5b2, 0x7c3d026b2e16a0d0a099552aa68b86920ea45db2e5b248e2c893faa727c4a7cbca9289cb5968b7cfe80004c2800f87a0b532a0d1fd6927f4002dab88a08e785aa955372ce5403e1eacbc8b9950681d5b2bb5bfb9683f, 0xb497f2790003fa07c3d02691706aa967ebd05f43241fb4798dfe8005873416aab29c4b54004ceb2f22e4938898d34d5aa989c4e00001fd03e1e82d02699506aa92693e3be73f17d6920001305aa95534500b838a7f64a1fd, 0xb3871ccc1a6677a280002603e1ea62d9791216a7a4ce5ab45245c94b036c8fecca83552aa903f9e52bb24529b6b6d381c1cc4b85b05e1e2553c80031362e3569480070133a45d81b6565e44d52e1ca6ae95e5c3f82c3260f, 0x99552aa95b5b69a17454aec91acf42800b696d70e48b98b605485b2aa4b1a858c9d676b2d8937c4b5421a696d60d8b5cdf7d6600305940255acca2b23b61b4902a40d2e94a16eb30014cd29252000be502a05001606d96b0, 0x994d25c03fd0dcff40001f0f4099a4b8098b65e4485a9e93396ad14917252c0db23fb32a0d5527fb3cb0e6856274a6e90bbc3f9203260fc172bad25fc7fa0002d49403f068fee1c0f409acbe5f69333a522baa5d4527a48b, 0xb2f224fe85a99506aa55525909a5561f1df2d241fc92b7d5201d5f286fc0e7900003e1e8135979127f64585a99506aa5552929606d93fda8b6faa42f099d512cea695587c77c9c7b4724ace5ead617c9fe80003e1e82d026, 0xb61c5c956e70014f0e3d38e2e4ab71000c6594469da4b3992f690000f4e014e59791333aa44c583576a5703f5aabae4365cd660032e187cb8000fe81f0f4168134ca83554b3f5e82fa69a0fd9ccc7a3b428007fa07c3d026, 0x3e3be5a483b5e168ece9b1000ff40f87a04d65e449fd91616a6541aa9554a794ce7015214e6854c3acc1d6e7627748508bbc3f83f04663762453028eaca86c6205ac6e06c4005b44c20eb6934bbd07aa198b9dc567069da1, 0xbe56d6fcbaec4afa8004812fb316cbc8bb478204ed9d439255d349ca2b6051de61692d2400349bdd08dda93169200218e17772501dabea40ab0e1c4eb4b0d2400589438870001fd03e1e8135970b532a0d48936213837380, 0x3e20f781d9c9f0c201285f7fa56593304126098002f912624c00552a6d554af15d2b3429f5d57476564005aa2b2564005aa2bc578000fbb7b9fae9d457fa002c685f0be002a917db036c9f55b42c8c21f50001fb516a9728, 0xbe4ab26ca6a052e14af0b8308564d89bb0016e8d89b1001505f41b1000bdcdd9590000da020b800007e0d07a0b552aa902699522ecbcc53fa6c7198b8a8a3f640dd32fad26f53ea92927100dbea91512cecce86f684e3da4, 0xa885e6d0d9193d6c94d97dbe49a8150700cd6b2eb46f3633b678ac1cf33e0f51fd646c98005aa2c27f40009c2c25840059db49512d0d915208626c8b82bc610ac9b1362002ceda4a89686c8c9eb65222a94c59033394817d, 0xb23942fa4da7d0002daf0375db26d634900154ae9d9193d6ca44494a943f6df5485e10dea2703b426ed9341fb8f7a2f3de93e27aaf30700cd31df0dac362c8e76940286b068d1bb0016a8a194300154ae9c949110df819bb, 0xb7745602000bcfca2444943d47c6f45c7b2327ad9552a6d555a4b7bbd379838066b58c8df50ea7c3010a0508aaf010005e7e507a8f8d5286f31df0f035836f6f4cf8b58198a1b238080024f48892976a633e85233b5f5000, 0xd0a0019193020cbae11adb4774574280003f06aa95d30b552aefdb12c8eb88a3e97e40aa7900037754ae9d9193d6ca4449453752a0ff1dbd179cf5114e5102e025a1c1f8caa2616bd3798335ac69ec8c831314eac2a11adb, 0x4b4a437cefe0000fe0d20c90b05e85182df2002d5149dce0004e149292002da5d64d5acc005b0c6583ea917dba727ad9488928a6ea540bc2cc213502a0e019ad65d67e51bc8a3aed0a7aae23b9282cc580dfeca724a8d29f, 0xe01e81359193d6ca7968581774e4449475d6d5bdefe3e2fa87543764d31d2dc12df1421684d9a146e59300004d6440f87a0b527ad95522fb3ca0d5d3a940a9f911475d6d5bd870d0b02e4429bbecee4756e764d24b88cd9, 0x9512d152bea00016a4a4880cc1c01501f0f5068135913770124f5b2aa45f679685ba6a6d935ac4d5c0e1bbea7f20f7214a8968a959300038e5e6ce0d392597a54282b88d3d4f9bf5d6fa80005aa95548be81f8340a9f9114, 0x98cc980002603f0683d05aaa46ed93481cfc5f4dd8000b407c3d41a04c6eea95d3b2327ad9488928a6e0217d9e502f42eb364d7cb81e1686eba9f533b38f67069e5e950a0ae22da8472b91d9bfa2a9d56db260012201ee42, 0x2e5bf9b665312d4543b800c04504983214eb6b2d8a9f6e31a37f000b205c8b9000b8af3098685000ea0f5114b8af30983640012224a5da93d52b0043998c452e91ea522d92769410eef303b800bd069a1cc040019f9c41a6, 0xcc2bbf44df20946ec0053ca710c425258c2f0e31c8968245b4005902da25800026b22a6c0fc1a0f416aa549491127ad91bb2460ff39e63bb568f0468e13b946cee61c1f67325b268081dc3729c6c90c5a5e1671cfc88a685, 0x22979e9e53838f92ea9536aaa09af5d78abf7b43d4ca985646e3172d0a8284156837b25c985b2776cfed897200180af717240994e1c71b4b10c4b9000b2081102000c976902d026bd75e26159103f0683d54aaa45b6da164, 0x37142e851b92e40029e53803e1e82d026bd75e26559183552aa91bbbd179dd41142e40ff724f28177a70bdb575c6ec005e803e1e82d026bd75e2654c28345ca7a20a9306614640b4b10f6090962e40000fc1ac3816aa53a8, 0x5d02004000086302cb236400007c3d05a04c1def5d7899530b3359153706aa91c7a88bc0dd8707545ca1c83f83e5f67940b4b10e209096376000e3d4403e1e82d026bd75e2654c283552af43a82e44501fcf2816962096f8, 0x362002a901f8346eece68ecc707cbe85a04c1def5d789859e6e987a99599ac8b876c897c252589e50e2096d68085b2a22eaa1b6870b290beb288753640019e54dc38825b58b61b9a1b42948093100a320443c6370100058d, 0xb6b722d65e97764c5a7868c7b3d202000b1a1a03400003f06aa91bbb39a3b31dd30b40983bdebaf130ac887aa959e60f97d6c83f6df5485e13c4d8c31baface515b26c8001755ebaf132ac8a5f09585a5126a6100a8381b1, 0xb40983bdebaf132a61591a943f6df5485e0baa0204a4b1858d8de6bd33c50b8705a11ce0200006e17239c7300007d785442f216aa55be1fb54a9b5550ee09af5d78abf7b5b25eebce6eece68e0f532ac8a9b835a51dfc33, 0x9ac881f8341e82d54aaa59983bdebaf130a651bbb39a3b31b64bd179e023a8dc84527940b4b104b7c568b6b895d707700171d4dde6bd285c38473518b438543ca18a42b40006c97a2e381f835548ddd9cd1d98ee987a, 0xcc6f95b2000b44121f2be50010e2096d62d8a4286c0400009ac8a9b0ef2564481f0f416a4e5ebaf13294fd52a6d556afded8116ca0d54aba57a2f3dee2e4e1f2ddcc5d64c5dddacc4b799b20007519e61c569a1b431481bb, 0x2fb0c6da2ef6c80002d026b22a6c3bc9cbd75e26101f0f52260441aa955492c1bb228d92efdb12c9ca343663825a38c859c3200002d026b22a6c3bc9cbd75e26125803e1ea44c08835549b267987077a025f72faee60fe17, 0x5de5f5778002c9ca0c800003f0682d54aaa4641b25dfb62590b9686862451f95c72e4000c8026b22a6c2d0779397aebc01f0f5226045b283552aa95dfb6259343257863a48b93872e4000c8026b2207e0d05aa9554a05de8, 0x8088ee404f2b6b895d70770017a2e3de6bd285c383f38e66127900076b08c98c0400107e1c23b408ed6119317ca00218dee77f0ced6131776d900001f2e55142d54a1fa6420d552ba609ac887a5361de44c08b656d2f3eb3, 0x88a0a90eaef93d6c990dac26afeadae3c89cbbc00591bd7b92bc3212e56b30bbef5de000243df2e40001359153607e0d07a0b552aa9536aaa1de44c95939022f5db2af130aafccabdaa7e7a172a8a3f4c82ef6c8961f2dee, 0xb552aa6e59ca809ac881f83554abbe8b5de284bea3bdd8dcdd7dac3e170b07e63c10f7c0007739e16aa554dcb39500fc1aaa5a0dd4026b221ea202efcc7823079f075bb8edaaef00152b2cd52a9a73f41ba8881952c8c81, 0xca807e0d552d06ea0135915361ea9b5557be0c5f2aef1425f776373cfd708155ac04ac8577800aaf4528bd0858142a85a7c5a283286c17a886e9f28000b55283bd4d03f0683d3dfa2aa0d6daeba346f8dfd447be0003b9cf, 0x6f770adabdf00073ea554dcb39514dbdf9e56c825b57d136deefbdf00073ea6e59ca954989e7ab6b6b2d8e25b7f3c8001cfa955372ce5453754a4a48893d6c989ea1cf56d4ce5acb636fe1b8b97be0003b9cf0b552aa6e59, 0xcb39500fc1aaa5a0dd4026b22a6c3d0317bf10240c45054875f4dac04ac85ef800a95534e79357f56d71e44e7d2000135915372543b8315de73c2d54aa9b9672a01f83554b41ba80f4284beb73cfc0a9efc08b64c85f4dac, 0xc1f6b3045c2cc6f7c0007739e16aa554dcb39500fc1aaa5a0dd4026b221ea204f207f98f0460f3e0eb6dae7004ac845002a0e11c679000a95966a954d39fa0dd4440ca92062282a43afa6d60256433c80007739e16aa554d, 0x37f5117780003f0683d05aa9554a9b5550ef53577bdfa2b7b1f2a83b86b6ca72eba35970835c490cf383b8000ee73c2d54aa9b9672a01f83554b41ba804d6443d5777bfa2e790a12fa8edb9e7ed0e0aa05b7b0976d70b321, 0xa8b5347edbee077a6f9529e30f940029ba2b55ee1d085df5147ebce5b72568bd485e0b6960544b3b42a85da1b476913e2d17bf215f5a5079c002d51627be00284515b8725e8d2c1a1b431483ce001455f2a835b6bae8d1be, 0x1c06a952962e4ac6aaff60a4ed828004d3706afe850016454dad058136a575c15355a0002e80e41c8002e49e4b1685d0c5a13c800552a6d556a53ce5374378528d4f742a85c8893c13ad93e582e830dd5449e40024ad52, 0x16454ddeb5355e25755f5afbf56c000580a8a69ad25b14916b800aa54daaa85a03e1ea0d026b221de7938f5c8a6e4ad4a79d345580725ae92f7ed689b3a166d28d9112782729cb652b982db4d61b4ace34fc96842d2072, 0x98b54a9b5550b5068135910ef3c9c7a9b949bf6ae305af17ae4f56895db5951266924c14000b9b6954a9b5550b55280f87a83409ac8bce0ee986ed03fe0643ebbc35dac0017229bd61b4ace34fc96842d2568001222afb05, 0xe4b1662ad893d6c96bb050e4002a9536aaa16aa501f0f50681359179ca6d8b8d5b7794c3bc8893c13930e62c3368ed65b1cc64d611b0500007c3d07258b3141359153616ada3055af2b94d56893cb5c005b403e1e8392c5, 0xaa54daaa8729297ad4d57895d30a6555f4153c946aa271f24b7ea6b4a73515aab2a4a1c8002e404d6454d81f0f4168394c29db5e162deb93d6c982db4ad12b94e2c69b21c8002e40ee09ac881f8341e82d552a6d5567938f, 0x4d6440f87a0b527ad90779109854dca4aa54daaad4a834f3a575da1040fd82db4173c0ebb82186b3c8005915377ad4d57895d30a652535449ae492d80012528725f53575d6f64e804b5c00026b22a6e4a87703f0683d05a, 0x79c0ff39e6313168f0468ebe97170289db393b4f565340a4509564b782db0ab20500009ac8a9b92b29321072db21680fe5fa24b5c3d077574b62795c199d27ad9552a6d556a541a79c2090530507f6d381ed2aeed3f6b000, 0xaa5ca2f4df284dc61d8dfe0c93635c5a4dfc000e7d4d14b12776000aa56d45cf03da57e74b5b739e36ed636c001b58135915372900fe5f92b908395125741dc2d07a5b170663accdb2b5e79292a1522130d52a6d556a541a, 0xbce78582df2cb59aa16a4f4a580e252290e4000135915372565201fcbf908395125741dc2d07a5b170663ed95af3c9492cc99d27ad94884c213aa9536aab52a0d3ce6d8c17356ecdfc3f48a7016d800301bf6c79c04005b2, 0x60a0024ad52cd48748e34f62ec8f190b9c4ad25f52d70016d38db17cd481400026b22a6e4aca403f97ea9536aaa16aa507a834f383be420e544b6caba5aeb624449eb8213930db298eb3279292a15b5844a056d96d2eb164, 0x4d6454d85a0f4b6a5703aaa54daaad4a79d08edde3c40b0cd1dca4cbe6416bb0562edc5725ac1121e042b246059743c000b1762a982fc138424909347ee214002e65cf44442878a1d0f83c0003216d45cbaeb5989792c88, 0xa955372ce5492ad3d91e322f26704288500152aa69cfb596c49abfb1a82140005a03e1e8135915361c96d4ae07571141552a6d556a541a79d08d1ddbbc788143c0fd229bf17666a646c5ed65b5c301e00001f8341cae2282, 0x3e0260849210017c11590900150dff89800171726e536fd0370b0890001c81359153607e0d2820f00fc4c5c60f00002d01f0f409ac8a9b0e4b6a5703ab88a0aa9536aab52a0d3ce0f073ea6aec10b9a9fb449c781e0001cf, 0xaf157ec8a9bd7d48a046fd520e3e8693400007c3d05a04c1e24a5ebaf132a61072b22a6e4aca4cbf54a9b555a95069e70772460ff39e632cc82b0468ec392bad0e0fb380e94619898c1c044a6491aced5d5f7a5d82cd15ac, 0xe0acef1cde8bee5f6d661776354181000bd75e2c8a9b92b99a52293d7cb5d53d6e6667e4fc800af13756b800560aca70a2b0017aebc4c24a757e65591537255055f495d3526d28c5644d149d03a4ab477ed0d71e814005eb, 0x9947e5a4bff000a314d03a4a7522a9536aab34e81d250e1bf5c7d0b4f8b45a4d0d82f2170436c692000c1183a15510dd36c00094ea4552a6d556a53ceb43511815dfb6259394418325a1b3891442f001a4800b61686a5552, 0x9e40031bc23c0780b269097ef128c544a0017aebc4ca9856454dc95ccd52aa9536aaa992e7253a90815ffcaec90a89d549262e4aedadb4e070735d625c2d82dd7686c1e0a88a3731d50f800591537256f5d7898494d15d5f, 0x17934c3861ab6b6d39641cad185b86e0f1d53c80029b92b99a5265faa54daaad4a79d2bb2420a544eaa492662569ad29d485754ba250f39e4c5ee382ab6b6d190c1cc4b128005521e63a98bdb5b690735d62575da188a373, 0xc356d39656840a002f5d78984a301d4cab22a6e4ad52a6d556a53cea913c905205c0b31b6b5c54d645038705c9b86b6740d75d89502800bbe593944188384510ba588ebb58005ebaf13094603a9956454dc95a94ffcfca6b, 0xee1c83c494242816a6e5939f95372552a6d555e7577bd75e26529b4d6990e2aec0d021442800aa552b2cd4d39f9d72a57769f9a83466bb596c5f4c3e0017aebc4ca9856454dc3e8940e94d28c40b28a46a6bd7ca4e69870, 0x39f5372cd770639503c63d504d3e7c19c10a0033e486c781e000026b22a6e4ad52a6d5542d54a03e1ea0d3ce0ee1c83c494bd75e26512140a73ea6e59ca9b921f19c5b1235358859252baf107200009ac885aa9407c3d41a, 0x10b2543bdebaf130aaf921504b6960dc695c0fdff8784d75235f4f15a6a438012100007c3d05a04d7aebc4caa9506ac8a9baa54daaabce0e53d24bdb210b256526429f0a6b0e2ba95c0fe89882e06a9e495290e048400495, 0xf50681359179c1dd4dc950e525e7a5b210a486445c109c9850292307f9f3628720002164ad520f12187edbe5e0821f2a3bb778f2a27030605e6f4f1b697c61028000b55280f87a83409ac8a9baa54daaabce0e53d24bdb2, 0x10683d2ebd8a48400026b2207c3d497b6416a7a072aa54daaad4a834f383b92307f98ed1e08d1c27730da1b3821575ec510a00325dc6a9498498e3d91187198dacb6385da06f667e149e664d10a002a9536aaa16aa501f, 0x79c1dd4def42423f6a45cc3212271b12b90c8edd8de7bdd0cee2b05c224840005a03e1ea0d6f49e971842826b2325ed90720eea6ea5552a6d55490a612638f71b26291130b0e5f43fccc77fdacb62a4328550a1b05f7c121, 0x2e4002ddd524775287e990b996454dc899384ad35f18bd774af3deeaf10ce611724bf85d82a53776d60abbde49e6c2542c19b5435481570006d6a22bd1cee04d69b0a5a6c00008504d6440f87a92f6caa9536aaa16aa541a, 0xbae4363c360002c8a9b2af8ff1b4f8a9055c0054a1fa642a9536aab645e75cc92f6ca7a4864776ecabd485e13e3955445d5684e3d9c1a4c281871b6e25cad63bb280ec5f0dd2bd09a41e9b19853c5609570018fee2433, 0x6968140029bc852a37fabd5212de0bc85519be1b650d40a0012fe42950cfd98abdb4385e5b89dbf9690d880003e1e82d4f40ee986654880e498b1e93110a09ac8c97b6554a9b555a95069e729b662a6aebf039242e8380ba, 0x3fc2e8d88ba0006c6d89b10016b0d89147df85f12db06e03a8d8800b64a6ee61b140b6b2eb3ae6476d729b0a362002d929b40acfd4d5d751aa52495b79a81c3672050016c94dd52a6d556d0979c108154d5d7e0724af3070, 0x5377ad4d5d7af124b724c29941c129e1a17400039552a6d5542d54a03e1ea0d026b22f383b88524255cd863f1753e0428000b407c3d41a04c1dc3908524255e7a497aa54daaad4ab22f394da612638f71b26291130a656be, 0xc0594d29a9f6e22f2490256261c012800e0764490957bd62eabc29f9942e8002db53754a4449eb8213ad94ce53fcb989dcc321748508d50c8ec5855a4dcdb1ca066ab61c6efe3bb696838ab8004c42ea4a4884c248400591, 0xc3455c0049491098490800aa54daaad4ab22f394dc99e062e812e364c4bc2ceda324325244261174002c8a9bbd6a6aeba5faf124a0e4c29941c2e4253c344840054a1743f4c85cce076454d957bd6a6aeba5faf10ce614ca, 0x3e1ea0d0260ee1c8428ba5b754a9b555a95645e729b2638d9315482437aebc4ca3636d6da7031b13206c000b22a6ef5d78d7d32a615482af90a542bd96e0e9462939a74783822bc346c40029b53575d46a94925b926a070, 0x1b43b30cb0426e360005881d83b00058d5ce204408009101396dd529a0b0e62f2ce5cc4ee6190ba42846abb16fdb1c755b040a0005d2dbb22a6ef5d78994a7e449b1a916d6da703e59b920e068c4b85998e0f3fa6c40005a, 0x710b0d485039b4a62fa4e2a00b70760000b407c3d41a04c1dc39085174b6ea9536aab52ac8bce536360d8c8893d272e084eb6552115a0553f4ec95cc5586a4268cda66692e712b5a06b4040a91a11979c7ca8a2557381e43, 0xe17320d8800aa54daaad4ab22f394d8ecbd75e2614ca53e82a4c5c5074a33015ee41d93729cc6e361c1a58ec00154a9b555a95645e729b9292224f49cb8213aed5b24563b14fa0ab8b808f520ec9b94f8db4b1d8002c8cc5, 0xaa54daaa85aa9407c3d41a04d645e70775362e86c0ec2638d931121a917af0e57828930a6520a9300e9464c6dac1c3829b1696b60bca0ec7995d9dc28d9c2e8000706978c8bce5167f693356b87fcc86d62d800154ae95e9, 0x1b0002f5d78b22a6e6529fd7d226612dbaa43b2a403a9241c15172c94fcb8ab8d83216caf95e9c34ec432302d716901d00057aaaa5d0d80017aebc591537afa44d5f9953081d28c52734c3872cc348ada483a0001c842adb, 0xb8d6c812d484568154fd3b98ab0d484d19b4ccd60ce2a00b4c1280004b0dc12800c7f54a9b555a95645e729bbd75e2614caabea7e4483a04b2886c2b05ad34693a90dfb3c5c7ac45a14281d00091aa8268489586b115fcf1, 0x98c1c14fe4b0c9ab6f711479822400651aa54daaad4ab22f394dc8893d7049084eb65984764ce53e8281d03a000d2ef75c539f9675083a00021439552a6d5542d54a03e1ea0d026b22f383ba9b1758fc1d49491127a4e5c1, 0x3f0683d05aa942141292307f9cf31da3c11a3b07d9c0757aebc4ca415260cc089d125f30b0250001c80fc1a04d646a9536aaa16aa507a79c0949183f10a1df31da30757aebc4ca41582307e73d1d6724c1981124c66128c, 0xcd61385007091130a464c65180e80001f83409ac885aa94096a69cfcb398f0460f3e00ff2a0720eea6c3d49e92f22e045eb5b78d50548938b5e118c98c099981d5fed800e80004f09d646444ca7541c01d0000e41dc13591, 0x43a68c4480007416aa5025a9a1caa9536aaa07c3d41a04d645e70775377aebc4c2994214e2ebe0e1249462939a61c80029f4c46c0428000b552812e59a9a73f2a552cea1dc1359153607e0d03fcc768f04651c1e7c01d5b2, 0x7dc168005f0446168005b2cc2d281d0005c66bc130005ca7b412800aa54daaa85aa9407c3d41a04d6443bbce04a0e83949e1136c80f800a95966a69cfca954b3aa9b911272e084ed3c4ad90dacb627c1b83ef7d383eda8b9, 0xb4d2ce592ba0b4002d3d8153769b014bd3ab6904ee0fa9d6707c5a1c9affb0bbf0c7f256bf4a4b3bad6d9c9b91a7f2a80254c848d78026075849fe1090b539776bb12fa8ec1dbee0e40a033b3e0500001b4620e40036585a, 0xb383e2d0e4d7fd85df863f92b5fae26536e3986ceeb54ec2270957bd6c7a41d43109e280005a7b02a6ed35a17fd8fe5249557416b07db35e197dfd33c21391c4c50e38662a88e370ef1484f8890000da3387700169ec0a9b, 0xa80d0b77e474200b15cd0f7f4099fe33e068224005a7b02a6ed360297a756d209dc1f53ace0f8b43935ff6177e18fe4ad7eb8994db8e61b3bad414276112283094f34c67ae1882800169ec0a9bb4d80a5e9d5b4827707d4e, 0xb383e2d0e17cc36775ada6b67935ff3f0b898fe4aca4afc0a2f70898622813248d0b4ae85d612af01e9783fa05642665098344fe59d82a050002d3d8197b8cc2786417400272ce3c662800041a11222400602b4f606d9cbd, 0xa03b0005a7b02a6e5e9d5b482768adc3b4d2aa54e3fc1f53ace0f8c2f674df3f023a0c16d0140519875adb36985caa041ac24a79d306faa046de61051d8002d3028a2b2aae1dc4050003015a7b02a6e5e9d5b4827707d4e, 0x1f16870bd9db4d6cdfda7692a6f9f833c0605a40054d289528ab800b205a4a20002399d9f81090000a2d3d815372f4eada413b83ea759c1f185f30d9db4d6ce8acaa0292a40d5c3c7e6f9f80301d873ea690f678fbe1ab4e, 0xcc3ad6d9e626995020d54ac24e994f5500def308d90535e002d3d815372f4eada413b83ea759c1f16870b9cf2aefbcb49af2d2000e7da7b02a6f5ada6a8106aa5612a9ae99fda7635e002d3d815372f4eada413b83ea759c, 0xb4f6054dda69672c8932802c6b7c93000b4f6054dcbd3ab6904ee17c1f53ace0f81d8a0884ada051986ce9698666bc183f037d2936bc358da6c7699632d20017cd8f3b46c400028b4f6054dcbd3ab6904ee0fa9d6707c617, 0xb482770b828cc30cf07d4eb383e076109b439475ada6b66fc0b19af4ec9d2449b13f667a0d3f96773d81510523670c0008869a6c4005a7b02a6ed35b3937234fd92d7997301f9233f86bc004a4daf0d6369b1da658cb1800, 0x3f643ee7c3538a141f818733cfe510898315991db8500000c10fb4e7f01432bb3c0a00017f27338a000b4a825b40a2d3d815372f4eada413b85f30eb5b670cce18306995020d6129ec4148daad0de70c005a7b02a6e5e9d5, 0xb4827707d4eb383e30be61b3afc0de969866714b19c337c4989300086b1b7699c300073cec46b86a714b48001d80a2d3d815372f4eada413b83ea759c1f16870be61b4d6cd6d2822125a4931c339e55dfdbef4ed26a44c95, 0x5372f4eada413b83ea759c1f16870be61b664981833f2d273cab9d87df0d4e292600169ec0a9bb660a25e9d5b499884ee0fa9d6707c617cc3ad619b4c4ed06a44e1233c87f19bee2d2002d3050951264145a7b02a6e5e9d5, 0xb4c2747c126c7acfcde828cc4a0c984991d985f30bee7f29885e48933a9d9a61c37de769e65cc07e70c005f022c7680009c22c458005481ff3dae603f386000e7957106dccce800cae676e8169001698284a89320a2d3d81, 0x1d8142d9da1b4c2747c126c7acfcb49c337a0a3312839512670be61d6a73cab8b73b0fbda7276912e38f5b3a0533288fe129ec1ad5ed113da002d3d81d6b2f60d4f6236414f5800b4f6054dcbd3ab69307d4eb38142d9da1, 0x3ab6904ee0fa9d6707c5a1c2f986d35b30a12649363d2619899fa8337a5a4e1dc73dad3102bcc9ec1ea0d6f5862fbd31548912140005a7b02a6d5f03fa957308a0fdaa0fbe449eb71c814005a7b02a6e5e9d5b4983ea759c, 0xc2fad6d9c890c80a4b4abf20b8483ccfd0cf543313cc506424e18005ccb9e7b4f30f21e4005a7b02a6e5e9d5b482770bd9dbbd3166529152150015d3f9defbd7816900171ed3d8197ae381506424c00076028b4f6054dcbd, 0x169ec0a9b97a756d259dd6a5a6bc5794035ec8da0500014076028b4f6054dcbd3ab6904ee0fa9d6707c617d6b6cc8287ac241e67eba653d543313ccc8e424f6800b4f6054dcbd3ab690935c70a03b01409dc1f53ace0f8, 0xc2f9875adde98aa45481c32373be9f9c300106996c31c6670c005f02244480009c224448005a7b02a6e5e9d5b4849ae385013b83ea759c1f185f30eb53867b662a9040a1e60d32d8638cc3c800b4f6054deb5c241e5d3079, 0xb4c1e4f6ce5912190880292d24143d6129fa2eaa84317869daf10790001e6d3d815372f4eada424d71c2809dc1f53ace0f8c2f9875ada622470c8287ac253f719c31a813cdd35504ecf0ef11ed00169ec0a9b97a756d209d, 0x1741e4005a6b66af8d91fc40a000285a7b02a6e5e9d5b4827707d4eb383e2d0e17cc3ad6d34c157f8485d0678633cd3b12da8efec919b22d27b4003b17860f0b4800b4f6054dcbd3ab690935c713b83ea759c1f185f30eb5, 0xc2f676d35b324c1e4e79577f6fbc5ba769132550fbfa37c67a7991f8353299d0290f2002d3d815372f4eada424d71c1409dc1f53ace0f8b4385f30e51d6b77ad98796986c41d029ba0440f6cc5994a45482059df9ed96c31, 0xa9d6707c5a1c2f986cee51b667b5a61b1cf6bc219a0a0990c6f43ee3da0019d34abd0828005a7b02a6ed35b339e55dfdbef7f02dd3b4f49132549319e3da0019e3facd449800050b4f6054dcbd3ab6904ee0fa9d6707c5a1, 0x174282bc17d1f7309d8a8c2700ff2dbc16d024848d0b446002c4532122244005a1b4f6054dda67dcfe5324999519082d2239488a5f8931c6a30cc56647fcedf1e223000bf9342230001e428028b4f6054dcbd3ab6904ee0f]
private def sub_c_0_5 : List Nat := [0x83488ce79577de7b4001ed8341e4145a7b02a6e5e9d5b4827707d4eb383e30be6186688f1b3ee8637a111800b4f6054dcbd3ab6904ee173db068146618661e4280ecc1f53ace0f8b3bad6ef2f07de0aced54a9e888ef4431, 0xde7b4005a7b0377a5ea915213bd39800b4d686d3d815372f4eada4c1f53ace09d1f0140f6eef447ad709028c2f986d9e3e056815a620a75619e7b26800073cab8b77f688c005a7b02a6e5e9d5b4827707d4eb383e30b9ed, 0x4d0276ef57ba8e3f8d95794e735e6928c270a5d4c4ef5b1498491d112c6a9b40e06f0db4900920014c2c51202400010a3ca5b0002d3d8197aab437a68000142d3d815372f4eada4c1f53ace6b53db84b77a683649ce62aad, 0x50002d13e769a002d3d8197aad14bab1a09341613050016935ae124d169aef4bd4e73494c2b19bef32f130400169ec0a9b97a756d209dc2f986d9ca4cc409b23c0f867b5d81000b4f6054dcbd3ab69307d4eb3855f5ae12, 0xc240a272489c67b2df702800169ec0a9b97a756d26b5c249a0f68501d80a04ee0fa9d6707c617cc369aef5b32ae24aa54f31fa48dd35cc604a0d4f109866ed53b30491a415a6067084190f8cc25184e182cd252142da6a4f, 0x83598f4a5dfdbb79a189c3c6ca7e19c86c04fc0b99870f20025eda7b0398728a9bb6647c3d1b10a00025eda7b02a6ceada4cc3946d99ed05047d5f87a3620a0001ed0f369ec0a9b97a756d209dc1f53ace0f8c2f6775ada6, 0x13b778141cf1eae575859c1f1b764ada691215c5bc9aa9b85f30d9dd6b6cf1b633af13294fcf41246f9fd33c0602480054d39f456bbc1d5da61c183fa124002d3d815372f4eada40a125644828c102770be61b3b946d99b1, 0x13b85f30da6bbd6ce4d48992a15c2807939f5347a8b772bac36ed9c89e3e3318921d9456bb9edc7867a0eee07dd8fc09c5543a1e40055202604c003fa678498184f43da0016d9be9e8fe99e0301d8002d3d815372f4eada4, 0xbbc662ce6b00620a30418db4d2642bbdcc7f395822db8d74550eb050018c476304001239c9c4c1423b0005a7b02a6c18cbd3ab6904ee17cc3676d31bea2a61ebbc1ddc18fc2d499124002d3d815372f4eada4b3a0a30418d, 0x57f69ec0a9b97a756d259d5e19ec1460831a2770be61ca3698e7db61eafbeefdb706398c493050b5a5c87c2cc858fe35e7cc059a96dc1da2abb4490000f2afedb5a7b02a6e5e9d5b482770bd9d5e19ece7befbbf986db892, 0x4c8131a55c7bddb2615a3b6da00218dd1b8f7ba20c2b476da000079b4d69ec0a9b94990ae7282124afe5e9d5b496757867b0502770be61b6777f6ebef61579b32e6a8633d02602b414d340059d5e19ee19e7c420c1400079, 0xb02a6e5e9d5b482770be6160aa0e54b4d60a0003cda6b4f6054dca4c8424a5e9d5b496757867b051820c689dc2f98728ddeb67739a6e946d0db58bb3cd60662ce34d00169ec0a9b97a756d259d051820c6e61ca369ad98a0, 0x6a0218002f942684c0036dba371d1dc414c5b21b68008622813123b84edb4000920f2afed3d815372f4eada4b3abc33d828c106344ee17cc39475ac3381b9f3015eebbf10e188a01748ee13a9f98acb5483680002483cda7, 0x518204ee17cc3946d9b6826221aefedd7df79b7ac314c4d2c2633c61598edde5376a84c00079b4d8ff214a8a2a2495fe7bb4f6054dcbd3ab692ce828c106344ee17cc3946d9e946db1570134c0619aa7a2b7a1f43909886, 0x3ab692ce8795e19ec1409dc2f986ef34d86703701653331996ce6b069a000495a7b02a6e5e9d5b496743caf0cf60a04ee17cc377a8aa1369b0ce06e02ca666332d9cd6084c005151241e55fda7b02a6e5e9d5b496757867b, 0x9998d0507900084c4907957f69ec0a9b97a756d259d5e19ec1460813b85f30e51b4d6ccdf515c9b0cf1fc9910d77f6ebefbcdbd618dcc4c598da5b4c098218005a660b45509c9969ada31fa13000c168a892b4f6054dcbd, 0x124001415cec8f9975e6b6cae875f708600003ea900f00154808811001548090120015480801000169ec0a9b97a756d259d051820c689dc2f98728db30f39ed782bf12484c434a9c9b8f219c2bcc577f6ebefbcdbd618dcc, 0x3ab692ce828c106344ee17cc3946d35b392b29254e42c9b8f215e62bbfb76f30ba10c248b186733efbb1121d4ec4b407eb6cb484ebddccdbe2180034a39f966a6981426000186bcd6d95d0ebee2c6003328f32c70c6359cf, 0xc2f98728db386658e449b101670c2882c72a58c005a4b3a6fa8ae4d97b69ec0e6186641ad32769326fcb196300145726cbdb4f606d2661b4d6ce19a7625b26cd7dcc68e248b180024796d84892001ad43ce12b4f6054dcbd, 0x386000435a7b02a6e5e9d5b49ad43ce124d00a04ee17cc369ad9de61743b8b1c31c7f2653b3050a3224e1b9505858c000514ec6bd828001100898a9af0001e4775e6b4f6054dcbd3ab692ce88637d45726eb5c249a01409d, 0xd60c11314419339472105a4810b18aed369a00318c5662a002d3d815372f4eada4b3a218df515c9a61f5a879c240a30418d13b85f30e51b4c58f6ec1dc7f2662aec13862831b2621759082d6c83dc90216163001105f717e, 0x97a756d259d10c6f8c3828b4c2770bd15c9b9860ee3f8abb070418dbbc662ce6b060898a20e5196490216315da6da000163bbe1e6d3d815372f4eada4b3a218df1870516984ee17a2b93730c1dc7f15760e0831b778cc59c, 0x2c777c3cda7b02a6e5e9d5b49674431be30e0a2d309dc2f45726e6183b8fe2aec1c10636ef198b39ac1822628832a35ae1269b269b46d954cdb61524034b4b56f1a50000872742834ba5f69c446da000b1ddf0f369ec0a9b, 0x8c86f0005334a869400455c05b045741d8e858d06d1b2c60017e27f2c60003cda7b02a6e5e9d5b496741460831a2770be61b4d778431bea2a61f26963bbe6620ed9cc7fac22aec1608678d28120206f0571b645d00c43000, 0x10d69ad9c99950a95544a453daf0b1dbb34a93c571bc222950fab4a86241416051786ddc7e8ae000851e425400031c8891100070cc94154f93ad3b46986273cde0009a5820c6ec115c8b8e199282a9f2759bc5622b800631, 0x31a2770be61ca3394505d0b9f7475b41baf62b95029d9e68f615bcdc042b8005deb4f7ce5ed81536756d26b50f3849346b6af75f63b2909a4a6269a8c0504f08de081402770be61ba306c1dd9d9cbb2ee7dd00200480880f, 0xe3e8ecb185753da4b65a68af75f63b29034b1575e6c1b0070ebf992a11308de41545c7c5ba4db1826940016353d8ff5e41db886940042b79b808b1800b4f6054dd15952a789e000d6a1e7095a7b02a6e5e9d5b4967414608, 0xf38493402813b85f30d9db678f4de2be4e82dd39c69699314161bc0012f6ef5a7b02662ce6b0d6b6cc8dcc25187f917bf33253bc828ea6246f0005a6b4f6054dcbd3ab69328e610516770418dd6a1e70913c15c2770be33, 0x9d05bc313780035a879c24696bcda6b4f6054dcbd3ab69328e610516770418d2782b84ee17c67c7d1d9630aea781de92d969a2e3dee77f0771fc553793cea3abe4e89cedbc6998b0a4161a500169ec0a9b97a756d26b5, 0x2373ccff1059ecb68e1c5543a58c004bdb4f6075aa9b3ab6903ce124d19844ee17c6769b28828b3b820c693c15dc7d1d9630ae694de11b0776cea51fe059a4aef1c3331673583928d2144e1800d24d2a0de59a9a5f5861fe, 0x86670c0016315dad43ce12051822d3d815372f4eada413b85f30ddeb67a4b8f83b0c8c4ddfeb0331670d280015d69ec0a9b97a756d26b50f38493459d051820c689dc2f98728da6b678cc9e71f4760ecb1a9e0ae694de54a, 0x1f00035a879c2569ec0a9b97a756d259d051820c689dc2f98728da6bbd6cc571639126945d04fba571ef4313d91ac2ce1c71f0fe4e1c994c80960ea3b47b45457000bd171ee95a7b02a6ed32760b4675201ee85990932025, 0xb4f6054deddbcd2f4eada4d6a1e7090ba13b85f308ee86382328da6b6739644b4bdda9d89683b76326c49540dbe58c000aebbe0a2d3d81537b76f34bd3ab6935a879c242e84ee17cc23ba18a68b669d8de3050a246dca82c, 0x86258ed30f80afb5e5249991a7ec4302681ea0a79889604224000aebbe0a2d3d81537b76f34bd3ab6935a879c242e84ee17cc23ba18da61f1266469fb25b26ece963d96fbb045b30742481d829763743769a50002baef828, 0xb4f6075aa9b3ab6903ce124d046c575df051b76f30ba13b85f308ee8636987c49991a7ec969630ae4f043608b67b7c16105112feb0111ccc4ed7368860002baef828b4f6054deddbcd2f4eada4d6a1e7090ba13b85f308ee, 0x97b69ec0e6126b79aa5086d6b0c60d6124d046c160ae7723f6a837001614457000b3a27776ce5ba1b2c88bee15c002d6086112002d3d81537ad65e9d5b4827730e170501e7090aebbfb76f30ee1750c4d2d4010c218004bd, 0x7ea312c6088250f707896a9d6704b00097b69ec0e61ca2276f329bb662805d12b2556f5a5cca1781c0038f80012f6d3d81cc39444e935bcd5284329bd6b6cc570a017584abc41a0f532b7b3b92576f5a58bc0e001c57000, 0xcfd3947e0960001ea0d4bdb4f60730d9d26b7984329bd6b699dc8f812d32abc3fd023396e7a01d967eeec495cfd2641f9b5285731ff3bbc0458c0009c2845080007a1f106857135d6b69eef4e64d03eeded78ba730aa2e63, 0x12c2e87c57864330a6528c4b01c26ca9041905e42d0a3042580054a0f4274b1ef5cdc3f60d4bdb4f60730d9d26b798436b5b6707c4b32134b3981517d7f0258004cacfd5e36597d9ca6940054a2c63f43d09ddeb0684b683, 0x4e77d4b1bb9bee8be764ef518258005a7b02968e1c1545e002ceda7bbc5bcdcef7a11429461c30000b2d3d815376987eed81f1684b18006e0fec288f80002ba5eda7b03986ce89dbcd528436b5bbd6ce0d07a2c7bd47ee6e, 0xb4f6054deb5b4d77a5eeedb7a442e9c1ac25bbc8daadd472253b71186f3092c43b8e67452a000b4f6054dda61404aedee682212245e48d7f26d05700026b79aa5086b4f6075addeb672f7308ae12d849340ba2360b082e6e, 0x1806a9bf31f1c0c7c005a7bbd3b277a8c6040005754acdc25ad1935bcd69ec0a9bd6b69ad9cbd4a938e72ce6b9e46e0d5f59039f81db0814428d752f092ae542b8ea4fe002d00a3146002d40a31460004b5a4c976709ade6, 0x20b6cef35f50f4c0939896b4769ec0dde97b3494c07363ea3269df3ddb6f4509104b5b8641a3463e002ef4bd9a4a62d3d8152f4989ad4ab4d6ce844c2df10553e0554b53adf76ed4ecac48882902373e4ce1e610d0ee60d9, 0xc3d00c88a54001636c782f05e001738740e8002c522544a0009ade6a956cf370ae4fe4158fdf52c62b80007a20ac0b5ae1212d69325d9cb4779ad3d81bbcc7e736edb7a2848825ad47b866323451911a105083a0c7c00135, 0xb4992ece5a326b79aa55a7b03ad65ea54cc648f2dedf07f8488db7b015a8d3b4394a80005702ca944504b5a326b79ad3d81d6b77ad9cbd4a938c090109cd742f9a25df046e62c1a5237d640e7e9a60ecd5074610d0c5102f, 0x4ec16ad09b428a36914b9bc849fc94174be308c7531fb77456549bf5b6bac57000b4f6054db5f6fc500834a963e003010c82e8dc4ba0005ca5d0ba000b9c4a1af92800169ec0cbdcc60ff77a82b88b6ae2a7f0002b816096, 0x4a982dfc84e0553292a000141686f30bc143235d89b41d4451b82540005d2730a1ba6ec49697400169ec0eb597a46e6541a4395e20faea1445d000096b464d6a5086b4f6054dda6b662b8162541404aede9109122f246bf9, 0x92a15d3fce6142ec47e9146e0fe07538e4a8002d3d81537226d34950ae0fc82896b464d6a56b597a46e6541aaf18ce40dd314404ee7e0f3f63aa5439555037114b9b4fe002d99054d40fc57096b464d6f354a10d698ba0bc, 0xbbc9fcba663c249cf51ced98ca30ba0009cc286a5086b4d6cdd89741fa4505e3f8c160a8ba0009cc286a55a7b02a6ed348992a0340529f83598e7a5d3b8dcc2557324fe00057135bcd52ad3d8153769ad990507e9a92a489, 0x1420437c31f9cc5d0005a7b0377a5ecd252ea6039d263c8c9c8434382a1558f8005f2790f2000a940b33707a26b798435a6b6773f058a1168ec60f9634fe000435a7b03ad6d35b397a5d08dcca8357daec60b2e80035ada7, 0xa95ad6d987a0598485a66e0777d5d89632e80004b5a326b79aa56b5b662b92a1746109a83d02cc242d33703bbeaec4b18ae00095057096b4992ece5a326b79aa5086d6b6ccba07a05984939b02cdc9fc5e5f52c6ee5d883b, 0x5ff82c5e27fc240281666ebea58dd897e144ba807000d6b84ad3d8197a46c0500ed469da1c80a00106b31df54fe0009ade6b4f778ba2548357da614ca5181c26317400169ec0eb597b8488dd964a8000575f712d68c9ade6, 0x2c706b060a01785f646e0b763cc02784e22930a653ef5180a8382589b312d4823490a58c005f7b4f6054deb5b4d6ce5ee12236952732adc165f6448bc76307c969630002bafb896b4992ece5a326b79aa5086d6b69ad9974, 0x12c000435b3bcc4d44b5a315d7dc0710507e58d7fa548345d0070002e907cbe83b9c65d0005f7a9569ec0dde97a2802784e2fb30a653b15180a8380fd22936625bef5209691a4852e8002fbd4a10d69ec0a9bb4d77ad9cbd, 0x7471cc601740000f2d3d81537ad6ef4bda9421807198b39a384b03b9c784abc0a10f530a6528c05534d4c29315d376921631c0e488a2256b1af77392bc1efd062086000bf4620c4001509c6163000bdccb8ae0005f41dce3, 0x404808002f9516808b5413404000435ac07969ec0da6bbd2f6a55d0985328be8a151885ecb02a9a7366632985200fcba7024f71ce42a6b91a65c753581fa451b9974000e8c55997001680558ab0016a0558ab001b9c95e0f, 0x15e027596076872d1d9d4040003d4bd10c72c1e5a7b02a6f5ada6bbc5d2bc04e0536581dcc5b46a4548218b3b34e63473403b2cd2a98527255011ac63e15d5ace23e30c52c25ea025d00058963ec7c0028b82cc7c00589, 0x4e731a6928c52e8094c4c2a4c0a5a68a114773c4300020e86c7034d0000ddd2a1b00163d0da020000f2d3dde2e89505a02c20b1c663029519308ba00007969ec0a9bd6b7783d1749cb224bea0298532acb6be518a4e69974, 0xb672f6a54d3522a326157809c0a6cb03b9a568f0468e1a367730d9cd960a0ba3687e455c7eb226da000e7914644da00030591b2650a9fb25a5d0005ac0500a00003cb4f6075adde97b528431748358492a5960760b082e08, 0xb4f6054deb5b4d77ad9b6d6f0afdc648992a140d7e0f0af68c7503b98d5e1464c26da002d3d815376cd5f85035f6907464bb38e30005a7bbca4e5ea98b03ad7095969a5379485798ed5f5bc00010c0f2d3d81537ad6d35de, 0x4f681dd1da4ca3985d2e591d46c57867b21458cb1800b4f6054dddeb666bd7830970e661d2800bbd2f54c5a7527492c0a9bb4d6cea564b3aa5d0b19af70ebc1d1800c119672d8e01d5088b1c8d3066b135c122c60004303c, 0xcb6382113a3b4782347651b3b98414197b386c5b4217330bc1fc3a30002a9b64177126b1d18005fa2f45e8006da9504303cb4f6054deb5b4d77ad9cbda9583d7560812c0ee71d78143309464d398d3654c2935214935f702, 0x34a55d781b110c000b1b6d4a82181e5a7b02a6f5adde97b52a71d782fa286614ca5180aa6cba374b512ceda138f692ce3873aaf207e9630018a469b00790002ef5a751934e634bd5316054870240e9ed49d245376cf2c8bd, 0xcc271ea2198078a6ed9d4a98b3494ba981a349a69ecb51930814bee40486c7036d6e6d34ab8fd20ac89a6800058da1b680014228ee796300169ec0a9bd6b69ad9cbd10cdb52a16309f6581dda3c11a3b28d9dcc20a2ce174, 0x500025eddeb4f604436b0b3855c1de080516cf25da4cc35287eb22c1f85acb04f38f5101e29bb4c952654c5834bc148c3191325669cc63e215d4c4e256a0a00003bc1058c435a7b0383f0b028b2c13e5edded6167325da4, 0x90a65ccb800b581e43c80097b77ad3d8110dac2ce1c7a880a0beecb9ca0a0005de97a0f1a6a919a6a62cb5a752737814b78077820b184fb0221b5859cc9769330e5138f5114deb5b4d6cd0e48992a1402b82833a694d8c1a, 0x1fa48cd53ae387b77078ca19e67414000b12e40ce800b4f6065ea90bbca3269a9898c71ea21970f5be78127b32e0003cdde97b69d464d353131ac0e4bb49987289985376cc8536856a675b9bf8a0c6c72d8511d485d3dabf, 0xc9671ed2544386bc24a85053fc0a7a27b58221a542865934768daa719e002c488610c00145c1910c002d3d81537ad6ef4bda940f0436b0b3992ed266105138f095782fa2866128c9a73654c2935214916bcde0541e4cb957, 0xd61a38ce9a5a0dc095a90542a33c005deb4ea32c0cbd4f681e112346d8eb9e80863964ad2f44134a0003cda7b02a6ed35b32e9068ce800b4f6054deb5c255e2ef4c251934d49ebe5af2f54c4d298c6b26cd4a2463f6a6da6, 0x53769ad9cbd19e1c2654d20f4afd4bb2242a142689deb4992ece6b034a6767743d4f833c002bf35e3a87460f34a002a51231fb536ef5a7d6b5e26128cc241e41458153769ad9cbd9a731a6ca985266b2692d7d7c0a867d9c, 0xc256054dc89d7cafd49cca9a61c0d6000bbd69f5ad78984a3309079b02a6ed35b397b52aa68fd19ea426c8709941e95fb2242a140ef5a4c97673581a533b3ba1e92f0a8ca067800a943f6a6ddeb4fad6bc4c25198483cd81, 0x19f77ad3d78984a303c828b02a6ed35b397b529484d19b2a5c384de994a4c3d2bf7192264a9afc1e15f2d8ea9dc575a6914e3a9ae714da4fc8453da07510e40005deb4ea32d9b223bd0f59405469a002ef5a7d6b5e26128c, 0x870961f280097b77ad3d81d60e435ae1233ba38d60cfaf13094607905169ad9d4a2569ae46e27747328384d39b2a638127b82edb242e63124e96efbd3794002d01ce74a0025eddeb4f6075829bb661e8d2ba3001ad70919d, 0x42a65c005de97b69e6128c9a6a6263581d606774754ae049ed03c17870db2e95e890a65f2db8732e001e56b5c252f6ef5a7b03ac0cee8e19f5e2610799c60a14ddb3a94ea341f1dcc624b2d9afbbeafdd6cca39677815441, 0x57e6bdc8000d6b84a5eddeb4f6075819daf130946079b4d6cea53907ca450cbcca9a41e95fb6d52e854ef4d17470f67727c32e002a53e5228f2a5eddeb4f6075839019fad6bc4c25198483cda6b660a8384c69b265c3d3a3, 0x2320017d2394720010a3c678c0015f8500a000067ddeb4fad6bc4c251984a71828b032f6a56b0d1c674cb9cfcb39d5c84ca0e134e634d9530a4d48702a489ed039f582edb242c2e48c65c002fa48c918005a7b02a6ed987a, 0xa701e54ddb3e049ef7c90a7946c59167b2968320bd0a20460a42a4674af8b739020016ce5eda7b0392ed26616d081d3ddde51934d4c293a494f29c198537964fae756130ec95bad78c8e76e9192050b9bb0ab79400063919, 0x42a40828997001226bad76c5b5e0d7aadadb5b35859cc9769328e6136240800028d6b69eef54a9c784abc4c251833cd6197b3992ed20509941c26c90219e002ef4bdb4ea3269a98527492c0a9098d92ed2661ca271ea253c, 0x4dc69d45988794002c5d3331062000049517211458005fa9b937000bbd2f54c5a75274903cdb333b9fa40de8bef96c1fa466002488a14bbbeecdd69f539677a1c4694b06b000079b4f6054dda6bbd6cea68fd2472060d67b, 0x7c40025edde98aa4663079b4f6054ddb3c9671ccc5a4a89985e5489cf687240e86cb60fd8490adbae95e500097b69ec0e4bb49987289c7a8977a62a919a6a6149d2498ca403ca9bb4d6cf65a01cfd2560d057362ad5e5505, 0x38e69ea233f00177a5ed9698aa44374d353169d49d24b02a4285cc60521e427a9bb4d6ccd66b0b3992ce3998795692a20117c539409dcfcc2e3f65a013f75773f55e835581b45627f15910c066800cfcdb1ac00154a9ad56, 0x530a4e921973594059fe7e9037a2fba46516979f2997000f941fbe500196ed9cbd794c0184914bbf1a5d69cb7ca002d3d8153777ad9cbdd616732590ab48e9730edd75af28005a7b02a6eef4bdcf667537489d60a2ece188, 0x9e0a2d3d8153769aef5b397b5283c9970f4afc2848992b6902be4bb39ac1d199d718e4307e59cb707ee3c456da72ef35df8f3b24f8cc25187792c43d0a00003c8cfb2c13c145a7b0377a5ed4a9953141486e522a4269cc6, 0x788466d8395c74918005a7b02a6eef4bdd6185ace60fc97b76d23adcc26b000273b4f606ef5b397b746e3de888a73c8a36d05872f30da3b4992ece6b0bcd77e3cbd04b41e60ac8302c608cb8003d2501dab2ecda1e4000cf, 0x35fb2f58544b3871d230000a0de12a0cfb2c13c145a7b0377a5ed4a4e6c0a69297a4c65e0f9cfa9b11414dd0985a0d462468f377df7a178ea9f27750356265c005deb4ea30fae5939f6054da5a8ea85ce89accb577de814b, 0x330cfc001d1b4f6054ddb36006bca5e3a7896c08cb9000107ce7da7b02a6ed9cbd67e968d63f5302c00d7992c75512d0b3f00169ec0a9bb671e6efc0b61291b6eab1b4383e81d441946e5bb33f00169ec0a9bbbd6ce5ec89, 0x2d8ec9bb00083e73ed3d815376cdfab764b02a448c7976577c97309b61b75bb0003a40bc8c3b23042a5879d2001622998a91520017cd8f3a4748005deb4ea320fd4dcb273ec0cbd5213494b9f7a4ccfd0bb90d606b2ce3ef, 0xcc369325d9cd61799805df1d4f4260c8992ae989e142bdc7a0cb800b44be64b3bb7967a0f40000a0950cb9056f033ecb04f05169ec0dde97b52a0f9cfcb353622829ba130b41a8c67f42e822979a4749bb33f000dd8c1101, 0x11369ec0dde97bac2ce53c38e6629c5446ecfbcd63c40019a272dd0d96445fc376000226d3d81bbd6ce5e9146dac0330eb0b4967325b3f0001412a0cf09e0a2d3d8153769aef5b397b528cb90567f71e229cf228db50a9cb, 0x37cc53678af23c8742381a29c11c005a015e2bc005a815e2bc005d0b4f6054dcbda2b3cf60b941aae1f2bbf65044c31e9d53aa0025f6dc3aacc7149d500013df9392d97395e5d159e6355ca314060f9c000671acc51e5800, 0x4a833c27828b4f6054dda6bbd6ce5eb3f750f10c0b0035e6631d59cb4383ed8544a9d691f3829ba075433bcb628e1c6119f7ec876554a9b86b68238470018fc14dd0b43512d3ddecb648e5e981331673475dfb6622580067, 0xd9687df91d5000224cbd4a0a0de2d3d8197a33ecb25408e41539cd252f4992202c05048c27ba87899baefb02cb6a6eef029ba13088828c75a790ef3b384252c99b58a069f21c03158545760edb33e002a508932f96c91850, 0x4a833ecb04f05169ec0a9bb4d2f42382c20aea139b0278934b37297bbf4992219f7e51a5c9471bee96af986e75a756611e43bcac610c384b80c66e13c0afc682d0470014d12e25c00169ec0a9b92b225ca93cb42356a2394, 0x32e0006784fa94224cb923b661412a4bd08e72db6ba8050fcafbbadbbe67c82bca12467c0054ab661412a08997a11ce5b6d6f033ecb04fb4f77939b028e3348374c251885e3827c9dd40d5899f00152844997cb648c28378, 0x19f65844da7bbd6ce5ed4a08e72db699f0533094621732e41539b028eb3493e4eea06ac4238000502246784fa9465c91db30a09525e847396db5d419f053740883adbbf69e61217bbca332dd81536249e56dd60583d710ca, 0x24670ccfda346867c003ad7a0730b3923cb6dcccf8004f920c44da7b02a6dd6a34b47822ceda137305765c894ec4b5dce59a9ab89b70ab156002d3d8197b984f21deb46ca820197000ba020040000270ac158000141bc254, 0x3dcd385580013856cad8005ce1b43680019f6581404f0a095082a73604de2697144f920e6986e9857ced3d8197aa5e9307308e2254dda6b6752a44c95018e989e0519e73d8412da662500af95832e2aee95e8ceb056a68fd, 0xe289f241cd30dd30af9da7b032f54bd260e611c44a9bb4d6cea519f4ecac646de23d619d614a4952b2a8faab0db2ce9033228b9910915b157984f21de32f68d441082409f8e64dc307b2e0a86d0000da051cc0016cc55dee, 0xb4d2345e15b43a471ae197c2f106ee935dbfbb5d895b001509b49970012a68b2db2b60025eddeb4f60725d9cd6011c280cf112a6ed35b3018e9828cf39ece54412dab60cc4b00ab00033ecb02809e1412a1054e6c09bc4d2, 0x5193189a800b64a6ea041a9293cef5e1274c9d896dc3dde3549a82c7284d40015bc05252f5e129e6286e911c6b865ed8e1726bb7dd8bb5b99bb70884f17898f5643633e4d40012b99b2378229a91e67c004f3928286e95de, 0xbbd2f6a564bb39ac0070ab4ec4b4adee9bee44091e5b26adcc9a80011369ec0a9bbbd2f53b12ddd396c9ab582b6002d95dfcf69da7f6c653466246c99b383675839426a4d4000d9b02a6cba35ca804d41f91d53b6c2610df, 0x4e7349810476f013c14089b4f6054dda697b52a69df30dd30b8a27c9061b50b9d126b6904ed9dcc2464dcc15bd17df436cbbbe8d24480ec104b4d64e45b153436800b4e141bc4d30dd30836a17be695082847050226c0a9b, 0x156002d3d8153633ecb0504a841539cd26f1308370d160411c27d4ab3bb2c9aceb4f86e60a9350012f6d3d81cc24f044a9bb4d6cd3b12d91b0dc2b9f168529033ab955198abba1077343ca386a6644d4000cfb2c1412a105, 0x6ea57c8e1563a05d4c406576c94836800a94039c95dfcb712cad800bbd69c36a8c26b692c0a9b19f6582825420a9ce693789841b868b0209e0a044da6b672f64aba69d62ae79cf64f872c332da906cc51a984285055d6de8, 0xb669d896a15156000238506f095067d96050226d3d8153769aef5b397a41539cd252f49836a8ca113081486e1a24f09ada4c97673580ab4ed2364cc370aed0a526d70ceaa18bcb31e0366dddce1903ae0715b39680991ba1, 0xcc271ea229b9a4a5e8207ba15b402aa5a26b06c606ddc1e4d400088044c749a80008e2ae5eddeb4f606d9da6112a6cba6b0b3871ea20506f095067d9609fad6bc86eafb34e3b29151934868ecb9d69f0dcc1519000044da6, 0xa9a32244a46a2b5dee84c2ceaa309aa90a08a5e6f1c1496731459a73100a0005a7b032f54ba9b91369a4a8574bc73106ce23f72a0e29d886a730002fe4de7300028633e69ce08005c6704cf80097b69ec0dded6167325da4, 0x1d12eef86d0002830c8a10a000044da6b664ad35e0b08e00044da6b675282825408e0a08a02c42acfc2882800011c2837819f6582782811369ec0a9bb4d77ad9cbda941b4ba6b0b3992ce3da4a89947308ab74c6c679e59, 0xb3872ce7d4dcb233f8d0d531ce533b97a6020c0d3800b9f82c509108964d4002ff72444067800a95966a681f05073ed3d81536226d35deb672f45067508f224325a4c976735861a0a12370599c2201b53b0db3963200001f, 0x6e79d590da7b02a6ed327625b14e4cc8d40036750b5c278500e6000a95966a681f05073ed3d81536226d35b397a72c070cfbbe5945093589669c885159552a40d3d0506b6cfd8d91b44b4a73946be4188f2ebc745940054a, 0xf6a638a70add7b413b56b4b49e02bed79490d41096500152b2c9cfa9b9d46401f05169ec0a9b113ad6d9965ce38e590e7a6e706b091cc913255d313c55a50a799eb1aac0441165001ad7091cfa955372cdb305022738e39, 0x20b1d939cc60f7349462989d6b2d3b56b56215e806d750297323c353a20006454acb35340f82839f69ec0a9b113ad6d35deb672f73a965da5ac0bdd9cc9671ed2544cc39c71ce7a6e706850e12278ab6bb91b20a9cd814d2, 0xa886a0f580003f69ec0a9b113ad6d35deb672f60d27623615e1b905401b5e5234f68559139e6d54c51f23d669a50919229708d47cea80003e0a2d3d815362275ada6bbd6ce5ee4ba7871ed2538a89985909117e50688dd7d, 0xa9b96672ce6ba17cf5b5cf9c703808d770247d40990f3a3673475a7020f89c7efdac158ac0a9b97a7573f20d7e441488a7313b3494b95f948a7a2a4f39ec208af80054c51ddf2852be57c001eb57e834004e39cb39900e7e, 0x200a14d889b4d6cd9095f92a7eca14a877c538ad664424d72dd8f01d6f52ef80edbc370eacd252331882c5bcfd06878000b4f77a5ea9840534dbd28c46a420c433d76c5b0ea800a60568ad00003e226e8828b66c84e7d4a, 0x3ea43ce8d9cd603c0e580e2be1e882a7360531a6928c3261ce0ab3d0aa245a98c800007ed3d81d6b2f48de7e83457c0001f97b77ad3d8139f52aa6e5919059672ce6ba17cee8eb6b9f38e07011aee048fa81321e746ce6b0, 0x937966a6c8db4f6054dc993f673eef5b397a15f1840e278ab5003f2aef35d0ea8c98ca8e7b604c8ebc4b2800141ad906d7b1e0000e781fb4f606ef4bda940a2a6e5919059671811025394080139cd742e7df3ba3ada07577, 0x8a25940001f1914fea00b7b4d236d3d81537264fdc9ba9a3c35ae12af75e4b2a73cb273f3addeb672f5cbcd29ae800fba975301cd58a8c1a3341aad045469f01e4f68eb1156106742f2a5e221dc9f810b28004e7ad7095a6, 0xe11c4ea800d0769ec0889b4d77ad9cbd4d165ad267ac9672ece6b05fedc06eddfc1f144e88001915000fda616f236d3d81537264fdc9ba9a3c0e7e83113ad6ef5b397b848b2a68b2d6933d64b397673582ff1dc376efe0f, 0x16f236d3d81537264fdc9ba9a3c32cd3f39e5943d1d1cfd204be96500169a46da7b02a6e4c9fb1e02275addeb672f4e8def3ab9e8e5e614a96935864bb38744004bdb4f605485a66e177e214514b56860bd443249500002a]
private def sub_c_0_6 : List Nat := [0xf57bf02a90bc53c6632c72ca0000fda7b02a6f5ada6bbd2f4e78c8a802de4cc8d9367eea6e591e19d4b2a694d67470a04f0f57bf5f290527314384e09beac0640004d769ec0a9bbbd6ce5ee1ada45ece88001915000fda6, 0x75d8ea656aea7e9bc0001f97b69ec0dded6167325da4cc271ed31987f63214d889d6b6cf096be0f506949a1a8678592e60fd5d4fe617114b085d2a2540000dc2e4774a80000fda691b265325a7b03ad65e828c2813e9fd40, 0x4de0006401fb4f6054dda6bbd6ce5ec9991a7ed322694d65970d1d1d6171ef4025b3992ce3998b48fed2a2684df06aa012d9853294621720b3be001c34a80000fcbdb4f606ef6b0b3992ed2661190a6c44db386785b07edd, 0x677985342694df4fd40cc5710a410c4c6a17000c1458487b77576af4c745537800a7e07ed3d81537226ef4bd0f551d39cd252ea6039ab1a4cc707028100007ed3d81537226ef4c2994a310b87a20b3be0027337334a682b1, 0x11369aef5b397a9bce8864c17690a2e4bb39ac30c8dabcaba940d159552a531dc3b8cb6cdf1055d69bc000d5280d7d408004a807ed3d8153611e44a7614032044da6bbd6ce5edd2b8f7a33ab13d61673259c7331692a23f8, 0xa2b2aa54a645b66f975a88001ad6bc61208e282d3d81536226d35b397b7485e0da0c982c03007b485175c6322f6a049428500169ec0a9b25722444da6a2b2aa54adb2506fb3e1280009500fda7b02a6c23c894ec168500c8, 0xc241e92a5a7b02a6c23c894ec168500c811369aef5b397aa1589ed2d605eece5e83dd92ce3998b48cef30a88bdcb2932642948d4141e8b0ecc8ddf3bbc7a53a8754a0ea1d400089b66bb03c7016479a965000b4f6054dda6, 0x4d6b285097d63ac9000542714c74005a7b02226d33d3bbe8e1f7a6f434b28005ba4de9bc005438be9bc003ef88577c3b00003f69ec0a9b113ad6ef5b397a11d37d780eb512d09c7b39ac30d61900c01c6f07500007f5aa6f, 0xd6a0a027e12bdea426287098ca301504e536226d35b3b38c7758192c70dbdb49cbd5cde00004cc9e4c71fb316d2002c8a9b91ea326b4d5418cf4004bdb4f60548297a0d779464cf141512ceda138e566d18ef82e9f26a92b, 0x99f9403b21aacd380152cac1e41d0d8e14340025eda7b03ad41404fc257bd4804ebbd314384c6ca00a9465669c0c919ea6b256a5e834cf140a6c44da6b6782077aca2fade325da4cc3aba0e636dbada565000b4f77a5ed81, 0xa88baacee1ab4368c4fbd7434000500c803f69ec0eb5bbd2f52a07505013827d3fa818483d5ef5219426282a0e1319464cf55e1d8e5c1c46a86ae90a185b1611f07500169c275de97b6075a82809f84af7a9098a1c26328c, 0x9a810c385f498d42163a51954cc51d9567bc594000751403200fda7b02a6c44eb5b4d77ad9cbda940a07e847435227094532361bed264bb39ac30d050c1781c885df0db754e5a5400169ec0a9b08f22444da6b675217848d, 0x5261c4b284791286b0927398a1bed264bb39ac30d61991b82f519b4bef37cd5aaf5941c40058e68ab28002e33566ac00075a7f5307e8a019007ed3d815362275ada6b672f427965c2552157def9138d94812b4d780f02cc5, 0x3f69ec0a9bd6b77a5ed3f0e25942704f99f84af7ebe518a4135e270e2002a60fdb4f6054deb5bbd6ce5e84743584939d7b98b5e437ccfb48a3325cc6b39a8f583132ca0003ad3fa983f40fda7b02a6c44eb5b4d77ad9cbd, 0x9f224b28bcc34747585e8b3992ed26614d17576ee0f4a89a66bcef5181c4004bdbbd69ec0eb0b3992ed20ca386e2d2a00014169ec0a9b11369aef5b397b23703ddf331756ce1cbd604d70c965000952a00710e20003a8c8, 0x177a5eeb5c2569ec0eb0b3992ed22689a4a6262a9bcc2225d76ddc1f35d565791a2e66072546480000fda7b03ad65ed3f20a46d65000a954fea60750003200fda7b02a6c44eb5bbd6ce5e8750e21e882cfdc249cc7ee33, 0x97b77b5859cc97693308891faebb6ee0fc2dad7092684e7316692975301ce931aa4a97483243181d501811c382ad0c2ab450009ced3d815372f6ef6b0b3992ed2661112ebb6ee0fd6b849345b3648a32634efbe69531ca54, 0xaaed8005a7b032f6f440e0c8e6400089b677a2fbc0e762bfe728a17140000feb5c24322d3d815376ce9f90559516e29ce655a9d989dd36f00000feb5c2569ec0dde97bac2ce64bb489a1654fd68ad140001fb4f6054d8c8, 0x97b316692975301ce931aa73368df13029df501462c89aee64004d298af29db3e2001be28450de1481db671476840de500003e9ce62cd20e7ad7090c8b4f60444db397b985d75df732c22e95f5a80c08e1bb67320020ab43, 0xbbc71ccc33b7ce00038b456f13f5ccb990003f438b4503fad7090c8b4f6054d889b4d6cdccce64d0ab6d1da4912c4f25dd214374ece3b1a809d86e91060583deba3485b1611f39900007d398c8d6b849a28fd71569ec0dde, 0xd6b848388c8b4f6054dcbd6f0fa49e1407fa9d828ba66b87a329bfd000226d9e017f977dfe800b4f6054ddd3626bfc9e0fb22050222bf24763f5ea3fc00169a46dcfb4f6054ddb3912c4d3b5d37d200044db3b4d82efbda7, 0xa6eff4005a7b02a6c44da6bbd6ce5edcf91b82df3d482216724d48992b117476b01fa50af95df75cf50e5a3b4794565544f0842bd80a3c0001c40fda7b0377a5eb997cf673583789fa3f5feb9900007c44db3b4d82e46dcf, 0xb66eb8e5c427fd224fdcaa950aa2593ff9c604a735d0be77452138a355315c42c889ea40f04d3c1e28e1c074526a612c30e63f404620c4000be4f01e00002852023b5fe500a2bd87fe00044da6a90bc1ebd44b42ff80041f, 0xe2e660d23c0f4226d98fd7fa312efdf29c6048084e6ba17cee8b8a355be262b88590c21484d3a7e28949a9801d8798f9cb430c86189114bcfce80a5818800064071733069fe8fd03f2f6ef5a7b03ac34723c0f4a6c44da6, 0xcc2bc1d748992a7ee554a8550e2a054e302139ae85d198ae2152b21862a4269942526a61ddd1b4067061c5014b0310005a7b02a6ed9df26c9b770b60f814002d3d815376cef9a43be5b75c500003f2f6ef5a7b03ac3470c8, 0xbbd6ce5ee7aba7a0f30affb49ac325d9c3820003a87119007c1453fa818038e83c188000388c803e1d462028a7f503003fd0781d4000751fa1c46401fb4f6054d889b4d77ad9cbd7321ea0d23c7fa312ce64b38e662d2544, 0x4e734839ddebe731946302b9f84a72c0eba204062071b4c72f309e4b4992ece6b001d77cc9c154f815675b534ec24628b0d14628c0045b8a69d9cc8001881d4388c803e70671ce59cd742e7c0ecfcb2082a3c00169ec0889, 0x2c7820ba8a21460030f2ea2221ee7592ddf0f8a0ac002ea4202aa3e230ca8ba800b4f606ef5b397ac2358324b384b4e3ceba881ed92000b4f77946089bbe64dd741525a9f275c0a0008f2a001fb4f6060d6b597b3988daca, 0x5ff77c9e0512808ec063d425a0300017d142226d9e716e61440612d4a8ebaf95df2ea0000feb547906b095401881d4388c8b4f60444ddeb672f4094e502139ae85cfbe7746072ca23731939b0251934ab3073146c8605324, 0x9ed31a770525b42085f59c66351358142b421d451800c16bfc6f8750008f20d5407324146207519007c44da6b6628c5097d01923705851220dcc06000143ad7095a7b02a6c44ddeb672f4ba9cbcc369325d9cd617c9898cf, 0x3868bee64d2daf2920dd6882aa5d4c073572a98a3a8adba9e2933b6a5e33f079083106284f9752ea002d13ed2ea002c4b9f19e00044db37637497fa5417c00181273d6b84ad3d81536226d35deb672f644c95e26ab775cf3, 0xb02a5ed3499536226d9857948c5d5caa628ea297251fa40cc831d1ca1eb4c3180003e3206223c835501cc90501828c96da64ed2345f5f7ad6c0939eb5c241c6d3d8153777ad9cbdda5ac12a59cba592cbdda4278ab42be61, 0x1903111e41aa80e648280c1464b6d327691a2fab5b024e7ad709071b4f6065edd20c739934110b461b4e5c264690b62c23e0c6002d349991a366e95f7b4f606ef4bd9a4a61588630c9342d1a7c79505431800bbd2f54c5a7, 0x75d3476eab0c1e3630b4a98177313240d0c6002d3d815376cf0d5d361177e3cbfe4b10483180019007ed3d81536226d35b397a3111e41aa80e648280c1469d896c8d17d7dcba863626c22efbae7ae72c8915b018000ba81f, 0x575288a01f0500b0645a7b02226d35de97b23406c53e2306a632c8de97ce614cabe93c54850bdf018d21bd7bbee2806800b4d23431de83a307c31800b4d2364cda7b02a6c44dde97a18f5859cc9671ccc5a4a89985342f0, 0xbe577dea23ba2b2aae1dc60c6000145a7b02226d35deb672f53b05a0c773df3d9cd617caefbffa2b2aae1dc60da000145a7b02226d35deb672f5644c2994a32632430c6ebb30da4c97ae2ce075d6018c005df71418c0000c, 0x7d13083880019003015d4a22807c44bae0c60a0165a7b02a6f5adde91316c23c1a8f320556d78984a30ef25887a1b40000d0180aea511403e0a0160c8b4f6054d889b4d77ad9cbd0db2264ac5b83418ee7e0b7ce50ace6b0, 0x180ac143e7b39ac2e7889b6769b059100c6036a51140583214deb575c72f64da1c1f51036a760e38488dde555ac4c388000b49da5eddeb4f604143e7b39ac2e7a9bb6752038b137d3795428710000a35acbd08e8063cd78, 0x8fc62f45e9d61b76ce5a1c1f92ea2616b4902f30af092a7edb24aa17c0000f80c0560a0160c8b4f6054d889d6b69aef5b397b73f05be7bef673476b00e377d9d80ebd3684bc9cb697b9c2391b4fe1c40001f97b77ad3d81, 0x537069645d017d226a40c4dba362d0d4417c002d3d81537226ef889b4d77ad9cbdda5ac36e97bb3983ef464bc2d69205e61511732f740d77699098e42948360005a7b02a6ed9e1abd307c62000bbf69ec0a9bb4d77ad9cbd, 0x97a0343187113eeb836e614ed6916464b985671461ded610f70d2588f2034000710c607c0602b0500b0645a7b02a6f5acbdbbe2fb0911b7329a2735a318827f6ee0f13e002ef8710c60340602ba944500f828058322d3d81, 0xbbd69ec088975d986d264bb39ac2d9a9bc3568de847983f206fbdd2b8e7c589cc2dcea30ef258b4383e115440c6fcc1730d1522aa8586d000b986382e05c0037c192a1618c0000c0575288a01f050322d3d81536226ef5b3, 0x560a25eda7b035288a08975d986ef5a4c976735800db66a6f0d378834060161cb01c1b6d35a17ae6d4afce6142c4d7fee70e20025eddeb4f606d264bb39ac2d1889b4d6cef460d03000044db30200600b3ff02c000144bd, 0x580a006db3537869bc41a0da27c094e6be77473f4d38766a83a0546862a8005a7bbca32d9d81537868448a1626bfc4fbfe438806096e70a983d21b0d9b23004f800b4f6054d889b4d254fd942954f511d89f00007c6400c, 0xaf0ab0f8cd38761d149a9815d491a1a2505f00c5f4e540231275ab54fa51c38800a87024a380093925644dd70ae31000089b66284882ff17c0000fda7b023200602ba944525e88975c72eef661b4992ece6b001ca30319de, 0x5fc3145f0001136cc0d8197fe2a8005a7b02a6f5adb397b8488dce655a2858987400007c0602b97a322a5114112eb8e5ddeb4f60730da4c976735800e01a0a01629bd6b6cf0d3788341b40b018df01c6a20aa9db309489e0, 0x97b77ad3d811915288a3aecc369325d9cd600341629bd6a1403a016142fa60d6f8154894ad9aa2bf04b186e7af1686610544f65d40b000b1cd10ba800df100dfa37547c460700be768314549b570c56c0054380a314005a8, 0x5182c885f797b77ad3d811915288a3aecc369325d9cd6072c166b57d3104afc474b8ab56b8c5000315fa0be6ea2f8005a7b02a6c44eb5b6611f0cc8917616b092854342a800071b9e07c44db3b4c03015828c16442fbc8d, 0xba77dc070be15c65862d2617c0003881f97a3200602ba9445044bae39769ae7db305182c88016d93686a260f91b77ad3d81cc369325d9cd600394d9aa31065862847c332245d85a50a314000160e373c0f889b676980602b, 0x7d2de220c1a83f20556d7817d30912a8c3bc9600d81902e18e113f34527baf722e49e948868160001c6e78c803e03015828a944525eddeb4f60444baecc369325d9cd6169a469cbb6782c88016d9383ed0d44154035bc41a, 0x2be1c40002b059069cc81b00005aef80c05607ed3d81bbd2f4e5e6101d6935864bb3805c0000d0180aea511403e0a0160c8b4f60444eb5b4d77ad9cbd75c72f30da4c976735800e0e373e46e0bbee4400b6c9b4383ea20aa, 0x61106ae9c1f9c6048084e6ba028912ef8cfd3170f1aa430446018a200169ec0889b672f6f45f7762c84bee619c768cbf0aa00005aef80d03e03015828058322d3d8111369aef5b397b23705be7bef6719deb0b426d5f4ee7, 0x2884e81f11203015828b6605d90816bbe036a51140583225e80e6f0c220d5d3024042735d044bbe33f4c52226a90c40301a0000f8890180ac145b302ec840b5df01b5288a02c19169ec0dde97b68ed264bb39ac007378, 0x19169ec0a9bb6603aa259db420636e80d611748068000e20300d81702d77c15d4a22807c140c8b4f6054dda6b662a806dd1bd3b7707e16816d15784953f6d925500e0000300d81702c3200fda7b02a6c06c31dbb85b0780d, 0x3f69ec0a9b11369ad98c80180b015d4a0504500b5df02e06c068a008f8e4071d1696cecbc80c0000a0238a0bbf69ec0a9bd6b77ad9cbdbd3ac36ed9cb4392df3d44b489a46c4ca4347d30900e0000300d816bbe07c15828, 0xb4f60444eb5b4d6ce5e8bc1aa03b0582809e0af095ef5c39dc3d663520c0662da3d1c1a026070cc3a4302cc68666dd2d41702c002d30bc91a282d3d8153622495c890b45146d28101c0000603f03f69a8acaab8771806800, 0xc1183f0b57897b77b5859cc976933080d07f51b39a9b11369ad9828056b8619ec0098989448170000301fe7303f69ec0a9b113ad6d9cbd02d8641404f05784af787acc6a4262e080541c0838160000345000c07f51b3981f, 0x5006e0d00c07f51b39889b4d6cee7c8dc169dafb910146dcc508170000301f81fb4f6054dda602d06aa01860518cce8c8991a9d80b00003f69ec0dde97a05b5859cc976905d0173a2f9c0b00002c07ed3d81019ad709663, 0x50226ef5b397aa26d264bb39ac18bdbb1b226dc3aff6e63c488e1e0e20000b80c07f06a7e81ba8061aa367303f69ec0a9b11369ad9c8992a02cfdba62792a279cf65c271554082964cc74b9312399dc32dbb0300000fd40, 0xb4f6054da760af29145540732ae697e97dae06ea367330c4f170d6b25a2265e8715c826f36dbbb479df30bbb0e20000603f8353f40fda603169ec0a9b4ec15e5228aa80e655cd2fd2fb5c0dd46ce66189e2e102f03a4cd6b, 0x2e0613b12dad726438864b4992ece6b0626365ae67795370d614379ab34160ab15ad418388008340301f818ad69d80dd4030d51b3981fb4f6054dda6bbd6ce5e93c0aeb8438e475e393f690710000301fc1a9fa07ed3018, 0x1e6e4ad0a1da88fd8df0aa0000301fd46ce607ed3d811136ce5eead5ff3f78d0a300169ec0a9b11377ad9cbdda5ac0bdd9c07992cd65a4863984510000180fea367303f69ec0a9b11369aef5b397b06aa001b7329cc14302, 0x17c000388160180fea3439be7a0c06e7303f69ec0a9b11369aef5b397aa0f028aada5ac0bdd9c0500f0349c73306b22be3e3962a80001fb4f6054dc89b4d7882d2830180fea368bbe79cc44db397a28c34c57662c04e58d5, 0xc8431705d2954791f028aa0001c40680c07f51b39ae102d0e6f981fb4f6054ddb397a1c05f07acc79fad1e08d1d95f3160fd22b90628000180fc0b0718721c2fb54603f69ec0dde97a9ce62cd79a4a30dda985633be81a7c, 0x97b224510aa1461c05f07acc79fa62b88c11a3b2ba90b3942ccc3706fc86075ae21460000fda7b02a6e44df30180fea35a697bab451cf60b57885180003e0583880c07f0e6a35f3d0628ad3d8153722406889b4d6cc554a4, 0x3773be7727c1540000603fa8c07ed3d81d6b2f43d663cfd316d1a90b3b7bf658be0000301f8160e30e43801f05028ed3d81d6b2f45f07acc7316d1a90b3b7bd240aa0001c40b00c07f51a1cdf3d060373981fb4f6054ddde, 0x2daf9e615d80e20000603f02c1c61cdf3a8c07ed3d81113ad6d35b397ba0c518aacf582f30dd8b4798f0927355b3166bcd2376778399e40a8d4c398001460301f8160e30e6a301fb4f606ef4bd0517d8380aa17c9ce6ba8c, 0x3e8c4ed26b0c976700b0000180fc0fda7b02a6f5addeb672f40b0730580ac14071cc78488d8a34d169325d9cd600298980a00169ec0eb597b8488daad1460000f8730560a00603f02c1c61cdf3a8d69ec0cbdb47a3b30d9c, 0x14103b3f00d0000301fd46ce607ed3d81536226d35de97a02ae8dd2bd19d01602b0375281400d2297b80b663b4782347661c1f671dd9987cfb7b0b40b8678d932131c852900500005174ad3d81537ad6ef5b397b8488d8a3, 0x5360c40682816e15e72e75cc7822d0e8eb39778cc2238341ea5e9d5d079fa62b882faa410c50b8eab88488a9182ec9b710102c00006663d1d6700fcbdb4f606d1e61ca30683d00a39e0fea3673536226d98dbd42f9e71ce6, 0x91a15ebca981a27ee6bde2562a327b4d09deb080b00003f69ec0a9b018028189cf07f51b39eb5b4d77a5e87a83598ed1d9d01a0a05bc8d0af3973a8161749a6f7a9098acf4384c601a000051cf0180ff39d4603f69ad3d81, 0xd78b6841331d16061a38170000340feb5c255e6bd816b4f6054d80c0140c4e783fa8c226d35deb672f6f9aace2582c0be8a53da0f0fb1302e0000f80c07e03539eb5c2569ec0a9b0140c6d35de97a0a2cb0b7af731669499, 0x3f77a5ea9802c036d3d815360300503139e0fea3089b4d6ce63714be6b0a8acf6bc42de79ada0a420ace331d61a2cd38183980600001fbbd2f54c6b501b84ad3d815360300503139e0fea3089b4d6cebc8171a24f14f4f6, 0xb4d77ad9cbd02f399342adceb69244e4b401670bdb4b62672c508ddd55a8f384c6bbea3352d6622034705d023a278d65818036c9c0b8005cd4d02c81b0014d09901800007c0603f01a9ced3dde9a405e6ba8c9de0600b800, 0x851dd00d0014daaa80c00007e5edb3bbd69ed36b5b02a6c0603f0140c406e124e60580bcc54d0ab6d264bb39ac189ea398ca32768b7af726678d795893540500002c07c0603f01a9cf5ae1201473ea3673b4f6054d889, 0xd1c54f15b6ab6184af7e3a5213140b8000144b6ef552e2d9533ad816136d40b5ac75ba734303c6e72300682a05392eb6d9c70f8ac69153c3c05c005deb6b54ac0d50c4b859d6e86c1f8781e3f8c752300682a05254e65016, 0x2896ddeaa59d78b0177b407e203570955400b800015952a96757b4c86205ac6135431281f0016054ddeb02e12ad95adc438480b80025b77aa9716ca99d6f5d8102f77e205b10785f450c8c01adcf2582a053671c3d6d, 0x38f692a26510dfa8653357094b6e8aae11ab9dd8382bcd4165ca3efa9f6d53b0710e6002a69cfcb39d5ed41b49a08c388001422f266a67d338cc882eac1f6a733d5104767a260230003e6d8cbddb9302d9059000851e002b, 0x613543128aa00002896d527b5952c0a9b6ae12aa8076bbe166200a3d32443528a30001e8519141460032dc2984b9d5d68fb1460011024d8381e80000ab02a6d56c92b2c2ff2c9cfbbd5372a55249ba9351cae94f6715564b, 0x537248383da174d5c255b2c21b92a86a292fa2eef859880b6c15a31d702a80000a17f964e7d4dca954ac0a9be2ba84bcd07b596c584d50c4a2e80000a17f964e7ddea9b952a95815376595687325a28f8aea12f341ed65b1, 0x142fac0a9b02f2481e5deca954b3ac406136d40b3adb58058005815377ac255b2b5b887090be0004b6a90bfa9a73f2ce75bd76045d5b214722f092bf146000051cf17f5372cddeaa4032f5e7515584b3dabf5deb872a581, 0x18b9ed3b614190c0184db11a2000055deb6adae950c800002b2a552cea2aa20309b6aeb6d66257de314005f7221a0db98bc09fafc5500017f5372c9cfbbd54ac0a9b25a05e490aa1461b80b5f7221a0db98bc09fafc51800, 0x57ebbe4b8d5c78bb5bbe6a0e600295a83263455d7ae10e6000050bf14777aa91cfcb353468a4db02a6e49654bd79ed3b6120e636350b570941c6efdb5ce01c40063240037e670d800002ac0a9b92577b2a552cea0f0370be, 0x14cb184dacc4afbc3980001428c5fe5939f77aa6e54aa59d6c0a9b924345ed24d0e21cda5f15c659446c0deb49673258710000285fe5939f5372a552cea032c0a9bbd6d5c255b27de1daef85988059a0d9100e7a945de12, 0xca954b3ad815377aded073cf69db090d1c5d8aed9107bbf6c60da154be3440000aaa436078c3f20e0019d48d3f85e4d434b1e2002f4a131b00033ee33aeb5db090d100002aa93dacebc5a200730e600039b57094fbc39800, 0x6e603414e4b70e444005de17f966a68a339e1c4688be20f6d72a552ceb6c74310d4ec2df8b440d380f1b980d05392dc390d00002aef55220f6d6d8e861908553592b4a731f4e50819a63dc310d00002980309b6241c0000a, 0x17f966a6e75ca828c388d117c41eda90d264321b5a6b25785246a5398eaff3dd0819b339f782ab5885b4e39e0e200086dde17f966a68a339e1c4688be20f6d6a927616fc5888dacc4afbc99000bbd952a9675d0ceb74e03c, 0x194ab1b12b09c446afdacbdb4ad70aed86c10c99000bbd6d2dad815374fa4ac89aa40302ba5fa549af1984e4a757e844cf71ea537ece1a50a5c86800cb2e9ea55471a2002c0a9bbd7456f6ba6abf5e05180001473eef552, 0x5ee4008000001577838d815374fad91afb696d6a900c147256449cfcea4c886e2516fa1888910284dccad93200177aa92e11abb3015baf64792f1e17a6ee0c0ad8000141c6c0a9ba7d6c8d7ddeaa473f3a90d16f6d2dac89, 0xe228ec0a9ba7d6ca4fc9591273cd7db5b684caa69575c152aa3db6b38af88fe8e1a415c86da4c1eba92fdee20063627dac2da50898bd083a8ec9900001577aa96cc2bee81e824728a7b9df16d000cb9ea042477454af800, 0x53725644c9f57c15e9f5b21a26bce7ddeaa551edb11fb4769325d9c1a583d7517531a5f9706757b50fd3592b4ce5f80000a92b2264fabe0af77ada5b5aa513ed632c256508afc3fbdc5b4bf000b54554ba80001577aa900c, 0x1a26beda5b5265548060a393f256449cf57c15d2f97ea9b5dce1e75b627f99d636caf0da0eb3c08670c004beaa59c71cdb539e2df2cd4dceac30c31fe7e42e744215c2c4b30f1c30018e4468bcd38980959796966180000a, 0x38752abbd4db02a6e9f5b21a26beda5b52652271b26b25782ed6625a570d97684338a000050d126577aa91c3a95535ed1cfcea030388a3aef6054dd3eb646beda5b54bf0ff1b43683a10d769c500002aef071b02a6e9f5b2, 0xc4a15f4332257c5d77ae75386444881426e656cad80035ed2ada1c30006c4d7db4264000055deaa4032c0a9b39e1c644c95a7d6c8518d135e4cadadb438752aa6e7538a7fb12b21dca508ad871000028e2ddeaa4030388a3, 0x7e00c11180001577899651b486beda5b5c654fa4fa133874a90980001554ae3de8cea714e63227dd6c509800397695911cc0005d77a9c500002ac0a9ba7d6c8d7871bbc4cb28da4c976706961eb696d71949f92b226a925f, 0xca36d2d264bb3834b0f15b4269ac95e33af0896e95e8ceae1ce2abe645228ad8000156054dc890e34fad91afbbc4cb28da4c976706961e2b684c95e36b696d64f9c321aafaa52236d0445128000156b2d8d2bb778f17697a, 0x25774d1280083402da14f7b8802c005deb4b6c42e0376e32364cdc007ba230be16c3c170005deb4b6c41bb71172170000370b91b81b800df802c96a1300152aa5abe38a00005071bbd54ac0a9bbd72264fd3eb644c8d7e32, 0x194f26e029304169fcff426171129cfcb3534e985c00126082d3fe540ff29ddeaa47a5dcbae2816d6efb015c92bd4dcae41c02d1286845f33a650575592491280045e1a11780099d329560664d32524822f0003eda5b08, 0x7e16d6a91e939f5debf3faa9551e44c95a8a98a2743f47674c005deca7937015b1b4adc6da5523d32364ce883f77102e6b192415d35cab86585f0b61e0b80024cc8dbbd94f26e026e36d257057c7f249f805c558dae4785c, 0x9577ad09cc740ca3684137afcf04a06ed25724917b4a69778319651985692bc148c97ae131e1e32f672674f31d065c005deaa50191287000c8bc0004f77f06e1903c44a00172a0640c001322a392084c0064dc0594db88b9, 0x2e5f85deb696d6a9489a9684ef023c6978c8bce08a886374a4f74a4a0e1fbcd4768f0004f799298d29000a5584c382bf9948f00034a0d20f19e42624684c005deb4b937015b1ca6dc42e0b97e16d2dad523d37131fc95, 0x4f00024948c86498b19c9599b52d5fe7b9f1072fce4807ecf129000ca79370137117377ada5523d290a494324d69080064dc0594db88b97e177ada5b5aa47a55623c4d70c69543f6948ed21de083402f044c9506909e6a42, 0x6e22e5f85deb696d6a91e94848be18d2a87ed291dde083402ea54cd507c91a5aad99c0b1fd44e2468bc005deb6b6d05cbf04a49e11e22f4c2d29a5de0c65253045ebd295e27ba6345e0013163392b336a5e7b426d020e03f, 0xb8170002fd4e4170005deca7937015b1b4adc6da5b5aa47a42e0b97e074ccbc9895d8fd4180b9ef2255fe7ba973e218c1cbf28381fb3c696130058004c4a0e18d2a016d2805800bbd696d885c3a665d1799700193701653, 0xb30b857c0c61aa2873b99ac78109bbcac0601700058916fa8018a9bb23656b55922cd30d475759795480f46339e3d6db5979f13c491d9651eb857c0c691a35450a9d5589a73bca395932ccd1c656ca9723e3c08654a5cae9, 0x18c0c06a8f51ea000113a91ea000e7c635c35aac94c351ca6ebacbcaa521d5626953b32e7c5985f0318180d51422973b99a11e0000f463ad564a61a8e39ea6ebacbcaa5646ca8b70b847ed1da4c9767047c875589a665ae0, 0xad4a394dd9123f69325d9cd4734a6da95566a616228f9612a1612cca094796785c00073d4dd75b2407a3185c9293e72d92311e3d67accb5380780056ab2530d4729bb2273aa8d9e1eb65acc5971ea0014dd7597954ac92f8, 0x37caf555690a2635562557a1a5480029baeb2f2a932167444047c006820b8a900039ea6ebacbcaa59d72a494ad564a61a8eb2365665dda5581bb148c60b965e76ea3b386999d0f911ec85a091005d0007a8005c664447800, 0x9f396c918f55375d64a56ab2530d47591b2aa715606e90e318e755127c54acbcdb0b8b1147ca7950af42e00055921c3729baeb2514e1cf97954b3ae54ad4a3aa9d55b2365751d9c2ef92cd3544b4847e76952c532be53adb, 0xa1b418cbd579be3554b67760f2665408257b29ce9800b46a6ebacbcaa42872a56a51d54eaad0da0d55d5aae11ab21f3bb074d29582119a32e0014da8f9332c2542db57ab328d4a7a58209271910016494aab49be5480001e, 0xc1f6a6a893e32e65c0001e9f396c918f50b85494dd91b2a47ed257592964a619cf2aa74d4eac49a865d6b4df32e002b54f9cb6a6ec8d9523f69325d9c03c48c7a955b3d67de405c2a55d64a592986a38e7cbcaa554eaa991, 0xb2530c0f4949f396c918f50b874eb528e39f54eaaa959bea60c8cf1a1aad6abcd45c235534e77334bb45283045e002c929d58921e6a2d656b37ce98000b807a7ce5b2463d6b5592986a394dd91b2a47ed264bb3854a690dd, 0xad564a61a8e9f396c631979db65c0f29baeb250918f50b874ce7cbcaa59d72a591c976706ee1e4789f4c8a075a18a61db212548f0004f1a0c7e15acdf9a6a1c3f95c5962f095334478001729f83f0000cba9baeb2f2a90a1, 0xaeb2f2a9675ca9252a9d554796904e9919e34368355756a7e1708d59bf34f3ba875800ad65e29254c842e000ad564a61a8e9f396c631979da0794dd7592848c7a85c3a673e5e552ceb9513e99140eb4314c3b6424a8c8800, 0x7ab5592986a394dd919f396c918f50b965acc5970b80000f4f9cb648c7a9cf5375d65e552ceb952c94c3ad431850a2f0b83e6e013e303546da9ce83721c5e05c0015aac94c351d3e72d8c632f3b42e01e2463d4e7a9b, 0x220c31f90bb2558787a8005375d65e56ab6b770c085c00073d4dd7597954aa9d55b23656c956a986a380f05c16f21d56269996b82cc8f59e34348fd57b4621c632e11423573b99ac78bb5bb8420612b00f000588a3e4c8f5, 0x4b25ba1dc206a2104cd0004125ba86bf33a05b8002e32dc5b8005979a4548a90005f279ccb800110d48c88005375d65e552b23654e781e17f9ed5fe5b24765f2a675b2c1707abda75a3e6e05a57de0780057597954ac88fb, 0x772eb48b85c3a0002c791722e002b5592b34a6ebacbcaa4c30469913b967ed4d5127d946d264bb3930d471977b5646659521bb878cd3b975a54edaddc6fe6680056ab35648c89976958a6dc4c351ca6ebacbcaa44409546a, 0xaeb2f2b534a8636e314de3b80fe6ee44db5273acf9d322c79c0021477a74c0029baeb2f2a959a618235ed591b255a8c8cc33b9944bc99751d67ed234ab5392edc551b38669566a39b765d479d0220fe626ddc334002b513e, 0x3f00014d9f822aafa4ca9d1b32b1bf35c5eb9da8b1f8000a6ebacbcaa52527d94153a4525835c5ea3568d1f8000a6ebacbcaa4442c8d9557f65f3d88db34079566a3b385df25a60b48274951e72c9759f73f9bc679c0029b]
private def sub_c_0_7 : List Nat := [0x45e8f00029b282a75edcb0084bd576d1a45e0014dd91b2aafecbeaaae15d65e55222aafa4ccff53a36651cac54aad9d01465eb2e68b2b82814b183e97086f610a000918a6ebacbcaa44409546abc7700fc3f991a71d5f37f, 0x334afecbeaa2555d65e5527b59ec7a9e72215c2b533a8176e314de33f16d51e3f989b550fc0005375d65e59a619646ca81e334afeb867b1eb549ed1e7ad4ceadc597d558a4fc5b525502ee05e311b0e50a49453b264e7667, 0xdeb951a55b80b8eb47cdc07de6680029bb236698659503c6695fd97d555c33dd7597954846bdaad44407a9e72550e4fc0f92c9771a5431b718a6f1a3c4292514ec9939d99d179ce001236269ce4780014dd91b34c32ca81e, 0x7dc13ce7000b2031ce69cd001548e71e7ca96d08a309c53785929911f79ee059ce00106e18db5cf6c24c8e290dd0c8f380009e4a99299125a451f79ce000a6ebacbcaa5669ed01eb23656b530c11a66b3dabfb2faa8e7325, 0x3a0644cb9ce00166992a9bb236547c91422bbd67cabf1f2002cd3255375d65e5527b5646cad6a0b9951a53adb703e6e01ce7df9ec964f91f20014dd7597954ac8d95b255a87cdc027d696d7d51b5367cee1ce39a234b3b0c, 0x13a4fad264b39d65f550c6cf6741a53adc536d6ee05c6fe4527fabe91976a4c1a0958a89bf2eb1843e4005975375d65e56aca96d0b2114612dfe7fe2957d232ed4983412b15137e5d6308e80005375d65e5527b564ab52bf, 0xa8a3e72dabf9fe2a3338a6c3d83eb555127d3ed5f67bb3407abacbc64bbd6ec0d0b718a6465da9311b251de354853d5bcb8950928799c0da36d6ee382334002cd01e5375d65e552b23656c956a7b46687d96764a3e6d7e1e, 0x2180014dd75979548b39cd2f271f33abeb236555fd97cf7516b55b8c53232ed4989472b1511ef548ade8b4b83d2ae154a4aa263cce02eb4c791f1fbf22188a82d980bc7a9adaddc704430002e85fa16c2d80038ea6ec8d95, 0xad55449f4fb57d65f3dd9a03d5d65e55238f670860fb2204a9f91153336e314c8cd46520e9db42c8dbc86000644ce8b2199000a6ec8d95a8a3e72dabf9fe2a3338a6c1f5aaa893e9f766abacbcaa4668f896721982d9d199, 0xb7166a5e552118c977abf8444875fd60637d19846000ad58a6462acb70a6ebacbcaa473446bf96df78c46434118002465521f64409514828c501f91153a76d0b235f6de368a3000537646cad451f396d5fcff15199c5361e, 0x930a8a8b2a4a58adec8cb855344c79946b355484616734069992b82deb6d0a408c000a6ebacbcaa45f55f59aad4d29d6db8c536d6ee48cbb5262361a094778dc12b71e72a0a4000ad58a6ed48cb2f261515165372b2baca3, 0x8684300010c537646cad451f396d5fcff15199c5361ec1ebaab555127d679264fb57d9ec0f5759796e314c8cbb528d522b7970ae12508c2c97721a5e3d4db449108c00031c91122000a6ebacbc57d5aadc629bb528e46597, 0x9f8af843c87b467c72899103c0014dd91b2b5147ce5bb3407abacbcaa55ab3dabf9ff3ec542beccf5445313ec1f8784610c2c8ce87d967659760686f5118002cd29baeb2f2a934a644734f888d2cfbd5f912ac16bfef18d4, 0xb6802eb529bb2570304d91c1e8974c83fbc0d2abbd7ea8e319d380b000a6ebac9d929222ed0f98340fe2141c39e0fc0029baeb2224ed9203c2322141c39e3e40067b17a3184600053764ac8d9503d66aa28f9cb623261cf9, 0x38b6b2a8071aa56054dabe07f6c85f5cb1f208d86303bee0fc0067b1f23e400689a7cafc7c80001577ad8dac0e354ac0a9bbd682805a2569984af7abfcf76b54843398a1301551007e00329e4dc0577aa95a5b627a5b8db5, 0xc253095fe7b9956dc15070a2124935a53456e949a6c92fa285fcb8738e0fc005ebc24a366d4d4268a509a0000141c6ef552b02a6ef5db217c3e5ed5cbc258cc865d2176c97529102440000530c6077dc8600001577ad895b, 0x6ae2faad93400002838d8109e829abd502184885ddc8c1f8209100001456ce2ddeaa56054ddebb596c6a803fb6ac26d90beb903e6ad90cc118485de0f07e000055deb6256ce2dacaa01c6a900cb02a6ef583f24482912c06, 0xc00005071bbd54ac0a9b17cc89b412d02c05c554920dc0580000a0e377aa95815377ac91612af19ec7cdb2414c89b401602e2a8910000141c6ef552b02a6c91134b6ba1b4940b6184b45f225dd07309100001577aa9309, 0x9605c0b5b1c4ac24030000155490534ab639d5b4017000028ad9c50e377aa95815377ac1f922bbfa180b3da61974b4e692d742f1a512b220d5ed96a54782ef09578d7c0195fe7b5298424bce19a8ac146cd0a10b0d3eefb, 0xd357dca069b60f92349ca69492dd675749df5cc2f50a6a2d04b61340000280349891856c38ddeaa56054d84b4bfc881f869414d2aefdb124582c910003d3ac9a60432440000534cc9b94d8803f000028ad871bbd604e2806, 0x7dc4d00002c20b1b082800bc95b2bb5d7c2448b174922440025148dbc526253aab5792e8910002b61c6f5d8100d2324c1228699ed3b12dc253f89a0be0d20fc03000015262465deaa4a6c0b90cb657486aea4c5722d92e2e, 0xc1152b079340020025eddcb6ad5f1680100200244a7620b24aa913ea94519a05b774b8e86f87a27c00244d522c96d076146001226a9547b56592da0ec27c002ac9345d583ed4e67aa2636cf0ec1d8002edd58ab35687d8bb, 0x1461c6da5e72c8779848be038d440e0005cc1740e000aae0700300001577ac0a9bbd656c035b4bae5918484ab642fb158f9c2448b17276925a2400c93e21c20008006af8b70e84b9129d882debc252f6a913eb6b772e4001, 0x53d8958bc680380017054602c00005071bbd548065eb00201af68a3abf5e00e05d02e13c0b5acb6378584e25002002f5ddeaa4032f6d5faf1456e1d8153612ad962bc5d2494e4aede0b6e8d05d00002aef552018006abd08, 0x57c71646c993f64140000a09e0040e071bbd54ac0a9b1fa48d91190b598970b9afbcd6c30f09dc100edd8c1f2816f73da7679602f7d10500002838ddeaa4032c0a9bbd7454035edb863f6afb22af01b827066b59249a65e1, 0x201946d213e00002800871bbd5482790527c3f491b223216b376bbf7630c81e105000028278010e377ac0a9ba955315f1b238ab82ce48992b4f8d7e8e0ae34ada90d077c0f0f5c78824b0e613e000006c0a9b4be416a554c, 0xbbcc88c85ac28c520addeebccd32da84c8510d82199a000642a93b184d7dc95910b6bafdb78bc2b6002ef5520785f450a3b9249ac0402a6df6d60e52bcf78d8a4000bbc642a96ed77eec61903c28c000050fd1ff52aa61b1, 0x5e056ecedc8b4656c002bfd1a56c00581536416d90bea7c4140000a0021c6ef552b02a6ef581c20b84abc54527cc88c819ab598970ba5f35f79ad8548cf602e4c9c083e56c828002fa2851db6f8470110edcecca7000000a, 0xb48aa8fa4a63ceb6d1dcf7a578fcf380084cc9491e5b1f6c30f38005376cb15e2e9254fa60c8b92f84379ea2c6b8fc1b83700002aa95b5b904d30460f3a00000529bb654faef5526816dce2db5b904d30460f39c002d967b, 0xb654f87f85d094d5c82871bbd54af5990b9856f091ce4ed52ce86bab97add8194006e79e458269487e131e3f9ee0980000aa56fc2085bbcd4c1cfc0005729c41341104c0000529bb654faa5e2bc5d24aef552c21a8b5c4a7, 0xaf10dd3b7272fa286f936f0524140000a00205838ddeaa4032c0a9bbd64141334a27d74991190624c0ed65b5c4bbb60e12b9139ed3b6123f17ba8adedb8757cf5026000029a64280872ba1b263c7f3dcfc000014006c0a9b, 0x1625bea4200002882dde04d6d000d815366bc7fb00bce05838d52bd6c173d80bc2448b30da342850192bb10768bc0000ab46ca5daefa0848500000a003778135b4b02a6cd78ff2c975efc0160e3548065eba2b7b6e1d5f, 0xbaf79efc0160e3549275485e12364cd44b42701d8c1fb7a2f1178000148bc82801bbc09ada5815366bc7f964bcf7e00b071aa57af09242b7a5006ade5652ed707aeec1010927000014c95d8d962fa2841dda3d1d98521242, 0x4c00005071bbd54ac0a9b00209ada5f8bcf75cb21050956ca9f0ff17c56d92922bee442deeed3682f1fc80100002aef026b680040b071b02a6cd78ff20b73117e02ca7c6c828000148bc82801bbc09ada5815366bc7f964, 0x9949c5390005587c6192710002f49661e4a40002892d91b264fda4e00002aef5520180040b65ba94098034ff0a2afa4649820a1c03484fcfd95d9e5dfb625934322f0016054ddeb91927c382bfb5acb662a9020a002a5547, 0xbd614496a4e91327eeb9b1c65946d21754fe94942d78985329298704d72414280009f65a484ca0dca14005815377af0959674d33a7b9fb4fe00245a784f0002f5d8165b31548278000006c0a9b09f65b3f05149c94a6725f, 0x75013a6125842f0036144830542cc1a8900002aef5e7aa40303891575013aafdedbdcd321404c086bb24c02b2a6a240054a38aafa44c950aea200000ab02a6c384920e24b5429b13e4a1c002f93e47c80000a0021c6c0a9b, 0xaa40315faefbdcd314a1145112324c069528001d4369e026c33529400002ac0a9b00293aef5e7aa4030389c991b265441f13f60948a55f57ed31d45ed099c04d866a51a002c0e16c1f8217561ebbd6d6d65e8b8ea26a5114, 0x37ad3957820a9e2af82a0e17b64940850f0712fa88229061f97165129ac4280d91b2bb258ea51b67307e328de349390000981a021c8651a000055acbbd79c00871b02a6d2fa4e512a354a49f3623ab1928900002aef5e7, 0xabf7b427871b02a6eeba5f334a34005e8bee5f5d8a870016054d8fd27d52aa6288bae9fc0022fbbd54800871b02a6ef5ddfb62590c868627c9cb0904fb2d9f82892d4fe9c8005815361c517dde3205909f552bbf6c74300c, 0x2c1c6c080538175d2fb2228d6b0e00000143f40b5deaa40314da1591b266d61fbbccaff3daf079d07ea200bb42700e000001577aa907109ca350ac8db582f135de6b7adbdd880500a0002782a07801402800bbd5480604e, 0xb02a6ce054893f4f8752bec65528d8db4bf179f30a8db4828725a6ab38694e00000a3cc20fa8d000004e054aa993fcd959c1d03a7079c00000280b5deaa400438d815363f4e05b5b68dad2b81cb590191299a380000050fd, 0x38184abcd5fbda00427c1f0a2ec6c0b221916b2de9461aaa5064000aed85f0909d2495e6afdedb98501b8b0ac04ed77d0425280000504f0e377ac0a9b0780ee495a3c5c277159cccc25199161751a00005016bbd54800871, 0xb383a4910000157af0904f0e29fc0b5deaa4071911400176b10a14613b85c0e000014006f5871bbd5480b27f50e7030904f83e145d880cb035e6afded1916d2fc5d7b7bbb50a8d55283200000abbd548065eb0e20593fa87, 0x3357b46400001577aa9071bd60593fa8738184827a8d03979d915acbcc51b1281c0017ac38ddeaa40593fa873818482780176307c288c8af6e640e5d72447240e00001577aa9001b02a6efc5d724598776a15b4985f25db0, 0xa95224d89142f27cd3b99a000b94f99f300002aef5e7bd0072a900c0e302c2755fbdb7b9a6433098700005e7bd171ef33f8b6a452a525222b0730f616334000055debcf54806071b02a6ef5b22b5979adae2544b01b0955f, 0x4bedad0ab6f528354cd00001407000871bbd6054ddebb8f7a2f38c833409b0911409e701f903b25b68cd8e5119000005114b8fc842892d9126c7191f3b787000000a19177af3de8b8e07000871b02a6ccd2893809482892d, 0xb2d22ce0051cf6a1644c9551a7302bbb14bfbb544800cfd07cbe9c00008bd390c803977aa9071bd76070904fb2d22c8dd7b3359fa0f97d334000055deaa4032f5e12af357ef684f19000438d810a2a1543a8d398ec4886ed, 0xe42fc8beaab0009e2ef5520197aebc55fbda1c53f801c1f6c05eef551b96f394ff51a002ef5520e20a9468683601338ebf22faa340000abbd54838b3cc9b95da63f8bf0a340000a3348bd390c803977aa90010e36054d84f, 0x50a07038d815365215f975a7d69328e61362520000011d57aec0cff22852196cc5916a40a40000023aaef5520197aebc55fbda1c6c0a9b0541c2492ab4d723529cc7b7975d2fd0898533cbe94842cab93bc009a6564a4000, 0xb02a6ef5a2f4e40706419a5135e082a7829157c1507050f7b6495cc810cf0e606800bc60d80a10998f5b7bee9e8dad5f0050016054dc920e377aa928719000428e7b92a4342b8059200140000120aa34a40a7290000050c8, 0xb654f85f62b094d5c00871bbd54af5e12c5c09b2d9901d8740868000156054ddb2a7c2fb1584a6ae1c6ef552bd6058c85e62b6c9709110b7bbb7170a117783f52e08b9041400581536016d90bea7c0140000abbd54806071, 0x2800d815376ca9f48b81124b881c5cb78424badba2a129ab805bbd54838deb20b6d6da5b9d6fae828e7bc25bc41bb253ce0dc00001bbd6054d84ab654f88290d57f9987cc8b75577c2c964e2095ce290500002ac0a9b, 0x6e01400871bbd6054ddeba7d22e04497924a8b884ae38ab6f2dd1520b75d2fb4aba5c2ef770c8390db3de3fc25bcc82800a7d22e04492e2128b84105000006c0a9b6ae12ad953e9170224971038b96c1b91425a3fc3b037, 0x7dc4a8f38000140dc02ddeaa466ada5f82c9ab2ad99a00002800e5b06e016ef5520181c6c0a9bbd6d2ae970b8399edcc92dc255ec86d7929157cfc5edbdc668005522ceefd9d5a51fb5359114800002ad89646444340000a, 0x9240dc028010e377af5851868c5ada5e72c8c4f11ea4deb84992d48beece8f38000140dc028010e377ac0a9b38b96ccd05157c3ab07db03ced2a0e5d2e1679c0000aaa56d2fc164ab679f829e70013eaedd58ab24d07dcc9, 0x4d64ada541c4cf7a2efa7f6749c8004bebac592da5529ff569298bc99d237735d74e4002edd584a600005001cb60dc02ddeaa41c6e9a2f695070a45df45e00005552b697e0b255a45e000f3cff33479c0000a3cf262c0a9b, 0x9d2a36f95a33bb7dda8e0b0804ddd91e7000d299d16451a000055eb3ceab709272a919ec1b805bbd54800871cb68bc95a85b697e0b22535120000541c41577d428000157acf3aadc259ec1b8050021c6c0a9b9ff96d17a72, 0xbae59356253c3581d9d5f745e000055deaa4032a502600d3fce2d94a9179cb21e051ad472b88181acf21e8534e40000510506e016ef5520e36054ddeb3ceab70967b4e552144d4a38b7beca48c931871485b4bce59330eb1, 0x3e47ce671e70000288283700b77aa90010e279d1785125b3fe6719a21a73135bbfddac94cd00001479e6290506e01400871bbc9cb2da2f695072e95e8bbf6d58422f0000283880506e414f3cc54e48beef552b02a6eda5f8, 0xbbd54800871b02a6e4f9e75101455f0eacb716f07e32c2c6c6f3964e0b7ca0f9e70000281b805bbd54800871b02a6ccd48993e79c28abe1d552b195b0ce46c6da5f8bce592f96f6e306680000ab02a6e4ac890af75da51b1, 0xbd796e0fe1a410bbd46df7caea1cf3114b608bcf68ea3612324c6504e584b20e3045e002c0a9bc357ad395ef6278c1390001aac2841043c91aa656486b2298d3900024d95e8aadb94945e8a6425b48bc0000a33497c1b805, 0xd5996e0fa2f0000281b805bbd54838b4ab68592f9105b020ead19e733497c060015368bea502600c716a448c931c8946df7cae79b0f0a683f9413922f0000281b805bbd54838b4ab68592f95f83ce6692f905018006c0a9b, 0xb8f7a1896197e495c7eae2000028cd03700a36144e25594001395e8beec85448006749caa6a72000ce9910fd4e40006c4beaa57a5a5659a9ac246c000ad4a6c6c4bfaa43600000a06e016ef5520021c5a55b42c97c917cff, 0x931c89a620a08777ed8eb2c160ac0000abbc8bef39e733497c1b805aa403000871b02a6f2dacabbf6c4c85be6d0b8977e16bdd83f0f34c8518202184295d263458ea057266468572a78fcf8cca361cb01580051377db45d2, 0x244afc1580001577aa900c0021c6f5d8100a0dc8299a4be79c15851cf64b67fb6bc2514ebd90d3988572dd79bd37c943bb1abec214a5ed1aa0140000a3ce6692f83700b77aa900c0e36054da2fbce0ac130069fe716f7548, 0x69575c15826510afe4f82b00002815ddeaa41c5a55b42c97caebdf800a006c0a9bcb707f5661ac36a36fba872281d81be0bc2f6c015800c743aa4f83700002aef071694592ebdb400a006c0a9b0a2938e4c9991bab1929fb, 0x98279f19a2f49c4350aad9291894f38000156054d87100377815de733401482dd27509fedf2d929185917800932a6e49313bc585a57436c7e79c0000a9132564f9b10ae3ab1919a000099442bf93e4140000a00a1c6c0a9b, 0xa23a95f60f9828bf19eeee1785a0e1e700002af5805b02a6c38801bbc0aef399a57f84882e5bba554a4cc8d04a79f1d10d42a362d65b5c4b750fc0d800002a4682b932096f5805b02a6c38801bbd79ccd2bfc24416e960f, 0x362c8b289793e769130100334002ef5e7aa4146d5d4acb7a5b81ddfbd23600000abbc0aef38050021c6c0a9b20a6686c0513cf0d3912084156c486ae206f85b078370017ac02d815361c400dde05779ccd2bfc244172ddd2, 0x85010e57436c8f8db1fabf9ee0ac005eea2b7b6e1d5f3d47e00000abbd6c48699a25b52f4b19a000028388010560dd2f8d8bbd79ee9005aa56054dde9b62434cd6194fe4b71d4c175079c004beaa58e64f99a33400244b4a, 0x84c98d1dcf7c7f2936bbcd5730463f9090ba0017198b212003044284288eecec2631b71f640d8000028a01094ce98d324f706e00005005bbd548060010e36054d82bbd179c1ba5f1b079eda99a6740593fb22b58efcfc34c, 0x956ca9f2bf04d8482edb4bce592ac109056000885b2c578b94ddbddda2845de0fd4b822e410900002ac082bb658aef58055374f95fe12c5c0041365b094d5eef5520e21760c1d0aa172ce76b7b98146608371b180af73f0, 0xb02a6e4f85d3638cb288e9b496732585d00002ac0a9ba7d27e4ac890940ac028010e377af5db4bcf75f309050af68ed265b0a2afb25d9c34b8485a03b83e1740002bb02a6ed90bea7c1280000a00b77aa95815377ac15b57, 0xa1755fe1209e0041365b0941c6ef5a3b480ef25d9c17cdb660914b596c4749461912324c25f83f788288be00002815deb00a1755fe1209e0041365b09577aa90717fa4b486b22038322d66687622f80000a09401400871, 0xc976700e0000577ac0285d57f8482780104d96c255deaa41c6c08be13a3213f92dc74452e9f1d751a0f0783c86353b0b617b38d6f258be0000285f09d0577ac0285d57f8482780104d96c250716456b30b94619000015deb, 0xb0377838801aa40141584a0baafc13612cb613c5f5b4bcf75cb201cc118e81da4283e144e49220020002502bbbc2f8b201cbaf7e2da5eb00a1755fe1209e0041365baa41c6d0db0983392a20f87faddb0bdd30780edade8e, 0x2a6b16a7642b6b055d5250f2364c90d019822f5abfc240eecb04fb02a6c886edc4b85ede89d1b237ed2294bf95eebee2b8ed5b74d69b5a33426c2b130aa309d31f5160140e234608014002e3312070000487cc014005eb, 0xc8c4f03c85d00002a0fde8b8f74800e2d056129913d0bf177db782b0017a2e3dd2b58226d8b6f094002c0a9bdbb1e5e862505600005608bd6aff0903b09f8e800a9ac5a2ad3b55221a856d6005763799dfe2500a0000563a, 0xbf0cfde25370e20000510760022415800015822f5abfc240ec27e3a0038b6c0a9b00b07ee8dc70561776ec79c4adaf0b322b697e0146a557c4f03c80500002ae3dd2ba3822f5e12002a6b16d815361299130042b7e2f38ea, 0xb63896a900cb6882ae5b4a02c823199f8839a153b5ed06e360388000158eb045eb57f848130015358b6c0a9b09e0ec02816cb60af6e8711569dada2156d76b38f80500002800e2db02a6f6e8716456b312f1f0e2000055b4, 0x55b6054dc89b2d39adf54d694321045f8626c030d55bd5585c6c0000156054de2d6956d25eed22f63200000a04c007168716456d25e8d317d67038800b0392ccc5a4cc2a245f0000156054deddbd7848130015358b6d6089, 0x11369ec0a9bb4d77ad9cbd2e82af5848992b6702be4b330146d2246cc29c87c000014a6b16d81536ab6cb0d81f073da50c82c8c246c0000152272a34a17fc550a8f1b623e0002adb02a6e448d8a95530e28d80000294d62d, 0xc244142d0f8b4f6065e93cc66ab78d11bbe641f1d4392c6e978e91b001adae7ce69cb38ea529ba9b964d7b0041a46ebee3a8ed686a26cb325049a085520e00044da7b02a6eef5b397a6bd236b0b3992ccc5a44e598482800, 0x237749a5b4a3384140054a051ad7091050b4226d3d8153769aef5b397a72f30da4c97673583006243f48a309bbe46e728a1e35456555c32443646b60bd4a440bd800628e50181220016cea50896003f5848286257488a6b5, 0x39648a79dc32f410b3b98e29cf61af8b220a00014089b4f6075adb397b9e9a510720e0035ae12050226d3d8153777ad9cbda945ec82eb0b3992ce3998b4951139651bd1b2da59050005eea5028d6b84882da7b02a6ed9b12, 0x1d37609a80097b69ec0e61b4992ece1cba9596f2ceb5c240a044a9bb4d6cc9ae1a7f907ee80742c77607491b001528146b5c243e044da7b02a6ed35deb672f482c8d9328547e9142156735868e62586984dd21b377d8a107, 0xa95670e59141fba0d7fdd31ab96d8a394e340c0c717a2f40025eda7b03986d264bb3872ea5105cb7964146b5c243e044a9bb6646c8a32c26b73c50dd32202ef19ea5236002a565bcb20a2d3d815376cf0d41fba61d0b1dd0, 0xb4f60730da3051ad7090f8cb7836d264bb38a6eef91b5ff86589c1f278ab43a17aba173f5b5d8afa3a63b5a1c1ea42a219282a1546030d0e80025eda7b03986d264bb4752882e5bcb20a35ae121f0226d997a2be500bd000, 0xb02a6ed9cbd397986d1874ba374af32ffc32c4eefbfc278450a05ee65cf50f40420e80025eda7b03986d264bb3968ea5105cb7964146b5c243e044a9bb4d6cf06874610ce89adcf14374f0d8740016ced3089a944172ccbd, 0x62441c5012b30cd2cce0f80000a044da7b0377ad9cbda944172c874d6167325998b499841d272bd01d00054a20b964146b5c243e044da7b02a6ed98746d0d29915d1ba43f73d6190e8002a5105cb7964146b5c243e044da7, 0x83f742e7963bb03a88380097a72c44da7b02a6ed35b314186b0ceac0a182efb92b221226a405a674368a2ddfd93686a21281aa501af9050001d25eddeb4f606a55b31120a05f59cd606754db6851377d7134a643966a69af, 0x41a45050f212504d4d391b00152ae98d5cb6c51ca66a0613d09a800b4d6ce8acaab8636491128000226d9df7cfd39850e8339e4520fb00cb646c000280e92f6ef5a7b0352ad988917d673580f820a6754d9af1899672ddd3, 0xcb2226d3d8153769ad98fd42b5224a9422bef500881202004edda4f1c06ab7c6606bee24ad0917680400007411369ad9d4a20e46c7ed4842a41c000280e92f6ef5a7b0352ad988917d673580f820a72cceda657e46f05b2c, 0x57f9fa7368322857ca11409520400054a0e92f6ef5a7b036cc4482817d6735868e20ec497fa9b6266747c105cb396e0fdf761177c0849518850808e832be4500900097b77ad3d81d60676735d0b9f9faec3a3022002fbe5b, 0xc96d2864145b397e1898ddd462846d6a5872a06ef8bc028ceb038130000294d62d55b6586c089020855800b7190048000280e92f6ef5a7b0352ad988917d673580f820a6774729b20ec497fb13cb396efbc1f61177c08012, 0xb2d399a50c864b7e0b2313bee4419d6aa1069d8da0c47f35285e123ba604c0027657c6d2a33f9bea2f0620000157e14d62d42bab30bbee106000050125358b556d81537226cb4e611204055a6842acb2d208357c16afb910, 0xb02a6d9130042a5d1965f8cb63aafb85d02404ea910d332441b7e07bea2f02e80001400716b22bd784a5e8744e75ee6957953135d461de69bc521e92f02600156d815372240901317f9640900001404d4d62d55b6054dc89, 0xb038e8028710bb6b044db109554806092be4d2992a87b7aa35040bc1be20e0fa769323654a57bafb1d92d0c43bc77684005000d4616c3b082310005e9610ce9f70a11fa441d88830000295fe3a00a1c6f5e1204c0054d62d, 0xc5b606a910dbcf795215bd0e2000050059836c307deb57f84813001535606d6089b621289ee173b754806012b493909a287a9c13ece6ed7dd031d8a422d20a41e62236557e617235184e103bc60ba000052bf04c0054d62d, 0x360427d969a535d4c28c3773bf8a27c0e2002f5e12af3ad800e2db02a6c3b5e5c98a326bd9655ac4c2e80001401707deb57f848130015358b6c0a9b0bac89802152e996c3887457d5ec09eb6b2cab6f2b13026002fc001, 0xc1e00716abe2a642ad259ca9c3600000aba4286f28bb125a0eefbad106000055ebc241d2bdd79d6d2f400e2d4fe09ac0df8cc369325953b389cc2ee5bcea1c5890dd17735cef1bb6a21502e8000149cef5e120e95eebccbd, 0x20e002a904fd0765b2a72107768f4766120e448005ae6b441c0000a0038b6c0a9b624bff0cb135564488280001554af28831245904180001400716a7fb6183ef5e1204d6054d874af7ad82e8831b01c70ce7a0ba000055b0, 0x57e0980992d0ba226d8883026002d6617aa020c0000a0038b53fe0fbd7848135810bb5484190509fa0dd411286241d84ddf330daace68e0ba00000e2d4ff7af0902620a13f41d96b02aaf90829077b13470d820f308dda58, 0xbf789a4cc8d106014005a047e20c0000a0038b6c0cbd113ac19159c11592ed207100002802e0fb0204f0b4c1bd6aff090260038b53f92d0bb2f444874d60362ce07117c17400552b6b6d34b017cea13e1885d00001660db0, 0x6d642a32d9c219ac027ea80ba000050051a2afc1354d39f54b3adb4b6b7af09001c5b6070b69921813e0d97d077a3ace1982158893b0130000295f826002a6b16d8100b83e60813c2c1743890db6b6d1915ac9c96fc0b276, 0x2783f0405d16e9d838e256d436f4184f0260000560800a3455f826a9a73ea9675b696d6f5e120038b4388d3b38662dfdac513a1827e220e200002deb57f84800e2db02a6f15d6dd3c13f5407100002adadebc2400716d81, 0xbb54adadb43e19d7436991b6dcc27910c44da8cc68eb3804c0000a04d53400e2db032f43a6b016f6708505d00002802abf002a6b168131121d10a8b70260015f82600b535000d139f7af09001c5b6054dd52b6b6d33a812, 0xa9a73c3a57bd6d9d6f5e12af29ce5e801c5ac26c084fb2da0e694d73eea5d4c28ca4d3bf8a3903249f1fa88300000716d8153754b2a6751b6da827e830e20015f82600b535000d139f7af09001c5b6054d81325b8eb07e16, 0xb02a6ef5abf04d848029cf1a2802a68136120aeef99825b8eace5a1c1f6c34754ea896909e87197a1d05a8b7af69ce4cc8dd6d9d4419051b6f6b0d0dd1b37e341cd27284a0fba9753087693445296911d980500002868826, 0x39e2ac44cbdb02a6d893da1078686cdf8628e509466a43bc6a2298e2ccbaf1f88a0019c71c8b7cb3534d7b126004b438986106002eabf239e45191071000b9409813001642c4532b167fe7f88e2d0c24098000140054d62d, 0x2a6b16debb038483a05d16f5ec09c9991a42b5b579bbf6733ae8e11413ecb03bbd5a0dc44c5cfc599b52903c103a7850b58874a6aa7b840fd4c105d00002802db6a9a0071687416e42ace05d02777ebdeb65352364c8d1, 0x16f234784991a38b65ed81d60c26ef82bd1c1754da78903038b324c0338fc0d657032002db54d39efd975a1dc6ac100d0000340648794ed2e7d4a5a44770064005b6a9a73df967e0542280000a00b6daa68d139e2ac44cbd, 0x50016db54d002a685bc8d1e034716cbdb03ac184ddf112228bee860337e00c8000140145588a0502dc68801c5b6daa6cbdb03ac184ddf057a382e9cf534a6c0c82a3ab1146c16649815d8201900002855805b6d53400a9a, 0x91a3c30d0830357e00c8003f6e9d890d9628e501866aa2c0680d00074ef690ec4b7e40c72bbdc034000050d10038b402db6a9b2f6c0eb061377c2e9cf1562254d02816f2347801909e2f13c02a6e6e4b431cb032000050ab, 0xd067d9962cb29806d9388e000028140897506f21c9d5be60f240e831246b02e8000142265e8050038b6db54d033670850be16e0a00c80001417402db6a9a344e78ab1132f400a9ac5b6054deb061377c0cb12ba40405bc99, 0x94436000508ba47c589b1d1923600000a91b82c5bab2bee5029428dab979ef71ee28aef85a80001565949cdfb02a6e44a9ac5b39a5e8ab4d169325d9cd60c4ee96aa11c74646e0b56587c074d49ab2aa54ac411c00005439, 0xb6cb2ca581b64e2d400581536a4ef5c899be23b094e05602380000a52737ec0a9b912a6b16d089cd65847536aaae3eab8b51b17df1cb2cb684b57a61ac002380000ab02a6d4d62d67577cb2198326361a534bb6c2dc41ed2, 0xc0abad63e7f20c6df2db3182e1f860b0f11c0017387e0fc002f5aadaf157e70612b02a6e7367b5614977eb8f0182d4eaa6b91a2dd57cd41b0b1f02a62948a9d4552116a0025464259f4786c000015c5823b2ccf5801d41e3, 0x560abf094a255a1befe5a411c00044db1b596054ddebaf15e6cb2adaf79edf7e25c2ec4f551050016054ddeb91325556857af0abeafd28dfa2d40000ab02a6e812935358b676d0811c2d67e4950aea7c5baaf4e980283636]
private def sub_c_0_8 : List Nat := [0x9db49a942b050cabf0957b10d3c6bca7d9aa4300000a1fb536a308915685700548c2a5970d0bc4a841c0054ca9b5e2bcd7ba919ee46ac820a002812935358b6f5d819db4227308e1136c72280c71e2d482d5fdfb49a92d28, 0x526a6b16ceda1139847546a995347e9079132545a85771eabd3a00ca0d8004492bc6d81701ac708694655331476559ef08e00151a76d4ca9b4207eef8b02a6ef5ce620b57c8380c71fbf6935255606af0910c55a41c00502, 0xa50225911cbcc368ed264bb39ac0d78e0cb7be04b41718244b1b2eb90d9704b00087374ef431d224002731aa12d0e6e9dc7bd0dd44b00011339895a1a0544304b0a16ea258007187a179aef90c00031d131070016054dd02, 0x82fbf66f8d84b4155c7c0858e2d4065c511216823e0240cc8914b283971b4ad04d236cc8268005fc9e88d8005fc9e45a80001540a7690739f6054da9ac5b7ae844e69f92264a8b52290215685753ee3f0957855e9d006506, 0x19d2f444eb017d6706400022873e846f8a053b483d815378b4430c14fb3548db13636104645c77428f88c3b410c000055d2c3ec948d80082f214d50a9082c444301b10c0000527622873ec0a9bbd784abc5ef9c1522afab0, 0x82f02c60998224134005c7b02a6f16d9655a7d189da419192d0dd9cdbbac23e0860000284711439f4237c4eda04abe9450612c9dac0a9b526a6b16ce609b659568861c032189b00c3574844b25410a36fb84d00002b16d81, 0xb2c88214dd2872c945d8bc22183d3784d00002ac0a9bbd784abc4e0abeac37ecdf71f02006089644c033088bb49673258860013b6812afa51418470964ec450839cf5277ae844e6df01361cdd3b8f7a23a25c10d84abc548, 0x5201c26328c11d5994bce010c00005001c5a2265ed81c9769330b224fe42a9e538dea71c1419840b7ac2e84fc257bd3c2900e13194604dacca5e7005d0000284711412d40a7690739ea4f16d089cc9d957d2809b96d22086, 0x322ac44cbd00a00716d81c974f0e399840b6929c544cc2c893fef52141740782610c13ecb2017506f21ce83711315931c01440f3652906139cb0408b99e6ed2c05d000006c0a934b94114ba3851622c00001bd7606f7a78, 0xcfc1bac0a90002e202ed9cd1c0a044a9a57ce58513d39a968557d4411c80447000a16006c09a981d5104729355e78e8229748a65945c2e0366084b0a2001639a4096000006c0a9b9bdaf54c50411c003095ef11600005028, 0x9367f390ddf3a5b28f04384fa4bdb73b23042880000a1577cc0283c90205b41e7e750005c44bdb033154850b032a6b3c9bb0a896218df83c0fbc4749b91bc84d49d26dc60880bb211c000055df97a016629e01560f240816, 0x98aa4000b880dc23a67a93a08a5c55df30792040b683cfcea28585db39a381401935303aa24d531a2895f39656091545a5c862780f1c3885f0b9d992fc642a40c0df190288005426ca3200000abe7a0dd408997a0054d62d, 0xd1c0a00c8ab1120154d62d5377adc44c552022ef508e02d80269e7e38a5e15f2ae53024a46cdebbe3c207579053a1abddf8498c10470000dd2f6c080598aa4000b8805023a67a93a08a5c514ce9c4abc470000156065e805, 0x82e2d40000a1120054d62d9368548a0a200002a5e801b02176ce6b00500645588900aa6b16deb11d39acb02a0e0754459c557ca410acf14feea341bf25579e4beb09acd115f2cd34b464e0b88e00002a5e801b02176ce6b0, 0x352780f1c3885cecd3e982210258a382f03600000a93531378640000140a0470a257c06455cbd00a0054d5ebb0365815070c255e045a90a910e6635e851959a67ce020eabd4bab08e8136830d84b805163c0bbdd714c98b5, 0xa25e805003604470a257c2d5c44c598ca41cb06e1914100dab0a4a06c0000a1562d40288e1440a15f5810032f662b96a919fafbde87113181e48152142c3705db39a380cd0452eac122cdea06a2c83aaf4b806e71431, 0x1169e14807009b59949a8cd7d31935abe91a06c0000a00a06c27debc249e0384bdb020a045a901120042ed9cd60a6f16a9a6d206455ce09a6a5d5828ca0537d35c8d57d52026aaf0294186c2c7b8b93729aeb0d0a7d8b84d, 0x5358b6c0a9b7cf82ece6b0c3374807010a2b2a95f5c3b8c0380000a1132f400a9ac5b6054dc9b91a2fb0d59cd601740000a002a6b16d8153792ccc0beb495294454ccc28282680097a01400a9ab02a6ef582803613c27612, 0x9360500acbdb022240c81b09b6735868e15603b16de8bef8e7069a2caf0e592affbf01d46d0d5b6076b39122e32e44a785d00002844cbd002a6b16d8153603b0d1d1d617a2ce19817cceaa5288a980380000a0ba2265e801, 0xb39ac316c3983e25b5c683ce4769800b500002a5e801b022240c81b09b673580ab01ca6b16b255fe1d46a9dace4fc9ca21d12c0000508e12c238000fbcae6897f8d51b4e044b000bd2ce98454514307c4700001553000a9a, 0x3b57497fb13dce0500000a1560640d80ea980142ee7e97a006c088909b67358015c5a0501308ebbeffd4d49b5377aefc0b5ba571d892ff62710773aadce422f2801400002a5ed81cc3692fc0ab03206c07005cfc0044484d, 0x280a4bd00360444819036136ce6b0d1c2ac07005c5aa6ef58a222816815b2ccb774d89aad1179423c95f7fe50a5485d00002b3887102a000054bd00360444819036136ce6b015603802e2d5375302ee7e028c8b3d34a, 0xcb7a8c9461212c0680a800b4969ec0a9bb4d2f64dc8d932854fd9141fa4b4f581a75023b2db121b2c51ca6020619aa8b67743afcb2baeb7b991e5265f1f595a8735fc9d9765981a00123628db011c54c4700083f0e52188e, 0xb4725644a9e11d456e91e95fe50b7d1141faea04b00087307c470a15fe5088815f2283f5f908e000bdd7d17f11c00005019156b22e801497a006c0889036136ce6b001c01716debcfcceaef815bf19842ee00751a0ce0aff, 0x6be0540000a0322ad645d00292f400d8111206c26d9cd600394d62d02a0593fdd342ac8984548cc377c2d015001ad7095a3b4f6054d8960b42d6e95c7626bfc9e3ff0f31148a05a00169ec0a9b83e285ffb139522385a800, 0xba0056a50101f130a655d2bd17a5461de5fec4e12ddf98d0f773a584871e40a80001406455ac8ba12f400d8111206c26d9cd61a380729ac5a0500ade8bef8e706c3964abfc3adf802d96c8a5b0251c686aa479679dca78dc, 0xafa9fa156743f43a800014054e2cbd00360444819036136ce6b015603802e2d5360403a5d2bd27c57fb1384b77e614cadcea32d0d445e0ea08a0630da27c368000152f400d811120640d84db39ac05580e00b8b54dac8, 0x42a28aefa7fcf59f8e0df8cc21e40d6120340000529ac5a48f2daadb02a6e44d969cc4b48a6750f242ace096ca8d2c78979b6341c3c800014a6d56d9697a041346b0b48c4ca9eaa12c00005123cb72255f010ca9c55a5079, 0xe3435659cb2cee3732b35f02a0000501538a2ac0c81b01c224028015358b6c0a9b03539ae8eb6cfc042bdd480da068005cf932854fd8fd41a1b40000a02a7165e801b022240c81b09b673580ab01c0154d62dbd61b55f075, 0x4ff81ea4322bbf9842d01a00002800a9a02b2355f5cf0378b444e0b2217dc5581901c0173f33a7e577c2e81a00002a5e801b022240c81b09b6735868e156a6b16a9b02a7140d5e8bef835a501064abfc0b65bbf045078128, 0x360071688953582c885f791b2f6c081909b673580ab01c0154ddeb0340403a5d2bd352189c25cfcfcb186e72295e2d0cc2a88a3031b41824150070000140054d01591b73e5ed811120640d84db39ac05580ec5aaf80d016, 0x619f24be47959986d264b27ebfc6a8df704798078000159ec0755200a0054d62db02a6ccc10db62592ce60bcf58e5a568e3b5bd73f5d2c3db9d860a6626a170b0140000054d581536056e780ea94a200a00e0000280adcf, 0xbf079b7abef02a000055815360054d288a980167f8bf01d5480600604d8b40a20a6756d2f3df7caec259280f01e0000500f67803c0054757d3f15fa5201f54eaa806b697caf4dd687307c54667aa229b07e1e22afbdfd66a, 0x353a8c7a1680003c00001330a30c98cc63a06800001c5b6045361650a0640000a01d548028015358b6c0a9b414ceada5f8bcf7df2bb25c16cf00adb0a702769e5a4b397f245c0892ec4f350d76e20540000a0038b59d5f7, 0x5100167f82601d548065ebb2c1c2bc22b98d57d4650899ee3d49efda4a06c0000a04d9eec0a9b002a694454c17e03aa900c00c0171680f02b77ccc10db62592ce60bce38e5a56b2d1c4aee923bc32c300ce0fc3da94956f5, 0x71fbf426a930b403c00524a4548d6e85a001496932b009a002af801a1133dc7a9355fbf694525a4cb740d800b02a6c00a9a510098075520180140781b71131645cea98ca41c786eabe3237ed04a4aac007800b02a6c00a9a, 0x75a1e40019f0eb5103a8005c67083a8000038b6c0a9b09f8683a0000140071690a3641b400001c5b6054dd9655a1bed264bb39ac30d313ba5a8d6585d00003aa900c00a0054d5815360985fcff5119ec07ac8abe06d464ea, 0xbef7a2ef87912c00000e2d02d5353fa870ba0000500f01d548028015358b6f5d810b4a4e92d2609ab7543612a50abd08ca291a175c43979a61b6ce68ed601d03ab1fbd17dcbe9a98428e03c8131247f143a7f09a002d8964, 0x16e9d95f2ef036b22fb0150e80015f0b700357c0defd5197d1c7d0da1542d6881b00002807096aa403c2e97dbd001400a9ac5b6054dca29332348559cd6004c491fc50e68496b3c83f86932074c28bad3c0680e8002a917d, 0x1456f6dc371a0640000a0e81340780eaa4030028015358b6c0a9bbd62dd3b2be0375e2bcac820b5ec4faef02aa34cc5b12c8052e959cc178640be8e2540670f01400013ecb67e13e0002680f01d54806005bd01744b074, 0x25b9ece610dc24ce95681202c1bee95e9bcfc2cfc2146d772c1b81200002aa9001c5b6054d9cf1a35372a10a675672efdb1d6020c41800002a680a48d0e803802e2dbd75e2bc9f1558416bdcc6cf6e216409f024ab45d0a2, 0x2802801534052515810241b6ce6b0c5b2354de1a01e03aa927fb7c854e65e9ab60eb0bda4b617f00c80001401400a9a0292883a04d01e03aa900cc5b6054ddeb03228aafefd71f421464c6a1542d68cc59e21c041df4, 0x944134075520196054ddeb09e13935e85c2822c37ebedfaa403829371f34f850a20017af092780de00005005002a680a4a2b0204836d9cd612343a00ec5aa6f0d019674a36efdb12c971cba06f0320027fa15baa451f906f, 0xe803aa95ebb2c0ab0967b7e574c8a36f3982d40000a00a0054d0149456040906db39ac24687409a03c075520198b54ddebbbf6c4b217413f84abc08b0df57d48070055bf438b8f4d7c2b5f4d35262ac0000153405246805, 0x3228b4748d9335480603bbd4ec73deedb7b5ec6ca9416a0000c8a200a0054d0149441d02680eaa4032f5d8116ae226286fcfca433dd0baf6e3ebcefdabe1340000a00a0054d0149456040906db39ac31680f0322ac490a2, 0xdb67358019a9a20c098ab01e00005005002a680a4a2b0204836d9cd601d00780eaa58b6f58191441340b27fb7c7305ae120df9ec155d36de0640000a00a0054d0149456040906db39ac31684d4fe8542500e39803edf016, 0x26c26da9cfca954af589f1155e03782a7f0dced60bcd39afc958140000384b5b1002662ef9cf01f52aa68d1ca954802deb13e22abc06f70e1c05e69c00e4ac098007339ec09000014038028015358b6c080f0e805251012, 0x2a00005017b685918481400001407812a9403aa9001c5b6054d9cf1a353409e9e0e7c580f8130000280755201801407d4aa9a049779cf1a395000e2d026c26da814d0d95ed61ed0260000500e1a20071680fa9553402812, 0x2b77ccc5b12c825ace6710e2d2b4b2e2c2dac307e1e945c300b9f125582c0a800bbe03aa90132c9ae84b00501e04aa54c2035b580b80001403ea50130038b407014cb754806005024bbec0a9b674055055e82fb6d20fe1a, 0x4c0280f02552807552002a6b16d815360540b5be0ba8200bdb4d6786ae981500002807d4a01c056df0130038b53f805025549a5322ba57a712db50f405c0000a02601407812a9403aa900c002a6b16d81536bbc0a65b, 0x67813c2606f3601a00d00001404c0280f0255280755201800716db4bf02480ba6a0baa1d77914cae7b40c80002a04c0280f025528075520180054d581ba62d02784e178f3837d5f98523515ebf0e0a32a434910b318fc817, 0x38b44901703e9fc2eb224d56b00b8000140071680fa942480b81902a04c0281201d5480629ab02a6d7781a13e9a837dac054da1f93695d980cd85bb0d0c040f80001403aa900c00a03c092ef02a04c00e2dbd05f72bc1f, 0xaa40300280f02407d77817b6a0640a813a9400716debb030700d625c2c27db460f5d55e037eb7c113083802a51885d2c4d9801120c181a0000380bdb503204c0280f0255280b60a8398940f8000140640980fa9403aa9005, 0xa9403aa900c0038b6f581902f6d40faef03596c1f84db59896034cab2c0a834612a201333e52bc7804c0000a01f5280d65b03e0380bdb503205402812aa400716debd0cda04fd780de0a9b9bf2143a706292b09a0000500e, 0x1136c40780000a0054d581536a227e00e00002800a9ac5b6054ddeb00a03aa900c01f5280901502777edf5b12c825977b6813f84abc06f9841c01528c7e531a69a93d7c9ac95c8dd387e5b9885cb60140001502601407812, 0x7e4da815612adb8af581af34a3470001500002800e2d6d0662ce5df5356054d8059132542bc08d606bc68e5b3638c8756aec6d802f9eca026000050015356054d8059132542bd529c6282e7dd1d6c3e20757b16e04409000, 0x2600005001c5ada0cc59cd1d77d4d58153601644c950ae3472d8e836380f078ea7a78140ba3bd560665501a000b9507819000d32140424774540b8000156054d805913c5aefe86002662ce68e5352542be2dbd6ea33d6ca, 0x2800998b3804aefa9ab02a6c02c8992a15f16debd0c04d3a05160bac315d6dc5d5e1c3e9c257b9f4960fc2c0480000a02600716b68331672efd8153601644a9abd7a1b8b69c02b8d935e33c178480d1af6e7ac015493, 0xd065088a15f8f39436ab8cdcf83c0f8000140071680f5356054d998b38048b24bdd605d0029af1a396ee9e8ebbf2264a8570200a2613a85fea30ef11428457e3ca588250f4318eaa896840d000b036080a800bd05f60f813, 0x3ebfc36cd29aea5d4657fb0ab5ec3f1cb016180a800014004cc5815360164487098d0e54670a3267c8894121229f02a84d0da0004435609a00005001c5a016c0a9b331670078122c92f7581afcb63454d174d1d77e4ac89, 0x2a00005001c5a016c0a9b3316725eeb035f96c6880f5345d3475df9132542b81083eaf81d88e03400005015bd75e2c1d7ac240071680f5356054d998b38048b24bdd605d0029af1a396ee9c8992a15c0d2be1175f2c2290, 0x18207c0000fbbe4322591403400005001c5a016c0a9b331670078122c92f7581afcb63454d174cc37e2efc8992a15c0981574d8c09e01ab8eea2f71148088eedd90c285be9971a571810f07dc5d938fe540e7550d7e59145, 0x57c6605083c98ca338519399ec7557891153352110c10da0000516497b606f5a9b00b2271984705022d480015352542babeaf04ad35e2d331673581afcb634407974bf174ae381a0793194670a32733d8eaaf1222a66a422, 0x2b8d93592b03e5f54399e7a606b7e21f02a0000516497b606f5a9b00b2271984705022d480015352542babeaf184895a6bc5a662ce6b035f96c6880f2e977c0f86d762f4c8a60f10ce300f800002a6ac0a9b00b2264a857, 0x2a000055d0b9f746ec01057c0480000a01e004cc59c5356054d8059132542be2d0245925eeb035e3440ace314173ee8eb681c042bd81102200005001c5a016c0a9b331670078122c92f7581afcb63454d174bf177e4ac89, 0x5200680000a002a6ac0a9b00b2264a85702353716a7f21a03ccc59c97bac0ba01235ec8afc016bbe7ee544aa1ceaa2590157a90109891cca780dcc22902a00005001c5aa6ac0a9b2e8c8afc00592b2251ddbb218508a2b5f, 0xda18df984d6504680a8005cc1f036800002a6ac0a9b00b2264a857bd6af845a904b52031a24f08e000050150220054d58153601644c950af53716a7f21a03ccc59c97bac0ba0120ba05b475dfbd6bfde80280775e04586d, 0x241740a81f022000050150220054d58153601644c950af53716a7f21a03ccc59c97bac0ba0120bac8afc016d1d77ef5dd3034440a115f65cf538c479d9210ad0e0fc65456f71e8a88e3240aad53f5e023cc29e8a30ef258, 0x1a2038088925345d244deb02ac8943df8bcd7d78c26bc661405083caf0dbc0402a03400005001c5a016c0a9b35e344070111249fc8a638c020540000a01e004cc59c5356054d8059132542be2d0235353f90d6452f758174, 0x6449fc07011513021b6d6db6a15c0900c1467571b68bc0bb3023800aa40480900001401400e2db02a6f586d2b386c725e61b4807c0000a002a6ac0a9b00b2264a857c5a5d0d78d10355480901a00002800e2d00b6054d9af, 0xde47c28000b02a6c02c890037ad56870af131a6128c09a0000501a01c046c0a9b00b22400e2dbd607e5ee2bb695b7173225135e0384c608f949464c208e000055815360164a801c5a0680fcbdb686c54d489c574ee58819, 0x23f69023800014038088015356054d8059132542be2d03411ea68b70c6ce944de8b680400d000002a6ac0a9b00b2264a85708e2dc0d62d09b5b715eb0b3992ed205074c18c8fcf69e61483180071132a6306e0c6002f5e12, 0xae73c68d4d16f96b2a675c4b6d42384d80d5b66162b519ac26359c07992e0dda4c661403180001422407011b5996adae25aa5534e78d1ceb95000a9ab02a6c02c8992a15c5b80c1478b6f5b3a3fc67b1b6333da88f0964b, 0x55f496935285ba1d00000a0c606844d5201c0054d58153601644c950ae136b6e2b0e607f2d851094056fb7189843201e28c9a61340062935e4c8ee651b3f69069e4bb381cc0001a11354ad600e0220054d58153601644c95, 0xc5a1344904a02b7cb8c0150000280d863034226d600e02200716e25b696d5055b702c13400063034226a900c002a6ac0a9b00b2264a857bd61353a0740375e1645f655b24c2501f03600000a9ab02a6c02c8992a15c2d293, 0x3400005001c5aa6ac0a9b00b2264a85760a1440fcbdc5670c9956d3e40680000a01c04400a9ab02a6c02c8992a15f1681a1135483181b02a1440a1c3264174f99796760540000a03618c0d089aa403808d8153601644801, 0x3876d32d8eabe56c20ff184d64af0d9143cc1d8080000140054d58153601644c950ae0555f00e0238b468d4d08e6bd9d289bd16d00801b00002800a9ab02a6c02c8992a15c0aabe01c04716b0503553423b3a5137a2da010, 0x2aaf808028c5b79cd8e323e67c8754930e60480000a02a038088015356054d8059132542be2d03406c09010bd17a59d01f36b2f59ddb43e66c4080000140054d58153601644c950ae0680d81202aaf807011c5ad28085f8, 0x9274ee532bc0374b18c66003e002c686c036000050015356054d8059132542b81557c0401400e0238b4d8e322f3944755a435e1cf15c08adb4ecba82a962c88fde3fb59896083f933c0680000a002a6ac0a9b00b2264a857, 0x201bef504d0000280d581002a694d8059132542b81557c040145b403f986d264bb398b4d78eab42c14070111257e2a900c1477ad5682ac24fe4d285d027cc82380001400716805b02a6cd781002a03a4ac895358ae0453d, 0x83edbc1e02a0535b66162b5183226981200002800e2d5356054d8059132542b81557c0401401ab68c140701112404af581fcc368ed264bb3811c269a5c242d01dc1f03e00005001c5aa6ac0a9b00b2264a85760a03808892, 0x247ee541d802aaf5542be0200a0e78d101d5372a62d35f5b715eb0da5671a864bb48141d306ba2214a79d0e23e1aa6501a00002800a9ab02a6c02c8992a15c0aabe0200a2a900e0238b40901abf16d04930503e9aee9813, 0xda4a628eb5003607c0000a002a6ac0a9b00b2264a85702aaf80802802473c6880ea9b953169afbd67ee542a83b006956a9f0e15e258cc2da4a31a84d39b206d49ab5530a428ed065920680000a002a6ac0a9b00b2264a857, 0x23f34e7983c837895d6910284dcd91baf1aa0c0c3b7708e0000501a002a6ac0a9b00b2264a85702aaf80802802473c6880ea9b953169afaa4032f5aad53e1c2bc55f984a3269a9356a16a6a6fd71f429624a8962b30ec2c9, 0x74db2c238297f2dced60d5ceec8dd786630f3cdbb91fcd53d0008000156054d805912007168121a26bc0d29a03f24f5859c38f51325da40a1b2c0804f74d2542b81557c0a2da9cf01d5372a552cea03051d779853286428c, 0x52f5f976ce0a4d57087b4e8541ac2351f0200000280e01803000005aa403800001b4e0140000ab02a6c00e2d53401644c950ae0380881557c0401455201828c091cf1a3536bb9afca96d40d01f927ac2ce64b38f692a2050, 0x98c046c8e3b120fc95fe862fb03a40dac87e8f00880001c01548ed21a273f3aeb05216726cd0b38ec7aa26cb7e4dcd3b0a10af0fc0880000a0040600ab372724406e92819aa554d1a36d6da4d3710a47852bf9a4e3eab890, 0x140700a12d95d9e0120000040280e1a273ea554dceb66e4e48805213a4a5b5b68046950b9d10faa1be164ed83f8b3f222225ad61a30220000080e00a344e7d4aa9b9d6cdc9c9100a43704e92819adadb4020a6269291, 0x4db6b2d8bf802a0000700100a344e7e75b3413814bf26e62861fc9991a7ec96a6db596c5fc0110000040600e00a344e7d4a929222cdd4d0cc138370299399d408c92020a62692919b0b4685d57024fc9b9a761430de1f810, 0x7ed334df03b30e8c43901f0015127b89537c07c0000101c73e4c81a114afe50a9b91e15c18cab504b6a8ba1d892fdb1e01a000014009cf25b9ed36ca1b596c54de7891e5982b81a000038008051a273f3abf26e64b450c3f, 0xb43513695b491e07e558210516464b067076d3ce55a32e607c00005003b485f8d139f6d2524ab572084144f7ad118e89d7e5019561a821000014075b5b68a096d5c483b45d1d828000016d0d441a273edadb443e07f1faa0, 0xd254a86a5a1a8807c9682105142a8583102a0003dad106200148f0a050000028c970cd888082100003802db50202dc08815034344e7e75b682e6950d4b435110e43f07822b1100f79e07ec915251ca466c01f0000140080a, 0x53723ee0e3625733a4680823e2e41e5a40f2eb725dacb38fe35849fa729980d247bd871970c35034000072217e3110c501a000004080b702a13f0a59157ea6e675c102a0000280e0202dc088d139f9d6dadb402a4400d0b9, 0xa1a6e80a80000a038689cfcea2dedadb4837a4a9537322011b040d407726646d913f6a6c2300001c016da5b5d25686d854403e32410b8631f02c960460000a28550b06207c0000e00a004060d139f9d45bdb5b6813f0a591, 0x1732571b5a433d4af25bf067967301043d610d80a80001c0140517db696d7430968370fee048d3f9684e39a8353672490d30340000501016e0440a81a08c2e64cc8d3f6a6ec9597b232866191f51c966d1c1507623f681fc, 0x1c016da5b5d24344e7c1be3f71ef439eb78e150b5a1a1542ea203108e0000084f09d6454d8d2b8323f07808256f841e046000014070010140405b8d139f6d6da67502a25b435ac03413c27614b22a6ee0c8f99d2355f91f, 0x837c7ef75ac7a1ac8a016d65dac02125608e0000280ed1d6d6da03b477647580d2a5583ef73eb83a4c42800001c016da5b5173a4b470d139f31c668470780ec26d91053ac1cf46a430e16694d356811c0003c07602026800, 0xb3847f475a420011823a9bb220ec290b9b808540800000a03ac90d139f6d6da692837c7ee3dfd0a0148006311ec140000050180380501016e0540b157b39536a60269fe47ed210008da38030bfb6b6d24aa8817211cfd850, 0x967e801e290220000080e1a273c0856ac5724524d6d09d2245fd4dcea11808bf24ec0400000100a03a48c8bad58aeb6c8957e056dadb412da18bed19b5985b52846001646ca815000028080b702a05aa695704c2fe7fd4c, 0x20014a25dc0220f4023000020046a6d4a17f53244d3aadb8ac0880000a038008101a273edadb4cea04524db2c534ab440b902200007675022119b9811000038028012fa11a1fdb2c5200c2300001c01400db5b682874943f, 0xc536e2c8846ceb4aae005dd0cafc8fcc3b46a392c83b82aeb447e680220025005d57c1740058194211ef185d0016cb15591b2b4e647aa696b2e15b0470000140729bb2366eb51cfb6a05aa695704c2fea659c23fa3ad203b, 0x299e3f008780a1b06c00000427d915377070a4ce57e18c00001923222c8a7457c045484da9ad7d0230000032215f2749af36efa0110000040801109e13ac8c91b640400000501c040689cfb6b6d008d6a53764acdd97, 0x4809000001939913148740000140080a0216d02784eb2322248a9bb65706478082560f0230633621b31901627cf8437800002014055c1b6b6d24a9b1c6d8c8bce51da5512d249f57d33a46975172434e652b0d86f8c386c, 0x216d6da49c913256b6e2b0e86c76949f57c1ecf9857a542e43d80001401400c9c9135b715810b681d0d8ed293eaf837cce91a1ec3d80000a028070b9b6b6d0d8824c659464fd2ab485d4869cc77e1ec006dcb68350d8d9f, 0xa24ae04480057eae67bd135b62240029e54d44844000aeb4c69c8860000040600abd12ae572da104d32f7515aaf46a8421058169285d0a0f8b141888398b5131d5a10f8000412da2e220c001622c16bc3e00000a0040506f, 0xd24434e6322e3fbb5df97d03f55c64937476f05b1203cb70a045800863072e3de802cfcb3f4c1112000008050141ec37810b6b6d29527191123c3e0899190d01e12de3e7303e0000034e5542a010c22044cc59f0a416dcc4, 0xa5571ef408e4ed9ec96ccd21a7311288e00002a0e43402c7160587101e238000050022e43d86f0216d6da07c4ed0c4449f11a9222d587c0000145c87b0de042dadb4a961f06a5a1a882244592d0f80000500c00a03ada5b5, 0x42c195f16c280b61e607e11600002db5b6822e18c1c1137a00b3a8cfd02c4710d112002d511711c0013b67b25b52e5088bd61512ce1c71160000287b0de042dadb41721f0470d4b42226a227625b52c4587c0000140500e, 0x216d6da6ba84dbe01db8bb23311480910000280080c00b6d1915fcb4967469d9c38e73086db5ba571ef43f943807df5026aae3249bdee1170a37c24f6e8ed11f08b0000300280a01d6d1a632226e326ab90d02d96cfe386, 0xf822eda322bf9692ce8d3b3871f041cc21a2250e01f04d55c6493712205b2d9fc07ec184f8a1140154406d00aa002623670cf85a4b0a000001407001192085c31102d8fe61c3ea0aa1515f4ef590a466b89f000014070c9, 0x1c042da3220de1ec3e089da56d7040d3bf9672d259d31a22c2aa872fa05a1381aadbb2ec8e1613eafe62a909a2ccd2f2455161540000eb22a1efb82698996d483639a4a614bce034c37c2309f0000300280a01c0403787b, 0xbf82880060f74b85b405910ce2800000157f8eb07e16b238764eca1d9aaf84f8000020403787b0f822769055b4383ea2616b2227d0e61d93b28766abe0aa0000280eb43512dadb4bd0a1cbeecb02d09c0d69813e00005005, 0x38f820459fc02ca1c4881f0aa00006005014038008100de1ec3e089b6b6d02a8ff13ebbf3f012caf7a04b6862fa04c0d5ac141820515fcdeb690f6bfab3a8741818dd93b2255ca3540ade540550018945ce1e13b85ad2002, 0xc9b7b848a13b62244003223624b77e09100002800dc6b88af9a64880cc22c0000191b265f508995728d503a0925ac4448000032661bada91f2b82b8890000140500e0f81ec378101121553b67b25b28486eb0c2d67307aea, 0xb681f02a8894ed97a5408b92928c48abe7417a04b48c34084c4f85500002aa548ca992619e06913e0000080a00a1ec44e5e95000c37810b6b6d24a4ab9476ad5f63f74185a467225d41b834a1c91e119a602653d8080cd15, 0xf722d5fe2f04da6b4da490df6d6da04bd251e8bec0c0b36f83e6da9898e82f2d14af3606619361e16400620b2daa245e67db56a43e00000a00437db5b68156d9629b7000c5cd2ae3f71c1e46a0aa000008050141ec085b5, 0x91724524d6dd34aff4f86ed378bc2c87117385a49e0f54b8231d4ba950c895ca9db5929256ea55b6b0c1dcd8988b39632cda221540000e00a02a45abf04d1e8bec0c01e4343892d0e20000080e00a0282ae2badb24437492, 0xa166e818d441220000280101c1554dd91b3764ab506f0216d6da03c077a39eed9c258457258fed06ea30000d2a41c5474c30f6002c9593b2f5beb8859d37361488710015a9475720b20000280a0021bc085b5b681ec2ae2b, 0xa0a3a6929540427c710ceb394969e0e35314e21a12c1400031889f13e000113a413e0000280a01c156cbd9bb24a6c37810b6b6d05cdc0645a183d891986afc968ffc7476a50ecac00af83d800ad4a392cc8382bb40c250d, 0x57f304e2d9c0f6174d965ba559d43d80006d1403d80000a1554dd91b375a837810b6b6d03d8a00780ef045fd1441c69546ab8e04000592ad530e65a8e2a42880000e014016da5b5d2565ec956a837c7ee3dfd3998e8474c3]
private def sub_c_0_9 : List Nat := [0xb114cc5807b00003ae0091d0c1bc00525530ad16e4a0a4eacc2a80000a03ada5b50de156b529bb2566ecb810c536e03df1fb80177432bf12330c0800000a0382ad6a0216e314a9bb2365ecd86fb6b6d01e03b1452330468e, 0x14cac51d60de0000700aad564a61a8e9a4a56cba9b0dfa4b8fc1bb596e2fea02b8e27c3dcfc6d01429ba574a528070298a4a140006085694943d8a088e63451d9d8f36900b0a72ea0ac3d800a689b051800c6317850000, 0x1bf21c4c800b545343d80000b5a94dd9751d3494a85546e1ec51a7e1321bd0c9201531a5d9891bee1bc0058f4502a40000546f6484ca6f13e37c4c80000b6491b8991408ce1745c47c26400588a642644c80088f0843787b, 0xa03800d6ac1364a61a8e9a4a566e05053765c2aa379ae288379101327dd08bb90f62ac960b06b237c37800b742c058000a82f905800000b5a947431cf296686c834642ac00001ad5826c92959b9085d987b030ee5ac8b7, 0x16b528e9a4a56cbd92b8096641a334650be869f7cf2ee49609900003afbeed1221ec00592ad530d474d252b370285df0df7983da020de00000805c1177ee95c7bd027dbe1c7a886345007b46f4943d8005f42c43d800, 0x3120ed83594f637e6d8990014c8f106f0000140756a53765ec94c351d3494acdc0ab35c285df46e1bf195b0bfb76c3d89913e7de10bb303014000005bbf5aafe87bb60a3a1892c77227de0be340e8ca8689f0002709c89f, 0x1616908f8b100176e0fd456e0fbc43de3ccefeeaa0b000196b373fd156002b5609b2530de80164893f15f0a790fb786f8a0001085d9818030000243d113e00002801ad4a6ecba8e9a4a56c94dc0ab35d1bc2185eecd1993b, 0x3802964ad472c582f402d109e85c0160000050544f64bc5a8ba00163aa0b3616a000029dd40f4345880001c4b08a8ab04d3f15f1531616908f8ab000006b560913e0605012c11c2ae7e0b157c2800000e11c09a7e175, 0x124280000050156b2dc1cc6003444c80000b65ec929bad530c5128e9a535d4acdc0aa140379cb2c979ccb87b132282d80181562c05babe4e907e7e2440a000002d6a51c2c6f39643962ea1d0a387073d7a65a1dc2c2a60b0, 0xa1bc3780000b64acbd93adf5c42ccd052a282ef96412c2af8fb1f160280002fc4ba2c0002e332a2ac0000eb2565ec9d6fae21666829557e0994dd6a1dc28250de352dbb6943b1488a2dd9933140000050264ecafa0fe2a, 0x63e2c05000000b79c628000215a84cd9ab2565ec9d6fb36a6ec884f0a15c42ccd052b3795fc960ce098501f64234a0378c5c52174a343148828d458a00002e85f10e18b70c62800b2082c62800014d305f000014c885d000, 0x1639a30aa000a6ec884fb2f66acdd92ad4040282bf04c280968ff229c869b8c81543605000000b1006c00001c2a85500001460464000b2565ec9d6f02166ecd29bb2213c285710b33414ad6a132282f40c5bcd77c55f1f, 0x16df0f0000006478e30001c42784e1b8020040000037046e00001c2845000001c5f440800ad4a6ec9593b3766acbd91ade2801e03b1441c70468e57f5c6505a1b381674dabe3653566c081370b4055071000028550aa, 0x21843849111c07730969120000299e111000028490920000157a10e000014b210c000032ab90a000416504b856c4200000196a414000a0a9a3c07f8f113392cd90f61f0f0c7d00001d6f47c00001d76c7b00001c006e50f1, 0x428900a010224b2d922bbe4a1c32e11d6ebf3b92f000014c7928000014ed9220000391d920001312662909a4a5d5a4e0234000130810e2042c8c9609e0ec33a9eb4782252651b3b83e60aa62118a40fb178de42add8c2, 0xcc36866081f214480979381903443927625a4e44cdfec4c1c80000a3f84e40004f7e41c89a8720004801de0898213c1303c140206ef80f267b68969350e44e000608c1e1ca2486753c3098b8720000390e93500001790133, 0xe568f0468e91994730da1b38af897aa60fea42781389ee08199cde55d34d63cae740a809e4e25a6080000019464f00006753d1bc9c0009a535d5a4d30fe6e1680aa0fe00000d3925e002d90261021c40804f07768f0459d, 0xcb0434896601e2dbf259c727b692a2372ca271084290cc33109c03ba2bb043b9200400000722127a000072402240000290d21a0000084708e000393889a6a61574de0fe0026348c7101c8000711c75b41e0102256c88d03b, 0x1e03fdb7899040000500817e44b44c9336de1fc0002002b6c81484e0782804081098a1c9484c4077a3ace1b2cfdae4968d1132435b78770000981e0a01021c4080e31f40826287257d8526767e25a2643f84725e0ad540d1, 0x523e83f9cf228265b790db658a49982000001724933000280408f01fedbc4c8fa000006440770000f0500810200815fe7b0e4af8e2863cfc3c07f8fa1320a5b78200000f0500810200981004e0520543b91a0778226087f, 0x218434a3632ca3822d203bc97646ce14729a5488d0e94a5800270dc09a1340059198a1c9482be989339290dccfc5480000a6d0534004fc57c5d67f947000028d8946000028d79380000064e07f000280408100415283b84e, 0x2a45d4a90000e9947309462c60024ac890feaf82b8741020edd35a3c114544ee512404b08a9467e456b30a1f10c5daff162000016eb15a0003441e4fc22980096252b613330403b2ac000100100e21d09c0d10fe0f04080f, 0x28d2585e9b2218316fa886000080080710e84e068c959121fc1e0a0102134a90996de3d87c0291e392ed23c32c6afac88860ae0edd3608a2a87eff1202ec134000200201c43a1381a21fc1e008102558b15912c7690a9db0, 0x527c5f943139e558000019225480012d1fe451f90860000052484d0000f0040710200803f87427034426886b2258ed264b2a4558800200002804089921adbc788292a40000b0742703443f83b74d68f0468eca258f07d9c, 0xadb2255f82610c1d43e1cf1a3535b9808000435b7dac2b42e83e00004054a45871c575b644abf02a09b4d69b0792482680814020425dc981803c860f00f8026621565a33415898563e2b8b14e0a501d43a80000a650b1000, 0x46e5cc002d19e09f4b4c3b8408d4b48002ca8fb61bf3df05a40000eba65a00000e50e5940012d2294de0f8ae0015346882b0782183a8960000144b0750000298483c00012ee4c7a040000388101022801e0080418ae4584d, 0x2edb0c0e00000a774bb00056261545b1f03807000005c1c5d000005bf65cc0001009a54827071c575b644c8b57e0980406e92405410096d35a6eef89215c5943e5d22d09d8b4cd05626154597347216a942cb4225a400005, 0x5de134000080e204315c8b2a4136b684e0dd226492bf04c054100960381d486886038000b481009a54827071c575b644c8b57e0980406e92405410096d35a6c490ae2ca5ccba4c183f09b0415a608636ce81c9a0b44aebc9, 0x25a3ff3f5e8020070044810ea5e0e2df61c75b43954b04d52826cc51919cb040a6c3cba900d91b64a40094d19ac1a599a45cf26ef02cde516150970562989f8bd05600163aa0b382f40008a65b1905e00000ecae5a40000c, 0x9039f826de80ea5a4bc026a96716fb0e30adbd4ed538c3d8229e0a6b380f1bf5b2c536e2c89250d326100dc67563ca89e7c184794a64a52382207a06b672e6c89856001256524ae5743ca89d125be53000001cbc1a400071, 0x1aa5300000edda44c005b2c5224023847000266ef90c21bc7ed96290ba4cc79000038020080ff0acaff1d0f204d306e38f415d96cbc0d80ac000071101e80007f92d57f8e8134c110dc84640751e40007f92d03802038810, 0x9e096c9c98136461800001928604000017045fc0000e28050000026124594856f8b98531853710608b8bd3f30ae9692dcf02f600000cab2f40003881c08e042c8e1d12125833a9e62f290a60d654c4297510803e3580000e, 0x12507cb2bb14ec3e0898d630c61d4825aa1bc2a0ad0a3740c6a20310014227850b5a061c0001004c1c40e0471245944c8f6010ec47c0d62263d0856f82f7730a014c1c6c29b886e0cd8091711a2feed5f986738e10d2d4f6, 0x2d9faf4679a18a4168d0a7104ccc498b24b261601330015d69cab896b2e15b18b00038e4906e31200018cc50200702b0990101c4130f208e3d8494812caec53b0f830e359481860000400e05613202038abf04c3c87b047, 0x1d7b79b11371d60000293726e0000b290101644c3629312806a22eab3a71ed1d9c14c3b4c598e2023b40000a60c6380000a61e62c00016cf624815d4b38b9cafb6081c629900aea30c00018cc503802038810a1061b3dc81, 0x614dc4719899893c0338300dce227b97a9b0b100c00026642818cc50ac070040710219ee40816cfd7a2fb8752d23b475e5ba96717395f6c1038c5356dc3cba900d919a2ac199a459bc92c0c28b0de97a18818000429bf14c, 0xe4371cf9a74b7819c0001c0100400c1cf1a22fea68311903603a8f40acdcc4b67b1ad6c80c00001da0c2b00001d9d418800038020388100ac26418cc52664280c0261e411c7b092902595d8dcc4ec3d07c1131ac530bda90, 0x47c618000368b44cc000100e20703a13804d96c68c950116f0fdcf774cb6ec8cf82c646ad22ac1bf92c768f2000005be0ed0004e32d8d191371c6284a28c537191f3b783ac0065b1a32243fddf01e4308694627c53613632, 0xf8ec4898d62c65eed198752096a86f0a907055b60f2000040388080300703a0260fe9d0759380cf96c68c959123cb195b028c4b0ad1730f8ec4898d6284618b1a1474d80a8a9941e4000076db328002621334b48d223420, 0x150e3099d0000040719a334001ac89f1426680000542c6640010ac11255b8e3c89d734ca1fb37f0b663d4447cb10c699533000318c6032a00002a32328000080710100600e07404c1fd3a0eb27019f2d8d19123c88a099, 0xcf96c6887f4e83ac790f4052ec48a12cb614e04ed3cb483b46b19830ea4262f0a2eb42b8e19d9ee358004953f6b126d99d0016c3040f42703448514c26a660ccdac2b4668a31942f30b4ced44412634ca9980016e8ce99d, 0xcb65947ec9591267888914bee7ecd440e9ee256c8adb06146a7c17f2ea468a649f5583aefe0f2000005ac8eb00003809813000060080710381d09c026cb6344040d683eff4b45c72281f06b0000e20200c01c0e80409c026, 0xcb94589294c2c65fed264b1e4000053291ac0032d8a79f819c000180201c40e0742703464ac890fe0201365b0ce358b281333c3f48a12c4e8446d80f299b6f1d36cb04f01c1380013b6929c53cb601c40e07404c0409c0d1, 0x92b2272d8679f983c43da32c764698ba694a39435b180d60003a1381a32564487f4e89485e89921b83c7b0677625087c0f2331730a637133a0024ad1521570d6dd08a347ed60cc73300003a1381a243644e021aced735030, 0x3813ec8db20ee37004010c6c4e0688462c7850cc4ceb4867435e4bb383a307e1e7c23a48a947c0b6f3018fd26b819fb008000070040710200603a1381a209cce86b90307c09968b8e3143e44528c23b190180001d09c0d1, 0x9e18ef4071c166d0cf9a10e20000533a34200002db133e00002f170e200000ec70c60000534a09e00002f0304e00002db503800002db403000266cce57e0400007103013c270dc0ee020318b708c020000180e21387192b, 0xb22370042bf45752245cc5b64a4268cda52f7d2712afa00574d29a73586d4db9ac001645485b209e6dcf01b7001689e29b70000281d1b50000387d9ac0000140528d34e002e904ac32694002761b80600e02783985825e1e, 0x6246e8000dc359310dbe2b9175b74d69b5a334158ab29c46dc001ac9880995f276b22370045b252069662cd29b613cdae3a52f7d0ad10c78459670d081f0685579b72145302d55cb99980d6b8136e0000638f36e0015f276, 0x25b3f91024d75c70400559a20700000013006000048cbb528d32a2a548600c000000b8a0dd000c109d86e0083746940a0a009e3fcda1bbe30569d8d44e1e3d0c6df43c2c128442d3286d0000054106ec000050280500000a, 0x57d4fce25b12c87074969cb824ae66c8fd3a7100053f57d51ea91c4b4a702a85c1cfb334761c40014fd5f547aa470ae0ccdc5c3b247dd6d3a704e2000a8f548e05d6383a48e1000d0d094e087a8383ff2cb0c382002a0274, 0x4549c23c1d1001b3c8ab251f6a3425c10862590e8800913256bad9153cab765ca5adaa9ab64b456d2df14b4a674590e8000aa575aedd586a24ac951dfb5f690a5493c48784e700038551ea962e1d9758e0e9d396002a3d52, 0x55aaeec8d12096a0e3f0425da2200048992aa8154088b236cae404bad91ea9daa7a2622000667aa9512d19244d207a44c95540af9705523a00eab653badb3e2532ad576af153d78aed2b65a2a5a24a0cdf1ca1040c04a9d1, 0x54f2dd491d2a3555d6250a3a4002d9578aed2b425dc83a34454e0829b2bb42f47e6a2984f0c1b3a400141c7e084bb4e880057cb800f48992aa8156269933b72a91d110ef6a481c31112d29caa5c53726b653badb3e28d513, 0x694592eb33c7f40c0310005321882f1d56a24ecf0bad0c4002c754166a7540001e57c22246edc98eb8244c9510e70ce9575b22a7956ca5adaa9ab6539c52748006dc387549ed553aab2264adb2ad94eeb6c9794cab55dabc, 0x3c188f8c8ddb95484696761898043d545f6188002be5c007a44c9511123663edcaa474892667b47552d4d444c183ce80fc33db2cbed4e074c96bc59cad8456bb1a6a775b64bca695aaf153cb75248ea69cd9568aba92062, 0x5c12264ae67aa221ecf674b3e5546a1af6f78a6d8d6ca775b64b94922ed60aa80057c7c646c8992a220aad39a634f6d91550001392fb57bc2554001f191bb702748935e4cada0b9ca27caf0da499d694aab221100015f2e0, 0xb529decf9dcb3d6bc8a9d0a746c6da164bacdbcaa80057c7c663c8d0dd2264ad6ca7b4eeb6c9794cab55dabcb235e25bd765252b6698663d4ab94cb299c2418e52da588b0688d005a87400001e57c7c646edcaa459c46862, 0x37ccf0d88002aa1880f495912af82bd3a0d41a80006e09c07b6e4900d429cd7db41a82e61906a00007a44c95b3f83cee13236221eda5a3cc364698a9e969294350e56301a800062052af97001e3e32376e55211a59caad54, 0xad95f057aa96a4e859f98f679495af9a7365572999c274a88ada66f468e55a4c9b9d8a9b293a4002a21be584b50e550058274800544540a96891ca37c7400049591215f6e2e00486bc43e67b4755328b37a886c688964, 0x92b2255f057db954aa9d555c01882706e2ab2403556ca7b4eeb6d3996925e534ad55a06d5b2bb0cd644d8dc909674b33d5110e544e8d1aaaea8263a925894283100094d25e88adaa3544976e4e8fc4c4b89172a2b8595951, 0xb3d67ca8cf754133556d6dad94e8d7db41a82e444432110002a8d9eb3e1b827495912af82bedc5b6a7a66aa03e34683553a35f6d06a0b986454400495912a7ac8adbaa367acfe6757c15e9ed391a86bee484b3a21a80001e, 0xd41a800495912af82bedcb5367cee132a755b29ed6da72ab51223ab2333425a693e31060ddd62a20024ac8957c15f6e088aa96a6a259f3b84ca9d56ca775b656aad0cd335504f73946f8440000dc13a4ac8957c15f6e551, 0x2630c594e75228220001af048090000579629d31fadab897143500003cb815f0629fd5ef2d86aaeb5db095790c40024ac8957c15f6e552110f68a886aa7470c991f12ce5e53006a000afa44c95ad94eeb6aad99aa827bd1a, 0x2aa91241124000284bebda6f66bccd8a100154ada0d4b3f67ad7d51aa85453a12c2aa6bded41b3e259d301b10001b8334cc98caed491d098e6bc0026b256139339550005ca8d0885c27a48ac31256139929510010cf1ea61, 0xa7729a4bcfc24796c922ac4d27c552ccc836aef2a5d6a5c8ab4bc442480013801e9135b2b6aad92b4ee53497a7b3f091e5b93f33663abb5253ba6327d588a715251aa594474ba835847463ed0b9a249127ab35a89b89624b, 0x15487e19e2cec948a6542e42204a9d412a0024bd52aa866ea894935e678d416782099d30917863950a4800aa9546cf59f38f670cdc0b6189ac6f4c798ca48d780009c1b8d7c3933659e059550009c00f489ad95b556c95, 0xca82840055261823450e542c845205b2525645c003da8365c84415125746ad7b255c245c5080003d2564486293f3f32d9232052ec39d6ca774f65a49794d2b6b6aad0d4092e4d910966c6a90a1248554a48954c07c6ec095, 0x5622a54c03ba12e1a929822b263d2245c7f28581d80003d2564486293f3f32d9232052eea9073ad94f69dd6d96925e534ad55b64435024b9212cd88954e82842706e872234b39ea6f6220b20620015488b8fc2cec9450914, 0x6f62570b6f5c3c22000629816deeda6b0172c8ace5a52eefe44a8002c96c4c9b2270d04b7a8c1c3d368600880001ba464c665f5b1489f1052afd16cfdaf7332cfe5b2475e556d95b535da6dce79a599e5da925a03bc46967, 0x1100015f0624ec0782706e0532321ccc68e27c597d6cc52a441dcc555b64671d78998234b3d76a8b2ec440a8cce29b0f11512a592d8b22076003149cc816dbc4a8950018a6da6b0172c8ace5a52eefe44a800b238a44440b, 0x5253a66d4d4aae775062b255e3572bb51a00c29c106d0da002c8cc69d4378eecc587aa412dcda12a0001dabea8c2219d0880015481dabe0c49d8b25b1694c88e69f111a3fd8665b1513f7338a6c1f8788abf225782d7f8d4, 0x27f6901d000c520ed5f5460c49daa90881f859d92b4abb16d0b25d661396c544fdccf5455f8a65d583f0f20122b645f783ab4992c9fd9cc16bfc4add70da0e8005522cf6441d5a4c96afa7eabfc52d28b25b4aa75553b291, 0xcb62a3244fdccf9f0536475d52b100d78aed2ae51ab75481625b858000b8d7eae85fcbf0e41b3570161425120b00001dabea8c1893b01ec520ea5dedc9815dabc57955b8cebda4857ebaaa267eaa871cd40fcaa367305d4e, 0xb235e2bb5da9312b7378580000ed5f5460c49d80f03a97d232ed552558496d905851ace8e688d2c96c58643464596c544fdcce29b0f1157e44af05aff1720e80001e97d548b3abe919260d05da0775183134ab6859184b3c, 0xdb724258886182344a964ca902c8a12b64a0e80041b256c95d6914b63695f7895001549ed0fc2cec948a65475b6c6d2bef1100015f03a03d5b2b6862add5c15f8589fb96e5ed52077518440fc2cec95a5114ca81b4002ad, 0x97647556a32550e41d800077646ca83b0012f6eb1644ed76025e898168b49559fb5f8784eda917769226ccc9885282f3513c336e6a2d15653401d80057d5183127603c0ec1d4bdad954ab6aadadd646b82bf9fb96ded058, 0x5ca5c0368001f6c31ed62db938a645858097a260d92ab5e276d214a98c64c303410b00024bc8b97b644016aa5424aa56431872a70a08b9d47460be0d5b62d702c0007b52f53b5b42c99508a3251f64418603b57f22f4497c, 0xb5e27436da457f22f4494a98c64c303410b0002470fb6198a6e483b7b49d88a05857e8b6cfda9aa21b42c0000db646ca86d0009daec5c9c5212e0d92ac3c2745dda4999310a505e926d45a096cc48a4836d0aa886e436800, 0xc5e12ce15c138951ce5cc499b3302f0b74e873a0e03a0b01600001e91d51b2d83b11a59d86058001239ed62997b8b6e4a7607616192bad2296c6d2b707de12c5c80207600247629b920eded2761f6441860581eafc82592a, 0xc53548118b757d3f6a365b7dfa2416114852880468959120ee478230016de7f1237dfa2416023046000e7cfe228882e582304600316e29ad55b31784ba8f726d9d523841624792b4a7758e0e9c0b000314d6ac5b6cee4d6c, 0x7600002e2c076000045910e2370232be4ed820d61b704d310da04bb906ea0e15a2186001182c000028118230016cee4e2dc535aab662f096712a3d520b16972d1c04a770495c8f1d931266ccc0bc9d0e7023046002dbe2d, 0xda69c4444b12b45426dc357fa54160002d24d5fd0950005683b591110afe45cc5ca07826d42dbe865284088001646624ccc98968d36c2b388fb4742d4682200000ebe41b40000a64a160005b209722e49abf9820ecdd5fe, 0x3de3b33902600d822f768b14cefb0f14f0120000600600c000054251d8000160160102200c0a11259c8131ac1aa00002e541420000520a1100000503a0760006e04657c9dac88080e20b2d8063076694278582b44307f915, 0x9a0ac5594e2012000160160100247a8883423140c5f70b0248ed0263580240001601e4303a90d29a13c8a9da04d74b0f6081aa2987a800014c306a8001b81181603b0120595f276011bc89e17a1aa03c8607521a13ee9031, 0x22e002d13c722000245cc5520408000dc0200241654a4ed644042bfa9122e6284db640532d8710f0694279a73c00487d87d1f8002c687d0fa000053511f600000921058002c88dc08c0b01d809b658ae45e9a57fa6e622d1, 0xadba6b4dad19a0ac5594e2012002c88fc9884086e010012606a50460116c88d2909a536d5891702d96c0a009000372c8a979c36c93b07134a13cda90c3c968c3691734e6ecf08fb85a1008b800bee59488114297bca92ab5, 0x2940000500e4405240001803809e1987a1d98088a1248d76b09f80001da189200001c0283d07a000c4c0c02709e3b091923000038b39230005e88bad524200000cad22e0005d91bc1f8e87e0001b9644080fc98840804e2b, 0x22eb6d61cf79a0ac56b4e229400004e33c57a6b4d8dc926020718fcc3a0993b1214c248c2593f2945464915927e00000d672b200025dc9838568860c52a2554a8800015560aa80001dc10a88004ec5248a63a74b76b7966c, 0xb584fc005ae320640000497a46400000e0150a4c7800c66370a892d2ee6087a063b6035189823c8d726d618f2a200000bd531e00005267304000029902ee00319e1d04c38c918272a2544000e3924564b8000c57a6b4d97a, 0x34f92cb494c024fe8bf83027e00004e33c3a098718dc0103f09fdb262606027de81d81c64692325a60831d38c3d4f06959c24600004009c6638c7e61d04c3724993f2945c0a881631f96c761490297dc3ae3a097726a8190, 0x2785e8531efd17879df14f358002d9629320a90d010557064000001968680004b896eae0c80000138cc6e00804d87491c8b99d6c93b13f0301c427816cb774af40d5246002d96331c6c4cd291b36a13c7f914b485688604d, 0x2b44300c1a62d3bd4bf9264ea984d78000144989300057f9eea404dc6638cd65d217646ca604f34f83f0f10c030698b4e08dea0f0bf887de46b0002bfcf7520268e362606027888bd17b80790d1d8356a51c5ce43d779608, 0x14236ed619f246684b48db000028f69230000386d8db00037004009c6638c91abfcf722e67380a90640d61af6260603882709e223445e801e6c705d9c0c634ed8009000017711b1000aff3d84dba42ec8d94c09e69f0f2ea, 0x362354d98bb989c3c402d15246d2853542d86dc0000a6826d00060f5d5820c69b30001d4923efb586c400001c5e6bc0000e014f68d60000122fea68d139e370042bfcf722e670b73381dc6ddb2c52642c8c92c6636c0004d, 0x36c049cf17f534688310106b0508dc08f8ae45d6d35e800259b799a528b85c984e6cc5d9c01aa4b4d89b70000380524d3800006d847c566bc25c8badba6b4d809400372499cf17f534688310106b050a762425c2e4c27, 0x36e70735810b5867c0e0ee012000db8db01273c5fd4d1a20c4041ac14237350e6badb8ced619fc57644084c41dc6845ba762046043b82c3627088d0b9c1eba94e6c912a87a8ad177ec6f80800000a7c0e1000400672671c1, 0x383540648cb3805268559c2ca6e0d91b4196000028c91920014d89004d5aaef81c36e7047c5c05ff8a42e9c40000280755a382002d615ab7036cdb800014a246d800536a59594a1020000040dc01273c688bfa9a284188db, 0x14670ce0015a8db8c7b81540e01492ca72c005f7248bfc0c0c700003c860751e02ace40d51c0c39ba832156001730c70640c80000ece2720000159aa2401305fc558a6dc31b0ba32c0790c0ea3c06aa57d2c4b465800, 0x51d3494acdc0ab35c51298569261694a3ac958eb0efd71f43547ac93932a05b811546040000080135a94dd92b2765eb7abfae20980a859d373414acde02138a940bc38832c559cb342c22a69ab03033827b0eb8e0c9ba809, 0xb2364ab51b715636f04e0f17672468e5b1c02218e1aa06636c0058db1e0cc198001fa6a8b2b7561171c0c04f354000050c63920000c0ab156000050051562ac00592ad5548b2197bb7968c88ab0000040656a53765ec94c3, 0x7258e0e00b40002d0550aa002b5009b2530d474d252b65d4d80804c2400a8109af494e5e2a0c2afa438bc392c70700100016343086100164a618db01e4303a88f6da720d51b48000b8e580002d5347e9773540014aa9b, 0x107258e05a1a23387154a9f96715f64b38e6cad21cbca335ce75c7bd0314250f6bbe588478c6686150173f58062a4e58000143186300018ce9c4660fc3c4b1d765b14f3f063000014644e700001472ce5800558699301cb, 0xb2530ce58bc3a321ea54fc57c7440056ab70026c94c351ca6ec8808ba42805e0bb90f36f07811c3ea3f049d07a777c0e65a39c8247dc2d0707440000a03c7400007716e04408800ad564a61a8e9a4186dc29bb2ea542a8a2, 0x8002a40000ed6e74800005432388003758063881759c3686c870000a953f15f0db001648e4a950b436c7003301e4303a9626ea720198003a35a804d92986a394dd910102f05dc879b783f0f01151f8249560b25400008009, 0x6600004808ad4a6ec9597986a3a69295020154e892a39234419d4a00d3f06dc874d335e6e0a91c1673259b2b4868728de839c040000e81d383c700001a35a94da950ab77c0790c0ea588479c81c0388548323a4d0c0b02e, 0x254000048109135b715874c676443f8dc010098034fc1b7338198a92700607459cd605f83613e1d0000048109135b715874c67644134fc1b836e670a92701ff259b2b481b08f8e800034470163b39693258a900002800e7d, 0xc563a09549f0e98cec887fd601b2ce11fc97690ea8000e95347e9633a2162d25fc18b8c8a31d4000029961d10001d244e33b224af1b07f1b8af8cc4cd067234548fd2284e0d60a10623617081c1726860e9b102410f29436, 0xe98cec892b0fe3700412a93e750eaccd72c2de691630d8a5d4c1a5a4c13c2c14b0de4403600001002408489adb8ac7412a0e84af1b4950fe754d29381a396c279a70b0430cf1144a444701e050867540001001202244d6d, 0xd81b00000a00a52036000014014e604600036e7f810000020048101b81fe44c95c6d5b495e33c576447406c98b338810b74e8af8234c40df27c8803b3a8b0cd80090013ba4fa91220000063ce0de00074009021226b6e2b, 0x4244d6dc561d24a87f0120200b54d1fa6a8231651d01b6f330890213c2c274284660795cc2984088800000bc6c81000a9a0587e9659135b71587408c6a8040180d813ca35c72f27cdfc8e80006aaa68090100605c84f, 0x2ca7500c06c09e51ae39793e6fe4360000e811a4486d39979b8c1d40001d0ce86d39800008489adb8ac3a4950fe0240414839e3445b8312706b02b94b29000002c3f29600004014cb64a9291772ca684a40000139f80992a, 0x57d27c39e5b0265a0881aa1d0c2074000012020d09a701e431d436d2200000280a0e61cc00489adb8ac3a07f0100408806c16e9d00a12acb61b00006c92b338fdcf79f0b6c36000021226b6e2b0e8020a4016a9a3f4d5046, 0x1073c688312706b0a58e8001256448e80ae6603656dc561d00480802c4a8e78d1a9a4e0134fc0382e48fc79885690905ac200f50e89422540000b00901004cb40276104308693e25400036489adb8ac3a07f0120206d8b7, 0x29927d7fdfc25400036489adb8ac3a0090104a874148218314d09c302796c338269f968454d44b23b2c7400000a028e19c30003a09506c9135b71587401202027946110ea31910d11c5200012a92b22474057adb8ac3a009, 0xfe3a13a0570d95b715874012020951cf1a24e0d60312967500007f4e81d24492abd0314a31793e652095000014980a40000fe9d0cc07492b224279a72b44300c5f733c048e605804c450963fab614e04e830a79690bf975, 0x4e815ccc06cadb8ac3a009010346a694427009a7e59c0300705c91fd1c756d21003ad7dc7a1423b057dea1db29610af716d4adac036000014cb8ed80001c028af95f0016b0cfbee3b0000053033ac000076923aa0024ac89, 0xc561d0742743307500b06c27c4e0a21651e41b00007492b224bb846b9979984058298509b88f21e40007ea5204c5100006c3a92564487f1d09d02bd6dc561d0048080302e42793eb8f7a05d1d827c000ea01692b2243f8e8, 0x6a0d09f64bb4857cb6e613a800000cb62da000d0591c3a4155315f000005c213e001636c783506a000070da1b4000065ec0180000b177b98530a030a6e3808183b53025fc21e4b364f307900001d7a4740000101fe44d6d, 0x3c02987dc385d41f429a750a600036009010750968ffcfc6871d00f219304ed9d400003b3d1db000020ea1a1056434689d40001b0ea0bfa9a750000160d8024041770da3a18441f09e1613b67b2b552c7900c35a36985b72, 0xee750ee616c1ebab64ecb12a8788d3fa53867a8b91a000005f51dc0000064e9d400003b1c87d0001b0041d4bd17dc3a8530b07445fe5ab5814c00075bd00240412d1fe0f06884f02624813006a96afcb4812ce522e62e08]
private def sub_c_0_10 : List Nat := [0x5369dd00014c0c06c012022f404f17f5348d48b3ba0693b11a000060045e809e73c3edac0ea0264584d0345a45b9233ba000298180117a02786c17f534689cf0fb6b0048812960720d87557e80350d6dc560685b981, 0x2d7495f1b21136700feb0b4364650d4440234c0000901034efe5a4b3a07f7c0c961ae2dba02f03e002a51c5a98784000090106848692d10d9f8132bf3bc0000c00901073c688bfa9a684d603101e52ce41db10c9d8ee9db, 0x4ed9ef07ca1c2c07c000530300203611a3b613c04dc73bc3fc5d1d8172784dd9f11c6548ee016ba5c880fda1c1f5130b2f024b284afdc656f2a0928000a60600406c23476c27809b8e7787f8ba3b02e4f09bb3e238ca91dc, 0x11209c7d00003e1b0048080a6098238d3c5777c0790c35e12e3d1ac4afa589685300007c04847c57030d784b1a600004abfcf79f8298000d802404053030468ed84fba571cef0161fe2e8ec0b93c26ecf89521a7c889281f, 0x8d3a205c8c800014c4081f0d802423e2b91654ab6e9a35fa6c258202e09c49094a0400000b0ff3c2ec6a68d30001b0299e11a7534298000d80200b0ff2ee34c7d5c71e8160698000d87840b01f012aff3dd48917207148fa, 0xb04b4098811a61d40fabf91731426e29b6417cb4d91d103eca597838a1c8c80e34035117559d38f68ece0a6126df87d14c03e000053191f400036053bd17dc408d30ea07c049cf1a2284102bfcf722c26e29b716c864095, 0x1ab7487d94b3c014f8fddf0400000700aab614c0001fb2eafd4d890ad58a95f4a1c52176dc026012022f45f70ea52caa8200000240406c0a77a2fb8811a63202c12d02607c1302022996c5081f00014c640090d97dc045e8, 0x12020bb9653426df1485d22617c2c06c000039df85f00007d4dd9757e24004808358080e78b70b828418ca183778c100000141702e0000106b00fd97b2564eb7d71d36a6d5f89004d5a804814c536e31505f0baafa50820, 0xaa0000fa9b1200541356ab2f64a61a8e9a4a542a8090118a830abe0b5286e90a02961403600003f64ac9d6fb2ea6eb5009010afeb88260b3a6c100d1cb61b0968132205a0e20cb0400000fd9757e0981065b1a2a6c4856a, 0x34223cda4150a89f66bcdb5581500001fb255a80404f39c65c2d00004007d4d8090100544806c0ab7a04084f0a00602a8000401b00fd6ab2530d474d252aa6c0acdc12009acb855012020881a134e28cb15d2b8efd02d032, 0x3f6480480804130c089cf1a2170509ac06306ee00912480440001fad5648104c351c288048080aa150e5dd214073b191971bf21e6d8114fa824e84831f61c81c01100003b5d07200007eb559204130d470a20120202d5e8, 0xb2530c5101102d5a8048080407382d63232f6e0361cb1be1c850487bbe36c3d8fd0b00800001fad564a61a8e9a4a545101102d65c0480839e346a69f73935286d8a090eab06f850c657f40c01c0a4d5625dc00c272010000, 0x2410a02900001007ec9020ba4724688c5bd171c088160127620e3ae0a4148001441fb5282900001007ec9020ba4724688c5bd171e6181102c024489d80a0eba3c8fd2895282800003f5a804808bbe0702f8e8b701400001f, 0xb2765eb781102c0815fd711fe7842cd4d3546de6816552a140d596863e7105872b38206004000562614d5b1f0a00000fd6a01008028052bbe07036de6b700800005001007ec9020ba4724688c5022058295c075c3f4035ee, 0x212024000090f64240000103fc968a01023b2a811409607ec884d55aaff1d61d121a0ad0de357cfec1000001d7080f8000120442790c022000500813421b47f9e1030700278110003445f9aca9a0240000801207eb5592, 0xb22ab55f8e30a1a3e52aa94945b4292220a4000028b60a40000404bb22ab4408a06de4d4902bfdea76a9c61ea783b424050d1f29554ab81ca5b5cda2a090003149909241400056ab8178f14c55931768798486e39d824000, 0x303e1b785825a3fcd6020a940980354b38aafc0fe8d7df02f14ef53014e078d3c090000408a06de4d4900ff0961200fbface59373b60814d8782956ab8178f14c559301507993c29ed7dec0a403e0000080ed0215000008, 0x480048a01023b2eabae8506b08a14eca798345b5f0b2000048a0102080130ec75d07096855000aff3de8d04000024011012280408f86de160968ff0406b2a502600d52ce2abf03fa36ca62903e00008809140204ad10c, 0x961542a8003c37542c8000101200880903f6b2dc56ac5615425d9135eaff3de8f92f4565292055397d5c16dd184482c9e1358168a00610b007c0068b3fa7683080075e1682d000a2b94f26e0294af61b0e64424395bc85a, 0xb1154ed0a2000ebdec60242514851800241a30890a275ef63012128a428800676238fea2922a14400082cb956e24c00696680714488000116455680317238c280200f60000186cc5200c000010041b00000100600c005b2, 0x4e12ee00031460033dabf090164268a21440000881f0901543dd6ab7002450081358288762572287485100001007c2467b0221543dd6ac536e0d6091172482c8809a9552ce2893552ae05124727844ae30a3cec5008e3fa, 0x2013009b220544849655aa8471d6ac536e02ed5014698e95920b87468640c8001bc16d0c8000038055cb1460000f84802202450081cf6288518b002c3b03d9aca962db390a20015ab048b60016c825820160002d65b7, 0x1b98233d8a24c37fc9e17a544add5214f507a2f1fd117d892851000003900510004afa5896855000020240110122804081f144098760c853612c2ac1cb589d8968cb0b0370318f391b6c06a01f000007730f3000006b28cb, 0x224168a00610b016800676cf6afc988615d6184000013f42880004803e03c2c9ac0220242ad4a04c01aa59c5cf64820e672c1029b0f0a2b281540067b8386f15fe29ad525e040630b04545141dc05935fb0a20000208a8e3, 0x10aa6464985441373960814d879250cb1f4fcb7a8583a7ae06580026b156295c627a4f3460fa000021548ac4c626c658001c6140640000101200f80f0b39ed5f84d2400442a84bb226b004d6a145a3e52e5f570aa4d068c, 0x3e03c2c81101228040abfcf61342d629b703e87611003e00002c18220000041c5a975282401f01e1673dabf09a48008855097645569ac012207425b819178c49e8057032f95c283a476b016088aa906e34522788a87d000, 0x572a2a5d055000022cb5915376c8241dc0962054eaa52f445e5d2dbc7eae68ad2c24044a3ea708f60582a85500055a0590c0aa00000e9f090000e78d1a9adcc0f8000100442a84bb22ab40fe821218755f5e394204400048, 0x8764040000522444800552a21696eb686baba4a05b7b25a95c89000b43512d837370c638dc9019a1420891852324ba391010017c1139120005688605a1f4000075100b400004596b236c94dca2932770242b60aa38c2bca4, 0x3b01547d52a4ae164808d42344498d386154a48608948761540019b1a8dec8d000010046cb5910960ab0a0fa140204ec05904c2192bb7339f0c6950709993342acc40bd6c94dda1c1fb6a041011803288931a7e62a91f292, 0xb682dea5488b37272a684e0dc0a53b6757e51c74317db590fe22bea4780a400008023658384cc04d644150a010212c2aa7657c2d0431d81f495c2cc316e673c2a800010046cb59198817825870998098150a010385266886, 0x7841bb7388b0018c43706e000089d106e000020408260220a843055b2c1c2664c4b222813b2be3021dc330290f806045c3117c2eb0b25a17380ad660f87115502120a10428148000100a84b02905200007005002344e7db5, 0xc1067ed61b93061b84a1017680bc0b65be14fe08522e4540fe3c07e05e000053282020009b919a1025000008c1f8224c826b22a6c2bee72f4d8ee265b02e05c0000e02e05c0000a84c05c0b8000113111f3f38e66e4b78cc, 0x1022800882a04c07c2ad96b22a6c380860533343e0181747605c8893b805c0b80033f6b1b7d913b185b07e081732657561e98896a6602653622e1c43b19805c71c372785e95b270c7e0bdf9894202101da016cb6e180b800, 0x2221303427505e00002b85080002a43731920615fe7b09b6454dbf83a464f394176e98206a11845c2992602f8aaf352d63fa560bc005a26cc0bc0048cb641f1e1eb0c97670148000100443859699805c5a61457c05c00008, 0x116002d619f7f01b80000857f9ec26d96b22a6c270e38116c8941b61e2444e384c0d15113a8550000215fd96b22a6c270e38101c03babe91931814291cf7520268b7b644ac156b01936729e1c7a715108a82f080dd0941b6, 0x98432378550000200babf02365ac8a9b09c38e0412b0ef9ec3802a140206a42be16e136464c62400a01482f0aa22f7a9da13a3aed25fc05e0015fe7ba90136043730dd0002022e6df13886672c10931e68614c4ebdfb64d, 0x1160007d4310aa00004017cf6afc08d96b22a6c150a01021386e0e38116c817d4b91a07c379200aa1f0230181737e74b52b07e130178000100aaa581fb2d6454d8dc91a13871c08b643fc8a2776e671cbce5b04f80c428ed, 0x38a12c0b65b10c0ac0c14bc2c22c5d60f57d6b0ee6c902e00004081140044155960e16440babfcf60bc4543938a1bc430550961f00c616c1eba97808b57c3a8c087707e198088005360621884b17243444ca2273ac0e3d9c, 0x1b80aa133adb581b83cd4b91b96c490b907e1303452b81b970450000101c15f48c0f3bd4ed09dbf96903c8000101c246596b236c9e1e4bbf9673396b00561e4000050f20bc00008cf6afecb5915361c0150111150e42ac1f, 0x298252a59c5919318141761982983ce72c3cf4c8aa92783350ae2af99e2280000809b65ac8a9b09c38e045b210a6c18b8681980032d914e3025000001d7622c0000857f9ec08817b2d6454d84e1c64ac6984d8116c817877, 0x222060b58be128000045960e13305a61457c22800008b2d6454d82a02205c270e325634c451cf1a21b850bad02e000042bfcf60440bd96b22a6c270e325634c26c08b640bc3b8dc0e00a84515a031985fc03c6de22ed1da4, 0x1680000409402e0981508a10d65a625915361c00895a2180607d3f8cb4dbc25a5a2f624a843b1dcf30604290e142c61d8b10000200b826054228435960e1332625910229d95f3f23021dce78940cc15425a5a21a0ae1c412, 0x2306c5a04b297858d9ea584f6b05d1123382c40000802e0981508a10d65ac8a9b02225058c1b16812ca59120ae224cfca4272a29539c7975673580940000290a9120000200b82605422843596b220460d84b05625b2dc26, 0x22530678a90100b44248b59b04e824800b5c12424800092f5824800b483a6789121013605a95e224000050b516a00168987214500aea1479280c890002732661b9c71b25e8bf9bf1680000409402e0981508a10d65ac8a9b, 0x18369149ad6e405c0000802e0981508a10d65a625915361c00889431238c5895a2180607d6a57f1969b784b4b40ac4941f7629da668b4dd4126ce64b38f690efc20876610208aa05600004596b22a6cc4870999312a75a4, 0x1603e8450490000200c5f71a61d6cb5910e00f06882b57f9ec268122d21a24be7ccc2132d1c3902621c248001a60f068826114248573b105600004596b220a80881704c2284302b02c3c2a68d32e7098ad0181f4dbc258f2, 0x9a048b4868cf813323e3d1665e9ee2be16f0e40b8000100440b875092492d6080bee34ecb5915361c0154cc1140ac2d14bc2d83f52ec93507709cabe05600004596b2212c5871f1142000000802e1d6cb5910540442484b, 0xc3dbd5fd1260604724be7c2785e8dae4729eadf1fda4a2592d2517f7d96ec2480009a5a42481402796c0a0000ea73f2d12324c2de4b81a092002d615a2480ac000080236583859153605efb8751a6124925ac1000ad5fe7b, 0x31d898b6100002c8bfa24c0c33e4ac4c61240067b57e134b48120eb7dc0a04917f52c2c04f0260601e672c1029b0f6f57f44981867c95991c0a0005379ed5f84d2d20483adf70295285fd4b0b013c098180799cb040a6, 0x39e16027ef53b40629c61ec100f29e0a610053329dbb62708d3163d2f4250000182045fc1808000005c08df71a60ac0a67b57e134b48120eb6442488039e0602784900002156811bee34c3a8170783442c1da101bd755080, 0x1660000293b1620001302b0eb7dc1e0ee1241608a44b12a0305566027adc85700001c68855000056046fb8d30ea05d5fe7b09a048b4814092a6c4a3ef12afe89344b06125f3e17a4c5a9432616b460f0530490019ed5f84d, 0x6f40c85a04408b9e0c114b1b807400005e2a1140000808b7dd56b8e16a1126ece01bc69ace044000ba022044001689f00b5000b9d7d04508a0014d8b6b81647078b416800007699168000040d139e4b4eb84dc74801c76a1, 0x60740002b0237dc6987502e124130ae03013ce781d0245a44abfa24d12c1818122e2dc0d03e1b9234c10b9aa0068000170237dc6984915c060279cf248098158750184280e8aa19c7d458bb364e910c444b27a2cce00da, 0x49509f196c862a4f41f0002280773703200006815811bee34c3a81739e3445fe5a1424900e9c0168010a58b91b86c4c1276008000920b40ea00ed904b160010d88324ec010000058ca0c8000010080100012daa075c258b9, 0x1009aa59c557e2c2c880355a32071820d09a3d645d9cd92966a2b8564a64d051e54808000008bee05c0205825a068158111a61d49242606409aa59c557e2c2c880355a32071e84d1eb23364a534cae154d9c341a334724c, 0x1c68c58800dea768cd0b60920014d92d959a02ed5e37dfbd4ed19a16c1140002b0ea45337370896254060aacc04f5b9044000022fb8170081609681a0560446987507c06010114aa19b825c4bb222555684dc3aafc1f000, 0x237dc3a8d30340102c12d07d5ab14849030490eb8b63b4010000085376449682b0eb7dc2254a04c01aa59c557e5a6464985459f022a6302674024bef6e075c4abfabc79c85891c1266a551d44951ad0d20e7b76e0424800, 0x4d2582ee5b4c6b86198b1000502b54970c78781f65b14c0981f0001aab84a603ec78125bbe6a07c000052ed09200002e8707c000040ff00805c8a1daa94098e2e0822b878530d5d5588ec8c8c98c2c03019336806800017, 0xc75a86580001d9a0638000103fc96e3a09b8200b80434e0461301a01e0bc7a05607d6cb14db8b223cce80771622cf2d89114c29ea5de35d52324c093d00a895c2631969d71e0b10003545e6c9bc63deca0b30016cac8e29, 0x5c020ff34e0461301a25b8231d04d1621486aae12999dc673ad75e31f1e5b86fda24510520003fc96dac3ae0c9f7b7004c12c3d8ce00001008e5b04c2c05361e196eb6d606e3ae4d5fd63cc9b9d82905200031c2b5b8, 0x2b4fbc638a10319b80354b38a0809ae72ad42daf1bfac52f4f1e67691926151eb40a40000b8041fe69c9681184c0682960fb600c8178f40ac18d4dd91176dcc76672a960c8005b00343fc96811196eb6d603219d52f39032, 0x2b44300c0522287680d54a04c018e2820c7507c8a8b0ad587ac8e291772324c0f8544114d826303400004032030430ad0170083fcd392d022fe1f784bb22ab4290b109aafc4861d046176b50520004d6273fac782c40010c, 0x1b4dc8c50f4023c620f8bc09aafe60ec908b5a8240e3c3ae6d3284b5731fc29000b658a423d9112178c844441581140010c2b40607c5cc280531b8e021aced41866a0866049e1177418a4190000100100b81125a3fcd3832, 0x1005c021a72180682c15a0303e07a03200c031148da6e462829276cf62c6c8815121285568231c7a12f18451f41480010c2b40607c0f40963e8588bc99a2c40000e2122c40001a02e160021a70640300c006452568860f8, 0xc79670de93c4544085224a21029c00036738420004447b04a4810003a01dd4dd91ad58a40c10c2b40982ee5b19d83daf0b61bc000040182185693b67ba962c72dd9102b285568e3bc633b07b5e16c2c40000a01c4d067000, 0x1ba5f02800002e0682c00434e1485890c2b40607c0f40235ab148de57e134a014c14f78ee035ccb752ce2e72919b246f8a70000208615a0303e0a61403a01dd4dd911e83e85de0f5d58205b35c6c229d50a639312313aea3, 0x4300b81a0b05680c0f8040058f08520183c8190200006b46d2296e41480000821805c0d0582b40607c0f4008044d385216229c1065b0a012c580fa0c63ce9c023a7837810000002dfc6f000011645568e3c3ba94282bf, 0x2862b471e5c5379f118119000022d861ed5582056d91a5612c89000011456e1b9423a0c2d810828641a3190900002988108000eedae13620400007145162000a02e177629c000170341607a004022568860202e6fe00b020, 0x29829f390567778201f602c9b6c856bf6134002c88bb4c60d85680006ce681b00002d96c53d1501970c58e97761b4c81109216448a091d8a4467078af15b46ad1ae45b626a8b89a0000284d09a0016804d09a000023046e7, 0x3a7ae01f00000805c0d0581e80441042602c1b9fc04f134dcc5682600d52d5fe7b2819c82b3bbc100fb01653c9a29ad90367ed64531836000039798ad0000100b81a0b03d00882084c058373f809e26813006a96aff3d940, 0xac2682283600011707db017618ec8a9b08a000040f4179b246a0451e75a8228000220821301602e13c0d0581e8011f914b8369d825ca11340015fe7b09a158000081e8058370a7cb609aa59c557f9ef39056c100fb14c8c, 0x8a8a5239d94541dcea2650970781f00004c05b4ba4707cb7b270e4a58ae8a448db422e46a40207c00004026d2f9629752fa58aa5550849980f8000110410980b01709e0682c0f4008fe03703607c018060ec163a5dd86d3, 0x410981365b02e0107601609e0682c0f4280531ae19f168df8280f3c7812c11d2b05808c0002645291c0622a280530c09d4058d70228300974accfbf0c782100000a60e114000170080441042604c3b05e03609e0682c03e, 0x4013c0882383612f4159102a2415f2ad1c7286f18230000441042604d96c0b8041d80d80b04f0341609583e10808c0669713412c56c440460005e29bb6438c8da6599a1213b04d15a002c8e1d1762d1af09a0000201f011, 0x460100d42606c3205105802c158a00f41aa140a600f6b80f80000809e12ec885802c158a067b57f5a8e85c0bc78a43bbbbca79341b2be87274f25eb8b399cb518d506c0000b54b93396ee2045958b9323aeb06c00004017, 0x2c7155f0ec17852263c8738f356ce2d0d4736028000011644958f41c618c798032376c06a64607c000040230220821301709e0682c0f400906c25d9155a0db5283ecb629b0454bce40d8000080220820d81709e12ec8aad, 0x28109c6a8d7776839ae4a42f4353215c406c0000882084c0580b84f0341607a004046aff3d85606c4ac1f29b0c76c3046c849808c000082565000b59107d5ab14850681262465c0bc6a89dde80c9a98d7583e000020e8077, 0x2c0682c00409706c31db013b6935c03604c3b35503e9893313b05e57c3ecda1810585b219d084082100000101c5401f00001005c1004f0476e2b501a0b018e9c53cb396c30461e1e64aed601184c058022bf0ac93053497, 0x1a22845890fd2eec011800aef456e1adbb894681000001005c0881a0b008027c2602c08ed65b8ad58ac425910d86bd5f85606da3ca014b94aeed5c2a9ca6681ae361d1839458b5f0340000401704013c11db8ad56b008c26, 0x602dcc08230000200201a39e2fea68f40dc344508171aa59810023018500a63afc78ddc1b0490619a87998122e1b3148200000399806c0000100d1cf17f534370d1142044433f28369db3db5c2967765084b06c000e7d4d, 0xac080376e77af874a584b12c080000080342fea68230ac0807a1cf1a22840b8041aa044958631b96c3555bcc11004ce18d84e0d800020008068e78bfa9a3d0370d114205c6a811aee500a63af06d8f0248631b8dded85bc, 0xcb4074118dc3049d9f784b17200c0180083652c258030460000401a39e2fea68d114205c088f40461581b41b04183f1906c55b6470b04b12c0800061d69612c360000100107a01a39e2fea68367e49d8088d114306c43023, 0xcf72840180017987e4687716e080001cfa9b5a8688a1168eb40e8f4537644105e316f06c1187703a0000769d0460000700a040080001cfcb3535ed0f7040000639b703a0000d1cf17f534688a100805c0882005eeb4d0dac, 0xcf78a4a4496de698c12d2b86d8dc02000010a6ec8d960077a2e90ec1aa344fa5a3ad43152b92d229862fedb8c74136f742817c10a56256c7abb00200002205c0201a39e3445fd4d1aa28401a9b169645d68f403a081f9276, 0x8390a2f1e805ea1083c0be4c76e314bf2d932337a9f1d700680e80000227c0d0001a35aad8672bfbcaf0c11502e00068dc016d073390110000214dd91b2d5a8018c5bd171ee90ec0096b0cf86eb802db8fdb734368660a76, 0x2789295ba2ad4e0bc00008bdd644fa0c5750081d7a560478f131aeb040000f65913e8a852b023001645762632612b01000001000c62a9bb2365ae95e81aa012a554b04d9ec0b81100d7bb332bf38a344fa5a4b475aae3f2b, 0xc04851ce91e00800004003537644fa5a3b2d5a862de8ba435468804a940980354b38aaff3ddee02205c0e8a6c3c0837a82f1756e00200001000d4dd913e968c5361e18b9ec08abf1a3692b56f5174eef1489193178cb0093, 0x4c780c0e800010a6ec8d96008024019f4b463153b67b25b25a5081747b78ed619fa5617d31817001689de01700002001a9bb227d2cb56a18a0100b0ff3c23c2a6dd52e7cacdbdc016d9ec2fdb098325ab82f54c74af2e3f0, 0xad52aa59c514d7b808e72c3c2e8105b805e0100000803aafc0ba9bb23658020090067d2d18c51fe6b02b5ee2410a0c78a6a9552f0f0110404541b00001005d4dd91b2c010048033e968c62de8b8e09a4b18f47bcac43114, 0x2c1646d21f403a0025edb1b4ba25b784b1720080100001000c0259155a38cf8d9618aeb8bb84a0f609c4401102e000dd9e1022002f45c7ba42fc0f809000020018c5ad4a6ec8d963e968c0200902e0755f836e56058c79ac, 0x63200101e00000405002004000312bf92f22e5e81e0752395f5464ec734469676182a333d5114d67b0f00203b6d2eb3930040000e82303a000f61cd777bd5f90230970cd30ca33de53ddf0230007b0b0cab2610cee284b, 0x3e968ecb0c5ba4221898be01e0821402708582d2b140040000040171ff646cb00318a22007856ba57a06a9f4b46afc760a6a958787a82004000004591b2c00c62de8ba405c0b0eca9552c0f10d11005c00008008ab471d96, 0x824bc9c30a8ccf5445301dc3c08c0059191b31e7f99b5243372dd449b2e18c90230000064f02000002001d913e8ab55f80418a05c7f856bdc0806468f94b97c30a5633e1283d817000020018171fe15af7004b22ab4719f1, 0x1205c37dee008316f45d20962c2d95f9839a5807c97810080760310d038cc49141ac138a00236b0080005b3aa56d6da629c5a7eb496204935aab6686cf6aff3348b92f1f2cb56ea8b64647c0b7e4558e7c31046afa63193, 0x857ac0df8699500e80040b8661301b0000101a2f45c710c4502603136196c17800006afc048170df7b86282017c012f45c701e434a68860623732de96850482dd82304f85b07e1e7a618c1180034a1306602300002001abf, 0xb8f748119a10d125c1784606c1f01d020000afe4b8041720eb3e63d3024f0bd63f7b92a15b83a001858d98b90077b8020c5c780e8f89dc1c67ce15aa00af90a541a056e0e8006163662e40200318b7a2e3c8d7f271cbcd9c, 0x407140180902e2c2f41e13421c2632bf00d7b8628be0d125e4602806d52ae3dd207585864846081879ba11536cea33e04c0460000180902e314100161fe3c2fcaf02e98597502000002001abf01205c37dee18a0805f5e8, 0x740001504e0e11c41780001000c10006bdc784e280902eafc62de8b8f748581a117c1c0344c691925c14023bcc0f03e04005e76b7ae08a7187a9e0a61db0a0335bbc785fc118000101a2f45c7751000261b6cf80bc00008, 0xe01a02702f0758200e8020000280e81d0016a80e81d0016cf14dc9b2212f4696486354ad8e868f95164bc8bad58b6630603270480ee1e14cc3c608c09b4074000010140e81d000be00e81d00039f6788b5af6524c4984ab, 0x1037079c34c162e417800006080035ee18a0245f02301e786a501757f74b7a8f5c3d07214078c2d6ef1eaff03a5000f0000039a40e80001000c10006bdc716a5d4a01205d5f80418a12ed941c8676524bc0803c38cf8802, 0x75013176605d980e80000857f7a2e3dd2b2c1c26348c326a4420417800dd37ae1e1813445c2b052e65925c031c40bc0002301e080f09c5a9600c04817008316f45d21aa079d40dc34a1c73902fc103505360bc3c18c0f000, 0xd19206adc59318f49e17a56ea7f1fb1395035013e7202e0000400304001af70c50122f81180f3c2716a5d4a02eafc025c7ba525c0f07005f2301d1dadeb4e29e59cd6191b7399a0cc0ecbd4280c36ec0e8170017b8628be, 0x18a3fc8a031d2c0742584735f8ac0e80000409801de8ba571c4308a1d83fc8a06e008370049a504f82e468170e38740e80001dc580b8000060241180221a05c0100001000c10006bdc784e2d4ba94024020c5bd17485f017, 0x476900f0005ee410118000030501000001000ee380400411f159af0977a00edd218a0983d08a3b1658384ccd2c0260e3a557c6043b9ea866eed411312612904e81ed2790ad20d47bf2b80f000002d740f00000409802003, 0x57c7a8c082f0000041782f000198344ad05e000130c5ba41e82f88a0400000401d00409801809008316f45c7ba411f159af0970734b07a02c0c6cb08a9887620581e99a7c471820983b9dac363042329b138620664a8559d, 0xb580805c80405e220089f11c70201dca453ea825882f000aa15ccba07600004003ba571c0ede80120783e00221a3145d5ac0402e4025960e1330178771c6afa0405799b291542b99740bc00008b2c1c2660c53e20be668be, 0x38e6c89c83b00002017803ba571c0ede80120783e00221a3145d5ac0402e4020880227c4ee0e355b6441dca42f590ae32da3652bace6b0022000ee0575412a3212b73400ec0000800774ae381dbd00240f07c004434628ba, 0x20018c5012008968bab5974ae3de80f84353b54bcf601266c8db2c2e4761821463cca881100002001809008316f45c7ba40080e81e21a2e83e5ac0402e417811b2c1c2c8ccc0766043b9ea0cc2f80100057c2275859c, 0xbc370ec0594ae0c660ee76b0d8c108caa1062cc7103a146e011d9cb495380e80001000896e7b4ec00c0480418b7a2e3dd221a2e83e0111b87c4ec0771c62e4f90579432665261604aaa153e0f3662fa15cbac119b41d811, 0x3977c4554900600c00005bf400c0000800774ae3de818a010048024ed9ec96d4b02211f159af096074719f199b236cb0ec304eb8ec1511e6008000080220100167b08f8acd784b4ed52c9680318b7a2e3dd255b022624cd, 0x4072ef81d0b16b0ad1cf1a35340697c03c5668adc301a000076e303c0000500e4a60740000813a0080e0c5012128f89f43a73355f1810087a808bbb2820240000e0220440035b01a234088000036300200008f8ac015c9, 0xb64322c8aad00800004002b92072ef82608e056e45a3c11a384ed9cc9600c0212d1fe452a86891976b0ad048022a93514a70060000459cc976841300203977c0480dbee3cc2995a86588938804e209d8d9148008002ce64b, 0x1f70b41c004000020015c90061dc71aadb236cae462b81168f0468e57e122ce3a0d453315f12f365a4e9de482f40100180001401002000b40cdc020000057240184b02ba100200300000ae4ddf006013420f92b600c00008, 0x17899076878c065a57adbb2ff2bd6d0090000080e5dfcb59ec7b5f71e83e0500bc1b307c43016cb6159ae14001200004077006a6ec8d9600577c0e56ab703dac95c904c7102ee2a1dc14c0e8a057c2f2fbc8798e1426aa07, 0x407001d6ab7177f2d29bb2365ac955019c14ce081dc1ebaafb8b65e01402b14c064502e6371777808068000100080e003ad56e2efd4bcb40133de6657ea6ec8d961ed726e05e391b264048581fe450bc0567f671c78c1f, 0x220000407757c2dd4dd91b2d64b556a3deb6702c1c7bee3d0898bc7f204547cd452cabe6e01100164a684d552d7d26a0110000200267b006a6ec8d96ad56e2c900203977ea5e5a01214ce080d17921e63cd5be802400008, 0xadcec8980420000e5df2d38f0df3f81da4d4deed42784f74602000002154856cf6afc562630f0bad2563c136074000080057243b80957d2305b804a919ed5f803537646cb5df0395aadc0f67de0447c05822a768758b6, 0x49892975020cf8fe941e47c044d48e36f348086ddb811cf2a297dc6cba4f0bf94f38ecac4c0340420000e5df04208ca7e8c76fb4f2eb720420000e5df2784f96d0e795008c0001cbbf92ce3da4ca30c010a47da7975b9021, 0x8ae33dabed01726464985455202b60803a0860f8131e2905fc1c726b511fd18d04007400008c1000c0100401352008dc0ad56e00e5df1f03ac3ba9bb236587b0b70b04542e5e3126aa55c67b57da02e4c8c930a882b0a6, 0x5726464985455202b2bfb2365aef81cad56e07b0f81d61608a85c03b83f390e50f098d41e4718507c09b207f04d5fd3980a80d09e01d00002001811b815aadc00203977c7c0eb0eea6ec8d961ec0245b85822b78c49aa9]
private def sub_c_0_11 : List Nat := [0x919a8ece1c7c965335549816f65aef81c1ec0837a8583a63d0a00327f2d73390df040000041c7a8853355596bbe0707b3767f01609abfacec6f49e14fd18d7c6d020000020020035360243b811bc624d5c67b16eafb405c0, 0x3a16480101c0581e17a81102200002f2e0220000e5dfbb5230bf9a601200004003537646b55b80057240e5df0ee0115f809a90af82b48c023702f1893570aa40e94cd47670e3d440405a4d23811b491f46004000022e4abe, 0x395aadc0f6bee2046985601394edd81139f9c004800b2204e11a634c32b008800006a6c0201500577c0e56ab703dafb8811a6158b4e7b3a1725bf0d12ca04d3480938a04406abebc723404800006a6c020150ad9ef332bf, 0x444084000080075aadc0115360100ae7b3a1646cb002bbe0707b0ff5e0161750f803a0800000ebca0740000203977ce78bfa9b9c008800006a6c02015005726564afbb4b68e280d96178c06800006a6c02015cf6740015df, 0x18efbdfc058bc64d5fd701c799373b0210466049e02529fa31afe5d164edc10800138bf2a1533b10a6c93d75978d804f0250010deed28295039d5eb98a584f411800b2373a584994c6a0c6141fc1e6cf040ea48376b6a13c, 0x22000040035360100a856ad56e008809cf6afce8591b2c00aef81c1ed72411dda4c2714b41141f016011800010a6ec8d96bbe0707b4ac4c702cb40f86de1609aef56e20973b0230000214dd91552742cb5df0383d82e1d7, 0x4c66c00200001000aefdc9006a6ec88043a00555fe7b012035508200ac044d810597098d6f40b97378c0180001000d4d80402aae2c880d5435aadc0110139ed5f9d0b2c00aef81c1ed7242b0210f008ca60c21f18782c6f5, 0x17c530ad36f01a00004003004072ef83c1a25a009b080541a1b7911b5856b26e76646024000080060080e5df0783442b67b57eab6cb0881d01b4d095a83f7dc091690092954db131285309308092f92cdada4008000042a1, 0x22222f26b6f17c568038000ac00c09169c7a4f0bd3dcc7eade8900d0000200180203977c1e0d10ad9ec0480dbd17dc091690d19a84a0887f4568048000119ec2b0090060080e5df0783455f9a1054138340e322221726b17, 0x8160a8383f26de1f37a9143b54e30f54aa967169e5f591931b280ed3e28d5488409b534515c85be83bc70a7da00034838070018c40680d000089d600d000022c8a9b0060080e5df0783442b0dc058034d082a0e013826007, 0x1201c0000800600aefa83c8f2900929b343646cb0070000200180203977c1e0d10ad9ed5f804b22a6c049b000ea0f23b17024533299a117c0a8ad36f00800004004b2200c0101cbbe0f068856cf6afe4b9b000e5a009b08, 0x98214441b5627690a664b1000440000800600aefd9195965b1e9a10240340000800e00c0101cbbe0f068856cf6afc04a9bb232b2cb08834256afb8122d25949363d81bbd6e06aa5fe0240000457015b3de6657e01c3c2f5, 0x11613871804000020015df006044d082a0ad9ed5f8093600100380d53797f1fab83400701e0d10998f4b43f23021f37ae4ac3c06c72b18008000040040ac01f3dabf0126c006a9bcbf25c0180203977c1e0d1bd0048b4813, 0xc1029b0f1c51a215b3dabf3420a838007098fca1cef5ba41f00480001000aef8033420a80e03c1a244726e7617c358ad6f57f001c000080060080e5df0783442b67b57e01c049b001aa6c089a105401088e4d17c569b7968, 0xbbe0f00265ba979cb040a6c3c716a50d10ad9ed5f809bd17dc09169c8f8f40693c2f4adf1f931a24928088880b056b7a94f028499f626292f6ec32080b4992c048000101c02643902200004003004072ef83c00996ea5e72, 0xad9ed5f8090226840382a0e01a2464c692f9f11a828c9a6dae28820fc4f15b813dea1f2e90a0872370318791745d8809188baa4963ca800e001fc40008004c00008bd17dc091695d61a32466a0b1b3f7a81100000c0101c, 0x2c3fcb2e7b0060080e02ab2c1f2c8dd21405a14df1809c38c038000119ed5f803004072ef8560783440265ba979cb040a6c3c01d4dd91b2c68409011c8e0340200001000c0101cbbe0f00265ba979cb040a6c3c716a50d1, 0xa89986c890554216e319be50633c06800b585685d0070000200180203977d5fe7b0080587f9e1a9abc0b2d445d471ece0076100246e86fb22010001e1a9a0587f9650060080e5df1d013d840582b43c804800010010f0d4d, 0x1ec0340482a0f8280790d301200004002bbe070018ff00809aa68071ec248b280c01a0aacb08a0f9645f70a00a4618068000100101300c35b456a6802bbe070018921fe5947404f6105686d30b6e40d01a93e2db92ce3da4, 0xb2c2283e3f8b23310b429b4ec0351a608b433049cd70bfc8da1e4f15200340000800800aef8090060701e0d104c248b29a1b2d312c882a00e229f725a0f82807b42d88c8f80680001000aef81c006010130921ff534b2807, 0x60700483c1a2220ad5500da3a08a12d1249691a42d8908f80980001000aef8030380100483c04c03496914022228368d112582099e0f55a07589812000039558110000200180203977c0483c1a2010130922ca01cd082a, 0x80980691425a00c0101cbbe0241e0111143a0d0df702564556e1d38875c680bc02400004003004072ef8090783440202601a4b48a011114220ad1a153604809cc455a38d898fc09a4fcb4c9724c0480000d008098015df, 0x1a22d8e4e0f1683742e59c2ae02400008005226b500305571c0c0ab32e018e71351a2e50e494c0080000402ab5856adc1c800600004002bbe0700180404c0241e0d101a4500902a110684ad0950182ab3013d6e400800008, 0xca254ed2013000020010049135a80182a1e971ce480dbbe0702e0120b07387ee32ca3528a3da40240032d01200c4d4090001403d2e3b9429801aa6e5a1b00480000c1680340000ed3803000002010ab64482a1e971c27b21, 0xbc61dc75c6c2580800056a51c3a874bfb9e2a3c0e8000043f4804fc02a0000400205571d568121a273b28da4c97670bce321e816244d6a00802714803987aa806ea3bbf32c7501320121c3bbfb1789c6f18140014fcc8b25, 0x1b73fc47003000020012ad9135a801cc30543d2e38040138a4090d10b073b19179ca382033da4c976700a01503b863131d247b4540180000577c338b61a35a94701d0401443b259c695a4ca42203a0024601cbbf21dfdaac, 0x9132554f87f1e971c1505871c51ed216322e2749600626a36e7fcfc04c010338e0b386cb80e3650507ee6920012000040020076454dc8971c0a87a5c739e1608a08e1b73fc02000010008150f4b8eab4019cf0b07388a632, 0x912e3b0407f386284d60120979106c3ad84d6b0913efca404800005072048000080043d2e382a0b001001d91537225c76080ff3f0a3a88b48274b192ca7c350049c372a12ee45ac2b4eb60e1ac02c0240000800400ec8a9b, 0x92aa7c3f814e3b8db01e5c7ec4d68a998b874695f5c6028000040020076454dc8971c048338f4b8e0a82c004c112543f8514a466266cc426a7ee7bdcd5849552819585a8f80a0000100087a5c7054160048fd00800ec8a9b, 0x1a20a87a0a035875aa681504d3fed211f0240000400200800ec8a9b912e3b0407f0543d2e38580123f409067028204d384bb906e828a523313349a9203f77340480001000801d91537225c70120ce3d2e382a0b00247e804, 0x9dca48100000100080a003b22a6c3f80916e6609a804912e3852dcd03a0000400202400ec8a9b9132543f80916e15ccc0d1008e3b0402a1e9534134ff2fc47c6a5a472a4e00adacb90f400a00001000801d915361fc048b7, 0x26a01244c9553e0500ee3f041125fb65c0280000400203a08001d915361fc048b73f73347a02a304344095c70080506c48971c4b29c61e13b4f2d259c2eb020e60d204000001003b22a6e4a87f0122dcfdcc75892242bc9f, 0x20015c71e80a801d915361fe44c9571c010048d116e6602b8120280586c01db58e544a8d434391001800004020048d10080500b0a102400ec8a9b912e3b0402a1e971ce43adb900740000800400ec8a9b0fe0245b998, 0x80187f8391e45b8dcb7807400003b436c2a212c8383440f83104c054b55a40280008a88eb600480000800400e44c0892aa7c3fc41c6d1fb2e41001e4303a80c00912de811511d6c004800004058760d504d3f043804, 0x2222df010300ae4f05c94b38c6c71b27086a0740000800400e4487fb58568159d175a030f91461a207c5b83104d3fc0a91fb4806800002006a6e4487f0e812e04009b5856815bad018011e80120280753a12cb78068f8809, 0xfe0240d1cf03a3142c01001200001012228040080000040224484f28c7c80e8000060080d44b02c074860c5030285fc09215c21e7e01a00000c0d44b02c074370040180740000300512c0b4959121fef407533c13dfd670, 0x2703a06884f0b0568080121fa248d099e7f444701030a2c45f30da4c96202dd81a4e8730954cd9f07ec0480000600a22c23c6c06800002006a6c3f810b900709c0269f836e7fa52152a2043c45a7d7f86e5bc0240000129b, 0xa7c45c0f82103a568861a133c089fd03003e0000e911218088005a153612ee49bace40803a82b7de084000037e45206e0200000094d83100a284e15c975a07c000050144c8028000100094dc8992aa7d5687f01377c0e5c8, 0x425181080000407c04e08c1ea6c3f831142708e8badc89724110000040274759cc1183ed0da313aa6c3f92c1fc07c688b7062284e10200faeb7225c903e0000400201368c4ee8eb38a6c3f8fe25982307e519132554f963, 0xfe07c0f0162ae6c9d89732ef27c0e5c91d00780000800407c04a9b912ab64a87f0429d0cc057066088188d80b052f3801eb5807800003c1183c688bd0b009899dd22920880000203e026d1e51c10a6c110d12c61629f0c5, 0xb92761d73bb2937b803006000020010035372264aa9f55a1fc04da3c1027728e0f03c73c081630b14f88bdd2bd0314eb1460977240fe5bce40980303317b7b8ec4337764c004800c1183c5ac1c17a07c00002013a3ace29b, 0x94dc8992a1fc5b8571a2078a593803e0000129b91202495df70fe0180f01d21a69c0381802c3e20f8f24e86600300000400d4d87f097912e48fa8360780000800400d4dc89dcf8ca4a9422577dc3fdd218a51825e44, 0x5372243f809257b9ed80060204b00bc4502c018000080060094dc89013b9f07c952844ad4f87f00c73c688b733015c0fdd218a0c6f71c002c55e7f97e88b672ff44bb58f52ddb5c08b8586953d22f298d063d2a89c21a806, 0x200148992aa7d5687f4e84b127252b614e266ee7a787eece4f81d327e660d45583ac04800004a6c3f81002c3f40a8269f836e7fda45106c84ee5123f67096163a9c38013d3ec1e015ca84bb9256a0e00500000804003, 0x1402054dc959121fce78d116e700eb1ac33015c19ee72840589017ebfcf52d61d87242e411000006008030a0102a6c3f81000a6b0370d1012fcb1b02124180c33e72b420801000001000a44c9553e1fccc516a34afae3021, 0x10008030815372264aa9f0fe0849001d0e812f225c90471fb1b02500000c258233b008c0000800400d4d8219132554f87f0e812f225c90aa3ea3f5ee75e4c411800006080030a0102a6c0e87c0300740000800400c10006, 0x16d8200e8a10b8b873bbafc78125bb8420612b01000000402156c89ad530d47515214a86e1d08a1b4696081d0000200129b0ff2264aa9f00c0801101d04a1d025e44b929d08b9982411f941131c7a0a0030000145c414000, 0x400000100800601ac881d55b226b54c339e344e494c04183efe8ddb3855c5085c5c39dc5a00d248ebc63e3c09223dbbc003680b4068000060080459103a530500d139eab4100162af166ce1b31ba0800000800564556c89, 0x912095b7bee0314ad31c9617a31b078b604a0000400204001ac8aad1407240790c18c09b2d91004a0000400204001ac8aad14072644d6a2b57f6dc04f0cf7ba14022000020010031402040359155b226b55df038dbc36db8, 0x40088e482504400004002b22ab661c890a321ee05e39432645e801c1e94833bd704a0000083d002000040020060880359155b30e448a03921464388104b5283b8abcb644134bee044000040030040800359155a280e4881, 0xd4732c0e94cd544b009b5c28004c0001cbbf80b26b7104a0000400200601ac8aad9872252cde3ad4a382882590f2864cddf0382f400e0f4a419c4c965bccdbce70df1785b8150010000286202a00002001006b22075568a0, 0xc976e2ce6a3026493648bc2dc3ee1dc2008204c0000800401ac8aad9135a811001393748e719709f6e328da4c96074a66aab8177c0e025027528c08771bc7407ebb50b0504098000100080359155a726e91ceca369325d9c, 0x200000400300404c11006b22ab644d6a987748e76322f3944cbe08a896902798dc976e314d9cd471a85e4871b69d03b9d02371648a0130000080400304401ac8aad9135aa61a8eb8178d2c801393748e7632ca265ed204f, 0x383b4110000040200359103aab661c8904404ce485190e0b2f40c53e97b8f8da3b4801325c28bbe070768130000200100300d645569c99135a8e76322f265f04067a8813e1318db7177c0e4596de5940802c0000408a54a, 0x440b40a3aeb582d8ec60f05e8500700e0000381b80e0000284602f000020015e8ba401ac89f4b46012d20c503aab644d6a020050a39d236e0500000800404c0359103aab644d6a01e5dc6301092c748215b817c0b4005df, 0x24130e448bc90e9d03b9d02371640800e00002001006b220740992055b226b54c30a20064380e39c0b31919717837c27c32c520040000201000c0359155b30e4485190e0740992000374af40c53e97b8f8da3b481dc0264b, 0xc65944cbe08b4813f25e29b39a8c0701402c1242104395e0040000800400c0359155b30e44d6a39c65c27e29864967196082f3510c6a8e8b20a80816e2ca050000080060080359155a004e4dd239d8cb04179a886340e813, 0x1c000040020060340359155b8c8e75e8ba47d2d180418b226b55fd03afe0e95df0260000400201a01ac8aadc6473af45d23e968c020c59135aafe8012efcac7b01c01c0000100800d6440eaad9135a809920002726e91ce, 0x28054bbf2b174072dc5e6028000040020077a007608ba40106280d00d6440eaad98722409ddf11e74a001b43320ba840140000200100300d64556c89ad4fe0d0db80260000100801a01ac8aadc64738fa5a401c0400a813, 0xb700385b608002074921d27e404ce80040ce1dc500b30260000400200d64556c89ad4050069ce32e13edc00e16c0040e858280eef29825e56058338a70440000100800d64556c8901c2db0400d0035aae95e818a7d0025a4, 0x1c2d80681dad577c0e020133798e705805865ca014c7760940a00001000c0100ec100340359155b2240a1ce2f3946a25a431a0880a8130401722c867026000040020060340359155a050e7651b480880ac89ad465c27e29, 0x400c0a0130200380680100d64556c89ad530d471ce0b00b328997bee1cad21d0d701de65abe90e2f02aa592dd0e00e8000100080a01302003b0400d00201ac8aad91374af40c5009cac0a8000100080981000d64556c89, 0x429d00e80002802009a9f02a0000680292a0500000d0052240980001a0083f80e0000194d80d000012c8806000004045960080000400200d64556c89ad40340080ec1004c0801402a7382c01d32f7dc5072b00800400008, 0x2600c0080201a6609005714020773bb9b5867db78b91a94aa95e360580000300302800806822140204080056e61b8048217e5a2c9063675f80b26bf6054000018a0102568860186de088000010101c01000000403407198, 0xdceee4cf8811416b1b7821b657f01483f57c15c058b906c0a40000602a0080687409608e3f6360460000680200c0540a00e4e86609002cc656c0a307409645e3f63dc7e4c01682c0000281682d0009d09617105a0000a008, 0x1020849002328d8c814e08052000040040060080a8140260380681614020719179ca3b9c33d44b48f09dcb7331b6b0cfb6f0534fa9ec0822f2986a2bb05a1a94409762a0a40058f4580b40000d0100800180601c04c0a001, 0x2a0080680e00c04c040193e45183a04b22e09d3a1982417ba3f63d2623580c8000260200100d0440a80c9f228c2041082324009c000030040340a0a01020b010829240eba14023b598083e14604f8c80cc550320000100d, 0x2220a41204317252c05c36c6c02c0000a0480900001401004c0100d0ae0641380728d8cb289f2b490980b0670522e4a5d2bc6c0a80000a5ec0a40000d0040180a8140e812c8bc7ec7b8fc9882804e0001102a03206400014, 0x4e00a20800f2ee058149080860c1bb82d8f0fdd6f2bc0593320f2bb1874b8148005eebe8c602c0000092b86704d83c5e8290000531ee3f2620a0140000280200980201a6601563c0ae0645d10d28d8cb289f2b490980b067, 0xc0080401301c00c1000d052064258b9c2c51805e0f3e4afb64c391b802c0000d004054030130520840c8ba0e812c8be3d8677b9d681e2560b00000600404c0680e02a080022743300ab1e5bb0161d025d3d81045e531a0, 0x1a054070130280b0170160160a86dabecb727c39917c7a1aa3f0240960900000601a00814821b778f0cfdac0320bc2580b28c129bf63284c19c058000060080699fb5910606e3605e000cfdac0520661341cbcc02c17000, 0xa2afb2de9684d8602583ab58084000020280540300d0520841200b174eb892074096058119172e58f024a570ce36ed082a016000051ca0540000680200c090148210320b80b00b05436f2d83f09608c1796901600003002, 0x13b336665a43f65d67c017000054040130040340300b00a07424e5c0200640b824248eb4149f2838518258170000180180201a01408067b439c93b82a3f60a40000633e0bc8884b0480000100e00c004058050200740c8db, 0x36208c0000201a0380300b00a0400b82405219f195b028c4b02582336205c000060040340b80b00a0400e81907eb841884b83a07b1b0290000740cc268517b81200000c038100040040340a80b00a0742482102e4b1295b0, 0x2a0380100d6ee0c09e1177401cc1200001004c0181501a0080700602e02c0281003a06412023dce19c188d875b6b0373702d2fe8181172c61ced249fc9654ece61e1a408c0000201a0380300b00a043195b028c4b025823, 0x2180643a04b03d8da3f410cb803c0000200c0540700d03a02c0800502e08f2e043b760901082928c1d025917c7a0c2083f601e9480483e0160000a80601004c0100b0200140b823cb810c0edbb048067191f20cf09814800, 0x303140e81929994c0f06b33a0860fe3603c0000080d0041accec2304200001804016430ad0181f0dbc6281904cf087e84403c0000a80d00c0080c10c2b40772e5bb6e2c2840030c9645ed216302e0000300201a054058c5, 0xca2900c8000100040100d0260540f1171040c31e81d0160608640894d4f40781b63039810e5302e56a11ecf1480b629023001625c18210000340300201e02c0c10c2c76932581e6142000f00000c0040100d2c602c07817, 0x404c0a8010100340700f0160608601ea7b022531a0036c607359c0324459f1ae032000040010040340981501c02c8615a0300740f40894d4f40781b6303981094c1f16729e538ca66808b81718a0671e8300464b1383b1, 0x21c08a2581601e000068020160600781927002c000140260180180b01e05c0c10c2b4064cf00a020015fc019000004068020280540ee4d20ced433e5bb439c8134fc9ff510359be22f298052bb5794440500001420c05000, 0x1a273c9c04bc8803c0c81bce0e483a99b3aa9dc6e00f0000340100600604c0c80f0163449c04b39f6b015b733aa0309581b0000380680200c00c058d12702dccc1cf02c01413920b7712ed63d06b85000c80000602ce795a, 0x560640001402600c0100d01c02c5b85701e2e4e78180326c4cc1690ea3457085a7f58da958490604f0e327086a06c0000e02800c0980b16e15c078b9030344e7b730dc7540612b0320000a01300c0080700301a02c5b857, 0x1c04c0a01500c0800600b03255ece00502c2dc2b80f172060cc3d42631fa0eeb0bdd0c80d80001c018068130060080a01900a02ea681601e0605b857330344e78dc25731c063d019ad89cf120230f52741580180000c81b, 0x1673c5b9980ae03c0c0b9032058065ac33f12c2d120c6d4ac05800028020098060040540680e016064abd9c16f5367f80502c15c078b90306600601b24007de8479bddb9f078d2a7a45e531a0050551384350180000100d, 0x33972ddb712fec281801d00006c0e81c0000586881b00002eef8190000580981400203c0580d00419f2de7204c15c35dfea7c0600000c01e0340113802c0000581c01e0000680201c02f225c90180000701302800c0100d, 0x17ced41801000a51c8b97f7f0044a60814a4024c35fc8d4078000130100040100d00c0580180e0360700c80c01f946d264bc6419f73de611413b1b0dc1e2ec4080054a56f1fc701c06af8b4e02b8b8440f00002a0700600f, 0x6064a3651b4992c0e81e33c028080057f00740000d0180580101c00603c0d80603251b1906703cdc4a636f2ca04002bfa03c0000601b00405407819038038068160080180582000651b28da4c960740f6320cf79b0111c, 0x20100300b04000c0501d02e08af301000a445fd60206045cb1da3b4804b25e5b100068a612c4a4026d808abf861a3500a0000300a01303603c0b0060060640e81733c028080057f00280000c0040340a01303603c0b006, 0x280601b00e01c0000bc6402c00012b480480000bca20480000b0360340100c28c02c0000a2b402c000180140280000c03203c0d80b0380280e817045799d89401f0ed4a60250140000780c02a0080c81b03803806816, 0x14053002011d17ccb1b3012eb80c21e050080000700700606005020008008068170160580aa744a56f2661fb1d33e0020000216700b80002592c0800000e040050000156b00300000e018028050000480700b00e008a3813, 0x402b0280500000c06802c6c0080000502401c0597500a0000301800403404005006073990050000180180a00a04c0b0110060000200700c0580680900c0000b0130060500e0050100080680f00c030058070240600501b, 0x140080f0180640101cc220040000203006c0300ac06008000010385a400800002010078190203b400800006004270010000140301b]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11
private def subTree_s : CTree := (.leaf 11 11 2047 63 5466 70 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
