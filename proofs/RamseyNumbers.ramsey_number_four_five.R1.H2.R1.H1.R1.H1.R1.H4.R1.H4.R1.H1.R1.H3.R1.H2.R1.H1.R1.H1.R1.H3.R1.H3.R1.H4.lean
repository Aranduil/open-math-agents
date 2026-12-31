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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (33, true), (35, false), (103, true), (86, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x7614b0006e14b0005e14b0003e14b, 0x6e24b0005e24b0003e24b0007a14b, 0xb063000070630007c24b0007a24b, 0xd063000430630002306300013063, 0x29063000190630004506300015063, 0x61063000510630003106300049063, 0x640630004c0630002c0630001c063, 0x7c163000680630005806300038063, 0x3547101802d38b1401728b1005918b, 0x416710003967100055471000494710, 0x558710004987100055671000496710, 0x49e7100055c7100049c7100049a710, 0x354810005aa71000568710004a0710, 0x3968100059481000514810003d4810, 0x598810005188100059681000516810, 0x51c8100059a8100051a8100039a810, 0x5a08100059e8100051e8100059c810, 0x49491000354910005aa810005a4810, 0x516910004969100039691000514910, 0x39a910005189100049891000418910, 0x49e9100051c9100049c9100051a910, 0x55aa100051aa100049aa10005a4910, 0x55ea100051ea100049ea100059aa10, 0x5aaa1000568a10005a4a100059ea10, 0x59cb100055cb100051cb100049cb10, 0x5a0b1000560b1000520b10004a0b10, 0x49ec10005aab1000568b10005a4b10, 0x4a0c100059ec100055ec100051ec10, 0x568c10005a4c1000560c1000520c10, 0x568d10005a4d100051cd10005aac10, 0x5aae1000568e10005a4e10005aad10, 0x569310005a5010005aaf10005a4f10, 0x5d4618005546180051461800454618, 0x51861800458618005d661800456618, 0x51a6180045a618005d861800558618, 0x5dc6180055c6180045c618005da618, 0x5ec61800568618004606180045e618, 0x51481800454818003d481800354818, 0x51681800456818005d481800594818, 0x5988180051881800458818005d6818, 0x59a8180051a8180045a818005d8818, 0x59c8180051c8180045c818005da818, 0x4608180059e8180045e818005dc818, 0x396918005d491800514918005ec818, 0x5d891800518918005d691800516918, 0x5dc9180051c918005da9180051a918, 0x51aa180045aa18005e69180051e918, 0x45ea18005daa180059aa180055aa18, 0x5aaa1800568a180055ea180051ea18, 0x55cb180051cb180045cb18005eca18, 0x560b1800460b18005dcb180059cb18, 0x5ecb18005aab1800568b18005e0b18, 0x59ec180055ec180051ec180045ec18, 0x560c1800520c1800460c18005dec18, 0x5ecc18005aac1800568c18005e0c18, 0x568d180059cd180051cd180045cd18, 0x568e180045ee18005ecd18005aad18, 0x45452000568f18005ece18005aae18, 0x458520004d652000456520004d4520, 0x4da5200045a52000598520004d8520, 0x59c520004dc5200045c5200059a520, 0x56652000460520004de5200045e520, 0x456720005547200049472000454720, 0x45872000556720004d672000496720, 0x49a7200045a7200055872000498720, 0x55c720004dc7200049c7200045c720, 0x4e0720004a0720004607200045e720, 0x494920003549200056672000560720, 0x4d69200049692000396920004d4920, 0x49a9200039a920004d892000498920, 0x49e920004dc9200049c920004da920, 0x526920005e4920004e0920004a0920, 0x55aa20004daa200049aa200045aa20, 0x55ea200049ea200045ea200059aa20, 0x5aaa2000566a20005a4a200059ea20, 0x55cb20004dcb200049cb200045cb20, 0x4e0b20004a0b2000460b200059cb20, 0x5aab2000566b20005a4b2000560b20, 0x55ec20004dec200049ec200045ec20, 0x560c20004e0c20004a0c2000460c20, 0x5aac2000566c20005a4c20005a0c20, 0x460d20004dcd200049cd200045cd20, 0x45ee20005aad2000566d20005a4d20, 0x5aae2000566e20005a4e200049ee20, 0x45462800354628005a502000566f20, 0x4566280059462800554628004d4628, 0x4d86280045862800556628004d6628, 0x45a628005d86280059862800558628, 0x45c628005da6280055a628004da628, 0x5e662800566628004606280045e628, 0x5948280051482800454828005aa628, 0x59682800516828004d682800456828, 0x59882800518828004d882800458828, 0x51a828004da8280045a8280039a828, 0x51c828004dc8280045c8280059a828, 0x4e0828004608280045e8280059c828, 0x45aa28005ec82800526828005a0828, 0x45ea280059aa280051aa28004daa28, 0x526a280059ea280051ea28004dea28, 0x4dcb280045cb28005aaa2800566a28, 0x4e0b2800460b280059cb280051cb28, 0x5aab28005e6b2800566b2800526b28, 0x4e0c2800460c28004dec280045ec28, 0x5aac28005e6c2800566c2800526c28, 0x51cd28004dcd280045cd28005ecc28, 0x4e0d2800460d280059cd280055cd28, 0x45ee28005ecd2800566d2800526d28, 0x5aae28005e6e2800566e2800526e28, 0x5670280052702800566f2800526f28, 0x5547300045473000569328005ab028, 0x5d67300055673000456730005d4730, 0x45a730005d87300055873000458730, 0x55c7300045c730005da7300055a730, 0x5e0730004607300045e730005dc730, 0x55aa300051aa300045aa3000566730, 0x566a300055ea300045ea30005daa30, 0x4dcb300045cb30005aaa3000568a30, 0x460b30005dcb300055cb300051cb30, 0x5e0b3000560b3000520b30004e0b30, 0x5aab3000568b30005e6b3000566b30, 0x5dec300055ec300051ec300045ec30, 0x566c30005e0c3000560c3000460c30, 0x45cd30005aac3000568c30005e6c30, 0x568d30005e6d3000566d300051cd30, 0x5aae3000568e30005e6e3000566e30, 0x55aa380049aa380045aa3800569330, 0x55ea380049ea380045ea38005daa38, 0x49cb380045cb3800566a38005e4a38, 0x460b38005dcb380055cb38004dcb38, 0x5e4b3800560b38004e0b38004a0b38, 0x49ec380045ec38005e6b3800566b38, 0x460c38005dec380055ec38004dec38, 0x5e0c3800560c38004e0c38004a0c38, 0x45cd38005e6c3800566c38005e4c38, 0x5e4d38004a0d3800460d380049cd38, 0x49ee380045ee38005e6d3800566d38, 0x5e4f38005e6e3800566e38005e4e38, 0x5e7038005e5038005e6f3800566f38, 0x59aa400051aa40004daa400045aa40, 0x5e6a400059ea400045ea40005daa40, 0x51cb40004dcb400045cb40005eca40, 0x4e0b4000460b40005dcb400059cb40, 0x5e6b4000526b40005a0b4000520b40, 0x51ec40004dec400045ec40005ecb40, 0x520c40004e0c4000460c400059ec40, 0x5e6c4000526c40005e0c40005a0c40, 0x460d400051cd400045cd40005ecc40, 0x526e400045ee40005e6d4000526d40, 0x5ecf40005e6f40005ece40005e6e40, 0x51aa48004daa480049aa48005ed040, 0x5e4a480051ea480049ea48005daa48, 0x51cb48004dcb480049cb48005e6a48, 0x520b48004e0b48004a0b48005dcb48, 0x5e6b4800526b48005e4b48005e0b48, 0x4a0c48005dec48004dec480049ec48, 0x526c48005e4c48005e0c48004e0c48, 0x51cd48004dcd480049cd48005e6c48, 0x5dee48005e6d4800526d48005e4d48, 0x5e4f48005e6e4800526e48005e4e48, 0x5a4d5000569348005e704800526f48, 0x568d50005e6d5000566d50005e4d50, 0x5e4f50005a4f50005ecd50005aad50, 0x5aaf5000568f50005e6f5000566f50, 0x5a4e5800569350005ed250005ecf50, 0x5e6e5800566e5800526e58005e4e58, 0x5a5058005ece58005aae5800568e58, 0x5e70580056705800527058005e5058, 0x5ed258005ed058005ab05800569058, 0x526f60005e4f60005a4f6000569358, 0x5aaf6000568f60005e6f6000566f60, 0x527060005e5060005a5060005ecf60, 0x5ab06000569060005e706000567060, 0x5a4e6800569360005ed260005ed060, 0x5e6e6800566e6800526e68005e4e68, 0x5e5068005a5068005aae6800568e68, 0x5ed268005ab06800569068005e7068, 0x5aaf7000566f70005e4f7000569368, 0x569378005ed27800569370005ed270, 0xb9062010990620100569380005ed280, 0xb4e220109ca22010b98820109946201, 0xa48a3010a1ca3010b5083010bd22201, 0x920c4010b50e3010b4ce3010ac8a301, 0xbd504010bd104010b50c4010a20c401, 0x9c906010aa506010bd0e5010b24e501, 0xb4e29010bd107010b2507010a490601, 0x628831105a883110bd629010b522901, 0x6ac8311062c83110828831107288311, 0x7b483110730831106b0831107ac8311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x9ad4311062d43110730a31106b0a311, 0x6b1631109c1431109b9431109b14311, 0x9b5831109bd631109b5631109b16311, 0x628c41105a8c41109bda31109b98311, 0x6acc411062cc4110828c4110728c411, 0x7b4c4110730c41106b0c41107acc411, 0xbb14411073144110bad4411062d4411, 0x6b164110bc144110bb9441108394411, 0xbbd64110bb5641107b564110bb16411, 0x62d45110bc1c4110bb984110bb58411, 0xbb945110bb14511073145110bad4511, 0xbb565110bb1651106b165110bc14511, 0x62d46110bb985110bb585110bbd6511, 0x839461109b146110731461109ad4611, 0x9b1661106b1661109c1461109b94611, 0x9b9861109bd661109b5661107b56611, 0x73144190b2d44190aad4419062d4419, 0xa394419083944190ab144190a314419, 0xac144190a4144190b3944190ab94419, 0xb3164190ab164190a31641906b16419, 0xb3564190ab564190a35641907b56419, 0xb3584190ab584190abd64190a3d6419, 0xabda4190b3984190ab984190a398419, 0x728e5190628e51905a8e5190b3da419, 0x7ace51906ace519062ce5190828e519, 0x83ce5190838e5190730e51906b0e519, 0x931451907314519092d4519062d4519, 0x6b16519094145190939451908394519, 0x93d65190935651907b5651909316519, 0x941c519093da5190939851909358519, 0x73147190b2d471909ad4719062d4719, 0x83947190b3147190a31471909b14719, 0x9c147190b3947190a39471909b94719, 0xa31671909b1671906b167190b414719, 0x9bd67190b35671907b567190b316719, 0xb3587190a35871909b587190b3d6719, 0xa41c7190b3da7190b3987190a398719, 0x72906210629062105a9062109c1e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0xa314621073146210b2d4621062d4621, 0x6b166210b3946210a39462108394621, 0xa35662107b566210b3166210a316621, 0xb3986210a3986210a3586210a3d6621, 0x62d48210b41c6210a41c6210a3da621, 0xa314821073148210bad48210aad4821, 0xa394821083948210bb148210ab14821, 0xac148210a4148210bb948210ab94821, 0xab168210a31682106b168210bc14821, 0xbb568210ab5682107b568210bb16821, 0xab588210bbd68210abd68210a3d6821, 0x5a927290bb988210ab988210a398821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x73147290bad4729062d4729083d2729, 0xa394729083947290bb147290a314729, 0xbb167290a31672906b167290a414729, 0xa3587290bbd67290a3d67290a356729, 0xaad4929062d49290a41c7290a398729, 0xab94929083949290ab1492907314929, 0xab589290ab569290ab1692906b16929, 0x72928310629283105a928310ab98929, 0x7ad283106ad2831062d283108292831, 0x62d4831083928310731283106b12831, 0x83948310931483107314831092d4831, 0x931683106b168310941483109394831, 0x9358831093d68310935683107b56831, 0x62d49310941e8310941c83109398831, 0x83949310b314931073149310b2d4931, 0xb3569310b31693106b169310b394931, 0x629283905a928390b3989310b358931, 0x6ad2839062d28390829283907292839, 0x7b528390731283906b1283907ad2839, 0x9ad4839062d4839083d283908392839, 0xa31483909b14839073148390bad4839, 0xbb948390a39483909b9483908394839, 0x9b1683906b168390bc1483909c14839, 0x9bd683907b568390bb168390a316839, 0x9b988390a3588390bbd68390a3d6839, 0xbc1c8390a41c8390bb988390a398839, 0x73149390b2d4939062d49390a41e839, 0xb31693906b169390b3949390b314939, 0xb3989390b3589390b3d69390b356939, 0xaad4941062d49410b41c9390b3da939, 0xab94941083949410ab1494107314941, 0xab569410ab1694106b169410ac14941, 0x410820ab989410ab589410abd6941, 0x61082000590820005108200049082, 0x4c0820006b8820004b88200069082, 0x65082000648820005c08200054082, 0x521020004a102000421020006d882, 0x4b9020006a102000621020005a102, 0x541020004c1020006b90200063902, 0x6d10200065102000649020005c102, 0x532020004b202000432020006d902, 0x4ba020006b202000632020005b202, 0x5c202000542020004c2020006ba02, 0x6da020006d2020006520200064a02, 0x543020004c3020006bb020004bb02, 0x6d3020006530200064b020005c302, 0x64b82000543820004c3820006db02, 0x4190a0006db820006d38200065382, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0004c10a0006990a, 0x6d90a0006d10a0006510a0006490a, 0x5a98a0005298a0004a98a0004298a, 0x5418a0004c18a0006a98a0006298a, 0x6d18a0006518a0006498a0005c18a, 0x5c28a0005428a0004c28a0006d98a, 0x6da8a0006d28a0006528a00064a8a, 0x64b8a0005c38a0005438a0004c38a, 0x4b9920006db8a0006d38a0006538a, 0x541920004c192000639920005b992, 0x6d19200065192000649920005c192, 0x5c212000542120005ba120006d992, 0x6da120006d2120006521200064a12, 0x64b920005c392000543920004c392, 0x5c29a0006db920006d39200065392, 0x4c39a0006da9a0006d29a0006529a, 0x6539a00064b9a0005c39a0005439a, 0x543220004c3220006db9a0006d39a, 0x6db220006d322000653220005c322, 0x64ba20005c3a2000543a20004c3a2, 0x4c32a0006dba20006d3a2000653a2, 0x6d32a0006532a00064b2a0005432a, 0x5c3aa000543aa0004c3aa0006db2a, 0x6dbaa0006d3aa000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0xdf400000de40000006400000054, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0400000ef400000e64, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xff400000fec00000fdc00000fd4, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10b4000010ac000010a400001094, 0x10dc000010d4000010c4000010bc, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x121c000012140000114c0000113c, 0x123c000012340000122c00001224, 0x125c000012540000124c00001244, 0x132c000013240000127400001264, 0x1354000013440000133c00001334, 0x23d0000031d000000ee0000015d, 0x33d0000011e0000010d000003fe, 0x2b6]
private def sub_c_0_0 : List Nat := [0xa0600281d53aa342a81800a0340281d09a0600281d53aa342281800aab54a83d03001406a9d06a02002aa502a0341680800aa940a80d04a02002aa501a0740800551a014068150100154680501a02002a8d00a000028e55a, 0x5ccb5169849092001735565a8128250000b20dd732e6000b52ac55606e0dc005035a8b4c2c859000212a92d45a800281ad3a1b40c00084aa4b4d698005ab5584208400154aabad55aa00281d52aab43281800a0740280d0b, 0x59eb3c000be108b45688005a0ba1750be17c00282505a0c001732d016341400123aaeb416800009448d70504000b7281aea24648c00283aaaba9750005d2ba141a83000166aaae85d00002cd555d2ba400049ab2b716e000, 0xa12b4e81d16a1200284d52aab45684800a1354680d14a1200284d53a0144e84800a1340aaa512a1200284d02aa944684800a1354e80510a1200280d51a1343e84800aab54a8750900141a83d08000b45678fca0e0005f084, 0xa1c0016ad56ab00d81b000094a0d71ae300048eabad25a400167ae85d249092000a0c4be8680059e4bc97800a154256cd0c001426acd1ba120016e50ba1346a848005b94268cd0b00142824d09a3142400049a1345e85000, 0xa24002ac21b43534e88800a0554e802d5382411c9b0c07f440002d3a16b72a9d02a7f1c26882f20a705864d2001346692b69a20002c8375c2b84002e310f43c00049ab249091ad25c740aa8ad05cc0dc1b2e55be09458adb, 0x99b3401790556cc32699c2a2600248491527244002d4aac2f81bacf0935649184a248b85732d1a035441b2d3a16b72ac2e310e190642da5b67348909718eb91702dda7f23e6918730c26e882e2a2333417a1920b34d861c2, 0x5aeb884b8c72c6b7a9fd41a2b4583705007b14cb18005a2b3eaa500506ba47e3151dc4f17d3ee16b4580053fa851868a80017c0deac2cf5c648c251245c2b99688365b4b6c890975c0b74c39865c5450002d3a16b72ac2e3, 0xdb2726880099d346670005c754680d1292226c43d0e2c7440b18005d0b4d6e50b093565682e6246b441b2e35a4492ab2e95aaa0c2551210f44d5ba7499f34c1790556c8658645c8da238f6d1c5c94504c0b15c0b7cc324b, 0xa01406a8d58aacb996a50b5a6ba02caea5a142685502aa8b6c4c50e5ae09d721f95bc2c5701c1208e4d861751440c02002f8b91c806a7581e2ce68d1693834c9e36d6165728b8005b848eabaa4274c5a8b000aacb4d6a06f, 0x6c0dd682d25b6262872d704eb90fcade162b806993c5df46c002a5a7346800536a6f46400502aa7400924ce382411d0518000b8ea8d01a252444dd1c10e58e674d2a2ea4e8b80009448d70ad1ab21257192406c0dd69553, 0xaab1715b55b000b56aa500aaf405752d0a05545c983fa6e3b97d32b13e2daa9089aaa00024d595d4ba16e123a7efc9fea618d6a563b29d26f231dea48aa40028155161ebbc44d3700012891d545c340568ae6ab212571924, 0x10940a80d510935656e53fa834568cd1a7260fe9bd5560aad84489f8b8ff49d55e0014d946d5d0014664bd3b50d4f24ad5c0000dd68036aa8b8680ae6ab212568ad25ab55a8739307f4fea0d155ae09d7216c5b62c43751b, 0xa3421e89491136410e0b931445d6872d704eb90fcd185b62616f16c39a2c68e55bab8ade4aa86949575090c6abc0f5c455f7fa4009d4348b92c522a45000b8e80d5110e26dc955f001546a9d0217c224df3887100016a8be, 0xa01439c983f2644e9cfc5c126bcc1907e0cb20a3d555088ad15aa4976f3fe1490e868002815515a4b417189212824e758930004901bad05a40d970ad1aa940971d51a0355aac2d5093566a9d005b8b9a8b863a7f5068ad19, 0x5c14728cd1a48b19a2c434ab81ba8dd378b84c9cf8935e61fa4147a088925db93626e4e67d937000b56ab2d35a94fea0d15a3346a8739307f2468e2b792aa1a1a5370dc1b65245cabaab258c34000b7285ad45a6b5573553, 0xaa740281adc0b20dc8013a22f0fc9c80009448c920375a0b4aac0365c2b46ac849aa940aa9ae3aa3406ab2d35a8b55735005b821e89491136410e0b931445d6872d704eb90fcd170c74601fd3fa83454152db130b78b60b1, 0x7e5d4511370062cd22c588c0a9535999610ade3946756ca5a1a4825921f8a932226e0029fc7f86800141d565d0ba45f08459f25df705c1829d1842f229cc2000553a04ba56aad35a81641b93973b4dcdf0500db0fd22800, 0xab155a85ad30600be67a45000128920375a5562ab0365c2b9aac8495c740aa9d005ab55280d515d4b41742e95a2b4d6a2dc24755c43d0e5ae09d721f9a2e18e8c53fa83454152db130b7858ae037544a4889ba3870482393, 0x5bc5b0e68b1a252444dd1c56e70a66cd056d1fe8dc5992b57aada8607b292aea1218cab1c44b17fa1b6af000a34a5a8cc67a3600169ad45b848eabc34904b243f1526451fc002d1ab0b8cd097799b341c9ab638534d84000, 0x3f345c31d18a7f5068aadb13144a4889ba3957a67cd356c9ce6853c3db03c59803a3356e8d53bab6002a892406eb416955606d55170d015a2b9971ad5ab0126acad35a84dc43d0e5ae09d721f9a2e18e8c53fa834556d898, 0xa169169fd41a2ab824889ba3933e69ab64e68644745c8d4e4e078b30074668d55c0dc4f14d30f98c75dcf9528ecabd0ac8c85c92217000aa20deab2d506d55170d015a2b9aac8495c740d690595d4b409b887a1cb5c13ae4, 0x26ec208290699e418005512480dd682d2ab15596a836aa8b8680ad15cd56424ae326e91443d0e5ae09d721f9a2e18e8c02a5b62616f0b1a252444db08ab70b95b8df9a0c2000551a0212891d035a4165752d05ab55a812dc, 0x5c04496d0985bd1fe8dc5992aa198455560a5b044b3861000171d565ab56024d595a6b5043d0e0dc0f65255d42431956388962ff436b0800154e8050b5b841082ccd99eadc9b80006e0d9682e624612a85adcab0b6c58ae0, 0x2b86f9b041730496e0ec544da5edf6a6d0002f842502aa2c159c08985c002ab2d55c2b9a80ae324612aac2cf06eb40920be5a4b468155110821e894911364184b8c7a304dce139356f340bc4cd56c1e06f53fa834568e50e, 0x554fea0d15a39336681786102c56d1cd4db46a8dd198f0a7a43c8a55c9b4002e3aacba56ad585a6b5024d59aa354e81501aa8ba14184aa06b45721c210f43a2cc9550d0b83705007b292aea1218cab258cf50daff657089, 0xa0354574cc6a6ec148009f16b05e8b8005d2b56a9d020a00f5f941737d3180053fa834568d51ba331e23946f53d21e452ae610002ab2d5aa340570ad05cc0dc5f5585c621e894911364184b8c7a304dce13930f03795b963, 0x4a25ed294dd6d82fd090008b92c55655b000212aa500a05406a8ae9ab0b8c25049ab20dc5f2835a4b4168ae65c24902cadc92a25e9bb0585c3b86908913e2d4e696b8a8ff56d3ef130594beade8284eaaa80017c212a9d00, 0x5d2b5541ad35a940aaa2e3ab0b3c24d5924612968d5110e4184b8c7a304dcb182aa7f5068ad1292226e8e50e56e3783c1c27269b4bab088b3255435174b75543705007b2922a55d42431aad86d7fa224ae38839a449722e0, 0x343554bad5eac000168acfa055507895f7275780050b5a20da67cd343268d71555000b56ab0be1094fea0d15611166ae06e1a4c168b8005ab54e8113707e915c99c1710002815515a4b4051b9311623a69a6d00140574556, 0x13efc8830005c754680ad5aacba9680c7a7f5068ac9113747043d0eac3588374c6ab82cc01d61001552802ef5f43bab10005c740a80d515d2ba9680c7a7f5068ac91137470438d211227c5ad5c7e400c59d61000b4680d54, 0xa0226eb180006e0da48a121912496d8c7a240001b836922321492db91e31d090005c7562ab2e85d2ba968502a0354443d0ea252468e09b20c25c63d3fa31504b1d150544dd0926d71145eb0561a349ae8c80316731ab1089, 0x112e49febf21dc402a18b3acb59ab3803836f40321752f0cc268160496b92b38005d0ba56a5565d540d6e123aaf4fd3a5170c91bd3991963159c00519ab946ab3000a7f5163856500140281501aa83b8ae171abf59000551, 0x6330539b2baa5548002d1a16b4d755035b848eabb24312f79950319829cc8cb18ad2001742e95a29d0d0bd0ad000171ae9a05546a9d005d4b416a556a03551732e15a2126ac90610f43863d3fa8323e8ad1c136280690b5, 0xad40025046b5315a4002e35a5552a8d01a0154c24d595b8b41732e1ab155968d0b5a6baa81d579234704db922003b813ae42d87369fd417fb456a1917275595f945c16600e8cd1aad1256182862f0f42b482a7ac625ef32a, 0x8e44609d9337e42ceb4d6a3ece5186d6c56c57e66d6d000b5173551a0355284d0aa16b4c22c598cef42b5c6f939502a12969d2328bf3626e40cab60005d540d6e123aae9cc8cb18ad6002ab9235ccb523db1a774ad422c7a, 0x5a0ba167923aae41843d0eaceb5d6d8271302c4642e49227e4b651c136b784489f7243b88055252618d9856d2c07b5958b67e4f405991a6315480004a24754680d00aa6ba167aea5a0b4a8155413e225c91001dcb8233c59, 0xace00281501aa2126acd1c1362244fbfdadc0016ad5606e0d968d015c3551682e60935649184a5c6b3c43d0e0c631d6badb04e2c5722e03d851d865670000dc1b2e15cc126acae324940a80d51aa954e802d5aacb45692ea, 0x7def79950d2062b6e6d0981a6711fbc1408610c00502aa8b4685ad3a1342aa8b30ad73363795fa32c928d49550c625ef32a063369b88bfae0001732e1a035520dbd02f05d66856f000b8c43ab7acf4fe2d565a8350eb748f, 0xa0140d6e2ea5a15616a5565d0b9970d01aa954ab390610f4fea0c8fa2b4704dd6e11227dc90ee20045df90b3adf5c01506484600d844954b610cbc1759a15c0002d150742d6983706cb4968553a04165732d450cf58c8989, 0xaa559eb82930c631e33c595aeb6c13898162321722e09231c8fcd1c136b784489fae2521c93301dc4cc8c3177e55bc59d6b631336b515f3ece50228449d2328bf3626e40caa9000a0554e801be200c2eb88005c740aa8d53, 0x2b95bdaf56b1e1336b80005d0b3e81554a003b88c35eadf5ae6695f1e0c32b80005a8b56ab0640c6c22b3800aac0dc1b2d15c2126ac84a5c6492802e859eba968123aaf409692e65a8b56a8d01aa94268550b5a641843d0e, 0xaa4c16b390610f43ab8d702e2d7ab929318eb5d6d827130321724723f2b787930c63057d5b4cdae00001b8beab0b8c24d59a1d4fd845411914556d23f39ab92b90001082f891d575d4ba281554a00c16b8d7062cc5585a6c, 0x8e519d82c6f28cc56b11182665e18bbb308a1123d4e955c8da43bf2270774ec3a13ba00168acfa055507795c6175cc0003606f5c28e49192432063adbae0000420be06e0d9732d1a02b4968049ab2b8c922e124755e81554, 0x162321724723f2b78ee9781e55d18a93362eecc2284446d3a4ee800ab212571d585ccb8685d005d0b3e815545d540d692e439a5e079427760c31008ee23057eb7bf299a9ccf1432ae8000420be5b8ba170ae65a8b5680acf, 0x1914556dd1a4d746c4bd19adefca1a4678de4658a93362ee883f1d79d2774002eaaa22105f03706cb46aa2d25a0126acae3248b8567ae65a8b5680906aa4c16b3887ae084a8e571ae6d784d8b3a1ca4c63c675aeb6c13898, 0xae15d000501a008d898bb3ae00029081d03a002a8d534252f45f9fa704848005581827f1c12120002f8422ea5a1406a883706cba174ae3a06b71679245a6b528155220c21d82d67ae02cd0951c1375c6b99dda7ec22b9541, 0x882260588b35bcb800193cacd5d4002e35a2b3e815543bb54883087ae35d18ab0b1e2571af574000b8e802cfa0555024d595a20da80d5120c21e870ee6bc3c5861602beb9267186496add6b8c7a7f23e8e89ba3e8480ec23, 0x5a8b56ab501aa2b4567d53a00776a910610f5d0150640c72468e89ba3f5917d0f15de402bad5e03b08eb81dd000b4570849ab356171ae85d22f82c8375a4b99752d024848c2553fa83454bb1785c91ce2e1cd3f29d15bada, 0xabd5d0af975727578002e3aa340568d12a394768f89b20c21cbb55e99c0755bd7042508eaf0005a2b3eaa5001e23c2ba575000b4d6a4cd9a01deba000a0354574ad5a7f5068ad1c13f5b85ad43aca14c1fc1baa400171d58, 0x24755d6ad01aa943843906a25470ee864ae23216d8c7aa4b68e6ae41375d6af316aec0fcbacceabc0005f2cfab012891ae6a055501bad35a955abaada224b81d839348257dc28770f333ebb0005c754681501aa94484d887, 0x550991b577000b8ea8d015a80dc1b2ea5a140aaa2e95ab55a8951c3bb5904d90610f438320c8ae2b6c63d526bd5d6af0b3aece4cafcce0a61e20c212abc0016ad01aa80fcbacceaec002a88beab15642483606f5596a2e3, 0xaac0da8951c3bb4768f89b20c21e87575aece4cafcce03b5d0d08785ae31ebbd5242484800551a0354e80512a394768f81d1364190942346d099d990942400171d51a05402a9d58aad4068909ba38418439be2015c501d5f, 0x3d2ffc290777e71ce2e46a1661e11c803aa559a133b753242a73d7800140824d59a06ba96850b5b956171d3fa83455ce9e972b00890bf51675491c426767000851c89cf5e00043490520d64d52000b8ea8d01a0555168ad5, 0xaacb55732d4abd44a8e1dd10f43ab8863af00fc20473af0002a8d53ab0b8e80d00a04126acd035a6b51752d05ab5597350b5b944a8e087ae218e9fd41a2a0a8df100abf578eed1da3e26c8350eaef4841101d4775e0a0b95, 0x7172b654a795887ee23d7c0015601b0c7510304fe38b71600171ad23d87b65057b000ba56ad565d4b41742cf5a54382983f0f0f41fe0b6231166319ed1a7282bd000a06b7174ad5a7f506b7515a8645eb2bd00a75e4002e3, 0x137166124634ea4e86a45d7c15b900d7d001562aa2e15a356424836a0554680ae35b8b41742cf5ccb5175503a161641b887a2426daf51c11227ebca9318eb6e872d704eb92bd1cd7a045c5b118add166124631a75edfe040, 0x3bb579095786bc2244fb92af2a4c63ad75b609c58ae45c15eabe57d230fc859d7e0f210211b8b27725cee8005a0ba97445c8e43513ac5dafc002a8d01ab0b46ac8495c6491692ea5d0b716850b130b90fcade2d87368e09f, 0x660b5d6d8631494fe683fdad045ebd000a05406a888b144ff04580042557abc0005c6b496808d11d34eaf000aa340845a12000b8e8155106e0d968d015c355024d59246129742ea5a1559732d459f44a8e56413641843d0e, 0x262b6dea09819047c8f40f8b91aa008b3a7eec949a9b8ef1ed5957f001406aa5002fc3d9ca57d00140aa99beaf800171d51a0354e8003706cb56ab2e609356681adc3bb44a8e56413641843d0e72422c804ceabcff01f8a3, 0x246b56ab5035a6ba45c51213621e8703f1462956d89819103e2e46a166115d9332548a6c3184c8c320d3258000154680ae3aa74001b8365a4ba167d035b816424d595d4b40918b810f4484dd7da3841a873fe72828c52909, 0xa0554e802e859f40d6e558aacb4091d575d477667512a394768f81daf475e69ccf56d342bfd64170418df3d010e26ebe909262f508f91eb0108df982a166c5932c7b55eaca6fcdf000b8ea8d0106e0d9690595d4b41732d4, 0x5a2a0c150640c6131eb541aa400e8ad66322a65f8d81000b8eac2d45ab5582c8375d4b417490610f6018682a0c818e20d3fa822ce8ad524c9600005035a6b996a2d506e0da8705608a1123543419031d6dd8000154680ae3, 0x9a137cd08f15ae9b66f800aa740aa8d015d4b41732d4ab15582ca835c6b8667cd356d340ee8b810f4484dd1ca3b47c0ed7a3af5f6671beac8419e857f9bf602073d416760586845067059f896d9be002ac2d45ab55a81ad3, 0x5421c3c8df5b4b6ce6a0218e37999d3fa8316ab291aa8706e3026b8b4002805541e160400556ab00aac0000aa34045157f0000dc1b1dd99d37c6f2b75b73406fcdf000b8ea8d015a2b3c1b4ce3bb4484d887a1d34e67ab6, 0xa02b86aa2d009356571ad224955c91ae65a94484dd0eb04a4c63ad75b609c4c0b11903817245d8d67e4f12de8c6a6e3d145546c6dde84828a0029fc748e0adac1000aa34056a55617c0dc1b2e3ab021167ae85d34484dc23, 0xba9742e9a06b701b8365a340570d545a0b9a85849ab2b4a118b37e69d05b9195aeb6dff8271634fd00ae45270c8f1459b06002a8d015c6ba9685035b8ba167887a2426dc9945166fcc5c11923402ca2800aa20dc1b2d1, 0x7e25b4c93a305400171d51a02126acd0b06d4484dc2310f439ffc94a7e7ec63bde85eb5cbe585000b8573554a025f0bd17d9b85f0002e85aaba41b2e65a340570d54093565692740a62deb5ad77fe09e9fae452678a2cd84, 0x7feb6e9f8c7054002aa502aa3405695035d4b4d6e2e65a8b56a9d00ab155941ae35c2776bd4df14441a8951c37c26e1182a10ee4e2d1451e1592875838bb1acedbfeb0906d35265b0a1dca3324664114224e9afaf5084833, 0x166000922de5bc00167ae8234468002e33f27e400559092b91720005a0b484c3ff00155170d015a2b98138270000d81badb37c0001b2d728a002ac8497fe288002e3aa340568049ab20dc1b1dd9be28a8909b10e0a95b0e0, 0x11733aaf3fc07e28d982d70c74fd6d8a4add3408bd6810e0016e5032324640002a9bf43e895633bb5fdc9d8120d472bd57c847602b250e1456169fa9318e514df0277fe3217245c8e47e48d2de7e745859c5a000b41750b3, 0x8f6ac951c8a62c002ab92362cb6c002cf28e51c00512ac708e870c13f8d7e1797c5ae002ac1fc3f800171d5839a734002d137426c002e3a05406a8d53a00b56ab03706cb9a81adc3bb44a8e56413641843d0e11227dc9100, 0x37c26c13bffa0a321725048b91a8e69f95bd4596bb165274fea94614c89ae1814792ea6a2bbf1303184002e15cc604c0800506fc5f8800094a0e2bc57000ba57426b4d600174a644c80023545c8e451e4ba9a278b6d4dccc, 0xa83456828c8a0917235552a0ea69324577e2606c280017c0dd6d5840015610158300045d352dbabc00281aea4d49a8002dca0645c8b800a1f44ab19dd9bf5fdc9c5a232fcc59d1caf55f08341b05560611d8010f59287145, 0xa614c005002624c400502aa671e2d000a0475ceb800a028d91b000a25472bd57c3bb58c8350f9bf5fe11b93b016041545a232fce0d8b38c231e9fd41a2a9aeaf460b07612c28c81bd1cc15000a7f5068ad66b0b6140053f, 0xa0aee93fc775655e8a1bbd477614005014768ec0012377aef4002cf28650c004fe9feb3abd0005d0ba93fa7f00048ddd3ba00021198b31000a4ec1d85b0937c002d45a61dc3b80059eba08c1180015596a8788c20016aae9, 0xb10002aa5022d05a00005981f03c002e95d09d2c38005cc290520005aa0fec30003bb5e015512a394768f81d46d33ab256320d43ebbb937fc75e2d426b00c2d98131ae814e30d757e6f420fcd399e2cc8c0779becc4e6d84, 0x3b88ee00316001408ee1dc001550c4188000b90e6d8a3ae5a22d3307a90a831a7eaa562c002e95d09f93f000aacb5431863000b90e6b94afb625ea42a23f628002cf5d047c8f800a0154c84d89000b4e8184c098000b457d, 0x166514bb827b0c0aa8951ca3b47c0ea36ac641ac5d8062cc318b000a1e776bc4cea1d614519be7fe320524d0b0f03c5994504eb90fcadea0b410bbd8605544a8e51da3e0751b087ac958ec0330648c58eb8c13f8d7cc401f, 0x2a4eeac6800a06ba93ea7d0014e69d53a000e5200952b180016e1522a4002ac8498030040050f3bb5e26750eb0a28cdf3ff1902926858781f44a8e53f098a4eb8b1662c002879ddaf133a875851466f9ff8c8149342c3c0f, 0xa3f58c8350fa1d3380ea36b0b6185194537c09cbbbffa0a320522e4a09172354d03f2adec3ade9a733e9e40f1676218b58c3af169983d4b0018ec5d41a334569d53b278e76c6c7655e50a463bd47ac58002dc2845080027d, 0x8e71866f800b00c2de83d423162e82d8439b60d98d8c0004609d5047744f132a7f00d175325525271663bab2af450ddea3bb16001752654ca0016e13a274000298b823246806585000b41750b8170000eed7805544a8e51d, 0x3f27d56f438234fcde83d4166462c5c63aee001719f53ea002ab2d40f21e400512a38776bc316aff58e87bfe3ae41a2d426b00c2c98b30aef621c9d810555922e5857e6f4059918b1937d989cd3f36116f3ff9be00149cdf, 0xa1eff81551c20d438ebc5a84d602bb8c8b086f8e6d8318eb9198d3fa828fe8ad7700144a8e1ddaf0c5abfd63a1eff8eb9068b509ac030b262cc2bbd8872760415564a1d37c3b8791453229fa9318e514df0277ff415721cd, 0xb40700e0000e4e9082204348e92a3b28349ddbb95a524288f1dc84d07ec01196162889952baee0016e1322640016e50323c478002dca1642885000a00504a0800aef39a738009cd39673aca9cc000eed7862d5fe89563, 0x7fd39ebb9d78b509ac04dfb086f8e6d8318eb9198d3fa828fe8acdf00144a8e50f20d58e8ed1f3bb5e015316aff39ebbbfe3af16a135806164c598588727606828c89be1dc3c8e0b0afcdea0b34faeea6f80023414c05d85, 0x7a045c150008b91a91cd8c000b991ca390014fea08a2a2a4651c3f3aa42cec5800a254711b50eb086f8890c7a094fea0d154713a6752569ce001732564ac00167d58224448001dd62d5febc02aa254728ed1fac641a87d0e, 0x28c002a052ba84774002d45cc0f81f0005aa0f41e800aa34044f89f00144a8e51da3f592b1906a1f438eed78054c5abfb93b0337d1b52104408691d2547650693b95a52772738c8b1618eb8b306176303b8791c028ac2d2b, 0xda1b4000c87fe0aa8951ca3b47eb256320d43e8709f07a0f91b58c8c948411021a474940e86318f49ca2d2904eb90fcade3bac59c9b0c08137c002d45cc10020000b0251851458afe0b5af316000b4e8582d05a0016e146, 0xa0f1723906d0de3c48d1477fb18207bee3c42cc8c3b2b1600091bb2764001691e23c400141bee7dc00167ad11e23c4005565a81bc37800ac7471c9b0cb0d5d8204ce8b95fc36d6e7fad7abe58500156424bfd7fa0016a2d3, 0x4648d30892b1bd4355c949576add8d000b55748500a0002ab2d50dc1b8000c8a0affc15512a39592b1906a1f4394986318e51413ae43f2b7ac2d8b1e451a2c46f05a13c8d3d0b1600169d0309e13c002e11e43c800504, 0x158e8e56e7fb162be3d06bc9cc5245d8d71723529bb1e00281aea4e69cc001782eb1ce682b7b1c002aa5012ea5d4002e15cc5e0bc000a834542858d7fb162be1197a15bc78d8d0015068a8500dc1b416d8d7a15bc78d8d, 0x112002be10072563c00500aa640080000a0b412838c805544a8e564ac641a87d0eb175068a86e0a1635c9d85b0131859803a3359a9cd8eb1e0b6a1bd6acaade4aa86b20625f7d8b000a0df7bef000b44c4989000ba12dd90, 0x725650002cf2764ec002e33c2784002938b91c8379479a325ea2a88a8d64eca000a912a2c9800b1ee4d86586aec1026745cafe1b437b5eb222246a0507240188c592000b406a0d4000f41af089afcfc859d9100154681089, 0xb2963de81192351ca2cccd2916564bd6c112d796b8a4ad800282459b2b19e3958f72422dfe3f2266d78200b3ad35b2b53323ed5b0002d23ec7d8002cf2664cc001e1276e4aca80052614027d44b28520a34d193918cf093b, 0x166e51dd1f65ae001af2d7148b5c000c87fe0aa8951cac958c8350fa1d37ec5d3f52618c6394504eb90fcadeb255b0788f28e537c0050fa2558c150c8a0b4126fd8ba7f502870c728a09d723ff3f2b788351cac8a4c31d92, 0x815b0004dfa0b410643ff05544a8e564ac641a87d0eb1763e9fd4052618c63d9228a09d721f95bd6516b8f1234f416b8007ff43813ae43f2b7a87d12a3958ec7d05a08322b21068e5166339481e56564bad7112e49f9133, 0x28a09d721f95bd5b0a40f228cc5a37c67a8150a4e36d52e290704cc7fc7d96b800a0b410a40f228c46a67b16a8150a4e36d9360b8520e0ad0fcd360b38bac58002e85d49b136000aad5601702e00142a84b6d6da001c9b0c, 0x15596a0640c80028e563a7f5068a83db1e1403758d610e4ec2c59ab9256c058e50d319eb590322625f7b16000b44c8991000b8c4b8970000aa8951cac958c8350fa1cffe828c8a0937d6b89f07a0fa2e46452618c63c63, 0x18eb929fd41a2a1401ed8f62d615c9ba0496b5c000f1234f42c2800a3958e9fd41a2a0f6c78500dd5bd8b0649be466668a28de5d68cd83a73319eb495b20648c4a867dec58002e132464800393618e82c34df000491d03a0, 0x92a644c4a86b20fbeca000ad71983293262f650002d30ca194005877a106cb01765c962c002d12ec5d8002d12c05800053fa83456675652bf50daf56e62c002aa5022be57c0002aa25472b256320d43e872d7b086f8e6897, 0xb2d342669ee56d34eca0005c67b8f7000b1f4fea0d150a057c0ecd099a5e211bb0b004c6b5b17166199f93a23af65800124744e88002d50cc1980053fa834542851cac763eb786e6bc226b73927e42ceca5800c959deb003, 0x630c6000053b1e09d722b6ad62ce0bbf2112789af4992ee30e193823fb0c8002d018630c0050fa25472b1d8f5af5e2b2106abeec0449786bd57c002d15a45b0b6000a394768fd63a7f5068a85007b63d8b58bade14eca15f, 0x8a11274b55b2d5a8001246aad5400053b1e09d7243299a57daf089724fc8998b362ec62b51f6728114224e9b11659b13720650c8002d3a160c819000a15425b937200154465596000b5422044000b517304508a002ab923, 0x16606d5f0000d9c238400143a87906a25472b202a5af5e2ca2938cf164639be1911ca82d0428a09d72063ac763ecad5f2304ceb7c3299c57daf0897e42ceb50400f308e4bb8b864000a28275c86fa82b176315a8fb394, 0xac71ca2cc678640f41f43aaf80b4170094d8a62af8b3ad51ae190005311ed502b59155a80009f8cf1663914504eb90e69bea0affdaf3842be5dc0ed7499b09d1b2b6766c62c491f166fd0eb9f6abf0e9364991867f5c143a, 0x163daf089a0afcac88b3630ed82059700048ddb3b60005144d89f07a0f9af4632000b41734a01361d363ee8740009234a694001691ed3da001719ec3d80028750f20d44a8e564054b5ebc59418e6f8643ff0c6a4e8ed1f, 0x1e363daf585112140278b6724460038060df0e8002d7af00aa8951cac958c8350fa1d6514986318e514df027190b90e696c8647b0f696087563daf08972565c2791816d5ba1245d7c080619000a16805008005a0ba85b0b6, 0xa8345632000864b5ebc02aa25472b256320d43e870f187427c1e83e6bc0b41700900b1906458439a83972514874002190f1a2547287906ac7590152d7af10e84fb5e05adb48057c07d4381ec648b831ca31be73cffe32000, 0xc631ca29be04effe828c8b22b92821f95bc5224bd6d08014e11b8b7160021d4325af5e28951cac958e87d0e8c8a4c6394537c09dffd05190b92821f95bd45639515001166320f228c52237d40a84db64e09fb2b4540053f, 0x233334afb5e112e49f90b37174febcc6f8cd162c6d190ca4c83253961ac6a4a89352aa1984cad5784180008417cc2584800aae48d8d31a00143e8951cac74381551507b63c835645af5e21d4320a15bc8cccd2bed7837293, 0x612e2e19000a08b7e83912a19611ffade3f20957214530ce2c002d130c618005515a140971ad204a09400123248b7d6f800a0ac2400508a194da869065ae0028750f20d44a8e563ac80a96bd788650ea8a86e0a00f6c7d6f, 0x13609e8650eb2e002855095b0b600059491d65647000a6ca4eca800a7f23eca000aa3408428850014768fd910011ae2ea98b1a001680c9af20017309d13a002452b4545172b6800a0c4eeb2000612b7e8a800a6d4e21d000, 0x9632c95459d001192a0544b352a2c9a84a8d2ae68d9c00119230540a8966a2ccaf95caa2cd800937516cd000a01550770ee001402aa0ec1d80007e8fe91d664002dca163f87f000a0154c7e8fd0007e44bae45b165ecc000, 0xf8000420be600c00002d45a6188310000a1192ced368b3182cdd40a896695bc5b0df18d45cb1964aa2cf0008c8a4e2cc60a81512cd2b7b3b18e6886fa8d25ec9a88b3a00232293b3716630540a896695bd9c51125c37a8b, 0x94a0e2744e00140d752794f2000bad29afebead0000b0d49172ae43f34a400559092b957280049892d6fd2400148691524a4400293529a4f49c0007c58b29d8328417f36ecf800aa22fc5f8001082f9833060015596a87c, 0xa6d18149493a3b47e2cab78eb66d458628c8776c3d9e550aaa51cf69662d980563b3f49e914bd9bd6826d27958913a6d8b2b42b62cf80056f61c4d9a135afc2d0800506fc1f80005a26b4d68005a2684d08005d22c859000, 0x432002ac84980901000502aa6704e08005ccb84c398700155d92b2500140aa99bb3760022cb317f87b6d2800094a0e2b5a40005d694d24648b90ac1ed66168c00554a04560ac000a6d1655bd87601682b18b289d688004b5, 0x9274768fd9f9453d693d22b44b16544dc50967c005368b2ade3ac93b0f67a5acbd9bd3693cac49b9684a2da211227c5b5a3b49698b722f64ab7cc3da20015528096e2dc002d2958376c961198738309602219b4c00285a19, 0x5a742c148290014da302608b2adec3d9e56d33e4a28594c2d9805a0ac713ad100093331551abb9e328963ac700125253aa657736a915279eb3d95448d00140d752604c00023ac8d56aad400464a6d180eed9b96a1894928b]
private def sub_c_0_1 : List Nat := [0xa4569800464a8cadac9cc551168c0059f5973d67b2a8b440027bcf851f67c00464b3d2d69b4598c166ec3ab73bb1a62dd9f92118e8ea9aa3f2063547a544ad53028c91aa16532c716cadad14cf053682275632dcd6963800, 0x382848afb5eb46001682d21116a000464951251442a69b548a93cf59ecaa2d38008c8a4ecdc605192d648d1da3f18ea05443bb1655bc818f569942c9494f2355b2bc9996980046494ca8ed1c9c5453c547ca39eea2293cde, 0xb5158ed3546b26a226f4d7a44a3e93cf7b460015bd8799f2714d4ccb40fcce0a122bed7ad30008c8b1d49d9b8c0a31304b59234768fc63a81510eec5956f61c31d9eb4d69d42ca6b462d94dccf938c014d5a8ac7332d03f3, 0xba57427ab4e0026ecdc58937400464951369445a60012d563c91a3b47e322938c0776cda8cb46a16542889b548a93cf79f0a3ed1800b471aa322c752766e3028c4c12d648d1da3f18ea05443bb16431d9e94c2d94db00, 0x10200169d030b0160002d3a160d01a000500b2d625a7b436a571220451126d500006e16624c4900142d1422800142d102200000d9712e200140d75280500002d3ab72d861d722df4e8946d48005d0ba54184a4e892e2b274, 0x189431afb865f941c7a10d36cd62d18005a26d8db000a0154c8690d000b3d688f41e8001968b6600c1c625ab001544620c40002105f30760e00192881318cb4005543186300055765a204000340b112440858000b5169881, 0x8c818d49d9e2d861d725045bf41c89027a19610a28c76002d869806b5400258cb25516a40046458ea4e301dd8b366ed15270c767a5ac91a3b47ed1d22b4d375444de5889e66dda1b536a8a2ae244016196dab16cc00638c0, 0x304002aa5022d25a4002dca06480900008c818d49d9e1374328751204ec01720b639a01ac20d36b00013ca938b368831d1da3f48a6ecdb511684a2ae244016196dab16cc00638c0189431afb865f941c7a10d36cd6196800, 0x4820016897b2f600168ae32d65ac00551a022b85700094519031a93947371cd8b6600c1e890c5a185144db9b00128e323251025a4c118e7c23d0bd164736e6c00554a04590b2000aa9404bd17a0000d9f0be100155280982, 0x240e6d445abb56002322938b2ade4bc499456a431da128b6ae59b251022f4c918260f4304fd0e1a70cc53b8fb560001bb8f71e001748bd17a002510635262d980307a243005750c6be5ae83ae4a085ed20c33b5600173241, 0x92e5159db00b582c99d800527165445a128aadec38636014486050c6be5acc92e42f7692921769a6f3507dac00154d07a0f0002259d9cd2d7612860d36760004233b676002815533947280050b3fe7fc00464527166d1449, 0xa0a90460220b08d7ccf3e23050ccbd17b9b6678000367c4f880035f3fe845eb3827365e0cf5a45f85e86a81433c002a88d51aa0016899e33c0001b85988ee6c004a28c8a4e2ca8bb52a4ad12b70c76acff90d394e6d445a1, 0x511684cf0005009e510228892cb400279b4719163a938c0a122cd9b5176a5491ddb4549ecf4b565ad61712200b0ceccf19e0009e54246452716545da9b44adec386355128e59a8816cc028950c2d741c4d9925c9410a2ae2, 0x5b8b8491b5800170ae62e05c000557658cb00045956f61d805a01816917d97ab56002859fb3f600169d0b0620c4004dd9bca2223800b4719163a938c0a122cd9b5176a4eeda2a4f2d53c99e65ab89ac51da3f48a6ecdb, 0xa815115b863b3c8a224ca3b272b15454616d33d8051218b43183b603241c4ceb2418a002aa19d33a0016a8710e2001404475271655bd870c6a2262aa755533e515a78920c4fddab13e2d9963252f56b2d25245c9090e6c49, 0x508adec3ca27c2a20605a798a16292031b48becbd0580001619d85800141e82505b0919251a8f9af126d5be17c2001689aeb56002ac22189200163c645271663059bb46a2ed4cb53bb68a9399e88f48ac8b585c451542292, 0x18a002322c75271663059bb46a2ed49ddb4549c31d9e96a67a23d22b22d6062ca616cc028950ca0f41282d840b0aa251a889ae6d914be20b0002ac229452002321dd527166d152788f48ac886394c2d980512a185ad72145, 0x28a67a8616b324b91928b6600300db17ab49490bb4d34535fc17b5e0b000169d0b05e0bc0055764e8a40050aa12dbcdb000527165445a7b425155bc97b0e18e870c760034ec21cd5c83152599e000ba174a830949e928c56, 0x14fe384ce4f4410e082f7335feb12c7001402a99042080001b3d94f4002855096cc678002e916a2d4004640b166aa25408c14d949858001192cf2c752618e2cc60b3761d5bda3524a2ed4daa0b12a24a4a7b4ca22d3da1, 0x470b1c00553438870005533f47e8005812bee4d9d800a7f23e6719e17e0a8db0fd24a5e8b22c7b0257dccac700140092925000a1a6d293a7f23e6750713664682145a0a2d6c219eb062fcdb0f42f459163d812ea57dccb27, 0x6df0bce22c700140aa99c4388002ac84980cdbc0050145a8b400293a7f23ed6189676f78fd21c8470991c358000b8cea1d4000c9e8650e5274fe47d9150d36a90c6899c5145a89758f6b0c49581d94619dbde3f487211c26, 0x16ad600053f91f64690c7020c6785ad96682d9c829a67bcf58fd358001550d31a6000b728590520a0009234168200193d0ca1ca4e9fc8fb22a1a6d5218d1339639865c8734fc9d4b094168212f20d461ac19e11227dfea2d, 0x7b2d784489f7faf640035e5f40bd938005274fe47cce0b167a5aca750d36993d0c58e5d6bfb58312560761067b2f79af1fa16ade96380006cde9bd00099c4128c34104af6400293a7f23e383581fa4bdeb50405f4157d1be, 0xacc6a069bde9300c54532c350001742ea4c29840053f91f4704f8898c950687468acb1c28dd432331664abfdadea18b705016a2d99214537c1dc13c9d5c834cb64ad64aa1df080099d5fcbaa93a7f23ed61581d864686106, 0x4c2a65f4c57300d6000293a7f1c267175afec9c5a94537c26e82d0ca086a0979a8000f666757f2eaa4e34264a7f1c28735820d374cf0b516c514df34130cffe82905232b92823d63f25b0ea5805bcc95f09464c251e39be9, 0x14fe4789720ce80cf1587b20014994537c26e82d0ca084bc833416f40025ad9e0b0b1cd42938d09929fc8f8e13384489f16a2d8a29be137416865045be4489798610eb91a096c3a84148cd817fadea1816eb0051d92d66, 0x99968d2a8ad9cad5898daa001396d54e50013a275ac9b54001680ad15a0020cbf439368c002d2392724002d1344688002d3a0614a0300059eba08a915000b3d688ed1da0026715fb02a4e9fc8f7b3430c899e10b58d9dbd9, 0x9cf065fa5a38b472275b58000b8eac1c83900028758439ab9149d3f91f58c8c11796a3b8800589ce95055844846bcd0d131acd3954cce70015610d21a00141282d8439ab90c391822f2d4771000b09928609b344b8ab3299, 0xaae48d91322001065fa5a38b472275bd9001416c21cd5c861d71514137431bd00022e4625a8ee2016782c2c7350a4e34264a7f23e384ce6b0c9ec095f6f4f64769151fa4bccf50410b58e82bf3b089ce031cd85cb92d5514, 0x15528097e2fc0008a8ed23045e5a8ee2001613207a5941fd911319cd3a08518179c1e8005565aa1fc3f80022e4625a9009993ac98a3664508d0d49550e49e623210f41e8002d50f41e800557246c859080059e49c93800, 0x1fa4be82505b086f8e68b55c867842d637e64645c4068e8de9ec87a4ac9567417e46cf3a11a258ec8553841a79e60cc21859f81e8002e15cc614c28005a2610c2000aa9404c198300140d3827000142d0aa1500142d12a25, 0x6bcd96be100ae25c1c903da28002691379a40029fc7072646482c6899d08cc2c289ce0029fc8fa394768fc64470ffa0fc5a9cd5de1400006d0a0c280099cd61091172312d477100b3c161639a85271a13253f91f1c076915, 0xae20b41758f0a1160b71197ced6d7b87707f1a28dc5992b5724ea61b06a1a3a5849494146a55d521412574f5280a9c2923278e00091bc746400280a320a40001fc6107e00281ad35aaa0c2505207f14c1f800a7f23e8e464, 0x2dcbded1800a7f23e8e58f8c94668d49550d50483089724ff6a1917acafc89bd90ade46429b68324625f7bde0dc10d951fa06336821800a15425b43680011929fd1a4d7466b7c6f2335dc0053f91f470324d2a2827e32100, 0xaee000f71625bc588002e12c45880045d932a1e8a0001082f980bc70001926953f91f47232106a1d4504fbc77c35de2cda30861b86916e28ac91eb027b0d60e180430001926950e20d451e3be1a7f23e8e09f8b357021c61, 0xb035d40ecd06608d8bc1d77fd6b80057f99d340518a437d6b4000649a54fe47d1c8c841a87043b035d6674d099af1ca32b62f04668ccd3a352568a162b476a84f83d5fe10c0056f7ed5f2d50000a02dabbda30002105f305, 0x6556c400536a732a64aa86b60002d6cd2a7f23e8e464b5d6a88cccd8e11be2c0a20a76be8c96e28b46813ae439b6059243005b6b8002e916f6bc004d2a7f23e8e46413e0f57b5712e16b9e811999a28abfdae0014728ed1f, 0xc810ebc5ae4d71664aa860a16b6d88b51bd6bd7b170324625f9bf0b216c4004644d71668cc95a7f23e8e050ae3348a29be13609dffd055c9410e69f9860b784faeb5ec45cb81898b0f788c9467e7276c813c7e16c230831, 0x1bc6f8218008c9438830640875e2d726b8b32554353f91f47028571b5b34ac0db18d11c1f0a64232bd8b81897e6f7930d90b050a211d833f56126f4da7feb1018c155f6245f08005a0b48488910001660ac1500119287106, 0x1bf348003e1b034388c83f5ef5e2d6bf69a4002874ceae93426694656c46669be128a6f813bff5c8b78fcbe100025c6f2de5ee7bcbc3f67c2001719ef3de002aa5012e25c400554a04570ae000086f86674d099aada698df, 0x9a51a2b2c70a3750c8cc5992aa1a5255d5212ba7a93e0a4e60f2c0cb211520922e45ab926f1f3086001691f33e6000252838a9150005023ca794002dc27c4f8004640a0f86c086ea7f34a37c586d1466b306da3437a4e9be, 0xa08b7e83c28a1822c8304328f5994c9e37e315d6f1800883e0a2aed156f84000f61f03de740f8000b3d688f71ee001708f81f0002805541ec3d8002e33c678c0053f91f4723254120c190218ee2b85c5c930b2dc1b8283e1, 0xb3c161639a85271a13253f91f1c1f0d632dc6784f8b516c514df505a08b7c891865c87e4b63a0a30466c0bd6861600a3b25acc9854cbe98ae600d400099c84949d3f8e11a19db9320a465f9a61b051cc324e7b07611ffd05, 0x5ba115cd105b02f59ac0002d1169ae2dd000b516987e0fc0006fab6940b1c001245ba754002e3ab06f0de0005c6754d400023045e5a8ee20016149d3f91ed603d1a810a560ea19e5c82d4a289b04f4328707a001339094b5, 0x248eadd5800766f860c90a812002ac849812f84002d23b676c002e32b456800212afe7548c1178c14fe5a8ee200162cf30011227c5a8b6808514df09b04effe862e45bc734b64242dec95494631a6b1e350cd26abb43f4e6, 0x46d3aa7380099c1e88c1178c14fc319a8378d6042d12a1941e82505b096a25a8eeb3c568c3b253aa26ca289c164de8b5ae44255fe2c9000b108c8221b434c623582f4cb272021db8129563e1312fceade729944b32269000, 0xaad560180300004608b87a8c14fcd41d537818e2ccce96a3b880058b3d5fdac085a256a28650713656a8214530f415bd0b2138c96c24d29cf6ba35a6589b0648d227ae11f1ac0004ea86e0c5ae000ba1752754ea0011c23a, 0x340680002e84e29c400419812726048008c14fcd41d537818e2c858b3d2d530292b5124631b002b02244f8b516c514df09b04f431720d3af734ac09755d90101787780d1067380006e16620c41000bddeb02f06127269000, 0x10b44a8615a64a994d41d51382cac21cd5c8449bd358379166675ae813062269043828691d25515ac623e02f263272023563b6a65d5c09000dea82d84b5c7357211a631019b695f8128e92ac238ee859389a079f024002d1, 0x8c14fcd41d537818e5a8ee200162cf409a0941c8950c20cc004f8b516c51413ae48485b0b7b25812001ac4ce23045e5a8ee200162cf50537c2d6049756dac9e0480022e4625a8ee0f51829f863b3c61c80058a0a6f85ab00, 0xb8ceb1d6000b709712e0004608b87a8c14fcd41d537818e2ccce96a3b880058b3cd6273c098d76c58050fa185ae8389b5c9410a2a4ca0ade85909cb096b9ac00013e2d45b14504eb90e696c848c94b7db10004608b87a, 0x4608b87a8c14fc31c5996a3b880058b3c6a0de1d56b102648c6310ac004489f16a2dad894537c26c13d0c5c834ce6c249cf2665328c5552b9ac000a7ea14e8ca96dea2116cd99ce001691d13a20029f9a825c7596f409, 0xa0eb928224ca0adead7584b680029f914164418a2d0c1376cc001188b29d6319178c14fc31cb51dc4002c59e662734fc96b3db610ead0c660ffe82adea084f273c0f228980835b16016c8002dca064508a0000ee1e64e4e7, 0x6bd6d8004c451129262cde51eaa46352260f49c414f6104002ab2d410420800175afedb593db50012448c1178c14fc31c59b3d2d477275b6422580563b676d28650e18e514df0277feb90f6c0f7e6ad8521756db6c80016b, 0x5431c7614537c09dffd055c9410e69f92d90916f09f2796d4415b67e646adbb258d76e14db308d539c4100064b1ad32a9b3b7046dc0000b30460880004eb91428c394f2a4db1f329c5f1ccdb7000b3ca714e0007050915f, 0x6b16c88c46322f1829f8638b32d4771000b167a870826002245a8b6b62cc4df49950a7e6828d394f2a68257b9407cca728828eea841000248ea9d5000a1d3383d358b6445c8c4b592364631c60a7e18e95c59b3c40077563, 0x2003b84150c2d65b683ae4663410449876016d6db5637e6469c98ecb716dd428c392929cdb4064a56ac7a324b74208005071e25d6dc9a2b74000253c8b7200282d8493331120a888473150d5b7000b857196d2da0026707a, 0x16ccc4df45d9325b282a0150b284ffa8c7c70dacf9827c60023053f0c7165805b5b6d58ed9bf372646ad58006b04608b87a8c14fc31cceb3d6c841260b67175800b61040026707a6b16c88c46392245e3053f0c7166cf4b5, 0x8b333a5a8ee200162cf4918c62087f5ab11227c5a8b67c6cc4df2753f25acb61ed7ff4156f50c6614109e1069cf03e3526026a33592aedb581143f5a5116e5273175681168b41046c420800460a7e18c2c59e96a2244f8b5, 0x95336817a8b54e1c069bde96367c409073886d47d1696dec51d68420e00016a842084000923ad75a00167ad11f43e8002d136a6d400500aa641c838005a61c0380005c262cc5800510a2661be3000d608c1170f51829f863, 0x22e1ea30082524d629f8638b333a5a8ee200162cf08913e2d45b33128a6f8fc96b2d87b5ffd053aab7a86325661412d8dacb4a5d4203e30e130e4c18a27925e548303f6f7838000a7e18d493253ab2d44f88950862e4a4a1, 0x99d2d4771000b16793a8706016d6db5b37e758c4edaca25610df50c39a4484e331a08b95bd1e34363e8da9a292f271f1ab60e0001923e70a06d4004ce9cef8e4bca4344a3d482a90e4d7a7b3071aa3e8005560e41c800118, 0x26c771874100a21c00050026c4d800271820770f057ab64001981db81c469860fe25cb7ad2c774e3040ee1de3c13f8ef0005a4780f0000a0b611bd2274aaf39cd0f7b4a000640c737c3e8000826b04608b87a8c14fc31c59, 0xb44bf97f00148691821a4b49c41000a6d24e482920f40026711822f2d4771000b16783d4598c14fc31b58104a483846b8ba9945b300b6b6dad98faa185acb6d07324b92821de66276e0711ab651dd2ada57e83fab1c85, 0xa6d1663007a10b0388d27599c162cf4b52196d45b45d932a155e4a72180029b563726ff87f0ec218b90e69f98487551b2389cd3a56490c000954bfd045bef3a839864a9430ef14521825dd590c0015608610c000a0df61de, 0x4e3041ac3ec8eb17558db28a2ff11da3604548486000094a0e28c510011de304b552518e40a39536ff24c9dc50b5ea53ac17d80022ca758c0162cf175aff6d45a8b637d1764cbff524a1631c119283342298180cbf9ac000, 0x6aa26e829192094116fb8d22451cc34697d5090198ec052c3486000aad56019833000a0df53ea0000d9c6b8d000fcdff27523501a2eb1352411640bec000b41750bc1780029b4600f558c42cb5b231666740e7e89d486477, 0x28b4156f9865c87e56f11409a1eab188596a3b88005822c9913eb9f61ae526394608b329c68005aaba42684d0001c08c117a6d1803d56310b166674b51dc4002c59e218459322654fa2f13fcc77d85d6bfdb513e2d4a29be, 0x2dae340007aac62148d104b030388a260afb211ea03371a0003811822f4da3007aac62165ad2bb2220898d3f8b33388604d2282c8df505a08e36beb9f61a4688258128ef52348332180008c1170e14da3053f2182c8df3ff, 0xa7f165c6b582350382691461ad60005368b318295cb50f56444138dac62166739f6263f88a40e7e89d60335846d1ae65c94846a14184c498b1a55eb580001eab188599ce35cf9141d9039fa2752fc11635ccb5241fe089de, 0x4a00169d030ac1580056310a412c0bec1fc3b1eb3ec0016048253fafac35ca0290c41351b38d847106bf8405fcfb000551a022a9c68004eb339cfbab1fc452da3f3a195feda8256aa2d012800a6d1803d085a572d6c8882, 0xad5fe63bf309a2c9981be0ef4166550410051e3490c0015596a080100002a8d021242480007023045e9b4600f558c42cb5a57644411318b3338771000b1678863584c932d3a825209605f605698eada650457283f8763d6, 0x94e6d8401ac8f31a5e7a17218002ac21742e001689ac358001f9b93228fb00059e0b14da2cc60a7e1e842d6321933a5a975aff6d5b109f16a514df355a0a1fe822df8d2448c3030848cc014b580013388d104b02f51b1264, 0x46cf3a132649969953fc5d9331dd428c34e329cdb2c13595e9e7a146b0002a9a144280029b4600f558c42d2b96b6444153f8b2162cf10c6b0e4dfe3ec1fc4507609f46c9d5e74264c932d32a7f8bb2663ba9250a30d38c81, 0x4cb1de2e943564edebd23b04a000865368c01eab188599c162cf3587d85d6bfdb56c4bf85a8306ab1a62da996b00022ccce4ead60bad7f6c4bf817840060035ac0008b29d6b18858c14ae5ad91105339c9bfc1fc4507609f, 0x4a704afdb613e2d45b14537d416822df224619724242d87b62ebe04020940007023045e9b4600f558c42cb5a5764441131a7f1666759e2003b8129d78b45a04910c6b0468825817a8d8abf88b7e68d8269144c0cc58d1f6, 0x6ecdd800260a0ade8df20116b6d5ad1582dc3b1f9b93234d600011822e1c29b4608b333a5a8ee200162db0b516c514df3ffa0b4116f9865c87e4f6d7b5bd1749e2928c64300007023045e9b4600f5166674b51dc4002c563, 0x2180943811822f4da3007a8b333a5a8ee200162cf2928c6d62823e0224b92918b6932a1653d256b0000e69f93e7611ffd055bd4109e45b95251d6294e755494003006ec0a691800a08b7c8902728a2d580376052f80000be, 0x8b651dd5a64b6efe8bad7f9a53480017e088be2db8005aa0e81d0008c14fd805b5052135ad1582dcfce9280004a1c08c117a6d1803d45999d67a5a9001dcd622ec7516cc02dad230521888921a6b518e8216e48308dac000, 0x1fc6ed76b30b6ec94b73fc117620bab4020851db1469066094003ff8c09814940f8c739c69db70016782c5368c13383d52516a6fa82be05c87e6821125be5144dd0c96b4aec8882b2c27e9fc598480e8b75b15baa4a318d3, 0x4b678ac16e7fb4fc384592187b6bdc5d278a4a31870000cc1fe586218001689900e00008c11796a3b880058b3d338385368b31829587ab2220898825218d613ad2511227c5a8b6b2c514df09ba0b432823e05c85b269029, 0x278a4c0011822f2d4771000b02d4df3ff28b4156f8275c87e56f50416c7b6bdd149324f253caa588d600053f5246429b2935260022cc63af634cc800023045e5a8ee2001605a9be7fe51682adf04eb90fcadea082d84f889, 0x4b1822c5363a89859810c8c214ec302f0ef59a1840f2786864c3cd514a25184de85e7e9ac0005cc8c11800023045e5a8ee2001605a9be7fe51682adf04eb90fcadea0826e860b65271822c5366b12554351450eada56c9d, 0xb02d4a29bea0ab7c13ae42d826e860b604b67838325526d629fa605256562cc63b0eadcd08d37d4c924e4e7b6e0bcde4410e00005b1172312d47759e2001605a94537d4156f8275c85b038325526ffcfcadea084484f889, 0xb3cadcd0d667ac4f017c5c656ad9ac000aaecad95800a7e0a6ca83a848a4c0011822f2d4771000b02d4a29bea0ab7c13ae42d82d84f88904b67838594b2b166304900f4a4a2eb25b627b4b79bc2181c00011822f2d477100, 0x313621e9bed438991ea4d20014707715c2e264dc916e79afa6c005764cf80002d55d215c2b800aa864cc980023045e5a90013e3b82c0b537d4156fd0422451413a938c14d844ae43a8ff6d6064b01161ff9f95bc5b05b025, 0x5333a22e39bab8a510e8de33cdf0df0cda3e00285a1d43a002a9a08410002a88da1b40014353f91f4728ed1f8c933a344708e6412c091956c1dec126150f37a62521b4ef82693cd36b601f0000a7f23e8e51da3f4863216e, 0x2fd691fd22e4fcb921c1cd8700029fc8fa38f5abe464406f60b417e7f49f82ba64678fb609165a4a001689652ca0004233c678002a9a03406002a9286a7f23e8e51da3f192908229cd37a6d0da410b115ccdc8d73ad5d2b6, 0x5271822c536a324bcea595b00191fedac6b1255435144e6ada6849d8d50e0698cd26b6c256b405887cd3ca1282a33400119086c222cc957c04dd4353f91f4708350eb02f59adbcdaf16b530d90aa547d01d257b1184b457d, 0x91f4dab1dac33c3340053f91e214ac19e10e0008c11796a3b880058b3c27c5a94537c26e82d0ca08b7c890270e0a4c66c60a6c4bc438700004608bcb51dc4002c0b537cffca2d055be09d721f95bd4108909ba182d84f889, 0x526515ac595a7f23eb1885a0adeac21cd5c90e21190543347c8ab93b6c70a69d1f00108df9db638534e8f8005c7560e11c200092c51d86aef0e0005870a76bebbb580014d84d827a18b90831cd25f61282505526002cad3f, 0x1d8645fed0ca4aada2e57bacd6c2825056f46f90cb7584628ebd800225611ff9e3278b7ad800056f186bbdadaf108dc9905af600292db5b0d34d5bd77b5b4940042320ae4edb1c29a749400536a3f4128392fa180aa8f800, 0x16569fc8fa6c1c01291822f2d4771000b167abdae5a1d430c899e10b58dfe9e3ab8ade4aa869495755586095cc1c624f59eeb2ebd800aac18030000a6c192c0117b2b4fe2c48f0e00948c4b51dc4002c59ea3e678ac16e, 0x5d49ed3d8006f541553a28597451c4a4159600283d046f54144d9459e93e153a285974527b2411ace26d800006ee25c48008c2adebbc95a6c192cad3f8b123eaeaab0c156e573071af43283991a08679208c4a293dd538d7, 0x20a7099c1e33aa28df9b9322a41400084670ce00050aa12dc1b8000a0f41282d846f45ad7253650cb2e6ba524f688ad8d14483170d22a67ace25082cb00142d08210000b84d21a4000de90c8a583d6c4002d014a294002e8, 0x28a6f813bffa0a37d725048b87e49e2de1ae002cad3f33c4168650e596a4d6c105000b56ab0be108adc6f07860ab2c00595a7e67a9b2b792aa1a52461aef1624796b136515ac5b0188b2db81057ac690cecd020a00230ab7, 0xb6aced93b050014d88c11796a3b880058acd6569fc580e1678a29be7ff416822df25e09d721f95bc4f22e2b628d34edadb67264140057ba6c192c007004a4608bcb51dc4002c59e56f1864ad7750c35e52105323432872cb, 0x8691e2a927d4d0a851ea619c8fd5f99ebb60001691eb3d600174a684d0002cad36b6cfcc8aa617275489ba648510a000105a6c4608bcb51dc4002c566b2b4fe2c07004b678e69f9b08ffe82adea084f097c5c56c51a69a6d, 0x7ac4dc6b8006f56569fc8fb22400774d303aad90cdb19a0f588aa4c1e35c2dc0004e6ad90cc41b620008c117b3c094385360c835c82b5896a3b880058acd5eecad3f91f6462c3055c90e2144d303aad91b46a8b8a6a2ba64, 0xb2a21c82b58a6c4002c5661af4fe2c2e55be7e4f1d055c8ff6c2583b716d6db3307e60bc8abd66775ec0057ba6c192c0117b2b4fe2c07004a462cf4b52003b86b9056b16c172adfa1c7e6862e43236e2dadb67e64559db93, 0x9a60755b1318d51714d5ba46d15d324348f15493ea685428f530ce47eafccf5a68000336ca887a7f16247cb57fb47ceb8fd728c3422dba0014dadb4287e747c8ad8305561286505a0f412d800023045ecf0250e12d4770cd, 0x9a04625ac8fb22076cf0250e0515ac0ee19a21c803f311cc9c78d55ae10607ed7b000b416908e11c000e696bb09430643050014d88c11796a3b880058acd6569f87033c21c668d791f6462c025b3c415ac57b60ab921c5b0, 0x200162b308719a35e47d918b007498d7b7fb47cf19d71fae89ca30d08947c00117b2b4fe2c4d356d3408c4b591f6440e8ee0e067866d3604b6788057b22a0aab850c26e3c683bd6a0960e82d84af60008bd95a7f16269ab6, 0xb6cfcd9811505ecedeb51f0014d88b91896a3bacad3f0e0679343055c821c668d704b6788029328ad621c51fb6cfcc8ab3b055441eb50cb0741ec2504a0aa4c0011822f6781287096a3bacad3f33ca4ca2d364d0c1572438, 0xa096be829be4d000230ab7aee692862cb1be6f94980022e4625a8eeb2b4fc3819e10e3346bc58a6c09480058b3d599343055c8a4d72adfa1c78e82d0c7fb610df09bb06d628fcd3af6ada924d04d000066d9510f4fe2c5b5, 0x7ff415725043f2b78a351f56f5988293c930a24c5bf0b2129e512c451b3166baaaa3e001721cdb6ce4e87595a6d0c021c28a3e0008b91896a3b83859510e3346bd3604b6788026856f186bbb24527342dadb667645497bf3, 0x31aaaa915213113de931311aa4d86d36e686384c6800aa2384708005a2634c6800a6c64543189b20fc2bd80022e4625a8ee0e165443900b6d67ada8cda7f16247a681d8e4c8cbf304a35e9b191a1943a8833b0b0514df027, 0xe033443900b3d6d59dc58b6ce4c8cbf3a6c6468651f5975ee512a851b29cc6aaa5881ee6bcd660c390c68005a8b4c3d87b00045c8c4b51dc402cf070b2b4fe2c48f4d03b066887b6aced93d363234308359104b28a6daa8, 0xb10f79ea21c31a002cad3f91e3b066887b3d6d59dc58b6ce4c8cbf3af729e9b191a194382c5b05881ee144c560d49472d83b090a000536322a24c5bf0b2129e512c451b3166baaab60000129184d16569fc8f1d845e5a8ee, 0x2312d47707019a21e2c025b3c402dadb6676e4c8cbf3a3eb2ebd98d92a63400268b2b4fe478ec22e4625a8ee0e033443900b3d6d59dc58b6ce4c8cbf3a6c64686025a3eb2ebda611af43a8859131b1ae2ea6585136e90988, 0x850ade69ab6200162b3587b22076c450e28a6f882827342ffe82ae4a087e4f6cdf5bc4dc9e498b60a24c5bf397afc1ef586438ca9983d40a875d990540015d2682ff56d34d658df37d0a0005364d064686595a7f23c76117, 0x56c15082d781469b5f99371e35ee53ca251aaa15551f97c621ef1fa43908e132360a80016207b9af359830e4a3e00193aff1e3619d9b4071a41400117b2b4fe2c18d04a462cf07096a3b8438cd1af4d934191a1923c76106, 0x9a6d784742800018c63b004d00003d44e2dc634005b520b33e69adf64e29482800b0c28d7d105000134593001ae0003802523045ecf4b52003ba9b595a7f23e2c59110e3346ba681d86468650e20c6340e93185161d5bcd3, 0x31a0008c0548b245e5a8ee201678128708503c63052ba7eadc31dac4d1430b595a324b9198c912ed644765ab10533e699313aead9d9b0d8d41168f8008c14fc6bc5956f61c8298db589a2865072b5411f9d056f56dac2511, 0x56f61eda9059a63c4bc176a52b90e69f93db61291bff10ab7a0792e0c4c3082800600d6814c280004608bd9e0e01523053f1ae0962cab7b0f2d4800ee8503c68f87a31a560765b52f05da69ae4a52734f6d84618ffc3140f, 0xa4a0008c11796a3b88059e0e01523018d8514fc6bd2b04b1655bd87b22416b1885105139f99310c69a2db50c99f34cb5d07b68ad847331a083f9939d7a0b58078b9461ae3422b5671c0ce8f80006ee39c70008c14fc6bc59, 0x79c76cd022579f32091269533219d71dc244000923ae75c001752694d200167ae82444880011822f2d477100b3c1c02a46031b0a28f87a920c143253f1ae0962cd873783f998d25b6b6d9f9d7b0000540b1313ae4d8ee3a1, 0x8fa9a40011822f678380548c14fe8f87a4d143283d04a0b610c6cb51dd2403229230ec95bd100850c15720d704b1655bd870b15eeda46e8d76d6db265830fce269373510252b23a4aac623bce805eac10b1312fd0124e3e9, 0xa3e152304905246347707a0c96783853f4d143283d0430ec948042860a4884e2e5350cc5348258b2adc2c1e39385b46bd87b6b6da07116734995cfc7d8d64b8bf2b6758ca02291600155d943280004dc78bd675c000eb9db, 0x2a05a88d2556d490989363b84ba4c57b118ebd32a9b880d5d0e0e1704ebc00507a0861cb6c7b564a8e3bbafb56f28401b2650ebc002d13646c80004a794f280017e08aca2d580081ce69d62652fc1159457b00045c8c4b5]
private def sub_c_0_2 : List Nat := [0xa4b6d48b1371e2c91ef0772f526217a4122c0008b91896b47c2a460920a48c68ee0f4192cf070a7e9a286507a0861d92900850c149109c5ca6a198a6904b1655b8583c725d44a889b927282d846f45b5720d7b0eeb88b46e, 0xa7eadec38ee0b018c7d02ab666d6318fe278f364e02f0540003d5122440008c1170a91829f8258b2adc384b51dc4002c59e31b0a28fc900f4191493054d143283d0430ec949109c5ca6a1989e393925d442899b8ebc7f1fc, 0x8b6fa89e04d22898231b248eb619c41ed6bc3824c28418525250ca736ca2d539652fa6b658bf95509ee6b02a000b857317d2fa0008b1be7fe51682adf30cb90fcade23045e5a900b3c15230070a0844a9189ba19164129a1, 0xa08b7c89186a46b90fcade2440a8761068b64f231a928ea6364c2b61c0db412800508308c59b631a0008c11796a402cf0548c01c08b1bea0b4108952328a26e8612210b58dffadf30cb90fcade8b2094d0d3f56f61c7702a, 0xb70a694d000572be3d62300001684f22c45c003cc82e5c48b0000a909c3800004d412828540014016e553a16b3eac02604c000128ee200f301500023045e5a8ee201678128700a9166302b722c514df09b342ffe82d0c, 0xb2a0169cd380c6025363a556f18633a989b8f1e878faabf17059d6a8d7370003ff1bf1724c4135122e25494d0f6b1190cdc00016609c13000491d2ba5001192ca805a734e24e4975112a25594d0f6b1144c5c9cead990baf, 0x22e5c5fedba0015eeb3b33b60000423336660028cd95a35192bd8005af1be33c59a11432cc432a2b23842d63a394e61d0c820d1c9845991d85195b0df18f6356c0b3b2e0a8385372f13188b9187fb3701f51f000ebdffc64, 0xb7947c0027e4a9142de000094a0e284500013a6752c9b760001b8598911200005982d058002d78b2a96325648df19e8450cb310ca8ac8e10b58e8e0c820d59ed80c78e5664761e15b05195b330b2ee96c682e0e05dc59bd6, 0xac747e3087980d6ea395791910ea9ca9790920164a7f82d328fb2e4b2f6f16c0b2a3e00232468a376e8002d78df19e2cbffa2b23842d63a3ea954bc64b751e64029fadb5e6c6c844e6ad964a7f82d120fb45a5c8ccedd84d, 0x7140002a38a7140005f38a714002dfb5e2e370212d99b7e0007715c2e2e4ae000013f6fa12d99b7e00184c2584a0004489f7256f80021db7b4850e21d0013766d4d858b6f4004dd9b3374002d78df19e2cd08a18ffe8ac8e, 0x54e54bc809089fd4c2c982c7d97233309a176282f246e4a5d951f000c25d93b2000b502e85d0004109bcce26e0016bc598cf5e6c6c6f56d34164a734fea604ed08a1947e245782be8950edbf407486ddcdd575309c50c2, 0x1402aa0f31e6001708f51ea0004489f7e571c005c248171800321624bc848dc5001709bd5c4001708c3dc300141013584b84002df9cdb82002c25bf001276bdc6f8cf2622e48e10b58dffd088655e46150cb1a32139c3a, 0x117635a9bb06002dfd83a3e0024751c26f4dc42d639a11724c49daf719e37d1fb8370ee22e46668643205db8b6361d0b35154e64c82e4d971ae3c176996647ab3b65ccb80055765ccb800175676cec000f51e83ce6d8f5, 0x9009cd5b2c99a0e28e103065d05ae41f609accdc5000afe849f9dc800123842d63a384dce1030a6ecb81f06f0db162313fdaf97228450c19041a3950d65c0003683e26f706e2219b61166cf51f82e45530b0cb06192355c8, 0x7140003143aa72a5e8d5cb7a972c00464a80a4aa156b908db54c0b88bb72c0056b80d5ac00513a2144000542a8966ae5000a97502e48005af19e2cc3aa72a5e34c7953f5b6bcc844ff24c42d1cb236344ed64a35191ffc6f, 0x15c4175cc000ade9e5cb0014fc015100010e96bc32a2b16633d1aa731914bd648f31a54fd6d13b5e649d8d909472c88855309fdc55c90c4774975ca1056fae03b2b108da280b25b165d721f6729626885cb67734266ab6, 0x56f1d6c3c9310a2756bd153437356c5ceba2002835d0ba0000aa08061b7400055e09f578005799262168e09d8644bae0062714ade2ddcc8eb61d6bd157a15a2e6ad8b9d73c0044e1662ca885ce0003c4bb5765c8c30f6dcd, 0x5b675ee85d16bd74a0b2658f6ac9578dd3c11de7ccfa728c35d0b8d0663ec873639f60028055321c43800500aa83ec7d800a0c54e7d00059e54ca98009f73ea7cace9f2001680dd1ba0010908e9a77480043225c18abcb8a, 0xacb50e34460a34a5a9c4770c8a7ae8dd30012229fc708e722d575d10014fe44488001652470630f573c005797153395bc7599eada1d5cba7516e34d87927472c881d10a2756bc327fe188975ccb81622e7825abd6facf30b, 0x5546a2cab7b0f16e38c4e0dc5de82dd637d34eeb975afef349b82f5df760005c716b75c00505499611721cdbac0015bd8789d4116fd07baa92df52e41e25dcb0145a6e28cbb800b0c14e30c4ebaa0029fdd3ba8002a0c64, 0x910ac2ed8008c7166eda9c56122eed8008c72294e5db0014e001001a355e459c59b080a95bd8739b7662dc7189cb926986e4965d972bcd3c64dc179c161f76800112a08de8e6ae44996baec800b9f58c42d1cb2a18c26d38, 0xbc0002ab92363ac740020c4d445aef800a1683106000b68faaef00026e469e6ddd00152e325d4bb1770005d8b9f58c42d1cbb4190018b3bb69aeb391656f61ebe40c7e45c5f395f34333e69d5556d106ec0008b3182edc87, 0x81e102f28005df78ee3de4000c75778b6bc6002f14598c6adc37c5bbc40029c539a741bee5c5c8cea5e3cc6953ead2455e200173e8e0640c54e2f053abc2000154598c0adec3c7189c45cbbb7abad77e6997579a4dc17b1d, 0x4d927ef6800bba0a93adea79b7aee4030a6f7b00015f382f36f58004eb6d2f4dea001139f5175bd2002dfdd9bd0002eedcfa380a842d6356f61ee5dde89cf36f0cd3afe706f15e4bcd79c003f3b0d7968716da19798003f3, 0xac7724315ca8c6a654d4cb9033a53fdef884ffe2d411bde0001b859885108005bfbdf7bc00112a08735722264ff0652adef0015611322600133af45eca2b7ba635ec001192e554022f26e30462bdb7b80006f05d2788b2b6, 0x14e037050a351323183ebe800025283899130005cfa3958c42de7bd90eaee82a8d34f22dc75a757bef8471be3182f957963b712efdf300101817bcdbe4002304635351e94e2a29137c40043a22f7ba3051abe0002e7885, 0xafe84afb5f7bf37ea6ec320b6c71950f5bf60016a85b0b6002dfa1abf40028e125bf0ff8eb9f07497e4005023e07c00023649cefafc000a02939270002b85c5fe5f7000461fe17146cf5a13203bec002f15f4a85512cd5f5, 0x1d80a842d6317f7f300596b8f75c7b1682fcd55fa264c000008c5fd7b05c6ffa03438fc845d977042d56c6000005c4c9dfe7b080eff8005c9090e6dfe000f59ec203bfa0005f9256937f0005cf1fa3b2eed1c054216b1de4, 0x58b3626dabe5711e663ab14fd1df018009bb73e8e0ec1fa462e4dcaba933815085ac65c6ff88bb2eb60605d7c02d266d126c040016e12624c0002d8c058ac1b0080099d4707e8ec054216b1e00afe84afce0000133a8e0fd, 0xa3958c42de7bd90eaee82ab23724315cabeb46a31e029cc20a95aa4528c7635079c040003143ab9e3b07ede7b9372a8d463ac77d6f9d1c10b7b2ea4cebbb7ec18079be51aac1e00c057f4b417e7e980e6f4da50b808004dd, 0x10b7b2ea4ce875776fd8300f37cb024588cd816bcdc4bbf27e4cd1a186a2b004db444e32bfa12bed7ec00037718e30005bf4448880045d8d6a57028000f37ca2e458c07810000790611aa20a9480d19b01800b9e3b07edf3, 0x8c77c552608a7727e9eabb944aa5554b4c120015dd3e5760023f481529820004dd9cd6ec15460c0b8198ec990f37cb0228a93136f03aba9d1818004588cca530380054977e31dc4af3818005cfa383b07ed63bcf80af85f3, 0x9158240060a0f34e304d39c16a5ec247e9034143f50471741ca3954a1837c74af3c12000e691241b7657250493e90136417c16002ac20d41a0029c45c8d582a9ca9a8f2a7eb6e0a0011aa2e460c12a524060a0014e22cc60, 0x1fa3b2ee06309b79ef3800b9e3f4765dd10b58e8e59187579ef65f3c057c2fdce6a4381a8d539c1982ebcd8d8d73a164de70016ff05e0b0014e28d53ac134f306000a718262cc67a72a5e3ca9fadb8240060ac131e558ab4, 0x528c3e35079c1a00301062b9352eeedcfa380aafdaddc1a0ea8adfa6b75fdcb17146d7f5cd0f6c1a0030102abf77d5878300f2d6ebfb9613e5c6c635a84c80f068005ba2496e800382849ade02000224ae57c6b57ec005cf, 0x91583c00062b930eaeedcfa380aafdcceb9580a8d463c1b1a62de0e5321b94d30f9033a4202dd72c27cb8a366b4e69018f623ef3b068008c71a94d60e00018a1d5c9b9546a31ccec05776e7d1c0557eec8e0d9cc20a9586d, 0x9b20001b85988b114005034b49680061006863652a8b95d3d279acc5980030853f50862cc69b637c2fc604d931a0006218c6e0d817e0340680007d192a198440007a24464a866100014e29cd3ab9719e392978f31a54fab4, 0xa08b7c13ae43f2b789e45b8caadcf61471a9339c9db59b2003081582e018a5ad3fb2ab304489f662fc8e69f9164754a2827848979660009b2a1250a8b4bc7fe2325e0000dc2cc4688c00281a5e4bc00252a8b942968fdc45, 0xb0e41625905000114800ee04a7556f04427941282b7ab0984e3aa4c4ea86e0de13000add0d4ce995616db56cc26001719e43c8000800ee04a734fcd847ff4156f50427916e32c4c56e51c6a57099d6d70900028a6f9ffd05, 0x7e4982d98b29b2078000ec2dc5601a2cc03d6d6db393b0a4100f00017e6217db5f36c0c56600096a4007752ba7f6562cd4004a18949170c21644ac0ec1044c708acc9b22cb092e4662224ebb9461a8da261e4c2678ea259a, 0x1645166c8274bd0911b394775168fb42a04e00042d6396a4007753fb2b1641288913efc8269144c16cc5933128b364e69f98c6978eac2404e3f8000fe228f301a00096a4007753fb2b1641290592118cac16e1d80784489f, 0x1fd2d695d911044c442d632003ba9fd958b2095989cd60b61282d0404efc91b3947747da3b905af4aca3aab728e7b267393b6a09c00136476edc8280039b612829f93aac15494b5a576444113110b58c800eea7f6562c825, 0xf3042d63046312939fea44d800f99db6b6d9f3b93235130005533fc7f8000fe96b4aec8882262216b19001dd4fecac5904a09cebacc04749e9101fb6b6d9c9d8520809c00023a5548a940230004d8ee3a159800149062, 0x64b6d9348fe618e7c98ce68fa06d3e9363b903a0830e0a2078005852083f80002596a3b88001e0694ae9fd958b358c428fe04f18e26260b662ca6c8270016444113110b58c800ee04b131663f246c4162600026275d662cc, 0x20835069c5d4eafd8babd07dc0c22600019e1de034132080024a4045081024c0cf0000540b131b2c4d813b430a2002a88cf04e0025a9001dd4fecac5904a0781a0279201e8910625256cd82d0c79941cde50466261c44d25, 0x8095ae2600096b4feca86260027c44c596625bcb78003f2736c23ff5bd414b5d0c3aaa483153f1fd130e0a122be7b4f658b5d8f422ec6b80d3664dc9c01ad00690401f0515db3672de5bc002d019d364003ffa18a4831330, 0x9b35122ed9a4eaadd25c57c24001ae37c2e085213378aff848000251dc400288fe13e224b5d0c898bb2943402633980d90a04ede1be214a54000b5d0c13e22449d969cd1f53eac99b3174f6a757ed058205280015e2bfbf6, 0x5bd4a97261200cd02bfa12808fdab5806000618a2d3fb2b241494b58b3502cb4e68f91f564cd99d2b292a0cba8801c0359a278add25bca00c000c3145a7f65648292a804c47c4e68f91f40da7d214b2413ce9594953090cb, 0x8b2cc4b79cd2d933ac232556effc6a4d33dacc08216f0003b01a00700007a5a9001dd4feca8259201e83130011227c031148120d1f917000c0025ad3fb2a07a4806260027c44a920f44007745904a1447f16f3506f0eb1d5, 0x9332514296f000f30c32601fcd02bfa12808fdab59860012d695d911056584f88900f4fecac595245bcdd9861fcd02bfa12808fdab596f00133ac3ab775d34da008e7ec29694adf64828cd0ad830c001494b513e2269fd95, 0x2180025ad2bb2220acb09f11201e9fd958b25bcac16e662fc8fc96b4c07568618699cadc864d33da430000fe898d00c300096b4aec8882b2c27c44807a7f6562c96f8c6618ddb3139a5acb6584a18350c83256616dd3ac06, 0x14fecac5904b4ae5a8ee200078035911044c40390c60148e140290c4130319122b05ba31d0482f4151b39420a5bc4945a04661a93a9aa4516c0fa1ab6b0980300006edfcc3000094ee4b780096a27c86029098f320b96e, 0x338002dfd1130c002dfa262560017099c218002320638b71a6f160fbe3502a159b0bc17800062a7f65431e0f00d4ae2cab78b718e34a9a9031aae7d1cb220782f48d0b44998f05e000b4c2d05a000b4c2f05e000b709581e, 0xb44cd19a0011823186d63c002e78fd1d9776f3862c1aadec3e0f8d316c2f3ea79b18d4ca9a137420864819d2b62e212b7ce6c96e9866b8f385ae0271a47d1339a0bc00234c5bbc5838ce2260005e0202faaff33e69ab6, 0x7000005f380700002754eb5954a80050b4088100023684c80e46800bd6f3587830898001dcdf261e4dc8cbcd772000e12126b6ee4002d45cc0ec1d800ba90eaeedcfa380ab0230fbe0c781d539a1d4541750cbf4f58cd37f, 0x76dfc0045b8d37c626000bf60aaeee02be4c3ddc80099d80aeedcfa380aafdd916fe0eef83b9898c3e2c4666d00c2bfb9613e5c5ad48d409484113d884c8ed040da303069be4e84e34a9c00ad6fe002e10ad15a0002a380, 0x5d0476db8005b940c8e11c00180afdba46243b88035a7ac27c17b7f6d15fecd000094a0e29b7f000b8ce81d00015582e05c00179ee78fd1d94721d05e6feadee5d3abc11301d85e0010eae7d1c99cdfe9e471a74ee6265f0, 0xb9e3f47651c0bc19031d4b8c9752edab7b0e9ad52c970b983669ccfc281780026b54b61d5bbcd7ce5c4ccb7fc2785000219a48b897216cc26001689993320024b8fd1d980a8e5fbbbb030e8412b344948e5b79b1834002cf, 0xc2c002322998696eefde02c1a0bdadd7fc2ae584f97191ad6b06800bf6094771007ecd684fe1500180a322998696ed6e86ebf6c3c77100262d698989fb2c0cdbf60dc1a000690b5a18fd8d957f6cf834000366fcdf8005e7, 0xc313fc77100c2ad69eb61904e855c060d00170aeb619000ade69dfb61e91694b9613e5c51b35a84c80f0c0008c961d5bdcfa38238f6b5b5c84dc17a19b2f491bd145a08b7e83d0cc2d16c325db4d68fdbfe170001b869562, 0x15216c2d0004de1a5bbc34ebb0da042fd09b0d00026eeb9ec203c360021a5bbbff85ecbe1a0005c4c9c237b880f0b80006cf71ee000ba91915bc698b6a663c2b090f1dd50c34b761b80083b8e361ee7d1cc1b34f0baaf, 0x4d6a96c3ab72e2665bfe13c34d6f0e0004d6a96c3ab7a49759722df2d628df7145333868005d456f192e7d1c87400634c5ba340ed4cc608691e2ddab090f8349bb5bc355fe69e19a49456ffa4875d0b504e0d00142d04a09, 0x4d6ade69ccfc3f8730e00056f34ec3bee2d741d72504a49415bd37fb094451b3d084c80f0f80013666552a6b7dd87800464bb6a9535d8756f34e67ab6c391aa2e3eec3b420cf61913edff0e8008c94ff0429452d0d30e800, 0xafe741b4367472ff709e21b2d7143682d250ddd1c80006edddbb800a0c4a09400026e0bd87e2100180b10dfb05e1ddadc5c8d55fc45a3913e5c61335a33c80d024e647200051368aff884004127484948e5b79b1880002a5, 0x2294711cbeea11706e22e4c45282e36246fed6abfa4bb2cda28736705e3dae2e252266a5f6a39000099ab62500009ac202600170b11e24001415bd58441d88c005bf437888000fd1d98095bc97b0f472fd9711dc64dbfe20, 0x326dfebfb686ce0bf09d96b8a4a2e0e265c943925e13000099a5e26000adec3e1e54a9ac7e8eca398711c9376b75fdbf89f2e3235ad239000ade4bd87a383f4765fbc048e5add7fbed854e86204720007e8ecc04ade4bd87, 0x364001709b43680024716eac667b098005bb61d5be02352d6ebfb7f2e28dafeb9a1ec6a40060256f25ec3914c26fba845c1b88b93114a0b8d891bfb5aafe92ecb368a1cd9c178f6b8b894899a97da6a4002b792f61cb88ee, 0x13e5c51b35ac2786df73fa1ed420d923c8ef21e4527e412b363c0db6ba9fe721b9352001709b93720015bc6454b892505c15c8ac0a1ab2478829eeb9c9fc5a91e000aa9408b516a0000d9eebdd0016fd0520a0006c8da481, 0x472002e0588bfa6a4005cfa39644760fdbce178269148c97515be0d0c976d52c9735339a90dbb9baa595ece50bc002e78fdbce3b28e05e09a452ea60d0c9877012b78c976d52c970b961f0f2d84d6b751c9a926ed6ebfb7f, 0x6483bb13800648c3cae6090014e2b1885a38704d4a39bd69d48c5e7a7916e34d3a8c6a691e5f18c972aa05e70012051e29939a7d665a7fb09045ffa3c0007b1725974f48f2e5609a8179c00538a357d198a3c00045059804, 0xbce0021d2b7b9372a8d4630f558efa51c10b7b0155dd99c17af3e27c501e48c6008d4cc6c1dc11cb79c000e59bd369428e5001422864dd0f8b166c4db24ca1472c995e0350728000557750d030b0982682cc65bf8a000609, 0xb8f8a8cde2b000b44cd99b00125a8238b28ed286036c6923d7150005c965ca2d1abaecc4284c622efc96fc602e261d4936d4537cb148000f5472b1ab710b7b01543ab9372a8d591bbb7d231de79cc20a95aa4528c7635079, 0xaf31ae2ea95c580028e1c123084a9c56310b7ad3ae2ba791d69d579525182c211739acc715800bbb4708c538ac6214f62e4b2e9eb14dca93f50315d6e937182315f2bdb58b158005c965e8e02aac6216ef9174d4de971331, 0xbce0028e02abbb58c42d1ac50461e6a753538a6f960998c45d6fc6030ea4914e2900146ab1885a398b314e290014694912e8bae2cc3d056f48a6c25df0f27364a629662a1045c9807d8a40056310b4723046622ecc4e6d84, 0xac62168e1c13538ac599140042c8a2d975c87b0f6c75c5a000155dd99d8323031e89918f166035497ad8ea75c580023031e89918f01e27c580015bcce87417ae487ab95472c8d6310b7b2f3a92c578a62ec6b9cc2094ad2b, 0xbbb79e4751cb2358c42df0c597b315deec4f39a90df2c0d1628d539c0b82ebcde70018b69c563a39774155eea797aa9d4755251c6305f222f826f7000a380aaeee2da7158f14deec121e4185f293cf364daa44eb27ef7000, 0x22918001466164514df597a0ab90b65ff7ad7f50197e8580b592e090008314ac2c8580029c51a16758c42d1c26e868185846194148a2df8c000859145b2f89c1683dbfd818001c13d8b92cb9454f42caf700056f33a1d05e, 0x10b4709b830c0cc3313c642282c8a2d975c85b114ab693c1b437c62c0c00042d1cc13192e549b165500a29be8cd65e82ae4a08e2cfc947c161e41849e2304e9d2e0900189c32b266645a3058001674e2b1885a3946b031a9, 0x7e68d539276785d2e29001418a3e090010c96b2d60004916b2d60002ce9c56310b47304e063524608a002164514df597a0ab92821f928f0b28d539276e97030005c85b2ffc607ad7f416a032d05f992c018590b0000b3, 0xc5318302a75c5b8bb17e270de1964f33264c380498f85e779c000300f24624f3a52798bc005062784f0004e6b761b94ce279cb3ac3ca7e5927da0b62e0010ea32d3b52b4f64262c57b8b4004a4a7caa65162c00141b14e29, 0x4fe75cf2411478002c3ab7c5d77a69e2e0014e2e5d3a56f1a62dd87bbb7aef53f3bc11d69fd405257d7076270818b80043a0bcade675e72282cef748e00581a8e59110a2ca73521b76b60df2d69ba26ecbbffc13431721f9, 0x28a6f88a09ba0b8beb650ca08e2e651541d2d55aa800afe849c9e2f0007b0f6c75c5600247563a39182eedf222f78313ccec577b00043abcf4f29d45b8d217ae49140f5472b1885c5d7b2e5475532a4a65c6353520674a3c, 0x6ab39addaca5333a24f2946aa00059d10164516cbae4c566fa8291499d4e0760fdac62168e606a794ea163556aa00059c75a384ddaac64b9550238c6056c0be4f6270dad54001378d316eb1885a381b94ce278d00bc59471, 0xac62168e538a7577859d10164514df597a0ab90f6bec3530b08a3ec000adc59c75a7172e9d4698b761eb1885a384ddf64710051815b02f16589cdf06d09e19dffc1366475df6000aac19c33800b0e451f630ca52fb00005e, 0xa56a2302cde9b4a16ef00056f339e6debc50d540023c1d92383d23c0010e82f5e7a791a62dd3a47923a38df18c1472c8dec1671d4012b6164b61aabec9cd486ddcdd57a9726f4dab42b126da3c000ba52e25c00172ec3ab7, 0x14dc9d0062580028e02abbb58c42a1a0618a2c230cc4f1924b5caa0a45d44540a095ba4dc60a0f7b6864a418ea3c6312c6a2318001246a2d44002b799c704f6118bcf7b0003318c645ecf03e7e579c0054b9cd484414dd, 0x2318003cdf2928cc66ebe324c1b86049b2580001334f93600184b516a20028238b260d44005990bc4528e56310b7255bdca6aa9d6675dda968f231dec18c463005f6bcf376bfdc1511456194de9b5318962850f360e3512c, 0x74b0a9d5a96c000028e08522958ee4ab7b949aee3aa599d52d091ecbf8b926ed9747ea216c50ea2b3686049b24d7b4005990bc4528e56310b7255bdca6aa9d4155dda968f0962921f44b982b518bab5ae1dc4bf575d14ddf, 0x5acb6de7bca57313be722f679aa8002296668e02a10b58ec8dddb9352d1e05e56f33ae53554eb7789626b22d71ebe3f2bda31afb600aff65efe2d89ba301443499b4498960005c87e4e69182e28d9eb5fd20080cb40f6, 0xb094306463011c7b57259728a31eb0c64c2958400275bb2adac240f7ff8c000114b3334ef5b55c50d46e26280017b54945d8d777d32d2bc0c20b1400081cfa4b460600045a0657cbda001f9b55a1943ac362722f31aceb55, 0xa1931863945b2f7fdeb5fd64880cbf5f284c03420632001666eea75bd17ae8ab51c5131b13e310009d6ecde5b08fff14000258216b1d1cb236648a5dd47817ac3e28bd1585a8ccf6ab7af0a00056f58c42d1cbbb766da5f2, 0x99c452ccd1c054216b1d4b8c78c8e0e330dd89c1780d0817e66ea8898b36942ac48d760e6dc815798c800114b3347015085ac752e4bca0510a926ec9cbf37cabfe27bf8142e3e330014fea05caa38462b1885bce7e4b59d5, 0x17e4951b3497495fcf83fec6400042d63a396448a5c9b328f02f61499d72b19631bbd8500012c10b58e8e599229776e4d4b47817a675cac638c9490fa25cc15a8c5da1970ee216d45377d6f5f29381b8f1b31c64002e4dca, 0xc4e139993262d1688005a29e93cd47cf3000216b1d1cb236648a5ddb9352e675cac6377b192123838cf1a000a38462b188554a9ae4bdc77e4a20b8cddbfa2fcd336cc660028e02aac621552a6b92f71c8b288af9375cebf2, 0xbd472c892cc298d2d1082bbc7771892c000216b1d1cb3358718ccfc62002a5e349e761c42d63a39646cc914bbb726d14d3bd78caf69dda849b293c998bb48942da6b44002c3885ac7472ccdddbd1585a8ccfbd78a3035ed, 0x5a2660cc000b7e839aa00056f52df1dc9b95339a8b0525d0248a3310dc142522a95213d658e14548fca4a4ae24ca100f631132d51ac8d503c000133c3c62000253c3786002e1241c28002e2275c44f36d100022952ecca3c, 0x4e2a7950193330a3d54a909df21a783d8652fade7cf54f916912a23106120e5c1d6b294c0f000a0294d29800ab21260535900140aa99cb3960016a2e6090120002d45a620c41800aa688d118005d49f13e000aaeca594800, 0xb9352ee504892f271445434a6d6400545a8e94ea4253001516602530001b8f1b310900008a5990548f0964916a3712e1b055c8a4aeedc9a961795bdfab94f348c2758bb1ad14879be4f8c0f58db8cd5135aa58ef1f01a4a4, 0x33525ea3bc07c61000f00004cf01e0000094f01e0000b324502f351b86a4ad1229be517572409b92d66c3d4709150aceb31af8571f38586b2002c3b51b88a4a4bc9c5128313540a068dfcb8d470014902045d930a9205000, 0xf2f35f1a71948f3d47d479db4d6a40005a742c1ad47000b3d688ef1de0028e51e6b20028e0120240028e010020002cc9140bc8f0964916a370d495a24537ca2e92ea25430b6adeb88c15725dda960a80f359b8cd5136034, 0xc232440f000229726a5d9947817aee92c923449493056a3431725c3b8968a2ea2903c040093598bd482c6dc66a89b29147706949d500ef334660eed2ba58ca54f543c0b4ba98532a695224bbc0510a2529c0a03c0015bdfa, 0xb2e5144bd0c2da3b0cf53f2284b8d455fc68000d4087bd800002809481520002b799cf36f58c618c0000f48e10b58c7651cb328f02f46022e4b182b516637e88c12c00123a8e46022f777025ecc4e4b00059947952c0f0ec, 0x930a99484b07680026751aa32ed234296a371deeb24753d1d2443bb166484ab3f59fa7a5da000a047a4f48005b8558ab0005b940c90921000491ddbbb000491da3b4000b8cb09610017b31a33d73a7b9094cec68000fcae4, 0x54ca42586360017b0fcae4b2e5144bd0c2da7b8b09c299c9e9090b26db57df3a738bb265454a5930a99484b0c6a0028d519a717b0fcae4b2e5144bd0ca0f410b6b9d3dc586672126daed0318b2abe649f3a73ad7265454a5, 0x9ce3f4b6d63c6957c32333b691764ca9251516252aa65212c31b0002282ce2c45d56d8d00051aa334e2f61f95c965ca2897a185b71a5637683f476635c6c45059c588ba9ce09ab67680020655f25d16139c5d932a2a52c98, 0x12f43283d04a0a5b5da63573ae78f716199c849b6b4c56d1764ca8a94aa99484b0768002f61f95c965ca2897a183f4766363dd8d667637c6a000b0a126cacf4766370003b0b6ba63498d8cf365229032af8b85251771b000, 0x22d5f3123f27fe5c6afb2407d8100048ea380a935aa522d5f1f91716493188be36c6e00172bfd07d8d71b0003f2b92cb94512f43283d04a905b65b97113e901da4a0938d2c5c2b611d04f1a800a354669c5ec3f2b92cb945, 0x1d977442d63a388f02f2b72583193ae046a2bc64fa6cc484586300056f665a8dfa91c3b182ae4b2e9e8df5dda380a842d6354b8deebdf20f3161f1917948aa5480729ea310952f15e20028012a2540024751cc098de4fa6c, 0xc4ebc40002f1441022e46ac0ef04004ce8c118d5248ea3845eee82a63b7c89660701a706f5c7a0804614e5e79f321ee09e94e2bc5faa3e5e20017323e47c00184af15e200091bc15e2002f96281440342012c0016640f48e, 0xa480cab4c7ec0800172118b0eadef3b3105a1b42786e7ad110b88406ff79c000370b311222000b0eadd52a6b92ea260537f2e28d9eb42640779c002196f5411c5d07261430b196300123a8e46022f776672f14eaf36f5bc1, 0x54a9af0fbec001192f3e04ad20b5d719364c19433434ad200172118b0eadd923312e264d52a6b6fef61935240655a63f5690011930202d7ac64d930650cd0d3020005c965ca2918b0eadeb132466227c5a99354adfdec326, 0x663712d1089af85708c5df30d2662eb1db6c30d455f21455fda4dfc6d936c7a2f100177647085ac7472c8af1b0ed56f581d7d8bc4004ce56f34e67becac22ced9d6310b470471ed5c965ca28b28c800cb1918ad2ff630171, 0x92f485444ddc50001229c1c3e0029fc738e01df0200091d470156378c925a4fa884d925c8b02ebc989ee95e70017764751c4eaf36f5bc1c617b713c5809ed54000c6b3207a470ecbbb47015085ac68f02f46022ebc582b51, 0x10b58eb0b5599e260005dd91c216b1d1c99cd56f3df2c084b30fc588cd74b02e2892d27d4426c52b25c444cc1100014bc815350febe20d111610440005a4b402c89811032606c81534220000370b30fe1f800a3964552e33, 0x17764751c054216b1888b0ef344c4d3b917aef6de6c4e9b1358c925813e504998bb192d302e1873cda48c441e421c3088000b72859082100028e02aac621586627bf845eb712c0014701556310b5bae3917bc63240048e, 0x8b1262b0e077b3819f4ce82fe220001174c589e335f2ac200281a624c4002e248e1924b1c34db445034005bf41ad54004d3bbb23842d63a3979ef90988b11c2e91c1bbf8a24f89800158c42df21451c0200fa01b432da098, 0x56c31800464a831a2b2898a871814b29e8ee26000488a7f1c24647455e2600001e91c216b18eca396651e05ebba3197888860ad45725c4b4534c4c58779b722f5ded7e69b135ca093317632355186a2a798c441f036f9040, 0x81a00313c0d0f317206800b2eb90b61f9274a91d2b25333034000b3b6758c42d1c26e8681858461989e82d0471741c9850c00631ca2d975c85b1148c68b0ada2e46a07c1a1feb323aebc4002d40d01a0006270db82e2e466, 0xc261640d0002ce4751cb22ade670985e339a90cdd51136a6f2b98d71ee952b28eebc4005b3bdcbc606b055c965ca2a7a164bc40051c2302ceb18850062c8a29beb2f415725047170b0fc947c00ff60682d7ac3b8ccba5, 0x91d4714a2a4c1139992994406f62b08005a2650ca0005b1258d69bea2a5f14449791c2168e02e0dee122e56e13ead827bf798259223cdb588fdc002e42d923a8e46063d18d5245d64a7b4ae5f7660f042040d8d53994a40d]
private def sub_c_0_3 : List Nat := [0xb2ed4606b848d76363f481592e100048eac6214598981646f96c59781ab90b61f91374328acce5e34713a9edc3d2594425c92efc2b21e12f8e96d2137afefdd980408d5173038d3709585fe97164aa6e3dab255f21dc2000, 0xdaeba2e19356cc9a3306518c0006322918c0009b8b3ac62168e003164516cbae42d8f0713a2918d1615b45c8d40f8343fd66475e068009baa212e5a19b537a6dac47ee000440b303d23842d631d96651e05e1302c96c1be, 0x54a5c51b23f7acb7d01e2384d2829240d0002ceb1885a3800c5914537d65e82ae48587b62ec6b5311fa40ac981a00059d6310b472068032302c8a29beb2f415722df2d97dac333045231a2c3fd56c0fa2e0c60008a46302d, 0x117702aa44d48323340d8580003b82f889034005c4c458648c3310dc14016b7f7ac5c5f600016723a8e5910062c96c3f7a42319f60c6001035f63ec0002ced9ab7ac62168e1c142446206b055c965ca28b28c95a6303fd, 0xa383b2b18851102cd78b84b0e31982b515c86fae1dc4165192b0aa592ea26b4c5d45371a164587fa0bc8c0880006f85946454a9aee25c3167667116196fe5c6e33d664a0b41f6349315a4005c4b8723a8e4607d88a616561, 0x10c89e06f5df584005c7b7c095c2000b9957a2206fa2cbc4000ec1108f11e0003425147ed6310b4711e0b31654411e000b974e29d58756e6846344ebc134eaa978bad105c592e478002f59757e63180005eb328f00f48e, 0x6080023bc7e5649f63de00000b8eac1bf37e001725c07a0f7812d6909eec9952360ba0a25f58a4387d6155e70001521542a0009b135460ad2000c598897d584002b7b0e2768a8f1342b6136d619303082eb0405c13e22304, 0xb7c136d044e9f600283103206002ac103206002bcc9310b472c8ad7a20275c543a8654228acce03b61d5bdcb8d316e3accfa74ada7dc604796217884dbaae12275245c87b5823eaac379cdfa03b1f031ea236c00988fac01, 0x5e21357880067724e8e5c0b234421d58756f72e34c5b8eb4ea7dbd004b6f9af5b6c5f72026af11c13ec00025864ffd78c60b3d4ad85adb10475ee84164cb1ed591e08ef3e9d09419f33f166af1000ade2dd87b8040c17571, 0x89132b0027e5e200234c5b6bc8181729a93062d5f2fb1c7610e69125c94112647598aa28718001c6399b14deb11484718005a03987300010b472b18ecb802fcc436cb40002ac20640c0019ddc07a0096df35eb6c38317dc8, 0x930d782e8c2200c197db491e830800309c5579c00079a0a37e822ef28f75400578afee4ee80005aee284ed79926215824fb677472e0591a210ea8453c8d31d69d2f12060bab8a06b7c18826c71b91139f52b6b413742d8e3, 0xaf324c42b8ac137419dd1cb80b5e8843aa2a40cdf82eae363edf39dbaa18826de73d9469720c28c0a9305c5d994a66de238c01142de000528a6a4060b001418610c200173eb1885677472e050722451e86584ba0be83c830, 0x56ca62358fa000b8c4688d0000f63259505c0f816805a734e0b5d075c94131462a0000b81f03db3a02520628000f41af0b6bce0016bb8a13b5e6498856093ed9dd1cb81422862f1c13742de3d06bc096df2f10002768450c, 0x5a0ba5b89faf87541ec6400a026cad39a7018f1550cc47411c5912b08ffdd7cdc3842347d33d1fe4c1bcc908b8adc764e799cbdcaf88d0002f9bcb790015607f8ff0009b232595a1e4187d0c7abf171a5114166ade2c467, 0xb1e2358586209b1887d0fa0014187d0fa000ceee0507225432c25d0af31ae2ea954d519ae3c065f43e80030413b5e649885677472e038a875422865985e316e9cc65c13742f3d7c20163edf08d616188614625483080003e, 0x8ea33c1836d6bcbc467800ae20b57880011227ecb0d4afc33db929519e002831d53aa0031591a4eb5ac98458c0a754001f98fd2007f9f52a6eac980008fd201650ff000e293a91aaf324c42d1c5af4404ed08a19662be100, 0xf365e4f2e40dc7571580619ea56730c20015e5c50c24eb1ae2eb0413b4228649310a46ae82d79f6cee8e5c0a210ea9c8fa6bc27c6a0b6708134592d8b2eb92ff1d5c5697867a959cc3e800588b804693ad6b6195b235c5d, 0x4eb01a2ed691f4b92cbad81657c08b02a61e4c0df9d5000a0df41300010eb148cf8c18147d000a0c4c0678006095e649885a38b5e8809d715422865c06773ec6111a4eb7423ac5d8d63eade35eb7c351c256409a2c98c2d8, 0x1104b91e0f12be5d6fb8a23aa318268b25b165d7216cc5233c7d46056cfa232d695493ee09d7c184001f44fb64a1bc3749e7d0002b4aa48893ec00508a196628a90337e811cb3a584d2351c5bb7d000249d1c5af441c5508, 0x2bf7e6de0008c7422862b58bb60c6a46abab5f8004698b783a31a9a8f4a895aab500133a4851c609832303e800045c150f12ea57df98a24eb0198eb0f4d55f08b304000e2a1d2d7864ffc4ed799274428e08560830acc8ec, 0x6195b1c982f060036eb275a097a683de90015fd093f372646abf0006125dcbb80087546b07dca7d00016bc9010b58e8e5917150eacc8ec1108f11ccce18c0a93abe8b9372afad1a8c75f872d21c188e400175b7983000581, 0xa71701c25e956f61ee5c4e7cefaa9d16ba0eb92825246f51d669a01afd1823884f64f5c71a0007094e2e04ceafd7a6c7d7107c0b417462a738d002de90014e28d384b815c6fa02db3ca49b6be7ad78d0004ceafcd7adb137, 0xb1f5c446dee000b5c614639202168e563473701c51774c0ad55be0999cceef73d6230401ce9770017256b8c29202168e563473702c8b8a7080aafa97799cceebf1a9bd2bea73082be61e695c6a5285dc005e9c698baf4800, 0xba18dc9d5bebaabea20830c70002e0006b7d7557d36d8820bf1b800a968e56bc9010b58e8e38aa11432cc04d4c02c95aad856f826cbcceba0b919de2bbdc27ec7e2ec680002a424c5c002835eebdc002e01476180c1af100, 0xa0b6131d21a48363edac23c6e00195c5d9321e4182858832520363a000e119ddc0a0e448a3d0cb097431bafa6db01b1b800a8173ea1aa44a71764c85b50a30d832fb58a6226d639000ceee0275b6976686584a0b411c5947, 0x92158ee4df5a38215c2463a97702675ca6775f9af571c6f1a62de0ebdf8e31b8006769d6275d6afe10282638c7000089584a0f432e02fa11227c69b927dc0971c00005218ae7d1c10b58c26b8499cceee0638c738de82187, 0x10b472b1a39b80e2a8450cb310ca8ab3bc68980592b55b1826cbdd05c98aef709fb7d6489d0062ee0019dc90a39701c25f5afcd7ab8e340003091cad7920216b1d1c7145df1a637b0eadf1c4182ee00307dc070889b1c000, 0xb955024b538c141e57d31ea720b9af13743561282d047164eda50c06d8d247ab4a0010ea9e44ca757b800490a3961d5be3889d648000c2714b5ee4be82ef3395bc698b734e67e0e56c5dc002d7185725f417705318ea5c90, 0x8c051f040c2001418a3947000e126733bb8141c89147a19612e85055f4e2c3c93a8d57554a4068cc51c0038499cceee050722451e86584ba0ffeeaafa8d503c182943d96da734805c962101acab2ef96ea80006cf95f2800, 0x727338e0947000b5e48085a3958d1cdc01844ddc5508a196615b9c206133a8c30c67774026b84ac4d2afa147000e2a1d508a196616b8c2921472b1885473700bb8010082cdc259299cceebf35e20163ef76096942368d463, 0x3824ddc9b3b927472e019c6951c5b686250945a4c5160004dc17e2fac4d280045b2ee1bee549eb92ada38a390001b8283ee2ee000611377150ea8450c5af2411cd1cac6216e0147a791a62dd3ac1d18d5a86f1a62ccce592, 0xbc18471a2c001689a3346000614ce382e28a3d798ea9d61d53ca7516e49885a38b5e8809d26f422864327ff7019ddd047345844dbe1a6e101284d8275b11c80099d24c42b3ba38d2a8b5bd9833005f87c58ac1a8b000, 0xbd40021d38aa794e8a3d798eb16e34c9310b4716bd1013a3089bc3299c7051cd991d8220975ea2ea68e8b4718c0134595f756cb62cbae419f75592b305490924f5bb5328e4002e439b5f0ebc247fc8da120000dc1be4f5d5, 0xbd4ac53eafa1271de285d53ecad97236d2fe1957f38800051ebcc9310ab5e8809d1844ddc55158d316e3aa754728f1c45f4c56b92cbd245b17391c8004eac303104dbd4769cec0c04b7d0002e33b47680027581ce7f0011f, 0x28f5e649885a396456bd1013a4de1d508a190c9c45991d8220970c62ea134595f71457d16c2b6b2f75572330c526fe1252104283c6219d6c06fc0009f112ff2fa00056f33a49d1ca217019db0cbe97403104d8f321240384, 0xb4075e424dd9cd6ed5e8cf00051ebc9bf8cb0ea9cb8a4ea8e55bcce18470a49885a396456bd1013a4de193ffb323b04412e18c5d631569164289522d856d65e09ae484833e90dbb9bb8b4678007149d51cab799c308181c2, 0xba0188268fa8c55a5c22e4c0a4c2cbc7e9016816c2bb9bb6f4604db0b6bc8a69bf000e291cab799c308181c228f5e649885a38b5e8809d26f0ea8450c4ea6fe9cc65a774f7160cfb80ced865d00c4136b4b84bd44c2061db, 0x18cb60591d500033dc523956f338611c228f5e649885a38b5e8809d26f0c8dfd991d8220970fa8c4b9182597164b60df800472e2a1d539a774f4a3d7919f1755bcce1840c0e149310b4716bd1013a4de8450c8657019db0c, 0x28e276bcc93a2147042a3956e708184ce19e6fceadc0676c32e806209a3e9c22e45f565c372d892c3002db6c5e43d44e80019ee291cab799c308e1147af324c42d1c5af4404e9378656647608825c5d47d5f7144b90ead97, 0x18e3e96c2e4b2e3e80046b8ba3eaef1474d899631d83903044fb0fa0011ac8b57c40757ec1c818849fca38008d7176b4916af957d525838c12054c0fa0003094c47e902b24678008c7181520c2001422862d7864e2861137, 0x7100028450c864ade308df5771669ba6c3c40f9f92f2001418a42bb001332722b4472002214118b4754001475372053f9f68226fc004634d878aaf9470014228609da2558e8e59120c3b2ccd0f190b5dffc5d8d633ea5db3, 0x8b2cc0f101e000491a72f2000ffd6bd08a182746450f1f42cea58c75b165d721bf28ea9031d12a39646ef106b323b015563b311aa3d4815467553f4cb472bc9c44591106851c8000549b0f129722d7b5f949c9ce46446b30, 0x1ca078002e44d87888b5ed7e480d1b03e8550659827e0a732c60800472ffd6bd08a182746450f1f42cea58c75b165d721bf28e35152063a25472c8dde20d6647602aac7456664d353525e4e2881824a26eaf2c193180f5f2, 0x37d65e82ae4a08e2ce694884f7e4e10e50014228609da2558e879065ae220d0e0c99c30400508a18276a58c75b165d72063a25472c8ddeb9241acc8ec1f42cc15563a1e3216bbffa2a51cdf81e183164442b799d72b064c6, 0xa443062cc721ca3f5529489401e40f000b2eb90b64c6332caca4000b9352ceed42a4f286cfa8c1fa0022c8fdac62168e02ac19336682b61cb34e321a44d74308b572af8fc8728001fb58c42978b793355b4d334943063945, 0x1e38316c5f99a631ec70c10014228609da25472c8d2103c41acc8ec1f42cc15563a1e3216bc328e51bc72d670ee518965f91484b000508a182768951c20d664760fa1660aab1d91a1e3216bd15a9777863ad803d26542dbd, 0x5ae222d08f199c5d6fb94893ee94f11bf000a9535bef2900028450c13b44ab1d1c20c3b2ccd0f190b5e8ac646117726326b22d7b6be58766181096000a114304ed12a3841acc8ec1f42cc15563b2343c642d7a424b0440c1, 0x22e5c4ae3fd182002191460ef42286598bef7d11cb30748ff08408d6be8e40043228d422861e1af878963b5f6924211c8001833768450c13a3e85992c18eb62dec4758936cd6d975c89e544512a3841acc8ec05558e87d98, 0xac7470830ecb3343d6b8fa16607860c598c0221824ce9a6adc0f00003d4228609da25470835991d83e85982aac743c642d786545460cddb7a4b06386388eb6061ac4b2f36d721f335a6fe3946f0ee5191cdad2f14dc64b6c, 0x99c5d6fb8a256d1709632507cff2be4237ae8646080019f1ed592a39144b00001ea114304ed12ac7470830eca1e3216bbffa2b164442753463048a0b3006c786106364a572fbb30aec324003f381e5e060800a114304ed12, 0x54380729789bb11efa3be69210848b121ca002e49942e2664ae5f7b94775f95862f0208963263aaf3822c5a7e86fc002e84c64b00001ea114304ed12ac7470830ecb3343c642d77fe2213a9a31824505980318e18d6c1a1, 0x61041accd0fac7456d9cc63ba208761171c119e193ff9a21e55d8e56db71ecb12c3aa1a179afe1f0394002d7a114304e8c81831ca1901e56d3455d87907d1bc83512a39666d9d631d845e4a126b223258450fa2b318ee882, 0x8cf5a9840c75b165d7216c56d1bed98e0acf44ab1d1cb2241876599a1effe8ab2598c45cee8821ca024171e187ef5c963d93ab6adc698108a8d8fb2c97f8cc9b95763aa0028450c13b44a8e5915ae3040f0c88e4ada378c9, 0x88f2b1318bf0845f17e8e5000c2531a6300048de22630014228609d19032460b0818eb62cbad703d1c95b46fb6772666d12ac641876599a1effef287908014c385ca26f46f194c7b768e40001e5ae3268450c13a32060c72, 0x18f1be66ad8b660a8df9d5472396c0978a6f7d08bdfc92911d4281e001455ffd08a182746450f20d666890eca39646b18c95ae30633c7261159c0f2b68de31d6c5b337e756cbae4054381924c622e3964a36d28e4994289f, 0xe03940001e2bf33a8450c13b448830ecb326855bd871923940056310a31a67cd3aab766da2b6b09432208c8192002674cd99eadc60800a114304ed12ac7472c89061d9666878c85aeffe8a81e19230633c7261159d5b0e0, 0x56cc99ec3720648e4001183aa650b8b267b0fca2d12c822fd0229d5000460153d6bfa80c4697e7e5064961d500139a90d2ab7b11d5c9bf00007a8450c13b44ab1906b323216b95f1823962cc72610ad8bc0c79a6b60e1597, 0xb22c20dfa3918eb62cbd78b30ffde6870c66100ea9198df726a149c52f321639937acc90172ef000c99ec03258e000151d5648bbef2194b2cad9933d86e40c8ea80005542286578b310c9ff9c20f2aeceab245df790ca596, 0x1ca450598031f431d6c5975c87b63946f56c0780001ea114304ed12ac7472c89061d9666878c85ae394444598cf1c98456737e8e5779c118334d5b0e50014228609d19143c83599a243b28e56303c3956b8888b319e39567, 0x38f22e3d2b35933850a9097b660cc24fc492001572279f28e4849cb38e00280553a050a4849c7728424005590930091c8005cc92513800b7e89c7d000b84954728008b319ec68c800152ea089d0014216bd0c13a3208301e, 0x17091d23a001620e3c7a5931da00a158b4425ed9833093f0e380038270a69af200139a742c95de000d233b9a6b5c002b68d61dec154b91f472c8dc15c965ee25c31ca3e95e4c59bc692909a94536209b9c20c8f71c9aca, 0x44e0000f1be16552e47885ac747059dc356c1de358c8af747c8ac9520ca1a86191492b5d14aef352bc8321c738e000e39a97264dce380056d1ae2edc15c85e0d49c747495a3d2ae44f3e63b239c0a771fe9c70017092b256, 0x93a419526070db432351910c8925268005b6c9477249000078df0b2a9723c42d63a39644599c799b1be33458af747c8ae0592a41ae033b44f430511913826a5eb521b768126ebd884cae8c0ce838e002e122744e0017324d, 0x5ec31a7000b81712e1d144928641f3d6b1ed38002a40da9258200049a71c0f1be165192a58b3b891644c0035e63228d963ad70d241ac94fa896242fd0011668d567a70bcc001c703c6f85954b91f47059dc38df162bd915, 0x20d4317e99169cbf4001c79a0078df0b2a9723eb18856769368e591167712bdd1f93b2554359069c192355834e6864d4ce6a436f66f2b8440e6da700003c6f85954b91f58c42b3ba3970059dc36095b9a7614b1ef5adb137, 0x69c002e0ae41ca9fe282fd0017084f09e000b404f09e00007ae0ae4927212b18e54ff1412680003c6f8598b238f4da881c7000078df0b28c952c59dc438e9357e9158b226001af319146cb1a7386920d64a7d44b120e3800, 0x52f140bfafda5523a8e2369011be34b55b87664763ce71077885c5a064e96ba4d056c691979de00155d97b2f000e289bd16382c4dd28007ad08cbab8a0016fc8590b000b3c8590b000570b8993334fc9a7388000a5c961de, 0x708e22683a56776d9af13765c09499bf273e75cef000afe849f9b93232e9400384b80ad15b4fc65ee48eb9df8209c090c0e742bcadb10b99cf50bc162760519c40005c677cef80004ab31f932f001705725368cf1661d539, 0x22c778005c7a6d19e2cc3aa72a5d7ed2a8f2d56e032e46cfc8eb9df742509cfdb6ae9341912b63be0001316f65c0029b46703c71e2cc3aa72a5d2689e5fb4aa3cc6953f5b54948ea3921e37da86ab7057245046c5fcef5c0, 0xb406c8d90007357253656f61eecd669a61baf5bf34965d572d0e79a78e8613761e5b42040f49a002dd5b08c277c001c703d4da1d4598cf4e5aaa978f31a54fd6d49a27ad429291d1be40487a387788f92c0ac77ecc8ec, 0xa6d4668d5cf10b58c3251c05541282d8449b255431bebaedeab34a48c3574302abab6e222c5b1a28905febc3af8f108b34f0a0b2c30000a0b610e6ae44a429a6f3c4001546808a614c0024a86d5495dd83d141883667bb88, 0x54078df46410b58eebdc4a9618230a41a1926cb68bf49b376decdec6369d620912e2d3dac32482aa4c3000022e1401f116596020e034f000b48e01c00001660a2cb001709e224d00175e872cb98c904000260c0180005d8, 0x214ef01eb8277e2cc9550cb928e1c70546fa32563bae276a586094959546d43952905a7cad9bd8505fbfdc62bc2be15c2f60c5afb880009eda7b4f00152e385c450e88962474b0486539b9b69e0024ecb15589040051c, 0xc000037542b3af0c000853bc07ae09df8b325493a86a386f8e3c64ac775ea58ecb32e21e1b4f8e0f11c4000a3964690ae4b2f6647602a99d8313d5f226f0bafcd7f7880026f5bd69ed3c002e48c2d619c3f33c70e172bc3, 0x3be002811ce39c0004ec64acb50e3454b8e1705721be3be8d23a273819039321df0017091a234001192a5dd77fa678b89df000276320eca396640f56310a71cef1beb8375c151df8b325543127710f0e63060a1cd3e4d8bf, 0xc17ec4ed4b8b32569b50d22aa1893dc1054b90efc61670f0e5228d4821b41f45895d8c5172527fb378e71d3748e9c9f388000b8ce99d30017092925200170572597a380aa9b286bf76466734fa42b74ef9ce7484dec0a7a, 0x1b74301ab010d420e7e197648690cfcd00c0002aa19f33e002aa19732e0016a86a0d4000420be606c0400509a140d5b583500142d69b5d5f20d41a8005ab5585f0841bc1e1808780015ee325ba5e7185e3bc4001472cc8ec, 0xdc86ab321a0017057209d8c9596a1c68a971804c29647f1ddcb29e20574611a35606002e123546a0017323546a002df902204001679022040023254b1d9472cc8607115ed845baa3546de22f38c30ea3c35153c6fa43878, 0x9911c3d9710000302b7b323b2fd5c15c965d3d1a2a1943878976a397ed81915434c0c00595a7f50632565a8733a9b51c1d84befd82aa09416c221a1e25d4afb9613e5c4cf21a00073572597b2b4fe384ce8c94d9dca7a, 0xac621463460130a9535a3f166f5c630007e505ebe624976f5c005991d9705725974f552e384ce8c9472bd91518d319c440618c000df464baf70572597b88e21ac3880000aa3446499c9e8bad812be61587d7c22d08dc4388, 0xfc54a4448b10655966b23804002ab923646c8c00536a1a3180006056e31981860000c0e9b50d6060004ec64acb50e3454b8c14694b43a8eed454f5d16060004ec640c0adeb2d43a963b2ccdc1bf4b92cba7a34543287303, 0x5a818430800aae48d90320001266532aa5233ba0a000a069993300055ca724c4135149aa4cca6554a4591c020012c67729c6460023254bbb70094b4788692094f2c90fc54a43c8a10655966b232ac002a5c778fd205582c9, 0x6b44b413a1570040c003d08885e09680018d4228601eb32095352664c50514504794a34d4a0614088242c8590000dc2cc4a0b20002a3760c20006301e8644b548b200c211d8023213e11c003094648c8002d45cc11c23800, 0xbd6f5bb0f12ea495cd5f8646000d0ab7aab34c78c64b9761e9c45b8d34e8372996ed86077100c2ad68bb09fbfcdd8001a12c023972524c2ec8101b5a84627dbb00084cde1c6b200001dca330f42a0000f4322064f30a8ee, 0xdca6630478868ac243c029f816481a15826a920a047514c8c2c8000c10c9818c62acd4634c648b6a663c2b08ef3e80f5991d90d2ddadda9721e3889db970ea9d460a8751aa506ea114328e32394aaa09e0d39aac02a483b, 0x87544000c698b71c68d2350dca662cc688f161eed2b0bf71dc95bdc2fe40d25e1584d8858180006d0ac818008c83182cc59611469a8c3a0b20006351cb323b00f5fb6070c9ff8608c952ec3dcb2acd461d5108d316e38d3a, 0x1668b2464020016fd1622c00121e3bdc15c965ee18eca39666fd95cac6214440c9166c954ec7b1caa54edc01828002e0ae437d4719888560027c5abf62ed86591cd3afebddad82f80400267d7f6d0c8c005c15c965e3254b, 0x84edfcb889f6b5008005c15c85db0c8409a6bdebfc270017057251cac6214440bf2ece1efa4240000ddc3b870016fe24c140016668e0ec0c016581d4b13b19230543acb76c32587b82b92cbdc48057ee0a08856068064bdd, 0x854000420be604c08005bf42c858005c15c85db0cb239a75fd7bb5b05f09c0017113f050cf2f605b0900017113ed6a0a000b33470760600b2c0c4ec64a97182a1d65b0f76c324027861401686d92ea264c4aa828b166ec24, 0xb82b92a5b7f8488dc2f3fa1e247dcd449001705725992ed09c2f427001192345d152ca7a3bc2b0017ee3226b54ac0ee21bea96192124276fe9d6c391a9411a04c3966a8a591a8ef8ef1fa11b5a54085865d7a60409c1937c, 0x1f4828004644d770572597b88a78d03dd45882a46116166828004648049ad52859b82b92cb860a963b28e5998550aec3c276ff1260a4248ee8282f2b07ba68215000b323b20146452d0d2ddadda381802cc2a85761d35aa5, 0xb5e14de3a0a0010aabfaf76b60be158002ea5e26842a000f7669c02000306682b67ba0028e56310a71ed85ed0a68b000059b82b92e20608c83b28e599804a9535c2aac6214441764151dd4b468b0f7b5bf8b347e8de41903, 0x82abdc9524f4d943060804276325667876647651c22a0a82cdc137d52ec8a2c8e0d3cef91980d486b188585d5fefc9df0016bc29c2e4580002cdc137c1823254b1d9472ccb0341516637af3b74a9535a2c84900a15b7f, 0x14d9430f06064dc8e80004c3c078000ab048d732d017c0dd41ae859e12aaa500a6ca19700b15b480a2b25b23af35e40f01e0002153238920029b286b82b9310df2aea5d581c1845cd3c00026b72c0c0051cac6216f6a2c, 0xc0ef65f4cc92fe77c0053650d470155c15c8475172527e70626f08526e73afdba423a000efa0aaf725493d3650c1820109d8c9599e1d991d94708a82a0b37057254b4597ed9c40c69f125fb11d2e2949f3cdeb0273b10202, 0x30cf360c0f145cc0c8e800a6ca18155c15c9710bb61979b77669cc5afea1e9b82f859161010004154dabd89d0c1192b33c322a166e0ae4b8952c7651cb3300a4a9273be8088ec2aafef361702f08119a2c44993a98ab1885, 0x3bf6647651c414454155360b370572597b88182a58c130d34de6a021e2324325fb848e592d800a6c4bc8ad04404de9010004eaad90cc41404000efa0aa6d5ec4e8608c9599e19150b3705725c4a963b28e59950c49d0111d, 0x6740012d9dfb323b28e20a22a0a830464a6d5982cdc15c965ee254b79b060788c94697eda7b962e227e0a42433c0ee16552404a66332048809f48f4eb7908da2480004cf29e4000bf65d4afd8172cc3c4f97105cd69a7800, 0x24b36c3e87d000164efdc48938889ba5b23a82a9b57b13a182325667876647651c22a0aae0ae4b2f52c64dfb69f885cb4588290910642c0c92651a3c13a2ce9d21259b61f5a78000fa1ee6d07d0015596a07d0fa0004233a, 0x3be82a9b57b13a182325667876647651c22a0a92dc4926ed3c3e82f7734deb1885b901f4000593bf71224e2226e82abd91d9454d84e8608c9599e1d991d94708a82ab82b92a5c668b18151a28e7e777e530853a37ed9d3a4, 0x4c85f8223ce6276242c800b82b92e20e54ff0647d11d00077d05536af627430464accf0ecc8eca3845415059b82b92e21bea964765107d2ed865e6ddd9a75fe9b82f8cd16191e05ac6215475dfbaef06535fc51536c3e800, 0x63ac3eefd7c22d5a6958823af7e5ff4ddb7a8d8601265e0ef82d041664104000eca39666a5c6413a1802ca0aa6d5ec8ad66054f0cef87d4eb61c8d4d38e11a10d40653358c42b1da6ec3e6657faf878c8e9db22cb9577bfe, 0xa07d0005c2c5077c005c2a901f40051cb3358c7611710b7defa01e37c0a82cd91b934ac415f99bb6f4601266936bee506e0a131803d0e5cb5f24dba40b4180002e33e81680051cac6216fa01eb886facc8ec054166cad91, 0x1666bdc67b82b92e248e8df644761bf22c4b1ec8e546c96e6838a3820bed828e000ad83bcccb60690e13d64b60000f1be18f430b688610ab7a4749125c868004ba96d2e55220a0000fae0ae4b8cd5446c629401f4efbb4, 0x1904b1ec8e52fe8de3eb2879ce281910b8b47050ccc869f6c03ca8e000a3acc96daf719eb3dc15c9712e1d911d801cdf92c7b23951b17f79c42e2d34f4b7335c51c1b6103829a5b001666684727144b9491373836add634f, 0x8c831e8619aacf712e4a01b943223daa054722b08b4f676306682b6758001923e70a6d3c002a5415190ef21a51ca38005993bc078df2a58c831e8619a2db5ee33a976ab59ce3dc15c9712e1a8eb937292dc91c211b149116, 0x4d905ecc9bc708eb237c4999d5d268513276ad96b93b000ad97d13b30f415959be4d96bde813b0014116fb8b2776b4a33b0276001dcb3b64f1240057f424e94513b90007780f6146aa71d36417379666bdc675301bcdf2a5, 0x4147780f1be8c831e8619a6ab59ce3dc389256ad42492760010557bb87705c238bb6d6c1d646fb9372aa1053b6afce24800676e9593bac000306ba4d056cb5d95b8b0001bd52a0a3bc078df46418f430cd355acf5ece3e14, 0x9a6b5ec41ee6bcb96d6daf8ad061e80bfb7b22064201ad32200001eb891764c8c33fae1d624880002fcc41fa6be2fc003e77d24b22b000414e12bdb3bb6d6c224ba505ed7a250008df726e55420a6db6e44490004ec37aa5, 0xad7251424ab94b260602ad94c881c389f76108c9b93b0010622693746eec249800b885d513bd6930865424949180014713b54a828ef01e37d19063d0c334d56bdc67ace71ee25c170912a6746c1835d268513b22adad81bf, 0x4d727ec39deb607d00051cac645c0f5c15c8216fbdf4054e5ae303e3e845935c9f01361c9d9f40015ee339deace71c0f5c15c9710df35554b19063d0c3348294713b910568de085b504581548e9231b06426cabc4b246493, 0x2da4c257000c057ee31c88926e5abf8406b71a8184698b6a6a5500013e0f980493000bdf13d7f07ce5a440008b72724bd668c6a2652c9854ca425828e00101939859b2a3b28e59903d58c42dc108245c304603e95f08b26c, 0x938a22a1a5395c002ccddd11017a1d07aa380aa572b7b0f72de6beaa75422e25a230d1d655292954002cc87aa380a8445fb875726ee85e99d72b0151a954a4897432b8768914c750601e5add7f72c27cb8c93600e9837050, 0x92f271445434a7220005fbc040c03cb5b8b95fdcb09f2e20f97b4b9000a9535d1c0557ef012f7c4f222bfc3f72c2341683dc6b22000491a380aafdccec0572aeec6391124ef9396afe101ad8309a2035805a2a1143069c97, 0xbbb472fd82a95c9aec6e24b8d0323b80772ca814f2713315fe7f3cf6b68525c800bf7706e53310dd2ba4bc9c51150d29cae0017ee67602bf41e5adbe3aff291cb2a952124e58cae00172a675dd923470154ae54b222f94b9, 0xb8302667602b95774370500692ea4e4b7bf57edadd7f054e58b8cba00172837543c0a94e734c7510b7433497948cd554d8d57528a5d000108cd59a800b321784454bb932aa442926a368ae1a29be5176e0ae481333b015ca, 0xb1a0d2574778f950f02aa053c6616ea5398eca59aa880ff25e522b151ea4270cef1072e4005f2b82b92444cec057764e4b7bf57ec154ae6b771abfb9695c0022f331bf7324005990bc222a5dc995522149351b4570d14df2, 0xb4d646914b6000f0e574b900132598b00a3822657000955726a58880bd666e5488812a49a8dc1b87712d12298bb2e4e020cc492b99886e9100025cd990bc222a5dc995522149351b4570d14df28bb70604dca97532535aa5, 0xdd2e631b009752d8001cd2d7612860d3974002a5cf3b0eadee4d993bb50a93d229bb6994412688f2f53cac4c04fc26dba43e6b913a17b4e8001e6dc9a97706e25a230d80a5caa53bb50a93cb6bf70313645d932a4942c91, 0xb4c9b0934478bae9ce88460012468e2e5b0ef0e31b0062324e5d3985c814823597496ea56c44b16a11800124752ea4002d508c118005023a4748004aaa9722279d87b93666ee8880bd2da8ad086a32468e591bf60a93a2a5]
private def sub_c_0_4 : List Nat := [0x4e86a0c340cc04b9c005c44e89d0003094e89d0000365ce9d0000b7b0cbdc5b8005d2a0c250a316f14c5b80095552e444f3b0f726ccddd11017a5b40935124572d1cb224a8e95fb054119529dda849d293d0833548ad13e7, 0xade4bd87b32b9efdd1c9772de489e24d8a49a8a895c970ed15c6452dfe052e7001666c3bcd56eb9e48c096a3712d11869418093640c5ce002a5ab792ea226ed8779b3ce8e591a4549ceea6bc3cf9d6c1716fe2dd72d15, 0x94027c5ada25b1421a8d97a18b90c830f72d4a4c80001116642f4aa91011973c0abf752d5bc97511376c3bcd9e6f9e29c918c764690d2232749e9352b32e1b58059604eda629800b33025a8c0cb897acc34530014722f40a, 0x3f3660cf2e4a194231507d0a18d62ca8e08c688c800011017accd4b9552215bcf308d25d444dd5cf02a29990a4f48ac8c91812d46e0cae0a16742784600114ecc85e1112aa440465cf028155fb56f52eee9dda5614135300, 0xb7b376735bb5754aa6dac98840ed424249540008511e79d0847bc678ee9c6440008b14ae29800a42089738000557edcb4145ba8d901b9a7c23d88f3ce3e8002cc8eca380a82cd9580c7d2fdb0f72c5c44fc1407c0b84682d, 0xc616e10c88594ae93f52a95536d7eac9572a561944263e4a494800aae48d8fb1f00166633c779d0178d01817b7220004e6b760aafdb96b2b221cd4298420e93eae59d67de108005c67dcfb800853086554678ee9c610800, 0x692bc21087b0f81066dcde4a4a1581bbe8ba1e70a498082002e40b88420000f1bea39646908219bb6f46212a180499a6afd000642cc8eca380a82cd95b237edcb17113f050fa4e6b7620a90ae79bb6f51da088a60b5022f6, 0x3330fda782d910002e54cba36bf4000b8932a147ecbfa36a955e4cb9406407e8002536be86145136640000de1be6f894800b7b11d428600016647651c054164c80c125207ab188537d706fa0a25c81817edf99bb6f460126, 0x734c4cbf35c9540ca5b000a15425b54aa000166ca8eca39646cc84126e4688cc6799b6064435b3bd2a8df841001472b1885bed2a8005958df72633c59170321493e88e418c305221faa61362fdb5e6416c4cc52f272a12a4, 0x52b1826d000bf7091cb0ee200d696ecc980c4c63339ab2c5f9ae2f8065324005fb848e58800ee6b52d898cc9000078591be9740022cc678de71d3991980d7ee123961de4cc8035a96d39a90d2ab7aae54c4999720016ed96, 0x9cd6ee90ae79b5376de8278eebbe72ce84b80d43fabd570680c1b029bd36deb2c1358851e8a1d4417121e0aa082001732d009448d68acfa1542680d51162b807e2d91543a6740aa000c261e43c00139a90d2ab7aae64ca98, 0x2592662828a2fce364c367320b040017585533ac3c3c00045026cba582b64002c199d61c29c2a9a10097b990582000bad7f6d0bde032c1000166ca8eca39646cc8412281365ca75b0e46a674babf7091cb0252003b9ad4c9, 0xb48e61cc0017092524a000ba9392720001061e059b2ab040f0851117062cc6f3bd6c2032c1000164208ec58218e1d51cb337ed6c82ab2b6442f4598cf1be9ca732330194b8c89b4c3e3cc6905c1bd4fd6d07645af826c, 0x37c104005c9b2a18c313e89ee002675caafebcd7bcee0010f2ba05380c102bf80a6b60c25c800b2b19e2cdc9a396440f56310a77ae0dc3b88474319bfb6014c205ca5fb1ca8da6b5253288b47bb5680d3924a852fd4e61cc, 0x8282097b02da56b64005958b33dde6937bf60a987af7398e58b8c1407c6d5f382e05a9b004ac10016562ccf7b935fed6bdd5ca320fca92666fa0d41cc000166ca8ecb321056cc3c58211ae4c593992e6774f75ef6b6d7d15, 0x811c80512e52561a1950eb87430b6ba69a33ba86b6500ec945b2c1001430cd1948b7899b39bfb2d434005c341b891aaa0564b194ca1bf6b965a77000b7e81502800a1941e82505b0840106b4b41a002fd82a72c7d0b889f, 0x8836609750c74c5b687800b2a18c314f78c743620c6a06116e34a9aa1a0003b8793e916e34ce6b762094c9dda1a000bac2a99d4a55bcd39dc0028e5991d97ec8a02a082166cad9108cf362cc6726f3dd60d74be40c16cd7f, 0x25cb040051cbf6c3dcb03e8282341702d3f36617250ca105b71507d0a104f1a9a451d524005951e36062ccce9a100a7b9a478f43094d38000b068e5991d97ec8a02a082166c8d759dce58b889f8294356caf605e1dc4683e, 0x5ca7e0a56d7fa0ee87800082166ca8eca39646cc91458207ab1885b82fcd7217608d166339dea1e6fd60800c0d7b49650f0010a8bb1760016647651c2280a82085958343e9c5492ea5e2154ce2ecadcd0ae4aab70620c32, 0x52e0b88b12c7d3140bfc500000ed7bc2bb5af768a8c846b528005958df7ca2cc7256d52431af387583e9cc9f05c1beb4c3fa92002cac595ef0aed6cce5cb83cd45490000aa33c596676c21d1dea737ed4bb0f8191e63484f, 0xd6002cac6f8cf1668e02a79b7c89bc50b834568401eb5b4317bd370c60ea1d3eaa72a5c1747922ca7d0bb4e700650683651a0001e6937b2b1bef951c05519e2cae4a1e216fdb0fa9352a28063350bdd72dad8a00008bc62, 0x326ea1f70258a0000923a875000017b5baff3395bd299a70ac000c16d15fd0b800b2b4722cc678de34026cba85733aba4d0804bded68a4252b96e0d0c6666a21d53952ed54cd479648d694f86b568c067e0271a0002ab06b, 0x648c014a193b2d2aaa48000b3656cc8ec082b04680880bcbdebfcce56f09e8a8a35b134e922e43f342060ab6a396440eaddb977ef0d53a874d4679bf78b91a8951258a0cc1921d239c3bdd3d0f0001bc34497664c99441d0, 0xa48ada842e47d47e5a8b1e8b91ab0d06f8a125c9450f001472cc8ec0b365420ac11a0222fd85eb22bdebfcce1820755bcd384ead9ffd0f8c1525a8c5ba941bc27c13a1e00313b246004dcc9d96954b1ea50008c0c7a31c6a, 0x5c97040f5fb7ff0a8bacce342adeaa8f12f1526772c1082166ca82a882c3da8c3a8b74e837c6082613ebb00099d3415bd3ca92001608410b36547651cb236646805e1117ed0bc2b5ef43ebf82a79b3380ee2156eb7669c27, 0x9b6440eadd3f2cc29baff3a4094800ee263592cb31392ede03f2883a04a111b6675a6c12fbd244600174a5f4be002aa1b036000284d0aaa2da9b30ca6cc002bcd3704a4009d444b1c0003684f8275e40051cb323b287976, 0x1477ed6ed7609b63a3053a874d4679c5c8d44a91186f0d125d89b323a04a09a9d274e4d40050f2eb33a150592f152560d95a38106770f1342adeaa9765c9705ffc325b145451d991d807afdd8e8c14ea1d4f3254d4635576, 0x8b725c31b515104a2124728b91aa6eb7f1e348535add8a0da8005fb72d05046b66000079119be5fe002b1885164fcd118005821042cd951d9472c8d99a1e5d4bc42a9dc5da6701da923c5722b7343706aaad8a2affe1901e, 0xb334707613503c1070ad08a19661b314626e166cab6ac1319e68472b02d45e6c6209a0b94bbd690065163b6a000166cab6a0df7562e3518751a69d297b9719db5000b334707613503c1070ad08a19661b35fb582166cad91, 0x28cdaabadf209b091fb5694d6eb62812887516e34d3abaaa5ee5c672500028450cb30d462e06f92ea20944dd9512b1d42c4388e6c940008b10c8a3461c13756394626a3140004644b92a12d2798c12b1363ad000b062c432, 0x4620009bbcd1e3606badb099cccf0783b8a0000b889f33c8b00051c09e0b5b522c1642c8005fb828fd9b500026a1047651cb3207afd92809e0b5fb414250002ccd1c1d84d40f041c2b422865986cc4defdc32582166cac58, 0x39eb9517c1e38a8826f5a6000b8eac1c538a0009b9beb2b43972d0c351189aa99a862eb9eb576b1c002c0cce9a1008d2078a195d8002b70f01e0000368630c400137b83061e6c501e3605ee8c893274518c03a1e002e1231, 0x38c0002cd991d965420935251470df223bf6b045922cc2ae59fb569a1e13535bad26f162e258eb4d08c174623516e5444a99492b547ac44412ce57b9b54ccb5968009ba494e73a8b72002d340345a8be6eda600073a6edbd, 0x26ab0420859b2a3b28e5992506fae20b24477ef0aa2c7ece5ab4a6b26f43dd6b2d7f871916d8e9bb69859000b7b16223cde93318962ab60df36e2e230b4c002dedc15c8949624dbb1c00201c1e38a710e34de38c001691c6, 0x4dd16a2fb7b63a872e588f37a8643a0f816a9cb376aa66ababd6b4c0028e2ffc2b7ec9432db4cc3d9680026f6568e41879b58ec0c2499c18c1de0fb4c0009441484818e1d516a73061aa83aa2acb40004d97509094000, 0xa2a10a1950826eb11104db736b1528abb1e4b91f81f31eac42de000b7b3798fac529b36d8f80024a739885b90004d420bf604ae589b859b2ab06b48b21d9666e21c6b4cff211b55a730e8d42885cb2b42158e24a739885a6, 0x63e0028450c8644d420bf604ae589b859b2ab06b4bfc0e100e0f1ce38b6f6d24de58842018e0957674448af08e5261a88d38ca1c000432a114549bd990856e6deb1f5896f26dac54a2b903816c1e3825713f035a1c0005bd, 0x1d9665fb025ad2e589bb1f4b8f36d3581182c7c003f604ae589bd0f79b0c878d8142b342d300026a105fb02572c4dc59059b2b69a8ad088654303822f807078e29c4b4937adee09576245621080631ca4c2f06a234e1d539, 0x26a3b02caffc2b7ed60d95b222c996bf663ee5935cdd26f4856eda609b6e6019ce388cc20f42faeaeb501bd82fcfe8962628fc2c80051cb2348516a4e84709901db90004ddfb569b4cf36378f1b4c000591355821042cd95, 0xa2a1c1178700004de01c1e38c716e25a4c12c7c00059b2a2ca2c935a39664760415ff7ef0ab961e21789bbcd583181fb04fad364492d21b7300ce71c495d07a17dc12d880d31bd84ba64d92a63000ba92ea5d00147020d99, 0x836649a8ec5ff856fdac1b22fd9cb56926e3c5e6a639ba9718f87065b63a6f4a658aaaa510700011764ca31b1d08e90a4e407099968000824d68e5991d81657fdfbb2a2ca2ce1572c4dc78bcd4c73752e31f583181fb04f, 0xa185b64707ab286a031d95920e748a12e818e993ace76662c8000ec3252443800009f6782c800b3347076059b2a105609355ff7ef0a8b28b318038128829090168630bc3c587d168300eef7463c0610400059b2a2ca2cd1c, 0x91c1e8c94b72e227d490634c71b8afa12452db5f3c064c6002865074ea239f3b4b2c298c00594b2b2424707a3f2b92cb94512f430c950707d2dcb889f52517404850164239a59616cadb6d9a737ce4d4001f95c965ca2897, 0x5241e8319f9350b92cb94512f430b6d07325410c3d056f56109aa0e8b367931b9d1644b9d34e745268a4e4975132955329096025c001f95c965ca289796e27e4707a4c6452d9b3d4242326726300143283d0430f652cac90, 0x1716c029dca47e9ae872e5a181c19282a06825c16d756da5c8002d12e44d40004191c1ea48b51b83026a5d95229726e7d998b3029989710b3032c391ab940f6872e5a181c01503412e2c80003e05a0ba5bd7c91d652cac90, 0x74cada4a126508e91a84ab120d2c0045075c4eda580091c1ea48d4bb2b73cc9170c2143131bf3bd1439e3d86582002e120e4c6000470a57e68380004191c1ea48a926a3705725c68be27e2e935b870248a5c9b9f6653aa73, 0x832383d4916a3705725c3812a488a5c9b9f66459135b8d174b940c4d772960b256960f8590000832383d4916a22cae49148125ca0626ba85705725c6012d56e502552517c4fc5d26a4b96b54bb2b6660a122a185b56f34b, 0xb870248a5c9b9f6659283407c13d35809b94d2d262b76a08ddd334b0004b14bc5774c0024754bb2b73e3e1d781ccd4273500017092624c00172535dcab82b92e30095251749ad4bb2b19ed83dd46e4b14bc6191915da5800, 0xb8770604a9225c452e7d990697ec23059244c96866144d45b4d10585bc1214734b0001064707a922d46e0ae4812a488a5c9b33718b945d69664960d0cb954391f9720002c820c8e0f524549351b82b92e345faf9174b9135, 0x2e400020c8e0f5245a8dc15c9026a5d95229726e78b22e51660509f69664b08594a18c02c3d0eb940f45900091d52ecac0a13f1643d491b9373cc9170c21431f9b00a1c92c1edcab280024754bb2b02abe1718b21ea48b51, 0x780160f1d940001064754bb2b02a2c8b20f5245a8dc15c84b96b409524452e4d994eb61c8d45d8d7728b902a08d0f1cb57c2b89a41a265b64d2e3bb4b00170ad2b4b00123aa5d958141ea48dcf3245c30850cbaec02874c6, 0x922d46e0ae425cb5a04d4bb2a452e4d998b2d2eca1922e05ca863f3b9543925b4b000d2c20c8ea97656054591641ea48b51b82b92e192e5ad02549114b9f664150462ec3c5f9b96af8572fd8342442702cd0c5cac94d126a, 0x15328182c90fcca0ca3cc20589192cad05b250932844418c5c60999720024707a923724b82c1b94a9535bd7582002e0c8e0f4b06c3853b60b040048e0f5244c950ca1c5c2e0ae452552ecabf358292c642c10001064707a, 0xac0c9e74b9001712e1c8e0f5245495cf8be0aaca15c326e589bd817b03e819328b28001e6325af80b6025940001064707a922d46e0c096976c20351b98ea4aa5d951902e2338b2228a96cca6b7aeb06e25c3b9f2e513be3, 0x235176c6c6b878d523b8344e2681500ef79f219cb1cb2b876e5bc1066b816a1857b28f3c0054598f650004ce6969aecc84191c4503d491812d44592c1b8970ee0a92a97656e7c67b6146e034c7b772e6ca2986a80d0ca328, 0x6969ad52d990832388a07a923025a88b2583706e4d4b79f0325c83487c5725bd434a6a224bdfa0616c1e780091c1ea48a92c495f22fcb9000d2d35aa5b32106471140f524604b51164b06e25c152552ecadc9b9f2e53a846, 0x79ed32c3853b60d30003cf0832383d4916a3025a58b2228a96cca6b7aeb06e0ae45244baa5d958191425c8341de5725dcb7114a91a62b708cf00bb34c001706d80c88c2f01138a5698d30005c214a294002d05a422845000, 0x128d5dab8005a0b484a094000e5a87d0f00123ae4dcab821ead8461922a4aa5d951911b233bcfa84829725c3b9f2e4ae3cc4d84b192c0eb3875d4447d92e39437ba6919140005870a76c1e78006961064707a922d46e0c09, 0xb86b905934b582d31055ca054f3dabab708c5d878b967812e4ae3cc4d8c95a812c74d038729d7a541040048e0f5706e4dca79eb050502a5c92454954bb2b19c644508189b09640ea1e5d9138a579b819f49379cd1f47bac9, 0xb8719031a0ab337ac15046028306371862ec3c55b546bd164d444976ab0f9362c10dec94cd135a1943917bbe85e41da58001652604fa3077d0bc83ac10000ddc28b200166420c8eb9f52ee487a2296564892e525025a8dc1, 0x70a0014422f97aef892b57000b48f41e800030667464b92776a1544a4f51a9159397aa21a6000b82b92bd841b3323a485c9229729a59922e1432f450e5e492e0c34b000106475c9b94adee9542a895ee48292229705725c4, 0x3ccb95abcdd24b6e5df1e60000948041ba1e00020d992bf80a280006963b105591b82b92cbdc48c818ebd841b337ac154ce30cade79bcd9a64a8bb0f11937a2fd852699091e03986aa7a21f56996679972b579ba496dcbbe, 0x6ae496dcbbe3cc0026ecbd510d5c00041b32d6cf434b00174b0faf73d00023234b1d8e165d45099c798f30006971927992a1d8e148a4baaf6ade13841ba482accdfb251710c34d36b63c687bc06ab08e0d852ad2e60f44b3, 0x804f1cf7af23dd5e16f2e5a1851ad6d082c3711e691425143c89db9b7b11ec7113000ef892913b7b11e0f22022600232063414106cc9e6a2b4200f351a19246bc5911d9142672b79e734da61ed848b92cba4b6963c6aad0f, 0x84e000b6dedbca64a138005a470ce1800b937057257b8ce8dc9ad99b86585c28c85faa4a309ee922cad72807c54e140016138519e953ddb6d23513c72324a4afec7b2d0928f5c0070a00031841b331426746c1835d2683dd, 0xc54d3c003dd4e77ae13800b8f665ebd7b8ce476e2385940f74e1c2770a002e4d4baf719ee25c15c88ddec92cb8d2ec4f93523b4aab3dc392f28144427b6d23513c72324a4944b259300fa13800b6109d3985393972929d43, 0x18f430b09c22db65633c5943418ee4d9938e3204f29223b2463952a5fb470760793dcd3de6a6c4d76be4cd423aaa148cc943aa002bdc67b32476b3dc15c9711eb935b8c8ddc2bd991d1bd3f0ec79909e504cb2c27b9a7ae5, 0x7acc910282d70b251b6a2724ca104fbe39852b718a5224c0001b43970a000ea88e3bc078df54b18f430b09c2b2b19e2ca1a0c7726cc9c7b82b92e2591ac63b0dfb4f84e9ac965ca7b3184bfb8d58edc97e8003bc078df54b, 0x84eb78f75caa369ae63b4fb7627093079994f8d64dab0fd2923db2851ea40f59942d0cd1eb3250d40b102cef87296416000b849652c8005cc9652c80006d0ee1c800a976562cdc9b9546e63cbb8ce18eccdc15c8b1cbf994, 0x8cf1650d063b93664e3dc15c9712e19c22c275416354b8ca613643e7ae9ced609e138f31729943dcf61945ca06546e6382c000754471de03c6faa58c7a18584e116db2b19e2ca1a0c7726cc9c7b872ed7ec91c204b94902a, 0xb3b3188c000b32778e381eb82b90df54bb936546386343516633d0c05925d4407024c3225009eb8c9b1eb82c000f74afdc438709de6c9ca8550d2985324c651eb32405a498003d858e4ae641260007780f1bea9631e86595, 0x37d166cac64bae756632596b10e20c2fd0013393d15f4b2000e150e5cb430f71614f4754001de38e46213c6faf75708c000ba471e4751c054216b19de03d705725c4940bca69ddf2bf7aeb749c2310188cbfdc4d58ae350e, 0x37c0b24751cac6214761185fa96e860c78c95c935bd7058002e0ae4af719ee259969e4b1eca374d71913602537d23a378ec66909d0292b940bca4fa5b2c3184ae3cd7fb6bc8c84fbc696c003ce8325fd9a00038570572597, 0x4d6a96bdd991d96b03848e9214308a351a1cf5ee0a3f5c896c0057b083666320633cc96c765ac0e123a4846ca197248a61038284a875ca830f1ec31e600079905464af6106cc9139740b2f593b8d958d2d800b32778e381e, 0x1110e4001e64b6a96bd841b3319d79d1b0591426700fae8f7601113bf6f1d7958d3dd52d84434af0b961235146b432d6dc17fa5857243887000211a0484f0e00034f84cf60bf1819d109c004267b05fda7800a3803c07800, 0x6f6002bdc3901e106672b7ba4450230341e28341a0008733395bcd30827b572524182adae9599bd16948a5a500170e4751cb22074b889f91a4a1ad0b2bb82cc1f325b4a00135aa547f0eeb900056e92dbfc3b000104afc50, 0x5ba8d91dc248000ee0000091c1ead28005c67a8f5000b9733ae5439b923b2474380015ec20d993cca9535a5b8710e6670c156f74a699ed56cb92b9524a1d4553a37f30d7180797113f6941a48eac7091bd8640680001bb7b, 0xa35191054388ce7794bc798d27a94fd6d385696c88ec8a133aba4d07ba074f72b4b1ab967e2928016f2e8bc76b61361541806800020d99af16b686423a10d56e880052477ad323578f422bc50cb780029b03b074006d3000, 0xb1a7b9845785cad46865adb828d4b0c235c909d02dd10000d2470851d914060ccea395ec20d9987583e9cd3aa35526e5c6456c1de33c025e5634f72e5b790009404dba2f1ede00079b062154000015ec20d990690ea9cd3a, 0xa383b22811399c11ab91605c844c000340836664751c1d8216284ce1836f0f32a54d77455bdd29a67b55b2e4a495c9bfd154e9090c337b0c96f0005bc3cc0d2470851d91426751caf6106ccc675e75d1eec02227091e3af2, 0x8756969cd3aa35470764388ce7794bc508d333aa4bdd38583cc858d6b644d1ac3c6ab08e0a160000151bc9130015ec1a5bcb9244e1d5a57d14ea8d0ec10aa4a1c450190f741a000b78452a5834af6104f321a8126a248ae5, 0xa19142bc57478e79800160ace0d2bd8416a27987648e8d972604e1042496de3dca0a6868005c437d5ec20d993cc0b09d89e6ab58c6448e8d870cafbd624466a861e6000582b3834af714267574b5ef1cf30000695ec20d99, 0xa856759895caf8f302c0ec0000d020d991d83b6474900f57248a12e812d44b80705ad706f450c2e4b917950eb9561d25c180e0002bd8342c079ac3cce8723b247490b93026e525b068000b057b08359d0d4911d879a8401e, 0xdb110b00006a37103843930c192672b79a6104f6ae4a4961c1a40ab3352ee4914812118155e81e23b0b043eaf8cc5e182d51cdfc1f0ec000191a8ae4b2eb6020dd20696642c8b56632b93409cc4cb94f19600000d205599, 0x5b149060ab6ba561ecc9602e42158042416b65a0db784065c800351b881c21c98699d61c1a0ec8c03055bcd356c582475c30c8104f6ae4b2f74a055992e0fb2570b31925c8004602c0cc44495caf82c992aa42e00002802d, 0xb0e0d2055996a2192e21861d9238b94649e6d5c951253cc868440c99743b0000348c102acccae84816416c1b434002470853a473afdc2474f43cf30000e10e41a40a1d923ac881d8c0d46e21860c8106672b79a67b572597, 0x8d106aa8880003b2488708733395bcd30827b572524b2f74ac3834815666edb1e0c73cdab92a24a2225734b3cd554440001d9244208708733395bcd33dab92cbd87b3222064cba1100003843999cade698413dab9292597, 0xb32dd58002e22800038439069028445a5b22076672b78b630669ab68d38391e0413dab92cbdd2b324503112e08d0caaa8ecb2cdd58002e08c001bc12b066c08760000821c21ccce56f34cf6ae4b2e3055b587b323b044114, 0x8d38391e59908e0edbb5e009a118000708733395bcd3346104f6ae4b2f5541a0468c1028445a5b220762d8c156d1a70723c5b1492e9587b3309287914b2cde0762030674220dcfb5f14302c8b532634d92da908e11c00034, 0x6f0f7044046000ba45d8880016585ab7883680c2f00008c31ae0ae4b2e456ca870083666d12f24b2f36c38470001c020d998733395bdd21116951e0460bcd6cf404600011838439069028445a5b22076672b78b630669ab6, 0x2c5430a35780e0efadca519ba2ec0009f07b5dc38000386bc823800068106cc87008d4da8cd9522a31aa5c6491e6fae0dc4a396457259708e57cbb4ce1826180edcbb0eade9ddd29a6324372020c90902f3755ec80cc9c40, 0x6811a2cd95a9723e8e46418c3b48a841b32f34648536b60b042d630dce2016000a6c4bc8ad0479b416d79be1920001a0468b231ae0ae4b2f6648a8edb2b52e47d1c0551924a92708257e154ce1835d2683dd804691791d5, 0x7c4500001503b6440a800b02464608ed0010f2ba85372d338af8c90000b2b58c60001190908e8dc2ec0048e0f52454904600158c4283408200016392068002cc84106811a2cd951da31ae0dc45c965c23a590580b0000bb, 0xbd6f35f494182c864ca4c87980c012d5e62b23034125000ba17528224a0008ac1722a002e0ae42284dec0b4f40af5a119352280008a11576105c81114001705725c326b7191fbcc64b508ef9150000953655e4d6b6dd8009, 0x76e82087cf921e0016e50b21e43c005c15c9710bfb8d7b0dc90c927000476950a52eb23ae4c91b82b910290b6340c88a92c24a5fdc6be96e55ac9280023b1ed2510b76ec681952a8b44ad02a272eb23abddc489e49539485, 0x84cecc9b914000452133b326e45000588b8889d254d0212ced0c3d8228000ef106a185b49dd7b8cf59ce381eb82b90df15a378216d448e8d9248645c910cb948a17523a2969547b4944959a11f258c688a856c4917c93c29, 0x4d72eee044a1833415b1140015ec6410f8ce078e391da55620ef106a184eee0ae4b88451ecbce46e649ebc91b629ae8e4cdb1f70225114000078e3d7b8ce4763d8c8a5443c9d9deb82b913f11f25920deba3722984639227, 0x4e64a8004a0997186d81c23dc586132e56c56b493800acf705eb8254d89adc94bbaf8226e044a99c306ba4d0a276c15b4239a6b5cf735e5cb6b492800af719c0f1c723b4a88793b3bd705720c822881485c5a7288ddeba6c, 0xae934289bddb1ee12e05b05af34daf1eeb5eb956f56fb5a51812bb024a000879de20d4309dd7b8ce71c0f5c15c97108ed2ab1045092935b8c8ddeca7e23e4b1ca0928b449c9522784cecc9b9140013423933b324a49f3c6f, 0x72404009cbb96e229aa2984d8a923d8b23c089e0da727ea4be179fc20f8c493800a0294097800a3804c09800b884aa5db544d8d79f908a25c002c7b846bc4a80033b91cee68e58f709701af1270005b6b3dc137d338078c1, 0xb7668c0057b8cead939c728ac648d18006bcdb5789720004dce0b9324e002b3d7bb8970ee092524e4dce092eb615b2378308e48064bc9c324a264c3045492ec928003820bed812e000ceebdc67b8849d008c88424b877dc0, 0xb82b92e34bb7084d6b3d7bb8970deeb3b84268d13c7232470e379726da804e0b04b6126018284513304d1800b82b92e34bb26b7110ca736bcf9eb8af14d60f83e9c3000f7610b3b7095ee33d6724e5c9399a389b6213f4e6, 0xb82b92e25c337c4d6e34bb70868e2eca04024ba675749a144dc5db05ae0f8f72e547f8a83eb5e09f6bde812e0015ee37c8eb82b92e34bb7084d4b6d67676ee49735e2055c6be2f1c540f9728094d6ed2af919324f9c97000, 0x8b32569b261b20a1a8a46b230f4e0f17b230001114de438f60bf19334d07df6a652300001654b91f4704e81e38e77842d6337cf35c210f5fad608c3c32280009dd7b8ce778e381eb82b908350c21e45092a3725c43c00567, 0x9a4a287b1524b5a53584f932cb5d6c1e77c88883cbc24a0020de24932cb52ec5224a0001654b8c923e8e591229809ad8c19a10080ed783207b8f7d0c5cab7a845ad28d70572118af6c211f8c8a1eec11a918001705723cd, 0xb2bd92ea3970087a609eea49c23c72e51c83b93b00123a4829225c002d616eb4a4940002c2316562c8c824ad6c0f10f13c4600002c23165464459af084ae950c01f1b060d749a07b8f7d08b2264172ade79b6b4a3260, 0x940466f39d50000b2e0ae4af63209751cb8164487c672771be6d1c3232755e3c613ccdd5e85be04a754005c23cc7980058f5e3732304a04807980002c0c61361d384a72dd5aa9d500068ecb3406f1624e18006eacf4801a3, 0xb1e81d1c07084d619028008cd16302a020000b22cd95a9723e8e5c08c94da4aa864c2a1c954c50e1184f4000058496bd8c821e4b8ac1d52267540002caf63209751cb8164487c67b82b90eabc4a9719237cda5e6a94e19e6, 0x258871ea118001705722524450790d000ad2d51e82180014d8c8a050000b0929d58b32569b595322a1a8a54b91f4328e5912b1438831e88d6809029c3a42bbe6f2bc3aa00016459b2b52e47d1cb8143a3253623210ef3d52, 0x3251661d51a4800001622279a49502c595e643de3a3c00071d30bc75e68880009bb2a8152c9d50000b08c1253ab5e1095d2a1803e681eea1064172dad8308162c8c88cf1b1305912b136ae05884312652ea1a978621f6bd3, 0x4800022cc67a36a626580c0014226721293e02d1e57b54b46e504cb4810183c80c01600179c67444f1c8e89e4800022cc95a288f0004ce4248f1200770f202c05800a10849201c74c3809bdc5932546a1d240000f3620a05, 0x583209751cb23166dd46724a56087dc027644e37cdab8270d7211943127d35a3f7a163c9d800230754058c8016000161183ab1668409b99c8480592e018d528e2401de92b0137524a562df00b0000b08789e4940001b3df, 0xb2b5ec8354b8c827647c68acb1d24ae028e150e8e26150ca1c929584a137a625c080d69e6900b0016563253fa6d701c224a33d318c8d0ea189400033b74abe92500005802e8650e231339094591904ef0101e21e2789d800, 0x9ae119ed7065e0800fd26a444ec0002c03c43c4f118000b48de81d0000b00595f99c03e6840234858a860f2af04622c8c88d96440e9c303c43c4f00b0000b007d36b2a41aa5c8f3876440e9180000b08c4ce0174309dd36, 0x99d5d2684023dc7bd72ade28c6f6bc190b5b432845c3430cad283b011a8d9e83b3259625ea2590000b2b850f4a0000165c08b2f1de204d708d799e90037a000164592bf0aa675749a1008d21ee2c5431728f2af0f11e383a, 0x8b24609dc6fb10965091bd23296ec7a0346cd89ea09223ee50de8000586f60325bb1e4004fb3d37a000165c06bcf42df0254b600233c5978e6f6c045b8d2a5cde80005802c642018ce4ba8e5919b4076c45c08b24609dc6f, 0xb06412ea391648c1254e519db3bd42582f13f4cb5040ed1abc7b994541fb2d0015ef07c72ace1dde3a820005c44fb654e4002c003b8749669ca978f2a7eb6a6800116e34a974b20001600b1900749751cb2280633cda, 0x23049539467b2336a37a0365a5f8b40f665f07d9a3c7b010ead3539a2ad55968000583209751c0ef1ca2403b46b5c586d150d161a4f498018a2a4cb340000b22c8c82304ba8e4672589fd3f4cb5040ed1abc7b994541fb2f, 0x51e79d484f60a4d2e4fc99a36a2a65cc2578038000c825d4722c80c4d979e7dc1d1de57257920752d2c002e33ce79c005584008000046107f282b4b34001166c02f30770ead360fa7343a4fd0cbce669978001904ba8e459, 0x8b24609dc6f65acbde38778e48d68ad0801ca5d9a34b8c29fe6600e000a5d9a461b0cfc62b97e696000162a593f756f3d736680006446f8b246197bc70ef1c91ad08a196628a92ea3849539467a730e99a5ba01cf8e52200]
private def sub_c_0_5 : List Nat := [0x8ec038005002925240012525d47100b4b8375a64c9fd4630bda58002e28b1e832409ed2c0002ca104949751c03a806e619a7a08619204f9328b0fea3185ecd0004598ce9a0641188de039e3c0601c0006412ea3964633cda, 0x4020768e5918df3688c13b37a4953400eaf084ae950c99d5d2681ee3df420c82e55bc8d6d694661183d9a34b2015f101af1ae3891164993fa8c60f3be4f69e52ecbc952dbca4a883e0c365426b36b57cca0687a91e82b2ae, 0xa9723e8e57b92b4d821be037a14eae25bb987a0004610f31ccde800a9701829c700e000016578b2b52e47d1caf68f24ac64a6cbb0385a3086f800eaf724b700f458f7a080ab581d00057c794d003a0001600b8b23223392e, 0xa6d656bdd1fb006f2a5c6491e8f28ad0886407a8e50caf0076ba15f3d0495b407793a351b2b341dd7319ed660866f4058000a8cd19a00017ce0d9a000b2a1c2cc54b91f470f425b3de7a00002cb1e402b888d3de00016595, 0xb93728234920f41e673c97a86a21299bc0000b00e9a85ca326da10f3760000f09c37c324001bc3776940e8000590f0648ed72cec0afcce01e3040ad874e7342012f23dc64005ae5b88079761c3053602d300e0000b00580e, 0x24b1b24707a922c162cdb3245430ddb332be26eb5dc9b94cd28db3400131eddb34064f95c297e6680001630d64c5a19a000058bb1e391a5e4000165cf08d5ae495958b323ae4853b9546d52cc73793296487e6347a00048e, 0x200405bcb7b00082a5bcb554ade4002dca164048080008323ae4dca01c48a865a5b6611a4901eb82b92cb9bb4ea0d28db3469ed45f2b7600011a495951ec3de3e351001624854e669e0001604692573eca8c81707a1790c9, 0x8d24acadcf3dd18572bc719243dda00008d24a4707a5107f26ebde85e5e9d480005973c2356b925654640b88b31b2475c971108d7901d0a6ceee535ea3731eddd88b2cbb5b10327160001610f8b2e20000ee1df029c1800, 0xa186ed999c11de402db09f716e2c0002c20011a495958d9166339333d12383d491b9e3205c2f260b6cc9150c376cccafd6b1dee2c9282a752cd1da4c13f6f7a1797a7bee2c005bd91c1e82349288f376c722fa2af7c0002c, 0x8ce4cc77c6c1900964707a92373c5c1e85e4078915b360b430ddb332bf840879c1668e2c813ccb6ced10545f142a95d4c97204002e10a1142001680a114200023492b2b1b22cc672667a24707a92373c640b85e4c16d9922, 0x2456cd82beca190e4dddb08800020db7f0610e40002c022e2dbd825836f4222409b023800f3408430e00009271ae6a10800a392e0233ec8bf024005c1b8cb91f6000a38044088006f6094e095f7a0e2c0002c08d24acac59, 0x5811a495958d91647790271719c998c8b9e048098116f317d522988f6c694ec3826e83d0a421880d006a8da6863edb21b06e8d8c1943800142a84b746e800023492b2b165052a58bf1b077902716321bd82591c1ea4881e, 0x56ca264c4ae00157935c609180001646410b58e8e01eb82b92cbdc4a6d466bdd1f20d43102c274f57dae5ce6b774ed12a999d720c000b8b5f13e3a5958a00005c11a19113c0002cac621717c4a000dec12937b02f4220000, 0x9a6adddc800058216b19e6166ee6bf54b2316562c9e60000b2b18856775fc93c4a425472e001eb82b92e21be8a17217f9c7a9719241803a20260322b79192bac29e63cc002dfcae95c002e021b7a163eb8af1b980fa2c497, 0x73ae7cebccd0000b25e53620d4310281ea3f470f301510b58ee23b930d864471a98a03c663000058078df1e699d6bc42d63a39711c43b956f86447263b9d1417f8b3b663c6320030c92ba464bc0000b2b1885727140004ce, 0xc28fb24c00678739e89800059726e5304c0b50e63a533e27de64079930a11184089f6002ac8498110200002cad62e227a02b2b52e69000058078df51cac6214f34ce02b6be5e536af747c8350c40b318e3c028000a97e937, 0xa26224ebd25b6ce7c9bd8189ef42a480091c1ea48e10b660a80e84603c6f812d1399d1bad788e81944c0002c91c1ea48e10b660a80edc908d24ae781eb866f812d7f4250305c5afad73498c45dc5ee7c4e2e59f725202284, 0xad734b02a53c5ee7e982883e102260a300f32625c0000588498658126f5feaf4d27a106ecc974a392e22f9357d8b928a9e207acc1980005c2b98ba174000f420d971b32000160469256564707ab67247080252003b81501d, 0x632001698740e8001f3c0c2b96f00002c73ee74ebdb10017a13181da920001601e37c096475cf0f411a49491c21726d9d95a920400935901e829bcc0a8bf482bfa12202a92a1aa57d83be913cca4e07696330a5d0e45c5af, 0x11d5244e2e53516c478dbcc0cc658685709c15924b0b4ca570ee47b648abd594e066c1d43a8005aa1d43a800108cd99b000059578789a856f654b41d76161402c84eb384b18d3265111dd3ec97286ac14fb190e9386701f7, 0x258c9a30c67b38c646049480927268a843f627ee63876320001602508d24acadcf61a13924b0b4d89962cc7b8d6781593a190a506e880005933423492b2b2383d5b3923842e781eb87704df4ce01e3040ac6c02d1bad7cb8, 0xa2744c000754255fe668469256564707ab6773c0f5c15c9710df1379a57204e2e563339addc7c8fa9f8728fa83ec640002cb9e11a4707a923842d9d81b795781293779b24acadc903d70cdf606ba25a0ebb0b0a0164275ca, 0x3d7118c811414de60545f971579062a57d8cc21c8b89a51adcfb9d3b6c640002c0ea84abfccd08d24acac8eb9373c0f5c15c86f98ce2f618e7c4e2e5a2675e735bb8f91f4fb9d91cb729e4461632000163190ea84a66b9d, 0x686c640001e37d336475cf0f411a49491c21724915b3b2b4303ad7f632074432e5192e22da46b8ba4763e4b879144ec0ddd0ea000163b37608da89800b8882a053c879000135b5422af200002c0ea84abfccd08d24acadcf, 0x9cf75c0002c08d24acac6c8b23bc81440870e2e339331912383d491971086735bb8fb3353f094734e7c569d61c105ae880005811ae7ac90fcc6a668000581d423492b2ac66434851ba4e1a1cb8000b3c9c1380000b09b0da, 0x22d000f450b83712475cf0f411a48e108fab9112922b66bbd3e82a5943940ee2583ec30185d80000b2e8846925656364591de40a2038b8ce4ce475c90f5246e7c219cd6ee3eccd4fd46c4a542734e7c569d603d5920b2ec, 0x9dab19404c79c21fd8101eb88fb11441d7a46083b000aac1d83b000aae48d8db1b000dec12937b0b0e00002c04a11a4959591c1e86446c8b319c77933204e2e1c440ba375eec3402456ce861bb818e7ceb9020000b2735bb, 0x91c1ea48846b9ed000f6102456ce863e77986880ee25818c31cf9d73b517e1cbec450000160ef6f609423492b2b23ae487a92373eb5a75b0f1ae2eb18b1b72a3baa55404e14f1bc636035f1876948aa54828f9eb3be78083, 0x8d24acacce1820563646eb0eadeeb825a1e145fb37f433496e201dac8186ec800aaf44ee8db124ad680edd700027c44b96ba2000771712b8e5aab8002015f1cb5560000b03a81301e369a1b691f6b180002c1de409bd825, 0x58042ab925726562475cf0f411a49491c200500c017033725421a85cb7686a8dabb8badd803e07b296a128b31edc2f00005c263cc78000584c49b3b3686e36ee000058cf498bb3680e36ed00002206d73d915ce00016556, 0x9b68c0beab88f4afd618e46be7ecfe4891c8000163be761376c74de58b36d1846a0f86f808556b7b782abbdfac6d680eb9614e39172d0c1205b5894110f2f00f1c6477f65426c47bc4bd872000248efddf8005b8528a5000, 0xbc155e4707a08d2480c44757eb0e1798241e2ba198180010bd07b60866608c10000596f64707a08d24a23de002155ec73df03ce4dad01d586001101fbb88d680f2bf0000b008556b7b782abbb077cf7eb1b5a9bb63a6f2c5, 0x2104c4cf52b1042b80002c9bae7da009212824e735bb9d74315ed089bd63a08800058042ab5bdbc155dad01d726cf6199073f6e67099c5211379cfb4044024ee250ca10b0c001312653988400020e422de907000042ab5bd, 0x170168003be72c042ab4dd37d63853cde5ca1683e1d9624c51dfac30e21680003686ab0c004e6b77376190a82a536e742ba1f2001730a8150002805541f23100002c020062c8d56b7b782ab8c41aa2b9ad33d03a7f961c11, 0x14e2a16c4dbb2e5f162da75c9378a45a13e71647cb12a6c0c2c05665ec1b8540000a90c07c800058075c9810aad55edecdd9cc056dd817042478a51fe15c149df3601885a5a68f9b836382d2e49bcaf672ceb1caa55fd499, 0x67b52e3259803b84dd005a150555a6af00dc1b46c2302fab123535f9bc37cfe45b1b00024c4a51b0360001502a33ca7a1552aa002831552aa001679552aa0016e1512a2002801502a00026ed1508542008556b7b782abb5a, 0xfe5cc91c1be0016794b15000016010aad6f6f055703cd680ed08a196628abb09baef917842a97191d06138cc2a17804f0dc0fd86580b4c0fc0002c760042ab5bdbc155e6e91e294ef872515a110c80f22f085430a935a, 0x1399f0cc871a19d7c0e40000b1d8010aad6f6f05579bb4561901e07ed688391c1ea5340eb5f7a336dcfac5151378488e42960a6c05a607e00175af61dc52c005bdbc0042abcdd09e140cf0cd8c972633a2fb9561c6f8e4, 0x6a45a40002c021559d8125aaf745ad01d052c32de9fba96e5a6eb9f1b13981f8f61c80c0b4c2f45e3900002cb7a0401846185f0c6c715588e5a40050ea1941d728893c6cf8aa800058ec1e006f1c81dc17c988b90bd180e4, 0x1c80001639602155adede0aaed680eb9373e75e73015b7605c109fe15cd80621692f80a6c05a6a1cb968a9d93ee2b80002668a7640002c5ecbb43297c0013984a093a553ae864e83b54214a2b87805a64c4a55585a400026, 0xb008556b7b782abb5a03acf5cb3b0c261682786d3ae360b4c6661901a069d90000b27301d73e3d9cb3b005360255536b4c555c6c7e77e47ed7bfa2d200016010ba2cf6ab3b024b55dad3961c875c0bd911054ac5705a, 0x8d24a23a79b1c8820e05a0000b0083b0ba20feb18140300fc0002c760495cb010ba355aabb5a67a0fca5829b0184ed30aea2a168df1d71b05a41f800058042e8b3daacec092d576b4e587261315c7642d1be3ae0fc6c03f, 0x5c97f98b9e187239000046925656735bb8f89506c000058ecdd8075177766ab018aaf08527319038354c1107388e64570000581681f81002e0640c13126d65813b430300000a0180300001f82502155ade81eb891424707a, 0x58076e4829a84bd9862eda8614c32866b285a40002c0ea2eeecd5608d24acaae78f91f58c89473ee680e8ad1c81845c58d1c8000160bbaad55c23492b2b2383d491b9e1d5ad125324ec1d9d0c04b439fb0ae9cd6ec6c044, 0x8d24acac8eb9373c573b072d75d759259cd6ed73c7c8fad693eaca1b40758639f1289a4fb2ed687175720661f62e2e53698c25fe2b8ae0000b05dd56aae11ae7c8e0ea0947242115c495ad01d73e75dfb56b2d301057000, 0xb2b2383d491b9ee4d8639f24ab74b42c63ae2ba0609f2960f92f40d1832e18cc5d1c8390004f953b1eebd2988ee3900002c17611ae7875bb22b844dd104afd85c56b8d7176024d96333e64329d15c00016075177766ab557, 0x3acb956f182734111d5ab73b22b91b0e40000b03a82502603d053791b4a949d3436fe4389c4097007640002c0eab7492bb33040400980f3e09386d399686530c1000a00530a60000582bab81820000b1140756f609423492, 0x1de409bd82508d24acac8e0f5246e78761c82edc5b4099c3063718203d840b1c44b8706c1f3ec64a390000c156c321dc98200011a495951c80440ac7cbb12e2c68e40000b0810469256564707a92373d140755da3900e9a8, 0xb66c16e23cc03a766b5a75b0e30635b18b9457edb09f112ea598bc337925e522a95212c6c1cca71c198e4b0d3b2000160bb08d24acac0a1dcdec12dcf836e2c4f982a4a2c99883e3b20008137b04a3bc72137b0a3900002c, 0xb2475c920561ee5046b9f24acac0a1dd0e13ab188bb5adbd8250f52440f610b66c16e1bcc03ae4dcf8c94d2b94244fb37925202284c292611400005840823492b2a392050ee870dec12c8eb921ea48dcf176d000f610, 0x8d24acac0a13e3ba1c37b04b23ae487ab9ed0249b00888f0cc13199f321a42acd5653f58c2b03788a00002c20411a495951c90287743891d726e7d6bb0e306e5228680bb58c8ae03627d1b30007a1992f01b000491e4a5e, 0x5e0c18cc9c9f321a42a9d5651740d8000590e1bd82591c1ea4884603d842d9dc47998880ec6b8bae7e061db4500001610208d24aca8e48143ba1c37b04b2383d4913b206e0da28c216cc3abccbb0075cfc0c3ae7640002c, 0x2784ea4e0e40000b09bdcf17611f0fdc45d80781e00005840823492b2a392050ee8707640d8bb08ed02e201e036000161d920411a495951c9028774386f723ae487ab9e06d143405da2b84fb007860f1d992582807586245, 0x1772383d5b699c03c0a81456e3864bb823f87640002c036409bd82508d24acac8eb921ea48dcf26e0f210ce6b771f23e894734e7c5681d3ad4540f0d8088b918b82f060390ec811a5018422000864a5ab254275e76400432, 0x8fb0593e8ef000b98560ac000c25db2cd00006c8104658c04407c21194e2e35a753b200016044036409bd84603ae7cecac602203c6538b8d69d4670005a1544670ca976328000440364082309fb2d43e3ea759b317563000, 0x176ece864211b14386c00008c2504947d5b80000db7b08d24acac8eb921ea8450c1263be050ee58c185668ce7863bc00054a46b340002c037422860937fe1108137b08c3beb20ce3b2d69ba925176ecd66c211589d4704e6, 0x4a11a49595b9e360ecc2171a2edd9aec24ac51635b62973386086fb0f0346c00041502952b140017057201b5b8dec23492b2a0440ac7c8fab1adb0e57347640002c1df7057201b5b8111bdc8e0f5244ec8ce6b4dd492992, 0x13e2261cc04ad6338005c437c11a49595706dec5d847b6c57c65b6208800081046925655c1c386f60964707a92373c0d8441b0b700f610b6770cecbcc8423398a2c6b6d338c1587b171101f61464a06c0002c1de06c8137b, 0xb771f00bc7d4fab25129331ee019e1d9d088c32738ce1df5ac17c4819c00273846925655c1b7b91c1ea48c94938a10fd8309303601f42f1de0005317a6be3600002c03611a495952631f099c8eb921e884006786dec12dcf, 0x7ca1100002c03c11a4959519d02a2fbec036de4993140232383d491c20095bdb83b66f300e90287173d86439ad61d96e38d7c23bc0002c91c1ea48e1004adec23492b2ae0ed9bcc03a07ae201b2050e2e4dcf26242273015, 0x8f91f4855b62bee2c7bb624eb3662e8ca0000f05d81b20411a49595706dec98d891ec03d8a5b62bee2db12751951ac6500003640823492b2ae0dbd82591c078915c4a1826c6701101e82a0545fb123d9f60ef08e57c2258b, 0x364c899c8eb921e8033c319d6748547d5929f46537b04b73e2441f83739d1c30c5ca6a0778000592383d49108d24ae7d6b4eb61e4a49c6306f1f1a8494930d54aba9443380001b20411a49595706dec5d83c19539808815, 0x5cf1f00d47d4fa428991331ee019e1d9d19c3bd0a20f58c0bc1849c1de0001606608d24acac8e0f573d7630c1b47640e9a86f8c9972adc24a0f5fd5fe4a8b180019f33a3546d3643b20001610208d24acab8387139addc7c, 0x1de4c5bc8468bea92495958144cc993144143282237b04b73e1c82f06102664515a101fd1c50c604f8449b450000b17630c1b4075be2c6000b71c68bc7f4428000ca08806c81046925655c1c386f723ae487a9cc0440adbb, 0x8d24aca81b1de4c58a1027070e2e7883ad69d6c3b18378034180830000b00d8ef26204c07a1408d24acac0a2671dc9c5cf8bea818dc7b414a79bc932b12328221027070e08530258c0bc18345991380400839c420c0001b, 0x1de4c6c4a0a6f302a2fb14266a923baa08f620c9941b88842a04d152700f40eb93618494de2f6ad02816c01b0001509c1380002f9be9380000b00d8ef262de499046925656050ca204e0e1c5cfad61d96e38d7c24c80002c, 0x4b73d8c619a1007ab22ecaff3395b8447dc3280002c03611a49595706dec12c8e0f5246e7bd02ec5d6772e499c03d8630508870c0e8830005da151a15c8b62e08a3a2a1100002c08d24acab836f6096e790287006c220ca, 0x92211a490ca0800c0815ca7c6a964b9020009140dcee08d24acab836f60964707a9233cec35291de83e872e5a2b176c6d0c3f2fb23b9925c9075582167ce91d2f9022040001b43d20400280a421de0001601b08d24acab83, 0x8f91f53ed7f2eab29e81022640bc18228c338164e00678620c0002ca10079f8b401ee8a00002c08d73d8c2ecc320789900005806c23492b2ae0dbddcf10640a05131450d02bfc6e48a1470cb0c0c20744180003723ae487a, 0x706dec12c8e0f5246770407a04092282f06102abfa28a2a392c34987c6a12608830000b16e01b08d24acab8391c1eae0e195c91ae2e80d49736572b6d350421cfa2800006c23492b2ae0dbd82591d7243d0839cc0440adbb, 0x26606e3657f706e2e1502591c1ea48d0e5cb430d419273ef9d6e4ba68020c0001b08d24acab836f6094288bb0784c9e84ee0a20001601b6f611a49595b9e20d8c30c1944cb0c81d8155fc0f0610a21440008303611a49595, 0x3dd72a8dcc79953348100091c1ea48cd1930a25424c110600023492b2ae0c28c408711b02880005806c23492b2ae0dbd825b9e146364598555fde8083194f1c878c90a20002002f061618050ca0000b023492b2a14633c59, 0x8b319c999e878e07b08122b66c1487a2764943064883376b95999eeb9546e63cca99a8a00002c03773c23051ad6306bfc3c925655c1b7b91d7243d49126e468644598ce4ccf43c703d8418290f44ef59920c903ab9599883, 0x8c9d635c5d0370f2e7d6b1835fdbdc92b2ae0c995870800341835e9b21d84548e0f5245f1dc9b94cc5e1ca4552a4258d835483526538e19d710331c966a9080002c03773c23051ad6306bfc3c925655c1c8eb921ea488c8, 0x60affc6a1046804200d80005811a49595450144812758d71740dc3cb9f5ac60d7f6f6e0c995870800341835e9b21da0548e0f52457224203a6a0eb3d65cab79a2b406a490800612210d480048e921841a28000588a028902, 0x600bdf180d92f3070c8d350926081000058d9db1125428e49be01d0ec002c09752bf7442880005811a4959591c1ea48dcf04adedc181b0a35ae1e0c1afe40914275b0e4ca35c5d0800341835e9b22283b40a13e90ae09ec, 0x75c075140007ed06ebe1ec00006c28b4f6a32383d4910ed659b3b6232440a8607600006c2888913ed3da88469ccb9e3e91e04e1da6cc5d4eaf509b83c20574686619a101d80050e0372383d49108d2489b83cba24c820586, 0x4d82d80ec596003c7085b379a9080002c08d24acadcf1128a175adb0ea9b13291f8b31ee3bab24500001657c2b973c2355e925656475c90f52442c85009c4b2e55448f919e3bd463aeadd595938f6a205e49760478708335, 0x66a8c0f84036a4000160bb56c9cc23492b2b23ae487a92373c9bd0f3d9579142420b21402712cb9519e3bab75656723da8817925d8102e0de07ad9c98a92a11185bd6df0bce22280000b09b8469256564707a92373d6db0b, 0x17925d8102e0de48ad9c98a18a10dddbd4b6cd5181f06dedf40002cb9e11aaf02526f24acac8eb921ea48c044e6ad9142420b21402712cb951f233c7756e3c55959c8f6a205e4976040b837922b66c164c50c5086eedea5b, 0x8b2d480002c91c1ea48dcf08d57a4a284925656e48590a04b2e54678eeadd5949c9a2a7e4c4a555aa4278ba90000b0475cf08d57812937925656475c90f524539ab64841642804e25972a3e4678eeadc789ed5656723da88, 0xc3cb61be80005811a2fb7954924acab1441406e4707a72ce75d24093a14564bca407a74d87b110e4c440034f6a206c2309f1121443b0bbaff7449b91a7a87b05b3528ba1d80002c08d24acadcf04ad49beba95b69093611a, 0x6c2eb80002c0372383d39d748710479d02c925db083076c002a8d0211e23c0034f6a211a4959526e469b13d49b247e3dc77540eb80002c08d17c4537954973eaf492b2b0285dd7f6223c5beb7d0008288d3f6813457048a0, 0xbf0ec20f92523eda63b9a0340000788468dd33a94844264eb8000460ec040090118be524a808a75d604ba95f6221d80002c0ec04408149024541be8468be22a49595629029a7b5103773dd72ec76c0f0f2b6274e384e2164, 0x9a70d4004648689921800005952dffd7973b04c37c97510742ce4127498788e14e94ef240050629c5380057f147339df80005827c0ddd17602ec92b6776c0001600f02a050a4cce56f61da7b5103611a495951e2686aabae, 0x4d8785d943c2b20001f4988b864944d0c92f4395b83d93d0f0002d12b25640002cb0ec32c439fb12f508f11f8616563f43586a002c3ab7b9f4729fd400c413031df5c1f16e34c4ec1c1031c158bf60aaeebea79ac3eda1c1, 0x58e0ce403f10af0d279bf70a4748e722d80b014003ff61f5e68450c86464c7c3d62eec4c174dc7dc1a02741686a000165975c97040f09ba1943ac35872b8226be5fb6eaf4092d7f148054ebc352b0566475cf0f44b830b15, 0x9a6adac392579ab761abf70980ec26da6c3a751fb800058495ec203b0ef35ffb0faf2e76842b764d01419d4ba56fc634cf37ef49c2721ca4511221d910de9712d49192f670e861e74929ca73f700123ac392579aaddec326, 0x73b42286598a2a92d72586b0f238ac2dd86af61932c7b120ce3b480954fc5579d471a2f02bce49c6921673b785a44488800a0c44488800ab044488800b9e561e684c09b1930f06e8c14ee8cc050000b1ce9f9a2a306672b7, 0xafe291fbd7980a446a5d954905603d49125cec9e4a6c0b24440002ca97656e4bff61f61ebc8c1a11432cc01e56ef356ea6086aecafebd864d7fd01833c389b234d4488951837d9392ea2124000058adc0f1c3aff34c608a4, 0xa1d662e0d8603c565ceb0f222234b889f07d051e83752b016427d7f1492383d4914d830669c9850862e509b654e39a531110000b28ad8603ce7488815afebb1addcf2b04440002ca2b61987b9d496b900f3ffb96adec39c3, 0x2b21d8000367205640002c0ec03c4f815b2c058139a01133395bd8708d24aca9828dc305a7b510372383d491b9eeda92619a52b928ab152647b5dfb9d5b0075e49116f8d705b2194104961292e0000b15bd8713765e862e4, 0x287214a090e1f6305b1942064dd0ac80008d24aca82790d21468ab28ba4b8002d01a23440002c08d24acadcf6a2d3c3b4ce01e3040a8168dd61c4fd9604e680971376c4f508f11f4511dd81619286ac02bd155dd381dfd47, 0x925654acd969cc0563e01a8fb6eebf8ef27a2f26caca731174f2e19a10351f88d40000b04489f0372383d49108cfff04dd173a4c8ba81d060d6ce19259cd1f5d929516c350820d40014009e93d0000b2e7aed08d24acab43, 0xc32698a62e4a2affe843803da076df30baf25dece28845f25dcb82e388f786a00005827c0d846925656475c9b9f65a730158f91f6ddd7f9b24122ead8c3232dd95ca24b4a57b932000b44d89040004b84489f2341d80d846, 0x9c6800ac6c6863c55b94228725e3bb010ce1add34e12fc0c9ea1b10000b03a8da282d0cd000008d3e6432af2640001612e11227c8d1370ec06c23492b2b2383d491b9e35099343287214a090e99c05637014304ade92193, 0xb38a224b82e74cf41240000582b89b846b9f34a878bb112fdaaf0b68091756dab626409cd88b4b2d39a3eac9129059143ff15a6c40039a7f4465140000592383d04692573eaf050b9372aa2546b26a202ccd226f6543aaed, 0x3723ae48469241eaa1544a8d64d4449759cfb52105974cb380048eb935080d87a0aa2e5b09c4438c420fd9d05c4b1e82ce000ba45c8b9000b55748550aa000160469256563b81b91d7243d491b9f421c001d6165dea159d, 0x925654d8b43b2d39a3e47db762f0d99045b0b8912c1f15a2ae8a8d4000b44d99b30000b03b09f1a86c4970892344dc23492b2b73ca1c858ee504874ce1820540a2b73265f8d314c4906f9670b50bcdfe0d81db986c400137, 0x8bf0280891a0ec1ea8ae09c3d25d6c28814094dbf8b7362495233b71a2e35a18b7000c25dea46001405231b10004689b87608d24aca92e1a8566cb4e68f91f6dd8bc594f5112dc4a11825f88d40000b06a12e2344dc3b046, 0xb2b2383d5cf26e4686a01201ede60545f6284f6af2a41142dc50e24837112bf8efc32101cc24649074dc90b700170c92af74522792400004c91923000094f192300005973c230d46f35790548eb9350c0781328324acab14, 0x1763500002c1a9705725c40ec11a4959559d17e2e89f15d889a05969cd1f23ea254fa3960face0000b023492b2a2d8450a17ec2ec1e3408373671247d815659670000581d8236198d7176374d9afed006a00005806c23492, 0x8fb1ee35b1ab2d0853aab2414de6053140787b63bd435c8a5ab95943793342b0328905300002c0ec06c5ddd10200480981101e36a108d5686530870fb6fa4346236421a000160760361186a2ce4eb1ae2ecd9114285a0396, 0x1ce39c000469cd1f6ddcd91971756c1edb2eb91670000582dc6a508a194543b01b08d24acadcf21abb1a02dc2993645e45f8ba27ee8902b2c9d5d81ed9cd1f2dd9255c8951adc1f03a0c9869020000b023492b2b23ae4dcf, 0x8271ad3ab630000b2475c916e3528a902b9ebb2c35ca99c11a4907a922101f1876680b72caaceb2ce34090136f317d8a0e73627a66cc97948e723dc6b55243868ab253b3b1c00543fe150000546c6150000be722d8c00551, 0x5b161d5bd8613e22497596b62c55a181d7924387d8b66baec8928160000b0810b71a9422865987ff4543b01b91d724235cf5d8d00205865b97282a3ab196b62cbae46c74a05b0505b61500002c08d73dbcc5fabca90454d9, 0x350c2ee60760ec0024707a92203c0a3ddc32f016086f0ec0001601b08d73c3b0161e23528a85421abb1a014c9b317c28d9602a0580017575c1500002c0ec06e4707a92211ae78b71a9454810541775fddf8a499c03c0a816, 0xc0b366983721a869881000a15425b88d400152ea60b70012380b122a180780d846925654788543441d828c0a8bec51f63c00ec0001648e02c48a861a20a83c40f5c403611a495950f573c07c6e3046184f889760f0064ae5, 0x6c4b38158c6b320ac003626e40c967000b2cb38a6000058c2c97000058ec0868000ec0580f5c437c06c23492b2b2385bdc9020049ac811414de60545f6294805ad4fa86831f652278149d5bdfaa5954129c1ba5c3013ac6b, 0x5c807ae25c337d842e4ab7b942d4a602b634d899434f392c3415800b8811ae7b514bcc5d868793925a1c74e699ac680002c61ac340002c634c5c0002c62e9780048eb9372823492b2a19815b514bc5f8bfc7c056000235cf, 0xfb430f705007a5b6afe355251823151f3aad8c0050cb92078df06e7861bea159c33526060288508d4ede9071e6f79ac80004cd4da9800059730a6000b9e4084481b08d24a4707a02c27c868c95ca6a0975d10781da48b05, 0xb8627dbe9928c4cfaa5cba6fa0001333e67c00114a921668b1be800058235cea12ba5338f73710000b1b1aec6c80001601eb82b92e231808d6a04f0b3a397018638408e02ddcc4a6776dab112a2007bc1682eaf80facc626, 0x42552ee4d957237281ed0e5cb454fcb33234e41bea608c7175f608c000adc94b33a19706843910000b01f02d05d39ebe10028c466192d6b82b903e83da1cb968616d73cdf5c821211933846000af95c42840c7200001650c, 0x7d189ce36428c466195c15c81f4efd0ea185b5cf1924586d459b9c0000b15b077ad6c622e94686570df62298c0e45ce000059656a5c8fa3919102958a1896e8758fae20f5c88000580f81682e9cf5f0803711183062c49c, 0xb837117207d07b43972d0c2dae79beb9036a02c929927390ead2c5b67d4e69d9ee31b6829ecdb162230002cf09448d732d017c0dd68d5806c3f1700b15b46ea9f1ae442b15f20b10000b2e035e2e4402be58f05a0b83bab6, 0xa1c6b80002c56c1ddb21468657108c9370163c5dca48163470098462827a5bcc5f72a832af2a436306e048fc0000b03bab66c851a192482324dd2dd71b1e230588000580b4174e7af8400b889f07c231b6b6428c4649bc32, 0x1625dac08f199d34d999a4a6d656bdd0c8c88f21750e08768c1e9b5b5457058800a6d466cac64a35255434616701b8284a47ed5741f55b36a00172119a3803d0537991c1e823492b0372648a29b2b50cc933381551686572, 0x596f87e0000ed2380b122a18078df07a9238400ddc908d24ae790213e226e890d078325729a825c0ade014c0dcf0dacd42b3866858a88180f5a60b533f70bdef3df1e60ac0002c0eead9b213728c466195c1b86b907e1ae, 0x173c0d92e26f23ae487a92211a49542b953cd5bd9c51125ca606f205260589ae8086b8005cf0364ba4b86f08d24acac8e0f5244c10b127a79660b985086ba529ae000b99199ae0012383d4915088c2deb6f85e71081000, 0x51ea10fdcd57183011980099c11a490c903a4de47122a1826c0f1be0361ea48dcf163251421fb3748cd440c0948a3cf3a009ece3c9e89a730268004dd4428ccbd2330000da1ba330000d9f22210012383d491516ab2581ba]
private def sub_c_0_6 : List Nat := [0x58e856d0001de4f4f2b984660000b01e37c11a495950564dc8d23341502a2f8b57d98920d82b0012383d49102d8403b5b30577740e91a26e078df01b08d24ae789f1123f0971ae0dc2d6ccbf66fe0b55b89a7c729254a90, 0x91c1ead9922923840235cf6c4d3d129c940edc9868c681a1a019be9c4a15d5bcca6a60001639d5c00002301ec331ba35dc491c1ead9c91c2006c9b91abbaf9c0ec0c4660700d1413d2b80091936c40700034f392b6970000, 0x71ca114dc9805600247122a180780ddc90f5246e7ae025c0f1a9b51392e3a66a9b36926312a89508add8d5cabaa19a54d94a867240001eb89238915c908d73d129c940ec3419e2556f728334ca98e1a06340d3920000f5c4, 0x8d24acadc9b9e074d42e5192efeda5d18baf205080008c2244545f0ec0024707a92205982ae403d712e1db3c2011a49595b9373c3b02bc331ae2ea299b22d8450a1080070e481d3517c9728c9496f220b80dbbe81efd494, 0x91c1ea48c98582a12de8a10012383d49108d73c0b01ec216cc158bb0ead443b0a12343c6eebe903b031828b66f31744fe196a40ac0002cabcc14000760562ec0d8a15c02840002b1772380b122a18078df07ab672470801b, 0xb6c2cb1310d548325bcae51426a1870a10000b2b9b0e0000b2475c956f728370469241e864ae53500f00f5c3923842cadcfc496653ab18b1a1e63bbe353ca8252486520a3cf4cef1421b1873291f6284002d40d81b00001b, 0x1906ec970bb768e223380e18c07ae2047b9324708497938a2016cdd24cc68fe36185e2644c8002f43ccb239763400020dcf08c3186080e17607ae2047925656475c9b4b24708122b8772952a6b6ed17464229c480ac8d1bc, 0x56ed30846774c5fe2b0a10001045d81eb8811e47122a1811a49595b4b6cee4c91c2173cdf0c601c286c38c8710ed0dd92e132a95aa99aa85671eb4941807edb0c2f634f7c4c80008373ed284692523ad9922a1965450d87, 0x1420001a5cf25cf01bf9ae0a04980004117723ad2db392384023492b9e286f581d25c0d064ae53dd25dbfa8860a142ce0a10015ed8a0a12b866820d0c2442840001eb8811daac1baf6c50afdc15c952e5d5b6112106d2c91, 0x6a62692f0a100173da89934bd39add8664bc001933e90cc15a63b5300169648846924f8e56ca95889e51039b582000208bb03d71023c8e24543023492b2b696d9c91b9e2863646e0286095b9bb25c0d0932a56aa1bcd72c1, 0x5ee4941a03d414285b237d0000b2e03640000b0b90a100007ae20470821184c8a1414de62fa6b41906c4c8000822ec0f5c408f23ad2db3b9324708046b9e286675ca2bf7ad52a6b03adfe0dc4b7ce4b816e248bab055b1bc, 0x123ad2c91c216cc0f5c15c85d9f3846925656e7dc38d71746458d4531f0c9be9178070e4b7d0017057217608d24acaa4844e3212400005611a4959530406ee7840afe2c5bee194900d01f409142d912400003773e8a81e, 0xb8811e475a5b6770572176923841e681d4902ec23492b2b73ee1aa54d6f9cb03796fa93233d1b328fa53fc7b6507adc7ac13dd25d449fc984e6d3b9eb000ba13ba770009ac23492b2b73ee0e245411119b2a30d01aa7138f, 0x3d61dda0c837689c970834900000f5c15c8264bb04117771023c8e24543023492b2b696d9dc9923842e7bcd03a4b81a0c95ca920f5d42b947b841d9c51125daa99a0ded65af5e79300ae2ea848d928519aa7b3e7ac0001e, 0x8ba322c6a29c480ac8d47c8ee6f2db0b2c4ca7950271330f8d524a46f2a41479e73273da783eb1de9f1fc09900123ae4dca08d73ee0ae4b8689d2651b99531d64ccd0fcd459427700173c230c61772389150c925656d2db3, 0x10739a3eac944a92124000058921240008bb5ad5b2198909200002c5b67ac0001e4d98920601d35105d728c93ce00020846925656475a5b6772648e1024573c0f5c15c9712e1847176264bb1eb18c305245ca54a9ad3bc6b, 0xb4b6cee4c91c2011a495cf03d710f39eb8ba6ed700348184dd82850b955112440456d51ac9a884f84094202e95279c004980df2b654a79440e6d3e00091d724285ca08d17649595b9f705725c42ec89d264676664b230e06, 0x8c079c7c5d7209b1c780013210423492b2b23ad2db303d17464624234b800e9a882eb9464b9000173c230c69256553bb7d71e0013a8b80a6d65e3dc103cdf40027517014de3b33710778d40c95cad64000990832389150c, 0x5702a475a5b67247085cf03d712e19be18c0393ad872343062ea2972cb82bf84003a6a006ae5bf4326efc9450930c6034971841cf380008211a49595b9e264f38c671f011cb30526ee41beb761320004c84191d69648e10, 0xa19696d9c91c2173c0f1e771e074d42e5192e42da39c3ce0000edc15c970cbb2290817c9ce39c0017057217603a6a1e6ae5bf492c06b9c000fd9cb059484e400012e5c0dd9c78008b21648d40c6ec000208469256544cc59, 0x8d62ee495958b20ae05122080070e4e265b82f15bbe9b94d44c9b0d9cc19add81c000106475a5923842d99e708d1b8af899b9f7ac0e92e0b2f9e358bb9256562cc0a0388cc5e01a7d264c0e00008211a4959513316647122, 0x8d24aca8998b302a475a5b6772648e10b9f70cdf46e2bf7ad1481d25c165e181c24d06d5b87905af8e524a9520a3d421fb9aae306001c000106475a5923842d99e708d1b8af899b9f7ac0e92e0b2f9ee4bc303d70d14c5d, 0xb2a2662c81cc3279c5ddc408f02a47122a19696d9c91c2173e25c1b192b94d412e466532ce92656e689e6be77422c67389a6a69784d00003c6f9f1ca4952a4147a843f7355c60c0742000162f1466000209e717607ae2047, 0x923842e0ae403a6a1728c923b77c86c7c8eedb4c9a7148ef620d34f44a269b911015a2680002c76e440005bf134268002cf2202680004108d24aca8998b3696e781e0398644d05925c908d410d5ca3240e00003c10423492, 0x92248b085c9b2a2662c82b3ce2ec0e00e4eb61c8d2298d7176e509a25c165e1e26378f8ce4ca45b8a4154cb154960e650ce0cccd40e00008211a495951331640e2758bb1ac8d00eb9e318f38bb03d7102382b81523ad2db3, 0x378f01f1dfa948f614828f4013d86ab89548de64a15c3f6362179260000b2bf12600007ae21c0b93728df099a86a91298c0510d2483b87704a12fd4c1134001bcb6d2b82640002c6301040001eb8770420c8eb9f69423492, 0x192f208695cbbe5d9dfb6d3ce002475c9b9448a86046925656e781eb824982a1c9344325e02e50904980004854a1200002c6767240001eb88070e048eb9372ad2db39238403b0469242685dd7f0ea4981fb4f6a2325729e3, 0x2fa4720e3a10000b1a534a000034ce3728e31c031b8200152ecadc909818831df56e4001b1a5e05e0358c0000595b12f0004eaee48d58703807ae0ae4b886fa475cfb4a11a494910ed842e4841b6631a2ed9524c074d42e5, 0x26e7052502a0a0e748b57c742000161067040000e01e4eb61c8d3b93cf4722556310a226be15c392435af5b6bf54f18c382694dc9d0c64ba61ba9b57bab879c0001e37c18e1d45ba741b83785992c301a4b6c20e3cdc3dbd, 0x710edacad1f0e105c2cd776b079a673580000b087bb600071cef01e37d73eb3864b01472b1c59756226be35882e165d7000058e85d5800a6c41a861911376569fd418c82168e563b8133a38565c091cd9dd43b049eab7261, 0x2bc578002e508d24acac678b2320630c191d726e0ae4b2f712e1a77b941228d80a66611cafdb6668651a7be54ee000230c69256562cc8eb9372a8dcc7b767a0de34f015328182c9b56e140500038e7780f1bea3958c44d7c, 0xc2031aca8c119116633b883762e25c8c95ca9dc29b7d3dc11cafdb6132570af1940200462fb3492ec99522893f8b39c38e1132000ef1c703d705725c4b86d52e32984d90f9eba73b58279e61947b0ca095832990cd0002e3, 0xb82b9135a6c4eec149620ab38922072883af25e3eba61ca9200002c08d73c12a6c5b69dc000469256562ccb98d83203b5c408f6d8ae20a6f317d35aa4837111139e70000700f5c43ce778e3b82a18eb9ac48e08d24a48876, 0x5180002351cb2352c30522b93508eed27b3ed614628c0012be7a28f6b000060a122bedb5aa0001825e2bfb6d2f000023492b2b1665c8c85b75bd9a000972118ae15e414de62fa6b5490e6222275b6002d2c9108d24ae7c8e, 0x173298488a97f2efc005c21522a4002d01522a400227b886f95b5c9a8525232223b4b245dbca5956ab4604a670e881de800b92a12a149476e002bdb142e227d5b0c11c1591b6b58b02eb80002c67ad60005c9af6a31493e8, 0x54b5ed8a09f7d8d555b0c12e36da324f7b9372ae0b5977a89ee2542928776483e86ef6440e9fb1048d9dfac488f29a912ada4f2ca7acf35028aa33b3388ce983ca2a0016fd1522a000ba574281502001139be94b2adc3aad, 0xb3eab5554f517a00238c580f21b64f3d70000b18642403af480002c492f240002c726f200045891d1915bc710c73cd828bd78c0023209fb6cbfee0ae4b2e6f87f599503050ce9fe6c0f89e90bd17a000161252b0e4d40800, 0x56c89d52c64b886f85edc90c4edea15ca94b2ae4a2ad94c9e51038714e30048bf917014d790a700027daadc15c84d6bd982b6d1755b22754b192cbdc4b8723a37c58c449d5e32ff4803c540c1403af201dbc960af485ebd7, 0x7d82405386f152000f5b25037101408a70008a949090120002bdaa58c93dee4dcab82ad860b1413e5c5aadb66b289df65c437d50a4a0a776eb9652cab55b2993ca2070e24054bf91200020489f6ab70572135af660adb45d, 0x26a1bc4800054aa32324f714e7aee1d6426a0015b2a5b9350abdb1413e5c5aa1788c93dee537d1536964881b518305b68bdb02d600f6117d8241e486f152001709a517a002bdb142e2a95465c9a851927bab6182bfdd75c3, 0xc4519eb529852f1ee75c84546375504fc0b469511ddc24a1680002c29688c0002c5d6694004ba4478443a85a036f30a48a91b0ef82d0003f67ea470a9000a96e4dcaa851927bab61835ed8a09f2e25e1aa37d152381f6090, 0x62824152dc9a84ada0257c8c93dee537d519251361ecc4519eb529852eede424a5956ab5482889ae9e51044514e000705c4b86ad952dc9a845e048354808785725975b15ed8a57c8c93dee537d5192506086f14e9b0f6137, 0xaf96457fa81104d61ad1d726207453a130000b1cf8a70015ed8a2b654b726a1178120d520257c8c93dee537d928382e205a14eef5153b7588fa1bbc4794c7ec6c2ad1b30bdc4a130b4002e24a577eab5104a6454002e257b, 0x1835ed8a1786a9011be9e15c965c2d36d17b60571213b4a06dac01e974e0915269a189b0dd9ec81c29f1111f8ce1680005a56c30552dc9a84db6c0d7b629190ee9786a8242024f7b94df50981b6b007abe1350deef515000, 0xa181dae22486684dd0c8bd2bcf03130a517a00023492b2b1b233c5919123ae4876798f9e1537f07ec515285a52f50841cc89284d4fda6917b038bc0bd00140d3b178001071e897a17a000482a5519726e55428c93dceeab6, 0x26a00247122a19696d9dc992384023492b9e0780e9a8376b962e8c94d84548a80091c48a86046925656d2db3b93247085cf1320700f5c1191164dd9e76662f418461669729358bd00170423492b2b73cf3b338b32e6338c8, 0x26e0f017a1624c29e072b069ed442b83633e661f38360000d9f30360017057241b2ed5fc203d0164571523792bc0025cc8eb921dad2c9108d24ae7dc4b8388b0cadb8369ad3bb054157295bd9c51125c2d06f1642ed24350, 0xb877065c91506c0f3116198369ad3bb05415728ae2b7b38a224b85a0de2c85da486a00d8000414523c41e00003807a5c8bd91c48a86046925656d2db39238403b5cf1337057259726aee635c5db1a76d3647766aa824315e, 0xc3306c2c9eb4d2161e6de703a2ec3ac0e4ca47e3dc775641600001c08d24aca836814572be09903c2f70cdc4c4506ee7b050b12389150c1e268886bc019278d728580002f6475a5b6772648e100381d823492b9e2640f5c4, 0x35029e072654fe9f4af47c05e525f0df8078001f3a657d2fe89313500011a495952fc5fe3e126001712e183cc458660d85922ac907883c0000b18a91500007023492b2a0da0515caf82f6475a5b67247085cf13207ae2622, 0xb0ee41e1767395fdf397806c000161782f000114d5e8badb53602fb3c578bc000ae2925af3d016c578000460b11740e46b3b724aca8368155f03b15c17aee6db01e13373e475a59238401e5b3b82b909a8f121a0fc64ae5, 0x21e0000f5c15c85d8ae57c1123040a9d7078fa45ea4c7722f4003880b165593c300ea4785e800058778e390f20d1642cd0c40af9c2c0000595f41e0001320700f5c15c970e475cfb4a11a494910ed842d9d9517a0da0515c, 0x5ca78c878001135f2e0ae42ec571af137b6d430b6dc34997eb1310f8c81b8f1d375ca5e2c310f0000b1d0178000226be15c6bc4dedb06321e79cbc40f05ea4a2c4664c503b031da37f39487800058c30f38000584dce0d6c, 0x7ae0ae42ed470ae57c112216b18bd3cc43daf53687477909dfaa797ce9d0290b31c68b22a17a0001624a454000165e9426001c101eb82b90bb51c2b95f044885ac7644f335e21ee21db058b2b256bbc6450c32818497, 0x2ed2e8e38b3a971926324cbf480a3ab277041bb1310f00007ae0ae42ed470ae57c1122f5f3bd097471c59937bf552e324c64991d50138264f898370bd001470ae57c11207ae0ae417b2e8e38b38c89322e8507729aada8bd, 0x32550a38dc917e000163ac4ec0000e036a38572be0997a04de6301ebf48a8449be0dc1be320c0692db08391c70f070bea490000701b51c11358c0f22ac4ce091500005884d1500004c84d09800094ec50980026e07ae0ae4, 0xa189240001eb82b90bb01c06d470ae57c11358c4cbd021f05c5f9de71147c5f8000380da8e15c1322f6be089ac607ae0ae42ecf4087c1717f6f66edc408e4dc42cc649861afd22a4936d53b2fa33803525de6a1cb96861e3, 0x380009bcc61e2d785f8000380da8e15caf822442d6313207ae0ae4b885d85e8bf4933192635e26e11c87dfaa788a951d368751d634d3a0b2c9cce471c1ca484c800705430b6992bcb78cf38500c7191518003bce21c1205, 0x452b7cc3a2a000f22118472540000e01b06d31842d63a38d91bd82503d71023d8b99cc58afcba13243c0002c2542640001c03758dbd82503c778e3b8882f47c1b00003c0701b51cac6226be15c1324349bc2317e779c451f, 0x5b6ec11b3ca84d624b5800a0b611bd51199e094805b8b16b6c00085ac76228609b28a5ad72507a397019de1bc5ea8eb75be196421ab2a3001702c433bc36a6dc99c1b6cf6101aa3001490ce46b8bb1723529b5360029224b, 0x5c9712cad1f40b52e3202a1664a8bb24c7ad1d1015fa4960beb32e545478c323fd2d7816731910000b0b596b000216b1d88b2b54a32536acca64373a120d43283d04a0b611bd16b5c86469fd1cb80a8e69d11bad7f478b93, 0xbf40bd8c5873236f2f299232200059db3404644001917054300e01b10b58e8e36406d0e1bd82503d705725c482e4aa5d0b3b669304c00377280ac3864324e2817b8b3ce4a800382a180700d885ac7471b2036870dec0f5c1, 0x87043e2824c2ed319bd8257a0266c3cba1671d04c8002556000e01b06d31842d63a38d921c37b04a07ae0ae42ec931b19917a0264384ba2540009558003806c42d63a38d901b43803d7057224c6c65d9c150c2da096e2047, 0x6f30241b5cf08c06d521eb1320001f20a8120f68a83600007ae0ae4b8807012b7b037472b18856c80da1c10f8a093095536874266fd53c8eb16e34d3a16705df92013b5180539080380001b01eb82b900e01b10b58e8e364, 0x1e736e515bd2fa90d1521123908060000b7e845088005d09b915000058644c8800818644ed47e81cc4c8f991001030ed40e73e478c88000584a895000b80e11d292a254002db35e26f4598612a0000b31790f0000700f51c, 0x2540000f5faa797131104726f4da1d45b8d34e8602924024a98c5ef180000165922540000f5faa790ea9d4698b74d80e09f6c971023937790618879c9c45705721be8e3458952760dc19e32191b0f2586005b6d97147a107, 0xa1845aa5d950c718d8c192b0ef9c6000026e8088b02fb0079c8b00003d710c313721e727115fa08e07060382a184a88b5803cec61e0d873256f06000013ed908b1927830fd7d03e22c0002301c13e07ae254b4021808b5a0, 0xaf8458c8c99186db1a48f41e736edeac41800000e0992e227c9526ab6a644000594d84a80001c03d1ae2ea3a3b6995fa11600007ae204726e301bdd7c5c03000036403d710c313721e727115fa08e070604758bae09f6614, 0xb944740001eb898889b899039705720c003a216d448eb9f69649491c211ae2eb63b2a8e88ee14bbe0be3bc9442ca124c04022cd3da8c297b661060000058ecc8b00003d7131118608e4dc0e0992e227ce490f79030012ae0, 0x3cef0c325668c62680002cac03000001eb8988afd18608e4dc0e0992e227ee0ae41804944f5638eb1ae2ec8eb9e06e49491475725b1d951920bd729a85c15f0ed91d7c25dabf9917ce26ac389a0011af02a7d93903824587, 0x474d7a3aa0c30881d47064b00f0e1329b30c00016184308002e1184308002c7d715e37331183e51c6100054ba6c008010000382644f81eb884dc23986bf58884d4ba16752e3209d91f1d23ac5d40558c428c07d985017b4a, 0x7180c92332e0d78c11c93b6000c301c03d851f64baa9723e320b30c960231babaa51728cdcb56eada9d96b8b11994cceb52a6440001c03d851f64baa9723e63085ac6276320b3134264b889fb82b92e23b98e91ace4ab7, 0x30a0025d0b3004e0a8654b91f31842d638c82684c81c03cfb30a1864eb864c89dba3e844c221656f8a8c29840000b2b8a160000704c97113e079af0b23922c460a11000009c150ca9723c42d638c80704c97113e07ae1dc1, 0xb6719043850acd2b8019db0000b30c82d05d2dee0ae4b886180ed8f3230f0c3000b84644c880041c644c8800709416c237ab809d50dbe76bd63eb8af1b980f828548322002dfdae30c0001602d05d2dee786410b172c783e, 0x1104f1b0581e21600002c05a0ba5b90011cdb53981e0b14da1d2138c54e41f54b0b318e4c4ba31af9c2c00005823816b6d4e61600f106a18614ed9869742ced9898a3e7542c0000580b4174b703d7102c2b78b661a5d0b3, 0x6162184e00003c2ccc245dc332eaa5c8f98c216b189a038264b889f0b02fdaf2113920f80a9eb30a1600002cae0614000b33091753acba004e0a8616da9723c42d638c82680e0992e227dbdd7c2988cd0b45807c143152b6, 0x8c1189aa9c00000b0afa126db01adb09c03c706a5d95974619a2d1c10b5c4148623806180024a8821dce000005901af93e703a0a412d716174725acb930c0001601eb8970cdf125ac627a475cf924c944e62441870172806, 0xb6c2710915f5f4078e0b6d30c1de0348ea38216b89c08c87569b51f20c192861bd8b91a902d663b66a675ce659261800299535208ed80003c702325c48c175179a18a34d5535c61874fba505800c96d0018b33aa002ca863, 0x8c8a661a5bb8f163d0320946d0a481a3d206002322f303d60032003bb62cdaade89404500002c42457d7d1868c8276a1d658c21c28e5b610b5c44e01eb82b90e0d36a3e4183250c40b7acd49141673994da0484e4180002c, 0x8bb8642c064b0000dd5d19af772d5bd3b2d6f0c0a8c339320c0100005923a8e5b610b5c40f5c430c8304e2122bebe8df1c18c827438543acb184832f32280068845bb9d1a4205295332663c28a186a85c64893fa40c61800, 0x3d240c81800058e5461a39974485fa9030002ce735bb16600016203b10f9459800b82b90bb0f1393339dcab7bd0162c00580000b02c0580000982c058000129da8580002680e0992e227c0f4ba16752c4ec8fac621401184, 0x46d23490a03402d884916b7e90048f1840000b1ca16b0000b2c41210000704c89fb9f3184d1716bc216b180203d7057259737d1753ae19bd0fcec0029a6d7395bcce16640d73a3689b8013f106000216b181c1325c44fa3b, 0xb22612732e7a43376de9fd41c054c20001328200e23bb9f58c0117113e07ae21be30c40d0254b4033dd04a85bd18043ccc541c000148628536310480010b58c014507e6468fe8000382644fcc61345c5af085ac60080f5c4, 0x38264b889f5f41004d35e10b58c0159737c618fe9035ce8d890b621245adfa11e1110061a0b35253deca86356e89881800132070b889f30c7f6e7d6347682081a09206001022039cc7f4005cf98c0704c97113ebe84d35e, 0xb88d797d37baf8418c224c08126481ae023482690dbd4f28816239b2060004c81c13f3184d1716bd5f1bd8855c046ab180203d7057259737c8d890a036c4f50490882d62cc8f5e6802a490480003d70572184498ee6e7cc6, 0x1325c44fd6398c84450b7baf8531198b10120228d26b07b0e972c3cc6af9c8d1060000084d01c1325c44f81eb9f58c42cc60b0d788183e6e40b81680838118abddd4228adc81800b9f31842899b222680e17113e07ae0ae4, 0x91c1ea489ecb320f81694c3bf43a8616d826ada4a49c5086ea529910000b2e7846abd24acac8eb921ea488590a0138965ca8f919e3bab73aeacace47b5102f24bb023c23259aae53506100002c3224500001c07c40c0109a, 0x8bf73c0d92e1e24689bc92b2b23ae487a923842d9875b79525a7b5160a141ea5ca23c47c27352752ade3bb2607c1dece143564ac24c2883be8c03a5a49c0824ef8005d29e104800058c6cef800b82b902345d8bf73c0d92e, 0x9d1f181328214428000468bb17ee781b25c4de49595818dd909b4f6a2f510db522e286c00046925656e7be98ac13a3e3026504290d80041d81a072e702ab70d021300011a49595b9e4b02747c604c5c8520e00011a2ee19, 0x92373d828500b2eb6e52b7b38a22d20146a2838933fa83f15ce401400123ae4850b94adc7891a26e11ae790a7a8d3d1c9595f03741903390d39a2b9a049c0500a00069f73d6e30d7f40c9c6ce64720002c846925656e792c, 0x8bb73c0d92e1e24689bc92b2b23ae487a9237070cae4322c14285ca56f6714401424a649f9d0c75b43ad23f018a62cbd4db0280009b91a1e211a2ee1932277ee0ae4b8773c0d92e4360500a0002344dc23492b2b23ae487a, 0x40781981d10b6a2475a59238422eda20660000e03e2060084d0992e227c0f5c15c841a475a508d24a48e10b931753ae19228f9d828590a17283eab76aa242ce35e930a205d875460d3da8da47a846cc23030280cc00046, 0x13e42a2205a9ce4280048eb4b2470809903d705a82482140022eb05a851103749751329556a909684180001c10b6a00dc5d18a31400085b503146280003a0781f4092e32383d491a2524ad9e10a186a0dd88d0b2f3062800, 0x34411a2ea75925656e4da592206c7881c07c40c4d0992e227c0f09720c4285ddb62286088300013e0f84b8b2228000198f1206314f381b5c12389150c34411a2edc9b4a0701f10a010f0c850004eb2380e03e0042684c971, 0x7c0cc788c520d58e631c9423338a62333deadc0459841a020000331e23140e03e2060084d01e08c06e491065ca2346490a422418001be08d73c854d24c77223710a0000b023492b2b8be6746c56e9b4850000672389150c, 0x14eb948f11d81c9d45f80008c8d91d47d066000818080661180d9eb010000041030042680e0992e227c0f5c15c9712b188598c8585fb5e2ec7266701577361d1b185a277a2269eb25c8048f1d78020cc001031340704c89f, 0x350f617297619309862800b9e06c8a81e1320700403308d24ad2e1413427c5904017e074d42e519245a1334f17e0000e09913e5c423492b2a078046141342c8c15b6b9e06c8a8770f2102475c906600ae092e4229a464be1, 0x90001f091d2140002346b1320213489ab4b24a47491c200780e03369ed4462d95b9efb001171b82b92cb935b0f019203e57c21208f60519d6ca3b8480017057224cafeee483000b82b9087bc87729308180003d7057201d, 0x91d69648e10c280084d0bf1761d5a7b5118a4b934903192b94830484eb0388f11f7c31de06ab24cb1ec5f800132020232691356964948e9238400f01c066d3da88c5245432cadc9b9f850015c18d6120d110a18d03607265, 0xea41a0713523f1ee35c775642700002c2bc2fc0048e2454300f09903802019da59238400d846b9e0084d17113f705725c422a2fc4e20c42c076da3b98d681e13176aff7c9b689c00173c0d91508d24aca81e13207004033, 0x13e0780156310a2fc2c2fa01026ae2275bd160014a5ba6c755060c500027263085ac60700f008c282684ca1142c2fc000080042680e0992e207ae0ae4b8723ae7da508c06e49491c216544e11a1e3775f381d4842fd348bb, 0xb00000409c2540080e0992e207442da891d69649491245840d450c798b97150bf0000700f008c280084d0992e227ee209cac6216630bf0b0be862b5e7735f1061866da1de0345c81819031569a6c2700009c98c0704c971, 0x1325c44fdc4af88301700551c0f55bd0ea185b4d155f1422c64c0c58c0a48c68c67ce314005c15c965e9b59540b47d3d0c50002700e01e011851f6002134264b889fb8973eb18586e4d790602e8c00154746256e192c03ab, 0x69f655c7d7c4d3615ff1e7192b942427581b07df091e0040000409c2540700f6147d82684c97113e16062d8516484458d6321523ad281b2441e6e4e267861600002c182c30b915f2140002c0081384a80e01ec28fb00109a, 0x81903a0f9d706139addc575940cc0001c07c1d5a78023bc07ae0ae42541642804faf646004cbc19119d4b8bb1702951b92c8af6c20f8300100000e0992e20784d002010fb30a09c2542fc2c4c60ea41ae7846037248198bb, 0x100cc245633cd2f1bdd7c6e29240abdd9a147c9b8581340200002c5ae2680002c3521600000238e7780e0992e207819d639789268fbcc0900003ab4f00471c4c81c03d705725cf08d2485dd9519116633b331702951b91f, 0x8d2493bd958b2020000330ead3c011c73bc2640e01eb82b92cbdc4ac679a5e24902b6568fa36243191ee3d94c81200000800471cef09903d70419848ac679a5e57c76c926ba402a3ece17e833000008ef382a182640e01e, 0x524acac597d87ac1f0c891d724ef4910102644f85009e026e5355121260593b72c61200000203c6f842da8925654433885ca32419800004779c150c38e1d5a780803a216d415a924d46cabce8ce47c0400000402019848, 0xb820ce3609913e5c6db333091238ef491c20021c11c70f26f3133cfb02f9c3a80003d70419dcf00411a495958d80704c89f2e36d999848037165f61eb07c322475c93bd50804dca120f3e30c0d1061d40001c08d73c0d81e, 0x900000e046b9e06c0f0029256562cbec3d60f86400813227ee20751642150c87500007ae0833b9e00823492b2b1b00e09913e5c6db333037165f61eb07c0205908306021400046b9e06c0f01c00524acac597d87ac3a86e, 0x71147d2482a067712001194e6b8005875000008e38993bc0782456371147d2482a0677109b8475c011c00033010008e39de038264b889f03d23ae784603724a48e10b2ae222cc6c192fb1729eb0901d44b937b02285f38c6, 0x100000f01c13227cb88023bc71c0403309158dc43b64936568f82aa9611ebe3cc0b35deba070186fcc5e802000008ef01e09158dc451fb2a925db00838e0704c89f08f0003a8709355dc8b847000008e38993bc07824563, 0x36561ad02704af309b4e6b760557bbd609a0cd0a0475b06f9aed97090b91c05363a8120002d136e1200002c08e11c0012468e11c000026f63b81535a09a32e320330000097382702a021a7b786f88500e0000584d813b43, 0x10c0be031758362400000203b644ac0826b714c178860000097381d1dcdec0d9586b409e0a02579939add815091604ba99f0ead74268334291916c1be10b5a2cb8f9a361200002c6822140002c5d81d4000025ce0747737b, 0x73ee680eb8d0556ee6d4e54b93a15e8aa528ae26f5c488a8804d000b7b3744a09212732e75d0c57b4226f5c4b1c9e51041c1380008417c0102680040d80c2640000203ad61bd81b1dcd68ac09700006ec88826f60940ac53, 0x49c2f40000204adee1909713e2409d0990376469081d2b03b9e62e704e0567317533e57f0ab5d0e0852ca84d16444d30275c0a2ec00002b2b1be64c66b0e9d57389a1640001601007e42012d56aaf65647591b7b3744d09c, 0xb0d30e6014d508eaa4845c39c3917010a000008e093705e79c3a81daff55c62b960378541559118c98290cc91920004f83d5ec31400137382e580dd2117a2fc53a2d3e100c6180005849c5f800004e580d81d39cb7601b9a, 0x8df7262ca6b72d011fb01ba87645298536fa79c6401d4c0b648b80000537619515aae315cb5568080940d93a7ed646c3a75a4294e604c4a86b113cdc988b3245491400000a6ed08a19662195153824dcbad7f42e1d418040, 0x8a8460370d25f6460002d22ce46000002a11432195150c64dcbad7f2283e03a83092e1b91182bb2c332c89bf9ca45c0002c6ced007c0f80000089bd7f1941d48a000005454e0d9526f3746490aaae4506291721400001595, 0xb1d45684251084fbd723122ca498005bd02027d165e023a002a5d9550b1ad5e47723600001063214a228450c864ffe8a9c126f55c62b96aad0101281b2104eac88c3b7b11d622799b7115659f306288048ae4b2e9456c2e2]
private def sub_c_0_7 : List Nat := [0x58936e6ecf95815e88d8198cc8095ca878ef1bd5d587996064005bd170b126dcf95815e88dcfc9fe07d0957f0329e408406232aba25557930a715111daac0fc9302520e3d1e8819000042abcddb7ab126dac54f20fc12c54, 0x4afdaca82a09a2cae4a60a843261d51a8b29d63a84106042800002865421ffd1538218eca937214a208bd57230314178c972d558f3875b7b11c1281d5889e5fb35a9b63180c9d142809d65b5d7004f0d63ef1920005c5bd, 0xc0b04d3a8bb000009b454b26f55c8536521400001508a187049b89f11374602025036421fb5911864280e8a712645d8c9182140005c4dd9f20666f49953b3fe7f2c22300001634022e0004489f26e706e881bb23010840c3, 0xe101865833164774240000040747737b036561ad01c090b9c13d9110539add81526e850178bb6ba6f8cf8cb6d1190ee90a00000a193ffa2a075bd825036560773cc02b3984b88913e2409d099176f5b0136821498065040, 0xb8842912b78236002e20ad44b0a6131b1214000014e6b76bbd652c94fa44f0491a7e3120821b344ab885d800090056ba85112e240000029cd6ec0a81d6f606c775912b14844135a82807024090214d6eba9752be2ef0a9be, 0x8d2488e9a8194b949300000406c0b35823a0000109009139add81d6b6494ac48eb9f694234928fb724d415ab2abbd7291b02c44e2cdc1b88a5972225b94952135862360000135b24a05573ce66ead60d2a0805c0b6738bb, 0x80e4980043aa731882c82d79846c0006309b65493af30dc142fd130a103240000209139add81512046c9b9c10600bc4bdd111249ac8958104da2a59dd24f778648900016540a8c937f866338c90011a62da9924e0009bda5, 0x1006f88bce6b762200ab580a232e3259510d23ad284602d1f63e5c93507a056acab94b9630d868ae4c0000029cd6ec0adc437c45c0e875b9f644ac082a5714c19b580a232dadc644336566d2ef9d139591080100002ac849, 0x1dee6107ae703a09d0a1586ba65c411b1a6f39addd9509a18c649dd2360b9e604f0b2498a8920101089c00861000017426710c000011be22e076732e702b6ec401306f606c775912b0218410336b467e9582706a20000002, 0x8c8219b40507f04809304905a1b6a7bccaa03243245c56cabb02c8b06e985112b07000dc000377020dc000028c952e9b60d5e63240055909302c24800a97534430000042409b875b9f646908213a41204b89f112054e0dd1, 0x35056aca9d678eb7815b7534a8201702d101710852256f00dc00609177270a30800001200ad810a225c24800004240240155cf3980e9373828504b875a6f7444f88904e146e79b1b2256290b5d0425a8cb9d21dee604054b, 0xc32b92c1a4b930f8d424a9100001680ea1000024704826e11a495958d71ef0cab20931dda891f7a81240002c0921240030977412400002a975d69c0480000080ece65ce0542409006e125ad9252b173ed28469252463e875, 0x56469ba9a54060b816b7864139dc6d86092f8c5e4a992f12142609931866c1849000008ac48e0904dc23492b4a6a2489d65bcb96ca81bb9e4941b81d5e4f1c15b7534a80c1702d6f0c81c6849178f50c9b6d28d120405c1, 0x6f03b085d899ca2400000226e56023492b2a07424913b82b92cbdc48b220247048b4a6a172dc903773c92837406d57123203d6102c302db94b068d9e87cad44430000042009b95808d24ad29a85cb2440ddcf91c4941b81d, 0x21a1240002c386200000022b011a495a5350b96cac8eb9373c9283703a4dc400492263222cc6737d7104337513f65a118906f16185d9e81f57281947b16b46e63aafade4c8cb99404edd024800058bb45d80008d24acadcf, 0x99c3c6014d01e45896b432854f7476dfb06e27ecb05e7ecde2320b6407654484230bc000644993a28c6018900000082483703a25ecb11769e3d9ae0860000081b81d24a562e7da508c06e491a85ca1244b87523a2004f8ca, 0x24ad6ec08ed85533860c029a03c858c322c40eee0a8236b164248000040741b8495ba2189bb5bb023b478cce183009eecd08543ca19162b82b902f375406de19038d7f42f235a3446b165410370000084301d0924ddadd81, 0x7a847c8f401a9765443477b2e91d6c429110821f2cf9af492c482740bc00285a2b1200001658a10c00001375af82004938d06e125b21216410a82f3d4832465b68a105a1357d0700bc000b591f23d19e00d95a9617800002, 0xb2cd3c988f61f8d70928800000081b85e69e80e2d37526ed608b8ee71ad68b59250bc0000105e6f04ddac1172621780000206ee344905e26ed61bd8ee262d68b59250bc0000109271a0dc403750bc3c48d35b24a4859016b, 0x12025c002c44f2882228900000088b8a7126200000026b0b804485e0000081b85e13e226cb08022e4ddbc2038b4125b20fc10c486118258710aab791959cc357f04d0e01240002c7082180000226e49424b5b1e212400002, 0x104086ded2b8a683ca53fd05e864291e7b8a0e018c331d4000011370bc06ec889722e29ecb0949cc20addceb8a61fc17a196443a80000204adec0d908b2245c53880124252864e6a436ee75d2aa11376deabd9d17126f294, 0x77472a5c641d855ad32b7b015983711b1f0da017d62c2d658662d89cd6ee729044fcfc48d800004adc9b90b3435548d80005842c85800bf65d4afe1573a42c0002ca303b00008913e4dce085e0376444bb7b1d44c673521, 0x7a54a324e8b2a4ce301300000b1ca91b0004dce085e0376444bb7b04a27c448eab894221950c1004c673521104086dd9529bb4ae29a0f9d0ff417933574148f3c959450748da2a1d400001508a196621951524a4dee783a, 0xa19398415bb9d74222987fb880bd912190f8000751373821780dd9112e3b9bd82526339973d211044daded2b8a652b0982f17e726b11b1236771fe83e2617110c8900f93783e000b7b3756287c9b6c856207c00139a8ac32, 0x920543e5816b6495ba8ea2600001bb64b021f08cb6d1420b57d070b2a13579c491d400001378160d3c5f800058d0c580001602588d8960015468109612c002a8d011602c0000023824dc2f01b12f6443e11714e20049094, 0x476440c0ce8a54410852d8a2a2ac558000040dc248150f9605ad9255cf399a791e26af512d9592bc8211dc2926a0001658f2bc0007b9819d05640000206e1240a87cb02d6c929192603f00d908b2314c411350000088d037, 0x539addae7a54ae8854952275ecac8000044d41b84902a1f173941b02d6c9289617ed92735bb156dd52d89f1f84688201b3636448811ba42604e5cdd9d0aea954952155ec898ab000f5a11925208002735bb02ab9caf208, 0xb226fa908881d1376debd457a3895c2066d926e6d8f41580000113506e1240a87c5ce506c0b5b24a2585fb649cd6ec8d11926027c7e15e2080940d9b1b224408dd2110472e6edbd8a6566744e5158a515edc412137898000, 0xb2246c411e912eff6958bf0000b0d18ac0000081b84902a1f2735bb5ce506c0b5b24ad904b0bf26a2ac984404b63f0af2084764408d9e91594a93f2ca592250853ffa110ca0b3f15762ac0003702a1f2735bb9d1396668ac, 0x13e2260dbf63820cc0000206e12673015b761f0558ac13e2245f9256b642cba8512bf55c12b7b0380a84bc0480c1d41984d5b06fa32085b2f5a28d8f9038000010370920543e0ab1582244fae76c87247e15e20806c9b1b1, 0xa336a3053aa1d19e3b8851561440002c1562ac000266902ac0053c5622140001ea2ada2d34065ee1440000202a4940e0372ea57eab85e12e095bd81bb2220a29d2b33c8b019c060ea0eec053687569a3051ac1f0c424800, 0x5d49bc5f80091c11a4911db936562cd1ba842b00000209339add8155ce0701b8250363b89b5917a14866edbd0a225c841e922eb6849894a193ae9550857b3a2e24de5282404280000420892c53a5701939875b014da1d5a6, 0x6e2fc5b04f25c0a5b44064e6c745f800004495394e6b76072c8d219bb6f4109fe0a50745fceba54af6740e2570a52e24a5a110c96450c1f1290660bf0016f66ece6b773a272a9457a2426f0e2000ae54aca69322fc5f800, 0x92205c8edca768c6ace3de51041ce21fb92ee5e4a06f4602c64c0f80000081b8895ce09c42ae00920705fbd009e4b814d80b4d43972d15a18330df09b3dc2d5200f40000b0660cc000099a10cc00000a735bb1582249281c, 0xa5ee60935312a34cc8bd351684c17b87426abe47d8740000b1771350004941dd80a6d69a3010ba1c9a1f4d0c9ca6c898000b000ec26801216000010f406e2257382710ab80928494e4072a5dc9a560a44112eb221402cda5, 0x8b346ee50531e80000ad91a42084ff0523cb075cc1262404c0000021e8b9c138850924940e0b61f0da03a4064e61d58e83bb001429b5e293e3e00000206e225702e704e495390159cc07247368b23484415bd0434b4291e5, 0x1f0002855096d6544000025c139addc8eb9f69423492922476e4af725d1f6cac59a3719ee527d76865165053b38fc54419a92e3e00000206e2257382710ab80928494e539add81c1e83e1e813091d73c2349223b7257bd95, 0x1c4000011254c413c97029077600a8d36b4c9980090b5cb4560805b37c7c59c8b50beb0c980005aa17c2f800004b9ccb837112b80139254e40540e0f8b224c29088204314e959fe0a47943a15173049828a70188480873d5, 0xb760557381c06e224138855c07a47a1971f02b05fd91a4220a6e8213fc148f293006638aa58293babdc970402c02140000224a3897b92e2b2388000400da13c16c4481a0c191959001486c0536b4d4553a0e29b49a30cc59, 0xb4b2448ec7c8b2a5ae5461b3925d4405100000973b5804e0dd701254e40567301c91cda2c8d211056f410d2d3fc148f2d2f73049a988c42414cdfc5350e8145380fb7aa14400002092215af3581dc2140000224a125394e6, 0x520eec00fba6d69a87515a182ac5f9b9914124002d13702fc0000224a0701ba330520eec0151a6d0ead35150e918daad391580014a29c8f41d0000025ce822be37b9cd6ec9281c06e146a5dc9a560a6ca8825ee4b8a6591, 0x1591315b8bf001472c895f276054560000044940e0376f75f119ae06b1602cb5a622f43a8a8f6a18331b396110a000010516b16588bb671ec144000021dc4c5b2917b2c144000020380de732e7092215bdb5804e145198ac, 0xbcd60af89f1123040712e0ee5807100005952c14aeca703100000210a4940e0371880949889722e57c5fd961821d5118990da2140000224a0701b85e6b0226cb1171ed2a85f92e5f01946200000457e6748e0776029b60f, 0x8a3d0000021c4494248510380dc12b7b0363b898917b2c2486699e14e2b0620292bed5111cce13362c1f0e2000008928490a20701b885a9772462029b2b5087101b26225c561172beee6cb0c14eaad9119601c400001037, 0xb02120788c1805340d20b1a19602875a617e000011250380dc248511c4179ac15f13e226cb4ce1820388bb4f1ec3e05fcaa0ea2c57c11e9dc3d0248000040380e0371880a6774610ee4b97c0f409d06dbf94c1f00020fc48, 0xa1d4568609b1c51ca3545cbdcadf0551a8c18214a0ff9006c895be51c400001029b0169a8a9bea1d4329b10b24ada01dab61c57b95b8f88f26c9b3be924c388000bc11132c93000562ad2450f80016029b02965ecb471000, 0xb2e0dc0e0491c42fc92c3a2c28d4b3d1aa73278a606f480c38b0800b877041b9708c1278b19670000b18216300000a1d60aa34c7911b31112584000ee8704ec000892b95f1af1300000085f9250520eec0368a6d0ead3119, 0xa22e212e308582548a944111cc200054a9aee21be25c580b94a9c4910d3c8b99bcd858d1840012a656a7c5885c80054b130260005d59bb258b39603f82a65497000137510b1a2ce002bdc3a2c346ae4dca2c2002e0ae4, 0x95bd7b1301248d6092c24ec1b81c1c42fc9812ebab70c92a7251129147a0030972a4f5c92c7239b44a995e4f8c2852b3f3d8c3098001708c3186000b992c18600061517e3120e47219c1ec498662e985000491e2985, 0xa1cf4d1690702d26cb0800004adc2493b06e070710bf2604baeae09b82b92cbdc437c46892af74e55ecb097013011900a35c091aa2e2880d01b4b9569c488620d963c32d9c933e97a8971a7c4361a7e84e098000b84cb163, 0x383885f93025c46892a72c12adee0ae4b2f7544c05927f374b39703f56944c000c137057211a2c2b165113f552918b94f80a5694234925104fc005c24ae5c8002cf27e4fc00002b82b92522a994569e2a2524a2934bdcde, 0x393758d16125413c284a89582a53cbd32c2000984dd6340dc9701c27f16e4b9613f9259b0bd32c023c5336f72e470b080063516dbfc973f94a5b0bd394023c53397238dbc16aa48885840014c0df1109f8000041249d837, 0x57d282660cf2e0000010370381245f9254e43897b91a276260b0d3c2604b8280598c94ea1d28892e53037dd58b926118167b7b11d62167000c68b3907388e5cb38006c2f4e178baa53314b38005a0ba85d0ba0000dc9812e, 0xab859c0045b92eb15444c292aa25841610003ba201590000081b81c0922fc981251c4bdd3911a2764b84c1612ce4fe2db7f92e7f162a88a97190acd668c18796c1709b6e6d8d0b96c22600045b8c959aa5c9751381235529, 0x8cf11d2c93f000494a606e0de4fe3245c9312741284fb2a8c18d4672585c1e9bde75a651f493f00041ce23972e00022dc972c259cb81fc9bb1c98d2896c2f4e615b714ce5cb08008b725cb09fc9bac6847b612e00022dd7b, 0x37a10e2cd0ca3f420c280005810c21800b7b37623ac44f2e6c83a2072e9d1179850000b43684f888610005368751669c9720000081b81c0922fc980e224abdc4c5742b24b93916127e5840006e0de4fe3249893b6f6caac4, 0xa53d8390005cc2bc57800a0c500a00000056f66ecde88eb15e24953220018d1c411ed84c68000043889718424a2fd7bc61baa5c8c2b1a30d2a5b79fc14cd84c28006342a5e9b61238299cb986000008928bf1c4bdcc2bc4, 0xa3732a63ac90fd6ed8b8f62a4ca2195c30e40000112506e070248bf1c4bdc4c5742609c8ac92e2c3186ea97230a6366edbd322b113c8919b6e6d629f320e880189fb948b92e227491c1cacbd082809456c50c5e8f08578eb, 0x8e136e3306e8c2a255c56663d20a40a962c200135aa56fe5000018631a3ac0037fb3253057800b2a1e48d0538b319ee525954b39e4bd4351094c4c0000044941b81c0922fc712f71301c88c8530e0da2cadc98e5166e5292, 0x6bd13de802530a494c3418098c14d28590a04a81f0098bb2602d18d00000812a854f2b10149fb34ae6e0f12a1b163a2e8e030c000013d06bca153cac47acafc14b9b83cbd86c58e2543822e9850016f66ecde88eb16a5c64, 0x8ce464c6933574af0c8cc77cac5c19185000b44d399100014d7918d00027e8e010414de41b40a8bf73ed281b9221d935aa425c75a22acb38861800048a976554293731ad7a27bd030a61892c2330a0000154bb2aa1562137, 0xa2a6440000218284ade8109bb6d9ba8ee2e25700e83430cda2a59fb85f63917d15322000161252b0e48c30000049e562137a96a16ca84830a6188201d0527ee17bde2f53766dd8e35b4228a810a188befa0fcaf10e287c59, 0x30a644758000040dc0e04917e4c07107216230492af76d152ee48982b24baca8400f29ca2cc674b2502a149c929010a61fb85e3acb0bdf30a644cb000004040c888913e305095bd9ba3b8c36026d0076a59fb6c90bec722f, 0xc1e1240000224a0701b84917e9c8712f72601c858879080305b454bb92260ac92e15e13c2cc941d6124000020380dc248bf24a9c8980e25ee1c858b68a977244c0c12b23ac3c996a784b820140a746baa143a939010b094c, 0x15e0000104906e7266701c0a300ac388502b769280fc158000e4cce26e1ca1540279070842800180adc39000004726672b78c30a83abc8b9f600565360a20000101c06e494249370f93380aa450a21d46203bb002169b460, 0x233165f9bc409a178000490380dce4cce182144768f185500a680f216258ac03f3a6c13579c640a20002483739207028c029a62b0bb0afc32b92c05083db1a62dd0c0bc2fc400510014189a0bf0000b0578af00175ae6adf, 0x1580000105106e125b225b6f657919a161f89c9b683e7222c62e3c73251868649ea1c0f4400000041449b93006e125b201cbe8ff1af3650bc2850b14c2322c41f1727231c9e39928c34324f50e07a1780000205360051536, 0x1582fc0000226e1441b8496c80704011914227c7e0862bc09457d95af747ea5c6492a3e68436850d640c4d97a18fbd6c0d217e0000104906e145b21372322847e01bb222b22cc67a964ccdf921b2c2ed670af0004688cc6f, 0xb10f945f8000044dc28837092d900e05e17e0a6c05362e516633af3158f114ba5b09b1e4af02e6aa2186029f3d4be88dc610f28ee4f4fc544178005062883000000226e1442483717f4da1d17278f1668d14c8c37292ddc9, 0x5705725976cb712e1ab70536029b0ffba8134e020405a8317d07917e300622948cb2614505d316cb02e800a6c3fd64e0b9312782e98b532cb24228a188000df44871c2206000005923a8e5eeb241e62e46a5293987fa03, 0x6c4248b591e180000289300920dc1a0fc6c84b8a60a107d16e4b8b18b9261448b3000008289372600dc24b640381788d13b56f8252d8fc069705b2ae4b2e2cc2e92e4665305083e0fa2c41ec3ca1c2fc2f000058cf85f800, 0x6f62cc2f000038178600c4b004dc28837092d912db5e15e27ecad7ba3e1c07cd08b2f4316c043a2e348005362e51a62cc6752e3100005e0a24dc980490380dc8d13b4b60d059d808d316e2720609b19093c34b764851b3d4, 0x5604851b4777a83488f8d20000b0690d2000491dc0d20000082f1370a20dc24b64038312c00b34b6d788c8af1f821acad7b2ce096a589d0e1255e1a1750d640c4cc17a2ca8188c0000dec598b30004dc0e05e180312c00d2, 0x6e4851b3d46c44784916b1e40002884906f6ec90a367a8d888f0922d63ac000510920de7312146cd8a008921c40001b8496c83009d8fc0a24dc8d25b0382cec045b05cbea34a06a6c0a4980340bd192e9927b0d0d23c5bb, 0xf375026c0c0bb1663392ca55121648c00004df0485d0ba0000105e0a24dc98037092d900e0c02344ed2d8fc0682cdb2dcf053602c8d36bdd1a62da0605c670690e21d6b28795219d13747185b166000160e31c600028849, 0x4b65793937b1f82cc2f1306c8070758c01018242edc1c324b919ae41180f83ec3c07a2fe8707d0002cc9b81c2e5600400800004dc248370a296caf0f25ce054a085e36246cf48eb6f63f0599306c8070a602eb00bea9b461, 0x5c8197d4eb0f2b253e8ad129059ff85d001398195bb69f8242e8ad61b3ace405d0001241b85126e96dbd8fc2bc2cc2f1306c80703ece61c448414bd46c44b8a60a11780f8400b18b9825496198d61f4000020a21241b937, 0x101705725971811669b51f1000000157b788a9426a4031a30000432ac84f15dc9d1000002e919182468248376f63a87e07d0000085985e26e1441b8496c80712db7b1f81f5a7a039ccb9c0a9413622588d9101607a42e880, 0xbc0000105d0a20dc24b640396003ad740e10183e595143166338fc0364cec891737f6580e0000041441b8496c80709b85e1661748d1190fad787e08604a200b958015f656bdd1fa972568421750d640c4bef0ba0008d137, 0x3d245d6d09c1000000104906e3f02ed9626245c3e800004d61af37b0bc0000105d0a20dc24b640394d8b94598cea5c3eb586f64ceb235e22e1783e38d02a0700000252e174248371f84ceb21170bd65856d2a0fa0001632e, 0x26245dc68922d60700001c0ba1441b8496c81792d8fc6f60700005d0a20dc24b64038476c3d9199c1f09805e13e1f4410807fb4ac0e0000041241bb640a21740e58799c1f02f0fc0fab9c9b11db234841289f2bc9d44b908, 0x26f4dacad80a3f52e321e75ed454370500403161c8200013b817a170400001001fa4d4880f80099c2e2c3cd39a06402e8000922390957877343005d08b88144001c2ba41240055a0380dc0000206e1242e81c0f80543eb58, 0x3ce056674d08044a68602009b19179d3640b6002f0200000b02f05e0017ed6eb9d73e4c42f0000381242e81504075d7040c04a0800001c99d00a68129a181242e81514f0389891f5c119ebe02040a08000002bf6074ae089, 0x10025e9b0b359a1f4004327ff4da34cfa15f1fa0b11e1660028315415e000014ce56eee6e7d1c02a305b25800c81730c63097a62025bed12e0019531c1ea200004327fe4c49e0a782675c3e8000597403e00000407024a45, 0x14104bce6a42a50114e9902415652559d608800504a0a8d9ca16f124d194d08052916d6f2b73ef6504b8005c67e04000000573e8e36426f422864320921f1e44ce02a915dc8a4a481115bae47dc1f47e2e0b635f0eb9e1, 0xea97803830b2afb8110891a704c0380000469580564044000164df00e000015cfa3952c264f7b8e019ac0060000947700620201ec8908a7f502a654ea876562cb00a470a01486209818ce69122b05ba319395c905c11006, 0x5f54dc4f8897fa4208b8a712601c00002a11432cc0c13824debf97591d1610b9252b001c110647834dc8411714e24c03800004304baa1724b238ac3643824debfc71a2cadd7d17810c13411000004d928450cb30ffe8a937, 0x182081dca19b894215b4ce56e1740ad362ce986c00640dc17a2e5523b64949088500cfc5320060001f403006000018e4cce0e401800002b9f471b213700c01ce0e1f02abeacb0fc22e4c403000004d909bd08a18f200382f, 0x772ad90cdc47fe01a0783b0c419003db15c02cceb806000304103b9433712192b699cadc0e04948a79ee7d9103e1740a84d098018ab03b0c801ed8ae016675c030000044c49b0a712c248580070000080e04948a79c26c64, 0x92000162cc0920017040c04a088000c1772ad80301c0ba01ec0064882080005cfb2207c60bb956d33ae5ab70381740ad3687516e34d3ac1c0ec310072076c5700b33ae01c0001c0ba05460cce092914f3dcfb2207c102b7, 0xba056670203cf4a5e455724a08844d7c3ae88e0704914e6108f8f633c3363ba925651ec5e2f80e4138100008371101f072000008104ce77279e94bc824a0702e82211288c60ab656e05636c5c81f645ff81f092791e003e, 0xc26334950500b2eb42f54bb935129d54687564daba880fa216d22749228c13e086001746ab81d3f4f21705b145b5f0a4b9911e591af885000a2117a5cb481f40034f0894a5ea3d03ce47826c30092000010c1772ad80301c, 0x262f42c88a708807c493f60e4a040441444760003807000008103b900c0702e81599c224ae57c3ae29c988f6092f204312534a17803d8004000001006182ee55b01c0ba6100a9d714e4c6be15c112082675cb56ef2039125, 0xaf8b80038000380180388eaf0ee68600ba117100300000c0702e81599c01e68402253430d2020b62b81a78f62b95f1ea3d023c47e18467b2a01c000256f63b9e80200000080301c0ba05460cce772ad8102e004adec0d8ee, 0x407003212aff55c879251135f2fd80b3ce2183b8975ec27800184c26238390970004a8280598baa304700024b710248c88de1193020113d6456c8860017057259546952d010490016029b4598ce9a0058000380190937b, 0x24a84abfe15bf6b804f00000426d6c5080380188792542427ad78860177ed7002a09a132e9c744c22180001c00c84abf90f3ce21a030860000080e0064255feab90f24a279700256f743f0a83301679d7b0861320f84f000, 0x2630848bb19a4c08e95c5333c8b20308917b2d861bfc3f50bd1682300000aab8256f606ec8a81a424c45981d3f4f2053a2d3ae7c201b9913e8b0798297a2bd8f391c07d2504c8c00000082f5fb8282f4598000040700310f, 0xb4ad7cd2dec11a34800002ba2d605c55718607443d9519d44c92dfb5bae59cd2361860000135817139a90dbbb2323ae7da508d1f2e49a5191635e18ce19c00053ae0b63486c88464d31746180000555dbd81bb22a0691521, 0x152361cc88f2c8d7c3980000408ee8b5817155c0e8d2bf6494ac10d91d73ed28469226946304107d25039a840e6000c950ca1d7264c4a50e6a2d4818f9e83557e37007b508398005a81cc39800004e59d21ce38823cb25cf, 0x1863606f95711ed7c6180091c1ea48a8420e71018b9914c5e97dcd194aa2d4818f9e8db86a8c30003606f88f2c8d7c398000477446187329348467591b2a11a4902300000811dd1aae1cde42e024b84ebe5fb05279e03494, 0x8bb656a15430da14e6380c0dc199299bc510036522a95212c6c6b02128e35f080d00139a90e05b221181880000555c608c08b125011dd10e6d6083831152711ad399624495408a621e436d2c915e030d4203e0f326011800, 0x18030e030d203b60014bc8a6c33c1d8c000000afdb5a61e0b4690000048081484c3e830c00002ba2d605c60506203540d5734a31816b5a03ab82d89d7292f86fc0c0000009ac0b891d73ed2846925246e49a518c10702c6b, 0x45a75cf8168806e644fa361e65a5afbd19542e8be499b000ed52295a6d18c42bec0620018488510a00091bcb10a00001557ba2301ac046170a04188856b43481687080c88c269f4062000015d16b02e01880d50355e35c5d, 0xe641c549fa38973ed2c91732694f39fc4601b660c980f2300000d80e7020479646be1cc000026b04954090f21b23ae7da508d24ae49a53515097283d16600001557062095bd81b21164540d2184245c5c0b303a7e9e40a7, 0xe7160fdc458873441807300000812a79588bd9ad01d2101b45389088b710fdd088cd430be0930e6000015570460c460025036422c8a81a42da80e9fa79029c39a2d3ae7c04fc030460000102306355c60dd1166d680ebc8, 0x80e00621e2185c09e01684abfd5724a095bd820066bd8392b63481cc620c000000aab823b7b781ad01d791376c02f63ce585622799b6b143983f07d2603cc97b481bac7464a2a8bc398000049e56235a03a79d7b025, 0x1861dc391840a0167098cd8c8a32e4c67b944b2308cf69e3de2441f1e895994086000964678a7b62762731bfa54b92ddd914feb285745746e33c0001b267644539bf3ae33c0001c4255fc39d362e43123786e8c3726e50c3, 0x8c8302e4dcaa89184388d6b96aa2a353ab270e947a881869f037c5c46169181db7172154420550002105f30a108002584b454e30c004af966a9c60000005422e181c00c84abfd5721e494430b813c02cf38c05c1744d2d7c, 0x21027c8c0cd010b604989ba18020000022100945c118b5ec644e0cd00000ad2a815892621d5366b4075e40be0f279c1483b8dec7a9ed3a17c001624984f31c62d9fb50b1163a8590b42f800275b881dc391842541402ce13, 0xaaea045f09f1137442940404b85415090b889d1ffacb3e6b9128c540dd192a104db922c859000004075e401b04a08edecdd18227c44c047ec4205380882245c4a0921273aa75821a18af4ff052a1137a19dc444014800002, 0x4b70bd16a2f9ba33c0002c54a829aaa03b980780eb5b640494678000202244f8c116457ce0a12b7ab124c279b4b4d89295830d08d2d82588a7ee2c4668e31bc840655721e53ab2217c000014ddb7ab126dac5a7c9e6d2810, 0x8cef1d4b853bcef40f5ba974c5fc72bf19d664acb3671b000060d7b62822552dc9a85010af9c1425252324f7a2b422860d319f6964882b76e44e5581d3f65307e42f45e33c002a58c93dceed7b629644c30826b633c0e9fb, 0x62822552dc9a85011095ca8c93dcc6b8b19e36067800b82b91aa8c1af6c5044aa5b9350a0215f38284a4a0d830cd6c0e9fb1f90bdef22d2fa5ee6d8d80017057235518257ce0a1254aa32e4dca8c93debdb14b4b24415bb4, 0x402a129d2b5164000010c10202c909075b6cd6077075000008608b22be705095bd0213744f8bec04da03a81da967edb242f45f63a8a8750000086095f424b124c279c04da0149fb50a1d6228790b316e3a8cf0ea00060d7b, 0x4ea2785f2e004adee878335ec1541f0730462c8198000042193a89e038019091e7136b628457faae43c92889af8bd82a8730462c81f50f07e2f8005bd9bb422e20759bcb166d8b256e6883cc9eb32140590008754da38d3c, 0xc43c92a12afe2c90b223ba21485900013c07003212afe154595d10a42c80009e066070032123ce21abfd5721e08c4b8731641e6688b200007003212afedeebe5566e215400002038019091e710c26d6c508aff55c87925, 0x7273ac0e9f41640003804d80d1c43cd958cd61c5c5bd0213756201957336e4c23b99781d5d4818ee0ed38ab18a22c800002066070032123cf5feab90f24a2c83b8be5ec25c2a8970000710957f13f746878be0000084f01c, 0xb8925e660aa3b4215fd91e032000165bd170ee6bf91a4240404fde080d23a25587164bae123d707a074aab9d19e000164068e21e6de8b87735fc8d21202027ef04588cc1c24744ab0f374268b29bd265522958b932c1dabd, 0xb7a042238635889e4a597c0da24e22d0c441422e20850000b2de8b87735fc8d21202027ef0070b2b01a2c46691d12ac3cdd19ea22238635889e40cab95d70926da3b9960b43686509e0755d445930e763bb024401e4ee271, 0xafe84a3791a03312aab03f04a4208c0da26cd0c4e28173e2680e84d0540640002c0e1656034588cc2e1dcd7f2340410955791d12ac8dbd13f7800c8252004220a01d73e216388b20f252cbe06d1252626d4e85700640002c]
private def sub_c_0_8 : List Nat := [0x26229c428000040940ed9521029c4d1be139430669176ca250494e6a54216338cc3442140000203a29e8709307445cb49e70322700000203a29e8ad08075430f389322e5a40c89a0000b2470b802014e0307099d19a2c595, 0x14e020004060e007003212afe1541181912027c44dd1808420040a70aa0000108e0380190957f0aa08edecddb2b712ab90f24ad6842a0107d174483ec9bd18d62a849b624000002aac076ab81807f6444299ea57010411d7, 0xaff55c92831b933dc14dca850f305a8310010eac381c171422e189b4255feabdee3449028d0c28c0cac18819062002e0ae4a9774e3a23406600001508038018879254255fcf383312f0182aa1644608c4f889ba301084008, 0x3454e44d031000a96b2240b8365d7209a000008038310100700310fa102e0435870660ea87063b2a0ed0957f5c17445f8900df27e18c637d825c0002c2aa240000020100700310fa102e04358706618c26d9507626d6c212, 0xb011917b03110c0002803d8360c40000200e07003212aff55c8789b10c0201d83113d60014d36b4d7b885ab7344088102401200200001c00c43c0403b10d42003a12aff55c928b8b0e0ceca84d0c70e8188970540a6f731e, 0xaae43c928be5ec0c44b9e78c306c3903e0ee08c39c719ba1d6f14de76eb166d872000008030be0114328700703884abfd5721e4944803a3cebd818dcab9384c2786d1321cdeb89700152e3209dacb84ea189000000a9b595, 0xa194380381c4255feab90f24a79d7b4610631903912a09e16709dc911d5103a8730ee302a328fb2630d17a883c21bed22e48b9262cba845b16f45c9b62c83cdcc8310010e86253ab961d40000203801abf80701143287212, 0x38018879254255fc1d54b2f169ad7d87b0159d6c1be82965c7c8310000228650e00e07003212aff55c8792513c2f8430315c00881287205242c1100013c0228650e038018878310760eac00290020c40000212e0185f008, 0x1079c17823031644879250bcb66fdce64c1013028180000080381c00c84abfd5721e4940450ca1c0885c0313ce1c203053047376de81945f726e50c507f0bc129fb79817afda609cd0130280800000811008a1966287007, 0x80e00621e495095fb054b80110000040705c00800e0190957faae43c929e705e14c11819b937280c09f18abda8a8550300000e00642479ebf8070100bc118190e02e08792507e060290850300000101c00c84abf807, 0xbdd456fd00b0000080401c00c43c92a12170062e783bb2208e8ad088640ea8654b8c81c2cc5a68fe3b2c05870bc08979b08a429864acdd8d6ae9778180000700310f0300ec5c00837d6bc19d9509a18c1100b0537eaf7023, 0xaac234038000040700310fafe84892d5700e0200c09e01679c1802f0441cd7b5368754586245b9a37245bd3c0dd4eae554eb5366e31a8b00c0000401c00c8488781813c02cf382f00f5fee88520440001d80bb000a69b5a6, 0x44f3464d16a1a0600019f1b4821ae8220014d8261280020040053607618a8b4718df0615b928ba80600000207c0b816d3933d18c3100b0000080301db4a562fdb96829744d280705d662860bfa1002000002aaed697b37b, 0xbc2342e580b0000080301db4a562fdc3aa6c072abe1572d7460a008016c3c0c6210ee0041d862831234942e702a3241100100000620801000008035a52b00770adfba6d0eaabb96ba30500400b61f6440e0c1030004fa2e7, 0x80581c0035fe670441820180eda52b17ee1d536c4e08ddc90656ead9ffc5b0ea1bc2cc130160022c818a3519011800aff338220d039806000002038006bfcce0883040301db4a562fdd36192134155f261f7881d862, 0x9bacf15d00b00000a014d003933894d0c348018288012b55d00ec6c8b359f1380b3500630ab660300000146499d34201129a1826d6c4595e746e3c0db0d4a798080b000008035a52b00740e001aff338608440175d215801, 0x381440080603b3380ad749a100894d0ca10568d25c1bf6b740c595af71919c050016f9cc9be9046c4d9e11f0160002b85686808c004ce9a100894d0ca11705eed740a352e3248f0a002ebda6192a106c8064825548e7066, 0x1a5090321bdacca1ac89d45c806130d90aa56914c97b7e0fb6842644a515e6f236a4206000002b2b1900e0510020180ed4b91e5630ad57ba37edcb22c1a5090321bdacd050fedf27ce7d233262b771094cac99d606000002, 0xc0740e05113e8d80391624a0880000203802ebf8510020180ed95af6752a5c8f92ab90ac597bf78556c396828060112e75ba8d9fd39a23c3da5543411006000002b2b1900e0510020180ed4b91e5630ad57ba37edcb22c, 0xc0741100769e4c4ac41f34a118468c80e64c817a1458c0880000200c0740e0510637ef0ab960660009295821a06c1880000407028801031166b3c670175fc0301d23e9f93f92c9d50845d82335008aab0ae6d456011800, 0xb26a24c5a8431c674db2d8172149f800b00018eca8c70f0148003606e083c1fc4807e00285a2407e0000101c0175fc198230a20040301d46cfe8112ddb3056a860220000080e00bafe08c2883346cfe84909f0020622cd67, 0x9cd1f63e2c9b1aa5d5b45782c8dcfb2e40300000e0510020180e80baff55c0c4598cf59c1183313e08a7352ab76a6164d1b8c86a0df807b2256a470460372440d50cb92320f58b31ab72aa203e11a0243985aa8c3024c03f, 0x34b654d41d6a1c0f81e88d5bd72aa107356f675d781803539a3ea7d0300000100603a8da89b4f23f09a3b82f082865595c48f64e05e01a00000823492b2a27ee781b34a0702881846cfea2b8920cea5d8101800011a49595, 0x7c3856fd89faae02c008076cc19031b0fc438121a5fd1106856c0220000080e4e65ce0553e91eb768206d52a9d6d76740fb1602216c1be1363a68601a0000081989f0160702880100c494ac15a91d73c2301b925246865c9, 0x121884ab6220920e800002160df1a783f0000080e05146cb75fd0230000080301d0660620a01c0a20040d2365ba80dcd11e1ecd70111f9350b921a597110b60110000040180e8330310500d20346c07028add7343d9ae11e, 0x37b19290a389bb45456ceb532af64b81800007028d5700c076f608700e18c248000040880e0517f40180e83303105011ae74108ee735bbc2b7ec4fd5701625049d2a9d7432741c83ee2028441f852b9403b665bd7101d83a, 0xa521115b8a4864ffc2880100cdeebe30f05c0b64b9d07485381141523929f0f464950a2019800a0c53c110000040702880100c076ab83313e0630ac1404408e732e702b6ed040da6ba3ec1f83a09234816a23b9e19031d91, 0x315fe6700b7734a48aab76ae0cc035245c875022106a114546081d92e7414403a07a140bbe1a2b8186ff0490568b41d000824dbdcb91c092002ceca8946a3c6192a3c5049d211c0740000c01caff33805906a2a28d6c3b9, 0xb3b1724c1e151304c950c0488a3c2aca10aea9d080e60bc5c44fc1436c1c01d0002b123aa587a351244382de2ae3d5d2070000b84ad870000c261b05e0013066a4d798aa9c2b800508536473a439c1540000203814400863, 0x8277ec2a800038144008630315fe6700b7734a4222b720d4200303a04a06c771586485ddf759dac80e8000020381440080b0315fe672b76ae18c19906a2a28d6c3b9a48b92948441490c9ff8c100c0748a9114320e83706f, 0x148112925295c875019d4b8c923cab61a2b01923054abf75e4008000040cc0e05100201805818aff339dcd245c87529484456e41852432a10ffc0e8630741548ad7909e224ae0617dc784198000040740e05104a06c9d158, 0xba718264a965cf3963b8da26c1fd4f30208e32c058000020180e5afb0eb62cbae40174d8ea00b0000080354b91e562c8c640380042ed7f17007428c675e736a6480b0000080301d0381440080b0315fc834ce02aee5ffc32, 0x91d36ac881900139add80bb2a0700085dafe2e0030519cabbe7447c0ff1aec8d219bb6f55ecde50a7440cb222a452a19399b1c060000020381440085daff55c5c00603b52e3209d91e56005c70a8b1a23a54310f74415261, 0x7a0c40000203002c0e051002176bfd5700c07647158992134151f4ba3018cf0d203200005d950380042ed7f17014673018a5406419d9108c06c0be05ba23380c0009cd484415bda56ae54ac990660000c00bb2a070008b8, 0x2630502642117a3198cc04230020000020300180edc90625616edfb016070288010bb5feabdd172cd691b2037343d9e704c01001cd40070000080581c002176bf8b800c07428dcfb4a1180d9a8083744d2ae50a601ee5031, 0xaae2e2e8b9600ed691b2037344787b3e16b90189330f37c0f68a8070000080c01c002176bf80603a146e48312b17ed6e8084c00a9cb00746c47dcd0080000080301db920c4ac5fb0300700085dafe2e028c6b4fe01dbd82a, 0x272b90a381d010002ad17100e002ad00100c0000101c0a20180e8010bb5fc0c019b920c4ac5fb00edec151318281313042117a3198cc04230004000020337240080bb2a02233d87b940600301d0625616edfb0381442ed7f, 0x23446627c598ce11949260402a32c8be88e571152860130ffe19522666aec7ec9c28ea9005800a9765400848b924dc0e01b1dd0e0105918b319c5c11989ea314926054afa239060a443f4065af320b60df2d693965dff8e4, 0x400000100b0520740454bb2a0042401c0a372092dbc03013c2805911d4ad46019c0cfa441591426d440c0000041649604e8cf1dd812b21791ec0c80000488c97089030000011a525c22406000052076a5d95b920040e051, 0x2fa0a8000c103002c1481d0021209b81c0a2080f65992e20f8a6233939250fda5a7db078bd17d9bb36dcdca558aab2520200003040c2600160a6a5d950021209b81c60a1404749475a7ee0f3d32f45f66db9b2f6381725c1, 0x3a0a40602001752eca8010917249b81c0a35f2cc84f0a0164475caa88a300cd46b260c52e01881c054eb8310000200e829018080058010904debe59911cad82795c1120702882a3f76f4e23f914c5e8db031000f7a0f39b, 0xa2b17c9bc92b2b2383d4910a1671444972981be4c284942a9e530e60660e917902b485c52e1b643611c238005c26bc23800beefccdb3ad2fb6901d00024a62efb9b60660000581d0021200e0517e606092815c0c06000008, 0x13e3f081014000e19a690708e000015c90100741480c0a17289508e0b20c40580109152c0e0517baadc3acf36996440a01608e050000468ba381ffc5fb9e06c9713708e7b20983e08e002e781b25c11a2e8e0106ffebc81e, 0xa961d5445a492e1be4c45c4605f5421217a76f5ea21c08e0000a00803a0a40612a0a00802788e180adae4dcaa560c6a5d950024dc0e05156f18555c7266630ee094c0df261425bd9424f8ffaa794d3e0735271ab48ac8847, 0x8caa242949703000232595b891671144405a0b8028170000200e82901808005d4bb2a004245c926e0702884f0a01644752bb95511462b603351ac981875a0503a84751020ad2497b221be48817930299422300743f00a000, 0x21209b81c0a20741480b018080188143d96660603e2988cd300188ba23209bff2dafb286005a1c0f40580056c05c0c00007d17209c987fe5b4df5c4a194381ec6493d6540bbec0300ba22219c451bee4a84a852500b800, 0x931170a62848280aade833388299fc82a00119461a8f0620000091901003024137038144f659907d5f0a62338189800c45d11904dff96d7d943002d0e07a0a40054bb2a1209b84d9ee0522c91a0400020c3cd24a05000008, 0x24a0a40000801952c1484f11c4a8280c00b2a301886f298ad8009190161209b82a20908cae033054000009370381464c45c460a1201c1eb7a710198000040200602911cad89505009e0048c80b0904dc0e0512e227c1f009, 0xa40400c0160042413709e1402c88e2540a892b641f80e81f1042bc0a8000090b52622e3b70740000112a0a013c0e051bf70101f4140125301500001003005801091726a59372320a427850b95512a35930549720c3cd, 0x91d7243d5cf2e227df60c529750ace85500124acac8eb9206ed283613e5c4c12b60a46a17283da85675f601e1c0d61b6d810a4002d2c9103773e4703607cb809bd81b320b4a6494938a10dd4a50a4001b200126e410af047, 0x26e070295991fd13e2ca8c0a4002e4dcaa560200600109002c2383e0540a6a5d9526e07028d7c2992364e00900a2095ba8cb22322278520a40001b03e91d696495c9b2a14a09bff2dafb2864597874389143c0aa1480002c, 0x7c14919d421fc1b81e972a1d4542ad0c08e000010080180042400b08e0f87e0291824dc0e52b0a41b81ed0ea2b4305f85591b399738822823690459107e11a3e90a0a4000014146ee6482a8006c80a8148c1a9765400848, 0xb957101ed0e17f11d6221a9b605c0005119005e738e06677040b800002122a581c08c982c8be7bbb2202a80000402efdd4bb2a00424137038146ccc1489f011492600db0fc290000540a46080801802c00848b92d907e047, 0x4600000937038146021ec60a0a8000010160800bd4bb2a1200e11a23313c23260b225624402900000805808a9765400848b924dc0e0510180a41504724b7ec2914c4672724a4042e227c2ac4f028969f6c122c805d5be09, 0x6708c2380000402efdd4bb2b19c009370900a40a2600400a8b889f82808d7b02d05d6441f4949385ca48a84931294dd0230000080093709002c148144c00800e0512e227e0a2f605b4ac412ddbfa8d8118f67c29fc2b317, 0x14c23dfc84700000aa5d950024dc2400b052051300c804007028dfb04611cb889f828bd81682e0300f82812a01208c00002a976540093709002c148144c032011ab6bf716410008038144f626c4d6c15d69eb1800c43782e, 0xaa0000080b04005c1195824b52eca9370900a40a2601911640e05156c11cf64234ee9b135b0505c300188520000080080b04005ea5958b4a6a172c9126e120148140100702897113e6941f18407b2614218bb7b2a0db25c, 0x7c0f6e554276f3ce528d551663db803a0000080093709002c148144c00800b808a97656e481c8b2320119252b1694d42e50a4154b889f08e6947003e07afb2a103a046000009370381442ac23af815400046b9efda02305, 0x6211c000020460049b8480160a40a26004005c0454b03814492958b4b2440b1a83ac6956f03a28c11cc21ec8461644726c4d60b860031074000010010160800bd4b2b1694d42e501008c0b1a592249414dc90383042a971, 0x2898010008a976540e0513d8c142385211c4a8282b6180eb4188330de0c40000234a7ac5b0520000080080b0404dc240290289800e0513d8c169583abf602211847b2220901c267b05f823800a96e413ba6c4d6238170c0, 0x9bab94e78050000080583abf608c009370900a40a26004005c045c9a96070288312e227e0a2f605a0b81f0090311740283da1cb968a9a817e014005ca00aaddf63eea100140012a0a00240480000402c1d5fb0024dc24029, 0x2122a5d0e5cb4545f8a520c18cd408c9a005c0054bb2a18e7b86201602c002268b2adc05800004004245c9a964dc0e0510160800b8290289801183abf60141517113f0517b02d05c0fa4a49c0129695bbed825728b203d, 0x5c8bde0661a0470492d4a194ea9d3dca6046000e202373729d2d023000b8cf90230000b1d90200012a00c2c4030000950509580600000126e5c40e005afe174243d099c0b80bdadc54addf70170000081709f038016bf808, 0x9255e44182382726028284b956f650cf35164f953cb294c910732322e26d87996469ae9c14823001546810950520000dae0c1220dffd7908d1749b81ea2a1524707a92324ae786f07d25c10288512f8c92cddb3892e94850, 0x56cf7460515c132622e5241461d5aba89030a11722d89e6a3c2b9e169839ac89b603c628d301dc360240001b5c04dc0f05405611ae7c5f8ba08c200e0162bdc509256c8078000468bb17c0dae0c12ffe8a82b91d7243d491, 0xbb52eca8010904dd49182309341dcab7a49869abd9c5c8a224b86f05c7864c31a5086d9ef0a62e00780057fa96144e657402e0000101c00b5fc2e8151833380400109152c2897113e02cd283e02e13c2c88e254140048a5, 0xa10fa80f00000407002d7f99c05d5b85d010004241370166940f0758b6164173d00160000100800a072bfcce016694009370ba05c830a43081215bd082ef52ecacf3b3ad300f591920078000020100140e57f99c02cd2809, 0x30c07c139976d208c0001c00a05c83508aff339dcd2956e0242e808002122a580b1120acc359104618e79b246985dc0580002e41a8450c148ffebfcce7734a55b85d0a21d62d81e1a613209b240b208c0057f99c110832b7, 0x3a16702499925e93b172034110a41000000552c3185164c0a64ba88b380a97cb291ba0a8001990dca383306a0d81a27102a0001bc33c137e20a414800a97654470190520000101c00b5fc0a80b3265700b8090100aecb591, 0xc4a48d2b260520140000204607002d7f02a02cc995c99c05c83515146b61dcd245c85b0525087ff4a55b8090ba3040454bb2a004241370a218e79b5734a61295d27a456442349126465c151256c80800e92a8261be4ba88, 0x1e20149b9848891802719a7e200400008414070000025ee05c0000701202c0000806c0240000591c0200000200207028d4b09165404005aff3380a85d01205c833b956f4a5ffd0814802cae193046082d28758b71a4c360e, 0x731030e903100012941c5506200002c6005400002d1c00a002ad15c0520000400f01e00028d8756e1b83381c00c01c0093704008c2c84e334fc400800ab47b01180020c29010000ab4004008000dd192ca86705c1bc0091a, 0x6d280618c08c8a3c2200056e05d930018b60c42792a0a00cc1b4a01863023228f07400002c5806c000043790660015b96770716e4b85101761dbfd7f20c08007bb9a2affc14d7905586a322889e728d2228f0632c09025f, 0xa42fe9c680100015e23ca60f6c6a908d97e0384425a70ac00262c5d5141540000626e0dc2882388808027000004be026000ab43b824800ab56442400001761d5b8446fe0c4200371060701982f2c011c0045b09e4a828033, 0x6e0182893703008c188200de0ba22001000164280758c818c0c00001761d5b83a08e1b83782e8c8072ca84806e124148510021302704f0b24a81b0753341de864988b9438498185136182a8c0550a3c38856588a2ade819, 0xa8000270270a809c000026d21500055a04e09c0055ab2c1380055a32e11c0055a02a0540000500485c1d000b9e06c0b019062000011a50320000101602c002c3ab701600478806038150370506fe0040000bb0eadc00dcf, 0xc40000100595419c000061e24dec38630c96002b4418d498564c7b0c400003137a6c1d42d05e0c007430000ab57fc30000ab4d902f00000b6982d00000c3c55b9678b618c325800ac15c00002ab40170e85600000aad223, 0x7e354932060000004188061e20dc2882900e122c3ab77ed5fc83020074055dc81fa2affe8452408f04c138540ae180318648c876df88621baabc34054000008029510d0002c00061e218c3205626f61e20a610c51ec338bc, 0xa00b0686c000016f7062000305dcab60020c42b85400c3c49bd8756e18c325808c815a2e4413b643130bf1aa49902b800182ee55b00106215c0a85400c3c49b837b0eadc83524a2b420300630c9602320568b9104eda61, 0xe02d42a0008b80dc2886c0e0854388360e0002ad1fd0e2000013770e00000106c0d80001633f0d800002ddb0c0000030f1a6c1881d85e89c0742686c0bc0000083100c3c6c3ab70c015e9b06207617a2701d09a1b02b800, 0x620182482926e3c42a01925c075ec03509c19c260320020001bae702a3682383506a0000280206a0d4000540020c4030f126e0a40384906f61d5b857afe17831864b011900a3d8280182b3261aa49914cbf1137420862d8, 0x1e24dc24bcd7b01ca1187806a1e8278590a15ee32496862eb517b1f0f60000c84e0ce1301907a0001341d8738e6986c1078000016e98730000dc2a2e702a368238570e01c8000026ba1c00055a41015c0055a40615000001, 0xf6074458500180ec3c5807d34d82f05ac1343a860800fe209310b40ce1ec0000217e2080019a21918c40000ab40300600009e4a8280368c927d5b0c0baa1fc61a8f0a000002c620fe0000382906e1440311a00333abfbf6, 0x10953ea802db9e1198281302406e674398364dd07a1423a434eca306a71492e08400002009012000020098130001fc5b884000020088110001fee48830001fea58800012383f8000033381b80609201c14851afe3c48d3f6, 0xa3c1ec0051ca3a05c0000199c1eee7da508c2000e0830660c43754360a0b43680b4a6a224b884afe5d48e81726e4683cc440020000b03302206c4211a01a474288840000c41986db4b2440e06e10020ea1a53511291484a5, 0x10d1dc4429e54066194c7b0d2a5670530a6419a9a08da6a3847388e11c002855096e623800002176234002d30d21a40007fa5c2200007fa58218000088bc21400008a40210000088be1ec00008020040000170f605c00008, 0x2b5fc11ae728236a735bb0b2142bd99456f3a2728183681f84ad0c12e6f8740180000098109700000a84432a182bc748b012a002ad1931200000b801b9e118400100240440e0330f621018b51b2b488d31b010b49ccd994, 0x116001ae951a8e22c0008e0022400c07e06e056bf8065ce5046d11a0a20a40381db0022e9b05e0b40ec4be09a1c262860f82db03c2f0000042ac4c00000a42c4b8000521249703503a1f80008e06e1440313700e46800890, 0x52240289371e246a732e702b48410dbb08e368a0d7f9bb6f46a93d0d008c0c07e0bcf343808b09a15c4baf58c832611c2f07265535a640c81e1cc2d856e180e50b5acce194c8b98aef4cbc80100142d0f8970000080288b, 0xd41a48da883c129147a904013b6784465001780000226a178002d12ba11c000310660b40b00f0364941c851afe2ce119370720001883305a0588e82126e0e4000026ea0840004900e0a4c30180000044704806e01824807, 0xe024ba00bb9e0700cd152e62816c0070000220480b00000492818b9f6942301b10004c0781c1060ce4887b06365582d4332402c42d0ca1c0e40e83408eb902f11d0f80040001d0da0b4371372345060dc3b12c178d8a53, 0xd2000043140d00000c0460f6202ca88500319d4c47b5400cd4e99403946cccda592264a8600f03773c92834392228239e0032cd8354e00cac5da791e0bc4ddf2bd489e1a02f000004634340000721f02f000004d601c800, 0x33266d7120cb4b244c950ca1c00633994a36321525cf60a03c0d9250bc0743e10dafe5d48a06911689ec34447ca7a1a785e000009e388b000074405950d003c0901bb4a4dc9ec23afe3bc108690ec919cc1d30f800001113, 0x2148a93886110062e799465146c6408a08e7800c8659c14c29906aa681799b5351ba074120211160bc10800004c042f00003173ed281b10007248d9532421686199a1cb602f0091400640c0000301183d833038202ca885, 0x2204003b1a04822c4c82f01cb38238e11a8d845482f000009ad8470004dce08ca72c0bc005cf08c0cd8280f854038afbf601c00028d7f170fd81200002e1183d880b2a21400c675311ed5003353a070cc99b5c483009084, 0x380cc3d884b2b48982aa410b19c6452733266d4c19410cb89940884180858d02401c0bc4586a5ca264709a81a84ba9806501c000013670d40002307b0660704059510a664cdae2418062e78018cea60ca328190a918280f, 0xa187e4df16d334084b9024666074d42c78c90d28d8210000189b8370a2122ba077afe08d3592c8c8f50df9a869f1691430d82c114120000055d81080000b1bc0b80000a2b00800002e01c0c001b9f694230800200480880f, 0x204dc1b851030ccee0c3228d342c0bd464c0ca730678b4e35fd0320000062cc67328018080370a20601a8247f4e343384c05e0c81a800004d7017800004b74120000031663399401c05c0301026e0dc2880703143972d15, 0x52018038180020422cc6732808579d678c85c82699a69d431fb50eb5a0840000101c05e33c5900c0409b8370a20a403821b5a08c9603503a0d01900c0ef5d42846108813010800ab44fc2600006a07400c598ce6500b806, 0xb00a1acac6403100ab358179a986c8552b489914cdb98af37527867001654030372322e01903606a1303284c0014d94351498aa5543c6b0ca0005c5afa285155209b8b94309484c00001633035000016380320000381b851, 0xe4000070210035ee4ad360c8132c059500c4dc1b85105201c0c5ad046164339bd671704ea508864aec3550c9a1172350deb0258d6c3d8b2e1c87c8670000b1f006a0000381b8510036b40380626e086bdc95a6c19026023, 0xc4dc1b8510520603258009819d72d154e87e43957f8542940ad7479a240123384c2f62a946b0cc3e99e06600019d729f9a2a03810801af72569b0640996014359500c4dc1b85105201c0c0230b2ce2ba1bd1e16e6c74de, 0x434dacad7b8c92554302f0b21b8b3ca451a90436836232061fb00100019810d3601c0189b837030006bfc2ab5af76ba515b8747d14bcd4c20600006601c0603f0190182402701d0f40bc17800002086bdc95b2b1929b00e, 0xab45641080003601803c59b2b2541b9191700c81b0354781955219093a0600000103601803c59b2b1929b49550c4ddbd8250dc59e5228d4820f836d6f06c46407000ab44ec0380000206c248010000040380e06e01814851, 0x3a568e8bcd82497410800ab55f00d80000a8600c00000b36807000002095bd81b06e0189b80701d5ec080217a133a68402252692860070000040d80600e4ddbd82501c06010bd0adf33a68402052a4c07000ab427c14800, 0xcd3f250ac0440ae5ef4e357536cc41a60ce1b41380e0000140119e0da002aa1ab0ce00002c870cc00002c80092002d81a805e002e08370a20b8129726666a01280000a7001280000201abd81026e0dc28bd00360b8b95b0, 0x1b41782683b02898c0e8250003224ca8a04a0029cb5504200000c61af605e338060204dc1b8510904a55b146a18320074322da692e0dc3b88b780c4996560853584f8c809417972c1ea5c37a8a0931e652cab53ead159aa6, 0x200dc2882f018178358490001341dbf305e0000080753f46a320069a1606bdc720204dc1bdc3b880601082565609c0604d07698c128000020189b81d2b0f58138000cc01a6858106f5fe390170204dc3786b93009557cfe, 0x90074ac0490469ac9646437e09033bfa2fc1ac0055abfa19c00002ab401612049000018074d0b020debfd7b8e518633c3a2e54694bc648f2a7d59825a114306e04903a09c2f06704a002ac20b0ce000013800bc00003806, 0x15691b02500001c00d7b8ce0180813706e1442446101d1ca6857fb02096b386b666032e0bffa11430219bf0e44b1e80230360fa0980e0000189b8370a21ca2d1687a81c80033282cfe8228720000040357b0204dc1b851, 0xe0040300e99d6041bd7fb755ee3381026e1442197252f1e54fd6d05e030390507a010c0055a2981c80000700201a6758106f5fedd57b02f19c081370a2122b39bf018141e80230a80941f41f4fc9fdc2ccb07aada4f043, 0x37e5f9c6bd47e2d3e2d5082da236e0845b610583b84300001ebd8178ce0180813706e144074ceb755fec084303a560138140f41341186b4d61f02843a2e527c0c82156d4224f50c1a603800005ad21f000005ab44a03d000, 0x204dc1b8518ce05c074021895fec0d670d603021bd00461f83902907c211f7192a111c83614601c00001005ab48b042000ab48cc3f00000f5ee3383701d00abf806b02312b386b01805c081370a21213592c0891914bba6, 0xaf60409b8370a2120060174d64b0278448c80d94bba637e5f9c6bd47e2d3e2d5082da236e20fa08b3320b2b607c00003801018018070f1af60409b8370a36141187e0e42101b43c56c05c0b800ab42300b80000201c0357b, 0x5c810d1f8450d610c0002c7761ac00005c1010c0000700203a9e53a87401abd81026e0f8325800c7190399564d6a58a0432b0b0d23c5bb052ac02186c0cc1143a03e0000170984500156a4684300001c0753ca750e8030f1, 0x6c9ae320509e601878d7b0200dc28829108114c63f375a1ac3649894aad9533b96e035435800324a24c5bf00d800003c5c0d85183580000e0040300eaf71dca1d3ca750e8080640c719039956280a7a190299177043623e, 0x9bcb10440000b35a64751cb230ea32804a7575437dcb93119d1812c52f0be4248043ab26240040000b2460860016001d8040fc002ad0fc0e8000008370da631b03e21ac1b0000070020f82180c01d4f29d43a02e1103784f, 0xb83711725970d6410ff06c0e80111ac5c0eead83f004000009a587e0000140200400123a8e08913e1f897004b323190146f4ea0100007e91d5a5828868bb1623227356c0106028f1861be4c45c110010002894610bcfd5bd, 0xf8140278448c93cc1b0720dea7c0243228d1724c2890aa3015928f9e2a9c6c86b0dadc0c600400001c0080626e0a43a1041101ac0000100e0f82180c01d4f29d43a02e1103787209e0d935c640a13cc030f1af60409b9be, 0x8520f80055343c0f80055a47605c0000100c03878d7b26e0115be09b82b92cb817ba818e1d51a0429000200000e004070060098255b937018142c28170430e80b80000e0040300e1e35ec1bd3ca750e81f4770860300ba6b]
private def sub_c_0_9 : List Nat := [0x7c1c9f70440080000080700c4debd81001c0dc0202020d826bfcce0ea3c5dce1a8c818c061846af45525ae409007c0abd00881bcf0c5c9300f8148746348b5ef17007c0000380100c4dc36845316619ef02502e870fd03e, 0x9b03cc218001dc5c5bfd7f6b6cf49b843000014018030000040300e1e201013958af60409b8370a20b816844108fb811d0820c0b800002ab57ec1f00000e0040300e1e35ec080370095fc834ce77342304875c351903180c, 0x921e83205c0e6158018430060000155a08610c0002c08610c004644d6a969fdfbc0410e0909f6ff5fdad937b34472dbcd8a42526cb3400860023226bc057ee092a5086fb843be76b541c16a5d20141188187c46472dbb2c, 0xa750e803137af60400201d1e2561e683e92e740018434d61f232063350a20294dd958ea18d25d20ef4c0180000325c0180601c3c6bd81026e0dc28bee0474208304300003a9e53a874010e800626f5ec0801d1e2561e6848, 0x87400d528061e209daa82e8c818c0cd08a1834c11137af6041e687a8654543e052086971f80f56356f6238423a208800007620e5c2104200001e6ecac634975f804300001e321a8864741443a89560881100000e0b80753c, 0x20c06010b555c90eacba7a0f408d35c96510972569c6b736380180000e0189bd7b0200100e80e1e2561e683e04e0dc28d3ca750e81700354ad56323ffa1018c3d50c03234c110238260800180000e0100e95807c03a9e53a, 0x99d4570482124b618115617bcca814021001568110220000b31c02200000830821000009800180015684480e0000040182a8b20189b85905b614020000020189b8370a35ec0800e1e20100e95804e0f9e680356f826e0dc4, 0x66e0b8170005c65981700000b8281400000f654020060071647881006e1440701b03009c3184d0420bdf98620b58241150e10403800005044088005f18f2ac6b6822000004030038b23c4138040300409b837afe4181001e, 0x5b7124b04d4b803182b2438c0743cdb984f6f6c723588e0a01400000200ecac5956e01b04dc40543c49bdc15c965d2020c93e0b41b90692c04028814a9207598d8005e16c2d43a0440a28753b0f34329e82ec580b80032a, 0xac361851a4b818ca96c2e40f816cb64a355017cc73071023641700000201801d958b23c41513756f824df5c15c965d2002d05c35c140290500000380106e14401d958b201b049060204dc11986054adc78dc15c965d20071, 0x514a46530450000189b97e30206a240440015680d01a00000a158430000163884200000ecac5900c0401b86309a1880f03b89c07800001051654020060071647881006e1440c06309a1881dc4eafe4181001e99cee68a958, 0xe2f60083cd06e14424cdd0fa9721331f2fc93e735bb09e0000e80626e0dc289ceb7300c2480000201c0200c03a01801c591e24dc150270e2f61920290200dc288628b6108218770461f18284484c8d68450c1a727a4c5a9, 0x204dc1b8510c61340a01d8180bdf98620b58241150e37c2085a82200001c00d9500801801c591e20a01702930c0780632403a114278500860a00000200ac8c2800000f6540218603c030d42e503a01801c591e24dc15027, 0x20d456bfcceb0c010030f1018c90ac02200001c0080e051654020060071647882a0204dc1b8510440600602903a56013849046051920719ba2d5ec25c37cc7e8ae0945e13e130420881dc0c00000e038140060076562c8f1, 0x9a1008d2129a18060000070060189b8370a3654084590543c407018afe41a67015a2b82525ae404418c2685a03d1a4ac1868181d0908250421c5ea2620500b8fa80e0000160082e0000163f02800001c0081806e00ecac59, 0x42000028a203e0001b848afe0540f82502e07a9b58004272c8711b02e000161090420001bd7f99c03a320038b2181dcab70c91a49381e8f11dd5801e0000b00f01e001492eb2e4a087e4fa9537440780000606e3c6c0cce, 0x3e46410c59ba81815b8648d249e1a478b76ac0908258ee199ff1f5285168492e47a965c8f2d804436c0b8000042c01100024a0dc2881700c07c8cbf301d1909bd3640a986c0064a1954a8723884cff9a7c5a126b9c0a9a0, 0x8b91aab3261535549f8a6402e0000380124a05c1098601d1900180626e0dc2881f846466c03d0a6d164155d456f1a62d9273b478e1a5bb0780953134f7a807c0002c7440940055a2bc0840012501d1900180626e0dc28817, 0x6f5fc0ad800ce175e686499c0e80746420c0815b843a111a8bb81f65417025bf003e000d301f97c07c002e135407c0000101d1900313706e1449281704207ebf81e99c0542ed3640a485e8064a1943ad6906040addffc0f, 0x980520fa61b21549323ed824595721b545d6900a000ab41601000000201c0b80626e0debf81e0740542ed36b001901f3cd0ce091308f603f6b5eecd0a1c51a8616d040086c181e0000b1d18210000b1cf02000000403137, 0x60d3755408f174cdd9d4d62d8aa802bda00a00002c2c00a000008370a20189b82305203a32536acc1b9f6c1234c085431c59b7078be82800001ed24deb1c0e048c325e03d4108000034d8074640060189b8370a32554306a, 0x2d446c1f81a9cd6ec0f00e8c846aee87856f5994cce59d715c4a0ad5b54207bbf102800000817a6d6001f00626ef583201e01d190018370a2080338542fc0508d5dd83e1e130ab7aa55993206e0460a442028b2012d04ca2, 0xa1c08d1e8140000b00a0140000980a014000129de0140000780180626e0dc245360c8016732e702b486dd9411b53740a49550c1315d5a79bd3a272895b88868028000020140a8065ce5069b58002e4ddeb05706e36838183, 0x8c800c0303703c01408459055750302b70c80ee34c5b24e10a1a478b76ac1509218ee198a1014a113ea8659804a2480a8221b60140000202a0540002c02a054001246880540000e8c80189b8370a26f8958141b6f504c262, 0xb215fed217b45cfb6138b50e221c0b800002060070052b00746486437a0f81389d0060189b8370a2adc304953a8a18262e4670f342cbc305b640423ed8a85ec0a8000300380295803a324031370e69e8ea5975c80500000e, 0x900a1f6c12a42740108200000040c0052b00380e8c902e07c1b814006190301d45c965d6c5af8c80189b8510da2105a82303c0000080626e0600281d2b00dc0a00e19200c320603a8b92cbad8b5ef340a8278c925601286, 0x26e0dc0a0030c8180ea2e4b2eb62d7bcd8c8056b306e07c1441182904164025b066742e4e74dd040000008370a20500c00501c5600e8c9006190301d45c965d6c5af02e07c031370460a41381e0e309dec46402b5983703e, 0x4c20aaa1d65b0c09c38bd85b139add81a30107c0a00003003a3200300c4dc1b80503a560138c90c8050300153a9599725975b16bde6a61aa4a640b81f03c1c5ec0204c915cbf17f9ca0140001800a5600701d19205c0f806, 0x20140c00e13b1900180626e0dc288590a40300c81d2b009c5abcd6486f930d1505550c38d657b16180a02409c5f80abfa4c8030000026fc054000070020600185900a030ac32401d1900c8b537d4544e85200c4dc0ebcd, 0x26e0dc2880c7a006c021860475fe67014a2b422d6d86c12c90bb80400001c008370a203003137030f4002023afe06cc33e700a00ee190614b166ba26145205000007002014074640520641680407a1b687205a1801000007, 0x2e0000188302a000080030d00500000eb2a040000031000380000400a0198280c00000c2300600000ee780500000c198040000dc0300301c0108d1190202e24a83206c0d51e0655486424e80300001c0080503003a32006, 0x1713486400d02c034000030220440007f5080840000500c040100b89a410410000004bc81000002000c4281f00000c0781e00000c0c4910380000d00454806c0000300c1ec0d0000076940c0000080540bd4302a0000181c, 0x8e1d81581d97e4bad38098a80d117812000009b2811000018028140360700f0070200480880301a080299bc930084630ed2be4741cc6797e7a03b0a82a002004000010c44040000060480900000a0180801100e01001851, 0x380600081f02e00c1005337926010be34a631806808316648a45a797e4688e80800000402814006020068200a60440902ba2a02ae18080000180a81b030070008050060500600701c080299bc7c725c1849804294c63011, 0x92e0c23092db2932b124cd2a50c80500000a0180a81801c06c0a01c03c00c0081f02e3181005337894df1c9892e084180082ea02a8dcbf3d169da7b517ca26cd69480100000f0030115fc8d11d0140000300502a0380a01b, 0x14034a000b01319d4c47b0ec3449700e03a038000460f6202ca8858cea623daa001e04c2f0694280380001b0100300a81a03e00c184610f3112ca4cac49334a943201a0000c01c0280200d80c0020540d01f0061024c289, 0x120b47f4393ce2cc0e80201e0000135a0040000501eafe0380000a0a2034000030080300080a06247416937b0a0280001002e0200f80300e0168d88b014034a000901c0640500000c0200801f02e06c0d00500e00e8d88b, 0x9ff8030000080d8030160080000101a038060087ec008000010061d80080000603c060140100280300502e0340700403c01c008190120b6b7c3926ecc05981d004004000030180500400501a0380201e00e0040b031, 0x30040200680c036006098010000080200a1c00080000f02001864004]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 11 11 2047 63 4427 82 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
