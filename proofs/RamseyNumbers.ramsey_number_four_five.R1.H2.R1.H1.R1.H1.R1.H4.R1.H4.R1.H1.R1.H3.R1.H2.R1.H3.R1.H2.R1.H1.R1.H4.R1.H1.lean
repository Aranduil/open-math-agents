import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (31, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x1b0630007614b0007604b0005d04b, 0x690630004d063000630630004b063, 0x36163000351630001b16300078063, 0x7c3630006d3630005d3630005a163, 0xc02d28b0c01b28b1002d18b1001b18b, 0x5d471000514710004947101801b38b, 0x498710005d67100051671000496710, 0x51a7100049a710005d871000518710, 0x49e710005dc7100051c710005da710, 0x520710004a0710005de7100051e710, 0x354810005e6710005a4710005e0710, 0x4d6810004968100051481000494810, 0x4d881000498810003d881000516810, 0x51a810004da8100049a81000518810, 0x49e8100051c810004dc8100049c810, 0x520810004e0810004a08100051e810, 0x4d491000494910005e681000526810, 0x498910004d691000496910005d4910, 0x5da9100049a910005d8910004d8910, 0x49e910005dc910004dc9100049c910, 0x5e691000526910005e0910004a0910, 0x49ea10005daa100051aa100049aa10, 0x526a10005dea100051ea10004dea10, 0x5dcb100051cb100049cb10005e6a10, 0x526b10005e0b1000520b10004a0b10, 0x51ec10004dec100049ec10005e6b10, 0x526c1000520c10004a0c10005dec10, 0x4a0d100051cd100049cd10005e6c10, 0x49ee10005e6d1000526d1000520d10, 0x5e6e1000526e10005dee100051ee10, 0x5e701000527010005e6f1000526f10, 0x4d461800454618005eb31000569310, 0x4d6618004566180059461800514618, 0x4d8618004586180059661800516618, 0x51a6180045a6180059861800518618, 0x45e6180051c6180045c6180059a618, 0x4606180059e6180051e618004de618, 0x526618005e2618005a061800520618, 0x51481800454818005aa61800568618, 0x596818005168180045681800594818, 0x45a818005988180051881800458818, 0x51c8180045c8180059a8180051a818, 0x59e8180051e8180045e8180059c818, 0x568818005a4818005e281800460818, 0x554918004d491800454918005aa818, 0x556918004d69180045691800594918, 0x558918004d89180045891800596918, 0x45e9180045c9180045a91800598918, 0x5a4918005e291800460918004de918, 0x5aa918005689180056691800526918, 0x45ea180059aa180051aa180045aa18, 0x526a180059ea180051ea18004dea18, 0x51cb180045cb18005aaa1800568a18, 0x526b1800520b1800460b180055cb18, 0x51ec180045ec18005aab1800568b18, 0x526c1800520c1800460c180059ec18, 0x51cd180045cd18005aac1800568c18, 0x526d18005a0d1800520d1800460d18, 0x51ee180045ee18005aad1800568d18, 0x526f18005aae1800568e1800526e18, 0x56901800527018005aaf1800568f18, 0x4945200045452000569318005ab018, 0x496520004565200055452000514520, 0x558520004985200045852000516520, 0x55a5200051a5200049a5200045a520, 0x49e5200045e5200049c5200045c520, 0x520520004a0520004605200055e520, 0x56852000526520005a4520005e2520, 0x5d47200051472000494720005aa520, 0x498720005d67200051672000496720, 0x5da7200051a7200049a72000518720, 0x51e7200049e7200051c7200049c720, 0x568720005a472000520720004a0720, 0x49492000454920005ea720005aa720, 0x556920004969200045692000554920, 0x45a920005589200049892000458920, 0x49c9200045c9200055a9200049a920, 0x55e9200049e9200045e9200055c920, 0x566920005e2920004a092000460920, 0x45aa20005ea920005aa92000568920, 0x45ea200055aa200051aa200049aa20, 0x5dea200055ea200051ea200049ea20, 0x45cb20005eaa2000568a20005e2a20, 0x460b200055cb200051cb200049cb20, 0x568b20005e2b2000520b20004a0b20, 0x51ec200049ec200045ec20005eab20, 0x520c20004a0c2000460c200055ec20, 0x45cd20005eac2000568c20005e2c20, 0x460d200055cd200051cd200049cd20, 0x568d20005e2d2000520d20004a0d20, 0x5e2e200051ee200045ee20005ead20, 0x568f20005e2f20005eae2000568e20, 0x5eb3200056932000569020005e3020, 0x516628004566280051462800454628, 0x51a6280045a6280051862800458628, 0x51e6280045e6280051c6280045c628, 0x5a4628005e26280052062800460628, 0x454828005aa6280056862800526628, 0x49682800456828004d482800494828, 0x4988280045882800516828004d6828, 0x49a8280045a82800518828004d8828, 0x45e8280051c8280045c8280051a828, 0x4608280051e828004de8280049e828, 0x56882800526828005a4828005e2828, 0x4daa280049aa280045aa28005aa828, 0x49ea280045ea280055aa280051aa28, 0x568a2800526a280051ea28004dea28, 0x51cb28004dcb280049cb280045cb28, 0x520b28004e0b28004a0b2800460b28, 0x49ec280045ec2800568b2800526b28, 0x4a0c2800460c280051ec28004dec28, 0x568c2800526c2800520c28004e0c28, 0x4a0d2800460d280049cd280045cd28, 0x45ee2800568d2800526d2800520d28, 0x526f2800568e2800526e280049ee28, 0x569328005690280052702800568f28, 0x516730005d47300059473000514730, 0x59873000518730005d673000596730, 0x5da7300059a7300051a730005d8730, 0x59e7300051e7300059c7300051c730, 0x5a4730005a073000520730005de730, 0x51aa30004daa30005ea730005aa730, 0x4dea300045ea30005daa300059aa30, 0x5e2a30005dea300059ea300051ea30, 0x4dcb300045cb30005aaa30005e6a30, 0x5e2b3000520b3000460b300051cb30, 0x51ec30004dec300045ec30005e6b30, 0x4e0c3000460c30005dec300059ec30, 0x5e6c30005e2c30005a0c3000520c30, 0x59cd300051cd30004dcd300045cd30, 0x520d30004e0d3000460d30005dcd30, 0x51ee300045ee30005e6d30005e2d30, 0x5e6e30005e2e30005dee300059ee30, 0x5e3030005aaf30005e6f30005e2f30, 0x49aa38005eb33000569330005e7030, 0x49ea38005daa380059aa380051aa38, 0x5a4a38005dea380059ea380051ea38, 0x520b38004a0b380051cb380049cb38, 0x51ec380049ec38005a4b38005a0b38, 0x5a0c3800520c38004a0c380059ec38, 0x51cd380049cd38005a4c38005e0c38, 0x5a0d3800520d38004a0d38005dcd38, 0x5a4f38005a4e380049ee38005a4d38, 0x4daa400049aa400045aa40005a5038, 0x59ea400049ea400045ea400059aa40, 0x51cb40004dcb400045cb40005a4a40, 0x520b40004e0b40004a0b4000460b40, 0x460c400045ec40005a4b40005e2b40, 0x45cd40005a4c40005a0c40004e0c40, 0x5a0d4000460d400051cd400049cd40, 0x5e2e400045ee40005a4d40005e2d40, 0x5e3040005a4f40005e2f40005a4e40, 0x5daa480049aa480045aa48005a5040, 0x5a4a48005e2a480055ea480049ea48, 0x45cb48005eaa48005aaa4800566a48, 0x4a0b4800460b480055cb480049cb48, 0x5aab4800566b48005a4b48005e2b48, 0x4dec480049ec480045ec48005eab48, 0x460c48005dec480059ec480055ec48, 0x5e2c4800560c48004e0c48004a0c48, 0x5eac48005aac4800566c48005a4c48, 0x5dcd480055cd480049cd480045cd48, 0x5a4d48005e2d48004a0d4800460d48, 0x45ee48005ead48005aad4800566d48, 0x5a4e48005e2e48005dee480049ee48, 0x5e2f48005eae48005aae4800566e48, 0x5e3048005eaf48005aaf48005a4f48, 0x5eb3480056934800567048005a5048, 0x566d5000526d50005a4d50005e2d50, 0x5ead50005aad5000568d50005e6d50, 0x5e6f5000526f50005a4f50005e2f50, 0x569350005eaf50005aaf5000568f50, 0x526e58005a4e58005e2e58005eb350, 0x5aae5800568e58005e6e5800566e58, 0x527058005a5058005e3058005eae58, 0x5ab05800569058005e705800567058, 0x5e2f60005eb35800569358005eb058, 0x5e6f6000566f6000526f60005a4f60, 0x5e3060005eaf60005aaf6000568f60, 0x5e70600056706000527060005a5060, 0x569360005eb060005ab06000569060, 0x526e68005a4e68005e2e68005eb360, 0x5aae6800568e68005e6e6800566e68, 0x527068005a5068005e3068005eae68, 0x5ab06800569068005e706800567068, 0x5e2f70005eb36800569368005eb068, 0x5e6f7000566f7000526f70005a4f70, 0x569370005eaf70005aaf7000568f70, 0x569380005eb37800569378005eb370, 0xa9462010b1062010a906201005eb380, 0xb1882010a9882010b9462010b146201, 0x9c883010b5222010aca22010a4a2201, 0xb9ca3010a9ca301099ca3010bc88301, 0xbda83010bd243010bd8a3010bc8a301, 0xba0c4010a20c40109a0c4010920c401, 0xb4d04010ac9040109c904010a48c401, 0xaa4e50109a4e5010bda84010bd10401, 0xbda85010bd925010bd125010b24e501, 0xba506010b2506010aa506010a250601, 0x9c926010b4d06010ac9060109c90601, 0xbd246010bd926010bd126010a492601, 0xaa507010a25070109a507010bda8601, 0xbd128010b5128010b4e27010bd92701, 0xbda89010bd249010bda88010bd24801, 0x62c8311082883110728831105a88311, 0x7b483110730831107ac831106ac8311, 0x828a3110728a3110628a31105a8a311, 0x6b0a31107aca31106aca311062ca311, 0x62d43110838a31107b4a3110730a311, 0xab94311083943110ab143110aad4311, 0x7b563110ab1631106b163110ac14311, 0xab983110ab583110abd63110ab56311, 0x5a8c4110ac1e3110ac1c3110abda311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x83cc4110838c41107b4c4110ab0c411, 0x83944110b3144110b2d4411062d4411, 0xb31641106b164110b4144110b394411, 0xb3584110b3d64110b35641107b56411, 0x62d45110b41c4110b3da4110b398411, 0x83945110b3145110ab145110aad4511, 0xb4145110ac145110b3945110ab94511, 0x7b565110b3165110ab1651106b16511, 0xab585110abd65110b3565110ab56511, 0xabda5110b3985110ab985110b358511, 0xac1e5110b41c5110ac1c5110b3da511, 0xab14611073146110aad4611062d4611, 0xab1661106b166110ac146110ab94611, 0xab586110abd66110ab5661107b56611, 0xac1e6110ac1c6110abda6110ab98611, 0x9b144190bad441909ad4419062d4419, 0x9c1441909b94419083944190bb14419, 0xbb1641909b1641906b164190bc14419, 0x9bd64190bb5641909b5641907b56419, 0x9b984190bb5841909b584190bbd6419, 0x9c1c4190bbda41909bda4190bb98419, 0x5a8e5190bc1e41909c1e4190bc1c419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0xbad4519062d45190838e51907b4e519, 0xbc14519083945190bb1451907314519, 0xbb5651907b565190bb1651906b16519, 0xbbda5190bb985190bb585190bbd6519, 0x9ad4719062d47190bc1e5190bc1c519, 0x839471909b14719073147190aad4719, 0x9b1671906b1671909c147190ab94719, 0x9bd67190ab5671909b5671907b56719, 0x9c1c71909bda71909b9871909b58719, 0x72906210629062105a9062109c1e719, 0x7ad062106ad0621062d062108290621, 0x83d0621083906210731062106b10621, 0x73146210a2d462109ad4621062d4621, 0x9b94621083946210a31462109b14621, 0x9b1662106b1662109c146210a394621, 0xa35662109b5662107b566210a316621, 0xa35862109b586210a3d662109bd6621, 0xa3da62109bda6210a39862109b98621, 0x9ad4821062d482109c1e62109c1c621, 0xbb1482109b14821073148210bad4821, 0xbc1482109c148210bb9482108394821, 0x9b5682107b568210bb1682106b16821, 0x9b588210bbd682109bd68210bb56821, 0x9bda8210bb9882109b988210bb58821, 0x9c1e8210bc1c82109c1c8210bbda821, 0x82927290629272905a927290bc1e821, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0x73147290aad472909ad4729062d4729, 0xac147290ab94729083947290ab14729, 0xabd67290ab5672909b567290ab16729, 0x9bda7290ab987290ab5872909b58729, 0xac1e7290ac1c72909c1c7290abda729, 0x73149290bad49290b2d4929062d4929, 0xb394929083949290bb149290b314929, 0x6b169290bc149290b4149290bb94929, 0xb35692907b569290bb169290b316929, 0xb3589290bbd69290b3d69290bb56929, 0xb3da9290bb989290b3989290bb58929, 0xb41e9290bc1c9290b41c9290bbda929, 0x72928310629283105a928310bc1e929, 0x6ad2831062d28310a29283108292831, 0x7b528310731283106b1283107ad2831, 0xab14831073148310aad4831083d2831, 0x7b568310ab168310ac148310ab94831, 0xab988310ab588310abd68310ab56831, 0x62d49310ac1e8310ac1c8310abda831, 0x9b14931073149310a2d493109ad4931, 0xa39493109b94931083949310a314931, 0x9b1693106b169310a41493109c14931, 0xa35693109b5693107b569310a316931, 0xa35893109b589310a3d693109bd6931, 0x9c1c93109bda9310a39893109b98931, 0x72928390629283905a9283909c1e931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xaad483909ad4839062d4839083d2839, 0x83948390ab1483909b1483907314839, 0xab1683906b168390ac148390ab94839, 0x9bd68390ab5683909b5683907b56839, 0x9b988390ab5883909b588390abd6839, 0xac1c8390abda83909bda8390ab98839, 0x9ad4939062d49390ac1e83909c1e839, 0x6b1693909c1493909b9493909b14939, 0x9b5893909bd693909b5693909b16939, 0x9c1e93909c1c93909bda93909b98939, 0xa3149410bad49410a2d4941062d4941, 0xa4149410bb949410a39494108394941, 0xa35694107b569410bb169410a316941, 0xa3989410a3589410a3d69410bb56941, 0xbc1e9410a41c9410bbda9410a3da941, 0x51082000490820004108200039082, 0x4b882000690820006108200059082, 0x4c082000638820005b88200053882, 0x648820006c0820005c08200054082, 0x3a1020006e0820006d08200065082, 0x5a102000521020004a10200042102, 0x539020004b9020006a10200062102, 0x541020004c102000639020005b902, 0x65102000649020006c1020005c102, 0x432020003b2020006e1020006d102, 0x632020005b202000532020004b202, 0x5ba0200053a020004ba020006b202, 0x5c202000542020004c20200063a02, 0x6d2020006520200064a020006c202, 0x5bb0200053b020004bb020006e202, 0x5c302000543020004c30200063b02, 0x6d3020006530200064b020006c302, 0x5c382000543820004c3820006e302, 0x6e5020006d4020006538200064b82, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6510a0006490a0006c10a0005c10a, 0x4a98a0004298a0006e10a0006d10a, 0x6a98a0006298a0005a98a0005298a, 0x6398a0005b98a0005398a0004b98a, 0x6c18a0005c18a0005418a0004c18a, 0x6e18a0006d18a0006518a0006498a, 0x4c28a0005ba8a00053a8a0004ba8a, 0x64a8a0006c28a0005c28a0005428a, 0x4c38a0006e28a0006d28a0006528a, 0x6538a00064b8a0005c38a0005438a, 0x539920004b9920006e50a0006d40a, 0x5c192000541920004c1920005b992, 0x6d19200065192000649920006c192, 0x5ba1200053a120004ba120006e192, 0x5c212000542120004c21200063a12, 0x6d2120006521200064a120006c212, 0x5c392000543920004c3920006e212, 0x6e5120006d4120006539200064b92, 0x63a9a0005ba9a00053a9a0004ba9a, 0x6c29a0005c29a0005429a0004c29a, 0x6e29a0006d29a0006529a00064a9a, 0x64b9a0005c39a0005439a0004c39a, 0x53b220006e51a0006d41a0006539a, 0x6c3220005c3220004c3220005bb22, 0x6e3220006d3220006532200064b22, 0x64ba20005c3a2000543a20004c3a2, 0x4bb2a0006e5220006d422000653a2, 0x5c32a0004c32a0005bb2a00053b2a, 0x6d32a0006532a00064b2a0006c32a, 0x5c3aa000543aa0004c3aa0006e32a, 0x6e52a0006d42a000653aa00064baa, 0x64bb20005c3b2000543b20004c3b2, 0x40006e5320006d432000653b2, 0x67400000034000000240000000c, 0x9cc000009b4000009a40000067c, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0x100400000ffc00000ff400000aec, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x10740000106c000010640000105c, 0x10a40000108c000010840000107c, 0x10e4000010d4000010bc000010b4, 0xfd0000031e000000ee0000015d]
private def sub_c_0_0 : List Nat := [0x16d2d8db3b62002eedb0b636cad8800bbb6c2d8db1000bfada5c55fc0017f5b0b697117f000b6b77ada5b400177eeedb5b6a002eedb0b60002e0ddd5fd70d7f0005fd776e15c100177eef5c15fc002ef5e05fabf83eafd, 0x6382b8005b15fd6d2d818333a4358619d000bf6d95beb66002d95b0b836f6d9000b656c57f5bcb64002d95debbf6eed90005fd6c6d95bab64002d95ddb696e6d9000b836c2d95b8b64002da5ddb656ded9000bbf77adb5b2, 0x60ac14002fdb676cadfdb20016d6dddbcb7a002f0041084cb6de000b757797fdbb0016e17edb30556e8005b3b70892dc800b6f77d955b80016d6f05b60576dc0019d15cc12db00033a2b97d5b50016c57f5c1bba25c570c3, 0x626c9820b2e33cc61831d05f031c58b1463479886800b696c2f007d602c1c86b045f40aede32661c14cba2fb61ebd84c8b06321f4005ddb836c06193b60230c005b35fa48cf202a5f96c8005b5bc01f83f000b642b8cedc0, 0x602c1c7b099600becba5be000c7086b30b7cc700019db777803f5b660b6e98e2fc62ccb02081561cbed7b1e6436ca18f8c833cbe6df000b704949f32861c0017f305b681f80a8b05f0054005b7b777818299d15c1fadb053, 0x84cb98e000b74c145799e5f22bc000aeb6b6deddde033ac1c6187d63810993053660c5980319644056df87d0001fadb305b74bf1872fb5ec7990db2863e320cf2f9b7e0005707e602c1edf2f62e8c01850986000005707e, 0x15d6d6f00af6363118401563ecb8210150016d6f019db74c16db815632c982a33062c3117c99e63e6144c30263e002dddb7b6b780cedba60a1f97e04164c151983161880557cb0eb7e6797db2563e8680a800b776d6f0041, 0x56002d9afdbbd776d8db4bc0cc0c21e4054c8d7f89730614d822fa056c982084265a0a80031563e610c2000bbf776d8db4bc0ca991b2912e60c15afa63e002d9db8b6f6eedade03c96c83e8af638c982985402acbd8d800, 0x63c0ac0001163a0a8005b3b716dedddb5bc0c145707eb63774f25b20fac6ede3260a61519782a188c2015afb61ebd858011632044005bbb6f782dab05b676eadc1e4b641f58ddbc64c1501505365e3117cafc24a4f888b14, 0x62c054f289a30cc2063099604c8986a1b028c280a000b6a676f05bb0a61518b328628680c331930c00008b090fa0540a800b776d582dbc638678f2000b6ec98c2000b7a0a8159830540010d21b12e60c0001164825c00011, 0x21cc408817462443800305022678d0b1e21c002dd5b85f8bdcf2987134c0c63000b700509293e222c500a8000fd6e97daf6028bf17b89a0280003f305b776d6f019db702badb811b696c17b2fb21cc24cf31c64c14c2a32f, 0x630054005b7b6b6eef01e464c15029814660050005b5b6f782dddba15c1fadb1e464c14c2a32f0280557b8c6188c1c872f82223209331a6242c0923270280003f2f862832088800b6a676dbde0b76318f23260a61518b014, 0x60e67c0019d028c5d7b800bc16d42a21a000318581a13c80003f2f8342000cf0b0160000c38ae60e678005b7b776d4c3b26b78c70579870016eedade021c14c2a33065e310c38000282b8ceb0621c0000a9a018c0000a19d, 0x21cc4d931d0b78c717c11115e3205892463448c4d07d15e002dd5b8b6c0543f5b5b77780872fc3cabec933122e6440922f833e14c2a327660104643106342c492000b6e056f05bbb6a2b989b2633e10ade31c64ec305790d, 0xa6151982f924cc284c000b776d6f0041084cb17c800bc16ec299e600061c931860002badc5b360e4984c9742e6c058912324c0003f5b621cbed7b1863cc2684cb251320008707e1904f17b1260016dc0adbbb6a1fadc5b3, 0x1f4f29e50016e0f29e5000bfc3eb010fa002d9db8246c04001870fa1f4005ba5f8bfc005b824a49092800b7a0a8c21e4434be8150005ee2bcc31e6632be44c30a30abe80001530a614005b733d6eedade030ec0989898, 0x6300001531648ac5c0030862ac70c221a278bdd8813e62c0017db0961ec540007d134c3c0010e1342680007e5ecc24001e5610c2000314650c10633065f486984000b6ec4d8300002a7418200024a7957d9e50001f97dafb, 0xaaccb80059a5e5696d132a658bb556d0365a00292523554cb000597b2cba595000610c558093e64abdd9480030e30d9280054ca9ec3b230014798eb1f000ac158d2363a002f05bb0f6c6c005a9b576a97a31a00149291b17, 0xb48ca9962ea557406e1000b7eb4d72db25eb4a2d6d98580b21795c0a5f36ed22cd557571962dfa6f708002c358555ae0000b556aed95bf000bd1975acb64001975b2a50b45695745a6cb8002e35c8b96c3db2000afd602c1, 0x553cadfad35cb6c97ad28b5b44e892c14c28f5602b09d755a7852056e916dcd97b2c8ed2eca4b8a002d9db84768ec005b3b708f51e800b8d71ee4dc400172ee65ceb860027932d5a6b96d92f5b854a2d6d98582b017954f, 0x6a4000cf0f3b9c000cf0ed1da000cf0f61ec002f05bb0ee1dc0002ab2f65ae4dad57955aaaab3b980018b23b4ba986e4dc9000c591edb9b8f2910d2453096f6e48003cac211eaf75f42bcf21e6968cbd4b29d93971c00316, 0x5c4b42932be5793aaf1000b7f44a8f5215a136e772beb98bc15a5deaad556d6abbbc20003baf463777aefb04394739c35de0001f9c3386000054e71ce000054e51ca0016dd815df000c6d7a0771ec3b6e7352bbc0003f352, 0x61ac00000152217a8005e0b76106f4800b6283506800bc16d4215e800170545a8b0016c2e093bbce00087111bcc0018b02a6108f530b061307990d269642bde4aa9dbca00008b21642001582b1a49790005c4b9172af1800, 0x530a600001537e6fc005e0b6a1b436800add5c566d6f0015bab856f5a95b80010e1a434800011640c80001e5610686f30c75eec650d5e93097b00019e18e31c001e562ac957bafabcd7a6f530dbd6000c3b0061a00008b00, 0x618836f6c8f0e6b9dc0394348224ebbb5bdc000c3db3b716ead85c1b6b6def05bbb637748719e0a8c9820842b784ed8610d63230c91afc10e22844d721120003f3947280003f380700002f05b50e61cc005b142b7b4005c1, 0x33c3646c8005bd741625c3b897bad65ad5eab8968514a4d3cd5e2be5613aaf700062c0a8f2adeba170ee22c4add6feb7acd5901b56aad0ae53da7ad1263a916dcde56086fcd0de6bd8c3c692f730b79d0d28b53067cc25e8, 0x4077c0005c1500a0000329610c56f59e5bccbdd0d5e733ec48d0ab71b2551cd929bdf255e00523606d1c343f044148005bb044088000153686d0000153606c0005b50a4148000ae33af01e000060a3e2f780015ce6dcd800, 0xbccbdcd0b0f36ab083237dbe2690213c010a000c3db3b716ead85c1b6b6def05bbb637748719e0a8c9820842b784ed8610d63230c91afc10621842d540840003f392be20003f37d6fa002f05bb0c81900001536a6d4005b1, 0xadea02f848b0e6b9c42a6610a000f2b08adec12f32f7434612f49a118f4da942ae59353d5dd3fa56b7d66d5f38d150c79b7991161332660000522c4580016d0db9b70016d17f18f31e0000a4548a80000a9c638c000f2b04, 0xbe4001829bc378001829c43880003f3887100017e8700e000194deb6dcdb0abdf20016e9b636c0016e9b736e000054e61cc001782dd879b78000153163caac2755e463a916dcde56097997bde7434612f430cbd8614d08d2, 0xdab56942a75cf7c8da8646f4644dfcf45017c2334c84a84a25240e23c214002fe4a89500007e6f4de8001e5652c556ad280dac12f32f7bcec4a9a541b78bc8e62c65773d2a552da7aa01552cdabe5a2f9070710710de454, 0x1782da8658cc002d89f881c002e0a714e200184329054c58f2deb5bd6fee15d0b87712e2d149e5786f231d48b6e6f2b04bccbdef3a1a3097a18620dbd37b0c2b2033ec49459a11a431d1ea6156144e884ffbdd3a829085, 0x6097997bde7434612f430cbd8614d08d261eac036ad5be74a161c870e6e5044df03b33d0dfb8076a692f9800b6c764ec8005aa1b553ae790eb0ef95f0add3d166ac6a535f55db2c55d52af98008ccb0dc85f20001f9c8390, 0x13c96f5c2ba170ee25c5a2978558513bc4216d60850000a98b1e55bd70ae85c3bc7712e2d149e5786f231db72916dfde56097997bde7434a2cc25e861883442a7181d7ceb7a80be120c42800054c58f2de463a916dcde5, 0xb776e2d9dba02b6ded890ebbac982985465e3109330a60ec0091afc248445941d0340c09858126500017b8af3cccbed45a75337d4002d55a95d2fa000ab4b556a573be6002f05bb0b9788005b35fa0640c800b676e1155c2, 0xa61517c899190be0e830216c2dea9df80004385c8b9000685825df0c97d9a2df70006786c5f60001f9a2b4500067868328000438641110016d6dbde0b762b80a90e64c14c2a32f188c1c4cb28220444928990002badade0, 0xbf17e00018443479998099222685820985a8a0a42df80001f9c50860006110d1e6660264889a160977d8493e5fe6198508410c20ea9884001776d88831060008708610c0005cdf8172002dade0b764383f015b6f706ee8af, 0x7d0c809bdf80006788690d0016d2d8977bf40018298c3180003f3716e20000a9abbf2002d991522a0003eab09bb78ad3da85eebeafa8af30d7a4f330a132444d0b04bbe2619409768b7dd0d8b9109228431ee9bcb14fed5a, 0xb8002f05bb0d81b000553aa8b0afe000586b0ae0555b857ec0007db84066f12b0b4f6a26edf358b37955520b8d7d2935f8bce86992b06308455825f9bd37a2deb1c342dc58625f134630dadfa21b558433194e27b8c2cd2, 0x1c01b1a35fd0001f9a3346000678700e00015caba15d0dada2ff000b60574ae800be97080ca1a64ac19809153575caba06d6d01707f5fd0016c2da0fe1fc002dd3686d0000361bf0b86ac005bbbc00543f1d00b8ac0d5b72, 0xaa154961550000ac2c0da7b5170afc5fbbf949aa0dfd58b7ceae4f05b86aeadadbb2b65d592d6a717e0005e25601b0d5ddf1ecca070346356002e1019bc4ac2fa5fd5eebeaf4899222c24d093e6097aaefb0d624ca08adfe, 0xa7f54afa2aaaab4d6af4f15b940d722e3b5f6b55d5fd000ac2d3da8bf15429ed25bf6b166ece6a7f7d15555e9e2b7281ae4aa55569aae3b5f6b55d5f800178958064aa577d825f936adc6a9000bc4ac07b328bef54800551, 0xbbe3d9940ed6918100007e690d2000077bc4ac1825f9394dd7018000fcdd5ba8005dd5a95b2f0b2f80800600a06b716dd6ab2eadb008005c8b8ed7dad575800002c258753aff800bfab0961d55bfa00292ac5aa0ac26ece6, 0x642c24d0b45660be58cdf581c9c86309f30d2298749842ec412f82bc0e002f4984434799981861324458493e6218185009faa827c0019e13e27c0010e140280005dd5fc27b03000b676e11e6050017895856a56d65c3be03, 0x8cd4d6f15a7b518069b602c08ba686593554aca6f596c0ec12fc9a16e226afd1ad5f6219ba9250df7998a5f15ee31cf421a632612f4e040016ec3786f0016d0d69ad0001f6a75e25616a2d3e05bbec184c0f66507990d097, 0x16d2d8979c12000369abbc4ac2efb061303d9941e643425d90b4666103af8272177217040009bd3c55c60700171aa9d20570aaa78e040017e1585a7b517f6ffcddbe6b16fa55ec0971a715fd0001f5585ff9bb7d2a954e, 0x5ad4e3058000faac2fa4dd9e181cd5d740db5caf12b8ad6adea76086097e42e1a11fc63f048da134e30411d27683ef055fa7cd82c005b45fc62f05000b616d07d8fb0016e0e91d2000438410820001f9c638c0004386d0da, 0x54337678538b0cae56dd97b2cba7058009f2ac158d23bfa002c0da7b50ac2fc5fda4d4f705ac5be75726ecf035756d6dd675d3656cbad65734e2fc00056169ed45f49bb3c0d5e04c0eaaa905c4b9782e982b7ad6ba6cb2b2, 0x1303d8701e643425d90b19612685a333081c7c2f50c6166c3a3d31225411b07354c1e002d8149c1c0017e84608c002d85c12544a8005b13e07c00050bb2eba706800bc16d42ee0c0017e2c0da7b517ceae5fd555492912b1, 0x28e0dc1800bba3246480015c675e66110016c2da0f71ee000cf0ee1dc000870f21e40003e86c6086fcd0b72134688d4afb700496f343d5ee082f3a1a33f840005bb040080005b43446880007e6e4dc8004dc0d9832efb06, 0xc240016e2eea6d840005a8b4f82d62df8b03816ffd34a4d4f6fa4f0c0981d55520a47713062a1b974e2c32b9c1aadd6dcdc0d983d821bfc20685b92ee1e43b8d10f7352e030886f192e0d99105c08002d85b420a414005ba, 0x16a2d3e0b58b7e2c0e049bb7d29355ec2540f09ae9a18aaa925229f8a86e35c45a34e2e1da0c28aeb02000ba16670a000be969ed44f1ad4aaa90523b8d71150dcba70acb06d6d568b4e6e5a05a384c00610ad4bc178d97, 0x1422840010e17a2f400077c1777c7b0ed1c0d43058009f73f278df40d8ba6cb2cea021df05ddf1ec3b470350c260003f3506a00003b86c608728dfb82c160003f382704002d0614575810005a7b517e3022b163b491555f8, 0xc2c002dd8710e2002dd8620c4002d8a0540a002d89f33e60003f39572a002da1bb3760026e077b8d77d830981ec3b4f321a12ec858cb50661038f85f04e42f450c7d8c610f0ab89c2c002dd831c2a0017e843086002eeafe, 0x5b7406872eea6cade772ce9b98580050fb2cba70b8000fb60555522b8972ee32b2a48a86c361358b5ba92d5abe7572aed685c61b574d0ea0943c3be0b9b8ad2742bbb57859821ca342e084d609376e55c31f340a18838b8f, 0x6086844d2fb24b7998a2f718f79d0d2714ce612f4de8632c30c2c0e3e11e70d000b8299d338005e1406772ce9f186162df4c320026e4ef56eb6e946180017e2c0da7b50aaa9252254371ae2538b0d72ee1ab2c0985b0baf0, 0xc14d91b2000054df1be0000548610c000054c11820000548790f00147ae3523a033b9674dc9f0af162d72ae986aefb061303d8f321a12ec65849a1661038f85f0bd431987312c37838aebedc38002d8153c360003edc6, 0x5ee8699031418e612f4b19bce67dc30270a21ae1fcbb9027740c201716e2c005b6b6a0600c000b6f2ee5d800b761ac358005fa144288005fb6cc13827000869905e764ac05891822186f8d93f69023de20a7dadd5754061d, 0xc1782c005f3be8b170e8000fb6a2d3d86c334e30e5dea2c1de8f5c6a46c10e561a3437fd5a09a9b93957d925bccc517b8c7bce86992a714ce61180de9bd0c498cb0c21e614f861d716b4571d287160003e9a1134bec92de6, 0x554b5a90dcbb893e8005f8b0369ed4616a3d48ee35c454372ee1d38b0d8115960dc33871c5ddf60c2607b1e643425d8cb09342cc2071f0bd431987312c37839f7ab49b787705cf8c3cb15c5800ae55d2f815d7db8780006c, 0xb5a82ade5a16b2d4dd257775aea800ba174aeadd2000e2efc581b4f6a2ad5f3ab8a9abfaa89f583555521b8972d6b511a0aba568596ad1405784fa000aa28f4edb88ba6e5dc35ad44682aae5bcb96e859ac1a0027d4f2, 0x60c2607b1e643425d90b19612685982f9bea9c863186614c390db1005693b0b60d0016e2d9a3c4bf2630b000b037e2d3da8555486e25c3b973e962cfbc3b71a6f38b9fd7569c586564a9a82d285a0aeaffd1ab534f55de0d, 0x12622f01905cd5310800b760b81700013f82b0ce1fc4000182b3467a3ff0f8005fa0bf0c8009bd3c574d0aa0002acb2f057777a8d00a0016a2d3cfa58ae2efc5815554866f4fbc3b83550d38b0ca9a945ffa7b86ae15df, 0xb8970ee5dc6b5169e7d2c571781550d38b0cacb022a6014aba9b5ff9b74f70d5df60c2607b1e643425d90b19612685982f9beb038f85ea18c6184cb0a61ac393521b624c4015e1bc1c97f0f06c1c1881f162105c119aa38b, 0xa1b41574adeb2f852d95035e1406772d0716002fc581b4f6a27d2c5c1b47ae25cbb86e2c055385ad43682ae95bd3c6e861455d6697a32eb580280051eb8d69ed42b2c09414052ba55d742cd2f465d6b005000b037e306d1e, 0xb51482e35c4c0972d5950d9e541574abab2f6ca81af0a033b96860d00148290aaa9f4000055f8b0369ed4538716aaa90dc454372ee1cdf9f53ad62dd5ab4e2c00521b8970ee5aa19bd3eeeacfa001482e22a1b9770e6fad6, 0x59d8768c4dd9f37fd5bac5a7b4c15de2200142a862f0c420027d5c6b03712e5ab2b86aeae85b2a07669775975e1406772cec3ab427cd7458b880005a7b5183555521b8d713025cb56541688ababa16ca81d9a5dd834005a7, 0x17cf0eac59f7874005a8b4f7e0054fab8ce2ec0dc4b96ac9955c3c0988310ae9b2188a785035a3875692f4a4d3ba8b5ff56939a982bbc40002d45a7bf002a7d5c6717606e25cb56570f0262065588574d905e1406772f4, 0xb50e2d74df89bb83562cfbbe98340060d5e13b96a2d5ae783400596acebc56a4eec1a001c5dff5713a2fc000a1cbc178d97716002d3da8b037e00538b9f571ae25cbb86acb06aa1b0ccab102aac3b376786075b6b16ae00a, 0x460002dbbdd7ba000870e21c4000870ea1d4000870b1162002f49844347999809922268463186614c104c0974360ad8493e620cbd1ca8c4b48f310000b716cd1e2994bf26d1e000b676e11ca390017d303d5ec25874005a7, 0x339100d443402cddc1fe22b14725bb04d89098d32c9bc460000a4488900017e84d09a002dd0146ecdd800305392724002f05e365f11000bc00fc1f8000fcdddbb800b66bf40b016000c14d41a80016d17f19c338002dc230, 0xb4f6a311594c4acaa88adba6b5fea92a1a45898002dd5654e312800b8d38b1200055587565536c0a8e7106105f5412f3a1a64ab496fb063082bd80dab6097a2deb1c2486858610d4be2c52d0f61d43898cbdd30a8c1904b6, 0xc40beaf3a1a60c6118205cbd16f58e1a131f8258610d1629684d3198e6e30f462700178b06524c4c002d3da855587562e265a8b56b9e1d0016a2d3aaac3ab2962e0d01549affd36c47613126265d3599782f1b2d898005ff, 0x56f4d6a74dca58b6f13d84a82ae2822c05776aeee2ccb41632edddabb175daee08b8d722a35caba970ee8dc80001f5825f90b86847f609376269aeb7771849438de6628e517b8c73d08698c984bd2d740007e6bad740007d, 0x1fd824dd8d91e4f25bb8fbbf4189ac0100002b8cebc97920015fac0aad8a0006054738817d21a64ac18c23016096f58e12434297c58a5a96782000584b03882e5000c3b376ffd26b5169d5560758b5cc36d6ec1b8980532a, 0x34668c005ff01569ed4617a1eae5772b8a715056ee08a72002d45a75558766ee0758b5baffd26a698371300aae61b6e42f157353a9c2b75bb59e77ae9a096516b539b0972b042dfc4ebe80821ac50c1ad5b04bf2170d09b9, 0x6244ed97ce58f49a1898009ba6ad5bce9570b6c366265f579d0d306308c10dfde8b7adc98610d346c65c05be0df7200007d130c10d0dbe6022697d925bccbdef3b12bf37be87b652db6f8005ba6cad9400187b7d6f800305, 0x15c4383f5bab6b7817edbbb602bc2a0535f2264642f627cbf1978c424cc2983af83a0c08093223f0441891536326810db1e0ca0bc18d343d8c4df7d24a4452417800b617048707e02b6def05bb190be0e83130a6bd88813e, 0x6447e0883122a686d0b1ec1220c42c87962769ed4526586e2958d24a46aa82c800bc07ec33b896260000a87e21d6d6f05bbb636d1828af0a61517cb2f188264642f65f04418033f66c5fc84109b480c40001102b6deeedb1, 0x27cbf1978c424cc2983af83a0c0809322220c00f8880a463e04000060acc59c8f81f0002d8ddd21c24049da5626002d8015b6f776d88ae21d6eadadbbbc01f8578540a6be44c8c85ec4f97e32f188499853075f074181012, 0x714ac47d269a4948d9ca24844f1ed157942a505515a7afa0f4f02aea948a9b501f06d2c87d000b6243ada5b0554516d2d7d2fea89538cb78f60dd290178e0000adb7bbb6c45710e0fd6eaddde0b6a2bc2a0535f2264642f6, 0x1f40008707eb6b782dddba15e14c2a2f91323217b13e5f8c4c188801f420000011bba2b80adb5bc04383f5b1b776e2dd5b35fb6dc578530a8be44c8c85f0bd89f2fc65e3109330a60e741810126326819121b63c44180354, 0x1323217b13e5f8cbc62126614c1d7c1d0604049911f8220c48a9b1934086d8f31013c62c17859a68b0d89831100176925230b168abca15544156d3d84afa3e92754a55d375652c9abd5d16a82f000052dd5b4b60da9bf101, 0xb6d6d6dddb7b674d0578530a8be44c8c85ec4f97e32f188499853075f0741810126324418031251d19052193798d08b4821070ff21e0d823ecd8188000236c00adb715c4383f5bab777757f5b4b6b782d8afd15e15029af9, 0x60ebe0e8302024c88fc11062454d8c9a0436c798805d08949291a458bc7b0f7534627696beac342a5fcf5aa23d36a2bcd810b00c6945367251c5648389fb3d2c315f40659dfb844000056d890e0fd6eaf05dd5fd6d0ce8ae, 0x21c1fadd5bbbc16d6d80af0a814d7c899190bd89f2fc65e3109330a60ebe0e8302024c8888312a49488f89496a81640001102b6deee8ae21d6eadade0b68bf43f5bbb636c0178af0a814d7c899190bd89f2fc65e3109330a, 0x238085ac831000056db87eb7443adade0b777757f5b433a2bad8db015e14c2a2f965e3109330a1323217b13e5f8c1d7c1d06040499121b63268088312a514da38ac914864e7ecf479857d019677ee20000015b6f776d88ae, 0x5fabfada5b733b6dada82f15e15029af91323217b13e5f8cbc62126614c1d7c1d0604049911f8220c48a9b1934086d8f3104d09162f1f13d87ba9a313b4b5f561a152fe7ad511e9b515e6c088051c0c6320240a064e1e459, 0x6208913424592411000015b6f776d88ae21c1fadd5bbbc16d6d80af0a814d7c899190bd89f2fc65e3109330a60ebe0e8302024c88fc11062454c2205906348e8f9f1292d50188000236c00addd15c4383f5bab77782d8db3, 0x188499853073a0c0809319340c890db1e62160550a3eaf92aa0a1308c876ec0299c2c16400011b6f776d88aeb74056dade0b764383f5b8b662bc298545f2264642f85ec4f97e32f188499853073a0c0809319340c890db1e, 0x24cc40a4be20b22011f241b08278000150fc43adade0b776ded98af0a61517cb2f188264642f65f0441801269550508d080000046eedb115d6e80adb5bc16ec8707e5fd6dee0db0b702bc298545f2264642f85ec4f97e32f, 0x188499853075f0741810126447e0883122a6c64d021b63cc40178310ca06e9a2163d827a92522292f882c88047c96ac201200011291d1f13c2780001521c1fadade0b776c17f0af0a61517c899190bd89f2f8220c49978c4, 0x24002d3da855402b06e1d9bb7fe9301035748ae353956f4d6a74e9b917a4c21e6434cc2fa8992229d0d08126082604bc8a81c0400001102b6deeedb115c4383f5bab77782dadb6b60bf8578540a6be44c8c85ec4f97e32f, 0x58ab2969536a08b8d74d35accad02c8000fb49affe2401569ed44fbabd3f313620aa4bea9ad4ebce86971c6660c611825f9bd16f58e1a16e2c30868b14b426b055fa6331c4431e8062002b9d7458a0bc005f45a8b5562d73, 0x5a619417cf19f6b4574d02b275495954e100002d45a702549affe2401416568da05ea19678cfbabcba44054e5756b6d52df0b2002a92b4a376296f880000bd5652d2a6d6b172abaa70194005a8b4e04a935ff05eb4ed0031, 0x9f6b2a9b2c5add486e200ab40afa9c2a89beb330a5adb5570d6fd841000027dd21b8c0c5690655e96bc2c8009f74696903100169ed42aa0213c281812a4d7ff120591016816883158ab4ab3d045d2040005a8b4ecaaff812, 0xbccbdef3b25602c488795e2d0ea86c00033c3a462000b8cc12efb061303d8f321a12ec6584b303e1038635ea61cc4b0de0e7de278005a8b4e04955010bc93ba930805795395b32a5e177840000b5169c09526bfeaa8085e4, 0xb7ac491825f4b443ca54b6738440af4d32380017f250220000cf0d11a20003ea3dc0a6844d2fb24b7997ba1a3096f58e25f4c22c65b0e90001f4095e49f73ba9352156cca95a53554d4926e09e3423d84d0e218977d7d925, 0xa6c1644051a1b153a9c2b4550caa924df238c184c1e66337296b5cb1000003eaa60253b9952f158b5b965605608684748f613438868d8bb56bed74925b2b7998a2d65ee31d47d84b9579d0d3255008e47532b308c05ee8b1, 0xc2c54c005a7b50aaaf2521b8970ee5dc6bff4a06c604564ca88e53554d4904f149000af15a501238002d3da855579290dc4b8772ea7538550b5a6fceb6557555a4ee1b0002d3da8554042f2521b8802809526bff3ba7daca, 0x1c0ce8fc000bbb704590b20006110d1e6660264889a16137a9868ff2003fab8100000c147f8ff0006110d1e6660264889a16137a986b2f25e4b4975703d8002d85c125a4b4000153586b0002bab6566ae81db00170927272, 0xbf926a2a0010224c02d036d5112000b6d6d40d81b000bf41682d00166ae8215000afd71d36a50b1d01800a6b7187b1a16137a98c8c661cc4b0d89781c2659089e3e1839531aca6c9d2451fb7da7b08047890a10c5906c, 0x9d054e6da5fbd4c4a90dc4b8772c4cdc6c0b812072b2c36ca8edd053e0a87071f8afe80d0aa004e94a296aa65b6b17099f800136d0d1e65f2cc0c330a4488a9266159b0d509c82d08703df2a7e4011e100000b617049c939, 0xbc9486e25df60c2607b1e643425d90b19612685982f9beb72863186b9770d8730a62086c15949a693a0a9dd63f174a9c2de542b5a829f80016a2d39e6642869985f530cbe47b309342c646330e62025d8521b056aaaf2149, 0x3d69f8005b13d67ac005bb034068005b83aa754005b797c9a4002fd0a0140005e4a434e2bfe1a54d49128000b4f6a1554e89b7486e25c6b9770d26604c34ac8edd0549a002e25c3b974e150dd59be93000080b4f6a155010, 0x1ecaa8085e4a43718056059d0936c2239c10969282a851f4924daa61a25289b8504cb4d6bb27e16c4a9cd24d001776e08b616c0003eb043422697d92562831ef32f7434612f4b1930b79d92b0162467d349d503445a3cb5a, 0x7b2c1c0007e726c00005b4b625fcbf800bbb704600c00001f9bfafc00169ed42aabc9486e25c6b9770c6c2b2c09414edac70001f4fc3043422697d925bccbdd0d31418e612f4b1930ac82f3b25602c4887da863969edea5f, 0xc14841080001f44024dbff4a0fc3043422697d925bccbdd0d31418e612f4b1930ac82d431cb4f6f52fde733eaa8085e4a4371805605550a3e922a6a6a190daac7b095d91ca5a1d526c282fc60eb1c000c02fec00ea083, 0x3097a58c985640c72dea5f64ac055560526e420a2b079d334b0524e5f94b42c2c52ae199910660016e9b1b22000bf4330660001f5821a1134bec92de65eec94a2908bcec058921a33e6d61c2fc22c161aa307000bf42c058, 0x6086844d2fb24b7998a2f7bce869929846037a2deb1c624c312fa4dbff4a163d38aff19a072711885a1535243e09ac3341d328c1d1fc5ec0d8299f066000bf41b307000c14ca1940001f5821a1134bec92de65ee8698a0c7, 0x644002dbbdf58e0000a97c2f80003ed7fb4f6a0d089a1e43117d925bccbdef3a1a64a61180dbd624650b46113f04212680015cebcfc000100042d3da860852583098b947998c9490001f4405a7b50aa8085e4a43718051f8, 0x4690fc3380002a714e2800b68704e08005ee86aef984bd2c64c2b206396f52fde764ac058919f555486e360558f26d913591f709d95916b853726952dc0cb15a64fb0b019cdfb700ce002f00670ce0000a4426560017e84b, 0x24b7997ba1a1ed77d8a0c73097a58c98564179ef430c64ac058919fb5019879080bff4a2d3aaa02179290dc4b8c02a9c57f8cca9a9224d1889c53596881c7e09b908c2268cbe067473612e5dc35647070232a5c67151badb, 0x22c934005e7434612f430c64ac058919f4e303a1335a22cd080030520440800338042935d2bd922c934000b6c0d25e0991649a002dadb6042084005a7b50aaaf2521b8971ae5dc31b0acb0232a2383600007d2926844d2fb, 0xbff4a0a49a11ec268795df5f6496f33145ee31d0d184bd36f58e3194be61590067550a3e922a61a34d4321b51b1612bb2391d49352d0670014d6f3b25602c490d184bd267e6a9370a0934813bd3505fda13c01062d9ad426, 0xc0a8e7102fabce86992b06308c05825e8b7ac7092312342c3086a5f4b4c50878f61343458ca8f5f66164d94a6404dc282654fc2d89539a292002e25c6b9770d262b2bab3c86c0000fa198405a7b50aa8085e4a4371805605, 0x5f2c66fa9f081d7a84f1861337286330a27d72ee1a1b620c495960405786f0732a4be54d6ddd6c2774962abaa5a8013a14900169ed42aa02179033ce89b748405535afeaa06c576293610a48000faaa954524bc93a290dc6, 0x1303d8f321a12ec85849a1660be58cdf53e103af51861329d06330a27c86d8831205786f0725f2a775ae92ba400800005a7b50aa8085e40cf3a040521b8971b0294954d491545384a177d830981ec7990d097642c24d0b30, 0x1c0efc80000555486e35c4b96acae1d11a0b3c974aba5a0b06c5dd2a357595da4d00169ed42aaa4371ae25c3c0972d595f89d136d5fa00a23416792e9574b42c5dd2a357595da0000169ed42aaa4371b024e8c0b86aefb06, 0x64e7985799f5ef79cf60000fb69ed42aabc97e2744dba4371b02a0049b86aefb061303d8f321a12ec24d0b305f2c66fa9f081d7a84f1ac30c2653a0c6914c289f2173f6c418902bc378392fa247da27f051ec2011e2428b2]
private def sub_c_0_1 : List Nat := [0x4be968878f61343c8688da81cc657d985294c81cd0fb40126d31c792ec744fd81b6721619f9b9882efc5d100000c18c2b209b614132c792ec744fd81b67e6e620bbf174800005ddb822e85d000b6f2e0fd80002a5d8bb000, 0x73582afd07f136f8808000bbabf84d89b001776d887f0fe000573a93720003e8802934a2d3da8554042f20679d14d26d866a4371805605201612e55594727b17d5e7434c9538b06308c058261abd16f58e3123434918610d, 0x5bcb430a5b2b576b15d86700170b02d84b948e57d21a3096f58e25f49c96a548660001f6d3da8554042f2521b8c200330679b73a0a4d28201539265ca5f579d0d32560cc058231234243c7b09a1e43697d954372420a3bc9, 0x54f82040000020c767251ea4c02ad3da80cc19d50d38c3577d830981ec7990d097642c24d0b305f2c66fa8c630cc398531043654c15880000c768f5c4b8772ee35a7b5019e9c2b2c09416869db5d2aba88867000b5a82cf2, 0x5ad5acdcd5937e421403c93b66b500000029158ed800b82a4ca4800a0251d5cd4ea64add6856bb40b38a3800b4f6a19556d56eb42a7505c3451c005a7b50b7311594c4aca96dab7a6a4000001001569ed431d101506742ae, 0xbce86992b06308c05825e8b7a490d0b0c21ac3d8c900c10bb9758f2b2851d0032aadaadc36d303566fe91e0c3e0dc9c65f03af5661d1a22000010d30660868587afbbcec9580b1215f6a2d3812572526a7538a64adc6c954, 0xae4802efb061303d9941e643425da33305f303af80bb1332153a200001789821a161ebec92df90b9824de38c868749000000fa748e9000b21635681470016a2d3d26024040404f958b482e34f09bb4d005541473880f62fa, 0x49d2a48000002002ad3da8a4c048404dd9e13e56290057188aca20057353a9c2b75ad5aec2217b1d63567080000b016fd1842e002d45a70253c26eab8c453e562e07a417199556d56e1b6a71475814615da3d9cb390d5de2, 0x1017fe6e81202139805100abcb29002f75f57d457986bd27998509965e445849a127cc106331013054c4b82b436890005c2c0a86992b06308c05825bd638490d0a5f49c2c656a0000170b02a39c40be90d184b7ac712fa5a, 0x602c4887ac59daba5655360258919524da06b4832d9049800187afb1ed3df112db1dc5b69abacaa457a7c24d001376d42caa6d713125cbb869316b2a1a0a1956f215498002d3da8a715fd59604654b8d6dd03498002d45a7, 0x49a002af612498000405ffc49374085a7b50b15654eda6cba526065a07897115940ca000405ff9bb6a16553602169c092c59ef89032da05c6b469acf8aa419400080bff376d45a7021481265ca5f48698330434238af3b25, 0x4fc002d06045cb4e13f0005e8bd6d0250000c767bac5abd3ed1260855c9340055e9f6a9d120001017fc085a7b51374092240ca93281d0c5d35a926ab4a9d4c15b2d1adb681698650016a2d3812ad4caab5ab65a34cad02d3, 0xc381640001256cca96dab4c1737149800550b596f5054fc0000806563a202ffda7b509fa94536024165570590009400806563a9fac22a75c94693f0000201958ea50a0347ae25c610169ed45cbb869f971d35afead16b32a, 0xa6b5fd5a2a8654ada75ce70cc19c05000b5169c0806563a1653f080bfe02926812a50a9a91a935514e175800a1d42974a7e000202ffda8b4e0280806549a04a9405963b47ae25c655ca9ec25cbb868553f538afea9949e04, 0xca0016d32a63b47ae2528a0b435710595d345ad651155c196e1867100b7c32800b096156c08000160ec12e60ce0010ae1457e194002de5995642c800014b9973d7f020002d3da8014040405ff0cac7526812a501653f2eb, 0xa4852868b9a0ca00180b1221f71b0d1f0372420a2bc97dd7e9938001b0a846c000a6ac768f065a154053f2e95c4abaca2eb5aca868286500019ec2e085d60018ece4a3c04a942da654adf0582f0caa8433880c10401574e8, 0x64e002bfd3501569ed40651b17918eaaa0ca0026dcee5b4ad1950d80015fe9a81001569ed4012a517fc32aaabc9486740d80cf61575e205f579d0d32560c61180b04bd16f5891a1618434878f661e368793195f6614aa327, 0x6feadd9538aad4e4962dfd726002b5594594b5975b92000ba55c4eda5eb15c5000b4f6a278503a1894174d8dad4b49bf800a514d96556a5d2bba86363000b69952f0684d20005e25601df01ddf1ecca076b48684002ffd52, 0xb4f4d46c2a5726aaa9234802019593ba5752ba6b32c59fc19ec2aeb5dd40d282d3b154756fbaf001445c93a90013767860756eb1595566ab94ad5cae99d7650802d6b0ae940057f0156a2d3d351b0a9432810a46c9da4363, 0x1f47de0a690e8846b930004384688d0003eefd3e7690002d81562ac0016d2e95dd64575ad664e00032d7fa6a040055a7b5036152b9355549193b4874aea574d91accb167f3af5ad41569d03c0ebba9b0d80015fc055a8, 0xafe1946c0129bb3c2ffab7654b695cb27b28b5833d85ab35d975a39c40beaf3a1a64ac18c23016097a2deb1c6246858610d4be969878d91e4c657d9852a8c80dc93721055a4dbc9262e4ea85532001940060a72704450b93, 0x1ed77de61bf700f7c0006d0d80bde6000572acac9baf5d2b62ca3c700164ecaae975e0029151f554ea4004dca4ea8dd10000214a03280ab4f6a151b2c54aac69c4f056eae5950d8001782dd8720e40000800ab5169f02d35, 0x75353952ab1b8c27a783c7342ca87b30f5b177d7d9c624af7ef33145ee31ef3a1a64a9d53398433ec06f4de8b7ac71893194be6159038aad4b1695dfd5553a6e124e9a53189ba4083b2a48dc42000ae1c54e9554e28001a1, 0xae6070001a161ebee94125bccbdef3b25602c48aa31418e868c25e963267c6cd597003fb04b9411876a2b0f27b2068ea35890a000d0b0f5f6496bbc3d36f1580019e11823000010a517fc050650e56a2d3e05546361d132c, 0x30ac9580b122a843c6c8f6bfe042d3da81fd826453a37f02e8ea4aa9709d65e8db1e55de45000bba36c6d800b5169f02bba2106e65e800b6f2f65c00002a5e25500037e1b417c8a0016ec0e81c03a0017edb3b6b6d80e01e, 0x1b6fddd1df00d80be5f0000fa24c4980021c24c4980061ebeef3b25602c48aa0c7434612f4b1933e364085a83a92a9dc0ba84a9d65e8f21b75de5e800b664688d00060868587afb24b7997bde743467c0eb1418e612f4b19, 0x38c6847b30f1b2bec92de6628bdc63de7434c94c219f6037a6f4312632c308795430ac824281d9150e88d1da97ad640d4be798f626a8ba7ef2113a84637255e95957001776d88879aa002dbbd87b00007b0931e4feabb956, 0x9142207002f97b4056c2066541e178b951b0002f05b50f01e000065014b81685a097a000c221a3cccc0c330a132444d0b0413025d0db9469f356450000fcd3da780033c3a07400002156405067a517fc32872b5169f02b04, 0xb5136de615778eca96c5015c12f6d002f9e4b895d5aab5ab7eb0ac5ad2ba6872aaa3d86aef8f61d0381a7cbe00171a70157000042acd28bfe02832872b4f6a0abddf60c2607b0e83cc8684bb305f26198521b1b136de634f, 0x654b6152ba2bfe1cb0289e3423d987ddf5f671892de6628bdc63de7434c953aa6730867d80de9bd16f58e31263297cc2b207bf5a962d2bbfaaaa74dc249d34a631374810765491ba720006c54e01419c08528bfe194395a7, 0x5ad37d954bd5b14046c0000214a2ffc422ae194055a7b50f1f0232a5c0b6280cbe0000429406501569ed40671b12f951b2c5633c1d4d39570bba74e085554a67cac51b00003280ab5169c6c54e0214a25f2a3658ac6782b9, 0x9f8b46d0604a36b4ee1d610ceb7dbf800b2365174cbe000b61952b25e2ebe5e800b5169c6c0120ca02a6dcee5b0ca95b2daa71108005a7b511086c51ea42aa86c0000214a2ffc429b63603280ab4f6a2e25c3b972fa9c2a1, 0x5ef79d92b0162443cb695e7594e40019e1c2384005a8b4e02832c42546ea6e332c54b4e25e8d802404174d6658adfd77536bfeae297b7f0016a2d38d802402832c42546ea6e332c54b4e25ed6658b71158d036fe9415558a, 0x62079997a99aad554a9a500015bab8ac51b00016f00abdd66accdb2020002d45a7014040328d802510951b2c752a9558dc6a712f65f2b2654dfeb52caa6d4e681a505a56340500056f3704f1a11ecc3c770e1bbebec92de6, 0x2a779d0d28b536a02f619f60c611bf985bd07698648bbe0040005b7984dfc00304bbec184c0f63cc8684bb21632c25982f918c6194cb0e614c410d95305654c002fa5ef7a44c91134231857986614c104c0974360ad8493e, 0xa9c611865e8a9c00145a0dbdb03a6154e000a6138c86984002d35a36592f842af175ed0a21000a3d48555085000b78082d6b973fee2010000c216f4f210a028085ee5e769ad1d99b31815712d0a4c3615f2bca6b55aaaa50, 0x6322c0580000214156b5cbb893b2f180a884b126fd4eae000194b153cb5397bde66097a84c31212f86cb7ded81cfeaa70005eebeaf48992226858209812ec249f5ea624834b3bfa7f4002d81672ce002d816f2de002f3a1a, 0x30a5ce7e9fc9064b45d39d2537be4a3c22686fe00da00002b8cebc27840005739d73a0016d2b690f608005e7434612f430c5017c241d7f001646c9af13c80018b0b0162260d0b041600018a8b0616790580006117a89e9a1, 0x64068587cecb514216eab99bb4d9792ee5936967e9fabc47b6418864f31980dcbfb50002dbcbf97e002d89fa3f400194b1562c0aac8a5d476c4af55ec3433b15831dbc941d22db91a4842d05a8000ca584315bd6c4af55ec, 0x4ec9d80032962b7aef3b12bd57b10d184bd067c44e093aeed650def22104252122b5400194b15610c581521a3097a6f3b1227b4216eab952f3769b2c95da9e6b9d749a894d3c800652c5584312bd57b0cf9df60c616c1506, 0xca58b02a610c56b8010a0ab5ae5dc49d93fef1de7434a2d38b1260c612f55e83437b18618541b0399057fb0564683594476976d44864f2ac18ede4a393f522db91a56aa4192d1749d9ce929928a46d25a25e49e4005c1, 0x640a494dc94b48995490005b4bb29a2b6bdc0016eab95df4daea80062c0a9842f715e79997a3b4bb6a14a51ea42916dca6a9297200002a62cc212ea3b63b792dca455ee2bd351e6928cbd4a5a8001656ca2ea5b4ada9a582, 0xc581532962b5c0085055ad72ee24ecbc7756a75eeb27422ca5064769755831dbc96a122db9bce86945a71624c18c25eabd0686f630c1a461506c0e640a4a43212b407f94048342400194b15610869835e76257aaf6185, 0xa0d78d8209812f039069865f57a585183a6953039ba25677c69fe15036b5e3899370a0f4124ac424002dbcac9580017edb3048090005bb07a0f4005ba028e15c2800b68bf8c9993000054e69cd001676d0a3d4c32714ea92, 0x81d60ae45085baae578cdda6d41964aed9df78994212bef199fe5f168a0e04fc71424002dd838070000f282a62c2c1092795ee04282ad63c82bcf332fae16094a23b4bb72ee25c8a10b755cd365dca4a6eac9bcc735792f1, 0xb9179d0d28bafec49830b62557a8da9a195834ad0000bd6e6de05ef9580016eaeda6ca4800556aaaacd3c8003cac218ab2916004282ad63c95c2e5de3b889e57bafa15e61af3111bd2c12f530abbe2618918312f86cb3a0d, 0xae172ee24ffbc754a8fd1ca4941d5e2b4525422e45e7434c49831842e77a8dade83437b1860d230a836d00423ea7da5615229d016d0000b627d8fb000652c55094df0214156b1e4ae172ee24ecbc6b0aa951fa4941d49508, 0x5e2b695a245a1141ee42adbce86940536624c18c25ea27a528dade96237b036ad530ade9901bf31e3fa6a40a269680003156117a6f42fabce86988b0c60d7aaf618551e835405f0916c440032962a04282ad63c88493cac2, 0x5ab4229a5c85d4b1af3d076257a8a51a11a5754aa0d9737754003160549751dd2854ea9aa0d5f5674b529a32943754005b3b708c91900062c0a994b0862b7ac085055ac791092794bb37eb85cbb893b0322c2b4141a8f521, 0x1e83d00008316d5fefc000652c56f58b06257a8d0b0fbd8adcaa0d957f2b1cd9b03697be193b6788788478ad8ed7d4005dd5fc2b45680033c23c4780015c675e23c4000c581532962a7913ccdfa0d47a90cdb5e2b6922db9, 0x3c89e52ea3b9bf3b27fde3b90ac18ede4bce86945d1ca0e916dcb1233e612f55e83437b1860d241b7d5495f88657bdcd952820e8456c320002b9d0ba10010c9e04320002c1879b03690c9db3c43c423c568f48ed0c80019e, 0x7505507e91685f834000151fa3f40019e19c3380019e1022040032962ac4af55ec130614d08f62e6f007dcaa73651b01bfdc080003ee03c0600189ba8c06001492b7bfe0018b02a652c56f5810a0ab5ae5dc4ae084ad05d5, 0xbff41ef12ab9bf3b2f1b122e77a8d0de6bd83d97b89830a86945b0a33f7a18620dbf17e70208119d83709ba8240f700d1d46a97e0003153cb7a8d08f62a83f48b42f7b888709800b6ef71ee00062a796f51a11ec5cc89946, 0x214156b1e4ae172ee24ec4ba9e6d05d586542178dffa0eaae9a0735477e2f39742ce574b72f75f579af4b04bd42604ba0dbe1001ad86c06b06a19000b760d41a800652c54f2810a0ab5ae5dc4ae084ad05d53c89e619508, 0x9ff5c109432b2b426ca2f15b4baa845345693aaab55556093a8f245bab79d0d3123097a8a55e834302469150743040568100016c0a8150000c581524eb84bdc57da03cc9c997dd50014868f044b400018b02a3cac55094df, 0x17e2ffaa2c08002c25855c17fc005810cf7e0002ae54f5f5702e7b0f73c002afa46c7e195c4b875c1744f2596b12acdcd00170ee6dcfae0002193235510c8002a654ec8ec28108640018ab29054c58085055ad72ee25e3, 0xa23416792d7596b1168596ab33b96e5deb9a00157dd063573709e04b877127fae8a0b3c9622d0adf734005d0b9abcd57aaeb3d6b57a5cfc08042e1dc49feba282cf2597786942b0c1b4d17058654561f09800584b0e7560d, 0xa6d61b06ae0a4d89c00613b875c2fc5ffc08ba30bb1f55343682cf25aeb42cbceec4577b0e800bc8c755161700179290dc455370eb85f8bfeba288d059e4b5d685969dcbc2ef61300174157dcdbc9486e25c3ae17e2ffae8, 0xa50ab4052af5973cb15800054c5929e2a000a7ef3a1ac4ec199062930b7b14f80062b7ab14800652c4b138005eecbc57a9f53e0018429f53e0018fe045e941679010bc2b4158627b0eb82932bc57d3aaf0800c0804153aa2, 0xc54aa154000c54a5632000c54b9e310017ac9712e000c218b02a5629ae8f5219269171800053f8a91926a50324f178006109a9350005797ed61e2cc5b8b80002a62d55aaaa4ec5a0018b02aa3d48522db993d8b000536, 0xc6c002f58f81f00007b0d27a18d4005b77a0f40005b50b616c0007e72ce58003084d78d00029f562c7d8bdb95895ba79ace5915ca7a232c550cb15e2ea68b8293e2f5ef79f1862725d8c714e322a901cd0e061ec349cd633, 0x7355248b6380000a9256380017aef7def0006784a8950001f9cc398001782da87a0f4002de2f2636c10e71cc7118dc002b19b6b39865edc4f8a4d08d261f812dcae0a4f5815454e0e68369b3962a83642dc12c6b8280d0f8, 0xbd2c18e719fc68a6158b17b72c6d7a636a698dc3d398710254f119a76f256f79a8c7127a03915c735284a80027a4b0aa4d2c720018ab082584b00030862a4f49e800bd64548a800bcf89f149a11a43db18a1a33f81b1c635, 0x2980017f24648c0017a31a586ad6e65deb980014fab163ec5edca32c558bd7bde7c6189d3e92ec526847b0d212aaf317536334b3a79bd3174254005b77a6f4c005279b8a98cd000bce868c25e86197b713e2934234987dec, 0x49628de98c4814465d524b000c54b440a000c58518a3000438518a300179f13e2934234987a1a3097a1865e927b8d158ace9b6af18bd36864aa29527181d19a63300c158192324b0b63e19c94cbdf02a0695c496002d814c, 0xb8978e7fae8b9b78719ab163ec5edcb1a12b5ceb4ace9b73bae65365514a95f24b5ef722c823dc6c92c0029fc5c9a94ec95c6c0018b02a4c38b800536550a9ec3ae059cac6dcde743589cc219fc638a6f41a16183d8695ed, 0xbe97bde9132444d08c615e6198530413025d0d82b6124f9881e665e94d19613c3a0011ca8c4b526709800578afaa1dcd001742e6e13c3b712f1b1f9feba2f0ab1c6692eba2ce9b73bae6536550a9eb0a4b00174309e1d, 0x5d1416792c45a15baabd715c0b8ae6e33bce86b13b06c7336f149cec09899bbe3abf292c00522a48aa71d000434c1a82cf25a0bd281d23a1ab5f114eebc58e2fce3900179f13e29434c198d9ce6ef8e00029f5ef87540e33, 0xc7a00281cdd9f2bbae02c3555556822bbc780017a2bc9b773681cdd5deadd9563b000ac158b2cb9a002cd2f3b4569596aafa06bbd76b2a65a002cd2f3b4569596b2c5deab681b2d000c6d7a5d0497452e22a9b875c2fc5ff, 0x5378fa9b1032f864cd10da690f031f00002a40c81800652c558421a60c615905e76245cee1538c7b2614dd361b4e6c7dbc87802f8bb44c7e23ff1f000bd63fc7f56e1fe002eedc117c2f8000ae33af21e4000bd64ac5b39b, 0xbce86abb9a1bd8c49832af53661596498640344a512b16ce6f20000b9b36e77581c7e936e0556554ada74aa6c5790000066b038fc0032962ac22e31115ef79d0d0f6bbec12f61856403458914ac7b55ae149802150e9c2a6, 0x930a6d5680ac800018b02a61137c88af7bce868c25e8618362f8280b9b3b842e054bf55b1f63f0ce402c2e40c838f8002da5b0cab2080062c0a994b0862b7aee6885b8d3b86c6054bf901734bda714ab16d564a0b10a9dc2, 0xa4ef300921a3097a4a99a118ec1aace3f5001ca66b803239040001534a6940032962ac22e6885b8c4457bde74343daefb04bd8615900d162452b1ecdbc7cb0b204eb554aba7bd3658aa9e94e3e000c5815308c0a97ee1200, 0x4bf81716c980249410d3062a7904dfe42b078fc8058534a1c9efe4100137c081a2a70f213d8be8999080030862c0aaaad56b8497f02e2d9309410d184bd254cd08c760d37e939a5c820429c3c84f62fa66c4c32390400308, 0x5e8b2962e3ba6ab829363c55ecb15363ea50b0f1d80062c0a994b15b9a216e36054bf8b6ab250aaa54ee15e7434686f631260c3471f185294c831ee40930369cd8fb781904cd2a637f50f212e7c7f8f800316055556ab5c2, 0xa60b815dd34aaab0f21800634bd125d9a5e7696d132dc76b3817ad0c82abd575cd020cb282d1da4390977dc65c16269a2b25798fb20800b0d61d6fe420015d6bb2e0c820017a63bc8140d77622ad58ec002aeb9b3ef20000, 0x17015c6430000a98b25ac82000052f25db8ed6e580afab9f1e000b2f65712e3b000bd18d24bb34bced2da265b8ec09641a0737721aef58aca95bd35c78b829a24b0018ed6702f5a004979af4a0737577aee6556415bd35, 0x2583ee4bbc95147222d6490000522d45a0016d0e41c8000678788f1000c54b8648000bdf22e46c8e00184274c8c0017d2f7bd2264889a118c2bcc330a6082604ba1b056c249f3103cccbd1ca8c4b525f22800c86ae2a6644, 0x5a192d59538a62b895e534c980016a2d5ad992c002dfb4202976af2c8965f24ab259cb429c5315c4af29a64a000a7d6fda1c828e4052f2b4b65d59538a9eb8a932bcbf78b723de743452713b0615f8a7241ce342368789b9, 0x5d0bbecd64f000ab576cefc98002e35e300b70c02800496029795a5ba0bd18d514a0771ae263c5db70eb85f8bfe8e720adfb4392a6eac9c9993559538a9eb8b27526579928000b03cb55716dc295793800597b2cb5f26800, 0x59c01525dc3b88c7e91652a20ac6774dbb9994c002b25ad4e329000496029795a5ba0017252edc98b271e651a516572265100092c0564ac98b25672ed5e4bd31e528c8965f116509dd7e2ffe17ca20016b64f5654e328000, 0x56caca871e45af94c002f259373e945cf00092c0564a55b3bd64ace5e9946c4af2b4b74002b1aca77e2ffe17c9b36d5960da719256baa8ca9924005ffbf19051ccef59d5a285e049f68cb154afca8000f28b095f2bc004ef, 0x92a4f7245e9bd195a6442149f95c002fe49e93c005eb275958005f8bff85d6fceeb42b39684dc5794d1702e2ac19540024b01592956af2b4b74277ace593926945cfbc948a924dbb88aa2e1d38b017e329e4dc9200290dc6, 0xc2f9672b800a3d48551659000a7c052ad5e5696c055f020b8ad0e2e47ab371b5735eea02f3a1ac6989cc249527b922f4de8cad32210a4fcb00014f80a55abcad2d86ab6041715a1c5c8f566e36ae8bdd405e74358d313984, 0x14bd18d514a073e6e32ed5dcaab1db2ab2b412ae6505bf7ff248004960297931ab4b743252adca3926ef655b877118fd22caeb3ae7cee56204306d80a4ca8970586b9e0018f80a55b4898bdb95e53727a2bca68b832be58, 0x9e149ae02c25875569c651b0219b2a800a4d70161ac2aaa54c6c65005f37d58d0357ab0168dacb5eb7b288003423d987ddf5f6496f33145ee31ef3a1a516a10c25e9bd0c658618541b7c245e50000bb9c5e4a000b156524b, 0xcb8b5b2d8009dd96d582a3a0797160aa5a0b96c00586b0f8232e0009dccb32dab19e196c002c39dccb158d0358396974d66a18b155552f9f8b0168d1bcb6002b55905a5968002c9594e8817abf584b4e97daf581960005cd, 0x248b15552d16184358a4fc7440bef840e6335494218590996c004eeb9b40e7800acab9632dae65cf4e2c3ac15c96bd68abf745960004ee97d96e9c2a59becb1582a39e140d75ad35ad4172d8009dd2fb2dab2b8cea551aeb, 0xa0ab5833adfb156b97a3630003629c586c40beaf3a1a4e2a0183184bd16f58610dbe10398cc8430b974006589dd737125039e0361732e75c34e2c3587c40b917d58db5979d0d3254e2ba55d306308c06b350cb5ec12f45bd, 0x10c284c79d4106cf5dc01d8c4002da5b12ea5d4003040c86d5b8e5f00002968ac9a6d96ed7dad5caaea9c65e000b916955ecb60032c4eeb9b89281cf097c02b2dd366c6b25652aa7440beb54fcaa4b4d74aa3abf97552d1d, 0x34226488e62000b8f2ddafcc20032c363a4d3baa93a9659737125039e03625f02f5a718ae52a1a70acb2d2e9acd43162aaa9f99800060c0c954b121ec5f579d0d2804cec18c230436b97ef45bd342628bab0c21ac3e314c8, 0x21c3d47a8000153bae6cf0a0796312363cbc0bf302d3a4f37155e61a6cb2aaf530cc4beaf3a1a64ac1980b0462468487b0f1e4becb8663b5f6b96fabba7ed8c0030f5f63d97a0f42e4ecb31800bd3880c253f3cc868a9b30, 0x14e29c000ae762ec400320a02bd57a5ae308c72d7dbd4c37a51e90b2752766609b310edf2c17d20b1fdfa29122542b2c000b6644889000b696c4be97d000f0e238bfcb0002eedc117e2fc005b45fc620c400060a42c85800, 0x427988001a11ed77d87afb24ac5063de65ee868c25e9632616f3b25602c4887dcda02bd57a5ae6396bedea614bf7a1860f597d8140532c753409359f0cb1084b5e6029284e3fe580016c509a13000ec60f8a7cc0002eeafe, 0x2164ea4e937856e7c473f42ec745db90b001776d888e11c0009994c20b0ac8f32a9aeac9234178560010d1846396f52fde7bd0c3192b016257365f00a842e85359f0cc44ccb5c7f65484f31000b6170499933000c33303f4, 0x3cc8684bb21632c25982f918c6194ca9d61cc298821b05697d30c9d216000d0b0f5f6496f32f7bcec9580b12cb052868a1a1ed77d8a0c73097a58c98564043ee6d015eabd2d731cb5f6f530a5fbd067c7aa3d97d816e3662, 0x7c6284c7bb545c0003f3536a6002d9a2e45c002dd3666cc002d9921242002782ad55d4127e2e958b5a32c000b8d6bed6ad057537e9c2a15c572a6b80047aa764ec2b00173442d01c0abd17adafb5c8f485b04bbec184c0f6, 0x5a08132c4b645caaa852e9b20aca9c2d6b957fc33e2045c001823064347997cddf1ecc26f530d243960178986323184bb3030cc290d82b61cc4a785cd10b4113f51d5d27c0a5d686ccb151701805a1627e5726a66b0ae8ce, 0x3cccc04c31918cc398914b12eac90996ca70fc16b2a82bb56590800b605b0b6000608c190d1e66606197cddf1ecc244c31918cc398809761486c15a5f642a6492b630253c085dcd10b71a80cbec0a02a15cd7636b3ae702f, 0x30cbe58731012ec290d82b4bf816e6a2eb16ba6872ae96caa842dc6a02f325f00a636b3ae702f5a08128c9f0642ca8a39e38ee24da98756a4e54473210016ec3a8750001f4f19e30016e0f19e3000c12ef8f66137a98321a, 0x33c2704e000b9a21550aa8bff822c1b52000aea9c2e25bd729908005fc92524800608c18f3098632d8c094f021773442dc6a028bad5b21b5caea9c2e25bd729170006c604a7810b608c18f309863231aef8f66124950d330, 0xc3d5a162e620008b98209812ec190d1e65f2cc0c330a43777c7b309bd4c646330e624d8c094f021773442dc6a02f32c5dab5d22b4ce249a1caa957321a336b8a5b1b59c0bd02352a7103b0de1cbe5020d602e138cf190800, 0x253c2e6885a032f805304bbec184c0f63cc8684bb19612cc17c8c6bd46198730a620c490d82b45cc8530cd759c0bf2c2d0cc54e1a95055ad72aff867c408b8000129e17368082f5a0216e34be56503b0dd0528e7c0a5ae9, 0x6257a1b18129e042ee6885a02f325f00a61d6bd308e955aab8b832ca1d08550aa85d360eb42df2cab14add846d81ccad8000253c2e688559cc39a92a1551962ffd835bec380032ca0aab56b0e9bff47553e08b06c3800363, 0x56541535a1a1ed77c63984bd2c64c2b206396f52fde764ac05895e8217814055af47a98474aad55c5c2874215d24eab449d998b153b9889f8594df93a000052229650008b8d0b0f5f6496f32f74346118e5bd4bf79d92b01, 0xa50b08b8000b9a216e30e9b5aaea9c4df5c4b7954584b03820ad80045c6847b5df6c604a785cd10b71a80cbe2b74e159505c34b0e9413a59caf293cdc54c4e8003630253c1171a161ebec92b14bccbde5f5cd10b718add38, 0x2b6001572adc813f16717000092c0531a594b1724aaeb9aab72513aad177974d0f2b6001171a11ed77db18129e042ee6885a020289d2d005eb196715b55aab99650ea36ba6b42c59bcaecb82bec344e800538aaab8954534, 0x55cab70bd04c94b5d872ce9f9371652bcad13a2a4232c54c86e14a761c0018b02a49cc84002aebf17ff0be4a014ab6924ee9f777965596ca8ac95453861c0028a2ae55b488b80004960297a15b2e140d76aeec455aeb52ce, 0x9ae001875bc6a71140019e1e0c380024b014bd18d2f2b9e56ed15d000a5c2e25c3ae17e2ffadf473905875035dabbb1dd04c09116b5aca9f28cb154af2b60017a503c44b3964d6a9f28cb154af88a002fc5ffc828e4052f2, 0xbf17ff20a39ae140c02a4b6373767ca32c558ce57de7434b731ddcf5b789d83184c44adf1ce29bd149cd0dec618b39879f09dd8331c38e314806366390002c23646c0001f9c738e00193f12dcf000c6d7a637bbe3dae7445, 0x59d88b20a3958a8cb15633bcf90313e3bc9b8c714e49a6cac8d0d4b1ec387252bc2a8365d1e4f00155b16dc294f928003152bd924005e7434c9583301608c48d090f1ecc3c710ee5f65b4af3acc800017a15b42b452e25c3, 0x3077384be0ecca7c06638e6a6866c816e426fd5ab0754320018a96e2dc002ee8cc1980018daf4cb0bdf3166460977ee7328ccb9980007e69399400308223990001e5bcd988005e25e886b1c306bf39600060cbc548f2a000, 0x14c6d674eec9f59b2a666a46866f3a1ac818e133e2760c6132698a27a73af494999465b33b87c9e002dd01470ee1c0002a07399c002fd0720e4005b45fc658cb0005e940d8daf75f42bf3166430d7a58262961577c4c627, 0x39c67d8daf4c70e38d39e271086412e680016ec12825000796202190016d0d39a7000bd281e54ccd3be91cdc9f08655e2b7c5579d0d6384cf4db13b063086296d93dc6f7a664534508a96b018a000c2142284000bd281e22, 0x7105ff350000b53bf348756df9ac003296dedbc005ba6dedbc005eb242484001e58690d00029fc52684d398871124c2d04825d3bf348ee0eacdf3500062a5b7348005fa12024000b761682d000bcf89f149a161f7b10d306, 0x2ea628002f4a0749d5be4d9debc72c50ac9e0016faf4a0602b1164f3153b96ad734658ab19de7c4f8a4d08e2cd53ca6fab2314002f3e27c5268587a1a3097a1865ec60c738cfaf4a06c6d339f0cd00633543424278b35b98, 0xcd0001672d0ae9960002f4a0784321ad7c734d1672e0c9f93c00639c455ab1c800c86ae297e39000bd0ada15a29712e1dffbf15c281805b3492c0531ac726296e610c86b5f0400bc6686983637a68b8327ace9b79531c668, 0xb877fd8d5f85bf5c281805b3492c0531bbce86b13b063098a4e7637bd0686f630c61f93f1156a59d962fa56bae55d2c84dd56e1b6f85cfa4f373340560b4e51c420c300e62e780002a600c0000b761582b0005e98e334175, 0xbd0ada15a29712e1dff6357e16fd70a060152598ab9ebeb1064fc20ae16be3959d8869865456f99a7798a00142b10af1c9b884002f4a0788ab52cecb17d2b5d909baadd59530c5b52ee1647c9e000c52f42b68568a5c4, 0x53f7097be454e59b0005cfc219ac002f42b68552580a63545281dc4b877e2ffadf31581282610c86ae2e7e6ac4d99a924e954aade9c64d57262800534a4d93d55ac656f3bf35000a6949955ac69b993c0038b571702745cf]
private def sub_c_0_2 : List Nat := [0x9e54156867000185d6fd04cd79669b66e565936ef13a9dd5296719a5793a190e6c434c1b0d4f2a0ab433780053f85f20a39a70aa2924eb9bf475684db5798b6aadc2cd979f36e2792f8a71963d34234737000610a3f36800, 0x17ac8911200189f149a11ed8c5cd3ee1997e9e49b9ce59cc005ebce39c80010820f69338800b616d08390700136d67659565936ef13ace18698309843425ef61f081d8a713e0e2ab87b1980c6439b00600062a554aa800, 0x72e720f1388432097398000fce5dcb80053f9bf0badfa099ad6be59014bd15e4e80194e337608a96c86e166cbce86b13b063082bf1495439d8def41a1bd94d1860d930ab8a8ea673e19cef79128947ed382700000522544a, 0xbcf89f14dec30a68587984bd0c3318e594ce7c33a64dcea5f503b867281bf3b0008fefd099e75000869835e7c4f8a6f61853097a1861494271ff3a000bcf89f149a161e868c25e86197b1831ce33ec6d7a5dec9a84c3c386, 0xc4e25cb615d4277c20100b00185f37ce8b809c0006175bf812822d7cd79bd3866e5860327400c00185c0531b5e99baab62daab9b2f3a1ac4ec18c21cebd0c3339cee59d49e6e531c64b416a86dab37c33b51dcdc0010d306, 0xc5389f322d728eb5436a042d884eacb952ba1bb33bea72828446b4fcdc0003e88d11a0017e86e0dc002ef673c9b5ad7be33cc55bab9b04c52263138972d857509df08059ac0000ba1577b39e4d5ef8cf31572ae8c1314898, 0x9b6b3805ad7cd79baf3a1ac4ec18c2631c538def41a1cdf4d1860f61a4364aa39a2538ca91e1a3e14e33a2e2b2002c003156104a4948009b74d1672e0a4f9bc0066eae75d319e6e000bdf3130413025d7d5e915e61985183, 0xbe19d9cae3d73617a668fb31e2859ee6e000bf42f05e0014d86d0f69c970b1aa22cd6f70556770017757f0aa154000f28b09679ac005b84448880000abbd9cf26ab2a96c87362700000330be595be0297a27054f4db045c0, 0x1402f372d7a159cd382fac4002c0061701541153e084e142b3766e000a7e822a7a6d85f20a39636bd2772cecdd79d0d62760c6131493d39d8def4de8342c31878d21b59dd5e2c3a4f37316d55a638c8a3ad50da84eaca80, 0x29e00277b9f7e829cf59e89a91d527bf40002c23ac750009c30bab79b955b16e6cbcf89f18e29cd38c8d08f61a43b9cfe6e0009c2772cecb3936c8147ce0adf2c573a638cd61e1a434c1b2c0005e2bc326a700000330badf, 0x9dcb3a77d36bce868a4e273098c714e32bd0685860f61a484dfa2bc2a8365cd3f4000869835e7c4f8a6f6185342c3c7b184bd17a49ee31a6d3ba93d31aad8b56a8daab2a01fa14f2d505cdc8aa7e8002d816a2d40018a94f, 0xb9aac6be0107e800005df8b87710065cd5635f00800b00021690d7b54e030002dfc8385f2cdc4b875c00600b4e13ba852ce5af41153d36c119615954bcdd5adfa2f7c6798ab75736098a44c62712e5b8aea13be100805800, 0xbdae5b3c000054c595424516ccc42be77014abc2db96bdb69ad1aaacee0015685a72c600491ed67ef8afd677000678490920016d42b85700092d7a15b42a016cd31a31402effdc3b893ff293f410b486bdd7cbc2aa337000, 0x49d7095426b29434a4912b08d9def1dcbb86b5b158da66215f3c2ad0b4e58c0092708d30e08e3cf201ae834c000b78e18e579b9e4000ae33af35e6800bba39472800b6870ce1800bba38c718000fce11c20000155195785b, 0xc5894f3c0002b662925af442a016cd31a0177fee1dc49ff94a90de15514d842b1f57970161dcca973b9a62ce9b99dc001e56520a98b30862b7ac082a1a4347adca456245cef55ec130615855e8618836f32f7434c80d0b0f, 0xcee001948fa1f400015619cf6002ffa0dc52685878f6c6336e9a66fa90b38399541b294dcd019b859e1b567a000ca5b536a0016e9b536a0017aca0e780000a98b678ae95cd19253c5894c00316054b5436b94be0766b7572, 0xb74051bf37e0004540cdc21f59e80031529652c003152e85d00015b31492d7a21500b6698d00bbff70ee24ffca5486f0aa8a6c2173731f01589f18e293437b06909830b8dd855e86199de9a66fa919e83995464382b3d8fa, 0x296bdd7d662cc97a5825dfb9d1161767dc364b2a584422a5d0000af62f022fde7c0899f4003084e79f00060a85caf161e2d85c0017d5ffcdf0bb0ac2e000bdf31304a436e69a5480e77573d37e85c68e17000b6f0ba17000, 0x3dc0003f882a439dc0007d1042080001538e71c00215a6d70d535c4a291140024b2b6bd2cd21500ac68c500bbfe040ba2b185c000c515b496bd10a805b34c6805dffb877127fe52a4378442e6e63e0298daa8a6d9def3974, 0x63ebdd7d5d515f988c35e96098a4e3b0a13189cc189729786e073efcef9fd8003d8e582b0337e662157400005fa1542a8001611ca390003dd9fac067f000bdd7d5e9132444d0b0413025c579866157b50b5a5cfc0003e9ee, 0xca5486f0b1f62e2173700a578b0d5f466a6d52a22e80bce86b1a271c4e6131493d8157a6f41a14953186960ac0c91990e812985460f9740017aca8951000da87c055d02000154e1a71601d4d4a4949c66324a0014dac3d21, 0x2e936f37e3559c5500d1d4abee69acacdcf156cc5000578b0eaa97400092c0515b9aebd10a805b34c68c500bbff70ee24ffca50ba9c5875c14d15f174a0aac40580049656d7a59a42a0158d18a0165d2c3d38bff70ee24ff, 0x5c56192566c9b785e8a668b8989b2a5c3c090b8002ce5a15812500001692c0515b9aebd18d580bff4debe8105ceb8839ae0542a969b5a1a28c7e90a3d5776e58be365ef79d0d62730867f18e29bd0686f630c1ec3486d20d, 0xbc20012580a2b735e9a2e0314bd18d23d5bf90afc5250201cd66aa154b4518fd219b76e58bacebe98dab95745ee1b6f3a1ac4e61314de8342c3187a0dbe0e52f0800496028adcd7a68b8005d4c314bd10ad9a634c855dda1, 0x2b735d7a215b34c6a9a2e085d78573d86c85685254dba5785e8a503b889c16e5c3ad541319e04cd1951250002b74d92580a9af4d17000ba986297a215b35786d0ae2b0c92a6dd2bc2f45281dc4c72ae2e1e33a099a302654, 0x2b6856cd00a85d4daf0d14a0771321dc3a097e30266cca99a217000c2eac6fc010bc2000c542ebc8a9e17000494af005a4bb42afb16d55a9e6297a15b42b66805514a077116e5c3a097e30266cca99a21700031402d2580a, 0x49692805da157d4e0c52f42b685402e68cdd7e2e1810b88aa27fb1fa2b4db295cca2a001252bcc5b55405a4ba9e6297a15bb3402b36270b139cf37000a2940ee2270b877e334000494af005a4bb42afb16d55a9f4e0c52f4, 0x85c002fc18a5beb9d2524b00161ec22e6494002c0d845be628005c0586b095dd552b60018d2f42b6854c524a016b7efc5c3b8945125d3654f7929080b001700ba2bb496001252bc01692ed0abe85d456772ce5a14c405800, 0x2f0000361a1cc57b187af713179d0d1bf308deaf4177618e42f8177000056d8db42f05dee34e1a3d4815817700144e90c32cd0002af55a59b73000215b8771289d14a430ca8a800b5ac69722df42b7e2e1dc4a2745290c32, 0x3aa754001e58710e0003053706e000304c5226313897c1c574f85f07e4fc80034b1ed77d821bf36ade9a5800342c12ef8e0bec5e1a5800a6f4a6a22aa5a4b163356e9ef3e2ae86c2eec104f5dfbec3d8701782ee0003f34b, 0x9f940950acd5699ce92d68a1caed74d37d02002ae5865b79cc000105519bc005a486547150977577496eb54059b39633224ac37d036b4bae4fc8d0e6ec0b696c02c82ee0007b30fbbec10dab7ac126e1c84383ab9b80007d, 0x4fda0400587ad14b55dd37a88ba549d0ed0200005d155c2bd6175ad63573167cddcd1712e1e14ba174ad2177d025dc0066fb0ea9a812db5c2b3f40ac6c175f68727e5d375ab42bb59b4a740800cdf61d5319ad03a0400524, 0x5774dea22aa79919a7c34b13d98af62f713179cdfe276f50287e1ad6d4e083766e0017ac7e0fc000c147e0fc00169294d615761b6eb52d9ca191a5d727e468737605b4b6016466e00161d6de8159b37a7e2bb58d82eeb57d, 0x85c5dd2518a5ce5dc0000bb5b455709779bb96d679770005dc05d155c2bd6175ad6359a337dc4b0f70ee5aa6c29742e951ca056933755e9dd98566aea5693de96d7d576aaa7497700161d6dda4b8cb8567e81cdcb36b452d, 0xa2a92e6ece6cd175b2ddd2a2970ee2681000c6805dad2b74d8bb977000c6805dad4965df372b156147289af5b88856e1977000c6a8aa4b9bb9a32da15a2970ee266e000b52fa2d559b5cf340005ccb9f2151500002ed6b1a, 0xd0590a89d02b88b6ee1e14ba0bcb425a5b4549274aaf5684e93f0006356b52595bd03a0a89d02d077115a5c3c29742e92f2d0975ad2da2bc89f93f00055cbcad2e8400144e72dc4bad70ee968300092f37aa6c85a080031a, 0xd020017863cd02ab5574dc59382e96cfb58ba04004dd9cc049652aa9f7a04002f0b9ad0a6ecdc5938f00031ab5a56d25d154fd8926ee68cb745281dc4ba570f1e614ba0cb53f0005dcb2b1156aba4002d6b1a4fcaed25e6f, 0xd0a0009d681d0200289cff6356b4ade244fd4a3345995e4b26d2da205f74a7d2cbaa44eb2963cb1f8f00031a0176b4ade242ee9fa94668c29741792c9b4b68817dd2594b2e8193a5eba05d7d8fca5a0c0015b5694c340abb, 0xcd1a04052e85e763e82e86d0f90a9aaa55693bb408005b0a8e776870014a33455e5bf5e69faaa57737b430002b74a3345d2adebc964d7458994ac7e81d0b3baa93a2abd5e56fe8100056e946685694c293abb5b14feaf2df, 0xa519a341dc3b893fe89d14a40bd56963cd03a22c7d05d135796fd3f577a2a77552a9b4c164e3c00056e94685568b26a6e8a00056e94668d0f90b44aa59dda240015ba519096b58fd0aad164d35d12003292e8d10000add28, 0xbf0b7ec298a2b65dd3f528cd15bd1ee2e101a1e77513d0349291d1cb72c5d7aca6d02000f28b094d298002a5d0358565578b00aa74080059602964ba27e518b315e95ee61150681000c21502a0000c6805dad2b7890bba7e, 0x543a040063c014ab564d02a3937158cee5698f0002af59747282cdf560ada7763c000c6805dad2b65dd3f528cd18931e5f8314b7ec2e81a0562151ceed0763d592daa714a965d88000af971538a54b2f41800c7802ed6b1a, 0x16abec451ca0aab70a5995d13feb85c4b1000157af5b1137e792efb12ac9745c600d620001770176b58d2d09b75bef22c4d09666c40000176b58d15b2ee9fa94668b118f15f683315a0557acb9be5dc0000aa70ab408513, 0x1d0d3f458000d81caf609837e719c068b00136f43aa5c85a28002f3a6945681cf05a59a165d2f9b6b015daa5a7f5856fe89000bce9a51ca0abbe81cf05a59a165d2f9fd36d602bb54739b40cfe001908085f8b0aa8b40800, 0xa073f80000bb5ac6ac44fe5eb45281aef65aaa7384f2adeb1196800b32cb596800b10c6805dad2eebce9a5159fda2577d8f5db66554d13a29a2b344dd9eab015bd4ca6abbb45ac4adb5cd66cfe0001c83668b60977c7b0e0, 0x2168b8d08f6bbe4eac5dab5d3439552aeb11466d72ce6a54e30d61c586af29452754c8b8005cd10b719682baa7137d712de551612c0e08b10002e25c6014bca9a2e2a719097adc3ae17e1592dfce16026daa3a0549176aae, 0x6eed48005ae45d2f8055cd2173ba8088559d71991d38c98d4a82e255ad7fec1e08646002e6885b8d6ba80b1b97cac995505b18bb574b52a1caab0e323a6d97161ae0c354d2efb0eb783dae7353646001b18129e173680885, 0xbaa847b3a9bbec10e75f96ee1740019e0ba17400015b6f6d6ddde00fd6ac2eaf83a0c0952d84542b7a915ae1a01ec79b490ba0026ea2ec0eb158daf497ccb282ab9a713ad6ead6571572ffd0ec418997d21a60cc10e75f9, 0xb0f8817d21a60cc10e75f96ee3cc004dd5e94615560758aa942e8f3572b0d95534a4cadd55ace9b8174000d05baca95badbaad5569390059d56879800ab81ec68000c10bca9a2c2b815548007b000a957a5185558998dd84, 0xbce868c25e86183daefd6ec104007552b7986fdc63721137c0d20f36040005719d7943cc003239bb6b91700a5e94615560758ad4ae7e260bb4e15cac3654adc79cdc9d2b3a95d265c161ac39000ba0018daf45574d170586, 0xbbebece31257bf7998a52b5ee31d3adc2bce86992a673097a6f45bd638c652f8b149c616636166409009bcb383a468588009bab0f06620200bea95d2c434f30d5ac660cea44f53437ec09b9175604000d0b0f5f6496f32f7, 0x6184352fa5a632615903024c69964d8b1000be90d306608c9580924628612dede7bd0c30868afaa8caf051ad9a112143b020013769c2b96559cc052c356f93d76b02b0eb6c588b10014e161e05744a8c393a913c6847b30f, 0x154e15cac3654bb55be4f7442c5554f9a3148162ac0b8d5aa949ab5c827a72e5cc1e1c8e33df162000054dda70b0d172b9654adf27aed97d81703ac5bfb9cc58d549d2a8f2e5874738817d5e74349c583184bf37a2deb1c, 0x64ac06f399f03a1adbb90a3766720f8c3072d9491800bc16d4c3db3b716c2e081527630c91b12248150cfab02263e6188c30016c2da10a214002f3a1a3097a18602fa4ea02f835d916f31810005bab58685841a00026ea2e, 0xc12835d648b174198001533423daefb0f5f64958a0c7bccbdd0d184bd2c64c2de764ac058910fbd0c32b72a5c18ba6ae066542a2d06ba96046ac9185c1fd825d648b1744ec001a11ed77efcb0f5f6496f32f7434612dede8, 0xb818a2aad182a6aa8d0e0761eb157d925bccc517bde764ac05890d06543b8b693b5b6a3e93866752a871f8b100054cd08f6bbec3d7d92562831ef32f7434612f4b1930b79d92b0162443ef430cadcba4d5923ab4170330fe, 0xa0b466f12b95554e26fcebc0eb756b2c5ab9564682a35d761576900c415557d2c274b79d0d149500f30d5b06308172fcde8b7a63d8610d9a86581cb760720002ed8a5d3636d4d01647376d722e97c02b060b154b9a961ac2, 0xa4b61d7d6201fc002332c30253bb064be564caaf3a1a64ac18c23016097a1891a161843c7b30f1c43ba072fb10c5b4f83ac75257aa93a2162000094ee54ab9d96505546e499385d000c8d174be0153742ed01b14ba458b2c, 0x9bc4ec000122a668587afb24b7997b93bad4bb95c20024a000a99a11ed77d87afb24b7997bde764ac058910f0253b9650e2400ae5950ee2daaddd63a22bc4ec0005d0252faa82b2655416c62ed5d35a962d2b5874d96d8b1, 0x1fc4949dae9ad42c55cb2a56ee8b2065a5f5461554e954761ac3e200ba0016522e0bb4e0094bea6d89312ae6655416c3587c40beaf3a1a64a2c583301cbac118902f34243c708f661e3b97d96d2bceb058800acd40162aaa, 0x45d2f97d5ca1fcb5a9c2c35658907f0005eebeaf48992226858209812e2bcc330a655417061f11634e150a50752adea90fe000beaf4af715e619850992226858209812e86d61c663f22185880007204a7732345c0282ed38, 0x60cc106c22e97d5a887d3824b70161555c7f9416b02f6559007f0000255a962df3594869833041b14d96eb2acb59028c02fc47942c2125000b290d184bd20486c4ee97cb0e9b624564caa82adbc800be93c62aa4ea487800, 0xbd0c325f213292b76486085e4bba9a2be0f74a0092caad41ec005e7434612f430c97cbd572e085daca90994992043c005b14303f8005c15381740022e0720482e8fe5d35989dac55709301c8006460e4094ee0bb4987f21a, 0x21e1ed952ed2db8216e28f1d526c9b85024aa450c398124601083bd710408853386be1b89280060c6141487c277240eea180016de6193b001782da87c0f8002dadb60520a4005bfa00aaa78ac5add5a56612500179d0d184, 0xb9b61ac3e242dab0d48800aa154c8016d0000e6dfa2e0144969c2bab8cea442dcd5578929a2c324a002dfe055bd606c25ca4727b17d5e7434c942eb06308c05825e8b7ac7092312342c3086a5f4b4c51878fe632becc2b20, 0x300ef5c41c40f6001712e70cf40552b2c546baec2aee5bf6349280045d2f805039b7e49548ae25ceb7a80d8354acb151aebb0abb71032a5f4526f3a1a0bac18c25e8b7ac30868fe426c66481850720029c2bab8cea442aa3, 0xe51700a0f74e148abab8cea442dcd5578929a2c30f600302ade24b606c25ca5be8e57d5e7434c942eb06308c05825e8b7ac70921a16184352fa5a628c3c7f31930ac808787b654bb7042dc51e3aac6c9b0f8141cc092, 0xb66bf420b260a814d98099190be0d01266147404c324436c797b13e620cbc0f8360968f00880097c4367750157cb429a02f58c434005cd21b49b350129ba434002be5876b26ee24024ac92632a58ab2aad5365beb6ec390d, 0x834d9952b9082001732a3a6ccb1d4ac156e3a44f0410004365f4eea02214093cc5eaaf9685c6b880bd592ce6553cad6aedc34856efb0613170c7b0e03cc19d8cadf02292ac2b4f1d00d80018702243adddb7bc16d43f015, 0x17368a5c442b70c33cbeb8cac9954dd56e14c74adfb0aa8d9609e0a6002d6ae0bfebad6e504ad4aa962dfd0a6002e68129bab055cd14654bb55bba2356cb04f0e9b5b6b16704b00190951ba908371976ab2654104002e6, 0x6d2f41b0000f60e5174be0154e0868360836b15f04b06c0000522e0721ee9c10d06c12ee6cbe5eb452e35c4564ca976a15b8619c29854b5ab82ffaebcbb8816e2faad59001784b00019c74adf4956169b2a356ecb04f054, 0x9bb3c345ac05db532ab04b343988790d95ef79f13e482a86e4208006098a44c62712e5b8aedf0427008258009fe018046520820019680a016bd41b513a28ab41b00065a5dc052f2a68b8a9c31a0176b7215c69fd742d15a5, 0x59b98af64f95ee262dcb1743471a53184700b00c8d4caac15242867190002dc22d0ce000f28b0946150002ee5714dc2980065a02805836a38ab682b1ab5a5dd79534a2b3fe8a041ba0015596529bf7e003adfb0aa8e6de68, 0x54740976ad89e140f342d2a5eb015dd48a7e4e96fd80082001969770176b58d036a3941420dc6b88322b85cbba00241b000014ab579534a2a8f7172b2ca537e9c5f80e6b7ec2aa39b79a036cdd9e1a2eac853b9ebb6b584b, 0x5a025ef658f3e103b14aedc4f3c307155c3cab566bf2adc434002f2a69457345285c4a86c7df8ab2bb56fcf0b0aab745cdc190fc8d0e621ec3c46caf7bcf89f18e482a8ea086800ae95cd668c800002979534a2aac552e42, 0xbd07c186125000a7ee3652bf0b7c0523dc5d3c176853b9f5ad66cf9ae76e58b84b94c687310f51e2bdef3a67c4f2572465621e490000ae76643c00570b9774004809001718052f2a694566de68a5043721538d1786864098, 0x19012cd0e621ec3c46caf7bcf89f18e482a8ea01b00063402ed697765a0d820dc421a0249210d001718052f2a6945559652a717e1712da54ab7e6dd85cd14a345d59248ab492af7cc4fcaba57359a490005e743499cc2674, 0xcd17e16fd85d16320368079ff3c28a2c0a6f55a94ab709798af62f7130868e3184701214c88670a8434001770176b58d32d014bca9a51506c104abcdbcd14a086cffa26ab6785149eabb57aac0b1eacb29556bf0b7ec2e8b, 0x2ef36f344ff2aeaca8983647a02b29538bf0629258070e6b696fd36b0ba2c6406d21b8d97bde74358d0a4e2760c67f3a124c5271893187bd8e022b1ed3d0095cb10d0016d91a9870001f4f91260016de5d124000c68c524b, 0x54aa8f2110d00002e89cff06c5ded6b1a0104340400021a02955d3454aa8f2110d000ab174534b4b6928aaa5547970868009fe0d8bb9579b6ac886ae8b4802042ad6b4a49804000a714a9641260014868f317b72c6805dad, 0x7348b40029fa70c6805dadc845de899a0a3d4858bdb92ae0d91ee2eaf8b7ea0abba94b028a6365ef79d0d6344e389d834953f78a5451d5bd86163cc873d07c80029f62f6e51ee2e53a9a24a9d00004369a2ac556028d0000, 0xa615c95bcf0c6cbdef3a1ac689c7139fbc645500ca2d46a968ab1f2000ca5b425a000ca51aa350016e9b5a350018a4d08d245aabb425a645a003149a11ed8c69b5a4b34aa9602bda6f532d34db544b1967d5c59b4c0aa0d9, 0x44c775e847f102a3c005c14d89b0001fb90e75547800bce86938a8bc4ec18c2629bd17b18618581c83643a5a00002c041776356b6899a09b63216858f0db47a90b17b739a0ab83647b4e0f9085b00b7e1755ca7b4d966abb, 0xbd0c326d9570100d8052c6b783216858f5d47c945a5a41aa3ea0d4f5bf0b842d7b3e40018d00bb5a5de899a0a3d484e82f7bcf89f149a11ed7b10d19fb7336f344ff57755547e34a293756028f000c18c295751e2d936124, 0x63402ed69779b79a01b28fa834c96fc2e59b5714780063402ed6d1ea427417bde7c4e5de6de68a26aeeaaa8fa293756028f0018a4d08f6c63a0b15e321a2368aa39a51e00005dad634628bbd1334147a909d05ef79d0d184, 0x2ef36f3451306d506a6c2ea6c5506caebc64345cd29c00002e8a4f05eaadec7aeb000c6805dada3d484e82f7bcf89f149a11ed8c6898362eea46a0abba95525600da2a9453190d1734a70000360176b58d2df85d5ed48800, 0x5ee869835e7c4f8a6f61853097a186317b7336f341570108f71718a3e4b20642c6b32a62f6a8f4b49c607642538aee9eadfac2b3696ac0a298d24ac795147a2431f2000a7042b1a0176b68f5213a0bdef3e27c526847b631, 0xb7255e7f83647b8b9600dab354531a6321a3255cd051cac532068a74b6e79cf896074a3dafa0f074002d8a0f41e0005847751e002f003a0740003e89612c0008709612c0017f25b4b60014fb1a0176b4bbd1334147a909d0, 0x81d1e57c2c6b7949c391e872c8b400515cd002a9aac8d163217c000c526847b6312a8365cd2f6000c18c2ded41e029631ed1919d5682eab1ea700029f63402ed6977a266828f5213a0bdef3e27c52685878f6c62868c2317, 0xbcf89f14a1a60d36f3400806c7ca8ad3645abad7c2c6b787329387238ce10f900006cc6805dad3e54569b03a2ef44cd051ea427417ba1a60d79f13e29bd8614d0b0f3097a1866319b655c044ffc698c868a2d538bdaab271, 0xa2b4d81d54c10aa4694acdadc8b6a11545d6367190d17340200029fa2b79f13e29342c3d0d184bd0c32f6306cd01cb459c61901b5405f0700e507f9913d117df192845a002f59282500018d00bb5a5de899a0a3d484e82f7, 0x5ee260e33801ff824dc25f522a70001e587aa440032962b79d895eabd8868cf91b040769ada5f000c581525f3e4003212a1bf16156f83a0000d8bb80bb5ac6a8980834136e8f521cd0c5ce82f7bcf89f18e293423d8f9534, 0x5a55714f000a6cb017adf85435ec1d5c647b8bb3455c59aa70932c65654c2c7ab79e0ac70d09812f7b0f840ec5389f07155c3ca780029fa69697459f2c0af32b929c608c190d29e5ef2754ca9c000c214f29e0001cb315ec, 0xa88b4a9cd035f00014fcdba4ca9486ab1b8c8f7174f056f8e566cf9a56aeea24e956427adcb173a0686532f71eabd6f3a1a4cf89cc2495cd37a32b6605d60001b536011710049770176b58d5f8b87852e8215580a7a97acd, 0xc5377d830986163a09e097bd2c2a4520e616001843152784f0005c6c342604bdec3e103b14e27c1c5570f3140008f7174f0c3181cd04e4b72c5e533020000ea6dd2656243552d025b0bad7c2bb5814ae81acdc72bac00529, 0x36e97dc229104ac700031a0176b4bb808b880241b53653cb7d75e680748f694abb5816690aaa9b86028c55590e5a2c6406d604ac58a53861798af62f713179d0d1c633ec64de9b7432e1012b020016e80a38163200039304, 0xb880241b53653cb7d75e6807571b458c80dac718f10dc342604bdec3e17c207629c4f838ae9557dabac002b121b3c30c10d0000d805dada71511622c0b34c7800072542c2ebbe62bd8aa57b89801579d0d1c633ee007fe09, 0x634022e35c40120e94f24ba2aa86e1d34a4d852e821524cb1ad22f55c8ac86458f5d6b216dd80274020002c65d4322c7ad05d6000045c406c5dc05dad6354d94f2df5d662aa0dc35808554f00063402ed6b0259b5b8bb808, 0x6400027fdcbb88c800031a0176b41b2eba6cc08041773154d29354102049b382c0572acac4b1c001542fe2bb604000041770176b58d24ba2a0429a526a8249b382bbaa0aca7fdcbb88bac004ff0137114f00006c5dc05dad, 0x5c536eb7aa363d49291db962e742532f7bcb79d0d2804e2c10c25ecbd0615865f081d2118f0006380201b1770176b58d010c84c8282e705eb36d0aaa3b8744ee2320000c800401063402ed68365d74d9812b2d11512cd2c0, 0xdab10052b2a70c2f315ec5ee262f3a1a38c67dc00ffc126dd2fb845220940480063cbac1b320aeec718d00bb5b4d981008a27472e22e2012ac97453801200190585638c6805dad06cbae9b3020105dd1ee2ea0b9c2792f5, 0x5d74d29353d24caed595535d60018d00bb5a02004adfbf0043210362ee8f71729ea2b4dabdb02d10acacd2f5a38a8e6de6824d57166a9c5d60001b1770176b54f31a5d74d98131c6415dec287263c02551cdbcd1a2eac8c8, 0x3098a4e35e8bd8c30c2df00136cacd2c4a709c60748401200004513b8970f0a5d0b30732de3840120018d00bb5a5dc1b008012b7efc010c84bae82e705eb36e9321554770e89dc40100000400bb5ac6804adfbf0040bba9e, 0x588a02f653830a9c6f840e9085dc002f25e60281b000bf136d8d008b594569b00956202d0ad14b87710048000116b18d2c0a5eb356955c0160018d008b594569b302c8536d51d6f0e541679524a467417bde7434a0313b06, 0x304bac005dd1d63ac005ddb622404800062a5c8b9000634022d66429b6a8e8aa3dc5d7e004836b31742e1dc4a4547d8b9d0b72bdcbbca60174a29fad25774bc04800bce868c25e861974002cdb634022d656f56379679304, 0xb5979f13e293423d50d184bd0c6b1729eb645ca82e605525a887c21154c70005059e4b4d62528a70b05798000116618d5acc5ca7a89d22a3f6c8e82f7bce86b13984c638a4b95e83437b07ae6020a5ab318901543adf63cd, 0x9b6ac404adfc84a8d7ba1a60c7198e5025b01069b2c0a52be166cf0bfaade74b17b72c802080053ebdef3a1a3097a1865d000a022d631a5be8f7172a93e099c20d3892b4d938c0e514b022f31ec14c80000148a0c7800008, 0x12f83b0d9f181cd530abe2484be20b1e0c0ac82a446508c104001844347999809922268584dea61acbc9b13727169190000b617049b1360001f4f01e00016e0f01e00016de5aaf8000bf921242000c68045aca2b5bd79aa9, 0x47b8bb0609ec1c7c5aa6157c49097c4163c1815905488ca1197c0000116b18d524a467417980053e022cc5d000b6b18d0095bf90a6daa3adf4551ee2e5d6bcf062a9b014e0208afcc4618f321a6098a44f2f95f426313b0a, 0xa2258005b7988c98005b77c2c90005e7434612f430c4e303a3c323000869835e7c4f8a6f618512030244af9000022cc2f35536029c2f85f00014f808b3174002e626082604bc0ec5389f0d8af30c868f32f9614be98d5ac, 0x5f225a449364ecff591b26be12e2b091559b4ac4b000bce868c25e861989f14dec33e764ec1d7ae8c980007d3b0760005b83b07600029fbcf89f149a161e3daf621a33e022cc5d000ac6ad623d3f477d91b244ec2599338e, 0x8225a9151fa28c5edc9d02eebdc048000116626daf85ee25a9252362f6e59397712c0018d008b588f717317b7329993800434c1af3e27c537b0c2984bd0c3318808b3174002cdb6356b2b7ab1c18aa4f82670154e207271, 0xc841ca8acdb0120d820dbc2eebdf3166460977c7430e5f00240007e6a2be000072bce86b13b06c527184b1770000dade1cc708258000360116b0052aca0b3c820ac4082002cd59965c10400008b58c6804adfc8536d51d98, 0x3a0bdc04800592ab5572ca9f8d44002cb5533c9a6800634022d65152b6cba9b036b314a151cdc59202965cf2562aa575d146920003906465d77d821b538cdf5970000c81c87b5f61d0cb5970000fcd3596800634022d656f, 0xa7d2ea3b010a518e31c0000a98b31c638002d4dac47aa7530c9c638000153164ba9740031a0116b28ae4201256e9b52806d662e8349a253bae22d8b8765efc2df69a02ac02c95dcb29a88c8a074a67dad357763e7331c, 0x5905dc05363000c68045aca2b9a3458c80da1ca89501b88b62cbd969dec717ba1a60c719a95985905dc0535200179f13e297003fd0d19fa50022d631aba170efc5595beb1005352c126dd2fb84522095a90000a6ab678352, 0x240d8086000634022d6642a2a1c804e68d174a0643022b61b5a92a321b862925235e73c18bdb95ef796f3a1a608718c21a1bd8e02f430f618d8ecc368589824dbd387289c60708c5f3844048000116b18d56eae4b35b4000, 0xa834156fd5c59ac53352b19e04340031a0116b29415ba68c0a8966a55793e78513a4547d5fb17b72742f2af760979d0d5ecc4e610cf985c62552f430c81c4308197c7f643400304bd8732de03612c1c410388522430c11df, 0x52293920000a8c8190000c14c819000005226b81000ababeaa26d6000045ac63462b345262b74d81b598ba170ee25125d6b4aa955ea60b7d5dd3f3040029c00a0116b18d00931590a9415ba680d886dc4b86855602c1, 0x6cb229b5262b64340029f6d0c68045ac190024c500aa70437345262b74d81b598ba0016e1dc4a2460a8a170c56ac58ede46d737179b17b734febe5f35ef7955dacdbce8694227136b89cc238127b7a4c81b7990e493290d]
private def sub_c_0_3 : List Nat := [0x55f4828a2eb5a554aaf6865bf5369fabb766000868090116b18d036a6cc08add26cd0b20932c69e4ab289501553692d336b74aecc0060b5e0e940036b6556555936b000ba595592564dac000090116b18d0c86d043562598, 0x2e0cb1821bfbce86aa537a33e6b4d93df704089ef8003cb0fdef800a69499633b3000024045ac634435d980a79456e9a52658c43400536a50b25e500021a022d631a012629d9d98a69740addc3a6d4a2e2668596b26894f2, 0x4345c1821843437a1878c461903af83900d61a1800902ff845c41c57c2002dd8680d00029c009014ece3331a0116b0ad90d3159091ea9ecd01b1634ddb31a0ae8005b877128931fa44bad58aa762f6e4e8510b017957badb, 0xb89449f0e5e59345222b1f56379179b17b72bdef2de760989cd0e318159247b0c41c2ea9ef8000116b18d009315662e85c3b8944802bdfadf4e0053b38cc56c86e429bba098fab1bc944d75cf25e6a9d8bdb95ef602f2de7, 0xba0856d22e35c940ac02ea21642c0031a0116b01b66ed0402ade642a24c7e89d22562b8d53b17b72742c05e55eecb1821ccbcf5297e6275763f0d940a6d4e2038be1000f7d8d008b58024053b32b6434c5642b3174002dc3, 0xb58c680498ac840d96366eadfa09efdc3b8944a89aac5c73cacd2c47be0018d008b580db37682ba0856d22e35c996e8155e5d4b3680d2db9aaee9bbdf000434045ac634024c56420154e1d995b8ccf7c1b66ed04f86e25c3, 0xa2944af22ae54f5f60b000216434045ac634024c5642766f7ecc5d0b87712894164fcb2571cdd2e1792beaa77be000045ac634024c5598ba170ee251221b9bb412b1bc93c953ac4afb5b9962cda954a55dc1600042c86808, 0xa25406793a555365ecb43db48ba485800552b22d356c58d0f40010b21a022d631a01262b213df82c0da17512b8970d0ae145c6f7c00008b58c6820aacadf3c96442e000434045ac634024c5642b314d20b5d04fd70d71dc4, 0xc9f3c158b1dbc8bcd8bdb95ef796f3b04c4e68718c0a2a83d8620d974c85400009634022d615ba6842c645265900289303621a62b21512a03711755c342ab8d60d8f42a00004808b58c6885bdf2b74d2933b306d0bb342c8, 0x6d9b8cd3686343200484163b792de317b73795821cc7beb229306436abf18e8000116b01b66ebc8a9d58b1ad0462ac032cb4952ae82bbb87506e20647c2f7c0031a0116b0858c821a0272115ba6949b342c801485555e6a, 0xc63029efe7233060201a8f41842c005b45fc660cc000014c68045acc848f7172fc04ada10c8aa38b845ef8003ca2c25b3680008558d008b5842c6410d0120db376823353bd8ed015d4ad005526590c740010b21a022d6215, 0xc84024c510d42ac76cc534ba170ee210bcdd4513f2e3012000045ac634024c531db31742e1dc4a254d10ac16a711980510b21b90b17682334c7ef25135d6c5edc9d054f7957bd7d6086d6f3a1a2e0686f662733ec3c62185, 0xbc8abaf0e81afad24868000114498d5ac2b602575ab0aa548086aa5a0b714868000116b00490ba50b498d668a6d662e800531460b2f68659353aa6d5557643400008b58c6925d15cde04150d149bb9a32d90b000022d631a, 0xade436e234db8602afc18a794b7c398c8b0ad25975015b165ecb31c4f2bde335e7434a0138e2760c610cfe2927a71af49a1bd8df587e0abf5336f898f142768463bb6800700e000634022d615b01242e9b51221b4518fab1, 0xc9e782d34fc0018d008b595bd6200a62f456942665a6c9d0a800434c1af3e27c537b0c2984bd0c3138c0e9086080029f634022d623dc5ca2931c952e00000e5346a536c86800011662e80050136b18d15b2174da94668, 0x40e4a421b9566217c86800b7617c2f800011662e85c4b877e291d24b72c5cb82f35ee869835e7c4f8a6f61853423d8c25e86198c69a005b58c6ab7a80be060a7521556e5506ca7e1a52b1cddfa288ff701a150016c0a2144, 0x3059a345a15000a7c0481ca681cd8d008b59456cc5d0b8970efc2dfb0a43552aa3a0b3ca92523a20bcd8baf7bce86b13b063098a49e9c6bd37a0d0dec618c3d0ae680dba2e946189e1565c03a22a836469280be0645ca4c8, 0x342c3c7b627c637b0b831a0116b29a515b3174002a3dc5c1495b9541b29d607182906be73406d40eea1cae484fc1d4290006537acf2de65ef79d0d19f6259c5c21c48804813f0006109d53a8005e6bdd8d008b594566e4ea, 0x1242e9b01c000024045ac635662e80050394d28a87321b44952d059e4042e2df800f4516fac4560c7ef258501544e882f362f6e57b970bcb79d0d280608610d0de81a4c32f82150a54a33426630401c005e7434612f430c, 0x5439a2894f09eb9a820807000c68045ac03856c0490b56344a6d83a542d48c510b000c68045ac03856c04810bf06296fd850a4ac1a94db216000048100116b18d5f85bf614c5007a20bcd6c2f7a025dc0542e0a400003836, 0x59aaee9680600171802806ba001400008b58c680481c4979bc0800700e0018d008b58070ad80921601c08052bf06296fd85546d4a6d81c000c68045ac03856c0480754b44a6d83a6a401c0031a0116b00e15b00e024c5526, 0x5e6bdef3a1a3097a18621360d89f14dec30a5266fd6f5017c24680b00001803a9e00aac8045ac6356601b59aa6d5dd6015b5ad510932df0160240000753c01559008b58c6925d155ada22cc12606d49acd15b5c996eaf544, 0x5bf614c52b25d14e16d50154601b45e189e0a9579af7434612f4cdfab2a02f3e2727b49291b1760d8a4e30730dae00c8cc8252684694ea2a8365cd80500001d4f005564025745380116b18d688314b6a80aa5bf0b7ec2aa3, 0x21600020af7cc4c12ef852000c218a93f08200005de8038000c22a05ef989825df016002d15a565802400005574020005c69b201c000055980180031a0116b00300bcd001694005000c68045ac0179a002a9e00e027445f8, 0x53ca614c00053c0142eaeb000bdf31304bbea78002154cc6153f000bbe998005ec60977d0a8002165c0b800000a3f8b80002177b49f8002164fc8580027a25c9f800130c10868f627a000f2b0321a0000e10b2160002930c, 0x3a0740002d474ad340031d64ed240062a464151938006358bd8e800634a7d3431c000bdc20e270264347b31a0017ad8a813026002d8015b68c14098130004fcb827e5d6a6181b03000bce48b03000a817be6260977d79800, 0xadd0580029f25cf84003296dadb4005ba6dadb4005c150aa140029f09a1340029f2684d0005eb2684d0000100114e26fad024c0258186d5aa01a75523a49596b9688a20d36c69d0b36cb2a62c26a4f7c0034b0c8d480031a, 0xbd64748e800b664748e80062f6e58e49488a00002c402e25c4005b02e25c4006270264347b44000149291aa287e002e13214e50ba1e80063411217000634a7d392720004d026a6c50adb47fc167066b4e0c4c70600096be1, 0x4c00017f2604c00009e41e83c0022b41e83c002f4afa08389c0990d1ed1580013c8ac4f000452c6315800627082bdf31304bbf148004502784f000184bd2be820e270264347b45000113265c4d0001071381321a3da26000, 0xacaf7f4438387b442a034d87f1dec383b150d415badba50e0c004856a0d40000f690a000208a8150000cf0a81500002083b076002dd83b0760017d041c4e04c868f6082000b8d23a48c718c44523b1360f2608ee00002a60, 0x9140018d29652c0018429652c002c9d92b22bc23b800a4749008008a7137d68126012c0d8e5b9630e0defa947060018d29f528a500023b4bb251ef8000200229c4df5a049804b0300d4918c523b735b96ab49ae438036cea, 0x8989813000033b125300000829212400008265ccb80002a65ccb8006065bcb8a5e4c1080b8800279082100008ad082100005fc9792f0008805bcb78002e20205f9334d8a59a803b83c9824549183c002264c792200002a49, 0xab30fcb88a800092ac22e72e2000044df00d5b8085389d549291db9630b5436ad024c02581b1c6935c8703838efa228834db14742c6c1e2e3134cb83b150921a0a609223fcc95ef25501c54000082648c900002a648c9000, 0x5cd61dc18009d6982a2537020abac2d84a6cb99408009be92a91aa75454da945f85960429c2600010ca9b528596ab40524a00178c025cb008002e3004008002b7571c548c8cbc934900018d29f50265c0000600eb54545f8, 0x435825df96c00020e2096a003125c656148619536a50b2d5680a966002c3d8647328c004db9dd3ed5a270c9b126d15a5200b1696c4d000b1174564892000082e7aeb4d162064aaf56036b4b83c0001b26055c5c6be810, 0xc4f8c8a1d2454f31c082e7b0932c006645ef79dd3d8718931c000ae74ee9c0031528650c006645ef79f13d36a50b2c056481e26e66200061031c6380096c346618005407b25d000bd2611502f7cc4c12efaa00012d8790f2, 0x5cf55e932cc36b4665624b0019917bde7c4f37e6c968a6cb2c056481e26e4b4000cc8bdd25810c84268621680001f6f3a1a64ae9d83301608c48d0968134bec4d000cc8bdef3d289ba92ca1e6f74f908624d90019917bde7, 0xc4ef02560f9a4692c000151f23e4006645ef79dcd9689bf3110d184bd189c7b5df5aa92d7dcac36b36e932a45cd892c3587c159073c4152d00028cd235f78ca8c2fb000b4d692e45cb5857d80000b9917bde71ed77e6f810, 0x434612f45e7c4e3daefb049bee6e624cbc493756a9684966d4d8e0a9b7499732e7b0d61f20c15cf148f2a0f95494617d968000bedbb8275f6003312f7bce868cfe2756044e1a2fb000b4ed7bc41e8a90005b43626c40039b, 0x5f6069b8de2462c04ddc4124e4a2902a40016c2e092724e0007b56eae28c8713d360200002ad51ecf11dbacc4635c5e98e2462002db231462000f2c2f5f6000029b536336de23b7bc40a59e2a40017746b0d6000017322f7, 0xb6d6d40f01e0019917b842c49377030b65aaa1262b0185e00180d6eae38a980800cc8bdef3a1a3097a1860f6bbec12f6185be063e4244136ac040000553f9917bde743467f138f6bbec13190f92278926e8b61acb55422a4, 0xcc8bdef3a1a3097a18630116c01c022cca0b470a4a131aef108519c3026ee2219620afad80800b696c4c09810006786b8d70019917b842434612f4de733f89c7b5df6097b063b0199131649919c0c75c0f5506b19ed80800, 0x5ee10af3e27c62868cf9841ecc05402840955b803d71a504bb030b6c5450d53c92822f980d0896ce0dec23aa9880dc000be116292324c40017757f0a4148002eedb111622c005e006e0dc005b509412800005a474918bdb9, 0x5aa1b4bd36716d54003846be0e401b80092508b03301aa0d9c0002a318c04006645ee10af3a1a33e3daefb04bd8c3c0d390112c99da92e9de351133d22f4000cf0d41a80000a97a25c0014faa4a474918bdef2510bedce64, 0x33e3daefb049bab55422d3ae34611962a1c46f24b3b503405db8b670016ec0b8170016cd13a27000015d0bc4214a900000500eb3259d1c1aee85e210a2f40014fe645ee10af3a1a3097a18630f54949291db962f7bc94037, 0x46336ce88170c8d5118800adc86a6e8025aaa12a95719708c80100000b37d6656e6319917bde743467d87b179ce92a6ead5508b4eb8d184658aa4b01a44ed9ddb9d202e219b380000a6c5b3b670000156656ecc8bdef3a1a, 0xae32e1190020000a81682d000017322f72d010a6fde706e5eb030b61ac868c25e8812a91b3ceb5995b98c4e7b84009582319515c56851aa2caec010004658aa544a8000794584a8950003322f7bce868cf8f6bbec12f62d5, 0x5ef79d52318c4f8c50d19f1ed77d8201ab8539c16b336e21f1583a005200002cdfcc8bdef396806e5e86b2a45995b90d184bd181a04b1816c10b13e311ed77d825ec30a67c0102d6780a5db9d16a81900d3ee5613756aa84, 0x6201497a0520018fd202f4000150290520018298905200002cdf2d00df322f7084868c25e8bcf89f188f62f58185b0d6812c61522ccadcd9e758022146c414a31ae35c96aad0356e80010004658aa544965088c400664, 0xe013124b3aa73acbd67b5017c166188a0a52509c8d56891e33cca22028421989820d50ad39c63e00800005c2e7a6fc3f72c8c7c005b02c85900007d3d27a4005b02b456800544a78040c48005aa1b5c8188000c58500a0, 0x2d06254d92a598f670331f0000a98b616598002291165360025b0ea3120014f0a02d00018429b1400025b00206e0014f805cc8bdef3a1a3097a1865e9c4f8c47b5df6097b0c28c761f37cb404206e00814c09c0c282e3550, 0x63ec7c0003663f491302aeafb5f97331f00137d65836502ac2192a6a6b07ac358789ac7db3ad0a35405722df4e162e24ad7a22c7c005059beba177ac4ac8d9c002a69beb2c1b41e94761ec34b3b456965ae051e52ea61837, 0xc12efd200011487ed13000b226dcee5d8ad326d12000a99b3e4147355716d43b8507a61ccb9b33fa4bcff0001494fe3d9fc0014f66d9b2002296329960022666c83c002fc586020e0c00171b0e041b38007074915680a, 0x137d58512c832cd40cdb9dcad326ae8b49697029f22012d673cba9860dcdaa9b8712a4d453caca001331b536a00320cdf966a06d25a5c0a7c8804b59cf2ea61837a26a6e1c4a93514f289800c15819e053c0014821c438, 0x864ac290dc463f37e89ac4add595745cb3c95616bd9a71712689800560b567dd8898732ec4d98b336680013c73966400452c93660004b61c36240044cc67620002a66ce8e6192b063f4456badcb275973851a5c8b7ec5d65, 0xfac4d89800bd6514a28008805a4b480062a5a4b4800b346b0d600021a3dacd00054ce0e89d3850337e59cff6cf9051ccba9860de6c9b55364aa134976434f2739a3aca001533679bf2cd582819ff44a89d13000a99b3a39, 0xbed6c8675bdb597141254a643078670008ad2cae2800b6f2ca5900090ad3ade8000fcd39a7000c834f1e041ebf43eda44e7a942359a855662516d4dabb596c80004107b6b00013cb576ac004568396ac0035a66cc4ed4800, 0x5ba8256fb95b5c1e26bd01bc200085a094120000993d8010000001321a3d809800880574ae800216811020000c97dadedd00004f2d95b2001159855b2000a99c1d13a70b9c052819bf2ce7fb67c828e58fd340c9594d6169, 0x6f419118800bd64aeb280096c34a8980063ea066fab08652cd533677068e67fd130154e1738cebc32ea618379b35954d92a4d2338002f34d29a4005bc020b9dc1b67b645a587183ba1499d9ad50da812ac0062bb4168ec00, 0x55d5f5188002e2042c3ae6a719917bde7c4e0087ea1a3097a1860f6bbec1187cdf462aaabe9260f5498322fc3986a2d33c0bda10980231000a7e9c5e743467f139161fac12d254a58959590d6e4635c6b92d50da498dfd34, 0xbce868cfe270044587e8f6bbec12f61859be98118d36a500d9572d5508b2ebe80aa701cf240f10214eec292a38ccbaf0cb8236c99b748404a109ee002000ca5b736e0007961bde100137d255234c0a04b8810b0eb9918836, 0x17c22c52468182002280c1182002260ab1560017d5e95ee2bcc3099222c249f3101582ac558001562aad30ab000678558ab000438560ac00042d0b2160014d2932c838e002cd1c71fa002898020040025b002004003322f7, 0x42ef8281000a04c1db23060025b30f502000674dfa49835539716ce0417353838e8c4004df502c7c674eaa47491301716ce041735380043f4e3c3daa152860b2cafa338005f60c96c8c1d380f485ae8300156306fd3c8, 0x8a0a3546800610a354680063591aff800b346d8db00002a6d8db000584ac261ccb5ed1a0004525ecbd8001839bf36c36ad5706d9e9a1c724c028083b3ab0a0403505a3ab916fd8b5af43975078b2ae5509b1f00042d09a13, 0xb05650055ee4bc00085c0e462000672315610c9535219d773db3b83b8d9067fac29b6c7d73d3824d1a0db1acbfea36218b2a7907a68ce7a909965accfb4a9786700053e995328008993466880089910e2180033b10e21800, 0x4bd6b96bb8b9e343aca87869aa36ac19aac130e65af6394b5436a81310c7c311bb704a340052070ce08000053766ec00520704c7c00266394728001830f16cac4214ae6b5436a0472aa340010b428850001e45ae9792f000, 0x5d1692d332ca20002e5d07b893fc00526a69346884ef5d8b18054d100149a9a34d5d53f4051c79a2000ab808a0aacae5dc4a0f419752ec014e180018319cac2192a6a42d9dc1dc6b8802118d05a3b94d592e45bf36ee59e4, 0x9fb7b8042b2a0b7b800036b4802a91d5000f78c035c3a39676e8cd7577752c6dd7567762ecdee00174eea5d4000016ea5d4000016e9dd3000016e8dd10014d01b52638f3f6792c65d1692d332cb040001b5109deb18054ff, 0xa945506cba6c1e0014f005b556a80026637e6fc0053406c02ac064f555528aa0d974d82c0013c74ce98004b61b2364004522a8550004b6188310004528150280044cb91720004d1a68e1aa0810a4948ec100ab00fd1d9aaa, 0x6dce453190823e5eced42a09e0010a9da3b4002da5b12f65ec005eb23e47c005b323e47c005eb2104200029f4c698c005b50c01800029e09e13c005b509e13c0018372ac7cbf614000854bf17e000054bf17e0014d01b549, 0x5f8002de07a0141e80028da48a9db3ae62e204291db963033aa0d34a4ce1a68d105b77b8025cbb2765004231b8972159a3b4bb4168e4ec97544e050c4a7b82ce387a9fab196a06c37f6aa2113f53183d9661409e18037c94, 0x362e210c8286dc002dd8280500029021943200290388710000029b13620010a9df3be0000559327ecb2d360b00042e8859300002ad1deda200003d036b8c01c025479c26d57e1cc014b11744f26dc001331cc398002902fc, 0x18e31c0045018a3140019e18a3140045016e2dc0030816e2dc0021a3cccc0889a160977d398b708ed385b800bc011c238008999ff078002167e4fc8006349a9350003061e81b4665872e9b7008463471802e3c16730efafc, 0x132444d0b09bd4c348090220960c82000b616d08090100060d80313c1f7405b8c769c000c18ce09f19961a8da48a9cb88106ce0d83d36eb649a8fcb0012383ee80b718e9cc000c518e31c0013d8f431c000c518e314004b6, 0x640db85280033b165b700033c29452800898c3586800bd6beaf4904234c35868003cb61d7bde66082604bddf5f5442de03d62768af697fc223a186d8461a000f2af7bccc12efafabd23a05257d96478186800308868f3330, 0x634a0e3d000610a0d418009330a0c7c280016d6db02604c0017edb303e07c0029f644c88000410700e00004113f1640031361b82c9f97fb582960e000898294528003cb61d7bde660977d7d5e915e61b088e814b6120e0be, 0x4969c1e8253d80f400183a535f639459602df81c32203f714130678511e93d0ba6dc5e0db8498721240010d8730e4005b78730e40030421a3d8868008a012424800bc01242480090a5e0bc000898db9b70006349e93d000, 0x6fe0018993f2ff845a700019c13d61a8da48a9db3ae64e75f55752355552abcda48cc5c4085b96309a87ec3da52c76b734e8380f4248000926601eb0103e469b537e1f80f4005eb2344680010d602c04005b7878c0400026, 0x96400179c8f91e000c19e004ac021e0003072e9a73008720961c80004c094050250009fa5d4393b407dacc031f845483c388720009e403806000c1ac78382a991472850c861c8006d4df87e428000b1dbf8c083800179b7f, 0x67cee40f849000a782104200042ceb1d60016d8eb1d600033827ac351b49153b675cc9cebeaaea46aaaa5579b49198b88100932ea050c48725ee1e4b26265fd6381f6b23f08ac380920013f40320e4da47b226b23f08ac38, 0xbf571a70a8d0008565527300012558aa8afb69553d21b8caa518d383a8000671d53ad5586700042a75067000312312c384f00033946d23a496e553b675cc13e33273afaaaabc8493f275918db2b8d386898c40846d5da1a3, 0x16079656cad000a365d0ce084216d3d79bcc000bd52234744edcbb4b4e00146cba19c10a552b19c28c68862d25531814c22030ce68989ba4360c000c598d318002a098d3180005274f440005c69c33840029ec692a800273, 0x54d0286228db06b0b0ba31b8c216f35793ac7580033e3ac07ceb000790ee4eb1d6000a365d0ce084ac69c3c8a20abef35c4553692ba9f2c0b72e56dedb8d85c001f62a0530f9a46914faef680000a540a800000a7d8fb000, 0x58560ed25757d7440f9605b964a8505ed1400014f0a01400024c4ad140ab4050a000065146842b4f71ae22313ed4e2882af552542d25753e5816e5ca92987cd2348a7d6fac0002a328650005eb20560c00042a6812558aa8, 0x3aca35e417cbccaa6d22cc26eeba01b130600009e3ae75c0014f93726e002f593726e0010a97c2f80014f8463ac00005830060002f00300600025d0ce0854d024ab155075ac3d869466272cdc6b888c6fd538a86f2157aa9, 0x614d024aa809f2e958dc6aa001e90aa78645c6c3d7d9c302842aae584190dada2af30f21c97b1412c8839563f50e1fba9b7d60013f3ae806c4c50000a689fa5d049562aa0210ce3a8280324660614e2a1d5555ea9a050c4, 0xaf2aa690e5986561c4d0fb79169efd915a944200029e1342680004f21181484000a6842205101a86f20da9080012ea8812a1f6f20bd8a026e42213a9b22b55484000092ac6beda554eaa690c980017e2c2575cb2aa61c000, 0x14e19c300012558aa7ca6b7f26d1aa096bd6e5de5793b8cd2cec2e002cedbf5756fc00579b454d2332c30601255404f974ac557c38930aa49fd4a879966c3c0a8732c8bdde60014d024aa809eac69c2af871260845a4, 0x8595f61600001413ec3c0a85988f179f8858000291f83f00025b0f1c5e00229648c46002c3d79b452eaa543c8725ece18a096441c9b31379cb1f0e2368590b0005b346c8d800005185870005ddb823086100015c675e73ce, 0x42cf863300002a165345861255404f56361ebeaa6814dad6da2e526ad2af19a58b3dd554e9bcd4b500623c5e7e0fc00053c80100000b13661d55e60004f1d53aa0000229a4665860c024aa8af379adfe172e30b216000, 0x5aee2e87597bbd8f4001f854e02a165348ccb0c24ab16d78d15a19ac7ad371a00030781424ab154f4871983055013e5d22458b56a7ba3958f8bd898dc600f742c068c6ce271e80042a75f1b00033c3706e000a1c8b96e634, 0x1612c65880030719961cba69ab50361bfb2f65af937a5b88ef1b1ad877770005208770ec001e58770ec005206f4de8000495506695a4efc9aa9ac35db000a9c24ab1c2f6331eddca2d76eeb5d7bb5762ed000ca6afad758c, 0x5a81b16734bb5d3a55dce5bad924002a7010b0c24ab155176eee224c8cad2544a8000bc024ab1448aa027d86ab4a9a052cd9d379ad75dea2d75ae13219512a00004fc9b65ecb586ab4b711da5d8148cb155e6963918001e5, 0x8384c8fc00062ac20991320011488c9190002eb24b23ca80014f3236460003e88ac920008708a114000c1849562a9e90dc401119961aa8b8772f295d1ba976ac32a69513ba80e493353be7e11cb5c321669885035ba54000, 0x9744671b3aabb85031a000b60500a0000278fc6ee00053c9c65400085802018534092aa027caa974ac4051f854f486e2633c69696d0ca8bf06291ce53c9b76ad758cc7b7508e2d7a03744cd4f1ae1772abe547ba465163aa, 0x4fc8906c4ee58abc2b4d68502a131a636000a7b1a634000c22f3a1a3097a18626b3e11f31a00053ca1142000092ac442e336d6aa027caa974e2e78d0e58a7295a56e335951a6d5ac68f748d4a3469799d543b1fee2c0027e, 0xc6cf30095f211395962e5dae46fdbd0fbc14cd22f3e1052594b2800cd8594b2800cc4c12efe6c00182443a811f78287997b2f397400193202f9cbc800bbb6c6da0872f2cf443800add5a540e56000a784488900012558885, 0x9eac4842c38cd0b0fc2af871260b2aa7864aa9a5b8b79804b1b10800060e335f21139771b000092ac5124f758ae2c0056e1b0b15e6012a535c90034b9cad2c00183092ac442dc4b96acb19b6b95119961aa809f2a9c5ae9, 0xb455e616538a54aa56217aa4396679c3262f51036ad59e93186d3526960025b0da1b400018534092aa027ab121171aa817aa42a9e195132e361ebece1814215572c20c86d6d157987268ed3b39cf4154840000614d024aa8, 0x382db030d61a71784da3e280e7a0ad56aaa369004150012e96129b95b0540005282ae78005c4b96500b216073c500005b02c0580000052c8590002fe47c8f8005dd1a634c000051ac358001087d78185b5340932a958aa8, 0x7d635b030b60614d024aa809f2aa5d2b110a7cb02dc4c671784dc150107e157c38b968f869ab22810b161c727cec4d63ca33b40c000150298ec6160000a4ec5d880056221719d349554e157c3882b054005c4b97814f95c6, 0x70a814c696fac0005283ed2c0004955161d58d86cb38cd53a4728760daa33e0aa91c003350aad51bb5ef48e00005a473f000005a6631a6340002905add8a00004cd86884000092aa1f58309314e0fc03000060da5908, 0x2bd7a0d0dec618384751851a2cb1359f02051f1f8a8028252870800652c55895eabd875ef860977652881102000410815e964abe88100015ceaca500062b7a8d08f62e652868b9c1a2001552a749b61d73a4d0017aca694d, 0x238b5e80d16b3666a78877395768a05d48bd818c6c8a3f091ca83eb6975c0a6dd1b4a38562d2d1c20016a5a5b9a9367dac59b4385542e74255d470800652c55845ebb9a2156a0d8b0f28f101ec5f579d0d31260c610b9dea, 0x1f6a6caa0ea7b219189b000b61a4823891b021c820003066d4320126a4e41bd609add5c9629040016d434869000bce3c8ea000125540305cd61d58d86cb38cee25c654e13e5501c210b0e332310112a329e17c9b6bac663d, 0xc0c3647545e8e4190da82928250e3c18889aa1082000cd8caca18002167f8a0800092aa0182e6b0eac6c36591c34e154da555f692a1d2ac6771a5184f9549f88251028760ca03c836a4100013c7dc50000183c0a9fa5d12a, 0x1c2000c184955013e5d2b1060b9ac3d86946a9f2ce41b8c3869c2af553692d29f2c0a410210ce3ed2a5ecc8a626a3d722e1a340c000183092aa070d3855e0c17358756361b2caa9b49694f9543a558cee32a79549f8820b6, 0x25449a955383ed2e867036954ac4b8d8754cb9ad3a24b898cd549a2b97692111f3298411f99127173ded3232c547324b4272bc3840029e4f6578005b644641000049562aa1189269dd36e95538c5b7b55a5122e361e7faa6, 0x75457b2489a0004f1ff95e00012558a240613b9764db06caa153ddbc7591ad22ea58b69882000092aa118d38060ac4934ee5d94a81b0e1a259372cd56aaaba954da6b48400708000601255404246213efd3c8b0744070950, 0x3f85cc000495516197303656249aa05449dc892ad321b84bb11962ac58aa6d22c5b4cbaacb59756638400030092aa027a7e974ac4210ce4637ea9c126790386fc586a805ec80aa65cc2691255a2548cb15104a88c864b3e1, 0xb4caa49fe2c0377098053d5867e00003658d35e77d015d47c0005afb5cb34eb80030612554586814b995309a0601e81b04f56336e77224ab4b0e3362a6004fed22c5b4c731752fc9df82af3173344688000b08de68800215, 0x3e0254fc2c5a6f6999093fa7ab0e3330012a000c187a06d4cec9b21cf7505802c33f0000041d7c548ca54036954ac4fc2c5b474cece2a9c74254bd62c62f6e513cc53f87f84a80053e9f4ff0005e72ecfe0003061e81b537, 0x6caa2c32a6c756917309a010688842b2590b0e3355d3f17d27e2c60d86fed33906f4594449ad1a67f8b280015c675e59fe0000dad21d758a7c2d31f800060c24aa8b0cb995309a0601e81b2b11c2020d12c8ac3574ebae3, 0x6c9f958d2a24d36e772ec209690b2da610a361409a2c688480029e5006880007a06c73175596b2e9e4daac20c8bf0b2800552b12799040000c024aa8b0ca99730952ca49aad10412a000c1df8092ac44aaa7a43712e5830, 0x60c180361341e824aa8424ac66dac38ccc009fda43df3b84a84f955699b58d84467f55a6546474d4d112d814528968000a4528a50000fa7f4fe800092ac67da2449ab99118002167bcf7800216784f0800b6c784f0800, 0x6102f05e00000a89d138005fc95d138000a50651200053e12024000092ac5542c6ae75d2b01d754c7c111800306125540304240204a89a0f40da5d2b19b73b961c665d8c00f092d398ba97e64db1e6c6c3ae3432e201412d, 0x15a000c1c0a54c0c096ac8092aa1094a80102544d07a09f2a80e2b14658a8fc2a9c744fcbd65962f6e4b8c937c21211214a44e2e85e6499d97c9742543f691df581b2d4d685e0000a506d238005e67ecfd80096c2f05e000, 0x92aa10900825ab21118951341e81b04f954ac45e5735a81b1675015d8e96b4e4db2e5c67f9f858719af9352a5ac00fed4d5662f00025d4772a00427e2115047517aa42acce9317a5b2506d0bf74d0b1f58ad3f0000028ad, 0x92a368fee1c74c91ca60bc00014b302470000149c9fd00060c366680f40d961c66be4d4a96b003fb5355d9f8000a98180495508480412d59088c4a8365622f2b0d7454f9656763a211406d25a65262f000183814b9953030, 0x92ac55409542402096ac84462f2c3d35ac19656a06c210d49618950000c024aa842402096ac84472a04a89a09f2a93f01c562a997340a1796bed75025bf9a06423dc5cd36b09d73f0422a08ea2f5486832bb3a4c5d5952d]
private def sub_c_0_4 : List Nat := [0x432e20140950012d87a0f40008544909200060c24aa812b4e254008060028e609a0f40d827caa4fd2e958ac644666836ad5178420755213a4a9e191fbb0f3d00da9b5cd02940b9074d5046d0bc000b0e331b55f82f000030, 0x5f8730bf9b7014c016204219d5844d0bc67af3c0e8300012d8710bc0012e9bd09a03a26800520134268001e586a268001830601e81b4ba092ac55409a12a02a9c1cc0102f26dcee5871995b2ea600bf2c79df1246c5e70f4, 0x4a03880044c134268002fa5ef7a44c91134231857986614c104c0974360ad8493e62079997da2b4aa670b09a001132ea8950011402384700060c24ab15512e8180360f4256e30079c05ea90db954f0ca89ce136ab0832547, 0x61c7e0004ee1b05b14096c000215956335e2fc1d795f2d80022016c2be0022014b2960018a95f2960022014b25a0022b084108001588648cc11eab555c5b4e2e109555eaa6d209a1c449ad34ee5d4bb2cb5974f211c0044c, 0x4d6001842954d600062a574ae0009ec8e4ae002280bb176002d94ee3e8ad06c16c2ba5b00031a53ea6528000b4a7e03d5bd3f00001519933200182999332000425b25aa52e771043e8ad2d216cb4a7e03d5bd49a002d2da6, 0x562934272a95884129086d864d4a7a04e000212d95a43327e302a502d8f31021786a42ec275015a0af2d7dae3e8138001f4c5c7d00031a53f0acfa0003076c8fa2b44ae9ac2739509c0022804e09c002f004e09c0022826b, 0x4e53853edfa09c001e41784fa2f93e8008ac9f53e800308868f333030c26488b0927cc42c25814f62991cc974fa000870a614c000f321a65ecc2c25815189ec0044c2f05e00019d8a25e0000495500c2d91f9a70abe9512d, 0x88186d49800b342784f0000920c096ab155150eab555c5aa99730fdb849c84ace14fb8cc7d99b4fa0000993d7de66c0019833266ed1999000104cd99b000054cd99b0000c2d90495507e44204ea8755aaae2d54cb987e9d5, 0x3340000a9ba3740009e8137fcc400003655d5f57d0000920c096ab15330ca90dc6c66a4f053e26a80b94c8000820b8170003060c0cc84925aac5544e113ca4f05521336a9f07c727d04254c800b344248480062a42484800, 0xc6673549e726a81e42d5a90b4002f5b0e5e56f03cb36ce21e4005bbbc06783c8f067e1e40059a39a734001834faa64cd0490604b558aa89c22794997aa4266d53e0fcef61d98ae61fabeb393006201e82c0683755e5bc855, 0x3060c0cc84955016a2c909a7155aaaaafb851ca569e10b4000c183033212496ab15503c27089e527484cdaa7c1f1c9f41092120002483025aac619521b8d8cd49be26a80b8780000920c096ab14faa64cd43254d4869adc6, 0x2098ccfc5a410a1a4005b24082204390467b5bad21b81140022b088110000c221a3cccc04c911342c12efb0927cbfcc330a9aa228445711100002099a3340000a98e334002d90913de506e805b0d2e2484800122c4c48800, 0x22e000c1830092ac55429311571aa8007a8e5ea908952123f0bfb1c54f6e69bc2260161c429170f4b9abc83d114002cd1a622e0014fd652120022008a114002db117114000c1df63334e2951098e4c00cd05b0d2228c4389, 0xb8b5b93d067c5526433800899358f00000f41602817ab8c0224522a3107f6102bcb5f6b8d3188000c694fa9d34c002264d83100014f8500a0002fb1992ff51cfc5a4010781b5a505684701cdaf3e84f800183b656f580091, 0x22e125542b10d222b391990b64fa3919a31152abe3210cf718bd6590aa5c47d06700060c270303321255885a5501a6fb1170b64fa3967231152990d7c0f5688cd08a0108aadfe172e361ec05291f4b987e83864407c1e9e0, 0x27c000cec5d27c0000288a114002e0a891140018d0690d20018429a0d20028dd1a57819c0004955eaa153aaeb0016800030092139579cd0141380003009c16afb04925aac55406911419daa331cee138001830601382d5f6, 0xb40018ab082704e000521b8c022c3642ca7936d711c27c0018d0ab1560018428e15600024aa855f4e15885aa4371804030b645c6c3d801fa1a5b70be1158449f0ab122604c44690d20000299c310000029813020022613e, 0x25b71949b540101382d653c2f936d763d2394584f0581e045e2c86900012554538562a9e90dc60115f2dfe170ce000185b2092ac55403655e02a9c2ad3f216a90dc613ca4c045f60ce1a45593e1fadb89c5a90a15f2dfe17, 0xadc65d1962a9322940000ab581eabe5b2122c3452891000a9824aa8a700c158885b8c279b5adb5688b8780000616c824aa8a707e42705a562a9c55d210ce1a6c32a61fa279b75f60a045c33800092ac553d21c660c2d91f9, 0x2e361ec02a65cc3f47854aaf8294bd52112ac5edcd2963b5b848917bed3847d067001133400fa0015f2a55a4b0e1e84883d122000c1d7ca95692c3db2a707e4055c613ca4efb1170f56b048c72334c847d52907a0e19101f, 0xb72618088502246ae3633122d504233166a324528005263ec951781c42fafb3c812200020811022000c1d87b64ac6d254a5524ff1d17a12ac5edcd44a52c74fcd6e6001e81e83d0001382d030b6412558aa80154e0fc867, 0xb4ac41e8a5192c008b8f0bec2144f0e207a0022667e1e000027067092aa01805ab0ea99730fd07a294b8db25627e6a20c910a254ea550aaa3046480010971954dfa3f0df0088c90000c024aa8b0e3f57317125aac43d024, 0x1f43240059a2a63e800183092aa2c3ae60ce1382d03056232442c981e01e9800c90000f41804955161c7eae654c5c43384e0b44b6e363314aa4c488e19303240035433616efb11714a000c1830092aa2c38fd5cca983384e, 0xbf161aa016c49aa987e8fa798d48488c91c2b16b7091001669f90e1001100648c9000ca6ff0c900060c3384e0b40c2d904955161d7303d193692bc93f0f4385801f907a0001e84955161d730670616c8649f9a88386a0498, 0x5501382d06707aa9e90aa9b48246c306996b4aaa1da5a240f400091092ac41eaa7a438cee303015619c2705a25aaa1530fd14aa4c7d92a2f02440004e0b412433ab107aa9e90aa9b497181812db64aa0fc884a547e25a8e2, 0x7a55c238089b7696d32c84461380004955eac41ecdb060aa29512638eb9ac3d86cb2aa6d25a596a11c00030092ac55404707ab0ee02c2bf77fe9c555c5aabc4aaa9b4826871126b4d3b9752ecb2d65d3c83d0000c024ab1, 0xa42d695387ab0f4d17305a0001255883d2ae11c044db060aa1286053e4dac090675cc71c17ba5a02b3ad7dae3e81a400587b0d2d433800092ac41e95708e8c4182935503c0272a92df485ad2a70f561e4c2e60b400024ab1, 0x8f6902706908e0002d0495620f4ab847462020182939b64b5542a92de4fcbd52154ec5ec38915cc2969a1c762088c2380008385452800278244488008ad02048800092ac41e95708e8c41829355eaa02d069b48aa4b793f, 0xa1d622b70abac0d36cbd9556445c005b2408575f68ab000b5d6e58b0d200024ab154f4871983d2aeaa023d384620201829301536c96db258c88c272047da576b75883af618f82a60b40008584e09c0022061e09c00024aaf, 0xb860c000047092aa08b938af80f4182b154e16a745486430782d000092aa023d38014ac41e957060dac33adb5cc8ba9a2ea27000024ab107a55d54047a708c40403052736c96d80b42a9d72521c6616a9a2e6a2b61834cf1, 0x4ea12400524a476e58c31c49001a794fd9be022a800487b7f31203da6cf281b00a012ba0238000920c01e800550ac41803d9b655c2380aa700208b938b7e168b8d8754cb9a9a54106c7c2d25af577392eb1d0ba9486e8dc4, 0x64f44c0160d2a8364a996c4e782844be63320009e3a32d8000294ac2a600292523b72c62794fd9be02002117c484e01e80aa6cba01b2aeb4a4f8006247940f49c000aa01242d5fc9257088b800054c5aa85fc49c1680029e, 0x113aab7170a4948edcb1808e666b881c2a8364ce62a464750f048aa26209118545a68a80018344688c000b08dc88c00052736780000528127500029f25067000047a4948edcb1827c01ab7007ae2023152329d524e0b284, 0x149cea7d00014a0622a000a7c2184300149291db963001ab70070113a854047ae28ab1523200415169d034f54d96580a794bb6778a80009340804f4eb61ec343f4f40016dae68153bef32750017e0b8c3f49a00003007, 0x5825506ccf0168cc43186053211c0018372ea64005b50c618c004b61682d0003081682d0005233326702381c15137c04007b8d3f4b8318a49662c4a2a4faa268988251c88d1500000aa3947000574b067128e00001488289, 0x5ae18c000a89e537c045c608e0f71228e57340c238001513ca6f80800884e70d509fa5c291d2408eb52942b95837f27843d1b544c9f15433810d988630c0a64238001513ca6f80800884e70970a4611ccc99c0868aa942b9, 0x100a740029688aa680068b5a88a8005cbae17e2e8ad7af05c574d77b440d8b880027d4d977aed014664002bf56f40c9f00008f4155ce245642a29b2ef014f2976cef16800023d055e36523ba4d5bb3fc31adb150002c3d86, 0xba88a8395d6ac4acd6200a794a680e15424e718ea2a654e00292523b72c6093dc4b8d2eae5df887f9e2c258553a718394772e2f7eea5d6566a9936c2898d2480d127000a7d36a6d00182b3db7e54c001331c638c002cad94, 0xb72c6180ca6244c240045224448800052820c04004b61de3bc0010e1de3bc0029e29252400047a0a029745a3b4ccb17f800a6cf297780a55000277cea9be11e82af163148e92477b293fe83a3b4bb7e2e243f2e3612c2dd3, 0xb6c08c1180018ad49a9000541329a90008c0918cb3254df1fa2398165600002a6f4de002e0a6f4de0025d4928bc339928000392ea818b49d549291db9630c26451d42a8a6d86b09000794584a061a0000e4ba08f47292523, 0x7200018d0b917200062b8b7160009ec8071600023d0542740c5a4eaa3949291db96312e8a48ef6137bcce32b6a42092319676c08db74a66f20a1141226bf248a60b64de54e239b16f40010a9e26f2000c40ad788db8005b5, 0x52ce2c4139b2ea0055c1b63cee729c652a9e1cefc32c87e68ea5b7ecf67580cc2e00200023d055deba004d770f485808396a881ca1fd86738000c1b9672c001c81b172ef130e39b001131cbb9700067625b9700110de00b9, 0xc456352580008f41509d031693aa8e524a476e58c1496125506cdef338cada908232cf00f39b14df11cf38009754f0f3c923628a1e2424c3879c0005249679c00047a0b40e77aa8c1a2d153aff76684e75523a48dead931c, 0x766004f3b7a5deba004d770f4c380839cb0f61a1f8010001c8742f873800242af85f000023d055518357fbb3a3948e92652bf18121fa4bb0a8ab1cb096f400023d24a476e58c31c3a16759654f87b4af1523232f24d84800, 0x5858926ea7a1fa304008006cee0e1faa700140c5a4ea9be11e82af1a38c6291d243333bc00aa8aa001c0205abf8a0509c3d0389f8a4954344750f3def3386fda944432c004002f391a79c0050316811e82cef54eaa306aff, 0xb288ed2eaa76ce000f28b094aa9c005f8b090fd3d000ca5422e5dc449a002785035a23040000115011e8e5051693a95f9995513bc5a00008f47153ae315000023d05a062d26fcea0029356e8a8a70bbd74009590a9d73526, 0xa7084efc2d56f4a9c4102330ee74d19759e8a05d195f2963a1f535c14263c0f3bb73a00140a134fc524d11e774600000847a382d060cdc57f89277d24a476e58c53c61a89a5d31c736e74001836f4de8000b08dade800477, 0x65c1cad931c1d095a48a0e7562e4eab2d0067580180090acb596800306eadd58001611c5d5800216839070000829592b0005fc9712e00008f4705a0c19fb3c0008a89b8afe9b2cbc494158c524a476e677a4d4f4b61b3ab2, 0x1833715fe249fb3c0545365969353d4ef5e949291db9630b61b3b9d14e919868039743d1132284ac00c005b77c09580000108f4705a0c19b8afd8c524a476e677d05c493f6780a8a6cb2d26a7a5b0d9dcea4661a97159538, 0xa26d9d3e8e4cf0529ce80033c39072000168cb518367001285e90a365a001ea4a415a2d00044cb502a00038387f616c381000600023d1ca0a004540b49e03066e4fd57f8929b2cb49b7e21f803b0a00400047a0a2d000d1c, 0x1100aa9550013f40800108f47291d24b3162689a7dbdf9e1e114a37c395e23af000014728e50000421f8030020f423d1ca0b49291db96314a29b03655cbe804d805c0ba165d9e8ef3fe7ed615b1406ca0a8476976cc589, 0x5a9498393af638554e00e863b1ea95bcb87a68efe2a67b23cc988a26d5314eb36a000104510a2000678510a2000a7c989310017ac98931001131ecbd90006762abd9001131e5bcb000676233cb001668e01c0000054e01c0, 0x5676a9533e09890585d14a4fb9e1f08005e7211f000008f4155ce0d0060041ed24a476e58c31dad0ebd154dba562a21edfc5653feca2d879600000deea69345c3594150ebc0001087f5866fcfd73b83401801a4948edcb18, 0x2b85700013c7f0fa0000053fe7fc005b13fe7fc002153ee7dc00005128250005ddb622504a0009fa0041e803454e7706d2b08f4166fab96d55a2b743f021585e59c60e5492898494fd47291db96300127fa315b16511da5d, 0x476975f7be10018a9194a17de002a805abf927ae13ee0013f40083d0068aa9243f73b37c085616d4f2e89a7e08f4155ce0da3948edcb18adcf8509ab29c245d5f9541b267021b310c01894c8943ee7fd99be82b8f8400452, 0x9344df0deea4cece688048ef5927f86c37f82eca231476976d56140c01bdc8bf12f6da800520700fc40027ea681e9f7391644e44002f390efb80001087f5866fb9d00611e82d24a476e58c3e1c548c9f72b28ef3fd6c594, 0x7280014f3636c60014f182304000022318ef8340180107a11e8e53438eebdc300a9749fb27abf2a84308097b796e180013c7f6f2c004524cc4308600073b8340843f0060041e847a3941692523b72c627ecdfac2ae5b53cb, 0x8698d988600c4a64fba0c75ee180029eafeebc002154188300060d02000c0083d08f470024779ff72d18dc49d8a05c30725c0b6280d94150124d11c6304b5436b637e2e5004af936e22d6261170c0014f2f95f2000c1b94, 0x5b1406ca0a84769765d5137e4da80005200b7d5f90000060041e847a0b4917fae8013a103d177738c39f080053c5dcbb8006d4e761f80300211e8e505a4948edcb18572e1909ab2aa001e70dfc57f0f424d1322e5506c99c, 0x7e4000cec537e4002e0a9052000086de573a001b543fa474923ba9d47697493a9488ae18004ea00211e8e524a476e65d513004fc8aa0d9a0e7809392700000c00847a3949291db9020e7706b6a70d3aa9c1c75c0f863bcff, 0x4d8a41433f2bf582a324863285fe15290000a7d432860016cd1d23a00149291c3daa011e80b18b72005ced9d639115362907e5828d89ad85cfe114bfb0016e114a29000435fc3f80016de1f3f800110df91a87e4002263f2, 0xb097123491bff4a1972d56135a82c000a4948e1f8476d49e9c33e1a3981282d385b54058c5b90022a2c6b9db3acb29bc3daa15e2d920e2be00c7431c4261c9fd82330e8e948460104e6ef79a3350e15de8581d6cc82c000, 0xa0a9e9c33e1a70b6a80cdf0061ca1f80107b6e58c5b241c162c539db42cb2a5c3da52c76b7566502b5436b940b000291d2463811e8e36ac094153d3867c34e16d5019d537e1f8030020f6dcb18151635ced9d6594de1ed50, 0xc4a64c08943eee097c9c879c3ac0036a4f411e8e524a4781000d059d4e1909be1a70b6a808584fd44ca48022a8364f0153bde6d075e1c12861c2c0005e7240c380096c3ac75800bc8ac4693c41d600023d1ca4948db5604, 0x5228e8004522404800013c750720000eb0080282c36a4f400c0083da50f2a6e4fd65ca116a982ac4a04a98006d49e80180107a028bb809a4944c2c047a3941691db963084d594e1a7645f06abf2a83655c84933810d98860, 0xa269f839047a3941691db96318357ca5c9b88aab15aa305058d10ba4ecfa13ea901f6670bfc4f7bea212e00053ca21440005e7225480009745506c9c824188c83bdc47406cee11a6b29700010b3b8770005b63b877000520, 0xb36acd84b1e3dca409b3861f655148cc64c654c0013c7fae180045e33898df12911f6c780060a914a454526350d3258480053ea2945000cd8c79488001d71ddb543f53a9751d8580092a118a7a0060041e80a2ee024e3524, 0x2ee024758048eea7518ca8476974a98805b4ada77d80454cb2a459b5674a584bef63d5b8f75aa5206093b0800003ae3bb6a87ea752e8580092a118a7a0060041e80a2ee024e327e08f47292523c08c60a9e0d4b960196548, 0x35200001a7a38d49000d139741c823d1ca478101ed05b72c601b07a5d85debb8eba0382ca9e72330e59b720c948fb0910eb000998d4953001481c20eb00000db527a38d49000d134fc16023d1ca478121f83da0b6e58c00a, 0x6383ad59550a777f21e8580011dd4ea947be3ac00058006da93d07287e0041eb18a47492899c6100f840247753a8c65423b4ba3acd4ac365d19a945369b8832cc5895966353ecc6338200005206fa8300027e0124fd4c290, 0xa0b4923bcffb97712e45945b134706ab64c03ac00058bf00400180108f41691d241003ad594779ff72ee25c8b28b615b4d1100002a254087a3ac0003daa10f6fe537a6cab8400000020f423d05a4948edcb1887eda82c080, 0x60041e847a3941692523b72c60400eb5fe972a84e187b7f2a9a60a514d89c2bc65cadaf983655d3f680b1db3cb55ced6ab142a0400001d62002c5f800211e82d2456594a6fcea4c0f84e3ac24b800040058bf000c00847, 0x7e2e50861913d399e359c500002d33191322000c1b95218000404ba0b17e00180107a11e8e526a68ecc1b07a39880e7e90c502b54369c52f6e51c40711d600023d0556401d7f8800020f706ab6a504e27eba35aa2a000058, 0xaf96795d9c59faf295c84957e5506c91733810d32b314f4180311df532a40fb8a80005dd59550aa770803cbab72688e2a2a7941248ba5c4ca8b13d1c5000bce5fa7a000bce5c25c000a04e30724273bd6c58a746b5436e18, 0xcd8e48e280018a45c8b8005413208b800cd8e0454000100162fc010003490544df9d54e0013e138f834010005fe11e82a13a48004405134fd2e82c5f802000c1ed1ca476e58c2b2aa001e708a82af54ee10eb5c0f84bbbf4, 0x9d91dc02524002202898100060f423d05a476e58c60d4c14a29b53f950ad81b2aeb280251da5d5669ea7ebcab316240554d4fa5a0dadef38af08db9c50014a1621a20155f1e54dc65c6d6f9bef15063cdb91738a9953d000, 0x8ef49000d13a3948edcb183521e976594476976d529d58d82e212ff5fe0016a06c37f8503035a6b05597f8004629f8c13e882ca74000800020f69b3ca06c028d4a7a0007142c5f80053fc01ad89a2980000020b17e2e5dc4, 0x4ee9dc000054f89f0005c14f89f0004df9fa71401058bf172ee24ec9ff1dc025240022028980307a11e8e523b72c617f80a766b611559453a8ed2edaa5fe0026f847a0a7167e8020088c4404a84f4ae42c5f8b97712764ff, 0xa4948edc858bf0042aebef08f3f440002b9771276001a27472d50045fe3ece2cdf4632a13d4ff8ee00e9352f304b606d4164f82eaca27d5677be99b6e784ed1962779486f8dc2296129f40066c612c24000148b8c240029f, 0xb89418e2cec38e02875e4f1d6000010045fe3ee6f847a0a7167ea311012a13d2b90b17e00855db97712764ff8ef49000d130060f68e523b72c62d53ef4fab503622a69a6fe9ed94c28acc303090c0002dd0146f6c2400318, 0x2ef10804800004162fc010af9601960600002002c5f802000c0083d0040123bdcbb893b0e2a60b288ed2e86024ea04d12319506096a86d1d61c8e3363728fc4049a9116be4dbe11004000014774c16511da5d0c0162fc5cb, 0xa480041e802006bea9b009c1a004000030c00082c541a7b60a68c77b28acc048000c00082c5f802000e92523b72c61f0c779ff72d6c5c4b280267623b4bab12b0d5d7de00c00058bf0181f0dcbb882000180107a11e82809, 0x1000022867c0c0002b957169a160005840214e000da4c7d5f6d32ec5d565c238009be004032c4a0b6917663eb4a024000015614e280ceece0499745a2b4b8f8018008ef72d59dc4b285ea76006589416d22ec55569401000, 0xb4b8f893800b0970161cdf0214e1615550057eec3809adc01c23ae8b2e1611908024f8a82380000344c6d4cb3c03ac7d82978049c0001c975557168100032790e9d4c943ecc98a47903ac00232c54b0d6162dbf6180cbc96, 0x2f53dee35e23521f8e29d11046b5da1d4000854e89d1001481ba9c500060c3f07e0001f9c687e00099afc9a9001612e02c39be0429c2c2aaa00b16dfb00602423d6e56649ecb50d0b0c5edce2a46527823800002bb1745a2, 0x590aae772fa00137ec2010adc9ea1eaaa7475f49327d0015b803001a333b67cabb566b56d7d8d9dc9813d000ccd78930000586b0aaad840214e26fdfbb800055acf0a06b5569d5ea0a1e1762135d168ad28fa554b165d0da, 0x4be864002660b8170002d4356724005c05ab3c15c2c358555680d0a57ab428c2bbb5eb398d9cead75c97f9a20ec6e0e49db0ec003361db3b60025d3884321d89136f0ec002da8760ec002296695fe001331ce39c002beda6, 0x5814618c00062f6e64f309000006af572ce072680a7d001612e02c39be0429c2c2aaa008239d4c5b7eec3801426ba2d227d5f47cb028e2554b14a4d5e5aa1b6782b80ec7242e56bae43fcc8e095fe865f54a94a897c0029e, 0xa999ae9d40013c281ac05a7474a3800586b0aaae2db080429c4dfbf77000080208e7512fd052e001ab727dc548c8403091b543559b18b1aaf43e51828f3baf11a9658da8411b278011c005206eeda80018371ccb0002bb, 0xb8d712e580301249eb75115676582c62a4642006d4c3996780758fb052f012f80008eb0e6fac2b8051d5c2b5b9e97d2f800c4d556c2010a7137ec3801b2941278d11576b017459c5f438962d6e00ce8ed72d50da7512f800, 0x378dd4de000a40dd5ba8003cb0c5ba800adc005628d8ae59c0e4d016de000085389beb2c1b555002ab5582aec7d68e90dcfaf3126e2511b86acee8d0dbb3752ec5d76ba00161ac2aab61008538bf7702c380108e97d58521, 0x6cb2abea7d00157afa25f0006f29453606d5f56555ebe86f000584020006e02c3bf6b0a6fd38c5a97c1b2cbafad76782ef570ad682d97a225c0032edadcdbd3eda3c548c840309974c0d5ee700f9462775e2352cb1b51d1, 0xb2cacdc90005d9a22b138d0014e2952c47080003d00101119918d05600bb09fceeb4caadc08000f40f66ee24020004932d58cc8c6793005d8ac89fdcb6df71155d066f60001eda4b4cdac092db9e0dbc00183600c000025f, 0x59b4758bdb97dee54001bc07b3753ee24b08042c3d7db014ddbdb819bee4a772eca0a01969cf3a077116de22b876593cab30c939eeb5d4ba3698b2df63f0e48004df07b3771201000354955d55b4ce11c6d055a740d6dd97, 0x9dd2f955d9373a0001ee2402161c00cdfa71511cdaec9dd54aaab8d589691000e273a0006c38db48e340003d9bb414032d31b140ea52dbb2f65959b9b000b556a0129e537eb9ab6564020ebc77b9765171a3b4bb712ce17a, 0x7840014d261a3ae740044c4c29840031605571d30a6100060c430860000f66ee2402161c00b9d24cb556a3a86f73cab980a56c75d55d019aedec00005750ea0002de574499d40000f40f71200173a02233231a0ac015b2b2, 0x56caca81cee8ef72eca4beac4b6ef123b4bb712a55a4b38218bd39d09f0285e3de3d05585037b000854f41e80009fa5d2317848ec77bc4758c980e94d7d0d62333de000a79933260004f1d63ac0016ddef3c4001652cbab2, 0x9e140d6ae615a6e48001bc07b610085870038926ea5f4fae49cab7b9bf4e2a239b7bcbc681e615a6dec004eeaa5555ceae8b48800713de0011deca27973a002c2010b0e6f01ee249ba97d3eb9272adec008088cc8c682e61, 0x414828000054ccf85f08006099897bde7c4f8c50d5ec30b242029397c2000293a774e000b014f74ee9c004b698ee6c00047586b0aaad840214e26fdc0002af681ab8b9f652825114c0aed745aeb38be8032d01b0e540003d, 0x598000abd01ce0acae5d06b886f00058402161c009bc07adeee02c3bf6b0a6fd38c5b555c92b856ab6eca5975d084d77da45f411dca8e2c0e13e050da292b15cdba7adc425f0ba35988289313714011c00005414828005b1, 0x438e557d4a7154660c98a477a87000606c15229bd8aa330ee9ca80051eda0f1b7b00060d47a8f0016cd0e21c0016cd10220000ac1f7829486beb0360a5f6ed1942430014817dafb00060e392fa0000a921a43000c5edcbef, 0x5f699745cba1171110000015692a4ae85671dd10000b0804023801a69498931bc556028e3d613935cd1962a9e4ac03d036a8361c02477b97651d423147697559dc43af4f4bd508884ae49fd36a94c017181b59947521a20, 0x99690ca830172a2b4238000a4e85ca800278e692180043811e9a1c75d93c910000b0804023d26a6849aa0801378ac15580a38f3c90e2b2c488815ca1c000040930360033c281ad55a8b3d60ac09e5406d7d8d556afc05220, 0x7aa06aca1c00055c053b38ef6551da5d5af7e29ea4db96acc1edc49d14d8bd5c88d14c16655cbe687000001b0804023d41a4d4d01b126438880052ab5d455dd45055e2ac926c77b976541edc4a6c5ea90dc862e072898da, 0x5020f6acb9b00171b2cdf80214e161d36c480f5cd0000020295583608f498aba1ca0335d10477b294196bdc4bf172d0e000ca4aca6fad0b5f6b8c5220000004052ab2af4981b0475d41e178a1cca4ac909cdf5aa1b67810c, 0x98732cf04fe1f925de004c346259f50004cd4804b096000a782604c0016d42604c00113323bbd0014da942ad596029d3800b5f6b8c53a100011c1b001014aad0e39a56537f292137374066ba2044000036ad50f0bc4864f0, 0xa2732c6d1e01f8545e03950522b5809510008e72087a06d40c60d0c5af5af15232b11928da9cc0c8afd7e3ec00137eab806bf000555847315465514fb7d53c281ad27d4001514eb4739066f80107ae9efdac2c5b555de8da, 0xce0baa80951000004052ab08e870a8c77440ad975538b2a0416bdf82a20023bd94a0cb5ee25f8b968800004706c004052ab438e6b292b2bf137e9c2209dd55d752f100ce85f551d54539e8ccf77d80f5d3dc0bf6c85de81c, 0x2001c042b45e155aa1b92a6c2006d0eb9e140d69b01001556ab5c202150c00cc3996780758fc052f0075800a0b3c80300701011f26d97b2ce0d3cac2a6ce496e21c00011c0080a55654682cf200c01c045380217e2abe4d, 0xe021f6232c545c03d036b817ed612b8c5b55688b096316353007cb3efc86c5937d8000c1b987e40011962a5573b975165b2f6594a1974769764d3ec000e6969af59bb7015c2c0496fa8004f0a06b4dcd00000d5b91962a, 0x96ae0ead2c5ad4fd1c92e9a6d432e0147554e3400639498fd0002ec06c01eb155771aba2d338d0005441b001a0b3c8031c759001eabd710100410e3019dcac1cd3eca6d5496dd437d800282cf20033b9583ea73401ab7571, 0x7075ee81e007fc0029b03dc48ac9fdd94706b73005037fa001595943c8b5dfd80071b37ca8bec5d81e81b001a4d3ba332c3560aaf123815648c65f300b26e04001517d8bb01b04700271d644ee560aadc6ac4b4969a5f3a3, 0x42a205c680042a7b5c6000306e31c080008e0041b1517d8bb1c6cdf702ff561ab97fcffd742b2b4c55d55951000011103fb5617e2845cbb88ffc004df7fab0c00bfe5d0acad215705e725ff0007faae4008044412f9fdab0, 0x292ff86c3a37fc003029f25aa1b4e485c1fe645f656eae4b15ff0005026890cc67952951f6000c0a7c974001b8d5400397a10aaaaf12b09c78907d2c35846a66fd4600ca04a3ba3a3abbd6a86d580e05c638d6f6db9b7000, 0xb8969676508708ae577bfd006000a8d34002ba2bada2b4a04302b6e56537dff4eea02b56042c2b80af6aa8031c540ca4dcf5deaa93d2c50ec00c005289ba0f604000560ffaa94ddaacb55ef2cb7fc00109dfb5858b471543, 0x596b543b5c028eb0aaaae858800aaba7a0005469a00356d37d788470030216aacba6c0f5c9503734e0f2da39b5f47460aa2a4f4315a5525af5ae7bd881788c8c4bdd0ec000a884700200e3ba20b28b5d585f8af2042e5cbe, 0x6ad83b2c2aab8b6e05fb9bebc43c0479e140dcd1475aab2d5eac0b3d6bc60d274f55d6d10021b0400f96051c4aa9099493457ce8cd0c58a9e6b59ca3b63fcc79bb7d8e1c35002000bf43506a0005469a00356d37d78cf0, 0x74f7016150500c01c0456e1018a9190da1d6160004f2a0a01ab8858ae4024048000039c0e4d01012002cbd964f200c00151a6800d5b2f19be1d9615c000449c802c40135d6d2b5d00400276564b88b56e5d57200000a8d34, 0x101444d48da6125e98c518b1a1f19636a0fe6c9e00eb0013ca82806adc01c040030128cb15555aad70b16b9a5ab9c2042b8a2292d84b180ec00282cf200c01c04151a680041eba758400c04858aaf5656a8580013c80083d, 0xa68004015059e401875ac28115496aacb9dd55eb8a1c60200800002a0b3c82c39a00c01c04151a6800c3b55702150d6d8eb8114d9658eb00000682cf273401803808006bc03b4eebc55b804a32c55556ab5c2c5afa8b82b8]
private def sub_c_0_5 : List Nat := [0xbf08e400d529dcad02c2f1a0630418aa2a334327b98a5af686b5aca4656229b189178f74758002a34d000ac2aa41600100a08ead9fea2055aacb12076000008a8d34a0b3c82c00600e0229c010aaeb543b40858416000151, 0x11413d27a000c214127a0012e85e0ef3a2e35e921c0018a9191b21783bde21db001158d91b20016de581b20000f556d361d6000a8d34002b083b4df1d60f5d38760005469a0020ed4e0084df5850216ad5700ce855e047, 0xbf19051cb0150400015316160795275c2956c040040856cac9fdc77b28ffef9d3f5668ed2ed303b676c0000100402875e24810160a8d3408f37eba57356d19959231c548ca3ba20b28ffef123b4ba218eda1c4f4a524d282, 0x78000179b6e6dc002dbcc06dc0003b058004028a8d3408e00475e24504d7526b6ebf137d5b3fb504002042d5c4940dc965ea4edb8002f1c4ab72ca35d0000040100a1d7892040760b05469a047794a096a9dba7155aaa810, 0xbf08e716dfbb80ef5e00dac8355400ca9154661e4ac71f8235ffe2328c8e8f0583194d229d058000678650ca001148a3146000071f63fd154ffc0005282eff400052372fb0004ba07ab74c4cd99e0e4a0e2d550949d1636e, 0x74549f43cee006b682380008e5469a0020141d9412c3bf77029c62daaa042fc575c828e5decba4fc3682c0253be481ff8fc21325c26131806235dcb382f949d160dc7ae008000472a2008050580ed4d1412c39bf4e008575, 0x59d6bad7abb3c0001d1d71add8a9194a72a20013f1705d6b88c3946001556ab5c2c5b37e8280300c026b762a46529c6e000aab55a6f802002a8c2c2d85b400c3b0009dd405702d0b5d6bd5d85800000973cdf003021e52d5, 0xb296154a2a3a02b82d75af47b8b8d31e41b8000f25944ba8ee4e1e400000800dc6aa14eaaa0955463700000a00537e9c556c5b554085c2bf011c3b585a4f9051c8dc5b4e74f03bd0ec001098025b57080094928c544e4d01, 0x3c8acae353ba74b0d51ce01b8000085f8004b6839ae70020123bd944bc0212ed8554671a80cee5c08aad75afcd0322045595021b55cb947e2824c89e43c8000c19e43c8000584743c8000085f8004b68008dc010ac9fdc77, 0x3af6787a3c75956917ca8224041d9223a46e8dc0013c504a08004b68a598d410005651dc0100154761c31bfbb2ad09160000ec02801001b8d550f22c3573381583a218340d6028eb5e824000ebc4879000002002041738dc, 0x560029d02a42146a9e71aa000054d51aa0000148510a000149522a40004f1d03a000000665cc32e43d1cab95001148b91720001d95cac34132a25d231010370050029e093681df845936d6a2d5be8b3e93d735a4b98bb9c6, 0xb5d6bf340c8ab2a0436b947e2230dbe1169c0010a88c118000011c607a028bb80155aac13f4ba8eeb8280ad8b2a8ed2eb95354250568e6548d3b089227819c8d5000279019e00003ca2c25a2a4000678730e600000665cc3, 0xb2ae94d5000002ac26d83d9508c40400a0045dd1534e37972d6c5c4ac65ea90b1772a6aad15a597a6a80000207a028bbaf93546a8000020036bad7a2d72a0014f22d45a0000103d002ac26da2a38c028bb87255b5dd7c9aa, 0x26aa040eb46ea8d73177a6cf297ccee9b6ad8d50000158bf11ad5be95cd651d7b00a09105035e2be4002b28ee371c1d87a4e18dfdad4c44ada6da2c46e0003b2095651dc6e001586ae51bab09b66a9c1d87a4e18dfdad4, 0xb2a8ed2ea9469d3c2e45c4b977e1cdad7ac35cf15232962d380027a5ab7d12bd733b18aa4d34e00002a040eba6d7d165580b42881692f1a06be4002e656cb0e80cee810f29702d5be875eb9a370001d904ab201037005002, 0xc946a8000763554167900800c01c3b0000ec371048085651dcd523770761e938637f788acaab6458d366d9aa0011dc05002002a8d732379b6be55cb4ea036517023b4baa52d75af34c8f71749c46e0017322ab651dd6c214, 0x5b0bc5762095d049ed15a59e140dcd0125974d8a3ac05556be864f71829e562d6b24e0023bd954f2824000020034167900600e022ab5550066a951ad80b06a8005059e401ab700701000c04a32c55555c1d4302161720a39, 0x8e3703b00170749e9ad8724eac9fdc7756cbc431a2cb2b36da6927001718021e4cb2ba161aaba8a49c001aa00537eab62daab70893b83a8749e9a81008eb6ac2bbd73b9051c9e008e002aad569be6a83b002002a8d73058, 0x80087635411c6e127546b99cad019dcb81151715d0acaa31e42aeb0c238009dc0123bd94a0c022e25aeb5f72cb8e68191566e9ac42e20015b2f15d855e6dab2462d3a541e0b456965eb950009f89fa98520780001aa, 0x2a8d730762ae021591279b6b6978a2a69ce557cc689e140d6adf457f5cceb87600000800aa30ec55d590085cc11e80cee5c08a8de5aeb5e5c7340c881156436ab99e11a11b8dc24e002cd30b1b8000012e608ecb961876, 0x58740677408578af96a2d5be95cceb9270001d8011579b6aca3b9275b4bc431971b2b021a6ad5ac049c0047770611c010015b561c31e59b2b711a6dcbac0e6d6aa149e16ca3417100136cab8767066f1fdd8524e00023802, 0xda1707f99182249c9894700031493927000a82699270000043b38324eac0b89aa37971b125532f4ae55150351cb028e8760001d8d5127706aca3ba5e5aefed16622378002c2d870206a800047002b0ea917100011c93ab6, 0x25c5d1d883797f675aa22e2002c452b643078de000add8a9194afc4aba177da41b1696d32ab2e20003b4df08e00800dc6aa001c024b32f4a0509ac2bf8168abdc2560a8dc19aa544ef7209474fc524aa1a25e279ce4ad5, 0xed37f1c9713c8a105e4ba4fc524aa0d97465b0f3d6eab0767153d824e06898b2217ccd4b8800216764ec8005845506c8bcb305b0b6000002ac26fd883795bab34eb00cb5d515195be92ed7a603c800178a39c8251c3b4df, 0xbc5904a38769be84cb89c95aa1b51604b292550d4a371fe6452f171000a04d146724e91898c114bc0029037246e002cd04b096002b922c458000a3876add56008652d1049977da4b4ab1516000426bc423ac200400551e41, 0x473904a38470056be8ea605445ea862d7b1ab683c342a71655742ec59684ed25a50fc7cb02cb50fe5d65d037a78a6e54837000005580769be11cb8d03734afed75af5be5c4002f12e31deca2d72e200023ab700400551ab0, 0x4269f8a49a9508bacf394630f4e03e2e85de505b53f2b486201e28f2820001503c0780017e83c078000b8c08002ac03b4df00540dcd0375beb4972519b5d4d9512605973c69c2d75b56281b8000ed37c00ab07345c6045e2, 0x3c80001baf10ed37cb8c085aa00423d52561466d72a24c16296bcf1b2879109a7e292a10f39d928c5d5f091d3c8001799752ea002dbcc12ea0003ea0228c0001baf10ed37cb8c085aa005585e20045c0032d3add5c6b1588, 0xc0df2cdc408e0041eba75851a26ddb2282b5436ad040972e80a130f0bc4861710015baacd88ae37d0a08004739043b047002ac0b8d5206ebc4a09e45bf6be8ea6054563673adcc214d980d4c06c0dc00141a327915151d, 0x58a80800037473904a38769be11c010015e340677220a14b81672d55ae8b2042b7ad612c0e468292550d14f9c548c8f212795e91898add73c808000c53c8790002a09a8790000370ed37cb8b9a5e3406772d02e20003b4df, 0x9dd0216aa2c0000df2c9470ed37c23801a3a8081eba78d06b0db26a72110c4e07f4dee5cc09888c280800041138270005afa3aa89010370ed37c23802a073c060d0c5e8b556bd019b73dd6d2b4a71656b5ae85d8b2ed259e, 0xb5565cdba6cb08948000ed37c2380106e5c5012dfa32a8a75a2c4bc0f5d3c685806b0db5ffb1710d6b9290874398587806e001bb2d320cc2c005eb20c4180030520c418003296cab4c005039e0b496acfb4bc00178dcf, 0x4e0c392e6002a8e6f84774e5c5615b23586d9354db40910d6a86d172759ca25e616000bd88b67c97800076bf0042a0538004e0d7300154651e6fd219d77102c5cb5d9a22d15a51f45c5cd25ea3a80800047002e9e34171, 0x538000a38769be11c0100106f7e1c1810546b9a9c540253022ae2c29b6499012f15df40510058af6b4170688a987cb02daeb5e75d1ee2e6d0a701b80008e1da6f802002e0d51ae6bf00429c1294053c185a020017e008540, 0x1b80400000206e6a9730015461da6faf1459406772d05c0b5436daeb5ec2e94d443af5b86e1719f2c5d16a2c0001da6f8020020dcd52a35e33ba80ad05c16bed762e47ab560422c5cc161604e73a0a70b8b0b000c5edcca6, 0xed37ca3837354a8d7322c4040429c544253126044f05845c66d9ac36d7fc93443b45694f90851f4940594e7a7898cbc4cf1b8040000411b83700001532a3700022c0040dcd52e6002a8c3b4df020b6a772d50db3c2ac971, 0x44d5492e3d816c024004b61dc2c8000109e54140356e07a5c43b383355936c40090ec00000ab002011c1ee2b58536f385019e41b56a971b64810010721d08a96c39406f65ecb206176a512b876001215a783700011c01001, 0xc01c046705aad8e04059c894e195303b441d8000050b216400002012b9823ac265c11c00002002025518105b1a1e80e701b8000084f2a0a1d9cd00600f5b8238017066ab26a70012add195888112e9420bc164b55e24ee, 0xac502165d3609eb6d3ad52aac00def688b4a11c000055bc0400000156202400001c180080000100404282cf200d5b804aa35cc372cbd964ba8ec23cdb4541dab91975298a91949a002000080dcb2e00804ae69e54143b39a, 0xba000858762e20010a9dd28e0010aaf34303f8000014265242e8dc000a780285d0ba0010d306bcf89f14dec30a68587984bd0c302e8fe9201f1c73771021d8d9bb40ba002db1d30ec00000cee562e68030070100429c2ac, 0xadd5c7150070113bab160c562e69f50475857eee04dcc5a368d48dc006bfc5905d2f06160b284094eb27a889c66e042500053c1282500018a614c2800541334c28006109b8bc000002bacb84ba1fc1759617d28e5c5c6bb6, 0xc666a8d9af50f805d5ad0355e84ad25a51b0128004ba810a11659d3a6c0581eb2c02e0000c01602f48c0b0005e674ce9800b6f2e4e98005e7204d980053c99cd500000201803808562e6978af056b3bc01d5232a00000806, 0xb456946c0d80000040300701005d58b9a5e2bc15ad020075480b80000201803808a715bab8a325d65c13f1049e78ccd51b35ea1f00bab5a06abd095a4b4a3600b800002018038080214e2b7571464bacb827e094654824f3, 0xaab6355db184054e02ce3b5b6808000015ab021642a9b3769562aaac0e8080066aa68029560470000040300701149aabd710214e0250179dd58823ab1559701cd2b81b0ba154d979ea7740b8005e0654ee80053d900ca800, 0x41a0014f8510a2002b75723ae8b000001810ac423cf04040000097000cbac0380802eb55682024313d41e859a7049957b03b49694428170000053f6333546cd0c000002b56042d000c01c0456e562e6a7a8475857015ae43, 0x3fb87028b330ace504b17c12c0000097a02f6bad7c082b680a90b17b7271c053b345868940d343981e81b30247b8b9d0cba7253c2554953fa9bc2888a3f633a419da2f899d0523a124d809023a00083445e114ce00085a0d, 0x47400000817b5d6bdd0ad581056e9a20212c4215092612c0016a817b5d6be0415b40471c053b3458a069a0360da8f71717aa436e58ba3ac302594e2c0a839657255caf675c42d30a9eadd5cd8f12c0000083d95544e65c95, 0xb5aae95d00012c05dd0dafb5d5be9315b8108ea9c38459768ad2d361d3984748000022580bba1b5f6bab7d262b70211d1a25029fae36333549b991d38708ab165da2b4b4d874e61616002900e91d200179c7c4dc00290650, 0x4cd97db280001425a930e98cc8c40bba1b5f6bab795b8108ea5d04f69ee496dc0a4eb5f53edcc3d0e31b5c3ca9568a5934f0000f7005035b8b6f1db4f001892042c459768ad2d366d6ae96daba000b9a6ed03024b8f30e5b, 0x8108e8540365594d80504f724aad3a8a80000040bdaeb5e25a9315b5638930630b2f5022b79a247b8b874a31951198432ba014d3e9b3ca4fb8bd6fd79a7f5695d9d7a61378dab655382a0d40f5376f385400096c3d47a800, 0x9755ca79a324386a8e988602c3a4004dc9dead054000ba4d468189600005ed7daec5c8f44b5262b70218597a1513ba90abaa6c0d965e3c1d20294e2b6794b4ac7e8502e0001ee61538ae80000112c05dd0dafb5d5be9315b, 0x140db11817c5ea084b3ca4faa129327e9dc2a259ba7a06bb578e224e16591ddf8a7f56959d4f8cc8c6540e9502ae8f438c75f00c980960016c2e093026000000a7e10c9b822aba000a78228450016d42284500000677622, 0x74676c00001a4c05e9b0365969f4053cac478bd41096c18ac681aed9de6a6a91dba7000d04af1746b5aab89600000677e24a4d199189db10c3a726d97b2c5c5c6d3f4763bcd73b63b6001829ae35c002903711d20029b2cb, 0xc45891424664628700c05608a74d9301e574e3cf434f0002f0436772ec8719d01e4380010a9762ec0000083dc4902971adbc186a6a91db8cc8c4430e93d03ecd8b596d41c58580000200d04e253b6ab1740d83b60017884b, 0xbcd3b9d19db00e69400284a4c05c4b03d188e496dc0a4eb79985cee5e388acb2dc4775785e3aa1fed3c0186436ad290e365084695e28960000053f0180ac114e9b2603c8c93734a9ee5d9b402d6940025b42f6d000000cee, 0x3e27c40059a39e73c0001539e73c003a2570a8cd5d42b0d8e56e2756160011ce415af59b1523295e9d40064fa680295621c0014980304aaae1280000174601eabe52d10ab06c1db0014984b2c2586311c92db814ad504803, 0x45e6fa14bbc174226b74f50918cdc0b71000bd0b90f45fe2c9a7b680004f1d834f0013a6ab231b64279499cf52c7c4bd19b694c72f7a6f88e72e83b8b2fad280059a39672c0001539672c005569d2278bd31c18ed280010b, 0x3106f9bbb4a0012eb064e96ee6a8bd317b72672523e505020999b77000ac706352052c5e22237bfa121bb800a8561b26b72000aff21a1c744b455c556572a96fe2f456383185b4a9745c87a0ef6d0d3ecb11d2684192b3cd, 0x2e220ad90da352715da1af6e4001a15c0bf6ac706592b2c84c3c07e3e25c6d90da352e34e2bb435edc80026635e6bc005af5e8afd25e43570872fe55654ae895cad16e2bc2cb23b4badc951b4a2e43d077bb1268419e6981, 0xb2365909b77bfe52cafb833b2a06b962a32f259bb8000264f60138300084d58cf05ab8313f149352a10f3b265025d6b9023c54714f21966ee002d7abf562d2860ba2439702fdac39b9831a13724f3642825950f084c3f1f1, 0x1e8369421e764c224ba91e468d3deb8e471c0022911e23c00109ab19e0b57065b229657e1e9f10fc0edbd38b0520ccc862a6e6e38005ba028dcdb98000540cc198005fa0cc19800278e2dc58008ad069c58005633c16ad66, 0x71ed3d239816f22a41f0146f0c5c4137a152001dbb3c030de0005ba028de00a0000540f81f0005fa0f81f00062c2a45480021c2a454800279015c78005633c060abf74487161d315ab556e05fba4ebd109b8e9749f8a4972, 0x7200003e9de3bc002dc1de3bc00158cf05ab6bd7a60c9745c87a1a95082a4be94711c5d52b5b92260a1b30a9000ca5b336600114889913001480ba975000796199750009fa5d0a923c4ccba9e764c2a40027e0392eac6daf, 0xa18dddc70a9b6473d9414b87a7c41387e076de8148140a21a8ef38b3218a9b98270004149988e3bc0022608e11c000cec5b11c002c697d3bc239fc39024209c8a36604e00220114228002db11422800242b90720000f2bd5, 0xb49697041de000ae321ab127c87152ba2546c2ea15865a8b5f1cd6632a8cb151de3bc0018d1de3bc0014f9de5067780002a62d84cef000b5eac7062bf5e8d2a780c17453710e2c3bf770298d55c5ab55b958d567646c5566, 0xdad7757b694002d0d9e558c2c0064308ea955c556a715115baac5b93bea62ee50761abda2a5d38e6b32c55060016be4dc11646d22e850600158e0cccc92f21ab8bf877823aa554761ac3ad75b9936c8ab2a70ba1562ef, 0x5718316e34a4739349f3a29d2a88bd63313c9d4362d437ee051bb26348dc8d2000a40dc9b90003cb0e9b90004cc690d20005739356e639a729d53a80056209e81e4308ea955c5fcb5f6197030b5dcd2abd93e744e291534a, 0x5625eafee3313c8cb154ba1de71920236468959e20df46c000cf0df1be0025d4af4ea90097373480000c1c6c6e60010a92e25c00005a40480002902754ea000f2a754ea001c043a03a9d4002b104f40ed79de506ae721847, 0xc876bc9f1de08ea96c3ae67448a9c559c9d2a0da5529c188d98bdb964f4aeb323b4ba9014b31c9288d8002b89d2c5c395fc462ae4248ef5fe719534c633898d488fb3626b9f13cd104359993310bc900002e67448a8392e0, 0x6c4002dd3626c40022060e7000027489e3365e8ce11262f251bb80056209e81e4308ea94d25875ccae294dfcb5e77941a3127ce8a74a2a46d4e4ca97ab64a58e5c7a2aac70e01f1337112f7a36000ac413d0334814d5c537, 0x658d1c4a347000bf430861000ac681ab8bf88c7065b252c554f8b77243114bd3806a8294313e26582744a36624200242e656cc0018b09d13a0008709d13a002913806c4294313e2658d981489b30225090b7824200194b62, 0x9df659b5a2a476976d259c2432e8248ef07c5ea91317b7258517a5694c2b4d2000789284519610007180e0725cd8cd549aa0145dea42a68bc0a44db476fd0a0d89662c2da9a583e07c002f59612c2002291662cc0003085e, 0x6860022016e2dc0018de3365825109cba292739a5029355181bc99614ed0ddf0230460014f638694003022d6a70ab1742efb49695552360016bd58827a0677b0664357011efe2a5506ae5189a4b0e14e94d375c0b99a5236, 0x348b8185aee5b2bc57832aaf69c2a2231b48a8ecb25d477830bd5182421247783e3bc002c3d864e0690002b104f40ed7e0c3bc692c8504b1b6515ca136368d8bd63365825011b802dcd99a1b561360edf202300004c9ebf5, 0x5e188978847b2cae152ad9476976fe1a45c0a8d85cef5dcca91557bb498e53854446277ace121974124779c607d4898bdb946c20996a2f7a9290568230012e98f48a94888dbca36000ac413d030478895c5fc56a11d52daf, 0xa4cb0961b9d3b6ac7065c01b5556fd81797412a6e0233529815dd8a242f11dc15a0446b86533b0940025d3dd7888d0ad0001fe9f80e01e4655b81f34f1282b5c7b4b2fb99da0921000014ad03e000ac7065af04f40c11ab5, 0x11e0013f4ba762f348f1812ea3e4bb31e65a0009e3f663c002290f91f200000a7e20142140e333549b91b0000034984b5c0562779cd503046b00ef000a4c259612c356b90f1cb9d17876ecbaff164128ee9de000005d60ff, 0x2ecc787c800974de41435f6be00000a7e3a4e343f0453a69b99338a0016ddeb1d20007480b07e02c00001b4168200000cee395469cd01c9756413cc77a196e58bb2d11e2fc53b7a54f8cc8f4f348ea0544c676820010a88f, 0x46cd043c21302c3e5c535f20ae3b19e773d05d8bd4f37405d54099c284474e995eace4600b000bd64608c000b664608c0008a4508a10000029f83f0453a69b99338e0013b83b9caa063d0b927e974059c53796be478ba8f9, 0x544058000014fca107ca81c68b12bbda4474215095a546c0025b0f11e2003322f7bcf89d6580ac903c4dc8f1000006abcf35434e1091041b03e400001a4c258ef4ee56b701612c350805d3f4baa06305602bd2e43d26e51a, 0x3458d1371713a6078d2d3870884957da4b4a2147c8000029f84b3941e2130d28005e722c788002167a84b0000034993f28412cb0d615fbb818b6aa8da34a7780b4aa1f2a071a26e2f5484b8b1792442478a36a708eafc584, 0x1ba374000051bc378005dd1bc37800005a4048c91800002aab0627ec66ea4d49e80ec3c54308100042c3b076000a7d0ae6c0ec1d8000810eced07e1ae890dd89405e6621d800001a4c05a042c34fd3b95ab929e12a87ca81, 0x52375f104a0017bc7b97a1ba00000a811f2ac40b60ca4d022fdac2587556e00da9e190cd1006046c615ab9d3b6aeec62c455968ad28035b78e562d5c102e0555605164bfc0bb689749809184a1bc375a7b242441280010e, 0x7cf347b97d2500009e4011ee001c09a5102000008061f34980b4085633c15aac2586e74eddc0aaa08d5dd8c6306894080316405db42dbc7390f060dac5b7ed622acb4569562d5c102e04254dc9c21ad961811287d9b542c, 0x56b90ed2d5558b5cb03ace5556358c04a00000693016810b0c7cab109555e7aaa1a70ab1548d802c000008161f2ac678526810b0961ab573a76c018b25feb6f0601700ca04d104aa702040f1281bc398ad04a0009f9d890a, 0xe02a9c2a19d9948408e6aad5547ccdc59cd36808e6000149a60f9000b0a343b39e8398000035851a1d9cef1020000080702cb540bcf09ea12a9c2a1bf1612acb5dc9ab6c25000002b567acf0add021641c7553689615c0, 0x62eac975597b2c8ed2ebef09400000d6e02cb56040170940f558d591ccb20e3aaf5857ef16900ae58a91962c553696d22c50940016ac08b8036afdac20da6fd6750156ad34800030f084d8f90c35e76444bb820000000ab1, 0x2c2521e20511b9cc1ed2b400015316610916dc9e6434a5597af79289a08000000280a9097ab730201ecaa8d1570fdd2ccb370aa08e60000040b2d581005eb7007094b0e9a1c74040d80510876735cbd5219d95ca80db9, 0x5874d0e380a4040d80bcd7a02ba8845213e0eccab87a09359c734f0c448ed2eab820150571a70ab8398000052004000031605547a7adb948a4018318415ec12f4de85ee686f61ecbce9c54030f61903af815a49244231900, 0x38e8081b07a014420abbb39ae7c0bd521463406dcb175d4398881009551a1919fba607a1c601bb84e469e8e60015ae90c0858655e782b957165a9823b4baafc801000000071523264e4408800053d8c0880000020596ac08, 0x2b40017a3816945d888000002b560406da6871c1b12601535cf85015d420678622570402a0aa14e17e040800a680d95c541a9eb71384faaf6400004088d020504af10f084c86081000004251a25020596ac0802eb0c24d34, 0x56b90dced0159d3708838424d696d11a55556418c110000006809252f58116b538708bbed2da49f46940029e24a49400001a024402285673b022785cfaaa569ca20d3d17e2c260434b9618c110000a7b3a1a5000b6d6e803, 0x32332dca3557c67781602c00060cef1de0002c2399de00000492878426430ed800002b0ae78ee56a00c929a500000558ab75e034a80cdc59c3b8004521a434800631c539a7191a11ec3487739f1a4002042c2aab702785cf, 0x39d372658f9bf1610ed9db000a7b3b1db0000065503d810b093f53870849ad2da2870216e2633b96694ed803059405672f463673a6e4cb3c45f502b827281bc16000278788f10005e79d4f100007a1dda690cc29371028ff, 0x2cb560406d02e205615c02200b0eddcf1dcad504803a026956b17ac080b0005553b67b5048030f084c861db0000f43bb4d2198526e1ea3223e5ca1debf07b0f6800054c1cf600042a81cf50000020f6aab9da02b397a31b, 0xc518cd5ad1873a4429c38424d696d1575752751ff0120240001eb2a024b6e7801200000604202584ac6782b573b831c0e332b4258ea3949b9488df88246e374772d6006bfc5906f664440005f8b08a88770001cc12940806, 0x462ecd8bdb905839836b5834a0000d8a509439800456094128005b793e1280001327afe4160000034e1c21c75857ec3062d02c26956017000c6ad00160000040b8165aa1b60404a00ca047302cc18ac5010237033c16115b, 0x502c5edc9ed587198fce24a6ca4d3eb5854407aad2070660cc0045640e81c005b794481c0053802eb2e9b1ed000006d960c3e27529c2cba6d70011ac03b6002260b13a8000bd4089eaa04ae817586556931c740455c05521, 0xb648d903e0c3e27511b0005ab4980953859605e9b2125b67b6cb2360014daa92db00684800526c7205c4056e02e002771ed5e1659038002f53ba90a6bc44c718bdb97be7b40001234ab569314b2f56c9c939aa0676e79d21, 0x6b2d54864bed690fc32a3f000000ad5a4c8db19812c187529c2cb552ab2d25a51c4ca961536724b6d2280000204ad917a34ab569303340e8db061f1a447518e317b734e1242cb558b12d25a57528d8000010246956ad26, 0x56aceea4c52dc0633b8d6c9619f93a8a4e9b3ed596a072f56eae22a31502e4929240013c4929240045681692400001296b55c0633b8d6c9782b54d788acb23b4ba7e0fca937da76540d6eae38a8cbc9a3f000000d38, 0xc66e00fc4089e091561955463498e3a020da8105580ab9ee06b73b30315cb0c34905c7e000001a7071d54ac2bf61815ae2d134ab1644ee48a00000a36024b56932459dc7e1c95034934e165aa9253690018e2b4d695751f8, 0xb4a389d4d523b6000009f80248d96ad262dce49cd5033b692677538596aa576129b496947116e0000051b2d5a4c52dc0633b885b978ceec187529c2a95595d46c5cb50284df816e001022782b948a8d8000010256c91b5c6, 0x752b0aa91a5000004bd0170256ca932d50da8127aa022bb4847720d066d6c2b838702fa73b8a12ce5b80048568c59c004402ce0cc000010256c8fc16e34a0cd6aaf1a4d3bb061f13a94e00bacb55876d622e8ac405c005a4, 0x4137e16b1b2000004bd0125586956256eae33d67611d100b2d742f0c4484acb23b4baa6a9111d00005c0956eae355e7ad62464203152d606652d659dba6c9516d9b27176588e91d0004f0ed9db00115a0c1db001696d10e2, 0xb8018321ab51018b6aa84485d412b755a2b601a0f59d0735f42200063411022000b40aae8fd220881100000a2f5023121b2aa5488fc5365b6b771dd964769754d1b2000bb564cef3f000204556c5b554ad5364fabb60f003, 0xaa4d0aab62daaa00e0f2d6bf06c8000012dc04ad90445870216a91dc187c4ea0440013b903ab623a00000812b641116a86d409021615fb0c18b40b60c3e2e0422000024112772075e21100017a02e0488e80a3658e5615fb, 0x4e00000e0cb647c4ea4f05ab42281b9ac494d81b2cb4fb978d921249b9689d064aa48d8435229de274f9b7a0fc0ec1d80090b7dd1b000aad8b6aaa7983d632bcabb2756849d0002f57e07764147348aa9556c9c848000a8, 0x2f45b8223929e0b54a58279e7485408ee638c5edca0d0660ef1253606cb2d3ee59af34fe7d095a9e7e549bf704e00161ac20775541d8006340ec1d800054c581d83b000c22e05fb4e893a4903b00000681b9a07770160027, 0xc0c3f40c1b248a32c6580021c32c6580090a915228003caf452280090a6c8d90003caf6cd90000c95545796e001130578af0000a97b8af3cccbf0c846c8a2bc004504f64e8000017018cee35b23f2a4df684400005c095b2, 0x29605d50ad5aaea042213ab097e1c0633b8cfb47d92a1965baaace60c821b060439f71e23d0cb00000604239c82454b749784c21b16b211fb83094d4f9bd4d96516e000004950fbb097e11ce412743ba731152dd25e13086, 0xce851ce41274e0319dc6254541248ee9cc4564ba4e91476df298f1420a44ebbf27400098d8384c93800001503020a5ad57018cd5e1b2c19549aab571c21ad248009dc0c538503364002ab62daab078b700000204813c08, 0x8ac92524800b6f2b9248000820d41a800002a060414b7018cd24be3512285f2b993fa2d6308b5000c685a8b50004385a8b50000060414b502110b72d513a8db0602e9dc385380c149200000df8b09020a5ad5aaea042216e, 0x38eb541b00a9e0809385015a135dd08170000040b827543612fc01206ab0d6116e06a0000081704ea86c25f847390409380c6771a042d529755c0328174211065884bf47d8b72bc2742d4d960caa4d547081e06a9241a800, 0x5625ea90895018c5edcd4f63a556980c916a294060002782d45a8008acc6b3e8b50000072ce3306ad54aec16add5c85a8350011330e8b50000042b0551c33e2b958806a001ca2f811a09c0000102e09d50df8b080d693534, 0xa680da9ed7b12a3e950d8004e00000812a6871c0530e7674996ac080f40dad92040da05d5895725a0f413835bf14f6ae3a8018a84649260acc50f81d701800000957c66a85aa92682c8c58a389c5475b3dc631920000092d, 0xb8772c936522aa8c4273ed1930593547809c002909570100dad22a9ba202adfdd4192aeed7d1a9ae324004e4bac324001579b74d093293462021d984e06ab2055d80adcb142700006d5b2b9aea3af4066b835000006a0d84, 0x25b4e2aad4b0660449d5a12a0b00e85ae9ae1c4cd1b215a1c4004856a66c80013c3346680045681e668000cb335164528792740009e0cb1960022b414196001ca2f811632400001a837fec200a56255e9a52625b71319aa1, 0x21b9c99b01b0180008693a21a002dbc36274002dcb172ae555188b527520f054160f20b0730e60002e62cc642740000081202e0f6932d50db6c90253406c1e8e380a61c032c20c9070ac60404ea425e98bd4112a09cabba8, 0x58570082555b496987d04e0000055883d55f4d961ac2bf61831689a02caa4138000020480b92d5620f6d9526a6871cabad50da8101b07a015021d9b0e019612a0dff04e138bd5211920e00fb220e2554730b52f699f0360a]
private def sub_c_0_6 : List Nat := [0x742110b72c22383ade54ef01800000ab107a1c4138168103ade52d51513b830000002b0d615fb0c14e316aa102c0580000106c1e98753616eb0d615fbc5a05950926a713b9752ec0061c4000015620f4052af04f4d9642c3, 0x11405984e0017e2c2659b8c030094085a93b93804407b40f30e005cb4a8220000037e0223ca55202822000aee0dad15a596a110002c35845b80b800ae95cec40120000040901707aac40604e0c17e2c2141cb20194095d, 0x4065f8b0804822526a68ecd6a03601480b2caa9b496984d044000106e509a000006fc00cb0804ad90178101116a1c0c18ac4f8d573a9890b7064bec8daa908609d7e8300881742862f89d1374882200015c675e3060, 0x473966e35c4c66e0150dcba54ac918a93c9a2cc0bc66810d516a4ee4e0ad04f02e0acf8b0360a4bc2dc1ee00a062cc00183be22dc00001a68ecc1b00a553692d30b31660018d29f1662cc0002a62c8f059800634a7d4609a, 0xb72c718b83b07b8920400823b986818e60000042200cb8d71319aa1b974aab0a3152602161c66810b50e027d8f54d81e8fdcc2f6681932114324733226b282902c7e192001842871cc002e0a62192000008440180484d641, 0x166110060c9ae95cc4062a46465e0427da6c0f7120fdb88a86e5d2a564022b61d75b6b8e818c90005ea90b1cb72c5e498fd0002cc2200c1925ea90b1cb72c5c1dc085a89f67753607a39a95010cc340d03af1192000bd521, 0x464d340f40d822157a4cea059d41b64032e22a1b974aab0ab206aecc7006c5a802a04216552436d25a6022e581b88b0220001e90da06b05602e3b5e434002b9570b6ecb90d0000041b035014aa6d25a605e0d400001, 0x7f45040017aa42c5edcb1c2755cf1523232f24c9d0000025ea90b17b734d01b526766b51a4d2e117692d3085274000052a92f4c5caba310f56c949a162de22dad31022806c5284a116000052a92de5e9ad31062e2944888b, 0x7d2506aa86014b824d94f59d8540a612d48d034a0800bd787cd9000be9022ffc163647c00fb2290c7561342234607c003296d87c0004504f06c8005ff41a434a0b966446680020d462a4ca0c86334504004566406680044c, 0xa820d83d0112f54844ab1cb72c5c9d561ae97d106833766380364080157fd0b19aaaa6d80fd2e28204400408ae850524992282002aaa3c36c9240044c4788f00019d89c8f000001ac20cd06c9398a4630360a9147c01c322, 0xa7e8c63303d9cc326b0df4c0232400001c548c8cb8fdc662180c04305b24c64800002044222a10205ea908956396e58bd3da4a0ee0453f03f7d3152329269e85980007b3bb30d0340ebc40f8000896c8060b319349a9a157, 0x1228f8659302c05923220a40afcc4a80001804459d5da54112040c912b70990a72b8d712e5ab22758a91919792c3240000164225719dc6526e0118be2be95b6934ee56719acb3545680b84f13a00102006011abb4aaa853d, 0x5c66cdb079117692d302f798380d9091000006e25cb7018cc48a3e1964c0b01648c882902bf319200000836c0d82b3d879117692d302f798380d90b3000004088440182ce950c95877fcaa957a7a8c44ab21b898cdc05cb, 0x122a84bd5b962e0cd068cb0940e00db59094002e05340f53a29ed26bf94aaae9554622cc4897a62f6e45a84a0362e6be08528a8d4488000021ead9216172d685c8008805205c8000025569a036a4d8cdc00911922e4eb354, 0xfe00000895022110065c0a822455084aa641e6f9d5c07b3c16dadd5b965c25000c548c8cb8fd0f200000895b814d01b4e80234f6935fc01855425606c159ec59879be622eae36f09400000895bf88c4aadc09d011006011, 0x1ccada9b3ca06c02abcaaf10b89060d4d01163d5a0380000040884a8117cc4a844b6403150a0d0201e6ba532be94980fc663f34d9e50b70140e02baaf7561ff1260603e0022607f0fe001842f7223199618b168a1fc41521, 0x238bb44f503c560e00003d5c740d6dd97b2ca591da5d93422c005c60194aa04561ae97d26f56d0fe0f70087f000006045f4a6cf281b00aaf2abd54da5c04aa974d0c0fe0000080c03f4a80884a8117cc4a879ae97d27711d, 0x70002e3550aa65ea9143d03e0002200c02212a045f303f4a81c526a6855dd42d4be81e6e2035b96ac8088000020300fd2a02212a045f312a1101c5c6b88022e5ab20ff1eb152323ae22e9b0365956955480ab42f296956c, 0x4bd2b1c195491b52209c276dcc930fe00000ab1a4d4d10121cc960d89f53609400000db20227c558e0c088030ea526a688090e2d44f57d01b2acae78a91900a5573bc0f80807075c4593ea6c0e00000849a75d6d999, 0x558ac2117890458000036c8f8ab1c18b08325f6aa48da04086a441384ec7a3817e83008814717c45800a4c8096a07f0000042200c0714a8082a10238a9191973ae22c250808114d93ed88a7e1feab62db849ca4b04a, 0x1722f53e16711c1acc0b2c1620018d0bd17a0029503312a3fcc91db1723245c8005fc964648008993385c8002682fc26b32676374598008f47004aa3c17ea1afd1fe906220588008982544a80033b15c4a8008114d93e891, 0xa0801270e24576ca0e4ac0b5d40ce58b31722f63d27c2ce238359816581280000101812ab4d730714bab7044a54a84bd01041b6c8089f1563832ab62d0069e61ea72a0948a84abb650726d755a1830796d9cb122b00588b3, 0xc718bdb949022c000010880301c52a5420455884a5ad1de842f173b6514b23b4ba22eb9e2a46465e4d04a0001fc4588b0000042200c0714a95097a0216c8089f15638302556ea5d5ceb487f11755b168034f22c61ea72, 0xadb6313c83800000406044022ac41c52a542040bd04aae94c83f84eaab0f6914f13929e63bad6b18aeed78c14c0fd185811000004bd5b23e2ac7062c20c97da04624aa48d8432d43814882709dbf422c3008817428a2f84e, 0xa79320880001482704e0002b9d204e000006ab07f0194a958810070b52044f056aae1ced6d5ac128000012f555aaadc2c5aac40603857608c2252262f6e58683800000558daf182981fa30b088002955ae1838e4ad2a8, 0xa44726c207f023021090c4815798250000025e83fab1022030255f8b083bb20a39a453d8e49a9070bac47408424312055e607000000d56aab70b16d2ac7236a78503b316256004e2583f24b8601106ec4708e0019b22508e, 0x145598588a131e1703001d1f86b85cbdd6ec3282f3311720014f5201862e400001aaaac7064bac94c980e9de70225858800aab8a91964a14400008d561b5556e100cb316242712c1f81812712e31eea9f488c11c000bd0ee, 0x222f6ab555b858b53f01c1e3058240c92bc864848fc203098658000a5048648004fc226c48f19ea2e86180053ca2c5e8000020e0bd555aac1fc0652a56383008cbabf161077641473488e49a9aae1286d08e9e0ad4ad2b8, 0x6c2508730000020455880ca542e45ea0d1860e0bd556aab70b16e0c0398a919309a446a46592e1ccdba4b0fd212dd464d98196002db21f1fa002ab555b858b40881c9740320b048192ce87e0ca85af750e8e60000329520d, 0x274002ab555b858b40e49e1920a6cc37523a0022911b236000bd556aab70b16811018a8b20a39a4428a4bd6e3ac424734a720228473000aab8b6ab5c2c828e64b9097badb8c4c166021386d1010000453f4ba64c4640e95e, 0x194a85c8bdaad556e136e23a4247e4252820000080ca543f408cba23632eb71ff25c0e0ec60c1722f506d5a1ccac461810aad556e111d5124eacc5e64fa138625361b447400001563021ba8231b40a4d4ac079e88e91082, 0x49c32c00001c180e00880ca542e45ea0d197568732b118755aaadc2c5a760a0c1623af74620a412325c6d10909c474000012830580892e562032950b917a83461d55c5b2e88d91d7544247e4c40c01088e8000224b81c1d8, 0x2f40e05c8101966fd6a1c90d90227ad220476e55dac0b5c440731d89aa4e98491d0700018b25223a0010aa011cc0000080ca542e50681117a0e2ab555b84ac70627e97430c65d5a1cc47478c162bc46e050911b4138848fc, 0x989799ee91b0940000080ca540449732611355b16d5507171b19aa1bf161320a39172405eecd926223180b481b41805c8000024b844ab1c18b50e486c8108dc6d0291ba1807e28d7c42e400001aad556e162d0194a958811, 0x1960000087f5638300888964c12961c668118925423110c2e46208ca6cf285b80a2d07be430be6457e0250005a80465d5e67ba46c5c800002044973261121fd58e0c9740305c9b558419030408c4810b030b65a821b1984a, 0xc667a4f452227400008a7e2bcea846110000006042d40236613f4babf16111c8cbbccf760513103b4d9e50360155d4b42a927e5ea478eecf1489aa9e8196002fc4085a8046cc27e1882329b3ca2bc0d805131aea5a24793f, 0x11d3c1c095a0d8076ac8b17ba404c788c262181a40cb001612fc239c82b504755711c0000084ac180465d408b30b50659102364e865800002ac71207fc180453f00c26102848d367940d8051686fe78647a0da5519918886, 0x5ae32c00408404b0d6153109400000ab1c180465d00c0fe12865d898113c161ac2a555541c15ac66a86acb81bf16105081dc828e7250380000042507f56383008cba01832ee02c358436a9562d07171b19aa1bf161320a39, 0x70ac69353443880c1b2aca074d8052db5573bc808000020301c573ae8ac465ac3a4d4d10e047a0680d609d71960000080c07012ab9d745634aa98ac2a4d4d023aaca0602901ad259eaacebd02a36041750eebf1612c6d0c, 0x9508c4041d720319843171c664ea6e1a971a3a5da98d1f66c47f9857cc12304b449d835869ab235af34a08000038ccb88bc563832a93655793be910dd1044ea81ad25c6c2e9b2ca2740025d2ff164f4999022274000008cb, 0x29c0010a9f53240016dd035a4b8d72daf2ce0001b07a2a6bf0a98000020e06580c2834c4a44efa555ceba2b1a684041b1d7a6cb6d72d0320200000d52a68ab15580a29000000ab119789006038ae8044250bcae68cb1560c, 0xa6cb2ad293a02084b19aa934e21805042c5ef241c00000232c1c00c2834c4a4101150044da8649deac7125740942f2b9a32c192e8ebabc274218210ce3ec649dc14e1fe1389d0004fc538a938f29c002291522a40022914e, 0x17a83647901000b28055a15dab4a818cb00000712408070044061705d602295010bf16132ca185eb40d384ee44049725967a6c0d976c3801412800001022033062b10715d0250cb2834aa989489de4043236536a54cb3891, 0xaf28c8eb91c2747684617c3d22e5dd886283370dc05bc14159be05600060ca09410002c2351410004fc1b52a4624e85f130294280a093a000c54ac941000a7a6113a000004254080700453f167a6c0d9655a51970e0b413f, 0xb60018ab0825e4bc0029e2744e80030852e4e8002d4bcc404001d7b5d6beb9e68bcc16c0004a81015a9b2dba06b4971daf0ac00000e2401840695231095020088bc0712e81b27d59432e9a5a5870aa63317aa439658bdf3, 0xae75b0eb94e01568711e2f2b2b488d966a06b1c87af104a77c4a5016c0c6cb38000a443c8780006d88f17bae2b200000aef552ba28414e0000445e00c1890282dae3a06406b9d6cc54b749d2f1a54529e12b225f1dcf225d, 0xb4388f17bca19039ed710f214599e7403300128002153006000010e1ce39c0000106c9fa1c16827e2fa47999000006046240941582dd365940dad28910222f01c167172f291900abe6aa72c967000b281b5a50700465d00c, 0x498aa842d0cb88a8574dcba555b5590560000041c03687004406574b1297e5d2a9cb37cebc8561724042d91b2610702b000b668ac2d800070044461990ac003124080700453f00c0941582d891a6c0d9655a52ce230cc80a, 0xc98bf11cba75cb1c2b0253be16c6729b6b40940029e0b616c0032962a796f3b12bd4868cfb7d86e0802d8008a440c2b0008100440604aae81586240a2021280000107012a045f49f6032ba624a6cf281b00a87015ad2da2, 0xae73708e1d7a02afa95010bf196492a39c828cb1540817816c988ae9324bc2d8000a42b85700015ceb4570008a45882d8000021281e8910194d95780a7955d2b9836a680e075cef9b8470eb8a8a02afa95010bf08e4089b5, 0xa6c0d957d3401588f17bca6a23af26574ae769677cdc150470321b59dd404eb87c59e5c15f02511816e0197f172f254c8420de2dc1280042a8405c8000021281ed3655e029e50eb9de09472036a682a04883844004406574, 0xbe80316a5734640445e0382ae0953f08c0b74c424a31210fb8bd52117c3b82d8004fd2e8aa0d979633918dfa09cee07f85b0000940880cb80b0d610daaab4c6cc2d4b124402712e1f8180250000020e008a7e0190202503d, 0x2a8365d305b0000941c0110181282d8e4094000721541b2e987200000349afa2d4ae68cb150bc2ae9fa98849462420bd52162f6e47706f2943fc978f3926614bde06c14fb9e5bb84c64569e8e4000a792d06f00000425526, 0x146434c99de21e00008ba69740300e8e76b686591101a7a45481800b6ef68808009744608cd731ce001d327e9745287fc161e65edf70e4230466b98e4001499dc01b22acf69e8344c724c720000160d01a000bc00d01a000, 0x20440602574c4b01c1571f68c48417aa42c5edc8ee0de39044d260949f9f710321e7ede811008b9dc2a0347020d0004b6c6a44000001022094960382ae8c53f3ee112420bd5211dc1bc7d80c0364569ee59645586a0b3e, 0xb60e0abd26974031d312c1f60d298d56aaa6fc365c20c040444a1982c466128340000041c157022e987d8252581280e4ba0188c48417aa42c5edc8ee0de3901a1da20206c8aa5ea7b964f6561a8228c86a2495e39c1a000, 0xbf04232c8540000041c15709409408a7e0b60d0210da0a9506745562105eb2cb17b734f451bcb3d23a8a019c068000008081ac1530315022b24a554f057253c51bb11460025b0d51460025b0540a8001840b80a800008825, 0x6ca86fc584aef9055480a1467305c3c9120354001838ea2e0000aa330f24518000034d03d0364fcfb85f04c1117e2c257772c3ab2c9eb098000009574fc8c4843ee2f54845f0ee0b6000009570858186c8da0a9312a0d56, 0xa81325412ca54f2c675fa1aa5ea908eeb72291e81101953c27ae1837e180448a13bc0d0000010220e012854118310abd34a4d2e80605ba54130675fa1aa5ea90db93f6f4088045cee32a7861837e1b03038111213000001, 0x586b0a98dc01b53c27aab59dc6fc3606010e284ef05b000004264ba7ce4b07e4c48c97e2c2088473967198d58bd0e2baa420151c2549df0a8000260a4b081300031614c1300004a04a0e008a7e974032935342ae0d06208c, 0xb213ba80b0259d6b8490000025ea90db9586b0aaa9d62594aae00dabf69f82dd137683e02b89204d00e4793626f6882d800626098c01a8b260980033f792ee8130260000d83d3966d39c99f8871240004909012769843800, 0x473966e35fa1ab0e2ba80a1472a4ef92080624c00001258b0d6162da557006d4ba12571950dfabf16106aa39c830e2ba80a146ffc90623cd6248002c358555698d2ab805ea908ee0202f85205b51b7e87c8049e0b595aab8, 0xbf45f1dc8930000f4ad4f012400000825068b0d61555c5a03298d2a0237006d5fb0940e06208c0981504909317ca864b97aa423f410b179252aa782b59dd418df86c5ac38df89c114c15000005cf2298000014fd2eafc584, 0xb724946993258759dcb3504216c000015874a95097aa42c5edc8bd58555716dfbb812a87cc9251a16c2d8009dd405670c40016bad795b14c00025025068b0d6100ca542482a62d0237006d5fb0717e2c2659473906e3093, 0xa42312dcb1756b3c2550f9925384961d64def9cbcb3544e080f6495ab88bf16372320080000540180941a2c3a541281c0111268342d85b00000561ac2aab8b698d2ab8036afd8105425ea90db962e298622b59e00f6550f9, 0xab39651ce41b8c24cbe3b91f8e4c7f9196e408000001bf16132c9aac6771b20a39974f9da412c1ab17850438aea908054a924024c000010b612812834586b080652a124152aae2da62046e00dabf60e25d0105428345317a, 0x31e3241a0000032e93ab720aec980eb8909400000df8b09964d5633b8c9fa9a1081d40d83d12c16d5dca02a92899e1f63ff9c821f3db5a068000128380232e80604a06970161ac2bf636a95531c5b5542a0920b6082fc584, 0xb8d9041013102215a054ba2360940e03408433918dfa7730984612c1ab4d21c57558402851e2d952ff4900340000041c5f8b0996719e410404c4088568152e88d8250380301a2c35857ee98e2daaa23a4b9d6ab24b0250ff, 0x3d0ce66e3b3015524f7aaa35015ad30540014d03d33f15430232b21a7ae44bda5e89ec882b0004fcf958f35707e1500000b07e0fc0027e28090f3b84a00000412838022032fc584cb20d2952c32100d0000010717e2c2659, 0x4a0e13f2c30934d0ab9084d20d83d2312f54840dbee0a94f6bddc222aaaaa0a353d2514a00540000041a0110404c0128495869f81c157462fb9051082f54858bcba2369a40d964cb39e2a08dab84128aa0fb4bc1542a677, 0x209f82b5c058429a98e2daaa3115a8c19543e592ce1258f88fb31ebbc00d04ad60ac0029353d0aa4b08aa690ac000ab97aa42c5d3f4ba280338fb3e563d2282ae2c80e39c2a8000169442a8000020801a13002302a5d11b, 0x4d2fb86703f0009f8960b64de758230876b47d8d9c616c00fc1f80053e11823000bd61182300008c4ad9b046001701615fb14c36a98e2daab386630c44dead460d137686c4d7c474d89b63b85b000006952a12f54858bdb9, 0xc5b554622b51832a87ccc69c24b1f11f663d77801a095ac0fc00526a82154aa12caaa9a6e10550000041a00c0a94a95097a0714858bdb941a04010164260046054ba2360953f056338374a105ba6855e9e8360f55eca283f, 0xa42c5edc810975701615fb14c36a98e2daaa3115a8c19543e6634e14de155a6dde9e67f1d022f1bcf3c2b0000068256b0550000041a00c0a94a95097a0714858b8100405909801197446c12a7e07f9673c055b80b0853531, 0x180441c0250410281a1640a94a8082a12f5486dcb1707f9dc2b19c1ba50b3c05ba7b4d01b07aaf6aa8a2887aac5506ca357a0064060001b5709e8087000006952a12f5486dc8565ed55aaa8dab84f402b0000034a95097a, 0xb646d87412d34c8101bb9417682c08819a1c7413517a9c98cc104613580b9aa8ff882dc0eb020000314100200004f6410200000654a0190009751dc9c03200000cf025b42ab41d059b486b96332ba285aabe305a04400001, 0xc5c8f680ae05cc0b814b178493927c05859b53294aae0688881c03fcd60b8005b843c0fc003164820e0003164880d0000c505c0b8002a09980b80026637a094000015b1405702d0b5d6bf1723d56eb567806d584b9915072, 0x2aeb99152d8a02b8010574ae675c042e2a54080002d8a02b815bac25cc8a8392d50dab42785afb5c8f71702038d1a1b1bf104a0ba7e4e8a1c75d60568476975520200000063423d58544d7b02ec38145bc0dd05c00000caa, 0x4ae0b8002e64555b036e4b9de1c8e34686c6fc4c88259e0094000017e23fcaa4ef8d165acba5dad8b08abab81df911952eeb45522bde4d54c094f21a2ab33d5509085534e01280026813536a8666ea4444a737cc094002c2, 0x9e11a2d92044284302a0000400957322a9deb08abd74ae60e280ada5e34a8042b23aed395fc68a060fc002e03ae0217152a0700017322ab2f65b25d6c04a0ba80ad05c163c128000dab9915072b643a14a20406ee505da06, 0x6e001799240320000083f5cc8a8104ef04a15280ad05c16bad7e2e47a1b56a872b643a0d320406ee505da0e022ae6e7926a70740bd2a9b45695281f2c0b2740880034d8b91e8110336510990c4ae134088000dab543c2f1, 0x59809400001018b9a952a59b68a808d310400017322a0e4b08104ef04a0fd6a86d0a9405702d002271a340d97e33c0c8dcf27411540d6eae475c088000021c9733943d0e05b981808ac5c4ebd00333928503708a002d9a25, 0xc8611d52ab82e38cc2a522c0ee35b3854000209b3d29a5eb71515f4b0ca8d156180a80017352fbe88ab0c0450013c281ad25814bc1f800002080062e69b655d15574ae60e280ad8ad8b695cab28eed3aca908476974bd521, 0xac24c7a972762158004ba11c621b509205024c00520868248004a444678c470005cd7f303d229d26a95fab72a8d4a779780ac1351505bbde50d39e0a8bc16c0027e6c41899636428c7d8ae3e80b60018ab0826a158000ef, 0xb76e42b08e08a00321847546b8077cba046ac44988e3102b48eca164c8c1f1bbe4ac464e54ef11c0032184738c1c9730ef5717f011ab1c50afc7aad26e25c95ca31744c9dd8a2aab94aca7a707c4a98498003397be4a13a, 0x11d3193199c8c8cc8f50826ac1140002a4aa23800001974ac7061616cec980e88270216c0000c5b07193f4ba5cc8a8391474689d47f92e1ee15000001b1f65ecb23b4ba11422800c86ae023aa50c6a8c228ef046ac706054, 0x46ac6d715bc5c8f4d0047a04a968aaf056f909d122ac7275e95abbaad3a54e17abfb4e42d8000020802480c5cc095d122a562a8e708080460ff1cab9463832dcb1708ab60eeaff164c9eae52bacca89205940a816d23667, 0x50de596045000bcc9d8c000000711594c6602158e0c140b4dbb1120ac6b44db3976806c2b00000388aca60c32d99dbb0a01540010adbe140002b358c59a24c00005a4023847000cc4bdef3e27c626847b0c2272ec047000, 0x29a4d083352052275e0b4725c219f45c018400000ab1c4565ccadfd3aeb35b45180ac00000cba018b9812ba2454ac4102a39c20201183fc72ae706045a453a7198da580ae02de22a1eb80caaff16415047093154158268c0, 0x9cac627497a35475d66d186e25c87a2d8762274a788953a2740013420cd481489d7826f9e1c47c38274000010101587797a3558ceb75fdca9660eead21843080059601141518d6e9ef83158d181842b8d12816463080027e, 0x4ae89152b1040a8e708080460ff1cab908a1584ea5da1624d6c04500000406025546ac4104e101008c22ce56313a5733a24540ff1cab9184b344ed0013a00000825562031733a245408151ce101008c1fab9c721142b0ef, 0x563832d92934c27c68c29aa44e01aa06214acb1f1094136d984e8000020955880c546081733a29c28a9188080460fd5c845b64a4c4f1f13365ea9119c228374e831718f631379787bf65ce5c4730262230845000004062e6, 0xae95ce77ab727d40cebac1040000008255620806150307eb04118c20000042280c04aa8c100725ccae55be39a055b2cbd9657eae11da5daa68c40402313b2e8e316c2a83654e88964c4b9ec27503646ced35918400000a31, 0x29751dce14636c8aaa943e2ddc650005738e5692b79df65ecb16c4769740f89d03e000062e65aa8ab0c0c2000004062e606c1e95600a2eec39ce04500000558cf0734b541183f04a0000080c5cc08012aa35621146122a, 0xaab5587143db4b8e86a80000208012e39018a8c0fba29c28c46aad83bb4e6d91558f4700e597aa447c4cdb1c1ba31e2217803e00000ce14620955ce395a4ac6cbd965708ed2ece91949f824a847c0a06b756f5994606a800, 0x55838ea254c1c8bc53832aaf638c00001558a0eca597a1eba1555a21c80015c5ffc45652cbd0f42657d8e34388237471800002a969c2ac04b8e558d56aaae898c2b8b84aef11594b36354ca8bc1b400dec3a34655b86b000, 0x502a72ae52ba1eb7d5dd445736591da5d13a5514e8d600000558d18bfab342d80000208012e39046ac4062a354ab996905b5c007e9c2ac5963595bcef2d86da3d1c01c65ea8c2a9b4b688f9250c0a7d00f8000036c8f8d38, 0xa70b155cd97b2cae32223b4bb54cbb89d13a00000aacb36b17225a5c45652cbae81c600000d6eab814e9c384559696d10e4654bc42980057365f26ab8a6e14ea9b6bb3814c0000104b8e55bd0257e16d58d6fc5c8f5812cd, 0x2ab7fcf899b18e6706380000203151aa55cc38c0559da70b155cd97b2cae3220ca2ee328004e1adeb36fed2b57755a748d63a039c002813446086b00000207c10025c7208c062a354ab995bd025c0afc2d8d60a638c0559d, 0x7467cb029287b8250568f2626a3c6500000203170045b362740f82004b8e558aa546432962da50a8e129c4f55521500002004aae4062d85462767081fc301172254cb2831d7f8b20a8f10448df53b0b02a00000338518db2, 0xa607c00001018b804e81f0400971c82308aa8ecd8535813a6a62c55557f42980000203170045b36a8c4ece103e08012e39046a957305b0a95ba958535b03286b09e18eea6a6053000a069c55673ae106adc2b4abfc590da, 0x60456c29a2c058420bd52162e8b42a0005028c54995d0580b000556aaa16029800002080062a5546ac4128451858e40f80600e360045385538e8bd4f49eb3b045ae82d87740181f0000041182004a03151e3903e27473dae, 0x338c5df182e0000040602003f36c2a0115b01617322a5aa55eb75634658a959597b2c8ed2e82e962422e797a5980b80006d5aa00d04ada5e21e109d3824d124865a5b44a0562d6e0b000000ae64540466e5015c0b42d7dae, 0x45415008ad805d5ca9856b502ae1ca4f00b600d0487842643008800002a066e231058124d11e89551e02d8000020317301f9b68a808cdc0401516c06d5aa55c390584620b94082c728718249083447a1f8c782f54847f991, 0x9756c82d80062f6e71262a464b3053a466125051488294cf50568540008ed2eacc05c00168ad2ae55d162020000046042d5018b9915573be855c1c5015b15b277adaa54021593955f207c0000c0e4b981001f9b655d6a86d, 0x203173011a6c0da042d54557d2b9aca4658aad2d4c03ea9551ab17454aa77e244620216c03819675ecf2a9c74080a72cd2f56e58bd8c05d6502a05bc0d2294e2293c688cf8882b64f3c5e01f0000058bab1612505131f1, 0x5b022d65aa9c755ccbd0548ef650170540000071523201807e6daa39dee8973011a6c0da042caa9969558e2454ab2d54e3aa540e0bd5b962e8c6cf2d20a816f0348a5388a4f1a233e220ad93cf178150000cba7002045800, 0xa8f28052cba540201b2cab4a53ab3093070c2c1c00000203173011a6c0da042cab4a07e6dab10a8f280514e552b2d51c77a0f4216c1ddb291e8e01cb5282542d80000203173011a6c0da042cab4a07e6dab1c48a8d52cef, 0x9b6ac71200c54b021735360a8f28052cba54021188365956955497a5478eadc94ea998316c03811796a81995b651e8e01cb6390f44a9f1a569b04323296e06c1c0005660ba9588b0000040881f9b6ac71200c54b02173536, 0xc494d81b5a57080215958c0a9602d0abb5bf4fc2d8000034da042cb5538eab097ab72c5d5153fb84c85868540000040fcdb56203151ae60234d81b408595696a605479402954e3a29c5e81c597b2c22c1c00000216c0881f, 0xa6c0da042b3a914fd74ad7ac36016588b00000697d719b6ac71253681016ee9503116b2c4ad2a0116bad7e890b6001652cb5a35d04a80000336d58d368115c69785bba5433120360154e1e55749f83595543da9022c00477, 0x562e8a810c111600008ac258682401a13018b6a95384a70a05765a5b44388a49a2070215d4aa30b600000e333551ec1c000022031732c265c07c00001018b980881f9b6a9551ab10714bc2d88bad4b63114efa0430408800, 0x55eb2c2a0c1ac369709054000004062e6a6c0d808b2e810a97062a3562e8a70bca014b2c2a52ab4b68a3323175221b19895000006b8811018b0d61639116b6343cee9b8a9558d2a1820185308b00000408ac201816e772a3, 0x13a000060959dcb627dae6a6c04597408ae21504eacba700b1250540000463300c5cd0229b2cb014f2940b2e0e58911882c16ea10f42ba058000062d8022b9a9556156d936b6d96a7eacc4e8000034d81b4089b9409e500a, 0xa61199188087942dc0554d3d2abee90c110d832772d856d63c2a000002044060725cccba9b0959f73b96c0545b400ecb5978ccacea823116e259075b238c830c689d79402957ce6282c5c2a0009dd3eeb8811ae82a12502c, 0x412b69745380b600000811018b0c29cee5b000c2dada9e74e154aec1b016000054018b99155310a61616c053000044062e60a88aafa574ae502161ac274414d6c05b0a8000008110181c97308b810cba9b054aad5526f529, 0x2f548518808b72c5ec7aa75c07b6cf1c61de831b398dcee50416000002032772d8022b982c53606c152042cab4a16d5b596b2e9751dc66014f2a6e56c74f2cc162310115ba79a2cb438cd702cd10d4580c02d7de0b000003, 0x64661c283200031429853000a8269053000044062e60b10229b02c45414d6ad730b74056c2b6c960b000054022031706833ae16c00001018b982c53606c152042cab4a044394ee5b016e332b6b2d65d1da5d058abd54e24, 0x64b0e9c62dbf6a8c2a3845538eab717a62f6e51962a93c14c0000103e030162a39c2e8822ab1c18a942a0110e4b9a04536794b28055a55978ea954664622dc431f13d36c8e34a81785a0465984183ccc68fb25c14dac3e6, 0x20300f82c54a044192c3a55701733a245411558aa3c193c02c2b51b1696d139d00ca04713a914c08dd1e3358000dc0aff1641ac9432c1281600000101807c162a50220c961d38562e1154cf50b00000080c03e0b152811]
private def sub_c_0_7 : List Nat := [0x5ba9c16e03903f6401d01f0000143d81f0000329a81100007c0600c0000b00600c00011429da5018030000010b00300f82c54a044192c3a714aaaadc05cce8915045562a8c2a0d8b440187d0a60463058c2b532a39006000, 0x5bb8eec6d903baaf8b70540001160465e0a6002e02bdc86b02c684500003270d27a6ab1a818c19e1978535025877015e8105d4b028dd8d1dc9e68603200000552ab1752a86fc584c1007e81cf0cab9781600001800550df8, 0x5ba16ea12a2c2156ac82cd058002e132161a16c000012b608c2c00000203293d3558ca9558aac556870193f406d384165f8b088e720a700a76716f85458790c0b8a2b1b4126b8eea057f4ee85300003138535a4f021e5610, 0x180041b535a8761ac3e5c010dad7522e7f60e56e03ab200e800522b8d93687ab25af64839000002ac7060866018ccf75220a60000080ca6aaae70d2758cab01b2b154a870160327e814c082a1b3a5ea91317b72161e554a, 0xf40da93ab179414c0d8725445e83d89e3ad9ee5d01c35422e63131068232549200680002941d1180006288b116001504d011600291ce65621ec0000c9c350c04587b0d4d693872a44ba81d3fbb7f90ac85af5b830439000, 0x164da1ced661a00140280000a19802800002a85d49c954b814f92ca3bb2b7288530000329383400000406535a4eac5562ab58d384165430100d161823c840fece8393480b0000010180b2c3d86c834d555ce1a868c651aac, 0x752b25188863e36c8d4b8c1d2be8c685300003000da2a4eac6ab555a86a96ba810542ea4e4805088fd15d8c1b5c1100000101949ea1aa1752724bd2aa1c42f42a81054a872ab555b858b69aab1c18b1429c089e02995aaff, 0xc492a0390d653a5287d932b070983d8f3036bf0dd0660001401249b0f600000ab1c488c4f960c8cc21b19ba9352e3074afa31a1c80010b0cc198000522041980000c002112d11f2a6b49d58e0c54a872baac38cca8604624, 0x15b0b04e80001926c45937c0d229bdbeb1182540013cc06230002654c726c3d800018006d10530ce1129ad27562b256a598b12360332c3a8a021b582307f8e4ee86600000406067a4f28ec34bacb813c33587c827ca9aab1, 0xa4eac6d11f2c0a11029ca3b0d61c33e414fc19a044f05861255c9a4a8acaa5f231010bb57f8b2047973212e409eb728c58c072aa85560758b5b83d895262c884ea902e67bd91e5482c688570440009f89b850670c4dbdb86, 0x4381980000154a14c0000ca861100000c002ac4042c30474d152d86b0f90ad70c13480e554e3a2f4a881d000b3a0e41c8000180069ad275621101b2ac556b1ad24e17520e952aa1b095dc0fd039e19572f01f00003000d35, 0x9d63496077395318e282912a00321a4b196000009705638315e87c6583280000104608c0000135431c0000154230800001c662740000154a5e9d48ee020162ce8950000055493fc745e87743d41a2f53f29891e1ec00001, 0x680267083aaad554220530cc1ec4ad2213a30b1f8d0194162ce83a00166cc551b1963046800003e0b01a4e107555aaa8440a61ec335c2c5a0240109513a30afc5841dcef50b8da18e08c650cb1833c28639aa05662c4a79, 0x953089108e7000004440880000304588b000032c28e3000b0c225c0bf60240126057a298080951941f2fc0d02dc355c69761b4ed1b51b112a000009711aa0000653a1a00000089512a0017aae2b08a856f51412a0001601f, 0x19618738000680e8e482c0121996184412a39c080a60b0306cde3900a0140003a0cc25561844aab8b6e05fb0687241601f022026fc0e31a18feabbbd473906cdcba1b46a4c505819601981cf0b316242712c1f622c51888, 0xd143e8000050a6111618e81ce0d01d1c905807c0483f010b06aa16da06ae2cda4b1ea0fc0000cc843d4002c31d039c048231e40fecd8f30ce5b41c8494627801f80001819c33800018690798000026807900001961c74000, 0x1d039e042d40743c97259ca301a6818676d6a8a789dd07e00004daf1829830824b0740001a009074724028531ce3a0222c307e9807d023b5c3c802800586044042c1b8d550b6d032f4ae15caa2c9b4107d2edb383e800001, 0x111984309d07e5ead92a20e54881d2df5c9670348000027c41f8000220d002c08592027123ca05807e9a0531ce3a02200807e0e47adaf1823cf083fbb200e4005ae182b4479d9c072ea4338390000055486700002712008, 0x220d2042c91c4800390000d214c1c811068016042c90138901601f0048c63308613a0fc4b17ab652e839598352e321e579a943a5804b21f81a33c3610d00000089612c0001c811068016042c9013891e50021ce3a022231, 0xd336434555c5b5582982c03e024010ac10c504eb0e21162b000034022f2a6ca7eb8502164e241aa259c605b5f6bea478e21f82b09b2981163c85600053c3c879000bce9c45b1b91e40018b0ac1580001523f1c4002aad56, 0x108002d903f013892040021097e922a3c84a2b00f14b3b2d540f000002450560000d1556ab5c2c5a1a42980900b8901a0117940b00f802975364d48acbf4bec748e244275a0e497098130000011fa388001a906804402bca, 0x2dc0e9266105ba1581d0000d1556ab5c2c5a1a42983400b0216a009c48045e504cb64ca0e016e4e45a41f8e3abc8363d01e108504560fb05298e2081e000030560ac000314560ac0004f6440ac000030420840004f409bfc, 0x498b755d8030a8774718c22f548a1e83a0001a429811068016042c97940b0048020d01cabc81e0745e8b80105ca275960e3a076703e6104e062ac681e0001a034853068016042d401389008bca03e078bd06718597871d03, 0x329f01e0000b03485303c016fc579184ea40280003c1a4298390220d002c085920271202c03e0081d2318cc2186a89d2f4ea69154a544c5c2605b00a000065420980001a4085a804564e2479555aaa8720f797a81d9c, 0x37e1b11bb441ba37d98c2c07400004802c735b4df86c75e8dc848dd6620e8001d60bd2499919c0720016a1ddc720b00005300b5f6d28660220d004802810f282dad4aac8c63354e10d9781fd03b64b756e597c44776b501f, 0x4cb11186b512e0584b2607400004834182008fb1f365888d8d8397c222cbc039000c592c0390017e073ad61845e8080020720eafd1f66723e051826858a3c5682600002473df81853d56b0bd18214d068100040e993d5a, 0x2f548adcb170a61980801e9c201408834013696be81f0462982c2c3bf7701600c1c5a1543dc3dc88ad576aff1643685eb9d5ad630164f504c2081c83a302250f1854858375f101f0014802a0540014621a5b90a80018b809, 0x44f03a0003a0718c207200270811068024015f81ce078610532f548833317b7207c132c60655681cc0879416c265565b88c63362278421ab503f3bb6c80f800068b0f1c8800aa775938390000055602600039efc0c2, 0xa68342d866abd5f6aa87a04c8c6330326002196e83fb652a05ed98b12774b9c832bd65d4205e1de2b81900062a58c2f000068045e5408a440e41d054a063057251b0ac002910395a8b71384f1a1e6542a0000720e8b703a, 0x974024011706583f83480004632c6505600007e70811068026043ca5a81581917a0720e8342dc4e15a8eee4d784b74220320000d2818c15c96bc042e50881a000034810b5008ac979407e7080501200951317b723a07184c, 0xd82b00001f4e0b72ca03a31231c4ee414720ca7083401200aab62daaa112e10da0a6b766c90100725c2282c5fe2c8bc26f0acb7d0baa2c0e28ab7069b5c1c84a0e67024a03609e0012e8048026591f98d82828e30039000, 0xa31651510ac658c6c3588e7021c89704d46e2803900003e0e86389d4e00ca708340120096e59413cb0c042b978408c162ff164b7d72518b5d631510ac658c6c3588e7021c89704d46e2804f000010024010941cd0b1c0a9d, 0x5877ef21d18c5a111510c2c0f43c512ed0595bace5771638e82924f2a0ff65491f0e40000e4ba014a2527852952480290000a50842900003e0c811adfb5c0e86389d4e13841a00900419829844573936c602c5fe2c9b42d7, 0xd2002291580ac0000f8452f54895104500007d386410653840489d0741c8042ebaad8b42208e0a619822856194b7d0bd8a54543c3497850c22c22800002a0c4700013c07c1d01c4e19051c8329c20441a009046b7c39045, 0x3e00274d1b5801a40000908b40c190e81c6130082c00461580003203e01408834012114740e30980e429a0d5705ea91066afb8896187a58d5542ac3d5fe2ca5d27e17a30dd641623215878b6e2e6084348450007708d35e, 0x4e0b7326d6a3ba5b8ea1bca981580017a13a0440faab00a0240103242e08ecf0452e01f1960560000440faab00a08ecf2f508a002e054c064000028110680240f83208b40c60d020ac1a551517a18b7d6b8235eb67ac6aea, 0x5d0238000565440d008bca013890342dca08b7c0f9c94e15aa042ab00a00aab54c462fede14663ba2183489d0e400000db25878900458c3db830f89d40d20000281103eaaed28343920240117ab8c27433856810f283435d, 0xb5c24c4f09d7193d5481234ec170c112e13c0003305308807c1a0090042b19606b0b8e049709e00005cde08e0000140881f5576941a1c901200a043cac481a1382dcad41c8471ddb645b8de03f3a81c8002dc4e16531de4d, 0x680b00281103eaac190da353912822c0b287271cda50cc14c222b909227aa85e31a016ae15c31177445f26350b750505d7383761dcdd935c1240066c890280000660a61113f504b280140881f5576941a1c901200918808, 0x40b17f8b2092b0efd895c5a1105158aadc2782e87614cba109add7c22c4730521ee57024800587556fd80502207d558321b46a6822c0b280d0048020ba1d853123702170970760000043b0760005e14349713c000592ff, 0x5d084f16d55088156e10535ba342ab9510cc2546e0a60a5662c484e2a053dc78f71cc12400044c5a07cd4805022aaed28340120085898f0a41708506b6d41480000502207d558321b46a53f644a08b02ca0343938e6d2809, 0x5560ca822c0b280d0e4809004041068c25ac2f453123186171d60ff0920000881f55601404872064126818455801140000502207d55872064159516414736941a1c901200b1ca70c89652822df5802393f1a91b412726ab9, 0x59a8cb1509365072ccb8693802ce14d56c5a0dd394960580001a01f39239c29d5a0cd7e06117a02007808aab00a024192c3bf61604a8a664215460af0c73912c50804658a8162ff164c267a849058001618440a60140881f, 0x27b1f422800002c2c1b8001d038c0805300a0256102303f505605030580000084703e0000880503eaac160e8afa14c0280006807ce481101200822df81ce078080c20a619aad02c810f2b120685b8b7711597b215aaca1dd, 0x6ca6d47a1721ba68dbf070666208433573ec11c000051d014c048392f40b0a4522b72c5e0427d4bf40d690e30216bd7a0377535282dd410c83067a6240056cafb47a6380fc229d410d92704a81bf41802280018a11422800, 0xe4bd0051d014c16148a456e58bc084be9f47181001200a81ad2b5ebd01bba9a9416ea086408ad94da8472a6114000e80a6014161480730212fad21c6042d7af406eea6bcd9b0125ea915b962e9f6a505ba8219312002, 0xb0750435d0bf4174335abb5804ec9858000030098130004f409c04026000b7907792198000e33267b1bf05d00043867858000014320e80a60b20427d04c02824df60a41580007a61d6f42900000a190048026ca6d4a9849, 0x62f0213e809c4838c010640ad5f5d4d4aaf216c2c36536a2f4238dd347671bf2910e04245b331104219961f608e000048392f401474053058522915b962f0213e856afaea6a505baf3690326241c6834015b2bec0cd1b03f, 0xa44c5edc8455ba11c3fd26a6950677cf45aa0982daf0ae752962a32c556846458c05d6502c47a63924c16000ae78a80801c17a2f17f8b215c3fe0b03e3fc158cb2276961600000c24e158000392f401474053058522915b9, 0xb452d43480008e14c7382c013543125530b50782d00001928c2e8000581fd01526a697d16aa7a04c116b98120148cb155f855630a9117a62f6e58e49308e0000656008a000028091d038c1c8530205e8164081225213ea5f, 0x5891188860c42940db2c282200e78295c80500a0003ca2c2558800000b00280927caff26d035721d800072a701c8000e7058024130690e0e10394f50e400073d2a708b56b7571b101c8005a5b452d43800005809833da5, 0x5801404808b8d8914750356eae7268470000b0238530ba39c2d0724620200a5aeb5eb7c0a000059906d903f00a0240107610c1885281b2822bc14ce6544050c08946782704d88e028000bd522544238005b207e0b002809, 0x114000065581400000482c08e1683b6244632e80280212a3544e0e9368da849028138000160470b41d804e244622546a8050041880db6a5f66d04e00000a024010860c4da99618112a0023bd095ae24c005aeb5eb7c2d000, 0x6c811c000140a74d1348369b34d84e000950a116a9824b8c9849800028024160470b41db124a88119051c8050045e8472a22906a4498535659344e2d108aa116a9821acc9ab70a09ec9731501b9323a53188a50a6d0d8447, 0x976b9c0cba352170e89bb124da81402800005004847bf039c080530df892a982303eb0281847000050160050120091c8470b41da046249508c44509d10c1880d8931381156a0c15a23cc4ab2c7f63747364d53a17d7f952, 0x50b156a86d42613eb94f53574404ed020bce05673e11cc1700000ccb80a000047a540940a02c1ce0155be4d2743ce9c026012e1003281345696d10230b52f87ae28426e8e8c03805039011800561788e4ad50db3d403281, 0x4d40eb980a57eb3d692ab01c75e8daea021636fc0ee5af430070000180380700008e0b0028e7a714a812ab7c9a08c2e0675d13b0118000475b823d2a04b4e0160e700aadf26aef0284e8798261b255004802b4b6886c4be, 0xc822396bc9913a30a3b81f14008c1285c17e4cdd881f0009fa5d0090041f8c38226f23002e0002fa23cff3cd3760940027e974024011494261f8c38226f2300118006109fc0f800058014048230a61fd01526a6807efa2d5, 0x1a6171e4bce36807c0019e1d8170004ba858ec48f0232c0b30128250009192a25b826094004522d608c00009a06050074080a749afa07f5ab5ce9a036a6cb94eb9721e8098050052913bd752cf5a56366ca32c542f016239, 0xa6c02b152329b27300fa925fe2c8570ff82c7f82b1b0c82bf29e81a3ad9ee4b01f00005029d3404c028e600e06d4d83fc08a4cb56b98052913befa009c4811e81acf5a4b941b9d705e3d0b95a403f7e06124d2f542291025, 0x28e0940001405807c73e4d5fe03a04047a54b5479d385974d96e56a1782c9d61ddb280980e08e0cf696d10d858a0194083e9f1598942a21542b5a582500003a040149740b0028530ff49a9a1485ab7d01b07a04d3beb98bc, 0xa6cb72b50bc09e39f2085d0138925d005c9a2c812e2a464f11133d794f81812800028094d482c03e39f26aff01d02023d2a5aa3ce9c2cba6cb72b50bc164eb2ca27e9740240156eacc0194083ecb41689434a128485c7bc4, 0xc41e073e24974014012130fc3544e88e352714d68e95f606831800b1a0fa3bae87463603100001818c1f00001d0202381fa554e165d365aa0980a02c1e6b72ca0255d0e8c6c0250000500740808e07e952d51e60b29c2cb, 0xec0002381fa714a8e380e810b2e9b00904b40d7082c5c8b540a28404c39d3f0050041883c0638ef4216b89d0cf6568207e1b0a88c92819ccf80431d60c60000a01f08f4e29502601d0216a82c5974d804825a06b90e3ae1, 0x1211c0fd2a04ae683182c01d0229c2cba6d40d7259007d6323b8e7c9a0502d1721e871d7083709e09b20e244fc014be99211e1d83ebcd7630b0da1c470cf201196ac0c1fdf3960046000065760fe0003ea110fa0003ea08, 0x5c818f26d9007d1de8658c54408d408d8c741d8070000ecd083b0000022a43b0000460500484703f4a812b9aa060b07385a1e818cb900e8114e165d365c96401f47709f9356aa844fc0e0f388e68408c000bf266ec427800, 0x584124165af5783041b8145ae07e8601f000014072c2810b5542002012d9414d520582396baa218f59a7e117c5407c0000501cb0aa95f81ce14c615797520500002c0120502380e81007c73d38a5409965ad5a6c09681b9a, 0x18245c1356eae58a80f8000020981300054118813000bf039c612d6a100940000501cb0a042d501340df502ccb407d69023ae36316b83ebf014d1d01f000014072c2810b54160f55bf5bc29df847408c0000e01340df5005, 0x7c00073df802005007005b5f6795e0370000080280e584025b282936b2eb125520c80b11ce4111c2744308319c6483f37accf1de86246346201dc98904c00004d03004014072c26ca0a604552058fa94201f04a2382d0c7, 0x17a14c615a5af25ea911a804c028fc2fc0a01d647b32172209ab03e0009f89fa9891e0980000e00aad1610490138920402ca0607c135f81ce05029da506eb497253f07d7d2ba65e03e0002980900a03961624aa55383dd32, 0x1cb0804b651ba0a4da81c975892a906405807d7f83e4739044709d18e219189f619c649ab3f37c87f4a86678fd1863ba6c9149384049773d3640f80003e2c97f80200a039610096ca374249b54fd022a9064bf039c0a20d, 0x7f6aa29c52a0a818811aa2a3007c0000900a0396155203f3be810c10920b02983e08f936cbdf8028b7106da57940982803e00003032850000b75540470000240280e5855480fcefa04304164d917aaa2fc64d07c00001005, 0x11c1a40502306c734383c919808c0001f058014072c2aa42383480ac8200804db207e75039053c48190435fa46d7da9b0522d21c0518ccb5619811800012014072c2c49022a902c09207e77d025a8af060ad107c39c79e4d, 0xa9e08111b2c07c0500004107c0f8005bb0800f80001f00403804db207e75039023bf0308bd00558554a915b962f890320863ec0b21e9d5a7ec357248a4460b00000900a039616240041900fdb207e21afd1d446d7daa902c, 0x62ebc3112f14d7659ef80900000873df8185484bd010b5f6b8e80050000080480501cb080fa360280d83d0cdba00080000501cb0aa901f004026d903f3a81c811df8185488bd317021890320863ed0200a03734a742d702c, 0x1c000010e7bf03080503600b35e808095d5484bd01001c0f69b57b0e2afc42cdbb42b18e8014b161e6e456b01c0000655b028000010e7bf03081b0059af40404aea61c1ea81cf004aaff25dd09b603800002a425e98e5b9, 0x46216d28f02de04c09800004016fc0e70676c86120d01c8580f8130465bc42da601c0000657a04600001036a425e98e5b962f35e80aea5d965ecb2947be07c0000206c01473df818402a6bd010120381a2c618336c1e871, 0x1c01473df81840b01f0c469a0266d8c104e09c000021cf7e0610140f35caba2c407c00016037b2b65d7402c00000a9097a6396e58ba947be0dc00477b2cba016000005484bd5a5b44aa80f80000403afc0e70663090680a, 0x873df81840380f82700b484bd0105555e6ceae73a15ed5702ca034197a2d6a076417702c00000873df8185484bd2aa01d5e573d7b55d4ce1e81003e09ece9d000a0256d0c19e16401a2ca06f7d297d962380b000002, 0x9b6595618130000055780e0000065500d00000873df8185484bd01000a0380981f04e0b2d09d007e310048c107af280b0329b74d21eb4d5b4036cb83700a000015f81ce0cc6120d0281e6b95745025741f03f0000320003e, 0x4e000010051b439efc0c2a4344d3f4ba2f56e40859db18acc0f2c22a84417b0ce28a231c302400039c3983dbf03090680eaf74d80981f0644fd603960780905c37b44e05800002a6c39d6d07300b7e10687a72c4fed32c6, 0xb2eba9a6dde03e0ca6dcf31b447161dfb2b607b16d9d1f324a709094deffcfe1452ac48accba01be09c0000207a014053ca048b1a6d9655860900000207a029e50e7bf0308192c004856c13cdbb2cd34120000554868f5c9, 0xbf039c5ecba1845ea90db962e835a6dde9b64700881e794ba961dc0bf607ebed79c5a3687c82692538484a6f7fe7f09b920054dfc15000b708e0150000040146080d1cf7e061521a260f65d17ab72c5c082da02c028123ca, 0x4e0a8122d68ef41eca83ca6c3ac070500480000282c8d0acc08dc07660f00000200a0341edf81ce2f53f4ba1845ea90db962e836cbd96048f7c07536058acd36dc07dc338fd8240014f40f2c20580000102700a3040683d, 0x6567aef2ceb2d36d59974048000010e7bf004013aecb200aacb34d5d536c0891c0780000102cbf039c028bd4fd2e86117aa436e58ba0d7beacd36dc07dc7ec6702a0017e07380517a3090681f04c09c000c107a39efc0c2, 0xa7eb52cc589014046d34db07e058320aec482dca6d4e1061380b0000024101f80000439d73824c457e0085a102767b222ce79536c08abc07800073ae706c04c0980000401473df80203041e80d04968407536078b6809d90, 0x57136cab86fa82b52a7adcab8c9ce3d3204c000015f81ce0145e8c2a425e906c085a97cc1755e5b94d9e50360156981301600000812005c443bd78af0b2c0f00b2b5c8936c09ac60a004c000021ce1cd73805bf0836043ca, 0x1cf7e0615212f404d550165cf5ed570c1c44bb80980000439efc0c2a425e809aaa0475e41b2ea58d5eead03d18388978bf4b2c0b80b00000a091786225e3658098160540980681300000b110051cf7e06117aa436e58bab5, 0x1b2720118001cf7e008408a7f9a159d8c046000010e70e6b9efc0c22f5486dcb1741b40e782f457f8929b53f06c16c0fd9ea980803254f16e8c41000000401473df8185484bd2aa0475ec1b62fc46ab977282a0605800002, 0xc572cc5b9290b68c6a782000192c36b94046000010e75ce0580983400b2eafc0c22f5486dc820a2603411d36584366341109de8a2ef1fc3a58701000000439d6d2e7068016fc01006c038055a1c5f88d568a89b753011954, 0x4507f0e961c040000014db1cf7e06120d8114da9fe685aa0dacd82fa997099082404c000c182404800085a53048000010e75b41cd738130280d2fc0c22f5486dcb1741a058102f09df5b2cb02eae4a0411cdbc721920453f, 0xdf4d01b07aaf609a8193ec44bc6b610038e098000021cf7e06108500a364aa2c29745ea90db9a264417b0870345151a8260000080983400b2e873df81845ea90db9020b9c39ada04165f11590bbc470130d927c4428980d, 0x1855b325a3a9e60b000002a425e9786225e2b72cb02705c0a80000cabe09c0000204004c1a0051cf7e0610268114d81b53404e4705400ac5f88d56a82a06bc6b664b4753cc130000040800983400a39efc0c2058afd61157, 0x81303d1cf7e0610130280aa81af400a3d0b90250400d0bd521b72042046240587288e4db5ab7d05e02f65af34ff4f4376080000021cf7e06150800b2e8bd521b72c5c478d314ede953e7744cf401780000401473df8, 0x1cf7e008013b5d6bc0283445832010408cd136d1d2b45b563c1000000401473df802004d165aeb5e320d128106830a9097a62e29a6dad50db3c006c689de45c3be14322080000e7bf0308098340280981e82aa060815f813, 0x2004ed75af00a080128a660536da6ad4a0563e782da5ad1a037a09040000010201cf7e008013b5d6bc02c085a9662c4cdb04aad00881e7944e15d83d0d01301280000401473df802140ac782604a094004521a209800002, 0x164ade042d5be82f31505815d3d07fc161a47f82b19644ed2d4e122028000010e7bf030809d065ad3b8085afb5d63f3440814cadc1a01103cb19d9aed576b9ebd83210a078000e7bf0040098205e0bc6c781300000873df8, 0x2c000010e7bf030809d065ad4067701e188bd01a2bc02965f258208114d3222e702c0500031b59d5b16400a5e56f31bddf1ecc3ae73530400000101303c3100a034a02bd073df81854196b4ee00a2f40e4baa425e8082ff, 0xc3813d2381923c0140000202804e80cee1cf7e06152141a3117a034a06af01e816a6d4fc1b2aea6953039dc26420900b0000040140a013a02bd28180d1cf7e061521a263101a2bc39d2e8bd5b91b2bd8880dd450ede1261c, 0x2604071e59028ecc0507f0ce0500000200a04071ae2a02d356d64d0280000100507a3a29c126cb219c075a5b440a0098000057e0738101845ea90b17b720165d01c0273ba832d602805ad7daeb1f8b91ee689e00364a9fd, 0x8d0bae57cef01e8600b01e01e00002ae20e616ad7dae45838f340c841a1b540b9403c0029a07a06d49afa157766ba8e6573a02b3e6b9d72e0ea00407caef4c5f93881b22409f9b17920580000c01e03c0000200a55e6d808, 0xb56bed722c0739a06417a03c1b5409d00487b0ef4ba1b344c5081a688078000010ae090005afb5c8b06406d502e500f000004b08abcdb0100500980f02c0000280207ab0a6d97002038c5065947390403574ae604b15232, 0x220364078000040156100f02816ad7dae1d038c1ca0d2f47425d27e2a83646701a0959e1acbcb0e603c0000200a0f5614db01e17474045c821696a806add5cb1523295e03c0000501e1680f0e341a03c0000200a0f5614db, 0xcb25c280a709e0e696a0125d68600f0001d038c080160000140100f58536c2d5afb5c3a071839c5c8f73417aa42a72782c056f506c7ada5ad4180a0000040140b05a01e0e69080f0000140100f58416ad7dae0725eadc9d0, 0x18e2f00a62a46406326aff1642b87fc1692708c148280000040c01800000492814000009614db2ae03c0a00803cb417ad2aa06041712b705173c7700f0000080281604ab7f10ad7b1c0a000002a2d4617a82500001401016, 0x14f2ab9d74c554db11e2f0392e90602a644a6c2b3ec82d8186482a001482f082a0000080281601f020142f5a02079384db062ad151025a18b7d6bd8e03c0000100502d9644e970a069c277501440b516adf40f804ab9b2c, 0xcd136e772b4b1eb6978ad61234201500f0000041802a0000080280f8105c00b659473906e300803c0f69b03601c02a9c3ca6a2040505a500c0493f2ebc5f88d0c2e2a68190da82ab0656446c032fef242160675607800005, 0x220d02d5afb5c3a07184c0738b91e97aa42c5edc9d003c56d604db7672996a06c37eb9c39d1301afc64a9c33478702882c03c00000b7805800008834810f296a03d5cf96d4e01e0000080280f8100782d5afb5c3a071839, 0xb16b5e8734dc9a8243c2135320c00000200a078b8016cb203ee30082dcbad0c07c5ea9c017e4d4121e109a9905e0000100503c05938170cb203ee30082dcbad0c07c5eb2e8e5077532e08a39bb876c7c0e82f0000080280f, 0x60a8a8bd0055b32ece0314407880a17d41f935f90d2064c7c180005fa1d0190000040140f17002d96407dc60105b975a180f8bd41a27069b93504878426a64188000040140f17002d96407dc60105b975a180f8bd41a5cf, 0x5eb5571697d11e2e4f9c3b3fcfc9930db1422eb11c6308c08800005004078b8016cb203ee30082dcbad0c07c5eaa658f97d0620000280201e0780b659b8c020221702dcbad0c2e20f8bd463a7e020274088340d8b18dfd75, 0x40140783403c05b2cdc60105b817cee37e1b1100c74fc2741882206478826ccba1546d51022000bce3f8320000080280f0220780b659b8c020b702f440053268349dc1b0df8310eb2e8110442e0bad0c2e2020b1aba87c, 0x5d6861713b30f831eaadc20218b44ee41472166ac82f9dc880361bf0600516fe4d04573f21aff164a8a89d0a0622781f8dd8fcfc4be8240dccec1100000a0f0e238707e1341f800cd91681f80060a7081e000278e7c18800, 0x5453b812a17a146fc1fa7500c0000100501e0780b659b8c022ab16e1b4110b82eb430b883e2f50200d0112d4b316267755704c9c00350209c7283b8fb704180dd8060000080280f03c05b2cdc6011558b70da06804422170, 0x2e005b2c80fb8c020b72eb4301f17a8c79758b42209dc820181ecd90d0cb045a705ba060bc64d8fc064a38060000140100f0680440f016cb3718040442e05b975a185c4ecc3e2f59755584ea3900c0a281b2cb9e9c321824, 0x200000300200b0201eceea023116adf459e0d022828578b9d6ed3406a0da6b97aa43964045b962f5055505ba9403c0000cafc0200000500403c1a01103c5c00b659b8c020b72eb430bd4034087940a0150060000140101e, 0x333ba808c4068af15b81e1d19651064d028040000065e8b9d6ed34040078000054e0ad7112d9a82ae00c80000a0093f40801e3cd386225e0bc56c8e30723becb64babc834bd52105d3cd1d0bcae76605705e20c578ff12e, 0xa834a41723bb721ceb701ead81b0dfb947e2c98d183c860064000235020780000200c04277501188bd01a2bc56f3be340141d038c1ca0da0cb5b25d6c0413d69a2810e608c0c80000a00b2ca20c9a0500a00000401403010, 0x80280a01019f2c820000008028100334da044ba1e69c3112f05e238c1c8915dd92d0697aa421cc044dbb72b241a64c0c86d45ba0c19c68d7d81e00000802810b9e06479a7056b889782f11c60e66dab8c976590697a, 0x81003e9b2d5be8b29768120100240000200c014080094e0883268c402412eb7572b10024000020203a0718390134196b597b2c0dc04800004018080198114d81b01e9dc3116adf408ab2ad28205da053258e3072b5a83010]
private def sub_c_0_8 : List Nat := [0x4ee1220b03603f3d04887317a837049b76b6066c181e0019b22c01900000803521a260365d17ab723657b1101ba8a1dbc24c380400000204e3a071a0d0720cc3cd6eae6a04ae83e01e0000100600a04004af09dc3101a2b7, 0x1e2f4e700da2604204536c56b545e2ca01d5cf2be2a4656748ba7703ced4d41a30320640000200c02402816a02bd28183d0723101a2bc01e7380853601c38c13c0859595ececee5ab5cc068e8a0cb5b15d212f4c5f15117, 0x5cf77acf1ca9740e69097a62f6e5e9b4d06809d5a2f68114d96aad2ae67fa81e2a1a80355691703d058100008a40780f00079ee648b01e0000080480600a0e69097a62f6e40b0e31d13ba808c4a0cbd01a0275ad40d5e03d, 0x10baabe873bbd6781c97a346374e54ba0ef486dc8e30400758fb191788c1a01d21ca0800000900c0080c839a425eadc820044305a680d9e674c5d0200000080c83404ead17b0bc8100880000600402474019010baabeada, 0x4a0d0112b47a6078abaf632210b030b7c5806804000012018010ffa425eadc8c137e03679d993a62e812800012008034ba073484bd5b91d038d06b2603ad6cb23a0c383d28180d3f88bd180270460000280601200874019, 0x343fc0c83404e0895a232b32bdab9c085aa078000090040187fcba0337781cd212f56e412834044ad1e981e2ae647030d7c587491401a000018048021bb2e80cdde073484bd5b91d038d068085d55f6cf2e70e60807f823, 0x1d00d013ab45ed0216554aa6c0f57385ba82078000090040680c9ca9741dc0eb1f03c0d013ab446536eb9ad5034000014ba69a466c4d9903c000048060052e80cdde073484bd5b91fe0680f1bf45f3cecc9d21bc06800002, 0x3949faef039a425e98b8161c63a06e808cef44c60d03a100d0b90f457eb595a31ec48604fbbcd28250053c8a7d60200000900c0086e819073484bd5b90100680f0c169a036799d37a62e8040000040e69097a5540658bdb9, 0x24010060340200c9ca9741deef039a425eadcd032ea5c87a11e28e749af80800000804806010064e54ba0ee0e69097a62f6e40b0e31d19de898c1a07420e29750685c87a2bf5ac10ca384fc48cac0d00001201801019, 0x69a0f66d83b238f2808808000024030020337781cd212f56e65d01a0100340f020068d3517cf33a6f4c5d00800002401006073484bd5b90337780d00801a07a5d2b44500801000000455de81fb16c080000023a47f30e01e, 0xee3b5a68125aa1b50210c6a02ec06206a6871d7505001800006020018000628200400009ec8c04000004806004014046590680441d0c4182d3475cdb02e078000017000680000900c0081c97aa436e58b819010c70078c1, 0xda8101e820014088098c214008caeaad6ab35c1253472883806000002384118000040166d8125ab0232c81a13b71918a930442aec456e04400000b1404400001005cb3448338700400000300200a0240f11c9b60204d5b2, 0xc00804220239964060c74fc274a01e232408c00002012014044f007ae504680c810364aa4bacb37191cdfa19c649dc90cb0617d9a81e0000048401a0000080280900c0232c89db640680f11c9b6032808c45e804a81ad5, 0x120232c80c0684700d4db18e9f84edc65aa1b6044f02a80f4098c20b2281408810e60787526f0477783b9ca5b48608618112823de681e00001403002011966e326f01831d3f09da02880e70231ba9b0194472fc08c00005, 0x11966e31f603c114610a0ae95cd1911c18e9f84ea394307f537a7c63d2f0fda8a2254581200000a024030022380232c80c18e9fa5d09db8c3a89526f046502ef1ca1ba860c0b7988f091361128ef3913682300001403002, 0x996a2a63516b3626c1694567608c2e0230004f1d9023000014030090040325d008cb371b20a3906807aba573c548c8119f619c64a53c8a048bd2ef0254409180f000306094128001611d81280000c0140100c9740d0118ce, 0x100000280900c0080f0c469b36c6083d238045e52c30119051cd6eae2288128000038d0120000120180280203c311a6cdb2383041e811794b0f16dfb5d4030e5077bbc0232c8c74fc276e3641472860fee1c4dec7a4b8dd, 0x462eced929341c0cc4201800002002e4d5651decaad70180000280900c00804659b8c274064ba4fc31c0f0c41837783bb4d3940f66d91c022f2961d55046604731f66f20920b5dc1ba0953e424030449ba4f7a2c18435389, 0x72808d93089346ed411800cd91501180000c024010340223041ebca5860626d9577669f806ca85a81b0dfa310183a8740e30983544b07317a368fdb9411606c44e0a67a078000060120081a0111820f5e52c32ae030718e8, 0x1c61e00baa23440986d50b09cb5ca6b6d02e0000400200a0181a02308815401a091c684f2c96e13a31ca48388fc3981180000c024010050680446083d794b0e6d957766b503600c1d038c1c8732f54840c20d17b6e6899bf, 0x8029574620f53f00d9500687565903e3a13b07312ca41ca1fa03e00004005012008030341881102a80341238c3c213cb25b8862181cc09000006012008040051750581a0111820f5e50c49b73ed61dc00895542a803, 0x120180282382c0d0088c107af282401700f5c56a2ce048b0c0c00c7666fc740736327c2c1807000024030020100141a0111820f5e541609005d6a2ce58c0916195776607c12e4d5651decaad702e000740e30e60ccf8025, 0xa0181a0111820f5e50c404705803d6e17405c22556c5b5542a803413708718d00f084f2c96e13a31e5d1a21b45242747e1f6530730606b863c0eca700e000030090040d0088c107af29618189b6ecd6a06c58c07c0b800, 0x64c4b844bd7770235a40170000240400200a018038340223041ebca188112ab62d0aa00d048a21c63403c213add964b709d18f2e86d1498fc6044a0e63ecde63dc161746882712c299179ae0291361ac1600700002404002, 0x40d0088c107af2801e413d8650740e30aab0c0c4db974b50dfa7500600003009010008028340223041ebca18807822556c5b5542a80341201ee10e31a0b6909a6f92f964b7088262a204e8da02f1ed3e557ab2b5001800, 0x16c4405800010024034089de0d808503c48bd006027594b4acf010000ab407050020000048061820f403bcaa6c02807007000018048021820f65d00358536cab81a5a86fc060101d038ce186f4ea1cc0380001201802808, 0x4968010000200280b07b3bc07812044e9d610100000240400500c30681cef01e0495f80c96602c0000800c024018079de02d5fc68a0601c0000901000a04010a6c0f71200c1d038c1cae7a10acb25d6c9e602c05800, 0x7954d80500e00200001010016005611559b655c060392f54845ae0614a054008001c01b19a0151fe0540004102a054005e9308868f3330132444d08c630cc298209812e86c1589f67a6300a815000bfada01531663aa8815, 0xa70308502812ba0310995f7060380000800b1decaad701800004806004004018c4182029614db026b6a9a3b35d81400580000c0246083d7954d80500e01400002808b2f936cb03906e01c0000300e004008000160f408001, 0x240023dc16090d70090000100140100c4279646389d0289f9cda813449b8080000100140100c29284f2c8c713b7180a0c2ca5a2022aecb4b68807a813451ec07800add5c96280f0000080280800200c0380b01e04b2c820, 0x18e84ca480f140048081052995d2b9e2a4640041c1e4c1291a224a7052374673e20020000701c0030585d04e1938180080000a0080400c29284c0a078cb231c4ecef97428008574ae68c8096093ff1f8fea7c7e637489c23, 0x9df3fc050bf1b2b085a1104500040000501000804801c9a0e69097ab7365acba5d476c5d5383d01c00f15c680160000400901c00c05cef0023a071839032b696b50807b1a0488010000080280801603a5d659c82032e309d, 0x2c048005b34660400000e01ec5c078000185e80780001800a9080e00002c1c80c00000402a39016000008031c4028000010ba00c000050120200100600603a5d001b2f936cb25d1c60e51d97aa436e58baa701b44def80b, 0x2165d2eaa700e01a83ccb00944e3404c0aa3680f2c3486440ca0a41f606d9f00200000401821024000058e301a000070050020240400a01e01809596b2e01c0825d54e035ef934a260725d0bf168489a584f15a0180000b, 0x202c48805000004030035b40040000b0320180000407a01400002018026840040000040180d5ac0080000100a0240500f018022cbd964ba0415383d00d41c0162b0020000600101e024058080060280700200a03409596, 0x200802ac30020000100d0060202a8020000100300176600400002068018000020220100000500c010014680040000100801941c0100000c01c0603700c0000147700e00001008b2a01800005]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 4486 80 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 707360 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 707360 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 707360 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
