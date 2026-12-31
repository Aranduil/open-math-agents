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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false), (31, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 707360) = true := by decide
private def sub_pt_0 : List Nat := [0x1b0630003e24b0007614b0007604b, 0x3c06300063063000330630004b063, 0x56163000331630001b16300078063, 0x5d4710004947100c02728b0005a163, 0x418710005d67100049671000396710, 0x49c7100049a710005d871000498710, 0x5a4710005e0710004a0710005dc710, 0x49681000396810005d481000494810, 0x49c8100049a810005d881000498810, 0x5aa810005a4810004a0810005dc810, 0x396910005d491000594910005ea810, 0x5d891000598910005d691000596910, 0x5e0910005a0910005dc9100059c910, 0x49aa10005ea910005aa910005a4910, 0x49cb10005a4a10005daa100051aa10, 0x4a0b10005dcb100059cb100051cb10, 0x520c10004a0c10005a4b10005a0b10, 0x59cd10005a4c10005e0c10005a0c10, 0x5a4f10005a4e10005a4d10005dcd10, 0x5946180051461800454618005a5010, 0x458618005966180051661800456618, 0x45c6180045a6180059861800518618, 0x520618004606180059c6180051c618, 0x568618005a4618005e2618005a0618, 0x4588180045681800454818005aa618, 0x5e2818004608180045c8180045a818, 0x454918005aa8180056881800526818, 0x4d69180045691800594918004d4918, 0x598918004d89180045891800596918, 0x45c9180059a918004da9180045a918, 0x4e0918004609180059c918004dc918, 0x56891800526918005e2918005a0918, 0x59aa180051aa180045aa18005aa918, 0x4dcb180045cb1800526a180059ea18, 0x526b18005a0b1800460b180059cb18, 0x5a0c1800520c18004e0c1800460c18, 0x526e1800526d180045cd1800526c18, 0x494520004545200056931800527018, 0x498520004585200049652000456520, 0x45c5200049a5200045a52000558520, 0x560520004a0520004605200049c520, 0x5aa52000568520005a4520005e2520, 0x4d672000496720004d472000494720, 0x49c720004d87200049872000418720, 0x526720004e0720004a0720004dc720, 0x594920004d492000454920005e6720, 0x45892000596920004d692000456920, 0x4da9200045a92000598920004d8920, 0x4609200059c920004dc9200045c920, 0x566920005e2920005a0920004e0920, 0x4daa200045aa20005aa92000568920, 0x45cb20005aaa2000566a20005a4a20, 0x4a0b2000460b200055cb20004dcb20, 0x460c20005aab2000566b20005a4b20, 0x5a0c2000560c20004e0c20004a0c20, 0x45cd20005aac2000566c20005a4c20, 0x566e20005a4e20005a4d200049cd20, 0x567020005a5020005a4f20005aae20, 0x49462800454628005eb320005ab020, 0x458628005166280049662800456628, 0x45c6280049a6280051862800498628, 0x520628004a0628004606280049c628, 0x5aa62800568628005a4628005e2628, 0x456828005548280049482800454828, 0x45a828004988280045882800496828, 0x4608280049c8280045c8280049a828, 0x5aa82800568828005e2828004a0828, 0x55aa280051aa280049aa280045aa28, 0x51cb280049cb280045cb2800568a28, 0x568b2800520b2800460b280055cb28, 0x560c2800520c28004a0c2800460c28, 0x51cd280049cd280045cd2800568c28, 0x5693280056902800568e2800568d28, 0x516730004967300051473000494730, 0x5d8730005187300049873000418730, 0x4a0730005dc7300051c7300049c730, 0x45aa30005e67300052673000520730, 0x5e2a30005daa300051aa300049aa30, 0x51cb300049cb300045cb30005a4a30, 0x4a0b3000460b30005dcb300059cb30, 0x460c30005a4b30005e2b3000520b30, 0x5e2c30005a0c3000520c30004a0c30, 0x51cd300049cd300045cd30005a4c30, 0x5e2f30005a4e30005e2e30005a4d30, 0x49aa38005a5030005e3030005a4f30, 0x49cb38005e6a3800526a38005daa38, 0x520b38004a0b38005dcb380051cb38, 0x4a0c38005e6b3800526b38005e0b38, 0x5e6c3800526c38005e0c3800520c38, 0x526d38005dcd380051cd380049cd38, 0x5e6e3800526e380051ee38005e6d38, 0x49aa4000569338005e703800527038, 0x5eaa40005e2a40005daa400055aa40, 0x460b400055cb400049cb400045cb40, 0x460c40005eab40005e2b40004a0b40, 0x5e2c40005e0c4000560c40004a0c40, 0x5e2d400049cd400045cd40005eac40, 0x5eaf40005e2f40005eae40005e2e40, 0x5eb34000569340005eb040005e3040, 0x5e2a48005daa48004daa480045aa48, 0x59cb48004dcb480045cb48005e6a48, 0x5e2b48004e0b4800460b48005dcb48, 0x5a0c48004e0c4800460c48005e6b48, 0x45cd48005e6c48005e2c48005e0c48, 0x5e6e48005e2e48005e6d48005e2d48, 0x569348005e7048005e3048005e2f48, 0x566d5000526d50005a4d50005e2d50, 0x5ead50005aad5000568d50005e6d50, 0x5e6f5000526f50005a4f50005e2f50, 0x569350005eaf50005aaf5000568f50, 0x526e58005a4e58005e2e58005eb350, 0x5aae5800568e58005e6e5800566e58, 0x527058005a5058005e3058005eae58, 0x5eb058005ab05800569058005e7058, 0x5e6f60005a4f60005eb35800569358, 0x5e3060005eaf60005aaf6000568f60, 0x5e70600056706000527060005a5060, 0x569360005eb060005ab06000569060, 0x526e68005a4e68005e2e68005eb360, 0x5eae68005aae6800568e68005e6e68, 0x5e706800527068005a5068005e3068, 0x5eb36800569368005ab06800569068, 0x5eaf70005e6f70005a4f70005e2f70, 0x5eb38000569380005eb37000569370, 0x99462010b9062010a90620109906201, 0xa988201099882010b9462010a946201, 0xbd083010bc883010b4e220109ca2201, 0xb9ca3010b1ca3010a9ca3010bd88301, 0xbda83010bd243010bd8e3010bc8a301, 0xba0c4010aa0c4010a20c4010920c401, 0xb5104010b4d04010bd8c4010bd0c401, 0xbda84010bd244010bd904010bd10401, 0xbda85010bc925010b24e5010aa4e501, 0xba506010a25060109a5060109250601, 0xbc926010ac926010a4926010b4d0601, 0xbd246010bd926010b5126010b4d2601, 0xb4e27010b2507010aa507010bda8601, 0xbd248010a49280109c928010b522701, 0x5a883110bda89010bd249010bda8801, 0x62c8311082883110728831106288311, 0x5a8a311083883110730831106b08311, 0x62ca3110828a3110728a3110628a311, 0x62d43110838a3110730a31106b0a311, 0xac143110ab94311083943110ab14311, 0xab983110ab583110ab563110ab16311, 0x828c4110728c4110628c41105a8c411, 0x730c41106b0c41106acc411062cc411, 0x7314411062d44110838c41107b4c411, 0xa3164110a394411083944110a314411, 0x9b145110731451109ad4511062d4511, 0x6b1651109c1451109b9451108394511, 0x9c1c51109b9851109b5851109b16511, 0x73146110aad461109ad4611062d4611, 0x9b94611083946110ab1461109b14611, 0x9b166110ac1461109c146110ab94611, 0x62d44190ac1c61109c1c61109b98611, 0x83944190bb14419073144190bad4419, 0xbb1641906b164190bc144190bb94419, 0x5a8e5190bc1c4190bb984190bb58419, 0x62ce5190828e5190728e5190628e519, 0x62d45190838e5190730e51906b0e519, 0x83945190bb14519073145190bad4519, 0xbb1651906b165190bc145190bb94519, 0xbc1c5190bb985190bb585190bb56519, 0x83947190ab14719073147190aad4719, 0xab1671906b167190ac147190ab94719, 0xab987190ab587190abd67190ab56719, 0x72906210629062105a906210ac1c719, 0x6b1062106ad0621062d062108290621, 0xbad4621062d46210839062107310621, 0xbb94621083946210bb1462107314621, 0xbb566210bb1662106b166210bc14621, 0xa2d4821062d48210bb986210bb58621, 0xa394821083948210a31482107314821, 0xa3568210a31682106b168210a414821, 0x629272905a927290a41c8210a358821, 0x6b12729062d27290829272907292729, 0xb2d4729062d47290839272907312729, 0xb394729083947290b31472907314729, 0xb3587290b31672906b167290b414729, 0x7314929062d49290b41c7290b398729, 0x629283105a9283106b1692908394929, 0x6ad2831062d28310829283107292831, 0x83d2831083928310731283106b12831, 0x9b148310731483109ad4831062d4831, 0x9b1683109c1483109b9483108394831, 0x9c1e83109c1c83109b9883109b58831, 0xab14931073149310aad4931062d4931, 0x6b169310ac149310ab9493108394931, 0xac1c9310ab989310ab589310ab16931, 0x8292839072928390629283905a92839, 0x62d48390839283907312839062d2839, 0x83948390b314839073148390b2d4839, 0xb3568390b3168390b4148390b394839, 0x62d49390b41c8390b3988390b358839, 0xab949390ab14939073149390aad4939, 0xab589390ab1693906b169390ac14939, 0xa2d4941062d49410ac1c9390ab98939, 0xa394941083949410a31494107314941, 0xa3589410a3569410a3169410a414941, 0x41082000390820a41c9410a398941, 0x61082000590820005108200049082, 0x5b882000538820004b88200069082, 0x5c082000540820004c08200063882, 0x6d08200065082000648820006c082, 0x4a102000421020003a1020006e082, 0x6a102000621020005a10200052102, 0x4c102000639020005b9020004b902, 0x649020006c1020005c10200054102, 0x4b202000432020003b2020006e102, 0x6b202000632020005b20200053202, 0x4c20200063a020005ba020004ba02, 0x64a020006c2020005c20200054202, 0x5bb0200053b020006e20200065202, 0x5c302000543020004c30200063b02, 0x6e3020006d30200064b020006c302, 0x64b820005c382000543820004c382, 0x4190a0006e5020006d40200065382, 0x6190a0005990a0005190a0004990a, 0x5c10a0005410a0004c10a0006990a, 0x6e10a0006510a0006490a0006c10a, 0x6a98a0006298a0005a98a0004a98a, 0x6498a0006c18a0006398a0005b98a, 0x4c38a00064a8a0005ba8a0006e18a, 0x6538a00064b8a0005c38a0005438a, 0x539920004b9920006e50a0006d40a, 0x541920004c192000639920005b992, 0x65192000649920006c1920005c192, 0x63a120005ba120004ba120006e192, 0x6c2120005c212000542120004c212, 0x4c3920006e2120006521200064a12, 0x6539200064b920005c39200054392, 0x6e29a0005ba9a0006e5120006d412, 0x64b9a0005c39a0005439a0004c39a, 0x63b220006e51a0006d41a0006539a, 0x6c3220005c322000543220004c322, 0x4c3a20006e3220006532200064b22, 0x653a200064ba20005c3a2000543a2, 0x4c3aa0005c32a0006e5220006d422, 0x6e52a0006d42a00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0x40006e5320006d432000653b2, 0x67400000034000000240000000c, 0x9cc000009b4000009a40000067c, 0xa2c00000a1c000009fc000009e4, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0x100400000ffc00000ff400000aec, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0xfe0000031e000000ee0000015d]
private def sub_c_0_0 : List Nat := [0x79cf28003cc792f2de48007d2f21e4bca792001f4bc8792f24003e979a1903200079af31eebcd000f65e43cc7b8f34003cd7d4f31e60007d6fa5e6bcd000fa5e43c8000f69f4bd97b6f64003d97d2f69ed0007d6fa9ecbd9, 0x794f61e70007967e5e53d7794001e51f97acf2c003ea7d87e4fc800794f21ed3d5794001e53c979af51e5000794fa9f5bd3794001e6bc9794f49e5000794fa5e63d1794001ed3c8794f41e5000798fa5e53cf794001f5bea, 0xf25e6bcc1f242904225000f31e405e7d81f8340a54002d4fb932266885120000fc1a0b796f000071f5a250fc0000e3eb4481a0003da7d21f82f05e000f25e6be90bc1a10c05e000f2cfc9fa038070003ec7d47e8fd000, 0x44442d1321604e4c914a0605229cf93d2000fb02f22444a801053cf3ee3286421d7a2000f91f80c0f400005e2de7e9122083e60a51103606e87d0f8000fc1a1f620a4204cc5a1f74140002f07e0d089112a002644cd10bcf, 0xfb03407e0bc5bc0e1fa3f2891e79f71687f112a004147cd0420943ef41e8a114442a0c62124288641a90b45209d13a1f0005bdf6222422490859f40fe259e918c4508a4001f93f48a114827450000b79fa3f21f834211, 0x3ee8405a219000178b79fa4487cde7a194440d81ba1d4566a01b8000bc7e9121f379e0a41422843262d0c8007d81a03f05e2de070fd1f9448f3cfb8b43f88950020a3e6f4508a221508490a0352168a51422731809d0cbd1, 0x42083d0480e432f60070002de0dcfd01c40e888ff1f21f80d90920a000fb03f0682de0702f3ca448f3d129f74002d1051fc41e87de88373e4f410306a4442010f0813fe864533d806e001e4bcc7d81f8340f9400804998a6, 0x248630fa07f44c808003ec0fc1a07d2212647dc5a0b542083c53061000071e505f7b07fc7d05f00081d0500e0c00002f0370c20390200e000fb04b0603e2038070000fc0ddf601c0d0f31e405e7942d04b0613e87fd010b5, 0x1681a4001fa7d81a01b0803e47d453924420830fa0b50d282c348003f2f31e685e3f4fb03f0682148001aa0206c6a04020744c7c8fa8a7248840fa0b50d27dd03132350000fd03640e81c000801947c9038002defb108a22, 0x2167d10687f318858308003f27e9e6bcc0bc5bdf607e0d00d515218438429002133ec1850a06940e845111243180a4859f40fe2590b1f226429d03061000f31e685e3f27e8b787e0d06a01390a4001a508a2231842d05a0c, 0xd20000e1f93f40dc2f06001c7e01422306a0d90d85f406184351f34500a407000798f69e405e03829463a010c23e9090610007e4fd3c97981f83405e2defb01aa034541847ca002667dc5a0b541e8410ca0742884511124, 0x7b4f202f0687d8180071f205088c1a8690fe29463a004382d4999f701c000fc81c3f45bc1b85e01c7f8f906005088c1b0350d286c7e1f344a0a50a2282161fc0016f0bc0dc071f23fc1802f8613e689414a014503e885a14, 0xbc180fe9f5000070ff9a80001807e10a0005bc0705e4227f8408ca3fa3f0001f93f40d47c80079c1fc5a8000d21790087f00018112869000f31e400e0bcfb03f06806e294752003ee4c899a200be184300000387e8fcbcc, 0x1a03f132438001f61f7432000070c91920003407e16884c000694288340006042083000060412828001fa06c7c8650a74208240000e19481c000371f48080005e4067f4000370be7e0001a83ea7e0fa80001c2a0fc000, 0x14c0003421d266878000690bc8010e8003f08083fa02000071092150003e4852153ea7e0fe87f40432506a07216869139fd00082914a1a0001802f1f3414000b7a2240e000850f910281d0520c41a84c64a024328690e0c9, 0x44a801142083164cd0b1f71902d108a102162a10a18b00032503a130007d45aa051923240010a3ea7d4002052144280020240a8140001c446814000a63fa808001f93f409cfe80016a7f50aa0240a299062134328710f220, 0x79e00115bca79c001f61f47940010f90a2488ac002214488980005e0c07f11200043e4291022100003853a2000087906a1f00084c8520b43c0003010c4160000707e0d062cc610c150841058b42180002f3ec0fc1a0b780e, 0xf39eb8737b0001e8bd543e325eb3d27ae001053d27a4001028f97ac00109bd4318f54002137a6f5000060316f4c0022679c259e88003ea8143a39e000fa5ed0720e4001cf39c73a761ce80073ee81e7bd0000899e7091, 0x2de1780e2257e0430ff2110d4810358814461a8003ef42842df80000385bd091ff3fc84440bef000885063ee000885f5bed00018107beb000f7996bea000e09c0381392f74001fa3f211dee0000e4f65ed80073cf61cfbd9, 0x4203341d93948cfe8003627f0fe4003616c66e1fc0007bafa9fb3f7000fb5f73f31aafd1faa497ec0001b9437ea000fd1f9084fd0003f2192f590dbf3000fc50f90a1f6fc8002217e0819f8800426205f80000c01a840800, 0xfc1a0ab402000f7991c01000f59ffc00000f68cf3ff000f59eb99f7fc001febd6454f580022643ef5864a1a7fa001ef3f77f2fedfe000192fe9fd80001c1a43016f0387e4fd0374448448621206a850350a740c3ed0da0f, 0x423038003de7bef86068007c6769a61e13c902de21d1818001e0bc27867be05800808ea604c0a00101603408497024003f380f0200003729b01c001fa3f212a030007dafb871405000e99d2ba73cf0100022679c21a01800, 0x64e7020a0002dec41880007d2f683c41300103903a0b41a491e5220448258f689452b0480016f52aa540021d823044003ec0fc1a0fc9fa2647dcb616b163041dcbba49812e088000fcf2c9712d7730400003729303c0016f, 0x7750560b00006e7e4fd14f1c612d26415000d91b2c0281c81d05a0d248f291022410c6e10a8f94348a9e998c12cf499d34a52a75a09b59620645b0414828001a5b67371050e11c87bd050001c2390cb0e4000652cd4ebb3a, 0x798f348341c000f25e6bcc7903d0830a054b06c00213833068003d38306059f419000f34c04180003260b417000f72072074168351020c7d6375fca151f2205030fb43703dfd3646cb008923ca448218dc411825050f73b9, 0x83476a0dc2384b030000b514cfcdf6c2484a000760981fca7e120008410861141f846001f4bc90b10880021c7aabaa108007e28710e000839082100007a90760f41f8400002f06951307c003e979a19a0f00079a6160e800, 0x1a10e95f2be001ebbd61930a0c8bf96c8fea148007b464214000846d32069da7c708c003f966d05e0d4253b506e11c23000f70f0c0b3a2f11e29c538909a1380070ae19fb42600100cdc3dc35a6ae0540c81afe59b417, 0x8046e201c0c70eda613c238526a6153f983509a12c2c85b0b93e40c000899e708c85c0003f0682bd0b40042b1da4015142c000f31e6900200001e63c91da3b4003c8798266158007aef586495f39466586c2a0005bd86b0d, 0x7dd056190001930c21880084f0be024300000703480e2de1801b9f93f48451110c42829d0820f1ba8481a86a40c3ed0d94d1c412a17c2f0007e4fd03708e52525c2f000ea1d49dc84e002069a984ef8da61da84600200bdc, 0x86cede19431000ed9da3b53db0d8003f96c8fee1a8007bd034d4c337c70d0003296786ea198007b86ae11b483c6791e33c73a30c4001dc3baee9dcc32846001ee3fe8010319eb3864b08dc3c313baee9dcc32818001f9bed, 0x1530e4003f324a494003cb24a494001f979603c0780018504c61a7a0001783027a186001f7205432f5e1c0c2186edc61000790f6860c380008710ca19000fe5fdc3669f0ca1b8007b90c6054347f30d5fd9ad7eecf2199dd, 0x416834923ca440890431b842a3e440a061f686cfc07f43489df5a0c7a70f60abb930c76a1f36d83306e122a54fd08a1f8003747059643e00003872c3d000f50c243c000f34c218400003c92c3a48d0ec003ed8730e8003cb, 0x3b50f9b6c198491013f43d844a96208007f2fe9b23658046e103c0e4168547ca0d102881030fb4367e03fa2443489cfebd387eee8c31da87cc15b68fe8331020dc3f0000716644000007182b05000fe5fd3646cb00a07207, 0x3f40c6220004fcb0609c4300081e0720b42a3e5068814408187da1b3f01fd1221a44efad064248809fa1ec2283ca96210006c8d960140e40e82d06924794881120863708547c88140c3ed0d9f80fe86913beb418f4dfc986, 0x81c40c0e4168547ca0d4408910d2273fabee23b053fa00103c0e4168547ca0d7a6630923ca4408904b3d24190f554c22888a3d2f8730c900622c465db11c003da325118003c9275114003ec4be97c0005e0d2a3d47800, 0x1f686e07bfa6c8d9601124794890431b83f01fd0d22a44ef4cc60967a46a21f92288310881c19678646218ec1303f8fec1e51e1d03240188f12177c455daa9e249fd000f21ed0b98920021c446552b5e22c48000f34bac47, 0x794259e94241d82607f10383305a082a98706a19e1910fe000d42d935000103c0e4168547ca0d102881030fb4366a1e9c1c83b07a0828f5de1d0d40003b50f9b6c16001059ee40e40e82d06a20418fac6ebf942a3e440a06, 0x4180002f0604f27f4003e9124248003f37e3040fc00043e428911a8000fba1e8f9000324fe8810003243f87f0007f5ee40e40e82d06a20418fac6ebf942a3e440a061f686e07bfa6cad90dc1f80fe8910d22a44ef4cc6124, 0x1d6a38003f2192bc93c800192c41120007b90c9dcbf97f6fde1bc330fe2047c9a83f030c4f41e434a951000016a29881a1a0008d54309242a0e91c89e4622780020a0740e8001fd4182790a800790f304f09e00017834a8e, 0xde1bc003d18710fc0016f5230e0000c961b0900007e2b25640021f21448df580078af1cf0bd3000744eb19c760eb5883ca7a40003421d2dcf28000c9620c400016f622c4000205338670000b57e6a38763f951c001e63c9, 0x89a000faa050fa1f4003e97b41ee26000790380700007db12a258007962ca250003f2f2c0d01a000fcc98442000f2c98130000f2cb0160000fc49b13600087966acd00007166acd000755b51c62b30921f86f882001f4bda, 0x448ce9a51f84f2a39e93d33defae20bad59a4d8b044203512d3ea1a836a916a8e089ea95100000fa9381243683d13461c4e89e001eb19d89c0002f0604f7134000a6048090001f90480900044c0fb135e207d000f39eb87c, 0x3b4881a59d1816785d8441828205100001930520a0007a705e1e24c882001f6c3c878001e58b0878000fcbcb03105c003f37a6f4c003cb25af4c003dc8190d1fcbfb7ef0de19c293b4f6d3d41786b00cdc43b8790c9dca20, 0x64b0b6171c953313c003d1532a640016f532a64001ba6dade2001e9712e8ce7ba300101204c36864ee1dbc278620003f0682d05a00022679c24c49800756eaa04c0c000f7206431441011d4409440002063dc868fe5fdc37, 0x7b41b22900080455db34500001a10e9572ae001ee22081901204ba835679c4996886af7a18ba389f140e8c5184ed20f1bc578e709d1800774ee6194510010d5ef404812ea2059c2760f1a191e3774d2213c50001099b6bfe, 0x1500010ea0a032064003cc7923d0528004260a01b00001c178b79fa0380a111836422294f9a250528a10710b15085014000798f69e400e0bcfb0340a518e3a9001f63ee0a499a1814a001ed1a38a8001e43da16d14c003e9, 0x17834a858aa001f6bee1aafd127a28000cd5a59c04300010502241c001ea3d5438fb5eb2057dd074dd4335d4296114454fc0651b0a866a3546386f1d4b6d513ff17ce7cfb0007d2f34318ea0001783027118e000fd02a, 0x8ac0003421d2c87d8003d614c84dea3ee7dafc81b2053ea87c853d77e2899f98b53dcf78dd42886714e291f641c40e0c18173ec9ce88dd4302a1332350e88a1c31c9230da62a98e0de1496b2f42683ce020f3000f249a134, 0x7a8ff5f83f183b151ef1ba8510ce29c521e6764fb19f64f15848a287410617f2de643160798000fc4ba2c0007dcfb502a1f214ff5f80a616af70e88dd4302a11438637e461909034aab1e2ba280007e5e58128ae000b7a93, 0x7ac7d8cfc5a8b6001e8bce44cf51febf07e27662b0918b2e820c2fe5c6c862c45a000fb9f6bf206c814533dc3a23753329f1505f62cc59000809f9bed60c4c2252a18b20000e30660c001e63cd1fa8a0003d77acf45e7226, 0x43d0762a3de3750a219c538a4a391445a8b26057f2e353e4be228dd550e7e158d5156b3c4dc5a000f21e609b1360000e2cf59e001e58ab156000302a85500010e92f25e001e58ae15c00193c59732701c3372393164003d7, 0x3dd0762a3de3750a219c538a43cd472288b7164c0a9f8b4374798007a8fb5010a67ac8151428e3dd075ef42886714d71a9f88a2b970c5a607170180a84c31680020a0600c0001f90411700001c606c0c003d6426f51f73ed, 0x3248521f8a118160111372d9a308002dec3e300007a23262dbb93db1762f45f000f69f496f5381e18ac5e0001f83416b8ba001eb0c98a87ba2cc5a8b6000b7b158b40003421d2d9164003cb2544a8003d6426f51f73ed, 0x8c6001f9bd77acf459bc367f2d1e143537bc6e998c506cc6e1a90f32550ce291d933f15a310548c4001f4bc90a8150003f316af39133d67a24290fb377f30da0792a1e2e7dd01d912317da84508c30a2293668ac9f488c62, 0x8758ab150001a0b796433ec558a8007acfcc5abf98510d9ef353374cc5b34338a7149a3b378a06e1a90f381e4a878c6273e1513ea8e45118c798007acf51f720240a7ba0ec5473ee65ffc1887abf981aa00322a21122e, 0x6623cda81ee8b2d4888c6264b195ee0dd81efd9c308c18f156158f3000815eb3d47e6fb50e3f1688e7c543ff830bf80b12a15d18d6f41b8c90893f4650001f893464000fb132c630008750501602c00064bd77ac7658ac62, 0x892d1e1b353374cc46a0ab8cb0ae0ec546cd0cc79b373dd165a94622226e192abf1191922ac665c8adcbec67000fa5e68628cc001e40d08ca001eb3d421487df73ed7e6f39133f97bccde1b4288a514e19b536cc6ea2a41d, 0x89235233c6857ed48551ee6a0350000681542a80000e19f1a0003c879825e338007a8fb4533f97bd125a3c366a66e9988d415719615c1d1e719da845057e8a17cab72f2350003d67a8fb48521f79c899f8a1c7aa299fcbde, 0x7dcf391321f21484dea33781f0d9fcbde6a66e9ee0dd662fd99ab861a8d9a198f38cf1a1a91ee6a1140434691da4008c2a264e606350007e2899fb3868aa1bc292bf49315e348007dafb90cc367f2f79a99ba6623ce158ab, 0x70c3523546b18e1bc290ea118a9d5128e2071b23732533e148002d45a71b63700079844a3680079c8990f90a192cc5fb3866ccfe5ef45037021a348c71da46037a4961b15e360007e2899ef04f8cca9d6cc458d6001f6bf3, 0x14c2d5ebbd64388ae078dd7b81bc752a22071b8cfa6d4be296378007d89b5368000c0abd578007924e23600079a5ce350007dafb9f9bd47e2f39130a616af5deb33781e375ee0f37f2f7a1b4336a6d98dd45483acc5fb335, 0x7bd1ae37c701db114942d951d1913e46b0001f894128000fa5e48518e0001eb3d47e6fb5f73f140a7d4530b543837607c1d8a91ae353dc7bca9d4746c8c8abd7dc590331bd3807463240d602d43ec29536c6f000fb5f73f3, 0xfb5f73f37e0ff5eb3f140a7d464bf2426f521b4547f214a3541d1e6cde35b1c81e375ef4701db114942d951d1bd3e2702ae1d1a83193dd0c17b9da302db6388007d2f242746f000fb5f73f37acf51f8c1d8a91aa078dd, 0x8e2001f6bee7e6f59ea3fd7e0814fabf90a51a99bc0f1baf7079bde86d1520ec6b6391c553a8e8df1b157c720e88b5380100de3a97daf92b31ac0021d4140400800014c2d509bd421487c64bf263240cc0ad414a4897bc72, 0x8269c83a473566ad623c710002985aa137a8325f921f21440cc0ad35ea462398007dafb9f98a616a814fac0f1baa9d4747183d11e0e2a2206b51430748e2001f6bee7e6814fac0f1baf723907445a9c00806f1d4bed7c959, 0x5eec688ec77000bbd6a28e8ec001e43cc1411d4003ed7dcfcdf8a2179c8982933781e375ee3f95529314746f4f89c232157020d41279bc07ac95288918e8001f6bee7e6f51029f58d503c6ebde54ea3a37c6c55f1c461446, 0x1851d63ba465b2a7d7781083d11c8197d0e8be54028f2c0bf0ce99678ef10a08c55431ac003da32c658003ed7dcfcdea3f140a7d4530b5192fc9febf021487dfc8528d4cde078dd1e6a3a37a7c4e1190ab8746a11d8f6903, 0x6a0c94de474000178302784f00010cbf17dc4a1fcbde1db1c233c6f4f82aa323506a27b4de3526651a2388007dafb9f9bd416a299029f57acfc5eba197f214a3533781e375a39d17b83cdef4368d6ee638c701db11494474, 0x772afe220aa696d42341ed6a41f0003f37daf51029f57acfb9e73d7432fe59bbdc1bb03e1346b8ce14a353473a23cdef4365b2bbd78c1d83c1d1dca7833e675d9c748a03395fb5232d0f5e207c18b1343e00001c33867000, 0x8d719c2946a1e6f7a1b19d8a03397cb5288c1bc911bf5a8c9c3a1814f11c4003ee6a07b4de3526651a0ce8007dafc5f9bd640a865f733781ef706ebf67f309a35c6768e74479bde86d1c076c452505023887c1851522324c, 0x8e2ee5a8c5483ac6e3bb508227b97db528c91a16bae26bc65c3e000432f39133d143e429fcc677bd140670865f21bd3e4382311dc003f37dafb85a8a64324290fa053ea84dea3371bb03c3e3dc493171511038aefd9fcc26, 0x7e6fc50e4367730762a3517f214a3533781e375ee0f37bcd42089ee5f7190082d98c7114cbc6255f1c4003c929c65c003ed14cf59ea3f37e2fb9eaa1c7aecddee0dd81f09a35bf90a51a9a39d11e70d83e2498af1715117d, 0xfcdf6bee192f59ea21979c899e8b370f802ce580a85edddee0dd81f09a35bf90a51a9a39d11e70d9dcb518a907638c5019c2197db52661164e03b27627184a96d52d1c40016f52ca580007e0d05b4b68007dafb9eb3d4, 0x7e6fb5ebbd6192fe5ef3377b837607c260f9124294366a11d2089ed3790c1971a97ec2adb6b7d6f067e311f685f1acd03127545a1890007b4680d00006eada4e646b0008663587c8e31dc6735065c6f03e0006a4cc0dfc77, 0x3ba029d442f0f8001f6bee7e6814fa8a616b03c6ebdc7bc93052c2288a8c83a3125da40d472d48e2001ea3d68d50a18cb12000fcdf73ed192fe5ef3377b837607c260f9124290f3625140dcb528ee6fc55b0d61a001f73f1, 0x66072e178d76eec340000e1ae35c003da330660003cd2f45e8003ed7dcfcdeb3d47e2870530c97f214a3533781e375ee0f37bd0da1307c8cb12586bb96a31520ec71032bee32402020b65a846388a7ba312d74c2db62e1da, 0x2aed42181a93da250084653311c61597a81e375ee28e8d91909a3188e86f231256186ac41e8911969463880079032c658000c0ac5588007d89592b0007a8f59f68c97dcfe5ef07c3305e82946a1e6cde281b95f22ac0580a, 0x8f0001ebbd6438bbd5499f8ceb04ab8108c71e000060564ac8003c9284508003d47acfe5ef07c3305e82946a1e70da38ad95af116388007dafb9f9bd67a8325f8bfd7e08ade7226442149fcb3786cf783e1ba7723ce352fb, 0x51d1b1609578c8d418c1ed8611d0d49822691896e2b117f1c4003c87b42fc5f80079a608c10007dafb9f9bd47acfc5febf086cfe5ef07c374ee4cc17a0a51a99bc0f1baf7079c45284aca3c28e58255e323506307b63a462, 0x772d42181a93dad48cc17a8d43cc0580a65c72e179ca378e91d5b1836e6b9bb3a4000865f6c78156cba3c8000d02b23c0007dafb9f9bd47acfc5febf01930d9fcbde8ca1f0dd3b93305e82946a66f03c6e8f38e30723c2d7, 0x3305e82946a66f03c6eb473a2f7079c2b8cac35a84111287b638b528f2be4083a47ed0c14746f8c8c623a1bc33a9592827207a24528b0d000fb902c485af1a222b4b499112180007a8f5864bfd7e0149fcb3786cf783e1ba, 0x4a0000fc840080001f6bee7e6814fa8a616b03c6ebdc7bc92527c701db19d1a2304ab1bc3a1035b11c4003f30270c124c48000f2c93c3000087505013026001f6bee7a8f59f9bf17fafc115bce44c8861b3f97bc1f0dd3b9, 0x5e266d280007d89a9280007e6fb5f73d67a8ff5f80a616a149fcbde0f85ea351981e6cddee0dd81ec35d24485f2041fb436374ee58c47433aacd2810333a001029f579c89910bde48c93d4746f46a1d048c6e4a23081ea50, 0xe87018bbb37625f4ae9a75f80280021d2ba574003ed7dcf51eb3f17e6c35fcbde0f8660bd0528d4cde078dd68e745ee0f386c6e5d24485f20423884033b1916bc45280940ce800438fb902bd78c6919322508d0d2e222ef, 0x73e148000a616a8ade722620619005ba0122148003ec4ba02c003ee7dafcdea0c940a7d4533d77ac3cdfcbde68ecde1b3dc3a2376078528d41f0dd17a330ee58699d6a47b5a84505f204e24249016029984703970bd18377, 0x79c899e89d812258e2b19d0001f8341632c6001ccb72380574003f143e428530b57aef59ea3f98d4f797c85202715e133302504616baa251d1b081ad355e67e0c39f0f8001f8bd779c926380ed2508c21315f0a4c5c39872, 0x2f20014746f4f8500003d414cfc5f99b97f31a8050f37bcd1d9bc360f85e88044784c9422e1794931149414057eb954707c000f39133d77acf51febf06a402a1b3308ee725dcb518a87b84315d33ae89d019f830c8528000, 0x8d402879bde86c1f2231980df098bcc774a0ee60e87c000f450f90a84cfd9ba1798ae97586c6f2810e08c179000325f92137a8b617818161a001ebbd67fe67dcfa5d000fc5eb3d779cf7924a301db114941405deffc39b9f, 0x7dafb9febf079c899fcc6a0143cdef436372d483e4494a06e8bd3b95f27b63c0ab6611dc6b95d630dcc4319d0f8001f6bf97bd1261580a1e7098bcbf6156dd15fa5d61aa39280007a90da3ba50773074bc8007acf50dcbf9, 0x65cdd1fb052000299f6bf97bc94215c658f2afd7ca8e8cf11d4f97d608ade25250000fe5ef2505f23a880447280afd7dc67184a9d54c454a0001f892885a925974574a0001ea3d67f2f78bd1985f31e4290130a4001ea219, 0x5a840d280007acf51f8bf37dcf391305286cfe5ef35337509998bf666a3520ec548663cda84113dd1897db5264b19a3408c18e1f0003f17e6f50050f37f2f79a3b3786d1a83e35082214a1325088cbee0ebb93db1d0de462, 0x6cc9762a41d5f4b79872288b1165603216a0474dc4600f8000fcbcb02a054001f9042084003d679c898050f37f2f799bc360a50cda9b664ba6ea2a33184cfd99a8d40f86e04325051c8a1868520002985ac691da40236aa2, 0x1c501d822ae7eae14bc979000fb5f70d51aecc1820007a8808533ee66e1481080a02afe43e46a6070da0d8f31a8d4a3429f51d1be21c598baee5280003dc7b5dc8d4000f59ea3f17fafc08521f19202879bf97bd0da19b53, 0x744941a81b92f2d48bd19860057caec6f10cb858c128060001eaa1c7a2fcdfcbde33a5757433024e574003c97d2f2cb785124ea44938007a8f58533ee7dafcd9b8520420543e3f91e71a97d0306da6a60200a6e86e4d6ba8, 0x8df198432fa4bae882a87c2badd1822780de3a96b979000f51eb17a330b5cae8007a8f59f8bfd7e11c0768525005e8cc1286301f00005e0d2a302900014cf51eb3ce44cff5f83f10143cdfcbde66e148108150f91a97d030, 0x51d19d142da542314630007dc8150cbd7518314633c418a001e43da188a30000b57e6fc5133ee1e24a9fc9794a119d142fa4bae882a99d7330f55aa7283c5e4003f316afc51312a1e29f42a055740940003ce7e2899fcbde, 0x5f4c092ec1d838e8947855748000bc9b9370d98bc80016afcc533ce21487d133f17a8cdc180f1254d1ca280a1e6fe61b3521a85e4be8c64a0b004325d6a2e8891055593161d241d83ca3cbc800792f35f484e0c4b95d2000, 0x1871d60380016afcdea3ce44c298bcb501a8d499b8301e24a9a39450143cdfcc366ccd463545d128e90be8c60d89416500043cfba378c609c18862c685421b00001c594188003c979af69f484e0c41b16d04e000f51f8a26, 0x5bd4e979000f5d0c86c17ae7c5e000790f685e06c000fcc5a90a43e299ebbce0143cda3b377f30d8181452543c4bcb501a8d49651114a0b0237c660d8974beba48441e60f2d9060001133f1744155d24078b2e900028f, 0x86ce7e0c064866a75a8399372d4a1eab783b07a0e28f594000533f37a82d5f690a43efc110bce7e2899e880a66e0c0570f3178fe44e2c0450bea0c3a20c8d1cbe8c626119c6cc361a917da91116a2ae62e8940b8754bca9d, 0x7d8b1ba2748000ec9d8744b28004598baee54e80016afb50cbce44c02879b3786c0c05709c178b286f4616a117d4e8917400c00000e1bc378000b57da299f73d466ed1c180ae1e60285e3f9138b01142fa2fb19c6cbde, 0x61141a800a1e6fe61b2ca7490bc398918b6e89d03538301523531a5b11921c0007a2f50184506a0a746a00a7f2f7a1b45f5389743cc338d50bc002267aef39f88308a0d4079c368442503cc1e6a2b66320790005bd4e29c, 0xc8150390308a0d414e8d41e6fe5ef4368b516e233b96a71d23501062eb60bd0ea200a3a37b8570c8d1fa4770002d4533d4456871f9bde2065f410c188660422428e18d18ca2c69000fb12c448000f5de72267a8ff5f83f1, 0x61141a829d7f30da3bab48d4d4e2a41d5fcad0003ee7e2ff48521f7e08840543873e1902a072061141a80d46a4d12340f37f2f7a1b2d851d191a8b1a8e84763d446892c655a4475680018bad32011e8000c97a802a1c39f, 0x8c8d463a4262f46618bab4000fb5ea3d67e30d80543873e1902a3375682ba0d8720603cdfcbde8d48a1a9b668a919177c7788b1ec003d67a8f7976ad888d124cc06f8d51996a45513640151477000f59ea00a870e7c32072, 0x7fafc08521f0f2ad0184506a0351a900a870d123429d1e6fe5ef33786ca3a37c646ccc680835185e4754147a8391197f474000fb45701545ad44003ed7e2f51eb00a870e7c184501e6fe5ef3370e4150322b415c0563dad8, 0x7bc1e63a25d1790cdd10108f6a3a37b514e50be3a91d50c1e40021c7aafcc5aae42543c5410a58391d55047b000fb9f98b50f2ad0184506a0351a900a870d123429d1e6cde1b4745b04a878a8214b0723aaa08e8001f73f1, 0xfc632030000f59ea3f17e6fb61b3f966ed1def0f30140c22835053b0e1cfc690f31a9144336a6d992ec5483b1917f12a15cb7a0dc458ee028003ee21487e1b3f966ed1c798308a10e00539f8d2ad1a80d46a4d123429d, 0x68e745e7ba06a000064bd18bcd1c003486707519b800876fe5ef4330f2e7479c50670c95cfab4374d30e11c5816f10e8ab4000d980543284ccc4de1c97ecee993b6b66a6b8d7ba97567695a0007a884cc08f3000f520c079, 0x8c800177c3888d1b569c5e000b52232ed5a63b61c00040afb5f73f348c2a19a8d57eaa9e17800170d4593b52392ff992c18000fc864af06a4001f74686a200102bee1702e0004333ecff9ce9ba774d319b9c23a87b605bc4, 0xff8fb2fe8f6001eb0c28a904e3a477000178302758e8001a82287f31a4000b514c3f9a8000876d98183f97bd0cc054328831403c8f373a8695a3fe6a109998bf666b06217c646a51a15a00043e42888c6800117a1c0a5, 0x64b060003de8d320a2a8c785720c003d48d52080042c8f715592c2e902001eb454900001dd41f8fd1fc0022679c2523f0007aa8717247d000f7a19bfe3b27da3e4536a4d45aa3568b71f0003de866a7e34c668411de3dc7c, 0x8fe0014741848d1f000467830fe60c0007da2d44c4180010ec05432882fe5ef4506cc0c15a41b8f91f59c4698cd0823fc803750615a000876cc5fb33584cfe5ef433015106284698cd2043c8f373a86a0c42f907192173fe, 0x4ac9580043b7f2ad2414290150c9ef4508face192830908ee8de42690b2198c484000fc1feb18630001ea17a90c001eb19890a0015a429876fe5ef4808fe6ea40c26379210003f96ccc7241481000fc1feb1c638001ea41d, 0x4ad1f81e48991400115a5a912001f625a4b40021dc5065cfd9993f97bd0b20dab49040400525690f1701e44546cb842848800029a2e45c000029973f6078cc91b2640a121c001f50a0140000370a0140001f90780f00022b, 0x630cbc002e34c3116458008760295a0108f91420dc890490c9aa4847f320a14bde65e91971b5188acc0ae9c984ccbc003f90611bd979c9660d455b22d79ecbc002217e0ad95b000876fe5ef42c836ad00847c8a002997488, 0x90b2198bbdb7fc30e03c65916acd51230831116439bc577230b1a9c90e001e8a9c5380010f90a23b230002217e0aed5d8008e03a95148b0010edfcbde85906d5a0108f920a14c500152241232f07922c1846f4683a837c2e, 0x7f2f7a424879011fcdd47b6da76a024097507764532f910cbc001ba8ff202110875bca9610bdb8caff93c48a000fa4438870010ec0543277522997c8737909a4380087602a193ba3db1fa4241b7f2ad241010853105ef450, 0x83d0745e87333f01e488007ae66e4800075109ddd4803747b8eec626db23c0039d90f2203248d2c7238003d15372340016f536a6c0039d7421e6440003b0765d0c87000d022421a90800115c488900015a0108f90ec05441, 0x34d240003f07fac758e80065e8695a0108f90edfcc8285202a193de48d191a8bfe9212453349463674cbeb5c3a60005317d2fa00249b9b4f4e7a4a000901249dbc93000f59eb9a49240001b3f24cc998003d4432f39ebbd6]
private def sub_c_0_1 : List Nat := [0x60e924cb49934480f180043e4809000043cb464d000038b456880043cb424c800038b416800065e79c4996891d0edfcab49050a4f19d3060d6cbe9d163af1e4bc980012564b3c492e001eb3d734f258003d6921254003da, 0x7751f8f69dc9312164dc077b7192372d326868076af491c001ef3fe8c5191699a02683b57a49b001099b6b783791ae4c0009006e8f74626db238003a87525a0499e765f0ec05432882fe5ef45091c86a47b486a878ce9c98, 0x8a00423e32f90878cd4c8285202a193de435239a43543a71bc9a2357b6191e7ba05e921624b7d8e3260e980040a0b64c0003f40b4168008dcb4cd00ed5e8bd00043b7f2ad2280108f8cbe421e3352eae1480a865105ef48e, 0x3a70261dbf9569010d49e34340423e4297bcdb642c717b71917a1348e20011aa151051c40039d71c1e4f18008771415a0108f8cbe423f93c66a4e9b9d0f24083223542a208e98007d220841000798f34811020010edfcab4, 0x1963824121a186ad60f1030010edfcc507bcad2148109051f197c843a7026021a93c686a38bfe8c80c23793446abd1e7c4667208a3941c0440005abd614cf5d15bd40440880020a044088003ec04440d2c2d433e0880032f, 0x6d6c9cd7057000724e5426562001eaa1c5d278c000751241942bb6d90b218dd2dc186508702b13a6001f4bda0ea1d4003e979a194328007d2f242b857001031ed9ab3ce24cb443589ef7a06be3375144ee3387fc7f619a15, 0x43430e1141e54a32c003dc440e8c81857818f6cdc1ae86a19558b697fc7f619a1536a32e4121a8dea7c328003fb0cd0a8cb1c12090d27256b078da8006d6dd8da9ce78073cdbc330ca002063db0ae194e9bfe6d278c79ab1, 0xae19465bfe6d2ac5938f385906c909ba2bf0a8dbc2987e21e45c1f8cb061390570001b6291b7000f5de72053ea1b4373640da00158c0c84cde2171cf36edd8909210004290f9212420002f06951a6dc0036d3fa854dd0e0, 0x6f06c5101b464ace0f59bc8a26c4003be77872d1000090b2198c2f92be04c9092839e0010e128250001f626c250001f89282420021bc3181af8c818006ced99fd865000f71fe3a30aef8e1bc0d0ae001ee022440e8c81bdb, 0x206089fe44186523e4a2fb20e091609eb51d0614f9eb000868109cf9227ac0022b4be73c000a6042084000b514c41c838007b8194d8c2335ace0d88007b840c2bbfc7b66a4d8bfe3a632c65800904f7214903044ff0e7c26, 0x8180019d32737ee8c003f2192bb99780051b04d748007bc9b13f28d88621c542b14f88d22a8135b8001eb428562001028a8150001dbbb88fca340021e8809b0001633b1235100000aef70328cb81501204ba8362ffa41429, 0xf48c9edc370007d50287a0f400102c4486200229c286c90a0002197ae2de140004d8fedfc80a7bd0b16e1b70a0b054fad818524d74c466a2eea4a4004baf65190245c7114aeb2f84ce8cdfc0c694ecceb2dc000d299d1d7, 0x1f686d07a107c6eda0ac0d7f2fe9a7c37000b721900a7f70dc27a7e8861ea1141e8510a552c4f5bcb70003db4e7002008878ca9c2278000bc18139a7300013e37b6509e001133f109e13c00432014fed4fc28582b6061431, 0x8a4000dc1b96cf0dc003f37e3046088008ccd91b2c035b80016e4368649b1dba8d7707b53f43736e142024275b10160344f7b68c5188003ea212278001930de1b80001c1a43016f0387e4fd222422431090354281a853a06, 0x38c064e000882029fdadc822d51a5b3b8070ddb2b676aaf7a2947191e745e940b760e8ce1426936001ceb9573121e001f691d23c0047291d238001b92af21247000193182420007acf5cc8c720012023fad98e2001f8c58, 0x8a51c571c1e5c8e75cc4005c80022080a7f6b72292e38e2b61edc2c88eb863849e2b309a428136308c201c655c830dff2e4000fcd0e3d55c8b9000037688b90a4ae4000afe4ec49461278002f99392624e8004052724e000, 0x561020660000c0ac1580004323306600014c0764d8003f20740e800882029fdbf75b813d6c3db936b91dcc808fe6ea388196384bc2d44546500e32c7d55eff9720003ea1682d00006e1682d000882029fd84f5b8b61fbc25, 0x7e41c0380002d48710e00040c113fc85906e12a315c8330acabf4f81bc978005c9104053fb7ef0b212c11836ee64047f3740661348a46d26d8cb1c7b68ca32c8b4f9155382782430b5ff421670da4979ab35a331d5baa, 0x4988311cc6c092ac8658004141242480014af621b3d80002d5f98f57b0001ff3db532b0564c807b0a64001f67b09e9ec0002b31497246f50c21d4c940230a640010a43e4608c0008e301d3d41e5b2b900047c21c0e11cab0, 0x57e264000ed8e0a10d88003f40f81f000674c9ce012000101205409356ea0658007b815c65bf96cafec2b8007b815c32c29206089fe3db90432e0240a812ea0f38932d06c5ff1eb0148819312f672869582997b11d4902e4, 0xfe5d14357f70ee1bb65676ca20199d1964824609e8d326d1a89e000ff081c338522b04f28e830b92114454e4a9e3289e000ff081c33852f623aae4498a381f1b1250924560ac0008644c8ac000f31ed3c80d02645c8ac, 0x2d5f98f193c001f68b51391f0003f37da4a85701548d0d4003ee7dafcdee0dd81e919fb8007dafb866ab00007e8fc83b532001f9a0c4180001b93941800056364676ca05cc37241230f580043c1885c8006c8d96010ac, 0x7dcfc5eaa1c7a8fcc5abd68ef08219ca07febfa0fc1010eba8c00f10a8679424652008b06381305cbf5560004140b8170000c0ab0cf00079af69e498033c5216f1800007e4fd03773ee706e84729291a500008f92792349f, 0x2a654c003f17e62961141046c0665100016a299f9bed7dcf51eb3de86d1aa1980a03b281ff8fe8cd0823bafe53aab052c7530091ccf019942001f9bed7dcf5a3bc20867281ffafe5586e80ca3684421d238c78caab0003ed, 0x1fd0d9ef46a8cd0ce3bc2094267d7f29d944b7a5234c03329523c758d4002511ba0328d9238878ca31e528007e6f550e3d43a8eb426945788bae51ca4000f34c4ca3000fcdf73ed2a613473a4809a000fd1f909a13400037, 0xa895d43ca175b29cf81d078729c003ce44cd7cf7895786a293b4a694e001e43cc1452980005e0c09d93b0000bc1a54528a000fcca28434cf284001f908610c0005e0d2a1d438007d89a13400016a299ea3d77ac0280ec35, 0x6791dccfade9520010e26848e990ab8c27b8cf16f25d950001f68b514cf51eaa1c432f5de73d686c0287f01d944a761cc5483a0653424780455e3aca580329d6f2ea17a1cdffa7394e000533f316b0d80501d48f1d47f0f1, 0x7183b07000299f6bd543884dea3d7432325f700a8731a80ec365d52a2549742aed91a44aa956b785ebfa552f716539b6750f65400040afb9f68c2888aa5cd8dd956001ebbd640a67cea2de76111026bb3954001ebbd6, 0xf24a4148000299f6bf3426f5207bb90150e40eca4594d31d81742ae1359d327690f1dd99bf380749b9cac00084df8a2621487dea202678e89cd9742ae1559c2ca674c9c911bf380a3dc238610e5e94230785604d164a9, 0xf5de72267fafc1f71f540a1cc48b1e6e62ec3882d4592b4003f316b03c78aca50ccf82a4a80002985abee7dafcddc80a8731a80ec351fd0da5440f1e32a6564a0670520ab99e6991d4e82ac00e015f03e87c4f99f22ac, 0x1904c90b06b0002d4532137a8fb9f68c953a02a1cc6a03a3fa1b4a294eee55641e839080ba1576c8ce2540d27b8375fd17700084cfaaca67cce9939bf2ef2b54309b552349382a28e014dc20d20000dc29853000038690d2, 0x3c23207e0fc000038fc9fa06e7a0d6ba76ccca4d503b19a4e4e83897147646fb9c08e525230fc000e95d41aa190001e6bc96ccd88b9991270b68400002de0702f3ec01c1f83406a316630ff2111f888c35a0412c200f8a17, 0x2de0702f3ec0d01f8fc9fa0be18501a254023e9090353e6851f79243e825904a2944442d0b9323ee2d1081fb408d99b13de384de0f09ad74aea0a68e2094928858003f27e81d8cd272915020007bccadc13803927f800378, 0x3fcf80e80297c4e0ce51c56586e59e1be0c2f8cc294e5d60a4003de658321bc9ac0c2000fd1f90bc0703f3ec0d05bc2105f0c250d019fb3e689485a004023547d210424851f78a71687dcf893312c821049f24440a414800, 0x1f8000fc9fa06e784d69ab3d0ca5d4ba63a05347104a712765cfb9c1ba11ca4a4b1f4000641ab752e98d50b4000f681b9a6384f7991b2c6c6720e8139694bcce0991678200003da06ef35e49a62a46250b0801f8709ef323, 0x70e750ecb48674e24f71ed3beee85a00079af25ed0680fc698a918942c0a4dc15610c201bc1e1168d8c7d3a81f8ca4e810b70e7659d3893c077cef3ba0520003416f12c741c43873b059048a93216001e6bc92e66449c2da, 0x270b685a00006e7e4fd1e43d0d21d39dd1f8d8c1d8cd2726aa13bb977453c7184b48e3f0003cd7925cc9c2e71f8000070373f27e8f09d0168790f4348712774eb9d9694e7dce1ed1c837423949774ee4a784b4982d0003a8, 0x3d0e24998000d01f80705e0387e4fd0370d64310903544a850f98a73f8840652294541a9030fb4364c8c598c2e83f1b0939190b9cf210b000f69e4990270b687e0007d8f35ed3c93c2698a91893ee2d1948fc190d84b9990, 0x65274099938750e1cd79d971242c000373f27e8f21e8690e9dc49dd3b2d4dcfb9c1ba11ca4c1577509ca68e24961289c0003f27e81bbcd798fb09983b272320f21e85ce9a9c48fd08c7652c39c4ca3c4998006c2cf4641d9, 0x216709ef323654d84e81ca38a4e5963485ce6f8ba33c0520001bbcd792f68fc9fa0381a03f00e7d817912a003166303590c428490fa0a73f88410786a40c4c87da121940d50d9f34528a8149a62a46242fa016f07845a10b, 0x34c548c4b29678709ef00630a68ca72df00c001ed1a521642c003cd79261ca82e0216001f60680fc0382f01c3f27e9e6bc906e548c59890d64310903544a850f98a73f8840652294541a9030fb4364c9079243e863100029, 0x3465396f933000021f18080001a03f3cd06e0380e1f93f4f243590c4240d512a140d429d030fb4203290d93941e3341d8292a462cc4932318742501d43984cd7615077cef0d903b000f34c398877cef4d9133000f35ed3c9, 0x798f2cb79d0802709b33f8270d4d989a644a8016f9920f03053aaa612e2d8512895844485916257ed70ac1d7524c3ccf87473e2c8003cd798f202f3c97d2894ba86620ca244b8eb1fa9d46829e4e21449c00079af69e4985, 0x774c94dd9cc6feef0f5051000f31e40970540a8003c979af30fd0eb1fab9d6d1d4055280150000d01f9e4bcc790179e6be96ccfe0e8401384894dc15610c2c89d0581e8a244b8eb1fa9d46827153c18c318007d2f69e405e, 0xb01e16f806000fb0fc9fa798179e4be97b4f200707e3a1004e13667f0f7df080806a7cc539fc42032914a2a34c1389c1243e883c31b536623ed12a891e8448502df50a9d4c905116c33c591265dcbccf81d7690ce8911bd, 0xf34b98fc052001f60680fcf340705e0387e4fd3c97b4fa4c586b2188481aa254287cc539fc42032914a2a312548d30292161a9030fb4366309921641e490fa1ff00c7401db66802709fc3df7c20209986309c4e015051, 0x2188481aa254287cc539fc42032914a2a34c548c59890d48187da1b3184c90b20f00c0a5fc939076144ba0636da7845a0c835a018001c2100ca9961ca0c6001ed3f934c8596d1915ce0a9b69c238aca8288003c27906402a, 0x2e43e9d2ba829a3882503b6ea131960990c6e144615e52218c001f924ea8d250200c6000071f93f40dc6b1c970ce1421143494130001f93f40dcd99b4780efc260e62a29341d8000d01f9e6bc97b40382f01c3f27e81b86b, 0x67e4cc2c1d73b26046fb56512d29ce0e51e8418a4aa50c6001e4bcd7b4fa42c0660f0b7c2c00079af25ed3656c86e0d315231264431b786da42cda1d077cef19f33f3b272dce0630000dcfc9fa0d01f8b79b810c5584b1e1, 0x4eb0544c3b9512488330000d01f9ed01c3f27e9f605e01cf25e6bcc06e019b2b643701ad1290c428490fa0a73f8219fca1206a7cd080ca4528a8d3152316624352061f686c2fa0144e630992163ee83c7f0636527419b33e, 0x1822c058ad575a4683a0007967e4fd0187727b5d69d1234ec56a8310f0001e6bc97b4fb0071f93f40dc2f3656c86e0921f414e7f0433f934c548c4a250be80507a106527419b33e67e4cc2c1d73b237dab34a73839423949, 0x4240d50a1f314e7f1080ca4528a8d30066c8d94ab18b31218cc606a40c4c90b0fb436198c8afc2dc17d00bf92a4b68761b82487d0431f741e7fce816266ccf99f9330b075cec9811bed29ce2fa08e5243a27d52506c3c232, 0x44e630992163ee259078630cc6456d0ec0e8db4f08fa26ee95d40e20940edba84c65826409385118579488120007e9e59f903809c93a4a08408009301024001f63c979a1f80e05e01c7e4fd0377b4f21e586844a8003590c, 0x696ee9ab1c32447b4c8af36223b0b701b598eb4970184dc0480003779af25ed01c01c179f61f93f41a03f16f00cd95b21b80d6894862142487d0539fc10c559fca1206a7cd080ca4528a8d3152316624352061f686c2fa01, 0x4e000e03562667b9db8200000dde4bda01c178fd16f0d00703f3cb3f2fb00306b2188481aa254287cc539fc42032914a2a34c548352061f686c2fa0131663099216400d95fcb642ac6e0091c2390cb59634a394700e0b80, 0x2a4624100276d66b8211df6acd50f7027000eadd49e1084000071f93f40dcecb9f738ce0138df08e524f6b567730541380001c7e4fd0370bd030103273b2e7dce0df08e52413b5682aee4911ed512e482c03b0004ccf7392, 0x3f40dc2f06b2188481aa254287cc539fc42032914a2a0d48187da1b41e62cec98173ee706f847293055db1330b106d448470007e4fd0680388481aa1b6acd509996c348ed9c9acc3ae3d57c04a000f35e4bda6ce6e0e81a6, 0x6a8950a1f314e7f1080ca4528a8c495234c0a5949d000ccd5b384e0d48187da1b0be804c613242c83d000281d64981d9b804e12823b932664e02c2891e8448502df50aa981888a1449fcb701b6bc9bc7484a000070071f9, 0x7bc7099ab2904ed9c889b83a01390002808ee4c999380b0a247a0a05bea993a8311442d82fac2152d4d989bb0500003400e2dc06daf26f1d217c000377b4f340e1f90fcf242f1fa7d2f31e406801c049ef1c23161ac86212, 0x652740033356cef7df086a40c3ed0da0f37009c143566a84cc043e372642cecb7870e7740400079a070fc80e792178fd3cc7b4f21e598b0d68948621414e84107a1206a1a9030fb19486cf99fc4528a8031892a469809029, 0xd48187da1b41e62cc495234c018093de09c0a4e1335652740250088180ec100971fac9cec98173ee706f94953e018003da792f340705e0387e4fd0127bc708c586b2188481aa254287cc539fc42032914a2a312548d3029, 0x33eaa40900800084dea3ee678e6cba43d674048000a6192fc9ea21301407577af01845d0cf33c698018ea3ad788134040000c0018030000bc070fc9fa792f69e43cd7980381b86b2188481aa254287cc539fc42032914a2a, 0x3b0e5fb8fe86d0760e41004ece1cc957678974142ef5a83c41480040a30a22247050000533d47e62d502c368390740501d7ee3f8040f1922b5061247888e6c101d475aec426827000ec1d984d0400010cbd77acb28040bd, 0x18ab54918a394cf0c1d80014cf550e3f316afb80501d7eee647f4365d491c78c7587a95e50bad75e7c0f7bc606a001f6bee7e2f550e3f316afddccca0820cf1750284ba3c4a42d433d1d4188007da299ea3f17e62d54e80a, 0x8618c003d77ac87dd69ef34ef0d6a9d02361396a0bc0be000302aa09c000533f316afc5eb10a43e885f700a1fcd241db3903a3c4a325708e9201a043088b5491a5375f0f4250004140d01a0000c0ab42380021487c5abed, 0x7ee3fa1b4a0670e66011570631500c83514a65e2c3396920ec2503408e3e12c85f086111d6a533df0f5d7831000fcdf6bee4572812fa4613617c000b514cf58050fe076075fb85f0c69656a834068001f8a1f2363e12ba48, 0x4b23dc1a8007e62d478ca14ae0d4000a67acfc5158b57da0661b45453a02a1c81d1fc294cbc584b5008abb396927481dbad09a18dd8a5909410d2ba461380d0000b514cfb5f9bd67e287d10bee0150e6351770da0a54e81d, 0xcc8541880043a5543300014cfb5eb21c7e62d41880a8731a8bb86d052a740ebf71fd0da2a01906891d344758040d5d685f5bcb5078863000f59eb99f336e8978ad53a4129ab85f000f31e48f60940005abf306a99021a67, 0xd60000e3090d4001e59540c6001f68a67e2fcc5aa137a8f391310a43ef5d0c9f57a20280ec397ef1aa1a8fe53a5dc36829062b2831bb982002078cac678e89cd9742ae2441433a64ed90911c05a8db05e8843be6a94dc04, 0x8382300001c6142000021e7e22d5f68a679c89909bd47aefcc0501d8730d4188f17eeb44142c54bae882aa828d43fa1b3b9678250ba157952ce1a406d594748cdb3e5e25143a3c20f0001e49440e8000532022e018cd506a, 0x7ef0da1a8311e22304b25d7441545e46a772cf03c4071285d20e122558bc83687800025dc88663b4cf04c000404878352d012e25c003cc79a4104b8005fcb160e096000fb4533d64040c40501d872fde1ac368a80a03c080, 0x37500439099504230003ed14cfcc5abf144c7d40501d8730d5fbc6a1581ae0203186c3c446096178975d10551301e04c9da5048563a8844e41e0001da1248544c80016afcdf68a67e2f39132137a84290f8c97e40280ec39, 0x141ae0243903a3fa1b08c7722504a0004048784a25d12c0a168880838250002137a8325f93ee7dafcd029f579c899d133c7365d0ab82812c2f20daa90250f4ec2f2940ce037072128a184a0007ad150ed0961789760db6d, 0x872aa456094130975d101223a260000b514cfb502a137a88646490a43e7d5dcc360142b035c04872aa4700c28362500e8fe5fcbbe0f1820dc8da0f9742ae3499c3251a8344de45a54eae88e81f6e68b0298980002d4533ed, 0x6da1388e97487cce84c0007925284a00014c2d5f6a027dc4290fa137a87d40501d8730d5fbc6a1581ae0203186c1e04a09c5523087009883a768402fe87a975d13916da474dd33a8025d0392733fa2103c0007da4290f80a, 0x234f11d8a599211116a8a700082823046000299f6a137a802a1c81d2e855d9d0d4690ce0ea1d2760f1c268a20004290fa137a8f39133a2678474ba157024ce8618d4122ce0500007ac4290fa137a91520e9da32ebf92eba2, 0xf10884e4358d40c45606b8082605025d48c2944a0fe23a28a0fb4c0da119780a91a9168d02f65ba5c45100014cfb9f6bf379c8990f80a8720759bc0214e751e54a03a0d5c4a91b5062a4000a616af590280a03a3f9d684d, 0x3b0e61abf78d42b035c041280c47f09c48c2605025d144e8054982100bfa220c2160ec02191a4b2260000b5214118e82524b2468523c3160000070a4148001522dd17e2a4000b57da2988521f192fc90980a03b0e5fbc36, 0x94118d9c0721a82599d34a184682221d55ba281e1184760721b688c0002d45321e40a4296880a03a3fa1b25d12c30a22257140ec0232524b3298523c31440005abed0869492c8a3140000533ed4048145ac360f10885280a, 0xf0000533ed7e62d5f8a260140761b43986afdc1887814b088460f15041502aba00620005a8a643cf39132137dcfb5f9a1c40af521b0788442940501d8730d5fbc6a1581ae020940623f84c08c5a2a08513a2678244ba157, 0x2cc2c8001f57a20d84483e380908548003f4120240006d825ce009864ee3cec097000f68d08a400080a020c8354260350a20001a10e969130000532020150d8ed0848085c0d506a1180010e967108000fab9135421202215, 0x7e2fcd098c97e4fb9eb3d4404ff5f83d10140761a8fe062fdc312c98d50d92806d5802f12eba20aa1e0463b9820cf1cda8f2e85c8142f287a91c510a412425cef848152dd2153833305e9839596e4c7d650b253625c0007e, 0x7e2fcdeaa1c0143f964a9d0c40761b2c0178020524a00e49f43c08c820a3d7541e0100010f0b514cf5de70bc7440287f0625941ccceb3a64e1e0e008c736290003f17e6a761b374854e0db91ba0110400400043c2d453226, 0x16a808050fe592a740ec360105d19e3298660645225a58e6e1959fe1de26880a4560efd00400043a5685200043c2d4532053eaf550e3d77ace88050fe592a743101d86c0203719d944ce1751918400200021e16a299f73ed, 0x2d45321e40a7d509bd47aef581880a03a3fa1b4358d4fdd6486253a25c0425d5801ba510b42e86445b338690066553b983c348040007aef590e1910569a05b0004140ac158008411dd6f0b400084dea22b7e287df68a6, 0x66b10214c445820200001c5902dc003f67ba0b6158ed200a88168007dafb85a8a640a879eba190143f80ea5719a9541683e880a7408b5457e2dc1680043cfcdf6bf143e1899db282542b80aa577ec0f92aa611de3b5c0897, 0x14c879f73ed40a7d5eb2137a84290fc36011070528310140747f41b1ba2b85e062580b786686e8a80a23bbb9736080ba1228180b4000b514cfb9f6bf343c8141880a03a3f8040cd12ef706ec0f4ae0b5f542c4aa2dc09811, 0xbe0b4000b57e6879f8a2614c0c4050fe86c02016c0f254940314660dab005e25d7441543c09767876a020a22e0020003ed7dc29909bd421487d028c97e50da3a8a501407466a472e85c8511da772e6c914445e425c000b5, 0x3a0f11e084d122000230b04a49645039f94c751e0862000fc5f9ac15df0402f8007e6fb45a8a67acf51eaa1c456f391300a03afde3543601027078c1b0623f99e43309d1520ec0132eb057787253a06539aea4b40d4433ad, 0x7e62d40501d19afdc16a5d01027078bfa86d06c188fe6981182f8c255304031444123281cc9d01a825cf83ca75eb2c8d046000f11e084d12e001f9bed16a299e7226014075fba5d86b0d80409c1e306d651d414f17c48ba0, 0x10cb0577ca205a001f98b5192fb4533d67a8fc515bfd7e0f391321f442fb80501d19afdc0409c1e2fea1b41b0623fa2a41d582bbd4e8198b09699088669246d2c843088eb5299d23dee65d7c3d10c000648a67e2815f73ed, 0x16a8147889c184aa60804d23428165c44794ecc4880076075ce83c310c000533f37da2d5eb43601027078c1b0620280e8fe8a821960aef944118003f316afb5f70a67ac0280e8cd7ef0d80409c1e306c188fe05a97423454, 0x7444763033e6741c848c5487cb05b688c03a000092a91870884880016a299ea213192fc9f73ed7e68141697401407466bf701027078bfa86d06c188fe4babc0ecca008c17c6108609a28048c44788ecce8046000fb5f9bf1, 0x7a91520eafe5bd2883700021487debbce7dcfb5f9a5d744474230730e5280230007a284dea2738ac5d0230003ea8143702d000fcc5abed7dc29909bd421487c64bd601407466bf78d50d61b0081383c60d8311fc0b4ba046, 0xdb1c84647705a0021b0088f927a0d83101526da82b086b1a9fb81d05a1183708c18504d54a7e3f007400436014d424d86e118bf93f41e118001dc80a936d421b29d3f02d16f0738e507869338118001ea2132e81cc003d6, 0x6cb00e4f25d67ee883948c4cc2440a89c000f462b0910008646708c0000740447c06202a4dc358d4fddb236508d00c2300003a0223e03101526e144358d4fdc1686d08c0b40001d86c0223e49e8360c40549b86b1a9fbb64, 0x6202a4db506c8d9446403886a765109c7b8e79320a2032f49acb4b14f0c5ff2798423e60f0b089c180230000c01ec300007d2f69e405e0f63113d87b000bc56a84a1600013d2791f2a9461c1e14e0001b3d147a28800364, 0x8c0b40ec360111f24f41b06202a4db50944bbe4041383e8d839c316a4ceda59d13acec1d6bc3795255880460000b61b0088f927a0d83101526da80467bd20a3342086710dff29d9450842300008c0b40ec360111f24f41b, 0x1382856a8bf000f68cd0a1000f308c89c000f5109986100001f6bee1c61ec003ed16a2842580084a8a1fc8460000900ec1705a0c4002021000b4001fa3f212c0e800014d421b0310111f24f41b03a0b56e44308c0200029d, 0x8fe201dbb947711f867a3636e33c0047e4351f24f29f0110f025bf786a8d960c667f2d18358bf182b2a460ce6d2774ee3aa19e000de1be6e6e14668ce000310653f448a334003ee7da354650007e6fd46200019316860800, 0x8c001fba1a8f92794f8080f633dcda5d774cee1ac3c05a12c231ed8fd1891b0d08cc6ddfcac15de1ae020d2304250702a41aa001a334e3a01cda60d2000fcdf6bee940340003f74351f24f29f0101ed9dc358780b425846, 0xe655c1db52912948f6833694b547003b0004288e0e0000814198330007e819833000fcc678d50000dca78cf00086a3e49e53e118043f786a12e1e07b05acec67b9b4ba355dbc1e46d198dbbf9582bbc35c04304250702a4, 0x48ef606abd307708835bb8076001133f10b21ac0021a8f92794f80886afdc168246768ba331b77f2d416086b0771fc4034676ee51dc0bf182b2a460ce6d2774ee3aa0760024f8a08f886a4f29f7eeee9cda5d0c4d31d9bc6, 0x1ab24dcda5d7743099dbd88cc6ddfcb50140189a63b378c1cda92ca918e64f6b4a69c3812c8416d4770230c83c6608208007e2530230007e2fc81b1ed674758de13c38cdc931841082000fd0410820010d47c93ca7c04046, 0x8bc18958428140001fb8d0740f3c31000082119d0055000899f885508c001f9c0f082001fbc354351f24f49f53e0201883b18491c6abd30820b41d8000431f24f29f0103546149377410435a2e082001fb8218f92794f808, 0x434d421b4011a0b299f073866975600298c80d256480032b5123c75052000504660da0210d00a936b71584356a0fde00c361a0b299f073866975601f80680d0000640c4388000080428680549b6a10da512350c9005ec855, 0xdb26da8436068065dcb3c7361cc140e34f2b28d44485a8a3cab86c0f06b46438f6d2248241df8542a5ba048000ce9939c06d8122279df1c638c000367a290c718004ae91e3a83400002a4d8a05b8ac1fbc358cc1b54e808, 0x100850d00a936d421b2b05b90a11a864802f642ac641400001480801526da843614b088242b0874b713f09200086a1a8e2504120000080428680549b6a10d8502dc560fdc710290f2120529f84ae06414800014b7158466, 0x1342a52283f0002d5f98ee1520005abed1342680020a07e0fc000080428680549b6a0280712358cc1b56e3f786a24a1b4011a0b299f0738669756045f8c809e56480374b523746d0de955404988aedb0d54046f676813800, 0x191120f01aa130b29d4c8d1260200000a86c6b4ed0c81d60011ac36772e6d3d0e34f2b28d444859255c7180046b19836ac05b81ccabc4859438da3b27934e6c729c14aab4dba4981cc000851151ca00219b3c652f741fa55, 0x127dfbc35934b146a85a86c021410270c40a4003f786a1b12e87248c8b64f1b75c82961123a504a3c0c82700002a1b3509360210d021052248504357ee3881a2358ccb70368270f20fc398e60d81e071c803b43ad3cc04, 0x732750e80971dc0016caa01843b00002786a296110eb5b12782a23a504064fc0eb000868710791d63ac000a5844121478194743ac0043653a0659e47214107a0e28f1c60010e3d55cc2800049a58a0a0490008391d55006d, 0x83907a38bb953a3b8142ef0a8a3d1d0f80f23e8000f488ec5c37c4953c3b51c2800223e0003dd1e8335c20f62b23d00020260e3d8003dd03e3bc7a0c41949147a0007083c4ac8f4000879678f10002d4531011de001cd820, 0x8ff071dc89253a3d0774475c23b6380fb022565160fc0168f2568fb0008ac0580b0008663c0fc0003c56183e1768b07d8007dc8145d8bb0010d8040277ef0d4758fa4352796c0fa0010d87641c1f5269628281f40021b0ec, 0x1b011c858007903606c0001b42553b0da000899e709512a0010c8da1b4001eb3d4300418000c27eecf07734c1f27404bc963e03f5d7901208001f9945202001f90c95f03f4004360da249320fb0321e59e0fb0009921b2e3, 0x7ef0d5d104645a2f04929d1c62d91d43383d0041390b0010d5fbc9f86c0201386d124a747d1b7540282390fb0a88b51a90403273d650a28d0d9c85c337bcf75958cd6d8e0cd79c96d609c00008540308834a46be3684b874, 0xd2a402f00086afde4fc360101b485a5d124a74db8278ff07a3a34c209004684478ca7514f0978e0708638270010d5fbc9f86c0203690b4ba2494e9b754009e008551a11965234c0326e91d0c710e09c001b786c02036c9f, 0x12eeb64a9015b409c003d42fe42c004360111c5d80202025f4142f15423148480086c02036c9f7ef0d485a5d124a7413c7216c2819bb48033079d804d202f1c4a85e0d228d508270002d453109146001f68b51461a40005e, 0x1f03e80021c8c63e0000274c90d5fbc9f86c02036a461782480ca9d1f4bbc680c20512ac1030d66e750dc89733c0182a8004260180300086c02036c9f7ef0d4138fa8e23b02a8d07730791d2ca922a0947c5f1f0424ea10b, 0xaa3e87db4c7600823904d1b20a0500f8690f1e0f2ca12a426268f904e001f68d91b2000dba6486c1b5230bc1240654eb378e43ee3b8d05947508489775a0182699e7623e47d8007e43257b9090009900cba267838e393cf]
private def sub_c_0_2 : List Nat := [0x7ef0d404246178154db8eb5b01882423a3f00642400048c2f21b42214a154fc49a58a30a18a2e0aa0021b42214b20162c529440651d05553a73c2a80059499a3433979e1540049f7ef0d4044360da09d232641782494e819, 0x732751d6bb109a154003d60640c80020a0640c8000c207691c14bd33f10da400290000a410bf786af624d0d50b4021410620a81c96c2c536e30917029000fde1abd893e0a64d07a1aaa08240620a80a40043604f08852c9f, 0xfc48610c0001f89890c000fc1feb221f60010e3d55d63e8003d67ae3258a8eb000ee9cd9a84ba3cc608a50000edfbc350520ca18bba7369742ac9a350248188e20f23cdca347052001ec4360101b44900073705d4e820, 0xf23cc683a08b63acd410c222464e93b278c134758000520ec4bb48762135e311222a6de392356bad408c800556bc546115000fc4a3112000999778ff36e8d4888004264287f8ff0001e4681d421625c7d4951f6bfc8610c, 0x10d5fb82d0420ec7149a7b0a8234a3536e0a452a471d6e887f83f1cc9e45e1ee350919cc9112247488a89707e001d904d78cf0a4a90c1f6444003d4946430000731fe0fc7f80086afdc1483b9340b4528e2042f615025d, 0x124b152eba21780200543604e0854f846504b920f1b76049ccabab16c82823f3b9133010641aa3bae445280007e3540e87b48e0fc00029076fde1ac9a7b012c8382d5400847146946b198db83f728d188a87448cbbc5e03f, 0x1cc3ac243cf36ee665122e1f23fa3434911e8f821bad75e7bc2400044c23c4780006cf451f8fe0002985aad46323f8758007e0ff5908e60007e00c8a50000a41dc3507f0d8492c514b089410620e40fc003f786a0ec1483f, 0x1cd165fb9191f2445cc9d22320007f1198d0d248c80012a7bd1f3af0864640000875a10c71069146a847b8a30002d5f98f71ee001158e21c4001f62601c40001f9f87a7149dac7f84402a2c8a57b00a41dbf70c43882a072, 0x7ef4c0403b8a4ed6110a57b01211d0217ee7e22c8a32322f14f843202920348e84b28ec8e0958d0d247400006cfc93591c000864740e8000038740e80000fc52bd38a4ed6110080520edec048474084fc47f6326dd174a2, 0x8e26dc5b0da56c6e20111d1dc001e8a9623a0010e2682380010c919232000340b12320002403f82f0f1238e80000fc1dbf77b0294fc4527a7165da8088451fc2423a04228c8ca5d178e895a8e875c748f7b9975e3e424000, 0x8699c7ba3b12a16de28ee000fa5e485b0b60001f84848f0f005436232fdc773c67847c1d78f9676e64151d4722db5cd9aa37471406b8319a0a80004807e91c8c91c8780221b3f712a7bcb6baf7863e5cc9d2744e80e80ee, 0x900a5240c51b2bc47ea9f36e3e5390620a81880004d86afdc1883f032ee4044360900ede3bc52183dd72aa11e8366238d356648c003c81a634c003f720216d4f8bc1b2b61179b71ee0001084807e91e1e11912428c1504d, 0x88e1442d92353d12469ad74e86dc1d8007924fc918005e2ac428c720a20008636466e144288007ac871ea8510a20021abf70423b81880808648c4a9ef0c44054f8bc1b2b61179b71fa00021bf71dc0fc0c85586a08418808, 0x86a084770310330d80429d07625dd6b480863dd2406218a36578a9f36f1c9a6474208146008fa88e34d59829000f510998a0a2001fb8ee07e0642ac350420c5dca9d0110d8240290763f5d81f092cebde18f900ca80cf0f4, 0x418a6558027054001d13f913c0840ac253d68314cab004e0a40003f0903a21b00853a09c1082983ca80760a05c71c815019678d30824a41a009c000e80101201382186c0a60f2e307ea74490a39420a8150000900fc14bf7, 0x51f02c3d0a11600d4000367e49a41f8000140c5ef33a07e1546a83b239208f733c07600018b9b1007b81691c7a61540033a014f7a280918071981db9b10124e4082d5c71481f8006743543d9205c6dd04015d5645081d800, 0xaa00018b9b07716416c7f07ea341d80004841d1b03f000ede0dc8a46c0ec000150420a8053db0ae97414ba21d114da883b595231cf835736e662c82d93441c1a8007b615d2e8291d114c108150623543d83f54a41c40035, 0xb61e3d354a28c000d50f61895289e001010ed855752ea0311680c400206bde7c70d0da9d30d40000a821054029ed8574ba0a606bde06b1bc1d8d50f6a941fc1e7c7010ed855752ea03116806a0010106a0c400053183, 0x530341a8a817f1be3329f6a228c6a89e7c629e38835000e89cd8a392641c4047f4f2ce946bd3918a085180002a085ed8574ba0a43509e73724c519078fe3b9ca28d17ea185f80068d034683e37d0024770007c6f95f38d0, 0x6881a800103044d16412b17bce8a3f9ba900bedb69a91090120540975079c499ad440d10518007b615d2e8297bc0a8050358830c881b9b0450ce4a47f8532097d8350000841aa8e8d30614f8350000541082a014f6c2ba5d, 0x24b0e94f8a30010d9f189e13c00014b45904cedd110304428c3541e80e30d0d48c1f229d9d0b286e1a8003a46882c80020260629c0010305228d3d451044d16412b1744becfc2d98de1aa0240a8122c9d43913ce24cd6a20, 0x562335653716e0574e00f472eaa43d8f40000dc9e8f400055e013670d40000532437615c003db0ae97414bde81a0d59db459041a81081514e2785180a17f1fc7a03500107a238c38ca1ed5980a8743d0000d50f6a945f800, 0x374f79f000500ef89f43e47cc4100039886cf75b89ba1fa001a2b28676e84ddb716d076dc88f76c8d961b9ad806e3cce8f7000f76434855626a57cba975057cf38932d0db9100f7000ced9405768a1a8080ac24b0e9a23de, 0x1fa3286213155e65c992b18d91c47a0006c8d961bc72806beccea9d72a4c8004808fe6e8923de142d91b2c378e500d961208550f98d99d24c4b9a51312620010997e2620010e3d55d04b8003d44265ec930002083b892000, 0x6e0dac669af6d84dc003746e233499800905199a1a735604c80003573b001d0b3b650d147a4820e6b705636433b1c8989bb6e2dba150f40010d9cc395900a746a2242620001ab9d800d159433b742f6c7a0f786ce623fc80, 0x8d2e843981290f2309cc2a2be728dbc726590fd9c1b1110a9d390d12740010c8d11a2001e7088110001b737219a4e40033a64e705cd8121aaaa4090007f28314cab02670d9cc0fd374335c23833926f99613772b21c9c000, 0x54e508090007f28314cab02664e99e27309c6dc9e9435944dca236c19a35deeaa72844e8003ee1ae35c001aa35ee34a20002726f9cc93f0f6aa4a18007e64fc9f8007920dca73b476e53c9f80026604a154872724f400133, 0x374ee146bb78baa709b80064e4dc9b800272e64df13a0000746a87b48e4c8001327f28314cab02664e09d01290e4e49e9576706f9cd81d1aa1ed238120004cd9e04e2864f40020c532ac09981226e1cca204e6d83346bbdd, 0x6e8328622a71a000242c862babe4a1945000fce18143000e7600133264575cd92401228491ada1a00009e904287034683e37d00240480068ccd89e943000f34be13d0008314c933264e6c9d3a45944dce0b3a288db066bdd, 0x20f1fd1b28d298001fcbde90d215a1ab1648e757c95f28652455aa22049f5d23406e46e42bb9b926e65121ee294001f68ab156001e5958292001ba0ca188abca30007b60d5cec001e84ddfcb43562f799201253e34008145, 0x1a10d8053982708314cbde2666e8680007b60d5cec001e80489bbf9648d0def40d5623414746f8d8518a5450020d01d214c1aa1ec2bab26d86e8edbe3808340003db06ae76000f4024e6c1d9240125305094c00124d8d824, 0x80902a04ba835b08cf4098126ce1100d00008141782f0007e81782f0000d5cec007b63d0090d08302e1a8ab0684fe40532468721def3408a0518a294a8de0480036d6e86a4d68ca189011d4405810ab8a30001e80d5cec00, 0xfc4680d00001f8958d0000f31e48f006a001ed83573b001d081205eff081c330450a4683984f43d220a8e8d30614fafb20507a0381200040dfe43385208a28b984f510560c1c350bed120731e800081bfc8666e9b69da, 0x73a0d6003db7303d0770a10e8b689e90c21019c95ab30b234c67859000bc5558c219e001f98b57e2898678f57741782c859000f34bc12b000fa5e68670ce001e63cd210420004075c90887a00036e0ad168f0000f581582b, 0xa013c278004fa8d40814a0006dc15a3528c0000904173b001d083505ef6d474698303c02c8cf5c8f62110f5474064a280073b001d081206b0d8770a10e8b689e92b56634c67bd87a63547aa8d19e0002a0d05043d400012, 0x3a8ec026bb378e700e9386708660bd31e2a20002f44d0d25400002773a740ea09729e00238a790e6538000357b10892b8f514a534003d403c5300020a03c07800012082e76003a106a0bdedae41e8f62110f547406428000, 0x4c098001f904c098003d404a0940020a04a0940002773aa740cb982a21e4a900004ee561b39d730ee5ff1f63b2e5cd414f698ec01004d0503e5e3c8e690254a841e540c4839b2737e544a8800426f59ea3fd7e0e61ffc19, 0x17a0bd5482d1f2558002197ae2f45e80004ee563dba13b0e5cb1c3673a0d44b02f05a3e4349542aaf09e284d2ac0024a90c0e8b7caa80078cf1c26954000a823482772a7488909775aaac7d1150d2098339b746e1a4000a6, 0xf053a393441906a8eeb910f000139b450f0320ee87800009dceae35bd0003607205ee860daa9595230ac433652f74df0cd6e4560004690e69e4dbc7250cc94440d14e05600002772a544128320331edd09633b0e5cab2fe, 0x456568ad0007d896cad0002142744e80001c2744e80004e5586a39753b0d9ce825064560ad3a18000597f158000e742a0351a8e5d4e80a86c760682fe8001b0178783b4265c73915046a836c755b89c8ad0001a802a1b404, 0x2b0e61dc88602d1f82681a1840a04e8203a075c4bbc51c0254980007a25e4700007e6fb49844a5562740002773ae620039710c02a1b2fe12d0704e83553f095779b783e1ce3940c694550701ef0bc25cad44c034b180d000, 0x2b4550eabaf13a380ac09589825cb200004ee74ad15e27a5564aaa95be1b06c05b5de9d0db95a000f09e284d2bc00013b973aaebc4e8e02b02564a8972b4000649582b0000b7b162b0001ea20e2ac00013b9d2ac3514eb97, 0x4e4c0ab3a11a8e5cec3980320c812b9d0c840a1b1648fc1e162c7513a550af13d92a3ecb20003aaebda509d2cc5606289d000a8155c690e644943aa936e1b1779660010d83602f1321e03c00004ee5dce8642050d941475, 0x918748b30d0224aad2447504cb1550c001fe1e00002773a9187c06c372bbd3b1b72cc000aa16d3de25413b9d260408ab064742e60e9025032e546a16472e3806809d0f0bbcdba768e4c94441be1a27111637170cfd03c000, 0x260351cb9d90150d83c07455692023c751d66de3922d46ac946fc6919ca844302620c001f70df1be000070df1be0004b95404ee743c3953a4e843c9518f60943c00012e1e0aa1ef7865b44ac3604ee746a3976943823f396, 0x1a0e5a3f106252740eb8e012e5784a906000874b112900009dce879800b782a1525fc4c06a3972a84186296645a6dd789290e85604b9ef20c000628ad1b6560b300001c36c6d80004ee76000792a4bf96f0d072c1501a906, 0x83cee40d1622a8d30b3a796951c9f59ef1f01784b8350b819e241698d20680021c7aab9cb480044cfc42e05c0006e47c32506a340de44864d1a0b380004ee74949d03ae3804b95e12a5880002773a1e6000d472e5497f2de, 0x86ce74b20ff0da3b1629b70d81c9168720005483c15404ee542f3a1730748ec16304aeb5a439709aec47c869552aac5e85b91cbbd3b1b720c00013b952a4e743c9518f60942f00004e351cb95286ce743c9d926041812c1c, 0x730760ea82575ed28390d02c2562260a11c0b797789d36e8bd3b47264a220df0d1458dc42007800009c6a397742e743210213aaa4aa15e1b05689ec7e2ce274002217e0af8b38000fc584b080004ee60128d472ee8646152, 0x64065d09641a02763a8d472e761ce95e27a01a4aadf1f6bfc2dc42028030668e036e8bc5684e8e4c94de1be70c030004711611a47000004e069d08d472e548aa0783aa315d79588961e00002720c351cb9520f0551ceba1, 0x92a9197fadf1b606c2da2f0180010521d03606c0007801809c6a397034e84ec39886c1c8682461f037cdcc33652f74df0cd6e41c80016404e351cb9302ace600c832742030ea9612b12564b0970180021b1302ac09dcc025, 0x340006489d15a000b7b1413a001eb18f0f000177ac536e1b63487350e1c80006c05eaa63a8f99341440002774258cec39d4cc9184d8bd58a3fc3681a00054813b9d1a8e5c0d3a17300943c00c0e49e5a51b73aa144af155, 0x4a0005a91f0340001380c72a179d0b983b0095cb81a0a274834bad1f2135d880c00009dce9542bc5542880004e031ca85e742761cbbcf2c6e60a943673a068981020a2bbd6287236e1b5938918d270543b6d0f0780330ad, 0x652dc5b68cd70c711b4b2535a0d0004367583540e87b48e0f000027730ecc6a81d0f691c1a0007b60bc0904173a0d4a29460a05311aadc904fe5584007425341a07380e6ea4014e032db5b880c82c3d42483c8091b40d25c, 0x86c3b850874078bc5ec3d31aa3d5468250003081a2321860c81e00051a1e81a0007b60bc0904173a0d4a2946800e842814c9048d5fcadc56053412c1e826144892f11426701a49704a00013ba112e748f7bc309a0d01e104, 0x7bcf88023e3008001ef3e00bc0000904173b001d083505ef6c128498662843a03c0bc1a4db84f5e20940027350f0603480086c0d5ec3d31aa3d54685e000ca59e1240920000904173b001d08d006a0bded94528c52827825, 0x804820b9d800e846803505ef6c3c14a51d1a4280250001c8128047bcfe5ee84f0a053039adc658ac066b837087243c00004a011ef3f9024105cec007420d417bdb678124348a10e86dc278509011a64daf129a1c80005e, 0xb200012a5d7b69e14f0ea1b60014704f24a9f45e8007441c8f58ac6c8d9634c378063dcce9310f00009c1370e4002392b16c8fe45c02a26e4e02800043efc47902f000049ed84105ee741a87204a3c0a341804a00039025, 0x1b621c6d80009ea38090254bae8817bdb50c9ca3a8db00004812a5d7440bdeda844e10ac6780073a04812a5d7440bded8cf5c8f62113d31ea1e0003db04a97428012744340178787bd2085e8cf0b2b90dd4456e236dba0ca, 0xc4a65f1bf981a188003d820e3b0790000240952eba205ef6d4704f50c9c825878000f6c12a5d0a0049d102f0b2fe4053de81b2083c28e09e33c6dbe3808381432720961640028d11276db60e00007d444889000a38278cf, 0xf6e88741152981d0361012464487939f2baf196537492a4805831d8d01b00006c8024ac91ad753d1243600027a1d16c29f0d81b0004360b2f6c12a5d0a0049d10d005e1e0740102983c94128f8b2f4c0cbb71d88e8108a7, 0x2983d238c7f900f62112fb7a60640523a0540845385900004812a5d74434017bdb17a36dfcbde0f00002cbdb04a9742801274434017c361dc0103128d0b41e83628e09e2f467a50294fe4750892ae086412b31ed1e431000, 0xa0049d102f1a0164313f99040283c2e483013d3e8302ae041ef40750c6ea36b6d508768330ea0df0118c01a85cb39972568ae198003d8844f4d410780010615843a172188003db04a97428012744340178590c41e013810, 0x722e29d40a10e826178c9909e068582d51600004e0785082c0003cc22c1e000025024975d102f1a0164313f9904f78054187b61403c2e409e9f40815706019a0f41310f2054247e8571b53c489374075cd8660000952ebdb, 0x9641c0d0c31c076d9dc93770e51a8955350d287433a3aa164003c778c78874000722ea24c8981c0002023a2504a3e2c8cf76e76dc8ba87526b4f40936708806d800796594678008083b92eba21a00bdeda8d0b41e8701db, 0x68a1a4584337bcfe5580720240003902a0e4000279b7652d161b004160fe5b346680657476c7050057ca1b2e160001580661600009b82a0cc000090254bae886802f7b61402cc180c4fe4053de81a199f18ee8082c06dbd8, 0x4aced94345158d91b285086f00c9019d918164148d04a02f4314695f40841e4361243d238c7f9010897da3a032094000501aa6ed723dd1dc0f03603c0004c4ddb716dd0a82c8000e4ac0128007b604812a5d7440bc68059, 0x6a4f62462d40d800192b3837c0f0003e911a0a4003f9744095e7829418ac14c82a2664e09939b274094003a204a119fcbcf73e19212812676ca1a28ac6c87ae1bc72240166460157f840e1641b5a6b5223029000e89fc812, 0x6706f06d8007a85c8580007f20a9d084673a19212ab0418a7c0949311adb5948730e4ce0f71dd69c320ed08d0001902329f0244901483c0e41380308d36ea293b4a611a0017799727c01176c8511a00039c720d81c8002ef, 0x7e1b0003f9054a655820c1d0c959c0ff3947b59634e90d1156d8e8000f59eb9991fe000abc72854db8668e0706bb6428e8000fcc9d8e0000a7dd08126dadc4580cd70c36c391ad184e2cf1aa91c02c0003f329638000325, 0x7f20a9cc33c0e4e75060120d84085828d844ba63f2ef6711c836000186a3c258b00007e20bc3c48e234003f9054e85ce8460c82359e3ba0d8e60390007f2ac10629f0e7094153a1532048580e85523083906c5bcce0dbc7e, 0x866f75bd0cd1d0002391b935a9e5b6c3e1d0000152995608305836937c6f1b8b8619a2c00002a3ba771c73ab3542c0000727f20a9d0a995608300933c730235dd06c05e3405828d844ba63f2c56706a2391b94f21b0003ba, 0x85c6c9961b936c9cdbf1b710a7a577ad9208efc178d08d241969a82226214000b522644c0007e2d4418003d12084100016f534410001f510a2140047f7f20a9ce8128443a04c90206ab784c8007f2a655820c808320d50e8, 0x1b1fc82a160e54390720001b2498727f20a9d0b9d560831dbb388fe215ec0997a64fc271578e4b057dc690e400017bd8844f4c7a8990002663fbf9054e854cab0418048741da6dae38dd1aa7ba335c1b846ee3fce515f, 0x670fe54cab04182144c9ba0c2f7466861000fe4151ca374185961da358e39bb1aa36cddc308006daca4d6899000fe415299560831c58c8354769b69ca374f75960cd708ddce21b236cec5bb04d10aeec428003ca799d5885, 0x222448e90fa12e4f4740003dd16460872000fe415299560830364930e4ee23f9110c27ba2c88537cdb4ee9da1901b0003256dc21466c33706214001578e46e512085000fe4152995608319c0616dcda4668997066e830800, 0x2524c393b71d0064423977a70f1238e8000211b69ba382291ee89d19a3fdc18840003244e89d0005bd8989d000f4464bd77ac7d5029da1087814d89d3441ddd4084000048b19d89261c9dbc7f5fc304812c57b11d4d42a9, 0x900a655820c3dd165cbc8710a6f9b69dd3b4320428007f20a9d0b9d532ac10606c79e58cec0e8730235dd0f53db1f94e06c00058cec012679239dd3cf76ed213d3473a46a0af15458b255e509c58c3d4003a13b058de7b9d, 0x716ea0ed8fa000f75f51bb1ea0021b3953dd1660a0e80001b1b2b6404a105ee3fc20632cdd1da6da234003f902483158299054e75d086c2650d9cc47f900215cabcf2c6761cb8f9108bf8812c57b091c0606c0000a9cc436, 0x20c0003636486ed96018ac11ae84ce8fa6e2264ddb6970d0b8e4c2d87e3e80008d73ae843636486ed96018ac33a3d47d34e100410e0b279181a63942a6d26b4d5b8e75676c7d00008c1905f9040003e8dd0fa000db44c9da, 0x2922ad3628e8d30607a2a708c2340043f8481bc740007e6f449388d0001b1b23658070dc5602511ae84ce8e81f4d3da590682d0fa0236d132781b4ba880b01a0404c64edd8e69ec39cf00260007e68642604c000ce9a51d6, 0x1ace18623f43863e9d41e178c3d16a2c0184ba4b08606203d00006c6c81319e47251d1a60c0f454e1187a00080b01a0424a1f40010c8d61ac000070d61ac0001286c6c90dda5906098ee8d434f6791c9b2c03158cb0468e8, 0x7570148b11f26049c62143938234004051f447c09c9d24e4c0000a62e049c002217e0af08f8001342ac6549c16f1a48b00043c2dc5b800098e61d086c6c90ddac025696419dd1a869ecf2390ac024db5b8899716da4469c9, 0x86ed2c831ed69ecf239365158759ac08d082f70e88cb1023d1d6bb092af298808d000105ee0dd8823d0003ed7dc3746e8000d8d2c129d66c90dc8304c774cf239365158fe5d0b9890f2307a42a6dcda4469ad356498dfb8e, 0x12a2040016d12a7bc8e8950003889c04a1c40010e138270001f626e2700008f8e724e4dc003d382f0f127127000fb5f70e71ce001f995323e000fd04508a00020bdc3a2ff065c26816204e10f47602040004c77409436364, 0x816118178d011a2f49c127276001f70c97e4a3074af3270000070e91d20001b94711a00036364098cf2393658070dc56025024d3da5bba20c6a0f688d91ce8c40ba1730341a928e8867e20bc3c882ac822937816018713c6, 0xd8d921b9061021ec2633c8e42b0090993ad2316a2c00f4584303100c0000360ac04a3d1b24371021319e4726cb00dd099d0b23d43d8d57f204a473271a06f55936e6d25244c9ad3562de4314271ceae1591826026400137, 0x4fe180001275be3144c80026f02c128f47422043d81d1aa1b1b204c6791c9b2c0386e2b04a8e20c0a3a0c2a9224aac9c0600000947a3a10d8d921b9061021ec6a84c6791c85601213218246006580ac8680600000947a3a1, 0xf635436364098cf2390257f23d1d08600661161904605e340468c317a1e97882f0000947a3a173a2043d8d50d8d902633c8e4d9601c37158fe4091378164ed5900678c1808390417e30c8113d0f4bbd470bd2c22642505b, 0x5e0003d81d1aa04977a8e58241d7d8bf2982642e91f46f02c2505d0007d42e85d0000dc2e85d000938628e75bf02c9e89900020436364098cf2390ac04a0482b041186e843d0d061c180001f50ac158000370ac15800081, 0x54c0180048c139239669610c0001d0b9d0d80bdac8810f6354263646cb00dfc8c308c19082029565094838065111365305d0002043d86c6c81319e4726cb00c560257f20bc304327b8115ceba10ba1e86186420909483a7e, 0x8640180006c05ed644087b1aad902633c8e4d96018ac04afe5ceba10ba1e8030560e80d4680bd4fa4560c0060002042e87a742e743602f6b21ec6ab64098cf2390ac024ac97780651cf1c3047658041cb08bf59a4f4254a6, 0x1b1b2025098019cc0416caf7065bfc7730d99e4720241be42c466da0454707f5df05229011000d91b28cb7f91ca018ac024b51ec4758da6a017a4c4f90501d0110220011a25c0740e8003cc23c0bc0008104a01820bdc, 0x2b2afd3e06f07400242c8657eb6c09c70468180003fc0244be1348590cc5c2e8004351f21603a0001b1b2025098019cc0416caf7065bfc86c2059e47202404417c6e5e830a188944980440001251d06176c45552bbc6102f, 0x2be04e4da560d8001d0ba27b8130000067bc04881c3304520a0dad80baa38052318820940021a204e74088007f2094360ac6c8d960184c6791c803436730ee420bdc0228681d42500c001fe0124340ea0dc430ba53030426, 0x24019ef4330fec485fa7a736f3dee340132001f83fd634250003d3878ac952c7f1020023fc806241fc0001104a130033de8580496c469904ca642c865b61b0a104e0d800008b17652cf246352118d441e3452c6f717eb43, 0x18000101305186000092a43c6b74600c0000865eb8c0180001f9935132000128067bc04a19c820fe204053981460544c881000b017d21a132000033de86604a412d88d813e0d82510310c081252ae0c04a09907f07840800, 0x76f174f6a9c102000090d50f62fd5908007e4243d0f40010d80340d7bc0ec4f03b000054b1b401c40000881200d2096c0255f4055d0c8c2c6301a13403723000048281af8e024360248304c8c00aac485f8c376f17649bba, 0x51c13c408f40d800008b2990b2198badb1800c0302bf93657c90943686389970159186e2420f4000fc1feb1e1c4001b3367418300000111030d8128060252096c04f8d8300081252ae0c04a48c1c40edee34079e3d1dc28d, 0x2a0001284c00cf7a1606c024a3827ad30df21624c550a51b1e7aaf02adc4a1a7c24a55da001500013c033de8580483628e5a721437c55102095ee0155800ec0801500004a1641b5a6b5223081000019ef0120230b01286c, 0x1dc40c9182118ce749e8a1000019ef33c65212619825206e741083b000f78e14852041903c80904a6de3346f2ba48c76ada18c28569825000a1d474698ce9cc6c27654216c128000d8019ef0128580556c469904b4d94c85, 0xc0541dc6c7bc1be42c4984cabc769214f83d0000150d8019ef012142191ce8212071920c02f89311953aef88a284000060d80541dc82142f78090c65da3b638052142000033de0df1253c0c6000f78094852ba3b56982f, 0xf4494ab830680c62439182041b0003f2192bd4810005a6b017c9632bedb9929b926244ca4a865a910d4687a0f40005084f51c0180a83b8d81b1ef0122060887a46e5a630a404138db1455927e8a43d00010304428427a8e, 0xd89ce43103858b6c26470284f3c2728e1800c0a015f02650d1a36e150f71a28150001be42c4918e1b0000067bc0547a02173a1903648518c054000a151c13c033de0d80547a02173a190d884c0771b2410125a70ac802af, 0x85b0b88211e000f44821040005bd4c104000ca19d8571e80000a83507601a414660d23180001506a0ec031b75621a45080002a0ec033de90a3182700093c0d5ce8350001182b3a2076000033de024054dbab18a6ca61983b, 0xd320958ba125e3400928e17a0299213085644d382d450c21c1a135000a116986f260000680358306c53ec3a2aec91a0487684d447a1270aed2c469c3816d68e935b78c0c0864955b44bc0033223cccdc30302ba49c001c9, 0x7bcceda584511a4f826a488163156d0d327a4ad5988d000d505e830680d5643c7e8ba7b54e13e0004d4033de02a0ec1a869904ac5d092f4e11c07529e276002158ed200a789c0003624c21590053c4dc000067bc0541d835, 0x2a0ec033de06a1a6412b17424bc0822d2ae340468fd51c2f4d8b400ae49e4388d00055c08015742340032b19040d41dbde0244ca1b3981fab92400cd7b11156292753b21d9c0fd00055c08015742341ce8065632081a83b, 0x7423409793526e4e09dc495863f055b712ba1f23408d6dc6744680000cf789a8150760d434c825624edd08d00244bc9c4495862adb895d8e0da07e1372ae2363cb2590e438d5370516b586b8766f8234003d779c1d83b000, 0x8930ad61ad351d0601381e0424aa3805247004c958002bab5c290ea254001ea3f303c0417d2d82540780004e02a0d41d8067bc04969c7a1da4016b84f11a1a47e82129449c003f32543f40000602a0ec1a869563209ef012, 0xd21f0680fd742018003de51d0609c12a8e014a433175861f0a195f02700d97238042da08728b5ac20c410777521f0002053ea1dc3b80044c20c41800024019ef0150760d434c825622347e92b51d061384701d4a7834800, 0x1041d83bba80f80020c28e6ccc922847902115ca1a450d20020c46951cf789c00602500e3403b09d010873406847641d80079843427000516b58418820eeea41d8008d2a3a380ea5ae0540001200c0541d83509c28463127, 0x21c1a40f3668071a04f8017531e627a7703c0010f90f13e0020c28e04e0180901003c1e479c847122340f000214440468007da2d44f86900106234a8e7bc4e0092c300ce743cafa62e3a81d8690f81388740407600145ad6, 0x3261a400449830a38092a7207116232ef076001ef00602a0780b03b2060bc0f0008311a5473de270018090163ec3407ec8862e25075403470d022e36821ca2d6b0831041ddd483b0000ee0c46951cf789c0125861f027404, 0x106cc9d49aa0f80020c46951cf789c08209ca2c270007bc07a24c850df06234a8e270018090163ec8e24c3860763407ec885662522e4036d0c91b73381b643834b96516c64418820aaea43bc050ee00110bf057a1dc003d7, 0x3c1bc274188d2a389c077501126428060242864c2382acbe8078cd48ae149084e00106234a8e7bc4e00f06f0eea0242b8685b0103e10e516284004040f8208d50c875224c3e00000c049b3b322af2397d0f310400202403, 0x106147079834e74270270ee001fca996c8d94dc04e00106234a8e00c049ef13803c1be42c490eea002710a1e655a30a3814315c0f000015062348125f4ace280a118cc655a8c22140005317618c001c2b2e85a284003de, 0xc6be831800500079fc90d7bb215c292185b126348121580a81bb6893043831a8b5881f03a863000fb9f9bed06e0dc000374080dc002808311a5470060242ae2b943470914ab00f5f4434004188d2a389c3dd1343bd5990a, 0xde001e73d70e01c0002053ea1c4388008d20494700603c1dd6c3f983018c0b1f61a03f51c09405d26201c6870cd9192b381b6a643e069392e58732b36584ca23bb80c60010cbd71741f0003d605c0b80000603c1de34812, 0x128da20190e6c8a2d6b1aa1061d5d48ba0000780307721418c38469024c5dfc90d8b80591c071000fe60c28e02af743842e656e12018cd6c8a64380007bafe60c28e654e0e018cd6caa64380000c61bc318000de1c438383]
private def sub_c_0_3 : List Nat := [0x1e655848a388d004c413671aedacd808d6f0a2d6b46b0ec1c0004188d2a39ee938054da08728b5ac1d43b0c80c600234806024079fc87721418c38071174be85602a6d043945ad60ea1d86401e0001c234a8e5b0fe4680fd, 0x70ace06d8d16721d4684472061c0002217e0ae03a80000c7da34a8e024db9928fd86ec343880002407a0c2707bb12431c6951c4e0032c31f81c00786a04ec95991d91aedc03800003d0613846951c4e0094495863f0032fa, 0x11a4030128921c58bb9d0f21c40001e8309c234a8e00c049ee9388921c1920715871e6284615f43cc3800000c0587e82f2061c40001e8309c1eec498d2a389c00602418c380163ec8b51c00f0e23f06b49d1d121a34437, 0x8d2048033de0eec5e2e10a51cb61fc81e830058fb0d045a02c4a04e5330b9963646d4358d589f0e21d41c81e0008ac3a875000fb12f0750008852a07100007a0c0064e01c04d0ab194a000b22d47117038bde7d4fe54c870, 0xde0dc0040100ca3a0c4697bc1dd4f948214f740f1b70249c15986f8b8b0ca1a450561395432c24c0dc0046900c0483806f02af79eebf90eec5c8545c03cb0c3b0ab2860dc0f0008d201809077158be83b0000e01bc0abdd, 0x106234a8e06e4e0094495863f05581e36e019fc87753e1c013b686dc438ecad66e01d8410d76cadf0d5070000f5cc70820011a2010910ec001fc9b71501380789114e76420b6e0e0000030127bcf743b90a06e2ad402c3, 0x871eaae20ee000db8a805603db38918d01d80001e36f06234a8e00c1c0138a80d50dc488f353e29c208700001c00f4728311a54703727004a24ac31f82acdb806648da1b710e3b2b583b077104d9c64070000f68c6877, 0xc63a9ef4017baff1f532c290310932a80e00020c46951c0194f2b38e01e600863000078dbc188d2a381b8634e03aa3829e06e0020c46951c0dc9c01e00c04a24ac31563f03847964a7643b0276e035d990631d51c03b863, 0x6dedba1742d87e3a0003359383f00980b1a20000786a0022e8004188d2a380f1b700c0dc0b22d1503c038077270d9e341f61d52191c3358b835d8232701e3ce1fa9f1f83f5b709f000f75f50ca0ee001b3c68830a3803270, 0x73a3f48188750c9ca3a837000018fb01e0241dc650d71770acd8b275083cd6d8d01fadbdb742e06e0000328e8d30600f1b706e058fb0f045a2a1b3c680e01dc9c09f1743448b0e803c000031f61aec119380f1e6a7c680fd, 0x5080dc0001e1749f41b8063ecd9c092701d414def4017ba011fe32c6c9068a40ef8b91de100d01fa49805ab51ccaa2174756d41c5431ab26c0e63f38b494e5438039000fb4708700007d429853000078030374e0acc3cc01, 0x785d27d06f26dfc80a608f79380701fa1c592057226a1843a8d06e001fcbde1d4018fb0d01fb221922bb7e90b805871000fe5ef00a206fda1944110ecc598356072704380007a2a541c80003c2e93e8370721de158ea, 0x790c9ab09f000f740f0ba4fa2264d80a648cc47e9038646e9ab089000f74800060251e97c8f3026c9dc29181120003bc2b0e20000f03709cf782b8705089c21583700022443a8d0e00000f2864e412c2b8008ea12e1b04b, 0x8da8ca1b0ee20607412078114cedab493514104aab9d0e0001f488a1140001bc2803c01942071461261fa3dd200224460bb9370e93eaf93ec04d92b8585a2240000602402997324662728af89f5fa410798bb000018fb0fd, 0x6dd0ba16a3093a1c00001e00c0481b8162ac9f45600f0d4f7805070376cb998c8590c57d7e837000cedab4936a8f70f74596811883800003c0180903785022437ad30e0f79eebf909d06877c9b62e0dc0001e0e0a19ec04b, 0x2ac9f435010664cd4afc8590cbf43800003c0180903729804015a7d02c1c0653f47ec8c0680fd0df22169b171de0dc0000603c9f40b0127ba6c4980712001c081a498db261430890e000237413112000031f602c3407eb6f, 0x86c40df1a8d069010edad4750ea40d1681268e5408383ec3f5a0038000018093f909d06a4dc7a1a200089c6d86c2ec0001e06efa8d88122980401594a2601c48049c8ae925180d01fa1be4447a0e20001bbea03c01809016, 0xddf507166b2180f0064fa458fb08916f15caf80b1120001bbea0e2cd642b6703c2ed4303811221c77078114709450890006de142701120000f0d181a0484483807000146c367c60e2021db750ea4d583800007803012, 0x18fb328112faa430939385324d89f126000053241fa40e191ba6ac27c000132bedb8940fd1260000781064810481ab41120001bbea00c04838b3590b2184480f0d4cc8af9ca126bf44e8f30e2000050063ec27da0093, 0x8a0d9998b2e061214af9ca65ebb5a88571fa0e17e95606e000090021500794cbf97bc4c13e83706e001ee80602c029920fd20710636c4306e0000f01206efa9941b10e01c444a7d126cd5c294c0564c08011893800a16802, 0xf6025a4701905c122fe0e00013ead47b012c1bc3a17a91c06417048bf81c0007f2029ef1132600dc0001e0240094c8a87f2f7898037176a196a03400400209834068000012997f2f78090a803c4c0801b100cc901b810, 0x7f202958c536cc0c03807158a0e00001203c0080323502c5581a0384fb0e85e82719a1c16287186ca760f42272a54444851018765238b672f2947cb8370824ce2089000eb5d884d1260016f4217fc224004177a70f123871, 0x3c0180123502c9f4ab0120680e1ee8898742f4382d458a1c61b29d844544064a516c0e0003dd7f202a2832e11241d8933190b218afafd112000053f95a8b1558c530e2d98180890000d00f0060048d40b27d2ac0481c089, 0x4600b0160005a640076ad70700000f0060240091a8162ac9f41c2860aef602589f874fe4053de8a60fc9803754a4023688965cc90208b65fa57c50802000cb9fcbde90a1a450bb71ec2a85b00040a650550004322a84f800, 0x500a5c768831f4ea44180036eb01fcc0d7bc13e3303888cf8e024858921bc0501a0ae041b3331226a01459438ae20c7d3a9034000051077b0fe5ef038581140500570ae0000506f0d2cb889a804ad15c2b8000de0d061232, 0x2cb022801a50420e4c3861121a48f3383b20b00000a64acb8ec949208a008c0890000281a28282f141fcc0d7bd119f1c858921bc2788302122434a561123b441800438224448007d89884480080802867bf97bcd9998949, 0x1f0e813b9d0f22dd413d8050aa649bba2906a0cf29c2ae76592b380d2b4c368f2227198693dd8da1b4003ba350f621b0200db0303986d0001c61b29d900544fc0b70000d00104f36e078030127f2f7a330380df1264282c, 0x3ec13cdb8123503864da99676d2c8304e86ef7992b380701a474000350018fb01609f122018e15602319db4b20c3840000602c918680cf64c3441ea551c20010f9141a200110a5119e00016034184008279b703c018092c0, 0x680b0368163ec8ca188327743a020c488063c1fdab01a033d9303d4aa93c4d02c0010ac4d3dd134000031f609e6dc092dc0d50dd3630d82f1747eb951e00000900f5329b19dc178bb0d9ca8417f90e0208000650c5dd006, 0x88c104003195831a4208000040793927e8300b00001106af602583d54a07800006024078011b709e0b16a3d8096bbc1ead98ccb71fca99054ac1cea470f20300e8701c23407300200041e0e43607a0000104f36e078030c2, 0x13ed00ecb42538d44f6b5408200249bba0220d40301236e13d6c4665b8fe54cab00da33ddb8d23da3840004f36f116232ed19e000093dd19a381c1aed54e1f0368000040d408aa503c04881bfc04508a2282c36e13d76841, 0x14b1494ec891cd00da48e11d01112c84400087c8d8e8000885298e10000080883508202a12aa586d08809272874ac0164283f128a4049b6320b00000206a04552806024f4c5f84102cbf816834926f71dd39d1c29c81643a, 0x2191497f8410010d813b9d0f253caa0203a51fdcb47b8a41040000203c0441a806024a9420c36015094161b709eb616e008936fed5801608920067bb97ba335c2383378479ca9d9058000051b70220d427ad85b8ac24dafe, 0x220d6161ba8cb156458f00003080883500c04a1b1038780597f0e80000481a811184b78031b709ec66332dc7f2a64153fb5600597f4520e239820c8c72e384000c286c09c6a0f972a24c20ba173074a3f9542bc4464b3ca, 0x4e122c7b0000040b0740e10240d4088c25bc019ef3fc7f205a12afe3f03c0370f20000080883584a0b0740c202526c078f06320ac780000040b07081206a044612de03c01a1127e83f1487348c1e0f79fe04e02c24478000, 0xda335dcb84706478de1d972a120003f90140fcdb84f8ccb60780000220d547469830a7c74000004078088350240b0612de1c23a2110f2859116328f654522e0c4868aac49fc8f08752893f02c000008160e81c20441ac65, 0x591fe0f03f7730800101e06a01a1d2b04fd0a1b236553a6e24783a02cf7048b3f10c10c792375aa1f44880016a468790000591fc0101e0220d40301236e13c2faef8750ec0b04888f115512db89217c000480040d4033dd, 0x208000488f67ba019168160040781641e46d0801fc7f0de3f54915724aca866c2e7083f4003dd802018090a553a03092a0c7d4d923948e91ec30430f23863f5668fd000f2cad8fd0000b20f2720040441ac654e122c7b000, 0x1851fc031b709eb616e3fb5600595484819e1200002c0040441a80602417e1001f904ac45185d5f40580f8000591fe0f00203c0441a81207e8d9dc8911ecf747ea700ee2686520c468e11c180c03e4103e2db03e001f893c, 0xbf0800802b4fcbe80b05d8820280f8000220d4db84f5b017c0049b298fe6104660900001647f83c0080f01106a0487801f1841201fc2046c9c9dcc31874ac19da7e850a75aa48f074f700f8000240081a8110590787801f, 0x8583b87402c02417c2402b1510a1b3a9f06029dee39d3a0271a6360514200451064e09f22ac371563f01e3323b235db80480000180103503e40c0b011024b617d0a30200c1b30480000087402c03c0441a8060250780f848, 0x863c96a8d71220003e8c504841d1dc1e51a3543da4e1ae0002505b5142ac00048936fe63340d2980180103503e40c0b00486c0b00881215114c36077648f704f33b122000632db5fa50c3b80000c0081a81f20605808804, 0x1d51c16d8ab0001be42c551220000300206a07c81816022012164361d00b009048936531fcc661221dc37c858aa1200009109126dfcc6681a5300300206a07c818160083ba1b0e805807808b24662f70e109e6982adaec93, 0xe6b71fcb4e5604c9dc3b73da3f00004800c0081a81f206058088048583ba1b0e8058078090d736e13c2fc665b8fe59b02a5607404e13269924ddc3b75aabbc391969181dd76b6f2083d8000911568d22a81390cbf46b800, 0x3f0d82402c1d03d87e03f068a347e806206058088048583b80f3363a02701990a0000912c83f068495063648e4b543007d32c0cd3f87757ef1dc29070660003f15c20e0006aaef2642e07e8008502e05c00086c13c2fc82, 0x3e000030120040d40881e0583a00fc361dc010818160903d87e03f068a34853f981aac44f3dc73ac904e0775aa658010000240081a81f86c120160e81ec3f01f83451a3f40310302c0449290a904ac57d10a00004801035, 0x140b20d8227b80c51b03483cc64160000580497d3f97bc00a162d8206a381847a1281be42bcf468d0192c987b8e1878c2d058000092fa7f30340500206a078742d82060c04a3cf680f701889e46ca341600008c1582a3a0, 0x407c8182288204a2183507ab4d7dc4604400081c418db10c1a8007f2ac64100a00407c030125b0a382782c02c40e20c1b04510c160007f3208092b100407d6c04f5f4040ab82c058000010125f407d6c030128f3da028e, 0x81c82d06c75244931dcc1708c000031560f300417b9d0220080f8125a6268800ed492be63981384c0ec0000203e40c1d82f05e0000101f00cfe4053de904ac4160112ac40c1103b05e0b00000203e40c0946404413c11000, 0x7f90edfd85d8370b040c9b0e6b722186088304466426074e8dca9d90740001600203e018ab43b8520be410738340ec000062ac1e60082f00407c818111e60481dc465a8f602583d4984257d81908c0bc000c908c11800207, 0xc0481d0160e7210ec82c00407c1dc2558007a4149b08c120153dc5b8cfd9d86e10c10c792374b21f618ad50860014eb950900001649b00407c1dc257a70f20baa583c0fc27adc48eac0230000580080f83b84a01809103, 0x54ac15486d19aee5cab847066f00f0000580080f83b84a0181d016024b000f4829370b0234361dc3f19b0293a02714403451a2fc7e8330660001600203e0ee12806074058092c003c10e21ac109e33d6e0c2552ac023000, 0x874d48ecb256700cc2184688b0d9a71323daee00f00000407c092ef5523082300000407c092a75db124218007bacb0669c97080cc0007305926c0303a02c0080f83b84a0496048403c76419bdd00810e21ac109eb7061480, 0x5601a148168e4ac45c364418a7c3983a0dd06d9c3372a2d20ecbb00410882a33a1f25402b00079c2382a00086cd39a69323daee01d0000760b00101f00c0481d01603c28d7d01e0000b00101f00c04a4dc820e607892957, 0x102078000367a2900408007751f8f6a368180c5d99060ee0000f1b70240080f82c0770941580685205a392b1170d910629f0e60e83741b054e75dc8568fc3520634a2a87bdf58975100a42b00003c6dc0900203e0b01dc25, 0x6de0b00000203e0192315653f1a40b07103c048161b78411dd7f02c0000080f8460da10e2282c0000080f8060240b01dc2503c6dc15c298e4ac45c0166c88314f87307506c370562641dd9c337912d20aa3b3062150f7845, 0x3e018ab10303cad0178a86ac30e3f8560000780101f00c048db83b5b0558179035681500049b8ccfe41d80003c0080f8060244c92302702c559cea9f8d20b077004770edce842c69835e491b75de1c0390435a84107048c, 0xd90b055c5590cb6ca106d1dc40ce112302cd7423afd94c39c90a8a78e3884782c0000783600203e04a160ab8ab2196d8b488a1b40002c03c0080f8060241e40895680240e20c320ad1a64dc64150d58dd33185e15800002, 0x51c0080f877206ff0368770000b00100602c1583b8ee1027403b80009ea380f002052a293b4a61020001604f51c0780101f0251dc5a4207a6bf83b80073af71cfba079e1580001e00407c030120581502b29f8d326dfcbde, 0x2070823b8798021b2208111e63001801259230425c6d350b0e289ba0e509a2a887114a513a08120e315a40fb10c1c800079216e74beb5d78c5b5e0867210a2a01b67418ac14c82710c0010c881102000340b31020001604f, 0x696fec2c0000b0a38053668ef080182df7b0f4d3f0580007d4480860001c81628e03c13c0101f00c1dcab1038411de208812112993b12992abfc4080003c3001804f51c0194527f2522040002c51c0782780203e0183b956, 0x8165f43eac91831b4d42c38a26ea130721ce47c4082c000f623ac1c54c204003c50e441c3900073a7d8b039f0e47443e8004041c839000038c2c3900000407c030772ad0c88187905813c0f0723ece7c4087d0b619c43058, 0x22e75e81d178af11b01d412af2a341b80b11224d858000809830580000b00543600407c36c2500e001ef05e7c401403be47d0f980280003c0080f8060240b14704f1800c03b8791e6044ab40173a40e20c320d91de10058, 0x35c034003af23a350dc3370da0000101f014018ab3fb03c1943cc011e6d2db0495384cd4901b866ed786a29d7947c0ac05e0000b21b006816014038792ace742c17d0b00020582c0150d80f00203e019fe065568fec03879, 0x10d005a627637529869a8a18e18c75042000008030797a00b00f4368ee1602f08673a7440f956568196008f301a9da530425144763400d000fb8748420000080f80a7f70d80f2b40ca018e13357ec036048420da71db5b27, 0x9011fd6a0e10880340002c0150d80f00203e0180905801b06e12807169006110293a0a213b4a600e0002c01e0590da3b80200c0483c8f373af402f1d101a10894bca75a3514e8c101a000010060f2f401601e86d1dc2c05e, 0x2413c06bf9014f7a332d80be5581100d00013c038b800407c0943a560b716c02f01a0000f00203e0181643600e6dc2785408c9182b00d6987400284388a01c0002c0140080f80600e13c2a2462ad0940b1b708cf621b012, 0x407c03012044158160ee0080a4e842c5142444e2d30440000302202c03403c1803c0080f81284106c162fe0692020f82c0000080fbd3878a941600001a01c5c41803c0080f9035691060dc43044000038b88300080f806, 0xc0483c8112ac0b017c0158126cfb44811832e0d1345e911848ad48da044000071710600101f00c0483c8112ad00632103058000068071710600f00203e018090220f2044ab401206ad01a8915a60880000d00e2e20c01e, 0xc0000900600407c0f0078302e00682286c02a1043a02306e2182c02cbea4dca25bca9461002000044038220150e8068b88300780101f024ff02ec2c936244300ab8aa0b00001e00e088052b06cf0ea1b00d1710600101f, 0x4320d41a8000d02bc1a8000040b0178007da2b816000024a194e1a80440000923503c0000147c136e740900007af60612a00e7208a641a05124dcdbba01a6a19d0110000086f80d00019003807000f41ce80600e000010dd, 0xbc0001bb240ba0000905406e0dc00054024b002c0000042f02a054000fb9028be0a80000884f51c0f46103400e8b8194317746a00f1567360359d0220e66e42184408c001061251861100002f084d00218000040d421000, 0x294180000120a80680d00007a01c08a8e09e118158102981601784273a1e42ea0c08817c06b446506e42c8460001602102f0bc180273de0be2ec2f8000b010817b3a262c9c728f50be180000120a84c02f8006e0db9b89ca, 0xb2228000020fa204002191bc1f40005e0da44c278640e41bc3b800024a10390000a8d48368000840bc5c418086ce192ab09241a4593980c80348985e0ca0002a0125a6190000b883001cabc3a0860683005d04218c00012, 0x1202e20c0580b20bc4a80012a1642c8006e4dd215095000231a8b4412000249b9b11e000798811710600384f1140781085d4184944733b164ca046059114000090bd11c000278b88300f40814c0b00bc2ea0c0882c99408c, 0x93613c1409b0010605c09e14613c570000a8bb451800024a1c4f0000043604e0007ac6544d80000e11a0c0b80c61601784273a1e43288c2621dc0688a114000230811e6228478952ae0404d8f804222800157874d004d800, 0xcea845e80066c2ce06be31780000140486ce746eb9471476c5980007af60278275400ec5780007af60610345246dc278588d3061500ae0000f5ec0c206801dce879678ca5a184990124c4d809138011531230b62b95ba74, 0x1a12206580000e2284d80605e2b85fc18170189fcb66034f781809e1961e45e08a00015009464196000090620c40006100715f1dc5e0be0f22785f80017c2f05f000004010774181b02f53b1d0384ca45f0008311a54705b, 0x1ae34c0041815c06a1d0d70002e20c00719f2202e8d0874a48698001710600380605e084310607f227867bde0f31b45e0cf000150058cf000008092d31981bdef4557f23fc1725501603c1aac0016000090915a63300002f, 0x1384f5530800f2ca4128e169c384001b8118301558e10000bdce89c1840d02d84a466a0c0a0de000048e78d7000049478d30000494108a000309ec03d11434c230bf73a1e59e3290920244e07454c1180008a1960d0038d3, 0x875225a18101c20005c042196ce04f88c12a1b4068e10000491d0de0003081a00708c22817842196e743c8d39012481949386c3b99c0d71aa2706f0e11d055cdcc725562543680d08c0014704f1ce3a00001250c39c000ee, 0x1d2000090520a40001c0070683a0231560f2379cec178620181380a676a647080000e0d0740468302e0708d32ac1e46f401178e760bc460100e01c0000241501c0380002e20c0070683a0230198b324c6f0212ac3842c09f, 0xe0664022e1783b83c89c27a2795b94c17e0001c03d7b0118610115402fdce879678d0c0cc9b48e0440004606801c740381c234c0cc8086c2f0770041d2f4c1c0001383081a2475561d09185b4e86dc1d8a32ba4e037852, 0xf2181ce82f0220005f81109ea38230c206801c2fa2e03d05c10b9808c0001a01109e3085fc7451c0e0230070200aca60e105e1086585d7308307b80d0be1dddd1b98bace02f8000249f47080002213d4703807a11861034, 0x8302e0230c2138f601e93d54c1d21b4930f201c4d8630b0108328951180343b8460000e008c181701183c80767818c2c02f08432c32b981181dc0688f0b2164004011791b62306408c0006103400e0454704f17f1d023156, 0xc6000320720de180000545de17c000460222e20c03807af6003bf90bb19827ad90b2000088b88300e01ebd800c0bc6786209efe56cc6608c0002a0125a80e0000070700460c04600c0bc67862034044000599003b81c011, 0x51c1821b00a8da4950608e802f78178420f2d909889e3721640001100f0605c0387b00f42339d9101e42cc3a0b01086585f09e2783006322612098afb0e61180006013c160213dd6dcdc4800ff85418c398630000482a07a, 0xc60002583d7b0118088070b2a802fc690c018e36c010ca4543a05900001002865000f600885f0961185e0ee22a1d0318000960f42300751c1802c9137bb1b45e0ee0f22709e89e56f208a63f903c4941084c0c616400007, 0x69074826000096f602303d5411a4038630e41bc2cc01178e744380605e084138921c21dc3d49b1511d2283286766e8dd8a10c6000091460f40002a0125861dc0005900e18c3cc011791b4318008d22782807301ace9938e5, 0x986dc278af54017e4403b0a244955af118a130000070b213147063180278180791c2e741784c000ac6393f96c8830318000b212c1ebd808c04403aa08d218c3c89e0e65323907a0a091c2600d0180759d1a8774444f7338, 0x7a63544a8cb0d6490290a30de26c0004c00e34ddd06b0d60002a01258a254004367311fc490000f2044261b70711a42784600eb642c8ee0cb1149c15d1181483788f0000489508c0001184e13d56e16400046022f601e84b, 0x280500039d0f2044261b70711a42784600e23c490241362709e8bd5421d02505f7a63544a8a11bc8cd4181411e0021128d1420000884c36e0e23484f00e3b84dc7183c34c4d800022130db8388d2118278652703ba22807, 0x5b322047b9d1382f42313d5421298dc950bf0da1100a12abed4180f2c25504d8000980461e07b12a28541961884f182f80011ee743c8110986dc1c46909e118038928781ec1209b12a2709e8bd196a842f84a1423791da83, 0x1bd08847800022130db8388d213c2300773a1e40a2d911e3b832c45270574460520de050001b702213c260388d20516c88f910e742309c27a2f550b1b0e812a4a85f136122290816381b63408f0006dc0884f0980e234814, 0x5e2544789b14b0d85e0ee8784543a0140006dc0884c0711a42784602823c7602f12a084030078e3078698de0f305e0080a2700a99433b07c28c3781514a00009238146000090548ec26c0004c0220bc4a82100ef4c52c36, 0x8d21187601573a1e403c7183c34c1f0000221301c46908c01c0302f04223c4a8ec14b1c60f0d31bc1e60bc010144e0153286760f85186f02a0540004c02223c4d82f12a11a1b0bc1dd0f08a87414a000260460226dc27814, 0xf2044260388d20502300786c3b8020be7a63544e13d27025435bb876ea84210a32460f0460520de1ac0045d2ae6e44d8a30003260909b000055ce8790221301c46908c26c760cb1242561e03e1dc4543a03e00004426038, 0x94164050bd9102557d80f506550b085f0001ac0381573a1e42603e84434e3fc880220e2348461384f45e859542c6c254950be1640000702ae743c84c07c1ae110d30220e2348460ca492229380a4230378520000f80ab9d, 0xf23cc5e39d83c0bc138e71bc2543b4170140f80004c08c044038388d2055ce87907c1ae110d38fe1484e13d0b2a842f8480e914840b1c0db1a00a8000a4044260388d21ac0381573a1e41f4221a71fc9eb1b92a1184e2a1, 0xb20002a0840a40000a84c08c0440383e0a4164158271241c44a8420be34e0f28d07c00158c727f2ce01e364160db5dc1dd3b43202f80002a1182902b04e4c8490590000500389e6782fa3f8520000540a04c08c04403956, 0x540a04c08c044038e70b2a821e00a0425583c8f31bce740602f0ec0840000a86c1300a0071ce1640a8461a61ac6f0210901084087672e1481080002438c3580002a1180388f7a67e1cec360141203c8421021d9cb852, 0x8640700e0000387200e0000842c85a0420002d0a10b40001081502811803aa08784661b00a1411c82c89e6781ac240421021d9cb8520b20000302a68a1ac0000a86c0540a04600e1e479c0173a21c9c02f04e1c83b059, 0x51a1ac0485901a14012b43092000230070a0199a28250001195004c0220844a82f73a1e42101502801c070a08e427994b3c09202412c3e1391a21b86d0c2024002217e0ae436800014e54070850b2cec0686b00015084859, 0xe14012b4304a00017b9d0f232c2101100e1ec7c80a72a1644280d68a1402d0000980441089505ee743c8cb084054230070b4a802487b1f2029ca85910a035a28500920002305a5401300882112a0bdce8791961080a807, 0x17cca6199977060947f9ca1c01642c8000a84082c8000040d5ca8d472e5986f93937cca4b11544ec11c2e0250000ac5434318603c070000980441089505ee743c8cb084054232a00b41ac1280d0b203804bb7012001ce879, 0x1c0000a84c02201c1089505e109ce87909234c0480e1aa029ca8853dce5c0685068a0240000900e1300882112a0bdce87909234c2101508c0382fb290b24e80680e0001300889505ee743c8420bc118668071a6050738cb, 0x3d0045e39d0d926c5408700c0bc043f96ccca024c836766ee0132e39457c280080001504e8500000485c8490000f804c6902a0502604602201c4f02b5631c82807304e0341d33a64e038210950a41c5cc021000ce1929bd, 0x1e31d1602e012000090cc2003b56dc850d8ca40b2c0874029b333106044e322d41dc0d03c2865101581480800001c0884c028021470380c63004f0300f2385ce82f00e0000a04c08c01c0a83e0131a4738212ac1e47987a, 0x2a0000900400b080e834c900b516f3d8028002428ff05cf74940a9022000090087bc011fcc20022b4c37c5505c8d24d80f632b024001667802000012004021ef3f97ba268778a95b60256001606aca4970ff02200037c3a, 0xf0b501a286510050088000040a5cebd01ba050000020240200582c06ae7408b29028054771d00f0d314502907ccc45dad450c0d0088000de02c4d0c7560cd64c23c9360845549307c000092d46320f4108000251b6232d4, 0x16000010081702681486f0d831def3dd0083fc173f91de2a45a12e458025ec42206b26d3f41f6002900480001002c0882901000014bdd1de2a56d82900040076adb0520000900801626808ac0012fe5ef48502acc4770bb, 0x84507d430144eca20e810c92a1299481115803c9282e46c06c1f0110011de1041f5fe0641f000560a652402e000048013d84fcf4c522c70580d424011000024040b80de2462abde0080b9fc8b4468f621100f83e9f13f0a4, 0x802242ad31560ae392b1468d91fc813418b0c1d0350e71f4048000240205c00901604455a848aa06c770143849d9454a6010000058110122ae2ac865b60205c0b488a06c00002024024040b87bd004020057f23605a3d8, 0x5080521b02b8e4ac51a3647f2cda4c20c1b0e1899071770a346da7407e0d4612fe022000090020a801077436010b4c5582b8e4ac5423647f2cd9a681441836099071074ee1468733da9d23e8c20fa0d46080b0000482a002, 0x7a0374048000240082a00801202c088ee0dea100a3361b006ca60211840d13a01b0000482a0027f20200480b0221bd1a49870c04c92ac04f80b01ac2d8aedb80d8000a90d96c1320e6ee1dbb4e3da04c000120041507706f, 0x16cd86c0117b012c1eade0689d02d86754c04400054024b50610344e8a180a011000150010121dd036413e30423081a0b31b09d00a06750cadc1e80b0000482a0021dc0200480b0dea100a011037208108c20689d06c39d, 0x7c000090020a80245c4367f2ac1a78d50230e960035008020149001db214970aa036e18a642d93806c000340d20fe1081b0000482a2d45bc0f4088000a8010040090220ae392b16c8fe5061380741cc0480000415077008, 0x6faea06e8df1300f8f41ad08c2b44c8356800f8003f2192bd8230007acf5cd103e0000482a0020122e0024367f30e9582c06c90dda782c69c3540881b5a61be428aa4f8e199442d1be0f8ed9df71a06c0037c6facd5991ad, 0x5622e1e786e7f2d910602a73ae84a7bb304013438c0b12c0506c0c20689d00a0000040482a00886c010048b8037036413e35b11e810c850680f9dc3b78ba7b4348a364a1f41aa9c580f3c180940120002a0028082a8edb6c, 0xdc1f42304924afe5ef48288d1e8230000a8b61a907309200001012068ee8080350faac45c3f96c8494150b70440fa4d02d07a11800002068309e7ba129eecc4301b4e80f8003ee1b806c000120a80081a809010b013e82b]
private def sub_c_0_4 : List Nat := [0x6740586f9330780002a03f7741fdfcb644180fc000120041519c45d8fc2581634024a8313f36407ac481f8000040482a0090100d40a0100dcee82309694517408ade1710781f8f02a24940a0000040482a00906a0200a010, 0x28000090540040519c0090100fe3e94c9041ce243f96c8ac01e3ba0307b44b33a02c37dcd818000fcd0c8180300003f0683f2f2cb58b177206096a47030000090540040223ec827f2d915802a29912039b380120f0f706e, 0x123081a48077428dcab991bece824b4235083221a866967e20b8860368cc0c0450300010e26d0300002a0120040240401464ace00c0c206920034bba0527b56982b5622e2243f96c88b90647d0e6ce86fb9b02d03018820, 0x9442581ab388902140b0200001500c0140222e00402b562fe6393644184c804ade0190791b020000151ec03d5bc060000120a8b5008bd802200009054010052390185a8045ec01400015009002010052391575800d4161b9, 0x520fc000540040485c236014ee61d1a85803f816035372e6224016078000090540052000802b298b00160297bcfe54cb641eb23c51bb90620000905488d1e8148000a8008090140120200882b8e4ac45c3f96c883099020, 0x3dacf0690080000482a4649000159e34c3a004c00002024150041b709eb616e4667f2ac01503b0921cc09c871bf1909c8330120002a0120100240a0201840d2404310628b91b0b80780fdfcab01eb11a36ad3010001ef482, 0x6cf1a05d00936f0605f47768acec53835022b7a0f47f6991d2060f9026002110d572a1206a039022000014188d2a38138dd0582a053b671751a0048000a8020db84f022b62332dc076fe4152b073a02409c36264ee1dbc93, 0x41500428e8d2b60543678d004c6fb3a174024dbc1817d1dc08b568fe7b96f0c372af4c088000041500428e8d2b60543678d004c6fb276742e8049b78302fa3b9201f20459aade38307a3a0110000082a00851d1a56c0a8, 0x126de0c0be8ee1c42407d72e04e3f8195bc0502082000091d1742202800038a9d3f0544098000040482a00851d1a56c1b78302fa3b8a86cf1a05d0131bece80883533a2580a41e8fed5a3a0f90220002a2de1cd1480a000, 0x241500100851d1a56c1b78302fa3b82012c0d408809652cd00b0336dc38170a618b80cc00054010a3a34ad80126de0c42e39231db807c1c0408198000040d46f966274ca4b11544ec11c2e02c0000082a011010a3a34ad8, 0x72ca4198168d0998128000a9061471c1374dc0668e07064087f8390000482a002010a3a0c4695b06dc5f4770120441009684465c128d506b1f5ce82c6751a21b833374491ef3dd1b02f466a76706740861be0c21b416000, 0x8ee0441009600ab7a3fb3c02c9901200c00a0002a00851d1a56c00973a6dc5f4188440959e34c8e87400286c88b19455ae118f218028000241500100851d1a56c1b717d08a0c4770402581a81101265c128d50587b9cc8df, 0xfa030088187b00f571805000008090341848ba1883206a09d4149a07c060000020241500428e8311a56c1b700a0ae3947d0fa0301a81858a044000270e204e1b29d72e0648e041028030000120a8021474695b06de0c0be, 0xa0219382f6e0dac21325086341d081651c30092a0c03c6b9b249b6d4f7a1742d0e4060803f4938060000367a29040c00000a3402133964c36c0880000a07c0400000e014028000041500428e8d30616c1b700a0ae3947d, 0x72ece863b8670b1a0378531106ec0f01f5500824d8c682e1100c00006cf45220200001507101f00001404011084c942182f1a0e840b1b76d6c9c0c46803d26c0f8180000205c1b7150139b3bde8d06b89c36a0e50b80f800, 0x14c414128000a8080100007fafc190020000014178d0742e745c1b7394358e4b3543031dc29c303608205a763a006c001f51160800000203606c0000500e020178d0742059ce9480842e0db843670c940881801c7286b1c9, 0x5e34001ba102cce9938a2150d9c0db691046ac1036a7186fdcb0330aa00c000541cc0cc0000500e0200c04205e34001ba102c6dc0f0a86cf0dd9d327036da4411ab040da9c60252300b03906f04a000090545ac0b0000b5, 0x4040b016000038c20160003f2f2c0b817000298118230007e4118230000483a820000014680180066e19336686e2a012a8e0840bc5c1b7392461b4b6e1046b066b8d7064383602c0360000280800e2e0db82517d1dc0c042, 0x2e2a05943702e0000280805e341d08160842e0db81e51d1a09cb3964c6f1cab9926405c000050100bc683a102c1085c1b70300954700386e6e05436664c5100db6b6e06b0468cd6d2e2c1042e85a08c0ba3c05917001800, 0x6000028d005ee59cd13204a0002102f72ae64990230000140180d02e3402102f36e2a05d3676502c80c01b6d2db8d5bf4188329c63901f4080001c985d0b61f81b0000146804205eda9b79ab7e83106538b71e3e80c000, 0x400b41402c000150380200000204a88a06805c000050102e0db82f084341d08160060ae390630f4ce1928118d028806825378dbdb98cd0060000280805e341d08160842e0db80301a05c1001e51c4e41182519c7b5a640c, 0x1706dc1387116e04c19c3653b1fc0c881028e5c290411f253c2889306a050000021b40d4000080066dd470c0060384160001706dc15c720c60b00602b00001c06033102030000270e21201980000e18c1580317005dec03d, 0xf26c078a70720000400705600cdb8a8650cec1b0ba1c229e34836000020038a86ce00c5c1b78d013870bde01e1b0051bb663218af83506c0002a2fd06a0000382b05800c5c01402ef601e82005a0a00c80000e02002803, 0x2920d43b8ef0580002a01212c0e4000052907404e07408e0d80002c1706de3b8190560000c8bc1dc2700c8001dd0d8610348e89d24985b1aaaac0c80000e014019b705606454036650cec1c80a1e86ec04a5065c1a804800, 0x291c8060177b00801583405124e3482277400c003d807a12d5002b000020038390060b0470b8056050100170280000402c012034019b701e1d87083900001c0480673a00c5c1b7014fe5923de5621b01602b6860d877039, 0x874fe416482044000090540ae0b00000701005c1e82215c55c0804b7b00ad238280e72081902d074ee80682c3500a00005468e0b0000545fc0880000300e530080090280002a2fa0120000380836e2e00180901a0b047039, 0x5a088000540243ac1680000e00c04022830160abc3a014fe5e9c177bd2088e0280420a41645d8b21bc34c85068ee06982d65ce18dd82c0000484482d000150108210001500947a0500000380301005c1e82215c04014418, 0x5a000094480440000428e09e0780a00002802c0580000e02001805044a382788e0b0181fc8302aef7a4102c0504001081506802c7412f06e0185b00b0001500a8150001504a02c00000c038220581c45b81386c0281047f, 0x5b1a60c02c0671a01cc038042880682304a26c118000840e406b3a64e0381c80000a0bc683a102c050210251b6dbdb98cd0720000280800601c0582f1a0e840b0140840880f4033720b19cb4164cb71d1ab001a08c9c9bc, 0x60141194c51d0601580b05e341d081673a0b451b967343540e87b1d83781a41e1dc4543a02d000014178d07420582139573235c0e82d00008c05842086a645900d674c9c070250000140180701002c178d074205821014, 0x8d004017ba102c1081680d684ce993a9907428dca8d782e0900e8c3020000028230205300582f1a0e840b04272c0e86bc170480746183a00001c018050160bc68396046530160423dc6f5dd36935a6adc63ab3b60e800008, 0x9c0a1ef0040000140400300e08ca60100420d0058d00580be019b80c039c2ea990480359433b1540c4140040080019d3271ca0900000700a00c058d00465301646804b00c0801000001c028030465314741805602c6802c, 0x13ce7c483440200d8770658ee05411823000020020030c027806881120d11cf81006c3b832c7702a08c128000241523702300000d06030086160080000060201c0e706802c0000300e02c2102329804010804670c9412869, 0x6a20299433b3763d597331201214af835032000020028ee0640100000e00c040040420e0103d809726c2e837004cc605b5d05a008001c27bcc8d951d038acf1a41be05a00002901556008010000043640100001001001860, 0x6ce30008ab00040080000301002c300250320182e82305a238010060000100400300e27821016670c940f49b09c085ef0690500b40000300ad45b23de1770e9b8058230341b782300000c0400400e180118421c20c001062, 0x7b012c10247064cf0cf1480220000180702e0e05b8110000100180700413e34c188d00adb336702205c1529916e04c1987100c205cb8800180002a31900c000020028d2a3a0c468056d99b381102ea640600200001003366, 0x601c0104f018065fc8437bd1982c0280432162301a652cc45e0ee0400d9fa35166a008000121060800000500601c0600209e044178421a0ce192ba102c08a4d84e042f7834828032000018070080142c43a01e09dce811, 0x6e0040000800601c023f97bc0d00c8e78cc0a00d4856520640000700a010018c27f2f78050280522f07709c0e8740cb34c6bab6a49826034068000d503a9380d0000060200d0370320000200265ccc5981ca01800002008, 0x16e1c41388100ce5c400020000060c0020840e54c8b201ace99380e0040000380300a0040802f0843419c3257420581149b532085b20697bc0a0008000102380881000001003803010009fc843002d980800c0320841c466, 0x51404f92501e0423482b02e1c45b81386c01a3f80200001c018580131a4010000031a547418056008053f9086031ef0172924e007001000020070770de038000125000380000300e00634a8e8300ac0100902e03c19813, 0xd9d940b20d40600d8160000240080c01c0100180705900d4741817c0da3b86500c1b22381100c0002a317022000010420200000600202c03c0000a73a03800009014e84060000040bc050000040146800900000401807, 0x300010f91702e0000925702c000030030140340400f00202408c0303c1764d811000ce5930d10220000346901a0000480101e020020020200280180705900cdc0060c00840581e0481754c80d650cec0b0aa6dc04477806, 0x1601e01adc6ccac00380001e0200680a0060181a00709e3a00a05d93601c0000301c0040300400e0240780d018008320368163b832c7790040236c038cc0eda601303e059ab84d2530c40b81800e0010f0180300000e2d2, 0x76b71b333964cac01b0338163b832b5712e056234858927bcb69c400a0e15436e0806a0090132b0314008008ccb71fc82e026001f89410240000925500a0000600200a04c0100043a4b0098000060340080600819008838, 0x200204400800002034018080c00040000101a02c010000020240600e00e03c068030080080800a00c13e01c66]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2519 88 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
