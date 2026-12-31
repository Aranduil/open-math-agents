import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13)]
private def cube_s : List (Nat × Bool) := [(43, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 104096) = true := by decide
private def sub_pt_0 : List Nat := [0x763630007c1630006b0630003b063, 0x1001b18b1405c08b0007656300073563, 0x514710004d4710004947101c02d18b, 0x5d671000516710005d471000594710, 0x5da710005d87100051871000498710, 0x4e0710004a07100051e710004dc710, 0x5e471000564710005e2710005a0710, 0x49481000568710005a671000526710, 0x51681000496810005d481000594810, 0x49881000418810005d681000596810, 0x51c8100049c810005da81000518810, 0x5a2810005e0810004a0810005de810, 0x526810005e481000564810005e2810, 0x594910004d491000568810005a6810, 0x55891000518910005d6910005d4910, 0x5da9100041a910005d891000598910, 0x564910005e2910005a2910005a0910, 0x568910005a691000526910005e4910, 0x564a10005daa100055aa10004daa10, 0x568a10005a6a1000526a10005e4a10, 0x5dcb100051cb10004dcb100049cb10, 0x5a0b1000520b10004e0b10004a0b10, 0x5a6b1000526b1000564b10005e0b10, 0x4e0c10004a0c100051ec1000568b10, 0x526c1000564c10005a0c1000520c10, 0x4e0d10005dcd1000568c10005a6c10, 0x526d1000564d10005e0d10005a0d10, 0x564e100051ee1000568d10005a6d10, 0x568e10005a6e1000526e10005e4e10, 0x56501000568f1000526f1000564f10, 0x5d461800569010005a701000527010, 0x556618004566180041661800396618, 0x45861800418618005d661800596618, 0x55c6180051c6180045c61800518618, 0x5e0618005206180055e618005dc618, 0x5e461800564618005e2618005a2618, 0x51681800568618005a661800526618, 0x45e8180051c8180045c81800458818, 0x5a2818005608180052081800460818, 0x526818005e481800564818005e2818, 0x5149180049491800568818005a6818, 0x45c9180055a9180045891800554918, 0x560918004609180045e9180055c918, 0x5e491800564918005e2918005a2918, 0x4daa1800568918005a691800526918, 0x5e2a18005dea180055aa180051aa18, 0x5a6a1800526a18005e4a1800564a18, 0x560b1800520b1800460b1800568a18, 0x526b1800564b18005e2b18005a2b18, 0x460c180051ec1800568b18005a6b18, 0x5e2c18005a2c1800560c18004a0c18, 0x4dcd1800568c1800526c1800564c18, 0x5a2d1800560d1800460d180055cd18, 0x568d1800526d1800564d18005e2d18, 0x564e18005e2e18005a2e180049ee18, 0x5e2f18005a2f1800568e1800526e18, 0x5e3018005a301800568f1800564f18, 0x594520004945200056901800527018, 0x5d652000596520004d652000496520, 0x59852000518520004d852000498520, 0x55c520004dc5200049c5200059a520, 0x520520004e0520004a05200059c520, 0x564520005e2520005a2520005a0520, 0x568520005a652000526520005e4520, 0x498720004587200055672000456720, 0x51e7200045c7200045a72000518720, 0x5e2720005a2720004a072000460720, 0x514920005687200052672000564720, 0x518920004589200051692000456920, 0x5a2920004609200045c9200049a920, 0x526920005e492000564920005e2920, 0x51aa20004daa2000568920005a6920, 0x564a200055ea200059aa200055aa20, 0x568a20005a6a2000526a20005e4a20, 0x4a0b200059cb200049cb200045cb20, 0x5a2b20005a0b2000520b20004e0b20, 0x526b20005e4b2000564b20005e2b20, 0x51ec200045ec2000568b20005a6b20, 0x5a0c2000520c20004a0c2000460c20, 0x526c2000564c20005e2c20005a2c20, 0x49cd200045cd2000568c20005a6c20, 0x5a2d2000520d20004a0d200051cd20, 0x526d20005e4d2000564d20005e2d20, 0x5e2e20005a2e200045ee2000568d20, 0x568e20005a6e2000526e2000564e20, 0x526f2000564f20005e2f20005a2f20, 0x5e3020005a302000568f20005a6f20, 0x5a702000527020005e502000565020, 0x4d662800594628004d462800569020, 0x5d86280059862800558628004d8628, 0x5de628005dc6280059c6280059a628, 0x5a2628005e0628005a0628004e0628, 0x526628005e462800564628005e2628, 0x594828004d482800568628005a6628, 0x4d8828005d682800596828005d4828, 0x5dc8280059c8280059a82800598828, 0x5a0828004e0828004a08280059e828, 0x5e482800564828005e2828005a2828, 0x4daa2800568828005a682800526828, 0x5dea280059ea28005daa280059aa28, 0x5a6a2800526a28005e4a2800564a28, 0x59cb280055cb280051cb2800568a28, 0x564b28005e0b28005a0b28004a0b28, 0x568b28005a6b2800526b28005e4b28, 0x564c2800560c28004a0c280055ec28, 0x568c28005a6c2800526c28005e4c28, 0x5a6d2800526d28005e4d2800564d28, 0x526e28005e4e2800564e280049ee28, 0x56502800526f2800564f28005a6e28, 0x554730005a702800527028005e5028, 0x4d873000516730005d473000594730, 0x51c7300051a7300049a73000518730, 0x5e2730005a27300052073000460730, 0x5a673000526730005e473000564730, 0x5e4a3000564a300059aa3000568730, 0x4e0b300059cb30005a6a3000526a30, 0x5e4b3000564b30005a2b3000520b30, 0x4a0c3000460c3000568b3000526b30, 0x5e4c3000564c30005e2c30005a2c30, 0x59cd3000568c30005a6c3000526c30, 0x526d30005e4d3000564d30005a2d30, 0x564e30005e2e30005a2e3000568d30, 0x5a2f30005a6e3000526e30005e4e30, 0x526f30005e4f3000564f30005e2f30, 0x565030005e3030005a303000568f30, 0x51aa38005a703000527030005e5030, 0x564a380055ea380051ea38005daa38, 0x568a38005a6a3800526a38005e4a38, 0x564b38005e2b38005a2b3800560b38, 0x568b38005a6b3800526b38005e4b38, 0x5a2c3800460c380055ec380045ec38, 0x5a6c3800526c3800564c38005e2c38, 0x564d38005e2d38005a2d3800568c38, 0x5e2e38005a2e3800568d38005e4d38, 0x5e2f38005a2f38005e4e3800564e38, 0x5e3038005a3038005e4f3800564f38, 0x59aa400055aa40005a7038005e5038, 0x5a6a4000526a40005e4a40005dea40, 0x4a0b4000460b40005dcb400045cb40, 0x564b40005e2b40005a2b40005a0b40, 0x568b40005a6b4000526b40005e4b40, 0x4a0c4000460c40005dec400059ec40, 0x564c40005e2c40005a2c40005a0c40, 0x460d40005a6c4000526c40005e4c40, 0x564d40005e2d40005a2d40005a0d40, 0x5a2e400051ee4000526d40005e4d40, 0x526e40005e4e4000564e40005e2e40, 0x564f40005e2f40005a2f40005a6e40, 0x5a304000568f4000526f40005e4f40, 0x5a704000527040005e5040005e3040, 0x59cb48005e4a48005daa480055aa48, 0x568b48005e2b48005a2b48004a0b48, 0x5e4c4800564c48005e2c48005a2c48, 0x564d48005e2d48005a2d4800568c48, 0x5e2e48005a2e4800568d48005e4d48, 0x568f48005e2f48005a2f48005e4e48, 0x564d50005e2d50005e3048005a3048, 0x568d50005a6d5000526d50005e4d50, 0x5a6f5000526f50005e4f5000564f50, 0x564e58005e2e58005a2e5800568f50, 0x568e58005a6e5800526e58005e4e58, 0x5e505800565058005e3058005a3058, 0x5a2f6000569058005a705800527058, 0x526f60005e4f6000564f60005e2f60, 0x5e3060005a306000568f60005a6f60, 0x5a706000527060005e506000565060, 0x564e68005e2e68005a2e6800569060, 0x568e68005a6e6800526e68005e4e68, 0x5e506800565068005e3068005a3068, 0x5a2f7000569068005a706800527068, 0x5a6f70005e4f7000564f70005e2f70, 0xa906201099062010910620100568f70, 0xb946201091462010b9062010b106201, 0xbd062010b5062010bcc62010b486201, 0xb1882010a988201091882010b546201, 0xbd482010b5482010bd082010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xa44c20109c4c2010944c2010b48a201, 0xa4a220109ca22010b48c2010ac4c201, 0xbdaa2010bda82010b5242010ace2201, 0xb5483010bd083010bcc83010b488301, 0x99ca301091ca3010bd883010bd48301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xb54a3010bd0a3010b50a3010bcca301, 0xa48e30109c8e3010bd8a3010bd4a301, 0xb54e3010bd0e3010bcce3010b48e301, 0xbd663010b5243010bd8e3010bd4e301, 0x9a0c4010920c4010bdaa3010bda8301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd0c4010b50c4010bccc4010b48c401, 0xb4904010a4904010bd8c4010bd4c401, 0xb5504010bd104010bcd04010acd0401, 0xbd664010b5244010bd904010bd50401, 0x924e50108a4e5010bdaa4010bda8401, 0xb24e5010aa4e5010a24e50109a4e501, 0x9c52501094525010acce5010ba4e501, 0xbcd25010b4925010ac525010a452501, 0xbd925010bd525010b5525010bd12501, 0xbda85010ace25010a4a250109ca2501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xbd906010b5506010a49060109450601, 0xac526010a45260109c5260109452601, 0xb5126010bcd26010b49260109c92601, 0x9ca26010bd926010b5526010bd12601, 0xbd666010b5246010ace26010a4a2601, 0x9a50701092507010bdaa6010bda8601, 0x9c907010ba507010b2507010aa50701, 0xbcd07010acd07010b4907010a490701, 0xb4927010a4927010bd907010b550701, 0xb5527010bd127010b5127010bcd2701, 0xbd667010b5247010bd927010bd52701, 0xac52801094528010bdaa7010bda8701, 0xbcd28010acd28010b4928010a492801, 0xbd528010b5528010bd128010b512801, 0xace28010a4a280109ca28010bd92801, 0xbdaa8010bda88010bd668010b524801, 0xb5249010ace29010a4a290109ca2901, 0x5a883110bdaa9010bda89010bd66901, 0x62c8311082883110728831106288311, 0x83883110730831107ac831106ac8311, 0x728a3110628a31105a8a311083c8311, 0x7aca31106aca311062ca3110828a311, 0x73143110b2d4311062d431106b0a311, 0x9394311083943110b31431109314311, 0x9b1631106b16311094143110b394311, 0x93d63110935631107b563110b316311, 0xb35831109b583110b3d631109bd6311, 0xb41e3110b3da311093da3110bb98311, 0x828c4110728c4110628c41105a8c411, 0x7acc41106acc411062cc4110928c411, 0x838c41107b4c4110730c41106b0c411, 0x73144110bad4411062d4411083cc411, 0xbb944110ab94411083944110bb14411, 0xbb1641106b164110bc1441109414411, 0xb35641109b564110935641107b56411, 0x9b584110bbd64110abd6411093d6411, 0x9c1c41109bda4110bb984110b358411, 0x62d45110b41e4110ac1e4110bc1c411, 0x8c1451108b9451108b1451108ad4511, 0x8ad461108c1e51108bd651108b56511, 0x8c1461108b946110931461107314611, 0x93d661108bd661106b1661109414611, 0x839441907314419062d441908c1e611, 0xbb164190b31641906b164190bc14419, 0xb3984190bb584190b3584190bbd6419, 0xb41e4190bc1c4190b41c4190bb98419, 0x728e5190628e51905a8e5190bc1e419, 0x730e51907ace51906ace519062ce519, 0x6b1651907314519062d45190838e519, 0xb35651907b565190b31651909b16519, 0xbb985190b3985190b3585190bb56519, 0x7314719062d47190bc1c51909bda519, 0x9b1671906b16719083947190b314719, 0x9b587190bbd671907b567190b316719, 0xb398719093987190bb587190b358719, 0x9c1c7190941c7190b4987190bb98719, 0x629062105a906210b41e71909c1e719, 0x6ad0621062d06210829062107290621, 0x83906210731062106b1062107ad0621, 0x839462107314621062d4621083d0621, 0xbb166210b31662106b166210ac14621, 0xb3d66210bb566210b35662107b56621, 0xa3986210bb586210b3586210bbd6621, 0xbc1c6210bbda6210bd586210bb98621, 0xbad4821062d48210bc1e6210bd1c621, 0xac148210ab948210839482107314821, 0xbb168210ab1682106b168210bc14821, 0x93988210b3568210ab5682107b56821, 0xb41c82109bda8210bb988210b398821, 0xb41e8210ac1e8210b55c8210bc1c821, 0x6b1272907ad272906ad2729062d2729, 0x83d27290839272907b5272907312729, 0xab947290ab1472907314729062d4729, 0x9b5672907b567290ab167290ac14729, 0xac1c7290a41c7290a3da72909bda729, 0xac149290ab949290731492908ad4929, 0x9bd69290a35692908b5692906b16929, 0xac148310839483106ad283109bda929, 0x9c1c8310ab988310ab1683106b16831, 0xb35893109bd6931093d693107314931, 0xb41e93109c1e9310b41c9310b398931, 0x72928390629283905a928390b560931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xab1483907314839062d4839083d2839, 0x6b168390ac148390a39483908394839, 0xa398839093d68390a3568390ab16839, 0xac1c8390a3da8390b4988390b398839, 0xb49e8390b41e8390ac1e83909c1e839, 0x6b16939083949390b31493907314939, 0xb3d69390bb569390b35693907b56939, 0xb3989390bb589390b3589390bbd6939, 0xbc1c9390b41c9390b3da9390bb98939, 0xb5609390b4a09390bc1e9390b41e939, 0xbb949410b3149410bad4941062d4941, 0xbb569410b3569410b31694106b16941, 0xbb989410b3989410b3589410b3d6941, 0xb41e9410bc1c9410b41c9410b3da941, 0x6108200059082000390820acde941, 0x5b882000538820004388200069082, 0x52102000421020003a1020006e082, 0x439020006a102000621020005a102, 0x65102000641020005b90200053902, 0x3b2020006d902000659020006d102, 0x632020005b2020005320200043202, 0x5ba0200053a0200043a020006b202, 0x6e20200065a020006d20200064202, 0x643020005bb0200053b0200043b02, 0x6db0200065b020006d30200065302, 0x6e502000543820004c3820006e302, 0x5190a0004990a0004190a0006e582, 0x4c10a0006990a0006190a0005990a, 0x6c90a0005c90a0006410a0005410a, 0x6d90a0006590a0006d10a0006510a, 0x4a98a0004298a0003a98a0006e10a, 0x6a98a0006298a0005a98a0005298a, 0x5b98a0005398a0004b98a0004398a, 0x5c98a0006418a0005418a0004c18a, 0x6598a0006d18a0006518a0006c98a, 0x4ba8a00043a8a0006e18a0006d98a, 0x5428a0004c28a0005ba8a00053a8a, 0x6528a0006ca8a0005ca8a0006428a, 0x6e28a0006da8a00065a8a0006d28a, 0x6540a0005cb8a0005438a0004c38a, 0x439920006e58a0006e50a0006dc8a, 0x4c1920005b992000539920004b992, 0x6c9920005c9920006419200054192, 0x6d992000659920006d19200065192, 0x542120004c21200053a120006e192, 0x652120006ca120005ca1200064212, 0x6e2120006da1200065a120006d212, 0x654120005cb92000543920004c392, 0x43a9a0006e5920006e5120006dc92, 0x5429a0004c29a00053a9a0004ba9a, 0x6529a0006ca9a0005ca9a0006429a, 0x6e29a0006da9a00065a9a0006d29a, 0x6541a0005cb9a0005439a0004c39a, 0x4bb220006e59a0006e51a0006dc9a, 0x5cb2200064322000543220004c322, 0x65b220006d322000653220006cb22, 0x543a20004c3a20006e3220006db22, 0x6e5220006dca2000654220005cba2, 0x53b2a0004bb2a00043b2a0006e5a2, 0x6432a0005432a0004c32a0005bb2a, 0x6d32a0006532a0006cb2a0005cb2a, 0x4c3aa0006e32a0006db2a00065b2a, 0x6dcaa0006542a0005cbaa000543aa, 0x543b20004c3b20006e5aa0006e52a, 0x6e5320006dcb2000654320005cbb2, 0x240000000c000000040006e5b2, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x14c000001340000011c000000f4, 0x1ac000001940000017c00000164, 0x55c00000554000001d4000001c4, 0x58c000005740000056c00000564, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x67400000664000005fc000005ec, 0x79400000784000007740000067c, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0xabc00000ab4000009ac000009a4, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdec00000de400000ddc00000dd4, 0xe3c00000e2400000e0c00000df4, 0xe6c00000e6400000e5c00000e54, 0xef400000e9400000e8c00000e7c, 0xf3c00000f1c00000f0400000efc, 0xf8c00000f7c00000f6400000f54, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10c4000010b4000010a40000108c, 0x110c00001104000010e4000010dc, 0x11340000112c000011240000111c, 0x11540000114c000011440000113c, 0x117c00001174000011640000115c, 0x122c000012240000121c00001214, 0x125c0000124c0000124400001234, 0x1434000013240000127400001264, 0x165c000016540000144c0000143c, 0x1684000016740000166c00001664, 0x16ac0000169c000016940000168c, 0x177c0000176c00001764000016b4, 0x188c000018840000187c00001874, 0x18bc000018ac000018a400001894, 0x18ec000018dc000018d4000018cc, 0x1aa400001a9c00001a9400001984, 0x1ac400001abc00001ab400001aac, 0x1af400001ae400001adc00001acc, 0x1bdc00001bd400001bc400001bb4, 0x1cc400001cb400001c0400001bf4, 0x1ce400001cdc00001cd400001ccc, 0x1d1400001d0400001cfc00001cec, 0x15d00001dc4]
private def sub_c_0_0 : List Nat := [0x23167ae05d1b7e4316d8fbb33676cde5b0019632cb23cb40032908dcb20032909ccb0002bd5c2cae003295c1cac002bd118caa002bdd7daf80032957aaf75f2bd800ca55eabdd7b00194aea6540015eacd65300194abd57a, 0xb865c0c28fa5e76680057aca596c4e5c4b99736e75cf11b66ae859911a0032957acb6272e25ccb9a464468ad667716e3dc8b96432e52db67f7272e599583692cdda2b3b686cf88d0003f4c41735df97000652af423579b23, 0x11a002bd65201167ae05d1b7e4316d8fbb33676cd8080015eb2908d5dcbb48cd9a218b6d9faea1f642ce1d97b3366eced9fb4368ae08fdcb8bd568b3967402004000b2eb06d25c100194abd08db356f2dfd99b823eee12e2, 0xaf794abd5aab696d6bedbeb7b5fec0d83b096dae988db6f756e0db8bac3f6dcdd7b0b6eaec2aeb7776acd365088b1164972b84001b2b66bb6b2d660466ca001963122e566800652af75ead557db7d6f6ccd9bb3b682d1da1, 0x616ba40f10b08824d58ae71382b40eb565700cd5c000668cd4ba65d0015ef2957ab555f6df5bd2197088cb3fb696d6bfd81b076107e988b0abbd57587b1362ec658d67796db5844588b24b965c0015eb2911815ab472d800, 0x15e9752ed5dc42c5988f562c856b81e1440d0e2b435d2002bd6526d2dac2391815aac55c000ca4c658d65db2eb059fdb4b6b6fade97466cb1cbb2c457006ce4b085aed2d7384411eda5b5aec5dc02404800af5949a8352, 0xcbada9b58485d2b3574800ca55e9645b4b6ac21752ed5dcba4858b3592ac5a5b2103c07c51034686ba4006521382b5b534e646118e43496100032957a5919759b2c7570ba456b6a69c11885b49640078c4af123c1215fabf, 0xca76647d57c5c5978b8af4cbe00329b20b32b887d65e00194f2a5bfb3374f2b186caf70d90000af43e87d000010ba6be65560f709842db60e002bd10c610002bd57bca4022d557db7d6f4862dbb844672e3196340255fac8, 0x120ca7338006d4daf32e66000c198291ecca003295e1bc20032fe63b2f7447d6556199900057a21798c00653b79952dfd99ba75f32ae56caf70f2d65fcc198731324cbe0032909dcc40032908ecc2003290aecc000183dbc, 0x160abad25b3b34111622c92e56cc0030560d99b33e690015eebd65215d702e6dd1ba76fee65d513b7597a5d711d99eec57db56236ed5acb82d96d6daeb5f6c2d8db2cd16688f11a622ab88004458999c002c6b679a0000b0, 0xcc56cf30dcc6679ab35e6c61070da766d00194ee8599cd8002bd5cfcd6003295cecd4002bddb3afb6cc00652af565edf599b7b66c8659db576d2d65b5b5a276d733f233682d7dd3b436c2eada3b6375ad95d7bb1769b291b, 0x10239920aeb8174edfdd5bad75eec5da6ca2c08dad1060002bd5d8cec003295d7cea002bd5d6ce8003295d5ce6003295cdce4003295c0ce20033166eb8978737de0ce0003290adcde003315c4bc378330669cdb9b8002e9, 0x3862c0005d1ce573338dbfcb00c331b525b4b947d01bcf19e400672b9966562677b3b67ada08d5936dae0db72e56e2dddb9b759e000652b736e400652b6d6d80057ab379dc006521380c16b2f411c0c000652af427158830, 0x1619873d000b3d9c33c800af567ed15a1ce0002bd5c9b92002bd5c8b90003295c7b8e003380b0cc36a9945b3b8ac0b2c5c600194ae3328000bd1925b3cc19c7395d1ba76fee66736119d33ae76bb4d945811b55d9e594346, 0x19fd6db3f311a000057a2180715967f000be982e7e636b0b3f83562ad78c467e000c1982900cfe000ba98a5ecd787f18862b9f8002fa60b995b4ab8238b097b175cfa001a8b5221f9f00065257aac84767b0019a7375b3, 0xaf75eb2957d648cfcb888e388022ea5d0ba773ee758fb98d758c18530a0032957a15a4616b58f0015eb2958eb1f65ecc5aab79712e8dd2b2166eead91b3975ac9670baf64ed25d8b29766caddbbb965aeee8013e2399258e, 0xb7d6f6cdd9d218b9ec9919b3d68163da112368d9ab2bb48122cd593000d2c240b16d364c0003331164586d920015eb2910c57aac8e209db696d6c8800af794abd58eafb5fac01850679ec0409db9960ae6dceba173ec8000, 0xcb00d15bab959024d5b8006b8c057fb5a23cbfc00652b7d6400001c066d0ac7000570b2c0e2b6684ad80057aca563ac85beb7b666cdd9db257073c88d067646da5b513a025642b2570d3566ab6b2607d5b000ca55eacbd99, 0x62f74cb96735af9d2eee75bb99daed2ff0015eebf57e0016673bd9d56f678e26555f4c19829c321ed3d7f8006517173158f11b66ae0ab7000c919f9856b9642de9c4610adc2233b63e718c2800592b35945c56c4d917f835, 0xb1ec1982e61cf8be8e1b5400194adab25000616c881c676111b5b3d644bfd77ddfb29772cab256a87132ab0660abe8e190f69ebfc00662b1f74eed673ced9d33ad95001776ef594000daec881c5ff5f2bf580b05988c358f, 0x62400192b5eb680d73d81c69d98ce1abc624000c2aff62576d9d81b6a4d3731b0660a479b5366b2b63d92db43879857d2ff000bfd86985088dada6b22036d5331186b2b63eee312bbb6516bddf2e4bbd8900064ad52da655, 0xced76aee678af861986e7f389776ca2d7bbebbcb831d5c45cb2c65964ec9c0057c1f45c17d17000176d895956a8d4d8900067776ecae6fcaac95af2b160cc16da035cf6bcc0e1c3cf8d500033b6acc4b31658cfeba96b663, 0xb2d9f0e1aef5f45cdb30002003f18d59600198f2ab4eb280000e1c4b4cbbcb933a387965a12e515ebb95cb5406ad98006526c0d884eb540015fac0582cc461ac7b0d630710b83530006157facd6259cae9dccce798b3a675, 0x30abff29e54b7f666e9e56caf70f31186b1ec61b536b1f59957f80030abfd66b1264eae1b3328b8b9895958f6d599731d9467c0732c2e55dc2bd7f8005feb3593ab830ac4b3db53b32b133bd9dcf3706d2b6661b65183305, 0xcdd9bc7d8fb0006141a2cc5863ecc498b6363ec002cd596b087d98906cb0cc28005fec21868fbb339deceab130a0233ce626a9705af8fd5f8c0c1aacd584110c498a676b0d6f01b090281a834b55e4387d800af43ec7d800, 0x30c003308b0cc5712f0de0b8b71ee45cccd59af365cbb95726cce77b3b9e6e0e60b8cac73d30560d9ed7d1c35b59f33ee7e56d6387dacb5a211c7e32f6365d4c2800cc22c33109fb89786e2b5f6bd72ef05c7b95982e45c9, 0xcef6773cdc130ac2186ab61fa6216d35e5f80d4c52c230a0019fb0d64198cc3599cef67592de1b69780c59c3cf2ce999afa5e77047e9885df96daf17211ec6d7018a56c003309710116416b5bdcc662c0057cafc61ac0582, 0x696003322c866b97f319c66a4d44e281f592c9c0057bafec6000618606c48005ff9b4c0c006645c0bbc005aab89744c2ade5c0000042d6b1f9696f000b8cac7308b0cc5712f0dc5b99782e3e6acc172335e6cb9772ae4d99, 0xb8b9885857ccbf98c484dacb0b94e33526a35fd6481b03eb326d0006a4d44e4d7f00197f31e6468c7196bb669b400332328b8b9885857ccbf98d9a89064eb5d72b66cb0c9c003636c8d09a5987598b101b3660000c8c3ac4, 0x5d024d94e55cc0cb194800698da859b2c000ca596044652001622c01f967c0065fcc7991a957f036b26ce000cbf98f322e56cd962cd800b0f61ac4589001616c4d87b0e002bd3196357072ed9eb3f68ad0d98000c9f32328, 0x666ae565acc08ccbcbab14310d7daf0345720033265fb22daf31b3e5b43eac901c6bcb95a418a0882bd612b906aae400664cbf98d6d0fab339deceb286316cd93cdab8b60563598cc560ec5584b1361ecdaebb38072cf81b, 0x5b4b6d8e31dcb27119cb3a2ecc50006645739cae6662161986be5b49b56d9635bbb6f6eadc5b95720015ce5fcc79932ae6067d96192db4cc396599ab900197f31e645b43eacce77b3aca730d9ecf22c32ae60b297073136a, 0x3f961a2b4230ec6d6cb1d1fe2bd822ae235694002ee5ca2bed200038c071635a3000b1164972b44003295b0b42002bd5adb40002bd652b58cb00065fcc6c1ebe57e1f4c52c02da5e960b2c1c468cca40065fcc75f07d186, 0x67d698ba31023a2c9695a6001697322b965397ecce77b3b67983af6654476d3000cc99cae665fba79cf3a675ced769b2ab96536673bd9db3c236e0dab659682d75afb436c6d9668b45668222cc60eacb319735b768da7da4, 0x6cb686d8db2cd168acd04459812195da5b4cbbae70af5f2ab88d5a5000bb577093b9c0015cb29cc997ecce77b3b67846dc1ce5732d5b2cb416bad7da1b636cb3459ab4574f39e74ceb9daed365088b3024311656c1f31e58, 0x5a4620ba0915beb7c0033966e710b9adbba40033f8456917400065fcc7956ca36a6d6cfad365864b6d32c9c466773c002ed5dc2ced3000cc8ae594e5fb339deceb07ce574ecf5ccce76ac46e746597073ada0ced6baed5af, 0x5d596192db4cb39e5975c12e7749655d4000ae594e5fcc96673bd9d64b6d33cdc1cc76972ab3eb9ec1d592f4674b7d8dac22e4cb822aca06ad79b01875940032fe63cc8ca6cce77b3b67b2ab3e6199e6e0b073143fdaf2f0, 0x11b76ac0b2cb82d96c1da0b096bad7da1b636cb3459abb7709842dbbb8001593066044697e585066abaed800ca7952dfd99ba795abe65701170d6b58fcb576400664572ca72fd99cef67583ab2b4b95731b3eb9e116e82db, 0xcf2be9975c12e777c0066660577aef80008a0cdab5de000b82ece7f610b59595dccdf99822b3b066bd1811c4cb16d192b3b0015f2bf008b00b5ac15dccdf96aee800ce39cae8dd3b7f73339e58ce8bcf3ae59ced5f18c5ab, 0xce028573680000b2d6601dce00016daea6a39600eb5e68862337000cbf98ed2e5567d9932c325b687132cb39595860005d4bbf77174e6fbfe001705d9bbb6673bd9d676b6d6b2b260ac1aee67ccdf99822ddfcb0c96da1c3, 0x63160742000d0261741e83000b78045dc5ada0c002e0ca7766cc985af9a08002e064b6d0c2dd901177582b065ad77f2cacb582be979abc3880d56de7c6bc078c4344d020015cb29cc8b05662cbb4b9572fe6367d861a8e6e, 0x60ac1b31667604d601ab58000b80c2b28b6771582b06cc599d9fe88000bbd772ecbfeb3340681d05a0eee658bbba116366f5e6b06c1ae912568ac2306604cdb42e862e462170e87000d85ab036234d6f43000b0aabb42800, 0x121700005adb156cc482f4b60002bd2d62183f56ddad0015eebd652b81736e8dd3b7f732ea89dbacbd1815d711c272ec57db56236ed5acb82d96d6daeb5f6c2d8db2cd0242cd2d12356b0002e0b8d9e8c2ab16516cc23dc5, 0x636b1157e5d586c282411c6d2b8c0057baf55f58cb1ab82b707f08d314bf88611967f6c00057cb54ca18c5b3b8b60583669cc560ed666fb0961ac4000af75eabed85b0d622d83196357072e88db804308cb3fb0c0016b2f4, 0x62a4018d8fe312bf98a8005dfa1d5ce886b1a0741683b8cc2166acbcc5622be2d4562c15812f45a36c333d96b80b673284403643da3ad40015eebed96616c5c869735c77000057b66acd175891b555f56bae55c63f00f1c7, 0x15c4982661ec582e0570000ba4d86336c170003290b815c002bde5215d6aada5b513acfed9af4afa240b99c6230c158331513a002bdd7aca56aabedbeb7b6d2da90b230b959f09c2300032908e2e6cd19a89111c0008f35a, 0x59b758002ef597754002ef58f734002ef5876d4002ef584d1c002d4144460002ef624b515cb58d05a2184681cc4bd341d88b8cc0982db05d6c1b33d7c562b46e031511cabd615ac13b97561acb59b7a706e1bc5391f0e62a, 0x5092e343d71ade9eb44800a48a4aa1d65552a4295e870012ea64293c8e0030db039b7802ebcb35137613baa69ab7600061b60736f005d7966a265754b4eb35952576526a2a715d800144700dd700186f0ee1e9672cc002ef, 0xa969d54ecd6a9ba2eec000548a8ea5d494efa2c0055b55386e6dcdcc8f3553aaa852750eb8cc05254de9529452159b450009675dd4a6894ef52d3aaa4976a76a6a82ab4aa141cf3d12002bba9496737323a7555152d4fd50, 0xae2a4347000542a6b464c7508a72ad68d000a8d45d76d180030dcae60736eec689d15526a5a7753591eec0004eaa6e64e8a000a8aa4d4b4eea6b23e8900186d81cdbc0175e574b39dd3e2a3dd8d12a2e6328250956f45277, 0xb99786f066acd79b3300e01c998eca65544087199c06cb3a4400662b89786f06601c0390ae156cdb9bf2abdcd20002bd1562ac002bd15c2b8003290e01c0003290e41c800154a7a977a3c0057152530e9aa75d1da380053f, 0x22c458005b0b0da440013d2724dd813dccb0f700057a26e4dc0057a2724e40057a27a4f4000e01c82c331325b89786e65b4bc19ab35e6cd21a4582b065f456b2c9c37b99f084a1c80da400057a212424000b0cc571192db4, 0x43871a4434b30eb31620364a600331e621c039330594caa8810e35d80d96349800af453ca7800cc36a9945c5af9642deb18b0360ec2662b66c0982b06cb09211d667d236b2c32b186cb448b5c09519948d2616d1a480057a, 0x4c29ae4ac950015e88ce5c000b59ee3085b722000008cb8f70002a8adeaa54a0e41c1a4330d7cb54ca2d5db3b21715965bdcc4f72d05aed2598ca7e9311b6bee0da1b636cb342534908ea1b0e0001642ded6f6c6d91a3253, 0x2b493d2ac018788810e1178ea9bdb536bccba4c0057a22e45c0065819636992dc4bc3732da5e0cd402335b0560d9b0e267c42e83200e900019486d0da001948658cb000b58042e9af96aac85bd910c22e0aea11a85d0665c, 0xb54ca18c5abb21716c0b2cb7b60ed0584b5da4ee988db5f9cee0da1ce96c73adb2ced9a2ed59a2e6d956dab4610c198111a5f961419aae5680014a2a992abcf2cdaaaf9642deb28b8a36865aa8cdeba59f30560cc090ba0c, 0x610bf0002a95292555a2fccb0c96e25b40119657d2b4000a5154c955e7a4f2ce71ba374c46b1eaf8c62d5dbfce7706c0b2cce960ed0675b096bb3b5afbb5685b2db1b659a2cd5db6117096dafc000a5154c95d20bcf2cd7c, 0xcc64f4a7808388ba8658da7b2bf0006631c0a515425364b712f0db4bc0710f69f3caacfd7526f4e5966341ed00198d54aa85f8cf9a365538974446d7cb69706db253b6eb1adddb8b756e529800cc64f4a7e584908e975436, 0xb22c211021c90f9612423a5b4bb5770e280c321ec8d17ae48a14a2844d2161a14a28cc107fb1b6330556333466a070e3b4f3da000e61f52e50560a800ca432064000b54ca2e293d29eba96de581963699f3d9cab7098f000, 0x6108810e2f449e95643e584908e96d2ed5dc38a030c87b2345eb92285289a1a14a608be47f893636c659a97282a0033193d29f5dd54569c3736d4a68f1c0aa65da75ac95bd3a4d798ea71819ed5f95f2d5328b8a93d2ab1e, 0x3e221b3957f440872e75d1b9996127a5590e75c00008cc64f554a94caaccd37a728d075ce0c219322190e3d95d432c43000ca42184300027a53cec9e68430d00066327a53d4a68f1c0aa65da755515bd4e57cb54ca18f5c5, 0x3af94ede654b7f666e9d7c1f59572b657b867b4b8ae2cb1965919d70016f329d99b7f952e9e56caf70ebe008caa3e97a434640c8d716583da000a7d775515a70dcdb529a3c7056f5529d26bcc7cc67b60a8085e90d19d339, 0xbb9901cf3bccd99a0883b118044000842780e7c5d39e000bd02677ac8c002fc868c817e000674ce6e7320000ad0a7aa9528aa192dc4bc3732da5e0cd59af362fc868ce99c8863e2218005775515a70dcdb529a3c702a9, 0xd1f5bc702b427a53d81e00baf59271a88a12a0d3bd205532ee59ab210d9612423a5dabba1b0e249e95418e5ecc6b69752fc1f48810e406190f6468bd72450a5142264485e011485646220e7e7f38cb181880069f1fd031cf, 0x5254829ba901c0ad0a793d3aec1c18886af83e8442fc5b4b8ade1ed3160c4000cb1b4f64440005515bc702b460e21954a94b2f642ccdbdcef98eceb3ecab6798f2204382217a25310c00127a5590e2200061b95caa26da94, 0x95d31d4229c98d2e2ad2895515dd4a0315274dc43571adfa3c18800550a4ab2d72520aa695cbb53e9d69008600186e573039b7802ebcb3bb09d25a4c750931944d77529a367729cab4aa25c4d7ad29df472a9d1f2eeb7a75, 0xcc22c3315c4bc37832ae60b28ccd06a18cb3000c5800ca436c6d800ca433066000c098149100055221ab90d151d4d043000ae55c5490d1000aa5546474ee9f29fd7053aa3a948860012ceec61b9b69d25a68d9dcc0f005d7, 0xb5f706d0db1b659a0e334269661d662c406c62c000cc1b797f31a0d431000eb800b555f1945c5b56cb2d05aeb679897a660ba6236d7e73b836873a5b1ceb6cb3b668bb4772cd1cc3d2d9531a6d4b7184e780019836f2fe63, 0x6d4dadae91e138b4d770b33b0000e257c651716d5b2cb416bae988db5f9cee0da1ce96c73adb2ced9a2ed59a38cd95b36585dcb94579d700197f3198baf96a9945abb6771596662b40bd2d71cf67e75f2c33e6c6d932a88d, 0xc1f2fe635e8778f02ea68d96192dc4bc36d2f01e73b59672aa624d9194f00003bcc1d7a2b2cbf98d06a1803475f2aa624d9250f000060ebd15965fcc6cfce201a651714ebe553b0cf9b536b5ab96059aed3bc0032958f, 0xb34716c62f9b1646ac3a5300197cc3597b339decee636a47b6ca672b3c236e65c1cb05ccc42c66859e00d9ed00197cc3597b339dece9edb3c236e0973310b198f8453da0032fe63caa9893633ecb0c96da1e73b5966329ed, 0xb699659d339afe61800186b2f6673bd9dce567846dccb83960c91a535ecfacab654c89b52dc525c40032f986b2f6673bd9dcc6d4aca34ece567846dcc6316aee0e58b2b605961886cb60ed0342b1b612d75afb436c6d9668, 0x11acb2e0da0b5d6bed0db1b659a2cd0b315ecad72dcecfebe55711a5c40032f9edce574ee66734769273a675ced769b2a644db1c8f6800cbf98f2aa624d9250f68003c0c1d5965fcc6ba96d986b2e7b529ae2caacfb2c325, 0x5a43fc8eb1063c002c7b2b122ca99b0b2126bb98f000cbec1d5901acc6b8b2ab3e6d4dad99da6cb1966e2b285c40032fb075640690c20d3c198f395d3b999cd1da49ce92073ae58cecb6976aeebb43e9b2d99cef676cf5ab, 0x15eebd57db66432d6b3f23646c0057a23246d8791b00196ec29500015e89f13e0015e8a811d00197f3198b60eac8f018641a8600d1ed5c4711945c547692640e585b4bb58f5a66d2dac8e8b15a40680057c60eda98f655, 0x6048ed24ca70420032cafa3ce76a3298b00186d81cdbc0175e574b3562b58042e923a4fabe5aa650c62c85c5b036f6c1c886116118d5c1632b6c4699e2a19708d9250128ed24c295910d4bc82130cef4108000ba16d66986, 0x1b7984582facc57333566bcd870f3e20d431000f00003163306ddb323a4fb30bd81619bf315d1bc1784ed00019836f34db323a4fb30bd8cb396999dc4bc3982f018b00186e57021bb99bd74e6656498936043316ca2e2e58, 0x329120d798b0009510fa718e80840061b95d36c0d0211b6330c59da60ac1ad6667cdeac4211e0af8ca18c590b8b606dee62b06bd18133fb088350c150b0da449fdc07b0c54791a57c8068001da60d6b0c5e6f562109828cc, 0xcd870da9adacf96673bd9dcf37073eb31cfd63965acc0b811c3b32f3aa7c1ce18b000c1ad6669cdeac42126b60b99f0db039b75f194318b21716c0dbdcc560d7a30267f611242182a161b48821b2cb96e02da6367f486b15, 0x34c0e6de00bae36c6618bb6798458662b89786e2dccbc171f35660b919af36e6ccdf72d845ca61b726cce77b3b9e6e08fd324694d7ad17ce2e8c5800966c15836692b44dad6667cdeac42118bcc39ec582facc57333566b, 0xb7b9619f30242e8ed24c7241ab6eef2c1310648d29af6ad1492d9ed00002174d7cb55642deb085b6f72e131a633973379b333c02558aed5dcba9640e218c768c32cd6f81dcf000003cd24238466d47680061b9692b949cb9, 0x186e5a4ae5272e40d3039b7802ebcb33167816b2b2bb963f332624d810cf6e59cb4beae2dccb8f9aae466bcd972ce25ca5b7726cce77b3b9e6e099234a6bcb9c5265c96cc58005ad7715958fccc10d36262af8ca2c85c5, 0x690da0f8adb6a45cce2b3a3da002cb9c4cfece96617238ab11858483e2002cbe1b60736f005d795d2cd2d845596b30c30763c0b6d06a183892259cb3a3fa038eb1f169ef300e9c92e4c38cf99477a7b40019234a6be291e0, 0x41abb5770c61c4d21b467fb4cb2d6634c30c1d823214718d9c6b0cd4c49b1fb90238871963102000bd0811c563e8f525c72204001912f9144278869025f6ec4ad102000cf986597c372bb2c325bc36d2f06594c49b0f6b2e, 0x4c89b52d8453c0b196dd9a41a862449fdb49961a136647a92e391ed00165d5961b9b69d25a303c0175e574b36187b576aee5d431906a1820499136a5b08b225661fd69eb94668af69807d042c4348f86209983da00175218, 0x566b16c28476ce2bc8d2d53da00183ab2cbf98f0dcdb4e92d181e00baf2ba59d97b339dece9ed58370422e7911aca32adc567c40b2c10200165f2fd99cef67583ab2cc786e574db3db957395d3b3d73339e74ceb9daed365, 0x41a8623925c340648d29af311119a11fd3400018e31d3526822b1a0000c1d5965fcc786e6d902af95f87d580618b6ac1583cab966c25d1ba79cf3a675ced769b2a644da96c229ed3c0b6d8e31d388ce59d176204002e8acb, 0xcd1668b99ed5db6998f1ed00197f31e584a6d0906a183fb118f68003bcc532fd99cef67583e63c372b9862dacab9cacf5ccb568ed24e58659682d75afb436c6d9668b349a1319a05b65cd299a0000c330dcdb4e92d2574b3, 0x4c67b56da0d4311cad1044596b30f8986090da995b114b80dd882dd1640dc0030333e650ba45177aca81b837000bb6d331e3e2002e79a535e7b4f68003bc620c9314cbf6673bd9d60f9cacf5ccb56cb2d05aeb5f686d8db2, 0x197c811de62969ee7837ce574db2dccce776b3a676cea0dc001de62997ecce77b3b73ecf08d06f7041b8003bcc532fd99cef676e7d9ece5732d5b2cb416bad7da1b636cb34249c372b91dcdb4e92d181e00baf2ccd059a, 0xca2e2e5fcc7955860fa631606c1d84cc16518436bc36c0e6dcb313ab199a335b14754f85878c44682230458049c2687174e1c400672b9998858661af96ace788d658cfee0da0b5d6bed0db1b659a0481c66ccb972c0b2, 0x5d6b945981c5d0b315704821aac038800cc4cf98661b9b72cc5d09f7e8d7daf1fd314d218dac24d098cd21a9068f922aac332c2400065fcc7955860fab339decee60b2998438b19b30408480710015eebeb1a5af974e3102, 0xa7e48b015095155340d18b29f97f318370e365ee88facaac301b800c372b8663039b7802ebcb35049d25a284ab636f2fe639722cb2ae60b28da9b5b0c6108350c2704c03eacce77b3a1c4582bd66798992db4cf3966e0890, 0xd1b3b818aa3517a3263293504a125cd5b55221ab183755191d3ba7ca7f5c13aa929ad4d94a03100186e6ddd84e92d259831516a8d81caed1b3bb4629398ca125ce00baea0aad886ac6aa6b90d1a694da602944ef35b03a75, 0x968c0f005d795d2cf2383798ea8d45e8c98ca4d414e25155365cd5bc14a7692a949ac06a9a07151aaae81d6cadb8094860610d8200d000a3981c430001a35993e071000a114e55a06e0030dcdbbb09d25a303c0175e574b3, 0x18c36067e5fcc79919aac832c6196486e0cce1ccb0005dabb9750cf11e834e340232c002bd10620c002a25664f862c00071baea3555d6cadb40f01090244a429a07100181303086c1024000607c101c400031c3736eec274, 0xb82122d11de00197f31e6467cd1b2a9d739e00183d7ccbf98f324e25dabb96d2ea19e36106bfd20c65ae73363aa7c0e78915a45647fc19632b74df97369eb1b3f996000c1c9a9a05a4b4c489cf0004d89ab0434000176aee, 0x11b6bdb2dc1b436c6d96682e6aded12db088834e32cc69f2083704803e7b588b4566c5d0c3b1b2e8001945c53ca758ef9ed598b0563186b44f28331ed00173abfe58b1c7b400664590cd594e5fcc6c1d9f1cfcaaadc46b2b, 0x846b48ac959000c1d59664af8ca2e2dab659682d765fcc7956ca88db5ed96e0da1b636cb342b7b4411165acc30c1b83b0486567b59b1d53e0f2ccb00060eacb3257c651716d5b2cb416bb2fe6332d9619f1cf3bd956caa3b, 0x651716be65fcc73baa254aa4b389839745e86598633ecb0bb5772ea19e3606320d7fa418acb35590be0c31a037edc58206e1ff6898c9740005089b3d237e0032fe635d5990ac9bf69f9fcdf2c62b200176b07b9cce0f8091, 0x19836f31cdb4e92d181e00baf2cece20d430070febf4b3e06c35ae83bc2e9759de001992be65fb339deced986517158c581b07612c5587b3f98e710d818cff4831bf586b3d5f65d340b09b885c3bc000c306670e6fc00664, 0xa954970dcdb4e92d181e00baf2ba59d7c650c62d5d99b8b60596677b07682ced84b5c5d3314dacd1662c5589b3677b2c33ecab6bed95a1b625d0006646517172fd7c631606c1d84b339dececdab3162ac3ac664f6cf0dcae, 0x199194e5fb339deced9eb9e98b31e5567d9e6e0b07cb1964ef20d388bd19cb3a3be796322df6365c99725b4d1229a61fd392d3ce48005b6d49a8a16423248ef173672ceabf9de000cdd9757f4d0cc8ef000cbf98f324ee, 0x42c79400655cbf98f321de5dabb9755cf19e36106a183fa9b1313fd9128512db4c6d1698ef0001b63333034e6d4dad06a183fa9a932bf49242e8ef1de00100975a14166ba0ef000cc9964e4e6116198af0de0cab981999c9, 0xcb6c0b37a6b67e92175bd641a860108d8804ba0869de001302a5525c372ba6de5fcc998cba1c95b43eacce77b3b67b2a9de690d3d729e5cc0d39b536b41a9a9328af924ba10b174000d3da42ed5dcbaad20cf1b0835a63fd, 0xcb2cccef000cc22c3315c4b9772af0de0b8b71ee45c9b339decee79b83980f6b081fac347e800cc22c3315c4bc378182b06cd2be8a6942cde70d75bd65ca36086ae83da00066293b54ca2d9dc560ac1b34e6229b6b0a1667, 0x11ec64811020007b6be5aab216f4ef5883bc003308b0cc5712f0dc5b99782e3e6acc172335e6cb9677ae50fb13f7255c35f6bcb3565ac2312b0c1b2ff67ac200fab66a27b4000cc52677b308b0cc5712f0de0cc03f568e5b, 0x36d49a834d2161118330061e7c57babc1fc0797eaaf3142856e25300070ce45b357e7c40065213e23d590085d2bb8468ad3da00166abb560b4047ad738ad49a801e2180032957ab7d6f59233f38843180832588aed58187, 0xb0767560dc15d5612cc08d42e54135e5c2365292489c042d85800a215a002bd652b7d6f481033b256458cb1ab82430192f23dab5d2981b2ecd49a6ad921611049b0061ebac4e0ad6c0c4cc509c00194abd31a6336fadead7, 0x2175f32c9715f442c002c1b2c648d7c53216002ee66f5d2acb33043bb377582b0629a5089b328b8b961815de598b1960986b441b8333ab204001499de5dabb96b0cf1b00217493e7ad5f2d5328631666ecdc5b039de44308, 0x53b4954a60a0e262e6001aa88aa2b35689ad52a5c97415a42c568002177188580096731d45cc650556e5ce1b9b777337ae9564c1b330434d9766eed99cef67481659cf2beae09c45b65cd7ab2e2341152d90b21600183305, 0x13030db039b7802ebcb34e92d263a8b98ca0aadaa3d193894554d53b52a92cb995c42f2fe6439398d945c5cb0cfb2a8b260e6597a1cf2180030dcae9677626da7496931f462936060c7005d79c4a2945cc650556d51d4d, 0x4b7699b4081001496a5171640c1d7a65f9dd98d76aee19e3617520d7fa419592da1f5992a24e22b26599aac85f0794df18634007040ac10dd688408006e2e6c630815dc2040030756597f31aeacc8712d19e5caa658eb971, 0xb28da9b5a0d4309a932c921f42e9fa1fd69ed210b0af5d0204002eb5ca2cd0a2e81f40033265fcc6b687d599cef676a5525c3736d3a4b4607802ebcae966bb5772ea19e36106a187fa206cf655b9e795362624287f644b4c, 0x5860d97fb3d61007d5b35113e0007ead11740033d0b0cc35f194318b67642e2d8160ac19815bd49160ed6142cce536c45844d65419fbd65d68606c0215d0b94868b2000a76a5525c372ba6de5fcc998c408db1982cb2ae60, 0xbb3716c0e77910c22c1d9d583706cc2eab082350b9504d79708d94a49227010b6160028821000562a4c6667a13f744210420002cb31325bc3716e65b4bc171f3066ab919af365cbb957245d0fb13eae1afb5e59ab2d61189, 0x4eaa8a674ee552aa06887100006818e1b9b77613a4b4607802ebcae9672e663aa3517a326329350538aada8aa9b8294ed25a94a526b071a895a2b318b5513005690c10210976aee5ac33c6c0085d24f9eb57cb54ca18c599, 0x5d561046a172a09af2e11b012955641863b4b3435871a6f30e4aa0c4c29d49291d4931caa542a4742046c22670ed84148950019484a88100186e6ddd84e92d2598c6084a126328b607802eba89aef2e00d03119e6fc6c54a, 0xb827116d9922e6bd5970fc08a96c8d31b62cb2d6645434e19027986336ef04e000c372ba6ddd84e92d25984250931945b03c0175d44d775292e00d031562bb5772d618c0217495caf96a994318bb3716c0c8861160d60dc1, 0x6fcf1170880100002ee66f5d3999362b2087766eea72650c62e2d81cb160d9f302b0885d2aa49bbd1d1662c6582882d12db310d85ab036bb6d6c56800bb99bd74ab2ccc10eecdddb339deceb06c36c0e6dcb3cb39e57d2bc]
private def sub_c_0_1 : List Nat := [0xbb09d25a4b360c4d82128498ca2d81e00baea26bba7203436a572949700c69bcc3a6aa4c65a759af52a7194d138ca056dc5cb0bcd9f30242e832ef401596b31632c10c861ad106e756501690bc124fd17b336372038b9972, 0xcef674401421242b72ce795f5704e22db2e6bd59bb2e1f81148d2c4598cc8331863be759cd04300177337ae9c3736d3a4b4607802ebcae9672ed3ad25a9440b2cafa5e7a404900012b77337ae956599821dd9bbac170dcdb, 0x586b65aa0800e224957d37a6a5011d1dd81610c003039b72cf00232a23804490006c4d701a11e6b42000061b95d36eec2749692cc2128498ca2d81e00baea26bba9497006818895bb99bd74e66564c158304326d766eed99, 0xa9a1c40061b95d36eec2749692cc2128498ca2d81e00baea26bba9497010ee32b130b5f2d5328b67642e2b0560d6f7315accce4dac40b0604b4575db0b803f08d66513ac558dac46b4b199a3355c6c7c4765d0d67540db4b, 0xcaacf9862b960eac994e64cb0bb5755ce100cdb42091b06b4ac20ff636c656c1c769f9fed1af91f961557095000ae72fe63b4b9559f6585d4920a79c46407984008000197f31da5caacf91d13d3b303c400009c549541aa4, 0xb9e9cb2ab29cbf6673bd9d60eacb3189564b6d33cdc1165965651c43e6b6da8b52aff1a4b9b2e08ab315d01f234aec5d000cc825592db427aae583e5fcc653d76aeab9c711903383b2798e7091826b48938b200197f31da5, 0x1f4b098db075e8be47e900310b0dafb5e068400002b960ebd1772edcbf98ed2e55618ac994b385f25d58dadd1f83ec1998755cc8857da66d03f40035e6be2807d800cbf98ed2e55618ae5839751febd87d0005276955ce64, 0x6c06187e0350688a1822b564249c9a11c826c24e716303acb48640f8f45f405ba277adb01d99714714805800aee934bfd4d8863d92b42c2180032fe63b4b9559f2b9cc973d83ab26bed798f83506811567106000ae594e64, 0xc36c0e574b4966a126328b9b7802eba89aeea4e6b8ba27b6955ce64b9e9cb2fe63caacf986329b339deceb0756453d4a4b8cf2202e0dd2cb2764f32ed5dcba97e0c64407110c26c5e8be07d31b584400b910606661d662ba, 0xcbf98ed2e5567d991945c5cb0ba9772ed653a12c1d8466ac3183ab2583a14038ff6365c87e2f95e568cc38a269ed017890e00e0019ada267cca2e2e585d4b21862b2608bc07e31b2eac81985a3b4c119a7b0b67801c03800, 0xcbf99331ab960eca5595a5cab73d9f0715264f66b8ba016ca3422c8b8b60f2c248475611755d059601c1981a000ae72fe635d56972ab3e618ca58398a0688a18db195e2c8614da624ed318210f1f8d3ec2e7f55c0cc002b9, 0x5141080061b60736f005d7bd77b659ccbbdca0a7ad46aaf565402a09f00c40061b60736f005d7bd77b65981a9977b941557ab2a114e4f80340030db039b7802ebcae9677613a4b40620682128453931944a8baeea502194f, 0xbed7e051d56528a8a984e3518a22b9564d1e4300029b14628c005f45537da7a5f850228c0027955b4f038800bdf7c421800c36c0e6de00baf2cd414b40340c6574f89e5a253caadadb5bd546474f94ed3bd4ba00a6ea8d56, 0x2380030db039b7802ebcb398ca265c01a0632ba792a7aef5954a11bc8f5713e2a9ae446c002a8ae543954e8f5075be95a90236002a3548086a6851d5c21c0030dcb40340c6575ebbdb36c212a0a8d52021aa15341c6835f4, 0xbb99bd74e6660ac1936159284ed5d584f2e8b48628bc6fc298bb325b69964422fa8ca79cbf800ca421042000cb020653b024925d80065214c2980013626944cba00029a531821590001b0372cd23c002f4cb49f0a9d3a546, 0x2a265ccd80027e18dd2197000b82ecb3bbbf7756d8085d370b2e3dccde0258d319562bb5772ea5906acd318919e478ed37d59a198cb0001ae36176189000b830db034ef36f005d795d2cd65acc6b016c8f064bb377560c88, 0x57369731b07cab73d592724d86fb402ea4408624b9be000cf8dc845ba0d21a92ea41c8672c49492ec9532db4cb27059932e8cc7a0df0006d4da0229b900186e6dae02fe65ae31856b15f2d9acdb20c1826070b7b62168924, 0x598c1d94e55b9e1b03205b564b058633e4e49b050e6ec30bb57718919ee1c622d21fec6cc89ae382284004b3c36c0e6de00bae16c0d031314c6cc89ae382ba9a88a103ab98508004408622199a77a0381cc8b3820032fe64, 0x30b5f1945b358cb06e2b0560d98ad666739eae0e48003b0274e7800bb2c21102185acc15835dc2b250b37bb57579999f0352e89c9366585fcd7925a568e87240010c97186e5a01a062c0e6de00baf2cf2fe6457369731acb, 0xb8d9e8c2ab16516cc2381eb8acf33103560411c002e0c8e9f146277bb286d842205acc15835dc1be38cac942cdeed73304f03c9b2028c5178df85317664b6d0e21c35f470c006521c638c006521be37c002cc0b6478321c9, 0x23d2b9466476069de5c600baf2cc2d86408fa22ecadbbbab06443dc60ac18ace7c284ed40f04f6a0b98878c5178b9dbf0ce08e0025c2e059819259e1b60736f005d70b77aef681a0624388f4ae51991d3bd5c98ca24e49c3, 0x4cb6d32cb2e66471423800c36c0e6de00bae06a5a10cbd77b41890e2369e677e0295d91eae2a95033d14dd454ef4f54651ec092ce632894f95888e5775293b258cf8a2e2857004759611c0061b9b77aef681a062439702cc, 0xc36c0e6de00bae06a5a10cbd77b41890e2369e677e0296731944cb895d91eae2a950345e7a29ba8b3e08e277aef4f54a28c9d947b0219bcbf9915cda537d98d83e55b9e11d9f2b23729b022dd0690d497520e4339624a325, 0x968432634b851211e834ee4f33beb656dc04a4149535c093854a51caeea9ea429a4ef91c23800c36c0e6de00baf2cc864c65132e25a01a0632baf5ded21c46d3ccef08eaa2b7d3d524a688e5775293b29ba8852759023800, 0x67777eeeadb01170b2e3dc15a02558aed5dcba9640c631233ced11e37eb34870005c0b2d6635830c47aecddd5832205680860ac189b159284eb9d58fc0ccb1086000c8f5713e2abae42840001a06386d81cdbc0175e574b3, 0x60eacb325a5b9f9572fe63c36c0e6d845ba0d21a8b525d4838fe21942c36865bfe7e82d05b2ec16800259a8498ca2545d7750137a5c61b9b6b808610eb8c615ac57cb66b36c83060981c2ded885a2490a899721c001705d9, 0xc36c0e6de00baf2ba59847508a02634b89bd3be7aa89516aaabbd65529a25510a15353eea4525506a4eb4a7c52335e9ad20a5643b322b9168ca5666805826188f2ed5dc318c48cf7166fc5c8dc588644d71a47ce11c002b9, 0x16ca0aad83195caa154d3dae49e65a4b951637147576a3ca4c8700050ea566f0dc0000c70db039b7802ebcb398d2e1448b45164714ca9a9c3521538b600131ea82831433cd4d29fa8a2d0002a85595b2b72791420000d031, 0xd00b04c32ea2e279506a186407f47d4896360e4c89a477b118cc1c30014f6a22ab37c002ade1b60736e5cd2a2369e555d6eae49f148cc0a6ea414a5683360030db03ad95b69ea7c520a466011b00186d81cdbc0175e5981a, 0x95d36f2fe6457369731b07653956e7b3e56566531677b3a70c22dd0690d45a92ea41c7f00da16cb12296249264a966da659cf2cb9995c12e470c005a5573992e7a6cc372b9313075659572fe63618ca581cdbc0175e59acc, 0x5274954a568386b804fdd938b77560c88bb840b37808cb39997d2624d87116d9e02e696d971c3000b82ecb3bbbf7756d808b85971ee102012ac576aee5d4b20630cf1b0769669bf0dc714002e0526332e309f13e0026e61b, 0xc0175e598b650556c18cae5c027c85dd938b222eeac113e0000d61b60736f005d795c70e77d6c2378093e6049ab479499c300186e5701a08ec0e6de00baf2cc5b28233752ea455b0629e555d06add3d13e2819b93566f4fb, 0x372116e83485d4d45a920ecb006d0b32558924ada26acb39e59932eb825c822800b4aae7325cf4d898b2ae5fcc6c3194a8eadcb2d666805826183b1715d4c8106a181f4c6cd24413306b5e110b00186e5a01aa9011d81cdb, 0x50f812bb51e5261140061b0340c423b039b7802ebcb316ca0aada9bbd77b4218a3a9152d539be3872d25719b5573d140cde9f6a5547576adca4d3e5259b8a52b409fcbf9915cda5cc6c1d94e55b9ecf9595994c59dece90b, 0x50556c18caebd77b421a9b14752d5399b37c1144fa93af15d94a2959c73794084500186d81d25980a513e18bad8aac4f80003411f0db039b7802ebcb316ca0aad8315366faa454b54f7aef68431472b8e1cb408b3bc8de02, 0x9dcaa29ed694f21140061b60736c21a9b1466f93e56cadc9e48580008f86d81cdbc0175e5981a16ca0aad83195c43a7729b08aa24cd89faf15d94a2959c737940845000a4d454e213e0000d54808f86d81cdbc0175e598b6, 0x9b7802ebcae9662d94155b08aa6a77545550aa53bd7121735549aa698034695537520a52b30450000c70db039b7802ebcb35122d14591c21600023e1b60736f005d79660685b282ab60c6575ebbda11663d5051227e6a90b, 0x9b7802ebdebbdb2cd3bd45086a6d508a3a93550b8aa75172d2832799df5b2b6e023374768e29014600259e04244a4304cb8c14a08cd800c36c0e6dd78aeca5271a819bd3bd4aaab9734fd3ca7cae45c4000470340c70db03, 0xc372b822e476065c53e0a308f5740d4db966aaeb82799692e663a8b1b8a3abb51e5266e4000a308e116ae81a06386e574db9674f4df2ab5375ca7aa799692e663a8b50ea3abb51e5265c40004708b5770dcaec8e06818b03, 0xbbf7756d8085d25708edc2cb8f719466f67ec698c809b8abb5772eacbaafc59a554927a4fac1037c00198b39166721b4ae61622cc002e0c3736e59dc630ad62be5b359b64182b0609816831dbd26c50ac43a25a2490df000, 0xac4a5663831abaaa6b3294a6d36f005d79df80b024e2ae0a069dd48966b80df2cb598d60c30640d9766eeac19117706fe6f5d399982b064d84d8a13ab298b4862bd57a848c53176744c9427db4579964918005c06faecb3b, 0xabaaa6b3294a6d36f005d79df80851d1ec094ba9dd4896648f2fe64573696ea66360eca72aacb599a01862c130c190362ed5dc31867b871aeb487fb1b348671bd12300011c5181a2e386e57045c8ec0d3e1b9ad8a328f52e, 0xa3d4bab129598f5994a53696380b0253ba912cf2fe64573696ea66360eca72adcf596b334030c564b053926c0b61908f2ed5dcba86798970e311690ff636b74c89af3825d800171c372b822e476069f0dcd6c51806818847, 0xa6c48e7c1765c05fccb0e4b8c6146de885635f1945b3b2171582b06b7b98b33d88440860583025a36c2e031535e6d5f29230000681884708b5770dcaec8ec0cb8a7c3735b154cef5033d14dcdbc0175c51a8c9c4a2891cf8, 0xae011c0001ac36c0e6de00baf2ba5984708b91c519714f86e6b628ca5d47891d5452b5dab128908a0030db039b7802eb81a3733bf010a32e32b822e474f95b14651ec080c423d5d552a067a29b9c54ba9dd4851559ab1294, 0x9aa06818b039b74d8238a3a4b479511719dc9f068d3dd1e11c0057652a48d54567ad2a48b8800ad95b947123000a693bd451460030dcaeaf0a52bb4d598c1140d03160736e59d29a60a56aa28496810950071a0d5a554a7c, 0x51138d514eea8aa313bd67a7ba3eb92ad4f35525a28732c0030dcaeaf0a52bb4d598c06818b039b628cbb4de51138d514ee55159e9ee8fae4ab53c90e98e5fc000a352a5c55427c2465d800569a7aa38b8800c372babc294, 0x1b8a648e51d54e10aada9ba975253b97f000116ad61b95d91c0d3039b72ceaa28496810950071acb5a53e17f00006b0dcae96731abb0472fe65a6f4ef52aa3aaa569508a328304700186e575785295da6acc60340c581cdb, 0x528a2271aa2a8d3b9545690852e068a92d1f5bcdc800966a1150042084000bf8470340c70db039b7802ebcb31b8a648e4b8a3aa69412a7a961094dd5b3720030db039b7802ebcb308ea242281a0632bb23d5aa9ea08bfa95, 0x60ac1b31142161a48e480008a06818e1b95cc0f2fe6429eae6d293d0162eaea66365395594684590b2f4033eb8b60c03a3a491610199c30013baa2aa853f3cce0800035378bfe1b60736f005d796611d4483195c6e6bb8b4, 0x5b79f1af01e310d1019800c372d25729408a06818b039b7802ebcb320597f3214f5736949e80b17575331b0765395444328d08b2165b3eb8b60c03a3a4916101980b0007264a9020119657d2f3d20408002e030aca2d9dc5, 0x340c581cdbc0175e5980b066392e31851b7a21ac57c6516cd66acb585642e2b0560c1d42d5bdcc44d8a6d88440860582d180655ce33adcba1b96180b000b82ec9c5bbab2d60c88bb82b56f008cb2c15832fa5e6af0e2035, 0x248275d165d30cb0c198001465d8b8d4d550ab0918880015a547292ade02c0017fc36c0e6de00baf2cc23a8908a06818cae9bc6e401d4d504a0e5c0b65335dce0a9ad1347a798a155935eb280ba9000c001c35c186e5a045, 0xba998d83b29caab334030c5826188f2ed5dc624678c6716f5cdf8b9588690c8be61d6f389091f6080cc0061b9b72cd70033219718c2b585635f1945b359ab0ac85c560ac1826063b7b9889b5accce50ac40b0604b46d85c0, 0x96611d4481a0632b94cd7752802d544ee534a8819d2506600023a99c36c0c0d03108b36f005d7966a24bf80311135f1c4aeaeea52a417155028677123a9aa8b44e3e52338f1ed2ba40a231dcef51d41819e5fcc8ae6d293d, 0x52627d450a396011c0061b95c00d498450340c581cdbc0175e59cb8a693029b282146a504fd77a9aa541980008a06818e1b60736f005d796611d4497f0060ce5c282a9aa545a042a8d5214d00300000cbfe1b60736f005d7, 0x60736f005d706611c445775282da92aa29dcaa068d3dd1e0cc0029a9dd5155429f1a2aa747d2badea494856516c0030db0395d36f005d70340c401847066a4c22cb35333194154d52b4794d5469dc1095455b1a2aa444000, 0xaeea9e634d650410a955519734b8874ee236a6d3d279ae15a0c5a909800cc0004503586d81cdbc0175e574b3006a4c19e47ab54a5410880842d84fd4daa0a54018005429dea28b600151aa42a11100030dcae006a4c0d031, 0x10260239121001596b4a7c2180001981aa9000c18e1b60736f005d795d2ce6aa891735de6ba94a6f4d475aa852246eb2a79204002b4d3d4f23ac002a75173845c80003552001831c36c0e6de00baf2ba59a9313f4de91a94, 0x6968d1aa97100000f0dcae52930e5a2a29c6c0c0d031d134d69bcdbc0175e59921bb82b44e66f0109cb33121000b82ecddd5dabb96b488312318042e9610c6ae0b19650b6d751ab34c234cf5c542e83135a61cb8fa220b3f, 0x96800e57294a6b4dc0d03160736f005d7966486e367a30ba21ac2b1af8ca2d9acd596b1ec85c560ac1adee6226d6b333d884302c18126b4c2b46d85c04749233289d0891c99a971206754eec0b2fe002bd10320600119b62, 0xc0175e5997f3177664a8dabb832f37ae9cccac982b06bbe9c89b159596b304e18623c191943abb8a40ca06585a4cf8628bc42edf9fa40101c270002e0cf4615945b3b8ac1583662b5999d8126b4c28e9244a83160017061b, 0x2ae719d6e5d0dcb0c4e0005c186d81cdbc0175e574b33172546d5dc1979bd74b0560d77c9b159596b30c311e0c8ec1d587309e501c02d21786e4004f59f6a68bf8005c000f0dcae52930e5a2a29c6c0c0d031d134d69bcdb, 0x9dca8a71b030340c744803a6a46ea44dbc0175c5a0429714dc810459669e65a1c3986b813d5444f94fc4e17f511534dc9211c9718c28dbd10d62be328b66b3565ac2b2171582b060ea16adee6226c5650c5884402c168c03, 0xbbab5982b06bbf77056acb582b7b2cafa5e6af0e20355b79f1af01e310d10bf8005c1718c2e886b0ac6be328b66b3565d90b8ac15830750b56f731136b5999cad588160c09d9ad1b617000e09d5c64840061b95c0cebca94, 0xeec09d6a5528e5321e2d2130315ea8980019484c098000b82ecdddb339dece97f010ba4ae11d610ca056e845b6baae2aed5dd222c1dc242e8318d319b3161135a61cb8698a80098824955f8b33987d4b5c1415a001705d9, 0xbaf2cd448b40852e08609c5513ce9e8eb507a3e5a1c3987536a25715c0a8a7ad4551048456c95bb99bd74b0560d77c9b2cc30c2632cafa5e7a404e0005c177337ae9bbeb316586cbb377560b05ae2c18ad32858d716d1658, 0x1382e6635785041094a52a97243a7711b5449e6b727cacf5114827a9822700010206606aa400306386e573039b75e54a535139318214b91d6aa13e11badc9e44e00000786e57033af2a529ad3720406aa4045062c0e6de00, 0x972a104e0000061140d031c36c0e6de00baf2ba59d4806627323d5a50410a9555baa92e6970b9af06594a4ef9ea9e5510b4add5c15483300186d81cdb4f959ea22904f53045a00006606aa4003c36c0e6de00baf2ba59902, 0x95d91c5b0319663ac81556a0caa6b95704f83ac00579af0a2c810000340c70ddebbda0cd81caec8e9dea284308a2daa78039b72cd4a2a2a6b38d445f89de2d28356e5169f2b3d725209ea608eb0017dafa0b40012cf0dcb4, 0x45446d6e8fd1f7738b91875f0ae87e30485e4d07d80034a6022091b0003ac0d031c377aef68336072bb23a77a8a10c228b6a9f36f005d7967569410b4bf0a1e5a279a769f2b7aadab6a6d54cf4ad6a2087000c36c0c0d033, 0x60eca72adcf599a0160b3e564989362ea41a8608da3a8e49257a1c4b46b19a7b48b496880fb4c2360032fe63573753402eab4b9559f307cc8c96da1c45e83ed1fa3d6bc46c002b9653753403201f4c6d83af45db99160c72, 0xcb16103db3e605a15dda0c03c9251d92409f1c883a18870b984c8bc6de484006521322640057a20e41c004b3c36c0e6de00baeb82efacb59816eecddd582b5b2cafa57871027adb33a649de92100197f322b9b4a4f6ea663, 0x3a9048908005c1766ee90ec3736c7580308b5684e279ad95b581e00baf2cd412ada54a400d0310672bb23a77a8b56d4d8b69df4b8cb0b9a449f16b30560d77eee1612b4b2d662c1cde1db332624d84859468458d716c1da2, 0x8b5684e279ad95b581e00baf2cd412ada54a400d0310672bb23a77a8b56d4d8b69df4b8cb0b9a45476ecdddb339dece921010ba49f308651a116ddc5b06f72e1584634c66cc66fcb854176aee5d40249293357e2ccee1cc, 0xa54a400d0310672bb23a77a8b56d4d8b69df4b8cb0b9a45476a7a875c0486e3185d10d6158d7c6516cd66acbb2171582b06b7b98ad6667b10834583025a36c2e00fc13ac557199d34a8140dc4a2420017010ec3736c75803, 0xd00ba90c20d5dabb8735a5cc973d36262caacf994ac1598b2d8393dc36c0e6db2858d716d123a0f71c9ca24909e1941aaf45fc770e612772c1940057a2905200010ec3736c7580308b5684e279ad95b581e00baf2cd412ad, 0x672bb23a77a8b56d4d8b69df4b8cb0b9a454753e54f50e4872fe64290ae6d293dba998d83e55b9eb2d6668067c989360765dabb9750e241a860329c45e8c80f09d93003ed1fa3d6bc3ec00242475038c0000cbf98d5cdd4, 0x431a15ddc382480784cbd15cc2f09080060cb8181030cb090abe2d6b219eb44358b596f506acd596985335880981e238ad142449172baa0384840010ec3736c7580308b5684e279ad95b581e00baf2cd412ada54a400d031, 0x562bb5772ea0124cd0920c590afe389da166909669dc3a81de05bc2462091b0933000b814a647c36c0d3e4db60ac18ad16124398924dd95ad77eeeddccb0b2d662c1cdeb799f076ccda116320c4c49b2c1da28e56103d907, 0x50ea088756d55b56e9752a32c2e6b6290a3a9dea2a9ba4446d700fb2424ccdcb08bb2616d98fb001a216db3f01170b2e1b90004f970662bb202174ddd611a12ccadbb079ddee5c2b096758d319b319bd30e5c4cc540d999e, 0xbae0681880308a0cf238b6a9e3aead09c4f33bd43a8221d5b556d5ba5d4a8cb0b9ad8a428ea77a8aa6e9111b5c03ed1d23b6046e5845d930b6cc7d80096786e573039b7802eb81a06200c22833c8e2daa78ebab42713ccef, 0x4f35b2b6b03c0175e59a8255b4a94801a0620ce576474ef516ada9b16d3be9719617348a8ed4f50e46d700fb64b6d0c2dd901177582b065ad77f2cacb582be979abc3880d56de7c6bc078c43441f600259e1b95cc0e6de00, 0xf641d0c6857770e09204f03c265b7ae61780780030660ba05703025e80c32c2424755f158ad6b219eb44358b5999edea614cc83566acb58562238ad1b617010909d088b698f98a696d501800021d86e6d8eb006116ad09c, 0x5d3775846845b760ee1584cde985331505d44950920c8531c5212404470e21d15d01000340ae0c8f86d81a7c9b6c158315a2c20c331249477766eead6bbf7732c66f596b3160ade67d9983b68458c8313126cb0768a39584, 0x3c27658d98003c3f1822f926b738b92f820c560c43725ba31004000572ca6ea6806403e98db075e999160acc596ae8b90fd2006217db5e0680780061b9b6b800f008372c22ec985b660200011d27da05706624928eeec808, 0xc8e9dea28b6a9f36f005d7966a08188eb21c9e677d6cadaa1d3e2ad9c356e9752a5366594864e1734769164d1f792e8be4801197f321485736949edd4cc6c1d94e55596b33402c167c16c3b2ed5dcba871065388bd1900fa, 0x2e6be403800cbf98d5cdd4d00baad2e55618ca7322c127a711900fa3b2c6cce3c11e25a5ce8650000cc0184503586e573039b72cf23d5a16c27004554af2109422940e341a9bd695180200000308b5684e01a06786d81cae, 0xb811cb328442065c618065001a04c2ade0cb7704a80015b2543280053597f322b9b4b75331b0765395565accd00b058633e0d81902daed5dc31871065651a11635c5b076884ad840ee01f42b8a06a6286bab5636b74478fc, 0xc0175c0d0310660214d4f5a8d51401d37a6aa4e772a81473545cd6921610a5c29f08aa26a6d775113b26ba79ade01f40ae09b8ac432e7ad10d607018bcc56cc5858859ab2e88218604c15832d1b608e924132b5999d35a61, 0x13000259e1b95cc0e6de00bae06818833010a6a7ad46a8a00e9bd355273b9540a39aa2e6b490b0852e14f845513536bba889d935d3cd6f00eb8032dc6bb8ad337d105d2c15835df26cb304c1860ca002be4b3c372b981cdb, 0x6a5146d71ad6a4c23cc0acca4293e04006000198080340c54d54553f3b95461b60628e6e5469ea00c22cdbc0175e574b3a6f4d549cd55122e485d77a9b35eb48425109e65c4ecade01d70095af8196d4098006003295a9, 0xe0215268a0100030d80398934a6db03c0175e59a89aeaa2c8e29a00ea6ef5ded0877ce5a5064f35b6a453d1722854cd5b970ab404000a975295380700186d81cdbc0175e5701a0621141980853428e7aceea8b8095429f, 0x388bd1900fa3c27658d98003c3f1822f9b9c5c97c1062b04d0c43725ba310188005d4cf960acc650b1ae2da24751c924af438cd3da45a403ed3018800ab95755681a00186c01cd29b6c0f005d7966a26baa8b2395ce6229a, 0xb07611703065ad77eee658598b0563685cdecf9815a2ccc8ed24a624d929d06472430b6cc43616ac0d88d35b0660000d65fcc85215cda5ba998d83b29cab73d65accd00b059f2624d81d82daed5dcba87120d4312509e831, 0x1a0ebe6825c0a26baa8ba0c06aafd73066c2174adb7b97098d2c16339bf2e1b333cac576aee5d4024710e6590769668780eef0de10423e2bdc7f0f855edd6c98c421003df180f000d417301fb2610800681d05a0ebe684, 0x5135d66228b2397aef6843be741a5a279ada0200d29b00f57e570315c1a0741683af803ee3358cc56cc58588562b3565ac7604c15832d15d76c0ad5acccf7033289d62a111ad33563e238ea9f0696abdaa13412494a0680f, 0x9a536d81e00baf2cd44d7551647021df39694193cd6dabf719ac662b662c2c42b159ab2d63b0260ac1968aebb6056ad6667b819944eb15088d699ab1f11c754f834b55ed509a0924a503418800c3600e693039b7802ebcb3, 0xada0200d29b08a01eafb065ad77c23ddccb0b2d662c158da1737af36041dad10fc0f6c6f4318863a5d59b2e111e72cfa3c879a229c904a09352422800ca4350238005477ee80a8108a00341d7cd05a0570003c37312f5ded, 0x5b6f72e131a582c6737e5c36667958aea012b20ed2cd0f01dc213c37847c429af71fc3e1dc0310000c740e82d075f342583b08b8001e1b60736f005d796734944d75ae6a2e625ebbda47021df3beb7defc5f9bf541a5a279, 0x6517172fab9653a12c1d84d0ab1960e8060ec807d31b1f85c97c84500186d81cdbc0175e5980800734944d75517312f5ded23810ef9d069689e6b681abeb7defc00f53738d40d5a50557eb9ae0d05a0ebe03108a475842e9, 0x877ceafd064f35b40401a53601c07831cbe5215cdd4cc6c1f402ea08a711901e10929de5d13d3b307c01800a9348153a90a441240065fcc6ae6ea6805d4ca7322c15996972aac6b44114e334f6916900fb4c08a002ea664, 0x17338711a74a8c1d80028952e12832800c021267260409400300e03092002694b301f34d458310018a40780f0018ae5a62c01e0030de1d96600f0fcbdc400200061b60736f004b3bd77b6575d700731269289aeaa2e5a11c, 0x96ca4e7127716d51d3a00f998a105f0005437b855a939c4a16f4debbda2b40009c96c2ac55800bd97a855800bd32b84e000ca42f84c000bd38db1ba85c72254002d4af35e0730920019485588a00186c01cb35178b315cdb, 0xd0762175b0560d99d58af4b60b46e06656b4289aa639c708a1ac2cbb582757181caf8b0b2eac359a5514207401f45c6a1244fe35dd40a53fb1b4700000e8551b70de1ae0002804c9b63500031212a00d42e39c7136e598ad, 0xbbd6a2b9d075f1ac2c2d0562340e62b8da218430260b6c1835ac562bd168e67b802772eac35d6b34920a51703c4002b9d05a2184306b58c1733e81cc4c0b3d55d4d6922558eb000bbd892d4573a0b44308d03989815c6, 0x60571b41d885d6c1583667562bd2d82d1b81995ad0a26a839049095006a171ce38450260044db966d62be2c2314b690fdac1142644ee5d586b8d66e7a17c38075a7fc9345f241360ba7f6368381e32e6638ca0cc509b80ca, 0x562bd1815b05a370332b5a144d5113b58af8c54472af24d6b04eb3558e7344c8e41cc22ebb95f8143e0003125a8ae6e3683d05621758e412425659cdb011800654c61cd5dd44a97094328002ef624b515ce82d10c2340e62, 0xb80c54472afb5827571ac2596b373d27f4319268be4826c7f4c94798da8a41c4271e2500774bea64ef8318f1000c4a714e64ee2d891607200001191d526901c7d8005dec496a2b9b8da0f415885d7a0731688610c1583667, 0x60ac1b33ab15e96c168dc0ccad6851354314b690fb1511cabed609d66ab1c7de01a2380c25285c738e08029347f2d878d531d6380700005df2db1ce38572d6341688611a07312f4d07622e330260b6c175b06ccf5f158ad1, 0xd0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc935ac13acd5639cd5845947717c8103b800601a23451428f1000b5177b12c002555cdc66b1a0ebe2c2d05a2184681cc4c0ac42eb, 0xcc571b44308604c16d8306b58ac57a2d1ccf7004eb356b0b1ce6d7c58597561acd78f3302810e0014da9b908216000a10a8210000330cf6da2a0006621b6258544ab12c003290a81500032909612c00177ad4624ae6e3683, 0x604c16d8306b58ac57a2d1ccf7004ee5d586b2c6a10eccad685135444ec54472af24ccd5639cd96ca4f1e0ad088c7d428982373893b8b6a8e9d307ccac200ac28c096d84a828800c712c31d11b000c4977ab9d07a0ac4681, 0xd07622e3302b60bad83667af8ac568dc062a239579261c82484acb65262b5615ac13b97561acb59b3306a0bd2161467728dad09ed3ed700a200177ad4624ae6e3683d05621758e4124256660bd6b0b36be2c2d0398b44308, 0xc78b08c52da43f975852c35c6b2d66e7a0a237854d58aa65443821a72f0242800c01f22d40038c8e46c874b20a2002f4debbda92126cc4aaf7b9405f00037e2f95f6be8438002ef5a8c487c2b9d05a21843056b1a07312f4, 0x60d6b158af45a399ee009d66abac7c05110e226a9851000bbd892d41f0ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc935ac13acd5639cd1c8264450961242565b293, 0x57375022e6360fa017a2ea38821c002d4624ae6e3683d05621758e41242574430860d6b045681132c173389615b2d949e3c0a336c01ccb50a46c6f4e29989dc5b5474e8144000e4573a0f41588d0398ae3688610c0982db0, 0x15b6b792a25400146536a58aa2a6557ab2a5038151aa2e5db70892540018900f4f69f685121000c4a5c00f4ec9e270d499e551d3ed6dade43a93557ab2a3038151a6865c8e000536aa2ae10e00021d9dddf3722a40065f, 0x39a03c4e62cc552d89527b4fb5b2b1565ae05743c2a96dee62a888c2540018900f1398b3154b644e736b6d6f5515713faa9a2b4347d92a000c481b35401f2e0e6a270a02f48e4e01f744e8a921adb5bc955265509feae11c, 0x5840d9aa18a5b5a234168101e7351385017a4a899d6dadea30844e19d74dd3c20d9e23ee89ce745c8091f47d2540018900f17a9ed3ed6cac5596795702ba1e13c2a36dee62a453b1cc2313bd78aa38d8442a99884cc00312]
private def sub_c_0_2 : List Nat := [0x4fe5a4006521843080031210fa0ebe2e06b0b0a59db360b86e6de00c024d1191d52b132c01b02161a232127ec8356aae228502868d78db1f70a1f01ba2c4000bb96280e560003125c0d6166e83b66c158309155e472e357c, 0x62586e658039b745f1c9694ff8e0fed5c4509ad242178d85a400312c3736f0000396621d7035859a0d9aa09155fa0ed9b0660b5f161688d0403c844e14e93bf00a323aa4d0ac162a2e3090196933af78fe96200186e65cce, 0xcbab0d66e6060cac740e82d0960ec2599cef676cc58ab122c182d87b81995ad0366a86296d0fc5c606d6cb3466abac48aaf62ba233d00f2384ab0dcdb00732c6a16214a5a72122e4049793f641ab88a13fc6a93c7f48e000, 0x50c1c0a8d5172edb844962000c493fd5caa2a1abad73511a2e7d8a32c40018900fc3736c01ccb4f24a93f639a1d8e15427cadc4a80000fc3736d3cccb00756aae2ab4ff43c9500062421d7068358c2a6e357c6b0b0ad9b02, 0xb07612c558758c2a6d9b061f8d6166b05b8d627302b15c606d6caeb01e2f56165d5861419ab3439ac085867aa9955eacaaa0e0546793976dc9e14e089a9151aa8a66484a89434a411200007e2cc5545f1ce382c5532abd59, 0x1536cd830fc6b0b3582dc6b1398158ae3036b657580f2542f56165d586140585c0ccad681b35444ecd59a1cd122abd8167a2c48b92f0894fd56aae27f557456878fb4fb4344480062421f41d7cd04b82cce77b3b66340e84, 0x5515cab8a7d2ee00341db360cc157035859b572a8a88ae6a529698b2114dcbb80001e2f428169552a3696cec2105c40000fa1f4353e96900003e82d064fa5880031210fa0ebe6825c16673bd9db31a0742583b0962ac3ac6, 0xd03a0b42583b096673bd9db3162ac48b060b61ee06656b40d9aa0fc5c606d6cb3466abac48aaf01e470951cd44e226f4d131397ac7ddeda24588bbdee9ef3e13c08900003c5eae06b0b3428683b66c19829712eea0554d5a, 0x2ba1e1cc36f1cc232bc285abf5813d980000c48078bda24589549772d35354415d0f1599b7a7b1cd5a0be0002c544940aa92d25dc00557ab21c0a88de6dc4700031210eb8341ac61535f1ac2c2cbab0d66e60b66c1ae32b1, 0x30a00189515a2f92721648c821f1140fb3000008e0d721156e9527f2807751f5153aa4d11940b2f8001890366a803ce6a270a02f48e0d7ab7540998fba274553f93300003c5e97c4ff45cb4aa930153555933ada4cc00312, 0xb81995ad0366a83f17181b5b2cd19aaeb122abd8ab0201e22499e1b96600c040d42f8600c2d5baa21d0aa2869a55d4b087b74c2240000396786f0ee1f01136f41d7c5c09fea6557ab32d9431af0e9886bbbbf3253594c876, 0x1e4226a6a8716000043ae0d075f341599cef67740e84b0761007ac6b3162ac38a9b66c15830892504930dcdb11200043ae0d06b1854d7c6b0b0b2eac359b982d9b06b8cac740e82d0960ec2599cef676cc58ab122c182d87, 0x24c145615ac13b97561acd5961118f8b05062246005a264dc2138280a200014828a680a0002d45deae5ac683af8b0b41688611a0731302b8d62175b0560d99d58af4b60b46e06656b4289aa18a62a23957dac13afbdec0f3, 0x376594289ca243214985127240ca042da687f4c913f7bf11c5e851000bbd892d457371b41e82b10bac7209250a27149e43190a2abbe81cc5a218430560d99d58af46056c168dc0ccad685135446632913b58af8c54472af, 0x55e49ad609d66ab1ce69dd47c502040ee000bbd892d41943b95cdc6d07a0ac42eb1c824b00681133a2184306b5822b3130260b6c158af45a399ee009d66ad61639cdaf8c54472af24d995ad0a26a889c7c0e01e2b2d66ae3, 0xd0562175e81cc5a218430560d99d58af46056c168dc0ccad6851354b582759ab5858e3aea89543d4932048f2000bbd6a31257371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e, 0x5a8bbd890e4573a044ce82d10c21835ac11571b41d885d624b3130260b6c158af45a399ee009d66ad61638ca39b5f18a88e55e49b32b5a144d51138f81c025428d161dd3a549a981392d93fd531e4144002ef5a8ae6e3683, 0x44ed62be31511cabc935ac13acd5639cd1c824845099c00380788511e6a4cbe28530144b01604c0c2193b0889eea86f754ad14144005e9bd77b4c0000625452584e2c049df02086c0c5f0000f11394c542e04a2980879800, 0x55e49ad609d66ab1ce6a764ef3dea55ee53754c79196000c484a8ad9953dd3b5451e66140009515b51e7ba9c4f1330798005deb51890ca1f0ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad6851354, 0x55e49ad609d66ab1ce688a132b0b2eac3596b34d9a9d2ef52ea50c00b44c83714d6e234c69800aa63c8d98005deb518918057371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e, 0x55e49ad609d66ab1ce688a1332de5f996a383ccd98d3502a7550ce39e93b9468d3000bbd892d41c95dc28ab9b8da0f415885d62484acb21943e340e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e, 0xb582759aac739a6cd54ceea0a58950a9b4f6a1e92d6251e65800312ad15993d977000bbd6a3120a2ae6e3683d05621758e41242565909c1943e340e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e, 0xca43486900057371b41e82b10bac72092194144c28959643e34430860d6b04568113234ccb0d3000bbd6a3122ef5dd5cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926, 0xd02265ac57c58598981305cceac57a5b05a370332b5a144d50c52cb13ab8c0e65d586c55669851a6a2a6fd134eca98444f79e35286927b5366aa825531d6fb9569540e8a02b84b751a3b4dd3b60c634c00535a6ea60dd000, 0xccab0b2eb0a38ed6851354596b357181b5861118f866024029fc3953760800003260602a6da270181423c00a0000c8260200151e0050005a8bbd892b9b8da0f415885d639049285138320288959643287c688610c1ad608a, 0x39a3904909558597561acd5961118fa85138320698fb2e937e89a7618c175c40280414869b2a154d3b8bba8d0400016a2ef573a0b44308d039897a683b1171981305b60bad83667af8ac568dc062a239ac388b582759aac7, 0x596b357181b585975852c3088c7d3c0d801ee3c2d13205019809371014209ca80a000bbd892d41943e15cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926b582759aac7, 0xa2945a7499d0153dc4c6117d5848d28eda6f481e98633540c9c7c5714e0280057a2220c8002ef624b515ce82d10c2182b58d039897a683b11719815b05d6c1b33d7c562b46e031511cabc935ac13acd5639cdccad6851354, 0x4000177b125a8ae6e3683d05621758e412425428e0fd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a832913b58af8c54472af24d6b04eb3558e7356118acbab2d668209613885b2a14ef4666fd471903eca506b, 0x50a27150cee51b5a0bba7b514a9a7804c000bbd6a312a694d95cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926b582759aac739b2c2714e94ee3ee7827b4f95c6b7a8f, 0xd0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc935ac13acd5639cd1c82484a88a13202877536a680814289c96413290a761a69ee780fb514614cb00a0015a147a8dada34c00312, 0x50b8e71c051c1f8404c4b61943e34430860d6b045681132d62be2c2cc4c0982e67562bd2d82d1b81995ad0a26a86298aa764ee2228d4e0a94348d529b7d8444ced171a4002a98eb508444002ef5a8c48288ca1f0ae6e3683, 0x536444002ef5a8ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad68513546b15f18a88e55f6b04eb3558f3c07dd169c09fea98eb55aa829f185000b5177b1257371b41e82b10bac7209212a0294989c, 0xb59a0731302cf4446b428fad95bd0e24e4dd1d4888005deb518909c57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce69854ed46a700fb2424453bd4a, 0x5a370332b5a144d5113b58af8c54472af24d6b04eb3558e73565acd9e7431508b64ee3eea3d1a376528358d80b44c9b89bf000c493b5139f98b13c19637600314e2b32c001891114f69f2b456f51e444002b9d05a2184306, 0x96c27142e39c7044513b1511cabc935ac13acd5639cd596b8c0e65d586b34dfa7c9e03ee8b0044fe3acd99540e86e89f86376c010002ef624b504a89c50b8e71c2b9b8da0f415885d7a0731688610c1583667562bd1815b0, 0xcceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce688a1323480227b30a010002d45dec495cdc66b1a0ebe2c2d05a2184681cc4c0ac42eb60ac1b33ab15e96c168dc0ccad6851354314b690f895, 0x5d6c1583667562bd2d82d1b81995ad0a26a86296d5accf49393721b8ea3480031212a27142e39c70a853bd1913000177ad4624ae6e3683d05621758e412425428e0f014a4c4e610130a165e4b61943e340e62d10c2182b06, 0x585a0b44308d03989815885d6c1583667562bd2d82d1b81995ad0a26a86296d5ac1c82644509243e25465051014a4c4e4bc50b8e71c0041dd4cc4c4f34f834891804000b5177ab9b8cd6341d7c585a0b44308d0398981588, 0x5a8c495cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926b582759aac739a22cafc0a0a2001892d496736c044d2c0039abaa97512128050005a8bbd892b9b8cd6341d7c, 0xb582759aac739a22d6165d586b2d66d604f75b2b70754fa38807cd3180a1e8a0fb0bae344a800bd38db1ce371160016a004573a0731682d10c2182b06ccf71958e83b10bd1815b05a370332b5a5d63984d5750a2144002ef, 0x60d99ebe2b15a37018a88e55e499615ac13b97561acb59a3505eb6d1340016a0e652b5d04c8005dec496a0040a35d15cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926, 0xa2780543e009a23900062b95f8b4650005deb507700457371b41e82b10bad68e88610c19ac2cb59a27299d31c724fc318cf1323031b6371800004d4d318000177b125a8ae741688610c15ac681cc4bd341d88b8cc0ad82eb, 0x22200177ad462401028d7457371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce688b180a32b027badca493ee2e01f34c652871c94487d8f80017a581d11, 0x5b59e89f863132e584d575106961e4041032348418005dec496a2b9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a239579265856b04ee5d586b2d668d417a9f6b82a9ab95746b98500134e5f295, 0x4f84446a0bd30a20e99a98aea1e1e408cad0aa6ae55d1ae20c002d4624bbd5cb5859ba0ebe2c2d0562340e62b8da218430260b6c1835ac562bd168e67b802772eac359635175b1511cabc9333558e734026656b4289aa18a, 0x13b97561acb59a3505e9852175a146899000c4977ad400822e622b96b1a0b44308d039897a683b1171981305b60bad83667af8ac568dc062a23957ac2b582772eac366ab1d65acd39a49828d741f0255462a81394cb1ce38, 0x6a889dac57c62a23957926b582759aac739b31041aa89613881027c4ee3b8604df1f74528b28813203e69a8710600177b125a8ae741688610c15ac681cc4bd341d88b8cc0ad82eb60d99ebe2b15a37018a88e55e499615ac, 0x55e4987d851ae8b3565878988b0b2eac31a82f5e40b81193f2a9aa31ae28eae8c00014528628701f4393e899000bbd6a312008ae6e3683d056217588b014146ba095d0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a2, 0x58e736620991f63931ce384ef3c13dd6fae2aa46000f50f8427ce0fd169ea648c0000bbd6a3124eeae741b5858fa0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004eb355d6010051cdccad685135444f5f18a88e, 0x1a537c7dd0c4f66153ea9aae146554a8d31642c418001dca60100d2000bbd6a3129e60115cdc6d07a0ac42eb11602828d7412ba0731688610c1583667562bd1815b05a370332b5a144d5113b58af8c54472af24d6b04eb35, 0x4f262c00514a2ca207c0005dec496a2b9b8da0f415885d60104580a12ba0731688610c1583667562bd1815b05a370332b5a144d5113b58af8c54472af24d6b04eb3558e736622c2cbab0d65acd1073cc605759a6a986a0bd, 0xb8da218430260b6c1835ac562bd168e67b802759a9cd5d7995ad0a26a889ebe31511cabc93574af03e07dae344222d6118a5b4b2d6681bcbab0c2231f9a63505ebc805c2e289d172438e544567c718412721b4f983e43507, 0x6056c168dc0ccad68513546b15f18a88e55eb0ad609dcbab0d9aac7596b3445cc4014734932270a2256ba083af02307c0fb3163903c0c0c72f21546380a154b4580f5083725c883000bbd6a312573a0dac2c7d0562340e62, 0x5e8c0ad82d1b81995ad0a26a889c4908c106d62be2c2314b6ad609dcbac2961acb59b9e83c0e47908091725e4fc032354c807030000312bd38670d095000b5177b12008ae6e3683d0562175e81cc5a218430560d99d58af4, 0x5deb5041804573a0ebe358585a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5d586bad65acd988302698d417a2e289a7eaa95486b98b000b51892ef0093115cdc6d07a0ac42ebd0398b4430860ac1b33ab1, 0x1188846018b9a63505ebc805d028dfa7e49085e895d7a2721144055258a03004b752c17c9d3ac18000177ad4573a0ebe358585a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5d586bad66d54aa435cdf800, 0x4d69210bc743160016a2ef6240115cdc6d07a0ac42eb12a02828d74d0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926b582759aac739b31041ac2314b6965acd5c606c0e65d5861118f892, 0x573a0ebe358585a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5d586bad668d7501568e08005a8bbd5cdc66b1a0ebe2c2d05a2184681cc4c0ac42eb60ac1b33ab15e96c168dc0ccad6851354314b6ad667a, 0x6056c168dc0ccad685135444ed62be31511cabc935ac13acd5639cd988b2d66ae3036b0b2eac3b2d9e872511baf44ebacd3c00168992581a82f5cab6c0fd029e410a1ee104c59c1aba862281af96e17c9d3a238200177ad4, 0xd0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc935ac13acd5639cd2ee6cd54d60abe9ecd9800624b51778c0008ae6e3683d0562175895014146ba681cc5a218430560d99d58af4, 0x6b4289aa22785ab356587878064b07e1050e03e8a8bd4fe70c758eb000bbd6a2b9d075f1ac2c2d0562340e62b8da218430260b6c1835ac562bd168e67b802772eac35d6b2d668d7ab45443836e38600177ad4624ae6e3683, 0x55e49aba15d814256622c2cbac2961acdcf46ccb68eb0a003007c6d50e0e3084bac1ea630004a38c001892ef5a8ae740e82d10c2182b06ccf6b04acc412d98ae3683b10b44aeb585e8c0ad82ebaf8ac6e031511cabc93665, 0x5e8c0ad82d1b81995ad0a26a889dac57c62a23957926b582759aac739a5760508c38c2b0e30005a8bbd892b9d07a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004eb356b0b1ce6aebccad685135444f5f18a88e, 0x1a95d428d74ccad685135444ec54472af24ccd5639cd5c606ecb6010b44cb003956d81fa053c81ef140d7cb70be4e9d11c9000bbd892d4008256620833829f8602b9b8da0f415885d602828d74d0398b4430860ac1b33ab1, 0x55e49aaea7fa2a2e0e4e10c1f800250491dd38272a762453e7039c9000b51892ef3820104acc41069faaea7fa2aae6e3683d056217580a9a62f5ac2cdaf8b0b40e62d10c2181305b60c1ad62b15e8b4733dc013b97561acb, 0x24cb0ad609dcbab0d65acd9a63505e9c91af56aae1510e036db71c9000bbd6a31257371b41e82b10bac0209501534c5eb5859b5f161681cc5a218430260b6c1835ac562bd168e67b802772eac3596352620833829f98a88e, 0x60d99ebe2b15a37018a88e55e028932c2b582772eac3596b34e34d33923505ea18abb5706f1c338c00177b125a80104acc41067053f2b9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a2395780a, 0x9472c002ef572d6165e88b8da0f415885a2c2183305cceac740e626056c2d62f4b802757181caf8b0b2eac359b576ae1540e8ee4e48005dec496a00412b310419c14fcae741688610c15ac681cc4bd341d88b8cc0ad82eb, 0x57371b41e82b10bac05051ae9a2168b0860cc1733ab1d03989815b0b58bd2e009d5c671910b58af8b0b32b5a144d50c52da180064851c94ff4573d25e45c80913e5d614b0d6685001934e350ac50e0e0d9e1097583d4c600, 0xd07a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004eb356b0b1d7580412a028e6e656b4289aa227af8c54472af24c146ba2e338c42a0522198820ce0a7e5842b0d98eb2da3ac002ef5a8c48e080412b31041a7e, 0xd10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce6ac2314b6971acb59a719108192150b6051c94ff454e58ebaeb34cb68bd78064b07e100b44c9cab6c0fc064002ef624b50e5ab9, 0x119051d31ea0a003099c6a50e0e3084bac1e8e70047609483077532222064003124feaa68a9779e8a1d5229b9f35193b0eb000c4ab055f4f61f8003125a8bbc0209598820ce0a7e180ae6e3683d056217580a0a35d340e62, 0x585a0b44308d03989815885d6c1583667562bd2d82d1b81995ad0a26a86296d31511cabed609dcbac2961acd5961118fb3558f9e84acc4014734932270a35d0601c14048b92f27e032960175752ba1f875d5dab8724aa074, 0x314b6b2eb0a586b373d05001803d43d124049793f46a0712e91cc7641844698d321dc704002b9d05a2184306b8da0ec42d1008146ba5752ba1f8bb8c055230000019106726a8a8318000177ad462420c022b9b8cd6341d7c, 0x180231e405001870407a87a248092f27e8d53201c0c0000b51892ef008ae6e3683d056217580a0a35d1ac2c7d0398b44308604c16d8306b58ac57a2d1ccf7004eb35033995ad0a26a889ebe31511cabc931cd1f620d19ac2, 0x8d53201c0c0000b51892ef008ae6e3683d056217580a0a35d340e62d10c2181305b60c1ad62b15e8b4733dc013ad6166acb088c7c172c766a06732b5a144d5113d7c62a2395792639a3ec41a335846296d65d614b0f3d575, 0xb10bac05051ae8d6163e81cc5a218430260b6c1835ac562bd168e67b802759a819ccad685135444f5f18a88e55e498e68fb1068cd6118a5b5975852c359ab2c2231fcf40b860258124231e405001803e69a87a248092f27e, 0x1a82f4b23c837e9f924217a2516e422880aae8ddeb6c3241f42fcb72a21c1b7019000bbd5cb58597a22e3683d0562168b0860cc1733ab1d03989815b0b58bd2e009d5c60714b13a0beeb02f8005a8c497780457371b41e82, 0x5de300022b9b8da0f415885d602828d746b0b1f40e62d10c2181305b60c1ad62b15e8b4733dc013acd40ce656b4289aa227af8c54472af24c7347d883466b08c52da596b357181b03997561a8a12423110c0a2ba4b669c07, 0xe8dd00500015c0126200a00800177b125a80115cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a8d62be31511cabed609d66ab1c051cd24c89c28d74180066ba8ac2ba6ce0508c014001892d4, 0x5322e43b4e1c429d299d48a8c7751f29a0147551945e01400177b125a82ba6de000060115ce83af8d6161682b11a07315c6d10c2181305b60c1ad62b15e8b4733dc013b97561aeb59b8068acef4fe4aaae8de01402800154, 0x5e8b4733dc013b97561aeb59b572ae8d703200177ad46242b95cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a96b04eb35126d6163acb59b2cf0ecdb0060226961fc000c432d73aea1e0aea8b, 0x39a2babe31511cabd6165d586b347d8b8c021268aa7f0329f83ee390a248b1c2779bd3f13a07d000c493f6390a38e13b8a3c0e1f4005009f69d0288005deb515ce83af8d6161682b11a07315c6d10c2181305b60c1ad62b1, 0xb8da0f415885d62f4575144fc0653fe49c9020d3a275a933fd3b083000c4a7d2764f1516a4a9b10600177ad4624ae6e3683d05621758bdc01a0731688610c1583667562bd1815b05a370332b5a144d5113dac13acd5ac2c7, 0x18000177ad415cae741d7c6b0b0b41588d0398ae3688610c0982db060d6b158af45a399ee009dcbab0d75acd9e338077108a662b0600006069ef170ca4fa9d2b757051b9329208c4ea2b000648963928460005a8c483eab9, 0xc09470d98005deae6e3683d0562168e88610c19ac2cb59b5254d8194fca6a8b5001841689936c2540016a312c0020f00e020faae6e3683d05621758bd15c9d060276c0f526a39224eaa6f0364897794077649c9593e9964d, 0xb81995ad0a26a889ed609d66ad61639cdaf8c54472af596b370085a264a1dcad73ae8740afa5781420c00312c002b83e883c03808601b34ed3c6a35484f69f54d56e30a1f4002d457371b41e82b10bac5ed452549e2700ee, 0xbbd6a31257371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa227b582759ab5858e734b09f64af028600005deb51890ae9a603d5cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1, 0x1066143c15d366a8ce09c61f612877532c5d8bf18631c64a12941510e0e98e580062539477531c5d8bf18547c629db196339e29ed4956ec68718004d3222a57171c1001378d99b300134c078dc2238b8d9800ae75d060185, 0x57371b41e82b10b474430860cd6165acd30a1e0aeb6f39e00177ad46258015cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889ed609d66ad61639cd15d5f18a88e55eb2d6687dc5603e69e2d, 0x788db0b208277ae8cc9164000b51892ef573a0dac2c7d0562340e62b8da218430260b6c1835ac562bd168e67b802759a9cd5d7995ad0a26a889ebe31511cabc7dd120082b966acb088c7db782e0ab029e21d03ac00177804, 0xccad685135444f5f18a88e55f75c7dd121062f4e7d7515cb356584463e7589696404615603bc83a04b4003125df802eb8ae572d6165e88b8da0f415885a2c2183305cceac740e626056c2d62f4b802757181caf8c55612c7, 0xb60b46e06656b4289aa227b582759ab5858e736be31511cabf001cbbae3ee8908317a73eba92dae87d92b95f81420c003125a8bbd5cdc6d07a0ac42ebc00d6163e81cc5a218430260b6c1835ac562bd168e67b802759a9cd, 0x586bad669803ad44c5c1cb4ed3da780434f77ce829d6000c48c04f79e210d3ddf3a0872c002d457371b41e82b10bace7a8717a03cb2000c1f2cb0812d000bbd892d457371b41e82b10baf40e62d10c2182b06cceac57a302, 0x5a3a218430660b99d58e81cc4c0ad85ac5e97004eae36b0b2c0bacd088c7c1767a4fea200cd783161040b8005deb51891cfaea2b841cd1573a0ebe358585a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5d, 0xbbd892d4573a0ebe358585a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5d586bad669d74ed3c67027b4fa3b884570add4ce9aa8d3ae001894f04f73c53c12a3ae0009554725400177ab9b8da0f41588, 0x66ad61639cd0095f18a88e55eb356584463e73db7d759a60ba051f63ad8400b9d81f74593f28a37e05c002ef5a8ae741d7c6b0b0b41588d0398ae3688610c0982db060d6b158af45a399ee009dcbab0d75acd3af4545c1d8, 0x6b0b0b41588d0398ae3688610c0982db060d6b158af45a399ee009dcbab0d75acd4fea22aad531ae73c002ef5a8c48570839a383d5cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889ed609d, 0x63f5f1612c7790de4e83952b008cac0005dec496a2b9b8da0f415885d62f740e62d10c2182b06cceac57a302b60b46e06656b4289aa227b582759ab5858e736be31511cabce79d81f74593f28a37e73c002ef5a8ae741d7c, 0x5b4b2d6681bcbab0c2231f1f656017055788db0415165146febc24842e17e424b71aea00b896205c0016a2ef624010572b9b8da0f415885d7a0731688610c1583667562bd1815b05a370332b5a144d52d609d6b0b3565844, 0x4ed3da780434f77ce82817000c4977ad415c20e6892d2c95d669ab9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a239578bd02e57ce789c258b087bdac13ab8c856656b4289aa22766ab1ce698a, 0xaa000078ae9a6a1f15d12c5a704d99c65460b8002ef5a8c48572b96b1a0b44308d039897a683b1171981305b60bad83667af8ac568dc062a23957ac2b582772eac359a20e6892d2c95d6698bd02e57ce798005d44c5c1cb, 0x60562175b0560d99d58af4b60b46e06656b4289aa18a5b4c54472afb582772eb0a586cd563acdcf4735138170a00331580f9a66154392dc000b87ddd70958b4771c1a694c90623a4c31ac1c638c721550147602e00117639, 0x562b46e031511cabc930ae5856b04ee5d586b2d668d40fa05c00312572d6341688611a07312f4d07622e330260b6c175b06ccf5f158ad1b80c54472af0144980b80a000b5177b1215cae6e3358d075f161682d10c2340e62, 0xc720831c29347f4c81183801b1b4068000c64fdd142704a08c1251404600145a951b94ca9a2930aa4094a2a49c617c0029350d5e02a80097d8b8170005dec495ce82d10c2182b58d039897a683b11719815b05d6c1b33d7c, 0xd06d6163e82b11a07315c6d10c2181305b60c1ad62b15e8b4733dc013acd575e656b4289aa22739b5f18a88e55e4987d80a15cb08c52dacbab0d66acb088c7f3d600bae12877017c5603f169365160b82fd764e29510fa85, 0xbbd5cdc6d07a0ac42d1d10c2183358596b349f86374417c002ef5a8c495cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c5856b04ee5d614b0f3d00c0711b4118005a8bbd892b9, 0x3162086a0bd170034003125deb515cdc66b1a0ebe2c2d05a2184681cc4c0ac42eb60ac1b33ab15e96c168dc0ccad6851354314b690fa54b599e938b1511cabc930ae13b97561acd97333c1185f978a4e9a0ee19e199c4082, 0x1a001892ef5a82b80692d573a0dac2c7d0562340e62b8da218430260b6c1835ac562bd168e67b802759aaebccad685135444e736be31511cabc930fb014b08c52dacbab0d65acdcf43189b05d516a1e62d765009c52a21f, 0x573a0dac2c7d0562340e62b8da218430260b6c1835ac562bd168e67b802759aaebccad685135444e736be31511cabc930fb014010572c2314b6b2eac3596b373d00d01f44e8a8d417aa193f8194d69210b821af05843db6f, 0x573a0dac2c7d0562340e62b8da218430260b6c1835ac562bd168e67b802759aaebccad685135444e736be31511cabc930fb0142b96118a5b597561acb59b9e86a0bd17144e8aa864ff5e40ca714a887cc5882000c4977ad4, 0xb8da0f415885d7a0731688610c1583667562bd1815b05a370332b5a144d5113b58af8c54472af24d6b04eb3558e7340500415cb08c52da1279e938a5443e62e2e55aab8745400db4306bc96be51c05bc41800624bbd6a00d, 0xb8da0ec42ebd039898430560d99d58af46056c168dc0ccad685135444f6b04eb356b0b1ce68041275f18ad52ab5570e89511b6860d7c5c7b4f952b8f6218381550f6000c4ab25624f8380002ef5a8c484100f01b31d422b9, 0x2b55beb6aa82b000177ab9d075f1ac2c2d0562340e62b8da218430260b6c1835ac562bd168e67b802772eac3596b343a877adf5b55412c000c4ab4aa84f95b8850005deb51892b9d11a080508201e20c8122001b35e63a84, 0x5e97004eae3038e8c3a8750001d5b90b70ea00177b12572d6165e88b8da0f415885a2c2183305cceac740e626056c2d62f4b802757181caf8b0b2eac359aece858750ee9f2b7875000ae6e3683d0562168e88610c1982957, 0x13b9756188201e1749b2eb18c03663ac766b995ad0a26a889ce6b1511cabc930fb0142e1ca88320535c7b10a2585603aa86a2375d40288c013143a8005deae5ac2cbd1171b41e82b10b458430660b99d58e81cc4c0ad85ac, 0xb8cd6341d7c585a0b44308d03989815885d6c1583667562bd2d82d1b81995ad0a26a86296d5accf49ad242178d80841c4d710600177ad4624ae5ac2cdd075f161682b11a07315c6d10c2181305b60c1ad62b15e8b4733dc0, 0xcc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc935ac13acd5639cd014b2d66ae3036b0b2eb0a5863ec0688201f31c9b2840ea03041d5a1eca00a8c07a228a515c7b854424068005a8bbc052b9, 0x94124774e09ca9d8914f9c0e208002d45deae6e3358d075f161682d10c2340e6260562175b0560d99d58af4b60b46e06656b4289aa18a5b56b33d512a288092f22e50b1aa6b8380ea00177ad4624ae6e3683d0562175e81]
private def sub_c_0_3 : List Nat := [0x4711de149041ec0016a3125deae741688610c1ae32b1d0762340e625e8c0982db05a399ee06656b15f1615ac13b975852c3018b34282eb6b4289aa22762a23957926596b8c0dc7b8544245b8006242b896882c0020800312, 0x2080016a2ef624ae741d7c6b0b0b41588d0398ae3688610c0982db060d6b158af45a399ee009dcbab0d6685098e03f32b0a018badad0a26a889d8a88e55e4999aac739ab2c2231f5c620b00a80c0156a62cb72a9024e00b7, 0x610c0982db060d6b158af45a399ee009dcbab0d6685098e03f32b0a018badad0a26a889d8a88e55e498022cb5c606c2231fb2ca02ad1541bc2dd2a5797b553d1010436aa2224c283252dd1c13a8522dc0023246745a8a288, 0x4a887e3d8f6000b51892ef57371b41e82b10b46be358585a0731688610c0982db060d6b158af4ccf7004ee5d586b342800f5d7995ad0a26a889d8500c0ea4c87b0b716e001892ef5a8ae741d7c6b0b0b41588d0398ae3688, 0x11cabc93004596b8c0d84463f65abccd7a9ef69101b551045c11c4985064a5ba3827509c820005a8bbd5cdc66b1a0ebe2c2d05a2184681cc4c0ac42eb60ac1b33ab15e96c168dc0ccad6851354314b6965acdb582757181b, 0x98e1d5400b7ab425caa0f6af335ea7bda2088808ba2c0461d4002d4624bbd5ce82d10c2183683af8d6161588d0398ae330260b6c2d62b15e8b4733dc013b97561acd0a131c07a80ab45509966561403175b5a144d5113b15, 0x5015e6a7d5a4406d5441541bd1ee24ba37b48b0c94b74704ea13897000bbd6a31257371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa227008d62be2c2b582772eb0a586b356584463e1400600f, 0x144d50c52da12e2f40c8db43070dfb55443e25c002ef624b515cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926008b2d66dac13ab8c0d81c088c7ecb00f98e3d82d132, 0xd0398ae3688610c0982db060d6b158af45a399ee009dcbab0d66acb088c7f32b5a0560b2ad02b000bbd892d40140343aab9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a23957926008b0b32b5a, 0x62a23957926b582759aac739ab08b68f78142dc002ef5a80655ce83af8d6161682b11a07315c6d10c2181305b60c1ad62b15e8b4733dc013b97561aeb59b56940d1650a27149d2ea58420160005deae741d7c6b0b0b41588, 0x4fe2714990ba5d4a46606327e2681580057371b41e82b10b474430860cac68b2850b0a284e5155264ca975290be3d8002ef5a8c495cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c, 0x140343aab9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a239579260082b9616656b4289aa18a5b4b2d66dac13ab8c0de5d5876585e8191b6860e1d544a887e4202b7060b12655016f140d78f6, 0x1bc4c96585a72a25dad0a26a889c020ae314b68e3ae303624f3d2714a887e2e4042da7d8e83e5c025af004b732f2f8dd2935283306982c3f406923c8616e0015ce82d10c21835acb8d9ea154742729adec02c000bbd892d4, 0xa9ea21d19fd96e65d4b5359d43b8158005a8bbd892b9d07a0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004eb356b0b1c1580f98ea02ad1cd2a8baebe31511cabc9300a01a1d566ac2cbab0c3a3973d5995851c0, 0xc907f4c947b89260cc110c1c153d5502b000bbd8900a01a1d55ce82d10c2182b58d039897a683b11719815b05d6c1b33d7c562b46e031511cabc932cbb582757181c58597561acd12e0ac07cc70b44c94055a2a81d05bd79, 0x50d4584b800a254513f075000bbd6a31201aae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444e02857358596b36d609d5c606c2231faf8c56cb2c20564b68951402ea1663d799ae88143649, 0xbbd892d4528ae741688610c15ac681cc4bd341d88b8cc0ad82eb60d99ebe2b15a37018a88e55e498572c2b582772eac3596b346a0bd1ec420775351ec001890b79c09d93c5471ec00189294bdca8b44d224f02dc0027e, 0x59b9e815a6b49085c10d790ea25c4e1805283d80785a2643de9bd36284199d100c1060ac002d45deae6e3358d075f161682d10c2340e6260562175b0560d99d58af4b60b46e06656b4289aa18a5b56b33d20c474986390f7, 0x55e498020ae5856b04ee5d586b2d668782baa1c078d417adbc418005deb518900d57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e498052c2314b6ad609dcbac2961acb, 0x44ed62be31511cabc930ae5846296d5ac13b975852c3596b373d29928433c3309a01e168992877455d8060384e29510fc6d1ec00177b125a8ae741688610c15ac681cc4bd341d88b8cc0ad82eb60d99ebe2b15a37018a88e, 0x14ae741d7c6b0b0b41588d0398ae3688610c0982db060d6b158af45a399ee009dcbab0d66d76a9e5843daa750272744d4720800177b125a8ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad6851354, 0x14b0b32b5a144d50c52dab58b2d66e7ac8e3da701044e29510fa9304790e9b4e9a694b14a0cc27e18cd28966daf60580b528a301eb04c1600018900d9c09d815d1210627005104aed3a953a94a8f526ab29b20800177b12, 0x5e96c168dc0ccad6851354314b6ad609dcbab0d66e7a4d69210b8211ef4d94c94219e19abb09a50e03c5a8005a8bbd8900da2427015ab9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a23957926, 0xcf42c135a4842e2d4108f7528332bb1615333829a27654e4fea3d495343554dbd62130a61ca37160002bd143212003290d51aa00177ad401b4484e02b0142b95cdc66b1a0ebe2c2d05a2184681cc4c0ac42eb60ac1b33ab1, 0x9e2a693dce2a955994da8daa3411418b5000c493b2a7a4751d4d0b5000bbd6a31205603689083138ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc9300a5846296d5ac, 0xa6aa52ab2abad75993e0d5000b5177b121600ac06d121062715ce82d10c2182b58d039897a683b11719815b05d6c1b33d7c562b46e031511cabc9300a585995ad0a26a86296d5accf49ad242170423debb537180a505acf7, 0xaf8c54472af24cb0ad609dcbab0d9aac7596b34aa02c4984cd40287a9a0b0003121380285ae471600ac06d12106ae741688610c15ac681cc4bd341d88b8cc0ad82eb60d99ebe2b15a37018a88e55e49abb54f208300770e0, 0x1602d7238d54e29510fa930474de97294198258e18bd01e1689928072b56a629540e9801ec3971e24e4e040a058740160005dec496a2b9b8da0f415885d7a0731688610c1583667562bd1815b05a370332b5a144d5113b58, 0xa294581027f1ec067170bd194258002ef5a8c481580d57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce680a5846296d65d614b0d65acdcf427289083, 0x1b69fceb9c3a2d4b919a024bc8311d2618dc064002ef624b50056470580ac06ab9d05a21843056b1a07312f4d07622e3302b60bad83667af8ac568dc062a2395792615cb0b32b5a144d50c52dab599e938a5443ea1549823, 0x1ed5da7027654f51ea4e89537558580005dec496a02c01aae741688610c15ac681cc4bd341d88b8cc0ad82eb60d99ebe2b15a37018a88e55e498572c2ccad6851354314b6ad609dcbab0d65acdcf58b8650d417a1f40c92d, 0x78030fec27811921d28ea2d1925f08c2078002bd1131aa0016a2ef573719ac683af8b0b41688611a0731302b10bad82b06cceac57a5b05a370332b5a144d50c52dab599e90623a4c31b85a8006240644b00ac8e0ac06883, 0x58e7356165d6140f106903a6d020de83c000bbd6a31257371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce68ae596b8c0e2c2cbac2961acd8dd1d86a8a6, 0x43058460299814f6a961c22a50100b8001d54da71cb15329d6bb0dc1e20013f27fa603a8002ef5a8c485aab9b8da0f415885d7a0731688610c1583667562bd1815b05a370332b5a144d5113b58af8c54472af24d6b04eb35, 0x57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa2276b15f18a88e55e49ad609d66ab1ce680a0082b96118a5b5975851c7cf42580c8b025b450410174049791700f16a0f11b8f152955abc0db, 0x6b1a07312f4d07622e3302b60bad83667af8ac568dc062a239579260142b9616656b4289aa18a5b56b04ee5d586b2d66e7a02e9ad242170ea9f87bd16960080610f6c5d3ac6505a2643505eb6c02e00177ad46240b01580d, 0x97c168990f6a6417c060388d8030002ef624b515ce82d10c2182b58d039897a683b11719815b05d6c1b33d7c562b46e031511cabc9300415cb0ad609dcbab0d65acd1a82f5b7804000bbd892d40580ac06ab9d05a2184305, 0xbbd6a3120560368a08315c0b31ce3802eae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad685135444ed62be31511cabc9300a5846296d5ac13b975852c3596b373d26b49085c10d762c21ec0200f, 0xd07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad0a26a889dac57c62a23957926b582759aac739a028572c2314b6b2eac3596b373d639a2d8e13fa86019572aed560e855138a5443e08c790d2a634cccb80c, 0x55eb0ad609dcbab0d65acd24c034160170192fa998d417a1f47712d9c09d93c12a0180018902c0189f8052859900ac06819af15d94ae8b10737806000624a667027654f51ea4aa25375580c8005deb51890170580355cdc6, 0xb60b46e06656b4289aa358af8c54472afb582759aac73ba8f8a040b056001892280460031c6394fca1664017000c4b0000d000bbd6a31215cae5ac682d10c2340e625e9a0ec45c6604c16d82eb60d99ebe2b15a37018a88e, 0x120a0a93e0a05600177ad457371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa358af8c54472afb582759aac73c8918a640c05800177ad457371b41e82b10baf40e62d10c2182b06cceac57a302, 0x5c328170005deb51890ae01936f000039678770f80857371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4289aa358af8c54472afb582759aac7c03808ea9344640ae99e04c438184302cc47892a3625, 0x4ee0e0000ae01936c068039678770f80857371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4461aa358af8c54472afb582759adcda6612b10e2e3aa4d1190ca05988f12546c4a9d1414e1a54a1016000, 0x50b5581600015c0326dab9b8da0f415885a3a2184306248d62eb57c68fa073130260b6c2d62b15e999ee009dcbb6d6ea8d45d7995ad1186a80280181704602259b0acf509c1222945ce8a14ce20240f4839168e40f000312, 0xaf8ac568dc062a2395793426d3e67e2740780005700c0060b81580a02e0226dcb357371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4461aa358af8c54472af0588f8a00380784d09b5150a29fd4327e, 0xd075f1a3d885d6c1733ab15e96c168dc0ccad688c354314b690102b15c0b81603c9b6490050170460218a88e55e2772eb0a84e414a046ea663541e80015d36e59ab96b1a0b44308d039897a683b1171981305b60bad83667, 0xa8aa848105f00003001cb315d8770f808014ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad688c35450a0f51f533a6b8854a579af01d81e80001800d5ce82d10c2340e626048b9835accf497ae3358, 0x68e6296d5accf54ce9acdfa3e8351927484f3eea28d54cc9090947107a0001e82c15c0300182e01136e5980a57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4461aa23ea674d68fa3a5289d2714eb, 0x2810221389446409114cf96d90a53a07d0f845aa3d49940a6c120005a82943e8000be0f40602b15c00c1702c07936d5cdc6d07a0ac42d1d10c2183124d03989812eb60b99d58af4b6170332b5a230d50050170472cdac57c, 0x58003246494fea1a6482b000ae741688611a0731302b8da0ec42eb60ac1b33ab15e96c168dc0ccad688c35415c0280600302e08c044db966d62be31511cabda3dac13b976dab35b9b756eb02b05c3509202c07817c1e9dd, 0xcc0ac1e80f1a84902f87c1f6129cb1dd0140016a1080be0015ce83af8d61a3e82b11a07315c6d10c2181305b60c1ad62b15e8b4733dc013b976dadd6018020120665d60b0a14b30784d82eb7007a0016a0c60780016a0cf, 0x80e1f40031244e0f40031224c0900031239a030000ae57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4461aa358af8c54472af68f6b04ee5db6acd6e6dd5bac028064b39b600c0400d02e08c12142, 0xcbb6d59adcd72c774251d5268a09cad590a6551d2083000b5049882000ae6e3683d0562175e81cc5a218430560d99d58af46056c168dc0ccad688c3546b15f18a88e55f6b04eb35b9a00e8980c0480f4ea87d0fa00119174, 0x9962f8044b6572d62eae88b8da0f415885a2c2183305cceac740e626056c2d62f4b802757181c74aa526b5790eca640e000014ae5ac682d10c2340e625e9a0ec45c6604c16d82eb60d99ebe2b15a37018a88e55ed1ed609d, 0xb11a07315c6d10c2181305b60c1ad62b15e8b4733dc013b976dadd51a802a5b2ebccad688c35466a20ae6808c3b36e65e1f01a493108830381f04805f6da24d261ea1022162f81c000b506b893000b508e0900002b8054c4, 0x68fa0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5db6b7546a00a96d31175e656b4461aa31511cabd9adcd0380301203d134e587d8cc10b4569b2860aaa4ebc9610f60103e000572d62eb0aed075f1a3e82, 0x5c606c08820a688b831c7d02200008a0ca68044000ae015311434b6573a0ebe35868fa0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5db6b7582aa93af25843d80410a0016a0bd1060015cb58bac2bb41d7c, 0x6a8c54472af088c7d9adcd0180901e8831f745501885051020089dd0bf39c14000573a0f41588d0398ae3688610c0982db060d6b158af45a399ee009d6b175aea84463f995ad57c68f976da82815c02a5b2eb230d50c52da, 0x5e8b4733dc013b976dadd60fa1f014008c3b32c3361f17d8842229450d3b014000af35e03b0440001f43e2b96b175857683af8d1f41588d0398ae3688610c0982db060d6b158af45a399ee009dcbb6d6ea8d45d7995ad118, 0x562bd1815b05a370332b5a230d51ac57c62a23957b47b582772edb566b736eb00301132c0e0290cc2f942102ab2a51261523d54d6079dd0380005700a96d3115ce83af8d61a3e82b11a07315c6d10c2181305b60c1ad62b1, 0x500015cb58bac2bb41d7c68fa0ac4681cc571b44308604c16d8306b58ac57a2d1ccf7004ee5db6b7546a2eb62a239578280380904187c0380016a0b80f8000140ae0152da622b9b8da0f415885d7a0731688610c1583667, 0xbada0ebe347b11a07315c6d10c2181305b60c1ad62b15e8b4733dc013b976dadd51a8cd6e6e6561471d75b5a230d518a88e55e0301203d1060107d87ca27454908c250c80c42828198fe077011a68df8698570220016a10b, 0xbad5e6bc07b050001892760380005700a96d3115cb58d05a2184681cc4bd341d88b8cc0982db05d6c1b33d7c562b46e031511cabc0e0110060230eccb2845030f8bea6b8854a0440220005700a96cae74101c2073109cb58, 0x9c00a13e8ee0bf5c2b753551a010003124f60a0000119662b8054c4573a0b4430860cc140e278a8f52456aa2af35e014161008010002b9d075f1ac347d0562340e62b8da218430260b6c1835ac562bd168e67b802772edb5, 0xbdc1f00000a15c0126600f25b329400440000285700499803e59ccb508044000ae0152d95cb58d05a2184681cc4bd341d88b8cc0982db05d6c1b33d7c562b46e031511cabda3dac13b976dadd5bac35008cb304820c024f1, 0x120ff1c79f805219a3c01b000b506c0900003b82200415c02a5b4c49e20a03e02e5255c2b728dc9823042d464eb52a7fd2050c0e03ee3850b8e44280015c0100507c05d3105687d50ca8a7f8850015e6bc2990fa000c04f7, 0x15c0126600f05d47e892a0501560148000383b95cdc6d07a0ac42ebd0398b4430860ac1b33ab15e8c0ad82d1b81995ad1186a80f4020ae0152dad609d66ad62e6d7c68f975851c7bab7597181bb6ac5447520a923310686e, 0x610c0982db060d6b158af45a399ee009dcbb6d575dd610a0700d8290581984b54715aa883e81b000ae741d7c6b0d1f41588d0398ae3688610c0982db060d6b158af45a399ee009dcbb6d575b1511d7583709071e2580000a, 0x9f2a72a3e300520002200d57371b41e82b10baf40e62d10c2182b06cceac57a302b60b46e06656b4461aa358af8c54472afb582759adcd0180901e8ee09406c7d81b0003b85700a988ae741d7c6b0d1f41588d0398ae3688, 0xb60b46e06656b4461aa03d6b15f18a88e55e092d609d66b7340604401a0285700499803ccb4b6988a107dd58c0375c1762dc5e0a40e020204a529108554551806000a454b54e8850000440d8ae0152da6228552608010000, 0x380a41762d0418bc1ed79af0a9ea3e300080001480c02206c5700a96d3114a2869d40f4000110360327001c0142b8024cc01e602895ee50151eac2a00520000881b57371b41e82b10baf40e62d10c2182b06cceac57a302, 0xce3696ee0299117741e829000bbd6083d000bbedf829000bbd62020000013415dd015a0c06011bbeceeffe5c9100240d8005deb20088005deb3006000009a0aeee83bb8236445c10140005700a96c010cb00f02206c064e0, 0xbff971752b13b425800004d03a0aeee83d0960ec208511ba158359611c0000268260b7758403d5b6f70468000080a6eab07cb81115c085000b8165b58d05a0ebe2c191177337ae960da0742583b09a173291a6d011000004, 0x1980006165c18c000055a5184000022ea180000025df17c0000233b17a000025ff1700000601bba82d40009a6362c00009a68e2b80009a14a268000a2af829400683144000023291340000201bd05774055d604023aefb3b, 0x1e400300a8750753c78800966a0096a759de9e95550dae00a0770004fca6eab0db0012ce7f81c54f5246c0001af7a7080d700185f070d700034af4e2c1a40031ae2a1a4000570b01982386780016a2e05e8be562300631da, 0x9f33bd41a7a4f391eb5d701e43dc005799940353a8f19f33bd41a7a4f391eb5d701e43c4004b30395e6bc2a7a923baac0f61ec0025981caf35e153d49a2d55e6500d4ea3c67ccef5069eb23d6ba1a3c956d3e1ec0018927c, 0xc5189f24e481ed566660f11eea1c8260f9a98447d90551aa3eb6d6c0503c4004bcc24414004b39c0072bcd7854f5267551601a9d700a83c8f5747da8d5575b69d828208002bcd7854f2cc0e56ba1a3c93ed3e1f600096a75, 0x20800143d644f5329402aba5e3ec004b39c25a67627851b3c41427dadc3dc0051650b5e2bccb3c5189f24e489c13a80e2a7a8f5246d8f101f3c8b4a7d51b5b53d28fc1e4b482e111e200259ce003945942d79af0a9ea4cea, 0x212a1c7b28d2169d53d56da760a089800c1f353088e020aa3c858001ef5e659d371f6a3148d6ead89f53d4f19943d955d2f1ec00096a754f53bc84800967436b302821000259a789e20a13ed70adca369ba8c1f64b67d274, 0xa8e44c004b3c5189e8b2851e21f417649c9044c0e4f19fe0a13ed70adc42546d351ec3d8004b3c5189e8b285c93922bc8f10fa0b87b904af147d4b908a9244c89800a2ca16bc0f10fb2cf14627c93922bc82e1ee4128fa97, 0xadc3600051650b5e6bc0d89678a313e49c903c43e82e1ee3d80b8db22e328840f10009faab578af32cf146271b6424652871c153d559170012cc89cf79c13c70f29952f87299d356078b93d8ca4fb5bab828d19400152aa7, 0xc4e0baab27eaf15e484d511e2a6a714f39fca45540a154f5bab64bc9c2a3d43d2f98aaa87880005c4268da78a8c9d551cc5216a72978f10012cf14627a2ca16bcd781b03c65b27e1b6066ab51b1940b93c1089e2aa41427d, 0x5353cd460f2ad848d3d105c1f8447b000aac9fabc5799663c43ed329c007153d475353cd540f22463c4005564fd5e2bccb3c5189c84d331e2a5c655329c0a6953cf39c2aa079287add5b13d28f98b4bd550f10014ce59e28, 0x12cf146272135e6bc5564fc3c47b0f75340e0518caa8e9d55190b98b4bd4e0f1000c48518a30012cf146279c53ce7f28c1e4a9eb756c9c29e943e0f98b84555105a5ea3c7b8004fd5e2bccb3c5189c3ece09d207153d47, 0xb4ba0331e55234ba937a5f4068724811c000bbee791a000012ea5df6777ff416835d2b6d755c242e87d35e5c4e32608b8009660a15650c210002a3cb3c5189c175374f0a3678d390503dc0031216c2d8004b30503ca860f6, 0x4f52f0960000092cf1462702e0ac6c27f1e2a1484a939c4a845b038a8e9d551e0f98b8454e105ab75747b908246aa08bdd5239a07416830897749303d91166b2c66f570ba537a5f60493d17ca525400177ac624c0000265f, 0xb68530000045d250c43b025ad960a1800008ba517a4f2879616b65fcc6ba901a1c8e050c0033e94a4e72fe632860000233e019a0b41844bba86c9335b07b1c099836406d856d98827200177da22660018904e09c002b6123, 0x6a0d011a51302ad590c3f08d698ce30969803c0eb4f2d05a54a9a441d5892c40a37058def94c0014ca98864280db4b480005833699168000b50668cd000c485d964000c48939270015e8ad95b000ae6ea2edd00560002ef, 0x9754a6655b1e1132e2b8298000022e929846b3314c0000117480cbaa13942a5f4de50d92e8129997cac08762856f4011ccc60f5862ea67c71101a1c6400787d1f26363f1822f924e208b92f820c620c3a315bad8238164, 0x8a21d8a307d004732a91acc60f52fa6f618ba99f14338880d0e32003c3e98d8fc608be49397220c61d18b608e008cc0c3f3383a67594147f09cb68000080a6eae81088ae32e25f4df63ca19680000a415817258530a6000, 0x98b4ed3d1830015e8a4949000c48ff982000bbcf8974000b50598b3000bbd5f971000c48c996f0015e898931000a153fcb3c5189c158172980ba9996dadd5b13ea7a9e32f13c28f9c34bd43a8098a53000004053754b465f, 0x2124a8a65d415377d9ddff22fa0741683262b6d752ed910ac6aed5c45f776e131a6339732e96f012044b88b33b4752eb0422e86097b8fe55e592c99839c13f84c20f19c699ef92a0000715054754290ca4d00818a1d401e3, 0x910024089dabacbb58d3190845d17b8fe55e12190836b2607f40af34a8ba742583b085410f8a91ed3c67f0880340e0a5d6ea7c5592786b90cedc0b0b10015e8240b16ceda48c84800001259e28c4e05c158d84fe3c5428f6, 0x563c5428f621375054ddf6777fc8be81d05a0c98adb5d4bb64455c45f776e131a6339732e8092e22ccea0b1038a8278547a7ca852194913f38a062983c74ce8e53b51c2c400004ba8ceeffaeabbfa0d6ddc2cb8ac7415dd, 0x30ed8011a588589e2a3aa14ce84e4714b00080c14a5f45e50e9ca434ce84e3794b00001014a5f10b63d379432860000202910b63d42e812d0b5b33539cb097d33aa16048bd21ca32320000212aaee3613fd559678a313817, 0x3e4c6cd48fc608be4938822e4418c3a316c11c01a0234b060590c0a08c5322cb2d4d22c40031239c53000004052216c7dd550a0708ce5f08a21d8a15bd0046b3183d4beba99f1c4406c807d31b2960787e3045f249cb9106, 0x5d297d8122f25452c002a84de93e5292a0000106c27f9678a31382b02e42478a851ec4aabb8b101975414885b1e52e7f0885420e2a3d392324732f8452b021d8a15bd0046b3183d4be9bca1b0c5d4cf8e2203438c800f0fa, 0x2aa9bd0e47e91b574f6470482a7016981814e861f94c3946719680f22a9d1cfcc507e666224670300fc0057a2aa5540027faf35e2ab0074fc52d4d0381ed4e4c18000097555411cd03a0b41844bba4981ec88b3596337ab8, 0x997f31dd5018117402ea388c807d15810a21d8a31b07a0787e2f91045c8831876c00d190846612075a7829b1f699a633e9678a313817046a168a23160849c7b1f22b680d8611a4beac93fd4a110a841c547a72850a591c, 0x6403e98da03052216c7b3e23497c1e958baa0301581e1f8be44117220c61d18b6006a0d15ab2108d69984b4c03ad3c1f81ca929e04800f05c6706191516d4ee7125143ca4e3812c4de0fc00214352f888a8005a830c61800, 0x50a0fe8a0f62d15bab627ac1f8448292351e0ba9227d4f13c41f8000080a48d4b3c5189c1581750b4507b03f2875bab627ac1f8448292351e0ba9227d4f13c41f8000092cf1462702ea147b51410ec532f845d0198d751c4, 0x45e2c53fcb3c5189c1581750a45d0fa54a283daaed5c3a860e78d4a1100681c56ea7c5592786b53852a1bbb744805892c8698aa8c0b00024a732039250000715054930600048848140c84500001632cf1462705605c6c183, 0x4fca681c0a33a83daa38caa72a8c701565507be0e0160000101fdff5db75341b3bd05776445df5b770b2e009022c658d1715d4ac4ed5d60845d17b8fe55e2802432106cbf6c981f5e62cd74e81d0960ec2150cba360988a9, 0x5fb2ccb2628c4f5e6bc0922c21ed53ce00fa0b8281286de2c4003123fc0fc000041b12cf1462702e9fc5883fba977d9ddffd05a0c98adb5d4bb6442b1bbb7098d319cb9974048112e22cced5d60845d00b579af155803875, 0x2e8bdc7f2af2c964c240a007ec841b2fd162a1456a93a29516748f73a8528358662840b20bbb42ca6f1ef83f000012ffaedba9a0d9de82bbb222efadbb8597004811632c68b8aea56276aeb0422e8bdc7f2af14012190836, 0x580f4a18645d47119001e1f4c6c7e3045f249c411725f0418a01886dab74b212500001259e28c4e05a5b0d8ba977d9ddffd03a0b41ae9262b6d752ed910ac6eee84b84c698cd83cb9974b7d840125400897116676aeb042, 0x1856176e81d05a0c225dccb17749366f07ad6c9983630a00259d79af0a9e78a7d9c01f65b4c920943aa8a83aac594000040192ceea84e10a0a71462796ca1456a939d32c07b8f6a725a146e5f08a56043b14d0046a90663, 0x1014885b1ecf8c565f08ba00b82ea3885c000004052216c7b0c2e1640c583d5e8ac822e802344f4982ea64097d37a034383e8ec9d2636e687e02603d1c1279700015e898130000bbede98b00001340ad6cb062800004, 0xb1eac983304cbe11443b14d004689e93024f98c1ea5f4dee89b6b0c5d4098080ce1083fce221c8e0b761131b49e620b91063240000202910b63cac185d03a0983666314d85b1ddd2e097d37a4f45e0f5014703108716d98b, 0x51b4de9ae4c5181914b9651184128718b32591d41d59aaea7140cfa24a0000200cbaa1f546d350c94debc57909c248419922e065f4168311b774931612500f5b79330f66480065fcc665c0000401975546d350c94dc14885, 0x50a1f4175244faa36b71250012cf1462702d2d86c1250393c67054a0500e31c647c72a7d42d59aaf5e03ea9c05d3e93ea81add54546a97a6a494004b3c5189c0b4b61b00fc065d524b5e6bc2a79e33801407d9e00b93ed6e, 0xd00468cba5f4c499d7520341a84e461bd000012c7e81d0462b3333e60497d33a1240490d17c6f378000025d415377f4093127c52521a2f4770b8d78000509f6b71990012cf1462702d2d892d49a960701c4f19c18e014639, 0x32e521751c4640764e91e182c6f000199ada6f547e0f25a417089c000065807e2d32c00259e28c4f2d8174e13333c6b681ca8e6f70792d99584540a8020b4bd479bf0000113d279c91366b764a1e5932a11af052214de65f, 0x15e659e28c4f2d8df87d9c0072a3e30c5e658cc9c0adb4d8dee0f25b8448292351ca566a0f2a846f0de8000086f2ea0a9bbeceeffe81d05a0d74adb5d490d17dc24248092f2668de6f000004052214de65f08ba009e930, 0x20b8448200096ca3670d371f6a307d8009678a31392502d2d86c28537aa372608c2135e2bc8b154e032eacf19c01f417537a6a4114606452e484b298b50264aabe4750641000578af32cf1462737aa9e78ce03321f4171bd, 0x50041697a8f2ca002b6123c5f848cb6114f383cc5800a292cf1462796ca354664ca182313e8fb32d8bcb280024b2cf1462702d2d86c285af26f546e4c118424820fb0fb3829b01c51951f181bcc5f508cb27dade9e94760f, 0x96d5e6bc07d324a347de4c1183ec004e19678a31382eadd5b0cca799e26480e297a3e6480012d994a0543a802174bcc90002092cf14627c738e07b51402d2da704e9038a4ea3d3eaf38c0b2d6c3160ba70a79c1f32b08aab, 0x10ec534011a32e13b2603d286ba8461c44eac800f4ca1f4a7140b1bab3332aed551f820d4cb045f354c939532e41c9b71061ba6216e83f00041259e28c4f8e71c0f6a2805a5b0d82ca3ec56a93a8f3881c0fb0012cf14627, 0x9c09f54902e07e0006c4b3c5189c0b4b62098e68a6381f60febcd78162a9e78ce00fa0b8cca8d2db4d40b0000083ec824b3c5189f1ce381ed4509281696c36056a939d33881c0b607f4e48c8f70197541488551b97c22958]
private def sub_c_0_4 : List Nat := [0x5c3ee7490454f5e2b40555312d84c5314ff3cc9181a5501540057998ea4d4c2a096c2628cd319e6438919040013c2b85660faa4868d6854ea5e638f7541562ad2a8a7248d50d3113e3ec0000f98ea007b8009678a313cf1, 0xa195a0874b6a649fc0c81900151e8a4b3246a55472a8a76066aee8a54331680280032000c5a8c21c0000799650f8be5b5324fe48d4753bd153154055d534aa2799040012cf14627c738e07b016ae00fc0e53facd4506c278, 0x24b97f4011a32e97d33aea40684e47019000012c7e813159998125f4ce90d17ca324a000025d4bbeceeffe82d06ba56daeab8487d0de5c4dc9c64d1190013a42acb302d8a313e39c703dab803f03951f1853fa283608227d, 0x5d480d09c8e24a00002579ba977d9ddffd05a0d6daea5db22158dddb8424841b1a633970b79b6012044ed5d60f6351bc8920000127485596605b14627c738e07b57007e072a3d3f1b0066bca935434ca799232320a442d8f, 0x4be99d8633e5d471101a136403e98d99c87c5fa37a3145ed7daf0340320000202910b63c06681d05a0c2218accd7749333e604d6d2fa6707a84921a2f8de4cd018365b6d84c416500001014885b1e4972fe8023465d2fa67, 0xa7e156a38192fca86714f313e4954c119a674c4918190015e03ea97a3e5f8000040ab2cc0b628c4f8e71c0f6ae00fc0e547a7f59a8a0d89d2064174e1a3e9f54c568124032ea82910a496c7965cbe11443b14d00468cb83d, 0x21c00259e28c4ea30871239ca43800004052216c7d3631797f4011a32e99d312ea4268364919200001014885b1fa04c566660499d3123b487298c58009673c41f828ae0154000161b12cf14627c738e07b566ae00fc0e4f0, 0xc4e01f1f0db96c43ab30f2c718eb1e63d21c003184b3c5189ebc57900e36e5b56b2fc4381751fa46a45465709e15b13c92d994a0555556ab2a0c870009678a313d78af201c6dcb6c7d5af1799612464b1ee3ac703cab810e, 0xaf0a9c0c8009663600b01950b5e6bc055038a9c8754702c000024b30aa072bc57954f526b5e28c4e4386dcb63798f08d8f2acc5fa9b1af0525972fe8023465d2fa674c4ba901a1341b23087000af15e42aaa7966072b5e28, 0xd0611046b0631599aeee8424c568a6b026b69881ed834764cec20770dc0db42b612648c5d6ca20746f40000410aacb2f84510ec534015b32e53c1eaea388c807d1f23ccc6dd04243386a42a0671b0438002ef78236000579, 0x1ecaa0be53f1f7430069ba96e6f6ea0a9bbeceeff917d03a0b41a3b5d24f96daea5db2208ea49bbb7090fa17634c672e26b4e26db2e8098865c45996b3b903c7d800008a9ebb89c032a4c065d50522143cab2b1e43b40e82, 0x6c2620b580000975054ddf6777ff40e82d06ba56daea910ac524dddb8485d8d319cb89ac048210225c5799da391758210210000100b09c9ef51c0ca939669e007d459ed3ba892a7aef5aa638f7514a828b4e9961562ad297, 0xd0065c870e207ac317507a0ac7115ab201863e8f338e636178ce1a97125f06c0842c619de28fb000bbdde97c000b50710e200001014885b1e03340e82d06110c5666bba499adb3e6049893603d42e8ed24c722668341b2db, 0x542a4e7128a37e0004e4b3051416b8aa81e591cde80000805a8909cbd32ce774f79ed51ea2a7801e065498fbad05dc1428aae14fe8b4e9960a4a5c9ba538a82ac55aaa6aa01080cbaa0a44284e56563cb5e5f08a56043b14, 0x1642c800004ba82a6efb3bbffa07416835d2b6d75488563256eedc241885d8d31947797130a6b0131c808a483b4bceeb0422e870c0057950ea6eab29aab6701402ad98a03745602a918240c9222fd4a0e1000c1582ce0000, 0xe41383cd8f38da07416830882358318abbba109335b2c2c081ed834864cec2036d0ad8499231866480a2ba638e0000200cbaa1e442e5f08a21d8a68032e200a783d164baae91c41f40797c31b1f8c109395f74c71800312, 0x8a21d8a68032e4f4a79c607a2c9862ea0a5748e20fa3b27998d99c2f83a0b1c131f60000202910b63c06681d05a0c2218accd7749335b67cc0933a6207a83121a3b8e24cd098365b6d84c41c90000114d4e201975414885, 0xa0a5880c8285273c2b64e213ea0d55d77a9aa1ce500000805a891801397a6598fbbdc6f6b35709e14fcdfa9baf35e2b5d56534aa31f5052c55b3061c250745a714fec7a0671d97ec7070c065d5052214e384eb1f4b4e4e5f, 0xa257a72f84510ec534011a32e4f44014f07abf133b0c5d4a34e2213a0a5899001e050a1c7d1d93cd3c2b756c6369e8ce0fc9a9315822aa24f56e09a832c7458be03a0212380800002c602f729a1f74484e4b3536aa6a554b, 0x12a9cc902c602f729a1f6271499c3af20a442807b1e04340e82d06111832d6314726eee841963699f52d07b60d062170fb6129ae8552e3f2a8b1b62c6c4d3be43960000209c3017b8e182910b63d5900c9677542729a, 0x3960029bd2d0fa73c000045340a442d8f3247372f845d00468cb94f4ceba8e2213640798e75370fa7c8adc2439a0013120d924738004e232462e9b87d5335dd4ba8a9be734004e21392cc03d25af35dd46a8aa0b3c0141cc, 0x60499d37a4349f2a4e68000080a442d8fcbfa008d1974ce9bd75213439258e68009c427259d4a307496ada8d507416780283980000b180bdca687dd121392cea99cb9c4730e691739ea36829620513c2b756c507832a89c2, 0x866480a2ba6020000e51cb02c602f729a1f62727109f398a369bd360fa27c004b3a0a0a27856e506ab6ad9cc0000587d980bdca68e51cb3993884e4b322e736828289e027d41d5113e0000202910b63d4d2a839ba04c5666, 0x5006ab709f0000100b180bdc3ee8909c966a68e54c939627d499c3af35e0065d50522140384eb1e734085052c473340e82d0611046b063140a27f5ddd08499ad9616055b81ed83486ab499d84ab61ec1b6850e4d8499230, 0x2540000211710b97c22e8032e53cadaea388c80f31f2848480004b34f17a6660f3ab0a80798001f605a891801392cef701013eaa6829623320a2b756c55756956cb998e48d43d29a9ea4c0800002c27259d565274c146d05, 0x2d4484e4b31f6042774f79ed51ea2a8d0329e14980fa6d4dc79aa913e45c0602910aacac7920d03a0b4184411ac18c5666bbba109335b29a5098103db064cec20360dc19b42b612648c1d592a506a2aa88100014589503a, 0xa080694929a97352a7f548501a2941cc5aa2a1cdfd7913e002598100393c4140169ee1f27009c13f59ab801a524a695454aad6a4c8b92037462c4f80002d2cc0801c9ee1f27009c13ea354d54a39a45ce187da6e27c00004, 0x5515107980002005a7baa213f5294d09f000041514ffa94a1950d12510a06a789f0012ce7882807e156b72a902c002598161380400e07c9ee27d4dd4a070a6b238100012cc0801c9e20a00b4f70f93828909c13e588ccd6e, 0x9e938d54a942580a07956f4f4a3e5e0f30000415109ca24a5271a885023cea7aa152749479800a240415109c52938d40a8898b2cc4f81ca929e14d5255275d803cd721531cc18f3a0a0a29fd6c4f530d49123a503cc002a9, 0x55380a6192228a34694536540a4e63d7654e27c002a85194a4a280096627c0e0f3a8e9e3148101f73b954d3f37a4a80028602e0ae7a4e3552a529c8281e55bd3d28f9783ec004b313e070082a2a929e3148f350c0b80b82b, 0xc1a4b6654b6502a52719bd0012cc7989f0204ab14286c4f9272429d4eb328950009677a67b81ca8b51d4ea78ab13315012a00151aa281c1e6000084b313e07079d45a8f81d3c629254a75524c501a9d41589ca253ba7b294, 0x9c60714a5491389e314cb64fd576ae1831560000809f254a8af7180156a194a4e313e0004f8109663cc951bd394a18e5980a253bafddf0bf57cafc8b425400008286503448e58000212ce7fce3038a52a3cb64f18d4e5000, 0x49f1d4e58000080a442d8f019a074168308862b335dd24cd6d9f3024e49bc1ea1f4aa93c99c7506c871b0adb310728004b3a929e007d20977448c1a80ab553a96cc552e036a6dd75064229fd624f44a80009f0212ce8b4ff, 0x5e7758211743980000209c526a0e58294a6d7a4065d505221427064b1e72b2f8452b021d8a68023465ca795b07a9c937b0c67cba8e221c440c807d1e63e4c6cce1cb03c3f1822f924e20a0a2f82c6500be3a40a473000254, 0x3726e400010156a184e294a415268928813f2cd3c00f25556eaecb998ea9ebb293a6d49550cee9ecaa0689cc398000021ccba82a6efb3bbffa07416835d2b6d75488562956eedc242e87d8d319cb89c5358098e8045241da, 0x44031e030c7000b506f0de000b50731d100001341683bba028e7ae9bbec158300cbaa4981e95425058427072266e983d9d000001341681518a8530d8fcde998dc95c2acc212aa4f878ba91d242424832389cf00021f41308, 0xb07610a8685cf42a4ef000ca5788ee800af578cec000af5798eb800ca579ceb0005df7a0ea80000997ed2dd4d019548d1974e49bd7521c441264e8000008a31509d0cbf750ac68032e032ea9d11bc20d7504e0e4191c021c, 0xc8aa02b7565c8803d460c73a1a074100a3aa73ceb2e9ccc75cc52724de2252aa4f958224000875c1a0741683af9a12f2d83bc9610ec1ddbc0224ef1b960ac197a302b2d96348ad62e79804eb1711200043e81d05a0ebe684, 0x27c084b3156a1af489c3014494a2881121f2f701c25551e662780f8000080ab50c272598890393dea529a07191c4480000804055a86a24a204e29413f2ce901cc9e33827bd4a050a854d53faed4c32355dab953c0d297, 0xbaa0f73da724dec319f2ea09c7110e22064072c7d1e63e40798d99c1f8c1093c142c65f02c85274c16400004d03a0b419ca01577454ddf6777fd2aae9cb8baa442b14e29ac04a1743ec698cc74022920ed2f3bac108ba089, 0xab75742ca8612f45a662834f13c2788280b20000201052827c3e4b35443cd524bb4eb316a3a9ca5f576ade0d25b3de774f64f0a0c078f799945953aa8aeca4e9b4b01a22272fda5ba811443b1460fa032a91a32e53cad80c, 0x12f316ae8ee53951e7901c07e0400007c0212cd510f354827d4a4bb4eb836628590393c6704f707e0a14351650b5d84e8ee5393c82c800ab757697a835333a2b2a9713a0003e010966a8879aa413ea525da7598b836a3a9c, 0x438b6c3e000009a0aee80ad07a0454ddf6777fd21ae9cb8baa442b14cc97909202634c6404c6f0228b8ed2f3bac108ba0110015ceba4d152e0369884ac098082c8009660404f87c5443cd520591398a143649c4f9225b275, 0x8a21d8a680caa65ca41300197541eb0c5d4138321c46403e8f09d26366444b8f02cf0584f8005deef84b800009a074168301577742583b08044065d510a1109303dd0b63d8318a5704cd9f3024de99f4321249e90e39988, 0x3a54c0558c750ea567609f0015d6b4a985153a0638000097534065f08a65d751c4640554f6419156002a45460212cf146279c01666227e9e20a02a80d4f58070153b0713225d28aaeaa1c0789fa638104f80000997ed2dd4, 0x7004503943da565e91ec6e2e60003214019cdb4b4800a625a46712a00093d17470156000024b39e20a01fd6e0218a313cc402c156705169ff9253f64821216552546a901f32fdd408ba00cb948260ba84f9c4978c814b1e1, 0x60fa032a91a32e032ea83d1bc97d37b0c67cba8271c4406871900fa6362ac0f0fc608be4411725f041812187310d816e8342c8c84235a6612cf40eb4f2545a69982c348838b983b87a5ea3846e46d4ac391526dc2080036d, 0x31080927a2f8e0b6d0e12a0000100d8960e9a0aee80ad0777d9ddffcb8ba976c885623798d319012768b88422e8bdc7f2af2c812050321230bf4aa09305c198161426e624c0005025024c4980000997ed2dd408a56043b14, 0xa1016400573ae8a654bd332e6000085141f0164a90000212cf146279893c67003f0aa0581456e13e4aa8a0f80b227c000044fd57041681d05a0c055ddd0960ec201b12c24eea8850880f742d8f60c6295c68667cc092fa6f, 0x9bea2a6400b1e402c000c752d2f294a7a5235bce5000a6031d488c70004b677cde9f25cd4b2799774c29f4f24f55c8792919914cd450dcaea5e8004d32225ccb98000215ceba0592e6a5e99d319bea2a6400b1e54f80d28e, 0x212cc1450d01602c001ca0174ce70a875015d54b9cc52d4c0dd291ace02c004bca529e948d6f398000059cc9789eab78f25232e80580052ca3a9856f5227300053152b5d40580b000a22792875015d4e553301672800531, 0x36a639d11ca0ac638002ef7807280000497872aea15860e4c0065d51bc20c3a0500c8e01c20c919c30dc1ad20ac49db60c90000134100a03624eee850baa2142208e0c963d8db1632869c4b9ca000c48ca1940005482ca88, 0xac0326eb096cbf696ea0452b021d8a307d00468cb9300180f4418204de99d7504e0c86c8e221c427108c70ce398c107e01e49e90e3980b00049ca0b6d3980000265f08b753401975d4711900fa10ec501eb075a4b7493941, 0xae66e8b980051153d40a80a5e5cc002759de4253cd70ae4a44648009a24b5440590000125989f038043146279885493f55c306a82a38595485e944649c9002e7853ea760695550d4f52f26697352ca3a984eca66a1ebaa97, 0x5d4ce70973a6d2ea74a96ae73440698e501806a7a8a2e60025997aa7c0a079508ae2a3cc70000349e68417a0013840817352d5ce68a98a9ea00bd53e0349e6841730012cc14291a115c54797a0000425dcea0b232544173, 0xae734406e01c0448b026073aa03d4054f530a2a749d5000042b99d553153d404f20349e69dd6f52275400010ae603700cba9d2a2aa7a809e40693cd3bade3c8ea80052ca22751cf00027eae2a096660c05d320398a313810, 0xae75d54a84900145096810966a58c75739a07593a98e0004b406d140212cc88d733ac9d703cdd97648824a8aa9e75e9f01a555420248009660a079508ae2a3ceb8009df3e54728aa7d320140f2ae242547cbb3ac000081cf, 0x5395d0d980b001526a3a9b0920025989f0380431462798802e990490ea9f8e7e399a38e0068f6c0380891607c1228e9dcf3c18aa0e01231420b8058000174ca5989f0398a313810ab860d501733aa4b68a04931d2ed3a9d6, 0x5335d06e2a32e60004f8109678a313cc4540a9eae5744fc3e0b98000212cf146279880593f81ca2c1253f27854003e69996ab4a0153a9cae86cc4f8000212cf1462798827c0e00b4ff4593f0494f0a8007cd332d569402a7, 0x1e4aa1464ba3aa000084b3c5189e6209fca151ea4e4f31c02e9f27d3815b29dd6f548aa1464d1a609d546e4dc91437251cf000aa93ca8e96e7000000b9678a31382e32d8bcb9d47c60638004b3c5189c170109a603cb9ce0, 0xc803ba984ba1e55c546a8fac15869a2993b00027900b9678a3138eec7d50b1e8f23af8e0770000212cf1462798802c141d5c7f8f4ebe381ec3c8de571c93920771094f583e68cb7c22a9309e141dc0031ce3a3ae002b7d6d, 0xa76a00ec145c0e0349160228a0015527925a760ee800c1f3465be1154984f0a1d80018e4eba7ec798f72063ec7e75c00547a92638058109678a313cc439e0a0ea9c03b09fb1c8f6c7073c000109678a313cc40160a0ea89f, 0x6384f80b0212cf14627989526a39cfa3f384ebe3828a0a07b1d54fc777200eea60760770000212cc140f23ab5c546a8fac14d294a975015ce6f2a43b0000e7ce1a8f524c700b0212cf146279893c29f27d3bb422b7d6d, 0xc5189e624ffa941641c274c71518eb9730004253a94528a002a35483ae0e31c18e00027c05cb3c5189c0818e1dc9e27885505066546cbb39f3fc2ca7a4e94ec770002125153aa7aa7673c0060f9a384552105c2751b0a145, 0xd0065c9e80c1060b17504e0c8710b836d608be4125ce5f05c0001deba8560061d83b00000201b0e8198281d85db7fc4288d60c4a0aa142748778000833b0760001cf0a07600002c1bc1d03338039e000b9cb31dc07005810, 0x9c00fc2a828add8d146e33976638a2cffa945cc2c838a498e31c9d74fc3ab18d5c9918bd53196ae75d4ec5d612c5c2ea15810ec534052b0180f46f0830580803904e368645c2b80394188058000097584b65fba8114ac307, 0x989750774f10aa058ccd5d5509fa8b11c1dc000770109678a313cc40389e2a3849aba9f94d51624a3b8004b31dc0713c5491dc000084b3c5189e624f10aa05a7f999aba9f8a58ee000010084b3c5189e6200b13e3b80e4f1, 0x5a82a054000009a07415ddd07a12c1d8412c06c2800a10a1104688ed0b63d8318a6b64a185e8621e4344f2e410617c2f8005a82784f00001604259e28c4f3100e278a8e126add5d4fca6a8b4f30b2284a28000212cf14627, 0x2c084b3c5189e620ee28b3c67005502c6642fd5da5e9f94695215000002096036143415dd015a0c3305fbbeceeffe5c5d4bb6442b11060b18d319012768b7971084ddcba2f71fc3bd578a8090280943215fa4602f800, 0x532a6a748079e6494e1aa8a6448c540000212cf1462798802c544d305c65877d73ae83294cce0038a9c24e30ab757717a7e5354c8844f3246aa0058009678a3138a805c0426980f0173107c0dc4fc3ba678ef000c4b458ee, 0x9881d65981c4f151d4d5009e6a1c50cd1142000084b3c5189e620160389e02481600004259e28c4f31007cd305c2a13f55d02c07024aa7ae8371518a80012cf1462705c0426980f9898e68a516c70a1d3f8f6ae75d2ae8ca, 0x9678a3138109889fb1ce38a2c0584f80b9e33802acfe332a681c0a355052ea3a74ba82c449cd10bf54c4cd75374a5d46d33132000058109678a313cc415005aadd5daaa9fb1ce381433f94d29f14751d51a749a205800010, 0x910ac6ee8500e820c6f31a632024ed16fcba5c4598426f0750ba1b0835544f1a98a7747ce00a10000584f80b0212cf146279889fb1cd16c703d84c81c4f1526a3d3e5349f6714f324a70d5455fac15b4492983814cc4c800, 0x6bc2c400245484d785880000975054ddf6777ff40e82d060280d896486ba72e2ea910ac6eea664dc8490db1a632024ed473084938ba2f3150000022780394faa39839c4496ea5df6777ff4168301406c4b65c2924c5752ed, 0xa2d8e07b53e4fb430508a83809e55551f9c33465ba87aea6e94c28f9d35a14b8a1000012b6d3b150032ea82910a596c7e5f10fa008d1974ce97d9f2ea42680c588341951bd22a426be2a00022f462d7c650001631bd17a31, 0x502a0588efae29eb07cd1c2241547d305315d543a959c22c4000f25232e877800a3f37ce028a9e55cebaa87162002b79d51e52e948d1f9bf4c545573aeaa54540009660713c54702c27c4cd5c30602eab628c4e0431cd14, 0x1624b48497a4eb5aab95709f337877a8aa3f5cd4a8a10002865981c4f151c0b09f133570c180baac043146279882c67853e5155cebaa879c27014ad3bd1583c82e1116200050cb34f00700581613e266ab4c90218a313cc4, 0x13355aae4c90218a313cc425b3e884a7a4e93fea5507a924a9450381595cebad5197417cec5d42b021d8a680bac080060831bc0b01e9b4322138391ca700e143106200002c0b09f13355aae4c99678a3138100389e0c18a1, 0x67c0301a9080dee7012c0d49cd79b01870de000025d4d0197c229975d4711905a5caacf98600c700e102f0c3738f98128e82f058e039080015cebaa8716200259cf107e0a29f0ac000012598a19e2664140559c002c0b09f, 0x3387110e3201f4748aa9ec3481bd5a8c37cc3a0bc16331ef3a03a2e45a0787e2f9b9c5c89d40a20c7dcb71876c10ec1a02d642ee82330965b18c0c25d88806000004ba9a032f84532eba8e23203d855443b1407a672d2e55, 0x2c27c4cd56ab98a3138101593c9400b1514a9b00d4201b3466681837548d46a98a660600000450ea014560101b2dccc8280be7632fda5ba8114ac087628c1f4065523465c985d60400333d8831bc0b01ea6f618cf97504e, 0x28a0000265f08b753401975d47118395824ec11692f62502457c10800001340e82d060280d896127777420500e97544284411a2381ed830c963d8331b62d61094154329a15d20971da1bc00062966286789990aa0fe7000b, 0x2a4079171700000118d80cbaa1901ea9854c5147e17255c52c6b14c80e5e04b9a5344b74e50ce0f41a1c8152000b506b0d60000119b338d0797eea663389a017514b000010932bad0797c43b14d000f5750fc388c6d900fa, 0x608be6e71725f05a56e98820c93d171522a40000231b640cf98603dbaa030a93045f3738b92f82d2b756c18803ac99a503423011ad34ad2a40000208762997c22dd4d0065d751c46403e98d9d2b4b9559f30c07a4c0ac0fc, 0x10508100c42c40581613e266ab4b39e20a1454f054d5214060101b3365be28c4f3440c1990aa0fe7055c374a369986fcbf696ea0452b021d8a307d019548d197260032ea88307a9bd9f2ea09c711900fa3a4c6c84170, 0x1daf3c76800af453876800008116ea680cbe65d751c464074ad2e5567cc30981782c6e560382504a000025d410ec501ee5f08ba00cbaea388c807d31b3386a6d2e5567c4c183a2e04a0795a8fc1ac30d823e824e3b5e7025, 0xab804314627988a0058a8ac033c006aa69a32de66d485465482f9d8ba856043b14d00422eb02001820c6f02c07a138d219c04af99bb8c30bcad43d0ed55c3f01280000997c22dd4d0065d751c460ec117c960b9cbe1dd138, 0xaeb54551d46a9185061d3b31c0e0954ff0f997eea0452b1a00cb930290032ea8831bcba83904e388e159006d0b8748f0b9b0300013d60fc2241709a9551e4aa760c30000100c062966286789990500fe7000b02c27c4cd56, 0xa769eb07cd1c2241709a8fa600942fa95cbf696ea68023465ebaa6f4beba94c21c40748133a1391a17000639c714ccb686fba809400004966286789990501567000b02c27c4cd56ab932408628c4f3103101804a48545573, 0x32e47084155bac0833d8831bc0b01e9434de97d8633e5d47110e20303c3f17c97220c8c63802d3023b61f8561d2671d9056000010508189fd2cf14627c738e01c516a293c4cc8280ab3800581613e266ab55c992042a3614, 0xc718d0956333af8bf1883f0000584f80b0212cf14627988266ae5561433c67003f0aa0a0cc818c734528b4fec700e0564f00b89d14e4d196ea8eba85637409546818000010cc85f3b197ed2dd408a56043b1460fa032a91a, 0x1b6158004b307f3800e01832d8a31382e02c27c058109884b68a0759cb570e0aa03075cea3e8a3ac1540001832d2cf1462705c0426980f0160584fcc9988a66ba55350e37096d145469d4c1cffa955267883f0aa0e01456e, 0x2f849cb1c1303000005d12bd204259a7801f34d43aa7ae8058000109678a313cc40160584fcc903003e6982e32c0fe7001c0aa2c543d749a244d5380dc6152700e2fc054cb02056c7345a74e385303d878d7020802c0028a, 0xa8e124c0043be74141453e034a6a7163ec7b8ef1c1c3052216c780cbaa138b151233334d43d74ad9832780b1a93458bf1c238f4b4e4e5f08a21d8a68032e53c9e8b238c2001eb0c5d5748291c41f4764f301e6363f0ce304, 0x9c58fb1ee3bc7070c0c0f8ae95ce8b1999a658aa4d1255a71ead83f0012cc0e0100177a662512300126a4d470877ce8296205066458d3e9e134c0d2875353467100dd158080c298c094700c00000802ef489c0213125981c, 0x1975427162a934b6941c950197c22887629a00cb94f27a2c8e355b1000f5862eaba4148e20fa3b27980f31b1f86718217c24e58e09852001810436060aa00005de9138042624b303805aa384930010ef9d050514f80d29a, 0x2c544a8b0181f0166af5fe01b75f015f9bf40fc291232452e703a80bfb7f00c0000080400b0181f15d2b9cb303802ef4d160b2036ebd12c041554b89c98951c249800877ce82828a7c0694d4e2c7d8f71de383860a442d8f, 0x500ab6fcd5abf4a6afdd480160000800bbd3312891809660700b049a8e10ef9df5a0a58afb8283334fa6981a0313c2b6287507346ff55bbf2a02fd5fbbfb7f00b00096604005de99886000e016a8e10ef9d053320a2fadf7, 0x528a927183f00002c815775140600000b500a12ac55a0209f84e5e9162a2545574204a215254a9c73d14d28d00405800546a90a680800096604005de930144a620169e33827b8280877cefa9623335bafbcd3524a1e5ccd1, 0x10ec53401972b6438a78e207aba83d068388ad5900d61f4799c9b1b0bc6a4ce3901b0320420547bae789b854000a85534f60b80014403f0ac00005a80509562ad0104fc271418160a5536a728902c001438185100fc29000, 0x160404e00307e4094985e0b94854bce80c53b94d91724062c34000550a36a050b0501880054a9faa982f000008a1c0809c006a4c2e54aa42a92a9a9b0433ba7b00cbaa215542a9565502b50d105148cdd50b2d797c22958, 0x55027081293006a36b50d14fb48e61075042032ea96b0f2438420000160108127e0077a48b92001975414885d042582208e5ac6282e84eb1f7758db161c63699f19436e87d0b97c7ca6603a800526a6c8b920a5662c36800, 0x500a12ac55a4fc2700b60101b31434288204a4c2e521a94a1c0829b9dcaa154d401a2210dd08400002d40284ab15693f09c02d80406cc50d0a20812930b94854bd4a50e04036cee55150042537a563455486d00002d3f4ee, 0x54d3d834000016a000b60101b31543a84ab15680827e138158815770a81a02a00001601140016c0203662a84ab15693f0685104083688422e48014885d04110472d631563eeeb1b62c38c6d33e3626dd0fa177ca1a00000b, 0x910ac6eeb1a632024ed65d2e22cc211e33b85d20f062000210e498b1080000202910b63eeae5f08a21d8a68023465c1ea624ceba8e221341ac80e70fa100c6c0f0fc5f25c88324547b1c442000550a36a056a4fa1b40029a, 0xda0094d8840c575054ddf6777ff40e82d060280d896cb84f96daea5db2211dddd1a81698d3190125bf2e9711665f0ea1dc1d85ee0585a0000100809c0077a431002109752efb3bbfe70f4168301406c4b65c2924f9752ed, 0x509f6b85425534b42fe5fba8114ac087628c1f4019729e0f01603d5d4711900fa636670d21a97d035957086aa61680000452f4adf48d01caf65ed93a10c002f4cd313800eb0d04332a38ea862000012a55e99a60404e003, 0xad49f42d0001397a40828854952a71cf4534a340105400002d40284ab15693f01002d80406cc596e1502d102510a914b4e302c000588100d15282d2a40b4000058041621a2f4a879a6040c00030b46e8315f355010ea04f6, 0x36e87d0bbe510c0000585a4fc2700181002ca1c2905698e40abbd5552617290d4a5373b95406d5526e86886d00002d3f01616216944a8aae84082a05a00002c58803bd38047200d98f3442a102aaa1a2a529b004aa154d40, 0x33426550a9f9ec26400003133410142aca8026400004bd203001dd509c5f014885b1eac95424f39a9be54cf60802646c099000c48c609900001008068a94a748b920ab60a442e820882396b18ab1f7758db161c63699f1b1, 0xda1693f00302d80406cc510d5dd4597713352950cee9ecaa54fd5110c0000200b4fc00ebba8b2ee4080829daa245c9000cbaa0a442e81d042582208e5ac62ac7ddd0baae1adb1b62c38c6d33e6040d8d8a1f42ed85f2a45, 0xac5110d401d02a1c9459ad89e0540000baed3514590a98e9f456000534a7e7b0a100002d41d5b13353545289aec27c0028153b38c4c8000161b42d27e0060400b10210ca0d45018ab753545a8153b38ea504c10c00005902, 0xa6ca4868d4211397ed2dd408a56043b1460fa032a91a32e56ca780cbab9ec1e02c07a9c937b0c67cba8e2220438c80e58fa3e47980f31b1f8670d4af9b9c5c8831876c00d41a24d56ac86080d608c0bd2c1847d0c25d0565, 0x3d608d96cbf7049a50703b9241b40035e6be0d02d000008116ea680cbe65d751c46407b0f95a5caacf8aa95b49c9520882f000010058164fc0400189c0b41b44329413f80406cc513356e978a1a94a8a772a8a800a056293, 0x40809e918d622a09c000045d4854065d5b9c0d19084667c0d55a9725062566d84e106a741606d4b08b6b108604e83481a097b23406cbfa04e001f0bf38f8598dc3c978c09c13800348839f08860000117521567c9360842a, 0xad15c13e86d00002c022ac526a0c4ae0101b36f2fda5ba8114ac087628c1f4065523465cad80cbaa0f01eb3e5d4711900fa3e4c6cce02f03c3f02d3045f261cc42452a7739b02dd5f00d41a02456ac84235a6612cf40eb4f, 0xd0065d751c46403e98d80c12b80406cdbbaa13ad2e5567c0f58381e1f8c117cdce2e4be08302430e219b04e806a0d15ab211ac11ad330967a075a7a0522a27c00064280db44300053aa0c4ae0101b36d560270bf4bd4a28d, 0x2f058e050ac000bbddf8d4000012ea680cbe114cbaea388c82d2e55618c1c7a96a84832000004cbe116ea68032eba8e23201f4b7443b146376972ab0c234c1cac27211554c6ebdb1eafc9f81a31580000208762997c22dd4, 0x12ea680cbe114cbaea388c82d2e55618420b1c0a1b2000025a5caa65d9f4c44a821d8a65f08b753402ea388c807d31b3e4870064dbbaa1398611a4de0f4ad95896ca3549add15872d105530e4374640d47e06925f908, 0x1b32fcd23e81acad572b860b08546c4960801000000b00821d8a65f08b753401975d4711900fa6360326ddd509c0f4ac0830796972acb698888105d531901c86a1791b32fdfa9a43f2fa1f0c9640229da60a7000b50538a7]
private def sub_c_0_5 : List Nat := [0x3017ba77548c020366554a53b36e665400509f6b854251b2ee9785fcbf696ea0452b021d8a307d019548d1972b6032eae7b0780b04183d4decf97504e388871900fa3e4c6cce1a913e950560a73969c8455531901c86a179, 0xbdd3da77548c020366554a53b36e6606da801001427daab596b85425286e82fe5fb4b7502295810ec534065523465c1e83c1060b13926f67cba8e2220438c80e58fa13ec6cce04000002c0201502d565418959892d949d21, 0xc020366554a53b36e664b6988a4e908405175554a52f0bf97ed2dd408a56043b14d019548d19704e0f41e0830589c99f2eaa80344e22204389f537b203975087d09f636670138000160100a816ab2a0c4acc496ca4e90980, 0x235522a501e0b43f0c3a45608be5b05ce068be19088608d3a18481d69e856419818b00e88936c0740000265fba9a00cbaea4396948d26f4409c843a5549f1d42c0001a2740200000160100b015ab2a0cc05ee9ed3baa4095, 0x62997c22dd4d0065d751c46403e98d80cbaa138ac08307b6948d3074de8702c01e0b40e87e1884fac117caddacb7383c8e55f0dbcaf86d0000100588762997c22dd4d0065d751c46403e98dda5caacf986307cf60f6ea80c, 0x8d69984b3d03ad3d0203a4127edf983a000012ea68032ebaaa454abaa0332f845388c807d30710ec501eb1b03c3f17cdce0b461db00346421198481d69e85522da5caacf98603a90627cc0be3074003290aa13e00002087, 0x7e67eda65a66d0d29348a71552495aad81aa1cc683ce6dc4ac398005df9c0550005a82bc5380001601043b14ba80f72f845d0065d751c46403e98d99c0182570080d9b7754271581060f18381e0b43f0c3af96c17381a321, 0x69f691a6211410801f98aa00001005a8312b80406cdb2b020c1e4d421065ed2e55ba9a032fa090e726da7da4698821003f30e60000265f08b753401975d4711900fa018a0c4ae0101b36eea84e2b020ed291acaa85502bfd, 0x9dd36e6605fcbf696ea0452b021d8a680caa468cb90807a0f04182c4e4c319f2ea388881900fa636670202ac5181b6b850b5240e92aa4e0e71d44f8aa40af8cc79a17cc0e80000401617cac02c1060f0cbda5cab7534049b, 0x246a329089d52ea3870027001502b4a7d0740000581602b56541895c020366dccc96c602f74ee04f5d94583aa42a32a05694fa09c0000b0095200a816ab2a0c4ae0101b32aa529d9892d8139025294bebb28b9a8602f74f6, 0x1b32a6dcb698809d4fcf0050ab2b7d715560e8c04f6bdc09c0000bc1ea1708902aec4154a28ba5f5a54703a00002c0a816ab2a0c4ae0101b32b07cdb9992da6254aa90a7413a85c2240abb4d420aa194a28b9d14bc1d2ac, 0x14e8cc83a00002eaa28b50f5d8138000160580ad5950625700cc496c0370782750e0e942e112041b42b546c2805400612c261b400095c02036654db96d312ac980bdc3ce7b05653f556a529d0740000a816ab2a0c4ae01, 0x5d41383c9c46403e98d99c348fa472b6f2c04bd7b3ce1224ed7c018001312665ee9942201d281132a767a28d0e60000b01504f575428b151425700cc401a9fe6dcd10bca1d4dcc71e6a914eccd074aa6b550b4fa3cab885e, 0xa82aa67756d542aac58cd196ea2943a8f0c46e80c0000160102f09c0060580a827abaa6c79cee53aaa662cb799b5c543aa41e4a3263818aef5a27852e0714842fa97cbf7502295810ec5183e8032e420065d507a0f04182c, 0xc40002f18013800ef481602a09eae8730300a03129b1e73b94eaa998b5c143a7d98e0600005e0060580ad5d04f7a44e1800e60601454a0c4aa69fd700709f6678620013ba822a15142c4310000bd7a40b01504f5740c54a, 0x9881480007302d945398160000582954902c00029016a8e1cc00016c4c0700b00002d8d7132780a40006908b1ae0540b00002c056ae8270bc2700c00dbaea28588880a41894089953b3d2a528d5433b80a80001756aa6a82, 0x1682bc0001625a2b0000160020040009f15827c00016bda2b00009f13e0000b5eb13e0000b4ae13a0001c0739c622c290955281cc0001696c2540027e02f322baa8a1160000b01702e0001c2860a55d53f2a69901cc00016, 0x12d7fc5e050baa21446ad20b619012140268e886e8006242f05e0003017a407cc4bdd328444f84e835c005410509f6b80d200027001a819c73d146aab3335b468000c8f322baa8a1900004e89f0a57b800856be02b2f95f8, 0x26adb07a80000802c65aed19da096b488bbac218d3195d4b98b79a633c8310398288a3c4000041d9753415ff1da3b0000040163b2ea488bbac698c96f34c679f30ed00002c065d50c81382db7e1d80000200b1065617681b, 0x8ba58465ccde99930aea41884a498f800002c025d42b0c1c065d5188b48270643983d8000040163d4658f15db7518390827a310065d55a41382d86426ae887880000802c6e8ec196bb4670f1ba8c1c8400cbaab482705b, 0x4faaa6795ee9943cd3a10600035c822a91ae000025135146004e003a9403e775063337b94d2a1ada18abaa7996f3354aa8fa6f4d6910dd1ea3c47b68201406c4b0501f0b58430c52080000201bbbec15695d504821843000, 0x6270c05131a03486b90622444d54ceeadaa693ccc896e0e14728fa414de910dd1ea3c47b68201406c4b0f80a0b58430c5014000c0003bd203ef74ca1e73e13a11300060001de901f3ca832a9bdd32879a7422400007999, 0x22400154d6dad8664044db5200353a602c081569898e1ae0000580fc598a80da7e4feaa6ad51510d5b54156c3320226da9001b49f0260210c00324ce3c90a3d3d4b710c00005ccaaaf56006a82c0206c00004a9405407de9, 0xad15c5448f2acc2180001501e02b1662a10d3d13fa810360280001501e02b1662a10ca0555d01a2b38c6bcc496ca154a28daf15e6b6d6c2246644300001186f0ecb300787c892990ec44800112c4188489000c44a6548533, 0x50aa8836d78af384544e0f1aeaae9e112050666b128d9d8a654ad1d10c00005808c3b8870f91200002e8aa8901f43eb3279a789f4890d700002c0a80fc598a80501b4fc9fd4de49a2b51b242759b73166683a548aa687a7d, 0x539315519131a4a3671a88aef5e54509c000a9151d77af2a2889800ab7575418860000540780a10c602898d7a8d3e14ea7498aa9151d77af2a28050005377b86b8000160280a80fc598a84328153b456a3614c46a6e624b6, 0xe62741c12f5344de645755144bc00312d124dc0000313b52ea48381393b85612d25eaa1464ba25e002a4d4ba4948868e8fadfa1d492a6ad24bc0029451a4ac6912d00005a6992b0015180501501e00c4e5139dd3e13a086, 0x1680040009d52800d5129da8f3e25d81c02a9d4561530004f9455762a4002bad7427c5380000b5124f80013a507572ad29da975241c0731902749d800016a089d00054952ea48380e6274018af19007097a9f270002a5d49, 0xc488610c00005a6d96200152ea48730e60000b64825e0009c13b2a5534a7153a975244e09c00000c4e93b0700706400125ea684e4ee158aa13acdd2bea3554cbb138002b8d724fa57c0009f0a57b80089cbe02b2f95f8, 0x2a7534312832700015257350ca1724d7625e1cd3ace19e4270564d4c2238082a8e2700000b10520a0000b60f13800005a8b0e60009c13b29c54aa6d50138a1942e4925e1cd51275a8e588564d40381787b8e0219384e005e, 0x2d4a9dd410e56340058181754b303c058168b50ed3105b4b21701f45cc000045ba5c0000046405b40013b1da3b400045276710b500008a1140000b0780f00009a07a5980013bcc654c00682cbe4ec0005e54854ab9938, 0x3180000598630c0017798630c000022ed31600340979cb05ed8117e30095527983306000bd4ac3060006126f300000612722fc000bd6662f6000bd17a0003080258f2f4000ba1792f20006166f2f2000ba17400001174974, 0xbee6940029652b490d180016b5240181c13b52c1c6475284dd4fd24a453e2772a81a2aa69597312c22433183316684161a20002d4c318b3180f0c799834c669bd1a100002ccf19a0002698c9980002698d18f0004ec02488, 0x2cc5a8e31c72da3e8581ae8825f63924b492168e5800276860e3800276834e30001849b0e2000184988e10002f4cf8e08002e86e0dc000185954dc0000083088d1ad00002d421a80000580100200027c4edee0864def9df5, 0x2a0540000c22a05400013bb087380013b610734001cc39a7300013bb067340013bb04730000040660cc000a513473052800145604e600014a294000a5398294000a2630730000b52a66b4dc5d410fa016d0c0382708e25d5, 0xf0540ea0093ac578599e93eae80380000082cc59800145734eb0001340240480018428802009012000ea09a3ac7500013bb307580009a3a8750001d43ac750002efb3a758001d43ac750002efb327580013bcee75000174, 0x1702f45f23b4923008e95e3b877a391df0004ed061de0004ed0b9dc0005d0af15e0003093095e0005d08e91d0003093591d000010548780002d40d4cf351568e58a5d02258199cc2f27346308523a738c5ab1318300ed070, 0x8403f0b21a0608db0121e400002cd01a0000114f31e3000114ec9d90002d4ef95337175043e8039653c400c0baa5982d16a31092d1316d03c3f47d1e0160be07e1876090ac121cb000012e71e000011440080001a04b5878, 0x11a2398318a0ee795859362b4c08e0bb106c07d1d9dc3bc79a4024a3c8000bd6863cc0000593626c000bd35b3ca0005a9c3baa1384296610c6a0c315310e5634013d29e2006003c0b45a8c416d03c3f47d1d93c678058170, 0xae868cc309da960e29153451b506a18d29ba1c14f9e4a506a2ad9df2a66e2ea0872b1a00400c0baa5981e05a2d4138c416d03c3f47d1e01605c17c0fc2c86818236c048790000b5158618e58863866a1550853c9a044b044, 0x48e885300016ba04529cc39c00c2fcdd12c1984e82c14c204c597917196065b0560d757429856045089b1e609c79dd12262207a0408002f527cf40002f4d64f38001842985300016b5240181c0026880a8acbf069401073, 0xc83b4b68832c83ea6e9105b04d40eb7018ad3c9e9031aa290fe940102000bd48a280000610d51aa0009d903206000bd34a18a0005a986006258330813425e45c30560d754a113609cdc0530c5220204000045a444000140, 0x9c560dc09d6fc20cb24dd220b609a81d6e0315a793d206354521fd280290000030380545600113a0e040985974a3068aa910d570d4185000a7d540d151aaa6959850002d4c300313a204a99b8ba8563400c0baa0f01616a, 0xd0053c400c0078168b51882da0787e8fa3c67805817084a3f0b21a0608db0120240002d66e986006274ef9cb2a775043958d00202938c0baa5981e05a2d4190c416d1483e8671701480005add4d0054c6016a2da3e801dd5, 0x2a2574a02264ac92a150e71480004d0162f85000017a62c4d400004052216c780cd03a0b4184460cb58c55ddd08499ad8cb1b4cf81ed8341885c99d8406da15b08fc13cc2dff90d1aa0005a9c3baa1384296630c54c43958, 0xa077cc7380002c1642c80016b5240181c0026884ed4b0706180a8731595d2fc1a334a008f2185a48a36a0d431a52e6614dd0e06a14f8a4387754b308509c0904b04411a2398318a1aa1dcf28b026a4d8ad302554ec4cf9e6, 0x2544a80056fadaa30be0000e65443f0d255221aae1a82b40000b4d22a20000b80f06333c399a80fd57154a7f9e839c000160620c40054913e00c0e00134429007cf2a033e02c8431ce9e6f9a88abc290004f29f09e6f7df1, 0x14800052549a960e13f017990a28739a0038020a8a991726800000b1722e400549a960e05227e990a280b95a9e4680d0000149526a583802e9fa6428aae668e5d4e1a029fc2c8860349e6a097cadb4c94c92a2a268000016, 0x9dc1cc8104ca49488c284c001526a58382701484ae4753f564d000300207000800c74a171e102af003e70cf2380a64be0084fa6800000b20440800016c704e000577af2a28520000bc4e05205e000290d005212aa51434e3, 0x20870155d5d0040027c2a7547518d0800a9352c1c002990a280189f0982900087e2ef7cd5484310d5727c1a83400000184c148006a4d4b53ea68014f80e6409455512eeaa401000148006a4d4b07005c4e803c8e0714d4f8, 0x34a00026551208a0cd000027ca2abc04c000292a5d49070004260024fd321451044ff3d280aa90e65443f002001572a893a208000260a4003526a583813e2740181c0053225d28aae6680399a101f386790431a49f6f997c, 0x9e53e13c843a077dafa1e7000aa555d6dad80a0f2000a9a18941862000178520020986814e9a53c879c2f000006a6e7c4ee0e6aa4bb9e70001780127e396412ab28a3c800024a7fc924bd3a962158070051cb001562ab93a, 0x5387a0dea7437a0013a1621589e0051e90001785204c340a8c3129c3ce7a13a1621589e0051e700005a661e8000a76b99e74fe05d42cf41c0aacf380053a00cf24f42eea04398ac3ce79c000163ce79c005f8bd77b65a274, 0xa95488decee550aa6b90d1d1d4dc1c2939ae7ac0000bd1a6f40000b06e0dc0005e3d2a72639855475ccc28000bc79cdea9d53803e63cb93d4a144e803528a4cf2536a4a34550cee55061723d3f1e46140000bd187a80029d, 0x526431475283e07146a985000010059c538a0005a953ba821cac0bad00200605d52cc0f0161ef0b45a8768fa310590b81f00001140213bba47bc003121742e80052000603e9f828ae2a44794c2a6c204f680013a03e63837, 0x10335e9ba93102000560863515d53f09d5294b65d8034f540d5456f05159549537526090f88240000115a1f100079c2f1e901e614d2862548a8ebacc706e6a13f09d006a502b0ac3d6072901ed5533ba81a9a4f54966ecc3, 0x3e20000e038a946140005e4e87a456086226a70898000bc6144329c1029d0898ac1020013a4c596ea8c898a4510a5a71913000178c288653818951d753cea90d280f06e6a13f28313a00d4a056a5b4ac560243da072a5038, 0xa92a2151d11256a18408000bc79c4093e514549522a322603e6392b9ae0dcd429c98c6948527e13aa502b0ac30a7b4f8d205527ae775035349ea92cc351d4a0f81c51aa178000ac13aa525dd2d4f540d541d0ade7c549537, 0x99239c0054930a714004dd9749d54c0e71ce0000785e54844d519a31dca1e7251138a1493f0e79753214c113000a180b83f12a7140005e102a9007cc725644d4328507f35c4a8384fd52c1b91300027688856226001524fd, 0x13e27401d11bae171498f702a036ac55a0392de6fcf09ec0a0ea875984a3ab528fa4b4d86ba97aa61700010250a274018283aaa4c3a8f253751292a8f0ea0000791320417951a8715944406a8509414818a7e1ce714e5a75, 0x12c2344285d0cc1b98313629a509d59eb00002c2e85d0001700785e25639d42902aed35d4364925e44c06a750953f67a1854f4020702973ce000564c51ee44c00511bae3dc06cc51ce0000785e22640873d7798e4acd4285, 0x11a214c92ac0ba1998354226c5083714d7562f0000b55420a1498f2ae2792aed5b3d6a8aa992022e2582208d11d754b3085324174330b026a1383918c60c650d88da26cde0530bc220298000b552671692a941a64808bd34, 0x1af7b88155d526a8490117a4617cc919200005a688a60001780785c3ce1ceba57650a27c4e803a2375d4981501a07262cdf9e13d940028bdca865cd6314d33e5fa8e1794954a0d30b80005aaa1bdca4d510d724045ead896, 0x2b04e61120b350811eb0713c27e0f25395aeb228fa5f4d83e9eb000408b11bb9a82b2bb5213ce1f69bce752e42eb31eb0000588590b0000a0795403ce0002e05e13e27401d11a2775c0a80d4f0072628a6a9351d402a2, 0x562630600c62bc7c0c79980127c4ef1da2e31b82123a390bcc6a00013410821000008108210001443089d8042e25c40013b4047c4001743e07c0000c24bc7c0000b5baa2142208e0e42c09a9943623506a0001340586a0d4, 0x139844829bba2a1701c1bc9e13f01d0f25395aeada8fa5e1f6968d42a66b4dc5d410fa00601c1330602ea9da3e62ac2d2314a31c055800276870f980027680ced00018497ccc00016a9f84ae8112c1406a0781702f45f22f, 0xa2a6482e29daad3253f27512a5884e0ac9a8484dde1120a7acbe0aba8079d4650a07448d5552f35e724a99add00300cc0d4384768fa1c69182ac0013b4267d0000c24ce350000b553b5593f0950bc40a64a752c4484be0ac, 0x50d4567ece30e6a504aa7e02f552a783853952c55800324a142e05e156a1951649a2a4bd3a9621580613c01ca8e060001920b8178810ab98b53c06a744ea9fb00cfc9c33ca6cd58aae0e03ea7953c022839e71560002f102, 0xaba6a27e4f23760e13c9e7a0e1940000b0ca060001920b817942d760302ac8157900e0041c4f09f83c93a1e90335aeb209c15931708a9c20aa3e97d220fa0040019250a2aebc8180b93500ba7400200400018324a16bb05e, 0x272000bd139272000a99adba9a00601981a8600ed1f43e7234558000021713a54b5489d4e5cc90ca0002e05e32400429573ae82993f00dc0380c250180101954c4baa6848b0383854b4840080001b8053a4c8a9e7154ed5c, 0x4366bc00174324648000c24dc648000b50f2524a48001982142208e1604d4ca1b72725240009a02c7289c800157a049c87817c8bd27a43262524ab4312620005ae8114a730e709610ba158317b314798cc1806048c49ca4f, 0x2cc2c0d2162baa13856384706334728bf2e0fa4ce8e600002c5f8bf000b50728e500039872d751ca000229d239600022e7b3940005aa85d0225828149baa7583c0b817a2f9178c0084648f81af3e2722382f349c6dc0013b, 0x35c09829b6c72a2fcb1b6f2723e413000706de05f9782c6db20382604c0005a8ac1398448296250a1702f153ba856098680210b68605d51bc20cb504e0f25b4e58fa1cc14db639517e58db79391f23980000b0a614c000b5, 0x5522850a41945609cc224154ad770bc054b11e7a14a3891921a814553f00aabb57290a982f946898826ad014c000b52c4a142e1b72a66e2ea0872b04c0e56802103996d0c0383754b30de1065a8270792da72c7d0b0, 0x1405552105abb454908269c339d51d77374a6290a97ad15806992a04c0002f2850a4194b10ac02a486a05154fc02aaed5c139844829e7a140055205c52a48d475770a617c4156804ca5c130004fd576ae08251a5f075082, 0x350486b00531cd5d553065a95500560595195a09892aa344a80005e4fc9feae55d3504840085c546a56791c02f820a992752543487300002d2f0410009c339d51a98aea14c002850a49f80085e070194b109c158070c2e11, 0xd021e05c0bd17c331178c0084648f81d635e7c4e44705e6938db8001d6071428520e6056ba8ac54c19495000038a142927e0021789551502a2b032aa6aea1f875d5caba6a075800038a142927e04d2e80085e4ff572aecd0, 0x1606b8d51701ca7487c96e84c3e4000047e4748001aa33b0f8d500008a7b0db80016a0042e0a5d02258e60500e8738dbdd510a11046e850f2c18c515427e798943023ca8c522ba64784b8a342e28c0000592e25c0005a896, 0x16b753401531805a8b69b71f459aea9b8382554ac08781a9382d01e310914c38fc2e0c12190e52c05108fbd023e0018911f23e0004d020040000988524fe54cd69b8ba8563401555b4300cc0d42cc378b51da3e85b47d1b7, 0x1cd3cab69c01cc0005aa850a49f82f12aa2a9feaed5c00209a5d0532423ac0e05c54c196a55401382b266859c22a7082cf251d5b4be1462a775043958261a007c8c0baa37841d1a2d4138e796d04072c8fa2f46216875800, 0xd14a90730009bf3c077852a2b3f13faa34e9576ba962538a601415fa534c2b7a8f0a6001428524fc0042f026974398b10082a20340c5750e6a6429826000a142927e04d2e80085c0bc0709551524214d3fd5d9a03aebaaa3, 0xa960e0730000021702f2850a49f8134df0a63994c0eb0105454b826000a142927e0bc09a6fcf01de0a2b785c2be00429cba1d69d13d1c5093325520eb0009f84e0acc2205482a7851e126980eb00014aba8b15462b2a3d49, 0xa46a3ce056a0020000085c0bc0981fd151d69f93fcc8aaca182ca740cb3f01c0260014542909550d5e551ce19e41f54a808a698489097c4f2270566111d6000130012043993f05212aa181f83f000409524c81dd5501bd49, 0x1e77b80801c534274249a09f337e782870515deaa9d55306a28f523aa6a394bd6aa5aa3c130000bc1700082613e27401d11a2775c0aa8701a9e00e4df9e13daa4828bdc35d521d5aaa40abb9a8500a62a9d5c96ea5c3452d, 0x50e3702e0ac9bd3bc2f27a9860980028d51f40c2f000ad05dc1428a9e01700009f00200c79dee0200993c01c5342767cdd79bf3c14380d0515de6392b1ee7554c1a896e1d66128ead4a3e92d361aea5ea983f00000c4f801, 0xb81a00057314ca2806dd70ca0000189f0023cef7010038a682189d04c0fef9df5bee195438acbf009800001aea4ad451999bf5814c297a3d4d94b065000a5149aa2a4a0fc0000313e00479dee0200704e8264f00fc52073, 0x500aaeae86800027c008031e77b84e810534070130655260fe8f0689f375e7800d051314eaa800ea34c398e7aaa9e024826000a4ef729aa6f4945e28e0ea0004e8010063cc4fdee5340983283f020071450a4340188399e4, 0x1e77b84e8491ae7913c4f4a7ea04140ac9bd5c4f68f252c320bb8730d00004355c3501940002613e004018f3bdc274328885420fc0e068514290d00620e67902e05c00027c018f3bdc2767cdd79bf3c0068281df314ead71, 0xea0001309f00200c79dee086275450651ae1a0c2e471917cc3987e0d00004f8010063cc130651aea282e5ee13a1243455a2746a2a80dca5d2e549a782b41a00009f00200c798651af7b8f2068a7f5041406800027c00803, 0x13a664eaa791586806b80a0049e00100004d44c0789f00200c79dee13a2215081c4f00fc249a00b80004f8010063cef70260b81a28881550e0726fcf01de0a2b7d710ea09800075ab9574d407500007024aab4f156a639a8, 0xabf418cc9d54f22b0010590d15d4430bc0140080009f00200c79dee04d44d450430b97ceaf89d01e664ead060fc0713c0b9092700430bc00003d3caaa3812de762960d00001300f13e004018f3bdc10c2e5f3a0d44d4555f, 0x4f4aae61d4fab4370d45541780004f8010063cc6b802bdc27413548020028694c81593782f038a401727785e00000f47a7933341ab70efacf5a43985c0000713c04904c0004f8010063cef704313a09807d13514172b9df3, 0x19138c5e01cbdca20564de9de7b53d4dd986370738750ea001891761ce00007a942561ceba28752d378640000041780790213a004054de178a594a152ae62f000001a900084f8031e77b8084c807002a778ac0bc03c6b9ed, 0x2763087c075000004018f30bc680a95735441880157610c27ef700f0ca1cd400102260900e1ed0480000109f00200c79dee13a35c2f00f2042f00e0c80eb5d8a90730c444cf21ed0bc0004f8010063cc6b89d0bc00807902, 0xd00004f8031e77b84e9375449e0310e700138c692881593bd3d062000178431a000427c008031e77b84e9520c55cc9baa20482dd3c54802034a64065a600e070075a40aa86e8f51e34187b28c3062f012000008b585e000, 0xaea1a039824000178431a013e004018f3bdc10e5d8241ce03c328100383ad514e35102b2779ed4f40900000fbe77d495df750e2b2fc0eb00027c018f3bdc10c73df30d0666b013e0e75d4738000077ccccd06ada9e434059, 0xa2210d4a0c8be63905885914d580135619faa594bcb7a68aaaaed5b387754b308539254f4014f27a200601c10b45a8b68fa3c6764581876c08fd26c0f0bc0004f8010063cef704313a178d0086048a50645f33335809f573, 0x1af7cc58d600d0a5cd4536abb56ce188519039c6798a088238658da3824d4ee1de36269df20680000124a8e700070c42e80190320000452760117e0c80013a296a970d00005a89f0063cef701c9e00a04e9d59bf75c06d13, 0x1380000b08c118000010010a4a1812515a8d514798e7350a7aac8f100005a658e7000a19514e30480000089f13a00c79dee00409288d13bae0548100d0393c01405e0d0a202cd7698a4dc398f74f0008004dfbdc10e7eaa2, 0x212424000160560ac00002c98230008f9a8d514799620100370084a9bd3bc7aa7a50c05e85a901e55c47c8000040070a06d04827006e0109537a7c8f51f03e40001631c3e00001c0105454bd73aeaa545c8f500027056611, 0x2b40025dcb14fe518000024fc004b100806254406818c0212abacef0e69e68ad0a4fea4077cbbae29e8a2000a8d5168c0f31ea5882500d25400078802002a180b82b04938e740f32c402006e0121342d480f2ae247c00016, 0x2754ad444ef4f49e6b95701de47c00152ae63e4000020023c53f0f923e4a8a21462b416406e010945b8788009bd3e47ad480713225d298ae6444b716e0002b0310c92dc0000b0c91920000b1112220028ace3537572ae9a8, 0x713b045a9531c000009764f260e9d8f50154f00d1830003beb795f520020c1800ae55c0779760014c70216e0003e4011464fc004564de9de42488a79ae55c0790ef1174d54a92a0003c47c80228c9f800a7f0b2196ae00f, 0xc8644b50ed12e5b43f8f02cf0606380008a1fc3f800ca41fc3f8001340584b8970004f94cd753540027192a01b808b70f90045193f00122260d3d18ea8b4ed4d8ef10c196ae56f9d8ab54a8c718e0007c8020023d6a4015, 0x2d416c2716d6d872c7d0f072a2c0b81633486d44b9390c01800000b1883c00000b0b616c000b59c64a80127e0020370116e18f4ca8c29b10c196ae53001f3b0d51510be760a99b8ba856098680bac0816d0c02cc20c1604e, 0xcb0305835d508823b429e53cc16d8593513c07c8699f328b91bb08303e003290c11820005a8960e81406798b1786306f08310a63c3196f70025c669a75b818c000b51f2a56ba91100454eea158261a00842da181754b3083, 0x5c0027180228c9f80092baeaa289f151aa43cc9d6145374ac36d30138324c198e4f45f29d8280c00005a91f9c63c47c8024fc004639621043cc88a9b10c196ae5309d84e94ad2b11618052e8112c33ce605039c18cbc8b8, 0x9e44a80d17c19a0000b1dd2540002f8ddba85634002c1da3d87b0000049f8328151620989f15119a0000415135431c000024fc0ba7606502a2c41313e2a218c004e31f2008a306052a0ba9bd359d8a1c560c90c00000b02e, 0x4ed100cd00147a8c538a7aa30328002a55883180001e9e93cd0f0c0000139a8501568138000049f87880123f38c0f8609bc18c638f35375729813aa563343280f03e000008c71e6a6c430023ae4e26f27e19a3da8ea78, 0xe8198678023162f0c60de058734429f032463c8f92a180134d319a3e26bc4bc3f320134000045b64a80000472247c000b500454cd69b8ba821c981cad00160aa8c02fc602ea85a2d4334f985b4ac5b63a9cb36e0b5ce02d, 0x23e0005a80203ea153f00104805ea283828ca187996204e180328f1a7a3c831a95aa803701604a7002154d5ca60a30168a5d02258e61ce09a5e45c65860c5ecb3685604704f317e300955279af3111d4950cd09a0005a896, 0x2d7408a53987384b0740cc00943179171960608df2cec158317bd0ac08e0954248508f317e4aa7c4d7ba444c60c070cd01c000070398da038000047f660c0000456459c000022a66e2ea130d005546016a2da72cdbc1d, 0x2c4a153f0270c005ea2838a7a3c831865a7003c04295aa81348fe8101d5701c979cb05ed8117e3889252a8df072000bd4aa1be0008f802178734631f0324300f89af9220e40000250c0385e1cd18c7c0c90c03e26be4880e, 0x44c8f125429192000d400f004a180711f01c0000b11b0720000100128c07d4301704938c799620100e66f4ef212135470d1ae03c80f80005d4de9a8c909a0000101f50ca153f0270733b01c8001e2008a301f50c004120f3, 0xc13ca9c292ade5f31e0390703c83286301c0b7408cf19262c5e18c39a318dc95c3e0558c91d431e024950c049e954cd1711667c4d7c3f3ea5b20880e0002d7408a53987384b17917196182b06089a15811e52a8490a11e6, 0xda2700681f0373bd3d2799e4066a40d23780b4006010366814081b0000580d81b000008008f3c281b44e5150c06827797c0140a00e53b03e000010011e207c2909534aa18124b1a8d5147996201039c9d559350a8007cec, 0x2eca569a88c0006a00780d4f41c42517605a000070020021484aa85c9840abcd7811803c1687da6f3b05cd48a8d88cde6141663483689c01a9e80dcef0360000b112166000070020a4a148100f12b930460010114d879e14, 0x35003c0115335a6e2ea0872b04c0e5680210520601981a97546f0833a25a8270727065b42b9cb192db1cd82a8b43284a0f100002c4a094000114f08c900002c2b857000008b2811022000af88c51d4d4dd0efacc2300056a, 0x106744b504e0c81c9c196d70015ce58c919ce6c88069282e15d11080d20000b0c31560005a8011e66a00780250a044a9dd42b04c3400ab290302ea8de1061f8b504e0e43c4e896d70ae0ce58c90d215dcd8110002d4008f3, 0x15952079e141d4a569a9baaa2046910ab0fc1a44980c01800002681d0577741e84b07610065d510a2349303dd0a139831542504ccae8740f6e980600002c24c4980016a004799a801e008a99b8ba856098680290302ea8de]
private def sub_c_0_6 : List Nat := [0x5454a210250a06c0000c9c60080da7e01c5694d9a00220000101b4fc038008ea4fe682ae55daac6a1429443775200657754ca626f80c0000380101b4fc9feab55caba6a0079a050a510dd8012434f0a302d14c2708288c, 0x2c4020072852055e6bc07da2a1805c9a09de028070002c403404002c924bc009510315d439a99a2a1805c9a09de028070000040040700c023518798080362901ea852a231c5c80c0004083ecec07a000008111e60300d80e, 0x5364ac174fd1b83e40f800ab9574d40390000080da850a403807d1504c6800f80000203879e1400592497902af35e007d153401300880a04c2e44a87d0da07c4e63ca681801ca951c006c000ac9de1800880000592497801, 0x2da72c64c1b07a0000164925e0303028f1384140f8000a42554a01b00000b2492f00207c075150226800500e00007c0101b50a1493f00101c3cc0601507337a77a9b51f3d00700000406d428524fc004070f303807c1c826, 0x148000612661480002606914a730e70cf12c006a35480045984284411da14c63063144d460847118c08d619f31024c23800008fb44980016a798460005df71434800144ca02600000351aa40022a66e2ea130d005206016a, 0x1480029e53b14811c0009c20a0f40000100592497811a2a038064f403f4f01e847a76290142962c454aa680d3378080f800a3b471480a4000006a354800411c5c0bd17c300631f01487c455c8f08e0009da12156000ba0a4, 0x200b2492f0220284300fa8d5200700c4fd5709d01f5443e54b51d07a18038d0f08e3e01c531116292b607c2a66e2ea130395a00a40c0baa598b505b2da72c7d0c9160e6cc89b40961a89c81f0002d42d85b0003bd4856f, 0x360093f039c924bd3d4f45363cc0454501a0554b04750a05ebb54f0e6062aa10c55411c000f91ea128238000040300da7e1580f413a9650a2980f8000040300701b4fd92497801a8c07c0a8391593bd4da7a9e805400515, 0x40300701b4fc0054557508e0713c53b0502a02580018e5445c8470000080600e0369f80081f01a11e77827c02a15450b103e0000100c01c06d3f039c924bc0080d4f53d14d8479bd46300827528a28588470000040600e, 0x2a0300701b4fc03430602096a500b96e0f80205253b0c75b01c2960caa8a7a50155221aae2a00220000164925e07c3000da2a0540600e0369f80084b9901f00415108e062ba84b0000729d8281e55bc3e00003f45407815, 0x1582700506daac254080150000080728650a40807d78af20040c8b99e41f4040f30386ef0a54934036c4a9a50daa044e4ef4f20440000c0040040701503e03c0896207a3cd3c296a022995100e0000040164925e07c08d15, 0x4868bd1da1241880a3e02900001014885b1e0c19f18acbfa008d2ea4be98933a0341a84e4602900065f40e8206090d0920c4048bd1dc7c0600000880201ca18056013400280027d4f34f00f800002046a361400403943285, 0x400542a8620403c08d46c460540682901402059cde9de1f44aa7951f4cd3f17601400000811a8d5200100e50ca148100f0180340f80a9bd3bd478d22bf5c06d8f212a4e014e3ac780a40000405375054b3bbffa07412ea, 0x713c0060002ed5aa99a9502a0000100a0a49f80727f07203eae55d0020343881102aa23008f90220000100a0a49f8060019bd3bd4b28f1f25d8250150000340100e0141493fa7eab9574009a09920b700cef0220000700c, 0xabb5701c80f018a8270cf23813bc0880dc026807ca88002000060020141493f00e4fe0e4b1059376680088000040282927e01c9fc1c80faba03000d48a8d850089620b22701e8a63401b490d3c51e57c0aa8e5554ce668ef, 0x51003952011a924ad3c015000a9151d49022000008f39f6a6807000ae85383980c0000040e05201e9e279547a929e53ed6dadf7cc2189fc724e03e0f254958aba13e0140000415108e062ba8020000040100e0141493f27f, 0xa665d8a327a02a0000085201a02aebe01c729fc9c0150105440c5755322e4050000021480e1bb9f33c01c8f29e6a6aa3a781024aeba07302a0002900d004070050150189fc1309f2563ac21811a8a028000520380281c80c, 0x3660c00000d05b8054413eae60b4000010e603f1c93802a028290510700a6b993e9f33f13a02d0000071c9381dd3794b29528c188268290000040505201a00c040312a38e40c138aeb5cd4ca881dc1da77cde0202cd3ca96, 0x3820f02d16a3105b47d0b02e061cb23606fe0d43000016a1682d00016a13827000ba870cef84d001a3d4684b0002d4c304700003e7acf84e80c0005f3beb7dc1680000205405052c724e016d745103b81483032c0a400016, 0xbae27c0a80a0a57e0168430601340602d00000406dd713b51a770300223b9522a308f2c2a59a3519424258d2a835c826d24a44344268000032c03829f09a180ef8d5ab6aa826800003754270852cd2c0a98872b1a00400c0, 0x27180c31d322441941c4f30a2aa01c8510013e70386500000406dd7c724e0312a81e4a301cd5da0f42a759c00c600000d092be12c31000256666b6d614f20c0006015105381680001a0a6eb82d5115d2b993e05200006829, 0xc4028000010e24e25863913a1894606200018c384ef9bc07d4b68f2bf5c079071000a913a5490e0000008150520c00682daea4ac05052baf8e53f9380a2062ba0639f2a913a5490ca000c283854952031800002036ebe39, 0x1545c290150c40a43193805b8e41427d0a95c01caa9052000009389612d71c89d5185f0afa7a05a0000080d0a402a8b8150c5807010700aa0400f976072aa4148003320c2b007302a0002900d0140541492b05a0c03294e, 0x3175f0092b0601471caa9271442858f20220000080aa2e1481481c0229e013015a8e0e54d2a89e6044000522563ac088f31b810c1709f0220000080aa2e1481492b1d6a1c16e3905c4e06e0ee0520004f84d0860b400001, 0xc924bf1c93801003679d100709e838509adf4ef00e02520154148000020453d0e0ac43ca798385422daa3a7402200000d101e55c2b12790220000080d01545c088082a21cc0c5750140000080aa2e14806811ae95cc06073, 0x9c433c2208d11cc18ac93526cec0d399409e25c2780062413c2780016a190320000a211eea0b819e62cc603c0c463ccd1ab6f618800004312188000b50a2144002ef23c144001a8501568268000e14ec1680000200c05286, 0xbaa54cd6887d000bc6017e388168669c74ac92e3a0620002d43605100000401a86a2e11f1c938071389460955500e6812a454551804062baa1902795335a21f4002f1805f8e205a19a71d2b24b8e813c0000110b75428838, 0x1a0200c0110520e27128c12aaa01cd02548a8aa35d510a144321670c4130528cf088234473062f6628349cc26a4d8a117e388c08e0a55492738d39947561974289728f1d0920220d90a81100027641c3600027687c32800, 0xa135bc1c601c04a402a8290000040680803000c05286c924be8be39270044148f2aca9e6b602d07138a8128c544a904ad185500e677827c0380823e0409b5409d55a09f46c115d437c0880000101400d43517c724e32492f, 0xa2f8e49c00810a354a9958d004f4400ba1800f01604f2d40797c1320a2c10278000164d028800008f502780000345cd40e70100a6b102d05a00000d17acb5b14956f5500e426aa99df3d15202d00000401e39270020794f3, 0x440ba639a81ce0b53d5109e83c951275acb42ea2aaa51c0e2ad4dea313882782200013c3104f00070c310620017503c0b817a2f86604c12c300af11d3ac108349de3b872124c725e68e83100016a10821000002a5001a86, 0x3756412546a8aa78110000038e49c00a50c28e79d021e4aa151538adc9e438000002a1a8b9a8c724e05b4e2a053ed49aa2c0380a8c13ac095414c04f0009d13ad49a960e01680000200c05286c924be8be3927002006818, 0x1b83c9542a2aec48d49d180ec00000a86a2e6a00dd5904951aa2a9e0e200000d1735000f2492fc724e006a7505b3d2811e84f40e014d6c9e0aa49d55b09e00000803014a1b2492fa2f8e49c00d045318d44c705a13eaa070, 0x4f4aa45256c02200000d173514baa3545070a7a7dd2a50e09d4c01102200000d170e6372bb0b69e738a814fb1e4a4d51601c0546302123530aa6b157051c1e00000101400d435170441ce636392701c4380a305d3ce71502, 0x1e6a881109f13b7b85ba9426f91d3c18511034a9005c1494ec110000020295101150c0928be499e806c1c92f4f4aa4ccd6d0440000080a01a00c0463950c4e28be4925e08839cc609e1c43b0390f00b808824544a527a533, 0xc8f8e44e822000044050f35440880787613a2554302b02f3d02e27a02e0001100f01404479aa252991c2e0710ec2d81f87600003c1caab4f556aa7cc3350372638760006169f8281e55c4388000f93bc440270b800005011, 0x27c204002932f839abb028ac44f83c00001e0e40b8110141703b2abab46a2639e80e63b815aa9aec276772a107e1d80000f0721c54eaa4ab553cd41e89720ac4ea945274da948d151c3cab80760009d53d0710b800000938, 0x5182744a82b02e0000080a04405c0880d01e0e43b07850d92497a7538a61671d020366f4408760000587d88100000407839044276eba940f138a9b53707020550ceea8e0de639e80e63b954d63050a4ab807800039abb0e0, 0x37b4643b0220001dab6d6c0501d800001551426b7e022454c8b9a92112428f5076000005430f35440928101b1461c00000a50d924978170220b4380f303609011000002044050170441d816a7438aa8aa381c0700ea79ce2, 0x98e1e0000015281d9544f3a135bc1c6020ac0a02ad64ac4a4cdd5360f03442a800002a51545090ad59149889a6c5cc3c000adb5b0140760000040b81101403543517c924bc1102e0e09d42e1c530a1c671d02c0f3f40da94, 0x4e803c2a85c97730c3c68f5573b9511bd30b48279ce207e3c8311ea24620663d28350154005d52cc354a98872b1a00400c0078168b51882da3e8b816419c3b04080001e2754a071544a76772a81a35ca9b28e5274a0f51a8, 0x4f412c79062aed2ee619230e6792638813514a0110000140884ea9401b75c4f8110ab7baf81a59dd7c85a5f81332ed3a82d38a7a14e0550000041109d02e0282a937a8f3b81c2a89e6154000010140884ea9401b75c0b811, 0x4ea1f25d811000010bf87c000004088170444e31c89f13b2c31de3d0aa3cc052934e803e6b9ea0f0002f763e5341540000102e0440500d04427c4edd752815479aa2bdc4dcc28719c7480080a301c9e03e4f39c40fd4400f, 0xbdc0442ae400220031f63f0220000080a02e0889c4b0c738ec4f89dc7a1567728c9e61e27c54753e046abd59be0a02f95f81680280000102e0889c63913e2765863bc7a1543c4f80223cc0529401b75c315d510a16cd1060, 0x4e803c812930184ad5184b00000408938c7212e7c04b00000406938c7375c0189d13f2c0051025261480601704410e775475193cd530b12ef4242584b0017cc75999ac00880007327d5d40b8000024e31c89d9618ef1e89f, 0xa12aa08c88506654cd6e80180710e11c738c1f0198002f52503e000aa66a09d55b0f0000018f34e93b806dd709602abbcc79b04f8d429c4eb54cd28715521800000c256a8c2a800002028069389618e44e803bae0447984b, 0x439822546a1d50cfb0c000000873ab55394d2a350f3ec2a80001b75c018f39dc9d02a8600e6a8c199a53d0a701980000202806dd70f012c8109d5273881c607006aa6b4071050a76b854e3512e549536a68a3891602, 0x53012a99d310f048d4daa90e20c00000a2560c13a27802007c1cd6a55207c0000a2040344f89d00775c19dee086156bb9bf27c0301100c00027c19dee086036eb80313a0288104b0e61e14d8713c81549d060ae9534df855, 0x600cc0f8f30569d02e27598e1d8389a855354c1800000202abb902096034a8cc635131d3a0b69f738b00e02526a60b70330000040600a2040c0a8cc65426a2aaa9b4ff4081800000202abb9020960340faa19e738879293, 0x660002580a98d54ea70713c80c000001014408258955273885b2743d06a14e55803e0000080a20412c0c05212aa4e710b64e931cd429cab0060000010155dc8104b01a0c09f018c0380c2500853007c800180000302580a, 0x1e58094396e53158ab327a0600000080c03e9fc05102066a4c158180e6a8d3a830a053d02793a1307914c54d0600000080c03e0ac0c07301440825ce216ca8d3a8300661e13f84f9e8171548760660000084b01b80701900, 0xa940200004b01b3c0278f205202068a7a0100013a84b01417038d633c80a03c4f009e0000080c03e0ac051020960353f830c020cd3ad029fa0e0180000022da7d83300000405102066a4c0601f0560602580d0602da79cfb, 0x50e3707980e05c0e53c015536349548080000603980c0144082580d03e0ac1803924154c3c1170982944b04411c6a30096610a1a4e630bab60ccc63063147393a2a34ea368719c13cba14170653b82308689e8060201c29e, 0x40400f4e812c0500d0a40330080201c9e6870f2add5c154a7a9920080004b01b4ec79029ade0a0070000960341c5480040700100000202007a740973be6f279a1c3cab856e51fa3c06000018060398080a55d0a8aa3, 0x9de0200000209602aa3d49a77a28169a5992a740180000212c0500d01003e8ba740040327780ec038081c4f39c5520790190395b14980312a5b95427f5304100100000203c2580a4f34387950aae15b93d4c9556aa4d280c, 0x184093c8020973ceb90384f551e64aa109214804000096034018f20535bc1400300003401e01a0e00c0000109600c1c0089e600c0000101400825803071400814e2ad80354609d12aaa01caa94ff59b24a9825e5b816e02, 0x1e408015479e00382485215a0380000301e02a648784f44fab300e0001484aa930180000500301e4080104b07151d50852092a681c8080000040104b01400d3c8081e54fab856e0709ea714c9518aa44a80300000405003, 0x20280180f20412c1c4e20180544e8180329eab3570530a3a988150004be64e494fe0640001697c0600000101400c079020960e27100c00552c06a935184ac18d5f0e60714c5480949d74507825f3b93fe4902a00005003, 0x740280009da374693f9235535c285a9227d5a0050000042b004000004588018000020340504b00400c079020113ce7154b1e40300756c518aa04e8390329fd54a75a1759a77a98c045b80100000212c0703802b3cc07000, 0x98b2dd5200a5475debca9801aa4c4ed1aa669fc91aa9ae142d4913ead0028000030035e6bba982560e9462a913b46a99d704fea4a8bd0bad005c0680000400404003a955214ecc55492dd4dce2a0040943d77014a4d4612b, 0xd0056caa82f210138601c13305982d16a34862122a3130e5b47eb6001a6dcf01724b0038118d9815045908972988d40a81965b285348190002d41d8190002d4230150002d41a00e000114f900d0000040154aa913894da9d, 0xabaaa01d4ee05c0f49181900000401ce2032a4d4610207403c0c800002008018f201552aa44e21054680c83a2460600c8000020080400310427554039abb572ab00fa2ea7262aa3aeea62999d80bf7581015335a6e2ea087, 0x544062b70762467001e882ab7576822930c44e83edd52cc216969c92a66b443e80100b68601c11a87085905a2d47d0e31ef48b1c47d17d161100d481f000008079025262080c123030000018020383c80554803218e62a9c, 0xacd4bc8582b0000584902b000004012a29c4a4ebcd5654618a628845394bc14800004a88414b7526a72ab52f0c4726ea96610a54cd6887d002016d0c0382350e10b20b45a8fa1c63de916388fa2fa2c2201a904600001802, 0x2d42802300000c040010383c80554aa913880caa203ea315409d07355a8b93124a4640c80000200c012a29c41d80c01f0460a44ed33056a62bbd66546a3e62d2f53807c0000100602001102af35e28baa324b31415a9c, 0x16a1e41680000200c014e25302995261505266491d60a664f836d041380a40000800200e7128c5502741cd17262496b85d41702f45f0cc03425867ab1318300631920855a01198f35e888b79b69344e4148290005d020829, 0x64245250c9d4b404c00570ad006816800007753401531805a8b68fa09c5606f166370728d6a9827c0b4183836de0c4b013ca56c11b6bcf07c04c360331e9104098001844581980016a1c8188000103945f9707d267418000, 0xaef5e6aa92b530a725be160520e9462a813b46a99839ab817cec5172a66b4dc5d410e56340108bac0816d0c0382660b3083058690b51da2da04c169433007cc2d18848a8c4c3c706c08951a98101d0fc0f0fd1d278213af8, 0x5a0000b12c05a0000400a072480148b1052000040030040281caa8a95520900a650f55495a800752df0b02905200000803004072a54e20c629949aa210546c91819000008018010100707900aa955227101914ca9151cc9, 0x32408318a698b5d9512800e60ea6380a000004010080060707900a0274001caa89c40641482d5300c14986214d7554384eaaa524d455303200001082a6648c18000006020014c90ed5dc58d660e6a4c16d531046a147d2f, 0x238e44ecee518028000019c40289c011c722767728c01400001801004072a55489c43c80505212a04c0628c53a1dab72aa3d00e9515ee20427e8003d05648c0500002d32809800002008040031e4072a500a0274001caa8, 0x380280000800400c008382712c008e391e62740e29354c29aba8b15473e00e000006004010080153cc1c138c72274088f30380166a01915e1582a01c000004018029a804479938c7240abccf8546064000010140e09c4b0, 0x740440000a002008040032712c008e39a8b51c4ecee51807002cd4032a8c578569ae1513c005000004010030144e31c89d9600467728c9ed51ea280c52629951d75256a609f15f552a369052b5484eaa981c000004054f3, 0x801801014020530520235170a06d13827c218ebbe666411288a2e09c0b8100d01780c8000040140180a0022982901138b51c24aa420555a8029a0220000100101000c530525475e495aa45109e2a55179c609c96a9a, 0xbe61d80c902af207289aa727d5200855faac3c94d8d000c57e5ba8fa414883a8dd052258678be17808eea84411c32c3213532869dbb8060001d4a9dd4d005209e8c02d45b4649d983e0a40000a00201424902aad4005181c, 0x225f147d20a441d4148dd0982585f30560c5ecc506904606422161250711811e5492dbc0e0df056044000c21140ac002d4136070000b50f60640001620c044000080020080500300a14853011a8b8503689c13e10c110eb, 0xa02abb0e0ac84f8794f00320000100800a00403027a2e04662d7650355aaea9450d4c28993e1c0aaa87506518044000080040040500500609e8b80f00ca22bcd78aaca0409cb70920993fa955475204f9a1a273ac6b871, 0x2194b5470f60be0f6902a29dca302002b0000040180601f45d4351304ea30afd0e3a0aaaadd2f27417e968270000040500300b45d4351313e03e775065442dd555201ed4bc138000100040528113345e71d45204a880e000, 0x4e4081593eaa24ea9687da5eaaa8728c1e55b81380001400802801a273c01e8f2a1caa94752f056000040050020080557698a0441387350044eadd2f0573c0794f3ad2a381e89f9ec286f7027000014018020140189f13a, 0x1805a8b68fa1617542707d19a560160832cc6b4bf2da2106e276ce20782a8ce2057f240db686402537e900c527c11d5102d218ddaa2830364828c6a158960c00017a9380c000004b4c0b4000b502404800002002016bb4c5, 0x5ca3581dbf17d63c00a0005a83841d80001513a2681d0700005a81d03a00005008a8a2c2a39a90661a9bf0341e0674b80330002686c0340002d430833000008018080020280280698a07013d36a6f5d94c9130bf75340153, 0x9c20cb3014280674b80f06d83a55d3a92e44b8a5af81220500000a006014040022cd514585473529e0d927dbaa16cb684e106b68ca963028674b80f06d83a5ccba92e44b8a5af81220500000aa8f5142d8c00680501c21d, 0x37072843ced0faa1a770401e404838d200b03b42d0f03105c00900000600804001baa16c270832cc300198140700b41d8c514e0f9c338140a2fc093f9024000025a407c000bd368076000bd34c070000018080057542d8b0, 0xbdc0700000a00a0080180f9e144c7903d2bea3c0a000004004034c503804413ce2a6f3b69b07d50c27c1802b024a6af70120000040100501400e9bd76a6ca649f10c51c44c2fdd4d0054c6016a2da3e8ac02c10659aea908, 0x7a27ef729aa00a8d53810024000040020020140880698b5d80c81252840abcd175020509f01c1e559885a8d13f3baf729aa0001d5381fa9001c0000100602001576032048032942040509f00f0233ccaf90b51a27e7729a, 0xda40abce14546a567081c0000280400700d516a38565475e40c80000a0040180200e044032942055e6bc00f0243c8144f32bf5bd4783d13e686f729a0240000180a00400403294af15e4810070233c09f56651a1da9ca8f, 0x530a5d4b534022000032a107e0440000100ca4d50ce200e0000400100c044038120320704f81fbdd3cd54018510a8a71806000014008039e63ca71102af2062802785475200c0005357b80f8000040640900700c2701e824, 0xec05c0a13eabe3ca79d71534a3c824b750205000008014014588179bf3c14c2971e54d2b8a8f02e0000400a0037ba8b8b102f37e7ea981af3881ca9a02400000803014022f704300ca228b8110443aef98b102e6666f868, 0xec01abbd5f1e53ce8729a0303904e0530db8500c000010008050010060154d104502a6c134b7a41489470dd9d61d4148be12c33c2208e17975411935196190ca1a76ee0600000a27d37d4c297a6c05c0000300a00401008, 0x724acf229b04c34809000002028010070a53894d0a602227c4e06dc298570b03d00c03e8bceb0a61653fa95a615548229c27d3c86981a024000018080237b8218060443aef99990240500b8b10300440000300a0040100a, 0xe2980889f1381b70a052c2b8580c51701e0494d062a004953c54a03200001008002148532875004ac0a039aaaa69442a4a04060000033c8a6c130d20280000100101000c0385214c0444f89c0db8530ae169c4a6809287, 0x20280100800603ea3a7807545ea2a814feaa662d13546a22bbd6a27c9f6b40110000040100a00c01c530110a427c4e03d0db8530ae1602406007d170281640cd5d0a75714e1042753c94c13ea560686980700000800803, 0xaee0513faa9a275a89f27dad0060000020060140557700f51d3c03aa8b5769829c51b2deb515f0343c869cf027c0500000a00400c0080f00f51d3c03aa2f514032935182982c95fa1ca8d46aa90355deaa9baade70009000, 0x3640440000101400c0400f00f51d3c03a024aa28727dade57d46811a2f514032a35115deaa9ba3800500000a00401c0880fa8f51409018abb4c14e29498a051518120000040500200604807807a8e9e01d517a8a2982caa3, 0xb4078c40fc1fa5c1821e01e0be1b60510240000500200200c07807a8e9e01d0060220495415fa1ca353ed6f02829949ceba6c17ca99ad37175043e802401616d0c03825f8c05d52cc168b50cd3e6944b6c751f461058444, 0x9e15989d13eaa60440000a00601400d1701e17d4cdd4aa64ea78121a263cab411c0300000080500603275852a2e03d4301ba274d82f95821020c0905805e57c0a000007753401531805a8b68fa1617542d84e2cc560439b8, 0xa8a3c9464f0a6d4d1468d2ae09f40a2a8072a7662aa352d5deb413e030000050029e004403d4502606d4e878acc4f80a0000040200080300a02803d47a8a01807d174f00e808813018a7140cebab2052aa818a6ca34af8f2, 0x2da3e85819cbaa138ac03c3707056d0075520e46414f3c73b48e4f608e049bb2482f058e048190000280180200f51d3c03a023514030182bea369b522018a4d548a6a5aa8d521a8aaa0600000501400c01007a8e9e01d011, 0xad00300000800202801805ba859808e802a6300b516d1f42c0ce5d509c5601e0833707056d10800f51d3c03a00c57d468190a4030ad80d9da4727b047024dd92a1781b2030000030100040500551b750b3011d0054c6016a, 0x4f00e80600d2bea369b9ba5262c4060000140140180801801ea3a780740447928ca6ea34690145501369700d0000140500200606003d474f00e808d4500c17cac108106030794f00240bc290a6354aa01caa91a55c15227d, 0xa8aa340bcc51320e4065475387a08987300c03549ced0f045c904f62d00600000a0100094680d01804403d47a8a019518561ef31ebb81335005d54d5302e0000500201801ea3d4514c4ad5180d0000280180802201ea3806, 0xd4dcdd293162060000010040200500300a01806a9301804403d47a8aa367681798aa704c9e8072061430890b13d8a99b8ba821cac680181754b316a0b45b40f1881f45c0581641f80498212702e0000100801400408807, 0xa8e044060289e00354a13e0f0a7662aa398e0dc238064fe084b5dd52cc214a9958395a00a790e09cb686003c1c41e8b538e2da064f18203526701a1400ce58c743970320005a8770320000300d5260629b0d103000004011, 0xba0600000a0060140601100f51ea28170e20500c29c53a7a01caa802e0000500201005c0a00c02201ea3d4598a04d51aa898e1340c00000a0040187101b442b8d720500614a5660320500a0000040280180101001403d45, 0x1400803d45a8e030030133d0a70030000140140180200201c0bcee01a0194983d0ed4e47901451f3b5435360514e80602e02351d3f83922e4804289611ac180c0190345089b14d756018000b50dc068000b50cc064000b5, 0x11cc18c504e0d27300c30b26a4d887af33ca738ba813d0a52db090d02874d182e407805c17128106db00a00000e4fceda3c81605c002d411e050000b506c04c000a224c0440000613a0340000612a0300000600420803800, 0x16a010020001340100200000964c0200016a1200c800010130348a53987386789610a0442208d11da158318a26a2309b14a5e6795182442ea52ce99e281805c0000c0100340183920445c905d510a1305289619e0442208d, 0x19e1a4e601839c05c5c0bd17c3303598b318300631503ac108c7809390bdc7f2af0320100d321026bf49b14a75e06c0f01700002c0f01e000c480f01e0006786201c03c000c99fe176f780e0000168180d80016a2800d000, 0x160000bdd4d0054c6016a2da3e8581662b06e07e14555c5c80c03864461c8c0195f6d048781a0000200b9533700601c0d6ba859b400c02d45b47d0b03385601e20422a064005d4d006e0168a70760600000a00613052896, 0x6d807c0000d0100140180a00c05eea6802a6300b51b8034be4f02f860849cb316d1f42c0ce1a9baa138ac03c10ea186b0180320e1a781d016b6184be22c80550b32101cd00c40935454668d01e0300005a96903c00005a08, 0xbaa598b516d1f42c00d2f93c05c80c2b55ca0d40f81d18a0b40ab5730e461930140000140180801405eea6802a6300b51b8034be4f02f860849cb316d1f42c0ce1a9baa138ac03c5b0c24b2015642461a1a0442913023851, 0x642074073606869210000b7bc5e0b1c090280000b958ba859b401535b46e00d3041fe2c06016a5f2780b9018baa70416815612d5c0e83569ead40c81500061c8c3260300000680300a0e40a07002e54cdc5d42b1a00601c1, 0x3e80640f820032000bd48e0400009d81f03e002bd10103e000610320320000100600e0200600300a0e40a0a62229e00801703454cdc5d42b1a00a7908608b68601c1baa5981e0831fe5a85816d5f2670f19e02e40600a8c5, 0x2951d4d4f31e4aa09182e9e011cc583c10607c4b18c04663cb799a6ec080001531805a8b68fa03e0000500c00e0140180d0020e40a5475353cc792a82460ba7804738a2b86784e2a66b4dc5d42b1a00840c01a80f041b6c, 0x9c6aa547876026000040030180140080a072052a3a9a9e63c95456e0ec06410179171a0182b063140442208e0982944b1365e67949a8693985d4099ce296d87429d33dc8c12815781a0440000a0180040280701a00c0c839, 0x2c0780e0000300500501000c0301109204d4dd45a3205c0d0152a66e2ea158d0007d820c5181754b303c16049c0e96a09c6a4ce2d85f2590f01725f0c840c01e01cd0e8d00b120859f100b0000340280c00e00d3f871, 0x36010003120380540000f0020340700300a028d6dd42b04208e1431063c8094f002400002803016004038f205143ab7a8e0280000280a01c00c0895f1e53c2b827dacd5a09f0130000080680f0b2a18088000160068b80f, 0x9e0a8e62a9cab74bc9d28faa75889f018000046bbd7953005c0000f01a0313f815000010035330280000500702603c0080d00605278123024258679681702f45f0cc316630600c63ac108c78093906697b8fe55e01078015, 0x1c00d3c01a00001005ce10340000c81300ea3c0c80003206ab7819000060028f20340000c003050064000040280400c0000140040580301c0300a8119e13ae70a7802e06008556208a600800001402c0100702605408ce1, 0xc0140180e01257c795704fb51d3c51aa3359ab42970360000300a01e0340580101c01401d474f00ea8d5190242586785f2d13ac5c0bd17c330c598c180318eb04210663c04982390840b79a65eef7c7f0ce55e0240001a]
private def sub_c_0_7 : List Nat := [0x1bc13832031700db9c18ce02c06c883a2282024000b50ae06c0057a252058000160de0400001604a0280000301c01c098100be48c090090000280700c02a00801805a8b51d3c03a01257d5455d5393140d8715480080000a, 0xc0269980700c0000080b00a01c0181301c17c09076246a387950e00e0000600d00603802815022008038060260200080f016024790289e743ab7a9a51ca3eaed5caad3acdd00a020a840b87eaa26e2ea158210746ea883, 0x2de0780001a0303780c0000060384181d0000600d01c0380005a87403800008015ab80680001002b5740c00000e0300129a020000070030460280000600403c0380d2ca0240001a03000c029e700e0000c81a00d48803000, 0x140400500003200c0807e02000008007004a8408000012028050000260480500012c33c0480a0382e0c598c03a060c781e02ade004800022068d80150000640a811aa204400019020010dd01900004008815aac04000003, 0x22048058137060040001003a04c0000b02602c0000309c04c000100300480000b0220440001a0220c408800009754058000137500200001404000801000004e88010000040a017002000020010173ac0080001256008000, 0x24a980c0000240580b00000803948016000018090140280000d0fe0280000100602c028136d800c000050140140000c01a0580500002202c09013006db80280001200c0180000a038019080060000080a03600400001, 0x1a76802000002010028070020000302a00e0000488700a00004804394010000093700100000a016014008047360040000401201c0200000401c648070000380216d008000060092d40380000c0083000600001201340004, 0x8020060404a001000004028020040000780801a328010000020100380200d1bc008000120180300001e034cc00600002401002000008030d4004000049ad0120000600700e000010063e801c0000c0080100000f]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 2714 100 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 104096 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 104096 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 104096 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
