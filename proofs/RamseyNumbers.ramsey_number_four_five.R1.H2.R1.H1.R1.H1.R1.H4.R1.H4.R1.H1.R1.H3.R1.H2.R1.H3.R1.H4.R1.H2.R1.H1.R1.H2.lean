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
private def cube_s : List (Nat × Bool) := [(43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 104096) = true := by decide
private def sub_pt_0 : List Nat := [0x5d471000594710005547100007c163, 0x558710005187100055671000516710, 0x5e47100056471000560710005d8710, 0x49481000568710005a671000526710, 0x4968100059481000554810004d4810, 0x4d88100049881000596810004d6810, 0x5da810005d88100059881000558810, 0x5de810004de810005dc8100059c810, 0x5e481000564810005a0810004a0810, 0x49491000568810005a681000526810, 0x5d49100059491000554910004d4910, 0x5189100049891000516910004d6910, 0x5649100055c910004da910005d8910, 0x568910005a691000526910005e4910, 0x55aa100051aa10004daa100049aa10, 0x55ea100051ea100049ea10005daa10, 0x5a6a1000526a10005e4a1000564a10, 0x51cb10004dcb100049cb1000568a10, 0x4a0b10005dcb100059cb100055cb10, 0x5a0b1000560b1000520b10004e0b10, 0x5a6b1000526b10005e4b1000564b10, 0x55ec100051ec100049ec1000568b10, 0x4e0c10004a0c10005dec100059ec10, 0x526c10005e4c1000564c1000520c10, 0x51cd100049cd1000568c10005a6c10, 0x520d10004e0d10004a0d100055cd10, 0x526d10005e4d1000564d1000560d10, 0x55ee100051ee1000568d10005a6d10, 0x526e10005e4e1000564e100059ee10, 0x5e4f1000564f1000568e10005a6e10, 0x56501000568f10005a6f1000526f10, 0x569010005a701000527010005e5010, 0x49661800594618004d461800494618, 0x4d86180049861800596618004d6618, 0x49a618005d86180059861800518618, 0x5da6180059a6180055a618004da618, 0x5dc6180059c6180051c6180049c618, 0x4e0618004a0618005de6180049e618, 0x526618005e461800564618005a0618, 0x594818004d481800568618005a6618, 0x4d881800498818004d681800496818, 0x5e481800564818004e0818005d8818, 0x4d491800568818005a681800526818, 0x518918004d891800498918004d6918, 0x5e491800564918004dc91800598918, 0x4daa1800568918005a691800526918, 0x59ea180055ea18005daa180059aa18, 0x526a18005e4a1800564a18005dea18, 0x51cb18004dcb1800568a18005a6a18, 0x4e0b18004a0b180059cb180055cb18, 0x5e4b1800564b18005a0b1800520b18, 0x59ec1800568b18005a6b1800526b18, 0x5e4c1800564c1800520c18005dec18, 0x51cd1800568c18005a6c1800526c18, 0x526d18005e4d1800564d180059cd18, 0x564e180055ee1800568d18005a6d18, 0x568e18005a6e1800526e18005e4e18, 0x5a6f1800526f18005e4f1800564f18, 0x527018005e50180056501800568f18, 0x55452000514520004d4520005a7018, 0x55a520005185200045852000456520, 0x5a2520004a0520004605200045c520, 0x5685200052652000564520005e2520, 0x458720005167200045672000554720, 0x5e2720005a2720004607200045c720, 0x5a672000526720005e472000564720, 0x456920004d49200049492000568720, 0x5a29200045c9200045892000556920, 0x526920005e492000564920005e2920, 0x55aa200051aa2000568920005a6920, 0x564a200055ea200051ea200049ea20, 0x45cb2000568a2000526a20005e4a20, 0x4e0b20004a0b2000460b200055cb20, 0x526b2000564b20005e2b20005a2b20, 0x520c2000460c200045ec2000568b20, 0x526c2000564c20005e2c20005a2c20, 0x51cd200049cd200045cd2000568c20, 0x564d2000560d2000520d200055cd20, 0x5a2e200045ee2000568d2000526d20, 0x5a2f2000568e2000526e2000564e20, 0x565020005a302000568f2000564f20, 0x554628004d46280056902000527020, 0x5d662800516628005d462800594628, 0x59a6280051a628005d862800598628, 0x5206280055e6280059c6280051c628, 0x5e2628005a2628005e0628005a0628, 0x5a662800526628005e462800564628, 0x556828004d68280059482800568628, 0x4dc8280045c8280049882800458828, 0x5e2828005a28280056082800460828, 0x5a682800526828005e482800564828, 0x5a6a2800526a28005e4a2800568828, 0x5a2b28005e0b2800460b280045cb28, 0x5a6b2800526b2800564b28005e2b28, 0x564c28005e2c28005a2c2800460c28, 0x5a2d28005a6c2800526c28005e4c28, 0x5a2e28005a6d28005e4d28005e2d28, 0x5a2f2800568e2800526e28005e2e28, 0x527028005e3028005a3028005e2f28, 0x516730005d473000594730005a7028, 0x51c730005d87300055873000518730, 0x5a273000560730005207300055c730, 0x526730005e473000564730005e2730, 0x4daa300049aa3000568730005a6730, 0x51ea300049ea30005daa300051aa30, 0x5e4a3000564a30005dea300059ea30, 0x49cb3000568a30005a6a3000526a30, 0x59cb300055cb300051cb30004dcb30, 0x5e0b3000560b30004e0b30004a0b30, 0x5a6b3000526b30005e4b3000564b30, 0x4a0c300055ec300051ec3000568b30, 0x5e4c3000564c30005a0c30004e0c30, 0x51cd3000568c30005a6c3000526c30, 0x5e4d3000564d30004a0d30005dcd30, 0x49ee3000568d30005a6d3000526d30, 0x526e30005e4e3000564e300051ee30, 0x5e4f3000564f3000568e30005a6e30, 0x5e50300056503000568f3000526f30, 0x59aa3800569030005a703000527030, 0x5dcb380055cb38005a6a38005e4a38, 0x5e2b38005a2b3800560b38004e0b38, 0x5e4c38005e2c38005a2c3800460c38, 0x5e2e38005a2e38005e2d38005a2d38, 0x5e3038005a3038005e2f38005a2f38, 0x5daa400049aa40005a7038005e5038, 0x526a40005e4a4000564a40005dea40, 0x4dcb400049cb400045cb40005a6a40, 0x460b40005dcb400059cb400055cb40, 0x5e0b40005a0b4000560b40004e0b40, 0x5e4b4000564b40005e2b40005a2b40, 0x45ec4000568b40005a6b4000526b40, 0x5a2c4000560c4000460c40004dec40, 0x526c40005e4c4000564c40005e2c40, 0x5e2d40005a2d4000460d40005a6c40, 0x5a6d4000526d40005e4d4000564d40, 0x5e4e4000564e40005e2e40005a2e40, 0x564f40005e2f40005a2f4000526e40, 0x565040005e3040005a3040005e4f40, 0x526a48005e4a4800564a48005e5040, 0x5a2b48004a0b480051cb48005a6a48, 0x460c48005a6b4800564b48005e2b48, 0x5a6c4800564c48005e2c48005a2c48, 0x5e4d48005e2d48005a2d48004a0d48, 0x564e48005e2e48005a2e4800526d48, 0x5a3048005e2f48005a2f48005a6e48, 0x5a7048005e504800565048005e3048, 0x5a6d5000526d50005e4d5000564d50, 0x526f50005e4f5000564f5000568d50, 0x5e2e58005a2e5800568f50005a6f50, 0x5a6e5800526e58005e4e5800564e58, 0x565058005e3058005a305800568e58, 0x569058005a705800527058005e5058, 0x5e4f6000564f60005e2f60005a2f60, 0x5a306000568f60005a6f6000526f60, 0x527060005e506000565060005e3060, 0x5e2e68005a2e6800569060005a7060, 0x5a6e6800526e68005e4e6800564e68, 0x565068005e3068005a306800568e68, 0x569068005a706800527068005e5068, 0x5e4f7000564f70005e2f70005a2f70, 0xa1062010890620100568f70005a6f70, 0x9146201089462010b9062010b106201, 0x9c46201094462010b9462010b146201, 0xb188201091882010ac462010a446201, 0xb5482010bcc82010b4882010b988201, 0xb50a2010bcca2010b48a2010bd88201, 0xbd8a2010bd4a2010b54a2010bd0a201, 0xac4c2010a44c20109c4c2010944c201, 0xbda82010ace22010a4a220109ca2201, 0xb5083010bcc83010b4883010bdaa201, 0x91ca3010bd883010b5483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xb50a3010bcca3010b48a3010b9ca301, 0xbd8a3010bd4a3010b54a3010bd0a301, 0xac4e3010a44e30109c4e3010944e301, 0xbd4e3010bd0e3010bcce3010b48e301, 0xbda83010ace23010a4a230109ca2301, 0xa20c40109a0c4010920c4010bdaa301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xb54c4010bd0c4010b50c4010bccc401, 0xb4904010a4904010bd8c4010bd4c401, 0xb5504010bd104010b5104010bcd0401, 0xbd664010b5244010bd904010bd50401, 0x9a4e5010924e5010bdaa4010bda8401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010b48e5010a48e50109c8e501, 0xbd8e5010b54e5010bd0e5010bcce501, 0xacd25010b4925010a49250109c92501, 0xb5525010bd125010b5125010bcd2501, 0xbda85010bd665010b5245010bd92501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0x9c52601094526010bd506010bd10601, 0xb49260109c926010ac526010a452601, 0xbd126010b5126010bcd26010acd2601, 0xa4a260109ca26010bd526010b552601, 0xbda86010bd666010b5246010ace2601, 0x9a507010925070108a507010bdaa601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109c50701, 0xbcd07010acd07010b4907010a490701, 0xbd507010b5507010bd107010b510701, 0xacd27010a49270109c927010bd90701, 0xa4a270109ca27010b5527010b512701, 0xbda87010bd667010b5247010ace2701, 0x9c928010a45280109c528010bdaa701, 0xbcd28010acd28010b4928010a492801, 0xbd528010b5528010bd128010b512801, 0xb5248010ace28010a4a280109ca2801, 0x9ca29010bdaa8010bda88010bd66801, 0xbd669010b5249010ace29010a4a2901, 0x628831105a883110bdaa9010bda8901, 0x6ac8311062c83110828831107288311, 0x83883110730831106b0831107ac8311, 0x828a3110728a3110628a31105a8a311, 0x6b0a31107aca31106aca311062ca311, 0x8ad4311062d43110838a3110730a311, 0x8b943110839431108b1431107314311, 0x8b5631107b5631106b1631108c14311, 0x628c41105a8c41108b5831108bd6311, 0x6acc411062cc4110828c4110728c411, 0x7b4c4110730c41106b0c41107acc411, 0xbad4411062d4411083cc4110838c411, 0x9394411083944110bb1441107314411, 0x6b164110bc144110b4144110b394411, 0x9b5641107b564110bb1641109316411, 0x93984110b3584110bbd64110b356411, 0xb3da411093da4110bb984110b398411, 0xbd9c4110bc1c4110b41c41109c1c411, 0x62d45110bc1e4110b41e4110941e411, 0x9394511083945110bb145110bad4511, 0xbb165110931651106b165110bc14511, 0x9b985110ab5651109b5651107b56511, 0xbc1c51109c1c5110b3da511093da511, 0x731461108ad4611062d46110ac1e511, 0x8c1461108b946110839461108b14611, 0x8bd661108b5661107b5661106b16611, 0xbad4419062d441908c1e61108b58611, 0xb394419093944190839441907314419, 0xb31641909b1641906b1641909414419, 0xbbd641909b5641907b564190bb16419, 0x9b984190bb584190b35841909b58419, 0x93da4190b4984190bb984190b398419, 0xbcdc4190bc1c4190b41c41909bda419, 0x728e5190628e51905a8e5190b41e419, 0x730e51907ace519062ce5190828e519, 0xa31451907314519062d451907b4e519, 0xa4145190ab945190a39451908394519, 0xb3165190a31651906b165190ac14519, 0xb3d65190b3565190a35651907b56519, 0xb3da51909b985190b3585190a358519, 0xac147190ab947190bc1c5190b41c519, 0xa3da71909bd67190a3567190bd14719, 0x8290621072906210629062105a90621, 0x731062106b1062107ad0621062d0621, 0xb2d4621062d4621083d062107b50621, 0xb394621093946210839462107314621, 0x7b566210b31662109b1662106b16621, 0x9b5862109bd66210b35662109b56621, 0x9bda6210bb9862109b9862109398621, 0xb314821062d48210b41e62109c1e621, 0xbb168210b31682109b168210b414821, 0xbb988210b3988210b35882109b56821, 0xbc1e8210bc1c8210b3da82109bda821, 0x62d2729082927290729272906292729, 0x731272906b1272907ad272906ad2729, 0x7314729062d4729083d272908392729, 0xa4147290a394729083947290bb14729, 0x939872907b5672906b167290ac14729, 0xab149290a31492907314929062d4929, 0xac149290ab949290a39492908394929, 0xac1c92909c1c9290ab989290ab58929, 0x8292831072928310629283105a92831, 0x7b528310731283106b12831062d2831, 0x731483108ad4831062d483108392831, 0xa39483108b948310839483108b14831, 0x6b168310ac148310a41483108c14831, 0xa35683108b5683107b568310a316831, 0xa3588310a3d683108bd68310ab56831, 0x8ad49310bc1e8310a45c8310a398831, 0xb4149310b394931083949310b314931, 0x9bd69310935693106b169310a454931, 0xb49a9310ac5a93109bda93109b98931, 0x62d2839082928390729283905a92839, 0x83928390ab5283907b5283907312839, 0xa394839083948390a31483907314839, 0xa3d683907b5683906b168390a414839, 0xac1e8390bc1c8390bb9883909b98839, 0xab949390a3949390839493907314939, 0xac1c9390acda93909b989390b414939, 0x7314941062d49410ace093909c1e939, 0xa4149410ab949410a39494108394941, 0xab989410a35694106b169410ac14941, 0x390820ac1e9410ac1c9410abda941, 0x69082000610820005108200041082, 0x3a1020005b8820005388200043882, 0x621020005a1020005210200042102, 0x5b90200053902000439020006a102, 0x659020006d1020006510200064102, 0x53202000432020003b2020006d902, 0x43a020006b202000632020005b202, 0x65202000642020005ba0200053a02, 0x6e2020006da0200065a020006d202, 0x643020005bb0200053b0200043b02, 0x6db0200065b020006d30200065302, 0x6e502000543820004c3820006e302, 0x5190a0004990a0004190a0006e582, 0x4c10a0006990a0006190a0005990a, 0x6510a0006c90a0005c90a0006410a, 0x6e10a0006d90a0006590a0006d10a, 0x5298a0004a98a0004298a0003a98a, 0x4398a0006a98a0006298a0005a98a, 0x4c18a0005b98a0005398a0004b98a, 0x6c98a0005c98a0006418a0005418a, 0x6d98a0006598a0006d18a0006518a, 0x53a8a0004ba8a00043a8a0006e18a, 0x6428a0005428a0004c28a0005ba8a, 0x6d28a0006528a0006ca8a0005ca8a, 0x4c38a0006e28a0006da8a00065a8a, 0x6dc8a0006540a0005cb8a0005438a, 0x4b992000439920006e58a0006e50a, 0x541920004c1920005b99200053992, 0x651920006c9920005c99200064192, 0x6e1920006d992000659920006d192, 0x5ca1200064212000542120004c212, 0x6da1200065a120006d2120006ca12, 0x5cb92000543920004c3920006e212, 0x6e5920006e5120006dc9200065412, 0x5ba9a00053a9a0004ba9a00043a9a, 0x5ca9a0006429a0005429a0004c29a, 0x65a9a0006d29a0006529a0006ca9a, 0x5439a0004c39a0006e29a0006da9a, 0x6e51a0006dc9a0006541a0005cb9a, 0x64322000543220004c3220006e59a, 0x6d322000653220006cb220005cb22, 0x4c3a20006e3220006db2200065b22, 0x6dca2000654220005cba2000543a2, 0x4bb2a00043b2a0006e5a20006e522, 0x5432a0004c32a0005bb2a00053b2a, 0x6532a0006cb2a0005cb2a0006432a, 0x6e32a0006db2a00065b2a0006d32a, 0x6542a0005cbaa000543aa0004c3aa, 0x4c3b20006e5aa0006e52a0006dcaa, 0x6dcb2000654320005cbb2000543b2, 0x124000001140006e5b20006e532, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1c4000001b4000001ac000001a4, 0x1f4000001dc000001d4000001cc, 0x8bc000008ac0000089400000204, 0x91400000904000008f4000008dc, 0xcec00000cd40000092c0000091c, 0xd2c00000d1400000cfc00000cf4, 0xd8400000d7c00000d6400000d44, 0xf1c00000f1400000f0c00000ef4, 0xf6400000f4c00000f3400000f2c, 0xff400000fa400000f9c00000f84, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10dc000010c4000010b4000010a4, 0x111c0000110c00001104000010e4, 0x113c000011340000112c00001124, 0x11640000115c0000114c00001144, 0x121c000012140000117c00001174, 0x1244000012340000122c00001224, 0x1274000012640000125c0000124c, 0x144c0000143c0000143400001324, 0x166c000016640000165c00001654, 0x169c0000168c0000168400001674, 0x18840000187c0000187400001764, 0x18ac000018a4000018940000188c, 0x18ec000018dc000018cc000018bc, 0x19bc000019a40000199400001984, 0x19ec000019e4000019dc000019cc, 0x1aa400001a9c00001a94000019fc, 0x1ac400001abc00001ab400001aac, 0x1af400001ae400001adc00001acc, 0x1ccc00001cc400001cbc00001ba4, 0x1cfc00001cec00001ce400001cd4, 0x1dd400001dc400001d1400001d04, 0x15e00001df400001de4]
private def sub_c_0_0 : List Nat := [0xae6ceabad69166b0d47034542a8ab5038676ce800567bfe2a412a8dad4002b3dff5175dab4800506a1eb456bad000141a87ad15aab4000acf7feb4569ad0002b3dffad15a000567bfea1d43800acf7fd41a830017feb3d67, 0x66e56c826005ecbe0ad1685978040028350e3e0b395c59580000568add5c2b7800bff59d46a9f1395b4005ffaced31a73085f95aeb8d73aeb5a459ac351c0d150aa2ad40e19db080015a2b656dadf5ac005ffaced31a7571, 0xbff59d43a836755ad8456d5f55bda634e166a381a038542c244e60155cc74ade02ad4d24b42f75e25745a2c95623f0822a9c02002b3dff04ea344e0ab58780800567506a1d9d56b69c0e184b4c068a757d56f61067007ae0, 0x544bf8138a768cd20b3b3a62b8059295b5665a165b2a3378040019c01ecc30080050ebd97c15a2d0b2d9d000bfed39a6308586b0459b080017fd9d56b6115b700ac2c0627184b0800159effac15842d5a703816ea3b01800, 0x67580582ac8c0a3ed56e01000a1d418f8220b8cceb0f6220e302800acea0d43aa0628b217e838228c29a81115bd810b43052b4bd87e0fb5e0c14002f85f23f302000acf7fd41a87610b05618b36a04445a28606aa744d2a0, 0x597820005ffad0a0d43e01ad8c2160ac3166d40888b454eac559999c0cbe07c1575a581c00283610d40888fb59eaa4ad89e61b81800283bff59d43ac15862cda83082222d143035544a9d4e89a62aa817f02714ed21a3167, 0x168a181aaa2c0381f0460b68cd1412e0100159d43dff506c2160ac3166d4088e01c0e56304acbc102d14303554ea305396a68ebd94b60604cbc1a1e0a22182c002dd5bc3f305000506a1c7c1575a58240028350e3e4ac168, 0xc16002b3dffc02a3160ac3678bec1289a51abf855e070017fd53ac158629d7f31ec0c278cf2a955c3ecaeaf0c0c002ffa87582b0c53afe134a9f00b1462c560abacb2d4bd976e06c0c002ffa83acea3160ac36102cda8111, 0x48c5165958c1c002ffa87c0d80560ac3c1829c542fe63cb2d6cad713456084b0b6282795715b1f8bc30680050ebeda309b2d0b2f0600050f80553e065f781da360b2d0ce965ad71f656976e06000a0d438f81f25a0b3ada, 0xaff6030389b542b2ec08a8b05604005ff50f59ebd2faaf75f2bed7eaff6004dacb151609a2b46b020955160700159d4ed80b00002ffd67518b0561e06c1b81c538a85fccfda589a04a0995260ec0c002ffd6750ea355109e, 0xafb5fabfd801f03e703d6a68cc0c1216a138a454aaac62a66ccd33966e03b06800bfeb09a3b45604a20b560700159effa8858208c4e28e6062ad44000acea795189c606a7c5482768f608005ff50f59d7d57aaf75f2bed7e, 0x33867597b38019840005ff22c0e14209c16eb0d4200050759d43dffc163e07cd7a5f55eebe57dafd5fec0581582b0ac160d596b68ad60e68ed1581288c1e000130aa50b8380028350f59effe0b582b0ac128b5f55eabdd7c, 0x544a7c5b89e69ec118a910c178430880050f59cb402468ea8812e12000a1eb3dff50629c5434b596d256c8262b026c12a9dc1ec5189a8d5498405b91069f844005fface27161a8c15627813025540bf948298068a10adaad, 0x522c64b400cb035b0cc33967042709000acf7fd41b08c02b0f0328c5838459e02551a2dda79105baa897d89a636a195380c57c41d9c2e101c5ad482ed33a5698be12000a1effd6750629f08a86c24d2d65b495b256012a8d, 0x50f59d41e12c0d805462c1586c23060a7150d2965b495b2b5c1315813645985a9d628d3d8e9103384254ab2e66e03309800bff59d41a87ad181b00a8c582b0d84611678c6d7d825134a35510b7156d3d649105bb8484dacb, 0x50ca9f0a2ad65cafb0ae165965a1a30a72d585c4d30462f8257b0fb2b6b3d5f000acec2d4ee095ec3ecadacfc2e00143d672b066d4ee16001805972be019854001085bab788391663b850002875063e0881085c6420005ff, 0x5c2458cca9d13466d7f31b14f84800568ad8664cc800bff59f00aba65c664cda9dc26002ffd6757cacd53e01582b0f0309a616a7704af81f656d67e12000c5d8cad12b98117c2cf2b7818005ff50f80560ac361181b09613, 0x53ca8405b3466603cce29fc2e001762e720d8540019d338cdb09800bfeafb00ac1586c21432a7562acf096150184218dadd5bc29c12604696d24b66120017feb3abe566ac553e01518b0561b0854584b0990801ab756f0fb, 0x59c0d8cea9ec2a002b3b15540c28cea8459d86c002835b782882106668ccf0d15d338c570d000acea7d6700dc3386800568acea1d51e1766b5b14f2a1c306755816765609c11b48c32002ffd67518a784ee180015a2b3d6c, 0xa0eb3dffc2abe17ce0aae35bc822b15c8bb30d95d628a7d84959c062d04d34c5deb0d550b65de002b3b15540c296819d5d256d4fb0907186c00283acebe17ce0ac08b6c7d615c34b908891369ad316f90566f86caea9f, 0x2dabf70e0005078297210420c5758aac95a056cb6af1c36d099e8a820c002b3dff540c554a28d5455b411ac3636bec5b99b62586c0061906ca5000283ace4118a29f136c018c3101518658d83620cd419e2d40700994a106, 0x50759effaf85f3829779115c84117ae1520cae30e61d62aa8164ad013b86d61b5016e0e1469060017fcaeb141345655e2df335874002e4c3a2d978e1c2bac5188159336b7f0e000bfeb0d59e1c2ba2698a61d000c556495b, 0x13c569472f655802caeaafc3800143a83acf7fc7cad5692b098a29f2b4ab0cdb28c3c2ac13a8ec3e0016bb2a20f878005ffaceb09608a96942a944ab204c5694f31413987000567bfea7eb6a8c5740dcce29c6680330d800, 0x2b45a14faa0c38bd84daabc40a31538261f6d255682701d8797399bc40001672d01f8c596561f1543eda48275fa0e08a2f0c4000141a87594c61672d02ce26f020f92d0aad6a8aac3e002b3dff582b0945e1cc3e2718ab13, 0x506a1d50314583885642fd60a0e01b30a6a04456f2a7c0826cb42cb60a002b3dff50ea0d60ac3540c5012827692b257f1681660e17ce04612b756d9111f4b91882df3378840028350f59effaca520c61672d062d8107c958, 0xadf5caba56920cbd70ab15540b25680342da08da8348c378654a037512c754299c13aae982800acea0d43e2062aa8182e0e13aa155819d6380d81bb095fad4413911692b256e968c08a2400287506a15448f850a002b3dff, 0x690a50cda8963acccce1060017fd61aaa13aaa800567bfe269472bc33403d9a305000a0eb3dff5debe17ce0a222b908256fae55d2b49065eb8558295d62826961a8e5540d05b3505ea00141d67bfebbd7c2f9c1444572104, 0x6920984db0b5df5b17a8f82aea4177800506be17caecc1440d7a80050ea0d8d8a859626ec0b142cf84c8330c220bbc00283acebe17ce0ac2abbc88ae42095beb9574ad24197aa9d542a8982b15592b40b6aaa16629da8312, 0x5de00141dff2066755d621000a0d438f82ceb796d2ca150bed6a09a1364158bb376726770d800ad0a0d43d6c5ea3e304957136b29482fb2ce09853b47624002ffd67ad0a0d43e1257d805462c1586c218db2e14e2a1a5acb, 0xc02a3160ac363629c5434b596d241309b332c2d8a19cc26cd19b290206c2c0028752226cccafbb0229c5434b692098b3a9c538002ffd675078495f601518b0561b085dec4ac0e1b5f0be5762f520d87488315c42c658609b, 0x3338257c2f9c1444081ae3538002ffd6750ebbd4e2a2c24afb00a8c582b0ec0a9d13426d8aacbc0cc65688a855abb57bb3c01a6747d025652b4cb3e04538002ffd67c24afb00a8c582b0d4e00c65cc2d4e000bff59d41e12, 0xad22cc4d34f678b24880a820cac7002f71f98696980050ea0eb45ffacec2161a8c5383e488ae45e2d408256c574af85baf35a2c514fb1001a66d9a29c00056c4f3155a2002b3dff51aaec06abe0015a141b0857cbbd4e56c, 0x62a27985800ad159d43abead95bd4e30801ab4c5baef6455caba5696162718a09a540bfb028a769059d44b0b000c358989a6160014e56a156cfd77800ad0a1d41d6cadea718431d5c35a855b495f8cfda389c2d15c98a574, 0x2d03e565e1c5b4a7550aa22b426d44af652caacad82613ad256aaadc05878ce99b5cf81800568bff5b19ab3361a6698a09c33caef00800506b297f9105fe000130aa50ac400031562666986800ad159eb629c57cc2eb6a9f, 0xc32b298c2ce5a187cb3907c08cd07c96833787996027616002b4567bfea0eb629c610c2d8e2e066acceb530dadac41a42ff2b98055000f016aed69b22c0d848882d300159eff838016d0d458a7c2400141a87acea818a906, 0x60609d69800bff59eb4287ad8a7951e1766ac2d5d99cc3259f105700017feb3d68ad8a7951e1766ac2d5d99c5fe6770cb2b60609eb7000ad159effa8350ea8f0babc66b5b2b757053ca85465821395c58a572ae95d84d605, 0x51ca72b6abc01eaec4e334016a74cd57651785d84605c24bfcce89d554ce194ac520a66c13ad460c2a18300050e59d44e12000c1181827aec002b4567bff5b14e3085a6a8d4f617adacd585ac25766718a09ac0b5bab8304, 0xad0002b456c60c002b45ffacf5b169abc60cc5589b0d572cd18299e53eb4c00568bff59d43ad351caf30bd6c538c22b680f668aec0589c516a74cd57660cc717056a621801a53485fe5a05409d570c18005ffacf5a2b62d3, 0x6d65800567544a8800567542a8400567b2d654005ffb2b65000283b2964c00287b2764800287b2564000283b21638005ffb1d5d400573aeb5cc00567b1b634005682235b17261b000a0c88911000a0c8256c000a1d418f9, 0xb2b65d50aa206d6400061f6103e081ae322ab72b456c5d98880061b5bc3e081e1d5c787c002832218740028320640c002875063e07c000ad6c1ab456cc36ac57258d6115c6b9d75ad36385a59069b64ac9d94b2b65d50aa2, 0x5d6a681a00b636c6c005ffacea36cb800bff59d465950017fd61d94000c18cc1980015a0ac291b26001439582b000143967b24001439572ae002b5b06c3f88ac6b08ae35cd6f575ad35a2b658e562b92c80b4b24d36c9d94, 0x4802d93627000d29a4024c4c0031282365602c07b36c4a0019334801609d95e25000b8eca623b2aa704d02506ebeecba981662ac7e31e53402c84b36c48002ffac1c4600171ab062e276ca5955380941bd975302ac7e2fe, 0x5602d9842fcc3a2a5a42d665208d6c32b212b580062563ea7d8aa9ec535a97e0b606ea1714800690ca41199e6578a40056753ca780056753ea7c0031f594bfc7c3085602db14000c4b65d8fd94b2aa701baa4c4c2ada5b2b, 0xc1164f04b1859eb2ccc2b05c6c6d50aa2c4e5a973a965ec0dc7e29c5d627482b1751e66b1400068ad1812e27000ac01234568cc6f120aaad4b596c31b00159d51ad800189713e285ad5b44e957560b5800625b2ec7f14957, 0x2af6496734722c2a57e904000d15a30a9c5a00167999c50c18822ec2078b000306c084116719820800141e045d8b74821040017feb3a8b516002ffac2c56000cc1575d98a80062860cc60cc1575d9812b62cf59e002b4158, 0x2080018800e6380dc5ab0fc5e00167e28332ac71531613788f15e2c1f0b2ac962d520a2c130aa5b0a98119042080031662859e667150f859564958b16136b91a39042d8c7882af7c5c3e8820005beab05a62e0018af11904, 0x59c002ffd6751cb3c00569b24b6150823aeed1ebc16caf2bdc7d2ce0015ad83104c3f8896f568ad8ac71531862c26eb8d73ad24100062859e66558e2a62c26f11e2b5178b07c2ca59ca42c962d208d1c11ad8c5ece19c909, 0x5420981bb125f8c30002e45622d2cb10404cc49a3b285aab3f0161e6240030259268ecb0b61095eeba87e31600165ac82ddc09824ccae456255d65592520412b48b4136bed6630c150b3813037624d1d942d55f8b3f0f602, 0xb215af02157c12a4165199b24b3ab9b0cc478ad45e2d208d1d8b0262d80914b9040004104e596b2008d67ad813c2ac132fc58e0dc5ab1163b85084b37208002cb590c09824ccae4563648ab8b4136bed860a862c29d67823, 0x62e002b3d8a62c00143d8962400141d8861800143d8759c00141d8652e002ffd8451e002b3d8320a002cb5905ba410ac608b2782565ad2330ac171b1b542a8b1396a5cea597b0371f8a717589d20ac5d4799a208002cb2dd, 0x410cca9700159d50199000412b7958000c1ab5d962083e081ab05c787584571ae64545b56954ea5c542cb3325617a9040004107c306206b8f0ed6bae241547a9759cc318931662eac1840b6b2b63313aa252e002ffd8b, 0x17fd5d2ba000410ccb1253ec3ebb19dc32c7f09312000d45a799c576cc44e19d60cc4800104c46c185a30c50c0d583000acea7586000b2988c4d0b3622c18005ff576aec00104adabd40031a60d5beb8ace0004118aaa0, 0xacf7fd43e0faf43e57d581af6b056157cb055f6bf57fb005697b2ac5115a98189c62a278cd15d55ea20005ff584d1da2b02510a2000106ad0c5d6d56b000b297f90359cc6c0034968ec5d8d00050e5a18b80066accc05b16, 0x150c7993e2b0702a44e2fd2ae001a42d404e3e98f038068bbabb8005c2ab85ad73000aaf0560f5ef5bc00568ad8ba57480053855eb695c5c06771295700040eb5afac36b796eada557812c0a88c5781d488a9c4cb0800283, 0x574cd58b56d01ec3170b1d5d38281396b6240017caf7c005ada396b00041013b1a04b655508a92af8ac552c4b0226d8bacb5d20016b31b13a55cab8005ac674cc56d62c40d6115c2aeba56f2da5575bf07d735ee03ebb823, 0x6f5e4ced83544a7d5219cc26ce006312000410cc80d5c2c759c02704ab258231a2d78687e5830018741ba90af200082199aeeb4eb68b650a0deb730bae0aeebb19caf000169aba66a2db0ba8506f5dc00104332d4488b12, 0xb080015d595c47651672d352ea801b00d624c770e82769ebf859d78000b3969a97540bd44e0b56243e30ee056a2ae088d77000411a8b4f574cd58b56d01ea2d862bb63a2d17489c570c3c4eab8000410ccad36255debc595, 0xc0b5c2b70002095dabb00059cb4d4baa0aef652caabaaf0a8ac219c66802ec30b7b10ce59900c06ea92bb80054161ccee1d6236200019d01ca42c3800574a82bc58433988eca2ce52ec498ee1dc04d3d7f0b3b0c0008229f, 0x138c16c530b00161ab75895eac2d82abbb1467185800208c52c5000208a7ac4800adcaeb00d860015bab809a60aaf2c219eaeecd2bc000208c36bb800bfeaf15e000208c4eb800052ea8167577b2eaec07b3557c672b7576, 0x13c6697eb23156c8c00571ae55d2b8800b16af15c99ab18002ffab95720008258bb1600315e23626c504e58b0015e2c3586000c2d5f594b0c002b709a57d6295f0006176515f09e57c002caabe574af800586616afab72f5, 0x15eabde080017febdd7b000412bd57a00159ebd57a000412c06070004118630c000c8ec9d960018896f590b26002b461bae961ac8000208beac300020841aba00064788ab90005a6562b7586b178aeb4e23b18ae6b88b5, 0xc320014e595c120db0a2e12b6ab6c3b3166cce01b80c54acc400623b28a82b809ac280008229fb2eb3ccc89ec12002c3608aff82000287aff5fc00608afd5f304e08000412bee0900159ebed7d000a1ebe57c0017febf57e, 0xc4789545e2b5b16271462c2af64b0dd7462eb2f0e6280004130e61c001626cab08c558b000104c558a80009c16ac271500020960b140001f187881e1a610ac05b6250018770d61e0003e081ae3c34002caaadb0e6716b331, 0xc6e000ad99c01f8d156b355c0b747c103c34ac05b636000cbda7b4dc698756ee3500067007e33c68000ad8fc5d18cc0028bc46c42c934768a08f19000b098b006afdc615ab1880004e03d93e3000003c06836070cc316000, 0x2b6a619980050e5a0543012d00008234d6142cd828002098d58a2fd61209d7496bc158795cb056678155c80020856f1ae36668cd98e90304f8297bb1a04b6555089c06855f158aac6eb11a258162f8d40009c1558ad620b4, 0x4107c605c3d87571b4f6a3884ccab833ac3d8309c338aed5c0001f0b8d7915d61f884cee01c42000820f8610b3984b4d2078695811516ca9eca62360a2d04f15d134ab97c168338b55a1333c0a002b3dff518ab41b825, 0xc5162d45957c62c4319593b20b758360406cba587b035aac5f028005a6c230f61b5bb87f0229c5eb62974b035face88b0fc1f6bc187800208c0d8180063ab8412ab960cc1800027016c68b5abbc14c18000f8206ae175abb, 0xc6e035778006076497fb2933b8dc002d36118797031c2b85b16516c0018118bacbc398d400623c4ab796ee0552eb3f1589cc5162d7ed6a156c69a3e04c016497bacac145644eae15dca988491263d88400623c562717ae25, 0xb18002b4e2bc47611640a904ed1eb89585df8957e2dd16b86f02e2100041184e050015a30dd6c610ac5720b469a2d41b597c0600315e235df86d8462a5de00302acfc478ac4e2f5c4b8a16eadec4380c1b1165dec0f1a96c, 0x6ea914c2d155a6719b338018b44001045a2b4400568c375b158ae4168d371503613565d850b7c6e0008230a61400082307c54002c4e14af189701addc4200311e2bc422715009eb198956eadbad15b30dae461044c5ab4d, 0xb12b62cad68ad98e576590206bb0002f5ad186eb6308b0cac57259216855da6aa106d8e40058cc43652caa9c57d8dd5daddc700007c29cb2b6531be22c3c40d6883660aaec4d00f618c195d800b08a8acbe14539656ca2e3, 0x156095a3d712b0bbf12afc5ba2d70de0557c00185e095b0b3f10abeb18a701b6375ba3e30f61a570b054d2be00159effac3582a301bb4e6982cd60800616b3f10abe5b189701addb18002c6621c70c2f12add5d980d85800, 0xc06c22ca6376160007c30cae162b03e08b258030cac82aeb617880064789577e035bcbd703e08b2582f002da594bdc4eac3556b2178af306cb200058b1682a17dac8000af87e2c3000c2d67ad852f8255f623c575a44f2c8, 0x59ea5c4d34e000c8d7234c001852c4e03226b9000323226b6c002ef5418a145e2bc475a2b661bb20b9184586b242d702b4d13c44d67adb5a80d0cf02363c44c002a05d4ce18e95d2075a97badb58e3ed6d800646a2d50e1b, 0x62e0d71d199000d29a1036538d018863a00160cce80e52160c00104b2aa701b594332d3da88b3168c457f286c4209c1ae2769181ac9638001653118a7c420008230460800082581c3200145291137630002865155a145000, 0xb2aa731bd8c69d865822a7c438eda3584c058f000594538b748a09a60b852cae38b075e55695c1f78ef1d8005bcb7711d94134ce8ccb04c778ec005955380db1082767b8ec00104b2b650cc8b35fd88413e2769164b02606, 0x180dd52b2000008c05afb58c2d01a3506a4b888aadd5bc3f07d2f6c82002c963ec338ff200005563e081ab0c7e002c90aa68ed1411e3e000c8c7c29cb2965577b4e1358f2c960055b61d6b2a206d60f1e800646bbeca09a, 0x596a304da8d00159effb495aac81470235f6c905a034338d41a932566c4541399d520a341b89c518a30005ffacea39518a75f6c905a0b3338d41a933622a0dccea9051c002ffd675aad2720a8e54629d7d8b4166c81a8352, 0x41302568542b618d02368ac5d65d95ada09d9d63464aca8cdb0f000b796ee04b156107ca8ec4026967b0f5d24517eaa300161181b4504e29d67a8e000a1d418f95ba5684daf6556275538fb55a67483ae767066c7c800, 0xc3961d94320638bd45b11469ebcb056335e842459b1d59e09d90000b28a731091455ac907d99b5ecb85879096400017dac61663e97130f001812b45951398ad6c2a12ae2a98d02368ac5d46a8661ebec1a0356a4d405b286, 0x5faba590000b27896c82ddc08bd4abb1063408c13e2762ea371d16d5158fc1aae316ccf151800692a8eb45905f2be2ba16d642c898199c2da001a4ade5bab2d6ae04c38a8d902ab136a35862a3000d256f2dd596b5702286, 0x5640016f2ddc084187c89b520aac1328620c002c51061f241800104628c6191308538b4d880aac3d86d5589bc5760ac910656456883000208a7d9159506c0957eb220004118a0aa6438ad6209b6440005a8a95fac840058a, 0xb5d71a6533c000ca2515cc66c002e2ccb654002e4dcb650002b95965bcbc585adb698d3b1eaa3640c88003235d8c80003232aebd712aefc0790151ab25460016eadec09629902e9070c0d9d317c14b2d711062b402cb6ae7, 0x4df870002494f94d29b59d4df718004e19a293933d5cab49f6d7800b3166ad7000b31272cb000ba2cd995257a9096651d729c29394155cab49f6c10004929d69a5364df5c8005d494775651800a016c2650006796bda4800, 0xa5cad159536a6c0032a69332ae8b36b052d12f4a6b5d672cb5af49371ab15644d39053ecf549d566ad2654cf48b2080097acab20a4f49d57f20800ac929ae8cdea575730e5334e946532d52a9e99d2ecdbc82002a4cb9, 0xc879101baf367c0d54d8005bb8287daf7c8800311e2b16aa2d42a9516cd45a7835c8600191d7069ca2f0a6255c962563acdad4c414de2653600191d7069d85312ae4b12a6d48e4200162d4baa5536ab0cd19b672cdc0729b, 0xb61275a4cab0016f64edbf93a002e5c9e957736e749e000af894e42000c8f0a6255c8b7ac4d7069d9094db10c8b8d6c929b000afb1ae3500041181645000c8f0a6255c8b694dd7069ca2f15acfb13898120a9156bf18d0b5, 0xbd391d3025eac49a25b6484b12e6a3259c92002f45e9bd57b2544a4c917b000253bd3920005e6bd17a6614c54b591c005f1bd1918005c993d32da4b369849826a562b9c0012f26cb612aed94d40012aed9cab00147a6a5c0, 0x159ab2a60c980013425ac9592c005b09a53552664ac9400267ce8b656dada64a000cf12624c00173ae8c9e654d259b64699991ef4a609a896ab24b64b7922524b9c929a52cdb09a751925277a693a139e4900179af45ec, 0x4a2996af4f849f93c0033c4a29440025bbe9937274ec4989ce9c64e000d26d824a4ef4d274273c9c002fddf3c9a00324dce654d26e8b369492e52cd464af92f2625b4d39365064b000d26d825b4d334d25277a693a139e4d, 0x17259b4cb96d505305634d529d2755faba94729800a935292ce52000d26d86504993b27424aca200278cea49594000254be993c00649b9d7464f32a692cd92bdb0b652af2764c4b592936d644c131b27cf6aa693f27000, 0x9bc9293c659cb00029bd394999640032ac9392f27e4d4a9945a4db0cae93e674e3495960005c966d32d29e52c9f7cd27dce4b52db29e56cae003296554b351f2b0004ab9526f2804ff57eaea51caa00138a72a734dd26654, 0xca09332dce349e9fa7c5594a395c0024a4e14cf2d800c977459b259c9d52327e4dc937399525a4a750530563cb537a67657cae00125278cb39680064bba2cd92ce4ea9193f26a54c9373995349b619452d253a82982b1e58, 0xac75052e65f0014f6a7a5ccbc00127a7ea4b9740032a6939632bdb1c977459b259c9d52327e4d4a9926e749e9a738d27a7eab556532db3a3d6d534e4c4d096a6924ca176db2e000c977459b259c9d52327e4d4a992595657, 0xc9373995349ba2cd92ce4ea9193f26e58caf6c72e24a4e196d2665d4f597b2fcb549d57eaea514f40013025cac797c0025a9c534928a68abb41d2726394f9780024ca6949695a7d4a39793d65f4b534930a6da0f6cd3d000, 0xa9142aa2b2e2d45b34f6a20d7310006783046080057c4eb30800cbd82551051cc00002a8535b19780024c4ed4ce9aa49cb8002fa64d4a793b2bce24989be99d35493960002514fb5672b80049e93a7fd5d4a39380064b, 0x182da830860cc598c00567bfeda9b50005bcb76b82a01358644dacd5962a18be04b24d22b52fc229912b9af32122d157aee2b399000614b138ad530cd1aa37060b586ce1b030e62cc600151614b12a93312fcad4c4313662, 0xc972d72c5414b59472e650cc188d77e25cc79940032a693926e75d193ccd93d4b49a8982b225bbe993725cb5cb15052d651cb9942d8cf14949de69268a0f6ce9a652cb75c2c4aa0c28b916f661c84dcc8e663135991628d6, 0x969351305644b77d326e4b96b962a0a5aca397328660b633c5252779a49a283db3cc6bd4e0d9575c18552666520ab4cee133380319c613001610ada98520573330006477459b32ac93739a4c9e4f52d26a260ac896efa64d, 0x208ec5d8800aceec5d88006477459b622c3d86b12e42274c2116d95c280d8e4c698d2000824698d20019e22d45a0015f13a2740009d3780d81b96c13a000c8f098f820789568e13000c8d51584ba2cd995649b9cd264f27a, 0xb674d32965bccb84e34e63ccf9a0e49c175c181762dec844ea34800647629a706ecd0a8576157c80acb340006477459b060c06ec56f088c844e9b908dcd0002b3dff6e4dc80032aba3656ca06017cec5b51c110f62b33800, 0xb28a716f637cca00191aef34198d6f2ecc079940064227598c0033c3546a80033c3406800057054069f098006477459b32ac93739a4c9e4f52d26a260ac896efa64dc972d72c5414b59472e650cc16c678a4a4ef34934507, 0xb9cd264f27a969351305644b72d72c652be9936a0a5acb93c72de13340bbcd5651ca1982d8a4a4ef34934507b674d148665b2f61304aa25ea706cad945381841be3713ced5693110646a01a470064001919a05df99731d95, 0x69164a38000ba2cd99561336e6aac53183511a400323ba2cd995649b9cd264f27a969351305644b77d326e4b96b962a0a5aca3973286609e29dd25534ca596e34e133400c87c62220789731ad106400191b2ac977459b649, 0x7000169a975406754a33563a03d4a000592a5c13c70b26b3969aa05a0c495529414ed1955000592a5d505975456117ae02b2988ecaa9c8e164d67316338c759a0b701762171b3906e03152334000b25500f85a0aa853b46, 0xdd897216616b0e345c353236e2c2cbb16d42202c8006782e05c00052ea819a038c478ad45d6913855ebb592ae364cac038000b254b8278e164d69ace5558757183857803f0bb1d06c0e00029704e29da32946220e059b3d, 0xba2d264f3364f52d26a260ac896efa64dc9392e5ae58a8296b2e4f14949de69268a0f94b2ece24a35769a65bca1944194690b20c800059ae0a80da859000c8ee8b36cc0ca9a4db1b6734a711b75df62ac21b569c21333838, 0xca1983294f14949df2ece24a357727525a680c82cb0c5162e0190006477459b32a69c1041e0405421105c038c44b784d603b282e0004e2c85985c5b8d1702e0002832802e000041084b61528440b20019e044088001955ce, 0x5441802228561650312a90524b784e92725ea80ac1400006fcdab772b000191b0b516c31a7594c28aec658d3524b785c14000049c97b57170002e8b36655926e734993c9ea5a4d44c15912ddf4c9b92e5ae58a8296b28e5c, 0x9e29293bcd24d141ed9aa254218185b0ccc00ca851405bd9094a158540aa98caca350ec4e0ac95a0b4000104c24b40002a2c4ec0d5e2c9000a8950a8b04ad1c5382759eaf0001aa384ec55500057c4c54a000646165862a1, 0xc819094a2b23826ddbbb34000b61678601962f869b67668001955d1b2b6505f0d36d41802f60962400191b0c516d3968625c28aed68000654d2724dceba32799b27a969351305644b77d326e4b96b962a0a5aca3973285b1, 0x9a8982b225bbe993725e4996b962a0a5aca397278e509a49293bdb14d141ed9e60065428a02d06695c2c4aa0c26cd4dfbae0c017b048320015c1501b566a00191dd166d98195349b636cd77b12c4abd59a05e2aea8d762de, 0x522b415615a2b381157e3233ccd1a0b4301c09d9c99e000bd550609b08a8acbd7316a5758e8a958ec907d8235eec699c8002098a59a00052202ccdad0672a5481ad000002ccdb3966e03968000b9d7459534993ccd93d4b4, 0xae0a82acd5b3a6cf400657aa2ce400287314628002872e45c80033c2e05c0002bec08c8400113c50bbf15e2316a67ac26315fac86b9827634b1f22113000bbd5062b13cb3f11e255bcb771458b5162d7218376a2d3c1a834, 0x226335842fcad4c41a42da669898119f75a0a5548aac088038d416a2b2b81973212e00d1a8245457256202274525c8c5303372ce527ce39fe9293ba514fb4ceadb3d4981df286606b0dcdbcaa6232464000c12e0d75ac000, 0x58e0d80791520f8696700f001878842bac0241c002ddc14b848380f64e03c004acbaee34005ddba85c8003235377459b614c4ab916f642541626b832ac93739a4c9e4f52d26a260ac896efa64dc960cb2b253ca396315a8b, 0x64eb9866c8e8d2d5dfa0d21a4000ef1dd99b1a40033c3bc7780057759cb999380057c4256700057c4595d00037270dbb90800056483ab75965a98be2720e000ad15956e41c0056a04e03d8d2b701e0008202762aa7812afc, 0x1a400191e14c4ab916d5d193cb7995649c97739a4b364f52d26a260ac896c19656cb05caeb38d5296248ce645415c04d2c5182a6f215f4c9a94f28aa20a603c83862210b2718afd62eca55d036562adda83083e0b0d22ab5, 0x2ceb3b22aaf674b0c6900057d1a6348002cec43022fc58ec688a0b663ad45a782706aa8a3480020859cb380050e59c553022ce00191d70c2989572119b19627322a0134a6d6d0d26698981256a01ed173131701cac59200c, 0x57d8d173800646a8d866255df80d6f321c7e2756915a594a40132f55d2c748c8365cec72c39190002748ce1ec34c205b119000b49482ca336ce15f89cc5e46400323ae162550614c4ab916f29b23226b3258c58a34a34b10]
private def sub_c_0_1 : List Nat := [0x602c0400104c4229f1589c13cc56b4800b155c1861688e0b6946b1091c0008260f8e0000821682d000191e255df80d6f321546c308ce19136c5d65919000c8d51b0cc4abbf01ade642bd71f89d5a45697b1195cf8c48c800, 0xc32b2d69592c002a04e95769082d5082555c0371820b000412b7a0b000a1cc2184000c8f12aefc06b794a6425eac848cacf52ed398658a91c6e4e19085158fc4ea9059502c1301a634ff6b4a0b602bed8b835c7406800104, 0x6040015f2d35a6000822fa06ca7169b10c3ec098e116138671570fc2b6bc16980036e14dbbb3f000c8d77ac869d89701ade5eb64b05e005b4b297b89d586aac5420b69027054827c62b86b9aba67e2a4000f8c56d397a89b, 0x528068c22c869ca8c310a9b0d86713ac95798fc4e10867e3044eb19608705655695a760d8e96c59cb9c5b30255eb0188b514565a4cd9125ca5c21f3e221e9011f8331c6e429d5194d60680028321e43c0034f69b8741ba90, 0x5aed09929145b8425710fc1f4bd964000adc0e315ab058840c4dd90550b2f0ce0462eaa0002be50c0cc00323ba2cd995649b9cd264f27a969351305644b77d326e4b06595929e511a4bd72f6255df960b95d671b80d6f642, 0x2d07ad61e36596b215b2dc5fd8a9423e2572d3dc500b47c9a445d6f6d477815c870340015f633ade0015cb1d63809df100001802d9631c0002d059b445b80016589b046b21632fb016449712c800008d7dac61680d1a8602, 0x63ab870115b2d6ab6385875a20ac003231a4bbee8b2ac9392ee734993ccd93d4b49a8982b225b06595b2c172bace36fa64d4a794712af5cbc0696c2a15d8188abadec819094a3215646dc4e033210ddd42aab550ac15a0bf, 0xc280af0508b5c202d4231e2d78841bafb6a42d015800549652c259713d825516145fcc2b10e02c3cc973300c55ace2c416b000ab9708b75fd80811b25116002c5594b2e27986614056a11712fe017887013250560030a595, 0x16e4231c30547c8b64902b000cf0fc8b700162aca5955398df0cade5bb85015909338ab719e66c000dc4582b001652cbd8413c0e30a29cc08bd9790b7228bd17f35254e5a7010b4c1822c0058ab2965c4f30cb2aa731bade, 0x62e4516a9f95c200155aa71547e400104ad65ac003231a4bbc0d2bbc0f82325e49ba2cd81965643b64d90b17b14c324f32ab9cd253d4b49a8982b225bcb05caeb38d52990acad945398defa64d4a794415a8dcbc0d831025, 0x71b64d4a64264294f28e5e0c4c197110859cb9c85e3860abd91f57961e66710aec6358445bc920560014bafe046bb0002be3326640033c21642c002be5c4b8800062262dfd710005c240f12ad1b2a0d970800b205aeba2dd, 0x62e06aca8d25deaec15ad13325b41302b0016130a5955a2a6081d872b6ab4cc800646caae75d16932799b27a969351305644b77d326b0c056a282101a53981f042e1b2b650692efc6ea9d5de4bc920cb2b21db15960b95d6, 0x1a4bbd4e637c937459b032cac9eb2582bc120d980b31c3d8695c2c15340ac003235396541b607c10876c559364365177ace3395bd56af25308b710b1a63c0945b8b39258a91f301000c3d80af6c00a6000323b26c8703e08, 0x41308115000c8d77b4e5776504d5955398dec616bc32c1153e21c76d22c260206400191d9364206acad941a4bbd4e63761981f04317056b69a534b2078695de2122aa5c192d50560015f62406400191d8a61806acad94, 0xb2580156d87338b599881a000c8c0d595b2834977a9cc6f64d9082b69d6304d2bb0642ac8ae2168cc5d6589b20ca9cb6e3b5a20ac00323b26c8577b1a6084198bacb22a00191aefb18d3ac9b215d365ec22a21564558d0ab, 0x57c5088a80049e93aaf90600165934cdd4de9de8a0d2a574c9278d200034927a4eaba99940d191a4002acd5a4caa068c8d20009812f5641560019534903532ae8b369849812f5620560006901ab2a0ac7c63d61962b03e08, 0xcc2e2da300036e72731b38000c8d778e90017459b64222aca924d34cc34cda4ccacc165711d94c282f8658e92841b192b8b080a5da708eb1598cdc88e00159effb7064a002b3dff6d0508005975eb650658e91bcf1874800, 0x4d29812f4bd94c9246927d20d37a95d5cc394cc47274aa546532b68000ca924d34a677459b34999598330915c84239b429bc26cd5b803c080e2c47000208dc1b8000aceebdb8000c843a57ab38b14d383d86e68cda000115, 0xae600143d91ae600191e25ae2001252779c95ac006410577459b32a69332ac14b4156da1c55964d29812f4bd94d4e689e1c4e93768ca7d20d57133a65aa4ebc00535a6e9ddc500064565b2082bba2cd99534999560a5a0ab, 0x64790237800208edddb800aceedddb800644c20dbd8ac0a6d55d23d8de8f4001048df1bc000e9b1b5cd841ca392b298c58ac0b6484dae163000191ae15c2002b9d75ae6002b9d74ae600141d8fae8002b9d8eae600082573, 0x740e800323226c280032222b982b8e421d2bd58c23d76e1b16c2a16401ecabc6f6f2ac8eb30a5520d31523d00027315957adcaa71f59258961b0ce1b552002b7038c56aa2b9a8663226d54d68ad8ac554800209862b9800, 0xb3f686d1da5b4f512a325594739d24d3449a9d65cc64000af89c939000c8f0da3d0017459b32a69332b305716108f6c4a9b69984d9ab0a6e19901d0296311906e8ad64a2b4001048c919000323c7ec600033c0520a40033c, 0x6780440880020079cf3587a481888458700079cf3523b0e001419002000018fb2916c035705750000d85b341ae8001918f8594bc57789d69c55f1caa15562a70cd730017265cccb692cda324ca4af5b0004b2b35672cecdd, 0x3df932c7000646c799534903532ae8b364bd30ac42453e11f616966919634005d1654d240d4ca66c97a61596c993192fa6845734a4465cb100019534903532ae8b369691f219a604bc526279fd3f94f61980020913e27800, 0x4ae9793053d944002614c54d1634003230355b0f5984654d26655d166cab866b1e5e0d417056ab0c304ef1420230cd2ca57a908fec6d3db1c981104c28e48ae632453e110e3e96688600191dd166d4f69d26045130a3e9f1, 0x78a0014190e21c0012c9fd8f964c002beb23644005c966d28ec885525328a4e58f96018898908b22002f65cbb997a251d8fb23293245910012fa5e259b2200251d8d4c131e61a68b1e002f34cb69332a5149c95d29ac6a59, 0x4c097ab1443000c8d5029bba2cd87c2e45bd90ac4e45ad4c0c0d596654d266565eb0eb8006af0c14ab866b1e6a0c771f9b9b0d5b0f5c4399928ac89f745677709c4fb26f16a42573f91f1e280047f1ca429ff21c8d8583c5, 0x3bd958a1011b9695e4653db1c981104c28f31c915cc63e11f51420fac746d343c5000c8d8f586654d240d4caba2cd92f588984914f848c8fa8085316689ef64a4c8c0011f2a3a20b96001953499956619b5969512dac6a68, 0xa82978c69f28687c800323ae762722d6a5443e17228bcc98feba2a05e226883dd166cca9a481a995979819b96916196f6425b4a6d6556cb2d5d5702ed01c035491126a0bc30532755cb996031e19b61de2e528868fcf60c1, 0x654d26655d166c3e17260a55c3356f589c8b5a98eaba540bc4cd31e2e0c0cdcd96cac7c9301669840b24447290b84d1023489f63a431603c30d0b00001825c1eb434000c8ee8b364c130a631f08fb0d0b31660017459b53d, 0x55c334a1160ca5520c21eb4b30ccb00006463e17260a5bd62722d6a63aae9502f1334c78b85d166cc0cdcd86654d240d4caad88fcf61603090ce1325905859a5ad3dc2697a27cc298c804f847d2c00019181aad87b2c323f, 0x50e614c28002cc3c8bd523a481888417b000a1cbd97a000a0d438f21e40014397a2cc0015f0fb1f6001918f85c98fc60adeb13916b531d574d42e8b36654d240d4cacbca81819b9c84a6d78d6cb2c66957ac0660c7b05587, 0x896224f100050640480800a2b45c6b201000c755d5d166cca9a481a994a8b2f28bc8428c5747a8841894a1083e40032b1df3090c0f0800646a807c2e45bd9094d97bb0e668cd000335948c21eb860668001853d90c0cd000, 0x545978a129bb2d0962102c214ef1fda56c26e8e5a8624c12be614c64d283c0001aad88fd8ed96654880e79e246c2c25782c35111cf100064606ab643020365ae8b366550962102c214fef09cb54c078a614c68fa9a507caf, 0x2e0a817889a5bc41d652da691632ba1605ccb0d5b99a57e334a10445245df2129b2f6f7a1a0fb59aabd6fb1d574d42c31e1a908fcc2c303d67c900a2039e789a1a0f46c2c11ad233c20019181aad90c080dd166cca9a4cca, 0x334afc66c347bc784801e63c4648f9259cac77e531847b02246a8938db048879600015211f9858847c800192010ddcc900046c2c2919e2000c8c7c573b137459b32a69206a652a2cbcb9145e64c7e306cb56cc8b5a981bc5, 0xc4a50841e1000c8cdc9003cd61e922c032477c0032378a5c07c5735c962545e64c7e30722d6a5455d16f31d574d41502f113441ee8b36654d240d4cacbd631819b969161b212da536b2ab65962c0b99618fb2eeadd5797b, 0xb22b3981c692d68d00028a52280507800208a2100800646f14b80f8ae6b92c4a8bcc98fc60dd166cca9a481a994a8b2f2a05e226b22d6a606b7b2129bb2c5812bca69689812f562ac89a4ef9e1a494886b1667ae58000642, 0x63af60004bd4b295ea43d700041306a880015c0ad5685bd851505895ecb0d0096bc6a26c4d34eb18aad57c6959c804005702b55a16f61454162507a01c8aaaeb5310c4ca2c4d34e468804002a2c28a82c4af652cb0c222af, 0x7b02d561af02ee5c21cbde8788ba530890c4a51bbc25000610f5c2c7b0002b815aad0b7b0a2a0b12ca8cdaac5bf8b84d34eb180d515aab008a8a1280f46982f22ac9b22110b82925ca44806bd85e0b9961a340000d81280d, 0xc29896cc3704035c0ad4a3654d2665336ca4f5d1a425468002cc370946cdab4614c4ab7b212a0b135c1953499955b23860b514aaf2284205859eb5011516a8964c4f134d3ac88a258011060d7759ca496fb2963ab995f912, 0x540b7ab82da510d3ac889a55eb398e836088a48ad5775be4497817065230595349994046278a2b0d28d9b642ad88d11f98584b0b21d3d857e404ca90a456fedde1ff202001579cf32b51df189232a000f618547f0b212800, 0x69214e6519500165acc33654128eb4614c4ab7b2137040382ec4e45ad4c0e382ab2cea2b132a2ae0b694434e2f626ac315aad84051a2c384ab02bbace5cc40400614c4b661b8201c1762722d6a6075a2382ab2cea2b132a2, 0x6919094dd963be404588ae68681e673a30612be91a4a1ad96688d0f3964e858800b3128d95349995624cab36b2d85322d6a60761ab82a013426d62d7869cdc008c4f144f78808ae1624391b521a48188840b100166265b36, 0x37361b2129b595658b01de31ccc1b844faeec9c2200214457d6fac31f6a495bacd2f6f7858a36202400f399257f29e1e25921529a0188916200191e45654d240d4ca144305ef589ad4a8aba2ba6a17459b65e516a81819b9, 0x353295165e540bc44d645ad4c0cdcb485b4b796556cb2c304b80b10227ddb814231c335faaae334b0d5b8b1000c8de29701f15cd725895179931f8c1c8b5a9515745bcc755d350540bc44d107ba2cd99534903532b2f303, 0x2be0008723646a0c09d13a0012ba9210827400191dd166ca814db2a69206a6565e94478621e42ad9658f35873bf27d58ac046c5e92c3275867c92ccb44c097ab15644d24040032378a3e2b9ae4b12a2f3263fba2cd995349, 0xcbc7871f9b9c85626cb5932c15228c23f0c057c872366eed5e9208a114002e8b364ae7f23e160000c8e665d166ca80dc81a654d266565e5363e1722deb2384db802c88728b2156cb2c8f89d15f274000f5bd890a5ec022b1, 0x5443e17228bcc98feba2a05e226883dd166cca9a481a99597ac6303372d22c32da5bca6d6531d574d4058ccc94510ec89f7c26dc2278a22024e9a188a00401160002000c8c1601aad87aee8b36540a6c7c2e45bcca9a4cca, 0x3f70e0150006463e1722de536a8178b2ac266a2c8b0e2e08ae130b1000a6d5032aba2011b861331d644510006463e17263fba2cd99534903532b2f2a0373626b65961825c0223702846386699a56a22800323ae762722d6a, 0x5400800323b0c06ab623e3d66107c2e45bd625512a05e2a2c4d107c14bb8892925377459b642b2cca9a4ccacbd61ec61b95b4b28fb8a2162dc227844945644f082a2bf09a3910e46a3c29241846c84c0daf361ce24bd99b, 0x93f2512fa02a7a0a8002604bd4f451000ba2cd92c9fd924228005d166c95cfe49205400191bc5ae762722d6a5443e17228bcc98feba2a05e226883b03690b794daca0340096700dc58abd603306838297711252422a66443, 0xb0cb7b2129bad9658fb82a1825c02237028584cd40cd61cad51597b11478653a59cac6111f43e054001f043b15c8d69088a0017459b2a06066e722d86536ca9a481a9955b2cb443b228fb09a2a89e0a8450a298b30ac6a44, 0x652b3806e2c55ecad9860a5dc4494902a998111b861311478657ca64b295c514c298c9a40100003565ae8b3694f2c52ccb44c132261a6911400191d891f0b91502f1cc826883aeec7f7459b32a69206a6565ec8b5a9819b9, 0x5406e54db2a69206a6565e6e07870988a15c0019534903532acb5d166d2be532594ae28a614c64d20a800323ba2cdab9aa0b13916b5303372d207c2e45b4b794daf1654d240d4cab2ca2d5109acc997883e3fae8f140131f, 0x2fcff5ed4313fe7823c901001454e7a568253389999f8124cc003231140aae8b36654d240d4ca7af332b65964b395a5a1843d62c5304309bb322619664de9dd34d142020013f27dabd57d338b1000cf04f89f0000aae8b36, 0x646ca9a481a9957459b0f8536bc57258c2276254a80e5c0b7a6604415ca64bb8fb0545c1ebaa0c56279682ac2b2abc66a9137390acb370284d61cee1331c27d5308a52870c841920bc4065aa6096930a632574d24cc0c0d5, 0x2e0b398e8cd522a28dce42b2ca50e1bfd2664e8c744f2be27c7ebde1aa2c052b9e0bc021ec65696a9825a257a2b1b4e78080006e7214032be001919705143e21a42f27479852bc4274001cf42f0104e8001662c535499800, 0x7bc2246a8b02bf488800a57b195a8c442930590528006476259534903532b22d6a6060907c2e441e4040aaa05e36331589e536b415615955e01ae8b36cc0a542a11301cb816f4cc0882b94c9770555b1970346a1619eba3f, 0xb198ac4f29b5a0ab0acaaf59cc7489b3452a039970346a0b819534903532ae8b3619a83d4502337361b212caad965a663d72e01111f82a15ca64bb9010a99800301501022b09c4f13ef587e8a52cc3c899c1b01000191970, 0xc8b5a9a43033720099a0240476316829552244c0732e068d0c041f735113c0ab70088106219843d68f899a6098b308c51ef4890b40100064731e6198a3de91216933000c8eb9d89c8b5a87c2e45bca8181af15b4d2001024, 0x69ad05a8834ad40d5a182704765d4cb2413c57586aaf2ba0005b03750a4e8003235c8b794dd89010d0da9023690cfab502706ab1d4ce442260015d03469e020003231f15cd722da536a82c4af1654d240d4caad97459b586, 0x15cd4db342c8c205a8b616a0019181aad910cf5984ba2cd899a6098b308c51ef4890b4b200047c8ff29160000c205a8b62ba0016b31b33055d4f28501cc59613085f40df0595d06c2d6cb8b500055d6b31b330a798ab09, 0x5a0cd14a80e65c0d1a82916905756d32a69206a6556cb2d7459b4cc886610f5a3e16a107099f74565913025eac559122a278905edb805493e598f32357b02d4005964d2cd6b5cd33685ec00323ba33166118a3de91216964, 0x32597803015533114bb9983349825a25945d0fe4996333e001439632c60024ac402ca668002872ca594000f81fa4721a2a6330001b83f902a6480031e55e0d059a8b2c800191d73b123e00160b2264e94daf15c8bf2b5626, 0x4d073d0751b83f45c979630003e19534903532ab6596ba2cd9301b39691212ca5744e59507548c988791fa6888f0f6480943083d4871e279a77c0028350e3d47a8002e15a96731d654d240d4caba2cdb158cdc1790ab6370, 0x541631561592c8b398eb2a69332b158cd522a2b212dab2c67cdcd84cbc50860aa63be668b191c314594bde4c890e00da163000ca9789a80357459b18a2cb9322417b2f6000b1c3d2c6001788f83083d4b1e52cad50623c91, 0xb18ab0aca9169008d6d32a693328b1e133505eccd21e4c1246632272c60019b32a35069debca32f600191dd166c06ab60f8ae600b05913536576c493a5e2b917e56ac4cb419a29501ccb81a3502c02d4222e02e0b79a4023, 0x64606ab65d166cca9a4cca7ae878155964c12d2632574d289e3e9f03de65cf2aeaac713618a6a39e5fa8a997000c8ee8b360355b07c57300582c89a9b2bb6249d2f15c8bf2b56265a0cd14a80e65c0d1a81605c02d4b82a0, 0x353292cc7c1fa648dc9af8a83f4003230355b2e8b36654d26653d743c0aacb08a96b3232b26944e7ac58c789ba79537a77a285991abd83340019181aad97459b32a693329eba1e54184cc708a32f2d52ce568f87accb800, 0x2cc9a1cf65fac617a671924f3964cf8004b89e267192001492911660c2e78b28000355b2e8b36654d26653d743d658cd0fdcad5064d268cb889e695644be3f4003230355b0c21eb1fb26a221651fa001675d166d90995349, 0x2c8b39953499958ac66a91c84b69655962c68ac151971fa982632692caa50cf90173ce08b090a54c304a105402b06c7e80050e584b08006460a87c2e452aa6ec4b2a69206a655d166c17831584202153304d520200134a60, 0x3ee0a94db3401cb80b82d0558b7b212cab2c982632692caa50cf9019ab06dcf16220200191dd166c06ab60f8ae600b05913536576c493a5e2b917e56ac4cb419a29501ccb81a3502c02d4222e02e0b79a402354163156159, 0x1fa27cfb9420541532f00602b6114c9b92eef58c71013346608516514a844b30f28360180029438700c850006475cec4b2a69206a650f800582c8993a5f8b92b562652a2d4225d166cbc6c662b19a27ca1015cc0151a42da, 0x1ccb81a3502bb7459b00648a91326006000c8ee8b360355b07c57300582c89a9b2bb6249d2f15c8bf2b56265a0cd14a80e65c0d1a816016a111701705bcd2011aa0b18ab0ac96459cc75953499958ac66a8ac84b6965596, 0x57c4b05a8006477459b32a69206a652a2cbcbc47c2e45176316f2a0574bf5771b9224a48571f74571cc0237028420457000b133305704415c00179b5057429400323ae76247c002c1644c9d29b5e2b917e56ac4cb419a295, 0x69206a655d166cad4668a54bd591139f06109145733001ab98cdacd652039495964d390b2f58cad87dceec730588aca12ed18328a219843d63f53418aa490c9710ee15c0019e0ee1dc0026391c5c5066910b50c0dfc7e800, 0x544a8178a8b134a6f3200fc7f5d15be0a14ac2158ada654d240d4caad97459b25eac889cf824515cf5d0f23f3d91e0570006475cc7c2e45e200b05d8905601945e64562a895009a20eadf0529b01f8feba2de64eb69a432a, 0x5bd62415806544a8178a8b134a6f3200fc7f5d15be0a14ac2158ada654d240d4caad965ae8b3615d2d12ca5796b5229ea1e47e7b07ee4c4d097e6949fcb82b80032344e7c122c781fa00191802c163e2b9ae45bd62415806, 0x64ead4668a515c9825a2594af5210f23f3d83f7264c64d0628fb90128420460b7088727cdc9b33086c318afd8ad11d94ae6574839159ef3367758f4795db0c966a022003ba0b8020000b00247220200191802c163e2b9ae4, 0x69332b30571c856255029bc26cd5b803a082101c5b7927275963ac96205ac01006000c8d788f8056ca9a481a9955b2cb5d166cb2ab980200d6255029b5c982d45aa25bcb684d664b1997b21107c7e03d5bab1ae8d2305308, 0x1382b819882568509618cb56c2940033c1042080005536edc0570005ea3a6e8b36654d266566014a6dc42d8a64ad38da8dd1b95d954002b24294000e9655745db9a0392dc2c534e082a85648a92322940032222b7459b32a, 0x2738f71e2a7642c5c4dacb08000191abb1fa00191e3715a00191571c820aee8b36654d26655829682adb438ab2c9a53025e97b2986927d20d37a95d5ccc18713a534a32996a90ad47a01874af514a1b16c2a12ae10637ab2, 0x69332ae8b36b052d12f4bd94d65b2082b15698134e426d0e29d7a4a4ef5ac690a5a699813ed95c476530a10617c32e95d5c2849d01d5194cb5488a84069d628db9c976e10000322b2a0e94e623b282b70a0fd080105c5b0c, 0x881e39d6b40934ccb8006467c0c580050e62cb280030a61329163000c8ec9586c378fd5a96715427177b4751c58800323c3e57400323c3c4b0000d251e348001041a434800283b0a34800323c50bbf1929b14a0019132a, 0x4b295cfb9a815d13c2244393e7faa423f330404cb800654d240d4caad80ac828d2ba2cd8b298b48a65deba3f3310b4cb8006467b0cc0000564146924531606acb269ba2cd9953499946df0460747b631a71f73508ac5744f, 0x93e6687719f02529d4a0b1807374c8a6f4e12168a236024002279013fc67c00323334668001853d88fe1319a0017459b32a69206a651b7ad965815d6920a3491ee192bb82303b4e04eb4d8eace581630cbe4c4d02ae5a4c6, 0x15c110024a288709c774044b1464e0860334cfcd000057c4c0cd00047e662169910017459b32a69206a651b7ad9658828d22bb90815e08c0ed3813ad363a8f6c664c1569a25a4c64b295cd422ba902b91f99808801251443, 0x2bb82303b4e04eb4d8eace55e5a4ce23d258b4b0cac0336b94b6302520ca9a4dd166c06815d96ad9328b19975aa048b2a69316914c89a07ae048005d166cca9a481a9946dc828d22bb9091e92c5a4a4304607b18d38d422b, 0x4b07f901d4821f31644c684bc6c0ec42da747392031121e001919eb360000822fa8a711dfd90f21e002e4ccb9986a19b4a896d2f2c6a684ae97ab1560a7c8a0ec1973400008245532e0025bca94d258c0034768b5a4828d2, 0x28e43c0032a69332ab659668ed16e8ca33ec4146923d258b494815dc1181d9b165316914b19a8456dc22784400868213c733083c087c04a0c6d1022d51e00015f12836800239b2a69332ab61051a48f4962d2c1181ee8b36, 0xc8cf39b500065595349995659a3b45ba328cfb35120a3491e92c5a4a4304607b18d399b0f098497ab15601007611419735069c4090f9992a58884446c5e935a2a28451e1d8c74dd33a68a491e0002b3dff6da51c0033c, 0xb2d5b04eaaf6045a4962d2336b94095d166cca9a4cca36e3c0ef98547e656519f65213092f562ac07611424732e6a0d388121f3318884445450a1e8cea0c5ce57a6e9b5488b30617385cc0023636a5e8ef9df000c8e129df, 0x63ab9cb119c2d82d9a881268b5a5672af2d24b1692c0336b958132a6937459b56c9946dc781852e6594c5a453223c0001051a48f70460769d1bd50ac9c32c605534568f5a4aeaa204eb4d8eace58059d739623385b05b351, 0x3c01d9d737b622010ca24090c788002be27e780002be34e69c0025927e7483b1919a29253ad34ba069c001c30c44c5bd991000111ac174000a1cba1730004146923dc32c60b38aac1181da746f542a896489d2bad1c13ad3, 0x2528cfb56959cabcb492c5a4b00cdae5604a42c62454b77d283504c9a968b985419c6a115974c8d2db242583c5512a31cf43e794f100020914cf2800ba2cda821b731728d954a497373d34a57a3336ea25463821814a1a7, 0xac076114197351937279eb9523c0005c9996d259b49ebe896e614d4ac55813726b4bb346672493d6001945d166c3c2e6c9e20a3491ee196302a9a3b4565459f0460769d1bd50aa2592274ae8275a6c75739623385b05b351, 0xa7d872a51a84567403a1e032eec44b8446b919c59097000af8a31460004146923dc32c605534768acaae8967c1181da746f542a896489d2ba09d69b1d5ce588ce16c16cd44094a33ec4b16934966c3c24f1e296530a6a562, 0xca2e8b36b9b279954a33ecd26594c29a958ab026e45134524a7ca694dae85cfa4070430097c9e9513864d9c693d3f55aab29944b800ba32c937cc2c1181da75621004146915d28d5811ee196302d89609d5a4a41954b7, 0xbe88c4f2175bea79cf3800bec79d1b1e700079cbd4283ce001439752ea001945d166d7364f4a3654d266a5644dd34524a7ca694dae8276b9f2929026f3821825b3b1088788005d1946cab23d654b5972834d24a89a2520b2, 0x2d82d9a8812946d16b4ace55e5a4962d258066d72b025202719534966c25cf3cb735078a5a647aca304b825a315971f24ef1da9269f4ea4af6c04b800c1181c828d26542c8f11a8c9a79f279e7000c8cf39e70017265256c, 0x33f3be73a6f33e0025449f33e79c0032a69332ab6596c1181c828d2ba2cda5a4c6aca95cd42686e01125449f4bf4f91f99833e788000f0ba24146923dc32c60b38aac1181da746f542a896489d2bad1c13ad363ab9cb119c, 0xac867cd408121f3325b8443be50a578ce4dd36a911660c0359af19f000ca9a4ccaba2cda519f63c497ab25aeb3965b046076e0110cfd3e34095ee34a69a29b8cf800999746d759cad965a519051a4ca91f9983ce9a25b5c6, 0x19c9ba6d5222cc1806b35e1e0000828d247b82303b4e8dea8564dd166d8658c167654d244bcca36ea88cad6cb2c3c05534768a274ae8275a6c75739623385b05b35102528cfb56959cabcb492c5a4b00cdae5521630f125e, 0x8e60100019f654d244bccaba2cda6125eac44146923dc1181da746f542a88cad6cb2c3c30cb182ce2a96489d2bad1c13ad363ab9cb119c2d82d9a881268b5a5672af2d24b1692c0336b95481a810243e664b708877ca14af, 0x24000828d247b8658c608c0f631a712c2baca9a4dd166d1bcb38aa542a896489d68ed1569a90ad209d8eace5ce671601622d82d98135102528cfb097994654db99f98497ab15604503c1b81970880a4cb1db998c4402246, 0xc4c25c00322c295c5a629b541626b8597b08a884f027b1999014b182d6cea34ac359cabc14800c295c5a6589c8b8b5880245b40a400322643852b8b4c537625856355f883f16b10048b681380002400ac901200000852804, 0xae0ca9a4cca66d6304d66463041c07af6586abd670978d2c7478296ae8ae8dcd915e01107db7059a5ec878006458514dd89c635c5a6570516b26c66646311a4b58021e000191614ae2d314daa0b135c2c609acc8c6007c69, 0x663c5718f000c8cf319f000c88091691383a5a717b066aa55a09a586ad8cb000232048bd800ae25757a8e9b14d38abab22d200191d902ba002e8ca3c2804887e2b51609c87800645626e8ca3c2804814995ae2d314daa0, 0x360b0cade3656cb216e62a5f663d7f2ba010c75f132f47ca4c05b2c3167761ac872945b8572ed02042cf1010000af8f11e2000680941e20006dd04bf9340001915d166cca9a4cca94797887d96b227845bd2442067e3cc82, 0x32d81f043172d35c4ae8e9020b6167e0e91cc68b6a8aad2b8d7d93a06ad0008000645744204a321e65b03e0843a04ab895d642c5d65969138cd99534999560a5a0ab0565957a8e9b2c9a5304bd94c5ec19a85588ac15a28d, 0xb283a54e0ad2064b0858fd5a2b041b29a5700c8003226423a419607c10c5cb5b4b2064b0858fdc42cb5932c1018a94060006478688580064640c8180008043ee8ca3ae2048cb607c10040b5810000c8ae88409460499090f, 0x1160015f08b116001919992580019158a08043c08032019656cb5d19460ad9b32a69332ac14b41569a7214a652f82598e5e60363c81c9fa484212c060a3242c002be20640c005e69472d25326026330e63cb04d040c00595, 0x4114490b000c882010f020032cad941d2a7056d96ba328c15b36654d26655829682ad34e4294d628db90b1179781b12c60363c81c9fa48960315196ee70481800646c1896000644a8acad945382b49603701022d7a2c3, 0x21e3a40830c542d38bdd9420626808000616a8950b0c1d2a707ee3dc798e08183752040c00104c0c40c0004021e04081af1c7a04000322021656ca04021e3a54e0ad6420301910369d8f2c609a116c5d9d10b06d8d9f1103, 0xbda63e6ee5d9c89f67fa5d20d544cb000bdd7bd37df031e0000801a4a695283040000ca9a4dd166c0424f01ac9094e51dafc8d41924840b052d26a10f4f958ab225b0200029a5364de43c005b09d13a926040001744204a3, 0x4ba238004de9bb566ad2704cb34ed9a564ba004008003327992752bcae79c00596ac559134d524a355aafa684fd4526ea773cc002b2562654658ccce2cae9452755232c00137a4ca6666400040b2c0419564699927ef5a68, 0x3f60007c0323e400191004ba2cd97a812cbc5a59c1f00003a5862a169c40c8cd73152010020001d2c31a7594206268818004aa9769d1ec000c88205964d2ca9a4cca02137ad88014fc9f458d5eabf4ae9226f4d023aa8cdb, 0x240a72f06c0c4e206f0006457459b642cc2ca9a4cca1d27c2ca0d33e40e2cb8cf1bcf086f000644a72ca5951d2ca9a4ccaba2cd8cab3806d62b02e3dc782681c03800162ab761ec360e1501fbc40c5c7cacb07000082615, 0x536a82c4e61ba2cdb211950dcde0dce311e025d856355f8c0c128f9000c8887e61654d24204cab2c042e8b36ac5591349964b14f6b94a63cf3304724e20d5493ecdd9ea9bd386429a745133522a1ea50f64ce1bd6270a29b]
private def sub_c_0_2 : List Nat := [0x5644b0a11b715cb9c659f05e53a982d794be6aa629fb0001b8e5b783e00030488b3ce00178e3d32c0007c8e9654d26651f03e40e30488b5e38f41c000b12a830a29b0240a47c9cb1e18c44be2b04e3e400322c295c5a6012, 0x6638216719c62eab6b7b37530bcb10837634c79480251667f3151dfa2943ec69fd3be0005ba2d3548e10a9c288c7f4002d7684458fe000644a72ca8f91d2658f3836ba2cd9953499959780200cb282b45f1f2c8497b30841, 0x172665e255158fc2109d998a40221fe000c897ad711d2d39519576411bd5909c066aa55a09a586ad8fd8006440402010f0714cd3826f1f201074b2a69332ae8b364bd65acad945387c856996642030f38363f6d3ac5607, 0xae2bd409169cbcc84ae89c3fe5ec2083315cad0412c3284ad865da79bd3a900a4e4bf56e62d564a25ec005a3b4a80400322ba2cd9953499946dc021fbae23a730ad859ea5e470be396c60ff09d285038671ff000c8cff1fe, 0x9ba9f48352b408002b35634ba80c003499956593425f93e809010003333893ee579ea939010009c877ecf5a03be002d3cde40293a7a9df000c8ae8b2a692102653361bc97a6110fb5d673210f91d20101c533b3c9bed01df, 0x93927d5daaa99507800ba33082032a3328126320249c93c8355d4a282400199caf4ad01000ba33082032aacb315021992f6000205d1b5d67195349994cd86f25e9845ecefa02acd31501999408378005964d334e50277, 0xa569f6acd5a4ca5ec004ddcba9f458d5eaa74613297b000ca8205d1b5d6706f5c69695c99b34999495e615960205ed3420999927e5725f4089be6ee5d4fa2c6af106a309944755311c0010250db6683e95a7dab356932a04, 0x1bd71a5a257985658085b111c958bd9994048126325dac74e90488e0009a12fcd24120012724f20d57528a040000419534908132ad888e4ad746d759c1bd71a5a57266c95ecb4cc98b6364fcae4bf4e92e97b4df436d9a0f, 0x7ded5c7722a5aa098770000be17952a2a000c887c804ba2cdb2132a69332ab8af50259799095d2d27fca10414500013526bac95992fa110017466132a4089466302a4d345287a684cb550bd800ba2cd99534908132ad759c, 0x9943b9450423cf5c57a8124519799095d2d2208ff8ae1dc00074b2a69332ae8b36b286585f1e7285978f38006441007c8041d37459b642654d26655960202fc6a0e17768a2cad9453865856b2101879f0c9852f59798bbdf, 0x7dec5cb72cb5ec26cadd8a2dc001910401f201074dd166d90995349995658085715ea0486688519d9799095d2d2a15621852f4754ff8d41c28a02f3650e21c4001044508a0005677708a0003220803e4025d166d90995349, 0x11d69e724de99c77ecf26f4e09387c838b413a87480440356cbdccc98b6365724f20c8268a26941f5568c2115294e877071b286585f0d319ec84c297a2dca296205f0e6319b2871000c88cb321b2b65074a9c15a3870cbdf, 0x4fa5ec00537cb65b800040020ca9271061bc9f5384dd1bc00038840020caa724de4e09386f0ee00196698ccc49e378004e74de9c29c8c60009bd3853911c0019110f081746d759c654d2665596020cd86f5c69693092bd72, 0x82b6304b4e0d9628db9c976e8b8001ffba2cd99534999598167d94024018022f50825a4a10ae1048a8005d166c33cff9ff000c89953499957459b2cfb2804866806232010b4833568ad9619ff00033c65e2b19e002ae55a, 0x66d330156594982c689268aa39313c8710001000832a0e223a6ea7d00c9fa6655f404938030000800403888e9ba9f6e8b3618cca9a4cca1dd980878de2dc5ef2ed5f3fe8a91761400c0180032a69332ae8b361d20105f142, 0x946102cb01066d63e514b01621c40032a692102655960217459b0064923184702b9bb4d53f27dabc1c525659a732893a0b1a269a7260ab4f72d2a9a594cb460030006541000800649223a6ea7d4fd57d2753518c0aecb5d1, 0x69332b30642b2b6514e0cb1ca2b5e435917e5081f30c544d383d83e0001000808e9ba1c5956591bc929014e4a6a9313ea7eabf744034a30576599b263163436532684b397e5a8ee001744034a30200a8450b11bc002e8806, 0x58652865be507a002b88e97164d84688518e339dbb797aa7244ad8a11a002b88e964ad6446bb736e6e2c50953630584680057c4d89b0006455c56c2cf69c2fc658e55e2f2190c8e2dc00191e0317e0019132a49e456e8b36, 0x49938a95a58a740f6b82a0536cd4e9b790f61dd5103d000c8ae8b36654d26654a315697527a4c9c4457306424c00ac7483eae2bd4b707b11a1b150b202af1bdc73215640f4b289c36e2b819b79354209622b43acc64a10eb, 0x4fa0413f03dba201a5184065443ccc838a6596c1f00000c1000832a11d3753f27dabd57c38e591bc928774a750529a5a03d07a001915d166d28d304b59c8955953499959829a02b156e2acb269c8497933915a27492c7a68, 0xc843a4020ee5b1825a7079cbd6284a895000c8874915c8422f2f07b12b628fdd95b287c8cb09ac78030858ee0006dceab7912a00074af511665845800ba328c15b3694ea0a534b44ca2ae9126911a002db5331040006f071, 0xae23b8ca87b2166e7188f012ec297e56a620c0cb580200400191614ae2d315057038ea6ec4915ba2cdb213b76f21a8eb28b5938c6c66646311a4b58022160015057038ea6ec4d84545988dc86a0a8edc77000644456e8b36, 0x4f822c006091161c40003dba201a5182b654d24204cab2c0419b27e4fa1c46f55eabe0f9255324de9304152d11a2c6532574b228a5ae5aac69a290a6312a00a7c5b11e00f8005b4b663c00032a69332ae8b36b12a830a29b, 0x20102cb32a6933280303d07d37537a70b6774651d380703c2db5b7116236add594c693c4508d001744034a3080ca928ccc94493d3297b11a0029c5d19460ad954e2a654ad2c2804c893edccaf963452dd2634d0996ab554, 0x2162aeaa90b000c8874e42cbc2356c34e0f36286f10b0006dceaa281bc001916610bc1b9c408d0001001edd100d28c0803e9ba9c137d380700ad953499956599b0f0b676dadb88b11b4b528a6694545132a6915755445800, 0x56ca9a4ccab2c22ed8cf22174c927a6405422a87d144c69a2add564ca9f2aa08b00174651d380716599b32a21622927d2d4a363e5810b000c8ae8ca3a703e438804056ca9a4ccab2ccd931d5b4a3332c7ca249f4514a269, 0xa1f34c9b4af49f3caa8a5d26c0019164ccbd90acb29426c9965ad544bc7b26716e0d4189c4136000c894a6425b0a5da7060b14420b70004dc2c66ea6f4e14e4c9563ac29a09b0000800f6e88069460401f4dd4e09be9c038, 0xc840aecb136a1b45290a69157318ffa2a5b0d383cd8a1bc4d8003225281a831388454002ad55549e7fc003221161001edd100d28c0803e9ba9c137d381f21c4020e907198415b2a69332acb336b1e9a128e4c9c54c934a58, 0x4df4e07c871cbc01074838cc390815d9626d56696a4f5000a94a2344d193134d0f2dc1b8313881160019165ec8534a86a58455454b7234000c8845dd166c01a51b2a6921026503d0200fa6ea704df4e07c871cbc01074e61, 0x11529d3acb44bc98055a69a2963cf32344801b923006000c8b2165e0f6d19230006443a48ae6152ed3ac51b73ac72e062400015689b24f4a34b51a000ab957927936000c8845dd166c01a51b2a6921026503d0200fa6ea70, 0x21965382799c80400001ab2c0ac03443ba2cdb2b51b4d150530563c989a69165f94f9499524932537b29a4e4089faad82a4cc996aa010000c8995349ba2cd808040b2d328034a30579081e83e9ba9bd385381f20e03888b, 0x49e98a5488b00099d32d5d1140019524a4e531a9d2790800013064ccbf58e7227907c0000d443cb365ae8b36cac0ad952684c3932a0d30abc9a72fa67ad72bc1e80003565803443ba2cdb2b65205746d3464ca829832fd63, 0x17459b32a69206a6566059ea6d170cf45c0029aa4ccb2ca9a481a99565815dd166c9825a25707c8242050d9c89aad8d3ab6695845269aa69469852b4c6228005239402289b5504a298c7c88a00022eaea801f2002aed5b, 0xb67280a022e024a883885e2b004800322ba2cd99534903532b30294c841897111c2b0010f386cb2b5c4091fb5985a4d50ae024002e8b36654d240d4cacc03a402240b147eeca1e719679c001b7392edd20000ae0a80ac158, 0x4af4eadc08a0000681c24ca6c5000001aa674d01c08a0015072f83d000c880832a69206a6559600d10ee8b36cad94b2102bcb29c26ed354fc9301e88a96b50504d64a7a79934a5749d48ea3a944ce9ca9550d9c96c730256, 0xba2cd99534903532a5a257b2c0ad345b14121029d514a70959348389c731adb26249e3c11a559a436d53294000006acb02bba2cd803443cac0f53432a69332ad8812021948452702809da69514a1a82534a111e02aedbcb4, 0x654d240d4ca4a357aafa6312b3e00100200145e90a72a5a946af55f4ce5a4005414c158d351922800000932a69206a6559600d10ee8b36cad94815db107a9a04524996a9812e1404989dadb4dd1e09fa8ba724ad38c45000, 0x12a0000d5960577459b443cac5013465265545e672724934529c4b54d20e1304c62d298927cf20540000d0068869304501202165ae8b36cad94815b2a4d09db2e4dda672d53f2604f05a40152daba9293182aaa099c01000, 0x40aacb32a69332815a09ca52d12bd3d4d54e81c4de4c63e54055f4a20a8005d166cca9a481a9952d12b80602004845443cac5000102ab2c0ad04a68ca492420514a709a41c4c612a9fa9952d4a20e00032a9e442d27d32, 0x49d6ba724f5b39678efda0b440680032a6937459b25e9940426a01200132e4f34999404000006654d26e8b360340af29443cad65a65010024228a00024120a9304b53cc925274de0040000301002422ae8b3603510f2b140, 0xb2d3d53f55dabe98528ca8056000014e1654d24155b0b637459b25e65127ae6e4f4a99367f65d4fc93d3855bab534d32db3a3d73ee827cac95393482b001744014a36553792701ac9e95326cfe49e0a80032aba200a51cde, 0xb14724e0b7a216000388e92161b92058a3f7656ca29c3e4658060ad56442c000711d2b61a706cb1490085800a569332e533ab1545382694bb34c4a80096d2a13408a00158ad10389cf4d13e04000167ad00380000080302b, 0x528f09d89cc2cd83608d6f46d0e5ac759ac40129c55b4b5181a273ee87a291e7001852b8b4cb129326928b54599036060630e3c608ce088508f3000b126542a6623be001916615297459b0040e242ccad955b07ec3705e, 0xb62cd92f0060802284aa614a34a6a9d4f4989a52ecd2a6d4366dd14a47282d9a944e139f3090bae0a830a29bc266feb89df3cc1642f3706e86c48e1e7b2e3346e0d5284f286090b000c894d85ec295c5a65705406fd955d1, 0xb147eeca22e17c65400562ac08b9170001d41f0a3a2e0001c4020e932a1499039b32a0004007cac289c000711d2b61a70530f36286f1e70002284aa513cc0029b5394f877c00322ba36bace59665400a5182b49cd24155b0, 0x216001439803000008224648c002b3bba48c002b82a03aecab09a9bba21043e23448000082234468002b3bb44680019524eab5565a4db0ba2cd8f399532a001910710083a59524eab4456acb49b617459b2270821ecca8de, 0x9bb566ad2709c695aa3a575054ea9ea5d28c77cf3195ae16255061453784d201d7ae2a2d5130b1341e44058ccc88d12300f63041ceb3035fb8c55d0368d2d41842fc5b45ad1f81162e878c02b156e66080953998ea72c83c, 0x10003d8c107468918eb2c9c62bf634aba06cb68b5b50610bf18ba1e3008fc08ab156e66080953998ea72c83c2020026ea70b2d592b126900334e91a564ba9a29e001000c8acb32aba200a5182b49ccd9a482ab609780310b, 0xa61e44039a088dd9b811c2a78ad530cd1825083c800c295c5a6589ae199042318284304a980064442d3f4dd4e077f0a571698caae880294784d4daa0b135c015a4eab55659b3490556c12f56048075d45aa213563332079, 0xf8dd9bf11c23007ec646f5b4b501201f00156528cdd4ed852b8c16698a6ec4d70614a9b193d05f83056d2d411e07ca10240290060105452285a8319536c07c001048bc654003224a251b0a57165584d4dd896936c2e8b36, 0x75623c001e70e23a6cad945387c8cb00c0a62b5590de0f200191614ae2d31955d100528f09a9b5415c015a4e2169faad1159ba9c2acd966920aad800666c518ef9011149d928e59aa275c3cd97b08a8b3102919a39ceb041, 0xb9f7413e564ac49a40f800644caae88029460ad273490556c2d8b364bc01885a7e9bb566ad27022a004a31df03e010389e71001ec3c9fb547629789d51bc27019b216fcad0c295b2a823e532659796cd2650b0020012b848, 0x159ddc901000b10758e17e2384000530c01b1da8e70009a535d071bc000388e9b14d38fdd95b28a70f91960182b559095000d26d85b1b674793f08a49825686a6111e0013727c9a21e400525ab3569382654cf3c269d20, 0x93cca2e681f4fd38d38564ac401a8325a96d93f26e5b4994ad28d4f1bd36c020590e23a69a5b1a0f6cd895713f762b03af136e270e49c1c10c84ae9852cac5d658e75b00cc310e1762406a394a0d0191cf90b00041080901, 0xa8393f26e5b11f590020952169a4f34dba9e25070800644a50388e936e724e08e7b2ab61901fb13818b03af1c10c84199852cac5d620e15963aea3bf10ec7804a37b128001910014a800ae8b36654d24155b04bc0ae51a4e, 0xbc1c9d8154001852b8b4c53762475e2b54d8c8668d5182b696a36704814c2a2a42160030a571698a6eb858c8deb696a0241d6000015d10032792a336654d24155b04bc0ae51a4e6517340fa7e9c69c29a07900d41ab125a, 0x5b4b0d8bab72ca001955d100528f09a9b5415c02c90ba0e178dfbb12160019132aba200a5185952984d4de14541626b8349b600199b5cf4c34342f1bf6e8470858290a6eb8b2d4734f8c44be2b04e42c001ac2a859400059, 0xc17459b32a6920aad805352800a51e13536a82b824e00cd9c6a8d6a1a6fdba3b175c4708ddcf362594d3d4739cec038393272b1d882da5a88a4fba208a41c000322c295c5a65895179918c570b18a804d29bc62b2634aae, 0x4995c695b4c4a353c6f4db52842d45aa2cc82683006c63003c838c119c1c02229252c470b3ada6907dc8dd470ec781c8a611ad41db91bf1b9014809653880040032239c4f5103fb23600191614ae2d32c4a8bcc8c615106c, 0x6456270a571698a895057051626b321076316314dc692ceb397b2af58607c00322ba200a51806654d259b3280556c12f02b49c0064f5cdc9e95326d0603e9fa71a70cb74d03cd64ac496847d411c32dab85895418514de13, 0xc295c5a628bcc8c6150570134a6c07d74610d21952da3ee41ec6631592bf58baba562adda818bc149157306c3bab36399b4058d4c6e00051589951614b135c193ac0336b7d7311201b8b19834116c1b000551a9e94415800, 0x5e03ec00322b13852b8b4c544a82b828b13599083b275ccb00ee9f18e64e400322b13852b8b4c544a82b828b13599083a9b59c037162af661828892ee2360015f0e11c2002a4d4a27e1d8e93751c200191589ba2cd951053, 0xc295c5a62da544a82b828b134a6ec4e6401ed2114b18ae8c21951f7b183707091b63a3ed5d2cd6a07612282c8900b000322c295c5a62da544a82b828b134a6ec4e6401ed2114b18ae8c20fbd8c63aae9a82450584e5618fb, 0x1852b8b4cb12a2f32318544a82b809a53603eba631592ca4b580e2e65d17011b001852b8b4c5b4a89505705162694dd89cc803da4229ba2cd829b18182ca8fb82c524110a13533683ed66bfc3b00b0002832443ec00322, 0xc295c5a628bcc8c6060d43a94a6ea4876c26a80f03284bb4186702c238a482214293d7348d9d22444e6e7cd1a409d4b3d3649848800529a54994b380057c6449c80057c48891000ca55289f9d20ec64668a494eb4d2e8122, 0xba3588a31d7100ff11a11c088a48c280064401800d4a53752551076c295c5955d100528f09aa0b135c0f034966d2d9024deb6097815922ac4518eb880468e5822174000c8ac4dd166ca899534900528c034b640937ad8053, 0x4bc0b2b054fcb89469582c000c8ae8b3600d52595349b6095d2f53eb12a8829e14ae2d3145e6463030550570134a6c07b485b47dc014a3c2697514d0619c6152d02c28447022292058001912a2c295c595613536a82c4d70, 0x51626ab8b4c5376273200f690c62ba2da20e1d9956133c17459b25e4af4fab156028c75c402297f865dbe91c62e749492b7c62bf705329574c9c073303160032308ab2c96af49850005d000dd100528d9534966c8126f5b0, 0x58bf326cb79527aecb4ca4d2978c5d62ac0044eb88046804400614544a82b828b1355c5a629bb139900780600352aa4dd100528d953495b4d20fb9740592a0c298b9956c2d94de956938832669f20b000322c28a8950570, 0xa5642cc880069332ad85049bc96d0254330a62c00562ac0900ba000ba328d9534966d9365bca93d765a652694bd58ab02400580030a571698caae880294784d4daa0b135c003001a95525a4b36516a8b3209a63003c0fd74, 0x4ea044005d166c01aa4b2a00528cba18b4af4faa549e4b74192d4b64080acc8a6932e6600026b1bd4793bcf04eb4d8b3a4c32e001955d100528c0325ba0c96a5b2049bcca19b5cd93d524c5a57a9534e6dd194ef49699a4c, 0x4c29329582c00001aa5549ba200a51b2a692cdacb4ca034228b1a574094f934d1d4d00ad2ecd34ef39e9a27503400003001a95524095d100528d9b32a0220b0ba18b4af4f8cc5960349a44551d4089a015a5d9a69de73d34, 0xc8ae881a93c0104a8711d201aa55493c000a51b3665462d2b9b7a7c96e8325a96c8102c82b05865e8ed199a736ce0a775294ce9a507392c4873d713f6b60311745544716618b0001783b3812e800134d1d9a69de92d33, 0xade8154c2f214e8cd1c31a892854ef80064401074b2aba35c4fdaa317ebc567b2117c3aa4728a3fc1f4a39dd00093927906aba998ea800a6c81126167358002e8ca3c9b2de549eb32e002e8802946068c5e4d96f2a4f598b, 0xae27ec2087644ee0dca91c2306d0cd2cc8127288c000ba2cd80209536f278e08711d2ca8eed945382f81b1df08204008000b9332da4b369848b92f4ca021350080006446599080c3e4a72ca0951d2d3998e0759c673042ad, 0x28c01aa5549ba200a51b2a692cd99449eb9a9b83ccd1a69742e7d2032e6b2541d59bd6c008257a7c04000536ba327ab0562946ca9a4db04bb418081182ce93927cfe020001915d166c0104a9b74ae706b10713c0caacaad8, 0xcd259b596b5d32a73d9c070041384f0cb222ad15a49e56992b5a8b556a408000a9352941257ab55729f5a24c29a68e81000004ae880294601995001a935280898b0216bace0409ea9394155a00200191012002044c5d62, 0xb121802981fc295c5501e052973d309a77225948d8cd08000000d65ba3308033360082544a011000ca92527998c040005d100528d950120029266881093c9bab25624b77d27864d4940040032aba200a5180149338527012, 0xed9916d31801e100608ce69141c3822937e111bda923a44706e011000c8ae8c9e00534400b2a94738527267aa191f2c810a5557128d2969337ad84c24993bd2d006ab423c08a9b968ca19b5cdaca96efa64d4ee42d51076, 0x66d7340898ba3242c0f92208000191001968782e8cc200591d954a39c293a68c9e4cf57128e59aa004294a4c9de96ab2a5bbe99353bb499bd6c29555a528ca19b5cd00c23c08d70b12a830a29b2175c545aa261607c4d060, 0x9852d0014a365538668e5949c99ead550ab89440852aa529cd264ef4b55953b840a7a9aa83d0d4c2040005d10033080164765528e70a4e9a327933d5c4a3966a8010a5293277a5aaca96efa64d4ee37a5a52a4e737aad328, 0xc8f30b27a544fc2cb26d069c69dd0225acb60ad260dea5736d35507a1a98447800a4b566ad2704cb34ed9a69a3c1c00032aba200a5181049200723cc296801aa51973169d502198a694d80fa760564882000000391ee8c9e, 0x358932d9d0b0e000124a4acb210000002c9a65f2782a00000723dd193d30a5a002946ca9a4b360209242002ac9e950595b0b639352ba040e023d3f53d9c69d44a0100009de9a2714949e659894000caae880294604124801, 0xa322c8748040e22542c9b7392705890e7ae27ed6c05e2e8aa88e2cc02200000d6500465ee8cc23222c85900024407c590000200065a00200c9513f5069c697d38541a680453a811001566ad2514cb4aed9a4ca1623c00536, 0x4da986b2d074b69de784e34ea9faa50dc00147a85a4ca57435308b2000c8808001c8f7464f4c296800a51806654d259b4deb616c52b811a9465cf00704eb38668e59504a52a855c4a34a5264ef4bf59501a7705837a83d1d, 0x200a9020409bd6c2d887011e0446e55c4a34a52610b16543536a61acb41d2da779e138d3aa7ea94040005b31bc97d36cd2216000478dcb6699694a4c1bc97d36cd21b8002b2d634b69ad354db1bc00059265a5293295d0d, 0x9bd65845565ac69753482ca2936d3826a9cf5053a82c001378452684c3596b1d2b4ba9a52602c94134f2d8700009332e533acb58d3ba5d4d334c15000b2c924206599ce58d3801100174400cc296800a51806654d264f647, 0xabe94400800ba20066100602165845002946caa6f02aa569440d559034002e880198401808596114ca8014a39bc0aa95a51a6ccda5a34999495c3850d9a40b12f81aa9e9faa9a5d4d338e6da704d539e9ea7503400286d36, 0x9729e8014b265493a70a4900c0480827c4eb592a325b4af41003000a69740080000035b0015d1964cab23a04c9b31afa25b00c002e93369472ea5ca59004001955d100c00a51801984042cb08a022069272049ea58d3f55d, 0x38239ecaad86407ec4e15734e5d303af12398219083358c8158bac456808d7628cc6d1755d21b63a06800322ba2006b649e5292e4f00026555c2c4aa053784cdf9ce2a8a88300766f6044005d10035b24f4a4650cdae6dcf, 0xac89852da69bd928020012000c8809006ba2006b649e948ca19b5cdb9f2e53d002964ca9a48109bc1e6d85b1ac895d2da69a8951a834a09b734cf02755289de70b8aa4aa0aae261bd893286db30223a40207112a164db9c9, 0x36e724e08e7b2ab61901fb13855cd3974c0ebc48e6086420cd6320562eb115a0235d8a331b45d57486d8e80100004800d6cba32cb26cc6be896c0d00000d74400d6c93d2e53d0029652919501203492670cd14ce9baad55c, 0x49801a94810000cf1280060017eef9004000af88f802000c8ae8b28654cd9a48019492ca5c802ad89ea4f5cdb9e01809647034100084de0556c2d8d2b4ae23d30a51a8951a86cd2a527813adb39a20454a0e90081c44a859, 0x56c2cf52f8254d8600583a42c89ab141c000001086705d8859000cf0d4843000cf02182c0000040d006ab8985335b3a3c0a80055aab20180d0004080400900000204008d2900c946ae010000cf1258110000069b52a, 0xec1143c99a11e1805957054185309ac73af5c5d88e16215a91a385606b28b58690a05ccc014d7441400005912ab24818a92322c8000015436244a8433a0dd4478000021e550d8912a10ce09d080a1e40002c0e8181c0879, 0xb2aa84fd8e70000059107061962b03af10f810c2ce086428d1ba860ad0c5eca8335962715a1562b6545d58dc00191af4ca44a72d8c28505441c43e041ae0a8309a343ae1400000164591af4ca44a7526a51e096c616f6002, 0x2591af480494894e5b185a6d4d28651e0e014085aa20e21f020d7054184d1a1d723000191001a7c1c2a4d4a3c00083b0451b95c2c4aa0c2984c301d71c28d03e1651aa301b510b000cf0600c00001c06e0e70c02c86e000, 0xaba462f6a614c463e69cb24b49deab551aca9726da6e4d5430150000037d00264d0257b1a4cdeb616c4155290234a92955da6d4d00d646bd329129a7e96d5253dd4faa497270918b669aa6da6ba7c95e680700a04600064d, 0x49c93c8355d9fd38c034fc23898652253ca49c32dd340220a800001aba0188da60a9d55c8c277a684700054daaa4613bd342360000081149ae288c0000037d326812c8d7a6f5004bd8d240d4deb616c4155290234d295252, 0xbf79365264f9529926750ba3e558c580095527127cb74ba96eb05614d8558002512a97c6f6154000945335f1c8d47a904cf9497a529cb630a97eb15604d45500000149a04694d2c49c48800001be801326812c8d7b2f482a, 0x17c4380500a00000082a31664403252abb4a4835fbc9b29327ca94c933a85d0c32e4180055d49f7cc45c9c2ad7d0cb800a6d4a89b55ebf79365264f21f2a66026449933a85d0c2ac64400001054044910062a84daae55e, 0x94843e5b1854f7582b102a4a95269a3499bd4aad85b14b8975294e1a7c95e68050a3d6cc2800000262e9b534054d24c88064a55748324cbe329087a549812daa4a4f4f737aa7d52b616c52ea5ca7d3852bcd00a147ad9906, 0x9512c93410600062e9b1060a0944aa5f1bd92913310fa3d4825b1854f758ab026a0a0000c5850a5293aaea4fbf79365264f9529926750ba1865c280003174d81524cbe329087a549801412724faba140000013174d9265f1, 0x28d51aa2002692b6167a97c12a6c160e969c2f87030cb1581d7899108676f043216ed5a18b87e09d4f92b073b64a29529b7518dcc131255b465c0028324a49400567bfedb0c88009497b259268be7326fa25b316002f34b6, 0x706764ed93da7c95ad91a9c0ebc56360864208d76317634d2c1a0084148710862a4608d51d49635800000895086660749fb123650c88be352002b82a0c26738cc1a7000410cc19800159dd9998000005914b24b496eb3565, 0x100c2d45aa161851aa3544be200881d71232e1ab98a904cb270ce2768e10c4e2c43ec87dbb09d3ca7656953e39e72400001644933235e9be37b2f55ed31f2c92d25bacd594a31064e951aa20026921c8d387112a20021b76, 0x8a1055104a000c8800a4cbe391af4decbd57b4c79064e865cc580626d2c92d25bacd594a3546a88008d62a1516a8985880392a830a61334f5c5bb065cc8e18edb180f4128b28dd1d0dbc600c96ac1280032200359ab2aa2, 0xacc9b874000b609592f53e192001270f90ca00000d340a14d9265f1bd991af4deabda63c83274a892c92d02a4b7594c5806a55381271d5c99384254abb6697a6753e4ac128000014997c6f6646bd37aaf698f20c9d0cb84a, 0xbf43e4e55f5bed7dce50000a0013269ac02472800646bd97b6f4dea358002fc5f91f200000d36a68140153494997c7235ecbd37aaf698f9644192d25b4e9596a204a0ca06a6f2614ac326ac53e9a09887426ca4412800565, 0x155527a8096e77c005c5b7859c000010956e2dbd36a6814015349b6095ad88f0a17430b3a4e11601a701df1935852ecb741e324000c94d8976b00c90009d92dd6519277c001ddb3166cee800b31664ee8000a00a92a18f, 0x3c077d67a9b1d22f8750e077c77c00001644780a30023bea855102c100794ef80057c794f280027e1d9c19e5000005910020f8104393833be0000085019337832806b7c59e6702a3be96e5956121e95135d19953474ea9d5, 0xb7c59e7484a9d0978efa764b7598a30020e469c38895352200219b7c0ebc5c1b763318219093d3b75a18bac65d8b2c1a00838b8a91823a8d67140000108a105510410000aa59562ac043d2a549a9477cef800002c88a3002, 0xabe947235ecbd265c209c5618a8545aa2616724402a0c2984c0f89aae2ddb321db01f8c564b292d6798cf9e72e6600b34360ca001919e93ce001919e33cc00000b220821426f06549ca02afa51c8d7a40352f0549529a536, 0x99c95ed81d50009440355eab8990e2800abb56d31197001918835e94b059c005b09d032400534394196a20650000059104aa6d4d02802a0056e2db8c99d333a6f5be9d03c1270652ce7552f1df4ec96eb353e28c95140546, 0xc99512b34fb4b89629e1d50000042801238a196fb1d50017ce505f50ca0002802a6934d0251cab3a7765925b0ca324b3812c9a58efa9d5bec12800534a6d674eecb24ecd240824e32e944ead58a8aa00ea800002018e2ce0, 0x52ea6c74b4eb1410ced9d280c7ac00001644008209e95441c4391a73d6001911463ca200f480094738527252ab9569309df0000041504a0234cce559d3bb2c92d92200cd2464a4d0a0040091d54a2938b1ccea613852b276, 0x12a6a5c1843c0ebc49eb76c10c85631db62e08d7631a6960d00420a42085f1523046a8ea4b0be000005912d859f8254d82c1d2d385f0e061962b03af132382190873ad0c5d452a551809812b4a0e60019100128c008f01eb, 0x28c62c010730822fab8589541853099a739c6feb8872698a2d5101fb1826b320805b403dbb01e69076c9ec613ee83a0c81e0004123113d00000591041b3a776595ec4d1596b31462cf51aa21acbdd91af48020e272440072, 0x2c8ace9dd96496c0f5ec4d03a0b3d44a8d59ab29eba3451b260020822fab8589541853099a737f5c43934c516a880f89acc82016d00f6ecd20ed9b3426b262ca060e600000b22b3a774b3d44a8d2caf6268acd594f58e8, 0x356992fa4eb4f5827aa5c09400000d33a6804415000644004013490541402501149a48a998c900c72ace9dd96496ceadec31659cefa6826d59ab2a6628d42e8701ea7c1cd6c297c12a6c1607e1d2d3ac50433b6dd80f000]
private def sub_c_0_3 : List Nat := [0x2c69c13f55da5e01825000003662d759cb3a0e2cb0504ec58d380734fd5769780617c00000d5b00c9467a5544c01cc00001b4556c034f4a9a980280000020a80f598b5d672ce98f070d2665596c8d2a0454b6bdb68ad25eb, 0x6d101aa9c9389e80000207acc5aeb380aace83817d6880d4f549c2f80004a03d662d759c05567487d36b2c9d845010024938b1cf5aac9f928d5d17c0000081eb316bace02ab3a43e9b038b2c1280801249c2fa7ada2, 0x9e93848e0120000040f598b5d6701559d07165808d3621e930454b6b456913d81ab4d58ab024eb4e9727a8be00007acc5aeb380aace838b2d4d88784a17c4f53b08aacd504092692ce58e50501caa9769e04a0012db2b167, 0x4fc470005d1b942f8005ddb8a078250000257c6fd84003c0000081eb316bace02ab3a0e02524d244018095a227b5340d4f449c982708120000041501eb316bace59d17c12926d374e0488035962c60489b08a2f69f52724f, 0x392728ea8009469692fcc3ac0970e50003929569e25c4f3598e4800a955053925ca78724005bdb7d284d48004a89c2719a70000053f01a49ea0131ca52ce00000ca349b380032529fd56d3f12200000526ce000c94aadd5d, 0x4b4972ab1fe0016ee519a998330d2e1f60016f6df1eb9477a3244be976954f88009472e25d2553d6002add5d4fc77c00001b982f8b95d671b93f26a54a0a59e7e0064cf3ea681d502275400253c9f9352a1a79c60ab2d9a9, 0x9f547e6ccb3422488000019489f80d24f4c72a9078000037305f4a4c9f9352a5053be01a704fc0229f8aa01a26ca00d49f69669692e55640800000dcc17c9532791ca0a48b269d53be01a7e27e03493d401a93e27da59a51, 0xa63a4b716e00146687a744380000081aab85ed30ca8ca59672b2724fd51d2b8a2aa15553ca1b000006cc5aeb3804924ce79c20e1275a203485800001b982fa52254c9f417269222392b10220f34f3f27182a00c99d25272, 0xabb57d30a7d4a32a11480027a1409e800002c890b598b5d671a4ccab2c049248020356881c53502339b2121b00c94aae9974fd2a72924aa7287289d112dc1050f5840e2a83099b921489c00322c859797121e000b6304a9b, 0x1c8ef461000356748e1c0547000000812493386aed5fa620193ea4a9c194b26e4f44e0000081249293a70a2eabb57e988064fa92a706529409510b000b3165ad759c42c89d2713d07137514a6245c4f40024f4fd2a517000, 0xa95524f001249200a852944d430a8f079216900000010249269a81149d4a10b22749e9893f264bf74268551e0e01051c6484fb91a9824c42c0019100152800aa4d4a3c0308310767028e000104b2ea7d1c315adb6506b8c2, 0x69d628219d2387015228004c49868ea46000c880093d42c04924d3502200aae0064a53869824cbe391b24652a9352a604b69a07812527ba9e900cbd135289154ba9b1d2d3ac50433a5014e1a400001051c245000c8800d62, 0x48e00000d5fabc949200000024f409249a6a0450b01a48089d2955c2f74be7024ac9b93f294c09a293122d10a129850b0000024f50b01a0249269a8114fc9013ea46a1342922a40000c8800d4aa927800129448aa5d4d8e9, 0x50b5fa1f24f40924969289c08db6a6e92b26ca996f302fa5f54f2946fbd60ac35766fd1f4a49392f0f09ef6c5138000024f40934944f3412924ea5e92a5bcc04f2946b05614bd6c27b22700000520227aba8a408954, 0x4a09940007c46875d2800048a9aa8fa4b000049311ac9521012380042c4f5201a74fa89d1380027a91d202274969151380000204924cd1ca5529a4a5249d3827b811b616c52adb6a6f43878517494725334b74da9e6a7a4b, 0x42d6881c1dd27a04924802cb34e69be46bd92d808de94f758ab024b9a3483294d00e01053290b0ec23c3c8603342c963d705418530982562075eb8bb11c2c0d6523470a5ac2786d2e6600a6ba216400020aa20e35c150613, 0x38b57129530a589312280000289d3f012492d25230b24952a65bcc04f2946b056121747d322451e16d808cd04bd6c27b245000004a6db14bd3427b8114a54b122800b616c8a680048a9b29010b000005912274fd52aa49e0, 0x234dd25270c9b2a65bdfabe97d53c8f9bef580aa55fa6099137d1f2162c80021627a2c929a7d4df3885900027a858c7da207077513a7e48e048592454952dd3cd60ac242c5900000291513a7e0249245951f4952a660264, 0x4e91910b000bf77f09e80000207a520b20249242024a20d4e69ba74023192f62681f206930a404c544669d134b63a08580002492924a4e49f4c47c80003c2ca590b20000040924927a8585901a49d386a755b00d535304e0, 0x4e5512a2a27be84f6fedfe4b662d312404a2986aed534a493aaaa47b6d37d2bcf7b623c290db54d891c00001022916704d448e00008a4ca2091400001b5d32ace257b3b39a9a81144e0008581e94804924e59a734dc8318b, 0x1c41d4c8a7a000c8b0a571698a82c4d7028cdd8ed9b3b081d1c1a6558eb3412b10390751a430369486912a068b49cc002be27c994000015b18254d82c0e83a5a758a086740cc24b0000040f4a4217935a48124922c8b1a16, 0xc7c0cd4780000210ce819851c002c52891cea2400095206b248c8a95120019100103c04a520b221658d0b272a895152584169292513e4dbe896cc5a4703493aada51a61972b356500d57a70802b1385309a7310165f310c0, 0x4b662d2381a49d56d28d30cb9596b314600d387264fb9c0932940024b09e83884b10012c00322497936fa0e90e2a25470640e965550b201cea3c4e3875e2ad025b212b65d4c0ba6096001439813020019157113ab284aaa3, 0xcb9932b2d669f692c2084ba2f4f13d217c269cc0f00049729038a8951c1d2caaa11ce55d47e075e2ac3041e633e79d0821740b1f90b8000f82015127a0000059101e0252905910b2c685939544a8a92c20b4949289f26df4, 0x226140008e4e042f2c88e000078590120961032310bc904f4004b630a42c0064dc9f7d25ba5b0960019100116407809249004d265210bc9a4f4b1a164e5512a2a273177d2fea5bbfc91c0d24e9c34a2ad8064a2716af530, 0x44e42a89d2449498654d5f4fc91c00001b2c04924cdda6a0450da4a44f2a691a7e4c357d2380032e98aafa614a327d13800a634453121b000005a493d9956580f0b2024924474dd9ce6153f2294a49390da160000069ace6, 0x3c00191001692008092491640789ed96994858b18404943e445539a6e068bda6f022019294e730a65d0dd134385b820a1e0e291c09000002c8b09e14541627214dd69332acb59802492401597b09988600cd3725082a247, 0x52878038a893821d8311d06f6858000f99492c93425a9a540d3b255a692e12513d00166a7359cb3a3e4000944b73b8450004e2955404de082000009fe2457305f01249a078d4cb8b7e95ae05c19dc9c8155c2080002e2dbd, 0x9a540c0824cb636da878f0a2e85ac4e1449365f310c01c41103a99149c00191001c295c5a62a0b135c0f024b0ec1e41621e59a6a0cc1d248e30071191492002c4a9bc298c71596512e91c002be23c8780033c23c47800322, 0x98e9f13556308000000ce09a001933d5d244000009fe2457305f4a3974106a2a759c00194124e32f7d832841000c8800dcc17d28cb95d671a7fa5d041a8a9d668294a8892e5c3499644892781a4c4228742684b44f6f664a, 0x49c00261d4d4f893800001b982fa51972bace34204b29492e93ad454aa9c4d4ccea073792d26311757c032519f931d2da7ca807f800549a949d420800b982f8ff4b20805ca51cba083759c69224eb5152ae554e333a81a5a, 0x49c0000084008294e82e48c8c04425a5ba809f2abd64acc9e933cd8a2c9a136a63a1195d3b4e24f40027d97b4a298e96ca54949e8000010839232325302328cb95d671a040ccce24fa946ada63a1745933a4e4b7502a9a6c, 0x4da9da8424e000004200410237305f4a32e5759c69fec9094f23505a0693a5aa7c4b9586b1a5baaa01aaed534cf3613426da3f42131a76caf388ff0003fc10020a53a07416e60be9465caeb38d4ea9552727a9869e13e561, 0x1803886ab6953c00000b22c295c59aaa0b129b690a94b2f61151662052300710d53861103a87f6d70247692779e3ad4f00009792323253b982f92717b49e98d3d24e001276555c04f4000008064cf3613451f4c795ea7ce2, 0x1e2002caad8138a2554800644a7ce09d00e2a51522d854218828a2a6f648154000506480900000021c416060086740e0bb054800074d8a512d394f80064400536d21529986b85895418514d9c753c1b83a062058de8e1a47, 0xc8f1414f00000591648c8d98408ca32e5759c6a7a69293ed85b1034808bddb600d6d6a7a6da42a514f07153e7055406f0c81d2caad854239d548620a28a947af16f43c55a32129ee94c4864000a1cc4989000a0d438f1, 0x644106caad8543624a7b201ceaa4aba8f0a21c703af1588237043212d04807da1d44d08c468000820743a0750e39880e800644106caad8543624a7b201ceaa42895751e1c703af150ab1046e08642074b41201f689a1181d, 0x2d72398828a588b542f8e34caf38df0006440054f8430e20b074a94cc21b8313b038655c5f89c5464658620b10eb10608e36d255c0000153e10c388e9b28a70f90d315a0d9ad63860a3691f22daf2910ccc669a46f8ab800, 0x3426f80000164496d4a08d03a107246464a63a438a9f05810ce815759ea5da70cb1a670c4f30c5e2ec19097537ca70f933106cb38ce00766f5bd012f25ecf681b97c53455c003233c8808003225e2c86b4607c10c5d86571, 0x6d291d7e8a3160ff62490c11a0014190c21800191001c295c5a62a0ae06fd9aa9b11a107246460bc144ac1272403ecdf62b61409d7e632ad58994ab9272e990e287fa9e6f800322002a6f0a6611d60a41606e12eeb9bd631, 0x6071655d317424add8f60a64e8a800322cc2de9b49cb147164ab8004fa946ad8b0000c8800a5b0839232366152807446957ae0a830a29b66a6feb8b4c37ca2d5101fcc82681606e0c403d6d34858adeaba20818238ce5b08, 0x4a740c25d489472d52e5054b69f2a05650c85caeb38dae06fd9aa9b11b36324646cc20440e9be516a880fe641340b03700f20eb69a42c54103047195745472e04927240a49aa86143d0400e800645852b8b4c5415c0dfafd, 0x11b3613433503a4bcaba8b03e6f80e8000035c15009ac295c5a658ccc86fd4d811a1136281d055b4b5104024544a483700f20e8a8e59010c26f8002a0ae071cdfa9b0bc1a880957000c8800e14ae2d31505cc17c100209fe, 0x23400000a1e4cadd54f00037c030df0000195c6b99fb2d781f0400c0006580600c0003a58610369c466b99be0000059104008294e82a5b96a9f2b2e48c8d7305f4a32e5759c68113fd40d2e24e1613893b199a9150025864, 0x550ac85fb10570b558634e2322a713b4744a8661081d000c88009be0e20b03a0e9ae22fcfdb10c0ebc70432162f2396ab1843c994608e36aaae00059453836856bd154e399590000024689db755500014193b2760015f11a, 0x1ceaa547af1588c84660e62ea625f601d000c880084008294e81dcc17d28e5aa5cc91918b95d671a044ff5054b69f2b2a4e1613ec03548a8012c3208d9b09a271276a109b6a7d263339840e8e90e2a7c3a02c086740df29e, 0x569821909685868751328c5902de2945735e7c0900fb8461900000164410020a53a0a96c25d03c91918ff011b982fa51972bace36a44b54f8972a056549c19046cd84d02c2714fb4ec01a845264db53c0ed955b0a86c494f, 0x59cb9cce2d26c0b00b115a2e185972945000c88008bfae381d78e086432398bb185aa30476a1e11ad58a280057c51446800002c893ad404f95914f9d90861c474d6608392323661b2ab6150b201ceaa428a8f01981d78ac4, 0x37ca7c2192c59cb9d792f645a92187c48c422dd8d2b2000c8838a9c06d650748ad32c7c881a9f69d8f09633a5ce938000016441c41607e37ca7c74d7117e2718814569c7ec8c8a941662b13b475a6af18c56963a3044e8ed, 0x12ebd9672c355eabc000016449d6a027cacd59020e48c8c3a438a9f086764321be28b6514e1033e46581b32149d81f04226564cc56719c55b5bd4c2f2c428b52431a8902dc32000002c89271966421c54e036b283a456903, 0x5760019e16f2de000c51706c0abc00322c29626ba0c1aeab80f780d3bcc75fa2ba64ebc16180d000c8cf79ef0015c30a5716996314dd8955f1bd6d6260495a9a2afc62e4e889824000c8ab82a01356270a57169999014907, 0xb982fa51a5b03a9d6a027cac959832589c28a6eb8b4c5778ad45b0a04e3b0602fcc655a96b62652a1103f80e55eb800e8006440070a571698a6d50589ae19904d3181823b4122a203e1f81600f20e03557af65865bcc63e5, 0xa073b6f651d3d69550e544a8a92d0b589c28926cbe6218038822075322190005cc17d28c201fe03b2ca524ba2c69d6a2a554e26a66f24f03a00020041b982fa51a53a0607661a7c4b95840e80000210020a53a0741724646, 0x270c61e58d91b2001911d2492924001e00ec4e524800c295c5a629bb12a881482430862b1930a5acb69841b03dea2089a3e4890b4ff000644006e60be9465caeb38d03b3414a4e04ce018204a497458ccb88a1d09689ea68, 0x3640015f2bf57e0001604323cdd15f800644a7d4a09c125651ad8d7124001910013c09d815294b12a830a29bae2d30ff0620ece492482c48e354600d91b200000b22c295c5a65896a8da50f2c76215a96d626690a2dc80a8, 0x582a85900e70181443528fc0ebc5b72c4c10c84b428c43b080522c20001c4749be232c4054e2768e29d60800002c894f8430e23a6cad9453840cf919649c6f8162bf15a14590e07c70a9dd760845a920b428c36489a240b7, 0x846b54a182616ea42291da1b2001419432860019129f3821c474d1d3c03a12aa9442c1883b249a7cdec491b2ae2b09688bf5464658639041649d8c09d5a502cdb2d7000c89508e751ebc55a2b6586b440032253e3a4658da, 0x2eb00211ad52c23ec133e6784a687a1610016ecd4a554b92cc8e800002c8a8e9e04983a13b0820549554a3494956c6878f01b23a438a9f0867056bad852ed38df02c0c0afce96075e2dd208b7bc10c848e87443a8998bd3e, 0x68ec615aa084242756bad27406d8af44e5ae0018b96ac4eb5c002be56aad4002b556e3f15a800c56ad57c0a8b24d155a800002c894f8431d2780742945b0b3d4bb4e37c32c6d0d33a470f03af180b82190a1e43a8998bd68, 0xd432c6d0d36dc584002df232b90001be1d2bc71ed9210e2ff0cb5b63038d6f8001d3650818cb1b434c2886a6dcb78000016441c43129f0863a54a37b36474049571a32b09689be058afc5faa3233839860a930882d6ae27, 0xb12a830a29b3fc0b0dfd710c41d924b816f6d310f39258ec42b52ca5b5899a43035162a0b5b17630610c50ed126fc86c800644476b20e84d1474f025abd39192aa941d21c54f9610c41d924ad73834656f09c5c8a8568851, 0x53e858310764927069f0596f66c81f82c124a85688510d4a3c658da584db9b7ac41a2344000010e1625506143fc0b03024948e3006ab6a2c2001910013c03a13b02a4b57a72324c9be12d4a1974d14746c91d4f5590b0d70, 0x36565f310c01aa111b52160000070a2a0b121c01624948e3006ab6a364001910010e0780742555283a438a9f42c1883b2493834f82cb7b3649b416092a2ea85688d30a21a8658da6dc584003220021c0f00e852858474871, 0x28a27150ad10a21a8658da1a6db9610004dc0aab82a0536cd4ff2bb2ae6fc3128b0a21a9da9610014ce9a9c72ae000008e84ec0a80325abd3919264df4aa99c6cd080e0344b0d8942c189516622ae1868b8d10000070a589, 0x2c894f8711d29bab226c1d0a51612d859ea5da71be28a368699c361981d789f2662aff043212bab38ce3c943a8998bb37adeab49ac238407b94c10241884a42102000c8c81102000a0c81102000c8cf71ee000a7c74ade, 0x96076705cc17d28cb95d671b34133806ab64882008a1d096af4d059db91926276054346a4d404dd5913650832f43d2527a2c23a438a9f2041896c2cf52ed38a28cb13c369862f13e4cc590ace3385d6b7af67d460868800, 0x61882c43b1818238db4a0c0000056c2970e80b0e1bb030400000b2253e1c47481d9c17305f4a32e5759c6cd04ce018312d859ea5da70601962786d30c5e34215c32132e7c998975a1eb38ce56f5ecfa8c116100000591064, 0xa9012c7487153e10ce8161304832caaa164039d54ad1ae203147c6fc0e32c6d2c4568ac190e082d18d8d81ef2da8751348316e80a3dbf63b8584000010e2a7c219d03043a43a02c548ec284197a1e9293d2de138ae05f919, 0xae097133806ab6a509cbb02409949d9a46ef0316385109e0549c137620a2dff2d45b5631128207324e4000016441000ecd0b982fa51972bace3468cb54dc192a5253a0a96ea025cac738133806ab69f671276c919192610f, 0x6d64dc7689982a4e400001645852b8b4cb120194581fcc8b298c0c1126b91c0a1e2350509bbd31da2660aaea000c8b0a5716983d532b5f59a524a53215c80002886a76ab5c00001644a80e1e14ae2d314d862b120b03a335, 0x37eb5d4581f5939916d20601f171a421a1a2000710d56d2ba800001645852b8b4c53618ac482c4dd5003a33554001b246464a699eada7d9c49326fa5cac6a50e193939ab5d4581f5d59916537475cc610f11a09e30449c14, 0x4b6190000010c812c0ece0b982fa51972bace366826700d56c910401a3522a54b521e9f7242534b89ba71646a0b58d262764b7500b0d70b12a830a29b66a7f83a02c2af5c43134c27291c600e25d4da6840d732f43d2527a, 0x3c03083229f0863454ba3808a190003223c0a50e19d280a3440032200352aa4802528780615895360b11c0640017305f172947759c681d9a019261a6eac26493501d000074205cc17c190258d19d26a681a4a4a696a77543, 0x4682703f2a15a2144350cb1b434db70d70000056c6095360b03f29f0867651a0d1000c8800802184a5d4da9f08634461000644004012943c0308310450ec35c6100057c35c6b80023e4fc98b811ae0019100152800aa4d4a, 0xc9094eab4e2c8d4152626f4bb508615401af3f46b80000204a60a6aac4344d48d7ae16255061466a55cdfd7169847d45aa2cc81143f3181823b4a38d70001796b91f000004094c14d5588689a91d21c54f86208a10cecade, 0x2c2001910010253065924d0049b2b11464f00a887dc2a9352ae09e00e04e6c2071ae0a80eb9ab80c7489c800644004011e908a4e400520a4465c98800002074095cc17d3065924d9c09480355b9a09e8d48404d419087a7d, 0x8a008709ab1c20003816151258400001b1385030247180355b51610000065924d0253053c10fa6c0aac22a20e398814824ae1625500f8c64601851ab4a0b581e0442c203b234a85c17a4309782fee881e0000a8112f4de8, 0x28e5a161e362da5104fac858cbf80baba260f894983c000af86e130000704983fa1b800191001025306591a903d6fd3d24d0055892e2789f20a887dc2a9352ae09e00e00f0228762c2385500590c023e9f0dc11e00191001, 0x51f1bc2dac4568ac190a342d0b0f1b16d130b20a3adc5fc27d7daba02ef889829313000000b22a95524380129829e8d48024b93e41e0452c2385500e90b210c30595542c8073aa95a35c40628f8de1f0752c4568ac1909e5, 0x352dd5b50720b81840c02f9768d0a3d1d378760d88a64c92dc081c63f47d64da2f4731a80c0007f68e2271fa3f40008245147000191ad01d400000b220e004a6080208a58470aa01d216421860b2aa85900e7552b46b880c, 0x21c047d5dab60493d002a935281e098b2f61151071cc40a412570b12a830a0f8c64b6d851ab3a43006aada5acc217e00ead4d23130235223a9970346a090c0c018000060224a896c9b40c0006440d2a55493c13065927a, 0xc280987c2dbad4b69a41d8410760000016440493d34869484cdf34c352cd4010240a2b5b1330a5223a94ab08380110073b16e6cb81790c892760000010e011430161078164e92a038c001910013c0008228766ea0f000322, 0x588ad190845762350c49750b617c2bb637d0795498bd1e6491dd818000af8798f3000004381c63ea114301610b26ad501c6000006c2071356a80fa8000e0719510710520907c30aae0bf0ec1c6000048d4aa20e398814824, 0x3000000b22b982f82001d49b342700064a435c9888f0249e8d481eb7e4e660cb2abb56c0107003043d3ee484a69e2ab4e2c8d4167ea6d498976924df96f50aa01c6b2aa86c494f640aa568895018a3e378510e270465843, 0xae0a80df924000a7ce08d70000040ea4d9c0948034f932e060201639a1416774db4b4190742534b0252a308f0000040ea4d9c09480355bb982f8091a903d6fe6827a0813046b93127223c0c197a489b530d65aac9752e4db, 0x4fa9da5c02a4e351aa126ea8092c921fa3ea18822a395a000000a3953e10d1c8000027d6c4aa0c281d0d5a4745e8e4000015d430117800002c894a002272a8838e620bd624223743f400191001528008310456e84e4000d7, 0x23a9569f566a889b136a5aa8149282ced1b23640000103a9367025200c65c0c55b9a01027c88f4b6b42922684c3596a1cfd4d89629f08f0000040c08f4b607526ce04a401aadcd0b982f80927a0801907425a4d13f676dec, 0x5de001912945dc8e422a390000042282c5b011400001644009ba239472000310605b0bb80000103007526a5ba0b3b92d277ac60a93caea0009b9365525a00000088f03a9367025200c65c0c0402c7342e60be0246a6a408a, 0x784eb5f50f41e800141a871ec3d8000713fc3640000103a9367025200c65c0c0402c6048478d9a394904511d4d1598478000023640c01d49b381290069a17305f0124f4100922d05d43a2a02684737b1778d9001824fa9fa, 0x9c09480319711f488320e80257305f25a9da9d8155424e32e06c845ab69f67e8c2a81549345ec4994154a55d4f46a4012d859ea5d4d9450fc3a54f9d920440cf919666234c6d0cb086279bb057642b38ce0fb1ec624bad6f, 0x17c9a2f60400c956c0927a35354aa10c24e35025c27d1b33f47a06258440ab82a037e3d000322002114011fa0c4b0ab85895418519a87e35671eb8a4723e3b06001f592d596516b1ec525b01020000059101d03010126cd0, 0x788428501b38a44f0002832784f0001bf53e70d062975d40014f8e90541896f20c138a856886a0a234c6d0cb6dc830005705406fcdf800b081c5779c35404080000103a9367025200c65c47d229a03a00c25a9da9d8155cc, 0x418001910010557b14a0124f46a4010455d44f2b85895418514db3538e1d2b88623f447dc09ab03e91d650c01c46457213c000005915ec5d49694a0e953e831a70433a0b6167a9749781e029be1a632f0413c240875133bb, 0x249e8d48021d0969345059db7b13b24c4380a87a26e4d55025990208a4f27ea7d49618906589541850df8743f46ad238c01c46447a0004963a54fa8e0e81becaaa1552b44350461a6831aa20c0018ac60ac41982e85eb6f, 0x249e8200644a792276e464de930815085dc114923b12c210cd5aa01e80000081803a9367025200d3402019711f48a8c8641e896e82cd74b023c003220021000ea4d9a13812900632e23e910645294640c163abb56ee60be, 0x8e2b809e1fa218001911fb1d2bc590e07c10c5ec509c5460cd622b4586adab895d590b731516b51a2dd581b043abd55cb4f0168f916d6f8e4778fd0006788b09e0006463f87f0005063f87f0000037305f08f94807526cd0, 0x9fb3b487cd01e84c43804baba048d48020803a438a9f08a16430057b2aa85900e7552b46b880c8de1a828a8fc0e36865b21588ad1586086de5a16195bc6c8745ea8c590d4c5badc24e3f8900fbc54b31fb423218674ee200, 0x10ec61b50c12c200000889180da8ee0000e0048d4d70b12a830a33538f5c4902a2cc47d4122d76141857e5243b04f00000154162422860762584d5920000c8800818b982f847ca44a74152de48c8c07526ce04a401aada7d, 0x3a936684e000c9487a1310e12900c55b0249e8d4a5321e9f7245059fb9192d90cae16255061466a4f0e3961b2f611516621b2224601ba0d414422565accda9db26c4f015815856001852b8b4cb135c0228602c277315e64, 0x963d0988700ad526a510b11550d2d5059da9d8152719669e2a926da3b368e3595543624a7b20552b4444d7112a03237a8f0e232c21b21588ad0229751a8ec5f405b1e6795e20fb03000150d8912a704448000037305f08f, 0xb982fa522523be062960e90e0aa6caaa151eb114fb200191bc73b212d0ad161ac85181c71b0430042dd261309daa4d29be21c2ae97f0400005c9c6dd603a00000b22b982f82001d004049269a94f5382680064a406047ca4, 0x8828ec1800020822845000acea0d6cb14626a75a203460e7f14235165e440ce2dd65c4259989c16cad0ad8fc5d022800646c9152a5da550ac00000dcc17d290091a99c0019291df08191b2454a97695420000002c8a70006, 0xc20be89441300100000016457305f07003142a520124f46a4014d11d21c54f845086ec430595542c8073aa95a203237a8f642b115a1685878d9462c85b98a97d8170800469ba703021585b9307f4a4c79be2638ae81808a, 0xc8800dcc17c1c00c50a9480493d1a99a20c2b8589c28482b8aa2cc40a4fab4c0481471930a5acb69842fc01ca22b52e0c4c3a94cb2e5865f81a35008191af6056bd21852a1a74fc5cdd22640340c00050acb21111dbb1, 0x545988148d5180144220750c2610b33656ce30c2b000b982f80927a35206268ca4a141c0180891af5c30a571698100b0d97b08a8b310290481131930a3b8bf030d6aa49898e029106000000e460ad920d3a7e97606940040, 0x3f9904d2ca5b4c60078c11ac38da43546d23c83a8476bc23d4914924edcc2b00057c23c47800c08a58b508f0000054de14b1209028e2b04e35460632308599aa3675ac224619b07b82280032320022400001537852c4d97, 0x5aa0985ba908a07445b0006443a551851b28659538cb642351b097516c0014f8e961840da709c23282d8c0c113a35871a906d21d44a8005064b8478005064b445000002c8801570b12a830a29b66b5c5a605608a1804528b, 0xc16556c2a11ceaa568a8f5e232d623211b6604babeb0ac00000a9f08635c749c532edd04508f1e46685b5955b0a8554ad15261454787719639435ac46de36c47800002c894f8431d26f84a8b669d81d78e086428410eb17, 0x9709dd2aa7211f470e29974a42d936555aa09902b000aa753d320b60009552e54211e00000b22b982f80927a35207adf830b8370ae1818cb200a68a70b889568e548a9471529a6fa0b34a714edcae0466f8561d21c42288f, 0x4b83d0205ee9652e0832764ab59aa338a4e80c000001a6a046700064a554a9426d4c35587a000983311340f3000004180180ad4d408a4c9c144929528a609842b0000020632cdcc17c0493d1a903d6fc185c19a37082b4b2, 0xc8874d955b0a8473aa95a2a3d788cb588c846d8d43025e8babe61f800267cdf00c99aae55e4c83ec0025c4f359ab226d1e8000091a9c8d7b0205e99652912d1181e75992e05600006268dcc17c048d48300ad7b0d60f3, 0x16c3eca3258a0a3f2c4e14536cd483597545988fa8c01d809028844782dcc938fc000c8800e14541624a300208a1f88024735676dbb106000004600ec6ac400003220020480f5bfb837080107153e3f0ec8450fc10dbb0fc, 0x246a40f5bf4f5706e15c31f93608490c9717107e0004aa9caa454a4b043000523a42914e2cdf21200000b220317305f4d103a0c268011a6a0493d1a903d6fee0dc20ad4dc010f49673052aa724d0462a454aa3950ab19c5, 0x1e92ce60a55231472a11c516c9b6b19462401c54f9d908a10dbb0800fcb6096800ae16270a29b20d5c5511f5048761852fc24000000a53a947248ea554b52ceb10f44be424880000037305f0189a2074184d00234d42b537, 0xa6a15896810a6e3f2522700249e8d48029673052a918a95472a119938a9927152c16c9f52911b28c48038a9f3b211421b761001f96c11b000c8800818b982fa6881d06134008d37a6a3f2522700ac0493d1a900444282cd8, 0x249e8d48309a00469ad370ac3f25227023694ea511d4ab2cc90566ac84b4180000029b52f90925a0012ea6b9b2480005cc17c0626881d060048d4d059b046d2e25dacd5913691b000c8800d05b982f80c4d103a0c268011, 0x32f7d83291b9dc928d49eb23600000dcc17c0c00c4a32e575aec5d9a6a0467026700c65efb0659752c92d8fc1d17b09ee592360012da681d03f0000010317305f4d103a0c2870119c00192913106000000dcc17c0626881d, 0x4184d003138096dcc17c0493d0e825c9313de46ac97a53726a4b55849800000338003252ab734018018b982fa76d304b52c8efa7d0c84b8000064cf4b0968000020c00c5cc17c5ca51dd6bb17641553502338003267, 0x27a0627012d00c6a659cc19889552de594995069b2532192926b9972c20013726aac64f40027a3529ad2ecd34f20aa9b2774992c82013c000004184d003138096a5200d7305f0124f44b92627bc8d54af4a6e4d496ab092e, 0x38c00000811a6e048d4cb39829548c0e82d54b129263034042ae1c92189f66c4a44c27180000100c945204fbab8a02a454a4b05a8000010240c00c5cc17d3826825225a4c09713c9825852dd052c200000830b982f93d4d0]
private def sub_c_0_4 : List Nat := [0xc8800d493c0009506145367e8228761c291c600e26aa800001bf537625516623ea178223b13f4000008064a33ecee0004b497eb11d8000006e60be0300469a856a6e0493d1a9060719355662304812ecb2a0a94d38064, 0x180d547222a0485d18502725ebf3192d404ab6909b0340d16516000c295c5a629b541626b803051607d64e645b441c07a066908a915000644006a49e000480038a9f3a0830228435b0dd43a20000000438a9f3a010c1e20c, 0x80aeeeb41812eac5cc48bb596fa4a70db5141482fb6151a0015f13f27e002dd9a9997526a513f3a49554213f0015c2c5407086a1000001645524f00300c97305f0124f46a4015895418514db3537e7eab88761c2115a6247, 0x2e8ec49780851c000040e749c7ec04000002c894f843c0ebc563608642bb2b41812eac5c1a0085978ab0e94e598e88ed06646802000001644a7c218e9a927813181a02400967a9769c34c6593f3a4c3303af125e49f04321, 0xfca8547000b982fa59270a920493d0304d46a52ed424c6042b207153e115468e151cc3150b0b2075c44e119416b106089d1daa40a387f52c00000b2253e10c38845b982f80927a0609a8d4a5d9649c2a11e0ac80082f051, 0x609a8ec018a6a158ee52c4a53ed31cb251d95d470000037305f0124f40c1351a92c2046679c63b14152e818a6f4d659270a84158ee52c4c60400d2529f7592a48649b0985005194581c54fa9608a10eaa8d13b23851a28e, 0x196b11908db3025d5f5819000031519f249cb33039dac10ac913296000c894f871618a85859037086fab889c2324bc93b10b2482cc5381c4ed1d8c2070323044e8ed82ea40af07f6c0064000012c2046679c6b982f80927a, 0xc8800f05194583a438a9f08a10c0cad859ea5da728d37c34c6589e27e749866075e355497e08642764a2c054448998b9753e4cc4ddc6359c670a756f7ce064003220e23a4f02760ec0640617425ea5acab20552b4547c6f, 0x2c20469accf0ac7180ccb39829552d2762d5416694e2a5895934263a952900d27d03200000b222c2046679c6b982f80c5350ad4dc0927a3520081826a3b14152ed643b94b1292639f60680828e4ec8265208ecae23ea1549, 0x569c8ddd433760013eca44c2584745669b0962a416aae16255029b37e418e72a2cc47d42f072088ec0dd800644004a30020e2a7cec845086dd84007e5b05a8002764125840025a4ed3bc9f8000037305f0124f46a418018, 0x4681f95085e2e8131d892f010a38000129829aab11fa458a3400001c28a82c48d108a1f870a471803b0a3a2c0000040c4e14a538008d37a6b7305f0124f40c13191827f598dda6a37600000ce02315700d01296754262010, 0x3b48d16e8006443a682830b982facaaa11ceaa56885e51ebc469ac4642da94e8db17a604ba9897d2b6400505a063314e800002c8ae60be9649c0091a94f53041806424150ea55493c09aab10021a2a3438a9f3b2114218e1, 0xe21154fde9c8d416e60be9649c0091a94f53041806424150e5ba6aac552aa48021c2b656eb0c61640eb889c23282d8c0c113a3b5481470feb6400001644a7c218713c00c135562b982f82f2a32e8ec4f924e25e0216604c, 0x6467b4f680050e620c40006457a723505b982f80927a0603a438a9f08ab656c2cf69c34d862f1642604ba9895ba7c998ace338cdd011ee5c90dd6c8006467a972000644bc590d686195c64728a63017c60b6a5ba00000b22, 0x401465475555b3625506145367eab88761c2115a663148e301aa8e41b0ba94581f5939916d16bc1603d03223562808f748003200000b22c28302b8a9bb12984f00240bc5d013b6a25f8c8c418054cb58681ed3cef7575000, 0xbc178415535022916701224ce919310b0952928d49eb1c8002eedde1b000191001060062e60be004048d4a7a033385292639c006aae011a6b4de679bb9653053817b4d55243254aac4780905434bf7a682cef9b191930810, 0x94606267d2c5053dd9a9c94ab6c4e5349a0a8222c1c859ac390f231709124978317020c4003220036270a5716995c15028b1359908381f5361d8f002c52892431631592e04b5e0b43cac55bacd3378297319b0000072ca61, 0x51626ab8b4c5376273200f03ec62ba308690b683b02c4a20632c830020868188119a048924e31592bf59496bc1688d5d1ed562d41722434771d818800002c8b0a57169807d6d21a426c22b828bb18780181bfb677305f019, 0xa58a0931cf70200c59a9c94ab6c66cd196928a8fb11d3a4e2ab20ed01a1b17b16f30ce8018800645852b8b4cb12a2f323181da7d860d705402680f9e037ea6cb818a55ee81f287f30ea489786c8261b000001645852b82a0, 0x23382681224ce88e4c9870015c32cd2c8dc98ce401030e00000b08536a8124cd00226869ac6e4761b000001a92a6ea5076b120b30a571698a82b8251031966d9dcc17c0665183051607f3209a63041c0799b9a00469accf, 0x606fd4dd704a20632cdcc17d2913ed49a947803b03104817b15b0a04eec5842fcc64bfc12ad65b4695a462651008d48b981d444c0732e4840d1a806c60661c155354347211e01189848911831000005a8308cb28ed0c187, 0x6980c5516620520902f044c64621853b1594b596d3085f8694f680e5115a889e264843a9970346a01b282d03462cd6365b16927d8c398a3de9121703100194aa1d054b661c001733cc8c21506c000c8800d89059852b8b4c, 0x25ea4dc932c6b64f8f417d34a315d43da2e2314002872e25c40032334a694001e33c9414d280057c4f89f00034210c8f2213a04f9fd93e000cf0fc1a10017305f018060066518d8bbe3925227d4a36ceb8589c28a6cdfd71, 0xaba4f80029f0e2a7062aa137c466c916cc4eb4d5e19c63a31400322002a7d4e09c6108f4388761d2782e60be03328c1800c0bca8cfda8f8deb45622b4560c8469968518b0cade36590b81782dc33aae997aed598f898e80b, 0x762790311a99b26d9039e83c80011ba328927a0001f7457118f200027c7000821a3908f225171000005912372241c550e272066f9883474240b18629f0863a5aab753a02468cb8427c700082383908f0f9c4a22400131a64, 0x2eb414b880000240d85b0c53e27150919416c606087137d64b13830620d1d0902c0863a40c659b982f80cca346e4490f2d52e32a4f20876d418a684d90228c4baa02a6a7a0c0912000c8cf41e80007a91dc293d00011ba12, 0x3328c6c5df1c92913ed49a940c4628710eca7cf0251cb2c3150b0b2066f96091906c2709d592416621a7b51c4eaf19db1863a275672e7338b49601622b585972912622cc9249ed34b34008d3599e6057217186e44800178, 0x4611c45500057c26c4d800b1626ec958aae0d345a342154a155b026166b61a2602136002c5d8aae02a94359404ac16cb89e154002bd1045f55eebe57dafd5fec05811364458009b00039d271fb2b400191001b982f80c030, 0xa06d245514d1680005ba2d354829199b888a2a8003222b581f042f1642c5cae8300bc0314f8711d227151a8f5a2b115a2b01a6a3161ab916eb204d80b5b95bda799d3bc8b5660aaa06a74288b8136001918aa154001029e3, 0x66ec3c1b82350aa418d0bc16814465911a0a5d5013611545f0f6aeb136001910301d365069d950bc032a55cc17d28c288cb170fded88aa693414fb11d30e96d4b564154000008aa9be53408a4c6934d8fb1c94b4444001a9, 0xb2aaa56883352634d5a2c3590bf924cd00234b1412630213dc358db0a232db709b000af88a0aa0000059115a5e2575908300bc0314f8711d37305f018946362ef8e49489f528e59137656ca02c25834db52ce5ce6717b2f2, 0x52aa685a1112ec5f065d057ce808293da6c201c03800ae20c8190000623a44dd711fa26c003220020c54f8711d37305f018060066518d8bbe3925227da9552528e59b663148905e2b581d78e086425758b89b5740d8552e1, 0xe2a7c2189b5b0b3d4bb4e37c0b0699d2c0ebc704321ad0c5c03b105bab568c87453c01c003221d2d39788326435a18629f59ea5c4f0301a6b60df071031966e60be946a719883659c67156d6f66ea617b2f214e0dd8d290, 0x1526a52821540029852c49826c0000100e0640c5cc17c018e29dc9c157aae51995204527ccf3527d92c1ca71550c188000020c12880703556d3180700000591251b677305f019946362ef8300303925227da93528188e9, 0x6d9dcc17c064039f1692536d8e46bd33341801803537925539a6e044910312172da61a5f4d553c1880043894d314a406200000dcc17c066518d8bbe0c00c00706226d31d5c4cf34008d35bc3782520aa4de94e71007, 0xb982fb2cd370233409127e96496a6393d06200000db3b982f80cca31b177c039f199ad24a6db11682e27b83100c01c0000106006131a4f24557408954a6b782f08b80000040c80799b7305f1f10604d8030314c693eaf8b4, 0xbc17869ad280224893227e5017da5c06549e01c00001b982fa5181a0626a4f5a7e3aa811148310000040d5cc17cd24a6db1a0737a7b8060629293964d16993efa5f5949516fb28232e0c4005f397f2eb278b400000418018, 0x17c3a08c38a9c0019294e15a04f2b181900000418018b982f80c8d894777c03a7aa3d782f0de20554d408ce09a001933d5b32f796fb065495966775ec1f92caf1de400e00000dcc17c066518d8bbe0c00c5b300e0c531a04, 0x594b596d0422a003944299744b80bf0e4000bb8d90c500092a5b84b4f35845e000003782ec5e1bc576a9ade302376e704d000c99eadddc17000000818b982fa5911b0324b92d26802334a9aa760620000081200e0c00c5cc, 0x5e2b115a2936425a1462c32b78d86e0fd63a390002be1fa3f400116228bc07e80057c3706e00023c68421a141b837000001b982f8038700616255061418b5c6cbd8454598814b4c1aa300e18240c215036e322e6c29b5101, 0x542f32c8e4c8d2fb240e4000005914e000c01c182675a077c0c12d2457305f0129465caeb0d8bbe2e038294cb34e7234cdbd97a72424fa9242cf04c3ac29727b0e41d21c54f8d75dc1d82cb7b05824acaaa164039d47842, 0xc6c3707eb1d1c800126646bd37305f5ec00e1c018589c28316b8aa2cc40a4120610a81b7191802e6c296b3a201c5fd701140014da9c8bc2240013ea6fa6044400548a949f53a53020200000ce000c01c182675a077c09018, 0x2c8ae60be00e060180129465caeb0d8bbe2e0382949c04880326725b56cefad01c840488d493c0449264cd21693e61d614b93d88a0e90e2a7c6baee0ec165bd82c12565550b201cea3c212f1588ad149b212d0a316195b, 0xb224800059b1285862861cc416400001644780382941d21c54f8d75dc1d8218596f60b01d89238965550b201cede94780c5e245142ac4026c85fd1685188542c80057c45c8a000bd17a6519ca96d9212c4baa8895489000, 0xa9a9b8628000037305f27a0300c0094a32e57586c5df17147c720119bf4b29bd354e04b403d49a9424a7bcce4fe92a8bccd0b2248000010317305f27a06004a51972bac362ef8b8a3e39008d37a6a9c2a554900e4492ad17, 0x600605c51f1c80469ad3725a9c04915426d572af64d0977d2619564dd3385e0920000040c5cc17c9e8180129465caeb0d8bbe2e28f8e40234de9aa7025a01c4917b4a69be82d039f7348ab27d18a96c745534da248004c3, 0x20c4328300317305f535a6e4b4c7a70358190bda534c67729609200000418018b982f93d0121b128eef892965292f05e10554d408ce09a001933997bec195256599dd7b07e065000006e60be4f404a518d8bbe5caeb007, 0xa944d82c9f117000000dcc17d28c18ca4060062700e400c99c969a93e27daad89bcb29313ed369da7252d0920000c00c5cc17c0c4491721b128eefdd61700c4000010317305f0121240467013025c9480cce19824f049000, 0x6200000dcc17c0c65206500e0c00c4a31240469ad3725a9c05c154a5937d31d299ee5eedb1c9225526a50f0394166d8cd26929d8fb0590000040c0920234dee60be0632929aa700604b432807ab957a7da644a72a68ed49, 0x37f625516623ea1782884475c248001a99829a890562acc9b42c8000020192952c06200000818b982f82c8120620467013025c9480cce19824f00c800002166e60be063290328300314d69b92d4e0190bda534c73ee96154, 0x1700019100103006668011a6a196e60be0246a40f5bfa593842b1dc06001ce2d230b29688c4d9acc9aa59a56a8694e525c1b854688ed4849759418a51ab890001537b12a830a09208a2003a27335691c600e23222e000335, 0xac944084df38c2f1381102f7362a50f44ab2cc2b0000337305f4b2948969344d817800000dcc17c048d481803334008d350ca01c184e1a58158ee1c54a336691d300b24612d5664d447659a56a3550ea42531701c50b845, 0x617305f5ec9b148c84a5f38a4f908d4f0b20000081803334008d37a6a19403830b982f8091a90622e1318569d66ee594c10b29c0bda6a241362a19d80ac00000818033340088310ca0c05c263ab97305f0123534de9a807, 0x96d50dc51f69869aa9e2551713dd31d2c2a87149b4a9178000008065054b05c0000020c00c0199a00469add9b982f82b4a32e575aec06500e165368b87149693b5649c49a8aa52ca9e98c2c800987581350b80000040c865, 0x94775aec4a417894e6c00700e00000859b982f81801803334008d35bb215a51972bad762525370ca01ef4d03c8c772962630207247a33900e0000085903006668011a6f4d6e60be0617642b4a32e575aec4a44e0196a4d4a, 0x4bd48c5b0190017a40c53500e066594a47159313b2689a406400001bd39180c535bb201d37ce24a395d3e8b09be98d3d0122e575aec51f25a315c504b1567fc0c800be379c0c0000037305f01806006668011a6b7642b172, 0x4e09be894e24a29f66f859715532a6a5e032003260564da95e9f059001500558560013469acb2948e2b262764d1448180000037a723018a6a01c0cca39c33ae778120629bd3d4b294898dc513f035572b35651d098528a6a, 0xa9e19400598ba574eea8590000669bd3500f9493859d3bb2ca5238ac989d93425a9a40c00053500e06529d9d3bb2c81838a4b559ab2e4c947386758124bc9e9352639880ac0c800a6f4d403de90319180ccd1a1c07418830, 0xc8800d4aa920493d00200f5c2c4aa0c28a6cfd05339d5c470845078d31238cd180d4cda0f158eb35aeb10290529652f92922f800523a329b45e0000b328c18ce10249e931d5c9d60669a8077144fc85d66aca9453525e, 0xa927800927a9829aab10761c20f0489030bc5d1d700825e3900029f1d22715191961882c48b186aa304488005064986c000002c88388451d2780015955b0a8473aa95a21d947af11c0d55623211762e8661812ea625f48c5, 0x8a3a40927a9829aab125fbd391a59270a95524f0257352008298e46e63f167a9769c360788d31c0749862f15baf51bab211b6330319816c4380002be1f83f00011e250dcc7e000002c894f8430e2114013731b12c93854a, 0x8b2c93854aa927800927a9829aab11a90041d87085c708179d88081c0001910763c04bc91b813ca1702e0000032c9380640249ea60a6aac401ea4a5717897ef4e46a9498c0d1a917c314700be0000059129f08601cdb871, 0x52027472000002c88f02630346a567a9769c34ce92f1508b759092f54e604c4bcc1b63306fbe91be00000b2253e10c74cb24e152aa49e00249ea60a6aac46a4010e052ed38e928425e48e02c0637a38000322002a7c21871, 0x6422ec5d0cc3025d4c4be91760019100153e10c039b70e211474cb24e01900927a9829aab15494ae2f12fde9c8d528f01a900414db98fc1b03c4700df0ec384723840bcec4040df000c88389e025e48cba1e52061feb8a85, 0x48d7a683154c8d4a45e0bbae1625506145366fcfd053ae238422b4c48e33460353368b1d66825620720db348694c0d09a184111600c800002c885f0124f498c0d1a91d21c4228dfb2ab61508e7552b442f28f5e234db52c4, 0x4e52e0180000613440c8190014de9a8599473840903103c6a53d5bf4c757032cc10329e6e1529b825500c80064400403ceb0ca166518124f5305355624bc0669bd359649c2a4a570c80c670a63ab8068d4802acd2deaaa5f, 0x249e803de9c8c37d3b0e81bc3827ea51ab665d30d2322000000a524c606aae02b4c2978848e0000006694e24c29440d55b4c637c000599460493d18f4a69bcd64e2cae2c1318be00016651812971710328000b328c09270, 0x38a42697240ab94688907142e1141800000216525d70b12a830a1c722565f310c01c41103a99122400000b22c295c5a6589ae05182cca30246a4010451001d1c1a6558eb3412b103a86d9a434a44a8210d45a2240002cca3, 0x1c2115a624719a301a99b458eb3412b1036cd21a521341086a2c0de0002faa1a764b53885f0004a69be710be0000042cca30246a40f5bf4f406526dc1b8570c180654e3522a55424f02f8882584b54126f8e81bd31003251, 0x1b4da96232117a330c0975312fa488000002c894f84336e1c474a713c06a429b731f844167a9769c34c6d1d2508b749c12f792440003220e32ccf00761c8a59c2110000c880081235200ab85895418514d9bf3f471c29d71, 0x9469353b536061291380be2a937c0927a00e192a4d4a4014f85e25e27c0686f110abb554551100000059125a4ed34936de9c8d4180c8599469369b4a40960493d1a900401c7487108a442caad854239d54ad10bca3d788d3, 0xb328c0927a03293403830a709d874566acb445354c438b37c5b25e060000008599460493d0309489c05f15422150d3e81aab698c180000b20c25227017d28c0927a4b57a72311016195d319100000052d5e9c8d4180c859, 0x54166518124f49352ddf4a0d41326a5a17c9e44a4b34e5522a525817c000008129a738d34a114c929284cc4034ce53f06417c000008599460493d01949a01c182774b74e2835049a738d3b2114c958e6202b4bc0c000001, 0x4f40c00ca4d17c3a284d664d5596620e00552cd389a94e550ea4110a0937d289c54815467ed1a4a692c890e90e2a7ce804508666024074b2aa8554ad10bc1a9478d31b4b11b70cc22000000a5e4ae0ae8d13e38a44000001, 0xa4c65d31252aaa46c0000122d425345232127152f526aa69888b8004dd5912f26c99e45800059946048d4a564a92e089000002064180be0b328c0927a49a01c74566acb425354c41c0442889c532e4400000100e16651812, 0x1bc2ec5d8000e27e893000003576aaa52240000009974c494aaa91e00150aa00c222e002835044be440000010b328c0927a0329340383017c4412d5e9a0d91889117a8046c810c2a9095e679244720c000001a129a2919c5, 0x48e3346035336817166b8436c178353b526000000b223c06a474a9f36e10dd89280a6dcc96a9769c7494240525e4b8003222507803b05e1c8e10968005b0a842f128000006590124f5305351d8bd3918e293e4a45ec08007, 0x542aa5689281101a94784c1b4db9620cc0420019100153e10cdb8e93c014db982152ed38e928480c48c108006447803b0e470856951ac65640841080064400422a713c0048d480225d5c2c4aa0c28a6ce3853ae21d870b4c, 0x7081a951d9454e34c6d0cc6dc3f80032200211401007b12a830a29b0a75c470e3148e334603533683f878ac704ac4181b292d679cf69803110dc78800644005388129829aab11a9004114981bf37a3a54f843468086caad8, 0x17b8d8f39ed7f02ec00001644a7c2180736e3a42cca30249e8184c14d5598ec5e9c8c49822d6222044aa101938a4f8082713c06a4010531f8dcc6c0fe59ea5da70d31b4749422dd2704bde48d8000c8874a713c01d8968e4, 0x568c84b415b2a2b2dd414e1b000000b220b328c0927a061305355663b17a72312608a7149f01003558888112a852de5901949a01d2917bab82ee9c0211e23a54f8d8b2ab6150b201ceaa56892851ebc4698da6d4b115a2b0, 0xbd3918e293e0340408f5092404985dcfd4fa0846c0de1e34e010800002c882cca30249e8184c14d5598ec5e9c8c49822d6222044aa101938a4f80827100e95c010e953e4b86c043b2ab6150b201ceaa494076078a3d78ac4, 0x176000008300b328c0927a9829aab1007acc0848b25e99e9b6f6109042000008300b328c0927a9829aab15662204488b82199e9b6f6109042000008599460493d0309829aab15662204488bd40a852c80ca4d00e95cec0bc, 0x53e10c039b71d20493d12608a008df0531f8dcc9285c69d81d78e0864257502b175aa0985ba155202ec2e000354708dc44e1760019100153e10c930453c0048d48020ec0f02e0bb2069382f2cc554170000e95462fc48b84, 0x59101900e166518020249340f1a94f56fc184b29829aab10214ba9ae8350422134d29a5e4f32daa0d3f055708085361847812ba70b8298e91d1924d53aab0451e2172caad854239c945712e8aa897acc04200000b22, 0x617742ca7a32530e5aa5bcac966fa64d0b80a80827749f38c180004949c671d16a8a93cbde574cf5582e000bba9a935cc34b734d3ca7705416400001ac601f2601249b714d4a7a4b880d35cd34f20a93bcb221e9c329030, 0xc85978311e1c621731596512e170000cd1aad5c2e00000f930182604bd5892ddf40082ec6127a0252d72b2590b80100025bbe99340227a0b80a80827749f38c2e0004c604015a794d734c61000aa5559288bb00001f26563, 0x4ab4ec6f0006440641080400f908ec5e90309e9a48129872d72b25912e9a290cd29aaa513b6604ab6c441545b6a3642e2ee53e35dbb9b71b00019164294947e8f0d95281717765e53e35dbb9b712e00191614541624b7294, 0x1fc00000cd39c6714b39df1e200000819042010038d84c064ab0a5abd20613d34902425f296569742d12a65b9c693d3f01a1b000191561c8425d345219a53554a276cc16c4415b51bd2e86c85c5dca7c6bb7736e25c00259, 0x4ed4ecd49259b896d2b05625a000009c54d34988f1250000040c82100801d300d84d55852d5e90319487f4a4a8d2e9340df4ae0493b5473520a92b2729b938ce2a62a4c45c000070429813556109695078e5b4e12cc15272, 0x2ba46953bd117a52000322cc3909c406e59e33c69b5727a0019165ec84a509205c5dca7dbb9b72600019165ec853728d2685294209205c5dca7dbb9b725c0000c82100801d300d84d55852d5e9031292a34ba4d037d2b812, 0xdc179c5b0c61616ac605a000c8800a9f0866dc74d082614273082acbd9089e92f2901b96f3781385296882c52ceb986088118dc84400019e34c6d36e29400000a9f0866dc749c55b0b3da702c1a6369788fc6e6b75b5032, 0x38a9a49f5082f795ea7cf89fe4c284e610b55c15029b66a71c373780b400191001a104c284e6105597b210e953e6dc218882500b07e37323416967a9769c33c698da396c3178add78d0302f8322baa9c4b2910b400191661, 0xa84258000de4e20aa752761100006c01904201003a604d55852d05f4b237a9da710553a93b05f0000641080400e9806c26aac296af481822e4b4258fea9095ea025b0b417c0005a4ee9da7885a000005910d9cbd9081512e, 0x9a63c534ca41bc000008190420102f9d8bd20606c007a762225a81249a6a44b02a1bc959395f49a7934928f1948220000190420102f9d8bd20606c007ca55092ddf4c9a1686f0000b5291342699b816800276a714d939277, 0x41f3fc7f0001bc9e53b82a1bc0002d0190420102f9d81b001c2b25b0b29ae6e51a9a69a0811304ef420440000320840205f3b17a40c0d800e22055a5bbe99347f6520b4168000de1f89de5982a4e43f8002774940a87e000, 0x1101680c82100817cec5e903036003df4c9a37ab20fe0b4000008fe9e334e718f14ec716525264c43f8000fe2c29c2520fe0000041524a4e52e2a38d91fc9a26e1c527c77f2b9679fe3f800001a104c136d2338a4f8efe57, 0x6a62200000153e6dc21b73110000008190420102f9d8bd20606c0070b49652bcb5145522a301249a12d2a0f14e00a9394b31bc46c81130a109a092cdc0b40000c82100817cec5e90302202d254a8b9552b4b53520482d000, 0x528491773746fe1554ba9b356a7c49000aad97c2f800c121c44905a0016600c5c80300019e5c70300001081900e0106c05f3b17a40c05a9862c8d4888c121c449004000c8800e60005908228885418519ab7335691c668c0, 0x52ea6c1607419e3a54f9d013436821a9e618f1d5c0f100130d3026aac23600000100c946ae007024934d4a7aa5c7153185a0be24a918a21642c8004c14d555ab126d164002918a21440013b268a122880032200211401642, 0x38b33f2152314546b308f10dc1547f0e922e0b2caaa95a24a0a50a200045c81ade0bc45c0029f1d2270812d12505288b80053e272b88e95704645fb0c4162558c06113aa4081000ae0a819a9576f03f8003220039096c2cf, 0x1442556c29b0e03f9345409b896c180006440057729400f9481825ac84154ac0e95bd5c47882c17e3f951895a813712d895000a7c3a2a41fc0014fade1383a550ad10d452878800644007290184ec2087814d6926a4154df, 0xab801ce2a631b00c2ab4b54b496671276054209388f0a8a535a4cb30b3591369099b84592a540060000008070420100c0199bf33c590d838a01928d5cabc981350304b53893b02a1043c0a6b49352476599eb50194aa40d9, 0x96003235e9be201d3d01299a9280c10b4b494f264a44b69a66983000130d30192ac2060000010420640380403137e678064a22c81827a6924d8648b44e2966a284b986980c9561008000008190420100c4df99e2c803251, 0xc8d7a6f882100f2cb244b6ca593d2a27034f9367627e2ce762ada6000d5342c80000991af4df1042064038300972c86c6480252db294bb9829513926a9d876018000c8d7a6f880721696929e4c94862d2da699a63f13ccc4, 0x526830000012f8e46bd8076f481203c6a53d5bf0432ca60e484b92dab11d84db33c10800c8d7a6f890b09694c155c29497041080000e084025f1c8d7a41802a0b242d2d253c992912da774d334c020000020c015004, 0x240c0d4a7a982972b10a219337c2cd244db9312ecec4f20a887a70ca445c0000216598044071cc47d6c4b35088dcc6480064590859000002c8801002001482914cf4d61652f13123d5344a8a200000529095000004e2859, 0x19337e6791b4a2166af52ea483d3262684ec9b652527ac89f88ed1c0420002500403a0493d02100e6a464cdf0b34908da51ab957a6781906045d2dca09d89dc4a02aa383d1404b31e8000008062360001080403201c0ecb2, 0x9894702c8fb0009c53c4b324a0002502a21f70a525c122e00025021a0896e6f91b2240126b4a30249e80c8304b53687a2664db472ae4fda5d5913fa769660a93c0fb0000047d8f40001280201900e0840e9170240c0d4a7a, 0x2940002529b541626b8012982a8b311f54a0110a400025c00838a9f418740229305b0dd43a13d00000421930000c88f012e00159aa1a7822e4b40004a043410894df946048d481eb7e9e80c83000896c7dd66a8645d3c125, 0xc28a6ca6d71c8cd32f49505440a4126322e6601852da5acc21441e63ce44d1823a8525340054aa924f54de145404b8010451c21d9238e2294d54a8000a9552497002b12a830a29b2901147087448e388a535529a000008c0, 0x4328c091a903d6fd3d019060012824d69be4487dcc14ba4b4a6d624db7b2920591f60002501904328c180124f46a40f5bfa084487dcc14ba4b6594df2360126b2780554d887d2ab8552aa4dc12a9579325244db4f89ed89, 0x4c89e008156000128515641f60865181235207adfa7a0320c002007a7c95ea4a5822f7a53c125c8c5368e154000004e2cdf16c95d2f54029a000250fb04328c0927a00801d2f5654bf7a66d6464db481344c11442880004a, 0x9528c091a94ba9ae6d8a200012810ca30249e802019145590aa112a0d36cab1624f131260a5a0320002501904328c0927a144010aa1129b6558d481eb7e0c0151172172c8d3a644fc068b10000020680d000ac8166a98b6, 0xa709ca5650a4e352929ce24fa2c2938951f60008da51a5c084000010220640004a00e01010ca30249e87d819145306599544b741a6da5a4d358e5225e4a60ad324fe9c69fd3bd4a0549c80200009591af4cc4982968aa000, 0x4a72d65205a12548c705564a2986ad89200096c020194994e13b8079b74105f25e9c23085f00009496c020194994e13bd364e401d348599494247d93e03458929e520c928c7d800a0d38b2927d2c4000254a400806526536, 0x4a2957262689482c32ba63a41471368b617c000250040329329b5389669ca60a7a35201d2d8fb12541a71255ca54706fca416195d318920001293d4c19663ed2d8040329329b5384e46a403a5aac62f886255ca597e6bd1c, 0x2d55c150614536cf4831c7b2ea88a50ec0481dc353c12184e1be106000255288b60049f72ba64aaa3ecb55705418514db3d20c71ecbaa22943b0120770d4f04861386f84f8003222824e0003222704300032228c3ec0004a, 0xf28e70cf90249ea598924e49c45f54aa909606f8009662fb2954a9de9c45f00009538a694b39826a45f4a39de9c6a1106a3837e520b0cae98c5f00009494483197161290830000949445b0029824fa522684c35940d0fb, 0xacb346708e81c0504000071be4fb26141ac2519300df00012a60cc30245180004a0080652602100e96a694e24d1290ef8b0ca45040004a00806526536a7001c49012495936fa25bac330d3013e000128020194980869b538]
private def sub_c_0_5 : List Nat := [0x49528c5a13e4b33225ba604e54ec4900009401c0224c0334d93d5389669c8490be98296aa1a5394850538d484b193251d65acc256972511c14726b0b620c9b0b10920000052296200012b264a3aca3a0700e000012b264a3, 0x942d0020194994da9c27297193f26a5404277c491a94b89e93c807c98074fb4b54c659d2d6560353fd3e8b6000128020194994e29b0924f201c0924ac9a2d25bdf44b295139545168000250040329329b53800e37c49012, 0x9a22d80004a00806526538a6c2493c807c982d00f1a94f56fd2e56416d94847cb8b8894e694e24da2c13ee574c607690095b8349ee18b40001285a1a900806526021a6d4e003a7297077d2a27016c3244acfaa4e9f85b000, 0x5b6c296d2d6610a20f69134841b03800009528c4a8194994e29b27903549d31cd14f04b6b25424fe196e1dc1a409b6921624c89b2aa8df000128020194994e29b0924f22d2518124f42dab34b2948969344d217c0013c26a, 0x3daf6c620006444bc700000940100ca4ca714d849279a874b85a4a30249e85b5640e0985234da2c55552fa6c9ac2600004a00806526538a6c2493cd4316928c0927aa409b66d1624b4260382a20e20a412589c283e319188, 0xa200493d126221526a5021b12a830a29b51a386b892048ed306228b03eb27322da2d782d03223430ac5721ee4051fc6800009401c0112e5361d822e14294d5462571b120493d0240bc5d013b6a1c18c8b998854cb58681e6, 0xc9529000bc2215249700200e1d87083c35c3902f15a2e8ec5788e0064b30041da0988d083000094a7c9812e352c3150b0b206e104e1191c039105c036307004eb191c8000250040329329c5361249e6a1a5a16928c38064, 0x64574703312eac5cc0c0527c6707facb66e538c9ae486c504002be1fe3fc000051fe641b98ff000c896713e000c899092f0000054212d0001294f93016928c0927a35207adf86500806526536b8770493045a702493cd43, 0x3030149f19c596594a73ed25a0019156f2ca000250b49460493d1a903d6fc328040329329b5c3b821c093045a702493cd430c9529000bc2215249700200e968680e953e4c0832d859ea5da70d33a4c3303af125ab770412f, 0xa924b8010071d2a7c9812d0ec3841e10635c3902f15a2e81a9d8e075e23830412f0645754b31730365554ad159634c6d14e6c83900004a53e4c07492e5b0b3d4bb4e1a6368e909e61981d7892d5bb820978322ba38198b17, 0x6980954581f592e12c62da1c04310c3817fe06c0d80048f852b8b4c37ea6ec492e0485d1850271c0bf3192d404ab6909a1a8c00940004a16928c0927a35207adf86500806526536b8770493045a702493cd430c9529000bc, 0x4db46684910a924b8010071a276470a340fc139509282e8ec47000804a000250b49460493d1a903d6fc328040329329b5c3b8352aa492ea702493cd430041c03220024c2f0229419de392b85895418514d9bf38f5c43b0e1, 0x61640c4884c0001294f93016928c0927a24c114020194994e29b0924f22dab211025c6a40105e2b45d151bb11c07c9660083b41311a04c0001294f93016928c0927a24c116a520000806526538a6c2493cd4316d59032510, 0x1a03a54f93004a4806284c59ed3869b0c5e2b74978326625d4c098927c6707fb375c87ba1b8250001294f93016928c3200403342526538a6c2493cd43a949c49f8124f449822a0016d5928826da33524970020ec3841e04c, 0xa8559ab202104b56e70cf94e2762694e24da984581310361928481b000128020194994e29b0924f32dc5a4a30249e85b56435207adf80204201c4ad2e1be9f6a1d4aa924404c064a2098536d0940049a8c81b08a9c67793f, 0xc896184c00006f235e9c12a88388290496270a0f8c646216db0a5b4b59842883da44d2106c04a000250040329329c5361249e45a4a30249e85b564acc4405f11203606c0004a00806526538a6c2493c8b49460493d0b6, 0x762b02408090120007495a546bc54e1f22bae171c0370c60002529f2603a65184503791af4a5a0253053ca7a16d590884b2c912ed3880225c01d4bb4e3a4c3178b7525e0c8240632ea606043a73b41311a2f60b65f5d1048, 0x9834d93ca7a16d5925dd4a4e334432150178116f64e112b4b93181a4c34253691035200aa492e9803a54f8c52606f8240761c20f031b0c61640ec657113846560b1070b64905b4768a1fd69abc42487d1a58363a6f09f194, 0xc8d7a52d4b2c9194a5181297752a9b2719c22569727a9a298c0d261a713053c8b6ac800aa492e08a026c4aa0c28a6eb88761c2d31c2a470fe528621475163b7322ab012000250040334e00de46bd296803cb2c9194a51812, 0x4b52cb24007ca528c094bb9829e80154aa924baf60040334e29b0b64f29c6b24d19c24413186412a06a97261a12094a80450122f2aa8d1458a7cec9301c28d01e07e09c6b95092875c5d0040e00100002501bbd80100c807, 0xacc0240004a03791af4dec00801d2d4b2c9194aa55499464b8010124f53040427bac49a85b0a20554f8a825727b65f04aa2cc40a66b589c28388120610da3e319180294c296b3c001c3586eae06c85fc0400009406f235e9, 0x9406f235e996c94e524b200f93025a6905534d3b8250001280de46bd20225b2530080253a544a900665181203c6a53d154b7e45d388b6acc9e52ecf00120002501bc8d7a65b2533172c802019a714d92504b4f45505b279, 0x278970205640549ed3953800e0002501bc8d7a404a5a9659200425400e966a3a553520480e8d899c9ca71a7e5000680380009406f235e900f2db260254a696e590090001280de46bd201c044b64a72c804e4c04a96c04000, 0xbd202003ca322404a8201e3529eadf8094a69608bcb8a8c9c5394f00080002501b00f28c091544f402089504c8d7a485cb69772c8ec0b605469d3f2800340240004a01006f235e900806404a5a96592003cbe0246a660cbb, 0x92caced9f9bb6850083c0000200f256b3a074150250009580481d054078000070369c80d4d39c69880e8004e4a027181b0009c12b4e34fca000d00900002025004b3802000004b5c02000004b2c01c0004a0080640de46, 0x588ad14992f2d0a302615b09c6d05b863340c74320006443f4318006458d82700000812803ca193e3cd3425d4f15982580000212024000a0539d2c24da8d4d1388480000042004000166ace59d9ce93538d3408000025008, 0xae004a50d0208a14db81b62a6a4715a8b61409f196265f95a8380000026ac3600000812b0a589a0528ec224708a14ca50cd2841940004a00928c094a10054087487153e114981b76e014ecaad8542c8073aa951e030292f1, 0x610944f6a4291a2600004a00801c865060c8a6c382a20d55c1501c794604a50a56a04246b1a5e0567304922717746a8e26e0560003b9386f82480025d4f1598488000025bc3b00009401032614ae2d3251aa00ca1b14dd89, 0x226a6570076056628f7a444d0e7e6d07f1309027ea6212b46aae0b40560000400409528ecece70603e4094b808151815570b12a830a29b0ca74ce39c3ae21b09cd97545988a50240d41dc2207532238d5310c270df05a000, 0x9de98d2c4a5a909fc240000100102500794604a50d029716742002a9bb39c245460614187ca564ae12c325895418514d865ae21b1a6070b2ea8b31029294334120440ea644a130ac6466071852610b296d2d62a4a994400e, 0x801e815064b00ae5184806043c0911b12a65cef8b095334ea409424b4faab25f1300002500405728c2403021e04a814e623938137895a713b4582774b14faa425f24b5583280009401251812a0534670ce718c2553797b, 0x4be06c0000409528c09502ca849652cb34c628ab25664be2f80000409528c09502a9049538ca596698c5153eacc97c5a00009401003d02a0c96015ca30900c0878129ea8a45827e4c458ea44d324a252ab5644be2500004a, 0xc475c5a614fc5609f1930a5f95ab13295308528094a1a042567017b19a74ca10530a8366830919669c4232566bf52071aa62182484900000812815ca30900c087812a054192c0982f62505a0be03729659a634f028a9ed66, 0x4f88eb8b0a29f8c96b34c5f95ab1329501cb80b80442940ae51812a040c0878929ea8a45827e9fa9602a5482844944a5569c097c8dd521240030a571699624668cec56b13320940000102502b9460c08786a1d2a82c59c7, 0x940101215ac0f8217892f62e0c8aea9f26128c3884501800a8106436f419b80535520cd42ac45680594604c2b61385bbf9368a4c4c0b405cbd17844545a058003225742d0003227c4260003220660cc0000700812874e2b, 0x4f20b8005069a697d34d6605c00138d4803a06c0000409405815ca30900c08781294340825a5803697c174b34ac9c6a40160009e12ed6405c000250049433104881b0001940d870c12a880b016000194158481240580b000, 0x4bf3767aa6f12b3b6a6a5e05c0000204a02d28c094c19641201810f4f158a81506220962b301b4f329669a6b0560000204a94604a8102b0900c087816a0c9600dca59669e0175644d69e66981600001003d06a0497c17566, 0x709027327e4bd50aa02714af2943281600012802007a0405a518129832c82403021e9e2b14a10562452fa7d4813f53f262a320cd3686500149291a634cf570198000940128101694604a60cb20900c087a78ac528415891, 0x940127382a02d28c094a196d2ec882564e35202000009401003d0294606a6ecf54c62567a25ea9a586b2d631440b80004a00928c094b8a8c10015800094020024a3025286810169653042403021e9e2b102b4ba0bad127d, 0x252868102a9ce0c27325e080122b1cb322095938d480800002500400e0a85b50294739c184e64bc12032a7e4808a5288952414bd3c848000128024e705405a518129434768ca6d12359a69a790ca00003a6b0b247824000, 0x2d28c094a105539c2001ba94958328000080aa73a710800001582e0800b80004a01001e518400716882408e4fc9c018229a5e2542000009401003d022c205a5181294350d349184ef46669d114ba9b2b1848000128024a3, 0xca000016095441c7311f50e55c2c4aa0088dd4e70720000100d4f54fe1200004a0080ac0b4a3025284174a50ca1200d4f54ff5293825650138c17000008128044a30240ba5282b9420e2d10484fc9c12b4e309000025004, 0x2419659ca502d2ec174a1a7c9ad2e8a2a3a9a9340bb1842480004a0080200382e05605a51812942008328380135229f54925c122d110b4d29df2cd1d9a69c5342614ba042b1a7faac3ec390453d2a5d4da9f26076ce9406, 0x540c08e270a701c032276b09825516623eb625505650f8110ed8fb6ec2480000409401e518120cb2ce528169760ba815061309a5089569a22600004a12528c090659672940b4bb05d36e5026a1bd5904c00000812803ca3, 0xc85412b11c94b3453502e0001c4a406400012a518700c85201700009405a518120560b832cbb94b2cc495624d534451156a7d36c8e0700c85201580000812a518120cb2ce528169760b815ca10042484c25dac82d9354d1, 0xacc19704aa20e3988149f5ae1624120440fe3e319234698c29652d65b46c4aa80e510dc17005208e5c148a9973e3d4c3375a9351ce782e0001280202b02d28ca807023996673a700ca0000204a94604a60cb205605a5082e, 0x481102a0f8ac452b19370284d3185110594b596d086362250618c8a835980728854c8d17007d2e03a94caac0cb524c312e7c2f487b864000128024a323996673a700ca0002500494604a60cb205605a50802a0497417562, 0x256074000040940200b4a30252865900997607aa50480816881c009000010254b205605a51812943408170642a01952bd47012074150090000102502ea0d28c094c19640ac0b4a1a0565f04aa20e3988149f50c95c2c4e14, 0x4ae0240004a00801c0b0092160ae5181294200a8154aa925409e92eb2f61304aa2cc40a4fad70b12a830a0240e4388e90441f052b194a5966efdaab4c61411d7e370ad46c713406522074919b66ff0142f1c09b607800283, 0xc88008711d204aeeca3c84d26652890862b816595542c807389c51e10b03af1588ad149e08642b0cade3643c3f58bb1d518684d0016000010254a30252840f00904a024000040940780b0092160ae51812a052e2a3865, 0x2c4d88d82ba5a3640ce4c98e9a53002eac69e020000a2344d3382e0000054de14541626eeca3cbc0b03d81e48e3346014205600191115c846e4eb37903c00000b4999404aeeca31d21c72f0165b0d381658a0866ddb8016, 0x900002500401201c12ca1b4e0f26ea7e4520a939012a021032ae5994f2d53c260ac69a021848aa14bd318192d210c0011b4cf4b4b10480009f93e8b1abc5888dd2d0860002500400e02650da70788a409500a0242e66a7d, 0x9409650da707804a805010553753927e45210e61a60ac29e32cd3799a0640b52fae1625506145360aeb8d8454598814b4c048123193085f8b596d56a01cd23131f7440a44751a839ecb92802806911da823f0860019199e, 0x4022380d2800c9338329dfabe46d28d2f21606537870aaa9a687d144cc0940000900e2ad3e26998f451340700009fd31ca70ca000048074e32d530278ac69a13b538a2806534d2daaa46c32000b45692d304800001c04804, 0x9a5436654c84b097d3c53a0e40000200900e46e7a01aa5f5780c8304a242d378644d3932aaa684f92c2ab9164c748438000a1f4513306400046d3f55e4fa9448584300001c0400409409680ca1b4f4000903c0860e138048, 0xa8185c40640000245116e1242cb2f2ee0dce205b000644a505100000812a50cb34ba26000322cc22480000923642f2b251a835513008600002439514a489bd3b10bcac5003e80000e024022694c993252d174ecd240924f, 0x2369faaf27d4c294654086000010128439ba9c0470640860000380401246c0d4f41641c03ea68c989a6698864df4e00c83012543c325549c49f25ad564b2261a4a4f9952c52f2584c67b2675162dc2885b2a20e398835589, 0xb43252e27908a2fab11201a2154610c3000c89710c2000004848be0000252ca759c02180000404a46c218869ba2ed380430000100484a0353d2a6a60ac530ea701294a98c5d8190614dc5d800a5e992915114d82ec00007, 0x18620a808f0b6230c00007008025384dd4fc0a821825abc9f530d47a2f2a0621854b230e8d8c400001c0204a4e13753f55e4fa98654025a2f51c1504310d46c6191c9c130d3c27cac231000004094024590d800404a50cb3, 0x9cc9713e56118a000048040549801f5614f09e69ad5349897e710c50001280480412a0a8fb24a99ad26654c3a8ea0a53a671863146c26007c95eb0d154f29b6a98c300001004d012446152e27cac2314000049940aa8b962, 0x53e4c0dbb700596556c2a11cea3c066075e2a1558013c107bcd800343a89a3d8c50000041602c000010250099432cd2e0c4000128022709ba9f8150433be094620953ed30da4a4a99533461a7d18a30c0000900831680985, 0x4d49e680d17c989a063000008025384dd4fd579200c308677c128c5a023192e3499663140000401201d384dd4fd579200c308677c12d0130b3992e5b10329f041563a763c134282a4329c588c60000242500407c36415e5e, 0x19c899114240720019113719c0000083f07e0019111518c000025019cd6c40c8f01042080000400e094623491869c26ea7e05410cefa40abc316a3a8294e99c6353c4d145cb126310553c7825fb633e06280000802403a5c, 0x49899e9ad234d20e704aa20e398814824b13850220f83158c98507f698b596d2fc01ca22b52e0c4c5c1d08390000242500418c2c80902bcbc3a54f93036edc01603fb2ab6150b201ceaa54780c07381d78ac471782097968, 0x4c395a8b88207e000022700540946234949404a66cca0720e40000400e024128c40249c01524a69230e6ea7e08677c62a7d4c345c4165607329d3503900001004807a7937530d17a8e3100902acac9812bca7a7498d04d50, 0x246491c104000250090080e461a709ba9f8150433be0941fb499432cd3ccc8192470c283f0000242500407e04a50ca51922081f80000e0aa5acc84d29e65883fabca0933d3ba2c20931a5ea9e0fc0000400e0266ea7d, 0x1a000004804054b6167a9b37c3a5a70cb1b4c3303af1c104bc1915d44c29e4728a0d6149928c5000a6c74b4e5e20c897b0c53e4c16c1be59ea719883627c6715696518abc85383745a9218d29016e76a240a7000c894c0c5, 0x152c4105e2768ec6103a1913ab48db1c81be378001048b637c0000701201074a094994d4150511bc0b2caaa95a232c6d3251bc0000384a0120114f9301d282526535054145b838b1a0a5acaaa95a22146d3251bc00191127, 0x5539a828924eb51d3e8d9abc3186287b0dc37ab85895418519a82c38f5c5be3b76987582884909ab254581f2d79904d18a308c600790773e3b4b800d1bc000038090088252653518a0a94f8de618a858590337d5c44e119, 0x4220cc1f80000e1280480407230d384dd4fc0a8219df04a0fd254a19669e6b355341297d265351052d46f6561579813e8d9aab3fc158c51d2a7c980ae05965550aa95a21a8678da64a0fc000070080265aa094994d52fcdd, 0x810c1fcdf03230c1c825994d25384dd4fd3e84c5664d154d3dd10a0042d3e8b14802ac6f800b312725808215600079a5c98731d34082000010038391869c26ea7e05410cef82507e42d3ea4098f3353424a96127e52cb3, 0x51607d648cf19831cb5b1801e41c06aaf01a0000484a0081ec2a8c6164a7c9801e1c2c3150b0b2060b04e1196e082cdb3186322747080053e4c00615a0d581d78b8bc104bc1910c44cb19660233b4c6a2b8b71c200003809, 0x2be2c4000091641546106700001c0204a01237c2183f9be0646183904b329a4a709ba9fa7d098acc9a2a9a7ba2139a59d0005477d3e8d9162902af51218a1543d8e1ae16255061466a0b00f1c7ae291ddbb4c2941a833942, 0x4994e01f8000081280480dcb210c0911c0612869c0c949937c1c80000801c0484304a9c26ea7e1860e41fccaa0137e7d34903226252ce6acd54d3427ba2037c06e56a372d42d0a200411433a97536a7c981c316203400322, 0x940240381894a1f527a68963931348c200012803809cc0064592630301f53464ccbe9a65ad0f4b3458510b6b081c7315895401848405a0000100484a0720372c8433be93296a7e03537537e5607b29d3b2630300f400019, 0xf29d415474df4e02d26494a93c614c39909a42d0000129713e53b18400003cd3a292c5279f6188261345660b4000020070720372c8433be0941ed380334b66fa7e0353742d0c24c934e8a4b149e7d8620984d15981e800, 0xa2c288b70b6b08a8838e620d55c2c4aa00c231ce1b7a072000e39cba6c31c000094c064ab18c30000272b1400b40000200900e0f41c80dcb210cef8254fc06a6ecf40b498d33d16a43341414b54b89f2b0d634d00f40004a, 0x21e9bd33cdda2c1006c05a00001025009011286d3d0198612130038ac20a93c03d0000102500800e024068433be0972c83907f4b66fa7e07a06a6ed0194369c1c24f0901f53464c4d32c687a6399c16937d3812430e5aa59, 0xa020e66680d08677c1e87d21696653967a5a0669c10f4de1026e87d000128020070120f650d010733340684304b51c2d4b04d131d305634f137887a4f0334b43e80000802425025a8f4041cccd01a10cef967a5a0669c52f, 0xc295c54dd00056a881230a61198ac4829c64b5807570698bf2b56261d4cb81a35046cb69441132c130d50260ac2a44d4250050b814c8760990fe1d2592cc16a5802800001006d370320e48588e21f3753f04011c00004804, 0x3527c65449c1041680004a0100100483999a034219df04b40650da7a000583ed37032238240389ba9fa9782b0520a0c254797c964140000940200200900e1f406d3703210cefca1b4e238240389ba9fa9782e07333680816, 0x64a1086e88c5143a95eb0ac651c0d819f61044d1f2358582300027e0ec0683b00004a10cef80d072168bd876a5b4bc0c87d00002402028073334219df49e59c5587600001e6690ba8e16a544be5042ec9b2610b4002ddca3, 0x4fd38c0f0c413131ea9a7b03c000020090329be730b221f335a481699562550614536cd415e60ae365ec22a2cc40a40f14a19a09036b25118376582a64ce1628b1581c0078005962cc6130a571698a6ec4d70025774a13b7, 0x1a078140190614dc068000080941c81e0252ec219df12a0369c52f4de9fa6e8280000100483901a10cef8250501683e876a5a0640f5385049d137cb59cc9732fd3a4f6078000040fa094219df01a0e42d0280334e137cdd, 0x5441c42885e2b00a00000d0120792ad46a940940ca74a70094000080081280480d00e0792acba02551aa559d0552ca9bce50609607ca5719215825a699a60940002501a0780680001012a5c59d0780aad3daab516a40f000, 0x4c447aaa91b096000048b2004288140450ce0a00000d0120792a843a85501300430000200684a00e0245902503c9565d012005674154b24d29e68d51c1e628a5682808a19d4ba9b53e4c0dc8390860019110a07200004e09, 0x4c34b82f89509600004009008034250070323e40f255a955193a02597404ace82a96410d2584b4d29e68e0f3a212b4140250000200204a0120340381e4ab5180c8f908692ea527497404acecdd11f50879a60a212b41451c, 0x4e83e4128210965882d51c4d247aa126004a000048b20041694ba9b53e4c0dc8390b4000048b200416951071cc47d428d8966a111b985a000008228670b40000400d094010038090323e40f255a955193a4bab3b37659268, 0x3c01003ca1ca59192c25793f7ac2b0f3bda9753c98f9a738e6ea6204a0000204a07807a50da703c00004004094026ce81e4ab51a5d0259cb4d4180f94ae3242181e0000200204a00e0340481e4ab2eaa354ab3b37659019, 0x4f334c2180003c1280200901b2872910f0795212aa5923b296598430ac97535a799a60f00000403c03487cdf9cb33c8da6fa5d4e133279a21592a026c0860000680900807b2910f04b37e7291b5029be9703c0000240684a, 0x720a00000409402403812942008592d859f8254d8d137c1f8678451d2a7cecb4e260ddb03af103a50c46e0825e5758bad56207e5e18d40ec0002500401a024094a10042ca8d26ca440a14ba9b53e4c0dc8390960012ea6b, 0x12802007012a7c9807108a76474812942008df07e6ec074a188d0fabc71e8a96202ff13b045aa84d03c1a0fa000020e92ba4641cbc354e3503e800c47652815001960e40004a008024094a10042c814297536a7c981b9, 0xb2aa85900e7552b45bfa8f0191bc678b550ab101112f284ff0b428c13e0880004a01201003a9f0041c4229301649b03b0556e66e474828025285345120fb65550b20552b454780c0d51bc678da5884bd928d42f4605f707d, 0x360a22b52e0227898c6a3e5223a9d61c8380cb83a8b176a0be4508905e0000200909404a50b35c28a82c48021641142a87e6e61b12394a1d851c2e8000120102526c0ec04a508021643a438a9f3b21142a9300fa8d03f05d, 0x455c2c4aa0c28cd6b8b4c05e7f8228550fcdcc3624720007446acd814700110000081280f00d01201f0a57169804a50b35541626b864c0059482ed97b08a8b310293ea528760510481fcc2147c64c281d2d65b4c217e00e, 0xe1280481294394887a554b247652cb3087932b2056a809ee9c04b04544136a680ec0bc7487153e764228552608d03f595542aa568a8f0b619867ac41b6351b70220000342500403c02403e4c4f604a50802ca42c936076, 0xe03404e5221e04a5083c0455213a53804b296568f34f223c128000080782500d01201f2910f0240f01154804a9d017cf39420ea608f3a200a28e269a849808f02500002406a5c0875081d000236a069702f0000780200d, 0x5ee5dcbf3de0840015f0ef0fa00000e14b1377651d97cc433460142cc01527c0760000100680909532b2954896b29d302584e94dcc90c312e1980000409401c04ca109616c004ad94a9565aa5c9833113404b0000780204a, 0x2c889b006a7204aeeca3c85949a4ccab2c65d0d88ba268714a16e0841c544e5e0c46dce0b7708400191001693328095dd9465b94a642ae162550614ae2d302e5975440a43b0cd180354213bb51563075470558a64ac87d, 0x4d330d305614b89ac3b521a2c2313f8549f00b800001644a82b81d75361f0095dd946972c486dc28302b8cdd4fa4d88aa7469332acb267960598460549f09fc3bd156fc354309441d6a99856321bacd1b200e306b803b000, 0x2379493025e98f5486c82b084002cb012bbb28cc282e99a58e5be599869e53056105c00000cdd02577651985ca49f69a81169332acb24a26d9669ca74a9096421016b12a830a02bb2f61151662052334601b93ac1b417056, 0xa9e1700000d0121280381e00846f294c398e9a06cc9f05697ea905b0000102500d00e0780482599b9488785b6929280b4caa709be6ea7d0cc0b89b2594e20602b5164d28702153b4f131d340d99601700c00001a0240f004, 0x13a5b20d07c10e2bebcc650fa0019e0ac0f800000a1e0ec001911e10da000048a2164a6d9a9bf0aa189bb8660000240f00400e03412ccdca443da4a4a02d32a9c26f9ba0b93e93623616d30278ac7585340d993e0ad2f88b, 0x81280c05c94209455e523ed3106c8820792cd2ad484e94403329f2603a64fa5805f3cd3ed2e4ce4045110f1641543106d5bc3c6b889c5464645f9be058c3054b100cedc1059055a789d82076108c606958342481ca1357, 0x940101285c94220a4f83c1567d80c65221e2ca59cc44aa366a42584e80be884f31449f69726720219874a9f2601f56c2cf52ed38160cf1b434ce19b9618bc5e1370064430232c6598050e8bfd76005c0b80000e0340f009, 0x12a7cdf08e232c4054e2760884903c1a12e00000abf11c000048b219e34dab88d000012ca0391a6d5c46000012a7c980e91442c96c2cf52ed38df0cf1a670f03af1163820978322ba1d98bbc35aac403e80000e07806809, 0x2450128000080480b4cd0300000381e01a02425004ca42c887825030172509f61562081e49f02e9a82183a98f5912c8d94be9eea05104d8288330e953e4c03e8550c41b44609c11ab4416097546dc18608410ed5c0b800, 0x645743b025cbcc5de14099cab2d6a9cb4de7e69c8900380000684a008078048a253e4c0388e9033948590550c41b446d94138b44df02c5464645fb100ce2b9860a90ec09672d8cc4ec116ab884de81c3741da720700e000, 0x5000074b4e5e24bf03e0862e0c8aeb0c5b06f967a9f04cc68b6a8cad2b8d452fb06e0d5a0026000034250090080794f9300e23a40b819ca42c8140a299a05a5081c5b0b3d4bb4e37c0b0678d33866e703af1162dc30412f, 0x3e80d4000e9546178460350001280200900ea7c980711d22c96c2cf52ed38df02c19e34cdcb0cc0ebc5b860825e0c8aeb1704ca15482955342742904c662bd89f19c00a5f0bb337050f680a08936b48e0e2100500019130f, 0x11a0d400004094024038710aaa7c980e91646f8160ae6e1394dc835618c2c81884ae22716091928482c54b1820ab4f13b0413a34ac1abc42481d6916c63a6d89d07c6044f8c84ec6a2c45192375808ee47c7492c6d65041c, 0xc0eb19662d1588ad15812fc1008c678d32d0b702615b3606750eb61c54ba0a590e016dc01b845168361762f403a0f11f38a8eb0b1070f584602c003220ab987211f03720f0003225720dc000090e215474835b2aaa4942d1, 0xaa0b1b81b937c22474d71138a8c8c8bf6182a5059055a789d823181a560d5e21240e2748716c63a4e9811906228ca3a01d0000102500900e0780681906a380790890e21554f9301d394acaaa164039d54928ae2a3c0646f, 0x53840cf919649c0e46983615a17897e0758cb3182837b06d87042ec0b84389f034c221f165b372993b0c0a3b5c90ac058006447f03e0006441702e00020988c54317567854ae05c000c889603700001025007012a7c98071, 0x9401004a9f2601c474a9769c098dcb0c5e2a154829a6e04bc4e84c302cc57b13e338014bb33786cb90028000940100c4a102e0700581c0001280480400ea7c980711d20641405506a224790e00160b0573709ca6e40ed94, 0x1d22c82ab733720d04e2c15464645fb106182a56aa0b20ab4f1383563034ac1abc3022748716c63b5e49f3515808ed7242b06e001912b506a000020071d3650818391ca1ddac81d0500d0002832540a000567bfedc40e800, 0x4814c12cd1a1ae01458c036e8a5c30055b2aa85902a951e032378775a2ad0978cf1ca52c0eb633120140000900801c388e91642247908a3340142a837068a85548775a233c7281d6b20a00280001201cdf0f2112a7c98071, 0x8a222a425c11f4d418cdf5024601c26f2f74c2b15a2a9a76468a340aa1facaaa15521dd688cf1ca074028000940780680900806250a9f2601c4748170339485901c156008180451114de9a831a1d37d3797ba243d13351c, 0x5faca4a516bc168605a35356eac5a80a1098b911d8189171dc072920394c1334ada246fd090e07fa070001d34484e1ff01c000c899381800001c0680803c1280480402e067290e90e2a7c9801894201652cad09695479830, 0x2f74d537812a58446982810f55211411d3a953aab9180500000681e0139480b8190600c4bdd354df4dc0900200acd70a571698a6d50589ae02c812664134a880fb1801e41c16055110b6aba3486e737e67b080d98c523ac9]
private def sub_c_0_6 : List Nat := [0x314910f7c2d050000068080080780480700acd70a571698a6d50589ae005c0ce520240c29a8310705ec0e62b516c28288275f98cab5626522a54141d30ee8a13eda24804613164c4d12b41981c0000780680401206418031, 0x2840d00000d0940100f0070120a15101c00a05c0ce5299537da491b0962085597b4c619a91a694c955eaaa600620000681e0940240e005c295c5a629bb139481262b61409d84184c64b596d1b051044d1f1334c09732fd61, 0xc9815904a57a7c0c40004a008078044a102569c1e848a6a0e0140000121280e0289869812e5610380000f00900e03402a9b050a882ad89059851500170339481883448e0f29ab8a4df9302b2094af4f814000008128a50cd, 0xa07250d00025334140310960aa6ea4a4fa1009b26245c46c2d8429f09e2b1d4f4be0140004a0100100f5000500c650da70708040d24f06f5ac3852d0960000480701b9302b1614af4f81b80003c0240380dca54d5c526f, 0x553969ace606005c0e4c71229f2b18170000100380d21601680a6893e9612fd480360700000d0127b29f01b0000100680706042c02d01a0a962a401b4ea30a63a5fa7d4e934a799a605c0000901a1280200703d9480b819, 0x98958c21349a6ee2ad8a4a4b15229f2550b646c5c529b756e6db8f0b6b4593601c0000100f1369e89f42d80001a01c0f10b2c7312b181298e9f087d38494108000094b8976b304000001003e4693f7aef683100001002d01, 0x5a2b11bd12f19634cb436e59624038000125625506145360b03a06e45ede9239cb0bc0000480703c0353ed5e4c55212a81b23a26252d664d02f019a6c2235004305c0000100381e01a0240b98f06242d3796300b4040e040, 0x2160168081c99537e67b492365ee7a4e04fb5793105c0e01026201c0000100381e01a42d37805a029a06cd24a2948e56a634ee444385404d89bab2070000024491245dc2882f0e91fd6556c2a164039d54a8f0dc1440646f, 0xb6b4593604200007885a6facd31d3b918a701700000d00e0248596300b3802d91dacd31c8c05b000078020070120700b98f06242d37805a02962654df99f3b1a491b05e9dcbdcf49f8988384c4acc9701780000807803817, 0xa90954212680b74f92fcca9bf33da491b94b3d27e27d4c40ce6c9114d821aa001700001d3ba699a616c0000703c0340200900b40417d484aa42c0ba6f2c616c8dcdf0b89708ed630854e9a4d371716c525529b756e6db8f0, 0x6216498620b5aa0d58d1055a789d8c21a5d281c6958313a5b1815796a2c451da3292e1080000953e27074aa15a2144350cb1b434db702f000026b82a0536cd4cd9c723e0700000900801c0f00d2160168081731e0c40e02f, 0xe07806a7da7d5227326fa7134087ce0a0298a8cd240669b0920a25dc446a012e0383a54f84252ed38131d2618bc552b7b25e1ac37981312ea82100000802680cd0038a7c748a29cc9256f02fae2270df2c15464645f88e, 0x780680900801cb190b02e064878059cc9be9c24a9c046e808aba48254cb86f0000340381e012010b190b02e064878059cc9be9c24a4ee63c18ce0237406a453e4aa47652d664d03652fcf34fa1092012215617000004, 0xa7c7489c5464645fb0c31482d8c09d1da38d483660fe1c00000d01228ab85895418514db3537e070e3d710c55016bb4c4d8a2c0fcd7cc82696d31801e38da420843516051bce0e01ea0481c000c889087a000c889a870, 0x9e658c87a6fa709293bcd0a032cc6203aacd591340d90de48933a6222207074a9f0e0b3d4bb4e04c32c6d09e5e2a689784c302bd9f51760f40000481e53e3a46c8625bd5c44e02f5464645fb0c30882c383180ea27548070, 0x17e6f8160746182a505b10550ec16fa9ec4ed1d8c2d53741f112a1913b005691c805e001419320f80014f9d02603a5a7026304c3178aa50ae4bc35981312ea82b80001a0100381e0120140b8199c046c85ce631e0c42e258, 0x8443383e0797a61d84cc150f80000380d03cd987b07f7a6d943e0a383c1fc002872f21fc0001e3083d57b37b2a21f4000090d213dda8690000240f2672222886ca7d4de46c74a9f2607402b8620e0b7aa7d711380bd51919, 0x54026ab8b4cb1399007b4863038c8387405846e79a7d4de1f43f8ed0f873443bb00fa000009a410e0000200701207b0a571698b699a91b9e698aa7a258b48226b87c1044ec3c87c0000048d08200007806e14ae2d318c2ca, 0x9e658c87a6fa709293bcd0a021e92a88fa85310798d90de4893726714498aa011105f5c2c4aa0c28a6d9a9bf0581d0e3d710c4b5da628b03f9904d2da01ed210d07d48f17117a089ae0bc0000403c0254db350d38506cd70, 0xb581bc005ada96170000040940240b805a03398c28309869713e56105e0000201e01a0242500700b404b190b02e06487ce64df4e13ba4a05f2965688f1e605c0000409401c0681e0120140b8199c046c85ce631e0c42e258, 0x2362aaad8170000780400401201c06805a0205c1783806368aa55490353d12aa822372ec458050000780400401a0240b805a0263c1c031b441227a11b9e7532ada584be256a44c73ec9552e5a80b96a6d506fb560c4005aa, 0x3c0200680500e05f29501a94956a4838b440bc188aa4ef382a18194d14768b8594c537ea996102e00004a5950538043019a6e0c40000403c0340380902f94a80d4a4aa8a523262a3a9a29e5564b80bc00009008037294f4, 0x576cd41607eae38ad4594a04e3b028e32314d81b82ca2920440000100c0180059893934008cdf4a201aaf4f44c40180000d00e0100f005a0258c154e6033396968de4943101780001201006e5202f398c284102e00004804, 0x62030ad6075e382097a263021056c0a728a0bc00005062030ad607c108994f9d90836555904100001c028312b4bc49797a53e3a53409c28aa3d68ac41b4351f7041000a84819450620000b81e012128020051b36270a29b, 0xa849642b5409be2fa7d0110329313383121f4480615a1c381d6c60828a89853831000011a48169940ac1580000e0100b81e01a016af11b4d354d200d94d140417a6f2c34ca654df00cd240ca6794a31087ca7a24a0aa0011, 0x94b2cc62040acc16c2182a0620000681703c01d3e9634d00bd31524a460cd33ca526c0bc000074d157817d24a4699c1780001a05c0f0070081292055e1b258d3482f0572846203105e0000380901a05c0f00523754c6ca68, 0xb8000048044b997eb1ce64f81640000401a0240281e02ed2409136b4f3292ad4896b29d2c25ccbe99e715639a093137a7ca6a1040000d00e05c0281e4fa58c17831b4f6a2d4daa054040cca4fa655613b833000010254a1, 0x84517d0c1f40d913c3e80057c4d03d00001201425004c12a8838e623ea146c4b35088dc03780002e07937d6696a9dc8c5380b8000028090081700c83f49939a9703e12b2d41f00000801404ce5a6a166b34b523025464ce0, 0x4fa270812a1640b440628f8de1fc72ac425e2e8c09897e01fc00501196144a107f00005c0280903c1280206f08a25670030cb29f5200021f69beb85895418514db350e874eb8880706d313287a276b1d8856a5b4d2112a08, 0x53e220981d05b0a5da70260e876d862f154add5d90320f01e89d8687281f40000553e740980e91f6201bb1db0ff656ca29c2067c8cb24e37c1d01b0ad25ea7982aa7c705a1465793fa2200001e02e0140484a008a7c74a6f, 0x53e740980e94f996537a7d5b0a5da70260581d0edb0c5e2a95d912f0f01a0c09897541a00001701201c0280d03c9f41f05c4b958d9ce5fa909be712582c60084aa409c09880c918061472678e8cb22fa6cd1a0de1143e8e9, 0xe05c0f0050720b2caaa11ce03147e075e2a15586080266c0cf80343a8423c8130000780b8090940114f9301d29f537ce24b02203f876b2b6514e10332c9381c8e515a1443b92f54edc0c49686c6b2ca603900005c0f005, 0x276270a29b0581d2b888069809d45e64630304718d66d216030a927344e0098000121280201e02e0170a57166aa6ec48240a38adb8027294388c26326beb28a48270000780b8054f99653ea6f9c49600cccf0d004c09800, 0x8034028170669f4b1841942956a403e4df3892c05c4b997d9cd630fb29c32a6ea4201a6851a0329f1c5558026a8838e62b121103a82700c00006804012078028174fa9be71258cbe972b1a6e9a006667806a353647db39, 0x3f8062a10d6002c4e1458ec40340000123a47f5955b0a85902a95a2a4c2887751e32c7286b588dbc6d8610001d9328790b00001287a0f21040001703c03403a7da3929d312400720000204a94369c0980000e1280481e, 0xb01870a068ae21ac3d00000e0140f0174fb3892c0be14416177267abc98a8a263a1ab2835d70b12a830a34c0f2b1d6682c0e874e0f1c845e29106c01c5691c9de64386dedadb181261ac00589c28d3163adaad4869a4079, 0x17c9541ca67144168bdd5ea5c19531019a1b4526fccf4ef500208580c3850345710d61040001e0080240b80500e0353ea6f9c40186ca680674052aa5ca909605f0394dc99c51550abd38131a620334368a4df99e9dea0041, 0x5360b03683448e1940000d00e01002cb5a849a48c5239cc168308000120cc09a5500c1042c0410000344b4b5a844602c00001a02419841a909548eda70820000200900a0780b80701a1e93027d4df388030d94d00cd2c500, 0x2e024250044ce288358199cb4d52c0929f62cb3006553e4c0dbb700580ed6c3880c41e8000010760ec000050940240202a9cd4b9264e5a6b980328e953e4c0dbb700596556c2a1552b44350cf1b4c943580001362550614, 0x2e010251631b20ce80ca10244d8158330000780481700e014068d94d15203087a4b82fa91962a429613494d9b00cc0001e01205c0380501a9f4198064d036409a55a900e4208614b81e85f5232c54852c26929b36003000, 0xacd4b534a4f9a6ce42003e0001280681e00a0100482aa032868001226c0581724a05646c1f8eea5b3e12782b00005c0401e0940100480701a019008384fa58ea40390660fa80ca1a019312b9364d3469338330000340381e, 0x80140bd194d149291a6e1b20a8b1819061396878114b092a6e4a518a1c0178000120112ca759cc0ac0000d00e05c0f0080129f4b18064020e01982b4aa0f8178060000340200700a05c0f02a2c60c49b02e49446c2c83f, 0xa474901509b0560bc1983f9a743d2ead0a760ac0000d00e58c7e2799660cc0000702e078068040120140327d1368a53103e4d148e920d90555016826eaa40be730560b445a654d70220fda48c594a1896102f0000780380d, 0x7101881980002e9612bcfb066000028194994b81780000e0780b804012034150064529893e9634aa0f9340d9a4948c1591b26c1ae52cb318806421d649cb4d52f8869f61581580001205c0f00700a01914a624fa9541f268, 0x240202a19636992843000024020e905565550aa95a2144658da64a104001be018a841f00000e0340481e02e1280202b073520032294c49f417ce5a6a96019cfba342c82fe601443643286b53e248981b76e00b01dad8, 0x780b80900a1280229f2600f82c8d90dc104160560a213c23b0c61640eb889c232c405498431482f13b4773ec610395e13b13d691b60ac0000204a00a1054f9301d2dc021d94138a8c8c8bf10ac3105b25284c605c856, 0xc6291d64e64134528b5e0b63003c8398456f5d071b296be130d8170030b81f99de0ac0000f00409405c048050b236474a9f07c4c02b2d859ea5da702605832d866075e2a1552e080641490ea26520dc0a11d136628229056, 0x548a5314e54b13882b4e64ae17f3051a1b21954f93036edc0162d8542104350560000340380401205c0f005a913952c0301252d42ca681b348e6e0a20ad5c2c4aa0c28a6d9a82c2af5c43106e76ed31bd05108e70d4581f, 0x878519ad716e103da61a659a10c00004094014208e953e4c1b8043618c2c81884138464a120b182c60218001d2104152a30d5650218430000a950d890821a82080000e0140480d03c05c2500400c9f41991b1360ac1cd48, 0x5401914a624fa58c15d480720cc8d89b0ac0641fa4c9cc92a7105f4b09a06cd230c231021ad859ea5d4d8260583a54faa51344c0dc9c3618bc5b803208c149484d73a2bb9d802b0000242500416446c2a84105819c3b082, 0x4aa04018a682c34529f27702000002813b5093ed4810b540400001700e0340f009094010032294fa58c1502ba032868002e49e05a7c570b12a830a0941dc0b0298342858ad23881372dc00b00001a0140381e01212802017, 0x1b46aa026e0860000b81e0129f42fd56aca4753e0399a03a01980002e0200f00702c0e10081300c44537a294c49f42da774bb4529c268aad58d3e02b0000200f01701201c0681607080409a7d4df388032294c458d2c548, 0x10078250070120340b03840204d9a82c6e1852b8b4c536a82b80062229bd14a624fa58c2fa68a4948e8a0660c419c3286d4ef4343b24738e9296386859b296b50795b46992a858690c0d11d480871683a22f41135c23000, 0xa695492ca5ac86fc0e3b50841b80e00000e05c0401e0120581c20102601888a294c49f6ab25c23b58c1c8534dc9f13bd110ac0000681e02e0170a2472940b2b8d48a8410c3a0e204e07d64aca2d6610a4b5f0a60000b804, 0x1b329a481607080409b35058dc0031114de8a5310564d149291d140389dc878530329d48eccfa815913601c00001c0404a00807804817ae00180b11154071e6534908c0e10081366a0b1b829b4de8a531524a4745031277, 0x4fb38914a62a47450e18624dc9dc34d63a801d013a8b03f9916531810638ca136b19409c000170100780480701aa6d5001607080409a6f00c8a53125523a0c534524a4745124a77a81590088110000202500400e05c0f009, 0x1201c2301607080409b35058dc150006223329a481c0d80441ccb54b809d345634dc9f26801100001c0401e012034028170081280b03840204d9a82c6e0a800e06c994d2408cb54b80e6a40062235c1378c7c295c5a629b, 0x9663101d4b5a8443c8c0270000100401e00a0240380d02f852b8b4c02c0e100813536040088515179918c0c1059329a4a6f00c8a53125523a12418a68a4948e8a19b4ef502b207e4d83b68cb6b1c60700001701007825004, 0x9e1d1b583a21f34297021a7071d0d0a21d026476d4f0f8731d905310e0440001703c01c032294c40ac21a9bc28a80080162220653e4cfac69a2918a20c48bc2f2473860e8000080080340b81e021329a481607080409ca5, 0x416b541ab1ac4ec61038c113a38d6935f36c57a2781c00001c0400d01205c0f005c295c5a629b5415c01581002c0e10081300c44537a294c49f4160110aa1454581fcc8269652da63003c60b480395201c8e304f5082188f, 0x994d2537a624fa47421d480e83f8e84d799ea780c82f21e15c313b0386072ca29c2067c8cb24e15a4bf03aa7c71820b428c45a9050e8b788e09c0001e01205c0284a008a7c9803e1d20b2b889c582a8c8c8bf620c3054984, 0x4d893a67e0703382087a260e029c1a80000e034048080080780b810994d240b03840204c15806452444198d94c49a2925234df45008827a8495652d644fa9d44310f0ae1c01a80000e0100480d03c05c02a9f2600f87482c, 0x40204c084ca6920ac19a68a2948e920d902209ea15644ab2941ad194d95012ca75084044000070120200200d03c05c02810994d240b03840204c15806452444198d94c49a2925234df45008827a8495652d6407c0d6a0145, 0x4de44500813021329a482b0669a28a011b2ab6150d8929ec8073aa95a21440628f53f1bf038cb50ab115812fc105a1461b03de624c0a1d44c2de3d8032842e85ebf00060000200800e0780680902e0593780645298888838, 0x5a232c288039ba9bc0d4f323694410cf4abc0bc4906e16439a67b8c03a18c3bb1d0be005340be002000008dc0020000f01700a2c2af80c0000100d0771ca0740300001a0200380903c05c0280409458d3e8064529880b038, 0x80f8748e7b2aa856c3208de4bd54a8f5885a14fa8c16e1c55a04e2b61309801a1cc0743b878ab6a4c8d8760c73d18e9e20200000b81e008024038055b0a7c388e96416555083e8deaa547ab409c56c260e725eb10b428c, 0x16598032a9f2606ddb802c076b61c40620220000200502e0780380916000ead91b9e817d344dd4df4c010830035492538724aa040000040120780b8051d200e6ea6fb2ab6150aa95a2144658061614c00600102000400005, 0xab646e7a05f4d137537d30042248178010e204667816a289dc8b5404b23faa40110000100281703c01c0480d16000ead91b05f375378210201c6980929e80466785f4d00040d2690e44592ad40a903f80b000012128020a2, 0x49e00438cdd4d29901bca59e69548da51a9150817a6099f5007f011000010028070073745f52306e9a40800003c05c0280401201c01cdd4de2c2ad91b0433d02fa680200469080b0160000200502e0780380901a04058003, 0xf00580000401a01c0480303458d27cdd0229a018e5f4aa1700880002e078038090080340280b006068b1a4f0021c66ea6f020046925144c699d3bca506e95679d48a849442182f1fd33c0880000e0100280901a00c0d163, 0x240203e53e1c47481a02cb3eca571138a8c8c8bf620c3054a0bc4ed1d62a07448275691b63a86540b0001d20598610369cb040b0000123a4658160a20180b00004c0595285202c000020e9034b3c1334e1caa958601d, 0xaa6960b0d48acd5952aa8223b6e5a4a4ab6243c0cdb71e14568b26c03a0000484a008a7c9866036edc00b00000a46d28d5e0220000201701a024038010073740d16349e02c08cf42373cc0b05ba0a962a453e4aa5841880b, 0xe05c0f00b04e1c40082c0060467981603b3d00d5ba019374b1d4803695541161b720c420349a776c52510f0336dc78515a2c9b00d80000a0441fd2d04e0000200701a0240b81e0073742dce3018068b1cf4a0a46e79dba, 0x35aec83aa854de96276b7604a1d80c80c9e83187481a2c632c72942182a71e88ad174a9c1580002e0243882c53e4c02384d6ecec83b1d10380ac819f20a2a401301c0015c560a9004c0ac0007159f6500e01c00001006809, 0x53e4c00082c0160467981603a09d3b81baa6586b35651f67640e07e6e06b5d907550a0aeca57113aa400080001a07803817012010250050360043882c01604401cdd04e9dea9cf32c35943f29f2607640b01dacc3ec0e370, 0x420054dd370c80c04925596b29f2fa681b204037062144e20088000080780b809002cd54de1454162401cdd4de06a79d5b67a8a03baa20581ee7a0370689dc05a47a700f0058004de9de9c80b00001c2500402e00e6e871, 0x2373d26e8114ef931340101b29441783799e2c937821003852b8b4c66aa6cb1b7002d4483387604ab36069a2020002c4860c295c5a629b1241b9c4378334689668160000140200900e0780b80301646e7a0b24a20be6ea6f, 0xc28a8ab8b4c53762545e6401ed2162d745415c083b35c62b257eb292d782c5a2b70980618f330448039ff2921a0040000040120780b801b1200e6e80b2373d008a77c983640802c0160000680502e078048070940100180b, 0x2c334a9f258036001910180300015f12924f4040c00001a05c0f00400e0240180153602c28aa20ab3d08dd5b0f63199eaa09ba9bc0d1639a541534040ac6046b305c4ee9541383149e058000091f613cedb7e0220000481f, 0xa2a2c0809a002000048040060054d80b0a2a882acf423756c3d8c667b3cf0a57169807d6d5895179919aaa09ba0696280fae8d217e0150200582a292030ff9128274ee06eb35650220400000403c01c0681700737537a68, 0x1280f0080080066180b07168a7a54e12a02c000049cc6141800b000128008170100340f0049420a0098120321201e90f0700b80180000e0342500500858c01cdd00340650d000960dc1fd6b00200004801ae0a814d80b, 0x9941540793818ca4a7a0544fb3ec0780000a00c0484a0020100f0174b930428b0c516a804d2a1617852b8e6458b5815102c18213ca38ed673584762473b68d0d180f03f5d17e0a61f6b682ad8c0230083d8209e95793e80f, 0x2e0100280900e07b0a051618a2d5009a542c2eb8e6458a3055102c4b813eb04c128e3b59c80f0181cd3122e00e0002500100a00c0480403c05d2e051618a2d5009a542c2f0a571cc8b16b02a2058304279471dace660b49, 0x13abd95729c0184f81b2c65e58840a22d634c785b8b3c548fa239d1a906be2282d01f329fcb490047d801000644434078006443e806000094004048030a2a855102c0aa02d2e04f00f586b029f3b24c11a00700000c25001, 0x202401007197688280060180000200201200c250015b0a5f04a9b058a7c9837037202d2e561ac0344038000060140f01701a0240200100eb6167a97c12a6c130e953e0f942b4e260279866075e3820978325348754804c, 0x4b9305a4ccaac15844000cae16270a335058dc007e2b102508a38c801800025001ac1584a50ec28e03c000090021280400d03c010038034b9584404c1ac03a54f9d92608d016595542aa56880c0700a81704101800001804, 0x986030000010060242500400401403a5cac3580065975441c7310290495c2c4e1466a1107c0a5614b6ca50ec6e003d652da5acbf0a4a8801c63ab52e0691898118ea532cb82618c2c8f640500a00001c0180900800825001, 0xa0000500101953aa689500a00002001b44010000040100781c0040000100700b018034054e500a064115420080000200e01e014154e54f20fc02800014004a300f0000300480501600c6480e0000280580b0000280084a, 0x1800002d95010000060050100343f00500003c2500e0180051a00c000030040450180000580d01c014ec80e0000380593001e00005a9f01c0000280c00e0200080d01617405800014006b100d0000300186f01000002005, 0xc0400400e0080080b00a0180080000aa840280000802800d4e0020000400301202c6580300002c7480b0000140400c00e02d6880800001405aa9]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 2860 90 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
