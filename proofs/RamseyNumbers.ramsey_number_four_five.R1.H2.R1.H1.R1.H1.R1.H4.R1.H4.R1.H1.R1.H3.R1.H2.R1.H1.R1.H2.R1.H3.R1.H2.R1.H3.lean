import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (148, true), (162, true), (33, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0xb0630006e04b0005e04b0003e04b, 0x620630002a0630002906300023063, 0x57163000371630002f16300068063, 0x1806918b1005918b0006b36300057363, 0x1000f38b1406928b1401728b0c02728b, 0x1806538b1805338b1804738b1801738b, 0x494710002d47101402d48b1405348b, 0x496710005947100055471000514710, 0x518710004987100059671000516710, 0x51a7100049a7100059871000558710, 0x51c7100049c7100059a7100055a710, 0x51e7100049e7100059c7100055c710, 0x520710004a07100059e7100055e710, 0x568710005a4710005a071000560710, 0x51481000494810002d4810005aa710, 0x516810004968100059481000554810, 0x518810004988100041881000596810, 0x51a8100049a8100059881000558810, 0x59c8100055c8100051c8100049c810, 0x59e8100055e8100051e8100049e810, 0x5a08100056081000520810004a0810, 0x2d4910005aa81000568810005a4810, 0x496910005149100049491000314910, 0x518910004989100041891000516910, 0x3dc9100051a9100041a910003da910, 0x49e9100051c9100049c9100041c910, 0x5a491000520910004a09100051e910, 0x556a1000496a1000568910005e4910, 0x558a1000518a1000498a1000596a10, 0x5aaa1000568a10005a4a1000598a10, 0x55cb100051cb100049cb100051ab10, 0x5aab1000568b10005a4b100059cb10, 0x560c1000520c10004a0c100049ec10, 0x49ed10005aac1000568c10005a4c10, 0x5a4d1000560d10004a0d100051ed10, 0x51ee100049ee10005aad1000568d10, 0x560e1000520e10004a0e100059ee10, 0x5aae1000568e10005a4e10005a0e10, 0x5a5010005aaf1000568f10005a4f10, 0x45461800569310005ab01000569010, 0x51661800456618005d461800554618, 0x45a61800458618005d661800556618, 0x45c618005da6180051a618004da618, 0x56861800566618004606180045e618, 0x454818002d4818005ec618005aa618, 0x456818005948180055481800514818, 0x41a81800458818005d681800556818, 0x55a8180051a818004da8180045a818, 0x45e8180045c818005da8180059a818, 0x566818004608180059e8180051e818, 0x4d491800314918002d4918005ec818, 0x516918004d6918005d491800514918, 0x5d891800518918004d8918005d6918, 0x4dc918005da9180051a918004da918, 0x51e918004de918005dc9180051c918, 0x526918005e4918004e0918005de918, 0x556a1800516a1800456a18005e6918, 0x566a1800518a1800458a18005d6a18, 0x45ab18005eca18005aaa1800568a18, 0x4dcb180045cb18005dab180051ab18, 0x568b1800566b180059cb180055cb18, 0x51ec180045ec18005ecb18005aab18, 0x5aac1800568c1800566c1800460c18, 0x51ed18004ded180045ed18005ecc18, 0x460d18005ded180059ed180055ed18, 0x568d1800560d1800520d18004e0d18, 0x5dee180051ee180045ee18005aad18, 0x568e1800566e18004e0e1800460e18, 0x5aaf1800568f18005ece18005aae18, 0x5ab0180056901800567018005ecf18, 0x49452000454520002d4520005ed018, 0x456520005d452000594520004d4520, 0x45a52000458520004d652000496520, 0x59a5200055a520004da5200049a520, 0x4605200045e5200045c520005da520, 0x4547200056852000566520005a4520, 0x594720005547200051472000494720, 0x45a720004587200049672000456720, 0x55a7200051a720004da7200049a720, 0x49e7200045e7200045c7200059a720, 0x566720004607200059e7200051e720, 0x49492000314920002d4920005ec720, 0x496920005d492000514920004d4920, 0x4d892000498920005d6920004d6920, 0x51a920004da9200049a920005d8920, 0x5dc9200051c920004dc9200049c920, 0x5de9200051e920004de9200049e920, 0x526920005e4920004e0920004a0920, 0x516a2000496a2000456a20005e6920, 0x5a4a2000498a2000458a2000596a20, 0x45ab20005eca20005aaa2000566a20, 0x5dab200059ab200051ab200049ab20, 0x5aab20005a4b200059cb200045cb20, 0x5a4c20004e0c2000460c200045ec20, 0x49ed200045ed20005ecc2000566c20, 0x59ed200055ed200051ed20004ded20, 0x4e0d20004a0d2000460d20005ded20, 0x568d20005a4d20005a0d2000520d20, 0x460e200045ee20005ecd20005aad20, 0x5aae2000566e20005a4e20004a0e20, 0x5aaf2000566f20005a4f20005ece20, 0x2d462800567020005a5020005ecf20, 0x496628004566280059462800454628, 0x4da6280049a6280045a62800458628, 0x4606280045e6280045c6280059a628, 0x526628005e4628005a4628004a0628, 0x5ec628005aa628005e662800566628, 0x456828005948280049482800454828, 0x59682800556828004d682800496828, 0x4da8280049a8280045a82800458828, 0x49e8280045e8280045c8280059a828, 0x526828005e4828004608280051e828, 0x496a2800456a28005ec82800566828, 0x5d6a2800596a2800556a2800516a28, 0x598a2800518a2800498a2800458a28, 0x5e6a2800566a28005e4a28005a4a28, 0x45ab28005eca28005aaa2800568a28, 0x45cb280059ab280051ab28004dab28, 0x526b28005e4b28005a4b280049cb28, 0x5aab2800568b28005e6b2800566b28, 0x460c280059ec280055ec280045ec28, 0x566c2800526c28005e4c28005a4c28, 0x49ed280045ed28005aac28005e6c28, 0x4a0d2800460d280059ed28004ded28, 0x5e4d28005a4d28005a0d28004e0d28, 0x5aad2800568d28005e6d2800526d28, 0x460e280059ee28004dee280045ee28, 0x566e2800526e28005e4e28005a4e28, 0x5a4f28005aae2800568e28005e6e28, 0x568f28005e6f2800526f28005e4f28, 0x5e5028005a5028005ecf28005aaf28, 0x5ab028005e70280056702800527028, 0x5147300045473000569328005ed228, 0x516730004567300059473000554730, 0x45a730004587300059673000556730, 0x59a7300055a7300051a7300049a730, 0x59e7300055e7300045e7300045c730, 0x56673000526730005e473000460730, 0x5d6a3000516a3000456a30005ec730, 0x566a30005e4a30005a4a3000458a30, 0x5eca30005aaa3000568a30005e6a30, 0x5a4b300045cb30005dab300045ab30, 0x568b3000566b3000526b30005e4b30, 0x460c300055ec300045ec30005aab30, 0x566c3000526c30005e4c30005a4c30, 0x49ed300045ed3000568c30005e6c30, 0x460d30005ded300055ed300051ed30, 0x526d30005e4d30005a4d3000560d30, 0x45ee30005aad3000568d30005e6d30, 0x5e4e30005a4e3000460e300055ee30, 0x5ece3000568e30005e6e3000526e30, 0x568f3000526f30005e4f30005a4f30, 0x5e5030005a5030005ecf30005aaf30, 0x569030005e70300056703000527030, 0x456a3800569330005ed230005ab030, 0x596a3800556a3800516a3800496a38, 0x518a3800498a3800458a38005d6a38, 0x566a38005e4a3800598a3800558a38, 0x51ab38004dab380049ab380045ab38, 0x4dcb380049cb380045cb38005dab38, 0x566b3800526b38005e4b380055cb38, 0x526c38005e4c3800460c380045ec38, 0x49ed380045ed38005e6c3800566c38, 0x59ed380055ed380051ed38004ded38, 0x4e0d38004a0d3800460d38005ded38, 0x5e4d38005a0d3800560d3800520d38, 0x45ee38005e6d3800566d3800526d38, 0x526e38005e4e3800460e380059ee38, 0x526f38005e4f38005e6e3800566e38, 0x56703800527038005e503800566f38, 0x516a4000496a4000456a40005e7038, 0x458a40005d6a4000596a4000556a40, 0x5e6a40005e4a4000558a4000498a40, 0x51ab400049ab400045ab40005eca40, 0x5e4b400049cb400045cb400059ab40, 0x59ec400045ec40005ecb4000526b40, 0x45ed40005e6c4000526c4000460c40, 0x59ed400055ed400051ed400049ed40, 0x4e0d40004a0d4000460d40005ded40, 0x526d40005e4d40005a0d4000520d40, 0x460e400059ee400045ee40005e6d40, 0x5ece40005e6e4000526e40005e4e40, 0x5ecf40005e6f4000526f40005e4f40, 0x516a4800496a4800527040005e5040, 0x518a48004d8a4800498a48005d6a48, 0x4dab48005e6a48005e4a48005d8a48, 0x526b48005e4b48004dcb480049cb48, 0x4a0c480051ec480049ec48005e6b48, 0x5e6c4800526c48005e4c48004e0c48, 0x4a0d48005ded480051ed480049ed48, 0x526d48005e4d4800520d48004e0d48, 0x51ee48004dee480049ee48005e6d48, 0x5e4e48004e0e48004a0e48005dee48, 0x526f48005e4f48005e6e4800526e48, 0x5e704800527048005e5048005e6f48, 0x5e4b50005a4b5000569348005ed248, 0x5aab5000568b50005e6b5000566b50, 0x566c50005e4c50005a4c50005ecb50, 0x5ecc50005aac5000568c50005e6c50, 0x5e4d58005a4d5800569350005ed250, 0x568d58005e6d5800566d5800526d58, 0x526e58005e4e58005a4e58005aad58, 0x5aae5800568e58005e6e5800566e58, 0x5a4f6000569358005ed258005ece58, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x569360005ed260005ed060005ab060, 0x566f6800526f68005e4f68005a4f68, 0x5ecf68005aaf6800568f68005e6f68, 0x56706800527068005e5068005a5068, 0x5ed068005ab06800569068005e7068, 0x5e4f70005a4f7000569368005ed268, 0x568f70005e6f7000566f7000526f70, 0x5e5070005a5070005ecf70005aaf70, 0x569070005e70700056707000527070, 0x569370005ed270005ed070005ab070, 0x569380005ed28000569378005ed278, 0xb946201099462010b90620109906201, 0xa4a220109ca22010b98820109988201, 0xa4883010bd222010b5222010b4e2201, 0xa48a3010a1ca301091ca3010b508301, 0xa48e30109c8e3010b50a3010ac8a301, 0x920c4010b50e3010b4ce3010ac8e301, 0xbd4c4010b50c4010ac8c4010a20c401, 0xb4d04010ac904010a49040109c90401, 0xaa4e5010bd504010bd104010b510401, 0xb2506010aa506010bd0e5010b24e501, 0xaa507010bd106010a49060109c90601, 0x9ca29010bd107010a4907010b250701, 0xb5229010b4e29010aca29010a4a2901, 0x728831106a883110bd629010bd22901, 0x7ac8311062c83110828831107a88311, 0x73483110730831106b08311082c8311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0x83ca3110734a3110730a31106b0a311, 0x9b943110bb5431109b5431107354311, 0x9c1431109bd4311083d43110bb94311, 0x9c1631109bd631109b163110bc14311, 0xbb5831109b58311073583110bc16311, 0x6a8c4110bb9a31109b9a31109b98311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0x9b5441107354411083cc4110734c411, 0x83d44110bb9441109b944110bb54411, 0xbc1441109c144110bbd441109bd4411, 0xbc1641109c164110bbd641109bd6411, 0xbb984110bb5841109b5841107358411, 0x9b54511073545110bc1e4110bb9a411, 0x9bd4511083d45110bb945110bb54511, 0xbb165110bc1451109c145110bbd4511, 0xbc165110bbd651109bd6511083d6511, 0x9b985110bb5851109b5851107358511, 0xbc1e5110bb9a51109b9a5110bb98511, 0x9b946110bb5461109b5461107354611, 0xbbd461109bd4611083d46110bb94611, 0x83d661109b166110bc1461109c14611, 0x73586110bc1661109c1661109bd6611, 0xbb9861109b986110bb5861109b58611, 0x73544190bc1e6110bb9a61109b9a611, 0xa394419093944190ab5441909354419, 0xa3d4419093d4419083d44190ab94419, 0xb4144190ac144190a41441909414419, 0x83d64190ab164190a31641909316419, 0xa4964190b4164190a4164190abd6419, 0xa398419093984190b35841907358419, 0xac1e4190941e4190b39a4190ab98419, 0x828e51907a8e5190728e51906a8e519, 0x6b0e519082ce51907ace519062ce519, 0x7354519083ce5190734e5190730e519, 0xb3945190ab945190939451909354519, 0xa41451909414519093d4519083d4519, 0x83d65190b316519093165190b414519, 0x9358519073585190ac16519093d6519, 0xb3985190ab985190a39851909398519, 0xb5205190b41e5190941e5190b39a519, 0xbb547190b35471909b5471907354719, 0xb3947190a39471909b9471909394719, 0x941471909bd4719093d4719083d4719, 0x93167190bc147190b41471909c14719, 0x83d67190b3167190a31671909b16719, 0xbc1671909c1671909bd6719093d6719, 0xb35871909b587190935871907358719, 0xa39871909b98719093987190bb58719, 0x941e71909b9a7190bb987190b398719, 0x6a906210bc1e7190b41e7190a41e719, 0x62d06210829062107a9062107290621, 0x731062106b10621082d062107ad0621, 0x73546210a410621083d062107350621, 0x83d46210a3946210b3546210ab54621, 0xab166210b4146210a4146210a3d4621, 0x73586210abd6621083d66210b316621, 0xac9c6210a39a6210b3986210a398621, 0xbb5482109b54821073548210a41e621, 0x83d48210ab948210a39482109394821, 0xa41482109c148210bbd482109bd4821, 0xabd682109bd6821083d68210bc14821, 0x73588210bc168210ac1682109c16821, 0xa398821093988210bb588210ab58821, 0xbb9a8210ab9a8210bb988210ab98821, 0x6a927290bc1e8210b41e8210ac1e821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0x9b5472907354729083d272907352729, 0xbbd4729083d47290bb947290a394729, 0x83d67290bc147290a41472909c14729, 0xa3987290bb58729073587290bc16729, 0xa41e7290bb9a7290a39a7290bb98729, 0xab54929073549290bd207290bc1e729, 0x83d49290b3949290ab949290b354929, 0xb3169290ab169290b4149290ac14929, 0xb4169290ac169290abd6929083d6929, 0xab989290b3589290ab5892907358929, 0xac1e9290b39a9290ab9a9290b398929, 0x7a928310729283106a928310b41e929, 0x6b12831082d283107ad283108292831, 0x7354831083d28310735283107312831, 0x9b94831093948310bb5483109b54831, 0x941483109bd4831083d48310bb94831, 0xbb168310931683109c948310bc14831, 0xbc1683109c1683109bd6831083d6831, 0xbb5883109b588310735883109c96831, 0x941e8310bb9a83109b9a83109398831, 0xb3549310ab54931073549310bc1e831, 0xac14931083d49310b3949310ab94931, 0x83d69310b3169310ab169310b414931, 0xab58931073589310b4169310abd6931, 0xab9a9310b3989310ab989310b358931, 0x6a928390b41e9310ac1e9310b39a931, 0x62d28390829283907a9283907292839, 0x731283906b12839082d283907ad2839, 0x9b5483907354839083d283907352839, 0xbb948390a39483909b948390bb54839, 0x9c148390bbd483909bd4839083d4839, 0xa31683909b168390bc148390a414839, 0x9c1683909bd6839083d68390bb16839, 0x9b58839073588390bc168390a416839, 0xbb988390a39883909b988390bb58839, 0xbd208390bc1e8390a41e83909b9a839, 0xb3949390ab949390b35493907354939, 0xb4149390ac149390abd4939083d4939, 0xabd6939083d69390b3169390ab16939, 0xb3589390ab58939073589390b416939, 0xb39a9390ab9a9390b3989390ab98939, 0xab54941073549410b41e9390ac1e939, 0x83d49410b3949410ab949410b354941, 0xb3169410ab169410ac149410b3d4941, 0xb4169410ac169410abd6941083d6941, 0xab989410b3589410ab5894107358941, 0xac1e9410b39a9410ab9a9410b398941, 0x521820004a182000421820b41e941, 0x4b9820006a182000621820005a182, 0x541820004c1820006b98200063982, 0x6d98200065182000649820005c182, 0x64a020005c202000542020004c202, 0x432820006da020006d20200065202, 0x632820005b282000532820004b282, 0x542820004c2820004ba820006b282, 0x6da820006528200064a820005c282, 0x64b020005c302000543020004c302, 0x4c3820006db020006d30200065302, 0x4c10a0006db8200064b8200054382, 0x6510a0006490a0005c10a0005410a, 0x4b28a0004328a0006d90a0006d10a, 0x6b28a0006328a0005b28a0005328a, 0x6ba8a00063a8a0005ba8a0004ba8a, 0x64a8a0005c28a0005428a0004c28a, 0x4c30a0006da8a0006d28a0006528a, 0x6530a00064b0a0005c30a0005430a, 0x5438a0004c38a0006db0a0006d30a, 0x6d38a0006538a00064b8a0005c38a, 0x521920004a192000421920006db8a, 0x4c1920006a192000621920005a192, 0x65192000649920005c19200054192, 0x542120004c2120006d9920006d192, 0x6da120006d212000652120005c212, 0x6521a0005c21a0005421a0004c21a, 0x5439a0004c39a0006da1a0006d21a, 0x6d39a0006539a00064b9a0005c39a, 0x5432a0004c32a0006bb2a0006db9a, 0x6db2a0006d32a0006532a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x5c3b20006dbaa0006d3aa000653aa, 0x40006dbb20006d3b200064bb2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe9400000e8c00000e6c00000e5c, 0xf3400000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f4c, 0xfdc00000fd400000fcc00000fac, 0x101400000ffc00000ff400000fec, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x1134000011240000110c00001084, 0x115c00001154000011440000113c, 0x124c000012340000121c00001164, 0x13440000132c0000127400001264, 0x1374000013640000135c00001354, 0x13b4000013a4000013940000138c, 0x13dc000013d4000013c4000013bc, 0x13fc000013f4000013ec000013e4, 0x157c00001574000015640000154c, 0x15d4000015c4000015ac00001594, 0x15fc000015f4000015e4000015dc, 0x16740000165c0000161c0000160c, 0x16d4000016bc000016a40000168c, 0x172c0000171c00001704000016ec, 0x177c000017740000176c00001764, 0x1874000017940000178c00001784, 0x18940000188c000018840000187c, 0x18b4000018ac000018a40000189c, 0x18dc000018d4000018cc000018c4, 0x198c0000198400001904000018fc, 0x19ac000019a40000199c00001994, 0x19d4000019cc000019bc000019b4, 0xee0000015d000019e4000019dc, 0x4a5000003fe0000023d0000031d, 0x10d00000515]
private def sub_c_0_0 : List Nat := [0x73c001cd39d000e65b7837734001cc6906e2e6400373d2c27dcc0006e5a41b9b730001b1b836f0dadc800690d26dbdb839d73c1b9873727361b036000d27a59ceb9e0dc1b800693730e65cd30e6e0003486966dedc04fb6f, 0xbe37c1a96070017e6fd3456cd7fefd800bfb7f9b2dfa0017e6fd5fb6cd7e400604d224e09c000c0da450e21c001a4b02e07c0c00347e04c0b81b02800d1f81302e05001a3f02604000e774be98000e79c6e970001b1b830d, 0xb6975d93b54b79730005f9bf7656fe5b969ad9591db8b68002cadb4cdb9baca800b2b6d336b11ce16d0005ccb9773597dcb001a5321e44c740031c5e5bca0031d63cc7b796f2800d33a6b4c800d2b8df4d000d2b8db4c800, 0x686d9affdba6cad52ddd83bd2c9b1e32b64b7ab21800aff81f22e3aba172f4cde5bf37eafe5b96cad4d90dffb78c9ec1de9c78d61a3deac86002c85d66398f0005cbba173d975d00017971ce3bb9a002fce99c8b7971d5cb, 0xc8ad534ddd3c75a7199334ba1792f1b2b65600336b18d38002bfdd3cdb9b98c670ce59cf4d800bd77b2f6b52d34002fcdfac7b7eda1e07d33732e6e4363d9d2c46440019b58f31e0015fefcdfac0fa6722de5c7572ee8643, 0xb738eb22e9abdcd0750000bf37e9b2dfcc895ff4ee9fc880018f674ceda6ee9e9c664cd2eedde6499df4f679d3e002d6e7ad3c002fcdfa6577fdb366dd36c46dce3ac8ba6af7351d3a0018f674bf37e9b2b42bf9a6abf345, 0xdbdcc899132002bfdf9bf421598dff6cd656fe34db7166591b17b736371d353c8b75b4d351d44001b7b9910a2140006cd42bf57e80073da4dcdea1001a59b989a1340033a5a9b52002fcdfac897fdb35fcd375ff36b11, 0x8a114006966e615b54000d2ce642bea7001a95ca6a6001a875230ed4a001cf693739a900069604a09400691d28a1943000d23a5139272001a583a074001a59cc88710e000363705ccb980006cd42bd17a000c0f7bda8ea3, 0x1bf8786f800d27a430e8df0001b1b786d0da00302e0d0da1b4003700da57c6fb6a0da00304691c0b83302800c11a4702e0bc0a00302e91c1582000692c0d81704e05001a4b03605c118140039eaef5dc0039e72baa400696, 0x2c2da470b6c2bf83b07b8570184508e1271b84c1cb946fa321c28006dedc06fe251be0006fe90d278906f8001bfa3f046231be0006fe91c098886f8001bf81b496211be0006fe06d258806f8001bfa470261f1be0030468f, 0xd8e6350ea46dee6752b73d2c4bdb50e16d25831303707389dca3860ac158003700d8e63526a16dee79cce96d4a1b4af9616dada47037470add9bc03772a15dc7b8715e4bdbc92f001815b8398d421b1b939e733a5b5286d, 0x1c03800006d6f8aa800224a726b54ecb8a849f112000c10aa94e800d4da9f54e0953a89147563970c03051ad9e089000692c106b4d6800d25818cce0a001a9180300001a96b1d63000e79c86090001b5bb3850001b46fb72, 0x6cd656fe59a69a9cadc599be4c8d435b9c759174d6a3682c81a934bc796b2d6b536b2bd2c6de1bc16073a2e610e0959db13d4d71b53ea808baa6bbb9a0acb2d62b8559e6dd122aaaa0381453006f600036b7b60000350ea4, 0xd421b070e1e000dc9b561d000e65b7855c1a001cf560ac0001cd60b554380898e977783000398776eec0039aaa0df7058000dadf5be800d2ce641cd50001786f031a6f8002bfdf96f6d95a2dfc6f60035157f5fb7e6fd5ff, 0x3860034969439272400604d2446c8d800d1fa50730e6001a3f030a0c46003478e21c400347e081682d0001f63eae3b110006de09c13800d4fa9b068dfc40c031394470f884003986d38800006d1bf8986f800730daf0f800, 0xd5a003496953f9ab000604d25a549512a001a4b04695375aac00692c0da54d16aa0003885a6231ccd948d9c938711908a049ab890966258ff89800692c106fb12800c09a489612c001a4b031a4c4800036c4688c003491c3, 0x18c00036b79d620030692fc3b879dd900216ed426067755828d69c99df397556b0000e642604c0002d3136af7cf35c33e26000dcf520670ce003556ab255ab0fdeae98fabc006ad2611f757000c09a449813000181b48a13, 0x17e6fddfc6cb655a6db86476e71d645d34c82d65ff6b2d4ef0b3bd46d4ac0b1ab5ac4ee337c6837c84cd9a5fb7eb06697d535830692fc3b87b0fe2104ea6149a8cc45899ddeb06eedfd090c922831b58d4f42281312cd5, 0x10e1d1bddad18c0e1c66a6d4e11754d7773415962b8536f1925f9c93d0789f637b000e61f63ec0000e3536a7d5382dcd5ac532a393e3001903eaa1c641711900068fc102e05c0000db19232000d4ae31c6000d2cdcc1c038, 0xd440017331d6a383559acfad2acc0039ead35a400385d2faa508e218c987b130006e4db232000aff7e6fd6435fba8afdd95bf9669a68996cb6e2ccdff6476e71d645d35a8da0b206a58f2d63536b2bd2c6de1b039d17331a, 0xd4713056c1b826a86a6d50e158eae6567ac359161d6b8830861e34d190fa1ce9b2acc0039e9b3364006b3d69ad40006dc1fad00006dc0b83b59800d421b0b0961000dc03615fd640030eb8ac3da8b106b0001a8752160, 0xd2b9235c000c5402404800d48dcc300600017e5a15ff6a389aa86a6d5015b06b85bf4d4eeb087baad62f1b04d6d1930f620d44585c52cf5ab5ef5b80073d5eebd800608d45089f43fd3af5b00073d3ae758000d8dc182304, 0x6a6d66c6de1b039d18eae663421d9db7cb5ac4ee3224c18319f6272448001cf5527d800043dfc6b37e44ce3ac8a01804dfa070e33536a708baa6bb856596b14db9e297ea1939224448000e49e83c4fb0f1000d2b92f5c800, 0xd76001b936ed74001cc36d6da0031355070b5ff1d645c0fa8d7eb516a4892eb087aa557d12000d4b57eaf80073209aa9000c7591404e47d7192b5ce4caff81efcb42bf7655a6db86476b2ccdfc1337ff51b526a2bf4035fa, 0xc3d87d80212532a6dc7224001a4b0401702e00313056c1b826a86a6d5182dc2eb0d645875ab6dc41aef080af4d4e4d0f243a41af0006a5a4148000610c2384b5d8e0c3caaa3239a423a5f5d800c405875d26ac1383710e13, 0xc0ed0afdd9569b666fe3515fa89159d8d6a7642eb075448001cc8750ea00313550d4ce302b3856f75ff1edf9bf57374ce0700fa8d7edfb684d45a9595bf97fda6db8b32c8d902b3b1ad4f5bdd60c0cd442a24b59af00bc64, 0xdc9f330e000e7ab230d001a8578af1001a84a8150001a96bb09f000dcc3706e001a41b8693d2c1b986b9c736c384fb7171ee501ca286fc1b8003046a29a927a58a4badc0039ea4b4940039908c118005f9afedeee669a, 0x56adf83714470ee456889f2a0bc6569393065f186b0e442dc415b9b138e71f36ad5c34a2568000d8b857080073d575f3000731001ce0006dee644e09c001a474aa7e736001b782b05600348e9553cdc400606d23a5510a21, 0x6855fecab4db322657eeb795ae01c5d5d02559314b7ed623ac8a3bb95a001cc3696d64bab2000c09a4409012001acb0ee1ec1b8846fe28aba002bfafd735aa70692fd75add8234269b6e2ccd9062b8770f620d4fa99a88c9, 0x1d72b400373090120002123cf39b5e800d4b39a73000735aa70692fc3b87b538127163256886e7235d80039ad53835c055dc524bf0ee1ec41a9f53012ac8dfb588eb228eec090006a7641cd6a9c1a4bf0ee1ec41aeb53ea6, 0xd2f5fdbddcc01201f1d647d7192b5ce07d357e5a15fbb2ad36dc320647666fe099bffa8da93515fa01afd353b217584287510e11ad664ebab941ac652ca92b6f186013f5d913622d7ae39bb9c23a6e2f581440902fdbf3aa, 0xd7e002fc88110b7f1ddb650e57fec6b53b217583c35168f6275f800d2ce643c078000dbc39072000dbc40881000b998eb514d493d17d14d7c001cf514a280034b3730ee1dc00224735aa70692fc3b87b0fe20d4fa981c6ba, 0xd46d4b03dfbbf97e5a15ffb2ad36cccadb1ac76c8359b02b9b3a224735aa70692fc3b87b0fe20d4fa981c6bad2ed457e8064226b0e11aa717ac2b2144d62df88a6bfc463a68a37749e701c8ec00015fefcdfad7ed15b35ff, 0xd840011239ad5383497e1dc3d87ebfb7bb9981f4d6a7d4da8da95fbbf97e5a15ffb2ad36cccadb1ac76c8359baa09443afd6a35814c038ce8b9ac087718db01c7212d75af9c055dc53ac6fd1131d3aff60800afedeee669a, 0x735aa70692fd752b6c6ebe70157714ea7d4da8da95fcbfec76c8359baa09443e74b021dd7361dc3d87c1c35100c31ab0298d80e39096b1d83b09bf8c9229ac35f9c0c46e468a251d7e00354e0dd4e4bf536bac3a0e05937f, 0xc462d360ceed86000360ced82003496080300600060d7015771487725f8770f61fd4fa981c6ba5fa2c864b8bd615935891477788c74d146ee944e0391d80001b7b700be17c0057f6f77334d6075fb7e5a15fbb2ad36cca24, 0xb20d66c0dd50ee21c12ebe70157714ebf0bedf36037f6fc1b8a239171606168ec477642ddc04c0cf5e80c000d4b5eabd000730ee1dc000735aa753ea6070dff0692fc3b87b0feba6a239874ec3d622ad0947071ca6362000, 0x42470358b9295aad00068fc0c03e568000d9a8573ae7001a95c7b7b00168b41a240017e6fd57f6f77334d60700da8d7edfb684d45a9595bf97fda6899b32891cd697d538375392fd4daeb0e838c3d8830fcadb1b9d18eae6, 0x8666f69ca9d56b50ac139b3f70c8de800d1fa548690d001a3f040c7d880008dda2d7e003051ad8f9688002e75fbaa74be0d25fa9f5361dc3d881bf144716709c3d5dcda9e0370386ff87f5d37bc4ce4714ad15694a14c38e, 0x6ffa89bdda92272b5c0b83325b1461048d8c4e763ec832c271876c50019b58f078b4bb200039f75446f6380063d6a736bec9701e08dba1d8c003549bd7d94a15aec50018eb22e9ac4daa74bdf9bf4a309ca938bbaff6210d, 0x37a0003c077b4b84800056d2e4b759b80d6984b08e11001aa74be0d25fa9f5361dc3d881bf1447167081c626d757e6fd366bf8d96cab4db336d31d645d34ad11338ed4787f1124f4d4c79a5a246a2b9ef92fd134e1f36a78, 0x2f9b1c453fc805890de8006e4ff1fe0006de22845000bf3a5d026a9c1a4bf53ea6c3b87b1037e288e2ce103871cc791263ac8ba69a8b65be5665c3e6d4f0dff135a9bf409d4613952735712a0bc2569763ab51844029e9bd, 0x6cb6544d6a9d2f83497ea7d4d8770f6206fc511c59c270f9b53c6a2c3e0e35d37bc4d84d8f5a95fb6d1a6e3ab337cb22ae7d35a8da8b4b448ad11326a49f889c7212d8bac502611706980debec9701e15a91bc154a1e50c2, 0xcdadf8a238b3846f711ab444c9a927e2271d4518aec6baac6043daf37a0030ee1ec3fae9a8b586b3b16eb6b763821443de3b581835eec60019d2c76c50019b6fcdfa6cc6f74db11b738eb22e9abdcd44de800bf37e9b35fc, 0xd96001b7b700cc198005679afaaf65000a2948516ec900181b4a22d45a001cf521a4200354e0d25f8770f61fc41a9f53038d7589b4b818d3b6d31d645d35a8da932bbf37eaffb66b2ad36dc3206a366573b235fb7f18f5a9, 0x95ae85c1992d9800354e0d25f8770f61fd4fa981c6bac4da5d903515cec8d7eb1eb539b58c0870e8096d65d6b5e17d8ad6004ea6146293c45b25278ab4a2e01c89395a070363b8e168743656afd96f9f57800ce819833d8e, 0xcda1e18f6c5c3d883538c97165a6b261fd4c0e35d2fd6efb31136b7d9b889c75e3d6274030114759398f1ece000ddc706202c3ae9351a7c12e3b10a26d9a0030692fc3b87b538c97175935d0b2c41a89bdb80abb8a758914, 0xb70c81a8b23be56657edfc1359b74bea9c4d8375392f6f7aeb0ee1ec4187f511bd164325c5eb0ac85a757dd56b0d66c10781d7b38fa9c0d8ce45c026babae0f14992d62e848a1bd000d45a95d56b360aeb31cc1a4bf0e8eb, 0x282002fcdfa75846f051ad7433b8adac59e1b18006a42b656c0026a4c627209eaf000dca09c130018134881302600036b746e8003105642c2e130e8b27080000c31ebf37e995dff6cd6574edb4c759174d6a3696891a934d, 0xcda2c48a3841c1878740c8555876326b22c26ff5ab746dae23080134d4975c9a50d5f84ad2ec62d66f1d0941826146a7d11d9c50400606d22897670006de14428800826ee8a1413001a3f030ae28400348e0427e504a15fd, 0x2c3697103151c1721bd2083799c8ef885b5fa7339bf20019b737670b5d6b18c1df000848ef87f3786f0003987e46f0006966e61fc3f8000ad83704d50d4daa1c639a70b82d8f5f9bf57fdb3595696892ccae7be57f04d5a9, 0xd5187b106a2712e05c666dc3e73f04b9a70ab9d8f5a9bf37eb095a5468925d63a13d84d25c1ec0002d361d284924c1e52490018830fea2424dd1bab7a25b04c0031e449666dc5f9bf57fdb35fc1359b73726a34c9775d6af, 0x6577fc4d366b2b7f34eafdb68d371d5b8b3391591e9ad46c81a5a2437ae6aa8056c16e15c66a6c1baa3049417e58435aeb2d7587758229c3c05d67e20c3ec0209ea242444dc4b8e324a64f609c32cc38de8000ad836a86a6, 0x656001cc3bf37a0034b399100200005f9bf40618f67437acadb35ffd3f8f5a1e07b11a66e681800006336df9bf8caf4db11b738eb22e9abdcd059580037a0618f674c7b81f4ce45b9b8eac45d0b72c8595800030c7afcdfa, 0xbaacd744e8865782753b7b80f45116a30454fca03800c0c8a9150006469451b3bf7e48fe0380073101df9000731025df8004d4caf0ec64d646b35ae97c20e69c2b2b0009a9b309ac3c2c95a39aaa182dc2b8c82644c7a1bd, 0x42279a73e9d001a6b03b515f67d204ce7000e7a73c090001b1b82fb5f6001b806c5e4bc800644d417e6fd5ff6cd6571edcdd3381da6d995cf6e190323d46d497e807bf8d058f674d0b6a73689a0316b1985d6b5ed658a880, 0x723574e06296efac48a4ad742e0cc932b000b9f03b20647a8da92fd63d9d342da96cc2698cdac67ebcaeb5af6b2c54405d566ba274469dd74caf04ec9d4e9451b37b77efc91f880000bc99f96125f88306e1ed53191cd385, 0xd2a2b34f800c0da5120240001a4b0369433a6740068fc0da50538a700181b48e9443686c0060d0ada9f0ee1ec419b43c24f56832475b2b7165a595800c1a4bf0ee1ed4e325c5d64d61ae859620d4587f530386f693d28b80, 0x5fa026fe341b520610d8a733a8b5206c6a4bb2d822fe604ff6f1d1704ebcd304bf702498fb048d92fe7678006e4fe5fc800d564aa42ec9001a87522f35e6001b8302604001b82fe5fc000cea1b443a7f55439d8c00347e06, 0xbf9a81a95d56b3759ac6c5b2ad2d125a90309812ab81a4bb2d822fe605032f18485e627d60ac05615b12a800c11a51582b00018234a2c158200304ea76f7887106a2c3fb16fcdfac897fdb3595d418f6e6e99d46d2d12607, 0x5fa01c04b41b522680c25577e8a851a37a4bb2d7f302818f428b88a2e35b0a13a57a0003026953195b000604d2a5c4b8800792599e83d00018134a1662cc0030369546e8dc0068fc0c28c51800c13a9dbddf9bf5912ffb66, 0xbf37eb225ff6cd7f35063db9ba6751b52d39755acb58b221e2cae0769b66573afd012d044d6cf4aaf411886e4d6325c1b8b2d2651e52310017e6fd644bffa831edcdd33a8da95d56b1b15b35fc6b381ecab4db70c8da5a24, 0x4621fc06af34aaf415a37e44c511c738b384200006a7d4c0e1bbe0d0ada5f0ee1ec4387f1066d0f0d497e8c91d6e2eb2169d9889b66e2271dac6731d022878dd63d0000bcda91f5d7a95400609d4edef0ee1ec41a8b36b1e, 0xd4d84209a12d51ad489eb071205d6799271ca64f609c32cc3840000c3b87b0fe20bf37eb225ff6cd7f1a0ea0c7b7374cea36a501f4e5d56b37598f358b22062cae0769b6e2cc880696bf44d609c1ba9f10856d4da5c1c32b, 0x71984108a5dd5edead2a0862a6f2e40800002035912fd6b83704ea94d4e6b083851000018f5f9bf5912ffb66b2ba831edcdd33a8da5a24c0ed36ccafdbf826b0ee1ec4187f510804d42c95a39aaa015b05a2970b8858038c, 0x70b88753610d51ad5c499232cc38de000d644bf5ae0dc13aa5cd385c2097757941001a831edcdd3381f225f9bf57fdb359569b6e191b1ed46d2d125995fb7f04d080d75ac8b092fd6b883068e0c3d82754c64735540a0b85, 0xd61590a26b12286f43d8410f2821871403251a9c1a3195a9ae84b773801e400606d2285d188003d95b0c23e1410003026942ec7b0003730f21e400399082104003730f61ec00141c3b87b106a2d74272cca6a164ad1cd550, 0x45b88d18140454fc8d107b0f2001cc40f34400110eadc142b0a0000d1fa570369215868a190ac001655a6b1e696892dc59962b694de609d4fa981c37bc1a158a0e1dc3d887106a2c3fae84e320646e015a55d1923db14b8b, 0xc8b8eae85b96421e40031ece9a16d4e6dd418f6fcdfac897fdb35fcb2a2680c341b9ba6404e0700fa8d7eb4d6a4d2edc599448c8d902e710077d985d66a6d6762dd5630cd6d7e8962ba22d2941d746f304ea76f61e527d14, 0xc0ed36cce9ad46d497edfc6821e6cd09ac78d4dacd8db037573a31d62eb995987766d77dcd2f4d538375392fd4daeb0e838d7d878636c0512df8630000f3a8322dccc7590eda080001a82fcdfac897fdb331ece81e74d588, 0x2263d0debe1000bf58eae6567641cd359d2faa6c0e0dd4e4bdbdea6d758741c6bec3db01c0620c3edfdbf06eaba511c8e297167090438e42470358b9295acac002b3734b998ea984eefb104000c89a82fcdfabfed9aca880, 0x71982dc2880d357e750607c897eaffb66b2ad36dc320bf8d05a9dd666002403e3ac8fae3256b9c9d9432965466d6bacc879b20c5591ea369626935610d6bacb0ee1e16588209ea27c2e26e419232c271873f20001fdb309a, 0x1a966c4070017e6fd644bffa804069ad46d49b35fc682d4eeb336baad6303d9569b6e191b206616b0632fd70b89aa8056c17a9b543f2d74585b6e20c3c2be321bfd6ce4ef1a50486bce903f20018982b60dc13543536a8, 0x9b000354e0d25f8770f61fd4fa981c6ba6f6d4aeab586416b991dac5fad984d2123ea956d6de36261ff5bc077006b4e4d5d81f8a758be16fe3248a6b037aae0240a51dcec4538bba062940068fc11a505d8bb001a96b440f, 0xc3b87b106a2d74dedb359569b6e2ccb15646d2da92fd134f8489cadb90eedc189c0781e0ca40f61c2fc241ec308659d338014e93de7d09000dcc1e03c000e6b54ea7d4c0e30692fd75a5f5dcd8d6b576818004238a5c7226, 0xd4c0e1bbe0d25f8770f620d45ae9bde976cd655a6db86416b991dac6a4bf5f0cadb5ae0579d096fc1b8a238b384e3913391584b404fd0900183497e1dc3d883516bad4edee56b816cd655a6d991922c875b8ba134240012f, 0xb6001b359569b6e1905ae6476b2ccb525fa269cd697d538375392f6f7a9b5d61d07187b1061fd4429681d09d63590d4b8b384ad5c7226530e4568c0fa501dd89ead8076b5302f370227d610a5000e6201c03000e6b54ea7, 0xd48b9172000735aa70692fc3b87b0fea7d4c0e35d697baccdad73661356b6f1eb7608049c58c9384dfdf0eb1424e394c29f61b5a00039ad5383497e1dc3d87f53ea6071ae97ed03d769575ade3abbadf14d09000dcf5205b, 0x7342974bea90b6b8706ea725edef536bac3a0e30f6c1c3eeee84d685c8955bb9131b83e358d64352e2ce138e44d5d9c889f36ab01613924c100d154f23602e2230f8001a4b041b036000349608d286d4da800d483706e000, 0xad000179e0d25f8770f6a75fa324373915a2b084fb2b0003184000900f8eb23eb8c95ae750607d35912fcdfabfed9acab4db70c8191d99d46d497edfc6821e6cd09a030caec6b53b2175998336b5993aeae506b194b2a3f2, 0xb1afc9cd6a9c1ae0353ea6071a804069ad4781d7ee44bf37eaffb66b2ad36dc3236417f1a0b53baccc2d633625f8770f61f4aaddf106a2d74deed7599b20c55a5a246a426a56be17037204e32b716511bf0b2706648cb30e, 0x62a8917e89a413590d4b8b7227095aad113eb05602c27249831e4fed9d8929ebfc4d81a84e3e6580001b7b700d41a8006914d89b0006ada7adc69bdccc7800356e23c155dae6000d1fa57046921866ea195760001e47c674, 0x25f8770f61fd4fa981c6a318ccd9a95d56b1425bdd90b32d2d7e8070136684d568d63590d4ac0716e4570ab5656b45c940f13e9803c2c18078f1600005e7aa70692fc3b87b0fea7d4c0e1bdb36baad634bb66b2ad36dc599, 0x36a48cf21e31d6e0ee409f8826504e0bf0903e5873a63080600068fd283e47c800d25a50f21e40018134969424648c006a010181f225f9bf57fdb359569b6e191e9a6417f1a08791f19d2c6b53baccc2d62f37e4e6b54e0d, 0xc3fa9f53038d75a804069ac0fa8c635f9bf5912ffb66bf8d4da0dd666d655a6db8646c81985ac6a5755ac5096f76bb4bd99b20c55a5a245fa0244d0185e6955bbac044c9ab1138e38474dc5eb0ac851358ce66fd2b489be1, 0xc3fa9f53038d74bf5b309a717ac2b2144d62df9f08b21d6451bb9bd3803bdc8a5135149510eaa3c65012b48e8315b0d40002364c21925600181b4aa563c600347e951de3bc000791f19d2c6bf2735aa70692fc3b87b106a2, 0xfa8da0afd69ad49a5db8b32c8d900c61f19d2c6b537e5642eb39a660cdb4bea9b596baeae0dd4ed6097ea6a13aeb0e838c3d87c0c5adbc7add821a8192709bfbe1d62849c729853ec340c0000ffaa70692fc3b87b106a2, 0xc3b87da0b65b2ad36dc3235fba5f54e26d4e324e1509d4cdf81c2a16fec35f0a98d62e39090f80018763212f100318001bfc1ae1754b9a1000000c5d0b72c85945d40f2002fcdfac897fdb3595bf9a803cd9a1000274d607, 0x425aeb5822902ee3960000b698eb22e9ad46d4afcdfa6cd7f1b2d9569b6e190341b32bf40c5d56c8d66f1582660c72f05adb5d78d820f873415b10acf5ab5ec7c000bf37e9b35fcb698eb22e9ad46d4aeab59030d9310161, 0xc42c01c66a659f8254cea84d42c9c0b89c2104f5a913324925613bb0ef8491209c32cc3924800169b06b4ac2001880b0e1dd74d984d078468eed24a4900092760a490018982b60dc13543536a8718e15556bb1c1ad70feb2, 0x696019a6dfc6ca26a81a043eab55ddc03201ab7054317e40003be1244827105bfc5aa0035681e806b080069603c078006202c38775d6a2bf37e9b3595b698eb22e9ad46d2efe34100cd95a6d995fa269cd5500ad82dc2ac0, 0x138c15fe57aad1ab0263f97e40016baa2a635a0006a4d42c1582800134d9b54ea7d4c1b9bda605840e1bfe1fb2aeee01900c148ca38418d8a3e4f890b869155b890b00188f054318300030fdf9bf4d9acadb4c759174d6a3, 0xd396d31d645d35a8da95f9bf4d9afe34166d759acd81493aa753b7b4c1880b0e1d193a981c37fd752b5bf2895fb5817a06ed2e70b06e266a787ecab4b00cd95a6df2134061f96b13d084904b8e44ce44858770e9849126c5, 0xae75cc00608d2ab516a000c11a555d2ba001a583807000039b61c701576680069cb698eb22e9ad46d4afcdfa6cd7f1a0b36bacd66c0a49d53a9f10161c3a324376a66f6019b2d9569b6657e89a4c0b09f90b4d834a1f9000, 0xc88e0f08eb141274a189f1886ff21a033d40001b783306600036c43886001351abc53ac722000d53a9f53581c405870edf9bf4d9afe63ac8ba69a089a0303b8803bb37a1e03b81e0e0fb362ae160b5e95d2d4ae790c006a5, 0x707847589e8424825c7226411abdfe4c2d7bb39b883335b51e802d418a00221bfc9840cf5e800d59894f8d3299cdc757800d53a9f06ea6c40df8a2387aba0e1bfb7bc4d84f4b961d75a8b0fd996cd6544d45763a1e1dd913, 0xd46d4afcdfa6cd7f1a0b36bacd66c0a49c405870eea9193a9f530386fedf94486e6f789b06e13d2e709a9d95677aeb5161f00cd95a6db86477caccafd13558178bf270366b21c701763e7506ad03cb09dda6144644c6e0c5, 0xb2ad2c0336569b6657e89a03031413a98273889c721240888d27ec37761df62b053fe98462800d4b3a9308004258a5c8eb13812b5c92230017e6fd366bf8d96cc89a22640358a04c52b5527ec7d868100069cb698eb22e9a, 0x5abac708b92d8ee48000e6c46f22151667240003b8e9d8eb540021260a7fd30a04001a72da63ac8ba6b51b52bf37e9b35fc682cdaeb359b0292754ea7c1ba9b10161c3a325bf14470f5741c37f0dcdef4b9c2c4cd4f5d61f, 0xb2ad36f92fd1340631061fd445875d61d1f1a719b5d66a6d66c0a49d2faa71360dd4e324e1613d4cdf837038288a25bfb8718ab446139144c9a927e2271c849026c50eee4a380e6216eedc1913c23ac4628000ef84c13939, 0xe334d6a36a581d7eb363c575a73b595e978c85d6351288583000d4b491448000d9a858310b000d06c15d6660c72f05e3d6c3e0005f9bf4d983ce3ac8b81c630c5c3c314005b4c759174d6a36a57e6fd366bf8d0403365, 0x181348e9426e4dc003730500a00031ebf37e9b3079c759174d6a3d53543536a818bac0b0b6dc12e69c2eb2d6b841353934a18830f46434d82c57e07bf8d96cab4db70c81a934100c2680c077626c1aeadae6b2cc2eb306, 0xbf4d983ce3ac8ba6b51b52bf981d7eb65b2ad36ccb9a70b87a320f86b37547d36d15f827596b5c209a9c9a50030d4ef069dbc642d44ec6d55a7d10b30b02381ba1a6718b000309a63c1dd831e29ce0a09d85f872f3c9b8fa, 0x64766751b4b5fad0403009d8ad4ec15d6660cd98e5aebc7add821a81f400062df9bf4d9afe365b2a1e71d645c0ed36ccafdd35aa5cd55070ba9b546b02c38830f4641f0d4c7d6c51f000354e0baa1a9b540c5d60587105f9, 0xb33a6b51b526820180489a031ac47d11463c6a2c0b596bd60aeb31d1d6cc19b31cb46eeef00750b62945280063d83497ebac3a2cb0f2fd0eeeef118ebd834536024f350002fcdfa6cc1e71d645c0fa6afe365b2ad36dc320, 0xc27883511446fc2c852e117069807d3536b3b16c09e214a0018f26b0ee8ca019e2000d06c10fa1f4001a0dd6660cd98e5e0a123e80060d0ac4bf0ee1ed4fa99c5e20288dfab2626d757e6fd366bf8d96ca879c7591703b4d, 0xb60d6596d81bc7a775d61dd6187b54620c3edef5338bd444b8a25506fcc03548b23518348a613d63845c1a603c4034000c5bf37e9b35fc6cb6543ce3ac8b81da6d99d35a8da909a1f18375392f0acdef5338bd758771361e, 0xad82f5360dd51827586b22c3ad5b6e20c202bd353934a0965448f8001a6b51b52c0ebf74be2642340e3261ec3e7d5020a5000316fcdfa6cc1e71d645c0fa6afe365b2ad36dc320b33a8da5b526820184d0a501b6b5985d6, 0x7e4121e7874024eef11ec1a2804800385735aa70692fc3ba9ebd6c3d7e30f55b067e400036c3e60c00347e08d2a30c6180060ba6b51b52c0ebf4dc2d6af48100069ad46d4b03afd4087d47d00060ba6b51b52c0ebf452d50, 0x37d12063800c3b87b106bac0ed3404a444a3252421845832dd22000d25a54ec204001a6b03b85735aa751b52b0383497e1dc3da9f53620288dfab26b12286a33a6ba165754bce1f070ded8c3055fa49b11226408e4522251, 0x2885e758b7e164450d42241f4dde56b8332804930eaad564ab561fb4095e9682c6488e45279be7e46124a42a47f3296100d0004ab5511bc1522215000c09a44a1bf20018770f30e96e27063e121c4eecdf000d1f823490c7, 0x18a00097e9dc1b78f548f8734e1409000bf37e9b35fc6cb6543ce3ac8b81da6d99d35a8da5b525fad04030091340606280d6b0c16c0dd5630cdaeb3531f0e15cd697d538375392f6f7a99c5ebac3bac01c61ec4187eb26a2, 0x62ad4da5afd00c2680c0c5707844ca6b12286a1126c5b4ac144e26161d888cb226700314005f9bf4d983ce3ac8ba6b51b52bf8d0703b65b2ad36dc323640036d6330bacd66c0b535fa2680c2604d6789c8ec544cc1711261, 0x69b6e30e8f671787b5d59962ac8f08994d62450d41bd18e892d287d96e659e8b8049e6f8003990fa1f40060dc27aeb0e8b2c3d87efcdfa6cc1e71d645d35a8da95fc68381db2d9569b6e191b2001b6b1985d66b3606ccdaf, 0xd61aa353550c4daa706e13717844ca6b196e450639be001aeb0e8b2d61aa353550d538374bb7b6cd655a6db8b32c544d6aa255ab0fda0437ce0d3026b3c4e45125a549e271e8bf10fa1f4006b0d51a9aa8626d5383709d95, 0x6a57f1a0e076cb655a6db8646c8006dac661759acd816a76bda58060122680c6a22c3aeb0eeb0c3daa1682c609187dbdea67175401c12e289a5f54e266fc2c87b0c53f68103e98437ce0d301e2d8a3e07d6b16ef2b43e800, 0x3c404800018bf37e9b3079c7591703dfc6cb655a6db8647a699000db58d05985d66b36bd96812d61aa353550c3b87b1038b288dfb136a9c3e4b81c07dd44def51b525fac16bd6ab5ac3143e800bf37e9b3079c759174d6a3, 0x4854843e800bf37e9b3079c759174d6a36a57f1a0e076cb655a6db8646c8006dac661759acd81b5ecb5a9d9900c2680c012d758775861ed518830fb7bd4ce2f5155025c51354e266fd834596130fbb14d4114d63845c1a60, 0xdda5c1c144384dfdc3d5d18b78d828a51f4e3913298410e455a2d1af430f55ad65a6b51c0a6095a789616b1449695f6209139b05fe306c49828d6cfe14a0002b61ec405875d61f5e41f511b8e530a1eb00c5000bc93524f, 0x2431b0f0a5c13aa524b1e449694de00d0000486361ec405875d6a2c3f7e6fd3660f38eb22e9ad46d4afe341c0ed96cab4db70c8d9000db58cc2eb359b036bd96d9962ad4da5afd00c0244d018c1ba9c64e210acdef5337e]
private def sub_c_0_1 : List Nat := [0xd3581f51b415fad35a9299b7175591b206b3759985ac5e6a22af8790017e6fe365031742da5b9b78c859432abd2048005f9bf4d9afe365b2a2683ce3ac8ba6b03ea3682d35a934bb7166591b2001b6b1985d6b5ed658ad81, 0x18af3c240f600048c528c5000674dac8314a00303b6569b6e191e9a640d0751b52baad66eb330b58bcd7eb9aaa015b05b85d4d837546090f2c030f61d18dac8b0eb56db84057ebc4d557dc9a1b4a14803c800734b02a8365, 0x6cad36dc323640d05a95d56b3759985acd5383497e1dc3d87d2ad03d4fa981c377c41a8b5d37b5e76baccd8262ad2c0489a1922c875bd0d60e2c976b12272b5f0bbb707716e4075328271871ec308659c022649f88a7319d, 0xa063d9bf06e288a85c59c256ae3913391656b45c089f95a9805d9b508dac50007c530c3406800216fe43307c328eff4f8c34553ec3e0000db134ca000d2c1f03e000bf37e9b3595bf80359a812c759143ce26d35a8f03afd, 0x1b7fdb2dfc6ab7eda1b57bd203400018bf37e84d366b2b7f1b280d66a04b1d645d3581c036a3682bf5a6b52b71666eab23640d66c15d6660c72d65ae5e61e58ee97d5389b06ea725edef536bac3a0e30f620c3fa892ab77, 0x63c8c8df1fb00023535a523786f8003987fc6f0006966e623446800bc1b158d1a8000d3da4d97b6d9519488c1ec001be6c5118001b7b991181f000699c8b8e31d5cbb76c998fd82bacc703c8000d8dc183812000062fcdfa, 0x356e0cfd0006e4f95838006e4fed760000f0235a9385735a5f549f8c1ae335892f0718770f2b458442084b7f5a6001cc3b6584000750e96fead00023f3b88190924449200352ce2488001b7b9912c258006a1d48bb11f800, 0xb5993b286521ed6dd92dae3bf9c3379a8b301e18e07cbd20498d1fbb5b7891f89649340d699fa40e708e9b8b7ce4b9022443f400354e0d25f8770f620d4587f53ea6071ae9bde26d2e1f1c72ec44c4a9021fa700c1d22187, 0xc3c42475ac265600354e0d25f8770f61fc41a9f53697384845c592e289ac5bf1091d6b0969800d5383497e1dc3d87f106a76f789b4b818bf37eaffb65bf8d55abdd766360c06b34bb01e404807c7591f5c64ad73932f75f1, 0x6149912f3c37a0001cf52778600036370614c28006a9c1a4bf0ee1ec41a8b53ea6071ae9bddd7b06c703e5e9656df83737f2892b48438758439b11bb637821929de2706258c398e60eefc006966e621843000730f0ddb000, 0xbfed96fe3556af75d9a331bb160c3c806bdd7c404807c7591f5c64ad73932d664eca19487b598b6ec96d71dfce19bc3c1a877faa70692fc3b87b0fea7d4c0e35d37bc4da5f2a5e9b6cd398a812d7740f5aa49abb72722629, 0xd758741c61ec4187f511fa5a6efde86b1ac8848d4b8b71cad5132a3722b6df2dc947efedfcb81574ae5291be45b88ca063ca14b040300047eaf56dbf97f600352d727f20031330a54cf85f280073d599f080001a062fcdfa, 0x47ea91419fa5a600352d5c3f4002fcdff030d96fe357baecc406b34bb160c3c80900f8eb23eb8c95ae72664eca194afd355bdd7c6d60f6b6ec96d71dfce19bcd4654b301e2f4db669cc543e006025aa71360dd4e4bdbdea6, 0x14e675db3f52127cf58ce2000dc9eabd5001a8571ae30010fad144d973ab40f3c89b400352cda89a0008d9309730f8003fe436676603fe000f4241bcf36af96600257fc00352ce87ca00091937980f40005a9b08c79df800, 0x9d4f9f119f3585ac484d090015fcde3fd4b53a80005b00400c3c4e8000dc0a414800183497e1dc3d8835138a938f541f03c0b400e738006dedc02d05a000e641f03e0018770f620cdab9cb4ae3938f56d10b403c1645640c, 0xc3d8802b697d75a99ff4da9c55fe84ae5d8375e920597c648ca83f53e7ac484bb614f0360625aa4e001cc40d81a001b93e37c6002752c2c14425f3eb13e74900006c5cab940060d25f87464e1e0ada5f5d5839ce46ca44e8, 0x9c40035681e79149000527c1a4bf0ee1ec41a8864b8ad4ee2f5d57f31ed9183bd14b4e452c50987d689e9cb9039ab6c747c0794240036f0380700060d25f8770f056d2faea84ae6d8363a9205ba120030692fd4f87464b8b, 0xc3a325c5e1ec419b4b4e9f5cf60dea9120b349cda84698148d0dd5c000e7a91d2300030f4fd309ea86e938007eb030ced0900183497ea7c3a325c5e1ec4015b4bea6a139b4b4da2a492e6712e77a1271580b49075d90dd30, 0x5cb5e8ce9b59ea740003e5980fd412d7a0015cb051ad9df5c8003e789b2e40f57200183497e1dc3d87f53ea6cdab9ce83e7972078e80001878270692fd4f87464b8bc3d8835366d2d3492ae4b9a526b6b3000c1383497ea7, 0xd4f87464b8bc3d8802b697d75a9b03bbfbe17c446deebd7388dc8c1767a7c61bd1a1359abf98f3a15cabd0599d4b0b119d000149ebd1b5af4002ebd83c1a15b4bea7d4d7c2f888dc0f7b976211d62425d9e9f186742c2572, 0xaff9b6f90009874a4d6db40010eb04ea7d4d83497e1dc3d88064b8b289572bd05a9d016760d278ac2ecdaa72871668003e7acc46ebd000c3b879eaac2d835980061d7ea6d491d277c6e986a4e20001b06a0d40018270692f, 0xc40325c5944a66ac05a527a8f1589bd5c7c6e986a59a00030eb94b9a526b6b9000187a7d396ada8f3bd585720018270692fd4f87464b8bc3d8835343ad3e30e7159aae56d1394ce36b7ca7100033a48ce4c847cf2e4c781e, 0xac5588001a14a4e0cd0800c09a474a93e27c00350956b68002bfdd363366800609d4fa9b0692fc3b87b100c971651061d72b349c8985471766d55846f9812717a1505c7b05f1ac20b35c80057218782753ea6c1a4bf0ee1e, 0x2d37c80061dc3d88046a722611b45d8e6a90e7c2d85a03d9b4015f295c541e85f200187b1059ab684f89508d5ccb9d72ec158416ef93febe400046ac2b51882cd5b427da8b4ba1f3431593901e00363d8e18eac57c80039e, 0x25b8770f6202891565c8e6168725e146da6927011e3c328639e1000c3d88336b1e2d36a6fda721d75531e00073d552aa00073e07a2acb9d3e30f051ad9df7ec0036f04608c0061dc3d880a247731f7ca2a8b4d834d24e66d, 0xc0eefef85f111b7b8e821f4a4e0c96eb1213388dcd727511dcc7df287cf093946d17639aa45fbcdb8f06a15095c740005f0be223703d84c78b0a2b01e4e5136601c9c78000730b4a689ca6046d36a30e9863c0010f9d4697, 0xd4d83497e1dc3d880a24e2a2c59a562b0a699b4b4d160018270692fc3b87b103d3934ac01f4ac7844dd16d489ea5428b000c13ab4983c98faf081f4e2000e7a8b3c200182753ea6c1a4bf0ee1ec40325c5944d4415b4bb7b, 0x192e28e038b2886e68b5f27a72682d85a5602d0d683e95964491937a90540bccf57ca29db257fd379b5923256223c540c66c78d24f934f887800869f2001696e3b3ac78000981662932b29a2b0be40035094929200304ea7, 0xc3b87abd4668ac16875ce88cc0002d05bc3d3a000ec103d15a33000d4fa985a1ad7550c42d85a07c07b368018860004693ec138342b6a7d4c0e1bf92fc3b87b0fb77425a5f106a26e8ded10bd14a4e0c96eb1212ea061a1f, 0xbdd7ace813e442c1de8a1f4a4e0c96eb1212ea0619123e519a714187853bc5a1ad07cea8e800075030f53ea6c1a4bf0ee1ec40325c5944887aba33149af4f4e33000c1a4bf0ee1ec41a9f5366d29207a3ee23c150c6bd000, 0xa8f5234d9502f2c9192cf58cd73c538f15028121a8f1001a96bc46600182706856d2f38a8b1b9830f0a778b435a0f9d51f20018270692fc3b87b0fea7d4c0e1bbe20d44159bf8c9714701ba212555a5dbde0777f7c2f888d, 0x750448f90f137310de9eae1e2000956abd5583497e1dc3d87f104188871f48d9482930c6bfec14033a140bd3000dc9f4a81001a9f5337b254237553d143faaf0692fc3b87b10144c3f7c9e9c9a0b6ac01f4acb2248c9b9ff, 0x3e5492d1221d3faaa196231691f1f4800731044f9000c3b87b105b4216c1ce8000c1383497e1dc3d87f53ea6070ddf106a20acdfc64b8a380dd1c5a12d2edef03bbfbe17c446dee3a1aab5592a7a2c1d0fa527064b758909, 0xc1a4bf0ee1ec41a89ba61fd4fa981c377424159bfe0777f7c2f888dbdc3c4e83e978c36ac1dd7b343c40006c1b43680039878cf1800609c1a4bf53e1d192e2f0f620aff9b4b4ea20ada5f5337b11a30484eb125ae0d35a52, 0x15936ac1ec17d20034b37312e25c003730941280057f63d9d304e0d25fa9f0e8c971787b1066d2d237f146a20ada5f5d6a66f6236c70960576443c3d5b343aeebb9f1824275892dc52e0d2c26b4a543a925a2aecf1800609, 0xd544a8dcc7d7628b4235237d2002bfe6d823ab69201e43ee7e3b8b4d3f3be08800a535505a07873f04400609c1a4bf53e1d192e2f0f620aff9b4b4ea6289a882b697d74dec60909a9bac50f92dc53492d13834d743b55258, 0xce99db3be79d96f18250977d37873d1e75e6f963312a176ac02249a372305d8af3000dcc220440015fd8f6cbc1383497ea7c3a325c5e1ec419b4b4dd3d3837f146a628815b4bb7b12c0adf4c115ceb8e330bb36aac1f2c9c, 0xd3e17e3ede1c461d1cfc1100067491c29909a7df48001766d5d8c4bd3f1f75722dc47061cfa1f0e9252f0be529ef180037029e53c00609c1a4bf0ee1ec3f883510c971470353b8b42415b4b88daff74f4de6d63da7192169, 0x79e87e2180014f83497e1dc3d87f5d6a7d4cdec6a2e30b2f8c919377ef338d521f81b044003727eefdc0066d78d044538e673f0500f69f8fb2127aa3083053ca821fbc30343a3c6000fa625c11d3f3d63ea2d82200225bb1, 0x78c0030692fc3b87b106a7d4cdede313e88738a8b3b674c541e3000cda17ef0b180e8095cfc6fc4687de4516001a99e83a68ee0966053036b388003e58cc6d63b800cdba9f5337b14e2ec7339f03d4a608c66a4ef403a43a, 0xc1a4bf0ee1ec40325c59446f74589f485958fa50f9378dfa70a83e5a9a00304e0d25f8770f4b9a4f57171bb6a2c00304e0d25fa9f0e8c971787b1066d2d3a98a2056d2edede31b99392697393ea533693921fa8f5c85dc6d, 0x161d33ba7a79eca15c137a7ec6006000016031a0b49b3002c0005f29ef3ea6800c13a9f5366dc1a4bf0e8c971787b1016973e0798f67428815b4bb7b3727cd8369fa9a29e854f543e352571372a152257000d3f82753ea6, 0x8ca3be8b000ba3739974ae0008865c8ac5ce2d24e3c60018270692fd4f87464b8bc3d8833696960ba98a26a2714dec46bc65602d0d6b9f03d2ba1e431d3e87c060a745b45a4413e0180033687863d9d33b305a153d6a6de1, 0x213ac50892d3e6e0d29524b44f1a4293e9872e5ff2e77ab27208ab0a2c03000609c1a4bf53e1d192e2f0f620cda5a6d108dd4d4918f674cecc14a2485a144f90d99d45b2e698439791571718787eebc805e774f4c91944ae, 0xbe400182d5cb1d9d2c7d9c000c143c55cce95e2bd341693662c7000449685aed7a0015aacdb55af0002ce683ad40002d87707945aae000d4b5aa8b00060b8270692fd4f87464b8bc3d88351056d2fa99bd88dcda5a4060c1, 0x58590f118b43733e321800c3b87961643c462d277e430018770f61fd74b0ab3623d8246cde28135590c00609c1a4bf0ee1ec41a882b697d4fa99bd8c1213216856b127c67516a1125a7ce6d3fe7069acde05a9d016572bf7, 0x27d211f4a1b871af00060d0ada5d10e9f8751b4dca72a67abc00609c1a4bf0ee1ec41a882b697d75a9dbddf2d40b08a0109379ac53592d7077c800221c466f1e425a87d60f60ea0001826f9643be40030692fc3b8782b697, 0x71651351056d2edec46a1f4a4e0c96eb1212b0b57e239df59898166a68e98dcc38046096f0ebd00182753ea6c1a4bf0ee1ec40325c5944d4415b4bb7b11b7c90fa527064b75890958588c5a6af9df5988d9302cd4d0dccc3, 0x25f8770f620d44325c559c60a37f146a67165102b697d74def218c12133da7c6b1d5b8290892d3e78a69a3835028bec7a32af15e9a0a8c5ead2549af87c3b00003705f0be0003705eabd400609d4fa9b0692fc3b87b100c9, 0xc1704e0d25f8770f620d44325c5056d2fa9dbd88d0196735e0bb1cd7c961252212e0f5892d01800304ea7c1a4bf0ee1ec41a8864b8a01967182eba11baf0daab0d7bb0110e9fd410e4a02727902b08debc00182753e0d, 0x76ce98a859c000c1704ea7d4d83497e1dc3d88064b8b289a89c5056d2e2ec7359ccda5a5cfdfb03d15693d728226e6b90001cc2ed82e0d25f8770f056d2fa9d61456ab96393901c00351e9803e3723528b4ce0b248df1d9c, 0xb39af35ed5cb1c1673a001a2c0fab9000c1a4bf0ee1e0ada5d61623169abe77d662364c261d34373af400609c1a4bf53e1d192e2f0f620cda5a6fdb9f7ab88c5a0ea5cfabde16bc001a9f5360d0ac0783c059aa97ec00620, 0xc1a4bf0ee1ec41a8864b8a0ada5f53ea6ab963b3a0010040fa8b6bc182425ff6b15ca165089f37eef8c91ec000138ace059d7800182e09d4fa9b0692fc3b87b100c97165135138a0ada5dbd88d43e949c192dd62426b94e2, 0x1b4368ed0001b45a4d98682d1eceed100168eca34f68366368800d99b42d1da1b28d3dafb41b716dd8aed0000d25ae5b862bb36dbd9d68fb40006ccaf15eb66b5cb71b3c003496836decc315d9a001aa357b37b3000305, 0x422d254998d6b923e659a531a001e43d5c14b9e5ced2000c1704e0d25f8770f6bad81b4b21ac2d41b0000305c1383497e1dc3d88351056d2fa9f5337b1824266d3fed62844969f37069acde60a502b9972dd7d9fb41196d2, 0xa4f42a089b934a00182e09c1a4bf53e1d192e2f0f6200ada5f536c0cdac78b4e74a49b483c5545cfaf2c18c121368a4e6b178cac0f9c85a1530d1698db28891a0b5db3f655aa98d0018270692fd7437f1462944c15b4b92d, 0x425a9f5308d60a7fc2509701825815d7231a29c5d9a5be5572c7674005b42eb8d47a11de983cf04a030000e6c1a4bf53e1d192e2f0f6200ada5f5366d2d349369078aa8694d6da2372306219a50002ec53e0d0ada5e190ac, 0x6acd7ecabc6000dbdcc8760ec002c8ed10b60f00e52934a00304e0d25f8770f620d4415b53ea6070dfc64b8aab99d2c887807c00b685161d775d72b1cac486d395238b7a7cc68005e78270692fc3b87b0fe20d44325c51c0, 0x78c634003c60ee1e2c8bc60018270692fd4f87464b8bc3d880c7ea2714158d287678db42ebcb4638306f1411ac523d0dbc60018270692fc3a15875b1ca4758b4fa728290c88dc8f0018786a2f476c18208800b07b32d0599, 0x28884b4bb7b11a635e30c1213ac50892d3e78a5c1a6b4a523cde18fc157ca6d3fe5026d572bf70c011af118d001aea5a25890b23c0060d25f8770f6bad4fa99bdac21cdaf50fea0c86f1800609c1a15b53ea6070dfd5518d, 0x9b4ac25654726f36800534d5d3680060d25f8770f0b45840f01f59191e00304e0d25f8770f620d4415b4bea76f630484c85d6294896b837fc00304e0d1bfa9f530385544bf0ee1ec41a89ba628c3eddc2b37f192e28e038b, 0x18270692fc3b87b0fea7d4c0e1bbe20d44159bf8c9714701c59446e8849bd88d31baa8953fe91faba94cda43f90c2d85a9d16443c6d0baeb958e562a4686cc6800255aab0692fc3b8782b6979b46e62b6c17a760e6d000, 0xd2e4bf0ec7c7906e6259c9973b042d4e8d800001c46d8e887c303c8ac41cc3ad91d7a001b98730e6003558c32464de1cdf20018270692fc3b87b106a2192e282b697d4edec468c1213ac496b834d6948de4f90780fac8d72, 0xb4512cdced3001733558c3c1a4bf0ee1ec41a89ba0e6be4e9b6043e291b06c1eccb32d7dae5a1d800007360d25f8770f620d4415b53ea6070dfc64b8a91f87dbb9c07165134bb7bd7a9cb6021f8754d0dcec000039b06856, 0xd4fa9b10056070dfc64b8b28987f4beba6f715a2dd7643e16ce4da2aa86e76a3cf7a05406a40d7ee6ab6a8000e61d6f16d400030f55a56b99a9f5360d25f8770f6200ac0e1bf8c97165134bb7bbe4e9b5ea728ad5d90f9c9, 0xb99b49ff12a31a00304e0d25f8770f61fd4fa981c377c41a882b37f192e28e0374424aa84698db995cb602c2da7b553901e039b476b583baec706a56231a003666d0b32d7dae5a1dac003698a7187aad2b60d25f8770f2c2, 0x1a85752ea00039ae74651c5b00001b57d2fa4006967322604c000c13a9f53038554ddf068566fe4bf0ee1ec41a89ba00c5e6325c5e1f425a5dbd88d0cc2581598dcdac78b4d910f0f5475b9f213ac496b834a4f2292140, 0x7165135138a0ada5dbd88db6842eebcb4372305610e61683adf4cbc76287c11c38da600097e1dc3d882da6c563cb0b118e6d74f20de166852e9b4fcfb92886ccea454850e2f000b0c01118fa7ad80baa964bc5706c2e7cbc, 0x873b68006ab18646cb34291cc4c2196da000c7b04e0d25f8770f620d4415b4bea76f6426b96b14644b5c1ed900183497e1dd822d311ec5130131be6d3daf3bd10ed80002d360d29dae00362b1ed4fa9b0692fc3b87b100c9, 0x37287e9a4bc001a581682d001b158f609d4fa9b0692fc3b87b100c97165135138a0ada5dbd88ddb323d610e61d7b06aa5b4217b6aebcb43732f10fbe97630e09ba1b0470a6f069f0892125e000d5630f6d4141cd0a491937, 0x192e2f0f620d4c2365e58fda263c168981d6b0ab9140b98ffa5e000d8ac7b04ea7d4d83497e1dc3d88064b8b289a882b6976f6234fdb8325bac484ac21cd88c5a0ebd83b625e13e4420b5e137cda630f55c2924659a25bc8, 0xc8687e9a438373368004e2ac44a8894299b400304ea7d4d83497e1dc3d88064b8b289a89c537b11a63c16898db15cb6d48f78d4a7554dac8687de3000c1383497e1dc3c23711940b98b09ff6d8001b158f609c1a4bf53e1d, 0xae52f0006c563d8270692fc3b87b106a20ada5f53b7b11b2f2c1bd5216599e358f6f87edc192dd62425610e674c08c2f8859b430c26429ac44f9e3000c1a4bf0ee1e5842d0736a7d4d88064b8b28815b4bb7b9b44f910be9, 0xadd37701e259ba00352cdd9ba00352d6eadc00350b0360600194e70db00009bb1f4f556a71179ce6bad7567264990d9e33ab93568005a1b8ed27218000d8dc175aeb0016be712eaab4001cf55a9c4001f4bb19b4002e66da, 0xb0775e5a0eb6386e460de28ad0450fcda14ef3cb3414d3f1f70555ab963bf6c4dd62ac9438e03db36b2d717978c002e55a3673b640034f6bc25300bc01f380c00398780f0000696128250003990e21c4005afc86d799e303, 0xc1a4bf0ee1ec41a8864b8ad4ee2c2b697d4c234c782d1312f2b948fd5d26b4feaa373050733e98972f0006c563d82753ea6c1a4bf0ee1ec40325c5944d44e282b6976f6235e303c0b61df37d8fda263c16898da92f29490b, 0x48c5a0e6c3d87d09620d2e3966e9775d538a1339b3ad73c72800d4b37e13000247a8a6ee43b9cc0d9e177674e6f014355a8480eb4f184c508bb800c09a4890120000c7cebdcb86ae6e6e8001c4396e88e50004c356e09, 0x1cc2d2378e5d3e30f69cef1ca0005a0e6c1a15b53ea6070dfc97e1dc3d87dbba12d2f8835137425bac484b7b11a4c29221fd5a9c864b8b8da4f910c298fa48ca79782f3aac26438bc4f9485dd71cac95378e49c45dd750e5, 0x26e86dd302304b782f084431e0b614edad3f210bb800c13a9f53038554ddf068566fe4bf0ee1ec41a89ba00c31bb158f2f3c3e325c51c0716511096976f6235e3272d5a4c25e58f6f81dcfdd247aae0d0f92dd6242561566, 0x84d9dcee1d60016b18fa7ad812f0004efa52885e300016988d8f60d25f8770f6203ac16c0e3c627d6d2949d60011f5f4a21d3faaa1cbc60002d311e0d25f8770f620d4fa99bdbc8acc87cbcc7d9df6d0eb000d55abcbc800, 0x32859a4e2e663ac5de15d72172f0000b4c47b173ab1ed4fa9b0692fc3b87b1038b289a89c561f42415b4beba6f675898166290e99e35b4216fa614d83baf2d34fb173737821c0600e62182221fbc3210de245978ca5755ae, 0x82922311cdf0004aada18f89b134006c50e61caf04bc00188f04e0d25f8770f620d44dd02b6a7d4c0e1bf8c96eeaa9bd9d6187aac264bc246e9a1493eb69af4a443e3ac0005a623c138342b69725f0e62593e4426e4f9c29, 0xa531340060d25f8770f6201861320a13eb69b54eb000d8ac7b04ea7d4d83497e1dc3d8802b0386fe325c5944d44e2b0fb77424aab4bb7b2ee7596103c0b61dc0e45643f2f1d31232ccec4dcc7cb4450226c859be30cbb800, 0x11a6fb0522f502758006c563d82753ea6c1a4bf0ee1ec401581c37f192e2ca26a2714aab5d37b2ee29c5d8e65840f02d8770392f22b21f79e598eb44d829a7e3ed5a21760eeba2f62f434bb800d4d45a9482dab40009f5b4, 0xc503c57980c31bb158f0e52ee30484eb14224b4f9e297069ad291d60781ddff4f9187aaf11e0ab990fc1680c00182753b7bc1a4bf0ee1ec41a882b697213ac496b834a49ac60b1e192e281e05b0393e626e23280ff9ff000, 0x4ad100170f1000e641702e0008b711940b992509f0e5000dbc1d83b000dcc0e81d001a582584b000dbc2484900181ddfdf0be2236f75ebc13837538df25e159bdea6d758774b838c3caa9bbb7fc4187d090c9d44e29ba1c0, 0xed5ff5439a70bacf5a6104d4e4db6c9b2cc3967d0f11cc635798672172f2ebbe279ec5d21de07c4001cc3e27c400352d535e60002b049d5630dcd385d67ad30813e4420b8bbc944826762818d0001b61597700046f558c3, 0x7a001b982c058002a86a609615824eab186e69c29bf422df58f05b0ee076bfd8f0ecf886018d1cc3c61e41439c4fac1af321663400550d4c12c2b049b1faac61c4b33a48de798d978bcd8298d00015aa86a6096126c783b, 0x31b9d365ec5b1e0b03c0f11d15febc57a682d26cc0f1001732a86a609615824d8f07a1e3558c3734e170f464422df478be28f89c86043c39312e600d27ec1d02fde11e2001cc3f67ec003508d21a400036c597c40034b03d, 0x31a46dea000730f51ea000c463a1e418d236ff80067463d87cc6e1ec15876326b225facf06eb4c13aa5cd385c20739353e87ec001b93ff7d0001cc3e831a002a86a609615824b9a70b87b0eeb2d67ad30824e2c3191be8c8, 0x7a0ec00c2b000e640f81f000e6aa837dd4d9b47403d8f8502e63d127d0ac0013e442f45ff800730fe9fd000d5630dcd385c3d877596b3d6984127161aa0df75305609212c78bf6b1eff9ea31ed8a0b2e62567903c4003d4, 0xd563c5fd3b3181afdf3bffb990ac730b4be51f27d1308812e485b05824295d943943754a41c508b210d2bde014a001b7843086001b98248b2001b94128240003614b880001ffdccd7faac61d50d4c1592b5768571f00f81d, 0x2811f1e403d07607f68957001afdcd385d65acf5a6104d415a1c9374369ca41bcf864ac021d528b388e3e4fa8a13e220257973780bb8f12ae003521571e2001cd385c3d877596b3d698412726a0ad190dfa11aa0df7530c3, 0x8c00018f66dd4ce303c5914050ade78450b348aa9800d4b48a910007a0164a8c0e856001b940e81c000361512a20010936412e809fd2020001b0ac158000e69c2eb2d67ad30824e18bafea86a60ac55c538bb1cd4292b432, 0xd8b4890110e00180b6290e74424ed35966bed56ca90e000dcc498930004348760121c0030f0926b9665deb5721d657010006e4ef5de8006de24849000ce8891a7295c0118086d72000e69a4b4f52f8023010dab400036c60, 0xc4730e9490e2cd100a53cfae410c22c9b0b2f9dea2e3ba643f015e121c00260202aa526c0039e9d2808006a4294528005507187de61e9f734df70f61d2c2db457ea61902364db1e5cf9d2a9be7ab55c8873a2ba624b4e2e3, 0x9f13a70083dcdb5fc87e0221c0030085a07b9b76b58fc04001ea3e85cf804004b987d36de401f9d2001cf4db9b60030f61dd3f2142b60d735541beea6190585c43858c86fe879912b03175fb8c3ee8490888da14ac27c6ad, 0x763a7cab8d8afefe98f6cbc02003508d81b0002a86a60ad3002ccb99de07c1e83bda255c0008daa0e31091f714ae69c2e1ec3bacb59eb4c2093935056c1adf7530c82c2e22321bf423afcabe9f90b43cac191ad84348722d, 0x15b06ce90b34c27ad524b35e762a579d2001cf579af200277ce94b295f62ce900016c0ecb9c060030f4647f442d828d8baef1e1e6cb0cc39a259233ccf3ef0073c04001b93c778e002bfbfa63db2dfd00043629ccec39, 0xc209a8b0b6daa1a9a77c2b79f3a42c845a453a40069fd4d5fee9e6d07b3bd73ae385760e93c9432354ea9800734e142b61e8c86fea86a6d51877596b3d69841353932c2db508b7d8783985a44b36a48de7ce9aff9b474579, 0xb349cda845937488c88988253a40039a70a15b0f46437f543536a8c3bacb59eb4c209a9c9a4e718849be9616da2bf068c871084700e02c075e74fd5321f3a55803da4f4542cc2b79f3a4006a5a2b4540039a70bacb59eb4, 0xa4f3bc2ce01000e6aa837dc3d874b0b6d15e15b06ea6190e205d845897a7ea9cef21e16691553000e69c2e1ec3bacb59eb4c2093935550718849be9616da2bc2b60dd4c321c44644233a756a2dc46503014329730ade7c94, 0x39db2c330e603af89e3800aa686c53c39980ec74f8599df54c0061ec3b54e073cf7a0546a9800c3d87759056aa7806258e61f3052b66af9df4a4f181d8ff9d165c1daa60002d05983b3d5659e38ffabc0006d83b0740069f, 0x7fce7dd511b78e00046d50718848fb8a5734e170f61dd65acf5a61049c585beea621c301e3bd4cdaff9cfbaa23643800550d4ce69be8c070b87b0eeb2d67ad30824e4d4e31094649d246f051ad39354dfd10b1b160de3c4b, 0x2cd2510d8a733a8b61c42921affa228b49d21dc74674d9600e94c40aa600336ed1afe1686c4ef9d20021a44552f11400056c1ae6aa837dd4c3230f61d2c2e22323852d61e03b583cda7fabfd8f21eff80061ec3a585ea66d, 0x7a3214603c7aa72226fead45b88f0541821b2521a4453d8a5d4aa2e0f107736acbafe36087af3b1e16f6b596baed18a8d9da3ed057aac55f15f48700073d5f6be800aa1a99cd37dd544aa428c0d58e170f4644238748d930, 0xd5a8b711e0a21b2521a123d59808bd40eaa6164304dbbc41d6a98009ea80958075b2354c2dd53000e7ab5d5300048ca897a4045e80008daa0e31091f714ae69c2e1ec3bacb59eb4c2093a322110ad835beea621dab35512a, 0x7ff2141602e180f1ea991b26059a4a0a733a8b614bb121afeb563fe8696445a0779d2294002027f4361fd000ad68083ad919b616d010000b21826dde20eb5ac0039aaa0df5e3856c1ba986461ec3a585c43858c8846444df, 0xd4b585fd000d544a9e8eacd56dc41602eaa64c0b349414e8b61490d7fd0d2c88b40ef3a5e38009be59a4a42914e438006c2735541beea6718aa9c288d82787b0ec64d6484759b74d68deb082123ee9a9270a521cdc49f221, 0x2cd25053a2d852ffac8877da33a41de020004ab5510e7a3aac33cdbac36969485bad6002a86a60ac0f41ded1ac20035512a7a225c33e1ec3b543530780ecffb36d8f9115ff6b22dbaf250a892326f49dfd0bb08aec66d800, 0xb61debfaf31b0a5c006aa254f4755e1ec3ae6aa837d0ad80a444dfaa7ab516a8692848f57878cdb5fc87ebd1b1039d895117749c878000ebb52f16cb0c0219fd6bd0016458f05b0ef5ff688d80774a757800255aaf55056, 0x21e19c4bcdb7f55842ceaea5243c006a6a4e116913fa436fe80012a735541be909d54439e890f22225b62cbc0ef63c8780011ae6aa837d212f1c956aa21c435e8eac14e39a4a166911ab60c43452ea56b590f22225b62b1e, 0xc470621a37152b1118f05b0ef5fd000d85e643c0042a255aa88708d7a3aaf0f61d735541beaaa9104c0b33fe9295850d8a733b3a61c077ce9b2e77c400063a21a44452aa5c0012a735541be909d5443846bd1d56f1d4bcda, 0x43629ccecda2ae0b01720278e001e8a2d92848de3c2b0580b8bd20281cf1c0022d92848f56bd178e0b01717a405039e380087d2e64460a78e003658d863d5fd4b800735541be909718aab5512ad5843886c2a21e8494bead, 0x8899d02484bd8b63d2c8e8afe9640043c1cd12ccee23c075e6220008c9877658670cc56039dd7bc0799ff00078e8874feda878399f4c4b78e0002b60d735541beea619187b0e961710e163221121cf4461a9778f220b3494, 0xd5a07f00d618880012c93ec3d5435339a70a159d9c3c1cd12cce92379effb01c44ce812425d8f0e948af085f7fc0009f39a70a15b0f46437f543536a8c3bacb59eb4c209a9c99616dadf74fbb387839a2599d246f3dff603, 0xd67ad30824e4d519108d506fa42458bc727c965ff44452e56209259000e6aa837d2131105399d76255e2200088855e073cf2a2f4222000186e6aa837d2af2e42cc9b7f4444ab8004e5ab4ab95700030cda923a4ef3c2ccb9, 0x1682cbe29809ca0700017629e7acef0b2ff80040e79e545e83fa0004f9cd385c3d19108e1daa0df74f8c378f3bdff059856fe888bc70001664dc2b000ec453c2b79eff80069fc3d8754b958824f1c0039a70b87b0eeb2, 0xd3f052258e621e0035f9c935b8288de1e8c9876a86a6734e142b13ead8f1dd9c4b1ccfe8ac6cb0cd60c0e9ce7c4f1c000f91cc29f593fa7fc78e3fad45970773a05a03af19fd0001cc29dff04909703a8a874a457842fbfe, 0x7d1101e3e9f186ff677a9721e000b33c72550a5e380070aece2599d2470a5e793e87c56078866bae7992cde08b2f1c0006d8e4964006c2734e170f61dd65acf5a61049c9aaa837d14a42458aaa11a43d2c91bc14725e3c88]
private def sub_c_0_2 : List Nat := [0x76e000b34292544f92b3fe000dc9dbbb700031759374c462d1e43e82cd101d33c78524a89f43987d16478c4e7f40034f8c39f0f1c006c2735541be8a5212aa9c288dc3d876326b2d66dd35a6104d493887ec71cd88c5a3c8, 0x2ae001b93c4788001ff4142544fa1cc324e50ac006bf14e2ee4196681d0509513e865ab40fc7cac30740069f186fea0700014e2ee853fa000edc538bb1cd20dcf96676e0030ebfa73eede203fed3e30e87c852b04a89f43e, 0xc3b190db9f83efac8b09bfd66dd35a388c209a9276bf18aedcab8e6c462d23e4fa78e4c0b344074d0a49513e9730e478c5989c030000c5d7ee69c28568c86ff0ed506fa4260ec2bd3e30e87c852b06449513e2aef11d317a, 0x40a830ab97a000e7a76957001a9b542c070b7c569b001c18780661d18dac8b0eb56e8db70816e2fc62057a6a72697d1d49321e00303bbfbe17c446deebd6024066c27355402b385554e335337dc1a294589097098786410f, 0x1b75ec1de9662cd2ec07901201ef75f1c741f323eb8c95ae72664eb59943290f6b6f66192b15b6d9c2d71df69d9bc3c1a8ca8019cd5500ad82dc2b8cc1b82487dadb92218bd464c3ccae099081f6ed803000614049b2a11, 0xd1e410820006e4f8195800d2ce644f09e000c99965e7554002c558263cc9b6290f000c5187d891f600192325bcd7a1930f60018ab2b8080f2020000791ec1e400694cac3d800694caa1e400018bff7e5b2dfc6af7e9aa812, 0xdc9e0982001a534ae042ec608c64942ec0030324c498001b940b7c000313056c1b826a86a6d50e3305b8565ccbc3f808c3d88351161713ae9350b2c2104f5a8f42e6f01958f921a410f656c76f0a5e2000c08609db800, 0x31800189b1e65ccbc3f80870b899605500ad82dc66a6c1baa304bc4c3b190636b22c28475ab6dc41840578e01909a91c374710e4df018a44fb39201e3285891261763046307a9742c8dea44a12d5b82a64974000e61ef98c, 0x3c08407a9e0000dc9fa0f5001aa70692fc3b87b106a2d4fa981c6ba6f62799732f0fe020588f56fcdfca20f495ae1de03832e63e4869046567b2b63b78522c40009e1ea461e00f5000dec4f0b147a9a43718c162001cc40a, 0xd4e4bf09b7bd758770f620c3fa88589e01922c9c592ed62844ed6111eae0f1226b47863003000d5383497e1dc3d883516bad4fa99bde9713ccb99787f6fc1b8a2387717574e16443c1ac4ed6111eae0f1223c3187800009e, 0xc756f2dcdcb01ac41895871ec0033832f1ea002fcdfa00cd9afe00dd357b9a08b10000340c5f9bf57fdb2dfc6aa019a169a0119171d5cbba0016dd5bb0fecbd970f61f766087b5055564589d97b02279af174735a5f54e0d, 0x716648e118c3b446cf00006e4fb4ed0006e4f68c60001639171d5d0bf37e803366b723d58f66f134980f11740001b350b0c21e0000c5f9bf4019b35fc6ca2c722e3ab796e595599b06d407d800bf37e803366bf8d9458e45, 0xb796e5955d065164b05e97d538375392f6f7aeb0ee1ec41a88ba1e07079113555d7007800060bd5383497e1dc3d89b09ea7d2e062fcdfa00cd9afe3651639171d5bcb72caae8328b243d58f66f0ee0144d611d62826b2387, 0xb3243c7d805010269bdea62e95401c6a9c4d83497e1dc3d881086a2d84dfdba383228649dd98cc463a8989484d2aab67269000e7aac2aa000e7a8ca690001dd8f36613444c74bbb4200000c5f9bf4019b35fc6ca2c722e3a, 0xd645d000269d4faa6a838c734e1704df9bf4019b35fc6823d8f00b1c8b8eae85b91ea061b2dbc654ca2c931ecde841c2413618002fcdfa00cd9afe3411ec7800c3651639171d5bcb72caae8328b243d58f66f0ee036c3d95, 0xd64628eda11d6ac33081ef41e9a92ebd4726c4815227d5b82a62005000e641502a000dca02312001a48f79ef000e7a7230c0009a754018bf37e803366bf8d9458e45c756f2dcb2aba0ca1a08f6b24e04ba30c1c1879ba61d, 0x1f600191b20b0e0a80066dcdc020000b1c8b8eae85f9bf4019b35b91ea8fc0c5fc6cb6f195328b96cb802808b2a26806b411ed666c1d921f643d8f66f0ee78134ea7d5182754b9ac18e14ba6a26db8830f0c8c3b19063388, 0xbf37e803366bf8d9458e45c756f2dcb2ab97a6406d8a1f6c407b02ac7175da9b1cbac3ec000b1c8b8eae85f9bf4019b35b91eb9bc0280db141e097e0dc137f3596b5d52e69c2e104ba9a80c365b78caae589ab06c481522e, 0x30000ba0b1c8b8eae85f9bf4019b35b91ea0207de1dc3daeb37e09d522c9cd550c16e15c62108266280000501a2c722e3aba17e6fd0066cd6e47a808b14062fe365b78ca9945cbce9b16c902a6a775eeb31c2e800002818, 0x1a0184d366bf82c722e3aba16e47a80501162b378fb0f18770f17431583753856d4c0e00c1e0420ad1bfbbb2280140000501a2c722e3aba17e6fd0066cd6e47a808b14062fe365b78caae5e996203d815638baed4d8e5d6, 0xc09a50ba975000034f617400029f631140000147d8fb00181b4aa541f6000069e31ee000028b11ec00347e941ee2c40000d1f20a80000d0300600069152406000005c540340000500c01800691516018005f900a014005fa, 0x588003042ca58800002a92524003042c45240013497b918a2c000052f65ec006042f65ec0000d76e9a40021c3c067907a54001a7d10eaa87483c00692c0c678cf000d1f818541e00003ec7b9742eb230c500000a5d4ba800, 0x1cd177569304a9220bb384834edc00005316e1000604d2a62cc580001a5d8bb000d3faa87b8fb2286292a28b5946b45a2b0906d40db43c4a80034960836c6d80068fc102f5a80001ee3ed45a548f8a49624fe59400006ac4, 0x2eae10bda47928f7c0000547cf6800606d288f91f0004d25ede0bd49f0a49624a0782001e22d2940f50000055a4b4800608d2ab496900001ab51e200049891d45bc100001523a4700181923a470000352624c00029c150f6, 0x8e5011e08004d2f80ba4591ee9324a47200003520459000f687d97648f1380040b8f893123c8c888001492c494102c003c1708f7e44404499028003ed7e91f602000788b4a7f3f4000f81c248c7da00006d6c7c00007dbda, 0x3131e6d80000b36a6d000d25a54fccda000037564c90008845649b001ab498254595220bb0b4708f06054898345d8000052152240068fd2a4288500001a4360500021d0ac950c58786d9e0800594f056500078302a2244e, 0xaa730c030188bb37c00515a33176a980000b4668c800d23a554e519000035b8d150012247b0fe8973b4000051fc3f80068f1fc3f80002a81441225ce900003482104000870f04319c80024dcc99b5b266d9e086337c00006, 0x102a44c41b740028ad1998f6e40000d3de7bc000053d67ac006923d67ac004df6a10c403018ac35ae64cda9b75e4004e99db176b5800393562b080001a016ac558000790f0cc7ab0003496943c2784004df9c831674ced, 0xc193e32a800788b4a9ce0c0008709c006030edcbb57916988ede2cac0520cb31760018055fd39c0400002abf57e0030469457eafc0000d583804002c45240180c539b78002bc9b633c7acf7dbbaf2002dcc9bb750cb64dbb, 0xd82168a4ce8cac003520cdcaa000706209dcbe86b4295f4003520d61ac0006292a27d0e50da86906b065cd2bb68be97c57f448c797d000d48be97d0004384e0bb4597b445116e55260fb644176000060031384395e45a5bc, 0xce95fcde0039d49680110b9f1aaf2bb49d5fb1425097af0e05a0a6bb6eded8a31fd4faa422b9aaa0421be845000dec62ba68524fa1ca1b906116d75220be1140035cd9966757800ce9686bd5946bfb15aa599cae000b0e1d, 0x2c38775d6a2c3e234de1be0dc6a5140b2d62c01c1e13c2395c005129d4b9691000a3f394cecea0004c35fa56aec2b0954855f400305e973e67e358a5a001afc706202c38775d6a211b88c5a47c2605997d6c1caa5272b583, 0x192e183714837d3e42d83eaf5489a4cf9001696cc35d683656b5355a4400305ea9d4fa981c60d1bfa5f10161d75a8b0fd83baf48b6586663d95c2d8779dd63e1f83c62e849c3396329363144d800182f54ea7d4cdef06e20, 0x27c885ffc9490a0b516eab9b13e6bfb1e293b2e894d80005991093e9288b705ea990a235ff84cc4042e7cd1229395c2d05bd8b6476b0789f200085966d4edef06e202c38775108d27c885ffc9490a12916b817154496b949, 0x5b8346fde2bc021c15c4fc4f591c3c4f00182f54ea76f631710161c3baeb0fc0d3541b8d4bf71930fd72a309ce8c0006a7d4cf223e4880b40f89f6d186407b5e800a2535f054f900096b05ea9d4fa9862ebfc40234b32fa, 0x4e513c004d84b582f54ea7d4cdec62ebfc405875108d9edaae754f9d7a8b6e60e57fe5402602dba68c02c85f0c0f5573ae65cb75e27ce7dad63c72800ba6129c09fbaf55e1a4b41d9b6ded8b1f6516b273800c17aa753ea6, 0x89e114004d8c17aa753ea66f78346fe9718baff1008d1cbb262793e7ff22016ecb0ccc7abfed58330feb20e500042ec1961d75a8b69a3282ec1b13e2825b8a5c1a6adaa00036c1782e0033a10b60b75dbe317da60021cc32, 0x68c432ff90c0018af16070001a9f53038ad84f886d7fd379b58f32464a1c00f5cf9723bcb885974b3029384250cac0235b008820e9e842000dcc418830005870e8dab6960eebd9a1ca00062ebf1c0116159081ac39510eaa, 0xd4fa99a334751f5a9f0af551e00354ea7d4c0e08687703c1e261cb90b330293a865610d08643f693696d252241b31486000ce96851257a41b3161f800ce9aa486961c3a52573d83938326313498c1651a0e2d51967c3845d, 0x4b5aa706ea7d4c0e1d8baa0844317a85b87d2e756c7c07c0f368b96038e580066d11aeab54ea7d4c0e34f8c39ec4373a002da20f9e3ead8312e42ccc050c0961a43f692be147d9d683b36dbb2563f6cae1dae662bd4006a9, 0x18bafcb0ebac3e23736d7f5851833a002da20f9e3ead45a8d25cb835ea7e35e18f6c8e1f62ed631d75d72b1ca46bd40008d762bd57a8000b60f25cbc7d5b18000620584e7e1f14987e0034f8c390a3949f6c918bafc46e0b, 0xc3e2364e6bc3f0ec48610c0004fa5c878c41a89c0ea7c3f5fe4e6bcb1c84a62cd800188351381d4f8349f161c3baeb0f98f6c8e1dc5ec5b233146498e3801b9c1b914d527000620d44e0754ea7c1ba5f4f8c390a3949f6c9, 0xd220680d00011a38022e9fd9230e4293ec403967b0d687f87dcb0c5d7e5870eebad4554354ea76f72b5c0af58c010821000aa1aa41c6201ca4f86188d03d2e66c10cba610971ba67a01080013ec403965c878d53a9f4b8c3, 0xd4faa0e0e09d52e25c0b8a4d42c9cd0564532b5c138560005dc701ac0743b3a10ccda00b6881f4692e67c2b0a4f6702c8420004fb01e74d4faa5cd38525a30c4683d0f0f1f56d33ae5116ad1f0a44ec5016c531c43000606, 0x218002070e6d7f0f20e845d2e070f9b8508a002070e6d7f0f20ee97d527e01f38cda20782280008ba7c61842c462d27c0420001174f8c31c1882428e59ec3589f6c921a3175f961c3baeb5161f11ae5a1f842719a9ab2212, 0xba6def5310b05b3e5180590bef5573ae6c420aec7de09ce430006a41a634c006c97f429c5dc832cd038736bf1c188046c887911f09f43208a358864f4b68542e990c0012209f08d21035b05d12d5243086000d7faaee66bd, 0xcda9e0228001c02375f84214e2ec734832cc43110eaa2802b1e447c08a42305ea9d4f8841f6a6039b440f04200029c5dc832cd038736bf1c1880b0e1dd44235fd6c92197309f3ff21c4206b60b4b53d3548d31a854353dd7, 0x9ae166b15305b01317610c000586da3053a106765898da87040057fda39bc7c8bb14fa981c161c3ba88f641f8feb50865b4216c164fd83baf27aa5ed86bc1cecae4381ad599a31564b70c86000246f426b8d40b2fdc86000, 0xc3b394698d4a9a166eba024601d80e45c78cb6171800cdb5ff6b58fbc096d180000b3a9f5301ebf6f196c202001aa74bea22c2e28e16a7d4c5134feaa1cc8852b14079078c5d8a71589c80e01e08bb46bf83e218f3c3a9c1, 0x79eb8d7a9c1aff74f4de6d63c73d3c69c648c943c676d97ac62e5cfceebb096a37608b612e6c501696c42cb19225c4058002c274365877da2704e0800ce8c7abfb053a12f0332f5001aab4fa2114faa753b7b1c188710161, 0xdb19c9a732464b720e08006e41b1cc6a16e057db50e16d2558aad8d2ac000706a9d4e1bb5522114f881e82e32a103571800cda73c3c6b18404b52e000d53a5ce16a7d4c3831037e288235e46aad3e8845d8a76f65875d61f, 0x71a5c211b91c188706e202c3a8b0f8c12103585fb7e0dce05c5386288430d69c90164dcf64ce8feb516725cafeb8eda3053832783b01c0ef18a0fa96218002bf961d44234ab3053a07064f54b0cd0343bd8f6819cf37c1f, 0x766f2354ea7d4da5c706202c2df8a238b38470736b1e4f01e365c5c886260e080014e38310ea7c405870ed7fb68f40698d4a9b75dfb85940545a26b640397836b1c1001a7f550e64429584694079078c7c8bb14faa753ea6, 0x31ef42ae0d4ce9696eb8784b163ce0800d52398a069fd548852b6973730f0d6c7f59d05046bc814fa9dbd8e0c405870eea2382325c5b8a59bb22bfdb431ef42ae0d31a95373a5a591d75c3c2303820007343c3926b52b414, 0x59b65ed1b81714e1949cad19202d7c28f0160033a0bb14f65912346b3ad0766db764aae6e8a372e320101000d52398a069fd548852b6973730f0d6c7f59d05046bc8d4f834706202c38775d6a2382e01c338759bb22bfdb4, 0xafe02c3b81e0f1696912cda6e02c000e0c415feda08d14ef3ce49add3faa8732214ac501e40bbd53a9f53038c4202c2d873a2d135b20984e552cd2ed401600354aced4edef4b9b91c188706e202c38775d6a2ce80090134e, 0xd91661a734168f7e45898b8601cc000e6d53a9f53038d2e108dc88d443a7f551e3280959e410c878ece1d41435b5b23fad459c70405e6d63db200f6cb59b10e9b89701600354ace35ba7f550e644295846940791a9f53038, 0xc405870eebad44235c0b8a95a9ac64b7e2889e039bd1909b2c9b9663d93d6440d32a182ae9c346e352e910787440cc49a241620018f0f91cc3831008d2544fab6073d8e35858ecbb687c8398002c33e76914916200336878, 0x682d1d6456ab6cc9192b11cef71ede90c34a704f1800d4b5f0e0800d49a85841a5001a9350b0b21800073697085aa4dc88d59c2c45facdd8fb2058800085aa5676255a8c7b3680b1f23985d8a7d4fa981c37bd2e6e470621, 0xd4fa981c6970846e470621c405870eea211a78f638c12103585fb7e0dce28a22783841cde8c94d9648c9b9663d947e443a27aa34c6a60a5cefde6bcb80bdaaf564bb6e2a4ea5a241261780031ece99db36ea70f1b22cc34e, 0x6f638310e0dd2e10b10161d75a8b0fe6d63d9d33b0b10bcd25a7a24b28d0716870bf57f1a31a5b6d7fd92311cef710861c158ce05c526b384b6dc8a2671c84906a060e6178006a59d81cc000b163d9b4058f91cc2ec53ea9, 0xc5b8bf188f91f2003195f31f200070620d442343b9fbd8ee045f8b10017c703dee69f7ada4d7fbe00273a676af565362b41c5b95038652bf401efe346c756daffe47648d5f5c677baf92998eb9ca193803800d53a9f53038, 0xb6f7d992b1f69d71947800c0f5ff54ea76f77bb4b9b9018efef5df1be0025a4b4f00e2c737da3b2f9d5a3347bfa1c3168f9b667c98fb241eb70101672460d7ed7dd767c97000333ce68c0005cab4ec4101000cef6f8f9000, 0xb2ec2da0df9b296cc3867563f9dc7cb241ead7b392e3b5f0399bda0b86c4185800baee5843885b6578593c0e001035e79aa246fddcb000b6ec958fe70ce56fee22e3c5b6b0385fcbfed5d98dd76160019de735c6001a3347, 0xd8e35a2280063f03ad7c0e00163f6b443001082d7b1fb596fd98da0b87b361000014f880b0e1d67e3f6d606e63f036db88768307e1000067f6b98fdb768ecdeceda0b86c420f80068cd1efb41d000c9192dc883200046a8f, 0xcdf5fe22d9768f662dbb2563f9c230583baec758adcadb2cf2d6445000c7dafc60b4f72adeecd8c0001afb57b956658ac600019bebf8e614e38310161d7587c46b4e6bd067386725c7076105d772c42e21c0eb5817c3951f, 0xb58e5a8f85f93c00222da4b2b9bebf8e614e38310161c3a2346a420b0642dabd1fb40359ab6c78861da1000011ac764e34e83307738420b3acd366dc38400018ed9768f6dd92b1f62b9c3396d94616b24e000b2b8ca48800, 0x6c92f00005eafe02c730a7d53a9dbde970846e4706202c3aeb0f8b1cdec2e22d95923692105d76af27ad05ff63a1c2cec9f88a0031763093e002bfdd72179bc706202c3aeb0f88d68ed5adbc4364ac7c3b670ce5b1d180d6, 0x9b15e2913410f16df63b1f5724206b0bfb9795e8fb8645434ea6dad6516b0a84949005c673800d4fa981c0e0c43880b0ea211bb15b1bffb221e36390817f95dc56adc15730e1537502ad66c0007fe0adff800ce9b5a21ec5, 0x14e2ec7300b0bd5fd2e445ce939eeb8d49d943a10224b46d3805800a3e35b63cf5d5638310d0ed8affe93bb30981e2c8d0e000c169151f0f035b63d0e001b2ce84ec0019d2bf8e617629f4bea937383470620d4423485cbc, 0xcde0082f42069d0660ee70b3ad0766db7b86c7d98daeb58cd19dd950bc00368e6fb2f271a3d95b376df66b2563f72b6ce706796b210000ce8892d1b4e0bc00303deed2e026f85f1bd6efc06042d526e7538e0c405870e88d, 0xbfa1c273800afe178468e0c4058676697d526e753e1dd75aaa22cbc0f0423506572811140008d0f1b1f119bccae1b8754bc001aab4fe97d526e4706202c3a8a91591d8a259b1bb35d82fce138a88a0025e05ebae17800674, 0xa53251b89663d90d05e1069482f000697085aa4dc88dafe1783c0e0d4f2f084657c158835116117ee28e1281c479d26c364af55e367b41d9b786dbb1463f39ecb41d6ab6dacab3b6bf6b2e4b289b0001a735db6d245a349f, 0x11a2f2cc5a5b4948ac8b4168eb21a710cd8a25ab559b6c6f44d292a382bb1669c27142f00057f0bc234706202c33b34b842d526e753e0dd452f03c1081ac2ff2bd1f714e1b56e23c1470aa6a8156b362ebae59f3aac956ac, 0x15ff4b842d526e470621d4f880b088dce93b02f44517886ccea2d4807b2cc5a5b4948ac8b41219b144b5f9ad566dffbd17fa8f8d292aa2f30284859178000704bc0f04232b9ec0019d2bfe97085aa4dcea71c1880b0ea2, 0x1c1880b0ebac3e236ebb9621710c3905fd8f47c6b40e0016ded7b41b7f6760731d66f681ff800b30d1da0da4afe23737ed1b2ed39af419b7f9c18fe725c703ad7b37b87681882c80002c4f6623162000700b10ee3a72b9ec, 0x64ac7ed3e706739cad623088a0007061fc405875d22d5919bebfc0eb2ed1edbb25ce1182c1dd763b082070001c187f10161d748b56466fafe235a735e833077386725c6ffd8fdbfb5903998dc3b40c5607000c4650116d7f, 0x93800248d95833077385c763f6fe4f870bfed5eebb316696b222800cdf5fc706202c3aeb0fa2dc46c2ca040eb2b24622b4e833077385c763f6fe4f870bfed5eebb316696b2070001c187f10161d74b2337d9768f27adbc9c, 0x354a0439000b876818acbc0019becbb47b6ec9738460b0775d8ec208c00016466fafe236cac4569d65da3b56b6ec958fe70ce48c2d649cbaee5a2187263af20de11b354a064f000b2ed1edbb25ce0c7f39230b592719cda7, 0xdec2dd8bbe1da1bc0039877cef80008710b07ef0dd7b64c9d858006de1bc378001c02372b9bc2108a21c6c7d809e964000cdf5fc46ac861727a3034e6bd0660ee70ce4b8dffb1fb7f6b25e331baee5a2187263af20de11b, 0xd8e3ae4f0001c02345a03ed8f95c8441f001449640d61680fb63bff00144a778d6187aae25ac800038046e550b7b1f2b9083d8002cc347683692bf8e011a86ccea2d3d99bf68d97cead39af419b7f9c18fe77ce4b8ed7ac8, 0xc3e236bf8bc1630383921b33a1bf631ec7ff6d085b053a1222c1dd70cc5998eb1cb1e26016de283f27b6a3a61822fe3ab8118691a7da429b0d3ad1c200de0020cc1db5d6758fb41b6f360000e0c405870e88dcae6f08406e, 0x3d8002c1dd7672c5f16d943c60018f674ced9b74bea9373ae846878d9078ecc34e59ad1dc55b6384c9192b11cef9e74f63cb596bc42b3f178fdcce8bc0002159fb9617800354ea7d4cdef4b84237238310e0dc405875d6a2, 0xb5affc0066dcdcc907adb668f6dd8fdaeb58c618c00063d9d33b246648e5b3be79cf49180031ece99db36b2464ac473be79b8f9ed9d67dba6d7762e7f72c001a769bb6cd19a3a8fad57f673ecd0e1b16e51ec48c001ae1e3, 0xa7bb1312c340de00336e6e63daa753ea6d2f880b0e1d11af208d9302925a5c58c9384df940a46b4a8920cc1d56ba6edb4ec88af19546ab5a935e95af86300018f674ced9b5a72466319ddff9df64ac46e3dac67491800677, 0x69e2f16725c00e2d32a8b1add65c8634668e3e6fe8701620011231e16365da3347bfb7d03862d17800354ea7d4c0e34b84237238310e202c3a8b0f88d0dec785e318d5b88f056c71ac2fdc51c2502b9d234b8b4a89149ab5, 0xbe17c6f5dee77e03021697d53a9cdcb7b0161bda4b4f1782c736b1ece99daca341c5a1c2fd5fc68d6daffb2464ac473be79b89a799d5d3b5f6b1abb3fbae02c00009c0f7c2f8dee77e032f5842d2faa4dcea76f602c37b49, 0x39f9d33b06f69291940878b30d05a3d6ab6cc9192b11cef71edeaa7218a90d28b10de0018f674ced9b5a75946838b4385fabf81bda32a4b6cc9188e77b88a9c860b10de00352d65162003526a10d8c2184dfe0de00004e07, 0xce166165c602bb2198418b21cc200010d1def01840006e0574ae8006e7a903586b001a968c2ce000b543c5a454e4316759868ea9c00674b6cc96dbb41b36972b52ce000a90d28b14b8000de6c7c462f00034e71823736b1e, 0x6e24316706f001a96abace001a857faa7000e7ab6a400015fda70e0c405875d61dd45a9b5438195a4202161f11aa9c2f40eb2e16c3934668eb1c53a40d8d7f6cc5b759c8f83b0710d6c22d1a3e00165da3db763f72f37b25, 0x73588704e20d45543536a8702c00b0eba45387dc62120ace15c501771c06ab226ac1787656b82be37c084607bd6026f73bf0846dc46b4e0df5fc5e23e69201c3b85b03b68ecb876076d19a3ac7b3d7f5203560e0a9d798f9, 0x5aa1e003da50e4002bfa3e1c1880b0ebac3e236cbb4f83217a0705b03a1c90d8a733bb19d8c38480d06ce83b5eab2039000b316defb076978a3acea40024900006a5aac9000034668f076feb490e17d316a3e00002c060e0, 0x39e891a4c19d91a6f63a819d839b118b4d82f209816678c30f55c299724f8048000de02c060e073588704e20d45543536a8702c00b0eba45387dc62120ace15c501771c06af8df0c1642303deb0137b9df84236e2345e072, 0x58e000b0e2048000300abf9fc2f00002a8150a4390007db2203780004e0a0210000160a01400058002c0000c1c1880b0e1dd4587f03bbfbe17c446deebd60242100b7355402b60b70ae33531b7211aa1c50170de1cb36b1e, 0x4d584179af55fed458c00978000184220630003133080017baf7a995fe00005a995320034d6b2c3b87b106a227389b10b00aa04eb535eed5061dc4af5000bcf5a2f3001acd7980059182567000d4fa981c2c0590001206ba, 0x1aa5cd518001874b0e20a1c001ceb7ea12001ffc9e289360006a6d4faa5cd49e00107e0eb8784000353ea973507c0041d700e000060dd52e6a0e8007ff03a0700063cf46446cb29344a07000c40ffc0069a58ee1567300, 0xd42578af000a9727eab00001afc9f900001a4b096000a978b6a680000a0343854b000b1c61914701081354d8a1349e9bcaf10a90aeb53d2249080050e224448002409654f40041d95f2bc0006612d4969b800a1d46064d27, 0x18230256ec2d5b80056ed23a3f0ad6e001a4f48614adc0005a256ada0000694228400006ec4aca002d4d5763d6aad411c70ae6b4bea935f568006b2c3b87b106a2b52c7ad55a82d05225d931c4d886a8389d4daa2ab800, 0x73d5d2b90001013694edcbba07641fabc5c1384090687e6af0003727e6fcc0036f6e01a034000d48b81700006de0fc1f8000db5bb0dd6e000dbdb856ec355b80056ed21a4f0cd6e0015bb02608c315b80056ed23a3f0bd6e, 0xaca50aa6d56923acb0ee1ec4057a5dea2adce17136217c5872a86a6d51ac1c49965795d1705d0af831026bac578001b784d09a000028c418800347e081883100020453b41451a3186b5f000609aca50ab952e9e686aba000, 0xb97742d1b2fb9ccb98fdebbdd7cc0059cafda66e2607bd6001a5342b71710005d0b97536575d1b42c81956cdb0768c005eebdec86d0800afd8e2ce0006de0bc178007c0ac0ba0b41595da423da33a86e6d3f22590d20502a, 0xc40579f912c7c05d35139a05faa5d63ebd4e3127bd7cba0b82f98925fce9ddc5300c12c50caac55d2c2e73284320035337baca50a82d2eae68650c8007c05d0cbb5e1092c658800d2c21042000b1b7cef9800b39a66bf54d, 0x258fcaa6d56923acb0ee1ec4057aad2b02e846c980b41595da423da33a86e1a40aadb36a6382aaca50a5d949290af1cd02f432eb1f58c41395f2cc5f36a760a2e341205a69ff2692040026d40a055594a10b4561536ab491, 0x98f0d20502aaca50aa6d56923880af61f7340bf54bac7d7a9c6209c125a9a7bd7c74eee01c2feb9774041530cf01833e219578d4d935b7578002c067fbc59f443d87bb4d495e0007e44b1ae9ff9948640036f104208003e0, 0xc3d880af598b6e55cb28120d0769d6315188f7abe07eb967680036f7321f83f0006e4f79ef00000a4fc9f800c09a449f93f0018835106ed4faa354b81734b01802278b80033b3e05605d05a0acaed211ed19d436fc8964da, 0x292523516ba5795b9c2e265818858061caa1827530b2d51173583891004b4cb1da132fae01892548e9ddc5966ba20e58102000fc88d92c2602d21a40aadb36a6393f7c0ac0ba0acaed211ed19d4360aab2942a9b55a48e1d, 0x2bd5689811b1690d20502aaca50a5d949290ac1f0174ada2b2bb4da90931d0d99d7b4409f15f305f5f1d60c42040008112c7e5536ab491d658770f6202bd569f02b02e846c980b41595da4222d7b50d20556d9b531c154bb, 0x444001693c48ff280a113f2b2e8a9906a348000068ae15c00347e06d242b8d243b15c000029a33460034960634668c0000515a2b40068fc0c2b4568005a4f109f959a64768003702b2564003f2259536ab491d658770f620, 0x318419b3ec80b53a0d2000d355375961dd7430cd205b8282af03df10197c2f7106692d0552419b4b84adbcbc34800006a3e548002ab491d658770f6205a4f10d215e3b51f856a227434c8341a40000151122200181b48a22, 0x2bd4c8340123b4692d4b1eb556a18e876318471c2b9a263a5f54d3935e690003c45a5536ab491d658770f6202bd4c8340123b44b1f0174d7430f0511b35b1f87d8ad3462ba1dcf105513b4d183910692148abd82032f8599, 0x119142575d1636cfd955e4a3c002e85cbd5630f596bad2faa7136a7aba0af5359c60d5f816e99c5363cd33139632b9a4da1962002e5dd165c8e55e4b1000e7a8f2bc000a7682d42462768003c45a5536ab491d658770f620, 0xa3daa71304c057646c1590afcd26915f9000e68172c0b220b28f000ba1535704b10ac0ba8f049b055f9a4b41b312c4005d0b97aac61eb2c3b87b106a2d74e6aa805605ce1560621d4c12416609d5012ec68b271363c96b13, 0x376003496083766ec002d2789aac61d4daad2475961dc3d880af3f2258692ab9301690ca63cbbab0eae1a1a3290524a102a3b52c6fcdfb0920ac2b626348002e85cbd8b636fd328b9d2b98a5fb0019b762d8fb1ad92fd000, 0xd2ce65cf691c0c0e5ca05772085d0c21ab9e0e40036f0f41e8003f2259536ab491d658770f6202bd5689811b1690d2055652852eca4948560f80ba102443464d24c79086ee6d1a345b3dced3ab0d17cc49402204000029bb, 0xb97acb0ee1ec41a8b5d385c4d886a8609d4c2cb5403d7139bc0092d1ea1d6e745064c6cc005d0b974670ee1ec41a8b5d0920f40ae04385c4cb0310d50a3d825c66a60f02cb5466f826e047a8a40732ba1ad42366690006a5, 0xd4f8841f6a60560050c0387641d1a9859b23641aeb64994f950921a001536ab491d658770f6202bd3def9afe0d08842dbf27c05d24221b348ec82c9b3735aa75383e0021d2332186a7646c8364348002cfd9e34a860005d0, 0xd4e0fb53591b200e10c9b3000fcaa6d56923acb0ee1ec40578964bb0b62d21a40a055594a12b07c05d28ccc7ab06ee6d1a39ee76af99a4435aa5cd056366125d39a4000bf9f912ca3331e6d558a9b55a48e202bd2ec2de1f, 0xa9b55a48ea707da981c21a432d6da9d9872800362d8d43286400591b208650d0007c0ac0ba0b41595da423da33a86e6d3f22592ec2dc348140aab2942a9b55a48cf7af81a2e5df35fd4c02cba71242583d3f13b2e15cd6a9, 0x1692ee1a1482930288105b9d0692b6cda98e4fcd9b94d535402b6a609baa01eeb0712004402d932c1c4b2bb20b00eaba0710018770f61fc40f79f99222c5739d9000c08588b1000d52b8557d742ca0003896562af7838800, 0x25a8118607e0001fae5a0497c08918ea99e61042080073208811000ce9a14d980000a690d2000d23a51429a4000fc8964c7a726ecb2800b52c783bdaab50c76d5902001536ab491d658770f6202bcfc8966a2c3f5688d930]
private def sub_c_0_3 : List Nat := [0xaca50aab491d658770f6202bcfc89661f0fd83753e210ad84f533e6c220e010219b96810ec2315fd3ce980b83f31183f0006e0bb8fc80001a014ec1d8001a57491fc3b07e6709d8000dbc10020001aa6ba39a0ac0fdc2dcb, 0x923acb0ee1ec4057a5d85808216df0174c3f83753d5dc4215b53697070864fc87a040e9df30596b73890d0750f40002c0419b5536e5a043b12f8092fe4634c2798593f22e1d3c461258a508bfc34cd9d5e1f9001534cb02a, 0xd45aeb04ea9468e6aa82187c5a99a9ea8b20e243f1963f2002a6d56923696cc35d6a76443f000258fcaa6d56923acb0ee1ec40578a156597616020c0a05416df0174d45210ce87e0f5aa5c4d50d51a983d000258fcaa6d56, 0x45a7e706ea7c4215b53697070864fe3676b6270cb5b8434ff11623438484679c96d601019c5d0d0c8105c446082001b9840080002a6d569238770f6202bcfcb0febab6ef99a982043572d1a22a5787f00054dd658770f620, 0xd658770f6212364c25dd0579a588a35cb26cf9a5f1b43f2001b389cb710211607a001369f912c869594b2d19aec2b1111a48140a8a154daad2475961dc3d880af4bb0b66ce741027c05d30feba0b01043d1b557f3de7f012, 0xa9b55a48eb2c3b87b1015e2592eca4149cad0d2055652cb4652b04127e888a14e8d753de7f0120f47e51622a4307f1ef5cbb9c5cc3d000c3b87b106a2d748b1151fcba1746e723c47ae0d0c000ba1745979fc0018342b697, 0x3f20030ee1ec3f8835d1fc14cebdd2122434002e83f2a9b55a48eb2c3b87b1015e2592ec2de1f32c862dbdce6a63d50d66f0f0860006b2b965cd973deba2d940923d786860004da40828dd79f9001a9dbd87120446c983f2, 0x923acb0ee1ec40578964bb2905272b434815594b2d194ac106bb13f444690151420b6f80ba61fd4edef530384321e8622bf3f2f3604146125471d3afe0b34c03d0009b5acb0ee1ec41a88fcdcbba08610d5ce95c8f11eb83, 0x8141c6b2965a3295a6d13f444520a4ce8d441043d6a9735541c2ac07c5a9b543817126589694679a0e4ecae17bcd940915708200354b9a70b5d25f1d936172cec80025a588a35cb3b25cd861460001c48111b260fcaa6d56, 0x4440be7bd6e09b870a30002616a6abb1eb5047098b850f400038d4daad2475961dc3d880af3f22584088d93097795a1a142aca595110410d00be7bd6e09b87020800d658770f62020446df954daad244af12c2612ef2b434, 0x6ee334670000d9a90670cdb4c334003727de7e4003990a815000068133536ab491d658770f6202bcfc8966a2d755bb13621c395430484dd4c8a7546b0712200cb4cbafab74ec8000d1536ab491d658770f6202bc50ab2965, 0xc3b87b1015e7e587c6711b23b6a0a411caaae14178ce0001a04c8410e3536ab491d658770f6202bcfc89661fd7555e5d94928d0d311ec13b2e6817e97d5331cb2be1d4e6ecd18546cfa9acc9f9070708d5207d613fce02de, 0x788e6b4bea9d4edeca319a3b20490c2695892b0ec800a968610c000b52c7ad45aab08c7703d9969a81c7ca1800181da55ecbdad4903800aab45d111d9000f1300be02e91647bc843340011919a70651800068a9b55a48eb2, 0x18419a08dcbec8f40040a0549a48242b478002a6d569236650cd87afed29afd8343400103b4dd3360dae35fbca8640012c7e5536ab491d658770f6202bc1e838be02e9a8b0f91b23b6a6d55a8290470b431da56e16d5e01, 0x479a68c1a3d857252dc0abd9b81ef723c000f80ec92c7e5536ab491d658770f6202bc1ea5d9482920490d6c10e30d2b2965a335d8ba0acaae888a10ce0830292b4da7583127f22d9086d5f589c05460da542b20881ef85ee, 0xcaad7762a85000fc89643428559605165a328892b4f79b4311d623d001acb0ee1ec404b1f954daad244af07a3b32eca4948aae338208717c05d35d012435b061a142aca0aa05165a32888565764ad369d60c49fc8b6421b5, 0x2928f11ee23d82869b2a85d3561ebf44e432d52c1b45807170d50b23f332f0489cc1b8842b2a37c21040012c7e5536ab491d658770f6202bc1e8eccbb2905243884119d55d1e23dd82868c1b42b06d52ce58dd32d7c060cd, 0x907051a81d90003388a6aad3e88614b5018bafe41c4f56188e3f1d90012524422d19c00134be02e9805e22c49581e8002d257ef80ba2695252b038800a9b55a48eb2c3b87b1015e7e44b30feba0e21043d0ce3b355e5d948, 0x2bcfc9f01744d31383887a8e53dcac8120d0766d490263c632d55a863a764001d9438678f023d3b20011ea1b14e6761c23d0008f214e9f186fa6424385606913953947a0005d8e6829a7c61c844780006769f2287645d8e6, 0x6928f6ab491c41a8a9957d445a9f10cf76f60bc7b94249a948e0b81548d756cc7e79522c1e2dd00188f56e0a868b640069a430efda160750a0009f92b9848f4000052564ac00604d244ac95800083536ab491d658770f620, 0x58a8882b6a9d4eded29bc38b23de423940007674d342c0f7baf8b65a9ad26dbb25d37660c1809be04b1f9556923acb0ee1ec405780923d50a105f01745bb805e2565958b65658df0ad89f54be105e889e547e07ce500054d, 0x9deec80013e4430a63e8c375e001e34b8187aad6a2f88754adb8b71001536ab491d658770f6202bcfc89615947ae900054d3b3a68c1d56923acb0ee1ec40579f912c7c05d1b281268581ef8809bdcd25ca2bf5a46ee564c2, 0xd8205c0012326f0e1f78007bdb1c733e58751b495137852f94006c716988f0ee9f1873bf6bd6650246df2800d8e2d3118e64e44c21c566246ebe36e9f1873bdef000d8e2d3118e639ea0573b714e44c21c12375f1b74f8c3, 0xaa1aa71093e442ebe148c37d30e10d82304b212d704463f256dbb056833bf2a949ce95e1100001c1880b0e1dd4587dc66a6d4faa304ea9714881cd056c16e156a81744969676078d8e39b118b4764f79f2bef75e46d40b71, 0xd5383470621c2784753e97071880b0ebac3efc43b8e9d6359109387716709c73e544d6d0859d0db560c331799f71f4b46d3b48d79f8800aa1aa753e97c40586d2cec0f0f94e138bac851358b7e1d4fc4003ef1c188351381, 0xfbdd3550d5383470621c278474be9bc40587118b4440fc58f6c8449696763b2d623a9bf3f34f08800031e4482d311961c3ba89f9bd591db5eb66da7e60008d9496e2fcc006a7c405870fd64764e2ce13b20002d311d50, 0x1c1880b0eba44d84b118b444195694272260f553bbb2582b52a3c9a27c8800047f9e3400aebb200184b0eda59d874940ec1acf35f55a200018491f419b6da6c70620d442340bd50d53a9dbda5343e94926b83d8e39910017, 0x12024000695c11a4a99cc33746e8003d5934b989513e2ad305f9800a5159c985b4934fc40031ed51a9861eab5aeb5ac1dd75d8b056a02d6bc252e63b25a8001cc405764001be31750ebc9834bf392b500006605730560800, 0xbc2c159433ba635d6d793e1a821d83bbe0f61ec002875e54bdf880063c358706202c2fc5f991b260599409ba27ca85514acbaec1c5d9b5586b9415cbf50edf2f08257f96d476b280f6ef9508001c0401aa890776ff000373, 0x2c24f9be307d8aff150800c1a38310e202c3ae913391d51a985f8d6c256d98f2d4542ac0d6a8156b662d2341b7ec7ee40ed0f642d515310f600310161baefc43db7ca627403307b0004f815b076f8002ebb5ec405870eb7c, 0x47d066db69b1c1880b0e1dd75a8b0f88d02e4206b0aac16e074bea9d502ff06e216f7a9b09a5343e9341c383c23ac6b2212352e1dc58c9384df9c72267228803dd96b4b3b0e928156bb2973d685434c660eab02e00070620, 0xa9b8775d0fb15a888d18ce8761c855df0c0f7c406106bdc4215234169296adbd9883205e5e220000a174d54dc3baeb11a2d5b25024a0721577c303df101841af7108548d05a4a5ab6f6620c8179781ec0000d02e05c00612, 0xc1ba9c2b6a66fe0e16a000d34a328cad257f2b162856d53a9f530386f6a16a6d569238770f620d4587f5d5eebdf81d03b4bbeeb1b58381184b4535b9144c93f110ced3faaa1d2a1000b495fbe02e91647bc8447c00142e9a, 0x5ea85a0b491602c00069a58a15b54ea76f7a5f5d5b7b30f0f6164477c2c1f998c7948d058000d355370ee1ec41a8b5d0780ed9b50d23462b45ee205bbe1235633f300183497e1dc3d883516a76f7ac1c08c9160b51df000, 0x3737c2f880c01366129408703a7f550bf8750200048445af2a3e83e8100034d2c50adaa753b7ba9b55a48e1dc3d883513f3694d44615eebdfac1a5ac6bef014005f0be2030048bf4a4e05f98005a4afe561bbd355351ecc2, 0x3e0fb54a3e000e52a69d9d3460c20d56923acb0ee1ec40579f912c7c05d0622bf5a46ee562c51bf89f1423e160564344050e50ed50c086822c00069a5a4afe562c50adaa753b7bd2ea16a6e1dc3d88351519518a85a8b49, 0xa9a1c91b4345428fae5deec0f711902360002d0d6c1486922477a6c8d0a84002850e4b674d54da326909feda8fc2d0d6ab08290d34f8ce90829ccea3ebdd81ee232046d72d4e8ef4d92061a92046c002a6b410f8d25cfd98, 0xc40579f912c7c05d35d2a19ef1647bc941577c303df1bdcd05a4addb6fa6d92aa1000a174d54daad2470ee1ec40579f0174d45ae9e219a95945d65856d53a9dbdbf369571055d99640b84675cba388dd5080050a6b45a69a, 0x160a842080050ba69f912c7c05d2a6e1dd751f85a1ad5608d950868795022e20ab6403b8675cb4423dd1b8ac53a9b240d052415961baa1001a6aa6df0c0f7c4065ee210d05a4e0bb31aa41f408000a174d54daad2470ee1e, 0xbdc238551007aaf29e4bad682d264686811e1aacc31e5bb6358ea36000dbc4788f001a59cc88e11c001ffea2728001436b25420030ee1e50c00006a8616000006ece0f6002a6eb22e8f80963f20827674d183728e903da20, 0x1844035844f9e1b042dc1e5ba0005a03c83d13c004fe3b4e900069aa9b7c30380cbdcd05a4df62002ba1dbcbacb0227f2dd000a174d54dc3b87b106a2d752323f4591ee5085a1ad5608da4a41a9082ade25f0c0f7c406408, 0xbdc421e53ad682d27058680d5899f082f46c00020eb246c4fc959595ba1ca1dc891ed0a51b000a9a8d91eb0a0d555a4890c2564fd42e9ac3b87b106a2d74b76e23426a22ad90599bef7bc675cb1ee451e5ba4c0359641c3b, 0x22001b98520a400302692022044002851686b61a2b0d35536e23201dd72d4ea6c2e30de402dd74800349606336b74000053c278400285d34106a6eb2c3bae91b1759191f87b9421686b64441a91305055df0c0f7c406408, 0xd65875d25f0c0f7c406408bdc420803ca75ad05a4e0b0d01a9f081102200142c7e35a2d34d54daad24408c08694d09a8df7bdcd2c08800083230a154dd658770f620d4587de53ad1320bc3509c70b886fb157022e26be852, 0x272e142900050ba6820d4d46c4a89f3849191fa2c9421686b55841a8692247b27287248c08a3ebdd81ee2320b96a7536171900b7451c370220011b12a082e124614250b1f85a41a9126b61a27227c3da1c9e12471674d54d, 0x9028f8002f550a2d020e9a2f9230a11ad8689ca0d0f6912ac07bc59a9bacb0ee1ec3f8802946da328d893125bdce15a0b497356635483e794eb43406a7c2148001577df2111b000187aae1e44b39255c0012a27d0f236925, 0xa400020d4dd658770f69a50a044be48c8fc5085a1ad8681491f607bdcd05a4987749662b7626c4207f0e4b675a14408800735aa6a6b416936601f3ca75a1a01786a7c2e90000b435b0d2a6dc46403bae5a9d4d90dc902dd, 0x61f72cd82ae86faa5cdc8d4e115658800b52c7ad55a863b6af05c8d1d52340039aaa182dc2b8c1d304e46800b52c7ad55a863a409b389c7b9140003727b8f700041a8482cdd20004983de2ce01788b128523e00181349124, 0xa01478daab0870408d23ca7441a035532748002448f67df2109513e875478006ab87855cd75000016a58f5a8b55401cd05670a6b8d7000d2faa4d7d00001230a154dc3b8785a0b320514258bcab6e2665b000b52c7ad45aa, 0x9123d87f2728730f0629b6a600009c17b0a52323f4591ee509d216cb972d85a2b08343d87f157a3ce900054db5240a2831e7956aad409961f6de5b000c085b0b60002f72311f1421ef1663f052271536533a49123d87f4b6, 0x7492d9c217527e4ae9843b9123d87f42974800082072a60001d254dc3b87a4647e1ee5092623e9104a89f5302051425b3cab96264b8d5ab6f29a121b09123fa1bcb14f32d8006914f29e4000b8147206ad0001686b60d434, 0x15365b5a963d6aad431d8a040b0ee1ea64f604cbe10ad23428ba27b0002a6bd8318145b28567c2f60005a963d6aad431d205ac8ac8120d0632b30000d4c29d24b60016a48131e7b96aad431d74800020eb2022e9008800, 0xb572dab323d7b15d0c6365b6ec3ee5d849415f4d76a755cdef534a6ae28549a9209770d21b8ca1940030269126a4d40000634946700bc458951ec2000acdacaa684196d1408161dc3c26417d6ec4d8870e48dafa145d1574, 0x47b2d85047f0d4f2cbab84d345f039220810d0865000d23a3f03692426280ccc3314000020811194a1756e0a5b250ab2c8627e4ae63811000044208ca285596433842ea5ee980ca000106a6eb25b36a48145063d6aad431d, 0xb6ec7ee5a6c53b50808800a9ad2ae2342b332dd902afb9750936220001028153da1f691c823c127014a36a3627c84c00041a9baca5b566a64664000ad44468e1db842ea328bdd3019400056a223470eeb284115dacaa6959, 0x46c0035961dc3c888d18cab52c7ad55a82d0881cd131d2faa663d3935e6bc00620d4589b10d50713a9b5422000068d1111b26131c650000835375901115a888d1c3baca32a501991686b5584c74e484f4d220c0f7b9a0b49, 0xc41a8a1da3698e2b700bc435c519e352a5fc04834638ba5796cc96789a42d53b3996500c64c5c46c0035961dc3c4c2d4b1eb556a0b4131440f040001108250ab29af90ce10ba93f2568d8982852f74c15780098f4e48d9ae, 0x1ec3fa44c4b40a0035961dc3d6a58f5aab505a11039ad53a9f53038d2ec76d5902783536abc340d4c295a5993f2814e16b171759102800d658770f011b52c7ad55a82d0881cd6a9d4edef4bb1db5652142e99204f0557d4d, 0xc3b8791039ad53a9dbde97b52c7ad55a863b6aea6e20d446b8a352b9e01a98501261d2c8001e19b47ae67236001acb0ee1e0236a58f5aab505a11039ad53a9f53038d2ec76d5a85782abd1b1e19b47ad029cd3a5ac55a45d, 0xc8d8353027d67e6af02f3ecbc0dd46e6a15d00006d8dd1b8003705e0bc00054d9773c03530a0241a1874b2000045e0841a9bacb0ee1eb5240942b1eb556a0a41684408168c9a44444fc0358405e8da595577d61a902800, 0x55e8148dc34d6587420ad91942d09fcb2d825210d699b38d52c1b42b0ed16a6d569228668c9a400c8dac261ec4195b0feba7d67e4179aaadce17136219ff873048164534f80b000d258200b016000bf6a6d569228668c9a4, 0x923a66ce0166a960da1587b10865a5da602c0034c811d64105e0a05236abd6c8ca8682d09fcb2291672c261dd8387b106561cd536ab491c3ec7b2aa1a6a8d940958368561d0cd7402c272bee215a8a8c64d3e02c00008bc1, 0xb9f30d40a0102c0034d6b2c3b87b106a2c3e49af735130f7c2f8a5a210425badcf001b16d335dae80034d54dc0f7c6f769b682d2592db7adc00008eb2082f050291b55eb64654341684fe59148c3b87b10149d8286aa6d56, 0x2713e241914bd80026193e4432127c21b3c10e2f600040a045e0aaf2370d0730b4194b6420d4daad2475961dc3d87f105193484fe59148cadb04a4a1a02da69a15f0be35bac188d6a8d7ef99621c509244d74caa0317ac6d, 0x6be044006b2c3bb050d365a9b55a48e1ec41a8b4d342be181ef8d6eb077b9aa357ae967b2a80c30edd6f9da7b1ed7aba00011da88b0ebac3a2cb04ea7192dedc59fb7065a8c4bd5be6001e26019b47ad625ecbda002f621c, 0x64968e59000a9b711902af000034f21e40003280b22227f2190280001b8946500001b8900b000083536ab491d658770f620022abde0a05236b64b30ca8682d07301698f5629c92b964520a4e56d8286af6e9aae8d0ab7583, 0x3df326f9da93326b98f3c1b50522fcd423602e2fdc862565665d5fc0002b4d1c36bf6001cda799877e4001da53a9b2a15f3000a16591da4d84c356d428fea76d1800a722d0d69da15a68e199da001a6ae5dd055f7c2f8d6e, 0x8205865205b467be76ce9a9bacb0ee1e169236d4999d538998f5aab502dcb42d416658d878e3a8509c1009c74a2cc006b2c3b8785a48dd536a58f5aa16f89820d4d1671a09b02074aab84e4271660000884102c32902da3, 0x3750a3403a74a5325e921244e16e739ad2faa4da01b000dc0a614c0018775d32b79c299d2800d658775d01b26ce9595bce14c06c005d0b97acb0ee1e26cb01802205065cee7136000f2dd114255c002fe5d0b96046649e4, 0xacc0600de01788b12a383a0012827bb842ea5ec7dbda48f2500d8000820440b0ca40a06e9cbc13331ff56811000046649e408205865205b467be76ce9a9bacb0ee1ec3f882fe5cb167175e0999835ab495959a641a9852ae, 0xd34a85ca54d7085f23ee9f1f68de8bd1c9d0b85d2dc4828fceb3000a1db05d280083eded65800332b2cda0000ad898cc8009183ec56c7d8345c471424242001e26011614540c2c4a8e2cc000111614543d841a9bac942cb6, 0x7e77b9a88580018d319bce0001eea68b3d342c28abc4c0351cda03379616965cb2aca485c247d46e3ef4f9592f832950b94acd4733685803cf38903b01c43462adc47e61600050e1a23440006c1a23440049e03c078004b2, 0xa3800059cb2d35595e26010755343d9217085d4be058958a4cda0580001ec1d3c4aca2ce591212b2e123e8fb9e1a7f4d17cc02a85ca54daad24458515a8e6d16583379616c2c30a21923acb5a6c6a9add2ae779d3fe0a2cc, 0x29f6b2510007fe540a80007fe536fe000d42534a68006e0548a9000a9a0cf4d2935972c9ca07b1614560d0f69122b636c327a5249f9cda4081a017935accd0ae24bd97528970ca2000902514a200143861566000e10bac84, 0xb182916eadc462b28e41a9130c8954a2a8f2697a858000f128a83a0b188f056ad15980516d65a3906a44c32255210918b39641ed150ad9244d5024da1eda6950d4d1606d14983394454a36bd2b9e1a01796d97b7f25f950, 0x728b1ea6d569221ee8a83a0b11fe5060a45b73356e237085d49f92b2b22b2424331766d6448ad9453df4d10c2f926a158ceb9f7c0060aa17f21c1d000a1c2aee78002f65d5c24891ec3fa14ca20000e858515c02f12b28b3, 0x870fa4a48000744fde0959a5452150858b5046c95975709536ab491d34525d2c874355d1a156eb06d7ca48007ff95a43800728b1c3dd158662b07b48915b0a67bcfe2188b64a5cfbe0030550bf90e524003ff292160002a1, 0x9870e88d91d815236d4033290ea695068bf8001ff91d23a001e0aa1a9a4aa64c942ccfbed4c8d054c7819bb4b501a0a452abf80018448d91a0001d3c15422c28ab8427e4acacd2a290162d411b2920625135036d0cf6d0e6, 0x6be474002a1a9a048345fc9e2521d2a1a0b17f40030a0d4c3afe000480c3987000346888568fb7b40e9e0aa1c3f5368a8186a06d923dfc8671548d91d81440ad45aa2d05211052a0661a1dd11d0000e9e0aa1c3f5368adfc, 0x3470cc733a590e5f2ba0186a06da36cc387030c951b59097f80021aa9b55a48a19b0f5fda135fb065f00017c2f7a68a4800074f0550d4daad2443d94990c2b5111a323ba694291b1410cefed2a290161d2c87ae8d2ab7583, 0x1416a542b1e03014ad45aa3745a18ea20b56b2f4c146bfc0001d3c1542e52a687b23a526430ad44468eff52a0241a2fe4f11416a58f5a8b545a18ea20b56b2d1923370647400148542162d4166236f04585157b43ec56a22, 0x5422c28a9480b16a08d8a0866399d2c872f95d123ec978e3161cdff0001ee431a34442b48e83a782a868adfebf85202c5a82370cdd2c872f95d00c0523757f800486445536954f10241a2fe5fc00068d110ad782a85ca515, 0x91328a14e9ab9ea4c065f0be2df48411d00180dbeb7d0000e1606030004741d3c15435343d8b0a2b2187d8ad44468eff5ffa557f0340a0b52a158f01848f6a2d5533d92314b40c3872880150337537f8001a34442b47dbc1, 0x665f219bad1ed2242dc6d7e6d46b35eebdf21d6634b9b165a9d343bfc0020fa4071721c002a10b0521d2c872f95d0be000074f0550ac7a9a1ee8a91dbfce10ba93f256564a4d2a290162ffda89fd733119401414ce428f6, 0x7a48a91b8689093c09517c4ad8580007b16029ccebda9255696ea3186b854004891df0930a0000a20ceff80033214428800166a14b311bd35594653c4c02f0550b94a9b55a488b0a2ae109f92b2b25265652a36816165a93, 0x161455672c560151d4a2f5bdcd458c009bfc000ccac558a001692bf1614540c292a8e4740003a782476b28b350b2c88d962bfd85856a22347092198e2074002a691dbff59459cb250a0e8b15fec29854b33c4c021ee8ac92, 0xbfa0011154d0f60cc17bd2c2c0001d11d964a14ddad21881eefe8a02437f4001218ff594908000746ed690c40f7455e0dfd030a4a99dfd000f0542cb2236280b14331c45f2124baacb7f6fe80023ba69692bf543536ab491, 0xc34269da4c93c93381d000c3388b0d000071a9b53ea97358640049e5518600041d72385c00240714e280024080b0140069aa9b55a48e07be17c404dee4a4d25a0a537036dd63325becd38865b6786929250000757fafee16, 0x95b87000619d7786c0041d70ce180028683a4befe800a9b55a4887b16145550ac772987c1d0c457eb48dd91dd357f965a9306751efeb842ea564a4a4a6a2d29a15eebdf015a5872beeb19c5381a4eb4535d09c2f861135f8, 0xd30b2c959757081ec58515188afd6911dd34a4ea3e22c0f7c6f71b9c49894c4872494ed03424a00146312e25000d4060deec4a0005851599279267624001460dc9b9001a6aa6d56922d45a5342bdd7bda5ac6bef8880050e, 0xc56624340727698ac00341a9ad25a887c58e9a89593faad24542e07add7c2f88a0312025244f0786c28860cd02fb1f3685e0b78ac0050e19a334000b0a2a3da44c6dc4e0028c2b95720028c0c1182002fecd8a12e52a6833, 0x36c7c6f762b00153549dfd9b142419e982565d5c207b0f8d25a08c13736df1231f57372f13e2b2f74c3173b4572001c207bd322ccbde3811f8b1e8a4746b41717000c0c8d51a800d55a7da81b67678b0003512565d5c25f1, 0xa28b9d83800d49a857e2fc00153549dfd58e0cc959757081ee8ae991665ee98350c70ed0478681118b1e8a4749f3df173075f0d8d86888000e7586b0d00090183b0700187583ba81b4c1c0024060f8b80036f11022000624, 0x2d56ad838004812d95c8004957f70fd4daad24549ab9c5622251627bde2fc44000a9aa4efeac74d40cc9593faad24458515110a16f75ef14181d03afc6962fda15c449f666fbb23686c1c4cbb48140aa368880017018ad9e, 0x60e0000c6243df2d80003a8417f5ca38658ee0135374596bcf0dd64d63871c1a4aa9a0cc959757081ec4469a0302ccbdca2a606db123b40d0c1d23ba8110000bab847b43ee4a3a80004ac9fcfe9ee282d4ab963d6a2d531d, 0xc0da3c2a92f6d4385b49606d6159c6b6e0aee3c92126bdc7cc9437970603c0780016145700bc4a8eed00003a8417f5ca38658ee0135374596bcf0dd64d63871c1a4aa9a0cc959757081ec5997b9454c25b3b40d0c1d23ba8, 0x526386e66ada6622000088a9ac1f4d293768a141d420bfae51c32c77009a9ba2cb5e786eb26b1c38e0d251757081ee8acfe8fef687d9302366e9244940ae3840051801e15c00696d4ae79ccb6f6e41b1cc6a1d49a4b0206d, 0xc58002d4b1eb516a91738f000dba3238d00002d8401a034001b70c66f20030f36e0003875436b000581b6b69000a1805b08026c1c00160590e21250002c38770f16000038464128001a981c2c01c2002a6d15110c1f4d285, 0x9122b651432c592ca64a0436b805155051710d46dd3a63da0df11fea70b9e955295fc36c000ad189536ab4911b6f3a7b90c1bc1ab1abb0b6b8c06d800016087180006e608410800d423786f000d4236c6d80045b88e420ac, 0xd23818cda1786c66c000b0a2aafd6911d95951c9d93dbdebf8006017882cdda4ac2764f6f79fe000c209e93d00002c9d93b000b39352c76d2dadbcb93034df49438d70a4ac9f9757081ec5851571e28311e0ab99ab4620f6, 0x6fa4a1250e06e8c1c6d9757081ecff2fe9fcf687da17d345ed23c9442e0004403a5e6e17082ce4d4b1dbe928494381ba3071b61edc21753fd1fc9593fa2a3ec56a4878eea27c17bd56a16592562c4ae87148233685c00692, 0x1cc388cdc82360ae95bdfba38bf8dabb0762e8c606300457c6e0b512fd7bc11000610088110001c23006000033210dd80000db0857f000332add5b80033211c238006de11c238003326dcdb8001100e979b85c20b39352c7, 0x59d841352c71c04a1ba24a60e36d0b8224bb3f88eac5d34088000b3369a692e8005e6e17082cea9a975efe9a50b2c9243a80446d01100070af7f4d1b708e2b47dbda59cbcf0826a58e381ba37d2564fcbac7f26046cb1433, 0x86c0ab0b43570ab396284d33b842855477a49a98c06a58f7ba78a0706e1540036e3320dc1b80073ce65b7b726e01b30286d0aae541bb76720da9b615f2966ff07501c1e9ab080370006642684d0000e979d4d0f6221c2b7d, 0xc2b210950db4bb7f74c29372930e36b866e86e45fdef0aa0034d0b0a2b42aa3a9370adad67318c217bd3508858ee4dbc8db00002d0f0880012c83d82250b230b14921468c51baddd340e979d4d161456430c457eb48ddc24, 0x45b456e660ad340e979d4d161806b2dffc5836e0d3d22469747b4890d10e6fee165270d66d39497b1b5c33741a22fee25f029600259285d340881d2f3a9a1ec585159185989811b2c52491b8a30ab805e2565849850620f6, 0xdca0315f00068d110ad71e280a58000441ec2a8b323b2182a8000440e979d4d0f74574d28596415711e0ab988b756a2a281248b114b9403115f9bb86636f0b2c50aa0025907b044a142aa2a9244d4b117124188ca06ad, 0x43c0009811b42f30f55a170003eded16626046e424c325485c002f3b52c7ad45aa63b6acdfdfd596e021061b58ee52b216a4d4dd358b83c386fc005a963d6a2d531d204bcdc2acec209a9638e06e852ca54f16141a8af9bf, 0x9b0979d2d09a7749c0c80093c0640c800c0da440c81900068d110ad1f61ec585150302cc8ea479406fc501302370cc7321e36ada8dd36c6a06fc000bb36b0e1b6000161454db05278fb261cb6a00059923bda42e6d829483, 0x50a2825969a1f6bcea6d569238055fc7f2cc4c08d962867298712ba848065c2e104913e0dbb7649000179b85c20b39352c736a2ef4d04756ebf9d8376762dd80037dd34302f8b5120b7b9bb0004457f565b80840b1efe019, 0x70108149ac772959236a174d4979ba4050ae0640047f444bcea6d56922065c2b7d59d841352c71c0de4940de6e892a78b076ec0de9db90032001b717a720001b3e1d8c84bcbd60d70baa5cd17a000a1a20376000888569a3, 0xf10655652431048d8db0015341d0220aa6fe592853462b471019aca31e12120032000068c718e0002a8ada9a0e8111bf96468d112851c466c7307b4902834d0fb7b4bcc585158fe598981629010915d40a1b606562dfd, 0x1666b88154d0f77f41983a7d74242a8689b19567bc20974ae5e08b6001865ceb7f0aa0028c0b70740005a5a963d6aad431db56df4110220003845b0220015343d83a04415456a223466fd42cb21400646dc7f26046e19819, 0x24840051807c0f8000a333636c001bb3472185b800033534585151696a48128535cc780c4b6b516a91b022bfa0cc1d0b67d74242ae160d13632ac2097537098ab916c0000c8b450af7c9fd151600611b5a963d6aa5b11d, 0xa9b3ce5eb0a0d40483430e2620003dc82a9b55a488b05e6485c2b7d6d6b3b0826a58eda5bc9281bce4e7981a19e4c69fd04a10cf06f00050c4c4988000d853898800d4233c67800033536fe833728ab9c303c03c0701f66d, 0x37e001b9834068000504339184c098800032a75581ada9a1ec583da44428219a6c26106909e9a1b7208905fb1bca84988d1b8981ef7349683660a73cb7420cc3506809a66c6f0005915f4cd80007c07ca700061007c0f800, 0x1606b5580de9644765b48688284c6f000032ac0d6d4d0f62c28a8de90cb488ee9a263859c2b7d59d7f96284d5e751de961037e9a9638e0250dd12513d018d45a5342bdf7dd0b8de00002d472170004ec9edef27a00005834, 0x2c0e81d000b4a5b69aa9b55a488b0a2b51f122c5bfba630f9b9c56920000caacb104988001bc32ab28b3834a165911b2c5106121bb3475686f0000321ec5851516e379429ae0312da20c0a054412368de0001ec5b819, 0x2564fc0c9ad8664c01ebac7442641b59860e0018403606c001cc83606c000983840335368adfd06648563ba2292ea36d408b9ea38004b6d355352429309aeb00f81d07a0ec00a48000007368010006641d83b0003841e83d, 0x3789593f140064d6c338832d898cb21b6a743dab049141664d15160791364822410d877c3914ee10ba8fb908a38983076fe075d63a21320dacc307001a0c00b7f0003789593f0326b619930a9ac1c1981e744c1c000de]
private def sub_c_0_4 : List Nat := [0x326b49893f8664c05054d0f6eb1e58990d01341b06a336a38000de256064d693127f0cc980a05605d5c254d0f62c28ac419927925b4b253a36d364822410d877c3914e922828fb908a398394e758e884c86806c1a8cda48, 0x27e5d5c2019a9a6b4504332609220502a0037f565e9851c0cc90ac7c50ab8a494e03d0a69837f811a682d83c6a2beee7b07a2991000800a30ef98380083a37d470001bc4ac9f81935b0cd4701f03a0f41d8010020006f12b, 0x195536ffd650322cd429ad75af484ce9aaad246fea9307ce51da627b30d25b3deebdf60b03b4b6b6d0ab35f790ee288034307913ecf683bf4378b48007fe5a46f000032379c2175256005429ae2f72da984410020006f12b, 0xbe2178b4800d35536ab491bdd7bf03b4bb8965991b15687701ca8000d0266a6d569232ea6e030218be1815f6692d6dc8390000b22bdb9000002c18030000dcc18030001661bfb4903b609f135b4900005b00115a1ec62486, 0x7095343d8b0a2b5d856432908676be1b495852579e104d4b1c701286e8928ff1fe0002d8008ad9123100cd4d0f7456433c419559459dffd34a15e91ad132eb4b49b407a0ef36a4829d0c9f14da72016e743956a2d26b75f0, 0x2d328942cb253a6b74d38415b2247b0c4a9a1ec5838559c7fb569304d8921e5ba00a20d835092a0b3dd6e8a3024564344355e705cf261034c9a98931d5cce40ff00073d379c800007a5380eb7f4900016737d70aac0d6975, 0x3fe2b0006198b6ef8006196eeec0005fd729081c33749b02fe84def1823040054d3fc0cc0c8b60025a6512855606b6591757082b6448f61881ec585156255d856432909324cebadaf9595d1800d5a4c1573120000645b001, 0x7c2b35693003c485bf94977c16c1e40860ed457ddcfc8945000800a31575df000bfb87dca2c7a9ba6949acb50a4ac9f9757082c28ad761590cb16547182564a4cba7e616da8afbacd73ef7c877142fc244d8760efa0745a, 0x3fc0020f86e2d2001ca2d15a0e2890800a1c3686d000bdd3bc0c94874b66c1f0ac40f6645b000bdd81da28ac001536ca03e000104008112f8b49e30190015340c8b6003224b4ca2d34a14d6ab03fd7f565e98526b1f13ba3, 0x9bc0018510f89f16c0054b1f313c00698bfa846036b190f59220000a1c3ae10800d3187eb221290f01603408001460e1406001865c7405001438593e20005a42acfccaa7f9d1aa7607655e90009774ac653a30014aa5d1bb, 0xa2901c754218814128200080b7f70fb9490ee2a6c1c0a09455f907ba775babdd040014a69b10baf60029c4c6d575b8003c45a54209fa2290d4ec0052aa754ed84d080001b350b09612001d1cde8b632a65d040014ae9f45b, 0x9f8c0efe00074b9569c055a4ef480060222830e42c597b41bc53e9a012d46f75ef6a4bede012104ea61d33d181c9085b6cb7a5410be14874b66c1f57d40f664be00068b81ec1e99add5f40010b609796b700058ef8a93c08, 0x78009d4c3a67a3039210b6d96368be515bf8f4a84d0417800149a9489f7f00069a012d448a4597b41bc61afb78009e070a774c2f1e8a4216ca62f7485bde485a917cbf9464be00081030f658da7a4e8e03d040ca1dcb4bb2, 0xc209a9c6a111c0dd3658661b052ac6ba39b21d98ec5b0ca57de9000bfab3950af370b8413537d6d22bc7037471abee77a896ec5284c0972f9adb62a420013f563b792f80022cbda17830c8a06f14fa6804b51bdd7bda92fb, 0xa273f4005fd6fa4a061a42d963618f5367a40008a10e187165ed22d0de59898176d34025a8deebded485a0bcbfaf49beaff051454943d1485b2c6c31ea6c2f0000c36a2beefe8287a290b65bd263cf48005fd59ca8579b85, 0x1165ed11445a1bcb313014e5db4d0096a37baf7b5221c1ca448bcaa60f5e0027754e99e887413160aeb07507a002c0dd50e81d00069a012d46f75ef6a4beefeb696fabfc140af754f45e903d0779b67ece86ec0f4006a5, 0x1862f2e5dd0964c82d0dd1b9ce99e93e77542d289d8213160589dfed96d2da6a42c0b6981e800a1db5f02800ce80facac9168755ab55fe0017b98a30fcda0facda071596e2898000e8cb2c15d60eaf48003e08145c70a0bc, 0x835858005cbba2c830a800485a7de8c9413059b07488c4783c003aa0e8f3c919742ea599d882a1ed06b0700021c887556da87839a25be9484000bb69a012d46f7842bdcd485399d8b2f688a22d0de4c0b303d2544f9c244b, 0x1f6985fa634bfa3307c37d5ff4d8940f80017f5bcb851f03e0006a11983300069a780a6204634000f1b55bc49738c9696330014568cd39c64001febe7d558c0001232ccec5e4074c56001d53d279e48cba1752ccec4150f6, 0xc8eb1dca3c0c68f883ec22700e483e80083ae49c900050da77238005136c596b2d00178ef231a5120034d0096a37bc215ee6a4f3c3a6305f619f198f8928a2495261c697f5b4b7d15e3e00069a6a37baf7b525f6887550f7, 0xc60258466c50bf485f126a65ae01c9392000e776132d0005db4d0096a37430ada10fb7383e80007a5db4d0096a37bc215ee6a4bed96581bab8585a0e6c478ade787410c21de4130c602587c08cd8a17d89d21ba0388b132d, 0x6a37bc215ee6a5605c960e16839b11e2b1f04c21139200127a924220005db4d0096a37baf7b52b02f001e842724ea83a07703db164d896818e4800176d34025a8deebded4aead81c68f016383d084bec73623c56f3c3a087, 0x7258ac3c5fd790df4981281f092b6288c322a272387d000a18c89910005db4d0096a37baf7b520840f70792a5f70f1d98b41cd88c4b098c56e49e78e05437f5c68746e8e15e42112613647c14ad8b490001767800f74d009, 0x175842dfd71ae1689a114b33ac33513000c22a951300090b4fc0a913250ba16683522311b92001a69a8dcbba12cb0ab20b4344ee70f80000f4bb69a012d46f7842bdcd4b0792a7081f45e3b3a490f04b09816839b11d81, 0x7670f07344b246f3c43885baa25e89e1f7818d14c524aa54de92de0d8b6d2efa5576140f2aeb180e3a4438007ff6d2da0002e2f807b8fb46f24aa900051da6165e1f58ef893532d3585a5c0405c5088e9200083b43911a23, 0x2780024f2964aa0034d351be2d3ef834ec0f9b6bf87d89e21d2100001b11443800cdb9bc3e80007a1f5c21754852534f83d0005d804e9a6a21f6c10f807ae484387d0005db4d0096a21f6eb03dbde10af73525f64a89f0bc, 0x8b86a5358b2d62e0f08d1300107709c450017f684d2790f591ca38ad34d46f8e07c3e0701e392c4a4269a6b138140dc9000bfb42693c87c0eefe37a961cce48005f1c0eb2efecd88ac4f10f80952c0024f21f43e0024f13c, 0xa12b8e93be290ee2ab23923ad85a37ac21cc9540069a6a37c6f81082121570b000d34d4703bbfbe37c2fee1f728b1e22e985978392d6b1a06847079c070785ceb1d600107708e0f00107689e0e0004bf0ee1ec41a8b0feba, 0xb679280069a6a381f36d7fbe21d81f3498c18ac00683ceb89400597d34d4703e6dafe1f6f883eda366da4c9c6ad75e21b92000fc8008b0d34d4703e6dafe1f5dfdf1be01f2feb9458ed39a7a424aaa920c85ec3167738672, 0x5028072900089f929afa02c560034d351c0f9b6bf87dbe365da3e2bb2b13dab349b301da4e443baf2700069a6a37c2f8d9768cd1f03e6dafe1f715ed1b3167b12b49a9b928f931f6483d5016726be8c2ebdaf67d8ac0054d, 0x17f693c8758ef8b4d351c0f5fddfdf1be01f1ca698596b085a0e6c466f9c19890180272aa1f8dba7c61cefb6842e5a6563732d0004387d3958002409692d00069a6a381ebfbbfbe21f2fee1f88ab2f0725a76582b56cc3, 0xb2ed1da3392c4a7c9920f5ce594ac1dd763b662cf3494619298fa02b5ecf92a800d34d46f8df04ab65da33f2002e4b129f26495a9a3c9c0f62c28ae07cdb5fddf87cbfb8ada48335276618ec60ca5859614b4c465a5d9652, 0x6bf726d3b68c560019158c6478aec6000c57655a6dc9b4eda31580068b682e1366c5600312e9a6a37c2f8d9768cd1f03e6dafe1f5a4d4dc947c98fb241eb7033962b4048c2ebb3eb5e8080007dcdba69a8df1be0fc800a55, 0x968e6d6c000d34d4703bbfc462d336d7f2177c43e2cbbfb8ae6c3b237921e2c8f74a749e918555b19568b2d800107e8b5160014616c2d80012791462b0019bc7ae70b195ff6c5936558aec6000c57655abda0b84d9b15800, 0x54a41a43be18f5018ad0c415aa07051ad2371f9010007fe568ad000d42568ad00073b1ea3d00073af85f080093ca9552800bfae5163d277c521dc55643ad2d00066dd34d4703bbf0f97f5610e61c4ed84105f046b6284c65, 0xb58cc518000d34d4703e6daff7c50103eda2e49a4c60aad24501000d34d46f8df0b2ea91a3c9c4ab81f36d7f0faefc3e698bfba0d0128fb316dd8ec6063ec96c1da7b19656e5e72614d59185ac62cb630b25a9694242acd8, 0x548d3e0ce07cdb5fd2135e0fb9c3392e3460c76d0341b6ec7ed6331a9b60daf87677e1f34c5fd4b52d284cd884121c20c0650246ce4a8f7ee2096c000480f71478000fb9c34d351c0f9b6bfdf1b3bb4621b41baf6dd8fcbc, 0xbe2809a7df069ca920ca426bc1f7386725c68c18ed83b40d5daf90b0ec955df87cbfab1d65d4d6836dd8fdac5b1859610b41cd88ddb082102e49c025e807009332d80017f42081151eb48a45167240034d351be37c10134e, 0x168140b37392fde30000d34d46f8a0269f7c1a72a483381f36d7f484d783ee70ce4b8d183bf0f9a62fe87663b6816c5bf63f6ded7b0b66ee4b0b25a9694266c48780ca05fb9c95b0001613b61cce480069a6a381f36d7f, 0xe75551ea001a69a8df1404d3d6c5986837c1a74195496ff03e6dafe909af07dce19c971b1fb5ec2d183bf0f97f5ca2c788ba6165b92c2d8392d4b4a133621048777d01b2246062170d9bbf7b64674f540d3ac949c09d6, 0xa4f81ebf87ca9b13f2503e6bcb8d8f876b5f1898582a76d2700039d8c51880069a6a37c6f8607cdac783c6838c00f9a4e12b30d39a3db6648c9588e77cf371f4f33a72d6b1cb000d079da3000073b55188000b87681882aa, 0x52d21e9387dc0f5fef8df069cd3d52419ce19ca4e0876bcb8e5a076b3b10da0dd7b6ec7e5e5ac66310c0007dce1a69a8df1c0e1f2fed988c4d04155bf76cc7d85daf9680003ee9a6a37c6f834e69f06738672bfae594b487, 0x78f11695390bc0020fd5c88600101242d34d4703e6daff7c2f8b4f0bc7582dad84aad39524196bc1f7386725c68c00e1ea607661a0dbf554c7ed7b37baed698822177f7f563e98359101e1616c4710de1000bfba69a8b96, 0xa45645b1a020015fc3c077b159d362d7aafcd26911d6001a69a8e0777f7c6f807ccda1f6bfa55404d39a7a425490642f35ece19c971a305b1661a0dbf63f6bd859d60b6070f5303554cdeebb5a621466b0bc27ee96983c43, 0xcef9e74f2d8aff74d88e3c5b00034183e692aaa91363b22b60006c5a44aa80005ed34d46f8df0c0f7f5ca2cb63c8c12132d6e8031c19874aa000468e9210b09210000ef7b8fdb51be28c00069a6a381dcb0770f15fceb007, 0x68ed1b62d6a784f080000d9cef0800460d060f9a4b0b6a306592b1148d71d8835dd8ac440064a6b9665aa357b7ac400000d48c9180057fba7a6d88c19648c96e3e77cf2ceb4f30b001a0c1f3498c1662d2b4769d6d992325, 0x3f0c45e12a410f6fdafb41b4d6df669d7b8710df80120ba1012249c376f080041f7f3270006a46e61742e8006e4fc1f8000887655afdc9b94da2218006af70ae1b6688600004670d35a0c1f3496a37c6f860769c91adb310, 0x10f098fe77cf16dd920f5682d1cf767295d71edb2e376d6bc7b0e6636fc2d91c35d6c9e13244bc2bbb3d1c3000dc3522ee5df5a9770000db109f8000011a69a8e07be17c42f5d74041f1fba5a4ab1834183e692c2d83e98, 0x86b1b49ac0ac2875c0069ad060f9a4c606a37c6f831fcef6dd9234168f5e2cdec56aec9ee1aee000901f1ae300182706856d2e7e00780f001a69a8e07be17c42f5d74041f1fba5a4aab634183e6931830b6983e67e1dfdfd, 0x6a375d0160777f7c6f807cd30b2efebf74b58592ae838c00f9a4ad861670d610e6c463a8b485537894d0f80f5c64dcba1755dd72c711d7b6ed05a3aefaf166e0cec56aed39ae5f83860034d351be2d05a3dbf5de000ebcdd, 0x832c90ebe0e4b4a05233c27079113562870075c005bed349491840dd07182cde79665a79e1000d34d05a8df1be0bbd925be0bc80b03bbf0f97f70b255d0718188e7972566f4f3323ae0034d351be2624c3c203120002f69a, 0xab031017bac968002dfd6a68d108005b7b30c55fb800011a7338672ce6f8c0005ed34d46f8e070f97f563acb7c494d1996981a6f34e008ce79c3393c2001a6b253490bc809a8df1be181c3e5fd728b1e22a8ed30b2da0aef, 0xd30b2d18255707911356287007a0005fdd34d443e1235c662703bbf3926742f5d74057c6f861f728b2f253493af662dbb25784e0d35a52461035f19bcc47ab5616164b4a05fbdb23d1ac70daf330710a5a0013ae000f0811, 0x38667491ae331275d8f9e8d066ce302d87840fb43349648c2d770087c79c2d7bb663785ad94bc64e796f09c30017f5ca445d30b2f076b181a6ad29383978000e49e13c80a87b0e6882f080005ed34d46f8607bfae5163a8e, 0x3ca0024f02504a0002f69a6a375d015f1be181c3e5fdc3ee5163e9859670cd640635510243e164ab3616c5091d4b086f39f312e0d291d77c6eda068a7386002303246239dceb8000bda69a8dd740581ddfdf1be01f34c5fd, 0xbe37c03e39fd8e46dff40a9130358fc423be204413ba8de000f983e692edadbbf03dd0340054d682d26dbbb60017c74d2cb43e4e404b11001278228450017c703acbbfb42637d2743f21c0493c5c6000118253bf6caf0b27, 0xa4ee8a0d5090664fc22c5d8de0002f2024aba69a8e07ba642ddf87cbfb87dca2c7d30b2d71e2b9b01161048777d49e03055c38c46379892a4e0d3561744701551568aa26e5e9cc17a60028c3d37a60034183ed34d4703bbf, 0x17629d2ae830bda69a8e0777f7c6f807cbfae534c2cb3125fc8d8de755036101b9342c7ca94f43be17e378001ec0ab4183ebfae5163acb8df36284be2707871ba17f3065fc0002a1ed07a0d34e2ff6d8bf800bfb08243983, 0xbe01f34c0097a6f55232e754805c43bc6b6c6e70c3c4a514ad7c40d000901eabd50005982c3c61871b61493e7a60002f2024aba0c1f69a6a381ddfdf1be01f34c3d30543da37b9fd8e46e06b1f88477c40882774ee8000f6, 0xba642ce1bbf0f97f5ca2c7596795dd0b41cd88c752e32d21566c045c3908243b1181a624c1b834d494f0bad778c5e637ba50b0ff5ae28f124ee80041d9f71bc005182f25e40069a6a37f66c420622114043490bd81ddfdf1, 0xb36d1f62b576b97e1dd0000bda69a8dd74049574183ec0f7c2f8ad8ba642ddf87c5977f5dd2ee5851085a0e6c463aaab169a13244de4d86be87e10041ae800408ad29de5e5dd0000bda69a8dd74049574183ec0f7c2f8ad8, 0x6e20022069a6a37c52d10b0bc80b03bbfbe01f2fee1f72911565ac2c466fb2ba5343ee0f07989d62f96b221290f01693aa2a13034002407caf940069a6a381ee985ebae80af8df04aba0c1f349775065929d769cedadbd78, 0xd62ee80069a6a375f03dd321670c2f20277f7c6f807cbfb87d63bba4b510206b1e3ae795b8baa39273f58e1b5e6ef988e2999e899b880063da0c1f60777fa6afe8b41cd88d71cd808b08188c38392a05b8ae76e200006b71, 0xc0eefef8df0d357f5ca2c788ba6165e44978a0573cddd6383dc1a5201339e5c4d7d5baaa894bc000358a93749ce002fee1fac884a43bb0a4e35a84cb808b37400440bfb87d639c939f33f58a26c532f0005fd5e70830dd64, 0x42435a43c0502149eb45099780028c01002000353ea6070ddf0692fc3b8782b626d2fae8081c28b8e39c8a2602000347e080200400069a6a2dc70b3ba622efaf8a5abaf81ee990b386179015f00f8c78eb9e597879400440, 0x9ce2100013003cf2e73800c3332a6500011c7e0e928111c0034183ed34d4403df1be106592b4e76d6debc59b68fb15abb5cbf13740069a6a3859dd31188042c2f202be181efee1f72911565a303d0e0707989d62031f9d64, 0xc0eefef839488ba0d7703e88555820801922045af8c437621358e0fc52e0d131be99f88f056ad9682100068307d55a48801d34d4703df0be217aebad8404efefee1fd30848e908e80bb36d95cab70211a720e547328500ae, 0x9782100069a6a37c6f86073af5fe6e9c3000794e1e9a6a375f03e9b7c70365e2ee10808c12dae108000e1e9a6a375f03dd36e3858f2cbc5dd3744202304b6b8f2800bfab1f4c2cb774efb2269a6a2c46205f14b417aeba02, 0xd79afdca2f20002f69a6a375d0160777f7c6f807c5977f4f2884c2c95741ad83860fb4dbe3216bb96144216839b118eaaac5a684c91379361afa1f8415d020801022b48bccef1080034d351bae17b03884386c7abfc0d, 0x63478ed72a300152cf19e30012781682d00017b4d351c0e7958f57f81b2f0f28000bda69a8e07bae808421e563c956bfc0d9782100069a6a37c6f8607d0670c1f69b2f2d91956c564f109886cd3ca000bcd956acd5ee1979, 0x367a11b880057eb4aa3cac26ec400069a6a20240631ec0f60ecd36477f7c6f82a363eed977b4969e0fafab1d68ed5acf2a3000d440bdb769cd1edb2ef001a69a880901960f03bbfbe37c3252ef692fdecc017638d3af15ca, 0x400bb04c2a305ae52f82cb460e06b24874240420280c63cee988bbf7e635a60db4620b793bae6a5130cd6a77001a69a8df1be0c9194b2576d2d153b5607d90da4b5e607064e0ade5bc0020f9c1382002cddbd6e3a1a5a000, 0x623102f8a5a0bcefef807cbfb87dca445596c783ba303d0e0707989d628017602d1309dd613e5874a8f11db4d3e30f5747d98646d3b800a3123d518000bc2134d351be2968f28773d06262007cc0f60ecd5fdc3f11707eb1, 0x6a381cf2d83b34d913bec5bfab1f4c2cb774efb223118817c52d05e77f7c03e61f7296d151ecb31254976383d54801296b13fb6443c31c7fb78916c0c92c1809193797eb78002409d8a8c00084d34d47039e5b07669b23ba, 0x109a69a8e073cb60ecd3644efb16feac7d30b2ddd3bec88c46205f14b4179dfdf00f8e50c4952707259762c192c00165a52b34d9362dfdc3fa6355200d627f6c887891e6fa892e792c0030522dd5b47e5c2e591e0004269a, 0xb228000041fb1c800005fd58fa6165bba77d9134d351623102f8a5a10817b03bbfbe01f30fb9488a796c1d9a6c89df41ec507cd256f496018025be0174a4919c1e0fd62801764c113035ac8be50f0794002406f8df0002de, 0x4ee0004269a6a381ec1d9a012032f8a5a0bcefef868307cd240ba46401b15aed7892355900000d34d4703df0b07a0c1f349be2178063bf4b40240ba4610966a2007c5d97f5ca2cb4a4e04f2bba622df04b43a7ca30c3c200, 0xac921e93d0988187d094056229682f607400b798f1d739e1174dcc354473c0069a6a381ebfc0d5bc0034d351774c46205f14b417b03bbf0f97f6c1a0063c1ddf2ac24ee8868ad1916839b11ba5ac312e778c3400001203de, 0xc0f668065f01ac0242f3bfbe3a62fe81720cd7449da45bc749d2cd7778001cc3bc5bc001a8e83d8a0f9a481748cd76bc491aac80000568affa6d8f1d73ae002fec4558fa6165bba77d911ca69a6a37c6f80094a4e0f07eb1, 0x12949c1e0fd6359243d27a12e070fa120211020280c3cac452d0840bd81ddf87c39efcc6b4c13af60d7637cb348018f07769e231793f19ca6d4e7800109a69a8e07b357c6f83bc692d3ea6c4fbead755234f0002134d351, 0xa3224f5749a98e46c4980035a2d1584c77f92b3569307785d1570931260030ccd4778000065f0bfae5165bf31ad4c5be08c5e4fc543cbf36ad3c002c24ee2d311ba578c9dc005fd88ab1f4c2cb774efb22394d34d46f8df0, 0x6a37c6f80094a4e0f07eb1425014061e56229684205ec0eefc3e583c5d66849e834000f9be09669205d2327769f645f28781260034183eaf0d76ab4914ee00303d83b357f71700c77f7c1ca2cb63c1dd3bbf31acd3e98d15, 0x5b070d7783e11da6da4a0002fb3d2309300080b4d35101203303bbfbe37c341ad8387b141f08e6b8d240baef69cc56e52ef001a69a8e0763d5fe06cbc39e000e7cda993aaf5512a8817f70fc4558fa6165bba77d911ca69a, 0x72824cc4b83460b6101460d060f9a4b0b4a454988c404b4211dfe1fac88484748780b49e84aa2983aaa479bea24b9c47000bfab1f4c2cb774efb22440d34d46f8a5a0bd81ddfdf0729114060094a4e0f07eb1126808e7e83, 0x6a381ef82cbbfab1f4c3ba77d911ca093312e0d181c3be2b61012522a479588c404b4211df87c9824f910cf99d4b95792f450246f053c937cb04041dfbc39c18fb1bb5e8000069a6a381ef85f10bcb2efeac7d30ee9df644, 0xc0f7c2f885e5977f563e98774efb22394126625c1a308c1a0c1f34961660d291526231012d08477e1f30fa0211dac681a00255aaa649ffd8ad7177c8fa246f97388e000a057791bc14249e4aef0007e54791b5de0002f69a, 0x1263598f0770ccb08460e67dee9a14823187958e800048074049800bfab1f4c2cb774efb2269a6a2c46f8a5a10981ddfdf072824cc495270694847583400bbc4700091f44972d1f4366765faef000887554c14000034d351, 0x5cac2e421b597e2c0d24c74600009193797ec2c0069a6a37c182ec5cff9f74183e692c0a301b3be2e583c6120fd661a756ab36d1cd2db6648c96e8686cf27634f67b5d58f2d62ef000c16fedb462381ddfdf0d34548062a3, 0x70783cc4eb154624eb22120cd014462f250ec2e5f99d36af0a4ac8463430e168930017f447084d34d4703d9ab6842d63e98596ee9df644623102f8a5a0bcefef807c728024c4b83461b2d766ab99336977bfdc148b756cb8, 0x8817c52d0840bd81c3e5fd728b2ecd10b60a74049e9f443aaa69aec875b2c330771187a1792873132fdf99b57e224c0008e109a69a8e07b34c16fedb43cab1f4c2cb774efb223118817c52d05e77f7c03e61f72911518252, 0x41efbe2599d36b210f2800b064ab55a0150246f051ad8fa7400008ed357f5ca2c7596624a93806e89ab0e38339e0034c5fd502eaa030ea90f4266c09300017b4d351c0e23849d8339e70c85e9b11c000471e5d34d45dd311, 0xb0623901255387a6ef85f15b18598388477e1f2fe893236f54e79d02724f21009300046ec190bbfb87d079d03d030d0093e9827400060a35b1f50080041f7f61d3b3057b14251e514e2ec6a4f53d0002870d41a80021d13e, 0x5845fd35bb07c670171e174369c91350ba6aac007800d34d46f893c39fa60499b93f160f0385e11c8092a9c3d3642ef85fdc3eb1d65c2090eefa93c062d34242a8574d585d119d780a15c001392790809e000d34d470385e, 0xc46066b544263ebbadbbd30b07b8d24baa506840c800d48bd8d0800bfb3606f5095843a8bf800d3024cdc85ed34d46c188e404954e1e07be17c56c61660eefc3e5fdc3ee5163acb7aa624d093c0af36284d277c43a9c180f, 0x3d00009513e87e75c005285f0685e35333a08b4a05159094af009a1000ffe269d0000f12bb52ba2a6840069a6a21f30385e11d85ac1a02be17c52aad801e5fe103110aeefc8d930d3024cdc9c3d3642f4183e6937f45a0e6, 0x69291952419b4b9c18e5af63ec56211dfb86cc40c80011d8582f69a6a381ddfdf1be01f34c5fdb068092ae835b070c1f69b21624cdc9f301e5989811b2ff0802bb11032b082c1a156075cf44ac01e0036d0c3d56ed58302b, 0x11d8598385ebe37c2fee1f032e583b81e0f001ceb296d076943f598b4908243b4ead566da390c62349cd28573826ed6d0104248343981900159566c6276815c0000f11d8584269a6a37c6f86070f97f52aac2d060218c83e, 0x5d4685e22d23821f80041f8cc6840039d7cc5fc0050e82224c0007b5273c566bb40ae00007dfd032e974d351c0eeff118b411cc1c2f5f072c1dc0f07800fa0ed2da407c430f507b5273c566bb400e0004269a6a381c07d9a, 0x788f81c24a01260034d351be023983e0777e0645a62301f7f5d28074aba0c1f10c0ae212cd349be29193bec5d1da31a74603678583e07eb315aacdb4734b6d992325ba1a1b44679d3c24f4533ab58e49948860887a93617f, 0x5081f80069a6a381ddf819c477c2f8acb00e03c47255d060f9a4a4637c212cd277bfae94730b4c2cc1c2f07c7284302b87e1d45a4de25343ee0cc4aa33434ade33c40ae00098272343a7d10c6d34200277c8b126684002d2, 0x69203efe81974ad4703bbfc463985a084b358582f5f1be01f1ca2cb69c9193b9bed8a15ecac91b495598e0eaad45a684b4634a6f2db25343ec94e18e470771cc487e546df0eb1a1aa22c0d22f8aaa15c0039d8ce7580049e, 0xb5e0458fdbf0100034d351bfa2382f01900e9574183e69215ed28eaa133621031158eb2c2ae1cbe37c152419b6c03dd2e0777f88c5a084b341f1ca6984a6935c198954605de31b97894a278af802e0034d08e00e9574183e, 0x2e6f129a4d707238c48415475e0d08070012793c017001a69a8dfd11c1780c8074aba0c1f3490af694755099b10818896910803d8e5f1be0a920cdb6b2ce9703bbfc462d2cd3070f805c049bc39e0218cd2810f9c163618, 0xa4ee280b8000117bb03def6d6f00443696f2e4d2880f00001d67318010002feb9458eb2f4d07c6a381ef85f177e1784208ec2c03ecd01916839b11ba500e9574183e69215d52419b4b6d875169a121566c61c840c4404130, 0xb4360ae7326658f4ac0dd5754c4c430b4d066ceff6c5d5d1f743b4b69a15f44da6b3617b4e633bbec143f00074add82f00069ad16dc0570005d5c269f443aaa14819032000539757083991e256032002fee1f728ec02a9c0, 0x10881c43888687655a5dc96476f5a15990bc7f8ad95911c38163bc049ee00438000db0a047000b6b6f9a5d4d9235584400055f9dd90460c4b6e18f59b68a21c0064a07da19b88840017baf7b52c0fa6ae5dd09658547c320, 0xbdfa690eac74a385c90842852e9861c891401f877cac10eac3570870004fc958a070803c045eec0fa6a198b48fa58843da111d92949e0210e002feb204f423a3444f52815e3508e0009e949c6811c0009f808bdd81ef7e9a, 0x1760a87b0e611c4c0b3553aed2b0953e08782f2e86151f16847a582b9d090b90e40003987b02a14f069f01744782380008714e238438002564fcbab841ec3991e433260238000197085d43912b27e5d81e808bdd81c07dfd, 0xb046247565580e6840061998a62400008bdd81c07dfdc69a690ea8e7018a314eb158e9470b817bded4ac095b1d256c005eebded497e607bfdb2da5b4d4c38ced36346ec56c0042924659a15c4b169aae4d1590017bb03e9a, 0xea6f8003a676248cdc8002ec0f4045eec0e03efedefd3487563a51c2e4840be3451ce0314629d62a6292394597871c18871c9a630fa2380b01a43cd8a12109a92fc81450ab29592544f9f043c7662d311c7f26056cc8097, 0x3be0026d4c9913029020ef89075c003e01e8388b142439e0005a1c37a92687a0e22e3090b9000bdd81f4d5d0c2a3e2d08f4b0573a121721e8001f01749350a4619c3000ea8df41a7e44b21a1be000599ff3a60e8446c15d6, 0xfc5d0e1cac5601180007432160aeb0750fc000721b960f7baf7b525f86f85a6232e4598e7c29d3e30c3f4ac7d275f00abf3be11822632bac7a0888d94c2118006a41b2364006199a07a00051808c118002bfc022c0d2539, 0x51ca610eac772987f1a52470094714617c524840beb144787202b8380c21e43cd8a12390d0846189224569592544fa1e3b316988e3f1302b66404bd823123ab2ac07010000721b9bfb36284deebded48231302e455dd541a, 0x1a0c01002000e11f040a9122f07a13a000ffc720e4001a84a98e4000ffc9d0870017f5ca2c7596e01ba26ac38e0c3f00000f7b8230005ea382feb746fa4f49424a07a000bb69a07a022f75efc0ebf1a904201f7f565e98, 0x10764e9900014602604c00188cb9630312002871722e40034d6076a361751afcc474502d05bd820f903da6b3256cb9000bde2b1a5d952b6002b212a2750f1d9e232a760a8a190caa987659590003aa10e6d80e00b2a953, 0x8bed907b0747621d0002e65cf66cdf000d5630f3a03e60cd6ed2d98696d4ecad6a686684003ff308610000770b701cc48008415934d046c0eb1dc024f4d4ee803b946e82d311953b05450c484c12d955d2e830066402c153, 0x5ea4f072087a12e51ba4207741f963b804d493cac95375559179e1bc3edfcd0da503cd6e4dec50e9451168fab1a378c841756102a44d1c8341d00004600f7beff34b60ad91308fa9933287d00007ca4c139be5cea32c6d61, 0x5db4d00807af0013af527811872087a12e51ba007840ee83f2c77009ab03a4f2b254dd55efd077f9a5b4db2d699a18740f19b6fd59b6a6e543a0002ec0201ebc008c01ef7dfe697659a1e0769b69b4d68307ca4cc2027, 0x5db4d0085ea0f563b94780dd16580708c4f013b80840ee83f5efc0e21c7226a49f5930e5092b254dd5189d077f83a03e696612c15d65276583c0756879b6fd59b5183eb5693091d1647bc0ca6e020005618beec47b0fa, 0x342df4e69d11d43a5bd1ae00180dc61a10016aad431d2ec000efb6c2b20034d046bdcf0007b5107a024a980035a6b87d0002eda680407408d7b9e000f6a20f404808001a6b03ea30e8e15e01f471a1d0005fd53187f0d074]
private def sub_c_0_5 : List Nat := [0xb52c7ad45aa43e5a2102300016a8bb16ab5687c0019d247210fc000a8edb0f980035c724734383dc002d4b1eb545dad59aed3073cf51ae0016a58f176b576a2d51cd3a5ac4f5000c32e755a1cf0016a58f176b576a2d5385, 0xb52f818f41ab505dad58bcb9774002313d337453bb853951b93c32064f60d40800c717493c000b52c78bb5abb516aafea3049a94ca425578c9dc00155b697952a8006e0554aa8007741f929800bfae5165a32466e0d26800, 0x4991655fad2525429518002376a58f5a870ab388e26a5e78414b0008491208d11a001226051c93f16a5f00bc63d06ae5804b556a0bb30fd337393b9fc70ab388e1ca5e69e3083274d4e3cbe2770012260515941f0e0e49f8, 0x525612e75d190c46878323b06c9d955e51e00008dda963c5dad5da8b5440abf8f058f1594b4d85968c21062b49a5216c0f00003dd51ad80015fc3d8164988fa959bc8b766551e32a726bc034f061365601b030c354551800, 0x1ed47a1c19d23400107c5d8140aa2abef8704fa4219d502000d75611cd0e08d0003dd4662a8f01863c0005193e68889f95941f1560548950229d3bcce2553266d4842e90688dda963d6aad4176b5675ee5dd0008c3d89e99, 0xc6516c56a22b334e69501861365581bc6aa37c830862054ea43100064ecaaf2ae30016a58f176b576a2d52da49a87cb44205b4002d4b1eb516a9c2ace29784179aa12d08816d00039246e67201254a040015941f8308d281, 0x33a9de8e0f000083c7811aa2a7ba2a8c35036a58f176b576a2d51023e702b1387b7e45661c4ce14e4a8ebd1c90972ee8004834c3d89e99524b12e75d190cb6971d832f8c8d4b57fbfa8c1612530c4520f98002ea5d278c86, 0x2aaa054080083b43540800728dacf9b8a4ee000ccacf3e600150dfd2b0bcdc2ace2f984135158000a18ac1580016d06c0d8001a6ae85cb65cc82e7607b06cbf4db2a3dc000581a4c184680015941e7b87811aa2b154619f3, 0x59f0858a169cdb3f16d00073afb167800d34469079594374709bc8427c4aa1d0bcb974ccf71fcb9cc7ef75efc0ebf2608d82b036890a7750349cb48559f83658f592502001ca2c723486c9bc8427ce2a9c04844cec5c0023, 0x179174d75612378287340bd352c9408e55437f56d1b4a72ba9760161ca000621bb876bb0000fa2371fd750000db0bd6d000d344fa99ba5c0a7416d277c0e394728007fe3947280074b742e580708d7bed0e075f8486575ce, 0x9fa47c0028623e47c005fd70aa8579e1059d829c7aef000e11f012a1ee3ec781ae502010b8a37924bb80021c2700180c5bcad6315408001f63dc8de0a7da3c00020f2b23c10d9371606908d51ca3d2109513e7c10ea99c0a, 0x23e002d490235c5296569a27aefdcfea3050bd8005fd70ae34e703e23ede5b5ace542bcf0826a726df49424a6d22bc70374708f816569a27a0317db51bdd7bd280286a53e1e41b4204baa5007b02c50962aec42f5a82d877, 0x2b11f8be0003468885687b15c5600039458e4fa453830f187336c169f855b029d09d04f4000760b54503b00027c4a8728e05437f5c6af36e8e15beace4238409426a494bbc8f9582f94a4c8af6236b2b4d13d018beda8ceb, 0xb685f13098f000ffcc797c000b2b4d3c008d81d4c007bded497e82788aa3b4c2cbc3ee5163cd8c5621e10487c5149e0305580a84911a6a49f3e1e41210ec4f707eb160f870be31e0b6559e313d000e11f05fe69765a472c6, 0x5ea05ce02d0c5301758e1c706bd96aaf80b79576393d00107e07af8000e034c683bfd1bda5b4d31d69ac11d35ec0017e93e9f0484c8d3663cb9f41dfe07c865a5da63220009f3c63a14529b66d63c1e365bfd322002b212a, 0x5aa00300ac49586e89f2f60018c8dd4c36a04ab55e561606929cad50019b58f0deb52b2b11e0aaf26440011fc3ee51638e5236b2b4d3c0596a381380708d7bf03afd6a4a609ed09a4ef8a43b8aac863cc8a1d4a2e030be28, 0x3483157b11463120c5db18001464d269fd550e58c00060d2b15fe02c6401a99b11001805e22c4958c1800579c474545807b0302cc8ead59fc6d8cf0fb5ecbe0000c5d932164a0c314f0e57b0001ccb55e207a5ec5d4b3444, 0xc1d1017c4c644c5f00041da04be000674af16490f80008d7f5ca4206e8ee83f191afe87cb311baf2b549513eb690fb2aba5d060080196a004002bc8e6c46be1833255246da9cad500cb540031118783214b183c0c9400519, 0x1833011d078d2b085a925894e319325001a648dad52544f92acb95f000001046d337f70fb9458f115658582915fc1f5a8b3961cb311baf2b5711ba52544fb57d83694d46ccd8a68487f2abb00ab49e43b8a2f8702c98ea, 0x28c74b589cf64b8ae6c487a4e1570e3834d585d6bd8365c0180c60c5ae002a8c55654cb80050e1aeca80006c1ae35c00307bfb87dca2c759742693be27069af0e3b038185d1350864a8883dcfe64a00192d84a574fa2db25, 0x6a07827f2f61f65180001816145699b5036cdb107e5690829d9700060cc9588a926a06da9c9a400cdb107e5690829d9280060c30d6960cc6401a2ab503c0c619280063da66feb9458fa616592a27c954e84b9186f11691cd, 0xbfae5163e98596be2d4b1eaff6aad41762d16ad6b94639f911c1a325ecbe0002f61eec457b0008b29324a311000bd9834fe7e8475493115ec001ed0fb48f2517b00060d7f5ca698596c968a8b00f60608eb2e1875da2a946, 0x20411b4c4403d4c45a73c6972f11696326220003330468ed38003727d4d1c005a963c5dabf902d553266d2a3622cba78b1100116edc9f90d513d81bc6973aad9700078832859d849df55cff2a7607655888002f8009df046, 0x3d0f42f90d3622002d4b1e2ed6aed510208d7f70fac75969ad88b0739f871d805538149f0bc8744d361a7b044b0f1951ad27e9421112a3000d3e6f3c4acb6129c553a10311a7800a2a1ec8ed387e94211134f0016a58f176, 0xb50520b3d28bb0870a84859e8450a7800d3559eba94f438679c949a95851ca78002544fa60b920013d88a57590653ca85d829e000ba97490c1887da477fa188003c45a4fd0310fb48eff5be00026e48de36ab788b496b632, 0x642221a1bd50015feedb40666f56e1b286696c59980066770dabb34bc6f54005accb8c3dd8dce7a4f4c0000d0f2f480063a0f39172c65a7a41e400695cb2f480000d754ec400695cb6ea80069ad3253d2ac9a95859ad4b1e, 0x7e6001a2b1b6af60eebb1d7d8fc5ab344bd4fcc005b6b7f536ab4916bcd32f53f1000d1703e99b3975b2e64d64ccc727e517d4c6ab5588686fb0005dcb60c85f500001bae5f480000b925f300001bae1f280000b919ef000, 0x78a002a59ec3d800221bf13c6cd6d6bf100175af7ddcd32c6b3a588b016731cb63c778f59435d01d7259ab4d7e2038005d1c759c337b337ab7beee6997a4f798d3b17cb62ec03e67d2fcf3a588c7b735f9800650d55f9dc2, 0x2c3a7f05eba81baa533c5cd4e2c8373c3112f6923c0c01c001b98891120000286e0dc0030f10ac463adce06e0dc001dc3bb214428003fc78b1734fc0d81e000d139c45b034000781d4445dc3fc000ee1e28e678a001cc3c5, 0xdc002c85a46b61b8003f3b2a03abfddb680ceee535f6796c6f1b2801c001f9d95bad9c33780e642d49a5888b8b72503a196cec29a6e99c24fc6f2b6312c7b2ebdeab5acf18d08666b6a6d2dc3b7ed940917ac3d881e2c0f, 0x2f499de1bf1b30cdae1dbf6ca0380033e6c4fc40034d67d75d9f00089f691b3bc300172ae4b3d6d169133800ce19bc0731bb0562ad0b21d3362d8d5d46518f6f2dcd6c77659fdd70dcd36dc345b3cd959b5bf2f40022786e, 0x6eadd0c9168318648003bb584404808000d9a8576aed00179144b1a651a1b3ce9e5120019e339bb0fc4005a1d337599a366bb6d1190b45baad59acb61bcb7d9b1b60bd299c005c96d16facab662f40033866f01cc6ec5582, 0x6bf60da5587ce99d7423f16ce43d44b64652d7af1db6634d65ab5b2bad7a176b30bb56b846b0f32587b0ec6425f83754b9a70a76d08a0c61843c0054b0f18b5b2d9993f2450cd7f6bf60da5587ce8267106a22c2404750e9, 0xbb19843c80001a016a5dee3b6bb720641b2a3e5abd99b84d71aae4211961d9cb16b6376d990f9001a571faed001a571f1db000ca4bc99200152f16b6593f66648a19afed7c87e6fb27b6087800a978b5b2d9993f2450cd7f, 0xb9276c0059bb28648c9000b0ed2adc33466f76cc9000636c6ad80f9001630c9079886c51915d563775ad83636359d2bc6c50f200006dd0bdc1e5d50f96bf6e2e4b576b4d76cddd6ce9a119bb16d0d6c44665eb66ceb31660, 0x64b42675d0c7cb3cdaeb7f6cf4f33962cd9ae4ddbb2ace8c9000d0d97326e84c9f61f28b0c0001e50fd83b18c51948f9bc975591192d099d7431f2cf36ccede9e66ec5accb4a7e3762cab325da002eddb06656559d33c, 0x7e60034a6647e20034a663754000c935dbaac6d8d0f9bb8eaacdb45687708c9000ceac3f3ce9e754001aed9568ad12e1b5d000d35a65ca6ba002e863abdcf49ef3b17caf99f4b0cb7d6fdb359bd099d73ca89d3c6498d192, 0x6b2c5aeb192001742c6079b0687d769926ada133ae86cf36ff4f35963575ad73160f2001d53f1c7566eca356b7f70da2deeb0efcf4ce38cd8d58000057e6fcc00695c5561f35b51bdd91b32e48ccd92733e4bcd193334e6a, 0x7e60007491077044000356c3b87b106a26e8dd5ebbf1000d584b18e2d0ea9eb8006e4f5dd500012dac897eb5c1b82754b9a70b8413525745cbb5ab0006e500576800c7ad2ae6db8b93a65a2ea3b2ad2d0f8006bb6fed75d5, 0x6ea001dc2de815030003727c8f90000e01d2ee34fc0a5bc20e2e1a27388b600800b0643c3cd7fb181e342675d0c7cb3cdb3d3cc68c93146457550fe9abb5a658b67bbcb759ad896b90d5b0ee1e7f8fc48867fcfcd0da5d95, 0x6ea001b93b96e40019cd7fb06d3600b75c3d876326b225fad706e09d52e6aa8385718833082114d495dbd2ed42474516bee82020dba8006e504208000730fb9f7000c41173511616e8dd4c73aa2ccf904140cc46e71d90f7, 0xc1349753e21192559bdea67160cdd5228267185140000f03ab11c5c7390040008534ad9b0f61d18dac8b092fd6adb7068afc13aa5bdb9ad50e170826a482e4e0825f1eeee5f7000d4b499dc8000f0261ba8ea222ff1b961e, 0x4519d2b559bb28d0d0fd8845000087879aff60d7ed8c0f0fced458db37651a2a1fb33709a6b67614d0db35c3628c887cdc8bab7699cdb1664dd6eb5e810a25db03eec40443511616e9aeb0ebc5d3f02a00c0c81b171288b2, 0x450dd73a684ceba18f95b3cf3a798d3f3b2a866dc5c96b4d2db45d6bdf7298b699645736ed2280018f5a1b66bdf6ff4cb22bcb736ed36362d759f9800aff636cdd946c6d72eb5b8636d159bddeb64c89ba80021e1e6bfd83, 0xa350440039e9c10040068bd1b79b473f10019d33aa2865f74487d8c0f15ff1eb21bdfa65e95e5b9aec5f9dd6bb8d8dab09663560f0e9926bb87b3c65cbaaff33dbf1cfc4433f992000c598de5cb5cfcc0010fb181e6bfe3d, 0x11a1e1210ab5a9aa5cd55070ae32098ab001880b0e1dd757b83c0ea164b0b048ab1af83690856437582712791560017961ec3b190636b22c24bf5ab6dc1a2bf04ea96f6e6b54385c20844f326a802e4cce24382290c006a5, 0xaa1aa064385580e23081954d435dc99644750450dbda7b2f3410821001a96acbd9000e61ec8d7001a59cc89b1360011432fb64bcaeb1926519d3425d147f63343b0fd13a29f8b21bb6cf2dc5ca6bd75521b5a15760c55800, 0x1a5748a7e538a7aada7e0001b06e8dd001a584588b001a58148290008fd97b9aaa0b0180283510f654400011a1e1211011d4b5354b9aaa0e15c641332a0011fb2f1c187b0e8c6d6458497eb56e8db7068afc13aa5bdb9a, 0x5e42aed9dbf67226dacdb8b95755ad34cb077baed821c4065751161ba9875446a9c4da9dbdea6070ad080bbb05222c6248915a3d88a8dd2071c0f137e26e69139b818aa4f94027e8534b4af16c080cac1080001a0153f27e, 0x259089cd3fad1c45800450cbee8da17a4ec487d8cb36fcc10821001655141926519d197d8c042c6aee321bb6ceee535f67978c10800450cbee8da17a4ec410daecb80840022865f6caeb595324ca33a5d147e43ec6078, 0xc3fa9f53038d74ded1fd64352849c59c271c899c8ac357a40480800d4b5bc80800c17aa70692fc3b87b106a2c3fa9f530386f7a5c4de740ef655b408bd63590d5a1241c824e93877d6f5c1ab839a8789110ab001a581a835, 0xb5d6cb25339b70cc59fdcab7e5e933d9bce81dd8bd95b43a66eb2f26b4d66eab4caff76ec532804382f4bea9c4d8375392fc26def536bac3a0e30f620d442af1c5e63f6e0480eb1d778475ab83abb91010800c1a4bf0ee1e, 0xee43f4bd500ace3306e09325877596b5c209a9172632be43c00077c3d88121161827ae85919200027108a0b39a7e4878001399d03be0bd2faa71360dd4e4bdbde1d3f787b106a270240758a11416734fc8ab0019c33780e, 0x1560033866f01d6bad964a6736e198b3fb956fcbd267b379d03bb17b2ada2d0e99bacbc810d9ebec271adb61bcb8e2eab28bccd32ed8ab21ee15cd6a9c1ba9c97b7bc3a7ef0f620485a8b61374706658b43dc0420004e674, 0xd84dd1c1bd7214001c2b9ad5383497e1dc3da9f53038d2e1decab5e214ad358a033a5591a3b8b384428000052144280009a3c4980ca800b15661a6359baa648005e5c70ca1af5e7bccd18878006b6d86f2e38baaca2f3346, 0xb43a6533d95b379d18b8770422ac87b63324d58856bac3a22f0f69773554305e2171884304c1316403800385735aa70692fc3b87b106a2ce19bf3a6a76f6655c0e97bad6874cd9521e259b189a0ee42aeab4cbb640758a10, 0x66d66055800b43a65b359521e03ae8bd2763972d902167f772eb326215601f8e8ad0fa12cdd4d6a62aedb821000d9acab286b15feeab4c21400190b46aff755af0210019c33780eb656b99faf2bad9299cdb8b94cc6df97a, 0xd4b474c900001d746d0bd27639733866f214c8487e89bb9a1d8db3f67a6cf42598bbacc1a2d9b2f40018d67436762343e8bd1443c00670cdf6298dddb666ceeca90a0019c337b66b2a0859ab3b157772edb210420018db3d, 0x71ce451319c000e6105a0b000c791925b4d70010580033982f4be2642340e32249c3d87cce0006519c33787747e64b0f910492dde818385a6c00ce0005e4cff0f61d8c9ac8b0a113cdad5b6c01c202bcce411324f68c9000, 0xc1a4bf0ee1ed4fa981c6975e4cfce10c956ab71c737e7f2a1d4d2ba4b7389cda6ca6699c0060856c96c00328ce19bc3bb09338e15cd697d538375392f6f7a9b5d61d4160e30f620c3fa8924b816ee44358d64352e2ce13fb, 0xb077a4ce5d56996913f249c3c64a3260b423a5cce000c3e92681e26580c02a82d3492002eab28ce19bc3bb095e48fdc2b9ad538375392fd4d8741c61ec4187d24b774cee2c976b1568ee2060c31b21aa3b9d84fc001cd6a9, 0x3930994e000c3d880b0eba0eee6aa860bc42e30886098262c94d0005e4cfd089e6803024ea27e001a48ea1d4000c3d93590492001e93b1cb98e9ef3e57ccfa726e4f6639474ca3fb51672ca59bb10d8c4b3266b6c25a2db7, 0xc1a4bf0ee1ec3f75ad0e996517944b670cde1dd1feb1220a7b611dc84c67690ab646aaf40039ea36ad80006d6f0a780033fbad6874cb28bca259b1e70cdf9d03bb175e48fd3f464c3d87d4d697c4c22cfed03b54d1cee212, 0x66394729dd65e5a64ce674d08c5f43e8a7e2ca2f2a496c7952c1b3968ad757ed95baada14e385735a5f54e0dd4e4bf5361d07187b0fabdac88390938b192df9542c3385358ce000734bf57933f50f5814dac3000e15cd6a9, 0xc4187f51381203ac52129e3b879e1310100003ae8da17a4ec72e63a7bcf95f33e9c9b93c10dc32f56c998e5167f770ce57fb0eca33a6847e3a1f4519c00003ae8da17a4ec72e021b865ead933fbb98e9ef3e57ccfa726e4f, 0xc9e8ff3866f04370cbd5b267ebc998e51338c86bfd8abb761c3c30f6699d342595d0ed7b44dd52027ef0f2438c982d08e970420011fe1f51189a819dc42479e131fb000c851fe70cdee15cd697d538375392f6f7874fde1e, 0xb64cfeeb5db338909b435e6797deeab3166966c80d962020017923fd09a1f44e8a4867edf89012020019fe1e4878770592fd5383521800b2b13d9a339b709080030f64d670ce00001d746d0bd27639731d3de7caf99f4e4d, 0x716709fdb8e7228992100053540f131fb0008fcee21284c910f099c00187b0e92fc1baa5cd60b70a648c9000ad5656cdb68d099d741687cf1a074567b7e39fb4010a000084075d1b42f49d8e5cd339c337d7fb1442994078, 0xd844c670cdec8487db25e48ff1ede5b9ad8d935b76b2d4ee1e53ad59503b90a68ac26f4992c4187f51161c3a670fdb8553ce68886a9d63a9d2137b70282c85000735aa753ea6070def06e97c405875d61f613590d4a12, 0x348084002f2bab655a2309c3e6731016162f6a34cde50dd9c33787789e8fdc2a9e73499f54eb0d4e90b536b1070ad1dc40c186364354773b0760003286af7a4bc800ce19bd9090fb644299435e2f37a6cac4f68ace6dc10a, 0xb642acbd5c304200080b2104203ae8da17a4ec72e63a7bcf95f33e9c9b93f4ca3fce19beeb5dc21f6c97910abaad31aed9592313da2556b875a984979bcad8c4b3266b760ef4db732587cce1d8a0789960300aa0a0cfd3d9, 0x1d746d0bd27639733866fb642ac8090a64243eee0ab0015feedb2868178c85000ce19bc10dcab6c2aeeb5a1d32d8ef2e38650d7ef3595642ccc8080066cc6ec5582b30f0d9f362156000075d1b42f49d8e5cce19bc10b3f, 0x6b375480800d2cdcc4e89d000ce72e3b17a57b9038ab00003ae8da17a4ec72e021b942ad9fb3989ecf0385db3c6d3410800d2b71b00636c6ed7ef2e5464f7471d645c8c1c32462dc9392f2664dc9f94729870000086db5ca, 0xc1a42b0f192191876320cf0b9ac8b0a113cc609c4409054410b58523a843e238ea19e00036c1521e001b836f0b8170006260ad83704d50d4daa1c660b5801df10300d44585c0ebac3a89d1a0b276504ca10e95bc42800344, 0x21a0000690d21a001d5bad21a434005d101c087431b3d080f855dcab92da2cadb8158f49d8e5c67f7599a5dbce19bf1d3de7caf99f4becd33671adb26b6e405b1b45b0769248d56cc59772fe615e4c244ee26aa015b05ea6, 0x67f76da2e99b39759b1e70cdf8e9ef3e57ccfa5f65d56c17a57e58312cbc98489db501dc67b9aa07a5f54a113fb83753c641be4bf5361ed740e30febb4247d75ace6c50674da9e43938a44f90d34ca48516c116948678247, 0x20843f5891753c7d6731793924340006d87a5e4001d2406eac8780070ae6b54e0d25f8770f6a7d4c0e35d37bd2e1dc510eb56917358bb235716526521144002e880e043a18d9e8407c2aedc5cab92da2cab34158f49d8e5c, 0x1c087431b3d097441f0abb7172ae4b68b2a2b34cd9c7a4ec72e33fbacd8d9a5db68b60dadda412d9c337e3a7bcf95f33e97d9246ab662cbb97f30af213b6a03bdd56c17a57e10d70ae6b4bea9c1a4bf0ee1ec3e2896f40a, 0xcde1ddc2b9ad538375392fd4d8741c61ec4187c878eb568289bf6b12f25110938b4ce2880039ad5383497e1dc3da9f535d664c2596f02a814411da82921f582369794ff38887800d42ba0bc80026e08d393a78aa4f887800, 0x43a18d9e84b500f855db8b95725b409db2a2b34cd9c7a4ec72e33fbacd6d935b7b48cd2ede70cdf8e9ef3e57ccfa5f610121a289b1b45b06c24850cf3245e467800b2a2b1e93b1cb8cfeeb36366976da2d8364cbc984e70, 0x7bd671d8be5cb8f999faf27d375aedbec6c6c99adb45b6f692c190121a28867b9a21e513118a2000275b4077d2faa713211c1ba9e320df25f84dbdea6c3c3af5d6110718822e6bb569a89d96b54d18a1c1e44288002e880e, 0xd65ac366bd1655a6b4bb9233c003386b77585100007c03abfdee653a66f259cd98d72dc0210019c33780e043a18d98a2b636c98d00e00003810e86367a101f5a8ce19bc3bdd1c742aedc5cab92da04ed956682b34cbd2, 0xba18eacac91765559325b8158f49ef3b17caf99f4b0c68ac8aef08f00003840d7fbdcca74cde4b38d7f665b810200197db107d6a1915d5bbcca5a6d8d43f6e2e4dda68aceacda5e80620447bc5739a7c40800d258180a014, 0x367a12d8b1a042c8aeab29b1b7783b83eb51a5f54e2642383753d038c837c97e136f7a9b0f6bac220e31061fd77a8b5ae28c52699c1814464206ca88f1396918a5c8106d16e1092664e71e2e9f0280000732fd0c6cf4203e, 0x6b9692cab146876dee422810242b0f0c8c3a585c416b106f804789612f7a080800730f5847800730f6c4180034ad99600341242084ea5c162c011161e7dd876325d6d645875ab6dc202bcd3a577730422c88100003997e86, 0x25edef5d61dc3d87de2e9f81b170d4a3b4a22cb58d252204054f2bc40c05839873000dc17490100003997e86028e6aa8056c1783480814001827531b301ccbed8b1ad08085915de07d75594a1fbb56343bdc2b70d9d8534d, 0xc1a4bf0ee1ed4fa981c1b3d09634370960ee0fad42b481f030410cf00003997e86367a101f5b1634085915d5653636ef21fbb428ae45b75fa1ded45d610acc2cdb45b856e0679a5664d0d855e86c025c0a385735aa706ea7, 0x43f768512fd0ef6a2db87312cd4ecdb45b856e00a33269ae15cd697d538375392f6f7a9b0e838c3d87c67eb13535910938b384325c737e536405e290dd3e050001b3d08c7ad439c3448b4868007342142f823ac0404006a9, 0xee0fad46a9c4c33f06ea725f84dbde1dc3d44c39882046406062791c439875c67192000d9e84b50f1486e9f0e60000732fd0c6cf425b1634085915d5028c51965820280000732fd0c6cf4203eb62c6810b22baaca6c6dde, 0xcb8cfeeb09664cbc83bda8192e682b60b70b8341240fc3c3ce3227e4227982e40936c752bbbae17609800056c1ae6960550ba010c12577abe96d622924f20180c542048001ccb7304c092d80240006cf42699b381baeb096, 0x464bf534e2c3aa130f37e8183ac878006526cc3b90dd5389867e0dd4e4bf09b7bc3b44f0f07319e00194af267ecbee839aaa0e15c629a8c8844f34014087748690d000e61fc10d000cbf431b3d09a66ce3290dd741e93b1, 0xc1a10cbca9a289190d8a113cd00412000644cbf431b3d09a66ce5d07a4ec72e33fbacd8ef5329b06259932f20ee0f8370265f85e6f48cf10443dcd05670b83421a9a289190d8a113cd0041300073d5c0a2000d5389b06ea7, 0x464bdbde1d41787b106a27021102185c2f25359590113efc93c8064b6b114954204800354e0d25f8770f6bad4fa9997dd09c4a1118b7e164ad95e459086003431b3d09a66ce5d07a4ec72e33fbac259932f273415812385, 0xc4d8375392fc26def0ee1e78a1ce2e5132221cc0000e65f743431b3d080f80a0abb71724adbd276397198d9b68ba66ce33fbacd8d9a63a7bcf95f33e97d8099a5de9218c8af532964cfa84b0a25e41dc41024d5389b06ea7, 0x7c05055dc9b701df1d3222b7a65e93deb38ec5f2e5c7cccfd793317d375acdb266c6259a2b347d97a9948266977a41207373415b0590d70b8342e1795358763216142279b104091e66d8ea57775c2ec12000367a12d46a9, 0x1576e2e482464456ec0d89d32ca71edcd04800337e71b18cbf431b3d095fec532963963eeb5db64d9ced83400480000732fd0c6cf4203eba18e80a0abb70092f73d27bcec5f2e5c7cccc5f4b0c0280000732fba1a18d9e84, 0xb7d66eceb660480000732fba18eb431b3d080f80a02404d5fef7587652f49ef58f762f972e3e67d2c3039b426956e00a00007d75cf66ccb701cc0003e65ec8ac0d896538f50fdcdc0fa641300002803997e86367a101f5d0, 0x1ccbec602464409ac0b1d65360996073bcba674d60743e0900006e6b76dee43596d165c3980001d9bf38d8c02992997d7fb14ca58ed8fb0e092ab491b881cedc6ccbaec7198ddbb5b9cda0024000d7eebb1c67976c39800, 0x7e2bf439ea9c4d8375392fc26def0ea0bc3d883513811564042205f4f20180c09f4b6b11495420e600097e1dc3c261e2e9f81b17289911156002c10985cd9d1cd385535191089ce721364f7873001a6b03a1f04c0000a64a, 0x218da0d2b6670b8994d550c17876320c6d4dac8b0ea8d6adb71061015e69dc9a654beee463000b117718d0cf00160b4cde56c7929ad86eb158f6e6daaba19d3426750efa233ce9e63575596098bb57218be8a218d2d9d5d7, 0xb903182205f00003997814c9562813699bca1bac135b659720860240ee25ad539ad538375392fc26def0ee1ec41a8905b810862ac22000735aa753b2265f7404285f047770219792029e40301808827d2dac452550821800, 0xba96018d07300003ac5322b040900a64a65f8f413699bcb7343735b6c61cecc353b7d66c05343b1015cf65b8baecdc6785fbd417c0058201ccbc0a64ab1409b4cde56c61b82bdd73d96e19a35bb30d4edf343bd22581232c, 0xbb76c1a010d00170adf5c16ca3cc0002402803997d8a64417d94dd513f9d33ab1acf3a782f80001d62991329bab60812014c94cbc39d5692227ecf3536cb672dc69940e27c003d50af7bef56996c76704f800b7d66daab43, 0xbab621f50f366402ae4096b501e0860c6735aa706ea725f84dbde1d4162af0f043c40e07510c60000399485f63a0918a014c94cbd915d56361ceeb5eb6b6d4edb9110000399781404817d8a0f363a43410b1c3b60840031b, 0xb9a0299cdb868b7a4632f264433eeabea1e6cc84b5a80f1741cd6a9c1ba9c97e136f787455e1e10408c87c0c2f2388730eb20319d3c88200003810b2204817d8e911c7acbc0a64a04da66e6dd6b1ac51addb76a766dea8cf, 0x12cd8c3c3395e56e1a2de96c031841385c4ca6aa8056c17876326a6c1bac8b09e6c40380643747105ac4792a27cf8078cc01062c0d206a1622080001404217d8edd62236341200e629929addb76a766deab63c7acbc13699, 0x156fc70f043417881c0ea20140018ed8d0f0e17135500ad82f5360dc122048561e191874b0b882d623c41be0102000070216440902fb1d2238f597814c9409b4cdcdbad6358a35bb6ed4ecdbd519f756c40f334ad98055c8, 0x164441c1d256e85e0ab3e408600010911c7a03997814c9409b4cdcd0bec76c6b22048c5079da80f1742eb3ea6b6d8c4b5b7b90d4ecd80a7aaccac40cfbaa20aebafd68a15edc30a102e6b548c9c1ba9f4412fc26def4561d, 0xf0c518e8f3042c8888e3d04d6374cdcd014c6d8e5d5bb56c6ef0a2b6f7219859b6eaf55993450af622dc30a0862044b097bd0028002fd10b6a1cd6a9c1ba9c97e136f7aeb0e8abc3d7a310097417a89e2e9f81b17289a51, 0xb622140a64a04da66f28a264402812385c4c15b05e0dc12086c106eb30d8c4b35343375ee485769766ec5e84635a22eae8a7e2a6b0ec64d65ad7081a748295e0805f0000281200e65ec51145b704200012014c940399785f, 0x600c0063d01ccbc0a64a04da66e6de5644028120a210acfed885f735aa706ea7c26dec40878628c598d8f3b6f756ef3306eb66deab32b1010c2180004da66f2daab041b90cdc9674d2ec58776342aeea88100003997b3f, 0x19069d2bb74710bb409eadc46dca053bd8c60d0098000480500732f65227eeae74ceac6b3ce9e08600007322048051978036537558d89fce99d58d679d3c00c0000e64402812014c94cbf1e826d3373421dadbb4c6d8d674, 0x25cd1dc59c206800001dd601cc880502402992997daa0878f413699bcb7343735b6c62590cd98b07725a985769766ec5ddcd081dd8d33ad11756ed68a7e2111c2e26580a6aa8056c17876326a6c1bac8b0e09d6b883080e0, 0xc1b89b09ea76f744db6ea60704bf5d0dfd2e09b4cde56b76dda9b63b0625b1edcd0f03e6eadda069ac681ebb4227f445eb568f6a2cde2839646d99345c52ea855db844c4f811b399a210c0060d25f8770f61fd4e1e0e9203, 0x140532532f6b76dc3cb5302600012014c9403997b2200775809b147d408594dd56359d039deb6a6d6edb80300000c1200e026c51f532f0283ceeb32201592b1e826d33796e6b5b0436dda9843ce9622cdbd504200305ea9, 0xb14c507980ac9404eeb0216cece2dc5c9c9d6b728026ca37619933ab2a028005566a9246c1b3ab897601300004803801d8a6295fc05014c94cbedbdc80f3559983659236b6dc33a6bf762c1dc40420001200e0076298a57f, 0xbb762b4cb16c70f4c01b20b96f49d8e4acbcd2b30599cc2d0b3100a0000399781404800ebfdeeb14ca74cb141e64340559cbc39d34267562d76ceddb0664a26cab5f675724018000077b80732fba18e9ef3e57ccfa40a024, 0x9dc04c0057f6f842ec1862c0359459ac4b0802a9545d654a9c56ac28061840700029fa652a80a9352b10e19ea50c2ca380a0003171c25560926a5648526e59b4fa21d54452d4c399e8c786a150b505daeb80a014001a8dee, 0xc2e88d88b0521619ac1ad86f8038622bf52404c055d4654bed8d2c2bb4092a3a21aa725c1519e04c0380006d8980980049e05209000013048872940145f8b08098000433b812000028bf0de021000dcf52063028000f00d6, 0x2f8be0b35a963d5fed55a82ec59cb45ab4f09355180e702e0d2ab2d4d4f88b4e17446c440100008da657c0022cd6a58f5a82ce9e0bb5abb545a2bf90226e48cbe3bebfb87dca2c7d30b2d51b81706cb5353e2c883a714969]
private def sub_c_0_6 : List Nat := [0x872110e6026000e763a8440004fb4c029399788218d3052001ced620860009f12a3d130069829000f186193e2557f491937622f42f93b81a6128f40260017f74d607d46a617d921a50038005fdc3ee5163acb08da64013be, 0x3b4ca78bfa04c14afdb06c114fbc6623aaef963d7a173469dd9026002944ee4380a40013e2557f70fac7596ef9ca3834d4cb5f116944785ed5da9d3191074b81b516a8816994aaf1a5c8c304cb5ef2bb812c1288d029, 0x63c5d87d6980268c0f507e026002d55a82d0521df5ab2056a4015fdc3ee5163e98596e05c1b2d3589a9f16441d25a684e1744736202c8701da64131462ce9e009a92588b4168e32b06c11e3311d577cb1ebd0b9a34eec813, 0x788fd26f07b088002d4b1e2ec3ec56a2234717e198faa10b4a77844b06d3ddfa1868a1100010b1b53f22d3c45a58c822000bfb87d63acb60f870e03b004c002d4b1eb5004dc2b6b59c471c0af3729841bca6a72604c005a9, 0x2ed6a1c2b7d59c47179e104d4b1c703696f24a1ba01a4945282fb4f0c40014330828a17c005aa2ec3aad58560003e9655a963c5dad5da8b55a66feacbd308c163a6b3d494f0e1cf04c5202ae17a4e89a43cd869e112b73c6, 0xc381cc0013e9b063e2d06e0004e02b0620016a58f176b576a2d56991f4b280984470a685beace39a470e8af3c209a9638e06f24a1ba37a4945282b05f0c55b9e33c40c737a2d87ba021580052b9e21ec318001f4b2ad4b1e, 0xf21cc005a963c5dad5daa204e134d00478009c5e24d0dc8c21039f5ea1e40011f1ca4f6d4b1e2ec18b4d3bfb0da8d7db520e61cc000737801cc006983d4b2ed4b1e35c40963b84d34010138bc0dd08243af5a4ee7c2a813, 0xffcaf08300165456a22102a529d45fbfadf4940820014e43cd65102000d1a2215b0ee9c8ca0f20007292a7c0e1177073788b49ea11b35ca04022ba2e3298398002543948f873c156a4d731e2eca074d3bfb0da8da92fb, 0x430d144159569af12d5daa7a92183d942c18a4445d3e58ef0293acbd308c2848553d493443e1c02623c0036e8c622c003bfb52c78bb586430d16cab4d78830ed45aa35cfcb06291a7cde5e0184107a620a52b23c52129885, 0x77e862c3285d46d15a8b52b2a56da688210a23c9fe0c0f6fd177bc013e93451230104001203a41440018f59bc4a0cc1ae4a12f7d5905ca627606d3b1db05679ac89f0017173b8970012781a8350006bad4b1e5a4efcbb586, 0x8bf42725097162c3ed0dc012e002871151620009f97563c38150dfd6f221447b746fa0a14cb9f0e45289452a4943102fd53a715ec5580050c23c478000d85704780050c60442800b52c78bb5abb546b8398e5d56b4940e9a, 0x10f08243b9f0e52b0a445d5934a8590c6000e516393f77f6a58f176b0c861a2d9569b6a2d51028bf424620b27c42c69cd3a1940991eb83460a3d5c854c956dd878c60014602a0540014386e8b2000f00add95d358954a293, 0x29094c640009123d8ba184852318005a963c5dac33bf430d16cae9a6a3a8ed45aa35c408ba93f2562ac4b8c625861041872985174590ab0004fcbae9ab52c78bb5866a2efd0c345b516a8d7102781a60139ea12f808634d8, 0x76b4e69f42073f49d6496819f0b84c09700107e598cf0016a58f5aab50efd0c176b0cd174d35112ef0013b94b2ad34ada85b56408620b2a734a8630c851ee7c2a13910edd2848b1b6f7d98a30f2276fc64800b52c7ad4230, 0xbecc5187913b7e04c0024094a324006983d4b2d63da963c5dad5daa35c409cfa3019093409826c3815693c87a71362bd813001a6ad4b1e2ed619e029804eefd0c345b2ad3751b526a36a2d510212e3262ec5f8155966c087, 0x6e8df4142992764a1cfa4a29417c4bd15a7c22eb28130014e2bd8970002addfda963c5dac321868b655a6e9a6a256d42dabb516a8d7102728f034c0275307a84bd190266109c8870fcdd284a30a4ea3c64854acb06858db7, 0x139a908fc156001652f51766288a2c7780119c00871c9426774f4a4e3529ea583212bc14082000dc1710280001cc729ae10404d0e138b78a0642eaa026002d4b1e2ec6b88169a77e862c36a368b655a68131c0a86feb79, 0xbac2ac6e8d3bc7ade0bde062c1cc0050e1fa374000132378296569a3921cc72a01d3e8875511431512c5da3c5ea0f563bc000e1189e380840ee90edefc0e21c7226aac820a84921a4e2ac6a53d4b064257e83050c7abd8cf, 0x42f65acfd6a1bb55af749169633c003085203740069abe162da88cf0003943981339246f052cad3433c61eab788b4a25e3214e39b6d2f507ab1dca3c06e801c13846278e0210386774ecf038871c89a927d6409812a84d82, 0x1790687c1720320030511b911a7c8a18a8528f00c8000103eb0511b59454c3a073d35a8c2138559cf0007aa107abce3e3c8c200740fe83bfc33dbf83e697848da2635d4f80ba3f2259220392ec1f60663f00f00033f4183e, 0x3200007dfd0118287d11b595a68a9e07531491ca2c703293d28e17c68a39c0628c53ac41338302ed443a1c9254e109d08e8960980000fbfa023050fa236b2b4d153c0ea62926a30841d0e4c2a790065f038411d12e05489, 0xc833e8baf01ba00036c5219e002feb9470ce0163b515f613025582bad78f5bc17bc0c5825000d3e30f5708e001aab55eae04c00007dfd58e023050fa236b28a9874d35a8f039c903293d28e1724209a4d0c3d5712e0a0e6, 0x5f6a6292634156e51ba0d31a83987b02a17749d79e1b70c1cd39042766129008824423dc7d98a2435312c19095fa0c0e02863d4518b5d613098485d4a1ba37ecabbb5e21928b84a000ffcbe8df000b2a3f41a7946ef1112c, 0xd3454f038746a203efeb94032bd5dd07e6e8128953e07084ea2582a1ec39a0d0080000207d60a236b28a98740e67241308e896128250000118287d11b59454c3a1c914e03efe81910f4274d6076a3a8da92f5774b1dc024f, 0x640d4990d82b9ccb2c0b13d077fab503e696d342bda5b4c270df3a959e0c0398820001b62f07300003c0c9b63d67bedd84a0004e0290192083faa9cc399336a208190001489c4310320027219e01e000040fa39246f052ca, 0xaf696d309c37d3bc788d96e8a870f8e53ea5cdd82201d20012032b1ca001c23e027c4a85d82a1ec39a0d13023695a61d7617812b4d08208c2aea38b03491746e80070a6dc55800d352cae85cb708f8303ea35f6d470a8f8, 0xac8e39c59c2070001c2d339866dc7980091302861b847c04fb569304e50685a2cad343a4230aba8f8055fca01d6001c20bc965a6ae85cb187a7df0607d46d470a8f8640d499087fb0573996326b02c4f41dfed8a0f9a5b4d, 0x1e80009f12a98612b4d576708f82998f3bfab2e2280708cb1dca61fbdf81cfae1a3703e1d850307089b0b8f9c1cf887a3831e8001cec571f2001ce83807000354ea7d4c0e1bbe0d25f8770f6ba6f789b4ba6b95ae4758a26, 0xba172c61e9f27c4a85a623a666db4d6071e7a8da8e151f17f5a9321b04b1f0fdce658c9b0d58144cc4e37e831e60006193e2540207a0b4a666db4d0461e63d000384179226050c327c020250f4d34119580aba8e2c0d245d, 0x3721fc0069a7082f2e85cb187a7ef735163f7c2f8dce6487f34d9ee1b0e4a77ba51c0a84063741d63d0006a42a83ac000c327c020758f41f446f05533595a68748ab08c3a400384179226050081e83cc250821e8001c20bc, 0xfe00074b84179742e5c898140206ebe027c4aa0d0b4c46b2b4d4b21e981f51afb6a38547c3206a4c866087fb057386c32c64d606eab13d07182ff6c5ad40fac6e78696d34788d9d39695ba5df138a873d3a91ca2184496d, 0x1d20000412a27c3743fc6d8744dc581a44e55862a8b42354ccdb69a1577f40384658ee530f8d8bdf81cfa9b8c34bf28183844ce05c06170905a5d33e2202e0cca15531cc343f8007fe4986c00027c4a8040e90fe4c08dcc3, 0x1cd0502969a1e211af73856fadad670ab6a2496f82f3c209a9638e06d2de4943747263ac0d52fa90348748000a581c78b8d1e83c4002862523d00061f1b03c40007f0111545a0e68da4dc8d429a6614b4d0abbfa11b0f8d8, 0xbfab39bcb6b70aa8579e104d4e4c0d37d2509282f8d21fb4bea42f4214001b74711fa001b4dfd59cde5b5b85542bcf0826a726069be92814e2ee7a5481a434800519a2aac3010fc000dba2c0f90001fc040e92609ca368bb, 0x49cdf49424a0bede5b5a6a726da457d19a2a884040f91f84290d937a153d2863c45a44697959a1f4434ed5cbba043d8fb242dd73a484801eaca08807d3503d400199576440005d0b968e11d5ce21e0000b14286843400369, 0x9dcb9973c17093049e4ed04043e4000084e57f5be92849417dc2aa15e7841675eed34938690fdd5a1f2f8a6a6f21fd7a52f5613e27d4ee5cd6698cc17093049e4ed04043e400199092124002a11c0dd075dfd70abcf082ce, 0x5e6e17080f58284389811b01e67f4d0f50017f4d0aa11c0dd1c68e94421487a69abdd7c2f88ab1d649c7a9301f23d40069abdc1f2feb85542bcf082ce49d7c5b4b796d69a9c981a6fa4a03f808d5a9c87cdd3a90ac27c4fa, 0x2fd7d88a8006d2b2b4d351be0f123fbd4222600bf265bec44c00160946444001c3852f50ba90e0003a43f8f558e3e60a10a2603d40007f828599ff0721ed54c850000a5a682338559c495352f3c203e4000e94421fd50dfd, 0xbdc2adc2b7d6d6d46f85f121c3e492ac75e6381b4b79251841ba39349467c7585f9dd3e87e8cc5cab9acd03e69244cc2aa48324563f11c7b497e8fd96b6aa9c8f2e023e438006033f447c0000b4dc4780016094247000180, 0x1d2000ba1757a8438000f51e23a43f9302cc42a148e621400074d19a2a8843f8f516839b1190ec191f4b34290a43e74d046bdcb1c55b8559ca867c2f349d8407a8001eb88c730b41d34651087f0104c1396ae594b4b4d046, 0x3a4b80030805c0b8003084524a4001991002000036b6fa47c9424a0bf53c9366d1d049c0034510a47093000481ac08f800c0e81da6c4f2140007487f011050734297de3d40007f1d28847a8f12150505a0e6c471f5d790e, 0xd57022924059aa88da295b49f66c66cf9039afa03d14792d398b06705a2304600073b1c09780059442b4d6076a34668ac7d788b4b196ab70adad671276f220163b94440f8894a6a9ab841a295b5e7654969848a3290173c9, 0x44d85d119211b96649ca081be0f9ea18308a002cab4db70c8191dbd272002feac759442b4d6076a2beda295bb2a335de1849dd1fd258ae9e03706e000bfb87d63acbc462d16510ad35a8da96076a2bee8cd158faf1169632, 0x2144bafe845118d16ca9848fe324ac0ae74b3c05904500153eccdb84e2c82a14ccb966c046000bfb87d63e9859788c5a2ca215a6b03b515f7a8c0420f0ff1f5e22d2c649ca8cd15a4f018b4d090aa4be6c045840ef80888c, 0x1b8b1dca220ac8f893538130f26209e1c058001c2aa171a928bb85f3cc3f46e0001c26640a815001a4b0401502a0000582c0580007084b09600074e2301083c3f8b48fbaae259c93c27921d519a2af1169632595a687ae07, 0x8ff0685712b0960024251c2e9068228000103a50787f05855d00c314e4db21c1f8058000748087de3d50787f16988e3eacad56f116969a87512f191c94e4114235ee70a685beb6b59cd443e3b30960b024ec563c074c6815, 0x2b3210fc21b8703700007f0103a50782c26046cb3431168398ac8dc9087e10dc3805800355bc45a50eb190dc00002074a0f0fe0b0538bb0543d873045d56f116943a8794568c8fa097828160000964b21d92b3471f825800, 0x70a7c2a68f51fa00036c781ea000db69a1577f40384658ee530fdef1e381cfae1a370bf1d850344c0e1c06177025a4d00487c5039e88b6a6fb2e37e551d22d8002cbd34d46f72fb542e51639694d6945f1383a285a074800, 0x1a6878e07d472b17d8abbfab2d63b94c3e484fae1a3db40d13038c2ee07159a00914ea0712e0014668ac0a1878c9761ef1fb7f56580708cb1f0fdef1e381f0d1f195889aff1b8c2ec7b15d3c1fa000f7e9aa3345644c0a, 0x3eb868dc2fca068981c380c2ee04b49a0090f8a4a3d145b4de379481d2370001662364c0160c3d3e1fc040b41cd88c6e0b6a663f07e8b6001a7c619f88154568c8fd19531d765edd344b8233851572b27c12533ebcf080fd, 0xc0e30f4fc8414e86f4d55159e3a46d0d91f05aac6d3dbc03bc3ed8148a1836c4651fb6b14131c55f6e2bed9b0fa001ced601fa000980b62360221884ad340b205489aa659861e9f0ff4cc55dfd00e11963b94c3f7bc78e07, 0x20121f140e7a2e99c1d370fa5203030dabc21972d9968ad0acd86000030e93912a7a21800101bfa30f4fc844363686cd3dbc0218305d51fa262c131cb335f5a159b0c000023007bdebf080dfd90eb2f15ac744ce01a910a, 0x1577f40384658f87ef78f1c0f868dc48844c6830b87d0000b244c0a187a7c3f80826046cb30b686354c2569a1b8ac24262c43629ea38abbfa01c232c772987ef78f1c0e428fae1a370bf1a93b0a068981c380c2ee04b49a0, 0x37089b0b9a019c5d0bac1a0100003002c91302861e9f0fe0205a2b008a7e10d8a745b0e03ed47aa621a561742eb0683e800d3e1f4618521e23e74d046bdcb1dc2a486a238150bc9be0bcdba297c203ae7b19f10c000db69a, 0x788b4ae61742ebab711d15a32434304861402b43e8002562dc300006a1a6855dfd00e11b0fdefc0e7d6b33b023e2fc160000101fc1669f18702a448604021f63eeae83188ea984aa67a6855dfd00e11963e1fbde3c703e1a, 0x58ee14d0b7d3ee4248438d422de8430000101f4f0046be17c40637d2102d8000860100b055ac70fe3e43e8ab000020165fd71ae147a1f40fba68f00ab000020160f10fa7830387f6d22a44300058f73c3f800b4521467488, 0xb2b604f8b13d07328398dc001438818da000020558b7d357c2f880c21181ef725a1b2000b311b2601296a8b416e000290f11f211af75f0be2b1dc29a16fa7dc8490871a845bd0ab000020160861562d8290f908d7baf85f1, 0x1e3a6af735110c000430d916fa686e5fd71ae14fa0b70002185b8d9d34d46f75ef6a4428b311b2600201661f0fe7d642c9418bb258c0c3788b490d8a78b30e7195151697cee5dd09658547c320b4360adc5ce68a56c6d32c, 0xbe17c4065ee4b44204300010c4507d8f70100b06c8dc28062878ab09061fefeb8d4a8e174d1f41e20024d3f41e20005a623934fd06e0000a43c74d5ee6a2364000fb1efaa910e9f26095ab6e23a66fd05b80010c3645b852, 0x1fd1047a000059a68558d96a2316f707f152364000a96d22a40069a15781ef85f10197b92d108156002190faa66f507a000708f82054898343c4000f71f62ddf6e23280370000080582187b8fb16e3c4558dc2809534d607, 0x8152245e0821040034d008156d46f70d91e846c980861ba4f89502c1683ce9991a872364000080582186e3847c03d05a623594f534d0ab9f0d443f8a9bdc3d0000861bae11f013e254020160f11e89ca1c9e4392364f0904, 0x6d58304100015646f052ca15600003222a32690558c3d575dae63f4986399261b60a50e4628ab0016100322227f464d25336a06d94936c41f30e0c47e9fc4a8b34599082ac000f4260219c213e2540234d0ab6a37b86ca56, 0xa9a3d46e000d3454f03b51214bf6774f80bc452ccc832b6bd41eb9419add06c8000fe2a44300001020843082000218a987410c000030183d67bc820fe876218000080582186e8dc1e84c08d882094678290b4c473e0628ab, 0x1e63d00001e0b6539bf8f3001a68a9ea30857f41ea487903740043b3464ad762d901054f03886d35a8c5a47e26059b06602a723646e5fd530486b30dd90e2fd66cd81e6d0e9d66d1bc370006198f23cc0061972e374001b4, 0x10da69a890a5fab657643b25668c6e45d26106a3f3e02e8ac06eac77803d080af5308e02cac9189e2b2ab599207af86e0000db06c818009063388a1010003e8980082a781c4369ad46109a92fd104f031a0c15eb089e4407, 0x58ee51e00f45964057a8df5e6dd1c33bab2b86f0e34b91c0f1893ac22413828125becd084e5f4202001a5b4dbee494005180a0140003990a01400037309c138000b40c0281755a3be6fc2e5dd04daab2a1112000020a9e07, 0xbfae35bc8be70a0dd252110bf3669f12f06e0014316b25e000a9e0710da69a890a5faf02b329890f4fa924d80bd4268a4210bc0016960c40a4b8000dc02c4b065060140ba804153c0e21b4d6a38fe2d15845d834375c2175, 0x10da6b5190aa73833010ca5b30d06c8dc7815986d0c123e04566939beed0c6e000189a68a9e076a37f45f0ff6fabfe9d66d1d0370000082a781c4369a6a24297e8821b8058960ca0c02817510126059a2e8b425d8086c85e, 0x71ae15088b41f5a69a88828684344592c19568cdf5f39b23e08080006f224620082a781c4369ad46109a890a26046c6e0b486926c86cc91955b6f993eb963e190582b7036afe83d05cf446e0002cc46c98037188020a9e07, 0xd3454f0390a06e020970dab70c82e5a9d6463b9ca2b015a31351ead1e89b2a13c41950dd6e920902e10bacac5ea21dba46b2004947a000a1c3b8770001b80dc620082a781c4310a5fa3fc80ead1ba4b8005fd6fa4a12505f, 0x1e837056c891ec310436a3084d457e882ac34e7060ca5b31f9c21752571f663cd5443aa88a1c83a68461cd82a29119730237eaf3c4b2f532008c0003718854c85607d340207d0b425c36adc320b963d21a10d3b43287a000, 0x3b221120f73693f8970001e83701b8ad1ec310a990ac0fa68040dab703b9905cb047ab53926c8fce10ba92b25d3321a9e40460016e9b024150b00bc49011f48a12e001a68a9e072140dc040dab70c80773c0531492cce98, 0x640721088dc1e800036c491b8002b2e9a2a781da8ea3bfa415beaffbfc4a18f53c06e00004153c0e21b4d6a3084d441b8c415a3707a023bfa0f47fb7d5ff6549434b25d4e69d0ca63cb651247c36808c006ad8fcf223e384, 0xc04310dd8a006ef031a2980b246cb34331b21781b800d314e4621bb141832b0808c0e21b4d6a36a44297e8828fef80ba12c2cb1f510eaa2290e47a184106f21e7d2b04a16673059001a69a8d9592313c56556b336e26a8ee, 0x8f9221108fb9fd0e42f1c90b2000a9e07c68f0004086d35a8c213525fa20ab30c123ebd420ac67915a8c485e000e534d153c0ed475190a5ea611ba59520c2b1a1df70b200011d652840aa050082a781c4369ad4610a9ce0c, 0x6e2d0118082a781c4369a6a24297edfd20b65648c4f1583feab5995661cf569301ba17800023aca50804153c0e21b4d6a30840df569304e51fdf00260b37f41e9057917f80e837001594a147f7c00aa050082a781c43059, 0xc0ef014c10a10e61284860a4f0cc620daa9e19c000f41f42d09849b7a2130260001e83e85a130936599580820115b416d81baa9849d6cb0ce1318d4858592c05f84c00175ac131b2740009513eada3d0004c99b531c6c800, 0x27800004153c0e21b4d6a3084d49a890a5fa20acadfe158d0cc4df77904197ab74276000a9e070bd8d1e039406e2d07d023aca5081540a01021b4d6a3084d49a890a5fa4c06c84c5ea19dba59520c2b1a1df70980034d153, 0x6e3e82f394c0f8d09db4b780a6165ac7aca50804086084d48852fd1044f1e42f510e61179b7470ceea84e1bc3949e4711218836aa79120002d189060d35a8da58fac0eeb08905009d7d89289c6857d0890001f407879c07, 0x225ab4a00d98644f8338ce2e85d4300a01882b643023000e52b2942d3454f03b51d464297a8676e9654830ac6877dc338002a781c2f6347280dc5a0fa047594a140a0102189d91293619e4412a27d0c8890002a7a6b51823, 0x5a150c2b8002eae13055ccd5b8b02f000d3454f03b51d464297eaf507a21d63b94780dd149b8089f9281f084d7c0dd3d5a11db666350da0980034d6076a3a8c5634324a0dc000082a781c4302381450ab28371f42d02f04c, 0xd468b42f50a0aee15beace780bfc942a15e7840a5867aca97627e4a108b681bab7b42448625430bc00005a7c2240003048614031033800d34a4f2503ec4b9dd3d44fbfae52f75efb4381d4a34b641426fa057a4ee295c2c6, 0xc94210940ff56f684895432880007d0b4047456bb49b560fc80087b160020a9e0710da69a8ea30c10cc620f69122b61912ad927e02bd7c6faf017fdcbba04a07fab7b4244aa193d00008df90010f745404153c0e21b4d351, 0x27b5941d83b0003e9f90010f654c856075fba68a203b780a4efe44f07c0df41c5f63c0ec000fa8664ad50dfd5e6b69c2ace0e784028ab30769a8af83b00126df9001a2a54f03886d34d47518c49130cb648574badf5e02ff, 0x12e5100000b52a4f40003b01008c263f20021eca9e0710da6b518426a3ab49847c8fef202ba5d03a0fb418dd0000201184c2a781c4369ad46109a92fd1040ef569301baf21e06342780ec002b01f42d24d823a2b5d82f008, 0x7e5455a8882288f208de3028ac78a54d925e25e9d94400169b65b76c665140037d2509282fb6915ee15c6a11542381ba3796a2208a211b28b699bb12f9b2510000772953f4a28000f6fca8ac7f8f8f112e83e448acc2d31e, 0x63c36a2fc6ac463b67747c6e8520118001ba0ec040230981edf95152a781c4369ad46109a9351214bf5c2ace780bfc9eaa15e7840a222dc46502e614b0bd80433b842eb2502f0006fa4a12505f70ae3508aa11c0dd1bc87b, 0x5fa209f907b5277f24644f07d4249811b6960df41876a4f7d09cb1e13e47c6d40209d21902d6575ab685a5042900ec000082a781c4369a6a3a8d7e8237e40042603b1ba17afea93bf815dca44fc940f8420374f5a0ed0939, 0xaf4128a4ee23708490bd412e15c0031e0b6e95e4599290d16cd857000f0011d1901054f03886d35a8c852fd9b021d46c87b2b49eb334b0ab3b9e3c7c19abe826000781a68a9e0753149011a8c4444fc04086d46d49a890a, 0x1ba0034d6076a3a8c850ac6860defbd3c59a19c0069ac0ed475190a5fba0eff34b06f69acd9becdb4506f07879017800509a4802303886d34d475190a5fa15eff34b06f698df421a2815c00509a4f490040866a4bf44131e, 0xd3581da8ea32142b1a1837bef18483067000f0284d2723f21c1de9a2a781d4c524046a309fd1901021b518425ea15c2f31e1ba16de411b29126ebb59b9f019c9085700047f4d6076a3a8d7ed149dc48433d9b63b3784bbc4, 0x10c0dcc259b790c60a40c11bc0034d6a3bfc178c205e000f0284d2707608f4d28c2a781d4c39427e020436a3214bf42bb741833b86f5fe6960ded31be0ae00085607d340218f6550ce4e4df0daa7c32ab2c3483446c6f000, 0x1ba0001be9ad46d2c9fa228fc47c851beb4cc782d8de7943254784e0a0152fb0dd0000ede069a2a781d4c524046a328c80810da8c2135121542693c870ae1798f0dd0b637aca8acb32e9433c6102f5969e0570005d1f0607, 0x93c0c418800d2c0c418800076f0011a22349a68a9e076a24280404ca1215e939301bb654565b81dcc8191dcb4d91aca1059809aa82600027e88a3f11fd34f0146153c0e21b518425fa0dc6ecee182b197ad6a790c780e59b, 0x16808f4d3c051854f03e344444fc04086d46109a92fd1044c09e3c80ae0dcc2139918368a141a0ae001e00234444fc980822a781d7ee9ad46d4b1a04c278f28188b41f4e51a890ab2b7f89d8ac686c796f5f8bee2742b800, 0x18359acdc87291362894bb8b4c0c6e8002a7a6b51b4b21af0303a98a48a3165b9458e8889fb515fabd4c22f370cee9ba61bc3926437c34aca182433f009c1d9d606f0003290286009cfc1d60760de0024606f3081640004c, 0x1683e82bc9b076435e069a2a781d4c524046a311113fa32020436a3084d48852fd6960dc9c8da0b21bc6ec0a86837896162c281bc0069a6a37430a8f8b4360a8a5ce37ccb2d3581626378000b41f526c0456d1e8bea64c0e, 0x4688a8c9a4d3454f03b51d46428043947818d165c45530a329203b0983e85a2b00ae4364dd760df656ff0ac51ac7adc4610ce3b9903238140aab293b02f72eb68f453a8126d1f8a895f1188c4a0e37135e0f7060ec0004c, 0x3320fc1f8002c03746e800730f746e8006100c8190007320c819000d061683bcfd0de002feb7d6d22bc0460710da6b51b526a24297ed95bfc2b2cc84c7901dc2dcfd0ae002feb7d250929c6b854222088db7625f36426000, 0xc0e21b4d6a3084d49a8afd1040ec702a1bfae35b4b7907add1c2b7d5fe85c57a112509282f8576960dc92d96b6ad098f5a122566ede86f640f208d94a2c936587dc00643741f85c1e8afea0d3fa58bd01d8002c129c7a000, 0x92313c7fd562060f40038dbfae1508aa15e78416713f6a2bf5a2b42ad4c7acda2e9b36782d832084170001601ae1080038dbfae15088e0542dd34d35110459826494b324a9a1432ad42f0a50f89b20fc0002327e69004153, 0x105666dc139640c8d1634306ea36e5e4aad542549b1ea4e4363086790f02ab28176e81ba9e2f5928a74ba5449244d41f80007788ca022dc15ab41193fa32020a9e0710da6b5190a5fa20950dfd07a85c1f85cb3249559d95, 0x45a8889f886d461f64a5662e847e0d5650dc50a432c60fa0034d153c0ea61a8ea32156d6fa5a15276f59027a571518370002543c61906700008f4d03d780a31ca2c707788ca022dc15ab51113f01054f03886d46d48852fd, 0x1ec8688700054f0383f68b6541e8081b408f4d3c0518b1e8c83bb9988ca022d27e2188507d5ea21cc238018240e84c1a45f42a93d65192ac03e8000474641deadc1588c3383d2a781c0403f1b5a69a895b68af0146140, 0x2a781d7e90ad46d45a90860474649fa22077ab70522dc46502e603d7818d14603f68a56eca87d2cc21c6b86e1955961a2934486244fbad046000374860dc001e0153c0e21b4d6a357f42ab311f58c1b8370007c06124a0d7, 0x5162b509c1a0760022c9428343da448fea014781d80001008d0e13800c061a83b7d7e3141dd79d5a4c139254d932209f0f187208c000234384e00435018bafc0301876e2085a6235944c0b360cc04366f603b0002080469a, 0xa338306e8000462087d1c92361bb55bc45a446a676320fa0029993e4431f437000104021a803b07a3e88daca07e0026f81907a000041e06a008c411304e4b292a03bd9322062cce27c0ec001380a45ed34a5435a2d15803b, 0x8662b64612f2772203fe0716c4f40069a58e4ec235ee70ab391026a30f8417993b001a6b038df1b44e49d800b96b49e20c35437f5b4b795e6e15b5acec209a9c990fa0a4488841725e000ccaab2240003e8231046e837515, 0xa334549f0dd0fa21e4d83fd34f11695f3b964f4965b93464bc5b145c0e428c2351641656dc0ac16c00163e9a08d7b9c2ace4409a8c3e105e6514000089101ff038b616c0001f8dd0fa21de2519a2ab4af9cb227d26c04060, 0x1d6c09274f611e0005b519a2b5846eab00fa21e4d83fd34020a2e0721421a853fa436166dc0ee64172dcda9d86ab749013d8676e4620cabe6164001bb2572049e80010c21e4db451b565619859256164000ad3470cc97800, 0xbdc3fc82d950b2002e5a6a6a2c7d275cea1e7f193946000165bcdfd6d6b39c2aa15e7841353931c0dd1b4b8d16d4668a93e1ba1f443c9b07fa6a19db9189224960ca91876ae590fa0a4481f4174194444288fc0f7c2995ee, 0xb219ebb5474364de420590003755807d10e4fa8c8b625e166561742eb2302c80016d4668a93e1ba1f443c9b07fa68040595437f5b4b795e6e15b5acec209a9c988f3764ae4612c86902ab29dab972c887d0522440e0b946, 0xb7052c0000816c3fc82d9528c001b4dfd59cde5b5b85542bcf0826a726069be92849417c70374d3408c415eea90d46f85491d6bd25f8b600032ab2c3411e0024d82310530cdd576254ac2a3c8443619c0007d93608c6eab0, 0xb730cc650c490c53c0016693619c9f0fc90886e5651511f466b0887046208965b98686eced5cb96452ca68e05437f45b3740e781d7ee83970528a5800d345170390a308d4590595b702b0a6800d34020a3145c0e4286d320, 0x2037b85b35149c86ef850c1d6bca7a07300002303afd2143fc80d9520a404001660cf45447d19ac23f09f087936022424ac43652c3014f866312d193b16c51b03afd2143fc80d3928c0028a88f10e53c3014f00146497887, 0x6412e1a95ceb056e1960ac2b7604df313b4c40400067a2a23e8c8875a476a595cb25e3f09f0080e65343014f8664ec398005a476a595cbc1830eb0e9a1c0a86feb696f2bcdba3856d6b3b0826a72643e829122201cc7b177, 0x9872209f0aa001a68235ee6fad44605f10ce0001fe9a0101f4438592cc19e8ad1911e519691da0e6406f70096a2e50060e00b20034d046bdcdada8b81be0030048aa012002595d0b97a6811882c0ebf4856a3642d470a8f8, 0x4481683bcfd0ee0001f8080b219f4d047c0e9dc2b837d46d2c702a16e8218852fd04620a4dcb8155455f90019866f8955a6910528550009360201f8590cfa6b03a7708e15c828be49417c43351214bf41188286822e6484c, 0xa328070611000046c956aad56804550000b20ff4d0080cf81d3bb6959c7cdb5b85542bcf0826a726069be8af08fa8da9086214bf4118820aed2c828aa1f47248dc2a288f203b9b41806928ccce0ee0022ed391883000003e, 0x214bf42614ab33698ad93b00008c411c91544428a8b099c440000aa3923e93bb6959c7cdb5b85542bcf0826a726068040be49417d7e823104442671a427759482dfea78c78880004ee22c602b33680f89d8002363e89f221]
private def sub_c_0_7 : List Nat := [0x29a000702a16e9654df14b6845f89294b000108df099b8967991b15b8052c000080cfa6b03a7727638150b7417da8c85683bfc0f9a5837b4d659739be2fd7116291c6465107a29d28c00143170288000702a16e9a6b03b51, 0xee440439019704eca359910a2b2ca905116fca0d48c15a1dc001460b6c7804067d3581d3b93b1c0a85ba0be6a3a8c852fd5660f8da14b1580dca6db830ac8ca247f29ea74a30002c12a4a7800d3581da8ea32142b1a1df7, 0xd340202c867d477f703d6623e2fd9684890f360608866a24297e823105665a10da15856ecada663d17ecd93f44422c3b3c830906a461422200009811b2912e04580007fa68040590cf81da8ea3214bf4118824ee2f92505f, 0x4624d6411530002083d8335d4f2cc494f0000201f8590cfa6b51d956964403bdfdc0f5988f8bf65a12243b9410cd457e8231046fa5c2cf1f4c741f59bcdac783c05e55d0781986aacb4aca5800c44104088010820003b83f, 0x90f3634d6a3242218a5b4306e536b544f59ac78a9be07e460e4453c9363e8a58000b20ff4d0080cfa8c3bdfdc0f5988f8c108252da190a6a22b2dc320110ae2e5d6a63cc8ca6acd06f13e43cd8ac8485a92fd29f186a2142, 0x7c5882c1be158d0c1b94db715a9668ee640c8d709891118c15c537b1a54c304825ba8c6a251516189019cc3b74b78ff82a2a90d6329e70b00030cc742a8001f915da893cd189530000fc2c8080cf81c3b8c1bfb5988f841, 0x70a685bea486a351d895f0be3aac8490899ceae09bc2124e35bc9284949642f9e6a921640003fd3408c410080b219f03afd215a8da88866a41defe8c1c3e486b348723f5926c04817ecb5d811008252c8d88b93621c80cb8, 0x8feba841023c48182dd05907fa6b51b5201181c43351214bf6ca94d68b7f83bd990797f565e9829e0cc8f9ab62444079d140780028c2b5220001b583c066c481e0004906fd89077000ac02c27207fa681188201011af7067, 0x63d66ca594f2a69641452f2aa41442c419182b41e000acc47caa8000543da2095300008c414dc0c88028914f000eb0568da794214a580004620ad36cb37c802891100000043d858066c4a7381ccdb66c3b800a2a1ec2c130, 0xc0e42b51b4b06ec49a909f0b20001fe9a0460201e3b436819efe877c0fa8caa94d59a0f00000110408f1207ba2a1613913007fa680447f5d4181585ba0b381d7e90ad462181e34b06e4e43bb6b490c484506a7918c049110, 0xb70558002ce6d6df5c2aa16d2de4941055e7107080c415a9aa4639327e06aa194f00038429853001a58298530000fb41884b4f7298994b0018d6fa0920015343b87700152f178770000f01f68389e0042c03fd341180381c, 0x6246fc493cebe82108f31ec9420811e240f74553913007fa68046075fa42b51b21640acca58538feba8302b02256e8a7a772ad51dddeab5a41a5d5cc10cb5c66e15729e001b82df2ae001b9ea40d21a40069ac0e429900da, 0x105a0dfb01d14a000068a50b20002c03fd3408c410080f78900083c89e0fb41b1e0b2e14d0b7d03ac48df83629f7b833b510f8ed2f85f15d4424842a431b04efaa1271a45a2a2110780001e44f0021df188590b00fb4181d, 0x6e8847080eb6f49a9272127260685283e692459893e80a253d232e78333b9f1ab0a904580008231a3e9751131ef3e0a78006f2dad67385542bcf0826a7277bb4d24e6fa4a12539603a07d2457fa45645551134af3e08b000, 0x2b200190323b7a570005951c0a85ba2fd56766da15c424afdcbf0990845640010ac0e0dda2da4b336e191b15b8e53c002ce6d6df4d0b850b09c89803fd3408c045ee0ced443e5f0be242484059826a85c6b696f24a1252f3, 0x6240208b03fc0e21b4d6a30784c045051138f20acb1ebfcd2c82d96b4a5f87c41a4d831056ca0794a74185422b2001be92849417dbce9ac0ed475190a29f654acb4b20b666d334210b66e0d0c4238572e480323d6f6a3112, 0x2b2712a163057eb484a547b037541713a2c0000cc9b12b20002c31207e458856075fadf41e69a010de49424a0be56627e4a07c21082b20d06acc8f14b2bc14ea30b81738545c8001c22e45c8006dd1b0af0001c0a85ba058, 0x128c3eeadb72742442e800732244488000225246204d7425840036b23e201672c72520ff4d6074ef87f51b52010219a890a5fa685c28584e408c4154d89f9281f0846960dd90156d06acc8f5f4296c7829a0e77733444830, 0x1f58c02e800b921a828b85440686b22ce58e9a9beb6b728e05f1413c38e0896a776a24c18f59b0061748f5bda5c448acc7f97c0582e80063c27045351104022e25c90076e2cd8ed5c0176de8da9dd3f4de8fa6278c26cdca, 0x8febcd31e101720000411607f81c4369ad46b39b5b7d342e141e058260c485cac7729591f14134d4e070e3822c02284e3c82c2176cadfe29ec782e8000a3a6845394d46d480460710c4297eb6b260209a58372b817652110, 0xb04c01fe9a04645b03afd215a8da8b520ba0740fa48d077fac137f07cd2c1be12b4cd6f628b925ab9cdf58db3cd09b2305132504acb002c007c0000b54058000603ac656400286282504002c8ad24b4002ce70a9dcda2a1, 0x3d9b40e0269dd66c2d837bfc0980001cd3411b03b4203d9b50d00810c4297edfd58e01c980231053ba3e05bbf4dfdcab5313375987075638e10ba94904ce0160eb7172098002407c82e4006985963cc9e14e3574502e800, 0xd35a8da905d0380f80f66d2157f4980262ab59820c87b37674a6b450eab345cb0e8fe310dd83115c098002401722e40061d69430a5b8b9000ffcc987500011b03dfd1825542084100020803846c0ebf404086d35a8da905d, 0xb32495fb8375ce265dd8c4200045ba026001a6b5183789f7f84e31e29e07800046d35a8da9008c0e2197e8071040780e66d07c1741309c0d453ecdcb26857110d0414d93b82dae16fe5fd8a81c00020803846c0ebf404086, 0x274c684b5e0cf40980003f0b00f00f81c01011b03886260209feba0c603c04500003e1613683f0780718900808d81c43007261a684108a1381a8bfb0fb0567848bfd7418c078075001a6b5190ac0ee52a6d566857104e491, 0xa28c855c31e4d96f6cdbbb2dac3c3adc0aca1420d54327e224002409561d40000807e0f00fdfd08c1600e31204da6b51b5221581c03d95272570df34b1b5726d33215c0c7aded9b7778973c0752977d04488a128242c0dd5, 0x27422848d98b6f1e87c0f24d91a045000732254450000b04c0448f111c2240003f03e11b4d6a30b00f00e31203d655a5b5201181c4310a5fa01efe93004d3b8609552435982084817f21c9c95c79022996cd81b5724880de, 0x992792674d744219032c84a2ef684a000742eb095890001655ca0c41b44e492811200dd047000112ac07d05807e0f00f81c62411b4d6a36a581c03a7226008c4169f18702a448f13f0f260d13f2576e9d64c999c0b6c0dd5, 0x1181c432fdd34a744a41a2855943048c7b43ed11488a2436ef98640cb209693e1a1427060e4a2da2540008953a1613608a07e0f00f81c260e802331203c099580fac0ebf5390231045d49f92b1b62b898c82be6481694cc, 0x260e8044846c0e01c4a8501236087c26c53a2520d142acb232a12221280004503f0b00f00f81c260e802369ad46c480f59569602303886214bf44acb21f0442cf31e12a0004503f0b00f00f81c260e802331203c09844ab0, 0xd3408c4100807807efe846c0ebf75181c624078448fa114098470901284a89f392757338320653c87866e01c0000fc0f8460b00f00e31203c42b03dfdd340204a0da2ad666dc139c942644e3f71280004503f0b00f00f81c, 0x3c3368959a399d1f910d19490f24133ad1200b9a14eb1ea19432051a640980036e8f60980069a6a37baf7b520102197d9747c008c4118419c887554ce3923153b955acc104240bf90ef2196d640bc6240f8000b09c89803f, 0x443afd881311180b80003fd34d46f701c258fc9f00584e44c01188201007c828261f4724554ce44346500aec78812c1300007e1609827203807efeb7d2509282fb8d70a8440469a6a37b88290a5f64b1f93e004620a209bb, 0x30665862a202aa486b32b890f5126c04b000fc9f0221a332223418320cdd01e00007fa69a8dee21409acab45b3313e48d5629b7beff00810cbec0e12c7e45d1f005826008c702a1bfade5ba01d566615e410319c11c9f92b, 0x10c09acac4f29ad16dc320b969b0173941dc0f025cce154178130009b4810a9c350bc0001705807fa69a8dee21409acab45b70c82e5a6cbded0c44323bfcc78a794d038020e484b096001ca44f10c4b1f91e126310483374, 0xce235c29a16fab38849080b304d50b8d6d24a179b744222bd256101d6620c2b7a30c938692a4832455095b614a41c81b41964eda29a6c2de6ecf09a3ab524e1aadd04c0000e12c0b09c89803fd3408c410086a37baf790a, 0x1a6811808c0f7c2f8846bdc19dc29a16fadad6710921016609aa16d2de4942f36e892b080eb30a619351157271f80d2b005d4bc17000600de6a424a0bf5257a02e000070960584e44c01fe9a04602013607be17c4235ee, 0x6a37b8040ffbfa42af7c897e4f823f248794e80258f8b056604884b0017f5be92849417c0459520ad2c702a16e89b14e84bb92578b755a096002feb7d250c8ca20f40960013913004620867221d55338628477904b92403c, 0x20a0f02585e0c91f87d24875a0f0000e0542dd04297e24a190002fb13827aa683e2b8acca585e0000981fe9a0b04c13901c1882b417351bdc0207fd951c0a85ba5ef096214bf1250960001303fd34160982720383105682e, 0x380001fe9a0b04c13901c04c3105682e6a37b8043f2bde0f04701e29a07eff44f728d48432fb2582086f9838fcdd07d10675a0742e81d0000201f8582609c80e0261882b41769a6a37b84310abde4b0ba3e0bfa3fecab4b, 0x6ed0da281ebfd6e18f05b640b7844565a0aa755d632a665555c0260008889781d00008c4100807fa682c1304e4071f01747e4098620ad05cd46f75ef10c0f0ab08eb96d0ca688803a33910eaa1ee8de670c52aab355c505, 0x825541181cc1420b56afb970405156a321409aca9392b86f9a58dab93699702b863c16e793bb0781a6fa03c000c870fac710e55490ab8a0d414d50ca11f7fcfc83c00008c0e60a105ab74d6075f72e080a2ad4642843808, 0x5c855013000039ab70501d2808b4118820100f01ee9ac0e404136a30fe0fc25d19b986ea852b004c0000e6adc1421c1188286736a61d1511e768258001b42389cbf20020fc0001cd5b8280e8086a00f01e000011a6b03a77, 0x73056ad104021ca0260780f4a2809012001a80670780030fb9403850116e0ad5a08c4100804c3115fad2377470501a4a3330ea392a992d43165ba2a7a6b03966d46bed3b955acd2e1858bf58d21ca83b0839362399ff, 0x78003508d504c00004b69bfab39bcb6b542bcdc2e104d4e4c0d37d2509282fb8d4226847037403850116e0ad5a08c410080780f74d5ee6a293af85f10183ac84cb86f484a622e7a6aac27a50ca140983980c000a18a8826, 0x184051503c2808b404dfd6f2b3950af370b8413503f09747282c8653af80ba632c581600069ac0ed448560157f41688ab76842b0addbd2b9686e484b0000240400c152070a022dd5a08e852b01f94cc1f800788b495d505, 0x140acc2d5991201701800900007356e0a10e074061014540f0a022d0137f5bcace542bcdc2e104d40fc25d1cd35a8c1188201009a5c13b0b06d2a6c4fc940f9a58372aeadf4185abe93c98f0420d21080001cd5b8284381d, 0x16808c410086a07801d8ab5941f4dd0b7a2b3e30600c0002080401cd5b82804b5007a02400023039828416ad012020060269717f5672a15e6e170826a6f20744394045ba6b0390a2024ed1503c07e12e8e0421886ed62903, 0x5a4f100610ac0e0245a5fd6f249c1f80001388c5a4597b4fd01d8000389c804e2316808e7c5474420980000c01388c5a0231040203e8dd3745985b93ea2b4647e561c193e256484436073038860380005b14503800004e23, 0xb335f46d5953092823f93f0f62b8210000760271181c2602d00400cc0e21a3e03f09612c00519a2a884048b40384c0872d27880200660710da69a8afb21588c2159915836aca8d79411fc958ae096002876c30840028cd15, 0x10cf1c0e1308f9a697dcee2149c8730231054bc136ab5a412e60842bfa331be9284944982fd995ccb942c10b609634210006dd1d82c00004620b5581c4e412e671e1019a6b03afb982b49e2009c464c05a00810d1f085042, 0x6a37c00437dbe242084c13542bcf0824e0389c804e2316808c414f804c887551b599c0980001c4e403004e2316808c41008c0e218211b50973e110eaa99c1080004236a07139023105aac25cce09600004e2316802006607, 0x384c13904208d7b9c29a16fadad673510f97c2f890921016609aa171ade4942f36e8845256101d6de93524e9dc849c98cc14a0f9a48265a444df912c05c61456a22346a920cc3bb6c41c0e00001810af704659da69c29a1, 0x3819f4d6a36a581c433515f642b11a772ab5981304117f21eccb2d9b02b0ad8da2b837ae48e2642ae23523126b200170000380334d0080cf81d3bea32aa2fc2ab2d10cd457d809c46e9610d1404c0000669a01388c5a008, 0x3694e4621bb15d1fc962ec20b7fa9e31e05c00017369bfab39bcb6b70aa8579e104d4e4c0d01c010030338be49417d391a4161a6b03b512140245a599a7c2b0ad8caacb6997631ea74104002720122d0ef9a426e86c0400c, 0x28cbfa964800f6bc16ecbe07600004e231683dc7dbf4084001693c4d560245a0231044c08de329861040000cd340200e067c0ed457dea301388c5a0b03489c8172a1bfada5bc8be5e6e15b5acec209a9c981a0821315983e, 0x1cc2d01188207f33a609c90773f66c8e80f049b18599092acd2cd8dc8e42c2c03b00008c0400c03819c1f882d57338e4cc33c86d4048b421c2fafeaa1076b4885607d3588c730cc24d666dc2e6640b84a203eb96389362ba, 0x15807eca83b0000334d00803819f03afb0462081d9302364ee5c03b0001080400c03819f0388601388c5a0930772201d800bfa0700400c0ce2f92505f6fada457b8571a8474d0475a5aac61ea36a581c433515f642804e23, 0x4c0000482607e0334d5fd03802033e075f6acc1f1b408e38150b746a21305f6a3c462d01b94d0ae444c28410017f5bee6d1d00fc000091680ed3911a07600020bc4019a680401c0cf81da890a01388c5a03bacc09acc8c9, 0x684d44566a32b6572e4b21b7aaddbcda601388c5a5010f74faa311e07c0001d80801807033e0710da69a8afbd4642804e2316809950dfd6f22f8262f370ab3959e1007c9a8da03f083656cdac5238d09c20648faea07bd11, 0xb7b6998f59bb2a0eda90865f6027118b41c0a86feb6917c41579b7470adf5672b715f84037a6a07d804da14b0a657e2c8f73354716d0c42383d0b203b0017f567385542bcf0826a0380200606717c9282fe9ac0e42813599, 0x215a8d7db5110cd4817026b32d085615b2b9656d35c963cc86cddbd0769dcaad661b4304240bf116cb40f8de0eca3c648e279027c655652db0909f92b8760200000cd340200e067c0e42813599684d44566a32b6572e4b21, 0x7e0016438907c00005932076001e082e8400b80013005c5dad582e0012789982e00008c045ab04c000060082ec08c0000c0116a80f800018022d401c0000258f00c000022d4809000020410230122d31180cd3407033e07, 0x6c4ededca61e99ae04030a11f9180c84a73c0b18b2ab5090210000104082080001008eb28ca788b2859d845880ec642eca54f181483e07f60c1f0000d8bdc1f8000d8c041f000b52c7ad502e076dac1f03f07600184134, 0x2e130000230100700659546094c6403bacaf1300be02e8fc83d1849581e6c32cc1d33fc2580015a2ca7804700008c1300903e10406008038b2eb2bc4c031647b95847c66a8e69a008efd0c58650a01c850ac2b6572cadc9, 0xae0000602603e02020823189656b28ca5d98601ad098be3a8d74403f2130000080460ede20c878d5f6b28470961302b84b00003004d9584956911081c3117e9d0e302e15c0000c013656b28ca27e4ac63c3bc3117e9d0e3, 0x38032caa304a63201db13ba23289a963b7a8fc01807166b1014cbe098164006a15f2130000230116641dbc4190f1abed9508412c621bb18e28c26222b096182c13f92412c003c4c02f80ba1840af2b243ac90b0001ff997, 0x44af2c2d00027e88a3f05900008c0f80904c1040659968b65622acbaca328620580a0f2ddd89f39ebb3072228061600000904c08c04313ba372accd65194f101da3019094de357d096165428b3b080457604b00002413008, 0x8412d6569ab0ca1403ea368ad74ad803b7ac3ee00580b216c2392b3471f821000aca32a1dccc912e6c2384700008c0e59968b5946543b9982c42388e4da9e82ac5519a11c000410b40d42d80001a1682d000c09a4703143, 0x35c04e9984b084000820feaa612c000088b6429650b35880ec643a30521587204700008c0459907da69dfd8650ad142115c084000040230196641f3bfb0cd1403a8508400e5a042000024130230100300e01f627746e5599, 0x835175f9058000c210b0470000700f823010024653c458e109c2b6b59c8809491f4d4203082f32d0b2b4d3bf43161942bc0214d45a295c4ee56dda06eb933348f042000021e20428b611ddfaca166b101d8c8004e8c29138, 0x704880b405c2141742e80003e08c045996d647c4004259c11d63929194f134d004b0ca15e03452b89de99bb47373342e800aca32859d8447c1e82c45d9982b6510399244d49b05c00002d84039072000f0cda2567ae74ced, 0x87286c9bc830c80002e85ecda174002cbd5a176d55a8b56c742f00093c8542e80004c0700f808084e51639a16d6b3a46a20ac8e0535047466e08b405c0baefc2e0000380980f80891ae51b5b81084b38239a1ac8b1d35233, 0x88b83d6585d194f130fac777f5fc59d84588190d70a1d63022b221290f49e848657619543200004731cf59fe3a12ee4d45b27166699cb807ea8ac1865000021dfac4b082ceb2e0111f1747b4891fc04c7c99e8283149513e, 0x11f1747b4891fc04c6c19e8283149513e87286c9bc830ca0000f82601202011841d3293518445c1eb2c2ee1f35c286638d9881ac4f5c08ac884a43bb0a4f95684cbb0caae6f2c4f69c1326b86500007c0600804c02526a30, 0xb9565751b52acaf10338a213e23c3645d8344fc370000460210c58668ba6b51e1f912238098d80e90522a93e0d800020be030815e4d487091599cf8670000980f80901019126a30596176b28ca7898070f8b3b081e962065, 0x70311526e0f0bb87c50eb1811591094877600432a80e0b80000f80804c0270fb9408417165c450ba9351960f460e04320650dc28758c08ac884a43bb00219540704200009811808013a6942a18b0cd14ae10a00e56ee4b13, 0xae1700001c01808c0f8080120982e3945968c9c0a4d4601750c58668ba694295c00e00edeb0fb80428addc962772acaea3a4e19284e18a724fe503e02e8610338c382821ab33180b80028c2dc0c80000f826012e5165a32, 0x80b4a27722343a0380000c04c0200e00904772589dca0076f6caafb9b015e84d2723e3241da3019094cb1875570102940e553027e9f0400000240f82601008f4d285431619a295c21401caddc962772acaa4d460172438c9, 0x214d14ae15b006d4acadc9b7ac4d87dcab801702042090eefa93c060c85a684e1801c1669ca6da842e15d5fb9fd1f87bb848fa038000230100310c58668a0ec6453901c88a7f80e00005efee1f58eb2f4d607d460397d921, 0xb8a3ea6df48b613a95bbbcaa164002408a01700001c03e03020808012312dbdf661e13b253bb573956958590014e65013f0ae00004be02e861041b25a57954200000460200602601207c0e698085a6802218b0ca1403ea3, 0x3e02413041010b2d6505d0aea49690c47288c9c0c4549b83f4ce1f0c8165a2adbb06041aba12bcbac5aa1cf0cee84275f6be81700800070837e4d0670000980402301810404b94596b29193810bb49c2a8c40c81c42c89e, 0xdf60da2b23b801bc0001f038c3d93ae3bcb701ab86f00008c1300969a866c18840e0c4c3700004c08c0480c082e5165aca464e042ed270ab425b461808015c62010b3316d0cd2ba9a1dc495f4cab8c4273ce77616400023, 0x23a004510609400cdc21759445ec67d300800001180803807c130590dd66565aca0bb49e84cd80aba64200575a4a483206f0b96dd87b14b97728380732e25b24d04000107e550730014615f0700000700f823b33928a5b0f, 0x107eb98730000731287000008c0401c03e09965aca0bb49e84cd8841665848590de1c43205c5736ddf0b0f628a96df86f0014e42baa52ba70437800010fc8198a20b20001301f01202222aca49b83c2c86e080fc83dcb6, 0xa4e15437c5b6ce1d9f907b23b2800d95a0de00004acb01cb282e842a579543a8577c05d134b250ec0002087003807c13009728b2c072ca464e0622a4dc1e108622d2376a4833ba10a013adb9f261ec51705cb1b81cc5c075, 0x8e5138aecf70f200004acb5941762db670374af2a8767c05d134b250f000004826082021ca2cb5948c9c085dd3015c622d252419e0d3a10a013afb1173d41281e876000fc83d91d94006cad01b0001080704089f246ab595, 0x200ed180c849a18e2dd990c55f6ca84c6060a43335036d6f1078100016a58f10273979433066000021e36335a4158316321c95443100004602293d099b10802a80e084102cac4f0de1e2cc8596121e45101013a04000071, 0x2f633e9804c000f80ba3f2308c943c000018311692928bf4ce8c86f0000300c006a7317c620620000240f826011a6565b940768c06424d70618c3126b098c0c148666a06dade20f0980000481f04c08c0400ed3210a93969, 0xf0142dbb0fc9486648d3caac05c3a87602e002871190f0001f01744d2c9437800046fc80d8c98b61880001f01209811ac790f36284be2ac911565d95098b282ea4dc1fac4e78620de1e0648579408665b0017085d495ca2, 0x5940380000903e098040230840380804c58f21e6c5097c4e500ba4d706b28220c8c6618ebec5bb32040000080120982081c03e08c0604201c040264879b1426b2445c1e8c3589cf0c41bc648578b631169292a5619e0d3a1, 0x992790f7a8109d4ce8c817001324f7d6b09c000208090e06ec6223d9c3309d0ae009c0bcf904c0001c63944e9ee0b800010a9b13c3b90cc62249e7017000020132cb5941755c8592ba1bddd0a1020000062cb01c0401705d, 0xce0001705737618a6104e05c000271e409c001492d257e6928c806a8e1880001f04c02622a4dc1eb2c50e55d62ec10904c00002013023012e516580e77eb29193810ba10accb0902e06e9582e19215e93ad25241572a84c, 0x8163115f9bb0c506a1990458404c308f901402800046bfa1d4054207741f8c8d7fb6926a56166b545d8b55ab014002b3d750ea4a89f3e07094cd0e0c59eda7c8a48326e51e1c82a1ec32e0d07500126a561470ea0012018c, 0x9d2ec071a828d00400000877f4e5491bb18983301433181028151040263e4cf01718a4a89f4394364de4181b000c964d1742eb02c0b80004603020808596039dfaca0ba10b0fac702f16c0dd2b0980b837b092b415c33bd4, 0x2eb288bdd3019e0cc2caa674502050eb1014000042cb77eb282ee1f0201882b8830df4ac2601000007c0402604602622bbf59493707acb0bb87d63d391886ec0d9ae142131d1d581b331f58c5b0207be0421241d9284214b, 0x702e0da804b65af893553308c5a70ba23d5615d6b044001866690570016a58f1025f80506b2c208c000045286a06da5c01305c0000400903e1041300e77f115658425949370780ab2a0428a8b07e52d88e8180028da50384, 0x4434669cabf5a4a4a7c0142cc39af602b0017f5ca2c7d30b2ed4902b556a0bb5ab39eee9df1482d19125c3830285492902b02800261be70560ac0002d05779c1580004c07c048084a6ef89c05249ab2f0fb9458e06422013, 0x43d6a4815aab505dad59cfc1cee810948970084001380a530f55eaa2549a4bd9ba816b11a8292033115659a4444db27f459499210b35a92056aad4176b5673f073ba0425225c02d0000649c0524d3324f20161952da61c7f, 0x49a94c9c3be05c548221ae39f8cc0a64460ae0ef32a3004000bd852270064158213767866d1a38fd30d10d15a334e700bc45893e00a1661cd7b00a0000324e02917b4d311565db9374a49a82c48160b6638b00f6db27f247, 0x1760a27a01900002011846d32ca825d83a675b88d021042003558c38733006a0d3bba084005338aa30c0c8000950c41eb500280028ad190360380000b4280280001f01209806008728b1d65e9801cefebf80a0768c064002, 0x38024043946d6e051038558eb39356105e65a16500a91a0500cb5036c04c0c80003e02404041039235ca36b702881c2ac759c9ab082f32d0b2805014d32685f1413a6606461eab23424cf03a00938e2e91ca0430e6940a7, 0x2d0e51b5b816012342161f594028070210280649f515a3212f0601302e3600500003807c0c0060b013a662794f772ee730f0420000401f038025ca36b702881c2ac759c9ab082f32d0b280548d01c0640c0060360380001f, 0x460302080a430efec3345d34d454295c0076f587dc0b2a008d0e1f21456ee4b13b948393bbc0008881c2ac759c9ab082f32d0dac8f88025323665ccd0d8e6dddd330658300700003e07004808004881c2ac759c9ab082f3, 0x23d3fe66abf5a5454585470040000f81c01808c04009014860012ce58eefec3345d34d454295c0076f587dc04c456c855c94eef000222070a9ab082f32d0e51b5b8108403a8abf20f74ce3f83c4560380000904c07c0e008, 0x1c0380050e1740380000c0bc0280500003e11d6700a00008c0402603807c0480cc3ee516380270a685b5ace6004a40a91f7022000d00ad34efd0c58650af008535168a9dcadd952b972401b13b7b72987a0eb8098807047, 0x944efcab02b000210010fa15a888d1dfb01c054988210500000482603e07020e4a61f13d89db6c3e2404d09bbe96dc8607302ebadd8055b948343c441042003520d002e0000f80907438c2a81500009804b135582e08fdd1, 0x66558846000385590420000a03800903e09b431f2b908418a5bf05a0000e371050000040410380ec0505a7e40043d8021f416c19e4a1089b41448c27e4ac15c3604205498821000210010fa86c0380a82104200004627, 0xf62c0012c762612419e4a4db0d40750514612ee88490014385304b0000241301c626afcda8bb0f62c0012c770a6856711e084119f1435b5d04c52112a0a124000280100700f8267e4213430330b8108231bfb916b98a047, 0xa0b2f4258c4572242fa0690960016457209600011808c4f288aad860920000400904c0700f8230040ec23849444c4c3dac770a6856711e0841181b3e2bf76ba0980e61e2900bdb79e698a2dd9908e00013009038afcda8bb, 0x2564fcd0b8558eb39f1413728dadc085a06c6fe46801161454010fa08f51c2489086c0385204ba0b6fc278470003842784f001a582784f00007c0e0080820088930f342e1563ace7c504dca36b703235f90010f63e852017, 0x5a478238ad44468efd8902620385201797b3cc34ab9be811c00008082fc800b7d0760282d1bf06c685c2ac759cf8a0982d0f60087d48c08e124238000104ae46b6b262ed024849000020130090824798980a7e40ec3dc8c, 0x788b4a0982d23c12425e271fc862c30da042000208021f42400b84b0000203000286c0385201797b3cc34ab9be805c0013f445218248000121040403b014169f90010f60087d39458ee14d0b7d6d6b3a469bf06ce05f1413, 0x3c23aca9e53e212c000080762b4053ed9123da510fe918a2cba42908e0000b14286e0d80000e171740070000460207f218b0c36816800082024118080140edca2c77e41ec0085a042e14d0b7d6d6b3a469bf06c11dc0be2, 0x76f42bc6d34812c8f26d0ae0028cb9b09615c000230102b4620210140ec0154201c0d9f6847097a69dfa18b0da8da288eb2a3182580008208c040c404350856c891ec0281de1f797230304a2999a68023bfb0da8e64aba, 0x412c2c84b0000240e059b977413691e0b2000208080e00980480a076f291893590356a58859c94ae42e532b6e1a44d9f2b7ec4c2c8000389b48905900008c0400c01207016c891eda68023bf431619a890a68a56cae5c9, 0x8824b02d80006d0de4612c0b2000040410121c0052220764fde5059060478f90300000202081c04c0291103b27ef2818a6d0af6fc2c80093c9bc2b8001ed2241684b3494663684b00015c23c7228405a5102d15b22462021, 0x51b45d82a0c20881d0551ce1cc1b4379184b0308000180883380e02a1b039800c33500360001696a6d50b5074154338000460220d3e08289a4a2984431619a2d950c2000040fa81416477dd00088d82d82202a1740041a, 0xb2a6118c3c82aa1202400001808c0400204419c3b0360b3230151042e90d5dfa18b0c674dab4510c556cac833081640000c0100883380e02b7403987577e8600395b0ec003478ec0ea0030cd450e60000401f0120840503b, 0x1d5095fad237751c2da7702a0c00002301012c1080a0760087d61f3494649fa22060174308590910682dbe02e87866d23699cefec30d80582198c02c00008c040414444fc0503b284411f6c8cd34efd0c586d465d1a2886]
private def sub_c_0_8 : List Nat := [0xaa1223400e0ec38e25b6c0d839c240008d15080705d000025cd848ba04782c8000389b5cddcb09000018236877324f21ef99c0c0000230100300481c077a69dfa18b0cd44853452b6572e4803b7a0c08f26d0600007d468, 0x7473e463cb596055c0d091f67c839cd89089804e80500a0000280d0d80140056c3170c0360000180201d8fa0601663405d01c6ec2d84804419ddfa1800e054ad8730c20000400c03e0241d8fa0b70ec11067075324f21ef, 0x140ec30a1b26e0140580500007c048570d802c8f073b6002c003084e01cc0000b4e802c003084ec1b00001c04c9cc06a6d0af6b82b80093c9d40680001807c048260821c07d3948d0174072bf5a46ed7605b15c4b011067, 0x1866a7073000104010fac3f324f212c3e283a4644b3437ec3b00e1215082806c00008c0469a77e862c36a368ac86de86100008c0400c012070150590171b48269a77e862c3351214d14ad95cb9200c8f5bd4da15c00008, 0x960840503b004014151420ae1b039ccc3c3368f5ce900a000f24c93df3a4398000460200602603e1040e009005a69dfa18b0cd44853452b7654ae5c9006c4c30dca61f700364cc37668c3054279420c892aca641cc3486c, 0x342054280900a0000118080180980481c03e1041082c096014958ae0140ec010fac3e0a82bccc86d324f212c0e6039e5e9a77e862c354203cd44855952b856cf8dc900712d898610ed7298789041d700d08500d80000402c, 0x587c0292b15c1b21dcc93c84b1e58500b202e671ef77e078f8d9500a00095c3b2eae130fc680baafd690502f6a4a5605000008c0400c04c0240e01f0823eb4d3bf431619a890a03c56eca95cb9200d89861b94c3d075c0, 0x46c16de502205e078000080820840503b0043e82582c00b0280f4680ba3bcddaecba02b8963cb0a016c1101500a000208080140ef0f8590160c0958ae877324f212c99cf2cf7bbf03c7c6ca81e0001040402c0960840503b, 0x50b5340f03003c000180590168da1dcc93c87be670300000201dc680ba0395fad2376bb038cc93c87bd5cd2e1a20b0778758970e9078a727d2128e1370900c000026013742e8b130580000404150a0281d8fa3494649fa22, 0x9b47ae258050000200102100a07a0502a50a4101814208e1ce36859998120dd80ea840380043686a784240003494663683000010404285a9a0281d81e1882b6510477951c84c8685721701819b05e078002407b00c000008, 0x2a3bc6c41403c0001101502a00011808018e534d00477e862c3285d46d46ad10a68a3b8ad971b2a00ee4c84b7a3b47bb7491853041cbe03c000d192b47c1ea4600e0000201080200aa140f40a0544103983001c02e661e1, 0x77e862c36a300e5357d90a640c86cadcab801218db37b64120000fdb5ebd19ddb20900001180800b594108ca5d8f130080a07600b0fa1b26e02e1bccc25668c0769a008efd0c58650a079a8d5a214d14ad9712b9212e4a0f, 0x407825859a8eb134d3bf43161942b51214d153b95b2b89b6e486103c0001180801809804841aca3287d43799803b4d3bf43161942b51214d14ad95c007726deb1302a122e53ad0a612c0000903808c0402603ec3d89e9a, 0x181068c9a4d34efec3285d46184a6b2161e122e048d4ee0cabb5477762ee4482d8da0780000c01008c02e01788078d2519b0951f4d3bf43161942b51214d153b95b2b800ee4dbd0900140002301007002bc4c020840503b, 0x1807c7d3943494649f81e028f48310220ce0e80abb170ce0684821064044ec8010960001301c03e1c004d099b0c4df985539f6fd87e78cb99e8739d626b0964482d8da0c80000904cb2d1103154a788108000460700f808, 0x1807c7d394a9b559428129220501105c0ce0ea5d386a126ec08e180240005a05c0b8002d4b1eb559541d0550b80000404104787d639a16d6b3a4692923e21c0a08077e536caa0e3f332c29d157e4182dd4338aa0b429800, 0x98e3da4482d3e312c3b00001807c130090960487d3945961200a05c0ce0e80ab818b94243623206a1b00000c0821ef0c0357640d4000d9ab01b263cba0e67bc595f98d01b0002363d6e6e76ce98d01b00006109012000008, 0x3eb868f886446536281a263f331e5deb113c1a8959a31068243c0364624d4104257983d812c230240000f808038c3c3b48caca8c0b1c270f00020ed100ec0024d88711e1d8303e02586106bc3410c1c8390001b35630fc33, 0x24000101eb3df31c100001b356276ce9bf31a0100000100700601f04c02420823004016cc8fa09614c360b026e86f4c2cb024c4f0fb9458fa69dfd86d46184a6afb642c3ecadc00e41703383a39e0565c38623ee0684c40, 0x6a12c1004b000021df90a0d8000048260460218982c00a0087d599b94049b459504a0534d586158d440900003e0980480c082da04eb9404419c1d2cb7031711926876409400023b32014010fa09614c360b00240500a820, 0x255aab559d78952e03c82a8da04800692c0981b0468f2482a05ec850f2000060410f713dd90330e40000482601810565a320d96d83702189e0803d8337641b80001f018024130fa02808965b940cee051903aa131700a825, 0x98e0a8000410e02128a8b07e52d819a36002fae5d1f20d20a80001f04c02406023058014010fa728c4c0906c0280882e06707473c0aacb70317284c4046412edb06e0435fc105151612d91b4ba0e4d7d54d8398d0226403f, 0x1c01400c03e02743679d3c210160fa7280501105c0ce0e9c3381a121566c0e7055610310210dc1c9f915d9761c80006e27eb2c248720f69a25ddc98b61c80041f96a1c80012c40a1b80002aab0364100ef0eb12cf59ef, 0x21f00002603e0a03800902873e205d0109a1b3ce9e1ce0aac20620dc1e65dbf20f61241500008208e2d86a3f21e400023011a69dfa18b0ca14ae3450e4000028020241c80900001008c3969a77e862c306c6a3724ad872, 0x1b331e659eb5053a61b87e00169efa9950fa0000601f012098118021f4014090720280882e03a0aa0a989815596e5033b8146473e205098b8e1963a22b081881086e0f96dadf83597716c3cccb44ca083b03606c000089d9, 0x6c0087d0050241c80a0220b80e82a82a62605565b940cee05191cf8814262e2c7a9b9297587e9761ec5991d06a1fe042265041dafd87e001a967187f00009804823a9a1df18e4a89eb2d190728b6432fa09279c1f41ad58, 0x4ff79402800018024130410460700f8360043e8028120e40501105c07415415313596e5033b8146473e205098b81f83ccbba2a2c1f90350660051b5b63f2fae5d36754c26e044c8b6e1fd84b0f47f6f41a80001807c04826, 0x8800081d509992790f7cedd324b00b0ca0c03eb4331302b0d8105d195ca093dae3aff3194001200007c130090043e8028120e5a640a0220b80ea848550540558983606b324f201625832a5b1ef0c008276cc3b972ba1b280, 0xba3bc3aad252512c06bfa01a0006285e8f9a7d10eaa22862a418bb5610e4bb273b577680680d00007c380093de0140c1e49920087d04e074154095cb0403bc0a875cf312f4f0e70240000f82804c0240602300a060271cf, 0xb5e0480000803810496016194180f24c900a0087d0180e67be76812076029e580db977401626d5d70da5e8150b62402806801a00004041018070029380240290e03b79009013cc93c87be768730304b00b0ca0c00093cc36, 0xd80613ccbe99855cdd9e19b47ae5dced9d20ec0505d01c080000230100301300903807c029e401ba69dfa18b0ca175186c0e41d003b45c68bf5a915b007656e4dbd626c3ee55c00256ca733375e96bc0680004c07d8db3b, 0xbaa0374c0050043e9ad098b060d17e8270309e6661e13d73981a800083a683a0279ccf9cce92336a4ab556ab90809c003ffa300d01a00000a0087d0184f3330f0cda3d73b674c681de1d40ac3c0480000e00800a0087d45b, 0xd0cc4d87812b657559a35eb5f5fd8b0377a60d80001f0380a00482601808ecc82cd0cc4d8780dd30016cadc00256caeab376bd6bebfe3d5e80d6eb007691a640c279b07796e6cccadd769054cd50ea7c2183500008c1301f, 0x30034010fa9b7331368350000a0048260460234331301a0b0105ca049a69dfd86d46d75908350400000e02303e02413041018c3c06e980043eacc83506d71c4f1f980d102439cf9b0b7a8491806a0001400904c0300e01f, 0x6d16d36cbbad6170100000500701181f01209810072d32c3c06e8604973971d8300a060010fa3c3368f58364da9f6b5ccb39f1001b800011368f09eb9da4ac028185d80087d4370ba0543d4348340ec1b00003801410072, 0x13009c0380001008006bbf430a143607200e186e495b01a0003801f012082e580d00a0087d0180489e73ccccd3c7866d1eb9db3a6340ef0eb0f22583a1ce15406800050070068050043eb430200e40601a9e19b47ae74837, 0x3761c4574331204c40511e02e13d5709db6c04400041022134621bb758034000230100301300903807c028021f40340369a77e862c3285d461b039007c68bf5a2b522b600ecadc9b7ac4d87dcab8004aeadb266f6beeb2f4, 0x58eb39356105e65a002bc02700180c48d1f405e4482d8284a89f43c8647bc8f4cc02e00004c3326247aa101700007c0e00804c02420b130043e803c8d00af000c38558eb39356105e603510168342f8a09806728dadc08c4, 0x9c1cc2385d02e000f0cda3d616276ce9014174070170000200f81c05002403a2070ab1d6726ac20bccb40057800180c48d005a18088173c3368f58589db3a40511e0ba0380880001007c0e028013a180880700444910385, 0x5da45002800010b1c010fa00a01dc2ace91af013501800d8417980d02372d3c8171886ec104cc1de1d6649ef8780080006d8d20800000803e07002807780046e5a79440e1563ace4d58417996800c0624680202f3300b0ca, 0x1a001492d257ee10ba97b95801c000080180700f82601210411b79bfadad67385542bcf0826a726e3dbeb6915fa69dfa18b0ca175186c0e49417eb456a2d4801d95b7b2d187b13b81728095d5b64cded7dd65e8d684c520, 0x542bcf0838f1c0dd1bc8620e22b80380d9180eca50110446ba6f4c71940440000801208c702a16e801efeace70abcf0838f0e2310dd86215c0364614a076df49424a0bede619c5d1f55966f011000a49692bf7b43ed23d0a, 0x542bcf0838f9fd41489024000de6feb6b59ce1550af3c209a9c9b6921e8dc10000010024118050237f5be92849417c702a16e8de41d94a9bc3e8110140940193c83da8496c0b800012020119bb1897f5be92849417d67385, 0x1f63defeace70aa8579e1071e381ba48c9245901a800082020048230180143d0ca7883dd10b69bfab39bcb6b70aa8579e104d4e4c0d37d2509282fb8f1c0dd0afbcb8b60eca50979763e813800010070100fb1ef7f567385, 0xa046feace70aa8579e1071e3dc7d82004972c1e0279fd4147d02206a96e4d83b314fb545cac08411ad702000038556835000093255fd0a209c1380005001408dfdd0c092b2d840f409c28835a9a3d65102400002004820, 0x3471380ebdf120f2e0d06a8141ce614cc0d09e42b8200000201301cbfab39c2aa15e7841c78055940887d5cb040045f6a8b910870f019e01e8d423d050780d52d82408411ad700f001052054ac08afbc538240000201301c, 0x1f40881010d284058138590168dadd1538771b47f00b00000ae58170405080b00502350a1b8b804e000015cb02e080a101600a04403279a850dc5c02400002020e4ab9600802dfd59ce1550af3c20e3d650fa04403c56a22, 0x2509282face70aa8579e1071e381ba3795940eca54de02e0000400200b7f567385542bcf0838fb9605d650201f40880b1428e4090059a4a324fd1b41ab7454c7f030016000040240057f567385542bcf0838f00b72c0baca, 0x2954200d0000500700480200a045bcdfd6d6b39c2aa15e784135393017a180b8fa0444481054223c0e44381da0a02c001a4a3201837236b7454c1003020808000006a326911b441b7454c7f03004000004009046016feb7d, 0x291b4239048820080000200b7f40880bb080687d02203a02c0000800a8fab28cabfab39c2aa15e7841c788f07611c0744103a0000400901808c02b69bfab39bcb6b70aa8579e104d4e4c0d37d2509282fb8f1c0dd16503b, 0x1e000015cb3604816e80b01f13a4100f0000a00e009d0c4488f542048002fed15160fc83d8181672d88ea360920687d022b7454c0a46d08e4122080b00000afe805017454583f20f606059cb623a8d82481a1f408add153, 0x190934170561c8112bf8110000201d80a59403c0000b01e02c0001101e05c0d58401e00005811bfa3e81102001e12aac0d909d0d27480f0000200100b1f57f41101d0220801d824b96b74901b001e058a11589024f65143b, 0xa3202c0301988ab2cd22360c41bac222227f87f4c81135c73f0744077405d654a00992ec3c88389e0440000903e098118410108c06455749b8cd974fe0cc3dc0b80001207c130080194640580603218ac213f0401be50230, 0x2205e9c807035a60dd8c4c3eb1c6001b866410e38133aa752e701b0000202081c04c008dd8c470a68646c33742710e304d09f6fc0d0000101040101c59403c058caaca1e832b8591b0d1d11c40a39280b80001007c04826, 0xa49342b0170000200481f04c08c0780bd326ba46a3019093414e330c67fab745bb076641f81700007c0482601003c0880bc3eb280bd390e201c0d44549b83c0d9cf099ac695d6457321e278400200400001f0100080580f, 0x9401aac0d9ad60440000804602c0781002e328089ae91a1946403e9776662d8100000200bd6519404007811016b1e1a45d52c0b4328130ac1480880001207c1300802003c0880b58f4e4621bb52405c60433208a5809a30, 0x2c78c40adf4124f383e89eb6f09c3214235e1d80b8000180200481f04c104118101f402dca2c7195596c223e0f423e63aec0441703383a39e4acd1a30976e1a2024d8b61e43e1f99979284205444c0543c0130000407d014, 0x2b7416e92092404c0006e0ba06c0001c03e00805e1fbf372ee802c61ea0ae74053b8068000080180982081f03808c0482239f101ca06770247dc32305960e82e0fa58f2ee2d879b327e665d4d89f9283b8840d689841b0f, 0x407d0163d67be638160000980f8280e0024080fa1b35600882239f1001d0559d33b40d46802b743436791de1d74f44b1ce0580001f012098010130203e80582239f1000bcc93c8058960733df3b40d01b0c401c06c68, 0x2c001ff9220260000604104c0240e01f046008080fa01787dca2c70220882e06707473c09acb70ce062e5090ab1011901627e88803062042f281507c0dcc4e5ddbfb6d16c3cb0f04a12e65df4b9c89834a3fc2f270d9011, 0x40440503b0203e8d251927e888030627940801102f062056e82dd2406c2408060000301300903807c1100b0754266c3940cee0589815b7ec3c0b5ce7a40c9d88150000241300262787cee013a060e00b1b202c0020fca8, 0x76310dd87100e0345748c00e0000400200c0440503b5ba480d801527a0586207100e2ba46016000008902dd3600549e806902e10baca22f6c185750502c000011b0240b75ed0fb2b113923c82c02f116250a02a00004041, 0x1d515a9a35000e0000101c0126c2e85cb224ab281b8107001c0001f0380240100bc3ee500801100c05ae5dd061f738ee00701a09136d03a84ab0d93810700180000800c0440503b1955951f00e87611c068000100180880a, 0x2000004002038036e580603002dc2c8d3880500700000401c0311d1661ed6e815a0a0340001c00408c1301f0180180c51501787dca2c7d326c2e5dd0058c3ee71dc3bcb8cd958364601c0781959711602a26c2e5a70762b, 0x16602f0fb1301b72e5701394cf7cee02c3bc0065b07b58e0407d40544c1d819aa63f20400000208208c038060302c28aa367e40048ecb61661ec05e1f3b804e81c8294cb75c21750565ec165305ec7786799880a0cd531f9, 0xc0000e01f0040202080b58f87c03515160fc83d8181672d88e80146c01c06dcb058c3ee700e0260ec0500f08f20a5305a1f48e5c21752f6f7e984410440cc3b001000036e800e0200380000904c0082082300c47403bf2, 0x2c0000580c02200c01800028044085ca02a0000980904cc4c0a00001e04008dc9026000008720220000086c0200000580d01c004ad80f000004043bf01c000008084300340000600ed4405800003a680380000202011d86, 0xfa8c0c8000020140280002c00c0cdaf0060000880d028cdc0b00003205801dc0028000090110296c80880002a0640181a02404800016b2a0680001803e0718781900000c0b017b7a06000001010a140b80001c03403345, 0x447d8f4ce6024000018115e80880000e00cbf41080000b87c1000000800902014000004040040080000581401ad680680003a0680ab5e0340000581d130058000160177580580002406eea81d000064073520360000080e, 0x6015800060000180c01c00471001000006e1403000d3000c018000060440980102e03c0280700c0740f80b02c0980d00c0100240100d0461040a034024d1ce29ea80aff14c509090a280180001c0181001100606c09021, 0x100100800c0301001e054028530020000300100403c0980400a078008000080140d00c010080038140820581180d07602804b84179549dc39c35c6a9a3804000901d50090000156380700000c0300e032a6403000]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3996 95 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
