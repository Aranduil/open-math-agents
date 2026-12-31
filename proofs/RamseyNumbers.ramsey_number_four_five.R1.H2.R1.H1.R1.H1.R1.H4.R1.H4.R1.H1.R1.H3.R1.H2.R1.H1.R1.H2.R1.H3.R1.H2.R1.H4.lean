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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (148, true), (162, true), (33, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x3e04b01d7c92301d7a9230277a223, 0x29063000230630000b0630005e04b, 0x68063000620630002a06300049063, 0x1002d18b00057163000371630002f163, 0x1401728b0c02d28b0c05328b0c01728b, 0x4947101405948b1805938b1802738b, 0x49671000356710005d471000514710, 0x498710003d871000516710004d6710, 0x4da7100049a710005d8710004d8710, 0x4dc7100049c710005da7100051a710, 0x4de7100049e710005dc7100051c710, 0x4e0710004a0710005de7100051e710, 0x526710005e4710005e071000520710, 0x4d48100049481000314810005e6710, 0x51681000496810005d481000514810, 0x4d881000498810003d8810005d6810, 0x4da810003da810005d881000518810, 0x51c810004dc810005da8100051a810, 0x51e810004de8100049e810005dc810, 0x5e481000520810004e0810005de810, 0x494910002d4910005e681000526810, 0x3d8910005169100049691000514910, 0x3da910005189100049891000418910, 0x3dc9100051a9100049a9100041a910, 0x49e9100051c9100049c9100041c910, 0x5e491000520910004a09100051e910, 0x498a10005d6a1000516a1000496a10, 0x5e6a10005e4a10005d8a1000518a10, 0x4dcb100049cb100051ab100049ab10, 0x49ec10005e6b1000526b10005e4b10, 0x4a0c10005dec100051ec10004dec10, 0x526c10005e4c1000520c10004e0c10, 0x5ded100051ed100049ed10005e6c10, 0x5e4d10005e0d1000520d10004a0d10, 0x4dee100049ee10005e6d1000526d10, 0x5e4e10004e0e10004a0e100051ee10, 0x526f10005e4f10005e6e1000526e10, 0x5e701000527010005e5010005e6f10, 0x5946180055461800454618005ed210, 0x55661800516618004d661800456618, 0x4da6180045a6180045861800596618, 0x45e6180045c6180059a6180051a618, 0x526618004606180059e618004de618, 0x454818002d4818005ec61800566618, 0x55481800514818004d481800494818, 0x516818004d68180045681800594818, 0x45a81800458818005d681800596818, 0x45c818005da8180059a8180051a818, 0x59e8180051e818004de8180045e818, 0x514918005ec8180056681800460818, 0x556918005169180059491800554918, 0x598918005189180049891800596918, 0x51c9180059a9180055a9180051a918, 0x55e9180051e9180059c9180055c918, 0x5a091800520918004a09180059e918, 0x456a18005aa91800568918005a4918, 0x458a18005d6a1800596a1800516a18, 0x598a1800558a1800518a18004d8a18, 0x45ab18005eca18005e6a1800566a18, 0x45cb18005dab180059ab180051ab18, 0x5ecb18005e6b1800526b18004dcb18, 0x526c1800460c180059ec180045ec18, 0x51ed180045ed18005ecc18005e6c18, 0x520d18004e0d1800460d180059ed18, 0x5ecd18005e6d1800526d18005a0d18, 0x59ee180051ee18004dee180045ee18, 0x5e6e1800566e1800526e1800460e18, 0x5e6f1800566f1800526f18005ece18, 0x5e70180056701800527018005ecf18, 0x5945200055452000454520005ed018, 0x5d6520005565200049652000456520, 0x55a5200049a5200045a52000458520, 0x45e5200045c520005da5200059a520, 0x4605200059e5200055e5200049e520, 0x2d4720005ec52000566520005e4520, 0x514720004d47200049472000454720, 0x456720005d47200059472000554720, 0x45872000516720004d672000496720, 0x51a720004da7200049a7200045a720, 0x45e7200045c720005da7200055a720, 0x460720005de7200051e7200049e720, 0x51492000494920005ec72000566720, 0x516920004969200059492000554920, 0x518920004989200059692000556920, 0x55a9200051a9200049a92000558920, 0x59c9200055c9200049c9200059a920, 0x4a09200059e9200055e9200051e920, 0x5a4920005a09200056092000520920, 0x496a2000456a20005aa92000568920, 0x458a20005d6a2000556a2000516a20, 0x598a2000558a2000518a2000498a20, 0x5eca20005e6a2000566a20005e4a20, 0x55ab200051ab200049ab200045ab20, 0x4dcb200045cb20005dab200059ab20, 0x5ecb20005e6b2000566b20005e4b20, 0x460c20004dec200049ec200045ec20, 0x49ed200045ed20005e6c2000566c20, 0x460d200059ed200055ed200051ed20, 0x560d2000520d20004e0d20004a0d20, 0x5e6d2000566d2000526d20005e4d20, 0x4dee200049ee200045ee20005ecd20, 0x5e4e2000460e200055ee200051ee20, 0x5e4f20005e6e2000566e2000526e20, 0x5e5020005ecf20005e6f2000566f20, 0x49462800454628005e702000567020, 0x496628004566280059462800554628, 0x4da6280045a6280045862800596628, 0x45e6280045c628005da6280059a628, 0x566628005e4628005a462800460628, 0x454828005ec628005aa628005e6628, 0x5d4828005548280051482800494828, 0x55682800516828004d682800456828, 0x49a8280045a82800458828005d6828, 0x45c828005da8280055a828004da828, 0x55e8280051e8280049e8280045e828, 0x5e4828005a482800460828005de828, 0x456a28005ec8280056882800566828, 0x596a2800556a2800516a2800496a28, 0x5a4a28005d8a2800458a28005d6a28, 0x5aaa2800568a28005e6a2800566a28, 0x51ab280049ab280045ab28005eca28, 0x45cb28005dab280059ab280055ab28, 0x5e4b28005a4b280051cb28004dcb28, 0x5ecb28005aab2800568b28005e6b28, 0x5e6c28005a4c2800460c280045ec28, 0x45ed28005ecc28005aac2800568c28, 0x460d28005ded280055ed280049ed28, 0x560d2800520d28004e0d28004a0d28, 0x5e6d2800526d28005e4d28005a4d28, 0x45ee28005ecd28005aad2800568d28, 0x5a4e2800460e280055ee28004dee28, 0x5aae2800568e28005e6e2800566e28, 0x566f2800526f28005e4f28005a4f28, 0x5ecf28005aaf2800568f28005e6f28, 0x5e702800567028005e5028005a5028, 0x569328005ed228005ab02800569028, 0x514730004d47300049473000454730, 0x4d673000456730005d473000594730, 0x458730005d67300059673000516730, 0x51a730004da7300049a7300045a730, 0x49e7300045e7300045c730005da730, 0x460730005de7300051e730004de730, 0x5aa7300056873000566730005a4730, 0x516a3000496a3000456a30005ec730, 0x498a3000458a30005d6a3000596a30, 0x566a30005e4a30005a4a3000598a30, 0x5eca30005aaa3000568a30005e6a30, 0x59ab300051ab300049ab300045ab30, 0x51cb30004dcb300045cb30005dab30, 0x566b3000526b30005e4b30005a4b30, 0x5ecb30005aab3000568b30005e6b30, 0x59ec30004dec300049ec300045ec30, 0x5e6c3000526c30005a4c3000460c30, 0x4ded300045ed30005ecc3000568c30, 0x460d30005ded300059ed300051ed30, 0x5a4d30005a0d3000520d30004e0d30, 0x568d30005e6d3000526d30005e4d30, 0x49ee300045ee30005ecd30005aad30, 0x5a4e3000460e300059ee30004dee30, 0x568e3000566e3000526e30005e4e30, 0x526f30005e4f30005a4f30005aae30, 0x5aaf3000568f30005e6f3000566f30, 0x527030005e5030005a5030005ecf30, 0x5ab03000569030005e703000567030, 0x496a3800456a3800569330005ed230, 0x518a3800498a3800458a3800516a38, 0x5aaa3800568a3800566a38005a4a38, 0x5dab380051ab380049ab380045ab38, 0x568b38005a4b38004dcb380045cb38, 0x5dec380051ec380049ec380045ec38, 0x45ed38005aac3800566c3800460c38, 0x55ed380051ed38004ded380049ed38, 0x5a4d38004e0d38004a0d3800460d38, 0x49ee380045ee38005aad3800568d38, 0x5a4e3800460e380051ee38004dee38, 0x566f38005a4f38005aae3800566e38, 0x567038005a5038005aaf3800568f38, 0x496a4000456a40005ab03800569038, 0x458a40005d6a4000596a4000516a40, 0x5a4a40005d8a4000518a4000498a40, 0x45ab40005eca40005aaa4000568a40, 0x5dab400059ab400051ab400049ab40, 0x5a4b400051cb40004dcb400045cb40, 0x45ec40005ecb40005aab4000568b40, 0x5aac4000460c400051ec400049ec40, 0x51ed40004ded400049ed400045ed40, 0x4a0d4000460d40005ded400059ed40, 0x568d40005a4d4000520d40004e0d40, 0x49ee400045ee40005ecd40005aad40, 0x568e40005a4e4000460e400051ee40, 0x5aaf4000568f40005a4f40005aae40, 0x496a48005ed040005a5040005ecf40, 0x518a4800498a4800596a4800516a48, 0x568a48005a4a4800598a4800558a48, 0x49cb480051ab480049ab48005aaa48, 0x5a4b480059cb480055cb480051cb48, 0x51ec480049ec48005aab4800568b48, 0x520c48004a0c480059ec480055ec48, 0x5aac4800568c48005a4c4800560c48, 0x59ed480055ed480051ed480049ed48, 0x5a0d4800560d4800520d48004a0d48, 0x49ee48005aad4800568d48005a4d48, 0x4a0e480059ee480055ee480051ee48, 0x568e48005a4e48005a0e4800560e48, 0x5aaf4800568f48005a4f48005aae48, 0x569348005ab04800569048005a5048, 0x566b5000526b50005e4b50005a4b50, 0x5ecb50005aab5000568b50005e6b50, 0x5e6c5000566c50005e4c50005a4c50, 0x5ed250005ecc50005aac5000568c50, 0x526d58005e4d58005a4d5800569350, 0x5aad5800568d58005e6d5800566d58, 0x526e58005e4e58005a4e58005ecd58, 0x5aae5800568e58005e6e5800566e58, 0x5a4f6000569358005ed258005ece58, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x569360005ed260005ed060005ab060, 0x566f6800526f68005e4f68005a4f68, 0x5ecf68005aaf6800568f68005e6f68, 0x56706800527068005e5068005a5068, 0x5ed068005ab06800569068005e7068, 0x5e4f70005a4f7000569368005ed268, 0x568f70005e6f7000566f7000526f70, 0x5e5070005a5070005ecf70005aaf70, 0x569070005e70700056707000527070, 0x5ed27800569370005ed270005ab070, 0xa90620100569380005ed28000569378, 0xa9882010b1462010a9462010b106201, 0xb5222010b4e22010aca22010b188201, 0xb5083010a48830109c883010bd62201, 0xa48a30109c8a3010a1ca301091ca301, 0xa48e30109c8e3010bd0a3010ac8a301, 0xbd4e3010bd0e3010b50e3010ac8e301, 0xa48c40109c8c4010a20c4010920c401, 0xac904010a49040109c904010bd0c401, 0xbd504010bd104010b5104010b4d0401, 0x9a506010b50e5010ba4e50109a4e501, 0xb5106010ac906010a4906010ba50601, 0xb4e29010a4907010ba5070109a50701, 0x728831106a883110bd629010bd22901, 0x7ac8311062c83110828831107a88311, 0x73483110730831106b08311082c8311, 0x7a8a3110728a31106a8a311083c8311, 0x82ca31107aca311062ca3110828a311, 0x83ca3110734a3110730a31106b0a311, 0xab943110b3543110ab5431107354311, 0xac143110abd4311083d43110b394311, 0xabd6311083d63110ab163110b414311, 0xab58311073583110b4163110ac16311, 0x6a8c4110ac1e3110ab9a3110ab98311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0xab5441107354411083cc4110734c411, 0x83d44110b3944110ab944110b354411, 0xb3164110ab164110b4144110b3d4411, 0x73584110b4164110ac16411083d6411, 0xb39a4110ab9a4110b3984110b358411, 0xb3545110ab54511073545110b41e411, 0xb4145110b3d4511083d45110b394511, 0xb4165110ac16511083d65110b316511, 0xb3985110ab985110b35851107358511, 0xb41e5110ac1e5110b39a5110ab9a511, 0xab946110b3546110ab5461107354611, 0xb3d46110abd4611083d46110b394611, 0x83d66110ab166110b4146110ac14611, 0x73586110b4166110ac166110abd6611, 0xb3986110ab986110b3586110ab58611, 0xb41e6110ac1e6110b39a6110ab9a611, 0x939441909b544190935441907354419, 0x93d4419083d44190a39441909b94419, 0xa316419093164190a4144190bbd4419, 0x9bd6419093d6419083d64190bb16419, 0x73584190a4164190bbd64190a3d6419, 0x939a4190a3984190939841909358419, 0x6a8e5190a41e4190941e4190a39a419, 0x62ce5190828e51907a8e5190728e519, 0x6b0e519092ce519082ce51907ace519, 0x7354519083ce5190734e5190730e519, 0x93945190bb5451909b5451909354519, 0x83d45190bb945190a39451909b94519, 0x93165190bc1451909bd4519093d4519, 0xbbd651909bd6519093d6519083d6519, 0x9398519093585190735851909c96519, 0xbc1e5190941e5190939a51909b98519, 0xbb94719093947190ab5471907354719, 0xb4147190abd4719093d4719083d4719, 0xb3167190ab16719093167190bc14719, 0xabd6719093d6719083d67190bb16719, 0xab58719073587190bc167190bbd6719, 0xbb987190b3987190ab9871909398719, 0xbd1c7190bb9a7190ab9a7190939a719, 0x729062106a906210bc1e7190ac1e719, 0x7ad0621062d06210829062107a90621, 0x73506210731062106b10621082d0621, 0x9b546210935462107354621083d0621, 0x83d46210bb9462109b946210bb54621, 0xa41462109c146210bbd462109bd4621, 0x9bd6621083d66210bb166210bc14621, 0x73586210bc1662109c166210bbd6621, 0xbd1c6210a3986210a35862109358621, 0x9b54821073548210bc1e6210a41e621, 0xb3948210ab94821093948210b354821, 0x9c148210a3d482109bd4821083d4821, 0x9b1682109c948210b4148210a414821, 0x93d6821083d68210b3168210ab16821, 0xac168210b3d68210abd682109bd6821, 0x9b5882109358821073588210b416821, 0xb39a8210b3988210b3588210ab58821, 0x6a927290b41e8210a41e82109c9a821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0xa39472907354729083d272907352729, 0xa4147290b3d4729083d47290b394729, 0xb4167290a3d6729083d67290b414729, 0xb3987290a3987290b35872907358729, 0x73549290b41e7290a41e7290a39a729, 0xbb9492909b949290bb5492909b54929, 0x9c149290bbd492909bd4929083d4929, 0x83d69290bb1692909b169290bc14929, 0xbc1692909c169290bbd692909bd6929, 0x9b989290bb5892909b5892907358929, 0x6a928310bc1e9290bb9a9290bb98929, 0x62d28310829283107a9283107292831, 0x731283106b12831082d283107ad2831, 0x935483107354831083d283107352831, 0xab94831093948310b3548310ab54831, 0xabd4831093d4831083d48310b394831, 0xab16831093168310b41483109414831, 0xabd6831093d6831083d68310b316831, 0xb3588310ab58831073588310b416831, 0x939a8310b3988310ab9883109398831, 0x73549310b41e8310941e8310b39a831, 0xbb9493109b949310bb5493109b54931, 0x9c149310bbd493109bd4931083d4931, 0x83d69310bb1693109b169310bc14931, 0xbc1693109c169310bbd693109bd6931, 0xbb989310bb5893109b5893107358931, 0x729283906a928390bc1e9310bb9a931, 0x7ad2839062d28390829283907a92839, 0x73528390731283906b12839082d2839, 0xb3548390ab5483907354839083d2839, 0x83d48390ab948390a39483909394839, 0xb3168390ab168390b4148390a414839, 0xac168390a4168390abd6839083d6839, 0xb3588390ab58839073588390b416839, 0xab9a8390a39a8390b3988390ab98839, 0x73549390b41e8390a41e8390941e839, 0xbb9493909b949390bb5493909b54939, 0x9c149390bbd493909bd4939083d4939, 0x9bd6939083d69390bb169390bc14939, 0x9b58939073589390bc169390bbd6939, 0xbc1e9390bb9a9390bb989390bb58939, 0x9b949410bb5494109b5494107354941, 0xbbd494109bd4941083d49410bb94941, 0xbb1694109b169410bc1494109c14941, 0xbc1694109c169410bbd694109bd6941, 0x9b989410bb5894109b5894107358941, 0x421820bc1e9410bb9a9410bb98941, 0x621820005a182000521820004a182, 0x4c1820006b9820004b9820006a182, 0x65182000649820005c18200054182, 0x542020004c2020006d9820006d182, 0x6d2020006520200064a020005c202, 0x532820004b282000432820006da02, 0x6ba820006b282000632820005b282, 0x64a820005c282000542820004c282, 0x4c3020006da820006d28200065282, 0x6530200064b020005c30200054302, 0x543820004c3820006db020006d302, 0x4c10a0006db8200064b820005c382, 0x6510a0006490a0005c10a0005410a, 0x4b28a0004328a0006d90a0006d10a, 0x6b28a0006328a0005b28a0005328a, 0x6ba8a00063a8a0005ba8a0004ba8a, 0x64a8a0005c28a0005428a0004c28a, 0x4c30a0006da8a0006d28a0006528a, 0x6530a00064b0a0005c30a0005430a, 0x5438a0004c38a0006db0a0006d30a, 0x6d38a0006538a00064b8a0005c38a, 0x521920004a192000421920006db8a, 0x4c1920006a192000621920005a192, 0x65192000649920005c19200054192, 0x542120004c2120006d9920006d192, 0x6d2120006521200064a120005c212, 0x5c21a0005421a0004c21a0006da12, 0x6da1a0006d21a0006521a00064a1a, 0x64b9a0005c39a0005439a0004c39a, 0x5432a0006db9a0006d39a0006539a, 0x6db2a0006d32a0006532a0005c32a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20006dbaa0006d3aa000653aa, 0x240000000c00000004000653b2, 0x64000000540000003c00000034, 0x9c00000094000000840000006c, 0xc4000000bc000000ac000000a4, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xea400000e9c00000e9400000e8c, 0xef400000ec400000ebc00000eac, 0xf4c00000f3400000f1c00000f04, 0xfac00000f9c00000f7c00000f64, 0xfdc00000fd400000fcc00000fbc, 0x101400000ffc00000ff400000fec, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x11240000111c0000110c00001084, 0x1154000011440000113c00001134, 0x11840000116c000011640000115c, 0x1354000013440000132c00001194, 0x138c00001374000013640000135c, 0x13bc000013b4000013a400001394, 0x13e4000013dc000013d4000013c4, 0x1764000013fc000013f4000013ec, 0x17840000177c000017740000176c, 0x17a40000179c000017940000178c, 0x17dc000017cc000017bc000017ac, 0x188c000018840000187c00001874, 0x18ac000018a40000189c00001894, 0x18d4000018cc000018c4000018b4, 0x199c000019940000198c00001984, 0x19bc000019b4000019ac000019a4, 0x19dc000019d4000019cc000019c4, 0x1a1400001a0c000019f4000019e4, 0x23d0000031d000000ee0000015d, 0x10e00000515000004a5000003fe]
private def sub_c_0_0 : List Nat := [0xd6c00357e62d6a002ec5b7d6396359e23723ad000622c42e435980001995f2c000caf9632b800cac03006000016033386b20180035766ecdfac800659cb597358800b6f97aec000b6f76340681b6e002dbdd8d00cf341dd8, 0xd538a45e0bc0018a572ae500003175e2a0018a575aeb00189f55e2cc5200356628c4f8af13800d598a313e2ac4e00356627c538a0006a9c4d89f14627001aa713627c4e00354e26c4c0035b663d6c00357e63cc998c006b5, 0xd7a00356629d5c70b5e000d6faeb5d800d71ae62f6ba001aa7146af14fae400628d57abd196b8001ab3146af35fadc006ab558ab000628d568cf16000d57ab952aa500189b5594028000355eaf56eadc006acc5270f15800, 0xc700031c626c538f31c000c71aaf54e3bc7000314e26c718eb1c000c71aaf54e39c7000356eaac718e0006bfd81b062e6c2001ab3146ae355b04006a9c51ab8516c00018a355eae459afc006bcd7b1735f000d538a7570bb, 0xc7573ae5b48c7600340349c7400346dccb98001cd39d13226400338d5af11e200078af199c3380001a356bc678c000346ad78af1400639734e7434068001ac35539d73a0031c39ac7d8e4006aad60e69cd000c71aab56e3d, 0xd8c0031ee3ed8727e73ec4d8a003136acd5e48f62000c4daac96ec300189b57168c7c0008c63cc7a003136ac22d8f0006b0788f184cdccc7573b1ddcf22ee506fb9572e4608c000133ac1e23c62c445dcab961be45c005cc, 0x72a2d7680007380e41c800133aa9ce39c000e681b837001b37676cf000265ccece001b2f666cd001ac1ca6cc000f19e2162d9600358396d94003646c3d92003639b88a9b20006acc526e0dc000d538a4586c7001732e5e3a, 0xf15e30dedb000366ed6dae003696ce13826ae76d6001aa71409a13400363dccc7773f1d5cbb9db536a80006e0e7686ccda22d3693b4da7b500063978858369800132e576900078cf106fed1000f15e23c6132584b13b6, 0x7360036eedfdbe0031739fdbe0036f62dda5b4f17000c4f8bf16800c53aaf13e2ec4e00314eabc4f8b713800c72f106eede001b776e800db7b736e80078af18b0edc001b336d800c7773f6d000c75b63666c716773b686d9, 0xc9d92000648d5789b26e48001923146acc9992000648c51ab325e4800192355e26c9592000629d5392324e48001ab755648c90001cd39d0a1b9000338783b8c0039d73614b710000d0f0b7080073ae6c1aee00002675539b, 0x7820d1de050ca2ee8b0162764e61ca0de1be2b5cfba272e04d0fba3026000343bac96001cdb9c06990400638c838fc006397358e31fe380019232964a00192328e49001921cd639ca192000648d55ab727e4800192354e29, 0xc9f94f28000c5b8fdd0ee0c8392f70ba83a1b6326ba9c9d93c006e028b92f709d0dc5909d964e001927663b4da3b4809e4cdc1b8dd38c6c9a001cd39d0679300039ac901a1ceb38736e731ceb078af11e3099d59899e1052, 0xd97b3375800db7b437500078cf1184ee9001aab6dee7dd000365ed2dbdb8f716e1c98e87676ad15db7372bb7da3b2b7322073ee9894ee7000ce1dcee6000e6dce051dca000343bdd5a003706e1ca1aa8006e2dc7b9324e4a, 0x301bd800626d59ab88eef5001bac576f4001bc9d5ef300193379000ddbbc3788000d0e75cdb38d60f11e3035784149de23a730588a2bb5de000355e2625c4b6e5eef001bb720eee001b8f716e1c99bb4006eb16bbb0006d2, 0xe020037f846e00001ce84608c00370e4cdfe001e33c464fbf8006650bdbf37e800843bef7e00073b8e5cd06812018a9e6fb000e6b1c85e0bc0000626cdf40031426c4d8003758e8df20036d96bdf0000066f6dee003136ae, 0xdd1ba7756ecdddbbd68ef1745bce6e4e7de9b124fef5defbe0b4c5c9435b77cefa41fbf6ff702e0655228c51001b7628c51001b6caa154000f18aa154000f19e2b26e0600367ef4bed7fb7e6fee017ead2f01e040037590d, 0x3373ee75cb031bf5d0e3f751b63666ca753b7365a9cc9db9b71a20dcaeeddb3c302bc08006acc520540a800c719037e8007340600c0007380640c800d338eb656cfc7a2f315ebed77b0b156b6d8fb576bed9c77b6ae76df, 0xdc4e7b56a9173c001cfbb075ee785639e0018b785633e178d71b6350018b78563375b8d3723a1dc393385800c4f8c785000dffbac63f09001c1f1bf08001bff72707001bc9d67060018b9d4f05001b6c98f040017331de3a, 0xe20001ce04508a003173a3e1e0037ff0de1c0032864c027b4b68ecad9992f716e3c82880953bb76a74f86800c6cecb86000dc5b8726636001b6dd7bb0001b7365bb373db93706e175e003696d1d99b73656ded9db9b7192a, 0xdd63438c00078834068000dd63eb8b800db663cc7800ccf9a33366900199733e6700199f34e6700117a45f11e25c538ac68e2c00354eae1ebc540000ce27c50006a9d5c3df89800d59abd0471200003388711001ab357a0b, 0xdb5739e9704e0bc1b83f08ddea6780709c6aec38670eb4bc3d68845e2c43380da1cd55bb34b4168d7fab698fe2f1738cef58a20031744de320038bf18b0b4637f330c1dc5c003c678acc198000de5616c28000d1616c2800, 0x18bb8f71f001b6368b9fda5b4f8f000c5cea38e800de592f8e000e2dc6b8d800da7b2c09e2dd9993368ba1e2e87f8d000132e5f8b800da5b478b000c7a2f315aa5559afb5dec2c585015bae5d6da671d4518a9b0f8163b, 0x169b49da6d3e5200391f24e4c6db85ba5365ca00072874ae940062e74ae9400716e4fca0006d30278b7263a1e4e00392f17e4c00368f25001c5b69f24001c8791723001ac1cc722001b2f696d1e420038f930e400038ff1f, 0x74fcb40062e743cb00062de16e7f6e6ccc9bb47726d2d5bc9de072b0018e713eb078cf104c868734e759c39c736a45cc96272837dcb960c5e6cddd03306af05d385118cf01da1cf7800038b16c2d800390f29e54003666d1, 0xc7d7336ce3ab9d72f6d723e49c9b8df28e542d0b60e7e57c7168533e59cb797f1d419cc733e659235b79910be66002d0e6ae640031749192200398017e62003146ab02e05c006e1ca1cc00072ed5bcbc00650e5c0035562e, 0x157cd8006a9c502ac558000188e39a800c51aad1c238001aaf14551a248cd19800dadb2f916cc137cd0003c678ac2364800c7a2f315aa5559afb5dec256fadb64dccd8d1476c71be39c77904549cfb124fef5e6717228800, 0x1d000af41001b8f706e1ca1d00006aadcdcfc00721c9bcf800737defce79d73cdf52d39e800019cef9e000c51abd3df3b00003130f3a0018a3572614c200006738e72003136af32fce00000c311cdc006263106200000c, 0xe960031cbc464bd28006dde93d24006cd76dd240073047bd20006aad9ae7ba3800e81b97a3000c5d8ffa2800e47c936c726e37ca0b60e7e7dcaf8e72ce7fcb797f1de83d0b98d33adbd0fa200078cf1198f43001d0063742, 0x8ee0031cb2c6580031cb28650003a7750ea2003a7e30c9995370e4adc9d4000627c618c00062de15d3c0074ee9c00317632e9c00376edb28bd34006ff3a7d30006cfdebcb3a2f3fe5fd1ba3f48e93908b4f419e5d2b7f5fe, 0x4735b995b2e9b7d2c006cd9b736c003c465ccb8003c4656cac00707ea25a7a9239adccbf32df6ea40031cbc465ecbc0074be39c1f67ef5e13d338374de19d44b4f524733cba56febfdd4c00531caaca196477ea400317477, 0xe0bc1b77a99e13c2eb732b9b6a2b2cc529b6003174528a40034cedad938eae7451c7a2f315aa5559afb5dec2c585015bae5c55adaa84dc8a939f9a6c4e23c4a9123393fcd79b73ddeb37e2e715e89b3f7cef8e97d4fa970b, 0x1c8382705e400036c720e3bc80006a9d5e417aa000019d4ba9800d53abc84f52001ab3571f13e2000061f2e88003566ae3e47c800699d938eb1eebed77b0b2c6f5def3c62e4a1e23c4b8a7158d1cd289511e89b3f7cf04, 0xe39bbb77a99eafcfb6fecae09d5bacbb01a9c1b84d6e68d232b6f5a5e13d628800dfe05bad000d598a40b016001b6fac759000f18abf580018eb8e6efe37b7f7cf561cc35303f57000f146a0d4001bafaaf56000f106b755, 0xc4c5c4b8800c4c60cc1800c52b516a0002818b1f94db0002f315aa5559afb5dec256fb17634518a20034ce3a8a38f45e62b54aab35f6bbd858b0a02b75cb8ab6d5ced93d2e6dc9fd893c62f7443e3d4faa468e6944790707, 0xdd0e8b7775f00195baa75287fd7800639788c1fae80073623fae000736233ad800e977cbab800be97d5adf4b0017c2f8df00017c6f7b5bbe2001cd39b73a24049667b439ab62800019acb382e55a8bacc19882e332e7a800, 0x6713fa7f000de55e3b28000d15e2bc000db64abb2000dda0b3b18007360b016000d9b8d9daf62001bac4e761001b236d6cad89ce673c5eebc77f6cee8745bbbb0000d91b6b656bed77b0a2e48bdeb27f627399cfd78efed9, 0xc7573ae5b39db2a975f6f9dd1bb3afa94533d9ab275f001bfd6c766001a671d75d691b2b67aa5d7daef6114056fb236d75fe29c57b049fdebbde78c3f7a3c4b6ceecda9d87747627e3bbbb1f64d8ae8bb29df0c13fbaf800, 0xc54b97161401798ad52aacd7daef6149fdef2877d6f58b9c578a6b69830ff63ed5c777336d63ae6972ee74db944fc67aec5be16959cdf2eaed3ad0f5bb6fd73aff1be542d38e2c8ecf32cbb75f001c87973b8ece00363dcc, 0xede001ce3c50ca19400636edbdb800338779db40076bd95ba0f01dfddca65ddf6c001ce76245eebdb1ee663ab9db1bb04e7ed7d8000716ed5dac006cbe4fb30ee6d1e2fda8006565cbda175f38983da400626d5e64bb4000, 0x1b1ee66dad8db671d5ceed9cd364e3bea7ce767ecadd9ba36ff62ddddb94cef3ec7d937a5b79fc197b7a8cee1dcb33e65e657d8cdb41a795bbab76f000663b8d3cee40003453ca780031c956ee20036ebb1ee00036ec53, 0xd6cadca02a5c58ab35debe8a3d7f62739ed33c62f4a13e3d4faa75ed8fb571ddccdb5b1b1d6d9d93cd2e74dbec1db3b7f24e37c2f8e72fee56ee7fa8b0c914a288007358e4320640001a27fcff001cc017772000e741702e, 0x1c6f8e72fe49c2fa21f18bfdce50bf3065406dd86650714bba0007358e4330660001a280d01001cc019032000e7419032001cd79b76f8bfdcc0000c363dbc006acc506c4d8800d1ba6bb0000d33a3baf800c562f172e2a, 0xed132fbd000c4dabcbbf79001d834cad45937c34e778001a671d6c7db5cd364e3bdb3b57b071be39c77ba4f1eeaa63bba9590d59457f74001ddb4e69fba3ddc005ccc7572f4769ad21a7bbb000018aa7ba800d57ab954aa9, 0x5cb8ab2c6c4e73da3b4c5eea7d53af6c7dabb676d5cee69dd3756e8dbfde3bdf35ef8fcfba000ddb977be0000600bedbe5ecb396f2e800cb79772d8007340bc178007360c018000ed1ce7bd4cbacb7c09af7b0000339c779, 0x16839d4db3e52ab22b1f80001b6724e4ae53b7373ed073eb2729ccbcba4d6b2f800018a133a6700189b5717defe000060fee27d4954ab1917df8006ab562ac4006a91fc3f80000c289df400626d56510a2000d338eb158bc, 0x449d8172e2aacaa574e5f044f3d6516fa4cf4abc0800c51aad13a27001147ba62b179aef61699c75d7d72e2acb1cd7bef75efdafa4fef5eff3c62e4a1e23c4b8aa678d1b1f6aed9db573b9a4a27e73d7be5f0dd1c7748780, 0x7381a1cdb9d67014828bc275c0d5123b9776883c3000c51aad10f85001c26f85a5926ceba9f54eaf2185cf84001bac5c8b9001bca49c930018bb25783001b75d7782001c939f781590b52f8781001a676c724e57c6f8e71d, 0xa654e6fd752ea36c789001b77c4788001b37c37880018e44cbc6789ac19c39c7361a1ceb9ac51aa5ca8df72c375ccf86778f041a834784eec28220f0eeff2a9d2746ed9d701018eeafc3000c91947293adca7953c3800, 0xdc68f772bb639e881dd9d00001a1debc247a8f40074fc619332a64bdc3928e81d00018ac5e6bbee9e074ce3ad6cb53bc5f0761d27c12c8f0794f8e6eeedc0614a709e98a4b79ed97a5c03c26c57e3e15116dab9de23c4a22, 0x5cb8abc0781445597a75f044e4d27af4f969bdfbfccb44400172e2adf499e9574f00189b5593426800367f5fd33a414a295e59cbfa3e30caaa47a7000e9c74318000e9fb4f696d1d99b73656cec607431fba9c8593b726e6, 0x18ba39c73001b77c578a001b37c578a001b3925a46f0de250fee3c97b83c50001338e5e239c7361a1ceb9a72a37429051784ed9d7033448e85e19cff1200391f24db092b95f84001bdfbfcc1f0000228f74c562f35dec2, 0x347b6ae71a544a918f078834a0035662834668c0062b179aef61699c7514572e2ad6ddd111498f0b8ef6d5cee05cd1e978093faf35eebef09b3d25a2548de2bc472ce39c0387297e9969787c73de3b1734f06791cc886222, 0x179aef614515cb8abb4d60f01dd64febef1a003158bcd77a671d22234bdaee71b8347da64c222001a671d6ca34bdd0dc6dab9c77cf078be8fe30d2800e8bd1b217495a1e30006ee532eefc5800ed3263ba000d95b3f4ce3a, 0xd338ea28f8edb573bb5eca3bfe3f6cc79f21d4faa6be8fbdf61ff68eff27fc88008f3e43c8000f2001f2b75454bd4954c7df2000338007d6401c00008013d5152f525531f7c8000dd0e8b7778f0006e0d1f69931e380062b, 0xc7514572e2acb088bc6f91d9139e2a63bdb5b1388f12dabb679a6c99d5cd7bef75efcfcf5f77c06527f745bbdebdff9271b8b928680f15f2619a29222001c5bc9793001b4f65f0bc9aa0f726adf240011178dc562f35dec2, 0xccb82fcb8007358e4317960001a27e4fc001c7ca9f95000f14a9953001ab3141b0360001ce0290520036c71be39c779272b8a2b9715560ee8893ca000c4daaf5793ff22000062bb8a400355eaf576aec0062b179aef61699, 0xf353a8c8f95e2583a7e32fccb82cc8800e2c644c8800e75cf37d4b4f34003136abd5c4e3cc800e378ac5e6bbd851475b6be93fbd77bf7f8b9c56546faee728b897959f9e5b32e0bf300038deb636099e754a2e23e567e796, 0xdb1c6f8e71de49cf911452f238ac5e6bbd85a671d4515cb8ab5b78106fb1f1dedad93e126e3f1d8a0a6d2f97f31e664febd59a647cd983e6f287cc000e37c7397f24e172d38ca71f36002d2f1be39cb7a17678a5e475b76f, 0xe71e285f0be001ce39b123e7c006990300dc0c839787e7800791c75b676bed5dd0fc7ca79cccf6873579d001bb7cc79c000e6c14798001e4413bf1f28001cd02704e00111452f238ac5e6bbd33147ca781f31153c0800, 0xf47d7a9946041b4c8006db2a3e8c003c62a254400629d5cb33d1000e80747d0800e801102200073611022000f23a671d667ccbccafb79ff3982fa2f470bf90bc62cdb9d27d4b6f529f38fd0000c7253ca7800d57ab94b296, 0x1dbb83ecfd338eba4f82dd4b49493d277fc01235a57e3b17d0000d33aefcec54f3de45f8d32a640034cebbf3b153656cff23b0b1d3d2f41e53cb72ce7fcbfa3705e8e113d0a91f05e32d0e55b9d8c3d173193f4637bf7f, 0xf0bb5f5e6bdd7d8ef6d5cee0492d232257a5e2bc472ce39c0387297e9969787c73de3b1734f06791cc886532001b3fc8ebbd338ebcec54f3d4cbc2e3bdb57392370bf19c1fd07a4a640031d5ceb96d21235cf5a292ddffa4, 0xf41e337776ef4aeec1ca39f05e05491a5001e45f8f94f3999ed0e6af4a003a3f8cf18003b5ecad9e92d23781f40003171bb77fb90dcee1743933c080044514bc8e2b179aef61699c7514572e2ad6de0767d32ac1e03ba49f, 0xd946d3736e0474eb3d3000e39c6f67f08ddc87f1abbbea28e72af8e0018a355a2d45a0011162a5a8a76b2d32001aad4ea9d00003158a2200189b559392720034ce3ac562f35b6bb4454cbc76dab9ddaf67eca34a780eff8d, 0xc742f172e2a3718ef6d5ceed7e8367ecaf18780efeeeedde3bc7bbbdb28e785f81369e994970ff040e7bc3f0f4fdefd45a1873694867a7000098236e1f50001ce82604c00376fa7f4e0009c8247e08b7d380073609012000, 0x6adec000699c75ea1a73f006e0e7d571ceddc6f67fabf05eb94970e77e8e7d7800eddbbb67f49f05bab84c62de7eb7d7000dd7eb3d6800d538a0087ac000b4569749f56003c1e53f19cfbd5000d01a0bd48004448b49ce99, 0xf5f697d8353f67ebc007b3d1b8ead0f32ccf98f5ae12c2edfbd9800b5f683407b1ccb98f5ae12c2edf9a7df7c27ecbd9800687a1bd9000d07a1709800c2385b0ab7dc2400308e12c26dfb08800d01a07d8800be0ce6f9757, 0xc7773ee63987283786fb952c004f17e3173e0cc1ae33742ea1e0e34260149f83bd494f03da800c4daaf1412d442fc110800d338ebd7dced8fed251439d73ebc006c4e73da23075ef68003afdf0d20d219cdf2eaed6f41fa9, 0xb9d8eee79187e0e5cb0962732e55129a61bee58efbbb068891e0bae0a2460006b078c265e2639c4ee75cd5ccc7572ee763bb9ee61ca24b1bee65cb96002677317833742e5c006b078af184cbc4c7389dcd338736e7434221, 0x2c0e7c4d9307e18e00039ac90ce1cdb9d132f13583c678a886e663ab9773828052ca2f041a813732e544e0df16afc1ca6f02c2ea5db12e166e7f28800c51abf5662635e48dfcb97000f144cbc478dac19c39c736886e663a, 0x91c378006b078af184cbc4c7389d10dccc7573b1ddcf730e506f0df136e55f81602658bdcfbaa26026c00068734e771c338738e6f583c578c265e26394437331d5cec7773f28bc20660d7203c10a3b41cc3941bc37dd4395, 0xcc9b16e5dceccb99efb341e64a5c6f130c18c9d93132c00db07348e1bc002d5dff6824c8003c5334e3de860b1a24c0005ccc75ccb35e6c1bd831c7e0bcda378003c478d7331d5cbb9d7d9a0e3bb9edf993e0bc00e3da28e6, 0x1be586e663ac77696d3e62cc9b14983aa1a6f41f719a260001e33c413258ae663ab9d8eee7dfa818d18cd5f9754001e23c578c26593b26819838cda7e7624c0006afc72265e23c578c589ca8df1baea6e663ac77696d3e62, 0x778ec8950de4f84c27de5164ec9afd40c68c3a0abbed91c4e11649e08210b0089b000f104cbc62c4e56e663ab9d8eee7e401a77ea063462af7e728800132f13583c62c4e546fbd07dc55f20000d5ef144cbc6789ac0b1395, 0xcce37800629d598e757868734e6d9c3c478a265e36b0c4dabb55e28738e7510dccc758eed2da7cc599362dceb9ec26e5c0e7a670f1c09b2c2589ccb951383746fc217e1441cb232262ea41992e784eb1cf8500a42b9d9bad, 0x1bbe186f0520a2f09db3ae066891d0bc339e378006a9c53abde289978cf135839b0d0e75cd338c72589ca8df72c376e663ab9d72dcca462c23031ddcf612f041abba78487ce985076bbc1db3ad254eb3d23a321963399156, 0x670e6dce868230886e663ab9d8eee7da5b4f98b326c572e26c53bf9842379cc24b494e64b0013c5f8c419835c66e85e0e340a4f01de89b000f15e30997898e5ce39b0d0e75cd5ccc7572ee763bb9e584b139972a92d12a46, 0xd578982085b93d3909c631000d05a360577a001e33c41338a357e29d52e731d5a12c4e55cc89c72ef4dfd8a71804308519abf0d17048de48b0c297041260001cdb9c1337fc40182812378006afc51aa7580997898e713b9a, 0x23a6a80009978cf11ca8dfc132386f0fa1bc00314629d5dab3131aa3844764f197000f19e2099d598e7576abd53abf136562c4e55cc89c1be48ccd6091bcef5229f71f455b18bf72712388299221265e1f992000f15ce6ae, 0x742ed7783b675aefc953acf49bbce93a378ee888210317e2b2d35a1b14ec4689301242441460ebf0d1403992976300e40de2708b1fbc9e082378003c478c65c6f45d6626a86f000c518a754bc5d5dab3130a217633e4f4e4, 0xd20d699d5f2b4ad4dab7b32600031c89978cf1358068734ce1e2b9d737aa757e29d5989b576abc50e73da96272a37dcb0dd7325844d9184437331d5cec7773d84dcb4969184e225f0de25de3c106a0d1dd3c243e74cdb850, 0xf0bcd36d3310006949cc51325da7152e5f01e6bba5223a47dc00628d5e9dce90005cb4c91122d273a671d62b179e9fd7992385b1f9a6da324003da439ea7d523e9c20017c34ce3af3c37bc2fa8b9c4c19cf57324003afdf0, 0x273c47896c293fbd62e714e2b1a331000d73ade30631000697632e5c547dfc2f74e7874a911f700114572e2af1b581111f70011445e2e5c55a67afe3a34a4e511532be1a40c95603efe1598edae04cf9e3df5f504c0d2800, 0xea62f3159f7371b1f18fb48a3e1a3475ee89dfcc1f899448b7c6800f44a5a4fc5cd81e2400664efbdd22ff860000307f713ea5bdb9c188899dd00000c25199000626d584a0940001798acd2ec63ee6e363e31f69e8a1cc60, 0x8a38ac5e1a5d8c7dcdc6c7cc5e162a139444708d28001798acd2ec63ee6e363e31f6998a2a13945b28b310001798acd2ec63ee6e363e31f68a5b3178d3e2493af6f7e6fe265122dcc4003136ac248490001a5d8ca5b31754, 0x9e3ed80000cf5fed0006ac3f9ebc0000c39de9c006acc52738e70005a8937a7f4f0018a126a4d0017c098339eafe3400532049ec2d0e62001bb4120240006971ec51c562f22a22238518388f129d47dc00753ea91f4e1000, 0x8a5dd5114e7d7db0b5dec493f988001a5c7b147158bc5cb8ab2c6313efb0f1ddccdb5b1b8163ae40f4ae7700b4b98b6178d5a93d7bd74f969bd77bf99eff17265f14259597dbf7c7aa7dc007a7e23ed2b2fb6f6e00229222, 0x1c738debbd338ebb06eff75b7f4e0e1f74003616c3b99b6b9071ce37c1383709c7573b63299d7d27f7bf7fdf132c967b9ac9749a0fba001b6cb37b9001bac717b8001aa7578f01e0003136ac2324640063dc7db0f63d60, 0xc7d73bccf8ce67ccc007350b8f701905da0344f8df8c06400389699d85aee5a63edb5b27ccef58b9c578a63ab9d8ef1eec57f3eef9ff200893726f5a10b8839ee0320bb40422000c7b9638e77ce36f73dc7ba9b93782e7bb, 0x8b932f1dedab9dc538a934233b26b2fb78a5edb8946d1e01101971cef9eef8dbdc7f3ee3dd4deeca180190008a5a671d6c2d772d31f6dae69b27ccef58b9c52e763bd7d8f7904dc9bc0c9fcf33a23e5b32c910640034ce3a, 0xe0fd834e3542c9c2f866355225e0bdf339712e0006dd9712e0006dbc6d24799800c5db73b6bb273e4a8563a3922001ce39b0ec11000699c747dcd2e3d8a38ac5e2e5c559635b2d49ebdea9974fd85aee5a6f5defe67bfe3e, 0xd538a0540a8001bb514228001d7f48699e9ca514aed8e3bd3800699c75687616bb971d3fdd49fd79af75f3d9041ef2fe7bd001bb7ddfbc000e6c10fbb000e6810020001ce7b44cbf740037bf7f997d3c0071ce37b2b67f08, 0x1d834e6992c8597a3fbd001c7cb29650000cb4ce3af1b7c19cf57be4d3ad0fb06967dcd2c51c562f172e2ae39dbb80766e37ef49ca22acbd3914560db3b7fbd935e9fe6a4ed2aee9efbd8000efb990d80a8c5917fdf000, 0xf82003982a0540000d2e99ec00caf869c6737c9ade83f53ec39072de7f8e8fbf348a2b97150b737defeb07c0445f00001a5c7b14715ae5c555839ac52efd48a739b0151c4636fc0001ea9647bf001d00df1be001d005b8b7, 0x64003b0032be1a734c9a58a38ac5e2e5c55e359cdf2eae111ade8369cd2fd4fb0e41ef7e07baf83f0819000d77b0b97f4f93fafbbad65ac08afd53f459bf0afe7c2001d00207c2000e6c20040001cc115a2b00088950565, 0xed3ec3e04c13071440044c8e5bd7e0000defce79bc4cf6000354eae1c8390000323ee697158bc5cb8aa301b8ed30e4c1f37983144006acc53abce41f7001aa714eaf1806940062b178b971545134a7df315ccd8d8e8195ce, 0xd5ebd97b000c53abd79af30000c8fb9a5c562f15baac8bdf10005ccb9d8ebe18000647dcd2e2b178b9715451c7bb0fe1ab755939e28800c7bf0a307c30018f761ec7ac1149114e7f84000191f734b8ac5e2e5c55147638e4, 0xd7b146e66d98a5f13e1ec6db4b9715707dddbcf95709dd5be76ff78acaa86f833926bd3fe4f78001b36657c9001d10f8ceaf90002297c6543f1c006abd5ea8550800019f17e30005e6bd96cd65f8a00314eaf5b2b6400629, 0x7b7c0000032f89f1e28fc3d8d7c19cf57f1b14b6d5cc5cb8abbc720e9dd9ab2f780018ac5e03234a7df1ec608a37336d6c6ec1f13e3df0d38cfa297c35cb8aab07c88e5af7bc78c16839fdefbfe9ff2bbc000e43327e5000, 0x59c4d4b4fc906400317476ef0003e2451b998ebe1ec6db40c8fb9a5c562f172e2ad7717bc8c52f8f7c3c6b39be5d5da75a1ef1c03e52daacbd3ab078cf55e101bbf1e00003a02da5b4003a0047f94001cd84708e0038079c, 0x1fd144006c4d6e7de50192001adb152e51798ac191a53ef1471ddccdb5b1be1e3ad93d83e27004454caf878dd39a759cfa8be5d5dedb4e697b16d0fcae39c23b379ce37597a7560eca64bcb63dbedde230341d3f8d7756ec, 0xf89d3ab2c86f97bcf830e1e090ffe2000dfff2fe580016d7c05d69cbeacfbe5800d538a45b0b6000bcfbc71ce375823eeeadd8b27b1565e9ff13e2000dda4dbe2000018bdbbc0008c10ff1ef00001d4f8a4518e54c80000c, 0xbe1a719cdf26b7a0fd4f57e39c6f65699d7aa67a770e90df37848ba1e759387ef9f1d180effce001bfc5d0ba001c738deeede7c1870f0487ff34001d24cf4bbe6000ec17c34e339be4d6f41fa9e39c6f77699effbdfbc2f3, 0xce20038e71bd95b3f8476ee0fa671d7600644e5169978e5b035ec9eeffe677bf15a64889565f0d38ce6f97576b7a0da77a9b43f12977cce7894e57fce8fbcd3e7964e17c331aa912f7ccfb87c4001958e973b951f3c00760, 0xd81a734ee77d3ff4a8a14b197b7fe980078a32c65800c7252ca580029e3386795073ff48003c52a0540003c519e33c0063919c338006a9c502744e800019f43e8800d5f9dbe8000ce99c3e70000199c73a000d5f9c73a673, 0x45a65e99472e2bb035ec9edefdff806d7ec03936d222559f135929df9df1a437d1a5df305b09de792bfe9fcfdf1f53dcf77ba4398b4edff880037c699effbdfea33e2d374bea000d9fa6785edf48c387e7c60c7bf50006bd, 0xa5df3fea000e3e5a8b5000d338ebb01390648b4cbc72a65c57606bd93dbdfbff001c9f0f6d222559c738ded7f89e375929df9df1a437d1a5df305b09de79f3e57ef8f73f4ee97d42d3ddf6f8e6f880034ce3ae39c6c9c832, 0xdb5e65112acd33d83e27d467c39d4ef8dbeaa83e2000d323936d33ee5fcb7e1ebd90c3877471de47c93a10e7e57cc6b18b616f7c2f93391ce0031d0e4db5cd0196c02728b75ec9eeffbdd112acd39ddef80e653bba3e316a, 0x48746feaec7d871f7eb000cac977b4261e712a3ea800c51ab92ea5d0018a3572434860035c9a5a5df50001390648b4cbd328e5b035ef1593dbdfbff001c9f13637c40004e41922d32f1ca99715d81af64f6f7effc00727c3, 0x262ea419bc20a172c970527644a94ba2c270fdcb0bb3136eb05fc9e08210bec42117665de0821778e7dccbd3c7144068df896c9f8084758ea001cd39d12382302090fb0001cdbc5738ce0488639f6244006c0d7bf53eb800, 0x7520cde109b7582fe4f0422c37331d5cb25c141d984152ee58293b2254462e7309fb10863a8a78ea0019c62973989b55eae7378e43439a73a267583c6788f17146a91bc886e663ab9d8eee7b09231ed4b13951bee586ebf0, 0x73a265e33c4c518a757eacc4ded510e3bb9e379f81312c4e546f8dd7520cdd63c21362fe3a9af39048e50475000e6f5839c78b8e44cbc6788e69ce868c4daaf576afc51aa5161387efed4b13951be37510e3bb9e379f8131, 0x1cd13226b7dfb89f03160e9f13ed9319abf3f7400603c0a66bee000738e7420842fb1f6c0009978cf135816272a37dcb12ac750865a091df780f0219a68b817ed000d57abb146afd598991613835e48e5a7d90001a31cb9a, 0x670f15e30a77ee589ca8df72c140293b2254585d9bad732c271d091fb7278e3bd2fbb7e30227c0c581e7c4fb68c3a19344cbf266bed800d538a357899789ac31cb9a670f15e363a2c4e546fb96254244538dd2c2e7dccb45, 0xb998eae592e0a4ec8953c1778585d9bad732eb05739f77426c8c5ce6124e1162977ee0863afd9fb429fedbd381d8e0e3d1032f2785d84189adf5013a38e82b13e4b664ceab204fb042001cdb9d132f13586a9c51abf1cb9a, 0x73373984bac15dbf13e1af14e08463bba136460313d381d8e0e3d1032f9462eb271763a26b0620018e43439a73a265e26b0c4daadcdeafc51abb14ea9738f15e3338f6a589ca8df72c37510e3bb9e379f81317520cde1050, 0xc53ec510bf38f03848fd8c0e3e9a348e89866831000d59abf146aec53aa4d78a732f174510bb93c288006acc51abc3439d1338e5cd3c478dabb14ea91bcfc110dccc7572fda96272a37c6ee3bb9e4c5d492e066f08283ad, 0x81c3a27a5fa40e18800091fb181c7d138000e6f586a9d598a357868734e771c89978cf119c0de7e0886e663ab97ed4b13951be3771ddcf262ea497033784141d6b99b9cc25d60aedf89f0d78a7042e58293b2254ee84d918, 0xe71e286323a001cde390d0e69ce89978cf13586a9d5f8a3576acc4c087da96272a37dcb0dd4438eee78de7e04c5d4833784142e663ab964b8293b2254eb5ccbac15ceeae729913646184efc14e6bd3e06223b1749c3d3, 0x254eb06396173eee84d918b9cc2448bd384303b1c0e84a49dd3d9c7a213586897d300f4257977176003daa21c7773c6f3f0263b2f696d1dbcea7263acdc392c4d918b998eae76e9d6e7df623979404745f9c7a22f4b1c138]
private def sub_c_0_1 : List Nat := [0x78ae706f1184437331d5cec7773d848f51ee2ecd79c872e821058638d14471c063000e6f1c868734e744cbc6789ac354e29c50f17576afc4c2efda96272a37dcb0dd4438eee78de7e04c5d4833784142e663ab964b8293b2, 0xf1468863001ed765ed2da3b2b6f221c7773c6f3f0262ea7266e1dc97331d5cb25db89d912ac9626c8c5cedd218afb604ccadf731eb500c02004e1527024610c0e38fae5011970c71d03100078cf13576a9c518a757eac, 0xf6bb2f696d1d95b7b1ddcf1bcfc098ba9c99b877212edc4ec8956dc73f92c4d918dd3039e99c7c7028a8816b1a38037f0d3bf2f432019a176344003c41a634c006cbda5b476512ae0618efcbd0c806685d8d1000ce27d8bb, 0xe865f67205a300001cd6390b4168006b08625f40037ee063dcbb800bf1ae7716e3c83b2f696d1d95b38cb8a28bb3ccb5ec0d7a0587ab7ee063dc7a80067088102cf91ee002fcd2f5023d4006b94437331d5cbb9c189a0821, 0xd9c2b94c89b8bbb035ebf70fe16b044e4d8b98f5a8064108b1295d45ad32ab212c4ee001e230f4a40028a20b5b08b000068a8682c00628d5e9490400073ae683f87f0017e35cecbda5b47656cedea5ae2ecf3d805defca81, 0xba9c5789ad61c332a369191a2003bcf68e712bd4080073ae6c4927b000886e663ac7773ee76e9231ed46f3f0d97b4b68ede262ea7266e1dc5b8f208210c5b2b725cb25cec8950d1122d0703980c97b71d98f5bf1ae5d60c7, 0xda5b47656dec7773c6f3f0262ea7266e1dc84bb713b2255b8f20edc766eb063ece15ce7f2589b231ba75c8d11237e3038f517e71de91804efb075e3f70fe16b0427bd8a2ef31eb500c02004a083a47c79d9f2458a052944c, 0xc0f7e3716e3c83b2f696d1d95b00c053cc11d0c3fbf7dea5ae79df92ee600006bdd8024703df8d969ec24da11774b9bf7434a57e6ea16b5ad2d265779300001ce849092001e2b0b1ea00110dccc7572ee7062682087daecb, 0x9c9d54c00004437331d5cbb9c189a0e3bb9fba48c7b5d97b4b68ecadbc379f813175393370ee425db89d912a1a308448e07bf1a7fbb69ad3b7c410edc766eb063ece15ca647a980a71d552945dd79bd6655642584b000091, 0xeeda6b4edf167c08771e41db8ecdd664bd9c26c5f9c75ac4b1166c0d7a9dc2d3f7dea5ae79cf102c5deb197d53a6db08ad86fa4b000099834b6000514aa689d3b800458169e73d9dea8b000180d83af28a55344e8b00045d, 0x15c463748d1842246fc60725865e79977459177aa90da78344006c0d7b27a9716b0937e69e74345800110dccc7572ee70626838eee7ee9231ed765ed2da3b2b6f0de7e04c5d4e4cdc3b90976e27644a868c2112381efc69f, 0xd884e25060717e71de9638a23d57a190ddf9140b5b7dccb7e73192cd6a18800614c2adf8960009691336010d000886e663ab9773831341043ed765ed2da3b2b6f63bb9e379f813175393370ee425db89d912adc7907673ac, 0x73ef48736e4dc4ecb749a53ef03a2eec1deafdc407dbfb44e00039c73620040000d78105ec8d1000e7020841001ed765ed2d9c8871ddcf1bcfc098ed1dbcea7263ac15db8725dccc7572c9709b23173b748626823475b9f7, 0xf2dade07138000d074769abecef701b0b6aacfae8690616002e969c53c38641b0b001b2f696ceda3b79d4e4c7582bb60ef57ee2002dd57459ae77e4b4fb88b0006cbda5b464744ceb08b00039c78a16c2d800d97b4b6f6dc, 0xdbcea7266e175831efd56e6fa694fbc8e81d17424ec1deafde2644d0fe16bac22c616000345864580036e6cbda5b476f3a9c99b87723b37582ff259c773ef48730d168bb89d96ce15dba5a0938459171ec8800b755d85efc, 0x1ae75bc5d270001a2ecbda5b47656de75393370ee4dc4ec8956dc766e7dd664bdd38e85f9c77a439868938616c3dd56c1deafdc2dd5734a7de4744c176668688007b216cc05573eeea8006d1eabd0e4730f001b2f696d1, 0xdbd7331d5cbb9dd63a1c506fb996fd663683ad4032d94eec39855d28340031cb0a614001e330e61c001ce0480900035b9f7a5cea80019768bb2f696d1d944ab1d13861746e502d159db12b6f583342ed8780034a7de2eb0b, 0xda5b7b6e39f19f45ee60e6c7773da2e3ab9dba4d5048d72f4fcb0918637e7ac7438353622837d0900037f12ce07ad705e63ccb0c400517b998eae763bb9fba610efca5c1220d5f9dfc4b381eb5c1798f3284800069765ed2, 0x4438eee78de7e04c5d4e4cdc3b92e663ab964bb713b2255b71d9bac18fb385739fb9ca644d918dd218868b0fd81af4730cfa2eea8d504820818f0aeb5cc706b5cbd3f2c24705e6509000210efc12382f32c1a001b035eecb, 0xc97b85d66e215db8c24791d70fe77e798e6599f31eb5c22018040096faa855babb259f16500bf38ef4b1c51123a345a316bbf4437aa809001b46fcf43bf4d0474604c06188400d1001ac1f6062000087daecbda5b47656de, 0xb4226f8df0bc6bc3ba6ecf761b7d2370f1a23788505fbf0090006db61e378003389f2344006369b226c00754cadd4a3ef5edde1200039a04608c00221b998ef1d5cfb9d72f74918137ed765eceda5b7b688de7e04c5d4e4c, 0xd9fb7c6f756ee23a1dea39adc46000628d538a7578c014f9969a0e8001b13c8f599ba378006d9c75c8383eefe55b7c4d800d72697aa4a0fad7336d6c9c75f0f636bffafda39cc7d87fc0804e3de4009011f07e39c2024299, 0xea9f535ffd6b99b6b637c3c75b2412734a37f576ce3d1373748c72de5fe33d571de47c93a10d52b0b4395f67e625aeb6d6e68c09000716e60518b5800e2c4b8ac0007885609700078c3546a800fa9afcd2f07dddbcf95709, 0xdb5b1be1e3ae69d828df8dd38ce7abae3f7ff0571800db3c1f956dfdd5ded64ae30011f61fec3b99b6b63720ec1d3b4e486acbf37e5ae00008894e8f090c88400629d5cb80d50000183548c000c53ab9718d50006975cca0, 0x73422044000231e8be109a92eef4002ac53a88a288fb1d921987800d523b076000d523ec7d8002720c916997a64889566b6f89ae4d2f54941ce7b40242306a910df05c0b8fd166213525d10800be08b49c832940889565cc, 0x92e01f63b0bad409809ed2da3b2b666e1dc5db772649d9dad73188a9510fc55620c4297c54c1a862979d6f87caa3a1d1f712553926a14f8e80004408abf90c40061dc3ee460d000d81aff5c1387d8001ceb9b1142280039d, 0x835847386b2da5b4766620bbae4311de032cd5b06373bf535ad5f555a7d769e25f00064cbf5f62fc0020d2824bd88218a5f4bc001d68e83271d40041ac3d06800197d81afdf64a2d89e462efd5111847386b2017d4b9c261, 0xd7fb13c8c5d616fb2fb5a0c1498b46994adc0e710180eaafcd2fb03a321769e9800018e581b030018e5e23324be00367291835b88bf193bed8293125f32923a6a19300106b59b91702d7b11b836bb82247000b41a371d60a, 0x4bc64dcfbb39b24a8a2ba97588e46398091d5b9314319a6604bfdfec40e43119266e6dcb0760d4c241c8563a8d441c0041aeaadfe8ce206646531d5a191c0002f05f4c2cc8005a9d32984007d5835847386b2017ce130ec0, 0xbf3825b98fabf43e80037ff23e676997eee3b4a1fce4da23d8a7eccbf4545b9dfe2fc000cbc971118475ae63115aff603ec945b13c8b0b8bb5a8136e1027b93716ceda5927b6ee3da3b33656dcfaa01cdc6c78e906b59c75, 0xe163eb676cb027b33266e004ce9f71d6a18c11dda3d306e0e2d40fa000e6c1c0380018b7ccf918ba22844291d5bb93714d9dc7b8325813da5b4766145334ea5d62391f4604a8b622ff7fe7a0d340f1807d000671668bf800, 0x67f6ccc0000b437df4063a686d79b0151d1ba6f04609bded5f4e17e00022308e70d6402fccf918bbc4f7b007d8f06845620bbadfdc8623bc05f87d5a1d005447d000d02cf341951000d587d0fa001e47639b8f322284462d, 0x755e462e888c239c3595f01f43387d000835acc45088c239c359391c47779c017e703a95c85df6a4d6afa180b51a374d33967da76d5dbab72d4067431bfcd79b4e0719c0034fea0d4817e8b94f19c33ca839f19c0034063a, 0xb4182b46e9a2a1a70a8000d57abf146a946429e2a8a700022308e70d657c24f799fa8ea8cb88af231747d5a0c15a374d150d383e8005a0d1ba6afb611ce1acaf841ad67a774ffd2a2e17f05b816a9774a800032ff524f799, 0x20f27bccbaa32f25c446111159c003c1ad646e36380bded7c07d4a2d704e39d8a72a033adbe20bbae42f035abe6d6f41993d1b6a3406810160031d5a86756ec4c3f306e0601c81978664c0039d7362604c000c239c3595f0, 0x9454bbc8b0b5e6bdb8af1387e392e663bc7573ed45ce16b7c16cf7999602c0069ac756876cb39d3833b94edcd97b41d06e55922d5daccb2f1de6f90b5001687720b1591b8665e4cdc1de773ba7be5c8b6617815b29067000, 0x1abe8ae663ab9c6ab1ddcfd7a2d6f87799962d858f998bbd53a944616a002f80b6f458eee7ebd19db3394ed1162b3769443da62c4007a2b99b671d5ced7bb73682c959d1106700032f25c4508820f27bcc80bcaddff7b7cf, 0x189b5611e2a00035662835641c00088c23e8803f5eb998eb1debdd6b98e1f8a81f63e81b702072f6a3cec504db8409c7cda431f68bb6d99b707d000794fc843884b763e80039d1082100039d10e21c007cf945e4762656, 0x73ae684b0960001a2a0a5e000e742104200001f2b5ccc7773f64c5e8e4ac4cb9f2f508f02e85c9cc17000068a748f000791d885409cc5e46400009ed2d9db877229115cefdd623c35600354e2918a3140015020f8ae4b993, 0x87e31789f521fcf4cdd1e0744eecd5a320b98afd79978baf6bccaa993c108d52620cc1642e8dbcb35c59e4f653221032bc30b80003457b7860003454b678001e28db1b6002e663bb9fb252f4e612c2603265bb6f97931000, 0xb90e6516b90b8002e663ac7641ca83f0327ad731bf3ed0172546c5151695e48871096ec2e00000fb9771ee0dc3b92e6013d9de93b4656e712a1338a84ba6c3160397e7e4762657da5b4765641c7773d68ec9c7572ee73c9, 0xd99b2f696ded9db73655ccc778eae7dceb96171db3aeda0b416964a76794f2a64cc97b87710c73a7db771bac158a4b209450baefe1da39114eee52a20024e8c2e000c4dab009012000a44dae55746174005cc32641ca80b3, 0x945b13c88b5ebc3e8558fe9506c05405ce04f25f988410f6ec2e000d7b1c844611f4401e2eaa5c7773ee663ad6b98e2b47904db8409ee2da5b8f68e41d99b2b6e1df7441701b0397b4edb628c78f8170001072a0fc0c9ed8, 0x3bfb15106fba7824732df6eaad07038ab00128bd15ccc7572f1ddcfd7bb33688b4da5b4c09e2de14ed326633dc80dd66ba1d5afc626e34d8a9c6d28ab001aa7140a31460004408a92e02fd15ccc756a308807cad8eccbfcf, 0xda2ed5d46ccd944ab6e44f122f6bdd8200850c51e6010be2d4007a2b99b671ddcfd938eae5dced79af75ae63efe5009265694428c83a2d899173aa75255317f880abdb9b2f73ed0741b3b70641072b3b68bab744fc7650ae, 0x271130518b5da1b33688b4da5c5f69813c5bc29da64cdc18cf7203759ae8771ead7e113b1a21f3729f67e5a5f2d0c5ed040156003d15ccc7773f64e3ad79af77283959db8df86e0c83b8409bab745b93676d215c31cdd649, 0x7438fcdc9dcc85c5dcf6d1d97b302e000dc204c7d6e2da5bf5d0e3fdc7b47663a9c9c3e800013da5b47656e1dc5b8f20a96b998ef1d5cfb9d72cef9e0532eec7d000f457331ddcfd938eae5dced79af7bfed9157ae35ceb7, 0xb518ee3ef02792212dd8877aa3eb266e0dfae871f9b93b990b8bb9eda3b2f660ab00125c05fa2b998eae70881156a308807cad8ef5e85c248503bff6815728b5c6b9145131548fb1fd1f7813ca10f6ec423d41f5933706fd, 0x89b2d765a91781c89192925530ead40e508000346f5dc74989548006714e53100013309519000c7389de33c4d60e683439b73ace0b139473058317ba1066ee9e10527786d456ba33740004461100ea962f924b998eae708a, 0x1fc2af6ced416bb4366729da22d3722cdda5c5ddc6addc37db699ba257b83859b90809f5e7cfcf2c02c003f01117db08ee3dc5b8413431115f675ff99c99bf5d3ba1d5a1004049ebfa2f31585fd7528bc8ce5ee3e5997b9e, 0x25d3945a800b51a36d0a620be2d45a800d89e44ccc5ebf182c2010b65e173076fe16a002d1df968a170006b934b4442000011184445497017af7d15ccc7601f1d5cfcad6a2e76c90b84a0a26f6e7128b5c6b9d6e28a260fb, 0x68aa62b6cf1d782d4005a8d97b3368f17523e47625b5b478eda47a252d6ae78efed83394970e5a67e58f9df61ca001cd39d132a45a406f48f09472800d97b33627918bd68485da8d1bc88569a5d762d764f5db476ae90efe, 0xdb1b44633a873fc5ddc3b402e0545ae3a1cba361d0150002234063ad1b73251ec792e11b56ee1523933706ce74fb2c74ecc1ca00365ecce442b548ebb945b13c8c5e34b6a2d0ca4d1a42ccd99916a6e6738e5d929882fdf8, 0x2a02c00088c2222bd462b08daef70ca2c99b8362791dfae9f736e3dca05769ed2da3b33656dcdce4a9d70ac9498eb46b32b41397b881500011b70ee0dc7b9b266fd74ee8756888c238afd408ae14e7b19ecbc69c8b663c0, 0x2a42eb0720e9dc7377c86e363876f90b0018f764e3adabb644dcdd02f7dbcb32f81c2d783eeede7ca9d10e5d958391005f1a242c006eb2083940073004c2d4002cdd3fca9676ea02e0024b80bdaafc00a800111844058bc, 0x740002f8699ec1d3b1d69c90d5959f5f56b44c2f90ef69c4af968b77400038e71be0dd378212b2560031b4bc25600361f8592e4a000118be04e516997a64889dedccdb5b1be1e3ae69d83c6b39d39a76f975769cd2ed0b54, 0x77a000cbec352d1776049edefdfe1fbb400088587df01f64e41922d32f4c9112ac2306a885c7d741e8ae66dad8df0f81760e9de359c809d3921af975716a3bf8e6ee533bcf8df0e1e5c1b87f04f1402c85800251b6b633a0, 0x876003758d3874002f8431d8cef7a748677a003813bd012ef4006c72510c400799d7f27a12800be11f5da6c6e05d3804c8677aed0005f0ec1a734cedaf86cfbc6b39bea2d6f90efe39bb94cef3e37c3879706e1fc13c500b, 0x5251d400699c75c738deca8763463a764dd9d8a1d800c6d1123a00067162a220008750ec3185fe07b7e2244dbed831a0f43bf50ec0079665f03226800d9b0320600013303206000db711222000eb1dc70644400182f0732f, 0xbea056f934bc7ad3a6eda16a90ef96f2f54121870ee8e85239548d296b7daff32f68ad1b03bbd001d834e69dd33a7e5196a96b2d4007219ab2d40068dec1a774fb45946001e30d21a40038b47591c00369ecbe4fc2f913c0, 0xd726965043b0011762679977a0038a7158beed00000c4428840010bf5e3ec7f45f442003561f82160009c83245a65d112acd6d4c9108fb61e42c123b484b174726c677a090005f0ec1a734ce3a77bb6be1f34d92cfbc6b39, 0xec1a734ce3a231b6be1b3ef1ace6fadf269d68669f4e9d55801b7a09aa0008c4eaac18f405bf07ee0d81b0009dd594f3adae3934c00118f44a5ab04ca001ed11129d3c53ba5b000d58788f1000ea7d522fcb5000648cbbbd, 0xb42d5a6cecf9ec92d2370b9f3306b0720ddf364007c3db5a67d5f8c77fc1e7c800f878ef4cf3ca37e338e1e79ddd3a7a4f6c7bc2405f497e00e67b000de51f27b000e6bcdbb7c579e80034cf24f09cfb8cd1b59b364005f0, 0x995b6b637c39ab367c6b39943d5ce90a85c60dba77029dc024f38b5e38090001188ad5801b7a006c003e1edad338eb9e0322728b4cb9925588881210bf68ed25ac5d84a6a88c7994430efb4739be0b8fc6b39be5d5da734b, 0x17c3a710bec1a734c824442ed25aceeacb22d4b6daf86cfbc6b39beb7c8f3f1ce7e6f8df0005e66aab542516a003bc118ad50941b0000644e516aac44465cc9024217ed110bb4877ce7b44b58bbe675fc252306aa5b5f0, 0x942b8f9e63de412e23471cddf11b8dedf1c27f000699c7422ad0b5654a5001915020e648cbf60d391749c30bea7d52507395c78f7904b83f1c7377c46e37b7c709fc001abf54eaccac414fc1093f91a0fc0000170fd98ae3, 0x8d06f800140c592a25b000018b8d71800217ebf159072a05137b738945ae35c8a2d7ea964f6bd8983ec7f45f5c60031614020e42ca8760be1a734ce3a065b6be1f0267de359c809beb7c8455a16ac7f3606bde29c564f6f7, 0x9b32e3776f388d32fe5cf6001ef7dfccb9b2000921408bf354000320485408383616a6f885e99c74a9612a2196b3aa65479c7bb6be1f3402be34fe0000645408399232e42cdf2a53f84a0dc431d87e14fc2e396d1779b715, 0xec1a734ceee97111a658e1f97bce9a0008af0ff1ed2f0007f0190242a041c1b0b537c648cbf60be1a734cebd8ba4e185f53ea9282ad4d5e73e8b6d7c367de359cdf5be53d8fc75ec7b3ec00699c74d3ad0b56ec1cd36c815, 0xd7d3c451c513254bf9bcfb0000923e9c28a31e4fe000ec17c34e699c740901915021641ccb83616a6f8fe4fbad4c2f60714e2aed24f4d5c59bde50f3ca5e3936d7c367dcd3c6b39bea056f934eb434d3deada9966f800356, 0x9cfadcfbf12ab53ab6394054bb6be1d6a67de359c918d7d7d6f90a31f7145a7192b43cde9a4d9a74000124fbea83ee3ccfb000090191fc280a967dd6a34a7de3cc559e228f1e9973113ec0065631060c7d8fe87e620006bc, 0x6737d7e7df269d685ab5439edbe933ca1a960034ce3a983b1f6d734f878ef6cf60d3950783eeede7ca9d16cfd95bab7a1df59339e65ec42ed29ea1800d8ff0f6d78cf7e2d265f672ed504001beec17c34e699c740901963d, 0xec5bc6955714515a114000db6686b8800a746fb4c824a97d4f9b451adb17a50cc1e258b363ed99d5b6be1f6bd95e3cefd4b0000307f713ea5da3bf9838995b40053a37dd82f869cd338e8120329ab30763edaf86cfb9a78d, 0xe7bdd3df4d5451b6abdec7a448a0001a313515ebd800e6fcf79cf60be1a734ce3a67dcd2fad226b44c36adf202afc9a70a3b43aedf8f5bb6e8a38df2ae38b2397d2a4a28a000699c75cd2916c7f86cfbc67abdd5bb3b72c9, 0x3be8a0007780480c88c56ad7fe67aa0fb8bdaef6249fa74000060c518a0029d1beec17c34e699c74090196b6451d538a8fb8bd22fd86bbd887dfccd5a899b1f6a983db5f0d9f734f1b7d5f8d43d8a8a00053a37c0901954b, 0x450001562a556ebccd52e5ad56680073ce746a979efa5cb4bac3000355bdf9cf37a8752c002f35cb34aa1800d538a4608c1001ab3149c9392000df6990480c914778230316ad56ad8fb6552edaf874ea2ff129cfdaf6578f, 0xddf834006f21f43e80073cdf54baf7800e6c317ba56d94373c00024064725799aa18366a5ad6a8bfe675fc51d7717a4fec4b52000df699c74090194fb450725799aa18352ec359a9d556ab545fc7bb1f5fd6ddb5f339a4a8, 0x6737cb4cf60d39b699f5f5f1aa975ff9937d6a7a7024065f32e7cd58bf21b895efc1bce79bcd2c3a001a7296db5a671d60d1dff379043f950cc706800d338ead0a96f8717878f2de39c214c8fae37c3b67c62e1fd871aca8, 0x5c1cf37d33115f46f0f000be1d3a43565ec1a714b7c36737cb4ce3af1bb699f5f569d685aa61e1463bdd07bf593bbb79d6f1db5bc00699c756854b7c3db5d822f0f1e5bbb94c8faf97c3895ef38c5b670f000be08a14b7c3, 0xec17c34e6da67d7d59cdf269d685529beb53d3b0eebc2315970f5cfa646c2771e9e7fc730fe1d001bfce0e1f000a94df5a9be08a3a761d2315954b7c36737cb4cf60d39b699f5f5f1b8e8120329ab17e431b0e255bf9be0d, 0xbe08a3a7760d39a671d024065e675faa552db6be1b3ef1ace6fadf2696d3ad0b546ad874d2f783ef17ab28a38a2b6a6ac86e39bb94bfcbe37252fe7cde0c387de737e08fddd00ab928003794949280034ce3a450a5be1f8d, 0x6add834e35bd07ea764b3ac592879e74ee39bb80c4b8e370fe60ecfd94cc763ed99b7f0fb66f3745b7fb1ef444052e7f53c1a3556a98039700031cbc578cf1001803000d6f41fa9ec1a656d71cc3f1b7e5fcdc3a000df5a9, 0xd787c6b51a5ef117851997e6e2d3abb39f87b0e1fcc1d8e2d0007788bf357b05f0d39a671d35a2617c9ade8369dea6d0e1d9965da5c720c4f0fe608b4ece2d0006ddc4f89c00740c3d89c006e2dcaedf0f000997a671d5a1, 0xc3b8ef6d7c3e04cfbc6df5c5ecc71a51b168001a5e99d92463b069cd3a05c4dd41db37d9f8f07dddbcf7df2ac678d0006f4d9f8cc0043f8d18f717800f0b2e30e800e79cea8dd2ef452e0004d59286fad4a28be0090194f1, 0xe9d6a45a754e2a3ee9d45e917c4952a969dd5976d7c367de359cdf5be4d3ad09e9e7fc730f8b40000924a0b4ea7c5228c8b1680024a1beb528a3b05f0d39a671d0240653545a6c4d6e7df8956a8be4635f62c14664b9bca1, 0x9cd944000b637af631c000d598a4de9bd0004d29d53a0014e88cd3a001de4b8c94a74002266f5f327a3da2289dd22d114940000315daa156f3b9140008e517388a229dc7a0006acd5e7a0df000d338ebb0024be1a70df228, 0x11c2380072edb7bf37e000d97b4b6f6cedb9ab770a91c99b8385ba1c7fb8f2161e09c4a76a501373bf000068b25b500039b09c1380039d7362544a800c5d10f68000c5d1b35d000cef9e73de62000e683e07c00196433064, 0xe37aeb6878aba1bbe8dfbc7e2fc858bd9002f2800800734e6dce39d002004006ed03a0740039b03a074000b69dc89fa7699d938eb1c3f57e9946eb8960cc1f2dde62d75b404ae7ce496defb6fc11ca6777f8a7e3c4c0039a, 0x59bb400e80052dc0be1edac76a975ff99f6173f597cefa3a6419658d89adcfbf1237d1324fd3a9dc60ca86bc23132fa74a116dbeb89801e41307c67aae48b3768001001d3bccebf93faf14b702f87b6b4ce3ae38a5d4c81d, 0x8e4b3400754e2a0907dc8b54be67d80a81822d34ce3a064a5b1dedaf87c0800c5e2a042c839e28980869d03632f09677768ef5d385b01de0fc714ba99f07c6f5d6d0f1595377929017956529b30020034cf20983e33d5724, 0x5e6a96b02cd000093aa7151822a07ddcf916a9400c7959b8f789fc3af7b1e529938bc0040063dd338ebb5f13dafb6b63ca532717b89800d338eb9a63ded7b28eff8fdb3294c9c5ee260035b9f7d89262528009d5f238910b, 0xef07dd6cce79bbde8a8107e532784ef4fa544d39e4a2eab58cb296aeefc4c00699df1ee7c67abdd958f78d630008cea7803005453aa800c72f15e33c4004008007b43c51b794800049c4885ce7e320023cec71c956a45f78, 0xd7b5abbc1f75b317bbd15021641f94c9e13bbdfa7d2ac5e4d39e3311c928b6d7c3e41c1f8e299ddfc338df4ddf3ee383564e13d5400001169a671d7600480ca3cacddb5f0f64f34e2737f8ccea54b8b2cd48bb9fb035ed6a, 0x8b3af0d574eeec07783f1c1f4a5d4cf83e36f535d6d0f1595377929caafccd9e5195b75c4b01d001a671d331a362c7bb00013a69d13c59ed80035662834e69c00024e2442e2f758001a671d02406450152e2cb3522ee7ec0, 0xd7b27f8980044e4d359670ca27264e6ba000b1d49ad9542a756a55aca200355a9352600314ac758e000008b4d338e812032cb1c4faaf588bfe19da773ed8316b6c8ba752bfccebf52d274e9267c77b6be1f0216c6f56cd2e, 0xf07e42ad71919ddafc1800db633867000f33c4f6d1a5d338eba7702eab2efac0b1eeddefc180078ef4b1ef7b0018efa9eb97e22af62da5eec003e1edad33e1367a4b48d3e7ac000f33a671d720ddea5f687550006975cec0, 0x69412032ad5af3c1f2937d3c7d0000019d4baa46df06000008b40480c80e9a5ea63c3c1aa5ad5af885f2903a0000081dea73545a0f034bae412032d6d2d6431f13607278910bd7489c9a49cd853c7e1c46f33ce79bc9f, 0x9a5af458cfbe9dc0810f557912ec55ec5b4a2ac00699c75cd2910b119cb23950b10000317b7bb0003557b2eb9a4bd8001c9249273d20009abae7d0799d7ea964313488dce79bcb4f40000d28240655ab5e7a0e2442e78fa0, 0x147144764d515633a2d48623269cdee2cb352700080006489c9a446e73bdf9ef37a97efbddd2a144b66500ce0002d00081d147144767a09aba671d032d6de6552a218bf21ad49b0d7489c9a63bdb511bd2739e7bcdd6cfbb, 0xc740cb5b0a31f7db24313488d277b41831699456c8b584b2d31dedad7a2c75c9fce9dc0810f557912ef62f58b4a02c108003a4977bf983ed12d05a000cc9e9fb79c9360492508ab001c47a2753e291463901d0002d00081d, 0xcc9e9fb7e99c740cb5b0218bdaecd2f54ed92189a44693bda0c1e51e2727e5a63bdb5f0cd52671627f3a7702eabdede54bbeb0fc762da510f6ec423d41f5dafc602100000788824e89ed278aa5d7fe640e8abcc9e9fb7e99, 0xee1bee538ce52488478800d610cd10800db66686700013305458800db60480900073ae683a875001a663ed5a9ce38763edaf87daf6578f3be21c00001f69c44120211d83c22f02100000788824e89ed278aa5d7fe640e8ab, 0x655bc5aa21001d82f869c9e2a975fe99c7517b5d9a5ea821d4b63bdb5f0f64b3ef1ace6fadf20ead2da75a16ac3c796f1cddddbb840fa52ea678ddfcbedc3b67ecaf7918b87f611c27b10fe35025bcc58eefe138cda3762, 0x16e0035842b44200376aaa16e00019024003d1388fb403a084788fbec17c34e4f154baff327a7edfa6443f4e52db6be1b3ef1ace6fadf21de884c1e0df9bf33969aa16f594438001f628c10801e22093a27b49e2a940efa7, 0xcc9e9f4c8321e23ec43af316f1f6b04e71c3b1f6d7c3ed7b2bc79df10e001798fb147d82f869c54baffcce99c75d394b565db5f0d9f78d6737d6f90756963bda75a15b5c73b7297f9bc6fd35fced060f837bc9682dd10a53, 0xf693c552e9906556a739b8db5f0fb5eca3bfe3f6c9fcf203ec5b80010e086f8001e22093a27b49e2a940efa7d3269579c5e1f721ba747dac139f63ed9db5f0fb5ecaf1e77c5b800ec0086f869c003c4412744f693c55281d, 0x2bd5f901e7e38a5c00024ea9c547dc8b1e20001902410fda3bf9831452d0cbca0d80c2c5b80020e28c10887001afab51a53ef17810800048007a2711f6807678aa50437c0438b7e9d21baa0fb8bc004000b7003c4412744, 0xdf3c12b2706e130ac00699c74cc4196c0d7b27bbff15ec1a720aeb25b3db3e774fef5f46517d32cb0ac00431f86ce781009db5a671d331f1b7cbab815115c82d0d3482a000a8107863f0f6d699c74cc7da46de537c3c6b39, 0x64084a810bf6841ccb83616b0ae45938877d53b462f52e3c2f84158620001902420e5405a836f6842c00f7eeebdf79ae99c75b035ef15ad527bbfca1c5e74998c31db5f0d4bc2bbe0b67a7f7a26928b906efe0ea679f7b8, 0xc77b6be1b3ef1b7d71a4620003b0b8c46876003baf44e23eda19800eea7c7897b6856003ba99232feda0a8008623ec51801efddd7be82406454085fb485665c1b0b56164e250768c5ea5c765f082aa5c00001efddd7be824, 0x49962317b6d795abbc2f394274ab7edad87b1e60c62001d834e77dd338e99f5f56b44c2f934eb435be60f9eb535bc00699c74cc7bef35137505f9f7cb520034cf20a695bc00699c74cc7b069cd89adcfbd6aa366abd179e, 0x4228e0ac3bbe1a739ae99c759635b9f7ad50ac8c1aaf45d636aedaf86cf99cf8dbeb7caa0b4eef9685f9d3482a00229222ab50ac00001efddf4194311463ed4bc153070ae19e2f8777c2312970000c800c15efddd7bef35, 0xec1a656cf4f26958cb5165eef188004a202be356cf7a02a0039d25d9430c400001eebdf79ae99c740901965882beda73ebcc7a76ab56daf87de179f34ed7307c66d5ef8fce0a800d59ab8ed1da001d8000f7defc0c812775, 0x6c2d6509d286265cc9699c74c2f5e8e4db5f0f64f3402b8f66ecde8c553e898030054d16ca770040034ce3abe1e359cdf2eaed3ad0d34f7ab6a65d34001f0f4ce3adb5cd00ac3193d18af878d6737cbabcf68c4003e1eda, 0xeea2dc0162cb35287bc118ad400400001eea2dc78f7eefaa5c0143fc7b15b8c802000a5c00f7eeebdf79a824065054a810b20e648cb83616b284e9002ad50af5efa28bbb6be1803be1e359cdf2eaf3d801000e523c001800, 0x10f73c1b739defcdc514b432f2836030b06c00001087943cd7b780334a7dc1b6c387f3076383600000a97ec71c93040ae3d2a139c1b00091628cc91978ba0540076fe6b8765c57b006003bc118ad4008000240640079af7d, 0xac1097639079f6a5c007370480c878887f0c648cb90b9e2a5c00001d8c090196bfeeaa585aa77f45b1cdc7d47551545a800ab5de179d604ee00000ec652ddd41203220e28d66ec834b5685a800003b181203254b8b2cd0f1, 0x3618f62b4e71c85400a8150002d478801d8c090192773f9b1cfe0000640901b0b500421d4b801d8db0fc2fcf59bb1e8dcc15e621c0003616a3c54b82487fd7b8a451916b3400001d8c0cb9ce64efbbdf9bd4bf76a5d4b4ca, 0x307eeeb692456f148192a1f8f596690b637baf643494ea809000183efe007c89aaa86054000012802dc5a8010000076303616a3c443815d8e6e22b7190020001b0873f9cd41902416a00878a97003b1aad1a53eebce50cc1, 0xd7bd831d791d712d2f878dd39a759c817be5d5fcdb4edd56856488702e003b063a56f14ab079134bf1e265f0f1bc574e3398fb7cbabb4eb4221d642c9e55ba85a8008a5596950364a3cbc43800ddaa881b00002bdfc00f91]
private def sub_c_0_2 : List Nat := [0x2baff5c4b420e28d16a6710ea5b63758ec17331d702db44915bc52d6db644df9df4bcab8ea98eeea56b28af59121af8754e2b250de8b5001e475c4b456f14ab06c8b99b6b637c316b34b5ec4cea87080baa11e121843800, 0x44a91bc570be59bbe5dc3934a2d4000018a4adc0af7ff2260fdd832adbe6b5feb896841c51a2d4ce21d4b6c60497c3a7565ec1a73e1f8db998eb810b5ef622bdfac9e383e94cf1be1deb85a800064007bfd6d307e47cd7bb, 0xd877336d6c6f87c83a70b7aca2dc0071cbe1d834e699c75d3bc6b39be5d5dade8369d87fd4cee257d13e5c868b1c545b80002bdfc00f91307eefcd56dd700cb5fcb420e28d16a6710ea5ae66dad8df0f1d0b5a44cc7c26cf, 0xd5fab3131c8247348fe00016a60fbf924002ade296b8f220c8d2cb59a5283da6be45a3e80002416a057bf801f2260fddf9aada4915bc52d700cab00b79763c4d290d89899c72522b98cc71d0b70012ee1c9a51e2002b05f0, 0x16e0000af7f003e44c1fbbf355b55beb8065ad8125f016e3e886c4c20e8b533ec0d7a7f112887048003c8a25b99b1f61c3944a00112e3dd871836d09b44a003c8a2587289400452d71b1fceedad8dcaba72c8aca89400629, 0x941f1ef80fbadb14b63dccd8df0f1d78d6737cbabb4eb422d457fbf90c0d87d000b998eb6300156fe475c03230609051ca0f8ff0fc6df0673d5ef934eb435b6290fb9aa65c5a0b502bdffddf9af6f4a81b0b716a00115f2f, 0xeff5b4c1fbb02a090518fb941f1c5ad607400540000156fe475c03230609051ca0f8f7c07dd6d8a43ea3ea2bb99b1be1f5816b8ebb04a2f7fa738e6ef593c6dd80b5001ae3c8ec3f0b28915800002adfc8eb806460c120a3, 0xeb18ebb074e6732a34e486be5d5f906efe10a67e6e35e1c3cf878b5000ade296b8f2328115f785e7f1ee66dad8df0f815f0c75d3bc6b39013596435f2eae22ad0adae382eb8df06257c13ac4a204800000ab78a5ae3c8832, 0x8a5e445aef7a97eec0b8170017c361015002ade296b8f220cb5b4a1cc9bdfc31f1e24894d2f139a5e262e5ccdb5b1be1f02eb18ebb074e02fdefbb69cacbc8377ac9591cf9d80170002d763ec387e2d4005f0b99b6b637c3, 0xd8d8eb90760e39bbf8dedf1c239bbb89b0000c8008244ce28c83efa02aade2979102ea87e38ba90c3c3e06bd9a5bdf806c7b99b6b637581372a00b8000186fb89710576a855bcee1740001900104899d168a320fbe80aab7, 0x49be8838a34ce05c4d8e6d87e165dc995e605c005f0b99b6b637c3c75d3bc6b3990d7cbabb4e1cd2ec78f785e7cd2910e60018eb90708533bbc95f0ec6a3cf878e6000ade29791543f1c5d4869763c31eec3f81182e66da, 0xb7ba011280078c524a4800c7251c9580073a134268007380b41680073813026000738e6c4a0940018e46d0da0010ff9a02413717c7d000d87e141209b8be3980076ff4f9924d09b0006c0e4c990480000a80156f14bc8832, 0xc7b2bd139a713b166230661b4fea3744712813016865da78caf09d0d9db4b2aed15226cb666cad5bb732804d76d9311c8c7c96895dd92952a882254fe67aa5c00068a7ea54006e1027b93716d2c93b8f68c47059b3095949, 0xc7b933706fdca116f71c47d5bb9769e32d9db4948ed1cabb31d49d0db8b05db92954544e80e3b267b1e2aacd001b4f696d1d984aca4dbf5440031ec5905a1967ea25c99bf72845b88fab769e32d9c74148e55530002ebca8, 0x9bea4763f7ec7784566a5e6eccc40063bb4eb34005bed32a60004afbe02762371444e69e0d0c59427262caa58b1bd4d52085e7b064fec4e88adf2c5d7ea72a31ea97530fe84b2cddc3b8b286e3cbb37f61eefb998e94b800, 0xbc24a422470740971db800da4f359e8dc740001e20dc1b80004cc0767a001cd84b0960031d6d3da5b47666cec64317a9e3da26cc72863f753ab727291dcf9576c9d08abb0d4deda66200062d13da7b3ba9e3dea1bbf2ac55, 0x662199dbbfa09a0bb70a9700175e57a2734e2762cc460cc369fd46e88fb4f196d2da3b336e3b7c99d4325ee1caa4a7711b3edbb8dd8a57059785db800da7b4b68eccdb9b38d389d8dd75c33650c7eea756e4e15db8c25e1e, 0x6eae01735baabbd758e8000d166e0a800c2e4b203800c72c4d89800c72c758e800738f142b857000e75cd09312600257df013b11cd3c4618b2860d1c98ddc5113c5954b1637a9aa410bcf60c9fd89d115bdd7950a5d4c5e2, 0xbb986e715040d798417a5f895942f26ad8c4972144f6000266144280016eeee3408c40032fe60894001ce86b0d6001ce39b12e25c00446e2831449b907f4f3033057a2738a8202fefdbf728611904db98eb5d62701efdc15, 0x964aef0dbd6b7a0fd8a2500116623659d62c767b0661b4fe82502bc9594f26e4fd96e786d00088dc522ccf60c812815d04c9215e413cb0f13d80039a0f01e00039a0560ac0039a094128005d895efe9e609612e15c225bb, 0x9a0bb70a2500175e230c595144d12bfa79815c224e205fdfb7ee509f7b84a40c8dc1c7b73ecc44a001e28c8190001e294829000309611bc2a618eb6f69f3da7d800c2f851becf6000a62f1b9163a00112e4cdc1bf771c47, 0x1aff60c5852e00257df013b11b8a22734f06862ca139316552c58dea6a9042f3d8327f6274456f963a9ca8c7b11f69ed2da3b314b92b292a8b406dab7bb0dc8c55bc5b1d12a250012bd139a713b1646d5d744a199dbbfa, 0x2923286400476e001e20ca19400317297c7bb336c6d1e3db48a46d3027c9ca55ccc9b930026c3c7c729d40c988716570aba93fb13c8c55574003469f75e6bd22aeb3b60ae95d00078c32464800d1ba0002004000f10a514a, 0xdb9b2a230c5943d4f59225c7b15763bb7dcfb8320e4bdc2eadd43a218eedb780161b54bf382ac5cabcead0da001847092ad5d139eada05a5e003174afbe089c4e9a78b311862ca144bace24e58354bcd528da1b400368ecc, 0xdcfacf70641c97b85d11cd42d88e9a000c5d2a0a4edad87b738f6cad97b4a57df013b11862ca1ea68971eec4f231546d3b7393b9f59ee0c8392f70ba239a85b11d2f0018ba57df044e274d3c59951b4b68ecc293b6b1f6c3, 0xd01b2f696dcdcee7f70641257b85d5ba874431ddb1cb5d0b8a2cc4f55b4fead2b8396002d8daf71f4fc0062e9505276d63ed87b738f6cad97b4a57df013a69d13c46e28a5c62ca1ea682112e3dd7927f627918aa369db9f1, 0x70addd053bbb493b22aa39eba1568fbd304e14c00775d0116415aa67f4f31ea6620a61542a67d9c556f3f8660a6002d853fab6001cd6390a81500039c78a1542a800018b8aa0800d5f9cd71000c5c6ab59949db5e8b1f6c3, 0xa6003174a8d97b4912cafbe0274d3a2788dd4f8a0c59434bca4edac7ca5d0449fd646ab38611c2472ddbe72a839d7e8eb3f454d22c775d87b738f6cad9d8f770641c97b87726500a67375a62342ce45b96209ed68db6a17, 0xc84edc252f47a956c2a9cb0018ba97ca8293b6b1f6cbd9db7257df013a69d13c46e28a5c62ca1411ac912d348b127cd57a2d679c308e120a7b8dcf6e2dcb8cb56ee175ca472663f8b790b2a9ca5c2b98e8459a36a9d27dd1, 0x34e8971ec591b472f71650dc60ad5c52f256151cfbd476e36800680b5f56d5c855c40f51b6af419569297800d016f6dbb7f54f6bed8db9714bd00037f70b6c553800c5c527406cbda5b3b1eeaddc2a47266e0e178ff7392b, 0x9741551d55d7bceb081bb7001ac1ef3de00004f696d1d95b3370ee4c93b8b25bac75231f1bbb5254e8f1a929aba003089cb6db4d000614258de70b9cb0018baf86b295e276230c594214d79e70c227df65ed29505276e227, 0x44e69f59225951b7365949e3db3b690533eebcf380da76f8fe2dba939593b2139e0a600309611d67b6b61ecac7b93325ee139bb93716b4c47db7719cc42ce45b96417458830bcf676f4d10b8886ef155ddc524726ae763bf, 0x54c003266e1dc5b8c15ab8a5eedc0062ebe1ac952e70c23acca4e80d97b3b6e71eca18fe2dba9d5bb8727291dc6e7b2aee5c644af211d076cb057d623c40369b72a8bf6aa0003807076bc6d000c5d2bef809d88c31650f53, 0xce184b08eb3c9992f709cddc9b8b11ee342ce45b9641c4168db6a1770aeeefd2396b9e1e36655550003177448b05276d63ed87c4765ed2be1acb1ec5954b9c339611a839d7e8aa854cab621e628d84af3ebb79ce7f73f80f, 0xfb7415d0007361f43e80078cf1599aa80018bb6e71ed978fe2dba939593b2139e54c003174afbe0276230c5943c53a9a0844e69d12ca8575b73659490a7c7b67744d94a995463f8b6ea4e564ec84e7829800c5d7c3591c9, 0xc2384b61e3e54d93325ee139bb93716b4c47db7719cc42ce4554372c82e8b1053dc2f3da9a2171b6222ddddc776d391c9abe16efe5d23a5245b6ae98d75c408263ce898fe95d6c4f22cce92c551662cc0068db8accc0007c, 0xcb1ac6ec659d97b3a5463ddc1b872802b7f4f332e86612c25d5353d9be15d2fec3bb37b71de610ee97a255e44b8a980039d7361dc3b800cb3974334e254c003176dce3db2b65ece18b2878a753be1aca5463d393acf38008, 0x88c14c59c59d97b738a29718b287a9a089518f72c1aa5e6add52e598b1bd7a249fd88a9b71b9edc587b70e4cc7f16f21129094fe833096a26cc680dcc267b1e2a9330018ba57df013b11b8a22734e894298b38b2a962c744, 0x11ace2cecbda5b3b6e6e2dcbab770bb675ea4726632c7f16f21655094be9731d0c40abdb7cf6e0753d536c7070f5198800c72f19e239c670e6c3439d73437c6e8347835d4292b5784ea419aa60018ba57df044e274d3a25, 0xc25b0d56ae82dee45b7e239ecdbb81bb7a9fb1c1d3d42de001ce83a0740031edb7c402612fb90b772ea7f16f2de0022ddb7c40261c85bb8b600309611d66e45b7e239ecdbb81bb78b60003457676e003175f0d659c309611, 0x68158c0035d6cb7729780018a0ea898db0ccccef486aa4a001ce06a0d40031764cdc3b8b71c59056feb6e71ed95b2f696cec7a31c573b676a4a8b7e5854b9672ec580cdd126feef25e4bc0002b7f593370e3dd679c004611, 0x706df5bab4fbc6e4706e1ac3a001c1373c2183400371c2f859bf5be0017c35941ad679c1c8611c25881b736f80f85ed0b7569f76edd5a7b52001c1d9bb4e002fdd63b4b5bee8340bced82cd800ba5741afd6f0017eed2d2f, 0x9ecdd5a7e1dbb78bf1a000d018eb4095166784ecdfb27077df178006e4d3eed37b6f57230e800bb17a2d4e58d636df08e12b7d876d0cf6c28de9c1b4f6fadd6d2dfbbb571ef5d6f680d96f75a900175f08e12b7d6870a4f6, 0xca88e55a655aece8cb681075cec72f8ae77eeb11d010000f19e2b3864cdf968af0b1597c006204bee4324e23cba0019c4e1a0ab09103bbc92002dbdd8d69ac6d4e34cb18d00063ab70ccef86b28359c1c8611c256f9b7614, 0x118f822b1050200004cb9bd61abf54b966f6de9005c7829895c508f588f822b90911e0004ceb078af1b1cbc4738e69cdb9dc90ce034628d52c95bee8dc7451cb03951bee50b08dd732ee41a834784eedd10500a5949de653, 0xc52265cdeb0d5faa746e3ab4c4b70a6116fac94a3960732e570b2a61bee588b0f77768f4293c106a37428652ca6ad2bb06f691371dd239779685ca0ae36aeb008145474ed5dfaf1b142c047db96e6dc8fd5c0c4304dc12c0, 0x132e6dce835aec1bda416072a3026912327f5d2b51561acaab02c1168424afd88c001aaf1339bd5f8a75608c27e0a2693d33900a000628c53abf566268f3154529af39048e5008c001923563c6c72f1034626d56e75cd338, 0x6fb8587b92d54ce88b45a17285846eb997768f428052ca4ef1e0e53ca80d51cab4cab372bb1200de5b4083b15242b1dfba338c4aac53b5160b3063cd47580a06008c9a4af4abd740200003439ac53aa7566afd5789b1cbc4, 0xd5f892db659caeccf1d5a8b437a6f8eb2ce18533937d6db9cf105dbceb18b3b383bf6d7407e79cff9ef3e828000f1755e26d598e44cbc4d61921cd868734e759c6aed5f8a754bc62c0e546fb9628fa371d5a622d85308b25, 0x2545bc14000c5d7c35967095002361e3d18b28459b31dc7b822ce11dc39415682b7f516f25e41c25acf6e71ed95b2f6971425eeb1d5ef03a7495ea6c7a263706d866bd21102be34131975c8b6fc473d9c8010b740a014000, 0xa6024800639788c6847800c25847666d1da5b4f26ee4d5bb6395f0be449c53a6171180031705395f7c04ec4618b285139a7d648965463ddb9b2f8f6ced942ce2c933ce002361b31dc7b8370ee4ca00ade6028e16ebdd9291, 0xc9b930d904a39473dfd459125960d52f354b9662c4820cdbd4f9d3d93f4cd8992ea300a00062ed99b6368ed2027931d4727e2fb4f269cfe166cb8f5f0d658f759e70011847096c3c7cb9957c435c22324f1539b945c9088f, 0xe11bbf1af0fe39c6f67f0b48db7dd876036014fa7339d392185c0f2be45c44efa40a60039b815002adf5c032be1f1cb8d1b051be829800c5d2a257df044a274d3a2741111862f14942a5c29828d99b4769717da604f93f0b, 0x2a0055bc521cd7336d6c6f878ebb00fae41c7384299ddfc6f87635dbfc3c29892be1d399ce9c90d7c8790530000055bc528bfe9fb9f375425c7b648693a2d8490000031495b8151cd7336d017e6f8e87d720f87b194cf0e, 0x14c0bf3702a0055bc52d700caf80b33607245af3adf4303bc118a5c14c002e0d8e2bf6374e180002f805302fcdc0a80156f14a2ff73f4e2d4582e015fb1fa76c61660024356515e2bc0025d064bccd57cc1600000bf37, 0xf220c8a810bf6841e5022bef1733637c3e058eba778d672026f975711534ed08b50003ef8af54002adf5c791065f1c5d0538e454083ca01660035c791d83af37ac9f0a600000ab78a405c29aa12e224a431b016c277d2017, 0x3ef2846076f1b9b186ef4e1cc003637789dd5946e8dd0017c3b069cd338eb6d7c367de359cdf5be4d3ad0adae3987c6e8003efde3618d6983b1c6e0008c11c8ed0d60003ef8af543e242e390c00002cef80c1002ade296b8, 0xd71e441913945b2808480002fc57aa0fb16a004730538e5c4b888b3be1ec0540c102aade29032943be801dccd8df0f1d74ef1ace677565be5d5da75a13d3cff8e61f20a0005a8b3be03efaa715f602a060815002ade29778, 0xf323980010900214c0bc51e283155bc52d71e44195cf36099e5015003b4ca2e0ba52d7c2e66c6f878eba778d6733bab2df2eaed3ad09e9e7fc730f8b50000075c79102fc547d8b51cc14c82918213b0a2e49ff3205c00001, 0x2a0055bc5202fd4f8a7748a22d579fc7b9f7c0d810503a373630dde9c05c0001716abcee7a673600055bfc7be1148a87b4457b186ef4e20a0000bc51e280075c7910644245a9aa1cc54083ca016a00029eb8f23b0a2e49f, 0x56ff1fe1f8dbe1d834e6da67d7d59cdf269d68629017ef1583ac015d71e446e71c06dc6eb28dd593dbf3201ddd52863e8a81b8003bc560e59eabe51b906efc6754d9cc837000017002ade296c7371f22305321f71f45a800, 0x945b1bac0b50000055bc5202fde2b01f734a2d7630b716a00000ab7f8f7c3b069cd338ea29017ef1580fbedaf86cfbc6b39beb7c9a75a11b87c4d80c0a651f457ed906dc77c67bf16e377d20b7001c7c9b8dd001a671d001, 0x3704146e00016e4240b80156f14a2a0fb8a31f48280016a2dc84817002ade296b8f220cab07a7230316bdc98a378f851c9fd8437000001d71e441915020f2805b80002e0055bc52d71e47bc56016a54085fb420f3ab1e9b8, 0xf2bcb39fec5053d069adf8f2f287b79919d5e678945c9f834ba185c0520038b12325a001e21552460005b90902e6222a121001d63e1edad338eb5c63ded7b3f6578c3be7837776ef4aeec1ca39f053e5491160002d46e6c7, 0x9b37c1508ba1674c8578af001a676cfc3db5d8229707e55bab6faceeeeb26b2ccb5424d6f80d20000c85a801d70057c8ca0e6f0c6976bd16e4276d6c902f3731de3a0a6ade296b6243b576cf9df4afc78ef26e37ca39512d, 0x88c3165084a7f4f30330960ac0ec598d20001a2cc0b3000e681d83b000e6b1c8560ac002fa5f54b42bc0009d1417d450000003e475c03216b2839beb622c417ac69902b0c414d2e15e0a4007c316a2dc0085302aade290d2, 0xe56f309083bb6d96f46e9abb1a7089a5a9a0348004afe45b3368ed2da7c2f26ee4d5a9585044618afe9e606612c1581d8b324200257f22d99b47696d3e17937726ad4ac2832c8d21a400257eccda3b4b69f0bc9bb9356a56, 0xe45b336c6d1da5b4c09f1ae4fc2f26f2b351b9356a5614111862ca13922bd138d28b248450000c5db8371e4c74e0b825c70bb96dc8a1210018b8694afe45b3368ed2da7c2f26ee4d5a9585044618a04f706e3c98e9c636d8, 0xad7bc497000d322d75b00122c4176cf58f878e85b90902e0555bc52d71e44194a0e6e0a7d391818b3aa971b0e243039d6c29510eef878d6737cbabb4eb4248777036de721877829001e33de8d2242003908a01a40032c4af, 0x2313aa4f8e6e24303cc92d25dc1f957abdd9b7f7c6f9de25a6b5efe25f5b15e665bec300006cd9b04bc00758951f0fb0699f18484b5028eee59497000f87a649778c25be54b516cc004b400799f87b6b83f2af56553766f8, 0x1f746e3ef84dae30000001f220cb7bf379a421c000b516e4240b801f220c814efa14699f615cf181bdf9bfbb10e0a4000b516e424148a3d8499f7d699d6c0048b105db3b6b648179b9d63e181556f14b5c7910652a250fa7, 0x1ce59514caf0520037c6f927f7e77f1472a77eaed32e656cfeed93f000f198f953000f1991947001d0c99937bf57689f94767f76c9f800788c80a3800788c909f80078cca89b80078ccb499800c7405c00ab78a5ae0190a3, 0xbe5d5f7734ede76847783690c0d8000dcd8c0a414800d338ebb00b516e4240b815002ade296b8f220cb6d7c3d920a6b0551a9fe9c8c0c510e303610e6f9927ef7f15f331f47d734c7b4466f93fe49b638d96ae57c73bbf1d, 0x20b3736c836d8439a4ff9925c4b783f2ad9feaf766f8df3b7f78969ad7bf897d6c472af2988360000a5798b702e72400c5256fadb631169d4076e6105db2056a58b0b0dd625463af863075c79106428e50092be1e359c921, 0xa96304d51c902a0055bc52d71e469749f147e64737147691f47d7a7e698f689d119bc4ff926d8e365ab95f1ceefc74739654532bc43800b99b6b64fc3d8c0a5798b72122c2c354b1826a80b815003ae3c8832d6dd608b4a8, 0x16161aa59aa39205400ab78a5ae3c8832a5d27c51e3e1cc21dda71102a000609c995068c4d785ebd1562b2b710e00014af316e426e66da06c21f614511800d8005ccdb5b2414af32120c80b836a9fb1bb063af862dc58586, 0xbb60a5a8032001686fbe80f63ecb0982900184b0bb7e02e00000e11cb0dbb2cdbb6ec054000018a4adc0b8295e6304848b706c057610328a3b1e3e8010000d814af316e42400eb8065b09218a3a360c800036052bcc5b909, 0xc479c3595dfbe1adb995a1ccedc5a9380bf76c9b0092c0c2d400001835acf10391c479c3595dfbe1ad930e6506cdb9a9380b597e8490b0001696fdb47124002f85df6940d800658cb20075a015b7605e03e17b4b4d1c938b, 0xe75cd06f1cc003a2e42e8fcf86e000c242c0600000039c3595f0bbed6afa41ad67881c8e231618e85a8b77077e307b5e6e2301b70b00017e305ea5d497f2d46a0ec1a7460000835acdc0b54bba2dc00001835acf10391, 0x16ee12d9610124dcefd0b7000007386b2be0d4e0d35abbedfdb6b4bb497e84912d001996d0121001a00a8916000e75cd8700e00039801a212001ce81a0340019c54520a0020d001c22df72c1cb6ed7632d8ef001c84460e7, 0xeaf781a53526dce02d25fa1244b400001ce1aca0d6b3721881c8dde160dbf5b17e7019970512e000007386b2be1781ad5f222dad890da816ed38908000039c3595e025b7c1a9c1a6b577dbfdf222d7cf11eb32616a1a660f, 0xd016f6dfa98722550006eb54c54c0061127e51c0012127e4fc00001834e4058670d657c2efb5abe9acf10391bbcd3c9712d27f6a89f800c239c3595f0b40dbdc0b91b51778a8df26a46009f8000039c3595f0835adb3292d, 0x2d80019c53e2d4001e33c46685a4000e628e4b709070e94df40be172a615599b75b91ba7d4d5b2a8db6edc622aad01a5350bf758ef6e832af6a4b4000d01a0b41dd2ba0d9db41562ae002e55ee68055800380711188aa800, 0xe35c9d08a1935e6e400068a1e6bc0071f298530003c5298530007162f86440071f2845080062847c620006aa2fc5f800338af45f80012d242484006997236de0d001c23849b94f6c2ede5bbdc9b7a1c0b7800c75b27c216a, 0xa68db6ee5bbc2901c35b4b69c1c084b77be0ccca16e9b906e4f4800372720dc800c72f119a9c8000e42ee72de85d9f6c71de5f238b517e346268c402d2853d1fa905858644a6066bd86e4a1000e4a6e4dc8004bee4369717, 0xd938eb97c8e2d85fb1622b000265e23c6d60df948b992c46e9cc3c0524895251ba000f15e333864c9d29ca25000e4359eb4003847095346db86f0a3773f40036c724e57cbe477232d2e4543db72d9a66e616f72048708e12, 0x18ba43ae100106b97c8e3618b3b9cde4e29d0ea0e02ba1996d2e00006c3160a8598b680045926889de6bf6e6cb300071f2ba574003c52ba574006a91c0380006ac3a875000338a809d00062e8fc9c4005b6baece91f000, 0x2e13d0145c74e857caf800e2c57caf80078857caf800e2c5c0b8000c5d1017300083400708b4bbe18ef638e0a24c69731672ed25cbb000c5d11d8d00083400708b4bbe09c7638e0a24b8579ae6542a82ad2e7001d0173ae6, 0xe49b6385f1d3d27ea0d298cb00071d6c9f0806708e123753db0bb7d45643caf9cb6ed7632d95f000dc60d0011cf84b08ed8e3aa600ce3ae5bd0bb3f2f91dc930dddcb76ddc35b4bc768f8735f0bc4b81739402ecb9b1e965, 0x1bad8fb200002745b0cda2ac7c003c419a334006b07d2b9c006aa2ec5d800736edf1e170000c5d8cb666cbd9c5971d642c87b9322eaddc2e85d4a91dc1954e829b58a5d8f48006715f0bb00078cf159b165001cbf96969, 0xf05cc77472df5adc50a61bbb96edbb9e90d6d2da763b47d7c2f133e5c0c8cc4320062198bb2e0000e70188310009d0331c86417ad2e323001ac217320001b2b96747c4e04b97e33e6bcd9701761822a0331c85cf7ad902e0, 0xd938ea0d001c25ba396f82f5a05c77ae0b6e5f991b772818b2ee5ed2d5dc9a606a480fd6f0905296b800041a003845a5b4ebc2c8c0041a00205c77f2fd9fd239feca441cb3a2f47c85d1ba49cf776a600cec9c7584b08f05, 0x722b04b7e3ad92064bf2e000106800e12c22a61704f664ab8000324e06c940072e54cc90006c9c74dfb56ee137593385efd743b4f19655da474368aa6752a6d53000e5fb3fa473fd9488396745e8f90ba374939eeed4c019, 0xe93d211064239eeed703903f4beb5a391582c9b4c921c2384a9a36db77850381096ee5f999ee9b907217f32a2be0039732a6540003459f6540031d6c90325f993000e5fb3fa473fd9488396745e8f90ba374939eeef82ae0, 0xcaacd9413990001a2a73360018b82eb34001e7c44902214cb998800d60fb997000dddbcd96800c6d31d93000ddaacd5980078cc1582800db6524a4800738e6c44889001bfc1d2e00005a796745e7fcbfa315fd9fb2ba3f05, 0x6db691bfdaff3e7230961411301e9a71ce37b3f9af75566b0f87399e0dc2719d5c66cea05fa7a65db0b5f1a5ead461dd000dfe2fc5f800dfe71dd400072048708b6dc2984b8e71bd9fdbb83ef1e9bc259332dea2cc787b34, 0x69cd2f8e71bd9fc1ddd3e955a0ad5ff0e210cb783331e9ae6787b26515957a8908001692f871ce37c26ae3a817ecbb616bb34bd4c78108eacf9e8c2bad79af5ec908001bac84108001bc9f4be90001a2c43e9000e4090e11, 0x30a22389590b80079f112a493927e732fb8006b086ae6400707e39c6f8374d64dd45c8121c25845b6e1465acc4e46cf733c3d4565564c000e4390586afdf4bba000e4090e116db691bfdaff3e7230961411301e9a5dc, 0x293722d21c86fee16d7db0bf3e7d82908f0aeeb87326e138cfb16f1e92fba17435ee0fa598903321b7d9743b283ae4d2ae893347d1a108001b365ec3b001bca18c3500004f696d1d99b73673acaba2b9d8c31001b761742e, 0xd708213d42c0ccfa69eaadf0b56a2d800e39c6f67f07504a21dfc47001b357dc40001b4b68eccdb8bed7e3b65f60031b23464c0019c58f4680034cb90243849c8db7c22db70a37766622603b72a697338e71beddc1cb4ee9, 0x1898b1963000ccef85ccd33c738decf8f1e176b9a34866227a4877330c1442ba8591e00071ce37dbb83a2f4e756bb87919772f8c6c87001bb517a2f001c738df6e93146f9ca6d8e11e0006dd9591c000390e39c6f67f3c, 0x88111f4cb9024384adbe116db851bbb3380f4d2ee34bbe0225a7372b99dbafcb62bf4dfed879f7dde097aae809916e3c6c3c7c58e43f364da00c01800be121d219887e90b15d487001dba8dd3d45ec86a7c870018e590b21, 0x18e4a9152001d6587498ef0b66aacbd00154bbc550eb326256000642cb29c487001dbf9e73abe18f761e3e2c637a7a4df9683907006674062768478001b35d03a0001b357ac5b00068f6b7858aebd40071ce36e44b4b26, 0x1bfe564bd0018ef2864cc978f4de1d93c268e43f6ff4f9924d4ac0002660c4870016ed9b53d4991e0005f06efc738decfeddbbb9e736ede9b62dc7890efa55c4ac5272f688d38ef0b66aa8f5bd959d452e8e164a0a92b8, 0x6597b25eb1198f340d66b74113e2163a8099443c12720060038e71bd95db8b4d11a707dd17cf87506b0f3d4f9fdb0d0b89b90e6b0005ccf0a622164ec099e9eb0cd0000aa1101ee42d2fa638006714165f00078cf1588b11, 0x390c85964bd9a07de7c0bb40800c0063635934000338b186b00071ce36e44b490864d10223e99720487095b7c22db70a37766701e9a5dc6977c1a75bbb99b2b67f6eddc00dc2b8fbf56ced83466b918ae92b88f0198e4321, 0xb5f6c1c23eef050b974785a9f34c0071cae9e1652c9a9f0009d44d3001b359eab8001c738db912d24219344088fa65c8121c256df08b6dc28ddd99c07a69771a5dbb6e573367803b5edfefd5a468cd72315f9ba4ae23c066, 0xeddc1cb4b912df6ddc8121c234d1b6ddcb778520386b0e0b808432688111c01f359a6cdb19a91f4cefe69800d3248709391b6eddd9982f567dd7bec52e6b846ee34bbe16edb95cce39c6fb71c8643722314bd57058e69b2c, 0xf3d7b70c33ebdcb1240cd918a572b94da281368006dd9b5368006392b8570000181cd3626c800de53626c0000d15f66c000de520640800ddab1162000dfebf57e800c233db0a3739a8002699fa53134c006992bfc738decf, 0x8340040b8efb6f6f59332356606179ddcab4baa87800dfeba9750008340040b8efc238e8355e26961a6ee5bdb7d4140039a0d21a4001fa8340040b8efc25b271d71ce37bbb6aae00736edd8749b7cbf784db7b7ac8f83377, 0x1df846df5dcb768fb1dab23e54ce99800835963be7758a400709611e39c6c0bdbe1df86eee3776974c2f85e2f4e314012ee751d2678f09e246f996d047b032e99800c6d4969800067164692800018768f91f19fa7c800452, 0xbeb53e9f4fe2778f65d93b001bb49d93b0000339c768ef30169f000dfe1369c8008340040b8efc2586eee5bb6eed391f1c8bd771da0535001068008171df84a87dbea6786eee5bb6eed391f1c8bd771da053300106800817, 0x2e3be6d505a664ee6cdbdb7d86df4b7755cadd52ac0a6000b832eee13d249d800ddab0160000ddaab9570003f5068008171df84b08ec9c75c738decaa6b6fadbdbd64cc8dbb818392bcd7ed395d57b70c76267cc8433764, 0x31c738decaedcc9a879c95e63057ed395d5367b16f1ec9c1a7f70fc678f456533ee06425df91ef34fbb4550798187ac8f065c18400614c2a40a998005518e9101df42d3f9570009a7b271d15fe39c6cb49fa834007094d4, 0x2060736129a8dc80bb771dec8eddded67c1aafadee0c3b541cf49f04bf7a6709525eb5ddf06e1e8e5612c4437e06bcc819d53d25d8c536049250d0f001b6caf4bb000f18af15e0016f47341a00205c77dbbc22df709089, 0x7768e5dfd612c6fd5e609dac2002f86cf877571258f192fce7bca6d051584006eb1d7570006db24d5380071ce37b3fb76eee0fd3384bbbf4c8e5dfd4500057e6993be39c6f656c9722abbc778fb6f8eb67f6eddc5a60d5bd, 0x3b268debcbe13632e0b5e90cd59c0015fe39c6e6993bd95b25c8aae2d38ea87b90b76b8193440a8bd887312102fbc783633f1fdbbc7764e1e2b3b8190e9230f08b6da66133092e8bb8d2ef84470d78eedbecfdddc1d0bd4e, 0xb4ae2eb0800a1ee40afcd3277c738decad92e455778ef1f6df1d76e2d36eeee63b1ccb803592164d84709017880ddda5b4e88f517b16f1e93d93832e8099c3f198ac187dc0c85619fd59f1e9a366d25d36d610018ee7f63d, 0x6f95f400699c75685c5dfbb4ada1a15fcaf80037fd76af40032864c027b4b68ecad9992f717b1d05ba4f01d342f3f9da92aaec0010ff2cec5d32b9000de4f0eb3800a1ee409db91b6f34f1d561a68de75b12116f99c73732, 0xee05ecd13cd2be000b495fe39bbbb771bd9fb2a69ec9276e46dbaaef1fe3a87b90ac33500092d2439c3b00181cdacab3dbbbe1782eeabf130d6b4e0696b7c39dde83e1e6deb957a1595f7b817b344ae09d800d338ead5d7c]
private def sub_c_0_3 : List Nat := [0xebd834e35ad696ec4c6b372377496f1ce37b295778e2bfc3f871ed439d9269d72afb21caf800c9897dc82bf532f0e69800e39c6dc8ec9d94abbc7f6e22c5a4560f2f0457fb1545880b459315f001c738d898e9bc1b19914, 0x22c57f97d0fe47c936c48e2d9cad4395f001d1b97f45e59b25c8ecfd95d1f82d0fe93d21576422fc73d4dbbba1e003a372fe8bcb364b91d9fb2ba3f05e93d215764258273dddd0f00135000c1a7204874cec9ce1acaf85e0, 0x1adf5cec7370f4ec78006fdcb774331b18003947841cf5eac400013308ebd000c72f11883100017ead23466c775ab0800721ad2ddd346f3ad8908b7b4ba6733b8bc75cc85b8002d335000c1ad679c1c8391d64486eee99, 0x1490d778afd64d66163d9f0018dacad98000ce2cad95001e7f67801b7d6df0937ebf2d9da673c41163d3d53d20b4498cbee3926a860f82e8d64e9c8b637a0f1eba7a000e701e03c0018dac8d93000ce2c9d91000f198cb19, 0x64d66163d9f0002de0d001c2405c77dbbb7d6ddbbdc96fc17191ded6997871d5bdec1a774fe04bf2d9f01d8cf3e2253d421b3e9e80079f16f068008171df6edc3612b7d6ddbbdc9c74c8ef6b4c6fc227b73ee4e74f3ab32e, 0xb6ec8dbbdedb92d319f63ad93786fadeeb7b585c2df96c4d9ee9b10673f0ec427a6a457c000b78340040b8efb776fadbe126fd7e5b3b776477b5a65e1b938eadef60d3a1734fe04c076313d6d734767ce48c1a72f513d000, 0x2fb271d15fc765a6df390b6ec8edec1a1deddef6b4c67d786fadee946d9ee9b106a580f0258cb3e7257ef62ec93fa5f1d4bde00000c1ace0e4359121be17819d5cf0004ecb495f16f06800e11c2405c44b7e6fa3bedddbe, 0xe0cba387e332062b3b8190c2b8f71f4fec4b3590be287768e78596db5ecc7047014f6cbb1a000dfe10b14000d9b35a6b000d9b0271280013302604800d9aff70a800132ff5fe800c2272dbedf1001849bf385bf2d882e6ca, 0xc91976b9217ec93fb1a000f45e3bc7f6edddc72083bb750813878acf04b46a2e52ec5dc0c86159ad8fb2e800de46af2900013304208000dfe6f324000f1de3fb76ee6fd691c2df96c5b2b67889c765a620545ec5bc7a4f64, 0xedfe9f3251a46b379f4ec3f0bdf1f9e60001bb51aa35001b2aa72141574031e9b83460932e80067140280000c2205dbeda427784844d88bdedf9c2df96c4173656c9c7457f1d969b6eddef8e1bbb943d57323e38dff1a326, 0x7d3b0fc2f7c7e79800071cd958ef1e9b83be764d1f8e1371ba82673cec0038e5dc72388b2c1fad95b3f6495fc764ecb4e60c7a6e0ef9d934744bc709b1551ba82673cc0003758cdce60031746e8dc003758aa154003b74fd, 0xbb986da5b4e6ef7c2e9e5dcc1cb39ff2de5fd1b74747c4e0452e782252637d69afc2bdbf321639652c8006db02204400626d58044088002bf8ef1d6c972388b2eddccb07e89d969cc03073b4fdedfe9f32530d8ef53b1cde, 0x77efcbd3184ab8f1f3b000c7bb0e7f4dee1caff30000eddc1f656cf7225a7877643688e7b13bfbdf10193634001bfd69def001b271d15fc764ecb4e11c2405c44b7e6fb692c4385d9fb2afcb62bdf8d1c8b5f3f54d7110ef, 0x88013061c47a8aeffb17a6497571f963dd8658e7a0288f15c4ae5eabd2cfb548003f4e4764eca55de3cb4e3aa1fdbbc715fb9f35259634e1e2b3c1612205bbb83ecf1138471d93bcc13f8dc1a33c0c99ddc4047213223f0b, 0xca5d89d4770320f1f61e3e9ac7f1a335cbf3749c28de61d0326e8bbf387f0006cf2d27eb1d50f723b27652aeddd9d90bbbb473c2ea778fedde38afdcf9a92cb1a70f159e0b83817d697c6ee34e8c57cb08b4bc24ddf1d93b, 0xbf25b0001693f4e44fe723e49b6395a9250e5b0b60002bf73e6a017d697c6ee34e96518af96116967e9c8ec9c74df70937e1138ec9d969d9543d5771cddddbbc7f8ec69c3c810accec85dddea964d67f247a2d8feaef7bd2, 0xc7a6e0ee9a33a92faa7024a1e0008b68068cd0ee9cb2001a674d9fc00057ee7cd4c752c9a416cb7ce42de96c00057ee7cd4964d231d61102edf70937e2d83bededb6bb9189c8b4b69d86ef137767d7aeb7b64bf574dc2b5f, 0x18acb87fc35de3b157ed5194250354800ddaa6b62800b3164cd56be001d13b7fa74374088c9a737b2775780067140a81000e37b2b2976ff4f99055e7623269cdec9dd52002dbcbea0886f3b0009fa7ef8940eca400365116, 0xe49b6073f2b50e414c42548429500079f2bf73e6a6126fce16fc96c530e46dbb7702e3bd91dedbb9a66de916b6d06844e11c764ecb4f1bd9563287f6e7dde0b54b210cd2ed8ceafd7cb59638b637ab6c1e2dab138e3ab736, 0xc848f5db1cf776a9160d8047a0019c580b000037496c3f857ee7cd4c24a61c8db76ee05c77b23bdba66de916bc3a76ee7b1c22df5bf089c764ecb4df5bdd58709b85f657e659361620d4b4fdb0c07e7f54f1ce5f63247723, 0x2dc001c8f24e37cfb8e647d5391b75000c8b91b23000c5d91b23000c5d91722800623d1796e4ec87c8f6c0ade56a1d2d105d5200321643c8600366a3dc9c003696d1d99b73656ded9caa1d0e3f75393b736e373c883716e5, 0x7236f4b4916b6eddc77b23bdbba988e4ed9531fc76ecbb9847c16f8de3c1a1a903df38ccc6f70df6003848eaec4f1cb76f9000c457ed45b30b777c000e0fb2b67f0be19ccd48f4d2dddc3834353203a881bc7dd80036d96e, 0xe58864f5d08dfa00034508a10000afdcf9a9848b62987236ddbb8171dec8ef6ddcd336f48b169dd295188eead9fb2b274c7edde3fc76fbf5bc3f87764ec4bf784defe0db15615514a80009d95fb9f3500be121125b34ca98, 0x4a9722d21c870ee16d85f9686d89b0dd3d3ec437ee03d95e7ec671cedcfbb7ddf5bdd43f29305d7c6f73b1fbe250392a000f3ec42ee1161127237eecab19c7287e52edfe9f320abcec464d39bd93b948001c8621c9b8df1c, 0x66dcd79b76f514fa62d70b056505139347ea5040076ee0fb3f19a91f4ceff7d80042e859dde5200079cea1f082143c0016c3f9a64afdcfc233500bb7dc24df844e3b2765a60d0efb6ca61c8db7b7ac8dbb916bb97b6f0e9d, 0xd3ed034f5c8390eeb8750fca52fb39857283c038175a761d27a8f0965beb638c6fcaa2a9453366685040076ed9fe3fc77ad8e3c080062e8e31c4006eee39b2b67f82eb4eecdbd72ee05b8c8615e00000e46cf7205a623efb, 0xea3c2596fade1ecd32aa828df1c6f631198fc080063ad017219fc71000721453368de003b76eee39b2b6795fb9f8466a0174a8e435a5f1bb8d2ef834e2d9849bbb333f4e44fe37ed12df444e3b2765a7d9688ba0d89b0dd3, 0xe40eeddd471bd9c080071cd9e6deb9770e9a643836f9e4000188addb31c64006ca2d857ee7cd4c24951c86b46eeccc0bdf12d3c3bb22bf775d8ae4709dd37bf83551d8bc100076ee39b2b679fa722e40b4a20eb4ec3a4f82, 0xde3d8bb819086bcaba7800207be795000df7dbb83ecad9ee47837a6de2efea2c6f8e37b188cc7e08003d8941c27dbb7715fb9f3500ba54721ad2f8ddc69c5b3093776667e9c88892765a620702f1fe3b8270f15840bc1719, 0xe0984fd9688282001c8b11c9dc10001c85fccab81000f63b2b6795fb9f3500ba54721ad2f8ddc69c5b3093776667e9c88892765a783f6e28384f81447df7c1384f62ec9d3d493bf8df1c6f631198fe3fc77ade1e50400709, 0x1138449d969e59d1796f2fe8dba3a3e27e0aa47a4f82c846372aafa1598c3812c1b91ba52617e2d402534e3000057ee7cd402e951c86b4be3771a716cc24ddd999fa6fda24b4fb1283d17a3747e939097d702b9118a595ec, 0x97a00c1800300057ee7cd4c24951c86b46ee05ef896cb9118af6141dd38c0fd634e39b2aee34e7225a6f7b268815150b4fe3b32f82bcbd0060c3a8000dda0c018000283b3cb615fb9f35309254721ad1bbb3302f7c4fd391, 0xea1d242616c2bf73e6a612721ad1bbdc8c61bc78355c02f7c6315ec283ba71a6cac23771a5df07238ec9d9690ae00e7f54e42de3c618cb792f30b1803000951c815fb9f3500beb4be25b309377b9118b18141bb87eb1d9b8, 0xe3805ef8ddc69ce44b4803eab3fa5f1d9006003182543f510223f50e92130b615fb9f35309390d68ddee46f1e0d57374eeee0fb2b67b3302f7c71d93b2d35390b652f1e8e461bbf79292f1eec39e91e213066eaa0012a1fa, 0xbb8d2ef834ec24ddcfd3912d8df444e3b2765a6e46e98c58d2f6750de3c1b19d5c00767d93311c91e8a7f216f1fe3b87902f5af4bb83a8244f1f1f4d668cd72e900300057ca096cb9f35309254721ad1bbdc8dd38c0fd634, 0x210000d29f77a7a78003c561ac340069eba3a7e6b0003f5b2b7716977594b871c8eddc1f67b91721ad3304fe37068d9344088fbed9b46f4dbc2ddfbf0524637b81220018c3b771c283b2b6795fb9f8466a0174a8e435a5f1, 0x97c6f8f39d481c00c0016c3f857ee7e119a805d2a390d697c6ee34b3f5849bf37d2778ec44b7766650718003245ba6d2385bf2d866b6996ff6c2d7f9f60a5278e30d0ae3d484648f45b1ec7e9eb33461d46c1487425f8ec4, 0x96584fd968800600391f24db1cad4971be387e8b578531050882857210000afdcfc233500ba54721ad2f8ddc6977c1a716cc24ddd999fa723a65be889c764ecb4eca2838c38e6ee006eeb87652245ba6d237fb616bfcf908, 0xb609e3df37f284f284715f0002661b142001ecb4414100106b11b90276000b495fc7773f08e129a805dbf6892d8951c81fad68e45bbdf1667771a5b4ebe000f91f24db1c6cdcf3ee57c72e464750fba631646bd9aa4847b1, 0x46c2a0e97be2fddcfc2909842fccb6108001d70475af2d8001c86b4007a6490d34c38e4f11e58cb26e6e4462bd9845b6e14bb901da76121124b344913b7639d2ff24db1caf85f28e47ec4384b21d37e4a0e13622969ab905, 0xe0504a138cc57c007401843080039c04a0940071f2784f00072de85d9f6c71de49caf97c8ee4da67960034bee435a211c464869a658c2384873e1cb777732cb6d72644cdce1480f721b7889696d3a31170be17b0af908, 0xb6db638ef24e57cfb97c8ee4dc8f96f3fe596f5b7da19ed851c0f0344a806d8785e6868d21cdc9e84f1578254e2308830a82bf378aca09d89adcc94b45d9bde508c200029e7c455f2de45fca09001c7cac959000f14ac959, 0xc90003405bfb556f6d4370c600021b6b5cc6d29bb665710d4ad2dfbbf5691a3c66001845a537680f0d80015f3f9a73494d6ba1a5104800d33a3caf8006dee06fb959001ec5af7b2c26d3f4e4d620c0020d0011cf84b08e99, 0x8b3d6000338a855080062ecc9df77bf39ee9cde0440b0b5b7365f1ed9db497af5565dae789bf920e8b526a76417aff60c5c5ea0005e0a31a6fe688755f45d540019793cfb3aa800d6102e058006fadc6d4750000220455a8, 0xd5be280032ef123ede8f8a001b33656cbda4cb8770fbf1311b731194291b7c4800dc00b3bbf8900004f690ee20911a44934eee0007875488dde48c9712c6f61fd86aeec000d80a8c58974e9267860e642d285a84274d3a27, 0xda5b7369813e45caf266e0494e9e5410f2c62805000018272425ee3dc00b009ed2da3ddd970f088c4649a459eee003a98c58a32859704bda3b8f696e0027e400062e7237984b736edfddbc56d1e3db4b6e6d3e1793545ee4, 0xc10d53cfaf5eb0283bf983ed102f6595ad9db4bbb3f972fae35cf3c410f42a275565868fc2cdd14000126a76a8ddd800068a8d518003c62b4568004366b425bc50a01400031735a723799fd790eef287d3f76f13b6368f1e, 0xe7039072000e704188300041d168a349bb0905d424edb3b69ecbe4fc2f913c0524c6c003c678ac6d7a8008cd681a95fa6b50da0d5f5d659d3e8e776cb759c45fbc60c42e5dbdb51923a85e7722dc1afde6531819a2b82, 0x9c7af2ab4f5179aef596705cabaf7aec1f129365a738ed1287c4800019e2671ebcaacbad6a2e5a55e240000c502543159073c465eab6bd1aa6aa950b65b3162502a1271e240063d3466e005d109ebddc007b43c442e0b758, 0x266052eb0001a2bf26c0003566e296270000066b2ce09b0a862bf5e41cf110baac65f5e8d53548a09c30b941b13bd45d16dd4baa46d1aa000066b2ce138f60ebcdeb559758bc5a8b975dcf5ef52d136267f129b00000c, 0xcb02a811de9bca941722c9c600034503814001cd0730e6002e63321061ca9f758eee4e09ca9d04c34136796fb33e1858004444e54eaac04dea3e36e10269b0cbca0ca1e675f8201a0340006b7d73b49ed2ebd7a3428b8d0, 0xa071d7b6d42dc411cc451ca23e8a3a8000d16768e0000e1683cb63ab99ba524c75d9db4948ed115db2a8e6e6dc677423bd2a23b1e3a800dc1b85d66e4de0b4d7951ca380003454ca06000387b43c442f15950451058cb809, 0x13f1987f7b135b1ea8511d7011c005a0f2d8eae61518ea2f2288fb1d8f9c4a86508fb8409ee2ca013769027b2a34d6cd5808e0004ae4cdc00bb286e3b0011d49aa1ab5473d10470018ebcfdb4b41e5ae6151bf7ba7616bb, 0xdefcdc5148654b5580039c0f41e80063ab98251c0db40e138e8e412e2442e0754c001c47da40ea380000663c346135f8f3b3a509a71800019ce3b440009a002fd9516378eae66e9b401cfcb79fb681c2718474444e54eaac, 0xf555abf6fa45a28d26bfa870f6d40ef74edc4d05c5cd7f5580000c502a04000998710e000399afdce79bbf9afc001ad31081afeb69f1ae4fce946f0b815508d457e00026606c0d001ae35cf3c7b6fe85e0a38a23ec7677d, 0x7f4f6f32774ea8f72bf000835dfcc1f68817b2f670a220e8b451a4d4ecf6d05f13d7fb062e47e0018ba0d183ed102f65ed2d9db738f77f810501fceb8d72cb85e0fbeaa2884e7850411f8510006b4c40f890b3604935d419, 0x4ce9360cebb503b077abf8e260031739212d5f8541d24cf8f206bd1d9604f6664cdc044dd3d7e00025abf59dcc9ce7ba737c78f735c8fb7a15f800739e6efe71e00072425a06bfada7b2f85e4d517b9356d9d001be8838a3, 0xd37a774fb61bcedd2ed2f5b9854588392aad1fabf07ae27e27c573beab070f12078151f800099839070001509eb065edec1d79f53c5000e271447d8ece53d579b97188de240073b833d54006c1deafdf9d800df441d168a3, 0x355e898f512144001e2b1e63c003ccebf7f1c4c0039212c1ea06d9dda7b2c91a5dc9b45c1fd17000e681f83f00025a1b3398cd681c441ac61ba59fb5abebacb3a7d1ceed96eb3461418e94c35268781aa65b7bf77eb47e90, 0xfa39ddb2dfb6a5759a35fadd22831d298d1fa434de9dd3ed86f3b745ea986e631072425a3f6b7145be883a2d14699d26ec24169da1c4340f4288000998690d00041a175b10fbeb772e28b1e1399eb45f89c30ad435521a5d, 0x61ee5dedf531e1d524324d000d699cc66c60cff74c368357d759674fa39ddb2dd668c2831d298d1fa434de9dd3ed86f3dda5eb681a9343c0d7e9c431012c11ea60a2b6ee285100067319ad038886d069ad63067f7d759674, 0x6cb7eeeb346bf42831d15168773347e9b53098703690d3ba7db0af5bcedd18db0b08e28b81b0ff6878885e2b2a065dcbc0a40f0820e07a1400004cc20840001268d5271dd54b2a53466e28862a5cb581878004444e54eaac, 0x5eac6f1d6b2ce1ed0f110bc56540cbc0aa05c6903ed2da3b28eeb0bbced86e107082422c3c3978390d00039a11622c00093721081858006ecde6d40a2000ce6335a06a4e221b35a620e484b41ac61ba59fdf5d659d3e8e77, 0xa134359171ada434e3aa22273388049d49bf1d400068a1b434004123a938e0b073c78003596700c822c3c30fa2ec8b88f1237d412a600078ac89910008fd0668b800d83bd4ed40e2a041dfbc7e0017eb40151f6384fd95d6, 0xf6384fd9261b99ba6d05e76c370adc070a991d7b7f44e23993c48a8168f47a9f148a31caa600084cfe8d189af0a90fbf983ed029e5a7890018eae66b2ce16831e7123e26c0926ba8eb38e074750018e930dccd01ba6d0796, 0xd77b2c69ed28160031d5ccd659c2d05c208fdbf88e64f1211c0063ab99a0359670b418f23af12b7011e71c0e08e003596703602a05a63ce89c47323d1ea7c5228c72b84002eb6b2ce19d3e8e77c75a3f4869bd3ba7d7ae80, 0xd637605168067f759a35fa2a3ec709fb2c75a3f4869bd3ba7d7ab1bc0c986e66e972425a1a54c126e4023870b68e27cfb8fb7093587b61e0776a05923e6ee5eab57e08e001c9096b3b034d8123afce5c91800307da1fcc0b, 0xbf5acb381233c442f1595027065d03c1c24600034506270003596702713e11129d558cb2bf923001ddf59670eb14f89c13953a09bd40d04d865fcb7d9a12098003106b50d8506b2ce19d3e8e77a5ece6335a071158da9658, 0x1456df5a37104c000503398cd681a938886cd6988096d659c32c674d63f46ec677a5f58c51680c75ec4a8ee967f73347e9b4c384eeb690d3bec9a369fbf4bd58d8476641cbbb82610819045878247adf627131a035413000, 0x1a0003175f3be4113a5b9212dab770e4cdc0e8771847d99b4769717da7c2cd928b4ac210238001330bc42000dcb7cef9044e96e484b6dcd96ebf0f1a02f2cf4238006b4ce6335a0710d4850026beacff405aab50d42fd092, 0xc5d7eb08e50c9804f696d1d99b73656cedc5b8fb6ee4c6fc2dd7bb2c6ae7d48945254669d18ac758ec4639042f6cf77bf3749b140209a59ae4100009980893400047ca193325df3be4113a5a1f3d834091800434259c9487, 0xdc5b8f20f6ddc9ba5d73b136e2b93b291808eb3d33bf3cfbc15e8165a2bc9ddc441d0a6469c768f9adcfbf34a363a00064c02721fa2664162cf42d0202964d67040400011f2864c0277cef9044e96e484b1a02f2cf587800, 0x4bfec6d468db43a0b74dfac1cd05a35fcbfcda381e0954ce2b71650bb5b8f26382c8204f696d1d94bcabb3bb57ea65e1c0b001b271d0f73bebc80062e6976a2fb341c23ad731b3ad1b6872864c027b4b68eccdb9b2b6764b, 0x8697e3526a08a0002ff5fd68b0d00037f817a61c86b4f636a346da1d04dceed38a85f7e34bb45d29826fe36885e0037f68df63a0b74aa6dc594371e4cc8392c09ed2da3b33652f29a6eecf02063a6345da92a85e001c86b4, 0x715769c1475e2fb476525fd1b847416e9089b8b2876ddc793269e41c96eed101df9fc8290b6b33927c4859b0156346438f51a67b0e0ba3a2a27973f53e291c84f000c5c97dc87b1d05ba6bb6e1c98e850f9dc4233fe3a800, 0xf63a0ba5b4b69d6a346da16a9a6b4eea572576d9d356d1da4617c506ff02dc86b4088259c55da7051d78bed1d99b7365ece13dab770a91dc1c2f71e1e3405e59e8d30018baeddf3be4d6f41fb1e96d2da75a8675685c86b4, 0xd6834efb60b6cba7da2e09715769c13858eb02f8b89eda3b87666e0db9b2f71b9ec3c680bcb3d13c000135f3be4d6f41fb1e96d2da75a8d1ba3b48da16a8d599d68272576dbfc2f1a6172fce0768c34c00026be77c9ade83, 0x81729d71eb9d6e74a3b4aa1f735571800da7b4b68ecc22fbbe6fc0b0018bb2864c027b4b68eccdb9b2b25ee2dc7905d5ba418e059db0d300009af9df26b7a0fd8f4b696d3ad468dd35a76d0b546acceb4104472576c4b390, 0xca193009ed2da3b336e6cedc5b8f20f6dd07ec741392bb625971b3d26a5e4b23b1747eb1d58c71e6ed77819a94fcf0e97cf96ca54adc882b4b8c0015b1b3b48ad8007883646c80078856cad800c5d8473277de73dd0ae1a0, 0xd9992f71682088e4aed896bf4dd08230f1d0278f692a808ed4e9c2f0018b813047dc5db54909e8357cef935bd07ec7a5b4eb42d2ed4123ca193009ed2d9db8f20ee4d05ba4223a3f58eac698ae77eb8d2309e0018b9ab33a, 0xda5b47676e2dc7907b684472576c4b45074627bd609575644479be813c003583e87d00032864c027b4b68ecad9992f711ed255011da9d38a0000135f3be4d6f41fb1e96d2da75a8becd06d0b5624611f2864c027b4b68eca, 0x8625ef5c0c71e6cf6bc664efbbdfba737528f63dd9c1ad26680062e04c48c23e50c9804f696d1d99b73656e2edbb904f3b273e4a8563a313c00317026be77c9ade83f63d2da75a1bb4e2adbb4bb517d9a092308f94326013, 0xc9804f696d1d99b73676e2dc79077484472576c4b5f66830bdc2f4313c66987c501d0ec5d1dff15c201d58f21f07044f000d60f98e08006acceb2864c027b4b68eccdb9b3b25ee2dc7b9385bb2472a4523145334ec69e3ac, 0xd05ba42209661eec52c9b736a2b948bacf4cefc0a2bd02cb45dda99af0cb1f338a51cc81f3000a4bde3d3e2aab54009ce3d978f9800626d560500a000c5c09af9df26b7a0fd8e82e96d2da75a8d1ad16d0b56c2248c23e50, 0xc83b93416e9088e484b3e6e16ec8cd2395225149532c762eb21897b1e6cf732774344f62801d63c0eedf300004c11f2864c027b4b68eccdb8ebaf974bbe6d6f41fb169d685ab34bb50ceb46e11d95b3b25ee2dc7907b6ee4, 0x76c91a17db770576a3ab2c2bd4f19eeb8e78592bc3f30311d800475a0052f3233d8ea0028076ff4f45a92ac98ea001c51145cf0bc00026be77c9ade83f63d2da5b4eb51a36d0e1108f94326013da5b47666dcd95b3b716e3, 0x47274ddfc875a5dbfd3e64438fda6216413c0031702608fb9371650c9804f696d1d99b2891be6923db5495f2be695fa5b5bd07ec5a75a16acd2ed433ad1bb73676e3c83a0b74844724259d1fac756e90698c715c3ccefbbf, 0xdb9b2b25ee2edbb92f9df2088d6cda92a368ec987bb14ae98d10be6000e75cd881102000135f3be4d6f41fb1e96d2da75a824611f2864c027b4b68ecad99b3b25ee2edbb93410447242584f3e64aea4a48c763da4ab86bb5, 0x77f21d697a7cc8cf6621647cc00317026be5d2ef9b5bd07ec5a75a16acd2ed468d24611f2864c027b4b68ee2dc79074104468a27b04b65bf8205f33a38eceac790f8382278000811e63e4e0c7600011f2864c027b4b68ecc, 0x1037d99d650c9804f696d1d99b73656cec97b8b71e41edbb93749d318eeb1d5945f58ec9d730f76296548a6477e8840b34677781d4cabc65f5e23e000ca193009ed2da3b2b666cec97b8bb6ee43da4a8da70d764ed51c9d3, 0xda5b47666dcd95b3b716e3edbb923e3b5de0eb0570f98ecd18c0a4d2f65e1d8c91158592278d3d72efe53a468f800317026246259c95f2e977cc2235bd07ec741047696d3ad45a16acd504f608d1ba6b4ee9fbf8da1f33a3, 0xb5168746e9a6acd534e89ed3f822fe368102f99d1c7cf4ca48638ae8ecec5dab463025ed2689e0018b81312312ce4af974bbe6111ade83f63a0823b4b69d6a2d0b566a827b0468dd35a774fdfc6d0f99d188167594326013, 0x27b4b68eccdb9b3b7176dd07ec7417a652431c57476762ed5a31812f6936538006b7a0fd8b567116879934cccf84b31eb58f80031702624611f2864c027b4b68eccdb9b3b7176dbe77c9ade83f63a082274b724259a5b4e, 0x7582b8798f98ecd19af9816d8934bd9367622b2554bc6a85e227f53ea9221f382c26c0001582cb7a0b00035bd07ec6d0f3269984afeeb5cd398e5e0006b7a0fd8e8d675a6ad2e9d6ace2350da1beda89a64aa0002072864c, 0xf58ec9d730f76296548a6477e8840b2d268caa9b63bb9552f14e5cb6a981f0232f579540fbcf39ba7689b0006d16ddb06b4834205b289e04c11f2864c027b4b68eccdb9b3b716e3edb7cef935bd07ec741044e96259daef0, 0x6b7a0fd8e82089d2dc90966d02049b3a33da4a8fa3e676a5e0e98921624d8003567116bcbc000102d944f02608f94326013da5b47666dcd95b3b25ee2dc7907b6ee4be77c9ade83f63a0b74844e9729c9b1d318eeb1d5945, 0xef02ee92e3d2bd310bc00065f94326013da5b47656ccc97b8b721ed255c35d93b557874d69c87f4fc47321179884c4006c9c75b2f696d1dbc45e6e931ddeea48b800c5c2781312308f94326013da5b47656ccc97b8af9df2, 0xd6b98f34a6168b0d1b85da6f04c5d1978de0eb0798eb3026f16783a1767df88a647aa16f8a1c12620019c59c4c80031d9ac3efde05dd25c7a764f09a32bd21e4d76f3020032864c027b4b68eccdc5b8c63ad37586b0a29f7, 0x77e8e419800736e69cee39132f19e23380a0eb4b03951be149e0835778c9d848c77588e9dfad25e3628b0000b577fda39780018bb2864c027b4b68eccc97b8b71b5bd07ec7416e908976ed0f32b5f81a5e34c6fecbf095bd, 0x3020038bed1d99b2f676de069ab770a91c99e1f2aba10680038bedec95b47666cbd9db2b710c7edbb8f7064b7585151d3b206994c1a00038e0cc1a0007341a1ceb38736e7314eac066f08293c1068140e1e17c2c814e33bb, 0x859d6cc08000d1534d680020e6b70bbbb2ee604005a5959d2b2864c027b4b68ecad99b3b25ee2dc7ba4f692ae1aed51cab43a631d6996090eeb222610e22a701a2bd9ce0d000717dbc0d372181dc2e87260340018ace2611, 0xca193009ed2da3b2b25ee2dc7904c0c444a78f4ec9e134721fb7fa7cc9268c08001a38af0b9c32eeeed29800c2e4b1031c30016971de50c9804f696d1d95b3b25ee2dc7907b69bc074b4c68ef07582b8c09ade7874929d8f, 0xc2e70ce30333569d4d6833001ae31de4cc978f4ec9e13b668c58f940dc76c0039d0dc1b800327120c9c0039d73424048000dc1e5bcc2aa64e003c8f71554c240032fca1b8b71ee0e94ad15e2aa5a600034587554002d2e3b, 0xa4b21fd398100034680200f6985c24000bb7696fd9786db06ba560fc7624b2864c027b3b716e33028e55a2d3e16aa984b27c0fae2292b73b634419c4459e0eb6397f0b6baf7bf7fc7c121e403300193009ed2da3b2b6762b, 0x124ce9b29316a983da6178bb76a1b6dbdc1b76ba5650c9804f696d1d99b73656cedc5b8f20f6dd05ba5d1833658605c56101a25dd033a2777eb11cf0b2c0c3f783b17582b819800ca193009ed2da3b2b25ee20906f0ec9e1, 0x674d949b1316a983da65a82f1d29b6dbdc1b76a560341a2e8c19e04b61995a2e63c0bad5c5617386120bba002bce89ddc8767beb08e3ae76397cd58330018b84b39204d7cba5df308811c4f47cb4b2b1addfb26da0fd8923, 0x184603f4a23800013392bd60d1c438b13da73d9834001d834de3ab5e278005fb124da2e98340018b9c9026bb625af95f3e96d6c22683f63a0b74847dc5943b6ee3c9990725813d9db4b68eccd95b709189e8f9696fd892, 0x4eb815cbb097f3ae453bd37a1bbc1d0bd92e4d80039b0e81d00039a0e21c4006d2da3b2b6633d2325ea43dda4004d8006b0d59899cb39423c4830b91e00194326013da5b47656ccc97b888e612c2edf8e19d31a2ed495131, 0x6e7695a46116db6fca8da1dd247049096dc9b8b2876ddc793320813d9db4b68eccd95b70bbba2262eed1cab4e17e1cb065576ced77812a758345d18ae1d647bd63b13404d8388440e9a72f65d4d36de9a2e5fbb4efdaaa4b, 0xc2585e03b73c22df88e36db7fba4a8dbd26ca9b56ee1d1ea63266e0d20251d3b5b08860773f22d98233688adda498b69988497c2c4228b26c000226d81e4439f41810018b819eb2bf6d973bfd1f9d84b0bb7e72409aedc07, 0xd39849a61bc000e21c93567176ddc19bcd6bf3b31fd1ccb9ded0365d1ba6b4e69d6b7a7f41dd6d04d14de000bb784b0bc07238dcef3b5bd217b1bd5b954da37479bc0018b819eb272409aed896b4b7ef1db486cb9dfe8fce, 0xc2384b0bc072384c5bf1776e6eeed0ba2472d59c5a7be17e1cb05b7caaed778383254eb2f38d17462b88635b2f447bd65ecbccec5bd09421c680cd9c667a40038bd0378003583ef38c001c41bcb43ccad7e67d1b98f4d6b5, 0x22c6f3416836b7a73b05afb62d549b00022c4d9c4033d646f35afcecc7f4732e67cef68399365d1ad5b4d69cd3ad6f4fdd668a6f00062edd209819eb226c458de650c9804f696d1d99b73656cedc5b8f20f6ddc8e4aed896, 0xde02f42286e758f7475acf0006975cc98081dc567800ca193009ed2da3b336e6e2edbb91d73b6524bc5df9db00045ad09bcd38279c45fb6cb9dfe8fcec2585dbf1bc00045ad0fb3698e23095fbf9cd97e8e773780009b388, 0xa3ea980003426c45bb05cb3478f4dc4a53b5a6c19eb2378e48135db711696fd8926cb9dfe8fcec2384b0bc07238df9b6b73b7fba5536e2ca1b8e2264cc8392c099e1d9db4b68eca3bee89dda39568b4f859603b6c9e0e2cf, 0x22c0cdc9026bb7a72f6760d3772cdc1a359f68332e63d6b84b0bc07238df9bd36d6e76feed6e954db9371650edbb8e2264cc8204f676d2da3b33656dc3c077ddda39e16580edbb5cbebb8bd1ab77ea49d89a09353479e2d9, 0x67ac81339212c0d09b116378a99ade83d04b3f5afcecc7f473bb65bf6d5aeb4a3711683328340018b88b35bd07a0b74844c7b8496691c698750dc1a313721cf06cadb1b478f6d2db9b4f9108ce56989492cf0000d09b63d, 0x6ed847e77d1ceed07748267242592324be17e04de61edc7b8320ee17779414cc04232cf7beef7e73cdcae7bbaa4a9800075724258d017967a6f00062e0eae484b6d1e3db4b8bedcda7c9f26f0bdc86cb56a8b4ac2109b000, 0x17dad006c75a001cd06c0d800360ebcdeb26dca000c5ddab696d1d998f43a89b90e7548cba1748cf72677ddefce7ba737c97eecf6ee6747904793bb5cea64af55261e00346f6ada5b47651df3c1b336e6ce0ea0cf59034, 0xc7a1d759611f9df473bf60d3ba7da0b0f0bf21fb7f44cc82c5f9bad0be0031763d0eb68346eb2c23f3be8e773aa69c8c9e237ae85d233d7299336cef7e6f92d269ed75a168403bc78217c2f800671429e080078efc051bbc]
private def sub_c_0_4 : List Nat := [0xbf43a148eaddc594371a39c82eec2f800067ac81a376c23f3be8e776cb824406d2da3b336e5d60eb681a082672425b859bcc3ddb771ee0dc3b9328787809954d38e84423a0002924c6885108006a8d3b0585f0be002d076a, 0x691ba738717da3b3365ece1d091948ead52b940d82399fdc3474000067ac81a376c23f3be8e77b41d834ee9f6cba359f4a3bacd075ae63ccfccb74b9204d76c4b76ad9db4b68eca3c077d5305fbd774dbcb8bc12e2aed385, 0xfa39ded0341691ad731e67e65ba5b2b9204d76ef5b8bc12e2aed169704e16fd3741d085ebb4ffd5bc68dbece1d00001a39204d76c19eb26ed847e77d1cef681a0b65d6b98f33f32bd6e2f04b8abb4e16fd3747045a5bcdd3, 0xdc793325a1f3a66dddaef0254eb1d18f385f6ddc13ad48cef171c9120866ba1ae3001b444a9117d0ef000722db88877176ddc9b4b6770b77e6f069bb1f58eb4006ced5bb8548ee0e17b8cde61e44200019eb2068ddb08fce, 0x8a0464f11bd67a3473277ddefce79b95c1eb37fddd55528a500007504ce484b2e3da7b2f93f0bc9a6cb726ad516958422e30018b83a833d640d1bb611f9df473bda06839c1c9026bb625b676d236db47916dc443b9371650, 0xbe0cf590346ed847e77d1ceed96d068d67d28eeb075ec1a774fb41d6b98f33f32dd2099c90961d0d523e34ec1782571f17da3b336e6cb443b9371650c6ea5082635e87244cd05f0019438bed1d99b2c3aeb2f9df473bc04, 0xd3e203435dac265a5c1385aed7e9ba0e88084659ea4ddee3a000348d1bb8f20ecbd9dba785bb25228e52312a52aeecd81df9fc3a000033d640d1bb611f9df473bb6504d68346ca3682cfaeb136d9417f41e13ba7a182f800, 0xd41a9346ee2dc79072864cedbb4b676cadd2a52022a63be755d13bb61ee8cddfac356ec4820000bee2019eb2068ddb08fcefa39ddb2e0904c4db666cbdb8887286e2dc9b283ae7072576c4b5eb144de7b0341b43a76e9b8a, 0x8a0410f01b643e74cdbba376dbc1d8bad75895d230f385f1d59615ca78cf75c73c2c95e1f98182080031709672409874075067ac81a376c23f3be8e7726db3365edc442d3ad43418a06f02fb886cb826d0b8fd4b823b069d, 0xe16e7dd96355228e4a292a922e8dd63b13343c8bdb2c85ecf7325003c077ddd8e80018b819eb2068ddb08fcefa39dc7434eb50d05a468db4217dc4365c120989b6ccd97b7110e50c9992f716e3edbb3b65075dd2e484b1bc, 0x77677c5df1137d21c82000067ac81a376c23f3be8e7704ce48744a31456a2f5b4e1d00031702626db3365edc443b8b71e41ca193372637d9db283a85f711ba419eb2068ddb08fcefa39ddb2b9212d8247434eb436a346904, 0xc9804f696d1d9992f716e3b5172f749e043e74d03bb5de04a9d60bb74640cfbc61359b1cb2000c5d94326013da5b47666cec97b8b71e41dc98ded45cbdd3c2dd9635472514953a375840c821e040e2ee309f7d8e6b082000, 0xd986d36c6d1da5c5f699b6e17cad45a4a10866904104000ce29d99a001b95c9096db9b2dd7e1e2526819e9192964e0b2000bb65a6e5ee9d65847e77d1cef94326013208592021be2327505db3d429990ae4fd20800317650, 0x94628ad45b7bd6d31b88444c379da2b5fc11801aa60665e413656d8da3c7b69717db9b4f93f22e17cad491b249466b9e20810817c0062e72409aed969068ddad40a2b6edc77483312c41356ee1c99b81d0ee6dc6850b2722, 0x52291b27ead52a8e4d870d97d3f8ea1040018b988b48ebbb6368f1eda5b7369f1aed5c8b95cff524968d81051d00001a02672417dadb3ebd7a345105f0018b82fb88dd20cf590346ed847e77d1ceed941339212c3a2eb346, 0x160014a96a36a6ec006d6f0b3795baac8ab39cfc1ac001ac9bb611ce18f4ea1b83472944dd042b8590d5a95a245a9472765ca21e4b98335600359670c5897670a27ca2a4e8a2333546ac0063962e590006ce691d7785b9e, 0x1a2c81ac0014494a96a58ea3a8ad54a7a69d529649c06ac006ce72576db9b74bd6de6d0b822d3ac9bb611f9df473bb65ce0258d5cff9fc87106cfd2b8590d61bbc5897533a889bc5f549a96d8602ec0171dc0cf536075, 0x160002fe82db40cf590346ed847e77d1cef9c1c9026bb77ac51379ebad23b0341b43a76e9b8bd3e202dab6c715a1adce132d2e09c2b11bf4dd0746ccd95b2c8200b24c724f89b0d746ac058003566228aac74686b3711ab, 0xd8e272888460006a97297f3560031cb0c2080037176dca1b93666cbd9d768b4ecad01ec709fb222c17ce49aa5f7644decbe369c35dfa390be0037176dc757308b680b2a2d965ae7a25cd92418864017c0005fd0402dade83, 0xedbb3365ed2d9da01a3609f6384fd95f7bb4e08b4e3a71f6d0385d60ebacbe77d1ceed714c08fb99ba73805f2083d4d58462ffe8a8958913491511a493ee29e818460019432664bc75733406e99ea118e38bc9f1def5b9f7, 0xd1b681c439204c45af5b794c3a0374fb1067acb08fcefa39ddb2e70bb625b09fb2bef74da335cc13759c7b8a0ea4dada5dad985a76e6cbda488771650959b8f2664b08c6c05462c9bca69d60eb8d27b10f8d008c003716e3, 0xc3b76b09cb2068e4fd95c9bef74dc509268f759a9e053e623cdd9c70001a2859bb00045a0d001c258474cdb63f8dbe7b6146fa418acdf7b61a634b2099f6d3f0e84669417ee9892138001a9b83bb817c0062e068dd805e3a, 0xac37d7441f8b912c8b82e6183d50542346a47e00072de85c9103f91ef28851a78558f2651a000e433391a000c5d1ed10800c5d0f103800dfada6e99f8001c58cf99f0007f34e116f6384b08f1be4dc0dbf12c69e805beb4a, 0x3908677e9a31fef56845f209c6f4599f8001cb8598b3001d002704e001c9524248000265efa4800106b9217067eb9ae98a820a1951a3f2a8490d22800788c591a000e5bd0bb3ddc33f72474916f63a66db41ae4800eed613, 0x3473d140bc811c1ce160c2001722d238748a00396f42ece4220d001184272db803e59a66db116bc271f0bdf1c22d2eee19fc253d9bbdc90e0df444e893f9a70748e7e49b6395f2f91dca38df26e467e188a5a48b722bd248, 0xea9d7a2316321000396f42ecfc936c72be5f23b919fcd33cb0019088356d800e11c2430bd89161d2272dbde1d3871e7b6176eedf6f8b4bb937703819f3f0d0fd95f9c26d5d88a5ab60914b833f5cd7cbaa0a820a195f9785, 0x106800e11d336dcfc09c442002e25c76ea7e00036f6ef6dce380083400473e12c23a66db72de85d9f94726e59721bab9243385203a45b92dbc44b23b6f6f6ee5ed22c1c0cfcfbaf49237ef853463fef94578a5df5108f0, 0xa699630e659727c0ae40c9001a64018c2dd2325c86b4c464869a658c39965c99b9b90308000c2dd23278df263f9a679641a0038470910838f3db0a703402df70ee9c9ac885b35f77136c2d9b8e418cbd4a0c90001a287294, 0xc4e4a76572fe7f721bab9239185203a45b92dbc4498db616f5919160e0776f6de1821854841e33fdb0d515089bec2986c529bb5d0c91c54620039823138a003a0108210003711c5dc3b9b70108001a652fb90d68beb11921, 0x19306800e124636dd10b6fc283240041a00384b08f45e8f90ba37493f9a65189c79ed85381b7d5df8774e4d66cd7ddc4db0b66e3997af754c8c40072e54ca9800068b3ca980041a00384b08e99b6dcb3a2f47c85d1ba49cf, 0x76ddb790e1282727b614b43c0dc0953b61b0fc2a624d4bdd7da74e6bcdbb7cd57e4426e4db4710044000662b92af9af36edf355e8afb000de9372745c619d7b800738f1433867001ac21bae3001d1461747c85d1ba4803, 0x16d17db8b61e00313f477e52a0849a05f6c30005a5b76e0d7d80000384b9af36ede9ba6abf2213726da38b5ee0020d001c258474cdb6193ba461705e5fd1bc16cfe91cff65220e59d17a3e42e9273dddf31e5bba056011, 0x3b54097b80002306800e12c23a66db0c9dd3cbc616cfe91cff65220e59d17a3e42e8dd24e7bbbe5bba3c10ac6de4384a09c9ed852d0f036fae04a9ec3f0a989352f7619da18790984cc58331530010982716ca26fc6c7b16, 0x194326013da5b47656e2dc7904df1ee9d07b00062ed658473807a8d242c55c617ab1443d000c5dacb08e70e2a3ee30f580f420c3107a0007b10f8d01a000009e4b7257ac4b744cc88719ed02232c300063ab98458ef1d4, 0x8200005e3a068ddb46da0710e4813116bd6de6fb833d65847e77d1ceed97405d368d825c7db40e176dae29811f94326013da5b4725ee2dc69842334f623a3f48e9312d2b06807a1d6eb37829a57a74cf6487e88872810d0, 0x1d6eb02080004c0cc0591608cc472864cd640d1bb611f9df473bdd311ec306863ad1b681c4392bd6de6fbb65d00d1b04b8fb681c009ed2da3b2b666e2d1fa4749dcc12c46cdeb3db23bdfba6bd7aa38075bcb88a104d03af, 0x9d5c4885c0e082001cd01c0380001303301645823311ca1933590346ed847e77d1cef74c47b0cc75a36d03887257adbcdf76cba01a360971f6d0385db6b8a6009ed2da392f716e34c2d3f47e91d2625820c8743e74c3d6f0, 0xf58f032cfd2c89b3baa9654b3a868000e2442e0707a0019432664b08cc441a3760178eb46da0710e4813116bd6de530dccd000cf59611f9df473bb65ce17dee9b4611f825c7db40e0bdc208750381cc3926ca39dd54b2a5, 0x9d9eef85a93aaa5708d800c5d94326013da5b47656ccc97b8b71a1f3a6ed77812a758e8c759147aaaf40063ab99a031e9e03a86e0d1c87136a680064c0ea070398721a18f4dc1a33b5294c9c191a0003597cefa39df3851c, 0x820004b39204c0cc05e50c9804f696d1d940d1bb611d65f3be8e776cba0374e3ab9898746da008cc4747e91d2610440116bd6d9adc388687825abdb40e03414d6ccd9db8b71e4157b21c8d9ee37acf5ddf7ddefce79ba39, 0x8cc4419eb2068ddb08fcefa39dc05e3ad1ba3f48e93b40e21c902622d7ad30dccd01ba5b2e70bb625b2864cc9604f696d1d99b2820b436cc20304db86aed7ada0701a0a688df6fcc82ad0e33d23259a5f3f30ca3644d3d4, 0x13d08db3d7edb4f65f0be44f012d166001993ba3d523600188e3ab9845b4009a31090c6863e2c6fd02d080ba7509a3249c136d1ab8d0000341eaf53e6ddd228bf6ef25c61c8d0001dbf323f6795de4b8f538a30e468000, 0xf9df473b80bc75a3747e91d27681c436504c2586816653446de53f3e6c340006e5c757334039212db1c7489bd99b7365bafc3cedb211a039ecf64391953400372e3ab99a01c9096d8658cb30e9d99b7365bafc3ccf4d0166, 0x2cc00005e3a068ddb46da071011819eb2c23f3be8e776ca09a596096af6d038041dc3b83736add00e484b0d03bbb2b6c6d1dcfb4b916d3e17cad48a8b4b421068000c5c10770ee0dc7931d3ba1c7fab423033d640d1bb611, 0xdcb2cb04b57b681c0680750e61c8c9a9ad8e3a47209ad99b9dd7e42076af4310bc14618e8800b0001681fabd57a0003459457a0028e3d5ea7145eea9a0001c31d5ccc7a778ea1b834676a529938145982d19300103a0c9da, 0x90b225528d00018bb666cbd9d9431fead3d2a478587a000e703686d00138e8e07a824118005aab7edc020800c5c0cf590346ed847e77d1ceed9413096017a031d6e9d1b73130da071011988b4f083b87266e0c7ee9f736e3, 0x326001bb6111f714451db76e379f1d096d99b28e31650f5930686e1d81b88bef6ddc6a4bd323a86240c68000c5db2f69376c223ec51db76e39300e64bdc3b8bb6ee31a031c81bb5de10c4952927465f50d297a0075c68000, 0x7d67a40062e6ed844766b2ce03ee28db7722253e77d1ceed944b0d0db1b478f6d2db9b4c09f1ae45c2f95e4dc99b81496e4dcce9f56903516e98c9a20426594f4f29e89c460c8d0001ac20f9e9000f15e333869292984540, 0x2e30145a000d659c3ac744e220745a754e2a3ee3901d001993b7eb2ce0f45f389d85899c5a0b4000d16db894d64ddb08e7012c1cc2306d1a07a509a9a7b9d1388fb4832340007123e242e0ca9a001d538abeb426003a9f14, 0x1a1d600e8b4426af436846c79ded847123e3cd3638e48e410005800c23ad731f9623b99f05f32cd79b7363080014f94d714e2a391f3bdc1e1c4a1cc60c7aaf4003ce7b3bd54d000d659c2288fb1d8f9d09800d659c0c1f37, 0xbb584dc9fb2b937dc135d371423c49347c0ad4eeb046001aa813026000ce2c2026000e484b026067ac81a376c23f3b387d1cb19ddb280bd397b3b069bb418e851648b976a2dbdd8bd6dc758b4ebcc106ea894723ba6f3b4d, 0xe5aa5b61f8508d85203d33112ddcc6dc9212f1c04ec71c87155eb0889922f7beb81a1263bc0d0001ae4d2c986100020d001c23a66db791e723417600257a0036ecc51a0000fe69c22dec709611e94df5a5017c2f2c95ab4f, 0x34ac33d16c89a442084000d32102268d4b60c300041a899c54722718f2add5e800834f1f638e4136af58444c917dfe292b70493a8e2800d336d805c1a00384b08f2fd9fd239feca441cb3a2f47c85d1ba49cf777c1713ee8, 0xb921c397ecf4983439feca3bb06800e12c23ba7a4220e59d17a3e42e8dd24e7bbbe0b89f7472d08c4b30a407a66224c69c5c7c423627911bd377b8db023a35197046001d1e0d001c2389e0398dc2585044ee8e5b4cf4cabd, 0xe8bd1f2174939eeef98fa1dd011bccebfeeaa94e2908e94df577b75695372a7e179657c8f19fdf44d3d63cf0a5089c23000003847a2e42d33cb7966c4f2339e6e9c4ee29ded80b223a351e99c5001d00590b2001a66db00b, 0x78aca4e2800835ba34cf2d27a437aa30c4e22c89f000d73adc9e93d000436260a71c84f400730db6420840002724f49f6172100034cdb60177243872fd9e930681fcd39cff651dd22d06800e12c23ba782f46f05d211072c, 0x1a16d8059fcd39cff651dd83400709611dd3cbf67f48441cb3a2f47c85d1ba49cf777e0b82e27dd1cb6e4a4c0e0119182af04aad48429f7e13db0be3e204df49f6c4f2237a6edf9ee32cad831038a78c23000d55600f1800, 0x158a47d887096450709b111a078c16aaf46cade6dd1220bb0c596c813e69e3c9f9f0627c0062ee178c9d0ba9caaa90e80d0000324611fcd3200e0d001c2384808953b7a45af0e9c08c71dc9cf6bb4d3c08800d336f48b5e1, 0x776327748114bee435a2fac464869a658c2384b0e5bbbb918b2cb6d72686d2670225985203d33bd9a25b788931ad2da75f013e5a91b2692fc42404811001cbf67a4cdd3d239feca441cb3a2f47c85d1ba49cf777cb774782, 0x2a654c00068b1a54c00001c24abd5b8c92d5b5cd1c798d7d4c9f00063ccaeba0c9001cbd2fb90c4600708e12a68db6dde14498dbcbf16a46c27c00746e5fcb79ff45e5800f4c8c2d9fb2b74747c4fd27c1748441908e78ac, 0x537cb77478215989c94e33d938e80189f83400708e1264b3db0bb6f6ee409bedf1b7ac8ef6b48f197719f289bb57d6b0a1b70c4f8bf32b2a7de0fbaf3f8ea7eb04fc22f2ef9a9a393427c006db22e45c0072eda8a7c0072e, 0xe8de0b67f48e7fb291072ce8bd1f2174939eeef98e3a1924f91838aa70172c66b9411a7f0232e5481cd5e800d610b552000d544f89f0006715dc9f00078a35c6b800e0a04797ecfe91cff65220e59d17a3e42e8dd24e7bbb, 0xe6002ed32bdd035d8f065e5a40844f05e5fd1bc16cfe91cff65220e59d17a3e42e9273dddf311598e95eeb88a4a869c19a62c93dc5753548172c632ed3f8103987300121a3e8e062c002ed32b63c19796ee820422782f2f, 0xea9d4f88f128d0af40009fc2204592e176fb692f8cf66efc1797ecfe91cff65220e59d17a3e42e8dd24e7bbb537e0b98fa1dd1b271d0032fc97c328d7b7ac8fb05dcbdaa25a633ebc37d74e873dae68d204565487241dd2c, 0x9bb8f4dc550932bcc4f80002200c9d801c22c967b0736de1cc0009fc2204592e176fb69396ee89ec40b82f2fd9fd239feca441cb3a2f47c85d1ba49cf776a6fc10acd938e839aaf46cadc6496adae68e3cf5657b37439800, 0x72067d91ded67d76afa91313fb0c0c8092e663a548a8f7d11a1f8e013e0038f98e31c0038f9732e60000193b00384408e1264b85dbecf66dee41919c7b6e72ef6b3eac21cf96f42ece67c73f84d928ad8f32ba71adf5c1d2, 0x1cfc2f95f1d13f872ddddc2261bd91a5f423964b522b46c2a0e97bed86067b9c217e65b008800734e744ca916901bd23c230de0000193b00384b0881164b3d9b7db70e7cb7a1767db1c7473f2f91de130bb7d39671c44e3a, 0xf3fc450d9fd62e27c006b083ac5c003c6788c70c7000e608dc4f80000239f09089c75b0c0c8092e663a548a8f7d11a1f8e00e600397f2de5800c9d801c258472c011c75b2592cf6c2edbc44b7db6e72c39f24db1c9bc248e, 0x1138ea9c19af2ae282e69fd2ba598e79f7f2e5fc89999bb2a71e999001c7ccc9990018134c31c00000708cf6c24ddef6b4cbb82271d72fe7fcb04f8a8360974e976ca7066990b0a714172fce9f6cf508c75d36a47af02508, 0x276007096110227e94c3259ed6ddbbe171dec8ef6e3ab7bd7da65e1d23d834eb7dbb8cfab0df5bb586364f2fe5bb639371bf09d0a470e7227c77b399f0e68ad9589f333adf5c4ddc7a6e2a84995e627c000e7b6f84b08cf6, 0x75e27c0072ddd1d1bc10ace8fcb3139293344fb6b9a3f231495b8ba9f8708b6c3975e00364eb9e79adf5c2089ba45d409da872ef472329000cbfa1f560b8cbb4fe0423a8ac006119ed849c505cb19a7d8e695d2c66400003, 0xbc578d9f011000044fd0032760070929864b85c77e116fb3d844ec9c75d1b97f2de7fd17965b7b7ac8dbbf60ebf772f6b4c67d786ed5f5ac3a7748b8613fb3f656e8e8f89f82f49e90a2510102c84634e7bbb53666515b29, 0xd95d1f13f05e93e0ba4220c8473dddaecad48c0844972100039af7d934463bc612c23dd629724db039f9f71d5d95aa4b93c652003a02ed5da002e05a4022bd04f8000064ec00e12c22044fd29864b3db0b8ef13f6faee34b, 0x77a002d25c06e6ebc003c5608c10003c460cc1800746f05cbf82f2c1b9d24e7ecfe91cff65220777cc7d0d1d5daca6b023658349194800e6bdf48449ab88bb594800c25847a372fe7fd1796775efb14b9ac9aef046194ecf, 0x6097f5e83700836e5bc65ecb996b2be236e2d7700bd0000c11bf5b76f16e5e83796cb805e8000dd3a03aeb926eb682d55a870ededbf5b94c2dc1e83d9001b26e563ad04c11d7b06bf4dcddeb506817b9e8000bc975341b5b, 0x7150100068000a01400680a7efbed1e1771fad799663cd1999f78007bf685c0e1a726deb2f3eb7de0032e65a7cd95b2bbeb001acdc8b81c4783dc03e6000031bf378c2d97b3865ccaf969ef800019ba74075db556a1bf261, 0x83afc4d189a790f53aa41f001d7774dcdc7c52975c1d000f1181302000f41bebd9dd3a018375db7f6e5b6ddb6957c3593efc0ec117a805ab6d0202350bcf74aeb35d00a00006680b4785f5ae70cc795f3365acd1973995d8, 0x7342144280001907faeee9b9b08ca541de71da206c1d00013611c2f34708c0000cd00135ff423d97b5975bd3effbdbaf42f000ffa11ecb846003693f17ffae4653c88460004cbff7fe003583fe7fc003aeee9b9badf62712, 0xdd3a0002b70b42c19c8f5d7056c5e837d7b2dcf0d37a727979f5a9860981fcfe010ab858b2ddb6957c181621b9a169b2c6212b07e0e8858fd0660dfaf2167898ad042ca001e331562a0020e41b40d0660d800d6106e0d800, 0xcc79a333005000015e837d7b3ba740682ebadcdb85dbb42d29a8382d076c4b2d6f2ace21b2dfb2ca000063d07b2015b9ddb6957c35975ddd3a01b85a17056c5c8e21c34df5c9b7acbd859f5e71cf9f40b2e79cf65940000c, 0x838fac0064cdc3b8b71e41dc98dcb2ed2dbd92b25ed1d95b390fa12c6b9532aa39776880f74be50600369ecb0278b785f22d99937266e0dc8e85d3ead15af01419054b4594003d06fbba74075d00a596d1e17705ad7995af, 0x550e00b2ed2dbdb476523dc9992f70a8398ee9067bebf2c09d55023562ab14e8621fc3f0774861fc003716d2da3b2b666de6ab742f83eb8372f90692a3e9071da9d37d6002f81c93e3656360b6836000d39bd37c464f7b94, 0xa00340682d0774ae82f56cf81cab53f710da2fdab1000031e83d9ebbba740005b7adb6edb4abe1ac981620b6edf7a5306b476bb0bb40d6b98f32c04ccd6e73473271f81d822f50b768b0152fba4d56e83666d16e2315ed, 0xba0d9cab3d07d77edc7404001d7774e80b7b6deadd3fb5f6c582604714d62b1956716fac0037d6f36a1e80006a4d2ad02b1000d61a85a31fc001ecee9d00c1baebd06fa016dbdbd6db76da50fe6a0ac6b1955ab74fd82607, 0x70b68e0d800d016bed05b1704db6dfc1b000015ecee9d01d76dec04bb6db5bfda0808003aeee9d016f6db8051fcac60241b71d58dbeb517a16aad45ee6f101000005ebb681f5b7d83600374e80d040147f683b6fd74abdd2, 0xdd308f69717da7b2c0994ac5b931ff3a1d8887d4a14a000033aeee9b9bb44653e0ea5d50783e210b45f8971037d1b611800d60f81f0000d00e39acdafb62e09c1de783e0034037d6a36aad43706e379e0e800836dfedfb73, 0xd043fb41c1ab7ee46b7e1a5305902d055294e0ad0f326e01073437dccd85f31eb529400006302dd3a03aeda3b6bbf9b8340b436a1bedfb6cb18af70956f585b07f9f29441f15faf3c54238d6d2da2329f06b934b464a5000, 0x702f640000ccb395f59b91c46e41c9e80be17a759670c2f859bdb4f6f176ed0b81707820abb5d29400374e80d05d75ec80580906eed8fe563a0e0ec1fb376fca55afb62e080280000acbdc775d7b3ba60241bbb6ac6f8680, 0xdd3a018375db556a1bf261c00c10a5000019ba740306eba016db5c4b8d965c9e57666c10a5620720db711daa6e60140000cb6d9672beb3b8da02e268272388c6d7502957ee02360294001ecab1ba974f41b5b80800303e06, 0xb899732d404000033aeee9d016f583005bf50132be59b6f06dc3b8ebb6d4a310a2bf7696b1b682ae5e2e835869b68c51000b6e01774e80d04c1baed5bb419958266377bad6311cb836003405bdc4188dbfb85b6301000005, 0xd1aa62e0e59dd318983680ab776dc3dfa6eb6aad437083e0000636eb7388dc6e57bb79663137683a000066e9d01d758255b294c1802dfa6fedb851404bfed7b59db8caed9b2ce5ecb59720d800019a01b85b9c46de32be5e, 0x628001addd2d06c174141f001802e8b4f7d60000675ddd3a02deb0600b7e97a620caf96451682ab76818236e77afadde800dd3a03aeb04ab6c1802dfa2a8dfca536e83628ad1c1d722e0a0fda16ecde6e241b00003311657, 0xc46e02d2dfb6bad80bc036d659c3392e2cebf433be79cf60d8006b3720dfdb6e23b77692fd3726c4d1f01423000e7043086000216db6597cd95b2bbe6001859f3670c41ac9c837f6db7c2eede0c1cd51ad5f37cc001e2b14, 0x3e3c4909419528cc81b0000187c789212832e8726086576a84e72120001a2c11ce00017811ce510c000065dbcec69cde9be2327bdca41906d080d89cea2c0d80064810af9adb67fb8822443659cfa26312657d6708f10391, 0x8406c40d800bb6d4af832f71d6de70cbe53aa850daaa9cb0832620c7428480000c0b78afd79e282d3865f01b5420791055874469467bcf036001ce01e03c000066b5cc799b34732c400dbd790b3c54101b000b7a24f10036, 0x19fb8c1b6411e0429d192a3e8ed6361d337c7956c3bb10caf00d800d60fb41b0000196f4b2ed2da3b2b666de0b701efd620caf965c3ddb6a57c197b8e1260d8333212bd034a077fed060c922f681206d091a737a464f7c9d, 0x60c015dedfadd3d757a680b7b8832be5970f76da938eac76defd9576b168df585b5eac1203eb5cc7695a05f0604cbc5141f69f74130da26ccda33361acd0c5399165f3fb4b6f6d1d99b280ddb947b31f26283c97b85d26e2, 0x7befbeffe0f6bcdeadc165000dfdc7680d04e0adcb8d71576ee23526b1a0ecd886000031deb0600b7eb74f5d5e9a02dee20caf965c3ddb6a4e3adbdfbb4b58da01576b168df581b10c5e2e834d036001b3368bda2180000c, 0x17eeb1b682af746e835b2ae0000614a60c016fd6e9d01d758255b2a906e0381bd6b98f33668e6421ad1965b73719c8b70d676e2ffe576cd96b2f65c2ca00340165b88ccdc9965001a02addfa2a8dfdc7387bb6d4af86b2, 0x144db8430002ca52983005bf5ba74075d80e06f5ae63ccb99b347322af68dc1086b7e06c005fa71d696fde00d01a09bf5ff6c055dc8b5fd0d84da7de6ba8d00ab800018e3adfe236ff95f2ce5a70f972eddd86a5188ab957, 0x8c575002800018db9bf957cb395f59e2372255c0000cd00289c8b8270b886d0dafcaedc4abdb6cb2288003876ed76e31157000033405bfb73075b737fc476bf2bb8acb397b2d65c1440000d94a60c016fd6e9d01d76deaf4, 0xc2589fa398db6fcb06e746e9273f97ecfe91cff6522077671176ec8c62abd504a2aca5fb62791eb3dd402c55aae6940d800dd3d7583680d04016fd14a2cb8000d88614568ed8b7e71d7fcabdbfb6cd7dbb686c1384db034f, 0x10c000d29f721b130538e4294003986db10c21800771d97b4b6f6dcc99b81d0ee3c3c4a4cc50d10c002d1e27e8e63496f2fd9e932db8701cc4271db29371b57d12c7036648cbc2514f28bc88deeb20167201b001e88dc12d, 0x25b84adb909c77cb0e7f2fd9fd239feca440eef6afa258f3d0431c45dbb21952af541594bf77d0ab2759989d0cce804300068e398385bd4bf8ec08f2fd9e93084f2ddd1d1bc10ace8e648cbc9e4c05a82a805ab621a6914a, 0x8c4d2da706bbc97c808afa5e897efd01b6b98f71f16310d47576b2a2af71b2cde92cb96382623036002e85d26ce59400746e93d1c6e066e045715c157000398385bd6dd771a7462bc897fa37491b8beaf906bc3789fa398d, 0xab74199f02bd8c4709dd2d0e06c000e628e4b40de140360007314725b01f0901b10c06c003716df86c43000e5fb3c3863b1cc27d265bdb6fd1bc1705e58373a49cfe91cff65220777cc7d0ee8e5a4b49653380edbb0dddc, 0x8a529a2ded7ea70e4b4000b476e5c5157001cb06e746e9273f97ecfe91cff65220777cb7747821598ec848e60e051c96e122d04b203e14037a24435bd13edb92661bbb918934b4b69c946f20115f4bd12ffa9bf45a882b5c, 0xc757b7a3782e5fc17960dce9273f67f48e7fb29103bbe63d1f139292d0cfaf72a4436196846182f019b0d487022ce7e1968000f19e23372f000396ee8e8de0856747e5989c94ecae7fd936d5a3b9455d0dd082664fbc8eb8, 0x1b9d24e7ecfe91cff65220777cc54881bb938e82a8190d56f7de9685505a70c5c0c340d41a800e800d41a800c72e71ceb9b670f144cbc478dac0340527840d5dc85166ae60b096276ce546fb963a2efd682feb240d4005c9, 0x6a37f4cdccb705515423108c0d40072ce8e46b96ee8e8de08566cae7fd9313e3ab7bef70abc7673b5c70df2bc92a49a0510a43662c8df001cc0a18d900049092c1a0a4003758d90a2003a394be5846af6db7e8de0b97f05, 0xe5bba0562912d45fbc4161001b34ad15a000153ae92b7fa568005b7e5bba3a3782159a66e65b82a8046f231020a4691884624a0036d95a2340006e72c5e66aa691c45abb0a4d8df0017b6dbddce5bba3a3782159d1ca5905, 0xf42468b47c3b80045ef162d8e5880063ae8de0b97f05e58373a49cfd9fd239feca440eef98fa1f18d219cdf2bc85899f561a58e1995ad92a65a0003dea49b5cb1000c75d1bc172fe0bcb06e74939fb3fa473fd94881ddf31, 0xe8de08566cae7fd925811af87700088512d065c006dae8de0b97f05e58373a49cfd9fd239feca440eef98f2ddd02b3d0f64e8f2c029768efe37e926d7347158b4000c75d1bc172fe0bcb06e74939fb3fa473fd94881ddf31, 0xf0584b960dce9273f97ecfe91cff652207768c382f31dd0297968acf43d91a5ddc6e29aedbb77bdad3127835960367b477f1be4971d5bd2b45848d1620360641b9976737caf20512d0cfab0d2c70ccad6c9531b200396ee8, 0x2c4003a3782e5fc17960dce9273f67f48e7fb29103bbe63cb7740ac5238ea9a9250aec44b0a74f105d818ac5640588003c560258400338a8e494000efb6ec8ef0b776997b46f8001df06b08b7dc284b073e27e8e63444746, 0x821b0cb19f99d72c0a00d90016ef1df2ddd1d1bc10acd9fcbc4fa4c8c57912f8112d4f78cb9b1001bac65197000399a416dc2a5a0006116fb853a30e7f0584b978ef1b237db8b6f10d772f13774dcd39289621b2000b1298, 0x6ecdcb0b9c4000db759e1acb0dd72c9b100039f74612e8de0852f2d159cb06e74939fcbf67f48d95cffb2627e8f8444418d6fa4b30a0d96ddad2f8b77b777704361bc7606cb434b69c94534df0363a00ee811c4179231615, 0xcb3129bade4b74d42311c43ca848003406a2746d2e11710e2f5ae0acc79ab339e5000dd9a05a5710d65c5e65cc7ad7096176fd687401d13a200340b4967fa0f42fb2bef819bf3464c2df6d6b4068f758e8800c25846ee5e7, 0x4d6002f55a5bf758da05d0bdcda1300006db88eed6586a1966edb754a20035a6116db848d8e616e484b11916cb1ac72cc4a6eb702edc623ca8f509000d68e4b08d346ed86b0b9c46a08f4006b4c22db7096616e588f2c6b1, 0xd679632cb75bb76e92834a6a1189901e5bcc1113026b7178ead0a6b0013ef096114d76deec6b4b7dac67b65869edeb59dda7229ac004fbc2584746b936ef3db0a34f6fadb6f5375bb76e930155b60e26d0df7d01ec7d9613]
private def sub_c_0_5 : List Nat := [0xb73ea54c63ad9edd6eddba4a0d29a8462bc5a0c4b5e16415bc3906a6caa0d5ddfbdafd4d3dbdd58a00366abb576003696d1506a836b2bb001ac1f22a0001ac214a8300185e038171cfb3f096116dbad10939312e9b928b72, 0xc32b88007461cfe0b0926e1b385dbd72fe0bcb06e74939fb3fa473fd94881ddf314d706b2c40702fba052e11e5aa631d325b436e66a2c5b6d96eebad5ec17634e11249ed3d5db200d4b140000c83595f2de18bb025d6a800, 0x4d6b1580cd46e58630d3754d6001712f6bb77b008b4fb7f70ef1de7674c040034a6a178d7b000e8c39fc172fe0bcb06e74939fb3fa473fd94881ddf311b29ad66e1780f84b08b7a58adc9715dab72d4008ddb58a001bab7b, 0x654001b2b68ba0ca4005d7b6cce5830005318ea0d658d9edd5bda6fb6d96eebe185abd82ec69c22493da7abb6401a95d800c2301d77ac500036566e1780e05fa30e7f05cbf82f2c1b9d24e7ecfe91cff65220777cc709611, 0x748003c8eb8930e80006b084ee600075d691e31cab96001cb9cab950001a2c5b950000641b855a9ed3400332bc4d3d9b8006dadcef1b32001ea40ba98c756870bc07c258470d5dbb74de9a535060c55af1683b52ca5c5dfb, 0x10af1df30007be47b68be4001b4b93f17c2301d00bdf001aa9e13c2000ce2babc200185c0b810b42b3796296f0bd39cc77212b2a4297687486e1debf1b1ee900075c4f6ee6d28e677a0004cc1477200084308f8ced245ba0, 0x461c1798ee814bcb4567a1ec9d1f08a98c74c97d4abb65535144b375ed6e6dfb7a021862eca4f69fa0ef95eb436d35cb3a4784321f33eb346751cc108a49dc93b9c9450420004f48a8a05f20f17d600166e11371b21dcbe4, 0x59ac014b785a48bccd53a0ad4c0000699d0185f09372238b340bbc2576321f59a3730254329056000031cb00576002f1b3e69e55d3b8008349afa30e7e923706cac5238b370bc0702fe0b0972c39fcbf67f48e7fb29103bb, 0xe5fb3fa473fd94881dda30e0bcc7740a5e5a2b3d0f47c23068843724d2b897b5db023a03d4db9b7f685bd699020d35cb5ecb8e93da7a77436e2b41df26006e1646c777b4b1f00c4393d4e340c4001bac620c400185f09372, 0xd9ae91f3000724258d019c81ae90003756f771980000e8dd246e2c523985c0bf2c39fcbf67f48e7fb29103bbe8fa640834d72c42127800d9a42084000133004840004d7d1873f491b83656291c59b85e03817f0584b961cf, 0xe0bcc7d0a91dd1cb71d3257d60642abc27d600308c076db85d805db6957c1a80e7d9e9431d19c126b37090a5210fb5bd1b16e49a5f93efdafe20d1bc97d643b103eb001b1de4aca21d4b3100c17de00049dc62acf99f6800, 0x12e7e0005a51b4e02dbdb0716e26e4bfd000db7407a9600012adddb700d29a85fbd06fb5aedd02cad82dbbef00039fa3782c25cb06e74939fcbf67f48e7fb29103bb46036603e11188db535893e8f89cce24f58a4730b817, 0xc3add5bda6f5c7a7199de812e0e0007400700e0006111cfd1f138d980f85d358c4e8de0b0972c1b9d24e7f2fd9fd239feca440eed1836d12667127bef23805f82f31b42ff484bc2dd27e2e05c1b74e4534b756f69bd71b33, 0x21cfc9e4f614de001b699c126423679b16669a5f33f2b92930fc000c2239fa3e271b301f0ba6b189d1bc1612e58373a49cfe5fb3fa473fd94881dda306da24cce24f7de7f16291ce0bcc4fc1160e00e1caee9b836e9b9269, 0x2107e13726f80225c891a380109934fbed667e0000d980f8446236d4d639fa3e2733824df5838210b37a3782dd1b3f090dce5bcb137097225003324127aa72b63f6180309934c01001b7661c01001b3edbdd8d6396359a69, 0x3f29b9ea26f595accfee58bb1ac41c000e5bcb359db8cb025c896597aa7f4fe8006e443b105e4182941a82caa58b2800269151acd3780013304d370004d639fa3e27188670498d980f845b6acde8de0b74612e5fcb5f5838, 0x4a0d29a83ed3f37c341b7a7a858cd8a6f9604381c0001b2b34fc6c3c7a39fa3782c25cb06e74939fcbf67f48e7fb29103bb46101f088c46da9ac49f47c4e67127ac523985c0bf05e63e877472d7de0e0a4bc2a9f3708b0b2, 0x2762df5a5bbf52e46d0b8bbbb6d741b5514a0006e746e5fcb79ff2cc2384873ecfd95ba3a3e27ec9d27c174844073c560a57768c06c81780f85d6691c4d6311b689333893cfc63dd860e31d325785ea58005519176edd454, 0xf183117d25f7206b0fe800e5c6b0d6000d678804a1f80000060d6b3c40e47118b06de4b5aeb60bf8364000b00039c3595f0bbed6afa41ad67881c8dde69e4b59cb3fb543100012d27fa671d001ce1ac803c1ad6773dc8011, 0x1d1bc172fe0bcb06e74939fb3fa473fd94881ddf31dd00e09693fec0007386b2be1a734ce3a00f06b59ec7dae320d60b0c407e134b917317799f1ac0000060d0dcb9ebe92fb903586b000746e924b49f801834373aeb48, 0xbc16ac982763580020d6b3c407e08439133988d2780000201d168a320f153c2ec37a59c35912d27f069180b03f093d18000d338ea0d6b34d2225f95ab3389daf013049e0009693fd338e800c1a14641ee78b78c76ad3b230, 0xe4dc6fd39eba100e000038003068529f81882c09693fd3201f59a2d14641f961ace49b639470be57c7534c28448268d245420e0001c12d27fa671d001ce1aca0d746e5fcb367f47c4f8cfc11293fa6b11863d49f73dc80b7, 0x2c05a8b0001de31542b16a0034ce3a0aa398bb5a59b0df0580001b9cbf960380024b60d6b3ce04ff59699ec17c31d69c14a2c0620d916b882efdba6dee458835ab5788eef38320ecfafd8e606e156dca766f85e367a9f, 0x20e002d5da86fa2d4005ba181a671d5c0722dbed0dab1618467b3256f76e458000d338eae00541b80dc73760b75f0c1c0011b39c311eb27077c2efddebf7a71a833e6f96e4ab97853fde3150b052db0fc29287404e4010b0, 0x6eb87528ddab4accf4e4d66a0e02f4366bc96c0ac8da00051c96dba181701c8b6f16b686d5cf670241dbab7b5c4c01a834fcb294592df3cb036ad86b2ce57ef3fd416bb9f73ae62fa22d40000c6eadeedb659bb595dc8eb3, 0x45b407c3071cb796726e5044c74a19af468d21bd520eae8940001330c883800b6e45b4063af868c6f0b23dfa368000c016051c968b5c74458380da02e71db7b7db936dce58b00007f0a392db743027b6146e4ded7137d, 0xe8dcff966cae92774e7f0209472937128000301b7db728e4b40bb7d3976905a916bc98e8e3b33112dfb400b0b75f0c6e746e7fcb06d36ebb9871a5b8dbf2d0db4dd0251b2ba3e27e92774c69cfc2b0431f1f9c4a9b83c0da, 0x1b40015463a18071ee4dba6667208b36fbc9882db889d002c3e1838e5fcb7965dc6464a391f24db1c9b8df28e85d9c74991e56866bd24850e6bc9fa423463fc924572884a00000c2888e257944001cc11313f001a02dd0dc, 0x22c7f06d4f6c28dc9bdae26fadd70ea51bb4ccf4e350bd135af2366bef74ee83836d77ec5a80016b8e8af9fc22da00a392db743000bb7e38edbdbeb33b6f791229cbb60369c25f96c2d0c9436ebc2c8f4e691dfba4ec6603, 0xe4dc6c56f2b3d62be84125ede2c0007c31b9d1b97f3fe59b3f65747c4fd27a420d49e73f1eec32913a629148001a671d176256513a3948001c7ca414400185c008d9c477edc1928000ded92db91b4002dd0c028e2d496e3a, 0xe49cb79fae6ea8f75e4103d88e991020362e4a00034c69d7b45a800181cb7965ba1602d74cf60c75701c8b6fb436adc08da250df5be61100236738623d64e0ef85dfbbd8234e3106b4171adb3e6b16e4ab978291c8f926d8, 0x20f5083e1487944a00077dcc889c4e9a78b4520005b7e5bd0bb395767f78d9cdbdc743a6e48702e04a2ed38a2500019cdf968d7e9a95b0f3e4a0a41857f64a00071f30a6140071f32a5200041a00384b08cf611385f8ded8, 0x60e7727d191001c936c72be5bd0bb3f2315bca0580c4c223001c6179ecdf4441c76dfa26dbdf116b7923136e646c1af6928bc3bf588339b7b6ff1d7b11d31c4fe5c9c2776afae9d0e05c3d9141226d1afd352c07a7d7aa65, 0x792614007163587280039212db4f65f0bc9bb9356a915170e0d60001603130892c6fa301bf5db6f6b886d3754a3768fe65969f962f9e9c9ad8835935ece57dcacd417076c33adfbcfff45aee7dcc4654003c4c721a10fb48, 0xdb1c7796f42ecfc8c56838e5f8832c659395725a0170bdb759b38e94c44fd21bc230aabd8997e1d20019c54a30a002f87241d21c0c28850e4134fca071d2003a98f0ea8f9cfc80030bb10269665746140072440efefaa185, 0x701038375fb1d20006037e16031096350052e29bd212c22d2b9372c403c0dbe9912cad76fdb80b62c96d80e97023a4000b0e4dcb062611258804607036fa645bd212694d40b2b5dbf6e01bf0297156c774b254f7e4c49acd, 0x3fa002e2dc4d00d24e5000e4c2c3960c4c224a096201181c0dbe99159adfb6c71de47cb456f28071cbda82f6bb4dedbd212127e4c148e922da0fd4b25dd2ccdfea62394d004d13f3477b67a3c26a90e01293cb61d71cbf55, 0xd076def85e8ba55bee86b26d978f2e65acafacf38623c22d81b75fbc02e0db7da13fa00312659cafacedbb91c46e42ed9ca6727f6f49ca001abadbeb372388f46b486737a19db5bbbd9bb37e70c22dbad2e17c2ce0dbf5a1, 0xe47cb456f28e4c2c0626111800e397f2c251c0dbf12c6fa8056699132ad29a82f61d376814db7bb1ad1bdb7a706e044a62ff2672afdda5ac67f592ee9b609884d13f3473d1e143804a4f047397eab038370e900003340682, 0x7e0024f1cde2c68a4d87a408c0030892c6e4bd894000160313088c0e5bc8f926d8e842b7b3f2b1d2aa1c8b7250f6df106179ed7c5bb8b5bc9189b75e1646c419c905d8d6f457a27c74620f1dc92dfdca6d9701d20036c71d, 0x80f850e3b6f16b79023000c224a27b36fb7b6df1d04608c000aa33fdd27f20d6c6e58373a374939fcbf67f48e7fb29103bbf05c1713f47c220e30bcf6110634779c76de2d6e4846bc2c8edea4c036aa160b105b9a72fa9dd, 0xb929300da62a20774597a2b1fa7a10d2e9702152ec261640001c72f22da0fd4b25dd37253124c2de000230b01898446013c9ecdc8ca93f001844600176dedf5b75b7bc872eee34e278000748b0189844605b608d76dbab92, 0x1658bdc1dfbb4ad81aea4cba098b41ee9f522c8000461603130a6119ec3009fb506e5769bd2121260a5a50dce8c3a7a4aef6fbd2b636cff05cb7747adc4fd1f65038e5fcfedbe207159632cbe62de596b1b804f76c592ee9, 0x6722d6f20460018440bb6f6fadbadb9cbb764fc000dce94df577b95164000580c4c223002313f16405db7b7d6dd6dce5c6208c0009f8461d3b3fa3782e5bba3d68b018984460038e5f8527b74a6fad29b9350bb40a5bd212, 0x2ec424048e90000040b8151dea62dde3a6e36f40a8006902c9b7659b76dd85900069030077dbb6e36dc6fb776722d6f20b2000dbb2ceb46ecddf0d8b0000303a30b018984474f4908dd75a478c16501f0a1c76de4fc6f8ef, 0x2e1caf8ea192129d1122422ec497be8310ae531fb031001c936c72be4611b108c0071cb79af3651e5db0e10927e43cb79739ab0fe230e02120038f98b2de00390fb527e0001c746e5fcb767ee8e8f89fc124cf5a6353a735, 0xbf2e45b792cd6b98f32b8771d722dd6096f5871b1b60bfe42400680b7f68ed5b70212000236210038440b8efcb02c94c63ab7adc6ee34bbe118af2ddb69c30043377a6b6d80aec6113cbf96f2c1d3c8f926d8e4dd0856f67, 0x212533405bf704e16d7dba70e4240000ccf906802da4d92a62d63916df852d5eb52a3a0731e6571ce1ee413fd659c7e866211f7ffd935ec26d62f5dd4726d5f0e6086c0530005f0be4d489f800b6c016d2109d92c154c5ac, 0x299b258296f6ff6eae0b8772396711e572120000637db58dbad25b0ccb98f5ae14258dbefceb3b836e32bb857199670e3762de002d2680b57012d194cb5ee0adcb8d71571ca60006ff6e9c6b87b8c530000056fb692db376, 0x6af8730436801a002fce096f4d970e1950017fdb0173c125cc003582e65cc005ff2ded79b0357c105cc005ffba8d78b780001b9dc06800018986d06116ff6eae0b876df966d46572a39c09feb2298000060056fb69084b6e, 0xd92985b7eb3b7195dbbe59cbd96b2e16f0016aa0216f0004240280dd016aad58416e30100680001968002da471d84764b054c25320d5b6530e1dc8b6fb916a0a8e8127facb38fd001a23efffb26bd84cb99956b17acb7b93, 0x212014b7da8d018eb40b05d1e984a65b332ae06fbfb26bd84cb9b5069fa42e8dd411e5300000cc7498740681d676e32be59cb5972ec389befec9b36132e6d41a7e90ba3750479950017e6ff357d27a4349173000031b896f, 0xd025befcdfe11e657099ca6bc5ced9b8eb69821a21510017dee9b81300d60e5000bf3ecb445f7d15a2cca8004c2a61b7da82a2e474796fbef7f1c088fb6774d58b50bc65bc00681f64d7b09b5069fa42e8dd411e5bc0000d, 0xbf4d92b7841dd065c813de01a0001c72de47c936c728e842b7b3970e561052d79524bceb9e142a93e5820800e4210420800d60ff020800212034a604101a000a8e800836a020800b4001764b05d1e9854c3916dfa32d4151, 0x2ed74f9aa5c2c4104005bbc74df41c72fd9368dc6e1c7056bc37f0be4856b1398d06200023621cb000708817164055be8c0112dfb96db61dea631d5bd6e221aee462a6addda5b4ebb779418ee92c20342adbfb46e08515af, 0x11b10801c2205c6037e113960580ef530036dd37db498eae0371b777711f387062d2ef134e10cddfa3e2731a5a2d780e6c8106dfe1c0f41040072c1b9d1ba49cfe5fb3fa473fd94881ddf055318ea9ab82b477e54db5f, 0xb63a0dc456fbf6d941880008d88400e11cb03001c72fe5a05dbf0896fa2c077a9801b8eadd5a4b80dc4435bba6b771bba3e696e1ef1031083c8f926d815bc2f95f1d0df6bc3d382b4664ec47350325d806800b7f78d9f07a, 0xb6dd834e41acb196eec23e697695a9b8bf66494002fbbdc8f88480008d88400e1101b851bef4a1b9d1b9607ae92e59778a2001c98209910f400392bdf082003d4a98c7588400e116fb6dadeb00b7ecaaeddba705189a5350, 0xcb775eec69c69fa0c849252de5cc00699c75685c5f60d395f2d2dfbcf8d21b414c2a36aee9fd1eaedab595baf9c588b7800c2585dbf34f6e7686f3b8bbf6da1b1dd32c4001a51cbb49ad9a96652a20033be78cf4530005d7, 0xdf5bdc8681d001c48df4162ec00023621cb05cf58dd800384406e143633db2cb75bb6d4014b89b742886037a8c455af73256816c2da3801440002362100384406e146fb3db2c0c05318e992da1f520c7b00a2b75701bab7b, 0x7ce274721f92eddbfd3f11cc8fda3016337068e4d1760003938af143f25d9ee4603926c09263d37068e4c976001c44bb191001d10f8c1634e464deb94168000fcd3e03a2d109f582edf038a7157cef704e9b02490b1e8f3c, 0x28c466cb118003696ce14629a038a30002d0c881d59a7e4bb472326f90bb0003f34fa266f5f33bdfbfe3e80b0e48c9341c1160c980003ab34fcd3ed81af78a7151c8f9c4e8b62ecf7f6891e8738f8b1c9b2ec0038a715, 0x664d3ef637a38dcda161b0c58974e94b4f33bdf1f45d7ed28a29119347e16751ca32200055f6fa7c656160a8c58749ebca21c068fc2c5639400104188944654006d1be007709611e29c55f38eebb6dcd991c669edeaf6193, 0x969dfcc8800858fd79d73ceff2d106800a7c7e501bd882dcd8d842c4060033276fda3b3365d3e3958f8b1b3d7ec3b90422752f2d10180041069d1399552f8fa5a1f900064f68df01686440ee12c227e69f09d1dd76db98fd, 0xa7ce48c8ed2da7b2f85e4ddc9ab545a0332a276161b04ba74a0b4b43958f8c88004074f906c2c410654fce3ed812d0ca8003602a1eba0d0014f8d3919858fd92e9d2def2d101800be14f8c99913f280c8ca0d150974e93cc, 0x3a8fdb3277ddeef727549b18aa4cd55652ea000baa0d13a5d4006d3e17b2f26ee4d5aa444242c2ea6c1fb416cc85d40062eda7c2f65e4ddc9ab548ecce3d0e0c3b327f4d3da818bbd862c00096be007708b762ed01f0bacd, 0xaca62c0011934e2a0c5bf680bcd79b76f9aa62c0025dc582a0d81d437a464d3e64efbbddee4ea936315499aaaca62c00096be007708b762ec230c8c07c2eb3709392da7b2f85e4ddc9ab54598b3602a31625d2ea69c8c9bd, 0x7eccc8ba17400072a161ca001b47665f003b8479b76f7b10584e8ee24976dfab322e87280009d41089e2c297f33dd54b2a5f8d27c8c1aaf45580ca80034e464de9d43170b1faf35e75cdbb7924281dfe6acea93630549918, 0x1069c819ec4064c0024c50ddb5316e54d2eb8c8800da23bb663e81f9b9f70641dc2eaf710c7221db7784315085d4005f072425a9f01dc22dd966e1780e2d0bb08c3225d7696d1327b30c59953946c106c161dddbf325db, 0x2e99c308b7680f85dc941a6db76da8620d67849b96236fd769bd62fb4369f41e82dd2e0ed291c12de4b676d2da25d7666cadb864756ee4dc59431bf6d5089e5d8ba4e16ecb1aa7025464dd1c0d153bdf9c98c7d0434780a9, 0xda3b336e6ca0177c359174ce1845bb407c2ee4a0d36dbb6d43106b3c24dcb11b7ebb4deb17da1b4fa0f416e97076944b3a473eecb1a94525464dd1bac81a43875e64e72630af1a17d1400780eec7b0e475800c5c02ef86b2, 0xc46dfaed37ac5f686d3e83d05ba5c1d63ba5695a43812380204b6addc5db475bb15245d5525d113a8212818868a6b6d832c6514f79b76f7b0020000765085d40039b739ac1490764af0b43b000c5d943266e2dc7b931bed2, 0x6ed01f0bb92834db6edb50c41acf09372c46dfaed37ac5f686d3e83d05b3b696d1d99b700429115dc2dd261edc7b8370bac2c1bc004000da5b47666dcd9c2a405df0d645d3386116ed01f0bb92834db6edb50c41acf09372, 0x24f5a6703f14d0548000177c3593922e906b59e70c23849bb61780e471bf3726db88f105db6a1769bd62fb4369f41e82dd22a4d66ceda4023689a7d98a936e27549698bd329215cec7568eb01000005df0d645d338611, 0x12c2b9d6145764681fb735e6ddbde68cda2b519a05a5710e2f32e631d76bb5ae80c25685bf0eb001ab72864cc97b8b71ef03a7ba5e1a95539e167bdbc3923ac006adca1933716e3da431ddaef03455748a3cd19a3d2a30ae, 0xdc5db7696d1d99b7365093d681904b0eb762a48e8cb1a8c516f3926efe6479d4ae936fd021042000fd990664efa57a73191000f19e231228a001bb392bb602ef81bd23269c046adca00af266e2dc7b93696d1d9824f5a064, 0x28acfed5546690d46d70420006f4d39197286fb68ecc1d6644780eee6bcdbb7c728bfc5493000d986479af36edef3573ce62bc3ac006addc5db7696d1d99b73d329215cec4570000107e1c95db0177c0de91934fab72802b, 0x2ef835028acff406da3a8685e85aa3a2579499acc2e684002a137c7894ece73580036d75d69137ad72936a2578d08000d1604af0000107e1c95db0177c0de91934fab72802bda424f5a06412c10b089e2f482b893350, 0x1d7e994923a18eec6aebb5228689e68420002a0d86e2dc79072864cedbb4b68ecad9c57af38cab998ef6d63add372de1a99e1a644db2857773f8ef8ca00176c8c9a7da3b30931913cdcd7b7cf7322000ea2938ad378650ca, 0xce046415e4c0c8e484b1b0151e199e9a11943280000bbe1ac804093d694d3381b03c5b4b6706412c794935e75103280000bbe0464d3808d5b94015e4cdc5b8fb6ed2da3b336e093d68191c9096bb67e0211b0342794650cd, 0xca00af69093d6802ef86b2724258d39be2326f5ca042a699c0f10caf484999ef861fbd538ac7208400005df034e464deeb201024f5a042a699c356e50195e90f102bc99b48320963424985712600002ef86b201024f5a534, 0x98ed863800323dffccef54513bb9aa229e27deb562a5cb284d0800effe67da62b4513bb9aa22ad5de179ca1322001e314d29a0007ef54e2b1337af993d1ed1144ee91688893000defce79bf861fbd538ac4c194000046ad, 0x67bde49a1718b23c076494e29af45b09dda5b476614dca193325ee2dc7907b6edcd95bd7ccf7f322687b7fa7e2286a50fb618ee4d90292474ebab404c02c34e778cb02c003716e3c83943266d2da3b336e5ec196eae298c7, 0x12d76c639c915721d0ba113a66d9daef0254eb1d19147b02745b515f48536ed52c72634ef60cb18e00049eb472576e9a650057b4832096194cf7bc9342e33849345913a3c05b0ec929af40b7bba874aab2f3518e0004b392, 0x525da2b6e11a68dd93818459b85cfcb50640711c9e1a24c003696d126889c575461d651457000c5c192f81c93e249055b1f7b1cd862f14a35285eb15c0f18d6360ca0018bb2864cc97b8b71ed2da3b2b666ce127ad032392, 0x434f5a3607815c00062f36d5bb4b68ecad694689312a1b68f7ba56d9424980062edc5b8f20e50c98eadd1114440e8c95000c5dc5062f36d5b9432664bdc5db772637c95b4b68eccdb9b3b5a39212d8d72a1292b9955d8ca1, 0x9c2a8549c568f38f4dc1a356431c4dce68bf3dc6da1f2544980061180ead063800085ab769008127ad03200bbe031cf28ae13a336a30ae0018b84b6d2d5b94372637be031c6564cc960ac49eb40c82ba2c8c1e2a499ec744, 0xf02c4db32077ee4c69dec19610800008ca00af266e2dc7db768893d6819005df072425b08d346ed76f0b9e56a08f5c99268b2b9c9a2271d7e994923a2290c475800c22dd966b92bb79432664bda3b2805df01e03b8710cd, 0xf17e858b7f3a7996d0564ebad22698ae00002356e50057b93696d1d95b336700bbe1ac854893d68191c90960842b8d80a84ba74875f864ceb304e8f016ddcc763f6ef24d0b890d9c32537a8cd29baf6eda82f0f49f2ab5c, 0x599384780b61d83364a016d7beeea1d2a02c0032802bbe06c0540ae13a69d13c5915c0032802b3602a3c37734ce7492eeb5cc793325ee4da5b38325f07edde48c9342e2b3270cb41e02d8760cddebe664a5dbd7aa0a93b5c, 0x1ab7286e4c6fb8b666dcd95df77bf39e6feeeac95c7658d6489a27623ac00650057b4b590a90c8e484b016183d538a8fbf614e99eb1f79bcd862d6d94205800650057b4b590a9127ad032096ee7e1bb63f65024649a171, 0x15c003696d1d95b3005df0d6402054893d68191c9096d5bb9371650c6fb8f2602bc96108e58ae02c727891f115642e990eb24c4649a0ca7b176e4389d16c85d089d3a2bbc0a6d66bb434dc98cbbd8108006d267af358f926, 0x1d7cd862d6d94205800119da23ae43bd863e3ac00134233b2b6676ff4e86e509409c253573b2013a3ac006dcd96ebb696e5dbdb8f856e0dc3b9325653ca83280062e393c48f89b015642e993d863f76e43a1136ee8725e4c, 0x4cfdcfb64599c32d05b0cd29bbd7cc8ca90fedd79ae5940058001b736d92d906e0727b9ef60cb1940031770bc65b4b68eccdb9ac854893d68191c909602db87266e0c7ee85d4ee6dc790b2aee5c3c128651d076c6811d9cf, 0x51ddb7716e1c998ff2104a63e2a3167733220006522879be0f9b7148a3df9fb2279dca955648b1d6003b7f44e23993da3f6a64275e68ca001b3948ed2da3b2b666b215224f5a06472425bbc9192685c4570161518b12e9d2, 0xefbbdf9cf37340573dde1edc7b8370e5005739aac9c93220004b016195b3948f0bda5b47666dcd642a43239215c6459ec873406df0f64bdc7b805700012c32832191ee8571ec50419a6440062ed642a449eb40c83ac4ebf6, 0xc5ca445764bdc3b9371787eda1772a9122541740062ec99b81d3ee72242b8006ce084a4785ed2da3b336e00bbe1ac8040a97242580b0ca15c69cdf1bd3c4e529919167afd9e6f351e03b0714728c1c571ecd587e05800064, 0xa6872dbb5db3cab370ba3d6a0e4c2eae71e0388770cdef258e1c9843130fc540c163e058000b61e02744b0cddefce4c4c4cd81af64d8cd0018b849eb40c82745b0cd7eca3bb6ee2dc22bb2604aca7928668000d165857000, 0xe29146b6c949438b02e800132fa866800c5c46765ed3c9bb9366013dc1b8f263a718cee38d17c0844e0571b02482ac5b4a17b03142e800788538210000177c35900815224f5a06472425b676d2da3b3365042523c2c0b611, 0xe2e73f85ead516a478d6b47242588c85dcc8388be0422702b8d821116d4ddec0c5084001c9096bb62129a09dee833471000268467bced3e17b2f26ee4d5aa2d48eccda3c5f93eb47242582eddb1094d10889d2e2337a98c5, 0x77051b93ed1e2e73d9620caaf5b8c714e0013aa7fe3b034381ea81a000f18660cc001b035ec9b2540037be64be0177606bde28f60d39bd9361e00062e886f2c3c05d0018bb65ed3c9bb9366013dc1b8f263a718cee393ed1, 0x7283c3bee64da7c2f65e4ddc9ab545ecc027b8371e4c74e31b68f17e3425bdf7a493945695140198c088c7789cd3264debf035da8ec2288ba53ad048d6ecc85763652c90540d000c5c04f65ed3c9bb93666e0dc7931d38c6, 0x79bc502eef5f3316009800c5c02ef8008126193590a902db2f69e4d09410809ee4d99b8371e4c74e319dc146e4fb478b9cfe17ab545a91d68e484b77d1c41e04e8b6034317ba52aa698b2b98130018bb7b80bbe02745b12a, 0x3cae2ef35fbac624db45d2ba2bd421646c8fc9313be6094003a2f2f03590e47723db061795a65084003a2f47c86068000137161113001600002005df0d642584986415205b69ecbe179377204ad5aa2c210137ec274d3a27, 0x6db8505bc071100e39786fe17c931398d2d0118000c008d8872c001c220370a4f66fa5ccd8e59d62de9badd8bb76e9a53500522880b04a01a00006846c4200708cf6c29960b9e596eb76da80296956eb58dd86fbd281c0dc, 0xf1a004fc624be373a3749e08beaf4dece0428800613ba5a1c3c00001a295c86b4a69845b6e1416f8ec08e803f5849b784613f18a03ddc696ddef4dec0941740000d14ae435a5344be373a31b9e92beb8104a00003452e11, 0xe081280005d01a29708b6d25985344c07721ad29a5dc6962df1d811f527eb0936f08cbd2fd35c6ee2d6e80784be28b750a200003452e116da4b30a68980ee435a534bb8d2c5be3b023ea4fd6126de1197a5fa6b8ddc5add0, 0xe59c8f926d8e4dca056913e17caf8ea114b44151b7be1509e3b99e32843740f16c7ec0780000d14b845b692cc29a2603b90d694d2ee34b16f8ec08fa93f5849b78465e97e9ae37716b7403c68013f1892fdc6c3812af66ea, 0x13e07b67ecae0bd27c101be90931101cf094eef9881e001ac21104a0000345113bcb196452e116da4b30a68980ee435a534bb8d2c5be3b023ea4fd6126de1197a5fa6b8ddc5add00f017588e80b46129c55af11097c1c72d, 0x14b84b08838e5a251c8b6f21d8527b5a6e94bbd5ab2569a17763ed71914403c000d60f8c2e80003c03763011d016fedeb9108c000068a5c258441c0dce8dcbf9ff2c7207e9b6eb425901f0a5346ee221b78b7c7604740046, 0x3c4a1bddec69fa0f97ecfdb4c05448dce59d1ba49cfe91cff65220777d28236995dfc155ab4d02f8ebc1731e5bba3d68384c4e60b0f720ca78c82a2913e00023699c75cb06e746e9273f97ecfe91cff65220777c177400d, 0x39fb3fa4220777cc548f4703d068068a5c25847a537d5de05f0bb96b420415a9286f6c05c534dbd8a25a7e83be427f6bf883466227a3bd502f805169eeace195309f001b35ff8a2001ea4068a5c25845bee170f16dedcb93, 0xd95cffb272cdae68d200c606a0b86bcb08ac14817000e5bba3a378215989fa3f2f20a5f8a582e18c0039802e05c0011b82e286fd4170007bc12b6b8a90001e2dbecae7f6e50db93f53b6823699c75c1797f46f05cb06e749, 0x25901f0a53339768cab88831ac8c6f95a2d1771448a90321a41b82ea3a5a976b1e53e4ce9c13ed700b80072f01bb3c3c5b714a72c0f407c28c8eee289bdb84444046e8f89cc695ac242d46ff2ddd14cc96699c75d1bc17ad, 0x440eef98e27e8fba0068a5c258441c72d05d3515437258205c449026fa6345495a0325f817000db41e2db846d338eb82f2fe8de0b960dce9273f67f48e7fb29103bbe63cb7747adf4389fa381e01a297096110716e5c989f, 0x3d068068a5c2584796846d33d83afe3a0f16dc1732502295364a9bc2f3db1d8069f2df4440ef38e409918dfb777b748e9d67d76ab099970c8ac9f15356ff1c170000f011b4ce3ae0bcbfa3782e58373a49cfd9fd239feca, 0xc77b18034f96fa2207790206ac8c6fdbbec1d7edbe9cd23a759f5daac2665c322b27c54d5bfc700c0000193b00384b08b6f02f6f8fd0efbb8d2ef15e367c0d400705e5fd1bc172c1b9d24e7ecfe91cff65220777cc548ee8, 0xc664fbc8eb88a4fe4cd45b055b5cd1f532a719cfb82a001cc01502a000e741502a00170ed73710a40000f02e5318eb82f2fe8de0b960dce9273f67f48e7fb29103bbe62a477441a01a29709611e5ac9408a54d92a6f0bcf6, 0x3ab21c15000c72f11cd39d0d01419aad05fd6482800000d6e76573f01a29496614e8f89f08c071106340f5bf2d014adba1b2ae3701c705e5fd1bc172ce9273f67f48440eef9882e5318eb96ee8a662a41b855033b6894fad, 0x2d41b52197d0a00001701e01a2970a298071c1797f46f05cb06e74939fb3fa473fd94881ddf31c740189672ddd14cf08c071102a682855e8f89cc68efb464a7095bfb725a0295b71beddd0de18055d0c99da4a03bf19c850]
private def sub_c_0_6 : List Nat := [0x89a141a45bdb5ee082800001a29708f47c4f01cc680625968fac88889acc015385bf4d8ad216903c0b94c038e0bcbfa3782e58373a49cfd9fd239feca440eef98e3ae5bba2998a90aa3bf0a6daf5b0680adbb682dc544e04, 0x25968c15385b4807817298071c1797f46f05cb06e74939fb3fa473fd94881ddf31c75cb774533c2301c440a90aa3bf0a61269006edeb77b7c3a69a81b000034030a525968c15385b49847a3e2780e6344401e05ca631d759, 0x371b1fd156aa5cea94b0a70540000301e05ca631d705e5fd1bc172c1b9d24e7ecfe91cff65220777cc77441a01a29708838e5a4b203e14a6768c440ef1520642a82a2d21400ddbbb94dc6db97e714adc9f01b000034030a5, 0x2f85e6a5a156a36adfdb972cd340837ab8ec050db8a5120a9314a473032028052eb8f835c87884201800612c2220c42e180f0003668520a40004cc020a40036d98c0a00031d5c7dafe20d1a439daef74f452ab40a815000, 0x4a000036d8e3bca00f41a01a29709038037b13c8f39f9f085190252b13940d800e42ff80d80003c03452e12c220e06e746e5fcb79ff2cd9fb2b74747e0bd93a4f82e90a45107ad39eeef9882e5318e8036da037d29beaef, 0xe5bd0bb3f2315bca38d81e01a29709611c293da6a5a1b4c897a537d402b8808dbfb73a643d0546f4512e3b0171444ccf81bf95d713d825055cf363d2105d294ac29403600390cbf05c0039282a0540004cbe50540004cc2a, 0x7141e80001e01a2940d8171df845bee126fdcb403742ecfc6f93724835cb3635b608d6f40a811b7c21adfda3bb94d5bb96921ee15a75a42e118af5a1935e0b8122e6d8e0b80071624e0b8000dce59cfc03726e83c936c72b, 0xc2405c0f0efb76dc6dbb7716ac8ef6e116fadf803723e5a2b78da5467d76ab0b861537e7a1cfc335adc630006ced1ae98a900003452e1202e07877dbb6e36ddbb8b56477b5bf07a4a8cfaed38abf2d9da35d313e002d1dca, 0x1df84844806e49c2f08b7d071cbc37dbb6e2c8c6ff28af4ce7abf6bebb6ddbb8b5e47cb456b67ba6d05b198ec0636a1099af2c36800006e49b6395f0be47cb456f1be5fadd042804fb3f3041044cb5086d00003627c068a5, 0xe8641ccd6c17d841c005d3c06d04748000360345281703c3beddb71b6f84844806e49c2f8df2fe7e38b5ba7d9f9e5899c0ea027f87100001a2970901b11201b91f2d15a0e21099af2c38800686d103740001b03c03452817, 0x1ac20794200001b9201e835ae79e6b7d7074a2aa811c849ca179924e0031748d2840031744e24e003ae80d14b8480d81703c3bc44806e49c2f08b7d071cbc37dbb6e36ddbbb23bdbd7c6fe91e47cb456f28683a4efd080, 0x3605c0f0ef11201b9270bc22df41c72f0df6edb8db76ee2d591ded1bfcb7a176733edfb44ed8e3bcaf918ade51c6e0d73faf5d77b5b39eae27c636daf5368ee51130e63686ee134b43887490724e66899d014367f8a1073, 0x5db68ee507a71bd0e9319ae7806c000dc0e60dc2a806db1c740c80d14b8480d81703c3bc44f24e17845be838e5e1beddb711bedfb91f2d15bdad9c89f18d68ee50da2666689f6b813e0000371ba02a7fd38da00003452e12, 0xf4ec445983800001b8df2601a29708f2ce94df50082e05c000344fa05c0001769903606c0001e01a2940d8171df845bee12112df86e72ce7e01b93741e49c2f91f2d15bca01c72f0df6edb8db70e61541b89ff876928f011, 0x1832841b80000da67c26daf443701bf24e17cbd23dcab77d77961a4db1caf8ea241353d121f3fe4dd079401e01a2970972d02f6fadbb231beddc89ded47ece7dfd290714b7d384e7aa0dc005bb01ad8c0371b2f0da680dd6, 0xe49c2cd272f48e078068a5eba0b8964071df68c1b83700003452806e49c2c0df2f48fcb0d275d05d8520392cdb1caf8ee99449e136d09a9e9cb7a176703d06adddca33edc41bdb71b41e88993327d1495bd7b8fbe9f320a8, 0xdf96006e49c2c0d9a4db1caf8ee99449e136d09a9e9cbd23f2de85d9cb581e83403452e116fa3bc965a4b7772ad1b8de8667ee387a2260e22977d27c154a202a87e138540c19420a8007259000e000006037a67c272c, 0x280e15735a42e006c0001b00dcb7a17672d7b638ef24e57c2c0f41a01a29708f2fe59a65239a4449e136d09a06e0a80bc07c2f6966a5a105cb893ddb9b86154a25c733ee188984e071d7bbe82a001c942704e000265f084e, 0x38805af303700007b6782e00007b6502a00006f8d81e00001b8e01b00001bb700d0000340f0060378eb405cc53030803000e5a01ba1767e4807a0d00d14b84b0881b055b18235bd02226bc2dbf9a843c0bb7e02a9c5beda3, 0x4e89ce1113e000037070e60008190265a1bc0004603c01838680c6bbb02700000dc202300000384b08e58d697c5bee146ee2c04313cb811881c00000384b08e58cb20cb5a01780f85dbaa12b7576dbd34a6a1189a0029, 0x13e6e0d1ca513630892140ed0c206b4797691485280000d294a3ec613e624a975ea9e35a3caeae2b1495b8b31840004dd6018b3562f8241660000f07303601b406e90e051c446c6c7bb0cb73d2ec5c31d45ef13e54aa78a5, 0x3607803070d004b5bee14110ea0636ec13e54aa78d6001b34630c6001b4b6891f23ce79016e0c963180007300c4b5bee1431a643860c20000187794725adf70a612c74a61b7b23bb96da0d08809da0374870d8ddede90a5, 0x6c0301e0e03bca392d6fb8530963a530dbd91ddc1c506b400887a47ec636ec1b427c28f548f33795b8c600006c0f41a28e2236377b78e7ed0163dc7c36828f54e2b133620dcd86388004de56f1546e000c5d1a46d000, 0xbea370df0a5000018170a528e4b70937dc298e94c36f1bec8c77db611013b406e922db18611892e4358dc5ef9e831881de452295659907001c1fc3e55e39c6f6576eec5bc7b2706e1f8cfb80ac52434ddf903001bfc698d3, 0xd8af1f830c213e624b9709c67d3c818ac1b9cdb8a4b3918956590a5001b76210dc00006c0f00628e4b70937dc281bc77e3a530dbd91ddc1bf06b406e90e0458440a53f680902107df2f1c7132dc7b7906d31067fd506bcbe, 0x20e350006dbc8041c0001e898c307100000c078069471104b5bee1409c1c31d0c213e5486b770d769ce9c42123be5ad80d60000180681e05c51c96e126fb85037e3a530dbc6fb2338e3bedb08809c1c34012cd8c2954b6c3, 0xc288090270f1ac0001700601a078a392d6fb8530963a530dbedb9c711013b406e90e1b18378a5d8fd84720ea65bc1bd6ec51ac351f826d8e1ce77bc4c6102940001e28e4b5be92c111b1b1ee3e1c5b13c8cddee36c08e8d4, 0x6fb85309782ee004b87a041a818c5ecdca208bc8f000d8db0ca38881a9dec720d4000078b1fb9bea41c0002e01a0180d81e055d459a680c74fc136a728e10d7b842ecc8573628129bfc3c710ea001a00ee8e200006c96b7d, 0xb6f6da0d08809da037487022db187516e20fd886a5ef1a80000f00d00c51c96e126fb853b170965a479396c6d878f5b78d41f83b431c489b944092140564baa75560f4e3500002e0540780d80601bb1b61e3dea2cd0a392d, 0xe2449e6e2b245f37e2bcea32457062940c58baa508d40004b70931e6433f49380028e4b70940e23b3e26eb1e6431495bd7923e0008ef96b60474006ed4464780001e00c51c528d625adf70a612c74a60e38ef6dec8ef6ddc, 0x3c0b80301b055a03748709b8a5bc2ec5e0dc26ae762e9240de97644722ff87d10f1de8bad56cad6d189c80003c0b80680628e2946b0ef25adf70a612c74a61b7b23bb96da0d08809da0374870d8c353b091e3473d08ff11, 0x13e091144be9cac386a0000360180f00d0540b8a388825adf70a04eea3a037487022d8e896612d8d6d877a986dec8c6f8a56683586a0c213e624a9172ee09c89c9a31c5c3f2a93ae792cd04255be429400421a704749d000, 0x3702230a04e0e1a03090a4751440d722f4e553fa7ec5e0c2900002a01a07b1eec63466e2528e2c7451c96e126fb851b76b46eeccce588622c2206a3f01d49b5390a48e0f1f9c939610290001da1c91c89c80000c26e52984, 0x3590b7d25a72f0a2734dacda899b0f4e49c6a00001a07b1d14725b849bee146ddad1bbb3339622027070d8d8f4dc1a314854990bf04e69b539336a271c3df0c51480000d80d03c018a3b6e6fa4b75a1cbbb8767631a3, 0xec247a7a478c586c26f0d40000780308825adf70a04e2a58eb09377667a03748701a97bfb16f12ddc187572a1a800006e3a25b849bee146eeccd9088809c54adc1cb0e035004a333933787162c1a80027ef6f66d4f5248e2, 0x24e0000f00d05c01aee63a667a0374916ec247a7a0e28f0720998ea62249e6f1c9aa36609f11e001bfd6593e00001956ab7ae849c00471bd83a80062c3613787100003c0340302ec744b70937dc28ddd999cbd01ba5908d4, 0x28e4b5bee1411184b6362c3a4389f493ad870b93914200001b1d333b71a037487022c720998ea62249ca11435e6b66cc0ea00006c03511b13addd44f82860000301e27d7bf63d98e92304263d4284000031c9361662892c7, 0x4e50b846800d1a22c46db0116001ce08d11a0001700d28e4b5be92cc29a2444612d8d8eb407b122c1c3748a56ddad1bb9cb10d6e2ee4622792caf90034be506fc93bc3984c520d423c3a8a1478e789b49d0a40000180f00d, 0xcb385461189309dc0842494e622fe7c211d40037fadf1a80000f0060e1a0319f4f14a0000300d03d9632c8370700cb1d6991496e8e4001c25845bee14161ad1bb88809c1c2f8e3bc7a68f0a989308423e782b0c822e10be9, 0x6c0f006c75a6452001c22df70a612cb02c09e34bbe01c08b6801118ec52f06de3d3762f4c1a83a8a49632749b8158649bc350000063924908f13a0018da6691e00007806e3ad3229000e12c23961bee1416022027070, 0x36074843c2106e0000363b135e167a001c22d2ef8188cb19662b2ad0565015baa5c58f503806b2830b1fafa7e2399033163a3421c4380000d1a235753e281be4594100006c0300d03c0b84437dae5d8a087091accb7d68ea, 0xb800eb406f4d12fe58cb2a454146f0c80000682a00c07817001c258472c659065ad01bdf16fa2201c5dcc298eb4007009cddc5869910c292dd08d1a89c87574dec85bb83615e138cc6118930840c8428a0c822e5d0a8, 0xf4ccb7a6001d680de9a25fcb1965dd064e1ceef2abbfe1fd6856782210000036ee1a80000687303c01800e1106edb603888c29848fd1c7d694d12fe58cb20cb1d68009d723a8bbae1c1932a903e1fc2596fa6158eff8008d, 0xdc48d81241567244d7859e8621eaf5318b156954a156e0f4a203d001df73263858e316b0144001bfc1e83d000e741e83d00001bc28300cd5eca0942001cd862d59a358b0a08001a81cc0301b0540340f709e0dd3786751, 0xcb36ef1deb40d622fa6946c7c58dfa3f595f2715d02b28822c006369845180001e054350170060ab6eeee06b1cc00708b4bbe06c140a5f6fb9632ce1be0dc2719b3639019ae442cdd20ac45af48ff033290c247240c45800, 0xa40c0333e9056aff164dbe1c68c4d78510f3b67a0c1f4f468a700000d6ef1d89af0b3d2ee001c22d2ef81884879632ceb46ee219a708a4be21ce48ab2840f57008b0e021c0001e00c7252fb26360492ee001c22d2ef8658, 0x3c007088376db01c44614d694d12f832c779632ce15184234a776220662948a820c8148180667d2cd815f36edf36e2d88d00006c3981e00c007088376db01c44615c29ad29a25f0658ef09658cb3d3384f06e9bc30c4908, 0x207dc14127229c54c926602924ad7a14e0000180f6f1e0d8cfb814e2a626a7a4ba66c570a98000540180681ede3c1b19f705258ebb1764095b2401cfec38726b8d12975b1e7a1530001183981e05401b1af3329c00017006, 0x38472c65907101dbadbabb6d001c0007342084100003c01b1d63dc76bd1ef16dd8fb7c644fe64c724ac000de5574a980005c0340301ec75bc7836330658ef61e3d0038441bb6d80e2230a6123f4dbc966b4a6897f2c659, 0xcb27245594236062000838bb94d2f89cb72585edd5db49804da854638815ef301300001b891b0156724c409af0b3d121801c258475a03d0e0b8035c2c0562081c36d3f54d203e1438edbda708bea91562957bac03141c000, 0x3f4dbc9625f29c54c37958d920e0710380000a80f006c75bc783633ec5d9000e1106edb603eb4a69771a5df0c29848fd36f4be0cb1de58cb3b2401cfec38724559240275c68913ed8f32e7a0c566cf54330380000bb5a658, 0xc7623761e3d0038441bb6db49853091fa6de71f5a5344bf9632cf62de3d9383633071720021c80c8524b770b9fc38855b36817cd40200003c0a803762ec9bc400e1106edb603eb4a69771a5df00658ecb1ec3c7a2230a612, 0xc29848fd36f38e97c1963b11b8f761963009d3384908821c1ae4204e9b8eb860381c40f4020000038441bb6d80fad29a5dc6977c30a34ec247e9b7a5f0658ee7f1c927404e892c707a0000f149256bd01c00005407803032, 0x3f4dbd2fe58cb2c98609c99fdc3bb221b57fd8b864fd9bddcf8495cf0bc181eac41040004dc9a8be3141e80003c01800e116db853091fa6de97ca4e6064c7241c000036078398060038441bb6db4901f5a534bb8d2ef8088, 0xa69771a7003c384b1bfdaf7157e5b3b4bba0d72e986b4bf9632c85564c208609c9346764ef88de0dbc7a6ac4e99c31ddabf7d3dcc1e95c07a0000301ee1222fa4bd7098234006eb1e822c0002a0e607803001c22db70a612, 0xc80003981e00dc1ba6f0cea2cb41b801c22db6d237fc29848fd1c7259ad29a25fcb19674cdc8b616bddd06471ecc787655e1e1900002a03c06c398d400c0cb1d8370081c170001c22db6d2614c247e9b78e65e80e203eb4, 0x5c0bd2d7803c38e281c03db916c0321c8774fbb160a8e1cfa6171a310e0100001e01a0c80207006e00708b6db48dfc735afd694d30a6123f4dbd7a003c38e2a0388838e4b12fe58cb3722d8064391e7f19b36e789b546b99, 0x8aa0a3aa0e200051c96eb43961930e38a2cb6bdae37fbf42340014725a4b30a689006a9fd4dfac26d886e864000d89b3e1c07a0000680603c007088376db853091fa6de71e0392cd694d12f832c779632cda46fe010380e6, 0xdf1e8a100005c07bd3f6f1543069113a00006c0f00605c2d6e861b10d770540c1e2a3d188decba22003106f1f9c3f6fb2d253c27199038de4200001b00d2facc61f1e8003891b02482ace4824d8658e7a52218b15e2977d, 0x8d1d34a11420002660f1580000780314725b849bee146ddad2f8b7710d1a837af4bf42d6ee34b6b97401e92cc90200317141f11a196942e13bc4a700000c078a392dc24df70a36ed6872dbb886259b184dec327515a352ad, 0xc247e9b7e3b32fba57a5fa68e508a100003607803658cb251db712dd697c70937dc28ddf0d93c10cbd2fd0b5bb8d2dae5d007a97c965a311b7cb240e22111a837bde0aa7f2ad94e9acd5d88e0897c240df1e78c0563a9d72, 0x36a01231032691845b6c07bb8d2ef83e9e6bdf7be336570b10d81342338727086429a538006db29a53400006008007088376db01c19348149ad29a462c29848fd36f4be21ca13269fc7244380003c00708b6d80ed2052614, 0xc0a80f032003ad01bd34bb81ad700048c5845b6c076977c12fe58cb221f87764368afddd572e185383315c5704d08cc87ede2ad0df6c9c2c80a688700006c0682a00c07bb2762e13c181ba5f003ad29a658cb3c39dd2bf, 0x268466708b00000a81701b03c1cc6a0066918ec00e116fb850447541822a309658e1dd91102044735cbc7d23cb3ac5b70b06ed762ee46238e3f06bb4e2797ca303d2a24ee89d4a537c15435ec390f3b0180b00000340d873, 0x6b97401e8b0284420098870000a80f07300c0c8023480038441bb6d80e2935a534bb9851a734b259848fd36f5c097c438c164dba6d188d32e1ae315f038f8ef2c659e1dd905814e57eeeb8678531004c3315cbd93d1fb311, 0x6b9affbadd09ddef09a3f42ca000a062c93253800006eeaa95f493a000018e406697a2c000006064b8002001c220ddb6c076902935a5348c5771a5df0c28d38446123f4dbce392c4bf8ef2c65910e305936e9b46bd046dfa, 0x94bdf7baab29353c4013a80040000d8061368a252801c2253bb98b3efbdd55949a9e2009d40b30005384dcee166a4c5980000c26e52df0003845b6e14c247e9b7a5f150307aa71564d264a76e9249da3bfaf4450656fd45d, 0xc76b8043e3d3462cc9202410e0000d80606e97c00eb4a680cb2c659bb80123106b10e2c09d63bc22db603e1469cd2da40a45c18f4ed1a33b25944dca5be08a059af33545c156cf1ad4ea05980000ddcdf48022e00000d806, 0x696d72e803d1484b2d188dc76268d18878c4220e3a5fcb196415abf7a9c388402b0000180f0040038441bb6d80e0c9a40a4d694d2ee34bbe1853091fa6de97f1d9c964c65c121a30262cc00124be00907163d04800003032, 0xc77e144d1a310e01000e1106edb603b48149ad29a462bb8d2f0a34e111848fd36f38e4b12fe58cb368d7a3de11b7e9ae5d007a0ae2b0fc211e3d1002b0000181beb40034d308b6d064011a4614c247e9b7af4bf501eee34e, 0x526c8499ca59dd4270f91934ee504100003c018598040038441bb6d80e0c9a40a4c29848fd36fd694d12fe3b9fd8d33061c1040f4000b3008007088376db01c19348149ad29a63b3460ac01838dd38704103800007815032, 0x3f4dbce392c4bf9632c83ddd2014a15a3105c3bb21b411b8711cbbaec4efc255ec5f89cb8cf8207a0001501e036018a3b6e6fa4b75a1cbc25851bbe1b8c44f12f8b5be57736370eec88110dabfec5c26f7f065893aa736c3, 0x384603888c284b309197dd2bd1ef06f1ac560b60820948bd36cf1506fcc9d4bb21000006806104a4a1a882001bb51d0820000a81707301a0180f03816621c02001c220ddb6c07064d20526b4a6918aee34bc28d3844612, 0xc22db603ddcc28d389613ab477e45493a00006c030040038441bb6d80e0c9a40a4c29848fd36f4bfad32c659a6821c1c03dc7b8eced1e194b771a5df01667644da28210c9979b4e11ae2ad7cd0658c3a8213a0000180681e, 0xf1c9c90b04a0560f40001b00c078438040038441bb6d80e0c9a40a4d694d2315dc6977c30a34e111848fd36f38e97f1de58cb22cc1c03dc7a768f09d994a26d1410827587032122c697b25f31107000000eb406f4d002462, 0x717bfb1764de38ef639b810e007088376db01da40a4111853091fa6de4b12fcfedd2f781586f1050d4252720560000f00601a0a8020320717bfb1764de38ef638870038441bb6d80e2230a12c3f584801bde0de20b87c35, 0xc25851bbe1b8c44f12f8b5be4218526c671421c32321ec886e7ef623926c2f7d120c80001501e00d9632ca5fbe4e283270eec886ddd762bd97bd88b2624ebce7e94326621c004fee2449c5db0e0c80001501e00c03402032, 0x25bad0e5e12c28ddf0dc6227897c430a40c98731a0879fcb80e4b260c80000f006cb1964a3b6e6fa4b75a1cbc25851bbe1b8c44f12f8b5be421852088d8d8d0914febd849d888870000a80f006cb1964a3b6e6fa4b75a1cb, 0xdd37cb631c9e2438af7887ec5d903200003c0180694725b849bee146ddad0e5b7716b771a5e1b8c44f0432f4bf4d72e825f1484b0446c65c04faf7fa27bd6637886f623c1a1ac65ba22fd39263fa821c0001e00c51db737d, 0xd06d5409800d6800419611c760ddb6a5fa684b203e14bb8d39a5df0008d22310383700f70e02b02621c54df97141900200069168cab86410e0000302a03c51dbe8a46dc4b709614d6872dbb8b5bb8d2f0dc6227823432197, 0x2061bca983d00185ed75cf07000002623d66e4710003d00dcc9612db9e0c85bdab06e0000361128f73faecd306400308947ce1d83595f0bbba7341b5b05600002623d66e4710003f53a01b6b73c2368ee7e7016facad0ddd, 0x47200f6d680722aa193634399c3ddfd450dfe9bb1749207571740c20c833897c0c1e2697ce6c38aa21c0001eb5e2efacc4d0c80000f00600988f59b91c4000f6d6c7b46e11c2dfac1cd71b15fe25a2227b0b75c17bdef6f1, 0x11168f4038ab8c2fc2abde0de3584140e0945b136a8317e0006a006db5a02ad8bff23dc4cc4e8166a585f80003c3500340c89be70484e8166a585f800de48b0598001a80b81507301a0780334825b8484420a70a85bc7652, 0x4e69cbb80e20000786a006111e3f6d6801842fed78e20aa42206791ee2662740b352c2fc000d400c09c487969d02cd4b1080000780300d25b84a7b0887bc1bc318d610503825027f2c8be728e20000780300d1844b7094f6, 0x160fa4580000aa321e392700007803003d01c26a2f065f9d34a31220003501702a00c0340f003b46e16fd3476904b7094f6414e1329239e1685aa76dad00e444399700a2fc81f09a8bc197e74d28db0cb18a723dd996cd1b, 0xc419495fa39a9c00f402a8d680c896b6d1113db0900aa680f5bb8b7bb82d47163d245bc7a4903e0c54c6106ff5a2c1931cc5d111c788b00018ef1e9a387725eae26d1e32a39c8f10000780363d8c5770cbbde24e1ad99c2e, 0xca40dc1c0b0f0a268d1da370a8e785abf551ad096921b9e0cb4cdbbacf6904c37c2561542911b1c400002623d66e4710003f53a02d1b85161692d936dc239c3595ddd06d54580001a80b81500601a07802623d6685bc7b91, 0x680ddc4400a13429d21a17550ccead9089d0ee8ac7918a4a86f61e77f13b188fbce893805380000c3500f5a400a223c7803db5a00916f120654c6106f24f56c844e8819e447880005c3501500603c01311eb372388001eda, 0xaaf78378fc105c3ddff648811208f0b60700001702a03c06c6a00600988f59b91c4000f6d54e42d9491c837b46e15c220a0702c0d1f851c5847094d46db6935a534b76d22fd34707a21c78e3e00b771a735c6977434008d, 0x1a6efc5380000c07801e80722aa27f63410e0006a02e0e60a80f00600988f59b91c4000f6d6b4a9d9490b239f1fe381bda370ae110503816068c4d7851c58470900aa69351b6888b77772fd5a4690d1da703d10e3c4b18a7, 0xe995157e1581e8810580000e64b67b088c1d693c3e55e17b6853ec3f0b294580a70000181701b0540340f12d9ec223075a432e0142abde0de20b87b34094881390bfee02c00001e00c1cfc3e559bc65c2ac567bc1bc7e082, 0x71b695408732e29d99bbabd8c4663f8f1607dcdf4e197ca85499b4abd159df8c3e3229c0002a03c01988803d0156ed1b85b48014cb92d9ec22385eda2102c3b1103ec83085fcbe819e14717911600037f9ec1c40000301b, 0x709839bb8b5696d2046c62070aa199d5b7757b188cbea088131a321658016848050000b80f02a01a3503980600988f59b91c4000c1bda3d00e15c260eb480c896cf6d694d1bb8b5bb8d2c5bb4811b7e9a3c620148e41eabf, 0x70ae13075a4d00e47b22203688131a7622b065c2a9227bc1285806f4dac221eb8aeb8a0c5f800db66585800005c06c0301e4720dc026b3c46e4710003b46e16d203d14f8f76d1a394a26c1912d9ec2df5a534bb8764ed680, 0xb65acaeee836aa0140002e03601802623d66e471000306f68dc23854720e36d680551ad2d260e0640f4968889ed4d1bb8b7bb91885ab4869623453e3d346784ec80517f2f988de9bd8ee80280005406c0f00601b29401da3, 0xba5351a708800bc3ad25bb0158481c6da550c4663cbe1e9e3fc73bb37c79cea11934f103879b7e9821e2386ff5bd24cbbd28c1dc17404c0d6694613f525e2c01900000988f59b91c4000fd4e8006f68dc28056db84419670, 0xea2cd32ac6f07a0000f080db5a00313ded81c501b86b0ab1a2356641f03731f1637e80f44e83d001b762583d001bac7b0370000a86a01b00c0341701e00988f59b91c4004c01fa90564b4965a370b7e9b16b4a69771a5b5c, 0xc0340d82e009acf11b91c4000fd482b25b84b5a4d46ef4d00992cb46e16d24620657b2ee34bbd2017872a8e1f8d7a8b34caaa0a3786b0001180f00601a06c17462bd8d8aee5bb007a01c8aa810e65c1e86fe1f1ab1a8aa, 0xd6788dc8e20d6800fd482b25b4d00992cb46e16d2462bf4d89ae6129a8ddeee5bb0140e36d2a800bc384434b69d740195e9bd97444003dc7a6e0d19d91361ac37862d81af78a0371f11b59689d16d8ce93a828de01400046, 0x4e08f0d1a46b618e9790377760e0006ff2620dc00636cbe0c80071ce37b3f7774c026eed1c82b001bfcb0013001a66d800a001ea4ab68371698002800009acf11b91c4000fd48130564b402c070080000d80603c1cc17004, 0x11a00366c0d10e000152f5440814fabc10d60001500603c1cc1712d80ed2b0bb5002e0a402ee9238011c80c0700e2ef73400158e97902bde3d2783032c660e1dfa754968f01e80005c0a8030d4dd24b48e2cd80e05f0ba39, 0xba57b80b368ba21afc7f8e057d8b78f06ec98cf8788df5a29fb8087344014006db33a29c0002a01a0b80301e1a806c02390b75ba460372c4396358dd8cb224fc7f8e057d8bb270ff5bdc1f31a2e1621d1c924234eee7f1e1, 0x13c0a740106bcad401e800008e406c92ebf6e0c0b000008e4002e11003acf1039100a0000302a01a0b80f0047203004992dc2e05e0391c6e5884d8e586f596758b75bb16eaed897694d4014b8900a0f6fdda54c158da0116, 0x907840780001f9fc07800c22011c80c06a0d3eeddf36eadef59659b7396339541cebf473be62ba17473eb55cff8140534513c00002390181884d8e586f5966ed3756a176c4680002d01c0be17008e4060380707686fbfb3, 0xbf6d76d2b9002d85e038056c005efb8c0c22234ac89ebb4deedd348bb6d2af86b2ce55073afd1cc59f407dd0d07ea774b7ac5f749a011c1277b6e88960d7e3fc702bec5bc7b2706e1f8cfd6f707cc64f8588747268a5dbbb, 0x905dd7906beb58f4dc1a37b3bee17474160cbfb82e816e04d3827c35a2dc0001e00c03402390ec464e4ca354f35ce88f7816e0037fad31600000681e00c5d741fa9f1e0acc0ef186a1200000d05c0180f0d405406c0203d, 0x1818444695913d769bddbabb6de9a562fba57408e09301e1205b86bc0803c0000d0360a80f00605c011c8016c2f01c0283dbf6d81ae817bee3030888d2b227aed37bb7576da55d0d07ea774b7ac5f7484911c59a24cbaf82, 0x1e4fa060f541ae3f1931765c0214b63dd13c0000d8063c20dc1e800c08029a28160000140239018005b08e1702f01c1edfb6c0d76fb88d2b227aed37acc203f2c6b1bb112807800008e400b61780e0141edfb6c0d740bdf7, 0xc2f76da8683f53ba41eb40180016ed37a02e24c1589e7777b51cf0b206f984f0000540780300472003f1000180f8472c6596eb6e80be1722d76da8683f520af78f06ab9e3bb1764e1fe3da46e96957c00288db6e30049844, 0x37068f03c74160cbc122f1027bed3827c35a0900001e00c26c0239001f88000c07c239632cb75bb6d2add005c2e235668c0de3d27832e8ab8538124f76160bc120001a80b80301e008e4007e2000301f08e58cb2dd6dd116, 0x13c0900000472003f10001c2f01f08e58cb2dd6edb5069574341fa9ba56e80b0242aa0900002a03c0181700472003f1000180f8472c6596eb76da56176a174ae8683f5205add346dd24588e2cd02e302d283d13c5dc35e3d, 0x10e0c15d0850cc2dec2fa3810f3df2714e2a3461fe3d16e0000091c59be6552a96e27022bceb7d70f90e2ce516e0000239001f88000817c2f01f08e58cb2dd6edb50052d288e0c0ba17488b683f52091aa5d168a1af4cbfd, 0x10ac2c5b800dfe7345f8001a80b81500603c011c800fc400040be1780f8472c6596eb76da8029180016ed37ab6f6eab1b8b6817b5aa6e907a9edaeb4a11a47049f8e056eefb16f147231fb2571e0dc2c81f0fab8430ce19b, 0x186efd3aa4b4782dc000d405c0188e407c228e5383bb4786981b8c30000a80d806008e4007e2000301f08e58cb2dd6dd6e902f85eedb50052092b1a7b238b346003d16e5dd10205c7a6e0ed1a394a26de0b130b4c9a0c8bf, 0xee066c6e0000363500f006dd247203e17e99c26f7d45777c19788c7d8b53c6e0000540180f07305c011c800fc4000603e11cb1965badbadd205f0bddb6a00a6db824ac6e2c60005bb4de88e0b7b92bc815ef1e93c1819633, 0xe04593d801c23c2719d5cec45bab88e2ee09f878ec409aae8429661e2001e43f1ea9d78d1bd42483c40001e00dc2778f624f666ca9bc82183880002a00c0341701e0e09efc7f8e1b9d8b78f642ddc1b87d5c215eb5e4633, 0x16f8e88b699b921c06e2051e3c1b78f4dd8ab13a65efe181371ecdc046ab55a11fe23c4a7b84d00001800e1109a3d271cdc04627dfd84d000ae8428662cd54b88ca518b5ec7a0000038476204d574214b304d0000180f00d, 0x77e6713aa4b51a21c182ba10a19846fcf9510c12e88d00001b1ec0b11bc4446800c5d190468000540780d87300c011c800fc4000603e11cb1965badbadd205f0bddb6a00a4125634f76ddc58c000b769bd34a11a47166893, 0xde3d2783032c67c044683877e9d525a3c070000150d40e60b80681e00c011c800fc4000603e11cb1965badba02f85c15ef1e0d8cfc7f8eec5d93878acee16dc02ddb6a176ab8ee90529edc034a126d201e89eab8eed1cf0b, 0xb6f6e812563716d7460005bb4de88e6e9071759a05c9c74bc815ef1e93c1819633186efd3aa4b4780e00002a00c0783982e008e4007e2000301f08e58cb2dd6dd6e9bb6092b1b8023805f0b8c068c1340563a5e4d1415e07]
private def sub_c_0_7 : List Nat := [0xc243980c03909b1d04f0c747894cd189e001bfc4f09e0019437222dc2385f0b40745cbc13abbf13c0008e6eec7bb0c1b84d77631c46800de4edc268000540180f07305c011c800fc400040be1780f8472c6596eb76da8029, 0xc0780239001f88000acd071a0203e11cb1965badbabb6092b1b8002f85da8029b6e016ed38ab63d75a408dd329ef84e33ec427861d71e1640cce19b1c5b5fe7bf116e0038e71bde3c1b19ecaec5d93a491c02f8eb67eee, 0x2ee88102e3d370768d1ca578216a0c88504738c788240003980c04d1e20000f01b1a80180239001f88000c07c239632cb75b7576c1256370005f0bb500536dc02dda7140e2d8f5d6904705bf06de3d33c5bbb09a31c5b800, 0x6f4091b3dd2d0cd76b1e13bace2fd8fa9681ba6e4af2057bc7a4f060658cc61bbf4ea92d1e0050000a80300472003f1000102f85e03e11cb1965baddb6a00a6db805bb4e2add11c59a30049824ac6e013d838d016c7ae8b7, 0xb7400759e2072251f4ce70d6577bb05f0d38cfadc97825d77f1d0c06df6ada81576b6c43873bb43c7bc07824000ce28380f0000a80301e0e60b80239018001407db7c4196000e59c2385c0bc07238dd6dd5db694d4014dda, 0xc22312dd001d67881c8947d339c3595deec17c34e33eb725e31d0c06df6adbe5df6a0d69880d925ce05c1e08f1e09151838eea88963093e0cbd4678e5918090006f24d824c006f239c0e0000061a80a80239000adbb088c4, 0xec1acf105bad64e0dc0e3a6dee46f85dfbbd822d5e9c620d69a835b6bcdf19f5fc2af6e47f178048880f700fe89dbfd3f11f6887a814336081684783816f073a72a3371e727480500144ea978516e0000301e008e4002b6e, 0xcb6495a5699bb05bc6caf2d07ea47a00004801060007c293d97134f6e5352f28d90000172c0c400001f090c000001f08824000014008070000120d0050000100280400001815390180015b761128e004620d9ce001c97699, 0xe300121c82f16db2ddd7ec17607a0f6d38ddc0bb4c10cd2ef73111fc418000040558630ccc71fc000038240080a8600f4c293dba5375694deedb0d9bdda651f2f2b943d8000071880900202a1803bdc961702f01c8e5b6, 0x663bc46b74c82046c0002400e3000234ac28d6a038efbb96fadbb772597e48538dbf56919cb47b7b7271d10a00030012007008d2a038ef6b5852ee5beb6eddef692cbf3759c6b57b486019cdbd2140000364521000062004, 0xed2a038ef6b5852ee5beb6eddef6e993f9726d85bdd3a47b4fe0323e0000302e01a06c0f63ad32293088886fb850277510e04b30938f7dc2959691b6638f59a615ee03088f00003c06c0338fc22df70a12c11184996f06, 0xbb96fadbb77bda2d71d33ed9277ededf5e9d37f326af242000600240540100300703cd2a038ef6b5852ee5beb6eddef6af560a47f1d33e3bf6f6faf4e67336651a279be05b01f6f2361a3198160001a2a406800030012004, 0x4b60580002400801c6002a036d2a038ef6b5852ee5beb6eddef68b51104b1103676d37e9a938db4605890e99b936c08fdbd0e07d48f5023d4790f7122bea4757bc0e02c0019c50c2440006002400e0101534a80e3bdad614, 0x65a8832abbfe1fd685678223e000120070080780301b0540b839b4a80e3bdad709c67d243475a4aa96ddf91d0000101200703c0180d82a0e60b9a56146b501c77ddcb7d6dc85016e6ab1383709c67d243475a4aa89ddfdf5, 0x6ee2d6f6816bdc4747f28ae1647f84f49207d69dfa92243a66e4dbd14a058000070480100f40718422077e3a67d6f6e5168242000120070080b9a54071ded688e91f5229543411d0001cc0301b0540340f706e9bc33a8fa6, 0x2d64bc98a526b24e097800e4b21098800e4b23c9780083407c1012e5c230497000835dd40f820f8dd1570e441500fe50c9fed04b8006f5f331609680004801c6002e03c0180d82a0e60340234a6b501f0a0ef111772df5b7, 0x7961fc974582627c44a8ebb6f78708e1222cddafde17716dfad092e000259e6f1425af2c2d07f52fd4f85c58e887c5140ebc22ddafd91c25fc1ec2f3e45db3d9e2912620022c297e17cb396f2fe8fd08d9f261cfd9cf9d49, 0x16dc1f9f70c5719cfa6f061160fbbfccca7272460d468bf8b0970007edcd9e68b6edfceb9abf49364601f4cb2633545403e001b3498931001b499ebf663fcd9e6931000020058968348211389d34ef379b0c5e28a5c96ed0, 0x83472460c5f9aac689d707e59cbfa3f720966cf935e122d6f5a475d3b93fc9e000e8012c25800e17cf898ecfdbfd1c26239e11d8ef170ec6b787878f22740036ebb326200385808016259c941a25cfdb9af36edea2de6f2f, 0x93850273515defc2c4b39219bcfb67ecae8f2ed48f08e18b9f1ab11e6778bb80943456dc66800835c55e5ed0e17c1c1ff2de5fd1e4dc8e19a515815e321f7848b5bd2d491066800e4a334668008353564e31a16c4f80070b, 0x1002c4b392835ef89e13ec7145466942e0fcb396f2fe8ea45e028b91dc8c66084bc6c0887de122da0ede96af53a65250cc001c2f9f6cfd95b7fa3a91197c23865e2c6a25399db7ee0688a1000efb06bdf7a4cc802c0413c, 0xe5fd1ced1b30826ec208006edbdfbef39e163356c8b637ab1f683cb6ca16887d22f0a268d1a43ac0ade2aeb793e0ff9f6cf5229c19e03f0006c3160a88b35814990f001bdfbed2ac58976b2c9b527e8ab00cd001df73270b, 0xc343300072fe8e12e470e7bc2aa48b5bd27800308b76238b378580b835b41e5b1a6ca168a05fb710104de9d472926e756bf7d890d49ec3930b8763f07b0a81f9f22e691d7767a3c5221040011c59bc2e37459c6aa4f844ea, 0x6ed7ed6691c32baf0f8c9f4513b96caf3280a9666707ee44bc66000defdf73273901002dc941a199d4f9b0c5e29dd308e126ecb348e61780edf81f9c95e66a86084116d26d2ea43279c1f9f131285b7c265e269eccaa20db, 0x25e0015c6cf79a498509b0c582a1fb77324c003758a11420036692624c0033277d2b8507df63825c89c4e9a78b44b8007a4939398a012e00002005c1a25dce73277ddee3310422713a69e2d753e29dd3683cb52f845b285a, 0x13a69c9f2da2620004ea41ed8f34a07360504f8002b87ec0fb9b76fefef37dc46887f8f498800e49b3c4b3928344b95c126e6c3178a3f644e274d3ada943da092140adb387089456ed78d66e1780e4bcfca5025e0036d986, 0x37d9ccd34871980033275d9fb8f5a441aefb39b162a5280adf13ef7d95b3ca29be37a751ca49b255b6b9d45d3af4f7a9ae7ec35c620f62e125140075d7b11bb9b655a7a918a280041089c4e9a793fb014b93e001b3d5c131, 0x8349779d5ceb7a90f4c8252d415498800defce79d73c93e4bc0009672506805808199c936792f392bccd50c1263ce73277ddee680ae6279cdd469cf6356ea97165b7bc245adef5d9fa4f8a28f016ce524d92ae75176a253d, 0x9cd5138e539ec650339de190e6dfa621f963d8b78f64e0dc3c798f3001b2b67f0be8eec148f07e11c3026635531ccf1d770b8e688a3800e750692ec2ce47c936c726e37c2f95f1c525cb0259b21084c48b5e120ac40a2800, 0xb6f21cdb74ce93d8826571530c831d311059a43af8f3001bb41602c001b3c4b42cefb9920d0c1392e4879f0be8eec11cf07e11c302670e2758d7a6a98e1f17f8363a22971c79800d95b3c4b42cefb9920d1c9724680ae627, 0x930554005b7c74458fe5c8bc2e4f4e2e76225540041a5e66ab9cef727ddf7321c912ce48780b672926c9573ad7e9761614528e3ccae1be9cd1755b8f300025a1677dcc9068e4b92d9fb287994734057313ce6a89c73b1b10, 0x12d0b3bee64392e4add6c1d80fb0a2ecf28e680ae6279cd5115bf63b6e555ec783ee9844e5b76312b370bc4c486dcc5353d944a88a2800dd629853000d82fb35fec0834305799c937d177a9955b9d6f4ea2439fb1a095ec7, 0x93f8e35cf14ee984709376c2f01db9955e49c9b8df0be39cb39684b3656dc421136a176825800defdf732739834304d52f3392e4add1472b86267344c9a450174f490982f56b1552aa0036ec492aa0020d2f3355ce77b93e, 0x79b8e04ec9bb0d845bb2cdc7c3821f84b00025879e2c280e49fb09d34e3af08b7659b01cc40281a4d295c028001db3b9bf61e60020d1aa5e7ce77b92f0967492ec9f09600079c1a5e66ab9cef727d991c95ba12d0b0a2c9b, 0x34ef356d0c5adb284a280012ce4b088d26ecae203f24e3639f85f1ce5ea2dfb20844e274d3bcd5b43178a4a125aa5fb411396839c0071630e44c0061186cddb0bc076a0cc86900012d068e49aa18212c79940051ceb9b76f, 0x473d33c2d622cc00385ef7efb9939cfbec705204249c254a466af2fea9c1e2673e1fa594006eb1fa3f4006f7efb9939cf37ee9eefdf638e7b4a91389d34f168b000012ce4873945e6c49b9271be17c7145f2f2aa001fb09d, 0x3e276a4fa289dc7dd6ce2ca45b1e2a96ae59d1cd96d82ba0978edc80320640070be0fc739f74cd9f5a51c96a00058203acde17bdf9cdba2cbd4c62f14898230b309d3f25940077dcc821066a9116c6f563f2f90e43e9171c, 0x96e4add1552c1845bb40759a348976f7efb990b2be4033efb1c148939457d242ca54e50951409aa44c8c754e8e3f64df078e5b08df3d89dc5094f019001c2f7bf7dcc9ce7a98c5e28504b320844e274d398832aa5e43ebc, 0x258b0612c22ddb0bb7eb42b35c9166b8fc2dc5f243417ef13e28096003bee64f7d8e0a449c2b73541280012ce4a0d0ccb7412caae64efbbdcb06116ecb340cf3ae6defb1c14893926ca0118f45596b02930320020d096, 0xd8f6862aec366e0d2e3b8bbf7694373c8eb7f2ade8375760940041a12c0978a0c5e6dd4cb00d2c22dda03e1759b84b7bf7de723356c8b637ab1de590fa450b0d1a43f0a26832d60530adf1d455d6f27c2580b665789a784b, 0x18ba41113001bb816037532eec66000d6105c25800834258b0612c22ddb0bb7e80eb377bf7dcc9ce5c90d204bd4f9b0c5e2812d0422713a69cc419552ef2e43ebc3e22d0ed49f4513b8328583eeb6552e2c53154e9163a, 0xc2edf832a98c7568603b50bc647166ef7efb9939ca0844e274d398829012fa9f3618bc50caa97797af0f89da0b127d144ee3eeb6552e2caa7489816c72ef157618cce7ff2889fa17e21b2b45bd5601e413026000e6c3c879, 0x2341b036000efb990a204b18befa4e4d52341b02580078c36036000defdf466d60e75e8a4d84b0000204b160c22dda0391c59bdf732140c592731c2c7ea7cd862f14a440fcd1f85e48680ae6279be0b3ae83f001068b0612, 0x37b8e3c1f14ee810708e12c2f01f9218966f34aedad75add2413000efa259c941a2c18470937659b85e03825bb76e85035001178c32a98c358e9bd02607e12fc286ce6c314668b637ab1c87d2204a003bee64f7d8e24e4d5, 0x1dd308f53defce436673899458c48dbdbe1b0006eb1dc1b00000bbc40220d0c15e67244b392c24b348e6171a490dbf34fc340fdbd2e71c11a31e9b893012c00724e364f38e03f00002ef16f7e724fbbee6412ce4a0d0b6, 0x725d4fba611c24b348e61780e34921b7e69f86af1b7a6400ff6791a0d89d58d041312add144a23a9b0e7503f001068129aadeebcf9c93e937afc953948bb844040c1393df7323cb08216392189aafb3e690604ea10dcb841, 0x87289fc860a706b551291e160980041a04b52f08b7680f85f096f75e7ce4d513e182727323920160203282672926d9bbecbb612c6283f0100037bc1a04abcf9c9aa27c724608080ca099ca49b7d84a805de225fdf732096, 0x980104006f25540fc007300440880039d0440880039212d069799aa25f52edd0d21085a7096116ed85dbf2cddefce760bec4ba90e160655318ead0dc7716098c4f0b28fcf948f07e5e09800714ea64720d1aa5e71326908c, 0xd6fae1ebc870ca1614c337c75686e3b8bbf76943701f8bb55ced06065608b91f2436dc2dd29b203e0020d54bc22dd966f7dcc9ce5c9147144571516c39be088005fb03e0894b4eee393a94f71be998f41f84165607c006cd, 0x7b917e4d865530cdf1d5a1b8ee2efdda5e5051cd0189c4f34a9c82c5d2cebe4cb14cc0200039212d06812af33544bf7bf3927d52c045ba1a4210b4e12c22ddb0bb7e80e471668c1393df732753e28099fa49b93e2d8deac7, 0x1025a0d09d79bcd80f9c91820a00f8000102584ebcd18bcda0d1a75b4e495c1459438461b11a6ed78f0bc076a007c0009672506b9ce64efbbdc129c95e66a86092f27d52f08e126ed85e03b7e0116e86908403fefb1c4d5, 0xe75cdbb7bcdc719cc110250a22a2dd49c016503bf91a93778c8c33facbb6949fa2ac0088003f6edfcdb1c7359ab270d862c1e60940076fe6dce84b41a3926a860d86937451ee611c250dbd194f0caddaf15d2c2ed3c11000, 0x18a69d6d39228b4dc738220000204b392835b3d5c01f7ec08b9af3ae6ddbf85f47c708e783f0ce9bc1b8482604a1445449c281dfeb9c9b23007c00096e6cf37b7c1a392306c30f37b90d89d02600025804392571069fb735, 0xe1fc3bb222aec5c256f4cb1834e624022ec6088006f2912088005f0e47c936c71be57c70578196b407c0072e08e0640041a0320200ff24e4dc6f9470be7dc739673fe5fd0545822010000111c91820a01100012cfd84ebcd, 0x66259c941a7ec07f67ab81429561b35a79bc2eb6df5e977d062c054b790fa2f07eddd45dfe551a608bd6bbe5bb32d799aa5ca1314c63ab8e094e925d4cf4b811000dba0941280018b2845611275d2e426025001b3c50eca, 0xe37db8135f3be5d2d2ba59ee00980070b2b9c738decad9fc1f7bf7dcc9ce6f809686cd69880a1e6fdd2fadf47b1eed2d9ef3dcefc129c0aaa098006db04a0940062ed97b3b6e71e454341dde4cc83b8771ee204a000045f0, 0xe737cef9116e96d6f41dc7f520a1493bf64034eb8fadec5c3fa602c0500004ca1b3db06016000b8f73b85f1ce37b3fb770777ddc37a1b7f4d21ddfb20c3ee4dca5c85a3b26058b7ef046062c9b8b6fb24c028001c2cd071c, 0xa97eefdf42ca3419414000e39c6fb7707defce5c95f00676e84b41ae16680ae0260510d9ad310e6fdd2a5df5be9eefdf516859468329695318e99f5c7b735c7b17095bde99df826001c1fc3e55e39c6f656cfeddbdfbee64, 0x12d7cef91236b695f87b20f5b5c779f62e12104005f006773bd483fbe77c9ade8307e0038e71bdefdf73273912d06a1b466e6fdd2a5e30f77efa2dd22371b1e2bbd50300fc006f7e737c04b41ac744594c5f24ab0db9bf74, 0xb904384a3911b671813000e39c6f67a91e0f7c019b9205171c1ff7034068b86028001c738decf473c3b7bf39be00cc4b39283571c1f8414ab0d9ad737ee952efadf4f77ef99f42ca34a603283f001db94971ce37b3f775f0, 0xa977d6fa291db1c980ff42e83eefdf71decf0b29516b0518e99f5cec60b2293562f0a07c0077d531720168652bb56414000be00cc4b392e0fc738471bd9fb2813291473c381415c977b7f86635e67c3fb81a2b6f71f1d298, 0xe7b8461b376be77c80c923c2f01c8b74b6b7c73b73a56e771c9b28ebb5b3eb8a8d0a1d8a5a74c4e00b01170f03200366bad044000045f0066259c941a045ce7beef704dcb3a2f3fe5bcbc0ce4386d199ad70be8f9139bf74, 0xd79af7d1628a3682c5e05a8e60b4002dde79ce8165f8524a31a7ad6b90cf964d1d0580036ecb7058003657640b620105d026ca7d6fe5fe31e0a0004cb93646013000e8bcbf21a8be160880073ce74e4af8033b7425b9cef7, 0x6aeb6e5c62a5ac9859f2c9abf3076182c000d942d20b0500037d586e39c6f678a1ce7cd79b76fb9d16f65392b8fdb9476eee79cea5a18304c2e7b1749171b7dd11ee0500b16dc9f05b8a0094ae0240039d6fae792d0a849f, 0x3151ade89502400260826ef126013000983da7bc51b04c0004b392e39c6d5c436b0dcd9e6ecf142d6a33673e6bdbee745bb8fdb94773a7e804bc8f6804c2e7b16f1e920a2fb02c6a56cad9da419ccf9a85a30240016eefa, 0x3f8a62e44666b56834e261bead49a7db36af7e5a1959b6edddc4df7010002f803372571ee773612c065e6f6fe79cd6dd41ae39dbb8da8ed9eae22de7386cd6850d86df57d7a5df4025dff1f4050a4098dc6c787f3d0288a8, 0xb9825b9b686d779ee9b5a03e002ebdb6bf7695a123ecef7d7e8eb2f9c064006b6b6da671d41acb196eec5d7b436cb99379ccee3afdda56848fb3bdf5fa3acbe7012000e484b008be00cc0f819045c700971bc75a015c699, 0xc87c2fa3a91781c8c569314b550814000e3809b8d9605700a00063635609800019bcedd011000baf6dbb069cd338ea0d658cb77619f012716d51c78196f36adba01fceff47e76b2beb7c9ad01f001a67b069c67da774fca3, 0xcb196eec098bafd834e38b6a8e25c7db5c3168c143796f17ef0cb4275f7db3b93ffa3acbe70280008fadb699c75702ebf60d39a760d5abdfcdcf0cb7b044c45a85f2d64077e7065fa39df4fb42c12db17a828e59d1796f2f, 0x6f0e2b0802c0018475b7b3cce0a0160280019af3602c00182f368280018475b008b6da671d5c0bafd834e41acb196eec01f051686d9732024de733b5b6aee389fdb5bf7ac9a17ceceff440f8000116db4ce3ab818440fc1a, 0x6a17c816800c2375edb760d39a671d41acb196eec3790500b6d901271cd4afdda56859dfe8b5bbe5f3b5902800106b2c65bbb0de708dd7b6dd834e6997160b2fdda5c1e0670cb4269eddd9f5a3bfd861c2b616c581c16800, 0xc9d90f91ed815bcad438af20a10c003732d375988b74e39bbb8deca98ee8819bbb5460fd52aac58424f830cf1cb23020800de45781f800e39c6f65169e987bd0bf6297dd9019800c239defe7d16d1f3b046b26d97d7a5dfe, 0xba7ac847fcefa39e33d67ecff82da79572d210d5c723e49b639472b52496aa113108e002a5960086002ebdb6ec1a720d658cb7761b336cc31826eb355715864b4843d53c7020f1b57152cb00410005a6eb311be4107a2f2d, 0x15642e993d80b0003656cf6b6c47746eede6e8b7a2203dd2f8f89b0e242ac85d46a64285ec04c0005a5adb11e47c936c726e37cac19a924b5cb0829eb3604e025800b6da66ebf60d38cf9adb11c238eae041acb196eec5f2, 0x1c34c9500a0001b3cb4eee776a8c1fe2c58551b836f40f200025ecad9e5a5adb114aa2852df0bc87d178383377e1b0f71c004b6601faf3354b955baa55595a812800dddb28b485897dc3bb22a3ec592784f060d8000f8f12, 0x946d8ad1fa9715a0c56dd3d9fb282963dc7cee41f2173522847581d001c84568ad001ac2030ad001846db699c75702ebf60d3906b2c65bbb0c45adb3e08ed42d19577145a425eca0980940d0330f2880f74be0d87c78910b, 0xe6d61893058001b3dad0a104ab9efaf7434e104128001d616020800bcf70d9f03e000022db699c757000f828b5706b2c65bbb15f1ba37cb42e2f08dce13175fb069cd3a8f87302dd3ed08208a0beb79eeb01d19410cb4b73, 0x130d681f02d6e7a7c2e38a04a12efa8ad08609400169620d6b6501a04a162faf4b0820ccf707904a00020eca2d2c41ad5f5e96130198794412f8d87a41722e3a4841000c41ad041bebd2c1986c0820002184108200021bf6, 0xd6410fe72b8fa3c938de77cf1c2f8e69fcf5cbf3f67fc160b70cdc3715b242e1ba05a002ebdb6ec1a734ee11d65f3be8e77d3f06821ab8e37c734ce3ab819632ddd82d2dcc2e38a15ad6c23ea96cd86016800c75685c5e11, 0x35ce73277ddefcf79bf74a97eee2dfbea446e363bd58ae0600e800d33b271d5a1c23d834e723e49b638df28e17caf8e292495cbd2b084e7bbe856a62715bfafcca36cf7f019800c2375edb760d39a774ce3a8359632ddd8, 0xf536870cde7648e2dbdf1cbf7c6db1ab8cc9bdeb881fec4097a618b90e0740039d0f6094006cd49a07c00008b6da671d5c0b9d06b2c65bbb0262ebf60d39a770881f0516aed0d7c6f8dd00e82505b7cba5b5bd07ea419ab8, 0x429d89903d58ee12f9e63d346307bd3f10960037faff096000208ed5ce11c006eb20210400618cc20b400008b6da671d5ce8359632ddd813175fb069cb800773e1252a3d5f5914cfa3f3b091cbe94df4b16176b7a0da6373, 0x131a0fd4b24e39bbbb771bd94bc9d178e08e5dbad84bea7cd88904ce1fe9b8370e438851902b634f24d14047001bac8a84c001c738decaedd06b2c65bbb112816b93c32262ebdb6ec1a734cae713a3845b0f2e1fd90da21c, 0xbf328dafdfc0960020d658cb77622502d727866db699c7573aebe7c24a544a6757fa3acbe7612397d29bee176fd685c5dfb6d0dceedb6a08f74c23800b6d06b2c65bbb1a671d37eb42e2ed28e6bafd834e34f8940b5c9e19, 0xb64048006118359632ddd88940b5c9e19baf6dbb069c6f2dc0267d1f9dacaf935b032049c581200106b2c65bbb112816b93c3375edb760d39a774ce77299a7f3f05ccfee0bd984c001d834e699c756aed0d7d7056e9b9da3, 0x1d834e69dd338e80cda170568efcca36bf7f00c800691a65bcb77b4b6b9c5c34f67a7da0b8e6cd8180c80001175edb760d39a671d41acb196eec01d8940b5c9e1908f84425b796e00482635afa3f3b595f567d68dc1358, 0xd80031d5a17177f2ff36868b8202c000d338ead0f60d38e2afcca36cf7f0260008359632ddd8baf9f09294ceaff47597ce39785dbe81d000c1a0d658cb7762ebdb68940b5c9e190339f09294ceaff47597cec253d9bb819, 0xa6ca45232950980030cdd7b6dd834e5f26b706b2c65bbb1a65b3080c301e45687bdee1e4007210f61ec006b08061ec00080be4d6f41fa9eafb280d01fe39bbb7aaae745e383670fec87b7b10b1e981e4000806b63e0791c1, 0xcb196eec757099695c5b53f6613000008baf6dbb069c024c1af935bd07ea7ab81dc22067aeb488359632ddd8131a774ce3a69d685aa04cc321634fb419461e49937c06776f6781a570dd0b4f07e73bdf9ef37ee952fdf7bb, 0x86067aeb3e9462b76501a571c737737c2657e9b308070b8600fde455dbd5d178e0d9c3fb21edec42c7a6084001a671d132bf4db1c2e86bc984f42079000df2edab86e85a456b5b1d016000008b6c049a4306bafd834e41a, 0xf9df473b94cd3ed073f05ccff99f9938b7156970cb790b04c83cb686d9ea59f084bac0740041acb00232ddd8b6c049a4699c74c180ee11d6d75c266b2f9df44a667ecff99f9938bb4ade7b069cd3b9df4f85c715865a0898, 0x175edb760d39a774ff5fd23a520d658cb77634ce3a6f3685c5b686ccdb30c609bace11b934b0b1a5c3c800d3182c2c0006f8dceed84c000022db012690c1a0d658cb77604c5d7ec1a734ee99c740640ee11d6c13359043, 0x7156d59f4a3c12da03f9326fadf308884bb610c112b8066088005f2eaed3bb069c6b7a0fd48986f80cd5c01fdee210005d7b6dd834e69dd3f06b2c65bbb1a671d379b42e2c26132bf4da1b336c0f386304b5b70b791af079, 0xc32131b960e0862b43def704400197b5e6b7a0fd4e9968bd75a46ca034abb7778e7441b387f0e532af3b284300106b2c65bbb0495bef57397acbe703300106b2c65bbb16db4ce3a6f3685c5b4860c262ebf60d38d043ce19, 0x24c19a401d045695c5da1e65ecdbf67f6a784babeb6d659a7e767efa25300400003a020093068359632ddd813175edb760d39a671d379b42e2c11677fa20cf08df6bf9f39b46b2be4d6f41b54f53821a28806cd8270c38a, 0x1a0b80b0d902ed2faba27039c2c8f935e138cc04749207d69dfa92024a403401200001c605dcb7d6dc0937702400060007048012f6b4f6b63fa7b6176ea22890e99b936f45281200106b2c008b6d75f2de99ec17631d69c, 0x115b682545b044000030549b20740002400e034020c005c078030161b205c4537e697d5d138121df77148dbe0d16df9af36edea2936b77b6cccef68b5c74cf87f6da52116c250549b2048000070480108401e00c06c15073, 0x5c1cc0901602e3bda5deeeae89c2191fe138cfa4868eb4a41df843000090038c005c0340202a02e3bda5ddcb7d6ddbb816eae89c095ee5221a39af36edea294826db6cccfa763a03a08b649df9be10c00007180079bf017, 0xbc9585c6df96ceda6e98430003000382402edf5bf689f5368f09b8d1bb7e9b4816000018120070543000210803805809043c293d814f4a6fadd57137bb6d3534caf2f53a0ef95e42684240401200001c0202403c0180d82a, 0x1c1207305c0a86001e036018028f40243d80bb4b071772df5b7567dd6297356ee2d5beb7e4417d6f72c4e0dc2719f490d1d68d389d02c10c852556d3e1f2abbfbf5c3cdb38d0df248d2d707513cba21f1f061b0005b7, 0x2e3d1a5ddcb7d6ddbb8b5bdadf5bf012071cd7ba86c23a7bbabde40f3a036d5a3b7a1eefd5a46c6d23ae893b948d33b59f3921b00038571b6e43d80004801003b7d67da6599dc9b7a29122db06ae47afcb43ba780db2079, 0x11c1bd50465ea61ec0063d34626c500000360100f00543f5ca370a7150306508840018d83d87b000ce2cb87b000090038c01e83d80bb7e6fad2eee5beb6eddef68b50d8c4188dee02c10c3600004801c60004054018028f6, 0xba6d7efc8dd705d0f09fa9d9277e800bbe222380002400e0100282a1800180f61480e37db7a98c758edbbde21104b2ebdf04407b988b3e01f68fb7fa7e2399055a1d3fe1eedcac716ce0a980551082820741069065ed7bde, 0xf4f990559ff1435cba6f063e0210458a100001c12006c7701c440a1370b82080a100001c12006f4f8ea03888a602802ac101420006002400e010155d76eb852038df6dea631d3926e3771a70866ee4b344a20bc75bdb25fa, 0x72501f0a12c11037db8b6f10d772dda98bc4ddda763bc741eef188e8c5690508ad01e76687d000aa1b00002a00d8e9102522c3400dc1dfa6168fbc3829a02b4000070080146000603607a03e1469c1eef1b771bedbd4c76f, 0x701a161db660c568b47c34bc6200900005c0900300403d7b5be9060d88e48ff092078cf85b110240e39aac323a1a2db7570f2568b46da4bc6200900000e090026141ecdd6eb8af0000a8038241800100da200d97c2ebb75, 0x530d2da763b0f6296f85e2bc623a315a41422b4079d9a1f4002a8120000a80d87305c01c120c001a0180201e20c1b11c91fe13d27ad3bf207d8b19f0b02e229bf379320dddbe88616ac8c6fddc0257d6f701651a10d882a3, 0xd0c15c0000603d4c0078c5ce615d7385700001c60004b6e05db8b6f1df7714c34ec757aee3c6202c0001701e00c0a83980d00e300120040368808306c47247f84f49eb4efd490af02e229bf0121dedf6dbb716de21aee5bb, 0x66f75c4a375bd8deb0e1740ef7ad94b8bbf61b0000c404801c0202a1800480b6146fab367b205e957632ddb74417ada52f66a04a2f85e29a95bc14b1db7586b1d2f26f5ea4ab031c2625bae8f7370768ea0a00ae591e0b5f, 0xe6dc3ce310e142002f9f1ce37e3c9d801c22df5b6e45ddd8483669c0ebd82db375bd8deb0e0960104d08c9630f7d8c4a4ef248724d80ab90e0dcdc1a39322380013b003845bee122ec3f4801c60f60009d801c22df5b6e12, 0x6f41ec2b01c15e2a9421c6f0444819435a8bbc45c000129e3b8e71bf1e4ec00e116fbb2bb76ee142eec638af38dcd8892e3e1e6d057800e39c6c7ef54e2a1441f8ad54b22c57800ddaae456800129c6f656cf36d5c971f64, 0xd9b34466000e39c6fc78db18a25364e3aedc00709284361e0819545de30d489530d8e6e01cbd41940019f5e61297700193b0020d70a6119ecd42f9f1ce37b2b097035e5e3db6e3ab43b2767f6ed39d82db37512c02ef65c7, 0x15e2bc0071ce37e3c6d8c5e6c253b713b1a62bd71deba6096163d1615e003b7235361db28b0b637b16469800e39c6fc78db18bcd84b094f1db2b67f6eddc28571bbb369e9949239e1fc2719f0b225dc0d0530198b1c68000, 0x6a0cf9b6811c75b26d0f1ce37b2b097035e42385c5d76eb7b3c7ecfe6c3146d8af15430428d1a15e0000193b0038441acf6c25851a833e6da0471d6c9b43c738decae06bc8470b8baedd6f637abb825af35f31943409a14d, 0xc9d80106b85308cf66a0cf808f1ce37b2b097035e5e3bc7b6dc7568764ecfeddbbb8388ebb97984a0b8baedd44b5ec6f42bce30aa21c28787bbb369d911cae3ec4efc09832b8fe094601300000c9d80106b85308cf6, 0x15f25427940a600ebd12c7c7df2417800dfe0e81d000d8e0e9e483a000e702784f001b6cbd0af00000708e146fb697094f6e076878e71bddc3f7aa08ee0dbc7a6545776bc463c74927b1cdc2e0f382e9e98a1001bac8888e, 0x8e825f639b85c0b8dea1b00260006d8c512bc738decad9fdbbb16f1ec82bf8370fc67eb489770a6067bd12c7075f271f0b80000070a6119ecd419f5f3e39c6f65612e06bcb64e3a6f5865ba9c612e0bc335c7057d8b78f49, 0xe39c6f67f6e12ae0d0ada5bf6b81b03637a974c5507605e0000193b0038441acf6c28db571011e39c6f65612e06bcbc778f6fb8ead0ec9edccf9a85f3026255c1da5bf6d81b1dd31437b1bd02fe6c2e384d45057e9978dc7, 0xea1d856da55c08f99d3b90cc2586d40bc364904a03a05e002f3f1ce36e2d3da0e6acbef0ddf25c0251e9be81e02b400001c22df5b6f1ce363f7aa0510ece2d3da0e5f6f4d7007600169649ae047c2b5dc86612cfa43b000, 0xf497c84e8ad000beed2925016e2ee387600000c9d801c220d67b6146dab8b09013bb4de99934abd80478e71bd95c0d7978ef1edf71d5a1d93dbb7774ce1351415bbbe0c0c978dc718eb11d87828e82b3639b8e1e86c17de7]
private def sub_c_0_8 : List Nat := [0xc28b8b095da6f4d2af637de078eb8e71bd95b3f77253473c2cbc8cac36250c0be8be4274708da361e9068000d9a6f065000bce1d7c771ce37e3f1d6cfc8bbb800ec7370b241bbbb473c2cbc8085f786d9d0941b4605f41b0, 0x12944dde70ea00708ae2c25769bd34abd8df78e71bd9591469e1b12c020654872f6b99035f23285d98475b7b634c0071ce3600708894302fa2f5df21e032cbb0300cd38950a9353d1e469800bcece91f075e1e00708cf6, 0x6f4d2af60ad1a02b40071ce37d2400e12c233db81e3a8e82f70a2e2bb4de9a55ec5ac116f3875de3c1b19ecfeddb2bb1764e1feb7b85a147cce86863d3b268c4d8d3ab838ee3be8ae22506c61b18a259ec0d0001b36630d8, 0xbb4de9b6ae26fb8ead0e45ddd79c3a87647c2b4550c10a243b0d89601002c65167b8fc2eb8a390a4eed70037a2468c3b0000038471d5a1c28df67b2e2bce1db8e71bde3c1b19ecfedde3fc76caec5d9387fadee1d27095da, 0x384b088359ed852d0f035e4db5bef8ff1cb8809dda664de9a55ec05fd8b78f64e0dc3c3b383bf6d81b1dd30883c855013001badde0aa001c738def1e0d8cf67f6ef1fe3b65762ec9c3fd6f7027600708e149eccc9a5612, 0xe06c030c00480482b916b8e05ad0e146fab367b205e957632ddb74401ddab5fbb4a249a0348bb7352df813dd257d4c0f707ae04ed1d997a02858e980f82074b3c10b77534ab4fd22cc817800d938e808f1ce37b280193b, 0x6c02c5e087c0b7a84178000540100382400c3000f00d02405b0a74a0ae45ae3e992a9ba5beacd9ec3dcdc4743467694c1fcbb6816dba20664d3ef64d66bcf041ab14a60bbba4f825d2a1289076000f158c0350003100202a, 0x2405b0a74a9ed76e6a02f5e5ea6dce836f4d3ef602f0003100202a0483000382f0afd2c09116b8e05ad0e146fab367b205e957632ddb7441a64fe154531ba5c08f7014768f01d4d4ba8c3b034d39a742fddc088b3efd892, 0x250df5a52f29a975fd4b2ab75a0e315e13caca42b85700015efdb887177dfd9de2baad782b8006f205f5b5fb710e2f33e6a0ae000038240080a860012b6e05b0a4f6e9415c17b4a6a0c7741af2f520bc0002400e0a860057, 0x3921f00000404801c6002a0af85e7b02f6f2ddc430df6fb8eadeb39b48d48095ba6477b7b069d6202d744a20f5368dac385e8776afae132ae375b3e03d3e7d57a922a046f83b0000480a8600070080bc0912ce06df97b350, 0x1800180281ec2f3d84537d1842b6ed38af3ede5bb8866477d6ee5a470df0f0a91b2c7c2447762de35c4a986f662cbb6ff531e05a223765280a86440ca0000180f7c3d860630a8ad00006c029fbe253e05500000c0167f59f, 0x360786000d04801c03005c2f3d84537dbb40bdc53eef05d6b7df701842b5b3b796ee21991df50256eaee5a470d7b45a8ca1cdd96292b7f8e14c0e8d06320740002a18001403220a04790df9be9f1af9958d000001012007, 0x41ed9efc81d001a7f020d30000900381ec2f3d845345bac1881286d7a8340000041800a803824c2edf6d2012b748831d4f605ede5bb88616bf0f649df6477b59f5f50f8cac01ddab7a37dc55f90b928c0ee0403a0000202a, 0xecb148718000540bd1038a41e2ec6800003c01060007048018156176fb690095ba4418ea7b02f6f2ddc430b5f87b24efb23bdacfafa87c65614401dda1bf6f7b069dbb82a80e8bbe227de686c78d11ab8a0ff1a1a7c69e03, 0xe283fc310570000106002400e04add003bb40bf0bcf66f2ddc43323bdb6f46f8d0bf2d9c71ca3c0639c0000400e0346001b054078120060256e817e179ecde5bb886647771beda470c229f7782eb5befb80c21942b4734d9, 0x483000280603c0bc09220c7415e7b617114de5bbb7d10c2d5918dfb7b7b588760673a77e1dbab48d483b33ed9277c01ddabea1f028b2b03ac7b0c6a8643a9c738d3d4cd142e6a3715a805de03e227df890809a1b1e3446a, 0x3b439e7c40e61a7144288397c62c1a000debaf360ec4d6e7de4f8e7000090038c0008a634c82f0253db0bb796eedbee4dc8b7a2903b00004801c6000405e0482be995304a27b6176f2dddb7dc9b916f45205700001c15004, 0x1dc000020c0bc7359a78eb0000a80380404830002876258df502b7ee060482bddbd3255001db65307f2e602f441ec48b09cbe57874e34fc3a0a6ed613dd32c81a38a6f5ecae4dd30e0249a3a7bbac1d5a9db0c0a23de09f1, 0xc0e249c585fbc7359a78f40000a8038241800114c6990696f43b37eb42e06d9e3db9868cdc4a53b40289637d40bc0c17a207823d04908f1ece2c7a00070617eee5d06ac3d80060783816c7a0001d7a734e8ee1e600350e9f, 0x6f425f8a71538c3f40001b3b2753ab8f60000100d80603c3014c314b986e0f0f4cb91d241aaee5d16381a8000480a8038041801d9bf034e063dc17e99b7b6849637d530e058780a02415eed9540067f3cb32fb660f47a35e, 0xe063dee61b88e88171e9a394a7687a50906a3d82db5eba62c47e8350000900202a1800140f07640adf81a7031ef8f6e61a3371294ed0f4a127f009057bb7a64aa0035316f6d0b81015a97518f30b61004a02f0881d2f63da, 0x15a97518f3258df502f03b983df1e9b83b468e3a4a51e94242031406bc623908c17d4e3a49d25d14481a800dd62f85f00000c0a8038241800100902fd320d2de8766fd6849637d530e05879fc0af76caa003015a97518f3, 0x3e3048370000080140f6992a800c460beb980d83a53e0f662c5a0f47ac3807a000dbb0f87a00000a07ba9f5438c2f80000503dc538a9c6118000120040540180381e00a300fe0120af76f4c9540061d94c034b7adfad0b81, 0x3c3000200502415eed82f441a66e61fc2a8a6001876259c0dbf2056fa0d2deda1128e040530fd31a974b6a31e6d781a86bdd25270edb3b917cd04e9c71cde84bde3bf6d547a05b0dcf043a0b40680000285b0dcf0671f44, 0x6fcbcadcb7abd8d3c17e3ab429dc35b7df53a0f09835ba6d8efdb864f76fed3205440d0447bc1d787687386e1eeaec2ad930ecb5ba67491320004cc110ec0031b17f0dc000025bfb8779d9d06b000d9f4303500001c15024, 0x4404b381b7e40adcdbeda65e5686dcfa9b7ede9c55ec69e9df41e1306b74c35b63bf69edc3099168639e09f63b439c7b855eba1d84c800bf62d05a000bad815a98b4000090020070543000d80603c0482bddb258dcf81834, 0x1800180285713385e7b02f6f2ddc5adf210c0d31d012bb66abd13266573e35b9f7175446a87851ec0000382418015c0902f1333d9bbdec068cbd8681d03a0000f02ec66a448f8f4000090038040543001a63a02415eed82f, 0x483000301e068266d19dfd920bf0bcf66f2ddc43323bb822b1d0120af76d101fb75035a7f06f656cb8d2d89b33e887e80004801c6005713385e7b02f6f2ddc5adf21ec3dc7b00000b3e35b9f7175462abebf1ee00012007, 0xec1a745aa2066041352d02d467d477091000300020070480a80d8061333db0b82f6f2ddc43323bad7baee0b56fa0d31d0120af76d105a30b9b24ef8a9ac3f0dc360803a3d9d40fd123e7cfbcd0b33e880e80000801c1501b, 0xc0342b899c2f3d817b796ee2d6f9034c748805deb73ee2ea8cd5845e3f40002a04801c600060ae2670bcf605ede5bb8b5be4882816bcb3364d6c8f6000010038241800a82b81205e2667b377bd985dbc8861be0d31d5bd, 0x1fa3405d8f7d4a7df51cd01dde89a2eda1dc000150344418f4efeda370768d192294a3f40000704806c030c005415c0902f1333d9bbdecc2e0d1103a83c82447b1611fb8f4efeda370768d192294a3d80002a04801c60005, 0x16b7c81a63a10d6f46fb230257b1be88a1dde5997933208244eb1be1ee560db8ee000300031e437c69e070689b3cd47b8000540100382418001817b677143d82b8121333d9bbdecc2ede4430df0698eadef60d3a2d6f9220, 0x18d9320f6000300020070480a84ccf6c2e0bdbcb7710cc8ef75dc02415eedb63bac6380eb8a6ce0d31d5bd6fa229100f61dc157aeda4e863f6081f642048877000008090038c005c06c17b677143d82b899c2f3d9bcb77, 0x16b7c9101be1cf4087700018001003824054018028999ed85c17b796ee21991ddc02415eedb63bac63af7367bd837c1a63ab7bd834e8b5be4df51001d7143b874e03f876934ff4370c7d4911f71743d8599aaeeaa966501d, 0x6cf7702b8b5be40d31d5bd6fa04aeda201fa55dc56c93be2a6b0b45f86e183e60863c38f0c3211c60001502400e300030ee0ae2670bcf605ede5bb8b5be4880916bc1ed64d6c8fd0000a81200718015c4ce179ec0bdbcb77, 0x267d0ed275d1d3e58489e43ac3dcac1b703a0006000400e090150999ed85c17b796ee21991deebb815c5adf26fa0d31d012bb6883649df153587e1b2b0f83f8000070543000202413385e7b02f6f2ddc430df614c8ef75d6, 0xae048178999ecddef66176f22186f834c756f7afe91ec1a774fe95639a587180000801c120c005c06c17899c2f3d9bcb7710cc8eee0120af76db18b5be40d31d5bd1bf7b1be88abdd759b3b6231c075850ee1c63fad1957, 0xbd8c44f76176f221991ddc0698eade8b56fa22aeda2097c2fd0c1fb0abd7608615c7a3b80000405401c120c00360181a0570240bc4ccf66ef7b19f6da6227bb0bb7910cc8eee0b5be58e91059f97c2fc5f80000801c120c0, 0x4801c6000d10185e7b08a4e4a493197d1ee000020070483001509906815c0902f9ecddef633eb46e29abb113dd85dbc8861bf8eadef60d3a2d510367a043f4fa8911a62440000405401c120c00360782b81205e2667b377, 0x1a0d02b81205e2667b377bd8cfb6d311c2ede45adf210cc8c7f26d0d0978c40fe00001015007048300030570240bc4ccf66ef7b1889eec2ede45adf20698e8435bd64622b9d8099b1cd7ba8689c089c7f00003002404800, 0xd7a82d13a08127463baaa5f8c3fc0000400e0906001b054078030911320d02b81205f3d9bbdec67d68dc5357c2ede4430dfc756f7b069d16adf445133e87d66d2348ebb134748d31003dfc175a1fdbec6980000801c120c0, 0x3a0d19f5a36ae38d888f4c2e22aeda201dc5a51a5b92ae244698fd1003dfb80ff0c41bf87e352523fc0000400e0906000600a0741a0570240bc4ccf66ef7b19f5db1dc5a6dca341a6c470bb7910cc8eee3631e82d6f96c0, 0xc2e3fc617705253d9390570240bdbbdec03a0d19f5a36ae38d889ee6f22d4452201ee5f6816c120a000038241800d02b81205e2667b377bd80759f5db6c4246dc9010000a80382403c3000304603615c0902f1333d9bbdec, 0x6088d05f81d000010150c000e0900f00d1e82670b8ff185dc1494f64e415c0902f6ef7b00e83467d68dab8e3db4c44f737910cc8eee5db6c62d6f908a4404047b905a041b76084a4166207f8000543000382403c0347a099, 0x3b74dbedfa1e97c8433230257b045034c748819f6c93bf7b9b3df9badd0c6838a10238c5d8f73ee2e873a10f05dc2682d8184b39d4625325e6517d6a1a00000382418015c0902f1333d9bbdec06976c0eb3eb46d5c718ff, 0x3c15c4ce179ec0bdbcb7716a076e9812bd968fd4ddb6fb7e9c2db906b84dab8e31002287a3671efdc061625dea7bb6d03436c2085886f0d4189ef0e416200002007180014150240360780300d0ae2670bcf605ede5bb8b5, 0xe3001501b00c078170990af85e7b02f6f2ddc5a81dba604aedb7dbf568dc2db96cf7b3d4835c26d5c718f7f05d6858bbfdb4200450f4ee030b12e3edee0d31d086b7b855f9a462020036ecb91fe0001200705c0a860006, 0x5ede5bb8b503b74c095db6fb7ead1b85b72d9ef67a906b84dab8e31efe0bad0b177e200450f4ee030b12f7fdef86188957e8621991ddc70d7c81a63ab7a37d36a4e1fe1a3160662023980c039ecb343e390100001039824, 0x1800900281e0ae2670bcf605ede5bb8b503b74dbedfa1e804af608a06976fd4da370b6e5b3835c26d5c718806083dc5ff7062830b12ef7efe2c48097de749747f8b1000010398071800a80d80d0480780300513215f0bcf6, 0x10d6f5be88a440244698fd1003dfb80fe2d1b7f1a863e1e1887c034000090020071800784ce1717e0d31d4f605ede5bb886b7adf4450552b5b7c640637bc3fc0002408c1cc1500605c07861152e178d799a91ee02fc00007, 0xbe43d00edfaba6343d4da3163d0dc2db96ce0d7099ee622d5c1a0e31003dfb80c2c4bbd7ccce053ca86c18120000a8020070481186001e1320d02b81205f3d9bbdec67d68dc50ffc2e2fc7731ec30c85ab8e36223d31d379, 0xaf8fb12891000d63a1de4be4e19b1846d7f40d05a080ae00003093166a84230000483034fe95639a581a00002401bc702f0000480f78f03a000038c00080a80f02400c04817857bb62667b617114de5bbb7d10c2d6f60df, 0x411f1a8c4d0f44340000041800900381e00b85e7b3796ee21991ded623a02dee9916adf6d1dfac4ad63a1ef5defe67bfde4be4e14ab899ef07dd79ca19c98b3e38b100001a682ce59354eabaa11320000f6990abd76d2615, 0x8300038c404985e7b3796ee21991ded623a02dee99bb837c5ab7db47b6858857b482c99cb486c77cae507a1324cd2f06831015c0000600bb6b400d01262649a227ef0bcd6cc9d19a2640000500db6b406bfeeaa9505a27, 0xde18c5e8d6e1f0d787764de35c848899b482cb7c23416200009006de3517a1abe5f35604c80003d8956c6f5122000020c004801f0bcf66f2ddc43323bda37f405bdec1a77afe91b46d5c1a311bb82d5beeda12215c2b800, 0x19a4ce6e0f6614b66c98d30018f4dc1a328cc984d95b281356b00c519a0000200703a3001782a03c06c6202402401b0bcf66f2ddc43323bda37f405bdebfa47b069dbb9dc06178216adf744da3f5237709b5706815c67862, 0x361cc0901e00c2c70bf70185a027b3796ee21adeb23f042d5beda31adc3e1af0eec9bc6b970ca8a244ad16831cb92e507a0aed9d625f51a7693a1af91ec15c000c00083100282400d72991ddcd016f46feda164a657ecd8, 0x9a030bcf66f2ddc435bdb4655c3d385691700718000480a80682e0360183981ee86df7877643688111cd72ec4a6b5dec277e2475ef18a30be44880003a0782a8c87bc3740001edb40e763bde1a60006000400e0901782a, 0xf4d9c748eeeb31342b80000a078036dad01343bc2f35b3dea06027121d9459a961dc0001200718001003005d0185e7b3796ee21adee991bb68f6d74312238e687783eebcc5de3d347e024d52279defb8a091000090038c0, 0x6477b46fe80b7bd7f48f60d3a2d5beda3e87d65985a489a0d19cb481001e87489100001c020c000c3101201ed0185e7b3796ee21adee99647773b80c21bfe085ab7db462c42b86f1a637448dfab4863859339690d8ef95ca, 0xd3c09c0000603c09c4876552db0fc281816697a5d8597e609c0018e0b77581a3571ee000020c40496f6e00b21e8000038240e63000302a03c0bf4ce176fb3d8ad0dde181bfb270f162000020c004801c0f6179ecde5bb886, 0x1021fdb1e03ba6d4859000beb7c9ac090000010600c4048de5bb8866477b46fe80b7bd7f48f60d3b7705ab7dbf569059339690d8ee50f704ed9c405d6068d5c1380000d691a45cabe5d774ceda1d209c771b8073e8b638f6, 0xf52e19c2db91641182d85a1ee0d1abe1306b80ee9b5208c0001207300c0a80f005db43b856e801d21187316861585786574c7bd905d0bb08c0006804608c001a475d1d23b8000061d3ae059f6552c3a40053ca0690c74800, 0x8c0037f9db08c0000380601a3000f004049a027b617b46de5bba7345e9c936b7d10de0bb85bd18415c488b104e1e871b48b4809c00024008303403796ee2187a323bdb770615bd1be2d5be82708c09c00090ebfa47b069d, 0x371b1c1b85b0b6000600d402409003007258eed5a37d6fdc0c080f17a4f1df205b00001f405a17156e66a382b80d22d28570b4001c15b7714e2ee505700001c60004d00dfad092cb7f351b9031062000038061804b0232f0, 0x3000f02e0481cc0e80700c0176d68004e4b1bf37d4ea299385a1e16efc23031d321682d855256321e3be413faede91b83472943d79c04317bbaaa552c70810800d610903d000180090030070624b1beb7ee07b6b40474, 0xc078090d405409f0bcf64e69cbb80c20436ddb88efb76df40b5a3d005a1a40e6e17c32d2615473d93a1b8dc7aeeedca107042ec480001880100381e05c09039821bb196f4012c0629d4532706ebc2ddfdc708dd742d827, 0x3c310038240243501781b00c30002027c2edf410cf602d7632de801216ded1dbf7056bdc3da46e23beddb6f5309cbc170e777c3cf086f14c34c5300000c3bedeb6f6e221a9ab77a61403d38a60000106000d00e0903982e, 0xc2e3bdb8ddc697789a72734e5dc0615bbbb196c0b1c86fb68f6d6801216fdc15af70f7ead23643fac44532c3165d8bb2064370280ec80f01e00280064e221900001e00d6ddc15bbe137bf83530581de1f4cd026e2c80000d, 0x6de9a077b7df05dc30dddc5316ec6134bbe1788078dd1621bc3190017b6ff87c35e1dbc560099472b0f84d45bf569032364bde304fed235ba6229580f001bca4b06400031006807048300020060540780d821b6e09e7b36f, 0x1bb3db0b8150dedc477b7d1ac20b87e1b095c3bb22146ee400d1f85ae5d880b0da821c25618c1bdfc18112c0f4f5801080018801c0682403a3001782e03c048030050e60136d021b6f7632d8279ed85ed18164e68bd39371, 0xb56876d1a377b16df07530aa000038c000c0bc0681b054078120210a9d774c80fdb501f0a12c1623746106f105c3c251b5ec868fb80ea04e000038240540746001b0080bc0281e00c03f6d680b6d6fede954062e442a8c8, 0x540b542080003a0340d8240e601c1500603c017b2762e13c1b8602104edf70b817ae4040da680b43a6464054eba03ee3dba0b4dcedca1b588155f80500a5d70487cf0f414000005248503b44b57902400000703c05f405c7, 0x7176cbd9b520500018341acb196eec379b6da671d5d7b4b7eda15f66a56cad202c6a18670838f7040a2e002800175edb760d3906b2c65bbb19dca667ecffecdc5da5bf6d082a80000e0906001e008df70bae26f6dd420b72, 0xbf4da1b336cc31825af38abc9865c28330016db4ce3abaf9f1be94cb57f45830330580020d658cb7762ebb790519f0a67d102ff3b595f260c544140008359632ddd86f375edb760d39a671d6110abf47e76b2be57d583028, 0x690d041f5d30985a5b40806ccdb00ce0cc31759c78e8d5382f656ee0381ca6383f744a94498cf0c43b072855032003794850aa0020d658cb7762db5d70505bef8e99c75685c5f60d39a76d5b06eafacbe77d1cefa7da0932, 0x100d99b6618c13759af38a71f8670584c2d21cb54f1cddc0738d83fd94a966389374433c310ec1ca15426000bae1d6db760d381101441acb196eec16f0597c7abeb2f9df44a667ecffa773be9f066df2edb74d338ead0856, 0xd338e82b04b2d224396745e5e06b21c8ee4dc6f9470b263508f9c0a350264000560ea0701f89354a240005d70eb6dbb069c0880a20d658cb7760b782cbe3d5f597cefa25333f67fd3b9df4f8336f976dba699c75685c5856, 0xc3379dc9b8a67d862d1e09dfcd3f05842e3807048026e3624c289c50cbaffbaaa552c176a4b16d8e26b9e1d218b4880c800baf06b2c65bbb16d83af60d381101416fbe3d5f597cefa39dc265d311e06419b7cbb6dd016098, 0xcb196eec5b6bae1d7b069c0880a0b7df1eafacbe77d1cee065b436bba6064005b6d338e80cdcebae1d7b069c0880a20d658cb7760b782cbe3d5f597cefa25333f67fd3b9df4f8336f976dba5a17161583484cba623d8d899, 0xb6dd834e69dd3fa671d41a946d85ef6181c8c8a4580c076a6a7a80c001b341d83b0006975ced6d8f46c1d800019ebc859e2a08030006970b0098000560ebcb3a281ac87c9b8df3e3d60ec9c0263920680072e15c0980041a, 0x881583a869e39bb80e71b07fb3d5b94054b8b156776018c0c1d8ec8742f07dc511cb11a3a6f3cc9b64dc3d50180017aeca0c5b038a0e4fa433d503f7744540efbd20760038e71b1ab0e806062d7b64d6a2d9ad4030005d7, 0xd338eae702cbe36844c75fd23a742b368bf9a7f4a3420fe0f9b984b2d2171c781ae0fc73b701ce360ff67e2c04c032fad9ab300f3a4f825bca49dfa914ab51806000baf6dbb069c0e506b2c65bbb1a671d5a1d3ba7c2e38a, 0x54a5038e71bd9fdbb77044079d27c13b0e122e779f060abeb40a714e2a392243e2ec6050006eddb60500a0008359632ddd8baf6da2504b05b865c9826000022eb875b6dd834e04406706b2c65bbb00a0b7b7c032c1add374, 0x6f6dd420b73bae49ee034a2e4364061090180000441acb16daebe5bd33d8034875bb18eb4e0980880a2d096fbe20b019b7c032c1ae75ba6e8030130142d3866f3b8a67cd42d180c0001102b0750340701fd9a0296600a000, 0xbf69edc33e0d7243210f06347bc55ef4c0ec030000071800906200403c075bee17b72dc9b9dba6eb96f0c2d5bb0a80890140000a80f01b0e60180381d0484200268004edf40bda1c2e0874c8c80a9d77b2572e18040282e2, 0xbd8d3d3be83c261ac1add36c77ed3db867c1ae6109a306eaf43b01a0000740382f0480106001e00a06c0300ff53b6b40021d33d742a0c804edf70b817b42033878146f4deee3dba0b4dcd7b5ec69e9df41e130d60d6e9b63, 0x69169410db770770db9373c34084000070483000f006d00dfad092c6fa069a45a54f603f6d05a716f835cf5321908783785589204108000480106001e00c01c02e806fd6849637d6f6deb4c80c01fea76d5c7b74169b9af6, 0xe195c84100c01fb6b404f6c2f68def04a4083bdbe863347e1521c101bd371a409fb776fadbb8a436b10114dfea64ce1ecf8c7dade5a0220000186001e00e09010cf6c2ef783782100001c120c0d004b1bf37a6f6df6d081a, 0x6e7c0c06082e1fc3bb2239569d8b863bf5e216c20dba690a64268210000bc1501e00e3001200601808787f0eec9d8b84f060444b38181a56cdf5a429909a0680007305e06c0202403a3000f00705401810f0fec9d8b84f06, 0x1fb680d0149ed85def0ef6fa1bee5082e1e359a404aec868eb9410028000038c00480106201e0356e74012c6fcdf6d0821028d22d2dca4f615dc5be0bb1d4f2daa012c050000c000e0bc1502e04807839806258df40d5b9, 0xabe0840000401a0a80e8121a80901700603c01f6d0141c9a036bec701803e7b617b4612877b7df4ca48db082a678cfb83bb1848e404bf0e178f71f16d1bc4f5e714ab77446df091b6e068000070083000302f0480a80f01b, 0x61148067021001adf5c8e43b51c81100003a3000902a05c0900380603c06807eda029b1f406d7019c0e887825e1517b1764de3befb812c6fa8f05eb7eb423911cab4e165b652bf07c83475d9da2730862e1a5611e714b0ce, 0xc1cc0600fdb5a000a6c7dae06b81d10042a485670fe1c8e5df8460280001201d00c0486a0c005c01c1501ed00069bf5a101fb680a6c7dae03381d10258df47278217abc2a2f62ec8085dda5336c70f1e9da045296391a5, 0x9b2c9990b1ec300680000d05c1cc1782a03c06c0202400e01802f0fec9d8b84f06105c391cbbf36a0500c0e601803f6d680a208f1d40461df3dad1dcab776f9755b71e8b126c8cd2673e0a19f70340000f0c003a0341782e, 0xe1fd93b1709e0c0500c0e601803c8e74ae062fc318ef1ad852d1dcab778c46f5be9456df1f21b5884362bf530420001782a03c01c0302418001387f64ec5c27830141cc0334001a239d2877e14b956eedf5b71e8ddd622fd, 0x13f6dc6f38a436b122bcd9ea64ce1ecf8c7dade5a0210000181781b01a01012007e1e6d40a0181cc03007eda0346e363cf40428f077b7d1ad7292f12cb464ce7c538d6e0680002f03a3000202403c01c15006db406b639b8, 0x42473818bf0c635ad1e311bd2d37bf7fc7dd7a1c80f0000bc03007e1fc380a00c0423c4638210001cc1780404801c0f02a00db680d24313468f87f64ec5c278370c0280607300c01fa0077b7d1ad72adde14259372df5a3, 0x801c0301ed00473a57030c63bf0a5a3b956eedf5b70353639aab3589c1b19c7a4bdb5c0d00000e090020c000a01adbb8ae95851bbb212678626831e5e6c980d00000c01c0e8c00480780281403003007eda03468c4d243, 0x9764ce687783eebceb014056f3066ee3d0340006000400e0180f0171df6eedf5b7b94dfb407358a4acd62574e0d1e899e33dae97811000048300038060243980c69907206b6d680c293da3a37d5e027aa28210000900e8c0, 0x5c17bdef7620dfd938780c0000180dd30ef1e9e681379fb410ec8140000340e82e03c3000601401feb7c10216fc06ad180f0000b80e80d1800100381e00c01473018d33eb7c1039035a000b86f1df72adddbeb6ee28114d9, 0x803044617063a0044da180fea42d5b7704b897b5ebd06d540780000e014120041800181501e05fb6b4000c01f6dadfdbd062e467b617b46055b88ef6fae0b0dd35bb96bdbbe5d6977600b5e270f7ead23643fac440a6c7, 0x6941c46c847212068000070083101200c11101f405d8b8f96dba815000300120060240b80d807054078060880bd85c188231e203f40089b43b69a45a509a9efc2f8b36c6dce187a479aec0a014001b345181400030003824, 0xde8a47d370677fbc578ae40dc088000c00080900380c11101f0b81ab74dcc0ae8011368418e995ed6e5bd5ec4eed3c35fa9d0784c1add36c603cc708f1680840000718009002680018226d088880f85d7137b6eadceebdc0, 0x4c000038241800100302e0182202f023db501f0b8140356e9b9815d00226d0831d32bdadcb7abd89dda786bf53a0f09835ba6d8c10d8552c1375fdf20e43c70c08347d7581133c4ea9a9cc2a43100880071ce37b3fb7707, 0x7c07080600000e0106000604807806088c2e0c74ce80113686038230bdea76d0f10280540d5ba6e6bdadcb7abd8d3c39277d0784c35df206b74db1dfb4f6e1810d85eeaa581108504dce7324bb14537f1e814000ae029163, 0xd30e3b4b0b0413c388b70fb7a4484a10e38c03c0000703a090020c000c07802e80db5ea4060880bc08c44e1780f68418e9901e053ae8541900540d021b74dcd7b5b96f57b1a7a77d0784c35835ba6d8efdd854f7dd552a96, 0x5406c0f02401e527748886fa3bf64a98c2871ee4e996df6f43861518413ba8f0f669d90ef7701d4050000070183001200605e0100e81ed93a66db2983f9ba70b81780f87494372442dd6f669c6f425c75b66beee24055b3, 0x258dbce3b2316b722ee5ed0281e6f704301e0001701d01a0786a01204801c6000c00801b64e99b6dba54c00f6fb850e3dc81df725b7dbd0e02200a06ff5bc81ddac339037d91b105460e00a00000c01c600040180bc1700d, 0xb93722de8a402a000030c403ddf3be856296ae00d00000e3000200c00cd8f0a5beb6eddfbac52b6cccfb075f67da7748dd6ac2639a281470c0d059b0d02a0000336331c24c0a00004801c020c0019b2774a9801e3bdbee14, 0xc0b812007473c2ee9ddc02adf70b817bee0686cb7bbdc054000071800130bf75bb6069b1814bf7759c1b4fd39d80fe5bdc740680002e00e3000300c009dd51cf0bbb901f0a5beb6f791bbb63bda0556181a0297599f699, 0x1807807fadf040874e69deaea871d33e5a20ca7b6171156f837b7dbc96f6b0f4e45754aa87780440000200f0180186002400fd80fe63ab7a0cadf4f604200149f4ed8c068000c400dd5f9af7def80540e13444efd80a800, 0x240100300718003c067adf04a7babddc207dc2a2821d3808b4cdcc530a4e6c027259c0d78e1da9eb481080004801c6002e00c0343980401f3db0bdbe0df792dea895fa926919b8d8e3181380005c0740680718001812004, 0xa23263b882100003c03007180090020121a807bab838b98a4e6c298d3289eee0289ed85c1388ab7c71dbe8c20d16f7b78701493b30ae3d04e0000201200c01c6000f0195154c12ce06bc70ed4f5a40a00002405c0740681e, 0x9b137f1d9b83b468cea552a05de08c08fa2326298f710440003981e00c0b80681b071e1eee6fb668084110210000900301e0e603c1c021eae89d4f70bd33730fe293d3809f78f06c661a39e736edf5ee6fe3d37154bbc51f, 0xd33d8298e9c684cfa51dd6044000035d3eae0e11381a0421a39e76f0440840000f04537f1e82200003c030050e60340dcd8c7737cdc03854354bbc55023068d13f0b931f57b8822a3f4c4dab4211e82c1100000c03c39f0b, 0x45cf0e9208a7a09f4ca98b60714110000081cc029d2e1652c2b63a04f6f691895182fd66a8270000140600dc7474882056ec1d7da469cd3ba459f30d068d16eb36b6c780f02dc07049fc4aaa404e000028730192628ffd5, 0x1571625b715ed80a000006d8df0d4c82700003c02806e1652c2b5dc9b18ec1176ff4f990558b7371b1d63c9d44e69c4e82728132c60d397ae08800005acb1586082700001407804c7737f1e9b834754bbc11818ae82a8104, 0xc275041a7ba6a5bc2ec3f45b1d638288b5d4f9b71452f160969f11ce7c8164ee451d34a04b6e0dce784e3393e97979ae0062f4e6db634680cc300b30500037f84906600366ccf0620031b4c80580000289d34fd13b7e64, 0xe1652f4cf605338eb4e33e1977b819e6406a0cc0000605407807ef7059d92b8d0006a00002831e75cda4df7f87e2a060c9c0660000281e00d7725b49d18a0c64370915023bb110395f700cf031001bca4503100003c0f005]
private def sub_c_0_9 : List Nat := [0xeaf74d1c82104409c0d70b297770dc7a2d8eb1c140330580a00000505e0101677f076368d87a4058000028a81832701d8000540140300405e07a4d82c4bbd37b27a4e0dc3c6d11011d7901600005c0180601d04fb0fc2a39, 0x937dfc1dc46058001ca02c1c83801f82c0001cc0200507e2a060d2307e0000280f07f8b0d877390c2dc6283f0000103980600a26e52d235e74e5d03f58bb357a983f0000148c1aa29d5941f00001fcd8628b70780000302e, 0xd87e144d81a0631684e8b60580f81600000c0b814757ba68e41082204fb0fc281a37a69c1f02c06200017006018017abdd347208411027d87e141409b52c06b8594b0ad77016699ec0a6419e3ad383819f5ee06a0c79d736, 0xc7404ede827000010061c82f16daf7699ec0cfb4e0220000181701d0080300382447374fabddc0420880d027f0bb0c1409b0780b0ea45a197a73b01fcb6d8eade813b7d76f0a3750420000302eeaf74d1c82104409c1403c, 0x7e090c0f800db648019800e39c6fa4ec9c740070947408a2f4f48d8f4f16e6ac991f58b018800c7c58c0f81f000078024bb2b98641600001809060007008cf9a7e995313db0b9c7b7d726e45bd1480a00000c009d80fe6c6, 0x80ed29715bdec1a71c9da5bf6ce9a40e66c77d413030eb807df40f01e574db387d1f20d80f800e39c6c136c9c7400709617e920cb65762ec805c8e2f2f1f01f67eeee0f4e41281f06363cdc0371a2eec19a3977e9d43c430, 0x1458f4b6837e16eed1c8250000048e71ce3784b08be81c23b5e43dd04bb0c11b4809a08c000a2c7af4dea71204a00008f1ce37bc78308ed9400c9d80102e473096175e5e3bb1764e1e04edbddaae3e3f1d5a1715845c85e3, 0x5e5e3fc7762ec9c3fd6f7011dd26d0f60bc7a700fa7b70c66c86023a7209446826145e340f800d938e80880327600709617065c738deca02e47179407d9e235e46c7e691d11e3f15ac9a93aa08a580980071ce37b3f77348, 0xbe40440e6c913dc738def1e0d8cf67f6ed9405c8e612c2ebcbc7f8eec5d9387fadee023ba4da1b4a2353d99b218f20137341c34e66dc880460000193b00204764e3a026e42de89ee39c6f78f06c67b3fb76ca02e47309617, 0x80ed2af971ce37c1b19ecfedde3fc76caec9c3fd6f7011d7680bda1714096fdb6304d74c783671f322241aa504a001b1dd36ce2047c83604c0000bda170c66c1282500000c9d801c22e42f1c076958e809dbdec1a700f844, 0x9a838118230009edc1b86b7a1d80c0230000478e71bd9400c9d80102e473096175e5845c84075c58ead0813b7bd82f1e9cbb56df64f62de3d92b889e03e1100e023690097ae052c7a0dc68bb940007c0013b003845c85e3, 0xd95dbb7713b00384b0881780f85c8e5a15c4bcbc7f8e03fd3384d45056bf5ddf06064bc463ac4761e0a3a010159e8b639b8e1e86dde8f1d3d63c11b3abeab1c12c57ea6315e477a0020014b785ad4fc7c8825000e438e5a5, 0xcb6b570cded6660b7b075fc74cfa2569dd237585498e68bf0c1a0016fa2209656170c32408b0d457afacf86358ebaaa781100003c6000603c63aba0b31ebafd55a0be0d8cc0880072000ef1ddac7404ededb7d920478e71b, 0x3cd8c01dd631c0535faa5557c1b1988e4172204e8140000301700603c8e78581504208aed803059d5c0e134022ae008800188010120070180780281d18001807f5703489d50a9ebb974c0a82104576db1803bd619833db6, 0x6622086b33473342681a2f0c7b080e00005c0900380f00c079bee141106391cf0b166a5955f65e0dc27b11033205a00f8000180900380f1800740301e67c005be92c1118e801b0d6568aecf8ed1f94e5f401c00003002806, 0xa0781202e0360180681d1808e78581504208aed803059772e9b63bd7e1fabab80cc19edb65b5ab866f6b3305bd83afb3e895a7748dd6152639a2ca3f860d000b7d1118509656170c0700feb856e2ebe3abc0a780fce38a, 0xbace4c5498e3edf0ee40130038e9a2b7d11030adee9f25958699b86457820748e62d185785e3d19580c9127c17540c59ebf02a00017006ba7d5eee239e1605410822bb609f4e0280220502b14b038044000731880100380c, 0x1b2deef70110000186a01200e010060c0022eef875d3bb8d8c13e9cd3a0540e0d967cd3c0bdbe5301e4e38110017baeb3690380000d82f01a0a81200401801c0e81e01e0b802806bb974db1803e1feb4dbf70eaf7ac145ee, 0x64e07c00007048300060040257700891603800c13e9c698d6f0a4f6b4d7b9beb7b6f4006e46995316f44a848022002ee5db02a3640e5ee03800012007c293d9bd81c00001c0bdbe1e80540002400f77008ddbbc96fb0a4f6, 0x38dd305c01f0003000380c0243500e82f05c0900781e00ce0c4a916c28df566cf66f5d281e82b777d8ba48b8472ad0581c6e1640c0f86612e13c1082333d4c01283ac7c07c006cd5d6094006f261208c0039c0fc084006ed, 0xd32d148b6146fab367b37a0062f83d88c0e80d836ce306eeeddca39cc9c2c29010042000038c000a010060240243500f01b00c03c0e82f22c71f0a37d59b3d9bd5f700604c4ab835f6566fd8a1014d8c0fdb34422c04bbbb, 0xe0dc3f1988ef5a44bb81c61c54e432ec764c040000c00080486a02e0480180780703d6dc4b916b7a71f0a37d59bd2a7b021a72195931b806eeed1cab4e163c4083b90a5990080001800900601d00a03c090d405c0180f007, 0xe0900201100778c13dd7eaf770145e2bdb358e3e14beedf4085e1ba6e0db1dfb03e00060024008030038120540bc0682e03a0780300f38f851beacd9ecdeafb80322cd540fdb7b7a25f4c810056d23b16f113d69446f64, 0xb900880e572776a8d6183803e0000382a00c0bc0681e03a0b80b88ae9bd938370f14beb40e00004801003ddc02375c0fddb038dd48b614bc36f808800018090038c0008046ebddc00778c0fb751b301edf0df03e000060c0, 0xc2a09800791d70adfe3ca004a00002699b93722de8a4046000038240098527b2f60420006002400801c0fe149ecd2894350baf7b9bab7ac3407c000070083000f01b024350035dc02f6f80adb71bf8e9bbb10d32ccee48a4, 0xc756f4730171bece7e1b7d04fa701456170d7d6f75b76ee2d58808aae5d8b863bbe135157eaa3e0d67d6232b0700b0333210a58f76196d1d5043b87827509cd68d4f01227c048000126481282601200364f1ce37d948bb48, 0xe1f8cc477ad0dfdc1158c22d02b70af0bc7b8f883a394aaeed0c025d8fb5c7204089809bc8d5001200002f785e6b67dd0260000162b4f42818b257825000300020070e63500902403c06c0680f018014035dc03e00c10dbe, 0x1800780302f03a01007e3a04e05c6fe9c6fccafa1a7a0d41841300000801c1502f01a07460024018018170121a806c0f00f03e00c10817bb96f86fe3ab7ace7e1b7d04fa7014561beb7bb4edb76fc22873009e9bd92b8f06, 0x14125f5bdc750ed4e005abcca77c7f8dcd40100200003c120069a1445d038ae7800afc8386320b40000601e017b282cf23ae15be3d347f1e4c02c0000141200f03601bb2c5256e2e950838f8ec86c4cf87500b000007, 0xf05dc168efb0580000e80d0480bc1501e1583ab87f6404c0006000c00801c0d80604803c0e82e01a07be1ddcb7d8eade8176fb585c35f5bdc37edbb7e1140981601af0a2b761a9694a3085f8029f0ea06b510f5a9cfb8002, 0x1e07c0182102f772df0df6fa09f4e028ac2d49c35f5b6eddc5ab10114a631d5bd673f0c04802371e8a6d026f040b1688c2df751456e15ec58fbb207c05acac1800000c03c02f65f23ae15bd3cf8e90e4f82d0000300f006, 0x4f6f86fe9c051586fadb76ee2d58863a013b66deb39f866e0188d76561958f033154061ea0300000746000601e015c30d7656c7bb28aa56f1581980001e0a80301eb3e1f17ef64ec40c400007180010060240240181501e, 0xebe429c3b8dd22d1651834c06cc5f770f86bc39622a30700240002400e3000600403e09c0182102f772df0dfd38c42dbb776fa0a2b0b520478e804830b7a0099c802000030038240080746000f00c0c00f80304205dbeddc, 0x1800100f01b0243500301103e00c10817bb96f86fb10b6eddc01022013a66e4dbd0395c9ddaa35860e00100004801c0200c03a078068c005e0180881f0060840bddcb7c37c0102204fa734eb10b6edf5bf63a67d6f6f7561, 0x1842b7b28c91cc1f30ae3d0380001200400e0300e81e01a3001780602207c0182102f772df0df6fa009835a46a409f4e5b6ebfa46dbb776678674eb106fc0888538d68b28c1a603662fbb87c35e1cb115183801200006007, 0x500000300f00a337b2cf81740a00002403c01807805f86df46116815a337b2cf81740880000400e0a81780d03a0b81200618003c0f0176fb693e1e3a04e37f4e69db6edf845452566b1383709c67d8bb270ff5a1bfb822b, 0xedc40bd6a2bf05dc168a73a714435dba80600000382401a0a80d80f00c3000f0176fb691c37c3b7d6ddbb8b51146d7b2204ae5d897ed9f656c78110281cd0431e9b8346768294a5a12b602c82800003c14785d874f256f3c, 0xb481bd15fadf04e1be1e3aec55157ead1b3ec78113a8b127dfe314056e5188b822000090020070360480f0c001807403762a8b5c8138171bfa734e88a6fcdf6d206f457f0f1d4100458f4d1e1506027c11000d93c738decf, 0x781200601edf6d2386f87c27199031842b7b2eb8a7868c4d0310660d40000700c0900f70b02edf4450e6045d3783709206308b40300000b80e80d0480100381218006c0780500c0300f02702f6f86fe9cd3a229bf37d, 0x721f30ab2bc7c0b40c0000480100380c05c0bc6001e00c03c0281d07009c0bddcb7c37f4e33ebeadf6d27c3c756ddbb8b5d3adf84500347205385828e1e1bd1583006bc1b78f4d5fa08acf86a03035c32be819a38419814, 0x36f5cba6218f5a1bfb874d45630b830ad11c06073030c2a9571e9070620958f6c7dae50eb1778028000170d402406c0300f00aeefa61b7b49f0c0c765ac4adc62b160300000200605403c0f63ab7a2b7e1fa2371d8ba4f64, 0xf87692fab860120700a2a353ca840d70e7763250c07c97c7500100000801c090d405e06c0681d0480181700c18007807ddc03e00c108176fb691c3027b7c37f4e33ebebf0f1d5b76ee2d74eb106fc2281c4bb029c39ddf0f, 0xc3bf0bc07694d41995d76eb6e8945e2c7405efbdfbb4a249b2b4807a03ae85d2776d51a28b0c0e02400007008030120060243506001b01f7700881f00609c10817b7cdf6db8df6eec434e0b50056db0cb33c30c1b1d33e, 0xab8eed1cf0b77e6813aa8549621fb18140101c835421e78822578080000143980626858fe30e2f9f47d700140000180f0070241cc1700c01f01c0be17057bc78363323830ddfa754968f00880018001c0780402435006024, 0x236dda403d010039ddf35eeaac9b2a39b0b759dfb152c8a1525d3d0100001502f03a0900380f0243503980d05c0300f0060084206063a1df01c0be176eb6e815f6214ee213def1e0d8cfb270ff5bdc3a483212cb35a403d, 0xc3031d40702f85c15b48e920441900e00001c020240198e966c07b6d6f5ba813bb60240001e18001c020121a80900307301a0b80600fc7400877817bee47203e17250d4010b4abc4ccafadd76eb6e815f49064025c5b88, 0x31beea2f62ec9c3fd6f7034414b1e96d06fc2ddda39030000020070183000f01d01a03c0302f0378e80a0981de47166c0702f85c19749f05d31788ac8e9c3cdc21c77206000004189762e3e5b724050000070240780780c, 0x6f4e274e38b0156cefd8b0653c388b70fb7a4484a10e38c06400007210030020240043bc0bdf780f85f1d0080120380a38bb4a061c92e203295023dc00100000202a05e0340e81e01e01c090d405c0187363a1de0380a098, 0x1778da7dec6f5d5c4b2cdb7a0ac4a159ec5bc405698ec9c19c4696e1f8ced2a09f5a4381e8afee0719dd8c51b64511cd30e16b1cd00cc0340000380c1800900302f0080740f699b6c25877c076eb85d4c3723f97230ea21, 0xba602c003837176dc0d0000180114c11613978404000008030038021de05efb808d32a62db0190160688b09cbc2008000040180a8120c005e034038121a80741700f00c078010efc2e0214c12880fa66db3756e405efb819, 0x336eb1d0d2028025c5818b4a02c0000400e0480f00f018018600ef80e05f0b8020178e80702b013d25a003202202c0002400e30002005004494058ef02f7de03b75c2fa654c37225178eedb4f0116f44a06c2e80683b892, 0xf8600bb01300288f99d375b7571c0181366ecc93b8ebbc204010814000030600030177b00837ac380400000701801060017bef85f1d7c301600ad2afbb76d5ae0001bc2d3f4e014000010120070043bc9281780edd6fb80b, 0xe0a81780d05c0741200f00c0786037dc28ddc96088f87d8b78f49ec9c1b87e33f5acc7b86081841ff12e3ec2ab829843b5dc060000070080900663af8701c0a5b6b7add409dba0280000380c04830002017bef01f0be3a, 0x10038c004806c090d405c0300301e6fb693e1813b74e1db261410cddedf5bbc74dbe9a92cb5ee082e018e99c26a2bbbe0c8e561ac00326e168ae004de080c00001e0180f0050081ce9803cf4e1922d8a818348c0c800, 0x6858ebe1b6fa6a219bbe5d0276e9b274ce13515ddf06472b0d6070b7d24680cf825a34c01e7a70c902e2d8a81832640c80003c0740682400a01b8374d110df7e18ac1d4358dc0a03b4ed25aa285b006410019001bca48019, 0x1bed3809dbe6de21ae85baa6b6eef13776c8cfae9de36b39740c0e6a1e067b16f1ec9c1b87e33117eb7b80c22d185785e3d472a2a803bbf4f990420050000106002400e06c090d405c03c0600603c015bee14b7d6ec0c0e6, 0xd3985e03e1d00a0000380418009002e99b6ca60fe36f7225670a4f6042b8805698c3b6eb4b5f3d393599920902005000007180030020050360a81780d03a0900f00605c03c090d4f8602c0163a028df44434bc29692f85d7, 0x6fa564053910437de7b0943f801405e9c0bed3c49048ba6060000040483000380c024a60fe69900a02c01116010d2dad69cc2e05ee9b4f6e57dc495da6a6dead85c91b80500000404801c6000200ba64fe2980296f40434b, 0x6dee470a4f6b4c08571013bb6060000240200140134b6b40380481400001c12004181a64fe298b6c052deb6f7225670a4f6042b88056a5d3176f51e961e6062f831d69e82408010000010038241800494c6990296f5b7e14, 0xe091a737dc28064000040180900381003001405802baf7899f5e34a80667b61769d6fae8462bb774db200b0000300200718009008018bc4cfaf1a54bae01405802258df9beb75beebeeedb40032000600070480100663a, 0x80340d82a0e60181201e6fb85191b6f5318e9a5de267d78c9635fbf2e08778866ee05aeb819aded92fd387b5f6fadd88836bd93b870c1845a00580000c03e984d0ef0014000040040140863a02802edede101c06401000, 0x6cf759b1881111d91021f4ae4b600580004801c6000c00800807b7d25985077819696c8eebb6fb7c2194c5e2b76ddf1d33ec7605a9ade3aded7db25f9bf4e0ba1b87b5ed207300537009805d00177c440280000403060007, 0xb7731d015b7d6ddbbded67d7b9b3dd66c620444782058b4461545c4bd88c1014000090038c000c0740101e100df4966141101bc7c0620200006000c0080900382a0040780db7dc283bc02ddcc74056df5b76ef7b59f5ee, 0x5c3000780203c048030ef00adf70a5dcb7d6ddbbded1be4b04463a67c056dedee04f587afb67d3ba46fcdd6715d0c4080be1feb437810f04050310349a03e57c706a8bbc4058001800100380c0480480301e004df70a0ef, 0x180034fe029b42d3c0469c0280000280702e0400000500f85c0680000a01d6680b000090038c0008008060ef6fb85096005bb96fadbb7716b7b405e99047726deb43688292fcdd6b48d603c805000090038040180bc0681d, 0x694027b069c69e03809dba6eadef2d909bb0da00a800014042d08140000231d00a00001403c0700e0000200201a090606993f8a61b90140116f5c0b5e0143cf52ea301000006002180034fe7b1011ecb4e61369e02000010, 0xe0346000a02803005805010056fdb4a013d834e34f01d6dee038b003772ddb3a0020001200701a3000500201802c02808694027b069c69e0380adb7b80da000ddcb76ce80a8001800200600b04801c068c400a0100a002, 0xc3576c15b7a6a0087a48166be0cae90116cad02eb006000beef734002c0000482400edd40a800002012eb8090003000400c0160900380d18801402014694027b000ed38d3c0adfb00204edd3756f796c84dd871600400024, 0xa01801366004000035b700c0000180d0020147580500001fb00050000140600300600002815b7401400007010014070050000180200ab7a01c0000b02a0480381003c0500100f010030030c001a0040280a01204c0c5ba, 0x100102a00ef600100000c08021006000018010100180a0c00089dc00800]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 11 11 2047 63 4068 95 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
