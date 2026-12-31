import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (141, true), (31, false), (100, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x6e04b0005e04b0003e04b0001f04b, 0x6e14b0005e14b0003e14b0007a04b, 0x6e24b0005e24b0007524b0007a14b, 0x51063000450630000d0630007a24b, 0x38063000640630004c0630001c063, 0x7c3630007c1630007616300058063, 0x494710003547101802d38b1401728b, 0x556710004967100039671000554710, 0x39a710005587100049871000418710, 0x55c7100049c7100055a7100049a710, 0x560710004a07100055e7100049e710, 0x3d48100035481000568710005a4710, 0x516810003968100059481000514810, 0x51a810005988100051881000596810, 0x51e8100059c8100051c8100059a810, 0x5aa810005a4810005208100059e810, 0x396910005149100049491000354910, 0x498910003d89100051691000496910, 0x51a9100049a9100039a91000518910, 0x51e9100049e9100051c9100049c910, 0x51aa100049aa10005a4910004a0910, 0x51ea100049ea100059aa100055aa10, 0x5aaa1000568a10005a4a100055ea10, 0x59cb100055cb100051cb100049cb10, 0x5a0b1000560b1000520b10004a0b10, 0x49ec10005aab1000568b10005a4b10, 0x4a0c100059ec100055ec100051ec10, 0x5a4c10005a0c1000560c1000520c10, 0x51cd100049cd10005aac1000568c10, 0x5a4d1000520d10004a0d100055cd10, 0x568e10005a4e10005aad1000568d10, 0x5aaf1000568f10005a4f10005aae10, 0x5ed210005ab01000569010005a5010, 0x456618005d46180051461800454618, 0x39a618005d86180051861800458618, 0x45c618005da6180051a6180045a618, 0x51e6180045e618005dc6180051c618, 0x354818005ea6180056661800460618, 0x456818005d48180059481800454818, 0x598818005188180045881800418818, 0x59a8180051a8180045a818005d8818, 0x45e8180059c8180045c818005da818, 0x5aa81800566818005e08180059e818, 0x5d49180051491800354918005ec818, 0x518918003d8918005d691800516918, 0x5da9180051a9180039a918005d8918, 0x526918005de9180051e918005dc918, 0x59aa180051aa180045aa18005e6918, 0x5eca18005dea180045ea18005daa18, 0x460b18005dcb180051cb180045cb18, 0x5dec180051ec180045ec18005ecb18, 0x51cd180045cd18005ecc1800520c18, 0x45ee18005ecd18005dcd180059cd18, 0x454520005ed518005eb318005ecf18, 0x45852000456520004d452000494520, 0x4da5200049a5200045a52000498520, 0x45e520004dc5200049c5200045c520, 0x566520005a4520004a05200049e520, 0x456720004d47200049472000454720, 0x45a720004d87200049872000458720, 0x45e7200049c7200045c7200049a720, 0x566720005e47200055e7200049e720, 0x396920004d492000494920005ea720, 0x498920004d69200049692000416920, 0x4da9200049a9200039a920004d8920, 0x4a09200049e920004dc9200049c920, 0x5e692000526920005e4920004e0920, 0x45ea20004daa200049aa200045aa20, 0x4dcb200049cb200045cb200049ea20, 0x45ec20004e0b20004a0b2000460b20, 0x4a0c2000460c20004dec200049ec20, 0x49cd200045cd2000566c20004e0c20, 0x4546280045ee20004a0d20004dcd20, 0x458628004566280051462800494628, 0x49a6280045a6280051862800498628, 0x51c6280049c6280045c6280051a628, 0x4606280051e6280049e6280045e628, 0x5ea6280056862800520628004a0628, 0x456828005948280051482800454828, 0x59a8280045a8280059882800458828, 0x45e8280059c8280051c8280045c828, 0x520828004608280059e8280051e828, 0x5ec828005aa82800526828005a0828, 0x51aa28004daa280049aa280045aa28, 0x4dea280049ea280045ea280059aa28, 0x526a28005a4a280059ea280051ea28, 0x51cb28004dcb280049cb280045cb28, 0x4e0b28004a0b2800460b280059cb28, 0x526b28005a4b28005a0b2800520b28, 0x51ec28004dec280049ec280045ec28, 0x4e0c28004a0c2800460c280059ec28, 0x45cd2800526c28005a4c28005a0c28, 0x59cd280051cd28004dcd280049cd28, 0x45ee2800526d28005a4d2800520d28, 0x526f28005a4f2800526e28005a4e28, 0x569328005ed22800527028005a5028, 0x5547300049473000454730005ed528, 0x558730004987300045873000456730, 0x45c7300055a7300049a7300045a730, 0x49e7300045e7300055c7300049c730, 0x45aa30005ea730005e4730004a0730, 0x5daa300055aa300051aa300049aa30, 0x5dea300055ea300051ea300045ea30, 0x45cb30005eaa3000568a30005e4a30, 0x5dcb300055cb300051cb300049cb30, 0x5e4b3000520b30004a0b3000460b30, 0x49ec300045ec30005eab3000568b30, 0x460c30005dec300055ec300051ec30, 0x5e0c3000560c3000520c30004a0c30, 0x45cd30005eac3000568c30005e4c30, 0x520d30005dcd300051cd300049cd30, 0x45ee30005ead3000568d30005e4d30, 0x5e4f30005eae3000568e30005e4e30, 0x569030005e5030005eaf3000568f30, 0x45aa38005ed530005eb330005eb030, 0x49ea380045ea380055aa380049aa38, 0x55cb380049cb380045cb3800566a38, 0x566b3800560b38004a0b3800460b38, 0x55ec38004dec380049ec380045ec38, 0x566c3800560c38004a0c3800460c38, 0x566d38004a0d380049cd380045cd38, 0x45aa400056933800566f3800566e38, 0x45ea40005daa400059aa400051aa40, 0x5e6a400059ea400051ea40004dea40, 0x51cb40004dcb400045cb40005eca40, 0x520b4000460b40005dcb400059cb40, 0x4dec400045ec40005ecb40005e6b40, 0x520c4000460c400059ec400051ec40, 0x45cd40005ecc40005e6c40005a0c40, 0x5ecf40005ece40005e6e400045ee40, 0x51aa48004daa480049aa48005ed540, 0x51ea48004dea480049ea48005daa48, 0x5e6a4800526a48005e4a48005dea48, 0x5dcb480051cb48004dcb480049cb48, 0x5e0b4800520b48004e0b48004a0b48, 0x49ec48005e6b4800526b48005e4b48, 0x4a0c48005dec480051ec48004dec48, 0x5e4c48005e0c4800520c48004e0c48, 0x4dcd480049cd48005e6c4800526c48, 0x520d48004a0d48005dcd480051cd48, 0x49ee48005e6d4800526d48005e4d48, 0x5e4f48005e6e4800526e48005e4e48, 0x527048005e5048005e6f4800526f48, 0x5e4d50005a4d5000569348005e7048, 0x568d50005e6d5000566d5000526d50, 0x5a4f50005ecd50005ead50005aad50, 0x5e6f5000566f5000526f50005e4f50, 0x5ecf50005eaf50005aaf5000568f50, 0x5ed550005eb35000569350005ed250, 0x566e5800526e58005e4e58005a4e58, 0x5eae58005aae5800568e58005e6e58, 0x527058005e5058005a5058005ece58, 0x5ab05800569058005e705800567058, 0x569358005ed258005ed058005eb058, 0x5e4f60005a4f60005ed558005eb358, 0x568f60005e6f6000566f6000526f60, 0x5a5060005ecf60005eaf60005aaf60, 0x5e70600056706000527060005e5060, 0x5ed060005eb060005ab06000569060, 0x5ed560005eb36000569360005ed260, 0x566e6800526e68005e4e68005a4e68, 0x5eae68005aae6800568e68005e6e68, 0x527068005e5068005a5068005ece68, 0x5eb068005ab06800569068005e7068, 0x5eb36800569368005ed268005ed068, 0x526f70005e4f70005a4f70005ed568, 0x5aaf7000568f70005e6f7000566f70, 0x5eb37000569370005ed270005eaf70, 0x5eb37800569378005ed278005ed570, 0x5ed580005eb380005ed280005ed578, 0x99462010b9062010a90620109906201, 0xa988201099882010b9462010a946201, 0xbd222010b4e220109ca22010b988201, 0xb4ce3010ac8a3010b5083010a488301, 0x9c904010b50c4010920c4010b50e301, 0xb24e5010aa4e5010bd104010ac90401, 0xba506010aa506010bd0e5010ba4e501, 0xbd107010ba507010b2507010aa50701, 0x628831105a883110b5229010b4e2901, 0x7b4831106b0831107ac8311062c8311, 0x728a3110628a31105a8a31108388311, 0x7aca31106aca311062ca3110828a311, 0x838a31107b4a3110730a31106b0a311, 0x839431109b1431109ad4311062d4311, 0x9b5631109b1631109c1431109b94311, 0x9bda31109b9831109b5831109bd6311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0xbb144110bad441107b4c4110730c411, 0xbb164110bc144110bb9441108394411, 0xbb984110bb584110bbd64110bb56411, 0x62d45110bc1e4110bc1c4110bbda411, 0x83945110bb14511073145110bad4511, 0xbb1651106b165110bc145110bb94511, 0xbb585110bbd65110bb5651107b56511, 0x62d46110bc1c5110bbda5110bb98511, 0x839461109b146110731461109ad4611, 0x9b1661106b1661109c1461109b94611, 0x9b5861109bd661109b5661107b56611, 0x62d441909c1c61109bda61109b98611, 0xa314419073144190b2d44190aad4419, 0x7b564190b31641906b164190b314419, 0xa3584190abd64190b3564190ab56419, 0x5a8e5190b41c4190b3da4190b358419, 0x62ce5190828e5190728e5190628e519, 0x62d45190730e51906b0e51906ace519, 0xab945190ab14519073145190aad4519, 0x7b565190ab1651906b165190ac14519, 0xab985190ab585190abd65190ab56519, 0xb2d471909ad47190ac1e5190ac98519, 0xb394719083947190b31471907314719, 0xb3587190b3d67190a3d671909bd6719, 0x5a906210b41c71909bda7190b398719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x73146210b2d4621062d462107b50621, 0xb4146210b394621083946210b314621, 0xb35662107b566210b31662106b16621, 0xb3da6210b3986210b3586210b3d6621, 0xbb14821073148210bad48210b41c621, 0xa4148210bb948210a39482108394821, 0x7b568210bb1682106b168210bc14821, 0xbbd68210abd68210bb568210ab56821, 0xbb988210a3988210bb588210a358821, 0x72927290629272905a927290bbda821, 0x7ad272906ad2729062d272908292729, 0x62d472907b527290731272906b12729, 0x83947290bb14729073147290bad4729, 0xbb1672906b167290bc147290bb94729, 0xbb587290bbd67290bb5672907b56729, 0x62d49290bc1c7290bbda7290bb98729, 0x83949290ab14929073149290aad4929, 0xab1692906b169290ac149290ab94929, 0xab589290abd69290ab5692907b56929, 0xac1e9290ac1c9290abda9290ab98929, 0x8292831072928310629283105a92831, 0xbad283107ad283106ad2831062d2831, 0x839283107b528310731283106b12831, 0x731483109ad4831062d4831083d2831, 0x9c1483109b948310839483109b14831, 0x9b5683107b5683109b1683106b16831, 0x9bda83109b9883109b5883109bd6831, 0x73149310b2d4931062d493109c1c831, 0xb4149310b394931083949310b314931, 0xb35693107b569310b31693106b16931, 0xb3da9310b3989310b3589310b3d6931, 0x629283905a928390b41e9310b41c931, 0x7ad283906ad2839062d283907292839, 0x62d483907b528390731283906b12839, 0x83948390bb14839073148390bad4839, 0xbb1683906b1683909c148390a394839, 0xbb988390bb568390a35683907b56839, 0xb2d4939062d49390bbda8390a3da839, 0xb4149390b3949390b31493907314939, 0xb35693907b569390b31693906b16939, 0xb3da9390b3989390b3589390b3d6939, 0xab14941073149410aad49410b41c939, 0xab569410ab169410ac149410ab94941, 0xabda9410ab989410ab589410abd6941, 0x5108200049082000410820ac1c941, 0x4c082000690820006108200059082, 0x6d082000648820005c08200054082, 0x5a102000521020004a10200042102, 0x5b9020004b9020006a10200062102, 0x5c102000541020004c1020006b902, 0x432020006d1020006510200064902, 0x632020005b202000532020004b202, 0x6ba020005ba020004ba020006b202, 0x64a020005c202000542020004c202, 0x63b020005bb020006d20200065202, 0x5c302000543020004c3020006bb02, 0x4c3820006d3020006530200064b02, 0x6538200064b820005c38200054382, 0x5190a0004990a0004190a0006d382, 0x4c10a0006990a0006190a0005990a, 0x6510a0006490a0005c10a0005410a, 0x5298a0004a98a0004298a0006d10a, 0x4c18a0006a98a0006298a0005a98a, 0x6518a0006498a0005c18a0005418a, 0x5c28a0005428a0004c28a0006d18a, 0x5b9920006d28a0006528a00064a8a, 0x541920004c1920006b99200063992, 0x6d19200065192000649920005c192, 0x4c2120006ba1200063a120005ba12, 0x6521200064a120005c21200054212, 0x5c392000543920004c3920006d212, 0x5ba9a0006d3920006539200064b92, 0x5c29a0005429a0004c29a0006ba9a, 0x4c39a0006d29a0006529a00064a9a, 0x6539a00064b9a0005c39a0005439a, 0x5c322000543220004c3220006d39a, 0x4c3a20006d3220006532200064b22, 0x653a200064ba20005c3a2000543a2, 0x5c32a0005432a0004c32a0006d3a2, 0x4c3aa0006d32a0006532a00064b2a, 0x653aa00064baa0005c3aa000543aa, 0x5c3b2000543b20004c3b20006d3aa, 0x40006d3b2000653b200064bb2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xe4000000cc000000bc000000a4, 0xe0c00000df400000de4000000f4, 0xe6400000e5c00000e3c00000e24, 0xf3400000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f4c, 0xfdc00000fcc00000fbc00000fac, 0x10240000101400000ffc00000fec, 0x104c00001044000010340000102c, 0x1084000010740000105c00001054, 0x10ac000010a4000010940000108c, 0x10e4000010dc000010c4000010b4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x115c000011540000114c00001144, 0x31d000000ee0000015d00001164, 0xfe0000046d000003fe0000023d, 0x325]
private def sub_c_0_0 : List Nat := [0x12b2764ea96f2b0004ee9d72da560009533b2574ab0013b6554a995b2a4004ed9552a6564a90013b654cab954002754a89532aa548009d52a254ca90013aa544a80013ce4849253f3d00049492b3ca79800542a7a494f2, 0x58e531638000a40b5602c000014816ac658c00159cf15640b416800958ac9598520a4002784eb566acc004ac5652f2560009d73c1592b20012b275cee9772b0004ac9512ae5d4ac0012b2764ea9732b0004ab9512b25c4ac, 0x574b0c7b840296aad56cad1ac358004f047cacd62ac605aaa561840560ab47c0ac5712b40023e58cb015fac5296b14002c6564acc1f83f000b2964a3e47c000294ee592b24000529dcb2965000566ac842084000b19602c1, 0x9512fcc90009573a8c94be324002774eb97a648002c71ac6487bac4298b065714c0000fd5ecae000b1904ac1000b147c94c00021278cac580b19588f7214b056214c1ee000422b1324000422c058cace78a3e07eb14c9193, 0x5668f96302d582b2964ac308052d568ac57eac07c10b570ad45e0ac0000fcc94c6582000c92b2959314c90003253ae774c4324000c94ea95730cc90003253b2544c2324000c94aa9db304c90003252aa76cc0324000c94ec, 0x578ac0002bc9672d15e00007f3c65aabc0012ae762b0960ac0004ab9d92a657ab00005305e14b0012b1648841562b0850bd5562f00023e58cb0161cad2962b00023e566b196003f9e0b0c2014b55a2b15e2a91562ac002c0, 0x5922f654800578afd62000108ab95f800296ae89c2bc000b1564cf0108b01609ca55e64d6390c55625c9c17f56e4e00014c12cae8004f0592b04422c0178ac47b90c560abd5489617aadd5718112c0001fab0582aea58cb2, 0x5864e1572c217a25d562b73000b8004b09645ea598003cf2c55e2c29640015d0d6962002572c41ae79c004f058aad016aac55279c172b81aeab5550e81ae000424eb568ad0004ae95f2c0004f05592bc002c42992a657000, 0xb00b716e0011de3b4784fd2d0004f39e92cd5549358600074179554001601792f2000a60e81d00005e09605c3a0000845933c16082e270729572af17a25d562b75543a01700058aad1632b347c21164cf058235817040, 0x13c157cbb00052d5d1ca97400276cef2b2564004b596d2de5c1411c24b9ae4b90013b65512e25c002544ed1c2384004ed956504a08009513b46e4b80013b65512896e00276cab27b2d8000e89652c25a16e8f51e4b7cb5, 0xb93d4004c69d73b8002b40b73ac004c498aab663000588ae8a589798a00261cb22964de6200097d306612bb986000a5aba397308000e897f3026080058039e600001d0ac25f8009792f65f000592b2885cbd0012ea5dcbc, 0x8833fc004fc9fb2d27f0009513b076cfd0012fe7dcfc0013c4774fb0013de7ccb49f40027c4f99f2002789879f20027c0e89933e0004bf98f3e0004f1325322638005820fcc94c7324002554ec30d3dc004c69eb3d8002b3, 0x764c38a05080012724f2a3938000d7a237a741c0005235e88d39bd5a0c0022541248b414002b256619433c4ea08002764ea9df2aa7698511049d9a503000b25155020012b1145010012c259158a00001652c942684c004dd, 0x48b42641c67489376114194a6a052b42c85a9f285000528a4e41d090012a9652b495821276ca83572864e47d26614083b0e5fa37a3e8009553c51f05205b3be55ced564acc422c6580f4cd5ca19384cce299074eff49e07e, 0x566ad164aca9e06de24c114511389c2ae12e2f5560d61aeb08c02b7561322649ca55e42c73abb55a431154767a81e94aa4582541e8447da141411ca2263d42d49c228d11226ece69bd39670d0800104624a42a160014ac57, 0xa08e68731e208bc8720e5939428002b4592b28424f05801411ca2261cc78bb1778d1438002b4592b2a784ac5641411ca22a1919d8f04ba1a00164aca89c8ca85c6889108a734dd9cb37a70d0c000b027899258221256052, 0x8930451444ea08ab85ea2aa1b42633d0a463428002b2594ad277cea9e142623aac8af42a41c870989126ec419bf08a0cc2399538129a560ba12665c365cd3312b8cf5cf428002b3568b2a782c99db2a1582af0f49160950a, 0x9df3b6543d556039cbd87e61cc78bb2a36d0e9c6dd0d0012a91f4498226023b1ab9424cce29ad74f432239648211212250c0013aa782c9954aca562b055e4311422a8ec226851ab9426b6864670968c63ed0a00021164cac, 0x9dab1959ac0108f55580e78ec4a0449868ce12d18903a1b2728793c1b6ecdb414407a5d98750d0013be55cea58cb019a09ca1eecca350f0008fa783a7a1ca8d8f50f000b295a23e0a01fdd3d0e000149592b31093c16023e, 0x9338265c362c895d9a2e718b24e6628190f428004ec9db2a8422c99e01491f4ef9573a9632c07ab046272ae17aab0c0476250224c350da1703e114dd49b37a70164668e9c4e146767434004ec9d52a8292b29593be544ab, 0x8934168344e03eadce5508a15428004ec9db2a8422c05933c6562b2594ad2784ef9d48a22701f8930455790b56039d5dd0455c2f55622a8ec4a044986a1543286d0988f19d18c579069126ec4184506611cdf99494d2b05d, 0x5583586bac2300add580e75766dd1422a8ec4a0449868934289698b37c6fd9b48911b428004f1324ac2644c92584b4968009553b49592d90a4b4002c15653c564cf01092b0dba28270ab84b8bd5583586bac2300ab682411, 0x25b43634b433146f446b939124f0472b915b43d34c577df4185244aa200022644781f38120cdfa1e0026fcdd9be00162caa9d462cdf9be66d22446d0d0013b276cac582211604f0592b2962caa9d47295790b270ab84b8bd, 0x44741a83bd5895049192508cf0611fc2284894a8900089903e704df9bc94a125110013b256192594b00422c99e13c6554ea9df2ae7682d58c5fd570bd5583586bac2300ac073aa9216aec560979913251422a8ec4a044986, 0x5c72cbf97f0012b1600845933c15a2c51ac8a91417f55c2f5560d7158b0a85097300ab682066041442895138d319d4a17f0012b029231524f52898005932b11422aa229a68945da2400256052592b2915228a1e9a62b9af, 0x60e09a8a0009e0b24422ca5682585e1381acab85e8d7584ab234a934851a2120499bb440ac39360ee318001b03600278ab229e909c6300848072880008d319d4a50a0013b6754aa9d8b26562284551d8c308925140c5e1b7, 0x1acab85e8d75840b9584c899272c739ca55e42d5d92d314e4e8a8009e0b24422ca568b0276ac58930445e096270ab84b8d617a35d611cb05cac0739ca55e42d5d93755b19e8501b52708a44c689ba1242db002af10ca6b93, 0x13c276ca8558aa46f0e090f211495170013c1648849e2ac84b0bc05d4589c0d655c2f46bac2558bb9ac82527ee4ca00009573b5632c027e50243c882ee4fc004f15603c46fb93a2c002782ca580649648849e22585e138, 0x9573bc424a89d92a959cf09e2ac96302d138ab9638bd5584fc44457a2ed64760db942aa48610b616e5c7a02931ed762f45207aa4a4117788ec69e20252947f15f3eb15a76d5c5190013aa77caa9573b44e088262511e1d18, 0x6baf601eab50012aa754ab9df3c1632b31382209997ca30f0d8dc9f07b464000849e12aa754ab9deb2960cac5932844e08855cb1c5eaa9216ab0c013f7642ca31c57162ad68bb591fd462568ffa327295a8005953b564cea, 0xb05604f09d52ae76cef958b24424f1564b15652b49513b25505258cacc4e08855cb1c5eaac1aeb08c04ad396aa48589756eac073abb55a7289fab57642ca2bd176b236c760fe1ff465cbb0b0520a82849e8a43d0c7a92, 0x9d52ae7788458ab181f89c110b1c6b2b11eeed07ca0957a0fc004ed9513b277caa9e2358760db35e6ae50c9c266641cbd1a0013b2754ed954b26564f15648a115476250224c333412c5fe818d61784e025825a0ee4d5ad19, 0x1643f87fc578b08cdda0009e13b6542ac5523787048457a002554ea9573bd632c01382209997ca30f0e4f94641200276ca89d93bd594f11092b0760db70ce4c1298a1eec2983a3108ef4c7c8005653c41298a6323dc004aa, 0x4729b53394a7111a22da95900640ed3c33f8df5ef1003f800276cef108b2678ab258b3c2544ec954b19598ec1b6b1e2bb976168cc1482a63527a4007a1e863db635d07b470002ca5693c0bb84c63546c004f0958b245eaa9, 0x5932aa764f10a4b1951a3971147607a4a29e82e6eb82882608e7bad797278c83c37aa7be8e80059214936c688d88a93e9b57a5474002c90a514e23c584da99e3446c4549f4dabd26fa00164aca9e32b119c5388f161e22a3, 0x1106b5e0d1fa400dcff27e62f484c826b7db1a4135210013b2552c593d200c78267db484004aa9d52ae77cf058cacc4e088782c601bd2000014964aca89ef4914d1f0012aa754ab9df3c1632b3138221e1b1b07b478002ca, 0x99239ce29ac74ef0427907440bf43d0dd6d548a9013e4fce90770009e2ac0770dd70c374004aa9d52ae77cac0a4270441cb39547630d1e38b4863446ca448a0dabd2a3a0023446c4fb488004aa9d52ae77ab358d3c56289c, 0x81f42c770009d52aa77ab311148290b6a0f5480002b2632c5c345210012aa754ab9deb19602c95948f84e08878348a9013e4529f9d25200012b1581001ba374004f13252aa754ab9deaca56084566b196023e138221584c8, 0x9d52ae764ef580b06780849db2a278ac9594ab9638bd55835d6118095a25d5bab0396aa4858e75764b55abb41d836c4e088991325569ca27e4328dc851bd470fe37da3a99d354468a5168770dda404a4c39b570d1b1149b6, 0x895158ff5240012a8e29ad93d1ecd5d230012b0292b2566b00241ac440f543f26b63312a090562a2c02900009588fa78ab4566b25654528b46b1103a77101fc7ab190981e9b626b8d66d914c118d490927425a38000c94aa, 0x568221572c717a35d612ac3012b44bab7396aa485ab01ceaec96cc8992ab49f92930e6d5c33944d347133d20a1d48d8cd240994969000059320224aa34e11fa36233a4a002554ea9573bd62ab358c270443c36320983d3eb, 0x954270442ae58e2f5560d75846025693fa46f0e935278d06d89547830ce5292269a1d498002b4592b29632b30a45dc2647e6328e41ebd5a4e00164aca9011a551a708fd1a119526000649602c19e0b24424ea9553be78aca, 0xa4d49e344772ee130c308925119dca3864d24068731938b155d39075fa2e14aacf8941ca08a4648909e930009e0b24424ec954ab9638bd55835d6118095a6b4db12a8f11a4c3394a489a6875270013c1648849d52ae77cec, 0x5586025689756e72d5490b56039d5d92d56a36c763b41dd4815693fa4c6de3c46930c4a1c322a8ce8c919c688ae6b534d24a1d498004f09deb295a4ec9d52aa76ac947d2b0422b3110ab9638bd55835d6118095a4fd5490c, 0x950b19598ee55cb1c5eaac1aeb08c04ad12eadd581cb55242c73abb25aad5da0ec1b6270442ad27f482235264cf15dcbb0b0fe0a64f48031e3d14abc36d80f4770009513bd602c19e0212764aa9dab2964aae58e2f46bac2, 0x1572b4850bd5562ac004aa9d52ae778849e0b2964ac158cb016389c110ab85eaa955835d5e90b5846009fcad39625d5bab01ceaec96b591dc4ccbe51878727ca30ee0013aa55ced9deb01652c15933c0422b49e2aca554ec, 0x5953aa55cf05932a2764ef9e2359638bd1ae2b09c2c25584fc4e1cb55242c4b98056eac073abb25a2215eb591d836d04cc8992ab4e512930e6d5ca0b2764e1a9051b3f8df68ea674d5470770005812b16488458e3b8c0938, 0x1acb1c5e8d71584e1612ac27e72d5490b12e6015bab01ceaec9689c110f0d5eb591d836c55cc8992ab55283d544822403198a4b203c8263024a4c39b5a48e51339810013b25546836c7f63c3eb30c604001929db2a960ac0, 0xa1439c42694d00a63f26d4df144770009d92a95a2ca0a4b251f4463011a0db12a8f11a4c33860928a5114677aa8cd33c5da2103e112689bb045d3a4d254000c94ed9513b2554ea9573bd60ac05953c164ab358cad162cf1, 0x5762ac771af38948c558009db2a2764ac9573aa554ef582b02782c9594ad278ab21acb1c5e8d71584e1612ac27e72d5490b12e6015bab01ceaec96888138af5ac8ee88c3f9d90ec1b62ad04aad3946049517709946e33b19, 0x17a35c56138584ab09f89c396aa485897300add580e75764b4440df6b23b06dcc8992430e219056ae5c25a31164e20279075fa3b8002c05953c4c94f0582b246b2c717a2b04baac1ae4e16118056eac2644c9396aa4858e7, 0xa371741e0009e264960ac0594b26784aa156359638bd55835c5613858472d5490b12e6015bab01ceaec9f92d413322649c51dd27a919ab36a6de3c0ee00064a76caa582b01654ea9573c164ca89d93be78ab29582106b2c7, 0x9d52aa77ac65672b1590881ac0f55131956a12c950009db2aa754ef9e12ad59ab40a53b2544ac58c0b564aca17aab09f89c110f0dac8ec1b6aa485abb4124306b9fb7d63dc2803d078db1ec2be1e88c456b885722c87f8b1, 0x9573bd60ac05953c2764aa9e32b1648d658e2f46b8ac270b095613f396aa485897300add580e75764b44e0881dcf0c558df6b23b06d976413322649ca36a6de3c1860792709536c93e3d483b881643f87fb978989bc1e000, 0x7b03f87fa3a8bc604004ed9513b2554ea9573bd60ac05953c164cf10a52b06b2c717a35c56138584ab09f9cb55242c4b98056eac073abb25a270443c31bed64760db2ec4a9b60f520ee21ec0b246312c950003253b6544ea, 0xa3c90126414078001652c99e12aa754ab9db3be764a8958aca4e09c110d646dac717aab06bac255242d5da09301159b60f43022c9353b2a1c12d8c9810012aa754ab9db2a2764ef0a52b1648ec1b6270442c772f12d18bb2, 0x5764b5e1d1828d280558005833c1654aa9d52ae77ac058cacd594ac592270440d658e2f4561cb55242c4baac1ae4e16118056eac073abb55a7289f92d4122ac6f9766b23b9e183c2546041eb19096ad5d90b21fc3fe09c4b, 0x58e2f45609755835d6118056eac2644c9078e4c128f761414118ba507800276ca89d92aa754ab9df3c1652c91092b160ac6580270440ec1b6ab85eaa955835c5610b218ac46b03c39625dca2c21166dd1418027ed15580e7, 0x110e18739cb0783b89f976786ec825a3163315c1ea23940db1c40f407800276ca89d93be78ab21092b0760db70ce4c128f7614c1c23a3174a3b8001929e0b0564ced9513b2754aa9df3c559084594ad2560881d836d570d6, 0x5846005609736e22da2ab0991324e590b1ceaec440f915637c9683c078002789929e0b04422c99db2aa754ab9deb01594ac58cace764a81d835963aae17a2b0db89755835d6118056eac2644c936b1e0940db1166199a09c, 0x13c1652c09e2649648849d93b65512830c2585e1381acab85e8d75840b9584c899272c739ca55e42d5dd1a0780f0004ea954b01654f1324b06782c91092b276ca89d93bc760db70c0fd570bd552431588d67288a1560d7, 0x270359570bd1aeb08e582e56039ce52af216aed5610c2814641e267a274168450607f4323e847000acc2909617872d8c83f60e11c35bd507e002782c9108b01632b312c2f09c0d655c2f46bac25580b89f9767871581e83f, 0x9384ccc838807800234c67a1406d49c0f4d29a22e81b0013b276caa5932b04b17f1786dd1422a8ec4a0c3514a2a11c238009e0b29600849d93b6552c99d52ae77cac12c2f0dbc498228a22722a8ec4a044986668270bfd03, 0x2506182381ba2a0f00d8009e0b29601921093b276ac99593aa55cef9553c423a284551d89408930ccd04e0962ff40c5e1381acab85e8d75840b9584c899272c739ca55e42d5d90c2814641e26a4d344e27d0607e6ae3eca1, 0x2780b95817f1b60f1d913fa0e6dce52af21842ce5c574d49a5ea44781f13c3c2ee1e2cd8510a4912ae15ca4114737620abe84880ce8be41324e59883f000aca5604b206bb81e0009d93b6552c9958258bf8bc36e8a115476, 0x7941c9c0d655c2f46bac239639ce52af216aed5603fa269a8b1c4c2c918e269ad444f4c1f8005952a277caa9d92b2782c9108149592b39e20b5632c59d52ae768961784e06b2ae17a35d612ac4508aa3b1861124a28181b, 0x27e2883d2d908e002754aa9d8b26564a89db3bd6001b1b6258bf8bc36e8a11547630c2249450305cac0e583c07f4222716307e002780849513be76cea9553b164cac580b284b2284551d8c308925140c5e02e5605fc0d8db, 0x1786dd1422a8ec61844928a060b9580e7394abce583f8d311a33d0a52658e44c6809211c822ee6b2da01c83f0013c1652c0592210294ab9d4acc5e096270ab84b8d617a35d611cb05cac0739ca55e42d5d93755aab1d93d4, 0x3142364488e56c2b55f0ab7be0e0523fc4d458d7cc0e21d374ca9e96a806c004f05652b164aca1082585e1ca55e430172b009640d192f988e9a4558009e13aa554ec9592ae544ed9deb01652b4592b195981b1b64f04b17f, 0x83113d3403f00064a782ca9d8b26564ab9df3b6544f19553a95a2c60a40b56008412c5fc5e1b74508aa3b1861124a2819381acab85e8d758472c172b01ce7295790b5764de644c921825c0d93c1b60fc96d0d8d3125a19bd, 0x4d30da16c475c6a0d2f9b418b0ee49a8c0f629d8fbc907c0f8000849e0b29604ed9d52aa762c99593c4c90961780b9584c89928a0dba2a8ec6184492839639ce52af216aec9c0d655c2f46bac225b436349bd89340e2bd06, 0x564acd634f05682585e13855c2f5560d61aeb08e52af21842c172b01ce72d5da284551d8449b726e4b49409730d435a1cc89931a4de88d9122395b0ad57c06a2481b2ff03a1142483258d29a5237274cad42366e0fd2b049, 0x25a4a04b986a1ad0e644c98d26f446c8911cad856abe89206c7617fa064f01f4dd07e29d34af96f40e01f00088f03d208a70013c4c92b456132264cdd32a439aa2e90620fc001929d92aa564ed95621164ac09e2b2a77cea, 0x55c2f46bac225a65853a694d0c283c05490eba520c229bc3667030089a124560009513c4c94ec9d52aa562c058cb2a782c99df2ae768845682585e1ca55e4308593855c0b9580e7396aed1422a8ec224db8d617a35d61137, 0x55c2f46bac225b43634c4926e25da188d159376118495ac270864c89926f64488e56c2b55f0ab35e88dd2bb3288518a2ca01dc002782c95813c4c9084564acd652b412c2f0172b0991324dec8939639ce52af216aec9c0d6, 0x83212670253372c1d3407388e3ba2ba5686d0b541a5f3690ed4607763e0f8004f1324212784a89d8ad1654aa5932b2754ef9573b5632c007c8a1154761124a04b17f30d40c0d8ec1786dce582e56039ce52af216aec9c0d6, 0x13c4c92c01093b564cac9513b277caa9d4b29592b49e006c760962fe2f0dba284551d8c308925140c9c0d655c2f46bac23960b9580e7394abc85abb26f3226489725b43634c496866f446c8907c2b26ecdf84703a11424, 0x12c2f0172b03960f03c3d41f20022744c4d23b8002c00a42585e02e56072c5603c2ecf50560009e0b29602c9108acc5e096270ab84b8d617a35d611cb05cac0739ca55e42d5d93755b1a55eaee6d01e8560004d499e27077, 0x5dcc1c249458229482d99e844ba48712a0013b6754aa9d8b26562284542585e1b71dc1dc1f47630c224945033969a68940f14e94a734249cb37a70945000b295a4dd84703a1142409299d838f98d319d2112a000ac959852, 0x8d311a33a93a1299e341ad444125e9b072081e9b41450013c1600849513be754ec9db2a964cac594ad11422a8ec4a0c3089a062585e1b72fe06c7603e2541dc9c2ae12e3585e8d758472c172b01ce7295790b5764dd568f9, 0x270ab84b8d617a35d611cb05cac0739ca55e42d5d93755a4aa34c6728b41e83104894bb83d12a0013c1600849db3aa554ec594ad164ab38ec61844928a062f04b13855c25c6b0bd1aeb08e582e56039ce52af216aec9baad, 0x81e29e6ec2483294ce995a4accde1b0d01a0002782c91082585e1381acab85e8d7584ab149c472c89a6704119be910a28009e0b29600849db3aa554a89d93be562c95668a04b0bc36e1dc1f01b1d85fd1547630c22494503, 0x1ce7295790b5764dd5692a27834234c6728b2263404908e411773680f411c002c91092a2764ed9de14a55cea58c0b67893ca063b03b8ac1dc2585e13855c2f46b82e56072c1e0f97a8ec9770f166c2885248957251624a69, 0x9553b164cac07c2585e1b74508aa3b1861124a2819cb0ee11e8551308e002782c01092a2754aa9d92b277cab9dab295a2c95668a11547630c2249450312c2f0db97f0363b01f0771583b89c2ae12e3585e8d758472c172b0, 0x13b6754aa9d8b2a3b1861124a281c4e8989a231c4d35a889e98f90013c1648849db3aa554ec580b2a3b1861124a2818961784e06b2ae17a35d611cb05cac0739ca55e42d5daac2c7130b246389a6b5113d31a000276cea, 0x254124a29809bd38270ce53033986800014e9a208c4948860400422848948c00009bb08ca2800108b2a782c99593be78ab29573a95a29246340c4b0bc394abc8610b270ab86b2d6138ad5d930704acd8528a257d2201c12a, 0x7c11c68457a0e0f234c468cea4c824898d0bb8248260f4da0b1ad6138d649f8a266c06c004f05813b6754aa9d8b26562ca56811c1f0962fe2f0dba284551d8c308925140ce582e56039ce52af216aee85231a2741c680f9, 0x82342c2d99e626340004df9bc60023800568b282483e0013c0424ac9553b6764a8592b295a2c5566b0277cab9d48a1154761782589c2ae12e3585e8d758472c172b01ce7295790b5764dd56aac30c2249450336e5fc0d8ec, 0x580b24424f05682f04b13855c25c6b0bd1aeb08e582e56039ce52af216aec9baad638c5c684dd9bf08a7050b0cc3e4002ca580b24422b49e02f04b13855c25c6b0bd1aeb08e582e56039ce52af216aec9baad30137a70066, 0x17a35d611cb05cac0739ca55e42d5d93755b19c9406682342e114dd0b667989928000b29602c91093c233c691782589c2ae12e3585e8d758472c172b01ce7295790b5764dd56b1862e9a208d0b0ab089884dd33c4a0002ca, 0x58021164ab29e0ad2560520368a9140bc12c4e1570971ac2f46bac23960b9580e7394abc85abb26eab62bc5d25012d8e317a0819a08c49a17416112739ba82a2b19e796914bf800594b01648845693c05e096270ab84b8d6, 0x5764de644c91f25fc940787a81953396363115d342237a6710e33a793c4c47c8009e0b29600845932b1592b30368a9140bc12c4e1570971ac2f46bac23960b9580e7394abc85abb26eab4bf8770971a49407a8b85fc002ca, 0x67f1246e13d250e58130f05e03e4004f059221276ca812c2f09c0d655c2f46bac25584fc6f35b2500027899259421164cac0a4ac959ac09e08fa554ed4508a823ce00362f04b1381acab85e8d758472c172b01ce7295790b, 0x2c83b1cb17f0013b276ca81da3719b0ed0013c4c94f0594b00422c99593aa77caa9573b562cec9512251422a08f3804b0bc270ab85a81b8ec25c6b0bd1aeb08e582e56039ce52af216aec9baad9913247c98511049cd49a8, 0x8924f06dd050f4d609f2d927c002764ef9553b44b0d61784e0c292772c7f0004568949ccc3800564acd604ef9d92a84b0d61780b89c0652c65fdcb18530c001648849e13be764a812c2f09c0d655c2f46bac25587298c2ed, 0x3960b9580e7394abc85abb26eab43350b1a108a6e8d000111e07d0b2fe002782ca59221278ab25692ae77ced950acd632c01782589c2ae12e3585e8d758472c172b01ce7295790b5764dd56c5730c61cfe17f03e199cb411, 0x5cc82e1105c000b29602c91093c55a4f0958ac823ce01782589c2ae12e3585e8d758472c172b01ce7295790b5764dd56aac03e198bf96470e34233ae6096618002b49e0b29602c910811e700bc12c4e1570971ac2f46bac2, 0x9553aa77cec950acd5a0529e0b251422a08f3804b0bc270ab85a81b8ec25c6b0bd1aeb08e582e56039ce52af216aec9baad991325564891f24b4c488d1da4f83b9a830cc61769644d23b1c3c1189265d8805c0b6155e5cdd, 0x2fe9194a1646380982a8f970eff133b0129c534c04451f2002782c9594b02789929df3b2550849db2a04b0bc05cac2644c937a72c739ca55e42d5d90c2703b0c2d1362099ccf3015e7376208d81f200278992594b00424ac, 0x592b29604f008f3804b0bc3960b9580e7394abc85abb1f29a0d4b181f2001652c05932b2789929e0b142902d1093b44b0bc05cac2644c9a146f54923108f3809c2ae12e3585e8d758472c739ca55e42d5d93755aab208c49, 0x62ebc0441271b8b5868000324b29600845932b278ab256814816cf058a8a1150470362f04b13855c25c6b0bd1aeb08e582e56039ce52af216aec9baad9913267005ca148c5491bd9103e68201f0cc341fe4496380982e000, 0x9ba9a22ec54462a48dea404452222e0671a04f829986620f4ccd05c0013b277caa9da2104b0bc05c4e0c292770ec04a71860013b2754ef9553b65431730a22093b875ad45c6e2f027c002764f15653aa77caa9db2a078025, 0x1ac2f46bac23960b9580e7394abc85abb26eab4df079526c71040009e264a782c05922115a4ac594acd5904912c2f09c2ae16a06d1422a8ec25c6b0bd1aeb08e582e56039ce52af216aec9baad9913242e44681d13a260ee, 0x8ec4e06b2ae17a35d611cb1ce7295790b576ab07c8d081c3b89f4dd48014cc331024cc049e0db764bb49fa091da3e4000845953c164ab412c2f0e52af21842c9c2ae14a0e15f209000b29602c9108ad2780bc12c4e157097, 0x991324dea318ec4f8c318524ee1c7c800592b29604f056411c4b0bc3960b9580e7394abc85abb6309a27040e9ba14d20b108346792c41c30c002782ca580b26564f1324ac8424ab9df3b65450a12c2f0172b0991324dea31, 0x5587298e3172ee49cd530a27c000c92b29e33aa77caa9db2a23b0961780b9584c8993428de8f904a3c58baf011049c6e2d61f2002564f13253c1648849d93be554ed12c2f09c0d655c2f46bac2559429490f990e5dc172b0, 0x8d21e01293d7a86183bc6a8ae9cd11c81800f61521c431f2789e8009e0b24424ea9df2aa544ab9da2585e1381acab85e8d7584ab0441273547f16b1771b84f64392827a00164cf09df2aa7688412c2f09c0d655c2f46bac2, 0x561322649ca6309a27040e0a6655881860002585e1aa3f84f8001929e0b00422c9958b295a2b39e2ac8168529d92a91422a0362585e13855c2d47cc7612e3585e8d758472c172b01ce7295790b5764dd56cc89924f83c84c, 0x9573be76ca8108b191422a08e2585e13855c2d40dc761ac2f46bac205cac2644c939639ce52af216aec860f927a4b4df4693144f98c1864d29a1854e027836e072f95da0fc76abe11c2b55b03f0013c4c94f05642585e02e, 0x83817d2c31d5ce3e57308c6380fc002ca568ace78ab20a40b42607804aff07c800594b01648845693c05e096270ab84b8d617a35d611cb05cac0739ca55e42d5d93755b0692c41c0b66798985b000b29601925932b278cf0, 0x9573b44b0d61784e1cb3ef278230002b358c1002e0005812b164884594ad162cf00922585e13855c2d40da2a45025c6b0bd1aeb08e582e56039ce52af216aec9baad08e171044698920fe820660414467040e9ba16d29241, 0x58d3be764a858a8fa55ced454821400961784e1570b545025c6b0bd1aeb08e582e56039ce52af216aec9baad08132264c478cf1a934a922ec1e22bb1c5cc88d3918a11a23a3e2b615a290460ec0402add540c288100004ef, 0x4508aa3b0d617a35d611cb05cac0739ca55e42d5d937991324de98a27cc6134c574469c9d508c5da36c76387118002544aa9d53be55ced1b83b446c7c262511d989c278b5846000324b2a56084592b01592b39e13c6554ea, 0x572370002c99582115a2ca9d93be554ea0922585e13855c2d40da284551d846486312234768ab5dab344408c0013b677cec95036c76387156000c92c05932b0422b45953c67823e9db3be764a807e1244b0bc270ab85a81b, 0x4511d84b9cb05cac0739ca55e42d5d93755b3226488c0ce0806e18a313218460005813c0422ca5932aa77cab9dab1816c4a4642585e1381acab85e8d7584ab0bb9cb05cac0739ca55e42d5d8ab70e49c9e3667be3b45208e, 0x56039ce52af216aed341a9630618002b456619833c4a8243726ecde47f3822313d00103a114e048337c6e000324b02564f0108ad1652c9566b1678cec95406c2483f0808c84b0bc270359570bd1aeb0956177454821400b5, 0x5680fd4004912c2f09c2ae16a06d1522812e3585e8d758472c172b01ce7295790b5764dd5690c0808c84613d30d43c6e2699ba90612a510b455d89adf6022189393c56cc5dd90ad070af824800592b29604f012c2f0e582e, 0xb14140280013c4c19570013c18993d00021182927000b00ab90c000acd5905a0b4002544ed9de36c6d8009db2aa779272160011f3a61ce001652c94642f4002c9218230004ac592b29592b35813c0424aa9df2ae76ac6, 0x566ac83c07800140a6e8a709206c1f20807ea0280c761782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56cc79932bcbb8bd48239e0d42521636cada594a2168862ed85a49c9ecfd9709eccf15771d0ac14183, 0x1aeb08e582e561300e54bb97aaec9bcc79932bc461838d41e11f992447094ca88e426948ac2b64502b48593c57cc41d68313060015a03106200276cab9de4f09e00058c2b45680047ce75140009e0b99118009e0c70c9000]
private def sub_c_0_1 : List Nat := [0x4a45603028106aad9144701483446d95b454b6881cb896cdd86880095840c8180047d0211500058c29052000566b181a835000acc300600014066ecde9c11181fd020360f9040498aa9c9384635002585e13857e2d46b4a9, 0x9772f55dc639c111a2f9831a29060d4254b29442d23f4910b49ec4a4f69993119e8572654c8d100137453a088ec2f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad0b92be3507847e64911c2583b04847213, 0x47e39e12a0a4a4561140d10012b10520a000b00bb1760002f04b1381acafe548d758472c172b098072a5dcbd5764de5797717a39cc1800a0537453cde07e06c1f208093155392705002585e13857e2d6809cb05cac2601ca, 0x4280005e0962703595fca91aeb08e582e561300e54bb97aaec9bcaf426948ac2284640025622b45600024d020360f90403f5014045e0962703595fca91aeb08e582e561300e54bb97aaec9bcaf9ba29c6896430719e35176, 0x833089040bc12c4e06b2bf95235d611cb05cac2601ca9772f55d93798f32657c478cf1a8b22812eca483c47383a39e2b9924b295d159b94651061b42a4a8850de230450f38921bc0013b6551242480016523046000164a14, 0x2b08c840442278aa555965064265698490013aa5589913200159ac60640c8004ed2ca5940023e804aac0008461caa4002b31002000040e4102585e1381acafe548d75852bc171cb37860c859642c747cde00058058cb1800, 0x970aac190995a66f0002ca4443440003f5000f84b0bc270afc5a81ba0340a3b0971ad2a46bac23960b9584c03952ee5eabb26eab42e4af4101262aa704e528468c0e8446f06e4639c119e352679be5d94907882518909a52, 0x11a2340002d6a0abc002c53c87900002d570ab8004ab3f67ec0023e812ab00045c8248fd110001b64f085c761782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5685c95f03a114e02c737e095056cc84cac442, 0x47e9224446a52917558c1a27a9654219e85b0ad3dab50002f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad0b823109a52494aae4f9ee3f6af9ac0ad9faab8f22af11a289e0ab10013aa558a2144002754aa, 0x4f28da47ab1000b2964a3646c0011f3a156e0016015d2ba0001f8498a89c280d020362585e13857e2d41f2808aa6f26ecde9c1182264461a225c6b4a91aeb08e582e561300e54bb97aaec9baad0b84f1560db2171d92885a, 0x7ea0024d01a0406c4b0bc270afc5a83e8a89c22a9bc9bb37a70446444ad60e95d1ad2a46bac295f094ac252427180688973960b9584c03952ee5eabb26eab42e13c55836c85c769111a94a2b18baa592ec705090ad5ba7b, 0x9c0ad40023e74eac40003f093151384555000f84b0bc270afc5a81ba054046b4a91aeb08e582e561300e54bb97aaec9bcaf3793766f4e088c8895ac2583a84d291582baac54aa8150f1763842b56e9753da7946d23cde000, 0x12c4e06b2bf95235d611cb05cac2601ca9772f55d93798f3262a0d14e06f15893356a8c8aaab88450966f05a9c04f62346032a678bda28582828de0000a4f61608005805ecbd80046508a12cde47f382232b80013766fc15, 0x8351a824caf88c655052b890492230272907425428e785a5c94592772205813816000aca7882704e0005e0962703595fca91aeb08e582e561300e54bb97aaec9b8d14e066958c605825ed5c0000920fd4003e03740a808bc, 0x50112a8150112c2f01713846508a12a510b44300b2670caae00b000108c055c000566ac8328650002585e02ea054051942207ea021290c2703595fca91aeb08e5ab098072a5dcbd5764dc1f01b0b44f4cf22898f324aba51, 0xb14130260013aa55cef138270004b896cd558080012c2f09c2bf9532bce54bb5cc368923105d42225c2d65cc002754aa9de220440001782589c0d657f2a46bac23960b9584c03952ee5eabb26eae12a214450b980003f, 0x83ab98194f560a8a10a30e4aec4d7188802c002782e35c600278318626002154364f2a8215b0e0002f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad95e53c6d124602b5983888138eb5aa04115639c13305, 0x9ed3cc3f63800277ccb63000277cca60a00212c1d8248ca6ec0e832955730003780fd4003e12c2f09c2bf16a06e80d028ec25c6b4a91aeb08e582e561300e54bb97aaec9baad8951a80b4dd88303a114194ce1952ac73, 0x2f2385b5b50000ac82e85d000aca7881f03e002750cf19e0027694d29a0014031c856d161b30e53d1cd870001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56a9f0f87098eb450013c18eb1d000ad03e07c, 0x2c1241fa8007c2585e13857e2d40dd01a051d84b8d695235d611cb05cac2601ca9772f55d93755a17263cc995e168194f581d08a0cc42464c158c30e48e85244a28557330a68da24827180b3e5ac33c0f85d668b6a7e92f, 0x60ac605e0962703595fca91aeb08e582e561300e54bb97aaec9ba810f65e54f485998dd893a544288a1bb00012c2f09c2bf9532bce54bb27236892301624b68483760013aa5509012000276cab2724e4002b35641ec3d800, 0x49c92e41a928cea1616a9151b265bb000a033760cd0284503a2083f500b99a803e12c2f09c2bf16a06e3b0971ad2a46bac23960b9584c03952ee5eabb26eab42e4af61c851141391b449155aea6022727ead666807dbd000, 0x47e678abc468cedea16b9d4b2058000961ac2f09c2b871a07dce80047e9ee15a848aa9c1392998ff20d2429151b265bd000a034081fa805ccd400b04907c2585e13857e2d40dc769bb106114196ed1cdbd2454a915538272, 0x9d8608c100058a0801000007ea001f01ba054044b0bc2703595fca91aeb0a579ca378058859646271322786502c0002483f5000f80dd02a022585e02e56131e649cb98072a5dcbd576059733506ec8ca07c1a8444f52890c, 0x270afc4b8d695235d611cb05cac2601ca9772f55d93755b2bcb1c1289ed99344fd970ad6704de845065099584a456a211bc6a0eb588032378000c1085662d40004ea9542144280027842c1005d6040c9d6bdb3046f0004aa, 0xcc198004761782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56cc79932bc8593c1b66f22340e8989a53445d444a48dea310cf221d90d05da4fc510ed1a0001598670ce002562314620006d93c2171d85e096, 0x57e25c6b4a91aeb08e582e561300e54bb97aaec9baad98f3262344c4d29a22ec544446f5188d10cef4d8b99a0a6c41bb00056414c298001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5686630c6f0002b4, 0x1d23a4004aa9d93bcc29850000f8de4541a23423b0bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab663cc99bb37a70446898dd91126911019e2ead65246f518cb896c5a24412874a888004dd07c2f04b138, 0xacc5c96ba560e5a1bb0005661582b0005928cdd08001782589c0d657f2a46bac23960b9584c03952ee5eabb26f2bd2ac7383add989a588569e53248e46c5e95bb7a000614443825ac60874cb896cd55750326ec002544ec, 0x398e1dfd92da2e0a4c80f57a6bc8d0856624058004f11ea3d4004f1320640002b29e20a4148009d8730e60003791506847612c2f09c0d657f2a46bac23960b9584c03952ee5eabb6f512a0944f6ec9a62ea9248f19d5c3a1, 0x360004b0bc270afc5a81ba054044b8d695235d611cb05cac2601ca9772f55d93755b31e64caf07c0fd4004902c340de4541a29c1112b581d08a0ca132b094a213760ce0802ec4a82513dc1269305175492958cf216403a1, 0x3952ee5eabb26f2be07422832601099584a4a0024c688911ad40c738e89691b17a56e124001451782589c2bf12e35a548d758472c172b098072a5dcbd5764dd568a74829a5344678d5141491760f019cb181b0920004230a, 0x2c5145384912c2f09c0d657f2a46bac295f11a2744d5005917323f8d4a4cc1b0a00051424cde1a029d1126889a124004dd9bc29e70268444002344489cc9a272c4c9c2340001451782589c0d657f2a46bac23960b9584c0, 0x12c2f09c0d657f2a46bac295f378bcc6889139a72ce189d131401648d6b991f9790014040b1459bd408248961784e06b2bf95235d614af05c29d854e0302591402e64641692890c83495e38c740f65e54f1272f200281501, 0x74c00085963614de80001612c2f0171cb28b03a11180464a00db90b2c6c29bb0000a4f4985000298058bc80012c2f09c0d657f2a46bac295e0ba80d0202c5142497981d088c023250058e27c502c805800501a0405824945, 0x4d91563fc9c48aa1cecc2b8669ed47a9e85b23d282607872651d28f000b251d23a0000b4293fd786002761d93b20004b0bc05ca48bb0789127f1d38f05e0ed0004a89d83c0780009553b0c4ba7000b14118230000b4293fa, 0x1782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5681698f324dab0a30ae9811c5082512a3d3b451f15d4aa4751315616a754f70ea1e26049a061478004fa0584b0bc05cac263cc936a72d8518574d04a25272, 0x4eaed00009617872c1701656131e64b7636a9f5bd4e3270afc4b8d695235d614c03952ee5eabb26eab58544a82513e28185351385d30dd9be08d1941a4af1d147a088aa9ca2ba475130b53aa7b8793accf13d51e0013ec74, 0x5681fc3f80051e99c4b0bc3960b80b2b098f325bb1b54fadea71c488d73866fa3281f06a12bb44af15e3a2724ab15522a87866f240009617872c1701656131e64b7636a9f5bd4e39c337d1941a84a95d23c744aaa261442d, 0xf21e40028f0ca99c4b0bc3960b80b2b098f325bb1b54fade89c2bf12e35a548d7585300e54bb97aaec9baad524a562a9834e511dda4108c68c83faa384ac2e3f2472aa599ce2b8086ed0002b459410c21800108c2d85800, 0x36a9f5bd3d28d4a4cc1bd20002585e02e396059584c7992dd8daa7d6f4375478654cf1e89c2bf12e35a548d7585300e54bb97aaec9baad95eed22ba728aa6f83ca080360889f97657ae19adcb67a4001594f1044088002b4, 0x36a9f5bd28f4ce195e4bd21d8615ec3b48d4a4cc1a8f0000585e096270afc4b8d695235d611cb05cac2601ca9772f55d93755b15d3945537c1e5e8aee0360f15ebd80012a2764ef1d83b00009617872c1701656131e64b76, 0x1784e06b2bf95235d614af8925fdda1647929163546b526f480042584c8c9e48006ed38d3e8961780b9584c79926d40b1cb6f4a3e08c497693866fa3248909635a4551e00208448488ed00009617872c1701656131e64b76, 0x526f60c48e79f608c858db5daf7e082419d66789ebdf0002585e1381acafe548d758472c172b098072a5dcbd5772bcb20a7836a0cdd05e63af7c002b40bc1780002d0a53b2554f17fcf58c498a90c624000527acf6000096, 0x1ca7140025d5030b6142757f6002244104a53accf13d794089063897a2629fd0009e2628c50005948310600084b099293ef000f485e096270afc4b8d695235d611cb05cac2601ca9772f55d93755b31e64caf8d51acbb8bd, 0x4fb1e80b10b12c2f0172b098f324da93c7632d8e5b0a1b6a3e0b3df7a44e15f8971ad2a46bac298072a5dcbd5764dd56caf8ab169392922ec1e22bbfa2c911e07a524a692e0dc268bc93a4f9fb7f71cd41c830fe71554b5a, 0x6302585e02e2ec4e06b2bf95235d611cb561300e54bb97aaec9b8e75249f663cc936a05a57b0a7f71cd2ba362f511deb983417225e54cc308490c63842f4002554ec318630002c5308610002c941682c000527aef5c00376, 0x4c50e8bd00002cdd84b0bc05cac263cc936a9f547c167befbd22c5a524f4a2aa728ae938e2a54397300e54bb97aaed1924b82106cbd1a27f51cd40bfb85113d3aa8a87f2653017a0009f52ba3689ef5dfdbfa0008ca20b05, 0x56131e649cb9c67162d23f84af250990b1b6a3cab9956ecf467d9036caf340002d0a4fd9bb0000a4f35478009c1384e280002c2585e02e56131e64b7636a9f547c167a4f7df7a454a91562d27252515cbd40f83496616a75, 0x1784e06b2bf95235d614af05c29d22411501049731632c9135ef8008cf1a149bd20005e80b0961780b8e5c498aaa00dba7279af4a234678d0de8c1bcd000a491fc5783b04940a678e11c62644d4aef48004dd9bc2585e02e, 0x56efe8002874bb0ae16a7b7f40026e8961780b9584c799272d1fc2579284c858db51e55ccab767a33ec81b657ec001e697a9bb3784b0bc2703595fca91aeb0a57bd247ef7e244e69ca7162744c500591733df0005ea6e896, 0x8350452ba598e90b543a7b856f24003cd52af7cbd4dd9bd38ce281612c2f0172b098f324daa7d7ed149364579c44e06b2bf95235d611cb98072a5dcbd5764de5790b2c8c2a23c0f2fe94909958794675fd4738e8a10ae236, 0x79a9f54044e823124e2a447a53967317a0002585e1381acafe548d75852bc1744a8d51ad498a730658cb244d9c538de68002f53766f01612c2f0172b098f325e6a957be6d53ece338b389fb4524d915dfd3c946494522c0f, 0x1782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5685c7492d9e909c8930452226f4e727e4116549ad09588bb7be0011f4077a40011f3a474800224c119bb3792246b4fb13a341c59cd395e48002f53766f3c9, 0x420840002784bf0e9fe8005805a4b48001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56c5748c8c55c39da0807ce73fa7f8000168527f8fe8002c539c738004b727236180bf60012a2768d81b00000b27f, 0x6e00163203406002783116220013fc114a510224a44178258e582e561300e54bb97aaeccf13857e25c6b4a91aeb089baad9d69f60cc0e02d31e64ba496ef7dfb3fc4ce6a12b4567945a5fec2d48d20d26a10562f7c002ca, 0x893045da0161782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5685c95e2313ec7728b03a0ca529d6679224687be42c9e1642b4f4988a0396c0dc2eabe6040689d3bb27400276ac0956b180d01a000acd63037, 0x9772f55d93755a17263cc97924ea3d46b526910df48788308e0db0536aa198c3d89988b5ef93a000f7dd24b67a4ff0f93df0012ae779f23e40011f40b7f80009e1597a4ea65b3df0008f9d4ba9000b2916a2d0005e93fbc9, 0x98072a5dcbd5764dd5687a52b04522bb450f0761627d4f8516272524890d29129f5405da7328a91f394e2cde8749820bd040ee58c0dc02000acc3d07a0005e93fc498220585e096270afc4b8d695235d611cb05cac2601ca, 0x5033961a42c38a8d93e28a9bd23e1d26082f4103b963037020004ac46a8d40029548b24a03a7d28a94922443912c166631880e00122c2683a9492228188721582ccc63101c004491782589c2bf12e35a548d758472c172b0, 0x5ecbd8004ac1f43e8004ac424848003a456259a048009588d11a000958414828005652b02684d0011245e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a1e94ac1148aed13e94589d1c92924446b488bb4e6, 0x13c2780017a4ff1260893a48b099220bc12c72c172b098072a5dcbd5766789c2bf12e35a548d75844dd56ceb4a507682a9576805a63cc995e2311a84d20aa052ac688a46d53623451f20d26c092c9051090fa5ec8d000084, 0x7ecd85e90fa1380d6144315a49d51b8b085a8d0002c946e8dc000bc12c4e06b2bf95235d611cb05cac2601ca9772f55d93712eab42e3df95e42c9e0db2c6590acb117a50503009e96c8487d3446a82e49c927812002754ab, 0x11e23d27d2f4000bd27f2750091a4788f49f49d0002f49fe24c11274915da0161782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5685c98f32603bdf8114161341d4a53accf4434691c8daa8f812e925c4b6, 0x875265454080009cd37a784f9266038009e23c47880082e951fec574de9ce30c02000959fec2d7fa0004b0bc3944e00d9aa4d2c45ef8001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd568664d06a588a34, 0x12c2f0172b098f324c505d5025d89c0d657f2a46bac2397300e54bb97aaec9b9c146aa5e4c28a3c618600b1445e699d43d196e78c0023e750ea0004ac45e8bc0002d0a500600800564184308009e278cf18009e2788f1000, 0x1780b8bb2924a44e15f8971ad2a46bac2396ac2601ca9772f55d93755b3accf2349c13780b4c7992f7e820208049a62bb964de9cc7898a8c493603c084c278e16a54858a2a4c22f388f0c148f55e478c004ac4708bc001e2, 0x26eab67599e4693826f27d8d31c80b29250278c8593c1b658cad4024d315d37a7380f18a0424d4c2f564c28a85895216a357532e25bcb66b1024000961780b9584c799272d179c4470f54000527aa8e00027d8d2a043c096, 0x1782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56caf4de61d39c9f0ce9a8b1a559025dc5eba87ec5955c3a54a893d17c2c4c897a4c40b001071290bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb, 0x566ac83f07e001061cbc231c85a4a33a36ba4fca3000580b18a31460012a2768e41c800276caa26308c0018f1e8765793860d72e25baf08300015986b0d6002544ec1e83d0004aa9d863cc78004d49a5fec174a905400016, 0x58472e601ca9772f55d93755a17257cf71132dc953a306e4fe0512a0008fa0540a0013aa550891120022ba3112c2f0172b098f324de9381acafe548d75852bce5c56a26614858f97f43c4a349c0fc5edcb9901eabca0c000, 0x8ef2526628390e4a8000961780b9584c79933009c2bf396220d0c776c6414893cf5962c23b8000a4f3de78009513bc89112000220c28961784e15f8d81d2b49c10b08ee001188961780b9584c79926f49c2bf12e35a548d7, 0x8e494a7599e469136243b49c11a66f44081302e0ac578c6a0a0c12a85a9e145c3a8120004b0bc05c58d2a12a254001188961780b9584c79926f582b18270afc4b8d695235d611cb98072a5dcbd5764dd568674ab0d0953d1, 0x270afc4b8d695235d611cb05cac2601ca9772f55d93755b380e28664d06a52d4e58e33a673c695286fc3cb1a8f80027831a6340009d27d092514bd0161782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56c1c, 0x2f44e80b0bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab663cc91190926f47c88d134dea31480198d4a5aa26f4638a5b96ea0a16a7c858168862b873e36c7d2f38fa000422f35e60011f39f73e0005e096, 0x33c8d23e8008ae9f4a2c7d4884aa34a922540022b93a4fa124a297a02c2f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad4a53accf2444691a626c639c10626f4408324a94142d4f0a2e1d12a0010253e945, 0x3960b9584c03952ee5eabb26eab663cc911915c954488d0198d4a5a37a8c638d137a2a092dcb78fb0912042d4f90b02d10c570e7c6d8fa5e64a8000bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab5294eb, 0x5764de63cc94140f06d8ec990431cfb8296e55de54ca0002585e02e56131e649cb796fd0abcc80000b4293f47e8000293cb7960004b0bc05cac263cc93966f689cad0010253e9452f44e80b0bc12c4e15f8971ad2a46bac2, 0x99465665a3482e16a65800426929e5c5e8c2922658001782589c0d657f2a46bac23960b9584c03952ee5eabb26f2be653d47a28fe5bc17426561cfcca000149ea3d40002f04b1381acafe548d758472c172b098072a5dcbd, 0x32b41d09a4179716d1fd080009a53541746816a838000925152947d89b3866f41982b4180044d9c1384001451782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56cc7993122340668fb39a124e59bc71656c83, 0x57e25c6b4a91aeb08e582e561300e54bb97aaec9baad2549a8d526999741a125089bd1a670a9337c1e43331a254001348bc12c6a935145270afc4b8d695235d611cb05cac2601ca9772f55d93755b31e64c249bd384334ca, 0x8a71c674ccb9cf39a729c58bc9254bc2d9ce00229ccb1782589c0d657f2a46bac23960b9584c03952ee5eabb26f2bcbba9317b39dd44e596f2d8b29c57631789e22f74b39c004698d0a4e658004fa514bd13a02c2f04b138, 0x5241e1409e381042c6d9632b5186313d54b0984b024d8692612a28a85a70d8a85d04ebe57992024436074b6d720644900009e2644c8800108be57c8009e0c558a80028a2585e1cb05cac2601ca9772f55dcde9c29a0d4a5a, 0x95812c2580028b1f60e25a8e31d12da818944880017a2740585e096270afc4b8d695235d611cb05cac2601ca9772f55d93755b31e64caf1189f4a28498124a937a7380f27e73c2481d065294eb33d1f683440890ed205c69, 0x623074c29a14a8ae06c3f65e6e1889cf79fad80c880028a2f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad4d29a226c509c219cb1cde849065294eb33c9112ac4083a9515c1507ecea025a310364a8002b2, 0x37c1e6124de9c2199341a96344a8001452405e89d0162451227092a9bc6449500028a480bd13a02c2f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad98f3244642481d065294eb33d1f6834408a019cb1a55, 0x9bb37e20c2638a9527ac52829161362428af219d0bd125ae9cca0ab794bcc7dc08000b247d8fb0012a8ca1940009692dc743220009d0bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab4a292a8d31a265a44, 0x816001584c7992f298820c044f44c492d11aea25b40a7620e44e13c5af024002b358c0e41c80025538c4b0bc05cac263cc936a4809d016270afc4b8d695235d611cb98072a5dcbd5764dd5688c0cc9a0d4b0a4d46460e47d, 0x3960b9584c03952ee5eabb26eab42e50c145028260b8037430003355ae3c02636a7500e65b40aa180015a2ca0981300010b11027a5b5035ac08a8400012c2f09c0d657f2a46bac23960b9584c03952ee5eabb25ae9c46b35, 0x79410e0480012c2f01718511042e840dd8164a28650c001042240bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab42e3b49d667a4340930a220858dd81742286128a1e002058bc12c4e15f8971ad2a46bac2, 0x812001e53101f6089798db1d8ae1c33f68120004b0bc05cac263cc92546d49017a2740589c2bf12e35a548d758472e601ca9772f55d93755a1720444882114033a6aa1f0712dc7450c70a433d745b431e899681302000409, 0x44830c4bd15245d83c18a7beea05593c9712d9ac50f000c292d9918e91214f9c20f8f5d16bd132cf2821a1362b4300026a0cf38e6ecdf883042131c54d06460a41c4a73d604c09001024920855704f1d889e96cd4169822, 0x6ab440000bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab44630a81343287c1c8faed2878001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56b0a0cf31e64d0c8391f5294eb33d121883ca, 0xcf42275c1c4b668e3a3d750c8b60513f70e0947898a036da949120000aca7882504a0005e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a94a7599ea24ae169254160a3e75800a211022190ca240009c8d8, 0x3252103c50f0000b4293ff7fe0027898d31a002554ef3406800025b4b11ce040002740585e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a17263cc995e5e89012a36b0228798511042cd49aa1bb12208450, 0x81721a8d000178258d510b2703595fca91aeb08172b098f324e5cc03952ee5eabba284b4c51bd27d46400514a2ea48bb01ba28001ec46a17b45c0004c0f0f628a0008e91cd41a368d4f5cdd1a09250bcc6b057fec6011ccc, 0x42656121a4a7391f8b3520a400004b0d61784e1cbb0b053480002724d92028f0001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5687952a06e8e80090921949d1c0002585e1cb05cac2601ca9772f55d9be, 0xa460009d1204fe1254047a12c2f0db816270afc4b8d695235d611cb05cac2601ca9772f55d93755b31e64caf30a220859a9354376244108a029c33d089d702215a7b4c299287d19a3545e8e128a3b47a2bc635130b523c3d, 0xd000208463334659e520c420e8dd2966334001e884c419485e519a33400033ab098f3249e0db2c6ec44f4b6a46f4496d247133ec11aeda46000c53a7a39490004e30982f623a68821389064de79467893196884c5da8022, 0x270afc4b8d695235d6102e561300e54bb97aaec9baad0ce9fc24ce38f5478cd4529007166f8a74d118e4e2a30ff1f9858bd2cae8c3f80012c2f0e582e561300e54bb97aaec9c19a4d061a2386817ac2dd196633400159068, 0x70c4a25b07f0004e80b096178480db9cb5014818526a270afc4b8d695235d6102e561300e54bb97aaec9baad0cf1e93fcc79921fe8a1bd31406dcb04c0f03b1d198997008d7687f0004e80b096178480db9cb5014818526a, 0xfea4cdf4478d4f468a268a3b47208150418e725c4b62501fc0013a02c2585e12036e72d405206149a89c2bf12e35a548d75840b9584c03952ee5eabb26eab433a7f0931ea5787f25a5dde8d149081315eb175dc088760dd, 0x55a19e3d4b896c595d889c2786689688d816d00760cc64d040000961784e1ad92807206ccd000592410820002740584b0bc2406dce5a80a40c293513857e25c6b4a91aeb08172b098072a5dcbd5764dd568674fe1263d523, 0x3952ee5eabb25a235d3b3613c329d889c27902da00ec1c8ca2908009d4328650002744813f84902c2585e1b7396a029030a4d41fe2426888ee862ba6c4e527a449ca9764123593857e25c6b4a91aeb08172b09812f55d937, 0x2ca029030a0ce1fe241860449a223c0f4d51e9d09044172262bbca4e49b24f410a4348dce0db2c60f2294100002585e1381acafe548d75840b9584c79932bc929582491069180012c2f09c0d657f2a46bac23960b9584c0, 0x4d41fe2446b30c08a083d125a629c48ab9712d9ac3e11384f01c81b5ae23c3f80012c2f0172b098f324c598a74f218c500058a62cc58002744813f84912c2f0db93857e25c6b4a91aeb08e582e561300e54bb97aaec9baad, 0x707480004f82ae55c004798ec9f60800098652cdb1b600084dcfba700094a8018b73e0026239f316000a607f2400000b0bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab49d1205006dd3fc7a09348185067, 0x14727fa5288484e8052673840693c4b9129a453d280012b52026a82749c0014c95b2b4004bc202404002c92024040014c4654980048890e9069200090b4728e0009fe94a21213a005e49039c74e6d93f10b795040abcfd, 0x5254a00700e00003a7ed1c9fe94a214de42740244a4190f4a43c398618735c19002020f853ce1a54038004b09645929500097e40080000958400800009e2734e6800578c3186000108c31860005792c5cc3980003a0bb529, 0x9784788f000a0029e23c6c48707981a850e51cde6a8979a000a63cd79a002630720e4001598720e40015e3036060004230360600263066a56002704e19c538e940005653c40e01c0012fc750ea0013c4750ea0014727fd24, 0x74ee0cabbca36d4a2950ea1b607174d2ba5cc0c3952fa611ad20c5839b4c5ff5320000b4293fe7fc000a6231a620014aa928b54c00052d03ee9a978009fe94a2121348094521d2c8b14b6970001d058e96800984f2e96000, 0x36d4a295d2a79a47a9946c48314c8d26e8aadee9a0793daf129ab9861873439458a5e478004b09644fe9a800974f11e200098c1e43c80098652cdf5340014cdbdb7b0013182e5330012f08d11a0013fd09d0073894a214de, 0x610c013381ca6ce3c68000578c2184000108c2184000a5b4aa27d32a6ce3d8181ca6e0015e4b171ee3c0025133b4b29b0005753e0ce99d0001c81f00ba64002904ff4a510a6f213a00e71d3b8327836cab8ea038eb5e52e9, 0x14aa7083ea6e9029d3986180969d8001bd4e69d0002994e29c8001b64f04b0bc2703595fca91aeb08e582e561300e54bb97aaee5793f25ad669c0009513b46f0de000e3d8181ca6e0026f213a013829bd26a568886803e, 0x70c5e48f53c72903a934dda7a0015d4f83514f0000e81bb480004fe9ff4800718521647a9339401c0015d14b354e50004b1578e508f000a413f80711e01c002904ff4a510a6f50023c400808d089911a9dd264d349e2591e, 0x726fc0f0d430013b0f09e10012c5f83f0000ad01a0340012f8852bea840025f94c214428004ac214428002c415b504004be982adaa00005942d05a000a66aad558009888a29f8002988510a000630c169f0009fc61485d20, 0x5792c5ccb99000531045450013c4e99d300051671d44000ad66ed3d01d3fa903869685160741907c99d2b41e4a68521253f36c4e55589c6682785a540a835081a543a3945656b179123e47c8002994568a800a7d330a69f2, 0x12e4dd56cc79926fcde88f1ce08176ad70e20e6851894fa4b0002b40e21c40012ba38ac0964c79924ac004ed9544ac958009134726ecfe200404a2c1907c958e9d45733518b8c876181e2a38001d05c4b880029860ea3000, 0x25a4dc460a29126f8470e756c2b4522be07006d351878ac1acb4aa9a920015a0380700004e3d1614ff81a839036b5d350a21cf224df548000059e898a7f22585e1cb05cac2601ca9772f55d9381acafe548d75844b45587f, 0x12c2f0172b098f324e54a19388e4c831ba980027831b636001652c94728e40007f12c2f09c0d657f2a46bac24e7528b416594152c000961784e15fb4074a2eea500012c2f0e582e561300e54bb97aaec9c0d657f2a46bac2]
private def sub_c_0_2 : List Nat := [0x96c2585e1cb05cac2601ca9772f55d9381acafe548d7584059e892d3142ae5c35813825c9baad040bb6a4ad7a960e47a2d800115c558961ac2f09c26a4d31583596974ae6aa61311e8bbc7a0009d52aa76893262b6098800, 0x6b0f844e12ca90b61400e7a984b00009617872a5d82e5600583f9381acafe548d75852bcb79cb9812f55dbd125a62855cb84fb5265b35813825c9baad37c65e44c1111a0816bd4b5da0e47a54c000f29af0fb1f508aa4800, 0x2de72e604bd576f449698a1570425c27da92a025b358278e1c4e09726eab4df1bf32f2260888d040b5ea5aed0f43d07a00002cf44c53f912c2f0e582e561300e54bb97aaec9c0d657f2a46bac225a2ac3fcaf2de4de5c4b6, 0x20ab600009617872c172b098072a5dcbd5764e06b2bf95235d610167a24b4c507f95e5be084b61572e1ac13c70e25c9baad0b931e64a7d5003d073c698146f56c0f40002585e1ca9760b9580160fe4e06b2bf95235d614af, 0x5091cc960000fe2585e1381acafe548d75852bcb7c1096d2e00b0973960b9584c03952ee5eabb26eab663cc97a24b4c50ab6b04f0960f46140d5768220e35256c4698ce65e08c1c4b6a12398f400065607419372955b5bd7, 0x258001d889617872d850352782709c2bf12e35a548d75840b9584c03952ee5eabb26eab42e12d37c6fe4488d816b5c7607a8d44b02a997484c45e535e8354487d22c508b4a203fc1327cddead8000b251622c0010460e25b, 0x7f937620b0510ac61980ec5dc0f15e902908b5dae4cc16c4b8c6332204001631f53ea0004b0bc05cac2601ca97672e12b611f7520003e148b1a9fc80012c2f0172b098072a5d9cb20882db542548af84004118384b204447, 0x97aaec9baad5b04b0813ca30867a6ec4110a491693309ea154764256ecc5c1e24204519c810002580d49e09c1782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5685c7c2fe63541d84b5203d1f550e94a91984, 0x7622585e1cb6140d49c2bf12e35a548d75840b9584c03952ee5eabb26eab481071410bb47612c62e1ea3536a2084080013c1382585e1bf817224960007622585e1cb6140d49e09c270afc4b8d695235d6102e561300e54bb, 0x74241244b6a3346680026a06a4f04e268810ad60e4eb7f20009e09c12c2f09c0d657f2a46bac295e72a5d88c97ac4d8b84c097214942d82083c2353350722e1e314a57ce58fcbe10002585e02e561300e5b6a6b60e56c000, 0x12e72c172b098072a5dcbd5764dd5699a25a62a05b3590c23c25b964d51262aa704e5284b2aa97340a8cd00058a0a81500006a4f05e096270afc4b8d695235d611cb05cac2601ca9772f55d93755af8438c494d4fe6238bd, 0x8212d9d893c1383d25c0973960b9584c03952ee5eabb26eab44630a06a408cd0ec5da1c624a6a7f311c5eba12092262bb655f22349684b64d1a46626c6811fcb41020004f04e0961784e06b2bf95235d614af2df0425b4b8, 0x12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab5b29281d806dcb0267c20004b0bc2703595fca91aeb08e582e561300e54bb97aaee57a3109640c0d93f25ad6ccd00002c1fc4b0bc2703595fca91aeb0a5796f, 0x1d861ea487a32e06e088667f20014027d2782704b0bc2703595fca91aeb0a5796f8212da5c0973960b9584c03952ee5eabb26eab41a8773351a6854678aea4c82273912f8496c0b11a06c763260f4332413402d0f84000bc, 0x15e2bc0002d690d200002d572ae4003ca308679c14dd8824927a80004007e274850001fc7a01612c2f09c0d657f2a46bac295e5be084b6762409f0a804fa4f25c0973960b9584c03952ee5eabb26eab4969be37e4b22ec57, 0x55a1e823bb127806e42b968881995ac5d9c06010644647f322220001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56c857624f04e08c82313a7aa4539d3801a2be15aae5a40af161111c6885a21110002ca, 0x8212d9d89027c2a013e9cb7f311289d0a7f2001fc87f1e80584b0bc2703595fca91aeb0a5796f8212d9d89027c2a013ecb805d15cc3c4427e5d95eb5b8880005e096270afc4b8d695235d611cb05cac2601ca9772f55d937, 0x1fc7a01612c2f09c0d657f2a46bac295e5be084b6762409f0a804fa4f25c0973960b9584c03952ee5eabb26eab5fcc698928c4cd0200cd15d5ac5d30e6010623f990fe40007f1e80584b0bc2703595fca91aeb0a5796f, 0x1382585e1381acafe548d758472c172b098072a5dcbd5771116b92d251524000471dd3805e096270afc4b8d695235d611cb05cac2601ca9772f55d93755b1a62484b2069a43344717b226222d725a4a289800144235adc44, 0x41460211419a1694d2b42d86c9f13125791aa06439878ad02cb4af0250aa4358660002585e02e56040c2593c1384e06b2bf95235d611cb98072a5dcbd5772bea4c8937ca4dadc8727eb5c5b8a456d530002ca16e2dc0013c, 0x9772f55d93755a23242834258af8940ad66aab8f254d0001fc4b0bc2703595fca91aeb0a5796f8212e25b0f402cec44e13c2049f5403f9a2611c774e07c225ce582e561300e54bb97aaec9baad09640ea64850cc5fe08cf5, 0x9c03d00b41096cec5f093c1392e04b9cb05cac2601ca9772f55d93755b44c3346752641244c44a9b5241307aa9c4b07632665433833000888d94940ec66b538002932782705e096270afc4b8d695235d611cb05cac2601ca, 0x3952ee5eabb26eab45c23174321233c0b4fa4a23533552a3c1a0ad85e0b5c1106774c3d00007f12c2f09c0d657f2a46bac295e5bc7a1024faa0033231a14198001025001fc4b0bc2703595fca91aeb0a5796f4fa11dfc8ee, 0x76af609f83952ae1c73c861e1111782d704419dd312c00042cc28961784e06b2bf95235d611cb05cac2601ca9772f55d92d314e1c810000cc42c441850fe2585e1381acafe548d75852bcb7c1096d2e00b0973960b9584c0, 0x76a4fdc3cb812e72c172b098072a5dcbd5764dd5692ca1519d40071528f62430391e0bc0960000cc3d08110b1106143f8961784e06b2bf95235d614af2df0425b4b802c25ce582e561300e54bb97aaec9baad4fa4b096000, 0x2d31e64d4b5af4122b1690d6e95930e789ca50d414672f2864e239320c78a30009e0c798f00012c2f0e582e561300e54bb97aaecd49aa8b918e0c3260003d0331852162585e1381acafe548d75852bc0b07f2df0425b102, 0x27ee1c960251e2a49783d84fa518510a591121d5f293306068d49aa56a371209e9480735deb8d24c3700027d1782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5687f0e2a48c290b70e3c4129021112bcb7c10, 0x4a2203f96f82025ce582e561300e54bb97aaec9baad3526a95a81b8ae6028254b39a61c5223f572fd1a40af1e80003310b30a1fc4b0bc2703595fca91aeb0a5796f8212da5c0163960b9584c03952ee5eabb1183d0813b5, 0x26eab43fcaf2df0425c0662046148581696ced49fb8704a3c5780711b822263cc91e839e08c4e39c6a00dc57a0952cc38a214891644bf4690910584dd009115c6d23a203d0001852162585e1381acafe548d75852bc9fb87, 0x4a3c5780711b83d1ec12c1ce5187a000822b992294600042c5e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a6a4d52b53008fc0dc12a084b0000bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb, 0x9762325e82e56072c128f15e03d13e8227b0e99ef0350375256b92c9122915f2b91463d0002c63f44b0000bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab43fcaf2df0425c0662046148581696ced49fb87, 0xcc614858961784e06b2bf95235d614af02c1fcb7c1096c409da93f70e3d28e0f01442225c1cb4faf601cad75e0089d33de06a5180006630a42c4b0bc2703595fca91aeb0a578160fe5be084b6204ed49fb871b82225c1ca, 0x17a6a22e9a96820996baf00e3535e91680002585e02e56072a5d90320919ca30001b8198858880fe2585e1381acafe548d75852bcb7c1096c058172b098f324813b527e3d28e0a228d118d4457a945a0b2c9d940a887a000, 0x683045e91ce48a0d1fa2be4142b4c0441844d20f40851f6d54fd0009567a0f400012c2f0172b098f324d40ee306000c290b110cd45e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a17263cc9a3919e230f0, 0x47efd1d28000cc42c440f4096b5c5e096270afc4b8d695235d611cb05cac2601ca9772f55d93755b410c2b351b81fe5796f8212da5c01611915cc39fa56b174c020c39a8fdfa1fa00042c4404b5aeab68218566a1725e9a9, 0x30a1fc4b0bc2703595fca91aeb0a5796f8212da5c01612e72c172b098072a5dcbd5764dd5685c98f3259a96809640d6baf00e3410c1c573f461e448bd88ee94c040e832ad4d0a2b5026a5db3d23e524e4a2573f4001051cd, 0x3f44b4c540b27c7f28e48935060c5ec0e50121d1fae63f40003f8961784e06b2bf95235d614af2de3d0a341096d2e1ad93f3f47e8000f41b82585e1ca9772f4172b09807e85148917a2de43ab61487e8000f41b819885888, 0x57f2a46bac295e5be080973960b9584c03952ee5eabb26eab49698a8164fa8e4890966fa24c554e09ca50965552e68152e60003d06e066216220c287f12c2f09c0d657f2a46bac295e5bc172b098f324e5cc03952ee5eabb, 0x58472c172b098072a5dcbd5764dd569a93544fa2e8f0098bc00d8220cee99f08001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd5684b206bc03882274cf781a99aa989aa24ba500042c4418512c2f09c0d6, 0x270afc4b8d695235d611cb05cac2601ca9772f55d93755a17224c117a5415fc87a5b11a8823f90000d44b0bc2703595fca91aeb0a579ca9762325e81b5af524960a2208af9e301a7f2000859851782589c2bf12e35a548d7, 0x9712d8331852163707a1fa4fab99d2d1c3f84a06e00030a42dd2d1c1102f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad98f325f0bf90e30616c1041e11a8fe07a351168fe000976649781048300005e096, 0xe2371c4cfd5da19e2aa704e5285f0bf900115473b89278771d8b9a3f708c7235a7c2001629dc3b8001e89fa6b3224513a50001305e9923f40016c89e7622709e0355ae3d00007f02c2585e1381acafe548d75852bcb7c10, 0x500c293f93857e25c6b4a91aeb08172b098072a5dcbd5764dd5687f0e23725793c1b74e07a3a531423644a087f22f62396456a659063ca4100004b0bc396a018513857e25c6b4a91aeb08172b098072a5dcbd5764dd5687f, 0x2cec46e07f12e72c172b098072a5dcbd5764dd5685c1189fd36c118a742cb1cdd33c935e52105587f55f0ad142ab8779e41de002448a266c79229a6f4db20cf200002c2585e02e397051bd1634fb00a0c9630002585e1cb, 0x95eec5ac93f1443bdd20714ff0404f0ed5b2098778009122884b0bc2703595fca91aeb0a5793f02cec46e07f12e72c172b098072a5dcbd5764dd569641df040bf89e1da1c4132d91de0004b0bc2703595fca91aeb0a5793f, 0x9932bc460ef1384f1d22800e29c18526706a4b23003c62f118131196ce4ccc82b1a1cd09cd2392622509fc9f56ce0454894000b18548a90012246e07f02c2f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad, 0x5cac2601ca9772f55d93755a1fc388dc1de2709e0355ac331a11336ce2a472c9c152002541181520003fc831291262aa7012800241c5702cf446e07f1782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56cc7, 0x1289ca2a8a91de0d432bb16b31804f13f1449b16cc46096250000bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab41e3178fe1e9514821de0004a2728aa9fe0801612c2f0e5a806144e15f8971ad2a46bac2, 0x12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab43f8715002508190428c64a3507a8ab47938483128002448167a29fe0809617872d4030a270afc4b8d695235d6102e561300e54bb97aaec9baad0fe1c46e4af, 0x1530603d4554e09ca418940002585e1ca270afc4b8d695235d611cb05cac2604bb97aaec9baad0fe1c53f8167a27e94030a128d9454aed83040c3d0658b4250000961780b9584c03952ece5c6a6d44105480002cf453f8bc, 0x561300e54bb97aaec9c0d657f2a46bac225a25c9baad8162344e0c97622796c84b8b41ea3532d2083bc0027f8202f04b13857e25c6b4a91aeb08e582e561300e54bb97aaec9baad0fe1c5400dc02cf44fd0941b63b1c34fd, 0x17872c172b098072a5dcbd5764e06b2bf95235d6112d4ff0400b28061425c9baad0fe1c46e0db1d82adc33961df4724484b37c2f583c558d40d5382723b8ec65089e3f6b65f68b7148ad87780012c2f0e5b0a4cee1a7e82e, 0x9772f55d9381acafe548d75844b53fc1002ca018509726eab43f8711b8172579be8aa9c1394a17c21307b05c00115d33c5a8aa2f481c478d459183835762278fdad916ead8568a46f2de1f90f61ec001628f61ec000c5096, 0x650394660001782589c2bf12e35a548d758472c172b098072a5dcbd5764dd56cc799315e41a679391188c8f6a1ce69779902300024e0961784e06b2bf95235d614af05c5f0bdc9f1ec0004a0ef3142585e1cb05cac2601ca, 0x8b511a2907a4d91aa2b904192cb42e00002c3705e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a1fc38a806149fe0809425a1724488d1e8e8c258ef3142701ab3e682bb43d4fd8d4412909184e43324f342, 0x746c1c1a8949127e9061967942500008d144bc1accfd1d8e184a00002c3705e096270afc4b8d695235d611cb05cac2601ca9772f55d93755a1fc38a806149fe0809425a1724488d1e83bcc53a3096331d889e1dacf976865, 0x26eab43f8711b88202e06762ec1c9685c0002585e1cb500c293f93857e25c6b4a91aeb08172b098072a5dcbd5764dd5687f0e23725785c56a2509f92d5e0c5e7e83570cd647605c0002585e1cb05cac2601ca9772f55d8f4, 0x98530495bd109637e9c17627e3702e30a6d03b1c34fd5e0d6c1b85c0013126310a29930a608dc7a28c42585c7489a833b175f23b1c34fd334da81b85c0002585e1cb500c289c2bf12e35a548d75840b9584c03952ee5eabb, 0x12fc7414c98931895bd14621722584b1bf4e04a26a748330763869fa08d7805c0003a2584b227e4adacaee06a330004b09652fca60e898530495bd109637e9c17627ec29b40ec70d3f57835b06e250004b09652fc7414c, 0x1d042872c780e0374660e5000acd590700e00026310a97f1ec38a7e1991da7d8e50002117d8cc0003a25fcc298237cbb12b6d03304a0002992ca580e80cd1ecb7c798ec5b8330009612c8744bf1be4fc9585c9712d9ad85c, 0x158000a60ac158002623a41de00133d1c95a07c764fea8e171d1b98078198728002986283300097e0f01e0001d0532614c197e37e9c176256f4425a310b81984a0ec70c3963d36a8f33ed3f4780b800072a7d5011e072800, 0x2c60012b41e73294d0a0e225e5069f9241b04e5ab13f0003a27c12f25e0025f8e81c4388004c60e24cc004111de94c8041e8329588c0009d93bce90e500137ce2d4403e99c7651c95b224729b68923be9a0792000f856307, 0x974c5861180003e4764df9bb4f40753e9fc7153381fa882b2660e52306d93f13327f066191002c70cd299641f66f9881d29ec2b0004c1984d7ce90003045d9c79be000532919760012f07d8fb000e71e51242c8000a6345, 0x4167ecc939845c3c118afb001306613684620003c2088b48b8004c60f4820004ba3246480014c45c7ec004aa3706e00001d9ece3ce913906ad50f2000794c400eb8f29ac1dd184127e0026301d03a0016281d03a0002e3a3, 0xa7d3f87c8ec15903a0b1004a63be0f42737c6d93f1337943ec8c51c9984fc729e45f6c0e1913946a705aa38a3e4389ab0ac0013e15d1c1382000a623546a001299be7943ee0f13f0bc79181b12272534971b86a8e8dc5035, 0x7385920e42b2484e49fa636a86cc8d9e46ae46c004ab9de7dcf200095046c8d80094729e532a6366000a59b327e0007d8da7383e4004bc9603686d0009bf3767f0ac82647929c1182c7140fd446104cc5600056b3769e80e, 0x2a38482b8a6500025f90520a0025f37202a0000accc0214f8080005680d81b00097e4708e000a66bed7d80047d0117d8009866c8d900058a750ea0008270792e1f70002b15ad3d01d1eca2c2783748080253428968760f9, 0x3e44bcfc3be3f00026188a1140015a8aca574f4074fe07ce18763284a704cdf26a1f2ba4e94f66500027f03e70c3b0998ac56b3769e80e849070fba5a3a885215432738590d92632483609cc3c6a8bec8e0366ae790081f2, 0x65a40080c0e8326192b1b683d091298ac000cb4bb1be7388519680070c3b07cab5a56c21352e93a40ca7b354138b58fc1862c89f90a41c3eecb40014c30c618002b59ba6d84488a8395012d1d44b9506154328dee66a11b2, 0x61ae4cb835f0013b4b8170000af186b0d00021186b0d0012e989b1300084da28a7202d7c0039c794cb5a28009872c89332d000600684461dc90225b2800047984020236002630200400029e80e9fd3755a8aca5646d94308, 0xa0084dce100202d7c1f5320182b0000aca0084dce10120149a9ecfe2369a62644714e3420ca5683cd7d21c6c6be00056500426e7080d269fc46d34c472011313553d01d4f9941b66bec4e9b24303f06644b8c4ac176661cc, 0x6f00023d8db27904e25c514874aa29a4a234932509ab3d8d69b90009567b0f60009546acd580001938db452d6e49aa09c4b8a290e954476d0001294169bc072713cda54dc80044f8a14a9b40002004041f532018d7c000ac, 0xa7d3f9d2c879987329d1591dace8690d2000b10690d200036c9e354524a262c41da5e0c974ba50011edd0c5348290e363a100036c9e24a234932509ab3d8d69d0800a0084dc1a418d71b149378a387329d3896f2000a63a1, 0x266de680213706da23d9827942246d93c1d2d51d0c1e8a6468690eda394903c529730198e68f1634d9e979ab81ce94d60d20013e0d61ac0012724eba50012e98d31a0012fc788f10007329d3981da0006d93c1d2609aa099, 0x9fce9dc19821d2f29aa1b61331ec44ad30380ca9652d82c9aa09c4b8a2dc921d2a88eda000213a00948560db2794f4074fe6bee9dc187226660874bca6a8da1b90d24d34aa944509bd4b60b0d20013f80753d158d7dd3872, 0x6f200109d0027834296c192b4e38e98277e8f6d810321a0002801821d2dca0744c88d37a9b9cda76901cc524a52dc8000db278d5109d001a14b60cd2c2b40c974b020badc8000e82b4568000d2427401290ac1b64f29e80e, 0x71ee3921827896c352b32800036c9e1241b04e5aa0d20002b29e80e9fd40069368200405b938f650342263a11a000295213a0103a234dea6cde69dc4ba489a917529618e84004dd9bd38226c464fc9022641383c96541470, 0x8b0e8698b1a7640bc178005753e0deba100131833867000c0d74a53a57059b90001b64f1aa4dfa5a714e9544064c0d29a14316f28db3680003486d93c9fc40080b5f81d06623d2d2b4ca0c10e96a8748192e960417594000, 0x3e0ddef02f000d515acdd81c1c1b42e9a57059299d184eab899d416e55081b3680014cde93720012b9572ae000b14e89d10013741901d00b0990a133316da0000db278d515ad2a9bada1b903203a014e94164d419e25a43, 0x29665ccb800214db9b70005882845080098547db40001d1309bd328000ae96208b116000690db278d4198b541323400053d01d3f8560d09baad6950d26500bdc1b8f4282b0000d21b64f0c10e96a80bdb452d3a40c974d2f, 0x3d800299aac55800164a0f41e0029e80e1a42b0bccfe70684d5ad2a1f634045920278ec44f4b44fada1944104fc2866ea141b6d51b726a82d126859978a7161e891a4da9bdbd4a16ce664cc800954664cc80097e40dbd000, 0x278ec44f4b44fada20827e1428506d9ec4d419d798308a690905c646f94e818000988ea1be0001b64f08d26f5f4df018030000429be37c0004297d2fa0002117d2fa00042979af30004813f50b8a692d07a6d4deab2509ec, 0x2782144cb5479a0000753d1a44f0561202f33f9c1a131f73755a8d0116ec44f4b48209f53f328061059d4030001070c5a5a4290ca1b1c146aa84ccba8001309eb9990006669e80e1a42b0bccfe70684d5ad2a1f634045920, 0x6cb4c180002f3041f0ba72fead6953e10004f09017936ea0099bca762ca10989e9bab4e0b01d7c2000901797a49fcdb9337946f109ab57ae000a61bc378000a5aba36e6dc003a79baad695ae9064074c5805428f48000db, 0x15c3d0000e8256fe40022e082195803e1000f45d192d7ae002618e89644b4968002405e4db2803d8c28004c26147b0000ac2405e69e80e27836c690303043a5aa3cd7aef853f3a7822dc95a81d3a34a9571eca82f2aa108b, 0x5753e0da9b5000480bca7f36e4ccb21bc426ad47a0003043b0bc8f924149877cdd4fe6dd4030a267040b22147ae82e350f4272d501aae903a10402b072a2014002c02a2544003d77c2649fcb071e80d40fbb182c2780ead3, 0x57452cdfc450005e5c30ec1f2ba4bb0856a0c01693e1139010001202f222dd8836142b21f08003cf2c5642c80005e5c30ec1f2480c1005040ba40e01d1e8e9e1241c56a6d53ea5a3a89a0b23688648512dc367fe8d402800, 0x88f14d379204da5e5eb8ef082c69fcb078ec06e41a6aa687b22da7d81d0661246950295a7b42c85a9f24200057806c0d800634fe6228b85c8d0c4e3e18ec00262cc4686d0c004ae5c8b90004f05c8b90002c42982e05c000, 0x82c69fc92b11e2b80db314d4490e912b000b115d08f11e0007414c3144ae7b88966c4ac003a37a64b64e00070ce9e6ec0e83274e1220b484e8e3494f2e2e3a4300096053ca78004285e477ba756a9a26ebd790882e42000, 0x2669fe02041324c1c9698a000014bcb861d83e5d38ef9ba0820212b7385909213936a22daa3dc8482727b2d66ec0dc958002f2e1877820808e9d5aa689ba014760f9241210da88b9690927b48688f14d07a6d4df284d5c9c, 0x96a5da803f69fe0c00014c1b80380000596b2e0028009fc03a9e8ac2f2480183861f23b00292b4fe6dd4030a2663d2081647ae82e3518a06a07dd8a2e13c83c573312484e5aa0050012b911a0f0005e4959b72c8f5d05920, 0x4640025f90a20612c6622300052e7c2ba974530de9bf83d04d2c9bb4d30698ec5a4641766eab5864178df80021483d07800108bd10780007c4ccf626a4ba5fe39a592de0007416e2dc002074194ac2b8004b09645bc56000, 0x8248e0f52487c8ee8c21828852700014b308610002c63d47a8004c24708e0000e89f04a4948009e2768ed000578aa5548005792c5cd39a0003a0bdc860012b11022000053205c04000aca56048090000a65015e8001d0a23, 0x150598004ea9562a05400058a798f3000988ac5588001d0598b3000440bd225848200fe5c3a32a390104e08811aa8a4307e4d6e69549da098e4e364b52532d9f5c9c07232557ab9169270001e7572ae4002c41923240044a, 0x2644c8002ba9f0710e2000440bd225848200fe5c3a32a390104e08811aece4e2384d499c64c5a5734d2360b42cc598001663b4e54a24a01ec5980014c1ec3d8004ed956510a200055ce4cb716655ee5558a080527996dc9f, 0x150b6c2646c3891fd589e65469c10447e82342e251970aa5b89eb939f2798004ba27a4f4004c60aa1540014ca4a798002ca5928a4e2000566b181e83d00063e11b9531e001fc9663884c8c839a2cc0027c190320000744f8, 0x8082704408d7668e05403d5b6132361c43cc9a62796e3fce4e7c9bc453170a50397840f4001e77dcf08004b2960528a5000974f091480058c7f8ff0005e8fe5c38482008ca8e404110599d298f138ece25c524ce8e01e88d, 0x96a5956d8005e912c241007f2e1d191668a499dd2d1c8082704439507a79a5a9292dd2d8ecc4a824facf53e477473cc21578840f4004ec39e73c002236181323647f1a2798003f92cce94c7af48961208038746514933d1c, 0x4cbc0789660003c47851c1e20026302604c002620e71ce001fc86670efb8000fb4280165acb701c83d09c2715882c20c473246fc3323207b19cb30005e8120803f970e8ca8e404138220b33a531e0f4a22db7667981e800, 0x88e648661bf93a000850cc1980025acb793afe4738aba8b115af489329274004b596d2ddb2b5b1574d64e80096b2da5b8661e2bc1ad841072f524e000984f51ea000426ad695cb596d2dc02bb16b03b0b33ee7654d473b87, 0x12a08f91f000fe4738aba8b115af489329278004b596e82c20b7a93c64a8e16e81702c0014c9853065acb896e272058ec5dad981ac0b000530a349e0000147da1496b2dc0720f2cc0d64e21356b4ae138ac9ff27505841, 0x2dc5bd078de62696639aa14baa7a094339ec3780021356b4ae5acb701c852138ac83d04e7f8fb96c015079661380d41a542a827d95cc9c93b02e4f3d17a82d06f51ca52a4873c89a8a3780053e9983788f8ab6dec804c8de, 0x3787d933a5d82d07639cf64b283d898da1d20d5c13581d87d8004dd15c5ba5acb701d09c564ff1bc014b33688243b12cc73542a7a19cf641e36874b823ec00260cc26cc598004b596e03802a131f68526ec1383d09c560ae, 0x8e8d9a49c8d22420db5b0638207219883000af183306000211833060013066136b6d600263083106001598831060011bcb356ed98004c456eadc0014c46e8dc004ed2d45a8000de96b2dc074b600b3755acff84e2b85616e, 0x53c8d4e0ab76d6388fb0001bd2d65b80e00a7d929500a4c7dd352698569944196e15d02dc10ec040bb4418002ae3a80e2ea8160025acb701c7de15c1c2ccda2278ec8a09ddc12633665a841a9e86655c7501c5d420c0042b, 0x81c9561627a4bd0f041800983309b0b61000378184b596e0380288383c94e9fa6aa6d10a4e3823043a69649d1060025acb696eba9aa83293a000760205db270000de06001441a533ec20c004b596f4fd3525ca6c2ba1996e, 0x429c03800012fc89913000b18f89f100104e25c514869a223c53494930b3ca172e73e518005792c5cbb970012c0b396700055cc144293c0006f03096b2dc0700510704d29d3f938e0a05c423043a64eb61a585ba12419, 0xa3a5aaca34d54b0191f683c7dc5741c85737837265a50c193196a366f04004c60dc1b80053f4d54b25acb796cd55af3ca07c120071f6a6c7c63ac2483303aa107222712a2836070091cf51f48d8f04dd1f600130cdd1ba, 0x6bc3a874c423ec000180dea7e20e5acb701c015e504807c515e0c429bc3a80e4394a27d9b0c4b0e49020e46888d1f0fb0002991f23e00096b04cfbc1c8561b932b068725aa1c80010637a5acb77941201f1450614fc074b6, 0xe1072124dd9bc675203ca88c0fa3e4689460029b1660e41c21243900104cfba6a838598393c10012d65b80e4a494e6ec27827078560ae2de5b8b780010637a5acb701c7d92925330909de503e3ec0025acb700b278fb0ec, 0x4110a19ca60910392a9d38e9235c84b394c001e53dc6ec214192d294c001629d73ae002630230460025acb701c9aa25c1c4b707528a478491a8240ac94d0260480098c42a5e2bc813024004c698730a5d14ba1929800072, 0x89690e51c090464ce28a6832311e29c2b498990eba634ee6ccb538594d374cea51480929e541d8b126e4d0484aa8ee53817106000a617b94e0004b0bc05c4e03f17b6165ec0014c4768ec004ac4768ec00382a7f0aceba64, 0x30a0c25acb701c851c153f93ce50b7c4b8a290c5603e266a3c384248ce901c28008d47d923a8f001309479f600130ca59a92de0029e394a4d05a6e8de0000c25acb701d2d8028de1067d9c10ec6b0270b7d3f040f061ca6a, 0x78c000f5a529fe20c441850612d65b4b700ae09980fb10a265aab8500020cc283096b2dc074b600a37a09c4b428e1521b82a7f02e4f16f884ad6288e9158ba9aac9d062d86a116e3e07ae33bc17427ac004ba78cf0400083, 0x83c2ba1390b9fe3484183e0440bdc782f00036c859761b4d78f580000b2d65bcb610642c9e0db6b020c004b596e038028833d694929cdd56b3fe13c1383c5bc560ae2dce14c20e978cd8499c49a169163508300007474a0f, 0x9133327d8009513b0790f20012e98eb1d000b115d092124001e508573cce85cca6000b10a60b91720026ec3286aa7a048002173fc692b51b6f35900c7674c8cac95c1c5245c2800964570ae00058831c638004a704d294dd, 0x6a03140815e3ba32199ca60013aa778c8190002761dd3ba00276cef2bc578004ea9de3146280021694a7f8d2a7cad6952531b620c02c2782707817bc65dac0e7b3851f7024ae05e94cb68e209217311d8eaf1708a15418f2, 0xa38a7d1b3a94fea0223993507224de8009f052d5d19332600162ac90a464d639cb4666f5493d6326002623a9752001292b59bb298ac95c8652514f4a600042c6d93c00ad604f4fb2f294a7f8d21072987dbcd6bcc819d182, 0x651038110d06ec3ecdd0004a494e1b1202f33fe9f0839986f649c903746e80051c0b894929c361060154087b90f22093a4217a075e8b7c4666e8998f35e26e8004bf1e63cc004f11e63cc002bc962e451980057849c93800, 0x86c9696380021636c9e0056b027841a524a6ad67d97924129a1b15c3741382f07c5daea4999ba0013183e07c000ad16504e09c00085a5256b4aa7f8d29f694e1b15c3745e66e8db278015ac08324f3d80ea333183c978837]
private def sub_c_0_3 : List Nat := [0x70608d76ad372327033bdb7e80c96380027905955d2d03e0c9fa391000ae96208710e0006d90b1060160f42d240b1d3fa806144cd3db285db0ac3396382d0da4ac0ba008cc1418c1e4bc56380098c0a014000823071d3ab5, 0x44c774d9bd6000b2913226001311d13a20008f9d13a2000b00b116200042c6daed8850584cd2d0bab4cb34338330a01907d4e90b1c880098c1f43e8005661f43e80037442c6d93c00ad604f08358e851e519d2ed2784398b, 0x79e00249c94540d99ed80057452ce19c3000566794939292cdeb00058e5664acb3927241552c70006e8029eb106b1deb2c70004f155c112f2c34858db5db079ac09e72302e9b2510c10b20ea7a2c50add107c0511d5ccb90, 0x94ce44144dd816e39c20b967426680bca2f34312885a6072980010b8590769627a2c50ddc81dda1800043886a815044d54283a0c540303a020016309a1340026188610c001edb025b4bc4190b91e4f3dc249e94c002613cf, 0x5b42643030a2cd4da8627aa6f3221c1df1ca579c82c7000b14ef9df000532644c8000f589e2ab82242c6db5813d29a15ab746a2e619b3a9bb405e5179a190b20ea7a94c0012885a607430003d6278aae0890b1b6d604f1c3, 0xade19a3594c00262cc4676cec0013c21626442bad70a000dd10b1b64f002b5813c20e08ac74263ed0a4dd82d4b58541e826e1563800375044858051b6bb49e35813c7ac41aab58ef5a532a153d3ca15ab78662e605b3a, 0x42c4180583d44e8f85f2b30ce4aaaa96724e8f80042819e9585fa6cad619d0009aade8f80061abf0ac8e21c7242898009792c0718e30004297e2fc0002117e2fc0014adeb4a64b8a80e185f8a2c753f50e0013182f85f, 0xa4a0025f90e21c0006d90b93c3a9af52300020dd397907c12006d21000014f58db21620d76ac793819e9596656a84e90cc8a185e5403a758e000858051b6bb563d2b56a84c339ba278d604f1eb107109c2b3b61543a8fd21, 0x82cea16380000a7ac858db278d604189e374b1c1b966a5b4962140e044121a83ca6bc3ecdd00000a42c6d93c6b0b1c1b966a5a6e8f58839ba84e9093304648291b8fa4ae0e23048a4a0006d90b33ad792010ea72d95cc066, 0xa709f5e338fa76001292b5a546e86d90b00b1ea3ca7e38942e24c58a6465de535e1f74e0000db216d95e8b7aa64000dd4b400a7ac858db278d60418370911e89983674f50a7fd4155cb1c179d17c2e0c680fba4a001d3ab5, 0x1074ae8fab57ac84e5350e0bea80e1ba763a712870003752d0029eb21636c9e35810749576d3b88505833d2b2ccad53ea13a3f1edc2d0e676e9c5a0a0573494002c61402800010b00a36d769ba9687ac41a524a6ad67fd2b, 0xa7a94929cff71ef1a928003752d00290b1b7496969664fb1ec381eb278d6041c42a1d4f47da146bc6fa9e80027842dc2aaba3f4ede538393d4f4000b4140ae69d8006a0b4e96032a3e000dd4b44fb1ec858051b61c1769eb, 0x1b608976ab5812179eb2743bd0b21f4f22c2e407918c5e30f8004b22c25840025685057cef25f7254f4002bc962e49c90009e2778ef0001d057caf8009783e07c00058a3e07c0003752d0029eb1b642c41d25a5a5983827d, 0x55cae6048f80bd4f61f4288768d4e09610c4335cf2dc1f631daf3294fd42e24c5832f4c96e0002160146daed4a4ad42f2f1a574aa23b1d484a0d05a85242ca644bd111aca4004c5652ca4004bc242484002b40c41880010b, 0x4874c80043386458e7d8004fc9fe3dc3e0014b433c16652000858051b66ea5a525044bb5292b5a56b70b3538a5ab700010b00a36cdd4b4a4a08976a5256b4ae954ff4a67ac9e3581069f63dcfb826c0e0f3c61414ee7b3d6, 0x2cc9f68747b82305a1f532426aae9c46fa26565c885da770ce143ca05057cef49e720b700013c557058858db044bb5949666b0f5a532a0386c75c88280bb4ee143ca2be77a4f390a700015ad2a88f3ecad05d61a95a09c4b, 0x5db48e5a27da1932033c1187d1ee37c1ea26564ce8607950b13a1624f50add1163050899c248b09b4380010ba6d3229642183c215eb3911cb3c9edcc8000cc9c20b9722000dd4b400a7ac858db278d6041d25044bb56e329, 0x9684f1ac27da1932033c11a1d494078f2318bc4300288590ad3d00f000f5a5a27d8f642dc73847228dd1ab8584203cce95e794e429d9de3bf4ca4548b7448f007800594b251e23c0002e4272daa64002793dba4a000858db, 0x21620c02cb436b1ecdb3a78390441f1f7a6c19d352dc5f0000852dc5b8000422f85b80004197936ee9cf5800106014f59ba968b726ea5242748c07822090e0cdd0001b642d7680f2cd1ea3c8674fd0440780021636d76d23, 0xa46001098833753ea802f8112e45c2cde4a436c9e10b00b4de9b19d75b322089b6a514a84dd2ea851b00d24114e7a629bc44dd4d22ad0e0012ca5801a0340016209b13600033a6a5b9320003315a6071c8800426948dd0db, 0xa54be109d004a442e9b251a5b0762315da474b92025d8d91d520c534989b925221943154d5a86a68adde9a2d35600164a2144200209c4b4814b8001ba3d743909a5221620dd3c1c822120fbd36a5b48e235270009aa93c4b, 0x1d4eb574d2b5f112a091ea47f1a120c534dc8862aaaca687b5e21ab0006ea7d5001067acd5b8f83d04e87048a4e1c97c08927842e96a5d88d0751f9cda494e9cc336a62e84513b25f0000dd1eba4e6da870720900326f528, 0x9bd43a939b60e54a2951ab7072780e0ea5d34ae979ed8b51614a2938d86ac00213a00e0ce69eda614a5cc1ed00042e923fea754c5cc1ed001378dd52736d4a2951eba1c1c909d004a53e86d93c21620c2400c356e3e4f01c, 0x75a1c9acaee3d4ca60900a00084d291ab884e14dd1eba013e86d93c106014ac9ed1131ecdb08a74f07208d4007c712a080aa76be12e5137320a005000214ddd7c000662ce8748c56407b4001ba3d684e802529f436c85883, 0x2c298dd10c600042e7f8d256b3e86db3b6626d874c1b6407b4ae0c6674318004be6487b40000a9fe42dc2bcd1f66ac001ba9f436c9e10b10694a802133d66ae2153e70a02a6651ca48045495290f0225cc30c6a0cec330f1, 0x3753e8054dd9fe348d58c605e5e4db9b5117039a833103a3a569b547a4ba5b952f06e028000c64a642c054ff1a46ea7d08300a0bdc7bc605e000d590b0153fc692b537420c028c61162263d9b6839044fba5a4290a8c5a26, 0x5ceb9c004c5988cfcdd0001b402841a69a569aa23ad63a54b0a7a0b1383b183bee7a8ec81c9ab000e18778eca569a9749d29ec584005036a0e3c0ebc61d2121c30ef1d94ad748c60013e80508336e4ac1780010642c9e0db, 0x18c001294ff56b37529cfa01420c02d0305f04e0f42715c6d8631be1b45841f1c441f3da049ab8925fcdd0554b227063ae70f8179903077f34d4a697376547244d3105e002591732e600262cc4688c80004ae5ceb9c004f0, 0x4a494e7f82f116226139b6115502a096130ae181f1c478d1e5c653b1b44e46302f0012d1298834a53fcdf41356a028029ab71ef18748482c25840025310694a7f9be84f04d5a80a00a3689c96118c7129dc7935600085370, 0x9612c8bf17e000b0163149292000050839f4479c316105e5da80139356851d689c6682263d9b63882d20e4118f350134a5ca7750623d434871999200084e6da0e4113ee6ac0002f9f4028419851bc478b08009f402841805, 0x4c69952624a9365240002f1073e8053247192790a16123d4fd3552c4d2e1a9f1b607c7120e4474b890ca48a7913330e63932e0e6586828292000db41c07d4fd5ad2b4b4c021503244c6c931bad760e88f21492fd294a4800, 0x23cc91c649e1d25260f1ab42749a929f78386da3d88966827063bad132ce9918e118e000178839f40299238c93c479c31614294fd34a6aa6d4b0a4c7b112cd04e3ad132cee8f87209112a2814515c91e3ac6c4b490615c53, 0x138b599c072188c9d94800982c9d93800588310620006a0264193315d23a59200018e3b0b082f9f402841c1383c6f8d5b8f42749874b9c3ee0813541c5d34b0db05a0651ec573ad1121204e2d6292000b082f9f402841805, 0x2c33e802c1c856ca66426a4c81c82444b8a203121a634d114d2626e49526e4d29094f25e4028b6520026426a4b6122289914b41ca3ac718488d4e0a5179ed10003507394da96329649091d6848138b35920006a14b1923ad, 0x428e729f8206526d81f1c4838b72641d44d29719244f7322245a53b8df50070941a82e00a480018e0bc051494294fc100837383b0b0cfa00b1ec44b50649321a2048652515948008f62246382f0145250a53f04020dce0ec, 0x4b41c01b432a8550593a5b928ffcf910502aca4002b59bb0721593f4c66ce1d9e4760d5c843240012fc841080012b0841080013e844cb48f66d845411a80080fc541611508240365f67e0000c71d858417cfa01420c02949, 0x85714d31a644989b92549b934a4253c80292000b082f01420c028c71d8524bb0daa004e66ecdf356d510a1f86530460b1b638b51063800138ad47602059ac912d41b07cca5948001d8270102cd56b3767d1b68390917d9d4, 0x8390ae9413f0dc98d761b322a31c004a89de4548a80001431e7fd0010684dce02f88537a931619f4525c7d3793c0707503e5d34a2959f800002a80083426e7293005a6c6766426a0cf48c2403e897146343444869a053c1c, 0x13e0d093f0005318712b0005e67fab59ba0bc05083823090b7d2b4fa4acb23a8045210bb31018e000178c736e6d4f5c249ba0bc0002f9f40284196118f3fe2150042749a6f39c3f03b08f38c4d52780e0eaa6cc0cfb83e, 0x5ac27a9dc7934200017cdd9be716a21334fd3ec63ab501420c028de27ec2209c4b0ba90d8eaf188e3892bb0d854a813cc2b2c20027fab59ba0bc0508300a5e4900f918e4cd3f1bc9f705895a14738590bb13f798d80828c7, 0x6aaeb44f09c5ac6840002f01420c02976273441d689e138b58d080018f37e6e82f82c716a21334fd3ecb09a142904e0f2562c200017cdd9f737e0b1c5a8831e7f80a1060169f9642ec3689cd106bceb48989c6c07057e05d, 0x2c20001780a106ad67f8c72c3072089f74b45bd0a41b2c80f8e21bc18e00063cff56a0bc050832c25bcd093384e5150a0482c8584002b52c34acb78c79fe0bc0508300b270de3084fd0f9354274286858038293c3a696032, 0xa3891d2c1cc9991718ebfa3707e0d08009747e8fc0002c69a52e31392a17c892fc3d60004180a05f49909d007385e4b09f78a312134a6a4b89042a52c8eb16c3e24761ac30b99a1000ad02a0540014ad2d1bc6107112e475, 0x4d46840000a18e84c41d007385e6931f705e584d08de346c2225c510be90ce231d88e960b080029668cd1800106028178c7a4c84e8039c2f2584fb805938e0a05c9e8854f874b5e5d4684e21eb61112c3385f4872b696447, 0x3f50ad3b91e8263b0c2949873066072554c874e3a48d5d92cdcc949000a81b32ec0007dcf591e8a23b0c29918727e80026a4b91423aa5a3d6000050c742620e8039c2f349817c1c3ee5869084807d0926f5282df28e9b44b, 0x4c63b0d9b8222abf92885a1d4bdca4800214bdd7b800108bdd7b80093d10a0cc0e15c3a489c755d8d802693056ebf8004c39644c098000214bb176000108bf97600001431d09883a00e70bc9a12661c82400c00a0be93023, 0x1d2d79750326aaeb44f09c670b599a52b89114053a7a4ee78252aae22a7eaa08c43fe7fc0010a6ea7fc004ab3fe7e8002c53c0780001a101431d09883a00e70bcd2605e014119330e4120fd42b0dc5246f26a4cb14209166, 0x7043a69f4ada58d7a8e2473993322e3fa5fc7e0dc1f80003b0893826c03a57f00029202863a13107401ce179a4c7fd84451a567fc0000a18e84c41d007385e63d9492c30acd0d2605e0146f2694d49964e38281727a2152c, 0x82712c3382070502e199f848ec3a0942c4f47e00029e5541ed86b0e0000140502f18f401099493427fd3f52637820dce17982712d84067040e0a4f40b8847e0440e95d54fa9245c5fd0102a2f03f0002661a023ed817f000, 0x10601463d00427499ce179342524b09ff4fc6f0fc0de4d29aa4e0a788ee0a2e40b93d10a19d2c1d2ba82b0e04872b60f4594ac31c0030c198380700009792c0700e0000524b0c2b34202863a13107401ce179a4c0bc02b08, 0x8307e000149138cc0762ed0680d6a1161a82684004c1644584000c74a53fd5a82f01420c028de2f23e575176308215802cca563bd4027f8f2278a4b0a7620d46f00030a2219814900031d2988300ac0d078da1bc0001780a, 0x2ec31c6f01d4a53fc4294905e0155acf61063e4d0bb1738f5c20a53a563bcffb0a5009fc32c793f0b304f197670c8a2a8c94e515cff800982c959100018e0be9846a48464e2d2cc000f5e7fc272309fa8e1f83287fc004ba, 0x1be000744bf1be37c004ae57aaf4004a8220440005334548a80014b33666c0001d3f01042a84b7051687601f5da7fc003f932e65073d1c46465c0000a2ec31c6f01d4a53fc4294905e20dce3d70827fd83b1725a4b40000a, 0x3360006f0c705e9082a99232e000638de03b3d9294ff56b3752982f014014bb0852924b4bcc1383d09c571c437865cff99b484154c912d0005e4cb8852931547399ba6af4d15220138685d2b302203b1b38df3360015e8df, 0x1420c028e7a6a37d1535b336684a6d1ca5253e439a1000710de4498aa5e5c79a157a684004558927715e800138711c13303434ed38ad693e0d01a8c2a847fea09a10000b5a79ff0013a8610c2000532a41a10003b0c2b65, 0x29930a6219841aeb5e5a542768a114000580b189d93b00131662341342000178c74a4ad52997984e710de41325a37a7b00532e684fc04109716a9e267a5865c000c705e9495aa532f309ce21bc32f1552592d1bc0767b4ff, 0x6f111cdfb22000378638832f265dfcb220ab1158619700065dfc82f18e9495aa532f309ce21bc8264b46f4f601420c02c5589239d25a32a3916846d3c4ce6860952c1389c5058418c2c1d862cc644000c91bf450b30002ba, 0x106028cb8f96c294a7fab54a615592bd72de3be2aa804969c609c27a789c1174829035199280008212cb216f1df1694053c826c94004ff7f2199d1b2208212cb251c30a22046b35644001fcba356ac1e958ef50109d8627e, 0x7f22344781ba392245722b1f223a1b3b6a807d2a0ac825a0026188e11c0027c1b91f2000904271bc00063a5256a94c1780a1060146f4f625a65c7cb61644c95780df746c1cfc52b1dea013f42700a000638de9ec4b417805, 0x1310448232e00209c1e4ce2b8f607025a0009680518e94a7fab54a60bc050832df4ad341643d882d3531a826fe47a4760363d00000518e94a7fab59ba94c1780a1061c01b8728323bcb7d2b4d0591ebbb14162718d2e4, 0x8c118002ca59287824800298124178002994080500018e949298051bc0281f00500001463a524a637899cff56b3741780a1063bcb7d2b4d0591eba0b1e911e2984c0969b63fc5825a629378229071a54a9978b729d3500a, 0x59287c7a00028a9480280a05f045400de8911362824118e11696c6a8cea4a94878036378002b2958114228000145142484614e20e27c6b8d031e96a92a521e00d8de000530638c70012b10e8c7000bd00544c1060015a2ca, 0x1e913223145a0094909d2515c4b45926a0ee9743947483a8fe35a418a69ba2a879a68a197231a56e42ca098a3722fc4d2b9430002999b93720011f40537200262cc46726280014c5882c859000298860968002983d07a000, 0x42707a92c1325a31c7a47b43b059495290f05bcfbc6c866add20a813825658d3ff33219872cb772687c0041c8227dd0f00000a1201f1454a437a09c1e18e2ba2321843a1ca0e4113ee8600044a8248fd0e80000a31e26846, 0xa009490c00582707a3d8b225b4950f0230e487d2ebff1ca630cccb7112e799a15943e0028025242707a928058264b4638f48f71290fd1c8b0906365305127ddffab71ca630f09592e0665c9cb743e00002c5008d12a80252, 0x93ce0d9280025a8d619cdea501195c05a038dd994800578ae15c0004a4a013fb2285684e80005a5af595bca625a8d51bcde8e71c29404942e29e35a898ae9b13945e8c09293181864a0016521742e001502a18e6c8800213, 0x798638e13ff92a1f49739e24f2d8193ae6520026194b384708003f56ece0cc702896c665ee3b606450c93b29000b0163143286000a598e31c0016298e31c0014047a4fe6dd09d004a401692b2264aca55b94125ced9e64b6, 0x926450b8a78e91ad43b448aa9c9a7a9c90715e2645a5469990e275503265d148b2fcc940014c438870002804e513e2ba6769e001495308d071671b44000ce61e2154eb039a08009588550a8008330a13ab39000ca64f1f6, 0x1b6d61b80006cc9a833a5b8e9074e1032332dad5c0fc2164f1ac36600104a280324b51d03eaa124f254a192e1c2d71b300043e86002a800469fd92c4f8a0125a08005011e93f9b74274012900564b0b53dc2b652d066f528, 0x9712de5b4dea505bdb825a0b407018d42a82ae458b776fecc12e09985a9f132a1c870e88b5377000af258b8d6fe000761d46b0ddd50aaa466ddc004946ea7c882b776ee0025f37f6ee000168527eedd4002ca1622c40013c, 0x71a3edaa97610aae1690b2788001d73dc304e34002b508d3fc9c899570b485934100086002a52a0084d0fb4174f0720897a9712de5b2fb6cc1c2124dea50118b7a5a8e2dc1bbab81649716942d1329950e4377445a90f800, 0x7f8bcc6dbfc0000155a8467a6ba5dd0ec138ae0a7bf70ccf61da839036b5cc98a2a38ff0004c27b0f60004b89fae4dfb80000aad4234ff2ec2155c2d2164f4c003a97964c0a19997a400299bfc79600002ab508d3fdb8341, 0x42e1186d95c1a4bcdcf0fb8720015aa5a2de0150b8462b84c1a0bd3332f31551431f7249ab2e9225014002b54b45bc02a1708c1267fbc4970f493fc4f88e9a9fe13968236cae2f373c3edfe0007880155a8469fee347da0b, 0x3991da8e0c00012f99632c00128e8150200053054d02000bd13ebd89460015a96f00a11824cff89f11d35439682ae06d14f5e63b19a3f71382c433540a82f94e651c8ec64e44c840003a2612bca291d8004b17caf9400005, 0xd4002139454fb09a0dab54b43027b41c8569ed31c3f1800020dab54b45be139454fb1ea1300542e6d4230499feff25b09e80aea53fc4f88f21135439570d05e98da29eba476334726270588661e3500f6d02a82301f2b2c, 0x48b1ac3cd3463528e8437a6592e1433d218000260cc26d4cb0004f600a9fe23a428ab1693906a496938c9c9f8ae2c8f68ca1263097290ba06b481831b0012e98dae50013aa55093126002571ed3da002782e53da0026306a, 0x9080027fd3e9983000298521740cd03417a6c6c1b0a15911d80053e998ef0f92047c8face631b0012ad0220400133266ccf43e0010c00543f3766fab59fe51613c1ba88124231b54fa0890b9c584d1e86041663742e24c58, 0x4962b27fd3e08c8627b24590f3310fcd18ed211e211a126d05e9b8d7743ecf91e45d24488ab7159c0006dd2d8c01a177afa1262c96709300030002ab50924ccbf8ac8233fd0c036a8550450aae572744589ba1a4341c18fb, 0x2ff42e29a6d4df284dac498221c282a4b15811a7fa1878846849b417a6e347dae91d83fa2c51563412c3c3d81260025f8fe1fc002560fe1fc00222d34906dc40000556a124601332ff42e29a6d4df284dac498221c282822, 0x340074a4976272c6c1b0a159024c004ea17c2f80051c90efed4ac577880006000556a1249997f15912685c1141015643c76234000601338920155a8492ff42e29a6d4dedc608846126c682a89300008a4200556a12460133, 0xe008a82893827078638b24ba4b62c41d7ff3d922c87998785ff531096e61723f929a2f98d2d221624c000c026712608870a0a08802ab50925fc5650b8a73fe9f0469ba9bcdaace83a24cc288821740c8d2e47893323b0be, 0xaaf4d74ab81b424c000883406e84589e194665db11a19c7c9028e455cdec0c8190012fe5e019032002544ec9e2b140c8190012ad02a05000b10670ce001316623422340006000556a1249997f15912685c119ff4f823218, 0xb0390a8fe18ead4232f319c3ec6d15a73c814000051fc31d5a8467a6ba55c0da19c0027fd3e00aad4230499ba30099a1882342e2497f8a62b125a6d1272d22741918e3f90ac134df285b8c5752b16e43d2d4ab3300cb1a, 0x1804ce122b51265bd0c2059ecb392d3a9966aaa49b42788d08002b58240ddbda5a86d025e2000796ea4a0b7b0013760c80581c85460133848ad44996f4314b52a8ce9ed0761a8374b4f2dd49416840021b40959c0026ec19, 0x96b2d9fe3fb0013761943653c7051a9997880015a8932df374601334300165a424833038638fe42ad0a5c4b70612d9ac37019d3d80eace6fe968e9bcb3e4040b51d57212cd55493684002764ef3aa754004dd83201607215, 0x694001a11b50441c15a8932df3fc601334300167b01d59d0760937642e969350fb7f8f49d4836260aa8a1d42925504508e169426442b5669400016b4a6940025acb80612d9b83cb6fe7d4763587f80015a80542e96a02ba9, 0x43c7dd3512d82513e7b0ac7526f9eb3417f70aa193c43641b54f1c1628ffc13893000ad03686d0004c1fdcf2286385d7b561f6fec004b3260ffe498f2282d59d78fb7f6001a10220e024d5a8c0266860dabc44b4fee0e34a, 0x592418830005928590b00068509208c1c570118105116fe3fd2c49e1d51c1af1a3798d8082b4a0012f07f8ff000b247f8ff00031c773420012d65b4b797042db831400030099a1800b3755acff09224da1070044d2a09c1e, 0x10760925b6940018a4b596f2e208c1c6941c0113227f8ca42729f24f1ce5caaa920ca4004b596d2de5c32292b2e49385f0fb1cdfe25833313cd026a6e0ae1fe0008e68588344f6d69a8339a0570dc1fe00097841883000, 0x7c37a121459bc944ced284b51c63a9c346af3c6000000a8606013312694a8021374f07208cb596c2b17db146520c818d42a82ab9a5070848d080e37f3b075288a5a7f8a85503758e08d4498004672565cbfc000b14ec1d8, 0x61f1c13e215a5d11a3b00058a794f2800708f30c64090010b1a5471a511d458a7c660c3cea04d6eaca4002bc61ec3c0008461ec3c004b596e70d503cc46b1c6380ac4300016016d2da0015986f0de00049a538230710a048, 0x6350aa09f01365250c25a384a7e944e09262b2263c71fe7c9ac1f0000ae5574dd9bcd2a1616d6292d65b4b79712525ca186522b1a14098ecd30480a678ed70832180012e9e3bc70013aa558a614c00016b4c698000141e5, 0x4362843680005ad450d800a855055cc948373761942a436134828153e4299aa0ec66822866b6b5a247066800332f38d921b000b290da18000c525acb60612de5c0934a70460e21400abec1934a8581c037c249bb378ce81c, 0x18f1483430919a3d8a90009da5487b00074a3da434a019a0025acb618000049a538230710a0051807c1d398b9baad67f9761b44e61225a2debec380228550ca0dc941a40d90c2630db50a1e5415722c4669c331c4bc48399, 0x5031c4563428e006d0b046a22ca400314a00016924562d21ad0db09552080c3b308962c9688007f27c10d8002984a0f800012694e08c1c0da96d0a0050e104a2525106415923c425f6301d398b56b0c8a88462dea046901b, 0x9692da5bcb8a000726f4114b685002bae8120c6a1541136ae4a4b29a3911a34ce01fca1c248b16bd16c87b2a888ca4004c1654ca8004bc21e43c003149692da5bcb812694e0e411848945a501c9ba1b52d80548014d68d29, 0x28b1d66f25aa501b4000934a70460e06d4b6850a925a53ead5d3cb59712de5b2fb0640c5a55420e026e124de0394a2700ac88d1c120053502b44a900012694ca9424652674a900012694e0e06d543254a94249bae9e5cb14, 0x927074a0832372ca4005008f4851298059bc9440e52883a85d68ab72864c1551b99240c65c8e1a8426d9889e112d716880000b4a024a5a2a51ae363445a200120a868a71553715200024d29c1c8221b5509520900f86f424, 0x42801568cb87060720cc0e18e855cf15a554479ff9d35a20003687226608c498481bcd7d68b2a000b463ac718e8a796880028b400062144a601568c1981c31d0ac5189612521c534dcca52d1528ab1ad4aad1000ade59aaa, 0x11d239a36908001554748e72ce3b0002ecd41af8003ecdd8c134c0011e90a25300a516802d136ed325b351832d7d68800885039c683283b0492ab5f000944ce9f66a2001c1c9e0390660721573cf3097b4c0005168047a, 0xd81b0001b54291d947b8a798635478009f0634c680000aa3d5ac1b42ea3c004844a6850dab5100a8560b28f09313e238a74d490e35c575029b22928f00121129a1436ad4402a1582d1422426a482a3e354575029b22928f, 0x366a3c004ba63ec7c004f063ec7c004bf1d0398730001d13e09a935000014a1ccd99f2cd0bc9056a386803567063a667800837256800e1706d5874ccf0007089749599a0002707d8e9280003cc31c709c549525d250002b2, 0x648635e60d0000cd08f0b299e0006d0e970728000251038dd98f8001261b4119330e4ca968c7a42894cdaa7f6a3109a603271a3004f35f51f0cd9cc286441b24a48494133d879351ccbb0834901e4cdc480a663eef8bf1fa, 0x56a96a15a633665bdaa3243e8791af374238c90004be6e8dd00050399e4f06db54a1c0025bb019d80004f08971af7000253428c7e2147a00add8193dc18027a50383a06d7c6850099f37d5ac1b1d87150bb5482cfd52d433, 0x278c920b0c738b12e6fa47a014919c1cc17c31157aaf0011ea762144a6015925006e92f9cf5144b50cd94b240011d63a2aa5430ce8a00042f1d63a2355430ce5f0008a114535374000ad60da5a42f0acdca636490ed92000, 0x1fd145908b164200262b216420023d2144a738c6849e55e7d844cb7a0709a8041283ac7e210e900b438763546487d60b0c74ab14619cbe542e79d7ccd64800129a1463f10a718d01d327a3d005064f7276503a1c3b1aa09c, 0x1a03d063c4f88e9a921c168d9375208d000001628c4b09290e238d000024d0a25300a1b4119330e51e9952d19c6a3d8fc421a127874aaf83b098fb50096ec904c831a85505572b91f0c85a53748672f95539e0da0020b0c7, 0xf31ad90800574661920001324e63d37408c5bd68ae95966084e0b26ece0cf8cb896cbe19080008c36c762d21382c85891ea812daa0aaf5a200258bec55e0020e41151ed29ba44b48e6462528f00031cf5c1651e00129805, 0x4624d29c428f41b50a005272265908e9940dda5c4b796cc50f8949652dd0232d15a4d604e321001058c50c71fc2717c32900024d29c4213208c6806d42801590c1618e1147f451896b2c24a4311114d74a6e6491558d295, 0x5d2c84000934291e994ca07b81b402b7408c5bdf60875d3438763ec00001423093428f7036bec1b63b168ccf060fb00006d126851c689c278b2d690da7d8001ee32a940d7daa38d0012e25bcb66b0ca8004b796ce3594800, 0x28b0660750042a31e28c4b09290e29a6e498929f625599f1d20ec5548f1ad4342b51ca424da8f0006452ac2b56f1d13ba649672366780082512923bec00024d29c428f41b50a005046c85ee329940fb281b5fa1d05876045, 0x82c31c228fe6421255ac508914b520c6a99e91d4934c8ce121908008ae9ca2a87969ebe46fccf0005328eb4f0000147f04518e9fe27c47a5a90da7c555271ad042f903637d90800214be57c800126851298051a0a3d90848, 0xa3a001478934a71090a0050466dd3fb2105e12271b4ca1c12627c474d464521c338af1d92626c8bc7150acdf56f401908004a6ad6284484d490453c6a81091e15c574c2991262509334380028f4fe6dc118934a71090a005, 0x12685129805884a3d90c1c8230902402236b4755ac50a00e9c33a5b970c5194c74132709691996d62204e0fc654a3c000934a6c86120220910460e4428f41b50a00508c96a0dc74a00e9d5087d628ca64a899972b496a0c5, 0x8f41b50a34a2de9aa15a634c86cc7e8481bc0329744b88c90e96c534dc9312549b934a4253c801fa000fb3763603a9e83645d23f47e800983309b2364001309e83d0000149e83d00012a8d81b000107208b4a6420023d06d, 0x49462a2a8795c830625a5d8ea85ca92b7856aaa59a7751d22a4d9c7476999e800c000aea7c1c738e001620c118200120c534dc931254556e21e58d3640011ae3634452000049a5351e9459082300b3766f52808c1260919d, 0x1a000227c474d490e258d000024d0a25300b1e947cdd9bc944ced28092119908231fa030fb4b736e22468290a06d90060001fa24d29a8f4a2c8402cdd9bd4a0230498250768019d4281206f00c520905b245311042d3724c, 0x96cc51948ac1327c6a101a47713c33ad211027114a2900094e0e41174e2b0683213e35080d4b596d2de5c0051e81247fc084b1129f61668e67a943c5d1fa9051dbc1476000a62e647600299c0a1fa000028d01e902225bec, 0x162cd04f0a123c9a92e44a7d9254a8c66224a3c0ab99282030000e53c2e4d478001a113e23a6a48715d2626c4a1178e2a3b9c8a32734e81a00024cc964bc8ec000934a603099b214a3090114428220f836a14a00e9e5acb7, 0x2de90e448fe89715d0dae96549cd2610f13927e222d25b6055a0015000b10618150001b449a144a60140613307d07208b214a310a1202245337d5a84908c968b7c2a8653a4680ac317280bb1391a4ba57d8ec06d50aa0ab9]
private def sub_c_0_4 : List Nat := [0xa0f9d3b14158d080a8494b1382384464814ba2bc5d4e693120c810f030d40d290de5b64981b97217d82015000a051fc2c1860000280c0e41c049a538493741f3a7158d098a4b496f2e28019d8220dc36d1188e29e26046, 0x8bc1ae43309452094c839a5cc00134d2b5ca8a40000c0e01c849a53822054680058493766f5280929bd24c538bd32d209c59cd394b68000160bc680009bb3792046888d1f03680012694c060720e10926ed009bd0460e06d, 0x4fb03a6ec4668116e29a3f0f030e0baa94f8a292502905526e4c2636c80026302a0540013ea8089cd000000c0e0014b6c5718f1183907712694e124dd8220546800a74ec525a4b797137a9416f08c1241bc8990686d25461, 0xa511d52d01500024d2980c0e01ca1241c8233766f015a509683696d8eb12d2e00c0005b40607212694c384249bb0440a8d0014e9e0e4dea5096a3896f00a11824c5718e1de232e648314e2d9670f14a5b231a734198b6800, 0x731191be5401e27848053ba82df9f82044080008537e6fc002584b22ee5dc004ae5c6b8c000058963d1293a743c711730a76c80012624a906b98004618bc9acb680000a31e0734289d3766f2528389700a9c4158e9c49800, 0x1b44e469154532bede0ad61407904e9476a8d18891151a8cbc6a000982cbd978009d43506a00098b311a33460013b65594728e00299bc17820011f406782002581542a800225a5c4b5254b7447378b8cbba9317b3e845089, 0x9f422a9db8fa803689cd4118c318003a92a85ccbbc328b05c5020006181e42637c2a800002c4b1265b87a0c74d45b5b22b508d3fdca0b201894d0a24c8389712d42a8652550c26361d0f13a2043889b53b18b94329646976, 0x758000293da758002591482900026234668c0011f3ac68c002584b22f85f0004c335a6b40000c4a6f186a38f272cbc004b17ce3500000589624cb70f418e9a8b6b6456a11a7f8b20183520f21e3ee4b502100388f18de2e3, 0x428becc59393640000600589624cb70f418e9a8b6b6456a118592e337822aa0541a842827d0c69fe40197c1c43c9690a24c8550ca41a184c66c9871ad1a25f151c3c86ad193a148758f05dc9ef290001631ef3de002613ac, 0x71e1567f37c938105983ac10aee40039e798eb09812e922eb00039e7984bdd6000272265c7b309fd271a300089624cb70051e831d3516d6c93fe9f0c69133315a846164030de2e311550050148365078fb92d6f652000253, 0x1269a8b696e6c831a6e8c600112c4996e00a3d063a6a2dad927fd3e56a119ca0b201831a44ccc29071136c834990790f1f725aea5bdbd625c504709705acc30502ae572744453467725d86d35618c0020f1f7752f590f303, 0x4db18135b469048ba94b0c1260027fcdd8b01e69a2042a8c6943529216b3a43cf629ac01a300089624cb700518e3d00626a18d1b0a4241526ad60dc273a294c6300089296a0e1d10011622d878a52c30a400000b12c7a0c7, 0x97841082000985305b636c00008811c4e77200224c5a04612d83b960010128e4890974d183c49046d90002bc962e59a300045d4a5860c6000016258c71e80304996e18d04685c492fe94929c538b0ad60f427496118969c4, 0x8bf1527020c9bcf9e123e700130ca5cf57ce0005c0bd2092257808d7b40027b9b5968e58000cd1c85102584ca391fc468a22f8d763f1046d8000669447662716d8e44700d5352676c8e59dcb0741065db617c209205b2000, 0x1df1260883e8d85152240a0012185c0cd1c8510bc9ec4e61ad7eb7a2094723f0a22f8fca41d4116f50203000962fc9f9000214bf57e800108bf57e8001703356db076180d4bcb0a1de9a695ab572c7b13ecb49faf6a2997c, 0xee2e05bd40a823541f00d28a0dc35b4e6f4dfa220a490e034004528d32ad2231982309295cde9c0d38000b7a815045c0ef3d89a41b86b8b6291f937e1aade9a74aba56c646a80029946a558003ced39a70005883546a800, 0x2984f9a700070e3356db931c8510c7bb3138cd45c3466c9219b63e704408e5a0773b33de7ec068149a406c8911a289aeb7a2091fc6a80d0013e26114c574df46a80019ab6c5c4866d81de0340a4d25105e80d8a65f006800, 0x67e5a0b400012c2f0172b098f3262d51e35115cb40002162205e096270afc4b8d695235d611cb05cac2601ca9772f55d93755b31e649468cf119b50bd35115e2e9a967e1c5394188aa1e8a3000a384a0fe1462d111094000, 0x9c06a43d00030a0586e10b70d3f43f8bc12c4e15f8971ad2a46bac23960b9584c03952ee5eabb26eab49409e28c08a0c04c1521e8b41a93551743d0002162205e0962703595fca91aeb08e582e561300e54bb97aaec9b897, 0x12e35a548d758472c172b098072a5dcbd5764dd56caf0f412c81af00e2088c1ba4352ad62e980418e70ac12621944a128370e2000858dc02c2f04b1381acafe548d758472c172b098072a5dcbd5764dc3d27d50111823ba4, 0x1b842dc30880fe2f04b1381acafe548d758472c172b098072a5dcbd5764de5788c9fa1c53fba43526a95ac5d418131ce1502b04989f51213ccf85bab615aaf81b2f02063c28e0710006140b0dc216e1a7e87f1782589c2bf, 0xa8a0d6355408aaf0c5254154a0b817000214e04170002980580b0001b80585e0962703595fca91aeb08e582e561300e54bb97aaec9b985216e1838c104ff1e1d20dd0446a4d545d8ae1305ea6f4d8bc23f10302c000c2816, 0x3f2fb43d000974f20388002988bc1700070e3356db931c8510c780d110cd45c34669d4f1dc82e096db28e45a90c2345120832ed74be104902034000b8110c1d86179240e5877a7e02ca02084043b33f68e4897c0f69bd0b7, 0x3b32d0ed4528fe99d1cc568c282134abd12c0003f82e9068e46ac814100e5f6abd4d22300047f8fc8e43f80070e12e8e04c01a3356db931c8510c78b86d82345134690c0b9aec832088e629c810e29a50414a8ab126a11dc, 0xa00003d335138e1c2604b01a3356db93288231bc07f12c0e5f69d93b52d0460009052051c8960001e99a89c110e1c2604b01a3356db931c8511a308c208259f68398ad20864ab912e2a4460005942e854800982cb84b800, 0x6f0d19338ad895172910d14523bd3f0ba81f0692b8bc420325ce07a0012c8aa8c90013766fc3284471674ce49d02f0000cd5b749905cdd882e707b0ba0008201cbed57a9a44bae52954ade10ad0012e9e2897000ad165050, 0x9122305d08d144d746b000726cd44409c1742e8000ba07c5e5860ba0003bc568234fcec5862d98202785d0002962b45680058a620568008d84804600001ae1c66adb726510c784b0981e99a888138232434528fe1fd1c850, 0x15a08d83ad90cac286e4475982b40043e3c09b8650dc1b8002573521b80006b07a01ae1c66adb1c8510c7c891182e8468a26bade83f82e09f20c6ba391740025d31e1ae001594ac09e13c0007a70e3356d8e428863dbc104, 0x1760016214c1762ec0037a2081fc6a82e9062e8000cd5b6de29887f90c2594a8ba60e08811c6912c00066adba5619d5ac488c4840648d17382e80007a01ae1c66adb7263585d5311701fd9ac861102704b29557b15624c5a, 0x19ab6dc9cfa28876456b35138ec41b89e5b22b4000b7a81504523f215a0003d00d70e3356db931c863c5689668d2244634e4d49a45d0bb0a120e2a0d5a571858386b0440f8f64b49ee2580014c474354002f25fa2345dad0, 0x4404ca43238174001fc86670e27044100090bd1d2944846ecd6db939f2799d0a286f11f91097c8fe132239bf60e2e80038712c2f43d00d19ab6dc9cfa68cd393526988f16e29a211aa7b056cb40449f5860ad0002583d387, 0x174884e24534d29a2288d60002f67d46704464aa28ba174000440bd9f43356dcb4044c1e95ab5418d14bcc7b38864aa28ba1760017a5200908c9103a58a52023f2db4425f1524478fe131838651749a534463174000440ba, 0x90f500520bb000c1e1f447820649860bb37e2ec002ba29866106bca176001c389617a1e8068cd5b6e4e7d18f15b4c45c3351102705d8d67622796c8220460de234693d911533865632c682804f4d118e3f0d515a0005e979, 0x13c1740d6000c30110238142ec000ad70e2585e87a19ab6dc9cfa2883bc118bb66a2e05bb0ca80a013fd418d51e6a28a43b3155f927214800066adb7262b47782370e2585e87a9f45104409c7622ecec89e7dab64510b7, 0x1e831ddcc4c89a0283d41c4b49723a8960005323e87a000034668e428863c4409c164d69a30fea631182780019ab6dc9b8701a1e84b0bd15a290bc8bba622e19a8ba4431fa4304f9023594a8b3892b641180d0012b86b0d6, 0x12c000068cd1c8510c78881382c9ad3461fc3fdbc45815a0004b00d19ab6c7214431ec1c228a46f14c45c45866a3fc4409c6b42580000d19ab6d8384568cc307a2f40151305200001a3356db9304408c1f14509ecd45c346, 0x334a20ba969130eca217db17a4302e8acfc8960bb0013e8112208bc5f06aa218bf20e07d4537829e2acdd4970585d000a3911a290a2440769f18ad000034668e428863c4b04ba382b59ac04170289a335d1e831c82458, 0x389376268dd08c2380008e0f33e866adb044bd05d0d690d178be45f08cb585a0dd9bb06e13c144a67460b1e0378238000544822fc6e0dd0012b86e0dc0013c16f0dc001309608d6000334a20bb76ef8e021d99691997a0bb, 0x4408c1f3b90ee291ca4566321ac520002984885200012c03466adb72663da30f418e238520220460f9dcc4c89a5140507a8389692e47511c0006694418e2b47a0b20f02ec5148990e0e2a154155cae44708e00023a2640e, 0x8cc1c1144c81c02920413148000040070cec1c1103e89a2ec0008e19a5116db9312c2b54908f01a63c522b51747101f44714ec1d4a45c9109a81a8a257afb45200056b136244e39c537a0a2414a516e0b26a17400023307, 0x27019b3870028081800588294528008931560b27049f18c7800052503a26a4038904cc92941ad1262aa724e118c6e80056a19e2545c5009042d8d60005302d85b0000881f44d176000669445b6e4c4b0ad11c034520bb, 0x52890224c240f42ec0008e11e258068cd5b6e4e7d0e428863c56a921483fc248f4176c1c6ecfc5e8bc209c51480304e219252890e0d44050a4847b2fc1e019e2b44a8b921a2f8d176e296a10a3a8040dad2f81102819c0a4, 0x3356d8390f1462232d608a4880000a5e808c1f50a28a0bd4918079240c0014c5882d45a80011c23c068cd5b6e4c5204518ec1c1102307c5148180a05f428c0292792290004138a21245db1a2df12608a46206000a2ccb, 0x8c4e2262808d4a506b4554e49c231903000bd02313730f172319281a2f8c9c00098d4109b8005ac22189aed1fe4c800126264a009300011e3356d9448951ac945187dab581a932000531049280000bca2d0a300a49e4926, 0x28840e099268a21242330804408c058bb8a6885db83914521c0580082623c66adb2880f98404508c2b54924024419e2b45c90c4a22f8d176e498000f082c9189100011f3e866adb288bd0050b58207667e90324449899045, 0x6bafb4f91288bc5f110c0f14f1328010f9104e01130023e0c56b36f13c4f8001e77e24e00048644115a070770a643811a0f2500014924082890d29c5b82c9a8930001444a24410300111e29c87442289db8bb00023c66adb, 0x1e831c932929f4b6e0f28250b240944b48f7084112203883447b45e81f17d819bc0a71560b24b250000668e4288d75db8c71e82ca7d4fd251178be2218bf03e260460444f8de4dd8ab059259280013f4669d95b6390a23b7, 0x486c220b86701600041c1319ab6c4724088d14a432203b42904700005a14a000a400104e0741404490d29b088b70583388e000258068cd5b6e4ca218f11c23c5200b1e831c56a9217640c942f40151300580019a511dba94, 0x15a0005c2b514916c5d45c52829dbe27e1480015a8b812ca55492ae6f9164f00a7148001620d312c0018404600e0203388e00003466adb726390a218f12c02d9a8881382c9ad3461fc3fc41c1311ca55492478b511a2c022, 0x1a2c99a8b801623dec14460eb5881bb5140279572b98f627ea10ad5281e623c532f876c9c0ad000df15ec557da9c49645615a0005c0b29f49a852046378c1d6b0ad12ca555737c3c02900008f17116c81a9476adf04f43e, 0x3da3086980098c1642c8009131b046a707b1209388bb000ad45d27e4e029e2a0ad00003466adb11c2c99a80b7262e05253015a1195a8ba176df22aa7e4e029e2a0a4000ad54a4478a69f8be4118a89105d80019ab6dc9cfa, 0x8be6f13f1e087d1b1571d9a835081c0bb7e435456800a662ec5d80047d0305d80019ab6c470b29f51695ec498aa12c568465ac2ec699e04dd0f8940ca15a0025734d25000066adb81e29e6ec4182c3d929a4b6060742cb30, 0x11ad746992876e88c824581a600066944251178ed02e7dafc8961280005f06ac83250000668e4288d762b45b90c4122f3b72f8356418d30003356d8a4618034470b266a02dc9cfa28863c56a6a8ad12a4336c8bcdf0be271, 0x1482b58607815a0000580d19ab6dc9cfa1c8510c782211c2c99a8a461834d040390f1472294588b42364326a6bb1848217c6f8ed631046378b5a1f09e1a600066adb7260885230c01a238593359f8390a218f15a1e6448a2, 0x13743d2444a51720ba3f258000568d38983356db930469f85246c6181e45200068d04d2012800034e074dd88c02c66adb7262b411bb96f94c5053460eee7e0b90c47e62e2d87a17b170568001d0430860001a711866adb, 0xa6ae069b2d15a000a62341a600056a804ff13c568009ba3356dba782e4311fc568b661e4345e2f94262fb7c0f4828c58ad00002c66adb1a703a230ad2502922707727c290004dd259070fba5127105dcf93e00053109138, 0x5b6e4e7d0ad88d1481127d90c4a09f4128c2168be3008c4118568009ba9a833b000861680e1f66fe6749f0001d054c940009ba290058cd5b6e4e7d0ad4d419da32407434c5493d84faa02263a76f8a522997c4df18cb7b1a, 0x808411ec0ad00138a241539c854c004dd9bd1260894a9dcba87d0d93ecc01228468d7388a9ce42aa0022cce62a60025f8e81b2364004bf1f43e8004c3296678a500014e9fe24c114885180044c89c9fc9f00014802c068cd, 0x82c1552981d893155bfa7f496164594102647b46513e0006f13fba84a73d80ec126fe9a89f0004a4e9e0b27f378410000a401603466adb7273ea6ecde15aee5a013e9f8518aaa7f88f040a984660ec4d17088a112219ac44, 0x19ab6dc9cfa0453f13eb075da2219aad617023dec295072df1daa7f13d0405680001603466adb7273e8520ad81d050114fc4fa4f95aa5274f0593fc4789e29d3545968c64c5200081c9f60a0cd5b6119839048823d98013e, 0xd6bb4443355ac40c4f3b50d6000068a408a02c66adb7273e983b1a06e221dab35144554000cd5b6e4c520ad9693f4068c768c1147f00b9f408d4027f5da4ca2388813cde0c9b35a3823c513b527c000068c768c1147f00b, 0x8d33f41ba4615a62c278001d14485680061104c1102384891a34b7ca621ac0000d14831da30ad0d613c5c33509e0009f0cd5b6e4c520ad9693f4068c768c1147f00b9f4391be29452b11623c5390ef60be26f5f45543cc82, 0x8ac2219a8c112ccc0b08ea2b000260cc26d25540029452b2049f000826c20358224811183580056a1167006b9bc40c00088138d685200001603466adb7273e85204518ed1827b088261ac110234a26749c4dd4812d0fb3a7, 0x16034278f468c1248186b8a304cac1220cf0387f8e428863d4951c8a5218ed1558c42219ac041702884b3b75727fc548a90003356db93016034278f468c1248186b8263fc7218f480946294862509263197c27d16833955, 0x220015caae76ad744f09fa843acb0a543e310982982630bf8e7812022fb4f21973407c9df0110012aa779a532e000748eb83e3ac004bc1d63ac00541141509da81a1447a643a438805a0c11880012e9de9680003356db93, 0x342784956a3356db930163d1a31030d71460995824419c54c5690d17c64c527434c62e44a81d3f07fcfa1c8510c7b35182ce19818855cae4088a376a27875b5e29460a2101100029451ac814600060ab902229451ac8, 0x7dab580d0350e261cbe4630d60006698f2883900684f1fe2919a8f468c1255a80b5b6e4e7d4138a240c3595881c488114fc0ce2a62e45690d14a2fd31742324088c14fccc1d3b7c880a503cb051d260a43af0630d797f011, 0x16af5ca80d000334c79441c8b6dc9cfa01a02c278ff0923d1a30a466a0445c08f0d6df011a804fef620829212c7667ed1c144ed5f689e5acc9c1a80b00023c5c4fa19ab6ca229452b21dec0a24faed65a0374067644f542, 0x9e00002c4b18e94a0b4dea003d00624114f14d3f26ea5115423079a68c318d0df30a42c663009fc071c601100024c02c4b18e3d0064dd56b03a0b0462dc94e13a7e36d11d89a4230a42e2ac5a4e29c0634822eec3012b98, 0x89631c06a5282d400498b21e803008c6c9129f8db44789813c232e36266148598a600071c64fe1c08b829c5a8a4099358573b52092549f3da32c650c2a8108450249436e680580b000ac82b85700103d5a8a74a454e0b4de, 0x8d16c3c2e4198c685f90e01b501884eca820c56406b0013e0ca80d00024c02c4b18e3d00600d4a505a6f00b96b2e18a16e8989fa3652848211a29a6e2cf1543cd34198c68788df30ae55848290160001482a8c00a400005, 0x9baad60716d12c28e0dc274b494e15a634cb26d260a40009f8db1bc146000be2395461c44b0009881c43880047cea83880089602dca26a126014590c71e80325acb896e0c18a16e93903a2344c9bb37a05a7e6611b294241, 0xd71e8f5b748d90721584648298d32c538b0520b3a4a4dc1e294cb8936c69118d5a681c4498004fc2b0e218b0d600002c4b18e3d0060930169a8359481491b13f0a3898ad62a16d49402c0026a00a31c7a00c4825dd498bd, 0x8d3fe6e80b8969aa254127282c8638f40191e8f5c6c83709d0ba534290cc5214861c5dd41c93618158529761a4c416b08914a0015bb002b22940003056f2e659aaa926290000058963d005a6a89f129ca0c701894a80213, 0x1a453d023106f92267d20b998e61479cc7ea24c0000c00b12c7a0c74d402e278a5158520e227e126ad4234ff895049ca0b28388792d2143650a835a184c65d89c8d229ef056b30c40015aa1310a8222aa00a900001449ab5, 0x54270d504937fe0a0792eb1d60016ead6a06f346a80083b0492e8a900024c0580589631c7a00c89e5213f50b14a0000580589631c7a00c4d4e520944f1273755acff08d4f852a7e158710a40a94a74167b41e3eec0c96976, 0x83d010ceb512003806ab6121e2940014c5b0354000a5016016258b218e031292539baad67fc1e81c118968a99ecc0d2e9761b44e507cfe2003547590314a001ff9039251b8e088933240c0018c1e4665ab1b6282ea481800, 0x14a2b25acb700b12c7a00c18f1304984f08cc4cc2c476292da5c00b16494e0b4dd4a267453b6191243e020cc1aa40c00093016016258b218e3d0060a58230593f1b69bb1e6238a789813e8021391211a8631315261485d08, 0x4ba54a3a1030002944980589631e6ec2782c94c6a80012602c02c4b16431c7a00c14b2d65c4b796cc505644789813e27846626b8cc290383c4b52e9488e6daccc9211683306ad4080950644d426fc0e052800574690a4000, 0x8b0124498001e81262881100003002c4b1e831c0589314b1ea360d54a429d2090382305a29c5883c044cea6e4a32e25bb618aa4383c8cc01600002c4b25a2963609301631c7a252a0084c53a4182305a92c580232e50eab7, 0x8f71d408c4711c31c228fe8a2b710bcb8202c2085d2d2b916dcf2472ec368e90a50000140880b4868512980c12705a2153e8b0a48934879982962896f42e96a19ab71483484708e00003002cb92b2238528009bb37920528, 0x7d89ae3124a2b09602f96363ac34974952c20020e42b4c29ea4c958000ad52624a8c64840040e88c9008180014a02e0f24342894c0600588e9f8561c40d7045d3ab59fe118b78d261031c934581aa00005c1e48685006005, 0x90e46cb0d3e9f53f9d2ccc43e64a68cd29a735a6c4d90e6c357e0e12c2001590730e600052c1e4a6850028d5092ad68006b01911a2cc522c30462d1b6a8a5f0000051aa3d00630814b07929a14092ad68006b01646c33cfa, 0xfcfb033cc85f44643f00097e4648c8008d520535988001079d2c52480a49d0c4290f4fa6621f2b334586cd29a735a6c4d90e609cc93999f45f0000a583c94d0a0051aa1255ad000d63d005a430185f12029274305a2140e, 0x83c0146a8f409248452a53428ad68006b1fe02d2180c31091c3f18f2b06556e5130be1f8000a583c94d0a0051aa1255ad000d60327f10074e6d8b1c952b2c35cc82832a001f641d642d2a6430e36c40219b5131e00135aa2, 0x32ae9dc1c3336d2790abac2f80025acb82c200052c1e4a6850028d5092ad68006b1fe3d005a4301840c3f4b59705b96e3ec8d419e9807e00002e0f10300a3547a04924229529a1456b40035a43018584be1880fd4c03f000, 0x1a48d54139e8ce4045280001603002c1e4a6851218a51aa3d0248ff56b4003587e08b3816e4de2c2c208597c84919e0c9b67425698bb0d0e61f8000051aa3d00607e08a3fd6e1616113f824ab59c137a800a583c85129900, 0x487431d38051271622927e1e81247f9213114c08d90b3a4ba4338d50013f80580c14a40e074dda6f400528009fc1f80580c00a31c228fe826c2129a1448642e968a59ba67520251a0119ce91011d4e0c528007ac42e21419, 0x32a000529004293f86aa538852800600518e1147f3082164f2968d2707279749d26a80c8be00014a4027f00c00b37680213a6ee0cce81c1d4354638451fcc217490b1aa0027f0a520137509d007063a80e00b0194dd2019d, 0x3ee656199c1504f322c1b63569063dc481121196b195000354529009fc1f80580c00a94d0a2432f9058ca91b1e91609317c00110a5000c00a42c9e0db7ac349cf4a67068d550c9e850d50ca8325d2c08221950010b1a5274, 0x3494c0d2d0b89321d444cc350ea4acbdc5ac654003a98da504973af3500013f1b6626f30a41a50007dc51ba97acb59ee46d2824b9d79a4000e3d8181d3300000287e2f904c968b218e3d06a8a52013f80580c43d10a0b1be, 0x34800266492a38a08a780000a65509ab508c5f213c1318e3d06a8a52013f80580c4fc6d851c476270594a3782166622d14f712c1c128d50000143f17c8264b4590c71e8294804fe016030caa5256b3fe13846a7c6f8cc139, 0x207401d3a7e36cc74e197c25d0ccc93029bc150a9995000ae8dd97c000c216e0db1aa0003f00b0180167f0a52005f20992d32a84c7dcff37c354d20a5000690fba888926900053e29e690d200043cea4cc13928238497356, 0x1904d0f0b278c6a27d1a929eea5eb0e125c6a8bb085660524762ed350000d53603540007d8da7586a8001f7511124d480043c1f80580c37c660d20da3500005287e0160300292d46a8de098d592094d2184608a1115ac51, 0xbf058d58000fc02d4400c00a124234478a6c213725c8aa6ec002142ed401e64df36c51671c1b38a238d58001e831c934583540003f00c00ae9d5a84635094d0a41c82262d2e16f610348d400000ae9d5a846a7c2943f00b, 0x60e6ec000a501603002a43354354229ab35600005903356015219aa42894c3f04656b14490d0036d14dd619d82d0cc33a827d9148ac26b3560000280b4866a90a2530fc030e1aa0356e79eb1bb61114422a7e36cf318e99d, 0x78c92c2cb137b07b4a4a7118527c2c8005652b021042000e78a092e37d1ee1f1b634ac4cc10852926940009e112ed8df00000a6ae098c71e81f80580c88f1613f29284f4905d45b4a540109ccc08c9a981b9e82c14deb170, 0x528014d5c1318e3d05287e0194c22d455504e842c8daa0083e6ec2715d05a141b64973d9ec16d4e8976160590001f805d3e3506ed4280535704c63a948b4a0a483a18ab4c0060b25acde07a0a56066950984284f0593f1b6, 0xb21195aa418911522ca705251562e26a0b2000029a835704c590f414a0302c90b1b65b576acd8f62242c80000a6a0d5c131643d29f07e0160316b0593eee50a796d84f401099a50b20013f1b66265b40000ba7c6a0ddb78, 0x2a629ea2a411e83fe09d2e2426762d45231e62135a892b0f3ce19580001f80580c00a6542ccff4a540109ba7885495cf1ab9bcf58a092e8270847a0c71646f96b0466f34a0a9a7e14e1640053e016014d41ab82631cdda94, 0xb00002c9c400a1195aa13a001f92952508a294061b62b105a2118f32b0ae19ab761c388a0b6b6b86e53d53b1330b1698322b00015005f63a654001c33830ccc780036c164e200508cad509d004a41143f00b01937a86379, 0x32a484044fa236f59811a5363228b01bb740560002c94346ec004b02c0580001a83569d0d61b1001308d61ac000149ec9ac0013e0d89ab0012b1121a800040d5aa828a51654b98835815231a470b0f3c6bb2434a0015a058, 0x186aa23c538b109d49252a0116d0f26a4ba9ba0b455a18a22160a98569e8ca8000160142304556a56008c518902e920a928b05600000508cad509d004a41142c87e016030e21588390450f2a1386a812e05f64419d21903, 0x18e1f929500427495819a5062adcdc94134a0000280c14a5606a8b218e1f805c7b32a90e13a52a0084e929a556ef58a08e125cb584f0896b865400303a4a7dd509c382d4300e5376eb3e8140f25e26940000518e3d03f00b, 0x78f4ec4f4792b00015a03a0740000600514a5606a8c732a02c7a05938911d219a59baad4d8cff164b8c5a540a829a8de44f9f54ed979b100087a0b0a3362000ca859018014529581aa2c87a1c45c62d2a0541a8402e23a43, 0xa81504c40677d94ed7c13c2373e98e97c25c63cc93029bc150a98590010469846a90262138c603100002c8a50fc02c060052b03547a0c7164654e22e388e2d14a285a81506a101a34b374d8d0b8b46d8b6a822910c98e83a, 0x72e40c498292dd299f61910520015e30b2b000005c1348694c2c961018016238491fe4856e0452065b8c43ec0ce2940007e016030028a50b256096a351728de098d592094d2184608a1115ac5124240e801c48a6b9c7f8b4, 0x143f02925a1641825c14a5b8a2a524274955bcb914a00014a6a0fc9700292d0b20c005bec89509d44a52426f6d5bcb914a0002c9616280c03f00b01801609a5342890e92cb914a2b008c518a6119261675b8560760fe, 0x2dd1ce27a5d0160000287e0524b4638f40b20c0058a5a605f0b744a8d69763a08e84e949098a7a4a878a94b956e238000050fc0a4968c70b2584184b596e02c0614515d11929213816a0a92c71972addc21c30f83c97897c, 0x81687403985110dfd6686726e1643f00081c40e2ba494e51802c8002c32d65b80c00a01c7faed6540d403800018015898460ce01c038002c32d65b80c00a1147f2cd5da2201480000a02c3f0590523d06388e15911e26285, 0x56a118c34164a6ae1bf81d2a4000b0b140612d65b80c4a484e92cb994d02da8b7f14a000564b596e02c060051e831c96c4c89e20d3525d33213cbf94808c5b4470002c2c50184b596e02c060055e82d41488381d1187a0ff, 0x59aadd1b84463a238003222c32d65b80c00a548228fe5da61452cdd2f863e19a3553c664528002c32d65b80508a0307f2ed30ac5018253570dfc0e97c0005865acb72a43b0c296600e548003226280c25acb701801452cdd, 0x1fe548b337f29221c4cbae310000b0c9e1d3274a9000816d45bf8a50005865acb71d8614b300700e0007a44c89e13d3504f0002b0b083096b2dc0580c00ac88470a55e82d41488381d1187fcdd43a94909807a4a2225c9a0, 0x61e6964b02b148001594f10560ac002bc962e6cd28000fc5858a4b596c0c25b80c00b13e090491fead4b3252426296211526fe5244389975c6540007e2c2c525acb60612dc0600508cad52921309e01c52c4282c19e27c12, 0x82c94d5c37f03a01c0000c4a484e0b0a536200223ab514f1762c99332a0005600732a1f8471616280c25acb70160300284956a949098a582d0220e42b8669ed3ca614c923e169b3148484b504d20a85a4caf18e64bcc6a96, 0xe000028071e82b25acb7018620279862fec4e2607e11c02e6ec164a70b5e231c4eace50e2172c6292521992d4aa8d11b1001310d11a20008f9d59a200130cd10a40002b0c407e2c2c50184b596e030038a432a618d8cdd, 0x96e014038450183f97688830a31cbe0ac0fcc525b030016124c317f31423909a149ba4ae7d92b0002962109910aeb8470001581f84703096b2dc0580c00a620038f409f130c317f36294909c166a30b53aa1c4f6e8a5216a, 0xfc23976b582cc0d43f00030a42ca488e11c0024f0e975c7d9750320fc0000580c00a3f87f90432a0c00000c00b2d65b83096cc50b08ac0fc01c638451fc5f1769851104ad5ace042737847442661278a91f600e000b0cb5, 0x7b80c84cb00314111893023464be199880000c129442a7c84e8000b8200300287e13c4ac4410b670b344284608aeb20b19542c11033c735cec76250903473324951c5024ac0000c00abb44704582c4ac002ed2cc19c47000, 0x93c620d8b10064f71c689c278b581800001704095cfe42694a2134c311401c1c9e7580c00600508c1142241632a0810b31d31e68d810327b8e344e13c6686c40012e261254d1800a0084d2938393ceb22100c00a22085d03]
private def sub_c_0_5 : List Nat := [0x83b049a8ba74a402e0800c00a4ac2304506a180ca8ff6b0278d8b9e42cc74dfada37e0005ca33120638c6c9237e000c431d5e238cd880025c68e929880000300296d5da3fc958004274012900b820032210302573f9c1b4c, 0x394110c431232a000df807060e9d09d004a4030028a5256118229951fe598e5188362110301992560000600573cc08221ca000614858a514a000038304274000601c7073f8df985216294df800a0001d09830038e0e7f05a, 0x3a85c52176273440ccbb69fc0eca1b1b63a6f40e800566b181d83b000c000eb7f03a00002ab508c03024b1389e61a6ecfb82c4fd0aa553326180000701894a80213060d44df92b9fce0e4f195620ae08592b000eb006005, 0x482a522a4554e06f40000b01915e2ea72a8b154ca8000160300298511042e81ad69fc11607446816875bf86726e1642c80001801424846626b8c4412b00002e0800701801495ab59fe1242331330a22085ae313c61929bc4, 0x37ac4d2944637f0220e42b4f67282046a8baa48df8002981002000056a9062ea4385aa15414703940000581d5e91185a92b56b138caa928d49054a4548aa9c0df8000160745a92b56abd00284581d1190e86726e6554946a, 0x5e82d495ab5a00164060056263fd76cfe426948dfce0a5b3796b3008850644e53e6be9550a9ca83b1cd838320ac151aa46aa4917474ccc486a1547a337ba504df8007f34d46fb593940000380b03abd05a92b56b4002c80c, 0x103a2644689d3750ec084a50702000000e02c0eaf416a4ad5ad000b26f4dfc4a8241027040e88c8740e800018015898ff5db3f8058b5256ad5292f49bc11e2135f6201598bbf95b223e2e9954821002000037a01c0581d, 0x73c5682c80074f37405cfa36a22e81c0e83309129a059ed04a0ea550800000380b00a0767d1b736a22e8184708138024c4fa5a1666ec1984895529c1d19d3d80e80008001423ce009313e9684501894a80180642c002d059, 0x2170e4ca80000ae9d5a8469ff374060fe11f0c8c02539ecbcc6d3002170e4478008390452d1800000147f04074ead4234dd0188542cc1c822ea0b7a5a2ecbb5e24fe428f324a18f11e00002a151fc03129cf65e63ec6d300, 0x272349e242a4286c90c263782802a1541142ae56b0b111e00002ab508d3fc062539ecf10caa177a6c40521996241ecca800080015d3ab508d3fe6e80b0190c99ca1730094e7b42d32aae1a0bd31b4baa7f0eb7f6ea4de800, 0xa822855cad61626fc000050160753f807388e9d5a84011ec8529bc442f07424995554ea5a550b89314d43a864969b63048252c6f40041283a954ca80000e02c0ea7f38810002ba756a11a7fcdd01823cde995822b1cc016f, 0x55450d9cc3f430800e5bb839023c000070160140ea7f388e9e6eab508023d90c1d4a6f110b9bd6730fe16a185433c9d4bd22824b9eb1bfa84800e5bb8390074004c3296720e4000a6672ce580047d034e580000a1180580c, 0x272349e09bf400b20200000160140e8c71e820c03ba756b3742000c42e6012988f2c6968e150b89266629a8750ca8525a6d9050b63033952c23c0000b00a074638f410601dd3ab530094d0bcdd080ea5e915c2606fcccd42, 0x146380b1e820c4784616403129500426410c5300038169c60a93ed0b442a664390e0291dd208000168527f014800253428d460b08f00002c0281d18e3d04180774e1026eab59fe23de242a4a6850d9218822b1dca263, 0x8b721e96a5599806502b170aa0640000b00ea013e80c823090de4dd158e9c0e8000160300280703a3d0638830806d93f41009f11e279bc256118b698521623c821867889090b8a48b5154df1993269c93803b906c7541807, 0x1601d4027d4a53760741918e5f10a85959c0652d3a9966aaa164934f8deca0c3f080861319cb03200163201080000058074fa94a6ec0e00b0650a8c72f83fa7fd3e08c1265a2800185fe85c498a692d37a6d8aedc650a95, 0x32000982aa1c4f3c200fb09e00260cc26c61000000b00ea013e80c00a0655aa52a0084dd3c118481ad8a1619bcd0a05ce088c075bf92120715e2ea734832043c529324d18330190006164e01d0000752981903200002846, 0x1f6954e90ce000531138590000147f2b508d3fc062f319c3687495a71cc081385500002c03a7d968a00028199f52dc45ba7a073755acff81d0661204908cd7c63a150b294d6720509eea52d17fa17126298554de9b58d371, 0x9ec8062ccc19d15e44a7350724d2aa818ac13c0000b0320285aa5256a4ac03a7d9680300284908cb8d4017f4b4d0a6ec0e2f90667fcfa6be85427b2018a040d853e99911d214692de3f94129285b2202ca7c51aa0de848d, 0x5703a8ad38e6040a02a80000a02c03a804fa0640534216a94a6eab581d0642492b2f85fe7d16f0ab3d96704f09e001292b501601d400190140142497f4b49f623a428d33fc5ab429bb038be12b9f4d7c060465c70650ad3e, 0x4f83382905a47ebcd5c52421f4b446a310a40026ea13018f42161576be0343e852870b68ea9591b41480014c280368002ba368338000051fc1166ea13a000310a8550b43382a800a853740e0317ca751c7375554338002f3, 0xa126234249bad09490c351515d3e42d53aa5e2fc984949864b05500002c03a804fa13e124dda010460e01901411c02b4216a030228fe0533802492b3005be23ae39f4270589caa815042ac70922a81420c585b1a5a1859, 0x816075bf90b2b2bb58105f1b4002818da19e410b80946041cc6d00066cd0d6c8262080017385f04eae19b9591b40025bb142c302c0eb7f19c00266059a7c16400430a4a1640000b00e9f40c80a50013e0e4110a51312c470, 0x53723c2900000a02c03a804fa0640534216a03027c1c8230926ed0042614a264461fe9602ad240b233c2780096833a380da03814c8790ba745656c8cf5ce13413b8419e001bf98521e2518390f00131a4290f00036a7d4fe, 0x6842d4062408ae9cd26052107446308451fc0a4b7d2d5acc004e05339406c2900009e014058075009f40c80a68494e122408ae93124a739bb40208c1c42811c24a589c11762fc7048320461a8a4f9258dda61745260bf29d, 0x1c05af41bc0640000b01801403a7d500064050b568411c27a538230926ed000a511a85045053381114570924acb7ae64e6926308558ff4b572b000b001c002ba35e1540000b00ea013e84f4a70926ed008220140c80a, 0x8bc13c0000500f3766f52809284e8000b01813e230834fa6d63d3513783393fba709e000028079bb37a94049a009480580c38b38e5a0de05f1a13fa418391f1d3c538ae3392604f0005bc0284609201c0580c05ec4cda829, 0x8c5ea5b80c2c2bb47f04f4b92565cc0b4272d97dd006eeff0938280a4000058079bb37a940294fe84d2900a2f4e9e5b2fb2c32de0e50000ad45b305200002c028079bb37a9404910613e8000c4fe5e9d38ce48115d37a49, 0x14a86c63a2e3f0b5dda8a2062000028079bb37a940464274012900b0185bc14a7f0145e9d3cb796cc50b0aed5f702c0e8fe09e2c99805233a26d885420620c4000079bb37a942520160a53f9800a49f63880a74f0700296f, 0x2b81480001906202c02a5282d044638fe5006dd3f83009e00003c7a06294a2100c0612d8b087e0600000380b0180166ecde4a540109d2809211818c1128ca00dba7f8d71ea2792b626d105a89e30a22085c896a301192cfe, 0x1641558010b1b6f356584f00001c059454fb098063142c2f4e4e8550000142301957042d8a4390a40000c83100e02c0284f9bead4a2c1ba889f4da9c58f509847c169ec14a5b314682f4dd704f0000150b8460320318039e, 0x4a7015883a97a6c50290000320c40380b01801427976a0137d5acff28b06ea20462729f4daa1738b1ea134169ecc42840a47786658903b09e000188070160300284f4263ed0a4df56b3fca2c1ba881193e9c584d05a7b052, 0x180160e3a70f87092dcb796c585789990fc3f02c80009e01c2ac504d512029213a000640580536e9fc180a71fe0c0000524a40c405a7d5010902a80009e0640380b0180155a945836118b78294fa6d50ba5a4ff09a0e4f6, 0x529fcbd41c300e9e124b76289f58847410aa843ead292a3165cad400a0002a8524a401e280306421643f0300001492904f06201c05c748a096e0e42b8669fd3da9ea1d0b43f00009e9a8038558f40c42925288484e80019, 0xb0a41800000b068148009dd3da6e80c9670ca1aaaa0320000380b5540300000586802c0000586201c0000b00e064278524a484c2ac7a0600a402a7f74ec865b0325f6014000310a494a2150009e0640380b0180142316f, 0x8a34a13387e82c23c004dd9bc1f8000552600a608b213001695ab7406201c219c41c4aa8c5c930a45042c8002600a40527f6426002d2b506201c218e255462e498522821540013b09e148001241b0d582780000b10018800, 0x57452ce30de00019533b086121a86d0009da5e06780011e0c403c3c82c389551959265042909b0874fc08cbe18e296098a77449789a9ac19c00002c0f824fb225c574de942308a70012b10c8a500137ea21c5136001ba450, 0x316348a8b7c036d0c5c0ce0009fd3f2778eb1d215aa10b2000180292601542ca7e4ee23e15a5a2b833a6e87e0b4a420941d0a85cd432aa5431567a41e4dca724f8cf1b51692030c0461a9cc2a96121986f0461af5182a800, 0x8229a2079c41585be95c128941ad7d8d22a2c1c11036a855055c8da6d0e18da8ec43cfb1cc0661e2bb86d00018e2c40dad7170a55be0da0000160905a9ed0920e4400651282b41b8f51d021aa150f1d4902f418ebec6009e, 0x83909295a682df052078ce1b410c01c2a8642c1f6276852a824a8fb18f12e2ba6f4a11846700000b03ce20ac839045b44fa36ae98ea3992b44bc7114109ecec4488a8cd500b854160f509f80361f60016214c1602c000005, 0x114e3aa015a283505803e6a840d88780000a1242341418e3f853af31b03a47d90b2783f0428dc162316a010fa822c4000fb7ca56872b3221e0025d3111f8000a639d1f600208c49a0a368000058251282d4f60ac0ca20411, 0x18e7b27d09d74c274000e521ee39a59417ccfa04e89d00029e09c2d6724ac0041c0fab525c9432b2ced800220d8e31700e521ef99f409d242002789d621e0005890f8e84814f47516200002c1481e2b0e23689f4e99988e5, 0x8330c4a541c5404ac63a5f85afb0589ec36b3e894b5021e224ca466242001d30ec394e61ac8f121e000bc9c48ea2c4000051b49a20a4f319d4ac698851b8314c112481e5bc58c328510661894a838a8090c741587119d92b, 0x8251284e9ea2433cc6298224903c589ec9f4e98760e5394cc9a4cb91164a5f610f7301988780000b03e0a38f7fa4a49480000b04c94b282573e862d2f1b84a4003282b422d9d12b000ae077d2b25200002c1424903e19428, 0x4d034c428dc18a2709240f2df04a2541413a7a89090f46a7054f2568e829e098ac388ae0cc95a116ce84e80000a3386d52b4d034c428dc81e43c590a78270b61b2782950ea1227521e000028da2de33869a68a562146e09c, 0x25221aa05411344ac94800214dcc9580000a3719d8b21127b09480046649c141210000146d26881e3386996fa56490428dc13a6766e94a43c028878b22407b05608b676274002b81b6c517998b1f443c000059e63386d52b, 0x2174a87e12900001608c1c6434ad3426a3224302d40f21e7106700000b3ce090ce1b54acb78d34d103c4ecff88052996a512af0710f42001443d2e1211c250494cb913a000028da29507196c124a303d0f00a21e970c58fa, 0x1422a1572b91f02bcb6b3a18a3e0004c56565b40029488b161ec53128c0026e8ce0f5125222458d6430a54ee8264a42306526e0fcda80e1df4a8984575291162c3d8a625000000581e9bd3645e260000a603f07e00002ab8, 0x1587107796d0000166ec494889164446b21903c561c41dedc8858db2b34e87c50c83c089c79ce712e60fd9a9752518000059ba91122c6b81e7105610c2946d4983ca1f4d51af14690684126a6d559180f71ef23350a4fd41, 0x2fe0015a0690d200241509544a963017c00001607c538b09b698c82906a8952c602f0000028f4a545b60d25983c6d57a00e1de5d8000052801dd33cdd19c1ea24a4448b1ac2303528d4a8b6c1a4b3078daaf401c3bca3000, 0x1530b60f2664f10f46100000b3746707a892910a54ee218916359404ce1dca317681e3f0561c430a22085b005a46e81138c39ce4dff5352f0a50be24d4da1a6301ed4905fc65c9fa80328610a8a83085f9130150002789d0, 0x3ec196968fa2dabcc7f146000014e20ac4f10f614aa65505014248c55451800284458ea4a00003891242306526e5b49810b8aef46228cb000014948fc5e64e4d011209ebac1d8ca0000167d1b51164de818fc11600002c25, 0xa54480b68a8000014540c282707621cdd19c52a770cb240118948ca1b03280000515030a09c1d8870966e8ce2953b83d0ac38822cfb0fa194194659464151606580000b094e20c282707624a948ae51a16a9e5431c8da930, 0x2f000002c31672a8216946000014020039ec3380000515904c054402da328658040073d8658002de1e821c2468a6d46580000a34d5c12419400024d2a4d04801f96d1df1e65b80e07e00002cdd19c1e85442518504c65049, 0x8371d0902551fc518be41c9dc5e0000058260fe0a52d0cb03e200cb1fc5e20897c19d3b865800570bcc6c17c0000160983f82903c32d2d1963f85600a8805bc650ce0f410e0e4240d696cda9241b0d7a7f14642a6664a18f, 0x6ac2204c8dc30c00002c1427020cdab5133e0000297613a9aa08a541530947a52a07e5b63a986000ae8a599f2f00000289d9e62a0bc2674d41dc61414823125229768d706d221760000167989d1511020983f828196968cb, 0x35800002cdd4a26749c4256421ea7744948d12c1f80a6a26d445cb496e6a4000052ec27679a674d41de08c4948c950bc425887074549868293749c2449dd224cfc75158711a8cfa6ec738753982e0e64c60f25d61801d8fc, 0x1585be0a52d0cb102194284bd23931a7694a6d0359642483609c8fe14ad51e09e437a0000284316034c6e124190c00d906c368002571b2364002782e236400002c144a85e0ca9f686410c580fc1b8220d7800833090caa54, 0x1204b8c6b3238c001eb84139e06dfc9d10b93a0e88009652c25d51b3a20006c1c67ae104e781b29a1728e1d0000531069cf0003f90ab5e3333f8c6bff38c000028ac8801acb21241b03f90ab5e7993f8c7c9437e00002c0f, 0x30c6a60a1aca5a19607c409e6028da9af8230719096f32296c561bd9d26fc581c6248608e819942a8d5eb9cf8ae9bd2826c4769d93c48f37a0004812e31acc8e800000a2c2078ac2de34c21cdf38b390e81d142a718cc8e9, 0x30c6a60a1aca5a194dec0f823070c88ac610088e225b9e647872bff896c852396f8808551a905733334a09c61a60c9ab04f1d21adf304306c744e30003cefa4e88003882b0923500d673debba31125c2329c6000014bb09d, 0x144e97630c6a60a1bd8966d12a24632b1261907a13a000029bd2ec274c31a98286b29686581f10279c118386452d8ac388c201111e1caffce34328510c52f2a020d239cca7699a506529b40d64e4279b4000014bb09d, 0x8ae6d124d3e74b33269cce9a5340de80000b10cda00000a4f4d480000b03cc300000a2b45680096b2dcbb0000520c02acf31c24b8a08596422742d03256a0c40384f086aa835c740aa000bb18613a9a01fc1189312d2309d, 0x154ac3d18b600108ec80089d11a0752e4d21dce890ca187580000582e7440040e88c1de9744e0cf3743d44d9dc52a5a314180584bb0ac01c2b4c30293528587fab84b00f9e593837a7c9e632a3407180001081d35081a51, 0x9f46d5c9cb496e7ac001d93ad13a0741c3b679835938084c009b8200bf4ac0437f4b055cf39a3386764000053ce79c004ba62a79c0041c3b61ac0513808443d8105f3cc000149868230712c1db0010383f4dd3ad138684e1, 0x4144dc101876ff15c8593c510729be1cb0010b55085f0f8ae245c8e2c0205831f1000acd590811020011aa828ae61c33ab85e65647d39e3de0025a47246aa79d4c93282dece59fa396000905280927b8003f73d702cf6800, 0x3dafe46fd2930f15e98bfa1fe72d18a5842c22239171604ea4398b51ba7fe7d0dd000b599a0203fe0003f0499c113a230ff1e87ba6e8290602b0e22764f0984dd9b385a72d509c301724c8605a47e7bcf89e729455cc590f, 0x81d3762707a2953b88593c1b672a231381f482979b7c26e910e945c47e7640040e9ba75a274463b33b98013704037481c5730e1e294b460cc3c4e6b8c9f53f9780dd00103a6ec4e3b21ea7730026e020101d688d2d1bf9cd, 0x270108879e600042c9e0db39503a6e9d689d11a7714a0f4c08f68b501420d698293529627d47220809dc70ea5d2d51e69373688fc4d45c5722fc4180081d3767730229442c6dc4e3b2e7826c720beba5880ea9f4e0cf6800, 0x6002d3c2a185a804002a04b10b4e8a7c4b70b0f30001d0538a70002163486e80081d3506e9e637a0529f4303daf595008383820c0000585c7b400010998052674d39a13480a00081c1f8eb44e2b220ced9e6015384c5d2b, 0x1074a9b0ff408000028d31a600041c0e2186d06ec4629d375968d93ad13900cee0f48107620526e0207f97970ce8e7d19e33c0026194b33c678004dd414679e519e000c1d880253d6814001d25e619d0200083876d909e6, 0x412000cf088107038861b41ba4e62314e9ba75a274b40853b8299db40202881afb69c278330f13ff3ea7f2f040a00041c0e2186d06ec4629d375968d93ad138cf2050a6c1c9bd2b408678000d340819d74a051d881400138, 0x414e962f8f642093438a0d000d28f31e6000798148300169e150c2d3cc00102c0e9a820c861b4a7c050cf1a089c5bcc28dd88c53a6eb2d3ac40c9c45769c73412b0726e020c3bf44131c8f12816ea02d0b20b00017d2c1e7, 0x9682267d50326e0828a9eb4348c5ac9cd47e261c61b409e260000e8a2c86800005432864004ae432864004f05be8640010a5ec8500000587a84c0002906002d3c29e85a8480010c36853a6eb2d504a791ac578baf3d4ba44, 0x1300020707e9bb13a7d0980147108dce10f44110f19d13000002904208000a6507208002274fa968224ff8c513903a6ec46a06618149db1dc9627714aa5d1c9902192f238c971712823fc820985d2c006c89800113a2340e, 0x4da2600040e9ba75a274469a820c860d965a6d29f01433c5bcd0205416804f347241a2620941d0ce1ed79aeb22420c001d681c432271e68e484a6ea019dc6d06ecd4a7c051968d985a9f2162130f6aa93c2143524184c3a9, 0xa573752890c0b455ca53008386012e4f3242564eb0004d299ce89868490645725433d078cf00000b054cf00081d11a274dd1063b9348773a29448605a47f1592445e1314ac3d104300c020e1579e65652e12110600226c5f, 0x56b380a507e848328001d61072d0b7d2b3d60c61241910a490c114a2f0338652d31b656844b025da09e7f38e19400134186a573749299d0f504d0080a0b443cf58009f03a09292500020d34a673a26783f4e0208758eb000, 0x4400007618503eba50d0008320c60980a40a3606ea0b41ae187601f5e6814000fe41a8340003181c5f022a0d0013ea7f2ea4160010285d6045687112f1f6bac74a05000c006d90b2b4bcd883021d33e813b8e40a000418ca, 0x1fc479c300a44200041a2426e174e930227e38975a27000c017490b44800041a2160042cad3106053e813b8e44200041cb426e1142ebf46042c097ad3624225108001b04e46ea0b2360290d3861fc11574888a06b2dee0b0, 0x4ec8a4000058748a000424316109138000b53da12221000328eb083968ad67007e08e0c6124199dc8151022130a07ce9a1a620c0074cfa2b4e391000096820ceb0ca9c011c3f03156b092772054409520ca211d282d138db, 0x4d061a959d610632869a213a34b58400a36889c9c96f969091908425f627901ad65902700d22f3ac00002a2f45e0025d3bb45e0011026830c32869d2b3ac20ce8d2d6100291387a9ba51514c194bc956162270013761da28, 0x48ca0a0f2340005309d13a000ad4a2d2a09271077a32001064eb0ca82220d10cee56a514e2229440746950491de89c002554bd0b11000000b088eb000106329102681a6619109d13ac1ea6e9458328a52aa5e85832800220, 0x147e0fc00020e0c99544e758654498228c8a52444687111d2390ee8162ea4647400224c11488528e22398a917126a9541117644d3c18e3be9613ca74841b92ac61880cfeac8474002950491de8e4003b48d01249d08c, 0x469170e223940a0020c9d68b6a5113c4b83c2b91d80000b009138001950451d25444e758188830ef4b432a055704910280044f064eb03119420d1d1d10ef4b432a55610c00050d82483bd028fc1fc8544413f596f3c5823a, 0x3fc905272c85594240d2104daf284b9ad12e00139c614de9040007e9c07111cc119bb3b8a516d18e3f822b001f84306c88836882d799ba2724e1ee23e0011a272ce64740006544982220ceb41947495122a051b48ed19244, 0x96820c654118928166e87e2953b9224e038a8e84b9863521251ccfa1125e50cd034062c1235368961dc4180005261a0f4134b280c0007e9c10466ecee295124e223947c42c9e52d1f8368e884521895122b7260715a2da03, 0x7c9613445d8a8901493a1a62a0834c5c0ce3dc7fa165e6ea46c95b5703dc004b02b656c000f7216ae1d194e1ee001e8cfa35a3dd8cb890e6538b89271ee0027c0f71ee000eb4dd08e61841ce038a9a0c0a394740f865000, 0x7520dc26a357b049e7d251270dd9ff1b43983400008330c0a4ed9d69bb3b86544689c3b86825807d1c87ba443028adbe535a525dc7ec6a06e328004dd3b6910a50297524bd554b32e33cdbe37b4142f41bbcf8d48fcc0800, 0x3e4e1a81b541fe508000051a03400014c7be340004dd838529220d04148add48e225eaa8b8bcc79f3e84490c686e0c5b8ea572baea08275900d9bdbe29e65085b800964508a10009bb0712237c7f34d4a75292ee5c47ec87, 0x3893747112f5540f0da3cf294490c583c00012e98a0a3893748623f0d721ca53cc9f422681b836863a846aeb0be3401e0db0780022740e9a820e5a10c24a364da34aa7c3749c8141a04dc101d12840dca100075d00e7d089, 0x2426040014ca0c604001c49ba5088614e368d29be13906e9117d94200071035b9e4885c5be142000328e244681c8291583c29c5c5cf03c001119158bd0974c60720a96820c651c416f376271420d6e792203c07800115a0a, 0x4b87bcab8ec6fe4ac0044681d138fb9e647e4306518121e4dc2f98724f15d4118100002a074dd89d119348773a28752090c47f16e2b2488bc60536d098bedf03d20a316604002690ee7442d10c4a21fa70981209070aba5c, 0x2560020744e3ee798864463030b493a780be1cc1810f4b0e518d18100111a0744e3ee7991f90c4b8a0887c5726e61cc080088d03a271383ee7991f90c1f53765a37c488a1a799811c44bcac94137ccec57ab9a8226895b56, 0x284605289b46940dceca44316bec9c83c000df07ed353b2000a11c49ba8506c86b24e910b8b7c3020009c0fa4285080003c96820e074461947105bcdd89c5089c1f73cc43095bf9a6a5dcb89814883f41ba1d0ee19d5c1d9, 0x4df14c9580089d11a0710c4a28fc5b92b2560022744681c20e5a37c3b2fe4bb89e06f21d0ebd80ee19e7d2b8a074e89580088c12dbd53181c1dc33af91b606d5c14e16e000651c481d376274461072d05b83c2561351a905, 0x1ee0c13c27685aa0a391e6386430f39f11ee000e312b1061de2740e9ba1ea26cee88c9607bc721ee00045c537b0a501b9d9302002074dd4891183bd2e89c1ea26cee1063281e03e8e496c95b4a3cc02c1b9034b07662b8bd, 0x3a28fe2e45b17a2dc0040e9bb3b85bc46a621ea26d2e8af174c383c47f1c8f312c00103a2321d9ba1ea268ee4d22b0e212c1067641b92b00113a074dd0f51367714a88c1de971c61063289583e8bb151202927434c536981, 0x9e70c061d3e8b933141c871860026e9338393ba3907e9c11181f0fa414bcc9ba1d06e9f0619878b915a31a444209347ed356f81c4b492c0003de2740e9ba1ea268ee4d24ac561d116e9447700081d3767707a88c2dc96269, 0x1fe3d01f4dd42c9623941c29430c962823820de2bc5d798a5d2220c74b17c7ea1049b4d5be0712ca30c001c153c664960009ba4ce0e14a9dd1c83f4e088c0fa1692c79868cc6ba9628300b08ad708ae0751376bc874d027c, 0x520c13c42d1584cc3f4e089d1181f4dd302a8405c933324302d23f06eed8a0b9e1f4829799370be61e2e1e78ae659443b56f94d4e3000986658cb0000522b09983e8e44b14f037926decc08000fc7b8998499c113a234b4, 0x4f10b43f1ee4ec2b0998499c113a230ff1e80fa6e9c646b1c95080b2181691f9f13ce5280698b4147bdec03738c0003f4e088c0a41827885a8d6392a10168fc2d4dd1f48297993708861e2e1e78ae659443b56f94d4f7800, 0x88d4ba26cee29430c958b716e002074dd0f51367714a88c87495d2e010719220c31060f81b9d92560022ec5c52471800176158038618c30003d2098c335230c0007e3dc4cc618290609e2169c638270e390c300030c14830, 0x972fd86805b0528581003e68d024e683c0000142d85b0003b85b9038af03928c4e9ba1e87b80888d4b861a1d89b3b8a50ca07901e3925806002d3b07d54279e479c20780022e1c647e9a4e88c300113a074dd0f43dc77008, 0x30e960e5bd41dc3dc000ee8943b80014c64c3b80044e81c1dc3390f186001289386942dc1b8b700062d7d90c2726d05b80081d376274469681e8a54ee89a3dc7752e0102dc81a512706f62b9b430e1e29483c6285d85600e, 0x316a1095a0a6f8260004b02e44ac0003c3b70722744681c9a53452e89a0285608316e7988605a47e30c7bc5c1ee0022744681c20c5b9f73cc4311f98b18682a250373b2a4e9a0f71ee0022744681d2d0fb9e62188fc61c5b, 0x8ae06d24a6f29c251d286b1fc2604c00029939c4c00081d11a2703c3b63dc4c1d10ef4b9009038ae92537c5e0780007b83c3b70722744681c4302d25147e878050c38ad16d2445e13034cf5a5a2ae97279c2d2429e25c830, 0x4d076e0e1d14b602d5006d43c054561c41062dc368008390441e4240fd381341d14b602e160774b4274ed80a4029f04c46950914d37c570da2b0418b70da000ed80a8480f03f4e08221dcf58d30854b69596f8392d029a40, 0xf25a41183876e124dd0fd3813416fa569684ecf30da4302d2511a6878ab9eb01499c63a5c482482169210d69e0708302842623480d16e0340014c9942dc002840eb14d8d26d6e2260004c60ea1d4004110790903f4e0, 0x2166155c20d2f8e186c1129f53f9b00c300061805419062a7d504f385a9e1141c716e1847e10b30a4fd5c20d2f8e186c1129f53f9b00c30000145b8b70012e85b8b70013c18b0b7000c50bb20d01c260004dd0fc1ea7006d, 0x44e0dca7b7b2e40001827885a6051a94e0013e844b86a0607c7e12b0000c4c327845071d530b794a1847e2b82f84fc6c115226d888a800216568690fc7521751a9271ee000c300a8320c4618304f10b5509c392679c2e8fc, 0x13c1709150001351a9271ee000028dc1b80001e00d0da678e8cf64a8260c300a8320c4618f741a454618002400f00686d33c7467b25413030c419860150665a11585a4aca717222a000419860140c69f41901a0f11b92c, 0xda67a0c8311305f106ab81d844c920d870c3f045cfe27ed804580030c0281e00d0da67a0c8313a33d92a098186528c212410aad47dd2b2b43707bba94b44867992b18a30c000055409708aab80505659912b0012b88a915, 0x1861ea288ac38820cec837116000a2a291860001e00d0db064c30c31168867722028a8a44580007830c32d2d01a1b60ca5506222cbc2541f802c4413f1b82c1e7a1546c4ae7988b0005323b92b0000f061865a5a6180500d, 0x30c0341e4b44a8914958da47716c3f2935287151d0ac38825c1b94e18e5b5b913c12e00209c5730e5380000d4a93d8459860781de96865826ae08620d2da4e89580030c0341e06d83267845c13896950d62463a288234d31, 0x9ba1f8a54ee4887147e23a1102b0e216d1b86e87f099112278be3ae16022c0008b8926180683c3a28803bd2d0ca9546194a9dc9107e08827e3709596d25423209a46256000a612a254000da0fe42a5f1e78b025600045c49, 0x8d2196968ac38820c1b9d9a6212d158d07525c4680000794b43b88b01a91a258973ad065100c3489175340494685b4618001160341e07e0db380f70492da328bb00e12e0000683c96861845c4912e6d0e892b0ef4b432c19, 0xde0025e1171a0000028040080003b88b01a0f25a17818712436a683ad064d62204aa8a005a614b1290684510144a90a9bb256300b53cb34450659cf318600041ba906f2cdbdcf32560000688b8929a15acee0781b60c9d6, 0x3661c3c078000530cd0770001bc4580d07811ceb0ca9c137436b1409252a248974064e12352c8961dc2380029860c3b80036822c0683c0ef4b4328c382625ceb419008655102559dc8a2160985705f13c0831b034037af7, 0x48c91205234278711b907700022c068ac28a14038a698928d12205000022c06c4b8a2919344490e2000561452ec584603140df0484580d078028070c708a125da4690ee3f69a878525158c39698c6561268500e214000457]
private def sub_c_0_6 : List Nat := [0xa020c1b8710141e1348c76e43bc9e05000022c3bab501a1e12345d4881e00006f82420c1b88b8d3124ecd3145715cc3a81016960958780009a11c8770000343bc4b0e2918e24693b34c43880010622c0683c4d231e24a32, 0x8934a824a442da8e8020001160341e0500093743f06d9c1126950494885b51a0040000341e0049dc1c43c06f1300100006f824029090c385a9e13e2130de0015023525630c000057fa1e00041383c2b8388000df0484583c, 0xde534ac3a35454c63f0c3000b00ab06f00022c068044a811c3880a0793da0c8781301dd5ac49488ed122c5ca5a5b50685000022c0683c9ba1f836ce038b126950494885b51d04700022c0683c08e0120ccdd0fc1b6701c5, 0x1161dd069201871a55aab822edf29884b036340004b22a045c0003c01a010238314a81c4054190f13d84c0831161dd069201871a62e9c65254c432c886f8ae0a68d0000ad52a4f64889162ec549111714a26d0d21949f2b8, 0x1a04dc9529295a3b8c38c30000340225408e1c40503c9ed0643c20d1301406802070d3e89b83110622c3b9201871a55acb429c4aa949ec6f8d180b066254000a61e32540006803c01a010238314a81c4054190f13d84c083, 0x34022549ec22c1e0470630643880a0f02604187756a528280c31b642cad0d21eeea52c0304f058216b06382824f3ae90503a5c7390042084000501160340225408e1c40503c9ed0643c0980ee20c18cb441a48061c69, 0x7989f4cc8c001cc05db04908a142941535904cd062443d23f42800058c81c2800036a5297a3cc4fa6641fba99c054d06244042df01e047000b00ba03c0013e26118904200002c2501a000068044a8084eb0ca406c504b804, 0x8e3e9060c06023f4109ea08e000d1ba924ec5060161570f2c3383b2ccffcd018d92420c001b54fa1f8f713307c4b24905025c681d4b2a1807c9e5850000088dacdd2953b83f1ee2660f9e60471f4141798500006d4a52f4, 0x2d422e24a5879620cd11433321400018636a0387a16156a9f406a4448b17681445116000360504eac18280001d05ac2800030c3fc14a161e81fa704dd4067b8999db2953b81f4104fa6d41115301a910864494b014041bcc, 0x1b0260000e225eaa9b589700008901a7d01abd086047570e18100470005f15c03121822c000ec1fee184180000876d01a7d01b3d8da98607ead4a51a90450417a029180584070ad1fe3d10b0470a10a11412c3770b553ca4, 0x89f406cf630c0fd5a94a0a0960da9a908e260188225e8ae0103866fe85874ba99673cc971995550a19c86c238bdc4c0000086d53eaf40622619cc9285a8ddd48e325cd806c0e9570dfc1009800025dd484d46a4147ba14, 0x130011019864fa0fced80d9ec6d55a94a352140238294b00897a0200cee1a2521608a545d4b7c1a0830e345908e00014cb39e64ba5c8ca1a0000eb031052619e60c342c328003ca738f30c28d820d481b00c30000a5019db, 0x600e641aa8f8b837d040cc0a0000669440a0000c3004406bd0280474d23d07784700080cc30044fa0fd5a80d3b611e24a4448b1763529408e000022034fa034edcf630cbd0da83f56a528d48220a020c4586708f41423800, 0x1693761ac3261c1400009804c034da4ee4886a644cfa730534b8302732630790e57183a42003b198b4e9d8b4700ae6a08b40002144cb561980006630c1be260002b57693b9221a98a92267d24d1a3331588cd0a032467aac, 0x4fa61a24a698961c023d2a56b3b86d90b2787298a219686304280003b6618020474a8034b727d0e014225a468929a08dab59f416c2380000876c23a5401a1c13e96e3694f8bc02930c9a47a2598923bd231000a095e79c75, 0x5722d2a08a0752abd1b8e5732140001860531252c1db08f4a95acee62856c859b41a401006870604528d4cfa1b69f4804c83a43a5c70279249a46a8208a24f0e51e11694ed0cb4317c2d0003eb7c87a05a00000876d2a00d, 0x5256d8a2458d450251bfe0cc2f8001db30c11e952b59dc5286d90b2787298a0044a80353e8703533e828246618e601305000076cc3047a54ad4a54ee008950068703533e93e8292b6c509e4494d29622885011222a36c64, 0x838c844eaa00b40c95a83109e10cc586b5e91d45f000008618149db08e36c8593c6294a8ad9ca56a52a77050406bd0da9a917d125be258752859f0b206862d85b00000876cc3047a54ad4a54ee0a080cda9a90449f406af4, 0x25400259cf32825653fa7e0b306e3ad140868dd5005a8566e4da41218284c9cc134c94fc770111fa00002c0f4fe9fa0dc748eaa854f42b8e30cd3bce39bc946149c515312e972858b03b80000584a2a53f475182000020b6, 0x64eb86009e66f3f8112da1944a8c29a02573ce66163a390cc7c8735e0648788df326d18a00000634f8eb0292dc9f46518f7333f8951a02573ce6644ba38a4a444875064dc00394a7905895800052618b22161fee79af0d8, 0x8664a8004ee0860c4149378f2034a003275c300650909e60411b0913f4e79c52b91b13faa092a59065c0d3b06ae510848910012f084909000b2484909000014a21440012e9e014400130c488910013b821831a7c75a3c80d, 0x34b20149867787cd033ba83c614a0382280000069a93ac0a4c30f40928587fab5086f317a1008960456e2477d8194781400011aa252940ce3c07800000a5a0650009dc10ceb0d01224a8650c02dceb806832122000c718d, 0x85619df630e4f49e647236966adca20d82543cdb014e0007593e96e0526188d85b4b10ce15b0e4f4984efa288026a0a20003ac244800485e93b82183105261a5a8c07ec5b8068322a4500c412a70885a9fb8203a500000ca, 0x5261a883551d2e110b04da7f0cd2c1560000c69f9395563629f02930cd808a1061c6d78a83af2573cc19c4b53ec34a78330014fc9cbaf5567c8a80009784508a0003ac400242f40620a4c32694d016d2c30889704e28c33, 0x4365a000005896fb0ada5148f0c60b4335401963a93336c9f9844798d52d8b0a946f151873c8843656c000059e709621c1d4fd1d550c2b8669dc9c429a7e8dc9c9b95567c8ad800264114990004d2c22258677d856800031, 0x1833cd2b4752666d93f1ec835088801661d84517e05d0f6dac1eb170ac4f492085304740b40000cc0f41e80000a56cb442583a9f94f4752b6000adc4b7d894523c160ca9563a13336c9f9844798d52d8b0a946f151873c88, 0x556a7c4e4335ac1747000000a3ba7995b182946204164cf4f2253ec2d106618c338649663a93336c9f8f64792005987611407abf03e8286d62409716927a158219921c14fdfb03d000490429826645a4000054cf12a9e440, 0x346c342ec288669d0ef1a853e1f64742c8033ce3aa7920c241e0b234007e8622c894a0b4bf0aa34a0b4002c41542a80002d6a60b4001403ac244242f49dc63cd1b0d83c4a88004305261a3c80d0645584f15a8230589903d, 0xa7e4e6882ab1380496b09e8f31ee9d8120013b821831a7e4e5559d6122402880d882d044a00485e94f81483331e4a8701a383cc35cc85d05b0a219c7b4e86a14f87d91c9e5e09e402604a68a1f0240004f100090bd0c792a, 0x9b004c0044b0ca716539589bd1f8b28e4850a2d842fa0d80b41982d000428198330002117f8330012fc8b02d00131840013000758c30439dc2457a048200500a74160243f87a0455b8048001403ac244800485e93b821831, 0xb8000028bc0660012a0134269d01680000a2752a42588704a0ea7f87c9fa9f41b8ea1e854a9e8971c5232899c715635a4f4dc936508138a6a1614a8c51b26c098008aa1269554690f2050f8139a334a6982d9a916a6b4d9, 0x1c5e406cf682c7582e1ec894220c2d3c0ad4822ba728ab51644c0402cbc1d18df0b80000713a2f20367b4168f2758188654cf15d39455a8b2242e08830b422025203e0201d185c000530fe080000591eb8430820cc0d85c, 0x827e0dc0910000495a98605295e1526045106d3404919c758188028220c899a795561713a4a53c8f04d40d01864dc95084000014010020000367b02930c6f12b89d07a5e40705c48f1a9bc3d87ae2002e00029840840000, 0x526187a04942cc215a8450873ba0b3cc23616d2c433856c393d2613be8a2009a80b6000eb0310526186d90ba543495a843154859d63842003a5af0aa00042c690db70af29991001d2d785500025468c9fb99230f5e7f51c, 0x3520c4149861862f15a9bc4af0ca0dc2a61c981134354513d819274822aae52a793c8f045e0003533b82d9d64fa5b81882930c4005e23720cc35b004d1b10ce9fa58178000d4cee0b60c4c31504d25105e0003ac9f4b71a9, 0x9e60c5868270bae642db089fc3145353c31413d769140b6000d49d6052618b727d15416c5e04356a6f12bc328370a98726086a8a27b2748230593cc2b540e65869de09a17600b083514f1eb9184600cc2d8000b67593e96e, 0x4f30ad5027d0040ca0b4329e60c44885b1c65042798a1103208c3d71540cc209cf178c30208009645d45e00098b3119e8aa000048671d656a61814a578549811402d1082c20da688229e615aa00924cc2e27d0040ca0b432, 0x56a95e1541b082898eb1008649a0672604500b6089330921713eb0e1082c13a0020653cc1885b1c6505b02f177813c7482709b4ee00b313bc16c0001219c7595a98605295e152604500b4420b009306d344112661713a4a5, 0x44c5c208003ac0a4c301256a33824a684af06e152604500b6089330b8104b70120000a4eb01256a338c32578549811402d8369a208a79856a80249330b89d13ec3261c1051305b25468dccb0d3bc13600841000048c3029, 0x1c613ceb05b200dacd88970fb0cc2d80030d2ce799412b2e71c1a169fcf74dc9b105016c000559673cc970e32822f87e80d0b40c41904f3ac618acc1b8ed45021c335e86d4902580241260b49e10b142240657065242a196, 0x108000ac9187af472741cf2e05502d80000b0502a80000a004008000833ba7b4dd56a33a0e8135552cc0384100015471cb39e65649714117c3f4c300d0b40c82093336c04a4f05b086ad4670490b8104004b39e64b818941, 0x94a320550911cc2100080096530c9b0910012ce6ec329d2aaa799410044b8718010a506e6fab52b27113f06b45201208c1c0ee2c13a27d0e05be95aa00aaced841c518f3902d9ab1142115c91ca82281c005b0013066136d, 0x1080120e27d5411d42d8005001c9840840014fdce268a565e4c3055162a820e4330e49598405b0004e4278020012ce7994125c564718410333755a80119c00a1941b8541495505b30c76ceb2680929813cd3f4502c13a18a, 0x8a30ae19a7a4f2aaa470c30001040ccb300210c71cf325c50418802122a00ac85b1541acc32161e821022c164b10acdcc334f40c95542c17800008c510aa31c550000082da0e27d0d6a823a89100016c2484630c154358c7, 0x11a004004a821a3980053f7049a4100841c0002940114d14fc68000122a0035c755410ad3d2774262f0000010872ce7994125c564718410320c40105b122a005e53f73830cc30550d62c628aa04ad0cc588005012cd34a58, 0x42340005a0640c4039241b038897aaa6ad24ca088d0001040c8e39673ccac92e282004218b10fc1680e1b4004245400721786190199d1a06d8700491fe8587a4e075ef3297099a3911a2c949200151b035c1cd4edb2acf, 0x4ee9f820a80032244060078780c9554932b22c45e39c0222942a891000b25128bc000f05d117e28e6cc58800032004148304ef0ac208725001680e00b554a843ecf41c2bf27f1017062440008d36802d551435433d0d18e1, 0x20a4180910090460e27d0e0234700430d662c808e3a511443f25c00f1d47107c5f80040041c82260295c751aa9707180056a6020dc2a4ec380000010600a40ca7e4ef0ac4689108410d5ac1b13696a0b09100000414830, 0x1fa000029151cc001618e125c5055500b0320a65c8014a810448b0383c1c0112357fee3c139843ce388000300529f4daa7811b0b4488002588d4468005872e40080a090c0c20800032008da002000148860310320000c841, 0x5863849714155402c0ccb90025661587c3cf278810871cc3f46298a1fa00161cb9002c0dc7823204001618e125c50659aaa01606414cb9002010714118381f0f3c9e1fa21d0f041122104002c3972004ac8e618ab4998020, 0x972004974dd29479c2f07a2b21c9480a94885cc20c554dc9383549f61233c3a0005681d0208009660a561cb9002504970e155402c0c8414fe3f52a0e260704e0f1020e208d2b4462e2a08e6b98032002598290601053ba7f, 0x1c2504014b90029fd3b8748561f0f3c9e33a4083a0009660640387e0529fa9427f9bab0c970e128200a5c8012b25283d1e70bcc0039074520910b98418aa9352786a942c24678740012cc14a7f83d04c0c8070fc9fa942c3, 0x90a406d07733e2a07e8000e80125981900e1fa6e8295872e60e1801c54a270153418710b9a866f8388000049660c014ac3972004970e1823070701800f879d9698b0d6028808488a2bf12e0e20012cc0c8070600a56192e, 0x2a846cd510a000b0caccb906e0da092c84d55069711e55d160ec10d000b0c970e128200a5c801826c0d3526906e8762c10a000b0e5c80125d2cc0c8079ba388a51e70e80103f0e1282008acd289c61e82f1c5892c0122070, 0x214452249150bc1dd800fc044615c639339c064004e02a6454004dd0f44348a0000fc1b4a990d000b0e5c80125d2cc0c8079ba388a51e70f81383a029388dec020e1282008aca44892df0368bd418e71e64fa36a4292a10d, 0x8838069712f60131ad1ae3f400004032b0c970e128200a5c8012b21184eb000e03880051c91122549074000b0c7e8192e65c28e488912a480c8005872e40092e96606403cdd1c4528f38740081f8148e1282008ac9c4, 0x8ab151380fd000a496192e1c2504011592f067443c9e29242a2e4ad08c450000670cb058850007434c5492c30e85c0970e128200a5c8012b20105b1c46f8e8d4a0e28a84562e26d0fd14c7a0fd60019c229228266d6518fd, 0x746e70e791c000b0c970e128200a5c959002c000f8456065e5c34fa9fcbc42eb398330b53ea896d6458000043ac9f88a0005864b8709410052e4009595254c5d08fd4fc6d899986352c008a203501129ec46a0ce5e54a049, 0x706528da8e923c868978005865665c845168458000ef70c0805a0001fb1667007e8a8ad5618742e04b8709410052e40095960011432c5c52a459f62470187448e1c41686d9381a98aa5286180c000b0c970e1282008accb9, 0x328529ec06b39e4dc002c325c384a0802972004ac9b535a478c2aef1c8560994d12207546621a5a4608628c86964d8003a593ea889900019a3907200022cb0c970e128200a5c8012b2a5624b7c6f114d34ab848e73d90b4c, 0xe03f4000fd5861d0b812e1c2504014b90025655ac548b33803f031a7c87c8a00c2660881f0700d22d947a6d22c4be2e2675704707f13626e4e874b8339edf1ec4450180016192e1c2504014b9002564662e95a42209d000, 0x606181f613a000b0e5c801352064970e1282008acba3238f11bc3032951aa4f5301f64dc000fba7899d850fb000b0c970e128200a5c80125ec0cce91c10e450802d36b94ec9b0004faa000212f0002d8b69160004cc0209d, 0x41c4dc000195864b8709410052e4009596060f409936000b0c668cf19e001618742e0064970e128200a5c8012b20307eb0008d4ac8b27e36c6a49b00d26e5e49d50c3ac030002c325c384a080297256400b00200bd1b5af1, 0x9fcf5241a234200cc0b0002988449e800a5611961cb90026a63c9362f20580b0005872e4970e1282008acb9c2e0e8c0093d062650428165a67b04f035762058002c325c384a0802972004ac95733a8289b8fb8a44f4004ac, 0x25c384a08022b211a958164e120d390de54ac0e2593633a5e09585b2144f51c0160014ac231334fcb0e5c80136c6a41480c0e85c06781925c384a08022b31555881625ec0e25b0c33a5e095a0804c0c42dc16214e60ca13d, 0x1c2504014b90025648b0b4a5619e7d4fe04517578a6972817ce8b688384bd2a303066000060cf5864b8709410052e4009594fc6d8999863520595ac548ba529382691e94fd58a1002c00099a7e5872e4009b63520a406019, 0xa5704624a4602c0000cac325c384a0802972004ac80c02cc00998fd0082da2a45d22a1c1368690fc0cc8b26a4d2e5172b6835a030000c71e815419800018058020331c41162e9151e81f82a8160000585b1c40080316192e, 0x270900e8d3f0ca91a2d13d000064061208ea2322441b5864b8709410052e4008554ce958e8807540a1619c5b0f495122a896071263a07226c000904751191d235a890b60000cac325c384a0802972004ac80413a1c180303, 0x529dd3441b5861d0b812e1c25040115926d4fe159cf51039c0c00048c9362a9360004d806120890b0c970e128200a5c8012b24f69590460055cce82371e4100007e018230902c325c384a0802972004aca900e4c0181d0c, 0xa56c0e0d8742e115473a7139f20a9f93605c00161cb90024b870941004030904481180580c85b0e4c0c0c1596014ac3a17019f4c14aa9203f1547391e3b8de1c439705c1fc0c00003203224120118058824754b20c130018, 0x92118c33004fe1ca364758e91ad4480c000032240195864b8709410052e4009592402300b05b0e4c0181d2b0300ba22a46a7e73c9c0b0214629ea08802c0000c00c890b0c970e128200a5c9590024804601603216c39300, 0x52a33c0cac325c384a0802972004ac8164fe6dcc302901a3d07fa1648e22c22c46a611497a51e040665cbb7f554a24bfb3985a060000164fc80c06a4702c0023a475512058000195864b8709410052e4009590191200b0e2, 0x5c9f808c511740b8002c325c384a0802972564008726001195a84525ec0cc30290226d8d494a33a30e0b02e000b0c970e128200a5c8012b20603912f600c0c2304548ead6980673a20453f1b60526a4a519d18606000292, 0x1c2504014b900256499b001ad155382728c62e80001805d1280cac325c384a0802972004ac85b4fc4ccc320301ac007a049a181147807f0011d23a8114bb146098131dc16c002c325c384a0802972004ac87225ec0023045, 0x16c0280237c7f20f2518c3000b0c970e128200a5c8012b2c016986010ac483f8008231252202e0000300cac39720040c02e0fe9fcdb9868d43d024a936f0ad45d4768e2bd25182132c088d481800003149a7f30c6dd6192e, 0x1ac6650b0073ce1346b000030010daaf41c4ad4062c325d2e55500742cf31060c3a68a56518d6000060021b55e83895a80c032b0c970e128200a5cc748f47ba282aa0fc0c403a1637c1fc1135079883061d3452b28c3f800, 0x85b14d3aa784de8a03f06da5116136a1d8c69a89f8001a62d8021e65410b53aa784501f88606d2a649c908bd0bf1607e53139ad389f80053e8d9d493d00017d2c1e734670c82000270d4478000030010daaf45872e40092e, 0x144f44eba946f0b53aa784501f83695322e3de45c8c1047205b88200131841082000ad0410820000113e8b601434d5a93f4b0ea50b23785a9d53c2280fc1b4a9a0c3ecf288610b7384fc000d30089f45b00a27eea51ba2c, 0x42cf444410b5a44fc000044fa2d80513d13aad4981784a9048fb26a39e8322e9300000113e8b60144f44ebc42953b89f8823cc9615042d4ea9e11407e0da4329415326049c5e85f8a63f136b948c64c0004ee2940113e8b6, 0x52a6ec4119c01c9212c1ee4c0000044fa2d80544927a2755acee260529be3f99464fc411e64b0a80a89270be3f085b9457020800130008fe651d29a389f45b00a27a2755a94a9dc950da4126947d8a68677524e0581af, 0x6fe5105a52004502d058311d24640027d08b1493645751324cd01e7332110a20001a64fdfcca3a5237d3ebd1280080338458b3148bba6c8b09a47f966232d9c6699072e464000cd846334002b81f89a4a00001be42e9c93f, 0x56a4b00387e0da54d0639e7387ec96c575709b033c5243a4b00012c1ee4b00013f008fe651d29a382d81827885a9f40511936884a091f615253403867084ae08c80027e011fcca3a522d81827885a02a7b151232615ca2b8, 0x1040c13c0044fa02a24c2d26023403cdd0fc1b67707aa5054d3b144366df1061f62184b1cf10b2bc8b5e53069161b1813100884b0000b60140113e8304f10b4468079ba1e83f06d2a73b89813f2324b08b9440009f4980d3, 0x2f92495c11225c4e4278f9000ad4410044fa2d8054494a904a0e9f64d430d061cf8ba30c000044fa2d8054491044b0bc254369049a541d3ed4f9d493816001d2a87b33e9a15acee3ce398484cca388ad408f9946208000b6, 0x56a4b01886d21a4300420c570e71e621608879c040001a6ad4ac8e125c1495c0206fe3a575b609fd481c9844398eb28e20c38c4b00014355419d3525b2bb2495c0e125c4309d83109e13c001b43cd04a0e8c20ceaa8a195d, 0x25c504040674d4ae0860520620200003c1c24b9b5cfe3325062506d0105c294d1c01000134b941f87b02284425a154a12eb218e0c7506d00034d5514309f1281e4f40109a5ca0fc3d81142a90d43a2f62c03c0004b8ac8d3, 0x9ed3755ac1d13aaaa59807010000410044fa2d805449010528bc4dd56b105e2268a564925995c0aaae003878010000410044fa2d8054491a630c7c8086f8fe48cca39674a679d1c2e00200003c0113ce49cb3010000ac8e1, 0x86d4060e256a0b85b2c325c384a0802972004ac8f40fe028a51960d6c864f20c94691d5c37f040028000f4030010daaf40183895a82e5864b8709410052e4009591ac3c15c06720912a0e295010028000044fa208044ee, 0x2b2bd0da80a078c00110528949a95c0f035e62d064a37fc198050000086d57a00c5864b8709410052e54aa92011470c5970418df029000014060022f40183895a82e5872e4228670aa8762551c8b0a54b83786f80f000018, 0x25c384a0802972004acc4a0ce9a98041304447876185078830c5b83294951749b41d20f0000045864b8709410052e4ac801600088063fe0cc3c57707904adf28e170078000060181c4ad417004032b0c970e128200a5c801, 0x5c2d961cb9014dd0e203c52aa4a8e1706f82f45c06808a19e2c3ec1e904c050001c4ad45b1c45872e4970e12820080651c2e0df10618b2941301700419e004acb005aec24440b20d01a4a04808c693c340000180b8022c3, 0x9fcd71789fe08817e0e14a48c935d637c4214d45d80a0000300c0e256a0b96192e1c2504014b92b20040200a0e0c001006725ec0c5b29552491e8e1d12e00447a1c423cdf27d4fe418bc4c5844294f301e000018060712b5, 0x9921c0d970030000daca37fc1981e000014b0c970e128200a5cc4a25e1c2258331e9430e88180000316192e1c2504014b90025640c00416c3895a82e0144bc383006061143382007915935c528bf4c5200aa0667108f4fa, 0x18b0c970e128200a5c8012b315d37a6c0d0df149b4f50f14c1036b41327a7f38c0d0000bbd298fc1a00000436a03161cb94880200d8000183895a82e0080296192e1c2504014b90025640c0674d4c02258220e01201e0bd, 0x9722d8712b505c06036c4b18e0cc7a26a0fc7469425147e7110f51c8b0910b80bd6f8060000180183895a82e0080296192e1c2504014b925ebd00db21316830340c70663d11fd1c8b05c149b7c0da0020e00436abd0978b6, 0x30c0a52c04956a8589780d36eb0e5c80125c7597a1995550cca525435213c99c5009e0000c00a0180656192e1c2504014b9002566258c70663d03f1864fd4a0233000e43042da5143a40a2c15752634e2d06d000028062c3, 0x90f4a40c0000180640c06d25e9fcdb986092ad405244a8aa4c99c6a3dd1da3a07e50f0cc050000da0600527f30c3d22ba7225e0340645509e1f9111ee0f08fe2351e0140000c06d4fe618248f425f1a85d07800006036a7f, 0x7384bc9000c032450da84f22c2755a81b418f5c9586d0a41a00d80030a2029032c1e237dc386d0000289011436a0c4979795864b8709410052e4009594fe4ce3cb00352608429495a6c284f03576213c0000c5865dcb851c, 0x3ac1480000c0980280d979030b0ca092e1c25665c9c407c45023b0c2006d85c35c274b669d84f0000600500c032b0c970e128200a5c8012b2e71d1a0c0993755ac1b0363f581b0c23806c002c39724b870941004028ac979, 0xd02622584815c13c0001b0a40300c84f836830051798eb1ec1884c030b0c970e128200a5cd311707ee8e0379f4225a833675e7304cb310d00000501b2f31ec0c019586504970e1972d704f2d906e1204bc7106e00080900, 0xd01b41bb0c20240298c6706e0000604c01406cbc8185872e63d86d6182e01bad91120dc0001b032120024710e4aaa3a06d0000280d9795872e4009593880f823a0336c674d48680000302600a0365e40cac397213e3a852, 0x972004970e12820080501b2f21b5818198ea404800520531c68613833a8dd553cf0f000161cb90024b8709410040280d9790dac0c0cc1b06e060061590fc4e0ced281a639e9fa4409e0000501b2f2060062c39722f42604f, 0x2820080501b2f21b5819596011ec0cc1b100d704f2d31601fdc102003200161cb90024b8709410040280d9790dac0cacb008f60660dcfa112e31988201601fc4000006e0600500c5864b87094100456473d3f4881fc002c3, 0x2820040100c0140600d97906e064e203e0d061823a03062148db35c353514428e75a656a9d80100013c188191d26083681900013c188780da0280d9798f6b0c970e128200a5c801198ba9698890da0003c2c3972004970e1, 0xd610d5a8e03000c27989d5404bd8682871c5a67f0c503acc00d800002c098005f0410ae19c1c6609e40605d3661546426103006400005364060004c60c60300000126608a0e38e71875005000586004008009725647092e, 0x1b40cca50cb56a06c00182248214a4914032528bc2b519d4ad343005701542407018e9a8f60190000048a085304490050190369f851986052ad52c0438570cd5bca64f29851b04d91e8a186a75032000008853044905b41c, 0x2491813000bb3d2198c50505a42780000305a9f83308a8598439e5e80dc0000122806c1b8ce9dc10c35d3f30c0a501a165e8e780d800002c0d8130025ebd01b94a823058228fb06e0015abc40bc0dc001142661c08b411, 0x6e0000090b1b6ad6951864fd0460e0e03014ac1809d864bb55012f9fcc35c70270360000091410a608920190365e208c163149f8999860520dc2784356b3ec24a570b93cc978c52d218c13aa061a064004c5988cf031800, 0x9e00000b020861a186af4614e790b068000006532a00d00000081b21636c8a0374fc61814a588570cd3ca613668a0af04f25409c79b025e210e7f1007061700000171ce40ef04f0000045b41c0d610d810280bee3976cfe, 0x21636e96b282ccfb019c5714f12d3784f4a04ca952582aaad41800722010d3085c1e6bd61e06c09e0025e11d0b80015d19c09e0000090b1b64500d85c8230593f52d30c0a43404f04e175c72ed9fc06c0042886657c1404f, 0x441c1c7d050101b4001140ab4a95a94a03705899848838878a32580d01a00000443c244340000020648a1822485e00d933090088380b6823070c5b8e6420a027855a549615a830086984b03048781b0278000501c024178, 0x590e309e04f06cc098684354038018019000f795783309e0008a182248064278680361b4240190000048a0030364cc3841c43c62ca304311a4843680000a00c018000d14b48a14a56a33a951864fc1b58192f01141434000, 0x580b0002c50580b00020362811c149862ed2d4b1a5882c6281e89c1fcca8368002ec3025ab2a7623fc34000292271980ec5da5981a84f0000048a0853044900ccfa36c6d5c733116ce3c451c42f0ae5c1c11839504ea028, 0x1fe03807000660629690200da0026e8430b41ac06a0325e13c0000110a608921140332d58a1612ec2b0b714930c0a42393309eca8340ec1febd1983824065e036c2b0c69e4629b39e65a864257666ad4160435aa064004c6, 0x60417c0500029203a6e87803c9f80241106e0280f000002524070474064cc97c1001a16969b006042d44f3b16b03d27f37f71c0780f000292038760ff6fee09348428229f899a035a7040bc89e7621e0004b5158ca8c3203, 0x14c509e10b09e1f93f1b626661814a03432c0a9541016b3804f4d46e0ec40a4fe42ce381418c0c6ed85300e00013c3689c014028000010153e8bb1b671ce3208c1c3a8028000012920380f1864fc1ac0241183810805300, 0x45011c000018384e00c85f24e0dce1819000004f39275400dc0010f4d2e507e0190000069f1243042140ccdd33a5282780e0090460e21e03cbd09092f36a17ce1aa15a86645c80e0000040241c43cbd09090f4b807800001, 0x16013e798780501f42f87f4b00c003a764c21364743c714a993a4fa91e2340c8001b83f04407f000005812d40441c0628903ce9602a8dc21408022ba60f00000093d0f8708f384f0010705b00443c518979b511b0b53aa78, 0x3304499a7e36c6a42182930d0ad5ba7946c8591bd3f91e42c9e2a7550eb5098320f0000008194fc6d8999860526a52c043856add3ca6146c8de47a7b55084e4705a0250cd8a30e0320000080416d070561c40d610c0c847, 0x550a98b101c01f291c81dd01e000070198229f8db13335210c3c09762842c6d9639e6209d601b0a43a5af01b00058e799a90526180953f1048584b8000020a55001c0b4e10068281e44bc400820000057e30d2c220000001]
private def sub_c_0_7 : List Nat := [0x36c6a42800030c142951b602406c0000101c06608a7e36c4ccc302935210c3c16354025c8593c62806d0b3ca75a03cbc83291ec369627944c1f5d142c2c403c000016284f085bca75a5e41930da580a03ed2d7330b20b4fe, 0x1c03d5a8032663f4c000f00137401ab50a09f83c41c00600000cdd22937d5a8ac4fc711148e08221dcc00302df4ac2a89d8550c9501c525e9d274b0e9c8c341404d7333ea7f1de5db0046d8fe7ae461184e80f00002801b, 0x30c6a40952a05a00000cdd228ad45b0ac3888a43b8500f04f44ec2a25e9d8168ce6060b4004dd0aa01c3c2543a28803c0009ba01c670916061e0000019ba2d8e22b51581dc2a9140e03f49e80732a9527b0f709eea428000, 0x5a6b553b0e91406cda40c814c0029686560025c000551054b432b00104000e88824a8021818820013b83d0778921544152d0cac00488003a34152a12f6062080031060042c3c0004fc6d8999a90a00026eab505a9f8db133, 0x203c0702d9dc1405b0ac1041e1811c400825c0f8450bb0a0535201dee71752691d2dfd2a0b082452497bd789673c4b80001c03c16cee0a02d8560780c21140f8973880106d90b278ca0afbca7624bd3a3034a82c1099d2, 0xa02d8560823882443c302008298338204d22b859520738ba874b7f2922c05300015c7b05912f164001ce3d72308322c8b20000047a044012ea42f8ae0002d8560049dd124171168a91647a45d26d4c222d3160728c53000, 0x20b67705016c2b0411c41221e181004794ec45d0600ce0ba2a45949a841561fd5915055c8af5a628581a541650761630c4e81ce140730007b097b0316455225c598b89a4630ba000918e7b7c1640000089701e03816cee, 0x79a4bc043913d8ca12209e0c019c8ac6e83a8e47c0910000040204408cea48a85f05c2080000101c03c16cee0a02d8560786047104888212e2988593c27e1cc7a04415cea4338288920b9c54548ba82c9b2881d28cc39800, 0x3a4b4c30067115075b92b914020800001330c09800db27e89074b8371c2c9863980481e00000101e03816cee0a02d8563023881e03987e1042445a39c4163e8398000033b9810780fc208020db2164f1e53b12703e981a0b, 0x16c710560046041ce7d1b50f0208223a97140a03980000203c0702d9dc1400207336a2d8564fa330c08e20b427e20874b8371c2c9863980482080000101c03c16cee0a02d8e20739f42b05a13c21636c021b5330951813cd, 0x9dc1405b1c4158ea5cf18e06e9509c34a0660ba2e922104000228469dc1405b1c44a81e2091380ce0cc171228ba1e000046008952091f60ce6d62482e48c4562587e0661e000001088ea5c50280880000080e01e0b677050, 0x6e2280000124ee29c70f746e2e4968e99e879d6a2b8340f34488000020b67705016c7105600408c1142207824e209c50f746e4b403c130fc6d4041154882080002d9dc20845082000004938f746f3d0f398c1140000082d, 0x11400000cee1141344e84f09cea4268000020104bb8a09a2441992d0fd0788a9b501091026800002010140277522441992d0fd0788a9b50109104b8000093ba09ab836a02085a441f84550b07e00e24400001122229d498e, 0x669a83f02e22a138004ee12225e2591e1b642c9fae91643a5c18a0000010da80812e001222468ba244000014a90740238e114244da80848891a2e88a00000625b995128dcfd8077fd4b8e651c122000008c71e84b4cfb99, 0x14d3ce7a13d31a79c530000033b87298c14079c4e93d14c00000d3e18e0cc7a0a9271350cf8fc706051cc9a01d23c97587d0000040700f05b3b8280040e61c05b0ac3880884104d4a90760907d0f6ea67a04e1fa228728a0, 0x9c000761855d21340000101c03c16cee0a0010398700442d8e20ac1041352a41d09c1f45338a71c3a4040ae1fa22848a9e12ee64040000033b89ea173ce280d00ec5d22b8000010093ce79217732244da80801000000cee, 0x3ec1dc410b08b2f4598b7a39cd659b0a20f60026194b57543441000002e65cc1e10fa0012a4120081ec5a52f0cf125230918961dccf87b0000052a41d9dc13874b8371c2c05307f0f61de7a0a01ca1ec0004d70c36c85ae9, 0x9dc229c30b430a3f0450009dc42c7e52f0ab3500a08289219c103a61140003f0044894148a8a81040000400e01e0b6770500081cc3802216c7105653e4a90483da671529aa2482e22c9183a0db2164f09fccc0fa6d4cfbe1, 0xa0b17622a959474c62c865650ae0040000f60200700f05b3b8280040e61c0110b63882b03ba698920b88b0da0e84562a10b27f4b46107e0d29362ca458c02820f38f4b23b403a821440001e26ca6212dbd2fd55239050000, 0xeead67700f1e81385a00f000120998b61581dd5acee010374110830e036209af312e2d12250508a1d22a45d0cf164a686949aa56300a001e0000753e01e0b6770500082d8561c40e6088380080f62283b8a28266d44ba44, 0x1593755aa290aa2751013d00e1cc0013316c2b0380220900206e8d801d4f8078699baad4670d322c368168cb01e0027708a05b04c4ba440e93304105508a3f9798690000cc864121840b40013316c2b0110480103746c00e, 0x8244cc5b0ac044120040dd1b003a9f0739dc1ec781b51153500a07809a47854a6a8920b9230740fa5343e80016c2b0040dd01c1e05a07800099d0d11e11400000a54824154caa670ca8680391e27a6d4d787b000006090b6, 0xa02d8e20ac01e0206c20b1ba9503c41d0fa1ec7e0f036ac39844f415268186b990763c801002000e183b8f423c2444b87d0000206e8d801c4cc240220e02d85600f0fa1dd5acee0f0138268f423c2444b80f0001c007a54, 0x434135aa0b40400d4230060123d00300001d3b8280081b04e4010ec30a135aa02006a3680100001d3b8280b63882b0078081b082c6e939a7ce180106905a20e09af336a25c22244a0ac483a035998d50d0002000004074ee, 0x4000012b59ba03c040dd1b00382820b1a62d88b0ac3880cc248460aac207f12f5e61ec1300001e0206e8d827203a770504162d8561c40044bc0338623c3d01987e2187453544905c1d08a94d08ce4d8382600400076185, 0x88cde4a6a946f0114518e704c0007a2695560d6963f430a06c001866103d134aab138b584f0ca0347e56400f000038010042281426ecee004000040dd01c03c014dd56a098674f60362b13f1c40ee154e88734ce19497b08, 0x241680696e25e80c2101c0fc6180dd2ea381cd3406704046c8ace04093f82a0885fd2ad7801b0006182204908a4562d5450e600155835a58fd0c28440009f80692f30c4ccdb0020103749c80e968fd80781ba5d12e8e467, 0xa7c9f8db13330c0a4090030381682100d25e80c1316e036c20078f44d296555b0d8de7c83987429ac1c2984a4cf4f29b00f0000203a14d2dc0086e93945d14a2d1284d61d6411b94e012958ba31a2128001170a8c1c39800, 0x1ba06cda8261b04e40703000e9d87027808723d7dc943841f01b105590d805085ca06bb0df86c0ab0f130842000a804680704c0000081b23c751c539946e8d40381b0000052e033732e18ea01b000004010081ba3609c80e, 0x4078b63882b00141c822010040dd272038110706421680d9b504c1092c29f9e63f55a8435f72501b10659150450a0255d40d179e53e41285f09006c001ccb371421280000201f0705b1c40081c19085a8222b011008, 0x8e4bc564110080206e99f094d14298fe094000010b638811c0212f33e2b20e0081ba360071bf6bc01e7f29f5412501e09d45915229a6d0a60003a08830a5be024548bb28d36b788a6128000434d29a9ca1d168a16819842, 0x16c2b00141c822010040dd01d4f8018730e85366604a9f46d48da8f4b8e642500001e2d8560081ba038010030e61d0a6b07086712088426104bd9085a0ac11c252688a917464a6d0b05612813e902df1bc04a0000085b1c4, 0x84c355025c386a848d80b9f4169e600746a00c0000201f0441b04a04019e9580e00610c5b1c4159070020081ba4bcdab218941082d1510ac11c133ec14f175a32580cc3c4182f04ec9e27f48f928a1916b7c0840000080f, 0x1c00c280b63880206ec118382b06c00401e4e40301b25ec848604770c67c228fc0ff40c580c45f6ae45089f5900d8003860364787a10c4d47440d80004482c07800002008040dd01c03c5b4118382b0e20360061282185f, 0x2e39c613f7127840c8000040c4da10c9bb0440c80e0004bc189b44a33744b88201000000cf33da4f40180001c0209c8d81ba008018500082da08c1c1587102780f00c06c979b5642430130364b00c13b27891e00800002, 0x60c030060000626d12890c9fc77c0eb926fe5780d8000020c4da2512181699112103200002c1f01c0000092f0040c4da2512181683f4dd0082d8560030110460e06b01d2780f52b0ce0802f91543ac090651c03208804000, 0x360000092f0626d12890c0b41f9c1b8e1f4630140e5856e313d8dba550b67025946e025799990c0024000010040c66e9b40b4140a51574fc0a4c313336c944862694b10ad3ca7b3670b51bab71f406dc70e571836caf2f3, 0xb4c093f0294a33742814a25e55c0cc2b4f70b51b9864b29e4d99b60180267f1df036e48761851ca579769667080281a8601f540457b6e573504048000040c4da05a0a055d3f02930c944862794f677cd9c2d724964af37f, 0x522d8248f41fe8590c8509c0218ab94a88cae40ca1da822695b8fa5e6db81a8080004bc010313689448605a9ba0213f05030c0a40715729406615a794f66ce16a5985e0258a16a6fee48ea808000004041330040c4da10c, 0xa501ea2482e48b1ade48702dcc0c01800002008189b49ba1688625101080e09c1e1589f8e250c0060110f0220e0528414494d27dd353947523f09682074c008000010040c4da2512181683f4dd25e020e203e2f2bd05a986, 0x92a17800909a094ee011121da02e6e89a8339b55e825cfb314180584580090fe2204e068010000a64eb0120000125484d3b8bc0040f5124172461191b02484636abd03f9f6160020000020080c4da4dd0fc16886251, 0x904e0f4279dc528048a901434dba00c00000a2482e48b1ac050000e05b981809000008022540104bc3816e0133755ac1b1361552b807016c380400000402097a540121ea2482e48d1b0048000051222882e4d29a8e8809, 0x1f4f89797a5e8fd84b8697680fc070000053766fc271367b82a80c0000080612f0153755a89b07e15405000004030979209dc528074491b4029da0c208c4a40500000452a7700c25e34dda45012e9a833b1457003800002, 0xcc009d0100000100300887897af408e1fa9418013a01800001004010018080144e46c0dd2480327700f01d04e0f47b7ec0640338605a4b4383a93487de3602e0060002410041e0640000200602005124008360064ee, 0x1c71d67f1014b8a8150c4b23602d4413f4a2df0189cf1a462c030000040280188f0100200000200c00e0e411008480979b55e8c84780330111222825b8e8a7ce128600e6650a90545adae7f161078df123d298af1493600a, 0x1387fc07000002e8d860d20a81058100a00074523c5b6f05ddea3890cc0200043300ea7c030000ab05934804000008008040070460e00a0101c0b70068a29723ab0d0f800c00002008020b707001401801c1c8222d8c016f, 0xe54a03f451257121435340f30cd8ba560bac34070004d49a4e88089f53f80e80a48f16dbc3d17f4198040009fd3e84c04c014f45fc80a000020070080000040722d418131cf30c22e038000028f6029fcd3527ef45d9089, 0x8c4028000030054a03f0061540c4478728a24ae242b501002a0b00e01000000a5661ae641380e00000801c51a501f95ac4825623c390311540220b2679f4028074554e315a312475370ae19a7a61d0b00500000400c0088f, 0x4ce5d8b0b140621c895c4856a0793481d3a2549f9a0c7a2fb80f00000400e9407e2dc75a071760621ca242b50150ad3d2774265480dc55a681e5e8b1741807df981e00000d3ba7a4e29ba4c81b00000801c4850d15538a9b, 0xe514495808628300bb16e763038eb09c4ce078f02aea82b200d0220150ad3d1df4ee84e52952188790c5026272020000057d4098002ae2ec5853481d3a254862022044000028220440025734704400001802a501f8b740e, 0x7f2c1c0700000600800d280fc018478728a24ae2447b82c99d2b00a85606c0730d9f417420aed62e36dfcb07014000018014f4958391762dc7593b81b4512962aa5f2d54d03cb170ba1858781b00000801d280fc2a81888f, 0x1540c4478728a24ae242b58f60202900a4d49a42a9d14ac038bb15203a06c0f1247ec020000022ecc523db82160831983d4138ca9d91130722018b85d03c0018a1967dcfd90638203600000a5601cc367d05d082bb58b8db, 0x400c3f1c59c71c51d2674b8a7d432a10520c22a80b5369b94e80e8c314d38a485188740bc9b4be06c002624c126c0700086601d5000a00000a944510fc0100425686601d5000800000a3ac1e010020000030054a03f006, 0xa9e0c74ce0200547583c0189c536014000010034ce0283f1c59c68ea3881b8560752ca8330c74629c5b4dca614d23f02f26d31a8e8aa028000020fc71671a3a4ca97d5445502ea392449a02e000018290609dc0e800, 0x3a291e2b45b4e2a522a82200000d4f830052a1a2aa9b4dd18629aa551926c0f00000400c00c1e02e0c69f4750111ee1581d46c95d5b986272490dcbf675a7d0f92c89995068e07455d2b48b9e0732e60f101b0004e29b017, 0xa381d140a0c32cf500f00000400c00a6718f4f00525683c05c18c751360223d81b53e1f12d03003b0f12f81ea549829f9b327249155bf63c8c35e0823212099ccaec1e606c002b29581441300000407a363ec04407800003, 0x295e4f0100da370af85e0c2c100800000426c628109983228e074030a0ccb06105ac68080005641d8168000040292b41e0362c04d8434ce31e9e0170634fa3a80853e1f0e125a03a398f3c3c24897c0f52a31431666493, 0xa1883cb081e00000c54a134f406c000020060040409b4ce31e9e00a4ad1d60f0170634f80d84316007a1581d4ae6193ba284be040920fc0bc185878b726a028000030030ac0ea5730c9dc318101f817830b0416e4d408000, 0x78e3c5b95705a00276caa2680f00000227137421c7b26a0b85bca52ae5a9c78360003a01702e000b00be82e00000c0080283c0752ca034eec198226505a179480b750665820b1a05a0015d14b3920b40010c1f44e26e843, 0x861f80447b05b0ad2e29f0f8709508303ce02e499252ae0781187271ea418a1612eca19b5c558b44494da6e53a1a90eb2a01d2844e035262b941680000400c9c41e4073742187e8f69dc0d90c03c08c3906e05a0da5116a, 0x5408dd5b82d00000c0100a0080209c41e05a0d8182595410ac0d81e0e51d12ec4a43a05a2c4528d82f4bba9349116a30a634caa684b49b02c0000193883c80d3b8598561c9502a103c02c1b00000400c0500427107901cdd, 0x4ee6192ba598ea0f800003004058050040600b50983c4f50ad4faa08ea0f00000100400c0500402c0b4da07e010034608a98250754fa364af079352b733aa409ca8337314cfaa6e75b154235340f2c681e0000029448641e, 0x3846741481d01679c0e03f0461c98fa90178a182a4554dc1a94e49f0844e46e9171ecc242304402a00000ba22fc104d9b992bc395c60420012c0b6041000008008088f6c34403142c25d9fb112a7ebb42303f00000c0101d, 0xa18c50b0976a7ebc4231125da1080000300400528c1e0b44323a072013432389612ec8d605b8404e3c97883f0000201e03e856058050049a86d00ad3e02805400015540a8405815000008019b40fd3740447583c0554f87c, 0x10a21a1bab9a822680b4fa9fcee4eeaf1a183c820b9006e001c78d4180058000030020280200802c0f01f42b02a9448605a83c7de929c35420fc3e0372ae1081187271ec50b0976a7edac968f27080540010c4a307a92808, 0x112405b003600062a9f89942e2c45e03c07800000c0973c5d81e000540a84058370000280225183ca80e1aa106124c1b87c06c0fc1b000004004050044a3079502a1926074181c302ae50858882186290185a9bb1ec1b957, 0x400c1f01d0fc06d09c7583caa13d25701aa4141c534dca6230455492a3a4d81b0000080180102ae50858880140126a0088f60d8da53e0286801bc7583ca7c3e19d2700a41801d3ce0701e0d87ecc341187273340dbb0f2, 0x904e3d9381600c60b18a136360923f608647811a0b02a000189b44a202800003010028024dd02a22085b9406d0ac0e83e0369448605a05a6280f0af0461b95cd41134058ab8b70780100003c32e6cc1e00098669c1e000, 0x10e264088461fc6180d8230e447a5f0ee652add4f9c2060f385e016000c216e161036000010030105be0b03102a614858048f64e46c1247ec47a7d4fe04635575045024aacf003455cb22a0816000008018082de61485888, 0x4740d29fbf41b0fd832aea0e60d8000030473f8230fe5b80d00000200805a9751c826944da53e998680ce8082de614858888f6478601767ecc6cc509905a000010030020540403c2de6148588800904e3d83182c058c553f, 0x8024138970583f52e2703422d4585280580000200904e25808216614b781502c1fa9702d06c40e2945a4927694a3978b04a06801500000c0102d9f405811cfe81601209a513686743f4dd02a020b79852171ece2ce3, 0x401004896a514ac8799831431ad45101f23a8360000080180102c26c0a80482712c044fa9fc08c1a53f2702c0e784306262a9f09c05aa5222a9590eec9ea4cca6a42862aed620c5cb4ad41560901200045439e9a82d, 0x100581253f0221187f01b0e43b90bab706d1554aa868d60580000330c9b8352e519a378ac036000008008030480584d81500904e258088f64e0581cf0860c4c553e1380d81681108cb447e32a93c4784238e1dc74c03024, 0xc010080080541244b52b1154a0168260f81ec6b0f2a198d42b4ae0741f8000060084216e180584bb14515acb41f00000400e25a9588aa520981108cc683cc6b1081c8b71615b840c7f02400000c0080202a01209c4b, 0x95a0c538d1c2485362b0e748e73e9603f0000080181602a01209c4b0111ed4a44552b21c1203f08405df64567a80c60b27139e2e09c92429afd80faaba584784e06f9f44699f2b17942cc120002140d49c2515566d09c842, 0x249156763080460d88f01109a0f49c04382c26c0b00000400c0241302c0fc1f03d0491540a8088f64e46c1247ecaad840364ae0a41801d4c06ccf23c1178425e53573600f4000030491540b01500904e2580808c1080bbec, 0x2c9a0c352b00904c0553e02b12c9c0b039e1544d8431f8371968240e4fb0771918560413ba2802000000c4b826c904e3b2a6a02a9f3080365d855b1704b472661e118a5a412000006008024130140563d8160480fc9c8d8, 0x30c0120980aa7c05625c7b0461c9f60ee3230ac0ea774c88d909ab74a24edfb05500ceb4dc91e3a67c9cc94f06c0000180200204004016a569a00241301512e4f1247043b00d8727d83b8c8c2b56e0751b02400000801808, 0x904c0544b8f6c200dbf61fc40c2a96e4a23b9a521756e070000020060200b52b4d00120980a02b1ec080241a60d98401b2c25d9fb0ec704070749520ab4b1b096e8329551042c8789e80800000400c008240200200b268, 0x4d00120980a896070ce9240aa3f80d8727d92f8c8ab703800001001006040040164d06180241301512e3d81c0461c9f60ee32285e15ab74ee991fb21323c944eb85500c8a12a9d314b0040e00000400c0081001005a95a68, 0x8964e0e78551360d2968437d87447e07248ec916e2312023c5c48100000080180100904c050150111ec0b268a560400e1381601544d8341fc10c0d8fc1b81ca4f1241383b995006718e38e980600000c010010200200b52b, 0x12b0838340012fc8882400000c0852a30d04c050d26284f06dc4b0694b5f61d10e40c96e3542023a5c181c00000802413014054030d20114a98a47b33b2782a834706d402908913cdc00b00000400e9518627ec506dc13, 0x7643901a0360cce2c0e00033ac902ad2d3a291dea45b6f0058000020114ac0352a27e4f06d8048260280ac4b0200586981c0ab4b849d1c8a4de1248575f43901203406cd51c59e80cc3c5ac8100012fc7a8360012fc1a034, 0x11c0180000800912e09806a540400ad2d82d4ba2d458528010003ec0440540000201001a9501500904e2581002c34c0e04327026c2a8100014ae9513f27836e0980a89634dd6832a594b42ad2ea3914a2c1e849215dbc2fa, 0xfc428188ff36e360922e90240400000200200c0227f30c7b83f1d65e80c4979200931426f82942c6dc85b141a54b5cf41608696215c334f69913088d94a5780338a04ec098786e010000010032409fcc30ff36e4be7f023, 0x21537d0b01056e10c580125a41b84e3000d0040000020060113f82930c96215a7b25e7b83f1d65e86de1988d85a984900498a0992528082140c66f8ff0862c00c0c85a4b2c6c01200000c010080084bc9027f30c126281ee, 0x3dc1f8eb2f425e48024c502151207a00d0526de0b2588570cd3d88d85a040441850252ae290154d891e2b81200130a8b8150005328c812000008008030089fc149864b10ad3d92f3dc1f8eb2f436f0cc46c2d01048024c50, 0x25e4813f986093142241ee0fc3d00682953ec892c4744aace4a342891e9780ac554e405a2ba8c48f1a80a800532a724c81600000c0112f4fe0a54fc7430c7b83f1d65e848024c4836ea1e9a01502a000010030100113f986, 0x30c0a4069ee1e81247f87e891140851d65e8020090158570cc0b27b4aa2340842d8e8a0e3524799e010000020060480227f30c7b83f1d65e84bc900498a1120dbc3302c9540b00098d3e261cc297543c0b00000400c09004, 0x9ba26c2a81500000801804010ad6944516e93b8a507e4d41c87e00d062744080204a81c404d201b083c090000093d92a31460637486031020000010110663f03f046a50034000024d29a228808000008018042404bd3f9b7, 0x2c0c43881c0125b92c8d88b61544520b040000020030021c80614a83c0c4038713828d40496e3ce36013a0b032e280e00000800c010720209500614a9ec4300f0096071a0b097693b02c87382336058000040040200907a, 0x4dc0ca30c744ba0d0000049ec9520980c2940362aa4d49d14e308fc4ce1541110ca8ca0c1828c367268af266048c1819000566190120000051b241530044000020020069527b24501904e0f14a4880363646b52911439010, 0x840000200c83d3b8a52591f8154e88650840000141b13695c2a83f000010012548270792c8309ec030a500d8aa9352707ea50a429500ea8d2051fc5a8fc99c1b03d000531ea83600000c0200283d04c5481504115527203, 0x4e43d23182e000010010037680909027f09261812000006008020010406d20e80b8589e8214dd9dc5292246c48ca5209c1e46e9647e1d10ca0913345850523017306344360842f704800001004040ed01fa448d891a09842, 0x4a90b02152a4af3ce0dc759dc8dd2c9a99f45d84491e4323945833779e248148000060080200125e80cbc0720526195ad288a33b83f25935275a7d1764e8e6586c2804e1080000400400c1498683b1d12a25701880d26920, 0x9dc0a53fc754dc9c64f87202296628c4b8274a942a5401493e40c2ca7d4c149291a3926d0fa609a20b9880650c54b05b8b00840600c0009d52a84a8420013e8bb11e61007c170000060080200130c0a41712f0e51ed01978, 0x9a334a6983813699e9682e0cb3b9880420001566a038000010010038aa9c4390294dc9fe0dc759dc5280c4538c23f1428350cb1b02ac5a17a5dc3f52808d519153146180941c398590782a0aae0300000180200906d2694a, 0x1893538c5a04551a40d3008410c000030089503923f18c1c4b704200000c010048aa9c4390294dc9fc0c0424aead6245288a29354187e8c520533c0e8b54c0b70c60300000100493f14e30a830e91b142c1e2f002a9f21f, 0x92ea2822000006010014550529b93fa7103002d2a4f601904ca50368c23f1338550861f823528030000020030041c8084554a803126c1e8260c13881108699d2b4568c401c0723f06d1fe3f54606c000020030e40422aa54, 0xd21017af4332ffc14832000634c64f4052000018020080062a8294fe9b80c41d8e89527b24e01904e0f14a49a034192590600753103d00e9591a82208917d4bc9b4785f8d100d00095a2d2590614a807260a8ca5e4d481, 0x53cffcf380d05009000004006030a54ee83d04d0190b628055818230e4e3c548208aa9b81a25907a01c1887146aa787484801a3ac090000480340680001a04806800004010190080241ea6e89b0aa048000030044bd3f9b7, 0x4b20540614a9dc80e2aa6e0500601b01c4ba3ea96032000010018024060562aa6e83d04d2c80c2953b85483d00e7054f1e701b1d03e0280000100181501852a7741e82680c118721520d0102598aa9b81e87100e120e0a35, 0x2400480614a9dd1ec0a824606584bb20f6200c81a0090e23a87d3821d807d9544606b2b4e8c6c084082a345b03e000020022400327702460658507c1e8269641902048802c54c6c4ba02656c68064000020020064820f413, 0x80180424104c0fd3c728614440120193b9018550fc081220748d8a42022940e405a29b033689b8b396178d18158b8226e0800000400400c9041303f4f02a87e7280490180c8aa93537453a8ca401127104000002002, 0x8b50781025903a0c0094ee0129c421c4d0441101ba60a8d2324d48151402400003004010101208270792c8304c40740fb9430a2200900c9dc80d220748d90114aa888d61c80481c02cc0d1a1b42c2106463c660ce481582b, 0x32e18090000040100180c2953b89041e82680c0901f30ae529e148040964f382b8ab16926a6e0122a527022a8d2051fd30a521c4038e7a408d54f02744608c243ff0120000200300448101c1303ee5015c554dc03126d3c, 0x202e18419853a4048000040060089041383c9641826203a9a40480c9dc80e2aa4d0241c80e2710fc4306cd2806e02d07a6053c1724d48c5ee204090000040100480c2953b89041e8271ec5482821842cc28310e2361fb00f, 0x1b086907d20020000010040240240614a9dc4820f4134071ecda1d106e3746c3f64ba83d0580d202615c301600001001003012030a54ee24107a09a038f6964093b44894aa3644552b1ac3901c02c364da00b41e82dfb25d, 0x2f04823d8dd1b0fd80807e0aa99c3288a61008c09000004010018094a9098c3120a501e948244a8d15629a6e0200000100324104e0f009024040390241534f086055012000010040240240614a9dc4800b10c0200c42a871, 0x28b522a8904dc79e29a8302000001004012952134ee3a25e0900554ce65432c518970a03f8fc0f49189b25e02c2c22aa137a093c0ca3c9360580014c032064002c947a064004f834c0580000200800c04a5484d3b8e880a, 0xf53b808072012950e89860144822d455a5c4993746c8a751885b141a40618106002c00002002012481222468d804800002008004018094a8744c300aa7c5e0904269dc0480b07e2714a0083850f404e9687f5200e02f244, 0x160e09750e9020000020030040252a1d130d3743f5280f404a2aa6e8a605a969c5a8d38d1d0160000100180230d3743f5280f404a2aa6e8a73b8049380145e09045a02d4b89307f8d8e16a3016000010018020033743f528, 0x1001003136480080080251552680949f2863da670cb1440b07210806cb28ec2b0e5c15016000010080094a8654098074ae058000030040100480a4a85e0901d10201c80b05513699e9686505d3b80d83e6101fc76161, 0x95048c0e8009547000e0000080089000e8960240800802515527a4d9dc950bc0375120361603c52326d3006216e034000020061ca3d81b1083b0b295872e0a80c800008008049200200200945549e934070304b295e3a80e, 0x10010032400400409b02515526816a554b6284624e2058000040060084d9200200200945549a02527ca19dc02a9f2542f005a090724e315a3100e8960654951c9980363aa570bc79c400a43700708911f03ad9c0b000, 0x62807d9888903e0000231427852a77310090f29d88b013ccc40f80000800ca54ee9f408d8801d00000802003002042952b5240021da45549b3b80480a03842c693142f11ec39271030b4d8146211218188018000e145801c, 0x6284fc6952a56b121da4519dd16a2a81883b049f78a91829b80e06061a08c350487320a4f3a36506e79063890cc095e88d703a0600014b35c07400002008042952b59dc0240501c2163486d9782411ed7481d1d207c0e000, 0x2f0584bb16e84c04a2d01c8d807473a0c4467d82401c0005d8b08c07f237e9ab5b03a0000200202c480080080129520716e84c04a2d1762c2062983a1a62cb0738df0380000100400200c0b40e24004004009014950bc10b, 0x3005a0712002002004a5460408c3904884ce71c30830246162d01d8974c0e7bfe1ce0944a01d00001001001012952130122400400400aa7c03854c48733519060e51cf33294c8703a0000200203005a0712002002004a54, 0x4a916a2a81f1ce0b69489c0400d5802d20902c1ce01f00000e094564e2080000020380600b40e02048025d318d807d11b0c9fc4029008330a2500f80000800c0101c03005a070094a81c8244267388300f80000800401802]
private def sub_c_0_8 : List Nat := [0xa62c30038000080080181c012950903b40240fe1300b00e1c987007000ad41f8200000080201c0129509000b00ec380f8000080080181c0300252a01d03eed00941b84c1783930003a000020020380600b40e24004004009, 0x3ce0340000400400c04a5400f3ba130200e407c0380000800c0e01802d03808009014950bc01d272360078070e412209386106138c28356a801c0000901407c1000722e5343a0070000080b12002002003c5a0380607384b, 0x8fc036091950261966d25701f36c184dc4c097a4d007000530bdaa501e000020030044800800800f374094550fd4a00752e8b471671d2a47551a33a6e01202a9f51c99893d26ca19dc5e138819902194068178ea6812b85e, 0x30d3743d27f5209122aa6e8a73b8a50461f81fd2a00a27004e0e89942ea0c523af3ce0ec0400000400c021200129500553e02002003cdd0fc04a94455a5403927a4da5d2868e45a43e71668cd29c68ea69d469ab19e6ba6e, 0x1780200000400e00c014dd9dc1fa940492941187e10b1106193f87f0f4a41224554dd14cbb9a117eae6a0ac803402209c1e18e2a4a445a1348742da8300a79c1d005000014048050012e9df80900000c0100400e1fa94049, 0xe50f83f9b43a34f84ca5d028f3c7d20b9d8101078f2202e280580000401c0187ea50124c327f83d04c180083a202d2e80900000c010070093767707ea50124a50461f86193fc1383c520968050e40f08650c03c5d9e73cc, 0xe41fa944dd9dc124a50461f80f0c343e4ff04e0f12d2900255000b2194300f0082c25d9e70b7816c490e21804ce10d98272d5231c902c0100000200300401c0087ea50124c327f82631c1c4dd9dc528230fc83c52096805, 0x93374a54ee08c1fc0400a1334f89c25400a1c8c327f1f831c1c0143400263aa1779eebc1db0d6245d80080000401003cdd9dc1fa940492941187e0080154f8638380286812a1d12704b52ebcf0120000200200601c00805, 0x222a82a9d108c26d2acee8503f12f0a5078f40048000060080212f4fefbc0400000201c198050000080180400f3743f4ee2954a03d04908c6187e27f2160143900800312e9701b48c3fa2d00100000c0200200e0043f528, 0x7680380000b00e124068000166180580001400d3f80b00002402c13014000040044a802400005008022098092f00200000400e00800805006020088553a34b4550461fc06c3941d1373ba0987f1600240480000401000807, 0xce0c57988b1b03a49e31427ee0d0602171219878aee6b20e40100001e0283380a0000340100a8a00280000a25e0280000e01f1540780001403c078000060080212025e9fd393ef30c9507a04901918d2680f00003401004, 0x140080080300a0240217c002000040049ec0100000b00e3fc018000020c40080000442c0100001e0380100200000c0200202a48097a7f36e019f798605e9527b2694d07b87faf40191222807e]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3745 94 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
