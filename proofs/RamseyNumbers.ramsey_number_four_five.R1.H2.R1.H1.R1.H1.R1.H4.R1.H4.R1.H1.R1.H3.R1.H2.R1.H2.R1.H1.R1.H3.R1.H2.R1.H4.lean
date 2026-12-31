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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (141, true), (31, false), (100, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1788704) = true := by decide
private def sub_pt_0 : List Nat := [0x7a04b0006e04b0005e04b0003e04b, 0x6e24b0003e24b0007a14b0006e14b, 0x2c0630001c063000450630007a24b, 0x6d16300068063000640630004c063, 0x594710005147100007c3630007a163, 0x598710005187100059671000516710, 0x51e7100051c7100059a7100051a710, 0x354810005aa7100056871000520710, 0x4968100055481000494810003d4810, 0x49a810005588100049881000556810, 0x49e8100055c8100049c8100055a810, 0x5a481000560810004a08100055e810, 0x514910004949100035491000568810, 0x518910004989100051691000496910, 0x49c9100051a9100049a9100041a910, 0x5a4910004a09100049e9100051c910, 0x59aa100055aa100051aa100049aa10, 0x5a4a100055ea100051ea100049ea10, 0x51cb100049cb10005aaa1000568a10, 0x520b10004a0b100059cb100055cb10, 0x49ec10005aab1000568b10005a4b10, 0x4a0c100059ec100055ec100051ec10, 0x568c10005a4c10005a0c1000560c10, 0x55cd100051cd100049cd10005aac10, 0x5aad1000568d10005a4d100059cd10, 0x5a4f10005aae1000568e10005a4e10, 0x5ab010005a5010005aaf1000568f10, 0x456618004d461800454618005ed210, 0x4da6180045a618004d861800458618, 0x45e618004dc6180045c6180059a618, 0x5666180052661800460618004de618, 0x55481800454818005ec618005e6618, 0x45a818005588180045881800456818, 0x55e8180045e8180045c8180055a818, 0x568818005e68180056681800460818, 0x4d8918004d6918004d4918005ea818, 0x4e0918004de918004dc918004da918, 0x55aa18004daa180045aa1800526918, 0x566a180055ea18004dea180045ea18, 0x560b180059cb180045cb18005aaa18, 0x4dec180045ec18005aab1800566b18, 0x5aac1800566c180059ec180055ec18, 0x566e18005aad1800566d180045cd18, 0x5eb318005aaf1800566f18005aae18, 0x456520005d45200051452000454520, 0x45a520005d85200051852000458520, 0x5dc5200045c520005da5200051a520, 0x5e4520004605200051e5200045e520, 0x5ea52000568520005e652000566520, 0x458720004567200051472000454720, 0x51a7200045a7200059872000518720, 0x45e7200051c7200045c7200059a720, 0x566720005207200059e7200051e720, 0x5ec720005aa72000568720005e6720, 0x5d692000516920005d492000514920, 0x5da9200051a920005d892000518920, 0x5de9200051e920005dc9200051c920, 0x5e692000526920005e4920005e0920, 0x5daa200059aa200051aa200045aa20, 0x5dea200059ea200051ea200045ea20, 0x59cb200051cb200045cb20005eca20, 0x5ecb2000520b2000460b20005dcb20, 0x5dec200059ec200051ec200045ec20, 0x5ecc20005e0c2000520c2000460c20, 0x460d200059cd200051cd200045cd20, 0x5ed220005ecf20005ece20005ecd20, 0x458628004566280049462800454628, 0x45c6280049a6280045a62800498628, 0x4a06280049e6280045e6280049c628, 0x49482800454828005e4628005a4628, 0x498828004588280045682800554828, 0x55a8280049a8280045a82800558828, 0x45e8280055c8280049c8280045c828, 0x5e4828004a08280055e8280049e828, 0x51aa280049aa280045aa28005ea828, 0x49ea280045ea28005daa280055aa28, 0x45cb28005eaa2800568a28005e4a28, 0x460b28005dcb280055cb280049cb28, 0x5eab2800568b28005e4b28004a0b28, 0x5dec280055ec280049ec280045ec28, 0x568c28005e4c28004a0c2800460c28, 0x5e4d2800460d280045cd28005eac28, 0x5eae28005e4e28005ead2800568d28, 0x5e5028005eaf2800568f28005e4f28, 0x454730005eb32800569328005eb028, 0x458730004567300059473000514730, 0x51a7300045a7300059873000518730, 0x59c7300051c7300045c7300059a730, 0x5207300059e7300051e7300045e730, 0x49aa300045aa30005ec73000526730, 0x45ea300059aa300051aa30004daa30, 0x59ea300051ea30004dea300049ea30, 0x49cb300045cb3000526a30005a4a30, 0x460b300059cb300051cb30004dcb30, 0x5a4b3000520b30004e0b30004a0b30, 0x4dec300049ec300045ec3000526b30, 0x4a0c3000460c300059ec300051ec30, 0x526c30005a4c3000520c30004e0c30, 0x460d300051cd300049cd300045cd30, 0x45ee3000526d30005a4d3000520d30, 0x5a4f3000526e30005a4e300049ee30, 0x5ed23000527030005a503000526f30, 0x51aa380045aa38005ed53000569330, 0x59ea380051ea380045ea380059aa38, 0x460b380059cb380051cb380045cb38, 0x59ec380051ec380045ec3800520b38, 0x51cd380045cd3800520c3800460c38, 0x5eb338005693380045ee3800460d38, 0x55aa400049aa400045aa40005ed538, 0x45cb400055ea400049ea400045ea40, 0x4a0b4000460b400055cb400049cb40, 0x55ec400049ec400045ec4000560b40, 0x49cd400045cd40004a0c4000460c40, 0x51aa48004daa480049aa4800460d40, 0x51ea48004dea480049ea48005daa48, 0x5e6a4800526a48005e4a48005dea48, 0x5dcb480051cb48004dcb480049cb48, 0x5e0b4800520b48004e0b48004a0b48, 0x49ec48005e6b4800526b48005e4b48, 0x5e0c48004a0c480051ec48004dec48, 0x49cd48005e6c4800526c48005e4c48, 0x5e4d48005dcd480051cd48004dcd48, 0x5e4e48004dee48005e6d4800526d48, 0x526f48005e4f48005e6e4800526e48, 0x5e704800527048005e5048005e6f48, 0x526d50005e4d50005a4d5000569348, 0x5aad5000568d50005e6d5000566d50, 0x5e4f50005a4f50005ecd50005ead50, 0x568f50005e6f5000566f5000526f50, 0x5ed250005ecf50005eaf50005aaf50, 0x5a4e58005ed550005eb35000569350, 0x5e6e5800566e5800526e58005e4e58, 0x5ece58005eae58005aae5800568e58, 0x56705800527058005e5058005a5058, 0x5eb058005ab05800569058005e7058, 0x5eb35800569358005ed258005ed058, 0x526f60005e4f60005a4f60005ed558, 0x5aaf6000568f60005e6f6000566f60, 0x5e5060005a5060005ecf60005eaf60, 0x569060005e70600056706000527060, 0x5ed260005ed060005eb060005ab060, 0x5a4e68005ed560005eb36000569360, 0x5e6e6800566e6800526e68005e4e68, 0x5ece68005eae68005aae6800568e68, 0x5e706800527068005e5068005a5068, 0x5ed068005eb068005ab06800569068, 0x5ed568005eb36800569368005ed268, 0x566f7000526f70005e4f70005a4f70, 0x5eaf70005aaf7000568f70005e6f70, 0x5ed570005eb37000569370005ed270, 0x5ed578005eb37800569378005ed278, 0x9906201005eb38000569380005ed280, 0x99882010b946201099462010b906201, 0xb4e220109ca22010b9882010a988201, 0xb5083010ac883010a4883010bd22201, 0xa48e30109c8e3010b50a301091ca301, 0xa49040109c904010a20c4010ac8e301, 0xaa4e5010bd104010b4d04010ac90401, 0xb2506010aa506010bd0e5010ba4e501, 0xb2507010aa507010bd106010ba50601, 0x628831105a883110b5229010b4e2901, 0x6b0831107ac831106ac8311062c8311, 0x728a3110628a31105a8a31107308311, 0x7aca31106aca311062ca3110828a311, 0x62d431107b4a3110730a31106b0a311, 0xbb943110bb14311073143110bad4311, 0xbbd63110bb563110bb163110bc14311, 0xbc1c3110bbda3110bb983110bb58311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x9ad4411062d441107b4c4110730c411, 0x9c1441109b9441109b1441107314411, 0x9b5641107b5641109b1641106b16411, 0x9bda41109b9841109b5841109bd6411, 0x731451109ad4511062d451109c1c411, 0x9c1451109b945110839451109b14511, 0x9b5651107b5651109b1651106b16511, 0x9bda51109b9851109b5851109bd6511, 0xbb14611073146110bad4611062d4611, 0x6b166110bc146110bb9461108394611, 0xbbd66110bb5661107b566110bb16611, 0xbc1e6110bbda6110bb986110bb58611, 0x931441907314419092d4419062d4419, 0x931641906b164190939441908394419, 0x939841909358419093d641909356419, 0x728e5190628e51905a8e519093da419, 0x7ace51906ace519062ce5190828e519, 0x62d451907b4e5190730e51906b0e519, 0xa3945190b314519073145190b2d4519, 0xb3565190a35651907b5651906b16519, 0xb5185190a3985190b3585190b3d6519, 0x92d47190a41c5190b3da5190a3da519, 0x93947190bb14719093147190bad4719, 0x931671906b167190bc147190bb94719, 0x93d67190bb56719093567190bb16719, 0x93987190bb58719093587190bbd6719, 0x5a906210bc1c7190bbda7190bb98719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0x83946210ab14621073146210aad4621, 0xab1662106b166210ac146210ab94621, 0xab586210abd66210ab5662107b56621, 0xac1e6210ac1c6210abda6210ab98621, 0x839482109b1482109ad4821062d4821, 0x9b1682106b1682109c1482109b94821, 0x9b5882109bd682109b5682107b56821, 0x5a9272909c1c82109bda82109b98821, 0x6ad2729062d27290729272906292729, 0x7b527290731272906b1272907ad2729, 0x731472909ad4729062d4729083d2729, 0x6b1672909c1472909b9472909b14729, 0x9bd672909b5672907b5672909b16729, 0x9c1e72909bda72909b9872909b58729, 0xb314929073149290b2d4929062d4929, 0xb31692906b169290b4149290b394929, 0xb3589290b3d69290b35692907b56929, 0x629283105a928310b3da9290b398929, 0x7ad283106ad2831062d283107292831, 0x839283107b528310731283106b12831, 0xbb14831073148310bad4831062d4831, 0xbb1683106b168310bc148310bb94831, 0xbb588310bbd68310bb5683107b56831, 0xbc1e8310bc1c8310bbda8310bb98831, 0xab14931073149310aad4931062d4931, 0xab1693106b169310ac149310ab94931, 0xab589310abd69310ab5693107b56931, 0xac1e9310ac1c9310abda9310ab98931, 0x62d2839072928390629283905a92839, 0x731283906b1283907ad283906ad2839, 0x62d4839083d28390839283907b52839, 0x9b14839073148390bad483909ad4839, 0xbb9483909b94839083948390bb14839, 0x9b1683906b168390bc1483909c14839, 0xbb5683909b5683907b568390bb16839, 0xbb5883909b588390bbd683909bd6839, 0xbbda83909bda8390bb9883909b98839, 0xaad49390bc1e83909c1e8390bc1c839, 0xac149390ab949390ab1493907314939, 0xabd69390ab569390ab1693906b16939, 0xb2d49410abda9390ab989390ab58939, 0xb4149410b3949410b31494107314941, 0xb3589410b3d69410b3569410b316941, 0x49082000410820b3da9410b398941, 0x69082000610820005908200051082, 0x648820005c082000540820004c082, 0x4a102000421020006d08200065082, 0x6a102000621020005a10200052102, 0x4c1020006b902000639020005b902, 0x65102000649020005c10200054102, 0x532020004b202000432020006d102, 0x5ba020006b202000632020005b202, 0x542020004c2020006ba0200063a02, 0x6d2020006520200064a020005c202, 0x64b020005c302000543020004c302, 0x543820004c3820006d30200065302, 0x6d3820006538200064b820005c382, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6d10a0006510a0006490a0005c10a, 0x5a98a0005298a0004a98a0004298a, 0x5418a0004c18a0006a98a0006298a, 0x6d18a0006518a0006498a0005c18a, 0x64a8a0005c28a0005428a0004c28a, 0x5b9920004b9920006d28a0006528a, 0x5c192000541920004c1920006b992, 0x4ba120006d1920006519200064992, 0x4c2120006ba1200063a120005ba12, 0x6521200064a120005c21200054212, 0x5c392000543920004c3920006d212, 0x5ba9a0006d3920006539200064b92, 0x5429a0004c29a0006ba9a00063a9a, 0x6d29a0006529a00064a9a0005c29a, 0x64b9a0005c39a0005439a0004c39a, 0x64b22000543220006d39a0006539a, 0x543a20004c3a20006d32200065322, 0x6d3a2000653a200064ba20005c3a2, 0x64b2a0005c32a0005432a0004c32a, 0x5c3aa0004c3aa0006d32a0006532a, 0x4c3b20006d3aa000653aa00064baa, 0x653b200064bb20005c3b2000543b2, 0x240000000c000000040006d3b2, 0x64000000540000003c00000034, 0xbc000000a4000000840000006c, 0xe0c00000df400000de4000000c4, 0xe6400000e5c00000e3c00000e24, 0xe9400000e8c00000e7c00000e6c, 0x102c000010240000101400000ffc, 0x10740000105c0000105400001044, 0x10ac0000109c0000109400001084, 0x10e4000010d4000010bc000010b4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x115c000011540000114c00001144, 0x15d0000117c0000116c00001164, 0x3fe0000023d0000031d000000ee, 0x326000000fe0000046d]
private def sub_c_0_0 : List Nat := [0x93d1b23480093f1a233c6b8ce0024fc688cf1aa3380093f19e34c68001272334678d119c0049c8cd19e3380093919a330000da99a528004d099c3686d0009a13385b0b60024eca24ce99c004a293a9a13400043c88606ca4, 0x1025028150200235a674d0100200008d528e3d46c0011ad33c6a8f31a80046a4cf1e2358008d5276504778d4002354668d31da350008d527a4e4758d400234c668d51d2350008d527a4e4738d40025049d8e51a800467, 0x4c69d8b308b4fa22c000d55029b436c6c9463084a8e71d09a8602634f22c0d8a711d0002364a34da9b4000d55027d4fa8008d928e3547b8d4001408d512aa0800040940a086a8009451b251a814c0989378e81843553c8c2, 0x4cd1f01827c4c21f9400e71802545826c4e235c3f0009451b2519f54c49bc608d44f03000006d944985332644c01f43e8008d499d340408f80c1400e811622c0046a4ce9a0204a24db1ac36a608f80c14027c18039884279, 0x3e9a83e8008d49a1338400da7d63e0304f822d3307d3341f93da6503e07c0046a4ce10036a681831b251ca21aaa0445a618f80c14001f0629c45808d4c09dc7381f0001b64ea69182002352674d0100368d55031b25188b, 0x18835c3e19a4ca4a418a7e06200060831062000faa7b33400251c6c4e2598001f54f0420002820fa1f84588d1ac0786b87c1cc0023601f4d635c000c11ac0793281e00128e3627011a00251264116001408d51ce1f80046c, 0x4d00c1360000809f1348004da6c48b2630006c4cc2610006c536c713620000f9b1362000d8c6c8df1c0d88008d3278d8c6e36200234c9e8cf1b4d880094a308731082cc0c45807c06200036a630f8002528c25041f43f08b, 0x4e6980cc87b4f69a93808a4d69c46b07e00035540ca29467d6360e74e89a84aa624de5493c0d44ea9ac4607e0000c530a634d21f1362774f23003f0d74f81f53908c0620000fa754f8002512604f2000730b02cc9dc00267, 0xfc000d887b0f6002350d55031b25186d4db1f03f07b4e89a84aa6f1849988b08c35e6c13d07b0007d6364a34fe9c44608c0011a86aa819447d6364a38f839d322604e66643da7b4e02280f2710f6002511f58d928c3f264, 0x4c4311318001cc4213100035e398730003601f13000035e9dcd80001a8308d780022c0c4cc95200039c459160003506b8e81ce000460d61ae000202801ac000604a51a80004aa611800004626912a0003f26c1180001887b, 0x4c0980026704c098000c04e69d00006d5989cc0026b4e09c5390001804a5ba2710009bd312602524a4002624de465380001cc9bd378003ea9fd378004c498099a6b0009913326a00030424a6600054931a654c8001300d4, 0x5000024e4680dc1b80003122c5c93f8004f80c4aaa7e0009ec46a7c0006bd4127b0002553ca7a0006c4b8a790009d53c275000424852774f0001ffc008028253b8004da6c48510a00127e341092120013927404c9d40007e, 0x4211c0002208d51ba378002a51b6370003eae22368008ce76e3500050276ced8002523013ec670006c14ba970001b54ba97000b31ffc005cd0040049f8d128485c00001272344a10e0ffc0046893d284abacc0009fc37402, 0x52e1ba3c8004cf1ac1b837000f5237c768ef1e0001af1211dc00281120240003d48e0882353dc8eb1d8000318e91d40007b4d835934a6194a3a0459992e51ce3a0004131c6394730007d5c1472000355409cf8e2001ea3e0, 0x3eae35c68001af1f0650ca00129d2b4a800045818ca794e001408d53ea664c99ed71b29c004673dd298002813dc7b8002632a4ca2500001a91f07c49d0011ec7388c4ed1f00026f8f46bc4547b000398b347a0011dc1ba74, 0x11a24f1542a8002339ec3d8002359ec3d8001ea3e00b7235352094ea9d13d27e50100a00a978f0f41ec4794288864ebf694095e534a8194e35e14532bd1e00046893c578af0001ccf09e10003eaf09e10002a4e35c6800, 0x8252a11ca028a52ae0fcad4448f621cae000e348815e0ecf0a562744f0551744ad0009f00bcac0003040b817001272340760ec0024fc68220440000959552ac001b19552a8002674d01b4cc06231cb5655000825019124a9, 0x12cdeb49096800246c8f9660013204396400246caf96000e5880035f1e84e4b0000990254af0009a02504a00099137823046001f04787a8851f722b7d47b110c0843c9dc2da754e8550374018def55049f97d2fde54c17, 0x12895a2b40012e81b46e976000608d506c0d8002640a52e8000c10a4148004b843f2e4004b696f1ba5c0001aaa04ed4b70000c48b17d96c0013bacc7feb69800c596a0023349e18a3140046c946c01800008d807d6d2da, 0x97a43e244bf2ce3a660cae0010008d4c06293040046693f2845a4c000127e34ca1234468004661d23a4004682ce59c004be5892fc004a2588b10002604c454e5f0004da6c48790f000254c74bd0006c4c718e00039d5a4bc, 0x7a88860421e8f09dc2dcae95e7f13aa742a81ba00c6f7aa824fccb47d32a609448976808b3c1f5a088a6144395c00132063984000608630c6001ea2218112750f4784ee16e5726a0472c6594b40072d65ccbb3f2b420bcbc, 0x4d52c5f4cb59892825700095cf524ea218f09dc2da754e91e4aa06e803280654c47d30ee630b598e0023349f16a2d4002784fe9f9a6cc60012fa62b4d69a0008b0314f859662800986376620001aa3746e8004f61f661800, 0x12895dccf00119ceccce0011acec9d9001025e99fc99a00246cb49980013013a9960013693a274001312602784f0003d47c1326650007a6f7d0a4c90012ba63cc8000254c3cc70006c4c39870011e1ea21e443276574c7, 0x9ac0012624b835354004d44d52bc01cd40009ddea3e04ea9d0aa06e802a5e37bd5996836674d07e734a374d34aedaa2888295b0ee6a0009391a4410820009bd320259a6001f53f39a329a690007def81164d10012fa67cd0, 0xf3deda0d9b80026d3d4442882074db00082d053e79b40026cc7e9b200250c7e8fc0023ecd90012863ec7d0000c48b1889b0001f4ccc91af509e4087a532e06cc08013342dcc79413125ccd49ad35c001f99ab06a0bcab, 0x4e29e2720001009c1454e30011e9378801000024e469942204408000fc472710004da4708e0008d1284b997300132e674e09c20026fb609c0000203606c00004a9159be001369b122a454003d47c084e6f0007a8f826e4dd, 0x4c052ca58004da52ca580088f114fcce800119cea1d4001382714e59cc9e1394e70002048d28a9cc000463c99ca000203c97920013bcdb9bb32a57c797a84f1102219bcf81eaa0d99d34a28b8d9c25ce7136a10334e71cd0, 0x8133363cce44132c25a3e997539cea4ad85b1fe28ce89d32f5248b59dd12a720009d73b276cee00130c6fced0003546f8df00098ca932c9d8000a94ea9d6000fab8c9d40012a9ec296d96748009bed95b2800080d95b2800, 0xa614c003cf7b68327a0007d1329053e79e53cc0048d96936273cf09e2f55ec20c7e8fce544f2000fddfb4a89e20010fcb696f3be7800022c0c4a91889cf1b6778001aaa04f14e700136d3bcd97c0f52654dd9bc8849e4af, 0x4f83267f0008ce7267e80078cc567dcfc00130e7d4fb0003546ccfa000231e33c6000101e33c600009a712ba9f2000d7c7a142284004002353da7b8269f0000601296f13dc000c05a33d80006d5a2b44002640a73d400268, 0x9a14090fce78213900020b7a6886051fd9e69aa7aa6b4153410f8a182138d4506e9f2f1a7e4fd9fd3ade0d01a040027fd002b7126808008d1278ad95b0002546b95da0000018a7c2b93fc000e6782f04001f5782f04004c3, 0x3980003da6c4d2986528c25042346b0e81166643e81e2cc2c03e10826682c9427d22b40e821d9274879ad504000101ad35a0007f500416a08002359cea06001369282500013bcdb9c882d0526b7bef4e79cf49ea885354f8, 0x45716284000502354fa9994b4654f838ba0e00105bd30b68883da6c4d2986528c25042346b0e81166643e81e2cc2c03e108266455ad20a188994a9a66399415b193ea0c0013693e27c000203636c6002512bda0a0006a9cc, 0xa16001e907b4d89a530ca5184a08468d61d022ccc87d03d39cc446d5985f5df3d934e810e63c0a14000fabc0780000fabbe77c00105bd3414f603da6c1ac9a530ca51d022dee3e4a0cf64bea0ea0efb10bbf9a1142400222, 0x5042346b0e81166643e81e2cc2c03e108266829059284fa454ec93a43cf61e9b5aa1342a85be5409430e64072fae2cca50d6c742c0026d36244e86800362650ca0003eae2dc58004087ee0a50c0008d249c2b3f723de8c91, 0x9a133851a20002043d27b143e5bc1c7b27ee878000f69b06b2694c32947408b332455b1c007171b4bf50f0011a0bf17e0011acf79ef0009b4a694d000a04f19e300105a05223a1c001e9408a087f43da6c4d2986528c2, 0xa21445063df20123e8938b8da5fa82000870f91e907b4d835934a6194a3a045999184a084687d03c420b30b00f831132cb71b6ca0c417e7cacad330ee559448004a2558ab0000d51b636c0049083923cfdc8f0006c4be511, 0x1d022ccc87d03c5985807c2509f4f1a2f8db160c42157cafe504d0b001021e907b4d89a530ca5184a08468d61d022ccc87d03c5985807c2509f4cd08a4ec82d051fda0942e8740a82cf6df24383c68192c94d3de89a2ed0f, 0x11a4da9b5000101e5bcb00102a043d20f69b06b2694c32947408b3323094108d0fa078841661601f062265a2144683d0b7c87e6134420c863969d0b0001b569ad30009a0320640001ed36269a22f4930ca5184a08468d6, 0x716ca22e97ea240003da6c4d2986528c25042346b0e81166643e81e2cc2c03e1284fb058f794d4b302a87504810f488aa777b6939f7d0b99b055b1a333f90008d5077971761045836a8bd0bbc47c8ff638d0b000101e23c4, 0xfa078841661601f0622652509f68740a82d0e12c94d3df42e46a044cd44a88511a26e2cb7d0b0001b565513001021e907b4d89a530ca5184a08468d61d022ccc87d03c420b30b00f8310cd08a4ec45666b6320100260507, 0x91b45c003d281087a6687b4d835934a6194a3a045c153f9448bed07a28fbdf0515a2c0010ca338b1454001fc420835edc3291a8f904bf6a28001ec2093f3235f2ca9a24002823d20f69b06b2694c32947408b3323094108d, 0x7d32a68c0000dab556a8007a50210f4cda0945a8b9ff3f8f6d06a4d7def810b233a31068fcbe47f28be8b0007de865fcc4c412839fc51800087a66d12a2e84106bdb8652352c2097ed45c003ef7c086519bee7f893504bdb, 0x5042343e81e2105985807c1889948ad0b27487a66d164448d02d98782b2a8fe0645ab460bec6d3b8d8e86d1927ce2de5a0404923401ac19d043a7400093f1a08710e00099c120240009b492d190011acee1dc000f61049f9, 0x11acf41e8000101e53ca001289642c80001ed360d64d2986528e811744288d07884964341945a94580006d5a8b50002684ce1a0340008113a1263d243d45a66c1544542c00504810f483da6c1ac9a530ca51d022ccc8c2, 0x49892e85bd4a2d3368c2349d00028250b7a90227424b4981ed362694c32946128211a3587408b3321f40f1661601f08414a1889949427d2a666a0ac1a4b21a0ca17d5a941c1237ba32b20318297947a2134273c662236d18, 0x11e23c002678d60d41a800a09021e94e892142d0f4cd96723904d0c80f06cfe3d8a2a8d1f047041afce7400043c7f1ec4cd7c945e8a2247def828ad150013a248504810f49ed48ea1923d2624b83745a85800a09021e94e8, 0x1ac3a0459990fa078841661601f0625136565be8a8000f69b134a6194a3094108d1ac3a0459990fa078b30b00f84a13e9d906a42062265920f6a47266a189de47c0749892e0dca9a2223e89a950dd42c0006d52aa5400281, 0x95305525a5982d4480007b4d835934a6194a3a045999184a084687d03c420b30b00f83113295322a825022665583ba8abff8014454a8497b0275372bb0001250484900030651132092aec248000f69b134a6194a3094108d, 0x4ca4a13ebd2811412740353b2f5285cb71b6aee46c0496724689511a2b2a4fca4b006f420b04a44896689aac8ba5b076d174951295d8002ce3a594d17001198768ed0011a0b616c001235f2c93a2a00246ccd469449f29fc, 0x4cead59d82ca36002512b2a34002512c25840012624b8534600050ea2492e8b8007a942d1a24c853448003d482c88e858001821728200082902113ce80001ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c4, 0x2fb41e2eb8b2c45f9073c054b0ccd10dd192831ab36026b4740026d26a4d4002bb46e1ed362694c32946128211a3587408b3321f40f1082cc2c03e1451889968222746a54ccd08a81cb0a8d5112343e995d1b32b470004a2, 0x2509f4a9bd4a2e5151bbdb86d4620b25929a7bd273f8a3b300638db68ab08b117d7174740046693d284638c7000aed1b87b4d89a530ca5184a08468d61d022ccc87d03c420b30b00f851462265a0889d1a9532ca4568e4b7, 0x1ed362694c32946128211a3587408b3321f40f4c018e36da2bb833d4780049e33c678001f5770ee0002813a0740002bb0f69b06b2694c32947408b3323094108d0fa078841661601f0622659672468ad0444e8d67448d, 0x2cc2c03e1284fa7bc1f2d4a3e00133c6b07c0f80051d5772ce48d1544e8d67448d4ee1ed362694c32946128211a3587408b3321f40f1661601f09427d46f462874167c8964a69ef406828e845da3d4725b97d7171c8b651d, 0xa3a00036a9c5380015d87b4d835934a6194a3a045999184a084687d03c420b30b00f831132cb39234567423544f4128ec0a49892e8c4a996e5f68b2d182a60a8fb8ba2c0003da6c4d2986528c25042346b0e81166643e81e, 0x5042346b0e81166643e81e2cc2c03e1284fa454a69ef6c74840007b4d835934a6194a3a045999184a084687d03c420b30b00f83113295322a9643419482cb51ffc00a225f54e4d582896a8e8af4dd480000c194453834ac5, 0x36acca918000f69b06b2694c32947408b3323094108d0fa078841661601f0622650d281283953a1a5bd62c729813e990d2300128962ac5000304348690001ed36269801446105214b505a0a4d5a440003da6c4d2986528c2, 0x4d835934a6194a3a045999a4541e2ed238148d9e82098e25ca395230001ed360d64d2986528e811741e09199184a084687d03c420b30b00f83113295333422925c140d348d6a51f452535ea2c53f48008d4c04ef46db60ee, 0x3323094108d0fa078841661601f06226540899a0a5133fb4980007b4d89a530ca5184a08468d61d022ccc87d03c5985807c2509f68740a82c8dd1b2293dee2cb7c737c8f9d00524a27494002684ce12292000a414595d87b, 0xf69b134a6194a3094108d1ac3a0459990fa078b30b00f84216a38929ad84a510e29111e940004da520a40000f69b134a6194a3094108d1ac3a0459990fa079c5bc02c549c000c11aa0d01a0000f69b06b2694c32947408b, 0x4c32947408b3323094108d0fa078841661601f0622652509f6934729f47301a321a27300639c9a4e1a694162a1b4a6940000f69b134a6194a3094108d1ac3a0459990fa078841661601f0624729f473190cc018ed1694800, 0x4d835934a6194a3a045999184a084687d03c420b30b00f8311329284fb48cbed078bb4969416fa3ee2d020695a88a4a6bd44009de953893d4380e4c42a3c931951c9000a04f51ea0005a8b3c4988c926950000f69b06b269, 0xf83108ac14656529258eea4b048a6a015a8ab02352b00030423046000101b352500147930ca53d47a07041280cad12d23607705213a4c854174c3ad1a460013405d0ba000608d50760ec004e895292e8f000a414595d87b, 0xfa078b30b00f84a13e90818899691d1f22b4ad2d2040d3176092d456a2f525a291dd495ea3211745210032a88e9dcb3d2b00119a4f8bd17a002512b556a0028f87b4d89a530ca5184a08468d61d022ccc87d03c420b30b0, 0x656824b90ee64348c0051f0f69b06b2694c32947408b3323094108d0fa078841661601f0622652509f4cd08a4ed48e95a4c4924160a4476549683495b21d1755a8bd1a2d22918000f69b1348d64c3294740c250423445999, 0x96f4595d8d61d022e8740a46e8da8e3d04134ae13c2a0c463969d1c0009a1338620c4001408d53ea664e79723f1018ed17d7054ac0007b4d89a530ca5184a08468d61d022ccc87d03c420b30b00f831291c0a82c8d914bd0, 0x96f47288c2082a96900c147a09311b40a3920003da6c4d2986528c25041f4e48db96f4828b2bb1ac3a04599911a078841661601f062265a46654b7c12a3949925b218283b834ab5a380003da6c4d2986528c25041f4e48db, 0x49852a0dc1581218d2c86846e1754e410534b04531444dc2980006d534a680007ca1d02a0b14546e8d914a5929b0e607c097c9052822010c8a3a2ea9b1462ad7caf9001270518a30001b54da9b000aec3da6c4d345a901c9, 0x8293a12d06982101d1b2295a8650b7c5da501e14e08f824f40fc2f9001272340780f0000e4c909672395d87b4d835934a6194a3a045999184a084687d03c420b30b00f8311329157ff00288af914d3a207c1046e2980007c, 0x94a3a045999184a084687d03c420b30b00f831132af949745a08235a092a68c2d130ef921b1728e61c447a9a5f20024e4680e21c40023746d4628b0000f69b06b2694c32947408b3323094108d0fa078841661601f062265, 0xa1cbe57c8004994620aa225f20020840f46e724002bb0f69b06b2694c32947408b3323094108d0fa078841661601f06226539324259c8e14cbe68740a82d0711ba36452f920a1f80c70a6132d331c2980007b4d835934a61, 0x1ac9a530ca51d022ccc8c25042343e81e2105985807c188996484b391c72674235a08be61b3db7c812d04c712e51d1663ff8005d1dc0135965643890c5d47240049f8d04308600018204c098003625d0ba0004ce12c25800, 0x2cc2c03e1284fa4206211546a89d7cd1ca4e7bc71c1649892ca541584c650f432b6c53028e000080d89b10001aa38c718003922981a87b4d835934a6194a3a04597da454792cc16a380006081502a00053035a20aec3da6c, 0xa40001362694c32946128211a1f40f1082cc2c03e0c44ca4a13e95322a9312594a8130552c8683288a11138b6f638e8cb2b59130031b6284e7a29000014c1ed362694c32946128211a7240a835a20aec6b0e81166643e81e, 0x4b28a20b4097a7038ff2367a9480000a60f69b134a6194a3094108d39205412035a20aec6b0e81174729017da453552cc16a380003da6c4d2986528c25042346b0e81166643e81e2cc2c03e1284fb41e9040a82c8a4f7d27, 0x812f4ce02493fcf25ea1e3a4709a13d26a50001408d53ea665251e931ee2a930008d6786918004d29853ea294b27be1dbcb380de1d4958a440023449e2b05600051c82872453035a20aec3da6c1ac9a530ca51d022cbed22, 0x1ed360d64d2986528e811709e13526a580003da6c4d2986528d61d030845999334a084687d03c598452761b02c03e1286f6eb8b152b0001ed362694c32946128211a3587408b3321f40f1661601f09427d3346511437b, 0xa4505a940a60001ed362694c32946b0e818422ccc99a5042343e81e2cc2293b0d81601f09452882a926959c0a5b0edbc3a92b14a00007b4d89a530ca5184a08468d61d022ccc87d03c5985807c2509f51ba367934b291d2d, 0x11a3587408b3321f40f5265700681dbbfa38000fabbf77e0013401a034002512b857000204c15450724002bb0f69b134a6194a358740c2116664cd28211a1f40f1661149d86c0b00f84a05351006a090e4815a3905274520, 0xa3270290228812f4d249ff40a7fa9152d7c14800021e81290106c347ea94a910000f69b06b2694c32947408ba0e308cc99a5042343e81e2cc2293b11582ad8d249051c7472139dc792da8c3d200001ed362694c329461282, 0x4ca1a55da272509f4531d9a0e878cd08a4ec6511436c812f4c71a4920a7fd029fea3948a13be09a2fbdfda32a500003da6c1ac9a530ca51d022ccc8c25042343e81e2105985807c18899434abb44e2990f13a2509f4ec99a, 0x184a084687d03c420b30b00f83113286957689c121284fa298ecd0743c6684527602b48294415796924828e3a3909e49c91966810e647277055694000a401ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c4, 0xa4c8a13bc4249241623d2018eca8b3c726433ea900000f69b06b2694c3294740c2116664cd28211a1f40f1661149d85807c2509f4531d9a0f49a211052103113286943d4828e3cb1c74800007b4d835934a6194a3a045999, 0x27e5397e2fc0001b54fa9f001272340730e600036ad75ae0015d8a643c7269024ca400015da270f6091360d64d2986528e81163094108d3321f40f1661601f09427d14c76683a1e210310cd08a4ed4a2483d180f03e47204, 0x8565151b360a4709cfb3e47cb1d2940003921ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c44ca1a513d072509f48aa593288a16b98e5f949a13c2b28b48db02fc0008a11387c2a71143990e53eb20528af, 0x31d1148734459037c5eab8a5c0003da6c1ac9a530ca51d022ccc8c25042343e81e2105985807c1889943215322b4343c2c853e52455a6ea5a001e987b4d89a530ca5184a08468d61d022ccc87d03c5985807c2509f484115, 0x11a1f40f1082cc2c03e0c44ca1a513d070c8bf22ed21a5c8dc2ec2ba4d4b56b98e88a1cd4fa9d14abf00006d53aa740007b4d835934a6194a3a045999184a084687d03c420b30b00f8311328642a703c0ad28a4d4b56b95d, 0x2fd4bc001f5714e28002278561ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c44ca1a4ae98e88e1ce9703b77e31c0abd14085aa393219f54bc0029f53a296970003921ed360d64d2986528e811666461282, 0x5764206226544e1a4e4d205f94be07d2802b4c28e0d11c6d15cb5195f8000660df77f4c0002fc3921ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c44ca1a513d0746e1751442b87717690d2f7140ed6bad5, 0x1166646128211b481c5962a1a5be94d200001ed362694c32946128211a3587408b3321f40f1082cc2c03e0c41c673195c722df4800007b0489b06b2694c32947408b184a08469990fa078b30b00f84a13e8a63b341d0f13a, 0x57149a941de792d808ebc9000354ef1de000bf20a0a643c1ed362694c32946128211a3587408b3321f40f1661601f09d1284fa7655d8c702b24259c8e8e9482864cd80e8dd1abdca131c1e85090001ed360d64d2986528e8, 0xa6400133c6b0754c40007b4d89a530ca5184a083e8e31ac3a045d0711a6640f1661606695c5261550ad4e9de106e51b5159a5e0003da6c4d2986528c25041f4718d61d022e8399911a078841661601f06226533445604864, 0x46af240007b4d835934a6194a3a045999184a084687d03c420b30b00f83113299a7928dc2ed2f0c60a43242b7950551a9dea6288a130aaa6420c8eae3686325e48008d807d71ae30001ed362694c32946128211ae51b5159, 0x5234d00046693c32c658008cd27c5c0b80009a48ab627944829980049852870362a5e0003da6c4d2986528c25041f4718d61d022e8399911a078841661601f0622652509f48abc949892ca540982ad895c2223d018e13c26, 0x4ca66a821dea6420c8ea91a6a0029442b46f4a00007b4d89a48aa6194a3094108d1ac3a0459990fa078841661601f09427da5e7bc622653342293b0d88128dc2ed331bf12a158b819677a9908323ad0cd3b52a32ed014885, 0x1ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c44ca1908a9284fb4bca999a8942e294235a0877a9ad3215447563535001289632c60001ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c4, 0xa120005321e0f69b134a6194a3094108d1ac3a0459990fa078b30b00f84e89427d3b2aec122fca1349de483e5f80020a07b4d835934a6194a3a06108b3326694108d0fa078b308a4ec42293bc9a683369a8df688e54903c9, 0x13a9b97c0001832891a9440b8af69a80099b125b153551ebad7c5311962a213ae35ea8d45ac365f000055073130b494a53114f09a9a800498192252d22ba43839aeba680003da6c4d2986528c2504234b1194a1b17576078, 0x4eef95eda3541af91f020a3a11c9dc1545f00003da6c4d235930ca51d022ccc8c25042343e81e2105985807c1889941f507a134d08ac74398be2393b82aabe0004151601f0a9a824cd3351b85d444be0a512d856d6945535, 0xa0e8789d2bb21031132d2707c38de4881a12be2930635a4ae0ae0df6882e087c455f00003da6c4d2986528c25042346b0e81166643e81e2cc2c03e0a62744a13e9d9a0f4241f2fc43caec840c44cb4d20ac094448dd7c48d, 0xf84a13e8a63b341d0f13a21031132915828be063d343294360ac5da42d8d260640f00f871ab3586a7c5c0aa8954b559800716cac71d340010517e07b4d835934a6194a3a0458c2504234cc87d03c5985807c2509f4531d9, 0x4cb49a9698e2d51163910e398721b0d35000354e41c8000b483183b7154b40050da2b4540007b4d89a530ca5184a08469624085be94d15000f4659d15922be0002fc0f69b06b2694c32947408b184a08469990fa078b30b0, 0x392420622650d2bf09d115a6b4a203a4984f24e48c8ea448a0c3b631c6730ee2a770231caabb8a6a00113af8408878e4bd3a447fa68bef7c0fed195220001ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c4, 0x1601f0622650d24a13e9d9a0e4ea9440749309e49c9191c9de9105d4511745e92f54eae863834026ee29b00093e4bc978000f69b134a6194a3094108d1ac3a0459990fa078b30b00f84a13e8a63b2acd5da275f14550221e, 0x1ac3a0459990fa078b30b00f84e89427d3b2aec840c44cabf159a270d27257c204a2b4d69b526a5a570c716a88b1c8874fa390c85a20c75660003da6c4d2986528c25042346b0e81166643e81e2104fd13af8408878e4966, 0x9391a4420840003040c8190001ed362694c32946128211a3587408b3321f40f1083344808f44723c0024fc6923c4780007b4d89a530ca5184a08468d61d022cae07531ebae2290e0ea0005321e0f69b134a6194a3094108d, 0xf8311328692509f4cd08a4ec360b2915a32534a726e0eabf1dc19f3394d88f3b3768928f53bf5f8001a22eba6b115d9884a6c0006aa813d34d40007b4d89a530ca5184a08469cc390dbc8f344032b5d47a4c10911d7e000, 0x11a1f40f1082cc2c03e0c44ca1a52d2b37feb309d1284fa764a99155f8b154817d14b24207c8e0ba8a13bc5d6c6264e629477004d7e0009382644c80040896a8487b4d835934a6194a3a045999184a084687d03c420b30b0, 0x2cc2c03e0c44ca1a69bbb8398721a2b611a2479ca8192b8331555370001ed362694c32946128211a3587408b3321f40f16633467cce3525d8478443aaa6e0015da275f08105321e3921ed360d64d2986528e811666461282, 0x210311328692509f4ec99a1145948aafc0494de8c94e4dc1d5cb3b833e6729b3aa23c1d40007b4d89a530ca5184a083e88d398721cb36f1a2479a2019198aa9cb0004081ed360d64d2986528e81166646128211a1f40f108, 0x184a08468d61d022ccc87d03c5985807c2509f4ec908188994320620341d5dfc072fb082092283d503a15a365f80015da275f08103da6c4d2986528c25042346b0e81166643e81e2cc2c03e0a6274acdffacc4b54250f1c9, 0xfa078b30b00f82989d2b37feb312d50943c724840c44ca1a49427d3b2e58cd08a4ecb5d249050eaaaa03c27a6d24e2ec9145123a9108a000344718bd68b4d800259a42e58002bb14c878e4a274b4acd6607b4d89a530ca5, 0x1d022e2344531e9d80010e0e656d7588a000acdffacc14c8783da6c4d2986528c25042346b0e81166643e81e2cc2c03e13a5767257e08a2ba6383ac4621c1cd75875000aed13af80f69b134a6194a3094108d1ac3a045999, 0x1ac3a0459990fa07a9bbc0a700fa84ad7a6e0006aa813e14e00007b4d89a530ca5184a084681c2c4b5e9b8001820700e000498528f4362a440003da6c1ac9a530ca51d022c4527631d1262418f5f80003da6c1ac9a530ca5, 0x1166643e81e2cc2c03e0a6274acd663ff5f81d60a1284fa7650f396576420622652a66688ad22a6e19031829a630260ac4a836f29b12370ba888be8241710ad1ac365844745a90c6374e4002fc0f69b134a6194a3094108d, 0xa78d44ac8c9636b8c419650004745a90c6374f00007b4d89a530ca5184a084687d1ac3a04599903d4e97e41472c5985807c2509f484115a6e93297c150d06515553b00034471bc0a740003da6c4d2986528c25042346b0e8, 0x1d022ccc8c25042343e81e2105985807c188994cd5370c60a62341b8565f6548aa2ca32c5c0702ae0024f49c9431a24f9570e042d758700008d61b07b4d89a530ca5184a08468d61d022ccc87d03c420b30b00f854ccd165, 0x800ffd66195a122980007b4d89a46b26194a308742821162343e99903c420b30b00f84a06227d4caaec531d927487959acc7fe1d60a539a7619031957837354be8750010260aa2246eb31ffafc828e583da6c1ac9a530ca5, 0x46d02cab8004c89bd3026222c0c43f029800b31ffafc0ea92ca51572fb05e09531a70655b7b61a3255c002640c706203d312af459ea1fd3eef5cab8004c4980a524b7a5034fed127a939ca1b5f2ae001369432860008b031]
private def sub_c_0_1 : List Nat := [0x989324be1cf37d3da603611ea003ff4b41a68eac556a9b8a68bd539174579650003993e116062b303a9578293a2044194b418a98bbf03301e1517d46f049ea40a3f47ddea9570009908b0310ea18cabd0e8150720697d, 0x3eef5c9280022c0c661a604c41fa6f9af4c86c0abbff0ea0d8be8db2cb050320633b292ca551e82501a0bc2aa700c12c868444a72068a4a2c1754d03a0009a235a670809b41803a050d99e71250600028740a81b02d1b1d9, 0x28b4391a5232907a1249575760023e0d71a83606c00006298a33a609be1d41d2b39d10220cc0c82051431531a1c8d2919482ae0e8002644c119e6f8640c70620e531290495ea51681a8d0a1d232aeacc000406c855c001fd, 0x496529263647a9040fe9257a506202a35a09461632222884fa2126ea702a292b091be3255b3660012895b2b6000989304df8ce930a55167a5034fea3428748ded157a187a20c3640000c5312608cf37c3ace881106606410, 0x4f930c7383a7feb303aabb6cd43a0541c79f03202c0d46e8d92548da0851614ac63ec52495be74dd1c455d1d616374662b65760002035ca3a0013692b25600018a604c92f93127b8f537c6c1b04f930c73abb074ffd66075, 0x4c09886c1b09be9ee3d25a800ffd660d16a8534a70bd61a9ba2e8af15e0013026297d3148b0319863993e17d800b31ffafc49652926448824b11a9a5aa706541b0cba74f015501c58800018a644c12f93127b8f537c6c1b0, 0x448ebc8e91c81a33000281122244004c39be9286fc48a4a2e05780022c99233a6006330e002cc7febf03a83a5765f4ecac48290652d0693d0924a450915eaa865b4406c36cb283a0009f2618cb199124658004f930e62cbe, 0x5880008b03198639a5f40059832c661652faaec6f8af77f0501b25a58a3300042a8568dd1a40d57600203c0c7a324e864927af238b28009be6be3d27c8f731537a620fc32e002cc9d02be248b8a4a1c1a909110a69e21350, 0x598ffd7e30f2b0321be2e037f424000d48ce6bc6c1b02523003f0dc06ca405230f2b0321be2e037ed980046c03eb81700008cd278640c80009b48f91f00045818a7c98639a5f400599052744084b48a4b2c2b2fb4c162836, 0x4dcef455ce760eebe1188260e0013046797d3143f2629be9ee3d0318f83508b1af252301251ef29a0ea002cc7febf03a9652fb04a034176a68988f949876dbd370ab6cce587c5090e4209be3660000c46c1b02523003f400, 0xeab5d2c94d3de33066ac460f1285c0706a42a842b535905f4b29a7448d41d791d239034660008f835d3003198719d37a624f937d3dc7a8f73143a94d588964f78cc19a0ea003ff59837d2536695276db0b452405245c1a7, 0x3766ec004689425e1838008f89806a46797d3163d1af1cf001660e020a2e865b440e0370edd1e6a62aa0a25a56a0da03c0c7a27e249bd592523962000180982338d78f86be3d4be22c0c53e47b98a9bd3107e800b31ffafc, 0x631f06a27c98719c3f26097d1e8d7a622523023dcc514c0ea002cc7febf03a8cc1c04145d2c41961c0688e3688d48edd1929a2f5a9b6f1542120a40801e0312d13f60eeb5a81bb352e01db2440180024f1a935200234ca1, 0x74b300601c01e0f834bc082876c1600c0000b06582c0011f06b8cd19632c0026f4c530c160cc2402e1ccc4a1be0b0004be98b1e8d7c005981c1a98aa1980023e2601a92fa62c005984145d24b196d4c160004ce0b007800, 0xf56549f977a0023601f5c2b84000e7952ad0b283676c0008b0318ce3996617d3b659466bc06cce000020444ef49b300091af586680006330c53400598ffd7e03e1c6aa8660004f930c0e0d15540b00027c0fc99073467, 0x3ee7fcf1be07be8500600091afa1eba05846000188e64c0990600757fe0e80628614d001662fc68af00a6a5a0d2b5e0924b50c0006a4678f46bc6e3b6154b854303619a92a4b1657ad23a4949481b02d1aa86000f5ddebd6, 0x58b33c982860009b49813000099c2084100099c140280000c5324c597c988602609bf19c5303a800b31ffafc0ea030160cc700a1a0a4e88110652d069824d515514d27e2f56bc5d2907a124a283930a8abc23a187e1ebbd0, 0x4c8458188d48f89826fcc31ce1fa62cbe1cc9f01d4088280303ac190c47247c4e82ca5f4145310d296853400598ffd7e2047ae105432bb854521140301c67316231d56b4641b35477067c180004f839a5f4120327e1df836, 0x5880013404e09c0013385e0bc00018a7c2aa1b884ae650c0008b03191a335ebbcf2faef5eac2a4148d1f489c00045818c7c1a91e8d780c074ffd660758293a2044192ca188be9c91f00c246a777aaf5c4e2da60031418000, 0x4131f9eac7f2fa76cb99658370629d53150cb11e64e77b8f9d05d238e0b100008c0fd37dde91c37e55d8e8b8798000203cc77a00137a6412a981311291801f8218290b68d0c3a735967f5059330bcdf1f511c456ae9f704e, 0x598ffd7e53192d2524917d7a139ddebcc37e38db7d3700045818c7a35effd664182fb2a45530a5c232e848008d928d8530a0009bd321160629f2618e68ce1d41800c0c818c4e4490522981d400598ffd7e2777aef3e3ea04, 0x5ecbd451d3b0001ed362694c32946128211a3587408b3321f40f1661601f09427d6e4d9cedd3e0002048d2f65ea28e9e80091a730e3525a76002359c638c00136918230002134423ed4e4001160622303f4c385512453400, 0x5042346b0e81166643e81e2cc2c03e1284fa455040488e145d1a143a464e9b00510006c424048000878240480009a13386d090820289982f85c565048001161fe1ffa7e0003d9184d89a53ca0822a7d895d3ba7b4f9ffc00, 0x96efac28c027ce8891a1872e25f1f6851000ff1f3a312f80003da6c1ac9a530ca51d022ccc8c25042343e81e2105985807c1889949427d4ae8ee213e04992a83250388ab56391672e200246c8e9212dc3da6c4d2986528c2, 0x5042346b0e81166643e81e2cc2c03e1284fa455f5be72f88ddf6c702e2800cc5033ef0590f13a6b44540026d2626600017143ef4a74235477098b88007a12a51aa3b8505c4003d20f69b06b2694c32947408b91b23a4817d, 0x2614e45553b80a144244cd0a20003da6c1ac9a530ca51d022e46c8e9212dcbed07a7f3a0cc8c25042343e81e2105985807c188995f5bd246b410289153fe1220aa463ecfb4b88510008d646c8e9212dc3da6c4d2986528c2, 0x332968ca9f07204e8004a18d0664cad076605e08a8009d01ed362693fe145e940d3f81220a8510007fe2ed244113a03da6c1ac9a530ca51d022ccc8c25042343e81e2105985807c188994a9beb46b411e84368e05151bd05, 0x681414db0c623a4305ab1522a00137a648f89f2618e64c719c6a03122c1d41800c0c818c4e209408b1247029074b3204c2a1f14269bc0d46b02dee3e73b684105d3a7df1c10ea1946518c2891560e3949d051000a046a9f5, 0x598ffd7e0430a24542da3430e9ccfea006f8df8df8430000c53247a35e3017e40581a1751b91546a29d5dc37274494ac27322a002364a36104e8004674c04a4604be0fd30d3e26f4c482605c367b876e381fd40140ccc37e, 0x4e60cc09841044ee20c37406c47041a8e0660013382204400133c6b0660cc00116063001663ff5f880028a4b24b05e0c17d22a000948c00fcdf1bf1bf0a2001378314c8254948c00fcb103a8300181903189c0522981d400, 0x9871f06a3d205218c32400598ffd7e05d46e0ce0284122a9cc92abb6f88d441c0b2745f464c1b5c03e0198001ae2563d1af7feb30ad13a0e229e1b1150009904aa7c1cc4a46007e4df1e9e92370ba0a431c007feb30c3915, 0x25460433860850bb8652a65c40006d59c54c002684ce194328007c11c10a4332620013e08c9be98233a6f4c476e002cca06661a019f700779de91523a4700026d8d61010413139cd708a8004c84a46026f8f445818a7c, 0xa32b15aa03633ed001980012a301320640c70a91ac2981273a19a142ee5c4a9bed0c0738004672a40c51dbed2e2850f71782e65da299ce0007d5c2978000fbdf02322e2001e92358530260591c2625c50823b7defb51911c, 0x601903189c5880ccb927950d008060004de9923e0d422c0c5301291801fa62cbe4f81d41800c0c818c4e2c491c0a45303a800b31ffafc086f4819c098543e284a35a6325820d182394de4a471403248be9ce400661bf00f, 0x130ca92631a919c8d4c0632dae9a0e06ccaec198004f845a62cbe35e0c43f0d712b124b927980459c851552de0303aa8669620447b796d6d00db531399016939bf6cce71bbc2a2b40c00026422c0c44a875598ffe0000c, 0x624593207e8f639e3383018e19031c492e49e6011670525bc060752340cdbcb1936c3a5991db96eacc1d0004f89bc4a83122c9903f47b98b19c320638925c93cc022ce0a4aa96f0181d41811a6f26d9ce8333b72dd59830, 0x624584a8d797c990318642e45bc060752149e4180c707410c4e3d07b005a67a66082f4a0ba35496aec180004d00580b0008ce76e5bab31380013203122d30ca92630c619283d34408d99e92bb85492d1444208600137895, 0x1cc0cd020692aa5bcb52d202aee0e61c87120e80027c06330ca92634f0554b7b8ba68732600c76800cc001164f80c537a64986549319552e45bc060750c818c14c490609ddebbd52ce4250209c7174d0199cc18ed0018000, 0x24af49ebc0546b4113cd1858d008c391d5a2de00b11a50c42800095a1d029e7c0d46e8d93cbe72140001891612a5ca83833408d99e93d72ca9e41d0434990ad1ba367ce424002046ccf495dc2a4968a22104300099018a7c, 0x8c3b9561ce0006c4b41680002548b03198639cb93d54f30088496f4969328f52a8905941b0db5a4ad0230e95584700011606319cd7a604c92f84aa6f4c44a4600d70ea030181092e476e5b88f00c5948524b294d91ea1fd, 0x4648d5e82092e4c845a0008d119a4fca116842cccc087a4ca0fc9887a08c800201448f40f800012a0c48b0e72385c9eaa798045bce724a89459d692a608c3a5561ce0000c48b1524c730c739727aa5be0bc122d09696932b, 0xaa000b2c929528d52540d1692508480092d0605a0004f82563e0d41af3165f03122d30ca92630181d4b79722aa0c13c109214f553cbd82387647c1ce06c058b2b4b6cc2d1958300011a23349f9422d0859f0824664770fa, 0x6563b990aac4cc4240024b4950acaa8004c930ca926322c0c47380c0eaf4a06a044ccab07732b32a42d5aac90a8470002670a8150001b12fe42c0011606254931a6498639cf8235310f49942661f4b255a85521400060855, 0x6cc030bfb2b32a604e72c908c5fc002a750e6503c45d39c002619524c69907d0ee642aad3317f0009328740a79f01606a3746c7d9f391c00045818cc32a498c73a640600303abd57a1238848361b64288e2362ab0492d195, 0x2ca0191ad042fe058e73d48144952594aa3106202ac64444f8a24424dd4e0540af612ad8648c90014591bc1c852928e70004c80c460095a088d41800c0ea5fe600c75f8b4d68516a30f50c392580a5fc001524c645818895, 0x96e23c031651928d68217f49805a8740a839014a2a374947d96312b293475370dd156ad9858cb13800018c6735e1d48489c3b72dc4791c192f4a06d0e3fad91ea1090000c5320d74c12f9314df4f71e86c1b01ce9f261875, 0x2fe555b3235a08cae059811920d95aac908c118000314c49803f0e78f72f83aa3628b02c6483656b46c2a11a5845fc001659242d24a0c90000c6339af4c835d304be4c537d3dcc38f439c6c1b00ea42504bd77a51c44e1db, 0x2a403023474a0e1d5e84124967644e3d24093bcaa9e38da326069090011f06a4c32a498c0623499a42c7c5341920011aa362aa270000d48cf30d321524c60c4738300181d484a01412f49ebc8e13904925a4a3b2371908ee, 0x1ae254060753bc37693b8b18e6515281502d0620acaa3b20004acc306254931a4b212030234740eaf4a06a04a1c324aacef7b91c105be730f1b4ef0dda4eca06397f0000c6339520eb035e900ca46326368c900045818c67, 0x4c71f06a152062030234742fe271ee24ba4c424181558151c1b35044e6604acb8ba68730ef4c018e3e239343a0c4321b2790000c4a927c1ae255b300c0ea765c09cc06949dc5ac93280540b41882b2a9398009860c4a927c, 0x1f13356500022c981310318ce548bf89c4f28de1c80c08d1d1f394549749a838300ea5613eab356948de7c053ecaec219de716b10004c018ed0d5a0002a498e61d344091c990cfa5660004a9942fd1753e80022c9913e4c3, 0x4f28de1c80c08d1d1f39454962aa93109a0e0c03aaca2c465286c5da5299905ccd3f8aee8205c59246496816a7b49e9f1cc57a00060ca246a1715e85c00130d31c672a51f06a17f4f28dd258460600329a38b3de7320b472, 0x631f06a00c06011a8aab3980811e93668e941c3a843498472940f80860001891621203023474a0e1d69317f138f711da7946ef9d5ea04086f5df691c4105c508109000458d7c7a4c09f04acbe4c89bd310d7062b10bf89c, 0x8c10c8e00c18f49ce63673680f8f7cc0a181d4a544a82c4387c4cd793034649870a2144001520620329047218e7329391c0005493e0314de98823030019455022b38e5300639cc086721c495c5f8d104092072a10c00116, 0x2400008b0e69860c537a624f91ec7380c08611863d273980fa9d4c006047286109a0ed9cda11968067c28920754cf8658510001fa62cbe1af464db3575909dc0d0c98924800049e336324004674de9813147c1a80c44a830, 0x8f426063cc0680c0099932260c05372c81f02ae98ccd82b0151113300039d3226f4c098a3dcc5252362338cb57019224c422411f464c7e6811fc8c9332fe66dd1ba47267b88c8008d3284dc19b001278d597f0009de011ff, 0x1810c230c7a4e7301f1efa753001811ca184263a5070ea14440afc2324cca512d82cb5c7c06499ad6a0aa223fef3c288004f92f83f26f8f51ee628c7980bada213333ed5e8c8857664cc002604c4360d84df4f72fa3e0d4, 0x8569ccd5800398771c099f00120a419330011fe40c802320008b27c986398188954c839e5f03008c10c8e50c212032838c7a7549c1f0513294362124c0c91295c2c8170144001161cd30d3e467062981310c08f8351324df, 0x8c0006b8952ba43839aef0860008b26406330c6ba7c12a0303a83008d41e3a109086472862660a2accca4428ba930fe44a8051f63f1199044ce4248579e42ccfd27356e067d2a102c05666c180b68d25503000119e91837, 0x46efa266be77bef5a821d03f2851682c67f01388e20e28c574004a258e5180049f28c470000c04c90ad6ad0421200233cc38f8350a92638db48c1b84688505525955a1c3747c3280a2001320951800c526064954b553b043, 0xa1a5893bc7d8fcf5c6695d8931088ca4b3f227241133a1cf55ee48442083a433ec7f085ccfa0ba10f9cae8007f321d0bbd533e00018a624c099233cbe0612353bc7d8fc1d5e7bd719a031260643f912a8747f0864251b145, 0x1941cca45d0f01d41848d79e42e869627ae57693063825109261fca1c6ac2da343712a821a762ba0006005b468b54dc0008cf335ef99f428741f7a1d433160d58007d0f9d1a99f0009f0188953291743c075061235e790b, 0x1a854931c8d79ef5d1142399a3747c3283b2001139558848a2119ab0013360aa222ba0013e0958ce0c48b00ca0e1d41848d79e9dcb1194a1a42e2e8782d8144aeb81a460dc23442a4c92caaa273b21440027c22c9904a831, 0xa2c6acd58008f8352619524c60c48b075061235ebbcf2ba14406507a1c766368f8a686ad13a3646eaee14d263dc0008b0318cf1f06a4c32a498c2880ca0e1d41848d79f48cee38b356766214152aa3e06eb283b200261c7c, 0x4ec43839a9d106da84091a114a3c0a9d90011f06a4c32a498e66be81f089e9a1d90000c6339520ea0c246bcf7ae030f71fd356f528b5238da6ac001160631f06a4c32a498cf7075061235ebbcf2ba144065073b23e236d34, 0x7172a834a768fe4383998953a240f72663f2555ee0dd476ca1968f21ba002334a11e43c8004be58cb209f2660009923d1b00d289e973e940c7b800468312624002642a4254189b04df1e93e1fc0c8932369d90b68d0dc4aa, 0x91af5de78dd30f334065074987f2873e87bef58c42147ce829f7cd143a865f545849a6ac0026d3624348680022d19c600954c80c4d81af9865493185101941c1848d4ef1f63f07579ef5c669ab498192871d9a467701bad5, 0x6245a33cc32a498c3a83091af3deb80ca0e1446e98721a6acecc2a7d10ea9320b2b1109f4a05a474d15a0510002548b0313561d41848d79e374c3bd719af58c4518853438fcbe77b882d0820e7f07640009522c0c43a830, 0x2af4688f82777a374004661f218c004c32a498c8b0311cef5e468ee6425bcb91685a4ab0208510000c5304674c930e6f87506123466bd779e1465b8db7aaf58fca0a7d250d1a5237d07f22442a0c6ed86f8b82ae0c000095, 0x8293a2044191baaccb438a6543806fabb1f2001324c31ce59434a5a96e0d86dab50a28106ec8d79e374004c34c498233cdf1ce1f937a641181a4b28db96e9681b2b582481246bd5414fa51b14546f48e1cc238551769a863, 0x77efa61d8c702a82952bd51902d5072ed68cf704809000088a1195c0005487327c0621d4060308293a2044191bb2368aa041f231cb7b8a77e570adc491f20023395291a594e35313d11c81d2bb2de000a92631a919e61c8d, 0x459161ff2172b80004a9873703e400095180964ca2d71ba000189168ce5483a8309d05960a25a833020060dd1f2f5de7a042b910a932bb1207a1c509000119c4a8e64f86be0c90f7baf3debc495770a8ad8733d016d1a187, 0x2b80004ac5d8329243118e1f302246bd72b812a0916f094000a903122c6bc601b071549848c2b446b5d4f8782de002618e74c92353bcb706c36d5aad21da42cb62a1370129f404a000f750748d7d082df4a368668e1f5241, 0x8322412486231c3e6874e82cb05034a5a810030252047ae7d9e98f8654570edb8aa2a37d6bc2b4521280026412a3523e0311ce1d4184191209268706231c3e60a00c9d096834965094811eb9f67a63e22ec122de0d95a851, 0xc46386e84a79f2350203aa2b2dc1b0db56a1440600012a990188c08ce548184140ea1a60c890492188c70dd094f3e46a049d05960400c5aeb48f7a2906ce26159c60751c81d0004c82563e0d44c719ca90319863003a830, 0xf5098cf00a200272408075328fe4cd7a8879049fb060f561513197339c2500081133505a0a9b47f679c0a3f687a158307ab3c01d0008107ee09a0401907c180001cf30c188954c81d4060308293a20ca5a0d259448249, 0x9df1e63fcfe06c752568901f0d967114c2ac0ac431175181280049f8d245c8b8009391a4430860009913782b0560006c1297425580008c2985300004079a530002624c05307c0004ee1d462ada542ffc4800012a35cab075, 0x9607e4b2a3c52f064b48830505bcc38001804a5be16f0001f8140280011e937883106000602d52d20008b1692ca001325042b80013bcd99c90226683a7c0f52654dd42887a4ecaf3f812a5a3e90a2f56581f996b01a244a0, 0x356002654af9baf51f004a4ee8510f1877d2825eac70262fce3cce93d852c8e94c0546393c27230e0025f18e31c002512bf31c0003f02a0540013382a0540013126f23a474003d443cf810a4ca95e8d4ae131866f4203274, 0x46a572744334e8900b5cab2d27ba0c83b9971122026630e00018d214cc000a938a3dc0004a96b2d600266c14994814d5c70812f711abe981e810ec9db000f51f04707d6fcd0ca1741b16a2cc1949c9062b1d900103a10225, 0x4de09c1380035f1e8538a70008867acf88213410fa790001293bbd4995376579879b6885102358f2fa607a09974f5539ce14f0475391870008809e4d04e6002654af7a8f80251878133360a2053571c2351db4132d1f4cb6, 0x5760004a992324000d899232400135c0a3fb0510309ba2005a0c9e83dcace8089b000399dfab300119cf41e800035c0b0160013d94f8561033994e09b1360023d09b136000d829c538001320560ac0027b4f704ea7c00264, 0x30e82935a0b7a612a6d2357bf3d0cfa6a4f32da5b89b9930d5073f33241955d98e04e4849112300030094b7d24400091121247144908004c49bc9192300127e349212420003f12224400136922244000602bb57600036ad6, 0x4fc9e1663ff801005432804ee821620009e8af55fbf34ac7b4c9c51588aec2705f592b40b505f0000c4b516a0003042f85f00009c1bb6a6dc66d62000062458c9993000355409ed3da0011c24d884afc001160634995e800, 0x7ab4410f4d09f0128001874149ad05bd30953691abdf9e867d3527987629c91c1080f3250f49d8d47ee864358290660f2250beb31ffc005885de5a88058e09c1bcfc1902d5a1923000aec272855742d56380012a5dcbb800, 0x610c20001f5708c2000116062b596b000502354fa99939e5c9c22d6000b2968a115aa0020840f59cb440021e442f5d6700086b0d12c2557eab28000d48f83c4788007a6f7d092c7000128c3a0b4149adefbd333f3d135123, 0x1ae580b00001b04a5d935c0003724ece06ae002338d41b8370001fe9fa4ba75b0b496ca25fb3e00099137829650000463bd6160013012e25c00018afc5f8001379ba37400131cc32a43646c8003ea355c23231b236400152, 0x6f800073aaf55e002512af55e00073c7b66acd40007f22ea29bc0009391a43f87f000f49ef20f6e8000478a18dcd80001af11e23c004de58e3c5508c79813408bb711026e97e37367d02909b576b82d4b015e85ccf800095, 0x7089cdc20007013d910b84001025e99fe0885acb4b800009a022044000b59e93de9bcb1c78ad57cc9dd840d90693f964aa104ccf9b03748dedf1f5c0a8a4861bebfb67c0012c2129a3024ff3d36fa002600f26f0cd55782b, 0x11c2380028111c238004e79b08d584390000f49ef211708001e93de5ab379f32775accf93c1540dce1256026714e16378349ef3999f0004f09f9c2cfb068ab2684c071400073aac5580007338570a000fabba70a0013c4f6, 0x9893f9c2bb6000fedf33de7a49dc3f86e7208b66c08e742c8c7f336746708de1796e2ec8001b12f25e40007e3786f00007e384708002632a4c99d18001cf1ed9b33600130c7f0fe00098ca9323646001f5bd541ee84001af, 0x9c4da8dd1bc244579ae3b53550b80027c3546a8000d8252ed5da8008ce740e80009cee41e6954846001e93b670b2b1dd3084f1005e4bcd0012e9dfaa5792002603bd77e000638db680ef4004c31b636c000314f8565dd000, 0x8de4f1ea8358db3967133e0014401ace08da002884f57af0b8003d27bcb5673cde58e3c5f327767d2d25cb847d886916bfb76508ce83d57d695e2a42e59d3da560269ee6e89135c2bccf8004de58f024ff40a4273390b4e1, 0x6e66ea400001b04a5d4ba900137cab9570009893014a2940004ad11902001662c79bd024ff40a44084deace199d3885ab9485e6e8b9922900001663ff800bf23a0007a4f796ace758f379f333e85d2ee69c099687f96b40a, 0x9012d25cb847e8fb10d22d76508ce83d57d7204ba2578127fa054e199d38a72922374cf80033e8e9001ffacc7a4f796ace758f379f3277588b59840d90693fa4042e59d20509378814f54ff4fd6e93ae2914a2e655e713a9, 0x3fe7f221ccf00139d1acd89bb2026a05b95a001e83dc4212a8001fb8550ad26487001021e91fb906001ea13c810f4a65c0d91b331f4cd799120028bd080c7e4288009b08d42533e900001e93de9bcb1c78ad57cc9de73b3e, 0x6121e554ad9b139e784cf4eb2b2684d72140025d03602aefa6b8001ccef9df0004f80540a800a489e93a4cf000f5110bd2811292644ca3f887a4ebe08001450483090721e554ad9b139e7827a97642a21ccf40b07c85000, 0x22c654ca8001a91f0829050000ecf541882e87e640008ce7a8f50004c8190320001ae0680d00088f1162324a88a001f03d4948885e9408991328fe10a91afa6404aa8527e485000214f5110bd2949322654af810879f0209, 0x2c2654062ec6a82868200097d315aa3540009f00c8190013f0dfb79754650b0ce49f80004a9943280003f1bf37e001bbba798f3ea7e0007745621d4fa001001ffacc0f0585764f30011a24f1612c20022f45d32b39000031, 0xa4600073d1aa340025f2c2584001e84063f1484000d48ce37a900008cf48e8a80091b23a888009f4b31ffc00a0cbaa1c872a12000d79160e41c8004007feb30ac071218baa830004c0988a294500031e60194a1b39221878, 0x55cab8004a255cab80021f96d2de3953900054a394720014b82449181324cfb52ca6e00018d2ca580004a84809000248492a534b8004938194a400521a4749cae52800124e935270012569352600125a13d26000b0a8d4c0, 0x2300003f02204400205d3da773017053f000b094753ba7a001ff88111ed9e9d800a7502e02a1f96f1d5f3d244f4820fb539a270267dc9d5434e8000c0a2744c005119234a10fcb78eaf9e9227aa6f4e4ae4fb55d4e8000e7, 0xa5d240ae40ba7ef9e9227a410abaa05139f71ca3553a0009e904220a273d669c096e47da02c112166d911b7ba80000601296f6dec0007e36c6d8000c0252dc9b90008171c53fd3f0444615d4c05c023c50c75a7e0003f118, 0x45688c91a855190fcb78eaf9e9227aa2751c003d0a429fe93d442b9516a300058503a8854500132ea1d440010008d5136e408aa180043d386a10001b6ad2a08008ce9826f91522a00288a3746d0e438945a134569053a, 0x3b00023349f1622c40013ca875300023628a8dde84067a7474fc515a4102e48c81a4e571612b298152c000e722c0c5592b2001289592a5310ac800236a9302ea500028a8de8aac278c09ea480023532db954800137e8ed1d, 0x28b4f441be278d482a68000e220d8abe2000f40a2ac2801522059c13820024754aa97002a65431631d4e09c10008de8abd37bef89e32142e3345f7c6243a760e0bc8382000463c8790000203c8790002349c1382002339d8, 0x8e7538001528e71cc004f5a994f6a780091c8daa74927195380052980d02cf4c94168e3000116062788f4800502354fa9994947a4c79f87a08d4c41e27187880023746cf9d3fc7106c706a7000383534e08009828d91bc39, 0x28a8dea3d4122b039e8406a4353a05c714ff49289aa1442319a091872409ea792b3ec55e98d50523538001af1235400041183288c0651688953c0027c9863186300046e8d9f3a7f8e2f4ca2c0ba2a4568e91878c09ea754f, 0xaab04eab55400089c0641faac0011021f839554004293ec18a8eac6257550004be58cb18002492907a0abd53000980a414800087e5b4b78e7548004927195440023728a8daa0d4e43f2de3abe7a489e950d399f753800236, 0xa133e91b4390e34eaa75119215448ac714ff55208c0521688c22d134411aa3a84500004c22d575a8114000c05a8b50002208d51c9dc2ccaae000733b87700013384508a0013e01302600288a7faa54b8ae4908e354eaa1f8, 0x28a8dde9d1d7bf455e7bdb41956000277604b7062d4e0011b00fadc5b8002364a3604c08005153c6f929d0008ce78cf180046e8da1c8719f451684d11a74456a7490aa2115f3d244f550289c6a5691c950cfb08a0011b945, 0x42a755e33c83847540046b3aa754003d37be831093f5abc0013b8b146f56478d5bab95740023728b456749719a2feeae0007b6fa9fad5a9a295e19d5b000f6df53f59a2962ad000ab0f9a8a943469476ac8004c050ca1800, 0xa0d44c78aa198031da8d5f0012fa62b516a20011bbd37be8d93bcf4aba1fe609d5a940011b9457a6755e7bd7a2b3d5e354a04e20e9da8e3aa002afd4aa940011b237a92f4defbdb41957c003df7a757a40a0c8e4f6df5515, 0x28b4268ad20a7553a38a7f0ff52ab1d52a77590ae40781e7e1674268535943154a000f90fc426853586b280050b4f6605640014261cc0ea4348d6715cabf58ab180085509c22561ac400124cbdac1584000c05a758000158, 0x54a46813b18ad20011bc3928a04c1a3bf4d559e9cb217a101a072213f15a2b151568256064320ad2000ae2b29893f9a0d6800098ca93216420025d03602aee2b38009f758eb300018c2c5a0d630001153ba3746d0e438cfa, 0x9fe389454ef5991ba3687350550813ad245eb656d04f5b800368724562b680098359eb5a8ead800040d6aad75ac000c71b6e46b58007fe2058a56a00004c1a3bf4d559ca2a37ab30e6b4a7f7a0f91a6cb7a2a56064359, 0xae4000a2a77acc8dd1b43981cf4290ace8e29feb74072b948d6156fae33048bd6e0008dd1b43928b5c2ac014ae20006b81402800134014028002900c86835c0003d058500260513592a84e855f167566b78001a8980598b3, 0xe33e8a2d0908a9dea556eae611400573ae95d53c27e69b5cc00566aeaa86ba800acc0d009d72aea002600c7568ba847d7400159a38a7fae404d50d7398031e9daeaae600150cc06f028447c72ae6001a09179835b69e827, 0xae89ea89aa18d53ec633412315b69db6704ea388d5730008d9ee2377cef40a2d15a414ea88a7aa954bab720ea940021a4310ca6492a953adc000601532a6001e815c0b8ab88c4fba77592a50004c92f82e05c0008dd1b439, 0x3042104200103a05d10a940011ba368721c67d145a12115352097a0f9d05d4aae75dd3c27e69a114002779f559904aa198031d5a0dca2682ebad7611e1c975577000f91f3a34aec00104a6b4173428ecc09f6a86ba800]
private def sub_c_0_2 : List Nat := [0x9a605a62515680bf2bcc058d4105540ea827071b24e8af0001dd0715d55e40015ca480d0a2a37a3b0e66251580a106bc5780002048d28e5821c441948ae643d8d8ea17112abc0009863a8750000fc47eb98001b04a5cf39e, 0x7cf456903e2af502ea940c2b94ed472e002c1387a579512add91077af6000d79160ee1dc000e756eadc004a256eadc0047c1e83d0002377a724288539a975e80011a10323a484927194a692013068570a2a37af0f4e8ec39, 0xa410e438cfa28b426a9490afb1d44793a5c031ebf0009eb501e9d7d0009a81a013ace8dca2a36a2349011490a5cf9de995c4ff3d40b557aad07a09c220847e10022358d099cf12baf15eebe0009828d8a2a37a3af4defc39, 0x1b0c05808004f737d3726e000988991320012fa82d050001151b237a2b52abe511a410e438cfa28b5f9f3a08aff242974052b8170fb2ae2310267dd3b02c4eac00007b94e5074fbadcab8ae57f0001151b237a2b52abe511, 0x82908914d81000825f3a0b7b8f425b20e02b5b8ae05c55d6048c0c69f68429f454336e91ba95e748000601296eadd4000d8252e91d20000634fa9f000416825e850555c460990c69f74ed3730113b6040047a13a274001b0, 0x46f3ea630458721c684d15a415293bbe479f53a388350481fdb3d4a0001f8120240008d91b845a2b52a901459f531a84d11af95fac03e774924297405afb558fb5818270a6352bda94002c0c1383901e74516b02000fdd0c, 0xf425b815686469ca027a0b60c8c4fba7d60c0050555c460644c168760c0004546c8dca2d09a235fabe54a22b3ea63554aa5602481f880b5f608c758331aa895820012420c580001039e84f5a211d6a8836afc0011b145, 0x144d472941e33043fd82001039e842e4135f80054a46c5151bcfa98c1161c871a134448ad7eae95f2c13e7b072429757d0b955ac241e8270160c9fba2ec86354fb8e55f400511a5d240fb12b853024abd359eb04eab584, 0x6835e4004fa0e35d13bd66a131c504d5285cc85e9cd3af2c500991768360800071a0c561100a1af257207c2ea263c550cc018ebaabc8000e34193bd8285d34e07d846e43c660d85af35e4000c7598c52c28000fe45d45d84, 0x7c95e53520bb0d622c4c0fb0257269d84628114002367c8f72bb4f585d60505d86b120001b01568761c8d0277296200050555c45c644c168761c002107df3450cbf9b0c0027d071ae89deb35096432ea69d796280d009917, 0x47064a1423d65ae3470d4a00130c708e1000354708e100098ca932d65a00246be57b2f91ec1e39b087e5b4b78dd0dc0043786d0e11ac360003523e1002000011b14546f0e684cfa0e21166354aafa9deb357eae9609f3bdc, 0x20000d898a314001ecc8d7cb3c1f3437414f6de7bd3a948aa0b20d7de8cd0b22f7dcff5268108aa8e10122483515e2224a435020080007b3235f2cf09b078df3437414f6de7bd3201056102264491120b20d7defe119bee, 0x1cead55a80093e4f49e80097cb16a50004c81a8350004d01a835000414f65e9a49473055f7a33484911f73fd49a86a2ac574049100048d7cd0dd053db7caf65e99003c7362780109ab022141e84733adfc18a422cb5c68e1, 0x7b6f3df2bd97a70da031f98110a12213d7deff906a55435059f722a49d0561024140515c9e80080c911eccba7a68cdf73fd47086a0aa2a49b05a65cce42d15d0106aa9516c9e8bd584ad41c4ac5684f4000c11aa0e01c000, 0x79400233a604c537e91522000f665bcb643e829e9a447de8cdf73fd47085e0aa2a49b0590b45540541e2bc4448a9100011606341e838007b2f4d06a5582cfb91524e467055ff24148c85e2bc554b69100001091af9a1ba0a, 0x412811fe4574be910003ee48f15d29bde4127ed023fc8271590b93d000f4c8043691af6601bcf7b6f9a1bcb04140409ea1f96d2de041f984c911249e8a4446a604cb795280da1580e2dc981154020001379b4368000463ca, 0x8510ca1823b48e0009ec2884c92c9e800020f4d24c1527af6e1943091c9592ba4441efbde940d4848264844b7f885c9e8008e0fbd19a440008a91cbef466909f724d27b0211021f844911ef25341f15dee2184031549e800, 0x4d482613c287a7055eca55806fba2023348cd9a2b8330d665967c3700030167acf0001b567acf000254cb1960006c4cb1960009a13386b0d60010825782d0c9274030012de5b2447dcff03299242e54e2cb66066f6400426, 0x81b021e9bd941a95601c167dc8a928c1548291a2ac5742e8122b3d900087e5bcb68eafbd223d97f88a90cc167b20009e8107a70161442649491eaabd2412f91ee48e9210dd1541641afbd222197f891c004b796c042aabd2, 0xafa001e940d413241f248eaf2001edc3286123907c9081b1580024727a041e9a1f96d2dde940881b1d4fdbe47b925a4749192af66192577de9121bbfc82a865154167b200119bee7f88f917c087b883e1b80002087de926a, 0x5027d4e79f32e465cccb8648e000083d327a91decc56af2882c14167b88a904c15842f791c57d402fb919a417df1552a2188ae4f4003d344083e0b3de45505610a38afa811f72444829462ac574316080024e470fbdf7233, 0x119cf89f1000a04f89f10012f9602c0001289602c00009903606c0009a03606c000980cc198000880083d3412f99ef48e921014fbc1645480101c158428e1f72334831550c3d98ae9512944eb040008b03148ef64000d5, 0x80b031351f7aab058fda2a40081a0ac2147018a5ebee48315d0c06c8c1155601f132a2fca0b8e561416768f00aaaa82a8001a83c0780001ceac158000944ac1580002a4e39c70003eae39c700093e504a08008cd27c5f8bf, 0x4d67ecfebe48051283647d2831f88d4c08fed6a501341005603890c5e4d344f0c65b21540049c9422784f00093f2849a134000231e235a00137dad14100119e8186c0004f4083d386d15abca20b04f91ee48e33083e483de, 0x1ca78218c4b302b58728004c730ca90313026040018130ccc1930ee302002339e03c00006a4671ca39400221441081e20007b0f4cfd19827b05a65cce2824f40022a4070809e800020f4c8043627a1550fcb696ef4a04475, 0x5ac500002602805000044092c780004df6c6618004cb99c84d333ef43885a2b9810001560340b020f6238a097cc4f5ef3d291d241089f84fef4e0b44499733909a01282fbde21184668710b35a7dd188dd1bb4a6dd5e4192, 0x1ae0600c0004d00600c0000ab02c083d8412f49ef4068e2f989e8e57a68aa1025b30323a484ba4fe5020011aa26d6811140001081009f182a825e940b7cd23a484ba923018fc4364cc61a201e02812f4314955855801c506, 0xa353006d9810aa0026fb6230200104a7f8e2b58ac10ca0ce14098c6a26a86672b4280000080557b1018fc40b412f9a4749092349a3893d7a52e9ef27f7a64021b0e54550812d98128036e8d018070b59c2d0602744c72800, 0x4b0fbe271f7aaa8f675cec9da500004368e29fd04b087a4f98ac10ca0d3624738502631872c908184f4004ba54236d5a0e5000041e990086c155ec4068171c5049f87a4f9a474909232e89ed261cb354f5428290924a0038, 0x3d0d89e0c3271b2b01e2cb28000133c6b0780f00020f660fd9ee22f4b0fbdb100022c0c4f1330000fadd0a0f91b2a4f11e20000c48b18f31e000fdceb9d93b59300043f5560da493c00026c1e37bc365079687d6fd917a2d, 0x4990a2258004d47ed9342831e5aa7fcbd21e628f44487821cc0c070592b2c25bc80008cd17bfc6c4000080553c64f60147d8fcf61e990079f03602a2043f0326c1404d4780fdb2631e5aa7fcbd82b1211547f82d088c49f7, 0x6bc8b0790f20006a0fc1f8002618b91720023d098130000d829552a000d829b5360013014db04002339efa06000081400aa78c9ebd843f242472207a640225d5582d23d9322a8512f60ac9500087e4848e7b6f220d9e0, 0x17225c4d442172000d789a134000d789712e002b03ff5370da8340082d3425b41c8182e5ef20f7b8facf197a45e8b50c3081b31967d8fd7462e4004661fa3f4001162f45e80009d1309b85ccec9883f275aaaaa01e6210b9, 0x3df174b150d14c1e1698256f49f48fa935902a848cea69037865b2c122002c540213225a1ec3d0012704b09600025c4d442b14002003ff598f7d091777bd0c904a6a49c1960115350d6200012bac0ffd4dc8d4f5490fb295, 0x4b4f120b40a45237969c1c0a60961037a23eb229ab8906b03066a043f0f79079e24a4951ee22f45b138128004c83010f852840b4d108de0009f018a644de4a46007e97d1e8d7c671a85493180c1ba969e250e82d02914c38, 0x147071b78df55418c0bc90967239023e604a00018a7c8184e8ac81755005c004674c09926f94d4527bd2d00c0a414e0ac206c60d466bcf4087d9003de7a683d2a3ef466fba2c23845f0c0290004c89bc948c00fd2f818916, 0x134c8e0945d96c28e0e0171d405c000dd13225a2f44a04b0f0290534dc0940026229214c0047a156148004674c12f88b0310fc9be3d4c31ba0312d45d78943a0b40a3de8a61c09129a095663ff80014962ac35205f48f888, 0x7a508504cb67b02e4004157a67d85580091a244063d28107ee2222381b2050f510ac02440048d1ba8867ad0e82d582c1200598ffe00481536b0d480b9b104000ba9560204c48800a1d0da833ff5983761e8258049fd04897, 0x1720020b200b04374488ab4690d8804153ed23647560598ffe00506536b0d480b91bc37d3fb2318cc040b8971352420921f02e001ef3d880483d433dc1b278c6f80082d60ab03ff800a4161a9b4129aa0129504a3780000c, 0x91b23a0b58240005c6fa097b15f6194377df00d2c3f602e0021b3d27bd2ea69c1c9210321080541e37d983f67b88bd2c3ef1be000fc2011735cc6f2cca0c37d6b0cb070aa06f800252361d60df00030094b7a1bc0025f2c8, 0x3764689182a2acfb23402e47c0b80023e031e940881a7ee65cce8885248f800062e58a480086c3751013c788f6100c5e23e999134ce81647c0020988837cfc17e80cb58f191f0003016b8df000374488ab2008d20a9f6, 0x1e03c000dd82a05deda387dc905e9a337ccf3e1b2774129a88fbe47b0fe5fb4163c700d22582a0689935a068ba24450a1f8380960011a1bd5cc5ca434751380b80082d6086ec154cc0d561a8a536a40128250000c687891, 0x408e38488dd02e002618e31ba0013195265c24400095304094000100aa78c9ebd843f2566c4073f70a21b506281242473db440f4e0b22a44d05610c5d97a1891c2042fd581f74d306a905fca188af40c0bb6c01e05c0007e, 0x1009e99007f2ff035996483055150251c61a0350578b847d558ed0d60013195265647c002680ae15c000c01c638c0006d5b038c000100aa78c9ebd87a70d91021f92a5626c4073f70a00ba493d1055e0a2a04a32e7fc22, 0x29afbca0a6b2b200018d0a29a000080178107ed353d30aa78c9eb62280f621b15821941a6c40784f49a5bc91568efa470157b61ad0b94d82a9325e862471581fb51441d138358004540962d2041c6534002632a530e9a0e3, 0x1ca31a7db850aa000083e64f5236471e392103202cd83ec3660490002e000080553c64f5ec14002ef49f321f91d240080007a6154081e327ad88a03d802f020fd86b9705640b8002b306cac80082701e0424c83932e67514, 0x104bd4c1000544ab18a81856846cb100093f1a48d91b0009889692d0006be3d0aa154000fb1fc850500004cd8130a0fb06b00078c084367a4f9a46a7aa484f40ba1f9741546cb081902d67daac1b6ad00b8007a456086506, 0x2aef8cb354350490920004c645818a323de0009ec3680b0a2489fba4d102784a944935455416997338c14ba048055df1966a86a0921e200127e3492424800262c7b75a6a0000d7350658004d04e04b4b14fb702da1ff91b, 0x514c59cb461964900049f8d044889000a26a55ffa320011a4df1be0011f0778ef00106a68270256588c0cfba63541c0a8f7fe7bc002644c52f8248490010549ec368110365c1fb92306a6ad2615505a221ef99c890c1024, 0x18d3ec77cd04e0e48df1e2102a397505718ea9c2b8006cec686d9e20005020a9ff40b17035a7a91c4f657a0b86c7889221f97553024cd03de9b93812b1b6275564fb1deda08d88237c8ca672e07fe20564b1a0ae060892c3, 0x86c4303895879e9de57a1f9744918127e18c394f78004162004e86e4dd5202492400078c9e8170210da4706b2005020aa2a40a7fe2e1242fc5603890ca0d3602bc0881a7ee48d260ae000ffa058b89ea57a0b43f2e872d4c, 0x3f6401154494cd3ed6e08013a2604ca6e2646813e86e340002a434a18e05550a7d00068064aed488528d00003f87ee24c362181c4ac277ac6b704e8981329b89934134032576a44294998001b01b0c49220001ae680d0000, 0x5ce998002784e02c4b11620012be669fc9aa4020ac1a4542aa0b4cb99c608c10003053413c182001022374cd1b6402501ef00015c0b9e30207be044cd3f9055152053411722f80c3400021b10c0e2561e7a7795e82e669fc, 0x27a0400bcaf4170d8d01ef43f2e89218285099a04cbd0c4926b04cb99d342702784e02c45b91b62a490000d44c02dc5b8002009986dcce558a954a8c69f62c40c081682c608da6600058a6811a980da9562a523620863018, 0x5582c4f20002c52e825bbe596060f20009a0588b1000249001ffacc5f815d3ba867b6f3cba4b686d418f193d02005e57ccd813022144eb4712e8c14d071a2c508aac8a636c794e06442dcd00008d6790c10000aef3d3b9e3, 0x340400f21743df2ea8996299c588000c702aab2680b134000080400235302659ef6312e88d882a26a953c1540dc061739240000400bcaf3c70d89e8574eef3ded924598ffe0050696c5d1431a02007902b8003c80d46dcd0, 0x5560000bc363c604105caf0af01246bcf7b6f966c4f024858a581004f05513ecba02a7bd733ff3de0021b28a7fe205330db6d446c412b45160613e80086ca958c018104c09330003405893c1543c8588004be98ad2cf2000, 0x996b142b80099c836703f82368465394c9cb148cdac50015820b3ff53689aa84123de0002bc8d7cb3c26c3db79e0400ba0b8092bcf1c3624858a581ef5570225d23241afe1f7a1194e8cd17c4c0ca648a99620007f0fcc1a, 0x838d95930b72c4000b14d306b3967011b2c4002484b32c5072b01c8598ffcba2867065880022099d342702784e02c45b91b62a5880001002e82cf1c360af235f2bcf7b73627816299b0260442897a1891c2499753acc11ef, 0x7b678cc12c579112cf541380f2a5640000ae0400ba0b7b52424741691e8aa1441597ab140032764c3820e18200119c6a0e01c00002b81002f2bcf1c3699b02435c088512f4312494eef3dedceb9208e0c14b327a58a65935, 0x104b2170005142b200005702005d05c002c4402604a0278f68f1ac85af3ad931fc836b200005702005d05c002c4402604a0278f6a4848e7b678d62bc889706e6acbd850b5c0005702005d05c002c4402604a0278f6a4848e, 0xae040f18172c4401640cd9212ce473db5aec99e42c55ae0020dc1c3f8926142d70012bd05c3619af3e06c054f45020db2631f3fc87c1a890880508735f81c063d135c134c4131819a000b11000af0da0011a9812818c13c, 0x5ae860c2c5709eb3d3c27e0dcb9c0b8004ce13c2780022c614c28007f316120ad70008cd17bf9485059152268b0b200020d7de8bd0b3f92c40002b81002e82cf1962200b2066c909672389ebdb5ae835f7a2f42cfe466800, 0x86c8256b3d22b01c42ac90817014509f6275024639005c0334003e67c88242b8000210d8f18174172bc2b8cd2b01c4865069b0f4607c0c80e4f6481fb91d022142777b6589643ef47305962a2a44c93a0ac2184018902560, 0x3fe8a9645799712da5b9582180955a3be23e05477aa119a0002bc8e43e8824845683707a0b4058187ecf42397de90a2ba188ab4e0cab8e9fef05629a75900013e1a734e000732c558a000fabc358a000080170af4913d48e, 0x248b5d3ea8a0eaffc40a326d53396c0004ee9e16bad70010d9380b162ab70412d700033646be602ef92584b379f2413b81086d02266aab2012e0ac071604b7062ac800005c084360ae9ea9220819af41ee3740d65020aa05, 0x59000257ac980caacb2c285a0ddc1412400005c0843619b23659be54eef3df33e492082e57cb059087e5d40e200b616e54e18a2c5dd27d2483340001719b2ce46bcf920b210fc0e2012e9f33e496004257a0b4ef0d841071, 0x56c001f24b05aef3c2bcb39209de3ec7e7b72be1b2dc5163148dad89740900a84b810a58fe1f95571225b47f63027a602e652c002584af528ffc40b185933006d92443f020fe1f959109a245312ceb416c0004c49bc46533, 0x86cb5d4b08255aaae0421fa35301453ff102490920009612bcfe1f955709a244b6592a94aa16798031d732d01020a1bbaab0011f63f4af9740901a84b8107f0fcaab84d1225b47f6303ca602ad5903a698ab655a00073ab6, 0x55cf410fa2092115a0dc1e82d014fd8ea472fbd21457431154ca89131463ca9ab60bcaac002097a0a590fc90818a580040881b5e4fdc91a4ca58004367c815e583e5070490ac071a9c490003cf0af2ce483e4960f6d3bcaf, 0x7b315d29a5289a490000cda4005c0820b95e49246c8e4f41aca020982af41029ff454a581c2ae18d3ec77aab811036bc9fb96d2dd6c025593280120159814f9a027004a0008faad98077a20444a44b6000152716ab400209, 0xa4c040003e691af79e943643f2e908bd081746aa647118e36d6110c236b25918c6680461c89ba6e65d0b9c50280000080257cc82246c8e7bcf480bc90817015ba2208ac7d9ee4158127fd1541e82c8051cbef46690a2aa5f, 0x9fe50000010468f4d045244f5235ef5152870e6073747b90cd6b2580ce560a99922c113c921102480025f4c56ac490002640ce19c002680ce19c0001002e336900257a4f9a46c8e4f54910412443e501e84068160e0fc491, 0x208d204bd3a2a50e46c8e4f5491041f624850129cbaa993806da5f9b01561d124000b59842ac9f697c0049081f6020b9e94a600092010469025e99f64f5236473d2a2a87d1049081f60208cd8a1c3658424c9fc72275bc1, 0x2809e13fa7e0dc5adea8ad068111c28c89c2562764eb1c07bc568000cf2ea6813b26c9b9460ad15a0023d0ad15a0013113626c0013113b276001e94ba0aab586cb081913ec1a2ac1b6ad0a00000aa5601a01370a154003d2, 0x7a52e93bc09a1d05913420824970f4c4a28094cad90e2ce1d06cb080e13fa7d8341caaac001af22c1d03a00082c89a095603deffe75a9b15494c000640c5104a00007a4f7908cba0208d2071244ef025e9d152870ea1a23e, 0x81c4913bbd2812f4e8a9439742b66c2d67ab385559fe9aa92482c475b13b27f38a610c4a7d834800ab2700db15a00184513068c48003d22b6438b38731b2c20384fe9f60d072ad8000040a1a34a2a492070ad9b0b59eace1, 0x20a9327632b0004913b810469025e9d1528703856c0f9b0b59eace15573552490588ecad8427e2d6e16764fe15a0026aad82b659c6ccfe7827a8e44a9826cac004d59d67a8e44a9826b600041c82c7a51341255600008234, 0x6607f9bebef3d852db2b2c000dd28aad67b8f49103deaab43a0b1c844ccc275cbd31f0fd9800047c8f52544d87e905980006e94556b3dc7d68b5e92207bcc213f16b70b3f995d55a1d059134ee47c8f52544d87e90596000, 0x47ce140999d782cc2aad0e82c7e01db4b6aafaa68a0387f2f6b9d601bd34c568003248e0a9c3f406d54004be98ad55a58000ce960ff37d2a6fa8c933000035cce99d000dd1ef3d2a2a8d0a1ad67b8fcdf5a2f4308b5fdb2c, 0x7f0fb10d21f81cf7516cd84ee4f270ce074275ce83082a8e15961aa6580007332c658000fabbc6580006a9d73ae001132078408f8001247bcf4808234812f4e8a94315add10fa2081ecb26c3ba872f7219d068e29fd2c067, 0x82c89a102052811065ed604a73628343a4a60025d21f95e2765826e9a04ed1f00098036e701240000411a4097a7454a1bd27bc49056cb443e846073f49d2fe11f32c3fd058568007a4f78920ad96884408143469455fa4e9, 0x96034877b3017b1f96d43e7fe2063faa13502793c154342ba182305296d54001b01b0c15828008d928d8230400127a509a13420003f5196600023e0d71a43480022344d075960000208d056ccd81087e074ba812f4e8ad0e, 0x8fb1f9538ef5b4a84aa16b1be18a23c7f13cd5a74bf8530c140db620009f00d81b0003040d81b0006c14c2980001b54c298000fd16f30419ed58004c34f833c678008d807d6f2de0012bd05c2083a7fc342777aaad6a547d, 0x354e99d300130d3e0d11a20020bcbc0c4df40047c1d63ac003ff4ef1f63f2a14f05acb72ba0a837c314478fe279ab4e97f0a618281b6c60008b16e2dc00257a0b3287fc342777aa82658362598ffd8028318ad8800277, 0x32b1129a98f9d6e2c00116300600000b11b70225d2a71db17a1f224a703461d3dd42274dc5b8b0011f63f47f717400c4ac571a71cac3417160023ec7e8fec65c71b238671de2b8b000a04e39c70011a4e19c30011a4d91b2, 0x9863b8770006d0e4a6c158874d8c004475c21cea84eb9b01ca1d2942b0099c92940010210fcba1b6d8a57a0b4eef5504cb0404d8d41a8a162d880040897436c4821f7aa9ddff8816c63ac58aba0a8099beb8b6c6001c5980, 0x8d2714e28008cc404808009b01ca1d2e72b0df4000eb162a99453ff6c40006dc0897487e57b6291a9e8fb20909305e682ac4dc9c0634fb1d62754a3ff102d8c131bf593360c043a3c45607745f88818e9aab1782068f1000, 0xea0000823415b3360421f81d2e9e9caf813454a1a53279386700db658d54f14113ed2f4312777ab1f6582028fc2422e3625b4ffc40aa154c9e15d0266fb3adbbced8944663f901365208e19c5208cd0e28008cc41082000, 0xa00e5e7f0c8874240000ad4132cc0823499b024e2a4988e9de3ec7e8fe4160421f81d2e9e9caf417454a196b9d67aa0bc129793857c49144c808b703b52a8924a14012227a2fc9b9303b5ab499934240003d30ea241194e1, 0x8fd1fc82c0897487de9caf417454a1875120f56684e18004689a23252a5ac4f3195d06c8d0b9e0ea0013b8104682b666c0938a92623c0843f03a5d3d395e82e8a9436fa2411913c9c2ae94541704cffc409ea6e2c62759b2, 0x81d2e9e9caf417236a6209092ab1370c69f6275b1a3204d3860b9ea528ffd64cd8874561e095b034a984800002050d1a5152482b666c0897487de9caf4168f83ac8d4f553104cd00ea0000823415b336049c549311d3bc7d, 0x11c53fa0927a240480007a4f7908c3a8682412c51586a240003080aa240000104682b666c087a72be8a94343f2e8920754f02413b8b1558a86583ff5061d4000ad0ea9c13c0102868d28a92499b024e2a4988e4160421f, 0x87541886115a82240a015b2dc9a90faa1811598fdc028547f0b700008b360f1d2e1213ea1d10ca834183a95b4d4ab289d6644300a041fb3f90a8b700015af49ef2129b078e972110ab0d21b2342b60013c27e4f4a0173940, 0x38a0008f57323c0001891e23c0013e19c338001c83d287503d10c103c6c21c29582dc000f1cd80e411688d2e0ea5b91a15a86c4f652506219504a015b4d544d50a0bacd008ad80012a35cad15a00136288d2e3c61c822cfa, 0x2dc000228729b078e7d43aa0c430ada77acc789e93de15a155094344ac19a2916e542abc7916e0000d00996e2dc001320660cc000608660cc00238a091205ba038133387e150cc018f5d175350102478e29e20013163dbab, 0x4ee5b91a15a2010d9f30cd27a78a524f4a9c4313506eacc8f8ad800a269ad05bdf201538402a198231d5a4d05d423d1f00079e336409e200056d3bcd80e53ea1d10c2dc9e13f06e5ce5b8004d88744328315b3c65b935577, 0x3ca4b4002813ca794000452b70e68310c9f53191f3d27bc2b52996e4431c54a385026d54002c7872432afa94000f41ee3744a60028ad2002001e52038a465b935209a26f9d05a3e000f49ef3744250ccb700008a1c8f195b, 0xa2a78c1c00747c01c0052e43e8fa90a3e00087e93c918168d26f42b3ca8f8003d080c7e8f28002b61167d439a0c1c4864c647cd5535209aeef41f3bdc22b5d289aa14411a9084fb18d59a043be7e4d04fe1a125b0a5dc957, 0xa23292633550aa9a904d137a082eba4025435982a80021931838d064a615638c9070b544098c6ae8a842a8000212902bd116aa9a9ab513330d5400209a2a78d4b505070d5800057a2294c03c71a474fe9cc906aa001ef3d2, 0x480d636c0f9cb3066c0264e1415b100080f03cfdcf5810d580015b469456472099f535e974909253624a3d0872f9c5a1fb81141aa03550000967ad1081a56c003d215b3d49680008a56c96a342b44021b0570214183890c, 0x2868d28aa779f559a6bb569b0f41ee57698c82db158672c114002097aa9dcadd152868d27d5669af425c5cf514303de9cd84170e5b20711009c1782da980e58003729a7020fdc13838d91b20008107ee09c1c6c8e2c00510, 0x5f49e0aa06e5cebe8004afa1336039513542884628b1810df4fe09d1310a9372fa0a6be8004df5f4be80020a416fa02ab550012365a5769e0155ea8550012365a0753c736278a0c7e8fce540550001142a92d4d4824adb55, 0x872515e840e59d0bab795c7cabe1eebd7422fd6ae1e582d43901c1d756000a2c8d9689de8ad20a74f96a715c0dd2c047523a72e58002782a81b973b6200011646cb44ee1ca6c1e346cf75f28752868d27d3e89af505c2355, 0xab744c4755c59d53a70d2078600246cb4a72eb0e80f17c8eb5de00091b2d10fbd75f12d9ee20e7d885d183ad75a001fcbd76423dd9b3a33846f0c237175a000d8984308002618f71ee00246804002741d600091b2d11ba36, 0x43ef5de18245f05729ccb646e8d9edbe409674165bc532537219bf841cf20002c94ee8dca2a36ab6dcaae11779e12d65abc222f140026d3624448880091b2d1d5a1f7aebe0ae53996c9dd1ba36872515649580e3611de002, 0x86cc0838bc30012365a27746e8da1c94575687e5b5397aebe0ae3c385c091e41580e3611de37200556e7088eab9482a73ab0012365a3ab43ef5de182485cbe0ae5397592d91b9457914567092478ac8478bc80012365a3ab, 0x7b4001dd0715cef680048d4eeeb2acd5d22ec51ec800756e591bc3928b2365a2777babe1f43d7028845fad5c1e2742b93d100103a7d50991a9ddf2bcf7b73d0ae3df5840508d135786d944707f3a2d9de40008d6744e8800, 0x28a8de1cc0366cf40471d502959d6115c04ef96b6d153aa00246a770fe1ba5a21f96f2da9cb2111cf91ee51541cad1f615819085c7bb157f2cd8e13360012be585768060017d23787211646a77aba2c4473da7e4000863da, 0x43f4e59088e18a2c5e8bc80013e9e1943870f44000457572365a2379f45157d4390e2e5aa0d094eef21e895c584469ec8147e47558a43822ef200037d86f0e61c0002b01c573c37000df486b7d0012353b87f0dd3065a236, 0x46c8de1c9457b2efe00d70ad1469f2af804f5756d338102f64000e78f6ce19c00046c9dd3c0b122ef65ec8009825151bac287209eb6d15a40c09f13d9000b71810c860400022c8d9688de7d1455f50e438b96a834253bbc8, 0x4f400a0f169aeb59b3c80012365a4b696e87deca3646f0e4a2a774f02c48bb217e4f89813ad3a156eae3ad001480642b47e40011b23787251646cb4acef650fcb796d4e5ebbb84f0be063d702b8f6952bd90012365a567, 0x46e8da1c94581d01910a1e93a7e60a2024530740645f96aa861f0c516256038ae787c00164aa10ac3b55ac3e0012365a23728a8d9e83dc33ef910720ba2b0f21e80091afd1fc4e98780017d2378733e8a284591aeade419f, 0x51cb78c20860ec20db9c9500030094b766ec0006a47c20c41800081ad4dca4ec4b0009dd1ba368725165820a4650fa5bcb6897134ac071568a84628b15cf0f8002c96d409e2680023539a700b193aa86258004152c119277, 0x12e12c4b80004192ac515bc1d84331697000246a7728a8d93c0b192b305614a70012365a4b68972de4aca792a00260a3646f0e4a2a8e5b4f89f94a70012365a4b69825150621e7b6fa9fa3729a28b0de20e102419bb44f, 0x12f8a31460012365a20e7d8fe1182577db4000004591b4569d3c311cf200004591a9dca2a379f4bea1c8716c52d1cb5417910f61f20a9612bc11bdf7d0f4cae4a75ce3167fb960013aab54ff0013d25c2da9a2831f54ea, 0x46d03a035103f2f3e0a419a2a80914c1d01954e0b44493aaf65ad0f00011646cb472c0565d0364ee5151bcfa5f50e438b62a130b9d5c727a6051e4541686c86850f179000246cb4974f5d7c15c85d03a8055b0964d4a350a, 0x7cce11672c75294540a43c70a7414a0005f411646cb44ee5151bcfa8721c5b139606d2e80abc887a82a5850fa28d0e1e11a098839ca43304e5189093489f3a4c91536ea08dcb00018213026000a2b482a75140012c11b945, 0x960f454a00008b2365a4fa5f50e486071528f22a0b966aa9ddb15060eaf4550caf046f7e7fbd100011646a7718a2c5e8bd1000f41ee20ea280029d514960f200004591a9dd7d4392193e838b62968e583abd27bc94c9696e, 0x6ee1166390b21b3e9553a96af2746e1dc68a618692fa00031e7e019035411bc9bf6ee11663cfa812ea64ea9400011646afa72ca511a15a2010d9f23e60e32c2a7045000e597d04591b2d27d4390e24314a3557910f28a4d7]
private def sub_c_0_3 : List Nat := [0x9c4098b0b45550b420b9a832af44b4d0ea40d5cdc1a80007a925b6b7900da10bd10013d6884197900018c8c798042cca50d550dde723969c41e0b0aec11ed155a1dc68a000640ca9fd0e9cb00052831e7e0cb9806fd9800f, 0x3b8a9da2b481a4348004dfa4ad14000cb9f8a51bc9bf01eddd6904598e05a7d4095f44154a000252361d82fa00032e7e10b328ddc132d002a05a0ac2120a6540650e788a500041180b30063cfc196a517d379216651bbce4, 0x5def39da5036900eea8417767554cac198861906900098b1edd9bb300036094bb4768000659051c1055d80163b8a95a339679c000463b0760000203ce7600018c8cb9f8de4dfb3001eddc22cc721b3e97d1051c1024ab816, 0xa9d9c80f7a2000638db72af380041188b436724f30f0584218d2102468d429001e0f9cca9400046a868813293903c1615d80540b4d3842030d4000823016229a863232c5c4fc52834885994a1adde721bf9c40983c161, 0x52904602c457fe204508d282e438c7c18974f39e88d0672d21ccb306720025d10e1a2f109e33912610d9c80035e24c4980050224c4980027ccc0ee5386bf1786d8bd672ce400031a3e344000d01a3178680008cd278680d0, 0xa4a00208c457a21ce7e51fa440028fb306dec745e8dd8bd47c0050452146449d038baf12a508763a3750fc22a3e0024e46910e21c0036f71c2228c8008f49bc4408800003c1f36fa080020011a1a53f0002e161431de8800, 0x18e36de73441022e2913ce0010621098fa70969c75250001900d41180b11664105528ce5e8d220e734de44ba9f834a10acca4a2458ea5a37ecc04445d74ebb1cb1a634ec6e1d8451100024f1a634c000680dd755465982ec, 0x442f1110417a4af3a5d445a442e29a474a094fd43a8700024c5738ea7e000d7c7a15c2b80041782301553854a09498c781c8894ce15ab272d311a33c15f44769a00080b04511d330009f00e01c00003c1f399a4c0025d445, 0x974a1c6852667210de753452034840a870011d29fbff5214d000330b04df9e70001804a5bf37e0001cd22043b0410c0009315cb159c80080b0468713c528885e222082f495e74ba88aa1dffb39a682e14380080b0468713c, 0x44105c2300080a09a089bf329390b0878a1a42e228cb170ed17b533a065a5a403baa105dd9d5532b0662186476600208c1901819261443a68001ff8811a5498002340eb0391b29400101608d0e44105c9e3c44431154a525, 0x9e66a03c11a102a402a2d0a6803cb0d0e08c5be99bb444206a0a84600101608d0e35046a868813293903c1615d831e7990b37e099d9ae15a14d110c1508c0682300080b046871949c85843c50d216ed299d0308ce660cd50, 0x37e000874745290acdfce204cb091245e889608a48db564e59768a4086bd8b08d0102c68d400082301622d26614f45660b81a4119e72f6351388132f55842902300035e29052000856be8b7bba3500020899480a42e7250d, 0x6c06c30f61e002872204424fac14444490384405b50e0011013c5842200006403504602c4511143910a207884f20ba870775420c4ba5290ac23474350be9cb3ba958a94638db11452440c44a706fcc333008c000463cb, 0x16e5640e61e291da00031ea521581a1084783839976736273a246d51786dab2768e5977b0f148ecc001611a0a9d8d00f768002073d098e59564b71040ecc0029406e16e5605481d39587a241b62922f0432c234153b99, 0xe019208c05a1c885103c427905cc7c18974a50d442b50eecc40b0a5ec31dda2b2796e5a62346782c3c5a8b614f0e5370a87660023d0a8150002618b616c000c7c2b23c1c159396988c3c5240e7a131cb29c7592da0103cb, 0x4435003c8790001e62e87810e345b0b7bb041e400079126d85985826f61e40013b1449baa00008f4288510008401e449b391a0f2d9800f6c2a9e603cb000d21b08db1a0c695380f6c20018d1bf1b6f2c0001a88a1184211e, 0x88a1184211e0e019208bb3990415e888114305cc7c189741e5e5d5fadf302b93b300031c6db44ae400153b1a01f5bc000d0abebbe2e8bdabe000682ef17b17a9c25a58b57c0050d6c2bbde58009c8585b080097428440bcb, 0x34054d90140000700d904464068009741c208c05ae41e6b78ae2342b80021f974ca6b7aa720a2042a03ea1ce39e20ae5ec4f97aac28ee1c853ceb15c0003841180a342afb390f2f11e8d0e20a1e4004c0ae55c80001a, 0x16a2d80526e376034820a863e0381c81c8bd11101be09bcf8cea42d33cee43d039001278d707a000e6c1c9d73b01e901cde348ff9ef26a072000d81a434800036a993480006c12976e1e80049c8d01e80700093d284d200d, 0x7a022263a0316cf826f26e3a89445438d7850b0af03900130c7d07a00101608a1f82e0683204623d114423b315c7aa873c40772e910a94856a1c9e0706535bd5388101e1501f30a5ecac8c3396988c3c5240e7a02204d1c7, 0xc806a08c0597487e0b8ae0767aa872217884f14a42b50e0e46d94930d1129c03900101608a1f82e0683204623d114423b315c7aa873c40772e910a94856a1c9e07007234177893768619593969881e987c5e88829051c0e, 0xa1a6500783e68aec08f09300130925c1882e87c230008231140d04623c2101cce47961e01c80088a11842064035046028399990601d893a1c415e88a182e7a4fc52e7ab4441c800442881e2417a4a24c003b388a1184211e, 0xd20019850db04dec5180007304622d0d9c824db0878a0243839aef126002089949c81e286cf380b1160acf544343a640931463484091a52024c0009332905510cf59c81e28691e108d144d503144a70518009bebf84d000, 0x17052a910ae0011140e11e170439e8d2603800049c058220e60aa21a1d3227a8701a2d159813eb0428dd82d4102469940545ea072110ae43eb0a3b87214f3ac0e00082a88621c2231e87e0b8ae00007034ac503800132069, 0x9913d62281c0e62127e526a082b87d53fa33174ee5032090886ebcc98e16d1a36d9d66904181c0013d8cf3ff348000d829a33c0010fd7256b5285e904000a414e5821f40022281c1081ce9309380b0441cc1544343a644f5, 0x4dc289708c31b6118002f56be0de3bac2186001314c32a42f85f0003622f85f0004da30c8994e17ccb85f00068a0fa9c54a15c0000e0cba030160883982a886870461273227acfca4d47c4980080b0441cc1544343823093, 0x80b0468744508cd1482aa65c21cc23000a060f868a9c9c81e02300088a478874fc0720022283982a0706581983024c420469815017081c0011144988423c0700cc1843e0e6218cba0301608c15443438234c89ea2b89f0be, 0x8013008d13c1474381c846126014828e082ad167a83e1a2a4e7207800a0020c2e114305c0298f9eaa980280088a1cc424fc1260001cc058224f28740023428e6001c97487c9dc174dc7a8230a282aa51ea1fa3fcf6023000, 0x592dc58402317c000d829d186000828cb0e02b89f50db04b05220370b61519cb467a7039694cd72d3e8b58eb138c8c5f000586d201f0ae000341b0d6f1440006587082b3d510a8fa1c204700a368ab0c1f04600007208c05, 0x88a2e023105a1c885103c482e2fa5d4188433b4c7a4aa706552d38e08c00202c11038016228b808c4168722082ef11108cb0e0a3c408a217d3b60c294856a1d61aef0a8b0461ab221b388524c416cb42073d04dc2a0b29c7, 0x4dcf405416538eb25b8b0804610c000465c22860b81c7fe2f95318f831114875018222045100580a2b89f50d146b06b7a2106f0554a3460f32b0aa87900105e5d4f58310861018fa6a92a9c1954b4e385f00000a07208c05, 0xe62983c8ee0f54ba88a775b425851000554c7407879000a99588260b6c6e8490d08c0000281c823016228465c2ffc408a182e2f9530a2a02438c7c180f27aa872217890554a1a80870adccac156230c86cc416a2d852439, 0xa1adbc3c8cc17b178570001081cc658b8146cc09f50d6deb05e71dc0b6414ab8a30002b961b61a0828c004450861cc4252603904602d5082e87d104189daa98230a28bd08ac15339e6f503c8f04009dd6d09608c00266084, 0x823016228430e6212930469a72ea7a8be1a505610a20a1c414513379c40995450998e10c004450862103980503904602846146a98570cc9c93cc2300088b0160881c00a28c39884a4d4128fac315452a0bd0e44033000330, 0x8b41a1d9130002b868d0998e4100031b5500986880021b3898d8ae00007208c059a72ea7a8be1a5085100a608c1e43d0a21440005110d9c4c6c51000144aa284cc71440001305ba1303d8d87a14400207c104681180001c, 0x6aead2a094e0c66ba6641810517452201a43319b6bdc390748bab8335c0008b1752ea001409d23a4000d80d861a6b8003968762d4a71a85695046e4103500001bc77110656081a80010025b2c232a001663ff800ba8a7000, 0x35d17866079a1b3cc660008bc10e08c4517a18e7980a1983d983d5082e87d104cc8454cdea2c41e08013bcd98fe3c8b9b24198002334a11ec3d800405038411cb0a2a4c10c63805822298160790f444cd4533469454a1c3a, 0x82301622884a4c2886610415c3466390b9f4b4975054a081caa82b6198001cb1048bd3903cad20f41516804521b0ed75071208000780795a418c2a2d008b31e1dc399b04100050d6c21e1760f0001114420a203904602904, 0x12fa62b585200024f1ad35a0024f94728e001cb526823014a1ce23ae5bdb69ea82e87d104cc831089ea19c390801c93004ee1fcec0009882d61d9d700131c86d091a2000570d198f3e9750720e30e45700008631c0281c, 0x15c410d745e1a2760780791a02f431aec0140280044501451cd6c051a2e58218c700a0720894e1486e11a1a8988ad2a08dc999061ea19c25cd280500072c31e1d4399882915a5416aed51484223ad40da48a4000a04eb1d6, 0x8ba89100d3f7b87a8e41d249ead8820379585fddc82c00115229c504aa4100041110e2ba99bd44009dd800991e00019858215c340000d8252eb857000554244348a4001390780a2000330218c700a07208c05a4c289e8a8f, 0x17c2882a2d25874341600000a07208c05014478163ff1422f8510545a4b0e8680a000b416090d1440000511e19810c6380503904602c457a2a3e69cba9ea2fa6641882b0851019ca1c119260a2058290680dd0f4bb0c30f0, 0x8631c0550121cbf050c1717c63e0c0dbae47aa87221788a50a4c2b888a1e9c18600a000218c700a07208c0588a028658b8058c28660a36893d46e415a1c41405000aa13b470417aaa330004450142e00281c823015ff8a1, 0x81c7fcb5bd59010acf51feae4fa6b7a091de28d508be000b29f4be006804c053d75aafd4f601c05810c518000629f0af843000548bc02c0003980e01c0007d5dd81c000f81ea4ce41afd66f472770b300500082301622805, 0x8220143425980a888ca445a031d0398be7a234204bd33fe5ac75a779b31fcc49011bac28638be0009dd6d07f62866d8b0dd0013d510ad41a00022290e8e9406088050d096602a2232820450c1731f0625d2d44430254a3d3, 0x7a67fd3b8be18e3c00d19d1beb49801fe9a72e83fccc83103c9506e6e48806f80082e7a49500018f3020880580a888ca2590d0341e99ff4ee2fa22b0a108258693009a60516a4e64403706ec176895407800093e4a86e800, 0x1e02d4780008023c07800077eb9d8c0c81e00020880580a888ca2590d0341e99ff4ee2fa228df1e134e5d0d21084a970a2020b4386f8008313320bbd53f04a8002d254e11077a835421b87800082201602a22328964340d0, 0x28e0005f41100a1a12cc05444652228d07a67fd3b8df1022869341781cf549511e3652e94a2d25a81100d13c28e57c6dd726ce71c6f80054ea847795f0012021da774f09fc371546fb3e5f484a67c740538f028e001dfb18, 0x59d3753b8b5190029648372495995080a0008d61d8c816afa453bd459d0266ecca4ee0d00984401457deb87f2785e160ad097a6a08700a0000c53b1a800009c1bb632f0000d80d860657c002777feb3222cb512cc29708cb, 0x7c09dc050a359209c1b9ad4e245c3f9ae3b09da68471014001c0b201b69d8004e66d4c6047cc0514760004fb18c6b9df9ae000e058c1d47066b92c1600386b80043429864ccdc5235c0008d4c06306b4002355a30edf4bd4, 0x63002800081234b65780b554e002600c71b8d014e800802a691a8a787657d4b8c804e0dcd69d89a0a68002997b91c14d000533039ea2ce53200143a907aea64001e581d0290f2900007960740a442a1c002355a2fa66ebd4, 0x7c08d5f4ad10152e81b3d741afa9faa1609e95df9a7f8ea28d679790140011abe94ee029663ff800a1851a746f009d3880a0008d61dbe914ef51674099bb3293b80a4f09fd3f06e2d6a68af8340883214eaa65a03ac13aa7, 0x586002003ff5988d61d8a70149dc1a0132f23c5551170feb9958800534ba9470c804ec555500023a2d486315534001ffacc14e9ddefbd39e8b3a4099e6005e03f979000f5005299146881eb80a000f51f055b41a28c003d4, 0x5de0011ac3b534be246be514f2d1ebaec0295b17785d5de0013205d0ba001c843b53429cbc56c82103d10aef0012365a3dd7d0845f6a1a462ff57600091b2d1f2af87baf550fa0e7aefae57a1733eff561a2b58a001fd48d, 0x6d0c56620040005729ccc1aceb088ea9a5fd0da63afe000bf98acc45fc002b6b6886d31d7f0009830e6a2a9a5ec000eac8d4ee1fc374c19688d453be55f0f761da9a5df2be583e87aa17663d3b41ca39f9bf6098954c92bb, 0x7e8fdd2a9920caaed778009832365a539008f3debcba5eca1c2ecc75844754d36862b0ee62004000bd9f4af60008d4ae40b584474a290d4e2bd80048d9694e660af82b8bd97f0140087960521e99cd68122c223aa6a1b4c7, 0x58a3c4e81785620000a2ef2f05e00023646b0ec53d672f045ddfc015ecdf5900c816ab9cbc00080217663aa51942d573af60008d91ac3b14ea6ab605d2f05e0001d591a9dc3f86e968bbc024af96067df23dc7a017663a0e, 0x23cb098d82619800063cc0823016228cb1704158550e198371a20cc0009dc68a9481c1299f00a2f27413c15477eac4004007feb311ac3b14e0293bab16f0aa8628da1e25e4bc8001a919c6d0da0008d56880a4eeac5f2be8, 0x3f547665515198002002cc3c934009ab100087e0bcba1bf01608805444f54a3ab1198885efd0e480934fd4d17d43300021f7ab05e5d4051be346003ff17d04402a2219836d58a21a1c930ff1ea7a9454a1ceb568d7d1b396, 0x20a9318ebe79ce8d6764eb0f40ec5231d0009fe38a09720f791395c61ac74000911dc1e95130361a000212b655063d818001bf001ff8be822014344054446525d21f82e332469ff7a6886870fa4987aa9fd4a27c4c158c71, 0x7bcf4856a127dc231efa33468fbe531ec86139c9e93d0002319708c000101e3b2e000c0c7532900088963bdf7ce935203ea7eb3442526ba2a50d1b51d63ec90001fb3913ad8f80099896511194a227fe973d358e88687422, 0x692560644072d48f677354000c21c2958692002474901e23b0fbc05b001095b1fa31ef9d544c76900006a0ec1d80025d21f77f4699c800045491353d215af79092210260d0588b3804fc49eb2e336cdc0037273cb3197000, 0x68d611a4367cd490113ee466fbd2bbf68a49fda4b2e3c666e1808c3d8d24003de7a42b5094f544204c1a3dfa48f9a8ab856a92b1db3ba1b2b593c40154b30063b583c8d60004c018ec05a008f6b0001c2bde7a50d21d211, 0x15af7909221a48ca5efa3e66ece60e3486924f49e8000260d13548ea4808a484925014a5c838c6b0469b7d787a4f79ba1ba7b84f49e8007a91c2352207b8d0239acc6de0019753e8d4b32003406b0001ef3d215a84910813, 0x680d24000344a678d84278026e15e90ad7bc84910d114f4a01fb3df802d25ba2342000619bbc9557240fbc0566e0011a3e691c401e90ad9eaf7a973bf47c78dc295a030a959b8005ad455f351100e9fe9032318c78e38bd2, 0x71a4f4f3cd22a60f0f38008ce79cf38004d44f49e80027acdc9e8004a678c1a30866e9ddf306e468d619b8007bcf4856a129ea04c1a3dfa489ddf351570ad52563b67743656b278802a96600c7692a18f208f6b0002600c7, 0x441439260d1444651921fe7a9454a19e774283df9bdc9d28bdf7b2400050e8ac00598ffd3ba861a279d1b3dc6df3a65355b706810e41cc71c79c004d12e2d607b30765edbc002632a4cbd978008c31823125e6b00028aceb, 0xa2b4748c11546d2eaa6549254000664058220151141785287dc852e1be0005f41100a96602a2288a37c688cc9990618ea7728e4aa6ca208ff43a111731e4c9104b6f3fcb1defbf549a330002097a94556b236ab956db7800, 0x22eda18ad2025400202c1100a6512c868444332048d01a28868727f8e28246f9ff6de7ea0bc2943ee420851546cb586f8004131c53fc05822015110cc812886872c77bef7926bf5a2237cfc1fa8313290f92a1be000a2a37, 0x7dadf40048d9690cc32a5556efe079b2400130c798f30012353ba3746cc909515c7cab14e855bab8c740031d25409c9500091a9dca2a3616245d8e9d5982eb16101475ac900023746d0e4a292a16245c414c1a7ac74000b1, 0x9e81967014626adf40048d9688dd1b43928b48d61571190469d61d011c0521e55b5cf57041bcf732da89a9a23a6d1dcd8004f8688d100098b1edd43990012365a23728a8da8ad207caf6e91aa5a727419220e7d8fe118257, 0x1e2740eabd90040018ec8d9688dca2a3632adf4cf8027a0f71628141e287d0734d642fb10ba303543ddfcb4f746450010004da6c48a1140012fa62b4f69e0018ec8d9688dca2a366fae6e5ba1fa72f5ce843cab683aae433, 0x5151b237872c750621e7b6e7a8a8c76d4a94418c85cedf400081234bc17308318e68d528c8698e7c90b1d00035cd19a3000b0a91c002353046437118ab9c411d50012365a237004571f43dd7cabe1628147ae845fad5c, 0x516754419d5000aea734c06d4a96901d50012351ba360050f657823806829efbe87a6754010002b929e46cb44ee8dd1b43928a7565b4b792adf4629d50008d91bc397b4570a2b1d6faf3e8ab6a106b9e7f2a518f275cf37d, 0x162f896e3470012365a27746ceacaa06e7b2744ae3dd7cabe1eba1f422f41fa9d0ab8744003ab4f12353b86e9cc55200bd99688dd1b43928b4155d28b3aa7426008296f56e8d55ca40321e7c3c7324d4e89a268e74400145, 0x17d1146fc8d9989dca3a1f1b705cf524b3f4f528a9439d6d7c010dd0dc552008df000008e8b4700400246cb446e8d9a3c3e7a0f70cfbe496c82e89d8668e00246a7746e8da1c945a2b481e7be57c85725820a46532d5d117, 0x750ffe004fb6e8de1f9c522e6b2c1e02a6cac585db1600119a4f8bb176001d0ad67aaea000481a20b25d0800a2a344f524b9d679d1b20f7b879c0048d998f550fb470010160880532896434222199024680d1800886874f5, 0x374531d6c345564ba7e9fe2ae530004a81c2cd5d680042236e1a2b49fcea0002d64eef49ef21262c9e13f06e5750049b38a578d95ba03c7e6c580027e4fe9e26838a980ab27db549593f95938a000b593bbd27bc84964b08, 0x5574b8dd000aa705cf524b9d6530003e615a50d1a51562c0996b2777a4f79093081b33eca6374142fae292187f6161be2a15065e8b987f59adcc1585800099c2c0580013ed63a77424885e83d5559206603a8a273408bb71, 0xca54c7e80066e94cf1bd215af79092216103642c06c9f64005bd11625531ffc749026e9ba4b67d74b91797a4308b5f7ba38ca3e07eb657c2389bc33555e0ac710001a919c710e20002dc802d67a42b5ef212442ab0a63a8, 0x98ca93253ce000bd4808206e8000d1a2a50d1b0e263e4f5058fda3a5e800400598ffd430d18128867abd4a2a50cf3c2946c3898f93d1fade27cb682a600104a6b2648c93709d7bef4cbb8fd7d534a68b8d4b03f4004e9, 0x328964340cc81234068a2117d0621152e9ce8d5ef1fb64d3ac3d03b9da2903d0008220146f92032896434405444332048d0800b31ffb4750d1166cc7f2e6886874f517c51dea8f243f06211153374f9dee4da1e283cf3920, 0x3f27f1eabd07b08026c2359952b86600082f064aa8be00117a2fa590f400208c0500a651112590d02f8664099ea8846850e7ff0007d0df68e4803d21f82eac4f524b2614fea50050010160880544437c901ff7ceb1e88b47, 0xb68d27b3d43fa3e8900007af234fb86c82203100422a7359d3f0fa0010440280c0f506602c4582e92d250aa8894cd2c8bea6910c663d77a52150015c46a37c61bd023220d3fcd97c61c53a271044330004822672106f800, 0x3113084091a108a3c7d0004c49be9e188000f491b3d422a3e81bcf62a60028c04521b3ea6c0727a921e7ebd78e4500a3800a1d46125a4c3f67f61513046a4c0001168ce0c4981300011acfa9997a9448f09887104c0004c7, 0x7aef491b2357a90a87d06c2d54e47d00096d2de87120260f5ca524c1f451ca9994a1b4e5a296d1f4002359ca2da000d896d2a6001c49dc70f31c8695728e002870e02949328c147260f5de915346c8d6713d48750aa7b8fa, 0x86a800a993000051d0745a7d6864a980022c0c4a394700085d073eb28e824a3800502354fa99942e87ced17d7d673cb938228e0011b3d47c0851f73f67be8c52bbed26000002c1982301622d0e49892e0bcb696e4828c130, 0x833014981fb2db4cd2cc878867f1f3a359e04c000172888fad265183fb1c2152369e05b4004b68d51d4063d77a44c0ffa084f54e67d96d6433024e94930c5c89f3eb6af1c28a93000085d0cc5a2e4001e9be79924c11b235, 0x46816e63cb68ea032819ba7aef49001cf4f54913a1ba00072a383dc39e0011b4707c0fd9f5a5845cfb4e500046816e63c754d47ee21a4c3f83e6011674e8b250301555a5b5b09ba000399e016d0000165b0fa8d51d60880c, 0x45e3f89091017603844b1e6240024e469112224001b01b0c4d178004f8694d280035f1e8560ac0009603399257619c004cc91ab0dfca2d42ef40f08007a4f7909a7886ae126652e80e9fe8896a4e6f982105b5a076800222, 0x4c8134268004f1004ed31353aed98f2a5030768003d2440e154eb1e63c0001c2b276cc78003d27bc84e6f13c4401b0e83e64a6f54f22730b60d2661e170885915c547e8fb033a2d89918c56312626002008c734269552ae8, 0x7100002ecd07a130053aa568ee08000ca16ab9da380043d33a6594166a0013c3d27bc8811093c42676a5d04d9989fcf23d84f4f982dabb64b150d09100ecba0ed0004acc79f9c520cec940031e220c78000430ecba18f000, 0x704001d44fb55ca1053bad0009fd3c05d9ec9cd3f27a501399c143b46a171e811d8d473db506c988ea1c10000bb3d939b8239e1b1c43ad14ee0800401750a2c5abad000a967b0c71b8ee1d40009eca76abaa54fe3205ab4d, 0x23620945bae000f3e029f7704001ee20f7da860be17c000f803648d4ff4442ea78802e095282275b0ee1ad2e68f45053b470013127f341724475d68004fc9fd3c05d9ec9cdc12777ae1ba65cce9ccae88eb6a75a2d66243b, 0x98e8d1115343745c9f5a108e0d1cfd9fd8883e8003d70d88229ca7e500d1da380091a9fd3d5113b41753c3e00d8a759ab47acf4b91abd02f91aaab3b883d04c0b16a2830848d228444d6a0a436704089d73470005a59416f, 0xaaf00a350c633804e3aacc7ff0023a0d16145a5a3884294d41d7ce21a200262c7b75eebc004fe958a89a38004ef2350427f8046e8003d47c11da354aa5983453fc717709d0099300003ea0880501906602c458d52da3a930, 0x833016228cc1f506241cc24947edebd11a5c5711a8d1a668d28a9438450a56311e1704381c853a4cd5d372e10a4330004458220140607a8323307d4183f6f5e428df23336641d11a5c8d4ae24a985014982000d8820dd422, 0x4ef4569053a7b612c68bab4f0550372bcacea2c9094b22274041b1c7f0c60798d10012365a4ba7aef6c25c2e81d2d97c15c812f4c1201408959ce85006490cd5bb1847034441c2664ea203a0d10011f0818d10010440280c, 0x8dd1b43928b2365a4ba06c9ddebc2e048f4e04c0e96c34636d4224939441d0a1e27f99b32182c8a4819541a20020b4ba06c9deb3b02a1c3ea2e2ad2d840c0046739a3e80048d9688dd1b42e81d2da5d3d75f057012145, 0x2a0da882f8048f4cae13095e20ce6a8b4f04c00020e0990cca32cb22064a279cd0000c6991300012365a0d19740da1ed0f96c82a5823728b456903e579ef6d6b95ca2009025bd395ea2d5e08324252c88b18638fe079903, 0x8672d21e04c02a0d93bcaf046fa1e995c28c4854436a106c093c1545e6c0173b9e13f3f90a30551233c4f8009bebcd798006e485268b757d4649810004ee2048d2006863167f2da56e3d144000102091802000012365a4b6, 0x46c5151b8d187b2c10550f96c40e1e20e26027c67b6a2347367009f00083a19c3902a0d93b881234801a195418a320e6ada04e3d14428932466e279cd00039e3db3d512000270f4546a200008304ea2ce6a7819e00246bcf, 0x5da1c89800004c0dc2d85409442c86cfa2060556950121c1cda5aed0e415000343728468818001993325bcb691a9de088050181ea0cc0588a1168acb913e00aa79672d9309680cf0a8344002642a54b46780091b2d25d036, 0x114a3c0a88a0000f87c90e0e6b19488a707c000a51fd58cfa51a83e00111602c11199236660057af2da5b8d18333092505498e42c86cfaa824c01f0159aed0c8183912620d4883900033d5303e9dae241f000a0243839b4b, 0x7cc9c9f0af15e00222c0582233246ccc00af5e5b4b71a30666124a0a89dc1c9239728881f4e26d4204451695a0930901fd02b05449b0093ab686283900024d352740dca013ba7a126002024b10dc9d04980023420487073, 0x96c0303d0d26d84784233001e21d4980f001236663d796d2de6124a0a848d110af21c1cc4510358ca463b8af0007727113e3ae6b67bb1830d2748180091af5c91a223b93325b4b79849282a169498480fec157d32ba4ecc4, 0x91af5d3bc110181ea0cc0588b3092505407277057cc72164367d4cd260e267680f1024683911e2941e6870ed93ab697089601e001632c10e40557507200111402c19495016088cc1a20e45790d98f3e89810b3b930a664b7, 0x857336404da2622bc0007299878515bfc7fa8b50bbd00f200246cb47cabe1eebe998e16d053d541cfd9f9a550ca6495d87200132a403e74141500048d4987f62195d7a8fa5f04704452010a433072000688cc9992de5b005, 0x199235eb80f82ef54fc80f0000146648d7af3320880c833016228d101e0e62242b4b310cfe0540f27e5050afa6803c0042b0191112cc433f81502dcc796f2d93b8af21c1ccb388a1869d011b719c420d634ef15e002870f9, 0xeb4410f48182d3bca50db9412f1cb0b71973b5a30390000157c1f980c8d654c1299910007a260eb1128821e902932219940d0b50078005f07e6032359b12a50548d9baf52404ae99d32e6a94988803c0000501e01400419, 0x52b3d1f2bdb8022be1e4e99511484f29860a06c66000a400e152aba9802bc004e68028d08027d4cd3002a00000abe2469f941501a6c23501f3081ccdd7a92010f4ce0b7356779698e80e4004c25f101a73a359b104a66226, 0x7374806880088b2353bcd98fe0157c4cc072f426c2359cf3ca57a0b95a1d68821e90344e77a782a81b86dcd01981514aca026850e1e09e72cd314601b07200246cb40a939a00c361982dc8db6a63036c6600091b2d03aca4, 0x8e4604e3920000988a210b001029ea1e52060002289f1a23480048d4ee008aa06e7b2eb0e8a788028dd1b1d0ab7571f295c1a340219cf4812110b5ad01a200246a77004550373d93a08d91bd5bab8f94ae1d14f1004a2d23, 0xa463d5101cd7ae834a20007eafd12b86656e734000d41ea3d4004cc974f5d06bf57e895ca21440000550004c56e2f07991d630510002b728c2f05e0001a89805e0bc0002a925bd22b847485a6e15030c323282df1d087167, 0x2b89de66445240b080a8246a2e58473ff8e8424323285905bce3883770bd4aa0c51bad1d77af0240001e90d291a9de6608e2a81bca25677c07404700022c6bc3786f000f486948d8e4eb0471d07c09d0a201411c000a22a5, 0x99703a3aacc8e8ee063013240425a3b286a25bc8e94400131e8343624000002c8d5f09dc1cbd246af4069103533338904c72b50da6e871a0c430e83628e40e4000055f00e5e92357a034881ccb99c87a46a9980c2a92524b, 0x8011d240cd5857028b7cce23cee14c19c39a00149b44a6aa60004c597cd4d4980039a1763acce06b0294fa4c29446a154bf9849f4001cd8eb3381acf639a0023a4819ab068b486439a00238a7f7a5486031034965550f4ce, 0x22601667035814f520824c1b6736612a61d4c84dd3624fa00213c2a98e734003d24fe5111a89c824805129cd30044e3acce06b029ea41040636e2fb2123e3b076cbc4ef30a88d27922510003d22882711ac7139a09d3eacc, 0x87629e22980226560861304faab6839dd3e2ad22faef85702a6121e9973860d05d1862102937e4dc6f829afa97e32c122f337c00073c7b674bcc0011300a930a54d539b442612a61973b5a32ef000a04ee9dd0010ec86158, 0x526000cc1184e29d013b240013163db9d614000121632c600112a3504e175b540f3ba0555696d1ae58c000d76c235c000951ae58c6b8000280d2b3b050004788716f604000619690e69f4003d200a0e4a23d013904912a35]
private def sub_c_0_4 : List Nat := [0x7a08d44e1be526930a54d5a2087a40b3053e1748d42a97f308df0009034427b3300006f9e9005072511e809c82429d1ac4585702a6121e99d32dec41a4fa09c2ec0f6052fc1201560a58d49c7433a5bcf230a4f0c90d9277, 0x9102e8ad5152657013c2a6d07d88c411446cda0c80ca2d111118008232e910d4c46544e85b5912effc828db5c2cd8003d08e2a4d64b369eaa4c002c98e40d99b0007a11c566400584d46b38c818ca89498007a40e402944, 0x6d0cd813b360014551bbd346cf9d3fba18e2cd964b8106d249c63360008dde9bdf46d000bbd495961399b00046ef4e40a935260024723746cf9d3fc717a75e90f51033144d498004f48224723746d0e4a2bd080d03a90c71, 0x8a572b42c27422cea23366740013b8b128a8deacc0e1e356eae3cf43d588ae2b29893f9a0b360008dd1b3d081d1c504d1085d44511d5102759d49800446a4d9b2230008d99b40b66c0024723746cf9d3fc7128b4568e918, 0x4ea024004ba43ed4e684f86c20025d2736a6000fda6a46a8d853c87856174feb3a67a00049a976740001c8057a46f822a3728a8da8b29381cf4290a1e9029fe38c1c8ea36d908c667509e8ad5da8e6f80023646f03a40945, 0x11ee24005153c60e14b37e00005e66a3402e0001c9be412f419e9fb4d4015b64e76eb0290f4ce7b13bd05acc95aef93d4ac4e8db0001fd9aaf510f37500002613c2b3fb3565736c00012a46a094d544404d2e90f021b0998, 0x980a0dda5808387ddcd8003f65a8754eb54c0edda000756ecdd98009a1301562a59f64005bd1d766002014d0980ab1ce94316f0d8d691b7560027dd63a3a061ce800802826901e36fca95573d09f6e25cd80098031da4ae6, 0x30ee6563bb80eee400075a80eec004089407ecfe4fe854ee400401412eddb046f514a566020b54aa0c800b79f7475db8009a1301562a59f64005bd70ac70ea7f3b70009f93c2094d54453d280802e6dd9b609731bd45295, 0x86cda08dbcb000825359321628c93740213af1c002c98008269d2777ab341d08b1020ab0a1a341fad5de00004d4e6dda3b90009dd04d3a4f09f8373b7802f56683ab98132d05aac768a55dcd662862de1b1ad236ed0004c0, 0x75733905d1375600104d3a4eeb26003c0796a88800b75749ade70fdb0cfcdf5ce9432fbde0000798335e700079f2927a481a26f7d05bcc000b26002cc9f6319e58b18d4d01e58009f6f2de5800593000633c7575004a1880, 0x1a6ed5cd4a61a600261a7c1a634c000d55027ccf98009c70d9e7100030c55750827960027d8b17031aa89a0b73a50c5bc36236761b408075600104d3a4eef41eabab5433026826ba26589ed943468d5cb10004133ec58b81, 0x6c0ead50cc09c634ca18b786cc548d8d30008269d3c02c51be89a6b4169ddd5aa1980d8063afc9c72e5e5a3404d475b88d3716c7eaac18aa634c002347a6f7c7a53a418fcdf54a8458854de4507f866db9b342c03da329f3, 0x726f8fda097a058822cd86eb0ac1c8000726f904bd04d40159eb6c3c605e8821e902ee466d130909add996200034e003c04134e9eacd0902334082ac2868d07eb5719a001384fb78eda0130cd948334003c04134e93b962, 0x80f10263c910f54453bb2a7a876d0f1be00082d35bd8a20ca9950001db3426032a0013415611a1da98c768008f639c3f51b4c600002af84129a81cc4557a63e670357a9041058db804589560e937c0013195265458800005, 0x9b4f4d1ad2e7909e640a9f2353410fcb71369e4004058329e53c8007b108102b340008250520291af50c3a1e4510819500000a6f9e81034128290f48d81d376639be0000e60a40800a8d512af8227049352094086fa13d27, 0xd8820cc1416ea001e8225814f51b63d83927f9b6000a212059829f0ac46aa514f5a94348945b6d80013126029e53c00039829020029be6546f80032a7a08959a21e6609e42eb2a00012a46a094d5446053d43ee7f505a6b, 0xa234913d491648b3693815a6aaccf219d09e001924d059a0011ac0f5f0dd4ff2ca856e68bb3ab474b112ebeb7e65e583a2e096c15fdacd09e13c003588c91952ea5d0008e921beb756000189762ec0020542b99caf5cd000, 0xc48b19732e0013113f27e00226433456ed40027f8e31d53a2cc026ee1d58008110510f1c999d04a1022881cf4d1aaf88e31d4fc2cc856ee0f519d566db000414810f411aa25824db10f4ce996f60e4c2045103c2780a, 0x4510842ec0639332e671e57c08351e240860eae46af8808fd1fabea1f01990b3b528cff89f9f346065cc31cb70c9e0aa06f7961bc0005d80359d4eaa5195310afb411502d9373cb000549c33860007d5c3386000a04e59cb, 0xdec84630ec1630dcb1096a0243976bcb00031c6dab33dd405c3000374d88378008290202786f81440dea2253f50482780009f0520421e99c725b62254b496e0340e0ba1be222bda6a63d661695660683780043c96912c0e, 0x2a8a74f21d07c6002043d14f0550b386e3dc58a768e08568d5ed40e7c200263bda86cf6800472642369e880000a0e4df04f82902222c0a206f511a8a744abe21d913821048ac10c3d47e837b86642f2c78c0279c000ac10c, 0x7aaf5d103fa000f420747598f2366ebf800048089c0e46afc40000579d32e6721e0726f827b757c248089c0e900f840000579c87a65cce6ea9dc1cc08828724df04f88af85f1c723a0f41ec23544a7fa0939a7c200063a78, 0x676cec002094ff59990bce001236a3b6f0000151ba3681d2050f5107a051422af8a4309e03d156df51db60000730520400537c13de721e99cf85f03f17f08d512c126d8af601d2780f446489be000fe906bf57e695e01800, 0x9654e8691d500051422d7137c6f800401a46a95c49be0000141cc088286f822a3728a8d914c397a103a8821e903058f2b6c2b93a2a2d238bf08a6011a72d31031b6f4eef3868a0256acec168390009913782d05a00073c7b, 0xff30063b6f5f94569d2d084c7e02241339d3a1e70006d020c13d3d80130152b6f000f5d1b94546cb3a674e18eb455f236c0009dca2a782a81b93fd050686f95a8004ee1166609f0052dd3c1542ce1b8eaad037c0c8f7387, 0x22f004ceb5074e47a1000006b1b5c0c007f000149a7faa48dd04c2e81e571e9c71a2b481e7974544090630f1aaef15f080079ef6cba04b5965d000445072570eaa7728a1155aac90689a809c72254db29c88fab35c4df2a5, 0x6d446a70343190c818a8f45101fcc90775bca200029346e5151b4714fe826a942e7a703e0495c7c2fe1e7bd79a6882103c53fd43aaac113f018a5eac61bc4786f000a2b001ffacc4ee8dd1b43928b575510c85d420db407f, 0xa04490920005151b845510fe01a3c50008d86f576a749dd49a3728aa22c4c0f8121705891768f30636ce011f1a8034d3b0aba841ba033ad41d391e51000262c7b740e80003dc4ef0e41b01596c839c0cfbb0e57013c34, 0xb073ec642a268ec80ea827a6f301b5357102bf1c39c68230668b9d5000e929ca0e9f75b95115c3aa000ae14546e0e402c454ef3663f9d579d4401a8248eaf729d46d9ca4d041bc54f01ba82af2068249ad8920006bc49092, 0x4b4add152992ee3a14c00056ca1a34a2a8243acb9975441e832c299020fdc444080320f94c0001141c80546e514ae09291b446484b78eaf9d045244f4b24ead15a40e92bf892000f9d0427a7b94461c8369740565b381, 0xd8454fbb81201070e932671a629f080091c8268a9e3a400954b038a0aab8cc1321629ba0109d0908ca06a2152c000a18b786cf388dbce00009652209a261b135b68100761e835779c00247490a5c09652405a26aacfbb57, 0x84144d10c9d948ab25023404c31a7db634e0d06b84ac874d8c002c90d8455043810310086dd635590800048e52c825e84b992124a973e14692508a8b4a267ed104087c200247296412f425cc907b8096525798ad01689a0f, 0x4692508a8b4a267ed1040804a002472961572e648025949016899f722b0720b1004548999318f97b1081280052d239b1d2e921249aba349284545a5133f67a60441795288455c207a67fc5580092107a10000592a5904875, 0x8a0e4028927a502055a969992e68ad3a84c7e4490008101142bc834694568c4b98df0714b00008b23688c902980945580004ae6c12800a229a964b7e9720941280079c094128007c20941280052d23855cb9a5d24249025, 0x7f31650b8120008dd1b2097c8f726d586b034521a5768547f20a2294090580924042f345fc812000be022bd29062ad04c07a752e54b00008a0e40289246a78e77bd29e102237b6006a2ae6648f4ee4f4fe8d352a1b849000, 0x82d43914c5c87e7c5569902d8d5db19900008dd1b43928a87e5bcb6642fc9b18006403c9913570011a0c81900008d91bd5bab87f00023646e8266d3dcaecf92c358196f4521a0123f6af6864148528a502c16480fbe68a48, 0x8800cdc09240686400027746e8da1c945aa54e50fcb796cf927dd156c6c85574c0248ad013c2e2b07c5b507f22e2054512400039e3db333e200002839124a591b2f896f1d6bb012a587f078b6c88a9de6cc7f46e116149fe, 0xd200002892072a591b99081f44203af8024db11b14508b1160b229829309255656674548707358ca6c1388111eda9b180043d442b03330000141c89252cbe00936c46c8dc22cb78eb4b2bb53a3f86415ec2a3fd05a87229, 0x3645cce1b7352c001ffc0051c640000459c14829d2098e2ee0630135442480003900a2494b2360d34469749196f24e960690000141c89252c8dd7c0126d864203c0fa20d8e8b4144530880625a0d316e1fad457a1e047a9c, 0x99c0d6c0990106a594e3638e20d27dbdc6d8de049000982b25663ff2eaaa9658836e60a815bf56d80011b1454ee114953685741fc099be6c600002c90a2333022d15a414ea1331b3f04160e29c0013660011e582ca223c7f, 0x75c000ae0388ded8c0020a417008371fd4d69a8fdc2b89459dd715c0711bd4e00041482c391e112400002869902249e94080213351a0690000e434cb6998b32003ff00b24288a7750d2063a04546e5151b43981303cae092, 0x82817514206409179d73f979e5c90f42179c0003636366aeb800485833210fbcab2671108cabd890d8c0046a4409a935a0a4170d8fe9fb5390adb1ac975c8d42e3e42362d4361ad54450463016680a70004ef81a15d9a86c, 0x313d96584b79c00018d2a2c20013526b4141767b0ae43f34e084f70b846c570000bb3da051fd4d50511420640917a114b702a26ce4a498320927b9c06f62b8b08ae0009bce01c0000249ac20a41700a6ca6b4411a94e408, 0x2e836853ce35545d00043646a171f20b50d8ab9a00c67e40010540a8207f5f0a357c9444fbc9080af84004283ee7a1f24eb9cef84000924d482905c0286cf3a051fd15d0221421f3ee7a2083ea79ef9273ceba02584c53c1, 0x81aa717c48d9e4f90ac80029a82e3a4b6998f851046a2e90225240daf27ed0b15929a00135a0b124f3a0047496cf851046a2e9022525793fa7eca0c2b826534a6800589001ffacc4d49ad0520b86c175f952e8194459abe4, 0xc8932050f92b3374ba00029a82905a202b25d1e7cdc7c88791a87286aa720a22840c810a9c212b2000a69590bb1a91020a41700a6ca6b91a1b14e335829015142064087de55c5e886eba412bd233120ba00044082905c08, 0xa6aa715981a148eb94e0009e6449d70009869f29b29c00039a61a7ca603980005d9989a93a0721f3051022288423e4004cc3f67f60d8f90c83e40015929a82905c3615d234393e446a1c8004b69991d1e94089073360d920, 0x8762d5512840dd0f4004674c09886a4dfa5f0b40005d8013381abf2583030003ff0ba678538a82069ba5b10b820fc8000644985a5e70000721a402c8196d242889748e9001664143928a21080c9d096a2dc1080f0fe670e6, 0x5a23e50fcb78eaa700048d5f0bb1eb8f90000e4348059032da485112e9331664007fe9dd4347488a174900f9538f3a0dcc24945a4a540c3030b4e42a8770e586319c026d421f07023a211d78700010f45394e87c0011a8a7, 0x31a6340048d932fd216800014a7078a998729de16a782a89fe3015c7100d282aae16ae20002d159545230000538a6616ac92b8b4565552a290b4000140694e6abbaf9ec5721680080f04290d5775e0014cbe77a6b3a7b15c, 0x58f0a5faa400caaedc40005330e4052775383c5c44b443ef5d7c15c9ecb3a65c093fd2ae30a782a8e015d0b5750ab8e829c0012d10fbd75f057259c911e34e590ac93a0111f25145a1251f642d4603de4c3a331b18400031, 0x6f0a895536c98820dee3683a0a700029996cb44ae4b47ff0e53b81406918aabc0133c1fdd44620009e13b9179830e568a9a2b8a66abc0a7a8ea29ec2e812f4cff46200020df156d988ea0003df7cef4cbbace903029eb9fa, 0x1c03480581533a659ee0770ae74440888524918000d20e402acc8e92065b490a225d0384097a703e4015c87341891bce014a72741fe06b04cb481a076acc380005330e405277538b31ffc0096d2d168ac42b8e2078c62, 0x18524a997286afad08388001051e9c090e01a41c8053fcf81ea47048133a65c333dc8d5129ea5f103e1fc75018525f59722e8001e9c090e01a41c8052467f9f03d48e0835204ce8667b91a83b5f103e93c75922fce88923, 0x56cbf676afd0009ed7eafd0011e8528a5001112201492e80020a0700d2016229232e902a674cb3dd188ae2352d30e43890c187382a84c458cad85c12300001434c0a997338380395f103dcd4757110fd12caaa290d631000, 0x81518a674cb9d05d17eabd2460011ac399d001434c0a99d050384265faacc63c6495f491e88a35fa000ae4648caee9a3a741e31900034b5da29e3280021a4745aac9630092320005fa0ed7e80046a57061ac614a4fc5a90b, 0x47a839f6beb45d188003e08e083601beba228ba48bed9268f618afd000f4e048700d20e402c142467f9f03d48e0835204ce9970cd1aa255f103e3ab887e70fe88abd92349c91800812f4c9196b88a1cc875018281c034805, 0xa01400000a5390b9e9c093fd0294ca207af32e350f18731d63015c8c89e1c050555c2d6320006431c86383468ea885acc46871900040949902a65cce99abe23ac628ed181bac620010252642b81f02a65cce99abf5baaca, 0x1520014c80a5390b9e9c093fd029103d71e30e53bc64968be0ae0504f0551c05673a0aba828b51ee001103d75f05725a46a1e29ddde3218e445c3f9d07b9451083f47d915025a170a03dd5dab00ee444af0145d0140000c1, 0xa3136a7d0712181bccf08f8e4f467e8c73dcace809230001c03483900b1160492399a1912640a99d32e3123556028e3b48d1460011ac392b8f4dba8f14ee3de6ccfa0e24323f86f187381e88a912d310792db5600024e0a9, 0x7e68b9063ed7f6f7d2906642a7f878c608b30a8b386a12a33c4a80012a5c04a8008eb1c9908341e6abd519938c00025ba080d8662015392a859da49ee2c4381c000043cf526d3e78c01215800043cf52055102b88d598439, 0x5a81a80006900a0e4380a32470ed7c21e7a94420a0954d4811032794d717c860cf5a80b42b37b5744681680008a5fa1dc369b131e1c8cf001050028691460e4381235f087a084b78eaac1ea40aa21115c027759451d073eb, 0xd0b501680014ef50eeaad1ae600b6a9f18e229533d11d49e0dd06e54e33c003d48142567b29f04e2048d08a51ee1c420e0310a998d8cf72c254004c018f2757529f10233c004fa21950437bd112a00112c3f88497035194, 0x12a0001c8698212de1dc0a7a87f52602d0ba1c002d106605683890c39a25437cc07a228c0014a984b044a8000e01a41c80588a28e8821e814f5091af88770425bc7556029c1689c498528fec2a9841a84a8cf87f1092c994, 0x1b49dcb8034998be1d64ba3c28d40a3212727968a2786c4fb10b9aa69e4e40026d2724e4005849829e03728b2e0000e4ac882838000539ace9f8678000721a6084b7877029ea1fd4980b42e8709ec568861cd12a1be603d1, 0x9eccc01a8245f33de1f91da0eb1a204c212a0001685d0e01a402c3b12a1c441cf69ee0904a8001460e434c1096f0ec02af8814f50fea4c05a1743844512a0906786c1b53f53b8e07953009c9b223a2d598895001300361d0, 0x3daaec1501b2440708e883068a2cd50007c11c23b20d955235f51f9ab4859dabfe42e6200000512b3390f02d0ba1c12624b295056132c644530a1fc40a0e5f80048d6eb1d85180005a1743806900b0292594a12a8d6134c7, 0x46af41ee1e155afb5182b089cfe50b2ad0008650844e5600021aa357b91502e8ac55aaec1592223a20da6af21942ed6daad000440af2e855a001eb8a15b4c00639e10006a8333255766a8003f57da6a9f5bdc45c6a800193, 0xa72be19ab908147957400016245d7f2db00133a65af8681311ac91d16adaa1799b342d716a0007c1331fd0015f03c51aaada28ab4002ce3b41753c27f7f533a65c037c06a96a2ad282368d50000baf8078aad354b5000435, 0x86d096639b25f45be80adb0012365a3d03a159cf285d4ee3e56dc015fcf69dfd68a34474650b584a6c97d16fa02b6c0048dab12d2b3d395d0f3debaec720571d6af9a353017f0002b8ef56151a23a436623685f200246cb4, 0x16b094b2ce6364ddc100000bb2365a3d080c40cf29d0aceb6d3c16577f468102f8876f5c5a93c584080004010baf6ab43ad5a04741016f04000246cb47a0742b39e52061753badb1e20108bc0177ec868d13c194b088e8b5, 0x342b6c1000098b1edd8adb0001761daf85ec2d5eb8a74404f1612d4000550371aa9987682ea78802f81569d0acea75528ca5a8f5d1013c0410ed7b0b514eb09568000ba9e0aa06e803330e856754a8d5d6d683cb0181011d, 0x53a00036a9e53a0010f06498506d1accb99c174c437535482935cb20b86a8002770414e4e80da064d1d573439886a8002ad806550371aa9987682ea78802742b3a9d54a3296a235988081a0a208d48408e8b5770daa1619b, 0x10623a6395a9baf9037a0a3a11c84700046a474bf08300a0901c8690e02550f4ce99628c1685d88a9f4324c21c106cba01501941e1f9aa9baf914f0728ea2397539611c00002c454eef6e6e4d90971fd4e89e53c000d829d, 0x7e8130470000721a43800543d33a658a305a17622adb4168293587966a0d06d2ae5b600263a779b31fc104726e2368d93576ee6256d8004ef375f247541474266472ace5516a0000721a43800512a87a674cb46a28c1691d, 0x3ea000a91f52a4000fab8f3ea000608d507a0f4004683186300046b3be77c00064984b20aed318810fe8395d0011141c8690e00144aa1e99d32d1a8a34ef3663f82d0ba090472d498edaa623181e4b6df04708ec8355bccc, 0x14617622be08e11d906ccc7d4fd0c422b42cff90ba3076b18c8355a2ba4744183e6752c81f00088a0e4348701469de6cc7f00a574cd9bc5127d47f15d00039e3db3f3ea000aeb6a5a1310ef989318adcfa95d0001981e952, 0x5b31c4723500a25665cce43c174380690731148e8832fca393e8810c9308e4c151c05d1115078b90fc551aa18ea9471b961f61e18795d1963ec0046c03eb94ae8008f83ec7d80005b31c470390d21c00289543d33a65a35, 0x2d838c1f00011c0e43487000a2550f4ce9968d451a7705a17622cc707c3ecae8812fc190c414a3fa604104729fa0f8003020c8ca0c096f2ceb26590328e4620002d021c1cd4797e0000b663a3500b3383836a5b7310ae800, 0x8fe8f5f6a3145c915fe3f942c38d2614a393054c0a079fb16a3903306600061a7d1525694e88e03638c001b01b0c444700000a25665cce43c1c03483946a28d3b83e84d375f22bd496828e81748e403113a780dc5522e389, 0x9968781cb8887f41e201fb8070d68a23d41cfb5f5a2e2ba002974911f60003800512b3381f2f88ea1a41cd2c84e7ec19afd9bb242888330000fa13cc200abe0fd87012b33a960a78eb32d0f02d0ba1a622b754ef00e6cc35, 0x80f0410f4ce842af40625a87e0f80002d0ba1c03480588a2566703e5f11d419cc79263ee88a779b31fcaec073f700d56be086af463923d1e43681a3f53ceb24c984b55e0cc0000507c0ce498fba221c04acce5f11d434955, 0x9be5b0b6000080d74b60000d2f52051fe0e00157c03907d2de3ac3b06705016a25a58f728a4c74a10d4573ed4808c5f715d0001c002af80720fa5bc7506705034a1e996e221fa259554521a8950000b419c144501c034805, 0x4ee1c002af80720fa5bc758760b419c14450176229c93fc5761f80c2fd0d68a14741c29e2cbf37ec920c90658b4aeca4a06797300a38007a9028ff475480fd9f725794c8c5f6a6b15d31cad10c7b64c0a59ee2d93f4bf000, 0xabe01982d0ba1c034c454ee1a95eb9a3d509cf74c7a0259d598155920d1354720d400222a779b31fc1c83e96e1a61d8055f00ce0a02d0ba1c04a947a20cc26395a0e34b0cf06a13c5f94e88e86a06c350000d2255ea40a, 0x4d6d86014d90b70220a22840c8122f36366b244124939ee1727106a0000cc1685d0e01a41c80588abe21d83e96f1d43551192349e49abda5825453c0a7a8820363808042b93515a219610a053b6ce6781203e0000e41f4b7, 0x4d4f60bf15d9eb4441852e46a620003d87aa574bf000a2087a7c4d02ba00164aba80051c0002d98e0ce0a22807d3a22f05d0e01a41c80588b4450406c331242013359b302a7b1197001aa410950001b2888364168283ca6a, 0x4d48823550c8110511422584213a88214790b2e0f4352ee17c270000b682d050794d49ae82d11a5c170d51aa00082d0507980536688c909240c24a2209ea2d2051fb3546a8004853ef04623a222330851245d9084ccd5000, 0xbe0010520b0cafd935d059ce172544533ea95d07c4e810864fec0a3ea000faacb71a0f0fa8000ca444af2bc0785b1e10da68e7d400065324b2c3280045a978cb9f3820139fb21086a958f69932a417c004073f74ba88c10, 0x9a0b260018800082d050794d49ac2dc10a5d01e889fb2fcfa9fca2043219686408828fb9fb23140c8422d43532e7cd2b1ed326548d50006b082d050794d49ac2dd0528e620d53ea7f217cfac1080e8810c9fba190522d206, 0x3ea81e044149d08a1034218451690e9f50007f4fdc0a8268100641f8ae8792341b40e0013525e3ea7ee09a0401915cfa8006b10220a4e845104e10c5e486e860cc1e91922e4548890d21099919890926559f50009a9e8188, 0x8ae889124f59a70567b9055991d0530917523b9a39f5000285102c99f138cbaacb6e60a912000414fe42da0b0f26a8faa184409a832bf60bf38a112068ae889274219eab24baacb2440a903800414fe505a6a0cafba014d9, 0x3f681e0cd0c92f0824dc999347d40020b4141e688c909252505a1fb0b69a832bf6440892054f59a67de7bc115991d1113a9843055a3a0414c4147709140e0010520b0b61e5350657ec6a82fce27f27d5102188147f503a04, 0x9206aa49494168860fda6a8147dde441902334d113a9843055a3a0414c3b882891022000fda6a592b31ffc008e938db41d740e318753409d91a9f9218000ab9514770dca110380035417e7120b4141e4fad1192124a4a0b4, 0x9b2882350308334320a2bd3ef2ad144488bc4664213314c00105a0a0f216d359883eafaa88c9035524a4a0b43f61b1664008e80451046a832d00fb99c2d2acc1d8110011d16605b4149ad05c020f217e711883eafa836511, 0xbe00105a0a0f29a82dac906c0553586c7021a8fe9fb85739e62505545388631ad68017c003584168283cc024d616c2fce2354620fabeaa221b2484929282d0fda1802229a054f73ef34e0c8110007ee88c9090a82905c02, 0xf29aa0126b0b6045b085f5990025b4d03c8f41ec17e18aa88650a687d35e044e73f70ac088003fa7dde40a600082d050794d49ac08b616b016d648360be5f9f53f90ca85df73f641cac2051fd8110504da064087262d248, 0xbe29910cf59ec2980020b4149ac3ca6a2fc1b288bd82baf42014088288d51420444b4ba2f41d77e1a8768a600082905bd87a1008372c44d49acfe9fb8150ae2522193a8d6739670612ed684e6558ca074b190be00105a0a, 0x4d49ae82c025885503728b14e3b9a08ca266f60ae8304433d67b0ee00082905c020dc5516226b8dee26051fd2c33acc1133000b113520a4170093586c2fd1be051fd2c33f6758ee00082905c022a81e56226a4d616dec15d, 0x6b0298774144088196206a7f285d0cc5a0d400105a0a0f2045ac0a61dd051022068108a16226a815088354b77f226d0b9c98b31692413300082d050795889a93585b6c2882084f69a73de715051dd39c770000b682d05079, 0x4168283cac48053653585b81105114206409178354f68d44ccb93f90d8d8d9a86a00104e1096a43c7b968419a624cc0020b4141e408b5814c3ba0a2048108a1621338d41aa09c212d405a4e8e62c41a8001334168283c811, 0x7b0298aebd517c7de0542b4287ee1ac081da2980051146b4ba46a0941700935c9d43c8853541483281912a043ef1122f9538250769a8ed02c0d95eab3800670f20ed000458188a614c00116bd041291c53000022d60530ee, 0x7d3a11ac14450174380690720163b47512a9dc99d100490840a91619e3681a2ae72d311b511d106d0cb80950009de3acc79ec87a5542122cab564c720684cc004c70d48ac5345922c0013526b414d8505bee7f885d2f3d0, 0x7c0f523820d7d4fd6ad25476a5c82800012b2353b82d98e0f91a85d0e01a41c8050a13d8104728c2eb02800091a9de660150a0ee2391540a000246a7799931ce83aca287f9fa40a41aab428050000879980cf0000b663833, 0x46a0b434c2612a1408b3d42664cc000059960f91ac260a00ce0a06905a176638cf3922566648d9d08a01cbe03b2835013ea87f420a497226600105a0a0f2458000338280143482d0bb31c679c912b3324683e9d08d41c850, 0x91a661c00724d44302e0330001403813357a0cc1f4e846a1a41c80543d32c519747c9374fd0950000b419c144500fa74070266af621c138801743483900b31c4a85019f2348b3e07a876506ccb404fa8a4d082e41400003e, 0x7a502019ccb99c8783803907d3be130a33f2f901f00005a0157c4279060f80040a7a87f4198000e01a41c80505a17419cce06a23e7b19e98e1c61b02d0000cc1f4e846a0b43806907311499abd8261421b095814f50fd3e4, 0x98f1be65cce88a28d3bcd98fe142622f88ed20cfec2b0a0001e940806687a674cb1469de6685b98f280790508ea82a583e08e08355bbf4036199968765bcc106285000016dee47022c9ad05a6a66aab86d0500000143482d, 0x4120e61dbd48209ad05cba6c3341ec2b198f3e886871a80d88cf57506e0f80021f4410401c80000a0e43487005af4a0403343d3341f4c70b71bc284e78eebe241a6a856ce8fe82d0001c01c82d0d2f4a0403300a87a6683e, 0x4260821ab840cd01d5da3d2e66243b29d8ef3adc09c80d20001683900b24c7dd114eebe104a6a07c879ec20b7c0835f521605c9cda9b5698e16e6a4790a00013c27522e611bb2cf05c0b80007e05c0b80026705c0b80026a, 0x1782ed5dc4f8a46484a8007a4f7a6f05b7cd238362086101c01c072001378cc52e43e8461a8704b03e24896c9267b21887000084d2ba58814fd8fb9fa82e1c00005000b24c7dd1105af796a85b98f37a22a779b31fd7c4ce, 0x1d9062762a89842ec003087bcf49ea40a97534c26ccc8201ca73cc44a6795919fa6e82cc788ec56c2545dcf71791d1944ec12a00073c7b6782f0000bb9c4e085d80097533026cf506b240a0d1126c15ca34e21760015b946, 0x8153d8d24748ee94cf29fa96d332080bb9889dc2bb23657364588f11d91205e2a89d91fc301735762ec002640c0180002581f0fb9ef96c4567b1f50bc000f49ef4de91c660362086101c1c84c46463199cc90aa2882051f7, 0x998f51ec0bc178002054f63fd0ba0d41b3d22f0002cc7fe5cc5dba98fe2080580b0006c06c309176002054f89ec6923a4779d692d2614a47f1223f9735760ac30122583388300006102545d87206f235f3095000c21ef3d4, 0xa22be0168507bd3796acc70b61a60800b12ab10280009748467b435426254003de7a4f52050950d87406d4fd4eef9929b239b216c650609eb2ea6984d9980d16580b9ef3885e37455efcc329118a4af07911762802c00410, 0xacc3ac5e4fe9d92f4d40735c2444004c018f3817308f1780013c06e8032ee3ec7ea200901ac6d81f33604bd39cb300b5a0b04c1a545b199d820a7f4248fe6c89a39e6986844a8008124141ace170f07276869000016498fb, 0x56e8acbb2868d13ba094d645c58cc18daf55b246a4411b8888004f09f93b86e80256ca1a34a2a8244ad427ab1a91046e12a000add154f09f93b86e8032eca1a34412255eab8b6c13d607ccd1784456d095000f4e048c6, 0x8a4f44a82d43e1d44848122234ddc8900001149e8e27bce29091110004b4ada34298d593bcd927a2568a9434134401a8248db509fc3d399b396004fb417020131116e4d1ec20828491fc9a2bc096136693c271ad94b0095, 0xb02b56b3160dd20488cac142dd2b337c5061400002d00b1157c4931f74453b85008a2551a143a2a4f61d54212101c23481266f782c2122ce9fa1a35447a722758460001149ea771a67ed3c1674fd3b98fd7026600002af8, 0x28750a6c02d88b3324813da229dc4acd98fe1402c0cd78034c50826958b32004812e63f5bc34a812f4db999d33670dd38500009dc9ea787681b93f0a176ea2a564c0acca0c2c00088a016485114ef3663fccc12a4f416bde]
private def sub_c_0_5 : List Nat := [0x1fa0010f20c89e68580b9e1024cc0034c73e4847e80091a9de40a34a2608e57cb17be241060c57d52e2688fb0012365a20c43cf6df5372458204de3fe602240d289000036094ba61200009ebb9aeb44c2c00008d39d1a005, 0xa1403ac8105a87e5d0469ce8d0a1d429b11142c48d6aa9de1e4d94231fc7da782ce1b8aa31e71a74c70b8765ae59a09709cca55b53bb9f21600002395e0c87ead02e000246c3c7befa2544f49580987e933346c01ce081, 0x26c791891a134b2b1a622f2424404480e180224000c0252dfc6000091b2d10893b26c5909b0004f6bd0b20007f6f79843233a03f929bd57468b5d92151c2fae318ac01c8bd6e8ce1c20023349e19c338000314f859070800, 0xeb2042c0895ac4442800091b2d03aa777a4f79f321f424844a1a34a2afd1f63dd7ef0f229ce94343c5fda2c1c2224aa0890012353bcb47a487def2117d8f7509453434fdc788e10dc9e1fdbcd3a094deaa2d42afae318ac, 0x8d39e6c0055ac1602d8cf7b08213b8ac599000b9ac456202c6c91799c84dcb2bb6860ae713730b00013b85b9ed338103815920d0560007bd3619f058410160003e77bef4d1aa127a4160000469cf360168054681425d21f, 0xcf26115bf78983c52bbb28463027b4ce99608164b230283f989ba31ba63451387064160001731c2aec1583c24470860111252300004672524a40046b3e44a4001526e00ac888000625ec70800708410168507bd3790fcba, 0x46288003e020c96115cb94eef502da71971388588c58032ed8f38d65a750650fe8dc4f10d2c2694cbd169a522918d7480e14400016cba0a011a73cd800b115ef3849bc4102c48d966fb216bf44ef20248a1a45a16e4a3fb, 0x88b2353bc809b216c8b47f127379f03d441afa9fa22b42d2a1ff21a45b18e261061449e0aa31e71acb41e8fe180cbc0e80e182038001b01b0c18608004f80740e8001820740e8001ce30060000944ae4600000b624d3a0a2, 0xb00001e8580800f4004df080100000406bc100002600b01600026d2a01600046707a0f4002813e80f40026a9f6075a381d0007f67ebc1a033ac0e8000a011a6c02d0b003904a6a6c29ad3a80e000160280469cf36016805, 0xb69de73cd84129aa56a6b416f61100ee81404515bfc7dc8b432bf303a0f6710581800f4000401280fd468800dcda0600004cf1ac1f83f0006bc4a094000a044a0940009b4a10580000f42c03d0012a22745094cd6dc1910, 0x5881967b0c100002d3c3d4374550374017bcf4a054f5974136664104fe58529ce70caed9c2b2b8373b91fcd547add22a0c157606032800220578608c10012fa62b4e182001e94ba9993d4360da9fab60f0b8706a19400480, 0x680380002d08c140074cc00b24288cd890016c6783d7bd1153bcd98ff39c05b081b333a65a139f6e5826acc2e6d0d5dce20564882680005b37a22a779b31fc2d80515934c26b6a597388883435796148b84d00016d3b820, 0x9bc74005cce996881bad213cb0ae623231663c46304d6721340052120704d9a9f009af111104d001075eaa0109a001ef4de50eb1d1016e815024ff0460000b4028469b139c2800e99924288c800b633c1ebde9bc3058404d, 0xa221b8a384e7b0f54ae84e00003816a537bd378e804698e16c26c8d9989de5d21f70840dfa02011019d841d77eec8c7884d0000b5ef4de01c94c02ad606e33c26c0e58f025101fe8141340000501c94d6b03719e9fc16bde, 0x8762da1ebf27b83050837385e66c608003266483bc50182440608004f6bfc608009a6090185568b307911067001615ca05000082d15bee4141e5354024d616cef84e0b075c202071b4138000794d50082dd059cf1de9728b, 0x414459ec26a43e8801c8eea0b028088674561602704003a19c0020b4149ac3ca6a8048adfe04e9c41606006c2fc369f705b3e62501fa8d1001b9510ca16b0eceb0500ceb2566474182ef98fd553fb3f675867000b25510b5, 0x456882031f91809dc49cde88afb8830d8988cb4c48769d8b78748d800131e3c3e07a8835f522b7dc8250b3fe7e8be2660c04ef3382d8931449e0aa3358023046c0002ca71dc38c100041228c4f4ac300004db0b731d35a0b, 0x998be25d0d895e9d53a4e61c25507f111988134004018108809e4ba79301a8d4f99cc71cb28c71b8dde7611e196d10888008dcda89e4f91fc001ffc005143840000509a0b4074db98e16c678677c0f52552095f11e106bea, 0x9a8d0074da2860168ad4208a0b622a09961236664048792e83aca8464a5640c334f059caa0817763627cb773643600021e4184cd4ac4f6082786c00001c0b40284d9b731c2d8cf0cef81ea478127339104aa4ef019049f9, 0x2868d002d15a841140702d88b3686c13d95f3317c4040aaf4e5d21f1f70193c1673f3476759c71b000026a3401d368a1805a2b5082282d1b0f41ee21f14283e544cc92041288a7712aa54370d3801204b9ce071a7486c000, 0x91e4f4699fd52a1b88880001d0a016c263f292925bd0aaa3f80001090344022be61134442413d09a9fd6b2c900e360000e24fc9e19ba533c6f4856bde424a01fb4016e8ecc2680001c13422d151b094c96ad61120380004d, 0x3fb0591341249509c2a93d766508001e31b004240a1ea2011494af88093ca579334f01b8aa0cc26c00246cb40eaf3df2ca490344d0520b0aa4cc0004527aee689929000014070d80212050f51008b0a016a1f1422ae66277, 0x9baf3d05a0a43cf607f00001d0a01680508a0428821e9023607f11128482904cb03f32366640401f04a7a4c244d058a54bf980469dda950472bea43df2a84013300f0004440280e1b03f8f181090287a880458504d935a0b, 0x7d48581700f0000b40280e85003c88bde7cd37a46d110d8820cc4900e0b1d9aa1f81440e6acd8721204a127e01c001e93909ce9fdc2bd80308867acf62840000780e8500b40283343d33a65a201fcdd66f3e086483488800, 0x13b0c91ca0d857074c7d35302371560c61d43bc4898099e9c80c0822be2440000f98f1e0888007a8f8104caa4d403d3bcdd0b731e6a47905c0008500e7c0f5266cca813022579f644136d3bcdd900fa607a09974f5539a0d, 0x2bc10c82043000f51f04aa9cf3626f2574b1035fb4ce99f3bc0c2cc77c3bc0002e222039f00913f70ad1ca3f8642440002ea234ba1d9117a8f8104caa4d403c8500e8104f1104de7b07d93d4158352e9a99ff40a12495a6e, 0x214039f03d4472834a598a3703be9885e9c4444a34709acb0a044ba222002784e79ad3ac888002de5a4140ef000f81ea4aa95a2440000f214f81ea2099540b8888919b139c77c3241a7b206b8d440f626781878410c17000, 0xa30126610a7c0f51f73fd4b041996b969892e5e10a28347513c154282306008a20009265594200003c1748d9bb31c2d893808f8021911180fa83b22b60855062a745bd2bc833ee2220001748d7d224407cdd98e16c28ccc, 0x552e5a624b98347e6044de71a75060b439c43bdca2fc102144002493d0520c08c10003000782e91b3766385b126146024cc1452bd3a2752a8c104f2e65140545100001e0ba46cdd7d48adfa0c0222fa448cc701c16ca1093, 0x940a965d00f000cb5c6cc4144001ea3e00a28340723901e0ba46cdd21531c2d94282a88a6f40883e9710289147a94a22091000fd1fba551220008882e91afa44880f9bb31c0705b2841466610a7c0f50603f41443380d9a1, 0xfc6cc7a8007c03e12c2578a42442180f6d25584302b04ea48510005dcd30430517262440011822e9dc288002184361b02e00003de93de9bc03c003e07a803c1748d998fa66e85b98e24c8885141a7b048b8d1453107acb5, 0x2b01c4a01137c09612bc529bc0b47c00f7a8372351d406cc84634fb122684510511ea088b634a3ec4688310a5782440043b0e244c0dc3498f0c51c85e85630c752a69781d08500004e175d3c34854418830004f86b083000, 0x98e4826e43091a8363b40b1220026f3e07a8fa4898917af00e674751220021d9580e244df482e9bc0b5f02584ae03dea1401231d4514727ed30063c9d38c7d9750e01022440047580650190c729f628800511a5cfa41743b, 0x88426a2f25b2144fc890bd488b19a5b1aa620a0d3081234d7dd84362227704d0008d807d71111000989379262140020542b8271122190b4b9050444ba20c00204c2944263e0a444886970510007c09612b80f7a82451ac33, 0x6050ae0541388910d2ca5c8b907c67ccb99d024c08a8a629b88490ba031d0b388a582dc40a9b236ad41d519614a002032208d505283a288842880010f8e940453c0a1442a13710631f122030734411aa0a1c914a8a10f49d, 0x144288000a74ee294250f714a000418ef14f028a10a84dc288c7c2b11442d108888372e852800107028a142b892c0852a27aac33e65cce813054c0c1b1514c5371092174063a08a582da80a9de6a05b4cb08a00020ca1449, 0x1b01a27416c000538839b292a614488525a63fb021511d0c496758c9b8512b66ae3a45280016a2da1d8a200020c77c7414f028a109a14b236888a231f0ae7422044241a04cba1502213710b1340024849271841800429, 0x2d08823550c16d1c84d00014f028a142b20c88484c092162a1371060008844441b9744240042b1063be3a0a781422aab27719f32e6748d1471d5e8106000268418ef8e829e0514214a63d3bc0691a5a11046a3f62da390e9, 0x8364765d0ef6054063a5725f4a95cb09a001028a10a71d30ac45221213024858a84dc2280009a1d3110a14434b8964418ef8e829e0508a83e9dc67ccb99d23451c757a02280009a1063be3a0a7814508830a531e9de0348d, 0x82b06c5191d16c3a4833ca146002674b783f02d111060002048d28e1d2000e4c1406cf288d024aad07c5294916c0022224a9851213e8a500050877b02a031d2b92fa72c6b55298106c28c0008a2851253e828a6302910909, 0x20c28c004cc16d04cfc5117aa42800490a5d5451a8b60013781694201ef81ea48d7aeb3a65cce41a72460bf48282691e8a3001028a142b46a26851a1eaad11221a594b907c4d00011450a24a7d0514c615a3513502a049c9, 0x31c7e11ec14aa44184600080d0491290600028df48917c09612bc521f137807bd499efd9d5a7f8e27513a0224e22308e88310c0ad4908c0002466f02d7c09612b80f7a85711a9421472aa19bab8d533a03521aac42a21a28, 0x5a0148d4cb206a7d1acba82028c0008c7da03df03d491afa5faa3041aff9eba1c12200007be07a9378488a37d2231ebc030153382ebab11800051be912337816be01f09612b80fa234b84605d9950d2921f64f41999242a, 0x98d1c688c366ce9dc389170fea797815000001622c7f28d36648277a225240002d88a4123fa119b2fc0a300001d33c934dd1269a93a9461c224c0026a412a5c53c767a05180002d00b379f03f541a498004001464480000e, 0x10ec389582260b80702d00b11669cba9eb2420840fa2332c2ecc74ef371eda9e9b212d7547f53a31c549615eb4046591e63212c0046c946c38b080005c038168052b88d5dd1037a02210f4ce99734e5d3f181d332484c7, 0x5a014b22d5594fb5faa1c41a5a0138590daba8d088e6b82185000013c2804706d0361b4001b00da1b40006d5401b40047a140280002640b21640028e13ca744701b2d00021d8712b00b82ecc751d3704f43553a2380d964, 0x2965b5771a12fe585a8096258bc8500004f6becb680051c278b414b524bb80d9680011153bcd98fe0157c00e05b5796aaca3fc3c5f6bf581286d1720c89864cf69e70583c81a2a12c800222a779b31fc25c3b0e25601700e, 0x25806cd097f524d408e0700011b251b1025800002d1192124649af82800b61ac313d852d06aee7a8578362080e00b0380002a012e1d8712b044c02af805c03a22a779b2d8a3f8a0814f50819640bb31d474277b6278b4435, 0x3606c001500970ec389582260b80700588a28288c9092324e939460e009c8e1743425fd75161102211d38a00004b0b8174000bb84714b2e00022289e152ba8b08c7a0232c0caa623800147005a2324248c9388a27838168, 0x11c5c07c3f511c000a709e152ba97a8c723c2e08731928c0000702d00b114171505f10ec899580e212c5011a997029ea1038201bca313b26806d7709e1526782e96422a6601bb4c84e584ce0a00006845dba913c09cb6a92, 0xaba8d0970a2324649d272e84708e00001ca382e8275d4684a74454ee2394e00a6c42a4b22f56045c0000a029c28c0700588b24208407a233396885d21c2041228e2da000a714611c684bfb5023c439b59c5a6a438002ee, 0x4ee238873623425fe13b436a00dc6eac969404c3800000a53816cba01c47040a9f99c8784f2f8a225003837592209c2ea7199524c8c0222e85c1509a118cd283800098031e4eb4a5d50244099d6a0e9c8f1700000b65d14e, 0x2b8470679a46eb338a300091a5711aac27a04753fa744e20888e00001c4744187021c0005000e05a0162294e1461c0ae235206221a8cd3974684a349011d444380001405385180e05a01622af82db2e88e08113ca7e67070, 0x19c0000711d05a01688c909232e8a343b92749c5a8a919cf50d22080baf7de9a0c1520010f4ce41add5f00ce001116188ce10c1d854b1c5c6408548009864088100025807c670ce0011b00fae403e00016805a232425d00e, 0x1c0b42ed5e5aab2a048f17dafd4ff21c0b2834369645985b43680018e6858c35c3365b40043b00abe00744550caa97e1b22de590000055f09dc5000e05b029ea1038212e8d205dabc7f878c099033dcb20810dca196c8c7, 0x2f60000280e0e0474500a98762d4674ce43cbe13b86d2e8b31ff973588a147931c64466e7d9700da001528c77c6b241a1702da204599175545d0003754ee5b459917544d69c88142e0000a0b401e20515116d0000150f277, 0x1c015664812e65ec53c0e7321741219ba34c707917b0005ce003ff598280070050e02ec549262f65711ab9904866d42b1c1e45ec000a08001c054a77598ffc02af850c2ee6748101c0b436cd3974e656885d2e13ec1a43d, 0x348a96671267c61b564a357a0a64e816d16645c021820080002ecc13caf42032c23f04754d42b86d31d8ab68988608000a301c01453c06206d45cca1e04866e0705d150a95370f2216c7144af82bd485ae42b4785f8000a0, 0x5423e27d8f8000e04ea3836b64407c4511f00005000e0e01b45480a0da0005017b1460b62297e0e02a53b8049a73dd8c1267c6dc4d93a76ef4040200014028c380a901c0102e95c0141b40200014028c380a94ee038028cf, 0x1d45f8bf0004d40d29c813ace3c648b358143b0f2b90a4e5fa004c03046100026a06804eb3bbd2fc608f22cc2fc000214bc54c63cc10003f0108754bc2fc00246c391902d6635117c0f5265524648b24ae008a5c0dea0ce9, 0x4d404eb3d39a96611c81a380060a159f73110145f05d98e4f27b1a3001302000ea304608000341e29a809d6791d52cbf42b3ee62202c1717c176639fa7b079110acc9ec68c003df7a67de0b8be3f4849f6a1b45cff0c4000, 0x800d465b52e988455a1bd48d43200048d8723205acc6a223e0cc06c22b3100452e06f4e564ac2044612608f800008a4726a0694e409d671e352cc21a37a1018f2c0b3f10acae2f998146a624fe682e488e9840012381a0f1, 0x2ed0a985b831aa354000d53cc354000c891a3e1043e77a69fcc215c54b3da4e8f80001b288c8da5d4e6909e5856610000c8a23235f03d49949ea9232459257013808a5c0dcd72768e2f41ee4701f00021cd1116a3207c2cc, 0x91a04c111a5554ea0d28000260d13548e04524249529720571c63ad6910291046a7711c9661a500040e8d49d34600288c8d7c0f526527aa489d0ae0270114b938c9306f2da48c0e7a0356389760012d910a1417d0d0fb0f5, 0x6d0e04d94742de184000a001c014bd8a300831d8c02454a174ae06d14ea64308040010e6468c81f0b31ffc008e85d90406c588f7df3bd33085dcae1a396c695512cb18d55e050ec3f4aa2148610c2001340610c200036198, 0x300584379305a421150cc1042de4108001400381680521c010308a720687a674cb81c1745426e144d44442cc9a72e9b54cc98948603804000438020a001c016228703ae2d61b43b46a40de843999d32c54a7724c080f29d0, 0xa2008430cf86612fc2ecc28540840000e2068d60843b00b02a6ad1014e52925a4c05b114ac10d39a4c2614bf9815017799e06e1840000e2068d61dc0a49704802cd59034405394a88b09e614bf98046a5e29f1963b0ac10c, 0x1c8d5e81d080c928ae00504287a6accb99c0b622cd397506c323ce4fb1d041b81988ce0b80c70da0000282143d33a65b759aa03816c455f10acaad2198429d3e8270bac0968cbf9741840000e00b02881cd549892ca5235, 0xe131c86a908135091a8a70c80de15ad11872e8292c14dc14c3800088a01410a1e99d32dbaa779b31fe6a80e05a184ae23580ca1de80aa0407403688823a42d370a84faca0b7d018e862587b96564d5c638b318ad0038000, 0x9749285541b186190510000e10d8389582180380282143cfc6674cb6eb37222a779b31fe6a82d8565561acc28344c0514ba5a2174718a200130a5f8b80a63755326e18e149a530f1922880000504287a674cb6eb3540702d, 0xb11410a1e99d32e6ab754ee1c21b0a20c25711ac2650ef40551d00da2208e90b16ac093751a15031df1ae32e032c40aeb042000072357a00b65d06d9989fc368000e10d80282143d3566580e05a430388a22b88d561426, 0x9212465d0617e2148ae2355840b8108009aa3021dc2b2ab24c861580e330a0d13097e2e029aa64dc31c292ea61e278bf92c0a400016805a232425d48d7a887a6accb01d1148e42b2ab486610a797e9f5810270c20000702d, 0x2e934d8c0c77c65c1b8834b08184003754ee5cd660f27c6c719119b1b45c029800292011cb0a001c0b402be024c83646d119212465d11c92749e908a750a3c98e01f10c1480000e05a016228219bcf81ea20d43d32dfad11, 0x72c2800702d0c25711a8cfa4640de84d306b32c934714fece0b80c70c200002c90a23330a480472c2800702d87701e082d1a4287a674cb24c17453861598641624d32e13ec1a2a20c200002ccb99c87a485114ef3300702d, 0x14e1857c43b0e018400174598ffcb9ac450a3c98e3223373ecb80700005240239601c29c6712600b3390f2f84ee28016cd39741856885d0da1c0b82784fcd00308009f60d21e870000b3063b180da00002c90a23330a4804, 0xc606e36a0dadd53bbe32e0dc4e80da22ef61039e40281c00021e9033dc2980001c0b5ff8522068d453c1033d2e8290002925cdff80514033c0239699c1482986167146812052000016670a019edd53b949008e5807235, 0x86b4851e42b144000a485210c66c5000472c014122a51e4c703b4f601c8d4538617c049906d1103f24248c930c2000028a00a65240239601c0b58c4f71e41c1f012641b23688c909232e88e493a4f4845381f10c1d98e086, 0x1b5040f13fc9dd6e1640fe1b9ffb7110c00081c0e43c18400149008e585000e00b1146785210c2041219b9eca96670c71e4bf18e0617a10396128932628885a6e1505193b9267c6794e816f2da6c859b150a4002032f8, 0x92324c0d000856c08b788451e1100d03bae4c9c75b205589fc0d00000a038ae2f80ba280a480472c1b416c4581d03de9c099ca29e5d03784e21a6f3d49bafb69227a4348702cb2459ab3d2ec7160e631a03773384794c086, 0x7da8b90dbfc03e000070050a4174308a7292011cb0a088a87a67086102068791015be1cc4231b034000a485200a87a670863362041680e0ba57207cba812f4c308a75f0011cb0a088ac70b99890ec068ff3e024c8368881f, 0x3420c108008760157c4ce43c4480720b6ea5240d277008475cb1902e808400149008e581080e05a0142905d2b8be0308a7035029ea41019c8216381f7a6fb4fd48143686a0922540680620c593281a06801a000f7de9a12, 0xc200269cba6b5332388610000146782d440f62672f80431c669b356b41442900000abe26721e22403810bd84131c53f81a66a47441a8e3202041db674ee4601080099cf6238a7f6cecd48b83b0000157c11201c24d05821, 0x3930511041a7b07e03400049530a2427d0c2000028cf7a603816cce996881ec05246b018309413a11c5f048d998eb26e4ba6547e5614414444f9e21863961480000e0a48d4028cf05a881ec4cb99c9e0288615844753901a, 0x8e8354b79dd3d0ec0518007d6b011d0a220d04a0a24f4a29162d0a20009893015114400007bd42631c2a922e7d624c0008c01ef81ea4cb99c87906bf50d009c2ecca8127d81681a4402180000f7a933c290c128426845061, 0x12600043005118fb407be07a9328055244f533cfb51164809cae0598130a938d2e93a85110c34127485170a28e27e08341283f050ff9b698428e3ab2106c3aa5e00a0000166527a01f33c13a711eb444ae52e3ed025f03d4, 0x98847428050000140400a2728da9660500000d447c6a5b4ea4638a2001614283a98d41400000519ef4c293d481403a7b3f2348b31ffc008e8ae8418a715065449ccc920a0009d116949ddcb2960fec6d8a8ec1260026faf1, 0x152000120359eee063911d10731050ad95e1300518004d40d009d579ec0901acf77031c8a08839882866030364eb7cf007388c2880005201c0b449cba8208d481805921446664d319ef4dea1d01b40d1f217c55d41477396, 0xa4508e4c1424b3563b46a67a729d58a2001029ea1f73301404980000a0b40705219f029ea3d312734e5d0359992420851146a9dc81850282d6a0007f9ee47441a8b4d404cbe27f1442a47605000017600bafaaef6a7b0a3, 0x7eab3910239834268fc00a00003c463ed0148c42ebe07a933df72141261a2351d47b09fe38a7405804c2181c0d0001e985d981002468939964f0291423930560a41f0188892c9948bf0d88f8631446b452883126001e985d, 0x2b0218a02cf0b20bd5d3760a20bc002644de0bc178008d060c430001220281708c01ef81ea4dd806fd663a7f8e2834f62552973e8163d70868814ca3514eb29771930ed1483400011803df03d410c0140505d2841a1ebbfa, 0x7dc8c4498000d14444880a05c231f680f7a84f1102214382805b4ba43497449cca7b017663a7f8e2b0a1b0a705e3a4098221440bc003e07a937910bed7a6d69189d47dc07016160144002921f681331c17c3612600017071, 0x118fb407be07a828a5522e7d71c2530a593ac84634fb0380b02181c0007260d4141382940002f0d02440502e118fb407be07a93284995a98e4810a4360e2500513d839e24c004718ea370ea3210583182181c14400007cca, 0x7a0f551a8a791b4461d9fb4d42d81b2ac18c3a80e02f278885a98497b09e059a6e648274ac15f0380020a16220c63c1780091af411ac00226ac566a780380004880a0140000502e0384828480a0001a01782d1267d93d091, 0x5d4d404091e74e2440023546cfa44600099403dea3e09548d40502d828815128688d4230fb24997b0acf74ed3b658a4e8680010aa212bd1180026500a40a0b407bd47c12a91a906356879ea9f68540715e8680013386e46a, 0x5f04ec1715826806d3534c5583180d80001403dea2201232e84980001ef51f000a4132a91ac870d08811089181f2e8340007a029d1a93c442f6105caf1189cc24a780a29b84ea9704e175394fa8120b88995618c675508c7, 0x9810280d9f77ab4417c0a24d43b15601b0010ee0011a53e56017410067029059483ee28aa003e33d3d02ebdf14400260400828588835010e8bb451000414f411ac100670ec53a0b805365ec26b2353022280505a449e447f, 0x92000e34fb5582881b0151eadadcad0114400073c7b6642880020b4d6829ec3d046a06e6593c7ab234360a2154851fb16c94c06c0026026e2a80020a7aa82dec3d017d0d4fbc2b3f7020768a2000829e80a746a82e013d8, 0x190200673d8804a010a0b16ce5b0ea0910009e8670ce000f411a89d1009b9b3b0a264070ea3428566851c8c019c0020023587629d4b95f04ee58ac1ad1900006326a7a08d61d8a7093341372781662c53bc02648274ac15f, 0x868a842604c00006dea4cb7aa9e9e808c00af805511a800200674c118c338003f62d92986a8008013008d01b7a932c02bd57a02313551116c2893c051982d9c488361a00002491a8013ec6326a7a0f51f00919962a816bd5, 0x7aa29c465114d42d8510d0098851ec1f619d0254b85d0980000dbd0118f5265bd5a222d9350a746a015f00aa279302000d53ec9e8672971901302e8c651863a43c2a8681dc179025461300008c14e8d66040052e3202e8c6, 0x5583703b89100003c05209098f51f04aa46a44c344c79b94469709305a0b853c3b2b05013505d52e2001b0150eeba840b671442880002d7a08d66049d182f6215a0b1187ee0a2256681dc0001b7a932c02be0235302003d0, 0x3dea3e00148265523587629d3502e2265603405d98ea5e6e080a225029709305a246354707d66150ca176ec974ddd3e38d3ee60b1493ae18609fb8562440000a41203dea3e09548d48986898f37288d2e1269a851091, 0x3f331e0a1423922440000a7a8f80078681192aa583e92b92366ecc79950e65787152e1dc0000a01ef81ea2094d52a91a8a78762459d0270bb328c3868a229e9663ff8014b9922711272da681e41000d8632f00eeb645a868, 0x954602581544f265cc0800f5e46c754ff1c4ea321058318af3421540003402d91af811cbea484ff8050770953751580f7d2570a13d41192a848c06a3c850fca3c82913049a438862880000a01e8a102cca1260020340e, 0x8d51c10bc4c4282a8608aa000f509e4cb7c130200214154824674cc7d3036044cd0b731e6b4b9941310550007a88265848d118fa66e95c19d0e4254ca0e32bd4b8ce00132c02cc72847260a8c819c0026593c79f07d110c8, 0x19c000050aa0472bc078687d257016877285234254dd809331f03d4106229389483d08e4511547d51aa5b156456e59f71ad4286046800005a1a24680a0ee12807be92b8f51f008c9553766633a4ea2291cbea456909ff0a2, 0x174000c82a51d218d9d8aa000340050aa95e03c343e92b80b43b94291a129ea3e01192aa6eccc8d52d8672147dc8adf5239134af430c1440424e21093000340078687d257016877284f51f008c954028671c91830504d061, 0x7aef55054b03f080a5a96211818d1a143a2aa521e23a866851f7cd143ab0df524349b16031800118fa4ae2b272d3105c02e98eb0a1c91a0c698c3180019641a9a98f5a00a1cb91d106701a30aa1702ea128b8000351300ba, 0x4e2550b28911de3706080a0005716151a23a5167f1561220003b80a7a8f80078681192aa583e92b92366eccc05a24c48c061452750f1f91352d6ab41440418e0e863000af41b0630c60023510649463c3d4ce2140146e3cf, 0x4eef55e7ccc0eebb0e80f12f01dc002c57d28283b8008354d4c0bca23c1a0004d31d218c001f71827ea673d501e001ea3e001e0283448d999010463e99545725807709418c9e2204432ea0308823a42d370a852f2bc11852, 0x23a700550369982d8fc5117aa230003d0a4282a46bd7110000a100a8347243b8a58287952509a0ee000a141a0144f00789a11463c7796923a18c340dc99c1dc1b4cc16c7e288bd50ee00005088320a951ab960deb2420842, 0x90c9409fc8868b224441922a41a8002813d62200044889290c3d0000141de4ea1e4421e8fbace7aa8283b8002840284d08a0c30508353531e3bcb491d3800644423544b0ee0e80c0f4428460aa5660543d00020c268c78ef, 0x442acd660163dca9439b9661e058000778d4508051f70d5024e4c15182320350000147dd3bcd93d05203ba202848796712570482d35a0a0950503507945081115a6a8bd10e2cbee7f8978cba430f47ce2111944a37dee505, 0xd4000830614f30a5eba3507218400106814029c122888496d2d42296c87deb9161369a8308002841dd1046a0d4268450618287240b4480f263d5e96959806559816001122255350f2000a10614fb4c40c81602c0020549d, 0xd40020500a19ee08309fa0d4f543ba2888689e1dc100732d9eb8ae22c184002798550b91aa9c0ee0020500a19ee08fd3d50d53e27b1a45992d853b4482006513ac1844fc90329c0d4000054f585caf42511640881a5b422, 0x9b27a0a41423f48293fc488530ba3fcf63485ce3a3f2106b181436d988c6c761016441e40000a0d4f550506a000f520510346a29e081a4974f5c5f1f70d4000678610d40da5b9a420629c3080082089e1141ea076092e345, 0x580540a3ee33c351422907a030b829990411a8790f49acfe84a4d5052828ee9eafc96487900005a082350f2f700540a3ee33c35382290f5e1720f9f13d94e3f57e45d51cac15761783d00002d0411accc015028fba77, 0x46a184a141b3930260514800d05125cc258c47485a6e1506901a8241833de00006000508309c902d028f414896f2d90f8c182846925bca9ef1201408423a20d4886a0000280b40a3ee7a0a414219e1843507943e4960a061, 0x2a662c48e8b32082354ef0288ebf29a60d5d4b8272c6591141e8b81e9d709961ac00760135442100046c946c303d00046b0280524b9851216347f23a42d370a834934e7bacc5885cdd4b9656c3b080b220f20000b410, 0x598229d4b509a60656088400005a05148284184f4400302028354cc5891d0fba779b30260841b00c1e450a3582a725cb0888180a02131b68e3b04500032ce5a662c48e8b313bb8244507a2e07a75c26586b001d804d51088]
private def sub_c_0_6 : List Nat := [0xf026586af01964bda90880005080b40a290028fba779b21860486a9990420d8060f22851ac153927a166400302210419a41760d4440840000580540a3ee50830c093930543541b00c284a42779b3332080793d1000c0884, 0x9b218604ccc82106c3c8a146b054e49e8176e58cb08898021c1abca050b18c7b271d8c816c86e10e001c122283d1703d07810ec684508c10e0006a47c20e23000031a562280041b9990560498150cbf01ab8244507a2e07a, 0x1405a051f74ee7a0a41420d53320841b00c284424f69a73dc8e88310e31c453969881bda3566b0a6702887f5ce018000881d4c9d6f98f0e712045000640b64370880002100b06a00d3da69cf7106474a140a290028fba77, 0x78c18510c9d8107f4da16fa031d17d4a09fc024000099b539c2548d41282e013d302d028fe9f7810f22814f80c20000b20b7a7292051fd3ef0a00b0007a932a5206b02c000a10160c201881a3514e296081a497401800061, 0x7aa1b01f840228160308bf9a0680f203618a551acb178ef6101f80093f2849c0610001f8200400009b493840000100ef89407ea344006e6d1388a38366b2e060003f00082d053d802c0002501601282c364da7a739c8ace2, 0x40c8dcb0581591d0a70ef9c4080004b385b2464a49692e1600000607e029108cf81440dc11e83ee9ddeacd9414181ef040000029e940801205819ca443c4581805f4d4045158a607e9741f800416829fe4024d6f41ec15d, 0x70884e1a8203a0180352c20be3bcc786b8920800027d0514c4a150121e1ceb930f72ca941b181794468358007206e8374230d40023a1901de17c3000023738a1b05f0000180501670850a049a44a6f6273a081e29ddf33d5, 0x9ec7a26ac778e93ac300002840826606027888435c1a83617cf49f80c74b83451199cf54100002840289e22183506c0798f1de1ac0002000c02a05103349040fbcf590005832860000018a100a9746909e22183403c0b3de, 0x42603e1a86a4a6b08e805f1df1d0c7965892c20c4cc42441c0cd80f0000180503f9741000b3847bc18109c352850689e00f8120823b86a3a01b1fd2777ccab42c0d90682b1cb25f8e95047785f0d40002000607e08205103, 0x4140cc0e8677c80740048301539c1eceb79e534b503503ae040e80000c0281f80f04102881c100c07de404f50ca0580780001f3300303f0405091086b83506c411e98760800000607e508054ba0810680b3de7084103013c, 0x24a02c0040a01407467b823ee7a2084cc01e01a7acf68e8b1008ce79013ac058330160000880b2dc0440000a9b60cc08ceb09c0440000a8147dcf441099803c0314281306e4181d9ecb100594d07a19c0e80090702805065, 0x46a0840780001c0b4819a446b2ea0800b0000280300f0172de5b21f972f4a0420b4d6828048333fb008ac9169069aa15cc494081e6049d9f65040300001e018a14cc016881e948306106d0f00b0000180540a03a33c05c08, 0xb092e93bc90a220740043b00abe05000e2240684182701733867949008e5816c4592101e88a7724c5d26983b1e21a0ff27d088a894206e016001662c42e0a881a011000018028cf01c0b40521f9744480b01a23a20d6100b, 0xdd4e84fd068006661fe974725644140020013c06e5e002c0000688a01407c90a229de6cc7f99833c0702d014880294cb99c0587881a00847441b960c604405a353caf41615212129f4e827f088074020000480d5b3c72, 0x1c03e0823520628605490a2233c050f704014459b67b0a0045db47002001ea3754ef02860cf71064742ecf60401fdb39d01b53f400d85544170654106952e87024c88eacc64820000175458012823c40a2e769232990020, 0xc0b40200e01f0411a903143330028cf014692698350024767bacc5882edcb0112e13ec0080000c014021a406a0b66980e01f0411a90314324288a7799833c0500b002b30a73960225c27d801000018028043480d416cd3, 0x803807c1046a40c50ccc5cc04d5d3479a6ea41d8006d0c5662021000018028cf01f06e0a80e3920280240a0230411ac90a229de6cccc05a7401a3e4a0a888974410f2080003d38127f80880000801816cf69ef34c05800, 0x753c27f0b80740000400c03807c1046a40e6602d0140044180b588080be0503a0144598210020000300e01e0120800101401467c0a0222a13710b3fc0807888346a40e485114ee0842887f076b327b0a30400000302d, 0x814016485114ef330050018013027b00b23a20c9c81d0260813c0500423c444001000e5a6234104200007ccc00c01407004820006004f60164740540a1064e40e81306a4686781146a40e485114eed9c2887f0a02a478820, 0x812f4e5d01506d0520cd0c1cc8151285600c090d59bf96c54c0580f01600018d1c01e0006a4671c802c0026f36e0180048d428f826d23586a3b4fd9fd8560100000a00c00505a6b0a00040000605a0100700f8208d4818a1, 0x9e42548d4129aa888047a702666a7a4107d93a3247c057013a4081e9c615806add24e48c199749cc0200010057207ccd7a6825355140169cc70ce68290668620544a01a671ab37eaf4a9d0387e018002092b903e8a4cd, 0x2b2010000010140240c05b01d028198063d10210f8397c20e280bc100c001ea20a416f6135c0a3fb022144f53eef3dedcf4902fba7b21500cd604926a9a130030935558af86d03c2d8018002680b4018000010ba011ef804, 0x14e832a9bf516a8f44538601e0020505d7bef4cae0270140e67a90303407cfb9483f53d25f83701202c00062a620a1858090000100080a01cf49ef2c70b6f9a469f70e5028dd06e4fc76803000002028020090b601a52016, 0x1e000008060baf4cae00401502a0800f8012da4080b206f5cc400b001028008060baf4c138040153dc8d00b05a03cfba490ee03c0000100c09e7b8812b90420543b0baf7de98041f2028169f73d09253baca9e83ddeb837, 0x1e000008062b80282ebd3008b391082d3ef0ae88d2e0d887a4ec3b1f209c040a701f4e40ec7203e0d8040006423a81789c9852f00f800598ffc9d2e072c074002c43741b93f0f0ace2048d2a751403c078000843a8b52a6, 0x160000080a00882d040067a4cf8230080001742dbe600c0000080a0080182ebd3016b3804198008000008060baf4c0215c1f209c052ce4433268886c05b0d6971f78560201bbc61ea5be3a16a01f1c9c19d30100001898b, 0x14046048041e29e028cc141082c008272b8c561dc0f594e585a80f1eedc4538815d431c0a9a2642a841ca11028069fab9f97a074b780f0001f8e201d000b325b14e6a229c078000020280220b4100180415c81f0387bcb6, 0x140110420b59c02c0080601057207a778012d807cba2f2b10373e35f12d4078000140110420b59c0040301101009e3a16f23c57207cb6800b321580f7af33827af8530510ce1e401e0000500441082c07bd267c11807800, 0x41082d6700b00201808c090105701381d05af5c314bd997339cd16f824478b1cbf03a0000500441082d6700b002018088082b90ae07c0959409c9e4ba422069f6bf50c52f51721a4705bc8f4bf475131f5a413f0b0c0e800, 0x8911d63fbf37d666d1ca2e244fb4c523d3dc03c000010105701380a00882d0400659d02408c0f85602c0781d4412dc16bd757a18a5eccb5f1188b7c758287b88f3880ac896768b98b60805e80b00039d5c02000003c05004, 0x3260840007e3720800000f0020280220b4100180415c017028ff42a0230b81382d7ae5202984f23492e614bf03a000050044168200400100c02e0501185ca70ae1fe854b45650274ef3650fcb796c83816bd757b3dcf42f8, 0x1e0180d112002000050044168200080601057168aca03a845fa80f01702808c2e04e5211c821704f541bcf80132fcfd0060000740500100882d04006017028088082b8b45652117da86e1729c45cfd41385341808226122, 0x180282d00887e4851101c0e51a95c441028508010145f1f21fe98f0261cc2e0e26780400005a0110fccc0720380082e0149ad0526a0b80180000e00a0040515014012d7c26b41406d354d00080000500100882c04027, 0x32a760d89e85c678078000020b8054fa8528d453ad10df4e4058000033e8051d000c0ba3ac7291a9e0dd06e2a90e1e18080000b89050900c0000080a00a0b40700444087c1cc0a9208d6888060107ea134c7abd0a4ff004, 0x4ee02e052208d406a7d5098e49e037154870f0c0580005c56a6392086d1c838b62034000051d0008004171484927e80585d2b531e1b3827b61c51c86fa7203d674cb99c304058004ef3662447f0080041741046ab19a585e, 0x6ceba817820344035d100d0009bcde82f000018170636ce1443fd845ce04c1080000800417553814b389e4e003a000040019f4028e800605d23666277016a1d1a8a77cabb0378f12f03941b863b08d9c0d8000147400082e, 0x3eef4e0522101a0000200a010035041f77a70291080800006d3f8080033e8051d000c9dc05a8746a29e1dad55a2b29f6bf59748692e88603a0841b85979f5787880d026a85520f601a001e7a1a4ba9dc0302e7861fe60d6b, 0x16cc841b0c6ad06121581f010000068080033e80300405c02805bd75213381aa3514f02968af80de9246dc2a03e06c000080033e8051d005c03405a8746a29d6aad15941bdfa9d305810cc999211d1483b00d00001005208, 0x8e403405bd799d028819fa46a4197c4142880340000a3a00040302e01056a63c360e21be3900491b444cc2083ef0299ac6a1b82da0583646a07e1580d000028e800100c0101700801a06e46d11330820fba7f7a702a3549d, 0x14568379d000c9dde780b042d9c2887fb08ba1738140160013bcd900202263bdb79e02c06c360e25682e80405c02a6703581440ccf1484927e91ca3583512007c35a811fcb400b0000041700a01056a63c360e21bce8006, 0x98204eb3bbf036176b528e50a2d40d8000689aa9c998026efeb3c8ea4808abdb90877305e99888150ad1084217cc85663ffa0c7917e1f82d32fc13d732de06c0026a0260d2b39822fc03c0000105c0202ecc786c1c406863, 0x1a0000200a4107de05220442f60058000080041700a3a00202e95a98f0d83886f01a02e46d11330820fbc0a4404f19ac0b16c8d65d42b57403c0d8080012381a26a72006e495290360013503491d49011198af6e421d8a7, 0x3a0025d3d0422fb5173eb3da64cf382c1e60d15601b000020058010148801c8a18145711abe498e0461cc2e0e2678078000100341c97c46a0340000801601000bd57a0f62af23559d31e053db9e88e5fb3ee86a95918bed, 0x169dc068f101ef55e823514f0ed7c1580de0756713c99d00c60c3585606d6885d0c6084340343912f6c236bb0a479852983380340000105c0280400f7a029d1ac3b2b01bc05bd55f0034788048150400daca86b31d1cbdb, 0x1b43ce300667da79d171937d60740000105c02a1d8712b01bc0680600933297407a229ddebace5a332e6705d034f44609c818eba8408e00c52f4619ee6d606c0d0008f49bc4281b0012357c3d701e0000400100c0101700a, 0x1a03c0082e0150ec389580de0200d02186b00ccc06c4114e5ec4c905f31e1881a000851fb4a62d852c1780001006a8a00105c02a1d8712b01bc06806008076670dc8d40d9eb81f3ef0ac108000114500680100c02a393d1, 0x147ddebbe498e044918110000340400100c0101700a8761c4ac06f01e06a054103ee52124a777ae0868a01d06a36e5bb2103e318588ec8930aa1bbcb0ba259258e9522bcc1400f000028021f70030d56523998f0c410800, 0x5c0280400d01e8d5dd3d002302a3501491a1b2634720100000400f46af4008c0a8d4005dd15c01a0181700a7aef9263be7873508788719881bd574720280d00d3bc0a2050003ba21ad340d00001003d1abd001a00403004, 0x9815009aa397eca845dc3518d3ecd11ed684034000010100366c00f81504010b840100000080d9b0021ef3d244284e1ab84a5d03e88cc77cc03c000087a40100080a4a6118e84c77cc661041f78148819ac0b01a00000806, 0x3d0028fbc100030ecac20a416018174c733f54e1526a06e03e5babd3dd1209800f0000280420a4d60041704c7aaaea8800f0000280240a3ef0400082e8761c4ac06f01082905c024d60181ccba02cf557c26a07d341edcf4, 0x8287b8e4cbd01e0000200a8147dc07bdb01a8e61a80d0000201980d81001205249828724008063d1041c300a3ee0ba1d8712b01bd0520b79ef967a5104d4fd950a0e0220340004909804400008066036040048149260a1c9, 0x41700a6c80100c01007cc79b4f4defcc97d08850f49d86b21c1d3d58291a90322540854e2fc1383caf55fc899112186f9198912f4f71629da03c0000d01402135a0b002018020fe79ef951046a9968799a8c185720cfd9c8, 0x600180000108a0100000a0020b8020084169ad050069b136a63be491a1b0fb80b4d50282e33581a0040000a0108280080600803407c8da227dc05d2e85720e861fb038af60a10640c54cb94357d68400300001a0280420a, 0x1ed360d64d2986528e8116309413ff8005f57b80800000646a0900c021108107b08d0fb40900c00000a097a078e0448302e87a5232c46850ea9c446cc0320f80800144646a2000d2d81849000c0000200191a0945594c, 0x201246a094d4018ae23546e515e84aaa0b369f3c398d4fbd3c0512644acfb2198130a50f49d43b18c05515a40a88634fba76b8041ba035202cddb910da018004c58f6e940580000855ce3535aa0e040400a0000c404008, 0xa40034058002002dc8a80d0000040214546f234054714ff552abd2018c04d5100b0000051023791af72553e74107d93d3ef2e302614a197db2750ea3b8289422c1ff0152da9cb219f6028005119214ba46c2083ed9805000, 0x5960ac2f03c550da47505183851d2485f892a248080700001000c714feb59c85151b102c0780000800496c8d09a3893d00b0000040300b7a42b51080600001000806a23234ae23528a02de80b6446a4e38a7f045492919c1, 0xa26fb4bb97105895653430028000598b1023010088009862c808800002010a2c8d08208a9254d653070fb948a86b04078000020100351191af49ef13d25a2b50900b8e29fd6b00fa72e428ad2000edd22b32359314a3a173, 0x46b552905114ff54a484712b801807aa2010044040002b88dd1b556827088fc0ea4530a55b4140c80440000100828646a3728b552905154ff1c5512c928e319660b3256045808143ed0a4fc097010020003d37be8867aac7, 0x4f5490a295c91b3d6ab00fa727567dd2054403c0000139d08a0a22901e0000200100e5151ba3591b5500400faf8020005115269fea952e2b924104c7146f4569040554431aab8119eaf4e049f601e0000200191a01d1b945, 0x46a514042937a148d6127fa40036a18070000100080728a8dd1a95c00d234043dc7ce822921f64f41702892b01f50e89ac13205d698828106b2db98113e2178630c065c66c04000a40401858110000040223546ef9e04848, 0x18c5d56583c054da44027080203c0000400202003806a23234a615b920e2d1a4f5812f4cfb00d00001000c8d00e9a90480646a8dca285c7a1369f3a782647d93740913a8ca7ad813ab456903a40100000200100d2340395c, 0x5cc50c404366d046c0b80000201288c8d04b2da483ff4d500271b9b01f1d0a181428e0580052e9240500a0009280985a3683f672275814000004020b70beda18acfb0220013537e01e03c004b6413456901e38aca89ee4fb, 0x256f1da394e6a006a4a014168b040c80f0000100081691a095ffa6a80138e88b9b01f1d1661479585380b81a02c0025cd11a5d2424901a86d0144136862a718804ebaa67eeaa81a001036044943f62d00d0009f6319e3b41, 0x3c602006b9b4d4018cc132256f1c94d43464ab1a3bff8e9505559e89d67ec4c01602c0013daf702c00002001412f40f1a6a562ecc94a0b0280000080400e0224680d7369a80351104ab31ffc008e92d807ce392124808816, 0x4ef008fb00d00001000c8d412f40f1d1100d4b83a94c4d4ac40a353767292419f64690a804000002825e81e32860465205102801c000040032340300741202006b9b01ef40f18140a2058088060000040248d00e82407bd0, 0x43f2dcfb42a852af40380000800688806a5d234a600796c0940380000800646d1100d4b8a639b0ea9a904bd03c601c04198256035e3929a86ab23a0db6be7a2989ef00e00000a6a4128864eca4906ab11a42a16203406800, 0x85402a5e88304eb40c80080000d11ba36a234901152e7ceda2a9515a4302e93c910140000080446c5151b807a2201a9748d96c87e5bc757cf45005208a489eab7513a2a754040000034440352e91a82403a3746cf41f3cb6, 0x193b80700000646d1100c0141680e92087e5d23728a8da4880700c00000d46a504569000700001000d1191a01a97007010f49ef0ad016e11092d686878d1f0060000040200700d2351b94546c02111a937a148420a7f, 0x28a028ae1470266faab87fa77591f13291e30711cbef2e2909fd80a0000040353a4fe022a9209a2af3d1b23781f01d674813f15961486201400000806a748268abcfa408d8a2a37afd03a90d2359d204ae42785418ab0808, 0x46c5149500a88a0b613149142880fc407827070ae2273bd458f51fa28f104099be0ff59005883040dccc480d71c028001b13220340032ea7d339663910160000080700801a9d2098e29fc9555901154a8abdba408dd1b439, 0x27025e9c0f016110ae0510fed260080f6311d475883142ad9542df0e802000401640036600c7a2ad01e783501e00200b8164023e600c75cc03400035048e45b3acc0160000080600e0129d27f01154a38a09a2af6de7d20, 0x4924160c30301e00002007002018050340265714980846e8da1c94572d5c2635660a2f15d43d729c18eba3140160000080400c5146f2880b89e00500000e0180080446c8de8ad20a74f3d04c714fe022a900a5110b812035, 0xc8de173d3812a4c0423628a04c1a00f4f01b93f96b8022f1f2327aba1a4f080f0000100300100e0d00995c46f0ba04a930108da1c94578b55debbcf01e28669d5d82d438f0a2983d1703f899982f8ac287a5d469c07800, 0x52602d04a6a5100293c06e4fd4160082702403e7ac0f0140001b0156d480007800002010032930108d8a2a3785cf4c05c0f96c87e5bb057af1d5440244f1396828270160000300146f0b9e980a016c140780b00001c00804, 0x46c825e800b96c87c0900b000018038040028d904be47a0f711bcdab0d5d93500a01051607c07b027ec50a950fe1b84ed134dd0023a4812640167cd536d105a871c845307a2e1cc75ce380580000e004030040108d8a2a37, 0x201c0300446c0295a80b46f0e4a29470a24a858c716d8f700880000c0040380446c0295a80828a04c1a12a37d5c43fb6f01e000030010148d8a2a374129aa6d5767a0f71f25860165702e2b52648c93709d01600000806, 0x80f03c2121ea215940900000e0100300101e5701380b0140211b14546ef42075218e29fd67407254da28e87f02204eb8bbf8029d99b011000011190e11e2e05508db022000030010080291b14556a03d64811800b0807800, 0x46c5151b8130680353c06e4ff5c600bdc7c86b6aeb59ad2784e940f80ed6c2116a242ccdb75532205240680000e0100080606804c0880f2b809c0580a0108dd1b439ada4a83fd7101b006ae81201a001f2012aa4048003cf, 0x3e231dcb2fc694db4ce11e6a004c0000100801c0900d02203c1380a010516731d889adc5cb08faccde150cc0026000008070080340880f04e0280423628a9e03727e98d005cb1d80240000380100c0100880f2b809c05808, 0x201c0200f2b80440680b024492038270140211b145026144950b16e31c4e42a13e3304408c772cbf1d036d338479a80130000040300700803cae01101a02c0912480e09c0500846c5140987f6d0dc638cfb3902048d2a1, 0x698e609080a0000040200700a27c0106e4f0514418275160200000700c0100094546e0200500b01e09cae01101a0489240f80eb3809bff8011d240b7800af3db45530127f0e4416537439b6a291f406e2e38e75c01400006, 0x9e802c000070020100300513e0093c06e2a9004a2808a2a2bdf280800001c020010108dd1b00513e7466d0020dc9e2731458780280400000e0040200513e0093c06e2a90066623628ada86dcb73a6c61cb39901468805000, 0x801c0680800a27c012780dc55200ccc46e8da1c9459b408e57c3c7a6f7df437d2b836e5bb1d564029cb0836c4028000040020180400513e8de8ad3a1a32bde9bdf9e8034000040020180400513e8d91bbe41a32bde9bdf, 0xaa72e6031f98108840453138f5400529b584eec050000b60981c3c60140000200200b3ac87cbd2ae0200000201c0140000400e0040323600b3304f8020dc5500400b014349ec9fc7a1451628da43e7841685800400000806, 0x54a0440880098031c07b9e102044000c71b6bf16838706403c001f938e02007000004004038060081d5efcf4a2a50e8ea781633fc058db702034003ff9025dd6d0db1e8ad1914fe0160000200600a004010757bf3d0a1d15, 0x640082540c56e6e7e2915e02400246cb44eef7e1e3e89e92b013371103506750c5162241801a2698e7c908120000180080200801c9eccc11208e57b557d12c4068757bf3d28a9439815064eb969580440795418b12c08800, 0x6aafa25880d0eaf7e7a5152869e058cff01604a25cc101e03c0048d9681d53b8122862de1b3cf7b6f96524f42372b1b93f762a082540c56e6e7e2915e02400246cb40ea9dc092342000621b3cf7b72927a54ea82dc9fb882, 0xc0100893d99822411caf7d0d540180a0eaf7e7a143a2b0f2a9cb99633fc090c556424196416442852043ef9a27e6593d6026b0df54bc5a1110c6a453244091eb2f0240006a0ff026000038060040040213d99822411caf, 0x43d27407cb5006000028070040040300427a22657be80233303abdf9e94565cb5596208c079430245507eab200602a1e5534428790a408658fbe689f9964f5809ac37d52f16844431a914c910247acbc0780000a01c01001, 0x7ca155054cc0eb3d0053ef9488e60b24e454f3df72157fd2050fcb742f0222acb24b741eb0c57886914068007befb91980a000008020050020189e88995e08e660756aaf7df40039633d0a1d1597354c0500d01d04913416, 0xe4f66607511208e57803468401e7bdb7cb3d2524810aa029f74b0414fbd0aa3982c9380680e3f30210dc5701e96ca7d4a98046aa42662a800c0026408e03c000018250191300e0000100080600401401a347b64f444caf, 0xa264a6582782a8330058000020151a143aa6028000060080040100727b3303a80325a56e5d03602b44257a34a2b1b9aabff962c000515400600246cb40ea9dd663ff3c5204a1a34600f7df40c50160280000100a00803004, 0x47a04406000004011e138d086044000010040425200f00000402802017018f1a4901506a5200d00001400806004012031e301d05924c1a014f98adcf401682d35a0a0293c40580000c01c00804006008f19e27cc56de7936, 0x8240900c0000180080e825018f180b01a03d1a143a84f540600b0000300900c000008022d6022048000020020104492d022000008060040100794346950904cb041480a6643c0ea8864ec0883f2d40646e941110e9b96, 0x261b869c743c48d00517a83804c0000600401c0080300803535a0b97333070b601a6a28aa4c076ea0dce8b70be76009800008009ffb6001c0000100400201c01cb9998031e912d09a38850a204f01b9452959803c54180d, 0xa1d3d4fdc1e812021024bd0c53b62e3261f82906b8780f4444638080000100100301c0365c813028a540980000e00c0300100800a6607f0dcf0289c743c40281341c6d0c7c0a00000e00c0200200201806cb999803105d76, 0x96082a4080d998f956b95443f39857c0894017c63b9e368dde5e96789002c0048da2af3df2ba1070034000010040125cccc01a0211000f0608d0a1d42010000030050080080080e01b2e6660132b62551a1430140c20b41c, 0xc02c010040060068a9e3a74f980815b0ae7e406ccc8100390f80d0009e246a770dd398aa401113454f1c367cb018578383f25948dc285a0ddc1400e00001800803004010028070160228a9e3a414e9f33cf02056c07857, 0x4f01b8aa05402200003007002010018029e8f98adbcc7be9e03715477282c660110000040100601002c3acbaa21021ea9f90200000200100c0200180d004f49ef3e625a2b4088121c48491a3d57152040700001a02004000, 0x13128b38050000c4048090001ed360d64d2986528e81166646128211a1f40f1082cc2c03e0c44ca4a0cd2d36f40a4048000020200180b01a0153c00a4693427c965013580028000100080380400c034018010ea56c08933, 0x60100000800c0080080401a00c060957aa00c0001000a014000050060140000300201801004010ee4668030000080380100c02008a346aa1d40286e9603edea8050000340180100402c0380a464a55ff88100aeee0424a, 0xa0040700b3f200400001005020008000020111080100000c008020ea0040000399800c0000e00600c00005010019ea80500001c0280d0095080280000a004a180500001400a3400e0000200f00a0000700400800002ccc, 0x0]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6
private def subTree_s : CTree := (.leaf 11 11 2047 63 3680 66 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
