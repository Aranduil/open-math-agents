import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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


private def autsM_0 : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,2,1,4,3,6,5,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,7,4,6],[2,0,4,1,6,3,7,5],[2,4,0,6,1,7,3,5],[3,1,5,0,7,2,6,4],[3,5,1,7,0,6,2,4],[4,2,6,0,7,1,5,3],[4,6,2,7,0,5,1,3],[5,3,7,1,6,0,4,2],[5,7,3,6,1,4,0,2],[6,4,7,2,5,0,3,1],[6,7,4,5,2,3,0,1],[7,5,6,3,4,1,2,0],[7,6,5,4,3,2,1,0]]
private theorem hmM_0 : autsM_0.all (isAutWord 8 m8Word) = true := by decide
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,3,2,5,4,6],[1,3,0,5,2,6,4],[2,0,4,1,6,3,5],[2,4,0,6,1,5,3],[3,1,5,0,6,2,4],[3,5,1,6,0,4,2],[4,2,6,0,5,1,3],[4,6,2,5,0,3,1],[5,3,6,1,4,0,2],[5,6,3,4,1,2,0],[6,4,5,2,3,0,1],[6,5,4,3,2,1,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 104096) = true := by decide
private def ptags_0 : List Nat := [0x554710004947101001e38b0002f063, 0x4da710004d871000556710005d4710, 0x55e710004de710005da7100055a710, 0x564710005a2710005de7100059e710, 0x568710005a671000526710005e4710, 0x5948100055481000514810004d4810, 0x5d881000598810005d681000596810, 0x49e810005dc810005da8100059a810, 0x564810005a2810005de8100059e810, 0x568810005a681000526810005e4810, 0x5da910005d491000594910004d4910, 0x5a2910005de9100055e910004dc910, 0x5a691000526910005e491000564910, 0x4d8a10005d6a10004d6a1000568910, 0x526a10005e4a1000564a1000518a10, 0x4dab100049ab1000568a10005a6a10, 0x55cb10004dcb10005dab100055ab10, 0x526b10005e4b1000564b10005dcb10, 0x51ec100049ec1000568b10005a6b10, 0x564c10004e0c100059ec100055ec10, 0x49ed1000568c1000526c10005e4c10, 0x4e0d10004a0d100059ed10004ded10, 0x526d10005e4d1000564d10005e0d10, 0x51ee10004dee1000568d10005a6d10, 0x5e4e1000564e100059ee100055ee10, 0x564f1000568e10005a6e1000526e10, 0x568f10005a6f1000526f10005e4f10, 0x5a701000527010005e501000565010, 0x554618004d46180049461800569010, 0x4d661800496618005d461800594618, 0x49a6180045a6180041a618005d6618, 0x4dc6180045c618003dc618004da618, 0x5de6180059e618004de6180049e618, 0x564618005e2618005a2618004e0618, 0x568618005a661800526618005e4618, 0x4da8180049a818004d681800494818, 0x5a28180059e8180045e8180059a818, 0x526818005e481800564818005e2818, 0x554918004d491800568818005a6818, 0x4609180051e9180045e918004d6918, 0x5e491800564918005e2918005a2918, 0x496a1800568918005a691800526918, 0x5e4a1800564a1800498a18004d6a18, 0x5dab1800568a18005a6a1800526a18, 0x5e4b1800564b18005a2b18004dcb18, 0x45ec1800568b18005a6b1800526b18, 0x564c18005a2c180059ec18004dec18, 0x59ed180049ed1800568c1800526c18, 0x5a2d18004e0d18004a0d1800460d18, 0x526d18005e4d1800564d18005e2d18, 0x460e18004dee1800568d18005a6d18, 0x564e18005e2e18005a2e18004a0e18, 0x568e18005a6e1800526e18005e4e18, 0x526f18005e4f1800564f18005a2f18, 0x565018005a301800568f18005a6f18, 0x49452000569018005a701800527018, 0x4965200055452000514520004d4520, 0x59a5200051852000458520004d6520, 0x4e0520004605200059e5200049e520, 0x5e452000564520005e2520005a2520, 0x4d472000568520005a652000526520, 0x49e7200045e7200051872000458720, 0x5e2720005a272000460720004de720, 0x5a672000526720005e472000564720, 0x45e920004589200051492000568720, 0x5e2920005a2920004609200049e920, 0x5a692000526920005e492000564920, 0x564a20004d6a2000496a2000568920, 0x568a20005a6a2000526a20005e4a20, 0x5a2b200045cb200051ab200049ab20, 0x5a6b2000526b2000564b20005e2b20, 0x5a2c2000460c20004dec2000568b20, 0x5a6c2000526c2000564c20005e2c20, 0x59ed200049ed200045ed2000568c20, 0x5e4d2000564d20005a2d20004e0d20, 0x45ee2000568d20005a6d2000526d20, 0x5a2e2000460e200051ee200049ee20, 0x568e2000526e2000564e20005e2e20, 0x5a6f2000526f2000564f20005a2f20, 0x565020005e3020005a302000568f20, 0x4d4628004946280056902000527020, 0x4d8628005966280059462800554628, 0x5da6280059a628004da6280049a628, 0x55e628004de6280049e6280055c628, 0x560628004e0628005de6280059e628, 0x5e462800564628005e2628005a2628, 0x4d482800568628005a662800526628, 0x51e8280059a8280059882800594828, 0x5e2828005a28280052082800460828, 0x5a682800526828005e482800564828, 0x564a2800598a28005d6a2800568828, 0x568a28005a6a2800526a28005e4a28, 0x564b28005e2b28005a2b280049ab28, 0x5dec28005a6b2800526b28005e4b28, 0x564c28005e2c28005e0c2800560c28, 0x5e2d28005ded280049ed2800568c28, 0x568d28005a6d28005e4d2800564d28, 0x5a6e2800564e28005e2e28005a2e28, 0x5e4f2800564f28005a2f2800568e28, 0x565028005e3028005a302800526f28, 0x4d473000569028005a702800527028, 0x5da730005d67300059473000554730, 0x55e7300051e730004de7300049e730, 0x5e2730005a2730004a07300059e730, 0x5a673000526730005e473000564730, 0x5d6a3000516a3000496a3000568730, 0x5a6a3000526a30005e4a3000564a30, 0x5dab300059ab300049ab3000568a30, 0x564b30005a2b30005dcb300051cb30, 0x568b30005a6b3000526b30005e4b30, 0x4e0c300059ec30004dec300049ec30, 0x5e4c3000564c30005a2c30005a0c30, 0x49ed3000568c30005a6c3000526c30, 0x564d30005a2d30005e0d300059ed30, 0x568d30005a6d3000526d30005e4d30, 0x51ee30004dee300049ee300045ee30, 0x526e30005e4e30005a2e3000460e30, 0x564f30005a2f3000568e30005a6e30, 0x568f30005a6f3000526f30005e4f30, 0x527030005e503000565030005a3030, 0x5e4a3800564a3800496a3800569030, 0x5a2b3800568a38005a6a3800526a38, 0x526b38005e4b3800564b38005e2b38, 0x5a2c380055ec3800568b38005a6b38, 0x5a2d380055ed3800568c38005e2c38, 0x568d38005e4d3800564d38005e2d38, 0x564e38005e2e38005a2e380045ee38, 0x5a2f3800568e38005a6e3800526e38, 0x526f38005e4f3800564f38005e2f38, 0x565038005e3038005a303800568f38, 0x564a40005d8a40005d6a4000569038, 0x568a40005a6a4000526a40005e4a40, 0x564b40005e2b40005a2b400059ab40, 0x5a2c40005a6b4000526b40005e4b40, 0x45ed40005a6c4000564c40005e2c40, 0x5e4d4000564d40005e2d40005a2d40, 0x5a2e4000460e400045ee40005a6d40, 0x5a2f40005a6e40005e4e40005e2e40, 0x526f40005e4f4000564f40005e2f40, 0x5e5040005e3040005a3040005a6f40, 0x526a48005e4a4800564a48005a7040, 0x5e2b48005a2b480049cb48005a6a48, 0x4a0c48004dec48005a6b48005e4b48, 0x564d48005e2d48005e2c48005a2c48, 0x5a2f48005e2e48005a2e48005a6d48, 0x526f48005e4f4800564f48005e2f48, 0x5a2b50005e3048005a3048005a6f48, 0x526b50005e4b5000564b50005e2b50, 0x5e2c50005a2c5000568b50005a6b50, 0x5a6c5000526c50005e4c5000564c50, 0x5e4d5800564d58005a2d5800568c50, 0x5a2e5800568d58005a6d5800526d58, 0x526e58005e4e5800564e58005e2e58, 0x5e2f60005a2f6000568e58005a6e58, 0x5a6f6000526f60005e4f6000564f60, 0x565060005e3060005a306000568f60, 0x569060005a706000527060005e5060, 0x5e4f6800564f68005e2f68005a2f68, 0x5a306800568f68005a6f6800526f68, 0x527068005e506800565068005e3068, 0x5e2f70005a2f7000569068005a7068, 0x5a6f7000526f70005e4f7000564f70, 0x565070005e3070005a307000568f70, 0x9106201089062010056907000527070, 0xb1062010a9062010a10620109906201, 0xa14620109146201089462010b906201, 0x94462010b9462010b1462010a946201, 0xb4862010ac462010a44620109c46201, 0xb5462010bd062010b5062010bcc6201, 0xb1882010a9882010998820109188201, 0xbd082010bcc82010b4882010b988201, 0x944a2010bd882010bd482010b548201, 0xb48a2010ac4a2010a44a20109c4a201, 0xb54a2010bd0a2010b50a2010bcca201, 0x9c4c2010944c2010bd8a2010bd4a201, 0xb48c2010a48c2010ac4c2010a44c201, 0xbda82010ace22010a4a220109ca2201, 0xbd083010bcc83010b4883010bdaa201, 0x89ca3010bd883010bd483010b548301, 0xa9ca3010a1ca301099ca301091ca301, 0xb48a3010a48a3010b9ca3010b1ca301, 0xb54a3010bd0a3010b50a3010bcca301, 0x9c4e3010944e3010bd8a3010bd4a301, 0xa48e30109c8e3010ac4e3010a44e301, 0xbd0e3010b50e3010bcce3010b48e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0xbd663010b5243010ace23010a4a2301, 0x9a0c4010920c4010bdaa3010bda8301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd0c4010b50c4010bccc4010b48c401, 0xa4904010bd8c4010bd4c4010b54c401, 0xbd104010bcd04010acd04010b490401, 0xbd664010b5244010bd904010b550401, 0x924e50108a4e5010bdaa4010bda8401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb48e5010a48e50109c8e5010ba4e501, 0xbd0e5010b50e5010bcce5010acce501, 0x9c52501094525010bd8e5010b54e501, 0xa49250109c925010ac525010a452501, 0xb5125010bcd25010acd25010b492501, 0xbd925010bd525010b5525010bd12501, 0xb5245010ace25010a4a250109ca2501, 0x8a506010bdaa5010bda85010bd66501, 0xaa506010a25060109a5060109250601, 0x9c50601094506010ba506010b250601, 0xa49060109c906010ac506010a450601, 0xbd506010b5506010bd106010b510601, 0xa45260109c52601094526010bd90601, 0xb4926010a49260109c926010ac52601, 0xb5526010bd126010b5126010bcd2601, 0xa4a260109ca26010bd926010bd52601, 0xbda86010bd666010b5246010ace2601, 0x9a507010925070108a507010bdaa601, 0xba507010b2507010aa507010a250701, 0x9c907010ac507010a45070109c50701, 0xbcd07010acd07010b4907010a490701, 0xbd507010b5507010bd107010b510701, 0xb4927010a49270109c927010bd90701, 0xbd127010b5127010bcd27010acd2701, 0x9ca27010bd927010bd527010b552701, 0xbd667010b5247010ace27010a4a2701, 0xa45280109c528010bdaa7010bda8701, 0xb4928010a49280109c928010ac52801, 0xbd128010b5128010bcd28010acd2801, 0xa4a280109ca28010bd528010b552801, 0xbda88010bd668010b5248010ace2801, 0xace29010a4a290109ca29010bdaa801, 0xbdaa9010bda89010bd669010b524901, 0x828831107a883110728831106a88311, 0x730831106b08311082c831107ac8311, 0x728a31106a8a311083c831107348311, 0x6b0a31107aca3110828a31107a8a311, 0x8b5431107354311083ca3110734a311, 0x8bd4311083d43110bb943110b394311, 0x8b163110b414311094143110b3d4311, 0x941631108bd6311083d631109316311, 0x6a8c41108b58311073583110b416311, 0x62cc4110828c41107a8c4110728c411, 0x730c41106b0c411082cc41107acc411, 0xab9441107354411083cc4110734c411, 0x93d4411083d44110bb944110b394411, 0x83d641109b164110bc144110b414411, 0x9b58411073584110ac16411093d6411, 0xbc1e4110b3984110ab984110ab58411, 0xb3945110935451108b5451107354511, 0x8bd65110bc145110b41451108bd4511, 0x8b58511073585110b416511093d6511, 0xb39461108b54611073546110939a511, 0x83d661108b166110b41461108bd4611, 0x73586110ac166110941661108bd6611, 0xb394419073544190ab9861108b58611, 0xb4144190bbd4419083d44190bb94419, 0x9b58419073584190b4164190bc14419, 0x728e51906a8e5190bc1e4190bb98419, 0x82ce51907ace5190828e51907a8e519, 0xbb5451907354519083ce5190734e519, 0xbc145190ac14519083d45190ab94519, 0x73547190ab585190a358519093d6519, 0x83d47190bb947190a39471908b54719, 0x83d6719093167190ac1471908bd4719, 0xb41e7190b39a719073587190bc16719, 0x7a906210729062106a906210bc1e719, 0x82d062107ad0621062d062108290621, 0x83d0621073506210731062106b10621, 0xbb946210b3946210bb5462107354621, 0xbc146210b4146210bbd4621083d4621, 0xbc1662109c1662109bd6621083d6621, 0xbb586210ab5862109b5862107358621, 0xab948210bb548210bc1e6210bb98621, 0x9c168210bc148210b4148210ac14821, 0xbb988210b398821073588210ac16821, 0x829272907a927290bc1e8210ab9a821, 0x83d27290731272907ad2729062d2729, 0xab949290a39492908b5492907354929, 0x6a928310ab589290a35892907358929, 0x7ad28310829283107a9283107292831, 0x8b548310735483106b12831082d2831, 0xa3d483108bd4831083d48310a394831, 0xa3588310ac1683109416831083d6831, 0x8b549310b49e8310a3988310ab58831, 0xb4149310ac1493108bd49310a394931, 0x62d28390829283907a9283907292839, 0x73528390731283906b12839082d2839, 0xa3d4839083d4839083d28390a392839, 0x9c168390941683909bd6839083d6839, 0xa41e8390a39a83909b588390ac16839, 0xb4169390b3d69390b3169390bc1e839, 0xb41e9390b39a9390bb989390b398939, 0x3a1820ab9894109c169410bc14941, 0x621820005a1820005218200042182, 0x5b98200053982000439820006a182, 0x65202000642020006598200065182, 0x6e2020006da0200065a020006d202, 0x5b28200053282000432820003b282, 0x53a8200043a820006b28200063282, 0x65a820006d282000642820005ba82, 0x6d30200065302000643020006da82, 0x4c3820006e3020006db0200065b02, 0x6e5820006e5020005cb8200054382, 0x5b90a0005390a0004b90a0004390a, 0x5c90a0006410a0005410a0004c10a, 0x6590a0006d10a0006510a0006c90a, 0x4b28a0004328a0003b28a0006d90a, 0x6b28a0006328a0005b28a0005328a, 0x5ba8a00053a8a0004ba8a00043a8a, 0x5ca8a0006428a0005428a0004c28a, 0x6da8a00065a8a0006d28a0006528a, 0x6d30a0006530a0006cb0a0006430a, 0x4c38a0006e30a0006db0a00065b0a, 0x6dc8a0006540a0005cb8a0005438a, 0x421920003a1920006e58a0006e50a, 0x621920005a192000521920004a192, 0x539920004b992000439920006a192, 0x5c992000541920004c1920005b992, 0x659920006d192000651920006c992, 0x64212000542120004c2120006d992, 0x6d212000652120006ca120005ca12, 0x4c3920006e2120006da1200065a12, 0x6dc92000654120005cb9200054392, 0x6421a0004c21a0006e5920006e512, 0x6d21a0006521a0006ca1a0005ca1a, 0x4c39a0006e21a0006da1a00065a1a, 0x6dc9a0006541a0005cb9a0005439a, 0x6dca2000654220006e59a0006e51a, 0x5432a0004c32a0006e5a20006e522, 0x6db2a00065b2a0006d32a0006cb2a, 0x5cbaa000543aa0004c3aa0006e32a, 0x6e5aa0006e52a0006dcaa0006542a, 0x6e5b20006e5320006dcb200065432, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xf4000000e4000000cc000000c4, 0x14c0000013c0000012400000114, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x1d4000001cc000001c4000001b4, 0x56c000005640000055400000334, 0x59c000005940000058400000574, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x6bc0000069c0000068400000674, 0x71c000006fc000006e4000006d4, 0x784000007740000073c0000072c, 0x7bc000007ac000007a400000794, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0x8c4000008bc000008ac000008a4, 0x8f4000008ec000008dc000008cc, 0x91c000009140000090c00000904, 0x9ac000009a4000009940000092c, 0x9f4000009e4000009cc000009b4, 0xadc00000ac400000abc00000ab4, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xcec00000cdc00000cd400000c2c, 0xd4400000d2c00000d1400000cfc, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xffc00000ff400000fa400000f9c, 0x104c000010340000102400001014, 0x11240000110c0000110400001054, 0x1154000011440000113c00001134, 0x132c00001324000011640000115c, 0x13540000134c0000134400001334, 0x138c00001374000013640000135c, 0x13bc000013b4000013a400001394, 0x13e4000013dc000013d4000013c4, 0x17840000177c0000176c00001764, 0x17a40000179c000017940000178c, 0x17c4000017bc000017b4000017ac, 0x188400001874000017dc000017d4, 0x1984000018a4000018940000188c, 0x1ab400001aac00001a9c00001a94, 0x1cb400001bbc00001bac00001ac4, 0x1cd400001ccc00001cc400001cbc, 0x1cfc00001cec00001ce400001cdc, 0x1dd400001dc400001d1400001d04, 0x1df400001dec00001de400001ddc, 0x1e2400001e1400001e0c00001dfc, 0x1eec00001ee400001edc00001ed4, 0x1f0c00001f0400001efc00001ef4, 0x20f400001f3400001f2400001f1c, 0x211c000021140000210c00002104, 0x2224000022140000220400002124, 0x231c00002314000022340000222c, 0x2344000023340000232c00002324, 0x2424]
private def c_0_0 : List Nat := [0xb06000adb272b23c97b582000a3c433506a349a93d29a574b44a2f367a3ec7696462aca8add81000a3c4357eafeb32cf581b3b60850d836636104a54900152966580afeb300057eb156701802301ed5e92800a4b52547a8f, 0x586b06c954db2753ea88a1aa7552ab158688bd4188f0616c1877ac0000a3c433516a1606a554ba9b53ea80a1662d284a0a2210aa57daf41f6c32c1326b0655da2032580b0413b857065956000064cb419388c2d0b5dc1966, 0x618dd5b9d8234204567aa51183f565581000a3ea4ac010d49a93d29a574b44a2f31f63b6c0b516a16119eb132c856d95b3d000d45a81a5b08000d00872acb4ac080051e219601a010edd9693741f6559542f3a9404c4a54b, 0x68987c7daa85ea3c1830fd1de426ac32764555cb42c170604cb336010c001a73446eb87d52ac234a051a42a721387c0028f6de288842955a40c9b4344342561a8e1f00152958556c3c00147b516a1611a50a2210aa57d8fb, 0xa8b5140028fb13622c553eb0ad4a9ed87a794ea9db5200162ec62be53e2597489a118cd70f800a72a7ea480051f4e6a552510ca694a0ed58000147886a92b019ed4aa97536a7d50aa2286a9b31aa8252c09a010eb4b0f158, 0xc3e21ac429653e3b5a90961f6ba18610714cddec400051eaa1c1b8504821a9d29653f4eda9096a78ba574548a7a26a9fd41a8b51d7db0660a682c38136a8dd0529016ab620003766ea406c380051e3b87e10861b51c00547, 0xa94b32a58fca9b53ea810820edbf1080051ec316890710d6729d296a763ba9e316a7a3f29f621000a3ea52cca97536a7d50aa354eaa61e10c68043ad25ce5607d99f5eab2c78620000a3c76b525a23eec480051ee15c1824, 0x12d4f174ae8a914f44d53fa83516a3afb60cc14d0587026d51ba0a5202d56a280051f87e93527c46d4a94d2da5788c002b3c40595a835164c56f1180051f87ec4acc52cacc7de202cb88568b506a2c9ac1622000a3f108ed, 0x2d0ac6c400051ee0dc2d9204987ea2d8810d64f112cca96acea6965a9f87aa8d54aa7514001556a4b44cfe22000e15c1e1f52ca7caab5212c67d742d161822c5332eb1000147b857060930fd88c44aa311d3a52ca7e9db52, 0x1f9882c2624000dd9bad84b08002c959310d5156138370b889662b033e59568b27b105697832e1e40cd4a2cb068289c7e23000a3f10955a94b314b54b1f821aa6ae752953ea855121154d86b58aa82570f0f02cce0d7e827, 0xb06001478fb026aa2c100051f515c1b85a4d49f11d816a54a696d2bb0200147d92b26b33102b02cb6047daa85f604c7e1086d4d281a581000a3f103516a0b30432d1c48bed7a107b04cc6c0b4ab0628ac080051f52966296, 0x6a80d019b8f6f0d54840145f6dd0d0583000a3da938505160f118336f0d56a38145cadd8531a0618bec76d83000a3da93546ee04aa3b75340d41a8afb2b63b589e23000b400a3550660d5aa32e63d609ba9a06a0228acacf, 0x6a58900028f664bd0840eeb0d671955851e667d7bb512b789000155b06bcd61963b1588c001555e658c13d8ab0360c00545584e0dc2d8152ca71a90965d4a7ec1e222aa67c45b0c65c29ac080051ee1414352b063eec12a8, 0x144ccb1300051f52966296a978807dd4dc4353d7a55012a41ec0b5704f8940028f10e21b11d4a59952d61d4da9f542a88a2aa6ccaaa095c3d6047782758cbf44be2300021b11ad1c4988c0028fa4c21e93d29a578904ad2d, 0x5dc21c07d25046256c9589b26b33128a220e3ed60b905ca0c40836806000147b325e842310d861f761411800526a66a48865dca9311e265875fac559c06008c07b5701e00147aa45dd896c48ed5a23eebf58553f61843895, 0xa3c07830a734e94b2eaa763b69e53da7d4fc7dd415a2c30838a6a86dddc638a062b09520356f00c0002c15840995200051e03c432ee060a6876d4a59952c7dd4d5cb53ea80a220ee3dc80355840c40836806000147886, 0xb4a0c007d3a52cbaa9dd3ca7b4fea0d43b2569eca5a8b2b6a6cb5aab2f6aecc5acb336b6cd377b5d60712b5713209d4a3770002981a294c4a00160daeb360c692b79b5c00161ac10494940038c714ddc18ac25480d5bc377, 0xb2b6a6cb5aab2f6aecc5acb336b6cd5aeb0209dbb80051f543130306ee67d79d43a834fcb1d3da798929d53bc48000180865dcb256c624c4800147d4ba9f5371300051f695bb886b4cbb96889510ebd07e588b08ddc0028f, 0x60d8a186afb1338a419168652c4879b141fea98d1b4e112ba5630981decbd8d8a554c00155ab52d03c595629000cad950f3c50002c0827c4e000ab53e5a46831200051e0c007d50b4addccfaa85e789b12592b4d69eca5a8, 0x51e3fd68886a72a59aa3091e2ca1951561dcaa57a1642cce11520116ecda8808325f4cb4d0e2400004412b5e6360015315533f88986099116299972a6000a3e9d53ba794f5542fbc48558d0627582a99c2b83a4aa9800305, 0x5eccb954b1b548e11b0966c48c42c680051e3fd68886a72a598662414cb397429d1e20d19432a56c558776295538a808e24000c308603460caa8808ef62b8a80028f618c59bb3751dc4040a30652641c8638c71428f14800, 0x1e059981b835fabbec3e2733eac5a89682aeb60078000616354b086528b271000f60abeccfae5202dcc082c1585607138266c203c0028fb16ddec8d9006163ea3d8e60ac1ac6aea54cbcd8115533f88986628b0e22c53156, 0x52d638432cb01e0014b62012abd2c700060cc16c6964c5058caaaf3b1a001833055e8c08ab163c516340028f01eddea38fc210a59ac08612abb9bb80051eddc1858d52d88313086aa2bb964a94aa628aaa332c3c03c7e30d, 0xa7b4f1bbd8620e0c16d3241440c00028f5803b5688fba7d4f69e377b12558b20230600001800fa955fac559cb1b51c0780051e0c007acca7d615a958da7b4f1bb886b0cbb88408712acc807800a754edbb80006003dbbd8d, 0x67adde9e53da7d4fc7dd41c42c3083d43b25652cad96b2f662ccd9a340bd154d4a582b094e58104ce11bc096066de5c50a306000012d9ba9400147ac0060cf5bbd3ca7b4f87d8ed2ac6818b1a0000a3c76ac05a23ee9f585, 0xa763ba9e316a7a3f29f378000a3d60377a794f69f03060ac1ac6afb5e8aa4aa99fb0e68012b1b022e0dc22a66e6a7480e2704cc555b0f367a003142c0582b0ac0826708599942b41e789d8ab612026800028f58003c76830, 0x6f2000182c0c4f60d79b7833f4e8002c3b5cde40028f580dde9e53da7d4fea083067b51c7e5a5a8769ec95a8b296a6cadaab2d6aecbdacb316b6ccd9a6f267d542f3c4eb0ed733d000de2c21556f200147ad110d4e69d296, 0x2ad49a93d29a574b5a92a6000a3c182c06ef4f29ed3e67a559bcb0560d63714155550bcec1aa653a5580028f580dde9e53da7d4fea0830a8f696a1da7b256a2ca5a9b2b6aacb5abb2f6b2cc5adb33669bcd3a550554cfb78, 0xde6c05260005559eb790005595333d000a3e93aa6000a3e931560000c294155000a3d600302ac2195358d1dc555bc32b654b6843b3d145676cf19f6a0d44ad830000a98ab08712acc99e80054c0c0b19555e65540028f, 0xa7600294d7fa7400293d3aa4e0029d53ba74001bcd3ba7600294d4fa7600296d3aa7400294d4ea7400295d2d0014a54b52b00149e95d27000de695d2b0014a6a5d2b00158d6052900149e94d27000a3ea6d29000a3ea6527, 0xa53592a6000a520c14b6205994faa5b5133ede29f000b10de1bc000a5203c182cc52d8831353f10d542a8d41a94c3599554c3c3c0b32ef58c222a580051f54ea500051e422a080051e3f29f800060b3310d3ba7c001478fb, 0x14a558565548e1eb3800a52ac1c4b88acb59800529584aec142b357c55eb2800a535beb2000aa7592a98006f358eb2000a535a6b1800a5b54ea9800a535a2a9800a9d53ea700051f59ea780051f59aa700051f596a6800, 0xa7e6897a57e0014a560ac26c0d88095690014a6b7a96ae0b30ab2a6a554b29752f128ac15dac158409d4a29a5414ecb453064e3be989572cb4cd5f536a6f4e1b9b53028049728fc61228d8236d2195a00028f1f63f1bb0fc, 0x5345a193957b0055800529582e1d790271dea82985800014a6b7a96ae15984a567560b315dac15855a2b4d3fafcbd1802ffafe560b2b296563c479294596225708136a80d019b8f63228ab3800a52b056135d6b804abf800, 0x67a55566566aa567f0f5552af6858d567063602d25830014a6d1d80000a3ed1567000a3ed05550014a566626aa5556a55520014a6ced66000de4ab2a60014a55dd6f582b314b2b0acc55ab809454d4aa9652ea5f59dc3827, 0xde69658e001635bcd2ab1a0019ed8d000256b858a0014faa654da9d54eb2570a4d4ea9faa66b1506b5586ad75bab6588b12001bcd6db10002c1d85b0c00294abe67b4a16656fae1675a0d9f063556d25a1b4759ec2800, 0x344c1166b08b336640052952ccf56656fa5554ab852cb314b9c852f2134c2cc80051e41ecc000a52b3313550aa3552a55970014a559d960014a55f595001646bdd940014a55dd910014a6bb590000a429858f0014c299532, 0xb343bd9359b000c19828f3b3400294a96c3d65eb7d70aa4c95932b05994eecc30c6ae3c84a1685e0564ad346b33504512ff52abb563825064295bd599000c95932cca7787acbd52b30c30793572d0bc0ac95a6a0d31b7d3f, 0x682e2c53da20014a5615a061ac7c1a53f588dc408da2000e3dc80a7b40001478ee1dc0029480f57aba94f08ab3c00294b4d57b5bd6157067b6169452aa82b315952ca7e5669730d6b0c96978f02cd4c17eac612967000306, 0xb3800294959584230442925d63c44a2f02cee19c402512aa8d51800a53670182cc52d881a899f6f0de000529584af5a6d9c52ca7acf0ee114a75745a22b2ca8ad2a85e609cb1d45b3800294abd69a229672d534768aa08a4, 0x598aca9653f2b74b993ab3a5e565a5abc546b400859cb4eb6586895a82d898d167062e1da9824b4e00294ab364f69e980f06100c48531a720e385083452969c002cd1e0c0d630f1128bc17e9672cce22d380057a694acb4d, 0x53eba94b0ee58456d68010b38dc69fd4761acff128a56aae34b390a5e0c0c78da90014a55ea9e118a7d7559e52c3b9612b7b50b7a9fd4761acfc190a57176a00001034adc58a53fb5000294b78a96af6b7ac267b5c29452a, 0x14a4180ee65256d5f34da50cf5bc547a82c358f8fe02868db90fe0014a4adb785badc4450fe53ac0c198f36aabc8140fe000564adb4da9600294b78a96af6d3a961dd6a0adda9652de0005296f152ed3abd53c232cf2bc, 0x69409372b5600294b1462468c092bcb54002948ee6520c29433d6f056d5f0fe65950da0da806aa71c5da9a7ec35690a41fc00294830a50cf5bbd3ca7b502a15a9000a3e9ed3d000a3e9e53c0014a55f3410620d5c5da8, 0xa4b87dac828b58001acb5a024d64005291dc0c1bc3291fd6aa9fdacb5a68db901434aaf87f000a523b994830b554fed652867ab758508a53aba8198a763ee32a0dad0014a41852867ad35a5abc2af6ad6eb0f1186856f5ac, 0x6596b4acb2a2b458d798fe0014a4773781fd6b29fb0da8e0c1a6abc67e0cdc590a6076b4d28126e96b4003146aa3c4132f0b5a00294830a50cf6d634d696af2d5add6e2230d0adeb58002948302b2ca8ad2f32c65a1c2b83, 0x5d2b7444814692b78446210014a4180fe6994a19e8ee6f0cb1a0543b534fd86ad2b58c5995dad066b054eda814a55d748a4112c21a81a1348dd2d7000714e30520355d352453dad000568b1af3b58000770306f03fad6547, 0xa938a853ae9b5c00294d4957c223150006e2dc0096290014a5868306994a19eac3582a7710b2168ecbdc79a22ce0a3112db70ae1c44089b58cc14dada1460945337ac48001b8ade0298880052953ab0c1ab9071c29852aed, 0x3496b8005291dcca41834ca50cf6a3d4161ac7f122c3582a755ae21022c85a3b2f71edc56d96914c05044aed6ac26018b876a609710800c520ccd1347c48000180fe6994a19e8ee6f16baa3d4161b893149a268e0cdc7035, 0x4cbc556800a52de0180ee1fcd32d72bcc4351ea0e2961a68b123451fc00294abc680cfc19e210014a4180fe6994a19e8ee6f16b994e21658d02a1da9a7ec3569312b5a0cd61ac153aad6d40a506455d74b08112041a8376, 0x12a2257a62c0000c0cfaccc56002d736fc4800294d3e6f03f966296a7edd573b76142052c2d525666970f34c2af6b800529a823f94b37855a0cdc78a1068a51568001fcb329fb786d4e38093756d804ec1035348ab59710d, 0x5dcbb5b536a00067d9ed28a554b29752fa614c699b6a698d2e9ab2564c565b5000a5267d9ed28a554b29752fa614ec4434d57c6931653f62ede1ba36a6b00504ab6c5c4295b5000a82429c5b1767c29d8d3412aec5c002cb, 0xa77661b7ac90014a69f32664b52da661eaa55056653f560a5956ac357989316af75e6be4798f1128b24442cd5a8040b436e5fc0d41432f5920017baf91e6be400529560a59661a46e8b880808b59adab16800a538aeb7d70, 0x52cac30f597aa55beb85996dec99c838fc5cde01aac357cacd5695bc5e0018330521b8b800541144b2d4a8941420c98137c04adbc0053058cbe40033d2aab32cdb78a7f505ac30db143c164ac90018796653ea7f54aa0ac9, 0x2ab592b85712acbd199541ae9642bbd7ab298c6c363200165695d96c6055f18800ac95c19e955b3387964d52c600019e9555994aa9652ea5f59164b035f34ca980a1128a429a62f5fadbe9a96571ee40abaf221ab2400529, 0xad561ab5d6ead9622a70006f38bf1c8006f36671c0006f2c971b8006f2c9b1b0006f38d31a800a52ac31a000a4d4ea9f564ae1636c752ea5e3c298532b1f4d29ad362b161a9be32a8259a9c353062e42cc0a15f38cc0033d, 0xc760029f5641fd4aeb82cc67b4aa9652ea5f4ff1d2b1346565bab26628690782f3a60251633140014a558ab10014a55e63a000dd00a3586d96281aae2aa76200035871ce42c50a514cbb6a9800a99536a7553ac95c29353a, 0x6b54ea0d52b50c6b0f157aa6002a9340c3c0d58d3412af900000fe5994fdbc53e2acd62a0d52b50d030f0352aec6b1f800b4ecf4aaacca7ec52c4374a838f58d63e0018ef1e0100280c41ab67c7a00294ac1c7800294ac3, 0xa7d591bc34cc7f8917be40b158bf168a15cf8fc005a767a5556653fac8d317163fc8162aa0ad268e56312000a7cde07f640a82b329fd2bac98fec52adc798931d035aa6e397129134842d7bae2000b329fd2bc798ee9f564, 0xa82ab41430d68edb1589581fec997f1675fc0029f642a7eb32d4e431dd912cc5416499080032ca879100028f1db90c0053ec820507e2ccb523b986d4165950f21000a7cdd69daccb523b986d4165950f208001fcb329fd2b, 0x514c180ac6128bf8002ccac94aeb854ca9b53eb1d6aad75b2b6d52c3c0d5c631a6820ccabe3cadd5300053eac83f96652ba7f5c17f314024dd409a94128c041436270d628122d2c685997f0001fcb329fd3e698b8b2032f, 0x70edfab5834ad80001456a6bb5ac00529a4b5a800379c5b58c00379a9b53c00564a576296653f5a4d31a5b011e059977d4d000c99929596020029f564c843fa95d70598cf69552ca5d4be9fafe6e8052c4541a98e2daa90a, 0x12a12c258001746f2ca895000126a6e97400126a6f92a002d7a4d92b85f0c24d0016be4acbac2f86926a4d0016da4256e00181302d6d000cf4aaaccb302854a00f5dd5905158aae0559ac2c9a7ec9d682d860405008168, 0x19224e6490017b254e46bdd91ee9dd5b7f7bef85f24d775a58e4800174e6a6470012a2e96460013f28e51ac309aa455154ee972744df500a3a826450009a92b49ac3000126dcac0a00126dc7bca0025d258a473f24adaf, 0x4ab21145ce14fb22e7ba8a9389b68e26b4f339a7927f5114868ba74c9c002f66014b39340024db6d36e4226fbd9807062539fb3f92cc840016da6dcdb0009354564c0018064649d4ef92c005bf00392800001b8370ee2001, 0x9157280024dc9b2a94525197ea0e4ea6d93930d285ca00093726a8a4c1702e14bf507276e326db8f46ee4a69b952cee5dc70009367ecfec9b21145cf751496654dd1ba593941cbf4c191e4ca51ba200126cfe9fb9352cca9, 0x174eeacb1bad71c005bf95d2b8002799bb4293627b4b6a2a5f5235052a80024d908a2d37ce14fb3f67f4f7515936e8c8c95571ee549994aa0d3a49da4328d36a7f9874252825f9aca280064d955232e54d69a991d2ddd2, 0xca13512e4c092b2d728000add436dfdc0b85712e8e4ec9f71f235e0bc2972604b592b940002574d93ab2780095095d2b800ba59366ccd74b9938002604a32232680095094528800950942e9000bd922ee88004cea0e705ca, 0x5160032626097ea22556504f53768526c4ae96d3ba8a9bd3625f52351c986886530019413664f9c17b324652939940005ecadd94541e520017b2b764c95391a4ccbf4a2982e9cd4ca200285d0d95d71f235dfadd72a4da78, 0x96f96000653ca8a1f2aa79ca196130a5ca2138544a6aa4194c004d84b694b2b5204d595e5ba57cb0001352789f93ad2ce570009a544cdfcac0013d650ca00028525b9b09852e502caa00287d1151698d434c0ca800126a8b, 0x99532800653cb147e652614b93864ad16cb393144524caa9eb2850e50532800654cb39640051f9949852e659a253853d495cab45b2d659000a3946d22cb400130a5ca0f964004d899494a650004d49e270a619b12d529257, 0x5f797c0024d40c8180024d45c8b800517a479772f000a254454765d00183306e5c0009b13d4e0cb60032626097f35d362529719640026cca7960004ba4b126729800add92ae05c2b8971af2dc9c0b78254c9b91578725dcb, 0x2609c1a354cc2002b353bcc0e2dc533e4689062652b12967d4a5550696871e567b496011a0001fc58d83305c5d8a085b412c8bfcd4af444283e261c98980025420f41e002542344680001865fa579800033d2ab4fb1062b, 0x14a54f6640012a0d59ab0014a54ea9d0003b8ac2f4cc60033033d1285554a552c3d9871de3cc74ac731d85062c65a00026340080033d2ab54b0f63bc798e958d4cb0a0c7312b2004c6b31800a52ac959000a52af731000, 0x2c8bd3319c9cced031738c4828d6260020012a11aa350014ac7f328b34c198291427198244e66cc2abd5c2b40b60e818bdf6826b7338009138ef1e63a53a0e8d5e657be19c2dbc2ccc00294bdf7be00295830cc998845665, 0x698d2ebd9ab3b48ed9ed712ab5d2bd590aee00800279c954ac7f16360cc171417b2c8bd12423b063526ca88c146ba51d8007189051ac608c45311dc4a8976691d800c5ce311aa488c49200066091200a958fe2c6c1982e28, 0x2c78a0bd9642e70de20a0f47ce1dbf2ff42042dc0210000a3d268fa1f40012452ba8ec1982d874940004a2e712a289ac2480008b903002468920010004a3350f421246f1a52400049a9291a000a77982b24894ae8d001591, 0x2d112800529c4f1040033d2aa680ab564b14c7c005295820c14b620a7cbd166626aa1546a5554c3c21983305528b2d7dac014467ec0e27340a91abb860685998fb452b4680002c0060b331355052d8804a8a2664b0000114, 0xcf4aab055fee1e262b20515298cb8014552800035216e39c60a2a9400078d9a64f1300033d2aab3165b0652965acde235f359295570a594be9744b000cf4aaacb63ea5182b06c40b032faa95e8b46c3b1b04b105c1ab1, 0x51e9349f13e0002517cb06896b2c8814012b52a1ba0f86e00147d5fab600294d5dab200147d5baa800294d59aa200294e2649400117212b308dd1a24aa7e7a4f8b0660b1a47d210a56252252c9896b4565b272d0256a5210, 0xab5552ae559abd56eb033da554b29752faa58784a2d145d4fe1b93e896255772ed15f575820f2218c618c0005dca56aeae1abe046ae800c78a41500ef068c69c5109abe0006e5307e2442ae8002ad586bdd7e5c358a25800, 0x6eadd98b16489798d881a1b2a0500855162c00294ac2aa20019f591698696cab4106312c0052b494252a8564aa55c70f574b215debd3186eadd9738952ad616bd95734b65b3164063000295a4aaa1592b8d74b215debd551, 0xab268954811aa38f15a2970781a81a027c54e31970356806aced3e1ab20025403c07800188328b22d31a581135676aaa15b62a0431dd4958a0f4463e1cc81aaac800a52f85f08009500f41e800b22cfacab4106355000030, 0xaba002cab4d6836a018d9ecc8e2c53d5c000c581852867b5471e55ab220f03562aab6dcc0a3152aed35a08356806aced3e1ab60029f830afc688b232b2aebe9a6b51c506b17c3e13b556c004a83586b00052953956800310, 0x62d4feacd5bab95799f34c6966aced23babec54add61ac56794c08c0040001e06a7c35880063b53b582b0800b30299c638a0635800034b69876aae44b6e60440863ba92b141e88c7c39903555f001574abb2babc000b2663, 0xabac62ac80064cca0b1b18000d31a588a5300019162e062e351d800a52a7d08000c955bb2ce5bca6a292bcfb9fd8625dce09e73d68da894ad8670d261cbca069127e91384663e0fcb9702e15c40048418c030a5058d9ead1, 0xaba3bda634b5ea6aced1cbac599aad8001fcc19829382280c29433d2c7226a8e64ab3655a683a47767b32d9a15e351742b67da31dd205d53b56400529748e9000030a50cf732662aa23f98316360b8a0462105d48ed4c15b, 0x66c2657508867800294aa47105595db3c2af98d94b2b2d0cf000529582a91c40272acaed6134d57ccd99e3302c65601ab2a534d55978990245656733c0018ed5c01304f1d2af8001fcc18b1b05c504e08a030a50cf6cd318, 0xcab13959674bc444e281e2b498253f5e200294ac1584b396a812112d897a53fc4e000b1968708ca4b2e230014a560827548ad14be432c6a52b8384132ba84b5610014a560aa471009cab2bbadecf15a297c8658d4a570, 0x6058d8653b3d08187f30660b8a0b2559ab6c8b1738d21357c18aaac78bc409c74674002949565775bd60ac2548e2013b3cac398f11b2b53455cb289969ae104a3775394f29eaf1a815096e543024d89b89a25e8ccaa0af1, 0x6780029589467b4ef2fd2aa594ba97c375f34fc7833c61ab4aa090a62ec7ed433e5d62218b800a52b329fa9601f5beb80945dc255ac156a8242aceda4b3f68eaad67b42cf00022e424a06b7619c349866564ab8170ae2649, 0x118be9a8b4f2b422993ad559c3bcb31a35f8dac4d0a7660bf00052904608c00595b0a04018d985cae3453c4b0005a079438870001479182300029589467b0de2552fa554ba964370014ae9f53f6eadd92444b02965aca957, 0x5d74d170d352af4da9bd382cabc99844ba7d881492a9b0e0457e00059892aa852bc4021a9f00f60a08ecc2fc58028ad038f720bad4909706ae11c1e3b04ca480052b10cb329f305a76b4525550b318817c023b2f87807aed, 0x66b8d8481285e0003503c6794ac4a33da554b29752f5f83bd8212e226479a634b35676ab111e000c12958944fc55ecaaf25f40a0b29c03930bc8f3c30da55ab4095afeb9cd111e0012a089913000b329dd99a574ca98290, 0x9c13d52bcf39f73f92b28ac3146e63a89c3386930e5e6758bd2552b45c84940d2291384707e5c976c5d8633c86e4f88c43864eac48f42faa18811c23e490bd0f49f14331a08f000a520c166626aa16629da9610c03dc7da0, 0xa5598a9615ba5d655a6d2f0da0e8d59da5f8f8477855608be9793df226594e4bc665b4ca1c0000640c5c85320014ac4a00faa0b031024852abb57a5a062f1d0000250220c9a9b1700192665646ba771c0156ecb392b2de53, 0xc349872f22e9c0a069161198f83f2e4bb004ce88f438a770ddbc00200154695c38a7cde29fe62c823f1241a5b0b0e00030c5655469589467b8bd2522e42548ab7619c3498644ccac95702e15c4c930dc9f118870c9d58c74, 0x344b75a65aba6c001c7b9006b4d0002cc0614a19ed51cc998ad02105bd0dc0834d6e26961c000b3d8896f01086e00077541648ce800544a8c4780056e99591ae9dc7c939672de4aca6a292bcf39eb3ee7f618a36a252b619, 0x200050083712000032153bc78dc8d21005574c9a238d63a0d585b482ae400002cc0614a19ed376e2b74462de5d46854c537000b30181a5b56dcb1d1a3a6e00166030b539119d52867ac90b22f46b10e29a63ba9365714da0, 0x1b06916e5460014a5d43a800029c51b8da8800314acc060d36cad2867b0dc083720246916eb4868c29da3000060d36ca9636198f08023bab74e0002cc2c60c2d4e44674c329bd9569a6aced562c784011dd5b6880029de3c, 0x642914ab44000b301852867b8f2ad6291106856f538000d11661630616a72233a6194a19ed9507d4e035346ab55196e814024dc9a30005980c29433da8cba86c0ad751518004a815a2b4002cc060d369433d15f511d4348, 0x2c80c31e5915e3576412b4069208002cc0614a19eda9c88478b1b0c6895473254868cd36cf665a88b71a41a468800166030cc54a19ee64aa2231082de34a041b8b46000b30b1d360616a72233a23cd11a6346abcc769c548, 0x67a47a44d480741b61b8ab1b8e508fd36ab619ea33c25ba1442d81479ee918ab7218f9847faed53abfc4c85100144689546a8c000339381a8e4aa3000913993316651a86aced29d7daf84638557494d80028f49a47c8f800, 0xc54725e79a9074a55ef85b004002958301124217a57d2c8f09e7800a52a5ab7b2cae4cceb9d7caed5e6bc3c2000a3c4b889664bd084108000b301834db2b6a7224e04ad92945618a36d12cc0fe60c58d82e282c84e08a528, 0xa5362c28800c9532b235c7add74f24e59cb794d454e04af3ce7acfb9fd8628da894ad8670d261cbca069148998f2eee05c2b88849170025996a4185282c79108f33d6896611ba341fcc1982e282c8bd2415480a2d1a9bb4c, 0xa36304b3847075f5523c26b600294aa4548001663525b6cd9a6d950a36316f59e0280a1ad35a00014566352b18d1a9bb4c5b78a8446225bc6856d800598d49a3537698cd428d8c5b6ba4d0ade6b62696d800a53649a2000, 0x110d6974b35118d48002a4af6221742e9130d680052b060d4999b8413599174828c54d480052b060d4812096ab4d4800529c3ed4800051598d4ac62dbb2acd9ad35b904ba41209a708b6c005395392080035a598d496db36, 0xaf15e6ca4825d2d6c4c53666a6acd4b4da6c00174c826a4baa95830659592b9573b215e2bcd945b751d10a0f131151c21c9552bd012d36000d69c2b83ad4d6c00529a8ad680052b060cb2b2572ae7642bc579b28d499b385, 0x1b8288b3404808001add45c7951400529b035140052b060d49082eaa6d4e59a35b70b9971e02866a768d5d62a6c001a92eaa560c196564ae55cec8578af36504caee210e12beaa47854e4003525d54ac1832cac95cab9d90, 0xcb92eee05c2b8800828b445b74d99ed8cb2655407d3ec4021954af48954eecc2d1a8a5a158c41808095c2026545680513175ce0080033d2aa146c6597c3cc9cc816c5635169f0868958817a00f68964ea8aa45410bdc20ab, 0x212e3985834b343bd61b260500c15bb332c95640053bc86b469b0005b6d1007d3e6a564c4344aa77661abc0400192a65646b8f5bae9e49cb396f29a8a9c095e79cf59f73fb0c51b51295b0ce1a4c397940d2291384663e0f, 0x666d2cb26285ab6b0cf800a52223153300502694f5570014a56629633e286a961eaae67c00357ab36b98330552b61d8dd590014a6acd3e1fd5bd4b57012b5640052912ed797eb866aec19828fdb0ed8c08aa955e689968a4, 0xa5f4c078326aad54aa0b6a142e3dc8035586acd5f2ad2b667c002f3ab38ad83305596a5412b865fa67c7e8115ccdd2ac1a433e001a6b4b111560000256a667c1910972067c000256a75601910971c2997619f0614a19ed57, 0x6d400294a961fcc158362b5860c486b2d6a62247eaa9022dd0d22f6ab03fd6830ab34d4c00549c5428d96ac3000df0523905660c451a93566001be390212acc005295e756715d6f33ede07f2cc52d4fd9ed705a54aa9652e, 0x14a715d6fb1425d4b0fe60cc15a9b6aaaca52ac557348cb5998a42c8e3991e2861a0d2d62b561c045868000603bd91964666560443496460029488b14caf197026130a7aab000a52a5b15aeaab155cd233359c590ad628, 0x56600294af3ab38aeb799f12ee197ed7d5676294b0fe60cc15a9b6aaaca5186bc22c98a14f1a4b58c4984ab506867c0052952c3f982b06c50a7ecf1a4b580a194b126ad66877811202c3d89000a52af312b2e04c2614f29e, 0x5cad8c4d2bc0014a5c30985faa587f306060bcd8689a5666915e29e026df2d02af064af0005295fae194b0fe60c0c179a9f61aaf14f37ca640c557b810260a1ae2b71fb66985b0d0014a54fd9e3480a159b0d000d71af8fd, 0x1f6001478ed1f6c3053107718e299f831114b09a00351da002540ae15c00028c04b18d490806d658b6e95d47a6cc1982b02578450cf82558cf18a030d0014a54b0fe60c0c0cfae85d2bcdc32fd130e0cb22bc6aed7aab0fd, 0x2e6599ecab42ff90e03c06b342e4002ca5b2b5d640f362400294ac15841b03551c61a0020232c0a363295d64ae55cec8578af3651a92ea420b6ea383a61a324573a40b6a55548895d22607db3555e2282ee3a20e002948ed, 0xaf15e6ca3525d48416dd47c955bb2ce5bca6a292bcfb9fd8625dce09e73d68da894ad8670d261cbca069127e91384663e0fcb89e64d5c0b8571083b0daa38f2ad2a45e20f1c210852abb8648ae748ea02105d1b02e58917b]
private def c_0_1 : List Nat := [0x781a8bf8abab02204b3a8104ceeb11ac6460017731215c361d417f0003fb2110700192ab7659cb794d452579f73fb0c51b0a3012c6352420ba85cb346b6e1732e3c050cd4ed1abac42e400404658146c652bac95cab9d90, 0x79560445576760d4519cb358e35c5bdfac56602e9ba55f1740f3230014aea8830ab564715107c94e21c31644328804bb235d4b56ac08812cbc99d9cb6a7174e01c000056b1432a5f0565a9800a575441855ab238a883e3c, 0x352ced833055fa450a04282fe0009f113850cec003890780c19233b6a06b4ed562648000181cb35822defb24528175920002c990d6d2d112f4eed4d43b30c91be0a464800294a96060aed4e0896d400295830c540a1c4907, 0xb310100052b060d2da69c0c87579943231dccacade62c42ceacc324000bd99db230014ac7f302578aa4129c00014ac18281a449fb0c51b4ad92aa8e3cab56443503cc5441ce00287125910cb235d45fdb5097648d357b1de, 0x60d2da6a8127d90c8c55e0af993313461194d9082ea1f615c006436510101834b3938ea65646ba72ee8de4ab8170ae2649079589ef8570b6175dba9557444c448842e654a15c050f215c00643060d347732b2b798b10b3a, 0xb3191042000a563f9833055e6c095e16433e097142e85d2568568d8ccaad43503c7501e40052b060a069156ec3386930c8993532b235d397792ae05c2b88d35a5e3a3bc6a5921c90ae3f9812bc04aabc1e85d7be15c0052b, 0xc87662a1da9a6d4eeb03165d40458db5e71225a02800a560c15d03c6498a9a61da35758a020005d0ba4568d8ccaea0353240014ac18595a939933108c5740031da9d10822eb03312e60014ed2b0618eb32e435a34ec805a9, 0x656cab32662b3d52cadda20ae0014aaa980d8ed5583a0da44de34060010181e03d5890180052b060c90448c7698768d5d627c36782a8ab749018000792e70102dc0580a0003c973a560c01d32480acc4e59ac7bf0140052b, 0x10d542250792e60029dd986ae1e40064999591ae9dc70042e72556ecb396f29a8a9c095e79cf59f73fb0c51b51295b0ce1a4c397940d2291384663e0fcb92eee05c2b894ac1817f0ae1e49f6432e70101d32480b01877107, 0xf2bcce59ac7bec6c000250b746ced1ab7c2f7c111cb8bebcce4d3bb08c6d8d800712e2014388000acb3115980a000b9b3d2aab319397f0f2b259200067a55592b27ac95c6ba585b2055ebbd7baf45fc0033d2aab312553e, 0xc798ec43564c755c0458946622845338c7140c62e80067a555ebc06699901c409552aab7213d7000768d5d6280c001596625885642eb2764a5c0c83d27ae609eb800a52f49e9000a7cb014ab8900016d66405710c6da6640, 0xc6965aca957636000b9b3d2ab46d924055438eecb59580cd30abd99c3cb26a92a1000c90b9b3d2ab2264d51b0741b58daa15420019e955912e25ebab1542255c42b2cc456550800543175772ed1142b46a66274c19d50800, 0xa3d2690620c00126a23446001478f51ea0029fad22cc3c17eaa10005cd9e95559895f256539f695a44a8ac3146d50d51c79644ab03c80c2550cb1bc801e556af3596a54e59ac142f7eb153403c6e91f02c8a46e800591, 0x67e72520a358c07400033d2aa5ccab095aa219f1d03cc68d2d662a160ac191c114271885da9d03a00019e9552e65590ca1312b8d2a8acc514c15832cb2284e050b57a687a10323847d1a0f88f55a50ecac2238511a483238, 0xb114d04a812ad8b90461d0000c084aa9559628412d326f89040033d2aab32cc8792af5998d59f063556d25a1b0159d1c0002e78e9a5b3d2aab32b7619c3498644e4ac2383f2e28a9c1702e15c4aa3588e853b0f390991b57, 0xc95702e15c4cb794e7028ac233fa7acf39f78612b51b97731f0ca89c1f86b2e261cbca069100217215d9e9552e66e9a6b4b3bc6a4e85962af6670f2c9aa400800173c74d2da6d6467a555661d047160db7a41a7f69d56b58, 0xba97582b800c9392ae05c2b8932b235c74af961454fd9f78628d802a134213c8020015ba65646b8f9252be4acb13ee7ea56c3386930a8ac3146ee9dd5baf7653ccde50f44144c9d4aa00801000add32b235d3b8f9272ca57, 0x9eb3c1311d00016fe7e495add2ead7d2417397530cc09a6a1128802b8f46b2326abc178e58de2374002dfcfc92b492b75c0b849825fcd39aea0d30dc4b8d796e4e05b97914012880af3772327a91593a8750d5042e4005cb, 0x13827adbf9f925528a5ab8f2d3235e09157852d9d04c53a287ae44d0c8dc4d1fa40a25720004f4a068ab8900149291a8e646002e3e46bc17865a48a4b73a2dfcfc92b5b80149ba392f1356565033028b5244c391572000, 0x4a2960dd1d00017492bcb6374002dfe07adb80afcdf8add3f24a9bac982e6918b90016fe7e495c0f5b7015f9bf06eab74f59c0b926ccd7970985271d04c544642b234b73a140d2251d2f544ba64d09aa4d9ba000e26903a6, 0xbb3955ebde1c8d7805c8006475b944ae4a1142aecbd7c8d782f0e554b6a1e642e4000f5d2c5c7851752eb5d87ae001ebc28b8f7552bdd79f6f5c00251ba535e14000ba7751289babad761eb800b7ea05d34bc4d000972000, 0x9940012be588bf46a2f8009809aae5cb2ba494a6c45f0016ff06e13c1d83f0a6114dc99e4cc520009353726e0009bb0b26e0016ff03d6dc057e6fc56e17295d2c1d096ca2a7ea609eb38279a5a646b925ea8ecb548940d08, 0x2289de8e499cc5554d5be17be76ce24273c3552ace64b3d99457ae874831aad800ac8cf6b82c92aac9e02d59000d35a59c835af7eaa8000614ac4344a8940024cc9ba353293d5cbb9b39ae7dd099400126a559f89bd2b4a7, 0x1b35840044a52aaa6b0b4c1126a974bdf76e2b5d23940f41e8001ab3a8229efbb7846ba4458ac7e0e903d5610011293bd1c9335442d03acc556eaa86955e1ad55d5f2aacf732a9dab600182ab289957c00524a46c1583142, 0xa38efc93c2339eea1d2566180b1ab380039eba1750ab39e00039be176a73ce780069ad2ce41a97bf08c0044a4ef4724ce3cc74a742d07a0d358574d660e6f84ed9cf8461e8004a80e61cc003a87482feb30001a42b5d43ec, 0x60ac18a11140e2f1625277a399754348fa1f2664407a0d6195e1d670b5646ad56f39e1c8558ac69af85dbaea3c2766b0af46245919ab345481e80015567aea1c90d710232df0aea3526a9a95585e8d44b22d56a75bc00277, 0x5561a6bb0002aacf4e78ac52b5bc3486bc795bc0015567a73c562cb156baa255610e622df0af35f759cecd91ade000aab3d1562b1752cb15a265892ff6b6592b380069ad2d7b1a93b2f86b08005d0ba4569cf0005559e83e, 0x1c41f56fb02000578df7295bc0003e60ac18a11140e2f1625277a399754348fa1f264aab3d0f44deb7d76ac2ea2be4825d0ba44108a530f84d51c05e9601adb351301e8001642c78a2c00001aeb2d638d9af800035e3c, 0x5b2b48ad581ab0b5e262f65e0689522e06fe0501ab0baca0031a3865fadf2b2909702df00030660a5099e955ac95c164b27228905b7894a68b2eb658312b52ac0b4c6965a0acad6b0800182b0622850ab60a1b038b175d83, 0x5200c48500051e4d49a8004ef47291d24cbaa1a47ca7932c158311428512aad83e0e2f143d52bacb5318cb40b3513193d762b35843d00067a556b2570592c9d82b0622949291942b098d2c895663f60d658945e6df0b332b, 0x14fab20fea575c16653fa4948dbc07107d973072fe214450a1587a69621e2813c74c50d234c5e79023410a0016fcf421246e7c10c23d8d11a0002fea7d593210fea575c16633da554b29752fa83531c5b192143ce9831a, 0x2fec912410a0015bb2e60e4c16ff09e144dd48e9265d4c33014348fa1f29f0b5c0b8514ae207aa7c3f89ab78ac94ac1f570214c0c88b140b508f1f9ab3a8ed432e3e562b26a5d4c6321e8000fe5994fe95e3463e3c169314, 0x14a4180eda76b447680018c2add24370014af21aea86f4ee9b30cac0c0c0052b06154732662075556cf13526a0029f642cc55442d03a84642acf135cc84280008a5d031857ba426a002a8d3eac8cf6b81555990169fd3b, 0x86ebaaadd83a774d98608bb30299c60356806acea3df7c071035be126a0016f2dd02960c0063c0cb56a95830b2390c768ad1a54e1d25660f81adefba535422da8d5b0014ac18423c86c0da94375d0ba6a40edb539108f555, 0xaa390c630ab111556cc30ca7602404800012b740a0126e40240052bc860c2d4e29c896618655b3c602604809000b301834da50cf5b92de349511a455b000d041a8a37175540052bc860c13bd1c26a0fa11d55c79646ad065, 0xa70b7ac1e443ec78c568d2b31025860bf81aea006ba556822eaeb518c003400529582dab14ad23451800006507d90c18277a394ee9b30c1176605338c7148c81aa406806acea3e08c01ace23e13880002d55aa560c2c8e3c, 0x1699e955ac908eb800da985fd8cb402b22fc0033d2aab329dd980f34d1240a252b4c808b6801a00295830c864d42d551b220257500d69b4e29dd366196605333f012002a8e3c0ca0faad52b06164721aea388b6ed4e22, 0x15e37da73ab73c6cc249547cc550005995994ec9ad91ab055d48327388c55858f206ac11781092d0e2c3cc0d000050d0b7338800007d912aeb400a1a16e64d40033d2aab329da4a17f88043550552bd2cc534144c5d738bf, 0xe20f99e95559892a4ca92c4021aa8598a682897688c15e37df3350756c10db9db0921ac9e3b936e0008a142b02f980033d2ab6656653b26b8f2925230e20f92565cc1d03710086aa0bd968d981e54d1938a22ae5b17688c, 0x67a5556653bb301e69a0a24868f8dbd642ad5c10c24844a7ecf8c6b36e0019e95501ea4b100865f4bb5f31b7000cf4aaacca776672e60e2318f09a95436f64444157388a4193b156163c81ab04212e2dc6d982a800292523, 0xb85712e35e5b938170b523a4997530c5f995301352869b93b83d49994f43e4780967a556ccacc4944293bd1c4fd72e5883e17e550dbd50a98d058cb8b680d34eda32480566233273022fc0016e2d8c9ced8009505b8b7000, 0xa4997530cc0911702e15c4b8d796e4e05c2d17e6526a50d3713bd1c9dd23e87ca79321e88500967a556cc8bfaa2ac82d03a3b6f48c097e64e55034ac45595d8788090014a5ea9540016fe2956ecb983930488c27851375c0, 0xf559295d966378c6b85715935eeba57ab215dc85000c769de8e523a49266cae626980f0e41a97bf8c4aa8fe67ac1583549c54450a14825d0ba4e78541beea1f80d917e0029f44a0f40022956eb7f84f2e60ec289ba91a60, 0x146e3120000c776594c8302ab90ecab3d5714dc4653b5d2c3315598068cf9c60a336e001479202400031da77a392643d59517e6b48515567b5255d08c07819574e2a86f56055d910a87507f3a860ac1abe11426eed45f800, 0x1deab000596b3255d4c800b2b8ed3bd1cadc55721b3da92ae9a903c0ca901a61c83538aaaf3df904ba0e7ad40a8365d4240000aeacad3736f4ed20240001654ade3ba57525a9643118ca99430c5d261aae96cb30f519f034, 0x2e68490bd45846000182925240031da77a38a1a47d0fac9655202cca5765accb1b5334ed9ed703025b29ab4c6974a8d695ba58aca9703ca5ef482a3e12a8630a7daa6494fc4a2fc558f55572e102290000531a66f5400630, 0x7d40240024d3a274400423060b329dd2b10cb469f6205e8aa6ccd965256fc90118c770dc77b0454e4dc7944669c6f8d9c1a038f39dc04379c000182cc4955429588601e56c462b25db0bc51446000a957782586e0001852b, 0xcb983b0a26ea469829265d4c3302295c0b85712e35e5b938164ce169117e6fc45f9949a9435cba1f23e6e4ee962c8e6f809c762fc8c1204800c29f292a5765b102a95e908de729954ed44a10f337c6ce162b28347443281c, 0x9f895f2c4b7a3946aef28950b2f647e4649f2c80e277a1497a5e5d551b75eeedda012002845094bca025e01c0016ff03d6dc042e709e5cc1d8513756e4c17e6fc524a47975308099f92dd2b8090016ff03d6dc055b85ce13, 0x1e8182cc495542cc52b10d88007b516a0d28460a25da90000030a565cd0c21ba8a2fc005ec938a265f4c451d6fe51a8a9742e4005bfc0f5b70156eb8170afcdf817397309c52c1d7113061491185804a8b92b3da4a511, 0xa8aee0b432756262cb644109e0e0aa0680c2a8055bab74a3312500049a330660009500e01c00006165b1dd3ea578817a2a90f56654928e834069dc04f494a661b8ef608f28a0a4a0000c295e205254f953be727074618a4a, 0xd02314cd9e696d28001d8352f854c800911973075bfb8170a295c4c278530b658a394680e277a1497a6c26e50b43d91c95adca2e5e48f01e0c29f07a5994aecc9182414ef100862e6aa57a2d117e900df1b34950690901a, 0x49a8bd178000780fb1dbe7001545e559569a0e83432564a0019295567b992cf66515eba1d43ce64a0006b0daa36f38002b280ac9d9297031655192800cc5545a533d2aaac8add9664e0e834405532d2de5000aa2aeb3203a, 0x6f8d4cb34230015458a6427d4002b2632b155c2dfdc0b857113bd0a0741a2c329969e72da4aa90b6f7cd5e6201ab2d20894692001a7d64ae18c909a2f27e466a0c1c6927833134706ad240028f2324640028f49a4fc9f800, 0x2b4f7d9585d2daf594d2b02a63b04a3b70f2449828ec0012a0891120014a55830458e22d4d2a02b54c1938ef5600019e955599592b85bf69e70a119182401e60d2183840017d34f67a5571a564c6562ab82cb59225050b27, 0x8c4708005bfc2797307614c2d962e05c28a57128e51a0389de8525e9795471e06f07ccf4aae34ac98cac55704dc708d49571d8bda06acb60ac184a0a1228505be43641a54c0033d2aac9f1a63cac95c16652aa594ba979cb, 0xae18c909a2f67a5556652aa594ba97dbfc2797307614c2d962e05c28a57128e51a0389de8525e9789ca4aa809d6d26a8e34b1efa8a9ab02a60015831a68255d5800006aac1c5ab00004257d1c2560000d49d82aec6923232, 0x2ab8c917a132a6c6f1890a698d2c8c1e08391689f82555254c00564ae18c909a2fb156ff09e5cc1d8530b658b8170a295c4a394680e277a1497a5e27292aa0275953b22d31a583a396780d5bdf0b6a549f91983854c00564, 0x74872c64e2123d6a69b54760ac18e02f4b00d040063b5740f2a4d954ef42ac8b4c6966b4461cb5d2f7c6b0ab0a8ea1a0800ac9973075bfb8170a295c4c278530b6580394728d277a1497a5e27292aa0275a7fc8d74d9ed70, 0xab8d3ce5c36356f7c2daa91fc41ea3d41b310e21c000a5798883aa95e8be17d025858cd59b02886c002959646938a216000a52a5b21963578d240052b4ef42b1dd95a92ae9a903c6838a8d4a99904ba1749cfa90150463df, 0xa70220eb462a7790c9a9c4650c54adc5f000c1583138228ed631000a5641d7a34f5f472cf01ab7be1762508b5d5555a916445e84da9c5b59c258141a470c58ec030c60b6622f800534a5321c4a000d0695a77a140e834299, 0x5ab51c000ab158ba97708ba660017c2f4aa38f037d5aa566a69c0885d532b10af622450698bc50baf7c3e3a41582b589164668cd55207c0014ef21d986194c4001cb116f7e2505d99400295d5120e19c1f55ac78a3a2f9a9, 0x114a445bfb8170ae228591f43f09e5cc1d85137323172d0695d6e5172513bd0a4bd3621c551c795681f06720ebd22faf80f8d3d7d533270452a3e43c505916db2ca621f0002f4a57221e085d74831d6588b5d4d48b2353, 0xc74d2c1e2990d15271508c5d254c0024aadd6ff09e5cc1d85137452c2d9628e51a50b43d91a8b929222e05c2b880713bd0a4bd2f1394955013ae6c0b991e54e95b410f9645a634b07472cd5bdf0b6aa483e65588a742e87c, 0xa1497b235d3c278513745f20e1a154af45f6a6412d3b666d9517c5a666001092136cabd29fb650007829b95567a6b71dd490de231f12e90ba2adefba418e1f5a0ac858e44a1c45f0001bca0bb78700007753f5a4d040034a, 0x50b43da89d691ec6f1a591b1e19cec2997d4f817dab081a1e4f00218b2d28003506a3148aab3d6954ddf3b33ab56471508820ebef21d3b26a711943152b6ccc003508a4d44aab3d2a6781a55374ff973075bfb8170ae2277, 0xa575c31922f4264fea8919c627601d0687c21f00052bc65592b8213b7f84f2e60ec289b942d0f6468bda835135b23e4cc527ced288ce315321a09f8006967822d0255524fc8cc1c232002b252bae0b319ed2aa594ba97b50, 0x27e00182b062284e1d456672416d4a8896986adf0c620fc4fc000ab1acea08c8004955932e60eb7f702e1452b8922309e14c2d9600e26ea3946942d0f6469de8525e9789ca4aa809d69fe47e46ba73605c87c6a2d40d6b33, 0xc1cccc004a8bcc718003250cef9caa90767a4fd742e939f5214c3a8354f843f303a62d4ad491e27e00182b068c44e08a07e7241f80015567ac94838677cec8c8caea606c158311427e2b039d3352abcc2dd677be504e3427, 0x6dec1583241a684504a56c5f2d28558d6274e4c9f80001adbe9a56c48225175b4a15ed28003e701ac1583241228252a32eb694002b8642a7f505ac588a6962ad7333348bcd998009a979ef09c6bc191ae3a579fa9623460d, 0x536b4a9796c3b6078211e940e68ac7b275b2cad6bc731c0568578d441b0595439225046099bc825000147a4d2664cc0024d40e81c0059550b23d92be7ac95ba87b23517253235d3b504fd6652b67b5c29552ca5d4bd9980d, 0xb8170ae2277a1497b235d392b266ca86727f8f2c886f3926a9efbe10ba4a295d5a6d441c8c8815d4ea2650ad550c4b219585684a000591354f86dfdc0b85711efd64adccf6b8155a54b331a156a58538ac58a45e84e97154, 0x6675318c928000cf4aad64ae0d2aa63198b4002983d57aa000a816c2a91640015b2b2c9db28003ac6adf393f11846574a100014adf3a1060619c83c6227e0022928591ec95f3dbfc27973076144dd43d91a7fadca2e4a488, 0x270451e0c6800114942c8f64af9c9434d696a64940008a4a1647b257cf5924465cc1d6fee05c2b889de8525ec8d74f09e144dd43d91c95adca2c94299b22d30d5d377c28419ed702ab4aa9652ea5ec069ab658b3659eac5a, 0x2b055594b2bc62569543e20f27832057600022044aec5dd32845e34568aa321c68000f9da6d388d022044ccac68ad0aae43682cf582b06c544e08a067782d04001572b0b666500069af9e4129067a557188677d503582b06, 0x582b097a332a7f506a05426b350c21000c796fe412a0520a5d9ed701762c84a3ea2b0555c42ccb14a6d690423d2689d6bb081e3307a8077eab7c9991710aee80380051e45c8b800c781beb25388d12095029767b5c04a157, 0x55045c005950cf5544b5315e4c1555110270f047a8005dcbb4558d474a33000564a5655ab822f1640017884270e0a021000a52aecab663a50cf54e2f170f5a4210893455fcb28965b2108005295e35a4ab52867adde9e53d, 0xc5281e9fbe7b2a19c6656e517251474888e6a5c7aaec62422c7daa8198002b252bae16571e06f128a5cf06400f2b25540ec52e001f145b116259762970016545911745ecd9c202822e0016953fb2a19c660f55d8c48458fb, 0xded06bb5950ce01c6663456841f21b0560c4e08a3c100e00044dbfc27973076144dd149918b97cf5b945c94354d06bb595c79702e15c47bf2212f646ba7360ac29b5a468b149e90840788b8cc42682a2a0cc000c8d6963c, 0x6494bc7409479abf0778cc00114adfe13cb983b0a616cb14728d5c0b857124401c4ef4292f4bc50b43d37323173361394955013ad2507c25123d92be7ac991ae9dd5bbca36eeddabae9feb728b929264e49aa7be1502b63c, 0xa35702e15c49100713bcdf50b43c04a664dcc8c5cc8f494c95f3d64a1497a5e27292aa0275cd89321f094007b22d31a58680a8780d5e3bb2af7c37d37396f8a2f84ea56c06cb365214cf6b816c2414a9e952c30452a9732a, 0xd01507ab4c6963ecd3b017bf17cd78f5000f9eb234c69669def9cb36117e95d966cb8c8b658a7a4608a52d75aaa607d80064af9d3bd0a3538c5ef9553926bd9eb508be54c7a800b7f81eb6e028a584f2e60ec2985b2c51c, 0xb1efa833be055075a06b50aec54c000fbb226a5f3d647be724d7b5022f4af1a1562ae526c53d22da76d6bad911852400350a7055483b3d5f756b21d3b1107109aad065056c8b800b22c6caab3dab58a87d80064af9d3bd0a, 0xa594ba97d8f7d454cc11b18c5036bb0ec5603b0003e7b226a4a98fbac94aeb853867b4aa9652ea5f63df5156b158d0abe3c0df5b991a8b929223200ec6830357b2f8224505e29820003eeb252bae16469c33da554b29752f, 0xadca2e4a4884ef4292f4d89323d6c8d381f619ca48561d855483b3dab42209ab0560c4e08a3c11ea00321d3b5684d49a80050b43e47a666462e5928fb0cf644d4e3c0df4e1f3d64adca2e4a488a578d0ab33dae055ec552a, 0xa1497a6c56e5163d494299b22d31a5a10a6ecf6b86322ab4a84ab01a594d69752f7aa4d4462985d84d40033d2ab592b83e7356f869baeb128c90acad359e694d1b74a7f16acb1502d85509a80050b43d3332317323d92be7, 0x7d4ac17d4235594eecc327618568a980069b655f3d64b5054d5485b7be69da6436ae0035a5241c582502d80020eb3295b332a60013bcdf50b43edfe07adb80a290094cd84f2e60ec289b9918b991ec95f3d64911702e15c4, 0x50b43edfe07adb80a290094cd84f2e60ec289b9918b991ec95f3d6e517252445c0b857128525ec8d74e6c495250d44e585bc7854e95d5a2334cd7556611617625182001645a8b4db2b5919ed702ab4a966634a594ba97d8f, 0x7bee90d38c75f04e08a297a8e4bb21ac7c5022cb25365b669c0003e228efd4b80069ad4699d95a5641d7a2fa7ce15a2508b5d4d4aaa9646a6ca56aace18e048041a46e6dd4f2409a62c16cd114a8cb3ced80026ad353bcdf, 0x8e74edb98148ea0a0b2b27656c2cad0357c0cbcd881c0016471e5950cef9e4a488a57568839a73606a1ef8563b790d5a158654cacb81897a86240030560c4e08a3c13b6002cad2b20e19da6be7929221a8afa5e872e999db, 0xc289bb0b499cb14728d01c4ef37e852854bd43e47cbc646a39336465009c945c95173362e9ceb9289fd2556464af9c66135b2ad34339820d1644c4b3dae054caa9b0350b331a156164f7cac58a426159691a2a7e65d039db, 0xa452f940d08a159553b8b9a36330000b9c19148664d4172002e94289ab14866000851352f3dbfbc271af0646b8e95d2c4fd5153ed342569342e4005d24a52d25c2580ac00004dbfc0f5b70156eb8170b2e6138a5223075c4, 0x4c330142286a344d40024d4f833000009b7f81eb6e02adc0712c28a9ea332fc5eebf57c2fe5f34e548b2ea8e4c37da434cebeaa092ed0a0380000e2589c13d67f5bf51402703d6dc055bae92524ae15a79a5a646a3b2d2e4, 0x5638eb1dd64a575c2c354c698c64ac997000d31a59ab394f7cc1000b7e961454fe9eb382918cc26b7492bcfb9e6b928b2684d546c9a8004b13d67f5bf5155ba54df892f292fd256bf93c135935a2299944cb89909449a800, 0x60c1f8d89382282b299acb52ac4979af50dc266b381d274d6c96bc32c88610941623e41a1e08d83a88d969bc8a34c91b86e000ea03f07e0018eda5b4cb235919ed702ab4a96630156265e965352b2cce9745aa5ef54d3800, 0xc040249ae13cb983b0a26e94714ae9252c2d9626451aa47256b728b9eca1647b257cf2526c24fb8170ae25219c29fe84d084af3d25e488b22d31a59823567282e63b0ce1a1f09a7a56a7508107531551749196064fcedb05, 0x50b23e51b257ce1731d8685334ac8386753b8ea90d2392b5b945ce14ff3724a488356728453e15d26e48c881606ea0edb0560c2b299914596d457988d13359c0ec276b64b48fa1883a4fc00523a4277c468000396ff03d6d, 0xb52074002db6594c48f80050b23e4a1aa0d14ae70dbfc2797307614c2c9ba44452adc46440889606ea165aca3b6c16998ad27045179c27624266b381d23e4a4831586b6590b1a18424c621e41db3488cd823b8a28dc0e800, 0x1657151a90fcf7c948005d073c3eba40fc00295dbfc27973076144dd28e2928591ec95f3d21a47256b728b9c29fe6e5c0b8571284d089298582e63bc74a743386820ea66d413f86c234d53e1372074e7d480fc47e9891e, 0xadca2e70a7fa134224a4999100743f34d5321a3152e85d273c643a403a00295b257ce4a48387e0fc00192be70d0a643f1aa3570d83f0000d14ad92be77c2f7ce287e23220581ba827ebceb387e00019d82b062704b54b93f, 0x7481f800551a560c07d9070cf569f3e3c0b8d36ac2ea594325d20ad590c489c11452eed4969d65e0bc55216466a4a40052b20f8f02e2eea6cda89faf60fc002dfe13cb983b0a26e94714942c8f64af9ee05c2b8948691c95, 0x22c030060000603eec8e3caa36ff2c46829a13968407342710060e634f4ecf430e5e6520138217711c80c80c0014a560ac2025609b99a7000a3c730e600072ce53502520031e05cab43edf3b4dab06a69c2ea0fc4a4648ac, 0x548ce41080020ebfcb238566a0a00c800b7f81eb6e020137492965899146992d2b1f641c33dc0b8571284509c78172ad3e750b3726c1a95334e0443df5d44a4e587d360da9d22ca9942a856ac86244e08a14c76aa5dee92f, 0x5f4be09c11452e4b40ce282e41396e812028dc80c800cb983a9b3f009c3e9fe1e93d161c2700051e9347584e0003ecb201966aa900c800a563ec83867c78172ad3e71562b039d3315abb9653df590c48e513852e4b40c899, 0xc86ca56759a024b3c3e8005d4d4a95907c78171b52c727f90e98d98042b718601309c00295e43a62ad23055d042002dfdc0b8514ae207ea563ec83867c78171f3e13cb983b0a26e042e903e8c9186321efaed3546ac582f4, 0x94714ae9252c2d9626451aa47256b728b9eca1647b257cf702e15c4a433853fd09a112512bcf49b12f24cc88a560771e0fbab41708387e01806575352aaa2ac271290faf7d7c1ab01800083be75e8d457d1642298a1a9d46, 0xa47256b728b9c29fe84509c78170596347ce064469aa2b0f7d691cb3946c0d164003abcd6589403a0032e60e2314eecc41ca68da0832338c80740063c0b84a4a9bdf3520640006e0396ff03d6dc040249ae13cb983b0a26e, 0xa34c97188677cf702e15c4a433853fd09a113631e58f0b8fa80eb4d35276206bdf60ac189f938274a5d7b1163610a80e80067a55718d64ae0b329552ca5d4bec7bea2ac84ec5452b7f84f2e60ec289ba51b25b8170ae2521, 0x64af9c3700c67b5c0aaaccc6207434586532d359984e69490716094018002b252bae0034bfd86a98d31a5b192b213800564ae0cf4aaacca554b29752fb7f81eb6e02c27973076144dd48e4ad6e5173da29009947749294c8, 0x5e8218b9c1a5a284c0d211a8aee0b432756262cb60382a812ea885c7a452c7441d0180031052b03a002dfe07adb8080481c26b5bb09e5cc1d8513752351725251a52ba53624acf6c2d96264452a34a1647a4f4af3d244564, 0x17d2ffa5dc013753201a000026dfe07adb80ab75c0b840709ae5cc2714a4460eb898513761694748691e58ba494945c9599146a6c4e19eca153fc8fa114266e00c0614facb87a17e9000eacca578788c120a766f8d9aa9, 0x4f37e80e50abf897d35cbe9baa093f287a4393288c904c29466d06e0017b245d084ba07000009b7f81eb6e0201806ae3cb4c8c94a5480c0015badfdd2bf17bafd5f0bf97f6f981aba29766ed0a4c897e88c904c29466d01a, 0xb972cc2b0009517a806000b7f81eb6e02adc0240664c4c12ff07283cb815a54df8c8d7eafe06eb8e0083ecbca469c804800c8f71edfa585141f40049cb7f702e15c4ba29743750a4f61b80051cb7f702e15c4add7e2e8df9, 0xadd2543f4e19142a85800049a9f45500051725670cb74b81f8000560fc1580007ebd9830e807e0015bb2626097f83941e5c3a17e0375f90fc002dfdc0b857ac0656ec989825fe0e507972e25c6004962f2d1ca3572534e05, 0x16fc04856bd37a0e356ec989825fa831877e0375f9186002df8090ad7a6f41c6adc983264bf507702e15c4b8d796e4e05c1d972e925985133e6cdcb4c29545848a9374912e269a38a22884dd6469ea6f50e50430c005df, 0x4f52f544d2027e9aa4d935000a11452689ef48f2613f000460741164b33f65b2519ac96e85281a452f13827a92c9a53552026a0012c4ba9f52b92cdd295e460004d59a97488b000bdf7c475800ba494a6b0e80016dedc0e6, 0x29a0013d2679845c80050f515382784fda4948d474f54e1258a42694d452e8e5204f45340024db616c4a580092d6c8a4000c8f91a47d0f1d12bef90ebbdb5ba42db91cc45a6b25ba152e9454e09e13f49aa819eb48a5e28e, 0x4b742a7ecb74b9386874eb2e4a028ccbc5089e66194d00191f235dfadd216dc8e69a93592dc8c95e1fa5493529a4d400647c8d23e57d6e90b6e47350a29a96287d24a46a3a895052e54654249b9873093c27950f3ae7726a, 0x4b742a5787e2e53ecbfd194f4a0e6117200177eb72844d526cbf80029b91f235dfadc4d726485b7239a6a4d64b742a5787e2e54664ca844b126e61cc24d53ba77a872e40026a4afc8f91aefd6e90a1f89ae4ca476e4734d6, 0x26b9329252329a5c8bfcc0a3297141d0e9849e89a8009a93592de47c8d77d3449b9873093c279a094194717f00135257e47c8d77eb74850fd3592d972a1c972602844f126cb900029b91f235dfadc4d726485b7239a6a4d6]
private def c_0_2 : List Nat := [0x4b1398d4000c8f91aefd6e506a226117200135323e4695e2c2efd6e9ac4d531512c985368ca8329a00323e46bbf5ba6b4d426a98a8964ca212be61cc250ea227a51992a534004afc8f91aefd6e9ad35242db94b61f87350a, 0x1cd230a6800c8f91aefd6e9a84d4a6a8b4c7301422869364d4004afc8f91aefcd429a6a1344b79c29713b48a29a00323e46bbf5ba6b4d426a98a8964ca205ca4c94d95e2c291d2493730e612879bd3d13ca824d54327da78, 0xa16330d9d12a205c8dcd23a32a365e287a3a9aa7b4e14d29da4e93500177c554e14e3254a40012966e4005dfadca2cd8a63509300d9800bbf5b945c9b35098d434c0362002efc9badd216dce4b1cc6a0005dfadd216dca5b, 0xc924d52be4a4f342f280cc38d3f24aa6aa327280026d4b3274e300000591f2349bc924d52bcd69863a0de49dca09a68fcfc4d47140049b1d097e4ec87350a14de0009a991e6b646bbf2a49aa5229a98a43a5b4bf22a6f4e7, 0x4b3274e28002e44d52be4aadc77e8fc9538d3f0f40002e59328c9df00195143cc31d0998d8d1239400001647c8d26f249354af3526b64aadc7153c9c63959427e25b92a9aa6fd20a3298944e4ca1e71400002c8f91a4549b, 0x183b2e5eb0195badfdc0b85712e3002bcb4728d5c94d3816e5cb1966960618000136fc2b0c3bd771c06646add78326260bc378a5fde35067164dd1c4d215800002c8f91a4de4926a95e6a4d6adc7166e9ca3d09aa7e269, 0x4aa9f0003231997ac066485c88dc005bf0ad7ac0656e42288e8f2230012f02b4e0b7ea28a5deb0195b804a129f73ce7ea554d29a0a44c59809c130d24a2433140a899159568b28d4460012ba6d4e525d090005089a27ba11, 0xc8d78254948bc37892cde34e09f5454e04233ce9252298146140a619bb44946a89a2c30c004ba4cf2fd3e80001230f0765cbd6032b7056b7e961454e042330130cf7a23449918cc4468de8b51fcb4e26815084b82e659ca9, 0x446002f580c1876ff0b614c2615a7025a5155b804a119809867bd11a24c8d3e22346f45a8fe5acbae26915084e59567d8b94ab2a5118006477ac065c7c8d2a572516a3f969c4cdd4f8002f580cadc15804dbf18652d3e5c7, 0x69a54cd51585a47a5039a28e68dcedd3b164001b98148ea0a0b2b2762ac2cad0357c4cbcf023700164592be729254cd51b07be524000c3bd6032b70560136fee05c29c096911dc60057965e51ca3572534e059f772d094b1, 0xb8971af2dc9c0b72e5e4b14252cafe5fabf094a6c261a25446f0de04469625d2859b8c8e4ace14ff485253251f619ec8807c781bdf3d64cba9de8549491030d6652bc685585933dae162a95213a594ba97d8f7d45242e8ec, 0x4b12e942cdca22c8e4ace14ff485253257ce9de8549491194c61e3cb2201c5915567b56876128532465a8b4d5d54cc45d668941745900064b446893234ff4853bd0a1ea624760000ad7ac0656e00547004d1a4d36fee05c2, 0x64af9e440c30f816c7aa99698d2cd59d6420f859ee322ab53580c59b2c19c274620b600270b510b66bc2d800bd6032df8090054725e51a4d35bae05c2b8971af2dc9c0b72e58a12bf92cafd5f8bc37802b2529b098689223, 0x67b5c29a96ca54f4a9614aa5cc92978947aabf175aac118a4c038001657ac065bf01200a8e4bca349a6b75c0b85712e35e5b93816e5cb14257f2595fabf1786f00564a536130d124469625d2859b944591c959c29fe90a4a, 0x195b82b009b8170ae25c60057965e51ca3572534e05b9778658de04b084a445fc9657eafc2529b098688d12646a164acdc9c29dd3fd0aa4292ab23257ce2c82d9280a81a2ca8f500ed31a59aba6ef7ce5c5fa56c06cb10a, 0x4b8741094c6bf17f2fd0b200177ef660cc2e930065d20f80026ccd749e030000560136fef580cadc88e5d00729616d33a58b8f91af0148bc378af1a70a4945d45a69a2344a8ea8900e0025d26793216c005bf4472e861deb, 0x4a21f0594d78501b87600029601c2b5bfadd14928a7d51538108cc093498688d126463305951874d4228527e186521278b20016ca5d8c300015ab74c04c34468932319801c04dbf51347e8b389cb59768450aa0537691277, 0xcb98392f508c278513756eb8d796e4e050137492c8f5bc32caf0255012002e587e4ab492512701ea0000387cadc2cadfdc0b85712e35e5b938142b0094a23b2e5a5595326e455d24b39526c87e96c9865d5126463b000007, 0x4faa28e80b929780eb6e07c0975aea64629a52131270a254932601a00001f00d6eb7f2a6fc5f90dd94a2901a4a29614521198126930a4f9ef2cd2b00900001c3e0b20137e0375f900e002dfdc0b8401c3e0b2b8815876488, 0x1200003e01add6fee05c2b8971af2dc9c0b2324ee03adb81f0225bb9742534a7ba3615800009ba56fc03e01c075b703d6e8a42e528a7d9b2a2a5b01abc778af024f9352989fa7403400003e01adc026e94524a336530dbf, 0xca591afcdc70fa96108cc04c3446892660ac00004dbf00f80701d6dc0f812e05c2b8800a4e8569192f28d2694ef2c684a124bf2c80d00000f806b75bfb8170804dd2035712460569af0a326e134bd8528426ec972965da7e, 0xadd3526b14d4c46ce8964ca204d654a5795d490efd234d09d27e05600001e6b01a00001f238090016fc03e01c075bab6e04c0f8200481a0ac2e6e9e4629a98b05c87c1496e4500700001f0081a8a402701e04add6fe54df8, 0x4b93b4760009ed3d1448ec0001f6610b20012a03ecc3bd89403e80093930d2807d0016fc744af4ae9667d07c0013f67f2590dc00003935c8f91aefca94af2ba6a4d629a988d9c874b72282b4951553842b00000f91f235df, 0x9a93589426290a96d2e4e8a1d44591ba6712a268f92800001c9ae47c8d77e54a5795c1592c8ec4d1256b7510a2477c94000c98a0e8c8f50001b83e4fccb09602dd1aa39832b7257974458740b296e3b145a6394e93e42a77, 0xbc991804a512500002b0f51ea00003cc21ea00003935c8f91aefca94af2bab74d49ac1592c8ec92a9a2600f525098e42d0f4b6972744dfa1cc8dd338951347c2b00000f91f235dfadc4d654a5795c1592c8ec92a9a07acc0, 0x2922b4b7153312208a799a4a41a0d78820004a24e9af0004a1f099a00001e6194f0006684114f7f22080020431a361fc9890012a0f29530004a24d9490004a32493f0018749413fbc803094000bef79323009ba44fc00612, 0x12aef628e3b794a54e46add26b2d4a6a44a1244a76ba2a026ed0a3be9ca7bcfb4d0956dfcaf96097ced8004b138ee3cba4ce9465f9df0012a64e289a392765f64849c99928cd73b6000944a93660000481a0ac3d72313f, 0xc9888c004dbadd7b300e0cc2e9512986e4260017f53fa2344aa332315a818d99dbc8c0245492c3d2031279ed9a10472e8dda44840000079aa7a4001e5038974961c9a14ed02f12c0004a2459e50012a0548a900076e521db, 0x4085dc004ab9345bca929352e00094293526001bc9545260025416f2de001bcc054f8001bcd524b4001bcb014a8001bce1e4a6000942504a0000038014a00000387d0fa000d7a4a49c93000007988928001289188dc00213, 0x149a9d53f5a54fab2570b1b63a9752f49c933230090fb8d71b253c6f8e31ca540756b92d27c698ab57163f143506b606c68edb17f0f15dabe6c413d220a446d39315a1cc558a9334b514ba4f981368ec9523da5de8d3fb, 0xa9eb48bbe33c74d371ae38c73619bc0a155b5b17688c2ee0029353aa7f4f9266460121f5282d2c678d529e38c725dd2d5ae3daa2a4ad4152e7c11ea9b5391f8bb8004269094e0004267e94d800a2544544a9700084d459ed, 0xa754fd69633c6b8e71c5aea9d5c1b7b78b102854a013c6d8df1d630c7d8fc78a915fd58da858db1d4ba97af95db5b2a7a10447492919420e237dca0ad367948f2e465040251b92c2ee7a508000a4d4ea9f53fac95c2c4d8a, 0x84d69ae4000a2d4249a98093d698004a297a442c200142a8412f576aec001c90b4ed15d800536a7129a3d4a015956ab000084d2d2ad00193141c9997e9452d0005148f4f82188d68f40021344894c0053eac9626c5526, 0x992c9544a6249d2866e5009309daeb28ea10960e84a45033dd7627166600264ccb512c94001e99b2b90064894b815956c94a25447235d429733d91a8e15534684d084c4a026e2ecbac9c52c4f7648002d95b3a276d2daaec, 0x258002f64a9c8d74e4e61995724528a8993a93a68cc49b4a3adfe1ba469bd3780049a9bd378004df87137800648ccd9cb410008a122200672ce40022e46881a37339000c90f4cd95c803244a5c0acab64a512a2391aea14b, 0x1b4e4d08000a7d592c4d8aa4d4ea9fad2c678d71ce38b5d53ab836f6f162050a940278db1be3ac618fb1f8f1522bfab1b505e7636c752ea5ebe576d6ca9e84158512a8c2b4d99e5c8c024961e9576b08063414de9425d28a, 0x96c965bb800a1f44531b5900084c03ddf95296b09c88577229a548ca141f12f27dc2b859a500042652ca45df95296d3f4be4ef2799cd2494aa2d3f87c9c3255a50004ea3324cabb0001f5082100000487fa913134703613d, 0x50338d3ecb69709b5d80004ee9ee8ebb80007a42b2ad6949466cb59367432873a576121dd800000f355d6b2567334667a8e7600013114d75a000f485655b365ac87c4faa29bba11646e25d34c9512e9400213422844004f5, 0x27019c6a39979a002e925d3caf040000c3662b4b7153420d29d80000acab4a59e9290d2928cd96b2ec242a63a24a31314d164ace5a50000ac7a5a52519b26cce814b290ab52e3b04fc96e68cbe673325dc297a1a7b466522, 0x9bf3c53ba729b9455433e00017b254e46add7ba7cdf21d77c323a5d91739edbdb8b736eade3dd00142a8112f19417932bcd79a001d85d2038f04d99e5a144bd2f8ca0bd369e6a4f55af512527776000003cc17a800289511, 0x7c40026ed0c80f46942a789b90240026c4d73ee03800bd80064e28990d2a6f72554db3eef94efbe2a152ed1a9ba9b1fa800c0723303609c0f821f5000bd92a7235d34a35b92726291923adbdb84bd6e67fbe200144145d23, 0x7ea002f649ca38a264327badd7d936ca9bdd48d404bc4bb7be6a8eb002f8af9cd3bea93e464ab49c9625c0eb0017b24e4a9c8d74d28cab49f5b944c9090d9453027b002f89f53f597295a4acc08129793cd0ea34a153c4dc, 0xa8c84156a60001386449b33ca959e6ac24ca3ad300001d6ab4758000fa9e68d0eb1d60028e5bebd95bb2649c953919eea6d7c0a2542c869dc3ad45c917ea976e9cd4b7e9830728ac1a96075800bd92a6f75ef9aaf8927cd9, 0xe15b23e46bbf308e2c9b26b2a52bcd49ad3b931286a2103400007c8f91aef85693730ab74a99a935a603cd3947a1e680000e15b23e46bbf308e293595295e6a4d69dc98931d1079a0009448a76000244bb04c02b4b7153, 0x128b44b41832debfde958a5dcbb5638df15e361d3b0d0a9044002cca76c9c7930cb304318d38a67e0c602e3cb2301b2038a00071401647c8d26f249354af3526b56e9bb398e525b3d14313c40f00095e7e4e14b26c52c800, 0x1f800294d9c80a0019e955b32c9eb25708235455966280b069a6b4b5ec8e0ac1686568e0002cca76bc19734d21856d863271e50680033d2aab329db27ac80fa08879a98c698cb8b2dc6341895461b0440007107d5c19e955, 0xb4f592b833d2aab329552ca5d4be07802c8f91a4de4926a95e6a4d62dc634aa30d098150350467a58e948bc72945651c3df5f26b08d2f75fc13000094116bcd1c00051e4849080067a55593acc7148e29fe421f990559405, 0xa69621a2a24678908091fe0671b4aa00067a5556653f6b02555094a00169eb257080ca442a238115629768540003f96653f562de29f63ac76d602a5416c4051ba37634868da7340aa61500002870ed904c167028b3c2a000, 0x192401647c8d3526b25badd933251359369e12cc95a4948d3a4df4c46a20797293343adc8e61d130c7e5a707c4859e95564f5932d04c64d8902a34d6978e9781ad04d588ec954a98c6401000b4ecf4aaacca7f5c2a094a, 0x2a7519082ad0a80029f564b1362a9353aa7eb4b19e35c738e2d754eae0dbdbc588142a5009e36c6f8eb1863ec7e3c548afea9eb89b65635e6bb6b612c9c2980048561eb9192813f76125456bcda8d0340104c0004a001002, 0x4b200288d1252e6bd251543fc002f65ee952999275ef9aa550002ada2344890a9725941c552766474819c9210003313a8fc25800156c97cba48466339a0f47d3b121000ab6920fc1549d6839210012fe4ca511f80005696e, 0xb1362969633c6b8db1bd4eae18e1b7b78b118e450aedb5ca5009e3aa9f8c31f2e26d98fc78a91104bfab1af3ad81302a1b32421f4ff223561492919420e237dca0a94b24f4363c30980003ed1c498360c6a043d27b0bb3fb, 0x4c1748a9b4ac8c446ea4943fa7f4002134b5444569d0817758fecf89e52553449a3fa000039164c00017f07d0a8450d793d0d83694ba23561492919420e237dcd0540006ccff110222ac249c913b61500053ea4d4ea9fd64, 0xac9626c5526a754fd69633c6b8e71c5aea9d5c1b7b78b102854a013c6d8df1d630c7d8fc78a915fd53d7136cac6bcec6d8ea5d4bd7caedad82082605455b446891380ce350fe9b32424411b9e525e3282f39909800156d3f, 0xbbf2a64d95315a5b8c4cc31d1274340d6274e553a80000e9d57b8009ad3508d27500001e6a25a000bf8ca054420650002fe55b4468954627019c6a1fd366484882373ca4bc6505e732650004a8328510004a82882080053e, 0xa9eb89b65635e7636c752ea5ebe576d6c0981cc411443289680481a0ac3d57ba75c8c119c513f312b50a7a5216e6bdd686827544a8839553662065bf80980028dd1a4086346c3f971400003e479ad3502b275c8c11859cc2, 0x1961587aaf74eb9182325027eb512b83e072eb5e3d12a2039c7b103536a70c444307200147903206000039351960029f564b1362a9353aa7eb4b19e35c738e2d754eae0dbdbc588142a5009e36c6f8eb1863ec7e3c548afe, 0xa254446a0672706cc9083a46e794978ca0bce642a0006f0bf83e85402c6ccff03a446ac0d7d24a464f4360da2841c46fb9a02c0014a0ad2a60f80b1af52e88d4da9c4a6ac232d24a460a8a10df7e0058000f15229680481a, 0x720029f564b1362a9353aa7eb4b19e35c738e2d754eae0dbdbc588142a5009e36c6f8eb1863ec7e3c548afea9eb89b65635e6cbec6d8ea5d4bd7caedad81301c81655b446891381a8152e90ad3fad29a0bec4a2058002ad, 0x9160712ed0a4be9fa5f27b77125c2a0e70017b254e46c8f3742a4ad4cea2a7dd224e4150004ddca57b25484ca049fe925224e73dd2b4ab94c9452acb80a8002f656e952a2d42524a45269392734ad3f4260004c17497234a, 0x3cb4245696e1ec00c0060191992c7b51b1ec0024ea771b54690218d7f23d800524a46508388df7340a80003936600d720e70540607b0fc450911004660300011720646919c7b00017394af614b187242294889a9355322bb, 0x14a5f29030004a07b0f600001c00e037d43d93ba7bc0e71934ce71ec002b6e061ec000d9a6015a5b8a98393628408a0180007b4098f15220603e8033669801f1b1006001280030746bc9e86c1b40a911cba9c03311ba7b, 0xc6b53b1c378b5d5b1b7d88142bb54a013c758c31f63fac6bcea7ae26d8bf878a9102c051b703161000c0c1ed6a1636c752ea5ebe5300ad2dc54cbba4c420e289e86c1b43d88890e52611a4d15272a4843c07800001c81921, 0x5e753d7136c5fc3c548816028db818b08006060f6a500f0438bb9e916a9649e86c1b40a911cba9c0330f2bc14f74283c0004a06bc9e86c1b40a911cba9c03311b9e54f643800526a754fab2570a7f626c52d2c678db1be39, 0x2a64f4360da76c0a91720667331cccbfb2c11be38a0a0f00029051e400360c6bfb2a6002541e628800109a8421c0029353aa7d592b853fb1362969633c6d8df1ce35a9d8e1bc5aead8dbec40a15daa5009e3ac618fb1fd63, 0xa7d592b853fb1362969633c6d8df1ce35a9d8e1bc5aead8dbec40a15daa5009e3ac618fb1fd635e753d7136c5fc3c548816028db818b08006060f6b5065f636c752ea5ebe43c10e5c926a601e91ce6a8888b53d85d928944, 0x2c0d32c8da9c88d36ca9072eedc56e810530a74cce43b30c32ad977000dc96dacc31258cca315627668cc80034804d541940003f8cfb023120000a1a36e45dc002e85d2a60b000042654ca980029630ca42d32a60029353a, 0x476c5585994062a744c8a670ede8121e6000b307f3722aacf56dda9c8847aa8e62ccb520d1a9d332664002cc2aacf6d4e4469b656c8b4c2c05df3266553ab70d1b7102067c7f1992ee00166643b30c32ad99f000b30aab3d, 0x33390ecc30c348d45a4021a900c4cfb8dcc80d4cc800aa38f010813042001b91775b6b32d4e4423cd36ca8fe60ac18cc9e6c798a409194b0e6897a5806c2d8c141990003f9833052aacf6a41892c76031466379ec6165d9a, 0x2aacf4ccd9533e042a88145ba5ded4e445b6d3721d98674c3010adc114798d14602c8bc5b0021000b6d662f45f4be0b26283cc000d20216a20840019969b655b837102868f3119f0005dd6615567ab6ed4e4423cd36cab72, 0xa6e479a6538a918a8442dec44040cc800a5b6a4bb80069b655662dbb525572233d2ee664cf810aa35681090760ac187e9e66a2bd0b25806a6bf4842cb5aa22c10800c795456615567ab6cd1460b0e590ca2f16c0798002cc, 0x6dc0c584636c6f8eb1f8f1522bfab1b505e6cbec6d8ea5d4bd7caedad800c0c0780fa438a9ae49353028fd163d239cd51113328a1000b53d85d8a25240da5006fbb733cff0b146f8e282801800b30ce43d53a043499a3177, 0x52804f1d63ec7e3c40b1ed0069680481a0ac3d5e6e462924fc0c40d50d3703680200400003a133941b40012838a060000163db49a9d53fa7d592c4d8a5a58cf1ad4eae18e1b7b78a9f8c31cdaeb102854a013c7cb89b6014, 0xd04e9e4111000cf4aaacc678b456596812b5283c00067a55566564ae1656cc53b0f225175ae102112db681800056044ad402c000039720060029353aa7d4fec4d64b155c169633c6b8db1be38c738c2a7378b5cdbc50d88, 0x67b5c0aad2a598c0696535a5d4bdea818ab2dbe9a0a158c4452094a28000003d64ae0dbe9a0a152991f235dfadc9099e955592c9d664d69a811b260569364d654a5795c8903c1facc28f71f524a4759582b060e250a4e91a, 0xdd5bb0142e4000012f4710bfca501d5e2b2c27162000de42704e00013b2104e000de40e81d000bfd63899294000015981421e94a2cbac962aa56327105a013b2b02d8e9a6140294500003796ca52800554b2ad2ec8d64, 0xc8c525e6c0d0da88e91d2400726401526a745029a0a252ab1cb119e0f559565d6435eeb4670aeae121c4a2824eed5dd850b536510621f48106780021319c33800534a761e4b930c62e5a31e2f0024564ad37369cd40d119e, 0x58c56077e286525a0fa0005969044a1ec00149ea81c533e7980037963267c00002a4d4ea938f16083cccf19faa1538e29cab4d635c5d8e2134bac7d2f33c001bcb1a394001bcd4c38a00294da533e0007a85627e9680d009, 0x1be779d5210001592b800209c7b120ac96df6284a30ba68a510220a0000500820404f8f6b5b82408001c3b7ead60d102000ac95c0f30026140487fe3cc74a458204e3d89051c1a36df62aa534c68ed60fa1fd00068844acd, 0x47a0009440f448000f31fd06a82b1e01259f5915358a0ac3d49f83ca4d4eab858db1d4ba97d8fb238d92d01a013918a4bcd81a1b511d23a481c4013042843bd7bac76162b47eb73a76652b2b4d5ec6bcec1b49944ea14d58, 0x6a8408923da776607930c3fa002b220a54d6282b0f527f8f01e526a755c2c6d8ea5d4bec7a5a0340272314979b03436a23a4749038803932890012c960d5956594235eeb45093a90ec89e1a824ee5bcc40550bf42de8983, 0x2e83d42b13f013918a4bcd81a1b511d23a483bdf329035ef385998b7f69640024210c2180052d0609080037964e840003795627f400002a4d4e8cf1e63fa1e92001da77661860f22b4bd8cf00033c7982b0f527f49a9d1fd, 0x29e3694da750000f83886c74ea6c000f50ac4fd2d01a013918a4bcd81a1b5201d20f44d111d23a4800e4ca245049ddd850b25471e109ac65c89d10c1f4ea0014792a2540010993426800147934268001099d23a40000d25a, 0x292f360686d44748e9207100749a9d00f0f42180e9731bf4eecc0232e4dcdb6b174067a92cb042249d4d7a52ade53c830fa8292004f89f0003d42b13f4b406804e46292f360686d4474929180f1be32d3a2759beeb5290af, 0x13e00027591560000ab9a25f49640019e3fa0490863700549a9d1e66140d44fd64b1a82ab858eb22b2697157a774bcb9373b1e689562fa13e000011e633c7f40930a06a0cdc70a252ab3c2b0f527e0f1086374b406804e46, 0x4cd7d3a8002ca5a59c1690003c8ad2f633c0007a85627e9680d009c8c525e6c0d0da88e91d240e200a9353aa4e678fee374200481e09f1e7668c9b04a76448b93734b2ac007886aa05cd71d981bedac19a7535e2bcb839e, 0xa68c5c5163c5da679083094ea0cd850146db511482a05c23bc13a596beac4b2a750014a558ab1000bbd96aa96aedb4538a3212e3db5afa0642315fac1540ce013812134d7d588001e6c117d0f12ae56d84969066dad97814, 0x5820018fb14596afc00564ae00095dac9b34714cfabb0018c29353aac95c2c6d8ea5d4bc0153b09cac0b958f2aeab1792592cad79ae2bb576001bcd6857600001526a7549c0787a4802180ed502e608e9de385a2aa6cc172, 0x90ea093bbb0a164441aa0a6168f6c7b1f0284495facf58e284670c415ac88b7988306ffc888003cd8d801306a4d4eab2570b1b63a9752f61405185ac1482dbc18894642be569911222001a3958686b4c0058f212afdc68a1, 0x35eeb4d45346440cc7eabf58e621b309447112123ad3702d351b22b4286d0ec450456001bcb7c5a60004fa755768429353aac95c2c6d8ea5d4bc7a85627e9680d009c8c525e6c0d0da88e91d24007265120023cd594d7bad, 0x35eeb69a487144dbd41277596b1d60bb0a163385732218860cc43ff1880002b0f527e27d3aabb420444b70f1004c1a9353aac95c2c6d8ea5d4bd2d01a013918a4bcd81a1b51183538a82985a3daca5031e2a6b2363d8f902, 0x676603cb546185a08880013e9d55da10a4d4eab2570b1b63a9752f004c18888f1456312a71ca71763c848c40001587a93f4205b801306a4d4eab2570b1b63a9752f4b406804e46292f360686d44748e92003932892b2940, 0x27e95c4f9ed92b3865a8aa4b8ec04f80000549a9d09f4eb592c6d70b1d4ba97abb4203129d84eb1e444c1b041e43c5861e6b3027c00526a754eca059871adac8481461660c001ca716424a000009d8f29353aa76aed081c5, 0x3cd6617f0000d80f838a3d5e40008a14227af0d1e8004261f83f00000e8ad1b0009084d684ce4ba245ae907e456000039ca39400242135bbf2a645116ba41f8e50004ae3127e1c60004a0e30c4000968048cb0ac3d723250, 0xe6e58a00000f2bd8080051416d3ea5146c0004fdd24c07b4012500fb255454e19742a8e34f43948d83f24c4f74214ba8946f4401f24e4cb34667af26084489b92d5fc7f43285c77e72800526a740098353b6083c878b0c, 0x63549291a8ea254427b2654c92fe6ccd5506a212e51aa3939d34b1a0013f6db135c992e8664af9109912c4f2634000554e19132567c9b94acc50001ed13e982e91ca2968d980a579f175aea646628ec0a427f4e3384e5000, 0xa249965fcd9506a212e51aa394193bb1a0016d89aa6495ed07264ba199381a0800a4948d4728da249965fa8351146a8aa6a68200288322a4948d4733a0016d87364c19942e70488b736e92c5bc9bb6f991000b6d3789ace1, 0xcb52f544a87989479342680004d65b25ea20d05475024b9349a080026b3565b4d04bc972813410012ea9252351d44a882654c92fe6ccd551099d2e51aa394193bb3a0013789adb6634ce9323419ab2be7dce797549291a8e, 0x22c4d67ccafba4976f64a903938eec801c8d75ca5e52ba944461a644ff4089a80022c8ac554e19132567c9b94ac458004de26ac6a84ce46753aae8916ba52d92f50a4b6d067ea6822c0009ab3a4c93565b25e4cb42a8925b, 0x4d0000f2aad367918f6cf74567a473a5d3be8ac001ed55b3dd1b1b3c8d7511581ca11389615d601896255a2b0007b556cf79c28d89ad12a2252d3fa5c5d86e66ccda4cc8ac0025158538d39a729466e40000726a4d400314, 0x3daab688a64a049fc61dd4bae4d5765124cc9726d1b99e09a1094cc97c14e8505e45619c01526a74c197f53bc70840b918130e81d00bdb2f25f4f3598a6828922a4b595110bc2d717c350653b22f000126a4b49600003cb0, 0x4b698a844e2a00b0938b245d8a058d0000a6495e5a120007a6854e546eb092acd901938a44a5c2f2000e51e53da27d56d11a2419d1b1354ba99a852680bc14cbc1252704bde597800027d1b1ca3ca9767181cbb26cf2314b, 0x560009434e69c001bcbd269c001bcb4a69400294bdc694000f4cd901897244b430006cf231e9ba88ad1b2ad2967b5614d9018c9255c894b938aeb2714b0bb270281682000f6aada234489c1e90ce8d89a94b0bc4bd09268, 0xa228d8e51b3004795159783d25e58d3065fd8e108341a1096cc0b434a325015a680560029353a004c1a9d972c70178339ed26a14da517d3cd6629a0a2496a556502b5ae2f86a0ca7640ac00526a7481cb697a69c01415c40, 0xbdca2132d1aa385e927c91512992f7df10037c936df39be9ee45df4002002f64a9c8d74e6ca6490c9ed2ed0c2f45e8005ec95336a69a4e155232842772f40014426c9e45e0001ed13eab41592c15541c158003da27d56d12, 0xd8bc93c3065fcec31c2103165b1499ca000ab43ea233caa0a853c14f27a68e001a209bdfa97a00027cf69ca0569403e9fe92aa2911e512f13868e0aa3ca9ee853c13d20068826f7ea0ac005ec95391ae9d6eca2a0e4e64c, 0x188c8d41d06a2096d32cb850600003b3a5060004f82b4474929197aba49815687d39445a84a5738c972604d94f09453294994f37723256ba93baec5dcbb47280000722c4580009f0fa0ac01282a148dd3ca8007d46a8e515, 0x5009781f323a354728acd950a1b17926a608c197f4ef2244b71c1343fa8412b85c3173b9dfa930865c19d1e62eb6629a0a2594b5c6d0af1bea6ce500000ede59d33a0014a5ec33a00088e925232f49815687d4a045a84d04, 0x4b87413ebb09c591aeb5d46d8002e950a46eb083e3a54fb381af000a2344991a500fa7fa5d2974c13827ba4a498988a4bb09e096d3550aa40e253500005627c0122355b4929187d2f4982e91ca9c2a0d4150a46f43a83279, 0x6d8002845024b6972693710009a9af5d24c052e88d12646dba8425b97d9753f4d029097127c896e0001af5d24c052e892c29b2db1d2a81930bb14627e9b8db9d81d0c8d75aea36e0012b247a4f6dc002e94d94c141e444e0, 0x694000f30530bc19e9353ab301e69a0a26f4df007aeeac8252b838a0002f86a0ca764df0002ed59e218092bb6f4000f4a4f4b73426965d6ea001e0ac2018dc00026aa2344991a60ba4d79b829797b9772d5226e2b0940b6c, 0x69439d289df9673dd2b1ca00027ce502b6d86ce88d123b6dc2855086ea9926ea663ca17aece464d452d9186749f751b8cc0bae9f9762734233ed3434a5fc4e097a126940002985e3fb8dd081816945f4f338a0f559164d70, 0x5009cc00323a15421a538a21c54c2627ea3148944d16cb5375392739f613000323446438a9c9a9809fa8c289a2d96a6e84c3a098127a6391e1300007d494a25c50004cc96cf4b4a0000ac4f9caa234493536c36676f23370, 0x49943ca4a231f89ea86a5c4f13013980064688c263c15847a66ca634e69403eb8a974a26704f096c6be8e24c74c9acaa279292ec32b84c000131e0b23446b0a6c9e921c54d721b3760d79a525c4fcc968c522712a2686d16, 0x3941313986c004e2a852377827a53124ea1e6cca4a2307d49291af2608c197f112c704d0fea103165d19d040088efc9692ea1a9713c4c00800012da777a8e280024a4e74292d9e94c097cf2a730014712507d7829e4f4a62, 0x13e1f43600207cbc9832fec707f50818b5265c0f3598a68289bd2ca1be36857a9b07c00109e54732001e09e90fa940a4d1ac8c9e6ea1e59bc9b52bdd6bb1768220fc4f540d444eebb8e5000223974b0a5c04400027c3e82b, 0x17633aa832c54c2544a800b3028a9a0ce000c1890134594b55d12ed19c2ec64bf31760006f8da744e880000260c840fe8710d879acc534144de9652d51be368643ae8002a5d28009500d81b00000f7c54d8002517b8b8000, 0x17600015a23a4948c1f4ab50027c3ea79a2a9e0d986c3fb8dd0818b2d8a4c1e836074ce8ba97112a3cc779e6520aa86737a5aa322000ae156bb84a8003fa27c3e86c5260d90802b447492918714a000a93b0460c4b5d2993, 0x1caaa8b15980f34d0b41fb47cbc22195a2bc90235d647175c072000426895c580042690cfd8004267ece10006558a078b043260031c639596284b8800a4f542a71c533ed01c5d91c6a5645db4d176000940bb176001bc9c2, 0x1d61c4f486c3945c47217567411423e3c0b80d949bc31c038552958286bd8948197bc900e90190004a00c8190012a0708e1000008b882b44748e922fe2841c52809fa4d4e8c9ad22de620e11f15260eb1e03d06cce9e40e4]
private def c_0_3 : List Nat := [0xac95c07084e3d80640017e7827a71e05c69c0d9e40e11c20029353aac9636c8d70b1c53a97121a5e6d4d31aeb1e4408ac221c20003d24003a67822800004a5415a23a474917f14213e1f49e83e366f052f00c957364f2e18, 0xec001bc90a1c8001098e11c2002b257067a555665344868f85136f5965584a225432d5cfd1f08d63840002b4474929183e36627de09e93ca97a6c80c12a2ed7f1420fa4f655a804f34553c0710d8008b881931864cb7845, 0x12949a9d58db1d4ba97af957e0e9b7a94664d610253f616c1982acb21a4f4881f4700d30b3a545acc2a9aa981b468deab935be270578110ed2ae5225141e39668a2e4692043b0002841c5e30e500093cb6876980a4ccd152, 0xa1c97a6ccb80182545d81919c1e98f8e1ac8286b858a528906a50271380640063ab30b2508526a75636c752ea5e2517c8e4ac85a195876b14b2ea7e3e1e0b8997e362ce27000598592840b432b1c8933230090fb5643656c, 0x8096127cab032000038ec0800004f87d05672826273080066855d94ee9eca4bd43cb37b23257ba975aec01900027dca2770320640023713ef04f487d4a07281580273288e9252307c5c0d99e5536a013cdf2a2a9b53c4ed, 0x170bb9cb8ca1700008e91b9ad8107080025180c5d8000de27c24002608c197f11b2838e04aa10790604c397c0c2f6c4e00051e4e44a80005627c3e819761426846464f2f068d51c3d2a153ddd49b88deeb6184d293a7f4b9, 0xb1d4ba97d4e38b63ca00e50001e8798e53cc2e0001e97701784e2603669545da85c6e840c09871e63bcbe3db3cc18c308b80f439430800593630288e50003ccf312f0de27cf48480bc0084a8ce792de870ac716a375d70d5, 0x19cc3022d64ae0251772ed17c329cb8ec00049401526a741eab258dae163a9752f170394758634828484a1365f23ac00526a741eab2570b1b63a9752fb1ea995f9367162844a2d3876869c090d5823ac00526a75592b858d, 0x4f61792f9dfa2d3ce5c4b34e414e718613fabf8979257983ac788ec3cc064001e94be27c73a5197014e5982b21c54d465184f74582f3b8a44ab69389c25e494308eb1d9540e299f1ca3cc30800a4d4ea9d8530bc00acc079, 0x60949a9d53b2e58e1582bb4b23fdb98e500149a9d53b2e58e001527aa0ac030b045fc8415da591fedcc4e000a4f540e299f1ca3cc308003940ac4f84c032ab487153a1f30146359a31488f4a601cef04d99e503894685646, 0x2534291bcdf7829b6f929b2e03b09dd1a4d33ee5d524a460f81f0004f6796848ec4ee4ee8d1290001f4d7a4aa38c349d8d81d879485279a14454001b33ca9392f9e92140001e11215ae4c760000505959c0eb000bf908002, 0x782b4761eb7524107ba5129d1eda1239208000d611341f064a700051e3dc7b80051e41082000a520c29f1a03aea5b1009527d0c8a000049a7749c800761421b8136000ab68535e6e06cc8a8000320ac4fa500fa454360da, 0x2e58e0e502b13ec117f2ca3fa8407288603a08d3aaed5f4c5c7f95788cdadb98350663adbeaa46705996a83e2080f80007904e21920598a694ecb92ad21c54e4d4c022a4d93f524a314889f1394625028fbb80d8368f2a60, 0x1f4d0b9317520221a7a75024dac1a8865da900e502b13eab4871539353008a9364fd4928c13e2729dca051f7701b06d13d3cafd93003c140b9131bc491e450811ac8c62800024d140280000021383394ad98a6949a9d53b, 0x4da28000104a4948df314e00088e5d2c26ee4100010235e9288526049896dd81020001f5283ce27a9ec151e5a1288e5d5d24ef3d4a4a6d96d3ed28a559244080001d0460084e0ce52a0fb1c526a754eecc30c08a84077c37, 0xb1a13ab858ea5d4bec7aac3060d419b0b2043f5b983e000404093692040001f0021383394ad26a754eecc30ca685cb1c01905627c0788603a08c22aed62e84077a901409403eb0d2054291bcdf7827a4a7170366a6d265f2, 0xa94dbd0510d70059cb42d6a695b31d01905627e852377827a4a71b349c1d83b0002764f68e152000de4500a000159295d70c7665c06a415962505000000549a9d53b1396618603ec787f42704507c0001f526a754ec50564, 0xf818bf0002505f0be00000efa8be0000fa42ae92604a02bca75084b6928360da2c4588003e72bc5880011427ae4caf0003ca5588527b494428005ec93b2713d9560009401f07aac95c0013060c38f1208941708405058a, 0xfa5483b10a4c0588d79b10d83693d82aa1288d2d92b0ec003230091765f0bf27bc0f82136cde5126224960a4a283cc65093cb36895bd749e97219dd9a1a88495800250630c60002252a6e89104f7230c600042782cc4000, 0x48362a9a094a945a16887655a438a98399347948a9364fd4928c1997701d80003e0f5592b800260c1871e2411282e1080a0b15529b7a0a21ae00b39685acd617a1f4530a469353ab1b63a9752f5f34d2b60193940ac4fa50, 0x9fc14cc400000e1502a00049a36c6d8006f24ac9580064ebcd9595a60ab5e262f65e0689522e06fe0501ab0b2560003d564ae0009c42a61287b14a54a04e2800003e0f5592b800260c2e1080613940ac4fd26a758f05036f, 0x4c6972479d02de1d4c605ea1aa0671ce93e28651f46b310000943df3180003a9967f41d40010e9344555693639054d3f518366797232e46e017897a7b7707a473d164be944ef8549673d5322569e6620929bf776620004fd, 0x366525d85d2c96538b150a32c000e5526a740f83d564004c1830876141628b8d703d8b2c508945a6599691c2170841799932b4d369a1fb6af645c581905627d5690e2a726a6011526c9fa925221b6818c91c83109801e2e4, 0xb14b2cb89ec142252c8af35a6598c9ad92b55616912b3109403eb0d32d918a710a2c4980d7dd41b44f4154ba33e88c0c800ba4982492513a175a6ca639e067c001960fa942852379bef04a71e92e09314da6dbe453800250, 0xa94538b42d62c4002b858a580ccaac0892b2d30a7000a4d4e83c8ce5da2184a58c0a21d80006100549a9d00fad95931cd34ae0289770947101e520ad31705996c83e0000ac4f8023940641f07a60c2e2b20614215c03b0a0, 0x142f0d699122cc659695582564ac002cb58e22ccb0000d84f46d02a05400111cba199380c400007c184010760f42e2b2210ae0589c42415e762b1ad915da28569966326b489595aab05880007aac95c001094596bac5158a, 0x32940c409f0fa0f83082ba4d4e89e86c0544ac3c8ce5da2184a58c0a24ac0003e0c20083d0b8ac8842b812b128b2d758a2b15528a71685ac4ac0007aac95c05c02ba474903894207c18401388482bcec563cc6b6457683c, 0xc0a5a000213bca5380012b29c4ac00007b865380012b25600003dc1256000b103e0320ac4fa500fa622925232841c4959b305437d2524c3d2474250b772c0a80002b032940c4523a480f8308022566bdf30760f559495800, 0x2964aee294eb905a3230571869c24c29721d3001f1621b41b09ea6998f29a915243d2184013d073436c6e99f236f2024037c787f5e18f12278d83d2cbac828ab85344821e0cc83700000963a9119c2803d58aac867c00213, 0x257714a75c82d0963230579f13e92a94b1869c24c26998e0ae915242c41869353a1b6374cf8f1c6c1e29dd981e4c30d00003fb8f00107a59759051570a689043c1990f00001582a13eab40c92c9113812c2514fb3e27d255, 0x9113812c2514fb3e27d2552964aee294eb905a3230571869c24c29721c0f8b10da27a9a66382ba454903080206e1bf1e1fd340fd8670a20f54d2b220a1436283c63621b529c016706e000fe89f054ab40c92c9109467027d, 0x257714a75c82d0963230579f13e92a94b1869c24c26998e0ae915243d25881f0610d83681b94127c67c3d29816a374d00480deeb81b8000f5592b8002a4d4eb1e45d3d8829b7878b140c584358afc6800002a13eab40c92c, 0x2cc834c9ad22b45bcc934d7fc1d4461513402b8cf94124ce0486ac106e0001421a8b06b914a1c7ec4c09343a24c0014792624c001099302600014793026000109a2235c0020639e00a6800009f054ab40c92c9109467027d, 0xa741eab2570b1b63a9752f170840d983713e0a95681925922128ce04fa4aee294eb905a12c6460af3e27d25529630d384984d331c15ca6a45490b103e0c20085006fb14a54b8acb3d82844a0db1ab63d98b575a648903200, 0x6e60340009527c9009c9d78401d40009f054ab40c92c9109467027d257714a75c82d0960d9e460af3e27d25529630d384984d331c15d240c20083d0b8ac8842b8037c787b1052416df62886894a94e003c167c6c0dc00526, 0x273514ebb173fa50118c200de089df00d0001869353a0f34ec4f82a55a064964884a33813e92bb8a53ae41684b19182bcf89f4954a58c34e126134cc70574900100d45c8a31e075b1b63a9752fb1eab0c1835066c2c810fd, 0xb314d0fda3f8fe0dc0050ea1a9ec1100013e0a95681925922128ce04fa4aee294eb905a12c1b3c8c15e7c4fa4aa52c61a709309a66382ba4549030802a4d4e81bd3bb301e46713e12a5c98653452a03428d8c48007411845, 0x3847d41b87aac95c03c0a0a687ed1fb6f170e2d0f46c06e0017a2a603a2e00007aac95c0010a1332b2d20b1f1400029353a06e7d4e10020f14d050acb1403160987800084c678a0000288fda3f5971fc508780007d4e153b, 0x97b42d46a809ba0340001905427d5692c9c122128a7d257714a75c82d09627c4fa2965881f06105600a9353a3679192a8571869c2924984d331c06c971b4a5c8702206e5ca9da064002829a0a25970546d80d00000a9353a, 0x4b09f67d4f8bac0a81ba70186522ea64606e0029252227c8c61a8370001f12a9b30540000c82b13e0a8a5aad259222702514b09f495cfa9f1716eb14eb905a006a60ba41f2ea5cc9b2c07235ce6b2521385229309a536dd0, 0x1be1c42bd1c2783607603e3667a52600d0001f5283ce07c15cb80615361e2f95fd4db7ceff27bbeb37c502890ae00109df614000003dfb0f0000945f80c20001e0ad74e15c0004816aeb81f000296ab4964889c094489a0f, 0xa765cb1e6385603bd5da59024dcc0c80000549a9d09f05606406b0460cbf872d3bc70272cc07919c1d8fea1001e2180e8234eb0bcb92955f4c5c0915788cdac75835066df552027670a80b32d506e9403e98861a3f292523, 0x6b00ac00379abe0ac0037956406400002a4d4e806a9260b592c6ab009d4ef1c570b1d8f29752fb1e0650802b3060d488b0b0243f5b980d000c107932b62a560e22fa0560000100d60aa4827526a75592b858db1d4ba97d8f, 0x3200815a10b358dea8d27524076a80231e6aa57d59804a55e9932d07c00001526a740ac3d08608b4ed6882b0000340cd5100549a9d564cc55393e570a96d35a5aa35a0040d2b73a76c198282b3d8dbd20af65e16284a1f4, 0x7c0001595567b992cf08c056001b2ab2056001bce31032001bcb1b030001bcd9601a0029353a004036a88190578dd0859aa760fab258dcc553ab858e2b76603ca48a5c06297d307aa3be9aafa4b2225b4295a640080000d, 0xa4d4ea9d80dac9636ca8180335c2c734c6974d69702ba5ef541f07949025022ae11de04557057030001bcb3c0ae001bcafc08a00001019b29592b857107c1142757707c0002759009c00294d7509c001bcd7a08a001bcd74, 0x6d60982b84500149a9d0021c94ec0c173a4f542cc53e033544432c05da03f1d8a7066df42b8005b4b55638f208a0000163b1c80629f526a754ec432d1480074cf00d88d8e0ab80f2ca2699c03e000de63a01900000872638, 0x580bb54963b0d44ec6c0ec367921261e92361205ab950ec000010e4a4e062a8598c70035c6b2d0ae59430800030219602ed07c00b1d8e4a7d49a9d53b5a29000e99e01b11b1c1572e749ea85980335441184559c59809338, 0x5244489d89c13e000350d872627000018a7cc11490021c98ec3e87829e9680481a2240f129646362eb689510268199e00790006bd250760f053d290760004a24e0780014729353a0043929d8182e749ea8598a7c066a8886, 0x3a679670ad524c108926001e36928309a4f542cc5a05523d8ba1ea7f62762102f7de2e127cc092a71a5b8b80000087263b362eb54bd10268199e00b8000060432c05da2b40163ba4d4e87253b2e749ea8598a7c066a883c, 0x33cc25672a92e87a9fd89d8840be600c5761214c42854c63f2895100c44d058b9205e0000c2400043931da5b4b943a8605d3964b9da0c5000981281ed92a2c0e30b0000008068e4c7062ee901810cbb69f526a754ed68a40, 0xb403b05c1e77f25b0a28b005e176694d041237e0602f000061200021c98ec312774b943a8605d3964b9da05d000061200021c8ec24298850a98c7e5120c44d0e93b50c40000100d1c98e0c5818a7d49a9d53b10cb452001d, 0xaa38ec092ce15a0f14911201e18a925222730e05880041237e06062000008068e4c700629f304a4d4ea9d8865a29000e99e2e749ea85980335471d81259c1d83c89fa3462c7add2580bb45683c5244493000f1b4815282a7, 0xa4f542cc019aa38ec092ce0ec1e44fd1a3163d6e92c05da2b41e292224980078da40a941539e77f25b0a28b016348e68223310175cc929a14a248205d000060432c05db4f8010e4a4d4ea9dad1480074cf173a4f542cc019, 0x43929353aa7621968a4003a678b9d27aa16600cd51c760496707601eb01768791b481584e3801aa9cabaa54c027c7ad1a3160bc8285d1ec5d0f53fb88427417800004034726380314f982526a754ec432d1480074cf173, 0x1622e14d91b0902d462d1a19c7b8679ed92a2aa708d500149291a091bf04067800176940be17e2ac9df03a6d4d339c67000030a480163b0d44edca8c50017caf98b80017d13ddf590e281448b10004291b85d0000629f304, 0x1553847580010cbb54900fa7d49291d151be505fb0e50006cf23009214f06850db0012a04d89b0006cf230092e00629f0021c949a9d53b10cb452001d33c5ce93d50b30066a8e3b024b383b00f580bb46d2054a0a482e988, 0x5e002fa27bbeb37c50289140000d9e460120629f3040043929353aa7621968a4003a6796707601eb01768da4a0c24b9d27aa16600ce3801aa9cabaa5b415454963b2361205a8c5a3462dfc89b87e415238db310394f6c95, 0xa76060b9d27aa16629f019aa38ec432d1480074cf0126120cd6700d54f1198200f580bb6d06384a01d83ca051b40bcb81b31aa5b0f18eb3d2a6ef90b84da280f290aa1537d3ca89a34e64c59d27f21d04dc613f724400bf5, 0x9744e508940a404440005655a27db651e21c4140005655b5440c2405240087263b52e438a9c9a26c4553f27b4ef492911e527c4e4382602240f0a03b75c9278d60f20001591b2ad21c84688d12974c8c4d800a4d4e8010e4, 0xac8d88292620a0002b2ad0305cc010e4a3f45a4d22826c4549152445c1d4930000acab72ea7e2a64880005646cab69353a0043929d8182e749ea8598a7c064791053ca4447e524a4699d4121122b268828000ac8d956a40, 0x76e4d9b80702914893f1560001595694b030900010e4c764b2444e02269601e9ac9f53e09e14e27c4e5db870a44bb13815100015956d24a469c32e95329c000f68aaa0e4f00005620a620960fc25641400213b944ac0009b, 0x1e40000c17345c5442b2ad29749a9d0021c94ee93d50b314f80c81d0460a91b9562c49c24c0f24d249a8ea290ea0a8000c3290bb323281ba942271dd9bae588000184804e4010e427c0769f63b91138089a5807a6b19dce3, 0x49d2b0d633b054000f4a604be7945e8000314f8010e4a4d4ea9d8865a29000e99e2e749ea85980335471d81259c414a885655ab017680f05538a7c0f29f22f52b9f236679572511a247fc6a1db22a7d86541205400003cad, 0x3fe9a0ab3c1584c94b38003e42fa854e32ac95cf2956000328fc4122ac0000c17345c008722280ea1d4000184804e69f0021c949a9d53b10cb440e99e2e749ea85980335471d81259c414a885655a0aa72a6817a96dd8136, 0x3db44a889354d13e9a52664af421a09710000629f0021c949a9d53b10cb452001d33c5ce93d50b30066a8e3b024b38829510acab5602ed01e0a8f6935a234483a9674cc7a4b43332f2b09a5508054000d9bad0f85a0000d4, 0xacab48295105455a891ed21c54e9249a26c4553f02a00015956956a2343cf6953a48a30ab0000acab4ffb231a87b49a9834d0559e0ac299f3472e956000c8cf69351a87fc2b2ad4cc7a4b41796485c5611563060002b2ad, 0x305cc0163b04e3929f526a754ec432d1480074cf00d54f11b1c157a4f542cc019aa2b017680f562ce04d02a61429c19b7d05e0000c53e60949a9d0021c94ecb9d27aa16600cd5110cb0176ad1480074cf00fc760496702f, 0x8ca0bc000021c98e006aa72ae060b9e3b04e1869f526a754ec432d1480074cf446a4f542cc019aa20bcb48576d60481535f0540000c1730058ec13d26a743929dd27aa16629f019aa38e00682f2ca15db5812054d7c17800, 0x43929d973a4f542cc53e0335443cb045a29000e99e0478e006aa72af8ec1382a66e5996a8761b4cb819b6b2ca049afa0940b051241c2b407edc58611d462ca8149a340bc3509f94e3548983d138ed83a0ea000834f2233, 0x5a29000e99e0478e006aa72af8ec1382a66e5996a8761b4595970336d6049afa053db492918df412920e15a03f6e2c309b31ab9181796c3c6026538eb818944f48a99a633cf58cf0007b69201810cb017680fa4637e9353a, 0x716b452019e2ccb5430b045241d83ca051b43a867a602242b44fc0c1eb468f39b11ec0bcf110594efc44ea5120d1f0678000043931c00d2e87a9fd90500149a9d0021c94ec0c173a4f542cc53e0335443c80f10cb0176b04, 0xba4d64752636461f247a674a2ddc67800cba93d31d0f90aa393f4871d4000f6d24030219602ed01f48c6f8021c949ea8598a4d4ea9d973a7c066a8e3b04e0a9970336d78e006aa72aecdcb28126be825241c2b407ec0e823, 0xaa2a4b1da89a1f3cd42a6d7a94693106a13f921358442533a075000a4d4e8010e4a76060b9d27aa0920e100fb30219602edb407ec0e8237167b71c00d54e55f1d827054cdc30d24a4633c2b2ad2a64387e49a9800bcd9a60, 0x3e28fa3e90600088c0c53e60803c010e4a4f542cc086580bb6d0526a754ecb9819aa2921280760f32e94b9fb3843aa7aa6d9fa7c51f47d20a0000c00f10cb01768761b49425d18844749a9d0021c94ecb9d27aa16629f019, 0x1e00872527aa1660432c05db6829353aa765cd2401d047448f6b8b3f67088749a98147e9010605e6cd305d20f898d8094d4da9a094800a4d4e8010e4a76060b9d27aa092111d1238403ecc086580bb6d01fb9753d536cfd, 0x629f0021c949a9d53b10cb452001d33cb0011e3801aa9cab973c7609c153372ccb543080fa4f542cc2edb40920fd9c219e88c828752524381782f00147e902975127b5c5d0f9353013182f4c06cc178000ea15911818, 0xa40a5c828000ad4468901801e00872527aa1660432c05db6829353aa765cd2401d04680514a45278db0d99db41a79119c662a00002b12c4ed41c9e0000ad4451b13519e59d331e92d0cccbcac2695420948000ac4b09e0cf, 0x92aa28901be8625440005655b44a88b2346c33cab1500000bc0c1730058ec138e4c7003553957054cdcb2d26a754ee93d50b314f80cd5165c0cdb58126be21968a4003a679600232ccb5430aed01e88c82d120ea4a4a851f, 0x15a27c3151a3cea14d45b9c31370c1800426398730000eca5c0c00f10cb01768da40a5e85689f0c5468f3a37c969ee84979000f3401c0d0060027ecfe4da5a4000182e6900010e42406f90c41e2ac0000c01d4814f8010e4, 0x58008f1c00d54e55cb9e3b04e0a99b9665aa03d76d27aa16600cd5165c0cdb5965024d7c179052a01d83ca5052e4d1299d22ac5a4a8d23a48814308e61402e0c19703663554d96c3c63ac6a80003003c432c05da1d86d205, 0x5a29000e99e58008f1c00d54e55d9b9665aa5940935f05e03d769052a01e52807652e4d0e9151a4948d028da41237e0a0032f2399299562d2a246a9834da6ce48cfb4ac35400018a7cc10010e4a4d4ea9d8865a29000e99e, 0x52e4d1299d22a349291a091bf050ab1693e28f8018d5a20996698eb4c07ad1cc7a00600328e52a20a2000d1ca3535e59a644d321a5c4df4be3ac00018a7cc10010e4a4f542cc526a754ecb9819aa38ec1382a65c0cdb5886, 0x902d67dcdd8123153951505e001e6c0d054000010e4c70035539570314f98200fa4f542cc086580bb6d0526a754ecb9819aa292168a4003a67811e3b04e1841532e66e0ccb31656d6b540935f05e414a82500ec1e5028da, 0x87263801b031ff1903c72886a8002e87a859bfb0f20013a2699f61840007652e88c7e510512940010e4268060b9a53480748ab1692a348e9353aa7749ea8598a7c066a8886580bb54963b367246433f54ac9753d91b, 0xa7749ea8598a88db41502f1d627d0151a1d60003b297446940010e4268061201d22a3490432c05da03e918df2e694cab3cea4d4ea9dd27aa1662a236dc7003417a6015a27e8d18b0c21e47b4b84a2355044a23c65b1fc8eb, 0x1d60011181801e0087263801a3f132a88a3462d0106120b2e10407999a41400223a4d4e8010e4a760604341401f8e006a65511468c58617fd2e0c807999a414002500043903b297268061201d22a2219602ed01ef3a9353a, 0xaa1660432c05db6829353aa765cd2401d0469ed3cd0ca148791f9f58d864c000f513f920c9000030219602ed01e1d9e7250a4d4e8010e4a7749ea8598a88db4b9a4052e88c9a2533a4544ab524a4637c759054b43d40089f, 0x72c67c001eda4606043002c776f92f3b10df455435bbb7a68000656a0337edf26d7ba67c00192a4d4e8010e4a76060b9d27aa16629f019aa2219602ed5258ec4f970326796fa0b853646c240b518a64c0001801e00872527, 0x5db6829353aa765cd2401d04636d2ed0c43c8fcfac6c340000b81923db49a9d0021c94ec0c173a4f542cc53e033544432c05daa4807e3b3cb21afa0e6310c8c5c524a46a6c6f91b0902d53219f4ef42cd04ff50d454a086f, 0x3c65b1fc9a00001da9353a0043929dd27031542cc086580bb407973a7c065505446da941e701d0463adc5da03f6920e1193a3480806e38316648d999f4f6680f487919c2acf196c7f267c0001801e00872527aa1660432c0, 0x4a0418750ea00149a9d0021c94ec0c173a4f542cc53e033544432c05daa4b1da7b35c170968c87224b400526a740087253b0305ce93d5049070807d9810cb0176da03f607411b8ba154310f23f3eb1b0d70000043931c00d, 0x24e08872a7824e001d8509a109e53dd1a46e808b61e3156fe4e50003da398c41b504497a69a63b73214e2800a4d4e8010e4a76060b9d27aa0920e100fb30219602edb407ec0e8237168791f9f58d86d4001e70c418800076, 0x440b00f00a8d8020000185254f98211210cb017680254e0fa9353a1c94ecb9d27aa16600cd515a29000e99e01f8ee925231be189b58330aec25522213960223b808000c8e1e933264fb8e58004264cc998000300087212e, 0x548ce06f9a0524c1089248385680fd823716941529ae38a7289380811e72dccc779bc4d0e91f74da558114b84bc02000002c7749a9d0e4a76060b9d27aa16629f019aa20f14930422403c432c05db6812401d55208dc8808, 0x316808cfa602240f0568791ec680968ea0109de42a864c7300040000043931c00d54e55f1d818a7d49a9d53b10cb452001d33d118b9d27aa16600cac05da0f807803541511b6bcea34808c5a600f23d8f6d24a46189b5857, 0x1e5ce9f019006a82a236d6098e00687679c0203ed1b4b4068c5a020f20200001810cb017680fa4d4e8010e4a765ce93d50b314f80c803540c103b3ce4a1511b6da0aa29200e8235258e006e3b1d67b5c59fb384648c9d1a, 0x6e8049308f6bc4564f837000159569eda234486a23626a7cc631713de2fa0908f00084cfc83700015956bb0a10f05613246661d4160000acab40c53e6085cc010e419e0dc05000a4d4e8010e4a7749c0c550b30219602ed, 0x92e7954152445e81d25c6e48b27cf220d8e067c0005655ad788aa373672acf1a0f8e03ac0005655a060078021c98e00698b4eed791b9b31566804780005815956d26a740087253ba4e062a859810cb017680fa88db4b9a48, 0xa7c0655205610cb017680fa88db447d1d0ea8a07599f3672593027e4b749268a364a21f25288f0000b02b2ad33e982e92e497ad0f2eb6c4a28da5287c33e0000c00f00439293d50b30219602edb4149a9d53b2e69200e823, 0x29744a88b4a97d9753f5b2a282480002ca4d4e8010e4a76060b9d27aa16629f019548219602ed01f511b6da04900741183711e2786b092a3a3ac3a99f92c9fa9222f40e92e3708f0000b29353a0043929d8182e749ea8598, 0x782b08f4b435c83ac0002ca4d4e8010e4a76060b9d27aa16629f01954815956886580bb407d446da9200e82311e249af11546e6ce55c9f3c683d00a298e023c000923da278490000acab487153a312693f13613c0002b2ad, 0xacab4e2a974f6b90f2a603940001600201a3931c0eb30349a9d53ba4e062a859810cb017680fa88db4fb0c60acab4b9a4833f44a88b4a97d9753f5210eb32d28c949407905596c7ee714001ed13c67c0005655ad7a851b3, 0x6095454936b0aea919c00a05823c759ca366521301120782b44fa7e4b72f94ba7b4ee7b4874c0a48d645c8d20ca4ddc905700084c5c8b900193145d1a5082e64d4c0a2a96d30a634b893e6b50d91ea04e84dd172000160eb, 0x33544432c05daa4b1d9ed2a6438cfcc04fc4993da77a48795301120782b44fb591723483293772423c0000254e1140405655a52c0c086a4d4e87253b2e749ea8598a7c06401aa0580bb41f63b5a29000e99e01b11b1c157, 0x2794828fa970ae0002b80254e1140405655b49a9d0e4a7749c0c550b30219602ed01e5ce9f019006a82a236d0583ac47950a241d494b6c366794e2bb8006000160eb0acab4012a708a0629f304a4d4e87253b2e749ea8598, 0x2c423c0005646cab4888fca4948d33e5d42227a4d1150ae0002b2ad25833e444e04a29f52c4fa9f05383a85721c6d69051f044020000080acab40192c19f222702514fa9627d4f829c1d42b90e36b4828f8220060002b2ad, 0x3259189fd1b29eec04f64b172000038e813c0029353a0043929dd27031542cc08654e11401ae101eda051b6d6e6b0176973a7c064a585655a0201608f1d6318a8512a221d46a1ff6944a5b61e53f0ee20985797c59d3f4f9, 0x7a5303c10394293b92900023c5c87d0314f98200254e1143b250a4d4e87253ba4f542cc086006b8407b68146db5b9a401a488c9a1d22a348e921792220028951152e1f4a781a4cc3480008f004a9c22818a7cc10048f5, 0x2f33f26fa58215248200b90008152826d4d37c94dcb72e098c56cdc0c592cbc8000fb7486d967000061200021c84d0e91562ac0029353a0043929d8182e749ea824838403ecc086580bb6d01fb03a08dc59f147c86635950, 0x6084485c88f0ec940da95025a71a758ea000060432c05da23c07d26a740087253b54e11401ae1a7cc103b3ce4a149ea85986d028db6b73b405cd2401d0462e43e9111d47b5c59fb38548e92193a344a4a81692ace6426167, 0x5daf3968a4003a678b9819aa38ec0930907d68011a922240f05689fa343a8691344a6748ab1512d348e9223e43260c31061a2120de002d05a0000c086580bb4012a708a2b71dd26a743929d973a4f542cc53e0335441e292, 0x5240b4b82501721894d91bc761205a8c5a346cd200d205e4d1299d22ac994009512d32cf0c02d0017c85c26d14018800526a740087253ba4e062a859810ca9c228035c203db40a36db4f98208f0ecdcd02a50172620732c0, 0x4a04f89f00001cde09f00001c5902f0002e40c53e6080095384511e1d92801d480390169b52a0088b492a38e480df43005a00047d26a740087253b0305ce93d50b314f80cd51608219602ed01ea9c228035c21d9e7192, 0x5a2a4807e3801b8ed822a707c11401b736d0b8451b6d11e9403b3ce1726201687da360bc3c14f4b40240d2243164481e09e16f918ba1ee75a6c44fbfba25443281344a62824cc3401c575498030004a0500a000001cf40a0, 0x24c11400526a740087253ba4e062a859810cb017680f2e74f80c80dc7000c77a90a88db54902d0fb46de725a03462d0107907c001b9b6820228db682d00149a9d0021c94ec0c173a4f542cc53e033544432c05da9200eaa9, 0xea03e9353a0043929dd27aa16629f01901b8e0018ef520318228370acab4432c05da07411aa986e222a2330134a49b69014907b517a0726a5c6895118f04953a0be270351a53f39a24bd289e594a1f01b8000101591b09b, 0x2e74f80c80dc703bd4802d2960b02b9c51d66cca407c4fd2602280006e0f80404506e0001b82c1d6248228000f053cd789e07c0001f05655a020160eb4ef4743a83724d48e9210ecba0dc0003e0305cc0402c1d69de8ea28, 0x4f21d83e2234a655a9186e2a0458624df9d8c8d3d273a3223c3700000e5fc4780006e981d825ba149e4a48b04a01b41526a5845426c9c64b93ac3e000a4948911cba5033803b000030a4807803a4d4e8010e4a7749ea8598, 0x4bf218aa2879bb44135a6c2a13f43700008a020d9a4c7a8940c451c27e3f01b8182e66ba861fe15494cab2889ba9ae03cfdc301b80003708b470371e52149e6850450001168e24a35e9401b8182e69804f24e160ec12dd0a]
private def c_0_4 : List Nat := [0x6e27858524a46060b9a400043908b65d1884d1299d22ac1f10e92a38f07c47800a173b12d87c00011404250311471251af06e4fc7e06e4f29ea4350d2a8a1cdad100dc00022808366930f4a503114709f8fc4946bc1b86e, 0x43c8fcfaa504a6558b49f147c8663506e0000dc228e6010940d7a4aa386203726013c93858523a4823d3ca824486b87e65d51140531485b721140006e08a0212803711e6d4a84eb38c23c00045010940c406e4946bd3024e, 0xa4d4e8010e4a7749ea85982e74f80c80dc7000c77a90a88db54902d44694cab28a2d348e921501be45882a579ba280000f544823c0004506e060078021c949ea859810cb0176da0a4d4ea9d97349007411d0a35d43004297, 0x2e74f80c80dc703bd4802d0dc23ca585655a020161ca290a5d2da774fc7b6924d20ead664f2893a041a718750001141b86e4f69812808fba42814b95038d2de75a5c36b4244780011e940228370dc9ec0c00f10cb01768da, 0x7dc23c000754c01141b81852403c01d26a740087253ba4f542cc173a7c06406e381dea401694b0acab40402c394522e9297584d792da7e3db36668d224b8a041102c00098022837030a4807803a4d4e8010e4a7749ea8598, 0xa12874951c783e1f00002c4a01d53003703003c432c05da1146d0035244f54b9ed2a01d8b49c697432e91dd228437e5ba636b2a2447c92362743235d414121eeb0e64f739edc8a00008dd3dceba129705000052403c8a0af, 0x2aca283b52328437c4787c90e8dcbe3ad4c439b235b90136ec82dbdb7c0b00001810cb017680306ea482293d01e368162500ea5cc502532aca283b223a465086f88f1765a4a82403a4008721344c09ec8b26dc0e5f9c507c, 0xb0d9837030a4807803a4d4e8010e4a7749ea85982e74f80c80dc703bd4802d0107280400006e06007886580bb4228da006a489ed26a740087253ba4f542cc173a7c06406e381dea42a236d05a9803a82c4a028111a53, 0x38f074018000585c01b8450dc1d54d9b303003c432c05da36a9353a0043929dd27aa1660b9d3e0320371c0031dea42a236d5240b52806246e79455a79a3462d011a0006000d9e46012976432894c921e6fdbe4da955ee875, 0x144c5d7381900000b1d8182e600e208e4a4f542cc53e03aaa44300fa4d4ea9daeb5c2a82d0011144b9c040000305cd200021c80dc2282c2e06cf230090109400190a4f618a4329b5129928815036a5a41112037c8610e92a, 0x8a001268c108a0000c2400043909a1d285a0dc004dd9e36f93d26d7bb4693482d0007b5281881cd23685a51b729de69bd44c60b000002c76060b980388351472527aa16629f01d55208c4300fa4d4ea9d825708099515a0, 0xa207b6918fcc765cc01c41a8b4f80eaa9a4d4ea9d8865a208c07e3801a4a8e382d4d89605fd1a83a62d3ba212bf3fd435154e539f0c43003ceec1c04f06f248b629308a12c55aa003c0000163b0305cc01c4110ceadcd845, 0x536a25325103db48e9202c05a078b4838c30959ea51a9577513d251baf34eeca639fe078002130700e0004fb0709d28e4f14d60e0004fb4e93c535d1a7c00e000018480940df0021c8480c427b90ca243117053791804a64, 0xbb01152f2c2a16996dcddabb80b0004e6bb211400007c200e000128c1a0b400646012982ea5d24a27425b5d64db2e1c54dc058988160009e33d7235c7ba49966ccd70192e1272639260b0002500c49ef230093103f0b8486, 0xa164a8e383752e7b427a6c4ae7428d4de9ce9a544e189241000f000bad39a6e25e4c7364278004f6942dca77b7546ade658bad76022a7ab7ca2143d03096003230094c17513da50310399456112d20b016ca707095a7da57, 0x8b769ca2879dd770160004a1918049881f8079261af495470f4a607a897e431544c9440f6d23a480b278cdd4e8956df3dd03c001364074d78627e82c00191804a503103f0730184800087227b03c982e95d4058480df04b, 0x75155200dc70e10b2d27aa16600400f85e28976d4466111997833612049b9b6d30e340fe3fd06e003230090fa0780f000c8c0252801e2ce428f4dd44989ee84a77715468166584ae6ea754fb4bd75eec81e00146aeb5d8, 0xc8c02556cf009615c0001903015c794f809612c002ada23448a5a580b72224a4f92584d92ba5b0812f8dca7e5d812c005ecc1b2a70700c4cd369278e79393114484000149a9d0021c94ec0cd51c760629f0865a29000e99e, 0x4b12224a12c26cdc2ec81c00191804aada23448a5ce09ee4b12b4943a076d1b1354e29aed9162a274853906e000ab4a59e94c039c61a589c04b05e81c97c9f80e000c8c02556a973da4397249a1ce9592c1690b60000f19f, 0x1031a9353aa7749ea859810d4f968a4003a67b1d819aa30bc512eda88db401d45548e10b2b3088ccbc19b09024dccfb037c8c0240f2ada1ed2adc8e6296a265f27e1877502b81cbac15c00646012ab42d81cba8b92eb86e, 0x92e99c910f29f33e12e2729a4bb13f84b0002493bd1dc8c0242da7e0dc7a53026478325c2a05b00191804aadba8b92eb5d7bb2b09e0b430dc000a58092a630d76514ba975aeba72bb24594005b000008068e4c706040c00f, 0x612049b99f618c6072300903cab4abaa51dec1149037b7239a87b4a1a815c49277a3a16e782674d03ca7ccf85c848c290be4b012e4a370a044dc32b9806e001280f29f33e12da5709612c002ad2976e4731e59e012d3dbb8, 0x144bb6a23302aea947781e01591804aad06f448f695321c67d7227e4c1490f2939280ee01b800a4d4e8010e4a7749c0c550b3002007886a7cb452001d33d8ec0cd5185e28976d446da00ea2aa401b8e1c216566111997833, 0x6043526a740087253ba4f5429f2d1480074cf63b033546178a25ce00ea2aa470808f2ea805d948925a3040f1a4258000040347263803200c0c545548e10b2d27aa16600400f10d4fa9353aa76b452001d33d8eea8c2f, 0x1b8e1c2165a4f542cc00801f0bc512eda88cc22332f066c24093732aea9477b045ce08f2300903c52d5680a06f42684136584f05999e99b2c904a9d75c8d650a9eb27c4e689494227094d634247212e5ea896dd291a081e, 0x14522e93b04fc96e5f27706e7b487522a493491893e272501aca158732782611c41f0d425b77096000039180960002b2ad6d88d89aa7f4af3867c27106e0029353a0043929d819aa38ec0c53e10cb452001d33c00ea2aa4, 0x1dec10890232ccb545683ea384ec4e07c00096d3ba4a0ae0000c292a7c008068e4c7006401d45548e10b2d27aa16600400f10d49a9d53b5a29000e99ec77546178a25db5119815754a3bd8201e366449300232e652c2b2ad, 0x1dec10890232ccb5456973138fb8729331f4a1a060d5a25440caa0f3a489e0b88f00012c0163b0335440f1b30780614953e01a3931c003a8aa91c2165a4f542cc00801e21a9353aa76b452001d33d0bc512eda88cc0abaa5, 0x366980a4857760620010e4c700340c00fa4d4ea9d819aa38ee9f0865a29000e99e007515523842cb49ea85980110bc512eda88cc22332f066c24093736da1f0c5bce4041e40d07dba42c2925231be3da42a85078a48abaa5, 0x3c6cc3e04b2920087263801a06007d26a754ec0cd51c774f8432d1480074cf003a8aa91c2165a4f542cc00885e28976d4466111997833612049b9b6d316981e72020f20683e8f60465996a8ad32a515fc89200012d2801e, 0xaa16600400f85e28976d4466111997833612049b995754a3bd8236d524078d9a602240f025a5029215dd84853101f1e718b4041e40d5d20fa2c13dd23a164a8e388f2764c4494213a42806943850d4540f00042674450000, 0x40347263803200c0c545548e10b2d27aa16600400f10d4fa9353aa76b452001d33d8eea8c2f144bb6a23302aea947780a21c4564d04b00149a9d0021c94ec0cd51c760629f0865a29000e99e0075155200dc70e10b2d27, 0xaa30bc512eda88cc0abaa51de0282587ca14455e0d12a22d04ed88f0000780100d1c98e00c803031515523842cb49ea859801003c4353ea4d4ea9dad1480074cf63baa30bc512eda88cc0abaa51de1580535e0f8000f681e, 0x1b8e1c2165a4f542cc00801f0bc512eda88cc22332f066c24093736da1f68d83e4b4069e718b4041e4590000acab4478920000780100d1c98e00c803031515523842cb49ea859801003c4353ea4d4ea9dad1480074cf63b, 0xc76066a883c03021a93d50a7c3929353aa76b452001d33d0bc512ed0478e001d45548e10b32d515a034b2d9801003ea23302aea9477b045244ec4e0b700024a9353a0043929d819aa38ec0c53e10cb452001d33c00ea2aa4, 0x3a67b1d819aa30bc512ed01003c5c87c07cf385c80003c008068e4c7006401818a8aa91c2165a4f542cc00801e21a9f526a754ed68a4003a67b1dd5185e28976d4466055d528ef0465996a8da1b14707a80a6bc2e400002, 0x629f0021c949a9d53b10cb452001d33c066a8e3b0075155200dc70e10b2d27aa16600400f85e28976d446611199783361255d528ef60808cb32d55243d49f8f90163b05f80003021a93d50a7c00872526a754ed68a40, 0x5db5119844665e0cd848126e6db4d00ab1880000f526a740087253b0335471d818a7c21968a4003a67801d455480371c3842cb49ea859801003e178a25db5119844665e0cd848126e655d528ef6da9803c81a0fa029af0c1, 0x548e10b2d27aa16600400f10d4fa9353aa76b452001d33d8eea8c2f144bb6a23302aea94778c13661e06200a46e30400526a740087253b0335471d818a7c21968a4003a67801d455480371c3842cb49ea859801003e178a2, 0x548e10b2d27aa16600400f10d49a9d53b5a29000e99ec77546178a25db5119815754a3bd820232ccb554911b0902d5ca8d00000087263801a0242b0f5c8c4fca48b71720f85f98b18232c0001e0040347263803200c0c545, 0xfa9400c53e0040347263803200ea2aa470859693d50b3002007886a4d4ea9dad1480074cf63baa30bc512eda88cc0abaa51dec10119665aaa486c06a2762dc681703667a54da4c0c436800018a7c008068e4c7006401d45, 0x1b4728d18b1f40029353a0043929d819aa38ec0c53e10cb452001d33c00ea2aa401b8e1c2165a4f542cc00801f0bc512eda88cc22332f066c24093736db4728d2021f20006588f0fa368750eb00007a8527916e79475000, 0x20933c6f88f00007a9353a0043929d819aa38ec0c53e10cb452001d33c00ea2aa401b8e1c2165a4f542cc00801f0bc512eda88cc22332f066c24093732aea9477b6d90e8dc0525035e5f144879a1ef514290500000872638, 0x1c98e00c803a8aa91c2165a4f542cc00801e21a9353aa76b452001d33d8eea8c2f144bb6a23302aea9477b040465996aa922664d06588f4a01f475d1ca343e47d3ce1a4414f68c436698056dd27324c9449377dd40561076, 0x5db5119815754a3bc5c9b3c8c0246580a0968dc8a8ab7da2e400018a7c00872526a754ec432d1480074cf527aa18ec0cd5185e28811e38007515523842ccb557680801e1e1e70d8a3832c002130fe1fc0001e0314f80100d, 0xa7d49a9d53b5a29000e99ec77546178a25db5119815754a3bd73856014419008f722b0987b800426734830000301fd201d203c008068e4c7006401d45548e10b2d27aa16600400f10d4fa9353aa76b440e99ec77546178a2, 0x43929d819aa38ec0c53e10cb452001d33c00ea2aa401b8e1c2165a4f542cc00801f0bc512eda88cc22332f066c24093732aea9477b045244ec7c51a1f00000f00201a3931c019006062a2aa470859693d50b3002007886, 0xaa16600400f85e28976d4466111997833612049b995754a3bd820232ccb5573aa95242bd0180ea343b13c9e515e0000c086a4f5429f0021c949a9d53b5a29000e99ec76066a8c2f144bb407c9a7de7b4579fe15e0029353a, 0xa4d4ea9dad103a67b1dd5185e28976d4466055d528ef60808cb32d55241f4b3ac23d3365ac8f815edc0d98ad0783b1c906015e0000f237a1549a9d0021c94ec0cd51c760629f0865a29000e99e0075155200dc70e10b2d27, 0x70859693d50b3002007886a4d4ea9dad103a67b1dd5185e28976d4466055d528ef60808cb32d55249805683c1d8e484e060a34e648300003d4285c8180fe900e953e0040347263803200ea2aa470859693d50b3002007886, 0x1a07a54da4c0c403800018a7c008068e4c7006401d45548e10b2d27aa16600400f10d49a9d53b5a29000e99ec77546178a25db5119815754a3bd822e75521a8070e501c0005c8180fe900e953e0040347263803200ea2aa4, 0x5480371c3842cb49ea859801003e178a25db5119844665e0cd848126e655d528ef6db47005095a142be65ac217a0000c00f0043931c00d0f27a5e08bda142bc000b9030900e90f74a02fc3e8af1f0620831703667f8f680e, 0x5db5119815754a3bd822922763d4501d203d118119731f948c4ac384a14728aa86a1ec8f2b4dfa0b3c26e26d2406f93c50c8450c02e2218b9059058bf0003d40f526a740087253b0335471d818a7c21968a4003a67801d45, 0x1dec114913b1407480f1733da2fc9f3b71cb45518858833429078cc9101600010e50c9428e50f97595a780e50007b5da018a7c008068e4c7006401d45548e10b2d27aa16600400f10d49a9d53b5a29000e99ec77546178a2, 0x33d8eea8c2f144bb6a23302aea9477b045244ec7a8bd52e12e8d0580786cc6248750aa2687858000ed00c53e0040347263803200ea2aa470859693d50b3002007886a4d4ea9dad1480074cf63baa30bc512eda88cc0abaa5, 0x144bb6a233088ccbc19b09024dccabaa51dec11b68232ccb554905820a310d9a6015a0f0760797242700d060a22e6425d1a0b00000c2403a407a9f00201a3931c019007515523842cb49ea859801003c43526a754ed6881d, 0x182414621b34c01e40d03c0fe08cb32d515ae480f15754a3bd548587d61ee8535e1209286914903ee661ea890b00000c07f48074a9353a0043929d819aa38ee9f0865a2074cf003a8aa9006e3870859693d50b3002007c2f, 0x480074cf63baa30bc512eda88cc0abaa51dec1125149732a2432d05a024b8300000043931c00d03003e9353aa76066a8e3ba7c21968a4003a67801d45548e10b2d27aa16600442f144bb6a233088ccbc19b09024dcdb69d2, 0xa4f542cc00801f0bc512eda88cc22332f066c24093732aea9477b6d0465996a8c120a310d9a6015a0f03cb920341603000a6bc160001b34c00780c53e0040347263803200ea2aa470859693d50b3002007886a4d4ea9dad1, 0x144bb6a23302aea9477b040465996aa920fa1a89d8ec1a0180300003665c12801e0043931c00d3d2a6d2618b0c546a851e54f2180000180fe900e901ea4d4e8010e4a76066a8e3ba7c2196881d33c00ea2aa401b8e1c2165, 0xa4f542cc00801e21a9f526a754ed68a4003a67b1dd5185e28976d4466055d528fa0c04fc04e4629262c7483e20c1ec000fa0314f80100d1c98e00c803a8aa91c2165a4f542cc00801e21a9353aa76b452001d33d8eea8c2f, 0x40347263803200c0c545548e10b2d27aa16600400f10d4fa9353aa76b452001d33d8eea8c2f144bb6a23302aea94779d20fe2e4070580f61580504b0f88dc8a9b3156fb407000172064010e4c7003401818a8aa91c2165, 0xc02bc6224a292ec09384b5063202e3910960013c25c98012c0000e03c008068e4c7006401818a8aa91c2165a4f542cc00801e21a9f526a754ed68a4003a67b1dd5185e28976d4466055d528ef0ac028259158480280001e, 0x9612c0007d4d49400f50a0ec88e9197a16e00b1d819aa20f00c086a4f5429f0e4a4d4ea9dad1480074cf42f144bb411e38007515523842ccb54569673d28dc06965b3002007d4466111997833612049b995754a3bd8236d, 0x65e0cd848126e6db4119665aaaa4b9d1c1f23e9e70c43662b41e3b503f05d07ca21aa8200f80003d4283ea5003021a93d50a7c00872526a754ed68a4003a67b1d819aa30bc512ed01003ca8a6a0ec88e9197a16f471e70f9, 0x66c24093736db4291b9670967b43b0eaa383e47d01f79c2bd11cba088b0a5b26d0880000c086a4f5429f0021c949a9d53b5a29000e99ec76066a8c2f144bb4079eda4637c0500e0075155200dc70e10b2d9801151198446, 0x3ef3a439052f8a143cdb93507a5304dc0ea9a70c4ff9d05a513a1b2486fa0f01f0000283ea5001c07a9353a0043929d819aa38ec0c53e10cb452001d33c00ea2aa401b8e1c2165a4f542cc00801f0bc512eda88cc22332f, 0xb0002dcc8509600005250088620f6d241cc1f40701ea4d4e8010e4a76066a8e3b0314f8432d1480074cf003a8aa9006e3870859693d50b3002007c2f144bb6a233088ccbc19b09024dccabaa51dec11b6973a394687c8fa, 0x66c24093736da5ccf4a9b0f25c0be03c188ed425a859bf4413686144e6fa0b8580ca16000002c763900c53ea4d4ea9d8865a29000e99e01b8e001d45032a91c2165a4f542cc00801f546178a25db511984460473d105c5e, 0x41b21e0ba8544f6e67f80e000029280443100386d01f2a348e9201803b4fa1207da381894b886a4f540010e4a4d4ea9dad148067b1d819aa30bc512ed01e021e70fa1f34687301e0075155200dc70e10b2d98a88cc22332f, 0x3c0280725a0120687ae4627e2dca789e90eeb4050000140380f01810d49ea853e0043929353aa76b452001d33d8ec0cd5185e28976803a8aa91c20080465cc0787d0883986d51ca343e47d01f79ca5e12058ba41d4d98c4, 0x480074cf63baa30bc512eda88cc1b687432a515fc81f00023c050021c98e0068030315140caa470859693d50b3002007886a7d49a9d53b5a29000e99ec77546178a25db5119836d1d74707c8fa79c4143a19528afe407000, 0x85e28976d4466111997833612049b9b6d1eb4728d0f91f4f380fc8746e5f1428e60f36e4f4a600eb4327f8aa4cb49291ccd1be641043fe03e000010e4c7003401818a8a065523842cb49ea859801003c4353ea4d4ea9dad1, 0x3a41e64329b7a89742428518b6e40fcff8aa89c0f0009503d02200095043c0700011e0280701f16e3ab240da01400111a5003d49a9d0021c94ec0cd51c760629f0865a29000e99e0075155200dc70e10b2d27aa16600400f, 0x70859693d50b3002007886a4d4ea9dad1480074cf63baa30bc512eda88cc0abaa51dec11491123679180480e196180119139568347017088ccbc19b090889400f0126e6db4b32d52e6fe4620a990e8dc8297c35ea2473062, 0x751404019aa2a9217b8414459576d446dacc0abc4654acbc77833608c24490b2014448899b31972af230e00121800701e1f23e005a931a00d8f480c674930a399c772008000921640280c53e0040347263803200ea2aa4, 0x6b606574898114cd40e800006009ad80b0314e40c800a5a6240c000a5b5e407800a5b5cc06800a5a47c0580000759005000a5a41c0400000490801800a4d49e9d002c760347253bc700629f00f5249004301daa0b44cf598, 0x66acb2b900d09d5e007d946a4ba805844328228b93615c6dcc1388b344d6c2e06000000c015911f7545a88580b8002969170b00000102355022c22000a5b12811800050099c281f000e0dc202603c000010036a4bab1e63a, 0x61d43cd3b0f6c30458a667e1f00052da6c1ec0052da621e40052dc861d4000026a402009074626712cd2d00e80000100360ac1b143525d465009b3455e0984cb8460459812ab40e8000098276c21840000a00400c0901f, 0x904021b52f412e172c8e3c1114e17507c60cc143f82310ce0c47b865fa0a159813388b943f800a5b60047800c78a9013b8610c00001482010da97a0970b822c3fb2e132a91c307f00000a4163c06629a9a38d1481fc00002, 0x6009a68210f608c4e0867062180052d124270003512aa3f99eb0560cbd0b25806a78a0e0329aa38f2ad59a124049673091160cf12acb642e3452092000c281a83366024014361124003219635e76b1849a412000001802, 0x5d4d4aaa8920f21fc0002169b656b23511254ad9ee32a5562a9652ea5e2729fb785a45cb16aa11e02517c89200024a95b5160ac19659961288e2afc4c64c270b32fd70d66c1432766056b173196402844e0006a6b544e000, 0x6aed8480b63a4a09312abe118af59790214e29c0000260ac1b1409c5e628165ad51162840052db582800052d2c627000002006d340435266cba81438466a0904507f624218000030040224136a5e81704b87f042d344308b, 0x112d2574ae814e09012890660ad452e25062e3448000a5a24048000a52a587f30560c29d4f8246c604080b7314e00294b5752c3f982b06060ba174af314f55857ac614e00294b5752c0c1742e9aac26970b631fa2bc00529, 0x6a4ba813099708d55810142ccb419459a1640000100310c56179b4d5d41100430560cca04859acc2b41a401421ad54578002e4c40d10900000080430560d8a04309c120c08430000060080430560d8a1a689c1242805087f, 0x27a1b1df0c4000028010036a4baa558ae17a1e0d9b2cae40342757801f650ff491ca23668e51a5122fe498c10004a14c8bf0004a1d40bd000290192950640025415c172000010030162c9aab850502dc00002010c1583628, 0x11a92d1844f11a000d9e460121e128223310dc28510a18a000050020061e0d9b2cae40342757801f650058089560f4609ed949268629a9190669ea1dc49830400128ac232000002010c15831af94c1c4a11e1188314001dc, 0x60c931251e923a128dc0db31149291871284785dd0cb0006cf230091f81e0b82503db255451fe9c25e05551ca3459c948c85377c8550004da940f6c9552e71a7b0014defd46400001400801b2cae40342757801f65291d21, 0xaf003eca352b34b40d0b06c50bab1703371cd51b30261322e5c2335604564b32f659a0c95a30d1828ccd50c511a2a8658cc18830400002010c1583071284784620c40001e1285240ec6228510a1980000107836694004305, 0x132bcd8108b2ccd35940b716e0000500200607d9657201a13abc00fb28d497500b6b6cd1aa08b14c0cc2e32015e2dc6080000400c05b520116696801416e0cc60b0916e000050020065b83c1b301002d828f16595c80684e, 0x1963306208d000040d13741a00000130560cc080c2bc5d20904c0c1182001c0b7f21a3040000a0060099657201a13abc00fb2802005b0560cd4b140b7046bb83f8166b6700138b700000801808016c158362803cd49750c1, 0x6b27b5314d3924944700001b437c70000b736eade5be9bb76603dd71be0006d2794f542c6d0009ff376ee407baf76c6d00046e9edc55091aa0000500200607d9a81e6595c80684eaf003eca00b3661e255943466314468aa, 0x4a03f06d0df1cc0b2554073cb93eeba7abb20b000149c8c025305d4a3546d282233112e8694e009e9acdd4fb58575e845d91c8000b38e0293919ea5d405813c27800293919ea5d4a34941270d51cc6207e0e0510a1c6950f, 0x1be6d06f80000e15b23e46bbf2a47449d9373582506820637c002604a146e8d149c8c026ea0e01c83f016287510d64694da3da945614a71b5962eb045bb036800646012982ea1699e69592b845bb036800149c8cf52ea51a, 0x252e6544cf54d29b67d8eb00000c360e51b4356528e918948c750004a07b64a8e838c3a4000076283a0000f61aa354001281ca394001ad3b8f84728000041a86c0bd1c80001f0df1be001300da1be7606f8000061f4a781a, 0x1ca7706d0d5334620a30ea1d4000050020062dc0fb3503c9419657201a13abc00fb28d497500b01008d770270fe421810c138009174e2566cc24b78b91a0d996683171c2345683c1be3907ad1ca343a87588d00088cc44ba, 0x35a2c0cd0f015c3905eae91023a8001494c0940780f44466213748f0daec07ba6205496d615011e000003e151ee00005002006cb2b900d09d5e007d9401002d82b06a4948e511de0e2509db8f40004a3098f000000d2806c, 0x7c1f4a7d1b05e0240d22413c128ec6463686c5d689f24234a88487ca017c2aa231a6e2a4cd0b15c325d18ea00002801802078981a92ea116d340fb356595c80684eaf003eca008016c15830ea499470d7a4a2921a84f114, 0xa380f87c0f90004a2030f8000008018b703ecd5a92ea0162344caf3116d34750f46125be558f718a32c5508d0001e2558c515528c660c41ee000530336fe3d00000a00400da92ea116d359657201a13abc00fb289801e0ea, 0x20ac1982892a4948c9e8892841c565bc32246597988f294418000da4c07b4640b01d04146a905000009f390320a00094119206000038fd1fa00294baf1fa0013007d29e0bc0481a44827b231b113e34b282239323e800003, 0x32d29e510d749f30039800a5a5908880000400ea88fb010bc57f90f00000c015511f602182b06b22d34490895966597988f29441c000030049406d0d53103d87dd510d98f01e260011645a95581ac2cc440fd04355425079, 0x1b4982c89d8334ef8ef1e10e6cd59a0260e600001802aa23ec0430560cba86d63c078982c8d24a4650838bc322441cec19a77c778f090f22223d798735ecbc044aa4994b656932fb3468b1703361e408838000041cc5e9ac, 0x90eeb48b8000066ac1e19a22a0029691322600165312c5058d9a33511444c000020075447d80860b491835232858f01e07178644887af30e6d359b19605025dc307300000801d511f602182d2460d48ca163c0781c5e1912, 0x4f6104e70cd0718440d9b103600001802a16bab1e5510783ed4bd10086a35ef504298f4c712cf650050091185cce84cc0c912206c8b01b000009281c64ae465ed9f10371d80d800a5a5ec8c800a5a84cc2918000369300f6, 0x4a03686a9881d34929187120cba87b06cc780f130008b22c198293d20e5096db2c78644887873a72e15c1b340504219a913596658d58f822a228b32a85f63d4409d917ae6a4d4c0a2a2a45724f1fa0b48b94d75b28824a77, 0x3340e09081736c1754d86202e000944570700000500300402da92ea0892080fb354a0cb2b900d09d5e007d94010c15832600783e46d0fa1f0c340d8f522a278758812bc2a47e84999ebca924d1160938168000060087dd51, 0xe3264d9e460121e1868825a1895bfc8270a4f40ba4f3d2f50241b67904848e9da1027646739aa2a38c42c2702e000050020062a8d9e460121e0b800b6a4ba8222506595c80684eaf003eca4d39802d8248fd1263668d1d9, 0x2b06898716f05a6cc3c64661a0240ba4ca387a4ed04836c4840b800014008018b76595c80684eaf003eca00811ad6c3fb525d407d9ab34114c4805acb116170ac354066d540a374344c38b782d95631651b0560c2a866142, 0x947294620730012ac7b8c51962a8218000066cf230090f09412651c3d21a86d8483102a865b4d3b46d8908410000280100303ecd59657201a13abc00fb28d497500b0102dc46b5b668d503f88a066b2d893551160502e374, 0xaf003eca30560cd49750990e8bcd813612de1cc09b1e334abecd08202a0d812acf3420e090c826ac8aa8d3d41b01dc7e8380012a00a8150003ccabb0f104000050020061e0d9a506595c80684eaf003eca00b3525182e988, 0x904c340d8e50860028e03e1c80e00000a0060080fb2cae40342757801f65005817024181a6b340c208d540740703a80b80001400c0100b03ecd42087802e181a69dc0861b0d9e46012cd0093550660231701e6595c80684e, 0x6681840f0086a4ba84cb0255e0955532cae40342757801f651a68746ab8b80bb3560ac18568380861cc3e94f6ac0240d09e343918411b175a34a881181a7004398004c0369151d827410c3e81a5ee850da41b0e600001003, 0x60c9801e07359f6698f077499470d7a4a07c5243518d13c450d688d1603c0408ae73a18400128ac423400003004981a92ea01610c3e94f1f40240d09e15d918d8bad1a54408c0d38021dc0000a0060081e26001607c09060, 0x400c0fb354a002c3034d0c26cc3c041c8c024399881d67948551a4f3428300000f02aa925231881cc0000a00400c0f008016d49750606682658101f02418557825904cb2b900d09d5e007d9469a1d1aa833c5c05d9ab05, 0xa2b26a330a910a014468050004a04688d000f91d408111a0000106115548e921b3c8c0243c1704a059cf285d2147a54da32a157c93ca6da3537d91b992305ea239fb0ee000d9e460121e1281881d67948551a4f342830800, 0x16c15833525d45c0d98780839189e86c01218455524a461cc3894269acd82208a1160917485c5e61fc5782752ad5312833a68e35a4355028b41ba59a0ee1894d84836cf209091d3b466e8d24619c8a8409d94188c87eb9a, 0x3563e4122e90b80b4578ae0c01f4a780903427b231b175a34a881181a6199ce017000028010031b4cb2b900d09d5e007d9401002d82b060361b0af19a1021800000a0060083001703ecd40f2506595c80684eaf003eca008, 0xaf003eca01700a368ec03c4c0d497507d29e0bc7d0090348904f04a15d918da1b175a27c908d2a2121c2a8d30bee29d1d0b1920b40000a0060080283c4c005c0fb3503ccb2b900d09d5e007d946a4ba805b4d66c1104508b, 0x60cd49750054c00f00b82d499470d7a4a07c5243509e2286b45819a1e02b81c0bd5d2204028000140080181700a0f13001f66acb2b900d09d5e007d94016368ec02d0d810c728f63681189082d000028010036595c80684e, 0x400c0f35200abb83f82466ccb2b900d09d5e007d94210ba40fb354a0ba805a6007837ce78381c8368360f51cb748758d502f48e920c405a001281883da320740170000280180203ecd59657201a13abc00fb2802005b05]
private def c_0_5 : List Nat := [0x290ab4f690e980d6531c8f90a12ce82514b8399af19f4b69fa68d2205aa0411060992088000222574365ece3500180004e39bb2e946cb69712f53682d0000080180b6a40780fb3500abb83f82466c0b4208610e60140000a, 0x7120b40005655a52cd99480440b467bb006e0880005655a08a88d123677493014b2900b5b63239803989618809741e704886025a14625c4b09a25f522a169b65ee5a501374168000acab48713c6d80b4000563677493014b, 0xc54d329b8fbc76d483a879a766dc2284b67cc329fb2a06428c88b8e066431c02ff04c1140034caa856c25800a5ac58228000441595682d4aeb0a7183700015ae926055b91972324018cceea4943a0f5eeb4f808a8d84d92b, 0x5d2b203f877102d317c08910a000eb1cc386fa04080000600810d5c0f21dc00002010159568cf044c1982b1a0cc000018025d39931dd49c5411432852ab0d3025b0660a750e093824aef030000a5a3f82580000600acaaba, 0xa145c67193506e79515d12045990300080ce1782986610ac6982137122205a69d4382ef09186000000c01664010ba5a608d0feb2844021aaa1e44880000400da62e9cc81dc445836061e71088d00000801e640a617833808, 0x3ca8ae88d1201019c2f0530cc311be0755d4b285b87f5bd8880806600000c0105655a33d1b17126a0dcf2a2ba23448110670bc14d8d37c60aba83aa9816e0869c2dec4404062000a5a3b45b80000400c2b2ada2299067a36, 0x55b445320cf46d428b8d0826a0dcf2d120cd9886204b60cc149c12f24a32ecf34d696720eb1c385a19800002096c158312525e4e06a0be194fcc6580000600b315510ea1dda308c16eba862000004159568cf46c5c49a837, 0x1ceab467a36a145c671d0826a0dcf2d11a241803363ba92aeaca8fb0ca149a90be19a32dbe2e82c01d41f8d41b22d83000000e3646c800a52eb06c800a5a3506a000abcb506a00000400ecae2a118d306680000400c30056, 0x41783380860cc149c12f424148000020078eea4abab2a1481f84b60cc146593825e49574e2aab0d30e09d63990b41f80000600aa4b521f76543a8455d2ba0b00be194350328b607e3641f800a52ecc328000060082b251, 0xb3c4e097b4d0ca180001d6398ef4328000ce1782906510a1989c12f42414800002006194290530bc19c04091102d343bafa383644e48660cc00294be90cc000018020a41d42985e0cedf17529816e0856f622a7004032800, 0x3ca1812eb4106e0002b2ad19f446890222974228534a0c1369a1a64a049713f8c30c0000010030acab467a36a145c671d0826a0dcf2d11a24088a5a511ce1b8305024febb0dccf007e14aa8e64cc43102d06319612d83305, 0xa2203284037a24db0ed822a14dd5324dd6940702d81c0000b41b85655b4441112c2793824449a4a2960064dd4c80300005655b44a888376460896102d3b6031b825d0c00b40012c55b40d912640c00002b2ad46c33c9a837, 0x3b6d29baa649bb4080e0404a239d27b719809f84daec4d13e4dc83f9e014aa8e64cc43102d06319612d83305b3c4e097b4d0ca0300001c0acab688d1205a032855086940ddb61db045918204da3be93e598400000b42b2ad, 0xde1202a2724aa2eddd43e1c24c1fa42d7e62001f80000600aa4b521f76543a8455d2ba0b054811807016acd2ee6869d87c6ecd40d103700150c8f02d0014b6af01c000008018220acab4a5d12a220dc1680c6d87968450a, 0x85afcdfa08007e00001802044031722603ca7b48749a0acab5b850aa1067ddc5496a40dc7d9600308a0f4a5f1ce944a9a7e9a28b825b0560c23ecae463bf2e259a569fad30e19cc4f745a9134b3c06d85e0c624a4bd5d63b, 0x7e62002900026650616bf385c2002000000400c2b022018b9073a513d2980f29ed21d26956b70a1497f231df9712cd2b4fd06e12d82b0624a4becad49a1054d3f19f7709ee8b054a449c8b034c6963185e1cc3860fc99941, 0x6e1420a9d0a4fcb91301e533eee0f4a5f4f74582a037096c158312f1ce947231df9712cd2b4fd24b6541f9bf3918a9745495d22f8655224e49545d8dd5758ec3784816a101cb0e185c148983529a2c091722887c1000042d, 0x4088061ed21d2682b2e41ce947232ad6e077e59a56a1054e8527ea453f5301e533e9ee8b2729d27a52f85ba1f526ca8fb06ed4825b0660a0fce40407170b047a2041a700d51d38a60fc00003004030f690e93415956822, 0x88062e41ce7b48749a07aad41d85a00000c290530bc101a61bf390eec20000004151748be194e5c2a00018c2f1cb85400000c01551cc99886205a0a012d8330525e4942034db3c2f8653970a4000e61c377610000003, 0xc01022018b91301e53da43a4d05655adc28450a1ce947231df9667a52fcb84ad3f41f8520bc14c0430560c4bc928545d4101a69534fd488cfa7ba2c9ca7489222223f142f31406b0458235dc1fc2d018318580e485a, 0xa1e1699b028708092b521f44c86a4107f874b2c9993015c22c31aa80ca0f42d000250e9032800044030f690e934159720e74a391956b703bf2cd2b5082a74293f5229fa980f299f4f7459394e9771380638c2596fd860063, 0x69a67d3dd162a69fa91336050e119a824ad46d8f010f0901bca091b77410000003004088062e44c0794f690e93415956b70a1142873a51c8c77e599e94bf2e12b4fd07e1482f053010c158312f24a1517504069a67d3d85b, 0x97095a7e83f0a4169c40401380217a05e2a69fa9119f4f7459394e9c79644211aa392ad0c603d084000010030b4088062e44c0794f690e93415956b70a1142873a51c8c77e599e94bf2e12b4fd07e1480430560c4bc92840, 0x38aa575560a64c740e000004c198289cc50b6031d9a0cc002958ee2c8bd01829a5a2c616b158530a74098275b8d517fd3b068c159010b0c600001003044031722603ca7b48749a0acab5b8508a1439d28e463bf2ccf4a5f, 0xad42000008a2b6d343e0000040217a388132bfdc382860019c0a0ff6e4dd1ae57e0dc001b135d34419c000020fe0200e2f4112cb4188327054d1c702814ce014e83303800001802afaf09a4911656caacd0772b6d3044888, 0x2c01b83fd485d2021c338413844595b2ab341f2b00b70a34d0bb8a5b5a478400001014ac28ac06816605138f0a200028b44b1964c438a268e1440032f0614a321b4067b6618638f71b4ec525a95d2ba2a409823ce0dc2b5a, 0x4fd48a68bb860cc14979250a8ba82d3880808b9140420cc2657fb872820921f01c260a5509064080000018020fe0200e2e95d0582a406e1000a04c38569244595b2ab341f2b00b70a34d0bb8a5b5a4780e0000060080e2e8, 0x160ff231df9672e12b4fd0a4021c422e4510f82100000600805875904ba57454816e0b4bb82d0000081f856044031720e74a27a5301e53da43a4d2ad6e14292fe463bf2e259a569fb420290530bc020cfa7b0b743e8b153, 0x18e2b02d0650462101e83f0000704b85a00000c012ea0eaca995808594c49696285302dc3e2f8c446882a00018c2f1d005100000801822018b91301e53da43a4d05655adc28550833eee0200953d297c73a512a69fa6893e, 0x27c02c045225dc1506f1117ece2049a2e87c100000030041581100c5c839d28a603d27b48749a2a791956b703cb422851df4be67d3f4b39709ee91256a2d3f5394e907e1482f0530801d40582d08444595b2a3085f428854, 0x1e49627d1ed21c54d385184d331c4a94e27c02c0438845c8a21f04200000c0102d0101003fb036962257a05a0f6b7b11010080000018025d4088062e40ac39d28aad07e4b27027d1e49627d1ed21c54d385184d331c4a94e, 0xa309a66394e0fe226ae23b59ace4d11720a600296d5d0a400109d2d30c1440052d300108000030041d40582d08010888b2b65414444021aaa1e420000006d32c895b0ee14400002006088062e40ac39d28aad07e4b27027d, 0x7108b91409c63166829acb2943c42d89040c8023c9a261cb35841a432869c18832ad6e08298002023fd8885b00000c0100808021829111710c62cd09c1240841100c5c815873a5155a0fc964e04fa3c92c4fa3da438a9a70, 0x21a0ba24b8d8888f017000a494883286e0001c06f39e0ca0029698a0c80029685e0bc0012698e0bc00001802080219a6821010c1583022018b902b0e74a2ab41f92c9c09f4792589f47b4871534e146134cc729c24888852, 0x7abb4458ae0b85605785e0c81b8b796a2d6f6417172344c38d382e000008018405e60840430560c088062e40ac39d28aad07e4b27027d1e49627d1ed21c54d385184d331e4d2563d25383025d9d281900661a68d211f9fb, 0x4e14882208b07a160329a22dec38d385300000c01040044031720561ce9455683f2593813e8f24b13e8f690e2a69c28c26998f2692b1e929c1812ece9980085a688608414429b2c6a4cd975028088e119a824ad42283f848, 0x2593813ea589f43c8a705e60ac18a9a70a458f029b34132a91abb6114c0488130921a5bd8e1095540f43285300000b1e02e6a4711681575d4088062e41ceb94571723da15928aad07e4b27027d4b13e87914e0bcb6c20153, 0x4fa9627d0f229c8182f32c21c54d385184d331d1a05c0b8000010644009122205c000009a92ea05c100041c45ca14dad899604d8d5e0240a60000100305cd48e22d02ae0202059a5d4088062e41ceb94571ed0ac9455683f, 0x18209e9ce3a5d22284c3350dc00001802044031720561ce9455683f2593813e8f24b13e8f690e2a69c28c26998f488a71e91bc265ff2f30302e845ae9c742d4240d90dc000018025b6030f6856044b9073a5155a0fc964e0, 0xdc1fd658ae3d38f02402e37ec16914c09342659a38508822c1403d0b0cd4898659946d8b50077b21342680000e1c003800a52f8c3800000400da92ea0800202b022018b9073a5155a0fc964e04fa9627d0f20a0d6c37023, 0x342da42680001854c2b0225c839d28aad07e4b27027d4b13e8792704aac79848822886860705800000801b525d4088062e41ce100041ed0ac9455683f2593813ea589f43c8a705e21c54d385184d331c322db0a68190005c, 0x4614c00002006d49752db05c0202030560c088062e40ac39d28aad07e4b27027d1e49627d1ed21c54d385184d331e9125529c1783205340c8002e06ec781fd658de15c1357988b668a91bfe2e0664082c16f806fe841144, 0x1ce1595683f2593812c1ed21d26928a7d1e4958f4cfa29c1812ece9c5c0cdc736947e7ecd0c456cc8cc2c00001400c0101d6595c80684eaf003eca00b6b606429b0238029c1296655eb34098d00320000101d6a4ba813899, 0xb0179848a6a68e351f9fb4671142000000400c06008080c158304dc501441f8225c839c2b2ad2593812c1ed21d26928a7d1e4958f4cfa29c1812ece9084d497532c05c1605933470ad50140a666ac80ac85e000088062e4, 0x805b59459a5a0050d0b55610c3b170332b23c5c73545ec43cfda331726a8e9a2689a014000030040300404060ac1826e280a20fc112e41ce1595692c9c0960f690e9349453e8f24ac7a67d14e0c0976748426a4ba99602e, 0xf2daa4155559402c00003b220869c00a00002801003010cb2b93520160358330509d5e007d9403a0780f80566a159568220180fc1704d3da4397212cc51268f48e79c09452c27d9f53e0a70604bb3753250f0321fd65874, 0x1e0740780003a0780e8000e61840f00007810c0e800005470d78411b0f9c568bd01e0002b2ad0440301f9ed21ce2cfd8e6259269069aa467134e9db9a000340000200602c045910fe2216500b0000080180860c0857d077, 0x10c221750f467eb64abd9a624e1b142d2344c2041012204c2486b2f6420340783e0f01f4a7d1b05e3e93003c15a0240d09e094760b79b4c8c484d8bad03b4400f0000049803685f23034dce01d00000c015919042217530d, 0x7006c6d0eb17e41c5801b0003d7240d81d80b80000307c1e03e94fa360bd3003c15a0240d22413c128ec1b4c8c484d8bad13e1546951090e34c2fb8a74742c6481f0000080180800abc48887f14320805b0511e09965d91, 0xe52accd0c51543f251d241061c4a10fd78a1208829b35e174588b805e000010033665c2c8c82110ba98680b2a40b9280381c81868d0aa17f4929185d0e2508313c3536038243c805e000010034a1646410885d40f056dd2, 0x498360f48fd16a038000030046ccb848201654986a50b2218455524a461c4a13c82360394d8623ca174851a9a149e68d1d84550600700000600802d910fe02165c82110ba80fb0d60a02ca902e0366ccb82aa4a00bc548ae, 0x1cf38128a584fb3ea7c14e4ac1812ece943c7d51fc6c01c00001802010015789110fe2840f2f690402d8288f04cb2ec8886110ba87a2d9624e197981f61a03ca932fc5c409b0882342d59b481305c06cd982f02a0d80751c, 0x1e000011110a55f98800f0000080180a0ff646410055e2444070540f2222aa80e0000080187f00abc488ad204c02a4100bb2202182acb10c284478885d43d19f81e68a0382b2ad0440301f9ed21cb91c59c23f64b24d1e9, 0x16444292f471043dc389c6300a15a0901e35a409d7e61c028000030041fc0400f596c140748201764402e2810c2844e08865cba96c8331e96681430a028049af80b0000080180a0ff646410050ea1e69d97201e15044555, 0x202316801b00012d7a30560c06cd10106c8c2c1402421a0c5bd81e00012d66b0811222018acb5d4e305301b0018ed5c66102a0031e2b4cc203c0052dcc60380000b2ee02c0037960e02c000030040140459101403807b05, 0x62e300f382050091c02ef0663bc0fb0b02805000028ad6d540803561607c0007ab220c4b034b69812d82b066503ccacb0b020c38d2194550a750229814c2917681e00012d7a30660b8a03d00e6503cc0781503c06f31664, 0x1e2514a661c798e8fe8144f802c0037932e050005430174ec3d04b138c198288fc50052aa55c01c03c07800096c158307a037644b033e064052a48151463cdc132812c3bd7781400012c3d01bb225819f032698d2c15b06, 0x3349805f9a61ec484230150000080180860a028029110a4bd1c409c630242cd23b01798411aa801e265742ea79f560a51a41e2b380a00000402002852222e218c59a5e8c15832ff70e3c42d82804819c07800a8602e9d87a, 0x90475e402b00000b230095d0ba68e24c1b07a40d81e000009742e90902d47e81b00000801a500140140430560c0531409c030ba1748864c00f0e78381c83687a9d81d77480a8b0a4948d790f608c6d09081500000c6d1d8, 0x1b14680a800004054d9e4601202002b0560c0531409c6040295e02555e061742e910c184550fca4948c3882ba34f50700d81c80b054a875103f5ac8499a60ac000030c22aa91d242844f4d9e460125c1280bf0ba3383129b, 0xa05392b1bf0c001d2e9b29d2878d84530280000a0860140543c0df02a0000a86c0d54700a80000494005005010c1583014c502700c2e85d2054b81b3c8c0240f06127a0ac550360754929185d0e2508313c85364740d8ce, 0xd03f40d8000060080280860ac18050142c006047828048bbd96909064e39c003302a00001003010c158300a00a05314086138c095e1c002a159568220180fcf690e5c8e2c964c09347a473ce041a6a8242514b09f67d4f8, 0xfa9400a34b0145800c005010c158308f02ae1c138445d4d31300f9ba4368360d61d6416925235e43d8598461fa07800003004051a580a2c00600280860ac184781570e09c222ea6989680481a1eb9185984627e5247c8d6, 0x511241aca519a60ac000030040780a34c08218455523010c15835242841c40d87d27a1b0d99704a0d2c051600300144781570e09c222ea1ac0a03129b090f207e91d1503385e83a056000011b30ba40c1d02800000c0101b, 0x5506b0de9bb8ac07800003004051a580a2c00600280860ac184781570e09c222ea69806c3e81e3661043086c27a2aa925230e2508159e97a8121e411d19c40c1d01b00000c0d81e028d30208611f82a83e82ba3438016287, 0xe1dc16875698234442ea16eb7b111a1028000010030140140430660a050b034c6960604781570e06c2b2ad0440301f9ed2a64397212c3d239e7004836c9452c27d9f53e02814e4e001d175184d331d1401e00e00013a0f, 0x5ea0500000300401f1d29dc781d4425606184000500000400c0400a00e1d4168770294dc3d879a76c32b02ea02a22163b3e2180c5c60070000080182d0101fc3b8886994dc3d8790b40719f0240620c9c101500000c0100a, 0x400c03e3a01002983305c5001488b8801e18d7a2cb02cd30aca9d0298f17fb870b607c0a80000400c0400a00f8f002a9dc74c1982e28222e200a23b132299c380f6a807da61a301e0000130660b8a2cd3280c61487788b, 0xa389292626b7612d92dac2a140ac0025031088e5d28a4d459c1582da386bd2524c366525cc86d0993748202d000940c4223974a29354e00fa3ac2782d0007a52d167056001161da830078004a841c07000022018b900d800, 0xc74e200a63c01ebd16581669818cacb0934607d8f63d6c8580330a306ad9c08aab29e549c3b553564480e01e1eb4728d02b0d835882d23a48bc87b0461663f40e0000fa940158611d63681580005a940c41670572e91187d, 0x60200530660b8a007805222bd1658162c0e2033007c787a40da5029e070b81b3537919260620121b01402c038000158fc0fb469ea0da1c02a81628850f241aca519a60b0000030047a40d80800e0140530660b8a088a9d, 0x222bd1658162c0e2033007c781b0163c80943381d10305e000012dd016159568220180b40d8393da438e12641cf26a879441583460502e000030f685655a0fc964e0044b9073a514fa9627d4f829c7a5914dd4ba0b400002, 0xcc982e901a0ac128598da1fa3581b00000400c0400a60cc171400f00a4457a2cb02cd3003e3a3661e3231520126d88da1605f471161da8360cc000030049403c0db3102a866008014c15835232841c4d9e460138a007805, 0x400c03e3a01002983305c5001488b8801e18d7a2cb02cd30aca9d5305803363c0288ed84b1e3460d71e8a303ed55b3b6470e0455581c05c0cc4f1af1b40d83401c00000c01008014c1982e2801e01488af4596058b0388, 0x60cc171400f00a4457a2cb02c581c406600f8f0b81b35369301606c0c40a0140001f8ab40603f03639cf692c9c04ad2c0f29f45380f80001688c159990180fc1681b1ce438961e94a347e900604c931d3dd0f50b41405800, 0x596058b03880cc01f1e0da0d84f48282ea47490108711ecf202303300000c013e7066d3072d95043554040710f2c1982a3d042000018027cf8a8440080e2086aa87960cc151e83300148e9214205c000010030fa9400400a, 0x400c0f87d1f80540400a60cc171400f00a4457a2cb02cd30b03880cc01f1e29dc740511d9e90506ac19a4ca38928581da4921185982ea4749038b961b88b65120f46b1381980000400cf4808014c1982e2801e01488af4, 0x498330171da4928b41b45047427666bf21b80cc0021711d335f90dc06c0000180206a6cf230090f00200530660b8a007805222bd1658162c0e2033007c780b03613d05e4746703a2060bc00007c78278d78da06c1a01a800, 0x5debd417523a495a81b071622edf1e9e16600d8001a4116b441b0000040200530560c0bc8ea4a05e0000100303e1f47e01501002983305c5003c029115e8b2c0b34c2c0e2033007c78a771d0144760cee91b605e6cc5551c, 0x5e8b2c0b16071019803e3c53b8e80a23b01607c3e83305e7a4140361b41b0828d6a47490108f608c2cc7e80b00000801808014c1982e2801e01488af4596059a6007c746ac179e971018caca9d0286bd2524c7ce4508d0b0, 0x222e20078635e8b2c0b34c2b25803329d0298f00e00b4b40240d0561ea893230461664fca49ab06a53c5827979a0ab280d70da3f51186c0d3264d7aab41e4508585b2a4d540f00b00000c0101c01002983305c5003c02911, 0xec0ba919e1856374c8c0201000001003013918a4a5a00b5440d0462c0ba332b4d3681a0ec12100e0000100301001403e3cc740280589c140c095e11104aad40280001e02d6880b00000c0101500f8e80400a60cc1714005, 0x4b40240d0f55ef9189f94900e6bc1f09e160020152230da02000003004017320c4aa27000c160096c095e0a704ab1174665c7404c682cd2b0d34abb2956e3d49f96e39e0272301a4b46d11225060a3c58366229e2c0c68d8, 0x1fa0e8d4806334fecce80600000c01005cc8312a88185d19971d04b604af012ac4a381ad251afcc4d344616038029c098d059a55d68158652add799b4498118909b333a73cb73f917a01002000004017320c4aa206025b06, 0x60d988051b3ba4450d68b005d48e924253c202800128794028000020060ac7e07d00b98b320c4aa20617466569a230b01c0096c095e0a704ab131d0131a0b34abad02b0ca55baf3a386bd2518d1b01ac021e94c02d4bb1b3, 0x4d38612c4fe002000b82500fa1743129b1cc0ac5502c01ec8d42c86b733fd2e80f00144243a630af3fedddbeb7a03c0002c0561f46939951324a43a510af34d322639ff6eedf5bd016000010030580ac3e805cc831025b05, 0xccad34ec5510d01f4008f63681189080b0005c12807d0ba1894d8e60562aa91d2405802c00cd398094532be2a2121d430575053fe46a5e002000158aa0fa174731704a01894d80b36791aea02c49f2ac078014c76e66e5d6, 0xfa0ac0302c3b04f40500b3d2980550ce1980ba9191d3707861480600000801805cc8312a88185d1995a6960096c15836620101f4158060584e8ec00a0167a5300aa19c3301752323a6e0f0c29010000010032c00b002ae8, 0x96c095e0a704ab1174665c7404c682cd2b0d34abb2956e021630064b40687a8074986d02313f35e0f8a49cf2dc278c68d8160011e682a3b21b490a2303b2641e80400000801805cc8312a88185d1995a6960096c1583662, 0xb5440209c0a6d6c0200000400c02e6418812d82b06cc5545812bc38006012ae82c029d62665c74d340988c1a0b34ac15756eca5680f1202bc04c0c16ab8971733f6cce380205c01a01000002006017320c4aa27000c160, 0x61022418832596529c7099216ba9c05570100000180200b9906204b60cc1402628aa201888960696a6177b2d00f6794e90906426813b5855ead808d9a6bac2c80807000008019605decb48483270401c0035b0a601800002, 0xaa201c1266418812d833050098a0031115e8020d10106c801c0000200b9906204b60cc1402628aa201888af400e0399459a010688082d0616d904d62e062dec0380000400c02e6418812d833050098a2a88062220397a2cd, 0xce26acf2ea53c01800003004016a8e6418812d833050098a00311100ee1c122ff2c0d2d96d9e064269bf3802160200000300401002e6418812d82b06cc554403b4b530a7413aaf56c5656719434761db981100e00001005, 0xc76028000040076540400000c008258070000101b8060000100154900a00001005aa39906204b60cc140262800cc095e11103201000003004017320c4096c1982804c51544031115e801d7fb8704802007328b343c51d85b, 0x200500ae2802c0000300760c0540000600ec140a00001e0080689c0200000380660403c078000100280200600402c0180d5787000c11104a58053ab958a55c09acd344685ba00f0000140135201a000020031f602c00004, 0x4ae80f00001c00da601d00004c0280419a0700000e00400cb001300000c0b0020100340780700c070080040280540c80ac54039740d4650b344cd9a344ae2c3b600260380001900ebd00e00001e0540a00201a23c0c800, 0xd41a4100ce9354561f16c1560ec378287ace79288dc99a0a80052d0500a00024d2c20a00000803b48e921e104a0000180a03c07410d1c07c3e4351da3664fd261e936c1209082400003801b4b042001c0382c5c07c00004, 0x2500bc17800c774aea4aba8080c2ac06a078ba1748ad1b0ea01780001e01003008042074018150280640380b03c0280100d0200140982b1540969252305c6cc1207d3b84f41609670e09d5c59a650abcf49b60910a49091d, 0x60ae157d9a0d2ca24d4c0a2a5d077a4f0de0ccd8bad040a5e884204ca0a1ed01700000825b0560cbf57789c0a58a01980000412cee260a4948cf083055e1a423cc00620000104b60cc140c13d28423c13c255fe44818000, 0x741081402a6ac8a42502e000040050260280e82103c1f4ee00102e454008001b405c3430d02e00001802ab0d49280da1aa6207b260c76aeaca8fb05f8a87ab4cba46acee045096c198281827a2700bd24a460c4f0942, 0xc01c020100280540281300402c1582e04a05cd982c1acae2cd328316abc008189a73012886995640c1d818000010030070200580980b571669942af08e93cba8b473f268348180000500a81d0101f4ee13d4c005c00817, 0x2e06cc55523a480a8008182d852814030536c8c31486732428bd29ca141453ca8088f45414869206060004a80520a4002502e0a6ef90624da42a6f8300000840a8140100743e952057748db11b1543301752385278414000, 0x4a002968230460012698f0460000a8140560901702502e05c0000301c0100801c03c0180e80803201c0781601402c028130040903e9dc0580ad2809670e0980f83204eae2cd2cf024abcd2b64022d99ab62e71aca19f023, 0x260140c8060100280e82103c02c0a01501e058010100060381225012ce1c138445716696781259cabc3e82b0584f4ee0184c00f2e91ab22a004101148302e5078173db254118e9191385eb07e22c1668402500200094182, 0x200700501e00a0640301301601c0e80400403c0682112ce1c1301f06409d5c59a59e049579a56c8045b3356c5ce359f2a80480052d0090343d49fe463560bc7d14f41e8d44f1b175a34a8829c4a6756268010000100381c, 0x65a0140000501e0100980e0060400e01d0100780501900c01c0580202c259c382604e07d5c2af0656699f32859e694093566c98b808b8d6cc0042b0220180b40d8e73da438289fb3d29811ac9a4c85b62380100000c07008, 0x1801020ca000800004054008ef0020000080e5de0040000200c01ecd00300000802010570008000030140081a002000014013900040000280271c00c0000100404c018045860080000502602c0383200a0000080e]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 946323 104096 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2485 103 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 104096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro pr hpr G _ hK4 hI5 L M8 R noTri outR h01 h0M hdegL _ha7 hcrossL
    _hM8deg _hsum hdegR hcrossR h01le3 hex_x hA hB hAadj hMadj hBadj
  have hModel : PC.Model pr.1 pr.2 G :=
    { noK4 := hK4, noI5 := hI5, noTri := noTri, outR := outR, adj01 := h01,
      not0M := fun x hx1 hx2 => h0M x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hx1, hx2⟩⟩),
      degL := fun v hv => let p1 := hdegL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩); let p2 := hcrossL v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩); ⟨p1.1, p1.2, p2.1, p2.2⟩,
      degR := fun u hu => let p1 := hdegR u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩); let p2 := hcrossR u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩); ⟨p1.1, p1.2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2⟩,
      common01 := h01le3,
      hex_x := by obtain ⟨x, hxM, hc⟩ := hex_x; exact ⟨x, (Finset.mem_filter.mp hxM).2.1, (Finset.mem_filter.mp hxM).2.2, hc⟩,
      yes0A := hA, not0B := hB, pinM := hMadj, pinA := hAadj, pinB := hBadj }
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_0 G hModel
