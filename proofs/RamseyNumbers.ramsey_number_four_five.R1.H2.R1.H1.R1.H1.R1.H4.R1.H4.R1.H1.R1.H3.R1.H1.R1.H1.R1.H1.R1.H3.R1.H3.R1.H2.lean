import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (136, false), (141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x1c000103180001031000010318000003, 0x100003031c000203140002030c000203, 0xb063000070631400040318000303, 0x7c163000430630002306300013063, 0x1c02d18b1c01718b1005918b1002d18b, 0xc02d28b0c00f28b1c06918b1c03918b, 0x1401b28b1402728b1401728b1400f28b, 0x1c02b28b1c01b28b1c01728b1c00f28b, 0x1805938b1802d38b1801b38b1001738b, 0x1406948b1405948b1402d48b1402748b, 0x4181000035810000416100003d4100, 0x4947100041c100003dc100003da100, 0x516710004967100041671000514710, 0x55871000518710004d871000498710, 0x49c7100055a7100049a710005d8710, 0x59c7100055c7100051c710004dc710, 0x5a47100051e7100049e710005dc710, 0x568710005e671000526710005e4710, 0x4968100051481000494810005aa710, 0x598810005188100049881000516810, 0x51a810004da8100049a810005d8810, 0x51c810004dc8100049c8100059a810, 0x51e8100049e810005dc8100059c810, 0x5e4810005a4810004a08100059e810, 0x5aa81000568810005e681000526810, 0x498910004969100051491000494910, 0x5989100055891000518910004d8910, 0x49c9100051a9100049a910005d8910, 0x5a49100059e9100049e910004dc910, 0x568910005e691000526910005e4910, 0x5e4b1000568a10005a4a10005aa910, 0x59ac100055ac100049ac1000526b10, 0x5aac10005e6c1000526c10005a0c10, 0x5e0e10005aad1000526d10005e4d10, 0x5aae10005e6e1000526e10005e4e10, 0x494618002d461800569310005ed210, 0x496618005946180055461800514618, 0x458618005d661800516618004d6618, 0x4606180045e6180045c6180045a618, 0x56661800526618005e4618005a4618, 0x5ec618005aa61800568618005e6618, 0x5548180051481800494818002d4818, 0x4d6818004968180041681800594818, 0x45a81800458818005d681800516818, 0x5a4818004608180045e8180045c818, 0x5e68180056681800526818005e4818, 0x2d4918005ec818005aa81800568818, 0x594918005549180051491800494918, 0x5d691800516918004d691800496918, 0x45e9180045c9180045a91800458918, 0x526918005e4918005a491800460918, 0x5aa91800568918005e691800566918, 0x51ea1800516a1800496a18005ec918, 0x568a18005a4a180059ea180055ea18, 0x5e4b18005e0b1800520b18005aaa18, 0x460c180045ac18005e6b1800526b18, 0x526d180045ed18005ecc1800566c18, 0x526e1800460e180045ee18005e6d18, 0x5ece18005aae18005e6e1800566e18, 0x5545200049452000569318005ed218, 0x45852000516520004d652000496520, 0x4605200045e5200045c5200045a520, 0x56652000526520005e4520005a4520, 0x494720005aa52000568520005e6520, 0x4d6720004967200055472000514720, 0x45c7200045a7200045872000516720, 0x5e4720005a4720004607200045e720, 0x568720005e67200056672000526720, 0x51492000494920002d4920005aa720, 0x516920004d69200049692000554920, 0x45e9200045c9200045a92000458920, 0x526920005e4920005a492000460920, 0x5aa92000568920005e692000566920, 0x4a0b2000568a20005a4a2000496a20, 0x45ac2000526b20005e4b20004e0b20, 0x566c20005e4c20005a4c2000460c20, 0x5e4d200045ed20005aac20005e6c20, 0x5e4e2000460e200045ee2000566d20, 0x5ed220005aae20005e6e2000566e20, 0x51462800494628002d462800569320, 0x4d6628004966280059462800554628, 0x45c6280045a62800458628005d6628, 0x5e4628005a4628004606280045e628, 0x568628005e66280056662800526628, 0x494828002d4828005ec628005aa628, 0x496828005948280055482800514828, 0x458828005d682800516828004d6828, 0x4608280045e8280045c8280045a828, 0x56682800526828005e4828005a4828, 0x5ec828005aa82800568828005e6828, 0x59ea280055ea2800516a2800496a28, 0x4a0b28005aaa2800568a28005a4a28, 0x5e6b2800526b28005e4b28005e0b28, 0x5ecc28005e6c2800460c280045ac28, 0x5e4e2800460e280045ee280045ed28, 0x5ed228005ece2800568e28005e6e28, 0x51473000494730002d473000569328, 0x4d6730004967300059473000554730, 0x45a73000458730005d673000516730, 0x5a4730004607300045e7300045c730, 0x5e67300056673000526730005e4730, 0x496a30005ec730005aa73000568730, 0x568a30005a4a300055ea3000516a30, 0x5e6b3000526b30005e4b30005aaa30, 0x5e6c3000526c3000460c300045ac30, 0x526d300045ed30005ecc30005aac30, 0x5ed23000460e300045ee30005aad30, 0x51ea3800516a3800496a3800569330, 0x568a38005a4a380059ea380055ea38, 0x5e0b3800520b38004e0b38005aaa38, 0x45ac38005e6b3800526b38005e4b38, 0x5e6c3800526c38005e4c3800460c38, 0x460e380045ee38005e6d380045ed38, 0x5aae3800568e3800566e38005a4e38, 0x496a4000569338005ed238005ece38, 0x5a4a400059ea400051ea4000516a40, 0x520b40004a0b40005aaa4000568a40, 0x5e6b4000526b40005e4b40005e0b40, 0x568c4000526c4000460c400045ac40, 0x568d4000566d400045ed40005ecc40, 0x5e6e4000566e4000460e400045ee40, 0x569340005ed240005ece40005aae40, 0x51ea480049ea4800516a4800496a48, 0x5aaa4800568a48005a4a480059ea48, 0x526b48005e4b4800520b48004a0b48, 0x5e6c4800460c480045ac48005e6b48, 0x460e480045ee480045ed48005aac48, 0x569348005aae48005e6e48005a4e48, 0x568f50005a4f5000568b50005a4b50, 0x5e7058005e5058005ed250005aaf50, 0x568d60005e6d6000566d6000526d60, 0x569368005ed26800569360005ecd60, 0xa9062010a10620109906201005ed270, 0xa146201099462010b9062010b106201, 0x99882010b9462010b1462010a946201, 0xb9882010b1882010a9882010a188201, 0xb4e22010aca22010a4a220109ca2201, 0xb4c83010bd622010bd222010b522201, 0x91ca3010bd483010bd083010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0x9c8e3010bd4a3010bd0a3010b50a301, 0xb50e3010b4ce3010ac8e3010a48e301, 0xa20c40109a0c4010bd4e3010bd0e301, 0xb50c4010ba0c4010b20c4010aa0c401, 0xbd104010b5104010b4d04010bd0c401, 0xa24e50109a4e5010924e5010bd50401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010b4ce5010ac8e5010a48e501, 0xa49250109c925010bd4e5010bd0e501, 0xbd125010b5125010b4d25010ac92501, 0xa25060109a50601092506010bd52501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xa49260109c926010bd506010bd10601, 0xbd126010b5126010b4d26010ac92601, 0xa25070109a50701092507010bd52601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xa49270109c927010bd507010bd10701, 0xbd127010b5127010b4d27010ac92701, 0xac928010a49280109c928010bd52701, 0xbd528010bd128010b5128010b4d2801, 0x734830907b083090730830906906209, 0x820c4090734e30907b0a3090730a309, 0x7316409073144090735040907b0c409, 0x731650907314509083d250907b12509, 0x731460907b126090835060908250609, 0x7356809073548090835070907316609, 0x62c83110728831106a8831106288311, 0x628a31107ac8311072c831106ac8311, 0x72ca31106aca311062ca31106a8a311, 0x7b163110734a3110730a3110aaca311, 0x6a8c4110628c4110ab563110b316311, 0x6acc411062cc4110828c4110728c411, 0x834c4110b2cc41107acc411072cc411, 0xab964110b3564110bb54411083cc411, 0x9b145110b3d64110abd64110b396411, 0xb3165110ab165110bb945110bb14511, 0x731661109b146110b3965110ab96511, 0xb3966110ab966110ab566110ab16611, 0x73544190bb1441909b1441907314419, 0xbb9441909b9441909b5441908354419, 0xab1641907b164190731641909c14419, 0xab964190b356419073564190b316419, 0xa41e4190a3d84190b3d64190abd6419, 0x828e5190728e51906a8e5190628e519, 0x72ce51906ace519062ce51909a8e519, 0x734e51907b0e5190730e51907ace519, 0x9b1451907314519083ce5190834e519, 0x7b16519073165190835451907354519, 0xab56519073565190b3165190ab16519, 0x93d8519093985190abd65190ab96519, 0xbb1471909b14719073147190941a519, 0xbb9471909b947190835471907354719, 0x7b16719073167190bc1471909c14719, 0xb356719073567190b3167190ab16719, 0x62906210941e7190b3d67190abd6719, 0x62d0621082906210729062106a90621, 0x731062107ad0621072d062106ad0621, 0x83d0621083506210735062107b10621, 0x73546210bb14621073146210a410621, 0x73166210bc146210bb9462108354621, 0xb396621073566210b31662107b16621, 0x9b14821073148210a41e6210b3d8621, 0x9b9482108354821073548210bb14821, 0x7b16821073168210bc148210bb94821, 0xab56821073568210b3168210ab16821, 0xb3d68210abd68210b3968210b356821, 0x729272906a92729062927290b41a821, 0x72d272906ad2729062d272908292729, 0x735272907b127290731272907ad2729, 0x735472907314729083d272908352729, 0x735672907b167290731672908354729, 0x9b14929073149290b3d67290b396729, 0x9b5492908354929073549290bb14929, 0xbc1492909c149290bb9492909b94929, 0xb3169290ab1692907b1692907316929, 0xb3969290ab969290ab5692907356929, 0x6292831093989290b3d69290abd6929, 0x6ad2831062d28310829283107292831, 0x7b128310731283107ad2831072d2831, 0x7314831083d28310835283107352831, 0x9b54831083548310735483109b14831, 0xab968310735683109c1483109b94831, 0x73549310bb1493109b1493107314931, 0xbb9493109b949310bb5493108354931, 0xab1693107b16931073169310bc14931, 0xab969310b356931073569310b316931, 0x941a9310939a931093989310b396931, 0x729283906a92839062928390a41e931, 0x72d283906ad2839062d283908292839, 0x735283907b128390731283907ad2839, 0x9b1483907314839083d283908352839, 0x9b5483908354839073548390bb14839, 0x73168390bc1483909c1483909b94839, 0x73568390b3168390ab1683907b16839, 0x93d88390abd68390ab968390ab56839, 0xbb1493909b14939073149390941a839, 0xbb9493909b949390835493907354939, 0xb31693907b16939073169390bc14939, 0xb3d69390abd69390b35693907356939, 0x73549410bb1494109b1494107314941, 0xbb9494109b9494109b5494108354941, 0x735694107b16941073169410bc14941, 0x4a1020b3d69410abd69410ab56941, 0x4b1820006a1820004a1820006a102, 0x5a10a0006db8200064b820004c382, 0x5a18a0006290a0005a90a0006210a, 0x542120006db8a00064b8a0006218a, 0x40005431a0005421a00054292, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xd4000000c4000000b40000009c, 0x100400000ff4000000f4000000ec, 0x105c000010440000102c0000101c, 0x10a40000108c0000108400001074, 0x10e4000010dc000010c4000010b4, 0x14540000144c0000143c00001434, 0x147c000014740000146c00001464, 0xee0000015d000014940000148c, 0x1d5000003fd0000023d0000031d, 0x46e00000446]
private def sub_c_0_0 : List Nat := [0x7f8ffdfe000016031fe3fe7f8001fdc1a7f8ff5fe0007f7069fe3fc000fee0d00c018001fdc1a01602c003fb83403c078007f70680700e000fee0cbdd7ba0020d3fb7f60020a2274460011088d4440020a22144488c47221, 0x800ff901202000ff5ffc0b800001eebfe814ffc003dd812ff8002067f6f7def8007bcf75032060008060d3e67cc001febdd7bc805008007f7065ef3de000f75fe4027fa0000700f7f9005fe00001c03dfe4007f80000580c, 0x1059f73ed7e2fb4004167dcfb5f83ed001059f6bef7dc00209bec7dafb9f6800826fb1f6bed00104df63ec000885eebde0f502c004144490280004780488c4740900105113402000f99f39bb8020010141a7cef9c003df, 0x7f6001fdc1a01a0340041501603cdec1c0010260522212a43d0b22012e254003e712e25c002124382544a8007cc2544a80082cfbc0595c83600209bef0162bdf90007de02c079da7e2001f780b018765f80007db055f93ef, 0x8480020a80b0186f2118007e4fc5f841c7f706a0eb0f64707a0fc20842de6110007d905c0611a84200209c1701a31e10000826fbc068b183e00209bee01a26a0f0007dd0540798f83a001f641501e42a0d00082a034079c4, 0xf98790f2000f99f38de85a001f34002564ac004187fa45a160004421d215800830ff5f392a8540020c3dd7fa496148007dd0540698d850001f641501a422138007dd0540598b84c0020b3ef01a57a128007d905405906, 0x15d0ca19c340010cc31a7a49243a198004909e486c330010260522244088e1742f86065c24a424c50c43ca818640020c11e862001112238049da1587950272c8727c49218e1800044217e178007faf9ceb42e000f9c570ae, 0x29252400417018038fd43a00109a11b7386ee7da5c388720020b3ef0185761c00082e02c061f686e00204c0a4450a9101944384ad0b0ae868920e519186a9d93242f86c001f34003af0d4004098148891019443885911c02, 0x10e61e39e86f0fdcfb748770e40039e86f0f61c3b16970fa1f80082a030071c187c001f780c01c77a1e800872fc20db4a86ee7dba43b878001f74150186321d80084d08e1cbf0836e7e1bc3a71ed98a4c39001059f700e, 0x3f7110001792eb0de1d3668860020b00c01c5e4bc80001afb9f780c82cfb07b15e29051cae8f564510800416016030ba975000d2d77c4088200209c1701831a200008130291142a4406510e21680225616a171e50da1cc3c, 0x28c5719044a00110d7734a88f1240042383909220c382eb10a21c4588d11dd2c497e310c002fb5dd0821334c89109e2480083d07d9044800104e0b80b18b11c0041701603cfbc46001108bc9756ccd962244500105c0680e, 0x929ea270004c49d8cbc4d001061fe8f189200221c492eb12e20c3e89af0e1d4446d310c004492eb1061f44b8870de23b69621082262ff89a0020980c01c38e26000017059f60f489512c003ec01afb805bef82c3d8af148, 0x10540680e387150004522d28ce298007baff4b4969000ffa0016a8a4001f9bf48a20020c3f67e80020c3ed7eafcc003ef82afb5fa3ed000fbe0abed7e6fb4003df7bc676280004590cc4f0b84c913c00222446192179ca, 0x784c4c63c5a0010260522244065200bc28a90a1e1c55621159f938e73c67a2c1ca4ed0bd324358ae9222c8008128721926486b15d2427921b160003e67ce7622b8007faf9ccf19e00104df700b1311580041382e03864455, 0x8af184003fe800736300007baff4e645f000fbc0680f3c4788004137de0305845e000fba0a80e31d1740041701a03cfe45c000fb20b80d23716c004018b3112103c387d1522d30f1bf164004130160306f8df0000360bc13, 0xf221d45573ec5a1ea0576f1880020276eedc003de7be81502800402c598b000742f20e7bc800111230ba179073e308007bc73ce7800402f21e40008b70822e4448a917589b8f8bd100cf39f74afc4f13338bf18132248, 0x16fb8d09a27131840020178cf18003ec82e02c8cbb500114204c0a444859100a489b139118643290062cc2383909213461630fc1cfbb58810858a319352c5000201628c500020276aed4004618c5151d03c583f10189c61, 0x88d11ddabc68cae7e3145e8a8f1589c2062800211c3e620f222ac65000f1a11c3e8c70ed883198c8fc1d8bc600104df780e165190003ec82a03083c6300102dcfbc67e117a1c055630ab630c6378c001ef8bf8c60000600f, 0x44c89c3c44f000f75fe998878001ff400332f18004098150ad1122380500614c2a858859101944384ae1e4438923c90bc4d85e1922724e89e645fd2644ccfe45c3f84909261a8b621c9d490a6e149140a8a2f8a314d8a437, 0x8cd19e3437a8d200209c1701e32634000826fb80789c8ce00209bee0182663300084d0904ac0981488911c0284f0a16f429854c5193216440f1a1e1944d897935a1c89f0bc900f24da9010bc500c633933a8c17118800414, 0x7e10260522283f0957dc626271022646974b1708eb5078a5e635323294bda35adf854c511019433c871359178c4001f311722e001f641501c4263580082cfb80794a294001f64160183d6350007d905c0791d23a0022045e, 0x8470044ac227e4fc5f8409814889da46c88108589c1e8dac889b1375bf0a61531466e8822f99e4bd1b8003ec01a03c9b937000fb00680e26c4d80041301a0387346d000fc5f83a57491723600084908e0089584506df93f1, 0x5bd132382e28e2001f93f08df15213c28620c8a36c705bd1c4003ec0160309647000106df93f061f07a1037986f085a73228dd1bc003ec82c0347b46e0010044ac227e2fc211c628dd09e14322842e95bcc5c8c400231424, 0x836fc9f8c0981488a00c228c4bba38c49854c512522032265135a1c22f1be3941f61f1518845574cf0e23422000fbc0680e3c31c8004227e4fc5f846f8a909e143106451922ac2174cde62e46f000fca38c1f61f15213b10, 0x8ece997ac4623a52a3bb241ef1e0003ec82c0387b8f700003a0bc135e6d3c64477000fb807c1782627064c758ec001f73ef01d05e0989b164321bdc75000fb80600e34f1d0004167dc030a3c73000fb80580c34318800095, 0x33c97a2fb377551fa3f800830f748047e0010608647d000ff53924a2b11f00041601a03cbdc7b00104c0680f1cf1e80041b7e4fc62a3fb6211922ac7674cbd62311d2951dd920f78f20020dbf27e31ca0fb0f8a8fed88455, 0x3e4000f89f27d67c4004003e47c8003fd3e27c4003e68007d0fa0007ce56e418008790260519489b0be40a6486b208003c6878996408004421b8370007faf9cf99f3000885fe8670ce001eebfd3d3200003f17e11f23ea20, 0x836fc9f840981488a014788f2c3dda41e8411e9d2437843169a747b5eb06a3fc2b629200339f370aaa5e313e0dd209102634e043e419f40de870f89f2288821b1944001065b1b63000f99f3a08410001f314428800103364, 0x229214003fe7be7be42000830f75ef1268f00009f3c6878d6cf936366d17e302656c80020c3dd226d8c0025e3e317cf93373e40012525e8fd17dd59f2000ff4ac1f1000fb20b00f1f03e0004228e70ec4ac018ccbbe3a462, 0x5121241c8451ce1d89580319977c1b7e4fc5f840981488989c1e83f08236c7a7691b17ac378431ec7c3648fe4d98a2df8d80023143b6c8c99c2c786c71f23f3ab8bf18143c8490aa2123c866c8001efbde3a5218003fe, 0x1f0d921bc4674ad90003ec01803899c8a00118a444738ccbfe36c487e506d6fafc1ef2240048590efca4400082c0360980e7d803c05c158963d8bd97a5bc39873adf212bd9799bd90e0023fc25641214004167dc034a447f, 0x8786513625e4d68722792085e3c936a4042f140318ce4cea305c1440011ce334748c50ee443647e5121712f49150a190b208e4d90004898c522239c66876b7a0f41f8411b63d448658b7df83f18363de35c8a5e6cfe0e2f5, 0xc62e146479000ff9ef99c338001fdc54836fc9f8b108d91922a97974d1de2346c001151f947962108a36000826fb80709b84400204c0a44488e0140112b08a1dc628cd1cd779448491b213c286c90a61531464c859103c6, 0x160de44d00028906df94018d922d77979884bf17dc6d8d80021442784909a44b2c9160021342485109e04c0a44488e14c2a8928591024a328644e521c4bc9ac958f285e85d3b0ce0f29b63cb2691200111c0233914120267, 0x91c0019632f84d232452f3648526468007dc02c079a2918001fdc5428906df94018d91022609a162c417dc8b8d80020b3ee7de0320980f01b05e2117b2bc5204c8b018cde5a89fc1620020b80d7dc031f7c1318e2c44d099, 0x183254003dd30660c003886f223e39492658cbe46c8c915089924920010b2492339272512f492000f749fc94000f74aa4930005024826048124649000800462488007fc556480007fc500a00007baff46948f000ffa000d3, 0x8303e64c0007ce3124b8007e1102144667e2fedd2c5c6f31c8a239223b1185889a8991b213c54836fca04c0a4450921348d8530a9932d542c8824748f1790b4ca35b4252488bbab4d660e4a4969240012522c92b258003fd, 0x11b2144277f7150a241b7e4fc5f8466881131d2c5c23ae49bcc72924bcca48f76492324cb2f6591c249000813029112238548591042d92e6510ba1222e9acc89ac92c9c93714c85e1e52ea425026064c1cb0929524c800, 0x7f65120dbf27e2fc1d2c468b926a4cb9271d18a4e0007f6e948ec6888d0a213c5493518a3a473658bd61214a8ef26c7bb249340020b3ef01c57e4d8007f6e948ec688b90a213c546f2cbe3946a8e12297ac8d2950899249a, 0x8492763bc9b1eee9992468294bd64580085109dfdc5428906df93f18d924a4e43787508645c9965f18a3a4736590924ec779363ddd33248d05297ac6c000fb00580f25b27400454802f0e1348b71ed34a4c8b00124a36428, 0x84f0ed97c2a4406510e31484706df940193245d7726b8926452549a0011122e3a6924002144277f7150a241b7e4fc5f846c62922dd2c9a8b84763344c6f2cbe3947091b1b00042884efee2a43787510210b2f8c51d239b2c, 0x5ec5e64f80084d09211c218811b0a24018451b589c9965ecb49b49e000c524cc99000d397942093800212c6e645268001447e2fc200c547f709e1446c84718e1db228e524a4d39286f0e9e1c6c001026052222891b231c28, 0x84d279c7c5d8452824f000843102361447e2fc204c0a44500611c1c84909a4f4a08d717596c29854c524ca206266520fa1c768c888b9374d6cdcc8c5f4e5278004218810e9f8bf093ec8c7c11d74cd4a4dca000119ca52f5, 0x628880f947c3227c80042483918a1d4378e8e3e10b2c9450a651b379440022f9538c0d6e40b8f85928543ca300118a1db2670b20250c7c8fceae2fc6050f288003fe8007aa508008430ea1bc6c28906df93f093527211c1c, 0x7ce36c6d80082c0340717a9440024f4628745121bc7471f1ce1dc408d90060e4243e51ee372f56591ea4cb133e40021241c93d1ce3a4628770862046c28906df8bf0813029114016b0bd20fc208f4ed17a8f89444d996c2a, 0x12af20004a7848ed5cf4a700129e35ca826ce859dc7294e001f641701c472540006791c99dc278b6e82538008c115d2424927b298003de2af294002067a2f440041444328d1388e4481103a05f4ed290000450c09de51800, 0x594b2800202686d0c002017c72a8002017c32a40041b44502c281dd59319400206592b24004098151398a42b80329df83f279118e1dc6563a255e400062900653bf081302a2742b73f0ea203c88a91ae2ebb48e507d8fb13, 0x6790f6393b495c0007a424760d5a12cae000f7cd8cad000fb20b00b1e83d0004018d72289b3b184909a55c4812ab896f0df958002124266392ac0022244619205bf08cb2a65520539ed0e4513667f094f3059594b2800206, 0x8130291121689c88c324014925a05d8b842eb29a1c728c873e56b1612b2add8427850c79a18008e50f61f4547692b40040981488a00cac678d0c7a42476aec5a343e95b2b93acaf89e971a18007cd000b9caf00115235cae, 0x44488c3227a804fca0dc6555cbba5503506f09259a0539f21df4bb75f610e35c6d55610c003dd7bc80e598004420d41a80080308e1f4638772c18e895962ec5f941b5dd2c800464936bc65880087d08df843d7632c0004a5, 0x21f29a52a1689d0049e90e4909d4b40bb17113d2e2174e92be5904312b2ba32caa40a73ddbc6b8bac7c2180095d2add8c72936ec1abc271e8cee5700044488c3204395d2c5d8bb78488159e3169144da2646d5c410c0042f, 0x7d2c595a04208400110842084001ef8d51aa001ff3df408810002027c52c80041825c4b800419590b200010e4ea48600cac6783d2123b56b8ec8984ae000809d93b2001065ae35c001190e7cad62cedc0040981488911864, 0x6864f4870434f49d4c892189e999370a42a5140a8a5c45e58d0bc2d16c8a63c3b795cfca0d84295435502c2484d2c95b86b25cd70e0042000819ae92e000805890d500106df940a816141542c85584c8971db964815020d5, 0x10607d06b0011a1f8bf08130291119443843d0b43492e36c5719108697a2fbab66f1f82180032265204c0a44500a404a47a2990210430010260522232887087a168571362724e44619217b1481700652ca6791200339f3, 0x90715d0da460ba2ece005d000805731c000125a1686b4364c8004182784b80049e8771b200bf07e506e1b9f2939095da46e8f718a1d1448e8e3e39c21881026052225eb1e987c9965927421a208fa43e4b2120d70b50d843, 0x44500a401f3948ee93247e084cdd5a0008126510e10f81488911c028651623e1ac8569b9311f40c876d3d2040008860a08d0e889c2404950676c0046428906df940981488a00a208544ba3e90f4244c97747c0ce7cd5f263, 0x834c902e9945dc810c8ab44bc9acf8c2e57c7d12c28b590ad0004002b4b20003e67ce7d55f00093d1d23143a2890ddc79f28771b200bf07e506e4e42576928a3bc6b7e210e0ec1a6481757720432310189c2032908604c0a, 0x836fc9f8bf08130064f43b8c51d1c79f2939096513b48ef1ac21c1a83ac902e99443843d5a434322b9a2fa5e4c81082180066eeaa3f2e600127a3a4628745121bb8f3e50ee364017e0fca0dc9c84aed2514778d6fc421c1d, 0x7d80320abee1ec578a4107318c88838008d85120dbf27e2fc200c37875102108433546ae0f47f93908e0e42484cc4d7a38f9331ccbcb2d6471ac7c11d6a410c003ee01a03cd59ab000fb80680e3546a8004218750de36144, 0x86ad0f9144802c8e0ec8c35719ca53a593511a2e49c624d42124992f2cbc9b32d8bb0897b312000f09c7426624000f942387641d91af235707e103795680020d11d26ee9611c6387641dbd2f235707d911f2000fbe0b00d, 0x1a039f600b82a03e0bc138965ecbd109238bccdeb525ec3248e00082c034073ee01f05405c1782712cbd97a8eadecc735237ad3d798c576e0020b00d01f05e09c422f6bd5a88c96ba0017a350840d0c003f07e2fca0dc6c, 0x7e2fc204c0a4450055a3128c51d2334736871fe12c6e6baed1d241c83b1122e47576e471e42200bb0a9c7b2c76a174003f07e2fca0dc6c086ad200b128cd1cda1c257687ca0499443843e1a1915cd17d2f264084f2000416, 0x6a27ea1900065b18a4637a649172393a47900002ec8a8e118e350438d8511f93f17e102605222447005e2b9f6971721045b74b075bd4628e8cb614c2a6291261b2d542c1e64748f85a96519a17302c48000438d85120dbf2, 0x854c5224a20494650c8a1c4d645d890008b9081d2b0f838510003f07e2fca0dc6c0867c8a205d8d518e3848a625265e445d355088a4af3865099a832c8b61740041601b0540580f8260380641737a6f22117b2f4bd864b52, 0x2ec5100043b8c6de99191d0ba001f83f17e506e360430bb18d5a04300017421c6c7e4fc5f8401288f158905d000175f83f17e506e360433e502605222802e920fc25626c3d7db508cd13234c1c8485e635323294bda35adf, 0x26d0d8001e28e518e4f1491eec864637a6464764f00087d08d7b2f32892780043b846de62c1ab6f51b00000b01e0360b9f73f8e8a2c0007f706a0eb5064718e1b00082cfb80594628c0021f42361ec4236b120010580580f, 0x8cf0755a48c29511e1b34e8d83d2393a38ab2a17b321292ad00014a83b1122e4926a526e1b0000bb07631c3e5685121b4448b9249a949b56800200b1212b18d5a0f42ea5182ec6735641e1d84386d1b1c949e9330899632d, 0x4952565a000830f7477cae0011ce334748c50ee244855e9151fdc286411c8f1321950de1d344694c00021c2387d18e1dab486f0e9d1c6c8e526ca2458744d4a1b41a646ad00000e7df059a7ba32bf1b00010787d08c2185d, 0x7d9055f700e018fbcc790a382424c73a464877a5b00001afb20b80e01f04c05bee018fbe0b1193ee7d87b17b2bc52071c753b42cd902fa342575bccb50010de1d46c87ce8a2dc20843101d83132a6295b32d86132ba3f22c, 0x31c4259215c15e764899ea4e4a002610136084c18aac55a13827be940616df1ac158e1404008168a1380000d7dc02e0bbec01d05407c13018fbe0b18f37a5ecbd15e3ec3148cc4a96abcce0cb67482cc5815d5f51280000f, 0x1a080c004147fa895122784bc11860a3910200110c1411a17d132274cc18c400007bd061eea217fcff48012648487d2205f2029791c8c10b60000641382cfb1f741501cfbc0580f831001febfe7bcf7510a01200498929da, 0xb6204004187baf9a003de7be8860a1003ae2b42d99d4069d93d88111a1d113a6d0f216c004147fa8911288108c2ad1c881000f7a0c3dd7cd0020a3df7fa2b4eb90024c2011222542a2390f1021022ad1d22c1745853aa4e, 0x800ff8af1bd894e88ed4b618c5ec7b1d9290469911475f439d6c1255c4cfcd09fa15e5717498f2145e856a036ccf08ad1af45cb1c004187bb001fe8ad200139c28814722ac60a724060020c3fe7baf7893101308910cd986, 0x2267a9390c43ac3e8004187cef9910c144949c92428b48e3e8621f50be86d18a7f44811c62000800ff53a2791862ad1cbe3001001ff3fd6ccf08d7a791565611634500003a0c3dd7fafb1f741501603e0b3ef01b04e0b80c, 0x894e885795c1f4bcda78c81f4001f7c1501d05df600b018fba0b00f01b04def3dd831001ff3e77fa6f4af44a7442bcae2e93b47647b17b2f45225b1fa18c469911a128ebe873ad824a4988033f5c4b1da2be3202900c2385, 0x5581e8003ee7bd04e0a80e01705c063ef7d905806bdd831001ff3e77fa3d8af3a23b25e857c77382e908d12567e40093148644684fd3457c64052018470a44cf5272188758fa80001a03e0a80b7df058074178265e8af1bd, 0x2267a94010136084d7383109eab02d8007bd0620b4137de02deebfe800ff45795c5d240093182330665e107a0b69013026520230c55a390b600209c167de02df63ee82a039ef3dd4426388495c15e618d924243ecc43d050, 0x3ea2b42db66784568d7a2e0b6001febee82a03a0b00d7df04e0b80c01e02df63dd831001ff15e744764bd0af8ee705d20c61f45ec7b148234c88a3af51ceb6092ae267eba4fa8ad200270ed0c98ea68484a0325acb02db85, 0x5ce0c41baac06e00005bec82a039ff10920c8b90c1013600c573aac06e1e80000b7df054074177d8031f741601e03609bfd7bb062003fe1f43d8bd97a2bc521d11d915eba63b9c17487e86311a64451d7a8e75b04959fae2, 0x3b42bdd21fa18c469911476aabd44e0c91ced4a3aad824a4019fae26581e89690106e9004b037000ff53cbe3156d991615825a0020c3dd800ff4800ad0f4569b30374722ac60a720f400005bec82a039ff10920c404d8213, 0x3ed12c7b17b2f4578a41d92bac81a89a23832d57987a000fb20b00d82afb80600b7de3d8af14837862dd23203b216c00415016fbc073ec019059f741701e03609bfd7bb061ff4001f43d8bd97a2bc5202d9bc20c62dbb9d9, 0x360ba03d000830f75f3c007cc4002dbe34fa8e5a59bb1ba8e03d0007fc404c22400b60020b3ef01a02e0bbec019055f744b2bc5207d0373ec4642d87a748de4c603700003609bec82efbe0b00f016fb80700c82a464629f7, 0xfb5fec187ea251fb3f712800006c16830fb20abee01603df7be77baff40700c827001ff107896ba4801251ec5ecbd15e290c887a9336bed448990a31e9c92537a3b42cd9dafa3ac730559581c6df97987a3a82b51c901, 0x12c8e10eb323106d8331ce0b8e09562ad5827a0193d558c1fc2e0007fb000558ad4723e8003ef830f75fec1382e02e0b00d7d9054074007fc424838f618a0dc639195aa4956f44b2bc404d79b07682b509ae706213d560f5, 0x7dd0540700c01f061eebfd82705c05bec82c035efc007ccffa0ca021ec3141b8c7232b5492ade2007f0bd9f66be44d250942129c97d09c3f6769bdc7520ed448544b2bc3d5401ea3de451409b1204f887d3b43048e46e8da, 0x6e31c629195ab12d7490024ab78931f63f85ecbd15e29041c3d1a134e264a3b20658be9af9da13844e3aa72494bcc2e066368404d7a8148eed0f79e72b0311a585c001061eebfe80044d250944e88e48a096480198003ef, 0x7baff60bbec01b04c063ef82c03c0580e82afb87b0c506e31c8cad524ab78fe1fb8965ecbd15e290170ec9de1605759033b5f4688554756f6bccc705c000f7a0bbec01a03806416016fbc07bee826f760c4007beff9fe8f6, 0x7baf9dfec007fc40089a4a4e449884c4b2f4758ac3663d4a00809b01882b509ae706213d5603100105806c15018fb007bef016fba09bfd7bb0622117b20ed44c79bd1ec578a43226f44b0ed320130b549287a5bc1e800418, 0x31c63c6387a132be859b7b8ea381849a1212429af8f62bc521902d524a44c802de6589284a0317686bcc1280472198f51141ba3684b366470875991432e4620dd9b639c9ad2ab820ec58d0b83100105806bec82a039ef418, 0x31e171a787a34226584831258b60929262264017133f4e4928eb1cc2b0d98f52802023105688109cdf0188007d803209bef82f0580680b01efba0a80e7bb062003fd7cef99ff419897108bd90706e7f1a89bd2f47ec2e34f, 0x2267a9390c43ac198003fd7baf79ef9cc3a49e82e0007fb000968ad1f48e5172722b4305b304e000fbe0b00e82e03407c157dd04c0600b7d8f7a0c3e77baff5ff40020e0dc639fc3f710a258f62f65e8af1486bed44de90a, 0x24c44d392811564551d07f48428d0f2410c61fc002210be2e83d2410fe0010aa1f1461e80000f7bcf7e0b41701a039ff3dd83112cfd9002f4138809b424c7f02da470b8dc8898668f8d98330007bcf760c4007fcf9dfe926, 0x88512c7b17b2f4578838313ec3188d2fa612b604e0b324a498802e267e138da1010cc734eb8ad4268a43fb7230820522366336674c347c128201120464f02acac22c06200110c144ec9ec3a046448250003de7bb061febdf, 0xec052cb40621fc0041601b05c063ef826039f700f0170562144b2f65e81b9fb3f80c4ef0b05f4270598e08eadecc72f36a46f41880082c0380680b01905df63ee01efbe09c187cd001ff3dd7bef7a0a3fd06e31cfe1fb, 0x86e10e1242694cc80d51ab71ec8e4c8f865ad4a358c40005d625af41820022e43a86f24a2eb786f72305580088108189c5b8430ea1bc1c83507591c628e91ce5337871ebd07a4729371fdd807f66eea97337c0cc138408aa, 0x8b70861d4370871b235c5d0cd276533228febca2b38f65b264330008b708210c400ccbd239b236446ac3300086f0ea3645d7682aa2042062716e10c7f8f71083fb225eaead9bae68c519c3304e71edf04086600025610c3a, 0xcc000334218810ea1bab4087005d141c84cddcd51ab83d1fdbc3135e926e39b2323a4dc6207f0011015a043803081898951542ae3949b0cc198002b488108060c01086c4c4a8aa8b7170620660cc00200c4056908189895, 0x8e7005e2c1f8e410dd2c468d0475a7323849098a507f898bda35c5d6421fc001ab0ccad1d291d802c4c4ac996584d9e445d84527c3f80056810e1bc3a8810843307f8e507e128c15e8d3a39c1c84cde22ec2274d27c8eb23, 0x83adea314748cd29989bb58e0255c78818fab991045f3286452f2640841980040981488a1a13221e848408000ccad23907f889171d2c1d6f4dee3a07f001094332b46a11ce3507f8350759187f000ad2128666a11a8bc975, 0x80517e300424e49e6158480b91351012e21e311232638ae1700041823e3100040981488a3ea203226522fa5e4c810821000826fbc078b31540020b3ef01e5803f80008702605222802ad03307f768e922245c84116dd2c1a, 0x182198f13b40fe10c7d38f86f11a23bb574916e42af45e45e63541c6a51ad96c2966cb54528fa000254331e2802ed021c99102109d547e1eb16c9b3a465b0921bba21f40019b3338e03d40043a888e906d00081302911223, 0xf7c810fa000f98560ac000198f140176810e04c0a444c4c608fa84d18a2b2f28ff1ba2149a8431c0213aa6671fa1a08121ed2d0e1148f86506226308400057483436450004428022942103110254da584200100589895, 0x84000331e20864560f420258e91d143722a002134247e27899012c000198f1401768170211141be454000663c5005da0437543d6148ac61eb7a121140011fa3c40981488911c3421e8490e0ac48d0bc3227a3263e9208ac, 0x8508c331e2802ec02e3a78c70822d8f58522b1892e21be368000660fe2a8f1043802ed02e0da0851763a1aa8445257b41c22b0822d91464515a38320084001d23a286e454000663c410c8ac5b7490de203a208509a0f377, 0x7400110bfd098130003fd3a6368003fd7ce3703300008702605222802198f104284718e1d907760171d38da7450de23bb56f2451892f23542545614666c4d996c2a932859a642d42e8487904200107a0fc206f245000043, 0x81961143001065ee133000ff5f3a0725a0010333a22a0011121615d25c3346387d0e22f402154b657b48e179075af0da4bc99215c3549c9206e0fb466368003dd7bc5b46e00087718c6d4a4098e615e03a1b40011083a, 0x91d23c5e4536bc51c004019602b04a85c87718e1f4388bd0f421c0981488a05946288c858c1aa844525c94991031f4e518342c8821686615c6510ba121b445496a081b64cd6caf63842f20e9436bc0e9cc305856371270da, 0x6f66a8a4b2f8552650b34d85a85d090f22b0002008429601721f42387a10dd394788916dd1c4776ac49998ac28e00021c2380210a5805c74f1621dc63871179d143788eed589095158cce3713626e369ab2f283d1e9c92d9, 0x7baff4c6404318001eebfd7f900cc600040cf6cae80028f0960f9e287718e1f4230850f421c3788d11ddaaf228c560ad15c26c4dc6d0da0002561dc6365ee4a4c95c0006a8d5b216f72a0ad00012b026052228031122dc36, 0x87a10e04c0a44502c560da7470ea224a869cf08a31441e820590c7d3946a90b15c0cc2b89b91525a8206d9335b270a470bc2ba50daf03a8a6660c640760b0206e01033a84408000402d64ce800319018c6000319014cc000, 0x1b80e9828100010ee31b984bc0e8262bc286000084010852c02e43e8470f421c0981488911c02746e6a223c210320250c7d42c88216c9715c650c8a125169ac31a495184846d00028f094f14010852c02e46387d08e1c45e, 0x8ae7d1458db000f78a10da00051e12c1f3c5004214b00b90ee31c3e8470e22f43d0870260522212a0406d43788d11dda9585e4c18a314491e569c94991022f23e9ca6bce750b22083b25c571917a24b46d94385619d272bc, 0x6426a86dc7c408c52400673e6d79c2aa955698c9f07285caeddc1980fc040002210fc1f8002210e41c80040981488a3e9ca440650c88db4bc9ae171f157c7d145a5859036c002228050ae401f349cd79c2ca41b499137435, 0xe40011147d44064511c028567ce26ca40c89921ac574909249e87e0001700804287117821c01102c4d77c1f8411f1e4c800e4000214388bd0f421c018470fa31cb028f07e12810624bc22b4477470ea22455950d39e10f4, 0x629026052228fa880ca19143845d3594300010e0087e9582558fcab8baec4968008032b19e0f4848ec61f45476107e12af262637c3f000813029112238041ca3e9ca440650c8a1c0fc97935c2f85caf8fa2765161e431a8c, 0x15918999c7065eb621544991d23d0b23385b2bd0b8720011b1bc45d2b40023fc5b8384b1ae8ab2b000096bc284cde22e9aa8450c9bbaf483e51c0043a888f149680002010a1c45e87b0043912d629264a1a4a5df12439000, 0x74d2a1921495e709a1432c5be254210000870042145e8700403943788eed5a1b5d84b1ba0e3b00b8ccdd3c2915921c0800002010a1c45e87a10e04c0a4450043912d7a6170a3c208b6bd1898c18ff096510956cc561d395a, 0x76b29a23437850fec214388d4e95911e208400008427086ed65344788d0ddfdc54802d44a507f2883e1bd47587b179d34a86485257984262922577b4b932108004462941fe3a94402115223c27086ed6534376f50f47c3fb, 0x7f715021c0186f11a23bb594c10a11c630e517a5805c15878999c2965e255713108da10800043021151fdc278510de2344776a1083943d847005d34928aa571880ac00118e533228e4789d337a8ab19e4f07200004213843, 0x9245720fc018aac406fae28130291142a4406510e12b42d0ee14b28628ec511c498f83c8a19914ae85e2ca5e19c1e617a6d8f22b00043b8c708c2101085109e2a043802c8a1eba38751122a95c6eec422b07200004214427]
private def sub_c_0_1 : List Nat := [0x8aae964f91d64650c0041f840ddc9680082602c078e01c0002324557462b0000420210a213bfb8a810e00c230e51c8f141f84ae8e4943a8aa571880df158bfd789790e40023181085109e2a42308410c394727470e9fd9e2, 0x7fa5c0b80007ba2f4ce8007ba7acc60003c51c97b8df1c0be639c382f31a8ad4448aad3a2a3fb5ec5287c3232b80018c3856c65600000c01d05406c17826318fd46c38270d7a34e18e51c004738705d4bcc6a644d3cf143a, 0x3611e18b242148570003de3da6c0003c68a099d3443534e0020084302115021428621158393fb84e50c702f52891b2223778e4ec42e47b28ebbe04c0a4450ad8a2e28e0cb0ac13e904571af2203186763eb174585c0ae000, 0x7f7005884561c04b46f95c2861fd7a95c0001ca008108a8fee13c2808450d778438130291122362127e2b0e05ea5123d8f88d851e224a86ef1c9d8b240b91d0ae47c8fa7286da16440e48ca19e4bd0bd3b0794da69dc2b1b, 0x8e526dbbaf38ac204000430840422a3fb0e509e14143362512364a88891eca38f83642b24f95c12b005d8b248e8525c92f36ae2062b0db1020005507f5ea6c8002f58d0d461d3a36a526cd88000860422a0421581ca14427, 0x1eec846d8000e41080842884efee2a0431585704a8818cd17a200df1b6e8e223926f3264f132f74b1c08eb2c91a51840800850fee2a472936de579c448b8511a90db00010c084540842b03942884efeca19b12891b222081, 0x84c04213c286411c86dc4890b298963fb8a91786fc4c2871a48eaf629451191c8a5bebed8a4892860020e4238bd102263a51541fda8af62f250c000108a8fee144271024b21204384cc8239492084255c732c93225400149, 0x8a8108a3c9f80236d7892c813029112238f91f4e5216440650cf25e85e1313b2ab0f21cd36b1634e2918da428f01cc000958020422a04310309213427850c82390db08451d78b14912570004228aade0a380012a10c40c24, 0x8d4b78702f5850c823907e0b8cb200c541b6108a3af125924a42c0981488a1d0738565609f4825f2d791018c33b1f58ba2c2e01cc004a80e4041fd94312b09c40c260870922415c5c51a96f0e05ea3e2143208e41f82e32c, 0x8792097cb5e3628824019d89e6da3e8c44729c42419a3841700020278e708003df334668003fe17c6d800409814889e3482318880d88008309b13811f31800190b789505c000072020feca189584e20613043849120ae2e2, 0x4a86c40041959e6680014581a560003fd800ffe061450008842b056000f9ca287300050c4a81084e20613043849120ae2e28421ce354286411c83f05c658108b84018a836ca3af17f64b249485813029112238050acac13e, 0x21151fdc278501083908184909896485890c82394921b6254a19475e25703f2e25bccb2350e05ea5102e47c8fa729101940e66792f42f0987c53b2aa0f215936a596de69cac03537c669649bf362040003fe7bcf7cb716f, 0x4ea9343906449113615a810fc9ecb22174963389028b0b8001108440fc000210630e400121a224460403cc4d89c1914124924217000212438284260000841202180006b009110420010511283500100604c0a81688911843, 0x8140d43b0350005723e9914406680022108a570001434441de0514300088d0d92c13c84910122286001f989e7e8fdc4f000084238960000841e04a8008fa88911a75502192158c489a98c40800814889118104868582605c, 0x25c2d53d2783d091d4501d34e0020c3ec82e0740e8000208b5391a74b86052e9bf4362d44f26334e00228bf74446fa052632586b10ca1f9308685a0d089a6fc002210c06f8002384fe8001aa8144488d0d8491da8ecd3800, 0x4ba604b22544ea10cd380028669d2794300050e28bf70208b4cd1a74450281a9c24b89e0c0a5d37e69c000423847080041411c89c310610ec1dd459c200050e28bf733469c082234364b07689e8148491da204c70ac24c4e, 0x1059f78230460020c3ec82e0780f0000841ec3d8007fcf7c3d87b00033868a3b37e001febe73726e40014349e04116a382b91f4e52234368811d92c149029091a70c82ed4624924269c0012c81493c0844d4f69083cc98, 0x3ac00239c668e90ee0dbf27e311a3411d5ea529920f78d64da3bb64848758001b939d0e4e99d40005723ea2042c25ce980039d08e20c382ea5e5cfc37874d98e700039cfca0daee39c001cf43f86f11dcfc3e620ec6321ce, 0x129df83f23ac75e11b9f87510210ba13d71ca103a067f09cf68005bd09d893133d6002123108aaed5e19d7000fc9884718c8758eb0007e4fc21d9d6838fed87bb483e758004738cd1d21dbf17e0759d2c3a6f719ca52f5, 0x1b89793324903c4f53aa4848810cd6a640470d5171d489329df83f28367b4e9c8e3deab23249b95a14179c2484c7c411800402cb8f88003dec75ba4213de0021dc7473edda1d1ef00129df81ed87d151cfbb488107d899ed, 0x3bab24ee800402f11038007cd000dd20400010901a030008b50b9f54060020a08e44e1883084608e9f4fa8002581dd1187b00069d5f1430208b51c15c8fa6e4e519a44686d1023b37e1ec960a44ec93a0521285e1905dc98, 0x4929209eaab00088911a034621ca1a9634aa10d2b27e4ea3f04a87948296d3b1519303705da3b40877503c4939d0e44b9ce00129cf6bf07e506e328973e27be134649372b579a070009393b16844502c7a42476a81dcf050, 0x55eaf01d8875d4b04db42168e0ec002015c6b0400202600af0004137dc04809000830fb20b01702e001eebfd35c6b8002217fa0cc19800830ff481ab40009f52401955a0020c3ec82a0640c80044488c9123b37e9d8320bb, 0x58c000d3abe8868889122044608d18a044aa9d13ea7c30205d00064176935202614608f0874981b80481dac21e9091daae968c6d81d80010eb056100044488d5e2a8108b04002015c2af0002025c021c0022244711c6fc45, 0xfc889101ce462aad56c5744680c21a044ac6047e1644829d44a87951496ca8c981b877503c4958d0e56380034eaf8119c28148483f222244880e72234068c4cf097886ad0199ae0768ecdfa7685e1905da664ca9f93e995, 0x44073955a035680ccd72040769553a27d4f8605000ae1769351823c21c372472c959eb81f83f1836b2974c23838ead70800956c71749465c00022b3f288edcd678001e9091daae98acfc9b9ac900008ce121234e4895f40a, 0x94e7b5f83f17e506c4b9ef8e51924dcad5e708dcfbb4916b840044387225d638001a22ed3b2c600008d189a757c70901c0a4248883f12244073955aad8aeb1d2acaf58cb861c9ce000b18d382346270a052120fcaf911122, 0x709da5907940ab9a5506c594001013675cc001111a74464b10912244085c3f1ce0468c55f2554e89f2578174010bc320bb4809851823c35b2606e26433c6b21cacf5680ccd703b91cb257041b8caba4f8c265c600163c49, 0x91cb9d612e855ced4423469546c1b33d3936ba8002025faba0002cf44488c392417e106d652e991cb9d614705d0ba98e9a9352001013405d400100b415d0001ff3df1b0b9c0041b7e2fc11122384707212426756aee482ca, 0x578b983630000088911ac15faab975038848bbd608008ad11c6fc4525abfe374855c51c17e80088f15a0f12d25a000a31751e912d77ac188e37d7fc1e25ab040020267abbc0027659e6a655aea28c3d18e1a900088911ae9, 0x8c51d23347363e3de35ca826ccfe0fc255e8fee143a665911a12477578001f94655786c0002224461c93b2670f26a44bac17e506d573005d2b9d612e876a211a34aa40a6c1b33059366a4002027acc14002224461e612038, 0x4aab8e5798102e1c92b10e48264d1e1a985e990cf1ac59e910092c1956b28a30f46386a40023c5d4ba541c8e36cb09a33b559400167c1b59519574caa91c814d84705791924dac1582001013025820020dbf27e2fc18ec3b, 0x246d9f92fd0760011e222446b087a42476aba5a322636ca214187936c00110bfe8288551488d17c898eda2600008d189a70fcb18d4a3b3520003f1a70468c5632301b92615f2224464b109122440b84d703356885ce7204, 0x5940022044c134b056fade26cb28004243aec3e2a2c1000889118720c891d1300034e1ee0507e0468c5632301b92611d9a985c2b8e72224244891022342eafa21ab40666b90203b4aa8f03918102e95887241326990d6244, 0x25ab8c7a4248e0b8a374278b6d39718005c71c8a39708baba18b2055c6001013155d000171c448b6e3d901aa5c6001c7428626e8a11ae3000b2a0f41f8411b4ebadf9144da5332f3ae002123b53aee8a2a1d7000b28f5ac1, 0x34e1ee0507e39c8890912244088d0b823462af8d4ac615d0b91da309303701dc4995e95421a04032959148fc44c9d52087929c5453b264488678092e38ca6c17530076a0ec00201722c00004268c51c5750003af15a238df, 0x6e10de233be6040015f30260a7e1cd3636305198a47f84b1b98d302000af967cab5c0c7156946604c14fc3148ff0963731e5c0001a9b658a911236314001065d4305000819d4b02000f7854aad000ab4392494fc438d4800, 0x1065d631f000809b5317000c659bc3b834ead8b000848ed63849d5d2d1956b6366ec540007b8148891187285e48924921510af9703148c0ab564ae00003d2123b560ab9898314000b82303025c0001814238390998c363, 0x4f70bc392492429849ea4435a990cf19c5109fa05abe5680ccd72e07e0fc5f941b62acbd56ae9559098281f13e2001972e663e0e2132bb65e00222b466c6c5a31c2163ec5c9ab1f0010de233cd6c6c5a3546362ec7c9ab2e, 0x87d0d834000404db58f8007fc7b0f60004421a03400008413c2780044488e05c2484cadc280389552c90283800106df93f17e0cb98aae663ecbc1c426852add7000008413426800800134268000f7029111224401f9119a9, 0x6324d63531726a0020cb805c000100b933d8001112230e41f93dc2f51102df83f1836b823f0386950de233b579a1a15bc62918dfc3400088d0ddf8a224461ca17a8809e140344aa966815f49ec63e5264d979944deda5b69, 0x27a10d30a88488955419ad3392bd3219e3e2b1e3004d0d015612426604c623f03b000af82a8f476ad282a8000f7029111224401f9119a94f70bd3219e24302d5f3028fcc62311466950dcf6135870155a5ab88c6154002e0, 0x5c28112a9812c69589a84939c0013e27985e4d40022244615617c300929593f1810e49552410d0d0000214330aa000d387b8148890912244088d0b823462af8e707e0766a51d9bf5569ec5224e0e50be4c0dc4929f8908fc, 0x7a4da6129f1000909209ec5de6958e0975fa7c59e1365bd120d28008e51919dadf26c7c40020167c7b0003e62084100022244610d0210d5c30b93927a8561c8322764c4900d60264c8098003ee82a0981300044488d18c57, 0x8be9e58b8008dd0963fae163c4118100085f0b97090434afc1f92e084b1b977b3f8e06940047f84b1ba43b1e12ebbc0041b7e0ae20fc206caf521bae000106df92fb5ef2395c00034a3d1da9f16ccf4e4d9a50011161d444, 0x1180011122365cc695eb63118dc572c20118001013015ca001729c040a700002025cab94002b85fab097d8f4584001112238ff0963730215cc5c26c43634411b1b2e57adc4464205c8c08002025c8b9000201660cb800460, 0x88911a3104c9551ccaf30205d2b10e092b19184981b88992099326a6953926433c6b12201260423170acf5c0410e02c25f6bde4708c0005187a31c5840020f41f840dd4e000015cc5c26c43208b0a0f46d38107c46136, 0x48c09800281474334340002b91f51003b0002e0080a104679d3c264334098000104f699ccb82300050cd3abe0468c43dc0a42e849111224468801da380d07381308c4aa6040ba5621c125631354601ca4c24133914122017, 0x4c98c508101189e13219a1180000b8ce49e099318a10468fe17c0a06a4b12e28b0d033490a141180012ea8c0d01a0004167de088340000202e01303b4f06f85a9e74468813d92c25d02824a3a0d033615a750e48994501d, 0x814871112232870be26c2b0f2a30f428b34e4823ea48118001000cc5028e41aa2280488c241a700088911a632869ca15c4d0c89e9461a512a50c000423b6694002224471f4e519a4bd0ad3b064492a309094300005c6724f, 0xd03350a219474484c0ae52c294ccb91143e05c0044d48c4917280008469c4740a44486c670b54c6278d38008a2fdd11a2237d0281a8774b898d459ac43f2610d0b489a1a06692442869c0001719c93c1326313c284461c2, 0x4f608ccb8a043e9b618ae50003345d28c6020000840a2588510c88c4a665cd3a1f5ca0010a23a22269c000fc29e8fc4600044328c3e000442ff5f387c0d00000b88c4368c51115c0210281a92c3841dd2e27837c69d31a8b, 0xeec0972980434cb8a7a7035a53538a5b1a0cbc002164450283b9c22580d53c22d2b8334770a0508a151521e220cb800010602a1181000084119808004450283b9c202e6010d1be0f89dd31810298fde28a385ca33580c4d, 0x4f05711f28447e9909094c4e29c0cab3a000ff9ef9b46640000b86b42c8881ac0a0ee70972b024f05714218065e8fd3214c4e0cc538a8532acbc0040a258868908d043c9383d3306620020c10b6600000b86b42c88a05035, 0x84b1b98f34700106d612c2000f75ef1ee68a001ff3df3a2d04004167de090120007cd0006e8dd000f99f39a0340001febe72e4d000014e4a6cf59821f67c000cb2532a2cf4000170d68591140a258cbd0a1c25ca0d43bb02, 0x6ae001f39d53aa0010330e61c001ef09369a001a5b4d696001a6c1e83f081b8b4d000bf57d9468365d47a3705bd0de2db6969a0023fc259451ee3744b884dc58d4448b92b9b335f86ed2c003f25fabf4002cf380b097dc7f, 0x8e11317136d001159f94476cedc1a6b6a000fca238df1c0e6a11c1c614d9c00443568d1d7eb4b69ad65b3ca289721d7e3b58aad99a58005fabecba8f45feb7a2045b6d2d9c0041f8411e9ce3fb61c820eab576b20020cbae, 0x4ee6010d3404e2984a61a029e97916a5313e3759826043e091a0a5b68ad2db9c2c696001b536f83d07e1039c6e309da6b1e6b2dcc0036d5f65d47a2ff5bd1309b2df6de0023736d8ac37e442e28e0db40044b8dd28a43afc, 0x819c638c000dc5ce4287300020f41f840dc5c98007baf78cd99b000f7def1f03e00012725b3206053322d04827d30391000681c0270704001f340033ee0000330248939bf0004f6919983780001ad0b222814c093c15c, 0x33e6a00004233e67c0041928af61ed08233f03607c10347044cf800824fa8d18007cd0010119f35a2383ea1010c6a16919f000f9a0020233e6b44707d41c208d1ad11040002103e07c001c9868731095582f00b50a1c639e, 0x10656dad10008196e20e00005c35a16445028e12e506a1dd812785690a49632f4325714223e6648508822a6746019f34b4ee1a1a0443858978a627013e8b4c0a5b24887ccdb9373d16cd447f84ac68d4000560bc01f071, 0x1094342220b47996e1e6000805672dc00005c35a164440d605077384b95812782b8a1197a3e6644b10a1104546a2473671ba8b614a196746019f34b2429de2da0e5aab447a42476a1c4bead2734ac828adb000819de2d2, 0x3cce7213ad55a23d1da97d6ca6a0002dc41d09dcf00002e1ad0b2228144b197a1406a7083bae5432c093c15c5088f999110454ce8c033e696484d40dd45a6052d92448c53d3bb40726b6dcc1e65b8e3214398000819e02dc, 0x832eb56d800405065f23e07b0f690520a00005c35a164450289632f4280d4e10775ca865812782b8a111f3322208a99d18067cd2c90a776810a55a1a81bb23916b6729e6053825b7004910fa4673066d2f42c872d656db9e, 0x85109c3436f555159f94470b4dddd600002e1ad0b22206b0283bb3a70470972b024f05714232f47ccc8344200e2af61447f60cbae1242695cea1d48005aafc86f8e090ab62354635e8c29fdba8000cc90519f5b671dcc000, 0x82cfb9f7c1782602e0abec3f67f063ba65ee784af89815e3159034f20c2bc0000f82f04da4aec192bb00000d82f04da42eb18eeb8004278a888a053675aadbc7a42476a375693078eeb4441ca2116ac9d6800832c1d83800, 0x6de42247106000b71fdb9e95c2bd7647b2100013b9063cce70830004eefedd648e75b2b857aec8f64180041501603209c1701f059f7bee01afb0073ae3867108418d5d8580bb0af6b67d8fb8c577cba4de0af00003c0680e, 0x6049e0ae28465e8f99915f84f16dce15f00005c35a16445028e10350eec0972a782b8a1197a3e6744b10a110454d00c021a4eecc90cb3e696df90f9a8704dcc6ea2d29e9c1cc48e6d4485bc3a920d079acb1e2be0010b106, 0x61a57c000170d6859110358141dd9d38230070972b024f04b197a144325714223e6644411533e696df90f9216f09dd0d340350da9b9c8e2be78a0f9e620c5822e3fb73a41800206618580000170d6859110358141dce12e5, 0x6b4c3000206782c2c0006b31a580d417d15f2b8f097615438234b0661308cf080083906a0eb063c2381042dd3c20020cadd5ba0010332b3c20020cb0b3500020f4208f45da0e3ba86eef5c443b31a000afb0e4105d800419, 0x8a8ce80b86b42c88a0512c65e8501a877384b95812782b8a111f1104546010cb3e664d2c90b784eedf90fb913e041a432662989c04f990434ab5c10686811122e30b41057c550e074d26ce7b0c568af5d483e33e73c00201, 0xd68591121a8147081a877604b953c12c65e8510c95c5088f999110454ce99f34b242de13bb7e43ee44f810655ae083420d2107fd052d30e2420002025a6b4c00206402f6decbe17ca8350680041467ce39c70010a213bfb, 0x8140d43b9c25cac093c15c508cbd1f33a3004b10cb3e428cc88822a696485bc2776fc87dc89f020d2193314c4e071ce7c2884e6412999b434ab5c10686804204597d57b0a61630b64cb562b1080003d1dab656160000b980, 0x852a9c3400008412c258007fc12c2580067405c35a164450289632f4280d43b9c25cac093c15c5088f88822a3008659f332696485bc2776fc87dc89f020d2193314c4e027d0d2ad7f64223d15f61c8208400002e1ad0b222, 0x43c9c49090600005cc006b42c8883440a06a868961c20eeb95812782b89dd4232f47c8510cb322208a99d33e696485bc37e43ee09c89f020cab643266298640cda704a627cf0bfb84f0a0e79c72105d9c608b50f1e95e84b, 0x45a418840ed2be8e05da770f63460524e0fc57c0022d0d63b51c15f4ee90c688a44c457c001652c49ed33a6432057c0023b4348883f220470278840000d005cc006b29e90d101652c48893c40a06a868960774e02ecd6b78, 0x39e531321e10010281ab022fa000340173001acaf8ce4ee2e0b12782fa73c5090644494e05035434cc096270176918d6a1e4e2484af80042c880509cf0005893c1800d6990a62204448685da7b4ce640be8000d005cc006b, 0x39466911a4e2c44b0dfc0a4241e5460725169209010600005caf9e10ab028be87b2be00035a224468809614c42e848a796235215617c300929f83927d4904342a8002ca5893216200057c340170d63393b8b82c45f511220, 0x89a1ca17a7a0b80013fa4a02e1a0000170d057c830ce04c98c5094c2104b0e12234c8b940b80020c1a06715f04c98c508170d70290e22228688e17c4d0f2a303928b490480840002be040340173001ad1690820c3b51c15c, 0x2be0004616749209c0012e02088cae2500304f528a1e49209cb3a52030001f741504e09c003ec82c0600c0007baf78e810800010883106000f9a0007d20c000210761020000840a44488c2185c8fa2044a8790d031131a8b, 0x4447093c22c0f66f931823168868a924a42b0c63c12e2108fc8bc432c4785438e9276b6d72bfb2fe4a585bf16665fc003574104a48a929000f98949290008199cae5000805caa87000809ca1e1000f9cc5162000f99f3974, 0x462d10ac31102868a926f4a057c8410683d07e1017f2c5201ce1e172709c20bc657a588002067a07840042083f07a3c12e0205713c1be886588f0a871d24ed6dae557a104b100084107e0f12c43c3340b8104465712815f, 0x3b30c8e198e618bd44c8c66f2d44fe0990010580780d01603806417827108bd8c91ced44fb1fa18ce3d8993e304d558600083047c6587542c32c0036f6cebf64017f0004b10f0cd02e88cae24a444708082784581ecdf263, 0x234c8cd0b2671e4f8c13463040020b00d01f04e0bbec01cfbc0600b7dd1087b17b2bc52058af51382cc64b513f4469bd9de6446859330c138001f6416016fbc074157dc0320980f01b05e210f62f6578a41bc37a62d90326, 0x4944584caf338270cc709c31e4288e22c8843d8bd94816632473b245aac3cef0d717a609bd35f79a684b53264a2414db94214e245928c9000f7a0c235452508ab91e4c45080041601a03a0bbec01802df744b1ec520fb1fa, 0x18eb55878d717ad7cb525135e414dbbaa2a639cd0b897064f8738007dcfb20b00d01e02df7bfe1ec578a432064c768a10a7122c94738007d905a0c3fd82b05c0780d826039f7bde7ba03005bee800ffa439252f512d7e0f1, 0x1b05caf1482a64f9bab763f655c0041601a03deec422f60c5af8bd238001f7bec82c03a0c3fd82a03c06c17826f79eebfe80003005bee90e494bd44b5f83c525116132bcce09c331c270c790a4591087b17b2bc521d21fc, 0x7dd001ff3dd7cc0360bc137ce81a439252f512d7e0f14944584caf338270cc709c31e429160cb2543d8af1481ce764ef3206666862c11c2d454caba51760e24dd1af17a9418317418e93dc91b8314cac638007dd059f780e, 0x1ec578a4182644768d0b202d40020b00d01cfb20b80c01e02df791a3f47d87b15e1ce764ed18266ced0a991c000fb20b00d016fb80700c7de3d8af148640cccd0953644f4cef0e7000885f6416830ff60a80f01cfbc0600b, 0x82efb1eebfe800f99f380b01c031f7c8724b12cbd2fc1e28b125116196265799c13866384e10a31e324639f63f43188d2d917a471a345a35e944b9a503769dd2795b2d4764ef3d31320020b00d7d905c07bef01802df711a, 0x66c6845332671e55c481994ca7453d26630ad19aa9bd138001f7bec82d05c05bee7ba0300700d82b001ff1f62f512db311a1ec578a432066639de998b14cd18e6ba34f2704e19af626270004167fb0611080d01f055f7413, 0x2347d8718c816426e2144b1ec5ecbd15e29041d911a164076a3b2f537a428c7b4f6484246380001d05806bec82eff60c3ef018fb9eec007fcf7c0780b82a468fb12588512c7b17b2f4578a41166cc3c5160bd13876483b22, 0x2bc44cf48bd666748e80a94f439c538d34809e56f30f3964a8c4a78490dd8ec11c0010620a2214588e509a290903e513a1a11a39c003df4742fc54275150001ee8bd14c9c86480082c03609c17018fbc0580f7dc03a0abec, 0x46018024a27238001ff0be14ea28810007d905806bef01603110c147baf79ef9d91ec5788e2724947402f961666e9d122254342386b8d94288e88105f000fb20b00d016fbc0600e7bef75ef3fe7fb062003e77cc778ec8f6, 0x826ff60c0c9458578a41d91ecc804c44b2f434c8e0e65bebf07895b000fb0064167de03609bee016ff9f3bfd800f75ef4184430505f0a74e834c648a8458578a41d91ecc804c2de61e4a882a480be409239ee1803e53921a, 0x5f83c4b50007defb20b00d7ccf9dfec181ec578b08a51bcced1512a1bc001f7bec82c035febdd7fd0007b15e1a434d1c96114acedd81052c2001f7bec82c035ff0f62bcccdd39012c2001f600c82cfbdf700b800ff80700d, 0x826fbc0600b7d905407bdf7bcf7500bfd831001ff2214949c8851bd160778ecc421ec578600d64ec988da89374e128e633b760f5c890f13d42f15d2805140c82f1b714eabd098540a4fac2900082c034073fd83112cbd2df, 0x24c29999832000fbe0b41501efb20b80b7dd04c0680e7bf001febdd442ffa0c2014949c87309b232314851bd8963d8af0be1a6351402de61e6d0db9251e2e9dcc84a14e24523a8a5743e41921a5fcab8360320010580680e, 0x940020b3ef018fb20b80b826034073df7faf760c0e6232314ec8f62bc9c81928117e8e8690a65bcccc92832001059f780c01afb8073ec82705e0a80b01ef7a0c3dd4e46f4629191363982f9de76e7647b15e0a40c9148e7, 0x1ce0c8293663d2148004167de0320a80f7d905c05bee826034074187faf75ef201800ff87309b232314de9de3b23d8af05f06444cf49ee17accd3b0a8094409098e74721206b2147ae444e6a47064001ef3df7fc3646c0e7, 0x14c551d1aee650704e19098b11d459af50a4d18d7a3950029c489184801780041501efb0064167defb80580e01b04e0c4007faf74af1483b23d99009837a779dbc4b2f4325160a82b68e4e5a381bc5a8732de61e3c48285f, 0x7464242935f71217c8b3662ae1b0003dd4e4928aa05f00105a0bbfd83002df73dd018034074157d803df7c137fd0007b48724a264732d51c63205909b88512cbd97a2bc520fb11a1389c9250f16cc31cecb2066662cd09a2, 0x8008089f95414e744aaa394f49990c1411240d0242b10680020c3fd800ff9f3be62549e532905374665242786ec760498007ba03007bee017059f780d01d055f63fd830578a40f664062ce245834468492b3388512cbd97a, 0x2903d99018b389160d11a124accc7303417a4701923920a1b00041601a03e0c3fd7bcf75ff40022d108bdb5f71255c1a22c1ae2984809314e5552894220a0d0003fe7bcf74aa16d27e24c539550688d46b834000f75ff3df, 0x1928e45f0a74e80c8003ef7d905806bdd8303d8af09012629599ba7200240003ef7d905806bfd8303d8af33b76040c498007fb0616f30f206240004187fa03007bec82a02e0b00d82efbe09bee01cf760009b1643203615e, 0x7d8578a40f664062ce2458344495998c8137108bd86c0bed7c190522120c8004167de03e0a80c01705df600e01b04dfebdd831001ff1d906310a258f62f65e8af35237ad3cfb0c5232d7d798e61200c8b0ade61e49482b33, 0x20a6e8c4a484f0e0cec06c000fba0b3ef01af79febdd7fd000648a82bc521391d0398e0c290be14ea01301890a40020c3fd7cf001ef12a472414c4a4545439c520c04c41480041382f061eebfd01efb805c167de03407415, 0x82c035f7c1382e039fec187baf7900c007fc3205917a1922a1160f10a4458f706c472415098e70941206b0a9428865b73d71fe7352384a000fba0b3ef01b061febfe7bcf76003e77cc148f712a2bc5205f0a72049d1301d0, 0x16fbc0780d82e1784c8e32bcd74e218f064764ed3a48ea7f01a00082f04c074187baff4063ec82cfbdf700b01e0360a95e2903d9901a234262e439256661784c8e65aa3205909b8845ece245861e0c82535f06817c19000, 0xf9cdc03200045c94bf13c4c5007b3388e37e374455fe03c0000b5ab09e2dadb01c4e407800404dac0700082c0360980e82a031f780f01705e2597b2f42646403437870483c773b27dc193520160020b41301d055f700c, 0x1bee6a22c238386c89484a0008199a834000dbe2b3f288ee68193708480e5e32bb064001033cb064000962234447080815c4f005d1607b37c98c118b442b1e09710847e928bf91701f10e0e3fb8340c9831157e4789d380f, 0x4c608c5a2158622050d1524de940afc7825c4211f9066646550f16201e67419117072fc1f8bf28364a57dbfb84a41dd500f00057d112158f04b90d0102b89e0df31406812805afb2ee5e1828520720e40020156a14800447, 0xa507a0fc200d80387486c001065c086c0001282905e5f711c6fc455fe148001461e8c602f0007e0fc5f941b62cbee3800b0a40023fc258dcc68250007bef78da8390004b10c8cd02e88cae252494888e10104f08b03d9be, 0x462d10ac3125c8691fa501025493781804e864078ee85a8a80780002e4b11195c494888e10104f08b03d9be4c608c5a2158622050d1524de940afc782104192921919a3b807a3c2220e50f19c0d92021639306403c0004a, 0x2220e50f0a23388a83306c0d80003641e83ec6a138907e0fc58b3aa8c61b0003a76f9098480002b814a4042c0641b0000170204b11195c4a01ec4080f4b86052ea1919a03c0001725888cae24a444708082784581ecdf263, 0x16832a2680f0000410aa3b86265d378180001ec96223384040ae27837c98c0ba504589291108120c8fc118b42108690a92e86203d1d9974de060362514b809d2911132a878078008f04b8082232b89411624a3032bd29219, 0x1e5713f82320c1b0f096983e0c81900040cd883600084116db7ade2d23d2123b568c1840028c4ba590138004421d4118000841840c00002005c960813841ed11a222b8929162784a06f93180f29e970c094d4ba86466818, 0x20d09e142bd0820f8aea0d10a660190703fefa9f409313083038000404f904c000404f80498004421c0380007faf9e0c2214024a84693441e215618850004b111906690e703616983e22d58090001065df86c0004b111810, 0x504d150a8ca4583411d33247029035a4b4326051b0dd6d41848303212010613870554f19c98320004b11195c4444b90a81001e9fc11a6343e65d410ca1a08e9992381488b035a4b4326051b0dd4e606145a1424690215484, 0x64000962232b88889721502003d3f8234c687ccba821948b035a3868a290d642a4e692c6823a432cc8ca9812c89991b1081bada83083284b28a2580b739091dac548ee0c80042a02003c962232b89fc11a634444b90f997]
private def sub_c_0_2 : List Nat := [0x43c07c140007dd0541402800088c11a224870c50fa151483291c0705185905ba191200006801f4561c0004187d905c0f81f00004007a730304b11195c4fe08d45a6344492c9721f42a65d410ca4581ac138d006485123923, 0x4965950d8b84250ad4107e89c8e22689916a8813d12e44c5907d89b1360012e25d89e26c002211962640001025803d11a730c40c80005c01e0a0140000209cd2592c0300c911a434905713f823516241410284dc53cd6827, 0x2402c80014e2c88fc5900001f0291101089c938b421b04c2ed1d8a90000ca052224460403407e8fa6690b25e04d0bd16a764f61e53aa4d2c82a000032814889118101361a03f19a5049ac3c9ad4da270000320209ce05222, 0x1f029112234c71362706485e939461434008490e26f1425490d89c000040140328148891184313805c5442b1529da2687e4409492812e188604590954b85947ea460500011122025c05d3b07e4a488d3aa710e48985928a, 0xc899a52c603a8b3ce00f2164b0859af7592bbc5e8007be61459800372750792c294efc01c1ef8c926e56af3164001efbde1b22a00000f8148891181002e27054c4d4ec0ed102700929412912e4009d4b222648c4804e000, 0x3722fc590ad8863c9651d783d0817538e18aed45900018ab78f5c278b7101893c518a0020f46d64cb7c9b0c5001000568ad001159f90df1c0c623849d5b22fc004567e511c6f8e06003881a47093ab645f0003350bd11223, 0x5caa1c760c80011ba13c5b69831c0019a44488226c2f446191332161486e4590b317c31c569d41e4b0a53bf07e27be3249b95abce11c1c7562c80044318e3c86380059475e0f41f8411b57528771c3b1daae55be4d863800, 0x458859101b93946686744d45a8491d86485e2a5558a44924f490a444eb1e0591a03a699221c351e47b44e00044488d1044d0c89247e2341508585222c394938dc8bd17c2c919caf18e3216ac2476ad287a0b200107a0fc20, 0x4a6098a8a8c4d01c8130003940420542f4f688a3ea1637288cb218129ca313aa1c16b0b821a333a86c4791ed94e74e473f07e506ce01ef5ef1924dcad864bcc5e8004d89b6278b200003e052224460400bc2b1382655f0c4, 0x814c08118104fc64d0f26a4c226c4d8004d86b10fa6f24826c0001005009925832814889118431361a03f19a5049ac5907929c9341d80001f0291122302005c4e24a8fa728cd03b42c9785926c85e800fa44d4b26fc5ea17, 0x136001118680468884d89042a3291606b04e3400fa141200020c3ec82e0804d80044688a0526003097d39810602c09260234d8a004d9664322e51e89c04aa0d1e0d104a001f741504a0940026f43e3459823c13800111a22, 0xae78c658c9000809620cb00107cf147220d1122e0c973aaf60e9aa6f6324001e20aee74d441d124dc8648007be248490007391722d89c7e0fc59b3cd8422c8003a76670904e00025888c83427850af420a0d5ca7202ba0a, 0x40962232b88e1249064e626c5942519316c693480d81982b9e346c34e2906c000809668d300041939b9c0d878a0f9e30ae26155137196cdc8a9df4104cc690008b709e3746a8c7085a80cb0004b10f21420c9cc6486c, 0x756c4e2f0d8000f98ac8d30008880828232e87e3c12e4dc68213c281a6b94209c91a8104002015a8350004287f71500828232e9b8d04723c5249cea8788c725c70d284c690698d3001065dd8d3000819ec8d2001000828c9, 0x462414144d32e9b90f9a029e4ba3c02790807d0a21e4922806794e1752191c21a9309499906c858324208b23c507e128d81a6bc247b675aac1a120280004dc658c766e34e2f438960bd06980095e34d1b2cf0ccc3d8941c, 0x4969ccb18d90004b20506485ea206c0004324b20522246e858358d30004b2050950f2a0c6480044408e052770c41700022342c8809604c098001110644460ec0001005009925a730761708312c03088c12a69480888ae068, 0x16e2e91da286603780022f4324b021c0a0923252c8d31b09f0392611b234c000d94ec3640027c4b205c6cc9830097468a3c48452d359934e68ec5b0d90009640ba224a88c06c8d14ba1aca62201b20012f26b4db0bcc9a7c, 0x8149cc3d83502ecf87322d4a627d98260488599c8a5868a39c0008c3029c52d9f01cc0013c26447e3f129b3032087c71800077029809c21bc378001e88540a1259641bc4ad241654ac10d11a220c50286f000098170340d3, 0x447218f141f84a1cd1fb3e1e257d781e691c5803980045a94c6e89f66098122166722961a2b6a61ec4a0e3ab6271787880083e7895a40a0f645c908fc45a94c6eb3088687e41b3d4e21cd67b0f625071d5b138bc1cc00278, 0xea20f0f11e20020fc7a890fc1c1c3b8cced1853fb1e20001dc0a4e61ed3ba4f3ce5a21521a1762e91592c4328f9150e31cf0a6430731641cc0042a0770293987b4ee93cb421a1768a85d23e258865159e74f0ad01a817, 0x1ce1ce2a3fb84f0a07895f11860522a5813f0b221c8e2ec2aa3439d0e60015a42945a94c6e89f660981221666d496216443906701608f169ac699347284ce85884551e200078c268c51596ac1e83ee0df843d760ec62a0f1, 0x6029cc3da4f02e4b111a2d2ec230c08d74e08cce38910e222dc6102000ff848891000f75ef0d71ae0005546873a3780003b814c04964860510a86f27302e0d43da7749e79cb4278434ad05d8ba4568651f3322208a871b82, 0x784400ba231ae40d29b3043ed35c99051ba8cd151664c071c3888b6e2575069e510a24c4c1987d4fa106102000daa13c545bcdcc7a42476b1c241b9a8eeaf24d905000230c0a7046627c818004420f01e000850fed99028, 0xf60d4142773ce93cb412c4342e90a2191c6e085da3e6641ce433fb84f0a06f10261c821ab9e23aac788100007702980a7306a0a03da7749e5a10d0bb2582e90a21947c79c7190684e1cdc142857b219993fb1bc4081f278, 0x636448003fe7be5b88980084b07cf121a1af0293987b49e9dc1a8174b096d19c3191c87db9b6a906b09794238392add5bf0224001b39052122c8f141f60d08e0e3ab613178850007be3c08480015e0c48280007702980a73, 0x49e5a09621a1748510c8e37042ed1f3324f01cc834862044288947821287da69155b6e7038c5c8b6af4d5b727e21fdd3b49838408001e284ad222e39d6e50748a8004342c8f142522444cc0b484a71719839d43f06a0eb4d, 0x84f0a0e3abd0780f84595d41a214e41987d424c4c3e84180f00011569a0c57591283e4480004a22ad4e0d85e22a000891e2847071d5b5487045400112846ea9aa438224001d3b538364480003b814c053987b06a0a13b9e7, 0x500ee0512c60288c1e1c20b892c341644322dc5d23b42acc01e0000e60ee0512c446c04834860509cc1a87b4ee93cf39684f08685d8ba4288651f0e3664441c133e20439c7322a4a64b90f9904bcd15b1a5b22659930112, 0x7c1ce0521a25888c11a7749e5a01f0000780a11142f44610d3f2564f45a03f2300e60001e02807c88a17a235109c8218790fc9f92b24e2d00f8000d38148690a92c603260972230d09659823b19a9cd410622489241f000, 0xd69012481c10a0020c3ec82a0700e00066087c3d1904d49aca7898001028962194461cd3b87b0461a042a313009646828266087c3d1524d424c0040a25888c118680f63454133043e1e85226a10a000b40bb4621cc00028, 0x49a9e8398790fc9381f00007c0f01440a258c0511a19126214f38624f09cc0b89849ccc10f87a320998428008144b10c8d04c29643d4311300020512c43288d808284ee9f83d82310a9cd258684620604c24e1a09852c995, 0x5d435462c240e6001611c059e7b4eec8e5debdc8100049c5a0698f21cc2b971c655d46c1803b51cc0012716840e7747300087310c570d30006784ba6488715c791ed126001efbde2de2140003c0500f842a2285e88c21a7e, 0x3249b8a89ac4cc200002604de544d60801000001403c44488c21a7e4ea1e617a7a0fc938b424f4621cc1f08512a4b00b8ce57c8490ba3b242488c0a044828812c14e2a226537a33338048498d31cc3ca3c10215cb8df9465, 0x46a09370684d66403980007c0f01422285e88c960434fc9d53d0950f21f92716846293c398804403112f2861708490b9811f89612094b0429b81080082cfb8108210010bc1e22244610d3d07e4ea1e439a8249c2541f080, 0xf69cd2586229c9a86a8001270289622349c3143da5a4e65383126a1aa0020512c4469dcf38624f09cd9803543e9c0c81ad4cc3140040a25888c39a7710079c3124e1c69e10a21e6601e8498004ee93cb40800004b11187b, 0x22d0708b00084f16c9b3a270b1c8d532122c0023849d22a37c702d922a0023842460cfee139765b02aa349150011e8c69767f64080027547c34079000043028962230780a00c0624fc9a5351951cc0020512c44624c6a880, 0x2050a83da4f02e4188a91623045ca317757646434869000819c39190004b1119065aa45e37427104580ac118606460003fd7ce8860c20125423508889270b148c00008420841000832b588b8002044562b3f288e381d4176, 0x4661a48c10220a4248a916238b548bc6e84e5dc41ab2350580458690008196b91c0002ecf3a7855b239b9ab485910c8c0004e605cc0a330f693cafa771770a834aad91cdcc348000d24248286900041457bfb8f6bb082800, 0x3663980040a25888c4007b4e618862a1f42a290a92311aa000970ff492314000218144b111b0107c0f0140d51cc9cc0b8350f69c13ba4f10079d0d0bb1e4cc8caa6143c998f812424238d0fb8218a66c4ea53206604afa58, 0x25c9212481c2060010d40a258538a7a6143c8c5bf0a443e4540011310b028962233ce1893c27302e0d52da5886287cd62664c8cf8818000420a01e03e814c04348d54344b111b324fc79c310bb4f03c87324e204001eebde, 0x35824c0040a0f69dc5da4f4ea3c91f09319a53c8b116001065769160000860512c446c041f03c05021489a1a2069f8310bb4e63c81aa5b2060001f0850d20860512c446c041e0282069dc3d8234e692c3401822a9acd621f, 0x47ccf930a666fc6b10f89300040c82869043028962236020f81e0281269cd258180b8188342774fc45439a6b3e06b130a1f32a4b9202490381cc0021a20b0283d9c24ee79d3c1161267c1a2a8812600049a4e67ccc13321f, 0x4946045aa1747c04c0980082705c098130000a01e03e0430288312c60288c348d5434408398a842824d3ba7e0f608c882734961a00c1154909ae1512e33c6b0718210008055f8e3001028962141aa869119e70c42ed3c0e3, 0x43c9243d12e026001808210509dd3f07b2209cc0c24848e4b81f00025888d111be0c49ed3c273660de10f9904cc65851a754284841e0000420a20522244610d3f27512a1e52725b5141f93d0134b4a24b181300005d2922c, 0x59e701612f75d2b263fc6e84ccb01e00025888d113010420a13b87b0469cd258683d05910c83c0f491d0f01c49a34091a8a038000142770424b9982434ec344682314b253ca626b07800010813258c0511a224340f01f214, 0x65a3ae3a1aa612e4a200e3000805b6102000b559641e1c600213c286583540012c446188398830a2c144980040cc2039800442f74328650004164036307844a41c278501a5964268ac519748690003d2123145d2fc834800, 0x4449cd98c800cad8c71c7093ac51f83f166e1940042a25888cdf0624f088939b314342a071c567e511c6a92d1d6ea0b00e127440871800832f6081000404e407580025888d1121a150a9449c2384c35471c6e8b64d88100e, 0x200291052a440000085420241482d548a8d504608bf2048800085107a3fc1b7e4bca118eb356fc5919038d50862e350206001f8bf06f4c8e1090300119a39af41d600100b681c6001f30c21840009621e4466f831278, 0x9512294fb2386f19a39b432200023fc1b850fca0f2f2848014d591051c0100480884c6a9f891d3e50de1d4216f6a7e3902d52c45400009010015f8bf08dd09c9b1375280a8178cb6470ee3a4668e6c917a47283c44231110, 0x52601803000206474d53f135706df94283e50e9bdc7286f1fe0f2f284c441488020060114e82a53ea701482d536a91519530520023fc1b850fca0f2f284d092119ab354fc4028080124414700422aa5015298852a5c14a95, 0x580b4842395ce0a91d27c0720b0003dd14c0b4002796820a93d23907235d1e02c000ff85382a000ffa001af0520020c3fd250018003f1836fca141033e50862013783d1fd794231d66ac1482b0580180100353c00800290, 0x92cd98148005bec4d5a02962e0a40010323a6a9f89ab836fca141f2874dee4dc728430de3a9371f11fe0f2f284907211b3f7690a4032b45aacd85306e892d997e42c17817da48a60009291606e05aee4370000520b053000, 0x3e50e9bdc9b8e51fe0f2f283908c75c759411ae10c4086e4de13424052dfd9b4298fcb7d9684e11e16d7b829001061eebfe7be400da0ef4a43c08085b3085050ea4143c18c2d800836fc9794248460a452ad55ef1f8a9cae, 0x53aa3c0200300002800803012a354d0070020014f2a20140280010323a6a9f89ab836fca141f2874dee4dc7f83cbca0e4231d71d65046b88109053029612eac52afc5bec4e248065681b803000206474d53f135706df9428, 0x1e9091dab141c6b98398937e04c0d3001204e39680710040020dbf27e30a0d51ab83d1fd79423839090759031f0474f947586f0ea20421940dee35c9b0040b8178060020ac01a925320100080005e0b9f93f101202002c75, 0x6e63080100500d072558de61c820eab5700400096223444189398350f6e08833050e624cd22bb00c000962234448685210683600c39893008aecd300500080566004000fc5f8423838eac0180025888d1121a14818939906, 0x58a024003dd7bc818d9a0d38a7f5e00090008096580800106097807000d9c96223444189398350f6e098a0068392ac6f30e410755ab8060004b111a224341893987b37c9e198a7114893ca7b2e8548b50f0a806ae0832b67, 0x6f0398830a86621e938a1e14853c9ea2d65c91c7742a6828ccb30698a4009a2b676e6308033f083600c028010e624c98807010010811dc34c025683e801400800042114028004187faf9d10a012544783a88d0128444493a, 0xda9f83f183600c0234d726015fdc1d5e4dca12c5c738014003ab73b18e2331668c42402800214fec6f30e6ae820020006024b1118134448680e0624e605c10a7b37c9e19821f320fe9fcbf88a20d43da647049781424f, 0x1ccde1fd01706a1ed0fa4f320991fcb827f1144012144324849e8fc50a91d16b3d68259938a3314839c6e80500ed34850048a8fee13c283c42a9870f163c7540100000d0de233b58c2c6214b7363920c03800734dc213006, 0x458a240b80700004c0140a44488c390430420a00287e0d10ad4544f50a264622384588e8e781716e97c0280044488d3b2534f61e4b224d00a0011122312a1e54500400004c10828258c0511a22434070df0624f69e139b30, 0x4242dc0280005000a0522244610c108130e4011428050101f9182c642c8f897226032919090b7010000140028148891184304204c3900450a0150228100e264621f38ae8b10b2205c20200022244610c1082850aa044cc2b, 0x10001112232587a00224d5025904ca174742dc028000420a009802814889118430e401142a4d01001540807856310b228a0989212d120004000140028148891184304204c3900450a0143f2764603450b23e25c8980ca46, 0x106df93f0062c497bbb483e028003de30c0240022244610c0102100a9d44a8794c40206206849405ca5a6b4d8648040000428891184300a9d43ca6212a9e81427e258859100b816a85d1c22c2ca738d60173e69ad36192, 0x8a909c14c1f8da4b59db108480a4002224464b10b8b842d0aa2bbf07e402a2a42705275a0fc6d848cfd6fc8a0560011122325885c5c21685515e2a3fb84eaa82020d026792391e284a06649029001065b0819000805a1013, 0x8ae4c833c8020a024158290620bc20423838c4e200df0b6bdc048002ea51225b516a11702d800764c3e2b4471c210020000832e182000083d07e1002e05e3a417800832e2c17800404ed81700044488c9621717085a15457, 0xf20112922c4949410ba764c41c8429514082d85c1524828591f2701ff0a866992438435148d701329df83f28360a61382b5ef09483b3f73f0840400083f0819fbd48420ac000315ef07e103a00520011122325885c5c216, 0x4441e511807000020010210130291100785688c0226251210c390174a4545208ff242918038000100a0963014469e0119be4ee02400028011028963014461a02e0080000081082844488c960430109dd27a858ae600b2895, 0x1084a02900001c108098144b180a234f69cd9807b43e1f0c825e012000038020428883f2234ec9ec218794ea9343900821a8992012e324881339ac2a29b40480048c13097008000084040070d0928e5b0102ea0605289, 0x383fc92259038000038296604ba0500925888c313014289245b81c4760700040a0124b11186242a0701f21443c1e81480000e008108280120a43f33081487d2312c60264111a730460d52787c2a4991381ad43c9c490809, 0x4889118c94f81c930a754ed0aca88d94b286cc0009000009260070000a01080200e0240e2220fc88d3b12c0861e615a854ea934b221716e8f867257930908a894b4da0080000900e008108288144b11185c05326198276, 0x52070000024441309ea2042c88c6481c1b10ac960644ea98410a8202e264672175568ecb18fc1488cd1a2441440a40028c1002a4140003264390e021000009112231924b13e2420e49d5308094a858d2999321c8700e000, 0x678b549b0400008b1639ae5688d05422244636205bf28360a577aa55c014027caa2b12cd0282f608c7e2a83e000f78b602f00106df93f17e11c24eb1566f29414800004889118c9258070320d84ea98615a4e042a08140c4, 0x1fe7d01409919c8b11a2175568ec5416386a8cc510264aa57d63ab435c0f82186700010d67afd12e10c00040848ed5839301e8b982180008010e0f9c067625c9b0650800017eadf0ca001b7ad512f09e55b060860023246d, 0xdc000012740d20013aa4d076014b228502019c028004a092c0b867000009112231920709721609819d3e2760e50ad3aa611b24387f8fc4a6070000024440709704c44085a3c2231924b0320d84ea986159a521c93941498, 0xe23b84a00044488c4508f4ea0ec3909311e0000127c1260000e2224464b0870210109843208f0000086488a0008891192c0381f82480589e01c3486e2c685c338b60201c439899038000012840e6000012390e200001280, 0xc8294000670aa948c088f000009288550008891192c02023c3f0490428490b8fc4a49582a8210000400e2224464b04a44f12a124108a54c21c8108000044d4528005029d542c2b07626544a2c02e2540006e34a1cc4ca3a, 0x8403224393b01c0f8000a40862b63044317cad0d736f6291b46406526c10c002c75686b8218430000092a8c2000009170bc000678d026416e0023e8c410029c0019a04c990d68a600007010a7302e8891188f0fc2293da75, 0x50858672171783081f15f07c00010a224462942481c4e62293d8641b10ad2702885e9e053a1619c8ec4c8170984b10b8fc4682a1100a4176aac9e9a53e8984512448f010df941b07c2b426c60886ab95a1ae0a0dbc14ca9, 0x190b5432800848ed64e0590010a213bfb8a902d5cb1a0b31c8f128792413400460086b1c269a04c810c003fd30e13400460920b1d5a1ae07810c0001c0429cd1122314a1253dc2f4f02283226114c36215a4e14e8805b92c, 0x26c31c6480e5685189db2d50e6a807000042889118a50920713988a4f61906c42b49c0a217a7814e8586723b13205c2612c42e3f11a0a84402905d9a53e82f82505e09a1641a0651922f80045b01cd949c9f8204324000be, 0x8c23246a9f860c6a0694233fcef45f000832df4648000380851122314a1253dc2f4f09cc450d834a7d215a4e14e85910064050130672ab4762640b92c42e3f11a0a895e10c5b8a41764f5308be3382cd223140681963745b, 0x4762640b92c42e3f11a0a895e10c5213d4c203a3c24435a6705f00e0008881081c44629424a7b11436217a7885693853a204c8679398640508586723b13205c2612c42e3f11a0a834a7d05f4298fcd8d8a36772601a1bc46, 0x3e902c1480354aba42804f95456259a0505ec7d82455052001f93f18f11f9b1a4420a67248393006c19fdb5717c8205f00040cebc5f0000380851122314a1253dc2f4f09cc450d834a7d215a4e14e85910064050130672ab, 0x3888c528494f62286c42f4f10ad270a74406790b2730c80a06723b148694fa02935c60c2503809ad5864800836fc810a224462942481c4e62293d8641b10ad2702885e9e053a1619c8ec4c8170984b10b8fc4682a1559a5, 0x5568ec4c81725885c7e2341512bc218a41764f5308be0520a40041b7e48881081c44629424a7b11436217a7885693853a164409cc3202819c8ec520bb34a7d1308c9052990d70b334031c2504d0703217902900106d11021, 0x1b09d61584949c070610802d031124821000938082820502a46224903800111223038085398a50922293dc2f0c89e1308a607c0381480e00007010a2244629424a7b85e9e13988a1b0694fa42b49c29d0b2200c80a0260ce, 0xf13c5e00e4464b13b0930530ac390094829d54424225d2610b2204929292c8b50702d81f217184538081914769ac0b1f417a0580041382e0580b0002ca2e11903e0009ed33993070000012540520011100789e03911864, 0x44488c9607e0920162780412858d0b805000041112230422293b0934f70ac391634c292c0b8264b25401080044488c3f0490ce23cc081749a9cc021630420011122300f13c108160fc1242aa8100a05e15a8902c00010a22, 0x8891187e11403939a7b0c836215a4e05029d0b24919c2ed1d84d0000581080e44488c3f04900a254130044821c81f00044488c1304912b13c3c86e0e6a244c817458098002224462293b27b12b0acc9a4a4be05c13000, 0x326938fa21c4c80a05381d3522650b22003c3385b9ac0ce85cc0caf46834c512e735c901220430071e17489454a14027caa2b12cd0282f608c7e2a81d000fc5f847093acdc4a0000048f03380017629124a6e21c0793a81e, 0x848ed574b4614a0740041b7e51ba13c5b5eed20528a6000f78600a500106df93f08da0ae3742726c1656f8500006b05226c05e330278000048f4178000046c40f00002e135112230fc22a0dbf225902e178641b09d6159a5, 0x89e97c140171328b00e80044488c3f08a09a0752f9934ea0ec3909303a00026a224461f84541b7e44b00b81d4ec02049c2b0e49653aa8803c604a819342e99c04a3009e882151220e6a306642e05f0b4fa1ed35c140532de, 0x440131248bb8ae2e033a173032bc7d96358e135202b435c0482823491c2586e03c0a00020009612c001f936f0561400042083f06df802b7a91ba1bb650560000127909a0011122303a09a178644e49e13d42b34a124c9a4e, 0x4920100000e44488c0ea410761c8020930fc1240289500800111223258074280051149d8498722c685c5b06705e3445c28c03a0011122385e1902807e0929e82800044488c3242f03a0389608a1b10ad27080188264f9a16, 0xe49041308a4ea9ecc9a5f0109da158174b25401c0094604b0c0a1709e880910733e90a8022885190ba5383300a0be1692e14621cf62a81080500041382e0500280001c889118040200843244e11436215a4e5040a0548c4, 0x5c40fe31b0903a002374275d60a0000160420391122307c24c3924104c2293aa7b32697c0427685605d2c9500700251812c30285c27a202441ccfa42a008a214642e94e6b80f0141e90917481d0000581080e44488c1f093, 0x68c0140045688e464711ec1e9091a30280000581080e44488c1f0930e49041308a4ea9ecc9a5f0109da158174b25401c0094604b0c0a1709e880910733e90a8022885190ba5383335c01417c2d03c28c0e8df25a0a1552e4, 0x1261c80296342e2d83382f1a22e1460050000f93b42b44488c450930e4a213a80e482058108042580213d83804c64c04c504be8c00ba5903c604a821709e8821512e2441cd461f400b0b817ca735c074528280283d2123b5, 0x4686b8512e748091021c780120100000959ebf4570090000247a42476a050571c03e2c1a364540120007a36f8411b585afc9440500004015cdbe0fc6d666b7c9b009000858661cf17097c0400002c8891192c0420f845276, 0x4800491a0dc9307ce57c5758f0bc2683335cad17e809012000011b601200007222446014322411149d46c42b49c070400c442c9245d9a50ce0211d993098058962171f72bcc0a203e62661780416e97d320d302e6b08222c, 0x49c070400c41327cd0b2200989245d86701085cc0caf1f6010b1c5709a90163ab435c0491a0dc0132384b03c0080011122300a2286c42b49c0383201c1002640b12c4ea6946224942c2ec3380842e60520a200983ec02163, 0x39981a7038000070044328510d2151fe0580000e446048000052580380000520c0240000400a03c1a87b0e60200000481401400222446016178640081f824a7a008000072224460143224185e0589608a1b09d6159a5, 0x2e5312f26b4da1f0509934700ec000050080487f82949c606188d14a60400e97d4eea18df0330000110fa151480980000e00a010092144320585221f1da3fc0e02949c606188d14a60400e97d4eea18df021000108fa81d, 0x174a093701003a2844027e0464392ca869084201f8940cb1ba2d840076001f8001836d961bb697251cc200006ce0fe123b57340fc0001200a0241a11734820d5d83f0000094183e000010090a443e3b6188d12489652ea4d, 0x14887c97021076878218384ec2ec5d2490700000200502487e188d11a09c94415c174a153b8380c40e00000402487c970ed37c9245d2621263445c87c0e210c0000400a0485221f8f04b8108a80660ec1f24e4ec2064c0bb, 0x83f0823680b4e623c4dadf0802709b0380000100900504229076a1f25c0e19822c0e205c772380200752f84f2220ecdf04c4fc2e40b80001c04802a1e3260ecdf2490982e427800020c053e84c0001353d0b90760000200e, 0x43419c7723b0200742017d100a193b43109e000028120f608d430400000100281242a4b90d49837c0e0338ee4760402627717208c62a494b24906783e0700000900537d1e0973304589284c8664eebf5a3b6f02804007c5f, 0x3a060e106902e92cae4af2be1a05e02319e09c1c0000049f40b80002e25c0a014000bf5b78148dab7c7b9365f851a0dc480280000280404205d0d2159300e027b30458928268998620613c0102fa2014481700001402215, 0x1e0f12f9a0078000090140420e007a5f4e60413b823078309a014f4ae0f0000050240840a03801e9cc08277046132294af5900f12b8a85ce278278710780000104f09e0011e07e6608542780000a03c3da7701e00002812, 0x4ae96a4c07200053d2ba5a3000f00001200a0c8df06208093c398814bea18a7c310a00d400005024010130140780c8df0620ca1014307306a0500001200a1881902386293c3995f10214032800512968b405000005010838, 0x209de4b8234be28410ca107e3450d4984ae928a784f18433cc0a5907e0000900e06a03d398104ee10011a5f3411e0972892100f06107295e6052b19343c4448724e93096467867150d9c1fb6f83625236adf5f83dc1f800, 0x1201a026a8289a08ccb9084dc284d014f47009c4f0cf03e0fc4786c30203c0000207e0fc002214fa9442283f0000480700404c0d407a5f4e60413b82307e01c370256605341f2571a32610d03e0000480201404c0d407a73, 0x83d07dce06c84e0f55e861001065e786c0000387e83e1783f10c81507c00209c1702a0540014d1f69141f00001c0110a21e0f40d4000041765a10d01400003809005042098974780280d40783e03a0612586902e9225095c, 0x6824153301e3201840000e0080480480504603d3183249e1cc3125f028a2618a1548c0d53990e50a0f87689f464d01c00d04324f523a1f68ada8308ae91c42a13c2857ac781e85833e184000420b0160000050129cc30b6f, 0x21f8002c28e507e12af28472adaa2bc8d41f80000900ae02142bd63c0f42c19f0b0002374278b6d203e00001c0100900501e08d318624be6b41924f028a2618a464e60d4872151daa146823a4324f523a1f68a6f83082a, 0x6493c0a2898628552327306a439428d04324f523a1f68a97cdf1ad0c22f0121134cc66c3f48315d181b53936de184000040240143e00f4c60c9278140c49181a93d48e8543f3f20501f8003805841603f31e8fe1659dbf0, 0x11421c00201688228003de1ac21c0042476a251cd08400004807005012864312734bf20e3036a6df07a0fc208dae4dce06c69b1521383d20aaf43f2f15d0204408007be5ac408007cc6203f0000080480280e01e08d31862, 0x5502640000585a03d31832115091daad22624084aaa760c0f44b80083d0807538c12a0004208711421c0008a5bcd91f841e83e451914211140016f46d890b7e131461ef1ad7988a0000104203542b09c9b10a164b7e39087, 0x3c4245e19010f159f94471be381b502a68299a281191c47b23849d5b221c000040240161680f4c60c9278140c49181a93d48e87cdf087054d0425a668a025e13c5b26cb709d102132c19dd46d76ab7c4380000a02612036]
private def sub_c_0_3 : List Nat := [0x5130c5a2a1f42a9187683521c4f542a4707c3410ca3a0c291435a3285a2044387c0502287a42476ad181400000a0110aa1f20ad3407a6306493c0a3f20500a00000402401407a6306493c0a06248c0d49ea4742a87cdf113, 0x102000010220440011088d4aea183027d4ee9f8110220000885ca2e47a5992b18043496868822000fbe0b22f47c0892a980434968688220000112192e42a1e85d26a0c200002812008038078234c60c83124f0e697d39814, 0x2101850c8814d459cb324e4b42f0038c20d657d251904db211b508592e2b647105214426138845ab07c15b3b01e000438852264252d0c210857c4536f84f07c590850001f0450f4848ed5a3087000049398104be64ca7022, 0x10a0010332a05600082b4d0f844a1432663509a461463c4d19b944605000209bee0220440001200a0a0079be0c4a180780000a0481400f03a060340172b803c0000400a03807a634864b90a8d106a87c1427350ca240804c, 0x50a91d228d007c6b5c021947434e24c8346470167c2d022b045e4530484153334d3200a02585a8511fd8930f690c4e0e45c880ef8120000241f215429056c995cc268c45182d34610b1bcfc8970b400100bb312e00101311, 0x32707a0fc201641b0e303d5a61f0000120080213b823486098108d14352612ba4a29e13c610b93029252c9240b4000090050100100727302097c07c2a8526f943040858c09278145130c5a2a1f42a0981aa461da4389e904, 0x140900801c03e154294be9cc080244869dc2602104c680118400b40f039289184420a698195e0952b19343c445274984949655a48419e210338a86ce1f16a88518f25c120005ab1ba13af010a000040050120392fa73, 0xcc000090102b81a02900000a048041be0c4a181200000a0240701201003e14c2a0480740c0624961a52424302f2441095c0701a026890046a0a269972109b8a78a104e8e24201f0cc1050f0b283f094292b012415cd400f, 0xa0483e02368a25c080324e692d4124303065c34a6e90853c1387c000048043450468c42e2770e697d3985090853d42a7132625c00005024020122430a48c53b8170cc0601e14f4e67c12b82229864d3687c0000603da5f, 0x8365d57fc5e880e6de6c2388ce684f000010d00afa57138000420b27f709d99bf07e2cd9d5c631360000280401c0201205202e0613b8664621f09706b43e9292b8fd29e91830a19102605350072cf21014a6d32026400008, 0x1f151fdc28924379cec4623a289f845e870019cd42384cc297a9446b71489f0bc00e155c72e712257216491428865202314ae9144601800c001d5b378c6288001e284a2797dbf288e37dcd2ff8470721c3ab13c002129e2, 0x1460021489b83f0944f006146fca0d8035e40180042913707c4f006893094f10a2846e6a1bc4688ef3587af2870ad0a20556bf14851800118eadcdc1c86ee68510008bd0e17a08c0000480700800b1261489b84a78a3942a, 0x836bca11c1c14f10184b135688b02a8d7146059152e714e001deba58b829c0044985403d8330f5688b02a8d7146059152e714c00211c1c149101debbe8b82940044985403d84b135688b02a8d7146059152e7148002000f3, 0x8e526d902f6357069948a32b8ad017a317602441515f9062c8488000841185900082823913a600ec92c230474fa118004498548b02a8d7146059152e7146002248a41bec3d792b42ea155aa45215200224c2a01efc1f8bf2, 0x90628c000918db08224bba86f11ddeb1287cad0520556911485200094512d798a4000294534471beeea2209114928a25c3e69e2440001200a2945344777516e220e01bf1580342901e29c54c3e8c70ec5646c746b60a20f4, 0x5f602c5200084d07211c1e83f08236c7a77a2961bb777e2fca0dafc29326cbc8f75ea5287c3241460000300f12307a0fc208f429211c1c84cef61bb777e028c52b0a1220022f440748294000121465715a02f4620a9da017, 0x548510c869480134918a437ca30520007be55852000004c5c5180012201a11c1c146132200df16216d7d84c00004802c2484603d84b13182ad0523f288e2997fc458581a13901037c0bc2602a098002134248dd21453000, 0x14c0021046d690ee85205f86f0b1b48a40005d4bcaf31480002605b840ef5dd4370b60002600660cc3d790eb118ad0ba8c1146d522005f77a16e1645c83add1c4bc605a16c000a41781c64802d09a0b40000e02417c11ae7, 0x68d0b21f05f626ad0168000982440302d94512d772fc56915405bb56ccd1a1605f0160002609100d0a42dc3e876c495a0a3148c19791462ea5107a2ff8bd1005345c8b6d7c2f82d858dd1e33267126ac16800690da42fc2c, 0x56910e2495f0ca1410fa1506a329190ee4328f8c981a48cab6431054cc078c801a001061f64150340680000612213005bf288e37c9682d5febc0bac45568d4e1605f0160002600b88eeea223f225a37c4880694512db334f, 0x480400e00b0b01180b85109c0342a85203c1906205e8c439a5f4e60685184d68212c1527a20a64e4821e4cc9842a90e92807da014c57310d2283d0fc27ce02d101600009005010010070624e697c078324620be16006, 0x16068030000240680815c0d00680000501003d1882f04890c0ba770300a82006620b24ca7a57034000090080080140342a04602cdf1084869de268108629cd0f81832e24c05800024020028230169dc0815c4e61340c00b, 0x9aad1980c743e641329ad4cd2184209b6cf07d6a8410000140700801204807c2a0f801a1481006457139a4b48602c0c06909a9204844d21026c20b673c507e12b0684600c5102d0000080580b00123a47a3901600215006, 0x41d09c3400001004807c2c05a8c411a770b8140afa891010a83e00605f23a14884136d9e0f9e65aae7a2d85b0010a89590448b0e44b04c000020090040470b01685c5122012700f4629dc2815f37c97e1507c00c0be47429, 0x4be53c208ad09816c25c8e1bb0a43409154eb444585b0000480400508216c2580f8541f00342c05a0bc56a310469dc2e0502be9cd2fc8e1bb0a6374278b631d859040fcb3d52b0622e0d84880001f0a83e00605f23a14960, 0x240221602d0b89cd2f80f8541f00302f91c37411a774630a42815f29e1045684c0b707e1046d8f47003f3a08a8fed872085ba3e17b49b2f3289d0b698741040000802401407c2a0f801a1602d05e17139a310469dc2815f, 0xe091942c863269842d8000241061880f8541f00342c05a0be471050b90a60f89b098d064324648e4ac260000100480200e8620d50aa1f0469dcdf05c4e697c3982f1e464d3326135807c0aa454322580f1c032028c26000, 0xf801817c8e20a08d3b9be0b89cd2f8dd0e68c6148f23264393326135805522a1912c0788999009a1545184b680b3c3846e84f16d85b0654a45c1b01500004802aa75a222c380000240200243142a17139a5f0461ce1512b, 0x85d01a2d0f664d2f82d00003e1507c00d0a61602d05f2382601510826db3ad53c509613937196c199bc23118054000418630b01680f0b6055a0c8648e054000080240100700501f0b0168410b61303443106a8550fc2a, 0x2120fc720481480b80f05e01a470ad6ceb561393660ccf0018030000140900800803807c298541f0030150480682924310826c17a314ee05e0f8dd91c1980c36707853d6aa570440b6139802988793690a4343410c806, 0x49698c0c01509a4b88421f12665c0d00000a0480702303a0603105c0d29213195c1201362690802a0000280801e0902923102e061430990060688412e0d69192b8fd0060000789913600c0180083e03c2923113800c4f003, 0xa0481192e43e0b40c0620b898cae19709a24c8402d0000100400501c4b90aa1f1fa03d2fa7348c53c083022112195682f20a08938a6619e2750ca2c03c640168000080383d14e43208800012010014020230200c8ae273, 0x47c64c8724690cab5331053200780e80000a048040040460b40aa5f4e653c083024866f81e2898628541a82248c9c41f02200001040486434ab48283c0829380f0980780000233043e088c8266082000268559200f000004, 0x14a130004001860f80036f6db159f90df638bfe38473870c741e0000109cd2fc270b00b40021683f094f30af2c12ba13c28056088000050100480200e04603c1124b02007417a774be140df43143e8541a8ca4588c877219, 0xc49cd2f8230641cc0782f03a6010d3400d601a432ad1e4414c990e4cc984d619b19e07c1121948a0784fb803201345184b05a1320f47a63c4dc65ad98802682800002400c1187301e0bc0303c07cb3cb03060e108e2db09, 0x44e4803c24b4ea434878640c6a153e11f088a04248004430511208d44e4f4240490b04812599348219031a7c09000110c1483089046a2709085ce7a743b618d4024121864d4224b2441600001200a0200200e0070c41aa1f, 0x39e120248444964891393d4829d4d685b0f29c1379ac0b6001108a035a234e7a2f0929b0c607414216137a3e2a265d2985b00065050a3e0b00020a4184422351390d21e9d14206323e9d540079088a0c220008290611088d, 0x47a0800da894782ec0d800830885262840ea1dd4025750c3e4300454fc1140022183011485a7d460938b30d049a114004144430611221711a89ce7848092111259220b619031a8a0e81e540a852181100041444285d1208d, 0x360020a4184424f42208e44e8510f08d35a2803d22d21a64cfa84708a1d80d8204aea187c860434968232771a22e51e81b00105df64184420803aa894b49dd2796804000110c1782afb20c10d2784f524a750c033d4327a, 0x6801ac0302a8c0d04259059200a420a7a3268793326122243a4a01f48c0892289f7000b42641e8f4c789b8cb5b31004d0220000100900501018939a5f06400c0e98043403d2d43106a1412301b21c91c793410400002101b, 0x480400500608c102770205713984d030080000050240200186204408144c3106a9192393d04000009005010088268200c497c0181d3012182804149c0800001200a020070624be080a7a7300608c1907301e0bc0e980, 0x4ee25c4209b8e478a0f81d91cb9c4f0160cb20d0fb6a1144d89b8cb678cddf80200000544dc2583e788423675ab09c9b8cb60ccde1188c03a0000180f0348c44b81502a0000900800608c0e86b0406f93b8104e692c0a815, 0x3009c34c8410826c0ec1f0162781c4af4280581f81f2d29201412e43e00c0001200a020018230400401924b4c653c113455049b8cb8200000480402002092caf95c02a26c0ec1f016278110000240100a8030460180782f, 0x4e608c3983542a1e867a854c24385d24603a0000201201001401c7806a0550aa1f00c040ae0520349cdb501809a91c5a2380e28b06ecae10e054003fe7be49c0a8000100140701200803c0182302a0811881006457139a4b, 0x2e061432770cc03d188038f00d50aa1f210da80310995c8652b86129e0180000f02a0bc0310510f238030000080480400e01e054178038f00d50aa1f00c1713981d4328f88490e20a91a472ad10eda80f8000240200205c, 0x2e9dc330d10b48549700f000048028080060c8df06208093d44880028938178e60720ed1f00600003c018066c62640180000a02001c7806a03c0a82f03e0900b8184e60192310e4fc8f85c8060000100280e01007c0a824, 0x32e1a53748429e09c0f80000a038040030481484c81703003d4481504c90c30a191029a8b396649c3087306b4940540000501c020018240a4264078174ee1989707248653c6118129a958128399089392cc9802a00002804, 0x40b01380002ae4c252b80bc0822b4476e0088002fb5ee02c10000024010018060490c50a8ca37c3981c8710768e80f80000a04804015046d140f8320c493c4ba890280540001200a0200ab450469dd318104e692d41018, 0x6b65f811000404e10208007faf9d10a012e460046a111125f16703c0000e01047f8dc0ac3802b0010657c03b000048029461e845d5282c1060e00020664e0b00000800a048df0620809cd810247e4b3c96c2c07c0f014000, 0xa0240901503e8640f0060490c50a8ca06a87c191be0c410127a734be135160714741ada01803264387d02948c6047f166028998d619b48a27dc002204f18025828070ab01d8821060acac0d223907a0fc20078ed420be8, 0x3c9cd2f81404c24d232452cd180873808730b016ac20031ca12b568472adac2bc8d40040000802a0ac173f00020358f00100105806c177d90647b11b272d8406800956ec213c2863c0ac002217ba0c01400001001007003, 0x4e697cb302a8c0029228213583c933193014000040050240380182235c07d0c81e37c1882027360497c123808730b01f02d0560280500001000c0900501c864120068620d40f83237c1882024f3000a47f1816801ac111ae, 0x3000a47f1816801ac110288fc6b80f21543e9cd8125f01491d2001455b2184f9ad1e4998871ac3360e15603b1060d88e2ee76a0f9a500a0000200201200a0390c82400d0c41a81f0646f83104049e600148fe6801ad0aa1f, 0x60480280e0100550c82400d0c41a81f0646f83104049e600148fe302d003582235c0792fc1e83e0281781404c24d232452cd180d6b800830e406c2c63c0840000800800c0701200a864120068620d40f83237c1882024f, 0x88e37c7012d2320855b8836b85d625af90020023849d5b20840000e006020028040240900343142a1881aa730640051f10e48cab4179be08093cc03400d608a3f1ae03e8640f30204202a129e65ee8387a0c710a0f805000, 0x5c0b8004195b40b8000030240541447e0e079a2dbc90560020cbca0140000200301c048028150108640f83237c1882024f3000a4c08220511f80f02400d0c41aa1543e9cd2f80147c64c8724655b219331ac33602a2b3f2, 0x10659a03b000048288942380e0002ac54a3d01800001c0480281501000c120068620d4312730646f82024f0288f88725f3260bc00a1903e600148fe6801ac1147e7e511c5f92d01460d3316648027c158d22ba839058cb, 0xd0c41a8624e60c8df04049e0511f10e002601a006b0440a23f01f432078170300700edda8210571e8170000060540401200a0c8df06208093c0a02f8fc6b93980a1060d86911c0563d06eaee056000090052380ec4183b, 0x56d3647393094ac1784547f709e1403d962c680c9e29240ac0000e0060480280804801a188350c49cc191be08093c0a23e21c004c03400d60881447e03e8640f02e88037c4d0300700ec15bb50560000700302401404024, 0x47c099229ad7009986999b858e4c2502e6de2b96102d0b2d5a134ab058adc288010000562b3f288edc01700000800c0900e0120140a8080028640f83237c1882024f3000a4c0b400451f8d701e04801a18a1543e9cc0a02f, 0x42a328190bc05e60616a320580000281203e0900343106a6f8310400643f0c0a46052200158000100140200e006054090220511f8d721903e0900343106a87c191be0c410127a734be1ada01800523f80082b126918b310e, 0x480b621c2c6dadbd780df84ebfd7146a05a00009005008038018010451f80fa1903c0181243142a3281aa1f0c46f81648e1ba0b5191838a03f0c0a6648c0a4b382d000128172b80bcbdc1680000a0100700143201812431, 0x196c48463b466e7881d8000080550aa1f88e37c1734d5f25d63535b5b116c1c0000240100700300a054040220511f80fa1903c0900343142a87c3127384b28a3dc6e094d355383107b151fd86c889171a903600000c111ae, 0x8b8d361646173ec61f80380000100183b8fc6b90aa1f079151fdc28088fc21ec5e762b621242669ac981e00002acda391e266e475e6ba6874110000040071f8d721543ec3d894241d62316ab1969a0f0000038fc6ba13937, 0xfa2c02a1e056c0d80001200a010008060490c50a8ca0646f83104049e0b4afa3206c0e0160dd05a0000200e006048028150646f83104049e0b6418228fc6b80fa1903c0900343142a87c1c03b0791aa31c218e0d796a88a, 0x1083503b00051606c0f070002081a38220d800042018030003e6800ff9efc198260320bbec3a21d83e8360700ede70c6234aa4060008321bc2a3ce076001f34004042383ea1010c3915b038000f9a0000c7df04d0108e, 0x5ae4cc182400d0c50fc504cc855a6c1f0c5080360ca00286415a320511f80f81e06a0c82024f4e6c092f8bc052374088e810054932a4603643922a3e8543a8060d206c0e01dbf20a20c00600002b0820f92d7920c01d83b, 0x4801a188350c497cd6b80082dd406c2c63c0b4000080240140700402a00c03024862854650014320ad1902206a87c191be0c410127a5f05ae4cc1c504cc0307f16648e9000a09f05e0300000e0100100181500a048df022, 0x4c24d231668c00b522c2a01a60e2826601a000070040240140401501807c191be0c410127814127180120068629181342083f0790a8ca00286415a3203c0d44ab8c4143b00681301a000090050100561041f83c0ac0f81e, 0x6a87c312734be6f8190fe01a0bd1f011326900b302a4cc66c0a4732eb109c435b86e034000150271ea102fa2891edadb5e86e0500044013404c0001200a010070034320900343106a3f80602203e87c191be0c410127814, 0x80200a80c00c09218a151940050c82b46407c0f03543e0c8df06208093d39c2001a2f0148802a454449a46054d04870144cc8fa2119b032254068000240140400e0080561041e0180181243142a32800a190568c80f81e, 0x32044000150320b57cb5e880064004a28f60de2a3fb05b1a17d2f68980b4000156bed4a1d02d0011122e0199451ec18c547f6d480c80002abe6200df6bebdca2019000054bac6a884bde238df6b6b622d8110000480280e, 0x4641892fa7306a0301147e03e0780681155a918870581260a81601b8c087da69ae86f0857142a858915c02cf5820c62a428786c9a1301b000c4d89031000055af437880d6ca341b1e8e16141aa6265c211c727440c000011, 0x35c034120068628550fc7e022d34062ad1260a8160308b83280082b4641892fa7306a918870580646f82024f5fe06daf94a06c0dc1b00040ce341b8007ce5c41b0000060480280801c0122dc4400c09218a151940050c82b, 0x8c40d80000802b19a2003006c39418000832d801b00040ce2818000008038018150451f80fa1903c0340880c04801a18a1555a24c1502c43ed34d70308b80da33440712d7ca502c0000480280800800c0701503e8640f022, 0x88006dad80c00000c090050100380201500c09218a151940050c82b4641892fa7306a0301147e03e0780681155a9188705806424c1502f43ed34df0400591fe3dc6e0600da1bc21036ca1c2c620020000ab5f88d171c4385, 0x37c1881204000d0c50a8010f43400ea7105e098008000080380181503e0900343142a87d0c81e0451f80681169a006399758d51080601b8b916dc4b2835600400015710d6cd5c4671206c0000e02a0062117503e8640f437, 0x1fe4452900d00000e2dc208880457bc298fd11c6fb3f004b8801000004138010008d45e61c4738b71722241d356529a932287c789d280c000004090030082a173a1a42a13c33c98072928478230209dc0300000a04802032, 0x18e25bd34d7e27890f92e8f00707f8f50660a5568fe1268a81500c0010822e0198e70e0ba9798d4031bd0023c40740042000c064ba80d01a0000a80401d17239c382f31a8063896f4788010a85ce2490d21509e19d0f498, 0x8624907f05201a920b301b000014040170309cd3b8664fc64d3080d0000562245c8400340e80c6be5283f9448ea07df843d6f7174a4c928391b179c47018001bd05d1d6e95fd81f0000380a80402c35d0ca148b717239c38, 0x320000080401c0540647f8f71081b35f8b80b4032144320586bb4d43e4b80e0ff49c0a6189241fc14806a482cc0300000c036030000010080380ab5e8e70e0ba914036d6e23af700c8510c8161aed350f92e0383fd27029, 0x2ea064088060220000201502400c0097503306ca300c86e05808a1f69adc013aad2b839849a7605403c1781100005a3c01b1ae0440a0110000700d81b00003800a194284b87fa4e0530c4920fe0a4035241660360000c814, 0x5c402c0f8000060480080602c09d5695c1269d81500f05e0740000300c0586b8e60728e80e00002a04406437028d6c0a0000080323fc258dd1081680602c35c0a34d43e06c0a00002a00e10c376e2e1413c628fcca00a000, 0x84004406421880074170222b802d160205c51240580001c048028080020180b0d70368653b8170460604082201e09944a4e4d459c110000020493b8230290800644005e8c64709c5fe0880000302916e1000c84310214c7e, 0x2e399a0c9003c0345e00743233c058000190de1d4210220521000b0330e0bcc42004bde391e28acfc85595a83800800004019084030161ae06d0fb4d0380740f84a0171ce1c3190160000201200c0586b81b43ed340a45b, 0x8e032d6a811000054063930220518cc3b8ccbd16c4270220000a80c022e4c173f08bc1796c4275e8bca1181400003239c38632044000030051e23f4ae06a3e884a520180000900101608c0d277016000018020020382905f, 0x28b0380d800832f680d0000040592506e2d2051b2aff8a20f838819000004090020469dcae016458156293655ff2540b000024020028020209cc0c0692b85a40a3655ff1441f07102c000014947ee050000150180b9c9811, 0x8431c06580a83f081e63337e00280000102a0200180c00a32e384218c71a808ad58acfca238df1c0cce532f48e478a2a3fb85036ca3c925ec5100b05202e06139a860140641418354e1581eb9672e068ac01b82082405000, 0x87b1796c8aa26d19d921aa1c10ec0b15c05060d3baa654a08c1d06d72e3481a01a0340020c1380340000a80c66e788553cc5b31000c80001804df83f17e4cdd6a93702c0000641f8f404d6c82126eccd9b3f00260000a80c, 0x2ba82c0f8000180040a80800a0489b80a0331796cc6815519c09c271190ee1c016022f261b81a03608d3b9e17a20410427326614d602b3110074000028711792506e2d2051b4aff8a20f83881b00000c090010190dc9b819, 0x8bc2316cc2387d0ee338aa8d00740f82303406e1bc3a7460440000c024004018230a405c9b8198bcb647042384e04cd701a0632c1e10ad92e0bc0d000002054040050250e22f2777a20410427326614d602b30ae220810d2, 0x209cc0c15c07e3700a0298a20e51c23a1dc04400015018028098118b916d6c45e880cd9e69e20140000600a0260447a42476b275a701984f1796c01100003005013022b616a8df022000060120140580981184e4dc0cc3d, 0x205c678b901a0340001200a0080080e01000c0815c4e692c0c0690222f0389408a29000a09011ea081c81000004802802002038040030209cc0c06949657008913280865200cf120935410390220000400502400401003, 0x50c044140e603c8640380d09e0bc07a4e4ec368308ba43e10cd00a14fc4b8872e50261c0458ec1a80040041967004c0000e0100040100704a50003800002048070020060413b8234941b80a4510e20350ca3a03c0e408800, 0x180100407800800002070008000060390c803000004030030000200180e0040040580c024014020090151fe12c6e0940413b81704606033273]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3
private def subTree_s : CTree := (.leaf 11 11 2047 63 1902 87 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 746529 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
