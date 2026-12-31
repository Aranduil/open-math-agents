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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (136, false), (141, true), (148, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x3e14b0006e04b0005e04b0003e04b, 0x3e24b0007a14b0006e14b0005e14b, 0x5e34b0007a24b0006e24b0005e24b, 0x190630007a44b0007a34b0006e34b, 0x58063000310630004906300029063, 0x1801718b1006918b1002d18b00070063, 0x1c04d18b1c01b18b1c01718b1c00f18b, 0x1401728b1400f28b0c02728b0c01728b, 0x1c00f28b1405928b1404b28b1401b28b, 0x1c02d28b1c05328b1c01b28b1c01728b, 0x1801b38b1801738b1800f38b1006938b, 0x1400f48b1805938b1804b38b1802b38b, 0x494710003d47101405948b1402748b, 0x5d4710005947100055471000514710, 0x55671000516710004d671000496710, 0x49871000358710005d671000596710, 0x5987100055871000518710004d8710, 0x51a710004da7100049a710005d8710, 0x3dc710005da7100059a7100055a710, 0x51c710004dc7100049c7100041c710, 0x49e710005dc7100059c7100055c710, 0x5de7100055e7100051e710004de710, 0x56071000520710004e0710004a0710, 0x5e4710005a4710005e0710005a0710, 0x5aa71000568710005e671000526710, 0x51481000494810003d4810002d4810, 0x416810005d48100059481000554810, 0x55681000516810004d681000496810, 0x49881000358810005d681000596810, 0x5988100055881000518810004d8810, 0x4da8100049a810003da810005d8810, 0x5da8100059a8100055a8100051a810, 0x4dc8100049c8100041c810003dc810, 0x5dc8100059c8100055c8100051c810, 0x55e8100051e810004de8100049e810, 0x4e0810004a0810005de8100059e810, 0x5e0810005a08100056081000520810, 0x5e681000526810005e4810005a4810, 0x3d4910002d4910005aa81000568810, 0x594910005549100051491000494910, 0x516910004d691000496910005d4910, 0x358910005d69100059691000556910, 0x55891000518910004d891000498910, 0x49a910003da910005d891000598910, 0x59a9100055a9100051a910004da910, 0x4dc9100049c910003dc910005da910, 0x5dc9100059c9100055c9100051c910, 0x5de9100055e9100051e9100049e910, 0x5a09100056091000520910004a0910, 0x526910005e4910005a4910005e0910, 0x516a10005aa91000568910005e6910, 0x49ea10005d6a1000596a1000556a10, 0x5aaa1000568a10005a4a100051ea10, 0x560b1000520b10004e0b10004a0b10, 0x5e4b10005a4b10005e0b10005a0b10, 0x5aab1000568b10005e6b1000526b10, 0x55ac100051ac10004dac100049ac10, 0x4e0c10004a0c10005dac100059ac10, 0x5e0c10005a0c1000560c1000520c10, 0x5e6c1000526c10005e4c10005a4c10, 0x4ded100049ed10005aac1000568c10, 0x5ded100059ed100055ed100051ed10, 0x5e6d1000526d10005e4d10005a4d10, 0x51ee100049ee10005aad1000568d10, 0x4a0e10005dee100059ee100055ee10, 0x5a0e1000560e1000520e10004e0e10, 0x526e10005e4e10005a4e10005e0e10, 0x5a4f10005aae1000568e10005e6e10, 0x5a501000568f1000526f10005e4f10, 0x5ab010005e701000527010005e5010, 0x454618003d461800569310005ed210, 0x594618005546180051461800494618, 0x49a6180045a6180045861800456618, 0x3dc618005da6180051a618004da618, 0x51c618004dc6180049c6180045c618, 0x49e6180045e618005dc6180059c618, 0x460618005de6180059e618004de618, 0x56661800526618005e4618005a4618, 0x5ec618005aa61800568618005e6618, 0x5148180049481800454818003d4818, 0x458818004568180059481800554818, 0x51a818004da8180049a8180045a818, 0x45c818003dc818005da8180059a818, 0x55c8180051c818004dc8180049c818, 0x49e8180045e818005dc8180059c818, 0x5a4818004608180051e818004de818, 0x5e68180056681800526818005e4818, 0x3d4918005ec818005aa81800568818, 0x554918005149180049491800454918, 0x45a918004589180045691800594918, 0x3dc918005da9180051a9180049a918, 0x51c918004dc9180049c9180045c918, 0x49e9180045e918005dc9180059c918, 0x460918005de9180051e918004de918, 0x526918005e4918005a4918005e0918, 0x5aa91800568918005e691800566918, 0x516a1800496a1800456a18005ec918, 0x49ea180045ea1800596a1800556a18, 0x5a4a18005dea180059ea180051ea18, 0x5ecb1800460b18005aaa1800568a18, 0x51ac18004dac180049ac180045ac18, 0x5e4c18005a4c1800460c18005dac18, 0x45ed18005ecc18005aac1800568c18, 0x5e4d180051ed18004ded180049ed18, 0x45ee18005ecd18005e6d1800526d18, 0x5dee180051ee18004dee180049ee18, 0x520e18004e0e18004a0e1800460e18, 0x526e18005e4e18005e0e18005a0e18, 0x5e4f18005ece18005aae18005e6e18, 0x5ed218005ed01800568f1800526f18, 0x514520004945200045452000569318, 0x45a520004585200045652000554520, 0x5da5200051a520004da5200049a520, 0x4dc5200049c5200045c520003dc520, 0x460520004de5200049e5200045e520, 0x56652000526520005e4520005a4520, 0x454720005aa52000568520005e6520, 0x456720005547200051472000494720, 0x4da7200049a7200045a72000458720, 0x49c7200045c720003dc7200051a720, 0x49e7200045e7200051c720004dc720, 0x5a4720004607200051e720004de720, 0x5e67200056672000526720005e4720, 0x49492000454920005aa72000568720, 0x458920004569200055492000514920, 0x51a920004da9200049a9200045a920, 0x4dc9200049c9200045c920005da920, 0x51e920004de9200049e9200045e920, 0x526920005e4920005a492000460920, 0x5aa92000568920005e692000566920, 0x556a2000516a2000496a2000456a20, 0x568a20005a4a200051ea200049ea20, 0x45ac2000566b20005a4b2000460b20, 0x460c200051ac20004dac200049ac20, 0x526c20005e4c20005a4c20004a0c20, 0x5aac2000568c20005e6c2000566c20, 0x5a4d20004ded200049ed200045ed20, 0x5e6d2000566d2000526d20005e4d20, 0x460e20004dee200049ee200045ee20, 0x5a4e2000520e20004e0e20004a0e20, 0x5e6e2000566e2000526e20005e4e20, 0x568f2000526f20005e4f20005a4f20, 0x569320005ed220005e7020005e5020, 0x554628005146280049462800454628, 0x45a628004586280045662800594628, 0x49c6280045c628003dc6280049a628, 0x45e628005dc6280051c628004dc628, 0x5a462800460628004de6280049e628, 0x5e66280056662800526628005e4628, 0x454828005ec628005aa62800568628, 0x594828005548280051482800494828, 0x49a8280045a8280045882800456828, 0x5da8280055a8280051a828004da828, 0x51c828004dc8280049c8280045c828, 0x4de8280049e8280045e828005dc828, 0x5e4828005a482800460828005de828, 0x568828005e68280056682800526828, 0x516a2800456a28005ec828005aa828, 0x49ea280045ea2800596a2800556a28, 0x5dea280059ea280055ea280051ea28, 0x5eca28005aaa2800568a28005a4a28, 0x566b2800526b28005a4b2800460b28, 0x5dac280045ac28005ecb28005e6b28, 0x566c28005e4c28005a4c2800460c28, 0x5ecc28005aac2800568c28005e6c28, 0x51ed28004ded280049ed280045ed28, 0x5a4d28005ded280059ed280055ed28, 0x5aad28005e6d2800526d28005e4d28, 0x51ee28004dee280049ee280045ee28, 0x520e28004a0e2800460e28005dee28, 0x526e28005e4e28005a4e28005e0e28, 0x526f28005ece28005aae28005e6e28, 0x569328005ed228005e7028005e6f28, 0x5147300049473000454730003d4730, 0x458730004567300059473000554730, 0x51a730004da7300049a7300045a730, 0x4dc7300049c7300045c730005da730, 0x45e730005dc7300059c7300051c730, 0x5a473000460730005de7300049e730, 0x5e67300056673000526730005e4730, 0x456a30005ec730005aa73000568730, 0x596a3000556a3000516a3000496a30, 0x55ea300051ea300049ea300045ea30, 0x568a30005a4a30005dea300059ea30, 0x5e4b3000460b30005eca30005aaa30, 0x5ecb30005e6b3000566b3000526b30, 0x460c30004dac300049ac300045ac30, 0x5e6c3000526c30005e4c30005a4c30, 0x49ed300045ed30005ecc30005aac30, 0x59ed300055ed300051ed30004ded30, 0x566d3000526d30005e4d30005ded30, 0x5ecd30005aad3000568d30005e6d30, 0x51ee30004dee300049ee300045ee30, 0x4e0e30004a0e3000460e30005dee30, 0x5e4e30005a4e30005e0e3000520e30, 0x5aae3000568e30005e6e3000526e30, 0x5e6f3000526f30005e4f30005ece30, 0x5ed230005ab030005e703000527030, 0x516a3800496a3800456a3800569330, 0x49ea380045ea3800596a3800556a38, 0x568a38005a4a38005dea380051ea38, 0x5e6b38005e4b3800460b38005aaa38, 0x51ac38004dac380049ac380045ac38, 0x566c3800526c3800460c38005dac38, 0x5ecc38005aac3800568c38005e6c38, 0x51ed38004ded380049ed380045ed38, 0x5e6d3800526d38005ded380055ed38, 0x4dee380049ee380045ee38005aad38, 0x4a0e3800460e38005dee380051ee38, 0x5a4e38005e0e3800520e38004e0e38, 0x526f3800568e3800526e38005e4e38, 0x569338005ed23800567038005e6f38, 0x556a4000516a4000496a4000456a40, 0x51ea400049ea400045ea4000596a40, 0x5aaa4000568a40005a4a400059ea40, 0x45ac40005ecb40005e6b4000460b40, 0x5dac400051ac40004dac400049ac40, 0x5e6c4000566c40005e4c4000460c40, 0x4ded400049ed400045ed40005aac40, 0x526d40005e4d40005ded400051ed40, 0x45ee40005ecd40005e6d4000566d40, 0x5dee400051ee40004dee400049ee40, 0x520e40004e0e40004a0e4000460e40, 0x526e40005e4e40005a4e40005e0e40, 0x5a4f40005ece4000568e40005e6e40, 0x5ed04000567040005e6f40005e4f40, 0x496a4800456a4800569340005ed240, 0x45ea4800596a4800556a4800516a48, 0x5a4a48005dea480051ea480049ea48, 0x5e6b4800460b48005aaa4800568a48, 0x4dac480049ac480045ac48005ecb48, 0x568c4800460c48005dac480051ac48, 0x49ed480045ed48005ecc48005aac48, 0x5ded480059ed480051ed48004ded48, 0x5e6d4800566d4800526d48005e4d48, 0x4dee480049ee480045ee48005ecd48, 0x4e0e4800460e48005dee480051ee48, 0x5e6e4800526e48005e4e4800520e48, 0x526f48005e4f48005ece4800568e48, 0x5ed248005ed048005ab048005e6f48, 0x5aab5000568b50005a4b5000569348, 0x568f50005e4f50005a4f50005ecb50, 0x5e5058005a5058005ed250005aaf50, 0x569058005e70580056705800527058, 0x569358005ed258005ed058005ab058, 0x566d6000526d60005e4d60005a4d60, 0x5ecd60005aad6000568d60005e6d60, 0x56706000527060005e5060005a5060, 0x5ed060005ab06000569060005e7060, 0x5e4f68005a4f6800569360005ed260, 0x568f68005e6f6800566f6800526f68, 0x569368005ed268005ecf68005aaf68, 0x566f7000526f70005e4f70005a4f70, 0x5ecf70005aaf7000568f70005e6f70, 0x56707000527070005e5070005a5070, 0x5ed070005ab07000569070005e7070, 0x569378005ed27800569370005ed270, 0xa1062010990620100569380005ed280, 0x99462010b9062010b1062010a906201, 0x99882010b9462010b1462010a946201, 0xbd082010b9882010b1882010a988201, 0xb4e22010aca22010a4a220109ca2201, 0xb5083010bd622010bd222010b522201, 0xa1ca301099ca301091ca3010bd08301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xbd0a3010b50a3010ac8a3010a48a301, 0xb4ce3010ac8e3010a48e30109c8e301, 0x9a0c4010bd4e3010bd0e3010b50e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb5104010b4d04010bd0c4010b50c401, 0x9a4e5010924e5010bd504010bd10401, 0xba4e5010b24e5010aa4e5010a24e501, 0xb4ce5010ac8e5010a48e50109c8e501, 0x9c925010bd4e5010bd0e5010b50e501, 0xb5125010b4d25010ac925010a492501, 0x9a50601092506010bd525010bd12501, 0xba506010b2506010aa506010a250601, 0xb4d06010ac906010a49060109c90601, 0x9c926010bd506010bd106010b510601, 0xb5126010b4d26010ac926010a492601, 0x9a50701092507010bd526010bd12601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd507010bd107010b510701, 0xb5127010b4d27010ac927010a492701, 0xa49280109c928010bd527010bd12701, 0xbd128010b5128010b4d28010ac92801, 0x728831106a88311062883110bd52801, 0x72c831106ac8311062c831108288311, 0x734831107b083110730831107ac8311, 0x628a3110bbc8311083c831108348311, 0x62ca3110828a3110728a31106a8a311, 0x730a31107aca311072ca31106aca311, 0x83ca3110834a3110734a31107b0a311, 0x9b54311083543110735431107314311, 0x735631107b16311073163110bb94311, 0x9c1e3110bc1a3110b39a3110b398311, 0x6a8c4110628c4110b41e3110ac1e311, 0xba8c41109a8c4110828c4110728c411, 0x7acc411072cc41106acc411062cc411, 0x834c4110734c41107b0c4110730c411, 0x73144110bbcc4110b3cc411083cc411, 0x8354411073544110bb1441109b14411, 0x73164110bb9441109b944110bb54411, 0xab56411073564110bb1641107b16411, 0xb39a4110bbd84110b3d84110bb98411, 0xbc1e4110b41e4110bc1a4110bb9a411, 0x73545110bb1451109b1451107314511, 0x9b945110bb5451109b5451108354511, 0x7b165110731651109c145110bb94511, 0xab985110ab965110ab5651107356511, 0xab9a5110bbd851109bd85110b398511, 0x73146110b41a5110bb9a5110b39a511, 0x8354611073546110bb1461109b14611, 0x7b166110731661109c1461109b54611, 0xab966110b3566110ab5661107356611, 0xbbd861109bd86110b3986110ab98611, 0xb41a6110ac1a6110b39a6110ab9a611, 0xa31441909b14419073144190bc1a611, 0x9b5441908354419073544190bb14419, 0xbb9441909b944190b3544190a354419, 0x7b16419073164190bc1441909c14419, 0x73564190b3164190ab164190a316419, 0xa3964190b3564190ab564190a356419, 0xabd64190a3d641909bd64190b396419, 0xa3984190b5164190bbd64190b3d6419, 0xbbd84190b3d84190a3d84190b398419, 0xb51c4190b41a4190a41a4190b39a419, 0xbc1e4190b41e4190ac1e41909c1e419, 0x828e5190728e51906a8e5190628e519, 0x7ace519072ce51906ace519062ce519, 0x834e5190734e51907b0e5190730e519, 0x83545190735451907314519083ce519, 0x94145190b3545190a35451909354519, 0x9b165190931651907b1651907316519, 0x9356519073565190bb165190a316519, 0xa3d6519093d65190a39651909396519, 0xa398519093985190bbd65190b3d6519, 0xb39a5190939a5190b3d85190b398519, 0xb41a5190ac1a5190a41a5190941a519, 0xbc1e5190b41e51909c1e5190941e519, 0x9b14719093147190731471909ca0519, 0x8354719073547190bb147190b314719, 0xbb947190bb547190a35471909b54719, 0x731671909c947190bc1471909c14719, 0x9356719073567190931671907b16719, 0x93967190b3567190ab567190a356719, 0xb3d67190a3d6719093d671909b96719, 0xabd87190b39871909c967190bbd6719, 0x941a7190b39a7190bbd87190b3d8719, 0xa41e71909c1e71909c9a7190b41a719, 0x6a90621062906210bc1e7190b41e719, 0x6ad0621062d06210829062107290621, 0x7b106210731062107ad0621072d0621, 0x7314621083d06210835062107350621, 0xa35462108354621073546210bb14621, 0x73166210bc146210b4146210bb54621, 0xbb166210ab166210a31662107b16621, 0xa3966210ab566210a35662107356621, 0xb5166210b3d66210abd66210a3d6621, 0xb41a6210bbd86210a3d86210a398621, 0xbb1482109b14821073148210b41e621, 0xb35482109b548210835482107354821, 0x9c148210bb9482109b948210bb54821, 0x9b1682107b16821073168210bc14821, 0xb3568210a356821073568210bb16821, 0xbbd68210b3d68210abd68210bb96821, 0xbbd88210b3d88210b3988210b516821, 0xa41e8210b41a8210b39a8210b518821, 0x62927290bc1e8210b41e8210ac1e821, 0x62d2729082927290729272906a92729, 0xaad272907ad2729072d272906ad2729, 0x73527290ab1272907b1272907312729, 0x73147290bc12729083d272908352729, 0x8354729073547290bb1472909b14729, 0x9c147290941472909b9472909b54729, 0x9b167290931672907b1672907316729, 0xb39672909396729073567290bb16729, 0xb41a7290a41a7290ac967290b3d6729, 0xbc1e7290b41e72909c9a7290bc1a729, 0x73549290bb1492909b1492907314929, 0x941492909b9492909b5492908354929, 0x9c949290bc149290b41492909c14929, 0x9b169290931692907b1692907316929, 0x9b5692909356929073569290bb16929, 0x93d6929093969290ab569290a356929, 0xa4969290b3d69290abd692909bd6929, 0xb3d89290abd892909bd89290b516929, 0x9c9a9290ab9a9290939a9290bbd8929, 0xb41e9290ac1e9290a41e92909c1e929, 0x6a92831062928310b4de9290bc1e929, 0x6ad2831062d28310829283107292831, 0x73128310b2d283107ad2831072d2831, 0x83d2831083528310735283107b12831, 0x9b94831083548310735483107314831, 0x73168310bc148310b4148310bb94831, 0xa31683109b168310931683107b16831, 0xa39683109396831073568310bb16831, 0xabd883109bd88310b39883109bd6831, 0xb41a8310bb9a8310b39a8310b3d8831, 0x9314931073149310bc1e8310a49a831, 0x73549310bb149310ab1493109b14931, 0x94149310bb949310bb5493108354931, 0x73169310b51493109c949310bc14931, 0xbb1693109b169310931693107b16931, 0xb3569310a3569310935693107356931, 0xb3d69310abd6931093d693109396931, 0x9bd89310b5169310ac969310a496931, 0xb39a9310939a9310bbd89310b3d8931, 0xb41a9310ac1a9310a41a9310941a931, 0xac1e9310941e93109c9c9310ac9a931, 0x62928390b51e9310bc1e9310b41e931, 0x62d2839082928390729283906a92839, 0x731283907ad2839072d283906ad2839, 0x83d2839083528390735283907b12839, 0xab1483909b148390931483907314839, 0x8354839073548390bb148390b314839, 0x9c148390941483909b9483909b54839, 0x9c948390bc148390b4148390ac14839, 0x9b168390931683907b1683907316839, 0x73568390bb168390b3168390a316839, 0xab568390a35683909b5683909356839, 0xabd6839093968390bb568390b356839, 0xb5168390ac968390a4968390b3d6839, 0xb3d88390abd88390b3988390bd16839, 0xb39a8390ab9a83909c988390bbd8839, 0xbd1a8390b41a8390ac1a8390941a839, 0xbc1e8390b41e8390ac1e83909c1e839, 0x73549390bb1493909b1493907314939, 0xbb949390bb5493909b5493908354939, 0x73169390bc1493909c1493909414939, 0xab56939093569390735693907b16939, 0xb3989390b5169390ac9693909396939, 0xb41a9390ac1a9390941a9390b39a939, 0x73149410bd209390bc1e9390941e939, 0x8354941073549410bb1494109b14941, 0x931694107b169410731694109c14941, 0x9bd89410bb989410b35694107356941, 0xbb9a9410b39a94109c989410b3d8941, 0xb41e9410ac1e9410a41a9410941a941, 0x4a102000421020b5209410a4a0941, 0x6a102000621020005a10200052102, 0x649020005c102000541020004c102, 0x4a182000421820003a18200065102, 0x431820006a182000621820005a182, 0x631820005b182000531820004b182, 0x4c1820006b9820004b9820006b182, 0x65182000649820005c18200054182, 0x4c2020006ba020005ba020004ba02, 0x6520200064a020005c20200054202, 0x4c3020006bb020004bb020006da02, 0x6530200064b020005c30200054302, 0x6db8200064b820004c3820006db02, 0x6210a0005a10a0005210a0004210a, 0x5290a0004a90a0004290a0006a10a, 0x4c10a0006a90a0006290a0005a90a, 0x6510a0006490a0005c10a0005410a, 0x5218a0004218a0006d90a0006d10a, 0x4c18a0006a18a0006218a0005a18a, 0x6518a0006498a0005c18a0005418a, 0x5420a0004c20a0006d98a0006d18a, 0x6d20a0006520a00064a0a0005c20a, 0x5c28a0005428a0004c28a0006da0a, 0x6da8a0006d28a0006528a00064a8a, 0x5c292000652120005c21200054212, 0x6da920006d2920006529200064a92, 0x6d21a0006521a0005c21a0005421a, 0x6d31a0006531a0005c31a0005431a, 0x6539a0005c39a0005439a0006db1a, 0x5c3a2000543a20004c3a20006d39a, 0x6dba20006d3a2000653a200064ba2, 0x64b2a0005c32a0005432a0004c32a, 0x4c3aa0006db2a0006d32a0006532a, 0x653aa00064baa0005c3aa000543aa, 0x543b20004c3b20006dbaa0006d3aa, 0xc00000004000653b20005c3b2, 0x540000003c0000003400000024, 0x9c000000840000006c00000064, 0xec000000d4000000c4000000b4, 0x10240000101400000ffc000000f4, 0x110c00001054000010440000102c, 0x1174000011540000113c00001124, 0x121c00001214000011940000118c, 0x12640000124c0000123400001224, 0x128c0000127c000012740000126c, 0x13540000134c0000133c00001334, 0x143c000014340000136c0000135c, 0x14640000145c000014540000144c, 0x14840000147c000014740000146c, 0x14ac000014a40000149c00001494, 0x154c00001544000014c4000014bc, 0x15940000157c0000156c0000155c, 0xee0000015d000015bc000015ac, 0x1d5000003fd0000023d0000031d, 0x4a50000046d00000446]
private def sub_c_0_0 : List Nat := [0x7b376f77077000076f7bb2187c000076f7bb2147bf00076f7b77bb1f47be00076f7b57bb1d97bd00076f7b67bb1bf7900007b376f76f0007ba7bb78b78c79078e78f78c0007bb7807800007bc77f7bc0007ba77f77f00077e7bc0007ba77e77e, 0x7c20007727bb3607c10007b67727bb25e7750007b37727bb1447740007727ba3517730007b67727ba25d25d0007b37727ba1431430007707b57757720007b67717707747700007b67717707737700007b67707727710007b376f770771770000, 0x7cd00078b7c27c37c47cb7cc0007757c57c17c85c87c97ca6d07cb0007b77bb39a7ca0007b77bb39f7c90007c17c57c67c76847c80007b57bb3297c70007b57bb32e7c60007727bb3657c500076f7b61ba7c400076f7b71ef7c300076f7b51d4, 0x7d65807d70007717b52bd7d60007b677123d23d0007b57ba3267d50007b37b71611610007c57d07d37d40007c15aa7d17d26717d300076f7b71f57d200076f7b51da7d10007ce7cf6737d000076f7b72017cf00076f7b51e77ce0007727ba35d, 0x7dd5cd7d700076f7b61c07dd0007b77ba38b7dc00061c5807d27db00025d1437d87d952a7da0007b67712447d90007b37711237d80007717b52b62b60007b57ba31a31a0007737cc78b7c17757747cd25d1437c87d45291617d552568423d7d1, 0x7b776f1bf1f45c87e000076f7ba2097df0007bb7827820007bb78178100077378b31a7c22b67de5807d67da7de0002b67c231a77325d78b7d27dd7d15cd7da7dc7db7de00077325d14378b7747757c17cc7d731a2b65297c77da7db5807dc7d2, 0x7ea00076f7b61c67e900050714c7e25897e67e75947e80007717bb2e97e70007e37e47e57d87d97d652a7e60007717b57ba2bb7e50007b37717ba1217e40007b67717ba2427e30007b37711297e20007b377214c14c0007bd7e07e10007b67bb, 0x26500077325d1437e97ea7eb7ec5ca7ed53923d7ee77557f7ef0007b67717bb2437ee0007b67b57bb7b776f1bf1d91f45d17ed00014c16d6727ec0007b37b716d16d00078b7c47df7e17e87e97ea7eb5ca7e800076f7b71fa7eb00076f7b51df, 0x5cd7ef7e57f27e97eb6027f30004fa14c7e216d6265947e77f200076f7b57ba1d87ef0007de77378b7e87d27d16717e80007de77325d1437e87ef5a914c2655397ee77579057f7f07f17e80007b377111c7f10004fa5a914c7f00007b6772265, 0x77325d14378b7e87dc1617c37f37f47e97ea7eb7f65ce7f77ca7e55fd7ee7f565053f7e27e80007b37b71687f700025d1437e97ea7eb5ce6027e57f57d95396557e27f60007b67bb28b7f50005a97f014c2657905397f40007bf7d27dd7d1, 0x22d7fc0007b37711341340007717ba2d47fb00076f7ba21175800076f7b61cc1cc00075775675700075675840275600075b75a7fa00075a75740175a0007de77378b7cd7d77f87f90007f46707c67c76847f80007c97ca6d07f40007830157f3, 0x41a8040007b44198030007b81fb8020005085951288010007647687694038000007b377112f12f0007fd7647657fe7ff0007661e35d67fe00076f7b51e31e300076f7b61c976600076f7b71fd7650007647657664047640007b822a7fd0007b8, 0x6e679570c70e3fb3e074f71b3d17963d10007647574023f375c7693f28070007b970c80600079b7922da2db79345d09e47e48d0e17946528050004150e10e100041709e09e0008038044164170004151194160007b441541641711a4150007b4, 0x7593f180a37e41c1ad1716e017100071972b3d97190007b96f080c0007b96e480b0007b823080a0007647fa7574018087598077673e73c66f28090008067647fa7574013f275976976a4028073fb76770d3e73c872a6f13d13ec8080007b9402, 0x3f676a3e86f340275980a3f180b80c7191a71a516c68414b67c17133668755742a33837e5bf3d55ac74f3c51ad50f1710007578028007647fc7fa22f17179b7922da2db80945d43175c3b93823f63fe6df17100067c7fa7576f48063363fb687, 0xb068700041509d09d0007b81c75ac0005085257ee59512f8007645aa7577fc5807fa80165080216c1a51a78056f480975c3f676a3e86f32de17167d63f33868742a38534167c1710007b81e03380005aa7577fc50812f6f48097648007fa75c, 0x80076440376a3f13f77046e36ef7063e73c93c86f86ec7053dd80670d3fb8050007b96ec6ec00080b80c70479b3c86e66f13d87040007b97047040007657fe6df0005285aa7577fc7ff17155653f3385ac43b5df09d79248d687171000415, 0x3c680f80d78c81000076440376a80079b3c67923c83e76e66f16ff3d880f0007b96ff6ff00076440376a3f73f180040471b80579b3c679c3c880d7956f178c80e3ec79279d7a371579f7a07a18050003d479680e0007b97957950007b971380d, 0x7050003f23e86f37040007643f73e73c66f26ef00076440376a8003f13f780581081170678c3c86ef7053f700080076440376a3f13f770480f6e36ef7063e73c93c86ff6f87003d76ed3dd80670d3fb6ef0007b971281100080576440376a3f7, 0x4649148d0cf8145020008047060d38140007b81cd8130004150f98120007b44188100000470b147080f00041504604600025d14349148d0cf7064c910e80500041710e10e0007b441b7060007b82362360008007647926ef76740476a3c7704, 0x3fd8065df0003fa75a7565370007b82352350008007644fa7fa75780740480b80c75976a3e94012363e870475c71980504668780f46381014d37e4168125574135020e12e247e4530a050200052825d1437006f83f93ff1ad70e5025378135df, 0x7596f272a3f675c8095df1aa80f0466875574630e137581637f48247e2dd0ce6428172e27066f90fa5020004150fa0fa00081080311a81700041243381581600041509581500072a6f225d14349148d0ce8104c810c80f00041710c10c000537, 0x70f5630004025356426f45281437956e66f13ed3ec3d872a80f71b80e72d3cb3d374f71f7311ac28f42a50d1e65f033c04b56340f1b133c0007b95635630007b81ca1ca0007b96fc6420008007644fa5287fa7571435027674033f72353e776a, 0x1513c571e3e50ed4c51510004150ed0ed0006f804a0b468a43f15128e55915100041510a10a0008108170e270648247e0cf6fc0007647575286f41aa5351ca8007fa40280775c7674013f25df23576a33c3c93c86e73dd7105633fb33c0007b9, 0x76a7192363eb6f38053936fc41628e4135ef2b34402cd44f37537e6af33c00041505f28e0007b81fe1fe0007b81e41e40007575284fa6f41aa5356428007645257fa14355733c80b7593f14013f976775c71940476a2363eb6f38056fc41610a, 0x7b90030030004168100470b146443c0986fc70f00055943425425145c6fc00041510b10b00041506068a00040b41312e12e0005575595f05ef0007b81ce5590007b81e95570007641fe1e41ca8007fa7571433f14013f976775c80740480b, 0x7ee7f51341715a94fa5998016df7648007055026f46421aa5351ca1511e45d61fe33c75940280775c7673f25df23576a5ef12e41668a10b4125f02b370f4bb4c83ed3a76f143f3c93c82cc00344f0a1818151000415805818000060096468805, 0x33c6847d55295cd7f51510007cd7c668433c00078b7d17d65aa5801cc7cf7ce23d62752813417100078b77e77f7817827e87f37f97c31617dc7d77cd7fa7577de77325d14378c7f77ca7d25aa1cc7cf7587ce7c06847c77d65807fb23d525528, 0x5c87850007717b52cb2cb0007b37bb1961960007ba7877840007bb78670f0007ba7855f00007bb7845ef0007b37717bb1225020007b37bb1913a70007b37b77bb1671710007de77325d14378b77e77f7817827e87f37cd7f97dc1617c3151171, 0x7fc5a94fe14c2190007b82192190007d97dd76c4fe55b7ea76d00014c7e216d62676c00076c76b76d40676b0007de77368478b1513a719633c7d57ce2cb78578662b23d7870007d67da7860007b67bb7b37b776f78b52628b1c05254ff1671ef, 0x77325d14377e77f7817826717c32197cd7f376d52623d57f7bf5ef4fe53f7e921900017177450214c7e216d6245ef0007737de6717c378b1513a77745025ef5f070f78477e77f78178278776b7837887f378976d52623d57f7bf5aa21978a6e3, 0x7747de77377e77f7817822197c77d17d66707c358023d6e37f35ef4fe7e97ea5272190007cd1965aa1cc7ce5286e30001517de14378b77e77f7817822197d25f07f37cd78721900078b3a75ef55b7ea4fe50c7df5f000078b1513a77745027de, 0x7f31967c04ff7890005ef4fe53f7e978800061b57f7c378700017150278b1517c17737f116161b7840007b377214576d0007b677225f2190007737de1517741712197f116170f15100061b6706e370f0007717b57bb2bc6e300078b1513a7171, 0x76d25d14377e77f7817827847897fb23d2b65267c77d11447887f31964ff5341cc3510007717b77b37ba7727bb7b676f2091ef1221441676705c83511bf58314400078417150278b15121976d7c177325d14377e77f78178261b7877c37bf788, 0x7da0007dd7d178978a0001be7ef7845cd7890007847ef1be7907bd7be5cc78800076f7b67ba1be1be00076f7b77ba1f37840007be7bd79014325d7d777335152931a6707dc1613905255fe27b27b0007b627b27b0007b739039000078b151219, 0x7f37e978b7d278a1a97f95b25857c17e676c7f900078b7d17dd25d15176d53052a7d57f90007b31a91a90007b62a67f30007b677124724700078b7d278a7d17dd5027743a73515837da7de7e80007b37ba7717b612124252a7de0007ef7e5583, 0x16d5d481a81d7c17d776c5857e67f90007e878b7d278a7dd5875b26e37ee25d52960231a81c81d00078b7d17d281b7dc6b581c0007b77ba39781b0007b534381a0007eb7ea5d481900078b7d278a7e92472657f95075027745877f9000265247, 0x78b7d27dd7d178a7e87f97e414381d81e1828207f90008207e924726558582000081981f5334fa7c482000014c7e258581f0007b37ba1821820001437e47d876d62081e0007b37b77ba16681d0007e878b7d278a7d17dd7f981950714c7e2, 0x2bb5832bc2e912224363652d1291290007bb76f5b25b62148220007bb7727ba7b57b37b776f7717b626e15736535d1d81f38203431df2c28216751681f553058924434300076f7b57711da2bd5898210007bb7b568d6943298200007e9819819, 0x8247d876d58482400081f8231824fe7c27c452682400050c81f8230007e57de76d1df3433790007e61fa62758a7cf3430007717ba2e31fa0001291c61df0007723791c60007727b776f7ba7b57bb7b67717b336535d3438221c61df1fa8207ed, 0x82900014325d1517d777382552a8277d531a1a916d55c6cc16182800078b7c176d21953f7e950c7887df5a68270007f978b8193798241431517d777335176d5078257e282637900078b5a65877df7e759982600025d14326514c53f82500078b, 0x25882e0007c77d67747757c15847e57e47e352982d0007f978b3797ca7f782882a1a914c16d82b7757c15b67e97ea6945d17d531a7c855c82c3790007b377213e82c00014c7e216d5b26247ea6e367882b00082950c8247e482a0007e97ea52f, 0x58e8310007717b52c22c200050c7e97eb7ea53f5d17e37ee5838320007f978b1a914c82b7c17c55b683022c83100076f22c22c0001517d67d158a1fa5847847df6205aa7f782c4ff8300005b27e97ea68d31a7da67d7ee82e5d882f0007b6772, 0x82d82f14c26583117183253f50c7e37ea58352d7ee8310007e481d83214c7e216d6218320007e45837ee1828327e97ea52d8320005b24fe2657c453383200078b7f937982d7c77d68318327e481d1825836745027ee31a52555623d7c47ea2c2, 0x6e37e758f7dd7d17d264961c7c981b76d6745307d58360007b37721578350007b677226e8340007717bb2ec2ec0007e57fb8326298330007e37e46e35027ee52983200078b3797c77d67f982d82f1c683176d7f758434383100078b3797c77f9, 0x7713063060007b73b38260007f978b3792197d91df1515847e41fa34358a7f722c50c5b614c3790007f978b3797d67c783114325d1517d777376d8258277e216d8338267ea22c67867d7ca7c22b665557f8367dc3790002ec5828347cd835, 0x2198381518380003797df7587847f978b2197d91df58a5aa1fa13482c6204ff7f78380003797df75878b16182c7f183357f8368370007c583161e3062ec7c16d07ca7d26435aa7eb7c058c8330007cf5827c98263068278310005826432ec827, 0x37978878b7bf7d876d7f71df1515843438370007be7bd7907e97eb7ea5d17f900078b7f93791be7587df83783883976d83b15137900076d7f71df83a34383b0007ef7846756207d683a0004ff1a918f53f4fe7e98390007b37ba18f18f00078b, 0x83783c83d14315150c2197e28285997d682800083c78b82a5847c183d50c59981d2c224761f52d50283d00014c16d81f6787ea83d00083c78b7d97d682a82416d7e97ea5d182a0007e57e47e352983883c0001715ef50c7e97eb7ea5d1838000, 0x5d56203971d80007723568400007b531f31f0007be7bd7e167082e83f00078878b7bf7be7bd79082861f31a83736a6d33907e167082e83e00077236a36a0007e75847e58328370006745cc25d8280003798283790007f978878b7bf7be7bd790, 0x7ba7727bb7b67b77b31ba1ef1d426e15736535d6748415c839713e28b6495341688420007bb7727b66705c825e8410007727ba7b37b67b577126e1573261d81232442bd5301d80007727717b67b576f7ba7b73262bb1d826e35d5841c01da1f5, 0x5836752bc1222431663975298450132215085b31531c00007b77ba7b638b2775f58450007bd7cd7c57be67481d7907e31fa7fb5298433a77d97d67de8440007b57bb76f1d921421884258f84300076f7bb7b71ef84239a39f6498420007b576f, 0x1d87be67481d8348357dc8441c07e77d87d97d652a2147e05342b682c61b8440007b67ba2772140007727ba76f7b77bb7b57711d836535d1c01f362039a67461f2bc1c00007b57bb7717b67ba7b776f7727b31d826e36535d5842141c01da1f5, 0x7407633cc4060007b96f07263cc6f93eb7477633c87260007b96f06e471f7263eb3d87327260007b96f06e43d93e16f98480007b73a38470007712f384600027b7c078b7bf7bd37983e7dc83f7c231a31f68e36a8408445aa83e0007bd7cd7c5, 0x3fb7203cf3cd7383cd0007b97153de6e83fd6e47333df3cf3cd7257230007b97127133ca70b40576e70a71479b79c3cc3c279d3c33cd4063fd6e86f37393e172371b3dc3f472f7403eb4060007b96e43c34063cd3df7368486e872673d3c93f8, 0x1537230004057c558b1fa5866227844060004057ef7846d36227be8325884050005865b37e58327be6254050003cd78378b3de7827813de00077e77f3de00076b3cd3cd0007b97127133ca70a70b40576e4063cd3cd0007233fa6e88483e13de, 0x7ef7847df5cc7d47c784067540684740600078b3de7bf7c03907e182e7c45aa76e0003de3907dc40665173639000078b77e77f7817827831fa7fb7e37e47e572372584052c62b7267d87d952a7360007b53357260007b677226a7250007b3772, 0x4060007b31a41a40003de3907747c576e5957e41fa73650858b1737cf6283900007b37b717317300078b3de84a7bd7c08443906707e182e3900005835b384984a0007fb8407878490003de7c576e3904065951fa73658b40600077578b3de1be, 0x78b7bf27b78883e7c15848467d97c57c07be7bd7902144067e05f57c231f8475aa5d284076658631f0007b67ba28540600078b65184776567539031a39000040678b3de39084a1df76e3900003de7747c576e40675839059522c7e45075081a4, 0x2c831f00078b7907bd7be7bf7c027b7e57e47e37e61fa7fb5cc52958f7dc7747c283f27b00027b78878b7bf7be83e7c182d83758484639081d31f27b00078b7bf78827b83e82d7c57c17747bd7907dc31f5297d531a7e168482e31f0007dc81b, 0x84b0005955027e750814358683e36a84a0005087e481d5846207d283e00076f2212210007dc81b81d27b78b7e61fa7fb6497ca84776e83e7c17c57366287360007e583284962583e0007e37e512f31f24c52c76e0007b677124c24c0007717b5, 0x78a5b377484d19c12f5867e57de8500007b319c19c0007d77c578b7c177472384084d84e7cc5aa84f0001cc7cf7587ce7c06df84c84e0007d278a2217bf84d5087e484d0007bf22178a84c84d00084a84684b83e50277458384c00036a7c15b3, 0x25d1437c67d567977477552985500031f12f85384c6797658540007bd6e35838530007712d92d900073681b78478b7c17c57d784f8505848518468520005868517658510006285862cb24f7fe8510007b677124f24f0007bf7d27dd7d1221, 0x7658540007cd14385667c7c67d52cb85562817112f5658550007cd25d81b7cf8567e51fa5cf24c76658b8560007c985581b1787cd25d8565fe7ee85765153112f8560007b67bb28d8570007cf81b7c924c76665158b2ec8560007b37b7178178, 0x67031a8590007ee5025295cc81d8580008535835b37ee7667651e35d285600078b72336a84a1512215838378540007367dc37978b8462d985436a8401c08567db2d900078b7c27c37cc7f885600031f12f85273678481d27b78b854351855508, 0x78481b7dc7368522d91717ca8598535837ee2ec7e76497f12b623d5252d90002d917173681b78481d27b78b7cd15136a85450812f1735956282ec8590007651e38558540008527367dc78427b2d985485625d7738595956257652d90006e3858, 0x7727b632924212133568e15326a52c8590002d927b78b73684b85200084b7e583284b0007e784b8376207d284b0007ee5026e336a84b7667651e362252e12f84b0007ee5026e378b1be7ef7587df52985818f1827ca78a81e4ff73600027b78b, 0x6757ca7f78473a36517de85c0008522d927b78b85a5837c17c584f85058482d8463908517c93900007e57e385a85b7f73a37de85a0007bb7b77b628b39a3a32955fe3a30007e37e55cd67521985b0007e58597d182d85a0007717ba7bb7b57b3, 0x14352985d7c77c619c17352a2953a35fe67b7c985c0007847ef1be77577453a5292957c75cd52a7f785d0007b62952950007847ef1be77585c85d5cc7d97d67ca5cd85c0007847ef1be77577485c5295cc7e47ca62085d0007847ef1be6e37c7, 0x39000078b3902d98527d278a2d900075878b7e61fa84f85200076f7ba7712092d458f84f0003907ef1be8522d978b84f61f7ca83a21936a5cd7c772668e2d90003907ef2d978b7c185c84f83a31f84767784f0007847ef1be3de7c577577485c, 0x61e85f00017827b2d900013483561e27b00078b27b2d914325d7cd1517d735121976d36a85439085e52a7ef7d531a50812f17318759555c2ec1786281870007b31871870008541437c772685585217385e0005085657ef8520007e576e832588, 0x7d87d95308670007d27ca61e58f7c57e761b86600024f8341cc5828650002198638640007d97dd58086300016182c7f17bc7807c27df7cc7e15cb8607c67d52cb8427cd8618620007e77d87d97d65837de86100067361e2cb86000083424f, 0x7d67d18301d81c01fa7fb58f84283000078b21976d86a1615344ff1cc86a00078b7c176d7e18694ff82c7f183657f86a0001cc7cf7ce5cb8690008645f57f72d98665307ce8680008648658665f58660008657ca8662ec2cb61b8677c17db866, 0x16182c7f18628645f57f72d90b186c7ce5307d60477db46407c86c0008627f182c1612d97bc78086c86686c0007f182c1612d93797bc78004783021907c5f54640b186c0007d17d64a886b00078b7d137986a8301cc7ce86952816186a0007c7, 0x3f98730000b487187200004a07f46787100087007f07f00087004a04a0008700b40b400081087000068704686d46386f00016182c7f178c1873797577057bc7808628645f58687d686b7db86c64268704686d46386e00041507b86d0007bc780, 0xb30b30006426fe8788780007fa7578007648753f240375c76740210e3e93eb8774b800e6f30e53c571e8780008700e50e500075780c80b75971940187700087610e10e00070641681087600076a8743c987500080076776a4048740006f26f8, 0x86f6f464286c8728730d46fe07e0b304946686c0008708760d40d40007f182c16185f8627bc7808687d67db7c18645f57ca61b8367c078c18737975770586e86b86f6f47fc8728738780b304946607e86e00087607e07e000876049049000876, 0x6426ff3f33e77676ff00087a0ce87b6f887c0008700d987b0008700ce0ce0007fa75780072a4013f775c76740280c3e97308788796f687a0004170d78790004170cc87800086e82c7bc7807f116185f8628687d67db8645f578c187379757705, 0x7678744023f63e93eb80b87771d6f328a74c3e08818826f718b2ae03656544732218b0008760360360008804e288200088040f8810004168108800003eb3d880b3f33f574c74c00087010a87f0008700a687e0008768700e087d00080076480c, 0x4150d50d50008760d80d80008760df0df0004170df0df0007fa7578007647596e74023f375c2ae7673f20cd76a6f13ed5fa0008760cd0cd00087c7fa87d87b87e5635fa18b7596e74022ae18b0007297173db2ae0007fa7578004013f787f75c, 0x4033e776a6fe3ed88600087c7fa7578006ff18b5fa4013f775c76787471e4023f63e980b88288371d79a3e679988488579579679718b0008808148850006fd6ea3d58840003db3ea71d8830003e90cd0df0d86f770e74c0d56eb72d3d5882000, 0x88a88888b0006e86f33dc88a0007fa7577647678748073f280c8773eb8886f38890008870cf88800070688388700041711a88300087c18b0d40ce79588671e88218b00087c7fa80076787440480780c80b88288371d79679a797799882000764, 0x3c86e50036e98883e571f7070007b96e96e90003f776440376a8007073c96e66f13e63d83ec6e580c7086f63fb6e50007b96f57080007087076f26e73e76f46426fd3d76ea3dd7105633fb7070007b97077070007fa7577647678748073f2877, 0x7c025d86e86c4974ae18b8894033f176a7594043f610c70787a6f28756f13ec3d17fc5075a64c82355b350814b18b0007104c84c80004167068837100008897577077107070007644033f18866e78757100007fa80076488b40388676a8753f6, 0x7727717b336014561b55c11c86e00052a5297c786c0007907ee57f86800017150223d82e61b8620007f182c16185f2d918278c1873797577057fa8007647bc7808628648685f57d17c77d686a7ca7f77db31a7c161b5027ee836832858828758, 0x31a2bc83f70f7ca6497e52ec7ef58336000031a7d57737cd78b6737d01787c981b1ba2bc0007bb7727b67ba7b576f2bc67084136036525e1ba2775cc5aa3261da6841ba0007b57bb7727ba7712bc32932e86e68435d36561f61b2d42bc0007bb, 0x7807cf81b1ba7c231a7c783f5cc7d786886e00078b7c73791787cf3608307c183f0007c981b6743600007f182c1612d91827bc78085f18b7c42148643607d87d653052a7d518b0007bc78082c7f118b7c48642141821617db7c176d86286886c, 0x8660007d876d7f785b62088e0008657cf7ce27b86788c7db7f721953088d0007587cf1cc5f564988b1fa88c0002197d97dd58488b0007bc78082c7f118b7c91612d97cf81b1ba7c286431a18286e52a5cd7f786e00018b7c97f182c1612d97bc, 0x50d50187889000071088d88f00081740a41286e88d00041140913b86e00025d1be5b350814b1ba0007bc7807f182c1612d918b7cf7c981b1ba31a7c286e25d21486683f18b00086617827b86600086488d86586681b88e5307c62cb3605827c5, 0x8940004150ee89400087476a8007643e73ed6fe6fd3c83ed0004170fb0fb0008870fc89300080c80b0e28920001be7e37fa7578007648897074033f16f272a76a7598754043f66f13ec3d17fc5995075a61ba23588f23889012c14f431891000, 0x4013f28988756f26e70e58990006f16e68978980008760e48970001be7fa75780076489148248389240275c4013f25df76a8957086426ff3fb8968757506f13ec8910008870fa8960008930fb0e26f93ed6e96f272a8943c571f895000887894, 0x4824838994023f680c75987776a4013f77673e93eb6f389d0d43c571e89e0ed6eb89f0008700ed0ed0008708760f289e00089b88589c8736f870e3ff89d0000fe89a6fe89c0008768700fe0fe0007006fd89a89b00087081289a00075776475c, 0x5638a00008700e00e00004160e07060e000080b79671d7976ed79979a88400080b80c3d86ed0007b90010010007570cd8850d46ed75c4015fa0cd0005fa6f25fa0007fa6ff8004023f680b75971d3f73e67676ed3e97008846ed0007fa757800, 0x87087609a8a40008708158a30008700a08a20008700378a10000cd7951be7fa7578007646ff0015fa8784013f787f75c7678744023f63e98840e071e7308a06eb0ed3e53d56f47fc5075a68a11ba2361ba0008804c58a100080b6ed6f73ff3e0, 0x8a22ed88676771e40480780c80b3e98840df6c38a56fd3d51ba0008a609e6c36c30004170358a60007fa7578008a10ce8a272a6584674013f78a38a475c76771e4023f680c80b3e97308780df8a571d2ed2f14572ed00079b6ea6eb3e68a5000, 0x6f33c571e89e0ed0e571d6eb7303c36f66fd6ea3fe04686d3df89168f8067513cc8a700007e04946b8910007fa75780076489240275c4013f25df76a8758956f17086423ec3fb8967502ed0007e325d1be5837fa80089189f0cd7951ba8a10ce, 0x8a86f48733f97fc0fe07f87159962e8a98ab31030b66962e0008708aa8ab0004150c68aa0008768700cb8a900089a04686d0e16f889168f3ff3d36f771e73089e3c371d8a80007fa7578002ed8994023f680c80b75987776a4013f77673e93eb, 0x76486b48c89240275c4013f25df89562e0007d67d158f7c77e325d1be82d6747be5837ee5257ca58476d7fa7577641ba86b48c8a76ff62e89240275c4013f25df8951ba0007fa25d7e31be5848a76ff7578008994023f67598773f77673e989b, 0x3f67598773f77673e989b8a86f48730e589c0fe71e3d372e72d3c38ac00089f0cd0018a609e0684658ac0004170680680007fa6ff7d162e66975c40280b7593f78894824830e262e0007fa6ff7577644013f26f27073ed4830fb6690007fa757, 0x25d1be7e37fd2355995075b288f2388b08908b100012c14f4318b000025d1be4824838a78af0008a18a206a4678ae00087006a06a0007c786b48c8a78ad0007c77e37d125d1be82d5837ee5257d658476d7fa7578006ff62e8ac86b48c899402, 0x7807e31be25d88b40618b7d17d658476d53418f13419683582d83f7c778c1873797577057fa8007646747be7ca5835f57ee7c35252b658f1ba8ac8ad8ae8af8897074033f172a76a8757594043f66f13ec3d18b17fc5b35085075b214b1ba000, 0x76740480780c80b8843e90df7308b38a56fd3d56920008a60686a08b30007643f188672a8b200025d1be7fa7578007648897074033f172a76a8757594043f66f13ec3d18b17fc5b35085075b214b8b100025d1be7e37e15255837ee8ac0007bc, 0xe071e7303d56f472d3f93cc5637503df1ba00086f8726f48738ad0007e37d125d1be82d88b4067d658476d53413458f7c05837ee1967c76928ad69200018f13419625d7e31be5847fa75780027b58f7c08698af8b10d48a106a0ce7956928b2, 0x7807e31be25d88b40618b78c1873797577057fa8007d17c77d683f82d58476d53419613418f1ba7dc8458ac7c22b627b58f7c05837ee6926ff62e8ad48d4ae0cd5fa7950014013f78a606887875c7678746914023f68a03e93eb80b8778846eb, 0x7dd88b82c1fa7fb3438b18b40001d88af8348357cd5287ce58f7dd7d17d25c96757dc8b10008348357c28425287c68af0007d876d8458ac0001341788356278450007e31be25d88b4061963a753469200025d1be7e37757907ee58362e0007bc, 0x3d56f472d3f93cc5637503df5630005f55347f78b90008698b63a77d876d7f78b78455c95287f57c65258b800024f83458a8b70005264ff2197d913483558a8b600018b7c28b45268b50007c27c37c48697df37978b7d876d7f78ac8305c9671, 0xb14ec4502f58ba0008871111110004151111110007fa6ff1be56366975c40280b7593f78894824830e25630001be7e325d8537fa6ff75780089f0cd5fa7950014013f78a606887875c7678746914023f68a03e93eb80b8778846eb0e071e730, 0x8768bc8bd0004170ca8bc00075776489d4033f16f20b43ed07f07d0b247b8bb0004170b20b200041707d07d0007fa6ff7578007647678748073e93f275989d75c89d0007fa6ff1be7e380076466975c4023f675976a3f711176788948307c892, 0x7ca1be7578007c15637c058f7e78ba8bb4835fa0cd4013f779500175c7678748a60688784023f68a03e93eb4658778846eb8bd0e064671e7308823d56f46fe72d3f93cc4ca4ca0008804ca4ca0006f858f4ca2ff8be5924ca0007b823b8be000, 0x5630004150c72f800088706b06b00088703803800058475780076456348389d4033f11106f26e70b48863ed0e58850b24ec2f62f864f2f60008701101100004151101100007fa6ff8005fa0cd3f70017678a60688783e96975630007fa6ff7f7, 0x7fa6ff7f725d1be7e38007644ca5848372f666975c4023f675976a3f71117678893e93eb4836f38920b103806b4ec4682f55634505926e72f48a66fd2f600088764f6e700041681009864646e64f0004170976460007b964e5920008872f8, 0x76a3f77673e989b75187389c0fe89a6f43cc72e72d3c32f60008736f83ff3d270e71e73089e3c371d8730003e989b3eb40280b3f67503fe7510fe74c87371d6f480670e3c30e13df7307213d37510007fa75776489240275c4013f25df8954ca, 0x76a4013f77673e93eb6f33c571e0e589e0ed73071d6eb3c36f66ea3df0e98064d64aa7c07fc5074be1ac5015361cf4d60007b94be4be0007b94d64d60004170e90e90007e31be25d88b7f75267fa7578006ff2f648d48c4ca8994023f6759877, 0x4023f610e80c7598778843e93eb6f33c571e56b7300df89f7c058f7e75014eb49e1ad12d74f4333fe21a6f75361ad0006e96eb3d86ed7083fb5360007b821a21a00089e0ed6eb5010001347fa75780048d48c2ed8994023f610e80c80b759877, 0x75780076489c1ad76a8743f61138b28986f10ce4828857c058f7e74ec2f745e4522f48ba6fd46d8a61130008768958ba0004170998950008760fd8850004170fd0fd0008761131130004171131130000d47951347fa7578007643f240375c767, 0x48380c8928930fb0b14826f37c003806b58f4687e75634ec2f54505926e72f48a66fd1ad0004171121120007fa7578000d48a106a7951134830ce8b271e7678744048071ad80c80b8843e90df8b38a56fd3d51130008a14678ab8a90d41347fa, 0x73171f3d689364249f0008870de5920001be7e349e4827c058f7e74eb49f4ec12849f0004170d10d100076440376a8008756f13ec7954040026fd6e53c589671b73180e2f70007b90020020007f71be7e37fa7578007647678748898071123f2, 0x4e38c10008700db0db0004150db0db0004150a28c00008b340d8bf0008838b30007b95f25f20004170c889800076440376a8008757fa3f66f13ec6e67573f175910c8b240425d1be7e32ed2f70d18a606849f8786977c18536913e66e971b592, 0x71b71f7963d42860008004023f33fb7677086e53f071b6fd3d43d67313d400081d7e31be25d88b8a60688784655696978987c18536913e66e971b5f259279673171f2883d68bf64272d17f8c08c128644a2860003cb0db0d58938c18c1000710, 0x7954040026f66e588853671b71f7963d43d400025d1be7e38536748c20007e31be25d88b40681b5f57f75268b91347ca27b81d7fa7578007642f64d61131ad4033f176a8757594043f67958868b26f16e63ec3d149f4832860026f66e5888536]
private def sub_c_0_1 : List Nat := [0x4652860005d56757ce7c67c158f6748617be1ad00062e7e31be25d88b4067fa7578007648b886628688e53417813418f5f52f67ca4d61131ad4033f149f76a8757594833f66f13ec8c27c13d48a606887869711300076440376a8003f66f13ec, 0x8760690690000386e506b4686e50008870a16e50007e31be25d88b40653418f13452669211362e7fa8007644d68ae2862f64832ed49f76780711280c4ec3e90b12f56fd6872f445c49f0007fa7577648894033f18757593d42f60008a609e068, 0x7fa76788980748348280c4ca0690007e31be25d88b52669211362e7fa75780049f6ff00348d48c4ca8994023f675987776a3f77677513e989b87389c0fe89a6f43cc72e72d3c30360002860010036e506903609f46600300087609f09f000, 0x5267fa7578004d609f8a20d48a189f7950ce8b271e76740480780c80b8843e90df6c37308a56fd3d509f0007fa7578007640694033f176a8757594043f68868b210c6f13ec3d17fc5075945b680123588f4c82382ed2f78b04828a687856909f, 0x8846eb87d71e7303d56f472d7fc3cc5077501ac6c30001873797fa78c7577056ff7bc78018b6927e31be25d88b80048d49f4ca8994023f675987776a3f77677513e989b87389c0fe89a6f43cc72e72d3c34d60001617c347e49f0007c053418f, 0x1ba8b562e40678c1873797577057fa8007641137dc88e53452683517813418f1ad7ca8c27c15848370365827c009f4d66c366906975c4033f676a0360007fa6ff75780089f5fa0cd4013f779500175c7678748a68784023f68a03e93eb569877, 0xe93c36ea8010008700eb4d600078c1873797577050034d61ad00078b1135c97dc16167552676d11300025d14378b52a7f75c95cd7dc1130007d209f5f553481b88e09f00018f1787d27dd8ac5f552a40609f0007bc78018b69225d7e31be88b, 0x7d27bf09f1137dc88e5348351781345d57ce5821ad8012868ae6e50028753f24037046f37676423eb03600018b78c1873797577057fa80048d49f4aa2ed8994023f680c75987776a4013f77673e93eb6f33c571e50189e0ed4d60e571d74f730, 0x5cc1ad0007fb2b618b7bc78009f2197dd7d91515847847587df88e8b609f0007bc7805261137f709f00018b7bc7807e31be25d40688b1ba62e6920362b65255dc7c60360007bc78018b69225d7e31be88b1ba8b540678c187379757705764036, 0x7673e975189b8738a889c0fe6f43cc72e72d3c32430007b57b37717bb7b67727ba7b776f2bd1da32919114516852558a24325e1bf35d6205831f31bf0007bc7807d13794ff83076d6920005027ee5251ba0007bc7802197f5151584525784171, 0x7644033f16f23ed07d0fb04804a07f46d25e0004170480480001873797fa78c7577056ff09f83f7bc7807c718b2b67587df6921965258570367fb7d17d61ad7847756747ca5f583513458a1bf78880048d49f4ca8994023f675987776a3f7, 0x4707c0a16fd04686d68c0a10007b968c68c0007100a10a10008108171120e270647e4ec09e0a12db2de4610a10007fa7578007647678748898071123f249180c89204707c8934ec4646f32de86606b4548a00008878018660004160c9810801, 0x83513458a1bf18f73678878c1873797577057fa7646ff24368c4914b48823f16f25fa7072430007fa8007678894048070cd79588488287d71e8820007fa6ff75725e89d8a00a168c0007647578743f27677fa80780c3eb6f38003e980b889491, 0xce4536684918a33cb8a88913d804671b72d80e8a50006426ff04686d0d48916f18a80000d47fa7578007644031108b22dd76a0ce4ec3f64918998a500009f83f7bc7807c718b2b67587df6921965258570367fb7d17d61ad7847756747ca5f5, 0x6424023f370975c7674013e76f272a3c57090007097113fd70900081180d7143ca8c30003d86e971b80e8b68934914b45920d571f72d3d68c20006f97313c58b60007fa7577643f175980040376a4048758868b23f66f13ec3d16e67958a28a5, 0x6eb0008a00a10a10007fa48d4914b471176788280780c7110007fa7578007644033f18a576a8757597072f64043f67958b287875c6f16e65df3ec8b63d18c20d57086420d671b3e63e07217093d671f7110008c378c7577057fa80076480c708, 0x77077677000045c4702ce8cb0008c88c94728ca8bc47b8c80008178aa0cb4728ca0004170638c900047146d8bc8c44728c800040b40f5598c70008804138c60008768c48c50000648178c400087028e8a00006f480670e3fe3ff3e074f6eb3d5, 0x44b77800042947017d7770007b47b841b41a4720ca47143b46311a45d77a8cb77042b77617d2054294321ea13a13b41c23b1cd41343a4272d327025544777600040741017d2ce4707760007707b87787797700007727b57707777700007727b5, 0x77815945b8cd1ec2064708ce0004104071388cd0007b82038cc00046f45b2d28cb00043b42b7787790007b44157b87727b611941a41b11a4724630cb0ca09547b45331825041344c23b1ce77777840743717d02a44b7780001ec4404472062b4, 0x8d400046743f2768d30008808d18d20004134548cc8d10008767798d000043b8174168c78c88954634728ca8bc46745377631825044c7791594548cb8ce4212b48cf44b77900041717e40c11a0c97068cf0004174162d341370611a8c78cc776, 0x71e0a18a20d487f8716587956eb7308843f90df2e24eb8a38a430b3104572e20006234672e28a08c58c68d08be2368cc8d25c636c3854378d64691ec2e20008768d58d60008d48178d528e8d50008d48c447646b8bc89547b8d50004404688d3, 0x7df73669283519613418f5251bf58a7758576747ca5f52437118a747e2e24033f18a576a8757594043f67958868b275c6f16e65df3ec3d18c27086423fb8967501bf00047e7fa7578007647678744048073f280c80b75987775c3e93eb6f33c5, 0x8417ca2e20007cc7c47c37c278b6707ca7c95c95f57d624f8576495257f124300018b2b67bc78009f7c71ba7d17fb1bf82d5837907be7e08287dc1bf00009f83f18b0362b67fb7bc7807d17c77d61ad78c1873797577057fa800764784788758, 0x8d80007fa80068c7cc80c6424023f304686d8a87674632f62dd8d709e2db4607cc00083f8aa4128d70007b820283f00080073604707c2f60fb46409e8782db0b16577cc0007fa7578000d40ce79589c8b27674048073e98847300df7360005f5, 0x4f94f90007fa7578007640697073f17596f210c2f62dd8d809e2db30246045d8d78d90007fa75780076480c7086426ff4023f33fb75c7674013f28092dd3e772a76a8750ce6f13d410c3ec09e8782db8d874f4603023cb8d765d65d0007104f6, 0x87f7678743eb2368da8db0008804c98da00048247e7fa7578007cc65d8d90cd7952de0ce0e05fa40175c4023f68847cc0000cd7fa7578007648b271e7678748828073e93eb3f24b480b75975c6f36eb2de8c64f92392de0007b8239239000880, 0x7cc0007647577fd5077fa80006940323576a87588f3f62386f18b03ec8902380007647577fd1437fa8db0697073f123575980f8dc0007647577fd7fa0cd8db0ce8b27678748073f223680c7593eb87f8da8db0007647577fd7fa6ff5fa4013f7, 0x7fa7578008994023f680c75987776a4013f77673e93eb6f304a3c571e89e5010ed0e571d7303c36fd04686d67e04a00040280c3e93f675189b87304a07f0e568104a0001437fa75776447e4827cc5957fd5a65948dc68c23873680c8a8402, 0x8823f16f25fa7072de0002b67bc7807c735177324386a13415176d7d714318b1ba7d67d17fb78c1873797577057dc7cc04a48d4838dc59565d8d92de0cd0ce0e07955017967976ec79867e79979a0e00007983d867e0007fa04a2ed4ca6ff04a, 0x3f67958868b275c6f16e65df3ec6803d18c20a10007086423fb04686d7508918966800007fa7578007640d48a589c7678748073f280c80b75987775c3e93eb6f33c571e6eb3f974f3fe6f774c04907e68067e0007fa75776448d4914b47116ff, 0x75776464265d65109c4b27fd68165d0007647fa7598077672353e780f6810007fa76788280780c68000086f68c6422de0d46fe04907e0b346667e00004707c0b14642de0001ba7fa7578007642de04a47e68c67e0a14033f176a875759404, 0x4914b46804033f165d6818750cd6f270765d0006816f47577646803f17597fa80040376a3f675c5df4047958b28866f16e687c6f23f08c26810007577646803f17597fa80040376a3f675c5df4048093e787c6f287a8757956f16e63f08c2681, 0x7d61ad1ba1bf1437731513517d752924376d79085786a1781342e27dc0e07580a17ca65d04a48d4914b46804033f176a7594043f667e8b28866f168187c3ec7083d10e80e76e909f0004150e70e70008750cd6f270767e00014375776447e67e, 0x6f13ec74f3cb6e63e63e07217093d671f1ad00018b7bc7807e414318f5341cc85724f8b758f7c17c27df85352514414400009f03618b4917e418f4ae5347587df24f58f0a100003618b78c1873797577057fa8007647bc7802b67fb09f7d17c7, 0x2e20007577640cd0697074033f16f28751bf00080c7fa7083fb76475740275c3f276a8006ff8756f13ec6f65df7504016423f37673e772a0ce8781ad6e971b3d659271f1ad0007fa80c40275c8097574017648003f37673e772a7083fb3f276a, 0x662438682430001bf7955341ad7fa75780076476a8744043f63f18b288675c6f16e67596f23f03d80ce3d171b7fc59250771f1aa0db0db00072a3d871b6e980e7313d672d5352e20db8c18933cb8134c80db00088710d3cb000482483897894, 0x7577644b46806814033f167e2e20007bc78003609f14452a7c718737978c75770518b48d0a11ad7fa8007641cc7587c05341965297757ee1bf7950db3f240375c7670694023f610e3e98db80b75988450887d71e5016eb7fc5074b31284b2588, 0x7bc7800a176d7f71518458b44a85802431cc7ce88c5280032868ae6e50028753f24037046f37676423eb0020007bc78076d1518b47f784537983058f7891fa58424300009f03618b78c18737975770548d0a11442432e213424f5340a10001ad, 0x5353c571e5010ed0e54d689e73074f71d0e93c36ea0a100040280c3e93f675189b87389c0fe89a6f43cc72d72e3c35350007fa2ed4ca6ff2ed0000032868ae2ed2f64822e20008635347d87f75805d57d10a100009f18b78c187379757705764, 0x18b78c18737975770586c77579085786849f5347738a78456747ca24300018b78c1873797577057fa8007bc78076d7f73a72431518451cc7ce7cf7587c088c8b45280a15847e42e249f48f2ed8994023f680c75987776a4013f77673e93eb6f3, 0x30b24300087286f65d00e07e0b346604900e0006427646fe00e8753eb40376700e00007d0b204846565d0007bc7807c718b1711965341cc8576925c87c22e20007bc78003652a7c77dc2437741713516742430007c37dc7bc78003652a7c709f, 0x78c1873797577057fa8007bc7802432e286c7907ee8575348351781346497ca00e58a8697c247e8994023f610e80c80b75987776a4013f77673e93eb6f33c571e5010ed0e589e73071d3c36fd6f66ea6870463df6444638068a37fc3f96404a9, 0x49f7ca8ad8586447c04a77c27c386965d0003797bc78083083513458a64400009f0020a103614452a18b7bc78049f6405346928577c386c2e249f00017813464958f7c364000018b1cc7cf7c05345f519649f49f00009f0020a103614452a18b, 0x3614452a7c778c1873797577052432ed49f7ca85865d64486f2de6422430007c04a77c27c386965d00000278c1873797577057fa80024365d8994023f675987776a3f75357672430002437bc78009f0020a103614452a7c778c187379757705, 0x40389d0db00024309f0020a103614452a18b78c1873797577052ed49f6442e22de2de00086f2de6422de00009f0020a103614452a18b7bc7806405346928577c386c2e22e20007641cc7587c05341964820690db40349f0007bc78009f0020a1, 0x4ff7c27855287c60db00015118b7e418f5847587df4ff0a100003618b7bc7800027d87d67868b552a18f5344ff1cc00200009f03618b78c1873797577050020a114452a2432de0db6442e200e8ad0020007641cc7587c053419689f1ad0db736, 0x50c5673382e20004170420420008700440440007c075878c1873797577057fa8002de65d8994023f675987776a3f75357672de00075776489f89d5fa3f12de0007f588b5297e32430007c27c38691440006448b70db83513458a0db00018b, 0x7d90db7580a11962437c78451448377c009f18b78c1873797577052de49f4824a71ad73649f0007fa7578008994023f680c75987776a4013f77673e93eb6f33c571e0445010ed0e589e69973071d8a33c36fd6f66ea68704246355e2e21ac49f, 0x2380008870de0de0004168100fc0de4830de0001967bc7800022197d90db1441517588377c00a109f78c1873797577057fa80076449f2ed4824a71ad1bf8897078930fb4033f18b276a7596f23f63d475c8785df8b649f0007bc780002219151, 0x6a8b271e7678748073e93eb3f280b75975c87f6eb7fc50c8da5b68be14b5bb55e0001bf1ad7fa7578007640697074033f18b276a7596f24043f63d475c6f16e60d106809e8785df3f03d84518b63d16e971b0de7fc71f5b658c8942383044b2, 0xdb75888b1fa09f83562b1961448377c00a118b78c1873797577057fa80086949f4a84831ad1bf7952388db50855e5fa0014013f70d106809e75c7674514023f63e980b88487d71e5016eb4b27fc30458c0010004838db1ad7fa7578007640ce, 0x49f55e0007361ad49f0007fa7577642ed4824a71ad1bf8890fb3f17593d40688a68786972380007fa7578007644a84831ad1bf09e0694033f176a7593f63d46f10688a68783f069709e0004831bf6c38db55e50809e0007bc7800022191517d9, 0x1873797577057fa80083519684562b2437c700109e2382de55e65d8994023f680c75987776a4013f77673e93eb6f33c571e5010ed0e589e04473071d6993c36fd6ea6870426428bd8a947400100087064064200041670681509a47964000089f, 0x6f14d84c12991ca44a2380001cc18b78c1873797577057fa80065d48f8994023f680c75987776a4013f77673e93eb5356f33c571e5010ed0e589e4d673071d74f3c30e96ea09e0007bc7800022197d90db14415175888b1fa8377c00a109f78c, 0x3ed0b429829a0b244c06a0007fa6ff8007644ca89d8994033f676a2380007fa49f06a8a10d446789c8a98ab23876724380780c06a0007fa7577647678748073eb3f27598776f387f3c571e5b850180a4c02430007fa80076440311076a3f6899, 0x6f30b14023f688803806b75976a4683f71115637674d84c12971ca09e0030007b95fc09e0007bc7800022197d90db7ce1cc18b00152809f1448641517588377c07f503678c18737975770580076409e06a00389d23888c4033f11105fa6f24d8, 0x2197fa7578007647678748898071123f280c4d84c18932977fd6f34c05b66e506b03888c2380b143c06b00088370608509e46e23800041606281009e0004170610850004170850380002ed7c07587d97f57fa8007646ff00366989388c75c72b, 0x64506a0007bc7800022197d90db7ce1cc18b00152809f1448641517588377c00a103678c1873797577057fa80076406a2ed4a700306b4033f176a8757594043f68b288610c75c6f12f75df3ec3d17fc4c01ad8788938b60030007c07587d97f5, 0x8b25fa0ce0ce0004a81ad7588377c07fa7578007648897074033f172a76a75967e4043f610c3d475c6f16e62860688a68783ec3d888c4656973d17ca8987c77fc5f206a58c4c830e2498be06b5e14642c424300043441341609881006b0007b9, 0x1fa1440018645280034a84831ad2438db0cd7950ce7678746804048073e93eb3f280b75987788475c87f0df87d73071e5016eb7fc8da5b658c2394f97503fe6f75363d56fd72d0d10688a62e44b269730482d6415b33750010000cd7577643f1, 0x20007bc7800022197d91510017f700358483a0010007bc7800022191510018b43a77f77d97f509f0367e41fa52958f7c788c88e7dc0030007bc7800022191517d97f509f03618b78c1873797577057fa8007640a10db1cc7ce7587c088b837, 0x7c75257908680e00360000017d531a18b7bc7807dd7d181c52676d88e1510030007bc7800360017d27dd7d11135cd81d7dc81b52a5f576d7d824f15100300100078b7d278a2b631a6490027c981b7c185b8536740030007d17d267581b7dc649, 0x23d7c47bc78076d7d85807db7d17dc88e00300018b7bc7800017e57ef31a7d500303688b09f5265dc76d7d81cc8b700100031a7ef7e57bc7807c782d1ba7da7be7e061f7dc09f00000131a7ef18b7bc78025d7731513517d72bc76d2197c3526, 0x78a7bf00182e7c423d8658640367e77e65837c509f8677ce2cb58203600017813415178b8ac6276d07d67dc09f67509f0007d531a5d56b51cc1617c352623d82e58209f00000100382e7c423d8657bc7808648457db5307dc7d567503600082e, 0x3f280b75988475c87d71e6eb7fc50c5b214b0cd00018f1965080a10007ce2cb4ff58283509f00000100382e7c423d8657bc7808647d27bf0367c157f09f5305d51780360007bc78000182e23d7c48642147ce7d58365cd7dc09f0007bc7807d2, 0x7c018f1967fa7578007644a84911ad1bf0cd8897074033f18b276a7594043f66f16e63ec3d83d171b7fc03a50c5b20db0e014e0cd0007b95580e00007b967f0db0007c018f7581961bf7951ad7fa7578007648db0ce0a15b37678744048073e9, 0x3e93eb5356f33c571e5010ed0e589e73071d3c36fd6f66ea68786d3df4636d48068a03273cc3f95ec5ed28424300055e8bb1440007fa8007642ed47e4820691ad1bf40307c0b176a4644043f603a6f16e671b3d81130001348355827587e5853, 0x18b03609f53024383518f68452a31a0360007bc7807c103600100382e7c423d86586421418b78c1873797577057fa80053083517819613418f27b5825d552a7dc7587c07ca31a7da7e70cd11314447e8994023f680c80b75987776a4013f7767, 0x78c1873797577057fa80076483519613418f58286c7587c031a0cd04a47e4821ad1bf24306970707c8930fb0474033f18b227b76a7593fb4043f67503d175c53709f0007b968827b00055e0ce89d24300000100382e7c423d8657bc780864214, 0x3d475c6f16e68785df3ec3d88b63d16e971b0de0d571f72d3d60de0007fa75780076404a47e4821ad1bf2430698930fb4033f125e8b276a7592f63f687875c8b65df0cd0000017c482e23d7bc7800367d17d65807c186818b00309f7c7864214, 0x3ec3d88b63d16e971b0d559272d71f3d62430000017c47bc7800367d182e23d7d65807c118b00309f4ff7c057f5027588687c786586421478c1873797577057fa80076486c31a0cd4a84914971ad1bf6804033f18b28860ce76a7596f24043f6, 0x7644033f176a7593f610c75c2844c07fc8096f42840007577643f17597fa80040376a3f675c5df1ad70767e3d48930fb25e72a8788b62840007fa7578007644a84974ae6801ad4033f10ce76a75967e7074043f63d48b26f275c6f16e68785df, 0x80c80b75987775c3e93eb87f6f34c03c57fc71e6eb28000000e8ad00e0007fa7578007642847678748898071123f280c4d84c107c8930477fd6f34c05b228008329911200088729829900046446980168a4402980004150830830007fa757800, 0x57f5022ec0de7e424300e2ed89904a4023f631a75987776a8a73f75357670030007fa75780076447e11200e6492804030ce11076a4d84c13f67fd8a84c05b225e0830d48a227f6f143f8918a000e0007fa75780076476787489d8073f249f0d4, 0x87f87d03603c71e6896eb3fe7fc7508da23904a00087603c03c0008760700360000037cd00182e23d7c418b69258213400e00000182e7c423d8657bc78086421418b78c1873797577057fa8000030367d17c77d65807c186809f4ff7cf7587c0, 0x7c486414315176d7d786886c7d531a7ef7cd18b78c1873797577057fa8007647d17c77d600e7c00cd4a84911ad1bf04a06940376a4043f66f16e63d871b03a06e0db00e0007951ad7fa7578007640ce7678744048073e93eb3f280b75988475c, 0x7fa8007644a84911ad1bf04a06940376a4043f66f16e63d871b03a06e0db04a0001787cf55c07009f83409f00009f76d09f0006845aa7d109f0007b77b37727ba7b577153012314516868435d6206752bb0700007bc78000335100121482e23d, 0x71e5010ed0e589e73071d3c36fd6f66ea0cd68786d3df0e944f8060ce7fc2ef4a94be5903022374b00010007b94ea0ce0004150f30cd0007fa7578008994023f680c75987776a4013f77673e93eb6f33c571e89e0e571d7300df0690007ef143, 0x1873797648007577fa70518b0017c423d82e2148648650031437cd1513517d776d86886c7e57ef31a7d52bc7dc00e07009f1345d55827ca7d27c07876e37e704a11314447e8994023f610e80c80b75987776a4013f77673e93eb5356f30693c5, 0x37bc78086c7e57ef82382f7e914c53f09f0000010037e481d1820697e214c16d6210690005564fe7ea06900077450257f04a0007bc78086400100325d1431513517c176d86857f82586c6e35a631a7ea67d00e0003de0150030007bc78078c, 0x57f6e306931a83209f81d1826747ca0d40de5a668d7ea06900014c2654fe6027eb0de0000010031be21482f14c2655330d400000100309f1be82f82314c2657ea52d09f0006e300100306909f7e31be2148231ba7eb7e97ea1615ca069000001, 0x37bc7800697d18647d281904a76c7db4fa16109f00004a7bc78006976d7d858006900000e7bc7808640010030697c15807e77e67d609f7eb8198297ca7e26436507dc0690000010037f08241821be7ef52a09f00000e7bc780864001003868, 0xe00000100300e7f97bc7807bf7887be7bd79086483d14382550c5817e20690007bc78086400100300e04a0697d27d178a81909f7c15b214c4fa50718200e0000010037bc7800697d18647d281978a04a00e09f7e67f281f18250709f000001, 0x7e57e47e35ce52b7dc7e276c6437ca0de0001be7ef7845ce0d40000010037bc7807f73a77d876c0694fa7e97ea5325277757ee62e31a09f52b0690007e414381d61f6207ca09f0007907887f95325b62650690007bc78000e7bf06976d7d8580, 0xe82c77382e0010037bc7800690de7e77e67d97d652631a0df1101127880690004fe58c7e21120005845b67d814c4fe1100007ea82969414c0df00000e82e77382c0690010030de4fe58e7e20de0000010037bc7807eb7e97ea0d4837584, 0x53382b14c7ca82f8197c700e00000e77382c7bc7800697c12190de76d0010034fe7e214c58e7e77e66300de0000010037bc7807d27d17bf78a7e88194fa5b214c0de00000e82c0010037bc7800697d27dd7d17bf78a7e88194fa7f276c7e6069, 0x1ba11000000100300e7c47c27c30697e17df82c18250777417170f0df00000100300e7c47c27c30697e17df5ca16d52782c18250777417170f0de0007eb7e97ea5ca0690000010037bc78000e82e77382c0697c176d2190de7eb7e97ea7f90d4, 0x14477382c5b281f1107c17e66436267ca16100067261d2c214400000100300e7c47c27c30697e17df7bc7800de2652471137ec7735b281f7c17e58216940de00000100324726500e7c47c27c30697e17df0df1105945877e47745071130006e3, 0x4fa0df00000e7f12b623d0010032472c25270de0000010037bc78000e7c47c27c37df7e10690de2c21610df1131105947e47e35071827e85f000e0007c77d13a78385ef53f7f51820000010030de2c200e7c47c27c30697e17df7bc78014c16d, 0x6211510de00000e7f12b623d7907bd52511300000e7f17fb2b623d0010037bc7800de1137907bd7be7887bf5255993a735182a0de0000de00e23d2b67f11107fb11359411300000e23d2b67f11107fb7847df4fa0df77435161f1130001717be, 0x15100000180d1130000018110de0000013cd00e0000010110030007bc78000100300e23d2b67fb7f11100de7eb7e97ea0695277dc7e214c5ef6506217ca7f600100000e23d2b67f11107fb0010037bc7800de7e214c16d5ef1135945877847c1, 0x7b820317b0c740b2430004150962390007b81f01f00007e97eb5f12140007b820f20f0007b81d51d500016d14c76c67a7d61bf0006507f67ca1ba0000de1ad1ad0007ab79c1ad00078b01118b0000018c31870000de7ab1610001130de3ca, 0x964542d346c15e15842b2e40004157b41190c609541a41b43709947b4382042de00080381047242b77706147142a17f2bc00013529a2bb00077015877a28443b29a00025e4162394544682804674532d328400083f17a40a28000041524325e, 0x1190c641b40b41309a46c45305f2d347624317e4292e40007b44157b82e443e46641841911a41b0c74760604690964342ed46c2d34124532022ef00027540e15e15842b2ed0007b87b441546646423b2034761e94692de41841940a41211a41b, 0x81770623940a81081645446831806229a42941e2f664615b43847d26f2f729a00043f4221802f70004642e417d2f60007b44154644662e44722ef41841911a41b0c90604762e40004157b411905f41b46c09a2ef0007b44154664642e42ef, 0x8d007435131d37947172238d79d3d40008760433790008768c93510004150740740008700d23270004150d20d200071031a31a00081681740a86e80d8113ca71479b2101d729a1d531a00081770623940a8162bb2bc42b2f829a4544682d329a, 0x42b40977020877a8161354ea00080d8113ca71440e49f2834434ca0007b840a40e1cd49f0004160cb7064030004674532ba3f90008aa2803f60001bb1d541e3ed0007b81bb1bb0000011130de1871611ad20f1d57752141f046331a3278a348c, 0x28344a5350004ea4f943f50100080d8113ca7142812834434f900080d8114ea8aa3c083f8108034ca81611a17a70641e2392814684540622d344402b4ea00041e42b18046643e2e402b02b0007b677202b02b00043b4724038108034ca11a180, 0x8047068c74530ca1b847b42b0997787765900007065588c455e00041780d8113ca71479b70606381753644581543f42228246d4038aa09944a8c718147d44e02e5580007b677202e02e0008178154670cb8aa5355360007b97127133ca714281, 0x5f00004174162392f88105ed4544684292d317d8164534648be15e09743943a47c0265ed0007b876f7b70260260007b441541841911a06141b42a0c706217f4755ed0008151584ca5df00043b5902bc77015877a45313559000047243b416815, 0x8100c92f846f4474485fc18015e46764100041781040a8be43425445009715b46e42c0615fc00081180d35a2593ca71479b41e43b28455e4434ea25b28228346744c5f05fa0004174ea4660ca7064162394ca46f5902f84542d34535df42b5ed, 0x81865d00041780d8113ca71428343f4ea11a64570623968a46f65d00041780d8113ca71479b2822834450614444642726450005fa81180d35a3ca71470655e81728e46764140325b46664400042143e80d8112f728153644370641623981868a, 0x67e43c81018044a6454522d167f6808be43a6800001ee2b41d32531d04454301ed09743168000040a41213b67f00081780d8113ca71440e40a42c2835358be40d20815b43a67e00065d64166900080d8113ca71428343f4ea81081765d7060c9, 0x4176445fa8182f84168100c981768a23981180d35a25946766968168835068046c4090970214384398be6810007b876f7b502102100080d8113ca71479b28228344568800081781179b40d44a68018046e42d25a17f449681000417350473464, 0xc92f844868168968c8162cc45c6928cb35b25b46e43845a40d44a3196c34111ed25900041728e68934f81081740a67f70618041123981846f0c915e47a09747b4382076c300025413c4236920007b840a40e1e81cd43b68c0007b81e8689000, 0x64423e77a77042b68145315e46f43a4660624291b917d42a4642b80974604312075fa00083f18047268100041e43b15817a45364400081623938980470645311a83f8104720cb5fa00080d8113ca71479b25935a5fa64441623981868a810817, 0x7b441511941b0c60cb45e6e50008168116d442243f64468123e42b77a77068100080d8113ca7148132834436d400081680d8113ca7146893255fa4168157064530cb83f4725fa00081668980d8113ca7143255fa8be79b81080311a7064ca, 0x40a4126e945217f18047443d4654750970c70c94714504772cc09645d45b01725242344b02901700041511940a15e15d43846e23c0984376e90007b37b701b01b00080d8113ca71479b83f43b47181323e4224456e545e2828031800ca40d6e6, 0x7b441511a41b1194110170296e945243e15d1ee46546e46d0c809609815e47740e0c72764400170007b84151191d340e02945215e15d46d46e1e809646a6e90007b841517f2084744751e80c74710290007b44157b37717b611a41141b119, 0x5fa81680d8113ca71479b6813242b96e645343f47481581328381080341e43b64411a0c842d41140d47301b6e901b0007b406111a41b0620176e915d0974662cf1eb4306e90007b441511a41b06206146546e0c80960984504772cf0c74766e9, 0x1966eb0007b95055050007b95a75a700081180d20f3ca4ff50047f0fc6f36f91ae4fe6e66eb5b08351ae0007b95b05b00007b970a6eb00081180d20f8be3ca3fd6818487eb7e97ea5a87ed6e60007b97016810007b9500500000415034034000, 0x3ca6ec6f970b83583448150505a6f65a85a73d96f47dd7d15306f600080d8113ca7be7bf6cd0106f43d91c60fc6e86cc0bc17249a6f60007b96fa6f40007b96cd6cd0006eb7bf0128354815051176ec00080d8113ca5a85a70f03e147e6eb505, 0x1db5d56eb0007b81db1db00043413980381011a70680d8113ca6eb6ec7bf5b06f46fb1173160fc2fd1a34814f81b76e600081180d20f8be3ca1ae6f65b15b06eb1177be7bf4816cd0100121a93e16e83fd6e65031ae0007b950350300080d811, 0x6740a781d7844ae4907e36f60005a85a70f019547e6ec0006f45ab76d6eb0007b95ab5ab00043413980381011a70680d8113ca6e66f970b5b116b1a383548150505a6eb5a85a70f019547e6e60008347be7bf0106f47541c63f029e6cc753826, 0x81180d20f3ca1ae6e66eb6f61154bc0fc5ad6fb76d1ae00011511776b5b05058351150004151151150006eb43480d8113ca6f970b5b11278354815056ec7907bd7be6cd0e80fc3d96e86f60101c66cc0bc1727eb4806f60007cd3a776d1d8693, 0x3d96f45007dd7d15301ae00080381011a7060f02f03cd7cf80d8113ca6f36f93e16d16eb75768140110b30e4f26ec0007cd7c075822c1c65b26eb0007b96d16d10005a780d8113ca5a80f047e6ec3a76fb6e60008be43413980381011a70668a, 0x79b3242b91ae83f6e545e81080320811a4116e600081180d81620f8be3cd3ca71445343f47481538981328381080343411a0c870641140d45f47381868a1eb0172f846e42e42042d44809713918e1ae1cc7ce7c05a85a70f047e19619b6e66ec, 0x4530cb83f6ec5fa0008be80d8113ca71481080311a70623981868a4340c92f845c6ec6f643f8132834484472546f60006f62086f600080381011a41140924043e44718025449f4486f600043e45e2406ec00081101b2b70345fa81680d3ca714, 0x80d8113ca71479b44528240d18045e45217a15e42a46d15d6f700070643f42280d8113ca71479b81868a2f818145e18040d42f2823244456f600080d8113ca7142412e12df2ba6e543f6e600080d8113ca7148165fa01b2b76e66f6416815706, 0x9742e4500172cf6fa00080d8113ca71479b8aa3c083f81080340a11a17a70641e42a23928146844506228242940d1b96f600080d8113ca71479b5fa2412e12df2ba6e642243f81080311a6f66f706132444402b77017a77a43b5fa00043f422]
private def sub_c_0_2 : List Nat := [0x45311a0ca44c47b2820994217763187784ac15946f45445b8cd1ec2064706fe00080d8113ca71479b4ea3243256f643b2814224452826fa8174168150cb80446d0998c718147d44e2706fd00047170640d4162398108030c847006246846e181, 0x76f7b811941b41a0c620323b41e4291ce70546609a09915b43847b4644370247070007b440f41b41a0ca17d44d43c46427115c47c70500046f2d34ac4548cc6ff0006fd80d8113ca71479b43b1bb28143f32547259040e4168150d28047068c7, 0x6cc6497ca70a0007b876f7b70240240007b37b701c01c00081041670681570709947b0ca43e2e470970700015b27240c70900081545341670681180d0d243f3ca71479b4660ca44c2824431bb8c76ff2701594477072d34ac7070004157b47b7, 0x13c2d342747601c40702443970a70b7907bd7be61b5022ec8365820101c66cc7eb16d5812c224752d01c0003cd57f6e35027ee2ec5828360101c65a67eb7e97ea61d52d7e270b0003cd80d8113ca7cf7c057f2ec61e6eb7577030103b637f7e7, 0x2701594477112d372b4ac01c0007b81ce2031ec44072b0007b47b841a41b11a4074101b970a42a1ce2032ce40f46113971100040b41313970a00081081545341670681180d0d243f3cd3ca71479b09947b0ca43e28270947a2de8be20f4ac40b, 0x27370700042b4ca8171b870642f2392d34546ff00043f01c11a7064162392f84ca4544680622d38164538be15815e43a42946617d46409747c43902601c00043f80d8113ca71479b8104168150d270645370701c4660ca44c2824431bb8c76ff, 0x7071ec4373727cf7c057f2ec61e6eb7576817033817365a66ff0007b82317360003cd80d8113ca70b7be61b2ec83658201078d6f46fb1c67113726cc7317eb7915a97922253720007b82252250007bb7ba78f7310007bb7ba78e7110002e4441, 0x32547446743f81538928181081741e0c870625e4734680626ff00041780d8113ca7146ff2812834436ff0006fd43f5fa6fe3cd80d8113ca71479b01c42b42125e28244c5df4536ff4167060ca4664760992d34134548be15943840f8c74421d6, 0x7514452822391ae1ae00080d8116ff3233ca7142835367062391ae75100041780d8113ca71479b3246ff32303441681868a8108170c946e40d0974644502cf01742e42d1814671ae15e13c45b1ae0004175fa80d8113ca71479b6fd6fe6ff324, 0x4177068170cb46609943e11a47618140b42f8be7094384372e401f1ae0007b876f7b501f01f00041780d8116ff3233ca71479b32475143f4224452821ae7068178150cb8aa46d44a0998c718147d44e02e02e00080d8113ca71479b6ff323324, 0x41780d8113ca70681711a53681543f4220cb8aa46643e09946d1ae5577514ac40b43913c2cd18181645945e47c3194ab45c02802800076f7b70280280007b94ab4ab00041770609911a5574ac40b13c2cd45945e31945815c27240c751000, 0x2814ea3ca71479b59001c23e77a7705ed7068c78170ca81544c47b45323f0992e113c4324134610270270007b876f7b702702700080d8115fa6ff0341d532302e02841623981868a8100c92f846f64543e4214472f72814485fc18015e46702e, 0x68170334a3b737f6725ed00044b47a2724ac0008152ed2ed00041781179b80d43e4216416c34ea44328102740e4168157068c74530ca44c47b0994ab2d38ce45446115923f01c77677802700044746f2704ab00041780d81143e4216416c3443, 0x6cc6700c27bd6e307001128d2a61e37658556d32a60004315885c42db2a600077237428d0007c70706842190700007bb7ba7b77b628528d39739f3b32a65fd2850007ce7cf6eb6735fc0007c681a67067d17114c5565fa00080d8113ca7577fa, 0x8100d23c147245302e3cd2d34762f825e8cc70641e42b40b0991bb01c70913c17e2e442740718d2044392704465ed2a61c637401c0003747be5a67eb7ea6723740006cc6707eb7bd5a63740004173cd5fa5fc81179b6731787c981b285826481, 0xb76344990ab39f0004150b70b70004177be5b27ef1be1715876e37ee8325e36380a90b948639f0004150a90a90007b820a20a00080d8113ca71418c18e42b2a60007b37b701901900041781180d3ca71402728379b2824ea44c5f02ed4ac0c8, 0x4ac3c10c84728100d201c4164137068be8cc0994382de4544620247092e141040742b31915c01940f8c74204277075ed2a65fc5fa37270f7c96737cd1c639f14401900041716d7eb79b1717be5b21be7ef20a20b39f2c224767d52b5e76e37e4, 0x1c62de6ec1206c35fa42f6731811787c981b28544b6702720704646cd6f46fb06132b46e42055c6841a314875437200070f70b7be2de00080d8113ca7141bb1bd44841125301c00041780d8113ca71402728379b28202e3cd4ea44c5f02ed453, 0x39f1717be4fa5a614f39f0004646706cd7bd6e37c70415a64b114f2c41d939f0007b37bb7b576f55b1915564fa1d91d900041702701928e8177068108180c92f86898162cc45c01c34f23946f80d8113ca71428340e79b28202e3cd5fc374, 0x1c3720103b370f7be7c97ca57f2ec7e764901900041701928e81770680d8113ca37270375710b0106817fa0278108180c92f86898162cc45c01c34f23946f71428340e79b28202e6ec1206c342f18113c44b43427273646406146e42039f3b3, 0x76f7b502002000080d8113ca71479b02728228301944543f4224ea65d4168150281ae20f55781641340b13c0190004ea80d8113ca7144168150d24038aa1ae0285576ec4132cd02800002702e3cd01928e6898108178167062cc8180c92f845c, 0x3dc3db4fb4f55000474f500081180d20f8be3ca5ad6fb76d4fb0007b94fb3b30004644502cf4168178103cd80d8113ca6706cd7bd6e37c63300415a80277577fa68170310b40230e4f13720003cd80d8113ca5fc3741c65b068b3e10270007b8, 0x8be20f3721717be4f53b35a80105fa02702700081180d20f8be3cd3ca1717be7c97ca5a84f53745fa1c66734f500013981180d20f4168172cf4110203b38100f02f03ca7577fa68170310b40140230e4b14f14f23383305561726b47d17d6664, 0x40d4096450214394318be2d181645b31825445c0270004170195584168108180c981768a23902e46e0974644502cf68840d01742e02742d0270004168108180c94648174502cf41102068a2393cd80d8113ca71418e18146715e45b13c139816, 0x7fa68170301010b73639f5c40003cd80d8113ca1717be7c95a74f57577fa70310b7365a614f4860410f06824fb0003cd80d5fc3742de1c61206735fa4f500041701955841623981868a8108170c92f802735047346443c09767e1814236fc680, 0x1814231490001d014914900014942344613c35045b4642721490003cd80d8113ca25445b27246443735046e4204fb67070f6cd7c61205c45fc3744f51c617881b2855b068b0701176f46fb0fc32b29f49768414814975414900080d8113ca757, 0x81144844b28139f0004177060c94113cd80d8113ca71479b2822831bd14943413c42325443c35002046e4200973721717be7c95a85a74f52f00f07577fa68170301057f10b40230e12039f4f133833067d55614f32b0002f80c914944844b559, 0x28144920717f42042535015846443809702700041718081644c5c420717f6fc42042335013c46445b09715e4385c400041718044c20717f4204253501584644380975c400041745e18045d20717f43109746447a35015e42e45b13c4fb00080d, 0x4dd2d83c23c43a028f4f07210cc0cc00080d81140e40a24120f2de32b0003cd70f2de7be7c95fc57f0102ec7e77ca6492de00041701902e80d81102728e68934f81081781640a7062cc2d22398184110c92f845e45c32b40d18039f4fb2525c4, 0x4174168178103cd80d8113ca71479b43b4701bb2813500622de46e4714681202e123e09741145e45c77a6f71ee1eb77042a01740d2821494464343726fc13c1717be7c944b4fd5a74f53a20ae2f07577fa68170347e10b40140230e2ab7184f1, 0x6706e30cc00080d8113ca7037577364684541d90df6ce6700451d900080d8113ca7577030107360df6707bd7c74b11d92c71d900080d2de1204683cd8113ca3744f55fa1c61787c981b2856700706f46fb1496ce32d28f00068455c147149000, 0x1d00080d8113ca71479b17d20540d43028225444d17a00041741681781023902701902e80d8113ca71479b0cc2f845446813c0622d34734646f617a09741e4291bb2de1202e14111ed43143923f55942828f7577037367fa10b6811b00df1d9, 0x1801800041781664415e23e45383f45d6fa0c835047017a00041702702e80d8113ca71479b41623981081732b0cc0c80c947c4544680970622d346c15841e4291bb2812de4442e141117a45215e40d28201d44d4302540cc0007b876f7b601d, 0x14d32b0003745fa1c667328f0002398168be43481180d20f3ca7bd5a81d975768170310b40130e28f1d90004167bd6e35a80453344f228f0003cd7c680d8113ca3741c667317881b28507078d6fb71132d73168455c7911467921d90007b3772, 0x4b14422328022ac3346cf76d21937237107c4e00180005003727d13720007b96b63720004643cd80d8113ca14d5563347ce3476f95b13d937b70833400046467333437b3340007b96ba33400080d8113ca7577fa68170310b30e4b11e267d556, 0x41702e81180d01955e0cc81620f2de2398be4344168178100273cd3ca71479b1ee41140943a24011f2e017a49f68c41e2f883f4684600620c843c46445f0970184391d96701717be7c928f0e05a87577fa6817030102f00f010b40230e7ca32b, 0x2b23340004a14942942940006700db1717be32b5a832b0004168100f029149432b00083f43b47123e45d2d141128f2f000083f20845e28f00047047383f1d900041741681781080d81135006246e4680970c92f845043b2cf28123e6f717a000, 0x8113ca7bd7c65a833467327b17881b8483fd0706f36f432d1a229f53032b0004163cd80d8113ca75768170301010b4012ad1af32b7bd7c67c75a80452941963a73345307dd2195ad37129f2940007b96853710003cd80d8113ca8341cc5b127b, 0x3ca71479b02e01902755e4162390cc8108178168be20f2de01817a1d90c80c947c2f046809743f4604742812832d123f41e64444140d41144d42c1ed1b941d2945fc3741c614c2655b132b6700db1717be7c95a867329181a52d0180003cd80d, 0x7c16845aa7d10cc00080d8113ca6817033fd02e0003cd80d8113ca7c667368b17881b7cf0c55b02b207078d6f46fb7110fc29f7314977917923ef2257545aa14802700041745e45c15e1804fb47a2520974494382070190004173cd80d811, 0x81a5567ec32b0003cd7c577580d8113ca1787c981b32b6f968b7d505a5cc4062947c15aa1f97d16712940003cd7c91787c580d8113ca0c52b202e8266b181a0cc2946fb32b0006f40fc29f4971a32912940006f47543f01487535aa225291, 0x1780c52b278d6f46fb7110fc29f7314977912917923ef0270003cd80d8113ca7ce2cb5b058212055a8483455567ec7fa14f1706722940003cd7c50270c946477480d8113ca5b02946732cb58212032b01002e7c16f91f91f90005aa6d01f91f9, 0x1880d81102728155942318129109727245a40d2525c402700080d8113ca71479b46447a35015e44640d2822910004113cd7c57d07062f80c945c77480d8113ca71479b01940d28227201c1d044946435046e4464200275b01f929467368b0cc, 0x40a01c2d213b25342101c00041728e8177062394343cd2590187c580d8113237d06898162cc8182f88100c945c40a34f3ca71479b41145e0276c342142f28227201c1d046406146e4464201f901c0004177062f845e4112394340c945c816259, 0x2e0276730cc3bf2851f901c00081770681080d8113ca78d6f46fb7110fc7317917923ef29d4e31f90003cd7c629402700028e8177068182f88100c923968940a34f43401c44839f55918142301c0006898162cc28e8177068182f88100c945c, 0x9743d5b002711702e6730cc3bf2851f901c0004173cd2590187c580d8113237d06898162cc28e8177068182f88100c945c23940a34f7743ca71479b01c13c69242344843c39f2571bb5590615b146e42e09715d40d42f40928202043d5b0117, 0x1ee1eb8160275b06730cc11702e3bf2851f90270004173cd2590187c577480d8113ca71479b32328e68934f81081781640a7062cc2398180c92f845c7d001c46f8cb2d213c69241145e42344843c39f0201802571bb55906140d5b146e42e282, 0x11a47642f40c17d29400001c80d8113ca71402744841e25e46823955e4434ea28344b02700041743c42301c3cd2590187c577480d8113ca1bb2818c755927025144b41646877a4ea6fd81081749f2f87703507d045c46e47142a5b12cf097411, 0x4ea8154533a200043c2d045f4ea55e4160628103a000001c80d8110273728cf3a028144b4ea18155e40e41602700044841e25e3a000046844027015941e37200001c02729434f43b8c74160c98100270002f88cc40b34f00041746823970655e, 0x43b47039f68c55906218142339f00041701c0272d38168be3a03a24162398108170c80c906247c44141f09749f3bf1ee4114094a113845802700040943a15e4a10004173a24168100c92390c847c0974ea2e445317d5df42b3bf00070655e817, 0x6e36471493261490007bb7ba7b532e3266bc3260003cd80d8113ca0706f46fb14932d14900045464364b38180b80c3622eb62b4e30002ec3062cb1fa6737c981b8266503bf0002943722940008cc17e43b8c73a00004162398104544342f80c9, 0x80d8113ca7577fa6817030107363b737f7c16cf5a97d24e30004543cd7c580d8113ca7c97cf5822ec64736880b8317577fa7030103b737f7c16cf5aa7d232d0004543cd7c577480d8113ca5ed3bf61e1787c981b28582614414c4e32c2556, 0x8143cd2590187c57757744414431ec28241043744244c2ce3c15f017c4620994272e14312a61491d632d61e2ec4e33064f07eb16d58158c4a90df2657bd0830860b964752d36805280b00f38100f00045464361d64b38180b80c36239c6d04f0, 0x11a4ea8be81540c4f944b3a045429400f8c755915c15943742b1ec14970500f0004157b411941a41b11a46643e09a09943847b70946443720414900041701c02739f55e4ea4f944b41370611a40c3a02944548178158be3a280d8113ca71479b, 0x18083f68c2730000272393a22d344037225427340b4301d114900041745423970655e41311a0274071d140f4401591ec42902700023902727315c40f0270008be3892394371d140f4401591ec42b2e470502700041701c02739f70655e413817, 0xf01c2590180271494682d38163a24168100c806247c0972734584302941ee2052e427300081781180d20f8be3cd7c53ca71479b4114a14ca68c32583f7d04602e05822cb3bf0cc01029400081780d8113ca71479b25444d28225240d44e460, 0x6f46fb7113ac7316d079136f79236800080170681725901880d8113ca7577fa6817030105ed34a3b837f7c16e661d6cf12e7f77d24fe5805ac7d97d652f32d00041770681781555e4f94ea80d8113ca71479b47b44c0992824434ab294000417, 0x41e42b42727018d4460cc1bb0cc00027380140b17e01c55e3c147217b42941e3a23cd2590187c577480d32d3682ba7d033b0cc7c632b0cc00080d8113ca78d6f46fb7113ac7317917923ef36f75467133b33b0003cd7c580d8113ca83183378d, 0x27380170611a0cc4132063a04070cc00041727380170611a01c3a255e2d32943c14720cc8cc41017b0cc0007b441541840711970a17b00041780d8113ca71479b27380155e01c3a22d32943c143e2827065f00994724f920640b13c20417b439, 0x43b4700626fc42318113c4535908164a11ee2730004178be8cc81643b47055902a41623981081740a06206142346e18113c0975908cb29102a00041780d81143b28170655e8174ea47281547a0ca47b44c02a02a0007b677202a02a00041701c, 0x5aa1dd1f667132d0007b81f61f60001cf29e2912940007d02916737c632b2910004168101782855054971172910005df5f042b42915b27300041702a27370655e3a24138174ea4f92d38152940ca5f043e4ac02a0004162392f881081768c434, 0x1ee7d04114094a15b125313840e49f44e42917f7d301078d6f46fb3bf7112fd0fc7317917923ef75458211f2941461691a05aa6d04281c381b8266cf2656027e327a65800f0007c57d077429444232d3622610e02917c62266734ff178294000, 0x8b302a0cc00040d4091bd02a0000de0011871d51bb43b1f001c1d72b943202700046b50100f01c0004173cd2590187c580d8113ca71401c00f0cc02a0271494682d38163a28be20f41681081706247046483f09745345f47c439254273325, 0x2730001130012594638ab3f98a425c01c43f8c52730000de1131d520f3ed1bb18c43b1461623f66433f90278a41c300000e0de1131877ea7e97755d17c622c83955c1d520f3d43ed1bb43b3f61f06433f90278a40cc14615e14900071040a146, 0x43f2a63253a000071049f39f00000111325964327332d46333b3f914225c36236800071040e3620001138d783f12014633b0000de1133232942b744f5638d48d783f12014632d00088768a2940000010de1132592733232b744f8ab3f943f25c, 0x3d444f8d745343f25c4ac0008706e63d400000e0de7cd14371571a7fd32050813d16067c3b800000e0011610de2862597c67cd1433a031b32d4a704071571a7fd32050813d16067c3a00004150400400000de00118711346316239441e28139f, 0x3251424674ac00018746b42b1414e30000de00118711313f35a41e39f2a61653254674ac00000e0010de1131877cd1c35aa2593683a04ac4631628ab41e28143f8c546b42b1413a000000e1610de0011133a02862597c632331b3b80404a72b7, 0x42a4f00001130de1612864ea13f35a3524f03944f14f235114042a4f00008768c84f20008768ca4f10000de1133f94674a731e07404471a71e3c64f00000de1614631628ab4e38c535147442a1634ea0001131870de4ac46316239441e4e339f, 0x4fb2e12e04664598ba4fb0008704fb4fb0002b72b944f6e58154674fb0008706e54f500000e0de0011131617cd1434f05aa20f1f046331a8a38d08c535146747138f1651631f138d5174f00001130de1614ac4ea4f013f35a1f04f28d0140351, 0x3b80404a72b74fb32d5c435a8665634675df45c39639f45e44a4482533a00001651204535df0008878185c40000de1871131612b73234fb8a38a444f4578ab2b92e14665178bd4fb0004602b84745170000de1131611872b73234678a93944f5, 0x4684675fc68947a1468985df47b4754a725a14035304253d53d0008870985fc00018711300144f5ed4673961655353625f00007104f05ed0006892cc4124f000000e0de1131877ea7e97755d17c681b7cd0d422c3a02144f03230341d531b5aa, 0x16125953d4634ea16239441e4e328139f43f18e1428bf45328225b2d244c45239553d0000011130de53d8a05f04678a939416553542253d00011314225c4225f000011353d14225c36253d0000010de11316129425914325d5f05631f039409d, 0x71041265d0000011870de2598a05f04678a98ab47944f14125b23e11d4266580000011872594636388ab64b4678c501c14125b42164b0000018a45f001c8c564b00011333b63445314225c3626380001132411203626340000010de113187, 0x67e64364b63463865d4796895f046720868268511f5f000000e0011877ea7e97755d17c77c125d7d97861493a07c85db25953d64364b65863463865d6895f046767e47920868268511f68b0008b34096850008b341168200018714125b8bf67e, 0x56b14636239f4823ad8be44a6cf2a01d373243a3543ad0008870a76cf0008872396bc00000e1ad1612864ac6b67c681b32d4a70403b879d38d3534786ba0001130de0011d520f1f031a4636b600000e7cd5f05aa6831c35f000000118725953d, 0x47b6894f02744374572d247688d2056ba00046841681008509847547a8983b800000e1130de7ea7e97755d17cd0d422c3a06b65aa4ac3232943ad3945638d43ad00000e0de1131874ac3237c681b1436ba5c435a3526bc4673b839638f165040, 0x4a747a0746466e747b04238d7216f70004150676f600071068c6e60000de18711329414325d16238c39409d5635c44684408d45fc68914618e1425df8bf47a4a76ba89804044c53b2b36ba0004538d44682b48d57064163b881043c098898469, 0x3c61a48007671891a642a4290856ff0007277150e16f70001131877752946ba6f76fa39616514636239f8be44a1d368514147943a6bc6ba0000de1138d446786635a4774736e70856fa0001130de1612946e65ed1421655df44f5c43526f6866, 0xe0de1131617c681b14316d7e97ea0d45ef6ba6ff16238c09d41e39f1425df4a84a78926f77ff5081a418a8007671891a642a42908518a0000de11316114316d7e97ea0d45ef46343b13f35a3526f639f5df4a84a78926f70747ff71a508, 0x2143ad7c818a18a0001871130de16118a20f1f014688f1421651f221043864635b47a43747902c18a00088702c02c00080181802c41e43b16202c00080123941681089847c81749f18e16540d40920547d02c44c44d2b302c0007b677202c02c, 0x1434335f04674228a938f50f6ba35146643e3548ba2562a043859b21059b00016146d42d1406ba0008a08c58d05f00001130011421654678a08c52a63ad00000e16d7ea7e97757c11bf7ca5d17c77f77c61a922c7d27e25ef68b8b753014c5f0, 0x446f00735e39847770b00070741628e8d45572cd41370700081770668a4404688d36892cc41270700068a6ff7050005572cd4136ff0000de1131873ad14320f1f059b35564250f50b1641f238e50e50a3db59b0000de1131871611f020f3ad, 0x8134257800007b94ce4ce0007a072177600088040b77300017b41017b00087075176b0008cc2037510005572034682030004157b805f1e90c620343f4402762030001131871611ad8a03558a48a364244f8bd8a938e70570747847435335179d, 0x78e0007b94e94e90001611ad8a08bd4747738c617b14035379f00400777678047342c39802513978543a45535e78500087078578500041628e4672034132cd4404688d37850007b876f7b70250250000de1130428a042232732f01f4ce41c2b4, 0x1613ad8a38a44ea8a070b39478546635147442d1637850000de1131878a34ea70b76b8c617b39438c1623ad8a04223558a41431648bd38e47435142178545178e4732ce45f3182564577850000de11316118732702543250e2e03190b33ab4e9, 0x43c2727800000de11304232778032f4b932f0007b94b94b90001615f04f28d014035142d7970001130de32713f44f11d7954a88be0b450f79600088078f79500040b41313678f0001130de1871623944678a08c542b14116446678e0001130de, 0xde11315132777514325d4388be81343953b3660407983660008804ba7980000de1131611ad3514678a943e46638f32714316338d79d79f00400777604232f46c78027235e3984ce5de4683e655771750a17b23332f0007b95de5de00046c, 0xde3ad78e5f06ba3514678a94668ba35414143e42279777514332f47845135236636717b4074105572ce47642f17e78032f0003514678a943e4663671ea3670000de11332777546c2725de7990773674ce36700087607707700071750a233799, 0x14c18a32f62a5aa6831d520f1c32141f04638a38164f28d02e18ba1d743218a0007757e932f5f164364b65832f0001131877ea7e97755d11430d453d3ad59b78578e5f04674226ba8a938f35146643e14135479632f3a056a56b2a032f000187, 0x81528368846742202802800023938970655e46781753664142268802832f0000de11318720f1d51f06b64638a38164f28d02e18ba1d74321c300000e0de11318716d7ea7e97757c11bf7ca5d17c77f77c61a922c7d27e25ef1ba68b8b75307cd, 0x79b3cd0187d432468840d8108be32f4347c17c577481868a03480146e6464644502cf41136602042d42e18e1391797cf7c06d047e3b37f77d250047f0e23670004168105b11155aa4817d21796d017900041701736600080d8113ca714669641, 0x7d455e3244168103676fd5004746fe8982f81d946806236700080d8113ca71420f02879b32432f3a001b44524150000041780d8113ca71479b28223f64155e41617a8108171d90c82f043f4602413a000000f81180d20f02855e4168173ca714, 0x15e67f68a45b13c25742353600036781601800f80d8113ca71479b3cd32f0287d455e32441668881081740a40d67f53d81868a36642e13c18145b46715e53d00080d8116fd46743f15828141e53d00001800f80d8113ca71479b3cd20f32f028, 0x81653602a4168158aa40370655e53546643e4228956884381ae02241340b13c0220007b876f7b50220220005368111bb80d3ca71481766940a7062398188012f802a18068044a68802a00081680d8113ca71446743f81538928353640a40d706, 0x744f235307672102a0004170760760000010de1871131d52593ed4633f61f06430273f935c3670000010de11318720f1d562a1c35f10220273ed4633f63f98a41460cc15e02a00081100f36753d1bb02250143b41e55e28441615840a022000, 0x18a8571f05251d56b628646348d35a35286d4f207d35372d3670008577f353316d5f45f17ca18a00000e1130de1617e216d5ef1ba7ea7e922c1a914c7757c11bf7ca7f77d25d17c67c768b18a4ff55c1d502a3672141f06b628646348c35a352, 0x988be4393c100000118711325925c35c43f8a065d5ed2e145759b0000010de11325946344f5362df65d4338a08a925c43f56a0000010de1871611bb2591f053639547844925a53d00000118725944a47925b53600000e1130de16121976d534, 0x65d68b2e14575de00071066968b00041240a1356690000010de1131611875de2594334672df2e145725b35b4433c18c51466410000010de11316118725959b4334672df2e18a045714635b3c15de00045347b8bc3c170686e47a416207810438, 0x21045235c35b4387800000de1131611875de20f1bb56a8ab8d788f0cc2e121064145243835b56a00071064164100040a67f18015e4526410000de11318720f1bb56a53d5de8ab1460cc1805de0000011871132595de41e64125c35c43f01c8c5, 0x22c83920f36767d6291d51c35f40223ed0274633f63f98a41460cc15e0270001130de20f3671bb53d6485de56a78078536700011318778525c35c43f4668c57850001131874334672e18a08c545244325b7850000de11316118720f65d88f2e1, 0x4ca0001130de1871610016341c332d3230185c451743f5633955351c30001871130011c38bf28343f3623252a61c300000111316118718e18d1c332532442d1c30007104ca1c300000e0010de1131876247ca2198197d67c77d176d25d7ea7e9, 0x2244f8d73f95178a48bd4574662b91c30000011131871613d47964638d73f98a446b8c52b95174528bd7990008803a27960000016341c38d77964636fd1c30001130de00118763465d20f32d2b73230287962b97960008b34ca79600041128f, 0x68565d3251d343f5170000de43b41e16279a00011333b16543b39f5170004fb3d44fb0001871133d48a33f98ab8a94f14f22b98ba4523d40001131874638ab3f98a446b8c53512b94744528bd3d40000de0011131611871c33d47994fb2b7323, 0xde1871136247ca67d6291c35f44fb51732d2b75c486656345c7bc39616545e39f44844a2537c40000de1131871614fb51732d5c45638663233f943f47326f08544847416339542044a2b47bc0000011871134fb51779a39f18e1202a68bf, 0x6346fa65d6897d70000011875ca64825963467e63864b65d4792946896fa20868268511f5ca0000014ac5f464825964b32d7d30000de1134ac2943237cc8d46fa5634ac0000de11318739439616514636239f8be44a1d368514147943a6bc7cc, 0x8bf58f4a84a71d08572cb8920805e06f36f93fd5e00007b95e05e00008873b87e000000e1510de11329456346809d7cc16d7e97ea0d422c5ef53d7d758f2cb24f4a84a76f70800a97ff6f371a5083f23c61a48747df000887080080000294638, 0x6467e80000de1131877cc2945e06fa7df6e65ed5c435a6bc18e8668bf45c47a6463c123845e43c2535e00002946fa44f5ed7df0000de18711300e1512947cc81b7ea7e922c09d56338c8d44686895fc65d14688f1427df1f018e1207e04375d8, 0x1425df02c09d1f038c58f4a84a72cb24f8926f70a97ff71a5083c61a48007671891a642a42908502c0000010de11318746779a39f2a618e6851ee4637e886689802c80e43702c0008877f180e00041681009864647c7f10004636bc47047a238, 0x70681709a89555728e46746d8c91ae1ae00041340b13c7e80000de1d57975d87970001130de18716120f50b43829321050a7970000de1133ad4ea35a78e7975e000000e0de11316181b16d7e97ea0d422c5ef7e27d35ca7cc5e079a39f18c, 0x8807ff80f0001ae2564227ff0007e81ae7ff1ae0007ff41e13c8c77ff00070681709a8957ff46746d8aa0cb8c94727ff00041e7068177e88c442b13b7ff8aa6e57787ff00081709a89547b7ff8bc8cc4627ff00081709a8c489547247b8bc7ff, 0xde5e08a04678a93ad6ba35146635b43e42213f35211e11e0000de1131611871518a04678a932714325d4a880f8164598be81311e2e077381c5404254f536f2b48234488cf11e0004684542cd8230008804bd81c0001130de2df80f45e80f000, 0x53514135435b79711e07e79d35238d47807e00004607e72e07e0000011130de1ad1611875e08a070b4678a93ad6ba35146635b35442253543e3274a84fb5d811e44f47811d2df16338d43345979d79f8131d32e077642559729211e000187161, 0x1f016238c78e35535c76b17b07f81c11e50f37343a23c41c43914007e0000de11315132714325d8135403ef72a80a7150a93d679811e00007f04672a50f72780a07f0001130011871ad0de1613ad5e08a042214370b6ba4673518a938f46643e, 0x7f0000de07e07f5d84fb1d558f07f00053d65858f07f0005f464865807e00000e14316d7e97ea0d45ef1a914c7e21ba02a6247ca1bf76d2198197d17c77d60277c402c07e5f464864b65802a0000de1871131511613271433ad5e08a042207e, 0x3d461d1f04636fe8a348c48d5f08d04670ad0491d731d38f71872950e50b1b207f0008700ad0ad0000de5d17ca07f67d11e1d558f1c34fb5f407f0000de1131613d458261d1f04638a35f08d046735116547142d16311e00007f5e05f464864b, 0x1c31b200000e1130de1872198197d176d7c125d7ea7e922c83920f36788f67d1d76b61d55f41bb1bd44316300000e0de00118711316d7ea7e95d17ca1bf2198197d176d7c15ef7f614325d5297cd0d422c1a914c7e232707f83920f36767d1d5, 0x7f00000e0017ea7e922c5ef1a916d14c7e202a7ee6e32ec7e75d17ca1bf7c12198197d107f1631ba7d35ca5d87cc25953d58f6387d746302a0000de11318767d1b26b658f7bc5172b739439616545e14636239f11f44a6851d31ba00061d5f4, 0x4683f20796e82290008870790790000010de11367e2597cc79a46b42a39f28108514243f4694532d26464523c12290006ef3c679280d78c1c300016d7e97ea0d45ef1a407f50816300016d7e97ea0d45ef14302a18b1a407f50802a00076f229, 0x82b7757c85d137300011318716100e0010de1517e216d14c02a62181d1638005ef7e97ea0d450818976418818b88b87581b13d5b35867757c17c511b1bf6367ca7e77d65d16437c64ac7cc1605db67c25953d2292947df2c909d56338c6374a7, 0x7d282b7757c17c55aa6b63ed5f122900000e16d7e97ea0d488b22c14c7e21bf8197c17d17c77d66301ba2ec1ba00002a16d7e97ea0d47e214c62181d16318b88b3737ca1bf8197c17c767d37300000e7e216d14c02a62181d16318b7e97ea0d4]
private def sub_c_0_3 : List Nat := [0x88f6b61d55f41d71bb1bd4431bd00000e02a16d7e97ea0d47e214c62181d16318b88b5ef1a982b7757c15d11bf6366e37c67c77f77d286769440614914900000e0de5ef16d7e97ea0d47e214c02a62181d50816318b76422c1882293731ba7ca, 0xe0de3573c153418a5251f01d54633c10001130de20f53d1bb6485de56a7853c100000e02a16d7e97ea0d47e214c62181d16318b88b22c1a92291497ca1bf8197c176d7d17c77d66304ff7ee1bd67d5d853d6487805de2290001130de18720f, 0x13d3731b24fb58f1d51f042a4633518a38d050b00000e0de2295ef16d7e97ea0d47e214c02a62181d50816318b88b80076422c1a91497ca1bf8197c176d7d17c77d66305b34ff7ee3c13731d53d461d1f04638a31548d04f235115642a3c1000, 0x14c7e202a16d62181d16318b7e97ea0d450b7ca82b7c16367d282d6947d586724f7c53c122922c3735aa11e1d511e00016100e0de7e216d14c02a62181d1638005ef7e97ea0d45083c118976418822918b88b22c1bf8197c17d17d66305b32ec, 0x79f7767a12290007b820d20d00000e0de11300102a16d7e97ea0d47e214c62181d16318b88b76481b5ef5082293c150b7ca7d282b82d7c17c56948377d559511b64316011e13d3ad5e067c8a02c93204225db25c25978e44f11e00000e0de1a9, 0xa447e72718b88b1bf6368376877d64a76945db65803b47148200041703b03b0004170a40a40007277c186d6306372ee2ee00079b79c71579d79e3c371d7297323e63cc7a27417a374e74d3fe3c100079d7347277153f322980c7a33e9373000, 0x6f77982ee8375837754a71bf7ca5ef47e4824fb5f13683680001611131871510de1ad7e216d14c02a62181d1638007641c376711e7fd3735ef7e97ea0d487523617b22b80c22332720d3eb81c3c83c371d80b3e63e96ed6f93c17a079e6f7482, 0x6ed3e93eb2233e66f981c3c17a079e6f77982ee1df3685aa22b0001ad1611510de11318716d7e97ea0d402a7e214c62181d16318b76487511e23617b1c376722b80c2237fd8c632720d3eb81c8003c83e980b3733c371d6ed6f93c13e67a079e, 0x16d7e97ea0d488b22c1a914c2ee7c176d8536787ca8191ba7d14ff1ba00000e7ea22c1df1bf5aa7d22ee0001611130de1871ad15100e7e216d14c02a62181d1638003c87641c376711e7fd3733c371d87523620d18b22c32717b8c622b80c80b, 0x46b28127c39143f6103333680000de7df56338c70763748200000118767e25963863446347965d7d720868268511f36800000e0017e97ea0d488b22c7c176d8536306787ee2ec7e77ca8197d14ff58f7d35d85ca2596387cc4637df2ee00000e, 0x5d16947c711e00000e0de1ad18716116d7e97ea0d41a914c7e202a62181d16376480018b1c37673c888b11e20d7fd3733c371d22b1ba2ee1bf6367ca7e77d682b1497755d13682145db4ac02a0000011130de62125967e3686437cc48279a463, 0x2a7e416318b7e67e916d7e37ea7e55ce8325ef1a914c7e27ca1bf7c12190275e67d17c702c02c0001bf58a7d214900002a7e416318b7e37e57ea7e914c11e7ca1bf7c121968d5e67c711e00002a7e416318b7e516d7e97ea0d414c82b7757c1, 0x7678758005ce0d402c1ba64858f3ad5e020f20d1f08a050870b42213d1894676ba5bf41c8a935121043e46629314135450a02c0007e58327e41ba50813d11b1bf1ba0007757905881bf0001ad1617fd23637317b3532d62374311ba00000e11e, 0x1a916d14c7e222c7e97ea02a7e57e47e31fa83216318b7e611e7cd1497c12190275e67c702c7c402700000e1130de16118702a7e416318b7e57e37ea7e922c1fa7e611e7cd1492195e67d183214c7e216d7c16247ca5ef76d86c1a90277641c3, 0x5ef1a40145081ba00000e7751fa7cd14325d5ef14918b1a476e01453a58b72516300025d7661e376553a1a47238553cd78301477e77f7827810140007c176c58a7d21490007e276c5897d211e0007e414381f02c0007e77e659402a00000e5ef, 0x4170e30e300016138d31c4652ee00000e1630277e21cc7ce7cf7585945997ee1ba18b7d27dd7d15d529300000e7e202702a5ef14c7e57e31635b27757c852922b00000e02714c7e27e58325877751637581ba18b7c176c5897d2163000143, 0x76787580079d79f3737763f27040ef6f380b3eb3f31a63682ee0004170ef0ef0001131870de1611ad1517641c376787580028647e2ee3733f27046f33eb80c3f31a63682860001ad14325d79d72d73871672c0e349131c5923680007b949c31c, 0x11318700e1615ef14350818b0271637e25997dd7d216d65581b7d17d55d57f314c62676d5946e38758007641a913d35836755c2865f46482731114b006547e2ee0a448227300003b06f46548200041706f06f0001131870de1ad1517641c3, 0xde1131611871f020f8003c87641c338e4ac41c1205df49c4358a41f22e043238e0000de1611871131f020f2101f159e2e02e149c4608a94ac00087049c49c00041670681643347909a49c0000de1871133c438e59f6422df2e15f04674f538e, 0x64249c5f046738f16571e41c2f121059e2f10001130de1611878003c871d1f020f7641c38a98bd1f259e50a2f171e50b5f046750a0008a34ac4784b008b50b0000de7641c380081643359f4784ac08b4b050a00041708b08b0008700714ac000, 0x1c37678758002f11114b04b538d79d3733f27046f33eb70872c0d62f100016138d48238d0000de1131871611ad15120f7641c376787580038e2f13c43c371e59f3733f26e86f32f236e62d2f10000de1131871611f020f8003c87641c371d50a, 0x7d17d55d57f314c62676d7cd2935942ec1497641a92735a61b255c1bd1d53273d46481f04636fe8a336b2f148d4f26c64b04b507d06f0d572d1b20004150892f100000e16181b7d518b8001892f11b26b51b20001131870de00e1ad1512ec764, 0x47d44415e1d040d38e00023945080146809e43041649f8178164588be8134a120547d2e415e1ee40d4441d038e0008870e60e60007104c62f20001516e86f32f236e62d27300000e1130de0015ef14350818b0271637e25997dd7d216d65581b, 0x7d186c6557d51b255c1882f23f23f537338d4914908922f20001510de11325d65d1116e86f32733e83eb36e71e2f262d3c20e631831454072c49144f38e06e2f200088738e38e00041649f81723943045080146845409e38e2d386e46c20526f, 0x6267c176d5b225d1635296557d528655c2f20000de16118711320f1f088f2101f243847935c38d00018700111300e0de1ad7230137e202718b02a5ef1a916d7641c376787580014b58162a20f1f020d6b67c176d21922b5875b25997ee25d7d2, 0x38d2df2b78d745346a35c32446b4c60000de46344f2b738d00000172301302702c7e218b02a16d2f26487ca7d26435997e58322f20000011610de00e7230137e202718b02a5ef1a916d80076414b2f213d35835738d58c58e7ee6e37d27dd7d1, 0x2f24c655c50a13d20d5a62f200000e7e20271a418b02a5ef1a916d14c59481f5997ee6e325d7d27d15296267d51b276d55c11b50a0001610de1bd5a63583572b84c60001131870de1614c64562b82e046a45732335c46d2b80000de113161187, 0x1a861222b2730008808c722b00000e0de7e20271a418b02a76414c4fb22b59481f50a2ec7cd29320d1495a614900000e0010de72301318b0277e202a14b11e7c15b21635997d176d2191a902c5877ee25d5ef6e35297d55307f37d216d800764, 0x7d51b27d27d15306557f327344f3128c61316f362d36e1310001131870de1a47641c376787514c7e23f51a880c88136c29338f1311310007b962c38f00040740c1d12930000de1871138757641c316d14c7e28a336b8165f046738f71e2733f2, 0x7d176d2191a902c5877ee25d5ef6e35297d55302857d25a61316b51d53d41490007e20271a418b02a14c14958162a1312191310001131870de00e1511a476420d87518b1f020f0275ef1a916d14c7e262a7c176d5875b27ee6e325d163529599, 0x2f214964813113d35836755c28613100000e0011610de72318b0130277e202a14b11e7c15b21635997d102c5877ee25d5ef6e35297d576d1a980076414913d35835755c2b814900000e0010de2f272301318b0277e202a14b11e7c15b2163599, 0x7e21497ca7f71b281a3261b200000e1a916d1a85fd7f386753011e2191b20007f58575301a800078978a2197d958914900000100e1617230130275ef1a916d7e218b80014b02a02c11e7c176d2195875b27ee6e325d1635295997d57d27d1655, 0x3291da67416784f01333568e5651532090007b67b37b776f7ba7711f32421216751681f552a3a30132092d458f20900078b01014b00000172314b18b0137e216d0271311be7ef7841b27c77d68217c15878588327ca65513100000e7841be16d, 0x100e75814b0137d17d636a72684527358a8b72862cb2f20007237255312860001d87c57cd7842092112730007b57b67b37717bb7b71232442bd7de2e967561f39a2110007717ba76f7bb7b77b57727b31c01212e31d836535d1f3211209, 0x4c60007757ee58738f0000017847ef14b0137c77ca7268476bd3670002f214c3353350003350273350007841be1317e216d5ef33518b72536762114353a7757ee5873350007ef1be7e483253a5877753670007847ef7d68216557c1832587335, 0x7fa68140281180d3ca70375740171479b79c79d3c23c371872a7297173db50a0003357841be1317e216d5ef0274c61b238f53a18b7254fb00033536714c4fb3350007847ef1be1317e216d5ef02738f4c653a5297257c718b4fb0007e4143621, 0x80d3ca70375740171479b7173c33c471872a5173d571a53d00075780d8113ca70340171872a6817fa71479b3c63f273e3c83f37483dc50f5170003c63ca6f93fd3e476050f0004150540540005cc5cd7f550e00000101314b7f73a352a50b000, 0x75e3fb6f575d3ea5e000079d73b5ca0005973ca79b79c7fa75740175940256a72a7183ef3d56f971a74453779d3db75f75e3d07293d00003ca79b7574017597fa3f33c856a72a3ef6f95373fd75d5970003c23c473c56a00050a7fa681402811, 0x53d50a7fa68140281180d3ca70375771479b71a5973d061d73b3c93fa3c372962c62d6383dd6480007617603fb6380007467453e662d0007b93f53ea7626f53fb62c00080d8113ca7037147fa68140279b79c5973d05ca5e03c372961d0007b9, 0x1130de68b20f5aa4ff06611d4a76c600088710b6bd0001510017578021be53a1717037360137ef52c1e331f50a6817845ac5ff43b0404b20546485436567951af7054232ad4486ba16f6ba00088767e6ba00041f4480858980c947567e000, 0x6fe6f96ef0008870ec6fe0001131877ef1be65d63a8132ae5e83c46ef00000e1510010de7037576bd14b50b01372553a17150e3a736a58a2ec84534352c1e331f50a71a6486bf6560404b26c65436ef2b723e6834cd0666c600062a4e40666ef, 0x75827378a58a2cb2ec84570373667552c1e331f85d4016817fa40250a6bd6c63f26ef4633576845aa20f31a6c600000e0de1131511be53a1717ef52c75878432005455c68348a4934b235706504044f5ff5ed39f1426a86ef1203184e75a30e6, 0x32035768374400044f70570773273200087670b7320008170cb8aa28e6404794768958c946d70b00000150a4636bf8a353d6488d02f13794b26ef00015100e1130de00114b7ef1be78450b0137257897f553a17150e75714936a7d96268023a7, 0x6bf6ef6483576845aa20f31a6ba00015100e0011314fb0137251be7ef78433550b14b14936a27378a3437897f57d962675858a2ec53a17150e6ba75780270373652c1e331f50a6c68c67731af1726ef7327446485436567052514406ba0000de, 0x6c66ba0007841437e461f6c67c185c8466c60007847ef1be61f7c185c62031f24c8475cf6c600000e1130de0014fb14b01336a27372550a7573357587847ef1be13152c31f1e350b78914978a7f57d958a53a6262ec2cb17180250e6ba338463, 0x46a42a14077e0001131611871d721046b35c35b43877e0004150c10c10004150bd0bd0001130de00101314b36a50a4636bf6483576845aa20f31a6bf00000101314b7847ef1be7ca50b6c676c0000014fb01314b36a6ba7e414363683a7e77ca, 0x1511138be83f5ea6f93ef6db72a3555ea00030a6fe5a35ea00000e1130de0011877587ef1be77e20f83f4ff77f2a646b36239f1413545ea6851d335400018711316132532446746a14214042d77f0000de11318716114688f77e4ff18c4e3324, 0x6db0000de11365d1465ea18c4ff55c6b677e6cc6b60008872bb5ea00000e0de11315156375858a2cb67b8457847ef6754011be3f23af3910bd6be5fd6cc48a4b23570c16a935455c5ea65d14612018c14241e5ac2ab5c24403ef2c764a354000, 0x137ef1317251be14b36a33576c67514352c31f27378a3437897f553a1716511e37587d958a2cb67b3a785d8458b76ba70350a7576bf35464856816e1af6b68be20f5aa4ff13f6a95370c16f95244896db0f80f80008870f80f800048a498766, 0x7d958a2cb67b8458b734372570350a6817578be20f6895aa4ff3546fa7cc3b46bc35743464830c6565520000de15129444f3072c330c6be06b4778663b43b016f44070875d55232029f6b73b400056383f8d435400000e0011130de1517844fb, 0x71a73c5e06bf62c62d6383dd6f50007b97574017595373fd6f575d3ea6bf00015100e00129401314b36a84572570350a7575c46bc5636b664865630712a2c330c5516be43455917242355100074433f6b600015100e1130de00129401314b36a, 0x3c47362ae5be0f800000e1510011871ad1611137577034016817fa40250a75871a6480404b26fa72a7182ae3c320c72d5ca4ff0f50d11204a87440004170f50f50000011510de11316118770350a68156a3c43c93c86f56fa0007fa402729717, 0x7251be14b36a33576c67514352c31f27378a3437897f553a17165150e1e37587d958a2cb67b3a785d8458b76ba7577034016817fa40250a0f855265d14688f55174432005433f55c6834b26be1420403af6525ff7df5ed2482507cc6a85e83b4, 0x4b20540bd6ef5510001510011870de1130131e331f14b36a6757577034016817fa4023c47175516ef3af3910bd6cc4b235589e5be5510000de11332005433f6834b235589e5be55100088012e3b400015100e0010de1131877844fb0137ef131, 0x13176c78978a6753437f514353a52c85d17131f1e350e6510f83b48be73655171a6fa72a7182ae0ed3c34b25ca05608b0be4650f80004170be0be0004170560560001511871610010131e331f7577034016817fa40255172a7182ae3c351789e, 0x3e955100000e7587847ef1be7ee6e32ec7e75cc58a7ca78a4fb00000100e7587847ef1be4fb14b01336a2730f87ee6e32ec7e75cc58a7ca78a0f800015100100e1871611ad6ba4fb14b01336a2737577034017256817fa40250a3357847ef1be, 0x7173db6b40000de16137537746a46532033f3b13926b46830001510011871611ad0131e331f7577034017256817fa40250a71a6486fa72a7182ae3c35ca5513f337755248a4934b20e70ed75d0d65e80000560be46555200079d5ca72d73a72c, 0x71872a3db77e00081180d3ca71479b3c876176202e3e470862d3ea77e0001130de1511ad1611870017037573f23c64016817fa40250a79f7760420e96836b476273f6ef7440006817fa02e3d26ba6ef0007617603f36ba00072a71873e3c3729, 0x175701314b36a67514372552c5e83757033f23c61e331f6817fa40248a4934b27443c387906f71772977e7816833416be3af3b14786be0001511611870017577034016817fa4026b47626ef78100071f81180d3ca70375740171477e7403c4, 0x62e40688b84c2211e38375845837d87d677452e7c65306df17833500000100e1311be7ef7847583350f814c75714b01336a7252734fb76c78978a6753437f57d914384552c53a31f17150e6515e83756be0540bd4630f80001130de151187161, 0x78c00000100e14b01336a1d87d584776567b0a17d628662724f78500031f1e359578300000101314b7825cf52c7657e414384c78200000100e01314b31f1e37265957e485a50b7cd5cd3437dd7820005027ee53a81d14384b6be00000e7e325d, 0x7d17d68595847bc00014b7cd7c56742117ca1c06758597a20007c67d57cd7c581a1c668d79700000100e14b01372536a3356be78285a7da78384c77578c7655fe7c978e00000100e14b01336a1d87d57253357855d68575fe1717ca52e67b7c7, 0x3475f15fb2ad34700077077a49f4168c71af13650c4137367f60003cd8358347c58115344ff1bb25943b0181f07df00079714b2737d57cd7c57bf7dd8617de1c07d70007a281d14b2737d87c41c07e37cc0003a719c5295657901e35087c4000, 0x12e28480f0003cd7c57cd7d579714b0132737bc50a6957c67a281d81180d3ca7036817573607ce8347d87d97e78615687907be7bf7df18c13f7f643b25e1623f602284161b3f981538981081746870606244134716e14d6cc5fb00050c567802, 0x16277a02267080f3f981538981081746870606234744134700014b3cd27381180d3ca70375720f1f081680f50c73681c81515840a8240003f625e28446740b4132d337281c00014b3cd27381180d3ca7037577cd7c516e14d8226cc62473635a, 0x7037577ce8356955fb1c07e37c452a5687dd77034743b77a7f618c1354ff81620f1350003cd7c679714b1c07e37d50137a281d7c57cd2737bc7c452a7f55291717707dd83281180d3ca7036817573602cb7ce83583425e3f682458f4ff11d13f, 0x4688050c82e444f4785fb6ff46c1e82cc4125fb00027615e40e6ff0007727b67b844047546840940d1ed02f4491ce2514624362d15fb00081837f6ff4683f900068d8223383470003cd7c57cd7d579714b0132737bc7c67a281d50a81180d3ca, 0x8d73942df31864d3f900070570770b7064164f081044082381180d3ca71447789847508546c27640e4445fb18039640d4091d02b42086ff41264d2df70b00046443089825444d6ff0004795fb5fb0004157b47b846441841911a41b0c9060440, 0x2764584777ed25416f67e67e00041681046880147764614e46e42c08582a00043459337d82400075770b80f33870b00014b75782250c14d80f00068d14d56770b00081180d3ca3cd7977036817577d57cd7c57c63602cb7073f982337d38170b, 0x8c942f17d47947609a2064378240003cd7c57cd7d57c679714b2730137a281d7bc7d770b44f81180d3ca7036817572cb7ce83573633868d5671af40b41668a42366968920f4ff18c11d7f640e82482a58f67e86167e00044f318416810098269, 0x3cd7c57cd7d579714b0132737bc7c67a281d81180d3ca7036817fa7577ce8357d770b44f67e82250c1af82440b41668a81066942368920f4ff18c40e82a09827647746c8980c908547567e00044f8be5576694234167068832931b014e42e477, 0x17b1522044393c00008be20643770b00041504e04e0003cd7c57cd7d579714b0132737bc7c67cc7d77a281d77067e70b25e3f677d77b77c67e00077c70678f81755728e4404688d377c00041668a6694404686898d377c00077a77b77c77b000, 0x47447342c37c14f8bc74d4202ac3aa6132b71d54a982400037155d1426130007b955d55d0003f03aa29e6133aa00047780170681788328e40746720609a64043a20577c0003c04778017068178830cb28e64047946c89547846d34a56770b40b, 0x18134a42d46e14f82a0001353cd7977572c334404e3387d514b2737c60137a281d7c57cd7bc7cc7d72e281180d3ca7036811b13471523f91727057fa40271479b3c077c8cc2f841370681431881788345328e40740c09a46f43a8c91eb1d046e, 0x7d72e281180d3ca7031523f970550a7fa68140240171482482a81081770680146408534546e70837c74d3f00fb7294833c40a771882d69382400072a3dc80d3ca88a3e571479b71a72e3c650f3c382b82d00073773e3f382b00028e81546746c, 0x6811b13471523f970550a7fa40240171433804e34482438037b46e70834634a74d3f07293c471882d69382a7068178c928e46f42c09a1814678240004160a78104c30fb82a0003cd7977571353447c57cd7d57c614b2733470137a281d7bc7cc, 0x4202663c077c2f870681783028e77c0008834078178c946f89509a46718142c1ea4394388be83000079714b2737c67d57cd7c57ed8611c07e37de5e17f582f0003cd7d579775714b2737c60137a281d7c57cd7bc7cc7d71352e281180d3ca703, 0x8be70b4374481d170b0001353cd7c57cd7d57c679775714b2733473f97050137a281d7bc7cc7d72e267e81180d3ca7036817fa1721521b182482f77c46e83970641680181008541f46426782400081783028e8390001b115238014f268425, 0x3c368182b75d7605173e387200081180d3ca70375740168179b79c55171b3c682b86f00044942517086a00040d44a1808630002398d33813c03c000042334f81788341628e40b8c72931b014e42e8c970b09a83d84f00046f42f4662762f783d, 0x67e81180d3ca7036817fa46e08541f42c4644732ad6fc37b7088632b486a82f34434687374d87700081180d3ca71479b7fa6814023f07293c33c450a79c79f7763d786f74e3ce8723c673b75d3e987300081180d3ca7037574017143c471879b, 0x7c57cd7d57c679775714b2733473f90137a281d7bc7cc7d72e281180d3ca7036817fa7064168018104f03c046e87708514e4643c00001357064164f08103cd7c57cd7d57c679775714b2733473f980170582442334f0137a281d7bc7cc7d72e2, 0x7036817fa2f880144f46437f37a08546e37c14f74d42e87317277c70882f3454f00003cd7d579775714b2737c60137a281d7c57cd7bc7cc7d71352e23476817fa7053f982484f7063c041680138014f81046442e0853c00001357058244233cd, 0x5ab30e4af7e37de7f52955e234133f75e82400070641681046489881845544f81180d3ca71479b46131941146245702535b5ab3711d55ab00041681013568a3c03cd7d579775714b2737c60137a281d7c57cd7bc7cc7d72e234767e81180d3ca, 0x7d72e21523c081845544f41681010b6817fa83583437c14f42e08546489882482f80216f41f2544615ab25230d0fc29f4b354e2fb54e00070641681008546481845581180d3ca70375710b50a68101314b7fa3cd7c67d533834474d87372c0a3, 0x7f579f4d77760e35ab00079714b2737577c67d582f8024af7e37de5e17f58240004168103cd7ce0fc8734890595ab00041505905900081180d3ca3cd7c57cd7d57c679775714b27313534770370668a4f046837d6f94402690137a281d7bc7cc, 0x50a40271479b0854645ab72d3c372e7173468240a372c6903d85ab00034434674d3460003cd7977fa68130d41681081180d3ca70375710b1357c57cd7d514b0132737bc7c67cc7d77a281d50a83579b79c5ab72c0a34838243384af7e37de2e5, 0x81844046837d1522696f954e4565ab47542e89817046482f3443457080fc87348948372d74d8794f00003cd7977fa3c01354f081845568130d81180d3ca7c57cd7d57c675714b27334770368a46837d6f944026944f41681010b0137cc7bc7a2, 0x70641668a8104f009838037b46846e7082f880108544f45c43c37a26787334682f1724236fc25486a45a25234600070641681013568a3c03cd7d579775714b2737c60137a281d7c57cd7bc7cc7d72e234750a81180d3ca7036817fa7ce8354f0, 0x2564218cd13b1ea41c8be40b4131522d046f54e0008174168834676e58aa0cb45c4f043e25340c4481b18c74f00008c92cf46d4643804f00003c03cd7d579775714b2737c60137a281d7c57cd7bc7cc7d71352e234767e81180d3ca7036817fa, 0x9a20345782f31945514e26740c20300081728e41644f8aa3b647346709a20382440b4741528bc47d2030008c92ce4554663803818bc47c8240006e58aa31945c5ab00081741688381509a44f4564578aa38014f47343f4502cf4668bc474460, 0x7c57cd1e376676568e5d67c654e0003f83ee72a3f80004170d34f000081728e7c57cd7d57c679775714b2733477fa4f081509a54e4575ab20331947334945534a38038146e20300081728e8837c57cd7d57c679775714b2733477fa5ab467815, 0x7763d786f8733fa0594894a46b40f56db12f7234b554e4a400081180d3ca6f93cd7977037574017147fa6814023f07293c472a79b3c388381750a0137d57cd7c57c63602cb7ce8353c63c93f80f773b7633e93ce4a412f7234b554e4a4000834, 0x4578aa3192e045538038137b14e7080ce40c4a405926774d05b47446e3b734982f0ce00041705b05b0001353cd7c57cd7d579714b0132737bc7c67cc7d750a7fa68140281180d3ca7037574013602cb7ce83583471479b79c3f07293c33c479f, 0x37f3b789546d8c943e7ff45814e27240c0ce0008174670cb46647d8c920646d43a3801eb46c3b70003cd79768181180d3ca7037c57cd7d514b0132737bc7c67cc1357577a281d7d72e23c034620381728e79b7144f08833477fa2cb81509a44f, 0x4305ab0008838174678aa44f45d37f45817b4078be14e4374580002043b74318954580003cd79768181180d3ca7037c57cd7d514b0132737bc7c67cc1357577a281d7d72e23c034620381728e41688334767e7fa0ce4676e58aa0cb31944f410, 0x7d57c614b2731353470137a281d7bc7cc7d72e23c028e2030ce45881545638045544f75170a40c17b12e14f03837c09a45779b7144f07ce83543a20523c5ab47d51e8c92cf3b64a442042d6132681d52b982f4a93384a400046643e2722531d0, 0x82f3aa3386131d52b94a912e0003cd7c57cd7d579714b0132737bc7c67cc7d77a281d81180d3ca7036817fa7571353472e23c034681741628e2030ce45881544f75140b4a41520ce0003468838174163cd7977577fa68181180d3ca7037c57cd, 0x5671e11350008178aa09a41681179b80d3ca7144f08833cd7c57cd7d579714b0132737bc7c67cc7d77a281d7fa6814027037577ce8352e275140b12e17b1521b143a40c20523c1d045246647d4398c91eb3b637c38003814f47442042d51e268, 0x7036817fa75712e46344f6402e27053f94038bc84f17e47415283012e00081709a8154168833cd7c57cd7d579714b0132737bc7c67cc7d77a281d6817fa8aa12e46b8c947446a8bc3804524692cf45541013514f42a78f25e1ec8d412e00050c, 0x81709a8154168833cd79714b27381180d3ca7036817577c67d57cd7c512e68d82234773646346b40b17b8aa8c91e14744698bc34615c17e47d12e00042942c1b83460008178153cd7c57cd7d579714b0132737bc7c67cc7d77a281d81180d3ca, 0x46a4638aa47b46b40740c2042724314384692ce8be4553c04030007b44151190c641b41331845309509a46b3c000089546a81741688368d82234a7363aa46940b43927215c40c34a00073623217b3aa00081781509a12e28e8c446b12e000, 0x4157b41190964184342c730e30c46845c0c934a0007b44150f341a41b11a4180f972a3c43c272973c0f60f90008c481741688346346b8aa89547b4538bc43e34a40345840b8be73643850c02414e4370240001b117e50c4767362d3413458, 0x7bb76f7b77ba7b67717727b32bd2441232e96305831f467416652a0c738b27753411c13e61b0c70007bb7b97717b37727b67b84151232444972e97127130137013ca2f371470363175a15326a7564024982314010f909634a4340c72c74680c7, 0x26b1660007b87b67b776f1de22a7641c91fd11c1230007b67727ba7bb7b57b776f26e5cf39738b5d664932e1e71f584258f11c0007727b37b67717bb7b57ba7b776f35d3651d882012926e1571232442bd53032e7de2111f38220c70c70007b5, 0x43311a2c631030b4184676e51fd0007b97b841575a75622d2311e040170c7593fd1f35f11c743b41e2431f44134540961f40002c724b5d71f40007b87b42311fb34a41341a41b30e30c11a41045c1fc1f30007b822d1e01fb1661c900043b6c9, 0x7bb7b841575722d1671221e01c91666245f10b01c54830a20a20007717b37b77bb7b97b84151671221f475b75c75640222d1e06e475970c2301fd1661fb0b00a25f11c724641e5e34b22436d73d60ee3e11984a30a20004157b409638941a41b, 0x35749728b1f475b75c4026f07593f17673372974410a20007b87717ba7b77b37727b64157b57bb76f7571e026e15736535d56552c12216719167439738b64961b13e25853448f28b0670665c81d458f1e72180a23a429643b0670007717b37b7, 0x7b57b87bb76f41575776422a1da15736535d0a25b32184b448a0f30a20007b576f7717b37b87ba7b74157727bb7b67b975776422a0131da3291e026e15736535d06708948a4981e720121826b50843b1221671911fb67462438b64961b0b0258, 0x4710351e21b60350004157b44144191191b60007b97647fa7570ee75c4026f07590f33f176716600033719e4290f30007b970c7647fa7574013f275976976a4023fb34170d42a3c81b66f142b3390ee0007bb7b76d26d539a0b00007ba7b3772, 0x1da58f22d58035770c01325813e5283297fa39a16764952938b28b0b05341fb1665d603575c4026e47593f17677684043b176a4713e83851e26f339347c3581564fc70d3df0350007b97b87571fb70c7647fa1e02314013f27597693fb3b170d, 0x2d476422a0a284258f5801e720121822d13e2585b348f15435741e1c726b03567438b64916853428b5e25f10ee1fb75c4026f07593f176776833734147042947142a17c03500077276f7b57b37ba7b77bb7b67b87b97648207571e015441e26b, 0x6f33c71561b517645147c4294652ce2c53bb3bd39335063f64e42b3187784120ee00034142a1561b56ac42934d0a20007717b576f7727ba7b77b37bb7b67b87b91297fa35d3650c72098221d88207571e01c02421212e326e1573291da859013, 0x7b97b43851297fa75c4026f03e935d3652098227577592301c07012d41d88201e02422e315441e26b0a211c0ee42a34b1e242b41c40813e4180614291551754640610004157b411909541b43843309913b46f46645b1802d346713e0007b941e, 0x1297fa75c4027597573f176776840476a3e835d3650c720982222a1c07012d46f06e40351d88201e02421212e326e15708938506149848a26b21843b41e5081fb2431671916dc4686d752a1f529744134d3310670350007b67717b87bb7727ba, 0x3c271a5e062c62d3dd7617603fb0610007b67b97ba7727717bb7b37b776f1297fa75735d3650c72098221c02421212e31d882075c4027012d48431235b303535615350812216761b57f1ef0350007b67b97717727ba7b84157bb7b37b776f764, 0x4cc48a4b511915441e49f13241245363e20234a0670007727bb7b37ba7b782235615362a5081f31670b06cc38b0670007b97b37727b64157fa75740175940271271301370279b79c3ca15326a4980895973d03c95ca3c37297176bf6f93ef72a, 0x7727ba7710351290c71c026e1570612d40670610007b37b67717bb7727ba4157b81297fa75703540175940235d3650c72098222311d88201e01c02421212e31578431230677648070893f276776976a3e738472a6f23c63c96f13ec3d153722d, 0x3540175940206106781180d01370279b79c3ca0895b37bd7bf7c068e4b431f4b50cd0f95973d00fa5ca6f93c36bf7290350008347c57cd1de76676568e5cf7c681b5d60890007727bb7b67ba7712422e336535d2d48431235b30670007b37b6, 0x37a8348357c581b54e7640137fd7fb7dc50c64914d7ca61b82c82e48f6f65382661ca5f10610a249816c62512858e7c28425cb7c60a20008348350cd0334895cb7ce0a200011c52c16c0610001d87c57cd1298200c71c01fa7e32098227577fa, 0x7de7f57dd0a26757ca3a36d35cc7640133a47c67fd7fb50c14d09c78782c82e48f6f65382661ca5fd0610610001c675714d37a8348351e441e2661ca5fd16c4980cd4894e87cf09c0c70336b909c0004150d00c70007dd7f51fa7e37e41c6757]
private def sub_c_0_4 : List Nat := [0x7574013f27597693fb1a770d42a3210a20007b822209c0000351c67cd7c51d82738611c01fa7e37e45b38348350617c77d18590137fb84258082c82e5347f50a25296741710610000351c67cd7c51d82738611c01fa7e37e45b375737a834835, 0x6490330001d80351c67cd7c52738611c08320617f73a71fa7e37e45b375737a7fa83483568e5291e37f57640137fd09c1e47fb84250758f58014d7ce7cf82c82e41e5d552848f1ca0336f64980a275c40280c7590f33f17670330008067647fa, 0x1715080330000351c627375737a1d87c57cd0337bd68e84401361d1e331f0615860330001fa7e37e48357c57cd7907bd7bf7c052968e3a731f4894b50cd0610000351c62731d87c57cd5b38611c01fa8320617f70337c767581b54e0137fb7dc, 0x43e89547b08f40740c2042b44388be20f7e881c4ff41e42b81318d42708f00075706145873640b08f00080f50c41e1b18c706100041508f0350001d87c57cd0351c675737a27303337576461d8407237258448611c07e47e38327fb52c7871e3, 0x74f3c47297177400fd3f03e071b3980a28be73651f0612a631c02400040b4133722d30a200041709109100012e8c48ca4533cd7c57cd7d57c67977577fa14b68181180d3ca7032730137a281d7cc7bc7d70248174168837ce83571479b472466, 0x34613514f68d8221e106100012e81741681179b80d3ca7144f08830ce3cd7c57cd7d579714b0132737bc7c67cc7d77a281d7fa6814027037574017ce8358c402403303505d61d3c63f28ca45308f8bc47b0917613c83f376002e6f97633ef72a, 0x1520d000017b4078be14e43708f0008174670cb8aa88389538046647945246c37f2cf3b741006100012e8174168833cd7c57cd7d579714b0132737bc7c67cc7d77a281d6817fa0244678aa8ca43b8c98c747146d06142a42d1b802400017c407, 0x856f93ef0fa72a4833c40a37297176906963d80610003cd7c57cd7d579714b0132737bc7c67cc7d77a281d81180d3ca7036817fa75781788341612e0243472e228e4670cb06146d8c946643e08f0d01ea46c14e27240c0240004388be40b439, 0x40281180d3ca70375740171446903323946805e6f93ef0fa72a4833c40a37297176906963d80610000247064168108988010ce3cd7c57cd7d579714b0132737bc7c67cc7d77a281d7fa68140281180d3ca70375740171434768a46847537d381, 0x6876246267e70610007a281d14b2737cd7c51717be8611c07e38595297f552a19c5085651de0610000247064168018108980610850624750240000247068014168108987f10610ce3cd7c57cd7d579714b0132737bc7c67cc7d77a281d7fa681, 0x3ef0fa0ee72a48948368f3c405a0a43472e27297081523f042e69714f06100041681081d3cd7ce81180d3ca71479b79c3ef0fa72a4894833c405a0a472970879f3f07767a37a10ee0007cc14b2737578357cd7c537d09468d8224892c4061802, 0x1f043b34a8047064b748b11a30c2c730e77a41045c7701e142917e4684402700ee00041681008509e0240ce3cd7c57cd7d579714b0132737bc7c67cc7d77a281d50a7fa68140281180d3ca7037574017ce8357144684752390984774500616f9, 0x4220995df4524ff2b97ce55c0630007e37e42d813c54512900040141623910b34a5ad3ef0fa72a4f62d812300020f1f011c4168108034b611a2e12df41145e1f21210007e48047064b748b11a8108154332d813c51511c00073633861b58062a, 0x62447f0994b748b2c71594680630002390fa5ad0990007367c50ee1213383ca8350638023946240992392f84344682c70630008047064b748b11c11a8138101298154530990001238047064b748b11c11a8138108151294530cb47206406346d, 0x3387360ee0636cc8021f343b0d341623912349f43420f4b62d813c72a5163ef0da6f90630003ca79b8047064b748b11c11a0d381320f81012981563e8120990d30007b823b3ef2244bd0990007c50ee7363383ca12106343b41e80209d25e162, 0x31030b2c66e546711c00081080311a0e87064a74c10cf0ee00078757f7ca7c361c0d30001d87cd7c52738611c08327e37e475703303572372585952c1e331f5081713a752a7dd84981180d68161d3ca3c63752f13577147038208224854013f2, 0x40476a3e83856f38160ee41681510a11c63f3182e81215b87dc8120b080243b5ac26b77a7701236757c76741715085297f55344e20f32575cf5e93932d34680630007ca7f75347f55fe3a539347045c4682d01230006497ca62480264c121000, 0x7cf58f0890001c07e32737571d87c57cd8208220670890130670001d87cd7c52738611c08321fa7e37e47fa7570330358348350637640133752f17fb8208223387fd0d382c82e3578068af00258f7cf80875c40280b80c75971980a3f1767768, 0x28e06471e5b842b0eb0f201e15055363c12801e0007b876f7b601e01e0007b94d40d70000b00e88104166e54c94134678122e80376f871e0eb0b00006f34c00cf8047064c94134c511a2e83e18107508120d77300b000081101361d20d54e221, 0x4800cd0e214d8105384160eb1ca40b41371e63d0d91334930640007575b37647fd58c7fa75c40280b80c75971937e3f131030b7677684043e976a3e82366f33c78060b04a84a74800e214d12d8104be5384166e58122661ca7064134670d72e8, 0x3c30f271d0370003c53c78065b38610cf4160a003741364964c5f869d6997ca3122511e43223376254404703bd03700081080311a0e87064c00cf0cf0003c780637e7fd7006f83ff70e0648144160cf8104c00e80b00008162358be7fd4a84a7, 0x40281680b80c7598be2357197677684043e976a3e86f33c78060370640cf4168124c90020004a84a70e28128100640003c780681637e45383f5b32358be40280c80b7fd8610b03c571e7300374a84a70640e20e174f8103fe3df41670e6ea706, 0xfa3c872a4833c40a774001e0002731d87c57cd8611c07e30635b30027fb0137661e354e76581b5cf0020000337cd7c51d82738610635b30670821c08321fa7e37e47fa7570358348350890d300282c82e8af8b158f7cf54e7647fd80975c01e, 0x8227fd01e0007c554e6d848517306300081180d3ca3cd79770375740114b2737d57c60137a27cc7c57cd7bc7d70ce01e81d7fa6814027143ef0fa72a4833c40a77297176937403f03d83ea74f7453e403700081d81180d3ca71479b6f97623ef, 0x2737bc7c67cc7d77a281d50a7fa68140281180d3ca70375740136071479b41609e8100850612f864f4770020332397be03505a46e61d7080913c63f201e03769a0a74830cd6ba3d271872a6b42ae3e43d53c83f33c37487213e6063723375485, 0x40181272a3c47290fd0373d27630613d83e070806300081180d3ca70375740172a6817fa71479b3c83f356a3c63f27457633e376074f3fb06100074f7603fb0370008358344890cd6db12f7234b554e0330000240ce3cd7c57cd7d579714b013, 0x8390670003cd79775781180d3ca7033f23c601e7068170240ce7c57cd7d514b0132737bc7c67a240168172a3990d976002e3456f976368d09205c37b47a81547746b3b63a928e6c506400081180d3ca71479b3c87577033f23c68177fa681402, 0x8170240ce3ca7036817fa7570643ef6f902e7603d205d0930670027907be0890927661e37655d20640004335bb7233755158227e873609200081179b80d3ca71481420f0990890008174670cb8aa47746344f4793472e270589537d14e84f46d, 0x80d3ca7148147ce8354890993c67068170ce7a281d7037573ef0896f902e7603d205d4678aa09246344f3473f90a000014b7577fd20d8224bb0820990003cd7d57c67970137cc7a281d14b2737c57cd7bc7d74837ce83548981180d3c601e706, 0x76368d56705c46b3f92030640003cd7d57c67970137cc7a281d14b2737c57cd7bc7d74837ce83548981180d3c601e7068170243ca7037574016810a072a0a60d947a76037b34568d0a70008113cd7c57cd79714b2737d50137bc7c67cc7d779b, 0x71479b7627633c80b000005d09305b09146d0a70003cd7976817fa3f30640640003cd79775781180d3ca7033f23c601e7068170240ce7c57cd7d514b0132737bc7c67cc7d77a281d6817ce83571479b3c80634890640a781509a09376002e345, 0x1e7067a281d7fa68140240171479b0646b43c47290cf7613fb05b0910d37084653f06970a44830cd0e40d94854c117312f7237be5866258320640007fd7661e37654c07907be5d20d90004171060d30008171180a73d20b00cf00081180d3ca, 0x79b3c63f203306471f0e477e7293c33c471872a82b50f3ef01e0003cd7977fa68140281180d3ca71479b3fb0a77087603f373f3c37297403ea0e40003cd7d57ce2cb7cd7c57c63607970137cc14b2737bc7d70ce03375781180d3ca7033f23c6, 0x8790fa4830640000ce3cd79750a7fa68140281180d3ca70375771479b01e71a5973d061d73b3c93fa3c372962c62d6383dd01e00001e7068170ce3cd7c57cd7d579714b0132737bc7c67cc7d77fa68140281180d3ca7037574013602cb7ce714, 0x2e09037b76381068d8223473874160d204d73670640b06305c0cf46b49a0022a621a51f04d0001af1b14290cf0003cd7d57ce2cb7cd7c57c63607970137cc14b2737bc7d70ce64803375781180d3ca7033f253d7a281d3e33d20cf0b06f9706, 0x7fa3e571f06404d3f37477610d38790e94830d90cd4854c117312f7237be62558683204d0003cd79775781180d3ca7030ce6483f23e571f7d57ce2cb7cd7c57c63600137cc14b2737bc7d70333c602453d01e4646817fa83571479b6387603c8, 0x81d75705b0918794830cd0d900246a3473765b354e0020007907be0d27661e37655d20d900048517312f7236255868320d200081180d3ca3cd79770375740172a7d57ce2cb7cd7c57c63600137cc14b2737bc7d70ce6480333f23c67a281d681, 0x8c488345341340b2d315915c41e42b40c4072704477092b41d04664328bc25644c0eb0003cd79775781180d3ca7030ce6483f23c602453d01e4646810137fa3f300277e7610640e40007d57ce2cb7cd7c57c63607977cc14b2737bc7d70337a2, 0x2cb7cd7c57c63607970137cc14b2737bc7d70ce64803375781180d3ca7033f23c602453d01e46450a6817fa71479b6387603c802e09037b76381082234738741673647068f7064138aa8150eb05c47345346f2d305c00038946723970681728e, 0x81180d3ca71479b73f7403c806400081180d3ca3cd79770375740172a7d57ce2cb7cd7c57c63600137cc14b2737bc7d70ce6480333f23c653d7a281d6817fa04d0e405c06471f77e50f3fb0a78797088108174830fc70604d0003cd7d57ce, 0x79f0647763da3e60907453f37617623d20900003cd7977fa6814027297d57ce2cb7cd7c57c63600137cc14b2737bc7d70ce64803375781180d3ca7033f253d50a40179b79c2ae72a04d79f7763da06409074f3e33d20b004d00005b091697090, 0x7453d800200081180d3ca7037574017186483f23c653d6817fa77e6ef0b07623f37453d83e07080a700081180d3ca3cd79770375740104d7187fa6814027297d57ce2cb7cd7c57c63600137cc14b2737bc7d70ce6480333f23c653d50a79b79c, 0x82b72a3ef50f71f3d505c6f97fa4026b47d57ce2cb7cd7c57c63600137cc14b2737bc7d703353d0247a281d70681481706309905d0930890a009206704d00081180d3cd7970ce6483c602453d01e4647fa68140201372904d0900a73fb002708, 0x46443c6483c63f20330023c33c471872a6b482b3ef6f950f71f04d05e0940da05c4684832f80cd4700d93478612671c07e37de7f52955e25e134100200064f05e05c0003cd79775781180d3ca7030ce6483f26814017140023c471879b3c33c6, 0xbd46301e0003cd7cd7c57d57c636079714b01300276d21936a68e54e31f7267de6315867ee1be7847895cc7ca0020003cd7977fa68140281180d3ca70375740101314b7d57cd7c57c63602cb7ce71479b2737a281d7bc7cc7d70ce02453d01e, 0x1131510010de16114b0138477267573757033f23c650a7fa6b56493203d468f89471f78168332104d00011315100e1870011610de14b01384772681b7573757033f23c66817fa4023c30a487971772977e7813776834783213916b5024000054, 0x181d0131e350817177414b31f5957e61fa0a175737572536a84734383400201e0d24b204d49804d00011315100e0011ad0de14b01384772681b7573757033f23c650a7fa02479f7447760e904d39105c73f78104d00016137739247805c000, 0x1871610016817fa3f33c87037573f23c640171873d09071f74859289e0920000011511130de75770340168172a7183dc50f09000005d0e987971c0670001610de1511871130016817fa4027577034013c66b43c47297173f278177e05d00000e, 0x4981cc0a00000011511611131877037573f26817fa4020673c83f30923c47177297400a059271b0e83d87080670000de1511611871130016817fa4020670923c47173f33c87037573f23c687b09976076302e0a00008760ea0990001130de151, 0xe1130de1611871fa14c14b7e60674e87037573f23c64016817fa4023c42d87298d766166d2ae89e3e365d8d820f4bb0ce3c805d3fb22f7088b03d85130dd3ea71b0e40004170dd0dd0001871133c47407633d20ce00000100e0130d20674b5, 0x66d3e30ce3ea71b0ea8a435169f0eb0005920dd73f0ea00037705646a0e900015111300e0de0011611871fa14c01314b7261e331f7573753c670340172536a6817fa40250a0a00810540c746369553d0cd4830674890e46b40920a0000001151, 0x69f8c53514745690a40f200000e1130de1ad1871616954023c47293fb7083f07a33d84631fa46a0eb2d84e44a74e820f1f087905b61b71c5b72292101d668f88f55c3320ee4e330d12a4560eb0007b94e50ee0001871133d83c44638d7453661, 0x16111318714c14b0f813181d0131e35083a717177431f5957e60a172681b7573757033f23c640136a6817fa40250a04d0a04b20810540c769553d0cd4830e96b405d3c43fb7297083f03d80eb14f3804690f20ea05571b04d00046381d8ab8ba, 0x72971705d3fb7083d84630c708114b0137e61fa36a7cd62784758a1e331f3f20554ac8ab4674538c52d846b8ba0a08970e40e400000115114c7036817fa4e40ee3b430d12b30e45a2931528810a00000ea71b08a05546905500015100e0de001, 0x1fa14b7e636a7cd58a7ce6271315083a71717267573753c67034016817fa4020810544630e96b405d3c43fb7177297080e44836876a95377fc6f94c08938970e400000e1610de15118700111314c6817fa4027577034013c63750540e96b43c4, 0x14c01314b36a04d6e32ec8327e78581c07ca7c962704d00000100e14c01372514b36a0f813178281d81b52c31f1e37265950a15081fa7e63a752a7dd04d7cd58a1cc0e44934b249806704d0000de00100e16111318715114c0131e30f831f595, 0x3d00000115100e1611871ad1130de06781b7c97037573f23c64016817fa40250a6b405d3c43fb0d30c28797177297083f03d860572d2a87a36022293af6527203022da0ea4e43270eb0004170c20c200000e81b7c95956517650e400000100e, 0x59271f0f200000115100e14c14b1d87d57037573f24016817fa4020d072a7180902ae03c0360d86aa7483db0d000000115111318714314c7036813c44ac03d08f0d046746d23c1ea8ab8a935151446c47943e7090d00008800d00d000087003d, 0x8b77d26201432217d17dd7c97258575fe7573757033f26817fa40249348a0eb3c83f33770d00f23c471774003e0725920da57e23871b7631b13e057b0d00008870da0da00088707207200088703e03e0001130de0011517037573f23c673d090, 0x81b0e484631f28685724f8b75fe7d26200d00810bd0c744f3022da0eb4e762b0cd0f36b405d3c43fb7297083f03b572d4783530d00003770be4780f30006556507ca0eb00015100e00116111318714c01314b84681b7e536a7cf7d517831f286, 0x1ad1517037573f23c64016817fa40250a3c43c36b409251779f82b7760900f23e60fc7984b94de1d10920008804df0fc00015100100e0de11318716114c14b01336a1310f872533504d1d87d57e57573753c67034016817fa40250a7cf1787c9, 0x1130de1ad00150a79f7766817fa3f31063c67577034014027177293e63da71b74572d5922ae06372a03748987b1180008760630630001510011871130de7037573f240168171f0643c472a7183dc50f1060000a44820fd0000de113161187001, 0x77605d3da72d11c6874631210920000de0011511611871131ad7037573f23c64016817fa40250a6b405d3c43553fb7177297083f03d81214780a472d7a32297200ea8a087e46712100016118738035b4774793ab1210004894bb0d311c000151, 0x7087603d88937456f92ae3d272a1210000011611871511130de7037573f23c64016817fa4026b405d3c43fb7177297088970f489363862d6f950f3d271f11c00000100e1ad14b7d281d53a3a71966817fa40250a4930650927177290fd79f118, 0x7033f23c66817fa40250a0d078378578c5d681d1cc85753a7741717da5d27c767b7d28b784659520d7fd5aa0920810c74b84bb0cd11c3c83f30f572d3c371772974089712102e7633e07450612ae04d0000011516817fa402729717757703401, 0x4027577034016fa72a7182ae3c35ca50a64872d79f77676e52c1e306148337755171a3e57360925923aa7734391520d000071f5b53780920000f50e34b206100011315100e0de18716100114c14b01336a1310f872533504d1d87d57e5757375, 0x1130de1613773f33270d10a35924b271f0920ef3787366604b330d30e45a12d0000811234b20ed12800088711c12300041610d81011c0001511611871ad0011310f814c78e81d14b01372536a3356be7745837da7bc3a77de7dd04d6817fa, 0x114b0137bc50a69556880f1330008760a50a50001131871610de20f81d53a17171a3e50a359288f14671f21019737843154312e23830d1bb43c6602670ef4cd13200088370623846489880147c12e0001513e54bb7360925920ed798092, 0x14c75770350a13114b01372536a3356be04d71a4016fa7186486817fa40272a2ae3c355178e81d53a7745837da7bc3a77de7dd5ca72d79f77676e52c1e30614831283e517186112d0923773f34b31320a50ed3b44b20561338a06a076b642092, 0x14c78e81d7fa14b01372536a3356be04d6814027577034016fa72a7182ae3c35ca3773f350a79f77664872d55171a53a7741963a77da5837bc7de52c76e7dd1e30614830d00925e85521cc4b24980ed0d60e775d0920001611871ad0011510f8, 0x52c78631f1e372678306112852a7dd4830d03270360a50ed4522d72e60a04e93d706100059206e71f12e3780d00000011310f814c14b01372536a3356be78e81d0927757f57da5837bc7de52c3a71e35080920001511611870011ad00e1310f8, 0x3270ed4ad03c0364668a98bd0a547b45178c8a30e44788463042db0eb4e40b70e70001511610011ad1130de18709214314c7fa1310f814b01372536a3356be04d6814027577034016fa72a7182ae3c35ca37750a79f77664872d55171a3e5782, 0x1511611870011ad09214314c7fa1310f814b01372536a3356be04d6814027577034016fa72a7182ae3c35ca37750a79f77664872d55171a3e50617e50e70d04ad0e34914837dd04d0000011130de16101314b72536a3356be7e57837fa757, 0x4837dd0d00007750d00920000010f813114c14b01336a72533509214304d3a753a7750d004d00000e6be8577f50d00a15083a70e752c52a7260d000000e7e57d57830610e700000e1e352c7d56df0611780d000028653117312f5d66257c9061, 0x3f205d71f3fb7081210f412d0003c981150a79c3c673c5ca3c312800000115111318716175770340150a6817fa3c83f30f50373c43c372a72d3d50eb0000011510de1137577034016817fa40250a71773c2ae3c63f272a0370ce3e3037000491, 0x118716150a6817fa12d71a0cd1323c83f30f503772d3c312d0000011511611871130de70375750a12d71a3f23c64016817fa40205d6b43fb3c47088930f450f12171f1320001510011611131877577034016817fa4023e50eb1286b43c46fa, 0x4a514d0007104a613e0000011511870de1137577034016817fa40214b4930d012d7183c46fa7173c612105d62d3fb0f47081320001130de1511611870017037574017186fa3f23c66817fa4023c47173c83f37407451213e002e3fb0b0121000, 0x7206f93ea3e57407470da3d23e214d13e19a13e00000116115100e1131870de14b3a71967577034016817fa4020137181213c46fa12805d7467177293f23fb3e262d7088930f43ea6f97400ce0da13e49814d1cc18e48a20d2214ff14e0008b3, 0xd64981cc48a7651e35fe52c0a303a46413e0001510016817fa40270350a75771773c0373f20fb74070859202e71b7633e015000000e00116111318715112d1967577034016817fa40250a1286b43c46fa7177293f205d0ea3fb7083d889371b, 0x71a73a3e559206e71f14e1500d675d5373dd6f97603f815300000e3a71964981cc48a48922115000008b08e12e14e00088708e08e00011318716100100e14353a19617150a0136817fa14e12d13e3c83f31503c43c30f264873a72d06e0fb708, 0xea3fb7083f03d871b7203ea3e57407470723e27630da15008a12e06f72d2297a31530001511611131870016817fa4027037573c83f31533c46fa7177290373f23f074070859202e71b7633e01530000011516817fa3f301372570350a14b0f2, 0x4011537186fa3f23c66817fa4023c472971701372550a14b74605d62d3e63da3e23fb7207083ea7407630720da15008a12e06f72d2297a308a0001510011611131871ad7577034010137256817fa40250a14b1531286b43c46fa7177293f205d, 0x15111318700114b01372514353a3a775770340113213e1537183c46fa3f208a0dd59206408a0001871511130de0017577034011537186fa3c66817fa4023c472971750a08a3f37453d870872c3fb0a708a0001871130de0011511ad703757, 0x17b1964016817fa4023c46fa4ac2ae7fd5f046787e7827e50e784a1cc8468b763e7d11536a842c1e11540004017184ac1507363b48c617b77362463a1b18021721fc1533185f042c42245c2572d04401500008807e81530005875be3b48be150, 0x3a70d00363277cd6be7fa5f04678a946645235103c46d78252c78681b72678352a1fa2d72e67dd6274e762b4e845058a8470b93580d32711cc6161550004170b90b900015100111318700e75714314b01333509253a7741716be624802703736, 0x17267a15600015100104d7576817031310f814b01372536a3356be14309253a77417108a3a70d01504017fa4027363b417b7736241b18021721fc40c15472a2ae1558a34637321550000de11300118716100e14b01336a72533514309208a53a, 0x8d34108811ec0cf15700015100100e6817fa40204d7577031310f814b01372536a3356be14309253a77417108a1504014ac72a2ae8a48a319664244f4638a98bd0a52c38a07327054747825fe3517e50e784776546f84a1cc8d38468b78817d1, 0x28e77946b4538be0a241340b81c8cf2d341e8134ab44c2b41660000011517031310f814b01336a72533514309208a3b404d7576816be53a7741711504017fa4028a34ac8a472a2ae1568ab76b8cc46b8c535103c8d447452c8bd78345247d2e6, 0x16843225e81c16c44325644c2b440c44101a1ec42f3721660007b37b701a01a0007707068178c777a15916c16c0003c03188cc45416c00020543270681728e8c446b8bc88342b41e17d40c42972b0a28ce4ab2562b444c1680007064678c4817, 0x6816be53a7741711501964013c403672a16646b4660a57827e50e716822b88141e16e5fd2a924b6f98d23dc35e6541660000011517036817571b10cf3724071ec1680008801661660007064678c44668bc81728e77946b88345347a166437205, 0x4d1310f814b01372536a3356be14309253a77458715770308a3b48be7576811711503a74017fa4028ab4671662ae72a5c203d7dd7d152a16600000e0011131871511310f814b01336a72533514309208a1578ab4678c58a07033b48cc04d757, 0x46645247935103c2e146d52c7867831fa62b3573585ca1550001510de11300100e18746714b0133356be5873277577034016817fa4027172ae72a5c26fa87e7d12213f27827e57d50e784a6ab24f84630287b3e30ce4f54e82dc16c000151001, 0x46716c8a93c303646645247903c2e152c7867831fa62b35764855115700015100118711300e0de1611ad04d7576817031310f814b01372536a3356be14309253a77417108a3a70d01501967cd1555873b48be1574331665f04678a916c3c3036, 0x7dd2a92ad16c6f960422815500044325e46b46620543225644c2b440c44101a1ec42f37216c00015116118711300e0de0011ad7037571310f814b01336a72533514309208a3b47368be15504d6816be53a7741713a70d01501967cd1565f0433, 0x5c203d7dd7d152a15500000100e1511310f814b01336a72533514309208a1578ab4678c58a07033b48be4338cc15553a3a70d01961717746be68175703646646b8bd0a51687825fe22b8817e50e784776541e29384a1cc16e12b8468b75fd410, 0x3b41578ab1558a34ac8a476b72a46b2ae8c535103c46a47452c7868bd7834521fa2d762b3593586b41550001510011310f814b01336a72533514309208a1578ab7037573b47368be04d6816be53a7741713a70d01504017fa4024671552ae72a, 0x1578a35f04678a946645235103c46d52c7867831fa2d74e76294e80d310435735875e15500041510410400073246315700015100100e11316118704d7576817031310f814b01372536a3356be14309253a77417108a3a70d01507cd4017fa402, 0x7034016817fa40250a2f171a6fa72a7180f70eb6b416c0008700f70f700015100111300e1870de1611310f814b01336a72533514309208a32753a3a71717746be7577034016817fa40204d0d01501555876247368027731b117215472a2ae036, 0x2ae0e503646603c52c31f1e34b20e500015100100e6817031310f814b01336a72533514309208a75704d6be53a7745877367731b18a91551717cd4017fa40215015472a2ae0b403646603c78252c78681b7836271fa154000001151161187757, 0x3b42c38be7366a85c27d115400015100100e1551310f814b01336a72533514309208a53a1961717747cd6be7577034016817fa40204d8a35f04678a916c4931501543b48be7360e572a5c287e7d12217827d50e76ab1cc87b48a0e5000143493, 0x33514309208a0e54638a015553a1717746be6817fa40270350a75704d15015489a2ae0fe3c303672d4798a98bd4674741563510485876a73381540001510011310f814b01336a72533514309208a0e54638a044f75770340104d72a4ac467154, 0x9208a6be7577034016817fa4020e54631544930f772a3c46fa71772905489752c4ad7e50e50001510de0011131611876817fa40275770340115650a0fe0f772e3c43c36b472d0f50f70008800f91560001510011871611310f814b01336a725, 0x3c379f72d86f7763d70e500014372a4ac4675c203d7dd7d152a1760000011511131877577034016817fa4024930f772a3c46fa7177290ff8974c01750004150ff0ff0007368023b46241540001510011131871551310f814b01336a725335143, 0x1e13406487045120f20dd5923c406415400033873617b7731e10cf1500001511131871611ad0011310f814b01372536a3356be7577034016817fa40250a04d14309253a7741713a708a1550e58ab1545873b48be17515016617689a2ae72c3c4, 0x16f43034241f4295122546ff5ea1583b06112b463a1768bf17c19a1660008b34dc17c0008870f017600088734a17500033808515542e6e74302c46248021704711660008870621550001511131870017576817031501de33850a1af1b10cf568, 0x8837068988017f143030d30e46118d00015100104d7577fa6811310f814b01372536a3356be0e578e81d09253a7741718227da8207031503a77bc52c1321541666bd1de33873640140246343b4706bc17539f5ac8988660a345462480e4685b4, 0x1751fc6240e500033873656380262412c4314366462c74694686bc1910001510017576817030e501314b36a04d0f872513178e81d33509253a7748226be7da8201507361717fa16656380262418d1915fc06b4682c71660004304642c4191000, 0x46a34c1e64694393861910000e50f802702c04d7e238f5ef1317251ba53a81f7e316600015100104d0f81317577fa14b68101370336a7253356be0e578e81d09253a7741713a78227da7bc82073652c3381501321541662321e141d191463470, 0x2361a71b567c1b643c1cb2b017b4498832007064390981a70003bc1ff3bd17b7f18837061b600023635738626c47843943c89823717b1b50002361fe67c38626c43943c23717b88389870647c2f81a70007641c38742361e476779b800357358, 0x7d57d265581b1a71b517b22323780c4393f536e6f313100088370612e26d29808509e4654404468982f82b04481b50002361a71b567c38643923717b88308570664f09e1a70001ca2361fe1b64481cb2b017b4498832007064390981b50001ca, 0x1a476e53a76658b1911a70007587c05085027745881910005946217841660001510de00e1611131871310f804d0e57e216d5ef02738f02c50816676480018b1c387576720d02a23611e7c176d2195b25a625d7cd16335735819153a86c5991ca, 0x43b41e25e1c70001ca1cb1c567c1e41e55ee1c50001fe1ff6141c500014c7e202738f5ef16d1b51b681f7e58321b50007847ef1be6e38325296211431b600000e14c7e202738f16d1315877c51667e47e31a718b7c17e611e1b500000e1fa5ef, 0x4296491a513072766338c13000015100e5d481b7d55942ec6f33eb80c3e87cd14325d53a5081ca2361c517b1c967c1fe43b61204e4af0390fd72c7385921c50004150390390002361ca1e434043b1c74411fe2b162844024e2ca43006b1c9000, 0x7e0006b555c1601d40001c941e43b1741c900000e0de5d47d51c961272739131b6b51c900014325d1a504e5404af0391c900000e0de80c1a681b1a916d7e267c6283401306b555c18857a33f2c972766338c13000000e0de81b16d7e23202b5, 0x1301c91d407e1601741bd04f5a64af7d30fd06547e2ee07e0000de1611873d422b6491773923911574718a33248d01740000de02716d14c4291b41a517422b7274631bd3525a61600000de6550341d531b5a672704e4af4b80fd3681607d307e, 0x78b6f41740007527557543ef16000014c1b27c71300001510de18711300e7cd14325d6f314c7e202738f5ef1a916d1311ba76480018b1c387576702a3e83eb11e16380c7c176d2195945993f386c2ec7d27d17d565553081b7f35d41c51a6, 0x3c47397403f41d400018711371e7451d43e90f17461d40008760f10f10004170f10f10003c43d37221d40000441c51c90000ad0784671c500087007807800079471a1bd0007947151b40007b62a11a600017771173178b7911a500078b78d177, 0x7e202738f5ef16d25d14307e7ef7841b652958713016018b1741a51a401479279353a3d61a61b41bd5fd7043c61d44874b10ff07e0001516e81d40791d60454681d40008870450450008870ae1d60001511131876e86f33d980b1c971e7451d4, 0x79e7271b211e7c176d21958786c1b65997d26550fd4900d00e111e00002714c7e27d602a1b21b20000de7648003e91c37671a70001871137648753f216300000e1b57cd14325d14c7e202738f1311631a77e618b1300001510de1136f36e814c, 0x4781e00007b533e1de00078b1da6fb1da00081180d3ca1da0007881be53a85d24c7255881b20001131611510de1871ad1301b507e14325d14c7e202738f5ef16d76480018b1c38757671633c83f537380c80b3c33eb1a771d6f96ed3e63c17a0]
private def sub_c_0_5 : List Nat := [0xac1f30008760510510001614ed4d08781ef0003d939e36474546889e0451ea0001131873ef1e01b479440172a3c47221e51e674774639e36489e4680451e700036339d0424651e60004b14871e21e500071a7150ff1e20003d636174736339d, 0x3e87c91317c67cd53a1a65ce1de67c3a41e73e93ef75824c58b24f3f01b47944011e572a0a81e63c47217227291ea1ef04e4b31db2251f451c53b1af1e60000de27c2965dc7890340a84d01f40000de43b27c2961ef6bd0511f36c21ef000876, 0x53a1a65ce1de67c0141b21a57927931da16058707e3e83a41e73a61e63614634780403634907a006f79d79f1e600000e0de11318714c7e202738f11e1a45ef16d1b51ba1b61430141b216017407e25d7ef5291307846505871da1a5792793655, 0x47839d1e60001131871611f53c43c373e7341001f500041710010000016118739b73c7293c81e71e01ea1f50008871031ea0008761011e70000de00e1ad13016d7e214c02738f1b511e1ba7846555ef1b66507c913114325d7ef5297c67cd1a4, 0x4027a77a91f53e275f7633cc1f500075e7aa1f50000de1ad13016d7e214c02738f1b511e1ba7846551a45ef1b61430141b21a57927931741603f07ef25d53a1a65ce1da58765052907e1e61bd39b3614630404b149048704e1f579d79e06f7a0, 0x141b21a57927931605871e63c61f51bd3a639b3614784633630407a049006f79d79f1e600078b6f480d8113ca6fb1777117317917923ef7543f079371479b79c3c63c95ca56a1bd3c372a3d672973c71d6e879e4013f87a071f3d77a180b7a4, 0x7317146fb7913c379273c3ef3d67543f07293f43eb80b7473d71770000de1ad1a57921605ca2291007a47347a51fb00000e0de1131ad13016d7e214c02738f1b511e1ba7846555ef1b66507c913114325d7ef5297c67cd1a453a1a65ce1de67c, 0xaf00041506d06d00000e0de1511da1a57923d67cd58b24f25d1fd3e80c70ff71f5a365960725127c2964d11fe0da0725c71ff0008804cf1fe0001611871741603f01fb3c373c7293c81e71770dd73a1fd00073b78b1776f481180d71179b3ca, 0x6507c97c67cd5ce1de67c6551a57921e65891f61da2250af7937941e507e1bd1b43f258b24f46344f1db04e7051f453b1af79551c0791d64682000000af0740404630af0001ad16065014325d53a4b14904870af1ff79d06d06f79e4787a039d, 0x2250af1bd3c67941e507e1b43f258b24f1a91db04e3491f453b1af20151c39e2000004685c43891598a04676af57157e0ad3d271e2010000de00e7e25ef02711e1a41b514314c38f01416d1ba1b61311307847581b225d53a24c1a67ef529587, 0xaf1b47941bd4011e572a0a83c47227292001ef72139d0760424650af00000e1130de20014c7e202738f11e1a45ef16d1b51ba1b61430141b21a579279313113078475825d53a24c1a67ef5295876507c97c67cd5ce1de67c6551e65891f61da, 0x8a63244d06c26bd1f31ef00039d0760424651e60000de00e1131877e214c5ef02738f16d1b511e1ba1b61307846507c913114325d7ef5297c67cd1a453a1a65ce1de67c0141b21da1a57923ef7931741603f058724c75807e6551e65891f6225, 0x53b43b1af0bd51c77352448a6fe1dd00000e1871130de3ef40172a3c47223c63f27c63a40a843b27c2961e67211dd3a61f874774651a5a23d989e1267204910dd1dd0001871132253ef40172a3c44711ef5dc2c01dd45d4362fa1dd000161187, 0x1f453b1af51c7730791d64681dd00000e0de14c7e202738f11e1a45ef16d1b51ba1b61430141b21da1a57922257937941e507e1bd1b43f20af1307846507c913125d7ef5297c67cd53a1a65ce1de67c75824c58b24f1741605871a91dd602296, 0x2968131ef1f40007104e11ef0000771f33794661e600000e0de7e25ef02711e1a41b514314c38f01416d1ba1b61b21a57927937941e507e1bd1b43f27cd75813125d53a24c58b24f7ef5297c67841a65ce1da5871306502251dd1db04e349, 0x11318714c7e202738f11e1a45ef16d1b51ba1b61430141b21da1a57923ef79317416058713078465025d7ef52953a1a607e1b47941bd4013f21e572a3c47221dd1e60fb6bd4c88be1f453b1af1f851c0451dd0000fb4c88be51c0791d64681f8, 0x24555952a44042360216b0270000de1511da1a57923d643b46306d1fd3e80ff0c70cd27c71f1ff5591fe1235927332010000de1131871611ad3f03c279d72a3c379e7297a01f83d712380b20000087687010f1f80000740400a94631f40000de, 0x52a7d27d958907e00000e0de1317e214c16d5ef02738f1b525d1437cd07e13011e1a41ba01453a7ef7847581b61b224c1a65296505871601741a51da5ce7c67c97921de3ef67c0af1dd1f44b14904872001fd0ff0bd0cd6596072011ff2be705, 0x8466311ba0007e58597de1b500000e02707e1c62650af1301be7847581b553f7f783b78a07e00000e2197dd7f57d958a5391fa17161f1b50005945077e33a750c53f7dd1300007747755075391be0af0005877747c15078211be7ef78414988e, 0x7c121936a2012010001b52012027c772668e2010007847897ca8476d32020001ba1dd1ff2011e37c768e2010001dd1ff7651e307f67759981d7e22c256720100084c5867bd31f68e1ff0008501a419c12f17362281d78450c58607f1dd0007e7, 0xb514141e4575c41410008870b50b500000e1610de1131877e459472720a58c7921a52018003c818f81d02758761f2650df7ca18311b83a81e14d21918e54b39f2090007a07412040003f53f36f37493e82030007ef81d7e46c67ca78a83a81e, 0xe0de1877921a57e45942018007641c37678753eb80c3f33f57083c87581be18f4b10277273c279d20a3c379e58c71e71d20388a20472a72f3da7291f83fc0dd1054ec2da2097747757c57c14fa4d883a18311b7f77d248714d4895aa1ca11f, 0x20615957842a1041844897280b20b200045243b46347d18142281381625077a77021117e4074292061eb43a20600047045c2cf2110008805582090000b71050b84890b514d0835c469447004f0b500046344f4778235fc14d0001131611ad151, 0x7c183a7ca7f77d26505cc0b77c67c70b50b246344f15704e3a82066512c93122da6778c658c2361d54877c813d0b20004fa55b1d520600000e0de1130011613277921a57d27f718f0838a36945f004e46743b8d04f28a922b3512098ba47148c, 0x844770b20000de44f4637921a559461f7ca83a2197897c75877ef1be1570b52c92da68e58c37620a4776033bd24d5cf13d0001574636314b23762361e447777317b3bd8cf5cf1cb0b50000de00e7e45947587ef1be18f81d7921a54b1774775, 0x5942017648001c38757670ff3c81001113eb37372774980c3c379e3c23f571d20471e3da88a72972a1f80b20000de1871137921a54b10277e481d5941be2017648001c38757673eb80c7083f31410b258761f2650837ca83a2196020b713d0b8, 0x5872111e400085d20912f21100085c7c120900000e26528d52b13d81a1de1cb1e400082614167c1cb0007b73ae14100013d7f55395fd17113d00053f6027f713d0000275071307742655871300001871611ad0de1131517921a54b107e7e40b2, 0x1130de1ad1516e872779d79e2047493c288a3e572a1f874274a3da22a00080c80b7493d77417a02240000832222230001be78452b04e4630b713d2220007ef0277747757c10af5292657c75891497d221800000e1431307847ef7cd25d0271e4, 0x3f572737380c80b3c379e1a771d74c3c13e67a02230000de1871137921a54b10270b225d1431307ef7847861e47648001c38757673eb80c3f321858726522352b13d22408404f0b84640b20000de1131ad7273c279d79e22471e3f522a224000, 0xde8003c87648753e86f97041c37676f33f580b3733c371d6ed80c1a73c17293e610e1f874374b3d522a0005941307e41300000de7921a50b22231e40b20001e407e2017e45941e40001511131611ad0de1876f96f37648001c38757671633c8, 0x85708822f46807b48929415507c46907b0007b37727b641514525f07b49707b0002300ba0860514662310008760860860008760ba0ba00008805322f4682300008870bc22f00088705305300088708808800088710922d0001ad113151187161, 0x76787558c4fa2da11b44f45c4876bc3142364341450000de1ad16111318715100e18f1437e41e47648753e86f96f322a22d1307587841be8001c37677043733c33f53c871d6ed72980c02758761f2651717ca78a83a81e2196027897c723152d, 0x6f96ed80c1a73c17a079e7334b122a0dd22d1111307587847ef1be0277e414318f4ec07b7747757c183a7ca7f77d26505cc48922f0b168714514d20f20b23523747033007b00071029a2370008872322350000bc8182320001131870de7641c3, 0xe78481d81b5941fa76e3906287650b10001871131510b24b10271e47648753e86f31301be7ef78422a07b07e78621858726552b13d23007b0001871511ad00e1130de1611e48007641c37670b28757043733e86f33f580b3c83c371d3e6, 0x52c7e418f65065906117124f4871ea7476b05c03c822d22573c4b42f423100018b58728d2650271412311455947e57e452b21800018b7ef01252b31f7e414363114500018b78b0127847ef85567701200000e5947e43905078547651716d3130, 0x23500000e07b18b0275871c628d0b11302311be2310001ad0de00e1611874b107b1601743f00b21da3ef1a57936bd1b420012380b3d77a079f3c372921858708818b28d2651c63d68960271307ef7580d481a1de05301246876517356358824c, 0x1de73c2f10542420b600046369b0b72420001437e478417418b1602351412374c623700000e1611870de1130882656bd12373380b3d71417651730d448781a1de0531ea71f7476b03cf3c83e973c3c67604003d272a23700078418b62201231f, 0x28d2370000de1ad18716100e0b207b1da3ef1a57931741604b10276bd1231b480b2003d63d77337a079f3c30dd2317747757c50b65945077e423100016118716017412380b3d718b1be7ef78449014323772372528d4954c61ea0b67475cf3c8, 0x4b12316e83d63d91b41bd79480b0ff23724477477524624d0127651731e51e500031f1e34b224d0007237254952460001be18b02758726528d2430d414514124400008408304e04f46924300007b18b0275947e476e5074b2774171765587625, 0xe0275947e45077745871c628d0b11300b100007b18b23123723100024d1be7ef7842317667655cf2310007847ef1be24d4b224c12f5cf2311412310007847ef1be24d4874b217124c65052c7e42310000de1510b207b1a57931da17418b, 0x26a00087010225f00087f25872a2580000010ff24e25800087610124e00081180d3ca7143c456a7291011010000b17847ef77417158726528d13065061f23724400000e7cd14325d0270af52b58781a04c0811cb2370007e439076e765625130, 0x26e14325f3c47291e708605169c25f00072a25f08705269d25f0008700520520008700870870001be7ef52c26e00018b0b17ef1412372352370002f172372528d38f53a1434c61415cf1de05469b26c00018716172a1f825f7353c373473e100, 0x8545394901a64ac53a1732710121de0546c156c8ab19d1886e049b87b1660003de12f72313483558b2710000b17ef2701661de05108669c1660007ef7840d467626527000011318718b0b17ef1601743f05872652370d41de01276517358824c, 0x2370122351a61de05414353a56c49018806f4ac47e20f20b43816600015100118711300e0de4b11e523107b1601743f03c47291e70b224e0cd3c61da3ef25f7c57751a57932581b43d66e820018b2440b17587847ef1be3270276507c9166143, 0x2370000272705945077e57e377452b5b226521800000e18b0b11be8261412186287c51880001511870011130de1614b107b0b21da3ef1e523125f7751601741a57933f02581b43d66e820018b2440b17ef1be3270273c424e72910e734166141, 0x52b07b0000de15111318700100e4b10b207b16018b1741a51da3f07933ef1e52310b11be7ef7847582442581b43d66e820026a3c424e72926c1667e41fa76e18801276558858b7c501200000e18b0b10121de1e32182377cd01200058b6287cf, 0x2c207b1880af6315888541880001110272472c207b81d1431666220d414118800000e0272472c207b5837c51110e48511660007713011110001871137648751110b222a0b20000de1871137648001c38757671001112240ff0b20007e57e47e3, 0x23100007b0af52b1be25d5832180001ad0b207b25d14352b7ef4ad5075951717656510fd79d1e21e51fd3a722150c1e50001ad0de11318779d79f7761e27a13c60ff7347271007a309c73e50c3c43a77351744023d780b1e500000e111027247, 0x71f20025f7341000d373e7617623d225f00000e1611137d518f0b272303b87918457c08b3e946a25f18642d8a068914625f00026a73d59225f0000de1511a57921da3ef7931741601bd1fd3d62006e81fd0007747c184d5b62440000af2187da, 0x3ef2f10ff0541b42423d62006e827000000e7257235837837755cf52e4067c628626c00000e1130de15118f81d0b27237ef7d57da4ad7835952867651cc6512441601741a51da7927933ef1fd3e80cd09c3c60c72f10ff20d4bc1b40df3d66e8, 0x17177407b23161f81d25f00000e0de1511611870270122472c207b0b211118872528d1e523181d18f25f67614165117126c1be2015cf1601741a51da3f07927933ef2701bd3d66e82001fb3c373c7293c81e71ea12374780b3d71e5000151, 0x11118878359572372528685720e20e0000de20e0c720d4b820e0001ad1131610de1870fd79d14325d5ca3c80d108b73c4b84cd20f20e1bb4385432770cc14668b28b15e15845720e00071067f28b00003c0a50364662770003a750c53f7dd271, 0x76565120e20d5a64b80652970001ad1611870fd79d5ca3c83e973c73a27706e03a0a346420e0000270122472c207b1e548617125f25d14352b7ef27118b11120e5956517651e500000e0122c22470271e548625f14325d52b7d57ef49219607b, 0x7651cc6510fd20e09c3e820d5a60652982777291f872a87e4ac03d46729800000e1ad79d79f7763d780b7d50fb3cb10c4bc7380da03e6cf6ca2980000de1e50270122472c207b48677417125f25d14352b4927ef27116018b1741111884b228d, 0x2c229823181d25f07b7ef7da77552d2a118b88b7c752f88e2b00000270122472c229825f1e51882462a100000e0de2971e50270122472c207b25d14352b0af7ef7d54ad50727117119616018b1741a51da1111887833f07923ef4b20e428d286, 0x3768000b812e36d2030830b74772b50001130de1511871611ad8003c87641c37678753eb36c6f32231633f537822a37380b12e0dd3c337773371d79e3e620420400000e07b7757c57c152d7c788e67552f7d27d988b58a7582b1000027012247, 0x7641c37678758003f33762b530322a2244550832bd0001131871518756f322337830522a45422f2040001131870de1517641c37678758005831be4ec20480c3f33f56f33e82b52240830b70b50b50000de1131871518757641c37673f56f336e, 0x1871131517648001c38757670b563120480c3eb6f322330522a08822f4540b50001512043f33f53036f33e82240840b84502040000830b730244f2040001131870de7641c37678758000b52043e83eb80c3f32b52bd2243020b50001131870de, 0x1fb3c30b673c7291e70b500081d1437e47e77c158a6207d20b50000270122472c21e529729823125f81d2b00b518b11118824d2a14b272562e7655cf01200000e81d0272472c207b3062b158361f0d47ca83a2197897c768d0b52010b50000de, 0x68e14325d5291e500002758550728d81d67776517358652e24c0b600000e0de1511871610128320275024862ec6e37ee52d56426524781d4c658568d1be7587c50b516018b1741a51da1a61413f07927935e22353ef2462701fd1bd3d66e8200, 0x4f0b82a343c2700001131870de1517641c37678752243eb6f36f922d26b00080c7081052240001131870de7641c376787580022a2232243eb3f380c20400004e0b746343b26b1fb00000e2c21de0b61be7585e272576624c1e558b7c50b6000, 0x4b526d6f33e872720a0df58e11b0b200005322f46844026d26d0001131871510de76481d18b7ca6551fb2047d162021981e87520d1ca0df58e2703e836b0466f341e23018311d6371ca0001131870de2047641c37678752237273eb18380c54b, 0x80c0b82034640486e71ca00088704b04b0001131870de1517641c37678756f32233f533686d80c46907c07c00033734080c11b00011318700e1510de18b7ca52981d6202195cd7d15997587c16554860b28757645e21e51fb20426b4b41ca487, 0x52985881d7ca6206552195cd7d15997580b211b07c22a20422304e0b733a46343b4708a322b5f037234617e07c0001131870de7641c376711b18b7d187526b4b407c3eb1ca80c04e0b70b847007c0001131870de1517641c37678758003eb04b, 0x7d26550b22042306f33eb80c04f0b80844640b500004e0b70834630b200000e0122ec6e37ee5020278320b581a2c20b618b7e707c1be40650788b59981d18f7d27d181e53007c0001131870de00e18b7e77641c37678758325024862ec6e37ee, 0x50781d6551f62253ef1b43d66e80533cb08820080b4684347336593d78663187a065d79f20f0dd4fa1ca18418639f6e660744842d2870505481ca0004170500500007104ef1ca00004e08346311b0000de18711315176418b1c38757677e7599, 0x55708779872a1f027a5f11ca0001511130de3ef7ef50781d7e54865996552251f611b1b41ca3d632717b8c67986e81f722620f20065931881649c4354638a98bd8a047345f4740300300007717b50300300001511ad0de1611130fb7ef7e5599, 0xde1871f04fa16216442b1640001130de1878ab3d63ef48639b3a95fd1ca1fb4678c505272a3c472908646b4662031f04fa16216442b1ca00000100f5f12030001131870878a38a472a46b3c40517291fb0001510de1138ab3278a08d446743f, 0x7738c67983c412720f1d572905110e4667348bd47403b13f19051d1db22655c5201840520008804c213f00018711300115100e0de8ab3273ef7d54861fb4678c505272a3c431e72908646b46616400f5f420348c1fe7c929d67341e13f052000, 0x3d93d680b1b424313f0001131873ef3f050248605287f04e08311b72a1fb8ab3c44677298c508646b05200000e1511871130de1613275027ee0303ef3f07ef50718f81d7d57e54861b43d62ea6e82006598ab1ca0528a04670878a476b72a17b, 0x6e37ee50202707c7e57ef03052d26524758503000000e0de15101250202707c7ef50781d7d57e54867ee2c25851c62650b51de84b28d1601741a51da1cb79279303005213f6e83cb6bd16480b1b48665632eb2ea66a030000053088468164000, 0x18900087e4ac03d4671fb00006e0a303a4641ca0007b82150b50007887bf50c5997d807c00000e2477c07887902ec03018b7e77bf59905200000e7cd14325d1a653a72312f85458b0300000270125027ee6e303025d1435075297ef012000012, 0x19f2e151059e21f2030001ad1510fd79d79f7763d780b20e3e814325d1ca71b7203e919e3d673f53c6e803e6cf2ad44019e0001ad1130de16180b79014325d4900fd79d79f7767880b52171b47201ca3272771fb72973e72a40287f510499189, 0xde1ad1437e507c16017479025d49018b12f7be1736510fd79d79f7763d780b20e3c67238541a57923f01da53919d19e3272777294027347a57a422953b72222b1278c68be1fb73720387f4e419e0001ad16118711379d79f77678873e59f3c8, 0x150131967c07dc8625c82b67c261b4ff82c0150007883a77bf50c19e0001ad0de1137e514325d0127887be79053949024705207c16018b1741a51da3f01a67927933ef53a12f1736510fd20e79d79f3c67763d718950c59919e18900000e113, 0x21f6e851459e19511f26d27000088049d26d0001ad0de1a57921da17420e3e80fd79d79f7763d71ca71b3e973f03e6cf0724682430005027747231736252150007be7bd7907667651e35d220300081d18b3a77747bf015015000171502784838, 0x4011f871e3277be7907bd01521525d2702475424cd1bc51429719a8be5151bc0008804bf2970001ad1130de1611871513a71a57921da3ef7be7907bd0152150fd79d79f7765027e51437883272771fb72973e72a4023c81f873451071d4e4401, 0x4016e829719b20f5151bc0001ad0de1130fd79d79f7760127901897bd0152033a716017424319420e3d73f03c680b1bc1bc0001130de1871ad1611510fd79d79f7761430127882777294025101fb73e3c871d21f1893a71a57921da3ef72a734, 0x80b72973e71e72a4023c81f873471d4e44012db6e859c21721f50c51419519a7735158be1bc0001511130de0127901897bd0152031437887be2151bc50c7bf1601741a51da24320e3f07927933ef2253272771fb3c60b577372971e72a1b41f8, 0x3ef3f07882581b43d60b56e859920026a3c424e7290bd2f408605144f4668a38a95f04672170001ad0de1131871611510127901897bd0152035027e51437880fd79d79f7761bc11112f07c1601741a51da24320e3d73f07923ef3272771fb3c6, 0x3c371d29821d5213e03cf7631ea0008b34c429800000e0de1510127881431bc4847901897bd0151965027747d57e525d7be11131f24c07c0614d85d21601741a51da7f31417927935d162428d21713f6e80530881ea6a5270000151113187001, 0x10710700000e14325d54141e7f31a60545312980000de1513f07884841a51da7537931ea6e83d67941e21ea00000e0de1ad1871613f07531da3ef1a57930fb7884841967c03cb6bd1ea80b1b43d93d70b520071f7a074750c73379f3c83e9193, 0x2657f32476241410ba6172bd00014325d22b8815412ad2b60004074101252b50008804e62b10001871133c471d7452a17630ce3fd7602b00001511871133c471d1601743f07296e87477433e92a17630ce3fd7602a30003fc3e37602a1000876, 0x2402bd5a52c024f2b60001510de00e1871131967be2152982b51e73c66e83272035027cd7c07901d02b61271a28c62b18be2935231fe27c23e2bd2c024f58b5a52f12e11ae4572b60008801ae1ae0005311de7ed1410ba6172c000000e502774, 0xb57c01967be21519229879022b1a21278c62931fe1bb4bc1070ce1f810e3c62a33d72b02b63e92b60001131510de18700e1967be21529879032722b1a21278c62931fe27c8be40c5022b11e771d3c62031437c07887613e22b652351459e13b, 0xb56e850c20019226a3c424e7293c63e80cd1e771f4ae29822b1271a28c62931fe1bb4bc1077630ce2b680b7333d73cf7477603e910700000e1871130011510de1601743f01a57921da3ef2587931b43d66e820026a24e3e83c47291e70cd327, 0x18900014325d0127be7907e518950219e10718b1bc1416515fe24c1070006505fd2471bc00000e1870011131510de01214318919e1a57921da3ef7931601743f01967d57e57c07887be7bd79081b0152031bc4842704b02151ea3272581b43d6, 0x2981230dd6e87203d62b60001ad15180b79d12310c6e87383d65927202980001130de1877be7bd7904e44bb20f78088f5de1f25c81f200000e1ad81b7cd79d8c006d0d506f0a48796e10d500019e1741607884b01ea2700007bd79031f24c5e2, 0x650000de1ad1611871a57927931bd1f23c379e0dd73c73a3c81772b60001ad79d79f1f200000e0de1511601740fb1a57922031da1437c07887bd3e80543206db48567d0d50651f22b63d96e871f3cb6bd5927330650000de15180b1a57921da, 0x1a57927932031da1967c07880652250b51b41bd7040545245166db0da06500000e0de15129442325d14352b7be7bd7905295cc01518921519e1a57927931da17416019677485878850c0651bd3d66e82b67a03d719480b42e2ad08543c5e40a3, 0x7905297be5cc0157748581896257255e219e1a57927931da1741602940652bd2c06e871f5e53eb3e81bd2b67a03d780b71b2ad0a360e0650003d61951bd5673362c00006cf0724682bd00000e0de1517be7bd79014325d5295cc01518921519e, 0x15119e1a57921da7887be7903d60b56e871f50c6cf0dc19261156c41e2ab2c60008870dc0dc0004150dc0dc0000de14319e1a57927931da1741607883eb3e81bd2b60b57a050c3d719419271b42a06e0a30854642c30000de15125d14352b7bd, 0x7207450ea3e92d000000e15181b6cf5920da7206193d92ab6e82ca0007b81c11c100015125d14352b7907bd5297be5cc0157748581896257252152037882c96cf5922bd7201553d919356d41f6e86112ad2c900071f1955165465592c90000de, 0x7882581b43d60b56e850c20019226a56c24e0542d400000e0de11325d14352b7907bd5297be5cc01577485818962572521519e1a57927932031da1741601967880fb2700652c32c61b41bd7945e33c639f2c950c2251c14972ca71f5163d919b, 0x8581896257255e23e80cd0542f13d446367d8c02dc49a4ea7e164b2e300052b7907bd5297be5cc0157748581896257252dc1921a05e322b2dc0001517be79041e56c22b1956e82ab3b66112dc0000de15100119e1a57921da3ef7931601743f0, 0x6257255e221519e1a57927931da7882d44eb4e42e31bd3d60b550c5991922e954379d8c006d06f0a447806d0001131510de0013271da17422b1a21278c62931fe1bb4bb48007a5a925965864b4ea2e90000de1133277bd7905297be5cc015774, 0x1130de00132719e1a57927931da1747887901bd3d60b550c5991922b554322b1a21278c62b12931fe1bb28123e2ea44f8a32ee0285f02ea00088055e2ee0008ab72b43f4298a02ea0000de1131ad3277bd79025d1435297be5cc015774858189, 0x5992dc0000de7bd79014325d5297747be8585cc01518962521519e1a57922031da1741607884632dc50c5672250b517b7738c65e32162261dc6a630142977013677a1dc00016114315c43935335815a5133010000de62967d3203d42f3000151, 0x5575991931a142e2b54253511d14ce31c25a23f43e4518bd31e0000de1131871613271da1744ce40c2821a242522b31c0001517887901951a26e83030fc40c4071272ad59980b2163120008804f43030000de1a57921da7701a077b773124225, 0x7bd7905297be5cc0157748581896257255e221519e1a57922031da1741967c078832706d6db4850d52ea3e82f33571dc33677d5672dc31288177331e2252935991931250ee06d0000de1131613271a57921da17416078879022b881773225293, 0x4298c672b2934631fe8a32ee8d03120000de7be7bd7901b41bd7945e327c4cd5f111b3912dc00052b6782652d000000e01225d1077907bd1435297be5cc01518977485862572528d5e21de52b7f32472d067806d06d00000e1130de25d14352b, 0x9a40740c43846d46701f0cb2ef44a27201f0001510de1138a03271da17422b1a21278c62935571fe44028142243f18131e0000de1131510013277bd7905297747be85862419e1a57927931da1747882dc3d60b550c5991922b541e22b1a2127, 0x7b97b84157b41e97127133ca71411905f41a41b09a43f4742812830ca44a09a0007b94157b411941b7127133ca7140cb09a28128344a09a0007b97b87127133ca71479b42244528244a1ce40f44018109a00087001f01f00041628e706883895, 0x16078801f8817732935571d11931a112531c42e4250ee42635123f43e8a98bd2f746024101f0000de1511871132b58a03271a212740c8c62b18be2935574408cc01f0ca35144746627e1d02830a52f751401f0008700ca0ca00023d09a0ca000, 0x71e5704016e80cb19b01f0000de15111332777326d8be12059f0cb00087e4ac4670ca0000de11315132719e1a57921da3ef1741607887903d60b56e850c59919231e01f4cd20004e54101f0000de16111379031e1742b58a03277bd0152031da, 0x7bd79025d5e214352919e1a57921da3ef79317416078831201f48404e1b43d60b56e850c59920019231e54101f0000de1131518a03277bd79025d5e27be1435295cc01518921519e1a57921da3ef79320385878801f1b41bd04e3c64e40ca72a, 0xde00e1ad7be7bd79025d5cc1435290152031892152702bd7c07cd58b24f19e1a57927931da17416081b77485878871f5e53eb3e829b1bd2b653f0b57a05993d719471b0dd06e0a35ca46463b0852fb2fd2bf42e5d516b3a64611ce0000de151, 0x5cc1bd7945e32dc27c09b5f11e90001510de0011131871437bd79025d5297be5cc0152031892152705e219e1a57921da3ef7931741607882942bd1ce3d93d61b41bd7947043c67205710dd0ea1950643e950c3c47451db72a19b34856b1d1000, 0x18921519e1a57927932031da1741607748587cd7c078806d1412d081a2c21de6245e226528d58b24f01f2701d12c31e93d60b56e871f1ce50c5996cf0dc59207205315519256e45457241e2c11a129627c42a4cd5dc8a601f0000de7be7bd790, 0x25d52919e1601740fb7be5cc0151892151a57927932031da1967882c32c61b41bd7945e33c639f2c950c2251c14972ca71f5163d919b7207450ea3e91ce00019e1741607884851ea06d00000e1510de1610127be7bd79014325d1075295cc015, 0xde1133277bd7be7905297746785cc0157255e219e1a57927931da8587882d44e42e31bd3d60b550c19241e2e95894b307a1d10007884844852d41ce0007be7bd79014325d5295cc01518921520306d0651ce06500000e0de1131437bd790, 0xe1517c07bd7905291967be5cc0151892156db19e1a57927931da6e81e91921b41bd5e32ab3e80fc1e90000de19e1a57927880b519250c19200000e1510de1871136e83273ef81b41e56c4012ab72a0fc1fe3c487e87b3e828173c6183c91e9, 0x8587882d40544e41bd3d60b519250c07a31e54379d8c02d50a42d645d07a0005894b307a07a00000e0de7907bd14325d5297be5cc0157250657746785e218921519e1a57927931da1968587c01d16db0d51e93d61bd3e82f31dc3571d10000de, 0x4b314a07d86d1ea8ab43f2b32811fe23d0008a044f1577051ea46e1ea0008768301ea0001510de6e87bd7be6787903e82f30fc3572af43f8ab3ba1571e90001131ad0de1617bd7905297be5cc0152031892157255e21ce32719e1a57927931da, 0x7921da3ef72a3277be5cc0157255e21892157932037748587884e423d3d62c01b41bd7734013c62f33208be5575605156583ad5c823d0000de1131518a032719e1a57927931da1741607747887906e84011b40b519250c1e954322b31e1a2589, 0x5298585cc77419619e0151a51da2037927933ef18921501f1fa58b72528d5e21de07b6787f32471410653271ce1d18a00ca72a07a6db0d523d87f27e1b443f3d61926e81e92af5431fe28101f0008700bb27e0001130de1517bd79052919e1a5, 0x12200068d1de68e7237255311070007887be7bd79006552d5d107b77450261f68d01528d14107a0650007bb7b77b37b577152d1221676256792c807a00026524768d5857747e47e352906500000e1510de1130127c07be7bd79025d1437cd107, 0x7c59981d18f7d65cc8674060650007887bd7902031de28d58624c12f52e1e90007be7bd7907748280151de28d68e1d10007be7bd7907e47e35cc5390157741de68e5e272516700000e7887be7bd7902657f35857e47e35cc529015774196107, 0x13f6e80530881646a56cf2f963505300000e15101201f0657e57882c25852657c07be7904941e918b7bf07c59981d18f7e77d86500b220426b2304896f389380c04f0840b846404f00000e7887be7bd79006581a2c21221675851d11e918b7bf, 0x7e57be61f0846bc5fc12213f8980a347503b79d79f7763d771b6332f50840001ad7e514d4644508c008503a2f547573a71b0a42f43d779f6327a013f0005fc6bc8665634771220007be61f7887bd6a54682f908463508400088782a084000151]
private def sub_c_0_6 : List Nat := [0x1275598c60840001510de0011131875027e57be77461f81d78850c3ef7907bd01520358612f06d0530843d93d61951b41bd7947207043c62f40dd5926320645163c48be72a5bb37e0530007e508429415503e71f2f96356bc5fc4690840001ad, 0xde1130018a33277907bd01512f24c7e581d07c1a57925027744cd4e42592ee0181222ea8c00398d01220000de1872f43916ec5f08a94671220000de15107c1da1a57923ef7931741605027902170831b43d61926e82002ea5413e822b0fc, 0x12f24c81d07c1222ea8c00394630390000de7907bd5027be77461f01524c1a57921da81d2f43e844f8ab8c00bd6323d61920fc12222b77334f41e55776b8d61220001da1741a21272938c61220007907bd01512f24c81d5027e50844eb122084, 0x536bc6322da64309b3914e411b0530005bc03e6cf4680530000de00e1967d57907bd5027e57be77461f01578820358612f24c53140681d07c1a57927936791da17416058550c5990530840394844852170390007907bd5027e57be77461f015, 0x28d1a51da5866791cb7927930392250b51b41bd79405332706d2da6320838a34cd2592ee0183915f06ec4678a90390000de6434e439111b06d0001510de7e55027be77461f81d07c1a57927931bd1b47047947907bd01578820358612f58506d, 0x3207965018d006d1f03b629706d0008800a206d0007887be7bd79077450261f63101511131f5856792651415d105300026524758504f00000e1130010de18701201f0657d57e57887be7bd7902c25851c626504f77450261f81d01507c2031de, 0x46a3514f92a60a251511b00087e03d43f0a20001130de8ab19e1a57921da3e83277887901f04800842258cc50c4bb7070cd79a22b5591950fc09b0000de1131513278c629730c0840001130010de1513277887bd36b3578a32ee5b667d018225, 0x1515027e57be77461f81d19e1a57927885851da1607907bd01520350c5b611b7738c619530c6e811b0000de11381d78850c8ab4847e57bd8be8cc70711b1bb41e1691246492df3d459f45367d0a225c11b0000de11300181d4843274804bb07d, 0x7c07882fa31859f5a487b11b00087009a09a00000e1130de7c07888c608431820f59f5a587b0840001130de3c65027e57be77461f81d19e1a57927885851da7bd8ab09b11b2251f68c67950842fa3183ed20f1bb64945367d41e59b09b0000de, 0x6d00000e1130de0017885027e57be77461f81d48419e1a57921da3e83c67935851741607907bd0152031967c079463209b46332005470567d48a0848be22509a50c5b635103b7213d711b30319522b88142f53629317d1476da08400000e3ef, 0x1601743f00157232035d178806d87f2580b772a4853c487e03d7294670ba64206d0001511130de3277bd79052d5027e57be77461f81d19e1da1a57923ef0157257235d17884844cd06d0843d61926e840172a87e03d0a246728125c41e67d320, 0x7e520009b11b09b0001131873c487e03d7294670ba10e8a44667343510a447411b0001516e878872a71e26a21a30359f31109b0004b00540cd46341e4ae22b14a1278d20840000de1131877bd79052d5027e57be77461f81d19e1da1a57923ef, 0x5d27885851741607232035d13c63e806d1b43d60b51926e850c5b636b08409b4cd12272a71e21a59f51513f31115344f6628cc06d00088012413f00081179b80d3ca7148143182df4e61240000de11381d3c20a227a2815411220001516e83f0, 0x5351470000018c66623038cc05646309a1220000de0011511871136e832778871e21a59f51513f1ae3114572b12e109b0000010de25986d67d4bb3ed0840000de1131510013277bd79052d5027e57be77461f81d19e1da1a57923ef793015725, 0x7be0157255d27232035027745d17884844cd08409b3c20a227a2815430840001510de1871131da1a57923ef72a7931bd3d66e816081d7e57be09b1f53c93f836d1223111478ab8c045373c8a403c0a546609b0000011574634783ba8a08bd43f, 0x6d1bd3d60b56e85b608420009b72a1f827e87f73526a3c34855ca73403c0a536d0b946647b8a406d00000e0de1130011611871ad81d7c078856a24e3c848548a5ca11b10487975e09b0000de11381d7bd79052d19e1a57927931bd1920b5327, 0x5857be61f1b47944016e83d980b7200dd0a303a5920ea4647383e96465fc6605b930d8be22545a65d5b631836b63208400000e0de1511871611ad7bd79052d5027e57be77461f81d19e1da1a57923ef7931601743f07885850157232031965d1, 0x3d60b57a06e85b63d780b09b71f3eb3f836e73d6350a330e6600840000de1601741a57927931bd2b67a03d70dc59271b3e917709b0000de1131513ef72a7e57885857be61f3c63e871e0843d621a6e871f65d6cf3116620840001513e87e5788, 0x3e6cf5926624685fc0dc3d77a07471f236d03b0a44650dc00080b63330e0dc0000de1131611871ad1a57927931da1741601bd2b609b56a3d67a071f3c83d73eb5ca71b0dd09b0000de1511a57927937e57885851da1741607be61f0841bd2b6, 0x5d177450205382661f81d01519e20328d1417231601741a51da58579279330611106d2700843c23c409b3e80dc1b411b3d97200dd59206401f0001517e561f6e871f03e6cf66246830c6bc63211b0001517e57885857be61f3d60b56e871f5b6, 0x8400000e25d5ef16d1a453a7251a68555d11de06d0000de1871131ad1517887be76480018b1c38757677bf5997e76500fd1ca79d3731637046f372c3eb0530007e57e352903900000e0de1131870010127887be7bd79001f0657e503904f52d, 0x8757673c87bf5997e76500fd27779d79f77637371d70472d72e3da08400000e7bd79078802c5ef03981f25d5297d57cd16d14c7e27c07be0531a420306d53a7251a65fd81b08424c58b2ec24f62409b0530008472957c15d582109b000160243, 0x7be1a420353a72524c1a658b5fd2ec24f81b0fd2771fb62479d79f77600400709b1601741a51da20e3f03d77923c672980b3ef3e871e73e40272a3c83e973471d2a14017636e83cf3e47600dc0000de1131611871ad1517887be76480018b1c3, 0x8bd44d44c8cc28144905300000e24f2cb1347d686702c00000101301f0000127907bd7be78801f7e216d5ef02c03981f25d52949005308406d0dc01200000e1ad0de1131611871510537bd79078802c5ef03981f25d5297d57cd16d14c7e27c0, 0x72a7183e52ae3c303603c79f7765ca5514663c83f32a48a98bd74844c3da6aa06d3ce3e36db7600f527f4d10c30008760c306d0000011510de1133277577034017fa68140250a3f22a56fa71a88172a7183e51b12ae1fe40c03603c2ac4668a9, 0x1871611ad0017572a23c614b0138472955d581b53076d1737cd25d50a7fa3c43c303603c73e79f5177764662a43da8bd6aa60c06d0bd6db06d00015100e0de0011ad16118711314b01329553076d3277cd7577034017fa68140250a6486fa71a, 0x3c973c16300003603c46614700025d48260565724a12200015100e00124f2cb14b0138472955d52ec13424c1737fa6814027037570c32a206d7297173f070802e3fb11b3080b03f32a43e04f30bd0be4490c30003fb3fd76211b00000e0de113, 0x72977e7813c83f30a70a700000101314b2957fa68140250a7291645eb03b03772d0a70a70001510011610de1871137fa6814027177297033b48be3277574012a42ac11b6b440c7084ac03d12b3d84334670ee2df2e14f51640000de1871133c6, 0x14b02c24f2cb1fa2ec13401329517384725d50a6817fa7575d581b5fd0530c31228bd1471630a70c26db0be6f52a209a0a70000de1131ad00132701317314b84750a6db0bd43b6035ff7a30cd2294d103b09a09a0000011611877fa681402717, 0xe0018be14b01324c7257cd14317319158b02c24f1fa13429584725d50a7fa7571691631646fa4ac1fb2a25c609a87b09a0002771471228bd1690002771fb1641670000011517577034017fa68140272a7182ae16400000115100e7033b4, 0x1611871510de0017577034013c471872a3c350a68173e82b3c873d6ae3ce87270876017d3f03e382d74817d0003ef3d56f36f97153fa17d00015100e0017cd7fa68140270350a7297171631643f04ac7085c602e3fb11b0b03f33e03e3745177, 0x24c7257cd14317319158b25d7033b40a71675fd05309a05300000e0de18700116111301314b7268be32724c7257cd14317319158b24f2cb29525d7fa09a1773c43c327703603c1478a98bd17d3c91286ae2a40d860d43d27f0484d109a000113, 0x50a1637fa68140271772970302e3fb11b0b077e3f33e059271b0a700000115125d75770340150a6813f23f52a56fa71a73a7183e506e03a59246460186609a0000fd1ca09a0050060001871130063c400500500003e2bd09a00015100e001013, 0x9a1223c47181d13f30f271a73a3e559271f09a0001511130011611877577034017fa6814021286b41d100000125d7fa6814027297170a77083f03d81228981ca0ea65360024912200000116118750a1636817fa3c83f30377451ca000151001, 0x4017186fa3f23c66817fa4023c472971774077e3c83fb62d7083ea2300000de1221220007ab7ac12200000e00114b01324c7257cd14317319158b02c1fa2ec84725d50a0530065fd09a05300015100111318701314b29575770340150a6817fa, 0x14b01384717353a24c7250147cd19158b2ec1fa1b25957be7bd52902c50a00609a6817fa10c05340270379f00577606e03a46418d16f3b041f1066fa71a16421a88f1462051d02e48bf17c31d18e3e60e016f0001130de151001161187703757, 0x17c00015100e0011871610de25d14349014b01384717353a24c7250147cd19158b2ec1fa1b25957be7bd52902c50a00609a6817fa10c05370375723016f3c38781644cd6fa27c3f23af71f5ff3e516f00015100e0011ad11318723025d143490, 0x6035ff53d6482297af3e67a37b071b7b13f37b216f00000e0011517034681724238667573b66817fa10c14b02c24f1fa1344026e742e45017012c1b030830e45d43d65770843412a3073f00fb55955518d2b418d0008b34e018d00003b06f46e, 0x6482293f27a31773c472a7183d518d00015100e1220011ad25d14349001301417353a24c14b7257cd19158b2ec1b21fa5957be7bd52905302c29584770350a6817fa75700609a16f03e5920724683b617286642317c79f7ae77618d08543c6fc, 0x4ac03d46d0530008be7572305571ec22b18d41e16e2300000011515577036817571b10cf4071ec1ec0000011518be70323022b55917244023000000115170375718d16e8ab3b641e8d48a02300001510011ad11318725d75770340150a6035ff, 0x2372ec1fa65123000000100e7cd14301314b0e585531f2372ec1fa58859521116f00015100100e18716101201314301425d4907cd70314b84717353a72524c29519158b2ec1fa1b25957bd7be7bf52902c59905316f1673b42303c303b06f164, 0x100e14301314b7907ee7f550705385e3672f216f00078976c05300000100e14325d01201314b0147907ee0e58541bf31f24c12f26e09201400000114325d01250a01349001405316f7bd7be52923016700601400000e7cd25d5fe72524c, 0x5566843b25113ad6b12490004ac03d24306f03b46d2430000011131871ad50a79f77625d7fa6814027573c46fa4ac03d7297172a24673da8ab72d7a35ff22924300000100e01314b7ef7845296e37c67c776c05321929567b53a7c91735fe23d, 0x6f906d00015100e00116101201301416f14325d7cd23d5077be2037bd5297d514b7bf50c76d7f767b81b23049019c53a7c07d858a2ec03907c53909a2958b78ac75770340150a7fa7181641d11471692a48bd0c306d43d2a571a34132144d21a, 0x1225d16f23d5077c014b7bf50c7d876d58a2ec01319c53a2957258b77f78ac7bd5297d503907c2037be53949075770340150a6817fa67b81b09a23024372a7181641d124903603c1693c83f30c306d6ae73a2a571a3ce88121a75d5115371a3, 0x7c07bf50c7d876d58a2ec19c53a2957258b77f78ac7bd5297d503907c7be5394907577034017fa09a3272431641d103603c1471693c82a48a98bd6ae44c43d0d80486db4bc4d110020f28349951142118e06d00000100e1611871517cd014143, 0x1c67cd7c57c981b8266d20c30006e37bd28606176624c58809a00021936a5307c772668e06d00000100e01250a25d1437cd01416f49023d5077bd52906d00616701400015100e0011610de11318701201314b06d7267cd01414325d16f23d507, 0x83583480d3a28164535348130bb72a54c18626b0000bc10945446825133a61910900079b79c79d20a79479e0df7a018318432c42a25c00033632a1bd2490006d261f7eb16d7e47e358752b24716f00081d7845085b25835ef7e97e352b169000, 0x81180d3ca46343b36f86d36b4974961bd0353d666b6e810970626b3184132257df27010900043b4637e43cd8358347cd81781527072a1080bb6234672508c459055027000081781180d3ca7143c418672910f54c51d8132700007068178153cd, 0x3ef83583481180d3ca71479b36f86d36b4971bd0353d60a96e84b227041610381010d80b3d77473c83e975f74875d3e010300081180d3ca7147068178aa8154674538c48d12d331146f72a08c56a2700007bd48649603f26b0003ef3cd835834, 0x3e841e25e3f678f41666920f0df18c11d1624a264930b2fa45366d43466e38803f00017126036b43b1bd0a90b748610d00069b5e72601090008113cd7c57cd7bd5b21be52b24925c6e35871716765883f010926b0b710369b1030003cd7c5588, 0x64930b2fa45366d43466e3881030004630a981180d3ca71479b07d0fa6870e346a7067218c93c37226c00ac0ac0003cd7c57cd7bd5b21be52b7e46e35871716765883ef80d81124925c10310910d4630b748603f0a948871a6322251c11f63c6, 0x81028e8aa4676c80931030000b781180d3ca2251f66b509d3941f07072f83b64bf1030001713cd7cd7c580d81110d4630b74860a979471a6323c63e80ac4881031c141e0ac0003f625e3ef80d8114882251f678f41666920f0df18c11d1624a2, 0x81180d3ca71479b70681441381730c3184bf20f4335a509307d00081180d3ca71479b07d0fa0a80e34787067218bc3c36c07220430430003cd7c583483500209a1e36e37bd31f5887233ef7cd8110b748604071a6320543206db1034880fb687, 0x3ef7541c61070c309a1de7bd6e31e331f5887231696767eb16d16f1715b21be58724752b7e479372514130603f3f052f0ac10344f48604071a3c63e80543206db55c04348822507d4160934016e80ec0ae61982326404300072a4a2186093000, 0x7317917927933ef7546f43f00101c61077bd6e309a31f1e35880c31de72316967616f7eb16d1415873065b21be24752b7e46eb72503f52f0ac1714860430407940430003cd7c57cd83483500206d6f481180d3ca6fb0106eb78d711731791792, 0x7d70681728e10a57772a18606600072572341610b8106e83d63d971a80b0ff0b86db47710526136c61507d0006e37bd3ef81180d3ca0403d64b26e806610b4014ba72a8be22518651d06600081180d3ca3cd7c57cd83483500206d6fb78d711, 0x7927933ef7547250c314158730624703f3f05b21be52b7e452f0ac2060430b706644f20f07d28e10a57772a18604300041240a30b18672a07d0000b77bd3cd7c55a60660660003cd7c583483500209a1e36e37bd31f5883ef81180d3ca066794, 0x7eb16d14158730624703f52f5b21be52b7e41713f00ac04326036b1bd0403d64866e80b740160872a3c20430008113cd7c57cd83483500206d0101c61077bd09a1de6e31e331f5887231696767eb16d16f1716f480d3ca6fb6eb78d711731791, 0x7d00081180d3ca6e870681728e10172a0660bb31112446741344f75107d00072a1020bb65c0660003cd7c57cd83483500206d0101c610709a1de6f481180d3ca6fb6eb78d7117317917927933ef7541e331f6e37bd5887250c372316916f676, 0x7291831843d742a80b04248611c70681710f03f0006e37bd04048607d09307d0006e37bd3ef81180d3ca36f26036b1bd0403d64b26e823270627081760828e8153c246772a0bb0930003ef81180d3ca4b20541bd3d66e807d0bc68a468440264, 0x7cd7c581180d3ca71479b79c06d78d6f40106fb7111c66eb7317917927933ef7543f01077bd6e309a1e331f1de5887237250c316967616f7eb16d1411715b25871be30624752b7e403f52f0431b43d66e807d10979d3c220a79e3c372a0df7a0, 0x100e14b7c121901376d1b536a85158663181b20384b0ac00024c12f52e0a800031f1e358609300000100e85336068e03f85131f07d0005077bd7bf03950c7d876d58406d00000e00101314b1be7ef23d27303f76d0430000023cd835834, 0x1611131877577034017fa68140212d1217181283c46fa7173f262d11b0f47080e400000100e01314b8508375841ba8467c55868512030e40ae00000100e01314b7c176d21936a1b585307d7d50930a85866310ac76676520384b8345d681b0ac, 0x81b5306517d58476750ec00000115175770340150a6817fa0e44830ec7181d13f308b0560f271a73a3e559271f37805846e0580008870580580001510011131877fa6814027037573c46fa7297173f20542f10a70e90557083d80ec000151001, 0x2792884ce1023d708d0007b94d21020001511ad16118700150a1643c379f7761d108b3c87577034017180137256817fa60f61743e3e23e33ce8c56ba6a008d08d00087008d08d00000100e01314b6518476755d57d50f400000100e01314b178, 0x74587b0374d105708c01c01c00087608c08c0008760570570000011871610de11301314b72650a6817fa1641d13c30a53f308b05669755208d73d73a3c608d00000e0de1131511ad16100118750a1643c379f77675770340172a0f732740608d, 0x87e7297171633f20542f146301e0e969511b0cd7084bb1f001c3ea74003727a28a8811021fe1af3d656601c0008804d31020006106183e30ce0370000de1511871130017fa6814023c47297177037576fa3f211b7083d83f005450a163327638, 0x7267577034017fa68140250a01c4c316c0f715672a6956fa05401c00000e0011870de1131510120430140ac0ae01324614b06d1317bf7257bd72352e5b65847d805832788b7be83753a40631f7260ec0f40817fa68140270350a75708d3c46fa, 0x4667762798a45dc5bd43308f46d21c2ba0a01030000de1133270817fa6fa87e03d0a227a0542f14674cd0e98a405d46b1ac35142046a2681020001510010de1131870120430140ac0ae01324614b06d1317bf7257bd72352e5b65847d8058081, 0x16c0f715672a6fa3f20544636a98cc5371aa61941e5590ec0000011511130de32708101214b1317bf75770340110272a1030f720f4bb10200000100e0de1611ad1871133277d508101314b72640613150a6811641d13c303c0a508b05679f43e, 0x120140430ac14b06d0130ae1312467257237bd7bf53a52e5b65847d805801c1d80ec01c00015100e0010de11318701214b01372688b0ae1317be7bf83740631f5847d80ec7d567b8478670f45b60817257577034017fa6814021024af4c33b4, 0x58452e8466511026fa1d108b5521030002f101e10200000e14b83a2734fb36776c0ec00000100e01401201314b04306d0ac01c7e51fa0397e685a76e7bd7c681b0e50ec7651e354e67c01c00000100e01314b5b383e7c51732370ec00000100e, 0x1097e48591b505388e7f77c481b5d57c60140005830ec10900000101314b76d36a1b507d63120231f7c768e10500000101401201314b01c7e481d1037c121936a0ac2027ef7c77261e501c00000101314b0ec0ae24672572378e84d7be7bd837, 0x4c5b25878206941be78478d6f40106fb67616f7112473ef14173152b7547917e43f079325c2422f104d1bd04d0007068172f181510172a0660bb1246d665a39b04d00013004d01c00000100e01201314b01401c7757907ee62e8577f57da105, 0x31f5884b208104c5b25878206941be78478d6f40106fb67616f71124773152b7917e47927933ef24975425c2421e23d66e804d0bc23911c46845480b09e2c162039b39c47004d0000023cd8358347cd7c581180d3ca6e309a1e331f5884b2081, 0x7e201004d0008358347cd7c53600666df14c08214b2735b372372508149806600003f0023cd8358347cd7c504d0661c614b2737a27bc81d53050c7dd04d0008358347cd7c51075b214b2730660000023cd8358347cd7c581180d3ca6e309a1e3, 0x72304c8200101697eb67604d0008358347cd7c53606df06610768d14b2735b38612861c031f04c8324b20bb0008358347cd7c51c608214b2735b372372508149806600003f0023cd8358347cd7c504d0666e309a1e331f5884b208104c587820, 0x34617e4704738aa06600006689509a46946b15c8c434606600037215942915c17e46409a00050a3cd7c57bd7cd7be67481d46a4658151590a446d56842a6918c453d19942b06600003f0023cd8358347cd7c504d0bb6e309a1e331f0665884b2, 0xf604d0003cd7c57bd7cd7be67478481d79003f00283583481180d3ca10768d7577fa14b68170304e05010b10c8227bc7068103aa73653040b41317b7d92951e11c07e38325e252904c0d90662c76248021fc47005000006646843989546f8c4, 0x6933780660001026fa1d108b55205000003f0023cd8358347cd7c581180d3ca71479b04d7907bd7be7c03606746df7840501c60827577fa14b68170350a40110b4027bf7bc7064895307d92951c07e31fa5e231f4b50ff1000f973b3c372e73c, 0x58a85a50a64871a55113321a3e50660d808275f37a08200018716115100101275770340171850a71a3e57fa1d13773c81640141710132155020a50d875f5373dd6f97633f83785155a519715313f1ae55745645746646e2d108200059229471f, 0x7577034016817fa72a7181641d13c33f30825170f26833db0a50d83516c709a00000e1511871610011ad0121d13c81643c37577034017180141710137e476e2157e57e314b7743a71b529552c1e35028227dd50c01c7c019648a7bd0d97e61fa, 0x3da3e637c72d7a322972068f0ea8a032787e87b0a06c82d80fe0895a502400088008908900015100e1871610010141710120137e476e2157e57e314b7743a71b529552c1e35028227dd50c01c7c019605048a7bd0d97e61fa58a00285a81b859, 0x87684f09a00015100e1871ad0de1130010120137e514b0143a77741b57dd7e61fa5021718227e450c01c7c058a04d0027bd85a81b76e2157e329552c1e38591967fa68140270350a7570500d948a09a3c46fa7297171633f237502411871c05d, 0xea87972072d2297a30bb00015100e1870011130de01250a3c41636fa01301477450217101c7c07bd81b7e476e14b7e61fa7e37e53a77036817fa75732787e87b66d2d84e458f6493b41f046315744f33f55709a12a5e11b115277c1ea0bb000, 0x2157e329552c1e37f585919675770340150a6817fa0d948a0bb72a7181641d10823c33f337751779f0f23db7763270a50d86673e60a02d70bc0001510011131871ad0127fa68140270350a7573c46fa7297173f23750bb0a77083f03d81ca05d, 0x76e7e61fa7e375770340172a1641d10f73c33c808b0560d04b44bb4650a50d820f66c2d76491f01f16425bd0f900015100e1610011ad1130de1870240120137e514b0143a77741b57dd7e61fa5021718227e450c01c7c058a04d7bd85a81b76e, 0x8797082293f07a303300000100e0120137e514b0143a77741b57dd7e61fa5021718227e450c01c7c058a04d85a81b76e2157e329552c7f58590240bc0580f96fa0541330330cd0bb0d002400015100100e1131870de16132701314b85a81b7e4, 0x29552c85975770340150a05832703372a1641d10f73c33c808b0560d04b46976910a50d866c2d70a03e63d753d72c4e92e603300015100111318700e1ad14b8227fa68140270350a0137573c46fa7293f20542f113368f0e90330cd05d11b0d0, 0x7bd0330d976e70350a6817fa7571641d10823c33f33c63f251709010679f0f273d3037762e73e64f308200015100e1130de16118700101214b0130248477e50143a77741b57dd7e61fa5021718227e450c01c7c058a04d7bd85a81b76e2157e3, 0x3c41637fa6814027177290137e514b0143a704d77450217101c7c081b7e476e1fa19611871c05d3e63da37c72d7a32297200ea32787e87b0a066d2d80bb0001511871610de1130011ad0147747e501201350217114b8223a71b57dd7e450c01c, 0x4d7bd85a76e2157e329552c1e37f51967fa7570248470330d948a0826fa3750bb8780a487905d3774654514783413212d65e14e458f0bc12c1f05c86b11bb16e42502400026824a4510bc00000e1870011511ad0de1130127577036fa3f250a, 0x5d0332d82d646066687e3f00a77080330000010de01214b0138470145027fa7574e46493910335e134133f4710330007fa7570bc44924826644f03300000e0011610de0120137e514b0143a77741b57dd7e61fa5021718227e450c01c7c058a, 0x70350a7573c46fa7297171633f203311871c05d11b3e63da37c70872d5b77a321f2297200ea32787e87b0a07602d83ea4535ba8a403300000e1870011511131610127577036fa3f27fa6814023c472914b01384781b7e61fa7e37e58780a4879, 0x7e401376e0145027037573c63f25170900f210673d3e63034f32e708200015100e0011871ad0de1130141710120137e476e2157e57e314b7743a71b529552c1e35028227dd50c01c7c019648a7bd0d90244057e61fa58a04d85a7f57fa681402, 0x55113321a3e50bb5920d629471f69375d37d3dd6f97603f803300018716100115150a71a1d13c81647577034017180a50d875f5373dd6f97633f85155bb5a515364276b0bb0001511ad1611870de11300101250a1643c379f7766817fa1d13f3, 0xc701e0bd13343b0cd2664bb4cd1bb08200000e1871610011ad15102401214b0147743a70131b57dd7e61fa5021718227e450c01c7c058a7bd85a7e576e2157e329552c1e319675770340150a6817fa0d948a0337181641d13c33f308264871a, 0x75770340150a7fa6486fa71a1337181641d10eb21a3e53c30565524b40bb55114f59229442e6931520bc00000e0010de0337e401201376e0147747e51712157e314b3a71b529552c1e30244057dd7e61fa50282250c01c7c058a04d7f5757054, 0x78476c85b01c00015100e0017e50141710120137e476e2157e314b7743a71b529552c7dd7e61fa50275770340150a82285a50c01c7c058a04d0240330826fa71a0bc7181d10eb4c301c00015100e0011871611ad0131e34057c07bd50c14b822, 0x214b0ec5847d681d50c0130ae72581b8228537577034017fa6814020d24830810e44af0f715616c3b472a1335573c46fa8a07293f20540245d27400bd6dd15734439909a6c51720330008760f602400000101450277401201314b7e585901c, 0x1372372581d4017fa6814025d20bd0f36b405d11b3c47087293f008248987905b56f69714f08200015100e1871130017fa6814023c472946344f70500281b7577034010e40cd0fe1578a087e6dd09a3441726c508200015100e0010de113187, 0xec8220ae7573757033f21713a750261f1097907bf01320319688b5847d681d52a40653003350c81b7c08537fa68140250a08205805408d13368f0e93c40cd05d11b7294897088793f02297a30820000de0011511611131877573757033f23c6, 0x4023c472971705b3c83f31183777400a48794516de6ef2fe3f076359e7080a73e04de87b74571b2892ae2205540fc51f19b0bc0000011517577033f26817fa05d11b87905b7083f069756914f05b00000e0011511131871ad01214b01477401c, 0x1d13c33f379f5170f210673d0907760fc3e62894de0820000de15100e11316118700101201301c0ec0ae7230147745021092037c019608248a7577033f23c617114b3a761f7907bf88b5847d681d52a40653003300284650c72581b8227fa681, 0x1337181641d13e53c33c85510660596db4970eb0330000590d875f05900015100e0de1131871611ad00101201477417114b3a701c50261f1097907bf0132031960ec88b5847d681d52a4065300330ae72570350a6817fa7573c63f20820bc164, 0x75770340150a6486fa71a1337181641d13e53c33c855106605908d6db05900015100e0011611871ad01419601214b3a701c0ec88b7745021097bf5847d617161f81d52a4065300130ae7232037c079082285375770340150a0330826486fa71a, 0x1511131871611ad0017577033f23c650a3c43c30f273d09079f5171060fc7763e62894de06600015100e0011611871ad01201477450201c1097900130ec0ae72517185314b0338475d21963a788b7bf5847d661f81d52a40653072381b7c0822, 0x1372514b0143a71967fa6814023c83f33770667297171641187408780a48794514656ef3413210825920a771b7083d806600000100e11376340681b01417150201268187e87b03776027a28a3e05db4ce61971b4f32673982ce4640820000de, 0x1131870593c601201477450201c1097900130ec0ae72517185314b0338475d21963a788b7bf5847d661f81d52a40653084650c7232037c08227577034017fa68140248a0666b405b3c472906600000e1130de1511870011610127577033f23c6, 0x6fa05403300000e00111318701201477450201c1097900130ec0ae72517185314b0338475d21963a788b7bf5847d661f81d52a40653050c81b7c08227fa68140275705937506605805408d1330e93c40cd72948905b05900015100e0010de161, 0xf715616c4af4d772a3b46fa3f20546a94635372a78cc54066e1af24b8810590001510010de11318701201301c0ec0ae72501417150277461f81d10920314b7bf7908228533a77577034017fa6814020338475d20590d24830580f715672a133, 0x580c70540e94636b405d11b8ab3c403d7087297174673d88a446b35146a47414f0a48bd54442d42a4522a818c2fc4cd55c0ee79906600015100e0010de11318701214b01367b8474067237250143a77577034017fa68140250a1324b0491081, 0x7177297573757033f23c601372381d20346b35146a47414f3770a48bd51342d11b63871c45221f7083ea13b51408200000e0011511611870de1130127573757033f23c614b7d60141967d58674063a781d50c0137237255024017fa681402081, 0x87972072d2297a308200015100e1870de1130017fa6814023c47293c614b0131d881b7d567b84772381d2037c070350a75703d0a287e87b46766d08232055c6841425235798be8130fe0897735401af0820001130de1510014678a47fa681402, 0x19686740602c8463a77bf81d50c7237252037c079050250a6817fa06648a0821641d13c33c83f379f5170f277603c0a50d83e643e66c4de4f32530660000011511131871ad7577033f27fa68140250a3c47297170820a77083f03d81ca05d0ea, 0x6fa7181d10821643c379f7767fa37721a68103c0a54668a45bd43308f0a021c08f0001610de1871133270126fa1d13c81640145027570d875f66c1042e10a00a000048a4890eb08200000e1611871ad00101214b0137d61d881b7d567b847014, 0x8208f65d5920d671f75d3785376356f930001c0001ad16118715100100e01201419614b3a777450201c1097c07bf0132030ec0ae72350a17161f88b8225840337907258537d61d881b7d567b8475d281d50c84602c86705906671a757703401, 0xe0011871611ad15101214b0143a719617150277475770340150a0136817fa01c0ec10961f88b0ae8538227907c07bf20381d81b72572358450c7d684602c0337d51d886767b8475d20590666486fa71a72a7181641d121a3e53c33f3551, 0xe0011871611ad0137da2037c063112f14b85075770340150a6486fa71a7181641d121a3e53c308255103303a5920a371f4643055fc6350330000011871611516fa1d13c816475770340172a7ef03c0a50d846675f8a45375bb6f97633ee033]
private def sub_c_0_7 : List Nat := [0xde0011511611131877577033f23c64017fa68140250a0666b405d11b0ea3c487970800572971771c3d80da3e271b62c76300500000e0011511611131877577033f281b7d56817fa3c83f30f23c411874003b0a487903e6cf0da6cb066000151, 0x59970350a7570333c63f23020663b48be08f0a08a38a444f6320bd8ab76b8cc0a246b0fc8c53518d347447d8bd0330007b821b0a20005bb5c687b0a00000011517577034014b448a0f70bd72a44f03d87e8a346708f0000054b448a0e4066000, 0x3b41560f78be72a3c46fa7297171633f23020bd02444f6658a35375c65f07636a43e301c00015100e0010de11301214b0143a701301c36a8507745022191057ef1711b561f81d50c63131f19624c12f7d553124f8347da7908535d22037c01ba, 0xe7cd06600017112f21503300000115100e0de11318701214b0143a71961715027747577034017fa68140250a01301c21936a1051b58501ba6317ef7d57da61f59931f24c12f8535317907c020381d81b5d283424f40650c847033132485491, 0x36a49352c0ff7264c076c78a0a30e900000150a0da0000011517030d900001201f01403301c06614325d17150277414b7ef78478808f0a052c31f72624d58876c36a05078a0a36510bc00000e3430a300072524c5880a00007661e352c08f000, 0x10a00000e81b10700000168110100000e1960f900001201f01403301c14325d1715027740e94ad7ef7840f30f658831f24c52c0e900000e8540f600072549352c31f1026510f300001201f01403301c06614325d17150277414b7577e5130725, 0x4953021929567b53184731f62510b00046f46b55710d0000de00e1871130011517577033f23c47407fa6814027170132037c03c64335c60ce3e331710b4676d95f00bd10b0000011517037573998a94f546230c10b00000e7c07d52cb18958b, 0x84610b0001130de15100100e0132037c07bd7577033f23c67cd14b58b31f3028558470bd44f6658a35375c65f07636a43e310f00018711300115100e7577033f24010f772a3c47fa6814027290247408be81b7cd01314b24f10b8a38a435f10d, 0x78401201301403301c7cd14325d14b3a71961715027747578544850ff4c07c010a10b1fa76e58b01300015100100e0de11318781b0132037c025d14314b0d07cd7577034017fa6814024850ff1560f74af72a3b43c48be72971702410b58b10f, 0x7fa1014027290247402f12037bd7901070f917158a7d97d684678612486767b8470b35d20590545c24638a435f8cc47d05900000e7d512400011d7e658a12100000e1fa11d0001871133c411c0001871130de15610f00000e7c010b00000100e, 0x12828631f7261020544636a98cc53730761929324b12b6628d245541021e0a235e72001300000e24f12800000e2cb0b30000120d978475701f01403301c25d1430137254930ff14b06636a0e510b7bf1214af3b48be3f24013a70d00f772a11c, 0x4af05944f12a2487d960312d00000e8b712a00000e0610590000127570d93f201f01403301c06614325d14b3a70f91715024017fa1014020da7841070d001372536a0e549379010b7bf2f10ff10f0f74d772a11c7290247401214af3b40590b3, 0x6031282955311560001130de3c615200001450201214b7bf7d24ad78a13300001301201f01403301c06614325d14b3a70f91715027747570d94017fa1014020da72536a0e54937907bd78810b7bf2f10ff4d75fe8280d01218470500bd12410f, 0x1c12d0f60137570d93f215201403306614325d14b3a70f91715027744017fa1014020da0d04854ad10f0f70ff7907bd10a72a4af4d723011c3b40bd7297178be0241568a35c65c25f00ce3e32666a443b0541560000bd84701e44f30224858b, 0x7fa1014020da1562194911694854ad0ff10f7904af4d72308470bd60324865684602c58b01300001f14b7ef78805358872624c52c16900001201f01c12d0f60140330660f950277414b1567ef78878658858a12a31f24c0b353115600001201f, 0x14b3a70e978820319e0d04850130e401300001201f01403301c06614312d0f601311d76e58b13301300000e19113300001450201310f10b4ad01300000e75810f00013301201f01c12d0f601301403306614325d14b3a71715027747570d9401, 0x5027747570d94010da7fa0130e96fa71a7181641d112d72d1567ef78808f0f872524c5880130007ef08f78849352c0f510031f4a05880f80f800001f14b0d00eb4854937661560001611873c312d0000016480e900001201f01403301c14325d, 0x3f20542f18c53da05d46b72d3e208c7a30ce03716f5c329c5e30370001ad22916f0001641d10360a505608b4668c546d8a364246a76b16e0001871613c306f1644ac0a487e47b16c00050277458813116900001201f01403301c14325d14b3a7, 0x1613c817e0001f277610706611c4ac0ca87e87b7297171638a08c55c36183da2a072d44329c16e0000da16c1f27768be14b01f14325d72652a2190661077867dd58a0b367b84712a7f57fa1014020d975716e11c6fa4ac0ca87e729717163118, 0x48a16e72a1641d10360a50d817e4524666178c50b46428ab8cc8d447d1ec8d38810370003518c517e18358a0b343346d4671912561aa0b44a842268413b1ac5220b40001871d71ac0001613581aa0001131872e11910000de113327183000187, 0x8bd4513771aa5a668462b1b53d41d50000de1d51b50007900920b400001f03306614325d14b3a70f91715027747570d94017fa1014020da78652c31f72652a2197dd7f550c1697bd10b82858a12a1211070b359967b84762508a16c3b48be037, 0x1810a200000113f13f0004338ab4f544f2ff3755c21ea00001f14b36a1247e50661437575951310e759484650c1287d11d56fa4ac03d3024678ab44f3751d75a668462b1b53d41d50000de3571d700001f14b84636a1240667fa1641d1147304, 0x8a4678ab14314b19e7bf10b36a0661715027740d97577d60a23b47736501721573751d76296845aa1b53d40a200001c25d0120bc01f01403308a4678ab14314b19e7bf36a1715027570d94010da8be4331ea13f0a25ff22b5592501ec422440, 0x667570d94017fa1014020da11c6fa4ac03d7291634678ab0a212a5992863b47260508be67b48a0c46ab5232ae13f18122b43b33f55709a6a209a00001f14b72636a7571573756b643b16822b13f0008700c40c400001c25d0120bc01f014033, 0x40171872a14b01f84736a1247e50da28672605086748a58a5990d86aa3db0a20c465675f30713f0000015170c400000153d0a200001c14301401214b7745020f93a70130bc03725d01f0330b408a1d519e7bf10b7bd17116723084736a1247e5, 0x7fa1d13f316403c12d7570d940171872a14b01f84736a12413f12a7d61bb1520c473d3db6aa3e33ce76013f00014b12a7d67d917e1830da7570e971a6030820d86aa75f0fe1042a74d04bb1681bb0000de1bb1680001d117e16403c12d7570d9, 0x130371240663a70f917150277436a08a1672301d510b7bf09a16403603c13f1bb7d672612a28609a0001d117e1647570d940171814b01f8470da67b1bb71a0820d80c175f1bb00016412d7570d940171872a0c40bd3db48a6aa0d81bb000101, 0x72a09a1247e501f03306614314b3a70f95027747fa7835950e75946ae84613f1283040d865f48a0f71004e849b4b81d51ea1ec5151f10000de11320f1ec0001131201ea0001132dd1d500000e1cc13f00001214b01f01c25d1430140330bc0b4, 0x12d7570d940172a7fa10b7bf0592191bb53012858b31f8466ae5990d83044b448a6570f50590007268716ae4890d81bb00014b7bf10b01f1bb7d672612a05905900001c0130120140bc0371641478bd8a903c0361671831d117e12d7570d9401, 0x9a14b01f01c25d1430140330bc0b40130371247e50663a70f91715027740da16703614703c2308a98bd8471f110b7bf0590f50d86ae31f72658b12802c5305992196aa3db0a20c465675f30705900048a4890f70f500014b01f8471d117e164, 0x5900613e0f20e971a09a3e506e03a59246471f8666541fc0d620259559430503a00010b7bf4892020000da71a1017fa1d13f37570d940171875d5373dd1f17603f81fc0001516f91f10001ad55109a0000121d117e16412d7570d940171872a, 0x7a306e00000106406400006f03b46d0590007fa1014027177290da0a77083f03d81ca0ea71b7203ea74007203e17c72d16f7a303e00001214b01f01c25d1430140330bc0b40130377e53a70f91715027570d94010da1017fa7181641d112d3f3, 0x4221811b81571ae8168be8c630c25159444019e2cd3280cf03700015718301c0145020120da31817c1ae4624540ee46635e2cf21b1ae00087621b21b0008178c481546c21b00019113e65e17c0000de1132df13e00025081343307200072d16f, 0x3a00081707125d0cd0bd72d77906f28e46d46703b0a65cc03a0000bc01301201f01403301c14325d1715027fa1014020d90da14b7570377e50b403a11c6fa7297173f203e1674ac03d4678ab8a90591f20647763da3e606e7206525ff22b072, 0x3b48be03a72a7181641d151559f0f512d03617e3f30d80c46ae7630903db19a8c535130a54f0490715341ea03a0001512b10710000016880490007570d93f21527bd0667fa1014020da14b11c4ac7291775c687b20248a04903a03a00087603a, 0x3f203a07111c7297170a77083f03d81ca7200ea0720001017fa1d10f23f30710000127570d93f215201f14b0140f93a703729501c25d0667745020a072510a24c14303313358b1285307267bf0bc11d02c59919e1716251bf0134011017fa183, 0x8700cf0cf0004151140cf0007570d94010a672a7181641d10713d53e512d08209a5920d671f1fc0a60007fa1014020d90da75711c6fa7297173f203e0a78287083f03d806e1ca06f0a405d4513090a60000130127fa1014020d90da75771a, 0x1c06614325d14b3a70f91715027747570d94010da03772524c2950a010a1bf1337bd7bf19e58b11d12802c5305997260720a63b403a8be6fa72a7181641d10f503617e0d86ae75f8c503c5370cf8281f17630a53f85156af19764276b56e013, 0x370002037745021710337da01461f58378401c0007e47e308f01400001f2031e376576614b25d1430f672308f26e0927e56be08a53a4ad1671715fe01300001214b01f0143a701c1430bc0130f622120350c1310120000bc01301201f014033, 0x85108f00000e7c507200001f01301c20376614b03a7ef7da7757c110333581d53a03a00001f01301c20376614b0377757c11030ec81d33508f03a00014b1092191050370001e37657667e57e47e311d76e0145cf72310703762801400000e54e, 0x72312f1730a60bc0000a60720664050a600000e2370a600000e2ec03a0006e37ee50231f0a801c00001f14b7667651e322101301c01403a7ee6e352e0a87236227848370ac01300001301f76514b03a72312f63162207220910708f03a00000e, 0x18731140001097e583210900001f01c03a0bc14b7e710936a0f64fb84a10b7bf58a10900001f01c14b7e703a7ee5020a68470f27ef78410f04358b81e0f603f10900000103f03f00000e1c00f600001c03a0bc58684a06610b58b0f2000, 0xcd69519a00018314b01f8477e37e47e550b36a76e7e611d7fa1014020da11411c6fa87e7297171632f13f03d846369506e1ca6870a405d8794e817719766f19a0001612d61970001132d81770007570d94010da72a7181643d512d11472d114, 0x7fa19a1321ae7083fb0a70e96fa75e72c16417e3ce75f04c0000d97573f20710a711c0a70007fa1014020d975711411c6fa7297173f22f13f03d80551ca1ae00010b1317577fc01f14b36a7e47e50d97360da10117b22e70811419a6fa4a02f1, 0x11c7e40645b750d2e815a4533461ae15a0008a48a38a08c546b1ae0000da1641d112d05608b69e19a0007570d973610122e0a717b1320000de0c70c70007e47e57e301f72552c14b0b453a3a772610b13156704c7de7dd7572e27fc0da101, 0x50b36a7fa1014020d90da04c71a1523f20c72f16950a20cd0d013270819a11c7293f03d81ca72005d15a0ea04c0007e37e414b0d07e57de7dd7572e246301f76e7e611d0d97361017fa3aa17b7738c68ab13546915a0a48794e817719766f15a, 0x4c0007e47e514b01f7267de7dd75736a12110b1312e27e30a350b1320d93f22f14636a98ab0cd0d016c0641d105608b46a06400011c4ac0644532e806400000e7ce13200014b7e37e401f7250b453a3a77e552c7267de7dd75710b1312e2847, 0x2550a36954204e42e212c08a0001872d70a300000104d04d0001610d108a00000e83406400014b01f7e401311d0bc7e57e372552c7260b453a3a77de7dd36a1090127570d97360da1011210a310b7fc24d04c08a17b8c622e7080646fa71a114, 0x7dd0f901273617b08a0f57fc22e75d08a0006fa1d108b7fa0121010d97573aa43101f14b04c06685a01311d0bc7e37e44017180da71a7250b453a3a71561640a508a7e552c05605017e0e910704d0647267de7dd36a76e1090d875f61766c035, 0x1f01311d0bc7e37e47570d94017180da71a14b7250b453a3a71d11563e504c0667e552c7267de7dd36a05608b08a05859269471f34208e6a10580001017fa6fa1d13f37570d940172a14b01f7e401311d0bc7e57e372552c7260b453a3a77de, 0x7250b453a3a70f97e552c76e1090127570d97364010da6fa71a72a7181641d117e15605824d49810b21a08a0d875f5370cf1f17633ee5a55231530580000e96fa16412d09a0da71a7570d94017183e55920d671f1fc08a0000e96fa16412d09a, 0x21a71f0a311c87b2e82ae5a40b00003e57487570d940172a1643d53db0d874e7635370a30001017fa3f37570d93f215240140271874511c87b71711876087902e3e008e08e0000010b008e00000102e02e00004c06414b01f01311d0bc7e37e4, 0xb00000127570d97368c610b3f21527e401f76e0131090da1017fa17e3f308e0b00cf16409073d12d71f7482e77214f33e608e0001077e401f76e14b7e611d7fa10140211c87e87b7402ae2e866866d8470cf00010b14b7e611d7fa1014023e5, 0xb453a3a77de7dd0f917177436a1097fa1014020da0d224d49808e0710a711c7087297173f03d81ca05d0ea87972006e0910007570d93f215201f14b06685a4017fa1014020123aa08e0b005d11b11c0918797087295b73f008e0001871616b4, 0x85a05d11b15a7083f00cf00014b3a701f72611d0bc7e476e7e37e50d97571691541af7bd5e141e5ac0b00007fa1014027292f10547570d93f20a77083f03d81ca0550550007570d90583f204c06406614b01f7e401311d0bc7e57e372552c726, 0x5876c12178a04c00000e27305800001f14b7e401311d0bc7e57e372552c72636a0127570d97360da0b453a3a704c0660580910500540c72f169519a0a20cd11c0d00557730b00cf05608b46a04c0007fa10140211c7297570d93f215201f14b, 0x77a7705680cd0d00711750d163411c8d82ae01e0007104dd0d10007738c60d00d10d00001131290d10000017960d00000de23e0cf0001130de2810b40000010020b000000e83509100001f01311d0bc7e37e47e510914b72536a52c72604c10f, 0xea87972006e01e00015201f14b11d7e476e01304c0bc13358b0640667e50728590a68470b085b1075d52951095887887e37bd7c404d68e8500911bf7e60127570d97364017fa1014020da0540c701e0bd43b5ac5e14d74cd1680b44ff58f0cf, 0x17e15608208a0d80bb75f69503501e00001f14b11d7e476e01304c0bc13358b0640667e50728590a68470b085b1075d52951095887887e37bd7c403f7be8500917fa1014020d90da7573f201e0d249808e0710a711c7087297173f03d81ca05d, 0x3a77d876d03558450825d7907bd52903f00010901f14b1be7882111b20a07f552c0537260350000131097570d94010da01f14b7e57e47e311d76e0bc04c0a613384758b07209106658885985085b7bd7887c403f01e0e96fa71a7181641d121a, 0x1f14b0530f903508e7907bd7be52956525d0a131f72609388b0ac2460f408d0bb00000e4060a100000e0a108e00000e1780530000da71a6fa16412d06e1d17570d940172a10901f14b7fa04c1be7882110f80a004d0004834850f704c00014b, 0x40171872a0da71a01f14b0d158484c08284621a0a31fc02e1f13003ee59f0d200000e84e0d100010901f14b0d078384a52c24c0d00006fa1d117e7570d940171872a0da71a01f10b18921a0820a31fc02e1f13ee51559f1530d000001e013109, 0x500000127570d973617b0e96fa16412d09a1d117e4017180da71a01e01310901f14b07d1be78478810f2112130820370a006c0d803652c5c572624d52a0507f55fe0431710500008c601f14b0d025d0d27c136a07d07d0006fa1d117e7570d9, 0xda71a01f14b0825300d87266ae0bb00000e13407d00001e01310901f14b81d14384c7907be61f7747c110306c00001e01310901f14b05081d14303784c7907bd7be8287747c110305000014b7880ec0377c10370006fa01e01303f04d0bb050, 0x4017180da71a48a0eb0564d143d0d20d200001f72524c58b12807d14b2951830da71a6fa16412d06e0e909a1d117e7570d94017186ae0d83ce48a1fc0eb17d4d10d00d244c0d000016127d0d200011327f0d00006fa1d117e1647570d9401718, 0x507ef06c1240127570d97367731836fa1d117e16440171872a0da71a01e01301f14b7747750727c150810310b21a25d53a49072524c29503c03614758b8a98bd07d1280bb0d00d20a31fc02e1f11a33ee5150d600001f14b2956fa1d17570d9, 0x1f13ee51515359f5a03050d04e404d0001612db0d000006625d0507ef06c1240127570d97367731836fa1d117e16440171872a0da71a01301f14b53a49072524c29503c03614758b8a98bd07d1280d00bb0d20a31fc02e1f11a33ee5150bb000, 0x50884c78384a08e4ad0a03a70668460e703c03613f12a08236a0d86ae04d0000d60507ef06c0127570d97368c67fa1013aa1836fa1d117e16412d40171872a0da71a01e01310914b7907be10b21a61f0bb0f93a704d0820a30d81fc75f02e104, 0x1310114b7fa0123aa0507ef06c04d0a321a0bb04c4857d80eb4ae04d0007ef16412d16703c0a54668ba8a45bd0bb0007ef01e01310901f14b84c4ad2770a30000507ef06c1246fa1d117e1647570d94017180da71a01e01310901f14b0d604d, 0x71f1090d90da01f14b7573a77d87f776d03f1a358425d00623053a53e0c02a56545fd3188026560d20008870c00c00007104cb0a30006fa1d17570d94017180da71a14b4850eb4ae4837d80500006fa1d11647570d940171872a0da71a01e, 0x5001314b06c50808e3a70820a300004d0e96fa16412d09a1d117e7570d94017180da71a3e572a01e01301273601f14b7907be78810b21a06c65d14605008a59271f1fc02e3ce1f175f3ee3dd0a30eb0d208209107d4b484630058b06b14e050, 0x3f0f80a004d00004d0e96fa16412d09a1d117e7570d94017180da71a3e501e01310901208a59271f1fc3ce75f7fc0a37ef03714303503f0f908204d0007570126fa1d117e0e916412d09a0d94017180da71a3e504d59271f1fc3ce75f7fc08a, 0x1c808252c72529562558b5400bd30a44f5c71590a300001f10114b72605413544108200010901f14b1be7ef7847880371432110350a017152c0f331f58805000001e0131090da01f14b7fa6fa71a1641d112d06e05004d4ad1be7ef037143211, 0x4850ff4eb0120d97360da01f14b03f4830e40cd3b449e7740a388b1ff1052f17bc6952e20a300075704d01301e05006c4850ff0d90127361094eb03f4830e43b449e7748c630c77317b0cd4ad10b7be7903f20da01f10114b25d0664d71895ac, 0x24c5318470bd0641280a166544f4d75375ac5c75401590d20000f977401e0131097570ff4eb0d930c4ad7be7bd7903f20da01f14b01272536a2f158463244f7d68670bd0a15d24d70545ac24b41e1c71986110d200001e01310975704d05006c, 0xd66790bd0eb44f8a30eb0005f06a46af3e30ce0eb00031f05462543b0bd0d600075704d01301e05006c4850ff0d90127361094eb4830e43b449e0f97748c630c7730cd0a31244ad10b7be7bd7903f20da01f14b88b61f1070d25861ba093679, 0x3f20127364017fa10140201f14b4830e43aa17b7738c604c3b430c30e72a49e11c7747297170240d225d0664d75ac1c840c0eb36a2f144f45580215c3010ec5aa3800f36cc0240000de1f00f30000011517036817fa7577363aa4390ec000152, 0xa304c0001611872820a30000ff0c70125ac04c4cd0500000de27c04c0007570d93f207103e11c03e00004d01e01310914b05006c4ad7900243a77d876d49058425d0240000a312401e01310975704d05006c4850ff4eb4ad10b7be7bd7900d9, 0x7181641d112d03603c0d817e0c46ae3db7266aa0d200001f01303e16723004c0bd04c00075705001f14b29525d0d94010da16704c6035ff72a7183d504c0001670127570d97367730ff0c725d7fa03d4ac2434674945fd4cd8a91af04c44a86a, 0xf400004d02414379025d7bd52903e01f53a72510b01306624c58b07d1247be1527fa1014020da14b7f776d04c48a0d211c03d4ac87b7297170595c66af1f27267766ab3da0fe08972d0eb00000108908900003e1240667570d940101f14b72a, 0x1af0d200001314304c5087ef03504c00006614325d02404d1520137570d940101f14b7907bd7be10b53a52972524c29512458b07d12803e1672300eb84753004c72648a0f472a1641d10d203614703c17e1bb8a904c00012406603d4ac87b6af, 0x2d90f80007900d91017570127ed4941500eb00004c02404d01e0130127570d97360da01f10114b03f03550888b7907bd0ac5650ae7262462f10ff05469519a4630a20cd11c80205517b7730d24967ed1500350000540d91017575ac1c841e082, 0x357ef1245087907bd0ac5840ae7d67252462f153a52e0c70ff0540a18670eb07111c7170550350007570124638027be7bd0d973610117b7738c68ab0eb5ac1c841e40c4411af7951391e149945579a15c6b10ec3d438a0f846b77f0eb00000e, 0x1246343b8a35ac8d04cd0550550000012ee05500003517103777404d01e01310901f7847880a026e31f24d58865110204c00001310901f14b06c6c603700001e01310904c03506c7ef03703500004c02404d01e0137fa10140201f14b757, 0x1e0131090d940101f84c78384a0a025d06684609252c0e712403e13f12a16736a2300bd0558a00ac4ac8a464272a1640ae0f503c0d86ae0bf0008760bf0ae00003e1527fa1014020da4670598a91f21477767297171643da0f472d4890cd0ac, 0x3b50ae0000661247570d94014ac8a38a464272a1641d18bd0ae0f503c0d84786ae08b0ae0007570d93f27fa1014020da14b0710a70e411c7082027297173f03d81ca05d0ea87972006e0eb00075704d0ff0c704c03517103714b3a70f9774024, 0x8912d0d817e0c47633db53774e0bb0001240bf10b79075704d0ff0c714b0353a70f917102401e0131090120d973601f7fa06603e8c61672308470bd0550548a05311280ae4670590ac8a936a2f114747958a44f1188ba7d630c05d47867b650, 0x58411b59d71c4527083e62fc0ec0ee0bb0000127570d97368c617b0ff0c701e0131091017fa0548a05d20bd4678a38a464244f8bd30c3184786304e44603800ec4774322050f50001871612e00ec0007570d93f240172a7181641d10bb0f50f7, 0x4d01e0131090ae61f0bb0e400520200500003517101310901e7740ae61f0bf10b7bd79075704d0ff0c704c14b3a70f90240d93f27fa10140201f0123aa0bb11c87e7297170f503d4670558a38a40bd46b5d235131f09347446a36a08b0a48bd, 0x5d203f03f0000127570d973677317b04d0540ff0c701f31f0a179001301e03f02415210114b20287b66d6181530ae5234cd8131c841e0821af03f00011327a0ae0002f11071d108d08b5d20bd0be47808d0000bf10b14b0353a70f9171774024, 0x582804d0240f914b3a70eb04c03701e0131090da01f88b1ff1052f17bc52a08d87e03f0f50cd69503f00014b0353a717103700501e04c88b01f7740131091057bc52a58402c0bf7907bd82810704d0240f90eb10b7570ff0c787e0f50550bd, 0x5e27260540d252a0554cd2190bd8ab12a6252f108220208d1d105608b46a00500014b21916c1077fa1014020da0ca16e87b8c561808d08d0000016d408d0007570d94017fa1014020da0cd0f772d72a88511c7290820000bf7907bd035171774, 0x2957257bd7907570d94017fa7181641d112d0be03f4491672a45e103f00010b7be79025d0da18d5ff21a03f0000127570d973604d0240350f914b3a70bf0eb77317b10b7bd7900ff0c704c17103777415201310901f00582803f25d78616c189, 0x5ac30c4cd4e40cf05000025d78384a0a084652c0e713f12a48a36a0f403f00014b0353a70f917177402404d01e01310901f7570120c70ff0bf7907bd10b0eb00572524c0506256310d60bd0553388a003f4ac0ca0ac82800500025d14b01f847, 0x16716c0ca87e1f21188a08c54537765131533da19906e42b5e37f603f0000244ac25d7fa10140211c7177290127570d97368c618300514b0353a70f917104d01e0131090da7907bd10b5cc48a03d4670598ab1f211877605d3da0d306e5ff652, 0xde3910820000551534535a51ae81343f05500052355381305500001f14b0720660640b00f67bc8670500007fa10140211c7177290120d97573aa00504c03517103714b3a70f977402404d15201e0131097360da01f25d4ac03f7907bd10b050, 0xa186705505b1533185235531ec0ae2575aa05c1d744f6328023e519841e3388a06c40500001511fe05c00014b01f1091057bc52a0a187b7fa10140211c72915275745366d5a58a31ae8471ec43f4ff5aa0ae5f50824ea3472e205c05b05b000, 0x5b0000de2da05c0000016ef05b00088b53072653128624c5860550000240130050350f901f01e14b03f0d148a87b17110977461f87e10704c58379088b8530127570d97368c67731830373a704d1524010da1ff1057255840507bc84602c52a, 0x5794572ff03f00014b01f01301e0350f93a704c03f05012405506402417110977461f87e03d4678a30050d148a87b7fa10140211c7290127570d97368c677318304d3f21520da58609357d15f5bc5c702e05b7080d38793f006e63230c05c4e4, 0x4de0ee2540370000010630550008804c70500000127570d97368c600504c14b0353a70f917177402404d15201e0131097fa10140201f11c72903f0d161f48a10787e87b05012403d4678a38a405506412805b36a5847d684667b84766d153318, 0x48a13f10b4980a000500000504c0351710370f90247570d904d3f215201e0131090127364010da01f1017fa1833aa8c603f72a7181641d112d17e3f31f20c40901067763db0503e679010b48a0d876353774e05508951515359f5a024c0d00fc, 0x8e1097570d97364010da03e0060e96fa71a08a23071816448a3e512d09a59271f5983050c06506018026566032510240000131097fa1014020d90da01f75704d3f20240357740f90050370710a711c7087297173f03d81ca05d0ea72006e879, 0x12d03603c14717e8a98bd0350d86ae36a1317856aa53f3db5ac0a20c460375f0c10350001017fa1d13f317e16412d7570d940172a18301f14b84648a0f74e80d065745165f08b3181d56ae45d17d73d3ce0bd1fc03500001f14b84a84684c25d, 0x3a752a0920e713f0241838c616703511c6fa4ac03d7297174670598ab1f27763da06e65231805c4334a71ec00500001f14b84c50817125d84a24c0923a752a10908e7740e713f0241672307570d97368c61281240667834010da72a7181641d1, 0x6e352d01300014b01f0da01310901e00572312f1730331bf0247bd7be78865158681d25d49052916700600500059558820902400001e0131090127570d97367fa1014020da01f14b0057bf7d27dd7d178a84c84a08e06c4ad50825d24c774171, 0x27772d72e71d3da03700015170404c0001ad37303f0001ad79d03e0000120057ea7e97f902707b7eb0d452d7c703588b52f8197f70370000050127f90277e925d1435390350000de1c302400011318787501e0000050127f90277ea7e95027ee, 0xd40134ad76480018b01e02476717e03777562e58314313d52b0fd03e1f203f00677604c27772d72e71d3da03700080017e76402476701e18b0120057ea7e97f902707b7eb0d40134ad03777417158325d1431bc52b0fd03e1f203f00677604c, 0x18284753f67b21905b00000e2850590000370120057eb7e97ea0d47f902707b01307f59524c04d08e78377562e0505830e714352c05500000e8570500000120057ea7e97f902707b7eb0d412f0bc59503a04d0000120057ea7e97f902707b7eb, 0x5b1601741a51da3da3e905d3ef7293e872a4022a17347634013cf0637603e40040001516e80630000de79205d00025d0050127f90277ea7e914352b1240137eb0d403705503577407f04d08e07b59524c0e705978306611117162428d67c3a7, 0x4e857d87b0040001513ef3d66e871f3cb6bd20059273305b00000e7c903500000e7c60070000de7930060000550120057ea7e97f902707b7eb0d40134ad25d14303552b1711bc0fd03e1f20067762771fb16300471e00773e17e73c71d3e680b, 0x7ea7f90d402707b0134ad03778307f04d08e59511124c05500458384c7740721601741a51da50848749452d05d0063ef81d4c61fd0810073e86501520c70ff0cd5310351b41280a167c05b3d65ce0bd06371f20026a60765903d22b05c2f4190, 0x6b8be43343c41681081740a09864686e4544388cc47068a46e02146f27242143e20718047b0130002945fc46864646e1814236fc00527246f0120214394318be2d165d45b31825445c00500088f43a8be0120008b38630050000120057eb7e9, 0x1871133960550007105fb04d0004644706465fc29446e0056e604d47300500064623814636242c8be4390370212081d343e04d00068543a15b0370004702944645fc43c0054736895ed65d45c6920138cb15e2728bf005000887013013000464, 0x55a08900016106806800011314208200000486646806c70f0790710816e306c0001516470810001516b307100000489886680e7be0350aa06b06c0720b05a75cb16806c00000e85f06c00000e86006b0007b377101601600018716132405b000, 0x5009a5f153216d0e501f0431307830910a20430005f153216d0e56ad67c3b00a20000982ad0d909a00000e7f30980001516bb09300000e18f09200008d08e5282b209000015156208e0007b956108d0000044687740790890816e308a000151, 0x40f917680b55908d08e09002e3fd6fe1685ef4810a20a70bb00000486608a44055989880e7bd6e300708117680b0430f908d08e09002e3fd6fe1680274810a20a70ac00000e22c0a70001515040a200080b4403b31680900530920935cb2b2, 0x7c67c76b50bb00000406c06886644055908a0ac0711768940e00f90bb1321240b30bf1685c805048f6fe1f10c00e628c0c748d0cd3a703e1607211940ac0001613530cd00000e3600c700015164d0c00000044810bc6fe0bf0001515060bc000, 0x4d44046847544f4785ed70746c0552763622f744415f8bf68542f2b41d020805b0214494306ff65d55943613e41d01606c0820ac1717be0350aa3b380b0e01680070bf0905cb14b05009a0cf53202100000e1a90cf00000e0bb0bf0007ca7c9, 0x6851380ac0000058660214636bc45443b89880e38e39f2b325125404d45d77a44465d31977068206c1ee06c0007102bc06c00088704d04d0004168178104648018984684542d343f44425444d2b440d44e18004d00000400589886680e2945c4, 0x89886680e02143b46339f6bc38e45406c44d0ac2b42528bf44e45d77718031815845300500002143b00589886680e46338e41f0ac0d146c44426f0ac0000058660214636bc45446843b39f2d365d0d11ee5900d100083f1ee2084720d1000682]
private def sub_c_0_8 : List Nat := [0x608051e846e42243f15d18142e0600000d11800d20004176e90d10008b34a10ac00039f0051556bc4688660856e76fc4234461812b447a8bf44726f15e06c43f01265d1ee01200015e13b36645b42e13c06c000155085898866475021000005, 0x8358345287c66701717c97ca5255f57f50960001130de35a0600008b302902900008570609e42e4ca2cf31942f0600290d10290004170600600007b44157b823b11a40941b11945d44f0c809643a4481cd06044b40e4721800600004157b8096, 0x10020020003cd8340020c35cb0020000010960bb0003cd80d7cb09612070f7c97ca8608340d65f561c7d90960003cd7cb80d0967f80d10d61710bb8575250960003cd7cb80d2190d17c97ca5f50d600021976d67070f7c71205260d10007cb, 0x7f7ed0d459531f12f24c5310e700083161e0e53062cb2ec58158c14c26528d7bd7be52d8271de14167c0e70003061fa2ec7587c022c5940e500000e8330e400000e8650d800000131a0d60000040bb14b00206b03570f8417750415f20d1000, 0xe8260fe0000047be1d60ea0fc00000e1c60f70004340ee0f458130e0f50001515af0f40007b95ae0ee0000047f92140ea1d60eb0001515a80ea0007747750720e40e90030e400000e0e70e900083161e2ec1342cb1fa24f0e77eb7e97ea, 0xda14b7570051556bc46886608546e6e70f57750720740767c15f271a7210ff7db1763f212d7e671f1646523990f500000e0ff0ff0002ec7e762b0ff00000401f61b6cd1091762030ea0f50000e48680eb0f50f72650fc61b5f103a0fe61e0eb, 0xde0341030007bf10b0f93a74ff1020000041717be1d60eb0f50001514fd0eb0000051556bc46886601226f44b39f18142355943425108542e0ac0d242f2cf45e0551eb02965d0606e70d10d60d80eb14b8640f50357ca5f50d10000040d9, 0x8660856e775714b0d92ab0bb0d60f51181191766cd5f27751180000eb0ea7741190000051554680f510114b7fa08542e8666e779010b5f11025321b01704711031060910536d111402e1180001515b11140000bc505481105106000887117105, 0x22f16d3ba5321021601741a51da0fb05d29d3ef1ef1330007740721145b03fd0ee14c2655321310006cd5f277512c00011b00712012977411b00000e32b12900000e5fa12000000267305305952811b00000465d00515542355901239f6bc468, 0x51556bc46886601226f44b39f18142355943425108542e0ac0d242f2cf45e0551eb02965d0606e70d11ea11811b0d60f512c17606311979010b7f91311330982650ee6cc0fe1343fd1140bc0910d10007b95f913400079039f1815590f55f1, 0x47a4372080290000051556bc4688660856e739f01205547a18142e42355943425102988f4370d21eb42f01200001239f0051556bc46886608526f44b18142e4235594340ac2510d28bf42f2cf45e0550d10d604905500000100f0d6000004, 0x41e64440d46042c2d11b941123c41d1a005e1197c67d581a7ec52d5647f318f4970c800081180d20f8be3cd33467349717811900041681011705e27b05e0000010221180001611873950f500018711318e0d200065d1466920d1000208641055, 0x2590187c57d00103bf5820c817a4444412810c800041700f81180d20f3cd2590187c57d00103bf5823a08be3ca5b143478d7117317917926fb6f477577471455e4160fa17a8108171d90c80c947c44d2f043d46809725429f43f430281283241, 0x29e5b018e1172914b44f716b1db34e6b56717c981b3613637947215ff2780c800081142243f1814230c940d2f744a6fc23e44445c45e2cf0c900080d8113ca7142406454114522080c900000f50155e0c82390c800000f50155e81180d20f3cd, 0x41780d8113ca6fb78d71173179179200f20f02855e0fa6f43ef7543f07930104168178108be32f4343cd2590187c577577471479b7d03bf5820c85b181868a8012f80c928128344840d68046e0974644502cf2542fd41101742344602042d139, 0x3cd2590187c57742b924141101b81868a0342b78012f846e01745c28f44809742d42e4202fd47318e13929e0200c91cc7cf7c022c6d13b347e4fa0f00e87e216d1a96e84971b316b66401b0004341394168105b11155b04813161b74f80c9000, 0x5a900f00000f81180d20f02855e4168173cd2590187c57757743ca7140100110c80e72b901b41143f6fd28f2b701000041780d81128100f20f02855e4168173ca71479b0c832468840d6fb78d7117317917920fa3ef7546f40108108be32f434, 0x16ee01000000100f00f00041700f81180d20f02855e4168173ca71479b3cd2590180107d432468840d7c18108be32f4347c57748332b941150081868a0342b78012f846e01745c28f09742d42e47318e1390201797cf7c022c6d04fa7d214c, 0x10b1310340005f153216d02800000477401b6cd17601b0000048667fa14b1010d92ac0170281766cd77477502002000001b0207757900ea0280005f15321720200007741020ea01b0000fc0727c101101700000e7f401100011800f01000f000, 0x2011b1030171601741da0fb29e48d16b01b0341717be0350275f55320980170002140345ef1955034800633cb0340000048667757900fc6cd0ea17601b00000486601701b0347757906cd0ea1760170002140282650ee0f412348016d0276cc, 0x71479b2722b41d044943743089827535c2534774640854452cc32345e39509602202000070b47a42318101b0000051556bc46886601244843b0856e74342544234461392b48bf44a4472cf6823661eb0290600550d11ec68942d4740d20f500f, 0x558414b40072bf5dc0340008870c505500015162f03400000e3bf03100000e8690290000de1133230220007717b50310200000010190190008b301901900070668a86e02040d44a13b15e1804672cc44f2396c381801980101900081180d3ca, 0x851556e70214504770120050000050851556e76bc46886601243b4480178be65d1460d101b06c8bf2b425343d44645b27501944516014b1741a51da0200220fb29f05d22545e0f50d603406001200000202915546811b1ea03106b034035059, 0x5636bc46815546489843d45401201783f4742d346045325244141f39f13715842a0170006bc12e00556346815545401265d14604d5ea2d341e46c0170170007b677202d0170004170120120007b441580541b11a41805f0950c6467012000005, 0x88705e05e0007e40390390000de09d05f0001ec00f7e102903404d57f05504d00000e83605500000e7cb04d00014b18b02d03400000102d02d0003cd2de7747757c50e702d0001131873250200001d32051ee43e01b000887284019000005, 0x21601700009514b04a0960270724fa06c0a704a0000950960727c106c1326847d17d658009500000400556346815557f0ea6e31760db0960007907bd78810b7bf10203906c0910664ff7d876d58409500000556346815558211407d05e48106c, 0x624444452b409600071028001b0000055636bc46815545401246489843d01743038e41e4413f60191582b41cf4740601463628bf4432d38be1ec01b0204606820ec13a41d04d05f79a0951601741a51da0fb05d04a7bd10b06c0721a00db47f, 0x8b30c50c500041140925313841f0c500000556346815580e89843c4540970f547347d2d327245f44e25409d0000de11339409700000556301780e8986466bc46815501247346d1d901b64141e8bf09609600088709609600023946d46e26f, 0x56346815580e89843c64645465d8d745f8be1ec04d2544390ea0451766701710c92720c547d0260c500064643900556380e4681558bf44e0266820370c80e00c900018711f0c800000101801800000556346815580e89843c2720c547d0260c6, 0x6bc4544680962d38d74530170600170000046bc01709d0960d600556301280e8984544682d38d745f64665d8be4390c645315543c25444e0260ac39f4430207e18bf17f4201cf0376821ec0c504d7740750c83b30170000046bc09d0187e1005, 0x45301745401268243a0ac0322ed39f4430320007717b50320320000058d745306065d1ec8be0175636bc46815545401264680e09d43989800f43c45f2540c68bf44e0266820ac39f44305b0c504d0960c814b11b04d00000e7d4096000005563, 0xd60000040055634681550ea0451760db0c90000320058d75636bc46815504d46489846045365d0121ee0c58bf42b1d31583620c50000055634681554644541ee2e42f602541f4306ff2520c50000058d75636bc46815504d46489846065d8be, 0x1620e70000040055636bc01265d8d70c543f81341e46815504d4640321d38bf64442c01a47d1b90174431ed05b12e4530601ec8be00f7e10c977407407609616014b1741a53f006902705d00651879472112d72940234b3820d600f0007b9686, 0x630db1760fc0000040055634681550f48920fc5267c704b0db0ee1f10e23fd70804b0000055634681552197dd0fa04b8933710fc0001515ad0fa00048d47f7dd0f40000048920ec0630ee0e60f00001516f30ee0002ad1b112348e0ec0000de, 0x957bd10b14b06c7f90f707258167d2c204a0000f004b1741da1a229f48d04b00004b7747750ec52504b00000e7c80ec00011000556346815504b3a77d87f776d09f0fc1a20ee0fa0ec7bf7dd7d178a10102781950704b00000480c3710ec7c7, 0xf05f41e0e71600fb1ec1da1a247f1f701a44e44129f1a505d0063f018b45306005b04b04a47d89846012e7740740767941bd72115209c12d19772236971e7460ae0d03e906c6067450dd06f78481d21663950872304a0008b34da06c00004a, 0x4d6bc45446815564442c0321d38bf1b98be0174431ed41d13943005b4530601ec1601741da0fb1a247f04a0c97bd2160db04a00000404d0055636bc4540c546815501265d8d743f81364442c0321d38bf1b98be0174431ed41d139430464174, 0x7c10c90db7bd09500047f76d1a20fa09500000412e0055634681557bf7d27dd7d178a0c97747750720760ec7c168403913212411405e48109206c50986c12d0ae1647f281905e00000e8ac06c00000556301265d8d70c543f81341e00f0e705f, 0x5b1ed01a1b941d44e13943000f05f0e704b04a05e09580c7080ae0c97740727c15aa22e4fa7f01b10d900f0000040055634681557bd10b09c0db1760e80634813fd0911140ae0007bf10b0727c15aa09c0000040055634681550950e28930fa, 0x1a09701b83f64111814642b0bb05b0320000055636bc45446800f2d315501247343f89825726f44d41e4411582b442c8bf44e01a01a0000170055636bc46815545401265d8d74538be1ec06004d4640320c543f8131d341e4416448bf44342c, 0x15b47c47d20704a00081681740a86e70623981080d81132381868a80146f04a15e04b46723c18043743e64627246d43c08504a00081770680140a81015e46743818164615d46442e08504b00040d42f18146743f27504a00000f017005563012, 0x80e39f0374398981ed43c02b04a0000055636bc45446800f2d301715501203201946c46741e42964609d83f39f0374391180bb1ed04a04a00000104a04a00071004a04a00081681740a86e70623981004a2bb29a2bc42b2f84680624292f6646, 0x1ea06b03584170f6e307506a04a00004a02306003203200000f0055630128be1465ea88f6bc4544682d301715546c46764680e43889802343c02b02300076f7b50230230000055636bc45446800f2d301715501204a06001946c46741e429646, 0x4281a104a16801803477407233b04b4ff05367300712901800000e7d004b00000400501a83f88f01756301201b64142b1ed6bc45446800f2d315541e26f4448bf2b401d6ff64643142914613c43955942813780e89805b09706003214b11b002, 0x45415501700f2d301801946c46702341e42964680e39f0374398981ed43c02b00f0000321a505d1da17414b1600055636bc45446800f2d301715501206001a09701b83f64141e42914688f8bf42b26f13c05b1ed4442b401d6ff646439225559, 0x2b0000040055634687740790ec08902300011b0bb01001d0007b677202f01a00018716135b01900000f6460055635fc46829446a23880e89843c4542d30171d94380261ed47d43e2720180008b386e0170008d74530120000055636bc012468, 0x8000247673f304d00016123f04a00000400f4550055630214692944688984752997fa14b1010da0d940210c23430e02302b7bd6e30420400bf61b58772126912d02f16403217706f63202f0008b34db03200016127802f0000040216700db0aa, 0x420bf7c702761b04a04d0602c206a7ea0600005a106a06a0001e458776480001e02476737723631458806a0000d655b0f776d06006000000e7f806000002704d05e7ea2c21e45a17648000247673f304d00015156005e00030e2345a11e4764, 0x1a8bf1b941d0d201989847502201d02f0601601741a51da05d0062283ef06a02b77407908902f0000040fb6890420401bd1b479415272112d7223337463e97451760637364016bd4c806a00000400556389800f02146929447502302b7bd6e3, 0x40e247f7d12280ae0c500015155f0ae00000400556300f4692944680221601741a51da0fb05d00622847f3ef06a0600890791760db0950007741930db0600000040055630170250212e42d246213c23c00f4692944556890d141f457468299, 0x76d6840c90d601f0580f619c01483e3a701400000e1df0d600000e33c0c90000ae89322847f04d00080c70837176d21955c5260f91ab04a4fa04d2340d904a00000400f4692940230db1760630890f93a70c580c7080e83fd48108e1320c5000, 0x42906204d00000f29415546904a00000400501201801700f56347a46789802147b46929929470768902247546845543723c0252e42d245746201913c2570d144c41f01a8bf1b90d241d02f0f305f0950230c57bd6e30070427c757f04a04d7d8, 0xe1a80e70000040055630357ca0c55f57dd7d94a80c90e60c500015164a0c900000400556313f1284aa0c06fe0c500015158d0950007c70070bf5f20507f55dc06200000f4690851eb04d42b04d00071004d04d00042a81770681067f1b9366, 0x1d07c70076e37bd00509700f56344501a45713e0950c55f20507f50f00531070e786788e7f776d0c90660fa1a30e65ec4a83be2276aa0fc0007b95f60fa0007f505062e7c70077bd1345d57f77d20e707d0920c052a02e7ef02782950c0f0000, 0x70f33b10c55c09105367310c0007f776d67110c00013c01723c4363191808bf1d07c70076e37bd00501b09700f5630490621b51030fc2b342401642001a45713e0950c55f20507f50f00530e78677f70c90fa1a20fc0000041808bf04913c017, 0x81e7f71190000047c70077bd0055630936b56fe7f77d255c47f0f907d0920e64aa0ee10f1171180001b12345071170001611401150001870cc0cc00016125a11400013c01723c00f4363190fc0225ed10c4570190fc0000050970bf7c70070ec, 0x501b56344055942480b7c70076e309700f0bf10c0620680191140cc45742019111508111805310711a55c88e1197f53a725d0cd53b11b1180001227ad11b0007c70077bd05310755c88e1193a77f776d25d7895cd1177e50d98197f211a000, 0x11a2197d90110720d609f0d90581170580007c70075d50fa06467b6d176d0f40f089302e1f111a00000e18a0f00007c70070050975630095f20507f50f00530e78677f70fa0c91a200a0000040050970ab0c500a0093a10090004170ab0ab000, 0x1b83f04d04056304a4684400970850211eb0414754504761808bf42f1d013c0fc5594240585ed13e0490621b510300a00a00000400501b56304a4405594248bf80b4750406e37bd09700f1181b502210304900a32d19145701912c1710357ca, 0xe1d80fc00000400556304a4680210252e42d245201902b0720797c107101105800000501201701801401b83f43704d04a23c43856300a46446c0250582e413c2d246200a00000583f00f0225ed10c0194572d228b42f058000004017005, 0x4a0050970192740bb4200cc0966701710357ca11776d21909106b6736d133b1207fa10134567d55614f1180000040055634680910640b05d50930944978920470807080ee3fd0910008870940940007ca0116710660d60fc7d601f0f6859117, 0x5cb7d10cc4a88920470e67080633fd0930007ca03521911a7d611f6490cc1285f511a0000055637d686b0c908011f0002197c17ca0357be6b57891240b364911711a0008617861170007ca0350bb06b0cc07286411709176d0910008bf464085, 0x47f7bf22558325d1430cd54011b1290001516b712200000419131942f13c0055630854754687be0350ab7ca09106811a0937e77e67d97d602c5c96b57890c00cc1321245964aa78612d1056987082fc11a0000040055636490c90b31280936b5, 0x11767478412900000402c7d67d97d86700681760055631311154201140295f24aa0506fe5dc0c01240c778613300000417680b47f0e60ee1232341b14801310000047d67d97d87e67e70680055634680794405591225c97890e61140cc420115, 0x7da36a68e13900000e8551380000de20d1350007e17da6740c778481d1345cb58334585968d6b101f11e2657eb2310c70005dc12452a81d1436741330000040055634680710796701764405594247d97d61297d21330cc7e15f20505dc124786, 0x7f780b6700050cc7e15f27ee62e0507f51330c71430cd03e71571a54015213533604c3a48740a01380617231390003de7ee79085713913a1960617d552c7e325d1be5830610003de8577907ee5658527d57657fe06117813a0007907ee14309f, 0x4e70672470580000680854a886b22813b70811442011548122405a4e755c12b2c43a755605a0007d27dd5c913b00000e7cf13a00000467006817680b8944240857f77d21391314a81150e64200ee1f11143fd5f270862e0507f5047133131000, 0x4d56304a46844023c09700f0225ed4550584640851eb4761808bf42f1d013c11845731919143655942411a07107917689467080b0681291310930c913a0530e605a0cc5f27ee62e0507f55c90fa4d10c71a20c11430cd54d49103e29871a4d0, 0xbb0210171d017680b5c87ee0500c70cd03e71a1351527207211437d67d17f57e113c23c3191912564364455592921317220fa11c0672e671e59a59519b1a712f50812900018720c0670005c87f505062e5c91337f705a00000401700501b83f, 0x8bf0495c87f50507ee8944680790bb0680171eb42f13c1d002144000f7d60c71430cd03e72112945713e0672924204451152b34241390930c90fa0531a253406700003e71a1527e172211c06771e0c419b0270695070670000048940858bf049, 0xf0715c80791768947ee62e0507f580b05a0c70671430cd03e7217201292924451312560fa45704713e86b0670007f70684204451152b30f454068713100003e71a1527e172211c21371e0c419b02706950712900000400556307117680b085, 0x4aa0e20632a922d4d01180000507f55f50c700004a0171eb00556347618042f13c0580858bf04902145001b83f04d23c09700f1180bb0680670357ca11a45713e0937d97d65c90670000040858bf0490bb0680171d01eb42f021005563468440, 0x2e1f10950002190f601111a0007d92190d60f60f600013e1914570c50000047ca0357be0050970c50631187dd7d96494a803a1288920951341232343084a90950007ca0050970fa1181180000040350050977ca5f512813f0a95630090c50c0, 0x6d00641310000817db7e712900006313c0055637c176d0f01ea0810d803a05513a0c013423a11a0000040f48921232341b14800f00001031b545000556304a46844009700f1710357ca0c703909532d0c501911a5f50640116d176d0f40f0080, 0xe213a7080c03fd11a0000041031b513c0490171d045000556304a47546844023c00f01927412c4204451762b306342401643611a12932d0f07f706c0fa0e21a21a11f113113a1074810940c222d5aa4d07d12a95eb88e12425d50e0940008b9, 0x1b04d4751d042f13c0670951b510300f0c50cd1765f20c710705362e0c90e686b4a850e2271240fc0e76aa1a33be6ab0e70000040055630630811295027ee03a7e70395f20ef11a7d26491076200cd03e1f27760cd0000040055634a858f892, 0x5846c08556304a1eb4761808bf04902101b04d4751d042f13c0670950971b510300f0940c50cd1765f205062e0c70fa0531070e77d686750e1240e700000400501409701201883f43701723c43800a05846c08556304a1eb4761808bf049021, 0x11a1232343fd5594a970842454012b2c40471315670e60000de31b13100015159111a0000041765f20507ee80b00556302c11a1340c01053fd4d10ee0e61050007d67e605310753061f12478611a00000400501201801483f43701723c43800a, 0x55637e71050810e700000400f00501201801409701b83f43701723c43804d00a05846c08502156304a1eb4761808bf42f0674751d004913c0950940c51031b54504684400cd07917680b5f27ee62e0e77f77d210509f4a86870e60ee1f1, 0x4e813a05310710582822d1244d05302a90470000041765f20500c74d113a0536fe5301050b311a0001515931050000047d276d7c10054a88920806870ee1f111a2231232343fd55984736a4a970842467912b2c404731f1e352f625109247047, 0x3a77f70390f66d05aa13a00a00000501201801483f43701723c43801b04d00a05846c02156304a0854751eb4761808bf1d004942f13c0670951031b545046844009700f0940c50e67c176d0e70470fa11f0c90804a822811a0630817ee03a649, 0x350fe70f1447752655f104700000400501201701801401b83f43704d56304a44023c43809700f00a05846c0850211eb4754504761808bf42f1d004913c0671b51030950472197dd7f55f21760630cd32d0c50192744204452b34241374360f0, 0x1760410630584017433b90672697e924750738f1be7ef5290670007b95f70670001a505d1da3ef0061b406340172a1bd15204c4022a305800000a14b00501201701801401b83f43704d23c43809702102546c2e40222d200245201901d1ea06b, 0x1370940000055630305f27ee28c08106b0000040055631760815027ee03a2eb03964913a1070fe6205f10300300000041a505d0061741603f01da14b0050971717be0ab0a90271bd1b47941523e872112d7227293a171e74617e3e9740745190, 0x3000000e3260f000000e81a0e60000040055630811765f20505f50fe6435f42470950008415c80197ee0500c55f50fe6b16432c209400013c00501b09700f26429d4241a206b33b0c509401d01906b0001031b500f32d0c547f2741c4420436, 0x6b00000413c46408545000556304a46844009700f0306e30415f212c0190c509508128c03000013c00501b09700f06b0941b502210303033b0c548d2741a24454242b30300000957ee03a5f20302eb14a4a86491db0531070590fe5300e60f0, 0x683e83a44d16fe0c27623e91aa6d806b0000f00c21340c20004171160f000000556347509700f0710811b510333b0c547f27416a42009500000400509700f5635c85f22141b51031764bb06308806b33b0c547f01914a5a906b0000814a82eb, 0x46844023c09700f4640851eb4754761808bf42f13c06703006b6e30400411bd5f212c3e83a47750500680190c508128c4d16fe0c27623e91aa6d80300000040051f656304a4640854754500fb46844009706b7757ee05009517689428c12c1bd, 0x4004102779480b4fa72123312d72906700006801911545731943655922842447f1a204700000a00501201804a01483f01743723c4385630474640301eb1d04768bf1800300000041a505d0061741600fb1da18b14b01700501b83f04d56304a, 0xcc1d00490a313c0225ed42004702d06733b0c51717be0ab0a90271b47944fa7218027ea12d06b6727227294013a13827430470001516b806b00000446400501b83f04d04a09702d33b0676706cd0410670000040055634687740790760717bd, 0x7745023741200f728d6731881301070fe65009500000400556304a46802b07107906b0000040051717be0aa0a902780b1b44fa2337ea72905e11c40172a06700000401700501b83f04d56304a44023c09700f4644500851eb4754761808bf42f, 0x3004702102546c2e40225ed2d245502f45246201913c0d141f0671680cc4251b900a00000400501b83f04d04a09702d33b06706b7bd0270950400f01b40670007f907f7e98027ea02707b6b16720d46e30070f75956731111076500f00004fa, 0xa14683f46701468947b46a89808547a0135fc2d346800a00088701401400046741681049f40a68c6466892f841e28446909e3b801400000501200f56301701801409701b83f43723c43804a04d00a16014b18b1741a51da3f00fb05d0063ef, 0x46844027636215f02d1ea0181717be3b317604108901d0000040055634680170187bd6700710790180000270950180000047eb7ea0f06b11b404001700000201d0311ea61e0350fe70f1447752655f101400011318735c01300000f005563012, 0x3625fc4640140cc01d02d1a509637402f0f70350916731ea12001d0000044646706cd04102f00005d00602d00000556344000a46827636201d18b0963740f704b0315821ea12067305303510705967002501d00000e07002500000400a005563, 0x12d7200dd28703203200000400a00f0055634404688d45fc27646445036244b08515f25446a46542e70768902245665d88f3190164574623660130f58bf1d001d14b0bb0cc09602f1717be0bf0915a71ea17608903000000556344000a468276, 0x404a5fc09d0055630476700450310000963740f704b0315820c812067305303510705967002502500000404a5fc09d00556380e7577fa14b1010da0d96bd2ac0964020320476700450320001516ce0470000040057be0ab0a90ea721176, 0x29415504a46a43c4735fc80e09d4542d365d45f8be1ec2544390c68bf44e02617f68243a0370ac31901342939f45644313605b4281cf0320250340c80311717be3b30eb17602500000404a5fc09d1550317740750473b37bd0310007b96b2047, 0x6720883831ef0320000047be17100a00556304a46844027636215f0960bf5a708917603100000556344000a4682763620340910140000bb01401001000008500a00556346844027636215f42e47517f3664762cf03000000400a00f005563030, 0x36215f44b4640858d48bf68542f2b41ee65d0100cc03202f77407909607114b18b1a50347bd02d1ea0180eb4425590320007be6858bf1d000a00556304a46844027636215f0141ea03116014b1741a51da0fb02705d29f0df3ef7e97eb7ea05e, 0x15f00f16014b1741a51da0fb2fb05d29f0370cc00248d16a14804704b0350590945280070020006275f512804b00000e8450470000054a81f603710605307d64903700013a03764903700000e0e503700000400a00556302564604a468440276, 0xbf0c752504b0001107e10690271e404d0590002c224752704d0001107e100a00556364604a46844027636215f7648000247671351aa3135881bf77408a5250bf04b00000556364604a44000a4682763622546858bf2534620264360160f51d0, 0x3a7e706710b7bf58f0700000590057577fa10101f0d96bd30d4a980264350210906720306b0000040eb3b31760670000047be1713b30eb17605900011506800556364604a4400cc11004b0597577fa1010d96bd2ab30d48e1706431710357ca, 0x45044000a46827644b2540308bf2534620f56850268d436215f42f1ee65d2b41d042e00f0320680191154570c55ed44255943601600204b05906b07008117680b08810b0a70274800a212303200000400556310605307d0c04aa6fe088000502, 0x44027608502044501a4573180c52b404988f1ac1eb01b09742455905908107917661b5f20687900507f508806713a0f98b903000000a00556302564604a4644504404688d427636215f03042f03202002500000400556302564604a464085475, 0x13f13a1340320a97ca1180092197d90e804748f03200000413f00502509713a1345630811760325f27f50c78b97f77d207d1ab5334fe0c07e902e0320001518480320000040050258d700f64646445004a83f00a64114656346815f42f2cf8bf, 0x5344817d87f70c20c10c90fa8931a14a874d2250300007f50500050250970c78b97f77d207d0e758f04700000400556304a4640854754400250970350a97ca1180092197dd7d912a0471344810e800900000400556304a464085475440025097, 0x64902e7ca7f77d22140274fe0320000040050258d700f64646445004a83f00a64114656346815f42f2cf8bf44027608502044501a4573180c545288f1d22b40491ac42e47501b09703013743655941e1030320090810791765f20507f5047053, 0x6861c0557c10090000040307e703a6e37ee0050258d700f64646445004a83f00a64114656346815f42f2cf8bf44027608502044501a4573180c54522b404988f1ac0970094aa58f5f20e87dd1767080cd0e276d48d00900013f13a10b1340c0, 0x8d70974a822543603701603200010306841e0d80f855929d53443616a14812661c0300000050258d700f64646445004a83f00a64114656346815f42f2cf8bf44027608502044501a4573180c52b404988f1ac0970307ee03a7e703258f0097d2, 0x50217161b0300000050258d700f64646445004a83f00a64114656346815f42f2cf8bf44027608502044501a4573180c588f1d22b40491ac1eb42e47501b09700916014b1741a51da0fb05d0300322fb43655922542447f1a100900000583f146, 0xd88bf4402764640850204452b40491eb01b09714b18b0e48680300e90370910f71340940e809d4aa0c010338841e09e09d00000109e09e0007101f909e00003a09562909d00000e3060950005a75f27be09400000e6eb09100000e0c3037000, 0x2760858bf88f8d709700f1ac02044501a4570c531800908209d0550720797c101112900900009101f0d809e05510913213a6df0550000e409e03a05513a09161e09100061b57f7be09e00000400502583f88f04a00a64114656346815f42f1ac, 0x22541e47f5ed1254454242b409100000964646404a00502583f00a6418d709703409601402f01400000964646404a00502583f14600a6418d70971ea08203409601402f01a00000464646445004a00502583f00a64114656346815f42f2cf440, 0x64646445004a83f00a64114656346815f42f2cf01401945731806801a0098bf0972b41140291100811760625f205a0500477d105309d5280b304700058f4ff7d809d0000058d731883f00a6418bf01b16014b1741a51da0fb05d0322fb436559, 0x1241170470000040050258d700f64646445004a83f00a64114656346815f42f2cf01401945731808547588f45202606801a1eb42e4402760970474455ed44255943601607006b08117608880b10b0a70274800a21230470000040050258d700f, 0x56346815f42f1eb4502cf08542e4754402768d709700f01406801945245702631809104777407908a0890bf0140000050258d700f64646445004a83f00a64114656346815f42f2cf0140194573180680090970477be0357ca0937d97d66b5789, 0x42f1eb8d709700f01a0140c501301702f1717be5a717604108901400000400a00583f14656346815f44001b09777407207909608914b18b1a57bd00702d0270eb6734fa55903501741e01700000401a00964646400502583f88f04a00a641146, 0x4402768bf2b44455ed44255943600204b0020001611872100470007e117103501a5250505cb04714b7ca0c701a0000270e65560470000351717e10070bf5cb14b05009802753201a00000400964646400502583f88f04a00a64114656346815f, 0x7e15c805004b01f0e602706905e52704d38f26901f0005c87e114b01f05a01f0007d601f0da72671a1350a006172312f58801f0005cb52805304b0000058d731800f09783f14600a6410cc0100190c564604a56346815f42e11506888f047475]
private def sub_c_0_9 : List Nat := [0x4310050258d700f56346845443929431810d46a4572d100900000400502583f14600a6418d709700f56364604a46445044046808515f42e42f2cf0090140cc0100191154570c511031801a08117689400208a5f201f05000704b00200001a110, 0x400a0050258d709783f14601001301a0026418bf88f00f5630474310095fc04a4644500144400853195c827646a4570415ed5f24452b401400000400502509705004b00777501a00283f14600a56304a12e44007115f89401f014000002, 0x401400f0050258d700a09783f1460100130c501a1100297e10026418bf88f01b56304a12e46445044015f08527642f46a46542e2cf1eb4524570263185ed4310814450161762b442480b3b35f25590f90500bc50504b02e3453fd02705e014, 0x2cf1eb46a42e0495ed45645701601301701d02f14b03100900000200502583f00a6418bf8d701b00f5634684542942d331846a42b0144564572d101400000164501400000502583f88f1468d709700a5630100130145fc80e47d009026009000, 0x55901401901d7f90a70671060f90140005034803cb01d0000cf02710610b0190005590597577fa14b6bd2ab48e1705f17900507f50670f93a753401400000200502583f00a6418bf88f1468d709700f0090cc0145fc15f04a46445042f085, 0x400900200502583f00a6418bf88f1468d701b09700f56304a12e46445044015f08527642f46a46542e2cf1eb1ac0201030494452b41d24310164245590590140630791766cd5f22b80130194570910140007900507f50670f93a7534019, 0x7fa14b1016bd30d7c10ff4a901164380201100000400502583f14600a0090828d71ea0970d90630e417686809401900000583f14600a64101b56342b29446842f15f01400000200502583f00a64101b00f5630090145fc46829446a42b05b009, 0x46445044542e1eb2b41d243101642401901186801d0020000055632944400258d783f1460091ea00a0820d809703005516014b18b1741a51da2fb0e90fb05d4a80b003729d1f61db5d501d00000502583f14600a0090828d71ea0970720e4757, 0x556300289880e04a00f02146968935400900000a0050250978d783f6411460091ea0820140020100cc01100200003405509601100000502583f14600a0090828d71ea0026418bf88f01b00f56305b1ac02046a0492941034404686e727615f, 0x4751ed65d70745544c2d245715e8bf2b441f27445101641d0a30ec7c109c0ff01d0ef0207577fa10173630d58c01d0007750207e97ea5d802000002777577451858c2c524752d0200007b95d901d0001601741a51da2fb0fb05d4a8225019000, 0x27445115f88f4751ed2b441f01641d01901d02003a7e70ff5824a80801328920ee1f127b3fd0250008640d87bf7d157f5dc03a1320b058202000000400556300289880e04a46807906307277500a00f02129927636215f4690110978d468988f, 0xa305f45527445115f88f4751ed2b441f01641d01901d0208640d802557f10b5825aa07d0b302c76d27b5dc4a831504851e02500000400556300289880e00f02129900a04a46827601109744c3624697078d468965d2d245715e8bf0a305f455, 0x44c05f0d836215f4751ed2d245715e8bf2b40a327441f45101641d01986401d0200250b05dc7c77d686b0480460db5800e208000c00d33d00c00000556300289880e00f02129900a04a46827601109744c3624697078d468965d2d245715e8bf, 0x1702b00710c14b18b1a537402d0f701867303500d00000a00556300289880e04a46800f02129927636215f4690110977078d468900c42f15e28b45700c00000400f00556300289880e02146904a0110978d468988f65d70745529900a468276, 0x8bf1ea88f4698d44440970171d002b7bd10c5a714b18b1a50aa01802d01700000a00556300289880e04a46800f02129927636215f46901442f8d415e6890c565d01100000c00556300289880e00f02129900a04a46827636200965d1ea469097, 0xc01147500988f1ed65d13e4550c515e8bf00d44c2744512b441f01641d0a301005f0171ea4691601741a51da0fb05d02d3ef22506a47f0605250897751760db01100000400a00556300289880e00f02129904a46827636200c00965d0c515e, 0x5dd01700000400556300289880e04a00a46800f02129927636215f00c00965d1ea0110230c515e8bf00d44c0a301005f0db1760630890f93a70f48920e27080e83fd48108e13201600000400a00556300289880e04a46800f02129927636215f, 0x45728b2d242f00d00000965d00a00556300289880e04a46800f02129927636215f00c1ea0c515e8bf00d44c2b40a301005f0110160077c70170180f40ae89300c0007f776d06c68452806401800000556300289880e0210173712190170007b9, 0x4610811760111373b30f93a755c01600013b01601600000e8b801600000988f00556300289880e04a47500a00f02129946827636215f00d83d1ed8d401b41d42555901100000965d00a00556300289880e04a46800f02129927636215f4695ed, 0x7f701800000556300289880e04a00a01300d8d409700f02129946827636208215f08907117101700000400556300289880e00988f00f02129900a04a46827600c01300d4448d46418bf1d043009765d0c53620827bd6e30077c70bf0160a36ff, 0xa04a46827601300d4443620820098d46418bf2b488f1d06ff46143001113755d29f0160791760e05020f910255c1321244ff7de7d278a58325d14352a01800000556300289880e04a00a01300d8d409700f02129946827636208215f1220ae, 0x400556300289880e00f02129900a04a46827600c01300d4440098d46418bf2b488f1d06ff46143001113765d0c536208215f0160171760e03a75020f91020187d14ff13208e08d02e1120a701600000400556300289880e00f02129900c018, 0x2b46ff47583d1ed65d0c501614b0821744611602fb1da0fb0111a505d03202d3f01372534690171768940e07940f95ef7200187211940191db55c55b0e60170005ef0f94fe4ff0a701900012d2e50180190180008b34ee019000161878018000, 0x83d4440976411ed8bf1d04302532b46ff01146101616014b1741a51da3f00fb2fb05d02d0320176e30420407947210187201760aa08100c00000400556300289880e04a00a00c01300d8d400988f00f0212994682764446418bf1d043036215f, 0x89880e00f02129900a04a46827636231869245501700000500c0f300965d56300289880e00f02129900a04a46827636201315e0100cc01600000400988f65d00a00556300289880e04a46800f02129927636215f47546900c0820130c500d8d4, 0x7e101b65d0c536215f11001a08108a89401f00704b0900500a109a0f909204302853b0da01100000400556300289880e04a00c0f31760aa0716e300965d00f02129900a46827636225269244c0816410c50cc01301001300000965d005563002, 0x148d400200000965d00556300289880e00f02129900a04a46827636200c0f301600d8d46410cc01001108200900000400556300289880e00f02129900a04a46827601600d44401746100988f8d46418bf1d043001380b2b401113700c0f30cc, 0x80017e00901e76471d00c00d0000020048976f772e04c00c00000400217e6f703f00512d71e71d89e00a00000400280017e76402400503e71e12d89e71d0090001130de3c200500000500200200056300f00289802180e46904a47500905b022, 0x11c12d0c401000000400280017e76402476701e20422a87f3f222300d3eb71e80c11c3f371d7430f100f00000400289e0ed00d72a00511c72200d00015188a00d00000400976402476701e80000a04c2233eb80c3f300d12d72d7160e300a000, 0x5075b21430160000fe1410a66287661e30640b05d60140005871880130000110110000107f90110000040027577fa1010da0d940140201071811c6fa1637297173f20f174617e3f37453d87083fd3e07630100000040020da89e0ed72271a, 0x72501800000e1cb00e0000041a505d1da3ef00681d7e489e0ed1c90ad0441b47941bd4677221528a311c63272a65c30b0170000137237250275027ee6e301652e1be7ef1de53a68d1430140000270135027ee03a01c0140161b62c22470d4013, 0x8537830720181f41b47941bd04c1521d401940172a11c72901a01b80b40201d7472a317e0180000040450791d646801d0000040750410aa46401b0000040760ab04246501a0000041f41c91e672211c71e01900018b14b81d7e41bc14100e5fe, 0x1b0000041da1740b76bd0633d90451d680b4680b86bc14d02200081d14b02018b0927e45942c21665ce26c1410210007eb7ea5ce02000018b14b7e47ef01852d7ea2c25945851e901f0000041247ef1a505d1da3ef0061601743f018b7e47bd, 0x40172a01d0410aa4646465fc0251ec0264c843922502800016120b0260000637e44fa5a60231d71466328be30c5a302500011318602300080b2b001d0000041a505d0061bd1521b404c1da3ef17416001a01b01d1d480b74740140217e72a2a3, 0x24943b41e4693f60857e033747527689861a0280001a505d0067947221601743f07291bd1521b404c1da17e3e97400283d980b7207452a17633cf3e47600280000041741603e917e01b1a505d0061bd1521b404c7940fb18b14b28d1da3ef063, 0x40172a0251ec4c814622519051c0250000040420ab0451d64750290000041a505d0061bd1521b404c7941741600fb18b81d14b0200650210d41417e42357255cf1e331f28d1da7210287473d90451d67204404680dd6bc5fc4d929f29d264694, 0x3e16f02500014b81d0200650210d41a505d1da3ef0061b479402202511c12d72a7214010290630220001601743f072901b1a505d0061bd1b404c7940fb18b81d14b0200650210d41417e42357255cf1e331f72328d1da3ef02802906371f, 0x2b72402e00000481d14b18b01f0200650210d41417e42357255fe52d1601743f00220400a943b39f02512d7290280d202902b02c68542a0420851ed4705180aa40280b0220000012a602c00016118402b0001130de18c0290004fa532168028, 0x472a71e30b0ad4d666d02f00000418381d5cf5fe52d14b0201a505d1da3ef00622b0281b802372a02e0402491b41bd5e640187f15229d02f71e0b40ad60b02e00015102f02f0008804d502f00000402346302c8a38c535146747142a0ad0ab, 0x1f0200650210d41417e42357255cf1e331f5fe72328d0fe52d10f1a505d1da3ef00616009202e43b0402491b47941bd69415205436b01948a63202f11c0230307224fa0f189e1f31ec02674664243836d02f0000041f216f7767220f1030000, 0x7e415251b71e54a8be1ec03281311c8c601943b5a60402490541d71b472248a6321573791f309930c6c706339e0320007b821203200000410f09281d4fa0281ec03043b60815205452351b48a4d60310000de20a03000000402214b09518b81d, 0x2565be54a8be15302200000452d14b18b01f81d0200650210d41417e42357255fe5cf31f0220171e37230fe1a505d00602f0310321bd04002546302b8a35f08d042d35102500000418b1e372314b28d72500710f1a505d0061601743f01da092, 0x5fe0225871f401a7941bd72115212d01972901b00600000418b81d01f14b0200650210d41417e42357255cf31f5fe72328d52d1a505d0061601743f00220170250a98ab7941bd15271e01911c7297220f13791f37465d046617e8a465b453310, 0x1f337965b46630f8ba45101f0000040021a502d05d1607841be7ef5cf21814301b0402491bd5e669403236b02e47844926201f0000024634718a33518d001b00000401f14b81d0200650211a505d0061601743f018b7e40d452d14123572528d, 0xb77a572115212d74672972217e37960a65b46630f8ba8a44314594670263102568a048054902c0210000021830200000040021a505d1607ef2181431be0067a402d1743f078407b65101701f0a91b47941bd7a51527a671e7a811c17e729722, 0x78407b65158768d0171be5cf0d40067a401f8bd0ab0216425f00220407a043b4721f202802e35102b42d0060000040026421a502d1437941bd72115203212d71e0237220df3791ec0264665c18ba0220000040020207841be8ab0a91b47941bd, 0x6425f04670211b47941bd04c72115212d74672217e3e937974060a7454f12902490546c048a39c0996156097633cf0210000040020407a04721f201f37912d71d16317e7460210001ad79e01f0000040021a502d05d1601743f00167ef218143, 0x4668ba8a447b0210000040020201a502d05d1601743f01da6518bd0ab0210a91b47941bd0b772115212d74672972217e3e937960a65b7454662903d98a40630580124010d71915be02257f1ec01200018725b0220000020040ab8bd0503f05cf, 0x20270145872472c207b1110137237250161be7ef78410f0d42180fe1411430922016515cf68d1601a51e301705d02d00601202101b0402497941bd69415236b71e47811c36d7227460f10060000040028ab0a97941bd15271e11c7221f3379, 0x72211c27772a48487f00600001271e0120000040023ef3f07ef1430ed3d606301271e1520173f820e7484840f102520002600016312d1f27760250001131873c90170000040027ef14325d11c1fb72948449310e1f81e774371d0f1012000004, 0x1be7ef85801200000618b0275872c224707b01258361f78401200025d1432187ef5072710120000040020270137257230145872c224711107b00617125f25d1432187ef5952717651601741a51da6513f005d02d3ef0261b47941bd15201289e, 0x17e71d00c0f12c258738f1b67e74b320404e87f0b774301b0b902b00000200417117e89e0ed71d12d03e03f72104c3f272d00d0e387f0ad0ab01348876d1197d85895642c201400000200489e04472247412d0427210130000270125026e3016, 0x676480018b01e02476717e0121710357ca01678a7ef78401471e11c71d1f302b02c6e37c737958778946643e6c00952637d96270d600600056468d14302c00000400200676401e02402780018b7670121710167ca78a7ef78401471e00511c, 0x71e11c71d0f100576701e1a780c3f33f57430ee3e872772e87f88548802b00026528d01601600014162e7ee79077516d7eb1881e40b11450160002657ef1be52b1430d407b6e301218b28d1411450140007ca7c783a789219012000004002027, 0x10f78401452d01676480018b01e02476717e1197ca7f578a02b89e0ed71d12d03e03f72104c3f272d00d0e387f49601400000400280017e76402401e71e02b00511c71d0f100c49648920422a87f10474374d0d302b00000400280017e764024, 0x2e02f18b07e02c02c00028d13002f0007ee2c278461f65002c18b28d1411de13802e0007847ef1be7c77f58255cd7f702c0007847ef7e414367461f6e30160007847ef1be26552b07b14301467461f6e30140000040022657ef1be52b0920d4, 0x903271e11c71d00c03400000400289e0ed71d12d7210320320001510320320004b14b30e372d7040e171503200000218b7ef2042220830310007ee0167847ef1be2650f702711d02f18b7f513d7868250fe7f776d62702e0007ee0162c2006, 0x81317c15937f0a95470370007ef1be7ee0500a053152c09202e0000270060142c27847ef1be2650165397ee02c67402e65003428d1de03702c0000fe1410e667967c0720370007ee7ef26502776480018b01e02417e7f57868257f778a0314b3, 0x400202189e0ed0ad71d01312d0ab72101300000403711c12d71e7241520ab0421bd0214710400210000020047e46e314363116373c71d71e3e80f11f33797407464663e98ba8a47455bf3d98be1ec0637735c058c19005c0d054a459456, 0x1741a51da05d02d01301200001301717e02103703e01300000200403e89e72211c12d73e03e00000400271e74611c0f172203e0000020040a90ed04074601b0ab03700000400200579471e0ed02100000200401303e01f79412d7a071d0f1013, 0x1be2654fb12109f83a02e03402e0007c77847ef1be7f521903902e0370007c77d65cc1717ca62014353902e0007847ef1be5cd67b21901300002c0350270060140e62c27847ef1be2650f728d1de67c76517302e5391e57e41436e30120a0160, 0x71d00c00c00000200410f7841be0062650f70270140e602c03501276480018b01e00917e7ca78a01303760202e76d53f09202b89e0ed71d71512d0b204c72d7214960e301200001218b0060f70270140e602c0357ca0137d678a2c210f7847ef, 0x2728d0125027ee6e301c50703914385608f0350130000b11880120000062650f70277ef7840125021710162182c20e600c28d1de02f00e65000c0000272655027ef2182c21be76480018b01e02400903117e3a707e53f7867dd4b303271e11c, 0x7f701414900d00000f00a18b0060270af01681d11900c00000400202700626500c01376480018b01e02476717e00a01401620422a87f3f222300d3eb71e80c11c3f371d7430f10060004964887dd0160003a750781d11901400000c0060f7, 0x77452953a1735fe1f41bd7941520190140002472650067740275077e414358501300024726500c0060727757740271e47c16e37e74fb03950763614300d00000677402718b00a7c100f00c26524782100d4887dd7d278950702a7e414363600c, 0x633d974589e0ad71d60b11c02b00000400222b00d1a502d7941bd15203e17e05d1da3e800c1430137e47842472654c61412357233ef1a600677577402772a11c72274089e19054a51981302a00018b14381d7e42355cf72501e000004002775, 0x4c614101e1de1a60067755fe1437e41a505d63669402b0a907402c4632be02e0000040a907444f02c00000200400c1a60067750137841be2472654c61415fe7ef00d01e1a502d05d1da1741601bd7941b415233601903e5e317e3e902a4012aa, 0xde2060320000040027755fe0a90744638a015702c1f40ed3f07742be3361db4b320060822b02f72a57311c1817294670ba6420310000020044638a04011f827e73546711c12d6427248bd07647802f00000400c0131be7ef00d784247265, 0x22543917b22603f00000200400602e07300c0131be7ef00d7842472654c614101e1de1a67755fe1437e42351da1a505d3ef1741607740270a90ed0743d61f41574630638a00310320343ba4676428bd47836d0761f574603700072a573023034, 0x40020137847ef1be00d1da1a505d3ef02d16000c1a62472650067757740277e41434c614123501e5fe1de02e0371bd7941b402b15201903e36d03f72a02a11c5e37228a003289e03402b0000040020731a505d1da17416040187f063488364, 0x3e3e936d02a4010633d974589e0780ad72247b12d0ab72102a00000400200600c1a67750137841be24726500d1a502d7ef0144c61415fe7941bd15201901e1de1da05d3ef77402772a02a11c5e37228a003289e03455602a0000de320032000, 0x46003f0370000de03f03f00079b23e44923f03f0001515da0370000020041da1a505d3d60630740ed3ef17416020002f02f00000200400600c1a600d1a502d0131be7ef7840147e41432472654c61412357755fe02e1da1741601bd7941b4152, 0x7400c1a67750137841be24726500d1a502d7ef0144c61415fe0a94638a01da05d3d606315702c1f40ed7e414323572301e1e31de3ef77402715203271e55603402302f3ba51b4221ec2af4a903702f0000024638a04676428bd70538d13e037, 0x1a600d1601741a51da05d02d3ef0131be7ef7840144c602e02b14107301e5fe1de02a0a90743d602c15746306370503102f03422b7736082250302004bb00d0000021a214a16b40c03478929e29f44603400087683903400000400202000602a, 0x77577400e02a7257231f452e02a00000400602700d0af09281d7e400c07277577452d6e30071f401402a0d41bc0120a128600700014100e7252865fe0a102a00031f7836510d41410140000070e652d01300000400202000c006775027265247, 0x2e0000040020740a91573a83ac1e04773a63704780300000040020e102f48849622517b7731c28cf44802f00020004e60702f00070502e2be6553a816b57602e00000203488157629b3a878902e0006505fd01c1be62258676502b000004072, 0x2f03103420048903747803807674302508703f6af02c00087010803f0000040ab3a60257460370001db1c15300340004884961c103100014381d7e46556752be0300000020043d61be7751f477452e0740a946315702c02e02f030602655245, 0x8f2091a51da05d3ef3d602c06300700000400200c0071de0e62c20060740ed02700d0af09214381d7e40727757744c628d02b0350a91f402c67c1574630a87051738a008f1be7ef10f2090b61601741a51da12805d3d60e102e0303a857616b, 0xd0af1437e400c0727757740a808f1be7ef2091601741a53d902d1bd79415203e17e3e974589e1c57228a08c55e357402802a02a00018718502a00000400602700d0af09214381d7e400c0727757740072c20e61de02a4c628d02b0351f40a8, 0x52d02c00000602700d0af09214381d00c77577402a72528d72328652e4c60a16e32c25ce0d401824402a0000020040ee06303500700602700d0af14300c07267c17302a6e31c91e601a0083d901217420102a0000040020ee063035007006027, 0x77500d01302a0350070af14381d7e400c07202c0a84c628d67c08f1731be7ef2091601741a51da3f005d02d3ef1bd7941b41523e840103e72a17e3e911c72972274001d07789e3d969c8c55750231900287735765e355701d0007757742c2247, 0x6e300800002700677477500d0130af09214381d7e400c0085fd1be0a128602b01202c6e300800000200400700602700d0af14381d7e400c01d6e31c91e601a00b0080231e420111988b7c72c252f0080001741da3d9023000004002027006774, 0x1be7ef0122011a501e02d0141bd7941520190070001437ef1be1411de20101e0120006e300c00814102700677477500d0130af09214381d7e478301228d72328626c2440a101800b00000602700d0af7e400c7757740081de31f1e352d0d4595, 0xb00001000678879019e06d00800001000678804f81f7be7bd79081d61f50252d2c25851e918b00a00f11901600700002700677477507200c00d01300800752d1de00e72572352e00600000200c00814100700602700d0af14381d7e46e300b, 0x10b00b0727c112100f00a78881f5844887d800d0000100067be7bd79018b00d82881d01503952900b25d00b00001000200a00618b7bf78800f4c37e500b25d14300c7e216d08400d00001000679019e07c53924700c00001000678881f007008, 0x1d00001601a01a0000107e901a0000160180180000107eb01800001601600001000601600001011e01400001100d01200001000200610b7887bd79018b00a00f00b7bf7c14c377407212100d25d14300c5297e216d08400d00001018b0067bf, 0x4847e202a00078800f1e220317348502e00000400271a15203e17e02889e72203603c6a302a00000271e4ac03d6a402800010b0270270000160270270000100a702700001e01d01a5027ee6e352d02300001002701e00001601d01d0000107ea, 0xa58c571e5704d619b6af22b7736425e376b03400000271a15203e17e7226a303603000000400210706671a15203e17e0f189e09972171e0ce06f8790a44ac87e6e202f00001000678802e48402e0000101430067be7bd6797887e502a02e4af, 0x2e03448a0bd0be01b8a00ca57071e72a89e40174803019b3514740371e20150000200027887be0350cb64303703700011316503700015126d03500000400206625d7907bd1e57be82801520310a67917314371a15203e17e02f72274803011c, 0x678881f2035865bb1118be1ec07c1a51da05d3ef72a40187f02a02a00015129702a00001000400271a15203e17e7150067be7bd67910b79025d14306602a1e55e28588280f95ef19e0151a51da2031411731891a605d7ed58b3ef3e82c211d, 0x20150067887bd68e7e504f81f71a15203e17e7be67979000818b20314158611102b02a11c03d87e71d0f172103b0a447402a0000100040020150067887bd68e7e581f00818b71a15203e17e71571e02a89e8a47226a303c02a000010020002, 0x1500979414102d1a57bf02a25d14302e7e583c7c40090000100062037887be7900f202e19e07c53924702e0000107e214c62402e0000100067887bd68e7e581f00700802a0000100067be7bd67978801568e7e581f00702e02a015000010004, 0x170243f87480f10257a072401f0240001871130de56a0240000020040101430090ed0067be7bd6797887907bf01576402400a00f4c30281e55ef19e0150000100067bf14325d7887bd79014102e7e583c7c40150000100067be7bd679788790, 0x25d10b7887901e58588281890f95ef83819258b2d011d0956245990258be0214854840510861f810e1e76a37430f102100000206614302171e4ac0ca5c68a05f087b56e0bd48a0210000027738c61270250000040021da1a505d3d60630ed152, 0x20090ed0067be7bd67978814301516018b1741a52031733f005d0e10b502471e11c7290210284854c31f810e1e774371d0f10150000100040020151601743f00090ed02471e11c7290061a505d0b502d7be7bd67918b1731412031da066143, 0x1a51da02481f04f00720314117305d02d71e7ed5860e10b511c2c250c58502b5992b502187e03d4678a402574617e3e971d5ba74521d0070000040023f071e11c7290f13d771d80b7453f40250000100022c20067884854c3217021000010004, 0xed02471e02511c7467291001f874300900077577472572352e0090000100067be7bd79000700b7250095d20070000107be7bd79014117372528d52e6785022c26240090000040100020067887be7bd7906790090ed01568e02a7e516018b174, 0x78800f4c37907bd00777403925d14300c5297e216d08400b0000100040020067907bd00777403907210b7887be2030090a858b58603a0b312809525d14313800e65017310753a1a653914c0dc09b4854af1601741a51da3f005d02d3ef2581b4, 0x1601501500001007f01500001100c00e00001e00b00b00001100900b00001014325d00700d1de0067905ef16d1a47ed53a1a60090000100067887bd79000777403900918b00a00f7bf7c100b81f5844887d800700001000200900a00618b7bf, 0x20040ed03000001028d02e00000225802b00001011102a0000110070280000271247ef7e500b14325d00e01a49200f0150167745020f90333a77835950a053f8465312197dd12a02100001501a7ef7e500b14325d5395087ee12f595016000, 0x101de0340001da3f07533ef1a502d1a70330f91715027741247ef7e514325d02801801a01d0154925950a048502a53102b6240501b402e5d103002413803471e0250387460bd0be01b01b00000203703800000124e037000004040034000, 0x3302600e3a701a01584a78353f0a08462197dd53112a00e0001a70335027743f07ef7e51431da1a575302d3ef01b31f0341e37834b07907bd03902b1b402603a7257ed07a03f02600001014103f0000101a603a000011026026000011484039, 0x2581b40ed02471e02503774619d05419f05642a02b00000200420e2771fb0fd15271e73e89e17e71d02600001014325d00700d1de0067887bd7907bf72600c0cf5ef7e216d5295997ed12486709800c0000271a71247ef7e514325d7745020f9, 0x155395087ee12f59500700001100600600001000200c1da1a505d3ef02d1601743f000914325d00700d31f1de0062037887be7bd79052d5292471a605253a1736510264b04af25802b1b450c0b50060000040021da1a505d3ef02d1601743f0, 0x211601740070070007ef7e500b14325d1a700700601a0150095395087ee12f59500700014300b7e51a700700601825d01a13d7ef50201b78300900025d7907be00620350223000903f0060000101bc0090001a77ef7e514325d00e00601a, 0x2b00001009802600000287e02100001024701b00001026500e0000102d000d00001119e00c00000700900c0120070000071430097bd25d7905290287be00b20318903421500c00c00001100c00c0000021ce00c00000b14325d01a01d52b009, 0x330400420b71b456c0450430000111920450001da1a505d3ef02d72a0441b403002471e04400000287f0440000110430430000022d40430000025f00420000024ac0410000014f90010000028a00400000028c50370000020ca03300000287b, 0x1da01202803477400d0460b53d604504706356c41e0f33b62b30480010001515f30480000110470470000204bb0470000040e104600002714300b0097bd25d79052900c1a502d0120280347be77400d0f91892155cc20300704348a0d5044041, 0x22f302b00000511c1630070097bd25d7907be5cc02114300b52900c1a502d05d01202803477400d03f52b03a0261da10702b6180011bd7223e802f0260000070097bd25d7907be5cc03303704000104104200504314300b52900c1a505d, 0x3f52b03a5cc00700511c02116302671a0300016100010000270097be1437bd25d7905290121892152030f902648a0075cc03304000577485800b02803400d03f62500c1a505d52b01b00e1da3e802b2f102f02600001102f02f0000021dc02f, 0x7941b41bd4011523e802b06371e1d702602f7220402c00270330364798cc5570378d40010000028ab0370000027730360000020a503300000203602700000200489e02600003002471e0240000090127bd25d00b0280341437be79052977400d, 0x11b00b0000022770090000017ef7e500b14325d00601801a13d00301501650217159565002a0060000017e501200600600000700b14325d0097907bd7be0280121895295cc85803477400c52b00d1da1a500e01b03f05d02d6253ef00172a024, 0x70000017e37e57907bd0065290070070000105ef0070000110060060000100650060000070010060090010000090fd11b00b16303071e00d0090000021fb00d0000070010060fd11b00b72100c00b0000020040f100c0000010070090fd722, 0x2702700001081f02700001101b01b00001004f01b00001520301600000300a00f01201401801a01d0230d400b00d77477549652d00e7c700e00000188e00e00000900188b00d00000100958300b0007e40070090007e57e300701a01d01e52b, 0x11b01f71e12d7a001700c71d00500000959504000000978303f00001801a01d01e0d407b03703a00000103701584c0370000017230370370000101dd03700000902b02f00000102803431f7887be7bd79001b0277ed52d03f50265102b000011, 0x1300001f81d00778401550859512f01500001001301300000181d00778477450258301f0000011f27a006e81d78403001711c71e0247183f703700802701700000100c81d78416371d02517e174800037008027017000011008008000030005, 0x81d00778401a01d01e01f5957ee6e352d01c00031f01c0280150150000060a402103b01347401300000203d01300000181d00778401302700600600000181d00778410701a01d01e52b0a162e01f5640136e301500300a00f88b7c74965d57f7, 0xc01600c00000171e81d0077845864b001c02802703900c0080381601743f000c0002f105400c00c00001e46b01f02146a71d05600c74600c00000208c0210000028ba01f00001e01f46a71d08b00c74601e00000205701f00000235101e000, 0x100900500701602b01801a01d0d402358359578377477502a0a865000c00c0000041f400c00081d00703001712d16371e01300c00a00f01201401e4a000700000681d00710700300a00f76d7f77d80fc6274ed01e01e00001009501e000015, 0x1d02303a0d400b03f1a50407747750a802d02a00700c01715201900e0000020190190000096500170000051bd00c00000579400700000500700500000100900700c00300a00f01201401801a01d0230d458388b77477549652d88e7c7007000]
private def sub_c_0_10 : List Nat := [0x72202a0000094b00270000051e202400000503e02100001002c01000000100901e01e00001158501e00000100800800000100902701d00000100901b01b00000100958601900000e00600600000e78401800000e81d01700000e01602f01801a, 0x2a0250335d346601902e01e01002803401b5d867d0220220000040e300400000203c02500000e01701801601501c01d0081a502d00704402411c02702a01302602400000e1a502d00c15200717416071e02501302b01300000572102b000005, 0x79002803452d01972303901302602a74811c19572a03602f4018be41e00251502900200002000203500200000222b02f0000051b40050000023d402c00016132102700001801700600e01601501c7907bd7be01d0240390081a502d007013026, 0x1a501050205d02d00700c15202102403901302602a12d02503302b46600402201f02703202c46a0021d700501161b79a00200001103101100002049a00500000e01701801601501c01d0081a502d00700c15202117e05d00504c1da3ef01b7bd, 0x20037d800400000400700800a00249600200000200f00200000200501400a00000200a00800000501a00700000201200500000301800d00400000200300300001701800600e01601501c0197907bd7be02801b01d02e03400801e52d160, 0x10020037d100100000200400500600767b00200000612400600000507200500000801800500b00500000502300800000e1070040000020037f700200000400701800100100000100958400100000200376d007]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 12 12 4095 63 4486 94 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
