import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (136, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x700630006e14b0005e14b0003e14b, 0xc02728b0c01728b1005918b1002d18b, 0x1401728b0c05928b0c02d28b0c05328b, 0x1405348b1401748b1802738b1406928b, 0x5167100049671000554710004d4710, 0x498710005d67100059671000556710, 0x49a7100059871000518710004d8710, 0x5da7100059a7100051a710004da710, 0x51c710004dc7100049c7100041c710, 0x5e4710005a4710005dc7100059c710, 0x5aa71000568710005e671000526710, 0x4968100059481000554810004d4810, 0x5d6810005968100055681000516810, 0x55881000518810004d881000498810, 0x4da8100049a810005d881000598810, 0x5da8100059a8100055a8100051a810, 0x5dc8100051c810004dc8100049c810, 0x5e681000526810005e4810005a4810, 0x496910002d4910005aa81000568810, 0x49a910005189100049891000516910, 0x4a09100051c9100049c9100051a910, 0x56891000526910005e4910005a4910, 0x520b10005aaa10005e6a1000556a10, 0x568b10005e4b10005a4b10005e0b10, 0x51ac10004dac100049ac10005aab10, 0x520c10004a0c100059ac100055ac10, 0x5e6c1000526c10005e4c10005a4c10, 0x5e4d10005a4d10005aac1000568c10, 0x5aad1000568d10005e6d1000526d10, 0x5e4e10005a4e1000520e10004a0e10, 0x526f1000568e10005e6e1000526e10, 0x4566180045461800569310005ed210, 0x45c6180041c6180045a61800458618, 0x59c6180055c6180051c618004dc618, 0x5666180052661800460618005dc618, 0x5ec618005aa61800568618005e6618, 0x45a818004588180045681800454818, 0x55c8180051c818004dc8180045c818, 0x56681800460818005dc8180059c818, 0x51691800554918004d4918005ec818, 0x498918005d69180059691800556918, 0x5989180055891800518918004d8918, 0x59a9180051a918004da9180049a918, 0x59c9180051c918004dc918005da918, 0x526918005e4918005a4918004a0918, 0x456a18005aa91800568918005e6918, 0x460b18005e6a1800566a180045ea18, 0x460c180045ac18005ecb1800568b18, 0x5aad180045ed1800566c1800526c18, 0x566e1800526e1800520e180045ee18, 0x454520005aae1800568e18005e6e18, 0x45c5200045a5200045852000456520, 0x55c5200051c520004dc5200049c520, 0x5a452000460520005dc5200059c520, 0x5685200056652000526520005e4520, 0x4587200045672000454720005ec520, 0x4dc7200049c7200045c7200045a720, 0x4607200059c7200055c7200051c720, 0x554920004d4920005ec72000566720, 0x4d8920004989200055692000496920, 0x5d8920005989200055892000518920, 0x55a9200051a920004da9200049a920, 0x4dc9200049c920005da9200059a920, 0x526920005e4920005a49200051c920, 0x456a20005aa92000568920005e6920, 0x45ac2000460b2000566a200045ea20, 0x566d200045ed20005ecc2000460c20, 0x460e20004dee200049ee20005ecd20, 0x5e0e20005a0e2000520e20004a0e20, 0x5aae20005e6e20005e4e20005a4e20, 0x4566280045462800569320005ece20, 0x45c6280041c6280045a62800458628, 0x55c6280051c628004dc6280049c628, 0x5a462800460628005dc6280059c628, 0x454828005aa628005e6628005e4628, 0x45c8280045a8280045882800456828, 0x55c8280051c828004dc8280049c828, 0x5a482800460828005dc8280059c828, 0x5ec8280056682800526828005e4828, 0x5e6a2800566a280045ea2800456a28, 0x45ac28005a4b2800460b28005aaa28, 0x526c28005e4c28005a4c2800460c28, 0x4a0e28004dee28005a4d2800566c28, 0x526e28005e4e28005a4e2800520e28, 0x5ed228005aae2800568e28005e6e28, 0x458730004567300045473000569328, 0x49c7300045c7300041c7300045a730, 0x59c7300055c7300051c730004dc730, 0x5a4730004607300045e730005dc730, 0x5e67300056673000526730005e4730, 0x566a3000456a30005ec73000568730, 0x5e4b3000460b30005aaa30005e6a30, 0x5a4c3000460c300045ac30005aab30, 0x5e4d30005a4d3000526c30005e4c30, 0x5e0e3000520e30004dee300045ee30, 0x5e6e3000526e30005e4e30005a4e30, 0x569030005e5030005aae3000568e30, 0x45ea3800456a3800569330005ed230, 0x45ac3800568b3800460b3800566a38, 0x4dee3800568d3800526d3800460c38, 0x5a4e3800520e38004a0e3800460e38, 0x5e6e3800566e3800526e38005e4e38, 0x566a400045ea4000456a4000568e38, 0x460c400045ac4000460b40005e6a40, 0x45ee40005ecd40005e4d400045ed40, 0x5a4e4000520e4000460e40004dee40, 0x5aae4000568e4000526e40005e4e40, 0x5aaa48005e6a4800556a48005ed240, 0x5aab4800568b48005a4b4800520b48, 0x59ac480051ac48004dac480049ac48, 0x5e4c48005a4c4800520c48004a0c48, 0x5aac4800568c48005e6c4800526c48, 0x5e6d4800526d48005e4d48005a4d48, 0x5a4e4800520e48004a0e4800568d48, 0x568e48005e6e4800526e48005e4e48, 0x5aab5000566b5000569348005ed248, 0x569350005aaf50005e6f5000566f50, 0x5ed258005ab05800569058005e5058, 0x566d6000526d60005e4d60005a4d60, 0x5ecd60005aad6000568d60005e6d60, 0x569360005ed2600056906000527060, 0x569368005ed268005e6f68005a4f68, 0x5a5070005e6f7000526f70005a4f70, 0x569070005e707000527070005e5070, 0x9906201005ed27800569370005ed270, 0x99462010b9062010b1062010a906201, 0x99882010b9462010b1462010a946201, 0xbd4c2010b9882010b1882010a988201, 0xb4e22010aca22010a4a220109ca2201, 0x9c883010bd622010bd222010b522201, 0x91ca3010b5083010ac883010a488301, 0xac8a3010a48a30109c8a3010a1ca301, 0xa48e30109c8e3010bd0a3010b50a301, 0xbd0e3010b50e3010b4ce3010ac8e301, 0xa48c4010a20c4010920c4010bd4e301, 0x9c904010bd0c4010b50c4010ac8c401, 0xb5104010b4d04010ac904010a490401, 0xaa4e50109a4e5010bd504010bd10401, 0xbd0e5010b50e5010ba4e5010b24e501, 0xba506010b2506010aa5060109a50601, 0xb5106010ac906010a49060109c90601, 0xb2507010aa5070109a507010bd10601, 0x9ca29010b5107010a4907010ba50701, 0xb5229010b4e29010aca29010a4a2901, 0x6a88311062883110bd629010bd22901, 0x6ac8311062c83110828831107288311, 0x734831107b0831107308311072c8311, 0x828a3110728a31106a8a3110628a311, 0x734a3110730a31106aca311062ca311, 0x73163110b3943110735431107314311, 0xab9831109b963110735631109b16311, 0x6a8c4110628c4110bb983110b398311, 0x6acc411062cc4110828c4110728c411, 0x834c4110734c4110730c411072cc411, 0x73164110b3544110735441107314411, 0xab9841109b964110735641109b16411, 0x73145110bb9a4110bb984110b398411, 0x73165110b3945110835451107354511, 0xb39a5110b39851109b9651107356511, 0x73546110731461109c1a5110bb9a511, 0x9b16611073166110bb9461108354611, 0xab9861109b9661109b5661107356611, 0xbb9a6110b39a6110ab9a6110b398611, 0x73544190a3144190931441907314419, 0xa3944190a3544190935441908354419, 0x7b16419073164190a49441909414419, 0x73564190bb1641909b1641909316419, 0x6a8e5190628e5190bbd841909356419, 0x62ce5190a28e5190828e5190728e519, 0x730e51907ace519072ce51906ace519, 0x83ce5190834e5190734e51907b0e519, 0x73545190a3145190931451907314519, 0xbb945190b3945190935451908354519, 0x735651909b16519073165190a494519, 0x735471909314719073147190b4d6519, 0x94147190b3947190a39471909394719, 0x931671907b16719073167190a494719, 0xab9671909b967190939671907356719, 0x82906210729062106a9062106290621, 0x7310621072d062106ad0621062d0621, 0x7314621083506210735062107b10621, 0xa35462108354621073546210a314621, 0x735662109b1662107b1662107316621, 0x73148210bb986210ab9862109b56621, 0x73548210bb148210a31482109314821, 0xa4148210a394821093948210a354821, 0x9316821073168210bd148210a494821, 0x62927290ab968210735682109b16821, 0x62d2729082927290729272906a92729, 0x735272907312729072d272906ad2729, 0x73547290bb147290a31472907314729, 0xa3947290bb547290a35472908354729, 0x7b16729073167290bc147290b394729, 0xab987290ab967290a35672907356729, 0xbb54929083549290735492907314929, 0x9b16929073169290bb949290b394929, 0xab989290ab9692909b9692907356929, 0x6a92831062928310ab9a9290b398929, 0x72d2831062d28310829283107292831, 0x9314831073148310735283107312831, 0x935483108354831073548310b314831, 0x9b1683107b16831073168310a354831, 0x73149310bb988310ab9883107356831, 0x73169310b3949310835493107354931, 0x73569310bb169310b31693109b16931, 0xab9a9310b3989310ab9893109b96931, 0x729283906a92839062928390bb9a931, 0x7312839072d283906ad283908292839, 0x9314839073148390835283907352839, 0x8354839073548390bb148390a314839, 0xa31683907b16839073168390a354839, 0xab9683909b9683909b5683907356839, 0x73149390a41e8390abd68390b396839, 0x73169390bb949390b39493907354939, 0xbb989390b3989390ab9893909b96939, 0xbb54941073549410bb149410bb9a939, 0xab9894109b9694109b169410b394941, 0x421020b39a9410bb989410b398941, 0x541020006a1020006210200052102, 0x52182000421820006d10200065102, 0x53182000431820006a18200062182, 0x65182000541820006b18200063182, 0x6d20200065202000542020006d182, 0x4a10a000543820006d30200054302, 0x4290a0006a10a0006210a0005a10a, 0x6290a0005a90a0005290a0004a90a, 0x4a18a0006490a0005c10a0004c10a, 0x4c18a0006a18a0006218a0005a18a, 0x4c20a0006518a0006498a0005c18a, 0x5428a0006da0a00064a0a0005c20a, 0x6da8a0006528a00064a8a0005c28a, 0x64b1a0006da1a0006d29200065292, 0x653a200064ba20005c3a20004c3a2, 0x6d32a0005c32a0006dba20006d3a2, 0x5c3aa000543aa0004c3aa0006db2a, 0x6dbaa0006d3aa000653aa00064baa, 0x400064bb20005c3b20004c3b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xc4000000bc000000a400000094, 0xde4000000f4000000e4000000cc, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0xf1c00000f0400000ef400000e94, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xff400000fec00000fdc00000fd4, 0x10440000102c0000101400000ffc, 0x1094000010740000105c00001054, 0x110c00001104000010b4000010ac, 0x116c000011540000113c00001124, 0x11d4000011b4000011a400001184, 0x121c00001214000011f4000011e4, 0x1284000012640000124c00001234, 0x12ac000012a4000012940000128c, 0x1324000012d4000012cc000012b4, 0x13540000134c0000133c0000132c, 0x1444000014340000136c0000135c, 0x14640000145c000014540000144c, 0x149c000014840000147c0000146c, 0x31d000000ee0000015d000014ac, 0x445000003fe0000023d]
private def sub_c_0_0 : List Nat := [0x105e003b900080821a0300104d00a0540c1f501000826805012030fc8040041576e4c1dc00076b051dd3b7001055db3b5772ed40041576ced5dc3b5001055dabb776c002093b476aed9da800824ed1dabb5001049da3b4, 0xdfdda240828ed8ab0de1c05616a3dc000dfdee241000dfdf3a40000dfdf9a3e0010591e2404827351e80082c8f11ea3e39c8f00040077305e011cf39e0020bbb9803000003ba3a8dfdbf8003a901ddd00077305cea1d4, 0x76847066acf804001bfbb447d051db1561bc384acad68020020a23e480ed9bfc12483055da3dc2ac378c3be7210b504091d51a2e14baa419afcc0041447ced9bfc12483055da1561bc61d6b159104479480b8538a9466be7, 0x827059e4bc4000f11da3b7790f10003c4829049e3bc4000eddda3c478cf10003c4829049e2bc400105a09bc4788001dbb7f480ed120c148248f9db4152ac3796599a80461d6a3262102016b15910447952c07000ed920c15, 0x76edfc9609149c93431bc60010511ea028268f20ba017888f9203b66ff04920c157685586f07e0ae1e503a610ac04513a360900b51cacb0504c9e5a1312cf9c842d4102475468b852ead866bc50008051e3c4794f10003c4, 0x4528e0aa04509483d1722211802d0800b00104d00c16478ed51ea040aa8fce72421fe405de9f44122d1dd80076f051dabbc76a001dbc1476aeedda80082c8051e41339f05d1f855408f15c638078c04416a3678c00209415, 0x76a8f609a014045586f1cd0ac3fd1f80b77a15c5a20477809d30a14048f1c004134788060b23d7721551f9ce0fa81c0902e46eef0003b547904d1ec16403055da20640e1612107e4081551f8ff77a405040b53f62d0fe3bb, 0x2a84a51482c4508dc9d8494628949cbc9000ede0923e76d051bfbb482a9020bbb97748046f1565ac5c96a0ce1044b04898902484d30a4449a089b436f0c4f200020247b058e72420aef1c809f478e001da3b6828dfd1e416, 0x6fe9060a3b647c901dbc12772805011561bcb2ccd05547e7383ea0730eb58ac97264c67c49b4d7908a11b9550940b917a384c209cb50244188b1e4bc80008f100a3d82d04d032070fc161212040aa8fddd9f716a7e0ff92a, 0x41a281a63060c8c18004146ff055da23e480edd20bb682480a0b4134028f11e9561bcb2ccd40280261d6b1721044796a40754a338cf893100d35e31ce0ae9090205678e7fcfb8b316a7d0fc100790f20004134790591ebb4, 0x408159de1f74c22cc5a8533f0c718330600104a0abb476cede0a37f482809dcc17774804c39561bcb2ccd34a804a90960914c29392682460c625098226d0dbc3130600104d1e20182c8f50105547e7383ea074508dcaa849, 0x6ff04d1e20182c8f5013b90aa8fce707d40e5586f0490868dd308126980020a37f76905520bb64808f9dbc1282d04d00a3c47a80a00bdc2ac378c3acb335009e40cf210b50b908123aa904032933e251a53c639c15de3a42, 0x8051e3c77acf1c003c7827059eabc7000f1e093b77a8f1c003c7828ed1e9bc7000f1ddb4157a4f1c003c776d055e8bc7000f1e0a3b47a0f1c003b7824f1de7bc700105a09bce78e001dbc1212a269d33c6000ed1db414, 0x2eea49e5000769051bfbb5480eda093ba77a5586f2d41025d1473ca00104e093b7402255d33a24081f5e31a93ee8e80582779000209a3c403059e3a3d7aef610205547e7383ea0740cf651d2210564011ba153e88804e23a, 0x698255d13a63e2f21e51f744a2d4801f46980020a37f8268f60b23c76a8060bbb9480ed11f3b6824ee90205547e7392107d40e5586f00b2023fc1382c3e8ef5df20c474855df8450822e9e022f4c216db53717944216b082, 0x4421251ba221d28200036b6e4775e5000768eda0a37f824edd1e4168268f5dca01788fcc4a9f174c5586f0550fa1dd1fa074c2738092370942611c027796855e28008268f100c1676f0491ebc54081551f9ce4841f4f93f3, 0x4128511f9cd0aa909022050b0408149f54448d90989c79c001e3a0147905a09a3d7aef61eca0847e7342aa424088142c0b63ea8548122108e8d9100e9410001e3c164028f11ec137aef61ec9ce168909042130ac40103207, 0x78a8103f05740e8fc2b3ca0b49842184179e0a1152390908b51b0297a08ed1930600104d1e20182c81c2b2427a27f4c32324685911900047a40881a247a20004c93c3f4f400020879cf3c003c74028f20b41347af5dec3d9, 0x4080a11c8460908b51b2320528ed1900076aef504bd2000ed500bbd77cefd0d3c008c8311c82878a0011e2010aae840023c39ad30003b476d051bfbb782473d1ec1382c8f20ba014045586f3f360c255a63a1746e31c01f1, 0x3a8eea073777aa001dd1d4810f50001cf8290491f3b6482dfe0ab80718558c3a3b0c6a00ac88223c9398293d7a60020a412480ed920b7f82a558c3a7f2b02048ea4d6064f51d8004790591ec13402808e6a420b081ce7055, 0x482f75ec8004028f20b20247b04ce7c17774750e6a420b081c2aa04718e01e985a7acf29b636e3e25d4f186c5125d4004003a8ee5dd1cf7a8e00f2404806e30edb777aade4ee9e76d6de0e838e7267c5b439481b029eb000, 0x4030590123d8268f1dd1d439a9082c20778a155023ca3e2451bb0723badb8edb772f079d45978000ed5dd3b676f049de9ed3de4514abb111426d661140009011f3d97c0f640024047cf65efbd9000dfd20bd97bcf640037f, 0x720768ec00047905920b7f82aee60b9cd484dc4f79b061c4f49fb07516001dcb7171c740f7800769051bfbb57748f9db41277a378f390d3dea484110d000ed1db4146feed5dd23e76f049de9561bc79c86a92594250f7800, 0x82aed0aa0fe77a735211561bc61db5b7221ae49459d83a06d1baaf63d844ceb93d19a50db9a95764e5ced0c01783394c913001049203b476c8f9dbc1555a204498bf592ac08411e25eb29cb800774750e7b8172e790ec36c, 0x404750e6a420b081c2a8b73ec3f9e29fa2502e8baa042ac378bc1132861ac3636e0d8001da3b6828dfe0bbb97747505d1f62ac378f89146ec434f7b813c8309b636e4ba78ca180076d0520b23c76a73ddcb7f77490609240, 0x2ac378d32cc114a54f61836fc7b8c23a0752798a1800758eb8f4913000ed1db417772751ecb7f828905db9d12ac378c39f12287adbb37e760ea4869127c2620c21ef598d48cf112000ed1db4146ff05ddca0182c8f609a3c, 0x82c8091ec1347873ddcc177b2ed0e6a420b081c2a8b73ec3f9e29fa2502e8ba8963e4270aa30616cf487ea0430e1681686c70a744f51a5224dc9d310d51644df09102861b0003b4828dfddac17772edddb412774750e8bbd, 0x828dfd00a3e76d048ab23b0c4a012b0821420020a4164048f609a3c402905bfc1577305c5d1cd484161038464601545b9f61fcf14fd12860c2d9e90fd30e4c4209753e42583624f27a4fd7b2a660e28436000828dfd20a01, 0x8c518dd9756bc5180024076f04900bba3a824d29aa806a069b6175000901db4124baa2440943000ee9b7b686d4dc4ec9130010591ec13478804ea2027727352105840e1182706a06adadb735e232068d82f76d451889000, 0x6d0735211ce0aa81014a3644e7e8fb05840ec183c8962642842d02d22450c8cb6b6e4768890004030590123d8268f1dd3b96d07352105840e154fb0fe78a7e89411336050cf19462860020b23d8268051e20239a9082c207, 0x7a43f51920c79c850940460523951a22746c84cb489c174898361120d800089119224001ea1cf72846604c0a286464001d4775031b6143000ee8e7bd4700e30edbd56d0e5206c09814464002018268f20b23d77480a0bb6f, 0x306610d2a2a2787e85b89d43269800417772624d28004020a0c200082681cc18004048f42c1780008f4e71460010592111200105a09a3c76a8f500a0277305ce6a420b081ce7055408c19e89fd3ea2dc5b1f63f43f9debc5, 0x4028f0e7057484eec2b1ff52a000a31123cc60ceb9d84761291d2374ba694059f716a2750b28b00080413a5d00080422a3b0008f1008563cc00209a043b00010123d0ae75c0041647e6b40034c7421b0891ad28c5e1e7a36, 0x470d492e82c6bc831142371a24d1d1375000805af35e0008f02b0ff1667ddaf000404c1da900076b04d1e4164028f42aa3f39c9082b87d40eef5df3bf45e8e01382c4188dde004930a8e94a9392007ecfa0b560e0011ec16, 0x764001baba035a8b51b34c4608e4b4375000518eb9123cc4d0059f744a2d5ca1f47400011e900728000a31123cc60ceb9d8770974163924188e9142372624d1d1134000f11e5b92000c19dc1a635a518eb9123b0798c1a8b, 0x824905bfa0147ceda0ab062ac61db436f2327c9d1095260388508b854c4f5ba8625009d48f0a1000901db4154fe9d08eb75000dd5d91ad268e811c28b516001a63a1224760a31783061211c984054e49063cf44e4c499119, 0xd613dc03627127ca049b359027d8b91d7bab2000414480eda09158102aa1ee800828dfd20a01478ed9dbc12481055da3b947a2e04892d2385586f18703013961081126b258bb1b19c27cd72f7590731e7000774ede0a3b4, 0x712744f9409364e98d9b8b3e2e1dc6b8e3be6c8004178268051e416828ed1dba416ff049dd1d440473dea23d772901db41527a4b4e6a4239c1610385540811d1b02a472119e798902210cab18712a38927891170f39b6037, 0xaa810e6a4239c11d1b011142c18ab12d27ab20d93ce0c4ddc321437bd02838b90590001ea409816f780023e76d0554027523cf380041640304ddd1d4404ee60bbd44788f4e785540811ce6a4239cdb01b86b09ee15c0362, 0x814f7c003b4826805e3a028288f9db415482dfe091d477410c50a0708cf5d831561bc61d4015910447952b054a82e07189752c8810c11a78c7d51109852c001db41482c8f51e41382eedd20b7f82a805dd1d47a8808e7843, 0x700e25ba3773a3024d3870038141bc9d2760f85f03e760a4bca20cf606b28c699a684d88d89a700038c722207ce0011f3b682a905dbc12828ed04111e54ac14490e2364f8000201774751011cf7a8189bb8640e250dc83de, 0x60625c71a187a4881e311a3568885080076d05a09a02774ee5ea23c4027520bbd947d055da240828905bfbb739e8f421855408735211ce08e8d8088a10b081c1523908cf3c14b062ac378c3ac852cf7db60370d613c32385, 0x39c1550230608e8d81482a4548e4509332604d906ba616c7d4fc8d41420020b23d47880609c174050520924076c905bfc15086155021cd48473823a360222842c2070548e4233cf052c18ab18734e9fdba9581024749ea53, 0xb6a58004177724194580082eee4b616c000ee18328b1424ccd69463ae448ec1e63064691b82b05883514a3834e4d4fa1f8746348d880047a2d0d38004040ac158004041248d0004028f20b413404ede0aa3d39a9082c207, 0x2e4d8a042ba0cd02d42ac2819038003b6828904abc0c001049bfa4117102c001726c4b59253e0810001da24047c421f0000824ed9200816c4001db24047c5c8b900076d051201582b0001dc8590b2001c0b8d3beb20003b9, 0x3f0e8d041f2264349d13a62a28b0b29954625b0b3a1613a89945a6152cdc5b52c80b3038d880081cb51f02d68310660d066520a0e05c0c58b0380041276c8f84141a000eda0a23e2b30640023e76d04933a4c10506000158, 0xb48acb22332d859d30a19516275119b100105c2d05a00073dc041c00073dc638c0008042341b0008f45b41800080814c0e0004cd019b17706b4a31d7224760f31832348b91b82b05883514a3801625cd39354767fcfb9f4, 0x836e99e79f2464e8c9e1ac3f42dc4e9f53f2864819522ce7f915a332c8590002020fd074003b84064ccd8b4c742ec8891d828c5e116a363070381520d4548e60c1368367d4fcba679e40cf91ab1a87f8fb38c838e8de5153, 0x83e0011e9ca83c001dc1b12c8e84d61ad306518eb93474044914a380164d51d84a2787fcfbba34748b91b8b513a0acfc216264540b3a2c462594d88004021f4d60007707620e9d73066b4f33b22248b51b40e0548a91c936, 0xc996819a848d0e12800769051200e0848001dbb7f482668cd0002b0d888ea9f8460020abb64804748e800824ed9bf87f844001db37f4825acb580082eee49fc21000ed20a00c018001e3bd87b00011e0b384000101295, 0x6950940041276edfc48c2c000b2d8cc2a8560020b8eb854000b5c2284709613427850a7cc642468eb64cd0df69b0a4003b48289046f8df0010512023e3186300041576e90097428001049dba4012709c003b74808f8cfc26, 0x704bbc003b93a10c0003b46fe9048242f00105cce99d000e84d69462246b0809f784060e14c2b85908e12c278510b54fa96848cbd6a42a85c00213c2855ca7d2681885a00100818030001dd2ae55c0018fad084a66a1240c, 0x41ac7568431848be94fc325f40011e8a6864000ea2fa5f4001da41548033a1880035b0ae1619d846dadb92ef65eb51f02ef0010511f3b6824dfddbc155acb2cac88223c244962a065e000d6c2b3350be152ef65e7be181e0, 0x46e859ed00c056f6d0688e4204ae10c2e330bbcb5c22846bea16a9686a44c1112b000804110220006b0c184a7426b4a32966e2da9640595060e4370696c90ce1a4350008f50104f868000ea3ba6d90cc002010d21a400423, 0x83e60d0623a7928ed1622f6a4890158900108550888e2ca001da415010020003a135a75cfe39483e4ad1d23b45e8e0b512b000e84d69d728c448d61fc2027dc5a9f8840e5112a1b83e60d2e9654528e11d84a13af6118a21, 0x41884d143c984236d161968530ae1616584709613c2853e936120385bc4ac003b905c594003a135a518891d73f8405ca22535860c959654ba8a51c04a2788dd1602b256001d09ad3ae518891ac2027dc5a9f8840e5112a1b, 0xed5dec2e0008f07faef000e84d69462246b0c1b9420307d0d9f711a4a8c342045c12917a384ba5a909a2c2cc660003a135b078f914622475cd61833627f1ca10183e7de100b53f0540693062568b82522f4709741616a, 0x6570d99580076905468436000e84d6946224bbcd618341a0ad1b84a6a4c1a11aaf63ab41958f46560018342341b09a13c2855ea7c0d18c84893533165048d1d57800404090120004040680d0003a8abd5780082eee45d435, 0x6dce78e90f40010e21cc3a5970ec003b482adfc6643a001055dbb7f2590e40041576cdfc8dc380010d86b3a686e001d09ad83c7c8a31123ae6b0c19b12a0660fa1a716a834fb9fb05602d779512548a12ec2e74d0850ac35, 0x86ec1a1dc2387909a13c2855ea7c6e18c848b781c24d4cc594123472560021dc2363ab4218c241e8a7e1e0004788060b41347a750e7a0640e1f82c2424081551f8b53eeeec788a56d2e15c01ea1e83d00023d3a905c7a0f1, 0x3109089a6604444c001830568350432b7b0f2516010434f6ded010000eda0a0100200021142c8570f4003c77aecac003a135b078f914622475cd61833624ad959f834e2d4fb9fb77602d77a5d0590b90a2154508dc46435, 0x105c4f09e000e84d6c1e28c448eb9ac3066c49591a45c8dc1582c47002d1d9ff3eecac5a9f43f0e506915060d0ed06a0887abea11c27850a7e120102270b614a965a8d5a151130010ecd61835f508e13c2885aab94fa96, 0x53e0681ac338560010083506a0021daa35f509a13c2853e6321f31e5a433d7f2a0156be80023d1562ac001d45fcbf8003b482a8f8678cf00106a1eaa087c0020abb647c47a1e8003a8a8d518003af08a1643d6327d04f12b, 0x751dd37787e000ea3748560011e8f71ee0021db067426b60f1d728c6b0c1afa0568de159f434f0f157aaf000e84d69d735860ca302b46e468252384ba8e9c930687708e0f1122027dc5aa1332d0a615c252cb09e1424d, 0x83c7c8a31123ae6b0c19b160d0ec95c2355e540fc0b58787de13427850eec05aef202a7d2e82c85c7f0c642442a8a11bc3e1183718f2d25bc3dc678388570fd502663dc5343b0501549f86e0004028f0280500008083b076, 0x7826150821e11cf08003c2782f04004134021f50384509488a208007426b4a31124fc8bd1c1854baf0106440000ed5df35e0008f07dade0008f47eaaf0010b9af27e00105cd79130007c8898dc86ce89d31f11b8001d09ad, 0x50eca59805988911419c46066000e780188c00100a3c0991140023d4041362200039ea1d438004021de218008710e58cc42000e84d69462249f8eb9ac306abd6f41f412d78d3bbf3e87e22023b095105043c34348b88c0db, 0x3af08c19b1d36c6f4a1bde8910659696b2d8a1d9a4440660021f2f163d11e2400082aedd1f12f88e0011e9bd37a00211ba135a518d61830948b9061127190708c9f179444e219d784d09e1442d53e6321f31e36ccb0b596c, 0x884e98eb9ac30634ca93bb4507dc1642016a8a51c1f829c12819c498946958ca1633427512a26274399a793a00073da7b4f000eda0a37f2ad128004146fe904c3c49000e84d694635860c2522e224e320e1193e2f2889c43, 0x9467117b5230b07d1ab943e87f1119a71ce835a796611e0020bbb9338670003a135a75ca31ac30683107a5d34e8a51c1f42a635425394450841171a511c8590f08f11e000d8ba135a518890dc7190708cc367467c5e5113, 0x3e8a8cd3aa3000e84d6946224e320e1193e2f2889c424fc83019a5d4700cc003a135a5188938c8384661b3a33e2f2889a7e89423d8c88f00066a24c36232e8cf8ba67426b4eb94635860c478d129cd7914bbf058f011b91a, 0x66001d09ad28c4486e38c8384661b3a33e2f2889a7e3ae6b0c19b18844e847c230665391482c46e4682522f546345a933c6bc668ce3bf7806160fa357287d0fe1a741a599a7c0c64d09994c1987c0cc001d71ce891ca0e5, 0x10eceb92b2cd09a13c2853e6321f31e5a433c7b2a03e82a8ee0008764ae119d763ab421e0f03e8598001cf80100c9d000838e32024053b9018478001b84660e38c7426b4a31123630d9d19f174cf2889bc206708a16319, 0x7bc138708604a2b7200403001055db241239000002020c0180003b48288f8708e10008f10084e09c0021d9d7846d3d68431848bc14f8f01e87d1a780087675e13427850a7cc643e5a433d78aa01ec2a8fa34f0008f0e4aa3, 0xee44f89f0006c5d09ac35a60ca31121b8e320e119066c1a1d88f27477151bca226d3e1142c816b2e17c0363f09a1432283306a1eb3b36cbc2122d981900152833000b2e17c3b2b05c9b111d5e0c88db1bd88e50e19af1, 0x35b12c818f27a47d9c0c4c1610ccf79b73830fe26800478704e080047a6dcdb8004783be2600047a40a2580047a2be1000087b06a0cc0c800a960300047a732028004048f429c0300060cf311213e370fa9dc000ee4760dc, 0x22508a162cb3b8c6602c2f87702ceb9ad84d0a1914192e506a032d9848f814e33b5e1082269f516e7da2742e41313ca1c337bd140daa9d89a0011e1b536a001ea40a8a00011e8f189e0011e0fe89c000ec41d306798891d7, 0x1606de1984e3769c4df8004786ecdd8004783d47a8003067988944b37e6fc001833cc448282677c03de1f9b58670d028a7037e0011e9bf0a20002885087e1400020247a1442880023ad88ac40c800a92288003b1074c19e6, 0x80aabdd144d5bce8e173c5413060fa9033fc615180488368d9e7be78a40011e1c889a00205c2c8447620e9833cc448eb9ad876b2e179dc63300e02c4d63e560b9362674c8a23c515b8385f02f152f080dfbd289c3d4fb43f, 0x6865622a8008590899134783315400436859088199d883a60cf31123ae6b4d8c5263227cfa9f9206350ff1f6744e98591f18a6e8de29854601220da3679ef9e2a0001a238d064530008f0590b20007620e9833cc448eb9ad, 0x824edd208928b00022ac2663ed0cac455000c89a3c198aa000d8c2285902e2ac4960d1522bc5400115e1332283306a1eaa569b15a2b80063e561b111d694a922b457001055dba4125b1580042c8440ccd89bf8a91561331f, 0x828900c698d000edd2099e33c0022d447541170004558950e22cc5b001164c63478b511d50459001049dba3e1291680034384f0a14fc5900115624c578aa0022bc588b30999134d83315c0045589315e2c31f6945622c800, 0xe007b8ab36ea3d478003a8a3d4780087e784dac33700000ea1cf6e8dc0f71e1700784003b17667b0f600084875db41190f29981a81879f180002020f21e4003ba6d0da00045e00917c003d97c31780019e31ad222e800, 0xd61ac00035030f3cf600085e7620e9833cc448eb9ad89ac78f628f660e02159e13dc50c47bde2746ccf080047a6ccd98003b1074c19e622475cd68f7156715e944e1ea3b4fb39116e3b8fab800008f0768ed0008f4e29c5, 0x667620e9833cc448eb9ad8491762f45f86cb65692d01be33e13aa08c0785c008f7224e8f79b45ea3e4561f63c2000e7b96722002121d70f2998f64330d67b9479ea758ec1d71f37000020bbb93a2a3c001cf70a7b800202, 0xee4b716e000dc5b51b88ba001008780f0001b436f36aecc003ba6dedbc00415480514a280076d050b1963000ed20a0e81d00022e43e846b4867be0540b41cb42853eec4004124808f85fb960006c62a43e8b8ca62b423, 0xb83d454c5d533184003d48131740023c1522a4002020b81700006b09d0cce28007667620e9833cc448eb9ad0f07c5d19f22dd0ccdb85187ee04e09ef2dc000ec1d735b1742841d3067988904e36a6ed44c3f2dc7154516e, 0x667620e98387d17194c583c2ec61b4528bec78cf0506903a0b1ad319ef815039653f0a0a2b1d7665b9d31f2719071e505a4ec085429c54870be309b56e70fcc90f7156e4904c533c2001dd3736e6001cb3e086676e15c3f, 0x8669393b1db8570fc2e0a98bb14d4c8540006ee0c8e163c140daa766e70fc2a1b78c518d798e82c6b4c2a0007726c2318003a8db6310004028f02a05400075e2d24e0780751b4610010552023e2885100016b8a908cd8c5b, 0x30805c58ac41620011e0b1162000ea3ba6fa6e80023d3742a4001cf00600c003b935c17000454318a7e119b1850b421b45f28a0ce2931d289064ec41d306798891d735ae320e119746714f8bca0b490e17a478c2c782a050, 0x306798891d735a6c54fc28288c996845886d14a2fb1d33c5142a1f20f2e89d316e3e2c799a45a5622c4271bb506e0a221b47bce04a18510a80022c41d306798891d735b0ce1a051506e0622c4436817001b0b0682a51c9ba, 0x24e00019c368a45acec41d306798891d735a7c83cba274d14cb71f178acd1c128930b116221b44600081a12700073c01002000ed20a8d71ae0020abb624e3000023c1482900041248030058800832630b5c548460ccec41d, 0x1620ce2931d2d6c9a2c3968323862a1d83ae6b45204e37649e23b1e7666d629c3f2dc6de1794353af7a280a4000ee94916e0010da2f99e832384b5c540667620e9835623006bad35230bd319277190708cba38c27c42d3ca, 0x53a6d59a444366a0c9d07911ea240023d1e2299048f1000760eb9ad89d130fb36816514d44800768900848a40011521183336215213ad086d1498e8a46d10ce191277a438e29b920a8000698e541a49c001b184eb421b45f, 0x85c3c4b71438666d5ef04e53acd201a67588df5e7c640008041db7d0008040e2c4001074c19e6225110d9a832741e447a9d0006c613b268b0e5a2a0333b1074c19e62250da2945f16229148c2f5130b878943866f7a2804e, 0x7aa4c002c46faf3d4480072d06470c540667620e9833cc448eb9ad362a25692dc85ea423244e8987da198b715113c28c323eaa4cdbc656683b47738a1da002028b0702e09b54308ca000ea2935260020c8e15b90bdcb1d7, 0x84cc8a0cc3e0a80022a42336316c199d883a60cf31123ae5acf098c0a90c54fc2764d15876b1d807016324368a41500018c67506470ad25b899c6faf40b8e05c6a8987ea4dc51de68b190001d468ad140020203ce2800202, 0xea1d40045f148d88ec41d306798eb9ad744e98f8b6a6e2705b991185cf14b728e1f25d0ff0f9000ee94728e00078628c51001049db241100784003b64805ccb980027423cf93a274c7c5b53715903b40045436308c2a31f, 0x86d17c7cb1f84c681914190a8002131116903a0b1acc340001dba403404440045b8a4c64ec41d306798891d735b18c7685c8be5c8b9b228b51458e33433c141660f93e4e320e1197467c5e505a500a043a8763743e400201, 0x78aefde0c67000465d11f21f20022a0333b1074c19e622475cd69b18b615224c65894c1a1b4521f2c658fc6384c3b59105c83306a1ec6680ca958e4560a8000f0c58639198003b4828dfc6f465001150199b10a90e21d43b, 0x78af49d1c183ea40cff1f630a8c02441b45a88233c688d28390f8058d2002093b600a0140041576845c683a68d200100a3c82d04d1e9cd0aa9090285816c7d4fc8db8d00010141378f0591ebb5484739e7bc37ae16103bbe, 0x2d70020316f67f1aa35c6c0a0c797ac475ea001402810f21d88c9ba0eb1b00041705b1ac0041d306798eba366c60a8f923974506df3bcf8d4000e7b636c6001db2412de5bc001d883a60cf31123ae6b602aaf744b7a26c2e, 0x44cb53f9725ea000199d83af074c19e646c0a91cc1b79ecad1540e0a90e4cd4543627c9f3ba62a253d074668da31c64a188dc002061e169ab162d46d000c7224b4d84cc99a51588cc0021f45c652c700045f3351998e40c, 0x78a4a4c29fe2067d45bc183f4f486a8d324ee8d094663e51b5d30c95ea000199d83af074c19e646c0a91cc1b79e6c42a4695eb0e62a11235b1b9c641c11ee8c9d1f10b86ccda3ca7bc168a19db0d70fdc99c13cf121aec4a, 0x8303a8fd3d2428354070d324ee8d1a2123e45a5d30c967f12606423574c9a138c9000cfda8351368cfc0041576e0380700040411e240001f21521c99a8a80ccec41d306798891d735a6c57a8484608e4c202a724831098d1, 0x85ac986480031834e061e1800d2a13c2854834c00419318ca61332669508e248d3000bd4c60338d23e42a439335150ec41d306798891d735a6c6240483388c11c984054e49e7a0c44e84c68bc5252614ff1033fa7d5130b7, 0x8463e4891ad362e320e3a33e3135d33ca5f4168a91f916f060fd21729c65216c2984a49c000f90a90e4cd4540667620e9833cc75cd8af58323251b02a47306d95bcf1a6f9c11453719071d1c6703a7c5e505a501128b5c23, 0x83a60cf31d73620a915239836cade79273e41e5d314f338ec57a927000bd60caf5000385692678b511d622b25ea001dd2b2564002122d04cd09e141ec55c670000333b075e0e9833cc0a91cc1b79ecae0705487315064b06, 0x7e8fd5fcbfa7ec001fabfb7f8fd4003f97fafd4003ba7fcfd0001cf720e40003ba6a2fe1a88006a28f9bfbf76a200120a406a2fd9a8800482901a8bf56a2001bfa3e7e8d44004177fed400005487315064b068463e4199d8, 0x1521c99a8a80ccec41d306798eb9b18be3e464b0684649d1b0488d68e4c2392418fd9d8c3e8b8c721218d5a45acb7ad019f1b088afd0a0d08a631e38e6e86480047a71ce38003ae3860cad28b511d27461512d41a8b90, 0x84f18217a976848d81522a47306d95bd879e0893319c3d80641d46729ee246cbda706b7ded9702e0000e7b8971200214427873074c19e63ae12235a3949a610151ec06ce4909c3383831c0d21468400069c5c638d3606127, 0xf299c19800066760ebc1d3067982a1b18a90e464c362e0fda35a360548e60dbcf6568a82d4191c2b48cd30624e08933af508053db931c0006c62a0543350e464c3660c49e118333b1074c19e63aeec58e4242d6785682d4, 0x3b08a91cbf683616995b1c0f053d7aaf5000751be31c000751dd37a362000ea3ba6f4e91d29f12e0000ea370192000ea3690a8000d88333b1074eb9833cd1502a4391930d8b80e1832fda35a360548e60dbcf638dbc8cac4, 0x1c2b4a132d0862a7cd88c90a8bd4c1c1d2f0760893a14ba6b51c00b0947dd1b8b50567d1ca36986485c4ea2544ca4d45a6765e08a14af5001074ec3a135a5e0891b163abc151913638da4000332e0ee21b43b362798d6184, 0x224760a33f635af3c2d41b6388e43c1f129e99dbd05004118d862f5000e4a00c3b31908e0c8e15a50996843153f11e2d1b11921520eb693b10c90a38a4ce93a21a966f4da4001d46f6de8000332e10da00bb887663211c19, 0x6f633df037c540069608ab5e2c7a31c4d6f4b04003ba3a8b0560800876999b111d84693632c4a8d6b2dbe000876b4a2e465894b59bd8008cb12965a618d6c30000332e0ee21b43b3623860cad288ebd5c920c6d260cf31ac, 0x404190320007250ee11bb187d1721237b63cb4067c27850a81268ab034851be0004028f02930c00079889146358761e7c1b4720a91b43b618b061f2c10010ecd61d83cc448a33cf8368e415236619171d8b9235a6c464854, 0x252fe0004498cb129ee3f7596984cd022694d36133dc00105c08bf70006b0ec43b3623242a2c16181e18e05a6f9196253a52e506a1ec0749d09e1406449ab04002cb3350edbd8cf7c0b51b111d8a2935948648b4939d2800, 0x86d0ecd89e6358448ec1465826111523909106d1b32b7b908dd8bf80b4c703c14f338fe0000332e0ee21b43b362bd4d61d8582798891463088e4242367b908dd8c245a10a213c1b656f611542d49a53e3383a1b2f696fbdb, 0x7206d1c3fb0004e9c3c0451e7b9c38004041b5fe0000665c1dc436876bd61f37b19ea8211bb1848b42144277f060e0e9d87426b4bc1124fc6c4648543e310d8e266226069788ab4289740c22955c539fd8005ea0ccb83b8]
private def sub_c_0_1 : List Nat := [0x851091912f08326dd9dbf80000ccb83b886d0ec648545eafe0c1c1d3b0fee32c4a596ef1d29728350f603a4e84f0a03224d5ea001fc18383a761d0af50665c1dc43687615211bb1848b4213c287f6de94b24d7f8e1e18382, 0x85f1961d9b1192151fd9dc632c31fc1582e447628af0644b70dbc471c2bc5fc0008450b165c2f8cb0ecd88c90a9074bc1d8224e84d692b546c318e1137f0560b911d8a2bc1912dc36f11c70af17f600165c65876c7d33426, 0x848bc0ee1787f8e1c1901546e0cc000330a8324b83b886cbd5fc06486908a162cb85f19605c3b2b05c9b111d8a2bc1910d059e7722d447548948bc3fc70e0c80aa377f600120bb476f0546692d1a04c1678d000108a162cb, 0x844bc18b98c31b09888b486560020abb6240bd4003926563412ea3b7428e1290003b075cd6c2e165138fb0d00000cc2a0c92e0ee21b43b5eb08a1640b59719617bf8868191fdb1f84d0a1914198350f6030d05b2b3d292a5, 0x24457513afb00073d98b310010b20cc22066bd62fc345e0770d034387a5c07c9463ae278891d83e8d30f311372860deb41f7f87ca0f38774cd90931613e21297daff3ded94f02fb0007720e9d87426b44f42a3e87700042c, 0x68667ccf800859088d02e4592f81c900085908a1a0335eb17e0cc3d5f66357e91f26e35d663483b90998bafb001055db93726e00205c068330b211434066bd62f9705e0770d03435f66b5a63a12247623186b1db0702e331, 0x28c75c4f1123e87e089b947ad07cf93a62c2544be3022b40021a0335ea5c0d6b4c742448ec4630d63b60e05c662488aea2777000216422066bd62f9a0724b2623be033e2916b95a23ebf5c9000828ed11f24076e420702e4, 0x226e50c1bd683eff0f941e2444c9d335a2fc0b118a38476e48000335ea5c0d6b4c742ec8891d846c5e0359838380a8f922a472e989b2fb0000cd7ac5f868cacee42c8445c17db9231838572426592d0c522d72b447cb7bb8, 0x5aeb320cc1a87a4dd7e98a54aa718117c000ed20aa4119ac0800414482628c5000066bd62f9632de47cb83b828c75c4f1123e87e089b947ad07cf93a62c2544be3022f80021a0335ea5c07c9463ae278891d83e87e1a61e6, 0x8becacee15a5f6518eb89e2247d0fc113728f5a0f9f22444c9d317e4625f0d4ac97400dcad0004040dc1b8002b4beceb8335eb17e1a32b13c7d1ca41f28c448f31013ee5c089bd63e4e98449dc8170b2114247c0291c917c, 0x3b902e16297740bed703a00000cd7a97028c75c4f1123e879889b94202f5a0f9f73e4225d33a00005ccb942c84509888b237240008eb622b0c086faa42f80021642286856a1443162eb24ee15a0010b211434066bd4b80f9, 0x8350f555bff001049db08a114000523e05aeb320cc1a87a26c9baab54a629ff000824edc4d89b000291f01722e6b5dfe80082adfd2093d7f600205c228680cd7ac5f2b4560b936223a5cd781dc2f8e49d03e0148b5cad000, 0x1c30940043a7f702e164228680cd7a9701f317e123e07faff88f96f2c6229ffaca84cc5e021463ae278891d83e87e1a61e6226e52109837ad07d143fc3e50789102c74c8e0bf23b0948c5b2132808001dc2fb68701000419, 0x1f27c5d01f43f90122a00076d0484208574701000146224799ca10183e7dc44ba00010d019af58bf08a1640b2b50ea0242586cb24ac3622f8ce9d015a001098d0111832c8e1b000066bd62f91f2c65cc452c97ff098d02ca, 0xee8ea2b556a00019af52e03e4a31d78a8448ec3a63cc9f8f91837471852e82c4188a10a94e2a432c6521119400019af52e1151d31f2746518891e63069f9a61d73b03e514a3829c54c2521045c21e308003ae0cd7a970, 0x9086d180862462249321256a00019af52e07c9d30ca35ad3089178306e84ec0f945a8d8910850548391514f10a00019af52e07c9d30ca35ad3089178306e84ec0f989c40e173c53ea484bf418460ad42415045a83842ab5, 0x8c2000ad434066bd4b80f98bf0d964ae02b0d897db3a51a518eb912226f58f93a63e2e80fa1fc8091b00015a56aa35cb29019e385504610000cd7a9701946b5a63a1224760bc06b307070f93a656a7d8590b73eb12c42c48, 0x8b0a70678e15411b00042352f16166c268504454f98c31ad22370008471b14b9e18b0b3613428222a7d9198c87d1b00042384ee5a360e15387862c2cd8d8001cb4278470fa2e2a064633ccf29c59a786360008c30e21cc6c, 0x3dd07175a8f3d47ca134278500dc88ba65dca5d4f9eb19e384f081a31a7b1d82fd712414cdc5d5b4588bd3536625345020d1400011e8a0140001db4142c4588003b76fe66ccd800768dfc8290500108e3616b8dd09dcb2cd, 0x84f0a0a614c0000cd7ac5f53e635511701f2518eb9123b0d313f14c4ba0611c2ae476485edbd8434f68a6000066bd4b80f9418534a614c000ee96014d001049208bc178000cd15a874ad611c2f8680cd7ac5f2e075c35afb, 0x76c8f51f240824420700ce2fe579d1af71083f4a62a85202fca680082adfe0a3b41983795094c00056819af58bf1861d42f846ad63619a140761d09ad298a5e13b9659aa720640019e385528a000108c19af58be7845e2cd, 0x478739211af392dadb91da2ae0020a412482eda0a9571004715311b000dfddb4120fe46c3f800828dfddb4152ac46d5091b001055da4144808f1008e019cbdc960522c40020937f76f055dc8912580b92792c0010560a3b4, 0x76e905dabba4028f20b4137728f4e787f7ba531648e05502fdcb93d210c0cc3abc2b2b2897ab8124a408db175eec6c290fb4a8ef54903b038d1031278096130aba3f39a154e424240a6b8d804d00295c510010008f60b417, 0x47aee60ba3c76b051db24076f049032070fc8102a84a47009de582c42a1251d20c45e8fc2c2421c0338801f43f82d45d1f73f63fc9cbbe77ef00949212fa8d4a69702b6211541621260040e00076d055bfbb48289011f412, 0x5ea5c07c9463af0a8891d83e8798d38b5306070fba370160b02600047b04d1e416402f11032070fc8102aa3f0b09082484a45e8e01382c7968310a228038eed04a243fe7dc6c0b51207e1089550380020abb482cf1209a01, 0x76d055da4146feee51e3ba3a88f46f0cc240e982aa0539a9082c20739c810700ce244540a8a2d0908c0bf3c51fc134fb0b71207d5090ec5e03bc7936c14c13d2e0920008f609c164028f03f05740e8fc3e8fe3fc13400033, 0x5281c1522a47253c230487ae8b50704f440418fe9f51182480024082aed20a37f40304e0bbb9478ee8ea23d0aa8150207e40e1206f0cc1c03387f1f616e7d4830ec446bc04e8ef1e4861b60a609e9702780048105900c13, 0x7fcb5c5e41a522130003e08490c4ad434066bd4b80f9846ad57829f84ee594842f538784261ad5f6ee1a6340225014493a60980020abb647b0591e413402f1ddcc172405c0f8ba33e4148e49ca4848fc2a8924088151387e, 0x3cad461fbf93b6e409780077274c77800760eb0f98a075c298f53d61d80020b9d214c001d83ad3e6280000335eb17cad04c23e58c452a27ff0e21cc3a84af80522ca523168260002b40cd7ac5f140f805204c8710e5fdc3a, 0x28c448f31833ae7601613446e4689a0005c0b9213157000fee1cc4a8ca0cd7ac5f7c02909ebfe5ae2f20d29129a00019af58be291f044a8ca47cb188a7fea456545a27a000b80f91d8a3cf73aa75a1ac779e93b0da9b8869, 0x10491f0c31860020ab7f27c4f8004146fe620c40007f70e625465892b31918d71d106955aa51787240044a8cad8a13ac9360000264652ae56946a9072c6b8000335ea5c17d946224d322a3a63e4e8c9a2294704d4ad000, 0x6b447c0004c066bd49788323e20c0040b7f7124c413e172a9c8f800824dfc5c8b90010e426465066bd62f97029a6b8678e1360a34ad0ca5c06b613111742760359ee83872441a8f3e447cb1ba65567add818827c30d56083, 0x35a518891d73e8404fbb9483e7e0c1bfc8680cd7a9701f2a8cf897e24ce8cf915024447d1c23b0948c51b93234ad910b03713a8948f8003e4e84d69d73e8e520f9462249f8d61837f90d12e82c4268dc2522f2d48b0cb01a, 0x17302e1604c311124b80f93e84048fba63e41edc641c746568ed8610c0f561fb938baf7a069e70dee11399e97c0e20d81ae5866b8003a189519612158036b251c03935c0010086f0de000e7a5b2b40010107b0f6000d63a1, 0x392044c4a6a48a2445d2e43ea86420102176de50d83d0220020a3b46feedd1f2408244207019f122a415d0bf392001d09ac35a60ca31124fc6b85ac353ee02d2e82c42a6b8001ac306ff1c3ba135a518890ca3ae0cd7a92f, 0x82d055db20178e8f4901cd484721d21cc74ce8c2905540a161039ce4085fc9118044e8c01515d08c8a9eb94f26c83a020111ac3f50f83d000ed12023e82c8f100c136feede093b947b05cea05540a7352105840e81015108, 0x7a8b4240474608e49317e0500a8b0bc5796f31138fe09a3ed063cd2a04c8fb16a16e240faa122042bd121c927061d1581e5209144a02d5c80a0002416fe8f9dbc12402ee8ea091170b904a24c58a0ec0f37703c00209a3c, 0x98622254658930d0b80f98bf091f03fd050b0d7242705ac5da5b408acee1ff16f05a001dba3e3420b4003b448104e0b41576c805e223c47a905bfc1447cede09417240735211c8748731d33a30a41550285840e73902108, 0x2241ae0e17086a7d6258af18e86d0692315e000d71d83aebee05c2c09912a328335eb17cb81b052eb802383722286d660af2f62bc001d45d02bc003b448241c238007688f88583d0006b8ec1d75f66b419af525e2e605c2c, 0x15e001010680d0000260335ea4bcc44658930b2058b935c760eb86b5f67ba0e02d36055d7003d850a61810af54e358a582d00073d5b8d600102c260335ea4bcc40b98930b0169b0586068d71d83aebee32ae006f074c19e6, 0x28c4487f0007426b4a31124fc6b019af52e03e4fb9fb01653d2ea0c1fa00019af525e1301688356b195469b033709db13965200f5689703e4e988f9d83ae1ac3c9ee48a5ea35a2d1f600232b8c83876c35c2b3b01a1de246, 0x8484bcc40c3862e59549703ae1ac3c9ee48a52dfba2720e0004182d56a132328335ea4be2f97051ad8a13b961626c14819b19e0f558ad11ae2bcf90fb74c408ec1d70d61e4f72452f51ad168fb000e847e9ad1fc408000b5, 0x66bd4b80f9242f00260d1106001af3bf09800019af58be5c02646589420c16ab51f6f80522908351696baca1142bcf93a620e7608582d00047c8110b000130168335eb17c7d8a47c112a3288356aa420d2d7115169650af, 0x2e07c9d30d23b1074c19e622475c41a0c3088a91c95124d0dc2420e45a5fd0fc4b3fa7d4460fb0000cd7a9701f2e84d61ad306518eb9124fc20d0625d4528e00584a3ee8b87f1f43f0349ca3a33e235492ba643c60469000, 0x17642c004171762ec001f189ad708380005b0cc270335ea5c07c8d23b11a60e9833cc1a8680831f6831d19840307c5ae4532b8f14680003a8db8590004021a83500005a348ec1d70d66b60e0fb85c2ca271f605a00019af5, 0x62001010310620015d25672c4e00020209a134001d883a60c16c330d42c82d1e622475cd68d009c0cd7a9701f2f1490a0c308060ae23909106d16a3644041dd187910a4890710b16e230fb1fd20647c001f55163a522a19, 0x66bd4b81f274c7603cc1d306798891d735a47e271f616e7d62582d8661a85905a7be340a1bde1f26100c22a47253ca884826c89d0722d10a574bf90b43688c4ea1934a4e21640b68709a13b475843860c8df8189b967031, 0x8364c41aa2a4600a8b089044e84ca842142431c144242b042e1142c5c0c5cee02800091632c2f8b2baccd10b001074c182d8661a85905a3ae6b5ef8d009cd001419a858d289c44905000019af52e03e5a1c655c00a014000, 0x2d4f3d1841b21600019af52e03e4ec1d735a0a1d1c4d3e20b619c1d3061a8f304e0307b1063cf8364c5b30310007620e9d735a60cf311223f138fb0b73f213416c330d42c82d0d009c0cd7a9701f27c83cba6062831e794f, 0x5b0cc271437bc0cd7a9701f27620e9d73066b4f306a22447c26c4e3ec2dcfa9f98960a047ba32747c492ba62a40c483960457038af236437120140003cc448d99ad89a41dac1842168551598b20e000d6b4c2245e0c1984, 0x3ee2407f2112b42f4a580040218831000774f9492800774f908f8007b2f88838007426b4a31ac3060cd7a9701f27c5d30314500b0afa3845c12818800066bd4b80f93e2e99d09ad28c6b0c19242a68b91484a2c08bc18800, 0x7464ea218310c10c1c40ef3d2eb083be323e495f30622968a01600b3ee3f8ad40b48a4e2328d00000cd7a9701f2e8cf8ba635860c4793a0c110dd09ad28c448651d724854ca922e4521292e82c45e8310a97d780131779ff, 0x1a07ca0f3a63e2409c11f43f10c1ca1012a0488a8b8183e5f877a2846e4682513b07089518b65352340001ac306e841582c458d6cb08ef0000a0d618305b0cc34c6252ce84d68ca3ae518681437bd14019af52e03e62f88f, 0x438874030060000b61984e286f7819af52e03e4143a13581a4d698328c3400c0ef418485e004c79a8ec988354700b11414b3e5079d33653e20a0003c47983bc000287426b4a31123ae0b6198698c46b0c184e066bd4b80f9, 0x5c0cf21506900066a1646d59b1706fb4d1de00232c4a5c097dde0d000094819af58be6361218c7426b4651ac30634814426222d0416b48893195a69578b03d562c3f1561a40042884f0b0b2a4d05a001dabb6824ef504a0a, 0x2703c0ab80039eca09c0004a40cd7a9707426b4eb9f274c408fc1501fa7d1ca41f35860c2522f120469120f92fc36c032384ba83004211426544b522c32c4889da3128c44880a253530860f0ca1a40a0c64242b01a4680ef, 0x68e4b803000828901dbb7f8249060abb41bc61c4992e51a2e14baa419a4b8004278509361640b5851246fb3c52e770cf988000d00abb432b51262c34a2ae001a1c498cab09704328990ccad0003350b1a54491bf03211aeb, 0x10001290335ea5c07c9f274ce84d69d72047d1ca41f2fc3f4fc0db00d084a89222a0518891013e3078651ac3063481411a0944ed12a2445e8e1189a9120974b520c4268b0041964221a4abc263100b54b361854b9070be0, 0xc001293a14708ed0409d35a518891ac30666a1619d57ea5856c5a88f1715924e5882b400157682af0568ab3122b4001d46f26240018c1c2d29770df2ae001291ac306e84d6c260110b216abf52c1a400347678386152e4, 0xd2001a1b3c8490a9700690000cd7a9701f27c9d33a135a75c811f472907cbf1f82a2488a81462244047e9f183c328d61831a436e1080645c8dd1302b058835162382c28ec4ea084620410b13234a1a456b43679092152e0, 0x83e545161612fc4891c23b4628689904a45c04034c273104b96114d8162b4003b9024048000698922b5a5340335160ad069001090ac0d015a000d61837428e0251ad28c448808698590e456c2344ca2ce4a8d1dee5870a90, 0x84d09c568088590e616aba52d091ab28d854018002527426b4a30064506b0c18288cb128090ad8485612f8ad000948d61837426b4a300645004a248281a432819af52e10787c9f274c7c47e9d72047d0161f82a00ad06b94, 0x57908a162e068ec5e1d44736cbc40800035a4d114a3826a020002527426b4651d728c6b0c18d20500cd7a9701f27ca0f3a63e23f4811f43f0e50a81222a307cbf0064500ac1620d4588e0b0a3b09482118a1a45c4c808069, 0x816340001cf58e1a4003a135a518d6183066bd4b80f934e3f80e1f746e02c1601c00023c9d41c71875c080698627261d42f5e03c0de8ad286181ef01000073d378ad00092a13b43334d29758df0d2000c64242b092a13b96, 0xa61ddb38040008f9bfc14768f65db415478805203b7824420700ce5e0378ab0825ae425f0804240c25eeaa80a424c96317008001da41447ceda0aa416ff0486f1872b22088f2c55542e068a9010400232c4934a04834a45, 0x3a8ee5bfbb78248f500b7040c81c3f3bb3fe8102a8454708bcb53c90b09091f9f716a7e0162282aa8b11b849436579ba17b44a4fcfa0db04e2cd0a9856ee4204308e43a010d78eb6f2708f39a26f0b942d8912c434498a45, 0x74c75c0e1f47283411423729654c8d3de45250d2e9db4188e8020040008f11ec16826805032070fc161212040aa8fddd9f716a7e0599ff08a8bd1c0900588a11b95509289002209422360020007689011f3ba82d04e0ba3c, 0x62f28898108ca01125269360ef0020004a40cd7a9701f2019d1c433e3071d09ad28c448651d73580a0020f037c7d0528fe4bc01000252050349d09ad35860c65006066bd4b80f974710c0403128c449c641c3e2f2889810, 0x46c6020702a4608b09b0080000cd7a9703e4e8c021d883a60cf31123ae6b47c9647644ccd5a3681c0a906a3983106cfa9f9206490ff2332fa018002520500cd7a9701f2e84d60d235a60ca30ca224019c641c7467c621808, 0x3b1074c18281bf03166a630681480025272d09c021d883a60cf30284d30bd362eb8b11594e0cf1c2a941a0174720c40038371e7740e000066bd40300874c040000335ea5c07c9f1746010ec41d306798eb9ad2c8ec899a2d, 0x2e07c84793a746e30894058be2c5b11d735a0a07c853068d8cd99b47bc50cedc2b7aa7c206b843d217d478a67521743bc2f08e97d234220a400213b625d8b3471c6d6946303b80039ee682f80040217c298004a509db1004, 0x80ae31e505a00c070188834186111c84846c1482ea633c29682801d0e4d762995c78a0c400252066bd62f8b172cd881442f08e97e25422870a44678e1540174002520087620e9833cc20d0618447214a0d84800c16819af5, 0x5d666a2c45633ca70678e154a62848ae0122001cb4276c50ea32aa08447718baf167a1dc488000ee2a61985236adcc3b8008566e8db8528661dc0023c3721480025272cd88021d883a60cf31123ae0a019af52e03e5d31f2, 0x28676deac3f727034e0b846be7a61305f736a3c3e0ec17292c8290e14a018003ba5c2294002020f81f000252008760eb8335ea5c07cc5f84ee58189f17463ec0409185e1757042c8731ad4823619e385fbaa0062001cb427, 0x49402213b961230bc2eae08590e635a9046c33c70bf7540018002520087620e9833cc448eb9ad0500cd7a9701f20c5250831f71a50638c11ee8cc213a3e28e5d33ca0381220d8060b49561640b4b014c1a363366170da3de, 0x8d6215c641c746f28f88830009481407c000010ec41d306798eb8335ea5c07c9f10f0e8c030080908c11c9261126101522706254063a120be0012921306200129085010001290043b075c140335eb17cb80068387c87dba6, 0x20e98f9405719071e505a107089c925f875194ee32b6be1dd9eb1a2c60180042884e90d26c3a106002144270087620e983066bd4b80f90f90b21ca4d0b420c030790f0e320e3ca00c001290043b1074c18335ea5c07c85a, 0x688304489152e0d0000043b1074c19e6066bd4b80f9242539e29fa09a220448004a4010ec41d306798140335ea5c07c9840448e53603406800232c3a679164ee08500001819af58be446144260087620e9833cc448b807c, 0xc0002f8060500cd7aba60087620e9f53f23501a0004a4010ec41d3060cd7a97074c7ca0e38c794168080280690bc2eae04870b0140004a40cd7a97074c7ca0e38c038e8c021d883a60cf311280a0422faeb33516170085, 0x690391b448090895180d91208482e8004a483c1a000066bd4b81f2746010ec41d306798891d735a0a05b9f53f2350140000087d8fd0d5050000021d883a60cf31123ae6b419af52e017dd30063e40a1d183416e7d8fd0d5, 0x83a60cf31123eb12c19af52e07e4a91d735a40cff1f61f27c9d197d78a17444153050e320e1f179416a028068490c43e0103080a88585f06289d15999842d02264331829361640b2b42240025242a17c0041d306798eba0d, 0x306798891f58960cd7a9703f2548eb9ad2067f8fb0f93e4e8cbebc50ba220a9828719070f8bca0b5014034248621f0080894721220da3679f0391599468113219c321229355d14d112000034240210b20595a122000021d8, 0x1220012920c112000140043b1074c18335ea5c0f938c8383e5d19f1794168f311280a01a121d735a1f0081f53f312c819532a47f8fb088113098489882c08ae0715e46c86e24028000019f00108730e972091000010ec41d, 0x72ae64989e962a2440020177305c22c41440418228004a43ec1a0000087620e9833cc448eb9ad066bd4b80f93e4e8c140b78307d8fd44e206539e91fd1120d0c223909106d16a2011824454828000949070a9000ed20a80a, 0x538478402dc05c0011e3b482890100bb976e8fa0aa4176d048700ce53e2fc498550948e0751080824c53a02e0b6d188536a3e2e984aab0538478402dc05c0020bbba7a8750e7bb970a744a1b6c6dce18f1c0a6dae2dce9d0, 0x8270591e9cf76e8fa0aa4176d049032070b09083f2040aa8fc6f0ce1983805d29f1e8bc0d78bf126204820b53f67dc7f9013f82311709c440ef42523804e8309ca231ba420f91ca63acd8613853d42443682e744254982b0, 0x4028f5dcc1776c901dbc1277aef9df8de198380670550fa8fd039ce0ae72822a2f470c1c1382c4188dd0abc00926151d23552a400fa1fc1682e8bfa1453e0b8408931e83958eaf9262124003b5772901da4146fe8f100c17, 0x902a5168082ba0442780a0520010100a014001dac1347905900bb982e8f60abb477a1250207e0ae81d1fa2d46c158150294848a91c846440418fe9f516e2d8461f63f4f49069540148380500082aed20a37f76a8f20b413, 0x2e03e4143a63e2e8c1a0043b1074c187800c798891d735a04116a360106009117f2bb0381523045853c5481109e02804000066bd4b80f9050e98f8ba3068010ec41d3061e0031e622475cd681024654113c0e0548a91c94f, 0x4040780f000066bd4b80f9050e98f8ba30087620e9833cc0202423905461018829460498bf3c509a75cd6c4e3ec241090c744e4485b9f98427d4b08068490c43e0108ca248428dc8591ad7824d8990ca198110000a419af5, 0xcc020105ea760b845f1f3074eb98335a798890067c0290143a63e21e1d1834052022240484608e4bf1263080a8b0bc5112f3c18a2709b138859f616e240faa127a231c0722b02272624c4a1040796ba4527b1ac02000, 0xd1957c97035860d8c3090a0079342480429d14b0591da0a00043409d0cc0f00000833c0314488f0f551422858b28ee3185e6c243b81100033e23c3d1804dc6bad3020000a311254672c8c80800111e1ec388730e965006, 0x3b0e84d69462245c07caa38be040d60cf00c51223c3d5951940898d5f20a089c2a3e869c7f1f7016974149933740ccf6828000751bf0330009490a0290000122f98d87b11c67aca85e58c742d333cb38f094431500152396, 0x28911e1e8111d058cc6ad75f30bd67400066c240f02152c59476a370b20ac162784700891d8294100840000419e018a22744a0084108002e03e4ec3a135a518891ac2270a8fa1a71fc7dc05a5d05264cdd0333da0cc00004, 0x50000021701f27c5d19f28be040ec1ac30633c0314487a0a2160218caef1302500669d01a1ef0cce09b5430042001c3b8d0ca0d0001701f21d83a9ba06600002028858668ec3a135a518891701f2a8e2f81035860c67806, 0x11511e1e96b6470b0589701f27c5d19f27426b4a31125466b0c18cf00c51126846092e1dc686508c000f781e8a2e84d694635860c280660e8cddc13382e2124001701f2a01408760ea6e8230003b0e84d69f17407d0fe404, 0x13611969b2308e669670210000122f8bc16226c451701f27c5d19f23b0e84d6946224a8cd618328911e1e96b80114591ab60501194b1651dada91b8590589451c00b03c0e4371f763ac507f3c63e87e1130db08c0022f89b, 0x9cc086fc2f52012550b0377909027a4f4be158f885770e0d1fe07b0a8138001ef0cce09b54300ae001b436f0c4158000cf87b1962526009e000020cf88f0f5671e1236a702484e000ed20a0e209200067c4787b17c1088a, 0xe800223c3d0b016d9106d00033e23c3d8581382c05b0ccb482484e00116ccd4390cc198000041a619633449800d3582c470cc00093c593341940041276e2542d800824ed8420580000121619a35860c67806288ab5b1396, 0x102000023f30f81f956c3151b0bd4bad93c22000000484502c3f39656d0c56a29785e1f8000048170895c43d19eb594e42f0fc0000236223b08d5b40b0f800211ad97c0b720cc3e0ec001db4142b61d4000048caa85791dc, 0x9c000ec3a135a0206780688f0f41084e5941b43a0490ea2441080085e33e1e8815b8216288910001f84240010a002058820fcc0842000104f816ca976c4208002dc53906841000008fce1d42f0ec7860008072cac14e0cf, 0x35a0206780628911e1ec5f08c040088e82c663569a9f33c2496742f0220006780672c2c5488d71d0a88490008be33c0314488f0f44509b162b4c2384609cb394f99a844c8c2300031a63067c4787a2284dad369011ccd2ce, 0x7947c44980000833c031448945ae112f904317c0804e31aa88490000081fe110580b6198108000080861101108c1fc2c05b0cc044000048445ac6780628911e1e8490eab496e05b85eab54839608c00010c222d7128ec3a1, 0x4c42bc0000402033c031445f2138c6aa21680000245f020248678062890320016f6066344daf25e62545980000833c0314488f0f632aca77813d3a05003ccb984895136000b80f938e254dd0950008f0e3095000e320e3a3, 0x87a5c22f8f974c1ecf938c83824c898b316b0b1653188ca6d97cb2b2b02cc000040202486780628911e1e8b48cab28cd3bc59c13d3a04715eb5e1988a0c4941b986716a001008670ce0020e38c3b70ac3444a8ca2bdde08a, 0xb016c330b6000010491ac306e84d68cf00c51223c3d858b2836c2f3b81d1673188ac1405aa6462e079d9b0c4e81649d08f83c150649b716c00002427850ab55b40b16a00002092022761d09ad28c448d618319e018a2447, 0x1662d88d86d0b016e160660da000020b3124044ec3a135a518891ac30633c0314488f0f45b4498cab28cd42c778b3827b026066321215869a97c2d81e0ac93d8644361215c898346381ec5b00000833c031445f25605b2a1, 0xda118b80f9022e98f90932266b0c187b8be33e1ea675b8140b7b2d65c25459800008761d09ad28c448368462e03e408ba63e424c89c1c71833c0314487ac25969b612200067c4787a118248755a4b584885b08c00002092, 0x28c448368462e03e408ba63e424c899ac3061ee2f81019e018a244787b1944daca2de228cd42c7789416704f4e811c57c330c419db98670001b423170022e98f93a31f276067c3d122f096b0b385e244001d87426b4a3112, 0x2e03e408ba63e424c899ac3061ec6780628911e1e8910ce26c4ab0903c1dd3a3182ca8b91b95f0ce000ec3a135a5188906d08c5c07c81174c7c849913838e322f81019e018a243d5e658cc6b2e5e06d84d800008761d09ad, 0x224044368462e117c7cba60207c8499130cf128b5c221220797818d09ca880880000819cb58770da118b801174c7c84793a3b06b0c187b19e018a22744f01644880019f11e1ec56604b383b800008761d09ad28c44836846, 0x2b06302707f85051164afc55466a24c5a69a1b40000409c1fc8d86723b0a16499a694b346f867000010272a85f309cd8449694668338000090c6122a85f309e24b4a607158270007690540380700033c031443b0e84d6946, 0x1d4af1700da0000204e0cf1961794c1b90b205af25bca5e13b96686a70c60cf5f8138000040ce6303689184d09d56c2c816d1d5b4498acd343380000819cac18c09c1fc8dac93343bd66c49604d3582c4712200002067, 0x79e225e880e4570842706d0be5a5128d92768c04831f8945ae113268ac2cccc82465493c2d2b422cb4218c241e5191d88b3000c7e1116b2e012457ad05830bdf04195b82cc001d45ce2bc0045680426c0004922c399d3091, 0x22475cd69ac89c7d85b9f589686c2423905489cfc95509a42cc23cf112f440722b8421383685f44a245f98b35a10b235c247ecec4598000091220e9833cc448eb9ad359138fb0b73eb12d0d8484720a9139f92aa13485984, 0x19e99d480501b8cedb002004000100841166000021d783a60cf30484720a9139ad2246b2271f616e7e4aa84d216611e78898907d5e880e45712d12a1b84217c2706d122fcc4d87c16709e142ad56d02c27000891074c19e6, 0xb4f382830a65b0f43f000009074c19ac6d4dc53b85a6d6dc8f007c00075e0e9833cc1211c82a44e7e610bf30410018107681620810000008fccebc1d3067982423905489cfcc213ea4483e07e49e16a3588072cac21ec47, 0x1720f01e00039eb745c800833069628b80000120e9833cc448eb9ad5e4c06318b6000010eb9ad83a60cf31128906b2271f616e7d5e8848472611e784e3502cc44c4b44a3641522701c7e61085f0404596f0910fe1f231b0e, 0x7a20391587e0da1fc8d84e3502cd128d98424596f07c16d18e24c6561c16927c2c816a99810b807833d852750a00f00041d306798242390546101884d35875cd6c4e3ec89c890b73f2554fac4b0bb1210d80511201d65260, 0x8931943e40b49f1ac5b0b9000011cb91d8510c5648b60000108daa68acc083e2976c509d6687c00001218c247c0aa14e3960f80000244883a60cf31123ae6b4d644e3ec2dcfac4b4361211c82a44e7e4aa84d216611e7889]
private def sub_c_0_2 : List Nat := [0x9c000430582e00f0000043af074c19e60908e41522735a448d644e3ec2dcfc95509a42cc23cf113120fabd101c8ae25a1b842138599a80fc1b41e0b9602a860587c1be9240b8148ba00801c30004001010140280000207f, 0xfc0162d89110d128b587685e2bc63c2011e2e49d0ee174000e7b3517200165c6585f08c3b31f3c301a1332210c0021142c8aa2456587e8ca1f80042c844798891ac37eb2c2a3f81b806a1a2f06750a03f0000b6258d43a3, 0x896894aa84d216f3c44bd101c8ac2ea1b0040f01884e0fd08c938917ecb05d8c24684b405f80083a60ceb9ad3cc448d644e3ec2dcfa8484726102f82a44e7e610c48896894aa84d216f3c44bd101c8ac2ea1b0040f01884e, 0x113120fabd101c8ae2585d44a86e1085f0620081e04e0fc2e8cd46b17f124608911a6d363345a88e786002a50040020e9837ecc19608c10002ea3599a83a60ceb9ad3cc448d644e3ec2dcfa8484726102f82a44e7e610c48, 0x4a4b18488000081fca60b60fc0000241d3066b0eb9ad89c7d8f30484720a91391216e7e4aa84d3eb12c2e984062008d891918e1e610c2c8d693c270003af074c19e60908e41522735a448d644e3ec2dcfc95509a42cc23cf, 0xff0f6239446302fdd9b171840000207f174f745faf9593090608004045d45f80023b0a218ac9174000d89193e41e5b441d1222e22ec50287035ea8ba31ee294509100001153456236b162d396156b099f158034a745d000, 0x1f31210d85f216f3c44bd101c8acb480584201c100490fd02c48c491be3046e0cc040000020cc23af746600000846cd89193e41e4ebc1d3060a913c21308f3c612fc318be614431674328e2949510330001cf5b632800004, 0x81646cd89193e41e4fa98479e798890c185e370612fc318be61443159ace86545638a5255c25c72c3040000423af744880009d074c19ac3ae6b6271f63cc1211c82a44e4485b9f92aa134fac4b0ba6101880236246463879, 0x62f3c44c482246b0d684d89c42cfb0b73ea7e625bd100f084aaa1b0ba03802a2b0046c5b79190f231c270200da1fc3f40b12230624c651702e85fac9848f81612ca72d11dbea54004000020913af074c182a44e7e61087e, 0x3cc1211c82a3080c4eb9ad2246b11800278a614ff1033eb0d4a63cf872014338b308446403800009074c19e60908e41518406275cd69123588c0013c530a7f8819f586b0e635a4f00a000021d783a60cf30484720a913984, 0x3ae6b4891ac460009e29853fc40cfac352982443f9fd8300a6243cf11289c5b9fa01c8d0b48bf00a2d96482084309224b08574138538010ba0012904e09c001dd2bd09c0000214c1221fc5b2c97f7091818200000120e983, 0x3ae6b4891ac460009e29853fc40cfac352982443fc4879e225138b73f40391a1fd3021743cb8c838464bf0b379416853c2706caa12fc2406c0000214c0cf0e44887f5920821244968629c0000483a60cf30484720a8c2031, 0x1661088c8360000120e9833cc1211c82a3080c4eb9ad2246b11800278a614ff1033eb0d4a60910ff061e902979e0d82a1b12fcc702d0b855109c538b300a00564c4f00a0021201a4be2e00000483a60cf30484720a8c2031, 0x44e6b0d6912460009e29853fc40cfa8b73f403a0c3d20520c61a87f122530038ba00b1541b0bf0bab24104247c11255404e72c004212bc1e713e0cb210a90ce31c0536acb4028004a45b8210003af074c19e60908e4c23cf, 0x79e224152273586b4891fe2067d45b9fa01c8d20c3d20520c61a8050da01df988109c5ae1c076604201cb2b052033c0280009cf816a28d6c4138002d652106827000092394b8007000010ebc1d30679824239308f3c4482a, 0x1700000241d30679824239308448eb9ad3588c0013c530a7f8819f58300a5e90078705ae250050540c4fe88c0b6258b808f55e4e9790b90b82e00005810e5c07cba62fc1740000483a60cf3048460009e298589075d1c984, 0x852109690260480ed8e05a04c001daa3e76f049dd20177a251492440760ec002d24cf169be8420840021c44a8330f8608008711280141d306798891d735a6b02423078a614ff1033eb061e92393080a41503186a01c5c065, 0x830f4814bcf19e385f02fc54001dcb042128091330357be1a96827512c169eb0b206a000b82c10b62500025251c1080016b871074c19e60908e41518406275cd69123588c0013c530a7f8819f586b1283b42f18306014bcf, 0x4720a8c20313ae6b4891ac460009e29853fc40cfe9f511816c4b0f9746e320e08f3e31349d3ca1721682e26a0a018d852742881a800004895074c19e60908e41518406275cd69123588c0013c530a7f8819f586b0e211805, 0x54610189d735a448d6230004f14c29fe2067d61a8b80ec09a1783504c0021c16b8940160e9833cc1211c82a3080c4eb9ad2246b11800278a614ff1033eb0d43b42f04c16c1b1700d40980000406b0e0b580583a60cf3048, 0x8660681a80083a60cf3048460009e29d735a448d61853fc40cfe9f500a1741323930906014c4879e2241522716e7e8072342d2f481889c44c03624b0600eabe2bb3f334034003b4828034068008705ae2541d30679824239, 0x3fc40cfe9f500a1760c3d24726101482a0630d4f88787467c84b00d06b0e61dc5b00e0340000483a60cf3048460009e29d735a448d61853fc40cfe9f500a174134187a48e4c20290540c61a86500e21a35b757ecf39efbb1, 0x6c0380043a87263212158340b241b0000090ea0e9833cc1211800278a75cd6912358614ff1033fa7d40285d04d0e45d3fb4731541b3035ee05ce2a7802e000038244c2194000f983a60cf3048460009e29d735a448d6185, 0x308224d985c368f78a19db87ee4ce094a61405c0041d306034029d735a798891ac0908c0013c530a7f8819f54720a8c203174c321c641c7941680e4058be7f42e82679e225138b73f403a0c3d20531221cc3a0cb1540b86c, 0x3fc40cfe9f500a174132393090601482a06223006ba6191015c641c11ef289d05a01c05c5c86a3c3018122806ea18c068000d42e60606a00073dac86a0000120e98335875cd69e62241211800278a614ff1033ea2dcfd239, 0x358614ff1033fa7d40285d4720a8c203186a0342d80e0cc0340000501a16e0e9833cc1211800278a75cd6912358614ff1033fa7d42ec187a48e4c202900e0918343b06a0380000483a60cf3048460009e29d735a448d6185, 0x3af074c19e60048d815239836f3c118222320140041d306798891ac3ae6b42423047261015031004f14c29fe2067f4fac1886a0a5e90050ba098069700b619803c3b10c25235bf60040020e9833cc1211800278a75cd6912, 0x1b20601d0370d70d03242709af68fd2327129e5ed89d0a7114c28236660380016b3c2b5217a9b0460012919c02e0021d9b13af074c19e60048d815239836f3c70c197ec99d6905a080b118e3766e67b4070004a4f6006800, 0x1b20601d01909af68fd4333dd071ed8377006151902307ab7c4ea9e3d60340041218a08c000043af074c19e60048d815239836f3c06a2a3586b42a0c93625c01104987626c073dc8b90f9d8c235a50900b8cf4ccb4233954, 0x7c0a81d880d5a0999cb0170300e80cc672a8366199ee8387e81b92f3e48c86183d74c2754f1eb01a00024c3b01cc1a1189b3af074c19e60048d815239836f3c06a2a3586b62e43e762b4a122d084f1805a82202e99a33954, 0x82e5001180001c0158343b01a08e0cc3e01a0021dc1d306ded692677ec05c2d02300075e0e9833cc0091b02a47306de7840588dc9bb36f6e67b40b8008760398342300a75e0e9833cc0091b02a47306de7a2a3586b4678e1, 0x87ee4c201c13cece42400082e5b42000000823c9d41d306798eb80246c0a9151127f608e210260b80e80000483a60c2d08f275071c61e63ae0091b02a454448b943d1829fc319c54eacb1fd8230b80981a80039ec4813000, 0x548e60dbcf358038068491f314871be771907047ba32747c5e5035074122350538ac0980680083a60cf31d70048d815239836882071ad8d0835e90da0a60000241d306f282d1d70048b4f311235a6ccda3de2861acedb75, 0x83816947b1c3d6ec22f03a850e499580d000c7d9d15807400006c2c84475e0e9833cc0091b02a47306de7912358124b80f98a438df3b198ce14dc641c74627c549f13eae99e50e617686407000008014ebc1d30679801236, 0x3ae0091b02a47306e33a20152a2e1a9f5074000ee465874038ac11d5e0038001dc85f1961d40b8590898bc27850cad7845f84816c24a9701c0000200583a60cd600d8450b00743b597194ee1bf0a8325fc4340c81ade71ee, 0x86638c28c324cce1d2517223b1442dbd05b85c13d9ef19f080dc30a0d4000eb80245a8d8b3c1d35a60cf3112359138fb0b73ea0780282a47306de7be08983c9b44331c6f58cba882e51456e04800014c1d03a001074c19e6, 0x16e7d545a2313a8642406a3761b0248942e0120001d783a60cf300246c0a91cc1b79e1247c8937ce250001f64cc9c5b10994941b0000043ae0091b40e83a60c151e64726b0d6c4e3ec2750c22a27807806805836f3c89368, 0x47306de79ac35a1a93306c8108c82d8942e01b00041d306798eb80246c0a91cc0e12e8604d3c63e4e320e3ca128000248942e01a80000484403402c1d306798eb80246c0a91c9123586b61d42f3b80380f3750b40ea271f6, 0x4a4a644d00083a60cf31d70048d815239836448d689a8ce880298a986a7d4818e90d88645d86c000122110053af074c19e60048d815239836f3cd6c4e0d8169308491c65c07c89a0001221100d00a75e0e9833cc0091b02a, 0x548e60dbcf81c8b4891ad0d86ece0433134168353d64ccd88be4080b65c22f9f2128e49e327014a86225c1818e86d0c97601827c0600039ea684f800008da13a2614fefec719586c45f15225113404c4d00040204c09800, 0x473038894330a2f5807c183e4861e300f0001221642201a014ebc1d306798012360548e60dbcf45a16cb845f3e4681e32880d88640780f000eda0a00f01e001dd3200d80000f42c8441205d40b01a014ebc1d30679801236, 0x18f82120488170b21100d00b074c19e63ae0091b02a47306e0706a4c2b59fbc192e50184205b2e117c4a1a001ed162644f44203c0000d0d4031f0048844b58b940b80c2102d97083275c0123600a985fb81e83a60cf302a, 0x6601b00040b84414442851000d89fe97c52e14400048844014ebc1d306798012360548e60dbcf0b4984249701f238df3c670a6e8c549f186a2edd31f54323980780009108802c1d3060780600f0b49853f8497fb17c06000, 0xb62162897c1040300040b85908a0e9833cc75c012360548e60722d2245c22f8f91267c82889478c8620c0c78407d50cc4b1d286c361586c4ff4be39213ed14bb0510005c20e9833cc448eb9ad5a8cb1f04635ac3b60305c, 0x8470e21cbfb874985fec360b424c4a1f268af190c41818e7d4fca1989708474a1b2ec7b86b28f3211607604827c37d8200f00073d768480000108eb62102ab42743801e000068053ae0091b4228161200600f0d4985fb851, 0xe0f18c4a180b431923068000804380700010c6123e053ee5858a910d8000b83068beb51f00a45ad0660d43e5230e5fd88a178ff82880001803402c1d306798eb80246c0a91cc0e45a448ac36223a03c2d9708be3e583173, 0x1e03002c1d306798eb80246c0a91cc0e45a4482896b8705b0608763fac082386c4cc1a133a8519e3853a85a1267c9e328a4303e2103115e212c340000b65c20e9833cc75c012360548e6073df8661ac3241c8570fcf9068, 0x84824c4a29f3e4029193c689c4f1e82183ec9ec420a80140000243a01a16cb80f900b074c19e63ae0091b02a4730380f084430f18f938c83824c3185a79c228001833cc44a0c4203eacb06e0840000100685b2e0c187cc5f, 0x6a38c2985a2250e1fda8004c1402e32d01e0000200c014fcc4084e2d70e03b302100e59482b019e0280000401e030068053af074c19e60048d815239836f3d1540e3586b42d9701f2c183443a85e1d8b588a6ea9982d431, 0x10ebc1d306798012360548e60dbcf454448d61ad00a0340600a0921a8b80f90b438df3ba33e2e9807a4f7a08c84b9ab7a488a2580a0000120e9833cc75c012360548e60dbcf014124b80f97ce23c9d0050186b22906a, 0x89af417942374c0d51905c12e6ad0680d89c7d85b9f92aa09a003346601400f2754e85100680083a60cf31d70048d815239836449e92228960340005b2e075e0e9833cc0091b02a47306de7a2a3586b43ca037468c9e800c, 0x80283305b2e03e4ebc1d306798012360548e60dbcf455038891ac35a034f93a678c7c50c42012e8c8d313c5e49de3180d000010050660b65c07c9d783a60cf300246c0a91cc1b79e8aa071123586b447ba37a624c9d1f1, 0x5921a00000401475e0e9833cc0091b02a47306de7a2a81c8b4891ac35a1982d9701f20300685a7ee24c4a4233e48c9e33d0431062102195e459e31b6a1da17007b308190017b00d001074c19e622475cd681e380a2007800, 0x2b01a000004015074c19e63ae0091b02a47303806c228591542d80c2e03e43421878c7c9c641c126169e73750c60340000401b0880542c8aa16e2f97083a60cf31d70048d81523935b0804b9a65e47705d2f9319090ac1a0, 0x8aa16cb80f9018fecebc1d306798012360548e60dbcf4548b4891ac35af18f940583823dd1893274f402d0bb0468c8130a9142170d99b48ce5506c8687bc1a82681e2862dc4827f3ea5da25a1f09a000e7ab90d4001aa32c, 0x8aa16e2f9700190e85d3fb3af074c19e60048d815239836f3d1540e45a448d61ad8161350c41884025cfa9f94328c8d344b207084b393c7a00d90d9f6746bdc459f203c9ecdd8a801f0cc6b17601e0000240b01b0e005439, 0x1b0e0054398aa16e2f9700190e85d3fb3af074c19e60048d815239836f3d1522d2246b0d6c1884025cfaa3234d12c9e3d006c86dd1af76060793da7837670009c33712134268003e45d8bf9865101340000401b0e005439, 0x8ab0e41a8000081fe2a8678585301a8000090660d43d55403c00004015074c19e63ae0091b02a4728aa0711201b0e21cbfb8aa16c061701f203c26a1878c7ca02b8c11e24c9d05a06a08de9a8004c1400e85c6aa03400004, 0x1d86262f04d7da08c5306a108fbcd988a70ee71f89e2752755d3bf2108001dd3f0114000e7b10108001dd3ee0d400026bec09a00026a3e482fac2680009a901bfbea09a00120a3e09afa4268006fe901f404d0000103f835, 0x1a1fe1d0ba01e2460e98311626929c2772cb25f02ca88e05d55017000f7c324331340021f9890e022c000048720280687f8742e9fd80f123074c19e63ae0091b02a4544493fa8003cf7e1986b0c87b9c4c2b87ea3e2e870, 0xb408c1305c0d0cb40f0504be981f00170000121c80a01a1fe1d0ba01e244ebc1d306798012360548e60dbcf108169fb817116aa1298360320622f1ee8663b1478170000121d43984ee5964a547c111d6508b0000121c80a, 0x6d6e320e1dd088000020170140340787f83a60cf31d70048d81523935af3a01a0334cbc9509dc4c033c70afc0b80000200a01a03c4887f83a60cf31d70048d815239454448d6bfb87405c224030f280dc641c11e699e513a, 0x3ae0091b41d3061702d3f70881a045c278502d554456604631672fc19e1700000401403448aa110b0b00787f1087701d2f2630c5d6f3b311600164aca7c0210000048b511d2a068001074c19e63ae0091b02a4721103cb72, 0x7515f05c0000100541d306798eb80246c0a91c9ad02e1704f88b88ebf00ea8914205c003506a2e41fa3f97eafe8508000080280680f23622e13c2816aaa22b302318b397e0cf116000d30a113e000020170140340791b, 0x148000024390140343fc3a174fec1a817362324078913ae0091b40e83a60cf311235a27d6508419e38613aaa56d02c2e0ab630be231c4d6f4290000048721fe1d0ba7f66c42a09184d16a23ac957109205aa80021721909f, 0x8ca2e8eb80246cfdc1a8173623242a00f123074c19e60548e60dbcf594210678e17c109d5525f55026835818500e25fcb0c6a2be07a8f7156f48358000080280680f0ff0e5fdc3a17429224aa660702cc602060b09867aca, 0x56022c00004148028068912361fa0586b11709a2d4475f8ae0c6456604be566c310d60000200d0142903f40b06a05c6480f1221fceb80246d12632bf70d709a2d2c958af8130071512284358004041c4388000080280687f, 0x1e0d40b8c91481accd42c298a8624bf7116e5956c282890c566a5f60426982a601c20340000401a29035c2c11675c01236014a85fbc492986681a81719203c4887f236ac0a20cf59c9118109a60697e1208b0000122d447, 0x3587d8ff1d70048d91680d19e01a1109200a118ae9701f224dd185a11093c1a8003ae6b60e98389c05c29817000798d61d8224518012360548e60da2d35a5e2271038ce7f4fa8a911805c000043ae0091b00a01a46c3f891, 0x8be04008c1d3ae6b4c19e622405cd61f616e7d4678062891946e2f95e46344aaf3020000021701f20781a81183a75cd69833cc4480b9ac3ec2dcfa8cf00c5121eb8c83824dd18630b5135303091b81ac0000402205e0e983, 0x3ec2dcfac4b0048d815239836f3d1680d19e018a244787a5c07c86b2ba5fd0d810594290cd3f7364be40c06b0000d408c1d306798891d735a05cd61f616e7d6258cf87a22c4909a148000ea2d81240021e8cf4c022c00004, 0x1221dc5a8a83350b16731b542530773f709e4e85209a19223cbf84f0000100880d0d6160678060ea46c3b8b51220781ac1d3ae6b4c19e622405cd61f616e7d623c3d594c5c6e0a80000101a81183a60cf31123ae6b40b9ac, 0xf0c302801d0e4d74390003af074c19e60048d815239836f3c0eac41420740038c23223deb3ca2750cc591f13c6e45b54300d60000201183a75cd69833cc4480b9ac3ec2dcfa80246c8b4068cf00d11e1e81e0d61d42c11b, 0x48d91680d0e45761ec4719e0d56542c335074c19e62246b40b9ac3ec2dcfac4b00c5102d3f75f2a84c60582e117cbf8b44370304a34d1480000204f06a0460e9833ae0091b02a3cc33c031447190708c86b0b49d045805, 0x85902c5ab1856cc5c283b372cc316f24c0200000204f06a0460e9833ae0091b02a3cc8b4068cf00c5103915d1489d0458a80f41e4280c93621c5860a16ba1c03800000833c0314487a6300eaf98cb129300a8000010089d7, 0x220000214419e01808c1d3ae0080698345a8d82781000a118aea742e03e44985a02000002011005074c19e63ae8d8152398366b4890173587d85b9f50e0a2d100dc8ca0d4068cf00c51223c3d020be5790582b046d50877, 0x4dc2b4708f65e21c0000100090703583535ae84231d800a13d3a84f0000400241c0d6e302830a0226b5a63a1224760bc0633069d02d04f000d31d09123b05e02d18308c000080048381adc6011614c24db03500051889912, 0x286181ef0720006b4eb9d8224798b604045c800ff84a0168bcb00400000408cba33e2e9a2f9708381ae32c3a12ac3226c0535a448eb9e6226760c1bc20e014185af118106597071000010081d711e4e9c642f8cb0e93a859, 0x5b8078394514cc028003a135a0208c8492e0e8dd33c20ee0000811987413d8641c0d70be328752e0e8cf8ba689b014389ad22475c089e63b0100c1bc23f81c0808505e26317801e37c1c93904000023c9d41c3ae3c0de8ad, 0x1480000216b2361c42d8668ab0b0520000226b5a63a1224760bc0dc02e7d4fb0b70e400232c3a014100050000200117cafc318100000108381ac8cc2f8cb0e827b0c080028ec3a13586b4c18110ee1c0282f13183860caf0, 0x2d646c388581480020e06b7426b4089ac30602a18c2823a23c9d42f8cab34cd33a03c6f5319430c0f78540000200120e06b7426b4089ac30646586465874bf0c600a8630a08e88f2750bc522cd334ce80f1bd50650c303de, 0x3a8de05a80047a70c5a0000200120e06b233074eb80d3066b42d0050ea9d5d185089ac2856800009070358728cb0e8522f2148000080048cb0e97e41c0d6465860a43b10740e9834ea1685200002001232c3a5f8630520a8, 0x1760000241d3b0e84d69ac1707dc7f1f472910c379783ce7c5e4a7d19e52939a290588dc8d04a44a891a91151720020e9d88861bcd63a12f0448f39f1016bbd2e82c0982251bbc00948be201772faa305c0004a413026000, 0x927a0860c41770f4030928401fc030000082ed2a42017600129210180000bc41d3b0e852ea380948dc891ad22638d6f0bb19e0185e0000090f4032f28cb1280926000c00002178225074ec3a135a44cd627d0469d579012, 0x2262e0ff9f71fc7d0fc0b91129751c04a46e019398cf1c23d93e8234eabc409006000010bc41d3b0e8444a5d4701291ba2e4766b4fa3943f044a0e06b226466219f17182f1e9441434a2c6d8e930a3010b08e43c461d339f, 0x150a08e919718c28db0b4192018120228860a5d1a080ea2cd8e86f0000400243a8381ac390a415a761d09ad7182d21f8c90a06b0c1a750e0a58248b57460180300000879c8c9f18381adc641d2f0760893a13581be219ad, 0x1c0a6262c4712d45fc86f0009487880e00075c0100d45a8d8ae80a00004232c3a8384643580a23b0a2188721482b4ec06f6181dc032f13182a0b58710ea9996801e01c16c408060000400243a8381ac390a415a761d09ad, 0x51eea9d69e90e0001d80a6758280490000080421d4655e21413a8490ea1c17e87128a9e578059848561c3a667f81c000415482508388008286443800085f1961d18c1c306533adc0c8e2a061e1801145334315e0a90dec32, 0x25260c16237234129a92350da1d8b58810e0150649700b6219b49656f828000006014761d09ad0e01ca0f0086381c00001000801a32c3a7426b0d698383c0202a0c93625c18e30c0ea12437af10a06dd3aa966f41c22f092, 0xbef00aa007234128461296a48d4368810ec320b58a00480b93301e66cff0370388662ca312d028ea582db155043e4f88070007721d46500c028ec1ac7426b6151f41fc7dddd9a70169741480785e224fd946224bbc263c0, 0x4eaa58768594ca9e600038000761d09ad28c6b0c18240440a4d3a083f08ec59a38256be8161554500b80000400c028ec3a135a5188907035860e17c65874772150728467d0fe1a71fc7dcfdbbb016bbd2e82c09822414a37, 0xc028ec1ac3063e41c06d4ea2054b0591da0e0000040210e83800761414232a79800a160c97287ca0e1101e6582040000a3b0e84d68240440a4d39f4062390368000080407cc3a0e001d8505000c028ec1ac3070be3282e, 0x400242f8cb0ea11ab072cab61443152e7862c2cd070000020108741c003b0a0a0018051d87426b617c6507012440c230ec5acf0c06658079d982e4ce999f002e00102c9585b104216288810000400243a0e001d85050, 0x834e58768594f30022b2647c020984a5303c0b80011d850b344100085e0e205881070000020101030015c39656ca5e188810002054b8826c420400004020a5e13b9659aae22b08200001218be053906a2d39659cada2b081, 0x8662c8a386d001074eb8173066b4f31ac2247d86e0b73ea0b8000100090e8380076140b82a0c92e06dc3a8496120e08ec280b6c74038000200121d07000ec2828006014760d618385e7c8170751f2e98140380da9d52a296, 0x200121d46500e1017907205c760d63a135b0a8fa0fe3f67dc05a5d1121b4c182c28c449778745f863218c2800d0bda005b2e07c84b045440d6911b521d4ff0f20480e06681834671251c228004020c01800039e9b438000, 0x87401d7e0380de1601800002001232c3a00ebf0c60408630a217af20e40b8ec3a13586b4c1946854448fa0fe3ee7ec05a5d0582251b85f2341b422a3a0942700f1bd27288c240701d4668183467121d0170004786f03a000, 0x1c29804d2c487e0c00002e00d074ec3a13586b4180fc3e83f8fb9fb0161152e88900c0000241d3b0e84d69ac05c01c03465874f24aa3944527d12e82c15c17d50c3508a0000800400c0ba0f0086381c8d8b0c2e03242a465, 0xea015c641c23224cae05a78a9d4718634e892a18845000011cb41a01a75c0123645b074c1aad23b0a2188302ba1d40291912693c2d030000010ebc1d306798012360548e60dbcf2361fca62a10fd125fb99a4beb3581305, 0x2360c205c228b5068069d783a60cf300246c0a91cc1b79e8b5542b6319159812fc59ca5e32bf74be0640c1ee838da14797a5b40f487bac4404380c8000090c6122a80c60000200d3af074c19e60048d815239836f3d1695d, 0xc60cd61d83cc448a300246c0aa0723902e7d8d68b73eaa2d1189d4311961d0075f8074174208060652a007000011cb45a8340c21142c816114488630330a05d46585e7701d2975e4c618bade7660640000472c11431891, 0x83ef24b502c4588a0aa829000011d09ad28c6b0c182b0488dc9603000001a1142c1740b8000068710e45d0070000b8031833cc6b0891d828c0080681735a8d8fb02a16e8e4fac1b516880039b12e0b782c03800c00002010, 0x1802010334ac00c9d87426b4a31ac3070c5cb28d23a5ac3f882092c08b80f90600a52e8e30448e220a4f2588ec17a374343b47315c0b2e9941a793e215c1c000112761d09ad28c6b0c182934e820fa1f8476e5117a38, 0x3624647c8790b0951cb2a80de1bc000043af074c19e60048d815239836f3cd8b682321e40c2530de0000201083a60cd600d0329515801d816aa95c0756045c22908108a001864033620f4001d735a03405075232e8e2683a, 0x80a5fe3380974c87cc0045000ed20a809012000020100740f422aaa4a80741d0000080181e83a0fe1161c8ba0e0fec4880f3af169cb0840c6aa15b2533d902c2128d5bc11400004020da037bdf03a94d553960e00000200d, 0x5887805b943fe7dcfa1fc11a1c8001ac3069741605f0e00020e9d70040340b98335a8d8f31ac81c448fb0b73f20e82c0b008a5c0aac2041a0e80041d306798891f58967e4eb80246c0a91cc1b4548b4068588085c1d18a9, 0x19621d1704a45e8e0bea5d058225143c0098bbcfb8fe3e87e1ca1554168446c072000761d09ad28c6b0c18704528e00584a3ee8b91b8fe3040acfa1f80e4835ca1557a43006c072000761d09ad28c6b0c1a2f0948b91b981, 0xe84d69ac10ec1843800074761d09ad83d07035811232e321000828c6b0c1ba374cf083930610e2351c04a1328dd0b82b0e4001d09ad28c6b0c182c0e08dc4c08d000019a7c22858b2c438003b0e84d69462246b0c1872, 0x15c7d0fc39415e4691b82b0522584c0e158899c4b00002108a252f15402ac4c00002108860c4a876f49069485e063178b7b1ea258000660430b22a8870000e8ec3a135b0820f38c838464358110e41602d8875bcabde9072, 0xb016c438498760e8ec3a135a0218e05407ab2e2516b8441da118963dd071478ae1247d22f39408e2bc362e04cc0dc1b80000c1c8b80580b621c24acb8443061d83a3b0e84d68086380446485428c6b0c183d37a76dc60a1, 0x1300e41c80000909e142531300000800456cae1cb0770000e8ec3a135a020248772e0e98f90720000181d1d807a1c8b80580b621c24c3b06e66a160964c2ef211b2f5a8f801b8008945ac60c23652c9a1309600001839170, 0x134000030377f70e61c0ba0ee78439091074761d09ad28c448041ac3060f60f2af7190708c88f77707c0e06b5bc4e8fb811098f487f0a38807d0fc23b09510610a087868691b8e94ba615e0a161802f85ebde2866f58bb32, 0x87e638520000080e4390370747601e87e54293dde0a0000010030370e42441d1d87426b40414635860c1ec388722e81c854362c716f0111343f0fa0fe3ee02d2e82c0528dc8d23a17eb258b86301c0e4000c90a8e320e1db, 0x74761d09ad28c6b0c18720721fc5042c8162e8204491488dc161a50167dc7f1f40d23f01c80000c010080370e41fc5042c1742440783a3b06b0c1ba135a0f48d04a470974380294750d45f9f40622107e45a0d0df5c62aa, 0x48a2e80783a3b06b0c1ba135b0708c88f0d64e8088594f29e02801e630006130010000e41b8810f837c348000d21382700000c1383943809c0000800400cfcd5804e72c5ac400766041c80040b10a204be06900001003037, 0x567d11b8fe0947dd17a385de5f52e84c112f002e0003a8a503900000c0100803a3b0e84d6808638044648370fe1a6058b601e518d618334e7e210a2805627d653181c22ad5506b0000180800406e1fc34c0b16cfec1c83d, 0x5e8020001cf4f41a400010008ac156b960b80000200606e0e8ec3a135a1fc5d0698162d9fd80183c1722486b00200002010606c14c606b0000181d1d835860c1c83707a1a605a4552c139d09ad28c448d8b7a0d61c82e394, 0x12b17cd618307a1de05a450b29e00f05c8700222498a06ccf59d1110020000200607a0e8ec3a135a0dc1c84e0021d4b841e11e4e8d61830ef02d228594f007834c1c010e300e0f912717ca311216d08411a283f604851836, 0x62d0fc508b40100000800400c0dc1c8018590e55805c72d0c546801000040020060720dc00c3117508a1c2b051ae58008000720dc00bfb60417040c0b00200003004074761d09ad06e0e4270010ea5c07cc1e1260444793a, 0x4be3853005688615dc38347f81ec2a00800001808004002ac00c9d87426b4a31ac306e59468492e03e4180294ba38c112380161322084249e4b11d82f3ee8dde1a1a1da3f8733c13e87e1d30e91b67c50b0c03deda8621d9]
private def sub_c_0_3 : List Nat := [0x3ef10117a38448130480e71b0acc040000925c07cba135a518d61834ba38d1c4414761290d2372b839941a8574c15cf88300000901102905e0000800400cac00c9d835860e0d43123a6681c008236a8441449778c0982a4f, 0xae0e00041d01a05c051837466b0ff1f61100dc0000600e0b80443185016c24ae0060000080060090c48eab0834e580ca8d3b0e84d61ad306518040ba0fc5ac249701f20bd27a961da164180890520ac72a3777707c8d04a, 0x7426b417007863169cb0394869d42830a02224cf93a60687c42b839000004ec3a14708bcd618305c304b5807010a58768590707c4b03a650a2342831e072000ec1ac306a587685905c304b5807010475d19f274c0a141a85, 0x35a51815a370948e12ea2f2d71280382e0110a08ec5f28a0e5502b13182c41d03d52c0e0769f12c0165d328311a0798e8390000400302e00f0c52724371418a1f83d0009481d03a000ee95d83a00001808004002760d6183, 0x885e90970ac00003010008004ec3a135a6b05d0302e03e41c8294ba02cfb8fe3e8518c1a380948dd1d91200f0c61411d5c038e208a54343987495c74c8598e9f113a1d01c2e34ea0442830a07a000080013b0e84d6183, 0x5201c170083b0e852ea384766b4d600b3ee3f8fa3940ac38cc1c3123a1c84ca667460e0f927506815c390000ea5c0ec3a135a1c9d19f274ce80fa1fc8081c8000752e03e5d09ad28c6b0c19f1110e991784a45c8dcaf872, 0x3580a4d69834ba8e005a3b0947dc7f1f43f0e501e8561c61c90b8970ec86c3e3c80787c93338c83824c0f1db2900457f33a3180e4001d45c41f000146224798c19d73b08b91b96c0587f005b9444a1d8000100085c07c839, 0x3fa5fe25a1b0780000080400c2e8180212e03e6250075e47601c3a13e26b5d30113e424c1e0000205141700772c2c55883900001c170080605c07c83705e0e41800000c040181701f22ea2500705c02218c2823a7601cba1, 0x18000008100080185d03004317c1c9701f201e252fc5e40ba1883c4ea90c0e9d87426b4088933e4e981e9f1078000d618306815c1e80000c2e8180212e03e41744a00f1640403c83a75c0100d3068b4f305a2d84484a093, 0x8c615c000043ae0091b41d3060a8d69e622405cd61f616e8e4fa9f91b688c4ea1934b08584af203c0153a03c00119c048300000180382e0102ea25030043164b80f9078031018b33b08e9d09ac4ba6b4c1a380f6129e4076, 0x2246b1169ad01b12a114382d87f4819f60ae51067a4472c2b156a4d53e9ac2c01e84806231970084c2601ade4d41c80000483a60cd61d735a7988900245a5b0fe9033ec7fa1c42289414006a4e4ea06456005618221b8af2, 0xf8001dd3240ec0000241d3ae6b4c19e62242dcfc850358c3226a758421152a0ac4f8dc439045000ee4a08720001420e9d735a60cf311202e6b0fb0b73ea5101e0dc0e422c1e000008140ebc1d306798012360548e60dbcf, 0x4ea9a5fd81e60abde248360fc00070c1d306798eb80246c0a91cc1b01a5f4443c50ec3d43b00000803d550768b41d8000040a075e0e9833cc0091b02a47306de7a2d01a1d40295d2b8e8de28881c61a1350cf1ea9503b41a, 0x3f20091b02a47306d1522d01a5c03f26001e221d1c042fe7c854ba68ce024c021f0120022f9700f82e82841d306798891d735a2dcfac4b0048d8152398368b4068767461e4bf9f20fce98c021f22c45d1007e000011f00e1, 0x8420243c0000081420e98301a22c04c2c8729393a8190f0160443a62e0e8cf90090000103e0ba0a075cd680d0121604880f4c0385f007655497dcb019158079fdb8e61ead8510090001f02841d306798891d735a2dcfac4b, 0xae0000bc1d3066b0fb03c0ae1141e0000081420e9833cc448d61d735a0345b9f52067f8228784ea1f02c0882e0e8c3c8450000113a805032aa92700f1c2982329dc5e41f00041d3066b0eb9ad3cc4485b9f52067f8fcc3a, 0x83a60c151ad3cc4480b9ac3ec2dd1c9f53f236d1189d432694aac0e4544f115c213fc0341e30a1b815d7c0781c30640ea754c01e43f858110e8c1e0003a8c003c0003af074c19e60048d815239836f3d1680d0ea574ca3a3, 0x4366010f83015214c1e1167ee1697e18c0ae2501500001866a18c285d637da5057000010eb80246d074c182a35a798890173587d85ba393ea7e46da2313a864d2c2145a0341e1b12325743cafc4ea0741e00000875c01236, 0x1f201c170083b00bdd09ac35a60c3dba6050199018b37908e92e80b3ee8947f3943e80c000001008040b80f900e0b80441d3ae0080681706e60cd6a2d46c798d602a2247f8fb22a4722dc4441b3ea7e5d1c048967c8bfba6, 0x847d044a371fc594fda754861403130a87e0443206d0a600003010008004151d87426b41845f0725c07c82e00f0c53aa430a0c28088933e4e981e9f1078000b800705c0201841d01a05c3c9837466b0ff1f61100c000170, 0x850474263d28808ec254414348202b22e1b6f0de08c011c1759309663a7842b81e37add4312960b23b42980039e964310003a8b542b80000c04002001054761d09ad28c448d618306117c1c80c05c01e1880b5de4052e82c, 0x8185acf0c0080c5bc71b0548e38423ad707200002001054761d09ad28c8dd171701f201c17008050e98f915f126bc80885600000403004054761d09ad35814cfb8fe3e8e50fc1ff28c60c1845f0725c00619a00e0b804431, 0x1c6b50b596c070a1cf89f274c0c000001008041d09ad2e03e5792fc023064499f274c7c41e8570ae0000800450a9e60005700004002006054760d61837429751c04a018ef02b17052c3b42c85306117c1c8f986247541a66, 0x2248c0bc41b3060200011d8510c40382e0100302c05b0ccb4024807000030151d87426b0d698328c0f0b283046e0a41580c000018151d87426b4a31ac3069751c04a45c14c181701f203003c3123aef14b0ed0b21581c857, 0x52ce84d69d70520317bb0903412c2a0c94f21900d00000201dd09ad06a75c149ac32cc181889e878a7e1381a000e84d618335a51815a370948e00d01b8c40300041d3ae008c1bcf0108b51b1e68365a11c8080006b5e7b4c, 0x87e068000017426b0c19ad28c0ad1b84a4701382d92b87621a250c184699a123e076299c0fb8a16a06800007002011d09ad3ae0a4d618352c078062f70921d42705b0340300001a8760680000100e0100801e136c3cd6183, 0x84219d850b3766068003a135a75cd618328c0a415a372348e8b2a9601806806000020010030070341603a8984a61fc0789172c211552546fae2a1f81a00001c030040200682482110e16c4c25301e245cb084554951beb8a, 0x1682ae2d0a15943dc7abd203e000008040200180787f7426b4a31123ae6b064c3f16a79cc48110346317c2aa8b4b280d8f5099100ff9013e87f05517f71806c001d464a06c0000700c040020011221fd7baa884eb247a1f8, 0xe84d618335a51815a370948e0120256f40940000100801c033a135a518891d73581603a87f12206c0f98c5eeaa00d427022b247a1f43f0e5080c2105419da90b3898da00d8003a8ba8150000020100800601e1fd7c2aa, 0x306518eba962240a415a2846e468251654740300d82504221c0705b166be00f8916deecc0d32c312044060004787080d00000201003806832384c614622475c108875eeb282d8b384c2455401a6d0b2408c4c0e80385900e, 0x568dc8d04a2240697784c8808d42f9013e90d51d00c0b01d43f80f0b90e40d8e1076b280d800002010082f855407c550c97185fc0d800010760d61837426b4a30290568dc8d1f744a3f9ca1f403400008004002e84d61ad, 0xb70ed8f0501ee9d46482404800003008052760d618305617dd09ad28c448809f486abbd1b91a47403070c190760941500004a124272d20b60940000600e08443aca0b70e42e02500001003806010760d61837426b4a3029, 0xb70ec1aa4e1901401f3380480000201010eaa82d82e000040020060020a8040293b06b0c182b0bee84d6946224404fa43577603012be004808443af80b63dc7d09131297c0881e65809000001020010041d80180a42484e, 0x3060ac2fba135a5188901a2027d21abbb46e0304601b054090b941a1820b8328490a8268272d419016e27b368762198ebfc05a06c0000702000415008052760d618305617dd09ad28c448809f486a8dc060248b40b82484e, 0x20020ec3a135a518149ac3060ad1408946e4691d01b2727ec7f1f88420d4fa3940620302499609c1506485b256da5be0af894e94b941a80e93816864048000041d87426b4a31120344040d9fc036000030010100a4ec1ac, 0x5eeaa2139b02703c00600000201c020083b0e84d69460526b0c182b4502251b91a47406c9c9fb1fc7e21084a6a40301202110e16c2e42c054630072f74e8078070000020400200601ebe00f85087e9807a82a00001c00806, 0x4701291bc2c816b283bbfb080048d2a6042cb104ec3f44aa4c070000020100388901076014ba1358030d698328c0ad142372341291d01b272d48fd8fe3e87e21093b2aa660070580ea1fc8d8910b81021640b0541dcc6456, 0x4701291b82b3183857baa884e0382e0a7872fec102ca5921de248f08b027cf741c3d406c1202a64e090003b73480a8003b62f2090003ae75eeacf981b000010038061c203c3f9d728c448f31d84ba02cfb8fe3e8e50c1b4c, 0x72caa031c5a5f003c3f946224798c19d73b0d312ea380948dc1585c872fed6501f0d63261fc491ead1c150424060612982a000751a482a0000040200600e1d42c09123603c3f9d728c448f300c3b0974059f71fc7d0c1b4c, 0xc75ca31123cc030ec25d0167dc7f1f472860da62380948dd1d8580ea1fc078245f0aaa2d02a85902d6501f0ee3d864c3f8acfedc60f50ce10016c4934a6a81802400073da7030000ee8ea2e905a0000081000c01c022aa, 0x162a4407000768440150000020400200700c0904385b01e084eb946224798061d84ba02cfb8fe3e8e50c1b4c4701291ba3b5f00b81545a85902d6501f0ee3d864c3f8acfedc60f50800b6249a53540c00f80000201008007, 0x8bc06c493b03d4c70f581f0000182386c03e0000080400e018121d728c448f300c3b0974059f71fc7d0c1b4c4701291b82b04221c2d84e01e2440f98c1c20397baa80b809613b9687208164c491e027cf741c3d406e2f02a, 0x8764aceb946224798ec25d0167dc7f1f46988e11dc2387ca81d8c5c6f6e5a1231e1ecb50508961ea6682102003008933018000ee97302000001c030018760d49594622479870c19802b59694232d70996e2d02cc7b94781f, 0x3e0020c8e18710e93001900001c00804020038d6ba13b00343a8580fe0091b4497ee1adfd8190f8aa80e818000018061463ae448ec34c3cc974c1a380948dc1200e0921382d81889404983261362088070000200040301f, 0x306610ff2f85541405645a0deb283b38e6e228a3187204cd5d3e07a0180000200100c0400380e35ad30891787427600b9f616e7e406875030102108580fe7f80faf80a00243781f00001c071ad742760068750301000e819, 0x35ae84ec00201a8d82c07581c03c8d818080fec3b86b8b102c6f81f08c030c60e103aaa16706884e27c53844018000038060020400200e35a07c233a13b00342c075030101fd877698448bc0173ec2dcfcc2187203c3f80c, 0xb40640c00000e062254380800600000c01e01c0300e03b0647098c83a60cf31123ae6b40b9ac3ec2dcfac4b0048d91680d4c0119fb8930801e4bfc39436b2a130686862500c0000180387c80f000030b800e0000100380e, 0x46c8b406c38873084048467ee24c1b1a00f25fd7bb434360784a253554e580480001917c040000180040780700d074c19e60100341b8050145704984f78a169fd8e30ee9160580500003007807003074c181d0300284984f, 0x1a000029ac01400002ba1012000011d800a0000080400e03c0841d3ae0080b98346c6b0fb01800abe004840894fdc2280200003007806010004070070080400c0055f1074c19e622475cd68173587d85b9f58967e4ff002, 0x6a7c9d31f103e0cd3b0505f063070c1959d099a50b34068e92eac44710fc1f8203dee34100004041cc1000002e0040700c01e0400380400a0d4f93a63e29d53a03d03e0000c11203a0000b946030000049ad02e00005183, 0x352069779010987d0fe4407810d44e23525088cbfb0d21ac188a0116ec068000170020380600700a01807802080081de0353e4e9a250678aa0a01080002e01c0400c0020400200f01c0080480501a1022486b0e2c0a2b400, 0x4f09741607002c0a5142370290862ebde88c7e0a18590643fa1a89c37a7dddd90189e1204181400001c0601801a074010050080040480e01e0180b8350807ca253a63e20814b012778dc51b91a0948bd1c25d0e02251d021, 0x3f10851c04a46f0e1fd86b8920d97b81302a4e9c388f3e4c4dc6c447bc50cde9de712f5606813000008068180528e81591a46e0580000800203c0480400e0140c00d0140080b81d0350e1fd86b8920d97b81e1be8ec59a38, 0x406885128207902443baa8043162138f059a04c001cf50808400252040080004134790591ebc44021551f9ce0fa81d0304308286de69867988b81384a4700800000800e0240280a004034070010300100b81a4ba02cfb8fe, 0x6226d8da8a10340000980201e0381781400001c040060350e21cbfb0d71241b013687098d00e1832b28098000100040500d00a03c0700400e0080b81a870fec35c4906cbdc0f40c1be0500b25d0167dc7f1f472804d3c07b, 0x200080402003c0701a041070f71ea03641df182262311222bde04847e06c1124af56083e681e06c003d47310241200036e6d61f8220000380601d3dd070f93a63d67aa19b9e0e8080000010080400b9bd2870cdef444, 0x1e7c9d343337a7b9c4a8f3d47ae2ebf91d8d4426bed0d4fbc453f1036758dd3a83da06c0000f7527b5f93a7036000020070289e00d01a0000340280f0180380d41c3e4e98f881b7131741006071ce096401a0008042f020, 0x280140680e01804c07810008060008174ba02cfb8fe3f07d11c04a46e06a004567f6c08388354e87c94b01274c3b4f89ef6d406cecb7387e284c91ed0a42d0f42f35fac58088e183236dbb2ce44c68c0d00001805c07008, 0x948dd3a0120a002cfb8fe3f07fd7e9926e679cecaff3130cc950b43c808411172024000e7a86044001c136a8600800000900a0600680a02e008059f71fc7e0fa2380948dc15a291b65551322c27806c0000901400804007, 0xeea941441a50000c0000101804c078050300400680400e0512eba632a06cf89ef034c50101df62c1413a0594f1001810121c306532012000028048050300340081400e0100400f0260400b8024f01c60001a6120452ea38, 0x6c405552003000030078130200600080400e05006805034975d31f132a7bc0db1404077d8b050024fec01a780c200c0000a0120140c0010080340e80702003c010144701291b80b3ef0e1fda7861e1643001588a064018a3, 0x64e9c38ed11ea58f901f71afed3c30f889115ef1433c8779c4bd581a00c0000a0120140c00e026030078170280040201d01a01c0d25d4701291ba2e0167dc019f22bee320e3a31260d4f8811870fec0e32c4f0c3c51958, 0x65a140e227d0060000600f02601406807002060020030240792eba63e26541001b0dcc50090000180140700d00201c020100280789d3871da23dfe2963e450c0f8347bcfed87a798880480000400e0040a00e01a0140601a, 0x220341581600004802a3b02a00001816024000018020520440000311202c0000900a0340c00201c04c0600701e0040b81d0280100800a4ba8e00584a3ee8b91b8fe3f000c0f0123e457dc63a31260d4f88110470e196172, 0x740200001600617c0b00001801c0081a0120600201402e0340501100c04c070027460d4b04387f7084fc0691fc164fb865776004000160308a00c00002a0251780900005404a380340000c80d234064000160308dc0c800, 0x7a004003b676eed20aa414023349691c59e994208090000580781500a0640900b03a05c050020260380880801801804803002658188fe3eeeec729013f87ec9caef0991011a97f60cf00f93a63e20821ac3806c145b1174, 0x60c40180000804c0701132c01c0000411e010000012740100000c0060280b81d0160440980202a0640700d01e04803804020050028013e4659d30313e23f8fb9fb776bbc809391ca130fe44046a5fc0401f0b20253c279, 0x1c04c030110ca004000058700140000102807c028000100180a0030029140180000203402a960020000080c01c3b40080000605a1a80300001c0980e0223940400000e009dd80700001c051f700e000018171fc01c00007, 0x30020080200f05000400004018e9802000008038f900400001c02801]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3
private def subTree_s : CTree := (.leaf 11 11 2047 63 1537 79 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
