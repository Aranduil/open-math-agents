import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,6,1,4],[0,5,3,2,6,1,4]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 477984) = true := by decide
private def sub_pt_0 : List Nat := [0x6e34b0007a14b0007614b0006e14b, 0x4506300025063000150630000d063, 0x61063000510630004906300019063, 0x1002d18b1002b18b1002718b00070063, 0x1c00f18b1801718b1007118b1006518b, 0xc02728b1c07118b1c05918b1c05318b, 0x1400f28b0c07128b0c02b28b0c01b28b, 0x1c01b28b1c04728b1c01728b1c00f28b, 0x1001738b1c07128b1c06928b1c02d28b, 0x1801b38b1801738b1006938b1001b38b, 0x1806938b1806538b1802d38b1805338b, 0x1404b48b1404748b1401748b1400f48b, 0x1406548b1405548b1402d48b1405348b, 0x556710004d67101407148b1406948b, 0x51871000498710005d671000596710, 0x49a710005d87100059871000558710, 0x49c710005da7100059a7100055a710, 0x51e7100049e7100059c7100055c710, 0x5a0710004a07100059e7100055e710, 0x5e671000566710005e4710005a4710, 0x4d6810005aa710005e871000568710, 0x5d6810005968100055681000516810, 0x55881000518810004d881000498810, 0x55a8100049a810005d881000598810, 0x55c8100049c810005da8100059a810, 0x51e810004de8100049e8100059c810, 0x4a0810005de8100059e8100055e810, 0x5a4810005e0810005a0810004e0810, 0x568810005e681000566810005e4810, 0x556910004d6910005aa810005e8810, 0x51891000498910005d691000596910, 0x49a910005d89100059891000558910, 0x5da9100059a9100055a9100051a910, 0x5dc9100059c9100055c9100049c910, 0x5de9100059e9100055e9100049e910, 0x5a4910005a091000520910004a0910, 0x5e69100056691000526910005e4910, 0x5a4a10005aa910005e891000568910, 0x5e0b10005a0b1000560b10004e0b10, 0x55ac100049ac10005aab10005e6b10, 0x5a0c10004a0c10005dac100059ac10, 0x566c10005e4c10005a4c10005e0c10, 0x49ed10005aac10005e8c10005e6c10, 0x59ed100055ed100051ed10004ded10, 0x5e6d10005e4d10005a4d10005ded10, 0x55ee100049ee10005aad10005e8d10, 0x560e10004a0e10005dee100059ee10, 0x5e4e10005a4e10005e0e10005a0e10, 0x566f10005e4f10005a4f10005aae10, 0x5ab010005e5010005a5010005aaf10, 0x49461800454618005e931000569310, 0x456618005d46180059461800554618, 0x598618005586180049861800458618, 0x49c6180045c6180059a6180045a618, 0x5dc6180059c6180055c618004dc618, 0x5e4618005a4618004606180045e618, 0x568618005e66180056661800526618, 0x49481800454818005aa618005e8618, 0x456818005d48180059481800514818, 0x4d8818004988180045881800358818, 0x59a8180045a818005d881800598818, 0x4dc8180049c8180045c818005da818, 0x59e8180045e818005dc8180059c818, 0x56681800526818005e481800460818, 0x5aa818005e881800568818005e6818, 0x554918005149180049491800454918, 0x45891800456918005d491800594918, 0x45a918005989180055891800498918, 0x59a9180055a918004da9180049a918, 0x55c918004dc9180049c9180045c918, 0x5e4918004609180045e9180059c918, 0x568918005e69180056691800526918, 0x516a1800456a18005aa918005e8918, 0x51ea180049ea180045ea1800596a18, 0x5a4a18005dea180059ea180055ea18, 0x5aaa18005e8a1800568a18005e4a18, 0x49ac180045ac18005aab1800460b18, 0x560c1800460c18005dac180059ac18, 0x5e4c18005a4c18005e0c18005a0c18, 0x5aac1800568c18005e6c1800566c18, 0x59ed180055ed180049ed180045ed18, 0x49ee180045ee18005aad18005e6d18, 0x5a4e18005a0e18004a0e1800460e18, 0x5a4f18005e6e1800566e18005e4e18, 0x454520005e931800569318005a5018, 0x594520005545200051452000494520, 0x4985200045852000456520005d4520, 0x49a5200045a5200059852000558520, 0x4dc5200049c5200045c5200059a520, 0x4605200045e5200059c5200055c520, 0x56652000526520005e4520005a4520, 0x5aa520005e852000568520005e6520, 0x554720005147200049472000454720, 0x4d8720004987200045872000456720, 0x55a7200049a7200045a72000558720, 0x55c720004dc7200049c7200045c720, 0x5e4720004607200045e7200059c720, 0x568720005e67200056672000526720, 0x49492000454920005aa720005e8720, 0x5d4920005949200055492000514920, 0x558920004989200045892000456920, 0x4da9200049a9200045a92000598920, 0x45c920005da9200059a9200055a920, 0x45e9200059c920004dc9200049c920, 0x56692000526920005e492000460920, 0x5aa920005e892000568920005e6920, 0x49ea20005d6a2000596a2000456a20, 0x568a20005e4a20005a4a200059ea20, 0x49ac200045ac2000460b20005aaa20, 0x4a0c2000460c200059ac200055ac20, 0x568c2000566c20005e4c20005a4c20, 0x5a4d200049ed200045ed20005aac20, 0x45ee20005aad20005e6d2000566d20, 0x5a0e20004a0e2000460e200049ee20, 0x5aae2000566e20005e4e20005a4e20, 0x49462800454628005e932000569320, 0x5d4628005946280055462800514628, 0x558628004986280045862800456628, 0x49a6280045a628005d862800598628, 0x49c6280045c6280059a6280055a628, 0x5dc6280059c6280055c628004dc628, 0x5e4628005a4628004606280045e628, 0x5e862800568628005e662800566628, 0x5548280049482800454828005aa628, 0x45882800456828005d482800594828, 0x5d8828005988280055882800498828, 0x5da8280059a8280049a8280045a828, 0x59c8280055c8280049c8280045c828, 0x5e4828004608280045e828005dc828, 0x568828005e68280056682800526828, 0x516a2800456a28005aa828005e8828, 0x45ea28005d6a2800596a2800556a28, 0x5a4a28005dea280059ea280049ea28, 0x5aaa28005e8a2800568a28005e4a28, 0x49ac280045ac28005aab2800460b28, 0x460c280059ac280055ac28004dac28, 0x5e4c28005a4c28005a0c28004a0c28, 0x45ed28005aac28005e6c2800566c28, 0x5e4d28005a4d280059ed280049ed28, 0x49ee280045ee28005aad28005e8d28, 0x460e28005dee280059ee280055ee28, 0x5a0e2800560e28004e0e28004a0e28, 0x566e28005e4e28005a4e28005e0e28, 0x5aaf28005a4f28005aae28005e8e28, 0x569328005ab028005e5028005a5028, 0x5547300049473000454730005e9328, 0x45873000456730005d473000594730, 0x5d8730005987300055873000498730, 0x59a7300055a7300049a7300045a730, 0x4dc7300049c7300045c730005da730, 0x45e730005dc7300059c7300055c730, 0x56673000526730005e473000460730, 0x5aa730005e873000568730005e6730, 0x5d6a3000596a3000516a3000456a30, 0x55ea300051ea300049ea300045ea30, 0x5e4a30005a4a30005dea300059ea30, 0x460b30005aaa30005e8a3000568a30, 0x45ac30005aab30005e8b30005e6b30, 0x460c300059ac300055ac300049ac30, 0x5a4c30005a0c3000560c30004a0c30, 0x45ed30005aac3000566c30005e4c30, 0x59ed300055ed30004ded300049ed30, 0x5aad30005e6d30005e4d30005a4d30, 0x59ee30004dee300049ee300045ee30, 0x4e0e30004a0e3000460e30005dee30, 0x5a4e30005e0e30005a0e3000560e30, 0x5aae30005e6e3000566e30005e4e30, 0x5e5030005a5030005aaf30005e4f30, 0x456a38005e933000569330005ab030, 0x45ea38005d6a3800596a3800556a38, 0x59ea380055ea380051ea380049ea38, 0x5aaa38005e8a3800568a38005e4a38, 0x5aab3800568b3800566b3800460b38, 0x55ac38004dac380049ac380045ac38, 0x4e0c38004a0c3800460c380059ac38, 0x5e6c3800566c38005e4c38005a0c38, 0x49ed380045ed38005aac38005e8c38, 0x568d3800566d38005e4d380059ed38, 0x4dee380049ee380045ee38005aad38, 0x4e0e38004a0e3800460e380059ee38, 0x566e38005e4e38005e0e38005a0e38, 0x569338005aaf38005aae38005e6e38, 0x556a4000516a4000456a40005e9338, 0x49ea400045ea40005d6a4000596a40, 0x5dea400059ea400055ea400051ea40, 0x5aaa40005e8a4000568a40005e4a40, 0x568b40005e6b4000566b4000460b40, 0x49ac400045ac40005aab40005e8b40, 0x460c40005dac400059ac40004dac40, 0x5e0c40005a0c40004e0c40004a0c40, 0x5e8c40005e6c4000566c40005e4c40, 0x4ded400049ed400045ed40005aac40, 0x568d40005e6d40005e4d400059ed40, 0x4dee400049ee400045ee40005aad40, 0x460e40005dee400059ee400055ee40, 0x5e0e40005a0e4000560e40004a0e40, 0x568e40005e6e4000566e40005e4e40, 0x569340005e9040005e7040005aae40, 0x556a4800516a4800456a48005e9340, 0x49ea480045ea48005d6a4800596a48, 0x5dea480059ea480055ea480051ea48, 0x460b48005aaa4800568a48005e4a48, 0x45ac48005aab48005e8b4800526b48, 0x59ac480055ac48004dac480049ac48, 0x560c48004a0c4800460c48005dac48, 0x566c4800526c48005e4c48005a0c48, 0x49ed480045ed48005aac48005e6c48, 0x566d4800526d480059ed480055ed48, 0x49ee480045ee48005aad48005e6d48, 0x460e480059ee480055ee48004dee48, 0x5a0e4800560e48004e0e48004a0e48, 0x5aae48005e6e4800566e48005e4e48, 0x5e934800569348005aaf4800526f48, 0x5e8b5000568b5000526b50005a4b50, 0x568f50005e4f50005a4f50005aab50, 0x5e935000569350005aaf50005e8f50, 0x569058005e70580056705800527058, 0x5e935800569358005ab058005e9058, 0x5e6d6000566d60005e4d60005a4d60, 0x5a5060005aad60005e8d6000568d60, 0x5e70600056706000527060005e5060, 0x5e4f68005e936000569360005ab060, 0x568f68005e6f6800566f6800526f68, 0x5e936800569368005aaf68005e8f68, 0x5e6f7000566f70005e4f70005a4f70, 0x5e5070005a5070005aaf7000568f70, 0x5e937000569370005ab07000567070, 0x5e938000569380005e937800569378, 0xb9062010a9062010a10620109906201, 0xa9462010a1462010994620108946201, 0xac462010a44620109c462010b946201, 0xa9882010a188201099882010bc46201, 0xac4a2010a44a20109c4a2010b988201, 0xa4a220109ca22010ac4c2010bc4a201, 0xbd622010b5222010b4e22010aca2201, 0xac883010a48830109c883010bda2201, 0xbd883010bd483010b5083010b4c8301, 0xa9ca3010a1ca301099ca301091ca301, 0xa48a30109c8a3010b9ca3010b1ca301, 0xbd4a3010b50a3010b4ca3010ac8a301, 0xac8e3010a48e30109c8e3010bd8a301, 0xbd8e3010bd4e3010b50e3010b4ce301, 0xb5223010b4e23010a4a230109ca2301, 0x9a0c4010920c4010bda23010bd62301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb4cc4010ac8c4010a48c40109c8c401, 0xa49040109c904010bd8c4010b50c401, 0xbd504010b5104010b4d04010ac90401, 0xa24e50109a4e5010924e5010bd90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010b4ce5010ac8e5010a48e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd525010b5125010b4d25010ac92501, 0xaca25010a4a250109ca25010bd92501, 0xbda25010bd625010b5225010b4e2501, 0xaa506010a25060109a5060109250601, 0xa49060109c906010ba506010b250601, 0xbd506010b5106010b4d06010ac90601, 0xac926010a49260109c926010bd90601, 0xbd926010bd526010b5126010b4d2601, 0xb4e26010aca26010a4a260109ca2601, 0x9a50701092507010bda26010b522601, 0xba507010b2507010aa507010a250701, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd907010bd507010b510701, 0xb5127010b4d27010ac927010a492701, 0xaca27010a4a27010bd927010bd52701, 0xbda27010bd627010b5227010b4e2701, 0xb4d28010ac928010a49280109c92801, 0x9ca28010bd928010bd528010b512801, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010bda2801, 0x6a883110bda29010b5229010b4e2901, 0x6ac8311062c83110828831107288311, 0x7b083110730831107ac8311072c8311, 0x628a311083c83110834831107348311, 0x62ca3110828a3110728a31106a8a311, 0x730a31107aca311072ca31106aca311, 0x834a3110734a3110ab0a31107b0a311, 0x73543110ab1431107314311083ca311, 0x7b16311073163110ab5431108354311, 0xabd83110ab96311073563110ab16311, 0x6a8c4110628c41108c1e3110ab9a311, 0x6acc411062cc4110828c4110728c411, 0x7b0c4110730c41107acc411072cc411, 0x7314411083cc4110834c4110734c411, 0xab94411083544110735441109b14411, 0xbb564110735641107b1641107316411, 0x9b14511073145110bbd84110a3d8411, 0x8354511073545110bb145110ab14511, 0xbb1651107b165110731651109c14511, 0xab9a5110a3d85110ab9851107356511, 0x9b146110731461109c1e5110bb9a511, 0x7b16611073166110835461107354611, 0xab966110ab56611073566110ab16611, 0xbbd86110bb986110ab986110bbd6611, 0x835441907354419073144190ab9a611, 0x7b16419073164190ac144190bb54419, 0x9356419073564190bb1641909316419, 0xbb564190b3564190ab5641909b56419, 0xb3964190ab964190a39641909396419, 0xa3d641909bd6419093d64190bb96419, 0xac964190bbd64190b3d64190abd6419, 0xbb984190b3984190ab984190a398419, 0xbb9a4190a39a4190b3d84190abd8419, 0x941e4190bc1a4190b41a4190941a419, 0xbc1e4190b41e4190ac1e41909c1e419, 0x828e5190728e51906a8e5190628e519, 0x7ace519072ce51906ace519062ce519, 0x834e5190734e51907b0e5190730e519, 0x7354519073145190b3ce519083ce519, 0x931651907b165190731651908354519, 0xb3565190a3565190935651907356519, 0xbb965190b3965190a39651909396519, 0xb3d65190abd65190a3d6519093d6519, 0xabd85190a3985190ac965190bbd6519, 0x941a5190b39a5190a39a5190b3d8519, 0xb51e5190b41e5190941e5190b41a519, 0x8354719073547190bb1471907314719, 0xa3167190931671907b1671907316719, 0xbb567190b3567190935671907356719, 0x93d67190b3967190ab9671909396719, 0xa3987190bbd67190b3d67190abd6719, 0xb39a7190b3d87190abd87190b398719, 0xac1e7190941e7190b41a7190941a719, 0x6a90621062906210bc1e7190b41e719, 0x6ad0621062d06210829062107290621, 0x73106210b2d062107ad0621072d0621, 0x83d0621083506210735062107b10621, 0x83546210735462109b1462107314621, 0x7b166210731662109c146210bb54621, 0xbb166210a31662109b1662109316621, 0xb3d66210b3966210b35662107356621, 0xb39a6210b3d86210b3986210bbd6621, 0x7354821073148210b41e6210b41a621, 0x73168210ac148210bb5482108354821, 0x9356821073568210931682107b16821, 0xab968210a396821093968210ab56821, 0xb3d68210a3d682109bd6821093d6821, 0xb3d88210bb988210ab988210a398821, 0x941a8210bb9a8210b39a8210bbd8821, 0x9c1e8210941e8210bc1a8210b41a821, 0x6a92729062927290bd9e8210b41e821, 0x6ad2729062d27290829272907292729, 0x7b127290731272907ad2729072d2729, 0x83d272908352729073527290bb12729, 0x83547290735472909b1472907314729, 0x7b16729073167290ac1472909c14729, 0xb396729073567290ab1672909316729, 0xbb9a7290b39a7290b3d87290abd8729, 0x73149290bd9e7290b41e7290b41a729, 0xac1492908354929073549290ab14929, 0x931692907b16929073169290bc14929, 0xab96929093969290935692907356929, 0xb3d69290abd6929093d69290b396929, 0xb3d89290abd89290bb989290b398929, 0x941a9290b39a9290ab9a9290bbd8929, 0x941e9290b4da9290b41a9290ac1a929, 0x62928310bda09290bc1e9290b41e929, 0x62d2831082928310729283106a92831, 0xaad283107ad2831072d283106ad2831, 0x83528310735283107b1283107312831, 0x83548310735483107314831083d2831, 0x931683107b16831073168310ac14831, 0x93968310bb568310ab5683107356831, 0xbd568310ac96831093d68310b396831, 0xb41e8310941e8310ac9a8310b3d8831, 0x7354931073149310aca08310ac9e831, 0x931693107b169310731693108354931, 0x93969310b3569310935693107356931, 0xbbd69310b3d6931093d69310b396931, 0xbbd89310b3d89310b3989310bd96931, 0xac1a9310941a9310bb9a9310b39a931, 0xbc1e9310b41e9310941e9310b41a931, 0x82928390729283906a9283906292839, 0x7ad2839072d283906ad2839062d2839, 0x83528390735283907b1283907312839, 0x73548390ab1483907314839083d2839, 0x73168390bb948390ab5483908354839, 0xbb1683909b168390931683907b16839, 0xb3568390ab568390935683907356839, 0x93d68390b396839093968390bb56839, 0xabd88390b3988390b3d68390abd6839, 0xbb9a8390b39a8390bbd88390b3d8839, 0xbc1a8390b41a8390ac1a8390941a839, 0x73149390b41e8390ac1e8390941e839, 0xbc1493908354939073549390bb14939, 0x93569390735693907b1693907316939, 0xb3d6939093d69390bb569390b356939, 0xb41a9390ac1a9390bb989390b398939, 0x73149410b41e9390941e9390bc1a939, 0x735694107b169410731694108354941, 0xa398941093d69410939694109356941, 0x941e9410941a9410bb9a9410ab98941, 0x6a1020005a1020004a1020bc1e941, 0x6b9020005b902000539020004b902, 0x4a182000421820003a18200064902, 0x431820003b1820006a1820005a182, 0x4b9820006b1820005b1820004b182, 0x4ba020006b9820005b98200053982, 0x5bb020006ba020005ba0200053a02, 0x64b820005c382000543820004c382, 0x5210a0004210a0006db8200065382, 0x5290a0004290a0006a10a0005a10a, 0x4c10a0006a90a0006290a0005a90a, 0x4218a0006d90a0005c10a0005410a, 0x6218a0005a18a0005218a0004a18a, 0x5c18a0005418a0004c18a0006a18a, 0x64a0a0005c20a0006e18a0006d98a, 0x5c28a0005428a0004c28a0006e20a, 0x6e28a0006da8a0006528a00064a8a, 0x652120005c38a0005438a0004c38a, 0x6da920006529200064a920006e212, 0x6539200064b92000543920006e292, 0x4c31a0006e21a0006e3920006db92, 0x5439a0006e31a0005c31a0005431a, 0x4c3a20006e39a0006db9a0006539a, 0x653a200064ba20005c3a2000543a2, 0x5432a0004c32a0006e3a20006dba2, 0x6db2a0006532a00064b2a0005c32a, 0x5c3aa000543aa0004c3aa0006e32a, 0x4c3b20006e3aa000653aa00064baa, 0x653b200064bb20005c3b2000543b2, 0x34000000240000000c0006e3b2, 0x7c0000006c000000540000003c, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0xf4000000ec000000e4000000d4, 0x1640000014c0000013c00000124, 0x1ac000001940000017c00000174, 0x1f4000001dc000001d4000001c4, 0x5740000056c0000056400000204, 0x5d4000005bc000005a400000594, 0x60c00000604000005fc000005ec, 0x9b4000009a40000062c0000061c, 0xa1c000009fc000009e4000009cc, 0xff400000a5400000a4400000a2c, 0x10440000102c0000101400000ffc, 0x111c000011140000110400001054, 0x116c000011540000114400001124, 0x11bc0000119c0000119400001184, 0x1214000011f4000011ec000011cc, 0x124c000012340000122c00001224, 0x12740000126c000012640000125c, 0x14340000133c0000132c00001324, 0x14640000145c0000144c0000143c, 0x149c0000148c0000147c0000146c, 0x156c0000154c00001544000014ac, 0x159c0000158c0000157c00001574, 0x15d4000015cc000015bc000015ac, 0xee000001cd]
private def sub_c_0_0 : List Nat := [0xd3f04800709d3d044003f97f4ff1e50df7f2001e63ce2a6ff0001522a6f35fd000796f246fbf900104a08c13544fe0003f77f4fdc003fc7f2915fb8007ecfdd223f87ec00385eb2e16003856b2d6400358f0b001c2b58eb1, 0xd7eeb40070ad7ceac0041382aea1d4800754e9c483a8001c29d3ba8752325d3800e14eb5d53ab194ea800443883109aa4150010fa1fb5388104c003f8826fe00041482d05551c13000fe1fcc11825a81fbbf63cefe000709, 0x19310f5f000e14eb2218007ecfddd2c4079e79dfd970546f69d12442d8e45ed8e1202ede20bba884000291897251040070a744e88003a70e31000070a74ae94003a7d8b0fc00709d870f80070ad8305800709d8105400709, 0xd7c1cdd1bfe3d669200442000fedfbbf674b101e79e72e0f4d054427b2735ed873632e89ff9e934d002210007f6fddfb3a5880f3cf39707a682951400885af839ba37b65b8d23927b9060818507751080070a746e8c000ca, 0xd95108003a7123b04003a7d93b00003a5880fedfbbf679e79e213dd415005d4417d7ef9f60431128d51d14324881d5d1c42000fedd287340ce8b6000074e13b5f8007ecfddd2c4079e79dfd9707a682a213d82d8735d13d9, 0x4127a20270e000ea3866bfd830ab86800754e9c26f0c001109fb204d8afdcf39e87b5b24003f62d5b0dd16be7465bd04bdcd8a000b6a077b7b0c003f8752fd9d5bad82b05b6143ed890fdd2c40885b1b5fec77cfb0360bfd, 0x86408789000e1208410800751b0608711001c41d124540ee8ded87539af7388000d7c1cdd1bdb412735ee710000fe1d4c427ec81362bab75b0560b6c287db121fbf72d3b1b64bfde1ae87873a3d7ce89039ea807c3c001ec, 0x743c41ee82180282b64ba4042003853a4748001d5076d92001d4bf67ef1090270f79e79cf46c5743c4764f12745af839ba37b70c504bdc86408410800752fd9fbc42409c3de79e73d1b15d0f11d9291503ba37b70c43abdc, 0x4c2140c3b9ee280004b1a7725c4c003aa12fc48003f7415b25d2710000fe1d48217eceadd6c1582db0a1f6c487e5ab633d4d8bc34f43fde1e001d3baa0e0136216c5000e9c3884e847108003f77ed109026c5e1ef3cf39e8, 0x73dc64002a38147a1dd05030ee7b8c00086f00a0e1a84c2141f0b9e30fc5c003aa74f094d335384905c38870786e484b437805070d42617a6eca050dfe2c000d312072425a1b9a8244ecb8a800e14eb1c9be0241c4e0141c, 0x751c4a21ebfe2cb6429424348f81e939339d105cf8e4e32003853aa74eeb1f141784a1c038b53849c50d3715731c5b8b896242e7f8c9a82e106df918a2d90882839e7223878b0007a6f878c4083d67b5513ec4c908828187, 0x30e68a13bafe1854de171f000e51cc9a530e5b5f1f1e001c738cc22835c335fc27886b64c3c287c0f51ca09539ae7dc90e5e3a0038cc1a348f80d2c37e3507deef1be38001d3baa09a6121571b000ea9d3870e340021141a, 0x75efccb4f2400107f8d4348030696ca61e45c9221f16d83c900072312a325f242586a47102bc372c3ff9200073ee4872f23000e5360be284b02b909e73d037de0f22000f0de2120e42000c3f1f849c80006c1e3c471d41ce, 0x84e691f01ce73fc9029443e4a0038e851851c90003aa0a7c740018730cf838e000845c678e71d83fc6a1bf207c1c938c80039bc678e71d83fc6a1a437845069ea3e1e49091f1ec12d910f8f3ea771c8c8e0957850d4a9205, 0x30e98ddb3b783c8179400081aff9322057a4f8cc3727000a8d51408e4c0021b402839039fff25e3a993934437a4984d21cd7c7061cfa050a4f93928007ffc75324437a4690c31cd7fcf8dcfa050a4f939300086d072142d8, 0x4c6149f039f39dc940041ce390da1bf1ae4ad4e13be3831c338ef278864839405283cedd02f25000e5dc916be50001c9b982d9c9c00437e350da0141ce4bc9931be48510678671de4e691f03d272661c7211e83bca392800, 0xa4e7f958007c07378c986e4bca4d2354e550cf8d41b7c262b95000d83caa21b9fe49ca8006c1751c788e72a7a86978ff2a00098c72c28787c339500084fc338ec24887b079480086d00a0e71ce4aea389443d7f0938b1a4, 0xe25cb396f2684302d0292176fca80072a750f80e6f1930cf53929a46a90cf8d3e131508395c43e3dcb48fbe4832ed902f2e00106a002620a2e7cc471d86cf80c4c23e35cb1ee9a2e5a001d3baa0e01da19f2c001afe12a63, 0xe55cbcd2354e61c6a19ba8d8310dca724e47ca8004237c262b98000e54f80e6f1930dc95f1f2975109386423e350cf891a8e4fcb89172f000f21e2bb22a7cb8007197c0619ea725e54ea3973e3831093866bf4bd10f8f40a, 0x832f65029e77dfccc001ce34a619f1f2975104e12433047c338972ee4e48b99000e1208c11800e33c97951a5e19c7621ec18486196c3d27270978b713e5e3939880074f0d848c33d8b0944b1a773fcbc00719e4af81ea1cd, 0x872f14a9713864fc102c39000b638a3e48320aa1c8008700a8150007550e21c00074f0ec384388700021c439874c621c00087b0ee1e3198760038cf25e55cc9ee9a282fc31dcb937fa69618c337a473b973b25b1c50723e4, 0xe35cc9e93dd3450ce0bbfde190e7897297cc9816c40d85079c4abef7245b490bba8720038d719e4bcab993dd3450cde91a57270e4910e6e5303530439001c6792f2ae35cc9c9c437ba68a0bf0c34b0c619bb9e665a5fb3ef, 0x73a0004a04f84f0f0003f63d0085fb9e7803c420443a804e89cf245544e8e070968760038cc3a87400392f2a34bcc61cf1ce3fc81f1c18e53afe21f1ee25cb79642140af91db92187400398c398470e40072a39dc67929a5, 0x106dd443a801a9621ebf8489802839ed4a0021b400836ea21d72d85d0875284f4c0e7b528007c706212205d7ef91db9211fee51ceb91309046090c975ce8f536a087ba8751ea2d4a0021c6a3d460021c6a587a0038539d, 0x75ef186ff31000d5221ebf129095c8b9e0a438b8cb93311cac003a8874d4f89443d7fc582971ce3f00b95989310f839280012625221f1f000e45cf11ee32e4cc471c000e49cf8e1e320020dba8d4bc4a21ebf849c596cea5, 0xe39cc80043686fc979880087506dd46a5e4b0021b354e57cb610c257c9aff988c909f08102bb623e3fdca3997245bf52800836ea352f2586cd521d400e57cb612ebf7c9085c8b9e23fc993039473302e1016f3089787fc09, 0xe4d035320df80bccc0039173c985f1c1840a3fddbf3200014931b9f312621f07310010eb52f0ce3b10f98f32751b061bea500110e122d90a1c59cf4004c1cc8006a5e3b10f8643ae62d5360f3284bcc4004430a5cac4a400, 0x7fbafd2f443805023897294c013dcf7330010e9d4733e3b09c27b9e4c298204733000ea352f1a87510f5fec18050db98c1ee67cca13850e6600221ebfd4bc6a1d41ee64328283e3830815f23b72403fdc9bc234c629cfbb1, 0xe5710f98f33d4bc6b5fc17d830d9a9be4e4b0a20f43a4c903b931eb73cf41cc05040a479db735001c9799c3a804f5204354e6910f95ec1e560038ef248506253139fe6800399ea5e34ea392c33e4a00352f1a875cce0bc33, 0x82f07b60c366a70a1f273574cf4a0298ae6d0386539173c47930b98e6f074b70ff764f0c0700e001c29ce73700110f5f8ca0a0e7e0e96e40ae61db11e1940035fc3ae4c7b1cf3d07b0fd4282053cefa39b000e14e99d3000, 0x8489916c3d3314f81c9f13e5e39065000e3b08f963a884e13d3039e1940039980e6a6d521b00e001ccf92f2b01c32b8ef34851c91f0263310e7c07000e3b001e9353851c913198873e3280072be4bccf52f1a87510f5ff31, 0x724f60903983d67b5f672f00003a0e35419510f60f2be18e9a1d2d84c1c50d339f724481cc1eb7d85c0f6bd8e28002127165b1cac004437c0e4f89920d4a0038509612aeb1d300001d071aa43a80032a21ec1867c6b62c23, 0x747028b7b9f7bfc990443c000085fbbf679e79cf4401805c460bf0cd7fc42044228670ec4a43c81ba978a43b0010a20725f54709e0871fe280000741c194e9b529a673fc99aa443d83caf8643ae29ca53172fd4a000d31a8, 0x7c6e884a0230000861df1ad8b0061bc1bd830f38ef2f746915d1094869090390508450ec006c112dcae12c220a5cbc00074d930d7958007ecfdcf38217487b5d01707c30f1d116d7aaf78f52068110f0000217c3b075f094, 0x87db121f823d8bb23606cae3408797c02879c4a06426e62e892296d746f544b2a2817ccc0009409f09398800e3481204f2f000ea787c3b750085fbbf679f05cf39e8d7f009ea409e210e9eec2286702011f127b0e91301e9, 0xd890ff646c0d94fdf5f736746e90f61707c0f5d041ed80fce0003a8e2509b8ec2301c13c39735e6c0020ec20e35cd400733e69ccc00734d7ce8cf616f73fcd0003a23d45b5cf734000fe1d4f0f876ea1fb3ab75b0560b6c2, 0x82db0a1f6c487fb23606ca84bce9d27120a3099d2000043c3e1d823e35b1799f387a8e88f539e874e921e20680ce90003a779f02c38c0283898c27425e7400205bd6347ce4003f8752085f0bd4750fd9d5bad82b05b6143e, 0x7f0ea410bf6756eb60ac16d850fb6243fe1f0edd4023e35b17646c0d95ccdea738744914f53a3814e7a1d739748259a9c1c819098293b71c9c9c3a71d84208c003f8753c3e1d823e35b1799f38744915d1ba87eceadd6c15, 0x80f0f0000237f60861db5412d091d1a44745cd8287318690883943b000085fbc37e25cda064367447b4f4a0680d0ec003cfd8bc6811bfb042fddaa096815091d1a44744141dd121725c4cb73d47c0f5d51a083db01dd2000, 0x8050ee1d4367aad4d30c2474800010c02046f9e1dbfb878e8922206747c3c2935376f0339891de4ee461d8003d2391031027fcf41ffbd1347cc4003a7863061ff0714c307387800046fedfbebe0a0e8e122086a7030f69eb, 0x46fec10bf774902e12f3a8770f387c0a128e890316c80cf5cf6ba4000a8d2fbd484869787800042e9205c3be74f3f62c25e3408dfdbf77aaa892fbd78485c04a3de74481a1e000875c99eac3b000f3f62f1a046085d23e7, 0x75208dfd8217eceadd6c1582db0a1f6c487efddd21e7879b2b606c8e19b175fc23e210e9eec338445c1ec7267b25b8d31887c808c00023042ea360f0d802f9f8d71001d07e1e000042f3f8d3a4751b061bba4000f3f62f1a, 0x813c41fdc33e5b069d40cae3b0a1fd8007ec08dd29e87425a9fb9e7e5e08604f107bb0ea01443e24e939340e34ce99cfbfb001035cf71f748001fc3a97eceadd6c1582db0a1f6c487e08f636c5d8fc37603fdd9408c003f8, 0x85fb02374afef8d3cf2d4f538843a744e78f56c0000ea44a820e4608000709040080003f8752fd9d5bad82b05b6143ed890fdfdf1a79fb1b863fd751c4011c43043cb60d4281950f00002374b10c10bf77ec79cf472f, 0x3daeb4003a27eefd810820046e979a3e12d2e51fdc43874f5471bb609e986113ab000fe1d4bfb046e96218217eceadd6c1582db0a1f6c487fc6b883cf7fa5ab633a87a8f81ca70c878082146c0d7c24f91c27310b6611020, 0x7ff0f1d689540d029f2ba8e3b06e1f0007fcf41d6c3c000ffde89a375a00010820046e979a3e1886914f63a27561c9d6c1583024e0b3e5756001d50760a70820b00009ef9789093869054003f77ec5a4103fb2e0821ebc07, 0x40fdcf4a067aef78b843e000081fd82374b10c10bf77edcd1f0b942d2eadd1ebe7447a9cf43a87c395db8514c708f8643f84cf95d4170802f5cf6bab001c484af2b87e001d5ba304710c10ebe74ae88f539e8741d0103fb, 0x7ec08dd2bab7425a810021812fedfbc3e7465bdd12083daf7deb97004000011c4374b0f9d1a457441c810bab8040820abe382dc7df2ba200008011c43d7c1d21fba287cf978e8518430f8003fb7ec08dd2bab7425a8b6bd5, 0xd6600384ecdd66000106cc87c003856cb876001d5bf77f6001fc6b67ee001fc6b5756000103a274a00384eb47440001002104600384eb3042001fb02104710dd2bfb756e860116a0410edeb16f34ee8df205131308810000, 0xe1608e1d8008770fb59eb4d6d0c218000d81b0b626c6e190b61800085d0b6182d985a001d3ed3d8c001d4ec4d8800384ed2d88001fc6c2d840021c6d1d84003856d0d80001fc6b6d6c0021c6cfd6c000106ced68001d4eb3, 0x825b0361000040fe350ec0000fe0106a2d7400358eb2046e95d5bf787dad35b6b78803f9ceeb9000f2dfe6b8000e9f5d6b7000ea75b6b60010e35ceb6000ea75a6b40010e35c6b40010ee1f6b3000fe35bc3e000eae183a5, 0xe3a7b21ebead4c7acd140f6a62561a392d8c480393c772c61c70b9e7ec0038d421e3bc3220419834d4f89095e423f9ccec440881defb9f7d4fa5f91703d6f4b63000880e51cc96f408fa762000d83a988e43d73ba8e08eba, 0x12a481c96c400110221f1a7ec3f9dabc340854c81bc283308490f1d7cfc860d3e584cea200bf53db03d308e58781c9033967ec00215c40887c69ceb94733b1208c12408fd9dabe27d3a8350ba84129175141b832f45f46a3, 0x7e4828f3c01d8e003533ae78854b64000e3bca60dbe6e35b24f3c1e7bb034c32607b70218cec70010960bbe26a869f8d3f684908f6244312dc4dcff18813b19323a0810628c33df7bcc636200078f098906c6001c75e3c26, 0xe3a482136cb00062a13722351007650006a869f9039f73ce4470ec7000081fc42b775b11d46c134510dcec11825a87516a387ba99e1ec77c90a20ca09e3b089e3902d88003533b5d51aab559e8786d5363ec8e425b60d3e5, 0xd8204c09800832d521241e7ec258286ca787c4f663927a89860539e7fc3821d72839ae59d98130260021c0130260038539bd980020cb548481404b41ee35085fb121d8ef85ea261d94ecf658e424101e13264d94001d03b3, 0xd9c485ca71e732e7608c12d43a8b51c3dd905a8d13e2026000103f8887c75aa42b787b34d3f20725af84ab9184d0688011c344f375341187b04b51ea1d45b38003f87a8e507011c8150901a6cd000ea38671de2509b65000, 0x73ce46040e2da40004991e723b44006c9e568218c3e57710d049ecfda00008111e72ce47946cf0010acd16c2787b0621ba8d8804f8f3ae1fe549edbc4e35c760dece000081fc4196a907b8d421856fd809c43e3bb2a1a401, 0x868f138cf250e83fc0042b751b04d1443d84f0f67121851b4b8ebc4d9c001d46c1886f920cc28e3bb420fbf687508a0d1a2857b47696beda654b643ae87a47351b9dd7504760412da400360bc3724470b7b99da60021d732, 0x6a90907f896e2648762050d8e3fc006ce82efdb8d42534ef8a15c431ffb4890b9212b0986571d0e90847f800732e74b5411d4d04a1eec0d47aeb69000887b3a0bbf6e35094d3b547c4f0c90ec473204f8f16a75c3fca93d0, 0xd5704b606bad470f7536a7d53b1000417e34fda11bd47c3091f1425856ee8f440ad57b19e1ecc82304b606bad470f7536a7d53b18006c6315b2d306c60003ff60c177ecf5212b5484804c28261e64ffb95318d8800367425, 0x6a9b18000ffd88e51d0c4384b05c90f1a7ecf0e118e0e3bb2a054268450d0718950e4e59c8f28d8e0007fec472910dd411c786485f2428833c7481ed0845b18000ff857b0612c177c4d504b3f67a9b1363121787b3070411, 0x242985e1c0a1c004c006c7d8c04c7fec4728e8621ba8238f0dda9212a640df2428785c7530ed07fdcaa0fa0575dc69f93e12d204c006c60263ff62394886d5212be4750472143c3e3a40de26d0835cab68ec7001b1a12ec7, 0xe3508e116ca87f0061a3180e50d47fbb8d887b413bf2d880038d422868c621ac01838f1ddc12104ee5dc93f22dc69cf3be17ae5a76200004009c1380087009c13800200481cb391e503fc000ffd88e85ca6c6d8e04e12c24, 0x241091c9f17da6001fc0367a701cc50e4727b4c00013e34fdb65c023d0381e195372ce47939207e90e813ece0010df657128430d98c6cb000ea360c43d930d18c07286ae45cb2067caee21f920e51b1c000e2200ffb63000, 0x6c7ae038360005b8c53dfe300021bc1c751b2a21ed3741c61a9f17849b4c00437d9507369ba0886ea1f140286d09a0618a3d0f4df0bdf7e8739ef206e20eda1211de30001fc050068e7b8800086eea20170c887b4e13353, 0x1d07f8b8007fd06130ece00004e15c2582ef8a1271a7ed0de0141c4c3029ff1e8d9710c286ce73d0e8c3b187c308769bb77860db8bb93244f39e0c112d304b536c087baeb51bce00105f8d4267e80d81b0007f1c778c3a0, 0x1af9d33917fe5b52fbd48147a390800e405a7546aa001a9b546aad50000f3eabe400038d422e30f85d8c3439cc61eff18001c6b89443726e8220122844f87633b139cf7c813b2e30001e73a80270de0141ce3507b67318, 0x83804e122d87caee2113ed48bc8a1a3182010d79092072fc8400245245c898c1027fce5ddf9ea4bee9a04c0b3cfc8800245e44400a93fe72e97dd33ffe440009171248bc85cb9207fe97c7240a7407a0d43d47beec4e7722, 0x107390b547c4f95dc42c7da47922f2a723044d29a4824f85ea6c03d1aeb55c0bd470f7541697e7c48913a077e39397800e14e6b95000e4b05f8d440847c94003a8d830ab9280082fc69f1401869aa9f972140dc88003e2, 0xe720020e0135b1c779911f7747a1ea40934a991d0408e6681b9c00082f1020e013e34f8b92f21129cbd6c71d731cc88f91e7747a1ea40934a991d0400e664039a000e6b074c571a7bdccc0041c722f08d2bd43d0381dd732, 0x27c69f1734e630916c42284c81a1a3fee24091d016c350f7812000040fe012024001cd12241788107009f1a7c5c944a73884509903739723cc8d29a430af50f43bae463821fbc47407a798c063ce399dff3100047c8f3c7, 0x8444118c100796f221901612ce5c0b0007520580b000e2f0bde5c11825b035d6a387b08a0bbe284909b8d718e45c4a21ba0e42e59df6be2d3aab546a6813aadd71e830aeeb91f1800105f8d024e427a60572100105e2041c, 0x765cc40043486ac639100083825b8a9a678ee4890f15001089c9ba0d8dc6073122803c840041c845b1f8c70c846ee5e471ad92829fec31886fb58c016864fbc909e8e26f538c000770f97866c5e1bafe18bed40e9160e423, 0x82497f6039ed75afb51b9787bb20b53ba2a6ec40781778803c003a902e05c003f801e03c00170350fcb9c000868f78d473400105f8d426e446a1e9c24630ff9ef25f39b02dcf824d7ce5b98922204ecb9880078ef10a98df, 0x72605f620008444008271802e0021141c02705df142484dc6b62443e43c57911a87a7cc5ffbdf4be616053fe04879c07bb8200489df00f000f39f1ad88450721342c82fc69f1734631ce1e9be17be79dfc96e34efca08bff, 0x108a0e00f751b0763c43d9308e1a70c200f1de211c01e0021141c01fc3211f1ad92ff618c436310c84b6c4e30f950320a7defb9dc9e8208f51e3f1324203c0071534ce4b8c000242481e3f1500003f86423e350c6116c9, 0x24001fc0120240022189478e47dcb391e4fb1c006c483803daa422d9308f866ca7c509b95c0186a24f9ced0d9ee45f9bb834a690f39ed7c2f5cb4bd700107007b54844ea360c43d93cae11c35e19b41cb90278ef108e6c4, 0x30afb5d7a450480480041c6a8fc0121e80480020e3d46a85a9f80240010bc07c1c7af10c4a72a82304b606bad470f5c89a57a8e5b63ec46a908a11be1e1804e0bbe284c09397827349aae05a44741aa3878e52d3019df812, 0x8862536235485ee59c8f2a34b045ea412d81aeb51c3d024ee922bf03d1aadfec0bd51c6b62be184c5a4d23f3740488723bf0240020e00f7af10c4a39134af51cb6c7d88d5211012e344120bbfd865c3070102772f15e320a, 0x867034916c40002579242f00003e0e3a8d83ca621ad8e3a13e1442304fb24c30ca722e79d31a6e32f5c006c909f0e5e939e4c009c003a8e25cb00900083908807ec47afb1c0911f23d09b864237904100780083803debec7, 0x726e81306c4772f21e31217c90641570f0000801502a00108df1817d9308a1cbd24c013dcf017000fbdf1c23e350c5c9ba002eb61306c4790f1b8795302e00211f1a838ee5e43c62430658c4397baec4b4f0f001c68820e6, 0x5b0e45cf428e326981500002fc338bc245b005c0041c847c3f94817e59c480b800839c3f94c23e3405dc9ba0054389e29042450cc0b800847c6a18ec4772f1480152d4b0e61939e055af9cb82a00108f8d43102f0716c027, 0x754e9ddc3e52410043841f09b0aa113ed74ce5dc90912de5a7873da122001d3b977245bd22bef7762448e394122001d5442d88001d3f0a09a1c20dc4212eeb22100087508e0e00f0250a1aa0ca7ae0ab5280085f09c0b84f, 0x309c60007264c2e7c48f13001009ea1a7122001d53a7e14ee1f2920836f9a138705b2f188241f09ceb04ab9234cf4848f0f09c000731ed771c3c003aa74eee1e940181a1c1510e27bb07e0704d84e2453098409ce8448800, 0x74faef5d8001be38208713001c335280e835b13893e6850255a9c2709dc4e06f313db0175280001fafd2f72f81109cf6ad909d0a39880001f07e1d093da2e45cf3b8e427b5e7c084bdcbc0071823e38f8dba1e42001e3b94, 0x1fd0cdd411c836f99fa7133daf3e018761c4e68003a7e14ea8383fd120e6dce3cd1921d88e39a82038dcf40381a4061b41c6a6692073e04c66121441f0a61d800421e35b2796400750471fa7133d70139a00074faf35e000, 0x7ef0fb5a6b6d6faef5e6b8e26f3f5ec1a86ce68818e5808e6c006cce48145dbb9ae1ce68006bee19ca9fd3fc794e69f3bba74c4704b443e69cb03a4238663f9cd000d7dca9fd3ca7f9c335fc437322579a07480106807319, 0x79425464f2be55c91ce4050ec389e63cd0ec00071c02798405e6000804f3e02aa27fe1d5d0f1b83b07d303cc000f31e53cf80b07f8641b7cdc3e0687623c1d80071a7390ddcec407380038d0fe86ee70006b1d6408dd2bab, 0x766ff00039474238080bc27f80035c6b1d6408dd2bab7ef0fb5a6b6d6fc3386b9d23904389c057361d864bca6a7035e60007fafe9e4aa281d011a992084ef348191c83900930bca001006074101caf34820e480a324006cc, 0x800b6028a6273fcd796b197feff38d440836ea39a3e21fc811ccf38001c29d3baa76aeb03809012f06829ad8848f0a1035486c81080b99e680020d4004c4b639ab197fe62219c0475109dd6b54854625fe07373ce4471101, 0x46e95d5bf787dad35b6b7801ce009c28e7507a0842a86c0cc27b1973d0379540330e47789ecc7281d4198007f00cc19800835c779d71ae5907a0eba86330a213c366a9ce80041b843081d431984b0921b354e740020d71d, 0x81b051a9f1fd6b0a20742a8200c01800083fc31f33fae54f2e02f0f795035a989381dcdc723ca001c29cab95000f3019c1fe3bae358eb2046e95d5bf787dad35b6b7239c4e0842a0ec03872903809cec0041fe3bae358eb2, 0x1be0c20739581a24f8fc43e6f040723d2348f41ec0733150721426306000207714547c338ec1082f10f60b95000fe9e4bcb240f3789921060001fd3c9e54f2dcaeb1d64085d141fe18f286f830e28481e6f132420840070c, 0x4c4f2c007127cc0cdcaba2792f280041c01cf240041f01fc3797c275b30a0271ed80b0212f3a2001ac75902374aeadfbc3ed69adb5bec1238e75ca800d70f320f833e76e75e6ec185fb30181201920cc000217f4f27953cb, 0x7b8c679d800828f4b8a73b81d0a39e73d126691d23911c30500041085498f9e80084f0352ff3c0010bda99a681b09f8c84f30ce479d80085fad5c9428311c500009534ce4b5a800796f31a9c1400103613a6079800207428, 0x58ff9cbbbc1c5afb553917646179f0000400b0160008700b0160003daee3878956a6480273977250a9e43ed34e05504a4574209b873bb1c64061e026000081fc02604c001d481502a0016cc2781c98f9eba1344624d2bdb, 0xd75a8e1e81c127b448f39678bcf96c985854fb5d901548baa9de015000e51cc96de7c002141ed771c3f8d43082304b606bad470f613ad9854f21f6815e7cffd513fe20281ddd9e7d54f3dd93b10380700070903807000319, 0x1c344ab53d6a69a1392073e071ca3a11ca0700070d038f738d9a20380018c903e30f1ded98703800364f1a83fc34091ede1eee01342802a390a93ff78a40d6cbc802a0000971ad9307f868268507b5dc70f861046096c0, 0xd4cebdde16e022002141e784eb66150117fe97dff026732e51e41a21beebdde16f0220008e101778eed222457da098001e7632ff808b997900b06fbbc0220008e3bc412fb4b816e488ec9d7bbb022689d0811000fe008811, 0x1c3c85ffbdb6320440042884eb661573f20654c8e3ff77697c72bfe74281cd13ed75c5b39f800732e51e3bc83445486fec3777cfc0071a025b260f8157a4072029e7e1b0c208c12d81aeb51c3d02224cd26d1722e79dc721, 0x4c0c65cf41e30dc35ee81c241cffa0394345c6fa08002423978dba1e80002023d13ce739debb37423839f80078ce4b940e639ce59d9901038001ff4184c005400012d93c6a0ff0d02af4a029e70380479f893349b45c8b9e, 0x4c4ffdcfb19311075eef0de8640dca1a2e37d140031972e825ccf4223fd0e1571b807d11d0f43000fe018f4400047c71f1b743d0c00396723ca3a100085ed4e1384fe82f4b8a1a630ce7dc8b9e1c3d040035384eb60f6815, 0x9c001ccf407ae001031ed7a4e880004e7da13800012d93c6808c3a744f261780ed82f5da9893850e45cf11fe32e50c41a27ba04400012d93c6a1801185fd06142d884e24fa2bd2e28620d239f722e78708110010a16c427, 0x72dca0903937305b1eb800e34ff4f3c17025b24273531270ca143f06320b1ebbd2349b45c8b9e7b6ee39096e0ebc64270003dbc3ddc3ed23cb65e2bd7000ff4f3c17862fbd8ca07864254273a2d6a699cfbdc7afafe15715, 0x3da981cf186038f74903c0e43d039f81c001100a99217cfafe0bc1e750b660ebb60e7c85033f46a63fdebc27771c77908007cf0796cbb682eea20ff21e71c75a9c27e42001c8bf5e4ef5e003f41c87a4f6bad81bc8400391, 0x7c00440071a7fa79e0b812d9213a1781c6a624e193f0059c8481f147baf4b9f9ed038003a174323dafde042a23fcfc00399775aff9080085eff4f3c1786309df7b1909e81e1901c7a5c50d318673ee45cf0e10380016c319, 0xe19c4a13b537cd06f626bf85a0a80e3fd8650392f319e7ae84d29847b60a80041a5b3c4a13b537cd06f9d8117f2e5410876054000096c9e350c008bfd82e79c0e43ae62f261780e054d4c49c287e0e45cf11fe32ee8c416f, 0x847ae18c072795ca9fcbfa819b3217f140001d2108515b2f9787c207d681a1780081308e03c214c6f280070cd4bcb762712794ff5fcc1401e0a8270005b3aff8641ad89c49f3427126d4c1543ae5ee7a077260540020d2d9, 0xe87a8dceeba823b0209747001cc610b188401d211c267cbaff9fa08e80fb081743729c60c3ea6760f78b8746000486016cee46984d1bd0e860003a20872fd00004217c88239f800835cbf9880084603b97800d9306f893a8, 0x886b604a7483d0f52049a54c8e8204733201ccc0040b4c5031d011e348e47a4000e3505e19f0c208f238a000e1813b64c23d7fc52102d9843d1c3a04fd99ca9fd04e001b2610b188401d20df1275108e16be5e8dd039fc3d, 0xe67071aa00fe3505e1970ce950ce1cf1f723d2800104204f19e2ad8e940020e35401eea360c43e3b08e146c9873cb768f49001071aa00f23dccdd46c1887c7611c28d93cb79980083847ddd11e6a803f8a423e19c7409be2, 0xe910ce1c9a8244f21d8bc62a70e400100208f17a4000e6507007f33e1908f8d43102eb60c4729e5d0cc8010478bcb8001a8245cbb970000270916c73300003e0e354e67d27a5423e19c7409be2886b604a732e91cc800749, 0xe5310d6c71d85108c13ec930c32ba5027001cc807c1c02fccf86423e350c79743930dd2a19f14208c61e34322430e4007492450a0903a634ce4ba5000790f18a99217630a0d4749001cbb9941c01fccf86423e350c40bf29, 0x86e04f8e80f5b2255a9c347c70e4390ff40cee21c800e1804f8e80f5b2d4e120958750e75ab927c06261c800d82487643943450e400712e3bcbde4c147cdc6808c1772a3280004e887cdf5f82709c00007c1ce650e5d46c1, 0x770f108fea6d4faa7643f3488fa3558df7825a8f43d440a000f6f20810f89f41ead82e676400086bc321b81301eb6600c3082304b606bad470f61a4247c7b0502bf3d90f8766eaa76a81400013344627646a675fb200070c, 0x23b009c90e3346e7b6400019404e1b3c9e2507d028ca001c6809bf686e8140043ae5bc486541f01fc696cc37836815cac24127b45c8bcd23e3280043082304b606bad470f61cf0c86e04f8e80f5b30061d205127b45c8b9e, 0x6a9009fa2633d4eb5cf6c8000e539f18973ce478cf2e000f8ddb100d9bca40035423ae5dc9188766624b7be7d9a00364206d9a484a9c027e8e47919eae5268f6400084897a05729000e4ba1728122e7871ecd000f8ddb354, 0x204f136111c344e5397000868f8d0373200032b64f1d5b01460dc23e6aea39b3187c5093643ca7ffcbd31263819009ea1e7312695f5b92723cb8a9f2e00098e013d4129104d2b9173c38797800630b676472940dcbb5fc24, 0x1270d767ed0788fcdcb9e7817cbd31bd434bb49c8953872000656c9e2506f8ec2c86f0ff60b95e95b035d6a387b0e61af22127b3de26c2238689ca4390010460974a00032b64f2e85909807be5750b67994376a9b061af40]
private def sub_c_0_1 : List Nat := [0x766f00007177fdb3b5ff19804e478f71e00024767261346f4391000842c621004f0e908f9fa08e80fb08174387eeccc3bd0723c65309a7805b08001862e0f7a1f800195b279771287f0de0dc01e3b0b007ad9872f8a12354, 0x7a647f9326477502e041e8d96001d46c186ef278d41f872000656c987204e0e437d96ea365712e6dcd612c26843b083a3c01940018c3c0e3cf0000743725d0848ece1c668de871e000c6391392204f038f11d72ce44c316d, 0x886f81d0393313104726cb882001cfbd10a4c6413ecb00110e1d43982ef8b8d6cb0a4b6407424835cbda9c0b73e625f0be03510de008943cee45f991e2dce60070008870e60bf1a7c50e813c1c01ee4f99b54128629c8b9e, 0x7fe25369f2e000b62208ca88708f9a852e5ec61cfbca310e81c99001ccf178b000751b061becb00032a21c39883c5f65c41001c5a12c366a9b2c000ca8870e60bf1a01d06e11f315b214b9ac24883cbcd439f7c262620800, 0x631cd8c53de7a66193240c3d0fd01416c76eed88e828000c6386013740e4d3210280cedc71261050ed9fa245e6c000100280500021c02805000358eb2046e95d58ca887ae220f37209b2c13ad80a509366716e5efe88172a, 0xe6c00065443d711079b904d9609f977170270960135306db4e108504c2c61cf40630c399d072e0010879ab18da60020bf1a84b099f10138050738bc2b882328146d376e0d8f41ec81901d32036001c3212b5384cf8a0b813, 0xe1cd848097e6906a003c30a7087a1c247844744b800e14eb13004f73c738c33e072840fa180074fc29d53b57581c200c1b0a7069e235334c4821a3d2787cd96cc22408fb5221ed7e5cd8003c27c6915223997da404c4be0, 0x7c6e596c90178ee88001a62e0f7f9a00040b079f000012a481cbb9212e1c87f89700107e200977c025c003a7e14ea9d6070836f802996e34cf95f0000e68f81ca0fe7c0001d53a70e069cb7c377323fb9a000e14e9dd53ac, 0xe3a25c49b537450d5d10000e9b258cf128370d38671d6a7b3ddc20872ef9081bc75b3076203947326250239f7d05b5e83911c2e8800401868c661a897770f11f03a27e481903c1f8803f9cc897000ee18cf343daf49d1072, 0x5b30762020575af45ef189d54e51da8fe40a0003a20872ee7c81989728814003f806a0d40070c40bcd9f003463282201be93ce0d0003f80680d0003f683d0758cf360010d18c87240cf81f1b965b240080bc7e6800364c1b, 0x6a475c8a0572c8140016c76661cb6c1d733101028007c8fcd6c9ed83b101ca189344e7e07a6306a0038ec29e19069f2f348030c208c12d81aeb51c3d3db03c1a2d906a8158c87240ceb5c8be8201c81e26a8d53a9c1a000, 0x79af1e08c12d41a8751205869061d42d986309a2070c7290b9f6187309a8def43d2e1a99d8205000f1dcba0575109b866bf840e516c9877c8e448ea05000e8de6c11825a8350ea278ee5df2c1b803c3216426789a8e1eea6, 0xd470f5aa429068fd5d1ad9d421c9033e872c47480101789a98b53b3728149cbb922dc0d00041d880811dabe81fdcf9e81ea3d303f508007cb06b9b3e00e882102bb77d214081103788e53693a3000c65f2a0872ee8c81902, 0x83efe758eb2046e95d5ebe0e9ca819100202f341a800e1907a0240383a0c8190007f00c819000e3af960d70c8030c208c12d81aeb51c3d0690d795ed0632e5c81103788f1c1aea60680038671d834f979a43082304b606ba, 0x489a840007240ce588010178ee8c004216321d104431840fb1cbc4020440de3f18729a98c3bb07bc5c01a800d92ea20dc017440d35c8350680038671d83efe758eb2046e95d5835d98feb9507206440c813cd06a0038671d, 0xd44001f2c1a84c0d750ad9840f8d036a1000f960d3a3d4308350800834f95d1c31880ffa14ea14befb9023ef3d4e84d3bd173e1d3508008350c5ff4404bfa85ca1a77a2e7c3a6a1000f960d0fe243d02039ed81879df7bbc, 0xe8040881bc7d440001aea206a003512d9840f8d036a2000e8e103fe4befffa0102206f1f510007cb06a136a16a90a75fea2842b661007240ce588e900203c61ca6a675e62750800d7ec67a042020440c8ef18729a99d7187, 0xd43cfc14ebf5b30818c87240cffdf5b964c640080ba1e30627533b07be5c014800834f9750f3f84c0d614ba3841a89ffc324bf102033d034a615ca3a17be47f91ebe72c911f8029d54fb8148000400a4148008700a414800, 0x6a70c83abf7412e5c81bc878e48a1f000d7e1d790be72062508ff427ee00200ba87fbac75902374aeadfbc3ed69adb5bebe0e9ca81a90079a38080c0974600210c07802ea1fec1780d08016835000fe01682d00109a0d3e5, 0xe24ea21682987ba8f5d6c0e95ae5febf9747b31fd72a0e5b401af2be5600364c1be24ea216be5053d021e903d46e775d411d8104b95800751102104315b10fb50c336a8252192050ebb40002d85b30a750800880ea20bebf, 0x1c2811cfbef34e7aa07c1300040c8141372ce45dd16c2daecf9a0002068218c413d7f1039ac175b2ea1f641b41504c00318886e536487482c61e0dad97bcf41c8ba87c8985300e182703dcf8228260038482204400364c1b, 0x836ee38ec1300104e108530a2b60392067c6ed880101d9affe19262880e65ca2047e07b0b7c0fe32695cf053000ea829c21840b6029800410c620dc20750b61dbbe47d840881c3f766e4c3a71209f04f9a3ba23affa18a60, 0x6a8e59fa244e68001d1404544988f5c0d850d52083f43d8e880031941300c0a8e24c0a89db40e488d51fa3a20000d39a6cae3ae8a130340000d20bc407c4811cc8fe7edb260df2be24b6029c2478504f9a00023efd38911e, 0x83cea386be68540adccbf43db0412f4043d6395db82b000fe38d41e056475dbf3f73ca8a023d10625bdd082b000d50d1bad7b87b38dba1e7e0001071a722e59d682b2daa89d0c034bc0ac004380560ac0031941300c0a8e2, 0x2ae65aa410e270a9e1f44e2600364f1ae7107a170008210aba23a2000f3c188e481d0118c9038060553035483bc6f86b940620038eba2062e5c18800d7dc9028bb7e6901015aa281a0c40071d6a6d535f05185d0878d72c, 0x798d538d031745ce39d42e4c0c65e81a305639017031000480a93ad346409cf82e124e581700075ad50d1c3673e40c3ab947325b417000056e4815800e3bc9028f1305707a06c2705c0ac003f805c0b8003b778cc6504875, 0x5640c15800d9306a0071a79e2498cc0485c98b86984e267b1ca3b71ca248003e77e907b866bf84310dccec9e59001d43e63db0412f4043d6395dbf13000f3e01a6083bc34c23941c6ed8f51e97e8248006c980106b8ebcb, 0x742613533cfd8679dddbbd23a398493c61240016cc02d7ee84c4984d4cebca93b675dcf8b69037e8f7362092001b260d400e5824ba2031001b278d400835c75e5bcc6a904215031124e8b9c73a85c13d3039e30e618d1bb3, 0x38e55d1000751ce39d41a8010adfb3e0e3a9818cc1b7cd0a00ac03056249fc892001b2408c003db06b8d3547e824b9c73a85c9818ca09806fa4f389200004764c003dad51fa012855cb38d43082304b606bad470f786831, 0x7edce38971a837c744bc40770fa88f204784e647f3a20000d20b892124000493a883fc75d13cc124001f3414e82f300009275106e1471a83e1d96c3a2001c4a0a41b7cd09c08bf974424c3b3fae541d8000127cd0b60a011, 0x23c691cb3d24887b5f981b000f11e38fe85c001f6bea408e8800034124fdb9c712e3506f8e8976a70d58cc01880e8a170fe728e67692097d0fcf9f1ed7bcf480d81b0000800d81b001c240d81b000f09e211e85c0001a092, 0x2dc5c1f9c2e00105f8d00e04f07007b93e67cc0c518834af79efb1801c001fb43d7ec0021c6a47ec001d141274400208ba2001cdf6610212e0021d8ca0360d000034125c69fb738e2506e00f1d12e24da981b5b2e8a176d1, 0x740e4dea3e14c8f0603b18205018713b6e85ca04a071758003853a7754f40f4be57e8980f540282ceb1cc07183a136103c52081c40039f84905f8d3e26a6ffe059e885db3c8f71f7850df530e02445a5e0bc1000e4dcc1a8, 0x6910e2071ad9604e1700e8460380043b0260d221c40883c6b65ad90a509397b547fe25dd16c0d75a8dfb3ac78309a1700019510f65c415b214a1272f73e625ea3e1782f04000ca887b2e20ad8849c5807052e5ee7cc4189, 0x100392c4083e149fe26273eff000443836f9b92a0a73041361ad97c0f18816c3001cd7a46c3001c6a20437d480038582374afef59eb4d6dadf5c71ad7213b9703485d10f9bb9cd9648a1339c0000d221ec101d05e17000, 0x7b7b1890104722ec75f39748afc90501a7d40680002003406800709034068004430ea825cfb9734c481c9ed200110e20417750ff39b3e0850c6768bfc00110e2041a8010cc0aa60751c35e83e030c68c3ab9373ee48726d1, 0x7c681df38527afc4dcf727e504800d000e26e48d33a072638b898002a4385c9b9f34dc4c004430e71020bec1750b616cc1f7ce81df9396414401cc6c6000d4e21c4082fb05d44187fcb616ca5f83ef9f693d134c615d0393, 0x48affdf925f348f400c0008871020bec183ab65f3ad883e069d4104e48ffd2fbfe7a0478d2185740f7072392765af9cb2457e68280c3ea03000010018030003848180300003aa09204e5f920008871020bec16a606839ec6, 0x7fcf5f89bfc000ff221f2588105dd441b85b07e140184be14839c27e39d14d23a0d8c0000d018632ffe2187388105f60ad9d8c97df3b9e40e691cb39323c97c0001a8871020bec17510756c2d983ef9c0c393730829f9a09, 0x800989e8988e607a799b9e75bccc002067a47b4f4c0de66001f1bb675a389cf730001039313e07c8824f5bf4e5e00363417751cb80042e06910f52417d870e5fe6c600110e2041775106f92bfcd8c069a9f367c01418c875, 0x23cb60294187c7cbf9a00004ef9d03f2f000ff221c4083f05f60ba880099200f2fe67cd9f06d1633b440044388105f60ba85b098a0eb190e7cc1e8b93311ccc00319d43ccd03bb620106a00262e61cc0006a17eafd10541a, 0x7f40cb950730420021d8320640035c0e67f301758eb2046e95d5ebe0ebca8191001920001a71ad71cdc8241f79208449000d7224b9bc4382ee55d46b87f9b460ff34d980c0900c90420840002180a99010800d7c1d79541e, 0xe27aa07bab00110f62f0d863c316c420866ff75fc320eafdc64a09726e61f81884147a1cfbeb4c5c9e07bd0129c65c88c9001c508110472eee5e282c23ef9c648007380d21772e82e24a21f377510061b8c97f208766097, 0x6a8f9dd5eb10e3ac9e8a6274103d519e87a0fc4b6071000620d1ba0726f40716b2000b62103c5208e4f939887a01c5e8aa381e1c4003eb76c829cc3f13d103d310e2879ac4004430eaeadd58006a8825cb91d204edb93bd0, 0x412fd38a0007c9065fba09d6200221f0dd8b0cf5ff0c5b01c58c0c9865ac75920776c401c9b983105c1ef8710001cf5ff217ce40490896e85ac800748414e63588007d6fb9038c9000b6221f0dd8b0cdfeebfe19082188c9, 0x7e2410f43c681e9807243ce7000210bec76e829cc3f13d103d300e4879cd40073423af19db90448ae61f5a0ae68001e2bb6208915cc3ec415cd000354887c53923abe68fb1c9b9887eeac002097d8edd05102731cd000208, 0x110f86ec5867c3038bab6301ce10c19d6481dcb100726e61053eb7d8618b739e7a298151f1981e258388000e310f86ec5866ff75ff0c863ac5aa3e77570879a735e70829dc904726618b73d07a298151c0f75600210b98, 0x1c302703506a0035cc2dd9306dd43fd7f2e8f663fae541c81a902206f341a800d71cdc271220e2eac00443e1a1c61987100110f62ebfe1a1c5f2c297570c439a0672c40080bc70e200221ec5d7fc3763b54864fdf923ab, 0xe84825fa41382c69e188e3880e860a8007fcf439441372c13c49be582c001d4012e240a5fd000e19b260df1275108dfea5e7a8611e6c21e8cc620b3fa79a001fea5e7a861cc23db7f40016c989840f718c3cd0010ef51ba3, 0x82600029c150a2b6210072d63ae5aa3f440eed8806cd82a002123e3e4281f5c800202edba1207242fd3588000a6fc610b190e90820ac2d6a8fd1022097fafb0f39e880d03d30415000f3a18f214090b40031982a40dcbb92, 0xe72e5b58800887c3762bfdd7fc31f3428854d4dd34310e7ac9eba07e26fbe069e779a001d5835756003863a8025c4a19835745b035d3a37ecf35fd41306a0021d81b86614e0ac326321d218c205b013df2209e4240e09f42, 0xe3f0c9c8875349ca0c2ba073e39358800887aff86871e18f356c734e6a00221c2a84ed52197340ebcd0004438542539a73523dce793f1ce68001e2f4272269393ba01c839a0773500110c4a3b6d6247b8e393349cd000094, 0x7fe0cc006b7d77aec0039c042eaf8641b09cf3764bfde58fe60a030d99af84af2a8510381573ce7bce758800887aff86871e19cd5e6eb179a00221c2ae69ac618b190e70cb8aba67afc4dc939e30bac4004436a7ac763f39, 0xd577f355001bd37ab9b0019bdcd39a0019b73736773400322e47c8cd7dca800d620cc19800751c2f5c39c042e5411f0c09dc35d2c1b7ccf35cebfbd93acc19eb47f3ad9e7c05d6faef8df0fd78e875eb9b734f30818e5, 0xe0034a692d26e3749000d2fa574b38ed2a001fc0d0d620021c0eccde001d4991cdc003849913220021db9a2eb9b4007092ea5d40039a79991c000202b4f30007092b4568006d472ae69ceb9a000e6daab9d001bd9aab55, 0x3ac758000203e87d0004383e87d0000202b656c007092b656c003a9658cb0003a9220440003a932c6580070932c65800692d2ba1dc0e84d0a00342e86d08e2f42000d0fa234538cd0e003849a93520037a35ad260036d007, 0xd2c001cd66e7987f47b5829466734a000752670ce000e12670ce0008703d87b0000407f4fe8008707f4fe800870bbd77800e125d8bb0007f09312600073456cfa1d6d11a280066fd626474400075346ed0191322001fc020, 0x5df4f16d5437999b8badc2abe994bb525dea0021c2da5b40021da56d8e35e67ccf000fe06b8d7000081fc1dfd8e001fc2564ac001fc2654ca0021da4c3ac34666e97000fe0688d1000fe0658cb000fe123246000081fc1cf, 0x80b1162001c24b1162000e6a1d8cb48c9974b6dadea6a4c5d2be1fbd40017632456eadf0f000ea4c9192001c24c9192000ea4c598b001c24c598b001b6b7432c22065b7aca3dedbd4003a922bbd80039a877b6ad29f4, 0x8703cc798007350ef42e95d25a4dca92335201f58e6f2eb9b9e6196220cb34555f56a930bb5a05dfa52f8ef54ac5f692e940010edcd6dadd0cb34b246197a5d32ccfdea588ce17db855778aef5000ea58d715001c24be97d, 0x7f0754ea80004082d058008703b8770007524308600075356e6690cdac0036d6e8dabb636b6d7daa0038497a2f400010738e700021c1f9e70001cd43b2eb9baef5a14a3cdc003f84a2944000f3e696879a8007f03579a000, 0xe7e000101682d0003849682d00036c80d01a0036a20b7987576bedae2a4179d6d821875a66f3f001b6b6a6d73aaf336c0d149875905ddd549336ad905e74002d051b325b60003a920a414000203e7b5c004383e67cc00020, 0x35248f42e94e6bcdf9c2efac05e928ab5e807f47b5859466734a0007350ef58e6fbd8958bed27b5dcfceb740000e6a1dee84a25eb6d69648c32f4ba65dabb5a6698be2a430998eeb85cfeaf975a626700693756329268168, 0x677cdd01306ac57c5657410010e183306000e6a1d975cdcf3128ac3b42cef9bd62405d0000020404808004384048080039a8765d7375e0b469739b8007f09712e000752ced9d8007350ef58e6f2eb9b9e6695d2401f49b95, 0xd63a53a07385fdcdd9dd604a2b0fa0806687716c2ec7d28001d4b436860021daef56b7b7a0800870bf97f000876e6b58e6f2eb9b9e6740bbdd059d806e6ecb1015832b67d0eb688e800036d00600c001cd43b2eb9b9e65de, 0x7350ef4a17556b7b67f0eee90000102284500021db9a2eb9b9e65e0ac480ba28007350ef4a175cdcf3079f385fd34961de0e82cec8d0069a8d0d17d85e860001022f45e001d491a234001cd66ee80001cd43b2eb9b9e666f, 0x4b89700043b586b0c0043b735a50bae6e799d0fa45de220cee69745451d300332c43760fa180004086d0d800876b2af8d011edd300039a877a50babcc587d148d4d44048a3a433b00dd2fa40007359b9e634345f617a5800, 0x664cc80043b735a50bae6e798441964d245086ec1e9c000e6974e9b0010e174ae9000e68d969a001c24d91b2001a1343b90d30e1f4c800d33a634c000d35a65c7e99001a6f4ee9c720e400043b304608007093046080043b, 0x7f03786f000876977a68007f09752e8007f09f13e0007346c93a2e9a47d20003f84e89d0000202be57c007092be57c000207f076f4e8007350efa1e995d201b4a175cdcf334e560e708a10dd83219345992babc9a70003a9, 0x401d4000098dfc3e56ee529d87c64183e14940e270a1ea0001d50a1142001d50a4148001d503e07c001ceb9bdfdbdf296f86b593f29000de82604c00074eea84c098000e9dd50bf17e001cd1a95b54f7a78008765dba7000, 0x2587fa74f5500105df11feea80021db9a2eb9b9e655f17e8e8b35847c51e01df53000e9c1d83b000e1c5fb4cea3d480041be180d21744386f1020be0168845b27cc833b1ea3c09fea2001d389f13e0037f30a1f2b77a84ec, 0x5ba8027675600106df3200eaa001cd66e798ea1a65c2b04a5baa7554aef4dfef1aea40021db9aa7b293a7b9573a260bae6e79957ef20bfea1d4b07dc252d005e9ba8eab60ba8000734e744c6fe799d4faa70c59695ddcbfd, 0x1c05a5da756001c6a0ea0a40cfd5f41e8eac0034268770ee577f69900c9f3aaf0c59a0d217754887d5a00c3752d102e1344613a27abb13403075f3ad540200320642eafd5c006f16bfd5c0070c714b5b46c1f612c24000ea, 0x7c110f60c3082304b606bad470f5f2c29410828283b77d2fd4813c4d4da9f54eab3d103fac014722e5b93814000ea40a014000ff9f91e9eb000221f1a82fb05d42d90a498e0eb9f63062602756730fa8821003d0f09faea6, 0x5acf0b43116822001d504608c00007c30e95b035d6a387a32a21c41e3505dd46c1805d5b8bc1e6310742826173d00cc3c11208409e1bb7d4c381043b47d45a4f43f51940038d41e6310760bb93730691040147c9044003a8, 0x79c0d9a9bac0010ec1a4430a4b6620f1a01db2e014244c6e7e0971612ee8b606bad46fd9d63c184c25c0003480effda9c264c8621d07160000d221ecb8491078b42084cc61a9bff8240001a443883a1dd46cbd86f80652d9, 0xe3425e128286a7081f642687e0a0003ac7830460bc1201d00807000882c636703482fc680709786e0a1e3115824001d4915233a1c8a80006910e20e87751b2c8b6c3195a196b411000f0de12d978200208c17e3425e12c21, 0x120240042e06910f65892195c69d440283910407411050c60803e07261493198873e0380003483ab6130bc37a0548c33930500001a443882eb007102726e60146cb822329e105030ce4407000882c6217402d9c8201a417, 0x2a8550007092a8550007092e25c40039a877b54068065745d804ab5a4b091230cb2664de7e43f00128a928cb848001d039302a47a09000c6996778b56822001ab6f2de6d5800034886b642926383ae7c80188726eb0006e8, 0xde4cb31a6f34987d07771601bd5af41fd1ed5f25399ccb20021da562fb6fe53ef6eac0021daf45757a78b000870bd17a000c69671266f300176aae738de40021dab54a38d2ceb2ccb2002addd93e98d0004381ce39c00020, 0x3525c779d2bd6329c999379f90fc0039a877b6b746d535262cb895419648c73f0fcb3ce177ef3218cb379251eac0359957fb8279b79800040fe0f31e600077cce6f694fd58000207f077cef800b815f8ef9df0010ef87e59, 0x9bbd680002044088000525b3862fad000735b5406ae95b4018049923666dfac59c31641651d3d1e7d640043b00c56c049b3d2c91865f0f99a62c99ca3eb0003849b736e003849b33660021db9adaa0340300956a5d95d43f, 0xc024864243165c4aa6f3dac8f680000436cb110332afe8f40039a876edc036d7cdfd6639f5a2181f25eca747a5d62b5000aa1540039a877d656d6d7daa03403009eb5a5932a461978d29598be2a5d65155f2664dd0da20, 0x10ecc59712a9bcf6b75d00001804855eb2648d9f58eb749fae734946154001051cf673ae00087662cb8954e1fd6c0039a877b5406806013400c8e884cb494d498b2e255379ca7ab64cc9ba1b441377ac8007350ef6a80d, 0x4c8409dba087e87b207722781d5c2aa4c3ac9e068f5debd28865923a4f29cbd1982bef3337175ac0154000060126cfac527ebc001fc2784f0001cd6d501a01804c3f0aa7d1778ee5e9d76121b336fd629ed271cfcd251855, 0x2bef3337175ac1d8000034d4ceb9e0bc230cb61c9c1e205d7c0039a87603a1741c8040d221ecb12432a20ba8d87a1d6b6894b7a1823006012e8b606bad46fdb8d3ac83dc5d8c41d05014130ad5d4cf420899d30ce81c9c12, 0xd75a8dfb71a887d81cae42eae2616abb6785075036a6630e61f01040a498dcfc04312620703a076991622c6d19b918006466bf917241aec8a00324e4635d9180039a876018688094f07592675debd28865923a4f29cbd196, 0xc8b116368cd01a0000343f01bd6faed003e9d6bac80d000e6b6a80d87e01804e49a4a648d99b7ebdcd2518e7eb8bbd7a53d01a001cd43f00c997ac52ba01093370eeb41d6b248008760d361e875ada252d84685c249d16c0, 0x6f5a333067e6c81540065fccede407000877a1e17034887b2c493a2d81aeb51bf6195c6a20ba8d8700a0e0465ada274325b01c157af99dc8c035cae42eae2616abb678507503318730f80820524c6e7e02189310381d03b4, 0x5aa0002ae8bccce35c7b61cfda372fe676f815400055ccda2f3ee8c124d8b3f68d6f8e3400660cd0df0490000aba3734092cfba31bce5ecf8d882a8000ab9a346b8f6c99f007092000e342ae8cccf97b3e3610aa0000738d, 0x4f9a1f420bfea1407a92018ad6096ac1b7cc3a96e9f1a0794a418a114913900800e180d2174435ab05f8d44086eb540043b735c301a44385da1343b8772ae74bae6e01ad1220058c9e15584e89eaec2d89e5383ada96ae12, 0x5abc316683485d10d84c0186ea5a2052282e675a26a6990c2400098dfc3a96ee529d80f8f8c836120004c6fe836f98752dd3e340f29483142292272d50010edcd6995d26ca9eca4e9ee544c6fe00c5d7373ccabe5d92ede4, 0xc4c96dc780074e2cc5980075423c4780006910e173878030dd4b440a4570a0b99d689a9a6438f001c31ceb9bdfdc696ec17c0394b7b83e8e822727b0b71ac2c006f8df2e34006fa6d2c2c003a711222400387abe2fec134c, 0xc25c69e9e12000e744c6feea6ee4964c8393848002cb07793e80000876e68bae6e0690ba0be1088710059f258058992dc3f0010edcd387e9ee55cede4a465d73770c0690ba21b0b71eea1a608f82f842d2c4e8802ce0e402, 0x8e11c0043b7354f652387e9ee55ceefe2eb9b9e655fbc948d84b8fc2506f8d2ddca584722acb069b0e0bc43872ff184800c9e155b4e450010edcd4a470ee744c175cdcf32af8bf750d3047da589ca5a1facba0095e3c3fd, 0x89f15c5209bca4b54003aa13626c0043b735a1343b87d326c974f4f72ae744c6fe00d48d3e175cdcf32af976a42976f274817f2929ea0161378e80b4cea3c68752dd616ee7296115aa8eb22b4482f6102383b8e8804003a7, 0xdeec24003a77542c859000876e6b37175c1fd521fb8f00106f8d309069b0e0bc43872ff184800734f9a0db9ddfc2fde6047c9e0ed848575bb22af4a3a2e53a753309000ea82b8570010edcd39d2eb9bb29611c8ac2400474, 0x13f844006a69910fc0039adfd9b9e63a869905df15c2b05c68f06ab52cf4f541ae71e001d504a0940021db9a70fd3dcab9d737bf8bae6e79957ef2309750d3047e0fb8560a2729671e11d2be4f0aaff45971adf4f4dc69aa, 0xc92002218736a6f8d03be70a4f5f89b9ee4fca0a9646000e577f6875acac32148500015c1f70c85c0d1ca898dfda1343a3a2aafd4f2689c86d192541c853b45582c25dd2164c9e23c4001c53756cd93709000b8467639c75, 0x1c2f8d03207730fb5fa9044c7ae388f4ac93b021eebad463840041f200829e13ead4da9f906a9c920018c6467ff0d621873c92e80d239173c478808e1730f1d050527e6e48b70e100110d5139e348e4c800e476dd0b97852, 0x4a00221c4082fb05d40e183af958c07340c82b983e87c6ed9fab9304a0940041a852f1105052d4da9f54eab3d103e160257e6e5c8e825000081fc02504a001ffbd123a5b9cbc2c0010b221c4082fb05d441d63191a1abff, 0x7aefa80044388107a0bec1e2897d2f8008871020bba87c01d58cf36857b0504209730fb5fa9040a03875c43de95a8f606ba4be0020bba87c110e0fa08730fab67902d9cf0f88ea6d4fc83548e100110e20417d820952fea1, 0xd75a8dfb0250280500043b07da1f420bf0af22b8642e06910f5241772ae75d16c0d75a8dfb1e29d245a8080d90b07c128140360021801b8871020f319e6d05d2fbe47d40500a0008861d58cbe476ed4c901037fcf1f89850, 0x2eb9b9e64df21957cbb5234bb790770de4f9d2343e8417ee8b606bad46fd9c3a015aac242570c0690ba21b8fd4905f00889c9f0fcc61aec22a5a00c10a6ec2f22de9b3b71f0968d03783e42c1f1940500d8008760d1d16c0, 0xabe5db4cae9a46976f20de4f9a1f420bf02809680e0f22cd25a24e999140985e4fc234f6f49553186b95659d4930429b83ec8b20ee39e25dd9a0f100072bbfb43c855ad7a7212e804a0021db9ad326c974f4f72ae777f006, 0x82eea21703400d37c8655fd32ba691a5dbc89f3439e283fb4500e0fb856096b25ad130412d9e47ce7880039a876e577f0062eda6574e84692d1185de9561909a5b46d1a8040039a877c6a0bba885ce55ce898dfc01a6f90c, 0x410619cc3a01cc7880039a8770b81a395dfc01a6f90cabe5db4cae9a46976f20de4f9a138d41775078a20c1c80432b61825a0383c8b34968932185d3dbd26315859dc94928bb000e3505dd40343c5b0dfe1e20010edcd71a, 0x7ced4e1a875413c91cbbc7206804000348871020bba880306e0f7366328052f8004c8e80c318a7bc8040043b7340d221c2e2eaf3337560883072016cb82ef8b0809784af39a9c2606d80e10ed3456c6028261772fb1cf406, 0x82fb060fc297ca40029393788e5dc96a60320640002003206400709032064002d85b307df3a0772c404803c76160001a44388105dd4401836991d018a4be804c43187bec2400443881c320bba8803b060ec34402b6750c1f, 0x7be064000348871020bba885cc240cc1ee6cc643ac340270a50285002600221c4083c1d58cc17751cd809b537c8825fabe71c2140098006120d221c4082eea20dc2e402c6039c35617919f2a06e64ed9f401923a06400443, 0x78e488708008861cf5ff217ce4044b3d712c002218736a6f8f5ca07202f9deb8961c20021db9a037a64d92e9e9ee55ced234bbd20bae6e798e8b606bad46fd81a4432ec78a2041775106e0081383e9912fbd2402628c4319, 0x72438dd09ce7bc816802578e7708cfa5d0014070791940a002104216327880070c836ea221ec50e25d8d9421862c64bb0006a6f920ca097ee6c80044383638768176000ea221c406330c839c17d7e3856c09640ee5880bc8, 0xa003fa3a049cd0c25304067a0d2c73186b8cec05917e89b1cc6db8f000e744c6fe17e9bd4c493b854008ad01696002064004ae15a4bb090005db861e209f0858cc1b751c4a09ec517e055ff40c80014c3a3f185a40fa13c6, 0xd72811d6bf14c414e0038f0010ecbb70c836ea3893a2d81aeb51bf605304f62b9d84278827a5d71e40dcca04412fc08eb9172dcf92e800877c3210b193c45da0dba8e24e8b606bad46fd814c1373a2fddbbc641281790acb, 0xea84588b0010ef863a2d81aeb51bf68365db893a8052b6210319827b15ce8bf71e405e2bb640a5b565d008e8127343094c501dffbad696486053f43d24840073e2da81dd08e53d50f0b68005b10818cc1b751c4a09b99, 0x7285bcb6800e18e8b606ba746fda0d976e24ea014ad8840c6428c13d8ae7490867202549cceb9d9a811ffbf14c414e00121001c316c420837c49e2b9140a1c965d008011d13108b09219de8c07cd1a3b331881ccd8a65067, 0x200c24000725b2977640514ba002133e540cf8df5b543db00a0625e4ba003866a5e5bc4a0dbe60230500782a2420038641b750e75d16c0d74e8dfb176e240a609ec54bab6028c20632485cbb922da405db067e5019c00399, 0x818fc47104d000389d82a21c40015116e39afc1de3d575c7a48ebef544001eb3af5447ae053d57e0474b63bb544001c79eb48902deb3ef77668c713d51c4001f83bc1c8549eb3ae77668cf4c0a71e003903f140c5c1db3b0, 0x1c320df12750fc610423d7f03205eab4c1aa0c23d47287b072c1612000386423d7f10c90c1be24ea1d16c0d74e8dfb3187950852ead97fe98dd0989308f7f536a8612ee5a5eab09a1c0003a7754ed426bcf0e110a0d890, 0x5974012bc732fda9b544e9d59ab92e80073a1ab49c74c9e0ec380007541a835000e18e8b606ba746fdb01c1b75019e11ebf887c4890870840b67a3c21d8413c3a3f1780f90480e24bdaa204f20696ee433800308979d08e2]
private def sub_c_0_2 : List Nat := [0x1c6b5870c73b9b7a0647abe2fdfea5da02a881dc7408ec2674b4b7ccee502a050002637f0bf47485241b4b0002ff5314c1b132e399c96120038d3fdd61c31ceefee8191f27d84553aba7e5e9d583ab543b99965a551000, 0xd37a719d91aac1a74aff3845086e91f489be9f3a68de2184cc7755fe9d487a7b9573a06c0c867e35ac0382054bb4001de0fc9ed100c800e18ea1f339d8e8d2c44ce9d4ca892eeadd5e974000bf4bac2680a5d001a9f54aa2, 0xc8eb0c0c81b0cfa74aff3840bb1c6bcd303200336e470e134cb11fda448140066de8191c7b6f6a45584b1070001a5336f40c8f34ab01100ce0021daca0360012e182587d0f4a66de8191dd16c0d74e8dfb68700da134ce9a, 0xceb2b074fe218f540043b2f4f300043b4a2e3c00647e819b74a0194ba8a0339e540459d9d91ae96019654fe2183447755fa4256d84800876ad565000040fe0f29e5000080b3967001c24b3967001352b111a4ba0034a66d, 0x4e89d0006fedff0b0003776ed9e615800735b7e14800c5bbc5fe413000d81afe4a7f800378b606c0001f56de7d4001f53ea000e6b6e6dd7d40033be78cf4dddef000db5b6deb000db40200400061391fa066dd280652ea28, 0xc290f0003a7080100003a7088110004300690ba21c3482ef8b5222366acc27ac340000d221c2e21e4ef523b582e57196b3398b0d00032d21acccc9cc58600021d97d85a001d4b48690001d3baa14c298003f8524a480039a, 0xe199b67f740c1d7945339d131bfb2384492725e3a840dc9b977343c0aadc199dca4df0f61f90f88506ee48578780008794c7cd38911c420013d66315e87e001980618370f4003aa0c21840066de81a4f73b70c0f4542b90f, 0x9c51d42043c000cb486ce286800336cfee8183b23d61b0b795cec30869c321e43d836f9b8d2237fb61c690449c51d4204300006559ab3021f31a1e800cdb3fba060ec8f386b0d8573bc321e65865b61d11be677243e1e000, 0xc8f586c2de514ce744c6fe8610f1d433566043e634f5446f8ac38448eb1e0201ae9c5a9a18000ac3615cec3ce180d217443d4905d9690d667b92846e5dcfb9a1e000b0b06df371a3ee88e90c3482f0f21e0007fb61c69044, 0xc8fd0336d61b0a299ce898dfccd59810fa2b31a7ae9342572a41844cb161cb4ea6d513235627dd5d483582f098a003860a6836f9a1fe5808922a418574258522100087810381455e0015e1f800e06da61e000cdb3fba060e, 0xe81616f2d2473b9b7074fe8613141a42e8874035241765a43599ee4a11b9f72ee68600001a44385ce7736f40750cd487c17c2710349c1ca2a25e12bce06cd4e80000c8fd0336d61b0b0b1ce898dfd109d443d98b3140070c, 0xda6b015fe791940001a44385c018045e5691b6a09c2bcece55ef740c8fa920bcc5b8760a806c649fc452867958507c0a0ca00005065014000940ed3e74a00020dc0149f4000041773acb599ee4c0bb9f72ee698a00291647, 0x7faf3dd44427cc88e716af545ab46500049b1ccbbea6d5138b566aec22003860a673a2637f41b751402e524db871ce499954def4f08000d27b9f03b70a000036d4130690ba218ca75105f8d4408830704bc2579cd4e13036, 0x4ba8a033b8f79879501167e86e8b606ba746fd9eaeda010019eb3de7d504dcae9ad368be14c2bdfc261cec2ca49b833b1e64e9d35490dedc229af2ee3691616b091085b3847b430195c315b658dc811372ee6c21c6b58611, 0xcdbd0323b2c21864a689f43ac6a670d85decc24001623fbb1e901a9000e68d48ca001a5336f40c8fd0c0ca5d2ce808f2a280cec24651417aa01b4cacad35a6f07524665d36f28190008bca3ce17aa00184e47e819b74a019, 0x5b40000ce95d25a4dca8cad0a01f4a66de8191c33aca61244099cd12b67d0eb1a9b0a6737b4d38490c03380087695a1800003201c33acad0ba5336f40c8ec26af95b3e8758d4ce11edbd86bda56120000c8070ceb2b42e94, 0x32000380ca40b0b651d27196328000f61ae1c29142d0e00000c8070ce86f9c15fd3ba574969372a32b42e94cdbd03239102673456574ebbcb6a8c6964ca91865ccfb8a6737b4a26120021da4648c001cd2654ca001cd2da, 0x56ceb517c20001cd71588400184dd94990900043b4989300059ca2e64984800d3a7b9028002bfce28c1ee000080380ca0010e0f7070000e690586700191f36e94033a5749685d26e5433e9d2bfce1848701950c363cd3, 0xe1608dd2bfbd67ad35b6b7d77af1febcfc67af6c1a3f47e001a233cc678cc0053ba33d3a185e6a3200374196d2c328aa01922185255ca32478b40039a24648c000f61af4670a000db5ba196067420ceec1e1300008108210, 0x88419c10830042000b119cb040c0006da2a832b4b6e865909221610c27a4b4a867c5ae728c9fd043c30273ab836f99e6ec9b048fdfc82b8280c3666be12bcaa1440e055cf39ef3904200015f2c0560021d82b05600349b9c, 0x1c2a353ab000e9dd50c2184001d3baa18c3180039adaae70002f4bd34f4c1a3f0010ecc1983001c24c19830010ec2704e000944bd51809c0036d6e8659a586515484910b08613043a1410800db455065696c21ba196424, 0xcfba39a38fdb49e00c92320b348613095df768a8996d32e9670cab2c4eac000f6dec35ecf3a50005417a5e92a20021db9a5625400043b734a9061000e1608dd2bfbd67ad35b6b7d70e434c6d918da57490c22a2541d5823, 0x9c8fecf021001b6b7432c32da5865154739a6411819220fef9c2efb3d85255ca32476780042d2c46726bc6a1ec932f359e0003d86bda58d40034b0ca2a9ba28c69d756fe616de89f63d9fd800a7928c7b3f9001a5865154, 0x33959b09800043ba0aa0cad2c81433b9cdb4bbeed442ac05474c82320a3b9fd9b3b3d0b4b119caccfec006149456780039cdb432b742ef0ce084aa69640b76a215602a208f4cd187f7cd1fd800d2c328aa6e8db465810aef, 0x4080d0180087080d018002d060cd0d67c66000aa6967f632a8b821dd0815ce6dac27466cf0234f8c328d168306686b3e2d000ea4d09a1001c24d09a10010e18630c001a5865154dd1b680c8d1c2929ecf123b3c00216962, 0x63f60f24800db4550656967f784010867dd145d3c62dd0ba650827cc92ca199583848c7f16800752c7d8f800734ca194000752ca194000d2c550656e840b8ce8d2030cf70558c42c920021db9a562ac400560aceac558800, 0x3fb0c30a3fb9aac2468c24001ba0aa0cad2c139e6105c283ce51bfb00008774154195a5902867739b69fde10c5a648d9c2488592742e13a327f6c12b10464170a4a31e7cd28c2b10018cd86348a34ac4f32b100110833a10, 0x49768e6b0ddcee001fc0dd1ba001fc24b49600184dd9c5b9b80027c66570716800067b68aa0cad2dba15884e5df8416542485a588ce5e6a323da12000ac7354865190000cf6d154195a5b742b109cbbf082ca71ef328cd27, 0xda882c380d5000081fc3a90e01c000560da9ba03831a39e35438000ac042e690f31ab6746a800067a58651540cfba36d021562e3d6504e5df84212685d3284161afeae05433744263f92486332cef7974d821000e6a1dded, 0x735ac554000067b68aa0cad2d840108c2dd081433c42abecb06aaa8d0afed588d5000588ce5855620001986704230b6d154195a5b08442abe432689cfdd0815960d509c84105afe63f9dd54000876aa1058007359bce7800, 0xbc967d0868538ca4a92a10001c24e31c6001ba10833b4175a108000d2c328aa067dd0e3f6d278d3bcd1d58709a4659962a8216c6b42a8467770d8d0007f0a114200074b28e169623395858d00073442c8580075242c85800, 0xdd1b693c154195a5984aef71f768cb69d756e967dca385ac68006dadd09e0aa0cad2cc257786771fa75ce0c263408d7a210a7b468cb1e6e9b59eb03284200036d6e84f055065696612e706131a046bd177b8f2d06dcc19a1, 0x195a5902867db58406ab09046346689cf217774c932c421a6558d9e1aa000c962da2e840006961945537438fdb49e1ce3095de842ed31a32c4411f8230460036d6e84f055065696612bbdc7b9cbb46591fe99046c698d000, 0x423086aaca499d383851732ccb0882ef3e94626902375642f24b1ad0a0840055fe9c8fe169623395858d000a4b28c6ba3f0000cc108c2dd05506569640a19f6d0d55de7d07704e9a21c085b2cabe3540003304230b74154, 0xb865c40043b2e25500024619733876000066440cb019047a7438685060342558d50000cc7b0d7a443400033b45160c3800073408c1180004008c11800e130e0fce9ed3e3b3501db1a147011800067ba36d0672a832b4b205, 0xe71a768e31a00076cead1c3f2001cd1d53aa001cd6d73b600019ee8221b69961f45deb281081973835476171185338918e720b964b8800067ba0886da658658fa2ef498b28108191d9348e7aa824747267154635a159da84, 0xb52b7ecf000870b7d6f80075246c8d8008703f47e8000cfa650c9db00c026ae57f184ca199424bbcbbc33800877cea120007348650c8000408650c800676a12e1bfb0000cc108ecdd0065ce6da99c48c73905cb2eac0015f, 0x877c3f3b800d0b6789300971fcd0760064f0a134c8c2417348eaa190cecb19df5cb863b9944fec939bab466f0010ed5d66e00002403685033d38b3ca8c9200004b8fe683b342a84d33338614d243219e6eb3b1fa3788dd9f, 0x4999bd1f8f685a588650ca000e6a1d8ca5495cef8ed7194002b5de819432800033dd1b69650211d9d39260e720b67b37ba5cf000280c3085b496518cbcde00004f3471e0193c0197383b2cf6f31cf9bf2ce775df45ecf000, 0xe68eac615deac076cb8800067b68771f4dd0bbfa724c5940840c996658440b89db3aa7e58d0ec756308aa3fbd0a32891a3f85a588ce5df9b63d865000dd1b69653ab2a830b3c0ca19400019ee8db4b29d59541840847674e, 0xdd1b69652ef1945c6d09db5b59bf4cf16184551235603dd9bc00033195b6b742ef5945c6d09cf1ddd392601954857f09d2b94e35f378000665c6d0ada043ba00ca3fde441667dc5a62671520002a891a8c23f0000cf7469d, 0x2a17961c000217d00a3cde94e58b378001f63b885f40e9d0e34c9479bd29cb1438000ca17a66ebcb0e0004381f63ec0010b1dc46a6f971001b6b742ef594328b8e6f3ab9e132ddeac0b6902d9d3163280043b73492f3c000, 0x1b680ce9de7086cfccd39bd9e06110c1a23b98d5825b510aaed9cd2d9e800033339bda53e6f0000cf6d6e85dfa740c95f3f27d342e995be8a0b8c385e89d1945a94b85c40010b1dd37c7d971871592b8192cdfa65942f4, 0xdd0bbfa724c5940840ce7cab85512367dd339bf09d7ed8f4973e0005e99b9945e4cfa000198ca885b6b742efe9cb280c95fd3b9f18d2dabb48ff3e000067ba34e95f88442f6d0ee5de06532d9d2e39bee0430d8e35f3d67c, 0x2219f742e99d0da75141f987082cb8f1619400019ee8d3bb69778195b45c68e1710000cc10ee8032eaecf0c23f334b43000067b6b7467c65832a2110b1dc7d3a724c04206737d7c3fbb1f7adbfcfa000198ca88442f6d0ee, 0x42065ce23f56b9668da655740021dab556a003746da56bb515d2e9bd2ad400033195b692674edd0cb0b891059510882c24cf886f9c0d584800010cce9a430b3e000735a20b8800067ba36d2ca032bbcfa0ca21710b3e196, 0x195b692674edd0cb0b89105940840cabae703b3ae59c99cb686151b9a47555d000067ba342b3bd3232b6d24ce9ccb0b891032cb280ce86d3a8a0fcaba5b4b7e8dd41b4d9e0c10dd9a8ae800033195b692674edd0cb0b8996, 0xa39a2003a8d388bfa8f694001c24e21c4000fe146a8d00006565686ac735486688001b6b63c300332acce67a9c335ced9d5595a1ab1cd52199e8001f4d0da180015b3ad46f4300079857e6be7d0000ccce6f6956ba400033, 0x499ba165021032659961102e30915d1a95d31aabe00c4376fc76171000066186c7cfb2af3d19cd29a779c1f99a79e18d6960100310da8d3894652674ea580300069b52471a91e96000066186c7cfb2acce4e19ae76ceab8f, 0xcf46a737d7e2be86f4ef383f33787b0d7b4f9e8000332e232b6d74e499ba165019d0ba6737332c165512320ba2eb696fd412ce6821267a0015a2f2a03848001d49a0340003849a0340000199cf55146d5d00006632b6d74e, 0x2be0674e9f945032b6d74e498b696fd1ba839e0d01829a96986ee960000cc656dae9c93010ee80326a74a15f436ba6be6940000cc656dae9c930d4971dd0b28108ecafdd737b4dcd2800019971195b6ba724c043ba00c90c, 0x267a5b42dda28357033e4918482e6a0670000cf6d6e8cf5a5099971195d39260210326a737d7cafc86f4b0000665c4656da499ba165021d29a16ed0ec0cfd733e6940005c7746da59457f4ef38d2d7691fdda0000cf74738, 0x885768edadaa2e91b248ec1e64cd5ae995639e83380094f4ec7b67a0000cc656dae9c9337401957419cc5aca2e310aed2daa2e9952315fe70ad552699c9200019819a367573c560bbdce2ed0000665c7746da5940873d694, 0x185bc8b8800066b68e79db043ba0b8c42de4309234d2b3bcd0b8800066b68e79db0ce08774019db55806155c75662c8293399a56cfa0cad325434dde92e200019ab1cf432800033043ba00ceda594933a70ca2e2ae83398b, 0xcfb69080c22a891984e101a334508000066b68e7867043ba00cedac699dc86210d2fb591ee993539bebf2100000cf6d067042b6b1a10ccefba0b8b8f39e06465ef3421d5b4ca100000cd6d1cf3b6087741711e79f269105, 0x7f2ac5fc8004cb1098fa69b87924000334cbb6882821d2f10833ccde7e43267e8563e9a6e1bab000fe134a690000cc33821db47d0774cd56a00019ee82e2e3de62da0ce0876d2105de7d2cea3fdac32d08000066b68e79db, 0xb53d346500006684082c42317ba0b8b8f798b68e79db0420676d23f09da5d32ab575656dfc8cad0ba6561b1f4d39274da206654b29e9673075a1fc800067b6908105043ba0b8b8f798b691fe9731613a211db2184cf24e85, 0x8d52ac65000db5ba177867586c7d7f5e24d200019edadd0fe577a1020a62d6d1cf3b619c108cac21336688c219400019edadd0fe577a1020b108c59715b473ced821032919d5e972b632b42e99586c7d34afec93a6d995e5, 0x1944436d32c32c73c1081948c99724e855d333ee11710000cd6d067043ba36d0ca2be86f4ef38eba7b91f8cb4cba5e66ed6219109d5e49549a146500006673cedee8033b68b8bcc421109fcaef1e63286890c4d3a1574ab1, 0xdb43b868ee8194441961965b473ced98b884414b8a053dc8433e6854d27b80003320a62f740ca220b68e79db40a13b3e2100000cd6d1cf3b619c10ee8033b6b0855f1845f70a4ab3dc0021d9622fb5a4be800066416216e8, 0xb85836181ee00032b745a1bbce3cb880006619c10ee8db4b686532c3dc8431a18b20ba5d5accd2e3840650000667b96d1cf3b619f6d0c22a891a689f4c2084000033db5ba06532c5b419c108d11dc7bb1a59c48c7b800033, 0x47e0001990588432833821dd00676d210bbb9e0616d8d2e8400003320b10833ee8033b69779f456a30aaf9d52e2659081f94f08400003388419f6d1f420aad46155f3abba17798b032658881f97f7a14f719cded28d08000, 0xd0aa92a04a21ec9a4000334d3a14656dadd00674323f4204322106785a588ce5df9aa3d95200006619c10905db4840860cadd0067434cd8848fd9617163ebf905de04d200019eda420430828ca0ce08774019cf030b434cd, 0x13fa54182316000198ca0cfba36d18b884415081926584311fa693aaaa132cd13e87590de10bb4f31c7aa4d0ab7d61ded20a00158aa454800019d2794435d520000668ff6d210219ba19619220b108c58ca0325c577a69, 0x3163ec6e91aa3d590b3a690000cf42eda042414338cadd0067436d64163098d6992164c7074dd677cd51f8007344c49880006757e6890b47a00019e99d0a41433821dd00676d1d5cf0aa26898b3e87591e8fb1ba46ad3210, 0x2b66cf3b8c24168f4eaa196348fecf4fea383ed77ded42000019e9920a32833821dd00676d210d0cc6b6b0c248c9a596332afe864f34d1b8242dc7d6042000019e85db408482867195ba00ca10d0db59058c2d328f50ca3f, 0x1a23b88675c47e00019e99d0a41465067043ba00ceda4203447710c2664dd1fe784cb6716fded30482ea0e77420000198ca0cfba00cedad0c647ae9b336f2911f800734644c8800067a674290519419c10ee8033b6908192, 0x24c41410ee8197bcd029df196000198ca0ce08774019db4aa091e8699a82c0003320a19c10ee8032e736d69942032c91ef31ce816cf126c699df2cb2cc5b45d779260000cd0823fd0a4989186718482e7f1260000cc65eda, 0x2c5b1e958e7001b6b7432c324498828213e87590d9a9afc39c00033db44337432c3244988286704206505e6f19639f4bab599a6a50dd7e19600019ee8043b6996105de4e3c8619224c19c65e9756b334d4a1bafc32c00033, 0x2e26588851c4f07b8ce6f694639c0003324c41465021dd00676d192658430658c22a891873aa821648d8d1715df46d3c1df339bda510cb0000cc65a46185b68866e86586489310519419c10819cde39e689d5635d5abf278, 0xe684cf3795b3679dcfc8c29a23080003324649b7b19c1ce41410ee8033b697480c36657de666f1d957068954a4a48c000331ce49b7401932c441749230000cc6592620a32833821dd00676d2a821648f4575ddac30aeeaef, 0x6648c73926dd035c060e70000cc7392620a08774019db44439a1332466ccafbccead571231230000cf6d6e8267cd07991018432c9310519419c10819a387e73c26547a77d0d9230000cc7392620a19c10ee8033b68918f3, 0xd25a4c61000042e5433800067b6b7401904219c6510519630923265ab7a181080006639c760c219649882867043ba36d5bf3ac9e3aed7ca4e5886100006648c610cb24c41410ee8db4658afbccafc3b3639dfb7e9e076000, 0x690ba21ea42a8000933f624c000933a324c000936ba24c000936c024c00019ba224c000198192460036d00500a0006125c1d8414000c2066aa33c1d53ca3766a0ec0003092e0e7000308f28cb0000cc610dd19400033e95, 0x4beb6100e466330d5008003bf05d0580024c0d221c2ee34552203a82e31060e4027c425e12bce843b4da9b184c21421340673c618c3ba0726f84736aa77277c0070cd950ba0bc438810704bc2579c0d9a9971001c6a0df0c, 0x8609aa40008ff2c2690003081086747f04e15e76d30015eb3ea853b8370ee30abb9373ee5dcc9940006747e91b29700879c092f8000cf0b1230000cee751f80004304f3b42b42000093154837c301a42e86e04e0fed1, 0x18db1db887560011fe5f73800010bfc73600033a465b48ff7bf00ca497f8138d5bed5400704df79737e705dfab7f83adf001c061e2dfe10c7d6f800e02dc18f800c71bd1cdb550abc19ad2df00019dcdada000087172b5, 0x7378e74759ec1c0011fd9eb3c0032fe506f3678003de42097d32b705490ad5ab9bcf2dc748bf96af0b328b5cd1f28dbd669d1cd8667800c730d5b0ca30008ff2f4350008ff3042c00099534aa4856ad72839c6badf5d5bf9, 0x6e09a55242b56ad5667e38c92dbe1663a6e7839ac364cd9a3daeccf00008717e49000087256380008412fa696aaa9215ab57bd33db7c2c6af943073f96b99b316e6986b67a678006c4d8f4862d000f79082656e0a9215ab5, 0x5e97b74b000d36ca34a5a9d2a000611822ceca21274dd2800061182341782d1e78d24000612fed0a000611e5cf59f0000c20669706ecd9cf4000198f3e69473378000663f72f800184b0f2f0000cfa4f2c8007bc8412fa65, 0x1843ef5180018480b5080047f7e35000001080f2fe9b00ae3de6123cf05428e66fcf9a174f69f00030a8f1a0d25a5b4e69e0000cc6110be807134bcabd38000198f61af4774b800184608b3806d32ca34a6958496a4a866e, 0x47e49b5debc001a9a566bb0000cce7eb9000308e26b7000014918060109d149531d6c000f36b3cf9ad0000331bdacc00033e3507c0a6b1000015c7bcc2467e72f1df011a6f4fea0a39a8751ea79a9aa400033551a9c00033, 0xd37492d49a1d94000199cf21768f64000066aa33c1d53ac34668ec30003081991ad84001ef70c49e0d2171df82f10dd471140294358e79584940003aa0841080070c416ea100eb1068628e4ba0b929935e80074e23446800, 0xd99b347db281ba9d2d4b0cd379e0eaf405e9500c915be9d69a688d1da0000198c2cf075485f40015a64a0947d992acafbcc9a5b34006783ab0b4b14d3d980037400a014000611822ce7573c4d4d96000610332343747dd1e, 0xd2cccac1dc33adb5c000c206673ced98234059f3c6cbac5b576b000066308c11671ba3ef3c6cdda0ca34a69584801ad4e6e5e97b76a8001840cc85f4028fb3368005283b5255ed00019e0ea95f79934b6a0001840cc85947, 0xcfbfb798000ce263790001840cd2e1e51bb35b6f8001840cca09b3957b78000c22ce60b6e6dd000648adf4eac9b700042d2c53576d8001840cc8d0dd1f7a653e6cad2db5ed1ed900030819e99d37b58ed9a02ce3ec6eda9, 0x9a5a634de050ab0ff80800066bbcdbca8a423477f800066309546783ab61517a5ddfa00061523b5060d9dde5b529737e000066aa33c1d5d3ae3f9a4d2df600019aa8da865b9a0f3b51be400033a486de540ee1a34877a800, 0x307bfd9dbd67bcfaa09c29857b833b6e1dc7c1e0dc01e180d21744386fa9009c1fc0a99190405b829bc760000669191f867551c0773889e0615f80702879b93736e5e0e000198c234046a257030000cd2323fe34aa0eae78, 0x85d05e21ea4dfe00019a4647e19d541d5cf134b80c3fdcfb93736e5dce000198c2d31a6d3a105551d01940ec00b6a77a91a1d80001982118449b79867d30ca3a03a8d369d1546783abbe77defce703ce692c31d96a69211a, 0x7acf79f5413687be77db3b8530af7e6e0cedce079ee19a5b8d61efd1d89961e702e01b9c1a42e82f10c2fea48aa1e47600074e17c2f8000669191fc3ce05c01541d5cf134b73840dff1543cee7000ea83c87900106f86034, 0xbd87f47b4d3e1000019aa8cf0754771f49a3c1c000331849d082a4ce9d484772f4dcf4908d1a1b53c04002a8e9d2a00c80a5e89d34d524dce000108330ce3091fa46d309d082aa8cf07574dd24d3460cd0da9235bd403005, 0xc9cdab968000cfa4f3fe916f1ca80004010017e0bf28000e9c40080000ea03cc4808017e0bf1500030b3c5e0dfacef878000663b34c2a8cf075780f08013ce079f0a9a5c2c000c2e82b0f850001840cd546783abc1ef681b, 0xaf8429200007542784f00048c8fc10867e18f7a1e702e0026db4ebfe1b0a9e43fd0f5cc05f67f6d58c08555e2e491e93f320019772736ae600021dace59c0011f867de7bc84d905cf00d2fc443d2775d33c95e542705f65d, 0x8aa9d003005033b5174e789a4b0f87b2820b6a47ea038b826f684d445f3846bb0c6d3bef96f0c56d06df35ed9fc7dc78d6f85ab3a3ae1b089a4d095469bbcca21ec913d9a331a406bc1145e572c95069dc56e55a43a153c8, 0x5500140c8f33ab9e39c4d2da8f7a1e702e0001974ac3e1fc5482b3be509038d2f0dfe04d96da6adc000109268270af3b3de837007862800690ba21c37d4804e0fc054c804c000c20669191fef304219def43ce05c01541d5, 0x1e67573c7389a5b51ef43ce05c00760065d2b0f87f15d30ca209c2bc5cff13a105b53b41864d445f3846bf2d5e2bdb1caf60000ccaa72e82e0140cbdea837b4c9ac2b4b9e527a81821cb4000331ae032b900048c8fc198c2, 0x1e67573c7389a5b51ef43ce05c00760065d2b0f87f152a905e1ced183f7e100e98adcca37dc134e80600d3197fe98a02ba0310f717b11a641352e0a2f4cf386080f61ae9c396e305f6bd80002148c8fc6103355099402819, 0xde60cc610672a907a0ba014e8415546783aa99eeaaf7a496a4b4320afe7448d3e99a8844e8800820c65049d17cf03b673533a200033dc131949e941c6e74001eebdb30dcb40024647e30b798330ce0841a44355099402819, 0x1848ff79834886015541d51e79e39c4d25863b132819da8f7a1e702e0001974f0fe2a552fc72e82f5cb4c56e65104e15e2e6d3bed3a41f873b457b41ee6cc6796f3a4ce74608541bdab08bc6797a0b0151be781db48bc000, 0x886744c339358fc90283e73a200221875632e81c9815205b3ddbf1458e00019c430eab618c410402aa0eae789a4f41302a34c2e820739f7ce69b922093d5751cc3b758e82a08d9723b2b53ab29e61931c61d100008523033, 0x509846640306c0001a44358ec620e8504c2e45cb403e4e330813c158e001f02d94c6f0a020cc58e0037f0348870bb8d6a4880ea220c1c804f884bc2579cd4c1b421da6c6130c067a09bc67187d56ee5f0ea82d20d8002d8, 0xae40676a2e9ba384a082010280d2219548270af1731883ab60e8c1c06dc5d30850806e793818630f92b183a07269c5b510281cf0cd18e07b3294d71d1000e8b606ba746fd81b4177510ba20c1c8050dc0a2c77590798c41d, 0x880b620e873630e81c9f334c43fdff8ff0000cc10ef30ce0520f2d806910e0e0364c6b1dd6404310625e127072638318104768da8d74a55ec0002926373eb1c0024647e0cc10ef30cef7802efb6d30f3817004cf75554006, 0xe05c0209c2bc5c0676a2e93ab9e269369df69d39d267bab042e8e123a30796c41d5ec1cc7fbe740efa1f1bb62d47a387101201011d9b984c4a8d3320a73cfccd211dba938d641d10000cc0a034886149638ff3103fc00443, 0x9a899917dd2b26300235f62f0001d38c01800001a44385c10c3141c4cc0004c26f9262600003324da99da95479e8040a0343d0fd5f3a0aebee601410005000010a4647e0cf79a010280d22195482eaa003005ae4ca1ef43c, 0xea8608c100091819926de619c6123f550018028f3ae49940c9d5cf1ce2696d47bd0f3817001d8ba561f0fe2a5534c56e650da4536fb4e84141a417e5d7e2219783a3a99e7bb505104133a803cf7044c320b53b412030c, 0xbdc4dd248b85a0e880048c3091f833550018028f3ae49940c9d5cf1ce2696d47bd0f3817001d8ba561f0fe2a8074c56e6d3becbc70c56c101f342abdb1575f9f78875c36489e45f5be16c7508998c228c183574408978, 0x41510de6b98d7e09cbc00048c8fc61067067bcf792a800c016b96fbda87573c4d20811d517ce1293157863e6402551943de879c0b802c36d29d133f3a92d1b21989b2e46b808d1598d10d09168591cc97b00099d144202c8, 0x2f0001230c20668fc766984e8415546783aa01802bde4ca0677df381e6da61e4d2da8ba7812c3e01c3d94715adc55100d722f10bb862b6080f9af6c554807dc8d5709a28bc78ce1ade3d8a4c2d59d1d4225463a37557b6c9, 0x550c31d119cd9969c6bbc10000cc02efb0320193a6783a2442ef328b503f501b0cbe30b5673a274657ce8800acf360883a3001a6d86543744000198c200a019546783abd32692289a89748d6d03a200010f0b8265e215e76, 0x3ab9e366b284e96a74ded000cbd2a09922b7d3ad34d11a3044006783ab7b6b79f57ec0001982148c8fdef4138579da1e702e00aa0eac550f2551202400000cc02e981d85e0e8bccdf60640327420af06925a8342f8000033, 0xd2c51ce243794a029944242a001671c1100030b4b1822ceca34a424b52b3b372f46197b27180006630885f402826fa55ca50000cc611471ba3efa01cf389a540514137d2ae1b800e126f8df0001840cc6e8fb217d0381c72, 0xcc6110be81c0e08c4a94a59cc14573ab748df66fd3801b4cd97650866b441100075405005650866cbd68ba400019950217d034366e9fd590865970000cc611cf3b712a2b96794a000198c2217d03818fb1bb044b3982, 0x1d9a613a2a8cf0754030057bd04d32819df70af3b62e878ff3817003a2b0de63e0220ceef0328da1bf26a3a24508be16a400802001a42e7c505e21bf6e34552201710f31060e41112e2b369e1a56eaf31cabc000e9c560ac, 0x82eea10081406910e170287c0b6131ac7759074c4189784c61c9c042087a0703f57685a5f000006677e0bba885c0a10081406910e0f31883a9842840373c7a0c31877eae4cb4904204ed1e18e07c000010a3f48c0cc61178, 0x7508040a4104c903c1a3a080510d6c052030621cfb190e6f71f13e340efd5fb720200a89e13e2000e61c9c43e1905f60ba87eaf9d050524c707f88a64310fd9f472773ce478cbf6000828f3c057ec000d271c7c4000199df, 0x7c507b9b3180ea140c33d77b6f4389f197c986904b987ea40b903c3544f5c001a62dcf930d000722f5cc33e47417500abd7000ff1d0186722e788f7197305baea0004c9038f5b9823c393a13fc0000cc9342e7c077f97417, 0x8ef138560b2d19be9c6ef77c03a9f15184cf040f52757e5529a89ea00019f798213bf05dd472e85c630aadc1ab699d58410c949a1f1000de419e29c462aaf800003324c77e0bba8402053970348870b9f0402820991d040f, 0xd31c0784009cf1c1ef6ac3033504ad99247a4ce691783bf7ca173d77ce8b20e4177508040a72e06910c828d1b4cced3a1b7a4880c9bddd6506cf7dc1ee6cc6392209726e61dbbe4314619051037b6f428216a76931c37b17, 0x4064deeeb28367bec0a3d77cf071161ea5b10758c87340ee59f1900202e4dcc504314621053d17b85a9da4c70dec5a3bc4e7c02b0590ead17be9c6ef77c546133c10e1c9d9f9d4b6a27a8000c20668fd6d6f3550754762bc]
private def sub_c_0_3 : List Nat := [0x80a9d6083165309bc4fc954ea0037f684d0e2fd4c09862c000f42637ce9d4000c20668fd6d6f33bf05dd42011d8af34c701e100273c707bdab0cbc5f2e5c0d221c2e20a066a09922b67551e8d1b4cced541339a49d0dbd24, 0x83a0618bc106a29800ac036a67a1f23e77f8140f50003bf0760fc2e069015d01e830cf9de82616a200379867de5a13438bf4c90158b2984de27e4ab17001bcc33ef28820d3689df83f05dd420185da13438bf83c069ffa62, 0x7c400220834da277e0fc177508079744385cc643ac1d030055f4b53412ff1f38507c4000198c247e77e0bba84023b15e698e03c2004e78e0f7b561978be5cb81a44385c066a095b3aa6491e8d1df67aa0fc41da29d58c875, 0x319410001df82eea100f2e85c0d20fc41da2c5e083e2740fd98cc1d030619f4bd0412985f3bfc00077e0bba8403cb81a44385d0796c018034621f40737feb1d03f2f7ecfd800441069b44efc1f82eea100be283c069313ff, 0x4020539742e068aa0c569483cb60c441d7d0f4503398209cbea5a634cf0434a000067bccefc177508040a72e3140d221c2e550c620ead830cfa5e8208730412a5a67820985f3c1ce49a5000067ca52bdb4d4b00019ee0d28, 0xd28e81c99ce35c7265254319ac563e1ea0000ccefc177510bb972010289920810476bae98c10283aec9304037a0380e73b439c000efc177510bb97264820ed60f2d84c5075f43d1809cbcc48e0769ae800033de677e0bba8, 0x410fc0126aed51ab012000e19b241ac1b8f8000198c247e49b79867de43b15e698e03c2004f0720a066a0992cf056ceaa3d1a36999d93326f775941b7367bef4268717f7b5619784e80d0efc17be4ea1009ea76ba99fe504, 0x773aea7b2cbbe35bd006c000049b79867d4c6ba944a4199ae800027048e634a000e1910cbb6bf8465d800443e1baff5870c0e30cc13824730244004237fa829f7024862c61034327de7a1ea0912d4f7012000838ff5aa432, 0xd28f35fe976d3080f3c5dd6509d154104773b0360855a96c76e0a47ab7764f8d4b00019f49847997174376c1000ea83706e00049b8647c2ec411dcc43e1aff7586c0d5c5a7566a8d80003866984e99e0eac432edc34823fd, 0x9a48a34c5dd651bec0ce84d0e9d23e4431225db5ff0dd28ff5e6d4b730829f76d263ac9d2fe420aad418aacbbc752c00067b83b0523ed2001bcc10d5bbb3b03608005d07cb256c00000cc9323f0cfbce3e70cd6110f86ebf, 0x7fa5db6907963b046e084748fbeaaddd93a07c67b3b92992ae8097eda4003534b6df400019a3f0ce0d4bb3a87fba61018090339492f8a60ab5118b69308e6e69d45d0ddb480003318449b7982147fac38600955075561e78, 0xab77678e72d001bce0dbe63e3c700006724c8fc5fe783abab91d34bd595bf542575965fa3a85513fc4c006783ab7c6b7f55e16000198c247e49833ef3e18025541d55879e269228d3080eeeb28df6067426874e8415d4035, 0xf0d9a245d5a742c3a18007542c05800024dbff8d417e19ac22189179bafc07827d28e4dcc741e85a5000188c35d080043a7b0f679374100019cc6106949cfc006f30cfbcb4268717ec594c26f13f257990000cfc32e0a47, 0xd60cef4c678bbaca37da74e27cb7a1f130000cc6112647e025541d5cf13491433b235a61946fb0329d082855df53db996bae7f0cf4a7438290462e89e1379a2f9dd5a74dfba18000668ff4c3284e841554433d2822b3468d, 0xa97b4900f0b5961577d17ea86c3f89a5fa960006103347fbcc9311a5500240ce84d0eb0f8670b597be82abe6d607573c4d2450cef4c5dd651bed3a7137fb41133dd54573db57aa2d5bc4c000c2d09a1c04ac3e19c2d65be6, 0x1d85e34c2bce03c1f84678bda0240cd4132456cd99b720a9d2921d547a4dc68933b4c7aaa5954e34cec8d5dd651bed54055df497c3cb1d82370445a677a76e4dced20000cc6123f24dc3004b3b235a6101819587a1343aa8, 0xda40007ca007737b80023fbdc77ea580006619c9323f579a6380f0720a3b384009033504c96782b67551e8d1b4c4cc9ba7436f492ee9b3bda5e1541eaa97c68aa6d2d2611e08879ca55312f9b9d767a8000c20668fc936f3, 0xc9fa4f8400920a066a09922b67551e8d1b4ccec9993736e6cef6ac3d09a1cbc54cbe9b48597130000cc33ef2de6ea0b88bf5519e0eaaa9597406b7ed231f2923d1092ccee769000067bcb79ba82e356f0519f22b1e9dc958, 0xc9fa1165df1550066a095b3aa6491e933a035bdd4171bdc5da6922826e41468da62349d0dbd2440611e2eddd823a4d9d9b3a997d389ed216d9fb3009ada4001d50b616c000198c247e19dd4171cf07ab4c2bce023b383d4b, 0x2f0af380f07e117b743809d08b0c0cd412b67ab27d4b597b4b8670b1d80011f8331d9a615e701cf1c1f84009033504c95dd3d593ef6d4b08f04769079da4000338331848ff3c1ead30af3808ece0f52f846872f0026f6ac3, 0x9966b8b4d289d2331516afd5bd1c003a714628c000330ce8fc932a83aad2e74aa2e27abf56f4300019f790444ae33249f1300019e524fc2e5b48000c2036b2f422bc000020e89ea00002402f082f00006103347f9e34c0ec, 0xde2d81afe4ae90000198c2de68fc339262a9b1b583e65519e0eacd14023b082f0b3d5c1f8410c1a37b404e84d3377690da65780677d93370eb3d3a1376506ccdb91a67793f7d4d2c31b48bf22895750c7cf431471de270b0, 0x425bea41844cb15baeaaf65ec001f36c64025523e20a886f35cc6bf04fd3c000c2cf07579c2283d55c161f4c0000cc613e65519e0eacd12f080783933bdab0fa3cd2e97d1c007383f7d2b41e81701d2c006e8e91d280063c, 0xc9d3a62f61e6440f53cc783492d41a17aa000108c206619f79926de48fcbc01900caa36a2e9e9ef7a09c2bcec298763700109d1f36c6cf075668efb40334961dedae1c3c78bd545eca270d6f1ec52616acea8745579693, 0x6e029ba3d72da934961dedbf15c117ce1ade3da16846a8720e3aaf2422999dae7fd4cdc73cafd83ef8a02ba01a462a39898a726e3a80000660213a006df6064828f32207a9e63c1a496a0d0f470000ccbc6fb032417a3808, 0x165d44e499da74ab166d6fc1058f9fbb5ea2003796f30ce2ff864aba871e87c98c35d32d562cdcef820aa91676bd440002147e30819ef224c19f79bd5e180d1546783ab344bc6fb032804aa0ec010019ef413e989d215e76, 0x1a24cef6d4ba83a134cdddb4db51619b770e9d09bb28234cee69524e708a101df2ea3a9aa4bcf76ac8044f32b83176081d018e9c0f45817aa001d38c718e00019ef3cf1c3383d4b4beaa0eacd12185520ba0120b41133dd5, 0x587c3d943de8270af3b0a66e09d082b3badd6a72c6bb4066327aba53e320c600bbcf717133750000e9c5d8bb00030ae8dd7677604000331844991f8675519e0eacd12f1bec0c9541d8415eaf0c0690ba0bc43ea1c1f8410c, 0xe1f05c78e9345eca270d6f1ed0b6a1af2cb960533d27ea164f9d7515ec0001982124c8fe09c2bceda1d542e9010553536bb79eed6b71e7ba3d44000211844991f867067bcf79687010755544e12920d221819da8ba73c4d2, 0xe1400019b284e841554678da16a67f0fd4063c67ad810000ccbc019e0e56ea0bd50000851f8671840cf79978df6065009541d8415546783ab345eae87e10021ef413e99d1d3a42b9a55cb6a2e95ed9d961f0c6e17b6fc570, 0x6c84cfc630b0200019a74df606482bc1a496a0d0bc10000851f83318419f79aa82f1b537d8194025533c1d5e7134b852c3010019ef413bda9d1749f7856bcb87be6cecca38637082f7e2c091a676c827f5d5b823c533ce4, 0x6619c10a741d8bdb852a82f1b537d8194025533c1d5e10f7a099ea856b0f3b5ed6e07ddf370c0690bafc4437eba4de0b3bbc1b41944fe9a9bf078a2845e3f5863a2b030b4e30426d37da65c4ea886b85d8c7a5129243e91, 0xdf70ae926762d0684e3370b53be59defce703ceb94ab292f56ead963b288ec09f7a426e3850000664992323f5507573c4d2d4daeddac3fb020011f8616d31723ae58176f54001785ecf5404006b03d1d7b0001848ff79ef2, 0xea6000936a8b03c82c08001840cd546783ab34482f07218346afd21b4dd008d3438d5b33a880a2666ce55f520000cc82aa84e9a6f7af51000bd882f0ae0e56ceb521e98000108c20668047610555002002bde8269d34d819, 0x2a83b082aa8cf0757a6752010015ef4134e9a6c0cefb8574933b168342719b80a6b53be59defce703ce694abae4b0ca4d707aa8beead96adf604dc753e7505dfec3f50196239844e9800379ef247e99ce9e5c4bf20c5fe58, 0x957b53a60000660213a00500c41479910e8ef074d95f79949319f010000cc61105551c052674e015a66908191ddb9ca3ecc94fb9c000331844157b74c01201b4c8194e9a6fa8d24234686d4af6000084198c248c8fd7b201, 0xb8349e0bbfd2e5c321fa4d131d3f2c4e28662fc220df0239728ac4379ab75096bf181376153c8bd642ac080006619f79a7455079cb4a147fb3779d26719d2bfab000066065544abda9d50000c20660140c80655051ca0ecc, 0xd4daa35df2056ced6f58000423092306747e0cf79af6dce01b3c1d5e98aa002f01da9befaa0d0e7134961cd445e020a48f6ae4f7a09c2bcec298763700329d10095420bc2b4dd242d060cd0bd5b52ceeead96b03d4fab73a, 0x3ab9e2692c3032ba6c0f0f650dc2d4b3bb2d757a6154371cea5454182e3c78674f86604621bcdd7e09e1143a854f21cc393e927a7a16be000b621d0e3810989cfebe722e788f9e97c67a400723d7ce45cf0e31c60009323f, 0x58606574d81e1eca3a64d445e526b93de8270af3b0a61d8dc13a20120b492d4968676f56ead96bd66e35f541ea67df5f000184084198ec402bdb73bde00bbee09c2bcec01954701da9d5068738010526b91054e9490b43d5, 0xb2d7afab70ae7505dfef0c56dd3e714331be04621bcdd7e09e1143a854f21cc393e927a7a11e90000cf79a3f0ceaa0eaa674de74d2fbfdafd37671106e1400010833184bdb7380800aaa0eaf01cf001b6a6fbea83439c4d2, 0xe9934961cd445eba787b287aa7a6b76bb318e94f8cdd35d388964c63712a2a0c343ef5f2f580047e49819e584025520bbfde19ac308f4f17e2ee19c5c02310f5f8c08559ec420840008fc19aa83ab9e2692e94e8804aa5d5, 0x5d3c3d946be406805ea9e9addaef2c0a6a4e6b8c63a53e3376f58ea446d2e637503065caaf5eb00030810926067bcc33a3f5edb9f80808d7c80c02806551b537df541a1ce0a4a01ae549c0cd818270af3b3de1d8dc33c1d5, 0xe9934961cd445eba787b28d7c80d00bd53d35b853084bd699ce9f539ba7dc6754195e578420001840851f926067bcc33af6dce0140cf01551b50045818270af3b006df7d50683de1d8dc2b9149e719e0eaf4c9a4b0e6a22f, 0xd7c80d00bd53d35bb5de586762993a15420a212ebe934257e26eeb02ef504fbc8317f4e0d7169a4f388662a2d5fab4420001840cc10ef35edb9c045818270af3b00655001780ed4df7d50680197bc3b1b8572293ce33c1d5, 0xb7f1d0c9884000e9c5b8b70000851fa46cb104e15e767bdc032e702e0bc12f580018408419ef2de68fc339265edb9c02819e02aa36a008b0304e15e7600dbefaa0d07bc3b1b8572293ce33c1d5e9934961cd445eba787b28, 0x47fbcf790675edb9c0281900dc05546d45d35cba63de8270af3b0a61d8dc37d8084e8804aa105cf0757aa1491a1ce2692c39a88bec0f0f651af901bd53d2ceeb7658d76211f370c82f7e349f06bae93ef5a67a4f24cc60b7, 0x95150478deb00008419a3fde4bdb7380820a9d00308438d4934daa8d9852402f01ae5d31ef4138579d8531541d99e38624fbf124ec0deb0002ec5bc4fb02000198c2e98015546783abce1141ea9a8b0eb70000420cc61126, 0x293b51ef0ec8270af3b3700339635ddeb4cf970e4cc619c5326eca49c4556f58000428fc19926de619d7b6e700a06780aa8da9aef2c00820a9d00308438d4934decc293d31ef0ec8270af3b370df6806941ae98d7af63177, 0xcf1348041054e8018421c6a4880f4d805033b517496285b585946cc2935c9ef0ec8270af3b370df6550f4b3bbd69015b08082e7a400021066308936f347e19d7b6e700aaa0eaf01cf13496180820a9d00308438d49101ecc, 0x14c3b1b80194039e0eacd2587350f4897572da55dbe6cb1aecbbca8a827dc78d1542520c5dc5c89e2c0f4800db504def034886ae7976c6e4bc6a203a812f10612bceda6d4d60426cf2afc4b8000420cc612a83aabdb73f01, 0x6e1bec0ca012a9a4efc6fae19ac15b1777cd962a0a123ef376418bb8b913c5853935c5a6944e2198a8b57ead480000108331844991fef3de4bdb7380820a9d00308438d49101e9b551b30a496200bc076a74c7bd04e15e76, 0x1090b4b11c6ac34919469badd348f4a40baecede0dd55e425db4d41d765dc4200004230819ef2de68fc33926cf07557b6e7e98aa002f010104153a00610871a9269badd34961cd43d280f661492c5b51ef4138579d8530ec, 0xcec3b15d806cf07566a22f7bc299b8701da80213a0847505c482d245ea0d5fe97649a3c63a3b9a2a2c1091f789d20c5d9e9000084198c224c8fc761055519e0eaa015edb9c0400600af7a09a74033bee15e766e1c076a2e9, 0xcf1349618065d3c3d9474c9a88be709491ecf7a09c2bcec29876370ae5bed3a0847505c4828972ef504f496838c341ea9767a60d4d72f58f16a6de0bf08822efbc110f2900000c20420cf79ef2dce0140cf4c5512a209c2b, 0x7505a0e30d0783c68093fdd6110c48e11d7e2fc5d8c0a711733d9a80c4e4c13bc1001bcc33ef27505c4bb3d306a6b97ac78b536f05f8441177de08879782000108c247e0cc936f30cfbcb73805033c05546d4d77960041d5, 0x1840cc9323f481b9c02819e02aa36a6bb3ab9e2692c300cba787808e9935117ce1292f7a09c2bcec29876370ae5bed3a0847505c482977951505e0d24a72bd41abfd2edae878ce27725a5200000668fc93177cb0ca0a48f6, 0x292adb2c6bb4805df4dd242d0684e35a9677bf5e0f1a7a76f0d708b6471e208d7f17e1103ca12ae890000021067b9c02819e98aa2544138579d87608475082d5dbde14cdc0b890506aff4bb24d8e9484458f1a2af0400021, 0xbd87f47b4e184c0003388420b9e0eabdeca5c1f61d21b72648add5fb4c1e445c1179c0001083324c8fc61067de5bcc423a84165c4761055519e0eaee701001802bde827d3380a740330af6a4d2cecba561b7014d35117ce1, 0x6630b79a3f720524a3ef64e8211d420b2e2415546783ab492de168d3460cd09c6deb6a63c00567622d91ba38955fd61cd4dfa8bd090794bf9605f844ae9100000eccf1a6d7a978e11d1ef6c2684c000610335519e0ea81b, 0xd81b00003347e49833a40e34f3a203904e84155400600bd3213019b79beb49d3800019f79ef2e34f4cd70a637310343e843922fe3c4400000cc613904e9c692010555109a92440d34684e35a9235bd402f01ea9100006f2, 0xd36c34bc429a70bd1eb3ea2f0002f6dec5794e000390481c69e73d310841620538e0fb0e909950d9100000c20668fc93274108ea1058ec20aaa33c1d5e0fb0cad9b7b4d346afd242344dfa069b0d9beaf6c4f08e1b0003a7, 0xabe46ba0440013a6499f519a57b561dbc00041783ec3a4256f847528800011fa401d84178d3ce2f0dc325b87d0e84383ec3e11487a915b2f00011f8671840878d240108ea1058ec20b9e1c827488193f7164bd27b86de6e0, 0xade1123c473906348aace2bf000061033de7bc91f9d55519e2692c39a88be709491ed3f853019da8ba5d420b2e37b7878f17727deb7c2d59d50e8aa129061132c25fe2b7ac00033184415546783abc1f61d2132456ed34d1, 0x48c4991f88475082cb88ec20aaa33c1d54805e01abfd2ed6f00400600af7ba67014209d00ced4ae5349b80a65873fa6a22fbd7a6e1fd24d76718dc5f8d7d484789f77725e00003347eaa0ea9d71a538b5f000de419d1fe58, 0x20bb0e90992b4ccec8d699cf07550dd5f650aa26893326e8a2b81b74e86cf7de841d9a1dc388475082f293ce0f2c778d411b82ff42388b48f4eb3beba3a13a5e700020a02002d6e4e9bef9c15fd37bf2921a1480000198c2, 0x6a6e43656e0000cc611d5cf15c1618195515bafc501bd95bef756e0008fc932bc2fdbeafc0000663091f926e35ac0eae78ae0b0c0caa8a87d507cdee7735bd5e2cfdf5d0f6956e0000cc616f30ce8fcbc240dcf10004f07, 0xa428a10da7436f5c268d245864cf4dbceadd93d5e538a035bd86dee06a5d8bc0001840ccbc240dcf1034c9054e9b0f83d2136f4934d992b4c46804aa8cf07550dcd12664dd14738367a134388475082cb88ec14d5b8bb3d3, 0x4143600800c8412027484d49036000066211d420b1d84173c6c38816f383809d09a6690819df66cf9c27432548c3669b61b7b2a197e0d80006103347e211d420b2e23b082aa8cf0754bc240dcfb0e20707d0e02742699, 0xe0fa1c04e84d32c5a90b87531becd9f3845086d3a192a474a2afd70b4c3f5942c3234ceee0b1d64663d93e5299790853350c9f69d5e0f9a021b00008475082c360352ec3b08280800c015ef74c4209013a370a497af4dbce, 0x9a549161ab6d363f72c6bb2ef506542f53d20d5fe97649a9bc78c6b98c6b836000066aa33c1d50d9c06205bc01286c99cd10d800093033185bcc3382147e5e0423a80d8ff537a0b06a5d8488ec20aaa33c1d579db0e205bc, 0x5d2f78530ec6e15c8d09832d05e0b8e9be1f5057a8357fa5d926a6f1303c5eac6b17eee68a972cb88498ed5e3d20006103324c8ff796f30ce5e0423a84163b082aa8cf0754366e7010015ef74ce0284120274033b51b80a6, 0xda8dc0534d2ea8b0d5b149d765de541e9b52f059df1ac0e22d91c74b835fc6a1d37727a4000c247e49819ef20cfbcf73f4c0d80234d2a8108ea105a10e020176a1d5cf0902692b6d765de54658587350031c6ea85277d8d0, 0x20b6a59d9b8a2b81c878d41e3694bc0000ce8fc936f314cea0b8e93116c8f7d5c1afe6e0e9c74772350dc0000664991f8c2de61b0bc08475082cb88ec20aaa33c1d5dce020030057bdd3380a104809d0b469a306684e36fb, 0xd33484db86c0007a4423a84163b2de00800c015ef74ce02841b8178d3709af58352ec210000331847a6de74ccf0aa0029d5e0334961cfe00c020361c6ea85247b6d4d34ba5ef0ec420dc37dd7234260cb42742f0211d4171, 0x1221076000066308eb0d14f9b7c421db39fa6e68d24cda6877ada9234210000333ac3476fa7c0d82129251ed34210000331841b07ea03618bd04266d2a1478f2e7a108000615ecbda06c4200020a1b0f4884481b0e20707, 0x66308a08197986f8afecae9a6e0f48000667986f4d8370000198c22825e0000c206651c7e8001840cc8d0dd1f675b61ec81d991f36cd11d8000198c21f63748d6c3d9075b6c947db63b0760001840cc8d0fb94fb776f00a, 0x26000eff2e880001ef210500805eabd3bc465613000026ea105976e24f39081d77aafc5ea8007bc841403d5cf2760fb4007aa00140af9812f54000132ec0d5e70007540e41c80047f12239080159629e08001848a120000, 0xd3671a922107bca013e9d74ca97db4bc10ae0e500bd384d10009ba879c5dac3d8ad8827954bf1a71098000c206619f7982100c51e1680869046def5e99f982074109773440b8227392ec317e512534e0003de026cc19ae03, 0xe5db4c00067a7b7a4b96be00084199b2d4cb7ac0023f0ce805e9ba84ff62aace93b78000936a6d5013755d6e00030819a3f0ce014031470325046e8fbe98020f4e9e3b646b644ab2c53874ed725d37151473885b34ca81c4, 0xc11015582acc5f7897ec260000cf79f1a7faea2b7005d3a0200ce9ed374906f6c800cba5ef534a6487df370c85ced758eda821cfced608cf2ac15636fbc58e97ea7e80bb780042e3bf05dfaba8db400379f1a5bb7a75f2a6, 0x80aac15662fbc4bf7710001840cf7982100a018a38192823747df4c0107a74f1db235b22559629c3a76b92e9b8a8a39c1c4d3671a920de85b34ca82107bd09ab71b92b96f38d3fd7517af69ede3b2f9ac670c76bac79fa64, 0x85db6a2196a448ed31812bca61601d41c2560011f92606630b8d00638802002819d3da6ce352442097d32a7d7faea3646bbcb08a06f42d3b6ba6b96e2b93b78e4ede001bcc10f1a7faea1ef1d97cd633863b5d63cfd32608, 0x552427046e20003081992647fbcc1080500c51c0c9411ba3efa60083d3a78ed91ad912acb14e1d3b5c974dc54507134d9c6a48378f342d9a6841ef71a0ae97f2c265d769f5feba8bd62376f2237c0f9ac6589255c30e4834, 0xd885c402f380103780342d38d04e15e2e420f7b5f6d2393b9c84e08553789eac0c3b18bf3cef5dea00019a0175082cbb171c0f7893faf9242f29736f5000ee68821fdce0011f867de6ea1059713ae7d511d6eb95789dced2, 0x3d3a78ed91ad912acb14e1d3b5c974dc5451ce0e269b38d4906f42d9a65436da107bc29a13447256805d417141604de7176d89b8ade587b14fc77aea609baedeaa5f6d37884f2a9a7109800033de619c10e93402ea105bce, 0x5050198cc0784298a5e00006649810ef347eee7532107bc298028198270af1762fca24c0f82166b92f20d3ec31014640c8100049810ea67bc89cb862fca2ec0949290003081992647e19c7600500c51c0c9411ba3efa6008, 0xa4879a169623b734ca84e14515a34ed725d37179c0de42104def6a6addaed4027d3ae97db4bc176a15c1ce0379c5d900bd3137b104f3a889cfc6cc0ac5533f2f49297724270455d32b205bacbc43d8e8f8481001cc60d400, 0xc747c10f000067101e720100ba74036c8ae406574dc5e700234f69b420f7b176e2dfa00379a107bc88d0e3e6772995980ea6e180f170000420cc6112647e19f798081f6018a38dd235d3364005282064f4cab389a7b4d9c6, 0xdfb62b17aa9c5e000610330ce8ff79821010018028199567186f42d2c534ca8440da53879c6be79c3a362201450ba5084137bd396c53f1393bd773b3021380effd5d6e09fd32a1ec5f9e4f836ae639ed88e2f000dd65e21e, 0x3d32af6dc269027134f69b38d490f342d2c476e699509c28a2b42107bc298dcc47c5fc682bbfd4be9f532e2f00030819a3f0ce020036c800a066559c6389a7b4dd241bd0b4b11db9a6542206d29c3ce35f69dae4ba6e2a28, 0x2472ace36b7d3da6e926b385a588edcd32a1b6e13481881b4a70f38d7da76b92e9b8a901083dec5fc0500dbc79d8bb715bc0008438d6fd7fa97d3ea65e0200379adddfa000610331d8018a38fb1ba46ba66c800a5040c808, 0xc3f7518cad85d33640052f048c041e9957b6e13481d3c76cb14e1e71adf4d9c6a49ace16cd32a0841ef440d7db4ade3a8402f9b7ee2e43e97f73caf4d2726de000de63ab170001d802002f4c3d20187eea3195b0b64178, 0x5490ad5ae2e98c87f6d21d8830142c2647c5734ae16a449c3a5563077e4bee68000438c3180007bc87d00aa4856ad5cdee7c92dbd7ee35c74c55b9de1c72875973f243a00379ae8dce0037945edc4002e4d893b38bc000ec, 0xae4841ef0a684d5a240dbce1882dd4201da697d34a654fbaf7178bf8c7b8ae6de9e03c129a1d984c003799db7cd631532ddbd3c10006f3559c04003de42097d32b70e1882dd4201d620d2219df85c0174e806ae448d74dc5, 0x1bcc957050007650fd32e080038d5e4a49a7b645bcda71223956ed782b13e880c51734000570721e60ddbc0003b0028061fa48cbc0cad47d30041e9d3c76f616c895658a70a40e71adf4d9c6a49accf342d9a65436dae9, 0xa488412fa654faf79b86bc4d3c68f342d2c476e699509c290213328ad1ce2f269dd67b6d748a65490ad5a8bf39318f717047cd66786701e0a0d2176b1db57a66344343b106028584c8f8a0815c2d4893874aac60efc97c63, 0xd460187e8cad85d33640052f048cf4cabd6fa7b4d9c6a4879a169623b734ca84e148109994568d67b6d083de4be995b8463cb887df35999cfc0782cfc8c6003518ec00c3f4656c2e99b2002978246020f4cabd6fa7b4d9c6, 0x5492f20d649491c20006f319dc18006f292b734006f32132a8003aa10620c000ec0110999400500c3f491978195a8fa61e9d3c76f616c895658a70f3885b34ca86b7d3671a92210e357352fc634caea13ebfd8c600076008, 0x8e4dc05659884c00100ba8416f3b621762e20174ef38011acf4d806246ba6b92a4856ad5083de4d29975e3704fbafb6960381820d0fb308e1139dc8bb95573704706e1015a1636fc929c573407e1400100ba8416f3b62171, 0x402ea0b8b704fb81e31b5ab9400033ef36b4d680023fb9518c000ec00a0187e9232f032b51f4c0107a74f1dbd85b22559629c29039c6b7d3671a921e685b34ca86db420f7a13328bc918d00ba82e3c292fb694381e701c48, 0x17e571f3589e19d0ddae08e7e3b0006f354dd0c00210416ff42027d4cbc9400005d3a01b64572246ba404240cbd091945c5d3da6e926b33b6841ef20175082cb8dca4ca97d0e040e1ef062765913781f9180047f62b87800, 0x51bc8c00033217624000331e7098006a3195b087600800c015ef210e983f49197814db22b91e95d3a7a559dbd37b6ce342d2c5ade69d249c254359a40d3b09b2f42465171791f1a25712223c56e4aea2f5880bc49a75e1f7, 0x66608d0167ad13648df53000015c7bcccbc48e7f750d73a9e8e752000015c7bcccbc48c0469bd3f3fba86a7a39d440000584da15c7bcccbc48c034fed73a9ec4e9ebc1c8fa3f49b8bd40000c2687d24000c2677d1c000c2, 0x663dbae00047f38bad8001848bfad000cf0014918060105a0c19c6ea692e98f58d0b09a8f572d73d640000601071802923a62a48d0d1cb51ae7ab572eb000019910eac000611754960021db9a4965d546a84a625d4000c2, 0x579803c76000048764f5f00001802b8f246f329899cead09ad3f5c01076ec2b28d72f79082656e09a6cb1d9a65746de0bf8add78005637bc84132b704d2ea002bcc00dd6e70f3feb9822f09f77cdd0c214f5cb8533ae800, 0x71e0213a123798a4a9899c85b58f5c9db4ca8413ed6ed6679ba6ba8cbdc69ef75dead615945e5ebc10a203e6e9fc34fb9d980b10fb0761e060ac45414bf98193f75d0000cfaff610008fc19f60ec000059401e1b10faf8b6, 0x4240003383306c0d80006720c41800067de64b3b3800de521e4380006910e170bf181d97b3000b799941d058839d94003a800a48def4407cdc34ecc43a69d8b2cf63ec80011fe60cd0dfbb18008f81e01c41aec400003005, 0x71ef300375a481ae67f2104ca9f6b74a8326f78dca92a6267216d632b9d76380573b6dc134ba8e3429bab426ebd616d3b28eb9d93866b176bd9b71487b9bd9c830369978230ea12561b6b1c1f2ec800379ab056000379a12, 0x6e0ea002b8f799978918060103b3a69e64e8a4b59a7d9b39f3a9d31adda87ad240a3c672169dbd733fa5419337358cae75dec93862e75c11b786f29f7e8f65ad3af2eba00002923011accf365e1d9d366cea1cf89d3a9d1e, 0xbcbda7a3f49a49c8d25dc585a58ac4c5b951af3ae76a3266e4ae5e19b27dd79219b2731bad94ced600019949ed4000611a0ed2000611673ca80a92768000015e638fa4709b4292300d4934f6b7d734c6b9764000f7908265, 0xedc001ef2104cadc1d400571ef30918060103b2e2d896512a35e5d5326572821d97cd65b8676c432ed7044e1e7fdabb6800de6927b60004ca9a402b8f7991d85d88da4709b9c685cbdda26b3de420dc1d412300c0233c150, 0x54e00002bcc71fd76918ecea1dac308082a19e213738d0b97bb44d67bc84132b704d2ea0037234970b4b16b7edbd1e1276ebd7366f12213eef9b8642e76a99bb7f3f7579ff0437171185b272a754e000936a6ede0001991b, 0x42097c04150798e3face787bc298918063b7ae42befd87eba6b94488a929623c40a63ca0567432c5adee2f509c2ca0ae76abb8ed79fc3f0004991fefaea00011fa4687f0fc0000571ef30030ecebb48fa8678ec892d5399c, 0x2b9821daf3fee20011fd49a920006100537c018e2182341dc2f06922ebdc0000c2066014031a0217db7686cbee00006176d37ddb400740d399bfb680042097dd467800a48def747100cb6385e20727ddf375d00001613738, 0x10015c78ecea59e003123799a7b91a4b339715946df420f79b4a5f750543a8f59cf879bb8c768e026c1cdd57cc767b880000a48fb84a800dd49e6678d3c92e1699cdbe8412fb8fea3d65ef0a60811001cf438c82b2a4993, 0xe47b7d2599cebb716325898c8000030051d9d49e6123cf1a7925962339b7f91a107bcda52fba8010541c7f51eb3978535c5651dc759f6a9c2867b9370ee7122320401598163200007226e20476081dcc005d5b2c767b9000, 0xa73dce320000103b3a915000af31c7f51eb39e091a1000ca9d2fc64a47470f3292d7215f7ef53a631c252d3d338200565c5ea0ca3b8e1d54e0003398cee20007675100af31c7f52eb2a9f3c65ee3448c03685e7109a1fe9e, 0xeee0037945f8be00379444888003799f1eec00033a47eea003860082a19e002b8f799c6891a107bc97db48408e015e8e66fd0ba7b6feb48c8579f33b9025dc8d4122727dd000126123dc80077000a48def1f72bd504af000, 0xec935b42c26e4692cce42d2c5adfbbd392bdae75e4a8372a9c0070ce34579f33b9025dc8d41227265780000584dce38671a420f78530060c2bca3b0bbb9b21e2df75eb979af0f1ceec049dcf72c5c4899d4448bee61c9957]
private def sub_c_0_4 : List Nat := [0xe71a1491806011dd35ce9beef5ca92678a63adfbc0003b7ae66977700001613685247dc34f06cee80000292301148f4d9eaa387a80071a00a48d083de00c3b32f3cc71fd47a9678eb2a9d05bfd501dd134a656e09f7b4523, 0xeefb7fbe75def80010825fe34ff402c26e71a155392300c020760e719641791edfa6275e16e13ef3d1fbd77b3b615f87c7094a2b3be0000660140c806b45474ce77b001625944fe848543bd0000667f47b4d7ef200002c26, 0xe7109bbc0e719641791edfa630b4b16b7c27de66bf47ed5debbd9dbd73dde54150cf9df134a65d78dc1109b998dd6e9cf672987667e65caefd0fbe80054e0179c42620a01b91923a630b7bc8ec011a14738cbc27d1fbd77b, 0x7bc018040ec3d5a179c426ef1df4738cb20bc8f6ff7c0c2bca98a694cb1d8ce42d2c5adf098bbef335fa3dcdbc3dabbd77b3b7ae7bbca8d78540ae193eb682dfef7eda5de800067199df8002a700a48d083de00c02076685, 0x6e09f4ae3fd75064df370c069ac5daf3fc10ac380e499eedbf1d27e741014ae9047305740000800a48e8e69bd727e50825f0afbf6384a5159d4369ebeac282d94080bc9df400008e9a0179c426371df0002a7e3401491a10, 0x246841ef2694cbaf1b827d372571fecc675064fbfe59f01cffb3e08da5c062015d0008fe74f800000234deb9420f78028066abb4eb0cd3651d72f25e1e8e7deccf7f000023599e6e9a015204d9e3448d083de6d287d32ebc, 0x1afdfc006b600a48c03008ead09ad43a2ef400153f1a00a48d080060103b3bd74d3cc9d149753a6267216962ef87e68e6b9d372a3bea654fb5b9fe993ac6577ab5e4b8aca0ae800d72023a69b82bbaccf3005481367be71a, 0x1846fbc300000be10cb0062bf84c918082a0b3a80f77d2fe14006a7da9e10002a700a48c030081d8574b418334271ba9f7af054c75386cf07a14ae800956343c180000a48c0377f861b1eb94d7f03e0800033047e0400033, 0x751e27c5f8d881ac3baeafd5be2c0070ce87db358f8c561e340064900a48def5d5a66dbd6b635f18003b7dc1ee241bc546d177e2c006f28db1b4006f288de28004fcc1641bc480024ca8bc4000067bdbc38000408d11a000, 0x9bfa5fc725f36815fa84a58aa2b3c700000a01ab9008ace8651a4e1f0f716b3123c27a5fb54d2ef98cf8d2107bc9a532b70443d6fb79b9f1682dfef0c088a0238dbca6653289061b9bdd7bf4fcf1c003b7f887bc841b871a, 0xc2648c0478ed73627c7f90619de61801b59d716f2f49f1c0006101b03600061306f200028ee97861b1e6bf8f000014af996011e16b39b8f1c80ed478e001df002923f0d2a3c219600c57f09808c66842b3a03468867b44e1, 0x406c32b3a562a05740043bbe36c52b2560016a2f274df22000028084e9be4e8e9b3a200003008650d23c71d5cf1583c7000b43714edec7b0be38000052be65803008f09e3994348b8bdfe186c79afe1000005f086580315f, 0x37ce3f9a69d3b673e69572f2802319e9b2a1e5670ef62936166c3283cd792922fedec00019950469362b391bf2a00019efb0329e0d9d2bf2800019f34f2600061284f240015380500c0207615d32c57fc2426f1c747c8e9b, 0xd789e7cb80000a48c03008c6784fca78f3b7ae74df775d2543ca9b8b0aca2f2685a496a7b4f96000308198f660d2af4f1cff2800002f92d3a018cb6f6c27bd800033184e3f9a69ddf6064df6f6a3de3d836f60000cc61196, 0x200376ae34841ef5e9d7d0b905c40d62ea0c9f3f560e970e638c93db17ec107c49c202f9b00019d382700000cdd2ba5000308c179a0009ecece5c9c8533cc800d7276f8d25f4f215dfec55101e6000005f2648d0856e, 0xde66b4d6800baeea0b8a0ba2bb4bb3f9e00001802923df7a77c9ef6f25e53c7eb94200234dcabed5ddca84d82d06e3cb747b53a1769a5f3b7d6def2656e09a574f82373e6fce3554f775e99ba82e25328af9d001bcd71f9c, 0xd732ac0469beee540dc76a9b05a3b44dff2dd1ed4e85da68412fa694ca887adf996e1e085379af3b11fcf79ca7b7a75f1ad0690b905c40d634ce21f3f56053388ba5c70928d7be7838ed0ed05829b938d68000ce6bcd7800, 0x9f86e7b3cc6f3a00002808f27a7403123df7bdbc9794f1fddca81b8d37e5ba3da9d0a76f5ccabed5360b47689beba5083deda697d34a656e0887adf9935b2a0dcf9ba75e70d68007bc0174ef9300c48f7def6f25e53c79db, 0x85d103cee2ff322fca6410b97e86630b089fe6bd17a3bc5873ce7a4000f78fbafddb59e4ed7a3000f8a02fa2000841ef0a6373e7fd07a1001bca3c7a000019f799aef3e00004150d37ae5083de14c01491857da7d0e23861, 0xbd713af0e1cf3a06ee5de2f39e740015d54fbd803005247bef4ef93f25e53c7eb9f2e843cb7983b602255f6aeee5426c0ecd366e0b47689be99510f5bf10f79b826935aca11a2e9e8fe0b8d3fdd5aea39f88dbd7abe276b0, 0xefd44bd2fa7750cc387de1cb206e8af9d00002194005e8ef780362fb962ff2cc6de1fe9b9fdebc117640df9cbc5e9c000672e5e9800777d7276c2bed38aa187d28007bc841b800865001802923d72ba7a3a0b880ea39f88d, 0x882f8b68a70740e95fb2e7502003866d2773d9fd38007bc843d228000c0149195ddf7a77c9aa7dede4bca78fd73e5bcc1db0112afb57772a13607669b3705a3b44df4ca887adb704d3e5cd6b28468ba7a3f82f3bc3369767, 0x3b6867ba5f19b0543ce800d73627bdf94000a9c0295ddf7a77c9793dede5891aa4856ad5083de00c02076794f1e76f5ce9beef2aca876a371360b47689bfe5fcc265443d6fd2280f3a7dfd3834417ac621f3fe22a07d1e30, 0xc5de71114cb2ba003866d2d7cee7177a400001403281d6e577c900838ca9fc9e9d2c50b6b995037135fb54d840749342ef676a82fb7f3f881de4ce6fb246841ef0ec9506e7cd993f39823a1a5fa689a7ccf9900001bbc808, 0x6e09a78620b75080491b2811accc186bd89d708212502bb4ca630d450200002923420f78030081d8a9caeefbd3be4bc9ef6f04a04e342d2c5adfbccd7ed5e53cbca8373e76b995037136101d24ed1a166f95cf33b4b5f7a4, 0x42097d34e5cebc727af000010015e612371e9d28e69bd7201b5b162338a48f374d3f39790825fd78a0553ec2e8fe66d3a40eb9385408003cdace6cf990015a2f2ea154e0000300571ef335b19c011acd492747bc8412fa65, 0x416ea100eb106910def2502bbd78211352f5d9a43dcd425b6a73dba4c9c44ed1d4c607680070c416ea100eb159277c1a251b74c56dd000084b2650a510010ecbd17a000944bd4702f40035cccfcb201b5b8052465e3a8162, 0x90e84b6d4e72d5ea0e4bb4c60eac9b13600019d0afa8001972cb5baebc00033b4bb7400002b8f7988412fa69e1848def09749f972991c949e0000342d2c4015e612371f4735c9f9339d5ad3f5c9a6902e2a104be9a667f0c, 0xcb96585fa123b5d78006f29067680000600ae3de66b685a588918084e94735c9f9338a4bab5a7eb934ee2b28e9b978bc79948133f2ceb7ea0799ef2104be995b8269e1882dd40a64fa76a6f24fac6435daf5e0844d4bd766, 0x26c0038620b75080758fabc11875587aac71104f97ab00082dd4201069dc69efaa883b44f931cc71eac00315dcf8d7d5000751972cb0bf42514abf106f52003794528a400002a407bc8412fa656e09a667a0b75029ab1897, 0x2467e72f3de42097d32b7099f96534f0c416ea100eb114c0180474d3cc9d1496b4d6d470ce42d2c5adf5ce9b5025e3ab799ea169ee2a40eb8ca269936a5864faf15c76bea7b1ac9084ae4bd76690e84b6d7ab9ce4d7b3ee2, 0x2d077c0292354fda76106ceb34c750572d73aa400005cbc77c0469bd3fa827380000ae3de64cfcb3c3003008d524d8e3281eb1d5068136000020031c6342017c9f7a502003864cfcb3aa402b8f7984da91936000015c7bcc, 0x81996541e49cf3eb8dd7af7c20e3d87b1000499fd7b00008ff347af001bcdaf7ae000308b3fad00030819a021f735bd6000010ca2f5d82f560006116840679bb4219b52972b15e52a1ea400033263d780000800c718d0983, 0x50103141e49cf3eb8dd7af7c2e53d90fe4bfd6fd9800de6d67d90000103b3a9150cf1d4402b8feb3978aea0175082de76c42ec5c5083de14c48c036df9adeb3b27adeb5a7b5b1dbd7267216c5495158ccabd34fea0303d6e, 0x4165c5083def6948f42f38f6781db82654be103b9c70f6800003005246e3eb9531d6f97900ba84165c5083de01079b59cd9d42903d9e076e09952f8408e11384dfb4000805d420b79db1362805246841ef659ea06e4ae3d3, 0x71f97900ba82e248d083de00d5c974d31d6f2a3da1db4327e742f74d699f3b75e5e8f717daa65d78dc0dce077a6c8d36dc1f6800379a6d4da00379b236460012ff15f6a0000367800a48dc7d72a63adc04150eb397900ba8, 0x2b8f380003301046d083de6e023d32c4e0bfedc000331840140416840679a91f385fded90c806468066c2ab15d2d0da42a8b534c546b430000cc0421900c8d0f32032d0014887341e748ed415f691617db0000105433c005, 0x417627af5c5d7b9f3a3a19f5223599fab89d70910a50084ed5e74c6277ec40015d402ea105bce2e201491a100103b32f38fea3d4bace782a1ec7da6b9b13d7a8e685ee9dc065e7c432d0fa3fa9f6f81f2cf0f3ae7d6b7541, 0xbcbd1e8226dbaabc830ab9a831d8c98bbbc316fae7b100001b9180584dce004328edddef3e75c433387da00000c017861dfcbc4db42ccfcb3a81e6774496588ce7230105433c770247525c7c269cfaa5ef2104be995b8269, 0xf7600033ef3429ee8000672aa554000c2066970f28dd9a9ee400150e9b353b47b8001c3267e5900b979e638f26da16134e7d53ce1ef2104be995b8269416ea1009df246018046a0ee9dc2a4e782a1ad12599c85a58bd8fb4, 0x85a8412febcd52f7932b704d282dd420106910d5242b56ae6f5a7b9a089b6eaf635e41855cde1ed65ea3b10decc31ddac872abeea526da06dea02c638c60eafd77bb6d8fe7de639d20d8bb580047e007de000cb3eb9abfaf, 0xc73a41b17be00001802923a62589ef2104be995b826999e8045365cb2c2fce4a12a6531a6e9da3b3c1b171f7b55ef40000571e4da133cc00c48fd8eb95d35cb42e5ee1933f2cce7bcbd1ee28083b7ce2989629c3da87ef5c, 0x79848eb95312c5387b50fdeb9ade16a104bfaf174f0c99f9672f6859cfaa532a69416ea100834886a9215ab5736f7bb1af20c2ae6f097a89c64fb30c795121ee690d424ed76d155f512931c6307560dbd77bb6d8161fcfbc, 0xa4da137b13b7ae79c38f79848eb95312c5387b50fdeb90b50825fd78ba7864cfcb397b42ce7d5282dd42017bd797a3dc5ed7d90f3799f7abc95cfbebc3d4a8410ded60011fd08a100000400600a4da137b13b7ae79c38f, 0xd84d800033551b2e7380000af309b42642097c91fb1d73af0032e9ae476f864cfcb3979c7e859cfaa79c3de4cadc134a0b750804045312c53847ef6af71dad9408d6677175ec4eb85d1c2124f79d78a630f149e00004006, 0x11a6c02f77eade4e13791f1ddac001df00b9e353a4fd53b52f9426df20011fdf2be40000469b3b60173c27449e658afef9ac0ca35480000a48c03008d4fbed3a74c9ce1b3429ea34271bc1f7a49e00002936d0a93fa64e7, 0xf43737c6a6d9f982fc6036639eec2c6d1003ef20eaea0060011f80100200001801564004003a8cb97545fa6d8db703b8fb10000179c006c2709b4292301147b4bfb49c359d0cf830000179c6853be48fb5ea0a3c39fbd000, 0x32cf32e2b48bc97957f78c00001802f3884c0209b196e1933f2ca104bfbe7c377af2b84f19ef63d3df342bde4cadc134a0b7508075883488677c91aa4856ad7a8572f0be0cede9b9c3493c3f6aacd715947b1ec61862af66, 0xd3a0180415059d34a80f9ded5ec40078200a48c036b9d4fe07ca790ef3a7a16f92a63e340000584dce342f0c42097c9b6f999f9649180601065bc36f6c27de801950d736268f78f1cfc8d865c5f19d240180018401403008, 0x24602065ea1481e5b4f1b8e8fa6ed4f68343f000024f00a48c030082d060ce3281f05e3655d31ed5a766c7bf001ef402f93f1ba749180695735e16fbe001ec402f93f1ba74918060105891a4ab9b1dabde80000be4fc6f92, 0x19d702e000001404793d3a6e00376a9b080fc9328b53a150c8fd402ea10597606a5c5083de4beda43cfc1c0715608b70159f0aeb46ab7e3bce8780f84000339d03a000019c6a8d400056279badf08006f363bf0400005, 0xf8a00002f93d3a805d41717bc023b73359b180d01fc400001bdf0fd00be4fc6808d3bec7b54d843337d01968f7a6e091ae9f05e4900ba84165d81ad826516a742fc2d79afb692e0f863a3c07c200019c740e800019cf7fc3, 0xf8de03b7fc7000805d420b2ec0d7c6f8200a48c03008f01e67e3531956e8b4ef6a9b05a35f6d21d1f180020175082cbb03500a018041c685a588f569d9afdaa6c6d24063a35f7c6000014918060105a0d09c6ad0e8ba3de4, 0xf8e80d0cea3f20b80336039bf4f6f4c8b21fdd44d879773f223bfbaf93adfe555217ff1c0023fb0ff28006f32b1f24006f2927f20003a70cc19800005f27f034ef92f2dd1fc6a017505c5ef008ad10910cea39be43ddcfba, 0x15fa37e38007542f45e80047fbcf31e356b3f30002017505c5083de6e180db48834d31385dfcb001bcc33898130001083de6d3f1004005f27a74dc7c04f297c03123f1aba7c9796e8fe0900ba84165d81a97114df16b4424, 0x75082cbb0352e2841ef330f8980db8265f8f5baeb6be5c1f1c002104f2f79b4a5f00be4fc169df25e5900ba84165d8b88a6246018041b8f8fe680dd2cef335eff995ed4f4e6c0982d080fe58bf18380fe661217b13a3b8ac, 0x420884ae265bad4ad3cfcd00170abe7c1f8e000037be1fa017c9fb1f81e340469ded53610ccdf4066e3c9796e8e805d41717bdf099810ff8f44ad4b35f8400002e85011a77c9fb100defbb54d84065a3de9b8f25e5ba3a01, 0xf8d4afb7f8032af4cf3fc6000805d420b2ec0d76297101001802f99f8a7ab4eefbf27e4bcb747ad0867c6a349c3daad4f82420f7853123d7cb83e37c3f9a76be5a65bac9e47152b8466e5023d37dc79fe300000be4b7d923, 0xf27e4bcb747ad0866126a3f1b37d00ba82e2841ef36940780c037904689e52fa0b246ba7c17c721eee7e342dd6f5aefff50f4ddd45efcef8a0037946ef9c00004005df7a77c9f92f2dd1e126a3ad086501a01f1be0891bde, 0x6e0cd532da94bfa17e2ae00cd4f6f4ebe9175b84d879eeb1decfeb731ef4ea91e717ff299a800de663cc78007bc841b826514c76900ba84165c40292300d75be2f9a037d42ffd6b17be9bbafcef8a00004005f8a7ab7de9d, 0xf6201bdf76a9b0865019681fbd73de9b8f8048fc6ae9f25e5ba3a01420f78537c23b4cd6c157c651f06d4a5fd0a997e5b35000841ef0a63b5e34044d843337d01968370018029235d3d1d00ba84165d81a97166043ddcd12, 0xf7ddaa6c3de402ea0b89b8407e4ad4e8542122db4e03444dc10c9681fa48fc6ae94165d81aebef4eb82eb7804f27d6357c20000226c2194065a3c6a0175082cbb03500a48d08265d788875f6d2eb63a2458000100174ef93, 0xe8fe0900ba8420023e15a56509e631fc2000cd404005d3be4fd8806f7ddaa6c2194063f4dc7c0247e3574f92f2dd1fc120175082cbb0354216a742c8b4bff0bb7f97b851a83c9f58ab047c00acf8400002e9df27ec404006, 0xcc798c002017505c402e9df27ec404006f7ddaa6c3de66ba1501a10916da701a22772864b40fd371f03c9796e8fe37c120b2ec0d491ebef4eb83c015c3ebf0887fc4951f375bfa700001bdf75c00be4c91f8d5d3a77c9796, 0xf6201bdf76a9b080d083de66b22db4e034be5a07ef5c246ba7c17924165d81ac6af84b82f4daaeebf080056e7bc841b820175082cbb0a600a48c03750d6f4accabd3aa4263090c117a2ff46fcc89d98c5789e931f080023f, 0x43280cb40fdeb9ef4dc7c0247e3574f82f24805d420b2ec0d4b8a107bc29b42c8b4beda701fa7edf5bbcbfc23ebe0170066a7b7a64c7751361e7e43a58eff28c7eb717f54aa900000be4fc6fa7f2f5b900ba82e3a140469d, 0x4065a3c91b8aa54935bf96e8f6a594335f7a48fc6ae9f04805d420b2e2841ef48b6d380fe222211f709dcf974f3b4a31dc8f4ff3b833d3f422fc22577916000339acf4e0011fdc8b900019a80800ba77c9fb100defbb54d8, 0xcb3c3e319f5446884ebda6a40994caa5f0bef4e2af9713027ad57aff87ebb1c649f8508fe256b08998c22be5e8c8956cbeb66a00093746e8c00033aadf8800033ae5f8400033ef34dfe5c000060100174ef93f63efbb54d8, 0x3ae00379867de42fcd71c98f59140023fc8b548000052472a26ffb391600100ba84165db890352e2841ef0a654801403008d3be4bc9f96f05e37a3fb1f806e3defbeeb9daa6c1684068659ad52b534919479ad6f22fdbe07, 0x95137cae1d7000805d400500dce309f47cb3c3fc6eb7246023be6caea10b4b14d7ed5348a81715d3e09ef48b3ae0c087b30a2475c00005e70018b142d402ea10597606a5c5083de3ae88d10dc8772996a90d40bf5dde9e45, 0x85a0239c48b9afdabd980066a014047383af3610cc8b00001bc10052474c75b96285a020e320175082cbb0352e3e3574a107bda179c77cef134b09cd7d9439c65950e8fdaa6cc24406ca3dbe07cb3d43879d7b84cc28910f, 0x77287fe6800010cd403005247e0a989c63d5ad35bd2ca39a6fc6ae9402ea105976e240d4b8bdeb8b70ba39957a7e5eb740c8c7afbe2e595c18e3e37c2ab508cc27cd00019dadfc6001bcd39fc50000199a805247e0a98962, 0xf1aba7c120175082cbb0354d299431fcbb4ff3c003a70c618c0000866a01802923f054c4e31ead69ade961b8d674734d96285be3574a0175082cb8a107bc29a4bfc8f9aca03cde44be9975e370da45dcdce037a6cc383563, 0x6e09952f8a6c243045ee8df9998e270af13d2624c00000c01491f8d5d3e0900ba84165d81aa107bc299b4d524d3af0dcbd313018fe5da7fa4002e2de4651f440020175082cbb0352e218c5fdfffa0000041ead6601802923, 0x2c50b4041c6f1aba500ba84165d8b8fd09317ffae510faaf4cdc995edf70a72fc14395f2df9d0faa0010825f7bc01bcb8df9ca873ea10fb056ffe0fd50000cc611cffa7378a3fd400076ce7cdffa60011fce59ca001083de, 0x4397fcbbfd4ac7d7087d109160000433500c01491f82a6271a459ead69ade961b8a39a6fc6ae9f80805d4171420f78537d2c06dc132a5ffaa2624bbd30f2656e148b000841ef3704ca97c0292300ccd7c1531d6f4b0fcd1c, 0xf9eda7e848bb85723e5195438f4fea1e721eee6458007bc84100ba82e20219a8052474734d806f054c4e37cdf9eda701b7085bf412f9ead69ade9678d5d3f47a39b8d66798fc962f8082cbb3280f31c2088ac9176624c56e, 0x2fbb8fa80fda21848608bdd1bf3331c4e15e27a3f7cd00019d54ee300019f71ee100030b70ee000030b70498000085f53ea0000219a80600a48fc153138c7a8dc6b4a39a6cfceb72c50b7c6ae9f80805d4171420f7a967cd, 0x14c0190e7d4b0476887fba773f480048b00a0219af8200c48fc6ae9a39a6fe8f47a62718f51b8d66798fceb72c50b7e020175082cbb171420f78537cff9697db4e03fa09fee47ca7a69350e7d4b0443c099957735a0b4fba, 0xcf77fd888130000187ec2d773440949c925200100ba84165db893f17a6018b142d06a5c5083de14ca93ea1da21eee688170faa725d8638c924f7e14bc777f590313d00101a10423812987eb000de6863ea8007505c5083de, 0x247e3574a0b2edc481a9c9deb7fd26c0c3b19e55f36a8479ed889290000187ea0175082cbb7127e2f4cb8808d36841ef369c06017a396285a0d552013ad1b8e7e5e91d04f494caa21f5747621e49b9273cd6e3e0da8e4f31, 0xe8f4c4e31ea371ad3599e63f3adcb17c0402ea105976e240d4b8a107bc97db4e034fef4fe93f1f95c3de089e1371385644fd463f4098302535b926bd590378a9c6e3026001ef2017505c508369c069fde980837001a16805, 0xdc1b85ef7cd02699494ebc6e09f49eed2d7d80e0646343cb8041b30783734186e343eee65555df86fc4ec1d2c9204c00067a00f040023fdcc87800067dca4f40023fdc84a4007cd91601404335f0401891f8d5d34734dfd1, 0xe1420d0fdcd773c1a551297e2f97e1a4eabb92524129000a9215ab53b1924e9271abb01f842e625200245805010cd7c1006247e3574d1cd37f47a3d3138c7a8dc6b4d667e4b142d402ea105976e240d4b8a107acfaa14c98, 0xa39a6fe8f47a62718f51b83cdf0100ba82e2841ef1294beda50e079c071c208b70159660948007bc84132b70f1a01491ebc00ccd7c15312c50b4041c65d2805d420b2edc481a971a387aa45e9bd666e13efd1d7d80f6940c, 0x1ecc0980866be0803005247e3574d1cd37f4645d3138c7a8fc962402ea105976e240d4b8a107bc298949da9141e52fa65d78dc13eebec07033e18837e3734e96496de9fb1d129000023d98136500159af8200c48fc6ae9, 0xa62ba4e342d2c5adfd9d1c3f27aa45e9b3cdaccdc7d1e8e04d94129f9ff2d2fb690f3f0701fd08e10453f8ac7a76610e7d427b5bba824d1fb58c87d10c2430746fcc15e04c0020175082cbb0352e3af8b4fc37735f08793d, 0x7e36050d42cf5e2bd07000de68389e80074e12c25800402ea10597606a01491a104be17c3cc702520019a80524601804013ead09b37e9beb1790f5328690a4ae2813000cd500ba84165d8b8805246841ef006011e0bc6fc0, 0xca30b057a1e0000159a80802660fa69eae7001891f78e474c709a0175082d67426ef2543bbf7b25299425c7610639c6578d420aee7f0cb3ae86680f6a8baf79b86bc4d3d1cb169c2edc48b88a6ac843ddcd0398c4f4b49da, 0x19632b91f79eefe350cd31ef740709f6a2529a532ebc096aee3b45d9fd7b041a0e3eafc5275fabef40ce48bf7a635136fc80260000361340220d3496275082cbb171420f785307943cee6bb9c917ef4e4b8d449c00113a1a, 0x442940aef5bbc5cfc691f741de8b6d679f467e20124e00082c02f47e34841ef15d3ae34bd12fdc3978bce20e0008fe1a1d7000805d420b2edc481a971420f78530052460180433502660ca874d59c7abbc685e71098eb8e7, 0xf2cba7c17bfe34843adf3f41d4acc9c6ab7ebf7b67a2e229c107000d0be72f4a7f001c3105c2ef1a01491ebc4ca0234efb100defbb54d843280d27f92f2dd1fae1b8f7aba7c17bf027c69083dea49a7ad4f9ad2b7afd5dc2, 0x1001bdf76a1fbec74e9b8f25e0bdf8a69974ebb3a7bda53f3e4440ed8f540024647fc01e08005b48ff7bada001bca3d2e6000f7927813e19ac5586495858e38083488682fc6805247af00469df6201bdf76a9b0867ae792, 0x247af3dec872abd6fd0a1040693fc9796e8e6e2d4e859a5a5c09ed35b4e35ef3c1e04dc07ef5cf80ba7c171a14cb7deaf9af3c9ec4c52bf90ff7cdc34751c727676cecf3f1ea800de674e1a0007bc84132b70f1a01491ebc, 0xf7ddaa6c20349fe4bcb7473716a742a191fbd73deae9f05efc09f1a420f7a270bb90eb98aaf5b7abe72f4ebef3682e206b1a57dc5581adc9275c6961cf44bf4d6800f1a0174e808f6201bdf76a9b086534a65f7f1385dae6, 0x58483910d64bd76a4d6e85f3875e9ef712aae94ed76c17f4ccd680000bd1fc95a9d0befd27813246841ef1b9f3f4ae9e9d7f3875c003de42097d32b704d2017a3f926aa9ec41dd73ae003c6805247af132a69011a77d8806, 0x4ff4f5581adf3fdc71c6b774b1dfb60bbe229c125272838f9e023d93a8824b99da7d2884b980049e04f866b1417e3402923d7899534e9d011ec4037beed53610ccd2407e4bcb747f806e3def82f7e841ef0a6e87c0558649, 0xd785ce98f782c584c73ce1e8fdaa1267c65023599fabd7b13ae12210c38bfadcc62986b40078d00a48f5e2654d20234efb100defbb54d84066e3def92f7e93c09f1a420f78532a4856ad78603485c82f58c4349da17ce06a, 0xa630b75bf7a2a06b50700300001491b1a00c02342c26ee1de68f78f197c8f09f7b32dd1d941d741c00002808d0bdd2120e73ae00002806d7309ab977ce71a1754bde42097d32b704d333f8620b750804ed923011efd74fc0, 0xf05efd2781300a48d0800601080cf351aa51f3bce792a49a7b5befd8da97d34a65176f54004d29b086527000f7e01491806011d5bc9e6f3d5a6fa6a92d6df44ce1ad001c310825f26dbe667e5900a48c0300884c00fc1173, 0xcca1ea8000006604408800b93a53b148b000f57c680600a48d74f82f7e93c09a107bc298040fded529240d31a511b216962d6fd37be77df8146134a65c5cdc13ed12f902c05dc5d7aa0037946c8d800002e9df6336240800, 0x27c69083de14c023babd5957efa16962d6f4a2365019afd3759eb4ef89018d205da47e74defdc5df47d225fe8e9a532b704fb44a967c810687c587633725dc5ff4fac71c8c9c3391679c08f0f887401ea800d8dafc6042a, 0x8913a278b0cb9bf58d77bd3da5f09b281ce32fc9162e8f092bb950e9aaefbb4d29fd7b2b59f7f4cf56b25287fa9b5d470de9f10fb08c5057ebe0a21aaeaee08748b000ea8628c5001e9bc680600a48d74f82cb3c33dfa4f, 0x1c3004006ed5e37c17bf49e04c02923421b4b173b9eec93b4eb1aa63bf75ba5fa0722e8848b000841ef0a600a48c0369d43f4c4ed162a2000127813f3899534f0c01001bb50fdeb9e37c1659f7fc6802923420f785d8bf, 0xadf4e00023fa05408003de420dc0030fd00a02354f6be7057fdfe9d3d4a4ba6e9bd6c673e8f56d6facc09f1a481ae4edfb9247ac3697a4d7d8bbbb48ba31bf65d5103725a6c0d2cf009f7c46afd5b22c0070cda544b17518, 0x8870b9082656e09a402a40ad1c695242b56bddaccedacb3d8c2545d18fb9dabc41da2e70f93abc188b5603f383bcdb2322d00001491a10c1064c8698b3160006118b316000036b93b734c7e805480f7b80ab09d99250fac2, 0x6515a359a2ddfb4f6f4f9fe0332d1680000a57d05eb9247af39fbde420995b826900c588ce22d98d970e4a2d001ac62020b00a900041dbac2ca2b4006d7334c7ef5ca71574c5a2dbb68b4003de881ac561679c9282dd4034, 0x4d29975e37091682e205027508b7b394c2773f26fca8e02572ccf9b43fbf72e22d000014046a900ddaf9c15ff7fa74f5292e9ba6f5b19cfa3d5809eb72c5ae4edcd31fbdf534a65247af245d02880f79083703cc903a3d61, 0x17a3f0c42097c9b6f94ca9a505ba8402f78034d954e3f599fabb849431792b17f15960000d520234deb93b601491a107bc01bb5f382be9034efbf0267aba69e6525acf5b19c2c5adfe8d619a7d5ba3b28eb83f6b477d, 0x2c50b5083deb840c317f04dbc8776d2248825ab180eb76922c0070c42097c9b6f94ca82dd420111accfd5c4fb849409592b000f79082656e09a55242b56ae6f80ab06ab8e324b6f8598e9b9e39d1d679ac364cd9a3daeb64, 0x7508071700600a48e9896285a8412fa654d3ac55248b3274b07610d76a874bef76db45abd43b4c60eac9f36c7850d55922400082dd4201c5c841ef21fc5fb690e96a449105da6301d68740020b75080717005e8e01891d31, 0xa63af134ebd7bc995b874d416ea100eb13f258a8e69b3cdf47e02c06c93f2f4e2e98dad025472cb2b5fd79b885a8b41a4433bf0b95242b56a89161649f77b9f28441da24a02c3b20030779b319c8c621ffba04c44a00020b, 0x6d8f0a1aab200200267e59f5e8412fa654d282dd4201d620d2219df85ca9215ab57379273cfbbdcefe620d9ad2016000fbc83ad8903e39adadb0f93ab0020009b7bf01000e67a104be5ccf56b3e19be7c100600a48fc6ae9, 0x2474734d806f1aba7e8f47f806e35a6b33cd4c616a2d2c5af0fcbde4cadc32ca69416ea100eb106910d526bd580d916b84abd33f3d7c72c5d318959288ba31c00ac291664e5452c21aed50e97deedb68b57a87698c1d593e, 0x5490aecf380250ead754410b03af2ecb03948740020b750807589df566b6e0f1f200133f2ca104be82dd4201d6277d5242b56aac96c43525107acf2db2560011fe662500000280826dc310825fdf3e0801fbf99e5ccf574d, 0x2474734d806f1aba7e8f47d674c616a2dcb299534a0b750807589df5490ad5ab9b002ca2f2b645ae12af4cfcf5f04495c1d3e4fe50ee3986a891b1690002001b8b886c79391200042097dce005247af267e594ca9a41a443, 0xdede47c712b00000f862104be4db7cccf00a48c031adf045cc00d31d6e00400136f7e00f862104bfbe667a0b750804029230105ce8e1ead37d37e0001d469ffccf010020000280826dc310825fdf3e0801fbf99e5ccf574d, 0xc57f09ef62460228f78f1cfc8cfeb0cef2b3bc1d89b8be33a492b000015e66f62be65803008257e3b4da03618746b3a562a000c0070c3be840028084be4d80180132c57f7b12bf1da6d01df2ace5400080000a020cb15f, 0xd944acedeb9d37daf7e857ae5e1692768f2bd0e2ac711cf38430f87ed559ae2cfc08cca2c9dd1849e270593676a747b8d133e5469b826de0d32d0e80024daa8f900047f2d8e88000cec809b00000be1801e850d9099e6196, 0x85b35fb5613e8fde7be7bfef0328658e7f1aba742801e1882dd420142076f4df6bdfa15fdc7438e17966cddb9f8203d59064ca885daa560000078620b75080402923420f780300832cf33c315fded8cf09803d0b09bbe06c]
private def sub_c_0_5 : List Nat := [0xef6ca091d31c27d1fc6f78f728675b96219639f42f6a5d204f8d2107bcda5790614d29975e5eda83139b82bb17682e816a0b9b21dd4193e7f9670e5993a674c006f33e274e009d30000200321d00b09bc112349f4c4b1738, 0xb5c9422017749b5b96000000bec7df808e9a7ab9c777ef039f42f8224693e98f8d027c69083de14cf056d25fcb9c09c6a694cbaf0e4adf6e12be9ce594dba83e42bb2ba3515980001093fc1006eb8017d8fbfe9a7ab9c777, 0x7ccea03cbfd92e936f64fe1e2acc00005f63efc0474d3d5ce00378224693e98e13e8fe37bc7b9433ddc658e7d0a04f8d2107bc82e206a0751966ccb70098996270805ae001d504c098001083de14c0149193d3b47def6d41, 0xed49590777b2a0acce9cd2ef4b7d0c8c016f60608c5d4ca26f9872a1389580023fbecb7c001d301093fc1006eb8017d8fbfe9a7ab9c777ef6ca091d31d6e58bc6f78f7239f42aceed43f409f1a420f78532b3580b5f863b9, 0xf63ef7df69ef2dda8ede9bed7bf42bf47903492d4f438abadfd5cfc0c220238a694cbaf05f8c04439efad862e7e0d9d2a5600087402c26f1be0bbe738f7e93c00f0c06910cef92342001804778a6232c6542d2c5adfbccd7, 0x1fbdaba3c8149c80d0c839e87156f4cfc101bf7172652e7a7bbdb706c4ca2ebccb4c8629d01730003097f1be304683a29c460d50db100043befd27801e1882dd420106910c0292342001804685e7109bbe782f1aba52b792, 0x19e3a64e70d935350a5600087400f0c416ea1008052460180424ff7e958d6f822e7470f5531d37bf7a6c2dbd28b7a197300087527a5635be37c17bf003c3105ba8403ac41a005246841ef006011a77c97b1f7c6e3cb75c, 0xbb6203b8ebc7380000297371e8778620b750804008572471c00469bd73978efa107acfaa14c98dc1b8751ec2bcaca2e288071beaf5e5c2ee29430439c00019e62b8d0000234deb900ae3f2f006ac334d9475c54f69fa3b64, 0xd6ed93a1b9c2f1d5bccdc5d42901945e57f3773b8b9c00030819a3f24c19c8d6a6df4ed590211afcfe40000600a5cdc7a1d011a6fac523d6c58a1699c525c3105ba84020077ed3d0ae48e386b93f3979ce799481387ae5a7, 0x79c3525b00047f6de4580000a5cdc7e5e43a48cfcb9ca39a9d2b39c000014b9b8f43a48cfce5e011ae74da56eb0e7291f4d7380038620b75080400efd011a6f5c8052e6e3d0e9233f397803758a474f4f3292d6c67216962, 0xa5cdc7a1d246e73ba105e474c4b100838c32865e85ee109b9c65e003c3105ba8403ac4ef834420f7bdcce12a1a7c1cab4eb9dab5a7b48ab128eb8424cdd1c44e05a92dc2825d5cfe993cbb7174122f3c98a5fab0a635ae, 0xe474c4b17b43afd1c044b64339f3b565fd690b4ce1c6195a17b8426e7197800f0c416ea100eb13be841ef039e86ad22444a08499844e05a92dc2825d5b2d9fd32797868dc645d7e9b99e57e906585505dad692b931400006, 0xa715bb3e76acbf0b465201d620d221ded9fa3c6b6f113a98e31863b5604e8c5bb5a0a5a8e4bb43a80011fd05a0a0038620b750807589df7bc993b65bebb8bf773e49ada00033a6aa7000002a1d739dd0658062e6e3c91905, 0xd62841ef042b2d64db86123a8b0b24fb2561946ee26cdcf6f8ea0000112d90c805739ce00317371e87491f7420bc8e98962f6832cebf47e1882dd400133877f42e5e98ba809b57e27a10acb3deb27849083704cdb6b5a5c1, 0x416ea1009df7bdad3da1d7e8f317501361135fb8193d3a91d84dd965e4ae6f69d40012d800805739ce00317371e87491f7420bc8e98962197ed0ebf47339c31059dfd0b97a62ea026d5f89e808d697069c219cf997dd4201, 0x3c3105ba8403ac55242b56ae6def09757ab0b24e79f65945ae650d1f28f3fb746cb8e7476616f425c002a4856ad5cda106d4db251ca30000225b21900c014b9b8f43a48dce77420bc8e9896233871865f38d0b97800f0c, 0x14dd1f942694cadc33fd997104f4fbe7b3b42fdba000e1882dd42017bce71790084320180297371e87491905e474c4b119c38c32f9c65e002840bd476136af7a3d9927a7de43d6465a9a5328bb6ca002bf59627aaf400173, 0xf107268298b0005abd43b4c618ec9d13a0015b8030052e6e3d0e92320bc8e98c2d33832b8620b750807589df7bced7d118b5faac32498b0005cf8639c4cc82dd42017bcbc80421900c015c7a1d24641791d312c432c00a10, 0x15b804006ed50b75593af107268293a000f7b8620b750804041501945cfa90f1738bcb2cf4d43201802b8f43a48c82f23a6258a1699c197ce000a106ca999ba5c1afcaf69c13d6e0132b76dab269945645ded462f5593a, 0x197ce0008348868405313ddb5665b804c4cb1db940b315964e2ef6a1e14e39d76f76b414f40bfe23f21400f0001b69ef20b750804788062c50b4ce1df85c8415213a76be8886afdac79e5131f87d0efa0e4021e0986018f0, 0xa6258a1699c1979781a44342029a8293ae227a36d1f7b75592e8b2d27400002c26e70841ef0a650079fe44f317e4e80070c41662c9b3a8402f79ce2f201054065173ea5967a6a1900c015c7a1d24641791d312c50b4ce1c6, 0x1bca44226001c30ef80600a5cdc7a1d246e73ba105e474c6168083a85416fa0b750805ef2f296c58b42f70cbc0041a443420298fbdba5819ec601f8001c31dabde416ea1008ca2e7d4878b9c5e401802b8f43a48c82f23, 0x6c725da0f2cf38c17e8cf80bc45322c0000e710ef7496c753861df00ba14b9e5e010543505ed1e082cc5936cb3d350c80671e48c82f23a62718650cbee109b9c3a8a714a3b8f6fd78ed49d75ced47e2cc84c44d13c5613a, 0x3ee7e0ed75c0cb4173d8c03f0001d50650ca002b76abf10f7b8620b75080478b9c5e5964041504320180297371e87491905e474c4b142d33832865c26e71ac41a4433be8436d5992d4dc02626544cdd0565938bbdaa6e505, 0x20bc8e9896238d09b9c20b2755b8fc3b5e7e41bb54dc2740000400600a5cdc7a1d246e73ba105e474c4e31d4e9bc3105cb63bfa172f150d417b4c593aadddc6940f026cea100bde5e432ba916285a0d221a1014daafc42c0, 0x43a48fba105e474c4b11c6197ce000a0b75080758834886f7af698b26c3c09d2662f51da4389bb327dcbeab0c71927e32fdd231045f09c5e793878000738877ba4b63a9c30ef805d0a5cf2f0082a1a82f68f0316019c7923, 0xe5170b0f9f74d2995283ce1e33cdb822198ced4e4f6f12e000030052e6e3d0e923739dd082f23a6267342e5ee1877c041d42a1a832c8971e0ca2e2de0e8e25c0070c3be015ce6852e7978041d42a1a832cf4d96c8640338f, 0xc107ddb873f79c3c76d4f5cfeed5210f0000015ce426e71a14b9b8fcbc87400f0c416ea1009df420021eb3ea853263706e1246f780377420bc8e989c63385884bd89ebde52e2f5c619d1ef01500739f2f2c70432e37d5842, 0x80032ee366b04e80000800a5cf2f00671e874918973b7ae52b39c84d5ca989c6d37ce0b14e11fbee3b575c85bc3105ba84020042bc554cc10974e853be841eb3ea853263706e17bcca2e2d61e50e37d5f434cbaf2e15e1, 0x4ccf79b867f6e39e7a876aeb90b77eeb106829ba1ab4bcdebc0243f1e3318c51b9740e4e378d30080010817300ae7213097d73c3105ba84020042bf383b7154212667bcdc33fb71cf2a9215ab54d30b1c436b2740132837c, 0x3be841ef0f0bca22702f506e0013dcd6fea54229273f21a4ecf361c9ea7dc02000421c30040052e79780338f43a48c4b9dbd72959ce426ae54c4e369be7058a708fdf7077f42a0b75080400857d6f128785e51138162a842, 0x750807588045859e4b9b9c00b0984beb900215f9c1db8aa998212106e0dc73f804001c3105ba84020044b857d720180297371e87491e5e3b6959ce426ae54c75bf382c53847ec4a01071b4dfb8ed5d7216c55084ba77ee85, 0xb7912a2a8ac1a6003a64e70d825c00006e46017c9123d6fe1a9880400001491806011c30efa0b75080400a1d2e7979c7b9cd0bce2130973b7ae74d8578aa95ab953138c58b5bce11fbee2250044cb81456001000f7b8620b, 0xa47e64c580075080400c4000a48d08006011ae753d89ebde374f38f56c32f91e7ca628d10cb433390b6b0f47ebacb6c1973000804bb0351e00032cccf00a48c0300832cf33c315f0064afb586c84c76f5cf953d3387c3d85, 0x1095a70f5ced4750fc05794a7500000600a48d74d72002ea1f365999e0234f770ef632fc96b489f12994424137d1c9b5d5b835fa1a1f8000014035727508072cccf246020448acbcb12194057ef675000005011ce12069d, 0x3a832ba60fdd3d2ac2beb78911c8561d400062c0292300c020ea162469d6a55cd9ed47500000600a48d74801750f9b2cccf010750ed9d54324f74f0cbf259f28e76e3afd1c9b57e3a8001d4201420f79b4e5999e01491806, 0x75000620005246840030083a8684e3281f7f794b9b8f56dda6b95315ec750003a840396667801880014918083a85e3c9c2631748d0ea740805eb378573a800002808eade4fc75e4ace80d0e8007508072cccf00a48c03173, 0x1e0751fea107bcda72cccf01015f4f792d694e298d1c38d0b4b120ef68102f2c76b9bd1c4ddc5e55c55f374fbab0cc08c4317c2739821d00196667805246021d42013a9e18af8032561b2131dbd7215cf4c4a8aa2b0ea000, 0x7bc97db48408e0b024a89b181cab9809c5ec00033ef24d4a164b2c0001bca28a66001bcc9292500034c0292300c876240ac4adadfb84ab94a3f50e8008902b1280ca8e4958004488942b1280001a6018029235d35c800c40, 0x6d396667be6e9feebe4c33f9519008af6886bd80003318419f7926a00c0154201920aa3698c2d0105a1019e6a47ce3bc8f63883751a3de4202997b2656e160649c5b5001869caf60000cc61067de49a80328d00aa100ca10, 0x7fa34d083de6d3966678052460180421dd73627af781f1ba7b3e38f0805e865723d694e0b4343a631dae6f94e8e6704dde0e5545492a665ec04a218be139cc0ea00000ae3dfed380031002046c010864032342d03c1083de, 0x805e84d87943abdb9c3432d071a2e531ebd5c8ea0008ed13b59b43000023ac52389dacd7b00000a48c03178ead0994098ba467e75b2b143a00069897cb333c00c4000a48c781d484c6b7378402f415cea000003100781d4, 0x1071a8e6b4195dc18d001cb2f79081d44cadc303f1a4d333c5377bb8bd73a3de5edded28ad8124b16e524dcdc418478d41c3f7ae1ebfd7cd4e3e4fc8a723517b00012f966678018800149180601034cea71a2a804f03b8f, 0x866d9408c4379bafc6041c04e1e9cc64e4347b5b8db8d22a74fc00000c25c95805247a7bc9723a62588041c6195dc18d67cb0286670f5c6caff4449f83f0001083de14ca004c3650000184b92b00a48f4f792e474c4b119c, 0x6501e75e5e57cc7e179061a831d8bb8bb8b721ee6f5cf744f69c5aebc3d6dfebce21a43400005e8e0072cccf0f3d3df3008651624030970ae4ac91e9ef25c8e98962339ad18d71a7bc841b8440baa7e3b54e1432af49b3fd, 0xcb2f79081d44cadc303f1a21a25c5300524601804589651046b95e58e325fb488938cff69227d3f000000e597bc840ea2656e181f8d26912f33e20005246018040576344af4f770f25c8f5a51ca62718ce42d2c48397b589, 0xa48e08ca55eca7400001cb2f79081d44cadc303f1a21a25e678a600a48c030083f0bd8edeb9dfb5ca38c9738c670b16b7a4922a2b4723cdacd3ef5c1fb366b73fd480ea044ab17cd794cb1f7446ccf0e75be7e7e000001, 0xee3670c8aeb87dd11e1ceb7cfc038000664991f8082d080cf37684320140ca1039faed2f8578af1545638d0000cc0380700001c030054509706e9c6e7148cf30de9b201c000052460180447193471830803a46dd00010d, 0x338ff69c2805ecca2f2dd5e8e01c003de42075132b7012e01491dc55ec65b5cd28a73af3cfaf60000188689700a48cea269194a745bc712c40072cbde420995b860799e29804089bcaca0d0f6e690ccd7b78ccf876f5cefd, 0xcb333c00a107bc2980292300c020ea10d4cadc303f1a3f1e4b91eb48e325c03b7438c671d43fda70a017b328f83796e0f4700e00000be621b965ef2103a8995b8607e349a44b8a600a48c03008194a745bc7192edd0039c6, 0x90e768201f74cb7b55dbea000020032ce2a0ace6bbd6001782e2f47738003cd0e7a48dd0001dbd73ee57b00012fd929222dee07e000097cb333c00c4000a48c04007f3439f2f047a3d1c82b81332c57f199b8a4801c00097, 0x93525d32ebc6e0aede75ed8525d878559e25e7e94538818879dc90f1a958f041f5e10fc4301f6859927d921e000841ef0a627a5a4ed3f143c87800001420f78530f17724f4fb9da85200004150003101083de14c805f313d, 0x1001ca8183e9a019671f85edc8c02f926e825c91d31a46670b1738738f5ac4a1e43c00004007307d35ba15000cb38fc0caed135002897f25c8d7b123a62671ce523e705880265999e006202107bc299f57c17501e7dac11, 0x2c569db275cb791580380012f9666780188001491a1000c02003e9bcbe80d8631a257a78738cb195e4b91e7ca39e528ef7b2a1350b13d67d5ed532abbea37b57ac291e001c0000601001cc1950e9ab38fc2f643c4ac03800, 0xda6e35c68000105433c005d0a00f51ea1cbce3fccf58a46f38000082a19e002e85007a8f50f935026b72f69ff3348d0f000cb333c0292300c0204b8072f1d5bc9c26007470fca8135bae74dd23cbdee0f3292d6c874ce42d, 0xf8136369203c5dafb42f7484839e1480000a48d8d006d2f84fab19685bdffae794011da87ea107bc867cecd81ce5415dbd67d4002f64fe1e2f58000082a00174280379deff5198b43c01b50f99a47efbb54d8cf004f2cccf, 0x7ade9926d497bb6b8c70f1c71926547c4f8c6ecbcc2a7b70898f2fbca65e40071aee5003b082b1be79cf68e677b144003a8f82ff5d2f7587e0000292363401b4be13e8fd58cb00838ddffae77b651e53b5265d78faa69150, 0x4068668d1bbea0f772cee331d86e12649444dd742cdfb5b8ea8e0f14f56b8bc8000ce5c923d1a37600220775e9e01491b1a00da5f09f5632d0b4041c6effd73bdf6df29c6bb50fd420a91ef4d249d7c7cef4df63a1473d28, 0x1071bbff5cef7db594794ed43f6b5979c5d376522664067990cfa6ed134ba8150cb3b8c5661b89f15c4da7a001103baf4f7cc01491b1a00da5f09f47eac658041c6effd73bdf6d651e538d76a1faf79d29792a1f026c1b8, 0x38ddffae794ed51453d265d78faa69150da58b8bcf67ad7d6fdd179000f980292363401b4be13e8fd58cb42d011dffae77b651e513d77627a5e6695e82a1a17ba7c084839d3d00088001491b1a00da5f09f47eac658b142d, 0xedbe53b50fd9b0864ebe2eda55bba81790f3156088ac3ae00004006effd73bdb2800a48d8d697c2665ba3f56f8075fb54d8406842204294be71b8d5e9d7d0feb71793ae003a7be688001491b1a00da5f09f5632c58a16808, 0xf7fd34f5738eefded94123a63adcb17781cfa156776a1fbe3409f1a420f78532d7e18ee6bbbe617e9a53d25f0f31c2088aca92f59269778de74c0023fb689e8002108810a52f805246c6803697c27d58cb00838ddffae77b, 0x4cb2284dc7789c2b0eb80088001491b1a00da5f09f5632c58a16f7feb9defb6f94e34023b50fd420f7a14a5f3ae540e9cd2be2867ce93dd0b37473d6bc5cf5a1f979adc5de545411e25e4002b33a602127f8200dd7002fb1, 0xde432cccf00310091bce027e08ebf9a1ce06f71847bd31cb7eb1aa39defde879ad7c70eb80000a01f4280379deff3c01343c020a86a3d4396667801420f7853006f3262e91f92f7befbb54d8432e35b1179773455b8222, 0x1403007d43a8f42f9000675d59a4f35be356b9db45b3500d80700000c0292300d50ef8c2d5ae00091e5e71e7e66a6b9d4f4715980000e01491808cf05410f1d7d3797d01e9f635360eb80000e87804150cf001742803, 0x370ca3b517971aee501ba3dc7455b82654ac26e3bc4e158b5c005e9ad7dd9d1800066e8dc680000ba14019d7cf004c04150cb333c00c40d37bf5c6de9dc6b5c00005d0a00c03790d47a8559a4f35be356b9db45b3500d9d7, 0x94a3287e9788e52af5ba9d00001c02e5e5ae751348b779825c91f70cdf4794e8ca53a000ebad7d3ef396b8003ae87804150cf00174280300de4351e5999e00620123420f7bc6813f7fe096bb62a874718d77b85a58bc97be, 0x4cbaf05db705771daf68613ee5f7d3528a70ff786c43ec2279f542c87e1055ec1a1051440070cf890a61543f00019d92c290018c1d5af37d400002bcccbcb5c4b807cb333c00923420f78031d44d29945bb70c0ea775c857, 0x841ef369003d3caa00843396667c40a70ff602b2d57b7561ffc5c711900000853a60d6b897e9bd90a8005cbce3c037235ecf3091d31338e72c4fb9cb333c008797cc4f7a7a012a886594162a4709b9c007880841ef269, 0x1367df9517dac7192367a67bb22221f612e8cb61981c8294e4b849577192487451001bccd8c950010ec0e01c001d3df32012a8af6ea9740230ccba0002a9d3e207a67baf9900f0d87f10f1c0112e9068ba00017c27398488, 0x84c32b918045ed4c4ce39cb131462525616e9a54e800010a74c1ad712fd37b215000b979c7806e46bd9e6123a62671ce589f728659416219548f9c2ce00f96667801880841ef0792a8805f374f27b145b484056d1daf6f52, 0x997ca8bed6391119221c6cec25d3d32f865af773cc330385c08741477007000008cbe80c029235ae25f4df70a3d9f0c18ca00e9a532d819300022525616e9a62880000ae3de665e5ae25c0392300c0214e9832a1d3691f64, 0xaf90ff1c2484d97e4870005ae25c03e5999e00620005246841ef006011979e638f53ba6f2fa03619a7fb831acdf47865723cf94c7ca77b307d356719c2c5ee5944510f255100be6e9e4f64c369080ada3b751bdaf584d9f7, 0xd5dab14e80024daa12400000c01491d312c5a14042cee9bc6b37f0c421e9a947757fa9eb86c43ec243932abbbd8fabe242a79068867ba12e80038d7757fbc3621f0ce9f0147380600a48d74a10100cb62444e13c26e6315e, 0xc0234de5f406c318d66fa3d36240f8ff1be0873950e9ab3a8e162c27407dcc51ef674cbc87927bd3eb5cdd21c5d29476f4915b9eea9d5f13197bdedb5c9357b8000031000317092aef71c7c4854f201390a1d6e957c000, 0x98c26e3b44f1584380001c5ae34fdf89700310002923010e963952408fd34ea3a5000b5c6989700a48c030081cfe4b919d48e14c4a80ac338bda08b9c74a00000c40038b5c4b8d3027c6b587bf420f79b4807cb333c02923, 0x9570b4b14d721c0017b8018800716b8971a604f8d6b0f7e841ef369cb333c0292300c0202bb1acdf47bc6f821cfe4974d313a947216962c26543a6fb8ef335dce2193a65e43c93de9f5ae6e90e2e94a3b7a48adcf754eaf8, 0x21c0000e2d712f96667805246018040d3026438656c21fa5e36469e957a6c2beb774a34c0001c5ae34fdf89701043bb4f9aee0013641dbd37ee0ea10e0000716b8971a604f2cccf00a48c030085eee942b90e6359bfaf76a, 0xa024340010e7bc84069a656e001d348b700310022498038b5c4be5999e0149180894a8b42b95002781ccb15f00639f19f7ca4874c000071a69a45b81c5ae25f2cccf00a48c03008195b087e9783d3b234f4ab02615f5bc72, 0xb785cb806a6959c0a1e0d3001dbd2456ef00a740e00000a48f2cccf00eb5c4b81c1a69a45b90e21bdc3c34a502615c0380021c01c00c401a69a4224984ca0716b89700a48c030083a64af37d1ef7fe3473d818a2437b5150, 0x34059eb4424c36864b4203d26b8ec553dbd3ab8b96acd5043800033184064e7aa8a3950d42306b46434000c2de60cc33a4624c8ff861be032710c11a02ce42d9456884986d0c968406c187d86a5c7352f25438234f6f4910, 0x24c9191f9db00c0140c9be3892aca3c138579d9ef1a02cfc6a0beb07fba9b544ac879c0b800578af1205658ad5dab0e98001840cc0411b342014df1822ce5079a4d93cc80e9197200030b79a3f0ce49b8d417e19ac1fe982, 0xa6f80c806388020c11a02cfbff8d417e18f99fe8d321a438d091b6905ca558f61ae51ea1cd9d9676f4da343a7b4b5f2dd1d47528ad8ad2634c006f30cfbc91fb7014c884f3a142d320ee4cc617eda72c1d400008461033, 0x71fcd3bcd433b673e690d3000308029be010608d01671a6e3c87328ad05a0f3203a4634c000c2066014df0193f2018e20d0010608d016721b58a55e782205cb9ad31d36a4ad410e000084198c2de68fc33bde8270af3b370, 0x47e0180416700a064df1c41a63cce7cab28e76f9c4d22a0608a4cd94685a33c0d7dfe74d74bde8270af3b370341c6a0bf0c7ccff6895150c3a4e2ad8a0ae750870001840cc029be032018e20081a660d67150e9ae8a91e9d, 0x469b4ac290e2585c8752213ce850b49bbfa760e41d6b1e21132c43c4f3c0a95f002ee15e2bc48d29b2796414105f305c5fcc0ccd0870001840cd1fa4639e76cd0167b0f62a7143ce05c002bc578e22dcb90000420cc61067, 0x1a6bf8031a050843b4910bedbb436590e000084616f30ce0cf7923f48c0154238f1a6bf879f387bd04e15e7614c6f80c806388020c11a02cfbff8d417e18f99fe9db39fa6f4acab9a4ba4e98d728e5273c1509b3090b41e6, 0xd4cd2e749720000ccedfd3b06430a4800066308df16734060b6e1c41e635ca390ed963cc000330334c695a7821c0001981995729c998f30000cc6100600a7100c9be1a63cd7f10eee073e558d728f4c7658d300030819805, 0x30819ed639e608d01671e7a1f4269970e5c87d8dddafa593e1e6e9b70eb43322e4000198c2de649833a3f39e3cf4ce9bd09a1cdf1db304680b3f0c7cd350a87534405a3e9949218ca2b2424c36b297f6935c793f5f03b, 0x17f75e24e93b7993f29700879c097b80006675868fd35c600061033389b58e79db2ce680c16dc1ba51e1bd62cdb29c860d1b86b5c001d4550aa0002a8dd1bbd54000ddbbb9540003a87500039add5baf761d4001ba3749d3, 0xa77870c741300019f796f3ca529e41c782b08625a3b8280860003696df959eb000de89bd44a9f92c9bc004118922ddd28000cedc01de528de15dd100047e19f4986ac9f046de652cb8da57c00006619d1fa46cda73d4c387, 0x43bc833ef33a6aa37865c16594b27809389bff8d417e18f99feec9e590503c6567ad8fb2da1810d04e5a1b18dd11a9dc7b48e7c4dfd5d7ba420b83b836200033ef33586c5ee9b1001bcb798b294fc689acab8c26fc753dd, 0x551bc3863e67fabdd7c61b18ce8b27ba5b7994b2e0b24de560d8c4379ba535f827726e60b81580008ff960ab0f1958d88007542ac5580047e30b796f301271327ba5dffc6a0bf0c7cc6c621e94a0120e3c1582b00006123f, 0x2a14afa98d744129ca490cac85632583b8df6f329700879c086b8000663091f867de5bff8d4171a65c804ed630476cb39cf5af353369a0db871171d2b51a028a87534405274ab061af29c865646503b89b968525b1e181d3, 0xceb24d621891800033fa6860002104be99534805f0c48c036b7a62021a476e7bc2ec5fc4ecb820c6bdc96669eee11580003081986747e918b39a030434f6e6ffe3505ced9cfdac5c8e980a012aa0e26f05af35171e6d, 0x9c6029468001840ccd02f81f63774b413000308c1167d96bde6a2f8000308c11a02cfd02e91becdfa7003699b2eca10cd685ee000198c2304683a2967bc15887d9d5d0c9195da7b015a64df2fe3883cc86a8d000867a9a7b, 0x66bdcc11a02ce42fa068687137c860d1ac946fa72f700030819c383e90e0000c2066608d0745cf1a18b39752a109194332b4760c6ea7b2ea0006167834002b4c9be389db4bada32ea00061033340a3485af88263ec6e8f3, 0x16e4c4000c247e608d074537c6fc049c4d2ec1aa344b16f1900023f1840ccd0167c476287da19ea7118000671840cd1fef055074cd01675fc3ef10f53658866c1c3c000808354591f63f35c0fc000bdc03005edabdc000c2, 0x15a64df2fe3883cc868d30000cf790671848fc6b8d3304683a2effe3505d46e78d0c59cba8fb48c0ef6e24ca363b87e459576bdf863e68789efa9cdfb065a098b32c3631920c461591922747bcde6b0049c4d2ec1aa344b, 0xf790825f4cadc134ce7009e6802f86011ae7d69db9a85434df532d062fccf64ed3a57db79600dadc91cabbcad23b723400e0072e512299e0110a18b07eac878d31f6000198c21ae34cd06ffe3505d46e782ea3ed7b931, 0xe1e35c004e7011ae7cd7ad3b7350a87532d0013b4e95d37797db005f0de67b2782317e58ac2104be99403348edc01c00c40027c6b5801c469addef0a60c220fd20d7667ead109f7f0178bc410dd5babc6b80024c8ff0890d, 0xda5e5803348468841ef370a25d9fc022143160fd590f1a634c004e7009e6802f86011ae7d69db9a85434df532d062fccf64ed3a57db796f05797b700700310009f1ad6007003234d6e8412fa652b03ec6bc4e90eb9846955, 0x94a34d32dbbf30200ddd2bb85c3cdc9772b935a1ebe6e9fee8f3c33ad7a5041044f982e3d7e8df64cd3248d3000017c34e70080235cf9af5a76e6a150ea65a34df99ec804cc5f69d2bed803801881c6b5801c1afe96f2f6e, 0xd73a6e6a150ea7e64b4764027c6b5801c1a7a1769ebe99fe7002000d73eb4039db00310002f869ce0100479a9a8543a9968d37e67b2013e35ac00e18b00c8d35bf69246841ef695bcbedbb7348f05e5a988d70afbf638c48, 0xe9e35e19811886f375f8b3c098005f0bd001d3f4a433828320416021ae001d50c81900038d001880841ef012887dcb5f8b3674f233de7917c3c8dd5561a600002806009dc1b100400139c02005f0de6bd6807003100041db, 0x17a2022444e1362f40000600a48c95d432c40068e38f66bef8bcbb9880020e331aed536101ebeeec841ef0a644476803b70aa499616ba3f4de0bbdb28f25e5ba3f1a371e34ce5d64f3dd6965aef9c6e4bb89b17b58e240d3, 0xea1e766c3b9d6080f5f79c17b32cdc9699514b3c07881a5ab7578bd0004ac02e8524675f3c51c71ecd400c400105400380443de37a8006f2150ce331af7ddaa6c203d7de72679797730b7c979df2da85083de6e088932cdf, 0x8911daa0f621765de21c87e1bdd9fede637635c0079f2d34a252780efde2357ead1a6000658e7cbe80e6c8be0004ac0200700310002923420f7803008d43a17c81d743d50f3c15038d0b58d51cf24e3fdf335f1bda8bcf1a, 0x6340066a4e1d3fd73b55151ae8049488b6469a62bdc10f29b5e9db539235c0000800c0149192b17a25f37b1a00947bc9723a6258a70f6aeb839c65cd4002ee403f5085a71a8e440420f7b8d6b01a7319b4f63aa418579269, 0x3399bd8d001880f7a67e0727bc68af2f29b95fbe0f4fbabe5dfec05e1a41be29ed8878e324bbd0230fc9c41a2fb8e95c0f20000185e89725601491804a3de4b91d3133839c040cb2c5473da424e8f71403f50d690b50766f, 0x252ea045b23e249a63f57e7e27243cfd5a0f97324f630704360d7d65f43c80012621a4340070ce35b176244305243400005e8e006203dee34bcaeaba8646ff6bf775eed7707d80001001bb565f12e0149192ba390b507162, 0x72654fa13b226200100bd36469b6e08fb000020030052462f402097a3c39c658d7433367b565f002ee495f92e474c4ce162a39ed212747b8a01fa86b485a7198d440420f78532a4373e7cb4ca8a834a07926d1f6804bb0f0, 0x4d31da2d8bb2a600002f4700dc8fc9007420f787d9384db4e5b4d520c29a63b45b1764e00071a002ee402f4700e48d083de00c022e073a647d3e199310234e5b4f630c21e224138001d3e2044379bafe1143a04ef21d8b98, 0xa39ed212747b8a01fa86b438d9bd8d00177235d0ccd9cbfda87913899f81c9ef1aafdf07a7953a725621993102235c0074fe3510386d04887e5fb081180bf171c429855c6c18ba12b00021d83106200003a107bcda6a9061, 0x25601491804a3de4b91d31339d1ee2807ea0020e34407fb0cfcb811a5170221bcdd7f08a1d41c04ee61c99ede8463a046381c66bd8f3249764e0000e7c0e3ec7900000c2f44b92b00a48c0251ef25c8e9899c1ce02065962, 0x433ee89df802bc0038d00617a25c958052460128f792e474c4ce747b8a4e1d47c17fb707cb95e000017a380700848fa800617a25c95d1ef25c8e98962338020e331a002f989c5042b10d2bf138000007a7be6e340185e897, 0xa3de4b91d313389b49c5c06464e0000d700c2f44b92b00a48c0251ef25c8e9899c1ce02065962a39ed212747b8a01fa86b438d9bd8d001880841ef15ea72da6a90615e454d34c488ed507ae76a0f22ecbbdae9b2f9a4395d, 0x2bc97e67938a73d8c30af28906b0a9a19ed53649c0000031000380400a48fa821017b504bbf1a00c25c95d1ef25c8e9896285a670658e7cdec69ef4d49c3d72d7762887784aef0d21fa50d600000bd1c030bd12e4ac91804, 0x3a5924d60008ed16c5d95e000841ef1b900c4ac02923a62673a3dc5a38299009291169a63f1c90f36d4a98001ae0185e89725601491804a3de4b91d3133839c040cb2c5473da424e8f7145f6b438d9bd8d007002841ef0f2, 0x856ad508649cf2d5ce92715f3932c940743cc51110000664850f00040200620176e24ea0782103589360621ecf2af97cc23358001008018805db892a4978a097d40643c0000316285a67000c40421822b1f753eb031f89d8]
private def sub_c_0_6 : List Nat := [0xc75fb62a012edc49d4006e46841ef0a600a48d5242b56b031112795f2c45f57c2ccb27d415dc41e9b9252727cf20a05d2f044088003a90440880064ec58d6141000003100bb2a443df597d27900080400c402edc48782a4, 0x1ce02065962a39ed212747b8a01fa80bed6871b37b1a003101083de1ae4e0dcf9f951506940f14025d878129c0e22d9190fd8a9a532a6d8955f8e49530f3973ae7639c25785b1ac04438bbac23bb8fabe1022000006200f0, 0xd88bc0bb607a8387c4f195f5f98e9ca9e0c96909c00047f88c6b800010014918bd00825e8f6b4257e4a8e006e474c616a0e38d9bc00c40420f78113704ca97c204488ec26c1100000c2f44b92b00a48c0251ef25c8e9899c, 0x44360c7b1530000cf796f30cef79080a600c3d831c5890643d0a3b91ec0000280612e4ac91d1ef25c8e9899cb13717a3f94eb839dce008d6947216a0e2c471b37b1a00e006202107bc97db48402e71c22d8d7ee618f8d154, 0x19e689d09380012bf2e1c91ae000030bd12e4ac0292300947bc9723a62588ce0cb1ce01c00a107bc0205f022b13d7bca5c59b3d1d0cfa92709a532953e3435dd4333f56f9b0f9f70440000421900e006202104023c1d470f, 0x25601491e6f00de4b91d3138c0062004b6868415d950f72867a69623394718d3dee3418478bb93ee35c9e97df4d4a3babfde1b10fb0ba87d44e21ff5ced55fa6e97427000000c40e1a018b100838d370befa6f894a1e442a, 0xa7276536fc82bc00100bde420995b800612e01491f92e474c4b142d338020e30018804f7e0879afd57441fa6a5054e9cd594da54c00201003100bb712751dd6062107bc298029233725a637bf13da86b8442c0c054c00008, 0x2a0e7003d89ea1ee7379c60031013284b6869a5082bbbdb3f89c0f05ea54e67a012c50b5ef0a62bc20c5857e89fdaa6e4aaa0e2fce49da7a676536fc82e600267bde420995b826900c588041c6e46017c90a6cb82fce49da, 0xb1201fa82699fc4e0782f54025db893a8cde71825b43f73d34b142da38c69ef15399e5cfdd3f1fab92513d6321e35c5844fed541c5f9c97a6d94f6c0c2a60000212b17a0149189763547bc951c01008ba6806e474c4ce0e7, 0xc75925b99f644b8e60d3eb32a13d06492b3c654003bc7e0fbddd91d32a0026780800c71b91805f24841ef0a6cb82fce4d394da353e41730009940292317a0104bd1e1ce02011150003101082bbbda01895f92e474c4ce39c, 0x4caaeef6806257e4b91d31338e72c4807ea09a67f1381e058a16a017bc54ddc90fac67d477976e24ea3379c6096d0db87b9e9a32d8d4cf2e620c58195afd13e5576a9b83bc003f1010864038015490ad5ab9bec62c05b20d, 0x751c497a95377243eb19f57e23bfe0879c1112bd3528eeb03062d593731bc6a1d8e11924307b2858314000018805d803a107bc2980292318a9b7d7bd3f646e724c6f3b0314000052462f402097a3c39c040222a000620210, 0x420ee5f37b59ae5e49c00000a48c4bd1e1ce00620210a837b4bb8ef00001c020052462f44b80625747bc9723a6267073808044541ce589ea1d34b142d38d47337801880841ef0a64d2995b804b576d0ef6cfe270804bb0f0, 0x2fa26fd3528eeaff596abdbaa56011000010543dca1900c4ac02923f25c8e9896285a670e351ccdec6800c40acd35fbcd6bed45e66e9742e6002c480188001491a10751ed5fed6bf4ddd694153001624029232579bd8d001, 0x18a00004022d3601bdfa2ded606d6718b17a0000200700310002923420f78030082562f44bb1acdf47873f92e47472989c63390b4b10222a1d35ce589651d43dca1918a97db4929e343bc9c1f727a54cb984056d1223b563, 0x276353addd14476e8a980000e01002923045ae7a8001880842544fe2ee4e00000524601a1842da624ac0000548001bad2f612e0234d80188048e3805799e84a43844176898b41e63f03bc0000188001491a104be15c2017a, 0xeff58698b2838c7e3dc1e6bcad93a3c260c24e0a9d2c2ee6e6b7cc64464efad8bd0000201169b3b7ae402e5ef70f79082656e09000375a71e01c02123ea000792ba82a731a8a969425d6ebf73f2a600134eb93b6841ef0a6, 0x3729a5328448e215c77f80f16531fed331be4e0002107bc29910fba3b43bc0002200a2f5e615fed62f4000225ec25f8d00700801491eb9ea00234d9db003101083de00c2f72f38f18b35134a65eb4901b80ef25734fc3f6a, 0x9503507893bf01ee8b4a23afc768222694beda42befdf8312a9de18ba3dc5b86122e7a534688a2700038d772e585cc0000800a65803022d7200e13572dede1ee2b28ed5a6fbe7682a1c6803804247d40ed801880841ef1b4, 0x578484568d32a00019e142f2001ef2106e1c6803801880ff4b99e726374445612d1a5d00000800a65803022d7200e13572dec76fcace1f0f71594150ed5362b375cd378cfbe768c2601c02123ea0006202107bc2989c52b, 0x32c018116b900709ab96f63b7387c3dc5acc023b5613e3401c02123ea0006202107bc29bdd1694475f8ed0444d297db49b40afbf7e0d12a5712ba7974e1bdc62197932be5e02a83f8b924ba000003103b0bde420dc003dd1, 0x881c6b5800700801491822d73d434d9db420f785300632dbd801e33c2709bbe572f2bda1ba4e1f0fdaab35c56510909c174f01e20bc995a566d134844e27f227e7752700000280384dbd9087841a4654006afd5a5e400005, 0xe35ac003923d73d43c40d232a3480029dd56654000972e9f0000c40e35ac10817932a3492695d1a4003df897011a6f5c9db00e014918065d35c8dc5316e984fa3de5651c3ee15eb32a00002c2635a5d00000817a5404b801, 0x89ed0c580d20000205e95012fc680380400a48c116b9ea1a6ced801880841ef006271efcba2e9f806e292374f2492c95962c27d1ef28d2f01ee911d6bf57e99fed28eea3480000501008b4d804f7e25cba1b8a49e4800c40, 0x4fbf20ec0004ca01c0200524608b5cf503b6841ef1b92d34b3ada7df11abf569380000205e95012e01c0200524608b5cf50d36006202107bc018697382bfa74d6f58da748eb96be4bf33f59f764d299769370c5d44a880bb, 0x7bc841b8007009d42d3f47bca767b3e2eeb74f511fa6f565f792977a58764005153b2764000bf17689a278b0cb931b7ef9fa7a764000083cc018111dbd73387b54dd00b5c93280700848fa82107bc298ed223eb7e20bcf7e, 0x271e64f30063b7ae491d72a6258a70f6a7bc84132b704d3456632123b07645d86144c4e0000083cc0146965e7982f4a8022d36e3fac98b12e31534a650031038d6b000c48f5cd72a62588ec0bb44c76e70f6a9bbad3ae2e9, 0xea00062021000d4b2d2daa2ee64cbebfdeea7d80000700801491822d73d40ed801880841ef0a6425eebbb4cfeb615fb393b9492a22a7a62ee7def31f50000062071ad6025c110d218a0172f3cc0102f4a869b71fd64c5eb4, 0x176185131d800008862a690031038d6b000b979e6008d3662c0312371fae6b95312c47605fe5cdfa15cf3265176898edce1ed5377cceb4eb8ba5083de14dd9fada238a83c4fb7252a7eafa3aa72a60000380400a48c116b9, 0x65054c0000800c0146965e7982f4a8022d36e3fac98b3b7ae44b923ae54c4b14e1ed5d70958c5f324e0fa9533b04e0000083cc0184b8051a4f3091b8f045ae6b95312c59785e950d37d64c58c54ca9a400c40e35ac0ec1d9, 0xa6258a70f6a271da26c807009d4000c40e35ac069d23eb8ba462a654d24ad083de0c2bca383430ae2ee678ef90fd8fc0776f105e4ddddbbcdcfcbb9739504eca9f4764676098f621de0011fd863b00000469b3b601ef2f0f, 0x881c6b5800700848f5cf503b6298032e9ae54c4b14e1eb9da89c768ec834c77d3998c767dd2233ce5790c3fd0ae3c46a46fb4a64c77800f01e206f9793b2000028d2cbc0205e95000cf301169b71fd64c59dbd7225c91d72, 0xb4fd73ccf5ad667990ebde420dc0c580700848f5cf503b6004537ba4476eabf1da9bc2ed1344f2704d4585152700038d65cdfbf069edd1ee279dfe938000f790802212e34862a656e00172f3cc0102f4a869b71fd64c5801, 0x71fd64c5a6900e01091eb9ea076c00c40a2bd8d919d917715a43f62887dc898f0d373c96961f500089a278b03b2001ef2106e008b5c9db008004531da9bc2ec9aa2689f4545815e00001804022d3601613523525d5b5b19c, 0x35f8e74760e7b42b58da5e41cfc1f6a454280037948941c003794534180038d6b93b601c00c40420f7853456dc521fe4057955c1a67f60ec7a53b11f600001804005cbc543ccf5a045a6cf332854fad359bde420995b83cc, 0x88001c0200524608b5cf501a5979e600817a5434db8feb262c030ef84d48fccf5aeadad8ce57eee25cf8d3fde9f33f59c4f3cc899ef1f712e31534a65270875942a7420dc15242b56ae6c45011f5f053d9606bf98e1b9a27, 0xeb23be13523525d5b5b19cb4fd732f150f33d68f321d650a9f59bde42025c62a656e062d34f1a00e01091eb9ea00062057e2bc7dcfa9359505dcdc95d3ec2ee27a0c3b38ba5553d42910de6ebf83823348dfe6e257800001, 0x99f4570ed3d0aff049af9fee31cba7cde950ff4b99f72ee767b088a023ebe0a7b2c0d7f31c37344e6bf073da63697a193f07da8249c0007bc841b800188110de6ebf83823348dfe6e27640000601008b4d8051a4e3de60bd, 0xe4a2fe965d12ee044ec9f71e3378af0000102f4a80051a5979e638f045a6fac89718a9a5328ef27001a13523525d5b5b19cb4fd73ccf5a3cc875942a7d69acdef2106e1c6803804247ae7a81db0031015242b56a57909776, 0x2fa764fb97d0004e003008045a6c028d271ef305ef591df09a91a92eadad8ce5a7eb9978a8799eb47990eb2854fad359bde42025c62a656e09a78d00700848f5cf503b600620212eed33e8ae1da7a15fe0f718e45ea2b173, 0xa34b2f3cc0102f4a8022d36e3fac98b00c3be13523f33d6bab6b633857abf13852569fae1e643aca153eb412e31532a69e3401c02123d73d40ed801880841ef4cf0afbf7e0c722f515a9e8bff4ddc6e8973e4a04696177, 0x848f5cf503b7100719d90cb15a43857ec54ca1601108306871800e9fc6ae8e5c023bf619d3dee276400001e9e0235980652401220443ee4f375ff0d8450ea0e0277fba51cc3936ca7b7a10bb81038e27aa011945871800, 0x2a034b2f3cc71e317aca693163bfab42643b48d941e6f33ad953f5a3384e0af57e2fac8c71f9f3934f72e6fd17a00000f4f00b979e60082a008b4db8feb262c03523f33d6b5b19cafca4ad3f5c3ccca1538c54ca9a78d007, 0x2bc0004b8061de4e077800003101d4173e34ff44bbde00c021918e3c92ce877de5650d209c15d00170ae1f2327000000c40420f792695dbc43c477800de6c9c71800307ee06900012e01c0200524608b5cf50011a6c030bd, 0x2e6049dc9227266a38d3fd12e01d083de00d795941a1edcd207790f675927d77aff6497d3295e2fb36787cdf442764002104be9a4029237bc01bad240b0a65bab330f81971c78bfa64d94be80001008b4d80400dc8d49524, 0xa647410a135277d6d0a00000e01002923045ae7a8001880841ef0a69511a0bbb3ac10850000018805d305bd53ec0000374900bd1c4b8223b6021941a12bd7174eb8fdedef6c29f5000020111dbd73a6c6900117af9a203a8, 0x2d07190e9f6502e3eb95312ba001e615face8740000804476f5ce9b1a425c00c4000a5790a3ccded82ee07754280010825f010088edeb9d363489139335001c02005247d4000c407bc018c59f671e4ae98dc02c5e5fbad7e, 0x3b2578fb7c1bb9703ba9f600001ba4805e8f7174eb8fdedef6c29f60000149180601071940d31ae47640000804476f5ce9b1a4006200bd7ccea0b9f1a7fa049dc89700e01002923ea0018ae9d9e8fd25a908b94a15cfaa14, 0x650d207790f67592632fb22ba0000380400a48c116b9ea00234d9db00310003747e927d4fb3cc2be00d0ee33ef88d0ddd85c17f04fa80000bd1c4b9f6d3be4bc9b8ff2c7d8001f500dd2402f4712e0201169bd7276c00c40, 0xe01002923045ae7a8008d360062000612e2f4ae81bcbc8b4a81f56e9acfbe003f486b45e80000a020b41a1f7e6590e9f50000045ebe6773101d4173245c69fe81201008b4deb93b6841ef0a600c348aeccf0afbf4fade5, 0xd3634bcceb400c48dc79d92bd4c4ce20175001c027507bd795945ca8c770a9617d3725f4000bd01008b4d805d0a75de7003cf004cae80000e01002923045ae7a8008d36006200bdd0a75de70032a1eff5f6d3f3933c5e800, 0xe013a82104bf33d34a652fbd1d9188bb815fa52fc37e26b6061d2c71f090f4230ac613b1be1cb8724d68002ba25c5e80700801491822d73d41083de4fbe5e963d33726b4002104be9940400517a5744b813cbc088edeb9, 0x4cb170201f5000018ae89700a48c5e81371e08b5c9d92bd4c4b119c003100781dbb8b69ede75c2f5158200634d275c0000804476f5ce9b00a2f4ae897027978696b400c48dc79d92bd4c4b119c31680400c402edc49d40f0, 0xa62588c5a01751d5ba3ce1bcbd71945ab8c7e5cfb000010088edeb9d360145e95d12e04f2f0d271e76691eb4d66798c58018803c362a0175001c02123ea0841ef1ad3afd5ba3de565118c71423f858e3d97aff5d81db808f, 0xe0c556521f50001581c41a3ae0000315d12e014918bd026e3c116b93b257a9899c4020234dd233ea7dae29d765133cbee1d6465f4000bd00e01002923045ae7a815d12e04dc79d9011a6e9ef9f7a676f2f0d2a47ad00315e, 0xfa643ddccc62d23d80000800c0145e95d12e04f2f0223b7ae74d8d271e764c59232bd4c4b117d84d387b519c40200620176e2401c02750420f7ae2b2825379534a656e181c45b2394b702bf5bc3afd8f2e0d7392531e9f5b, 0x4ca9a40297d84c2f5008018803c0116b92ba25c09b8f3b3978041dbd36348faf47bcbedd9400631648caf5312c5387b519c75001c0275042032f3d1534423d87b0001840cc0421900c8d0b4005676440cb3deb06cc07b5a2, 0x26e3cece5e01076f4d8d23ebd1ef2fb7650018c59232bd4c4b14e1ed467362ba800e013a82107bc9947b7648c7728715c2a5908d981b93ecf4e6375b1be3d80023f3ec7d80070cd8a811cc8fe958389f71e72d2f4cfb000, 0xe013a82107bc5f6134e1eb87d7a3de5651edf038f64be1015b2f08e17884f7aff5d8e10a46381832d4f1537a65a4dcbb995043c7b0008803c3628e2847f0af37a6eeb1b10a00000a5f6130bd402006200f0045ae4ae897, 0x2462f409b8f045ae4ec95ea62670041dbd379786920100e013a8001420f7b5a799424ee7833d33732a29610f359870be80000c5744b8052462f409b8f045ae4ec95ea6258b2f0083b7a6c6918b25680400c402edc49d40f0, 0x2ba25c5ea0100e01002923045ae7a8008d3676c00c40420f7803013cbce3c6912b3b2578c5d313385887b2f6ac334cfc328eb9da8f35e56c9d1e131294cadc30388b647296e057e0f26b6ee17df4d2907b00000c5744b805, 0x7daf19c262bde5670f87b8a0112f85fb79154018002ba0201169b00a3d9e61962bf8cc01f7c6e9daca815e12fbd8031dbd7309bcace1f0f715945e5acc0129261317a01c91f50003101083de4d299422370f423c802000, 0xbca54e383436508704f09bb8b18fe97d4ac7ebf03c3d21feba963b9c71925404bcf755a7bafc4847f08025abb101901100024cea105976e245c5fd05300800000c404200140300804476f5c8bd1e05744b8f632cf30afef6, 0xc60653e25bf854c787b0001663033d8bd001e9bbad6e12e0010825f00a01801ea3195d33616c82f0020f49231fb2acb169e3b73874ea40e71a6f5b9c6a49acfa6c2dae4ba403801880a91ef2012ec3c009ba8e25978202b6, 0xd85b20029783d248c7ecab38da7b4da104bfade9274d3b658a16cd39c3ce062ed37bcda74e8578e115bb7801881ac1241959cbbf6b95e9a7a25ed586517b10f64bdd0255b803d574fb4b174fd110090387973e619edb5679, 0x85b34eb92e900e006202107bc97db4822e343142befdd61f4769c708ad4f6f4f6f4915baab88012e655b827d2e76ae72d12a581945ec43025b25f33dd1ece233fb6acf2652d31f71e3f5011000045c6804006007a8c6574c, 0x5d2f7ac15e23ee2f400008007a8c029232f032ba61e9d3da6c036c2d903f655eb738d493a68077fb18f8d3280277972f00700001403003d4632ba66c2d905e0041e92463f655962d3c76e70e9d481ce34deb738d49359f4d, 0xe98020029e9d4632b616c82f048c116bc003103d30061fb2acb169e3b73852069bd6e71a9274d85a841ef17717a64ca9a232ab5a45e80001000f51ec200a48cbc0cae987a74f69b00db207ecabd6e71a9274dbcaca0ed962, 0xf659271d27e18a001ef210044995b8003e98020029e9d4632b616c82f048f5e26900c3f655962d3c76e70a40e71a6f5b9c6a49accf374d85b34c008074fb4b0dcd5598c15f7eed38ad4f72f0bb17a54ebd3e0e0a31400003, 0x7d30040053d3a8c656c2d905e091ebc00c3f655962d3c76e70e9de71a6f5b9c6a49acfa6c2d9a75c97480188029862ba8e1a55100be6e9f10c2befdda6878bd53dcbde7ef28bd98cca199d2c88f714778d480a0ac4142c, 0x7d30040053d3a8c656c2d905e091ebc4d20187ecab2c5a78edce1d3a9039c69bd6e71a926b3e9a29862ccfcb835f828bf3923be294a4dc55569965e2aa3c46a5e52a7699998c5000006206d22e83bc003de42008932b70, 0x1ae0038674f7cde3403005246ba7c1659f7e93c09f1a420f7853008957efa16962d6f4066b950e70c68f569bd67ad35f6d39498bb8e25f4d2995b851243fd8ced0bb17f13858472071d8a0d5c9022350003de42008932b70, 0x88635d99de5cbdb4f5f4cfe38353d3771abc35000006007a8c6574cd85b20029780107a4918fd95658b4f1db9c2f7862801750f990fc40e1b10c116bce71a6f5b9c6a49d3616cd35d3609945e5cbdb4f5f4cfe38352be771, 0xe9f6960c57bcdc35e1623b7385207383cdd3616cd300215f7eed38e45ea9ee5e1602f6bd0bd00000fa600800a7a7518cad85b20bc123045af1328061fb2acb169e3b73879c69bd6e71a921e6e9b0b669801880841d470d, 0x2f048c116bc4200187ecabd6fa7b4d9c6a489946a0074fb4b0bb8c52c476e70e9de71acfa6c2dae4ba5ef7d1d7cf57d2330e3887eb48d700000c65005247d30036a3d85b20bc0083d23f655eb7d3da6ce3524420089328d4, 0xa48fa6006d47b0b641780107a47ecabd6fa7b4d9c6a48840112651a801d3ed2c18baf1349623b73874ea40e9b5c9748017bc29a678d7cbd794a9b282b9715983e63cf6eae48c500000620003e98020029e9d4632b616c8, 0x26ea362e5e00e388a9c233ec00400003e98020029e9d4632b616c82f048c116bc4ca0187ecab2c5a78edce1e71a6f5b9c6a49acfa6c2d5d2006202107bc35003a7da585dc5e8c527169ab1b283ef797d265e17a000018ca, 0x19b7a0647f5bda7cd562026000009050074ac02807dbe020000331a201c0015b3ad4ac02800499d3a958030000200300524600620003d4632b6174c1fa5e0f4ec8957a78e3162d6e76f4dd249c3d3520022d782f5008f0, 0x9a968b5c90c000005100f6000004778f10000cc860ef000005261d600e21268f90d736886b8000cfbc06a000e95a0f40b801a200010e3218a00010e3717a000110bd044000108bd17a000ea6ef17a0001102200008774822, 0x47f6c0af00024634495e8016454eb73fde35540ae1c05cc574006f335457000067ca454c000d1257a0059285a717349c000e944adc012b001ba34163f6fed831e12b0008ff279290000ec3da0b21e001d387b0f600350f90, 0xc9ee09adb78c6c5d00010519432c73e47e819b491813ac4bd805009e924306bdedb851cc879292ba4e03f15e2a8574003aa0fc1f800013c8fd0336923014024828cb1cf58ba48d71944317b129cb24e0ae95e750550ae800, 0x257a005907f8861703efb213c62e4d285adcff78d6c4818a31e995c380b98c98000438f8c580047f9583e80007a1f42e41a0b80035f87f0bd0703f8000690ba2183f0bd070be8000ba1f900977000ea82e85d0008fc33e4b, 0xc3a7d7bb4c28a4494fa8003547d4fa80024634495e80164027a06472b8b98b09c0773dbceceb924b688f575c3ea003794453d40011fce03b2000d51ad3a800100be63f66b4001aa7cc6b00070c35400000b32328000918d1, 0x8e643c949746b45dca9e752fa64cfaba82ba0000412318a41736af6e8191c658e7ac5d26d11fd17a32a6a75eac2b3a6c8f6ae004c6bdc28e643c948221a84e0aa3fd6796149b2012ba5dca9b5a3283c58675c1a26b0ea22b, 0x4435068f1268510cbb6820cadab38e7517485000585b8a7710800047f92cfc0003ea5c4fb8008807d400021e9064c000cb1ce02323e6d2462f4654d4ebc317a0562e924157b5a23fb585674d91ed5c0098d7b840886a15d, 0x83489400153256884110d4326da8e9e756f79c89436b445ec9b3e38446d751100047f99d11800c9bebc5c2220000871ea210007e0c5e82f99ec8e98b8f5e87c001d3550351bc6591a2da5b56753a6000d5607438001d41f7, 0x1bca3da4f00048d138f0d8a4ad108221a991d781ab408be6466756b0e3be322335600091a271e1b14110d41a28b52525e513e5dd0db349a6acd5800de51ad26800e1908e04a5e494000d542345a00010e3f44e00032045, 0x17a32a6a75e18bd02b174920abdad11fdac2b3a6c8f6ae004c6bdc21e2c30860d10443505969a326ea0fb8443f1f2ae403b8b222d082142e6870bb21f4448973189ef64d9b15b6bce4de8d5d502b866926a4fa7031b469ab, 0xae004c6bdc21e2430110d41a26ad009540ca8401a20bd4110d9e089b8b1654290f2bc7e0bea253560005f8c0ce289400154ac2110d66b03f0ad90832d7fbf28f3995a6c920b4a10001616ef1d4420000a98cb1cf91f36923, 0x1191fa066d24604e6a5625ec0885e8c51a3d786a749b4435cfedc2ac23c5674d91ed5c0ae9ab6d24a4fc04416e8422c8080007d41f210000574658e701191f3692317a32a6a75e18bd02b174920abdad11fdac2b3a6c8f6, 0x1ce328658082ba9966b2804fa9e4d5905b85683a4af618b9b546a9d00002082f925034c5468000026cd408000029f9400000663b93f00000201d3e800003b713c800003d3932800002648d580000256cae80020a328658e7, 0x26e000009b756a00000f69dbaaa00020b750804ef8e719432c0415d4cb3594027d4f26ac829293f0d68449366896fee15388225782baf653d9b3e33822e8a906a022496a052580004390d5200006910e170580750714f000, 0x56b62505ba8403ac4ef834550414edaf6d3634a6cdbcdfaaf51a4578ad766b188908d817a85ce369dc57ac7049f2add028818c3597cccb5f4000fa98a5f2000faa645ea000fa84608c000faf4357a0000093757000019937, 0x4bf697c82fa6187f6f6d632a0c526cc4a8e222423549c0b73ac69b45eb1c255ba05104d06b2f976b32d20a4b0007d41cb14001d01468c51ce328658082ba9966b2804fa6ad3cf49b4be41258221a897c68b691651a85eab8, 0x666000d51312620014628980accc001aae9ecc8000cb1cec90d608b64e000d55766480011fcb15f400125a0b750807589df06839c650cb01057532cd65009f53caa8356417a058951a0885e8c51a23515aab8e931a859369, 0x1ce328658082ba9966b2804f3d01468c5e929f4d5c6a956416988bd571694fed6359d3650ccd404435068a4b550da52f934b7912a388445f539593fbaf8e804aa065666cd0000221a8347dd169f8eccae73331ac87fb9131, 0x55097cda5bcede7457d3a566a0014ed8919639c6574051a2f40415d4cb3595c0c53569e7a4a804fb694fed6359d3650ccd4044350688b28d492d54105a632ad9a1293f0d694284474b5b9735bcf3e54e5d1356680014ed89, 0x9a8c30110d41a22ca35328496aa19a3352527e1ad04474a4e2de56e2a67025d3526c916db28f07fb8b9d41366787530eb34001c68aa3d3955c1adfb65001bca303640000059d135e95a0f40b806a400019933674002c4f40, 0x51a317a48ca9aca013eda53fb58fc80221a83445924b550414a9b734be110949386b55b8af71aa986dbcfae6700000fc2694bedcc0029db1232c738cae80a345e8082ba9966b2b818a6ad3cf495009f6d29fdac6b3a6ca19, 0xf4ddc73bdd9e38f3800589e80414949f850ae94af0792a8e70003806680213295d35632c73a7953bd01468c5e9232a6b2804fb694fed638d492ec49052527e1d28440f24e0aa15e71c0019a0084ca574d58cb1ce9e54ef40, 0x89ea206b09b996a20000e719432c0415d4cb3594ed895009e7a028d18bd253e9ab8d52ac110d4668e0082d317384d05eab8b4a7f6b1ace9b2864688b24971c57307979c550d63fd271e00aaa2b90ef5400001751c33a7192, 0x6d24d1ea8449caa203cfc7895ee993a88000a77a028d17a39c658ca01057532cd6570314d5a79e92a013eda53fb58d674d94331aac4cab0443519a38020b4c5ce134496f54224e51a2da55aaa8402550d60652d2ccee7411, 0x880200029de80a36c480855032bb7d6e3a24e19980071ca77a028d04435004288368a2000380668a77a028d17a39c658ca01057532cd6570314d5a79e92a013eda53fb58d674d94331a8110d41a292ec4aa820b4c655b9c, 0x3627a00fd95001d3f46a666000009d53b7627a04a81de01d3f19153a00000a4c51a0000095b325d3ab1a88001a1f420bf496000650cb1ce020ae9ab4ca9e66b27d500a77a0589496a3462f498d5694fed63511dbd7d333, 0x2b546c1000000202ac4e991e7d02540cad9b4b1260ec85600000aca7f400000cde9c2ce9f5000e80a34fc3730776f237bde0002fc32b73403f05ea800ede35011380cfae39ce00047f2b1c7000002ce9c00000030e19a000, 0x802e5729390d30e7725b87d8d40221ec9ebe0adee87831d95b2237572a00379461734003794963e600000b90d3054db81f870f97094e5900e02ac4e99ae43cfa00b2143af3e479f38f6065d1392b4001cd020040000101f3, 0x156274c8f300eba6b95a5f2150690af6f2432a354ab18d6fcad448b9a7cfb3063e190065d18ff3ee56b76bc4df004006f20ce9bd37800b13d022469872054db81f818c4e62739a38f2aab739553f00400021066e55ca800, 0x416ea100c3d3bec610441d7d2b62228000660521e80012fd827df06878001d40834178284bc380015bbb8a0b7fa25caa4fb954e74000674d49a80039dc9793ce3a6aa5a9a800001721a60a9b703f0e1f2e129cb3d0215a7e, 0x9570b4d48f3ae5697c806c0413850dd6359548465390d30318a9b702527e32cb87cb900535538adde7e5d13989d604509da914555cec382a8805fec3c069e8a1e9047304e40020b7508061e9df88b0796c41d7d081a1e800, 0x6b4a3525936416f785b8638223c2de1732a79712f8b22e99b1350c0887d88d8ec973af74c598e49af580023f7ace740007a181d9460000b13d1dc03ea7f59f79c46c272ca1867914d40000080ad33627a02e985601d3f46a, 0xb4a646dff90738a15eb43817ae006067d4ad6f060000d30e41eab5aadc54db9e5c4be2dc318b22e9047367661803c221f620241f455a4d72a2ed378c00006a9cab9500032c73b288030921c0000039ba00800e81625ce3d5, 0xe8134e543d617ae021e4e118000000a1b878000650cb1ceae0a80f69b2f58000017aaf5400033d14f54000013e8e54000013ac9bc00008496588ce42d511adeb776f20a328658e7ac6a36e1740b12a75999d19bf3519a538, 0xc71663797613d98fd78b88a6000650cb9bf2a323c52000a20828ca4dee5410561cdb2a15d447000415eaf92b8b118000f120a2f615bd5f2571622800002cb1ea80001092cb119c85aa235b90519430137b957ab70a35020, 0x58082e309f82e82dc31c591e05dcb9953cea1fe21ec90b8f743e89ef6462e381998c200105b5a1ce328658f19aca348290f4bf166378b7137f290e195e35ac230800497e40738ca1963c66b28d43041494d4921e97f8d1df, 0x33858a16a8818111478eb7adc414650cb1cf118110d488f3590c401b4514baf4d943358736c5350b71630c5300039c650cb1e311e6b40132892fc80bebcbad1468221a834459288adc92082f5e9b2866b0e6d57514dad33c, 0x20a328658e788b14e230c527058a16eb725311e6b21821f68a2c75c88a000d58f120a32865f40b132a17baf84305407b7538a6002c4fadf34be26a1db5f0000040ca496588ce42dd6ea20600f18a7d02c4ca81800000424b, 0x88a670058c532914deac64ed31a0a4af61ec543a9c45000004a4949001e489190519432c73c65b4335b42c018491a000001d0d19400792246414654a8d7368742c61a83190000015df1840002101602c001ab1e2302b7008, 0x20a328658e7247e4a32cd64caa36325a032d1868e47b00032865eb9430bd8aee6d9511e00010519432c73f6955004f5b80b18be4bc346b8cb4726b5838c2a341046e001da4650cb292bd87b150ea71ac0000819432c789ab, 0x1840cc0c86c2d060cd09b7df94b06f25c1bb3646e80041676f42d23b5857d700f0d61bf4cac7e902000ec47b4bf1f80023fb091ec000088dd1e23dc7e17b1b8000088dc4163d8c533970ad128d109e423f00000221042000, 0xd91c04f645ab3a4f3435e70d90a4400024dbcc33ef247eea2d30bf0d8f4edce9368fbeae11ae392a4e3d5c61651e80003324c8fc33809032299b4dc6d76c58dcbd3904003e9819a3c971424d6a39d38cb4a8b4242d42000]
private def sub_c_0_7 : List Nat := [0x663083392647fa1343b877505c404da66760643652ca4780e416528f4b97536a8d77cc826eab8460011fef304219dd420b2ec0d762971c061b35f4881642dae36601c4d6611e4a5cab94000330ce8ff7982101206742687, 0x12cec0ce931161562544f4be26d72c88001bcd1f8675ba3ab2925f3721565d6938f4000198c247e49b79ba8416026d333ba46067426870d8e1e11f1a024ff448a93a63714cfb476a132f44b88d22e0b7d6d2d7c3aa11800, 0x5cba9b546fad77a4c23aa94bf12a27de95ba26f01c82b73cc826eab09a000198c20cf08dd420b0136999dde40321b296523d09a1f696be8f5222449b939394adcd315caa59728000d8f4eacb4c52d70a4480006630833a3f, 0xbd33f047ae5846b74753b99745a4268000ceea10586c2ed2241a9c93df4c6b49e08460009323f0cfbcef4ba84165c7546bbd59abb5871a3df80f3ba2b212ee5728000663089323f0cfbcdd420b2e2026d333b5860643652c, 0x2c859f2acc4270b88000ce8ff27992e18af154be6e399deb4b20475610478000663091f867de602561f380321b29619245086d420eeb4cceef21332bfa76919f9046c6b426877505c50584dc9f712c269357811d54c4f, 0x3247e6afe4fd26b975f53dbd305f971ae640a9a9a59c492b940023f0cfbcf27e93402552f252c32548cfcadd11e0d20bc43688226e144a89e23700ae552d71e9a0b2c8ab9400067de7bcb498bf2e391665d341d436e302e5, 0x47e4990095401206742687e19ac3696be7cd1e96ee5214cd2e74aa2199ab7578cc00019f79684d0e2fd498cc926330006f30cfa4c1ced2d7c3a96ecbaca46e41c80082fcb844c4a89e0e446a5fc020e40023f0cfbccaa52c, 0xb04780468001840cc33ef340255004819cf54b0c91f9abf36561b3bbc84cc77523d09a1d7283919905f9708da7b7a4d718c558a9ace5344920e40006747fbcd6ee524be6e42a88d89e12a5d0ea276f81da88d0000cf79867, 0x4bf383566ae09a000198c224c8fc338090321b114738635a6cafe9d1bb48cf374d1bd9ea961923f208d0de84d0ea126c8ee266b0ed333bbc8ca0269544020e7536fad76f3c4684755312af485711e97c1c80082eed5a25c2, 0xe183b804819a59a13438bfd6013446ce014c6e69a3167faea386a017cdd3f8e44380b9deb4f5f3da78ddec9319b929928ebe36e5026800de619f8608d06a5d82e8ea696ee4468000ce805f305d6962340012647faa35dbcf, 0x8eaa6089519f96f09384d2a9b1047ce03df9deb4909474ee4660000664991fef2de619caa3a8e35948048190d94b34268717e97c2cebb3734d2acb1652d032498ce772d2cf6bf111e001d38590b20011f833de408433e52, 0x697665fab87c022011644e2128edc1483cd88544e63b21200010867c87975ad8581398a484800de677e0bba8403cb96eaa62a2338000c20668fc33ef3d260240c86ca586488d5a61dd34561dc328237ba6e9bd09a1f862bc, 0xd36376919e6e9a37b3d52c3240e48d5a61dd346e1b28db8b0ca0e84d0e2fc661df82eea1008ceca44242ebb524e5222f0cc00030819ef20ce77e0bba84020d221c2ed260279c5e42be0674e9f90468a34268717f9482ec54, 0x2c758ca4000957354b1933000ea05ff3f212458cecab21200033ef34039482ed2c32570d946dc2125470467759a7c6cc909001bcf792acb334d124c933c696ab190900030819867de4024af81904686f9c69d3f21b11431a, 0xb86ca36e2c3d09a1e171df82fcb8673a8ca497d0085d0abaedc39b9212ed5a5d997eab355616a2a33f0753b426652298a933183ae20c1c7ae33800021de677e0bba84020d221f2ec9590daf2e81b96f60ff114c86300019d, 0xab2f4dd43f1254c59dcc0c3da23c0003318419f79e52e18024a0e84d0ed2ddc92a11bb104788d00019f79f0c0b229b292dd8365d81a9090003081992647e19f79e4f012064fc86cd36376919e6e9a37b3d52c325698774d1, 0x1d47c5feeaf906ea386ead3c7d3e21aa2a6324c90c052fc9cc26e4a55a3ade404d0008fc936f3de419c10e4f4be1578612a95fd8fb14431225db5ff0d3e2f21fea9392691f3bb1cc9442875c1c12200379867e19c68aa6c4, 0x1dd346e1941a47a1343ed2d7c4262a5bcca497cdc85511ae1c4784d7ccee41a8ea2ec134000c247e49b79033de6084338090321b29664fca46e4c911ab4c237426874be155c388fd603ba2a70c9a370ca08bf1234d2acb16, 0xdf8684118001840cc9323f0d80240cb1ad37ce0afe9d3f208d0da281bb48cf374d1bd9ea96192072468a0edcb4d70d618ee9a2333278ce09baed2fdbc8911504f8230003081986747fbcf8664f012064fc86ca586488d5a6, 0x7200152adc8343300003322a244001aa9b423c001aabfa234001aa09a134000a6e34166fe84d00082ed45ac073c68aa21c6980e40020b3b63c3586fd32b1f81c80000208c118000661b004819d3bce0afb1ad3608d3e523, 0x5ec541eb69b18be4b5a46b195ae736f506b55ba9c684196525a2747571364b44810460e5058c0f91735c01dbedfc68aa6c40be1344697643867cec38e156d31e9bcc0fb704f39d711f2a848cfc8ac7fad50ccc71f0be222d, 0x1980012444520b1b93ea80b40022e119c18abd805bd6d37e4a358cad739b7a8150d695ba9c0e7196ae26c968d08525a274790282c607c8b9a76c11839d60654ec47b13e0e4000e749111482c6e4fb709405a00106734380b, 0xd0e02f420c5cda5415c3d68d7a6fc9380ea1ad26c9496b54e0b4344e8ff2105c81072fe81dc7b32bac38d1542ec870cfb4c7a7704f388f9542467e0cc4cb5403e8ab0720038d176d89ae4ed9d78ac7fad50ccc71f0be222d, 0xede32865cdf1ba5746e80047f2a46e800e80414650cb1ce23cedaf78caa766b26519c002c48cb1ce32a6a74020b37caec659510af4df696505407b2a711e002228c0adc9200410519432c73c6e4faa02e15a033876f5caf6, 0x71c871e61962bfe1ae0fc12a6293e718f7a72e8f3caa9f833048da53fd598772a4f8df1116915408378001aaaf64540071a622b4d168ee001624b119c85b1a94445632275c6f0ea0004a43e8ab14054e165bc1590446f000, 0xe4738cb668302b7129271e4a9c5cdb13d0082a7d70037a8da81a39af02f8de00002c738cb073624654d42a0ae26c9681815b894d384fbf209c38017dad194334f25735ad1f8e345db62154e81117b78de3af04456066, 0x1944a49c538f257346e9db5eea7540e6fa39af02f8dd000302b7129271e4a9c5cde345db62039b13d022280820a328658e76693506ea7d701f207500b1bcca0a82b8d682fa6c96822a17ed452332c3740076feb6e38af915, 0x9a8f58058bd2c46723543c70138490800b13d00b119c85b1a9ce4564be1e48d00019432d37a7d9be3a800039b13d006056e20a328658e73b6bde32a9dea09949c5389ade4940dcd7014735e05f1bc0001cd89e80302b7105, 0x725506e8de1ce32d9a5891d423c8d0c5f25a13438ca9a84a8a82b89b24878d56e3fc8e91ada533ef4c99f320762982ab246b44a80023f0aa1540006762c4cc0058972002f4c31f2c4672353c18ac1e4950001d432c738ca, 0x31879c95000354ee4c600007223c040c088a39c65b34b123a88d0c5700487a056eede41465151f82632dff80a70544007c1f8f6fce818c0015b8a9a5f14c457e41da3a054400589e81159f50792be97f5e14100002060445, 0x10328658e72a83746f3341d423c8d0c5f244abc0141a717346e80007223dc05891d5d006056eede32865f8022b4e04ffc82820001c8de11e020604452a8374738cb6696247511a18ae0343921e355b8951412a267c48bd3, 0x17c5a0a8c24d0be46919962a2003b4f4789e4a85209b2a6544001aac304a800411081d001a8798879b35f87a1670702c2f7a36c6932a791bdd1c05e33650ae0a861989e2708d000e9258a16d631bc0001cd8988a302b776f, 0x6b44e29c792701737e4115282100591741587e20891a2a2e4005e98338e1cd765c6356f06e80000258a16a88b135c879f40c27de4d75a59509f8d7000066308d71ae000440a3cd735c00208f9219432c73b285705426ceb4, 0xe6c4f4088a302b700820a328658e71ba76d7bc6553bd4132a792714e26b0dee8fe49c031a5037354000ba39af194219d0a102b3ded2a0374002481bbac0ca839b13d02228c0adc020828ca19639d9a4d41d423c0e121, 0x798658afa81a0584cc880bd36ca0a8791283a1608c241124680020b19639ca8314d6854ee0a1026d590a08001815ba9c7c81ba82c1cd8988a32c738ac13f044fc11a62854d0856426cd12df91a000417dcaf6a960813291a, 0xf0cc535e25f1ba0001c8ce700a013e8ddb13d006076f20a3287391a252746842f7f0daf04fa5f92f6f08d0000736262280820a9f48d15d2420808d0001815ba9c27df90e03c90dd4160e6c4f4088bdbc0410519639c8d38e, 0x57b10dd40a74021977edcece37705d771ceb45d368dd000e9c538a7000004600c00000ce8c8c00000206576fadc3001cf40b1237462938d6e7441c8000723386ed89e80302b776f20a32873f9270046ae6c9aa704a4e8d08, 0x4ee4dcc1703de0004f08af5e504000bd3280886a0d118aea196e13bc87508d000010314ce16285aa20110d44be345b4eb717a0e4828ca19639e540f14faa02e10203231aad2b289a84874ddbc2a030208c6f8ac0ec1a20b, 0x1703c331863282000948221a897cf788b3e20d44f063cc7ebc5c1ef000314ce42d2c5d70600221a8ad85ec01619d792f8d16d310cbb6c52e6ff50a775c27790fdcf124a3d27e1f1000804aa1ac2e6ff7cb941887a51e6ebf, 0x1bbae6c4f5e8cb68bc830ceb95046028051b006374d921e6510cfa98b31be2c561628ad88d1ef49be7fd31412ec5ccf892542b3f07a5e4bd24511411a0006ab8e228001bca2821500110f62cc226222cf880013c507d7973, 0x1e26acca3d58c91a3b49ef0004163727d501680f8800010414ce42d88d836e128d3de00082c468dd7093e941000020629623390b48d647e819b6b091a0000206299c2c50b5441290443512f8d16d3adc5e83920a328658e7, 0xde619f79684d0e2fc9614c8c04b0001aa1e43c8006b93b682e709da4e7c682bbfd8fc74142000402f4c48c343189cc0015fe7148d248001945405f6b4f243c4d59947ab192d446b2eba15238000025d4ba8005ec7bc059f1, 0x400762b4fba5440007388d1f63ec0011af2432cf780828267005a478dcf58651f1293d1ca86b417d6a39c6851ceae26ceb93b6e013e839d0867505e8739292c919058dff2142163f007623f0571e03c82fa3825863151000, 0x558000d55155520011fdc654a0000411a282670058e71967bca80ca48f1b95c4d92d0f58f8949e8fae4eda80d080e4cea0b2fc2fb5a68739292fc9123252416d4685e70a881d8a62a63ef8d057dfaff781c9a3777999389f, 0x9b25a1eb1f1293d1e35eb93b6a013ee840726750597e17dad3439c9497e489192920bc0e37c9a0762984fb272a6a942ab87558805e988b3cf32fc00df55a0035c9db41692c05e87dfa6eef32008ad5a47cfba55276185023, 0x4fa0e74219dd0e72525929544ab56e8572a629be447e50858d51000e8e6734219d4165fb439c9402d1da6559997a1448d2379857f3eac32c7e00ec12c164b74001aac06b0c00008234504ce00b1ce32cf795019491e372b8, 0x17ca8940d23d0a99524bd63e2527a3c6bd7276dc02804fa0e74219d417a1ce4a4b252a10531530ae3ed6ea84001f214228400046bc9008282670059ef2a1ad0650be1ce32d23c6e571364b42497ac7c4a4f478d7ae4edb80, 0x3de540652478dcae26c9687ac7c4a4f478d7ae4eda80d080e4cea0b2fc2fb5a68739292fc9123252414b1a84e0722a4d0a613e54d93aa50aa904f3aac7a69040011a010504ce00b1ce32cf795019491e372b89b25a3c96b4, 0x10414650cb1ce504f799cd0e02f4224b392540ceeb417c82d23c6e3e29f5c02b87ac76f5cc6b293367a3968492a8940d23d0a904ec47e50815c782dd0be3ca3b09b3de0024bc9a13ea10002a24ca0208d14133802c738cb, 0xec5d8d56800016ca343a0b25297ede0793236b9009544ca91cb9bfdac7ccb96e94ec5ebda3322544ab000021c84a88001aaeaa91c002804fa3c4919db04119532a79502378fc80bd0aae10cded9b254120800235e4894839, 0xf04c5a3b23c10ab4006f3043a1daf386c84b7400769072020bf1c93de33878d895004853e91a2464a4828ca3236b932a8155a1e4a98a6277f225d77568ec8f042ad000155c3d8919639c654d419ce0123bea2984c554cc6, 0xfa2ab4006f86e0b94000083de33878d89500484658e71953510591a7009f7c91232520e482e87017a10e4950650ae0bf6b417d6a26ce85e705a212769558155c38f2e345cdfeaadb7854c5313bf912ebbaf7e5bb3f3d7bfa, 0x70e3cb8d3fd5d16f0a98a6f90768e80f2001ce0c8dae5023e4c64c6f7418643ae800082c8d1ef19ce014027d1e3627c9123252020828ca19639e6a121f00ab4b119c85b1a9445639c346dfd738b78b692f8555caaedc80be, 0x2c467216c6ab4b58d444e17f546f9c5bc5b497c2aabb5cae41867d11e4001058083de33878d8950039c658ca20a46bc9241243351c027d2520e74380bd0892ce4b28570540bf2add682fa6c963b505a342f38848fa956055, 0x22ba0001aa02204400775f4df39568002c467216eb78d558d4467d558ab000589e811c22b46f8a24a44f83b4d20d112c43558000530a744a8940020b0107bc670f1b12a00738cb1944148d7924824866a3804fa48c948f2, 0x4824866a3804fa4a41c8f2822ab34380bd0892ce4b285705435a0be2fd25e4d2849b36a01d8a60aa5a342d642a6c9c7db87147c68b98617faab574200b5d79b7e8f20016262b5695d1dd974000e346eeecde6f823e498dd5, 0x5caab1d12da6283ec000083de33878d8950039c658ca20a46bc92412433513e9232520e5058f2e8e6593cd64a360edef46fb78b692f85538eaed72b90d682fa1c523d0a3c80020b0107bc670f1b12a00738cb1944148d792, 0x90ac58001f5584ba000792e8e65a1c523d0aaec0027d246a0132d1b7f4ea0aa2017003c6c4929e1a6b01dbde8871bccef62b786bbd7ada2a697f43add0aa726dd2e52e5e026593b508000009722e400091a65a36e4005e98, 0x5acc940068733aea100eb12a8c83c4963400ac36d2a2030c5590000416ea100eb106910768b2583cb600c3e840e06000034883b4505ba8402c65048187d2c94001f5560ac0003a8403ac7c4d6663ec80001f562cc7c00021, 0x468f7eb41942f8738cb19cae26c9685763c9d420120a0201cf924836266a0f150048524a84d620d19427d2469968dbfa7011bd8a1536e6ba0cef66b4a6bbe4687641e00b1dba3b559b6d7a864b8e24f48e3a4ba0001f5, 0x195e49209219a8e0094839650ae35a0be9b25a124a84d62aeed4685849da57461314ca9b43e8449654fc49c933b6f15a780b4bebcb1add8ac3e702b87996a10001f5568ad0001f554ca980006754ca98006fe07ca9b292a6, 0xf5e18451addbab32d7aae8939dc592e085d0003c57cee0cba0000f2750804041ef19c3c6c4a801ce32c65105235e49209219a8e013e9291f6541422840007bc6727d20a46891a804cb46dfd0f2750551008081e3624738cb, 0xde2d2c001292763e7c04e12c6c9c000083de33878d8950039c658ca20a46bc9241242a12b20ded0fa10793a82a935005950e8fad1940beb51a1702b87403ac41a738571364b403933a72525f697009f494abd628ad22ac97, 0x29e003c43a8403ac41a789798b279fd5bc1177192f76f549476d3e23d1aad288003ea945288003eab256480075080758e84d0e725af7802c76e8a43eadb4c94b568976853dd8bc22fe53c0034b6b6d7800021c80d6c0039b, 0x1e2022c4a8019632882a41242a12b27479a837805950d68ca05f5a8e71a155c4d92d09f41c8f2d08676d2e8739292fb4ba82a8805c01232530bb58e0570eba0a98a6f90c9e5d26d821754a7a51560c7f1c2a22909c18afa2, 0xebd3650cd61cdb504bbc598b02dcf780020a32ac48ce8a6a747528032253c006b738ba108d000072020828ca19639c8d7923df624670f14faa01209211e4ea1425641bda1f4219db4a53d2397eac63c80011af2439cf78ce, 0x316a11b7a840004ad10a5f2e99b31c62b6b09b72d66a508a100034b508a100038b70b8ab3a3775080011fe554da00000ae34a2000040c585a588ce28817a3c81cb7338a54c828ca19639ca79f1b443c7c875c88f35a29401, 0x1a13439c9394ed07d3a20006aa0a39c001a10bf68775067523d637360023708f11e0035cd893e2e38002f619432d288f25d1d89c3772a70c72dfb1c000ff7b170d886e180071ad885d8ebae80012962b0b75c600068953, 0x974d31c3da87823c1e98f779f736e085ff82a97ad9e77c0000785384e774e4385f79e00343f1a2e6ff5a853854570471bc1000e6f4217ed0e72462a012a86b1992472e758df50f95524c7b0811738e8b44b46230e2a8a346, 0x9e981cf39623ef9fa218774307c00021c83050001aa7d6fac00684d0e724e53117c2fd4000e71940201c8f26b402c65cd42a0a0090ab818bad05f4d92d0926b2346737a10bf74770048ce2e8739292c82d637d4244c62a9, 0x6eedf00023fca8dfc0023f6fed5b1ce6c6d19573536d6f995b16b56000d5b78b56001bc9642c80006a9f63ec0006aa10c230006aa0fc1f0010ee0fc1f00107d6c262840ffd8cc1f00108612be4632911049eb84005790c0b, 0x549a24b29ff4788e3e338b7a487a0d3eb7de6320a41f5b013d30354846fb1cf20933ce65f3dc56ca3fbe23289f9d6d645a8799ed78aa166f8b2000129cb39b343e38544d81c535bc74e2e0a3584db9ab2d37c6dad5b3a37f, 0xd0e3c9ad039736d19f0163591c68b9812400ff4c6324a7048be4393730298b2c7b544ca071dc168c0001c808d0858c6280b19639c654d42a1ad05f2b89b25a124b801d448f439c96bc3c9ad1052ec3c3896c560efd5f8a1c, 0x9b25a124808500485c00ea2463c81ce8438ba1ce4b5a20b593a3b4606882cefba826c67444a01b8b6fe08d386292e87cce12c7e888243d730d18000c51ce02140121197593a380b195350a86b417cae26c9684923a925e84, 0x105f862bfa0163285f6b4d0eea0cea472835995db99000315fd00bd683285f0e7196ae26c968492e03420f207202105ba833a804a0eb1650aeed4320d0aed61216326d59b05b1f6400006280b19639c654d42a1ad05f2b8, 0x245705c9b981c65955112d001c69fe9237d43e4c64badfa6eece56bf83eea3db9b001c6b4217e18a48ce2e87392d68d62477d43e65d1310afbf7b0ca5377469d10ac9f95ad527ba35fd6dda12d25a0003392d25a00342039, 0xd6831465f4757760d5d80045b568c239b00002c658e7195350a82b89b25a062eb417c925a3320733a101c8082fc3a8829235009968dbfa242e00791c5d0e72525b5ae345cdfed38b9bf201d92d024e6cb1a008f6631942bb, 0x195350a86b417cae26c968492021401217003a8918f2073a10e2e8739292dad10568cfe99017e7324b5008f07a6c1dfaa1c548e1fe339bf84aed643eaacc3dda6091b50f3cc64bab9b6702ffc154bd6cf392d00002c650be, 0x54b1ecf3ac8001a1d400ea25b69404039d08675058f26b402c658e7195350a82b82423175a0be9b25a124bea122aa5a638739271491cba31892c82abbb50f05e78f07a7737e45c10be0efe0aa58f679d6400018a02c658e7, 0xe0ca89b216546e102534fcf4cc8000008073a11400ea25b694cea0b18a02c658e7195350a86b417cae26c968492484918f238ba1ce4a4b6b4415f5091318aa65d387698b22b2747b50f0742bcf1e0f4ee6fc8b8217c26fc1, 0x4706308cb240bf74fad8df640002e6b64e0cc9000008073a11400ea25b694ceac82c682cbb7127e3a1ce4bd318a39c908cbac9d1c058ca9a85435a0be571364b424970092c7935a8f67639940c3da631921191cc29be47c5, 0x9a85435a0be571364b42492423cab2747641c69e0bfd6514e23f5aadfac80000c51ce02140121197593a3839d08b20b18ea25b694cea0b01632a6a150d682f95c4d92d0925c068739292c7935a1e0f4d90328b51a150e387, 0x1cd29a7e7a646e000058cb1ce32a6a150010a0090ab89b25a1902bb073a11641631d44b6d299d416416d70c5d682f9248f2e34f05feb28a711fad56fd68c0001c808d08b20b1a801d44b6d299d416416d70c501632c738ca, 0xb51a150e3874706308cb240bf74fad8df46e00004039d08a007512db4a67564163416d18bb7127e3a1ce4bd301632c738ca9a854090ab89b25a1902bb18afeb5a0be492e0125c7b3b00ef997c8819f14f6aa23185951bf06, 0xc5caef69196254ca23f5c73ce4a8004ce254ab45212a00048de6040a6437cf3f5b57600004039d08a007512db4a675058c501632c738ca9a85435a0be571364b4249242e03439c94963c9ad2c82c6c815db461e0f4d1bb28, 0x9a83472e3ea25ae434c38746e000a830c38dad12492d00002c650cb1cf350a80bed683a8629231e40e40468438ba1ce4a4b6b441540380242ae26c9684924b6d2dae33a82d1ba012a86b1fed38b9bf22d5776dfa54e5d0a1, 0x2a7addad0395811da279c01132e9feb526cae6990000500484ce27d8d48dca9ada060588658e7195351c03ea25aaedc8698164b961607d6deb200042d2c46714467d25a4e55dabb000e434c1c718c93d5d8002c432c738ca, 0x732003c816219639c654d49c3d2d5d82217a350a830c6510e35a33cb50d18000b216d0b19200017a32c738ca71d350a86b401023d401212546713ec6ab4a41736c2d2c4a228d8301e4b8ede23704435059563f210e0e32b8, 0x68cd1800153403c3621f6135841616962338a213e8cb1ce32a6a66d50146c90830ac6f7bc846ad6ed69923467004d4110bd974350a830c38cca21c1c073bad19e682a46e65630f5782d18001aa790f04000d118b84ef21d4, 0x2c5626b921b3ac7d2dfda58d5843e0f79d990977ea0184a00019e8884a00221bcdd7e30e0e66c0f4f80003a718630c000ab14910f4889c79e001401213389f63510585a589440cb1ce32a6a66da360c2b1bde5c76f11bba8, 0x7f56f01d953362285f01512b46b8a8800003627a06995d258a16a8885601c7780ad30e42361ae49a54db80a13f1971c39ae00000616962b135c879f4084b58d262cab7ff05009aee708177eb1acf01b2f8f9035c00000c2d, 0x9732b99115f8702f47d8002a7e4216962338a22b1a804fb1a818105194352160226de9a83ec381f63ec0079f2c2936360a17c0000d542a594000d55002b4000791547fb4e1008cb1ce32a6a27d6b40209c456b9bf21c067d, 0x1ba54cad1358872e8d8f9f49a3ec001547fb4e10097335841616962338a213e8cb1ce32a6a66d50146c90830ac6f7bc86b76b42fc5bc11b7854cad65c88638bb12ca7c12e9a93241f697cba39d3621f73624d280c7b1c18e, 0xee4ff471d38b7e3ec000f219432c31ec4271734ed36481874866a6c9d6544001544024140408f71c4aa16962338a213e8cb1ce32a6a66d50146c90830ac6f7ad2c6ad6e3c9ad0397fb4e2df95117e2dc7dc117d5386de0d1, 0xb78b20a9a37044351ce98bd6ed687d9353192e915be0a70ff431ec43b5031f89d22a20000403971c23c952804fa672d290585a589440cb1ce32a6a66da36484185637bc3ca352e3b78b20a9a37044351ce98b1643eca8835, 0x46e54f5bb5a072b20110dd1a81f45917473b9b0c5b2068cf3c7d95126a6325d79f3805a6365387fa18f62487818fc4e90fb0000201c8f271c23c952804fa672d2b4620b0b4b128819639c654d4cdb46c90830ac6f7a352e3, 0x4be5d33637338a54c651516d8dd936b68505993349ca17e72543551974c45a90f07fb00db2136678c0f1761d2b4001a5e2a2a20000438e11ea009092a3389f6355a520b0b4b128819639c654d4cdb46c185637bc3c971dbc, 0x2e99b01cb7338a54c650cb1ce76f5ca515ed1e34da9ecdaf58a80f150160a355a5651e42f2b1c1f6e743ea85cb7a08ad38bcb4da1bfe696d8a19411caaa2c4589c031f6001428c5f20a0216962338a2095a211a22c8c9b5a, 0x38a328659dbd729457b4781e2a01c0121254588ce0308d5695f52375762c8ad0001e40e40437338ad68650cb18a588ce1ef3b7ae528af68f19b478a808d4a11718fb1f6000040c585a588ce2882568846899317a3c9ad25f, 0x19d190a08001e40e40437338a3ecad14133802cf78f135714deac641f600004141339e48828ca19639dc71f119c904951ef001e489180820a328658e7283624670f14faa012092aa3658a16a882820007df921e40e404373, 0x5596f0478001e40e40410519432db99c51f635011792282e38f79db4a2bda3c2807004a8909623390b4182888d5695563eacfab2096b90d304e5c39aea70569743861f6001b9b5a0690b94f443ecb9b1c115a0003c4d5bd5, 0x16471ae2c9a8e0cf0318b70c870227c339842f19e999265328320000100e47911a1f6328659dbd729457b66d8f03c54008f2423146e9623380c0fc46ab78b8c18000f24bd8650cb4a3ae4ed8fb01041447a807004a890830, 0x80b61529a873bb819dc366264aa447800010314ce42d2c40e47911a17a0c14414f1ce32cf88f188e416d175c9ab00465452ebd3650cd61cdaa3637f90a82d68bb8221a843cba6752fa1fe2185c1f61f7d962b316652120d1, 0xac39b6a0a8d618650110d41a22c87db5a8de5dc87974cea5f43fc430b81f7d918b0c8a14479540c7b11d448d818a1ceebf19e08ac994f10c8000110d450bec8c58bd1ce32c6575e9b2866120c5338589ad3fd06b1f19e399, 0x61823e2189e1ba18e2c10f0b81f43180011f10c5ec013283c4110d47fa0d59e0897331655b05c0fa3740070dd8aff44780018a4140419c0600e47911a17b0b4b128829f68bc80e71967c478c47eb9356008ca8a5d7a6ca19, 0x24a18c000c520a020ce0300723c88d0bd85a5894414fb45e40738cb3e23c623f5c9ab00465452ebd3650cd61cdb504ca4240443507db5a0c8c503193816f164bb90f2e99d43fc4313c1703e863000314b10f185bd726a8bd, 0x1e4468180632827bc040000600201c8f22343edad10519432c7382217a314688d42c4672168b251053cf8da21e2653c875c88f3562928d803d7b5a4249b2866b0e6d0c67e087c598de2258a7cab914e16024d13655554cdb, 0xdc000faad125400291d3a61e484001df82eea100f2e614b36f88fb000006afa3db12cea690f2000007838dd000007618640000e4366a3d43a9ceab9550137c31800cf0757b4f9af5b39eb16d50720000472306000004039, 0x4e81b062e85df6a055ad23d3752cef9d5d4fa8f50cd4cbd7c92fe871f65766fb8035757d942b86bda13a0105a74484375f18ef1d98fb252542005609fd12a8a7e789c17d43c038cf65412dd414f5e0db6d35ce1c88df9b1b, 0xe9c6496b315bc26b8001f562e53c001f5272504003a84020277db17271b9c9c800013bec96f32b38816b777127000379a6725a00105ba8403ac4efc2ed09a1e0806e5f2725ee8280dc00105ba885d04100eb14ca3773c00b, 0x1e0c1c7b9fef001b8001aabdc3c80000b4e81b062e85df6a055ad23d366acae9d5cf099753ea3d433532f0f2d09a1c6e86441677ef954b75097d00eb10ddcc8a094fadca88ce9ae0dc000fa9ae35c00000f0c416ea100eb1, 0x2c50b6698dd0001b351e78d4e754b119c85bb32b0f406672a07886e001a9cd5a650c83743719cd991a8320002ba6af3c1d54cb57fa006cd47a8753cdf9a9a1c05e8418a9d15aefbcbda1540b80a47a6c375f8a037c6b78f2, 0x17ed927e0b23079b968d4ba7227c96a5af907bc00001416ea100eb18800d3a05899504dd3f15397497c94d4b2e80f96166e8e99367e0ac6ae4c234a6dcd5969ae356ce8dfdbb83e001bcc98130000087ab9c6001627a04ab, 0x403ac6201dfa5952cf8ac2a6e4b52d5bf40bdc51b80047f508f880000305105ba8403ac620009437d0296684d0e2fec4938a6eb08535d9b75b691d9da42cfcc83b1b9cc4e00000188082dd4201d62c5b4ca74013bef42687, 0x476ec9df9da42fc38ab16fa7c3a40020b75080750e84d0fb9e20bfcb749d76d2e14123a67c0e900110343a0b75080758ad6545ecb26e8938ce318b1813be0d342009b13ee7a062eece4c1dab982707c51b99d4a600105ba8, 0x33b9d69bbb446e4b53225adcf6ffe45cdb4b10483771144c4c75bb5a52d441f00000305105ba8403ac6201df85c0d004a1be81626540074fd48742d2cdf63bf4268717e4e69bc1058429874dd920ced49c5ba731b689722c, 0xaf48e5d183bd33f3170e90000046ed89e812a003fb94fd48750cd4d092ac04e85567406fc440d0e82dd4201d62b5b449c67190515131659a6041a4433bf34a966fbd324dc778bfbe40fbd91efc9a94c74d4b3e25d1611ca, 0xd85a583652cdb20f80058907deb7cd4d407c000008ddd32ca342009d0f627dcf409572a003a7e26f4b290efb4e9a8742ab39a9406fc1df417101d418159a80758b1607da6c74f91a47120c1880d79804e383e001627a069b, 0xafccaa5938001a1d05ba84023e4efe8476a063b7b15393a24e514d7684e0000640dc314366a3d4e48e54380cf1b50eaea19a997a6943c1e357c1f280d09a1efc56fbc23c8783071ee7fbc00ef000006c4fb91bbd001f6a3, 0x2dfb6add1810008405354b2de000faacd2ac000fa98127200077a0b7508041a4430c81b86286cd47a9c91ca87019e36a1d5d433532f4d28783c6af83e5009f77de84d0f5bef0a001f2c2b6d4ec27058eb7750d787a128711]
private def sub_c_0_8 : List Nat := [0x9a855a54380da997a6943c1e357c1f20b7508047ccbad62c97448348870b8c0ba2873071eb9c600082dd420185c314eae78d4e1b351ea19a997891ca870134a1e6d45009f77de84d0e416b7750d789402bd4be650429b9e8, 0x4a600000a7846e000faa5a3de0003206ed0e3bd05ba8403ac49c325d124e46286cd47a9c91ca87019e36a1d5d433532f4d28783c6af83ed083e4e33b5ede534e53b438c0035386cd463bc3206ed0e4e09c8c52479e0eaea1, 0xbc81c04003e8903e65d09b7347cc1b06b744969522704b40001b684d0e72505ba840277f539d51f2e895268919e9a18abb49dbe88b525a0003083807000048d29ea70d92a351a5300048e8f685d474b254237b13472d0996, 0x784ed65da764c47b2dd3a080afcce6f2923b2e024048001a9c62ed4df602d3a684d0e82dd442e8208048292138e60cd0a5abafd1c44dd5aa4968000c53aba9f3c4d2879b537d9230169d34386cd47a8505ba84020d221b0f, 0x900033c1dfbe47575386cd47a866a20b7510ba08201d620d221905d0e02f4235e18a67491a531e29f5403805714de696d42df0f23a25ac3d7c6d283e64ba24e529b1b896d4cc0381af61da3ba838c64bf94c40e1ae0f404, 0x7cae14027dd0bbed3a684d0e3be1720b7508075893863e4e592956d1271ad29ef820a646e56e394121da69b1d2533c8c48a0420077800cf07575386cd47a866a06ed0fa1062e5ed0a7247d848090000366780910b7c85f1, 0x4035bba86bc76bac5ad2502725fea5f324be606082f9050f74c08000ae1612fe6c2e85fc0020b7500d221c2e87300814139001dbcce9169564e0000640dc02c629d5cf1a9c366a3d433532f123950e026943c1e357d946d4, 0x9a50f342181bf15bc77ed41e357c1f00b571a177da74d0fd435e35adc6940e3201358968b30e938c000d570b4b4000cf9190f32e8e30001dfa9c3206e18a1b351923950e036a2804fbbef426780690b9059df886ea0ce938, 0x16ae078e85df69d342687abe0f877981bf15bce31c933a58d2d5f11e43c1838f7f003bc00328d0b97b51ea1d36927c896838e60fa3d986b5b8c23de9822b80748f04b4000ea8640dc3173c6a70d9a8f50cd4cbc48e54380, 0x3259cf2a020d947ae1e9b4f9bf00c80006646cd09c6a47d34f34d82360034da035e9360a866ebba7180000900ccb10d8d51aa0006100900ccb37da787f6604000640dc314eae78d4e1b351ea19a997891ca870134a1e6d4, 0x49a97de9f060abb48e3910001a9ceaf80f103df581791b1f23baf7e9f8354000c5bb40180c80006630804806d326046a996220ced9611b03360f451d64407d269167cf15a2e1a5c00c00019950cdd34aee9cf2ce000198c2, 0x65175fa3e0b26da50d896700046c4d9688ba46c000675aa46c001d50c81bb3c6a70d9a8f50cd418b97b429239509f540019d097e2f8b80a0202c77c019a50f36a2b8497a1c94f500767246a963b7476a451ac3185543c8f9, 0xdc314366a3d4e48e543803aba866a65ed097e28080b1df0055c2804fba153a68720b7c40c9106b5b8c23b078e90447803b1f27c4c61c99741e48db322ce7180889e8341f41e910001dc8989c6000d6a9b9672ce001ad079, 0xcbc48e543809a50f07880bd0bbec8869b4e8924d0f910e03be00ed457092f421f494b12023929ea00ece3c8a0aa58c4025a3e80034dea33ac795ad6e31d37a4782e03e800094f504be71c2a9e50001e42ba013ac0033c064, 0xd09a1c82910d36924b41a1f23d1c381f4392722b7750d78d6b718474a13f2f4c748ba7597003b1e05d31766cd228084e0b288686c1add70e00034268717ea63cbdcd436000d5503404000eae78d4e1b351ea19a8190370c5, 0x3ca841ad4741879b02c4398384e5eb9c976b2e8a61e500082dd4201d6277e170345f2725d03dd5ea0a2081c80005a101d232200003206e0163be008c53ab9e35386cd47a866a65e2472a1c04d2879b515c27d1e3a177da74, 0x5451b373f71b38880005a5d0e82dd4201d6277d7a92d80b6fd8af7154545f73a200003e46dda53e80003206e18a1b351ea72472a1c0678da87541f07006910d05c2e1dfa866a65e9a49f77d80b4e9a1343905d3675924953, 0xe19e0eaea7d47a866a65ed0e3ecefdf2416ea1008348863bc91ca8701b5005ab85009f478e8420a674241f4974880560b28e91748df2a42027c52974cea46c0012d416ea100eb15ea77c62efbd0f9e10dc054407bef8b15, 0x2364a7a825f33a12096a2010027ee0a4dee20f80006c0c81b862e850e19e0eaea7d47a866a65ed0e3ecefdf2416ea217123950e026943c5009f77de8420a46fb7d6e3e2ed7995378205bcf45badb446c0006c0c81b862e85, 0xda80fa2400b6501c0efa0b4fba173c1d5d433532f6fb4e97c928080253d412f89f0904b526dc1ee2120000640dc02d940c50d9a8f53923950e033c6d43aa0f93a6fbd0a44343e840e0720efa0b5009f478ea19a9978f2df2, 0xcbda165427d500e026903e00c0674da49f226840c8000e077d058640dc02c77c01d4e314366a32472a1c06d43ab9e350cd4cbd34b42efb4e9a119403e8901234da49f222035e60138e0f8006a70c81b86286cd4648e54380, 0x4a737cae8640000f831e783aba9c1c86cd47a866a0192bb503c80c5cbce021e4d20900001c86cd47a87539d59bf2a0ae83e0019e3539d5033da7cd7add6fb5ab14130320033c6a73aa1b350ea39a81903700b18a9d091efb, 0x3caec9de16903e000721e57670c872f0d742794001031c8f1cf280075207c0f800e1207c0f800e19a1343ad323646c000f91f4f208d8003bf7c8778000721b351ea74a027c948700000057a06e0000e4366a3d42417539d5, 0x8e9f478905751c35995cf88604457c004ee6140042cf5e2bc578001e1a112bbfde1b10fb0f0c751d3e02be6adda1c7c91b549a25b02591b4a71adc1ae30ee14d40381ac647c0936a7066023c5723cecc29ebe7a6900f91c, 0x20b1f63fc570e1af0778472521541d8a670ec34a98f01f2c287918cade07cc29737fa7969bdd7f3e7d236e0beea3bc0034b3e87d00044263b920fa0003183c3cb8118db707cffc138c79400153cf0757538390d9a8f50cd4, 0x7faa60f29e500092f426870721b351819d4e54e5d79fc8be8050a5a0006aa8925300055183b0d0f24a42aa5f4400000598356a7541c86cd47a87538c5cf13532f4d287937d3ee85e800676a543ea9bed947914e892f42687, 0xcbd34a1e4df4fba17a0019da950faa6fb651e472f86e4e9a1c828f01f2c2987a534c95bb5e1f1e6497eeb8794c800062efb016ca13a24bd09a1fa001920a9683cdd73ca4b786dc1887dc52e2e64c80004f3244b800078173, 0x886ea100eb11f2c3eebaf5740be65d12db82504949f12e9dc748fa05cc5bc566758ba29477800416ea100eb13aa0e4366a3d43a9c62c3c9be9f478efbd0e53ca0b15544504000ef01660d5a9d50721b351ea1d4e3173c4d4, 0x2b0560006783aba9c1c86cd47a866a10506882c7dba8403ac47cb0f99775d7caf574053c000390d831742f40033a9f6a543ea87573c6a3d433532f4d2017bed94791cbe1b901a74497a134390556a3bd1026406882ef90fb, 0x511c31d43e6366aa3a715badc48f5e75068891b2f6e3ad3dd8b7e782a17a74de5f406c6a6c16f0015bcfc93d51340cb7800358cc900f0d886046001ed3aa0e4366a3d43a9e6f8f12b141096c34f8a54ced57d156560001aa, 0x358cc87cb0a61f32eeb9582e6ff408f97d74f369443af3ef6dd70f81f000062819ea9a1c1c86cd0ba9f6a5434023e5239543aba8f50e789a997a6943c9be9f405efbf221b93a24bd08562b7750d79cc95e1f12de56000001, 0x2b0000d50710e2001d4071025c4a19f2b2b1084388007cba88ac00075105e2187187d0c58c87386425903b96202f1de41220e20034380b4e99e0eaea70721b351ea19a83172f685df7e472f819ea9b52a194f6bc41500954, 0x1f43c183b0d1ee88094f800ab1fcff09f9143bc003a818a067aa6a7da802f2fb5ed0e0e4366a3e343e58530f0245ce65c43351afdc9bc104e3e838aa4d12e2d8a94e828f74ac79f5b1290b792f1f4000d53c62de000d53c5, 0xd603e58530f1e463265d6f597d406992f001d001c86cd47a840cea73aac1d868f74404a7c00558fe7f84fc8a1f0000058390d831742efbcf075753ea3d433532f328f2397d3a24bd09a1fa00199a5b53aa43ca863bca78f8, 0x1e43e8c64cbbae34d5e047adf1d20083b4a67c52d79f25b4a07d0000721b351ea1d4e757a80d31a60001c86c18ba17a0019d4e191c06d4a867573c6a3d433532f4d2879d5005ab8df6ca13a24bd09a1d32ab5a4653c7c0f0, 0x2de7180889e8341f41ea200004b40ce45f3e53e36a982de00047c058869dd9214f0004bc1c86c18ba17a0019d4e191c06d4a867573c6a3d433532f4d2879d5005ab85009f77db284e892f4268720b48c7c0f0d603e58530f, 0x1e03c9850f90163e8c192f4e9bec881d5cf1a8f50cd4cbd34a1e2b85009f482abc08f5be3a4118ba0ecf8a20136290a9a640000ecc60f0d4e3176a6783aa0e4366a3d433532f00b6509d125e84d0fd0082a534b41e5995d7, 0xcbd34a1e0efea8ae13eb28497a13439051e03e5850f231899094f504ce0ec5356f03e54e3a89f0aae1c51a538ba20cc2b32bae5ccb78112625bc000390d9a8f50dba1aa99c000390d831742f40033a9c32380da950faa687, 0x1dc7d15257c4cff0eeca67001c33e27a87dc99c000390d9a8f53f40ea04a5d4176d42064eaa672d2299e99533ce1e60647f8ae9dc4f8af4c8000058fa3060e4360c5d0bd000cea70c8e036a5434e9bec881d5cf1a8f50cd4, 0x2de000978390d831742f40033a9c32380da950ceae78d47a866a65e9a50f3aa00b570a013e8f1497a13438fa3065bf8d154d88c1c7bf50f007f93218c12299fd01da2aa3e8006843fc0e4363072525533c1d507629ab7953, 0x85da1d5268935ec55da26a5ea4ce02a6a00175e0809b7347cc67a6a0003177dea7da892c0cc75416ea0efc2e3ab9e01c86cd47a866a65e9a402d3a35ed084152f941baf0404db9a3e60d8b7aa4e609a134000626a654dc03, 0x25aa6202d9c62bb9d51036001a9c62ed403292d7320bee3a1f42645ea8ea1008f9df71d4efc2e0169d1af1054d49b2ebc101365bdcd1f306c0d80020b750807589dfd0ebd496933b3901773b155449b00020b750807589df, 0x740be65d14125a4a6e09360c8003a06783aba9c1c86cd47a866a01920ba1c05e8418a92d946fbcbda14320f14faa015c380da9d5077d4325e3e9059dfbe43edd40804031d6242e6d623e5341f1a97917b8cba06c842e7af5, 0xd433532f747f22067aa4d257092f426874177c87dba8403ac47cb0f9ee192ea8b24571d5daf891b0ac3d12a262a3bc000390d9e406281907ce03aa687416ea1008f9d620d0eae78d4fa8f50cd4cbd34ba3efb0169d031af5, 0x4ee4dcc17025e0001c86cf203140cf54cf075753ea3d433532f24bd09a1c82c74b74354238d50000f93e863cf0757538390d9a8f50cd420bd40f88470771d07d0000721b3c800b4e83177de85d4e0f9c06d42219e0eaea3, 0xd4fa8f50cd4cbc02e00ab8033d5343e84497b5342efb651e447c0f01f2c3d2998c6149d13e9054b43541d92f2531ff22ee32ce4bc0074007c9f73c1d5d4e0e4366a3d433508283b1424a69bee308f82e08fc14b910de6ebf, 0xe43674003218ea0790d0892f538c507ce036a75409002f42efbcf075751ea19a997994036e8fe447c2b84e9a1d3ec011de3c07cb0a61e631298fa4b4354979e525a0eee092926c3540074007c0e43679018ae033c1d5, 0xe8fa173c1d5d47a866a65edf602d3a684d0e4141a42e4177c87d8ef886ea032183255c4500921babac57c8b2c8a0a1ee8640000e43679018ba173c1d5d4fa8f50cd4cbda1c7d20b1f6ea1008f961e8027b92f0003c0790fa, 0x9f8038000390d9e4343b0acf075753ea3d43353422cb6bc18dd470d66510d0f32416c46fd90efd124874738b01cc2166414274d9d4136cbde0380023f01c0380034bc724840063ac6ae2477800d4e0e43679018a0f9c06d4, 0x4fa18f3c1d5d4e0e4366a3d433500c905a81e434380bd08315258364e8ca15c6fbcbda15c0747da9d53c89101f035497d6f0c83c16581f1f2c2987929ea11d63998c14c27ca985559e94c073fd3cb4dfcf9698dbe03baf7e, 0x70148c887541f04bc786b0ade3e58530f596632658d30900001c86cf203140c83e701d5005ab80919e0ea9df0c95bc9786400018f3c1d5d4e0e4366a3d433500c8b6a8606f428c51aa0000ce78a817b1328b6001d002403e, 0xc79e0eaea70721b351ea19a80381b28118be400d8b601c00007265e800e4360d5f2002c628364e8ca15aefbd0b48c880644961201b00001c997a004807d9e0eaea70721b351ea19a8067c8687017a1062a74570ad77de85, 0x443500cea73f0190da0b60004991fea6962190002811a20886a0b24ca03ba003e0c79e0eaea70721b351ea19a8066249d62a697cdb1296b4a125d352a02d9162130ece82de23a8560806f362e09000353b80da80d800740, 0xbc208868f871a81205b08517e82c6a92974ab10eb5012a63e09a8480006aa838f800018fa003e1e2996f084816c215058bf5020886a0d101c0e4366a3033a9cda3694bfd406985774a354001aabf634c003a710a21400281, 0x16c0001b74007c9f478863cf1a9cea8dd5d31a824000e800f81c86c06c317c804806c003a003e4fa18f3c1d5d4e0e4366a3d433500c81b091480d4f7f9a6120006783aba9c1c86cd47a866a01b01dd001f0f10c606532a81, 0x9a806c5b4d3352994ae848f200d8070192527e0ba35a74a758a9e6c5084d65d4ec1aa0d06ec432d21609c8d50008feb88dd00018f3c1d5d4e0e4366a3d433500cee31f17985fe455c0b9878495dcef746a8004fa3c7c3c6a, 0x1d003183e16c0675380e0443506aa5f3ad12468b6917a9f73c1d50721b351ea19a806e699a956ba6d3a2651e3e4363da574a2145ff5041634f8d6fd7fb798dd8f8000344110d4165d001f27d0c7a9f3c1d50721b351ea1, 0xa0a4bd008d310e354003aa10e21c00063e800f85b0221a81206a934033a9c7c2facf07541c86cd47a866a01ba0a0392f9d68ae345b48bd4fb34cd4ab5d369d078f90d8f697a4a6520bc6b7e86abcd6a8dd92d7fb73dd412f, 0xc6064eb47f8af1f438047d78155c38d5dfb79a9dfa61f000100ac31063540074007c1206ab80090003a003e4fa18f53e783aa0e4366a3d433500d8b69a66a5328f1f21b1ed284801c064110d11a8355b4a5f26875a248f8, 0xf41e7fd30e92600002400b4e803b4d8c5df60d81c86cd0b48d5aa4be819e0eaea7d47a866a0198af1f4238a62524bc000480169d00769b18bbec1b0390d9a169198356aca2d474007ce033c1d5d4fa8f50cd4cbc92f42687, 0xb51d1c882b8497a1d3e86320a4c23a45d14c29094b5adc779a7e0e9c5d3b1299e3eec286ebd5e5cc63ca080025e12005a7401da6c62efb06c0e436685a46ad7a003e7019e0eaea7d47a866a65e57092c0c8470d44a7a80a6, 0x9a50f3aa1106516a125e84d0e3c431d6fbc23e0a0a01232631011e3106f4d7364531ff27a855edc63e0000f82a64bcea84818bd001f380d4f9e01c86cd47a866a65e9a50f2b7836df606742d220169d00769ba4660d5ab28, 0xcf075753ea3d433532f2b8497a1343a7d032415ad047dc71d22ede99f8291700f01d38b8c6202441dd850d6eabcb994c18fbae3a4000360903177d8190721b342d220169d00769ba4660ceaf4007ce0353e78d47a866a65e, 0x3abd001f380d4f9e351ea19a997a6943c033d515c24bd09a1d3e9052a63a494f50077e823a79ff4c4c1e9de99f83c06d8e8319e02dd0e900054c978480169d00769b18bbec1b0390d9a169198356aca2d4747221d001f380, 0xb581c025141c0375dc39670007d7b61410007d42504a0000d8240c5df60641c86cd0b48805a7401da6e91ab5497d033c1d5d4fa8f50cd41f03a4eb4578fa11c1d9291f00002400b4e803b4d8c5df60d81c86cd0b48cc1ab5, 0x1867811d502cd95bb6d0803ca8ed1616aaa630c0003339e162241e50003e105ba840277c2400b4e803b4d8c5df60d81c86cd0b48cc1ab56516a3a3f4007ce033c1d5d4fa8f50cd4cbc92f42687032414eb6fd8ff15e3ede8, 0x7ce03aa684d0e0e4366a3d4f0e60e1397afe7ddacba2984e0000f8cf0757538390d9a8f50cd409459ca983488682c1b04818bbec0ce85a45d001f380cbd34a1e00e017a6d94274b51a13438f10c68405356fbc24a46e938, 0x20a3e105ba82ce54c35c748ba840530a4ade37494a3a6b5664358002ce3e01a44309002d3a00ed363177d8360721b342d2356a92fa06783aba9f51ea19a8064250c3f411f49c0580d79b03580006910d05c2e0903140cf40, 0xd09a1fa010506882cef9563df10dd45d7402e1f58825c030e44017f8fe30c001f504a0940002104a094000480169d00769b18bbec1b0390d9a1691ab53abd001f380d4f9e351ea19a997a6943c6516a3a3910571a1343a7d, 0xa4660d5ab28b51d1fa003e701d532f2b8497a1c82ba82a8cc87c05570f75c6da534b453ceb47f1f0003a00804bf1fceb0f80001ac1b04818bbec0c8390d9a169100b4e803b4dd23306ca2d4747cf075753ea3d433532f24b, 0xcf075753ea3d433515e00b4e803b4dd23306ca2d4747e800f9c0754cbc92f439051f0ff6eb71a70e3563fe453acf4e5d0db1f00033c1d5d4e0e4366a3d43350358c35784a41b04818bbec0ce85a45a112bd6e0169d00769b, 0x18bbec0ce85a45a112bd6e0169d00769ba4660fa003e70197a6943c6516a3a3f5457092f439057fb75b8d3871aab9a3fe45f4c759e9de99f854c6d8e814c633c05ba270000358360903177d8190721b342d22d0830d2bd6e, 0x33a9ceac7f8af1f49787030a30c000480169d00769b18bbec1b0390d9a169198356b9e0eaea7d47a866a65ed0818c0cd220d630d2bd6e1f04e1d4201f389fe9dfa60d60033c1d5d4e0e4366a3d43350358c35784a41b048, 0x1da6f7d836d0b48d5ab28b51d1c886783aba9f51ea19a99795c27d20a30ceb1534044c12d4748bb5b8508a443775c618007506b035848d0e0e43620161402d3a00ed363177d836d0b48d5ab28b51d1fa003e70092f51ea1, 0xd0e0e43630a18a067a003e701d507c9540169d00769bdf60db42d23306ca2d4747cf075753ea3d433532f68420a75a5d2f9740bd6ebb87c02200bfe452723e00006b091a1c1c86c750805850c5033d001f380ea83e405a74, 0x169d00769b18bbec1b0390d9a169198356aca2d4747033d001f380ea99e0eaea7d47a866a65e497a1343905750804aa0f961430c1a6b11f11fe3e870c02e1eebaf5740be65d6fd25b6b0380001860d221ba8403ac435848, 0xf40768aa80e0001c10586b09002d3a00ed363177d8360721b342d23306757a003e701a9f3c6a3d433532f4d2878067aa24bd0fc687c8f27fa63061efdeec54d011da14c28494c755783a6b78e90017a6d677518600035848, 0xefe0f80000ecf0754ae9ab4cb57c1b0000c79e0eaea70721b351ea19a8067a003e1e29f407036091a1c05e8418a92d3a2b8d37bef2f68570134a91f54878ad4c186b0e082c74a012ec3c3893071efd43c01fe4c863048a67, 0xdf60f80c8190019e0eaea70721b351ea19a806691848f2006c685229a7b1c0c80001c75405806343e442400001d9e0ea8c500c57eb003e0000d8318390d8067c803ea400d8000360c79e0eaea70721b351ea19a806cd4cd3, 0xe6a064001d5d4f9e01c86cd43a8e6a06303203bc801b06d7b14680e000064076783aba9c1c86cd47a866a0c5cbda14035de01c0033c1d5d4e0e4366a3d433512883618a0672f0190000e4366a3d429441b00b4e831742e9b, 0x3f350d1b9623394b144036000007239dba3da1751996366a76965a14f00e40000ef21a8f509238ca0dac4cdf4faa005b380b5c0301b0000660300600001de43509238ca0d9eaf47b060d80000e246c680cab1f1e0d800033, 0x61a8751b62f21a14240639add2478a7d5002d9c05a50d61b00600c000004d9992247ae753d89a396813c06c00003a9606b000005230630000382404800099546d2c0900000746507c00007123f3439c0dd1ef21a141b039, 0x25a0000710520a00091809e8170ee174920a000070d71ae000075a21f000363c30ac23dc0000e1d23a4000c2e6e3a4007692eba481b036000006718360000c0918360181c074e920180000776d1d20000751e0e00009183e, 0x4528acb01acede9226433e3346569beb053fc6aac94f00003ae413800082fa0647cdb587610bdd34344110d4165136270446e7f2914a2b3586319f125945b48ae76f491320ca8c6d615678d130000cf19692925e000075af, 0x1ac496e6cdb8686cc001ac318450c28000443508292f417b085ee9aa49d37cce471e2e566f6b3357d0336d611a22c8dc13029e111b244b2ee54c929543188a8b380035543caa0004162f6926b3d840886a0d13f1f289c369, 0x1e2e566f1ab04435059487896848bb9532a84948a1ea450572f4d3712e35ae69e500082f239051e2e566f1abe819b6b08d10443505922a457f282244b2ee54cd99545cd1d4ae0d6a6e77c001531a20886a0b22c28aa9bcc2, 0x8e95b3bad252b94de9b0b93be001d50b9172000110d420a4bd05ec217ba6a9274df3391c78b959bc798d5f40cdb5846896730a77cf28443f0dcfe51386d3ee8f3cdbad8497ba954a4acf8ae201a6c194b38001a261723905, 0x1a82c8c29b33bcb9a9b95c3660000749a3ca001058bde9a798829ab1e391c688221a82c8dc1853bf23643c4b4240ecbb9742a79d43fc4313c1703e9df00082c829abe8191f36d61044350688443f0dcfe513821eda7dd1e7, 0xbbc4bd059673be6cc227ca29e8ac981852ce0005ee9aa480886a10525e77d05e471e2e566f6b3e9a6af610d116512c1d9772525d0a9b5acea1fe2185c0fa278f29b3260d909298c984584d98002a791c828f19bc6ac68822, 0x56062c98000416113e51383b86cc0000eb8a53c000bdd3549359f4d20a6ac78f40c8f9b6b08221a834497a0b089f28a7a2b2606149800017a0d8380e9d85a6a9274df3391c828f125ae566f6b3357d0336d611f00886a0d1, 0xe968ad171767e3c48d68002eee54110d41a2ea03d9d42525d1ad229cea374be9b300059c5e8360e03a76169aa49d37cce4720a3c496b959bc653a066dac20886a0d126053cd9ba84027538d1fbd63a836d22926c06305b05, 0xc8e4147892d72b378d5e6de80344110d41644c2259772a66cd059ad3a8494ef36429e450980001a20886a0b224a7a9b215c1e8359e99de0005dca98f10443506898ce966b5151761e062caa05c0b3ec83e9ad001c30d6ba8, 0xcdb91c110d41a3e64b3930ac06e097a0b3be614d69b35e4cc10093000082fa0647cdb583610d1044350591532a8d690933e25321eb62015e0195fecbfeea572929b30004507a20135a000b38bd06c1c074ec2d35493a6f99, 0x1f077ba01df00003a8e9de0000c3cd01b2ce6cc00167c8fd0336d612ce0001f04818059c0000c17a0c01b070c8fd03368e9e923dc7c0d7eb8c30fed6185a4c00d9300002f41b070d35493a69e620a6ac7892de803e074ec2, 0x4d0000d54274ce00100f61664cb9a0112ce4dfc15c00834561bd1ed56562d32000403c68c9973862d4da01124b5a08ac2d9682b292e0003550a12d0005e2c0339246000bc998201440000075c33e20001990b5efb2c85800, 0x44054cd698517a54351ea10443505912b44264d00b32602aa52325c65bc34ba443cebd8579e824c899dff268022e71979130fbec84f366c572368a0c16f59c9bbe73ce09a8608006fcde9c2b5cce58adb5a6a0010020d260, 0x886a0d1326448cc3914408044997322265dd711200024f8fc43595afc49800228669d8a200000886a0d13266b5100c175044c780354b85ce21b42d7fa09e0b411eb070608001e10c580a464b80017faf025244c000d1, 0x490655eef6f2240886a1932230e8e098639aeef413af7b85b0e110302ce500b00051a445fef754d46ffd312949a0ec88800edeeb93500022265dd71110008fea3264000a37b49bf32fe9894998077dd526a2000003a31998, 0x7b881cb6bef778cb4a912977ad68b624333706b0119902c00027f4273c9a0cd80035586cb6000402448c9f0dd7e5cdf7aca333a08a2b31337c8660207532f50a28007ba64e1d1c139ba09ee1c228ac65ca431e1a444006b0, 0x164445e9f1a7465cc897756842fcc5c871c7ddacf9110008ff1111200079d4c7ca2220026b813a864486898517bda5469f13295003728004435100b324cfc69d1eb0441dbd2456e4c8f74ca816222f6ca2c43ec24058cf21, 0x22200146953ceac50be9452da0000746f28a0035196717a42eef9504f76166bf690260f86028d3e26514454050129faf7530dc77c110d41a261460d4302cea1981143352fc88d6e3306fc888007516145eddf2a0344110d4, 0x572fd4c13200044cea035382000a9a8d6285148797d2525d1ad675336001401776d312e2c9293f02dcb68002cfda75190b0260f86028d3e22f6ef9504f6a22a0280d420886a58522282d969293f05d1ad16d2ef12e2c8b7, 0x1a9a875181307d500b6a8094e2f43710b3be43cfc174cea1fe2185c0fa707105432c26fce1000adc0886a0d1264668090357a6bfd70289f2f6b0b0800adddbca9fb23160886a0d14026b19971aec28ad171617baef4cc932, 0xc4150d96f0f3308acee16031830d2412532b36f587c3222003509133a83c3583a83f7c3cc61951e8495246d22c0708000221a804ea06a321777c68ea107c5b4cda8038512e2c8b70cc7e08932d75178cea112000d6868822, 0x3bfd02c491285a0f824288ac72a0789110000397b9120000c088c2dd6e59c888003664c3c86a3d42030110d41a22f4181df5250c144167ed204c8583ea8177c602800dc54146ca74f7d4cf8f5e2d0444b6953336448949c2, 0x2263c0a98d1326970b9b2e680544c5b4ef6596d218002263c180a462a6750e09fb751dc8c625c244495c9ca29f2693d33db3820006174545c003a0647b067c5379600004c3c81112c5b1cef9110004c3c86a3060447bf8f8, 0x886ea042a01896c043d9741bb9d42f439838f5d2e0001a20886a6a1d46e54b69532263c736cfd027d03238b23263c1809c1ac090dd470d65acca219293f05d10f6e310b9d67caf324ba0a6115c5cc65ce1bdd4b8000110d4, 0x44350593a8e1a75199443ac13610f32d35a7e0ba4c210b9d4ae2f35cda08cb9c37ba6b4006a1d46e54b69131e282d6fba810a80625b0121e5f4ba6754d800078e6dbe391f51ea104435068dec72a44cb6a5c0690b905adf, 0x61b1cef1603566b4d680022267098790d8e77b36f4945c06ef880c17ba6ba0647469e1f51ea1044350688f14b8a36009a972a44cb6cdf2a7d79360f06026b521d603f6708c66e31e84967d9ad00054c78813cdbd03238d1, 0x3f85717ce825ccc14e03dd0fc0007a1256c870c00573d42751d407e5fe7eb8787e0015ccea3a89a63c4786b03f66307a1c324a54db9a430fc2fe2587e0006aaba24300128a7e7a6dc69238799538600088f493384c3c86a1, 0xc1670c000f191b12c4f10f0b81f4e00001e26b488f49f0e67098790d47a84060d1044350590bdc8fd033681345c06ef8d739a6973af4010fc0d21720b886ea3522015bfac5809fb10b6336d44b21e840ba67507e70e0e4c2, 0x28a26d56d6bf75c3cdffa749e70c000d1044352a06a1d460f8b68f19abe6a53d8917b0053dd6233644c78301ea65a146953ebc2c9d470d3a85b221cd7182700429f84c80ece19458b226c4f24fcc66fc5c7af182003b8fa6, 0x38535c7a18c3f67f00010f0fe5d33a9c00015001f16d1e3357cd4a7b13588cd8f02e7ac0a98b23a86b0b64d71e870cfd90f2e99d43fc433802182e07dc57ec8430008971645f8b797fc3cca9694907ec003fd51a7e13203b, 0x3bd0c26af49060123cd4a7b122f600a7bac466fa99682a7d79493482263c1808c110c0d6219c03f8990e198c1e849521ca2385e9c4300001de3d218001e1e685974b38735d548f438600351ea18b312c89eb01e054ec48b7, 0x37e88387ba3456304006a14023c0cd0667a7c3ccc1e73840035183ed427e01dc59a8612253d893186b0c292533536e7e220adc9938d0667a7c3d44fc31863040000c0443503f1113384c3c85401a3a8751f8707c5b4d68f1, 0x1e335600f53f35624688221a85b7581c36b46fcfd90f38110c1a85c02c4c83e93200112e2c8b73f60005ecd5803d4fcd27b04435068929e1e0ed159fb9ae0588a1c300150c1f4d509129ec4ea3d427e01dc5918270b8d264, 0x24a90e6dcfc440922b7161e1e654ee6b0187f0c608001a20886a6a1d465b45e86e1e2d68fd90f38110cb085c0fa584006a317a3c66ac014f7624376a104435068932e34804e119a8b2f4c8792937eb82b70c35124c8000bd, 0x9ab0042427bf35d4eb119b10d792a18c1750cb4cb8162527e0b08160004c3c807e222670435430182f5a478735a3c41f1de86135600d400dd790110d41a3a875196de920c02479a94f6253dd6233654faf2921824c8c6185, 0x450304001f80c86d0430005504a7a81b40fc000d6911e93e1cce130f21a84180162c00f8ef540860a026aca751b624f88160006b488f49f0e0305eb483384c3c86a3d420886a0d10603c43f03e3bd50253c305241b8b6d89, 0xfcd68433a532e82f71932bcc1e5701531e06da5d352c5d3eccd0000443504307e4ca5766aa80750215009322c265c006b10443503f35a500aa1328d11651258a1535086d9584babccd4b173642c200060ee3264002b4de6]
private def sub_c_0_9 : List Nat := [0xe34c047a3fd31879fdd74b2d373e4387902421ce1c43d7e2233ae71174220001ba6d4f68f45787ce2204400001d1c8e1800b128046987910f124698005ffb8c78569bcddd87a18c384002c4a652bb355402a8d460886a0d1, 0x3b8001d42011e8c053e9f1b12a0350960d462cb869c2358cc860c43253d43d31344beda527f80b9e5a408ccb83426c630c8387a34248c80006ad3295d9aa9f4f8d89501a84b0279551a8c5920b3844a7a81344beda7c00d3, 0x74ab998a284974ac3cfaf9bccf77739dc0006ad3295d9aa9f4f8d89d425813c99a9562f55c2b5551a8c688221a82c8443a8402c047a0c8d62770949f810ae95733145093b25d2b0f935a44400026897db4bb557b643dd569, 0x6023d0ee70d3846b1990c18864a7a825f6d2f389edcf5cc93c088858007b45e762f647f0c5a8c178000074703f8001d4332835c3621e63f5e2f155e38b010fc5e0007508078d589957355400d1044350596b13b84a4fc085, 0x1108645e20b3844a7a825f6d234f8d3012e63d1fe98ce964f6b5d67f4ddd694289b9e7d00932b68567221faf317b9f5faab0e30880600017a864d5a652bb3553e9f1b13a84b04ab5009e55aaa8d46344110d4164ea100f1a, 0xe93b0954265356574187999b34911a79018169618130000a05c04ab2220013ea511d8058000300180885e8d11a84c350ea3f20444ce348f0fd24d68162ba6ad32aa856a9e4b001b3bd3554927d5007c6f65892a066aa1cab, 0xce49c93800d72a04cd2807002d974cab510588cd0002bbae4eda18fa851cb116033400140978956580000c228e51c0003345e51e6f9470009940b1ab2bbae4eda79ae1b086f2185002d8888bdd36ae0981502600015aa79, 0x1db292e0003186b00908788629d12e7110c2e917cabcebe4ca20d14860000753145e000074714400014071ad60994ae9534be4a771cf924e764caa48384633175e88c2bc8689c2000dcd1d1e72d26b4e100001d4ccd6800, 0xd8e708eb1c34411502385d25290cb00bd1a3a6da4150c5028d3627417e21c5c886b9e8bd448870006aa86a740005805eaa84b9acc6889fe346ad3208644b10c1a811b9fc14a239a4d800117cab5125107a5cfbc845132000, 0x4165cf8d2653565775cefdf3854db9a5f5084d494974dce63371ba5cd9dd807d5b886c9bb0c325dab873526c001afcbf87a01ef240780001876cd595de9360fc399ce34ff5059730369940b2a8d720c2d3280431f511e9fd, 0x4ec34540b8095621c00280f21a8c0da0b550994066b94d94065587e10cd6b71ba5bcd3eede62e2a72e8db276000a03c86a3e34ff40da0b5509975cb8017ba6d5aa6cbcc9d771a92ea06ed36000bcd6abbaa75000e0095a21, 0x50076f63a763ad1502e9624400c1541c328e580688b247a2f4a832856ba6f612774c893d44a7417e2e4325cff4c7d3042640000393ba7700058b63d314ee000075c24ec0000626502c6acaeeb93b6673c3f49b0621f51a18, 0x338300b0000e34ff40da0b0189940b2a83565775c9db06021d441623fbb1ef0a76500860a3ec2d46580e10bd3ada6d941c34411502385d2538a051a6410c8945fc434fe0d4438003558553f8004ca6ad441fdbc20335c95d, 0x253b8e7c9273b28acc64aabb957be1887001ee915d6c4560035c9db4be164eb4545040000da65356a0132288bc27f532000036a005b1601e0994d595d061d26c1da6f20709b4929dc6b82f326400054c699c2000994ae962, 0xd720d21744350c4a4fc0dd6b4e94bfc39838f5d43000d724d12fd053ac21510286000994d5a88bc27f542800416031328163565775c9db06006ccd02217a3446a69b10e80478264431f511e947d85a8d1a150b0769994282, 0x4caa00d5de17508078d0221a83455470d66510d43a5f6d275b7e9c34409d43508580b73d0fa8c53e001d43325008078d0221a8344592a8d724a4fc35a74a214eb2e62a6a11e71357bb2ea4aa870006ad329db2bb57dd4201, 0x10cd69d29d62a64d4db4ba50c00006130036a005b1603340886a0d110e9940b2a83565775c9db06157eb7d013fbb1ef0f4950d6994f87e10cd69d29d62a64d4db4ba55800132a80357e42f0f49d8e2d8b00304eea7d4f800, 0x2c02f55c0221a8ea1008d15509975c87e10c65dad08574a8d0b0dbc359b8ca9de636ddda5d4d0c5c5840000c26006d400b62c06685eab5d360886a0d110e9940b2a83565775c9dbe9a541ba55fadf407c86c7bc2a194f87e, 0x264000066b95002d89801b2c021ccd28655876cd595de9360d3281606169bc81619562f55ae9b044351d4201550a7d4388826497fa86d3110003a4f873386acae80cd7276c184d39bc9f5405a6f21a144408800006d400b6, 0x24e6b3719d945649c0000c26006d328163560c140285e92222d36a31100015600c26006d400b62c0668110d410eea100a6502c6acae9db061d26c1da6f202209925f2e858494888000dcf5cb5a74aa7b36161001bf55ede6, 0xd360886a08775080468aa824e75b7e9c34411504285d0c821b69cab4ee3d1432bd0953e6ee59020c8adda927000ea1008d14ca6af869ac6649d2218b943f73d46011800a18003a8403ae4ed9536e697c2e8852525d371161, 0x1a821dd42011a2aa0eb1c34411502e84a4fe2fc32086da72ad3b8f450c128003a84ca6acaeabd0958227cd9020c8adda84a0000309801b3342f4ed9ab2ba2210c6c2b06ca132816061a8ed323d2a1f511a6c72c5ae4a3ab5, 0x3b64c00d887334ea0110bd1a235044218fa88f4a3ec22c48d0a858324e1292f9292e8584d66e3c113e5159063b2128001272ba03044218d849940b030357a8ed31dbb064c00d99a17a8f4a87d4469b1cb16b928ead74d822, 0xa791b51477575023dfec435d0c9108800ecf2e8c679fa783a3bb0f0422002439da142668003733b7ae4aecde55097c94b5a16521d730883b3dbca579f7352ebb392700019d08888001a6ca8328bca21c00265356574066b9, 0x39e76f25e586e027f29454b7819c000c64ca6acae9db47aaa35cada6e6e1f2e2e525249cad14a44049c0000e8a2528001296b4dcca99dbd725766f2653568f55404459e49f5e19a110764a521124e001106b94233f1cd7a6, 0x5689a738faf13e1f85d44845f9d7c9fae1a262dbf0d000012bad00c3b7ae4aecdef0ea221681b3576087ef7feb89951eea155178843b9017ba6140a408c2343c99273ac8822a44829419c9484444a0d2218670000cd1f867, 0xd04d03e302fceac78c80a7900528001aa05e0bc0043b05e0bc0042781b0421502f05e001fc02f05e0035c929ea097f6994a0003453488b172ccae728911f01621a8c43e49c0022006882c2344375022500929d62299128a7, 0x1e05283f1b46b4224e997344fa0be367514f10c1ac7c7ba666b3de43a8528000f017aca1329ab2ba76d1e95056ba6c68993d7275a2a1f814c9a44fa205508be241272a83d06b5e9a797936994a12e452b733c3a76fcb9a27, 0xefe9951eaa8060758e1a208a8340222693f027ca528145f123c994a0000335c95d3b612bad1ab9bde1ec11d68a8a2216f7f4409951e8fd0ce0c1541c31a0110fc0a64d206fae6a117a3474dab5108541945248d47982c909, 0x39e001b9e5c95e53134800d7276fad9cff1073c001cf7a68478d35aec7d88e780001d4d108800f902621a179359ac1d47125d10321628c39e003dd1553594f01afc33200003384aeb4030edeb92bb37bc3a8885a6aec10fd, 0x50eab18c2b10006abeb2ac0006a9e528700110cbb70d11e5cc4c211f3f4f114776350631c99224d2001b99535505775c9db4be29b5e1daf906e4e7c4311e260e821135bd6d0914c3186b4006b9d788bd101db321d6ce7a69, 0x2ba76d1eeb99bc6b494b5a441a85541daf90220ecf6ff109a558f9f39e844ba09886823cbc9acd60ea009712736fc6060fe3a4e5390e382b273c00373d7276d7353c450ea01a812e24ba1f8b24cb853272434fab8e3e121e, 0x1f2100ba8e24fc4e940c800261250045620002e9761e02ad7407d4d2001b4ef839e003ad1dbd725766f7875110b7bfb73088880a99abb05d7132a3d060a052022ff268de3546135a73c2e9761e02ad7407d35a001329ab, 0x294dcca9ada095d68061dbd725766f7875110b4d5d82efe9951eea1550111101ad0442f4688d4d36210a81cf2e91a894b5a5099b1349da110767b7f8856510cbb6bf2fe1ea0e1ad001f2158f1a024bcb582282f37a7baab2, 0x6910f521535505765d2115ea263833a080abf48245f8b5b9cabd3c1300014f20b750807588346e6aa35c9296b45684466c76bf18ba76f2998e06a4ba044be7cfa818c2e829e3e2dce530002a84ca2105ea8146e8bce7800, 0x40273e350670ba19c0015d095d69329ab01876d1e9add7337bc3d82294dce2a7663b482ca9ada0cea22168fdeffd71540308d45312f8d4044a07a3a408c2fe4dc8986b415572b90d36541945e40ce003e420b75080758c2e, 0x974630db2e6f9263ebe14c00054d3eaa8356d4a26b6436cd96552117fb6ffcb94c000ea19e5e4ace750a50004be5d094a652ba76d05961678376b3a291300002575ad426acae80cd7276e6f787efea221694a2a66b505ba8, 0x8078d0657fb739449ad001ae4888bd550ad750e9ba48798ae9db357609940221a83453ea80b4db08a9b734be4a4ba35a74b9b04c14a298805991b101f10cad0006e6a20221110443512f9296b454c688b25506acae94c, 0x4406c5058d01124a43f5089564d0ad0002220886a27d356a02d28d12bb609440443f0218534ab45e4d2729b1751c35009ac887c6bdd22b43e49ebe43f44489cd8800510110fc0a64ca6acae9ad1167d026dbfaf8ff4e81b1, 0x4fa6ad405a51a2574edd82511b095425f6d2758e1a201121943f5ceb1b2ad17a892686c42270d66510e02a1f5186c40050876aaf5159b1001ae4888bd550ad750e9ba48798110d42ba76cd5d825109f5405a6d84568eb1c3, 0xcd8531009ace345ce1a21136c6c7cfae62980038674f7ba6f43e878886f375f87a8386c4006b92222f5542b5d43a6e921e62ba76cd5d826500886a0d14faa02d36c23624a4fc14a5c6260eb098000ea100f1ad72444110d4, 0xd85d246f288b044440dc300442f468da51a8b38ad0984165312fb693ac70d1004410d2ad1793435b394459f411b6febe71a3a0ff425000417ae4888221a83445915d3b66aec12884faaa0949f82e8d69718443ac76be4153, 0x4be0eceb1452b4000073de298000070030060000080300600000ad71e6000008f313000018740cdb57d469053e23dfa4867000030ed95d35699425740cdb57c25000550994d595d019ae4ed830095a87ad0674faa005b5a6, 0x564804b61ac665c68b980f887d84088787381f5ceb75d05809819d486335da99351ea969e082a01e001ad20b3b7e6bd6b344d25cc782ff5c17a69d897f4f672d656e31ea25e9ab2001b13890f0887afc3d17f8389a40028d, 0x1a9ae4edf0d298568d633288621494974ec3125ad1d6ec454f362840fa2aced7a0f75f57d3f6f7ba3d4d83af7b84fd76a6d1ea0011fcee1ea0005eb28d360886a1501a264fcd76951bae50594c2b44a4ba35a74a758a9e6c, 0xf35eb546f693e2cd35ccd42c275b7ec5728b4ef0e06a421dc6c85cfedf5b8f3bb5564001d420117aca34d8221a8540edf9af5acd35c8f52c275b7eabd8934eeee085ee21907a8004be4a4ba1612c2001d4201e344ad10822, 0xefea486a221f2003dd4201e343d55970d298569994432525d3b0b5a74a75bb1153cd8a103eb9d15796d5daed6d0dfdbb1b0a77e81140bfaf99918db8bc4800c007a77baf70d81b000196936b8b6ec5455d800750804ed848, 0x4dfae4ed830ed3e6bd68981e67c66a0bd6505407b5685800002500cd7276c1806700603c35a7d1d92a001800ed3e6bd6d6401e000061db0ce12b5c83051a123b4f9af5badc4c0f33e33500182217a34495a18d2acd363c30, 0x3c668a8d252d6823ee32851d0ec977456700d6185887582f20353f45080004a019ae4ed8304dee54359a9a43d0336ea14ba06e69d61f0eb08000c20669752e800094030ed8300069bd6006be819b4829f11efd2401800, 0x3650905ba840250c949f82e8d6842c4b2ee5f73a9fa00048c110d41e276f5ce6d9a297c878578a850c006b9cdb404918bd329a6c110d41e276e68c0151a347a01424be0ee25c748a811c2b97613debc5c049a0d96ca1942, 0xcdb344221f86e6da4a1a012ecea045f1213c87f31a2208a2e113829f5ff1916e7557c114001aa0520a4001260520a40016285b585158002460886a0031e2b08061dbd739b668a8d17bd0025030339e1e6f75a4686a50c25d, 0x9a2a345e84a0611d22a473171d691a1a928e8612e81bc1e50905b2d2527e05b8b800000c918bd329a680669b1e276f5ce6d9a3007a07d4ac3da00d9e654e1145c00008a82dd40894024a4a184500048c110d41a23c4edeb9, 0x2463445e9ac0227529b9432b9dd692a340000078b1430004a5ad123044350ba0031e2b08061dbd739b668a8d17bd0025030fa88612e9624686a4a381b2ee50b3a97d284000061dbe819b4fd22b1ee48c110d40063c5616b9, 0x9a30054684a06050b50f5aed1486b09e62ee06e16953ceaa9cbe87f2941122185c0fbec8c5a3413c806469e5e248a5f89d93bbdbe064001c40111687f00054c918221a8344591dbe3415f7e9737fb2351a035468000a9a8d, 0x1e729d0c77f00a00c0000e00a0140000100a014000031e2128066b90601fc358489503b03f80058400c7880cd7276f36cd117043c3f87f0004a5ad123044350ba1f801876fa066d3f43dc688b20062f4ca69ad363c5616b9, 0x887afc3d0588383d4001d62a62ac3ef625d03cc000f101e9f7b49f15f0a02d32a80fe0886a20b1eaac85c00001c6443f80001d4ac25000d6eaa3d6ca7efe3f4060054300140000ed2e0300000cd72128018f10ffeb409eb7, 0x21e00094b5a044350eb2842e99b0a9f6986ebe095a211a264f5baa80060c1d470d402cca21f1aec3d883eb9dd0596d632bb594d6176b686546c1bfbff49be81b627116f8b2504055322dc001293f05d1ad3a53ac587360f3, 0x2525d07ab5a74a758a9e6c16e43e219420fae774165b58caeca53586d0bb5bfb6cc585f5954327ff0676206621a98a5040c53201400769b4caa1655d006aa657056ea77e9cbe80045bd84a5000ec4ba0a1000d7e1e82c41c, 0x16e000075cc16e000d54201300032d26d716ddca887f000308c11a0e8a02b4c9be5fc71183543014000076c80940035baa8ed200c1809804464c6892b1a8884028f14faa005b1f10941fcd4da686ebe16079001e2e0a615a, 0x80235110a803e29ecb6d622a666d5b1293f05d1ad1fbcea7022185c0fbec84f638c561fdac3676fedb15b93a16fd84780665fe2e2a1a9937f5b80280001d2745c0005f62620c71a024ce4d62ca16ea6418c03022d4d51c0e, 0xa12137a7d1d9eb26f4a8f0fdfcd5d6339f0b4330000600142403e0e1a8751f90f5818d3ea80e921ac052858600300000eb5c02800003061da7cd7ad551adc02eb9b121281f00cd46d88057900c6088c98d1257500ef28d, 0x17a21350816f2058b639de170000180050909f53786617a213d601bd4205bc819cf0e77a6aec716e0001800509000f2f3cc71e0313b9dbd721983595d3564c1203eaf0fdfeb1a2f85a19800003cbc0335c9db798e3d3b830, 0x38657542a80504345b49dbd7337f610484a423dfec437511f13fc0517e2e50fdcf5183b0000050601c3c8162d8e7785c0000cc2f4180050909bd3e8ec109a87c87ac02c06c5b8b8366a23bfca81f16245b80006001424066, 0x600145b86b356574330221a834459048006a2142962d8fd685c2804ec4c0edeb928eb1094a5f6d2a08eb2208a83b0fe08644a2fe21a7f06a3b00003000a2dc35a882c5b1c5c1ab4ec198110d4007d68982c425297ceb220, 0xd364c350de5d85ae4ed95d09000c3f0866b474fae46a44fa09407c68a8a08aa67528c29e2194c0003c3648121641f8da089adcf74b9a522f86d4cc88aa1d69ca31d48aa5180000e21a4340000121a4340069a36f4b086800, 0x2123c093bfd2a83d29efa6ee3770848004406acae8b29bc219401fcb4a948b6ba8402ccb8d06580b7394616d001695fe9ade3422c4696d000198688221a83b216c30440110fc369060014e18bd16e1acd5a7665006d6700c, 0xeb46acae9db3f0122b1d8285a110eb220298000330bd16e0c00286b3563b21827665006d6700cd364c350de5d85d6b5c9db85a574868221a83445904800670d100443f0dcdb494c8907f12956e11f10d0f96d8d4a022a282, 0x3f9dcc9a00001d4d4a60000cc0886a0bd06001424003252b10a626f4fa213d60840001985e9290060886a2c4019a6c028300d6434987683cdd34a6749690a9ca60000cc2f4948030443516200cd360141810d0d64c3b4292, 0x3184d05e13d7fb5a529270f4d1b0be0000600145b86b01806d441abe927c6c4866044350386a3006b103f2e9090577c3cd5500673c80d1108da4e15431e86309a71aea17b05eab83bca4b5090d164323c03fd3ce5a52953a, 0x4c86e9178574a52004797d00001418070f205f0b16c73bc5f0000660443500180c58806c028300e1e4351e53cd8211b52271a2da45b86b356574590bd090a20ce787e92d226a9f1501624e15ecea01fb8d1baa86ba4a60f4, 0xd04345b483000a2dc359ab2bbd689817dd85a8ed31f1500a08eb0f038715053c43025b24d65cf02306a000495187b53bd8f3686d5ee982000198110d40060c0028b70d7d68982c4d8e58b5c9db108da8ae8d1164863a807e, 0x45f2012908f0c8000330bd00a0c05b90dd3749149182d7276c110d4108dab410d16d21acd595d16412001a3d9bdd73c38fd51160ad281b85a7594115410e70e2a0a788651917c804a46eab7191001ae4ed8660443504236a, 0x3b7ae4c1064d43a8fea13050006d6226416ca23a807e0ae583a4ae937452536480e1a190001820cc2f74deb93b60886a0846d40c0028b70d66acae90d1a22c824003a48a48c8a80b4c2dba48de511608eb449088190431ba, 0x252da92f86b356574688b209000f617491bc5f7a807eb046e9179d6900948478b600076c330221a8d6894a5f0600145b86b2ba34750ea3260861320570d470c42000ca60c0028b70d6574330221a834459003cd8211b517c, 0xd73a6c425243cdd37598b6b4c7c5402823acca0781c38a8a9c5381b886048b00fddb71245ca7f4e851382ae9734218da0bbaae210001296d5d403f1ba9005800006617a014180b721ba6c32084a48a4b5c9db04435329b5a, 0x16c27a2197611e29d80a521f85814007e2f96243200001d680be00001d470b00001843f07e000d46d68359ab3861a9008f0117b14f8960b122d8000661a20886a0646b44a5b4a5fca60c0028b70d66acae8bd21a2c8241db, 0x1db7b05e9de525d419410d1a28078d3011824d3d30bc7fa94bbad2816c0000601b00a0c03879016e1acd595d091d246f2883bfb1c420000600145b86b356574330221a834459003ca6191ad1294bedab4137ef5e210386a3, 0xa2dc359ab2ba2c8240030e003351f90036b10421f1b121f85c288339e1d74d439aa3b45b1c27501e78d3fd3f8948420000600142400c0361c3c80b816e1acaea88f0f354330221a800d626a3356210f8d890fc672a1ae9, 0x165a8d0c07e4c91213629f178000420660443512f8b7060014359abe927c4eb7873382f74deb93b6345b495d21a2c824003adf355402b8b4da8751f90260cd469ac4891bf7a826c190f3a9e8b6000198688221a8da52f830, 0x2373ca27057342ec000840600145b86b2ba198110d4e926acce7873e297ceb0b6179699402823b7ae7ad4df89270c68b6916400e241fc4a4ff442a8628835ae78c1000198110d40060c0028b70d7d68982c4d7276cae8d1, 0x8922ea218bb036b393cde5d42304007873382135c8660443512f8b7060014359abe927c4eb4493862f74d9db1a2da4ae90d164120018b6d8fd68982c4179492d36b350137e2a2821e00d5218c136821aab8bf10a2ed3a173, 0x651794e1a20d842e82244343e5b7ae46a500a086407e28cd68aa0c800110c1a8221a897d0f8d16d22c8fe25224f5b9fea22901c6cd10c80001985e8221a8190ba084d37ae79825f0600145b86b356673c3f496907c4eb1c3, 0x510a14b16c7eb4a013b4df50451ceb6c21e1124e18ba8860d4d627f17e2e4435cf8907f06b01150c5cc320001821985e8221a8190ba084d37ae4edf301a2da52f83000a2dc359ab2ba1200181b85b0c1671304eda87ad1d6, 0xc843e218bd650b3b4d930d437976175ad7276e1695d1a22c82400345eb992956ef3f2e9088d689b1a9404d11e7f20ed088868ac4d60120c80001800516e1acd595d0cc0886a0d1164120321744beda7980843b7ae4608c8, 0x184c34dea1ed1797a68b90000c0028b70d66ac330221a8344590031d806e1800c4ec424eb1536e697c221296b4190db17b4235bbcba52b9a190000ec0360305b83000a1acd5c304ec424eb0660443512f9296b4a11b9844, 0x3a4d8ba0007d52a0b60007d5628840000c0028b70d66acae866044350688b2006190ce787e927c6c48b9036b1094a5f1082d85d9d63b7b1e21a2017823ed32525007f22a08644a1900006617ad23a48050602dc8686b, 0xb12190330d10062e44278733882dd420106910e1715d044350241db1744a4fc3a53ac5fcb0c39838375eb8ba000190330d10062e442749416ea100eb159262c1a03000a2dc359ab0443505925f6d215fd95cf16cbd45d0ba, 0x2e41800516e1ac060b8036a20060000c882dd4201d621986880359262d5803000a2dc359ab2ba120ce787e922e4f881b1096245d070171a8751f909ab5a5405ecbcc65fbb2e93b96409a8b90002dc180050d66afa49f1, 0x7500886a0d100670e2488908c4a43f36945f7385b0460000335c9db17219105ba84020d22183000a2dc359ab2ba198110d41a21200181b108a2142962d8fd69402769a337ca3961d8415e24c541ea17512dcf10c2d93b884, 0x16e1ac5c80c1084c3ad28885a574ed9abb0419105ba84020d221c2e0cc0886a04808c758bfa5f2c30e60e0dd7ae118000840cc2f41800516e1acae80c3b62e4d5930eb56099469b21bda0f374d54fb094442d525ae43220b, 0xad6bd7129f5e97fd9005000210330bd0600145b86b2ba030ed8b93564c3ad582651a6c86f683cdd3553ec25110b5496b90c882dd4201044350240468d4a026887e3871502e8d02a6014001d653c97f361740fc00018005, 0xcda7c442749108000071ee10800002e6dc8e19e688f10cc000faab90c8000c580cd044ad108221a8344c9929f5eda5b535ccea88f39b7bce44a1bb368cae1180035af5debc06000006198110d11a819105ba8403ac56498b, 0x14918d100682dd4201d62b274142e06910f520221a82dc5c28a16dc445b80001d6c85c00001d22c5b800416ea100eb100a48c6880359262d58013cda0c35cefd0cc57537b9510948478ea3f213faf301b10c00018740, 0x10d52dcaafd0babc8338dd873b445baf5e222e92aa8a516f9e01c0de1c1cd03b386a6fcc5dfba10c001a58bb1760037948417600002e470ce48c110d4cdbd005c12f1d28bbc801b1735bf638ba00003ad88b900003ad08b8, 0xa48c68803416ea100eb1593a08c58221a84acc9fb2cb6030231d36f01f55d886cea2ddb666b6feda023000ceadb0a8e727062dc0000524634401a0b75080758ac9317ecb410463a61f617034887a90110d43279b723864, 0x14918221a834409e6de8191c01830416ea1008462a697c321296b419b5cd4b72aa002eaf20ce2e8d58b6109b0844c4c08c000075cb10800002813cdbd03238300cc57537b951086a6908f1d473f80dcd3ac3e1c33000, 0x4caa3600ea1eb5da290a9272aa0082cde3285dfc38fdbcb1522622bac21163984500011802923044350018d16d24a5621f817a04f36f40c8e0c1176c2e923dc7c0641afd70fe92d20a59dcaa802ee1122c08600003886064, 0x4bba87ad768a42a49caa8020b37bc3a2bac2112399c08861703efb213d8e315c8d3ca1fd14a526ced60ecd6e6fe5edb62e6cba6bca6b940cc000230052462f74d0221a834409e6de8191c018306d24a562086d73a6c3325d, 0x1a22c80183056c4a5ad1c08861703e89e3ca94ab717b5cd134ae5379843582e00000b9b7a06473388ac3f80008a54c230052464ad108221a8344590bdd3464c09e6de8191c01830d73a6c3326551aad8949f82e8d6962675, 0x368bba49df3fb91c338f1eb937809f402462f7368d7d846ac2295308c0886a0d11640c0aa1259b7289b215ca6e35ae694f8686144300086019a168050368bba49dfeb804fa012317b9b7238d7d846ac788452a6118110d4, 0x24b2926d9550b8000f3969a6c218000052462f5670660368bb61013d340c037430cdb91fa07490c9493cc9e685a19c230221a8344590030b8219ad1290f6165fea528ea53cbdb3eaae6b051a124548982e00086019a16805, 0x19802e6de8191eb09df3fa2d8000052462f4376470ce6ac7886608a54c2369a04435068813cdbd00018300370b61822ed85d24321df1af493ae1fdd673782e0443f01ec2cfca2703c3581954a41952414f2f6218c6185, 0xb8017238673563c43304508c48c110d41a264c09f400060c05b787e923a5176a1d47e41624df252ad83d859331c3c786b04a46545ca486027045bcf19845a45d0003563c42295300a48c110d41a22c8928f4944998aa8b7, 0x9453e489fa6d60920ca8850001700292317a1bb238673563c43f846d340886a013cda00c186c7861dfd4956fa49da15b6a32527e0fd8ba0001fc3304600a48c110d4cdbd03238030b82eb638f7adfd255b22e252b102e000, 0x48dc3dedba8e1a6b1994437bb0e90f9cd444f71d7a27206e5390f3e776549de970984496512152b22f000046006014918221a81983f8b6e928b96212956c3a7c86a1f0e6ac788452a7d032383010a2fccc70f4e8948928b9, 0x1c489d6533685268b3aba15c89c293d04f4dd36ee0850000393d0c1000017238671741fc2e0f13562dbc3c4b0cdd2474ea3d4337c428462460886a00345cb1094c59f20114a9993027d03b7a48adc9485c9131e1ac07e195, 0x178214cc70f4a42e4899c11e02dc7e4f19845a442800006118029230443505e17bc8e19c5d07f0b83c4d58b6f0f12c337491d3a8f50cdf10a8b9621298b3e405e86e328114a9e9a751c3596a01887c687e21fec230511252, 0x67c85032800e92198230052460886a7400060c1d408925e804a7f1a4a42d85b00001c2d85b00047f6d85b00017417002e470ce6ac7887f0cc1142312304435068993027d000183016de1fa48e945da8751f9058937c94ab6, 0xfe2e82e013e802f7368660368bba48d78e6110fc2b63bfd70789fd9bdb0a260452a6347e51384a453c32a0167c55092cdb9445543280000bd03a484600648c110d44a453c098bdcdb91c6b8660fe77c228d10ca5cc431ac, 0x17ba6809e6de8000c1806e0b82e84281b59c8bb617490c9130ef8d7a49d70fec73d67e666f0443f0ad85b7ca2701952976f49053ccaeb0e348059f1544384948a4db734220634c80880002300300a48c110d410b91c339ab, 0xc8e00c09ec78603deb7f4956c8b894ac402600022005c8e19cd587f0cd9b409f491d28bbc801ba417b1468130001fc330052462f409e6de8191c181df1afe4096813000017238673563c43f86608a54c23123044350688b2, 0x4de577cd0e70600f8000130d60c0000135740880001307c06c0000524604c0000318a0140003000601723f40cda48c110d408c1983f8132ba9bdca92df21482180f7bd9d255b22e252b10018000cc1180292304435336f40, 0x170320454de194330673e39f035800017db833800016ca03300001665032800016540320002ba9bdca82004406d7b030f35eb52ecd408da8c2e000007a582300001c080100000163d822800017a6c2200000602c05800, 0xd61c03f88500004cb007f000015c7870000015e606b0000174285c0000d81f03600004c3803e00002c1b03600057537b950360881f769d840c022af60b806c0000b7ac170000139501140003e0361102285c0d61915383e, 0x2d5c0c800002d5a8c600002cb40c5001f185e8c117a00001aa41820005e38217a00001e8417800009848090000099d11740000d886ed242c5bd8317200005a7b16e0000281316c2d80000e6342d8006a31940d843000, 0x2fa68e900035c6f0d700004c05a5c1bc000018d71ae00000ed71ae000018131ac3580000e1ac35800001db23580001bd7286022fad1a8000630c54fa3206867c1a20c069800017d4c688005009f478ec2d4632ad30d0, 0x1ee314430361a21707c07f1fa3dc0000546e3f40000b21a3e0000f418a3d47b0f70000150e8f6000014cb0f500002cd08f400006ced8d4d85a8c650d61ae0c074f9af5a3b076d830ca350000ce061da4230ed00002e120ec, 0x17ab12d0000201b05c2282e07e9f14ec49c95800178d10938001ea4308687f2261730f9140000163091300000cc090d000017a390c000314630d31a82187b8d1cf8414848d300002faf10900006e2903008a35882800, 0xcd7909690c1ea4bc3f9301fa2009a13828db68f4410bb1740998a544d138a38c89be4d00000b43251c000032664cc000bc2888e8a3000007a1ca200026b21c9c00000692c9a800f75ea36d13400004f5e13000002cdc12f, 0x2e0095900006fb780806c173508861737a45d048269b8fd60634faa0086151bc8198a9000026544a880001c544a8800003b60a8800037dbc4300806da845c8ba17a34eb705c16c0d21720b76b10dd4201d62ac31c12b]
private def sub_c_0_10 : List Nat := [0xb9776d40662ce000009d53b69f803dafbda39cb40002b8190749606e81703f8f5bbd6a03316700006c321591d276f5c95d1ae3491e9602c3348b100000ae00b080000b978b0000016348690001e26ac6a15d00002cc195c, 0x1ea0c2ef27db125f4b38002ee5ec2297d0000140597b2f6000071e92f600002f862ee0000d8642b37b75085cf595c03fa7d0405a0b680000aa04b40000161b837000036570321591d3da0b10862cf5c26b0632d03c54010c, 0x3ea13026000416ea10080806da84e818230a2982ed4b3160009afc830a000009d5c8e76f43153b204f4c100000a0e41c80001c0e41c800006604c0800303778c080000be4cb68000c859c2206e2dbe687396006c1703f968, 0x6c17350c2e416ed5d4191c3a4d8c599332c51b6d5903d029a0813332e0000d93832827ccb00026a768ca0000c8566a599350064c0023f9fe64c0020b75051c5b1671fa190ac80806da84860803164e113146099664c8800, 0x6dad0b69a403c2e086579b8ef8d01ac75accd99cf923c09e9a13526b4000139746a4001441f26840018c358464ce0002884648c800178c1ccd800026940cc8000362d8b396d2b203c04039261dbc430ba6b43f43256e, 0x6d78e10000272ace0800288730e0000006a88df800664f74c7638f88b298f10aa166f8001f49546d8db800355428db0003186b2551b500006c240c8367eb2921b400002f599b300002cd81b0000038d81b0000006cb9b0, 0x1e0665ad1c4342704e01cca7426ce2000026844e60000366fd993dd16d3481c930ede2185d0ac8ee9235819506deb1401996b4170db09ba74700b81c177a538ac26a3890eaf3dea79a280e2000384b50e2000384538a7000, 0x7bb9b0e618e0238e221bcd63dafe0e1c400006fb78861740d8cd8f016d3481c93028e2f5ad05c2706526e9b536ecc8df3ddad663b1c1c402310de6ebf167072fab1e37c000dff6f10c2e81b19b664f745b4d20724c056477, 0x5107d0fa00006ca90b60c859cb6cd20100d82e1810cc65c4315901e0e7b78ba260664ae53d17ad687e8e9d426b4d87ac3684314061d0144d8cd8f02e66f8e20123e838e21e6cc71afc3d20f7ce6f8000f0358cc89efc9, 0x500028e799b06a3c221f723a3afce99d5219874a90000360201b7ac500028e79473a87d3360e3c7083cea8000360201b08616deb0da2809ba028db9cf3a8000d53ee3a6000a22003a2000a224739e0002e5f1a0266c7d1c4, 0x37c001246b032a3c3b7a28eecea01a8793185ce21e6c245afc3d3b073065e0e3db0e2c67a13dc0f4001c99a4e4efbccb800037dbc040360b9a84430b62a45643215c2ce03cb68fd3022ea690666b42f4cb9be388af0d87ac, 0xafe4e05647736eaf371d6936e000430b62ce5b7b78ba260665240365c1ac0ca8f06b4570326a13606d09b4dd2e78b8da9b736ccc84dbdd9965c1de908c706fcdf1c03aa704a726a87473573bdc36e00001c143aa000e138b, 0x2b2190ae16701e5b47e9811753483335a17ab80a38392606643d1b7388af0d81d42195fcdb800037dbc430ba6b42f41b2e016c59cb69303321e8acea136e430d82bcdc75a4db8000362d8b396d26019bb7886174570ac8e9, 0x50051e6f87a0000140c8190000380c81900006ca900806ddbc436a136e2e45d2e01e02f5ad0480b82d8335e425a4307ad640fe4c15e6e31fa6643d56cad756e6714736b37ce8a800141e80001b2a5dbc040360b9a84430b6, 0x6910f5276f76b5b8040360b9a84430b62b2190b399301f7c8b68fd3022ea6906628e644dbd7f32c4d8a36dab207a05341026664c0020b3167409b127b7e6dc0001b0100d82e6a110c2d8db87a2280645c5e41fa19ca8cd8, 0x417dbc4300806da85d4201f3864c5c8ba256198246b185c0d221ea476a4e6b70b628f362b6776317b6accb14042750d4bdd5f262c000033a875000684d0e2fc9614b76b16fd423b54875000021de7b001080003682dd442e, 0xbe24d0a917e0002f0bf15200004ea193400006c040360b9a84430b6edf5b8a907a0690b905bb5886ea100f9c32634c5c9341742f495866bc84b4860f525e1fc981991fa200c5cd29bec506466c89c0e84e3e7bb07a03d000, 0x99c6d4e8d6b35a4e0ef95236989ce09e91582c8d0c7740532c4d9ee0004d409a203d20005e2cf3be00000e343ba0002e17e3363c1ad0b69a4218d6993342630db13d3b80026b9c12a464c0005c2fc66ce20fa2a4704c5800, 0x3557d0fd0002535accb1df0aa7e00001b0f45640780816c190b396d9a40e41b05c2b94f7d3181d42218c59ad3b86c0ee90c3dc7700001b0f5dc43200806c170ac80f16c59cb6cd20725f8cd8f06b5e9bcf9810cc57074886, 0x751c4a062000002f0ff1fe000510790f20004a43200806c1705b1672db3481c97e1fa218c99f83f6630fe13d3fa54de98a6868614fd800288c28fe8003186a49e9fc0001905b167302685009f412254cfd566aa477cfd800, 0x14c154c29df0974063b8f21f45d9e9ec5d887f899bf1401f171c1bf35e6f8ffba13aa83d3931b31ae7d11bdf0d01a0003a83ee0d40971243db1507c0083507d07800834fc78eba883683c0008f88680100b32e3501500000, 0x6c170ac80f16c59cb6cd20725f8a39810cc3f7508863267e0aa9fb402ea2cc1dfac66713993d30a54c531fb0007f4d09fc3f60009480816c190b396d9a40e41b05c2b94f7d379f2fc604330fd1d3877b89fb39e7d0a9a5f, 0x11f10dd4012e24fc6061ed3f88750f8004025d908a1d00087b89012422260f1214422001d41f7025c490f400834c6531407428000d51e23c40020d2685b101a11b19422001009ed008a1d563183f80000d929f4de7c32008, 0x13e15425b878eff3bbabfd751c34ce916e9f10e028af13dec912c715445a54e53a3b400004923d09a1c5f89ef6486a38aa277a369128002a72e8dca220002f0a2387442000e79dd99c7d0da9533a25190f8a67a64cd10000, 0x44b5a63ba7e26fee89e84b2a72ea81a22f939145915e9482867a0d8efdf205f800e18ee771847ad31649e95397540f228a144a00000a8801248f4ce6e2a15bcedb1ae18ee473f9a307d374268717e4a51113d90f5a4ed7a6, 0x41efbc77b1b2439699f868000708778ef0007091e1370004d55892300004e240f90000385f8bf000007c86992a002750ea3d0aace80f0c1cfe68c1f4dcdc48f4268717fc69855ee1f35bddc9db4327e54eb1a4f076b71847, 0x2a00000d8640100d82e07a2b203c5b1672db3481c97e28e604330fd2b9a844353df3fe98ee1290d0430d81fb39eea110155b30884efd0117e3e8bb3d3aabb1041bf11f21e4a98a630a48c99a7337e803041be3fe4dd461d5, 0x2da56407cd207262c342e01e064c2e17e342633bb1942702f5ad1810cc57074ea110d33ab59df2a4af0f49b036c541fee271591dc4de911c427052e531c4000d0c431c5d85e091b1d63047100000646c8d8000364d893d7c, 0x100d9700f016c1e8b396d2b203c324d207262cc985c2fc684c67766b451cc08662b83a750886afe7b8716e33606d0db1507faab7ba84b23789caf19999626c71000178510e495e0004d63691b00006c040360f41905b167, 0x4487b8000035ba770001be3abec8067af392d709468e447a3db09da000709c19c9000298a989f37feca1664d14060c0001b0d0190040360b81e8ac80f16c59cb6cd20725f8c0ea110cb80780e22186c15e0bf1c40000d868, 0x3f60002a95344276b1c1c9f5e6f8ea92927488daee75d22dc49d0000aa88494b676b04a21a9fbd22865bd93a274000e1384432001b89eec9c7ec000bc7107b8001be3aa884949dc3924a3471eed22d7511e8f6c2724000bc, 0x3f68a11022227a1e4ce1e9ac6548fd8000364a4ac80f0100c0a9a5f3722982a9853be9ceb1a22000687bb18c4400000d9292b83a4040360b82d89c1943f0658530552a688425c7755a23e2198315e4e84f79c1607a6aa95e, 0x100d82e0b62ce604330fd2da57350a24afe432cc22109689841d553f45783c9e93f40000dfc12a66e4533d326687cdaa159ba32112000a02704a922200006c710680c80201b05c0f4564078b62ce5b6690392fc6047e993, 0x7463880001b0f40201b05c16c5643216701e5b47ecd206051c1c97e0d0388fd9cf750888790fa2edb10ff3f13f47fcf8224f84894608680002f188a250006ab98a2400073dd46c43fcfc71c1bff847fd0f1ff000ea094864, 0xdc67fc0001b10c344fd836091a866b4d91907ec0067c3f432084a6520a7ec0001bdbf9f0641fa000a007127d1f45a0710000263e87d00001d46c7d000036321400d30b9a845b07fd7c3f5700f02a3e90335e42195915e6e3, 0x25e34c1b05cd42218a38393f7360ff87fd7c11c64067450b823b9c38b37901a90d8861e4a9e6c148273489ff00004ce19c300006f508b91a6170430b61c44166ffac2d051d5e6be3267feb1ae03383c3bb0e20002d8fdd6c, 0x28991513800036883bb13433854ab1a2000006c948d30b84e0ca56c32c2982aa2114635556f9c11e4ea219833fe0000d80806da84340b909034c3d05c10c388ffcdf4faa00640300145a0cd8f0f48744710000362f5ad0b6, 0x88646c47f9745400100da9bafe711480000afa8ff8001c44a4340b625e0201b6a11721206987a0b851c1ccd80ffaf8c98671fb7908610d3fe8a1d42202ec3c3e1d984423547ca270f254c53123c71f08a53e130864c000bc, 0x6da84340b909034c3d05c10c2d8c9cdf3fe9f5400c8060544051680cdafb6922a4408ac78193000b80747c3f008ac0001b0100d82e5e421834f5f12916c4bc43138328658530554423568c79c34220c9d4cb45260caf79f, 0x26a8b91700001d25d1700006de73d310c253a845b0a62a773d150a344cab7e709f401f149d1bf454001991ac2196602af0d10110d10266ec20444f62e835ebd55e381d7f11e0a2a0004d6332200002f0b196300006c71008, 0x1d60038d00806c1703f90d2183f494ea1382888b195e454ea1fed9855bdd4519854540000d80806de738d10cd422185b1ac6648a917185469167bae2e7fae18d49c6f5e1260d011bae8844d85544c2011500026bb891a000, 0xc5cff5c31a938debc24c1a02375d1089b0aa898400eb0000dbce7a60b81fc8690c1fa4a7508b614d73c758a344cab7e709f401f149d1bf1d6001991ace34432cc055e1a202218f94cdd87b1011c5debe0d2abc703afe23c1, 0x253a84b195eb30f4d108d544c99851985267c190f98c38c0008600806c1703f8fd253a878d22a1e44d0bf1632bc3add43fdb30ab7ba8a330a3ac0001b0100dbce71a0b81fc8690c1fba84430b6358cc875a2e30b1650af75, 0x46e000aa9633a046ce30000d00201b05c16c51e6c067bc8433508b90721fc7e8c80f434f5f1fb32638897d6cf4c3ad008f0750718ef22a3fc356cc2211d60009aae6454000099de3bc00100ba80100d82e0b69b019ef210c, 0x6bb16b714a308e5389012750b65f642346ec610409009fc784800024c24048000355d191b800450ea0860b69b019c04036d43c6bbb0122e6ff4c662e244e61c99c6b308851b8836851111d15710600379462474000d5579, 0xd421a05c8d30f41705b1470733603febe0ce3f6f210c21a3ad143a81065d878712f87661f8a211aa3e5138797a654c531852464ce1a63837ff089ba1e120fac41800358ea38940c024630a5090410240001aa85e820001ac, 0xd22294418000100db5086817220cb08e220a5a03400000a04c710e200003b378e200006c04036d421a05c8d30f4170430e232620e6fa7d5003201800a2d1afb690eb1e07f87478010600069fa43a23ac001931c44a404036, 0x6ca395901e57105ba8a7be7fb8955c3aed4860801d64b0d491627b58ecc92a26e000a212a2540005e11622c0009ac5b2580000192c1d60000d8bd6b4570321591d282dd420106910c5b1383286585654b8ee17426675, 0xd42219ad08326fddb6d23702a062029b747800105ba885c0d221ea40310e768a01d62bd788f0e474069a9c1e02ac640a800416ea100eb15eb039f226247400105ba8403ac7739bf326822f8a370005118aa0800051192993, 0x3a07a0c8fce82013144d9626e0005b1670b8190c0866416ea217034887a92f94d22b9a844353d26fdc47de1d3604309b8002883ec7d8000362d8b380806c170321810cc56407cd20723f43420b7510b81a443d497c90087a, 0xbc0291e0002b856474a0b7500d82e0b6a7bdc6bf9ddb3e4304014144d75c2619100006c5b1670100d82e064302198ac80f9a40e4a3868416ea217034887a92f915c1d28043d23c25297ccb13ddb44dfce23702a06202955, 0xaff56c8608048689af884c3a36651e000006c7d218000362f5ad0b62ce3f4ac80f2b83a505ba80100db50f7126c8f0a3163b328a8260ac8ee8f00001b06910d05c39750806176a40100db50bb5031cfc836dab223210a9d1, 0x887a92f915901e57100eb110d4f7cff712ab875da90c1003acd493ddb56640c12aa037c48b208c106fd5824600006dad13716c59c040360b8190c08662b203e6903928e1a105ba885c0d221ea4be48075887ad426451ba3c, 0x7510b81a443d497c8ae6a110d4f4c8f711f75fcd810c3220000d95901e0205b0649a40e4b38fd0d082dd420185c0d221ea40f40d82e6a16b48f12377646fb680a81880a6dcdb8000362d8b386430219a69147416ea217034, 0x85c0d221ea4be4570aca01d63a84c8f9c46e8f2bfd5b21820121a26be2130e8d9909800105ba885c0d221ea4ee28f1da9462c7b691501513f014999e88208f00001be7e418642154cc27d1e00016c59c1b05c0c86043320b, 0xd082dd442e06910f5207a0100d82e0b62b219007cd2be451c1c93736e4a52f84c27bb687da37030054e34050980005b1670b8190c08662b882f50886a7a91bb88fbc3a6c0860fb00006c5b16706c170321810cc3f505ba8, 0x904be17034887a903d08627158e6b88026e45af96013bc7a5dab1444268514d993527c8c88001786749b80016d5b01b05cbc8431ad12f1a682dd442e06910f52086a7be7fb8d9f28375ce6221c026644009b44c3ec0001b, 0xad8ac121e3837e6f8ea8fb3226755ee6c6b19a9552e183c3ec0010c6b482dd420185c0d221ea410c2daf9501be2664401a13a289d1359935226cce8000361a105ba8403ac45b04cad890c040360b84ac335e4218d6b508b9, 0xb9790860d3416ea100eb185c0d221ea416c4e0ff88034380510a29996bd57cba033a00069a0ba7b7a7cff7157a732cf9413220000d80806da84260b90901703420b25619af210cac82f5ad3a8403ac617034887a903d0b6, 0xbc82f5ad07f1fa2d897ea1172ea100c2e06910f5207a10c3eca3cd29bea000519133a7476d1b7c02884e36910308e5041de1f600001e893bc0005e23538c001ad20b750804cc88062899a7662e36e0000d836d4221a6f8c8, 0x218d6869c2e06910f5208616d362cca21c02664402273a86a58a09b46e93c0c1553a800069a0b75080758c2e06910f520360b94f6f4991ee255558243be367f1c1bf282822087a24e06dc0001b0980201b05c0d082c95866, 0x4788f0001356c88f00001b0100d82e07f1fba84434df500028640b69a4d6869a0b75080617034887a90ff9a19d8c50f91e946a664509c8c03319109f20002f0a21c83900009ac8d46a0009ac8a3e400105ba8403ddb6d5e4, 0x3ebc04ea0000360201b05c0fe3f45b04c25fa845c868416ea100c2e06910f5207a10cd685e92b0cd790860fb36fddb6d1d4b2051e694df500028f923cc02884e36910308e5041de1f6001ad20b750804cc8806293b3171a1, 0x1f2898e889bb328e40001b0100d82e07f1fa2d897a0b750807508863e451e694df500544050663fa644f90004160d82e0d3a7bdc6f48b625eea217034887a90fdcd83a819ef2191b3e432f914110097eeb8f944c26cf9000, 0x5005440506633a746f210cb20298dca2e30ac52761ccc5c5066719d00082dd42010100d8f979c0b81fc7e830d63a845b4d8ad819d21de4472af4a98a6372614e61414720008620b75080617034887a905b5f2be2200cb25f, 0x85c0d221ea40f451cfdcd80cf790861f2f39dd8c16dab3229910a2ec022012fb141368dd278182aa608000360b97a4db9d43e40000d8fb2520201b6a10982e42e07f1fa0c05b12f0d082dd42010f4218f979c47251e694df, 0x16c1309780806da845c868416ea10087a0b82183f8fd0603ec9499d30534a6fa80190544050663fb790db90ceed640531b945c6158a4ec3998b8a0cfc0d0000ce8fb2520201b05c0fe3f45b04c25fa845c8d30d082dd4201, 0x1fa54540048f580c0b45de0c97905b07a03221a9ede9dc625c94cc830a3ec2c8a33051384f99d0008ff109820002f1a48fb00002f1987a000130b08e20d01300017d2d01a00000806da84260b90d05a0828304fa1300001b, 0x422929f880446e0005b07a0b8219ad2bcdc6b80dc4cead63c3171b53a27c89a4cb2cc6e0001442cc598001444707c80001bab7570db9b8000015fd1b700000c04809001a67a6809d3be4dc79b80120000df6f0100d82e0b8, 0x48c8dc0056eede0c0b40360b82db8d1734706591ca3c3186b0911a8760918001d12cc4d11e0004be424430b6a7532c9992513e9991c8000268e11c00047f5111c0000361a87e4771463f00001b4025d8787120b2650999c6, 0x8a1d476f2e7dd8092473186ff17122948ec1cc1572ae000a235048e00371ae09f83c3177763189180001badddbc1b5892281705c0fd2a2a0350dde0c82e4247ac0605a05b0192133600487a10c6e094cc84423ed1b8fc, 0xc5c55ccb1820aa3ecab80010c7c91e4cb2ae0000d80806c132c49140b82e07e951501a86ef064172123d60302d09daf20b60f406484d6e33a8dd1424625255cbb0f0f861649992349648c003a8c706fd239731e092be124b, 0x2ae8047818233a16561985472633831257a654cdc95700006dd40360b96245c0fd0605a00481916c934ec21f4722c913a390005105e5ba49a000a234733a000a234c3040009485cbbc1905b07ad7c067695e49b1c6bd279c, 0x28e9d8f8de40f421891ed2d7c55d143a8304674dc0f0587f0cec47e16449513ccb2460035f7a4eec6e00001b0100db5085c0996248a5de0c82e45c0fd0605a05b07a247af884819da454540048f59360a3a763e3790dc129, 0x17e449180000af543d0000100d82e6a110c2d826589212452ef0b80f41907e8b9bc89d89183485c82e21ba82563ef52129c0297d8a1e926fdbe6404c00006c04036d4217026589229778320b91703f41816816c06484cd8, 0x4a25245d2804ec49ccca391e0b80cdd3dbd36a84b89700006cae9dbe3415f5847e32a8e4000e92b8588dc1620004acab9b80000174e9570000152492b00006c040360b8214260f13561943d5e42465647efac061e6826000, 0xede020240d32ba76c4b9574806e01194fb06927518ba24e66771de95c03c35805732a97e3d89700002d24a49001a8751f994920000180b04608c000054809000001b09858af2066d724c12476f1a65740412fed035e92218, 0x10120261622bbae4edde40cd57c4ba524a87c76125017425c0000b4a8950000014f89500001b0101202615d3b757fb79621a7ae7b40d7b062e92825200082fb4b5a11270d8a29ecd82f528000036130b15e40cdae498248, 0x352598b30000268bd17800036130ed89700c4335c930adddbc040482c434caef7725fda06bd2402d5926f8ba060321ad0bd333b8ceb5e99f854d2fe6c5c043c78443c5c3cc1af613524cc159b14a40000180600c0000df6f, 0xa5e0b3000099ae4ed93012e018b30344164e621ba81008047c97f3acd692f92912e0000d84c3b625c0310cd724c3b78080905886995d4a455d201b80468beb21b3d462e9ad199579b8ceb5e99f8b81230f0ad356f171b5, 0x90130b10d32bbae4edf6f49025cb31612da4b45d21847a8be919232f0d6b50a404a8198f8a5024e8e50098233f5644b80028867ccf8003b60238d239d60794e19951587611c80026a794f28000165e0bc00001df44bc000, 0x905775c9dbeee4bfb40d7a495926fae0579b8c238c81e13f0e1a5248db4fd262ead39b0f91a921f46113c43649d892300000ae35290006b40202404c2c434f5c95737008d179b3d46b80af6d21e18bb7e9a92460000d808, 0x334668000bc6aa954006b9dfbe73171533526e52300003625c261621a7af8040482bbae4edb5a2464bd237681af4900314902d37d702761903c093ed2f49bf71747e3525a491800036130b1066bc84305eb5a12e34f5f008, 0xcd7909192912e34f5f008091ae4edf7725fda06bd2402d37c180c84a5b49231761e03a115f804ba773d794245d1546a89f4421552e800253ae4eda5c3ac8ba2a98314c27c9d25d00006c949534be9542a99a38c97000135, 0x1d08ad61f804c84e0ca19633460c9d264000518b199c3829900001b2464a44b84c2c434f5f008091ae4ed866bc8974aba4037008d17816367a8c186d248c3c07422bf0058cca0a62a6758f28d513e8842aa5d00006c26162, 0x9be919402012ec3c1e998233a3a115ac3997e03834aa12299aad8cc648330001351783306600026b73533000036130b10d312e76d2e806bc819f69123253af8040482bbae497f681af4900b5830609d9232012ec3c0c119d, 0x25fb4d287681ae54f36016b0737d4f0661908b8f4c55322284af137246733174fc948507b8dbf32200009caf2460000d897010120261621a65775c9dbd7c48c94a5d00d57ef2067da4990aba400468bcbc016b07a8caf030, 0x45e058d9ea32bc4dc184df5016952ede99f9bf7171a93220000da0b26eea100eb185c0d221ea456090cdf948ac66b8e8818db49740014435c6b8000bc2905200001b17ad686620b7508044b808090130b10d32bbae4edf77, 0x9be29b00830190614dc941bd33f12314100006d1084c3b658869f68d7235e6fa8001149105ba8403ac42415d4865069d1fd3a9784318fb219790a080003633105ba840225c040480985886995dd7276dad1912ae900dc023, 0x3625c040480985886995dd7276c6620b750804c892928255d201b80468bc0b1b3d464dc184df5016952ede99f891866000036644948cc416ea100c2e06910f52097010120261621a7ae4edf7725fb4fb40d7a4854d2f816, 0x3625c6616d45e578b304c2c28635096225a5e2f20d36b464500d593046440001b6b4330b6a2f12e130b112d2f04dd05de40cc578b3161430900040483b65751e8d3d73c6b69bfd3991f8f39413387fcc88001788c0a0800, 0x21c25c0004cd720204b9680d00c13e86800006c261621a657404097198598b096d25a86117d23bc85e350a402bc950331373e282f5f1912526e37ea01304676ac89700006c9ba0b2bbae4ed9538fc298b1a4d3fe670dc000, 0x16938f3000003d3926521b4dda4dc0001984385b1574ca5646a0c81a06448867c1a2120c8800016440880002b257cbc0d10906440000bd685e00000b3cc57c000052be43800005e703300000512e25c0000e12e25c00001, 0x3cdeb4edf69b061992979a668020dc28d2ef5b89815a2525d1ad2463ad9b087c431e6617bade92d8b801a96c00006cd616c3e46511416c00006d540d41a0584ae80f323ae4edc554602b12300002729518000026568ad000, 0xd003cc8aa81a8584b10c83cdeb4edf69b06199290d0f34cd0041b851a5dc4b8d32d846b5f6d22525681d85545c884eb24e2ec3c1619421d08afb1f5b4b85b00062ef38aa5270000361335c95d0d003cc8aa81a8584b10c8, 0x41710dd46a44021f894a462618049bed3443694a99fd49c842ebcec30b0d0e89940d0000a20bc64e938006b910097c7c9d648c0000daa81a8584aefad3b7da6c1977d72d68e29300fc9183f000178714e28000361335c95d, 0xd03302e07e12e4bc07d240d00000289712e0000089712e0006174e498bf977da6a426804b80000b0983f000036130b10d32bbae4ed8080d1da7cd7ad5505dc07d836683504ba8d3226e0330c82c234124de43cc5b01a42e, 0x21f10c097613620ad27000016d0d2600000686d0d800017e6523000a474902e1e600006cdb960ac9a8465f682d80d8252543b7344d004a000574439f13400000588710e0014027d1e378ad30e72d80000d84c2c434cae808, 0x8086cae9621a612b617693329205eb5a0107992a0302be580da10ce3415f5825fcd8730caa4e4b853c93a4e00006dad6b93b7b0a6ca40d42433b49d88fc1012b45c0ae26d0e25c00004d2b2560000392b25600015ca9f1a, 0x218ea09b1acaff877bb26400006dad0682c0130b10d32ba12bb48080d61c0f3249d849191790cd735b89804033286d2624e4025d8783d34389290eba833fc484d804b4e54df89fe148220ca1fe0001a03856e0d61335c930, 0x8189d10ccbd229bcf72a0398305ed6fd35f4f5388000369006ff5b28279cffd633389bc000700d686d3626d0005e9138573989b0000050265e8bd00001c5e8bd0000985883415d1a612b61160ed2020358703cc9192015f, 0x2ba34c256c22c1da4041e648c900af9b42186df5c9dbe349c43314f26eff52e1411107feb499cf4c79e9e9ccdfa9c40071a0d01ac3822f3fc548af0bd6b4130b115d1a612b61160ed2020f3246368430dbeb93b6991fea6d, 0x751c4910a724ee9e0a08883ec7feb1938400670c10415427b6ca9ed00004cfb1f6000762ca0664f00005e8700d6100cca664369310009bf8a97d3a27700000dbe2740006abd827200006c3406b0e08bcff1522bcd6826162, 0x4269e8000082a673053185267c19fecdd7510d0d62710001af5c8404be3e42b9fe00004fa81f600006c261620d05746984ad84583b48080d61c0f3246480924afa2f2186df5c9db6b42f4ff15e2a49c5009761e0f4d0e39b, 0x3289ec001444648c80001b3da130341293fc15510f1a0d61c117eb92ba5886984aed3b08fb15e2c0020f3246480950af9b436f32d38efd0af4f5171e5387e985313a3bc6fcc19eef6510fb9691f5fafc5388c645826b29dd, 0x49826d3f8000361a03587045e1335c95d2c434c25769d847b4fb152252580041e648c950da1b7e347f82aa7a4fc2985195389fbf445d3d359e9909232ad29e8001854f66b1d427c7fbdd53f0006466770427c00006d09232, 0x45e130ae9621a6128866c2ed26df5c8083da7d8a927a4025d87827f3b867445a7cf5f69ce1fa60aca069ea1e183f08f6800006fd5408001e04a4341600985886995d095da40406b0e079924a5436e87026a2145c1542025f, 0x5080000da0b3295fcb1f3f76aa080020b750804d0a7a2c6745dad961d6109408003ea1082100003676f5c9ff4f40000da0b480433617692bbae4edb5a4a04d844a3dabe70c331d6afe54cd488876a3749d93b0001a035870, 0x3da0d21720b39110dd46a4403ac49d9293ed8149ba21b4e9d833281997318212c949828c63a7bb36a08e916376a0639fa84c3a7b400144f54a100001b4cc82dd4201d620d2b199337ea11429d23a40009aca150a0009ac90, 0x5140009ac9f5140000d84c3b7ae4f6961ede923581953b22f5ad1621a61a0ae84aed2020358703cc951171e514c1033ad546e288748a86000130b10682ba34c256c22c1da40406b0e079923240492950afa2f368430dbeb9, 0x490130b10682ba34c256c22c1da40406b0e079923240219c694305751453d1c9274720000d84c3b7ae4f6961ede923581953b35b85eb5a2c434c3415d095da40406b0e07992a1534bf9b05355445c88487e913dca81b8a8a, 0x6b41a0b004c2c434cae84aed2020358703cc9251ca1c2ec8052476f17a7b4b0ec248c900af9b4219ae4eda743b2504441941482ad0607d36b5febe18236a0003406b098588699b5e40874c7adca7a6d4002017a663cc7800, 0xa600001f325140000da01480504441ff50c53ccf99c7a7c81430000cc7d2bfa8600006dad0682c0130b10d32ba12bb48080d61c0f324947287110a017503c36124648057c861b73b66d426a5f4f05044419436a0000d953, 0x2ba12bb48080d61c0f325424e9913b0664720000db5a3da584261620d05746984ad84583b48080d61c0f32464809252a15f45e4335c9dbede922b72394025d90e3a8e24884daa863b2fc53c28a4948753905336a000d5053, 0xe348e5fea6d0809937e857a7a8bbd328a4f08846fe9114cdc73a8df0002f5ad221997a446f9ee540305ed1af1be0000d9411115a5450006b454ce61a926637c5326400006d200df3b2504f39ffac66706f80009858869868, 0x1c0ae97a4367593221b000039322640008fee22640008845ea540e06dc042644e8803e2aa14cc10020e7e4720003406b0e08bcda9522bc2f5ad1ed2c2130b115d1a612b61160ed2020f3246480950af9b42186df5c9db, 0x3cc919202494a857d1790c36e76dad0bd36a578a90df4025d87821c7a6e6dd46c54429c90d84d45c61499a00f8b8e3e153df4c6bd453a17289e067a5f99b3e4eb27329e33c002214a85775c9db47286c200418599f9b321b, 0x358849195691180002aa212522989d1de37e60cf77b2887dcb48fafd7e29c463227cf824eea131180000dec2ed2020a98a630a9f8e61a9267c19fea157510d0d60df00006cf69610985883415d1a612b61160ed202035870, 0x19e7d8af12936e76cf696147a580041e6492950a9a5f14c155172215d0872aaf631be0000d8680d61c11784cd72574b10d3095da7610cf3ec548af1293da584b00083cc9192a1b7e3437f7e857a7a8b8f29c3f4c1004608b, 0x45e1335c95d2c434c25769d847d8af3d31e04a4b00083cc919202494a857c861b743813510a2e30a4cc2aae83ac26d00040f5e53d1324ff8a9ccaa9bf4f4fc51894f00006c460f00d01ac3822f099ae4ae9621a612bb4ec2]
private def sub_c_0_11 : List Nat := [0x2a33ce743d73037c0001b416ea100eb1561b9e9ef712ab56c678000361a0db84c3b6574f696147a5886984aed2020358703cc953610cf118804bb0df29e674c2a76118000ee08bf5e8c0a1185000804bb7127501a035870, 0x403ac617034887a936d0df326820a40181be0000d88c416ea100eb10d0130b115d1a612b61160ed2020358703cc9192010c2be95117eb936e76cf696147a940fb1374ec19924c2e06910f5260544365964842db4720dfa85, 0xd7276cf696147a2301a42e416721284437504a4fb6a44024df02eb1b4e8846f9d13ff58cd09939966fd3d80c14cad0a988c00006c34070098574b10d309443035a2f11882f5cf69d84020db9db3da5851ea503ec4ded3ba8, 0x35e003b483e090804d63322e615cb49c3d28e70455fc1410b3d963837ff108c2ca78e428850006b4730d4a6f29e0000dba824e6b2d2d633a237c0001b0985883415d1a612b61160ed2020358703cc9192024945e6d0861b7, 0x8076f5c94fdfa9d42ba2e262048b9a403424893d398726504b2a5c36acacb280026b19cda800037c69fe9736b4900aeeb93b66b0e79ffac6686659314420453c088515377ba9af262000ae848bc4804d616939842b7ed9c, 0x8053f7e8574ea8b89896531932ce8a213ff58d3c18211079ebf8e32620004898c2d2f4cb9a471c66fc71800010130b10d30d0580db95d095da76110c3681ac381e62be9512324911844c3f24e45e578a90df6b5c69fea6d, 0x4eaff4588002522982aa21274778c19ee887a473f8b1162001206c2ed254c5327e4e332ca7800037c684607e226130b10682ba34c256c22c1da40406b0e079923240492950afa2f368430dbeb93b6d692715e2a437dfea6d, 0xa7695f8a25282810989310004d64893100006c4607e226130b10682ba34c256c22c1da40406b0e0799232404a857d179b436fae4edf1a2624a4fb1fe2bc5482aa2129fbf42ba2e3ca70c30cc616222cd62323ff58cd0937, 0x368920982862ca970b2800027c54b2800289848a7800036885ad2017501f92006b0e08bcdb9312bc549e99a94ee9e0a09ffac6244988006b43c362a012edc49d407e2269003587045e022b71300809dce624a43a67d39302, 0x101ac381e648c90124a542be8bc861b7d7276dad0bd4382351093129e594af39b7a69c93ba78cfc504440412701040004c3b7ae4ae9621a61a025769d844300406b0e0798afa542c0918460b1492d690e131402ea03f22f, 0x2c6ed40c73f509764208000362303f04c2c41a0ae8d3095b08b07690101ac381e648c951179b436fae458a011e0104fb27f2bc5493e19df4d58e522326ca63020800162805d41761181f88984c2c41a0ae8d3095b08b0769, 0xd0000a21e30980000404cd72574b10d30d0128b01b70d61c3b4ec22186d1179e62be95123249060900461130fc1041a42e41672221ba8277a91009293ed817589374429dad28664baa0665cc6084b25260a34f6a0b6d1d2, 0x69c53c00146099035f78682760004604c85d04100eb1e3451846868546779f440e162b6130b5383cfa60e400e284c4001c25342c4001c25362340004c85d04100eb1e3451a068687c6b6130c1e7d3c5df382c118000e11e1, 0x2c48078d1460986d6081d23c8235f3c0381a775a9bf4415e8a1b7720566d400201e3503931a5a83de898c1dd0002f14c9d20002f1a69b50008042620b2e64eca7b533bc96a071622ca588001aae7a594001c269e588001c2, 0x3da3ef459fe000709a51ed000e48968f598689c408810007545b10e3ca79cf52db3ce00009cb23d400002a053ce00009805f02794001353d478c00034887c6b920ff83c78400201e34cc96577286c0c4188002888f8ee800, 0x407706940f540a00002f9240600005a0311c0000dd7f0ca1987a08e6b4810938843e2a352a0fdab603e942bd0d60e6b00840002f1472040004a4ef1be3aa304f68fb3fc4850205511dcc3463586f39684700069683902000, 0xe44984283b272500fcfa703c6418f3881108814939f23e400094f9fed2431071feafe314af88e3e546ae0a031fb4901879c5c26e747673d1f9c9b91f2000709a2a0e00006ca38c52be238f976840a1943358340a0028d229, 0x18d57bbb5dca761b87a00018a57cff205424001a5d2a40a000e12363fc001d481d03a0038481d03a0010084c8206d4ef14f3bafd018f1a28c0601a3983c2589daf6f26e4108b44337c75460c1e7d2c60811ec42e9160ec0e, 0x7400760239739ce453879f3c6418972121e81b52a0e92f0a542777640b600180650cdda4f884e0000073ba050008148984ebd01380000509c138000016128140014f40bf390d9ed0db67ec07760da000e1389436000ae0f4, 0x3ba53df2a01e34518264107e80c41a018886e602741ce490796c41d7d081c188002c4518da9de29e1320803176bdbc9b9163ba0d1cc4437ca64dfa201e34060df1d5182744f92d855eeb1638524c7075f418881cc6034245, 0x98588da9de3ba0c606868162f8c36c2ed630416c26183cfa78bbe70580c400332e1b001e9443738ee0296b52401b40040e4b414829000355cf02900036a778ee84c29ef9418c2e6a8cc827400062000d53cb09c000da9de, 0x9862d4b5800c4d78c3584344e10c001be3aa6ba9d92ed72b6cf516200004ea012e0002f06c0d80010bb8d41e28cfa47a034887ac79b3190581d4284037a0748c31de740e4ceebe27e9b3c90000838f9c160f40008078d146, 0xd6282c189d1e35079f48f42410e61eb1873107601bd0208408281d21c0360c3187768778af79f37c64cb5bf43d9038d18812c410c89920000778c99bef3e5781a4434170e48131885db3e093962d65888984325a3d513cc4, 0xeec814b585a25d53cedeb914e0fd0921b1baa78188000272d50d80026a04e24a12001e7caf16b73ca008985a36a10cf96b91ea3f43f85a000d2e931f200004e539b50004d7d016b0004c44614676bdbc2642e8200d221a01, 0x240b620ebe8063e8a1eb1873101397a630620000d946403ac4902d87d1c6a0e931118ed7b784c85d0401a4434160c4e89d21c0360609de4e06f8ee9933aae6397aaf58e98cc418981ce81a99a37c473b9995ef3e78c835db, 0x3bcb28eeb5481a4ec368b10b400199201adc23e21f61056e701302a308969d0b5381a99d3082600080447c43ec3c69994057fb5b9651a2742e501340311a2c4ef026000ff58c82680839413000403c68a304c0690bb58c10, 0x48a0a800332403c6bb93cd7490e8368002cacc900f1a0d1c9816bcd056ed836f390540b4001aa0ec1b40043b05a0b4000316645182605a820d520693b4ce1a386a68886e844a9a234fdbf8cbbb0b400026146062098e925e, 0x62cc81305a81c9682916505a1b7b082a0567492f39c126e90ef73934a690eeb967a4ee1f68e43d81d9f811ce1ae501500040e7b201bbc3d01d80025a81c59429332403c6bb082b73824dd202a34bce5d0b96e1b0c9f83f7, 0x7507dc0971280cfc58c00450e1b4004432edaff628f4864168003a83ee0b418812e25019f8b18008a1c168008865db5fec51285cd0543273009f67875062001d43f03ee83e21ec51290c9cf43a7ee8241680028c13100f1a, 0x3ee1d9ff3ef1261b503443730fc75f8271181d8003fe7507dd0a4432edafcb988c875089ec01735024c001aa1c2230003a83ee0b5a9b542e6fc4bb3d380c5c036bd286d0698ca6280e1d8003a83eefc01685a41e1b416800, 0xec1a1f788c12710cbb6bfd8a5cda9bf08641684a39623fce48f7217260b0d4188e4cf64160007507dc097124289a04c0930000a9d41460d0fbcfb84c06204b893f13ba010ef40911a230001762e6d4df80310b40c4003a8, 0x4d10180b8000580a9d41f728c13221976d7e5cc2d02d7fcfbc0bb1940faca0c817000ea21d4227b005cd40170000b5a982d0000a9d41f72ec5ce21ebf058518260687de6c813f26726e60d461a7b21680002a7507dca304c, 0xe265dec0687defacd92d8048000d5024048000930240480005e1e0054000a20bc53009c0004c28c0a9d41f705805c4606d8865d818ebf2e6829ff3ef730c6013c1912c81c0b8000580a9d41f709805c09712d4b08cf1319, 0x75a0c4001445380b4000173580901aec50241a1f582c2940b5308277435b8c202c00052a04a6105a0000b8687d66b012712024ea0148044c0fc60602a0580000b9ac75063221976d7fb1447973209ac01382a726e60d4024, 0xe240b02606d80c0a98c03150f08c14ad8048000160173580938901275009e0602d3bc0c4480290081316c3f18321683a318e430588184c0002f11d85a0006aa0a84c0006b1d4712819028093eb130c6039206846e79f2a62, 0x2d66d65f12515654c3a0002d0814c808c0001d0d5a6540b767e18740006fcb5d4e25c2ac546b92a61d03b07400004e59876000d6718ef16be1d0000bc5a61c8001aa1921c4001c2718130001441b60b000017358ea012012, 0x36778261d506a87912f12800844731630e8634aaa051203c53ea802c356c7d02236e8483b5015d01d0001bf1186d65f6b9156240a9fb212000009d481200009ac4b1180001aa1e3bc89789400422398f1caa0e8a008988c, 0x1260004987600e1b00006c00e1700380002601c0380001c01c03800002aa3a71922b7ae6c4d1eb41b7c038070000143606c000995090940ed3f41c076000014099111280004812e2c276f5ca120ec7041c06b21d34849800, 0xfad304433b492ac899150000a22961320000d86873c3302e07e12639c658ca407b7ef109519083badf8012d3242fa561327fa2e09300004e5b8960000144a895000039208950001f82e0cc07c76c2275ba48c094be3b, 0x2f95b26c06641a326f265b218a32eb55544224c0000bcbe324000133f22a00001b04f5b8af095dbe0f8540444a94904a80004f5b8af27d2c22a0738cb19480c6489512a00011f5b1ce32c65203bc5e003fa0e4ac2582a0c9, 0x1a875189551a6dc105e8f00b804a800d47a86f32e0f0076ca3820bd89f4320451a225400027adc5783439e751028169de44a6fcd5a65550318b4007bcd787e109312ba8751ae0f0076ca38a816d7b0710704060247e864, 0x658ceef10c2000511480e10015ba90f69234118cc046000a347d0201b637465fada423740001b088564dba18f003c4641616b46e27e0e74079f0bc4aa4384407ae0ac166086e80051a3e822159d8432a909b8f34196f28db, 0x4e5c8e400032fd6d211ba00146a7d1ad3f422975f5a058610000582546e8c24fa35a7e8452ebeb40b09500006c13ba81f4080220461ce32901edf1c2004690f14385e2f0da83043080000500200400001184004000c2, 0x4ea089500006c13d6e2bce78ef04c3aa6fc167120240d5d40951981703f0c21f40806e846089d6c738ca4063857b05f1a5e010e2202f0714eb8543e7543268e41ca2585235c188dda4785400004c728e500003a970e5, 0x5a09eb71bf834778261d543c048f12ae1301c4393a84c502d8cbd1310fac3440a75ae783a2076a8fd122035d8a611d0f212023f828fc544a398360930a815000054d736241128d1fb7b06205c0fe2e07a854000254ba8c4, 0x1ae489a803aa24d469b71cab809483b1e88d092125cb488d2fdf10702484900047e248490000265147a00001650c72800037a8c734f9dbfeb092125f34580a9830bd0a0d704c1446d704980002e630d60244220b389400, 0x6c616a1d4737c22f9a16feb0ac8c20003087a0ed2224723c0c200002e3591c0015b8187692346608880006c3d0670f400044d406b9b122487a09200006c7a6df06c3d0001b7be25d4240934063d43f8f400001632093, 0xe06063f06428f36024800036a0132edf18caa0371bf04f5b83b4fd2bc1269203613276eac9d90181641c4540920000d913501a8751fac9be58106de81c8b80249298b216424800226a010f1de44a130df8e612024861092, 0x2e6b3894004220b4ef04c3aa0d50f22537e09eb718c1cc0b20d012750fac4c1e20d081d8c8710a29895740ae421ca05bd175a3f9aa18873cfd1223970e8151401131246ad329689f32a902849d73624849e524a3883f90d, 0x37fc4a002111cd06b62ba83569942a0762c6145f8a0fbc27ad0b1a373e16c2d8000b6a002d80003699790903a18bf02da340e32abe22050b6003794860e2000b46b9b1201c899340fe14486e200a8000e119e0a20000d824, 0x57e0f44903d000d2c49092001bca4a09200006c110fa1841706e84643032823000036a353ed0cbc21f19b8bb120000e11640ec00140113120144616b9b121c43a000c403d48687f0e2000ef07243c04a11a090987541aa25, 0xd0fbda9bf08645b904f4104800012017358ea0c6035025c490f4008348441602705a39ab71de37e13112fc53aa125342d809f029f642373c824c31d3e421c88185b0e81b0b18510ecfc5079eb42c68dcf89008c3c6f0e25, 0x8c0000d8435501506f4df086000ef1be9812f4b58aa0860009ca0b7508041a4438730ba0e3d787ae60823b2f3e720ef208d6264cb10432260f4000173186b1d402407b10cbb6bfd8a23cb99d304e0a891197726e60d43d8, 0x7508041a443873071ebc3d730411040c176a4e758ea448a7b10bbf277cfa2073ac2005388ea610a107a01f227a0f007027076461ce479f3ce204f190607a210a38c52be23bb451a0869f54004625c0896d9ea07a0002a094, 0xf3ee782196844e1188987e00e7041700026954f5c8b416686d0943513a1180001b73c5ac21cc036a0fc548a7d73b7cf912925c0d86b35a0bba86788430005adcf27d5007caa78a90860000b824db50ba011e43bc6f8eaa0b, 0x7d41e83d0010ef8803d0000cd00ec9e9ee838618a02805000024416ea1008348870e61741c7af0f5cc10402fb6a011e43bc82060bb5273ac75203d7d2fcddfad84c6b1c813e8312622020687403607027081a738171c8, 0xd4805f6d3d787ae60f0f2482107813ad8064fa10383d0007d41903200009105ba8403ac617034887a921cc1c804f5e1eb982080b97a81407aec96390283c0b800034416ea100eb15eae8217443d48620e6c1e07ac620e83d, 0x3c53dcf01006610c976b94367a9ac010000a026008c0bc10c0001b416ea100eb13bc64c1a4430e70b8d5a6535d8582f2fb1760cc00033020040003f8020040003a903c0780070903c0780002e04882dd4201d630b81a443, 0x26a04e3e8510007088b84f00006c55377176124001de37c75460a1b3d4d602300002e0936d20b75080758ad805d0b81a443d4907503be80b4778df1d5410307d43187a29880a07372c405ee16a768e80b1bf207b0420782c, 0x9e0400001b0e6e5880ba8d48f702d84309e1272705e5f62ec218003bc6f8ea8c16b1930360490b01441e07cc2c12400013a8e1b00039623a778df0c125d5375c84609213f2705b0b6000972de0b14ec28f710f98702d800, 0xdb40420f3184121d5f4bf373e0a82d4033bc1a1518b17e503da98100000f417024416ea100eb185c0d221ea402fb696c41d6301cd03bdc7a2e59f93e820258c2d16a18277bd4193410041519ec73cfcc8ef2908615019846, 0x2421b3b88723daca691e1d21a1b0001c25281c80001395a1b00001326b1fc2d80003676d329ab0ae0083b837abe1240023f0040080065ac98db8230002d1ae40393422610c001c24b00cc0002e04882dd442e06910f52017, 0x76efcdf911d72d5b8b186c5d82882485b08c0000d817049b6905ba8403ac617034887a920ead805d07904be90b5974b40c605500c343b77e6fc88eb96182778df1d55cf5b8b1f24726618ed8445d81262a05b2c21885a53d, 0x5b00b80beda83c825f482a8061a1dbbf37e4475cb033adc58c9a5ec0b81881b05b0920dc3606c00004ea506c0007094784900005c126da416ea100eb185c0d221ea483ab601741e412fa42d1de37d93b2e8462d00aa01868, 0x60979af6036560190650490d83beac07400002c5f06c0005a01220b7508040bedad630b81a443d490756c02e83c825f485a3bc8201556e2c7c91c9986cba1189a06c226118001685509941220b7510b81a443d4880758c1d, 0x10800002ab3102000b40c61ce32c652031a491a9187700031954265416ea217034887a920e833403ac56c41e226171825e65603bc90d580922b4e18760005a0632a84ca82dd442e06910f5241d06680758ad883c4d08985c, 0x1635b8b1eabf11c91c99865f204023358cb5930de0743b61102c05b0ed4f7b8a050ee70c40d240e4486ac0ad0b60000daa83b61103b9c32d099505ba84020d0356a1d467300b21857abb8b08811081f68109f10200007499, 0x2c6168ef208086304df1d55cfc91c9af976e40cb53b48066182305b6b00b32d2120e8160230002d031954024416ea217034887a9100eb183ab6017017db507904be905500c343b77e6fc88eb960b4304ef1be3aab9d047a8, 0x7a6ad3284308c6bb0b05e5f800b263580040000d9684ca75505ba885c0d221ea4403ac56c41e50044d7e215269930839db5d881668c5457a0dc0100200009105ba8403ac617034887a920ead805c05f6d41e412fa41556e, 0x4e5d845001e6bd6fa71a5366899c606e000972802264d0bb97b1ea116c48b81263f41803300009105ba885c0d221ea4403ac60ead805c05f6d41e412fa4154030d0eddf9bf223ae582d1de37c755040c1f500ceb7163, 0x887a900beda83ab620f209e48fa5f9bb77260ab5585a34c40cc356e807e20609de2c65a8340b137c821f940f3aa4757380206676f5c8441a83c53ea801914efb8d9c1a00dc180e7196125370d29b225822d1618ad8e64802, 0x200000b8240690b905eda886ea352201d620b801018da20a82d4053bcbd458f1181bc39a9bf300400017024416ea100eb185c0d221ea402fb68080026301cd03c1e72c620803930040000803d05c09105ba8403ac617034, 0xba80600003488682e1cba8403ac6176a4740d458cc1e58e6200b80006910d05c39da2ea100eb185da9202af5e220540d26281c0540020b7510b81a443d4907b9b3194c300c0a800416ea217034887a900c01580a09cf4711, 0xea143676cf02a00105ba8403ac617034887a921ced1020f9c0a82702fc45f13a05f2fd98cc1d4c2619ec0100010b8083e706910d05c39da2ea100eb1d4809f889d23bc05c58c0d6a70391d26383dcd83a85003005c001f5, 0x808e806c0e03a4738ef1c83268200c0334ca10c4a4d5034000edeb99a605d0d83a0300009ac5602e0001a43d73082dd4201d630ba21ea402af9f9241e5b1075f420702a0001a398416ea100c2e887a90f08ff7e907b9b318, 0x300000da0b7508040803487ae60823b5d630ba21ea40040560e01a63107767261806f406c0e03a461dda1de39064d040180669942a0949aa0540001b85c0400ac1c0690f5cc3b5416ea100eb1887a900141e58e62531988, 0x48a21d88d420053878a8083a0c8604d302e143922e753d63b0e4e827c0ffb8837048001a583706e0037947906e0000df6f16c0689b824762538601b7acd35c9682e000708e58240000ccb40435103888b1c1034000a21ef, 0x730411daf6f85d10f521de37c820171dbd720901b91629ca21d88d430c73478a8083bcd9f45e163081ea6d8e5820900001b3ff378871613820dc0001bd7276cef1be3aa82dd420141030758af50280d1d010485d10f52137, 0x746fd586e79f97708303a0003514004c416ea100904d630b81a443d48820a73b130c7360ef36764c62a693f5820e81ee53ce8160ee051cea8401d00017a8649403d000bad756570740000da0b75080758af50280d1d043d, 0x68e8201104ede76f5c83a26e0f5443b41a80fd3e8d09a605d4f05708a4f094b5a38a6a41d0000261142280001d4c0228001785341f8001787281e8000361135c9db416ea100eb106e459440d41e2320b0d82ac6198db959, 0x403ac6174105eae801381880404221ea4004820231bf83b00d586e70a0619c88499aa995469b71f444c728490007086c84900070989846001dbc78a7d500584be0fab125a14413722c70422800416ea100eb185d0417a814, 0x87ae600ac1080409c0d3e7e49078192d8e5efa00a80003604105ba8403ac617015820bd40a03474009c0c40287ae60823b5ede0081203a08a1241701a37e4dc1eab0dcea21da03f9aaa34db8fabd044c0d0000360d105ba8, 0x6e438660f12c21914f0572900b8a99b74588430099407455410d3d0340005e1c707400009cb005c0000d8241813549b8330862501200016c994db8339ae4dc96d66048001040463bc06800010416ea100eb185c0d221ea4, 0x21c330546b908937a6981706e3c4b086453c15ca402e2a66dd16210c026501d1550434f40b800036056170107aef9c13d6e2d482dd4201d62bd40a0188380d221ea40041cd03b96202ed01601a04876f5c8443ff37a69817, 0x5ea06013814addaacb5788035074194035b0825e1be4206ed0160174f4091041de37e13046ab0dce75607b2607535532a8d36e3e8898e502e00078a7d5003eaeca650740000dc2e7aef9cb541c416ea100834887a90ab8b6, 0xc9b96dbb36d07f3cbd40e29f45a0be925064001a5d6a07e000a215607a0009ac580640010583488605f88c2e020055ebc1c750807522080347780d0003842f0b781a00006e1701002af5df3c1c416ea100eb106910f52002, 0x1e29f5400c82c23401d17c1f44b279589224c6c6316816a0f0174c715c0fe2789c04800009c4a07e00009cb80780000da0b750807589933bc130dfa4385cf9c1a443d4907388f0e0653bc1e0aa0f9b7c07836f580f4e67b2, 0x5c002664c76fa0c80044f49e2b817000034056170107aef9d05ba806910c0bf110505a8f46a4839c3900eb1004091219933bc6fc2608ddce75606c036301cd03c1e808c2dcb262200405d0014730ed0c420a7e7ca48e832, 0x2e0d221f1111b0361701002af5e0e3e73d1a920187340ee5b87201200e61053f323ac620f6b1617ca602262740620261d50505a878a7d500320b08d00745f07d771b124498d8c62d19681e02e064a5c37d3da3417135836, 0x808e79cb26209e051da02e0640cc1e5890e244c2e0fa06ca376f82400006c82f9af5a46a844df0c82dc1e000036995540c62d01536f836d43a8c2e7ac9be1fc3896007a51c04866a744a819252064000a214b06400105ba8, 0x6d0582e356994b46df2900d89a05c05c0004320b0664dc1e5890e377c8985c1880b80001b10c0900d20b7510b80803488605f8882802af5df39e8d57e20b541c403ac752243326778df88d1b9b9e06c036301cd03c1e, 0x5c18817000178eac1700003606905ba885c0401a44302fc44140157aef9cf46abf108075200210c090170f14faa00be0fa0cc994b42882917b09a0320c8170308361ce80cbc06cbc4006ea927443814120002708a8aa832, 0x55099468161190a0078844d7276d05ba885c0d221f11050f5df39e8d57e220e201510522b78320c84c81735a17a49f3616c0b1a842e1994f360c3b9600cc4be88dd74420cc0001b2a65a0631294be2982a9942abea010d3d, 0x6d400f10040913d0443b60680ac2e020f5df3a0b06910c0bf113d0ea35241ce1c0a100eb14ca318b403348664f609de37fdc42608ddce75606c03a7a1cd0385c72c5b08004f26ce62c120a7e6c858da230660000d968, 0xc24e0aa821a760f00001b4fa0cc7880f060320126b93b6340220e71a59f0628cb0c6431232035000093d01585c041ebbe7416ea01a44302fc441416a83880758ea4ac7609219930cdb04ef5a826c3714885cc0b330f703c, 0x87002c002214859fc23000006094128002aa0869d84300006c198d0190a013e8f10481135c9db03482dd442e0200d221817e220a00abd77ce7a355f888388040100f06039c65a031a418d2310c0784dc93d134423eeeada8, 0xbae1400035a2b26df5ca0b7508041a4430b825c3086201611844d110a05fc28000027c0c28000036317b415936f0b9ebbe783882dd4201d620d221ea426e10cca13854d5ac1285c12e184310466e98149380bb061240000b, 0x2b211105834887c44f46abf10ea100c2ed481402885c0c2189ba60508c1180001b2b26dc2220b750806f210c1ea20291ed30aa80ca9a214208a4ca53d2aa1440006618a564db844416ea1ad050bc84307a880a4744501a21, 0x7aef9d05ba806910f5241c02fc4787028403ac4010f14faa00641611a00cc1e1b72b3dde6c12f18bda024d8208c4e3dd155f5008421bf3a2f8e060e1c390ac02608d7b13f2f49d581a07483897636f667526b03a000330c5, 0xa260b910932cfe64cf71de0640000dc2e7aef9d05ba806910f5241ce23c3814201d628d49c03244ec53dd155f500849b948398fcc60d3db0490dad03d09844c2e6c1bc475590b1b4460840001b0481135c9db0350b808015, 0x1a86ad32aa818c5a36feb99a20853d01a416ea217034887c44143d77cf07100eb13264c81735a398be40a3931b40b80006418caa1329ab0890b9ebbe783882dd4201d620d2219130b81f830862a48950d992fb4c58361250, 0x37fea0c9994ad21755e95303a0000d80202005505ba885c0d221817e220a1ebbe73d1aafc401a0480746a265dbe76f5ccd10886ad540c62d00841941c403ac4171bf561b9f60d3dee20b80001b0040400a81704876c2201d, 0x8855d05ba84023e0e612bf38926f31d40480000820b750807588345f2051c98da0420000d81a416ea21701006910c0bf11050055ebbe73d1aafc4201d62008121dbd721100e8d4356995540c62d1b7e688210640b867e38, 0x1e084119bfd4633d0c15c18a3e06467c02e0000d80203a2d8eda0b75080758993ade1935c8cc21c900ab81a85c0401a44302fc441401501e52011837d46861400c82640841267c2f0440108000362d920023d4686140016, 0x403ac4080157aef9c0d01d4802d8661dbd721100ba6536e5646a0251a00871c7a8328840a9efdbd0af57b4d4091e6808000416ea100eb1561b9ef482100006c0e8b62ba1106610e48082dd442e0200d221817e220a00a816, 0xf3854ce601a450652b48a6dc64a40b8000362db7e953e346440115dac7ae4ed81075067e19837350245ee98c373dd894d69dc60680001b3222d8ae80f046cc925ee75b8b88787af5c005c000bc4ae0540001b0050b905ba8, 0x9968165500c00006c0808f8862d9201912ba03c11ea3430320b08442ae4ad2316021d5bb696b919800b7ef9cf498b809153eec6a4ca2272d2284132531320680001b16c900c88162ba03c1802302000813815ac605d0eefd, 0x3222d8ae80f046b71717af03a0000d99116c574078230209000b0f8d46110ab92b48c05c0d0f05c04a401218190584b010eaddb48741dbd73e03e199414c54d0088f8860c06621e43a9cbe1099c70b0fd900c649ebd13aab, 0x6cc88b62ba03c11ea3480058226b9198438ab8101f04ad231600197a75f6e33ec0300001b3222d8ae80f047a8d200442ae0587c12b48c0400b88f886069008f0751c497000c8180771c1bff840b543aac6300300001b, 0x21b138d21d80089016a253bc068000bc61a05c0006401859c3816deee219018360b8604895899a40e4085f12fc056b701600055c5b0440183a4ae12b0180000d8b6480644ae80f047a8d0c0c8198438ab80ccf85e08800c, 0x1e02fca901f38208c0000303e07c0006e01859d018640e05b7bb8362b20400eabc3377b010800021c68bb2010c8030b38702dbddc4320306c170c0912b133481c9293ec5f80b81a0aa97c3c83f0d3ebf46fb261c6fc0e800, 0x1d2040010211e008eb71f626009c0ab5a17a11f71999bd958e80c4fad6090d0e91a74633e493d2a697d0166c1642711544333fd84d882b042000a230f0480000d8100c8030b38702dbddd018360b8218c0912b133481c97e, 0x6c0806401859c3816deee80c1b05c303f059902710da84ac8210c7624ef1bf098749887b26447560450964c13814000230420df82500006c6486e01859d018fd0c81c0b6f7710c0d82e1812240c0d5d899a40e4ae159, 0x6b404078024d22190061670e05b7bb8864060db5095904218c860c91fa170c09120606aec4cd228e19801563a0249cd0bfd2e6630db02727b376bffc1664094141be05c53ceabd20a40bdd31a620ee481400016253e0682e, 0x3590142293d2d35feb4cf604d0fc25e38f9df141900002c190061670e05b7bb8864060d82e1812256266903902007ca91c105e0003200c2ce1c0b6f7710c80c1b05c30244ac4cd20720401401503f5b8e09520500000d8bd, 0x5f404d09b69960c8c613d2d2362b4cf655a12c10800036030b3a030c81c0b6f7706c040780163fa0904305c302448ae0c9b120a0fb02fa026866582136da84ac863219eb0374d228e3f4180661d200847bfd886ea1e747c, 0x13e0b43c9bf07fec857828000805d401004e929e98042d2fc41080002c030b3a030c81c0b6f7706c084cd81d03a0000d8211920583200c2ce5b4387774060d82e181b13348a3886225a84ae1591d2040010f03fa090141f6, 0x2f077032000190061670e05b7bb8864060d82e18122562669039020008e0cd72a40bc0001be34805d406401859c3816deee219018360b8606c491202c66cfb1290205d80d6c4004086061fc7e2937dd16914c4e1e9953, 0x33ff2515033000030b396d0e0040014d705e056b702f0000740b06401859c3816deee219018360b8604895899a40e47e8302b80400171a336069009f605063017891058a21e9832f3e304ef53df840cd5602800070989033, 0x500bc0fd631e0076c4cd228e19b5095cad3b8cda0639ba43093d7f2e60941b800036190061670e05b7bb8864060d82e181b12448fb4d20724c0cc8100503c00b02f342630ac8021fa0c0d581fac67f43c9534046a4cd0b2]
private def sub_c_0_12 : List Nat := [0x44c2b01980005004019b327bbac1241950c8030b38702dbddc4320306c170c0d892247dbb78f002c0bcd098c03b3481c95c2e0ef41bf76f934f4198000365640100c2ce80c7e8640e05b7bb88606c170c09120606ac0b010, 0x1d249c1bbfd1b0ab425e2733227c5909b98c5a5de970434e4c1e07d1400dc00013a8a0f0000100503c00b02f342630061674061903816deee0d8fe8860b8604895899a40e4a395c1d35b8fb13004e66419d3a39826c9ec77, 0xaa88425ccb55bf38b4bfd80a09a1ffc5c700580001b020030b3a030c81c0b6f7706c058140f03fa0bcd08860b8606c48330466da6918c27a51c336a12b218c8657ff82cc80101fad24e0ca11203a570da0fd0606aeb1839, 0x11c1100ed670321980f80002c030470c99b00740001b018040010e92b2190ae1670e080cb6f7710c0db5085c303624331129a451c0b01d0503c0fe82f03e684c60330466d0319b62184f6bf9942715a7e0fa66640dc9489f, 0x1179f2ea9470cd6081b8fb078000072a506e0000dc1106632b6fa301e29f54017c0660000dc1125270fb480f3301ec198000364a4011940184e04f8551460401d815050ab6b482f0002f1498280000740f92d0460000b00c, 0xf60f40f01e00004047c4303c0490fbd32d20780001b02023e21802402cc81371aec21a8b4bfd80a0ac1b0b105c1137ec0d7b15f29201eee2a569f81e000014b903d00006d1081600439c658ca407b7cbc0e10c63c46410c, 0x2484603031630a1e11a725b00780001b004650061382520401788f88660d0002d03c0490fbd32d20780001b004650061382520401788f88660d0002d07627c2a8a627454d109dac70727d789e0662c01e201e341a9fe836, 0xd72d6ab4a0502a4d9fe837e3419900a1c3e92a9109a9319650b482f000058060102c1b8eb602e00006c0119402c0409483b03c314631fa1ee5746a00f4fa3e00f0000364a40100c2706500802f11f10cc1a0005a2c40f1ac, 0x50a22ca10a2d273019800036058fd8441a7367b40d1cf85740100c4f476c084aa318aa510899b285a4719ccb05f04188000360580f02e3f6574680c89b3a85400d1cf8122f1001020008061382c3360200704fa0c26e844, 0x91a8435870080006f102f06619ac112706e97013f7535e244c12a905e0000d82f02c078171fb2ba340644d9d42a0068e7c091788008100040309c1619b0100220d3ed09f4184dd4f4d68ca57f26c0c5009ace34ff413815, 0x3f4aa0da0020189e9ad01012238d54d7f3040f40001b0040309c19402c0413c04013f59e3d8660780000b0104420a10e3fde340cc0001b02c078171fb2ba0080627a08876dad1383280413ea801905846867c9bb3666c0d1, 0x14887018800036ea00b01e05c7ec220d305e351329fa5506d0ae9db6b400ac157c0cc0c4188000360580f02e3f60bc6a2653f411069aa8f59490da0020189e9ad0101220f55489907a001d401603c0b8fd8441a60bc6a265, 0x3f60bc6a2653f5eb0ed95d47a11069aa8a48950d010c6b400806138020ea01983c0620f420582ace19818800036ea00b01e05c7ec220d305e351329fa5506d3d615d3b6d68011940200f6b1d82af80c40a9f4418ff4a9f1a, 0x8a0000d8103585a500f1a03c0b80b1fb05e351329faf5876caea3d08834d545244a8680da1680040313d35a27065093bfd04e054e6569dfbe9bbad3d2261f8d7cdd0860000d81000558ebe01526cff41e80003607817016, 0xd840bc0001b03c0b80b1fb05e351329faf5876caea3d08834d545244a8680860096b4008061380200c5009ace340f4938330785a421845062001008020189eb5cb5a02c040200ac16559ce18660ae114d482c08a000075c7, 0x6c8676905e2380b0d32bfda06ba182c23212895dd7251c0f35a018040185242d017088070d7db4af22e00cc3c01efa4da78b893c7e3525a4188000360780b0d305c7eced8442ba0bc6a2655507ebd623da48950d0031, 0x402cc81371a80a0b7e29bf04c0000d82f28e57c6b88e02c34fb46b99a8944ae81e6b400806138328430a80314068101e03d0cc0c4005a80b8058083fde3417d0e5d34420f40001b219608938374c827c1e000ed212018831, 0x51a44c1102200006c1788e02c34caff6828e079ad002328030086b91af3510c0c82c20c4a48630cc21cdb85cbc83d691ebeda480d700481e1e9fd26d3c5c54d5499a14848fe716905a05556d6b0620000821f04c0b400010, 0x2f80d83320407a0bc0001b10c2380b0d32bfda0a382207935a6fa65b1360fb490c09024c1e00002c34fb435a0040309c27d5005f07d0664f2430a85e40b80d901a0407a0f00001b11c34caff6828e3c4d58650f535a6fde4, 0x2c34c0601025a4307a92f03bafbb41130b8dd0760014f2199468db2f8524008000360400101e05fe6873abcdc6122b481e00006c1788e02c34caff6803cd680100c2700c44303c36e1ac380639ac1fc860f14faa002e150, 0x30a0f426a2a2d65a01780002023e2181e04c04848a733185a41682d00006c00810f4c0780b0d301800b5f5e42ee5ecb40660ce4153ea800400c07d5173ff608738cb293dd41319d12260954820000040d6026f740980001b, 0x2f80b4ba8c82d09e4335662a48a81e9dc1c222fd7a1107f13c4d06007185c188000364a40f02602c0309781f020008eda7aeee0b6c15662a40bd3283b2d60c40001b0cc35c9481011f10c1aba802c34dba7680c603e92203, 0x2407c0b0d30184bdba21c442ea0011db4f5ddc16d82acc19843952ed34910183dba68d5155bc2d097cb58f306a0000d81011f10c0f026e24ea00b0d303e1700607e25edd3b41130040c4431fb06c51d018ea3ff34a6f8fa, 0x3e02c4df83100007808228f75dd90f97604fc49088210420000d810f4c0780b0d30180080081f04044c2e07e25e6ee8d37404cea018b5a06a7ec1b1474063a8ff8fa2f80b4b4066acc0f4a922a0400000d81011f10c0f026, 0x1d8dd01c000036058080f525a34c0612fed035cedcdf191b494025121807a91a03b4c8ac787a4eec0e00001b02c030010314f47fca3d670cc19c0ccd806a000082287500300102c2335980a88f400ff621ec4f86845f886d, 0x5102452598cfabeebbb3f11e1b101d8001ea1fc868664060580612d25e4300f010450ea0013fdbadc6be1a2143e354c60f925889c1607901c0380001301c0380000ea3e0380001b02c34c0612d25fda0860d72921981c05c, 0x4063f41803b000078080200426301a92d076074100000360800b0d30184b48612fed00e01d9130b8dd01b61fac802c1d8000362180b0d30184b497f681ea4300f010450ea00107f4063f4869120900c031ee301c09c0acd7, 0x780000d81004007c1098c03c8a1d4109b13ae7d30160180080c8319b135ca38152a4ff4f1fc324b1f81d800036426c4eb902c34c0600103e06497cd8ed051ec1f6907644c2e09500e07c0001fb13ae40b0d3021af85c168, 0x10dda08a0662240382e3741d8004000100426300f2281ea4b4060020fe80c7e83001c0566ba88232038000f50fe80c1b01e0208a1d43fd01cb80070000400ec9683c03a0740001b2136240b0d30184b48612f9b1da0a3d83, 0x2c34fb405c03d60fb4d2401c361027802aa7428d00e00006c0b0d30b9da0edd83ed349101802b0435d2880c4f4dd08981e0200b68d59c2abdc4ec47e7fa17f8d2353e68044d99d438038000161a60309690c0020f01c12f, 0x6c0b0d303b7a42e00c0fc4bdba768002078011db4f5ddc6bcdf1913f00706610f773b4d24070361027802aa7428d03b000078080207fbc6900caa319ee90f8380000780b0d3751dc41351a0400000d8d70040313d1db, 0x2c0300800106bae6c490903e0666c4fc450084a3ba83198b8928f08fdf0c008000020780803b0420d4c603500006c0e81e02c34c06002bd21703f12fed0dd01d88606c7eca39ff9be3201d4fc070361027802aa7428d03b, 0x6a0000da404c91ec150882700d40010ced280f3e1781916a067478226544110000e01af5c87f2261704a80703e0000d9b72c03c4aefacdbe0d80e80002c34c060230021943d15dacf7904315f044171ba00100006c0e81e, 0x260024866c2ed24a42a82806e23dd413779d10cd61c145445bada4d28dee8518a6ad35fe2795387e2bf1c7b20760035cec29b290350f690805ea2e0352527d92fa270ae26d00d5933a0d4001dbd42d68938354be15c4da1c, 0x76a0fecb042455dc4aad7f0760000da4d28dee8535692a6af41f800037da4116c21f06d26cea107dae4edf68012431205670606ac240f606a4c01db5a24e0dcec027054220ffd692706526ed7f1c66b0851693980ec0001b, 0x690b905818886ea001927821a9100e053edac414137326704ef0dc11a96ddd40381a1cd0384f72c00c0000301a00c00769045b087c1b49b3a841f6b9218902b38481ec0ec1a42e41710dd4127d484a7029f64424dce0916, 0xed208b610f83693675083ed7276fb4009218902b38303563d81d80302a0d6b703711e4dde73a824f10ce0a2a4026b1991290abd848b061e3501510f5b49a5a4518a698d13ca982c15e0adce7b21146ff0329500600361769, 0xfdae404ec29b29035090ced27d806ba807609c1402a0ab1f82017a44e15de980d0004a43f08f7fa0de21f1a0be97cbd45c13c26fd7a1c3b80ec001ab4026b0e7f1a28d787580152a4ff4bcbcef108abad84001a0000d87e, 0x357b6acb233084304ef2133266babffa2ee25211503b00082dd420128c745daf3faff873bb02a00006fb4822d843e0da4d9d420f8ed8303576083f10c48159fb40481ec034a0a5c7504d8e7e1cafe8a00680003676cd5d82, 0x253814fb2210500ab6d596076108bd45c44ec514f0c703194cee1bad200fcf21de35ca560280300004ca603f00006d05f69091b0a65a553981080c02c1d60fdda9480300009ac4d07e0000da0b75080758c2e06910f52240, 0xd841acdb96003c04007582abe57d2a1b348c00c1a80d1b00a3ad85511000c0010c0021c016837b384d87d85501a0000df69045b087c1b49b3a841f6b93b643120567ed00c0d58481ec1f801d8201a0d21720b886ea352250, 0x35809bdd59c8d9cfc2075b01c0000d8010d605869810f4d4f4018660b80080627a3b6128866c20e06dcb001eed06ee8d4d405a09ab1ba82a48a81783d01a034000bc288e04068000361f8898020189e8ed8161a60042510c, 0x22676c8601e01823e2180e7fbc680c35a110870198994f0f4c202270340000df1a402058bc07e0b844c6984a36e03c359602520602a8333b867445b23f5e70f0e05603406000013f6a060000010e01ac0f0161a6030083a8, 0x40313d1db094430b0010b040d416837b3bdc40d0000040313d1db02c34c0084ad841c03596003c043d353d0fc0352301aeea3601446c080157ad88801a0000b0d300212b6116001a918d9a542be1ac087a6a7a00c3f05c, 0x214f691f9f2aa57d2a1b32f00c00d02702a361e9a88adfd6c2003546a9b2de35a4be4a40d0000025800b06b1a61c291a49a7be7c2501003419aee7717fbc6900bd36462650e01a00006c0086b02c34c38523366950afd3d, 0x2c005bcff717fbc680c3d36b42650e02200006c009b701a06889dd90060080627a3b60586984ad8403c35f680700826fbfd191c6a52201f3ec8cfa3d33520b0100000360340100c4f476c0b0d3002128db80f0e01acb001e, 0x6c0b0d300212b611b701e07bb4524409e00aa9d0a340800000136e0340d113bb200ced8161a612b6106b2c00780808f8860812a1b348c088074a47fbc680c20111087e5518c0300000808f886004db80d2277640185c, 0xf3e058698010946dc07f717fbc6900bd3646266ac81800006c0100c4f476c0b0d300212b611b701e1acb001e0200682e00303009c6c0202f0918140226b4223ad84044e9b1e980300076c060100044a42aa5f0807591a822, 0xe01acdb96003c030080023b69e8068032c21fbd653da47e7caa95f03009c0a8d8050f4eb19d903415493a78006000ed80c0200082025f46a15c0d000036004358161a61c291d3d09443001018bb96743302db040600001b, 0x1e57e920ea2f812b617689be320060023fe3880808f40110c0680ea35291fe82d071c6b62563c380e8190c13bdf112ca2d0520340001b01e257cffa679d765fef1a402c8cfa00d01a00009d4c01a0000d8161a60042510c, 0x60000d8100426300f228750004db802058466b181511e801fec43d89f0d08bf10da7c0589bf01a0000d8010e01acb0016018008019fb0fe51caf85c3fe0346c0200060000d8010e01ac0187f226058b01fb28e170699b7, 0x46015c79e6c88643c070003b6030012354602b0068000035b81398fe34041d470d87ecca21e387ba878c702b00a0000281322a00c000160025800e80311c110fd80100006c009b72c00580600201e07c0180d4f47fcfd947, 0xbc84300180003604000d6e02a008061dbae635c1398f02c34fb46b9e35ac00e4df2c2920ca80301c19af217317ad68d6332baff25eee9431ce70dfa7403075b01235104060001447140600001b17ad68060100046509c0ac, 0xadc05869f681af37d28a8000617002a043edda40791c01600c00524b4dda402800037ae4ed8d702c34fb44df2c2a0128801adc09d24010bd230fbaa03a35670c7f1ad606540e0036b42f40297301a15d2fe6c8f69a433018, 0x40849c02ae01e1ac37e9958fc0180001bd7276c08001adc05413a48ede0586980c00400cafa54366024bc12f050948b31610fc4b4330d11a97a6b31f11745a3ba927a7b674c7f1ad61550ca80d8fc15c01800037ae4ed801, 0x4060140480b1e0b80949f655003cad006001ae4ed801021c6b7ef9c2e7ac12f81c2e803806e6c4509a405800018040013a81008a09c00900006f5c9db1ae05869f689bea01288030035b92476f01804001149b0401bb48ba, 0x292006010e35bf75847e32a0180001b020006b7015004030edd73d7205869f681af37d28a8000c171ba0054087dbb491c10e0140001bd7276c6b8161a7da26f961500944018100035b80a8020195cc03066bc83d691930, 0x28063154fc94e92911546c19a67de901400a0000d8020189eb5c8100035b80a827ede058018052be950d997825e948b316125a1990c0d1acc7c7508ba6b449c032012ec9290e982123c480221c318fc4177ba0060000d9db, 0x491dbc0b0d3021c6b5855432a068ec80600006c019b701e006b776fd720586984ad842e90206b0e07992a0302c0918af9b417ad68ed802020056b7d6304e030980350800349c5bc11054ce666c4be43cecc432841f4debb0, 0x35bbb7eb902c34c256c2174810358703cc950181604920a0af9b40200540156324e2f5ad10c04f4f404f1a2e601aaa1610340341a8572a67333626936202400001adc09c0b010402870c7982c3a0240001b0d7ae4ed801, 0xa0002095d0060100001b020006b701504fdbc0b0d301800b5ca7a006580db86b0e012ab180fd842e9ad20424e7981424900a5843f006012804bb0f049487448a4be24010c61545b8fc5268ab09a1f40180003600cdb80f, 0xbd200c43001adddbc69810ed030d018090cc44af20ba090433718630160000da0306c3f443001ede040f8951ed2a005d048f59b8c0480010c04000d6e02a0580600206c39d021fb3ec51cbad7300c000208160ca1e80ede4, 0x903c2b18090cd7909690c9af59371d6b7468a0c609100c0000800300c17005801ede2180b6a11722e9700f0adc054060022280645c4d70135add18313180240000310c007b78160217a40595f3f6347718ba0160000d816, 0x253320058f07a6167e4994016001108360035b8138161a7c687e238a7402fe480b00006c060023284e04f80b00000408237eec024000410060184280600006c01886020006b7015ede0580600200da842e00b1722e9022e0, 0xb120f05c00300010408001adc0540b00c0040140180610b6248483cacd7900c8b89ae3f4ce1f1013da40580300006c08002018006b7015acc0666b99c02c4bc43027ede34c5c5e94063f7ba8360905441851a5005a3d66e3, 0x35b813a1d4949c829bf10080540b0d30180080288500d6248483c0322e2b35e425f35d01f683382e7dd00b46e0080000410c10400d6ee3400c2e0361ce81004f692165d6f000300004ea48090000102080500621403203, 0x11c01800001192014000010dc0100000216c00c000010880080004102c010430020b80d8738cb3f651c00f692165d6b100100010400d6e0080082e03640821bb7803174004001130b801c4a80300000d00ba8082040bb712, 0x191dc99971a7510c097613620ac058000022f5ad66c4be54c12691e342b23b97179f10c3ef61d921e1883dd834778c000c000014030038b84b04e1cf8860480580000421804800004014030039b0948968190cc01c00001, 0x10a59cb6cd2073c691c1991fa028120fa091774ae0e917ad68a9a5fcd802c791a19966d9012bc35a2c9440df45467cb99b10160000200101200c010bd6b59b01b05ce342166903947097ca9999049a447d56e383404058ac, 0x38002c0000400510de6ebf138296f800d0000080080501200cb98242b89238d6b032bdbc2e08534332cb83bd210094dfd6629c5613500c349a3a1880d018000e130801a000e12d00180000080300a024010040101901b05c, 0xcd88084e28988775c0900b0000100100900a06c03003002020320360b8214b396d9a40e78d2383322f5ad0fd01409348848bba198ae0e921802c3c9ac66473c9ebdd9ba6509c57f2a02b0b9c7701870406f61022c429d1de, 0x6c170428072b2192eed8901e02cb396d9a40e47e80a5782fc06000008004048020060202471aadc2f5ad0360b8217508e90c8570b3ddd2da3f4334d21f40281c824471a44cc80b360af371847a027114456b8ee684ce13d, 0x49a44cd95901e192eed892db3481c95c1d3a8405a22316684c64cb2bde7d139693d246e5200c3606d807079328541991737fbdfbbaf97ad677e7a09f1591dc0689e7381f6f98a0016000c61b627a038000030080080d808, 0x1e192eed892db3481c95cd420934880bd6352ef925f019404d0ccb9ee8f09e883016000018020080061700806c170428072ce3f4051933bcc416941c0180000200101206c0180500c0085eb5a0100d82e08500e59c7e80a, 0x723e8ae2221e4684c64cb2bde7d139b923654c9e9943f065bba93a11e60e2180c00000c010040100d82e08500e59c7e80a33602d008f07507dc0580003600c0080400c024028020100d82e08500e59c7e80a3362f5ad159, 0x164a4040360b82178d0070c8032f925f416ea0b38fd014090fe959bbb624b6cd20cda84cb13db333dc861a1b2c4b05900d0000080200100a0240d8030100d82e08500e59c7e80a0487f4ac80f0c9776c480b3ec4a4b6cd2, 0xaa97c3ca2e1f227c0280000806c00802012014018060100d82e08500e56407864bbb624059f62ce5b6690390cc3f4056a1e347f41200c4177c9d400d3a36667b90c343658e08b22c63adda8050000100080201201403003, 0x4004b000100000c008230020000200200c7ec01000006058020000060100100806c170428072ce3f47d00535600c0001b004010018010100d82e08500e59c7e80a2da190ac80fbbb626690390164a402a017507dc78017, 0x0]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11 ++ sub_c_0_12
private def subTree_s : CTree := (.leaf 11 11 2047 63 5424 94 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 746529 477984 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 477984 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 477984 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
