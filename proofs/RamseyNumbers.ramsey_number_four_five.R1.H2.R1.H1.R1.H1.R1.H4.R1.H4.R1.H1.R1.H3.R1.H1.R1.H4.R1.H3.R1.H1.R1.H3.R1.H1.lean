import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3)]
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1755936) = true := by decide
private def sub_pt_0 : List Nat := [0x7634b0003e34b0007624b0005d04b, 0x470630000f0630007644b0003e44b, 0x65063000630630005306300033063, 0x1002d18b1002718b0003c16300071063, 0xc01b28b0c00f28b1c02d18b1c01718b, 0x5d4710004947101802d38b1802738b, 0x41871000358710005d671000496710, 0x49a710005d87100051871000498710, 0x49c7100041c710005da7100051a710, 0x4a0710005de710005dc7100051c710, 0x566710005a4710005e071000520710, 0x5ec710005aa71000568710005e6710, 0x4d681000496810005d481000494810, 0x518810004d881000498810005d6810, 0x5da8100051a810004da8100049a810, 0x5de810005dc810004dc8100049c810, 0x5e081000520810004e0810004a0810, 0x5e68100056681000526810005a4810, 0x514910002d4910005ec810005aa810, 0x358910005969100051691000594910, 0x51a910005989100051891000418910, 0x59c9100051c9100041c9100059a910, 0x5a4910005a0910005209100051e910, 0x5aa910005e69100056691000526910, 0x5d6a1000516a1000496a10005ec910, 0x5eca10005e6a1000526a10005a4a10, 0x5ecb10005e6b1000526b10005a4b10, 0x5dac100059ac100051ac100049ac10, 0x5e6c1000526c10005a4c10005e0c10, 0x526d10005a4d100051ed10005ecc10, 0x4e0e10004a0e10005ecd10005e6d10, 0x5a4e10005e0e10005a0e1000520e10, 0x5a5010005ece10005e6e1000526e10, 0x5eb31000569310005ed01000527010, 0x49461800454618002d4618005ed510, 0x4566180059461800554618004d4618, 0x49861800458618004d661800496618, 0x49a6180045a61800558618004d8618, 0x45c6180059a6180055a618004da618, 0x59c6180055c618004dc6180049c618, 0x560618004e0618004a061800460618, 0x526618005a4618005e2618005a0618, 0x5aa61800568618005e661800566618, 0x454818002d4818005ec618005ea618, 0x496818004568180051481800494818, 0x518818004988180045881800516818, 0x55a8180051a8180049a8180045a818, 0x51c8180049c8180045c8180059a818, 0x4a0818004608180049e8180045e818, 0x526818005a4818005e281800520818, 0x5ec81800568818005e681800566818, 0x5149180049491800454918002d4918, 0x516918004569180059491800554918, 0x558918005189180045891800596918, 0x51a9180049a9180045a91800598918, 0x51c9180045c9180059a9180055a918, 0x4609180051e9180059c9180055c918, 0x526918005a4918005a091800520918, 0x5aa91800568918005e691800566918, 0x496a1800456a18005ec918005ea918, 0x596a1800556a1800516a18004d6a18, 0x5a4a180059ea180051ea18004dea18, 0x460b18005aaa1800566a1800526a18, 0x526b18005a4b18005a0b1800520b18, 0x55ac18004dac180049ac180045ac18, 0x5a4c18005a0c1800460c180059ac18, 0x5aac1800568c1800566c1800526c18, 0x5a4d180059ed180049ed180045ed18, 0x45ee18005aad1800568d1800526d18, 0x4a0e1800460e180059ee180051ee18, 0x5a0e1800560e1800520e18004e0e18, 0x5aae1800568e1800526e18005a4e18, 0x527018005a501800526f18005a4f18, 0x5ed518005eb31800569318005ab018, 0x5145200049452000454520002d4520, 0x496520004565200059452000554520, 0x498520004585200059652000516520, 0x55a5200049a5200045a520004d8520, 0x55c5200049c5200045c5200059a520, 0x520520004a0520004605200059c520, 0x526520005a4520005e252000560520, 0x2d4720005aa5200056852000566520, 0x594720005147200049472000454720, 0x596720005167200049672000456720, 0x598720005187200049872000458720, 0x59a7200051a7200049a7200045a720, 0x59c7200051c7200049c7200045c720, 0x520720004a0720004607200051e720, 0x526720005a4720005e2720005a0720, 0x454920005ec72000568720005e6720, 0x516920004569200059492000514920, 0x598920005189200045892000596920, 0x45c9200059a9200051a9200045a920, 0x51e9200045e9200059c9200051c920, 0x5a4920005e29200052092000460920, 0x568920005e69200056692000526920, 0x456a20005ec920005ea920005aa920, 0x5a4a2000596a2000516a2000496a20, 0x460b20005aaa2000568a2000526a20, 0x5a4b20005a0b2000520b20004a0b20, 0x51ac200045ac2000568b2000526b20, 0x520c20004a0c2000460c200059ac20, 0x5aac2000568c20005a4c20005a0c20, 0x526d20005a4d200059ed200055ed20, 0x49ee200045ee20005aad2000568d20, 0x560e2000520e2000460e200059ee20, 0x568e2000526e20005a4e20005a0e20, 0x527020005a5020005a4f20005aae20, 0x5eb32000569320005ab02000569020, 0x4566280049462800454628005ed520, 0x45862800516628004d662800496628, 0x51a6280049a6280045a62800498628, 0x49e6280045e6280049c6280045c628, 0x5e262800520628004a062800460628, 0x5686280056662800526628005a4628, 0x49482800454828005ec628005aa628, 0x4d6828004968280045682800554828, 0x45a828004988280045882800556828, 0x49c8280045c8280055a8280049a828, 0x4608280045e8280055c828004dc828, 0x5a4828005e282800560828004a0828, 0x568828005e68280056682800526828, 0x496a2800456a28005ea828005aa828, 0x5a4a280049ea2800596a2800556a28, 0x4a0b2800460b2800566a2800526a28, 0x45ac2800526b28005a4b2800560b28, 0x59ac280055ac28004dac280049ac28, 0x526c28005a4c2800560c2800460c28, 0x5a4d280049ed280045ed2800566c28, 0x49ee280045ee2800566d2800526d28, 0x4e0e28004a0e2800460e280055ee28, 0x526e28005a4e28005a0e2800560e28, 0x527028005a5028005a4f2800566e28, 0x5ed528005eb3280056932800567028, 0x456730005d47300055473000494730, 0x41873000358730005d673000496730, 0x518730004d87300049873000458730, 0x4da7300049a7300045a73000558730, 0x4dc7300049c7300045c730005da730, 0x4e0730004a073000460730005dc730, 0x526730005a4730005e2730005e0730, 0x5aa73000568730005e673000566730, 0x496a3000456a30005ec730005ea730, 0x49ea30005d6a3000556a30004d6a30, 0x5eaa3000568a30005a4a30005e2a30, 0x5a4b30005e2b3000520b3000460b30, 0x4dac300049ac300045ac30005eab30, 0x560c30004e0c30004a0c3000460c30, 0x45ed3000568c30005a4c30005e2c30, 0x568d30005a4d30005e2d300049ed30, 0x460e30004dee300049ee300045ee30, 0x5e2e3000560e30004e0e30004a0e30, 0x5e2f30005eae3000566e30005a4e30, 0x56933000569030005a5030005e3030, 0x496a3800456a38005ed530005eb330, 0x51ea380049ea38005d6a3800516a38, 0x526a38005a4a38005e2a38005dea38, 0x5a4b38005e2b38005eca38005e6a38, 0x45ac38005ecb38005e6b3800526b38, 0x55ac380051ac38004dac380049ac38, 0x4a0c3800460c38005dac380059ac38, 0x5a4c38005e2c38005e0c3800520c38, 0x5eac3800568c38005e6c3800526c38, 0x5a4d38005e2d380051ed38005ecc38, 0x5ead3800568d38005e6d3800526d38, 0x4a0e3800460e380051ee38005ecd38, 0x5e2e38005e0e3800560e38004e0e38, 0x568e38005e6e3800526e38005a4e38, 0x526f38005a4f38005ece38005eae38, 0x527038005a5038005e3038005ecf38, 0x569338005ed03800569038005e7038, 0x496a4000456a40005ed538005eb338, 0x49ea40005d6a4000556a40004d6a40, 0x568a40005e6a4000526a40005e2a40, 0x5e2b4000520b4000460b40005eaa40, 0x49ac400045ac40005eab4000566b40, 0x460c400055ac400051ac40004dac40, 0x5e2c4000560c4000520c40004a0c40, 0x5e2d40005eac4000568c4000526c40, 0x460e40004dee400049ee4000568d40, 0x5e0e4000560e40004e0e40004a0e40, 0x568e40005e6e4000526e40005e2e40, 0x56934000569040005e3040005eae40, 0x516a4800456a48005ed540005eb340, 0x5e2a480059ea480051ea4800596a48, 0x5aaa4800568a4800526a48005a4a48, 0x568b48005a0b4800520b4800460b48, 0x55ac480051ac480045ac48005aab48, 0x5a0c4800520c4800460c480059ac48, 0x45ed48005aac4800568c48005a4c48, 0x526d48005a4d480059ed480051ed48, 0x51ee480045ee48005aad4800568d48, 0x560e4800520e4800460e480059ee48, 0x5aae4800568e4800526e48005a0e48, 0x569348005ab048005aaf4800568f48, 0x5a4b50005e2b50005ed548005eb348, 0x568b50005e6b5000566b5000526b50, 0x5a4f50005e2f50005ecb50005aab50, 0x5aaf5000568f50005e6f5000526f50, 0x5ed550005eb35000569350005ecf50, 0x5e705800527058005a5058005e3058, 0x5ed058005eb058005ab05800569058, 0x5e2d60005ed558005eb35800569358, 0x5e6d6000566d6000526d60005a4d60, 0x5ecd60005ead60005aad6000568d60, 0x56706000527060005a5060005e3060, 0x5ed060005ab06000569060005e7060, 0x5e2f68005ed560005eb36000569360, 0x568f68005e6f6800566f6800526f68, 0x5eb36800569368005ecf68005aaf68, 0x5e6f70005a4f70005e2f70005ed568, 0x5ecf70005eaf70005aaf7000568f70, 0x56707000527070005a5070005e3070, 0x5eb070005ab07000569070005e7070, 0x5ed570005eb37000569370005ed070, 0x569380005ed578005eb37800569378, 0xa90620109906201005ed580005eb380, 0xa946201099462010b9062010b106201, 0xa44620109c462010b9462010b146201, 0xa988201099882010b4462010ac46201, 0xbd0a2010bd082010b9882010b188201, 0xb4e22010bd0c2010ac4c20109c4c201, 0xbc883010ac8830109c883010b522201, 0x99ca3010bd083010b5083010b4c8301, 0xac8a3010b9ca3010b1ca3010a9ca301, 0x9c4e3010bd0a3010b4ca3010bc8a301, 0xb4ce3010ac8e30109c8e3010ac4e301, 0xa4a230109ca23010bd0e3010b50e301, 0xbd243010b5223010b4e23010aca2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010b4cc40109c8c4010ba0c401, 0xb4d04010bc904010ac9040109c90401, 0x9a4e5010bd244010bd104010b510401, 0xbc8e5010ba4e5010b24e5010aa4e501, 0xb4d25010bc925010b50e5010b4ce501, 0x9a506010bd245010bd125010b512501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010bc906010ac90601, 0xac9260109c926010b4526010ac52601, 0xbd126010b5126010b4d26010bc92601, 0xb4e26010aca26010a4a260109ca2601, 0x9a5070108a507010bd246010b522601, 0xb4507010ba507010b2507010aa50701, 0xb5107010b4d07010bc907010ac90701, 0xac9270109c927010b4527010bd10701, 0xa4a270109ca27010b5127010b4d2701, 0xbd247010b5227010b4e27010aca2701, 0xac9280109c928010b4528010ac52801, 0x9ca28010bd128010b5128010bc92801, 0xbd248010b5228010b4e28010aca2801, 0xb5229010b4e29010aca290109ca2901, 0x728831106a88311062883110bd24901, 0x72c831106ac8311062c831108288311, 0x83483110734831107b0831107308311, 0x6a8a3110628a31109c0831109b48311, 0x6aca311062ca3110828a3110728a311, 0x834a3110734a3110730a311072ca311, 0x8354311073543110ab1431107314311, 0xac143110ab943110b3543110ab54311, 0xb3563110ab563110735631107316311, 0xb39a3110ab9a3110b3963110ab96311, 0x828c4110728c41106a8c4110628c411, 0x734c4110730c411072cc41106acc411, 0xab1441109b14411073144110834c411, 0xab5441109b544110835441107354411, 0xac1441109c144110ab9441109b94411, 0x9b9641109b564110735641107316411, 0x9b9a4110ab9841109b984110ab96411, 0x9b14511073145110ac1a41109c1a411, 0x8354511073545110ab145110a314511, 0x9b945110ab545110a35451109b54511, 0xac145110a4145110ab945110a394511, 0x73565110a31651107b1651107316511, 0xa3965110ab565110a35651109b56511, 0x9b9a5110ab985110abd65110ab96511, 0xac1a5110a41a5110ab9a5110a39a511, 0x73546110b3146110ab1461107314611, 0xa3946110b3546110a35461108354611, 0x73166110b4146110a4146110b394611, 0xb3566110a356611073566110b316611, 0xb39a6110a39a6110b3986110b396611, 0xbb14419073144190b41e6110b41a611, 0xbb944190bb544190835441907354419, 0xbb1641907b16419073164190bc14419, 0x9b984190bbd64190bb5641907356419, 0x9c1a4190bb9a4190bbd84190bb98419, 0x628e5190bc1e4190bc9a4190bc1a419, 0x62ce5190828e5190728e51906a8e519, 0x734e5190730e519072ce51906ace519, 0xbb1451907314519083ce5190834e519, 0xbb945190bb545190835451907354519, 0xbb1651907b16519073165190bc14519, 0xbb985190bb965190bb5651907356519, 0xbc1e5190bc1a5190bb9a5190bbd8519, 0x8354719073547190ab1471907314719, 0xab947190ab547190a35471909b54719, 0x735671907b16719073167190ac14719, 0xabd67190ab9671909b967190ab56719, 0x9b9a7190ab987190a39871909b98719, 0xa41a71909c1a7190ab9a7190a39a719, 0x82906210729062106a9062106290621, 0x7310621072d062106ad0621062d0621, 0x7314621083506210735062107b10621, 0x9b5462108354621073546210bb14621, 0xbc146210bb9462109b946210bb54621, 0x9b56621073566210bb1662107316621, 0xbb9862109b9862109b966210bb56621, 0x9c1a6210bb9a62109b9a6210bbd8621, 0x9b14821073148210bc1e6210bc1a621, 0x9b5482108354821073548210bb14821, 0xab9482109b948210bb548210ab54821, 0x7b16821073168210bc1482109c14821, 0x9b56821073568210bb1682109b16821, 0x9b9882109b968210bb568210ab56821, 0xbb9a8210ab9a82109b9a8210bb98821, 0x629272909c1e8210bc1a82109c1a821, 0x62d2729082927290729272906a92729, 0x735272907b127290731272906ad2729, 0xab1472907314729083d272908352729, 0xb3547290ab547290835472907354729, 0x7b167290ac147290b3947290ab94729, 0xab967290b3567290ab5672907356729, 0xab9a7290b3d87290b3987290b396729, 0x9b14929073149290b41a7290b39a729, 0x8354929073549290bb149290ab14929, 0xbb9492909b949290bb5492909b54929, 0x7b16929073169290bc1492909c14929, 0xbbd69290bb56929073569290bb16929, 0x9b9a9290bbd89290bb9892909b98929, 0xbc1a92909c1a9290bb9a9290ab9a929, 0x729283106a92831062928310bc1e929, 0x72d283106ad2831062d283108292831, 0x83528310735283107b1283107312831, 0xb354831083548310735483107314831, 0x73568310b3168310b3948310a394831, 0xb39a8310b3d88310b3968310b356831, 0xab1493109b14931073149310b41a831, 0x9b5493108354931073549310bb14931, 0xbb9493109b949310bb549310ab54931, 0x73169310bc149310ac1493109c14931, 0x73569310bb1693109b1693107b16931, 0xbb9893109b989310bb969310bb56931, 0xbb9a9310ab9a93109b9a9310bbd8931, 0x729283906a92839062928390bc1a931, 0x72d283906ad2839062d283908292839, 0x7314839083528390735283907312839, 0xa35483908354839073548390b314839, 0xab948390a3948390b3548390ab54839, 0xb316839073168390b4148390b394839, 0xa3988390b3968390b35683907356839, 0xb41a8390b39a8390a39a8390b398839, 0xab54939073549390ab1493909b14939, 0x9b56939073569390ac149390ab94939, 0x9b989390abd69390ab969390ab56939, 0xac1a9390ab9a93909b9a9390ab98939, 0xbb149410ab1494109b1494107314941, 0xab5494109b549410835494107354941, 0xbb949410ab9494109b949410bb54941, 0x9b16941073169410bc1494109c14941, 0xbb5694109b56941073569410bb16941, 0xbb9894109b9894109bd694109b96941, 0x9c1a9410bb9a9410ab9a94109b9a941, 0x4a102000421020003a1020bc1a941, 0x6a102000621020005a10200052102, 0x639020005b902000539020004b902, 0x6d10200065102000649020005c102, 0x521820004a182000421820003a182, 0x3b1820006a182000621820005a182, 0x5b182000531820004b18200043182, 0x539820004b9820006b18200063182, 0x5c1820004c182000639820005b982, 0x6d18200065182000649820006c182, 0x63a020005ba0200053a020004ba02, 0x53b020004bb020006d20200064a02, 0x4c3820006d30200063b020005bb02, 0x6538200064b820005c38200054382, 0x5210a0004a10a0004210a0006d402, 0x3a90a0006a10a0006210a0005a10a, 0x5a90a0005290a0004a90a0004290a, 0x5390a0004b90a0006a90a0006290a, 0x6c10a0005c10a0006390a0005b90a, 0x4218a0006d10a0006510a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x5c18a0005418a0004c18a0006a18a, 0x6d18a0006518a0006498a0006c18a, 0x4c20a00063a0a0005ba0a0004ba0a, 0x6520a00064a0a0005c20a0005420a, 0x4c38a0006c28a00063a8a0004ba8a, 0x6538a00064b8a0005c38a0005438a, 0x5c212000542120004c2120006d40a, 0x6d2120006521200064a120006c212, 0x6d29200064a920006c2920005ba92, 0x6539200064b920005c3920004c392, 0x5c21a0005421a0004c21a0006d412, 0x6d21a0006521a00064a1a0006c21a, 0x64b1a0006c31a0005c31a0004c31a, 0x5439a0004c39a0006d31a0006531a, 0x6d41a0006539a00064b9a0005c39a, 0x64ba20005c3a2000543a20004c3a2, 0x53b2a0004bb2a0006d422000653a2, 0x6d32a0006532a00063b2a0005bb2a, 0x64baa0005c3aa000543aa0004c3aa, 0x543b20004c3b20006d42a000653aa, 0x6d432000653b200064bb20005c3b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0x14c0000013c0000012400000094, 0x1840000017c0000017400000164, 0x1ac000001a40000019c00000194, 0x204000001f4000001dc000001c4, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xa7400000a6c00000a5c00000a54, 0xac400000abc00000ab400000a84, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xde400000d0c00000cfc00000ce4, 0xe2400000e0c00000df400000dec, 0xe6c00000e6400000e5c00000e3c, 0xf0400000efc00000ef400000e7c, 0xf6400000f4c00000f3400000f1c, 0xfbc00000fac00000f9c00000f7c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x111c000011140000110400001054, 0x1164000011540000114400001124, 0x122c000012240000121c00001214, 0x126c000012640000124c00001234, 0x128c000012840000127c00001274, 0x12b4000012ac0000129c00001294, 0x1cd000012d4000012cc000012c4, 0x23d000000f5000000ee]
private def sub_c_0_0 : List Nat := [0xca995b2a9e3d98003623997665ef2a800d8e8c8e40a6707950006c7ca79532ae52001b1328e52ca200362ec7d96721e23764d3b2c006c7d8a9a8e4376d9600363ec46d4d98a136600022044ec8d94003646c9001b15bc6c8, 0xd8bb18f1ecc090e41f23e66dc115c8000d8fb31c78483c6f91f30c7720001c7b90722499c7800d89b1763942ca3b3329e96391a5dcc9e3d9800362eccd9b9db66000d89b1f28e78ca79e8e467bcaa78f66800d8f94729e52, 0x72a729b6000d8af21c892870649874b876d8175f6bc06dcf896f3c9762ab91bbd6d9a001e7be255db35f100074af93668003987a1d8be4001b1b62b8f0b839db736e000e49c9926722003626c7285b2dccb906e4e40006c7, 0x55cb79e7ed0001b15b9048720db5c89287060b5e405fd9ae01b66ced9eebb6836c001b15e436d7daf01b70ab394dc1ca97e7c4ec56f6d0001b15bc3790bbb3c0004a060f3f67000d8adc9c182d79017dc3b6c6fe174a23c0, 0x75cf0368380da2d91b41cc28cdfdd18a872a5f9f23b15bcf89d097c7c4001e46cf24c3a5ca6d15bcf25d8aae46ee35eb0e7da2001e46cf79ef89570e774ad95b49cc28edc368800790858e536872a511bf8ab6e05f9d2bb1, 0x7aef61ecaac7ae00362ed36dae44943e2000db1f16d36d8003628c6da5a5f4b6d3001b1f626c5da5b4f3b67bcf19eb69000d8f947298a618d95769800d8f94729e52ca995b2a8c6da4001b9048720e0c16bc8d9c17f67bed, 0x75cf01b2b71466e2328e537b0d91b41b4398859caba07000416f39476a31c08000d88f89b36ce2c4f68b3b716cbb44563806e0728da3957b0003626c57c4d98243907060b5e405f6d8589b6b88d9ae2000030466dc519800, 0x700e6ce537b001b182e17c1dcd94be000d8fb11cf9422c4e9dc1b6c6f40036336c6f66d0dab7a1d4fac2e0ee6cadb0006c624e4a1bd17f7d6170c1b656d8003626c7720db1f136670612016962791b39ebbda0bfb3cb3bed, 0xd31a674d69bd39a774f69f2c5a81e717c2f800363ec4d8cde9f41422c4e9dc18a676c5f1f5bec1d45fd86ecf6c60ac2e85f74cdd1bbbe46f6e949437d7186d55602c71adc05597c000e11bd9436f6001b1b816d0e10161c9, 0xb8319b2b99306e20006c4d8bb1b4b68c6dad9346e8ed2e608da962d1efa9c1e90d23a4b4a17c6f6d94773eb7d9b3dc2000d8c171bd3ebd2af71c58ea714ab1bd800d8c0ac22bca6f400363ec4d8bb1b4b697d19a3728e53, 0xcecf1f46e79d019eb3e67dcfd9fc08000720041ccbb3caae11c1b881da4a09385f2fefa9c8b7d2f860cdabec716dc02ebdc6e8ddd1b9cc74a60c003ec6f5b3dc5800d8fb176338374e4a093b92ca3b4b29be9d2cfac53697, 0x74edd0e48ea42cec1d604761cf25f2000d8b96b2dbd8001b15d93c44d2ec5bb04973600134a6a788e2c006c7d88509bb800d8ade1bc88702060c5336d7224a0e6000d8add93526978860c006c7d89b1408399caba30c1962, 0x7b8e9c753b0190329f40457cf98f2dba2cbe9a9df05c61cf51f200076197db7964366799cbe5f000e91e41e63cc000438476e8e5ca365f001b10b117b74f96c0065fcc3968006c6d8a2a8e602f1120ade23757828e843ba8, 0x5ee05b714243085db91c8154f11baa3a7c8eb02f0ea792f2cf5142001b182e0607a8f90006c6d8fb10e60897b19732e82b7aef91b9162cbee9c753e97d6db9b7000d89b1ca165bcbe003631cc05e22415bd7154f911965a, 0x1b1f626c5d8c73015bd7285947666d3da594f2968cca995b47399767a3cb16907b8ea1e7691d25a4f4a05c6f7a55f5bec1da49db638a2fedf4a1aac6c6e19d285f0ba859ba142001b1b626c7d8a73015b91724e4db6889, 0x786124e73c4154dadc90471dcf3c1623674af2dd39ea39c00362b6b6d6000c1eca6ccdb3288ae724e08551c939cdb9d58471d4ec0e7000d8add5b7000d8f94db6000d8c1710c000307b29b31cc7369a8573b1284125e5217, 0x5ef342f00010e179ea82c468e25eb65f300dcc2f0003067303036cca2e4ca13927942a822b6e0bcec0640ca7d085c006c608a1140038b307b29b31cc42e739ba82f7c8738006c6056dd400183d94d98e6217430db328bb1, 0x1b1cf1b8b000d99d9b990c2dddbeb832c4e18006c42c4588006c66dc0adebb7d000e99e53da7b6ab1d2bc93d2db800366113b2cc1b834640c1ed217000db3289833981810b8ae764f11e2bba08a124552696d6e5c2f375, 0xd8add9bb00024db21b308970c129cdadd792ec454b6f7500c1ed3ca2c41850c37f7da5f5d21e7288e1dd40006cc225cdb8e7068ddbbecc3cee71c8ba42fa2b1e03bf0c2ea000366095b39f3383716e6c00377d96e2dccb8b, 0x730e51bfb8d30250f2cb70780f68b23636de2a5e2000caf961e0000021b20b13d76eaf69ed9656c6dbc939264682a5b339478cdd9b865e3046d5d63b3780f0c251807b0e61bf00f30400363ec4cb8f0c006c7d89975d6000, 0x11285dd40e9748f20f39e7000f15e73773cee64f380074ee2186bce000f10c11e7732f1400010d90609ccb72788128183ca7983b32b391ca5945e2000021b21ccb727c4128183ca61c3b10c391704eaddebedca272475e52, 0x304000c10ed6cdb28768001da4a1d9b91da63b400010304daf663ce78860800010d9049db33a8060f10c16cc732e44250ec7946080012724ce51b31e7d90e39e7377d98e65bfb910945907636f7648d053bc675000364366, 0xd8b9a5f2000d8ba1dee000d89a29eb000d8fa2de3000d8b9d9e28006cc041d421705aea000390020e0c56ba8001b10bd97b000dddb905e390738006c739072000183d94d98e705e0bc0002f1820bc000769287239445336c, 0x74cc34e4ba777e8d04482d6de5f9b23701562240036646659cb1b7c466001b33d7d90dd4253da7b6f291b30e430dbdf69641d6dff3f000d8d9cb3e800d899c33e000d8b9bb3c800d8f9b330800d899af2c000d8f9ab2b800, 0xcfa29b6403042ef6d1b36f2ca5933f3a26fe498658eb6ce2258730d6f4ef9d826a3caed5d79c974c224003d775cfb4f2a18760de9da67f1139cc44800d8ae15c1b946ccf5d19bda1120b5bc67f001b19eb85c056df5ed3db, 0x768735c1b67060e0853b94190e81d81b44d0e70e680028a72db7bb4001b15b6b6d000fa9f4b0c75e001b83641da2b5b33a81122b4006ca1dbb2de7183464f5de2e5e758f0dec67778cf5b44bdc7c995f2c661cdb9e737e7c, 0x28adb5b3ed21919fce68003686cdbfe7f000fb456980742e61863bd7663b4083e26dada3663837560c0e4b8214ee51e7363740321f4800368515ce367150321d83ce000fb456980742e618626a77aecc768107c4db5b46cc, 0x786ee9d665a774001bb30d7d6ebc0037661cdd8002180c02b4c09cd6ec000e68457c2129f136639a001f6baf730735b33e2da4ecdb6b9115c734003ed15a601d0b0c75e735bb3e9d96e9d190307b48d816aad760dbc44b81, 0x79a00365366398dc9dd3a776658b69bd7712dd556bda7ba003653726cc730bdbaf792fa9dd02f431b4de53eb7d8f74663ba000e49c98e87ba003653722f6d98e63c97d4f7417a18cc6df5e53eb08a3a9db17c724e3dec0a7, 0x77c2a80a36b7020b00a000d94178531c81549a5b5b9710edd1b9814028003626c70280500026a392ed733800d8d99f33000d8d999f480008ae8dcf84a5bcd99cf6d31986cdc939d194e78001cc6ea0bca10ae76411424bcd, 0xcbee89868476de0b81700005c59017000d94e90f338105c511ba02e000ec5e4a6a46eee186800250e44300000bc720e60a6304e3dec36d786181d665ecb48c9d3b0d7d797de6bca74cf542284973cf97326657d399b34667, 0x14cec5e48ae7b09a417a39786e9dd60eecbd969e53a677c114660ea7d0f95b5e6310e0b32fb746e6e000b14472a058006c702c0580005e14c181b6bd8786eb32f23274f9680a1cc726e48550ea760320653d17d0115f3e63, 0x2f858823b7bd202a8650cc08e00362e9219800362691194003636941540036268f08e00362e8c05e0036536639805824928304180a16d2794fa90c02c001b28e736602c4a03002eda6ee9d9816001b29b31cc7ba1780a02e, 0x92fa855218794ec9ef142cc629f2d0ca194001dcbc17849a06500078f97b30663cc42a800047d94dc816366398058249cecbe5ef2abd7712e9d6eb7555af3c16000d94dc816366399b4f69677d10ecc17baf7d4f15ee68e, 0x786eb1b68600bdb2f2f3834640b0006ca6cc730e70160920b02f01405c298650ae7b0ec9e18ee75811f2f01600196dd3b7246411c006ca39cd98e637208ef61e1bac0582a86516275ee9c160007b0f0dd638fd94d98e6016, 0x7923243000002cdb430366058e18250106d679dc8b8f0602b9e50a7158861de0ca000d982503055a2a9e4ba53d42b80038355af25d2add76e124659e870e2a8003d07708d024800d900b80808708e00362b7905c0000b3d8, 0x46449c000ca0580586638374ef88750a6732e100838824ed8cbf8ee001b49b6b912503a80002cd98330000606d83280002cca2180000166da0b0768470c00b0000166da0b00836b24c180f3b6670c1286538371ce2d563e6, 0x24e11cf52186ecfa91c800d8fb174b6973c6319b53eb7d9b3ce73ca0947a8006c73c6319b53830607380065ed1aeb1ec3c3304000a104a2fe000a10ee0605f0001286cc508000ee02c0b1f10ea24f9dde2928000589cc983, 0xcfee85b38e85b8ec02f00008a129f0845000051b36ca0bc721c1a170602b51b02d55a225b7b81368ab33f97e28aec1b38c8744129e5376028001b36cb30685dc19644640c1edaac0008e72aa68000328770160580bcc1232, 0x730721b1ba01d0b75ca3b179229d1c37e71a598e40000206d0bee7f738e847436728ada0658ab76272000366d969a90bba77628d816aad5badbdd2bb028b9fdb38e815a001cc36670cf2d352177628d816aad6dee9556145, 0x3682b1deb91d98e9dd5830392e0822800751b2d34a17706dbcb2aad558dfde48ab196e58da0007dad9822b980bc2b5de8103908d4da1b3cfee85ce3ce6d032c55bb10bc001b1b6f740b75d8bc91528d5b43a47688d400010, 0x6e0499b3b6328a2a40014225005830a1808a2a5f69b415adc0568001dc5080b12870c85cda23605adc1d8b6f0bcab33fba21962a4006c86cdb29bb9b5706d91b80302c4f68b2b636de2a42f0007d43a9b305e08adc1b2398, 0xc22a56e3ed6c8ec0568e815c000a10162503b9d2bc90601296ebca79e860308a92cafb5b267f15a6cc743b01508d9ce0ae000d9db194515a000661421dc4a00b06143011454bab0600b5568ae74a2b5de9c970429c56394, 0x8eab16e30d7b4dac000ee474c340002c1959516e0002843b816aac0005f11abca470000bfa683687211a80025085ce40002843b816aad46db21b781415c6d0000ee2505080b3a57922b9c312742e8d95637d2cadfdd1218, 0xcdc12337b9f6f79c1876727659cc638156d2054003c974a7982fecf75cf8cf437b0004a1b9b74001965be3730000b0651421dd950b2ec805af691d1676e2594001282843b90bb7205a595b79650004a07721746cdc8006c8, 0x604a3ba528e00362b666f00b4443b277e791cf848da1b45c037e000d91b414705600362ec4d8db1c15b786f221c08183720ab91d2326e39a73b68bcbc59cb1e8acbb971ec66acee29b44e6b6ccdf343e6c0bf9b5d23c8, 0x55c8eb678e96e2eb9c0163da0df1dfe731d8045b4888001b15be3a36ccde36638305a2200802bd9efb5d737e28edc134b81022de5c0048288e5408800d8ade76781175cf8dc0046288e55bc800d8ade1bdbc9090b79dbb81, 0x6dad91b46516d88c8086c8095b39e530e430604533ed6fee85860c8748d8ca28e9000d91b418028ceb85300078860d193d778b979d63c37b19dde33d6d12f71f2657cb198736e79cdf9f33e8a66cd9f8168487b4055e46ce, 0x5082f85f0005082437e0005f0e4162618de1b1b790004a0f3b780000580830c000330770161d2588000e97b4f89b336d6c8da328b6c4640436404ad9cf296e861430ec5d5bbd768ea4159c97303a4003da2c4f89b3088, 0xe44303c07240003002c472e3b2b38f78b9e1c8800d8fb133d38f001b1f3db8e000183290600006cdbcec808edf96e3c87b417f67b88712519c5ba571a17c000cc1dc0584438d000059b438b000331d73890003b957388, 0x7068c90bb7d46c0b444bbe6ded90bf17e000e09b4b757400000b0ee24ee5c006c808edad562dc2cadc5ebbda70258dcb000746dd02fb926e0e4ded38d2f8e2023b0d4d2e05c0800284331c0b81000059b2393000059b8370, 0x1cedc416bda02a58cb3bed756df3678c7790f84242de00031cf236918e0036402e10e040c19cc720e0d193d76cc0b5ed23a6e258cb3b7c55c39dd90c773e2216f3c91ce001d1b9073e2202436473a6cc440006cdb28c1ecb, 0x2cee8800016056e840002ccaee740026872e6d1eb9c87b4e836436b710dddc23713023b1c9b77000330a137b708000942de6ee001b36ca764b78086c8094e65c33b3caaddc76b845bc001d9366d95b2cc1b83464f5cbf6c8, 0xcb0e34003a12f8e21d108774ae34b3800d900b843810306731c8383464f5db302d7b48e9b89632cedf1e2e5e758f0dec67778cf5b44bdc7c995f2c661cdb9e737e7ccfb9cc0aaae056045d21e642cf25d73871d621c000ee, 0x72cec9bbbba778001dd235774003640476e2ab16e1657c8f5ded39d2c659dc6ba273eea063bac75d9e73ebaf772ee800239cf8ee4000ca7239bdd7800250331c2e7375c001c88cacdaeb00002ccc2ea0001286f8e8800239, 0x5080b061430dd8228a9056f34003bc75cf0de204778c861e3bcb000331d5bc700050830bc600032877232788001f23d773b9f5c6bb9750ebdd6679786001e0ec8784000da1c878200364bbe77e001de21877c0011c36b, 0x7ca001862ac390f88003bf7bcf78003c27baf78003dc77af74003bc796f19873967b0dddee000778f45cb3c679c861e6bd57ace04a1bd80008e72fbd600005822bd50009a1cb9b479cf6b64388708f440017c470f69e6bce, 0x7163af2d8001dc0572d000250331c3e59000ef1ee16508ec31bb2187d8f5729000250179f600072cf89f58007cafa1f4800d9011db5aac5b8dc5ebbda2c6fa0003e57ccf9c003bc08edadcb2696e2ddde8b70302f98003e2, 0xd696e59ab5164379f3000000fa8f536a500e001ef3e77d3975cd65e000faf2e65d000f2dee6524d0e5dbb9b4782f6b2db6b7d0e21b8ba3022511d265c0000b11c928022044006594d0e5cda3d7390f6b2d6c810ee21c4b84, 0xa37990006c73fa7f4006c73e67cc006c7414828002395d2ba4002395e4bc800239604c080023905839331800640c7eefe62001ac6e55dfbc0d258f5c9bbc00358dc9b92001a4349c6d774005debb97758f5dc001ac759807, 0x390f3f342685ba2b1d8e690005080b0ee1984a0182171d2e1b34000250059cde670008e4bc979001b10bc979000c0974a4d48a972a86660003292e25c00032922a4500032926a4d000828f9d1ecca001793025d2828f99fd, 0xcd99b8da0a915ce95c9b6f6c79c0a30a87399b0000cc250e1dbf946ce0000772adcdc001bbb962f8e99bb3827c48d4e46676f2589d4e695ba511d8e6bcd80009466acd6001b3386094e602f37f7382af350006d65f1e5376, 0x7a8ef5c9b6f6c662e36cc41a06dd0c88d9e371f3b67a0003b9496760008e1e32187da348675e01a03400002c47233867000778e59f121878cf55f6381cd06207dc6dce40009446d8da001bbb967c45f1d337678c861eabec, 0x742604f82736e123689cf111c70514d4645200077229452000651c1382003639c1382000940cc91b234003bc00facf5a5c05e56e733179cc7776e4e62bbd982ee3d86ef9b1cb6592f8f89e3218704f55f6672cdc6d0548ae, 0x3a4748003913ac758006c73ac758000ca3786f0006c73786f0003915aab54000cca314600002c472048090001b837b1b8dc000ef003db9b80c0974e65cc7776e4e62bbd982ee67a6ecba3640476d6e59562dc6e2dddebbda, 0xcf67073f512cfecc2c759ba2168d59211bf68a4003915919fc000cca25448001bc3ad4c73f00072276f3d800d8e76ced800a3143d6a9bc3ad66e989d216627248e7a0003281609c138001c882c1662cc003913a4748006c7, 0x19498130000cf670696510000ef1e5a2900facf5a5c05e56e733179604ba731dddb9398aef660bb811d862682f8f19bb2187aaf61f6bbd7d99b1c1659ce4373370a915ce95e4b936ded8d6e98b0251b6620d036e236e3e7a, 0xef1e5ae81a4f633d680000e09b497ccf4001e5bbcbbb727315de00facf5a5c0cc16e6ee663604bcb322295b8594da3d7390f69b5b967d0e232d3716eef45d139f28ee84f82e86e1234470b1a2146287a6037950914800, 0xcb25f1f13c6430e09c48fb726e2f340adcdc6d0093c9a9f5316ee8a5aaf7f43d2c3a1a2c000ca38ba28006c738a714003bc796dd98704772cfa0b2b77744e7cf80b1d0f66b44689000e44f0688001b1cf01e00003328d687, 0xa27a1c6e1fd7f943c280d67f7a380002c4723586b000778f2f40689d16f61bbe7a72c3ede30654319a3371b47a8ef50c9b7a27a1e795183fba3287c37866143468002843b81368c001b1832865000ef1e5e897b0ddf36396, 0x583687209714230c5cd34d240009f19634d23747e908cfa440002c22fa400002c20da3c006c434c698006c432c658006c4d8e4f89f000778f2dcb21878cf05deb76d1c6dea62d5a58741f02dd3a399dd2e6ed1c001de660, 0x77aeaf2fa9c45456661c6c36e34a8d1ce001b10ac959001b182e0c60b8003638c6ca394c63000d89b1763e86d0ba1341e82ca9a072a9e318c739b53ca094318001f33fa82a476930000b03069271d959c7bc5cf1a48000ca, 0x2c4a1190470b831830bbd6ed97c93ca229b265b54c4432f5156a1a736ec56ea1a000658d346e6d40036214d29a000a102c472328770cc46411c2e0c60c2ef5d5d4fa346dcf18002840b11c8ee1944a06623208e17063061, 0x686d32dddf9c6cc698cb49b71725cdb126b97b19ee1a65b7d35e4a20016f6fdb12736001af35fc90d7c006b9d74868000ca0588e4771286408c8238c6cbfa4ce71e31a4868a8a878d0738006c42a2544001420588e4650ee, 0xc3ac403db9abad4590dfdca6000660160588e4651421dc8c82383018cdd82e06108aeaca1b82d63acc03eb4bb96e6ef188bbb724e733564328a51000bbdac6ee6b300fad35aeb6d7086b5cdb9bcf7b9a535fc8ec6324e48, 0xd69a4d1965f78011db98300b8319bb06108aeaca1b8294571b298dec6d72b1bb2068f724630002840b11c8ca1dc331190470b831830bbd75798358ddcd6601f5a6b5d6dae35ce53a506ff298000588e4650ee2848c8238c6, 0x7c8f15ebe57cef9e1bab7a1d5961c7bca74cd9b30b8e0947a736bb3cf25f93566f76b9f0e4e7d70b9cc2e000431b302e3a73d449c2e0002c650dd33c00018db1bb476e6000650602503b91c82c28405866660d636e403eb3, 0x286e082e00002cd9422889000059ebbc06cadf42e1cd0b80010c05c1dbb2cc1ba7464f5dbabda7a43a9b308905a170001281dcf5c6f1135bcf00bf37547411cbf00002cda1b73a610e170e697e000861b6b68ca3b302e36c, 0x2c4406d8ea1da37453364746594da84739a36c000ee6fadb9b488755ce94768001dcf5d7f089056dd55736910ee94750001dc5080b3da7040b415ec81520ac003d7d6377359807d69ad75b6b8d72dccbf05c5fcbec44963, 0x1dc508bdba36f84406d8ed1bad91b418028ceb44383073cf28a30002843b9ebb0e0c3b21b282d0560546d8006e7ac6ee6b300fad35aeb6d71ae42e0db0b8000a10ee4724a06db7c2ca11f2a830094f286f2fb1d436c000cc, 0x1366029a03017af285e80025005877142472dcf58ddcd6601f5a6b5d6dae35c85c28c5f86f1135bcda0c00306faf280a04acaa170000ee08e21d1d3a630000077239284f5c6dbc01dad94180147959542517e0008e494016, 0xa505ec6d97e28db2016bda02a170000ee2840c1cf3ca28c0000b1422503b9eb910226da05e946d9011c169657b4df0b1a3a6e22f4000cc2843b818061430dd9ed52805aab4573c96de769b953477a6fca30002503b8a12de, 0x56220000ee2848e4180ed7940502565517a000940cc1dc058a13d7740c83640476ca21c16965286f69be01555c8ea8d3a55d0221d90c7110000662392843b9ebeb1bb9acc03eb4d6badb5c6b9b8d98ae4b730b82f5d0204, 0x2843b866128640f5f640471ce0b5ed01555c8ea8d3ed5bcba367bc974a7986d8001dc4a0a13d7060f69e6ade6f4df5e51c9028129db0140002f5b50c7001b10c60bd000f5dd01f0110224001421dc220180bd1b6861bb089, 0x75c172ef5ddb93770448db060f69568ed74cdd9e482d15cdbdb96555ba86030bed08a179d28a96c99c06e3631d0c829a099b8f6a18f124bb63b4001421dc330943207ae0536404710e0b5ed01555c8ea8d3a55bcba076800, 0xbbb72758ddcd6601f5a6b5d6dae35c9d90782ee1c5c863cae2e3a929f20a3281242c137416800d8c0a01400002c4a0a1239058328770a11c9a4b58db922facc03eb420c3f063693cc030debbe4caf96330e6dcf39bf3e67d, 0x7aef932be58cc39b73ce6fcf99f5d70c30b977aeedc9112c806384702195418065028129ed3db74cab430a186ecfb5de845792e94548ae0bcb75b236f6c7313380a81d0908db8dc738f7c248ed05a0b4001421dcb7416b63, 0xcdb9e737e7ccfaeb86185cbbd776e488964031c1696536885ded6c805c39c6d8157da3b42e84828c0b4000ee790ec11b146001379f09d01da0006502c4723b8a112802c393496b1bb96e48b807d67ad0830fcd27980508c6, 0x28f69d3061430dd8228a9316d900a0001dc4a00b142198f5cda2177b5b207381555c8e9f6b715bdb3cc59466c81207637b02a000652390584a0771421c9a4b58ddcb7245c03eb3d684187e693cc0284633d77c995f2c661, 0x13123682d090000160ca1420b4006918da0534848902a001c8814028000160ca4723b8a1016d2598358db922e01f59eb420c3f349ddc1c8284618c67c8f5f2be58cc39b73ce6fcf99f5d705cbbd776e488905a05423830, 0x1b1818831000ef1e5e60d1addf3667a72d964be2357c4f1832b76430f55c4bec782ef74716a02a6dc2e048cdc699e7cc35bab55f04b33a0174003bc796e59bb3c974a861e33c177af89eabec36e744241a69872cd6a85c, 0x72cfa043e87a30ab16e165744e7dc59fd7aef687650f4e637c6b47c1ce07c2e8002843b80f81f0004a0664881ce001bbbd77c8e75c6ba87599e5d7bb9cfaeb8f8088415a22cd0311630cf4647e9e43186f8000588e46f8c6, 0x16c35849e8c07f5960acbd03e3b40014207e0fc000ca05824c49800058e445b0b60004a236106000ef1e58ed3e0dddcb3c6430f06a7bbd36e3b400489029234fed0f90e35876800796ef33068d0ba7c1ec37661cba364047, 0xcc01744e25c1da174003cb7783b7406897b0ddf3d3961f6f1832a187839a2a7bbdcdc6ddea513a31a1d0c9fd9e543f4643786614076800778f2c76ae85caf61bbb967c4f1832bc17aaef5f616a02a6dc2419634d19df8106, 0x91a7c1bbb9678cdd90c3c177a6de881d07c0b74e8e6774b9b86d800796ef0f18892f7a1c6dbc6112001de3cb3e0dddcb3c6430f06a7bbd36e5ec003bc797a0344e8b7b0dddcb3c6430f0743bbd36e4e8006c4d8e4e876800, 0x782f55debec2d4419f8083d185f8c01b70b92cf371d0306f816e98c0003b8a16ce30600246bfc0286000039646a5f01e0220f55ecbf0002841e83d0002843b8110220005081e03c00050841883000ef1e5a0a3824e84482d, 0x792e4c969d182f30e5983f2e80011c8db1b6003621741b6001de3cbbbb726ef6600ba82876e7b3824e86dae85ca631ec6906ef235cb3c6782f55de96a36e17259e6e3a060df02dd0ba001de3cb5d0b95ec37772cf89e3065, 0x3e0dddcb21878cf05de9b77c4dd9eabec0cb9e8ba6687026d47d9882f73108313e5aa630da800778f2d2682d3e0dddcb21878cf05de9b77c4dd9eabeccf4e073918832d2f0da800778e59f12186ecf19eabec7839b854ba5, 0x9a1863b26ec5f1b18ad15c6cdc5e6ecd6f3dd8add36a001e5bbc3e0ddf3d3962f88d5f13c60cadd90c3c17aaef5f61b736a970bd8d22d4419f80485aa20f461968ce2d849c1597a1d40fd792f6000a10750ea001de3cb, 0x778f2dec37772cf890c3c67aafb1e0bbdbb977832a35cf5702dca5c38398003eb3d69776e4e62452174630db2f6057400fba9ee4f3408f36b9b8573d46de86446dc7ced3f5165ac84acc3461cd39a002f3db0640c3eef9cd, 0x7b5668f1a730631f9fee8c3d2001de5dcb7370330007d67ad2ef5ddb939891485d18c36cbd9c139add974047d12980f19cd0004a06648c3c6001e5bbcbbb726ef5dc7b0dddcb3e278c861eabec39a62cc43937022a4e6800, 0xb8f9da7ea32d190951b0001dca7d19000796ef0bd9e97b0dddcb3c602a63343815000f2dde3d86eee59f121878cf55f667a27c82a4481502862f39393152054003bc6ecc39746c808ee59f4689d0eab16e16573fa21053d7, 0x6613f6d629ebac2cab0d995328e8003bc797772dcdc0cc177aeedc9cc48a403eb3d68174630db2f67a5ec37772cf890c3c67aafb1e0bbd0cb9e8e6ad502ba007c0fbd0ee89c9b8bcd082b4518815b9baa78ae7a8dbd0c88d, 0x3c79ec0a800796ef2eedc9cc48dad85dcb73703305de45201f59eb40ba3186d97b3d2f61bbb96430f19e0bbdcd8e24be3aa7c48d72ce7ad003ef43b937179a34420ad142b73754f0242b9ea3c911edbd0cadd11a126e3e76, 0x4143b64682dd20224f4ae57b0dddcb3e278cf55f616a20c5ec003bc796dd9876c808edadcb3e8558b70b2b716ef96ded2047118db1b81140ae902e800bbb727315de00facf5a5c0cc16e6ee2290ba3186d97b39a8d91d015, 0x4302a5eab937d862e36a29000ef1bb30e5d1b2023b967d143d562dc2cb669cf8d67aef68188e77f69cc0fc7c452001de17b3c631b4848d27c735872e8a305ec003cb778f61bbb967c4f190c3d5a30fb0b546d39a001e5bbc, 0x430f05eabfd77afb34647e46d23743e8f05a8e8b50c70907390cbd718e000160fc474001e5bbc7b0dddcb3e2430f19eabeccf44f8fec87d1f9ca368a9316e4d1b000796ef06369091ba209f1fd452f61bbe7a72d9c9f13c6, 0x68f8c9490004723b8a10cc08e0c32a84a7941850c3ab77a6dce852d4d40011c8ee28433065047061954253ca0c2861d5bbd37c6ff19e3468e8d8006c737c6f80002c72230d14800796ef0bda293d2f61bbe7a72cf89e3065, 0x4a07714253e69a3f47704c098003912503b9568ed3b71de7529f6b72814f800559b20be1b44d05fde5376152e4f373a5792861ea3c678eef54c47e9407789e1c2974d900002c22e461572de0018ef1ce3a6b4ab800348, 0x2fef290c3c66ecf543296a7dea7c0002d4532ec9f2acd905f0da2682fef29e6e6e6ece95e48ae6dee090c3c677a29c249e8754b75f68a97279c1b18e87be2a1ce014cc69aa79960ca0a4891adea82d25b22ae34c099fb826, 0x78cef4538493d0eaaa0d72692582e36506d0b79b400005a8a65daacd905f0da2682fef29e321878eef40a3ef8d20c8d3537ae4ab8dbb646d0000a1032064001b2969bc0d98002392d0d94006c42d05a0002acd905f0da268, 0x79486337376792b75e33ed74a2a5c9e7015cd8c743df6de2a1ce3cd704f540a02653ed99f78316d048f2811a8d2698d49a7c7a0980069023846b1e91a0000b514cbb559b20be1b44d05fde53cdcdcdd9d2bc915cdbdc1218, 0x4c000944776da0036307b0f6000921b1a33539da36c001b20d9369249539da5196d2000a108410d941b4800d8c210420001dc9d53a8004d0d9af054f234da00039156a468006c602e05c0002d4532ed566c82f86d13417f, 0x77a29c249e8754b75f68a97279c1b18e87be2a1ce3d57a8f1c0a229cc60b49c1da46d2ec9f02602e865f7c55a6e52ce83682d553d3ab69a82d25b66505258c96f5bb80e1ed571a66dab55adcbab5c705993313f789243e8f, 0x8fda31b6e3ececd696c4ea04c003372acd905f0da2682fef29bb3a5792778e0cba3bc003626c726c4d8000ca37cda4003913b0da0006c73b0760000168124e0002acd905f0da2682fef29e6e6e6ece95e48ae6dee090c3c6, 0xc6a778002acd905f0da2682fef290c66e6ecf256ebc67dae9454b93ce02b9b18e87bedbc5439c79ae09de8a7092f55ea3c70288a416826b93712de9386d0da49b06506205e5dd3793e6c8d89a836f5cb282de6c8fdd571de, 0x56a861bb06108adb02f36e26c5c6944923e6114006c42e25c4000cc251aa99aeb16597196f6a18e44bcc20bd92535cec36e001b10c2184001b136392f25e0006502c1b425eaeb6c000f332b30f001a8587ade000da0ec9da, 0x3b01780002c17236ad484a001aa99aeb16597195aac8a5a5a258cb432c114000ca1dc0581604708a0bcc11273d4861bb3ea05e000650ee0c00b0a10161984a023830021aa99aeb16597196f6a11f828472655094c3de50c3, 0x658cd6e32de05f95120a5178b9df3c0e471ee38618452ca1817252d0c249c2f0b91b425e9a02f000328160cc2504d8b8d14a8e7cc4bc9224e003639cf0c2000940cc0941789b1719254a0f98600003309447225e2f6494ee, 0x7de19418d3705f77ef031e05e00016a29977a875502f1428e85ee8f32d2d8228c305e001c8abc1860006523b1420009f6633164b4c5366bc1a1f50eaa05e6116f23ad1e658228600004a238045000328166a11f9ac7550a1]
private def sub_c_0_1 : List Nat := [0x4d05f0bfbca78c861bb3ed77af1c54bc974a2b9c9add6ded8f380a81d0e71ef8263bc0bdb49bf46d8d4130002f85fde521878cdd9eabed45398c16d3405e4d8b9173c6e0bc0017c2fef290c3c66ecf55f68144520b65d860, 0x7aae2743bbd15b9b9f668827da28df812792e896e9377bf2ecec826000ef1e597b18e82876e7b91ba3c0a02d475a40449e95caf61bbe7a72c5f1f13c60caf55f616a7e11a4e768c1064dded17e744098130005599b8da6c8, 0x36eb573d826a30c08938001f84f8bc8891f8001e59bf9892ecdb8265e43907e000604ba41786018f66c72000722ae863800722b1030000722b4017800796ef013680d12f61bbe6ccf4e5b2c8f81f6f89e3218782e4dc5e68, 0x7264b40025c48a934cb1a617b31493800778f2dec37772cf890c3c67aafb1e0bbdcd8e272ce7ad003e07dba2726e2f3418826e2b737012792b75ef9d91f9a292e1271b64e9796661f8001de3cb72c861e33c177a6fe5f4ba, 0x77a6ff363897c59673d0ae74af25b1add024f7cec9d1a6e0bc304d32f6001e5cc48da6df3182604c001e5bbc7b0dddcb3e2430f19eabec316621c9b811525a0003cb778f61bbb967c4861e33d57d99e816927ce51b45498b, 0x2b71813000778f2eee007d67ad35aeb6d71ae6e0660b73776ef5c9cc40542ebd86eee59f13c60ca861e0bd577afb0df8fc25a5a01319634da44db97bcdce04c19375bb059f003c3a12c80a800778f2dec37772c861e33c1, 0x477a4d5a8001994a11d8002511e4f500027c2f4e7e8f475a41b51de0004a06649739e001de17339c001de0de1bc001ee3d5316001e5bd8304001de3762fe00358dc02f600358eb325a003508071f800358826078002e0660, 0xbe6ca9b937a000d6dae60b6e4002f35fc664da8006525c8db476b0f0004a0664965c8000a106c0d8002003f325eb4000652578b1097ac80004a2392c40004a06649257800201bf71daae8006c60ee1dc003dcd1f98d1d690, 0x120240003bc72cf890c3c67aafb1e0a366e798016a5c24e7a86e1137179a3373c93b4ded6accfab836c938009754cc6db7b001949de3cb3bc7a91d69056abf9ec37772c1dd5d2c85a01b187b7a106ad4005e66d4cb6d76bc, 0xb7370330015d69ad6e36b6cc5ae2e4eb9434dcd5a85d408ddf3667a72d965c4bc124e8da689a617ade9b6ccf138ad4006520eedf04e4c783824041ac47e6de83637a0019483bbc17ef1c441890993065bd06c6f80006502c, 0x740e80005a9a50781d000071f9e9cf0003045ff6438f000e172cb8e0019b0c117fd90e14003dc7dadf4006b1b72df0006c939c738006b104d98ae4b732fe60b3d3be316378e737a39c00358ab56f4001e5bdcca577359807, 0x430e4dea9a2756001de3dc6edb2023b6b72cfa1562dc2cadc5bbb9f7aef69d13a1302a405d37074026974b0274d3d5d3d1e43c706aa21e0003b90f21e0003328fba7000748dc52f74c000651b8370003639b8370001c88cc, 0xcc5725b9a046eee590c3c6782ef4dbbe20baf55f666c2f8eab2c8ae7a8dbdb1a1915023679b9cb8e581493ad000ef06e1737de5cc003cb778811bbb967c4861e33d57d84dcd13817262a49b800796ef1ee3d86ef9e9cb113, 0xb8d98ae4b73408dddcb21878cf05de8650ee8d82e93782c6ddf13d57d99b1c497ccb39ea6893e2f3574b98d21f0eb7376687b4de0af38a9e6864b9800d88578af000778f2ee017927d77003eb3d69ad75b6b8d739800adc6, 0xd71ae6dc85d408ddf3667a72d965f13c6430f05eab8946cfb09b9279a25ccbc9a617a622aeb811b99b9d2bc93b4e2a5d4e31382ce38973000b545f36d714001c882c17c2f8003cb77977003eb3d69ad75b6b8d7370330015, 0xa4c8d80039646a5f2e31de3d48eb481da1dab9248c03d1820ce912f588fcd8b01aaee7680039646a5f238bf76da4bf460835790018b0c30355dced0002843b80d01a000f2dde5c0cc0056e3662b92dceee007d67ad35aeb6, 0xd885acb5800760bc8bce669a2ecc0023babba29d8000b819800adc6cc5725b9ddc00facf5a6b5d6dae35cdb91da36d1b3ad13226d13dc70933e1195f9b4ac4c5de04b90c45d68001b669a68e8a48a9711dd545d2eb4000cc, 0x186c4d051c196f0ad1d9b8034ba67a8d2000ef33768c9f15feb320a1a42ed1dca05d2d6ec1df94f49e7020d20003b93d27a000ef1cb3c6cb37189796b17ae9e7ac22186c4c0d14fb3e2ef195fa88c1f5da8004725acb5800, 0xcd9964be235782ef5c48dc2279a1c9b8b15a04b373d415cdbde4add75b085efbaa13226d13dc70929d4693020b08ef4420ad147cf49905bccc59db3a7d18b867ea6a76c000940cc926ed8003bcb8c9d5cb3c67c434afea36, 0x77a89c32910744620093c95baeb610baa76c34c693024767cdd3cf562606a158d20008e4160d31a6001e5bbcbb8f61bbb960cb70330015b8d98ae4b7300facf5a6b5d6dae35c877430f19eabe27d99eadc9733b4441d1188, 0x1766e00d11eb913d7165fad18b82bfbb6000ef1e5bd86eee5b3d5c0cc0056e3662b92dcc03db9d67ad0b9ddcd6badb5c6b90eef890c3c67aafb0ed113cd08d4be66e15cdbde0e6c7139646e3b3136125c9b8b15a266e3bd4, 0x15b9b8090ae7a8f25b7add150e71d6c217662644da27b8e1253abb51a43184e3b6bfba327c20a476ba5d39d23712dc69000b72270635c7b819800adc6cc5725b9ddc00facf5a6b5d6dae35cb960eef8861b139c72de15df9, 0x9683480002dd1473dda800174261d037b604982d39da000f2dde173b819800adc6cc5725b9ddc00facf5a6b5d6dae35cdb97b0ddf3667a72d964be2357c4f1832a187821ddd53d5712ef5f61da1b844089ba2726e2f34188, 0xd1f98d1d6934765cc003cb7785cee066002b71b315c96e777003eb3d69ad75b6b8d736e46937661cbfb640476d6e59f42ac5b8595b8b7773ee89ebbda3027c1c4273520dc2788114d2b94b53bb3b4ed4ef47d3d423058a29, 0x7b0f55f6a68cd99e9f62d5cb244089bb3bfa8d9d1393cd026d8b0db3106d737421024f242c2ddbccf7d9683dd79788b9800d8c0f41e80008ee59f416573ee885d3a09dc5e4ed0007799ec5f1de5c8b55343777a2595871ea, 0x5aba31193ad860778002e95e476acdd2ecf66e28f1de000f70e90c374e768006bcd7db00b98007b970330015b8d98ae4b73bb801f59eb4d6badb5c21ad736e4691731a4001e5bbc2e79ec17dc63b48d5f10656ec861e0877, 0x778f2dee5dc00facf5a6b5d6dae35cdb9b819800adc6cc5725b9a1e756f61bbb96782f890c3d57d8ecddea1a1a577f3d113726e2c56e68cdc2b9b7899d87b04b9a4b7a889de4addcd8e272c8120ee8d4be1de4768291b4f8, 0x72cf89c58ad782861eabec7679a3370ae6de26761ec12e6cb6d7e6c713964093c95baf7d1a97c136125ea3bd44f7807cbaa4ea1dc5dac03bc3186db020b08ee1820a3e7111875fdc580694f5051360033735c46528187000, 0x53230e7259f2d6ed8005b062779d4c800778f71f10c61b6c082c23b861a209f20a3e6c3a76d678897f54c81aa0a2ec003cb778f72e066002b71b315c96e601edcddcd67ad35aeb6d71ae50f3ab1a486aefbd8cf444dc9b77, 0xd67ad35aeb6d7086b5cdb943cf61d5b77cd99e869396cb2e2489ddfbc05f11abe2430f043bb937179a13abd577a2b7373ec0243e4573d4792ecdb7add44e26761ec12e6cb6d789b17677b3fbb65aaeb675566464264005fd, 0x77edf5ef38e73cad44c89b24e779d6979136001e139975a003294d1732001e11bf3bc001ee55d37e0005d8d224e49c0017fd90348000bb783b205d800ca4e645d8007966fc4d800796ef1ee5c0cc0056e3662b92dceee007, 0x726f144d8001a5b25e03c5000ef054bc00002edd9bbb001949c0bb300049cd11a200049ccf99f00049dd9bb624e001f2b6b76c00093bb3766001f2b71766001df92724e003648d231649c000fc25bad3588152f7980e737c, 0x832001c8acc5980007728f51e003293a2812001f0bc47d4001863e1000f202e85d000175e905d0018cf1ae3468ef48003cc0ba174001826eee59f13cc001ac41e662790f200009bb938cf1a347790002e4b7313667cd13bb, 0x1a6b7df56aa2665b8a8c703d66da404771271e4003c28e51dc003dca8b1c8000ca36c6d8006c736c6d8002395beb7c003dca251c0006c73d67ac001332dc5467a46c0008e4b716e001b10b716e001b13639332660005dacc, 0x5dc368a492a6cb1f6381f892c003639f83f00011c82c1b4368002395dcbb8006c4d8e4a895000d88524a4800d55a86344921262d850cb59260023448c127248003c29112300065297b220006528d11a0001288d11a0006a1, 0x7d5a84b5adf8f324ca492a92d57e78cbd97a00350aaf2342c030eaad62da49b1f896c39c509b81ad289b2adf9251b25e80078525e510008e51c0de497000e44308610000b1c88b01600005d91a234001c8aaf55e003556b1, 0x2552ca93000194929250004725c4b88001940b04588b000fa9c739ed55a849996e8d87ace947097b46a8f800d923428d0007d5aab50eb197b58d774969ba4cca8c6cac47ac5b0e797a003556a18d1248498b61434ba6e800, 0x29325aafb6592c002c1c68b34404fc481b8e00016101202001ee51db340006651da3a0006b16e8d160c000bb187584003ead55ac4458b019d49aafd4529292a4654e0002c045d2ba8a000670b0117aab589715dd1de5124a, 0x75b3fd9a97a00022d1f127258000ca438870000ee4ee9dc003ead55a864b16b5be34e3cd4e97aabeb08451262d86b51fa542863c80078531a8f800ca531a63000ca4114228007d5aab50eb1a3f53a5eaaf167584e95c7, 0xc68001e16c94718cc00238430f19debc7a3b54cdc1b9c248e000610c2384800612c22ca708800d8864cc98007d5aab50adf1a72589996e2a31c0309ebabd71ee400017753ae38003ac2db3fcbd92034ea700025033248490, 0x1667e2485c8000f0aa9d53000f72a9d5300053497a211266f27a4905dc2ceb1c7900032910a210003b939272000fab556a1d631e4a6a774389aee451f4d60031a51f92c92859d2f96c5c68f8003264ccb7633b34928e94b6, 0x142240dc46c8f2114808b61ad2071b9f8438003556a1b3434d6fc90a5424f1b800d43ac75526b5bd7210e1b88d824050bea2346123ccb1c6c2da4847900075b1a6360006f099cb1c68001f551f25e5363cd535dc35ab1cf5, 0x8f37200032cbdd79da1b4cb771e40031d68cd42df26b001aab58b2cd42fa947c194d64696f2724385ad6f8d3abebba3c8b63ad71c229eb2a33c10e0007d5aab50d5e2a28864b52a1431e40026b5bcfa88d6aad43ac6e421c, 0x2d7aab58b2cb919506b16e08b720006a11a6b7cb5eaaca84ccde4968ee2872a000d55a86380613d66dae3e37ca8001e1651ca60032939cca2003648d215d8ec006c92f98e8002deb918e4006b1d54cb2f7340bce9af2431a, 0x2ed98400385cbf97c003dc71397c00657cbf95c000bbcb197c003962fe60b3665977cdf5f13e05bb99defe6e1d02b9b1e58000fa72be57000faf2b657001949cfe560006f0eb13396b954006aad636fed832cca8003508d3, 0x70cb74640e9762e30550ac020001d939830211c5566a3ce6cdb18aa0000b065097cee0005b0d61274c739800cfd1c337800cf6771571dc000f2cee1dc000f2ce11c2000f728b5160003328b51600049f30975c7b9b4003bc, 0x7ace49ba3c408ef29bb3c6430f55e3943754c31cbbd0020dc1c98a9cd6de5d4813020003626c702604c0004736a040186700bee97370100004a1bf8300004980838bcdc7a1e48100005080b0ee250330183ca6ec85de7810, 0xcee52f373c02c91f5e4b936c79d96e98a1d3696c0a32276001de0121d2003293a3158001e593b154001ae0130600031e63d6b404c003ca7a0f6de23d672411dba3c6430dd9e3bd5286e09d5010cd39b9e4ba53d0040003db, 0xf28b5dcd54cb350bc14d0b32c8aafb3c5ac9dc70379956390a1276002ee6a1078f053451659964557d9e2d62c35532cb61784bf982cd99673d3be7badf4be235020f88b70d61cf1a0eb4df1daab8181c21554cc563b3, 0x4ee8993b001b249d93b0000f28b32c782ef9ee9c24d1960ee66f2dd6c1665334959cf3b93bb220c4be235020f88550ac3cf025d9b92162591ebbfc8d0dbc112349e35990c94bd1856edc4588a36f03713b001949ba1e7, 0x7b9529c300072cf04b72ee658b324452b494e08006aa2dc35b58aeeca9a84fc1bc3ad95450c8c254dd1bfcdf1da36e89b740002ed6ab7f00195dc765f73c4ee374df3b944d0b8e0c7add0003bc1c485c002aecbf9b49d93b, 0x5dc358b737471839c585457a0da5ba000cae4ee370e0a27644ee3d0000e3b2fb9e18c85c7063d1c00009dbc41b64ec0013ba263b5e2000d55ac43092a36ce09c6000176e09c10002dcbb9cb3c1704e19254b19119fdc1000, 0x2546d9c64774954ae59171a4c0010e63a7b59bb1db6371cdbc54653d630675532cd425ad6f8d3b915856f374a94184951b69271dcc9a4a96524c006aad624a8db49391949925545926003556a18e128b2a8a1a94003556b1, 0xd63499ba08b14347eb0d4acaa35873b7400149b556a1d63289770d62dd721b4b747a03bc480b31cf955ba0000583bc77800d5435a936a1160abc73b74caa241ba000d55ac6934a25dda8695aaf6e94bc485c8001aab58861, 0x3b966ee4000cbe382348dbcdb528006aad426d8508e71262da97526001a8b526aad63a9f543d0001aab50b74a4c611e808ba9560eb0c709ba4cdba000d55a84458a1b0754e381bca94003556b194560dc10b07a0003556a1, 0xb9039c30cb2cef52a8d9dccd535acdaae1559e0e1409d534c322890411472478e32439266e80079682104000c8b91f22800c8f919aee47000afcc99960c135f3c000722afd5f8003b83b66b66a00195f556b12022daa551b, 0xd438e9cf38e832f6b3763b6ded8c54653926dd28d365b07374979eb37074b2a8e71262da97374001aa9ba36573ce3a8d583d4337557d61b346f31b55314337400657d54dd1b2b9e71d46ac1bdecbfa85e86b19ba64c99d26, 0xa8d440e12aed040035516eb062c33e681000fae6ae7c00194a6acd5001a84dc6aa25f954f5c7019c39c498b6a5d91c003e59bb49ae4000ca4f71e5811a4c001bbb967c5374003e14ad24c000ca4ac95800639439aab58b2c, 0x1603bf416859bf1bb436470002fc5f2aed0c000f268376cf9ddb846cbefa4560dbcdba140065fd0b97c003ebd09a14003dc7c7a10003e505da0c006573c8790006833c8790004dd3c8790003cb3c8790006c946ba0c00513, 0xd25a04b71849be773434919123bf498007d7643490007b9642c80008e1a374700037875a9568d0003685ce77a57a2c003910582e45c800caefa604e5d7cee6b556a1d624bcf59b8cab91d770d62dd4bdb42bfd0239db288b, 0xd2a0006524748e000999d6cf9a50006aad43a4c458a1d282d8eb0e7d26003556a1d25a046b1841cf9574a0003c9a0ddb3e776e11b2fbe9159975cd6aad63a2f472eea56da349e821b79b749800caefa604eaad43ac5b42bf, 0x9645c74c800d2960ecd695d30afe97cb22e3a6000583d28fa604e5d7cee6b3e1939642e74b6858d32fb4b89d55da600009c17d2cf4b800caf46ecd9dcd2c00323eaad43a4db28ceb07a5073d9a1262db4ad2ed26001f0a47, 0xc22c34c0b63ac39f23800d55a4f50e981ac5bac18e7309a6b2ae95d30001f5ce2d34003294e29c4002ced2ed2ba60003ebb3b674003dcb3b6740009337839f49800c8faab50eb1d264a8db69819da655fe92d0391c0052b, 0x14cfa1d18a6000058660a614c0026ee9dd3c001e5a0fd3a000de1d6971a70003cc1c2384004dd7ca21f4d8009bae874c000d55ac55fe9811633aa2e995dc4ab4768e001aa8eb0b6d62afc7392a36d2ca34193d3000355647, 0x303ae8001e424faab58b2cc72dd249e8ed25a04952ee438ab1ed3b6ca98f29d0822993c411158d49a98003e58c9a9000142104208002aed3d8f31eea0d440034fa10d40000531826eee59f169f000ef1ee652713965bb0eb, 0xccddf62e9dd3a001341b46eee5ded3887ae72186b712c7968b2be473ae35d43accf2ebddce7d75c045d2087cb6c78f8c3ed8a0000b43e87c001e66c0d82001ee512b705b97b05285fb000001685f0bc003ccd75af8003bc, 0xd82002d65bb65fa74003cc5ecbd800016893124001273c8dd341bb67ceedc2365f7d2871563da71172358c93d7da6f1ce54d54cb0416c1d3b521a407989d1380001689d138001420f21e4003e5d3ba740035bd900b9cb082, 0xd42abf471d2166ab1f4bb6438f69c45c8749a0df3bb708d97e04e5d735a634d88b19da49770d62dda06a292a308da022e82d2ba16370c6d0c3855709dd3931f516a689d32995034bf779624af6d3a15f608340016b6f2311, 0x49f2bb74558fa5db21c7b4e22e43a4d458e72a030d6324f41e818381e41ceb9b9778753066d64001f5ec5d4c0036303907200355681d0200350eb1d65adf5aeb6d02000951b6967138001e424f95f556b16598e5ba493, 0x76e11b2fe9b9714d4c99332dc2866759ad24d2365dfba19b336732ada16e2e7d5265d430000ee52bb40003ccd9bb38003bc5d1b34003cc5cfb30005c4b7bb29ae32cb61b2c005c6b7ed636500026cda25d6b70003b9512a2, 0xd62cb31cb7492791c1a6a155fa39f4c09cbaf9dcd654d0c2762769397064e5d6b21058f28650c00079093e57438dd1563dac73951516b1926fa604e8655d975f3b9a13badddb388b90e9351030d54cb350e4755fa38e9683, 0x7c29835900024faab58b2cc72dd249e47069a8557e8e3a42cd563e976c871ed388b90e935150cd65b309996e91da4880b658d3430006aad439f1b2984d251b86b6cc001aab50eb126c64e48e7c202612376b200195d576aa, 0xc8e0d350aafd1c74859e54a19b33591932665ba8de923b8d9769c69a180006d0b9ceedef69800d55ac5966396e924f23834d42abf471d216795342d0c18dacb661932665bb493658d22e480ed191db48000edcf72eb68800, 0xdaba8b6667c254d97492ee1ad44e471f8a180032a6aad623b7596cccf84a9b2e92da9b54003ebda9b50000d65dd971343c17d0f99cd409a26da0fc3691cf51aa288cbb9b50001332dd46f66000cafb4b556b16598e5ba493, 0xc8eabce968e069b4a86686dac2736aed789da4e860009714c4b76d700195df4c09d0d975f3b9ad55ac5576a213bb333e12a6cb9bf6a6d600049f696aad62cb31cb74927a8723aafd1c74859aac7d2ed90e3da711721d250c, 0x57e5c6596da0006f0eb550b205ad57e55db40036c10191d1b899ed900124638936db0003556d2ce7b57498e7dae75b6b0000c26da966d500022c5852cda400093e576e8ab1f4bb6438f69c45c874902758c93c73aa9966a1, 0x1ce22c58545d04da3410001dba8b6d0007d30272ebe7735953556a1d63b5b592aed442776c9eb37074b2ac701ac5ba376d600195df4c09d55a8758ed63b9a1b6c9eb371b536d6d6000faf6d6da001b6a3806136c4aac8546, 0xd05aab50eb1db7b70808d6923a49b46de55fa08006aad43ac5b49363f12da380a10c24ab6eede0004d9b4369965b74006aad63238fc1339222e46d545a271a0956dc0002d8eb48edb6003556a1d627acdc1d2cab1c1770d6, 0xdb8fa604e86d55ac596493558ed90e3da711721d26a1a185ad6f8d3d05a146b16e08ba565bcc555e0d2276930680032bbe9813953556b1dadb6b41686db9b5737ed4d04001f4c09cbaf9dcd6b213aabb6e000cbafa5f3b9a, 0xca9a3830aaf8e1954999d6d2ba681a000d1da4b470001ac5ba3765400049f2bb74d55ac596639926ab1f4bb6438f69c45c8749a868616b5be34f41685813953436dc069b5a3806189c0d000133d39b5800127caf8e72a374, 0xc48cf74100024f7231c8007d6dd2860004d0e5dbb9b478396ded36b7d0871c4371749499ba000797770f821cbc0870005dc3e27c2efa1c00049f58ea1d54cb10e6396e8ab1f4bb6926f69c45c8749430b5adf1a7a0b42834, 0x7b4e22e43a43b9a88e0ed6dc2001f5edfdc0001343c17d195a048b01637736f80024eab1f4bb67d4f69c45c874988b6f623c488036f000d3e801000009bba3b6f0007967ff47000c4588711000d04cff10e2567b88400623, 0xdc00c770ee3912ff46d101105a3289c7e0ae9cf725e0dcbaca65a00dcd790c36e7000fa604e5d7cee6a374c5120247096e600174c186e500177ef031edc8003714699124db7180020319e43933dc400093e57558fa5db3ea, 0xd9011dbbbe86d6dc56e2ac7b4e200894608cf8de8ae85cf78374000caf6c1f4c09069432386dedcfa1b6e6d6dce000f2127cae0d286470b60ab1f4bb67d4f69c45c8749a0df3bb708d97c563d7cba056ee1f82666f0eb692, 0xddbbbb56e908db2349f6ae00194a36c6d000030046ad001aac066add5fab806000d540335800c001b5b398e7ddc000460b1967bb400351dd7767760006c4d87276eb000ef1b316add4001f2ee8dd2003293cb7b8ef1cb02e, 0x33188a33cd516f354006529bdbc40032cb66cfd9f623de0000e0e7b1b6319bdcbe17223234eef000ef0a3eb00005c46d469d5e000f2127caf6c01a6e9dcbacb763e9159a0ddb3e776e11b2feea813975cd50c02b773430c6, 0x91b355f80820ae6500a6ad32640633994000dc2ee3fc0f208afcdbb8fbb0539a19d237e8ca06e8cf2f2100963280000b420840002efde0623a44000db18c09aee0310996e2edcd5d5a64e69c6716d354000db18c8a778e91, 0x12ee9a1799aa001f0994328000e0e7b1b6318135dc5b86d1e0a567aef6b6402e6d6e59f43e6dd1addc43716ef97056409cace69caeb074211b426eaddfbb4ca20ad5a64e338b61272e0ca00004dbc2d86ec3839ec6d8c6, 0x1b4d2e09c382e58bfbbe6f39b9ea3e26de2e72c3c17bb9df790da0b0c0a9a2da6d8d25a462a4591f8bf21982dbcc003dc6d8db0002396d8db0003bc0b0160003cb36e742596f2001b1820841001aaad9eef000e456d2da, 0xd04420ce467de6001cb17f6f39b9e4add77cf51f136f173961e0bddcefbc86d6d39ac7044e0317e1b8b556ad02897379ef437e5e5f8b99976110220002841102200072cf069a1bf5b46fc003489d48b23f56643208a0b6f4, 0xcc40c777bfed041072804415d9bb343b321866a33844001bbf413962fe60b3d3be3165f11a810782f8b556ad1b42e73bcd505f889bcb6fcdcf011a3c9727944225c4de7024cd33b8ce6c56d90597eee2e2a42088003116ef, 0x72b98b5d031ddeffb41041085a3a43904205bdb168790840000b424dec000771284668cc006529d9bd40065220c418003cb393bd0000b9382273716aad5a36b3ba5c9aa0be6b688029889cb6587c45fddf1823179e96d48d, 0x432e2db8bba72b98a3feba08dbbd17b70771a0b28288d1c99e3e5c4208994000ca4ca11000677172368e089cdc5aab116ad0289726ae8805f3582226872eddf2e3d1368f05303d710fbd1ed6c87d0f98836f5716dc519e56, 0xbc77bc88a9e186916fd4c7a5e5b37c8007b8f2e9155837bbe0000cca45488003bc1b3bdc00652999330005fdbcecb2d9b3f67d88f7a000ca533f47000d14053116aa4d0e5dbbe5c7a26d1e08447ae21f7a3dad900b9f348d, 0xde9a0b7c8aecdd9a1d990c33519c21000d5441b316efd052fa6aa6572c5fcc166ccb39e9df18b6fa5f11a810782f8b45014c45b45bcb6f6c79b9e02341d2f51e4b93ca28656e99c8fd1fe33ccc461bdc4aef8b62c094cda8, 0x159a0ddb3e776e11b2feea813975cd0159274334c5dcd6fbb7578e71282de5c5313292245c9040856f4cab5ca81b8800677172368216d3da32f85f6e2d5588b5682f9aa995cb2d57c45fddf3c120da38c118bcc5bc33d6ef, 0x978654ccdc5dc4000939e476da0df3bb708cee35f3707d22b2dc5db4a66625e6fb000faf78ef1001abf7c814df51b4bcefa0002e40a53491ba2b7d0009131a49b6f900195c939e4069b9f74db3d05b7b116aeb61b97593e9, 0x508338670000552b19397dbec001e4cae49f73eaeb600d374ee5d65bb1f48acd06ed9f3bb708d97f75409cbae69f53d7558f680ac93a19773116addbd6cf41288dc477017efadc023378cbedf61320be8c9073ec4a273, 0xcf2ebddce7d75ce7dd116eb8d98ae4b735fc811483a0cc6ba5816661c93b8cae6539e2629b831162741ff05aca0a48141dd8fe9ced7aa246d69f3d8e400162a7c5663ba77400370dba64e5f67790889f1c6264b01e37b6fc, 0x8faa41b9dcab92ba3314f0a25718eea820003b9411dd00177003eb3d6badb5c6b9b8065b305b96eee5de73e84d0daddd3b26e221cda3da710e94c0b704d2595d1e5b7af968176c876e119f1ecf748511cd3e473ae35d43ac, 0x3e198a894de4a2182954de00032928a510009a0b2b7772ef39f43a273e2e9ebbe473ae35d43accf2ebddce7d75c766e0660bb8daddd3b26e221cda3da710e94c0b704d2e8f2de5a05db21db8467c7b3dd21447346dd0c88c, 0x73ae35d43accf2ebddce7d75c9a0b2b7779cfa1cfba22dc4ccec8ba505379dacb4d108a4e7965001700cb660bb8e5debbe473ae35d43accf2ebddce7d75cddde736b774ec843a68368f69c43a5cb4594b7133bbb77ae4ae8, 0x630c7707cde00005a134260009a1e0be6d91bef2e4c20cf05d4168c504001343c17d195a59c1707adddb5bba05db232e3e672a119dc1dc7a2dc75d39a72ef5f7e0e42caa08005dc00facf5aeb6d71ae6e0196cc0e5debbe4, 0x16fee335159e0032e2684c0f05f34c26b7771cb9b47b4f5eefa737d195a599dc734e55bbb6b774e2043b74cc56f6d7501544da98b3109bd6e6f760f4a2ccd9f33fc0387d67d3f4ab2f8c98e42ca9540034ac90d32dc800, 0x97c959255c6a55bb37428200064e5f4b35aaddd343c16d6ee8176c8cb8f99ca846770f45b8eba6e1bef4beecb8ca09ad88284d6f433a584ab8cb3c5d9baed812a8004d0f05f3260cb93092a83c3272f92b5c659ed56eba55, 0x9b40006522644c003621552aa0007729c538002efde01f2a080017f3059b33d6591a09540046932734e338b62ca00259ad54d1bed2a8e42ca390004b35aa9a37d9934ab9894133357e954006529b4ccc0016e4c0f041e193, 0xdf600327e4c35f998002d59acb33763962fe60b36659cf5a5e348d0a7e394bcdcabbc003291eab94000bf982cd99673d3be6fb98ee50e5c9e394003bc1cd728004dadbab57764d6966b312e1cfa5a8a69f800d104fb454b4, 0x72c5fcc166ccb2b56599c1782f88be6ddd2fb93762826c62bb37668306f696ea9c763210aaa2651f77aec9b2df9bf4006529a27a8526fc000f73293bc6ec861e0bd54d1bedd1b81152e4cd89b2c9e6c8006666c193b259af, 0x1202cca6d2e992928a6800ca5326648001dca1d43800b1f4aaaf22544a001ee23b476001e59c6e00003294c1dfe0037eb962fe60b3d2d5966705e097cdbba5f341837b43ed6ea9cdd8ec64215544ca3eef5d9365bf37f000, 0x7a8f00c167a1b45c64d4f467e53eb4e15c081a0a72257df025390391fe01380f0200181380f01000cc6fbdf667fc04003bc0aa9c80066e68ea464fa2500050834068000b7b556a1762f27373da4e48956fd9a658a1d5e4f4, 0x4c3178a6800d8c1a434800d77a06ee6bb0003b94528a000f04be235020f88bfe6e15cdbd1a65177cf506d1719e9c08a78184eb857023ef4d80e6e65cb68fc08001421dc0600c0007825f11a8107c45ff370ae6de8d328bbe, 0xcb2f88b88dad54bbb6e97c783a856f54ec685356ee67cdc2b9b18e946a041b7a347a8f772c6816597f55e0ef1a624059d2e49424e594c9e04a291159c201857026bc435aeedadab072cfdf7868b5ed7041dbd59bc05dc069, 0xcb8f45caeb010e11b422fd0a9bdadab742558dc000168776d4006529cd6ac006ddd55a871a6374a2cb2952bc5be24059d2e434001de0ec1d8003552ee5bda86a763429b66869adf9214a84994d000e59df37d2fe60b3d66c, 0xf05b5b71d74dc1ae263c5754183f04000ef17f703000e22dedc46b8d62f36322a0c96835060003b946a8d000f05b5b71d74dc1f36375fb6f41835b4c730aa80dbe040018fadc368f05ed6c805cdadcb3e66e2e2033b77, 0x6e2e22933e605db2043f04bf96b95133eaa41a99493d9073da248c6cc2aba6b03d27a000ee13d9ac4f4001b4748f05b5b717cc0bb6428d03f41b81f04b5ccfaa906a653174a87055455d6829dc8ba0030d62b10484224f05, 0x7b5b201736b7d0f99b8b8b711959cab9ad743b2930466e1a110d1d616cafe5924a4ad7f55e0ef1a624059d9ab57c0b1c60444f1767a15027abec755bd06098ea80c61b7abc75000778f70750ea000ef17dafb000f05f436b, 0x8ba000f612fc24bec003cb3d87b0001420c8190003dcca4ef023a686ec861ea9ad354e4dc08a943400363080100001e59b729a001e59d027a0006d171d43aa96f12a0c26d8f5aeedba535343976ef971e8e5b368f05eb887, 0x1992524a000d0d5484e117a7576b30eba000470d4c6acc20001611734d1a88b80055d7508ed520011a66b686a0c002ee2821f1414005dc6e99609eb96782ef9ee94ddbaabae98130602010d6f4842192152fb888770e14b3, 0xa453d943f06000ef8bf98b55d74c099aa100fdf8280072c5fcc166ccb39e9e0bbe7ba5f11a810316f8b2c0ac812eccb20a7780d8dc9d057de1a00c506d75c0aea5d335bc100039646a5f076aba929a3041ad5ae3c0800128, 0x92877076cd6e04001cb17fcdcf256ebe215cdbd5d182cd99673d2d5d19358768db9088a26c275e055806829fe040033f8b63ad961137075aaa726b4841dbc1c00494e0c7726b70700036c76959e0c35a4a48350fc18003dc]
private def sub_c_0_2 : List Nat := [0x3168d4be09c17c31a59d42ab0341f79170d006383dd936576aefc6acc24969d571cd095d4e2327af82cad313bf1538f6257001ab75180bd4baa353f0700002f5480b000f72ac5580019fc5b1d672c5f32c5dce0bc1ded702, 0x435bd26b0646267722242ac264bf81000bb8dd1cb3c177cf74a6e5827b2cb6e97f3059e8c59d616d9ff827024aeabae981306085cd554e9ac7712b8007b948aa70006e99fd253962fe60b36659bb8f05df3dd29b9eb2c13d, 0xe04000755dc6e8e59e0bbe7ba534b8e5827b2c9252ee4e5b74bf982cd99673d2352f83692be34a54341f7868031c0b822bad5e3b46df08107a32b8ad54ae00187d4e659c200009c17d4d7820000d177de0aaeba604c18080, 0xcb19aa5924adbae58bf982cd99673d3e22f8aeb84ad5d1935a420db44cf6b370ae792dbd6ea289b09d78556053e3438480072c8d4be2d5107a32b8f0a0018db6eb0fe04cb3848002fe60b36659cf553a4a0db16d1a6950d0, 0x7ba5376e8da2e295d1c2aeba604c18080435bd26b06c3b9112151ec25f8491c00096492b1b6dd72c5fcc166ccb39e9e0ddce13c104e0be18d9fe59d421a0fbc8b868e0f764d95da8d43f96806c09e8e11c00077813c27800, 0x2fe60b36659cf5634683ef0d0063856f461e1908bf07186b4069d9be120005f2d55c8e28006dd72c5fcc166ccb39e92bcb33822715d4695c83429524a82c1a00c70a4ae0032938a4ae001770ea6e8e59395dccb04f5e0bbe, 0xe16001de2f1e12003116ef65ba091c0002e23a9ba3964e5176ee65827af05df3dd29bb74bf982cd99673d18b46a36977238598afd2b8ed1b6e2ac6f091a0ae9f7f0413845c3424abb26caed4bf8d598452d3a14a0006db96, 0x309d5f75b1296cf6d9710001a08ce19c000f2c95f0f001b1839072001b76c6d2c3ae972a74bf969a3163c8479289b373dae1c001e59d73ae000d30ed7140bd664d7e1a0006d97f3059b32ce7ae1645c6870c0002f84e52c, 0x7b580d2000d8868cd1800ca534a69000d55aaf5580072cf04be235020f88bfe6e15cdbd1a651780e4ddf3d43059e9eee58df1bde4a40537a75f88d359400f4d663ee24000ad824c7dc44006c6048090003cb37a6f4006aa, 0xcc5c48d222b2b78f8d2000d55a099fdb0cc579dcb3c12f88d4083e22ff9b85736f469945e03933059e9df18b6fb962d50dbd5788a501acc398f99edb153378ef7dead58c692dead4b869990cd2347914d2409210fba02eea, 0x469945b1bbe7a8f77555dc29a60b3d5aa1b63b7111a4b67b90b43ee82a6f44a22212b02711a5bdef3d8d20002b456f1f25b000e59e097c46a041f117fcdc2b9b7a34ca2ef9ea3ddd55770a6e5827b6a86d8edc45a099fdb0, 0xa21c50003dca31460003dcd0fa1c004da72dc4de08894b930ea60dbe28003294c3986001cb3c16045e6a67124b9c4c003967832d2622dae24003294c4988001ee54ca980036301d03a001cb3c12f88d4083e22ff9b85736f, 0xe285a0bfecd259c54633023d3c5000518a21c5400652796fa1d1b966ef96eee1f02597809600004d6ab56acfb61bc372714dd1a01e084834d30c8309ce2800329048090000136ad9b56a967db0de1b92ee7146e9a1d81518, 0xe59e097c46a041f117fcdc2b9b7a34ca2d8ddf3d47bbaaaee14dcb04f4c166ccb36ab111a40e4076da682c47892d9909cc45a24c826b61c50adead0e2ce6eb1a684ec78d20002841c43880004d6ab56acfb61bc3725dc, 0xc396f99eb32bdf7aae4dc4634c6756b3a64391206800d5577032ee4ddf6d19fdb0bce192efa99c441c9e097c46a041f117fcdc2b9b7a34ca2ef9ea182cf4f76d50ed4b7c44adc09c398f88433d45725206def37a2422e40d, 0x29b9609ee8267f6c3110722fe60b3d18b6fa5f11a810b5436f878ac812ecf75108780e4cce710e16692069a4000f04be235020f88bfe6e15cdbd1a651780e4ddf18bd5577032ddfbc1b92da6ef67f6c2f3a9981b280d61ad, 0x15cdbd1a6516c6f01c9bbe7a860b36659bb8f74a6e7a3179609edaa0ca05e06ddfdc96d05f09cddecfd4cf1781296eb89aa35b8fade91ee2dc5c000a7a746b48edbdc7dc588f7170017e6f1b2fe2c001cb3c177cf77555dc, 0xe312505f09ca746a89063eb7a6af8b1a4000b58d5cdc356000de9d7963c6000622d54dd1cb6820e4cfcd25dc782ef9ee94d2fe60b3d18bb5436c76bc0e2ee4cce3ee82bbdcded4ee2e0035537472cf04be235020f88bfe6e, 0x29bc5389f17000e59e0ada6a3c4e96a5ca9836e61f13001aaaee37472cf05df3dd29a5fcc167a3165f11a810cb04f5f15aa1db88b411a467e1cad8662e2f9a1d99836f39a5bc10c334b74571b57dcec432a37cd777ddc299, 0xcf59b32cb631d2e95eee581b63b4f193d29bc4b8a02d5b4cf1f8cd70544d8b8d7ccec55f186316736c58f1f2bad491a9f19000508430860005087702a0540035566204dab6ee3962ffb90b43c177cf772c5aa1b63b68c13d, 0x59935cb89369b56c0c166ccb39e9bebe22f836d9a50e51ef6b37719cec2b9e48bec60d8d6eb391d3696d891e63d75a87000d5598adfdb06696a8136ad34cb32ee3962ffb90b43c12f88d4083e2cdc2b9b7a34ca2ef9be982, 0xca51ce398002511ce39800778b85708007b955aab000d43c6aefde063dc68006a1bb9849885edc2984d8e329bd9c68006aa6e8e5aee65827af05df3dd29a692d9e62e29b9032daa04dab4d317f2d0b6a5a02d7e2218155bf, 0xe32450d20000584508a00072cef9be97f3059eb366597c59b8573631d2f256ebc17bb963555aa1b63b6ee5b3cc5b90b4026b7f6c356acc34dc5c681e3e324f4a6e23e35c4b8a330672c8522a5c5b53b6ab1715d36a38c800, 0xe15438006aab5436eee37472d960be17f77cf049ebdd316534d25b3cc5b90b471704d6fed87140cbab5662da34d35e5a17105a971f882a10d43b11f1a660ce590a45c61558b58d35d2b86b3de6bdaa3d8e34634af6b0ec73, 0xc3a002ee374cb04f5cb17f3059b32ce7a8d2341e0bbe7ba536886dd2f935a59f0eb1ab312e1795c89ab762c5c5f874001bd3af4aaab000d04cff116dd72c5fcc166ccb39e8be6581da36cd370c575c37870d07de69034018, 0xc3ac0a9fb0f5993581e82fc7c9a92e719cd52530e8002fe60b3d3c177cf74be23502062df11082190273419acdc2b9e4b6f5b12f11a3b84a5c6400374cb17709eb96782ef9ee94d2fe60b36659cf51a468556a21876a72d5, 0xd2f1a4686ad5abbb29fcd61ca5e5665caa1c000755dc6e99609eb96782ef9ee94ddba368b8a728ba297116addde8e3417096656f6e250ed2eaeb0e8a5000cfeee374cb04f5cb3c177cf74a6edd2fe60b36659cf51a468556, 0xb5588aee374cb04f5cb3c177cf74a6edd2fe60b36659cf4f8b4bc691a155a8730f5999aa6b494a9c0bc863024d535dc9b8b4b98745685850505c347190016fafe53fc3a001880f4c251c45ed3f000e58bf982cd99673d5aa, 0x6faf88be6585b48a6e546a04434242556b1b4b11554e804f688666e464e4dc5bc915ab75638e9b89659a4716c55c738e8006277b9a53506359238e0001948a9150002fe60b36659cf497016d2c8d43438d800ddfa099fead, 0x7c45f38c8ed1b669b8670de372d16d229e3b72a350d0aadc3aa75c4107a31a45bebba5fab006815d08dbca75e1c001cb2352f8b56eeacc6939b94a3daaf6a72ee8001dca514a000574e583933f2fe60b36659cf4f05df3dd, 0xe31c374bd0e8ebc34006528eb1d4001288eb1d4006dd72c5fcc117c1da36cd370ce1b2520171b107a325fdbea1b20c3421f82bc34003bc2e1c64006efd04cff56daac45771ba65827ae59e0bbe7ba5376e97f3059b32ce7a, 0x49d7e0071ec3df23869d1c5f2be324b016316f807000778c0580800472be17c0007967bcf7800c6db772c39661ecb1664b2cd492b81702001771ba396782ef9ee94d2fe60b3d65827a62f115aad5bbbf4133f0e5c3b8cef7, 0x4ae341962cc965359251dca552505b2f9001949b6a570003aaee374cb04f5cb3c177cf74a69711b429786e365dc5fcc166ccb39e9bee978d2343812d5dd935a59acc57e706ef257a5563783dd93640e525093c718be5fa5d, 0xcd99673d3e201cabae98130602037a2f942e481c9b8bcd02b7373d415cdbf8754ecffc765f4174941a258dc5504d5c8e5d98d46580700055c27915dd19ecc4d455e3e3a000ee1c2967c380063672c5fcc166ccb39eb2c469, 0xc90d318d720c551e5a0ac8c658ac7a0fd6ad1a8e7dd927c3f4005aeb7ba7790000e3d9ff7858d590b8459d9be3e00350e12bb8c438f00055d74c09a1ae3a000755dc6e99609eb96782ef9ee94d2e236852f0dc6cbb8bf982, 0xe460000b40b816001e0f1d1b65fcc166ccb39e9df18be17c33908d0c9f98791000783c746d97f3059b32ce7a77c62f85f0c1a176730b60c9dc84003962fe60b36659cf5772df5fc62cc438f6f49bd8556aeece3f7b9a5649, 0x3059e9df18bbb9717489a9c2bc06351ec1fcaf39280072cf078e97f3059b32ce7a2f88d4083be316f890d1aab5d6f4564097665908ee6e780d8f81505e461a00c5df61d2838b15b627c7348ec1de181198f24000d7041c0b, 0xd29a831ac91c9c00374bb99609eb96782ef9ee94ddbbc378e8db1fad72dedae5abc9076e362fe60b36659cf5c838b313e399ff7858d1a1c978ff01653c9b051ece4a000bf982cd9965df37d57946c6a726000dd1cb17f, 0x8d52447f71f000dd1cb17f3059b32ce7abb99609ebc1e3ab546df0dcff634683be7ba5376e8fd6b96b99fb3ede16f476e36317c9b8fdc5cc26a6350fe922b117df1f001949622c4000dd1cb5dce037b6fae91e4d378f6726, 0x1abca4003bc1aa354005d9bb5ca32664b6c1ca000322e4dca0003576a582b930006e97732c13d72cf05df3dd29bb7786f1d1b63f5ae5ae5abc907697f3059b32ce7a3179fd9f33fb1a3438fb13beac5995dc5c15984d49ec, 0x1fad72dedae107bb3920edc6dc9f8fdeee39ca701613690cbda3a92beb80f90f2a3d982af13250e5766014dad1e73d92800a3724469f2a000dd1cb3c1e3a36c76ddc77cf74a697f3059eb2c13d62ccaf9460ae187b28dc91, 0xc6c5fcc166ccb39e841b5cb5d6f792b25bbe1a15d2807808ca05c849ec3438fc02036a00003cb16c35849d0fa547438f8001b63b5cb17f7c45f1ed3792b22ba424f6500a0000374bb99609eb96782ef9ee94ddbbc378e8db, 0x1b181b036000f71de3cbca4dd9ec66ccb39e90c3d5bb8a0a82988744294000eabb8dd1cb3c177cf74a6e5827a368b8edd14bc357700ee3a36c7ef22501c08070006e8e5aee65827af05df3dd29bb7786f1d1b63f7910ed, 0x44bc20003cb7b8ef10c3ed6ecf633d66ccb2f89e0a68ccf9b857363024b55ae35b9d58a86d855b4bc08005dc5958941b402d195813addfb2cd6edeb6a62cc42f74de694d3324325000ef8bf98b35a20ed74025940db12a80, 0x72cef8bf98b6fa03aee70f159ba9e0f1d1b6f74a68edcb04f57768de3fc2cc166ccb2f89d997c46a040b23636df9ea048a7092320528e9780e4f373c91b45c7842d5b1b9fd5fa8064b6b9ad9acb2c9d6b068c5749cb8162b, 0x370dd9ec66ccb39e90c3bd7daf88be5333f0bba8dd222d79fdf9d310d8068320939008840fbd77b59b9450ae792d8d6e812b4647b1f7218a90ccdbf21000ef1e5b767b05f040024a13c8400652d20699909eae1a00075374, 0x73856f1663e522d1cad5bd93ee88d68f8b7d1e8000ee4dc9b8003dc778f2f290936ecf633d2187aa8d4be5fd0d806afe576900885eb820c52474d547a8f40009447a8f400363020040001ee3bc796da5b43c14d030e9e090, 0x6af420003dc796ef3291f86d2da05f09c9743b4635335dd48afedbf2f88d5f1376430f05ea8107b09a33667a1879669e1b8121c868d8552d79fe988938f4ffc0fcf6900565373d77b59b854a7a15cf25c9b6f6c6b74544e4, 0x7d0ab16e2474a2dc5bbe5b7a2e8ded53caa14c4c08877107485996b16cdc008a6928ce90f29447c74202a2057e73203580c0005083586b000f71e5b8877548adfe62bb37f71c204a805727b01f7fe0682760362ccaeed508, 0x4d8ec4bb3b000363a023ca001ee652019a8f52ab56d2da05f09c9743b4635333f0bbb53d22d5002f481a666a7a805800778f2f293dc56ada5b40be1392e8768c6a676ff315fdbb9c34061f85dd48a3d6c805c11db5b96, 0xb86a943b3f30cf6c2edb510ec0000b3f37e6002e4c3b8484d9f98000dc1da2107600190d8c2e3c953dd012a50003b952a0200171194dfb622130e2ef60f21e31c1e00016eee135438a0006539137c6f8001be38a780ec1be, 0x63c7c6e233a54ac4f7a5ee694a9400512b60b89a8b4ac88a94006aaddf7c58addfbc0c78f0000408e8475e5971051f096aa011772d52733e0c42f96143f81a8fbb29be2bdf10b3f664a22782e82d57119d9e0b64cf59d5b1, 0x894a94000ee4e29c4003a11d7966f41e5d544d83b5dfbc16d18f3113f96cf0a5f05eecc9528760007834133fbd1aaaee5aa67b6c6f7e116217818f2a5848d2ad86f4626a94000cca470900033dbdfaaad8e8267f7a0045aa, 0x5c21dceb88cb4e11c6947750dc1d6269cf2eddd7846772f8f3eecf1d6eb9d26590ed84ef79e0620cf59f6825ef886efde0be07f1440590b2001889f1c209e0fb4f4a08bb4272e09e144937a71c950918485954a16400016, 0xa80a217b9ff2b93d83b0000b2dacbe235794f190c3cd78e720e4bbd0b20002cbba0b2001d9059558f3764059000e61d90592cef3ded37e7adb21c0bc643050de3859000e61d0bb2c257a0f2eaabb89a1cb9c87c8f5ded6c8, 0xcdc2a4b38ae792fe96ecef634d7aefb16c2984ce40080019b994a792012a0e40001dcaa4b38001dca98a3800284100200002843b8138270004a23b143000ef1e5e82c44da5b46c808edadcb2ac5b8dc5bbbd17aef69dd059, 0x1516f5ce1ac016001e5bdcca4ef2dfe62bfaad5b4b6817c3184e4ba1da03005e220117a377e9034c68c8a1e5d047a8df33f0ec1c8be2357c4dd90c3c17aa041ec26877b9b33d2dacb3be0b80d97ec50c1384090c51c153da, 0xddfa0832b16310101b50d016565020000218cff12872334fb820000796f71de652ddfa0b112f55eef61bbb967aafb59faf15df87005b813556fafe316018001e5bbcca4f61bbb96782f8b36659cdc2a4573a5726dbdb19fb, 0x7c48d73d662ddf9a1c09836f39a5bc1aa5ba2b8dabb1cd68dddc040662cf6d8ab7b29364b5076080001e5bd86eeb77316efd05772d9040bbf6f83b1436641000031e56d364a1800bbf780c4876000f2dec66ccb2dddcb67a, 0x9a202c003cb7b8ef3295bfcc5bbf4133fc4436c76dfd5eebd5ec377cf4e586cbc17ab250fce38c52032ae040cdc2a405ba5727870fdb3db896f6d8b3b6746a189e4fbdec852e4d1018001e5e52778f633637772c5f1d53c1, 0x803659936ab7cc580580079798b77e82c447fdbbaddb896f66cab7b62714fd0d90017703b188080001e5bbcca56ff316efd05888ffb7772cf05bb33fbfb9b85480b74ae4f0e1fb67b712dedb1676ce8d4313c9f7bd90a5c, 0x3f14c060001dc86c6c8007965f1cb3776d6dc4ae024b7d8a50200c000f2dde3dcca436c76dbfcc57f7116efd04cfc065223f27ff14b77cf4e58be2357c4dd90c3c17aaef77c00bcd0ea5c09836f39a5bc1aa5ba6d5d8e6b, 0x11851cb816a6cc030001f86d2da287d2b5dc5c0000b11192c8a38007b85f1cb37710edadb8b88b7f98afeddc90e35849d22018c5939c7e2b97999fa8d9f8030003dca445f1b584705db22dfddfbc0199fe80c8fd3d86ca8d, 0x36e742591ff00143cb70d692920e791894ea724003bccdcab36437615c07d4541f312001e5e527b8ef1eb9f86d2da2ee3da2f8e236402e08edadcb3e8708dc5bbe5b746e7dd1181022dc0a33a44d2118a23e3734870060b1, 0x311bca43c7e1ac24d3aa194dd48a7b01f5146261a15376886d9fde6beb7d8d690065529d3880002d1490d8007b8ef3293cb559b210c1b44d19b9bb3c95bafb457363024f7db78a8738ef5eaddc1a0a08328f87446212d9c9, 0xc92c93c07503f5a5528008b91051e1b8c249e0003dc779949e59b45599bb6437615cd8db78a8738861dee62bb896d38ddf4eb1f895ef24e2001de6527b86d15666ed90dd8573636de2a1ce25b152e4d0c3bd74af5432b16, 0xbb977d3aaa56cca9a3f4a036e740d69aca715c695dafc7cbc41ed22cfe1d695402126a94003dc7969a0ade3e0488aeae2eea4543f3f9b73a14aaaf09303f009530007b88d4be6f290f1f85b0d612656e9163e0488adfe832, 0x4331f976800778f2d566c84306d13466e6ecf256ebdf1527e1b4b68e3f25243c83cfe7400fa8aa56aa57733fb1d7d589aed00005a032a9000f2dde3dc559b21bb0a97266d10c3bd7daf551a97c4d19b8fc5bfcc57f5b4b68, 0x10002592b3436cfefad3bbec400dd482374001ee6527797f6dfb16559b2032a183689a337376792b75efb9c77af54fc3692d4bb4adaa6c598f90c94b0488af8fdad8b10160386e54c001de3dc7966d1566c8430ef5769b7, 0x1da36c059f8e0cf5c062accdc6d3642682f88d5bb2187aaf39ed82b15ce95e48a97daef73636f6c6b75c9e59150049ce3df3fe9c5d10a754a1958b2a6de521dfe8b61ac24e917118fd3d93aa6e03ea28c4c342a6ed0dd219, 0x36b9b8090ae792dbd6e84913d74589e05bf230cdd1ff9cf684b58a0000474601ff3fe000943943fe002dfa75cdd98ae962c1f2a45a3c9f374003292689d8f05f439f7442fc15800779949ee5bfcc57f55ab696d17700436d, 0xa4543e7b25103f4c45b0e2374fec5888ca6c03000067099746e9081374002198310c94d93c0e2000f2dee652778022dfe62ba604d575fd56ada5b436d056e58be2357c4dd90c3c1020f61f6ccfcd99e8506591c4481c9e68, 0xba604c5021a018f0507b966ee020003bc797949ee5bfcc574c09daa3f0abafeb696d17710d2dc368f05ed6c805cdadcb3e8710e11eba9d6e2ddf2dba373ee89843a13020440637028ce905f89f4d2118a221cb4ef8dcd2ee, 0x16c358498e23751f85888ca54280000ee45a6e8003dc08eb73642ac7b4dac6b0939e14494681f8c4388003dc80521c58d955dd3c28901f140001ee1f86d2da27950f456bbacad330622c45fbfd13e001e5ab5b7f988042ae, 0x22e90a239a05c518233e3438f5dd139f06174f315aa3f0ab9b4b68bb97531e63d4e6ba04121013e5d4500bf13b2e84f8007b8f2f293bc7d011dcb3777a2dadb89816e09a5d1e5bd90ab16e3da710045d2144734e89cf8a0, 0x41ea75acee84e73ee791761417482bec066a38b2764f428c0e7989f0003b9430e2000f7134830ba798ad531e487745aae4e66a1128954d5e4280003dc797949de3e808ee59bbbd16d6dc4c0b704d2e8f2dec8558b71ed388, 0xa24bb979534b33a2859519ba17490329123d2b8bb000ba3709aa9750004a2358a0001949ee3cb7780c2e9ee4cc571ad51f855d7736402e08edadcb3e8558b71b8b77cb6f45ed3d7302ee9c4370022519d2046438f8ddc09f, 0x6ab6b19cb37b706dc00652796ef1ee00856ada5b45dcb547e0185d3cc571b7209f2f88d5f1376430f04083d82d0fb5dea68cd99e8504c1cb3a007d9b7484e4dc5e6836b9b8090ae792dbd6e84911b744baa326ab75d9aada, 0x1b623c00367700ab1078007b8f2f293bc14cf61bbb96782861debe246a5f0041765ab9e9c4e59b8cd455ab696d1773721681403ef40668726e2e60e6e15a515213c9024dbc24add11b75cdbb5516535acb0db28a002ec5d7, 0xb2b9ed77170a2436d28b3999d50d02b1eba0514003dc797949de176011719a8eebbb3b915ab696d17732cb8914cf61bbe7a72cb54be2357c4f04a296841eea4504c10259bb4008f15cf25b7add11a126eb9b76aa2ca6b596, 0xbb87c1b4b5528a83d02dd063d6b19ca1a1ce358a2800cc4b9e8921a001338768dba1f5697720f000f2dde6527b87e3363d86ecfa1d1ec8558dadb88475b8f69c4011748510c0b704d221dc5ba272ce7ee33696d023858d36, 0x748118a23e3734516ebe4e63c84d0d5d0bb13cd0297a9a028a3c47f1f423c000ee55686800652796ef1ee5c66a3ab4fc66c7b0dd9cb02ed9011df436b6e2ab16e3da710044a30467c6e8dd2144302dc134a60dd7767722e8, 0x6e2b71ed388022e910e087cc50fad75bd105c5907b13d2281702144000ef3293dc7965d8042b56d3772e3351dd776726ee411f9b1ec1f06ecba36402e08edadcb3e810eab16e371746e89c5bd77b4605c42736e004534946, 0x7978e3192046ad8aca2800ca4f71e59f86dee55bf377cb6ab1f13e86d6dc5862dc7b4e2008ba4438f5d30369bb93cd399446b8d6edf20f4088171c144001949ee3cb6de19cfc3686d2c31306d172adf9bbe5b558f89f436b, 0x426a9d85944dd451df78a41b29ce5f0db28cd6ca2972380290000cc380700001caa50814e055a3800002a1727de5c800067cc50fad75bd105c5989e91c2bc05911460011fc520c4a68150a2d0187da30520006b8514a2800, 0x38a83e67067dd436ca39c02e451000652796ef1ee08fcc57655aead6d0da4bb0086dec31306d172adf9bbe5b558f89f436b6e2b71ed388022e910e3d1302dc1d0bba05c119dc3e310ee69d139f746f5f765dcbaf93b25867, 0x56ada5b45dcd5b76452360c9f93319213616814a25aeb7aced9c2fd6f76a4622d23d533b0d1a9148003293cb7b8dbdcab7e6ef96d563e27d0dadb8b0c5b8f69c4011748814fc3ba05c119dc3e3734e89cfba34c0da5b435b, 0x4e740d85b3b9e7a0b751f828f1ff47e9090e518002ac618b71ed3887af98aee06728d0f939e8ca02510003cb778f732936f72adf9bbe5b558f89f436b6e2c316e3da710045d221c05c119f1ba273ef44041764c023f316ec, 0xda2ddf2daac7c4fa1b5b715b8f69c401174887043b9f774f5f765dcbbfa7539882a030f951031a81190178209dd5acb0981001949e5bbccc56b9b436961898368aac5b8f69c43e210efa1d13a36d6dc5ebddc426a9ca25df, 0x6d0da586260da2df9bbe5b558f89f436b6e2b71ed388022e910e02e08cf8c43b9f774f5de8eecbb851b17a0430219e1f082d19c5a80b131b29ce9c6918aeac70ae04e020827326c5fa5b6b1946000f71e5e52b7b6b986260, 0x6d6ee939d01545a31b543e62cc4018e014095023202f041506b5a2f302001e5e52b7b6b9b4369da2e21bbbbaca18bd025c54e74055136aa80c598802fc258567705e31c2ce7305e000e442f05e000f71e5e5277998adedae, 0x9dc7a914946001949ee3cb778ad5b43692ec02186260da2df9bbe5b558f89f436b6e2b71ed388022e910e08773ee8debbd111f98b765dcb7a5182f181bbf782e2867d8a8117f082c70ded0283dc4c178003cbb7b6b9c4087, 0xdd8ad5b4b68bb8dbdcab0c558f89bf2dc4c00b9b5be86eef5ded0466e2ee9d1b9acb621dc43b8022e910e0a40bcd71ad94634c4fa5d4ce05e8171c63228a812fe1812c36fa81a73022002e2d4162d810c724698e60400652, 0x430f89bb0aecdcfb7343c146af633d669306b75d8e6b2faf4ddebe0de45f1ed381cd9965ea9a62bc4f8bccba9ac2712e2b70631a6ae8d09e6866a6c163601572854135e290006529a27a81685e000f73293cb0105d847e62, 0xcb8e590c3e26ec2bb373edcd0f051abd8cf59a4c1add7639acbebd377af837917c0208dddc3dacd99642f1a62bc4f8bc8a49753584e25c56e0c634d5d1a02ca79a19a9b058d8632ca015020c5a148003293cb7b8ef32e396, 0x7c4f0534667cdc2b9b1812152deed289c45928052000778f2dee6520105d847e62dd8ad5b4b68bb80472e3965aa8d5f1376430f05ec0ae7ab9eb37669cd0e04c1add7639ac200a4bb3bf3331b0c9d92cd7811000f2dde3dc, 0x2d24ae798a4000f99e0a685aa2925d469138290003dc797949de3e6e04f04be2350209a333a34738dd854e6e5aaf633d2187aa36c5205528b2811915bbf3b0452000139986a0145000f2dde3dc7cc861f6b767b19eb36659, 0xf71de652796020bb08fcc5bb2ec8117cc6c8f53767b19e9e0ab56d3345f1268ccf9b85736314792f27123744861de9c67a88bc7326610975d3a97c46a0411a39c1539b32cbed6d1772ec6321f289618f02b5d6f5988a4, 0x1cc8bce33a20922916dced257bca6bcf30623421122528b8e0520007b8ef1e5bc14d0b55bb3d8cf4861eabed46a1dc1056b06274279eea28c3b4a2c9b7fba30a28009751a44e146000f71de3cb6ec861eabeddd44ae7992b, 0x56ada6ec9b2148ec5e4efccdd9a0520007b8ef1e5e520105d847e62dd976408be63647a9e0ab56d3345bb3d8cd99673d268430ef5f697c46a041f1368bb8b7733e6e1528d1ea0ae738d8c090a37bf75f2764b4ea21091a66, 0x7b19b32ce7a430f55debed7c48d4be5dccd0e04c1b79cd2f69bc2dd538578dabe07639ac2017dde5358a33d356e0c4685df9e68660b0551cd5eefe02062cc4300945000d7041c261cc001de0117ccf05bb0082ec23f316ec, 0x792b75f6bd8cf59b32cbe215cd8c093df2f88d4082347397726b1465042c5d153fc28ac27198e31b940c080017b38e388b32bc001e5bdcca4ef008be6782ad5b48082ec23f316ec148178bcb684d0b54d34ba4b95749f376, 0x7c59b857363c25770c2ba2a0a861e0a68792b75f68127bef551a97cbbf7813a986c2863ee28557efa3041c7eae2740c6800796f71de65256ada004176022f99e0a685aa291b488fcc5bb02f1a6974270af612430dd8a2e6e, 0x792b75f6bd8cf59b32cbe215cd8c093df1525f11a810cc5770c2ba2a0a63588055c282d0e983329f0064168c0aa00363033066001de6122f88d408065621850a7f23bf95dc2ae8c7ee154003dcca4ef1e5b767b19eb36659, 0xcc5bb008be62f88d5f1376430f04083d87da9a33667a5ab9645205e34c4f8bccba3822712e55d28b9b91a3d415cf25ce3635ba049ef95ec246042ace38e22d1d114a256580afe50022001ee3bcca4f2f092187829a1bb66e, 0x3059b32cbe27665f11a8102c8d8db7e7a81229c248c81d2f01c9e6e79279dc93d71b45c57768de3fc2008b2ca9cb56c6d2c500c96d735bb2c9d6b057ed188ae01036c4b85944812000f2dee3bcca4ad5b4b68bb8020bb08f, 0x190295be8e9780e4cc5eea29b9609ef1d1da36f85812c45bbcce1a4d04b559f872211c42b068c46500a02d96aac1a384dc5b7ccef8e5c4e2c048000eabb8dd32c13d72cef8bf98b6fa03b878acdd4f078e8db7ba537858ed, 0xd04cfc39108e20154633f58ea1634670a9321a1110a4bf8da939138148000c3b16e3d1c66309014800385bf58eba316ad600aa0007537472c5fcc166ccb2f8aee00ee1eeccbe2350202b0b23636def05df3ddcf502453849, 0x53377ee1316c0640191c71b86618a28002f88d4085e0b7c52c2c56e7ee088958000243a80737472cf8aee70f7665f11a810158591b18a52fef01c99e7724f5ddf18b6fbbaa04bc17ba534c167acb04f46d171c456ab7799c, 0x72cf88be235020591b18a52fef00c166ccb2d25a412b0d0c5afe6020b0a659527a28afde05dc2044c92bb0c3c28c8f28176b765140035ac38cc4bb176001796f63546b6d3b1f352c6390da25c4636c82eb17600095da4349, 0x46a040561646c6294f3b927ae5fde066e8139609e8da2e3bd12bb2c598516de92b4e4fdc9c0580d0062efc9f5339dafcb5ac7c0f412571256001cb17f7928d4be6582561a18b13804527d37576186afb094a51684ac00257, 0x2fe60b366597c57700770f7665f11a810158591b1b6f782ef9eee7a81229c248c814af033765827a62c6d171e152803435b28a61d8b3108e38545a9009ce5d8005fc6d49c89c145000290090ea01cdd1cb3e2bb9c3dd997c, 0x1ce59f15dce1eeccbe2350202b0b236314adbde0bbe7ba5fcc167a81229c249e7724f5de066ccb262c6d1710b1a30bb0184ea516ef98762cc438f471c2a2d4484e396eb31b41c1c03326422272ec003460ea6e8b5409396, 0xb7bc5b8e691627bc30234759b3a8a28000243a9ba3962fe60b366597c57700770f7665f11a810158591b1b6f782ef9eee7a81229c248c814af00c58da2e21a391c0b28ad6cc3b166211c70a8b520139ca28001d4dd16a812, 0x16a40273981000e58be235020368b8de0b7c52d3970a7ee5d8000ea6e8b54093962fe60b366597c57700770f7665f11a810158591b1b6f782ef9eee7a81229c248c814b9b9e4bc01b45c4bb3f74e4516f05dfb7c52dae30e, 0xcdcf25e065827a62c6d1715aa516d735b6b85d834181bcd82efe2727ee4e3463490226171c32d252ca93d5f3aee7b01a8b48004a40014206a0d400129c08400948008e2af094929000d1d66cea30a0006418762cc4238e15, 0x27a53696510384ab8a2800e16abae981323a4ac000ea6e8e58bf982cf44a463217ba604c948001d44ac94dd30604a4000121d4dd1cb17f3059b32cbe2bb803b87bb32f88d4080ac2c8d8db7bc177cf773d40914e124640a5, 0xdca63ed72ca64b89441836804048003962fe60b366597c45f11a8102c8d8c643be6fb9e87498bdd57706d1716b6d72cb1764ea606b05fcd189c9fb98f000b556cdd331c0012bc94658634001dc28a614003c14d1961df3dd, 0x365729cc8e5147c0117dd74769d4094f31d40006d1711d5771ba396cb05f11abe22feef9e098b27a040c137d7bb9b33d14dcb203b878ac812eccb26ea14f9b9b7b63092f24748c80242917768d2524acc2f1f31a63ac6e7f, 0xb7970c41dfc6936f6e23561d4000ab956c706bc00484abfa311927584a63c003166217d09480072cf88bfe975aa5977f66e15cd8db7bbe7a97737e8654aaf05eee58dbb359662bf9a65ba9524adff05b31039dd977b17dd9]
private def sub_c_0_3 : List Nat := [0x1d464c5ccd61d40036ee97bb8e5b2c2d52f88d5f117f77cf0659965020609be9c14abbf77f66ccf41947c66ecb3025ea0ae792dbdb1add4683a7288ea2e264e69e7f57f4ad2548882b9881b12931e55d141afb260887cc03, 0x11cbfddcd6601ee0026d6b9812e4da32d98b5b4b4b93ae114b73d725966b3ab26e73c038004d19602396531e73cb28001723735889931e001ee3cb778dd9ec66ccb39e90c3ed1b43706e000796764b28001c8981342d5, 0x159a0ddb3e776e11b2feeadbbba772eec771af9b83ea558f6a49d0cd37bc69ba4dbb294072267b5cd5c75161bb6d6eb384c044562dae2a6904dc003cc1d43a8003bc6163a80064ec9ed80720001c8981342d51d405403807, 0xd5e770ca6ee19a000f2127cafb8b73eaeb600d374ee5d64fa45668376cf9ddb846cbfbaa04e5d73405649ddcdc02337680797c7733e4bc2e2afc9b82fe0e584668901674bc6680016d1bb6d92f2c2000f2127068054b8be9, 0x2b24e86583c444df56eded64d447389416e6525c1dcd0c0bf7d1b000079093e8376cf9ddb846cbefa4567192df890ca000d556a89b8003c849f2bdb0d06ed9f3bb708d97df48ac0694300aee7dd3bab72eb2d5db8866ee3, 0x6e10272eb9a06805649d0cd3177311137d5bb78ca6b26a239c4a0b71b12e3779dcd0db90e030238d98d21c8da8c6f86d4891b0000df13e37c002dc5db5e6718003cc3d2700003cc1b03600065719b6c1f4c09cbaf9dcd034, 0x3d51fb436dcdac360003ea558f69db2a2d186eb521ea000f84dd1ba000740720ea3b3450f48009ba764ec80079684cec800c9993725b603a0001791fda28728001e424f95df48acd06ed9f3bb708d97cd86ea19b6c1dc6be, 0x57fb925c2739e208b681ea9f688b12af60a46c041057ba37498f20f00005a259b000079093e5719b6c341bb67ceedc2365f7d3024563ea7aeab1ed03402b24e865dc361ba86c2ee1ac39f709f83947a6ecee44e73c4116d0, 0x6b8c52f2a2d000fa9ebaac7b4ed80ba73436870003e58ae86c001e424f95c1a5dccbafa5f3b9a812360466e019b6c1563b67d4f69c45c8749a0ddb846cbef5c0ac93a19a634de86d5dade9b52c18c3849bee5d44bb8b76d6, 0x265850990009ba4c899000d3e4c498800bc57e13ea2d00049cf23b6d06f9ddb84677197df4bea558f69c45c8cbae69ebe9b97088b12af60a4892b7a2db5c919ae066c558aed632e4480000b43648c0018f548b58cbb15dfa, 0x7b4f5d39b88cbafa5f3b9a76da6ed74fc6b888b525fc07ac42f12240007932b9270694327d96e1ac055775dccbafa5f3b9a8122337068376cedc2365f158fa9ebc93a57a2e7936857f00c410574480f5168f08dd24497931, 0x2dc4cb4a1bc3f1bab73513d1700c41057996802dc5e430c4c8001e424f95cb7034bb9975f4be77350244668376cedc2365f7d4ab1ed388158f5c0ac93a19a6e7d932dd3baa80eed978d71115bec4a8917b13200195df52ac, 0x76cedc2365f158fa9ebaac7b54300a932c444df56ede328d467da225112f2da6ea4013c981132000f3344a0000079093a0f0697732ebe97cee6a048d8119b8066db0558ed9f53da711721d268376e11b2f8aca18055770d6, 0x6a2801812240007932b9270697732ebe97cee6a048d8119b8066db0d06ed9db846cbe2b00ac93a18870994fd6d04db5bedda710701eeea55d3ca95aeed5ad4500302264000f21270697732ebe97cee6a048d8118336d8683, 0x8b2890001e441e0d2ee65d7d2f9dcd4091b0233700cdb60fa9ebaac7b405649bb626408912273a702e5b4484264000f21270697732ebe97cee6a0488cdc1a0ddb3b708d97c560159274327eb68dbb4e3754f2a56bb89bead, 0x398730002786eaa57641cc720e0ce60009ff0ec0ba780007932b927d06ed9f3bb708d97df4bea558f69c45c81580d00ac93d7c1e6c55f9c4c15f608390a54ae106ea4e2001e62694d2001de2f74d2001f2a2444800139a19, 0x711975f4b9a7ae0d00ac93a19afb4dddc02e9ceefee4b7ad6dae53a4496bc1ea69e13c67778d64e2731f9b683f84b0fe0007ca4b096000ca4ef1f43a272ce7dd1b6b6e3770964871622329596a6cc4b0004dd3f87f000016, 0x7cb164fe0003c849d07834bb9975f4be77350246c08cdc0336d868376cedc2365f158fa9563da02b24e86132da07f27eb68dbbbaa7952b5ddc249beadb68d4500302264000f265724ed25f52ac7b5b4341bb67ceedc2365f, 0x99522e16992e2bb969187d5b4de63a4550c000f2127d06ed9f3bb708d97df4bea558f69c45c815905f536eaa90bb8286de866a00001273c9a0ddb3e776e11b2fbe9159af97b16f0a50bd3c00076da0eefde03f819938800, 0xb604c95168c4e3b8066e8376cedc2365f7117200ac93a19af8f55fc0f38a9ada78b70a003304c50d5201caee0a01500199485ea5540000798bc14a8003c849c1a0159274db8f68376cf9ddb846cbefa5f52ac7b4e22e4066, 0x26fab7415e605e780c3d3748b31cf000024ed25f52ac7b4e201a0159274335f698cbaf9f4d8b96d100e7f8791a33c4b8aeee1214267194d050bdada86000f30688d100049cf26570697732ebe97cee6a048d8118fa9563da, 0x7b44c95168c4e2a00f0273264001f52ac7b5b401a5dccbafa5f3b9a81223138ee050c780f0000692fa9563da7100d00ac93a19a6cf06ddd333ff749e00007909383402b24e9b68376cf9ddb846cbefa4566eaa565c577709, 0xda11954a8001b6318462433c775b3d9c14148402beb7a285c65d4ce8380e9430005dccb15fc703784ce5c280000facf01e0001971343c17d0f99cd409dbe232881e000083c1a5dccbafa5f3b9a812360460cdb60fa9ebaac, 0x2e3b446d3c16d6e59bbbba05db232e3e672a119dc6846e26d16e3da711ac1b83e8a4ce932db9acad0246de7bd6ef5eee0446a36c1966f0dc8a1939cf34340a94ac7d1634b514c04075339085d663d6c6a6b39368001b5822, 0x711721d26a20694300aaee369ab505210000f84da1b4000f05cb02ed91971f339508da11f439a8122b1b5b7104c958e08db18d770b88da369baa5f4691186d0001c104c958b8ed1cf636d406ad6046d0da000d0e70413256, 0xf960a2ab001975f4be7734fa9ebaac7b4ed80ba73449715072a5a28a98003bc60aa94004dd41c8380065d7d2f9dcd3ea7aeab1ed034a18edaee6d06933c40ba73449b91ae5bd52a001e60ec50000093aac7d2ed9f53da, 0x3c849f2b8cd2640d2ee2ac7d2ed9f53da711721d26a21b02b341be776e11b2fc09cbae68ee6eddd47810801592623370536173add07db0d30a01ebd0c52aa9a788228a8aacf535cd3c9e2dc6250cd521a46284fab02b4278, 0x558f69f48acd06ed9f3bb708d97e04e5d7340d2ee6eddd405649eb7a193c768022119b829b0b971172153348a91338335bcade55d5300024fa61405dcb7b7ef720f362aa5431608c12ca553000d8c188310007cb0414a800, 0x556d22dee28bf63cd8aa950336b160d684fb8970c2f603200093dbdd317ec79bea7aeab1cd8fac112980c819001b180c81900049cf268376cf9ddb846cbefa5f52ac7b4e22e4548bf3b057b5aebcac4955800cae79093bea, 0xbe71d2658941f4000f23b67ceeddf53d7582cbab46254faac4005bdbf6c5553000cae79093bea558f69f48acd06ed9f3bb708d97e04e5d7340d2ee1dcddbba80ac93d6f43278ed004423370536173a61403d76b9a795321b, 0x7ceedc2365f813975cd1dcddbba8f02780af6c34608219a8400ac93119b829b6b741f43278ed00334eafe62ac56c41a42a61f5bb2e22b13d28000c800798c115880024fb81f4c09cbaf9dcd69862b80158dacc343e934f19, 0xbb9975f4be77350246c08cdc0336d82ac76cfa9ed388b90e9341bb708d97c563d702b24c991dcd45bb7751e04209e0410570329cf7253a6b8aaedeb480320032b9273c9a0c1a5dc558fa5db3ea7b4e22e43a4265a886c0ac, 0xdd29ce790cd00079093db0558fa5db3ea7b4e22e43a4d06f9ddb846cbf0272eb9a7ae0d00ac93a19a62ee0cd1b1b8046019375acb6e137dcba89770d1dc9a2e95a736d13c6790228062082bdd1ba4c780c800cae49cf2034, 0xb70718290df264001f58df1be001ee0df1be00134e821f400093e570696c00ce85558fa5db3ea7b4e22e43a4db433604e5d7cee6a86015bb9b5337c70d0c6f0eb542d2423018bfd1b0001f53d7558f6a865dc375acb72ee4, 0x7d4f69c45c8749b6866c93d06f9ddb846771af9b85dca193cb460d826fab76f470dc84c921d461b4d474c280812800e00881bfc2cdf050062ff0440007962204400024e7932bdb06a3a0ddb3e776e11b2fe98500fa604bea, 0xd0aab1f4bb67d4f69c45c8749b6866e837ceedc233b8d7cdc00ac93a19a6eee4f2d183609beaddbc69a380fab67b9044132cc690d8f546a96368b8b5b0a26c0440000a0145fc05100079093e57068056d8019d0aab1f4bb6, 0x9ba8010000079681100000caefa6049f8cfd8db436e09124c8001270696c00ce85558fa5db3ea7b4e22e43a4db43372ebe7734f5c0ac93a19770442194e751b720d88e150b6f1bc110001770fadde360001e424e0d2d8019, 0x9eda1b8253a444d7312dae4a6428003ea558f695168c4e283c00127cafa0ef05df0cd6c066be976cfa9563da71172204d0cd30f9f498e7ce7a1a44bfd105a301ed57bf32b313691214802fd5ae4084280035a6b98a902000, 0x98cb9a45dbb79711ab26900049f2b9e406805686019d0aab1f4bb67d4f69c45c8749b6ad80cd159a0df3bb708d97c446ea1b44c8b8ee9dcaee35f370813975cd3d7927772efde00cd058110790a842b70147dbaafd07c84, 0x3ee7dc003cc5faaac003ea558f681a01592608b681ea4f0000f2127b600d0446e9dcbbb1f48acd06ed9f3bb708d97f752ac7d4f69c45c87480676d685cbae69eb8159274334dcfd9ed404116d02a8889adb5c82d8970d62a, 0x7d4ab1ed3d72149cc0ad0c033a15f4bb6711721d26dab60334566837ceedc2365f111ba86d1322e3ba772c09cbae6a49e9bd0d9cc73ee028fb755fe7ce089a5512789fed21a4aab3d57f01cb105c37faffecc3eead40069f, 0xcf8afa424f6a029a4116d06b94d601dfc07ac411693200079093e57069771f52ac7b4f5d398151b4fa5db388b90e9341be776e11b2fd0cd36a8b462788073fc3c854072d26fe71e621caaff5ff3eeaf8001e424f95c1a5dc, 0x6805649d0cbb85c48527356a4c9b46dd28e0c63f3fdd18428001e424f95d5a834bb8fa9563da7ae42939815a1806742be976ce22e43a4db56c0668acd06f9ddb846cbe223750da2645c774c09cbae6a49e9b913b80a3abf, 0x1cf1a099ab500049f2b83419afa5db3ea558f69c45c8813975f3b9a02b24e865dc6d04db6ed3328e0c7433fd82c2083cd5a264000f2127caefa45668376cf9ddb846cbe223752ac7d4f69c45c87480676d5b0813975cd3d7, 0x24f95c1a015a18ab1f4bb67d4f69c45c87480676d0acd06f9ddb846cbe223755b0d0a428992b5dc124eee65d735024a3abfcf82e74a6e919af5c4168cab52127b3480f3b40aa6cb4397f2d7a696214c51683d2a800244901, 0x996e15a8003c849f2bdb0033a15563e976cfa9ed388b90e936d0acd06f9ddb846cbe2237510a2640d3748cd813975cd015927432ee2b5dc051f4a0b92a900c110799095695120f6b76badeb6ae3cb8795554370550001e4, 0xa679fb39abf1cf4c77067c56a20b4655a9f09a43ced0438550001e424e0d0446e9b6006742aac7d2ed9f53da711721d26da19ba0df3bb708cee32febe6e0f5c0ac93a19a6eee2b56b6d72ad3480f2733522b50016ba1f253, 0x2144c81a6e919a05649d0cd377704168cab53e1a4079da16d765dfc0636fb8f2e1d2946eaa1b84d2000f2127caf6c00ce85558fa5db3ea7b4e22e43a4db42b341be776e11b2f888dd44289903419b0240ac93a19770aa686, 0xa036e15faa24f0cc715d6c2b64280012706822374db0033a15563e976cfa9ed388b90e936d0cd7ae05649d0cd37771a4079d96733522b500079093e57b6006742aac7d2ed9f53da711721d26da159a0df3bb708d97c446ea, 0x5449e34a5b81cecc480e2b93c56caa0007983ac758003c849f2bbe9159a0ddb3e776e11b2f888dd40d374db0033a15563ea7b4e22e43a4db4335eb8159274334dddc2144c8aa1934d2ad6ad35bb5d0fade83102e131a4e7c, 0x6d07e0738b6ce7a19fe8310995b73e5b8bb6b4ccc6f12a80001a015926edb156a40f29a4001e424f95df48acd06ed9f3bb708d97c446ea069ba5563ea7b4e22e43a4033b6ad86981d74334d815bb96ba1f5bda020c426349, 0xb90e936d0cd813975f3b9a7af432ee10a118864aa68c8fda1b3f6731ce428001e424f95ed8034111ba772eec7d22b341bb67ceedc2365fdd406742aac7d4f69c45c8749b6866c09a19a6c0addc2a8d6dae269da0d26e24ff, 0x19b0272eb9a7ae05649d0cd3777085622d5bb7b779a6d04a227b2a24f07637008cdbbbc50782f4e73fdb571e5c231e8dd303704280046d05a8a40a6902a9224ec000722760aa00024f95c1a5b0033a15563e976cfa9ed388, 0x264af97b052b5c91a0135c02e1334603d9f97827c22dda0c42fe01900195ed85b8c4a1301b43382ba311148357c003778fa56a000f2127b600d0446e9dcbbb1f48acd06ed9f3bb708d97f75019d0aab1f53da711721d26da, 0x7d30245665d7340d2ee088dd3ba8852b5b060644601900079093e577d30241a015111ba4850d8033a16d82ac76cfa9ed388b90e936d0cd926ad4566837ceedc2365fdd560f7016ecf8afe99e86d2835b2eb9a7af4334dddc, 0x6f047d6ea8fb4d2bc6e10a00060b36659cf4f05343e215cf25b1add1d247a76da52e2918003bc5ca428001273c995f41bb67ceedc2365f0a4fa9563da7ae9cf4c2807d3025a88dfbb6bcc440003c849f41bb67ceedc2365f, 0x6c6ce51a5b1ca2c7aeb11e35978ef2b1204c000d26aab5436c76ddcb69a0b11db3cc409adf9e3a31ab5980bed21ba36690a34c734be3e2782194c11686face5343f1cd9709662da05421b2cb1ec61759a4a46cdd9a0c1bda, 0xd6f4610548a2142e69991f0005c46d4ba914da085000349aaad50db1db7708533fb6798b72026b7e78e8c6ad669a43746cd34c734be2357c4f04329822d0cf0082687e39b1662da055966be28f7b59b9e067615ce4f1836f, 0x26f88b786e9dc8edb41be776e119dc65fd7cdc1f4c09cbae6a49d0cbb823121db20a4220135d623e78cee1c139afd5fd857062918440007d6919230007b966123000caefa604e5d7cee684a0b797073400657d0da404e0c6, 0x7cfa0ce6eb78081e4284ce7ea2041263e486001f08440880032b834bb8fa9563da7ae0540cef0dc89cd966ded5a4df116e97d302649d0c04c47cf19dc383adce6c7c3bb3c63e8da23e000939e4cae0d00a8196586536f6ad, 0x558f69ebef0dc89cf6f6ad26f88b74e8376cf9ddb846cbf975f4b9a9274334d91fdc1a2f8a715089a1463302a5b51c17e884525c5084f31c40aa7da434578f82ba467ee6c02811f000f3183a460000d00a9717d4f5e49e5d, 0xd190ce2a070328000a10700e00001a015032cb35693723ed4759088329771f52ac7b4f5f786e44e7b7b116e9927430e6eb742031aa352c9e436b702788fa650001c090ec0b7052c420000f20880680540cb2c1f4652ee3ea, 0xdbd88b74be9813975f3b9a927431db69b329a18e0302cc65e6a34f21b45c55168c0a3008d80946b684134b34110001f2c624200032b83402a0659613723fac8445dc7d4ab1ed3d7de1b9139ededd324e86194d0b4b279031, 0x1f400093e577d4ab1ed3d74e7a61403e9812d446fb02cc743d051e091a37c0003402a065966ad26fbc374d0cbb847da8888415a1d816633c123444000cae0d00a819659ab49b91f6a3ac8440fabb8fa9563da7afbc372273, 0x33bc1966e4dd24df56ede4e62227801f1be3ea8c0c660478c8f9c0dc01107152d9e7a200c800d3ea188f800cae0641a015659b7aee3ea558f69ebef0dc89ce866e91113c0eeead26f24cee0ed38282b5bcf11b46d23e9e0, 0x4414a85b0b7c446d0006ded1a6c00052ba28da0ca000d15a229691f00049f4c0fa00049f5f0e2000791dc0df000791db88800079093aac7d2ed9f53da711721d26837ceedc233b8cbfaf9b8409cbae69eb83402b24e865dc, 0xdd9770090da2e2957640476d6e59f43e66e2ab16e2606ef971e8edf159025cd3d77b421f818cf118df57eeeadbb2f9252569798e319227909a315143eb7cdab1586762cb878f72059024059b53a5d75f3c0cf00195e78494, 0xd90ab023adc7b4e22ee396cb8fa1f339a90f024463d76d60471c1c0909404102274860622b9c00003b93b243001b21560475b8f6adedaed18a8a1f4148056f9b50180dac59884f0be807ce0000d8c1b436800b7b6b9776e5, 0x99cd6c6780079821c4380002521c67dbdb5cbbb72ddc1b45c4bf8a6e07b20170476d6e59f3371cd8ab16e260cb8e55d08877aef68230ec711a117e9c0658959a44ce1050fa010180cf406785df544075b53166217d043800, 0x76e119dc6be6e0fa9ebcf345e33f283484cf710678000697732ebe97cee6a0488cdc00540ce62de0fa9ebaac7b5430d84f0368882950cfc45bbd4468219e0001a5dccbafa5f3b9a81223370019cc4056498b657f4acb8887, 0x6e005649e5d90ada35bd386936f6e21b44ce9c65803e38133902800d3e814e00007986d0da000778c20da0007d4ab1ed03402b24eee022da08707600024e7901a01503398a86493dc17732ebe97cee6a0488c328361db683, 0xa71711a48cf00049cf26570320601a66276da0df3bb708cee35f37002b24e8669bbb994133dc4440d21a48854398b41ca2000005a2022000049cf268506806731698d06ed9f3bb708d97c75aac7d2fa9ed388b90e91dc6be, 0x1274a902800caefa604e5d7cee685b894a54814001273c80d00ad0c926c0b705dccbafa5f3b9a8122308f9942e3a2c63685033989db68376e119dc6be6e02b1f53d7558f682225c05b2f867a43bc052c7620545f94110267, 0x734f5e49d0c76da6eee6e011847cca1711b06c067d2d05e8164a6b2d6e88295260445888439b46b74ea671296901e6fe1cc10e001029b07d4ab1ed55e90690d07a6000195c30622ddfa081b28880520f46220000817110b6, 0x7d2ed9f53da7118e5d20fa50124f2ebe7d6420b466b799d1f81e87938090f13a20400980003e58148800065707a0f4006570620c40011f328360d820590e33c001e460431b4283402a067316f07d4ab1ed3887d30272ebe7, 0x7fa15d305474b9a2a8a136d6e0f81eccec7c1e4e068cc4f1f90021c19e0001a50cbb80c5fe81503398b783ea7ae36a44b684c179f1f03d0491f87626eaeb29138e12166980006575609c400034a180546d4892e2ff40caac, 0x76c08b68278bce8fc3231650caf8003e58c0a18003e147e8fc0068376cf9c44046cbefa9eb857d180931f276000f846c8d900021d810c6d0a0d00ce62558fa5db3ea7b4e231cba4d06f9c44046cbe05649d0ccbb77067831, 0xbbeaf9690da2e3225fbb680f36ee4e8c9adad24ea5e7bdc9aedc887000ab1f4bb67d4f69c4639748f9c4469b47e1918b2e5bf9808ea1b4655124ea0003c94f5728009e357db42d20000d00c867bbe057316f07d4ab1ed493, 0x4c18faa39e907a9775b994001a2cca4842e2360fc18d40a6500065d7d2f9dcd3ea7aeedb4da7687c6d2d79fc66dac915e1919e000636850680540ce62de0fa9563da710ed9f38889274307d5dc10e33c6cc7e4ecff418867, 0x76cf9c44046cbe3ad563e97d4f69c4639749975fec870ae20880cce95a700ea0000694300ce6202bbc0439d0bb2390751d97d4f5d563da54f3cc6c81848633c766ad18da1741bb67ce2202365fcbafa5cd493329b81fe857, 0x2bbc0439d0bb2390751d97d4f5d563da54f3cc6c81848633ef00ecd5a31b428fad06ed9f388808d97c75be97118e5d20ac927975b413697c52cea6e0d16975a4dbd48cd6e56cce380650001e4a70974001f826da147d683, 0x7d30272ebe773544c6d0d890943c6789dcfc65000657d0c33c0003403398843dd30266d0438000680540ce62de0fa9ebaac7b5430630873a1764721d91d4a9e798d903090c760cf329452420da10e000ca6b20694300ce62, 0x5cf43c6c2b51ad51a4a6b24c00036f1f85ce001f4c0919e272b30d8a1f50b6f1bc4c000043834033989f4c097d4f5d563daa18056ee2ae26f74c09a9d9e4364761946d05c0fc6e0a1e7506c487acc33cca000cafc7cea000, 0x5cf43c6c2b51ad2506789c6f6bc0002e85cf43c6c2b51ad51a4a09c5da002898da1b143f6f1bcd1b50b7009c912ba00019410e0d00a819cc5bc249d0c9e4364762604c0001305131b43624250f139b78de5424c0001b4260, 0x1ad51a9988c19f21c438004c0af93c19410e0d00ce627d30272ebe77354300addca26ba06d0d91191f5300004c06504383402a067316f07d30272ebe773524e865dc5da364462f0a2636a3e82257cff15f0007d3025b4136, 0x74c69c002ac7d2ed9f53da7118e5d20ac1c56f6e24d938ab4ce04d7b7970cd39a7000ad46b2be00033c4e37b4c00032b94728e00093eea3280001a019cc4fa604e5d7cee680ac93a197704399457dac9303685cf43c6c2b5, 0x10e652049366d051c0ce627d4ab1ed50cd654cc67c7ed18a89fe8310ce130d3eefb636c99e9a70000d2ef8155cf24eee65d7d2f9dcd0acd06ed844046cbe21cca40926cda0a3d0c19f21c0ce62dc6358d3b49bf9c7970d1b, 0x3eb41bb67ce2202365f1d6fa45649eb7856cd380006805649ddccbafa5f3b9a159a0ddb08808d97c439948124d9b41475ce067316f0a1898243abea9c4c8d38d92640001a0159277732ebe97cee685668376c2202365f, 0x7b5430d38d903090e0b3fdbbe1e4415f96277b9a026b635920d380006805649ddccbafa5f3b9a159a0ddb08808d97c439948124d9b4147d5e3680ce62558fa9ed388c72e928647ed189e1fe86709869d559c0b7b6edad9a7, 0xd18af80054ecc5975f4be7734fa9ebaac7b5431db683d3777121a0f9ec077128730f70f91235c0f6001f4c091058583d9187fc1ec0003402b24eee65d7d2f9dcd0acd06ed844046cbe21cca40926cda0a3819cc5bc1f52ac, 0x1b31fc510c4236552de9a9692bb4990003c95017680024e6a4d4800cae310620000680540ce62de0b9ea7493bb9975f4be77342b341bb611011b2f8873290249b36828efa9563da7114307d69bdba0c5fd87b8fe46e1f501, 0x7d4ab1ed388a19a6e3ed014f0af8006909151a89f1a7000fa45668376cf9c44046cbe21cca03402a067316f0813975cd3ea7aeab1ed493a183eaee36826cb9ca39321b4362a76b234e33f5b9173a1ab6ec8e4ce676553abe, 0x84d53cf94260004e3e981233c990acd06ed9f388808d97c439940680673150c02a368b88d834fab43de7e0f60001a0150339886c0da7d302467ef0a183e8e86adbb2393399d991446d5f0d90301edfd87b0000d00ce62, 0xa181ee998b95e1a42452f18faafb6835cb7d7f38f2e1cca1ec000197d4ab1ed0341b290c7620f9f0bc400034033989f52ac7b4e21ebd0c1f5a6ce85d91c8764752139140893c11b7f94040c2f000137509a13000f2d09a13, 0x620b858b5fec2b478fbabe00195c1c839000bc443834033989db6837ce220230df7d4ab1ed38802b24e8669bbb9b413c5016b96fafe3105c2c5b0ad1eaa86ecdd800d3e6ecdd800138fa6048cf26421df52ac7b40d00ac93, 0x7d22b341bb67ce2202365f10e6501a019cc4fa9563da71005649d0ccbba6e7ecffd18a89a43494d3301ad86787c9a400087068067312ac7d2ed9f53da7118e5d20159274334dddc5e26ee7ecffd18a8907b48693a92fe039, 0xbbeb043cb5ce390fafc8820f6000f253a5820001a01503398a49d3657c360b8be9159a0ddb3e711011b2f887329bc1f52ac7b4e232eb9a7af4334dddc4d208b6827882d40433b5c6b777e605acbf8b0494d31ad08893c000, 0x24e570ae0007d6bd57b800ca53a57a800a9cafb6f1d65e0001f5a7857c001ee5a44f00004e3e981233c990acd06ed9f388808d97c439940680540ce62de1975cd3ea558f6a49d0cd377703dee01194d95f1714f006121c16, 0xc97158b28652ba5448e1260e002df5fc62cc1400034033989f52ac7b4e228669bda0d267fb040000d00ce627d4ab1ed388cbafa5f3b9a7af431db69bbb83640c2431d93e0ae5be448d24e6024b7a1e41ce3ec4cd697e800, 0x680540ce62de0fa9563da7118e604c93a1838b4dddc19e2703dde75e03615a96ea66afc5caf75fac118295c9fb40411307691569ad61c5ec14a100310995a2de56f4fe1ec003051f4a01f4c09cbaf9dcd3b6d37712dab57, 0x1374fb1f6000f2cfb1f60003e9403e9813975f3b9a76cc210db16c041ad43295d2a2470921b0003e9403e9813975f3b9a76c19c325df62ca194ae9512384984000b777e54cafd0004c9f48acd06ed9f388808d97c43994, 0x1ad8da4a03e001a0f4d8816b50f984800692d201a01503398b785e77d30245665d7cee69f53d7558f6a49d0cd07a6eee0b99122310d8220733f4ae29dc7d89afc35a1023c21f4910c87d94abf4c284c4fb0007e900497a95, 0x3290272eb9a7d4f5d563da9274331f61cb78a7598c7e9fb6cc46022c6cc224a1016160003d9327d22b341bb67ce2202365f10e6501a01503398b78409cbae69f53d7558f6a865dc6138f94ec7e9fbb804602286e0f9782b5, 0xd367d81f30b102d694ed0107c0032ebe97cee69db683d3619c325dfb76c5840b5ac04caa24e0a37274d7288100195ce99d3000f2ce99d3000f2cdc9b900021f41bb67ce2202365f0980d2ee0316920540ce62de179df48ac, 0xb7a1ec99015de0fa9ebaac7b40883cafd6b58f94ec849f0369858000f64c81a01503398b783ea7aeab1ed50c690bf41f0d90303b184e3e53b2127c0da07c0001a01503398b783485fad26f387b264fa9563da710f5e49d0c, 0x7c0006d0d891353b706dec6c9240003402a067316f0bce4c9f52ac7b4e2071370cbafa5f3b9a7af24e863b6d377701f5bdb88d5d859ccb6b7143231650da5524e126186e41f00002d11d860007c2925248000680673103e, 0x558f69c4639926f9d78cf8ab4c1151305bdc9aedc9fc0001ec993e9159a0ddb3e711011b2f8873280d00a819cc5bc1f52ac7b4e232eb9a7af4334dddcbce0f982ed0692731825bd0f23640c2435fad6b1f2499f08ac121fc, 0x3f8088dd8da2e3224464c082c19c3d80007dac83d9327d22b341bb67ce2202365f10e6500cc09cbae69f53d7558f681a015927432ee1fc1b45c644c84119a31514c04d2890339fc0000fb591320680540ce62de0fa5db3ea, 0xde1a0ddb3e711011b2fbea558f69c43d7a19a6eee13207c1eda4079b7b6d4e635c0996f982dfc3777ba6f3406879201f000bb9781881bb0000fb5907b264fa45668376cf9c44046cbe21cca019813975cd03402b24e865dc, 0x1b0925780cf0a40001a01910e0f83de62ba7b949baae7d22b341bb67ce2202365f3280577850c1c5a6df9c376900f57eaf06b45bb0e2f60a508029000cc574f41bb67ce2202365f0ce132e8dd26b41ec000870680540ce62, 0x18c386e98520000d00a819cc5bc1f4c09cbaf9dcd49307cab89bee50a4da173d4e1b035a4a0cf13b4cc1f0007d4f5c1f2ae558f681a019cc574c09a9ddcafa45668376cf9c44046cbe21cca015de1026860520453f67c0d9, 0x492000990340339881f052d0a0577850cbcf8f982b0432a0617bbfd07a7f00012732a6540065716e2dc000340339881f052d0afa45668376cf9c44046cbe21cca409cbae680ac93a19771b413628fb8f7c9370844c8000fa, 0x339887d6ef2654301f052913b7a43904b7ba09f4c09c442dc9be85bb80572ebe77342b341bb611011b2f887328108da2463f8d6f766b2b89abf56b021be389b83ea7afa6d24e8a4cf30b2806745f6d67c822492001f5a65, 0x92920d5136a60bc7970ba6b349240013707c0d00aead604067316efd05b7b111320a5a15f48acd06ed9f388808d97c43994813975cd493a183eaee487913abc5b90417210ade9b448c7f359249a680bd769cd32a7f000034, 0xdbc4cb780df1c4dc2865bdb886d133a50ca12f1179959f2c14110ecbce7aa7da5000195f76a650000d00a8da1737732ebe97cee6a049fc119b83113ea7aeab1ed019cc5bbf4128856bb781f05210fbc2498fa76cd248225d, 0x10e6500aef09262e4a3a49b7a940da6b2bcf251828b712865658a490000d00aead1b44dc1f30217324cfe6857d30245668376cf9c44046cbe21cca65d7357713282fa68110a388cdc136b113ea7aeab1ed019cc5bbf41288, 0x53b0fb1f0181027d8408000680540ce62de179c9903e0a5a0ddb3e711011b2fe5d7d2e69f53d7558f68da24660b8fb6822b90894000034bb9975f4be7735024fe08cdc0067316efd05b789be2207c1485668376c2202365f, 0xbb9975f4be7735024fe08cc44fa9ebaac7b4067316efd04a236f13207c14a864fb9083b0fb0004920d2ee65d7d2f9dcd4093f82309b9320339881f05202bbc1f53d7558f6a49d0cd37acaf3a50b7ad21a4a1b60a08a42276, 0xa5b8c466e0c6c4cb783ea558f6a49cbe82e64c338180f72f26130412725151305bdc9aedc9f60000fb42be9159a0ddb3e711011b2f8873280d00ce62813975cd5dcdde7f0460813ec9da0b8670996c6d933d10200124834, 0x11011b2f8873280fb42d0c02a06731052dc623370636265bc1f53d7927a6d3b1f63748ae4a63e16c24c80a4696300e1f1930f219e601f60000f93b0810697732ebe97cee6a048acd06ed844046cbe21cca685a180540ce62]
private def sub_c_0_4 : List Nat := [0x7b4e234da49ba7407590ec929210808ec0002041a5dccbafa5f3b9a8122b341bb611011b2f8873280fb42d0c02a06731052dc623370636de0389b81fc92894080a49000f85319fc0002041a5dccbafa5f3b9a8122b341bb6, 0x3280fb42852103b8f7008cc6c7d87626597c64e5e09392920d116254a76b9adcc20cf05e1003d0e78581f0003ec2041a5dccbafa5f3b9a8122b341bb611011b2f8873280fb42d0c02a06731052dc623370636265bc1f52ac, 0xd37771ae35b10221c3c9cc60b7b9a026bc90d0c76000068057316f0bf36ed89dee6809ad8d64810e001a4349c54204006573b81cc0003402a067316f076da0df388808c37f2f8e26e0fa6048accbae69f53d7927432ee087, 0x8d97c5650c1c4c5995ddfb8b82833a0e64509a1c65032816a8a1f60000641a6621d96f5a4087558fa5db3ea7b4e231cba407da8935db92640001a015926ab1f4bb67d4f69c46397480fb6d073d447075b819cc5bc1ebd0c, 0x557520ca0bc0000d00a819cc5bc0995ee1d96f5a4087104d25563e976cfa9ed388c72e901f6a2dd924f6d073383adeee6a48385c4fb6020d71791fc544360c45cd363ec0034f2ac7d2ed9f53da7118e5d26dacc5a0df3888, 0x69021c413e976ce231cba4d4124f6d073d447075be837ce2202365f158f5e860e2bb977d398bcdc00c63ec261b4652788bc0016f741bb67ce2202365f7d2fa9563da7118e6048accbae687d570ad43245e03993b89c46265, 0xb7ad21a4887d40208995ee3ecc141169e17819f8e426c046518b32b193ca2e2a0a4365c42a6d1c4e0e45e000b094510721b000ef175a0e0003b93d8c9000fa9563da0320d3310ecb7ad240aef02657b982aa207da78fb022, 0x76cfa9ed388c72e93511c1a8c7a558a0aa284c8001c10e6368b8854da32f81c94bc5b2b476118214428003cb4163b00003402b24d563e976cfa9ed388c72e901f6da0e7a88e0eb703398b786837ce2202365f159430710ec, 0x7db6839ea2383adc7d6837ce2202365f1d6389b8409159975cd3d7a19770110795fba831f61cd3cc15a4b04b7b7106c8184869b9aa1c5582892f05af533b801210ab084c8ca2e097d7e8ca86e979081f70960f2001563e9, 0xdb5adc5e5e70f242982e9ec7da817eb48b7ac1cda0b91b54cc0c8000f20d00ac93558fa5db3ea7b4e231cba407db6839ea2383adc0ce627af4334dddc692730850000680540ce62de02f2f3c93558fa5db3ea7b4e231cba4, 0x558fa9ed3d73a1764722131d45600050c03371a8b6ecdd24e400019214b9029132000f711b10a00049c5e0bc0013749c8bc00049cac079000f338183e0000d00aaac7d4fa5db50c926f69c4639748067316f007c1cf511c1, 0x41600374932417b9505800dd24ca865dc7d30272ebe77344e5058d91191f505800dd24cb766b22b0fa45668376cf9c44046cbe652865dc558fa9ed3d70327db704898fa31939cf841e82c001cc9b47d80023b39f98ce6000, 0x1a4ec51f800177b24c1a360018e90da1b000e3dc2baa436001f52ac7b406758b7c0785ef30662605725b983e0f22f04ca0b47682909800cbafa5f3b9a558fa9ed3d70337728620ba2745a78e624e686499052dcb2135920f, 0x4d2b36dedfb4f6a19975f9b76c493d800b5978dcda86001792d6b144f6000693c94d2001dfb7d4a19b931bd32fa99c006c9176de5318001a4f512800071c8df1db6f6c62a11b8004379b91ba3647e9251b800176b7524800, 0xb6c06197425b6e52d860003c95a585800b97b0d83800d921c9820007bce39cf6b9d03b97316e45d6bc60bbf029b46a8b2f6001b2432af100034973aeb001773721685ce0011be534ce86def39e2b656a04bbb14f9b9190df, 0xd7a889826bfd84c1da39a0b7ac6d9136f4c6c818f9cb464c2c0c4258784a8e58001a556d910001a54958d800c71a30182ae436f7b1d26745706d7b5dcb9baec8d2dec03af35eb0403baff6130768e682dea63640c7d1930b, 0x3c95c99c000caeb4568800176ae55c800254d9689b25000c7d8f5d06440015739e812eec8ea32c78c6c0017126d0648568c060f7957237ca699d1593757e64f1d0b98060e71c27b5ecc32ee5cdd769284991a5bcfd700ebc, 0x9b714b2800d92134268007781342680026c5c592993a266da5e546494ae40039ec74ae590018b8ad79acb522386d8e81659b4594003c22ca5940038fa00d7800237ca699f1d6b9b837354c352572c8269ad1030ce1a7000, 0x64b73e6999f19f025a70008325c49b10a0616f591638bf68df29a1bc097e99595bc06594cf964776d38002ae396e78b893683242931a32c7847604e6e4d3a31ef237ca699d1593757e64ee8e8164b095a719f2cb7195cb59, 0x6ce002df5fc54ca180017126d06485030b7a4dd57237ca69ecd02634658f14332e2cac7d8f39bb8d6e1b335966b938b2800672d56f1b660005c49b4192140c2fddbd3964dd5f99346f94d0de3869cc52e85bccc4c808d15b, 0x637a30183de55c8df29a67456e39cf0b9b7ad393d9656ce67db6eb9d0398b722eb5e305ca6b74a2d468b280025033245b74001736e5b1f6da002dea866cf716e735963f719b380050d7eedeb2054d71b013596258c2ddb55, 0x30594003debb9b97722eb5e305e1b94d6da000b89362140c09ba37ca6e39cf63868e685c9b4edcba0750b25573ae61351a5bf7340c51e8fa7ada70007bce79b6eb9d0398b722eb5e23ee0bb7429ad380017126d064851cb, 0xd921a03400071ce79ba516a34df80006189cdd4003c269cdb4003dcab8d38000733852e0e5800384705571c2000f7957237ca699d15937832e39cf0b92e24d88568c396c6cb295a69c0e5b6ea15734696fd1e3d6dd21bc7d, 0x4ce091ef22b26eafcc9c191725c49b15a396929b699fbb9b97312eb6fd34dc099f00195c9eb81001a85bab7e234b7a69b6530867f00d2c9be28419c1a33e0032b8330660001c99f700ff22a08b33e0031d068030d79c0000, 0x2d04dc800077edf5c7237ca686ddd9646c63a33726949302439aae4ce091ef22b26e64cb8936396929b6b1b464e25bab7e23534db2ad2b2c9d5c480071ce7aee6e5dc8bae82af17e0e24000d274ae10001650e6ab91be53, 0xcdce109e0737bc99d1597126ce41253946fc4696f535bfa22d3dc7dc700601cbfc4f6000309b6a6ae500021b46f94cadb934ce091ef22b77edf5b6a7bc716f01cb908c6689ca1b6dab15026390000df9c03fc8a822dca000, 0x100000f2579712003648750ea0006958b4f6001e171d33e0009babf46f94e0ca1b172594cfbbbcdcf15c23937124f0ada7bba798ae931eb7f74519165000ab8cfc0973c86d1be531730649babf2cae24ade3d23aeede2b93, 0x2e25967c1c20e64dd5f9938322e6ee390396929b6ee5cc4badbf4d3702e40005dc7bc7089b873ce6ab91be5373d8e85519f812eef316e45d79b9e2dbf5e23e1f73930611a13d81f0ea685c4e381004741cc0772000364880, 0x78ae11c993c4f6684d1638072e61c03743d7b55ca2df495551cccf512006a00165000e6350ade7007af6ab995bee00003dc74ee64003807f8e000038e73d46b69398001a85bab7e234b7a699849be2cce92bc72e001ef136, 0x5bd8075e6bd60888b5fec260ed1cd05bd4c6c818fa326176b00c32e84b6ddc01a00008df29a1b254d94a5cf17000011be534cef78e122b9089ec0013757e64d57237ca7065ef0b92e24d8b2cf80e6709c86a172e2a9dde6e, 0x2ed59ab30008df29a677bce39cf4d38cee0418d1a82f3c50cb80001773312eb6fd34dc0b0c000ab83983d5c900d7b0395ec0015727b26e8df29a677bd8eb40b970e60f6422e48060c01ce38619ae75d9bc1277360111a, 0x700e51ce30b73f025dd8a71f19b9e29641bf26934c9f6c63219f2cdc593a1ad16500049cc439f0017711be534ce86ca514b7777493ab5aba2e7000237ca6efdbe994bb886f1d3815673c53714b7217818b394000792ba390, 0x59f98b77e82338669c9bbb78ae00001273346680012733867000073340bd8000bb71468000237ca6efdbec19436f79c739ec742e4b893655c4dcc9abf2ca38336a7b3417717b4b8126c3372dd3b7f7f63a813100fd40f875, 0xeac2dd08001a5601ca00046f94ddfb7d3292e2ee267436f79c739e02e5290c94b812eeef00a7cdcf14b20f81be9a5b7b6380f02c64039c70b341ddc48b1b29ab35a4eb762745bb65c932d954649ac0aa3b8a00064f116ad, 0x328bd9864b8bb8f79c54f1745c3c49c09c44251c50007ea8df29bbf6fa6517b30cbb886def38e73d3c5c094de1f025dd8a7cdc5906fa69728d8d66d05c7126c1cc075e2b06efba18ebbb1ae232b8d6bb8e7167440031d01f, 0x74e000e2baa494ebaec5d76c0ec80030249b51dd7000b656c5973aa0008dddfb7d832f7b1c5bc07215e2b24a497889d38007bd3c5ca49b702534d168ca596fefe85860ae8c006c90b01600014ae1f3c5d100046f94ddfb7d, 0x173064b2af66192e2ee237ca699ddfb7d436f79c739e328e29d140977629f373c52c837dc9b63a0ae8c0ba19296e9ea352c494e07116efd046f44a3047f6e2800237ca699eee3de43205f37269832e9d66dbdb88ecb65275, 0x24fbede6800cae2c45880071ce78b8a4a76951a8d3c700064e338b61272e1da00046f94def38e73d88b77e82b62e9d290df16519c863937162b4d98956deec8006efb656c59eba70009d55ba367460005dab756e0009b171, 0x29b34f8599479c002ee4191724d8b2af671ce78b8cb8618e2a69b816fcf1e78c7da34e28005dc0628df29a677bce39cf171432e8dd924a768f1e8d0b175d024e85d979b75c720846c1062ec26616437de3800d9221042000, 0x63079e7ba374e2c9fdc8adee82ab290ad1815400237ca699ddfb7d328e89d1000c45a098233fbb88df29bbf6fa86def38e73d025dd8942c8d8e82f108fae04a6cd30aa6502a8001761542a80071ce7a3ecf1a34f3c00381, 0x74620f463fcbbef59ef86fbf81d494bd6001b243786f000e26f301f252f7c00237ca699def63a444c11c4bd6001b24418830003809b171700bd9865dc46f94d33bde71ce7b116addde888dee90d04c11290df0aae8a69b81, 0x9672f1e3bce00198aee237ca699d0d94a296eedd3a757140020c9657017705c9365ec8df29bbf6faf78b8b8a970381e737e79e155250936daf582a8009717711be534ceefdbebde71ce7b1d01743351a8d1949a6fba0bb81, 0x73cf7e5e3e3329bb2899cf414f7c003c2998f8c005dc43205d67e62ddfa0b112c0c7075deb2224a437d615b22972ce0b8b27f722b7ba0a2153db463df00195c1b3d600195ceb9d700195d602c00008df29a67bb8f790ce62, 0x4cef790cb8a966f39c08e078ef1c00237ca699eee3de4330655fead59f989c00b926cbd9dfb7d2e2f7f480e57d065259cbc78ef1c00513a28829f4000d923947280046f94d33ddc7bc86567e62ddfa099faf677edf50db8e, 0x7be0007729b53600289b8129b4b1e3800832595c05dc1724d97b237ca6efdbebde73c5c42aabfc45ab567e62ddfa099fbc779ee04a6cb3329c3e964091c0c088411f8ea8ef760550010655fead59ee02ee0b926cbd91be53, 0x652756d09d500034ac2bf8001478f66123b46e2983f60002eced1da000e79c751ac74a71ed3c57268c91be5377edf50dae0bf5790d0bdf4e96b2ddb2e7e60031d29c7b4f173749fcc571967a9bdd7271ef8e57be0006958c, 0x46f94ef05bcb5b4e5789a15851629a83b2711533124a59fab41d8007bcbdaee3c777edf5c7237ca686f1d10a9f0a71ed1646c63a337269492f15c9b84465a3133bf3a3cfd9bf3cf4ea05ed65bb86e0e71c1a165d79136bf8, 0x4ceefdbea1b7bce39cf63a2e21546d8ed2153e34629c2b6f69e2964726f1e8d1943ab6f0d0bdf0768641d800bb978178dadb78d8db7c197008dc5c97126c0edc0c5886edf8373a382afba0f895076001c9ddc8322e49b2f6, 0x465a32ee2676fcf3e448174ea29612bdf001b24528a500036cadd133d92468f0d51a9830ea8005c9213465dc46f94d33bbf6fa86dc739ea3465244bdf3d805d364919eafc06a8d42b78302a800bb90645c9362cabd91be53, 0x77edf60ca1b7bce39cf63a1725c49b5dc0767084e2e44f72111568c7b500f373c5072e4f1c5f83438a1ae0553aaf7cf64911a8e667aa7a4d8dc9ca310dc80ec003bf6fae39cf0d51a834f0a0d40008df29a1b2c8d8d72484, 0x326afc2a9c21dae5c1d800d5464f509365ec5c42a9eb3a46e097b7e9bf2d56f0db49544c6aadf0aa001e10d51aa001ee5551aa003508551c02728f2dfdab44c2a800d43244778d49134783092a1b734c2a8002ca8df29a67, 0x26da8755375326afce5a4a2ca755578b39a6af1b2adea2c75400073558fa5db3ea7b4e231cba4d443b750965d55975f3b9a3966840ccdf2d6e6723ade3aa001f0a51342000e912f9be594000b92e24d9ef4192cabd81deaa, 0x49424cd0af72739886ca4303083df9994a8cebaec9e97e6001f4bb6558fa9ed388c73025f3888cbae6932c177f919c4103a18d629f98008fb3c5329944a2001563e976cfa9ed388c72e93510edcbaf9dcd1c20e60645c971, 0x1725c49b3f3c45ab4e6a0a7ec65132c67915a41f9800558fa5db3ea7b4e231cba4d4482a8a302cc6782453f60004d8b88b9077975f4be77342b204e8376c2202365f0e6709563ea7b4e231cba4d443b4eaddca189455f9cb, 0x4a29cc0ba19dc8fccc9e22d5b6d377bf632a652df5c54cb05f4f19966ccedfe3fa0740e71362d0f81f000016850fe8001273326640003b3ab432ee2ac7d2ed9f53da7118e5d26a21db975f3b9a3841cf4188808d97e048ac, 0x7f4001f4c0919e06528edcdaadd742bf3000ed9f38880320e81ceb9d7780583ebcd7bb0b5f83a0016fefeade4a20001daac7d2ed9f53da7118e5d26837ce2202365f8122b32eb9a7ae3885c97126c1cf511c21da756ee50c, 0x814b781d3993d71f5fe018076003550196e8184db4b1cf868605000417aa80cbfaa2c184951b69639f0d0bfa00006505a51d02b781d3fa80cfe800484807a3203000416b7b50be981206467bf3a273c7428182caff15e0ef, 0x5d8001f4c09068947556a13d6748dc513d0b040b0edc19f2de09800d352d4d0c100000d350b99482749fd0007d6905208007b9681208007c21f03e0001949043e0002e24d85c83b0321f105e81d43aa8c9abf7f4d956f8ce, 0x11011b2fbe9813975cd3ea7ae3887d6aa3260d128ea10765c49b2de0f8fe96f8d32d704d5e677203a2ea28450c268689cf1d0a0636cedc19e38662cb8d38fec1b81f9972004121dc2abb0274145d80000b42d828001e62ec, 0x67979a1d8008d119cd0edc9790d8006aa26c5c6168ce326d9617c68343a856fbfad2afa604c0acef4bdd32afa3d2c7429b6dc734c67c34001aa85b1018150bc0003485145830c2d000fae14428000f72cac28001a0ddb3e7, 0xceebb0006aa076bb21a1d626c5c6168ce326d9617c68343a856fbfad2a0d2e33217d3025db3e7110ab1f53da1f59774da5186d19cdb6dc19edd262e7725f4be99cf51663846481a876ffd9503789332c41434000d9b27359, 0xcee40699c6e18d108002ac7d2ed9f53da7118e5d26a21da1cf2ebe7734709ba834d55a84b893685ad956f8ce7f50d1ba695aa99de1e0001b6318e0bb4da31a73bc340000d35083b2e24d97642d5be33a1a685a3c7add3374, 0xcdae636ad916e846a23800d425ac69bde3841cc1a6aa6eae5dbf43c16cb7822c420002ef3fc3c001aa8c9834d420ecb8936558fa9f3be976d975ed39a7118e5d22ec0e7a88e10ed878b79fd0d32d71095e1d23712dd76000, 0x77edf5c739ed55469b2bb48699b6238000e68df29bbf6fbaa8c9834d425c49b4473b5679cb8edcdae5c001362e3aa8c9c477bc70839834d42dd5cbb7e878b79cc9b825f47dcb8007bc70839a37ca6efdbe834d42b7e210ed, 0x7314cd8de779127af6ad1e5bf11c00237ca6efdbebde2e21cce1397cef4ce238edcdae5c0017172f9de23d457bc70839d331c1aa880993069a849b375769458c22de8dc351d339988e001ef1c22e21cdcbe77a663811be53, 0x23513aa288b1de92a9a96189600243c892031380038e73daaa8d36576912c0044755c0ed7639746f94d33bde069aab5097126d3e115ab95be76acf44a000ab81daec72e8df29a6777edf5ef0344a3a84b8936cdb3e11595a, 0x1aab50c672546122746e3ac2ce6fc4b0000d3550b620215625000076bb1cbeaa327a84b893655d11e250e08969ef3b9018a519c9518489d1b8eb0b39bf11c0038e73d46aa2c52000e5f55193069a84b8936d38dd625d16, 0x895468458ef161647458e01b6154b0855000e5e256aa3260d35097126d14c6db258b39dc2ac3c8d046ac8adf3b567a25000d4315d6fd13b221862c80074d47a2b80072f12b55193069a84b89368963804e2b95be76acf453, 0x5bf47a2b9b825e92a62ab9000bb01a2510aadfd5703b72e8df29a677bce39cf6aa327a84b8936a3422c778b08a5a2d251611c13e15ca2b88e000b0c91a544bf2a1610002ec1f83f0000ed7639771ce7b55193069a84b8c47, 0x26d44c309eb36d47b458d392311c000344a2bb02a83f076e5f551932e24da23ab91c1128953657fb45a7881857200355467dc62d84986136d2c6250005d80d1288556feab81db9746f94d33bded5464f5097126d3e115ab9, 0x5c315e29000d18fa604e5d7cee6a86683bb9782efa0f0cc231feba0000fad5cab9000f71d02b90000ecb8936d420d128aec77ee79c72376fb94d33b970aadfd572b9cdb3e0ad31b88f4696fd1e8ae7af3bc890aa00350971, 0x1bf97c9b1710abba4ac0e26e14300ce9b07682e7c10aceea8866ee5dd94cd67ab917ce8121cff8a57f1b55ae6b6dcaad2fe5258e10f6145d47de8f21e000f310f21e000f317f2fe000ef17f2fe000bf9a3a58ab4bf80071e, 0x1dc8c518800acf3e74445900174c099b48a6001563e976cfa9ed388c72e909b1710abba4ac65d7cee680c83b43c1cf511c24154cd7f3513999dd0f0007d6a497f0007b969d49000558fa5db3ea7b4e231cba4d06f9c44046, 0x7ae066ee03b0e7a88e13024caae62cbb4dd88c41521ac45b795aeefbfba0990b3f5117a17fa078493dd3220204f168138007cb19a2d0007c299132000194991320007b909212000d8e81d03800472bfd7f8007c28c518800, 0x4c80009b1710abba4ac3e9159a0ddb3e711011b2f99443c09d05814cee14b42c09cbae6a86019bb80ed812b98b28c41553405fa2132ee37fc19c263a74040002a852d0aab1f4bb67d4f69c46397484d8b8958813975f3b9a, 0x8c895cc9c7516c24e5c1c100040769c75327190004605c84063ac94267188001360227e080c948c0000768db8b4020851360227e080c948b4000b88da5c8020040001b63b45f09c4c84297767ea9d1680009c17c4d808ed3, 0x2e24d81d8190abba4ac21e8a6c095cbe9159a0ddb3e711011b2f99404e82f3b852d0b0247d5fdb7e8092e53405f193116de8cbbbf411b467ec164a19516ebdc13800b7b6b882682928cfe32800382cd6320008b518b3d9c1, 0x3a1764d92551ca8ef801e1968954006573c2784006577bce39cf1cfe007865a14d4331f6afd1a4aa001e59e13c2003649b2364001e121e43c001ee3b043c00364a554040002a97126c0677495843d14c13eb259e80813800, 0x3270d233ee316ce0669bb000009dbf855dd836c70237ca6efdbe9944040ecb893670119d7bead2030d12aef95ee0006d8271c08df29bbf6fa651010550765c49b30243c8ef3ba0a4abbe57b800bb8f78a6b8146f94d339f6, 0x2ebdc006c90f520800237ca6efdbe9944058ea3a3f08eda323c47a000792bdc78001b2791c760008df29a67c741340b8318d71d0001e4add1ac00682c44670cd393776f16330001b609c70237ca6efdbe994404156ee03b, 0x6209d1be534ce05d0139e0765c49b3b0ad5ab777e82604cc8861058b36f6e249f534a680019332bbbf4147a00036c138e046f94d33bbf6fa6510121b73c156ee03b6febddd86efd0519a3390c72659a3d3499044164f938, 0x9049d714ae476524e4e000cafc3a49800176588b1000b5f7998b48b000156ee03104e8df29a6702e36c703bf6fa6510121b7bce794d07390dbbf414885340019910c20ae4e4f966910000c98b6127b8e5894d90c0002addc, 0x5efbd08329a8e8c15f805853400013a0246f94ddfb7d32836c702f720c1577a3de73d7709b47a8cea69f80589164164e3b00e721b7cb8153400233b9e20a4191be534ce86def63abb988b77a386092219910c4324e0b1415, 0x4ceefdbe99440486def63a0ab7701d97126c36d4d662dc841978b7f7e0ec041e8cd5b1e167b026a320a2c98c9099dc0a46d2c04fb2848d0508bca6c552c0001679c2414630c60001b609c70237ca6efdbe994404156ee03b, 0x12672e436f9702a680002746f94ddfb7d328809ef055bb84d95713732719c808b61269ece5cbcdf2534c600004e8df29bbf6fa651013de0ab7709b0e02c0ab89be6d32719c808b61269ece5cbcdf2534b000004e3811be53, 0x9a05e35c86000156ee0277bc535c09362c05c67c20246f94ddfb7d328a6b1139e076bddf868c21441b316efde1a0b7bc66a9cec23d000cafc61d800046f94d33a02436e7aee04d02f1d3725b4911bbd7b80032719c808b6, 0x71658b4602415a41b7a63e53cbf481db1bc6c4c81800bb998b721065e3a31f849c000156ee0277bc8091be5377edf4ca29a3180ec9b6f97031ea33b808cd21b77906cc51e800237ca699ddfb7d32880b1d40690920b463f0, 0xc4440c399c2acd4ce4e677ddf19b4133f8cebdc863f072658b460242cc419f1e3e79c92d4f49fc52bf5a4103000156ee0277bc8091be5377edf4ca29a2c099d0db9ec740ecb89369f11ea4e6ef8cda099fc675ee431f8393, 0xd214ceb3677318f3e450174328297bc17ddfa333147a5ee001e14c38f4003113de73d19b4133f609079f768cdeebdd7b800785be17b8007025374b98c00058013a37ca699ddfb7d3288090dbde73d8e82addc0765c4c629a, 0x8bc6e0dce12950000e122b9f12980002407b59a4f0005ee64c8196004e8df29a6777edf4ca3de0ab7701d97126c2705f18ca679dd253cf9788664e80020658013a37ca699ddfb7d328809ef055bb80ecb893626fab44e0be, 0x29af3f3bd330e72797b84d8e9b92ea3abdcbb2c856f49041922245e4786e3094ad000349d5bab0004d8b88277bc8df29a672c1275574a60772797b99377edf4ca055bb905e5e04d0631d1256e4927b948547ade920832444, 0x240cb2413932c4f8daf1b3379149b7c7ca9d2c111cc04f57d660800d9214e6000077814c298000680540cc19c752ba57d613a784a5800071f41e578003c95da570002c05c41d93604ef791be534cf275574a60ab77254219, 0x95b07a60e62dc91a2292426581d46fdc6b7f798ffb356b374b2731e6ab744818000ab77013bde950534b883b46f94d3396093aaba4f13694c865e7e77a661ce56c3777edf4ca2f732707880903404e7b1d6e5ba642b7a013, 0x436591b1a677bce39bfa32a6769515911c4ebdc3bc4d001b243b877000e1626af700049cd69ad001c47461ff00058013a37ca699ddfb7d328809ef39e0ab7701d97126c40d7b99393aaba4f4a69505350cbcfcee40699873, 0x328809ef38e73d8e82addc0772273bbfd09a05c18ee4bc177e3599f5cc131d5959b7af69e2964726d8cd6daf20b21e269e321496f1f6f481ac4e414094561931b2f722117888a3cbfcb98006c981b0340066e4d29251be53, 0x95b2b4000c35aab3256cad000a3d3ba9caeb2b4001e4cd32a000019c740d00ae7651ef6a4e800068057316f0bcf7b9adb404d621f2434389a000b893621469196636a9d2506b3ab0008df29a674364d8b8cf83fe56ddfb7d, 0x77edf41a01514a6523eaaa1b4f4c000d2554aa80066ececd22c02aa000065bfbbf6fa0d00ac19436e7b1d5dc2c48d9ed26395092656a9cc768ff83cfdad5305050312fb3fa1c3d35540a32823f00034b64bc2cd7304000bb, 0x50442544c9a99c0016f316bbf7818ccc80000641a5df84a1a2630000339bb1db6377e9422683402b065ef38ebb95a818ab3aea9e90eb72a78c5b3ba827f930c0003402ad0135b43c9130400019cdd8edb1b8e6de2a329c9d, 0xd921b03600006998adeb5b89b7100aef003306589b72bc6c5a645e0c419119d4cecdca8455d6a306003648ab156000bf982cd99673d3c14d08d734183cd2b755b3b17702ac558001dca855080003286dc7034c76d8d31926, 0xa7939e4c19e48a2f4e19c421e001e14d2388001e59c3386000e21c3c8a70c000ca38670c006c738670c0012733c678001281992624c0006c6e39b78a8ca6d6ddfb7d9faadb4604c888bdc979ac858ec4004379fba315b000, 0xdd913582dc477edf40ac197bce3b1d5dcc90c62efde0626dcb0686cac32b5ed66e78b9d93aa697098edc9a496ded8c54282ca71f73b8da222aa8ca3b138443e99ead86843c00014032e788783402b9de0cbde3844f106ed3, 0x47ef4c0ce6ec76d8de2b93982dfdadb057bce39cf1c21db30f464c662660db910f0d8c589e42cb5ea08c847d8124176999e8ce64c9e00024fbcccf00024e640c800040e82b481149304f0006459820d3315bd026065bfb5b, 0x504c4e3e8da222aa9d89c30000641a662b896f626c9d027bb11fe6ec76d8dc736f150efdbe815832f7b0913c9faadb460680c9112f02823a66e63ee771b444697aaa5c01322f93c0000d00af07c2598ae25bd89b27409eec, 0xcc5712dec4d93a04f7623fcdd8edb18e84d292660b7f6b6dca73b1638977ed098321f6897fa0700049ce21c4000ef0b69c40000641a6626916f626b5c60b20b72eecb892751fe6ec76d8de2b93278e380aab60d0192efde0, 0x905b97765c493a8ff3738438683476bbf6fae3b1db631d09a524bd327958660b7f6b60560cb13306dca73a0721ec58e21df182a0ad0c988fb0d00a6ad18200016391182304003913be77c006c73be77c0001977edf5c7034, 0x328e7a8d68c4361a18b3f06e456d9527abf56f1fc2e02780000c834cc4d22dec4d6b8c16416e56fed6f765c493b8e89e23fac39b9e9e3b3863b460ddf98cc5b4637221e9e8608003c95dc878000320d331348b7b135ae305, 0x3060000c834cc4d22dec4d6b8c16416e56fed6e4e815832f79c739e77f8eaee0c1702048a6d6aabea854e68ca349431dbda6c6f164fe772234d8e109c4564f2efb136e5820361ec888304003bf6faa871db6371cdbc54653, 0x77edf60ca1b71ce7b1d51a8fca854e68c4a18eded3fd456dbdb1bc50d00c85449fbc16bf299112d24166b4872b67e313a382d20005d8320640001a01526cda73101977edf60cbdebb8e0409183abe653878ac3860032bef2, 0x33989a45bd89ad7182c82dcadfe0cbde73d8eaee37b3845a5553945a4589bc3bb950a84189b53bfbd9cf969000e3e811df000790da9b5001b25e11b536a0001a662dca2700cbde385274609c302a4d9a45bd89ad7182b7f, 0x62c81db96f682cc4d9524236a498b166e4f58eebaca56dfa30800a898d8332995b3860024eb48032e781a5dc73f025dd8f8cdcf164fa07001275a401971c0d2efde01579b9e2e3b93ed8d411c3001274609c30680549b369, 0xc75b95ae35b6fec16410c16d24d8b48da3875a950a9c4d38eded2496ded8de28e893ea085286882d358468dbb2d46860800068054b48da1824d9b4819cc4d22dec4d6b8c16416e56fed6e4ec19436f79c763abb80c5599c3, 0xb4a9573b911b797e97051e8ae7b30916900064ddfb7d46f94cca202436e3b1d0552e24d996492cc467cacbda2c88c9b188769030660dbd4eb7b9ae5df60a4f24111180c4f000034cc4d22dec4d93a065dfb7d02b065c739e, 0xc6c4f0b4e62dc971a4943c66b2c783a4a12715e010d35c21d64743bbcd7b4f63596a0c632760f6484f00020277edf51be53328b982addc702f78a6bab26c5c67c21b2b6e3b1d03b33fbb0acb7f7b59b8b22324d2d8d248e8, 0xc74156ee2e6702535d593cc444df5695934cd45ed04878a59119662726dbdb1969dde21f4119c182c11d80174eb00a0adb112a4f0003c20901200020277edf51be53328b982addc702f78a6bab4ce86c9b1719f07fc1d993, 0x270c16411c3000156ee3de29ae051be534cf8e81d97126c4df568be2b25a7481a66a2f6b3bc6d78a8c8fb66210fbc1a40c19836f40bdee6b84e182c823380007009ca665a400237ca699d0d9362e33e0ffbbf6fa651013de, 0xcc5b92e34925e30f19acb1e0e92849c577dc34cb5ae10eb79af69a522d1bcce00024e694d28000aa0ecb893633fbb12a8be2d39dd1f80046f94d33e3abb8cb24966233e2f8ac9697b59dde2a3210ed2060cc1b7a05ef735c, 0x26c5c67c1ff77edf4ca202c74156ee03b33fbb05f159139718b4bdace79dd193cf02e9d61bbeebbfc81ae23fbcd7f037a3f001c7970d9e3b48fc0013c77edf51be53328809ef39e26c5c67c055bb80edc094d33864ce1a3f, 0x7dd3fa343350ea1c4e87073c315eb3ae11cb799f8b592f593c388003264f1dfb7d46f94cca20273c156ee03b2e24db316e4b8cdfa492f1cee4059abeee0e1d62b8d32d6b86f35ed34a45a379a500064cce13c46f94d33a1b, 0x34a0009447b34a000ce13c77edf51be5332899d013de26c5c67c055bb80ecc987165870d0cbcfcee4063466233e2f8b487100064cce3bf6fa8df299944ce809ef1362e33e02addc0768ff316e434b719bf2f1432a6f3b901, 0x5c347acf1d23380009e1362e33e10da37ca656ddfb7d32880b1d05507667038937d5a2f8ace9034cd44d19697b51b6f4677465989e7c8a4eb996efba7e40b857035cc181c4001a669468cd29a3001a408a1a534a003291a5]
private def sub_c_0_5 : List Nat := [0x2b6568c9e73cc5749ddc6863ccb2e8dbf46409c001362e33e02addc076e790da3740594d3395b3fe4f03890a4b78fa04bbb23a33f373c5c7a5a73b99c693208d184d02fb924f84d0010dc9c1a4cc4cb2d81a30016fafe71e, 0x48605cac04d8a6c095cc594620a90d07109a001f2c5b0e20009b1710aa06413d0ca2d988ac65d7d2f9dcd5dc07744c399c27ed4cf3b84d0001541d97104eefdef21b46e809bee5332899cb010309a1cce10edaccab89b99f, 0x6c696f1f48281329a82903cc502f7a1ad60a1c4003c2a9840c00237ca699ddfb7d7bc09c2addc0765c49b2ae26f9b4cfca6cc4bade238129ae0a95d424941c4000270ab7701d97126cab1f53b6033431ebbdaa2d3c7310d9, 0xfa94ba0a9f12107013c00009c2a97126c1c5563ea7d2eda866857b544dc46dac72e903880004e156ee03b2e24db1d39e71cf790da37ca699c388db1db3e2899592b67fdc094d7b5646afe8be16f14b237f34005e01b93, 0x2e33c50c8e071ce7b1d0710765891b3bb950f69d10df278ab89b9935345634c8b2ba57807dee5ba6d6ae8ab7a2d6c19613c0019dd2527b9785600004d46f94d33855bb8f789b0272e33c50c83b6054522ce8a27951f3b93c, 0x386000c984d46f94d33855bb8f789b0272e33c50cd166592325124d5e551cd280026c09cb8cf109a8df29a1b0aabaca5960ba468c0013726c09cb8cf10abb96e9b5aba29d68b5b06585800004d46f94d33855bb8f789b027, 0x2781351be534ce156ee3de26c09cb8cf143238038aae26e64cd19582c0580001710761351be534ce156ee3de26c09e78a19a564dd5721b278591b78171c0e3b1d071534697315d32c004ee905816505ce1a612c0000f2049, 0x65d8686b800b7176d9d16a000ef0b5160001baeec93c0001351be534ce156ee3de26c09cb8cf143205c7021b0e20ec9e1646ded8cb0302a291650568a27d51f3bc849122960c02a0466960ba7545909415000785310d2800, 0xb8c0f3785e0bc2195a487ab884e0b568bb664f4de0931ce1e8005b06b8d6de0a685ba0f2e32cc77cdf6ed9c61af8a9a487ab884e1b02dbb50368e180077cdf4bf982cd9966dc0d7b60d71adddbb8cd22e216a6acaa6de053, 0x7892926c560f51542d05a000f72a787a0005ff373c97817181e6f0b716c1e0a68598ef9eede0bc21951a97cbb6d6dae2d93871c83d62abf99d9a4310af7710b5356b676f12509365d50154e1a4561caf1072000f0534658, 0xb4002dc5bdb5ccc6de33d77cdf4bf982cf59b32c8e97829a3373c95baf02d83dd46a5f23905ae4685c8f5a30b4002de5c6b7ad21a483c4d0b32ede2a464479a997eaf702f1805ac4588d9b222c5b595138578ac168005db, 0x5cedf5eea682c06233667ade1961661e7812ecf2cdb0b70e48538f8cdcf00b23d7792e4db7b63432b751a0491d21cad75bdba65a96533d66266da42d5bb36f02d1c60f49734568727b4b29b5351b692a746226a693925e2d, 0x72cf992b377cb996dcab9a7741190ce84770196381bc3ac4cec82af96b3892382e0000f2e332cbb671977547d0e71c328002977802d6c808edadb8aac5b8531ed05a00052ef05dbbc37181e17c46af88bfbbe78262c32982, 0xa2951f8005a0008df29a1bbb8baca5ba2279766ec3bb05cd813add708e002e303c297786ed85ad43aa9b292a308525963d72940b9df3c16faf750cc9738c1eb43f00d1592f26b6005c0001e5c6d54cb350de1d900b823b6b, 0x177058c093a03a7278491090602480024f998748003a08df29a67bb8f790c817cc49d6ecdd71c86c9b008409306032800d92124248007b8f2dde3e26ed9b85736f7b19b32cbc1430ef51a97cc9f932ec26616412424800, 0xbb36b5b02f367575ed72b7d952899605a0004d8b882709af791be534ce156ee4f14320a8e805a0774af568e00e211d4d193e0e05ddfb7d4361968b32c919288de0930922c6b08b33a524058800606bced6de44dabaab18b1, 0xc741c4ac4bc82a70a4222a7b4591efb6f6588b2466624eb09790058d1913645e196082c400055bb8135ef02ad5a380389362e209e788475347411be534ce865dfb7d71ce7b1d03ba561685896246d2a06f8b2bc17607db03, 0xe24db56f07326928ac4b1979055eb1c2bc4585360d416758c2d00009a3811be534cef78388270ab770b89369e2864156ad32611c2d0b12b0ab8150000aa0ab56a4acee64c26a37ca699eee3de26c09cb8cf143205c7021b, 0x7b59b8b22754d2dbd24a2c9b6168003c20f41e8000bb5b43a40005a2e20ec2addc09af781514d04ee06958e00e24d8c9a4a2b12c65e2ae0c09718152d1620002addc09a8df29a670765c41382a70357c0bbde29ba2e958e0, 0x5e1801723b3972e295275659211160d6e411d5ae44d80cc16411490008df29a1b26ee298102eb243a45880004e156ee04d7bc0a8a6b81d160ecb8d5f1c08df29a1bc741c49b05a1624dd815921d20be599c24b92103d22a, 0x5d7c3ca5847812eeef00a71f05906fb631d02c4c9a4a292abb72dd34f6e70393e366a0a8006c90e41c800171076156ee04d7bc0a8a68277034aeaf85a26c11c58a4a3268df29a1be1eeecb236f5d7a2c7007160447ec90e9, 0xe209c1dd91abe1cc678b143242a95e8b658929f1c754f67506b6191f052400657aac3e0000bb31c2c4006570b4168006c930a1680004d46f94d33bbf6fa86def38e73c1c413855bb80ecb89361c00a9c094dabf4af4585a, 0x14a0a933bde04f3c6899a3432709053e8a8c3973bc8a2b0000269362e2156ee3a27779b934aeb054f781383b7025342d591abe527458b126ee28d05b0de05240019309a4d8b8855bb8e89dde6e4d30257582a46f94d33bde, 0x84e8c01180008e0a826a37ca699def07104e156ee03b2e24d8c994938529a89aae702632c8e8bc6cdfcd01d4659250ac000a8d2f125149000134138552e24d8a4cf12b011c238000aa1351be534364d8b8ddc744eecb2363, 0x8f522b313a34cbbbdd3c09d042c8b00df046001ef30433494a0a96000015426a37ca699eee3de4325635693702e11c1521bc741c41383b2e24da7c51370364745cda6fe0bec90e52f32165a2974b8f6a0bc7a2c808d3ab6f, 0x990993b057a032a8398b7af00a8005be60b7f300b1004e000b8936076156ee02704757e78b810460002382a09a8df29a677bce38388270ab7701d97126c05d0c958c444df568230e67082d20aa2159aa34177d19df460e5, 0x8f9bb0826f47f8c202380076da0df388808c37c713707d3975cd01944f8e12c5bd3696f982dfcc02c401d800d06ed9f388808d97df48accc4ad6866de9e06537793718d88b428fa1d70240c8e2d378e0ab8273696f598db2, 0x7b4e203c819d5a4dd67e22cc5bbf412880540801de8376cf9c44046cbefa4562b5a19b7a7819460431b428fa26d6f423cfb4ed00e329ea0540000cacfcc543011955558f683cbe77d3975cd4091f45c49b07338482932a3b, 0x3fb3ec268000327409e5d91c8ac4eca3b08e002860232aaab1ed079032f5cb8936c444df56ede59ec0b312b5ddfa094433f9e00a8da5be60b7f2fef1e5c211f761f34760a8003dc08e11c004f4a3a32423800046555ebaac, 0xcc545823800bb86d341bb67ce2202365f48d8aefe5be027a15f53d7558f680ce5d08eb3c2682760a9f6fe929d64d6cd0a8dc5532f0db2e08e001f53d7558f68da5bebb89ce86013032c096782760a0ec105fddd87a91da0a, 0x978e64398931a7238758009ba7b89700024e3ac758009ba4b8758002e24d80cece6410b68b04d0e200355193d427ac950b926c755f9c9188e3bf42c4a09a000da3ea558f6811879b7c5c49b3d70337728627305464c23ee9, 0x6d0098fa1c3a0ddb3e711011b2fa46d0afa9563da0339774d9362e208c3cdbebf98ac23eaa4a264f5935bc54d1c3c071b89b2958b585bc1f11d8ebb6a19e613653d247d051fd16113823800d55c780c8eb25c185bae36, 0x84c11bea7aeab1ed079bb99881d8528a65c49b0196048291deecde91918282ad3c3650e6290400a8000193a04f2ec8e43b23a91d871000fa9563da0326d009847d620f0bde60cc4c0ae4b7307c1e45e0994168ed05047, 0x26c0668b42d09a0ec002132e24d80cd0c05545adfee9dca4e415000a197710997126c11f41bb67ce2202365f7d3975cd409158067314530a41c58102a076ae51d8b9913b80464da23e650150000323eb764645c9b7a3283b, 0xd42065fd39957e748dc12f82011c00213055aa8c98194a3a85e83ea558f681187926da15f4c0976d7181db6519c11e17c36db831867c6836cab99ab743a1aa73b8b9c8abb5a5b52c840ec0036519d0be338470000a909971, 0x8eb7c6996b0f03855e6772031b822edc18c33d572ed1d6cd574ab9054000e86a96a59172134b1d600350be77d3975cd1d237104c399c296e3840002ad4284c9b171d5464c1dade08e5ac69adf0322e4eaabc8261e0006aa, 0x64b028676d20f000350eb15bc1f023d465be1e0003b6d06f9c440461be389b83e9cbae69f53d703289f5cdc1b758e2e6a58b98c82e2dbe6a40ec003e9812fa9563da032edb42a1326c5c411879055a87553d04a264c1dade, 0x3260ef6e1c288eb7c67047a3da54f59d225e1e01d80089d9543c000d03ac5763ea558f683c83bd5464cb8936d420a9f4c090f01cc67c475be11eaa695076000156b126c5c755193d02bb1f52ac7b41e41d878a662e4eaabf, 0x25c0033b8b9a663840003b054f9df4e5d734064e10cdb7f98870dc96e60f85e10a1780009b1712143840003b7d4ab1ed0196f80f0bde60cc5725b983e0f22f04c9cc41682823800054f9df4e5d73406758ea1d549449b171, 0x558fa5db3ea7b4e231cba40321cf510e125d6fc9c8bc000ab1f4bb67d4f69c4639749a88239362e20ef31071415b68398230f22f2865dcd06f9c44046cbf975cd409158f5c0c9cc7edbb0ca5fd4cac174f62904089d843fc, 0x11011b2fbe9158651f52ac7b408c3cddc1f4a01eb9cc25c5606ca4302e7dae2ee03b28831782025c0001d82a08e5c49b50c17944f74819214fa9563da711a6dae2a2a02560005bebf9c7970e6525c0002397126c2f01d82a, 0x25d9dc5c9852b16fafe4520540002392ecee4d8b88190542f08503ba1944f74ee5273bb1f52ac7b408c3cddc7afa6c6ca4343977ee2dbe040d731794430a000239362e2064150bc2140ee86513dd3b949ceec0e3a0ddb3e7, 0x6561b1075c5220688ac16d00005a07958000f78ef23b43dc00e812e00008caa8bc0008df2996b08e1e4006c908e11c003dc778dd90c3d57da5b0b6e1408e000151ce2e20ec003ea558f681503ba1811c9b1710461e45e513, 0x34468ee206464e560e18007260a9cf1103444e0d180046f94d0db8e73d025ddd052c8d8cc7000dcbbb0c4000327bbe331850000ab1d0fc178f69e2b930468df29a6743655f1c02035f0246a3bf6fae78976325d58130a71e, 0x1a8efdbea377bcff1c094d3d9666002e009d158270000543947e02346f94d33820c742f1ed3c543655eee3bf6fb84f0a6915d4bc4d1e316c4218ea88600005a061d5001b244308600177ee2b1365184ce38007260a9cf110, 0x30a3a4c415735ef6b7a62cb7f8e20498ecdcf14b20204d2d8d248e838671d78b16c2785043313648138ea9e7ba7745ad04e0008df29bbf6fa971b69de1c11ba32102c4479c0066d1b6778006573aa754000981754d0ea800, 0x1360001563ac7026c5e3da78ae4ddfb7dc644b9752e9c085b44d800054efdbeaeabf45b6ece036ac68ade96d000c59075da2da0009e321bfbb9776086001770150d446f94d33bbf6fa86def38ec758487e70708e5b4118bc, 0xab1d0bc7b4f15c99852db0f19aeebd5371320e456be6763990e184af2701d21840032b8c218400022c962026e15e16d000efdbe92eb8d8c96f2eac0826c0004e10c26ee304e0000a91be534362189709b5d255cbd823, 0x26c5b49b9932925b40066e437c2dbfc038f40f73163ec4cd694f0c22da000695811840036484f09e00189b24b8426c0002a1a88df29a6743613b58ea1d54f402aadf2d655cd7e3881226c612dea2c438db04e000f09c310e, 0x4368df299572aaf5def227c7008b1d3da2c8dbd1468bcdc4d8b699de16dfe019033fe0f7310c2c7d899ad16d00086c11a37ca655caabd77bc89f1c13733e64d2532ccc5230ce80004686d1be532af8e01168b2ab8e9ed171, 0xcc5b92598894b870c000d2b0470c0065708210400023a1886d1be532ae555ebbde2e2e04a6d2b44f8e01163a7b4591b7a286c7a2c9b05ab225b4e1aae26e0f4c9a4a65900e4609e10ebf4b680005e972c94b42f270c00023, 0x7bc5c5c094da5689f1c022c74f68b236f451a2ddfb7d26c5b4701c355d9b4eac930b100cb680043608d1be532ae555ebbde44f8e09b813326929965d3919988ea8009b59b90d8db60564874a298081072862d550d80e182f, 0xcc5764721c33cf44385d918072501f96d0005c695a4a32608caae3a7b59b934a4946f94d0d9646de8a1dfb7d71cd8c74593d16f789b0e01b72f14d1c22c2350598f1b3e79c002ae3aad48e18000474310da37ca655caabd7, 0x3ce000691682d0002ee64ec9f769b0168bb25a00066ea18f78a6a1b73ce042d59125700c1f83d5fb8f9ad29e18470c00023a1886d1be532ae555ebbde2e2e04a6d2b44f8e01168b26c5b4e86ade0e64f1b24a6592c6460b6, 0x2aaf5def227c70baf7863a7b4591b18a5044f15c9e6e708e04a6e8b73c4d8e86ad2d17649199349421202408e00785789e754b6fad79a23d36f69520d16d00e3a9ea3dc0005df0a3d4001de2f43d20032b9e73ce001e126a, 0x2da0009b1710465568663a7b4e05ef14dd174ad1be53436591b7a282aef5d13e380445b575ef0e1f024e1b9e14e37db18a5cdc9a5e29ee60447ec90e945301020e50c5ab6d544a13dc0006dd0c1c1c3e04a1b0468df29957, 0x5783502680070208caabd72dba04951b6d73a64ab2277bcf9f2eb9a2da001c08232aaf5cb8936a198e9dfbde4368dded37d29b94cb252bd1655db7a274518e01116d5d7c3f78409386380f7137cdbb94c9a4a8ea2d86b52a, 0x6077650f20b000381c9bbf6fab9201ee5dd8163461eac65281789383458adab303bb2878f7000a18f78a6b9e70216895ae48062c746560386000160ca01e03c000b92e24db50eaa0684a8f59b6326afe58a4a09a4396f399, 0x7b59b9e2a1b46f94cabbd735f025c739e2c8d8e82e3807289f311ee3841cddfb7d3bc381b780f4d292772b8041701d78ddf582c39ae5bdb5cb0f8b4e8e38cf909800dcbbb3190e0726efdbe858d187aa502f127068b15b56, 0xa198e9cf38e7bc86e0ca377b453729e6e78a590d79574d2e4db7b638138e007d0507289c87662386380f707338484f7a2170b0b0582af13444e00780080e1920745e12285c00091121848488007bc4d8b88b983208caae3a, 0x684f00a988de8c87096f00472757edb00558e85e3da78a0890da37ca655cc2ddc1a8efdbebdee3c6ec27b2bbbe71d3ab49b7a561ad101bf4b800796d3bc3823a9c300144c399c21c25b4000232aaf5cb89367025b45c84d, 0x650c596f5dab8bbb33061c6b56f599349b69168e08be18c27109a4a4394cda72bf782e593c2f52dc84c00349e065c4c168e6eef05cb21c000d276babf3dd561e0b966eef45497034260036babf5dc5b9494cc72cf04f7000, 0xd5ac0a8a68ad114d118000a261cce15334400007009ea274cc39a1c0008df29a1b2c8d8de2e6e71c479ad29e94084c0003402a08e4eef02786237a5b05fac844de133864df77def426cf4e180065084ed83516ab93909800, 0x438880ef2304629563aa560000d3316e50328df29a6702bbc31d5dc0462f24ebda10ef1523b5b02e9d6dedae8ed77da4b6a60ac42f74deb729540049d47e91c0066e10ed6d194a047e0008089316d224e5a310005c49b137, 0x1a8f792b613c28c4ee15bb64770d70593702acd0e2203bc8c2371011262d8e5cb59226e50e000c240a91be534378e82703402a2f1ed1646c6dbc11c9d2ae616ee6f0832efdbebde71dc78ddddf5049d589df94277e97000f, 0x77edf5351944049b646a6a0008289f1d84da00015237ca6efdbebde44077918302ca9a1e381fd4d400016a291cb4d12b0000548df29847c24efdbeb8e4378e82703402a2f1ed1646c63a337269492dbc11c9d2ae616ee419, 0x680545e3dacdc9a5e282393a86d1be532ae616ee6f083235133bbf6faf79cf612e0e11d0e5b0dca2c4b4a6a702534f652ba6c651011c28d124a46491c45bbf410944a441604a5d2adc79788036d51d8018000549591be53, 0xa56809dfb7d46f94cca21bc742f1ed1646c6dbf3726978a61411a67b611a24948cdca2c7116adddfa084a25212b4d92b2e90910246fdb14b94d0d31569a6b2963847b6594316a745512850e000caeb142380009c70c1563a, 0xd04431eb16448edbdb18174eb056d88955360001a015dba0651be534ceefdbea1b7bd8eb315dc833a2e4480eb2277aa529a30a2f007e228cf34ded0177ac5913ac1f82adbdb1895524000e10ed9669e00002abb8e05ef14d, 0x912a6c071de56cf68aca8f908a480001906998b72b7f46f94d33ddc02b065e2ab102f1d8ce3499044e15b00047e305588000320d3316e56fef793c29202bb751be534ce86dcf63abb906634c865346145e622ddf19e69bda, 0xb7a9d5a4ddf62c4794f2c3536003016032009e594ca7586002de5fa5c0ad80003402b06695a0277edf51be53329b9458a922d2a6c000340320560ca555252cb3ba920000641a662dcadfdef2785240576ea37ca6efdbee3a, 0x5347796380077edf55b20246f94d0d9646c6f173703471c479ad29e4276f5a4ac35c3782efa7458a00015237ca686f1d03402a2f1ed1646c79b934bc5047274abddcde1065dfb7d7bce39c094da568090e29b5faad9ad213, 0x440778702308dc24c5b1013972d76c1b8006000271c3006a6cb582a77edf5c7237ca686f1d03402a2f1ed1646c63a33726949208e4e957bb9bc20c8d432880962afddca2c443969b4a9a963ead5b20011be5377edf5ef0e0, 0x6faf794d9013bc3b510489404a6c005dc7bc1151889316c294e5cdf9a7b65389d2c24a6c00237ca686c52b632c8101dd8a500049c2004000021d35db94d6000271c30540d00a9858323511be5377edf5ef0032d75854dad9, 0x7bc1381a015833bc2ee02330b274e1803bcf7bb72b404d6a6dc094d4394aef41944052480180009c0d00a82393bbc001de7bddb953582a8338e85e3dacdc9a4589693866143c8d45369ab56a9b0003503c8452d28df29bbf, 0xd00ad96c9373272496c8007bc535c0af16fed293c6456316e50e2cfb8dbad4dad9000d29afe41536001dfb7d46f274115bbb4a7c98f44c8ac15d0e0000780a99619392470c003bf6fb740876045c01380002a46f94ddfb7d, 0x71cc79705bbc06479ad29eb62cd19f6249564256d0000079881e02a4368df298232af771ef14d09d066f72d95b200001e62b61770153de29ae05dfb7d71c8df29a1bc740f05e3da2c8d8c7466e4d2925c20232aebaf72699, 0xcc40f05e3da2c8d8c7466e70808cabaebdc813a0cc9dd33a015b2e1387ab66d2d93bab6ae1db25b8ba9735c2a4e7c8270006a6c8efcae600185301ae966988d9bdc2a4e7c96e000dc8b85dfb7d56c8df29a1b2c8d8de2e6e, 0x5c185190dd7876c916d000dc8b85dfb7d56d771ef14d702e391be53436591b18e8cdce133103c5d7275961ddd5ab6a6d5c3b64b71752e6b8549cf92da0000f08752b832b64005dc054f78a6b8177edf5c7237ca686f1d003, 0xd00efdbeb8e46f94d0de3a0782f1ed1646c63a337269492e11e28232aebc575c1993a088e1e2226fab5bfb512d34d93c0484b8870d35378aad694f3f0082b0c41e50bccd4d96e2d4380037266277edf570adab7f71ae8322, 0xca60f0119574ceefdbeb9eba06bf1c3745c1024886034380001563a0079881e0bc7b486d1be5304655d75ee4bb8efdbebde702534272d9d00ad970adab60872e35d05c185190ead32724827000dc80ab315dc702f78a6ad9, 0x1c08c32a2c794423521593b856ec6f8b2b7970da9a6a00000f315b009c0f011ddc055b9178aebd00b850e419044ff16d137d5adfda89694d49a80004e0079881e02a0f23509bead4d49a80003c326406342da0000a90da37, 0x6584df569806a20988316909c000b48be2d20001e26d3006000003c054f7a8b41965888118220000138153bf6fae391be534378e801e620782f1ed1646c63a337269492dbc119575d7b92ee0791a8f7935516833275101de, 0x5b8003508901663501a6aad62e646a92f4949b55fc3ca3eb680052e96a5b936800d43ac73b8b91b515e89adf4d4003556b171ce7a8d08b16144d7750fd1a87000003055773316e45d60f17882309c9a9106805c28720c822, 0x912dd16f2e70aa5c4d7d135d8b6a04adf55caf06789d3b46e29821c0000d128b7fd55a8758d135be338ed51e3704be98078138bb000034d55a8758ac81a82cc482da5dcb70de24aa36b9897ae7000f0a64ae60014baa9c3c, 0xd62871b46aa3f04d9b4834d42bb0509b8a36bb97a11a5ea439b2aec000f0b7faf5001aab58edd2e0d957a000069aab50eb15d9584e90d5a36bb976000d55a8758cb6a5e4bd7751b5d80001a6a1d628df29a67436f790e26a, 0x46f94ddfb7d3bdaab50eb171ce79b4b6843861371d1a1162c34caec001ac5b41366d20d350cb65cd5850e000069a8758a1c6d24d9b42ec2d643850cb65cd58487000d55ac50e1f8d42bb16fd0f5dcda41a2f421c46887000, 0xa57224b88ef8e2d38006aad43ac4582af0f0c9c0010e1c08df29bbf6fa77b556b171ce7b71d1a1162c34cb0800043870237ca6efdbe9ded55a8758b8e73c2e55fc89a3422c778b09224bf2a471a5464c49c6e5e8000870e0, 0x161b7745c910f0000870e046f94ddfb7d3bdaab50eb171ce79762f40f19dd25489a3422c778b02c3244c992f8e21e0002ec21c3811be5377edf4ef6aad43ac584365308c9da708b89d2243c1332022ce37078001a8758e8b, 0x4378eb588bc7b4591b18e8cdc9a5248554ce0d0abe38040945ef04d0e670b6a8e1731459fe11a031582cb23209a0035882a0f0c94309b609ba642680046f94ddfb7d71ce7b58ea1d54438ef0e00f0284481b8db261371d1a, 0xec0182a06813755193d421e03092a36c7ad6cd1e19c3822504e001a856f3991aa6e0268000541e46a237ca6efdbea1b00613b58ea1d540d02aadf32655d9104d3bc38237101885b603c1eb006000153bf6fae391be53, 0xd420d1e825109b718271de0aa1e28f1eb09a00015237ca6efdbe9de04699d0d957c700801d9dac742f1ed3de0e670876d301c2ab8481b8800e640d321ac83ad1963c0aa0001d8030540d026bde09c1cce13976ea2e5bf04e, 0x59eca4186060aa0001521b46f94c11957ba18e85e3da78ae4edf84db8c620c53224ce6bcc703b00747aee3de8ae6e05c8d56e8c84a6eadbae64e493666481540003b054f79d361237274e9784e0000ec0182a46f94ddfb7d, 0x7089a41183b0068df29a67437478270b98326bc8505531d98b729881624b8729cf21d848ed1b8cca354e86adbb2afc721f5b367a79348b0aa0001d803a3c0a9ef1ec373226aa09c21c00026dbfb8c62372055e0fc7b09e14, 0x832e001de62618b3d5fead3ea000154190764df7299357ec30b080009a0a90da37ca608cab83b77edf5ef1de0aa1cce10eda66ab89b99f8322a8c9e7364598975b6d31d1a2e8dc666ad56eb90e000136ee02ac742f1ed66e, 0x8caae3a7b4f15c9a37ca6efdbeb9e1c07796399e33c000153de3841cc8704d4368df298232ae0ec01a67a6755070c1935f8e1b6c0931c080489613ea622e312e1ca73d051d0e0f764dc0e473300042064810bb00002a, 0x8113c6364e002ef8232aaf5de1af46102b10d957c7089f3138e73ceecb2363a0af15c98e0c75bd3162170c8c4c2c32260a0914f1a264b823059581fec940031365782d928003c95c5910007d2eff3ab08000f2f3a2f4, 0x15886ddd9646c74173119e77edf4ef3c5cdc55c703d72e24d85cc199138e0399c207289dfe0315e378192ee5dd882f19217c09a44c306361cd72fcde3b7b6b997b27000f15c9a37c74c8adf2323450b2dedc40c6d5993863, 0x62682c001361c0e39cf0232aaf0d7a30815886ddd9646c7416449c20e7988cf3bf6fa779e2e6e2aef5cb8e3804089dfe0315e378192ee5dd882f19217c09a44c306361cd72fcde3b7b6b997863000e39cf0232aaf0d7a308, 0x38522480e22ddfa0884094000f8e3a8931298884a000cc5bd0c2b8e73c08caabc35e8c205621b776591b1d0577edf4ef3c5cdc55c706f0c7018f1611060a16105eef202fd64d01f4160019fb3ed04405fa81f932a7af1dac, 0x26d22411955786bd1843bbcdc9a5248ac436591eba0b203139fa9d69d0cf585ba1c4ac2c0063a60807585b0b000e7b11682608421faa0b001988c2b8e73c08caabc35e8c205621b776591b1d0577edf4ef0e026c82c4a475, 0xcc5782efb136237bb024c147e8fc0066e4d29261e28a9d0d380066e6b68ca5032500061411955786bd1843bbcdc9a5248ac436591b7bc57ae4d8e14898fc8b3463fd062bc585eef203139fac9a3ace840ece8c4aa2585800, 0x3bd9b9348b1616615ebe9c2031f1a727d47e8fc000232aaf0d7a308776381e2b8e73c2b10d9646c74173109464b9b9348b1dca61524a3714e37ddfb7d3bc55f12a89bc73a1655ae47f6b38e31389a4a71c063bf84411f800, 0x46555e1af46102b10dbbb2c8d8e82e6e4d2efdbe9de78a55c538e07af989939851282c585a47c7018d139105da161ae23fb5c82c31800046555e1af4610eec703c571ce785621b2c8d8e82e6212891c31957c70c95dfb7d, 0x2e24d9cf38e436eec701646c741431d168322509bead460c0b3bd14912828318000c6e39cf0232aaf0d7a30815886ddd9646c74173726977edf4ef0e058ecb175db016264c4a094001a4ed830b971a705b0e7128001c739e, 0x77edf45cc1935f8e20498e040252fedbf42f9882c19e60a650d18630302500002a09a8df298234ce86e0c9af31d0245caec0e643aee157076efdbebde2c27d4c419ec644b8ca3030c76f0a589400008caabc35e8c205600f, 0x93bbc2d83e38ea24c4adb162767ef7d612c2002ee02ac742f1ed3c54368df298232ae99ddfb7d7bce78d7e38812638100a733c6503181743268e2a2ed0b05540002a5d8381ef1c209b7731d0bc7b4f150da37ca608caba67, 0x5d8250b0b8e73c4df56b513008c28d1a3000f78a69712e80005d9742e2000150e0bb8f79c739e2c398975dbfb6041a3d32ca34535181610000a8703bf6fae391be534378e85e3da2c8d8c7466e4d2925b78230766177a155, 0x41837e1c2420ad05c9e800bb998b7268042e7c053377a56e58a6bbe782f74530003e04f5bbe6ccf4e58530fb77cf81c59d114c001e59f03e00028b47065885c0002ac742f1ed04dbb8439ef1c2cc5b91789745d60ec01873, 0x4928df29a1b2c8d8c11957076e39cf49d04468d966d676829a8d13da28744e868ad114d0530000760a9ef514e007869a1d10000a9dfb7d27b6e2e1af327a0001539e71d46978bde384efdbe8e80768dc7cd93b856ee1c8b2, 0x404ed356a0a4ad235c094d96668c0002a5d8381ef1c20e643826ddcc742f1ed21b46f94c1195707699f316e45d6bc4ba0a6a2d8e34002076868c530000558e85e3da09b770873de38598b722f12e8bac4a2ec1c01cf37269, 0x93a0ec0190e2c2623728e0bb98e85e3dacdc9a524a37ca686cb23632ae68cf823047fb58e85d942e744720d654a7a473daf14a4f49e800414c0a8a23f0000ec153de702536959f00000a9ef1c20e77701da37ca6efdbe994, 0x812638cf19473818c5300021c13415237ca686f1d0bc7b4591b1bc5cdc08cab83b006f79c7073384bb0700942c229b7295593bbc09ea5510e9ad4135b4657b98b5bd586d244a00014c1343982a7bc709760942abbc011822, 0x31ca08f81af5e3274116f086e1609eef45fac15a4dbdb88d68e2dbc1f25540026b10f7b9adb05b7ad249e800055988c28e00468df29a674364df72dd3026160531af045bc201c7520229800662ba777015237ca6efdbebde, 0xc389d589909b3f586f7a9a462650079a30001373102a128154705dc4368df298232ae0ed33bbf6faf792a98835f8c89740960667ade19429618cb080009b9884a055bb80a91be534378e85e3da2c8d8c119574cee39cf51a, 0x4ce86f7a4753467a4d11af382c1604eef0b082cd1000054382ee02346f94ddfb7d044d2582858807110808647e0ff4ca38a01e7a40002a30b1d57ebbf6fae391be534378e85e3da2c8d8c7466e4d29241dbdeb7b711ad1c5, 0xde06bf1c2e4812440cf305328160f80637fa05c880000548df29a6773c558884092200001566230a3831d0bc7b486d1be5304655d33c753459d8d7e385c870604902c446880002acc4614705dcc742f1ed3c572608d1be53, 0x7bc2e60c9afc70b92e35d031c080c418a806a681f9373ea4400002a1281547010e09a08d1be534ce86c53110173064d7ae431c5845300007600c2704dcc40a84a0551c043aee21b46f94c119574ceefdbebde2aa5877a1a2, 0x8aa107280438acc7ad8dc2b76d4cb0dfab3eaec2180066e584b08006a6c8ef21610017701563a178f69e2b934368df298232ae99def1afb7f71ae82cf31c620c56ad534554005dc0558e85e3da78ae4d0da37ca608caba67, 0xbb88df29bbf6fa86def043310678ca02e0c610c0002a46ef79cf40914e37c2698e0464384a0551c0298aa82293a442ee3bf6fae3b29a1bc742f1ed1646c63a33726949255c1d803dc8bad78a9ad5ac09a898029a5d12e534]
private def sub_c_0_6 : List Nat := [0x4cef787cd9316437d2148c94424dd71bc90674024a223a3895799610000a8705dc71ce7ad86f0658bac8351a3e08c03180009a4384a02a0aa38053110bb88df29bbf6fa638219e320c7c0ca0430000a82698e8122984a055, 0x7b4591b195777edf5c739ea34a08f82f186e586de1800ae584003858746000004d21c2502a8a6054380881550c608c115dc46f94d0de3a178f68b236371ca0978b9ea347c21be8c46064c1da2014b275dfb7d1d19b934a49, 0x46f94d33bde4568cb1319e0005841504d21c2502a8a61c0440aa8636fe8df29a6704610cab49dbb98e85e3da78af78f823089ca6b6b2eb294c963f6264566280002309a438150940aa38053155044442ee237ca686f1d0bc, 0x6a31b49f48d70253659a5ca6867823e50c5a65cd8b536b78bafd3496478ad61dfe1061a6220030017e51be53436591b1bc57279b9c7650c5a6c591e2ebf57fda4881408b0c4186988865c006c90d21a40019708f34c23800, 0xc7b8f02b9801f364ee1175164d4c6fe50484746510495e410c0003b00613487094054154700a622013aee237ca686f1d0bc7b4591b1bc57279b8119574ceefdbebde71c5564e82208655831b7f2c2628ca29ac45ab581256, 0x6fa136ee10e128154700a622000c219945d6294f86e53c600c0000326e13487094054154700a6221771dfb7d71c8df29a1bc742f1ed1646c63a33726949208cab83b4cef79cf29aa34639411f035ebc51049d04418e1b858, 0x38ec402380005486d1be5379008caba677bc00d13e38069bc0c282293b9df1d0bc7b4591b1b6f55c4dccfee5ba69297e8137c6200e109e80610c0003b05400f58b7c2f64b47e6601320575a12e399990018000548df29bbf, 0x71d8e85e3da2c8d8c7466e4d29241dd1e1a92444e0be78f695628550000a90da37ca6f20119574cef7801a27c700d2ee0228339dc1dbbf6fa650529e7b24ff01904e0000d37813d60bbd026800bb86209e6f4136c87015fe, 0x5e3c7a1bdfc0b026c003cb3e82500002a4368df29bc804655d33bde00689f1c034bb808b3be3a178f68b236371ce782a8e058f00e48a820b03d2fe0630000a90da37ca6f20119574cef7801a27c700d2ee49d8339dddfb7d, 0x452760ce7777edf5c763a178f68b23631d19b934a4978a0ed0568ad116a0270633e7848f6094ca0491b02a8136ff2508181360001521b46f94de40232ae99def00344f8e01a5dc0458e85e3da2c8d8c1db8e73d469413e8, 0xceeefdbe90e3d8154ef0e09229546a1a221c00245489d204380002a4368df29bc804655d33bde00689f1c034de0616ee67777edf4e10ed7c6954706909146302d19414c0001521b46f94de40232ae99def00344f8e01a5dc, 0x22100d2a880de8c145300005486d1be5379008caba677bc00d13e380697724ec1977edf5c763a178f68b23631d19b934a490763804e0be0ab695e39d258b6788800005486d1be5379008caba677bc00d13e38069bc2ee419, 0x4eb64c96800054f2001a4a4368df298232ae99def227c700d2ee49d832efdbeb8ec742f1ed1646c63a3372694920edcf09b14d46a8a00f7029d6c989b0000a9e40234368df299574cef7801a27c700881a67714c43b095f8, 0x1478946fda858c0e0ab038000e16279560000a91be534378e9e40bc7b4591b1b6f4ce05d3ac1884e28caa80005486d1be5379008caba677bc00d13e380697724ec1977edf5c763a178f68b23631d19b934a4907745007b81, 0x29a5541c2f1b7cd48ab11cc4ea6a5015b070001abb5c5fb8c1aa1560000a90da37ca6f20119574cef7801a27c700d2ee38130a536588840459de026f093b065dfb7d71d8e85e3da2c8d8c7466e4d2925b783b82b061eb266, 0x69bc2ee02293b9df1d0bc7b4f17373bf6fae7a0212d3288081c3fc5e2062df3522ac47313a9a94056c1c0000544b5013bf6fa8df29994108f2011a1b2ae99def00344f8e0116778089281a6f0bb92771d0bc7b4f173739e, 0xca655d33bde00689f1c02293b9df1d0bc7b4591b1b8e7f90e47c9560000a90da37ca6f2011957c700d2ec8e43a17724ee3a178f68b236371cbc40c282b7cd4b13e264265540002a10886d1be5379008caba677bc00d13e38, 0x14b060a688da2b7090a84e0000a90da37ca6f20119574cef7801a27c700d2ee49d832efdbeb8ec742f1ed1646c63a337269492e101d89b3a1764721b21080e0f0f00b50139b0215bb05560c15629a0e00002a79008d0da37, 0xca6f20119574cef7801a27c700d2ee14d702e39cf4b49b497053542a3426c0002a4368df29bc804655d33bde00689f1c034bb808a4ee7777edf5c763a178f68b23631d0dbf37384076e78e85d92aa390d90848090238051a, 0xa9e40034946150da37ca608caba677bc89f1c034bb90641dbbf6fae04a689b05e182c8cb13281800002a79000d2521b46f94c119574cef7913e38069bc2ee3bf6fae04a689b3282968870bd1b5392a89b0000a90da37, 0xc018e898733856944dd426b68c90c8c2070001e1558136000150e509cc09791790c0f2001a4a4368df298232ae99def227c700d37849dcef8e85e3da77edf4ca20214c828fee640c753a44e1237274c43b7f1394c162863, 0xc700d2ee02293b9df1d0bc7b4591b1bc5cdce39fe2f10317159b33bca18b5541249421380002a4368df29bc804655d33bde00689f1c034de17724ec1977edf5c763a178f68b23631d19b934a490769281c0e509cc0979179, 0x4368df29bc804655d33bde00689f1c034d5b27426985bb808b3be3a178f68b23636deefdbe9de1c0c082c4037ea1cce120a8364b44a9944050ba0f3ce09c9550983229b8fa498600000a90da37ca6f20119574cef7801a27, 0x1caf2011a1b46f94caba677bc00d13e380452760c834ceeefdbeb8ec742f1ed1646c63a3372694920ee898731da82ac8da58092281905b14b07b18e306a789f158800c60036485b0b6001de05b0b60001c622055bbf41304, 0x2ae99def00344f8e01a6adc440edc739e0c6139f451a09c0001c622055bbf413044368df29bc804655d33bde00689f1c034d5a616ee02293b9df1d0bc7b4f17370e50c6809fe2f10317159b33bca18b650aa80c60018102a, 0x4d29241db8114c03ec9a7521c001ef14d7028df29bbf6fa651011a431900c39a7814c000153c84368df298232ae99def00344f8e20c83b77edf5bfd9132880a6d2924f0440876120c600030038ddfa081521b46f94de4023, 0x54f210da37ca608caba677bc00d13e3893a1341a5dc77edf41c6ad0c0139c094d0c6438405f83d81543985a4f06501c00005486d1be5379008caba677bc00d13e380697701149d8339dddfb7d71d8e85e3da2c8d8c7466e, 0x9c000153c804686d1be532ae99def00344f8e24ee2dbf2d6b13dfe0697701167777edf5c763a178f68b23631d19b9c203b1d884693c451ca7b24504d00010c153c804686d1be532ae99def00344f8e24e83408e0e01c000, 0xbb808a4ee77c742f1ed1646c6f15c70386936f6e244d38a9d589df96b4d52de6271f24e1788320c8134270800480f5910380000a90da37ca6f2011957b7899def00344f8e01a5dc0459dc1dbbf6fb00d7b8e01382f8263c7, 0x2c8d8de2b8e1f29d09c2f10627a827000d180a841a1b46f94de40232af8e01a5dc93b8e85e3da2c8d8de2e6e71cd6ededae692daadf62b62047affdfe2009e594ca709a0002182a4368df29bc804655d33bde00689f1c034, 0xa292347280f000e16230600003fcc84090aa002de5c36ac1380002a4368df29bc804655d33bde44f8e04184d1036f6e204eb7970dab04d0000a90da37ca6f20119574cef7913e3810613440c9db760d2ee022cef8e85e3da, 0xca6f20119574cef7913e38069bc01c5b009a621bfddc0452760ce7777edf5c763a178f68b23631d19b934a496dee11e283b73d6f6e235b38b696fc9de1c100ce120d09c3e588a742717fc3140e1250682ae1425e1802600f, 0x6def15c739e80670876860376c4034ddf5050393a05564b06afc8920aa0001a5dc054f2011c9d46f94d0de3a178f68b23636def173715771d80f015fc201a453cb296b8bc653c0b464296ddc1711a180000030860a90da37, 0xc5789dcf11d81218afd5bc464d6c4e04dbb808b3bb100d2642efc1a4e8920dc8c21bf001628b5b3c18c001273541880002a4368df29bc804655d33bde00689f1c00f69210c1a6f00716c026ddc0452773be3a178f68b2363, 0x23d7eb13e2b23b02431063c05a453cb295e2e7c34c1756c8646105500034ac30690000a90da37ca6f20119574cef7801a27c7003da4e3a178f68b236371c1560ce6e4d2925dfb7d1d00ee4e843069bc01c5b06fe382d291e, 0x46f94de40232ae99def227c700d378038b60134116778064403180005486d1be5379008caba677bc00d13e3801ed2421834de00e2d804d6ff7724ec1977edf5c763a178f68b23631d19b934a49076e782a8e0139695ada32, 0x80e29446c171fe0003c84f801068dc04f0017f1ae034bb80a978bc80472760cbbf6fae391be534378e85e3da2c8d8c7466e4d2924ab83b4cef79cf0601c0476d2c09464479cf86982ead90c8c20c00002ae1200610c1521b, 0xbff7e2ff6912009e594af10c67087686009e3fdada320d203c0002ac74f205e3da78b9b834ca71c01a40002a79008d0da37ca655d33bde44f8e01149d8320d33bbbf6fae3b1d0bc7b4591b18e8cdc9a524b6f0776eed28e0, 0x548df29bbf6fa7790dbc804655d33bde00689f1c03401ebaf310731daab89b8aa326cb33998e8d00e00002a4368df29bc804655d33bde00689f1c034bb808a4ee77c742f1ed1646c6e3b780430716c1bf84d01ed242ae12, 0x76e78ba41786eff121073a342346f8ffb277095c5bcb86d4c2680005486d1be5379008caba677bc00d13e3806977007ee45e208a4ee7777edf5c763a178f68b23631d0dbf3738407670a01c371c02704f5d1a487c821800, 0xdc8bc575e620459df1d0bc7b59ba01c37702534cef0bd0070f568a66a213c2a8001761702780005486d1be5379008caba677bc00d13e3806977007ee45e2baf3102293b0673bbbf6fae3b1d0bc7b4591b18e8cdc9a524b6f, 0x26e0f4c9b2cce6f1e3468009a0001521b46f94de40232ae99def00344f8e01a00f5d7989dfb7d086134ef0550e63b55713715464d9667331d1a0218000548df29bbf6fa10c269de436f20119574cef7801a27c700d2ee00f, 0xcef8e85e3dacdc0e026855d00ff0a69c3d5a691a884f0700002682a4368df29bc804655d33bde00689f1c03401f98aee03b78f44dbf94d2061540004305486d1be5379008caba677bc00d13e3806803d75ee4cc57701daae, 0xe2e13c000381380a9ef1c246f94ddfb7d3bc86de40232ae99c01a27c700d2ee00fdc8bc575e620459ddfe38129aeace1ead6a26982404d0000a91be5377edf4ef21b79008caba677bc00d13e3806977007ee45e2baf31022, 0x79008caba677bc00d13e3806977007ee45e2baf31022cee0ec1c13733a5349dbfcd000e00002a7bc0e0e1237ca6efdbe9de436f20119574ce00d13e3806803f315dc8320edc739e09b46a89b81b22dfed804f6580e0000bb, 0x5486d1be5379008caba677bc00d13e3806977007ee45e2baf3102293b0673bbbf6fae3b1d0bc7b4591b18e8cdc9a524b6f076e7957137100cb0eae3dc796c0a6a427f837e8d08db845d6c9b5357176c2680005486d1be53, 0x1ebaf313bf6fb2323b9930b85bf1205c00049f8c85c0000a9cf38ea3486d1be5379008caba677bc00d13e3806803f725dc93b065dfb7dc742f1ed1646c63a337269492dbc1da4211a37ee15bbb26ae2de5c36a615400043, 0xc742f1ed1646df709aadb149e1e8d29790c60002682a4368df29bc804655d33bde00689f1c03401f98ad8351087773722f10440eddfb7db78600e30577d018000055054e79c751a4368df29bc804655d33bde00689f1c034, 0xc481580007a34a5e430000054e79c751a4368df29bc804655d33bde00689f1c03401f98a4e85c49588b569bd8e01818f5bb0c61700002a4368df29bc804655d33bde00689f1c0340b892b5680fcc56c02ab9e71d46975c9d, 0xb7970cc00570fb44e1c20a0760001521b46f94de40232ae99def00344f8e01a05c659ab71105531ce79c751a09a0e02180f5d79881149dcef8e85e3da2c8dbc1dbbf6fb70ad8b390c00b74525c8094512785697866aa116f, 0x7600175ee4cc5771e46ad0c73682b25c2f22243180026e1582e7144b8dfe598630002ef8905c0002ef898560000a9cf38ea3413421a1b46f94de40232ae99def00344f8e01a5dc01fb9178822076efdbe85c659ab42b31e, 0x689f1c03401f9897583bbb808b722f1ceeff0a69c3d5a1341c18c20cd44245c3b646602a80009a0e01521b46f94de40232ae99def00344f8e01a5dc01fb9178aebcc58e85e3da71ce7a8d055076e04b886349464d9648c, 0x2c0c786fdb217010c0038fa141a40002a0860ec1c21b46f94de40232ae99def00344f8e01a00fcc4baeee04d045b9178e777f86308308329a70e4ec660aac7addb5bbcac56fe5e632a1540002a4368df29bc804655d33bde, 0x20d889bf8559a6f5821c150060001c02a4368df29bc804655d33bde00689f1c034bb803d7584d045b9178e77076ff0c60558cf988a69c3c44e048337f9a62de04bb008620f1d0bc7b45c4e149c2c8d8db7b8e43e25434db1, 0xc441c1825b0c49c69bfb512df1df4048d090053481a62bc0e00048c82a1c01180000670b6880f0000a9e400326c00c0002a4368df29bc804655d33bde0079dd13e3806808aee00fcc5b9175af10701341dbfc702534c61c3, 0xc49508b784d00000f556625d6f235693759f773722f182c08def18346f94ddfb7d71ce7b115b0077468c74773345bf1204300000da8b7f91a1200a1a628c0ec00003d5598975bc8d5a4dd67ddcdc8bc411c6646f94ddfb7d, 0xc45468c70fb09e6682a952726e2cb14bec47890d98ad3842719836f2130ce8c4830b08b31507d000f2c9a05500000f556625d6f235693759f773722f182c08def18346f94ddfb7d71ce7b11351077468c76870c06698125c, 0x4b94625f858605876a38da08600001db026e098834be13810c00003d54baeee6e45e3059ef183791ab49be6259e08c1c04309a1f41310697c2701c000007aa9e46ad26f98967aebbb9b9178c169048df29a677bce39cf63a, 0xcc4b3ddfb7d71ce7b114169040e0de8436fed441dd1a31da1c300e56045e52e24eda7b45bde50a1e14579c33c4820cb02ed07000001eaa791ab49be6259ebaeee6e45e305a413de71ce7ad80700874683e84f83d2f8e109c, 0x6d2da0df03848437f29a67432bacc1e6259e03ddfb7d436e39cf63ad6e778d31d8a343ec9d3932c46ccb31b56de9a4740c811b6c41d84d0013c9195bbb2d45d982b83f51c0e303b00000def6aabb8bacc1ee45e2f2356937, 0x64df553c8d5ad45bfa377bd773723696d06f81c2421bf94d33a195d660f312cf01eefdbea1b71ce7b438e56045e43ec6dcdc59134b6f6c69247408db620ec1d80017634b3907d00000c9beaa791ab5a8b7f46ef7aee6e4, 0xa343edc99623666d5b788db621f41c000b6146198302b85a1e799670fa00001db0d55770c193704c418210be28c1340000346f94d33eaabb8f79e43696d1ab4df038432bacc1ee45e24dc0784d1380ef4047e7fba301d800, 0x5e263852bdec44908b008900000f553c8d5ada1b49370229906d00b0769726a84d1d25e5d687d0002ecdf84d000f0b4703b00000c9bbde790da5b400fd55ab4df237ca699dc739ec75773316e45d6b3cc18384329081d84d, 0xbe32e6cb485fa2f05c000356d685e00017617c2f800ca417c2f80046f94d0db8ecdc59134b634923e45c0b800000f370b29b19d9a40a6b7ab605c0000338edb1b8e6de2a329bbf4a00d00ac194375aa6b25b14c003555dc, 0x5cb3ee19ce143aa781214fc122e00000362784d1be5379086dc763a2c86ccb12367b432d5ba8f179365a48bc0007905e0bc0002ec5e0bc0009dc61d7617800001eaa31c29777e8267e8df29b8ec756cb0e0b21705891b263, 0x6d0da5ef38ebb82245c0df433b74593a374e2e00000346fbbf410891becfed86aa791bd18b5dc5e2297113048cc4ddef00fca699d0db8ec742e19edb162778f09d61178dbdb1a631902373741682a9a4114824446f5654ae, 0x79086dcf63a2c86cd1b4a87b49246fa8f2871ada48bc00000c3e83846f94d33bc86d0da50dbde71d8eb555dc14a2e2f05df504d8cb21b346cf6855a4951f2ca6ca196931ac5c000d542943e838ddfa099fdb046f94d33bc8, 0x9c8fbc3c8dab3e3a400003d54f237a6efd04cfed85df62778356bbf6fae39cf63a178d8d319261d19b934a491872757ea13c38cf6f7d619c85ac5ed9f9ae37114c6a1bc003648dc1b800235ad269237a4f8c300000d1be53, 0xfc00355038791bd377e8267f6c2efb13bc02e03ee226091989bbde6d2da007ead37c8df29a1b73c378192b3156addf766e2c8e1074c8860b71483b3b7fd7103f1fb866378006c90fc1f80000377edf5c73631d0f224e822, 0xbdf7a990d61634c667264430cceafd5c46621f8000034c79b934a4971cd8c9338b77edf4743c86d00c95987e1d3274114e42701e46d59f0fc001ca49f1b83a40039e6927eee287e7f641dff07e000c16e2b3b0fd712199fb, 0xe377e8267f6c11be534cef21ef6aabb977c3f219714e8f6e87e00000f55038791bd377e8267f6c2efb13bc02e03ee226084ddef3696d003f569be46f94dc739ec743783b3634c649b372694921f861c9d5fa84f0e33d, 0x1fe4184dcf213896c216f920c00001a37ca6efdbebc87bdaaaee1373bd528211060008df29a677bc888decf01fe00001838ddfa099fdb0d54f237a316bb8bc43ea37ca699db43697bd8e90cb8a4ddb760b2b304520a570de, 0x26ef79e43696d003f556ad37ce7aee07e5e23788339f812eec8466e78afedc21073f76f6e20e993a0897e938426d506d014c7d8b4b4c7f6c81f4003cb3f241c00003c44c111be534cef210dbde73daaaee1377ddbdc84409, 0xd5a378d310605a8a65d8de0008df29a67d54f2356a1bc744de3fc7e52e7fded3fd81a41800003d557709b842df237800038ddfa099fdb046f94d33bc87bdaaaee2191bdb76efba30fc000018b80fa0e377e8267f88982466, 0x1b5b4d2e04d75a5e43f0000060e377e8267ef21b436946f94ddfb7d7bdaaaee5b00fa049c094d3074acca07d00000de46aad5a6f9b436946f94ddfb7d26e2e03e9940fc3784e16917c3735b9170fa000019377bc03f553c8, 0x91ba1c728b800000f5518826edff116efd04c11ef00f791ab51be5377edf50db9ebb8e04a6983a6c65052f0f13897295c0914829c8402e0f4c0ab068c80b009788f84bbc243d0000060e35507d3104ddbfbc8d5ada1b4811, 0x701f4c43696d01e9dfb7d46f94cca0a5170e2b77e8267e4ddef00f71d7706f0c15e221c9e8766c698c9323261d3c870076000f21b4b680701f43d6efd04cff1130426ef7807eaa7143044393d6b620e1f5bd8667ec6f000, 0x539a3018bda866aa8cf1070b600001a37ca699f555dc7bc1f83b3c86d3ab4bccbf432da01c07d0f5bbf4133fc44c109b80f18221c9eb5b1076f5a485b87d0ccfd85b00000f1d2f10657163585b0450742d800d54f23569be, 0xbbe2f1b1c6b4c64994124720c002dec3387c7ec7c00071ce7a46e87a343780000326faa9e46ad0fadff69a5c0283683f0766d2da01c07a31188b77e82608f78079be46f94d33b8e73d8eaee3022f32fd0c85b91b46a79591, 0xd5a6f91be534cef7aee0da029b4cb4a5c0b637883017433b760acbf746699d905b000f23556ad37c0e03e9886d2da03d0140b63789b8da2d21f83b6efd04cff113047bc03dc763abb83044393d6b620edeb491f0bc4195e0, 0x538568adaa17b589b13b84c76aa97e3631f36c68ba011f0001ef3c86d2da0078c110e4f5ad8831f0438000037bd05a0a9bd86620f461062100005d97e20c0000187e0ecf21b4b680701f43d6aa3104ddbfe22ddfa0982466, 0xbb84210c90e1f020f461067df46b43cf26040e000137071bbf11682608cfc3ebc86d2da03d07e46f94d33eaabb8f7807c666fe1d88421921c62356bbf6fa86dc739ec743e20f4336b6d70ef1a620e204ec5c4a34638b54f2, 0xd5a16c00003d557709bb8e46ef2329b68d5a99c3eb7f0fc1d82d8385e20c40bde0bbe2f26b36334ca0a6bc6a4520e0000030b61f83b3c86d2da01c07d0f5aa8c41376ffbbf4133fc44c12333de01fab4df237ca699dc739e, 0xbb80ab41bb67ce2202365f7d3975cd40990e4b0a382a0000b06507d0fa0004d0971318d43e800d55771f53d702fa0ddb3e711011b2faac7b54336f622cc419f77ab574fa08262889e01e800137d540f167ead0ec0035517b, 0x1620866d5a01600001937070f9df4e5d7350247d0e26e1aa80c8110fada007a64c44fa9ebaac7b41db316efd04a215a87ad06ed844046cbe2b2866debb93ee7819428e109fe80bd1825c004dd0b21640062dc5ed843f000, 0x166529550fdc0c09ff09808202c003eb130260003dcb5226000003070ab1f4bb67d4f69c463974806604eaa023889f3e5d7343e8713700fada2860dadbc4dd3200f05440b1c1c00ec1eb4188808d97c565dc28e109fe9de, 0x700035580b1f9ab005800007aa81c01902216c0a076cc4ad77787a558fa5db3ea7b4e231cba4d06f9c44046cbf975cd4091f4389b807d1594336f137c44da1320da37c03c1510412c2dc815c4c707000207e0b22184b8d9, 0xd7a0ac000030321740882a1b40a800003558fa5db3ea7b4e231cba403202c2e9f86d0da6860112020e157041d440301582a054001f582b056001f289f0820000185d01606408901a18f9df4e5d735024fc3686d203d3002a, 0xcbae682eb686d270b516d10b200015a000320a928aac7d2ed9f53da7118e5d26837ce2202365f380aac1c041000d9dadb5cc540e00002a558fa5db3ea7b4e231cba40338e0159c005600340eb9b9baed83aded85804b9ebf, 0x7d22b00c9943088144d2af13e001f5dab1340000182a0f8b7b508190bbb8077edd5886104c0000ba184956dd12e00128ea1c0980d6f5c66421f9945f9c9cc904b000650d5590e4e0fc00001aac7d2ed9f53da7118e5d23e7, 0x7d3024561f86d0da44c6dc19fade9b1de55f43c4d2df26346c4c0000061746d0980541f16f00b5dda8741bb67ce2202365f7d22b00c9f86d121c5b09fdbbabd579de1344c4b5e961300000187c5bda8741bb67ce2202365f, 0x6aad6f54eebc9d9071fb59684a187e0006aac843f64ebf8d647c00008216415a000320a928e8312c262e35d013e209adb55b8419b530960016eefcb1113e0000182a0f825d6f00b0babb82c8194a3a8741bb67ce2202365f, 0xfac84108000ddde890420f09084000778c2883800796848820002044134ef166223f0002ac7d2ed9f53da7118e5d2683d36209ad8f81f8cd6f734c20441197dea0d47dd94c490d4002fddbd628410005aebcac5081000, 0x9ba41082000dd6c844c00012c1040585d5dc16415a000320a928ea17a1a0ddb3e711011b2fbe9558fa9ed388c72389b81f813171ae806a1f80c3651fc6b8b3d4ddbec57aa523645c82d3724b1c211710d0b42aaf8fd9c896, 0x20978f9033769b7ac42800d3e4108200002c4108200042cc78f88668804100069f4282580002b40006415251d42f400585d3f0bb820896c0980d6f5c6642261946a9c8593b22e4120841d9235f848d982080079841c83800, 0x33290104001baf20b5f6aa3f01835cc56d37203236cc26310098000d45aab6166f78d925ee694d7f20898000f2d01896000ab1f4bb67d4f69c463974806741e04c077e9908981f0ca354e4fc8593ae2e4163825842b24, 0x7a002ee8085130b3c180fc104d5435066b84164006830cda9833000055a85e80194a20ad00085082ab1f53da7ae175b43693a1aa775e45c82259af898c9d8fcecb59434d76fe649650a8c83cfa41ce9882098000f7082104, 0x558fa5db3ea7b4e231cba40b27001c344c9241dafe4512c1042eb686d21a9d310407000001ea10325ad6f89a850abc35000006066e3041055a842eb686d202d9084466b35463e471345ac330000337182c82b4000a928ea1, 0x560002eb686d20ab50841056b783e03855f4af6eb6505400001819134904b58380000ad0001905494750aac7d2ed9f53da7118e5d25c60b2700330381f18aafcb59649938158000cc066e36eb055a85e86a9c8294415a00, 0x1e6103c92fd6f4f15754ab342a859e7381229c20ea91d791576a08a3923c2c8e3c92104003bc5f416400003d422cc6384108200329041082001c8b6e0820001a6a1054175b482b1428706a8790560002eb686d34af6eb65, 0x541042ee62de9b95bfddc46f94d33bde6d0da69b6d3432047780c1bdc9ac33000054f782eb686d2468208970f01cce15360820000180b0ba0ad7702a1b9a85e8237ca6efdbebde71ce78fc3686d26d8458a10f0870399c2, 0xa574d9771c290e24c5b52a12c000018410bb98b7a6e50cc2701537f7bcda1b480fbb88df29a6729a86435011de0216f70850003053588500000c15237ca6efdbeb8e73c02c2e9f86d037080c87a34296c8cd63bc1a800003, 0x63ad8d410980008df29a1b71d782efa82156d8cb209600198b7a6e5de17b8428850009ae6088500000c150410bb98b7a6e56fe8df29bbf6fada1b480b0cc27042edd32829695e8b0240444b066000065ef03402b065b49f8, 0xe416b1a08ab6b8cfb1c604bd81dc10329bf91e18822bc1026000662dcad281537f7bc175b436901f7711be534cf8e8059f8bbec76dce48c93c81a0b5cc701dc105fc8f04a74606d8662ac00237ca686dc72b76348db24164, 0xbc41b46a8000060a86e05d6d36f6e20ab4be31dd6bcd2f22ac003c26d831c000d2a922ac00003054f782eb686d2107316f4dca03c059f8bb8199c08854c804480c876ffb4c19237ca699f1d34a6be262efb1db7392324dbb, 0x1076ba19b3e0da07e41a9c456f6b0b23220e00015237ca699def63a016174fc347c70355ae083b5d0fa19b3e40c1b40f8f89068c915e16208001c7ba91f000015237ca699c100777bd8e80585d3f0da2fe478621a3115c33, 0x7022153201120321c4b18e14ae79c751a6ffb4c1918846f94d0de3a82c262f70ab20841f1c601224c41c99622cc67934c8349207c84402b5c20db5104001b27811080000a9bfbde0bada1b480f46f94d33e3a0167e06ab5c, 0x2200000182a46f94d33ddc7bc865cf38e0bada1b480f0167e13201120321e8d21bc756f6d7347224cc5c9b8b2c56b4d98ad6de2374edc253cd4d2f4f2bb031d8110e00000c150410ccf782eb686d398b7a6e501e02cfc5dc, 0xcce044282a6fe0476990471cf79b436901e02cfc26420321d1b89648437c5910e6b794d33a1914ae7a8d03277edf71d4839e4778881620bef68896f650e262f712c00000c15237ca686dc705d6d19b8b22696c692488cea, 0x2f443800003054e38333de0bada1b4841cc5bd37280f0167e2ee38110a9900890190e8dc8209648437c5937fda6370c465377edf71d10e6b64b14e2a17b49a71d910492d8cef0e8223694820000061042ee62de9b94c45dc, 0x77edf42eb691c3adcef06600000c153de016174fc3686d2106ee662de9b94c400f6fe199c083210a045320dc203b4e438a512c4131c63221c742ec8e43642121109820f7b8208000060a91be5377edf42eb686d297026bad, 0x3f0da1b4ef4dca620b4dc6de17b9a564590e1aa8d18e12d1c18c648c931e58c9c6d0e6f8e81e1e00410aa107000f2c9f90400000c15237ca6efdbebde0bada1b4b8129a60f459941300001502b0f0184158000543711be53, 0xc150dc7bc198e102b20fb92ee0980ba02c8084146f94ddfb7d436e39cf1f86d0cb2f70e76803ef22b93716c60d996615b921348e8698d0d24da59d477887000054371ef0663840aeee0980ba02c8084177edf5c739e, 0x46f94d33bde3f0da1b48663840aeee09820fb9175af121cbd4962190d4990702aeb228af404fb1cefec0f90700000c152f146f94d33bde71c02c2e9f86d37417aa1948437c590e77f71f00f92c0001042e80b65843ad810e, 0x7d8041aee6e152a90573a5726d8f381223902a400003054370838730577704c05d01640420b686d37f6e35d0c08dfcc412d63cc50185d1c0db9175b5525975e6bcd517a9157312c0002ed6a12d00000c2e80b2020a86e041, 0x258002f65ae62441c00041054e39cf63a016174fc0dc20241c3982bbb82609632cb617b873b7f07ed028d6e5c8b1c3723185e23ef24649866589a63439817e6f68a962185415800d922a4548007c45f11abca6ecf190c3d5, 0x71d8e80585d3f01cc3c08f6596c2f737f07ed0372830c8ad7f722eb630bc724649866d323cb4363d7e6dc39b20ed24960e7d2760c85e338e0589708a9c064b400041054e39cf63a016174fc51a1f71c0b14c01537b70ab10, 0x263b92f06e55c0270a35f72b75963f153433248988000060a9013bf6fa8df299940163582e9f865824f19ab6bdcd01afe450836c015b9ec74bc58c2e17df92324ded9051e5a1e0240980c838a9218588988000060ac2082a, 0x7933a96e8ae0002346408826c0001503414ae79c751a46f94d33bde0bada1b4de0bbea084b363a562f10c93400000c2085d016cb2d803425a0ac15237ca699ddfb7d436f78fc3686d224c6b0b6c671c15b19440552b399c2, 0xbada1b4a421be4d9b19b527e591c9bda1f6a3f7294327e002b353345450c000030543811be5377edf4ef034436e7b1d05d6d0d8cda964726f687da8fdcb2b05713f000348570ae000609bbb967c45f16aa9c7b59b9190ae]
private def sub_c_0_7 : List Nat := [0xc9682b0820a9dfb7d71ce780585d3f0da41a32cb617b9a06456be4c473d1a14b1c17716e268bc58c648c92d323cb436337e6de5c3b70bcc9fc1691951e4124d40990483b3a2620009a0340548df29a1b7bce39cf63a, 0x731025dd8a014f9b91919429637d348c2ac0ae0968000060ac2082a46f94ddfb7d436f79cf05d6d0da496931bfa046e86040f070807eb755c0c0ef0aa1f8e6204bbb14029f3723232852c6fa691855815c12d001948500a0, 0xca6175b41316b820474c9d13f3aafd1ac2620000182a46f94d0d85d6d03f2deca0bf4d205715b262000db09712e0000182b0820a91be5377edf50dbde73c175b436925b772f08344a21e30207338403f5baae060778550fc, 0x820a91be534ceefdbea1b7bce39cf05d6d0da40582b25a25eee08f702534c1b2c328bac52f0fb61b94c4409776dfc170a7cdcf14b25361be9a5b189c4923a192931bc01cade20794056e7502b00000c15269492e4dbfa37, 0x1a82a4000030548df29a1b08217405b2cb60bacc402edcadfddfb7d3297b9a0645bb8e38fc368bc081dcfb18bf2eef24649cdc59054a696c7855248e83773ab071deb4abba383813d9636e388f000d19a8318b7c1c800003, 0x8217405b2cb6177015237ca6efdbea1b7bcda1b49945d7b94c400f6fe0b8478a94c6eec2008f00000c158410548df29bbf6fa86def38e016174fc368cdcf14b22254d2d8c4fa491d1856751deb4abba3814d3d87528dc90, 0x1a91c073db077edf570615bee2a772dd163c2a4000030162d815237ca7529ef05d6d2da0c1bbf6fa86dc763a6fe51b3989c152f6b371644d2d8d248e821368c54800054f782eb686d203d1be534cea3cacca48fc9b054800, 0x11e4044c0e711e0000185d016cb2f73406bf91420db0bb80ac153de3f0da1b488f30760f49c70c662a6f05b85e2c6170befc9120a3cb43c55809ae39b20ecc4478000060a82e80b65810447d833f0f79b4b68bb860f49e33, 0x73c175b4dfd0237197a988dc83ed213931be6d488936b856edaa8a900000eee0410548df29a677bc02c2e9f86d223efe811b8c4044c1881cfb9175af15eafed0c81f8f823c005dc08202c2e9f86596c2f7340c8a1cb2434c, 0xbf36e09610e27f05a4162a6b8e6c83b31056000018a90ba02d965ee68177020db0c8a1cb243436997e72482a11ee79c751a7bcda5b40a53067e2382ee268bc439b7f07f0cf7292c2580000182a11e296ee02b0828ddef38e, 0x77edf5ef05d6d0da42082bd420d04b8780e670807eb70ccab8ef0aa73102450184438b104882b00000c15841054f79c739e016174fc3686d377047d1a14a60c54b2cb617ba383405dd915af9340e4bc7246496991e5a1b19, 0x6d135ac89de11e00073bfb03e1c80002b0548df29bbf6fa86def38e73c02c2e9f86d0da7508347a025d6f561b8c1e19087338403f54eb7a78abb229de154240dc208ce7025ddc8f2c8485b1e48c92488208000060a91be53, 0x7266dcda9360d40000182a46ef7820ddcb7f718c46e40bada575af548437f29a67432bc408866384260059011b8e39cf1f855c8ae7d872a343ec47b931646d44b936152002dfdc6ba05d48889700000c15237ca6efdbe85d, 0xbb8f792108d1be2caebdd86c041c000030820441505d6d297063bad2f231c0005d08299005988279190548000060a9ef041022198e15dc1301740590146ee39cf1f86d36fee3188dc8bad7aa421be2a5a8a6490e1a87d8b2, 0x14a371cf38ea3423c1918ebb826015e534ceefdbea1bc74da0933932c46ccb336f4d2924838ab0ca12414360baf3cd898f95b73b5a3dbc09cc0ed70c2e2c8b02480045e0a0afc1805000015237ca6e3893393366dbc20896, 0x90607c060000060a8208a5022371cf38ea3423c356620cc8df29a1b7bc175b48a918e742ec8e4364eb5330df0922c9b1dd82c8d811b5d756e124000030548dc208110cc1ab310a918f764723de3a0175b49b275a9986ff00, 0x27599309201bee4cb11b336adbc740c813d696e8b134eb78e7da7e018000018410d5988153de022198e15dc130174059011b80ad1be534cee39cf1f86d14685288f064acc24aaedca032e9a2b9c604c3c880b3d0cc70462, 0x8267f7283b55cf7ae98134c237edf80c0220af29b8e73c3009062c7266ccdab6f13c446e8df962612400003083770088980ba02c8082a1b80ad1be534ceefdbebde71ce7b1d1f86d0198e106acc403243a641c0abae9a2b, 0x4ce86dc739ec741c80f81da343ee38625726588b74c05126ccb31b5004dbd348c811ab284bcd416400800003018ab81e8730ba02c208112020a91be534cef78fc369dca67c1da2b09318a41c0203e124000030548dc2eb69, 0xbb80444c05d01640415237ca699def39ec747e1b4849cc5b9175dbf5ea865210029f71f07db932c46ccdaa326de236e880200000c152377bc106ee049dc8175b4e625d6bd5210df022260062ae07a02cfc0735e30cc80e53, 0x67ecb6d76166b4008000030041041500c6ff6ff310a90ba02c089013f01ceee0984c921cc702b46f94d33a1b7bd8e9b4a5b0768ac63a2ac7c742ecbda53c390d966e75a9a5330df5b16f6d7720e2cc4c2480000603039841, 0x22000153de0bada1b480f016009961f81b8404b4c9401800001841bb80ac15237ca686dc739ec7402c2e9f80224044c00c0e6009bfa64b7f21e30662a3429424c8303ea1e013da07a59145629c7cd8d412f139216182c8b, 0x3bc2d84982b09216182b499056f49c35a0cd8f81e86a000106ee02ac740c40c06864419800003004fdc11041bb80a91be534ceefdbebde8d326cca017432ff695381092000153de0bada1b480f016009961f81c05a6a72ee, 0x8d326cca21911e23c0000305486d1be532a79b934a492c8d8db7841bb8f79c739e016174fc3686d346852a8211e60d7888d8673500f0b212e2a40038587a25c000d2a8823c0002a46f94ddfb7d0ba02c0132c3f12506b54e, 0xa9c779fb822904c1447849a34295410a962c865374aedbaacc558001a55f8548000060082e80b3f0cb24a1010548df29bbf6fa35aa71de7ee08ad735ac3886cb236371c4245b093c7cdbc20ddc4cef78a9be34c49846f8a9, 0xbada5b40a53062aed73c572603c0102b0167e36ec165660888357535a9bb5bcfb13823c478000076b9ad63e0548df29a1b2c8d8f373de0bada1b480f01600996041bb80ad33bbf6fae39cf63a3f02f81ec9420224c6b0b6, 0x8377015237ca686cb236371ca0978bde0bada5b40a5306e7a8d0ab016009965ae6b587007a6777edf4fc43311e865214fb9e437ca981e3bc31c4b8b211e0026b4d357e31c0000308377015237ca686cb236371ca0978bde, 0x6596b9ad61cc7c0a91be53436591b1b6f7bcda1b480f08377015a6771ce78fc51a14aa08c1af111e2018290669305ae2219484235aa1c59f73c86fdd7cec54d449be6055aa0fcf31640780e28520e23c0038587e41c00003, 0x7bcda1b4bf782c1610c88d6d508ededc4cecd680ae3ec18acc1ed759c653c530000339bb1db6371cdbc5465377edf474269492f15c9a500680560c8a65a75ae6b9b12bef3728179642d86cce135320540000315617405802, 0xa9c16219c8246f94ddfb7d3bc24dc75bdb88d69abe3ec38390cdb3a7c78c530a5c0dc37c5409705e2ca6b0a8000792a08a800000c158410548df29a1b2c8d8dc728262d7717898e14ae7a8d3bf6fa779b785d01600996267, 0x6d203c058026587e008c941ad5380666e4d29251be53436591b1bc5726106ee02b71d8e8350a550423d78b1614c08a41305150d23012994f5362572b30d40000182a7bc175b4b68083770529830167e0078026580464a0d6, 0xa34294c72825e2c584785860b82e4127a82d2910c8d4124056972b302a00001841bb80a91be53436591b1b8e504bc5ef05d6d2da05298373d468058026580ad339f886731989a75bc73c14481dc4a23c00003054f782eb68, 0x8377015a37ca699ddfb7d3f003008c941263585b54e3bc1a97ee766916f6e201509326c2c01760a4e24101500000c0105d016cb17ee760548df29bbf6fa7e24a0d6a9c7785b093436591b1b6f08377015a677bce39cf369, 0x658e389e84920cd2060938b7b710a591109c1a800003004106ee02a46f94d33bde0bada48304902e8660b04900000c1500220cf782eb696d0106ee18301f8e8efc7e5e2271f7ed3092000153c57bc175b436901e02c0132c, 0x14c2980017f3059e9df18bcc245eed0a600000c150156fef15ef05d6d0da40784146f94ddfb7d73c02cfc06a8ec3804e169da7add77012a1e65049117bb23903500024f98449000054055bfa37ca686cb236378a17405802, 0x82c8640a8000060ab372694928df29a1b2c8174058026580af1d3686b96f5a4349c05c713d4239b008959cae0d40000182a02adfde28020837711be5377edf42eb690d40c40c0680ccac47009cac1b4f5b99414c198006c9, 0x1500005dddd1500000182a7bc175b4b68083771dda37ca698c201830058e9ed28f0167e2b350f5dc1a800003306198000030ba02c0132c0837701582a46f94d33a1b7bce39b49646c6055bf86614aa0978b160d44f4830c1, 0xaeac58a7a77c28484000039c6438000039ac41c0000331a39800003054055dd84146f94d318400bef782eb686d203ddfb7d6fe1a8ef4d60642a05586a001b24730ab00000c1537f7761051be534c61031d85f0042a0836f6, 0x2172b30e2d60d40006958f27e00001cd9262000010410560ab1d05d6d00c95989662d2b9a4c822584b400003dec4b00004105602c2e9f84dc9de787075066f9814f32440002e80251e1041582a46f94d0db6820eacc4b10e, 0xcc8df29bbf6fa778858422420000184208400001d4a216000153de0bada5b4041bb8055dda37ca698c200660058e9ed28f73d2a06fa3649217cb137801e02d9638e3f14683500c023c18730d616d5389092225a4c49fb48, 0x95a20c197077fa45c0a80000645c8b80008377015237ca699def05d6d15ab6ea1928c0001500b0ba7e1bf8bee0c50c0002a7bc175b4b68083770330422444b45f12d00000ca312d00000e349220000a9ef05d6d2da020ddc, 0x46f94ddfb7d3bcf782eb696d0106ee066016009965b06fe03c159f851f2b6b37075dc69a879d84041a80002a7bc175b436901e02c0132c08377015a37ca78e8fc0154c6eeded04051e1983512125a50c24d661b8bbaa7146, 0xcc02c0132cb60dfc07a37ca699cfc0e72039cca309c02f1f8aa000006fbca30000558e80a8410ba02c0132cb60620353da78a8df29bbf6fa779ef3696d17703337f01e7e0a3566062bba87a021ce12739c7613850c0002a, 0x7b4554b236f6c650c4695400000e119430000a9ef05d6d2da020ddc0cc02c0132c02b6c0c400f46f94d33bbf6fa86dc739ec74778353da2c8d8ca18222a9469414f25e2864aa86a00000e0b1550000a9ef05d6d2da020ddc, 0xc4acc561f1e0d83d14a86a0001a896841bb80a82e80b004cb00adb06feda0838312a8f79b48663f0e79c751a8e0bb91be534cf8e8ab1551068663c0a86939b9ca0a800000e1095600000815237ca686f1d05d6d2a3e4e822, 0x64a37db18a8190260000039d42a00002a0ba02c0132c02b6c1bfbde6d0da407841bb80ad1be534ce86dc739e3f01983512dd6e41e8d0961380c6382ee1ad20caa566151208836cb0b0d7055b488676ba1f05f2cc07456bc5, 0x7bc175b436901e02c0132c0837711be5377edf50d815b60621bf86a3280b84c1de9e5581c08150000a91be534360542085d016009965b03101a8170a56fef79b436901f771c739ed6e2723f098e1f26e04bbb93a29de2964, 0x3feefdbe9de328f782eb686d203c05802659771cf1f870253787d91a5875385c095dc04915c0214f6363b82e1bef5b12e1659488c548980000a8208a577edf51be53328f782eb686d203c059f8a1ebb86b16990e1a80002a, 0x7bc175b436901e02c0132c083770fc1de0d4e04a69d4e162624a37f13000020ddc0548df29bbf6fa77835381328f782eb686d203c058026587e04c591a9cbb84c0000558e80a9597b48c82098846f94d0d9646df9b934a67, 0xcdcf14618e95e2d25feb050b030c0005d0160099602a46f94d33a1bc74a3e4e8227b4bf4aba9e0498f8af000006fdcab8000162d86b093083770153de7025369512d00010415237ca698ddd840190000153bf6fa8df29994, 0x328055ef05d6d0da40780b004cb0159f86fe2fad800c1cc24c6b0b6a9c4b4af0c3064ff42c3056932089c032000320153bf6fa8df2999408377133bdea5430d0c8c30000a8208a577edf51be5332800aee02b73d8e82eb68, 0x4922611be534365901905d6d0055b7b69d6e8b05434808377133bbf6fa65052e761d205ededc429613888138904271ef00f016cb01586a7fa57c2c5b060a1a80063a7fb1db464782be000150c878a260208a577edf51be53, 0x2f1d24fb4909c0000a82a7bc175b436901e00820ddc46f94d33bbf6fa86c059f83282944c0c8cdcf14b22696de924196b7458270546766916f6e20e943252c271100d4e0496d2b1cc048c402e0640000102a190f1737269, 0x690aab65a19bcc555880d5bf01380002a77edf5c7237ca686f1d29c7b4591b18e8cdc9a524a326fe175b4098b4a778570000062b84c000006dec35000054f782eb696d0106ee06601600996237ca699cfc58390eff638101, 0x46f94d33bdec74175b4a9c7b48c843b481836f40ba196b855582c820d4000153de0bada5b4041bb80c83301501e02c0132c46f94d33a1b71ce7b1d1f8b61a31bfa9c7b59b9e29646c613a8d2828e0bc5774330d5301158ae, 0x9048ad15305c7cf682c29e11e23c0000397c3a40005d0160099602a46f94d33a1b7bd8970c953456f8c6a800004106ee02b0548df29a677bd8e82eb686d205d0ca6edba5544b2b3904c5a570c80000c80a8020837701582a, 0x4cb0fc0d6a9c42dc721b2c8d8d4136fbb81980aa6777edf447c330498f94f05711a90ad60df2122c88808f000e161a9100000a91be530d4030193de0bada1b480f016009961f8a9c42ddfb7d3bc05415a674378e8aa8e9, 0x6588df29a6777edf50db8e73d8e8fc04e0d40324a0931ad538ef10ba34638644f01aa074a93e3454f68b236f6c6a0915e6e458bc619c154858f93488f0b037c838065b0018000410548df2986a0180c9ef05d6d0da40780b, 0xca3e4ebdacdc59134b634923a00637f1302b9191de2b6bbadddf9a1fb050148716c426d18060000a9ef05d6d0da40780b004cb11be5377edf4fc00c9285786b1dea9c0300002a7bc175b4b680837701906602a03c05802, 0xcdb917880f3f039f3989c7fa20f460490180002e80b004cb020ddc054f79c739e3f0da1b48320cc0187009c2d22f808e735dc1a873c70a340180002a7bc175b4b680837701906602a03c01237ca6efdbea1b71d8e8059f8, 0x1ef914191e5018000940cc92a0c80002a0bada1b480b08201b310026587e1ef5dc5d6199cf38ea351c1771691adb900782be3c3d2b0c8e25e6e00881500000e5b0110000a82e80b004cb020806cc56c1bfbde6d2da2ee2eb, 0xbb8bac3339e71c03090d1a8e03580aee45e36c007858867302f6b506303df228323ca1240002a0ba02c0132c08201b315b06fef79b4b68bb8bac336e45e203dc739e3f00328d1548e0bb86b566d190ce60015bdb799a8318, 0x71ce7b1d1f86d0da407806cc5b9175db05e2199bf80c3bc38090907a343ec0ac70726e2cb116e1ac6ccb30ad6de9a424de6bf9302414022aba3046a4290707c6fa895716e003000016104036620ba009961f8054f79b4b68, 0x92001c2c430920000582a73ce3a8d05d004cb0fc3de6d2da020ddc14a198030e0929b97314702ddb911be5377edf4ef71e1e923a3712f02a000153de0bada4399c2d6e0300005d01600996041bb80a91be5377edf50dbde, 0x543800585d3f000996494c74104036e5dc8e787d962c788ca41e3d46f94dc99b36dee2c568a5bb8bc4aa38ea34f79b4b680cd98a3816e77edf4ef02b43781ef35fcac3302414022aa0fc2b88daea43a0f81a29e4bd44849, 0x46f94ddfb7d3bc030700060ba02c0132c083771ef1f86d0da64a015dcb21d7586602a000153de0bada5b4041bb82943339e71d46870006016009961f8929b97316e48e0bc40a8490b10ce605ed6a0c607be450647940a800, 0x2023800318ecc4138110c89057731d3680621a23586a00000c2704e001b278284e00002c0a8b61ac24c2e9010548df29bbf6fa778060e000c00996041bb87e0859945d64b6386e5ba6e7009c7e0b0579fe8c30621240002a, 0x181aa1981d11e86f1295316c24d575dc7bcda083edd5a490057532972be0bc0c315c000938c31860032364935c30c0065759c2b80005d01600996645c3cd0047800054104248a50160546b05d004cb0fc39e71d46896c70, 0x9e01aa1981dc4a54df188f15c3552d532972484bc0c302a0011c921242003621772420032bab41aa0000a82a73ce3824d1a25a02c6b05d3f0104528026591c0808e000c63b3104e04432278237ca699ee98130b0efdbe9de, 0x46f94ddfb7d7bce78fc3686d2e04a6866e1e65175c0925a16b7292b9281240000655c17405802658106ee02a46f94d33bbf6fa86def38e73c7e0ef0e0018054808931ac2d824d1a14a63896c70cc5b96e984e0260882c0c8, 0x54f78fc04e0d51c0399c24059cc7384e0000ac030410120359085d37c054058026580a8fc54ea1fb950166291a39f4786a0000ac030410120359085d37c0a9b4369016bb9792561bc1380001500c17405802658106ee02a, 0xc10404aae0560a80585d3f013b315d333e04c060806961ab246492dd322f6cc086619220c2925e0240000655c106ee02b05402c2e9f87020c427662ba667c0980c100d2c35433c91926604c8bda2b8000150ba02c0132c, 0x19539772aeba604c40049bb88df29a677bcda4b82195a53c81122b09c198000038381380002c21a0b00001500c17405802658106ee02a46f94ddfb7d7bce78fc3686d22b80494d0cdc3cca2eb8124b42d6e525725004800, 0x55c202d85dc4ceefdbebde6d2198ca202dba8643504e13cbf73b34893e1980002a46f94d33841bb8f782ebbf6fa6536ea1909200815e3a0167e1b40229051d235c3362d302f686a00002c2e84100db940a8026587e01519f, 0x6975397716e1ad1d419120058e4dc596215a19818c339817b58b32be51782efa8237c9593a47f7fd1f00e01c0000a91be5300c106e981373c1740580265867f728153f0032a70d62dd1d490393366dbdc58ad43659b1d162, 0x106ee02adc8bc42e80b004cb3315b05d61240aa37ca699def1f86d220c1fe8c20c5550ccf29f6808391462021a80005d01279401340092054032ae016cb020ddc0560a90db8e73d8e8fc3686d3b96e999fb6004c06080, 0x86600996662b6001957237ca699dfe8ae1873ecad31b1900002e80b004cb015237ca699d0d81d2a789461800012174058026587e1a01e50541040e2ebcc560e12121093a4eee3de9241c9200ae000f083907200194a66872, 0xc17405802658107315b0061b915702b054e39cf18e1f6189c9b8bc798f6fe0ad0d8cac7a11e1aa354000168223540004902a019570410548df29a6771ce786451a31d3c8ad0c8000106ee02a039b9178849016174fc06a, 0x1aa00020ddc055b9178aeb02a0191bbde71c175b4369a6705d210df180ae2e90d5000106ee02a039b9178849016174fc06a86600996662b60bac0a80655c8df29a677bcda4642192ab2086abfdb062b861cf62b4c6c64000, 0xd26025a01e58484840a80655c8df29a677bc8ad2d4f60e4544390000820733100b0ba009960490547e238202d26baf71809680796121215f0054032ae46f94d33a1b7bd9b8b22696ded8c6a89e45696ae8cf60e4c78a9db8, 0xe4e130fb1aa0002e80b004cb02081ccc56c0152eb012795a004902a0191bb8e73d8e8fc3686d31c2122025f1b8c6aa36950f686f872a66378605d1ba4c7839000176b5c6f0000820733100b0ba009960490547e238202, 0x1600996041cc56c0185dc055b9178aeb09205557237ca699def38e73d8e977583a343ec6acf22c46cd15a3282e340680001763406800072c5fcc166ccb39e8683c177cf75f13796ded8f3708d7a9096dda19d199dabf8d0, 0x3998ad8030bb9b918c02a5e2bac049e568012415a37ca699def39ec747e1b4c330e45b86b583980340190fb1ab7b50ca6f716588d986c6563d15371e1d3230868ad6df7954aa2313da770f8f5012001c7d0b21a0000305d, 0xcc4024399c20182ab3998e1ce02400041bb80a80e6e45e21740580265998ad82eb0920191be534cef79c71f86d01aa198c8013b7483a194843406fc70405b8c570c018774a7db1eba28c86f2360120000305d01600996041, 0x2a01805b2c08377015237ca699ddfb7d4367e0cfe62dc8bac355835e30ce3842403ab8a7b5d22b60ac0004902a0182e80b004cb02082a7bc7e0399c20199cccf8e7cc40700004902a0195705d01600996041054f78fc01c, 0x6091f086a700380000e00900417722b40c947944784902a01805b2c08377015237ca699ddfb7d4378e8fc662dc8bac355835e30ce3842403ac10392e29ec436e92960d4001de2e30e40000e00900417722b40c9479447849, 0x6d143d770d62680c9788f71ec552e949e22b0cc0eb049064354b0020000240105dc8ad03251e511e1240a806016cb020ddc0548df29a67436e39cf63a3f00701586adcb74ea70132dc35a3a8320584588a866ba40c5fd81d, 0x160e63459de1c002e5998401800001c710160032f1b629b77004800702186ee0060000a82080655c070c70020182a8010000541040e0a573ce3a8d00900417722b40c947944784902a0195700b6597711be534ce86f1d1f8, 0x450234111430ba000013de384f20399cb4940aa0c83b619b94248000060ec1d80002a70839ed6c446f4eb855396104000027900733b82a05600001cba0540036498f038000768aa55c05400237ca6efdbea02791a84458ef, 0x540ee0c85d000639570aa14b771013c80e6bb82e866062174005910ccafc330009a7634b7066000008c72ae154296ee237ca699def1c2404f210de3a0e6bb8b716d2928667884957f4cd252267c6f6b72964cc4dbdb1d16, 0x15400076a37ca699def1c277edf5e421b71d8e83980f1d30655fa190774c47fa21c4af6944e6e2c89a5b1a491d168dada3218423c004f04323a6a124a0e400001ed30d4000c73de384809e407355c2a82ec70cc5b944da4a, 0x62c4383cd9ea602b84561225e30ef15e9410c6247d1c5f038f248ae0008df29a67c74f58a90367fe20f4601a21e30c0065706c0d8004b88360d81b000d922b8570007829a32c3be7baac11e53015c000018aa1540032be6a, 0x286d6c110c26fd98833000007b44570007bc70839bc80ba1a876e7314b7711be534ce80a38072cc423d2509ba62afc550ae10a32047800c663503c8c319000001ac41860004b2027bc70aa1073a6263aee3bf6faf21c72b3, 0xd423d7716e0cc92807c1957e0ed8618825c395790c2bb26c82e800007728610000048091be534cf771ef3c81da294e11494333c4398660621a9dfb7d436e3b1d3e3daeafc572267b59b8b22696ded8d24a281d02344c5a5, 0x97872d0cabf9e2899ed66e2c89a5b7b634928a07408d15050ee1515044831aad1439e394478000048df29bbf6fa779ef1c27901cc150b9832afc24b0c47e622ec9b225c3087288f00000c63866000009ef1c27901cc2e8ed, 0xb5c31c00237ca686f371644d2dbdb18d011a340002895956b2d735b1a00011be5377edf4ef267c4b6b5eb15206c15c880c700000870237ca6efdbe9de14b77133bde384809e421b71d8e839aee2dc3583347506223f3ba4a, 0x40417447c70cc5b951be5377edf4ef18e14b771ef1c279086f1d07357e2a818896566c5863c1797820f4648b21e669376259e054c6380006280a38237ca699d0dbde71c865214f01be2c8638d046c98d5bac9c776b145b5b, 0xb0c5a4590f3340930c8c70008082e88f8e1989ef1c27901cf7286a18e214640c70008082e88f8e08df29bbf6fa778c70a5bb899def1c20e631e5c0f59e005d0ca6e96705d59e8cae631c00237ca699d0d9522a78947a800, 0x4320ee780ff4423d712bda0cd9b8b228906225934b6f6c69092488d1bf3a20f8b26b607adeacdc706001c85d0008082e88f8e19891be5377edf4ef18e14b77133bde384f231d07318fbd1f18f59e005d0ca6e96705c4b2b3, 0x6305c7485b4158891be534cef207023f60416047e62ddf19b414bc76492d113a39e1c258282710a31c005b0d0ed44478000048df29a677bc709dfb7d404f210db8ec741ceee0a531c174ef08f8e198863a4a0543a60cabf, 0x67aadd1b088cdc59134b635953a07b0831011d71f11e1ec0011be53436add1b164cdce8f312677918e864332e136f5ca35b6b48a37a299c7cacd8b4e1bfc0908794e1ec002ee30504e21464000004f78e11371db77039a78, 0x73c3dad808f6a2718300b21bf2a044964c47891b7b631ee5bc7cdc29789307b00046f94ddfb7d7bccdcb7e5049d2f07b800018296ee03182e25874e2231c8df29a02436f79c739ecc5bbe336829782277ba4b1be2cad93a7, 0xac076c86800bb88dd0dbde71c259210df1656c945aca4d23dc000737bc7080605d26e16d050edc442950123771c9e04b0c71ed1c2a16621ffbbdd1e8274e224590df18e0000609614a3a42d937c448df29bbf6fa8090db8e, 0x8321db316ef8cda08e58367c6b01a8883190733848360008df29a670e6f78e100cbb831d0c85d26e16d050edc4463852a027911c2780ffcc45481b3e3dde72da8e8c1ee43455302832b0279e2f5083dc0039121a434004f2, 0x46c5908b000c4577121252b68454001370b6828768737bc708060a5bb88df29bbf6fa809c7036154259210df1656c8b79cb7c6d4447e62ddee9d652b74d28db3703600023ce308f0000089b85b414f78e10737901a876e22, 0xb644877a475c523834856039e0904341ec257c0320f2852ffc95836000f2c9812b000009cf6f76a273ce6690e12fd4138832420011b8df0b64dddfb7d404e3859116b6023da888f000e391b8df16594d0de6274e4d95bb63, 0x2c5771788a571d75a3d136b62625980a823ca79ad4ab11e0034133f0ba000010737bc7080618e14b7711be534ce809e438e73c177111370b63b43520a18e8647b83622a37c478aa8321db316ef8cda0a69b04deeb031c2c2, 0xc74d4441e8cd0f1e1811dd4503dc5435b22a000695891ee000065b20bbbbf72089c44638cd6620b64dddfb7d404e7b7b88f6a376f43af318e0011b8dfca686c0605dddfb91cf0fb72659934a497162b4d9bc8cc41da0ce3a, 0x4cef7a782198f505c41b5b22b7995334922a0011be534360302eeefdc8e787db932cc9a5c58ad3678e8b15dc5e39883b05b26f888c70a5404e399a0753342260f0df5716c8639158f423c9b109b6231c00269492dbde4419, 0x726e2cb1419366598568aa15c9a5248c7c478938d330514424541152de40a3d2421be23d5c08f0008df29a1b72659934a493662a1c58ad77edf5c7351130d6f43cabbcac0979ae923cacaedd9e204bbefd102000bc51be53, 0x8060a5bb88df29bbf6fa809e43de71cbb8b75160cd2e3310964940a87483b172908c40df25c2c872af2bb0308bd1020000d839bde38403052ddc46f94ddfb7d404f210db8e73d8e89b85b1da8282eeefcc5b907d876, 0x1f6e4cb3269492efdbeb8e7162b4741b36def2383a02cc54586e63a2c577178dc6b7e29533bde22a47a0b883bcd8687a07e24245400003590484006e4cc57712108d1bf638dbab823c001453399e19390cb5982ee2746115, 0xe0e454435d9b8c390d912d0d430892b937166ccb30ad6de9a474282492bc4983572396b89a33e10705d2108d1bf63aeb8b26c17608a80000695c9a00000579a458f42424c0002aeba6d480992d0000091be534360337239e, 0x4842360f4f31bf638cb19b1644402a6322480a6138290008df29a677bd8ea7821982e20f463892bc001ae5ae46f94f1d9b31dc2ae780181dc0007728c1dc00001aba2a8000060a5bb88df29bbf6fa809e421b7bce39cf1d0, 0x186380ac3c22acd6e339e0d482814dafbcc4c38f029000009e432c0d50f08ab3539fa409a0e5398032e366214b7711be534ceefdbea02436f79c70836b8552d733e1dcdbdb1a6324c3a14166e726bc53495e82e9240fa19, 0x364835ab88418439492d147262b5412f122a492fe3051e84848a800d929c8920000070888a8001a54447700006c23e1e3c86581cdef1c20186380a91566b71b31029dca0ef3ba4a2694c470029000f201b08f6581cdef1c2, 0x2be000665292be0000163a4744849856103443caf000006b409800066b0f1e432c46f94d33a1b7bd8ea98872494a1c1d9267b4d6ccb16469c1c80000375a498000020e6f78e100ccc4296ee202790e39cf1d0e0e4f2ec8e4, 0x6c64fcb217d3cc1640000262c3d38f1212ac000016621c04d372a0a39e8fed735cbb8166fe0310301a0921ea2ae164000021cb6b8398e0269b95ae20a47edcafe1242ada30af6146537b1a7a092bebfc2ce0e0b2001ee15f, 0x6ccb21e102052e782cdbfb8c6219ab3cdc83ef83e4e726e2daab396cc2b6d63241e2484148000040d839bde384030c701511ef219643c2040a59f8a5bb88df29bbf6fa8090db8e73d98ad70ee22acd5da8720b255941096, 0x60473ddaa29a5a1040000c558fa5db3ea7b4e231cba4d45b69f3e5d73470b70073d4222c670efda49e0631840160d8000036f40a4000737bc708065dc14a6380a82b0820a5c094d966030000020e6f78e100c31c05447bc8]
private def sub_c_0_8 : List Nat := [0xc4a94c772c12044544780024e61c8a800005771f52ac7b4e21ecbb6d3779960dfc5029ce78aee07d1c27fe62204000da69ec303b8002ac7d4f69db480192068a4568545a303908f000f9630872001431ba85900000905321, 0x558fa9ed388c72e936d0597b206464b2b22b207725df58289cc4728c71719fb0ee192000018ee1dc001f0e371dc00341bb67ce2202365f7d22b0ca073cbae68e12ac7d4f69c4639749b682c8df7b2389b853534224c47a22, 0x7b2389b80190e6a88da69e2049ceb5227c718a12c102000ab1f4bb67d4f69c4639749a0df388808c37c71370158067725e0bbe622d75bd30d7192c313bf5c5b5010200000b41bb67ce2202365f7d22b0ca5dc0e7975cd1c2, 0x3280a46f8e26e0960a42466e583035986260ffed686e0dc000013b67ce2200c8e2b7a522fde6257a4e6e32cf5dd0ee3814800000e759480007929f13f000ab1f4bb67d4f69c4639749a89f3e5d734708575dcd06220230df, 0x76cfa9ed388c72e93510c6db402c97819243a549a5dc0521cdf3e5d7347082cbd91f4a0047abf16c2b8649025824fd3986ec7089eb5481d1806898059000f96091300000086300b25e06490934d06ed9f388808d97df48ac, 0x76cfa9ed388c72e936d4091232deee0f0d45a0c44046cbe2b1329943c03eb720f322a4fcda69ec1416400002d06ed9f388808d97df48ac328ab1f53da7118e5d26a2db5975cd1c20321cc908410b7b582c841000009563e9, 0x7118e5d26da033a881b5dcd06f9c44046cbe2b039e5d73470a04a6532878063134119b80208b30b26203720a47473c20800004741f3be9cbae6a04819b8d98aec8e43b23a8e78a21894b437000018f9df4e5d73470839aac, 0x6c1a83ebd205410406000cae2e820800004031563e976cfa9ed388c72e93516dad06f9c44046cbf975cd1c28122b3700190e60a41b5dc118994ca1e018c4d020f07414d45813b539f4b514836000008062ac7d2ed9f53da, 0x820001b0b97cefa72eb9a8123e8713700fba0ddb08808d97c566e01180f34599408200001947078000010fad620f04ce6206d7241b0007983741b0000e6031563ea7cefa5db65d1f4389ed409734dc1c41c2c72e936d6a2, 0x820a77001976c03350eaa7a0944458ce1de4856f69585b7182caee6424a8c21b08e143f4280bdb8319570ebc782083f0728761ac390000061642c8007d6ccc2c8001c4dc1f3be9cbae6a048fa0fa0d86d0b908377067545, 0xaf746e931e0d600014be77d3975cd409054324358d3123544358000040672ebe7243a56a896b21c749ff86b9950ec3f06b0003292a0c900033c1ec021740009394c15c0000150c052066dfae4cc41486c50f36023c00002, 0x5a190910005083f87f00000a860290337183766276aba18111fa5a73d1487e00143014e8376cf9c44046cbefa604aac7d4f680caae26fb9577662dc86c102c70b8c2ba879a166b3c342f0701a07d7c0ba0d7b7201082, 0x40b1c287cf018c07e012760ff2100b53607a8b4784910164bc0b000004741db6837ce220230dfcbefa9563da710f64713707d3975cd0ac033a6d13e384b0150488163b22eb27816001a7ca00ba00005a2801600000c48891, 0xfc058003e9812f9f2eb9a0e57704650c0820a741bb611011b2f8acdc00303587e6a216f83aee02c6c0ef50f02c0000100cdc0104393e9812f9f2eb9abb823035eb2a180a5f52ac7b4e21ec9886a398b7205bdd62b9771b0, 0xb5c4858b36a12200003cbc11e0000187f0fe001f587f0fe003294ee0fe000010193ec1c4358000041ca860410320300b516a27988990718a66215cb0202c001f4c097cf975cd072bb823020ee0032030478160b3988c46e5, 0x3a016f83dd9c6c928721d939e3103f88f3bc6a44892f3a426a459999622d81b837000fa5db2ac7d4f69c46397ce2200c92f37074aa809a1a6c141f5bd6b755c1bc157e41901b8000062684d000005caa8d8cf23634d60dbd, 0xfaf7a8c90000080c859052fa9563da710f65f3be9cbae68c46e5d641ac1bcda39e8a74807f34c2443d417105a32614841dc89f1c03700092847891000008149880d636372eb203216741bb67ce2202365f7d3024560fa, 0x5e03246ea4a1d4742ec93c1c8764e78c42361fede9a907cc140b000005a0ddb3e711011b2fbe91586506ee360a40642cbea558f69c43d99b4cd4e7a29d201fd5707bba604ccb29d82b3d80f8ea001bbc2e8dd00000c648c9, 0x2c10414be77d3975cd409dc006406251b7eb92ee66219e148461321b0bc06e9a157f4d78209d55c0dc000020820a741bb67ce2202365f7d3975cd409159b800c8fa0181caee08c02c650688590780dc992e4bfa36067852, 0x370748ecd9b39e34c511210e46a56093f62c3a80000276a698390ea00000e5f872000008c406bdca0641e4dad2073c1f000004064c45c6a19a0ddb3e711011b2f8fad36742ec8e43b273c8ddbd288aaeebe326c00f000002, 0x6766647824302ee80aac2090920c0d8f0000009563ea7b4e234dcfc9fca04780000040582082957e0df41bb67ce2202365f7d3975cd409159b800c80cb1a338ca5dc311b946688cb8d4d532e7e4940f8751d0e0f767950e4, 0xb8c33414bea558f69c43d9cbae6a049d0e0f767950e425e6e0e91d954e73c510c49683c25888f4da664d48d3916484478000040a40ca4a34224c78121b3a34c780000043a4d481931171a865dc7d4ab1ed3887b238982c8b, 0x19c3bf46c91a1e7ac47800004fa6048ea19e0582082957e0df41bb67ce2202365fcbae68566e0032032ee188dca3344607e32823dda82f9686984888f0002447489100000b41bb67ce2202365f7d22b0c46e50fc6531a019, 0xdc0032ee188dca2335907e122650488000040dc20829d06ed9f388808d97df4e5d735024566e001823d770c4bb9430c408ca261acca08f0000082080cd4233877d133d6fce488c400000820be9813b80060ea19e23f5088b, 0x52fa604ee0018afc47e85123a84458ce1de3a8786dc19f2cc4780000402e4892f1e0000016a10324874aade0524a8c25160163636e52a19a9287500000731c6680011fa141b841053a0ddb3e711011b2fbe9cbae6a048ac, 0xecbb95fe92a54684358000040dc20e8376cf9c44046cbefa9563da710f65f4e5d735024566e003203047eaa26e16c3b07abb8623593b51181f8ca06b07d368e7a2996869a0b8e9105a32614841dc89f1c0370000dc0b041, 0x79003350eaa06822c778b00f1a2c9092a5bc0ddc624a8ef4aa1e04100000d7a837000008060fa1c4067703700820a40b0371a223835ea1d543bd5f9215bc1f9770c4a2da15f98f002c0034952a3421f80000203343331516, 0x21543c090070000080b3c80822950152a4941fa0c86bcc5a2d1be5377edf772af6b1a7780386600e0000b04114a809e43820d74a92507e06f064358000072c83f00002cf20208a5404e095fc3cd331dd2506b0000080b202, 0x8ea6837288b0000082086bcc4059013c8d16294060075dc5ba58a4a0fc22e0c9885c8428700070000080b3c80822943f419405a2cfb12ebb2394d90c2116000010410d79880b0a5c6c809e468b0194a92507e83201d720e0, 0x1db96c8b7f11c00001041cc405852a37ca6efdbea027900304588cdcabd8839dea1f6440708b0000080b00c5c95387008c00000820816404f20062ee2dc22c85591dca68045800004058208a546f94ddfb7d01877870107, 0x1040b6e56fe2c0000160822951be5377edf4ef0e020f1d5bfee51220000b007878f215f8410d798852e36405a2d1be5377edf4471de1c041c47b7fdca23c0000311e23c000bb5f223c00041cc405852a0279003287d4e, 0xbb8e040b237ca699d013de71c031575d30268ad30cf21bee8c595d1ba4d6835800004058208a546f94d33a02790f780668bc6c1af3100757f0f05b08b11ebb8b7091a2764458494e16ab8cf8c429208a5300700000e2e8c4, 0x62c1ac4e08b65823f0cb04bdac758c6455f03386888f000f08688d1000f72ac8d10003292c8ce0000080b041bb8e050100ca26370188a546f94d33bc8436f7b1d22b4f73c947c9d044e8ded1432c823c0000361e22c00041, 0x837700383170205852a02790032898dc5dd43c999bc3ad056a108fdca2c04e0d115e9c7094913a423c0000202cf780659b1a81e648cb519c344001b937184867000004106ee38102c808063c8a26bba879bc1b825a8c6f4, 0x73d8e8870b9832afc05dc61de35136a4a2aa0e7178281e7764721b21841c872925e0058a798650500002f1961e60000185e0bc001e105e0bc0000b04131d770b2e124e24ae6f8ef0009c4e96121d40009792bc2434400002, 0x1c08df29bbf6fa7780384131d771e43de018338688eacaa0a032811cee928058e61a82d9368280003811be5377edf4ef3c81730649a0650002c02098802c63868bde19c23c70237ca6efdbe9debb801c18b8114a99d013c8, 0x77edf4ef3c80187585b0e62040000b0d41c08df29bbf6fa7789a06579003077811caa9287326d16c3cc00237ca699de421b7bce3b1d090c2585309a1d652401b19643668d9ed24951e1ca573491de00001ce50e40000b08f, 0xc264550eb292003beb1b63040590d9e382c48d8892490e43bc0000202c3811be5377edf4ef3c873c0309a4916583507a0f32044544812b8ea398998f300024c6b52e2560011be5371d85309991200d8c8a80002c3811be53, 0xc243cc0001611e19420bc8de80a070237ca6efdbe9de00e25aee03114b8e8060f3cee404aa8efdb7238999bc82b1d43a81f6596fd8b48b7201600d4011e60000b3c8cee3711be534ce86def38e73d8e86a0f4a5e24309614, 0xf253dccd63044510000bb97a500000167900306a079db24c800002050058478e046f94ddfb7d3bc106ee007062295e400c15e9c648ed9c243733b9010f3584aac8e3b44ccde0850464c0000070837700b3c8de83cd38d61, 0x14a99de421b73d8e8066152892446a0f412051dcce015dcb71251552900e49202029f2b8a2000006b98a400008377003b8102c295013c8832cb042ca25dc5ba97c8c49451c0000202c10452a37ca6f210d8dc0399dc87155, 0x2aa492fe0836b82aededae87dc0456900c26510a61440000080b04131c8df29a67790031cc8dc5dc49248940bf824095d2e106520de40229d6680fcf4298000011301e62c01401611e3811be5377edf4ef04100e25aee031, 0x31001c4b26779086def38e73d8e8065c6732371774912ac500a224a5b824309614c264550e9009bed8e361647b45000000202ce78208f33117180389646f94ddfb7d11e77870028264e646e156019244985dc062e0452b8e, 0x92237080cf59e323937133379230a200002c8df29bbf6fa23cef0e00504c8980411e7b96ee007702295013c8280cb042947944bb8b70d6918928de3ae921c1c481400000080b237ca6efdbe88f3bc380141322603cc58041, 0x12d770188a573d8e8aa8e90445107a14722af6a569440000080b237ca686cb236f904089e441908263933b9e0183d077cb09089eca727a459820a38000045000b237ca6efdbe88f3bc3801413208377003b8114a809e400c, 0x12d77018bc8436e7b1d00c832438a26779223d08acad7b59b8b22694925320340393a20c545fc6b6d26de9440000080b04114a0301114790905f4614c0000591be5377edf4479de2603cc583c883243996140083b9470007, 0x2dc531ed151ac43d40fc33107a3087951000059dfb7d71c8df29a1b2c8d8c7466e4d29242098e4049e937372b393c2d733e1ea5440016e2671b0a8a6e9e0530000022804c0798b0083b941401611e3811be5377edf4ef007, 0xb0e584000160826391be534ce5393d5fe2be0000101646f94d0d9646de104c70a54cef21ef63a0185561be77107a320315644e8a0a727abfc5780038fa12558000160822598b0b0bb80c5c098e404f231d00c21cafe6f933, 0x21e0031d5fcbcc43c37e8c33d144b280002c86d48a37ca6591b1e6e62cefdbeb8e6b96f6d73312cb80995100bc97ad8034451c584b0800662059e2b93cdc106ee237ca686d995edbecc758c30168a64b2516151c594000d2, 0x21e57e423dfd188c89241784b2bd15b1329d820878000040580e0ef2be00020ddc00ee041881611e380140f3280258c4144b8cc58af237ca6efdbe9de2644c0582674378e806020c70a44af961bf9798879650dfa30de433, 0x8201c4b1401e6620a25c662db9414237ca6efdbe88f3bd770188a5c740308a90f0bef6855a9c4ee558558000040582080712c500799882897198b13005023c70237ca6efdbe9debb80c5c098e14a99d0dbdec74030b215e, 0x4c2c786fdd21802ac00041bb805938d61c2423c0000202c10403896bb80c452a37ca6efdbebc801823cef0e00503ccc46e52604c8a0144b8cc58a88ab9223733b9012aa4ba473022666f2ecc151c8a96fe5e60de0a000016, 0x6592897716e1ad44e460e04946f0aa8e991c51c798000040582098e1a21e51be5300e259cf0281f6e4cd9b6f7162b7315dc702295013c87bce38065c6a2c0dc6e2ee4951de1e335a5dc1c484911c166ea10be13cabae8e3c, 0x276371774a2a1ecb0de655b8d50867335e0e2424889c13cabb1e06221e0000100711e10414662bb8e040b237ca6809e40ab1e6cb09dca25dc3cc0000202c104c70d1c7401c4b39e0503ecb1662bb80c5c08a5404f20060ab, 0x14a0dd2510f1e623d1be5312ce787db93366dbdc58ad7bce38060e0a1f5089989c13d37d575d1c789858f0dfba43008a8000043cc0388f02c8df2984112ce78140fb7266cdb7b8b15b98aee38131cefdbea02790f78061de, 0x45608870484ca83bc7780000443c7980711e10414662bb8e040b0a5404f21ef00cb8d4581b8dc5dc92a5143c66bc1c8a9301e03386a26d22a0000100c9224c84826d260000010160820a3315dc00ee05013c8a2cbba5143c, 0x8a000010ef0820a3315dc00ee040b0a5404f22e351606e3717724a1872886a43c66a9b7838901e6000010410519880b00712d77018b8114a8df29a67404f21ef00c11e3cc87915832cb0875b0944dfc1faee55d05e1bd13, 0x187289960c300000820828cc577003b8102c8df29a027903cd960459444ed77045000008778410519880b00712d77018b8114a8df29a67404f21ef00c832cb0875b0944dfc1faee2dc3595741786f44c22a2b044380afc84, 0x15b98aee38114a809e432cb617ba513402dc35b22c8c6306f3244908f2d31a18f1bf230c000020820a3315dc00ee040b237ca6809e400c08a2bc750c3a264ec706d908a0000384515e3bc20828cc5771c0816404f206e2ee, 0x183828c4f2a1fa30142aedca0c0ad6e45e29087d8d51be588daa3226d744228001c0dfc4e67e0500000101608263aee20200ee04146621de114688c3a2c2ac6e0af57801c00016082638228d11de01c4b39e0503edc9b8b, 0xb7f719ed18866b9b8b228a4d2dbdb1a491d047861800004059e42ee1b8106ee3de00e534c7237ca6efdbea02019244670d101677a87e5515602c001d33a58485580002c8df29a67083771ef007432534c70a5404e39cf63a, 0x11430cde1d6a5c2bc5aee41796fee318808a0000b04171ca09b1ddfbc0295e44191782f0000b30837700b2377bce39cf2421e837f0a0b516a0000b237ca699c20ddc7bc01d0c94d77edf5013c8436e3b1d4709e10f196287, 0x3bcd726e00800000820845cc4059e42ee1b88df29a67bb8f7803a1929a6390121b019bd00414c1c13ca87a5b37931461a2b55c020002f65c83804e10adac7397750f1860000b3c85dc8df29a67083771ef007432114058d4, 0x40486dc739ec74a084b0bc6c7634b22f62c574eea12015e0005584108b9880b237ca699eee3de00e864a698e14aefdbea02436e3b1d00c1a8228578b316b84af02821783c9b1e142c86ccc82367b4924046e5160a7279322, 0x2cf21770dc46f94d33ddc7bc01d0c94d404030558080163827950f2666f0eb0af48437c5a88f5782140400002c3802098e46f94d33a02436f79c755eb1a2c05f0c04b6abb1ea2b10026e0d81f16a000010161c01051be53, 0x6229729a67c75a314e41e7b40746862516a000de1d6a5c2bc0004108b9880b3c85dc3711be534cf771ef0074325350138e0183827950f2666f0eb0af48437c5a8b211e1aee95311801ac000be1399f84780000410422e62, 0x80b38e46ef7820ddc00e259210df1640c729bbf6fa535013c85dc0300406b016350450afa1e77933a199e0117310dcc750f05b10216b3f53e3da1a16b71281d8044402b8b50001077281631c3d51bbdebb8259210df, 0x11a88c7458e1260000101646f94ddfb7d083771ef00729a809e42ee0180203580b1a822857d0f3bc99d0ccf008b9886e21b73d8e8188961e82d69712b442399ed1646ded8c46a23b58d6d195bdb5d3f5b508386f0cc0d8b5, 0x101ac058d41142be87cf016a24e972bf8782d87a8910100005a81646f94ddfb7d083771ef00729a809e42ee0180203580b1a822857d0f3bc99d0ccf008b9886e0a5436e3b1d093442399ed0b0cdc59083a696ded8d5fa49, 0x2c8ddef041bb801dc76534378e901267432534044f17909f1ed1646c6a09210df5e2032898e031cefdbeabf8782d87ac9412234059625b5a076011100ae02c0001646f94d33841bb8f7803a1929a639013c8018bb822e62, 0x14aefdbec1f5136b4880570d600001237ca699d0d81d0378940f27f300078000020837700b38e46f94d0de3a40499def007432534044f17909f1ed1646c6a0978b6f11a032898a577edf40f98986654ed69100ae11400002, 0x1600001041bb8059c7237ca686f1d2024cef7803a1929a02278bc84f8f68b2363504bc40604503d0cc358450000080b04131c1147addc71c8df29a1bc7480933bde00e864a68089e2f213e3da2c8d8d412f16de23406513, 0x50563978a7eb2650c3281b07f078328000040591be5377edf420ddc7bc01ca6a02018022899de4ce8667898e14af210db8ec7485e786624f8f6b371644d2dbdb1a4911a3a1412421be02c228b2b1ca293f0f5b26198328b0, 0x1763483586b0004a06606b0d6001c1bda7b6ab5e4ba55baedd1a3b81967a1c386b000008059d62660591be5377edf420ddc7bc01ca6a02018022899de4ce866788a579086dc763aabc1993e3dacdc59134b6f6c6924468e8, 0xb780821b9800ae2280000202ce3832a377bc106ee00712c9086f8b206202c99a02ca699d0c94d0113c452bbf6faf210de3a4f8f6835964716dbdb188d1d06240f41f4fca26ddd15b716b500e626b56b80f0003c81ac35800, 0xca699d0ccf1436591b1b6f11a194188a511450c11516cc570addb8e12c9086f8b201603289b5a6a774eec1fd60545005800004059c72377bc106ee00712c9086f8b206280b29a67432534044f101944ddfb7d43727548e38, 0xb5d712dddc26a824c0000203c059c706546ef7820ddc00e259210df1640c5016534ce864a68089e22950de6e2c8dbdb188d11450edddc20440828b638cc42a405dad6636f6e235401600001041010059015dc7bc01ca6a37, 0x2c86d01237ca699c20ddc7bc01d0c94d0113c5c706512c9086f8b273d8e8059621f698f1da36790f6947d1656e079dfb7d2fb5f449a2601944c700b525c6209e46416c0002081677edf581303bb02d4005adb78cf549b2e, 0x14ae39cf63acc43ee8b3932c59d8111b336a50c9b01e0000080b20246f94d33841bb8f7803a1929a02278bbf6faf210db8e73d8e83289648437c5901e0165891b2637b43ef1d97d51f4595bd7d1262dae9dd16b402c00002, 0x804016404106ee3de00e534065136b574c5ad14b5cefdbeb0601686d34b843cca78229ca3fd7643280002c8df29a67083771ef007432534064fb08a1140000202c8ddef041bb801d210df5e280b29a67432534044f1, 0x6ded8d3188db77c80452d80cc2280000202c8091be534ce106ee3de00e864a68089e2d6ade8655282d432800004106ee016bc0bc51be5377edf5ef00729a80806008a2677933a199e22950db9e2cca4c6ae380ae080c00b5, 0x1be80b29a67432534044f17918e83288acdc115ed28f08a0000100b010106ee0167bc01ca6a024362d550045395766ec35608a002de8b516a0000100b2dc0591be5377edf420ddc7bc01ca6a02018022899de14af2134e3b, 0x16f6d73310ca00001041bc007822dd202c8ddef5dc00e9086faf1016358b714d404030045131c194ddfb7d3bc99d0ccf179086dc763a659275478228eaf6a1b88327a59000b6326c0040000202c8ddef041bb801ef0242, 0x12e1606400b2dc381dfb7d3bdbd23148b0decfe100b500000820de003c116d6dbc0ca006e900b02d771ef00729a80806008a263811be5377edf4ef2674333c5e421b2c8a45b7b6311b6eee13546b77649a4645e487b3b88a, 0x5e207822dadb789fc00d160ca228b12366f098c2fe3b5264b01089716a2c34635b0cd2a55b8930020000101679010404202bb8f780394d0034591be534ce8667888a0bf7800f2f114a86c22dbc4c78ed4992c04003289821, 0x8eacb09a67707745b7a26707a8adfacc003f22e419ca3a17647235208a000008070837700b2377bce384b0b248437c0080000402c6b16e02c106ee3de00e5350100c01144c70237ca6efdbe9de4ce866788a579086f1d5e0, 0x6fa032899de0165b852bc8002198580d61c11d596045c520831f516de886d78a421bf0dc2c305916cb59f875c310816c1664d22280000202c8df29bbf6fa106ee3de00e5350100c01144cef00b2dc295e40010cc2c06b0e0, 0x2c8df29bbf6fa106ee3de00e5350100c01144cef00b2dc295e40010cc3587026743286dc763a1611d61e32c2699dc1d84555c229413a16c6fd4b20587b477d150010000080b20246f94d33841bb8f7803a1929a02278bbf, 0x1880820e62a316c02ea37ca686f7239e1f6e4cb32690ec1601ee3e00e37d6c5e562b7f2f333400e00000841cc40589bb7fb601750104f17db92ee3c87bce780624211210ef371acee3d07800700010400ee403c00400002, 0xac778d30600160780000301602c006c9e3602c00016c741077239e1f658aee2f1cc40049ba027bcdfc27808702534ba06301000001041cc4058009376ff6c10104fbb9b917887614a03003c3783c1c00400002c0049bb7f, 0x3a0000b0dc0038891be534ce075eb045aca074000030a2114000020839880401e02c80806513bb9b91788010ed88852bde86e08cded0f8661401180002cf200087683216c9b84114b7711be5377edf5013de70253745907, 0x1be8c8add96b762c9d55bc03a000010160839880401e4040311be5377edf4ef5131b80042d93709ed44d35dcdc8bc71118e14a99d0dbde71d8e8d2a5c05a02f4513a0467fc4181d82a6f51124ea1e1a7281605e637ed90b2, 0x2c80a8c01d46f94f7239e1f6e4cd9b6f7162b71d162bb8bc452e8c46408e1288d05a00020e620100780b237ca686f7239e1f6e4cb3269492efdbeb8e7162b4741b36df8e8b1001bb899d013de0187782781d43290846cf2, 0xbf97999a0450000042d816082295016870c1a281680002cf2000841cc41da0c8a50100748381e0b64df115dc46f94d33a027bd8e8065186a20b6792190c008d2e68a1063a65e1bd44543c348f618e08c00041cc40200f00c, 0x21d852a677bc03022a1911b3f64e8222861140000200216c9b8236040587001d0839880401e46f94d0dee473c3edc99664d2924d9bc80ed066ee2f114a03016b51b6010c2ee779092741114315055d8f058bacd6af2b15, 0x71c908468dfb622cad91090a0cc23ae8c4650942800008a0740401646f94d0d841dc8e787db932cc9a5249b3790007310768338e8b11371302a2eb29e0a000001041cc40200f01646f94f7239e1f6e4cd9b6f7162b6ee2f1, 0xcc41da0ce3a2c416c9b8a50180200f01d046381810450a00b5a8db08f410c2ea2ccee2a1985b1bc6c4878df11e00200004502c08c703c8002107310768322940401d20e8df29ee473c3edc99b36dee2c56e3a2c577178bde, 0x33588c0eb3046f94ddfb7dc485bc2abc88324dd0100c6fe2600f1dea1e08c0001646f94ddfb7d0100071104131c66b1216f0ab9889ba02b611c1bf81e03a0000b237ca686c20ee473c3edc99664d2924d9b6f7162b5e4001, 0x1801e1bc330e001c000164040041184f0839883b62231c020cd62303acc11be5377edf71216f4ce5482aa1bdc8e787db932cc9a5249b36def220ce3a2c4296ee3de03c2a27822c4331e80f00000210731076c44058c7008, 0xca699ddfb7d71ce78066e41f6e4dc58ad010154a919ac478908496f00f20e7b0e000e0000b63a083b91cf0fb2c577178e620024dd013de04613c0f007702534ba06300e0000101d0038880b04131c0202addcdc8bc731076, 0x716588d996615adbd34a825e22246f80882a256d88f9b64b280eb81d175780f275b600200000303c078000bba1c0780000100e3740b2028e13c13a81d000106ee01646f94d33a027bc5350ccf001000000e2202c104c7237, 0x2c4430218000040071101600fbbf413048cc3742d84114b771013c87bce04a6e8b82b1dc0c0681482f0461f631008c00001c4405803eefd04c12330dd082296ee237ca6efdbea0279086dc739ec740327b1de1c120c86393, 0x8a0000100100fbbf413320b64dd810161c08df29bbf6fa77a330dd082295e439ec74f143590c0bea3d134752586209221e08a0000b0e046f94ddfb7d3bc00711007ddfa098246608286dc739ec74031411df6c6160b23f5, 0x14b7711be534ce809ef00c01088811d0f8e01140ba1982a0200000202c8df29bbf6fa779ef001c4499d11007ddfa0982466082296ee3c871d8e8064fd4fa10d7888983d0546f858190ccadedc408ae4cb11b526d6c4e2a7e, 0x6ded8c468230000080b39e00201f77e82011bdf113048cc3749b84131c296ee237ca699ddfb7d404f79c700c02e864b04151be88a418e0a27c2c595b274ebbdd1dc3b60bccc402d04600000e2202c01f77e826091986e841, 0xbb8f78a6bc8703a2c0085b26e294c602d09e0000182d05a00364f0c05a0000101673c00403eefd040237bc661bb888208a546f94d33a0279086def38ec7403011cf29fb3ec218454442243b48c1bf065478917b42c8b23a7, 0x14b771ef38129aec0118000038880b007ddfa09824661ba10452ddc46f94d33bde73c030046f704653427c839288882841502e02000016404106ee3de29af21c0e8b00e00452a37ca6efdbe8b003d580ef05000005901041, 0xfbbf4100804794d33841bb8f7827a194040327904311237e7ebc8436e3b1d1161641d9d3a8f26cf69b19640860000b3de003888de807ddfa098246608263852ddc09f0541884f000155d804f00005800807ddf19b11041, 0xc7496df1cd34548aded63ecdc5914f2696ded8d4108d113c806fad804600000807ddfa080b4661bb888208a5bb88df29a6777edf5013de73c030041d704613d0ccf23bc38021cd31616c23a845def578040000040591b801, 0xd0591413630860000401600201f77c6626f888208a546f94ddfb7d40486dc763a3ae08c5829c9a6f68ef66e2c88c934b6f6c69247408db2c08c000167bc007111bd3ae02003eefd051986e93708263852a37ca699d0db8e, 0xe124818284300034acb8500000200b04131c8df29a1b4ce96c00807ddfa086e8a571d9b8b22696ded8d24a8211a226d88df67b8714f4dbe40b60228000100071101600fbbf4130426e1051be53436e3b1d00cd18a7219bda, 0x29a02000e2200fbbf413041ba030118430ed6c05e68c5e30cc1180000408c0b237ca699c20ddc7bc864a680800201f77e828cc3749be2231c809e421b73d8e806043de896c2296246cf68862494551d5f18e017c3fe89850, 0xca699de421b71c031c08312c10cc6fe8c0482cb7a5b0c7d6c9d3b1367aadef1a3653c10c0000800201f77e821ba4dc2081646f94d0db8ec7408c4b0891be458595b074ea709b3da6c65901180002c8df29a67083771ef219, 0xd04c12330dd0b64dc2098e14b7711be534ce86def38e73d8e8065b04b7a5e3aae4219bde0cb9371658aa71073662b58102f6dea0ac92f10250551109503b6c40e80004613c04001c4405803eefd04c106e84131c296ee237, 0xd161f8ca0070000080601677ee791bbc8404df72984114a007111370b601f778ddd04c100402309e10f45cda03a2c0c468c03c778d302d0170082e4b4dee8a4471cf8320040000202c80811bc8087a2c2780800388803eef, 0xca6efdbebc81b9a2c0b19403a000013c83ec0733b87e02c001b1b6f7bc70876c1b85cfd44a80c000005bfa37ca6efdbebc81c02738586a32802c8b80b00000c0580b0002eeef00b0000080e0070100011be5377edf5e4677, 0x46f94d33bc85622164101760b1d80e800003a311be534378eb116aa26e16f3129c6a3bbded466d04f14b223260802c0601d562a49c500c000004016aacc416d1be5377edf5e401d9122900b1cc32847c9f0e518407400237, 0x77edf5e43de6a2078e10ed4f082835157329441810230680740f000004ed4e7d2d45208c00001004d45e401e52405b1b01289c07800001004d451be5377edf5e4194d17224aa12a024074e611f27c3946101e000006ee3c5, 0x77edf5e43de329a2caa01d083a856f12a3084843c0b312070876cb70860000100177edf51be53328741193c54ce86dcf5dc311764b41b218439491c09e1e52a44c7d0418e112e261d8a62798410000d00e81d000dfd1be53, 0x7b59b9bf80cd18f21ef01e0869e14963689c0382801ccee1f807000002008e83844d28df29bde216114c45d936413c72a3b3c5c025a05000000e3504f0000096f04508a00001ae708a0000168c0198e94e3da03cdfd1be53]
private def sub_c_0_9 : List Nat := [0xa2144000bb1fa1440000308610c006c9e4410c00002c74a71ed66e4d292519237ca686cb237fd18efdbebc801d9899031f068b7aeadbbbdcd71a8317c91925a0e38c083f2e7dbc0ee56caa4dbd166500f00000200b1d29c, 0x1c02738586ace66513c697c6c114ad82dbb998aec9d00863902e05083221cce0c190405ca301e00000401045cc5771dfb7d46f94cca3c843604977051248159fe5e0b5e060263368fb1f17be254fe1700000353e15800003, 0x4031e401e0bba841a2de0be4846e01ccefa2c3181e001a856f2df74ce64318000040d350bc81a8b68598905dc2bd6e59a4944bca405f00198b7285d0000080080cd188df29a6777edf5e421b7bd8e9bfa9c7b59b91901e, 0xba039bfa9c1c027385f040161a9ed194494742ece6e1d210d3c0e4364140932ee4cc145609240ac02c000020028df29bc8d42b78319211a8b68598905dc2bd6e24a2906109790bd2c18c000027903700e677d1618c31800, 0x3d06403ddc6ff8e96cd361385509202293f1ac40af18ec140003c8b8c030c46775d60dc0f000003718061885d6030000020020d1ba00c25403800003140030000020028df29bbf6faf21ef63a01807a1e32c0c777331188, 0xa02064fc9d044260aa1dee1614000001d1802f1d29c7b59b9e2a320a08df29a1b5d6620173bf6fa651e401e833771bfa677bcd72deb49690260ef52ce1667a3b2275e31ac280000040051be53436bacc402e77edf4ca3c8, 0x34b788381d049d1dc02800d9235c3800046f94d33e3a5e205e3586b000005bfbc8832cb37805b5d6d442410734c1a4000016a269824066000004013c801607a0c807c74a71ed23278b9bb46237ca6efdbea1b328bacc402e, 0x6fae3b1d29c7b4591b18e8cdc9a524a32d1899def52cb23c2ecb22b2a84901106b00ac7adc5bc5df1dd2505b6a2970300050000040f5dc78a6223b00500a00000bc57279b90dbde102016fe5bec5527ee21a8620bc53a048, 0x4378e94e3da2c8efdbe8703646614dddbc3d910f7ae28481c0000013a0d8db7a37ca699def39e8da694510a3813938ad060bc57f18807000000c4906000000401237ca686de400b03d065bf85020e56c3f0072161a6ee3bf, 0x40581ec74a71ed5dc791064038050ad209788690a0dfc838660b760f1b07e4948df2990bd18efdbeb8e139c1339c511cef58386eb5378798c1ef0650908a0e3c920c800001c4adfc3305b46f94c8589cce639ec1c92, 0x7088c93385be0f24b1b0765ddcaadd9ec3da33855b4810f7ed15b5ca617f1708760008df29a1b2c8d8de2e6e71d823049004f32944380000200a44a37ca6efdbeb1e3e56e2de2ef337caa909ed65d7943807600000c84070, 0x538f68b23631d19b934a497088cb720569040ca44876e55694ce1ed690d72fd805000004013de6fe1413c3c801607a0c8079138e94e3dabb8017720569040891be5343641cad90b0d2efdbeb8e2c8d8c7466e4d2925e2b93, 0x364212369a506428d335d71be316eda740ed7e44f889d837e83806500a00001c3111200000c9d69127c3b00000735c190000020080581e0d2141e44196fe41c3305bb078db838057bc9e11be5300e42eee3bf6fae390de3a, 0x5d7a5c910070000211be534ce86def68c01603aee00555db9515ee45d6bc60b95b2b5749ddb1e465744028000038e94e3dacdc9a524a37ca686cb23636de8c9e2b7f016f21ef38e03d0640385020e56c331d000b764c40e4, 0x4b67fcadc097778f853bc503dc2c1684304c158e813cbb2c148c1b29043080f0000060981300024e7932beba04c000010017263b5e42e42a9064114820d6c16059ad03c00000e9724402c00001010f22dfdb0659bc09b826, 0xde97711be534ce86f373c50645501263e53cbf5a407627005c20000002009e4419cc408a4102dabf1f4090320000093aa6ebbf2c18b02d0008df29a6377610013000002015e4007cc5bd2ee00846f94d33a1b7bce788580b, 0x743172208ce0a0000013c8a581cc2870f0258d8a490a0e05b8280000061c0380001761c038000cb0cb16654e9ac7703800000544d7768da1e1400000500e0211be5377edf40f19404c1007070b03c00001001cc4f2045ef0, 0x3280780000503c0d1288050000040280846f94d33bbf6faf21ef5dc00f98b7a01e55c4dee999f456090098502444d0ab99404c0c80f00046f94ddfb7d790f79cf0e023b02428194c6c3a649c17494060340649785baa743c, 0x3c0396f1211202cc69aac7d4f69c4639749975cd40955da88280cfa61a16598683081c0006570d01a0000bf13b2dc34000004007556a1d6203a44ade2547ac909221a677828050001b768f6365dd46c28000cee2e74587e, 0x1a0ddb3e711011b2fbe91580d80f01e00000802e8376cf9c44046cbefa456019d03ac750a51d186e80f00e5bc484698b31201c0449540a00e85509a308228000c617d4c044800005a840cbe9159a0ddb3e711011b2feb1, 0x558fa5db3ea7b4e231cba49121bb5106e0000080281e0321b84586e000004010051154300f489d06ed9f388808d97df48accbae6839a783294400cb74cc5771f52ac7b4e21ece8c37483d399548fa080c46380a81b91f86e, 0x559a0df53e77d2edb2e8197b422056409734e20233d9cbe22aee50c03c0a5ba6620dc1486788c139c2cca6974f0234ae03e0b6b06fec5ace78d939c8b51b1f00280000669c4680055d74d4e8131180000080200a0784550c, 0x7f668584874aae1d0001420e81d00063a114228003e161a22800002c74fa604bea710f640caa253a57045e2919e0e46486e000004013e77d3975cd4090320d86d67717203c1f3fd4eda308503e00000d3003e00000401005, 0x558fa445388c72e936d005bb8e0418bfcd06f9c44046cbe2b1f53d90323241ce38c521501207182efd8ca08e0000080089cc74fa6048cf0a40a74188a7ce2202365f158e231c8195d06504685b0e39cc6c03c2e59faa762c, 0x7f81d045c89d186eb6d22482f1f4ca020c7015038bf60e80000080200b771c08317f98eb4188a7ce2202365f558fa5c4639749975cd409158fa9ec81919e2703a6da11da31124178fa650106380a81c5fb0740000040163a, 0x11b764721b224a13c48800002008e109c912238002ac7d4f683a0003c80400800000400402ddc062e071d01907cdd1fe06ecc41d03700000200b1d683114f9c44046cbeab1f4b88c72e932eb9a158fa9ec81900b77018b81, 0x12c0000107446f94c0802e4dcc584a88b185a404b00000520a580950000040112211a24c00237ca67409e5d91c86c8420922960baec3a36c175c4900000377018c7a09f061d18a3bae248000020021d1cf1627b4098ac922, 0x12424ca589604008b1c6296e8a44108247476ee2c29e042000008020521d11be534ceefdbe810bb8650a5de012cc870971e4d8255ba2f61160edc50e0494cd6a11ee12c0000107446f94c0802e12c9b98b13e12a73c45e90, 0x200863e8200458e314b741160ed488241c105cca0923a016cb424a6a550a28c8b980084000010043817b374052f7aee6909148289f3c71844902389200000401029de81b83a237ca604002ddc702244b23636de0c5fe267, 0xbb92263b0968fa0b8a514b03b026f004114e8286f9cc134492fe01d00000c4d09a00049cc089a000004014893100a51be534ce0801137408232105124398258000010040a77a005bb8e0437091062ff03a237ca699ddfb7d, 0x135229e393e2483081147d05c0b442821000004016904152284d000004006ee381062ff2ec8410b71f76b6738f8fec0d8960008df2982e296e8eec5d76c0104000010048cb372691626211be532c8d8de2bfc4cef79c739e, 0x64ca45a388710e000010be7bcf1d77028a1e0a0000010043b64482946f94c8be9034c308114828fa0b8168851400000080200b771c086e0e8f7847091cdc9a418bfc0528df29bbf6fa04010e8c3102c60b99403a3804b690, 0x2306c8278c208208a3e8a000000401005bb8e04108ed9121b83a237ca6040adbbf6fa779ef08e1220c5fe0294cee78c42321407402ddd91c86c84202832813e0c0601ca48f804092b421c9248247621c005fcb7d8ab15b10, 0xa614c00053676aa429800004c0aa3d14d1421c000010041b83a237ca699ddfb7d7bce7808005bb80c5c08297f8238109de1da56e448be10fbd12de3e81247450117328f1c8192460a08400001005771c08317f87409e5d9, 0x399dc2116901e7fdfe8530000080086e0e8f211be534ceefdbebde73c04002ddc062e04108dc0399dcb480f7fba30ffef43c6108ca0262db9b9e285860b22c82c8710e16c9e5d92d04cc208536771d454aa903e084006c9, 0x85a130510000c20d128eb17bc1e08d37f3840383506e00000800805bb8e041886e0201d1ef237ca6f2010e625d614c473742162885f08d0b79cd964681ce4cc1080000400575c899383b451000004005e4237ca699def0dc, 0xb353d14681f420184001272a01840050c0c20e80000200201410e81d420d12886155fa30371ba1440396f1211a624044c892a81cc7683a21c488c20210000083768376cf9c44046cbfa8557861d623685c83e0700c56f5e1, 0x1d30b4ca06e00000401021558fa5db0747118e5d26a255cf9f2eb9a7d4f6515a9d0480649bb7c00add24486111998834000004fa6048cf7cf975cd074032edb50aaf5bc48469890a604ff42ed60d0610978611d2e65252ee, 0x3290260b95a0d00006e237ca6efdbe8e105677815800004085be2ae00aab1f53e77d2edb2e8190e8e69c46397b2e9115ea20741a06d6771721b846662dd34581d0000040eb41bb67ce2202365f7d22b350aaf4d40e342ade, 0x2680ec7024a8a35080daee2dc35a4d10a092f8c510490002ed658a20000388d06e00000410b7c074ab9ef237ca699d1582b0e609002878bb80c4343fd0d00000103a1b8085573de46f94d33a2b048efdbeb7c1c0384b68cf, 0x681b9ba07c0420000100100a0855737c26e0e9ef21b46f94d338244560183406ebb80c424b746596c372aeb82e56cad5d2776c79195d100a000008027f88df29bbf6fa4ddbe6620bb74ccfc17328099ce66e78b1f534822, 0xcc42450d93403a1b800002002089ba66246f94d33820c70efdbea1bc7467cad0911db02548c8914045c491940d0000010016e998b1c21bc74abb14891464a471303a001ac750aaf1420846d6771720469796b04200000802, 0x2141ce984b70f2288002260440ec50000004005fe47d044dd331237ca699c106384378e848af65221b89110b11a16f39ed67f71f00d86e000004012f66e9989fe237ca6efdbea1b3281b870092278258370000040071d374, 0x73d8e83406e26e176e9ef426828009ab31c0481ed393716897370ad14406c3990a24811f17a98942290968680018c2e2b16c04c4c8cdd1148000010018faff339ed67f71f00d81b000009ef1c56aec4eff5f9478d5318124, 0x4361b9fee8c3fe0ec5000046ef79c70051c02f9b6ee5dc89086f8c0ba4c7ae8a321bc8d83700000200802bde46f94d33a19062ff23e8220400e9158680d000001001062ff002bde46f94d33a198fa089ba6620418e1e421b, 0x1beab89b824202cb1fe8e01811484a85d8d039c9989500000b1e8e07904dd964820459dc0e0dc77edf5ef38e73d8ead85e7cc4acc4add35ca480673932c4288daa7a56d8088889500195ecf51e3b8288000010e68df29a67, 0x4005e4068cee37002bde46f94d33a1977edf50d8310561cc5009586fa301263e55c14cca2eb04caab782135fa254000020020c4340dc7919dc158a00e607002bde46f94d33a1977edf50db8ec7408a414f16bc65121053, 0x1b40f846662dd34581f0000040041880577ee79ef21b46ef21bee534ce864340dc0399dc4a9c2456ab829969328bac133fd2daf14b268c3fe161b79e3de88b182c8b20a29314a388c4cfc3aaa90d0001e42aade0bf452000, 0x62014346837d4f9df4bb6cba3880c8741102b1cd370710119ece5f4320f9fe47d6e80804ae38118150388a532823434000004004468939123b44680000200838bf6a27224290a5000f8522095000009f5074710f640c836, 0x5e21cc8ebfd1260032f0020d02e73b8110708df29bbf6fa2406716d3bc38087073db24dc2dae905f6483c800071a541c0000234bc340110001e4b59c4d06f9df4bb6c282205616c08d97c3400000a086ee06804200000802, 0xdc88f9788720a644d574ae456a3c158a00a60000165e0020844c805bb99dc5c8114798483c83846f94d33a1b120338ff8932d203c258a9000ff60084b0960032f00146f94d33a1b3fe56dcf5dc55c67f1ea2b2b5b9015c09, 0x1978010681322e73b81100b7711e612070e39cf0210a64c45791222780c298000042645ce770220e1dfb7d71ce7b1d13122444e5728f10d8c8972ea15e0000165e6e02645ce77022016ee23cc240e11be534ce86dcf63a, 0x46f94d33a1bd1809012e3e04a0032f0020d02645ce77022016ee23cc240e11be5377edf50db8e73d8e84863b2c86ccb12367b409924a770a6cac3607222444c57ab6c565b4ef0e00b0fd02980046f94d0d8252b6a820a0af, 0xe6191fe82500000800e5e0d1770028991739dc08a3cc240e11be534ce865dfb7d436e3b1d09019c084ca2b62b64382107355c12d158c009c1b86f82290490a3584b0001c91e8afb26650580000073605780000739039000, 0xdb2138370229041ae35a425c237e578c003425c25ae0034001c2c480960032f0020021a2ee0051322e73b8114798481c237ca699d0cbbf6fae38480210a6dbdb1a631d19b934a4904a2c08884b2dab48ef0e093a439fa516, 0x4798481c237ca6efdbeb8e120338108680f26505490e08406839937c2bb65705e0ba4908600df03400000e5e0040944c8b9cee04402ddc4798481c3bf6fa8df298210f265034267432e3b1d09019c4382107355c4dc1222b, 0x6fae391be53436591b18e8cdc9a5248ce14477933d9f2232771603b4268af0404b00197801001bb80151be534ce86410aae26e091159010561cf71c4edb6ff5759335e3b963abf5742094000020039784c8b9cee04402ddc, 0x1322e73b81100b7711e612070efdbeb8e46f94d0d8ce034288ef0901c0094210262c8d8c7466e4d2925b78214ce864ca2d25d603dbfef40968f5955dfb26bc52111193aff46fe2c048b630504b00000800e5e0238481c3bf, 0x1978010011322e73bddc04201408a3c19d8484803877ee390da376fb94d33a19034288ef0e004a108079945d60996966e2c89a5b7b6349212c3522b4582a30411193a8f4435df25d8c978b037fb8b34601100000b2f001, 0x46f94d0d9646de8b33726949299d15ddc00a865dfb7d1739dcb480f0222af463fd5e3b92f05dfdd809419c011a82ce8f7073bcc08210a825cf4c12800c25822b0b11c2a094000361723680c86ad640680d0005fc3274281a, 0x9aa0e0000bb06a0d400001cbc0084ce7717203c08ddc00a0683563a77e86d1b969454df729bda4cf9b8b22194569a5b7a49458094f1e3ecc456f7a042151584ca3d3e0e5b58125c09a09400001cbc0084c86a0358e9153da, 0x5e235025ddfaa9025899dec26334c801400195c5a04b00000800e5ec742645c81104adfc5f67701e78f316f4ac3c1c17838bb80151be534ce8640a68a8fe12ded25c77edf50d95b4261081d994148050000ca45c12c00003, 0x320f9b803527225438eec05eae43f979028000008021c4dc00c9e32142543d0718c8c095c83500000b2f00104a2f84ce7717203c088abbb8015dfa376fedf7299e34cf98b7a56106b84b83a3c05e0e12e014c7c091fec01, 0xc7486d1b893ca699d0c82445613815835dcbbd01dd6104520b0946b478c4066cafc2853c08800003773316e45d6bc45032c8d039c99835000009f50190e8e21ec88ccc5ba68b025001978010991739dc0280f04a2f80a0e2, 0x32dd0148ed01e2682ddd9036afc33d8dbae131b05d809600000802cbc23a4488b1da03f4604e0721531c03e0000040107317d2241a800022050088001b83681b014001978015dc0420144ce771720445581455c4dc80825, 0x8d97c6cbe98122b01083e18c12c26e73cfd1f28799411a0f2feaf0342a3698c8b57e5702983e00000c2985300195e83053001a0ddb3e711011b2fbe915816f6f08da1e650268000040072f0c606a23b41bb67ce2202365f, 0x2a9a301f0000020080cb740f43e86311b11f22825d0f134740721d909600001001915a0ddb3e711011b2fbe91586502608d09f7605d04b001978010010221d0028e26e0065ba0957d4e21ec88c06a238148d8d06ed9f3888, 0xca614ee2b520d40005d9760a600001029116103785b009800001001bb998b723745e2089fe04b001978008020220a402e837d4f9ddb0e20321d0443706e8e20230951b2f672f8d88fa2301f227c7015155bfcb7b7102588b, 0x11d77002a674331f414e380758bd1284c2b43b60482823016c611a60d400001c300980032f0010040441f63a12377002a37ca699d0cc7d77edf50d82904322476922328133466ec2a8080920220758bc3501d5e207400237, 0x11d77002a37ca699d0cc7d43617810124c700eb1782744ad48495d91c81780000200397b7668c1c0044475dc00a8df29a674331f41486a44e138768280b66982f05e00000b2f0010238e848a32dd9a3070237ca686cb23c5, 0xbc650469d00b7764d92ee11f9cc7204f8f8470918518124902b5af66c1a91384e1da56cad05cc2ca2828800cbc00800a37ca686cb23c502377002a674331f71c03a44a5682606a00197801001dd8045ba01d07d8e848bc5, 0xbbec4c2b2274500eaff05c0488f034089157586227071341580000385617000002cbc8df29a674360ec769ff8891786705600000800e5e022dd01f01d1c18e84883511d77002a37ca699d0cc7d77edf50db9e05208746232, 0x52dd0288560404931c03a04e8948e847812179cfa5b5e22340d85b0740032f002002046ee00507c8df29a674331f4101240758bee2dbe6a417800001cbc00afe8116e88df29a1b2c8dbc475dc00a99d0cc7d052ff178864, 0x7f8bc6ef8e046f94d0de3a1225901a88e4ce0a402ef4b60bf54c86453c1731f0680481469823c19d84a000900ac00001029157586227071341440065e0040041f01d1c00471d09178a0d4475dc00a8df29a674331f50db9e, 0xca699d0cc7d4378e814891cdcf14b23936de0741d419de00883b3fc5e3782ef856d188c84c5f913e56d1eec1bf4194d6881b7d83028dee680d1b246496320740065e1c00d44732a0d8560288d4a6014400001cbc00aee011, 0x6e84d01d8e024047513a4a72658a04e381366ccb3225878cd534ed7c5e92496ad1530ce178a4262ce7dfe0df248013012cd6262bc02000053bc01115709c3812509b0a2000e85d925a3901d000cbc00800811bb80141f237, 0xca699d0c8244571f425ee533e077780220a2138b724a7c6090000020524d01d8e049442839ed787826cf701d001978010010220a6ee02100a0fb1d39e4368df29a674331f42581d55c4df72dd307467c1222b5ddbd009851, 0x4360931d0912c8d8c7466e4d29241a8040530664e825464262d29de04a0032f001004046ee00546f94d33a198fb27411029de1065dfb7d0498e848821b6015a4484015465012800cbc004010040220a6ee00555c4dc12a37, 0xc022515e3991a80f8000020020951be534360441263a122591b1bbf6fae39cf0040527787695b91344cca08de0f764d90e4242308301001fd8301f00000473d1d8e50740032f002002046ee00546f94d33a198faefdbeb8e, 0x19780080204a046ee00546f94d33a198fa86c1263a122591b7bc577edf4026ec07c8a11292ec64394bd0c207c0032f00100404402025049bb01d63a1228cb46374bb80151be534ce8663ea1b2c97e6ddb1307c1301062f, 0x5dd4c16e1de2169286698402200000802cbc016ee011009989ba01946e12f29c7d4ce8640200000409002011bb809741be77d2ed8388a51102b04684632997c02000cbc0080882411c0101283e116380850ed1340742d825, 0x7279b9c239e3a1764b41412463080600001201a8600800e0300280000a0100480400000802821009ac7508341420443e00e0282e6168596ca0100065e0040041a6aad43ac5dfa370f0df7298733840ac072de2423516d0b3, 0x311431e401246f94c0480601042c850733849e25999f0420032f005a18f23310120120180403a042058e85d9e00784d94b402c00004806a1802002bc8cc40481d237ca6efdbeddc329c3e0480c23e4f8728c2042000133c5, 0x6924e00b0000081ce863c8cc404802c1946f94ddfb7dbb80182d566328088550c402c0000150c46f94ddfb7d012018043c8bb80173101202c620109940484282d0050008df29bbf6fa7787013404800000802cbc01731016, 0x93b4af373c52c855c10afd44e9a42c0e8190925a4d93b7a4e13ab5a5e38f99103d04200001bf90420032f001a18f2002885cc48df29bbf6fa0240300873d770399c202c7787010b32809b87bc5065024ab8a70b0b0582af1, 0x2c8d8c7466e4d29277849d5fa08842c194cf77295d91b2689d3ab134277fb1f1ec07b1128f0330d01c8128000059780080401201a8600702c015e4662de004a0ca37ca699ddfb7d01086dc763abb87787010b90865013022, 0x7900160ca37ca6efdbe80900c0210de3abb801f3108502405810cf804527547bdacdc59134a4904a650a30af0c8c4c2e2fb0d14780380000997800802a18efdbeb8e46f94d0de3a7900140480600f988090160433e147bda, 0x5c02c0000100801cc46e500b431e46f00120180439e016084129d00b7764d90e4c6d60e4946d9ec3d491c09016000009a60900940000100401004806a1802003ee5016015e46f0024a4a7c04393a4f4108000080040150c, 0x28a0480000400400686007dcadfcc4005791bc20ca37ca6efdbe80900c0210d80b3bc38085c8404c08a4ee6e78a590aba691069249e8a805cc940580000943003ee56fe621e40058328df29bbf6fa86c0300b329646b0012, 0x20e419571370600544032cb0692a494097774c6288a7cdcf586fa69c4ab28a98f70240000200100f431e40058328df29bbf6fa86eee006dca621bf80b02c2a87682e32809ab5012cdcf14b249d1c09a592a4915002c006c9, 0x7910643f237ca642f3121b73c41c0b2ae0d21984e05bc6d60d254929ed4c6289537ad8940b0000c447604816000e3e868150000072f004a1802d7580900c022ee6e45e2519e40058321f91be5321798803a1b73c1cce10aa, 0xca60388584500e00001001008024035dca188dde4008ca60140380bcc5b9175af121651811012908059bf8cf26f0271b32cb0724a7b0f500a0000100100943003805016bac04806011773722f128d20b1d02202405441c84, 0x120b795e0060019780100601201750eaa0684a8038733849e03800801cb783192187817c028000040141a251d4202403007d06f9df4bb603c2205600e08cb7b2f850243b70698b31201c0448070000040292a0120191b808, 0x24235059890a612dc4490b25ee6404c090162f51d0c201c000010062d0741cf00c24673c05800002010133c5cdd7711be534cef20a539f94014dae0090000132f237ca699c7070bac08640380000b978016a1068044070ce, 0x60abc4923fc0120032f00400a00800bc80e670815806cc57711be534ceefdbee3ade8174c400ee0e2350509a328098e61cfcdcf1472823433281ae3225e3c79fe5fc2480380065e00200876bc80e670815806de86211be53, 0x3840ac036623117711be534ceefdbe99404d9b9e2b8400e0241d20a01976604a0d29528004800cbc01002802002f20399c2056018133c5cdcefdbea37ca6653311881da03aee267c740260480b41473c72823433281ae322, 0xe670815806bb88df29bbf6fa3b4048241160ec4d0070b665125107daeafc04800003978028041daf20399c205601b315dc46f94d33b9ec746200488d4f042c9105bbb2864d90e40363097891c6440240065e002011e4073, 0x15465013007064ff0abaf102ec8886858012000023c800c2160ce6246f94ddfb7d55c67ee99070266501339c1000cab01571c00300065e7901cce102b00d988049370ba67c0e824076bb92509bdaf0f004800cbc00802bc8, 0xcfc39c0480000597802801008f20399c2056025ba41900d7711be5377edf50d8aa328bac13007de19b9e2db07086205c02e415282eca0d0180032f00200201002bc80e670815806bb88df29a6777edf71d009832214060ed, 0x105e3d08301c00002002cbc00402bc80e670815806bb88df29a670120c5fe0228fa864832ae26e20196049b61b957590bb079cf3f0e70180032f002002015e40733840ac03237ca6025ba00c26ecb2d86e55d642ec1e73, 0x40072f0057901cce102b00c031ba66273c2689e5d93643906111c01c0032f005002008023c80e67081580900d77018bfc8320888347d0183b4070855669baba80c00197aee237ca699d0cbc84360397582ede0622d800e, 0xbb202c20c09940e7d06dbe074490058000039780280201cf20399c2056031ba00900d77018bfc414730e7924b7d7f182f1e2428e80880000b978010011daf20399c205601806374cc4026ee03101c22c9147604cf1407000, 0xca699d0db9e0227402ddd93643906108424ae4dc59b315adbc058e00362590cba383175c5180b0019780081101c3b5e40733840ac9100b01600001005cbc004023c80e67081580604d9b9c23c5018dd331009bb80c5fe21b, 0x3841cd1bbc805794d33806bb80241880c6e998805aae26e174cfdd304804c0d88043212403000003978010057901cce102b00c031ba6620166209e08b13402c000020020172f0ed7901cce102b00c031ba66201377018a37, 0x1b0390ec9cf236462dedae5578e31936067575c33bfc7f61b712e1703ecfb505880160032f00100a008030190e6ab1f4bb60e8e231cba4d44069ba662053b68e10c91161484d05b0e2afc6c6d757c6840480000200b2f005, 0x7ce2202365f159b68059223282946c3ea7b27086ca4302f50aefbfc4943b807e380720300065e004014008040e670b39806558fa5db0747118e5d26dadac0675101a6e998804988053a0df388808d97e048fa13474038dd9, 0xf5bbf41288aca2ddeb3fb0160032f001008016ee0060e6ab1f4bb60e8e231cba4d4406b6d6837ce2202365f158708059223280308681b06202c0000500200b2f0060e6ab1f4bb60e8e231cba4d44068148196e998aee683, 0xcbe2b36d00b0a4488ca0a51b0024c43ea7b270b1105bdbc1eb77e82414ff1441cf0a93c114e384868e01c86db8a1fdfd99939a03000002008014008060321cd563e976c1d1c4639749a880d374cc4fa9ecc0901788b6f2b5, 0x749a880d0196e998b41be711011b2f8acdb402c29122328295f53d90a98e01c8208fa90ef05df2975e9236a0b7b6bb8b0fc62781007000cbc0080280100c1cd563e976c1d1c4639749a880d029032dd3315dcd06f9c44046, 0x749a880d374cc4039fe06701614b6d157105c81ae5acb77771f53d902f1f6efe837ce2202365f0af22ef361b620cbb00e2b520044003ea0e8e21ec8194faa231c61b65c03c00005002008025dc00c1cd563e976c1d1c4639, 0xe8e231cba4d44069ba029db5a0df388808d97df53d915870aee66201202c291223282946c00cdac039fe1570ce05c41057bbf1f678720b776b1ae00f022a3540929bf802400002002014048060321cd563e976c1d1c4639, 0x32947596aad43ac535101d0a31a43ee32666f0c26e6016000939630120032f005004004399c200cab1f4bb60321d1c4639749b6b5101a6e802750ade24234c598901132dc9118400c0032f001004014030190e6ab1f4bb6, 0x26edf1570cf07b1fb71bfd3280621680f0000180280200206528ea16e92243e2dedb833c3812155e34c4823aa6122b4293e96e13cc200e0000140300100406528ea1017ac9ba4895bc484698b31202240600000401403001, 0x1e0a84ec7edc62b80600000a018008020329440663c104abb556b16e92243e6dc0c21c008800cbc014030010044ddbe2ae1c4dc00c8fad42f41288eb01c0513507d1724074280f055b722744b2660380000400201403002, 0x28bb9ba489cc4174290cf13abc339e7ea1f3d83d81f7f60480000200a06409662dd34580900000c0080cee58a6428090000059780200500c0071d683114f9c44046cbe389b80fad63aa8062ae01d6bc088144d41f45ce85, 0xcc5770388a511a6500d000cbc0080b6621c4dc00c8fa0280681b07d0e20bc5c8380880603f979030001f5818030001ee018030001c8a39094060000050020080cb74b7e4e40a01600000b2f00400c0140081955cdf09b812, 0xa1f3d8ca28d11abc01e01600000b2f00100a0180263ad06229f388808d97c048ac033a6d19b880197700901603198814c8911c0d40d0d80a413739e7ea1f3d8ca08d079766feaf01c922c0fb577f74040b80c00000802816, 0x55cdf09b81201c0440a26a0fa2e480e8501e0a84ec4e8964cc0480000a01800802c740640b6a14a3ac805b74912b78908d31662404480b0000040100400a01b1d683114f9c44046cbe05b310180532241a8520343602688f, 0xcbcab8048747900533b80b1c033c4e8e101800002002cbc0040280626eab8048740f1771e447e89c05d0c933378ff440013ba798975c8c06ecb005800cbc014030010058e845009467a0df38fa1c42b04437008d97c0600b, 0x77edf407827248429e39883298bc46918bb2308d9011000010010060121d03b82002a03c0000400a018048740f1771788173be03800006008014008020121d03c5dc73cab80648919f5488eaf1026ff2e9906cc4dd006000]
private def sub_c_0_10 : List Nat := [0x253e1e3b5b32989846a91bb2588d911b18403c00027b5d6f5b5332b5f22d88601024000030050040040200c06b2240487473c474073fc20c0440880000200b2f00600a0243a0786e9989cf48923a3800603511d7711be53, 0x11d2251be5377edf71c629310d7317dbd68e0584689232806000002002018028786e9989cf5d93643906112302c00000804005978030050121d2448e006a2383c5dc46f94ddfb7d020039fe10601edd31c62904f988c4124, 0x180080200a0300880f0121d03c374cc40601003900e234e813c02c01c0065e0020100100500d3f5ba4891c00d447078bb88df29bbf6faf20ca38a00e0a00cdfd00e000022b34dd5d40c800cbc0080080600a1e1ba662, 0x182383c5dc46f94ddfb7d02001c114829fa8640c08d328bac1301905c40cc4007000018028040053f43c3c810a0b40c800cbc010010060020143a4891c13e27e83511c1e1e405be0f9cd7732ccfd5387388505b2b5ed018, 0x77edf43c010328bacb68872797642080f0000080200600a004060090e81e2ee237ca6efdbebc89120d47001101e01dfe2f102e0c7724f23282340d1d027841c0b41900e000018a60340000080200801b2f0050121d2448e0, 0x2236c1b96d2153e3313a307e20c105df3398e0094526b779adddac0de41548bfb7dc98c7c13500e00000805cbc008020067919dc0a078bb8108aa8db0453e0088000020100365e0040143a008038051e46772d31f91be53, 0x1077f2f306f20afedf71330ab88804000cbc008030040020140a0078120243a078bb88df29bbf6faf20ca14a2db1f87000c0019780200200c014008090e81e2ee3c873c040060070280733b9698fc05d0cbfd01003c21155, 0x43a028003236cc04800005002fedf713301e00002e5e00c008048747919dc0a078bb88641b8080161747010a0100032f00200c014008090e81e2ee219010f233b83774777c0b95503805003c0973c5a4213fd1b65b485452, 0x8d00200000400a00401006cbc0243a01c028f233b8088fc5a49b9010f17707010adcbb917880f2db1482edc655c8df298109f64ce343350ea7400500d87779af6c57058d49a83180d035237e4fc9d928ae81264928f0a948, 0x2c8cb134b6f6c69247400a5e30dc1e8e1b4a278068000020100280655d1f83a078dc877f7299f100bf42709e0140000200500c008008090e8f233b81c02801e04878bb80223f0e02d24289b85ddca407722f101e0280f8f5, 0x11224700078124cc7acf601600002e5e004010030090e81e2ee3c80299dc0600801a05d0c8112aa02c110e09f002000004002018010050e8f233b81c0281e2ee237ca6efdbeb8e0213f63f02293aa3c701697b4ab89be6e, 0x40040280800f024048740f17700b94a7f808a4100b11a06005800cbc01801005008004040090e81e2ee0177f808a410159123827c0078125290cbc873c4dd962ee01724b31019ba65889000b0000080080500801804874, 0x18ab89bee533f74c050805fad692500dc38145f196f0140000100100c014044890121d1b7b6313c034000060080080280101002e7e8227f8038048740f177018af177edf51be53912382791947910645f01a20e03000006, 0x40040487455c1e00400a6e998ae9813101b96fe99f00f025fe0030c800c0000200c00e220d100600001c2a0060000200600a008008080121d03c5dc46f94ddfb7d79004005cfd09608a4ea8fde0ff1ed2f101c591b7b63, 0xba604dcf120716e4c569627900401063852380823b13c5f746e111991413c8200c00000403005008008048100e81e00400a6e998ae9813912e7890162bbf7813a4fd1c1b94853c80404931c5c55224b423e2f01600003005, 0x80140365e0121d03c008014dd33148900f026ee237ca6e795719fba604c90080726588d9803016bc5cf80c9fa8653ac17ba20340180000c01401001010029ba0090e81e3316e5bfa00c05b1600f026ee39f91238085124, 0xbcd22c7f12100800000805008008030030121d03c008014dd3314891c001e04ddc73d3f67c14a2482340a93cbb26c8720c223801000002002010028060121d0044891c001e04878bb88df29bbf6fa650a54f201600000802, 0x4000030050040040487473c1e004489014dd3310030162340213cbb2ff0d90e401c3088e001000004030050040101000891200c4e0be0121d03c00a6e9988705dc790e784685be0e4f2ece733643906111c01c09c0786f, 0x200c0165300200001237006000010014ce004000027d40080000200600800003cf200c003ac750e35cebe4006000013af004000013b90040000080200400363671]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def subTree_s : CTree := (.leaf 11 11 2047 63 4205 90 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 746529 1755936 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 1755936 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 1755936 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
