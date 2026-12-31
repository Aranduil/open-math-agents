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
private def cube_s : List (Nat × Bool) := [(57, true), (29, false), (30, true), (71, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1755936) = true := by decide
private def sub_pt_0 : List Nat := [0x471630000f163000650630007644b, 0x6316300053163000331630002b163, 0x721630004e163000711630002d163, 0x496710005d4710004947101c02d28b, 0x5da7100049a71000498710005d6710, 0x4a07100049e710005dc7100049c710, 0x5aa71000568710005e6710005a4710, 0x5d48100051481000494810005ec710, 0x498810005d68100051681000496810, 0x51a8100049a810005d881000518810, 0x5dc8100051c8100049c810005da810, 0x4a0810005de8100051e8100049e810, 0x526810005a4810005e081000520810, 0x5aa81000568810005e681000566810, 0x5169100059491000514910005ec810, 0x51a910005989100051891000596910, 0x51e9100059c9100051c9100059a910, 0x526910005a4910005a091000520910, 0x5ec910005aa910005e691000566910, 0x5d6a1000596a1000516a1000496a10, 0x5eca10005a4a100059ea100051ea10, 0x49ac10005ecb10005a4b1000520b10, 0x5ecc10005a4c10005a0c100059ac10, 0x49ee10005ecd10005a4d100059ed10, 0x5a4f10005ece10005a4e100051ee10, 0x569310005ed010005a5010005ecf10, 0x4566180049461800454618005ed510, 0x558618004986180045861800496618, 0x49c6180045c6180049a6180045a618, 0x4606180049e6180045e6180055c618, 0x568618005e661800566618005e2618, 0x51481800494818005ec618005ea618, 0x498818004588180051681800496818, 0x49c8180051a8180049a81800518818, 0x4a08180051e8180049e8180051c818, 0x454918005ea818005e6818005e2818, 0x516918004569180059491800514918, 0x598918005189180045891800596918, 0x45c9180059a9180051a9180045a918, 0x51e9180045e9180059c9180051c918, 0x56891800566918005e29180059e918, 0x45ea1800596a1800496a1800456a18, 0x5a4a180059ea180051ea180049ea18, 0x5a4b1800460b18005aaa1800568a18, 0x49ac180045ac18005aab1800568b18, 0x4a0c1800460c180059ac180055ac18, 0x45ed18005aac1800568c18005a4c18, 0x5aad1800568d18005a4d180049ed18, 0x460e180059ee180049ee180045ee18, 0x568e18005a4e18005a0e1800560e18, 0x5aaf1800568f18005a4f18005aae18, 0x5eb31800569318005ab018005a5018, 0x4d85200059652000594520005ed518, 0x4dc5200059a520004da52000598520, 0x5a4520004e0520004de5200059c520, 0x5ec520005aa520005e652000566520, 0x45a720004587200045672000454720, 0x4607200045e7200051c7200045c720, 0x5949200045492000526720005e2720, 0x458920005969200051692000456920, 0x51a9200045a9200059892000518920, 0x59c9200051c9200045c9200059a920, 0x4609200059e9200051e9200045e920, 0x5689200056692000526920005e2920, 0x596a2000516a2000456a20005ec920, 0x59ea200051ea20004dea200045ea20, 0x526b20005a0b2000460b2000526a20, 0x460c200059ac20004dac200045ac20, 0x45ed2000526c20005a0c2000520c20, 0x45ee2000526d200059ed20004ded20, 0x4e0e2000460e200059ee20004dee20, 0x526f2000526e20005a0e2000520e20, 0x494628005eb3200056932000527020, 0x558628004986280055662800496628, 0x55c6280049c6280055a6280049a628, 0x5a462800560628004a06280049e628, 0x568628005e66280056662800526628, 0x4d482800494828005ec628005aa628, 0x49882800358828004d682800496828, 0x4dc8280049c8280049a828004d8828, 0x5a4828004a0828004de8280049e828, 0x568828005e68280056682800526828, 0x556a2800496a28005ec828005aa828, 0x59ea28004dea280049ea2800596a28, 0x560b28005aaa2800566a28005a4a28, 0x49ac28005aab2800566b28005a4b28, 0x4a0c280059ac280055ac28004dac28, 0x49ed28005aac2800566c28005a4c28, 0x49ee28005aad2800566d28005a4d28, 0x5a0e28004e0e28004a0e280059ee28, 0x5a4f28005aae2800566e28005a4e28, 0x5ab02800567028005a502800566f28, 0x49473000454730005ed52800569328, 0x458730005567300049673000456730, 0x49a7300045a7300055873000498730, 0x55c7300049c7300045c7300055a730, 0x526730005e27300049e7300045e730, 0x456a30005ec730005e673000566730, 0x49ea300045ea3000556a3000496a30, 0x55ac300049ac300045ac3000460b30, 0x45ee300045ed30004a0c3000460c30, 0x5ed530005eb33000460e300049ee30, 0x556a3800516a3800496a3800456a38, 0x5eaa38005e2a380049ea38005d6a38, 0x49ac380045ac38005eab38005e2b38, 0x5eac38005e2c3800460c380055ac38, 0x5ead3800568d38005e2d380049ed38, 0x5e2e3800460e380055ee380049ee38, 0x5e303800568f38005e2f38005eae38, 0x5d6a4000516a4000496a40005eb338, 0x526a400051ea40004dea400049ea40, 0x49ac40005e6b4000526b40005e6a40, 0x526c4000520c40004a0c40004dac40, 0x5e6d4000526d400049ed40005e6c40, 0x520e40005dee400051ee400049ee40, 0x5e6f4000526f40005e6e4000526e40, 0x5ed540005eb3400056934000527040, 0x45ea4800596a4800516a4800456a48, 0x45ac4800460b480059ea480051ea48, 0x5a0c4800460c480059ac480051ac48, 0x59ee480051ee480045ee480045ed48, 0x5ed548005eb3480056934800520e48, 0x566b5000526b50005a4b50005e2b50, 0x5eab50005aab5000568b50005e6b50, 0x526f50005a4f50005e2f50005ecb50, 0x5aaf5000568f50005e6f5000566f50, 0x5ed550005eb35000569350005ecf50, 0x5e705800527058005a5058005e3058, 0x5ed058005eb058005ab05800569058, 0x5e2d60005ed558005eb35800569358, 0x5e6d6000566d6000526d60005a4d60, 0x5ecd60005ead60005aad6000568d60, 0x56706000527060005a5060005e3060, 0x5eb060005ab06000569060005e7060, 0x5ed560005eb36000569360005ed060, 0x566f6800526f68005a4f68005e2f68, 0x5eaf68005aaf6800568f68005e6f68, 0x5ed568005eb36800569368005ecf68, 0x566f7000526f70005a4f70005e2f70, 0x5eaf70005aaf7000568f70005e6f70, 0x527070005a5070005e3070005ecf70, 0x5ab07000569070005e707000567070, 0x5eb37000569370005ed070005eb070, 0x5ed578005eb37800569378005ed570, 0x9906201005ed580005eb38000569380, 0x89462010b9062010a9062010a106201, 0xa988201099882010bd062010b946201, 0xa44a20109c4a2010b9882010b188201, 0xa44c20109c4c2010b44a2010ac4a201, 0xb4e22010bd0c2010b44c2010ac4c201, 0xb5083010b4c83010bc883010b522201, 0xb1ca3010a9ca3010a1ca301099ca301, 0x9a0c4010b4ce3010bd0a3010b9ca301, 0x9c8c4010ba0c4010b20c4010aa0c401, 0xbd244010b5104010b4d04010ac90401, 0xba4e5010b24e5010aa4e50109a4e501, 0xbd125010b4525010ac5250109c52501, 0xb4e25010aca25010a4a250109ca2501, 0xaa5060109a50601092506010b522501, 0xac906010b4506010ba506010b250601, 0xac926010b4526010b5106010b4d0601, 0xb5226010b4e26010aca26010bc92601, 0xaa5070109a50701092507010bd24601, 0xb4d07010ac907010ba507010b250701, 0xbc927010ac9270109c927010b510701, 0xac928010b4528010bd247010b4d2701, 0x9ca28010b5128010b4d28010bc92801, 0xbd248010b5228010b4e28010aca2801, 0xbd249010b5229010b4e29010aca2901, 0x82883110728831106a8831106288311, 0x7b083110730831107ac8311062c8311, 0x728a31106a8a3110628a31107348311, 0x72ca31106aca311062ca3110828a311, 0x734a31107b0a3110730a31107aca311, 0x9b1431107314311083ca3110834a311, 0x9c1431109b9431109b5431107354311, 0x735631109b1631107b1631107316311, 0x9b9831109bd631109b9631109b56311, 0x6a8c4110628c41109b9a31109bd8311, 0x730c411072cc411062cc4110728c411, 0xab944110ab544110ab1441107314411, 0xab564110ab16411073164110ac14411, 0xabd84110ab984110abd64110ab96411, 0x8b14511073145110ac1a4110ab9a411, 0x7b1651108b545110835451107354511, 0x9b146110731461108b9651107356511, 0x731661109c1461109b9461107354611, 0x9b566110735661109b1661107b16611, 0x9bd861109b9861109bd661109b96611, 0x73544190bb144190731441909b9a611, 0x7b16419073164190bc144190bb54419, 0xbbd64190bb56419073564190bb16419, 0xbc1a4190bb9a4190bbd84190bb98419, 0x728e51906a8e5190628e5190bc1e419, 0x72ce51906ace519062ce5190828e519, 0x734e51907b0e5190730e51907ace519, 0xbb1451907314519083ce5190834e519, 0x73165190bb945190bb5451907354519, 0xbb965190bb56519073565190bb16519, 0xbb9a5190bbd85190bb985190bbd6519, 0x9b14719073147190bc1e5190bc1a519, 0x9b9471909b547190835471907354719, 0x735671909b1671907b1671907316719, 0x9b9871909bd671909b9671909b56719, 0x6a906210629062109b9a71909bd8719, 0x7310621072d0621062d062107290621, 0x73546210bb146210731462107350621, 0xbb166210bc146210bb946210bb54621, 0xbb9a6210bbd86210bb986210bb56621, 0x8354821073548210ab1482107314821, 0x73168210ac148210ab948210ab54821, 0xab968210ab568210ab1682107b16821, 0xab9a8210abd88210ab988210abd6821, 0x6a92729062927290ac1e8210ac1a821, 0x731272906ad2729062d272907292729, 0x7354729073147290735272907b12729, 0xbb149290a39a7290a3987290a356729, 0xbc149290bb949290bb5492907354929, 0xbb56929073569290bb1692907316929, 0xbc1a9290bb9a9290bbd89290bb98929, 0x729283106a92831062928310bc1e929, 0x731283107ad2831072d2831062d2831, 0xb314831073148310735283107b12831, 0xb3948310b3548310835483107354831, 0xb31683107b16831073168310b414831, 0xb3d88310b3988310b3968310b356831, 0x9b14931073149310b41e8310b39a831, 0x9b949310bb54931073549310bb14931, 0x9b1693107b169310bc1493109c14931, 0xbb9693109b969310bb569310bb16931, 0x9bd89310bb9893109b9893109bd6931, 0xbc1a9310bb9a93109b9a9310bbd8931, 0x6ad2839062d28390729283906292839, 0x735283907b1283907312839072d2839, 0xb354839073548390b31483907314839, 0x7b16839073168390b4148390b394839, 0xb3968390b356839073568390b316839, 0xb41e8390b39a8390b3d88390b398839, 0x9b949390735493909b1493907314939, 0x9b9693909b1693907b1693907316939, 0x731494109b9a93909bd893909b98939, 0xab949410ab54941073549410ab14941, 0xab1694107b16941073169410ac14941, 0xabd89410ab989410ab969410ab56941, 0x4a102000421020003a1020ab9a941, 0x6a102000621020005a10200052102, 0x4c102000639020005b9020004b902, 0x649020006c1020005c10200054102, 0x421820003a1820006d10200065102, 0x621820005a182000521820004a182, 0x4b182000431820003b1820006a182, 0x6b182000631820005b18200053182, 0x4c182000639820005b9820004b982, 0x65182000649820006c1820005c182, 0x63a020005ba020004ba020006d182, 0x64a020005c202000542020004c202, 0x5bb0200053b020006d20200065202, 0x6c3020005c3020004c30200063b02, 0x543820004c3820006530200064b02, 0x6d4020006538200064b820005c382, 0x5a10a0005210a0004a10a0004210a, 0x4a90a0004290a0006a10a0006210a, 0x6a90a0006290a0005a90a0005290a, 0x6c10a0005c10a0005410a0004c10a, 0x4218a0006d10a0006510a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x5418a0004c18a0005b98a0006a18a, 0x6518a0006498a0006c18a0005c18a, 0x4c20a00063a0a0005ba0a0006d18a, 0x6520a00064a0a0005c20a0005420a, 0x5428a0004c28a0005ba8a0006d20a, 0x6528a00064a8a0006c28a0005c28a, 0x5c38a0005438a0004c38a0006d28a, 0x5ba120006d40a0006538a00064b8a, 0x6c2120005c212000542120004c212, 0x63a920006d2120006521200064a12, 0x6c2920005c292000542920004c292, 0x4c3920006d2920006529200064a92, 0x6539200064b920005c39200054392, 0x5c21a0005421a0004c21a0006d412, 0x6d21a0006521a00064a1a0006c21a, 0x6531a00064b1a0006c31a0004c31a, 0x5c39a0005439a0004c39a0006d31a, 0x4c3a20006d41a0006539a00064b9a, 0x653a200064ba20005c3a2000543a2, 0x64b2a0006c32a0005bb2a0006d422, 0x543aa0004c3aa0006d32a0006532a, 0x6d42a000653aa00064baa0005c3aa, 0x653b200064bb20005c3b20004c3b2, 0x59400000574000005640006d432, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x8940000067c00000674000005fc, 0x8dc000008c4000008a40000089c, 0xcd4000009140000090c000008ec, 0xe0c00000df400000de400000cdc, 0xe6400000e5c00000e3c00000e24, 0x100c0000100400000ffc00000ff4, 0x102c000010240000101c00001014, 0x105c00001054000010440000103c, 0x10940000108c0000108400001074, 0x10bc000010b4000010ac000010a4, 0x110c00001104000010e4000010d4, 0x113c000011240000111c00001114, 0x1164000011540000114c00001144, 0x1234000012240000121c00001214, 0x126c000012640000125c0000124c, 0x128c000012840000127c00001274, 0x12b4000012ac0000129c00001294, 0x12dc000012d4000012cc000012c4, 0xf5000000ee000001cd000012ec, 0x23e]
private def sub_c_0_0 : List Nat := [0x4ea9d8b8a7500121a6dcdd911218004929b521a43c860013766dc8690c00124492927248004dd9b724a490009b73752424800136d2c2590d10340040b81b030fd40c0013165dca59bc821f4c293d3378004a582cf60f4cde, 0x4ee51d470370013766da784f25c528a524dc07034a642664c52b81b520a44c28374f80dc004db9bb371292784f25c5288694e69bd3b81952921c004da4903f4512474ee0026ea794f0a794f9454ec0026ea774ea9d4004dd, 0x4a21a53b03711a1f825a734de9f53b93306e0013f28e30e4cc004dd9b69224927606e235292784f25c5288695429b93b81c51c9f9301830fca1d441310fc0026ecdb925369292784f25c52886949291c748de90e12d50837, 0x32a3c19a7d0fc4cd3b08d49291ca38de534910518330013766da484fa5c528868092a68a2a9b53e29122a4a20023532a7e3301f8004db9bb371292784f25c5288370660e14529803212d3783700136d244dd4a49e13c971, 0x1d299cc1a554a64c8c38009b69612c83430a001244db11a40124a580725140024806c235249000013726dcdd4a49e13c8372e211d28a734de1a53b83307074d3e9330fc0026dcdd9b89213c2792e29bd2925103897d37069, 0x4fa3a5302490721a53398350e954cba64000922494db1442353f18350e618cb87b52a9553e2651fe1252226000136a494869b937644c8b91923a47a735064c12b80090c922448791449f9228009bb36a494db49e92530869, 0x9bb36d3aa504a84d12aa7c50012c982574c04d0004dd9b69d4b924f30e915299324aa9f14004b26095d301870013714e8694c00640e28f4c0002494da4ee9f53214a51c3a5302474c0001242644e09845126400136a494db, 0x3a8749500340009d66dcdd0fc5114e8344a24d12a14a28a0d0004dc4eb03434a774fca6423a602606614025400136e6ea5181a9c825aa25467989a0004eb36a4907e288a74b9145540614c3834268915308e930699c1a000, 0x49ca40c19d206aa1d4429149e06c98a50036001242664e0a387024749c2343ca7f4c00026e0370325148081c096a4cea0009b7376494da4a25c86fa4c48c9243ea4e1d2405381010013700c84c03aa50a28004ea1f8a2034, 0x32ea1c988009bb24a6da759b874c1a07e4a24d20686906a9dd4727e30694ccba862609f42381b0f60026d4924cc7501b901096a853ba601d291d2718350e1eccb9864c69753e2901a25180da5f0360026d4929b7374749b5, 0x9129147ea614ce60c7e8009b60d03f25526a9f5332560984043d80090d3766dcdc0681f8e987b2e45192783526261a44a714aa79c9aaa14fa958238350013766da4849e2893b84a4c20693698600124a6da8e4fc60d2a935, 0x2664cc000340fc5c87ec0d0d2925229464ee65d46a7d2663f4004dc81a1a41a8340fc11c2581b4f84d4cb80049124a6ecda9b73724a49592d27a4bc9f9312824cca193528a4dca34af2902394600121a6d4920fc5c89887b, 0x48e380cb8004eb3766dc929b49203f13006a12d2897226a925382551d21e52704b0013720684b08e9f142998096002432779124d03d9970f60026dcdd9b80d41a0fd4a24d2068694ee9f89984709606d3e1981fa00146a7d, 0x920980004da9252312b80090d229298009bb36d279d200136a490e92600013a9300f60026e019032001240fd0681f83d84b4cc404cbc0d11a748258009b73713aa489392753bc959289d82381b260a143c93649274800249, 0x9203ca600009205125700136e4a2530009224aa4a000920469840000d6068340d212d4681c5181f93e87b0323f524a472e451c9b13026897ce928952c1a024a4a4da1f0c226550c48d29a684af24646a600d00026e275, 0x3a4069320009b811d2e0001fa0d92d8009b6960918009bb36d288e00013766da520d00007e8350681fa06869096a353e81c0321ec3418411c9294ba534ae981272892609c14b1721c051d2fa5d1a296c918ea4ca9703e019, 0x50299091c0d4ac38080a4c48c99cb91320f41e52ea610341e4004869b8922494da91523246c8f0f22893f27011a23c74a9d49c5101b29e0f2002434894ce0026da564ac00140a664fa9700d9d40d2131480e04985c899270, 0xf2000c22454a8518c30000f4a707024c48c5c8a224911a6112294611a001242774922343ea7e11a000701492e41e81c93130e1282627b5444c8c31440001ea06a4d1c0288a4a692020013a8dc1440013a9440f40013ea66, 0x1e94e1011c05c8a49340725109898729412922a8b4c20681c8009b6954a50001c05c92498448a4c4a32772680003d0380d26192494a2e49509a101001035268e01be234000790f44054e08d0701a4c32492945c92a134, 0x9ba9e0a200011a0d01c9010001e53ba570d21307028d2e40753088d00099ca30790001a2068e00949dd3394a4ac4d4250000d1034701722461292d81b5164d40d14a4c299d2b84a0001e4468394fa9992e0df0363803481b, 0x50c0e05180092460c1c000094510a30370fc5c52e0e00660e14f133146610198009b936e6ea524f09e41b97108e9453786903892523a5f4dc51c6f29a09228d220a30001283ca770d23808094428c5c4250009ba9e4a3000, 0x53c06c46a5c26661146a9a0d207124a4732e5c93526e1bc124e901c0000dc3da7a0f44d84692381a3809a94a50899cf41e74eea687e83611a0001b87b202a147019826d03434a864929809b0001465c9381010001ec9aa85, 0x26a235249004989f14001a1be1e945a6a1fe3fc001d228806c1a25b4cc65c998009b6964988000944c46f0000949c0468000723802480081a0640e0390001281981b0722354f25c51a070701342e40753801c00012819839, 0x681e8a481b0f64d5400480000e4249230d01206fa4c26a06d3ea5b096120000390921a0b908d260378989234cc4d52614a0709381b01a53c9a9458dd2441207fa6b200520240000949d080000072124c21443a44cc3d972, 0x11c9283d29f4a63fcc2a604ae9c09824e06c074e924451a5c46ea5c4e8995230a30fa999360a20f40026dcdd1a23403ea634fc6d40d08f49e911461711d42912f07d0009224e8ff00136e4e07a0001200e06800012434048, 0x2623fd33133000488688482024c40025c06e1a4260e0202404000ea1fea34910000d00d07f8001a21206e81d1d40006808d1ba000470d04923440008f0925c8680000900cc478000d01e8470000fc064701721fa0d41a184, 0x4d01ca4c2940009a88e290340248dd1a2290a48009b7374521e64c45c536a4f034290001461a0400a4000288124b89460004d8e9144000344340de06c4d80008f0721246f0de0004d01ca4626a0009984911e37c9a000, 0x6d4e9a6c3cc0006e9303a60009988f1446d40019726c92ccc000294124a213232e000c21861d498cc380026a61467986000518470d04c4614001492625286f0491a23fc6e81a3080026dcdd36a0694624f3a64c94081a, 0x3f49480014649a938004dd9b69412680036a34047247494002494da4b498474a47000910988ff5049140014a26a6143e244000034f41845247a000122090970f40003304ccf31e72904880680d0013680680d0001203c9e7, 0x5481e52b8f81f00026d0f61ef1d12b8004ac91144a440009546e8384ac000cb93150e9540006806a950000fd0f41f80c8e02e49241b1d206a0d091a6103aa342625c1469986fa6526492c980a24d903e071094a600207c0e, 0x4ba0026d4921c696c0004a0660700c8e02e49c03d24903a0d07ea8d2029986fa4c4b8a91230a40340d8e91714c433d318791382784ec744b20012409c13800025033038064701724e04c01a07a492075469014cc2893625c, 0x3e0026e01e03c000252a44be001240711e40002501c0681e8198191c05c924a7003aa3480a661e43c4788000940cc0e0191c05c9381300681e92481d51a405330a24d8971520794bc3c62e0f10013687825e000f59f3a0e, 0x1c05c92488d06807546a5c4be405330df48c2907e8363a45c52683503e0812940f78e0e8298009b814c100000940701a07a066064701724929c00ea8d2023f41b1d22e2989330df48c9303e28206a28934a4d03c07c10410, 0x50a99c0001c06a0cc0c8e00681e8b924911a075469014cc37c512694c0991320009b80a9320000681f83d0191c05c9248fd06c48d3081d51a1312e0a33a45c5312661be9181aa650f8a092682b0591d5300000381e819819, 0x8509b4002752564ac00180258c21358000940701a033032380b92700f49240ea8d4b84047e8363a49986fa4c264a1c1c2855484c05126c4963f9230a4034a481aa8c3005fd344724d40024917e4d00026d4921c83900004a, 0x7e49b4002752a25440027526e4dc002640660700c8e02e41e87ea4906c748b8a620682340ea8d2029986fa4617e9303e28210e9712f89a4d44c9438384ce2900d0cf4c60d5460a248e9ad843e784ef4495a52087180f78be, 0x68e4c9438384ce4c05126c4963f85201a52433d31a6a4daea0ba0436fef5c5b10f5ec9b400033038064701720f43f5248363a45c53103411a075469014cc37d230bf4981f1410874d40d4512694c89b49b95168eead290e4, 0x4e6ab93a0009b816d398004ea575390009b80540a8004ea491388006f4ce53726f00136879a6e0000701a07a066064701724922340ea8d2023f41b1d22e2989330df48c9303e28210f0312e25f1342fc29aa74c903e071bc, 0x4b828ce91714c49986fa4606a9943e2823887162ea790008f11dc754f0002491a74ee0022c4598b48693b0000940cc0e0191c05c93807a4920741a0fd51a405330df498971522461480681b1d22e298867a6314491c5ca72, 0x54828d330df48c29146284362fed430009246c1420004901b9418009b524872a810013687b28000129662a7e4fe002634cb9913253f0007a70453dcd04f800266cce4f60001a07e0f4064701724923f41b1234c20754684c, 0xfc064701724923f41b1230689840ea8d098971521301469985126c3a40d46fa6526492c7f246148a84b8a620f8a0943a83510e69bc1c5389175448004902594400006a1e83f0191c05c924a611fa0d89183403aa342625c, 0x27e0026e05e0bc0003f07a032380b92491fa0d8918344c20754684c4b828c1aa661be99552246148068980a24d87489924b1fca494383850b030ba2715185c53107c504935afadf50c6000ac754760ac212895140013b07a, 0x4c40d14684c4b828d330df48c33c1aa655482900d26314491c5cc0c2609b09924b1fca494383850aa315087c5049a526a712e8a28b596a258fa05b10f420a982f0418de0a1a496344cc1e2f17d27ee799ca572fa0013a93f, 0x502d70b5bd70b8aed4197d0560b0000340fc1e80c8e02e49247e8362469840ea8d098970519d22e2989330df48c0d53287c50428934a4d2d64b1c02e727e0ac164750560003d07e032380b92491fa0d89185c4c2074e9171, 0x81f039299fa378d192f0d478a0e84882c4c0109d3180502a259aa712e8c19458001fa1e83f0191c05c9248362460d13081d51a970262a41469986fa46148a852f1d22e29881aa650f8a0a07c0e3787e92993250e9dd53a80, 0x86eadeb9b102a9d1458530001f83d0191c05c9248fd06c48c1a26103aa342625c1460d5330df4caa91230a40344c05126c3a44c9258fe524a1c1c285518a84b8a620f8a0a3a8c849b1313b2774f11253ca1b8e09f13fbd3, 0x2d5094298000381e8198191c05c92483411a075469011fa0d8e92661be930992872e2989230bf7e43c9f3c0c4b897c4d07c50421c29aa74c80e1339301449b1258fe148069490355181e607c0e378d1c7226d66a9bcba271, 0x660700c8e02e42343d24903a0d07ea8d2029986fa4c4b897d230a40340d8e91714c433d3187912024848c0f120001240901200009a84830e9292a1341a0238340de2881252925d4b23e129af81802d8298be692c7a379c8, 0x494914c2a83172dca2e88551e000e988e1a21212c8f8678cd43926455ac0c2fa8e0000701a033032380b908d0f49240ea8d4b84047e8363a49986fa4c264a1c1c26714491c790724da1c80046b1229b40046a8d889848800, 0xd0120999d311c4d4c3a4a4a84d0c2a4521e9647c40f37894d29053420c0c600be6931bc438530009143408f2669292204829412487a524ba3552d8f14b303cde253818f620b1ed0a624035a8e4d44b147b0e0a60012a987, 0x5230642122e3e878d79c53738655498007ab04cf5a910000d03f07a032380b92491fa0d891a6103aa342625c146748b8a624cc37d230354ca1f1411c510b1262523b5200009a9874949509a18548a3005f3498de21d47000, 0x689c00ea8d2029986fa4c26492c1a8d82d4d294a000268950daa6936a000998d10905252a0de3086192a987494914c286849c5209b00d32e91087a5d4b63c52c8f83781710e21051cbe0483c538acc209283172214f5a90, 0x53000019a7252ca5c0004a0660700c8e02e49c03d24903a0d07ea8d2029986fa4c4b8a91230a40340d8e91714c433d318a248e2e539ab652c000c21860d05102430e6605014a2950001280e0fd0f40cc0c8e02e49241b1d2, 0x1e91b87a000668dcd3729a0013700700e0009901981c032380b908d0f49240e8341faa3480a661be9312e25f48c2900d0363a45c5310cf4c6289238354d2935d53a1172a5c4803a27ec8e07a989bca114c8008e31ca3823b, 0x4d83f41b1d21be9309924b1fc9185201a524a1c1c17149a1e54c80e01f0319f410977314e703a6e46394d33c1e83d4e40295ea3d40004a71e3d4000330380647017211a4c01a07a492075469014cc2893625c4be1e47aa6e, 0x2f80001981c032380b908d0681e9248fd03aa3480a661be9312e25f48c2900d1301449b01b1d226492c7f29250e0e13397b2f89b4bd8009245ecbd80066a9916681c0680cc0c8e02e42343d24903aa352e25f260405330a2, 0x11e4cd252443cc660a504936a120c21864a84d087a5d1aa96c78a591f0a397c0900d6a3d4ab0e2264b22eb3c66a3d50497b27e5f237b326928987a8000380d4198191c00d03d1724922340ea8d2029986f8a24d2700e0c5e, 0x21e14d4323c47aa4c7aa280befc9a4ad3354720e0b324c81c85b2f561c4b0298000660700c8e02e42341a07a4923f40ea8d2029986fa4c4b897d230a40344c05126c06c7489924b1fca480f82001ceb4e08009246a8d5000, 0x742eb0e02930009d4b49690009289a98748a614241494a89647c0b91762ce2eaf810a241e2a8f000920598b3001368868f5000914479331a29509a0391ba1a06f18430c120c399726c528248d54b6966079bc4a694a0625d, 0x51a405330df498971522461480681b1d22e298867a632d63258f299000120910dd4a84d01c9e633023c341443d0521270ff1d46d5f99aa7d010c78a591f094e07a52818a191ea9561cf9da52d42265a4a022701c0ea2ec5e, 0x66404d4e0009b804c0980048a120479331a02392a1340d0511f40d54b23e2079bc4a694949bd882ca6d8f1ed7ced28a042544ea4c0004911e488688484b2a64b58430b8ad94d8000940cc0e0191c05c93807a4920741a0fd, 0x53a0007e87a0fc064701724920d89183411a07546a5c202749330df4984c9438384ce2892386b0d5030350004901a835000090488e988e4a84d047868288610c31e80869647c30355aa191ea9561cf9deb34a2d250105c5e, 0x1209988f3a62392c8f84a435429be87e63d547a1c410f591ea9b6062cc298000d023c998481fe4c4daa4a30a91429bf31eafa06aa5b1e303cde2534a503147a935381c94eb7f10c21e37a8f0001a0f42440d45d138b06, 0xe49a25448a3783412211e1212a8d13a63404719726c124a21e8494910c21864a503cde2530a6871a31c50b8b49eb2591f0fa1f7bf30868f4b5a38410aadf4c2952efb9418b33da14181b2083abb8721622ec1b596a8f, 0xd012206320570a191ea64382a7c0008f2669102414a0923d0720d76b09c59d26a258c414e0003a62383404836a928a20497ac9647c40c606be14323d4787060926427e7ad48c1983c8b9498a6834ad0ab29b00137026a93, 0x86cd4e0a6a51e0012a0de0723449a24e2909552518748a6143413311e528a204936a65c9b0483d08402e21c5a40ea0600e378d18e2bd64b23e1418b916c2154829b1aea713685e53e5ac9616a27ebcce08155360006808e, 0x6c48d3081d51a1312e0a33a45c5312661be9181aa650f8a092682604b1754e0004944d4c3a54268914c28b9177175a3085536001228681a24d01ca4a488488240534b23e2079bc4a694a0605c438b4947a9b5ecaac35a64, 0x12034254268124a5135542aad66a735384b1a3333544a8c000702f44a1872a20005252a28c5420012224a3d0488240684aabd83589001c705322ab07e9cd4e333742a7d500009245e14f8000681f83d0191c05c9248fd, 0x37894d2940c1f096429a8f536bd9500900d6d29322ab5a80fd39a9c01cccdd0a9f0a6000e988e4949103440c5ecc0435a8647aa8151aa0000a849a94a0920e49a048546991a2b35258be1692cb544a8c000480d09cd4e2f8, 0x1280e0340f40cc0c8e02e49253801d51a405332531d8a8c00244494950e988e2680e4910480d07a12ac0c5ec1ac483d669487132301556b514303f4e6a7007333772a7d4780048a929222542680e4910480d07a12ac0f, 0x380d0198191c05c93807a49207546a5c2023f41b1d24cc37d2613250e0e142a4614491c3a8730e91c8398004901cc39800494910689340727a02440c5ec24035a8f5401710e2ab5a4990073397449a9478006e8cd551b39, 0x312204583865400013c4496be0013a93c67c0009a98536a9283400d30812064073674cd4444754f0a19e0c490ea82536aa00000703d033032380b92490682340ea8d2023f41b1d24cc37d2613250e1e4ee18e71c1d40004a, 0x4963f9230a4034a492386f2f249d8338f0009d4939270004d5228394a84d0a424e0d0378240dd542344c31364886d4c3a4a1fe4c4de28f1921ce062770b8871082d268c0e8e2aa053acf9af8883826c5f4c293da1420eac3, 0x26c910da9874943fc98c0f37894e06345672be0351744e2a957bbad363059a144f3da141c79c483ab0cc4881160e19cf0000940701a033032380b92700f49240ea8d4b84047e8363a49986fa4c264a1c1c2855484c05126c, 0x540e79320888ea9e1432d168c83a06a098bd17ce3917692a800045d6be86a068003d05212725524491024068288be168ad001c0e94fbb93bceecbdb8e0d49c54eb8f27ad7d688003d0238750dd542958e98d109091434186, 0x4baf59a53e87defccafa641102250b8c65a91d60200e074a1968b3a0eaa7ddc8c60001a12208f0d49c54eb595a25a184ad1001248d32d1000614c39350906d5252450d0798cc25426894929c0f37814d4787381832064be8, 0x26a488c3a541ba34434134072521270483d014e079bc4a694a060c65062e45d898536f59a32770b8a416900e074ee5350155a03180025411e124daa4a48a614c39340727a0a424e0d01212a85381e6f129a52818a3c39aa0, 0x68c9dc2e1c510ab480703a7729a947b9a7168ed48c1383a138c4aec09c0002501c0680cc0c8e02e49c03d24903aa352e2a4260405330a24d83f41b1d21be9309924b1fc9185201a5240540b47550247e3828f0009152aa4a, 0x14491cb48c756ca6c0001c1fa1e8198191c05c9248363a40d04681d51a405330df4984c9259301449b140c748e647d480004aa9289a92230e9506e8d10d0379229852680e4f4148090034cba4e4886f1418b91762614dbd6, 0x6de0002536f6740012b0d1488b45c5a087d30a4f685083abb0c4ad1000129cdad1001315f1ad0000a4140a8f536a61500000940cc0e0191c05c93807a4920741a0fd51a405330df498971522461480681b1d22e298867a63, 0x11e6d4341443ce344c313649491207a524a66f1a32f85a40ea0600e7ac14c6304e4d46c540a8f520a816816b67c4f5689dc73c821ec4163da1420eac35d81b5688001a0958478481fe3a99d36f27656cbdbac73c0002539f, 0x542e89322f84a5031dc9de7765edafb7373c1cc9629756c9e49db3039cce8d51ac7e4d7c00048776e38bdb9e0001a0a21b54941a94eb2367c4f44435f6be000f39223b8779f99de0007a12a2450724d1271481baa8424049, 0x4f282612293312bb1688003d0938a440f0750300738b73c778ef0003d0528248484ac74c6f0681a2618cb9364949113200e5f01cc962976b29e538ac867673a0b1ed0a107561aee0dae7c0014a092120c21861bc1a0680dd, 0x6de588201ed0a0bc20e9890800018ab65132e7c00248132264001e84a89141c93449c520240dd11e510249b532e4d83424481e949299bc68cbe16903a818039eb05318c13968ba24c8d7d3bb9f3bc9c5ac96b2d44fdf42f3, 0x520a81680c92d64f4c72c8476101c729a1324ed5c320052100002453d04d4c39b50d079c6808e11e3fc750dd4ac124a214849c344cb9364884f59f16b19303c1d40c01c6f12906a4e2e7d8b93b2b6fbdd6238354fba32429, 0xb62e55b85b0001211ea9927600034048502a41433fb532140002454a84d01c9e82909386eaa109061c9a84911e1a0a225530c4d8f38d011c3446f40c4a503d2985318c138de3d668cbe16900e074b454fb5f4d46c540a8f, 0x9b93766dc928b40d0258fd06c9603487e4a29986fa4c48c93ca397108e514262a44e03a46e26c0fa9883e282264a1d2841f40e55e23c205c8814d383c04510a0eb5a38a5d5baa9a0009d66e1550ac2c15a95d0009d66e15d, 0x49124a44ab51261b1ad3752f0b44004dd9b524a6da484eb3703f0fd0960d92c04c49e51d380e90689986e04728aa9034a514d837d262460fa9685201a2e298867a630b64c943ab71302ee2d06e5345542b2e45340013acda, 0x88907cd08bb434c7e2c41d4806fd688d35b43ed7835f1c65e07b2fb1ee6552bb9a736de0e70e30003f5bcb9c3a03dc004da0e82219c3781ec3de3a0f6000c3cd6baf652221af80090c922494891261b1d1b752f0bc000486, 0x9b89d66ecdb9b52483f0fd0960d92c04c49e51d380e90689986e04728aa9034a514d837d262460fa9685201a2e298867a632d81906505b2bb0451507c5044c9258fe524a1cc1a859120d534a505341701fc5d04b08103857, 0x1f6a68373751c45d43a2fb4aeddccab97730dd8e70740003f5ccb773a0ddc00074110cddbb2570e8001869ad75eca444375001219244891ee258bc30d35aebd948885340026d4921c45d59b178001249d1b752ea3dc00486, 0x4e03a41a2661b811ca2aa40d2945360df4989183ea5a148068b8a6219e98cb606419416c3e28226492c7f29250e60d42c8906a9a52815d8228a87195f1ab16a0fa072ae2ca23c2063aad50285c34e9001e0228850756e1c5, 0xfc0d1330dc06a9446fa691fae18151ce5d90dc3720556eb5c6aa9a0010821721034e0026e0100230461022a8508790842e02200262a6d43d0a1f9a2a3e6f4c7180090d3713acdd9b69226d4920fc3f4258364b013127947, 0x4381710845a8531bd4d4461c4245baaed32ae197602a054002432489b52243718e584d04498f372cdd4004929b4a687110c88aa68004dd9b69203f2510689986fa465346557686e584adc588d55aea68004dd9b69d66e248, 0x72ad04498715feddc0043388b11914a05874a68002759bb36e494da9b80d0258fd06c96034a5109893ca3a700fc9986fa4c08ea91231451d23713607d1480689924b1fca494398350a968b8a6219e98c2dc2834e5d81aa69, 0x4d81f45201a26492c7f2924b45c5310cf4c65b0320ca0b60454398350a69cbb02a8bb0720b24044b1bc48a9a0dd1622d21a054002434929b4920714896ee1b8c73411e6435cb2fd1261b800486925369244891c4d007810d, 0xb9174488005aed3812b77000b61a78285340026ecdb9b49192895f1768710731f56e9002cc3a5b4b608a0f30009d66d4929b93766d8744550a10f04b1fa0d92c04c49e51d380340d29443f2661be93023aa448c514748dc, 0x2e298867a632d81906505b0e80453b07c5040d5462504550a10f02a34268a22c4694b29e5510c1232ae378f34208a02fc5d5b0ddc8682a0013766dcda4ec3f41b24f4b01a5289714a051c1a87e1223ce0d2235344356bb77, 0x84112c1c6ee0013b0f343882225c2947aa680041c82c8c47980088b11a52c0e81e7ac488004eb3726ecdb925368258fd06c9602624f28e9c01a0694a21f9330df49811d5224628a3a46e26c0fa2900d1324963f94925a, 0x1be9312307d4b42900d1714c433d3196c0c83282dbd38233413d8743e6244711a126492c7f29250e60d429763340453b07c5040d53f40e81e424fd1bc5350a1fe21e6ef1863786e360171d6b7539cb3a2f10d44c71da4811, 0x1b811ca2aa40d2945360df4989183ea5a148068b8a6219e98cb606419416d3b074054f4e089f39a02453d81198b31e664c89920a8004dc4eb3766dc929b41f87e84b06c9602624f28e9c0748344cc370239455481a528a6c, 0x68cd10868710011311ea317ac57c5db1f71c0020740f3d6de4004284ec1b9043756ea0021421c43312df82383dafba17a266ea0022ec4c47af59f3a0d0dc0026e2759bb36a494db0fc3f4258364b0131279474e03a41a266, 0xe20013acdd9b936e492489b49d87e84b06c960239450681a52884c49e51d3807e4cc37d262a448c3a46e26c0fa2900d1714c433d3193250e60c1aa1c8968f4b58c94708be323ee8348ecb10b18251c19732038a394bf071, 0x92536c3f0fd0960d92c04c49e51d380e90689986e04728aa9034a514d837d262460fa9685201a2e298867a632d81906505b0e838d3b07c5044c925c28454a69e9a7c3e6245f7a7e81d03c849fa378dd61837985ee3904071, 0x9b53726ecdb9240d0258fd06c9603487e4a29986fa4c48c93ca397108e514262a44e03a46e26c0fa9883e28226492c1ac618de6c1da1ce8bc8988b9c76926c00038e43884225c6147a5f80015f176c7c728009b89d66ecda, 0x9893ca3a701d20d1330dc08e515520694a29b06fa4c48c1f52d0a40345c5310cf4c65b0320ca0b61d071a760f8a089924b06af4d3e1f31229fa0740f2127e8de17e7f86c1082288bb1323023c89244d0d1c468c6c000275, 0x1d23713624c0fa2900d1714c433d318e54b416e2e87c5044c925a5006ac7c6ab46604094e22d259248026a038f48051bc3804a0026e42d834135162c286e298f6af709a0026e2759bb36a494db0541c50f07e1fa12c1b258, 0xc816e2eb770be8a0d822a43c1d071a760f8a089924b4a00d5fa9f399a2453f40e81e424de025130215e2b46074435698250009d66d4929b93766dbee7cefd43f0fd0960d9279474b01a5288344cc37d2304728a13152270, 0x9da529e94fcf7e6690d00038d3b1fb3f4f7cf9ccd12303d3f04d0009d6494dc9bb36e6d07e1fa12c1b24f28e96034a510689986fa4608e514262a44e03a46e26c4981f45201a2e298867a632d89686502a0e2841128e5, 0xf00013acdc2dc19866aba09a0026e2759bb36a494db0541c50f07e1fa12c1b25809893ca3a701d20d1330dc08e515520694a29b06fa4c48c1f52d0a40345c5310cf4c65b0320ca0b61d071a106ee0942690d81d02cf9825, 0x4d81f53107c50503a079bc7f82445201a19e98c9924b1fca494398350a9681aa6909b0143c08c25c50cb33812481acba3ae35eed18408821a0026e2ba0300c1893ae33c230002489241e0460b71882bdc097475c6bcd3329, 0x345c5310cf4c65b0320ca0b69d83a1f312303e073fc3f4436331a68528ca024814840940040f81c7e8fec0480a90cd30009b53726ecdb4eb2481a04b1fa0d92c0690fc945330df498919279472e211ca284c5489c0748dc, 0x2e298867a632d81906505b0e838d3b02a0e287812ca54fd33667cd000609400025818094004dc4eb3766d4929b6094d822a0541c50f07e1fa12c1b25809893ca3a701d20d1330dc08e515520694a29b06fa4c48c1f52d0a4, 0x19416c3a0e38501c5150110220001527c99a8a90f42821a00071a76818f4e52a2a4fd0a10f00399f340150009b89d66ecda92536c3f0fd0960d92c04c49e51d380e90689986e04728aa9034a514d837d262460fa9685201a, 0x7024903597475c6bdd6b0811002c002759b82049c82156a5f80027543c5b11517e0e20026e2759bb36a494db0fc3f4258364b0131279474e03a41a2661b811ca2aa40d2945360df4989183ea5a148068b8a6219e98cb6064, 0x49e51d3807e4cc37d262a448c3a46e26c0fa2900d1714c433d31a5a194190b607c5044c9258fe524a1cc1a8506a9a42d8744ec38c1282a3e624486a7e81f038de1fa02287838bfc2fd044059a709a686028781184b8a1966, 0x7b1058f6c188247d0fb4800171fc088a9054a623a84723ebd8150004903042380049434047025184c78150000906d54a13f04a000681d311c510cc31f604368088009b53766e4db4eb2487e84b06c960239450681a52884c, 0xd04889888c3e91fa3d8740e8000341222631fe3e0741180010320588e1e0000491a2120c3a4a11e838afa1c2760a9ec4164347b62ec4f4e68251dc3740e15e168b00e2ac8150004ea5543880048a1a091131494798cc1bc, 0x4d892c7f246148069491794b6b2c748009b8040080000d03786e9d311c3fc7524a09094e07c0c1830dc489eb8467b4df8dc5eeed05326458238c004923423700018749423c580715643040042d0f10dc3a20745307054800, 0x478839fe0508ba8245490d190a461b856182434004dc0ac158000683d0911250488ba94e060e3020a4d5286b14c3a59490d0001280e034066064701724e01e92481d51a970808fd06c749330df4984c94383850aa90980a2]
private def sub_c_0_1 : List Nat := [0x2be8709dbe80548f1fe0503784350d4123d6490644380e88a4239186041d0004da2304600018626c954240ff1d47a122295590a7d321c175ab2cba1240001244786830a4d42440c4a503d2985318c1382015f4384edf402a, 0x3cc6d5251e7294124342444a431a0640f4a614c270402be870281bc276fa01523c0e80fd39a9c81b17486a1a53ee69998f62581a938b130e8000dab5c74c4fc8680048a1244786830a4d4e988e81894a07a530a631827040, 0x53ed701900009037868a4549c1981903190a0c4004dc0cc198000683d0910a424e0d45d138aa56b20e8920002441a024134072954f414849c9101fa73538169ae2d553e0381d3336b29c42d00048a23c910484aa034cb948, 0xb40012a8f531ccf02d0004bc96dab84e0009792dba10800012286809223c99a542680e4f414849c1212a85381e6f129a52818318270402be870280744bafa1f7bf31b285c8f34b0b449018ad501c0e9d126456c1ccef075, 0x5401402e0500001219aacd4c81d4000482941253512c6b81d00008f3d0521271e7488954c38482661a0daa4a1aa96c78a5381e94a0600e074100273b95f09c535286716dd141a6454016936bf317c17904a5d21eab545888, 0x294120a4a541aa3c52da524ba1d08785a4a70314e8750a0d70b596a700f053213f2263181592417c17904ae95a6a993c990120f14280004aa344242450d09b62f18e598cd02f9c78de490000d109017139c5d18c00068848, 0x1762d815a9c0b2f15530900560002408f266928c3868288124069973cc6605c8d51e21d129a520561a94517d2d5175cd113056000340480e81d415ae76b8a3c1580026623ca20491fe4c40698436a798cc1874944d01c868, 0x9b446c298000729509a2d56960c4188009b737570032000914341330729509a40f37894d2905306416815be87de448282d56960c41580047085deb0500004cd2aa4a26a61c341494a81202d25b1e294d2925d21e141418b9, 0x7a503cde2538180c93885a4ba8250713b0e843c152cb54a8f05497a14c1d55930a020168002752961d4002542680e522a4e1a2379a4ad30500a6378740001a01ca5426812129a527d0fbc9d8508080c429ad46949902d000, 0x30a4d4c31360569d85ca724a4f690e25d27683904c0c0b403939bd281e6f12982a50c8f054bad0eaa4d324373d70e0640e359086815000090158608750009143404830e23d22133294a85251e84a40aded21c4ec9c85ca73, 0x5443da4a761729c90e25d2768260605a01c9cde9286152eb43aa6486e244f5c38190b214b91327f08e2f0c13902a40040e34c7b5f80c10001a03a8a614c0007ec2d0f081e15c2e390298002453d023d251870d03fc75048, 0x152000999344a89143408f49461c2402b4ec9cc5ca72412949ed20e81e6f12982a21ed245321c4ba4ec54c377b1058f68a60007a047a4a30e4cc9a25448a3fc7518526a6189b0483cc660da8681bd03cde2534a40aded20e, 0x68a342625c1469986fa4619e0d532aa4148069318a248e364150c756c29800048054a6c310009b81881500048a1a12518711e340470484a40aded21c4ec9c85cc0f37894d2e82a1e22991e27804a2a58f25904a0002536d, 0x3aa352e2a42029986fa461480d43cb4a790299400e30003f43f0191c05c83d24906c7481a8342469840ea8d09897051a661be9949924b2602893647214d1d23991f14c0003f0191c05c83d2614923f41b12303a748b8a62, 0xea836180250001a0c39351ba610c324530a4edf386222446cf6a067b10d94323a0eafc21812435489d06b32522224a58001802fe1812400104a12a0b236001228de0d0734e74752240002501c0f40cc0c8e02e492538034, 0x134669966000fa26f0f38388a42d47f8fc7d1f13f841a554001f63e48c63f05a0009fe5d82b0001a12298749423ca424e09094a07a533780ad3b3da4e62e53921c0b40e812be87defcc3113b7ce38c8911b3d652e23c23, 0x1a21201282b9bc975f3bd67d0fbc8d8bb2be870318502aaa6d19a7318d01d0d4cd4f65ea684d22fb3526a8500013626b97d0013660917a000fa26f3ef474f59f382b94aa61ffa7c99a9ecaa9e940cfc21b2272cd35e6a955, 0x7cef590721b84269c0022841d3791e9a684b0dd1346f4130820fa0734c0011420e05737a5287883507d18209839334f4bf634c001071a17bd3413d9a10008a104ccd3066840046f99e89a68cd79a7358c180026a61c47849, 0x99a2f8b085e570778002752c25840049233e67c004cd7ea6980002b9bd29507228342698d807883e82666c2e7ec7a4d080030e4d42488f1a023914163180838d7c2544d1bd04c1f40e2c8abb1b360000d3a3c47b0dcd7800, 0x43485a0517a3785f5283f57be2f8b085e33eeb53208827eae0ef00099a9ee6acd09a5351280007bc9ee6841f8401e103c3749e0006f0681ba3fc751b530e928478487d009415cc5976871043f037a67dd6a641104fd4bbde, 0x902f8b085e5709440045d84086a0f87840f0dd2780098b2ed043f04228650ac833bc0001282b9bc1411ebe834269904a7c3bc140002a10d0914c388f1ba3fc750484946d412cde0a06c51ebe8342fb91c9de05717527a17, 0x1201ad2d1dc3c09f93f9702d12094badf32c9640739e0a0000253684fe000253924fc000253644b40006884830e92847825056140fd1fb8209ee66cde4f8942684d72fa5e8ef45d49e828318c72d2945fc25800061d2508f, 0x3c000118a1d8fc658004de94a7a42d41c2d00010e2087acfc0fd952000510c38d11ba239252443ce4892b0d009223d2a8483d009415cde98b2ec281523f47ee084cd4b09cc5ca72412fa1f78630c48e9092987e0a1104314, 0x514000341222620965dcc59bc1411e152838fbe52ca69532b25702b4f884a3b80b9752e65c2588109600027c4f69614047f8fc7d1fc21f9af354b34360f081e17a580012bd402800012c258a800012ca59cb54b000116996, 0x52e00e681520001206898749423c12cde0c60aca92094f831cb4a512a40006898749423c240259bc18c2823c0573165dbef474548b43f03c096063969466a5e042508ba9ee6bcd044ef9d451fa83afe105152000f9e139ec, 0x75a1cc95850620a98720e100136a490e10a0000989220d009652cbb98b37a534a90572b257050478549f425d3f47ee00c1099a9ed04cd082f2c805a808ff1f915825000344c3a4a11e1201282b9bc18ca94cd99ef9063969, 0x39d11e1021c8287ba00bdd23e44da91c1000f7cef1520003783412230a4d46e9b52623fc75048488fa012c0e9bd0011e25d39c0ad3e4c5977296534a99592b93dcd082f2c805a808ff1f915c018e82b5421c155e9c49bb80, 0x29093a6f1ce4793165d91f6a43c47abcf4b210956a9500109e0a20e5260002418749423c2b0b00e2acd458000d0798cc2542689e600bdd23e86889b524b00006f0683cc6612a13404b03a52bdc2a47a53cbe89bd0011e25d, 0x88ead02b29a0008710d45d4b000015ca57b89ee6844783a7a43c3f084e89ce080030e928478481bc1a012c0e9bcfa2000be2c21791e1ce4ba385ee27938296145a933dd0e14aa1c435174708000d0378f31982685252a048, 0x1be9a40f07f26eac00f00048a1a0f31984a84d24282b3829620a29a860829131c722f07a6827b80c904e89216aa7040007e032380b908d0f49247e836246074e91714c40d1469014cc37d230cf4984005201a4c681c59157, 0x46670642cc59771750e2087ad051f81ee162805029a07f0f75eaa2638e45c0f07f758b18098555bab788f05500037834254268798cc1ce6a847c3f8000f41f80c8e02e40d1248fd06c48d3081d51a1312e0a34cc28923835, 0x4f6154001ee402f5a03a1c4f7082682ba000fde0702b7cf09cf72057f0829ee41d4f73415980011e928c38481a26149a8dd542914f31980d03fc7518626c7a1271340724cc12c0e9bc3851e8630569f0639694a2fddf7a3a, 0x4a84d0e39176a8acc0022744d1a4e08008030291a0e10000960702b0ab336678039a0154000d109061d2508f04b03815a7c9bd29470a3d0c631cb4a517defdd1d23390a7042aab344e899f83f83d2aea0a21c417081ee4d0, 0x3ee8b60e21c8347040024a30e23cf31980d03789a1494a8120a424e0aa9c85ca7304b03a6f4c5976f91f5bf40c4849f44008128f0e72364baa4c709ee87047d1a1c15671bce43541e83d5e8a59084aac7080048a1a0f3198, 0x7de3840004849461c47922262914341e63309509a0554e42e53982581d37870a097d0fbdfba3d0c48e9093fd7fe02a42c0880c02d209d12428d1ff1c13dd0c1131c722ed540500094a7a66f414382870f941c3820023fc7e, 0x2609b09924b1fc0d5460793de7f2139c17ec8f0d8be535417d04473390aea0e0dc7646fd97259750f01370ed5b0704004da1da3b4002294428963f2ba000fd6081fa3820002408f49461c2a8b94e49cc0507584801d04a12, 0x2e29881a28d2029986fa4619e930800a403498c512470ac2c038cd0382f5d398b94e4ac8e08000fc0647017211a1e9248fd06c48c0e9d22e29881a28d2029986fa4619e930800a403498c5124716015a064de977295faa6d, 0x2000013687e032380b908d0f49247e836246074e91714c40d1469014cc37d230cf4984005201a4c628923c0c7eb2ece080385a81c591573df0b9eba081729c98c90000103015ccf0fc0647017211a1e9248fd06c48c0e9d2, 0xc48f5fbcc5977296534a99592ba59436018a003c00b8ff1fa1a22b45a87e1abf83dcf9deb227438fc20e1e90180002424a30e23c2aa721729cc12c0e9bc0283a8e10c4fa104900800028000de0d08f0e729320081d1442e, 0x246088118220001280e0340f40cc0c8e02e49253801d51a4047e8363a45c5312661be9192607c5040d45126949a08810c470440026e02104200047a4a30e1203412226215412c0e05602a66a097de849f44de4749cc5ca72, 0x7a0750481fe4c5220e10ea494083b32f64e5c2b0a200494004923464e4002440903fc98a551c21d5592c12001cd7638531c4940027524a400000684946d411081046ac8708004ea4e4118001fa1e83f0191c05c924836, 0x7cef590e20b839061169a30003446ea4a30a4d498848488798cc0ff1d49509a13311e6d4708759bc1894c2840c68f415ccd98b2ee529250da2c5c2c302f64a513117766d50cc8d9756d809b8e1001248cc9990009d494929, 0xaa0960702b01533504be89bcfbd1d23d7ef294d1c2782889d0e3f03d3070799f245b1f8d180009023d2518748a1a06f02581d378e70551729c93980c0ea0ac054cd412fa1f7a3a47afde528e138e721fc4307e0814f71e9, 0x9bc1541580a99a825f423d574f9dfb9a37a8704060634e42e539cc59762c4f71257f071d5d00009023d2518704a1560702b01533504bf79bcfa11e9a37a87045ca724e60303aa26416fe2183d63dcae80042782882ce0800, 0x30a914340dd09034447a4a30e096074a59773166f02b0aa9cc5ca7201533504be87ee8f431862530a1006075346f50e0aba86071d051251c304d6688957eca00700a00092052acd000928c388f090344c293548a1a012c0e, 0x510470481a079ce9a564aa94a62ca5014fc0fdbe02b2c6c390990aa3b4edb411c263470800094e8070800094db02a800014f5d044231e70710545544209400226014f5e1120a842f80f628a7dc8e0060003d0618c2136, 0x9592b812bf03f6f81053e1832384fbcaf8ec030001d311c94a62cbb94a384ba8b316ebfd8210a1c20026d10a214001240b716e000680dd4aa2392b1d3090c653ba0861438892aff6821c8ba8009245d4928009b5248710e2, 0x8531bd8da3d132219eb05541646ceb3e039c424de3c66943e0128007de029eb80c8dd0c10120786289df72529773790441c442658060003cc660c393509223c053d744c45c0620240e2c8abbee4a52965dcc59bd29a54a3a, 0x65cc813507213221859b7f6de1a9388f85ecc4c6a18d000f9deb20b21400079a0c4370a5eb23d1c20009a98511e124a208e3ce6d5250d0290378f31980d09152a134090031fc1ee8dc81458bef014f5d012072aefb913962, 0x4d4c28dd09251006205162fbc053d77f07b812891837084708dc2148e1f716231a89c1280026a61c4784948a610c30d011c79cdaa4a1fe4c52b068488120cc1447f0029eba3d9bd038de3db4a7030b58c98dd1be3223b, 0x94a6f4c5976029ebc21824f820c2073f68b60e1a34108e9f8238000820129a3000fc1f4a1146d20c12800014f5df780c40a0951318d4a47ba5dcc59bcf851d20a843049f041840e7ed16bf0838820060007dcf9d1c18d, 0x4ef1bd6f3f95745842f21e812680a623a7551dc0f96e0ccb88d00004ea5b8b700082a8f60a3d63f67b1f842147485641a114652ede92de00012447cde98a81cababa419071109965aa000c3a4a11e3404746f17c5858daba, 0x2c2879859265750256f023762e114f9a00012ca1da803eb1f56f00011e120c3a4a4751dcb706619aae55d0000d09149a9851baa84248ff1d423c242529bc029eb80c1628151c1ee7c28296ac1b462fb509a1a3892ec79a0c, 0x3f67a5f044751708a0da0a1e70c5062d50006149aa450d03746884830e9284794a0926d4750ff262955294c5977296534a99592b815cde018029eb8b140a7b9f0a38414711f6a135ab06d189a01b87c2083f999a6a82f8be, 0x30e680060be2c21796aa5294a029ebbf05c111e18a8b84506d052424840025dcc594b29a54cac95d0a5188f347a8e908c8395f211212368ecf520928a3ff0c620a2248400103a063fb08a10c8390884d700004a5294053d7, 0xc68f662cbb3548a1042e040e81a110e6842398002450d1295051c4435098732951cc0006e9463ce4d01c8483cc034c24261b881985b61126d6c7a2dd1f0399e00e600092049893000029ebc471e6a2e0dae000012047a4a, 0xf2978ee33b6e6639700009245ccb98000d09146e9b51d43fc98a55015084e220a83694a62cbb94b29a54cac95cf5e054107f284d064091e6b786e023762e114fa950003452518711e1206e80c0bc5845f1a0014f5d294de, 0x3547210618e60e2b40004a98a0cc0e0191c05c93807a4920d00ea8d2023f41b1d24cc37d2613250e0e03c8502e6b81c698e6e6cd13718e0001281981c032380b92700f49241a01d51a4047e8363a49986fa4c264a1c1c130, 0x9223c0600a484398ab8ad8368785680049461c2414a11e5102480c0bc5845f1a04a5294053d7298498ab95684506e10a0a15a7a6188f34182b40018526a2386814849c374340de09002a10a5298b2ed4a8ad55ec580f83a, 0x420012aa441fe3a8daa4a506a7c93bb16142049e000294124da9311fe3a92a926046e11d8a9f24c0026e2750484f0422b61cc000c3a4a090124479a04a53780600a7ae2f8b085e5aa2b51d3f01cc55e0da3143cae856800, 0x3cc9509a00a7ae94a6f0631cd06e5dca51e6370f82068208e0fba1a2264989e14c314df19d9bb20ed4c838000903fc989b5494085c22b41025300004a0380d4198191c00d03d1724929c00ea8d2029986f8a24d20842b384, 0x244054291831be10a0a182001142268de41c000d109061d2508f0d0029eba529773166f02b0c668056ccd7c831cb4a9a84506d18a2a900014049074111bdfb20a3f6f8056800090345251b51ba660a50ff262958e9a45, 0x4a8520da9bc3547210422569315c7a0d73e8f1e1d9d66b6e90119a0000914341e63309509a1c722ed24c50001bc914342542682b40610734c0ae07c0e378029eda537aef9d1ea6d1827210434982c3d503421388869a30c1, 0x4945212700a8362445680c7ae9b4839a605703e072537b66f060c22162816108e11b862a379aa390821129a069315c6522a3e09087a1f458f090bf03c748304004dc0c8908002752d87c0002451ba1a06f13409023c99949, 0x9286f18726a1244786848a9509a0dd090958e988e4aa178b08be014f5d141c87ce8f46496b9bcae207c0e4a6f6df902a378d25041aa5303d5882814d4d0980a832fc0012298526a374340de4a84d0c388f0906189b1b5, 0x9223c6808e014f5c060ad18281c591572fc41df3a3d1925ad8e00c00061d2508f1a02385f1612fcc6cbf00030e928478ad018029eb8c117c584bf1a07ce4291342140d0c5028c100061c9a84911e3404723d1925ad901a0, 0x6c46ac001fd46c8ea41a6e000029eb8c18363ccbf23d35ef9deb20545108a18a0d35e000054de852f6d0417e00061c9a84911e3404720716455c56be718058d1431b182000c393509223c6808e47a324b5b1c15a000c3935, 0x61c9a84911e340470c02c6c814a8001ba378c39440926149a86848a120c21864a84d1509e6330518053d71826bd03421019094488dc47a739373e77acfc06021a2bc7a5f0c5c84503929a861626f14a32d6944e4d591f, 0x45e8ed4d44f4367153bc5324cad89e2b80001f83d0191c05c9248fd06c48c1a26103aa342625c1460d5330df4caa91230a40344c05126c3a44c9258fe524a1c1c285754df0ba2b6000914341e63309509a21a38844da329a, 0x1826bd03425842ae1143e734cfd51ead51925ad1d82b05407929bdb5348222781e0009e22f2d500061d2508f48a3786e868014f5c60a6d35e81a1080c857094488dc8371bcd5cde8c303207c0e4a6f6c639694546f14abe7, 0x4750ba331fe03c00103a6d82d08e0e23a40b096159e03fd199700004da029eba0d434fe237a0f1e70722aa1d3e91fd5c000014f5df798d01906e17a0640a3ce114302fc8351ebd634c000c393509223c240684da030053d7, 0x1a21244780a7af37831cc597607903957570fbd1d3f04107820e2b800023c241222c217972b6b07aae00000c03c94815ccd7e87e8fdc1003c000c393509223d3680c014f5c0f3ef7ee634d320716455c56bd6570b80bf20f, 0x8faae0004808f68f95c0001bc914341e63304d02413311e5252a1e74a53165dca594d2a6564ae014f5e6f23d056078061ec3f47ee6bc25470f86084d54a0738e21134349ecb33525bc3e06cbcf3b8ae20dc2f43c8e000048, 0x9285c0af5f6cb0710af000920578af000928c39332680e4e988e18e30d4c0c45bc36d829165bac11140db000510cc0d011c374740db642c44d50db00136a490e81d0000cc1333a62388e11a60ab7800248188310002b8, 0x98b37a534a90572b2572387cafb1fb8be2c22be0da0716455d8da083c1070578001a2928c384826623ca20dd3d0178b08be46c18d1ea1e4631dd5c4af1b6944b48d92cea613e2ad5083d4720af572c440c0af0013700c018, 0x1b7315683f122c94cdea946949448e11a186311828db001315f5116000798cc06848a9509a0af014f5d1ebe7450fc06089135e6acf4c6981f03929a413a2484de34b1b60012518726a124478d011c0780600a7ae94a52cbb, 0x41efc0de967212d291c11c1b60009a04848a1a0a4a54290939eb3e7014d2818b4b1f0745e4469074835f0a38000029f0bf841a59c000d11bc1a024254268660999873a62391b1ce15e029eba3d7ce18c0f00c1828a20dbf0, 0x18e30d4c2320a631182853000798cc06848a4d024133292950a424e15ef59f380c014f5df7c6d34c59d01109378d287c11e7900c41d11c000378341e64a84d0cc1ce15e029eba3d7acf9c062361b6fbdfbc6d34c80903c1c, 0x3c030e70db7d8470608be2c2179140918368795d4830a694c84cc535e6acf4bf90a6000688480d05109a03926623c2f1610c68f42981f270b51708d90a6000688681bc1212a134266928c39d311c73831a3d528d292891a, 0x3d03fc750af03c030053d747a18df3bd60a6f948d87840c814ab41c41f0c5068bf7c3089489bc1643042b31b7de4704892a4047f844b7f80eb10ba01375814c0027527c244000de30e928478480d0798cc0af014f5d1ebe7, 0x902bc0f00c014f5c29cde81f039299bc18881d0342f84b0854d0db1925ad3c25105414c002450d0798cc25426869e279cd23ed286d8009bd0721497e7e4fcd140c4000344a206830e4d4240d011c6d4a504948a61498a44, 0x84686906c558627d10ec7f0180010da0f8aafc0fb0db0002bc0601e8da69903c162fc078002450d061d2508f9bd03a079bc4a614c5781e018029eb8c117c5860da25852681033d684b0850d0db03c0003424530e4d42488f, 0x13702c0580009d4b011c0009d4a70c1000129b88af00135dfb8530008f51881e32d1f9f82293e4fec0f0003e87da3fbf043a078000de0d0029eb80c15e14c0f23d462f9deb41b40e305f7bf78da59c8e23a39d095028db, 0x623389f0001a2660f32451bc1a0a21342665252a24e29061c9a84911e488240d08386f084a3a0c68f4b41ed8190960c1ce534579a52948bb15c7c11e7902401d1d9062338b8214550198234778ca2bc6091c5beb842c12a, 0x2469992e1d40d2380e91470989c01a8df4caa91230a22609b03e8a40345c5310cf4c691e3f47b0167c1210ca4550d8aec22860834a7000330799228682684cca4a54090521271d311c61c9a9bc212d287c11e7902401d2fa, 0x26a23c91048290340a20498386f084a3a0c68f5f81683db032129ce694a507c11e7902401d03119c5c15406608d19a42c7742d1762b9f43b30605795e1824716fae10b01180029184c834b000084f0500d8344fa3f425836, 0x1d47a14300a7b7030063d747b09e0a1677ee73a129eb8dafbd1d01e08c6aa0e1bc21218d4d15e8baa4444b321322cde194b1f0048122d4754038578009b8090120009b8048090001a2660f32451bc1a09a13329295127187, 0x1ba378c2a453086192aa563a62383400a7ae8f5f780c84f050b3a3a7ee4f8e74253d658044c6d03c118d51097b6a1857b32166cc14fa5b676bdc35046000344cc1e61ba37834144092914c29863ce034c204836a4d01c8ff, 0x2ce6f084bef47418cf69eb27c582181cc0aed2c8e90b5b214c000de0d04c44780a7ae0311ec2782859df7a3a7ef1b40f0532544f8e74253d6538234a597729a5482b2ab2b119cae810a0266a7b4a12ca6a96608c000cc1e6, 0x60a32829800330799228de0d04d024133292950a424e014f5c0623d84f050b3bef474fde3681e3784260e0463e915e3d20d42c14e129ce6943e08f3c80620e8230003301a1228d1090950f31332680e40600a7ae8f613c14, 0x3fc2c18dc668ee470652422ba118002451bc1a09a1e62665252a14849c4d4241983a6238c3a4a018029eba3d8281190dc272cefbd1d3f78da078de10939cd287c11f23cf204803a0623395406690b1dd0b2918307d08cc56, 0x37807829c12830738fa34a9003e08f1197900e8188ce2e0c85828bd03c000f69eb86214c0018526a3404708f090928c380a7aefbd1d00c47b09e0a1677ef1b40f04643683df805384a7b4f5c478830c4fa20d17f15611071, 0x23e946130c73d70da10a8b0620000600a7ae8f60a4272ce078fd3e07ee7040f000288799228de0d04d0241333305252a14849c61c9a84911e340e988e494029ebbef4740311ec2782859c2310a44e898b13e07e11ba37909, 0x112f21e71d508c000053d747a030e0be084e8980f228063048f5853862fc11d2009067f5194320620006893511e125228de0d09509a0483cc660c3a4a014f5d1e80c382f80de1093f407a139070bc898b18c00c6739a5294, 0x18029eba3d84e079144140c6705133e006303df0bf97ccfb6528ba42c7ecde99f2d07a4d4431754098e184639c47da50af790f24f28310001e457aa315e0026d0eb15e000c31360d012122985292950f3ca5824b20df259, 0xd0798cc1340905252a148018029eba3d84e079144140c703df0ca54342e906bf97ccfb4fd9bd33e5a0f4a163510c5d5026386118e711f6942bde43c93ca1180018526a375508ff1d4345228de0d0798cc1340905252a148, 0x3e88b64045643c7c065242856574608001a24d4478491bc4d12a2450d0660f304830e928231fa378029eba3d212739a511f5280321381e45058c600638df0982f2513d631e10c365163040018526a375508ff1d4345228de, 0x8327d1114551d717a1b05e5163ac0013509223cc3a4a018029eba3d84e078b18c018e5a51543d0e22c18d0eb0009146f0684a84d0f319811e1212518708c6f0849fa0620780600a7ae8f60a42739cd288f8c141aa460c421, 0x40120cfea32864304000d126a120c313630e92823031018029eba3d84e079140c00c6306129eb1d71bc29c310bcfc16523a40031e41a9846414c0013530e23c2484808c0c460c253d6030053d747b09c0f16318105106c22, 0x26c488241b5062030053d747b09c0f163180118fd10937814d4d0c184a739a52941f047de44133acf381108258a1042f36b85608c1180033079922868018029eba3d82814d0d8463f46f084a9a84e079141eb8467b5f823a, 0x620d784c831000798cc2450d09509a01e9bd03a079bc4a69488f9cd69408c0000c014f5d1ec2782807914031047039f03e57d92950da367e07a60e0f33e48b63f01e0004d4c388f0923789a1e6330520a4a540d0914c2986, 0x1a2521271333ce9509a245014f5c0f4750545a463cde4a4fec0641484f03a079bc7b694e0b3d889e7b50d0ba41b06210b1e8c87d0fb0572b48a0d63ef7e68123d216062b516cb0101e0e88584069670c0780009079c7c281, 0x8e8fecb583a0540e8004db9bab981d00088511221a050460000f4de81d03c0600a7af09e0a0238ea03d07c297d319018a0d3e87da4045645403c0021c436f820c1ed0620003424a30e23cc29351a012024aa107274c470dd, 0x292950241485421a06e80a7ae03d3c02a4765ac6481e9bd03a079bc7b694d2940c0190691622f8371554d44f827158e2a7768cad9d50f11a8a0c073c561c240eb1d935c0b1df2d00745f86e00e000124478480461c42b298, 0x5680c40000f4769e00f4de81d03d2900a7af0a5f4c643da0b10d20d830635f71f43ec85a404794540b00001e7d30a407a3b4f137a0740f014f5e278313e87da404564540b00024526a61c478491bc4d07f8ea3305112a9e8, 0x8304ec2b9f43ec4a24003a83a3995b37c4b663180b4323203c0008f30e928388b05680e8001350923442408f30e9281600a7ae03d3c02a4765ac6481e9bcf6e07252018635f93ef4109460b3d889f0b4f6a1a84215c388b0, 0x532a0c598846f8c553880f0000380780e0000b01880f44e03c0024530e23cc29351a2120a504936a928340ff262910472563a6660053d701e9e01523b2d63240f4de81d03cde3db8180b018a2841f059ec44f3da8685d42f, 0x314324b5a997df1bc5996164003c002450d03789a18726a23c999494a8510248484aa6d5250ff2629100701e9bd03a079bc014f6d29a52818031eba2739109cc6bf2692324b5bef4103d06bc167b0f1cf6890824868af45d, 0x81c03e1283182cf60f680f00003807c250580280f4de7b69490420f7e40c40001e9bd03a14be93da0b0002450d0510c3935092120478d011c0380f4de81d03cde00a7b694d2900c7ae03e14be93db0488d9c1436578c6bf2, 0x3da820623f2448030002450d0029eb81e9bc94807bd60190691780e81d03cde25384b0490629a8ac8ba32226314038002450d0029eb81e9bc94807bd60190691780e81d03cde25382c7b60929a89f159170310000380f4de, 0x818544100ac03cfc9042767b49d10dc5b03c0011420f44f1b5ed20803c0004780a2a203c000480140800700030e029250ac0180000501e9bc949ed80c7b0fa5043f27e68a00500001803e0d00a03d379edc0e4a40c40702c, 0x4109b663c2a991326660468da8322697a4e85f5280310000286884830e928479510402b02f8be2c2abc230000143442418749423ca88201589d93a45b82a830f546285a17c5f16155e0c40000a3f80b00018749423c05048, 0x87247ce6b520a6000c3a4a0146149a8d011c12447cde7b0fa40f40c2a22b0fd1ec8040c51420f44f0511d8c88c4c5cb583100061d2500a30a4d46808e09223c244de7b0fa40f1fa8047b2061510402b14523b190c5cb5831, 0x660f31171880006f0683903040018749423c050480d0378f3198062fa5ec4de818544100ac7e2f95042767b29d10d9c58b844c298530004d12a2450d0660f30534770e50290c37cd38298003cc661228684a84d20a205, 0xd06fc950009bd03214c1603c0b01885344e305063d94109b42346e1884761ca3b23c4a89f0530004d12a35427c0003424539a4a8001983cc47c8f00040a3ac8591723a0009a25469e45c002450d06f885800330798860eb, 0x3e25540000a3d45380014409261c9a8480d00293c16a1920a85614b0001e83f0191c05c930a491fa0d89181d3a45c53103451a1312e0a34cc37d230cf06a995520a403498c512472a2080562b0158000249442d44f8000de, 0x1feed0d780028cd8cd58001ba6a8d50003d0054d3800090990d30009b7375719960001206885f0be000cc1441ac3580041a9bd0300780e01904e13438414538aac1f7b059c0f4552d45f80000a3f05a8000484e859c0000a, 0x4b271c0008f09258cb180026a6145f8bf000f9df7235356000bf3e98c8555130c43370e08e97e0001a1229c7336000952069bd0300780e44e304bf11d1ac31231be60be1197099685a698d39aa29c6adb01af3365f8000ea, 0x27d37a0614b8348b0bf415850841143d80587b4d5bec39a00029a068288ed3c13e9bd030a5c1a4585f80700c7d3190161553db0a1f61ab52a2fcb19c7390730209c8000120910410820006833a3980009b18657c72000048, 0x18e0026f3d806286df8bd94107200005340d37a0600f01c0320a41a4769e09f14b4585f8e41cd29c5560fbd8063008b381e7e2fb0b51f74108022845543a7523d17e00084cea1d40008d0ffc133a8000e405340d0511da78]
private def sub_c_0_2 : List Nat := [0x40d37a0600f01c030e402c2aa7b40f3ec3568a21414b3a91323a9122ce478fc422860834e40003307989a2450d0794fc00006a6f8863503ca000639cd0542b0ea0000141a0560ac0001201502a00023cb49cd000928c38c7, 0xa681a6f40c390fa4161553dafb0d5a003f652cea1fe8ea4490e11e4687e234c2241a72000053390fa4f6bec4000b0d59552fc81a6f40c01e0380614b3a91323a9122ce4791a1f88d3089069fe0010561420e3f6000bf053, 0x30e4d45d8bb00072029a069bd0300780e01852cea4278ea449139fe23c7e0890003905f829a069bd0300780e0188720a94b3a909e3a91241e7f88f1f84480009a987092120a21fe3fc001131628df0c06005e55e7f80017e, 0x46a001251b51102200013530a2e85d00011c3418ba240005f829a069bd0300780e018891ec1ed2250561416717657d49a583fc4f81fa25224000680486262a52ca250001209103f07e0009b1865787f80004911e57caf800, 0x2fc00214be92aa448004de81803c0700c0a68189517e390448aabd87d20c50e21b44f09d1da7827c52e2722417471c441fe46a0991c1d779414c0012201475ceb80049c5201f2380003446f02604c0006823546a00025367, 0x30c611922ad0001203987300137a0614e046038061551b8fa60126503c254fd2993fc8e154000308035dfa9900061c9109512a000c3184656994000dd1b8370002a11ba6a12c80084f05107a52000028f79c8001059ec155, 0x4db030c785826e659660911e8de848800090b756e8000380d0198191c05c84687a49207546a5c2023f41b1d24cc37d2613250e0e1338351449a53698f0b0df4cb0915ba000988ff70eb140004815eaf8002443d05d15d000, 0x29c03c0700c43886d2cc5b89d0745d2a88520790402c804890fd07338e220ff2ad46a0995d2be58ab7448891000120488910000701a033032380b908d0f49240ea8d4b84047e8363a49986fa4c264a1c1c26706a28934cc5, 0xd07149b8000903442e05c00137a061122fc078e42522962444880027c9e11d9129bd030a705301e0380609103d07e0d16a2ce8b22ac7e89c4dc488009bd0300f20c0590ae010463f47de36bec43a85509c7a26e0026f40c, 0x5a456c2e88755e1740024530a21c438000901742e80011e56cad8004a8525e3ad200079cee1dc00079d442cc000950a4bc5550000340de37a8d400133014420840000724d1691c5000660f31132260009a987198330000de, 0x51a9712f9014cc37d230a406ad25e38af15e00084aac38a43c3a2d20bc1d0000480bc17800039268b4d6900026643c8780048a1a0de2ac000660f31092120001600c01c03cb3a76226828e2bec57c4211aaa8598771572ac, 0x19888df91ab0baf543a3ec18866c579b822e3b481ad238ab4c8b8000903c5698004a8525e62d20007988190300079c768ed000378dc1b800066c6218a15eaf8ee2a815e000240af15e0000e07a066064701724922341a01d, 0x9b5248738e7000a84d99b3000a84d71ae000618c232f5c0000051f95bc000989220d002c058001ba9dd6e80026a614588b10002460ac28420871f482c7ac8ee3243885337a0600c01c03cb3a760b814e22c1a4590621f937, 0x586ae6f3f2438f591dc3822e2c63213e0a7116148dc8180300700f2ce9d96e85c4590621f937016b786647b900175703d535c6cc7387428cfb06a8af38a6e0dd90369a174002453766ec0008f2663546a80028cd88a3000, 0x28650c000492944bc97800092550aa00001e038060ce2e0199589ae00023c249702e00003424539e5180000e018fb10fc7919c198819030004d8c32c0206000240660cc0009a98719c3380000a3e63300009182b0a1083e9, 0x286c24aa0180007a0cf1540003a87fbb8286000da8300600026e030060000f4018030000aa12f2866ccc112d0eec34978004949103b8770009109692d0009d49692d000910f4182304000988ff7146cc001b528650c00275, 0x1230550e428420fa4163d64770e08b8b18c84f93c05388b0a46e4de8180300700f2ce9d96e85c7dc6ad01a0190a176298cc87e40cfb0748f500ca31ae25e060180b7158ca4d38180004d4628300003300780e018ac40c030, 0x18f5a2582c2cefa610a0c85e119144600600002989188b37a0600f01c0320ac2843884214be91b80b1eb23b27d0e232117162061130bf52a58d578300e671c2085d0e8060002566de1d0000482f617400186308cb418000, 0xb2164004de81803c0700c17457d5722507e2fc003d805937a0600f01c031eb3e73f67522616784242a17a2806058e30aaf0bc1d00013530e3001800012214e6f40c03052cea0300300001821c437084180009bd0300780e, 0x2066bcd50826583b00018548a2084100011c74d819030004cc478d71ae000240f81f0000c38b616c000680a91520020aaf88501641f82c1aa56d709a634e6bcdc2a818031476000014488998ec18a0009a25468c30000048, 0x130f60164de81803c0700c152b7c7c1c734c69d8a9af2c635c413f2206cb0d51030006152288510a000c39221302600025550645c0042882af60164169bd0300780e0180fc2c8ec44a2a45b0f838eabd5e9631ae698d3bf2, 0x55c354ad9c557c1044db651f071c97818000238e9b0125e0009118713626c002af62a104e3b650820020a8bf1d937a0600c01c03cb3a7685045c4c0b610a40c6a95b1ecc548180048879d251b53cc5207b0f60010a20a8b6, 0x2b9090bf3463b00008e1a0c505f80049461c5c8ae001022032361220004784901454c3a0000144d4c38ae0a6000340de39c104004de8180300700f0a62462281882cf606e02c0e88ed3c13e2970e227c158502fc76103, 0x68d0c97b000238e9af92c2000a18d742017c5faa6130af8a59530003412d14b000abc9785f286000230ec2064bc9f0001a02398b12f00023cb0903000928c38be1d80003a02c0a606206410977314fd0911d8549ee091, 0x49c520211ab0001a011022000a84ce19c0003446e81633c000240720e400047a722f60000c23c4ba1d0160531220386b8b655c2fc2e0d70000611e25d0a60b03a09127c9b4071674ec50c6b9537e05855f17b17e52c4c0d7, 0xe80b029a930822b0cf308574670d782239e80daf2be3543911299c00074d2b33d44a000f3b9f4060020a95f1aa5ec0c23c850a4c208f83566ba1c2f8366814589cf39e0009b18658673c000684f26cc001344a8d48d7000, 0x585ec4dc0c820548fd3dc136002144152b60611e25d0e80b02980e136abc9785f1360000742882a56c6a8184789743a02c0a626c5b19c38ed955f1cf54a1704d80011c74d7b9cf0010a07626d82a2d84d8722b60611e25d, 0x896360d72f836667112bdf8ba038429fe54a7b20c22d3ea41a2a22c0c026c004dc0c018000039268b7116000330418830001ae5ed3b0184789741621004afc10ca250000e49a2db338000a21981b0360000184790561425d, 0x1c750b3c4b4b40000c0d7478360ce0917beffd128ae476360000485368ec000484e6894000d8018038079d417e59e258bb338000bd95f7bf12cea0d8000120688631ae0000c041479056142934ba14c160d72f6354af89b, 0x74c774ee800290774ee8004a8525e8a9b0006d59f295000360488187e08e93c8254f2001e945b46485641a79000375422780000625dcc53468211d3f01b00000c23c1b0871eb25a819040489de3f45edee091000f583a053, 0x268951a9a9b0001201f03e0000703d033032380b924911a0d00ea8d4b897c80a661be918520fd06c748b8a4d06b1722d83e434f3c1f0000308f1290415ba821368468db1b90fa27182830622b38301fe288f840b04d4aa9b, 0x266365618000301051e45b8b85450d9372260f8d70f8580000050682a2544004bb8183f43d07e032380b924906c48ca8820064544000184f01051e1dd4ed16e2e29543644cd70f82300f94da2c05c7740024e48a0b817000, 0x6dcb0000122014768ed0004946d4422b30009112506f3ba0000c23112235c20a3c1b10300700f3a83314c4805709e13c81e4a45a8eeac05ba821368468db1b90fa27182830622b38301fc7c2c340b04dae2df4701fc0008f, 0x1216e2dc0000701a033032380b908d0f49240ea8d4b84047e8363a49986fa4c264a1c1c2674be4c05126c4963f9230a4034a49bc3a62f2b70002553286500008f2ca594002565b6b6c0004a73ab6c000d0580b000004a, 0x3e0815b2e30001281981c032380b907a1fa9241b1d22e29881a27003aa352e2a40f2a204bc5c5100012a98b3160012b2e25c40002538d5c4000911e43c80012212724e0005facc3baacca59da580b6cb2994560b70e3adf, 0x4b83f41b1d21be93099287070a160606b5484c13624b1fc9185201a5245d0093235109c5c7ae36100d534ae5752e986c84354e94d51b572b1090c49b63d4e10ac0002b02d02c2af2b00013a9582b00000927376ab940001c, 0x79e6a1718000940701a033032380b92700f49240ea8d4b8a90981014cc289360fd06c7486fa4c26492c7f246148069492475762d192abd02694c000482b05600004a4e60703d033032380b90344929c00ea8d20299851247, 0x660700c8e02e49c01a07a4923f40ea8d2029986fa4c4b8a91230a40340d5460363a45c5310cf650004de8d97b010d718f1510d49919a80020002501c06a1e8198191c05c924a7006807546a5c548405330df48c291463a6, 0x3a437d261324963f9230a4034a48b8a6219e91d26c750021088f9a85c6e99ec1a437ac945a30155caf06a0010001280e0350f40cc0c8e02e49253803403aa352e2a42029986fa46148a30980f1510d4991b013506a00004a, 0x3aa352e2a4260405330a24d83f41b1d21be9309924b1fc9185201a5245c5310cf4c691c1aa694a600431bb5348c94430be76e0040004a03e94d3a3080380d0198191c05c93807a49207546a5c5484c080a661449b07e836, 0xd69c5c78354d207d3a001848624db063709038f500100012a0601c0681e8198191c05c924a7003aa34808fd06c748b8a624cc37d2324c0f8a081a8a24d26f0db40f7087a83180009407d3a01c0680cc0c8e02e49c03d249, 0x940701a8330323801a07a2e49253801d51a405330df1449a4b493f70e5a4000480020040004a0380d0198191c05c93807a49207546a5c5484c080a661449b07e8363a437d261324963f9230a4034a494383850b030ba247, 0x5250905a325026af5303b56f010cde0000940cc0e0191c05c93807a4920741a0fd51a405330df498971522461480681b1d22e298867a6314491d918b92609b09924b1fca481aa69752ad89f8204c10905a32557a04cd4000, 0x1faa3480a661be9312e2a448c2900d0363a45c5310cf4c628923b231725a4d41bc03e6a00004a0660700c8e02e49c03d24903a0d07ea8d2029986fa4c4b8a91230a40340d8e91714c433d318a248ec8c5c9304d84c9258fe, 0xc618c0004a0380d0198191c05c93807a49207546a5c5484c080a661449b07e8363a437d261324963f9230a4034a494383850b030ba2470d662431ab67420ecf52a382aa9c6c8630001281981c032380b92700f49240e834, 0x71e5c5310cf4c60d534b231725a4d41890c6ea5c11b60c60002501c0680cc0c8e02e49c03d24903aa352e1011fa0d8e92661be93099287070a160627114491c35aa42609b1258fe48c2900d2922e8c20b8a6219e50130328, 0x5245c5310cf4c691c1aa69348c94430be168eadd6260040aec1000009018c318000940701a033032380b92700f49240ea8d4b84047e8363a49986fa4c264a1c1c2858189c4512470d6a909826c4963f9230a4034a48ba308, 0x1be93099287070a15388a248e1ad521304d892c7f24614806949174610e3cb482084862410aec4c0e1dbc0430400002501c0680cc0c8e02e49c03d24903aa352e2a4260405330a24d83f41b1d21be9309924b1fc9185201a, 0xff150ea29801c030488d70823e0e39e454eaf8840015a6ce010194002000e9a56686080000185309e020a3c5c4b6cc595832800431820002000240200400002501c0680cc0c8e02e49c03d24903aa352e1011fa0d8e9266, 0x4ea5706c8000fe061188d70820300700f3a83314c454900ae13c2df24ea540087674cb712d994040b6c5f001000798a40fa17c00169acc39e420100630d61d8002550d61ac002480ec1ac0008e3a6c08318000308c4662b8, 0x1a03506a0001204809000079cef9810003ce528dc1f4500c5ae257c768ac15c77c96cba0003a69599d95c00079cea958000954a0140001248c0940000b6cf20fa6f00807da5b74c3e8000484d43ec001332443ec7d000, 0x2886606a0d400073c319083d4001250b8170000470d064477c0024a30e328ea80011e7c0de8000146f0de0003e68a9ff9bc00131652ca69532b2574af2e8b4c3b1811201a8d215c1a46a00000a11e4cc690d20003413f9a4, 0x2a0000a58bf57c2e0f8253000238e9afa3e00026d110220000de1bd0e8b00a59da3500004d8918360040c07f1e703252a6e810371efa310828f093a951b26a15c1bc4546f4ea85353077d3c0b83d43512dc2175e4a86c800, 0x18e734508e64c05d0eea53000928da8e61cc001699a85712bc88192324001298900d452d710d23249a8c90003a69599fa6a000910c919200094c691503e0b005c0a14c094c0008e1a0c7d3000030e488508a100023c05150, 0x1201a8d225325c4b80024425c4b80027525c4b8002564fc94c000184788c43f8017be3ce064a54dd02262ca69532b2571920826a15c253296af8481cf3baaccba1a800006118a3c0fe6a15c0017bf0306b8410e8541ffac0, 0x2300f94da2c05c0040006848a7106c8001362460d87f1e606118a3c003031efca598b29a54a6e959022570d93246a1661505706f4eaa60002001664c594b29a54cac95d2bcc092e1a4540e7a60150540002481502a0000bf, 0x2bc540004bb4ed0300600f2cf16e2e21a2340000780c2ce8722a118000150840910a80001c9345a824400133234150000d10900282a03e00026c0c0414782460da310032ede945b8b90306ca1a226331eb1ae900ae0b50f8, 0x14491c78aab172a201b80001e0301201b064000910481fe06c0d8004b80dc0d8350321e8258e00985c9380a34cc2886fa6948ecf8422ae0360001ba9e0361ed3d33e55c20e5d83203600124083106000da82404800024944, 0x61c618840003cc0780c1f071cf20ac2cab0166037024c183dbaf652208418001ba6743d8003d0048090000900dc1b8000940cc0e0191c05c93807a4920741a0fd51a405330df498971522461480681b1d22e298867a63, 0x234104418c31860000c09b4628f00082c379150799d45309e00603e7ac4686b8411862b161aa757c578dc34c1dce94c919d186001508dd34467400254292f38c9000290798770ee000950a4bc82bc000398845b818d660c3, 0x58f9deb03e06514461a2b8942e9069fe84cf98f599d0001a14e0c30000604d9d45309e11e0010586f11883e7ac4686b8414365410d4548440c8418c35a696dd30830000604da31478004161bc8a87514c2781ae0f82a3d6, 0x348001221e82ec5d8000ea1feec529800842818951ed86c690d11893880002495a2b40003c436370002109d40586f079c54580818951ed24f0d8d11a43126a000244312624001311fee10d200032e035c61a20000300c23c, 0xae92dad3334ebcdb13a6e44f09e00036a6d8db0003d0668cd00007c0b1eb11a4b6b4e10be724e568e243e34842c9d0812489a8e200011c3418da6a0004d4c29872484900024a36a204408002881a09d13a00094cd2176, 0x84226cea2984f08c4de4807ce35c20ba61f071cf2091158af8b29a803c4f228a2b894836132053f04f00001813635c0082c4780f9699d45309e020bd623496dd30f8122af841c2137003cde2313884f13713c00079c2726e, 0xa88c4de4807cef5841c2133a4f045c22248836182282c71bd5785e1160000c0414788147590b3f0d347c08b05c6481e09455422c0014830a2504a00049c5201e03c0006152288b1160000083e0308f0163d623496d69883, 0x2941255113a0000889d08156822c000181368c51e0010586f2403d607c1040600f3a8a613c11810622e10ca5056490dc19d3d29f09e0f34b2691d49b61060002438f2780006e99f2480004d9d401e0300c23c1ae0041603e, 0x3d23cd0e21b842f9d07a594626f21f3ff39a31c9203e23435d580d2122478083dc522580f5a0d7cc60c000c739b08445c0c056398d225322e49c9d1652ec04156a3b1f6bbcc1858020000f4010020000a51902ca00150935, 0xb1eb15f439031ff96818e735ee183306000242963060000c23c0020b1f3bd607c26c6ba31378ae02a083819294f48f343886d07c21306b34541901d708a18a0d106000471d360064000018478004163d613620e064a5, 0x1021b4001a833a96cd286d5f6d304086d0003ac7744585e6d8711620da4019635b1321b4001e713226400244200400002444941b436800288124b116200065c06b9436c001509a534a000399c76f0e98ce9a80009554f99d, 0x7ac720368000308f04d8010580f9eb0838362ecaf86d4b0894313ff01803cb38010000611e001058f5841c1b2be2ed0e25d07c469f389b1ae104c180c01e750b3aae5310443703f5f09e21846e3502b16186d64666994baf, 0x14c0002501c06a1e8198191c05c924a7006807546a5c548405330df48c291461b15080596a0a614c0004780a29a4000000c01c03cb38ee0002fd5703e1360000081847814c160743910510e0bb2be2fc418000020611e414, 0x614254c1800646278e39d777a5346e183000340a694d000129b514d0001204f09e0001281981c032380b92700f49240e8341faa3480a661be9312e2a448c2900d0363a45c5310cf4c61e591bb913c2704ec7413c000240a6, 0x4381044d80f1a4695ef98336c710f2183000120719e40001209100a0767100004803e6d80001847820deb0bb00257c3aa1c07c554c1c2034a0007740c0308f1eb0bb00257c3a8232a2870b38d2200a94532d34b660cccb5a, 0x4b8a9080a661be918521301449b07e8363a45c5310350f238de405020495c272fb1382763a04e001368811020004cc478d31a6000d2ab20ae790000481a215c2b80011c3418c9a500061c050a714e0000c23c106f58af8bb, 0x8401c44e80011e1c4388000308f041bd62be2ed0e001082544c189001829e063ff3c8188800d309c1e6081552482013709c000238e9afd100000c2a451001e40004809c1380004a94a0703d033032380b92494e00d00ea8d, 0x3060001c9345b2408000bf01e3488040c39f295698dc6b4c284a8e300014c1607417e270000010308f041bd64382ecaf89c44a2744180013a38caa8bf7be03c4e8008401c4581a51c6001251871602c00000c14ef7caa9a5, 0x3ce238e98d012c258004da4912ee528f012cbf58a0a512c0000089d0480480c04147881c2b8e312003053c0c8212943c8dc2bcc287c1c71a6408c1902000120c198300137a5281c0f40cc0c8e02e492446a6402cea594999, 0xf24002704e000258a889b1c63492d9cf20400000818478294aa8f08388b63f1f2452fec528000143c0780003f27c60e0f00000048109614a0004b0bf1a4400e79a55a6254a6896000240060a7818694800d32962584b000, 0xf7a0f9ef306000240d10ca194000492944a0940001060040c23c058554783d683854116c5514a00000818478270271551e107116c7e3e48a5fd84e000270529510021d40c04147825903c360c44084800c14f032081e4, 0x3066f8863df8407c4018007af054c19bf8193165d8fd06a86d043dc83b134129f188f0a4f5a052188f0e73dd7ced410691f8c6430001fc7bf0410d9fa7b86fc0040c94a3f4df1e937ef7e0ea1b37c002104474366fa0e9be, 0x51a970808fd06c749330df4984c94383850aa90980a24d892c7f246148069490355186c5424728e65fce73870c80009b1865920100018748a928cc1e6268120340030060026e2757ae7cc3f16c0c832a0a95d0060110f04d, 0x308b62a8654624a0208033aaa54020ca218000240ca1940013981c0680cc0c8e02e42343d24903aa352e25f260405330a24d83f41b1d21be9309924b1fc9185201a524b94320ca0001280e034066064701724e01e92481d, 0x308cc4748004b67a83186a210284508000903a45080009002829052000938a4044088000558a10d61d96d87600061c050ab1560009415010606020a2d8aa8c43290c8f71454a8ca0085b0358650004d8cbaf42d800041950, 0x9c0611e3d60ca20ca845b250294208760a46f0018a152a01065052000121210a1000138529281065422d8650ec06020c5452a148090ca1d239ca00631f4b4c290008a92003b004088148508e91ce50031adb5a614800186, 0x90190320003307989010c0000611e3d625020c208cc37800cea8a1818ffd4aca5194b15610fa0d8bb4650004aa1b0360004901b0360004886547d00009c0611e3d60ca4a0a80830821495c1bc00675450a9500832829000, 0x32a002404542185194a86319496ca016c2fe000750ff76c5b0001311fee20650000021380c23c7ac1960e05740e20ca845b250294208521952015c45447c4303b29587a18ca72d34b7030ba064240148000ea1feed490000, 0x3304648c8003305106d0da00020e2a8010af16d69a5b32a508f795d046370f9ab565434c73aaa1ce0006e0953e2a64951f3000955781f100061d2504811e574ae80036a0b4f78009b80b4168002881a0a1142000328b6140, 0x6707e4091fc1947bcaeac25da08c360da0003e8ca2983f800027018478f58a81280cb070290838b7154bf8e708218c8cb381f61cc864561b43e400a0732a480f78d72baaae1b2381f4b6cfc8003ce3e47c8009b43e47c800, 0x3564cc001332443bc778000d0a19210001061380c23c7ac540294550021960e20714a104319cf232410f79f90004d12a3503de0009980a2084100008309c0611e3d62505422d8650a5154bf80183815c20a951ce18c6d119, 0x13e27c0024813e27c0008309c0611e3d62a014a2a8010cb07103c5b250f9c5297f1b5175efa0d018038a702383a3726c92a3f2b4d2d8e71867f8bea500569089991e84cf98f58da0000040c0414787e0f7c262083bc48bbd, 0x3296da95186111612ed0d87e4000a00eeb6cfc00030a520500a000018c100772660004184e0308f1eb1500a51543292814a3683589f5b6b4c1010c8ad2011c08a194a55ef80c01c73cff1061b4001251b5114228001e7, 0x28d0e86e32a12a7cd4ca952551752120d1d70986d00009c20c00818478f59f395025116c32c1c40e15c294551b4ae23fa3e456430a343a1b84cd69a5b3f07e4c132a2d82c14ac1d8ba4a906a4284c3ac29000268951a8a42, 0x19876a064105c47e92baad4be0012a9734ae00027018478004291c88281955c0832a116d2dad383836a3f96a1990e8df8dc52aca8f98da000028df9bf00020c27018478004291c88285422da5b1d2b4c32c1c84e8f91590c, 0x1fa9f5331ce0962881b1d224651c2625c0d29c0a2aa41c04c0b88df4d8931231320fa92d3111f0f87954104b00020c27018478004291c88285422da5b5a61960e0572502955c0da304b6d2fc558fe8f8a343a3f236800053, 0x4bf15473a951866fe2e80e29c834ff41d3f47d4953e67f2fb48f04b4508583487d3df0b2371112083d4a294768e1a4001b538c51c001b5372514001344a8d588880048a70c3e8003cc4443480011e4c43404b0960011e034, 0x1061380c23c002148e44142a116d2dad30cb070940a50821a56d9403f86e6061bf52a39cba2c50d2000a718c046b886e1d777c6e400244318630000da1061380c23c002148e44142a116d2dad30cb070944270a6294208f9, 0x2502946d06990039d6d97429d0f4b523e8aa1a400053819040ba1fa5c4ab52b97400079cec1740001380c23c002148e44140ca1a62a295900368419508b696d6992814a5007497f47c51a1eba729c76a062e231639c000da, 0x3fc0383180039eaf86d2e20c67aa2a90c8ff2007c8e75b7030c6105001368828e70001380c23c002148e44140ca4a1698691b41a4000da570754fc47f1b40003589f5b63680008309c0611e0010a47220a1508b696d69865, 0xca0008b9dd4ec148000830020611e04e14a148299c8828540940650d218c2700020a18c35ab83aa4ce2ac7f21818c001050c673e2d8760d71541010c20c39e2b40c470038ff06b00073c319ea8aa4308347f8ac39d1c40c, 0x5224bc001440d04e09780030c61193917000a846e9ac20c00000955030fc097a3640803e41c0c3fb29482800030104fa109559061a2a9123c2d400257575030528005c4570628700004d45a86b0005289a8700d200024288, 0x22e425563451f0de0398fb64a2d40001847800503c272aafc082a3640858e339050002d40c23c00281e1395525e58cb146d7d845d1b1aa7e02d40001847800503c2720a4bc978000301051390660e45c6912f3e8d160c11e, 0x69462c001382e8b885297f742ab09c000308035dd17f000520ec974000b6c9793374e5189c000308035e1133000608a02b825e000270184780060e2078282ea2eab38ae555f14270d61a4418650821c05286a16a82c82906, 0x1751705aa5b8baace2b9557c509c358690ca82ca810545041a368f522e295712be3885d1532c05b60a496ab8280631d3b343760a400255326630000de1a20a4148000301051e1173f44255618b7523e07db7822e0009a254, 0x16a000348180528b518c7e452b40f03f046c8ea3c06b00006014a2d0028f0160f08fc7c914bfb0d20004184e0ca0040c23c83881caac140d22ea2e45d7c515d598b54b64e0148900d4b88148001061380c23c00307103c14, 0x478feca02298fc5000001845a8f2063fb1988a63d9400001950e9178a11ee5d8cc8184e00010622f2ede9229464008010004b62cc9c87064a2948b8005a04591910600020c0c0410c8480828001200303540c5c47c87847e, 0x2aa0a4a70467fe31ce683a09c0002405608c0022382940a0a40043687c8a81480009c148012b310b174010000d61a40c02945a20c270650021051e0b50c8b1482873004fc09c4c54db030a00463911b613a270040000c22d, 0x6c48d3081d51a1312e0a34cc37c5126905a0be4002d0000600106d4b24142722d0ac20c6516c25e1900001809c8b46b8020028f03f82c2aa6f21f14e08cffc639cd074158000181ae00836a1b1060051e4558308c43f82c, 0xc260020020611e07f058554de48087c8aca73d57b87d02600009820e2706945715a4000300600228c550061a4000830308b628c5546200c260000040381f40c1b00bc0006805a0b4000350fc064700342e41e9248fd, 0xd2acc8284e45a15a2b1461945b0978690001b45d00243620d3b2dd0d24142606b8aa1a4000020308f03f82c7ac6f10dc510d6000010830308f09b88500613228c553781fc1606900000c4184c8ac8adeac4a3e8751ee04c, 0x1814c53c0c652370711901ce4644886b00000836a590d21ac7d8731064142b04e0c851a2b0181ae86c20a3c5768e03f0f854eaf8d13720fe1ac000683741fc000485c61f8000fb0e61a852b230d60000106d4b220c0c0ba, 0x146000418020da9648285609c190a345603035d0d8410fcded1c1b60fede0d10f838eaf8482a71220002407e0fc00173b7b03e1f8000020da9648282f09c190a10010308b4a34801140b4ae8230ad1fc6b8694781cc7d86b, 0x836a5920a13832142002061169469002281695d04635c3488343716c208910d42955687f7529e16829841075063a798180f8aa8a316b105c11001044643f80011c3418e9190001205a8b50009d15816916a0012a988, 0xfe00036818082ab0fd1093d61ac358004a84d0f3198478f9da520d23f098358000020611e3e784e720320000041b52c8010301048284e45a190a31429000b44515d0461ac4887f822752060b5146e081680048a1a0df0b5, 0x42c9543123e0009b1975dc414000010301041103d6ec2d4001220900f41e8000040b41306903035c178c75ceaec35091000008168260d21b43220f4360040c00c01c538191fe823074ea07800683435be67f212caac47, 0x301a8528a313c71d9192333c13d7609e0001200504f09e0005286a0040b4130690da9640c2bb646678918000040b41306d436060208b520a47d7637633c2784f00014a1a80102d04c1a436a5900275c7789513caa56989e, 0x5a0983486d4360040c0412462d48291f6ec75c77895716aa5698b500000836a1b002060208f82460882305766f076238eb2460000102d04c1b50daec20a6acb03e63d648c000830041b50dc5b98a8225282d04c1a52c801, 0x4b20040c09e16a1b091a6523e0ece3b2933cb057384f0760000102d04c1a40081808207d7399e74a75c7783d716aa56983b0001200f81f0000703d033032380b92490682340ea8d20207dc037407607c0025524a48c00002, 0x3560dc9c0000040b4130690da86c0c3ec46cfc01f1fe16a1a89280026c65d740b5000060163f08208d8fd3ec09e000158020da86c0c23c4f86fdee3e71220ec01a0d07600015a7c12220c0106d43716e62a0894a0b413069, 0x928c38cd19a0004796e2c0000240d10ce19c001b53805000002d076a54418020da86e2dcc5410098320180828f106a2609effc48c4e23c4949c410558424c58910004780106d4b206020a3c2488d4c5abe1a4579ab9c7, 0x1231bca009e04c0602092907c4911aae76fa6782ebab076000418020da86e2dcc54111bc0c041478360d1bf97e090c33aac3f442603b7d316580668720ba4a4b4ab92dc178948001d43fddb96e0001214816900091094929]
private def sub_c_0_3 : List Nat := [0xda86c0082b05e0300714e064940ff41d2fb3641780010600836a1b8b73150402d04c1900c0411222781d92516a588db03e3880bc0f9a21f07719a9291a40bc000d02524a40004a6cc4a40003b05a20c0106d43716e62a08, 0x30748284616a0003fc0c05e3ec39ca50040b4130690da9650d801030aed918d724866401c106521ac5841d13c0003fc0c05e3ec3980205a0983486d4b20040c23c0eac381dbff86c720488004884ac1d8000040b413069, 0x20613e03b13c29d948dc2462d492c470f07ac25bd57cc834178000ff0325282f1f61a40106d4b21cd949231c43703230e2b53141682641e20d0dc5b0021c42331a5521c87a90524a000e9a566824140000205a09836a1b, 0x7a60b4940520c80040c0750c50740187841a1adf34100965562380300000836a1b05a1fc48a9505ef70168000fe1b41689152a6fc0c0414780bcdb03e38857a080f821262c178000ff030178fb0e60ae528690c800836a59, 0x7b80bd561bf0301051e1093163e0af1d712012c0182605a4a029259752c18b490009cda426238096000242940960000100304c1b50dbdc37f030322590301051e3dd8208351c12446af99d091e57c62c178000041b50dbdc, 0x960024043e47c81e1e82f0001b4169280a40092ca1b1060040180c01c03ca72ae60d05c130cc2a9154b6142114c3c018000041b52ca1b10606020a3c8186fdee00304c0bd5610931612c920d82405a40180000200836a1b, 0xd60002c18f5d21ac001311fee243480005a03c0180c2780381900129c00836a591060611682f198550b608a0981300001845a0b4078030184f0369281060090dc5b28c50a4004b2a8130001e84889542584b000a0cbcb0f, 0x43620c008180820300700f29c0c94eaae0991560c04e1981e09043d1f6679118690d6130000480d61ac0001c0680cc0c8e02e42343d24903aa352e1011fa0d8e92661be9309928707099cb8a6248c1f14124d0d6ba637828, 0x8b7296534a99592b83220f0031ee1ecaf4808461f3f02aa1fc0004c8192940186d05a4a0290024b20040c0410e22c023075614098358e22463ecb499e59e1f0000481fe3a8f42e50d60000186d05a4a0290642ca00907a59, 0xda86e2dca594d2a6564ae0c883c1604f7e088108a188ed2bc278000061b4169280a420c0121b8b606020a3c8ab0602707c3701fcde8a13aa010258260d6244270003d06b4488000041b50dc1809c1f03c0838aa132064c5, 0x4781fc489201b00b1ff8c739a4e83f8004f02454c091000158270030da0b49408300486e2da592d85084504b0fe0000186d05a4a02908300486e2d818082158de8a13aaadc258260d69e048a980ac0002704c81931441802, 0x94b29a54cac95c19107caf8fe8ad1f44e8ec8350b4691b00002640c0da0b4940520040611e0d80c40b1ff8b50001382640c98a20c0106d43716e52ca69532b2572114312be3b47f47c2780004c8180b40106d4b220c0c041, 0x3600106d0c883c2b09e7e00f83f82616a13c2702d0a486c41a2b21851a2720d7cd1a4fa2160fa7f8888900f23a87e0ea000950a4bc91f8000f38ea1d40026d0fc1d40002b09e0041fc130b509c132064c51061b50dc5b, 0x4a8d9088fc28019e4096e2c0334761630bcae4128000041fc1304c8193140182d0a41b43220f10686e2da590020602083e2aa492170fc2805b9d58ec2c68d4ff09014e5fd351dc200d60888003d06a47e00009c8f8750ea, 0x8f41f43206d41b1fc0121b8b60b46c06709903107bf02480f8130b50064a0291654b31d1f30fc0367f99191108e12c0d80028853c888000d41e5bf0fc000954c88670001fc260030041b43220f10686e2d818082445f83f6, 0x4a06c0d80010600836a1b8b60b46c0670c883c2b09e7e00f83f82609e0602722d099030019280a51e80d9384687f84806a0961f42281b000938a404508a0009b1975d61f40019701ae44258000fe20c2b4560301391689e, 0xc883c2b09e7e04900095507c1fc130b509f3140182d250148b2a5943606020c2e28006c7da7833c094530458e8af8e39382fe0dc018003ce9bc22800090a80128000061fc0106d0c883c0085613cfc0aac2e2803a8130b5, 0x30cafc0c00030c61194003000006064de47a35c013fd7fe7e816410004000639cd568008000180020040023c0021302722d09e009ff82f08c1f06b8c739a0e8008000da0b4940520040043f8260061d4010000990300106d, 0x74114ebb7621704e1320a05a0009b1975e21140013632eba8208000027100f83a14a07c0018401aef01d00026a614640370000066f4734f0ad0018180360945285036c07d9a8f805a000da93f04a0002494a25806c00136, 0x5ea3e58270990504f000618c232e09c0000082c8207e9ea40c9bd1cd3c4bb0e671c1b81f0971386c92058a674260000020b2081fa7a81d029c0c2ce54825800002f51f2cde8e69e25282d0e671c1b88803e104528a3, 0x3820b4d304c006294cc84e61806c339ab03e1b4259d774a42c9507c1b24816299d0980020cc2345c86e0d07c00065c06b900da00000bd481813c858eb0c9138ef15218c2b8bd9020ce0010d1131b215832000268951a7056, 0x880b82888313ca695f1041ceaa17e2cc05c001229b713c0006c913434190820ef38af2d1c083000938288510004d8c32c70fe000858eb0c81f40013530a32c338000030326f0028e69e25dca50a60b0e44103f4ff5f2bd4, 0xf27141686b34c0b4000017a836489a1a7ca42a6f4734f01454d07905a698db06b38a1440000157c1401d0f838ebec018ae0ca148350796e4144000017caf51050d9226868854de977069184805708b91f06709ef983e87f, 0x18c0b85717b0ea144002587bc0b8000017ca131ea10a7fb0326f0028e69e10d20a7bc0b90382d820f99f692406e8dc01bee12089c1d4313568142882d0004d8c32c60a200000bd41b244d0d3e521537a39a780a24114d1b6, 0x7faf95ea10a05a146270371062785a9b305a00159a9514c2d40000129d0326f071160118014734f01d58c0240d6094530002406756ea5b58a06d860dc1c448c4f09e00074d2b34013c000d302556820c0014e0e22c02304c, 0x89a278903e72144e6310cb06029800186308cc86580029c1c4580460983205717b14c298003de17657d0e09d1900000094e0e22c02304c0042d4d9bde1871345d95f0ea2d40000129c1c4580460990326f0028e69e25dca5, 0x7c82d4d30cb566a543a8d8000090358cb000ad00d8b516a0005a872168b0409058652bbc918b50009285a0b4000b1009858658b04918525d82d4001e802604c0000129c1c4580460990326f0028e69e262cbb94a20c5a8a6, 0x7c8ff86c10955918a31a26314360000ec206179458d8000615228891120000094e0e22c02304c819378014734f12ee528a67fef91e98b534c32c6c09e15c5ec3a8a6000004a70711601180140c9bd1cd3c0a67a7294263ff, 0x4a70711601180104c05a298399c71b039def0c81d5134a821b13a0b4000685123a80000114c1cca740c9bc1c4580460051cd3c0cb1ce1d457052566b14738002f6a5493ac51ce000008a629c1c45804609800844888, 0x4844a40021b435174928007ad14d1791e0000047e41b2d514cdf9d489286d0d45d2220000082c161040649fa7a83f00040c2a432400071058968ce21c1600003a02c0a68f42304c4481c40013530e3242600011e124b5846, 0x571252c3d68a64791ec4c8ea0791742990114a2023f87e8183e911000005ef02e438f5228c547be7d8958000020b488c1b23c495ea421893144ea0c739a0aa060094a222e6f23d462f9e4023e218518fa3dd41b0c1028eb, 0x7d28201f80000271c399a85a60fd52abe0da0e85283a0000041607385105639c370627b13c29306f0e0859af0965d87f8002623fdc304b000004e38738e70326f2782560b025c1003e7e80f800003340169112524ad3d9d4, 0xc4f6c2982c0781f8000020b6144158e70de6807338e07c0727b0560fd2e83787042c259892ec6bd3c2818ea3fcd38410628d40f800090ce47f80000203c0700c38e1cc7542882b1cd3b02c27c9b47fbd43660e93c3d8, 0x6668960000030a20ac378a92010822e8c90e06219b444474948000020323982d86e9e118003900669171af87042c8f0000030549580e85097639c3707e3fe29c7d2308a47f8000030dd1848045c8fa1c2918a28143e8ff, 0x4ec962299298a88a4961310008fd2047e258001083f042a86508c83252001ec3e94204780000103e0b61441586f3412e92b4f60ac7fbe57a89622991e2529009622e8a51010287d03e0000080c01c0621bc388ea42cd39af, 0x416cd02230a00f9a61ff124440254a22b004809000004d342882b1ce1b9310580f89580c4f60ac7f8181122221c44a40a1f47f8000020b61bc7382b0a00f82c23c4c5ea4513f47b0fac108351f40711845207c0011e, 0x2f45f40fc0c9bc8f47fbff18e35ce6911837048458e67aca2a5dca540a3acf5c1007c8d4b41240a8b7529010348241668ab0a41017e01000079c200400001214b9110000b0fd4101fe0020ac281dc826064d605659a6781f, 0x643b80780c4a6690cd13c23c00000c5e44e89a379180000041816355e17883c5e1cc00000bd42f45f40fc128193791e8d75143fdeb3ff18e7348881084422d06a281571bc0800018e735288ab00108a1820d11600000bd4, 0x400000082d012f50bd17d03f0481023d9bc0fc100000020b404bd42f45f40f8103a8a607745b83603c0700c824a29eb0e611642c8c4d52cc9ec1583f1ae8c42a2b823c6756ea5b024080959940400009b1975e64ac0000e, 0x22df11eb8442b9128ee0c4ffc458003da5a079c0c8363b8458000587e8f6414436869f10540000040482d7a9048bd17d03e0400600e01e3b8ea41b8b6080160713f47b018a8a8288c47308b216478ceadd4b618df10ba, 0x464779fd11e000fa5ec20c2300008523d08c1326f40c1dc2b20d84345e3850341a2a086c9d8a90ca2a40004824410c2180011607d1e8719bc0fc0f80082b0a00f8ee41335c7f9077ea07c0028a0a8f58a821b43422cfd88b, 0x1e23c40000109c41c4990700079c4989300061006bc020e0000081f7ca2a60ac2815c5ed128ee41254483bf50582709481f000005f28a90581c4e0a0640a47879c1b15c5ec4e0a9000005f2918418fc218a1547482a41c22, 0x34c10c708dc20e054291276260580004802a0540004a0380d0198191c05c93807a49207546a5c5484c080a661449b07e8363a437d261324963f9230a4034a481aa8c50e5c52681502d1d42128f1e26013447202a001bc338, 0x3f0961b8350584606b853977030070ee0640620dc5c0e6211189130827a8c485208a084210000900841080005846038a1b418fc10aa3a9068c908c4806a00000c4586f0948523d08c1326f1188180f80600f1dc0c85641b, 0x1380840000105a0241004203f0961b8350584606b87138214e22c1b2d48c479c7d1b80844e1271a81d8f502100000622c370ca14959926043031fe8c739a060a61b638828db9021000004070180e6104c484504208400001, 0x5a0241001f84b0de228160a60b03a07106a0848c1c13f43fdf100e1dc0c8ea11341506d4c3f97cc8c479a7844e3723013e8602c42707338e21044adc3d41040480030a5204b8410000041680904007e1bc2506a0845717b, 0xec210001344a8d2c3b000330798908420001a1229d10820011e8719bc448bf01e05a00004c170400841000015222d1e8719bc0fc108000020260bc2587605a1a02c0e2750639cd054706080054a27ba1e43043e08000001, 0x400811194830a8000008840f0150e0be50a800000c2586e704e40840000041002d109094e090a390080000010400b40487887a706139b8828f94ea02a4368682a40c00a020b43e21568cc84aac3d719e1e2144451a020842, 0x1b30e04208b0001e08987d88e4a8321041dea69691b6470714420009bc0fc1f8000031cc04c2586f0ec17a3f4431f48922905e000008208e60242a10a7acf9e12c62436868fd8785268a0bf43d4471591f47b453070aabf0, 0x5814d171f7820f99eaa224150b63113e12e0002a00982e1e21e88b12e8ba4043c4609003ecde8ad0307708b000005f28090f00820b84f0fb1387700541318c6219b44c4744b8000121e21e8540400fd1848045ca450d07d, 0xec020000010120820907887a8f91fc80116000008207a90481783f0121e20b8ee89a7511ec360a8000008090410483c43d7a905c7f96a3ea3ba2a82f000004048200a80bc3c08b87a0b04bc804600c48c3e504000000874, 0x8e68c914c8087c7b6083f0212ab0f5a273150994522e00a000008090a80141044d00cf520902f07e35c55a3d51402119c0c98b2ec11ca69532b25707887b1563da3195f200149fd4447b5f846882089c84aac8ce90420842, 0xe60800013630cb200b8003d0024048009b805c048007bc01a1021c010002064c5977294fe9e97e0f7d040060000040482382e081ea4120f10f41783f0a903003005977316534a99592b845c7b0112bc5717b44a82431462, 0x1ff04833cb496c0205722596f2e0022099720265d0e94246756ec78838081000d70531882a008000006093d405e7b6239eb7cc8886219b23a150000017a83fe094107e0425561eb44e62a1302f0009383082900000495817, 0x5a41587a8081281500008e3a6bfc0400000a01074809008000028017a802e3f40c1ff2965dcc594d2a6564ae95e02014bde00c8720e0060002b8bda250201d41480000a00405c7e8193165dca594d2a6564ae95ea026f3d4, 0x13221c4291d12822c7aafc0a80026d1141160012a14979a2140000f01c030a19532b61840000100c3ba249d4850f50bd17d4a00ad3b4120cf0710e2dd422171083f005897517291870814858eb3d6f99113f20082605b085, 0x4a00ae094280a81843343845ca4d2e9ec0a8000f59ff8061980000f01c03241c812c0334332b10c20000280100c3ba249d48511cd3b00f019049ea0670171f82a2063da4a94983127c8b91926d870fc0759eb450f98308b3, 0x850250428b6252021372a82a81eca2bb00cc000a41d610a000cc10e0e200027c380e28f41f86e0011743ec3884c1c4ea06e0cc0003c41f0a800000c1200c3b82a14e0f107d0e0bb2be27403000002018774493a8f50bd17d, 0x96e1b80002e1920b0170001dc9d92c05429c199032058381ed2d22e0dc198004288704a51702c4ba1ec0000100a3b92c05429c6cd3b00f01c0320a22e0ccb742e06e2163ac3e856523129eaad31aaf94ea1f75a4ab906071, 0x15c8943a8231dd030ef09620415c6e0a75c0b080488500019a064a5977316534a99592b94002e15c5ed1286e0ea1e25a4b696e8243d86205b0d833000003188e0a2e8c6889050c433704c8e87b0000b80f8219690a25b209, 0x202e3f0060cd0fe1286715c5ed128ee2a21d6060238693166f4a695218a5647395c9e1404b496d2dd048850587a48541c45c86e31a224140e9ea8790000066283e3d24920e13715e8d43c8031100e81d00000a5ec05c3f, 0x3a842a23c1c2328b90611285c471350ec8c688845bee0aa8e5012018f12104b89a152018000d01522a40004a6e02a4001e73b6268000492885bc4b8001a01542a8002906144d08b00023c2495710e0009a98716421400005, 0x10a21cea10a88f0702e20c2250b8333ee3605891326a8c71b8338371662648cabb0aa1e4d59d740619c002752c81e40024a17a19c002394031e83300000201405c7e0ce0183342587e1e52c02e29c08e0fc1139081c42887, 0x1d681438a0c1344745482804f1bc1400036a09c138009b809c1380049c914140280000e49a2d8152000b12268de25e1446e3402cc4d00001e038060ec0bcabc4b8000020141700f01c0312c2760170961f94e83f044e4207, 0x3fe84e0c86e000a846e9b1134000028010169d92c02e3660300700f0ce150a74d08809ed0290b1d61f415c140ad174632d31aab49570940780a1f289a0587b51a83f5508f55f42821e0780428e0ce0001892947b0a04d000, 0xeb0d25a4b696f2e104cb997484a3c24142715d6e9de058491f72268c60dd91b0e1501e42db0f012024001874941204785b0b60000280b8fc3ba064c52f6894a8ca594d2a6564ae5002b8370759692da5bcb89732e909478, 0x8f11e4ffa4108210a23c402ab04084aac0ec104000010ce2b8bda251dd0300485b7fe4292e8628c40240002c1387782d80000201405c7e0ce3ba064c52f6894a8ca594d2a6564ae95ea026f0ae1348f639a328f41ba12c3f, 0xdc1d8998ab25e2ac0019701ae70558003ce7883b000308035e086e0006984402515819c0040c1ff295ef21c7bf070f484200000402c127a802e3f17b44a3b8149518183fc11cc594d2a6564ae5012d25b4b79712e65d212, 0x40c4a8f68ab0a8538d78bd2ec1cc2580400003c0642835ea4c6e0233345d85904b17a0015094a0929ac5900001e0305d95f17e2ac0000100ab742e0ab0082c459004000928610b2000618c2330162000028010171f84c052, 0xd37818c258250fc8c1122fc0b00f00600000514a988e67506b8c739b0307f9110b4f79efa1c00c00003004008000008097a904820c49084752398044f00c4020000620fc1603100000624bd408419cea4734ed0480241c, 0x8e60100000100a02c0200607f0fdea3e540a42c7587d382319184de2310301f00c01e3b93b1b324b1742b2d31aab495703c0500a0000017a8f9404a30382428e403f000005ea3e59bc4608917e0580780480000a00405c7e, 0x40a42c7587d18d15d0d9378281591ead31ab0a169151252840878940780b013be53da8d4042a851c314140001d68151011d15266c13c6f04e000028010171f8020067caf501fc3f05110027a2e3824283c02c03e4607e229, 0x7dc8e63d2375228686c88409e000008280088fd1f3e53ea0fc3c0418328686c88408200000be50500111fa3e0fa7ac28c5704686e0a41f47a3ba3140c820841049e985c1040014e1b01087383f0000140080447e8f805c40, 0x8213c2885a43686a2b8280001e00223f47d07c2d17b44a3ba0cc572a3030858eb26e832628561eab4c13ad207a168000d90f107c420ae2f63b82dc0c0b40000094e14cff4170881ce144000040828801423f47c7d41fa8a, 0x94d2a6564ae5012be5a23296d1ea5ba098c4881f723705f18caa8c43371048e82f0000140580447d1fc20a3f4382ecaf84f838274f6a251dc40a060a80820009a98711c1246808f1ca13c000492885b4208000088fd1f028, 0x3d61050e41c3db04055828000005ea3d61348f61403f8921082a06701803cd799a2ec12c398b208200000bd41dc0a504c0c85a6841f80000a004020287a87d405a3e8fe8fc1f8230f0105eb41f47a5ed128ee8e6546064c5, 0x160969f718d47b1e63aa3705e00000c128180b85717b02c16c1400000a0040223f47c02c144de062026063e57a9100772052163ac3e9b324b15c2b20c5a61c56902707809c000050020111fa3e0160a1ea1f505f1010290b, 0x1348e504c7a46f18d054577aa86cef03a008000639cd054444150000020f00202784a8820923f47c3b8a712583e0bd039c849f104853ee4181988902f00000413c1286e0a07702f24a0f00000500201013c254408f8059d4, 0x5e0026f2397e05560e1f211887e31c6946e0bc000010eb3165dca50f081c4288784a694baab241809c6b03d0aa09c000481e809c000010088f91f82784b0491003c05f030174a59773785717b44a1d42dc34214fb9fa82a, 0xa4c1f83a0000060600405c2b8bda250b609e0d02f8c483904bf505e00002801009030170ae2f689413c1a43486c2dcde8e69e26280b416429f73f542885d04c7805e884d50c183915cb71550ae87cd31028c6225608a7, 0x12a0f55482f00000662cbb94a05c589ab33a96c9c84b658e944a84f000954bc04b000928da88608200000cde8e69e262cbb2dc1749c8691621cc1f8000020a5128ae824f50d303c02e225ff4353d60f0001a61100948883c, 0x3320f0001442b20e80002a1dc8705d95f13a0bc0000105e0e87f8fc7fa0a81500005e0b4643ff0540e80000181937a5dc734f00bdea4121fe320572250521e01d4620780fc6099b8c71bc8f94008213ce3837350649698ef, 0xebcbc0410005295097707e0000082a1dc53a089d48e60bc2a4258240120d2078408308927885c9d96e85c36621c4286701e038062ae1aa0e9528974d4410390415521a4b702207a1cc098550786584c83c00129591baf, 0x88c020408930780f0002551ee0f00025a0861185602f0000040202a1dc5393b02382275033c7305f0682a20710b09609420366171062dd2249e01e0980a46a0270e207e1043880820a1c815000082b381104100095420841, 0x834148150f805e6b99c437036815584383560fc0000115c9d84c1b33500105dc1a05435489a5b8bae9817c370780fd02c461da389ad03c000124a215607e000008ae4ec96c020bb8341484c02a86f0a02a20640a2d887a10, 0x6f01f87c1c707e295538d54b6d5c62815000004028ae36603c0700c4ec1484c0bb00802cd403c07e105d30ea5ba2c852acb0e0af8162a828aa6c218be1f31fc1e0004a8525e8043000950a4bcf0820000080f01c030020bb, 0x48a7281f80001e03806046098ac01e00000a2b8d980f0181484c0bb00802c0a8c60b844c1e07307e104590a50e00b02494553610c5f0f98fe0540029a788314248006f0ce07c03c0002b8d980f01c0313b0521300f07d815, 0x57a06c2c92b0780000280101e038060041770685727605402cd981534c19d3e44b0560f21bc2840c8145b0e68810e01f8890820615e9133d817c2f45d7e50c56a92915e8d40a80000a2605d804016a6c218be1f31fc20800, 0x90683c3d40523fdef03c000004570bb02a0b9ef3d41fe054000010082ee0d0ae4ec1484c02a01803c0abd4825124189ec40c814ea0677ad0e21409a06e2d81e1ab0dc3a96ea5b165070528063ec1c00a800002038060ac, 0x40fa1c05cf50143df084018fb01f0000b80f95f4390326f02a050055128290781e03123d86c0a00001f2be8701502805c0841e02e001056141fb15c3b90489c7ea0f00002a0500120d0780780b80f81f00000415028, 0xd07401700005007c771d44b51311e829000004028040510680f8ee4ec0541500b7a904a248313d8819029d47ad1021c09a06e2c56ea5b8380188614653630c0ba2c0c00180000103e3b90e258156f52091ed838018fb028, 0x5106902a0603e3b82a276016b742e00601c0300a82a8e70a21c1294200b214bd64f00dd91abb334698d7b291020a40000500207c770063660101441a05402e2e9130531ce1ba0640b05a0e4404531f81710c53602c000de, 0x5b06c0b22a198f4c030000020a80a81f0180380782800c02c2e2ae1aaa955f00484b0dd0603a3a89682304c3408f417c6139880c7608b8dc0100000b0080a20d01f1dc151034d04f60ac148b04b40791ec2900800000804, 0x3aa284dec737e00a10aa329060a000187494120478280500020804d81090e414074647ea39c0646c0a0000050080784416c3043282912761c07c001b53920780000a306054000017fb0d06c00b000004020058250941abd6, 0x7cb78aa92488f0b92882a05e0d60d22e8f48ddf71620264008c8a712a20991ad20ca04c002e16c004c0980010a21c8c835000012274634140bc000053aa284dea3942a8ca03c830520a8001874941204784d05200000805, 0x26f0325dadd24002c4402514c0540f828058f580981300001000c1226e01a39c254190dc892788192ed6e920016095ef01303e04c000050020120913700d1ce12a0c86e4493c40c976b74901a637a284ea95d86822012828, 0x910f41790780006382d14d0503c03500001002c158368a80980000a004024258248309b8068e70dc89278026330a702386819c902dd9772f6283da97d2fc164c17e130d194c400c0000080400d1ce094254190dc89278, 0x2023f41b1d24cc37d2613250e0e1338a248eb2d5286f07e0002401a0340002501c0680cc0c8e02e49c03d24903aa352e2a4260405330a24d83f41b1d21be9309924b1fc9185201a5245c5310cf4c691d72b871729c95701a, 0x80181fc0c976b741ac4d2404dc1f8000020100300c01c03ca71d40a81e2268cb065050902dd0791700d1130fa1cc5944714a15c1f8412080fc00039268b5c208000900fc1f8000380d0198191c05c84687a49207546a5c, 0x6b1349bc7307e19c4402581829a5dcc59bc0543c2dd41106a0a01f4805a8de8a13aa0a0150842aa0a62707c85c8b8858eb8f4158ffa371a83d641c0761c4405a0b80840a40008e3a6c102100005301c671703be0a400001, 0x43c1e0dc2088340b62682826e1ec92235109064858eb0acb4c202d23ae0a00000400a0180482982b06d1e8cc8966e010810054000028049bc0c60600919906c04800002018098358e60a53c0310120a40000100a01003013, 0x89a0d63107b4191584202c7e08551906100c0004b90306a000008040500a814a9800c0253c40c7fb2ec7fadd7ac0b6269372403603c08483515a2722e062000028040020a803009052330de8a13ab031febe42bb2ee628ff, 0x1b80dd174562260a09543420e19c7c1ab196b5953904050000028010083320dc1405b134898062fd0691841c2aa038a741f064030321041de73d690650500000200100c0a54c0090540a01880e29c1503c1b88480ca0d02d, 0x39021443bd67b42781480000a004020cc836538118062fc0381420739021443878841071eb0ad84b04a1a0321351cc178674520dc4f450050000028040023320d94e046018bf00e01906a0a41f4600b44d41c89b18817857, 0x45c0a0000050020100300c01c03c6641b2fc5381403584875033c7389a9e1278322400f00d0730760a6168302c6c540d000002014020cc8365381403584819cea00689a93c0780e0185fa39a780644801e01a0e733415823, 0x350326f41447b1340341a4600a06cc15838555ef89a24006c1e07358a06c000040350326f41447a268034158348c20e1557be32e528dc0af3165d92007896c9cac508206c820d3618570538a564a73c5981b00001227457, 0x2138178000463701580094a08c1180004729c1180004608c0040c05408e54023000014660048365381500000201226c120128f4148000080040d81a81937a0a23d89a01a0d2300503660abfd0163fc6c08401600000804, 0x8280a40341a0350326f23047a0a06c9138380ac05813036220531a6134210178a706200c0c05036c300188000020600c00000200c01800035030034de8290691841c06104014a3d05036489909558300188000467a418000, 0x82a07c0000b0347207f81302a06c000017fa0540001a8193780341a82806c05a300522691e9a61100940982814c44c6c81506214c3a16a610ac00f8a50a06d8203330160001f99d0800025d83c8180fc0001a01c4681e000, 0x6a0d40003f4b6108000017ca104002ac46b0401880001606a064de036f591e81f10e81c1480604ab4c6a2a829a0a0128000465601400001606a064de036f591e81f10a81c030c018a4115408004a0940003f59809400004, 0x9a1381614b0980002791698b0301e0b70a20002604d09c2702780008d315f904e00011824cc58180690d84d00011824cc5818068a804c0000a400c127a8a28248000860d5130460000d6370350000d6368430009b662c0c, 0x983142303598b0300600e54c0d4000350863101a80009e119368b408c0002304998b0300d12508c0002a1161d0158000510983142702c98b030060533e01500005320c14c0004e058135ec05300013c020650993160600f, 0x7e08c1e03c000050ba83c0000fc1a8350000507a8350001580a03514a144234c5818031930140000d4278040ca1482702c09a1c01a8000a93160603c22c4401a80006a10c0a014000374688140280002984e058fc021800, 0x40e2680304607a200290f61061301e80007e08c2604c0000104f04c0000681283102a02e064de036f591e81f10e2150389a0520196984206a3508683c29a3e0e384308cbf81e0000463b42300007e10c218000282cc21800, 0x50ee04e0000103284d0000f00d02506205405c0c9bc06deb23d03e21c42a07134f780303d29a49c7b04d14c1383c02f07a0001192309c0012b04d09a0002539509a0001e01a04a0c40a80b8193780dbd647a07c43885, 0x360000321b0340000d40c9bc02c0dbde7ac0a51e81f04aa54122b304e02c0000b0350326f01b7ac8f40f88710a81c1480604a0c42083c07a1342708034a1182783a0aad6c28825000050d505100008c7104f0000fc2704e, 0x9158270000091542300000a8a81300003409c1481b0740981e23b07a6e015075020040000018920f40000b52a0f0940c304e0801e0002881a09e83c0000060903a0000040244d8240246b827000005ea0250000040244d, 0xa84941201604208400021100694698210002585383e54a26c6902100002c9281f02c0840b00083806c128f30a61184b1f60a80000241b0a6000058ba567174278000160680d8250202e95983d04c7502304e7ba7d008000, 0x89c170000018e616c0001009e0f01f0240aa1d4168620b2168001b80ac164000018681580004f0780841f0240aa5542b90214eac9548d30420004e01f0a64ec2a055000014de05400013c1e1b313a0f40983e00002c1e09c, 0x6d4e10650001903286400005257065000052568640000fc310620000525606200018652ca90c200252ca60c20000803e01c0c8190000200f81204f0781742f05f56e180000053aa17c000051421780000537a17400004]
private def sub_c_0_4 : List Nat := [0x161680da1a02013a3f0660d0002061f48200c0fb41c0cc00005c0c0c21883201007c13c1e0240aa1d40386502a0c42d01b0cc1590d05b2fc0841aa2995f070339ed690f88848070000fc8806700000433066000120be066, 0x481048503761c0c569a294c0b004f8350000143c83100002c1940c0c2188320600b406d0d05b02013c1e03e0481543a97e0420d4188684532bd4041c46419e5a1558112d9f106596e424a03480480003001500e1a003800, 0xa2280800002001c0380001613c1083c5a61084e0552fc1680d85b4349e02e06009c0c80382408282c853ee06e8e51bb0e0620d63f21f8d2885302c014001c0000b06401c0804f078154bf05a0b69e0108420368682e09c, 0x6b1fe3f02408038c060a70ccca41e031000004350900e671c3683c0000141a8350006d41a8350009d4a08350000149683200001c2a9550be04010c7f0481007180c0630401880030a2a8188000083281200000a1dc10800, 0x7c414caa855000b6d6003209e0001d01b04a0a4f6be23f47d02a47e06200005c1c0624a0a803a036094148273da0801f02a3a8164138000520940dbdf1feffc090c70780f8000011620f0000078380ac2a9550629802e832, 0x625422e85209a7e9561f402d1f82b85d0bcb00ed14b5c44000eae47420480e8000900740e8000940701a033032380b92700f49240ea8d4b84047e8363a49986fa4c264a1c1c2854e25ce0601d0000b0aa8160b4000ba1da, 0x5609c2685217515c1895009e1542d01d2960583a01600002c038414162e82185209a058853ee47a8e42e3f006e145960a706800c1b0a534cb880c1c402c0000212006c0001f8340680000a11706800005807174f8a0e457, 0x680000f8534620c40001607406c128290128c63fc7e0cc0a8ea0590540020e016012f601d05a02c00005c1c02c2693c29803a09c09c7f8fc81c3342708209505816000a6000c7300a8a813800530006399d403a00005c1c, 0x14e6ac330030301145280e0761920613a0a0e4cae06701c0001f8670ce000f3a5e0ce000a41e30cc000118930ca000028fa0c80000084508a0001186c0c4000119070c00004d278382a61038130700000091b06c00000c25, 0x1c0b80700026c65d7900e00002c1b20784e8682d3d847a1701b8a60ac0d01c02b05e1882b860356114320657c4038331f401a0340019701ae6406800016169ec0340700d90d02b40e15e13a3d0b80dc5302f0c015831065, 0x760ec001e84946d5af83b00001c5382f09ab4ce783900008c1f9f105e0001c9345b40b8000051980600000b00e0582d3d806215d03a1a0560d01b03884e8f42e03714c0bc300560c46ac2283b0c84e806c198fe2082f383, 0x9a38c2280007e08c228450009556884500002c0b3d8062869f11502590663f9eb1d60602e85e0be09d1884105d0300aa780b8704840370720ec140a50d400c1d80000e571698425c4e8c1402800001c290400760ec00005, 0xc41959b04d0cc109ae860000014c106600001c13a7846217976b830d6190328001bc72c3200007e18831000090188310000940cc0e0191c05c93807a60cc513b86200008c5186000001c2f85e0ba15c15ab55c811453812, 0x3e8908208d31d64101c1c144287e0983947a0de3784c0c0698070000462d43000000ef601885740e0ac2f0274629e02e0451a618017052080421d7839112ca42280000e0620605e0baf60189001a60b8840be05029435060, 0x1e63c2064104f01704b1eb09a148209c106e0a00180a0d4b881b80030e488050920140005283b0a00a0140000466641d8008ff1f8a310c4840e00000b00e0ac0b12c4345409285a7c4f6018a070ae0389503b08b1f8a310c, 0x2d80ec004160301742f05f04e3c2064102ba9e04b05609a148218280140ed928030a2114849610060000a0e408a000038880700ec0003f3500e00000a0d4b88050000160581500e82c0c50d4232a04b1028eb2160e00c027, 0x5a0b40000b434fb88523d47217234a370420000583706c0d00b02a01d0581895043400e3fc7e28c43110a1f042271f710a47a8e42e46946e00c0000709a148120320421981d84208ad34178d361a0840002309611400004, 0x2c4b01521a2a003a0b4230620dc1a0030442081085d0bc17c782b50fe258438d344210c1700805800c0019822a0b00000b06e0d81a01605403a0b0312591fe3f22143e084161c87e070416a394651d81080053004c00c73, 0x1c0000700e0000381181601c0000a4bf02c0025dcbc01c0000181a0360941480e0301507f80300001c0181a0740241482503601829c7f8fc5181d8660100902903c18e0f42c8e71b003800005122020000064b20180000b, 0xbe09e062784520380b4c44640540d81f034868a80f04c10722bbf009a148068515804a83b0210aa0a1dd8150000501082100079cf08210000611e85404c3fc0a8150000581081600005261821000052610160000fc074c0, 0x2a14d0d45701a4a82d02b0b89e0929508180380b4c4464fc20405103e0841112e1a44001c9e46140480680007e6041100000e0bc10b2908004805102042000038890700840000709a10c17b2c1120e00f80001600c0c05d, 0x3e80080000b00e00e0e02b01a8f40a85340f09c1b12a05e15caa8521b42e82704f0883e42aaaa29634c078020040000580303616c0d21a2a08a60e4570b4f880680c01e2fc2685229613cba00d00002c0185b45206c0d41c, 0x421054880f000058078400840280d80f0000103181b0000f0079c701e0000301a07803ce38160000043700f00002c0180702a1485d04e0040180d00e08c51801000008654070000160545d04e0a7070aabe200454012846, 0x205c0b80008c094273e23e80580000301603d6984d4529e006a3d02a14c0d21a2a10704e155214f882090939e030353ff2b831ce693a0180000180b4529e006a3d02a14c010168380ad0395584e0d89500f434540929c1, 0x7e08c07cc801e0001183f01e03c0000f99203c0000f01e0000a4ca01e00006a3d02a14d3c00f09a0301281100c0f06383d0b239c6c00c00000c0581501811807ad309a8a4068d70a7070aa81647005c1004725004408800, 0x6f00180000503c0780003f04008000014410080000041b60100003f42207c0001b5a0076064bb95c06c0001d8181865dad095806c0001153004c53013000a6000c7318e0440000f02203c0001d818b426301100003c07800, 0x4902f0080000460fcf980600000c0584904a0300dcaf02a07c0200609a0080200000602c0383a01804c078200372bc0fbf006111c858eb00c1e00a846022a60068d747a0f00b8fb0100ec1a81028c0798784e3de4a11c0f8, 0x4aa3c8080000020200400026c61965008000a6000c7339a0180000b00e00c0601303a06d404b496c03c0880d1ae0542983a04a010b4016820f7c5d1eb96e05e2383e0248e02c02b0ae018042c46540400200002804008000, 0x1a034004923680340001443a020000dd00c018004923640180000b0060300981d036a025a4b60084965b95003401808a9801a35d1e89c47642809058010c38080fb0020040000102c0040013632ebd40b00002804008000, 0x180740780109a008f941000c1480a804434138a800e06a190ddb5d6f65d052ba10140000180c0372bc0780109a008f90087e00340201a0a4028080430840443832614a0200003f022044000142720440003f16e040000dd, 0xe0540601d01e04c0da809692d80201a4345409284e96e004268520047c803410010038050350c86ec028fb6baea4ba00d0020001f80d01a0002400d01a00025033038064701724e067cc700d000014a380500002c01807, 0x400c0097e0020000181a0060000183a0060000080900600001053004000010180040000140c00400000cde00400005803]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4
private def subTree_s : CTree := (.leaf 11 11 2047 63 2259 95 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
