import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,5,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 850592) = true := by decide
private def ptags_0 : List Nat := [0x780630002e0630002b0630000f063, 0xc00f28b1c00f18b1800f18b1003518b, 0x5d4710004d4710004947101c00f28b, 0x5d871000498710005d671000496710, 0x49c710005da710004da7100049a710, 0x4de7100049e710005dc710004dc710, 0x526710005a471000564710004a0710, 0x5ea710005e871000568710005a6710, 0x59881000498810005d6810005d4810, 0x5da8100059a810004da8100049a810, 0x4de8100049e810004dc8100049c810, 0x5a481000564810005e2810004a0810, 0x5e881000568810005a681000526810, 0x4d6910005d4910004d4910005ea810, 0x5da910004da910004d8910005d6910, 0x5e2910004e0910004de910004dc910, 0x5a691000526910005a491000564910, 0x4d6a10005ea910005e891000568910, 0x5d8a10004d8a1000498a10005d6a10, 0x4dab100049ab10005a6a10005a4a10, 0x5a4b10005dcb100049cb10005dab10, 0x5a6c10005a4c10004a0c10005a6b10, 0x5a4d10004a0d10005ded100059ed10, 0x5a6e10005a4e10004a0e10005a6d10, 0x5a7010005a5010005a6f10005a4f10, 0x5eb410005ab410005a9310005ab210, 0x4d661800456618004d461800454618, 0x45c618004da6180045a61800458618, 0x55e6180045e6180059c618004dc618, 0x5a461800564618005e261800460618, 0x5a861800568618005a661800526618, 0x4d481800454818005ea618005aa618, 0x45a81800458818004d681800456818, 0x55c818004dc8180045c818004da818, 0x564818005e2818004608180045e818, 0x568818005a681800526818005a4818, 0x4d491800454918005aa818005a8818, 0x556918004d69180045691800554918, 0x55a918004da9180045a91800458918, 0x4609180045e9180055c9180045c918, 0x526918005a491800564918005e2918, 0x5e8918005a891800568918005a6918, 0x4d6a1800456a18005ea918005aa918, 0x5a6a1800558a18004d8a1800458a18, 0x4dcb180045cb18004dab18005aaa18, 0x460c180045ec18005aab18005a6b18, 0x460d180045ed18005aac18005a6c18, 0x460e180045ee18005aad18005a6d18, 0x5a7018005a6f18005aae18005a6e18, 0x5eb418005ab418005a9318005ab218, 0x456520005145200049452000454520, 0x45a520004585200051652000496520, 0x49e5200045e5200045c5200051a520, 0x564520005e2520004605200051e520, 0x568520005a652000526520005a4520, 0x5ea520005aa520005e8520005a8520, 0x5d672000496720005d472000494720, 0x49e7200049c7200049a72000498720, 0x5a472000564720005e2720004a0720, 0x5e8720005a8720005a672000526720, 0x45692000454920005ea720005aa720, 0x45e9200045c9200045a92000458920, 0x5a492000564920005e292000460920, 0x5a892000568920005a692000526920, 0x456a20005ea920005aa920005e8920, 0x498a2000458a20005d6a2000496a20, 0x5e8a2000568a2000564a20005e2a20, 0x5e2b200049cb200045cb200049ab20, 0x460c200045ec20005e8b2000564b20, 0x45ed2000568c2000564c20005e2c20, 0x564d20005e2d20004a0d2000460d20, 0x5e2e2000460e200045ee20005e8d20, 0x568f20005e2f2000568e2000564e20, 0x5ab2200056902000565020005e3020, 0x454628005eb420005ab420005a9320, 0x458628004966280045662800494628, 0x51c6280045c6280049a6280045a628, 0x5e2628004606280049e6280045e628, 0x5a662800526628005a462800564628, 0x5aa628005e8628005a862800568628, 0x4568280049482800454828005ea628, 0x49a8280045a8280045882800496828, 0x4608280045e8280049c8280045c828, 0x526828005a482800564828005e2828, 0x5e8828005a882800568828005a6828, 0x496a2800456a28005ea828005aa828, 0x49cb28005a4a2800498a2800458a28, 0x460c280045ec28005a8b28005a4b28, 0x520d2800460d280045ed28005a4c28, 0x460e280045ee28005a8d28005a4d28, 0x5a5028005a4f28005a6e28005a4e28, 0x5ab428005a9328005ab228005a9028, 0x5d4730004d473000494730005eb428, 0x4da7300049a730004d8730005d6730, 0x4de730004dc7300049c730005da730, 0x5a473000564730005e2730004a0730, 0x5a873000568730005a673000526730, 0x456a30005ea730005aa730005e8730, 0x458a30005d6a30004d6a3000496a30, 0x5e8a3000564a30005e2a3000498a30, 0x45cb30004dab300049ab30005eaa30, 0x5e8b3000564b30005e2b300049cb30, 0x564c30005e2c3000460c30005eab30, 0x5ded300059ed300045ed30005a8c30, 0x564d30005e2d30004e0d3000460d30, 0x45ee30005ead30005e8d30005a8d30, 0x4a0e3000460e300059ee30004dee30, 0x5e2f30005a8e3000564e30005e2e30, 0x5eaf30005e8f30005a8f3000564f30, 0x5ab230005a903000565030005e3030, 0x4d6a38005eb430005ab430005a9330, 0x5d8a38004d8a3800498a38005d6a38, 0x49cb38005dab38004dab38005a6a38, 0x5a6c38005a4c38005a6b38005dcb38, 0x5a6d38005a4d38005e0d38005ded38, 0x5a4f38005a6e38005a4e38004a0e38, 0x5ab238005a7038005a5038005a6f38, 0x4d6a40005eb438005ab438005a9338, 0x4d8a4000498a4000458a40005d6a40, 0x5aaa40005e8a4000526a40005e2a40, 0x5e2b400049cb40004dab40005eaa40, 0x45ec40005eab40005e8b4000526b40, 0x5aac4000526c40005e2c4000460c40, 0x4a0d4000460d40005ded400045ed40, 0x5ead40005aad40005e8d40005e2d40, 0x5aae4000526e40005e2e4000460e40, 0x5aaf40005e8f4000526f40005e2f40, 0x5a9340005ab240005e3040005eaf40, 0x4d6a4800456a48005eb440005ab440, 0x5e2a48004d8a4800458a48005d6a48, 0x4dab48005eaa4800568a4800526a48, 0x5eab48005e2b48004dcb480045cb48, 0x5e2c4800460c48004dec480045ec48, 0x5e2d48004e0d4800460d4800526c48, 0x4dee480045ee48005ead4800526d48, 0x568e48005e2e4800460e480055ee48, 0x5e304800568f4800526f48005e2f48, 0x5a9348005ab2480056904800527048, 0x564b50005e2b50005eb448005ab448, 0x568b50005a6b5000526b50005a4b50, 0x5e2c50005eab50005aab50005e8b50, 0x5a6c5000526c50005a4c5000564c50, 0x5aac50005e8c50005a8c5000568c50, 0x5ab450005a9350005ab250005eac50, 0x5a4d5800564d58005e2d58005eb450, 0x5e8d5800568d58005a6d5800526d58, 0x5a4e5800564e58005e2e58005ead58, 0x5a8e5800568e58005a6e5800526e58, 0x5ab258005eae58005aae58005e8e58, 0x5e2f60005eb458005ab458005a9358, 0x5a8f60005a6f60005a4f6000564f60, 0x5e3060005eaf60005aaf60005e8f60, 0x5a706000527060005a506000565060, 0x5a9360005ab260005e9060005a9060, 0x564f68005e2f68005eb460005ab460, 0x568f68005a6f6800526f68005a4f68, 0x5eaf68005aaf68005e8f68005a8f68, 0x527068005a506800565068005e3068, 0x5e9068005a906800569068005a7068, 0x5ab468005a9368005ab268005eb068, 0x5a4f7000564f70005e2f70005eb468, 0x5a8f7000568f70005a6f7000526f70, 0x5e3070005eaf70005aaf70005e8f70, 0x5a707000527070005a507000565070, 0x5ab270005ab070005a907000569070, 0x5ab278005eb470005ab470005a9370, 0x5ab280005eb478005ab478005a9378, 0x910620108906201005ab480005a9380, 0xb9062010b1062010a9062010a106201, 0xa9462010a1462010914620108946201, 0xac462010a4462010b9462010b146201, 0xbcc62010acc62010bc862010b446201, 0xa9882010a188201091882010bd86201, 0xbcc82010bc882010b9882010b188201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8a2010bcca2010bc8a2010b44a201, 0xb44c2010ac4c2010a44c2010944c201, 0x9ca22010bd8c2010bccc2010bc8c201, 0xa48830109c883010ace22010a4a2201, 0xbd883010bcc83010acc83010bc88301, 0xa9ca3010a1ca301099ca301091ca301, 0xbc8a3010a48a3010b9ca3010b1ca301, 0x944e3010bd8a3010bcca3010acca301, 0xacce3010bc8e3010a48e3010b44e301, 0xa4a230109ca23010bd8e3010bcce301, 0x9a0c4010920c4010bce43010ace2301, 0xba0c4010b20c4010aa0c4010a20c401, 0xaccc4010bc8c4010a48c40109c8c401, 0xa49040109c904010bd8c4010bccc401, 0xbd904010bcd04010acd04010bc90401, 0x9a4e5010924e50108a4e5010bce4401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010bc8e5010a48e5010944e501, 0x9c925010ac525010bd8e5010bcce501, 0xbcd25010acd25010bc925010a492501, 0xace25010a4a250109ca25010bd92501, 0xa25060109a50601092506010bce4501, 0x9c906010ba506010b2506010aa50601, 0xbcd06010acd06010bc906010a490601, 0xbc926010a49260109c926010bd90601, 0x9ca26010bd926010bcd26010acd2601, 0x92507010bce46010ace26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xa49070109c907010ac507010ba50701, 0xbd907010bcd07010acd07010bc90701, 0x9c927010b4527010ac527010a452701, 0xbd927010acd27010bc927010a492701, 0xbce47010ace27010a4a270109ca2701, 0xa49280109c928010b4528010ac52801, 0xbd928010bcd28010acd28010bc92801, 0xbce48010ace28010a4a280109ca2801, 0xbce49010ace29010a4a290109ca2901, 0x6b08311082c83110828831107288311, 0x6a8a311083c83110734831107308311, 0x7aca3110828a31107a8a3110728a311, 0x734a3110730a31106b0a311082ca311, 0xa3d43110a3943110a35431107354311, 0xa3d6311083d63110a3163110a414311, 0x6a8c4110a3983110a35831107358311, 0x82cc4110828c41107a8c4110728c411, 0x83cc4110734c4110730c41106b0c411, 0xb3944110ab944110b3544110ab54411, 0xab164110b4144110ac144110abd4411, 0xab9a4110b3984110b4164110ac16411, 0xab945110b3545110ab5451107354511, 0xac145110abd4511083d45110b394511, 0xb3d65110abd65110ab165110b414511, 0xab58511073585110b4165110ac16511, 0xac1e5110ab9a5110ab985110b358511, 0xa3946110ab546110a35461107354611, 0xa3166110ac146110a3d46110ab94611, 0xa3586110ac166110abd66110a3d6611, 0xab9a6110a39a6110a3986110ab58611, 0xbb944190b3944190b35441907354419, 0xbc144190b4144190bbd44190b3d4419, 0xbc164190b416419083d64190b316419, 0xbb984190b3984190bb584190b358419, 0x6a8e5190bc1e4190bb9a4190b39a419, 0x7ace5190828e51907a8e5190728e519, 0x734e5190730e51906b0e519082ce519, 0xbc145190bbd45190bb9451907354519, 0xbb985190bb58519073585190bc16519, 0xa354719073547190bc1e5190bb9a519, 0xa4147190a3d47190b3947190a394719, 0x83d67190b3167190a3167190b414719, 0xa3987190a3587190a4167190a3d6719, 0x7a906210729062106a906210a39a719, 0x6b10621082d0621062d062108290621, 0x7354621083d06210735062107310621, 0xb3d4621083d46210b3946210b354621, 0xb358621083d66210b3166210b414621, 0x83d4821073548210bb986210b398621, 0x9c168210b3168210b41482109c14821, 0xb3988210b358821073588210b416821, 0x6a927290b39a82109b9a8210bb98821, 0x83d272906b127290829272907292729, 0xac147290abd47290ab947290ab54729, 0xac167290abd6729083d67290ab16729, 0x73549290ab9a7290ab5872907358729, 0xb4149290bb949290b3949290b354929, 0xb3d69290bb169290b3169290bc14929, 0xb3989290bb589290b35892907358929, 0x6a928310bc1e9290bb9a9290bb98929, 0x62d28310829283107a9283107292831, 0x73528310731283106b12831082d2831, 0xab548310a35483107354831083d2831, 0xa3d4831083d48310ab948310a394831, 0xa3168310ac148310a4148310abd4831, 0xa4168310abd68310a3d68310ab16831, 0xab588310a358831073588310ac16831, 0xac1e8310ab9a8310ab988310a398831, 0x83d49310b3549310935493107354931, 0xb3169310b414931094149310b3d4931, 0x73589310b416931094169310b3d6931, 0x941e9310b39a9310b3989310b358931, 0x82d2839082928390729283906a92839, 0x7354839083d28390735283907312839, 0xac148390a3d48390a3948390a354839, 0x73588390ac168390abd68390ab16839, 0xac1e8390ab9a8390ab988390ab58839, 0xa3d49390a3949390b3549390a354939, 0xa3589390a3169390b4149390a414939, 0xb3d49410b3949410b35494107354941, 0x73589410b4169410b3169410b414941, 0x3a1820b39a9410b3989410b358941, 0x5a182000521820004a18200042182, 0x5b982000539820006a18200062182, 0x6e1820006c1820005418200063982, 0x6e2020005ca020006c20200054202, 0x5b282000532820004b28200043282, 0x5ba8200053a820006b28200063282, 0x6c282000542820004c28200063a82, 0x543020004c3020006e2820005ca82, 0x4c3820006e3020005cb020006c302, 0x4390a0006cc020005cb8200054382, 0x5410a0006390a0005b90a0005390a, 0x6e10a0006c90a0005c90a0006c10a, 0x5b28a0005328a0004328a0003b28a, 0x53a8a0004ba8a0006b28a0006328a, 0x6e28a0005428a00063a8a0005ba8a, 0x6cb0a0005cb0a0006c30a0005430a, 0x5cb8a0005438a0004c38a0006e30a, 0x4a192000421920003a1920006cc0a, 0x6a192000621920005a19200052192, 0x54192000639920005b99200053992, 0x6e1920006c9920005c9920006c192, 0x5ca120006c212000542120004c212, 0x543920004c3920006e2120006ca12, 0x53a1a0004ba1a0006cc120005cb92, 0x5421a0004c21a00063a1a0005ba1a, 0x6e21a0006ca1a0005ca1a0006c21a, 0x6cc1a0005cb9a0005439a0004c39a, 0x4c32a0006cc220005cba2000543a2, 0x6cb2a0005cb2a0006c32a0005432a, 0x5cbaa000543aa0004c3aa0006e32a, 0xc000000040006cc320006cc2a, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1b4000001a4000001940000017c, 0x1f4000001dc000001d4000001cc, 0x564000005540000033400000204, 0x59c00000594000005740000056c, 0x5e4000005d4000005bc000005a4, 0x67c00000674000005fc000005ec, 0x6c4000006bc0000069c00000684, 0x9b4000009a40000099400000774, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xcd400000bcc00000bc400000bb4, 0xcfc00000cec00000ce400000cdc, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xe9400000e8400000e7c00000e6c, 0xf1c00000f0c00000efc00000ef4, 0xf8400000f6400000f4c00000f34, 0xfc400000fac00000fa400000f9c, 0x101400000ffc00000ff400000fd4, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x11140000110c0000110400001084, 0x113c000011340000112c00001124, 0x11640000115c0000115400001144, 0x121c00001194000011840000116c, 0x1274000012640000124c00001234, 0x1344000013340000132c00001324, 0x1374000013640000135c0000134c, 0x13a40000139c000013940000138c, 0x1454000014440000143c000013b4, 0x14740000146c000014640000145c, 0x14b40000149c000014840000147c, 0x154c000014f4000014e4000014cc, 0x16740000165c0000157400001564, 0x17740000176c0000176400001684, 0x17940000178c000017840000177c, 0x17b4000017ac000017a40000179c, 0x17c4000017bc]
private def c_0_0 : List Nat := [0xecc5eda800a2540c508401f4a9020000b4b2dada000add38a6aa819bd3513f2959ad6cc00297add6c270cd65296c80056eb613594ba959c56c4005afb233566a297b60002c8a7e9bd6bc0027f50137ec8800b0363ec8d8f, 0xa24b5adbadd5b806d6e00053e3aadb8000ca19d64d13000a7e83d07000a7e83506000a7c6bd12000a7d601381aeada778009df4494fa9f00140e9cd4805c10000513a4b498205b5b6c0b8a6aaa05c0018bb2d2fd6d80008b, 0xa276ec0050354b41282d06a0f6e6842d62fd6e80029f29a4e06baecb7200281aa5a0941683507a24b59555b75bb42155b2464a6e43cac45cb44c3dac3b70000342ac594314332ad5ba00281aa55c6b90632ada26ab0642cd, 0xa156fa85d0b000a7c7d5be000be577ab25b940d52ae7a260bd568c511ab94632ab5baae494aee376ba98a90262ccb0c207a5a6c909f4efb7a00281aac594314642ad55619ade000564b7281db85df6e9923253726ed622c3, 0xd3aa45c4000d36a42c859210ea40009e73d6e180057a4f0a0310b84001923255886e6e080053f3c6e000053f3c2df800a900badd80056540e8250554b41a83adcb776f289dbda2542d923255886e681800a116de84b00, 0x5785bae4000592b20334f2588b055eaba274b040029fb880b964ac811771821b501f4119525c7000b2564066b8a0d03432a03eb58a6abd574af0b75c6000a7d64ac80cca91552b11ae3155eaba2dcb51882a82de0797edc5, 0x1f435d542d4b6acb555020b98002e493a1b2d14a7b1d27172c3b2aa0d17300013a2dcaa03bab4b9572c0014f118c598a902b940014fb455ea3e9a2800546ad43c5c9000a7d64ac80cd6d8508fa5d8a90bf0685ac4e15eaba, 0x1aec2ae700053f710175c79e13c560dc8a2b45164ac80cd731548c59de1a1542a2b9aac9a2dc90f04e44694e62cc54815cc000aa1510d8b9a0014fdc405d71e784f15837228ad14592b203316eb98c495914f1b2a8d7c0c5, 0xa29732e72ec0eca90345cf05c002e25ce5d84e188b0a0ecb580f8465faca8b7950552d306288d550a897c5cf25173c0029fb88ac9a2dc90f02358b31d2041d89c2d6614c440f8fa08cbe57eb2a1fc548a8346b9e0014f8fa, 0x2fd499642c90cc07d9f2f7546be05188d698800a8b2a61a1197b800b91742e88ec5fe36ca8af75ee0017caf51b623554dd1000cb18b0ec300acae80001f828d7caa91b77200029f9e13c6a85c405cb2164866b8eb06e4515, 0x546ad5590c554428c7d8eb55ecb1a40fa66c3a96b07664e1e8c12e055e0014f868b92a8d590c511aa89a631a1d6544478765c0c3557ad60383e8230ea66aabc0029f6063a80fb3ea4c0014fcf09e33c976076270a916b311, 0x9f44a0762a25fe320b79515a6ccc0e0d7000cb58681f2de5457eb47086cb40029fb76b24342c80cc3f1138a39f4aa4b7b36a694d47d31765a07d7e843200d1c18ae95e86ed5a3151be231544f80013e27cb36000a7c345c9, 0xabc7e22714640154af42a27fda32af000c346d9515d04f191aaf1be4a1542f31447fda32af000ad1512f630e288aaafe55e0014fcf09e33ca79cf5b76b25640665ee35d88abe0d149957cf8ba0cb47d549a943a99b2d6, 0x16ec6baba1ae002ddac95901986b88b29b7196b31157c10c2301f0681a157dc9546ad5590a318ac35542a22785007db211ae00188aaf65b74186b022deabc000fc44e28c802b2552bd17b877118c5596800550a886faf7, 0x54636c9e12862c544ffaf6a520006288d658c58ea527a500003d1825c149c0001b060cb27c8000843f051aa39f00003b17e5acd180029f9e13c6795bba4f4d294535a534ba9552da574b15780061cc3cb7abd0361097f940, 0xb86cda7d0d95533bc62868b9b4b0002c85921995e96e274af163868a560019eb3e0394a80029f05d6ee784f1a6235ea8d52aa74c0a04f29e73d557b369f5552dcb469f0c467cd2964f724762ff65836ca8ae8a52002942a9, 0x53f3eaddcf09e37457fdc957a750c04f29e6c8e7ab36a68cfe9a8ee1f4be6e90000361097fdd10013e69718062c234a7aa9b900017fb2c29f4b800554a5b4b4004f89f37246c8ec5ff4b400552aa2b2164ac10cd7269552b, 0x1f4be679800b925b86c94f27574d6397f0d0aa15a0a2254c557a201baa0014fd2905d6ee784f1aa354e96cfab91748b713a64774cea01a2feaf1542b464d3cc514f562acd99b8fa5e4c590092a5e9750002d45fc28ae9800, 0xa520baddcf344e28e7adc95523f0b713aba6750bfb156423f97caf01e44ad7108b63a53d00af49e6000212c859219a7a80053f4a4175bb9e13c6ea2c8592b04335c9ba17557fabd3a83b0c04f39f4c8e7ab36a68cfe9a8ee, 0x55374851cf3000a7e94dbb9e13c5642c95834ac335b965a1a1602c7274cb40029fb76b2164866b934a695cf09e2b041752c9e77509d5d558f7418e88b06971996b2d00019954cef146316945cd5444a97a034062d32ea000, 0x45040185aee2de1ed69cf3000a7e9482eb773c278d2c65b546a9d2d9e74acb713aba6aa0bf8a2568c54465d25e84a895af265a0010120163b748005d1ba4aa451d2b000a7c175299e13c6ddd2c65b546a9d2d034196e996e, 0x372c4192dc366d4b8ea18267b4b4000a39eaa8e9600053e0ba9496eba6cb6ddcf09e33e9592ef5cf546a91d40354b95e2a844e28e7acf2b7370c462a366cc569a5351f56d58bb0055475e79b2a5fa0d06eab35421ee95800, 0xcc1a154dcd18b750002e7aa954ea8ac8592b143306855373462d2d000a7d96b27a533fc175bb9e13c4b75d3a563667ecfba594b6aa31aaa7545642c9ba81998cab53734ac002c958a0d2ea000aa554ea98002dc53d7593c, 0x63237017aa2baa000a815266460993b1b5d06ec6d2b3ba80002352d654c50c252d000314342a25a80d0a8152698cac469035f14b40032a62861295800a520baddb2d64f4ae96dd4aa354ae8aa91474a196800590b25592c5, 0x18b4a44694e62ccac20a2ab9aa8a95afd5f34b46e0ee5b4be0630345437500029f5523157f9d45a96ecb8b0da5a3b27d336a68cfe9a8ee1f4be69680018ab52e4ab5a5b75295a2a6577543e13d276a846d0dc5e14b4002b3, 0x5ea4a9012f4bac00173d54baa0014f82eaa354996d29b773c278dd42dd74cea01aa5caf1542279e56e4463150ecb58c3dd4000a7c17551aa5745548a39e13c6ddabd9e56e586b2d68d4d29a8fa5fe7519f9d5ba61da77dc3, 0x67f7257c8eeaa40014fb2da520baddcf09e3546a9553ba9552eadd62dd746e4aa957a28e795b95fec35a31d4a68cfe9a8ee1f4be6a880005d546a9dd4bab552a932db7774c0d17f578aa161ab4b72314510765acc54792d0, 0xa3ec415e515a4236c3417ea44be558d231f428d9e554000364b75d35acaa8102a856972c510f2254c557aaf440554c0029fb77545642c90cd3c278ac165b4a4172a957a28c62db99debfd86b460d14d2955cda6a751590fa, 0x642cf0c302e000a7c17529aa45bae9b2d9e13c6ddd515821d9642c90cd7246ccfaaa94a99b17eb86d028a3105780728b16f1b61a28bad35f2ac68c0c61f428c62ace6783c6aa00053f7246c96eba61da921d42ff54c9c514, 0xa980027932464aaf0dcd1358952c0029fa93556a7d4a65b4a400556a9753aa654d65a0014fdbb9e13c41752965b545642c95821983b5522dd74eaa2b21b34b151ab518aaa0342b95557149c04308b4518834fa2a4f07d17e, 0xd00816b138620aecb7ab0000ac289abcb72b58c38f2568ac0002a356a315542b056000158068040b589c3105765bd5800053eaa89c5146214568b16f2785fa8babba300787d2fd5a6cf0228c630cac190843560002da8a1, 0x63b550005136205bc9e2bb58e1a2a90002dd74edd876560365592e729f535138a39eaac6a72bc5516e4462d662a61ea88000d00816b138620aecb7d4e0014b98b0f130cba95a02fa9a002e9d2c560ac0002b0548b4062aa8, 0xba800177ad01b353c0029f64f3c278dbb2dd52ea95b9aa9751552c5b6a06850d2fa93556a7aaf65acb40013cb761a0102c95acc140d08b304cc59a14fba80014fcf09e36ecb754b64f54adcd1358ead4100d95acb9c4594f, 0x3a801d91d2c1b37527987b654bf41a0dd54201c0029f2dd74e784f1b7752c1755165aaf2dcd29a98b58ebaa818b53c7533e3a8289653272786e585adaba94b151d2e6581998c95354ebf40380700036573aeea5c374802fd, 0xb9e81dbba26ac8179b95dc4ad755c2a244f18894fb7f702e0dc39f40b803b36a52c7d57dbea5ec300d22867ecb0c132d000a7edd82ea533c27896ea97532e9d5165aaf1545b918a2896b2aa3af53c7d0ea1e4c5d9f2b4, 0xa9ebfd830a71e0bf5690000fb49cc354f000b69695b5a986087690160ccd6dbad200140edfdc0b7744ee0ab25ce0bcdcaee256baae15c3a244f188cff65b3fa7e336a68abe9ad2fb7d5300d3005cccfc7807a304a8eea32d, 0x5463b87f52eb84000628c70fab317512baa200289dc10ecaa55ecefa241a1a32d6a680829ab2bb7c105a830d450c7c3e1bb542ba895b2d00140eddd13b82ac97382f372bb895aeab8544996aa99de1f43d06859cb486d2a7, 0xeccb6e1138a2947e8ad21b6f45a91517a47466df51aa37470b73101b6a8ea8ad4034b7d9d0075a40014fd1aa340014fd22a440014fd16a2c0014fd15a2a0003b02fa26d196b2aaa680829ab3f6576f820b0a6a05b96a551, 0x65b70adf549a53756a502e5a25ba7fabd9fd70e7e336b8400281dbba27706dfdc056552694d4a05d541688419fec1e7f5c39f8cdaea800b6ace96f88d146c5ae1000b6e75d9f32d00140eddd13b83491592e705eb4993aed, 0x53e8a114b506163e86daf9bae002e730e5765beeb000a076ee89ad256b705592e705f70995841aa14a6df54c6a1759730c614ab318b12b25223d7b5c200031446b161fc40852acebac00169503b7744ee0dbfb80b9d5901a, 0x6548a114b0b00c0000f985542c9c3cdd600053d8b16e00ca8434034550c74ddab4b94018000060f2ba1898fe00c00281dbba2770ae0db55621a154ad256aac97382faa0c8294dd629e5b98b54ebaecad8f902376baaa7000, 0x1f4758eaafe5a8cfd82102118cd86daeab86bb4ddabcaa4018000fa1b63f97e31e3023e80029f5f2bb47d1816a0c80c2ae25c22947d00053e01d8914f62c366dd82ea533c27896ea97530b78dd620bbadcad6554b68035d6, 0x2dc3e800503b7744ee12a95a4ad6e0ab25ce0bedaab1a9c1059581a040b7d800061f54498716f1f4002dfdc05653e80353161f3cae1b3655f4be980fa000a7c6ccfa00ec48a7dbb05d4a6784f12dd52ea631600d75d7eb1f, 0x2dcaa173ab23a83ca972b408489cc3b275c4a8d5a87d5c400173d2e2dd752798795fab306eae20016fee05bbb7370d9b534a6b6faa63005543c2eb2ee5a400281dbb5ceaca8982fb84aa47d5bea520baa804165606968dd5, 0x622c9cb793c5aec74640305eead6780005a2b60a05125f80007d503b7f702ddae75653fca78072dd3faa5abc5513f2895c366d4d157d35a5f6faa63005ccb49712fe67e89d8b32c9f2609768ee54631c3eacc5684ad71000, 0x2813ce7954e0016d4551035453cc005bb05d3c694d14578c3edf5152e2c02dbcf00003ea81dbb564b8a784f1578c3cb82e20016fee04f2b873ea98b3655f4be984f1000b887d503b7f702ddae7564b457e1401173ca89076, 0x1b4ad1512ed00aad48032a2a0bd9a3a0200a0028a2bda2b3d6e8db7a5cd000edc2000b887d503b76b9d594f05a2bf2a75d128022ee0aa9a255303b54964f52adbb063a8cacffb1da9e6e55a2ee257538005bfb816ed68afc, 0x3765397eb2a2765418dae200140edd8fa5956fee02e7564b8aa75c29e54480282ea536faa630d5b628c02800a9d3fe7f4fc5c43ea81dbfb816ed594f2a2570d9b53455f4d697dbea9974586ae65b6319690a5598b4d8612b, 0xb7cc82dfdc05cf3ca8954c68cabe97ae229e5b9540c5a9d4b98b4f93a8a8d9f8ee304bb6a70001f4aca81cf02dcaa062805b7754294dbe6a0b2822228546c7c7f0065da6e6a7000600d419030d5b6295140c55b4c7d54185, 0xa0002222814aa8d8fafd1fc37576acc0f28a0005bb61a112e0aa9a98295731410014495e1411c0ad07000000b40eddab2aa14a6df3501f4b2973cf0a9d4515e5152dd6dd5eb3a0893e67800056540c7d4f000b6eea8529, 0x16e55d9712dec40a080064b704ddd135863e800503b7f702ddae75643e965005aa14a6df3206a13c07030a6013fedbcfea2b3f0a0d1429e5ba792af55153297ae65a48a2973169f27519f9825da3b9518c70fab315a12b, 0x5a0a8c458305f13c0000055f2bbe81dbb252bb8ddac35696e46fabc5da00002af95df40edfdc0b76b9d5930a29e5ba97348a96af15408b68cabd66d2f18a7516833f1dcb48005bfb816ed9b346b86504342bc2dc5c187a28, 0x2820816b2ed00140eddab2aa14a402af95deb9d69513b8353166aa40d05058530068c5ba9702067eb50770c59e0b4800503b76acaa852900ab9d692ed9e0d216688ba98be2e08305a40006288d550d20b717029ac3da4000, 0x63ec78dc80600140eddab2aa14a402dbfb80b9d690a159b3e976b4866d3d2e1abc2dc5c187ad20013ca7a4f69e800166af9b774568a4f155e5ba9752f55075062b3f5a03b9a400000aa9281dbb5ceaca8982f08e1a2e0b2b, 0x5d6538813155a4002dfdc0b76cd9a35c327eaed14000a076ed59550a5201577ae7a98b35524fa4514568a5b99e2b58b70069e0315542d4040018002b2a06016ddd50a5353166aef5493e914515a293c4b72d25f375c7f006, 0x376ad1692a957a31446db99e2aa16b2e229c6158aa2a5faca86e2ed3721f18daa1062b48002b562c4097680000abbcddab4a076ed652b2aa14a47d54c59b3e8032e706019914515a296e557adba5e3167c84463c6e678aa8, 0x63ead4dd9850f8ba97eaa11b801800005a076ed59550a52bbc7d54c548b34032f95ceb497731f2523f67835063c31446a2a08caa1512eb1b8aed53cf114e5397fb15a9eb4800503b76b2802ab2aa14a5778faa98b34032e7, 0x552bfee886603a8a19ea28000c5446b166586e43e184636b4cb89701b8c3550a2a0634ad7100005e1058aad200140edd8055de3e97cae756554294d4c00cb35522d2a260bc342a957a316dcad6040cad6a0476a0c35148fe, 0x82b499598600a00062aa85443711414e5c43fd8ab2b30cc04003145fa0d0eb1d554eb80632e20013c587a280001d966cfab766ed69228118aa0a74f1280c3d8097168c500001bb5a4ad2ddaca0ecc55138a2550b89682f7, 0x5d63169632c280105542a21b83fd712e2000502e9b2b05e558a72a268c372a0b0f280000ea1863acb498ab3e550559a3140000a7ea0006000b9d59503b7601577af91f40183b2cd54850177129a593c046aeb5f0cb18082f, 0x672b4caa2023a8d19970ed000b897e9851dab847680027e3696d2e2000be494ae700b4e5778fa0ecb4046af85d63169e53da7c019522b25c4c7c7eb5063c1183d30114ea9c6d2d95b45c56c80011acb294182670c040008d, 0xc3b57715468c4e09fabb61e1a16506657aaf0b70ed001456a0d142a800002d395de3e83b2f95ceac894ad018a23575af85b26ec3e0eda58b49962a85446106e2d31da00094aeb0f86e69c8fa0ecc787e8ed14acb0c252b, 0x5c200289abd2dd5496c8001da0169cae756541282aa5b7141a895bca0f44c17aadb82236845b76016f9a13411468a5a70fa0000169caef1f43b68250554b6f683138b7941d6b5082fc3b400005a72bbc7d53ca7a1da9f2a4, 0x2dcc40b7abb0d0ac462ad45c40780d1bb5a6bf59d2ee14e115963162803b40001a5d4c5479041206ce9710005640169cd3a1f54ee9e53da7c018aa5bfb813dee1d14a2d45e8cd1aa3747076dbe5cec8193ad9594af2e116e, 0x600b7c7d2ca1c0af19016eb843e80051305e0695eb2b29e5b9882d42deaec342b11535458b0fa0000169cd3ca74b9d590ed1f56fe9dd3db816fa9f0062a96de7bdb660170e8a516a2f4668d51ba38b843b0e0a260bd5e94f, 0x564b9c02d39a754f076adcb7f4ee9edc0a7c018aa4f7b874528b517a3346a8dd1c1f41d850b2064ebbd6caca579708b7005000ac802d39a743b56e53ba794f69f0062a96fee04f7b874528b517a3346a8dd1c5ceb36df5b7, 0x1f4c9d6cd1c5743b4002ca5783b55d2c92dc1995e8ed0014528ad16a2e3b68e30f61c3e9923252763b400518a3346e8d0fa000af165514a2b45a8baa500b734b70d8190af55a0660fca9c9e97164b46050b0d64010876800, 0xa3c5bc0d2bb5fcb5020845152c498fafda5c6115700054b6fee0514a2b45a8baba590b2560866a30af4b70d9578c415aaa30d04f1572a4b8a316df045086b51a832162661a9615165850000514a2b45a8baa51db44ee0876, 0x55d47187b0e1f4c919293b1da000028ed2814528ad16a2eab9652bcb9a5b86c2bd5681995d97127ab596db255676dcbf07d1f4bca8ed1eba206d8faff200ab8000051da5028a515a2d45e89dc157a3e8b70d9a3ac415aaa3, 0xeca956c800080af5604efa24aca792a4582501640005c8ae8642ad55944d6080018e31972aba001495574f2a26501622ad0f0ac8000ed9e4c96e0d13594b0c33140558aac3daae0016fee01400000168a515a2d45c76940, 0x5b14c298ae7000544aaaf65c4000200675894915a868270b668a51f54ab8558aa4a2b484b70d92fd489885232de36edf2e203cb517f0c518e2a56633c1deac4002d35fa318638a759cb519e0f15c400187b0e2deb8400138, 0xa0d41e8417e606c46de5130353bd56ab92deae8628db1d8b4d6a2b8038c05848419f0cad9615557000022843676c04000685941996eaac55ab9063aef00050173876b86bb27b88b5dc0029a541a6a01a9f53cb72abea652f, 0x62c234a9af456200062ad4146295a6b0bb7cbb95b81a56e00113a29672bb80004018a1a155067588ad4b78db5a60796a16e1beaf971316146295a6dce570be5710005dcae1722ba190ab556513570001772ef56c4e282505, 0x564ac8002e1a244e152525564ac8002d964c4f1872b29e4b04a02b20006e09d2aa6224f193076582ab43c2b70001003386856ab1158aaa0ed41282aa5582ab55d50618b41d72d082fcc017131157ec14b70d9038b4c6eab7, 0x62c619688efba6c08b8ae2000c65a4ae55dc00047034556b94002d65b6c44bf3275d84f18b030064c657b2025c600171db85a0b3c94ae2000c497db1f9f24015f8005581ec640c75684a1685b7a24b595b8000804e8dc2b7, 0x5c6000a8af63fe8058cae2000ab876805a0941555d06a0f4215d2ada26ab15b8c8566afd685b7a24b595f80055aafd712fcb70afc002ad57f3d68992a5684a5712ca55c3b682505a0d41e842a45c76e49c2ec5dc0c27cb2c, 0x666b88002d65b76dd682cf1b6b8c002ae1da502e1cf7b72d1993b11566bb971d13116aa55193c2524a98eae25c400076aae28170e7bdb9622d1993ae319022d512ec256bb8000055acb6edb93c5a04a4952e262c3f08031f, 0x5d8bc8942a20400d59584108ec817180068cc9cdcb1127601445db55d8c698e8a8b6e0c17eb0356a604942e05440697180057eab876ae728170e7bdb968cc9d88ae22761e4dcae31176d57631a63a2a2db8305faaa4c0951, 0x55c3b573940b873dedcb4664eb88638c65c6acd7708bb6abb0545b7256c5181aa21220698eb34a4eb88000c618ec9d88ad85ad6dd679291b4bc89e2ee5fe28c53b1f5dc002939d73a8c097700068cc9c029b95c6b59555b7, 0x2de36971ad85acaaadbacf5dcb6d5f800b6ebb19380518abb83d2f2250a881003508ecad7700055c3b577320146bb8005b661a535770006225bc9db46117532daaeca52406dbd50628c0d83150ba23b199ab5304b8c002bf, 0x5e10595ae300143a87d105c40015faae1dab76895b9548bbca02e7b873dd6e80057eab876805622b616b2aa03eb7573b46b6ec9d76034654119904f861ac8c9e2dd000ab87680557e502e1ae79ef6e588b4664eb8950aa7, 0xa14c02df50ca1aafc001405cf70e7bd4c05d4a5810001da015572bf5baae2893115a2b04a02e70ed70edbb279ee22ea631aa5354171aca9e6d3c21aee3fecacea0eb60ca88b78c85aebf00031d66860a95b33062bb80001a, 0xa2542edbd61a78c02df555a7f55c032dda855657155aa88bf2a2d5ca8d576a3b05abf5816e800abcd3aa4305000a7eadafc000a7ea1ae2000a7eac2dd000ab876805a22afd6eae25714497e302a0941683507a1142685db7, 0xa53540175b95f8b2ae6cf3190d3c21aee29e7fd8332b3a87596f2fc00144d718686813bd6398229ecd17e000a794e27bd3d5c54d29b2e2000a7e9bae200141282ac1b7941a89d0755b4215d0c5556bbe7796e1b2b515c81a, 0x680c19549863acad56f1281dc320632ce61c0003b08b5d96d6e6cf3190a855392b202ad182b0e60d744762a356a1f5828002dc53d7f3343a8c38003405bc604eab1460ccd0a9b05000b743b140b86b8845aeca99526a55b7, 0xa0ab0556aba57d4186296e1b341d6a2b9a1007a8597e5a6c009f5beb8828da108d2a6c655880057eab8768055ba5003b5c364eb8adc88ba98bb18d549a5352817550b6ebf182d135a40bd71841656c38a7d546686196e800, 0x56cb1d5913a370c455f16f2781156301c03cc059fad45c0c26db8415a4c0d90b153000ccaab4a658cd05288b55a078000682de4f17eb2758c114dc043642114002dd58aac8000400ce1a158ab200a3b5571385541d96ed04, 0xce0002001e594199552a4a2438076ae158e4e822800080af17096e066000200680ceb2158ab658e079555121dab849d01e00010034067590ac563ab65644e8dc2e1a2407988abe1905bc9e2d764c315812ad03c000342aa, 0x666bdc1895156b4ad9a0670001000f033594198228670fc502790761c0ad963ab2a9822c9d529622af97382e2796dd68b1c3005459a045000501715c31c0000202c1b781f80004008a07819aca0cd4495b2b95b2bdd6187e, 0x63a364a7cfc66340a7f501a0019c000400ce078198455de502790761c022d7654ca9352adbdb508cb2993b1a5dc53d58800080078198455de502790761c022d7654ca9352adbd2905d6d4235b95941998896f5fab5c0e0c8, 0x5a6be43d8f2568ac8000d908a53d58b4c5e60d094af45620002004503c0cd779409e4382dc8675ac07d650312a2ca823043618ac40004008abbc0f0332813c8705c35941983b54c11752694aeca940badbb360ceac49d2b5, 0x66bbca04f21c16e433ad603eb28332b51b201558b165640c41a31d698d1ae5d3459b4d6df3470863f97e8dd5982417b0f25dabf95880008007954045066bbca04f21c16e433ad603eb29950460868a48030c5fcba4b78db, 0x622b60b7afd08cc286babf451724942f75681dc228000801140f0335de502790e0b7219d6b01f594198b72a85624e8028d95461f4638c5568b4d6f2e627c3ad592fe1f6c798f84356200151ab50f4ac80004003c5b954045, 0x5a2b30a012a2533c95a2f91c0b9c3e97fa24b61a308b9e6c75958924500002001e59419822abd5524a1512b418a31c3eae454cb45622e71d8382dcad860cae2db8670001000f2ca0cc0cc22aef2813c8705b90ceb580fab1, 0xcc1155e867450ab0a04f29de382dcab15b13c46bdc7b9e19c0004003cb283304557aab0a04f21c16e55112a5521daa608b5d952694d4a05d6dd6630618c3c565ae01dcac4000400ce0140f2ca0cc1155eaa918a31d722a0, 0x57f3bc700d7b8f73c338000808a00f2ca0cc19d5a84557aaa5532d85ccafd590c6370c99720e0b728a00004003cb283306756a1155e87e2813ca778e00ed6e6a608ba934a57654a05d49adbaa660cafcc02280001000f2ca, 0xb863819b52a05d4a6dc80561b722df2f54500002001e59419c33045552316e6cfa57aab0a04f2b863819b52a05d4a6dc805b92ac677dcc146c36e8046b7c236e32f51ae0002001e59419822abd55219d5aa2818a1e1562ae, 0x9f53cae1dc92733bc7012a66d4a86ba28068bd0a75c862a4086b8000800796506608aaa462aac57a502790e005d4a433aa8b9a0149cdc95448a0810a362ad14a72280001006b81e59419c33045552316e6cfa57aab0a04f2, 0x5cc07d95046086c35a82291f8ad55907d6428a0000401ae0796506608aaf554aa05b8502794ef1c00d2dc88b5acb996681f18cca966046256c35512b42001f55aa280001003381e59419822abd552315512a8559734a0005, 0x3cb283304557a502790e0b733bd802d608c285a72b60001000f2ca0cc11554867b9a31d140d756a1f55a3151b02497f2f81d63c9a02de038a98000401ae19c0f2ca0cc1155eaa945173463ae42813ca778e00696e445ad6, 0x57a35d721409e53bd6f01f038d000e00008035c0f2ca0cc11554867b9a31d722bd2813c8704ef152a98940fc568ad95cdb56a0b9852ab60001000fa280ce0796504669ccaadf0315d8d30c3ab85720017f32b29cae000040, 0x620002001e59419822abd03e35d502dc2813c9142cd5d81d8550000808a06b86703cb283304557aaa6e68c75c8502794ef1c16e55b2ff61a1180e0ec56aa983ed2b154ad018ae6206ac97c31b12407c0004003cb2833045, 0x2725fd7f0a99e6bfd86ad61de11adf5b766a0700004003cb283303156a07c6b84555231c632b15cc8a00004015407c6baa05b80796506608aaf4a04f21c0015140675526e15a12b59831c6307c550b9974cf3062c55a614e, 0x80ab06b800080071558aa0001016186700010289845000101620310000780f9b8372c980f800080ab80f8000800716101e0001000f2ca0cc11554abd0ce35c0f805540b70a04f29de382dc8aa062ad5142cc0384ad512b4, 0x18c295662a761a37514000038101648670001000e53b584aac0faada26b0d5607b0620000e040556ae80f80003c07c188450ce8a0a04f2540a989e81e0001015e2a60001000e2bb5400000f83108a19c0f0aa1ae1ed14000, 0x8e31c48dcd62c014c02be0014b8ea16e29eb518b0c7300a8c028d95720028981b594b24332b60003746f2db562000338400384a56692b5ccb70632a71ba3796b0f0b6f4d29adbe61a8a08030c654541a3af64048a0002e6, 0x14cca97e95357c0000e040a243795d8de000070202cd5cc01494a28562aed53d125b0b596d8f0b6e4e97eb3e202400522b962cc3179951450002971d4570ad95caa957c31c631d55c0ae40030d57c8a9952be000c35602a9, 0x54e0149d16f56abad8603011e54d79b2a1fab14000400ce07166adc1bcb5adbd34a6b6f87822825601551d13594a895a1b85d60c0193495e6b6d5f2a71b454d8632a1fab04000400381ed611415b0b58b70f0b6ecf8bfafe, 0x81449708335765ba8993f58ab18000ed57ac409d16f58eaec342c5000070202a95b744e892bc5765c56080008019d66ae65b8015140de5b0b58785b7a694d6df2c167cb15868a56a174513ab55646e190a28000070338c6, 0xf2ad5662c9618c89898db37654590af05dab2400079148bf4eb9855a8bf99187b592b240001c2dca85598792dec30522b91fcba04732a3aeb517f07b592b30000fe204bc1648000381000293a542ae58b2f42a6ae40001c, 0x450a85598c60f2b05632d85ac4e8b75b7a2b4d28a5359e56f8702afa5eb2689aca5501ed5a0f25fcb3175830064bd18da014500002001c5425b964d135502995987b5680149d2cc204bf5919855980000e16e00a4e950ab3, 0x5a2b648180067c53998202662bd6dbad900010289aca0ed4f07053d06628586b22088b5c00040a26b283b31c62622c2253c1c14f4198a161ab3000067080ad575d13060b281934969822d6480003810033adc280015732cd, 0xa98bb080d49aaa4ada754a5696dd693061d46016600053e3a875000aacb30752f559a22c75000662b7c45acc00019c0e040450b70dc805370c983b513594ad1660325ae22edad4c5d840da792b62a11150b2c190ad8c22a8, 0x254a846407c5eeaa48180008019d142dc0ec014dc08ba98bb2a4d55a5352aa85b75a410475315300069833345fc5556c8000381015eabb27cb340001c08019d142dc00ab24dc1b964c1d881aa30f8a9d5093e57a38045db5, 0x2dd40588500b873f99b4fc1d400033db75b8c1965aa9061744752cb000071140a85424a8949011deb2d9508f402bd9658001902a06309159aca8540003aa759702cd00019c2001c5988a16e0053706e481b2659a3816cab4, 0x1d4b1289acb586c74dd8ea00019c20513060b29a6032596000200670388a16e08b206b303b5b5a98c7576549aab4a6a55505963a8a7ad1622b8cb7af754e3207500008019d6e228a99526a555511650002b4c1d5408a8b11, 0x1d4b083b2b35924a894af920622edab1d202c5100a005ec40400040a783829ed14143455805b72060003381c0808a16e2cc2063aa9d53ca774f43b0e01434515db00647456dbaf91fcc319113b1d4000338402068a16e08b, 0x1c14515dd15a2c5c68babc1f544d62d1c2020003381c0808a16e0051d4b0959901370b3070103576be46d3116204e86e2bd56944c75000080070338052026e1142dc1d4b083b2b3116b65762b4256b300004003819d142dc, 0x1000e141b72af55dd132e2af0818000813ca7a51466d4548080008007033adc2808a07510111640e792c25764fcb8b175d8af2df2c6a26b2023b071d400020101a496e6a651f5f548e90d222060000e0400cf4ea9d876, 0xa2e3ea8e13f4500002013fa265049f800080b155e96e2820002001c5ad4528adb75763a802833578b6d5e9390f0ad1790dc542acc632da2764fc8131611a2457a13f0001016513f642c582213f000ad18a92aba47fd7a13f]
private def c_0_1 : List Nat := [0x417259fac55fcb50238c50eec5d6d835274ba99190258a000200ea00b44ee496e272b16df31761a0d595aea204b14000401d401689dc95f2bb0770355fecad7510258a000200671d53e8a01012060ba94d4ca294568b346, 0xaaa0628775b6ad09d2c662abf8465d21e4bd17cad0252b180004000a4e9650ea144b1ae4af2b7cd419184458c0000e0052743a83bab4b964a8812f4542acd8b2b9402800532fd63675cc0b3f58c000202d65543a802d13, 0x1220000e2d6542acc488c630ac596d0a7654bf4a813b5d0c4c7f0910003a802878274b6d630001d401562ac62dc4e56dab40f0b3048b165d64098add229cbd162800038a847508d122bd0488002564a9792cc000b156b0ea, 0x5e8d1501315204c595ca005fabcda18db148b69668000cead17503505ed156600003819d6b0ea00a4a46eaf954f6f8782fd200c5ae42f32a2b69860a414e0016b2aa1d43144892a252a897cace0416f96a16e61a28c52b50, 0x60b28190a72dcac15434318a1dc222d05683c895afe542acd5c8a630abf44880008019e89aca0377457fb4308829c0001c5acaa875005122b6cb70a75666ecc2d53598b36e5dca040b5048800038aa875005aa6b3053aa1, 0x88c306e0000ce1000e091a754ee9e53da7c018aa0e0a2945a8b8faa38aec75005b9344d5e1392e2ad1a30dc27eacd64ad737237000067080070a00ea9f40141752920353081ad645170e78b3655f4bd62ac612372575d13, 0xb6eb584880008019c0e091a754f29dd3da7c380035145765528b5171f54706e2bd2dc5bd8800600019c2001c1b82469d53ba794f69f0062a83828a516a2e3ea8e2bb00b44d650335784e4b8ab468c4a89fab3142b5d8693b, 0xaab03bab41e2ad97c929566bfae990214cce594184060c58788000381000293a00caad5d2ada263a956077568b2ae5b496940c84831662a4086e000038100032a5a0941683507556ae956d1300a3a956077587422de512, 0x5d8b6c6ddcb5b4bd03c8905cac6c6e000038100032ab5743a956d13b78245682f9252acc02aac0eead161aca54a3716aadb56c3c49c2ec2acd2d8a832144408533166726106e00008007033806556ae8752ada276f048ad0, 0x556ae8752ada276f048ad05f201556077568b0d650df1b63c5889031e40c9964f5088c206f800038100032ab574ab689aac1d4d25a588c1e40000e04000caad5d0ea55b44ede0915a0be494ab354801556077586372dd103, 0x3810150891a26af5548e05742880001c566a85512b40f62440001c08019c028ea00ca9555aba55b44d652acb781dd618911b837d6aadb56c3c4819385f63c9760421440c8ab3162020180032b62a618808000381006e006, 0x1bc4a46e513594a88190df1d431c642d559e3bc4734a6544005354d5702880001c080a9d559711c0af07500008001833928a26ad1512bf0ee6e168b161d9744bf9005aac24549715fc37c0001c080af5548e0556ae86e000, 0x1bc000200ea1443806f2ba1bc000205121c0b403f0de000070202bb5785c4510000ce070200062502886cae157f44870504a0aaad5d50655b41e89d08594ad04887e56e0c8dc12959ec58471006282380000608019c940a2, 0x6240d610a2587448a69bb5d823000040a740c4460310001003380611c379a4b4b2500bcffaa2568245650ea1443204808c0f631c703145ccab4800a4658ca40e88c0002386f08e0001006f513546ad46e01f1c03b57093a, 0xceb74788000cf540750000814a46f8000815546f00014207c3f0900ca2840001f1201f8328a200019c32865000101568900000c56b08e0000c58008c0000c4460310001000e10355cb08465135886e0dcb261180000e040, 0x29aad4aa000080ad8a680000c3b076000370ad08192b5464a89c07c27e0000e2b32700000e2a125400003128206000470a21182846f55611637c750f108a3c96590162ccb0c001d68040800040594404000670843c800040, 0x18e1f56996f27cc31142ca5684ac7dab363e10c218000821a18931f5420bc7faea450000200e01c00000e2a73fe0000f1bb3745c5542a227a40d502f2592612db88e30c000338405ce61000006b9a5c400067a5e558000ec, 0x2a63c153afd148a9000005b9a365520fb44ead19652e0cca8d5a87d0cc000330326306e58cab32a63c153afd14c198001b9376c8cdc800624d42970a9088a8d5200000aafc6c96e5bab5adbaaa3a806d9fad45fca8d5a9d5, 0x1b210c03d13040a8d6a2fe1521069731200e00076aae28170d715b95bab5adbaafa5f4d29adbe0860155f8d92dcaa9650665fc3ad5a18764ec8003ae656410a7c83400e0018bb27658c8cdc93c632c301a2a40680018cab3, 0x57e016dbd3455f4d697d30b7c01d6db0d0693e113dd11f8b995aab214a31993b21626c30c387d376bf995dcd29c1a18caa72a001c005336a14c852ae60680016e8ed55c502e1ae2b72b5adbd34a6b6f957d2f554afc0296e, 0x187e1b90000181a03400019e9814e0000c56c0a70001089e9bb374b2575ab511c10c195b71e01999f5352fe29edf2fe2a6c8d14b2a0d0000205340cc000338300860002006700e108002dd1daab8a05c35c56e5552d6, 0x30e1f447b2bb9abe01a8070003b0bfaff5fc2a4c18003ae605821810000c56d868000078c307b3fe4f5530e0254404210770d00d279afe2fe60d6f0340000786e8e011c29d58db71e019957b3ea6a538765be5fe0d0dc834, 0xa2946335063c1e87e5cd152ae0ebad3250ac9758300600018f35000a4a15a04663e4f49db0b250000231005421180002008e0bd958fc00001d6e8ed55c502e1ae2b72aa96b2bf00b3e1138fc9eab995aab214ac9d90b13, 0x1ae1ec0380003c6ecdd1860f67fc9513d54c3801a2f25d83749488b5e22383413b18a6056f0ec306bfc028070001003380500a0016e8ed55c502e1ae2b72aa96b2bf9fe01403d33060b9a7ed329f6cd957d2fa6001400312, 0xb6e080c22d42722a00001e117532dab1d3062a2a5186b6e2a00003160c61800040a9260c0004057a4a00001e2060d1708d73083806dace0f2ba178951b6ec744708b1b200018b111ae000030d90680000f890060000038aa, 0x5c37c1700000c0c5870a800019c0d01a000078038450606e95a903376b1c3d8d91b8aa4632ce150bb04583511c0817032b1dc10423aff6a03f83d8000ce1042080003c01c229ba376ad41807b1b2aa4940dc58e1085408e, 0x1dc000639ff270cad7f152124c518b1000f600022aa959011c548d905c000dd1bb00e1155aac70f67fc9513d1baaa4172d45fc11c548d900e00018b0d1b20000f00708a1ecff9ba56a4a86e8dc0606ed6381a0402385454c, 0x1ed54ad50361ec0006703606c0010027a7580387d2a8bfc54b2b0f62497587b0002a8dd2de2fe7516aaff00a758001d73ac618dd00018a1dc340f127a000640c70d04000000708ab215487d18aad41707b0340816f8a8, 0xc5600ef0000c5a30ee000078aa0452020759eb402fd6dd79103568a883d8aa00001c9c0ee2024005513d3ac1ed6f2d15421f477aff00a2a49cafe0f6000779d55d6ad41904365e3bc000072701a16a8f11de6e164aa1, 0x146c8c9c800062c28540000ce1015f88d0003658b2b52060bd5a2a20f60bc0001e03e558940dc55e3b87784705ec559582011c22c5433111a0bc0001e1b83c4458762febb05432d150000178355d8cc6db82f00019c1782f, 0xf62a55a315206249758f20000c5550a30003f8028650ca000328a31e489d732b5564294dc3210ca001a80a814ab9862dc92e2194328002064e46c9b96a03f852ace5cc3147f00003c0d1709393083b89c80011a29c54078, 0x2a8558550301b84a15aaa905eabcdc8ea5f637ea608e0ca11adb82f000078470a31e4114100471f8370942b55fccacdc835272ca0232ec18c3b9732afa64538230003727fc2315268811800006a664e4000671f83f000171, 0x190374ff8460000bd6aaff03e118228aa2023c87504415037c508a718aa8881aeb0860c9a182f0001027a8aa00007817ad503ebfc778dc250ad4819b91d437ea6065b7c11853afb308314772a25d8068238356561180001e, 0xaac3a845aec08c104641b862a375989800346199a2fe2aa118000675a43740001e11c408510761182846f556116bb0230df1d40bd64b1d06835c641511bad30640000ceb8c6e800062c0c640001443c49f82f59240d7b891, 0x5b43c80001e03e195501ff18e31973078b92c8c228ee2e26107780003d420c25071bb4186f0001ba3786e8000814146f0000814106e8000814506400003c3b8bf01f1202382287e1200000f08c11c408788a11443783b0df, 0x2de35d880f22044e8700c65d6c8d5a92a08623ca98ee08aabd541561245509413966ed10048ef0003ed5a2f600e0258a00900001804809000a7c048090000187d8fb0003fc7eaf62720017f31530e4a00003161840800031, 0x11e805730f26325483e1ff0f800033d2d2a4000200ed1da000342d029c40c1a1b81ae4f06daf02a2000468f10d0b401a14e00007848515190378335350ec10adf13a27ab049f80003e3f87793d0000780f8651b223877970, 0x1b0360000fc084234788070f60d1680c70fa7fd7594f2a6c64a00001e22385188d2e20816a16e0d00143e0d91f80000f0f111c28c0f9401db70c70005084234b88450403f023ad46565b81aaff5d8d30772af2ac3b0aa2f8, 0x1f63fd8f97000019d141550003c462ae618e7fc470a303e0142108d2525497f1d75bc3acea2b45ff4b9960072a6c649480000c3ac758002dc3603dab42a40006392a040bf99596e1b00d44907b62cbe03d1295e04a400006, 0x18a2300f8ee0ed454330a31fc195730a71914d4778d92dc3815796f2ac408a7afe03461c75ab40340006392a3fe53d7587d27c5555a0fb1fec7ca780018e4a8ff88f2a653c4931201253c000090820240012a1e228caaab4, 0x190378702af2ac4fca88ef0ca11c7f13e0f84a4328003004e97f93e000014dc0785cc1e852b211fc0006c8650ca0004613a0f029c778002803f0639292e07fc210f111c2341a13e5d6bc8a981a30a8a99508c000078639ff, 0xca0bd5a8345c2378bf14f58e0801ab2b08e10454030000078228300ca53caa88b1c0371709410ca00023045060194a78a30400d595847082c805413a27aaa4aa80008cbb18bdb7b7d528c194f000078228301201da8a8a3, 0x29e0001804605e0d41a2eb56abc83287eb6ec8c335bea6a0d4000452020c8218aa088d0c3f00003c1940f87e1bab4047506b6f41e84065000101528650001181802f066234538deb6ebc881af75681dc1a80003c11822830, 0x1b40001803529e1a00f9552e21ec800c55687fc952e62561e993af11b45fc7f0a906a000181712a44009f2ff5bc6e8eab042fe000a786811a29c3c1550000c02303329e234538de0f16dca894f0000c01a13a0ca23021151, 0x1b80007d0c81f40006d5151f40006d01ea103700001e08c5fadb88b1b40000f03006abb05108b1b43829e8fa066a98508d91b8548550a81160000f0c8a2b4587f0fa2aa5c4229411f400033d1c2aa000205171fc0002053c, 0x3e86d0de2aa0006d1412820000f515a10322838e0a0c374a0800ac40100200094b606cfd9cb1d682ced90b42012ca00400158acad9e008010000dc1fd4d47f0001b41987f0001b83746e0001b83ea830dc0003707d507, 0x53e3d07a00000807850a0f06a658dac211420000f1412fe6181adba3ac4fd75ab5596804002d05f031565ae656aac83e88f3ac0004789263623c00155306618000302e240c1a2b40f660c0001e145530510002aa0c0b897f, 0x36a286902241f2101ef8de2205c51381a0800014f9102200002051f0800014f8f91f20000f03000828448196a2b084640f41bcf7cb892503489c5080003c22c4851519142283d061ba1d86f0685a00d11380053e49492800, 0x54a00018101548002d1236471349510009312651faa100090a3ea41b231ed500008fb1f13f2809bc9080032a5fa54d140001e06149c0f00015b92124a98028400004282289009fe0801000001e0080c0f20a206b6e848196, 0x1f4556c083532c804f23df335080a31ea54a28575ab50641f817c448945a671ccb49ca54b52421e440ad28a4b4e4a9540fdb56ba1fa21734512052000b516a55400054f69240c8247e90515a42484002d15a354e00018c19, 0x144806c0a1306a658f21101f2f7ccd4203d4286dd13f05e3c175a28b7c8ae3a24a43c6ad502a147ca8a3e0a4484290005a247e68a6f2814840011f16a9816bec8c788eea5cd1000b453211b2389a45a8001865480100f141, 0x27e0bedf04034456d55869126ab156cce97f6463bdb352e688005b3528a5a70aad000078021411f5604a30a24027a909a4a43c6ad52c1d292ab000031788aac002a18f68f8d12818f8aa8005a2936aa40018608c5040f004, 0x3d4284a31a255d3026424ab5f6466acd452e6880001e282554020a1b0284c51035b744fc17dbe55d33a412ad2d287952aae00092ad9aad52f2fe3bd9155c0007d0042825540f581144804f50a15528fd551da26e0d6dd0a0, 0x9bf3782e965720ad8001550605fca92b300092ad9aad52f3595859156200154a389a499d510a18ff30263a4aae15cab9d74aed5e2bcd7a55cac2bdaae0011de5ea3a5600014aa979ad2fad7aae0003e8a0aa947e28900d81, 0x4264fd5aaeb0856f82023f554768d1024470a8a694954ceab958c82358ad95ba1e54a524692b8558f6c79824000a7c798f30005047d01e06b6e83492c556ae00029f1a4348002ad9acadc001865485555983056a0bed7d91, 0x144804f521343ca94a493706b6e8500405706b0d60002820107d5813b4518512013d484d2521e558a94798d27b66b0005afb2337e6f1a23440024ba794ef3b8d100030c078021411f4aa451201b027a85094626e0d6dd0a0, 0x32c4e9918aa088d405500053e4548a8002836f820581144804f502414268a4047d56e6b01200003c010a0d81144804f203532c4407cbdf33484edf0408407a8508a404868a402b73591f4520001f45040201e357604a324a, 0x9a8a5e672389a499c2bab61b6000338570ae0000f0042823eac099a494834d5aa58465246780053e33c5500003c238340aa06835c542e11b66e4c20eeb6ec8d7893c1500000f06811d60551ad008b6dc211152020cdef184, 0x282078020fab0266851035b7c068882013c865add0a87bc2845547419e4f00017f282078020fab02669098a206b6f80d110b744fc202013c8658120a87bc284550cf1b7302d8480990ab81200030caa55aab7b66ab6c89a2, 0x10c6e555000062f20dc8001482846dcc0b61202642ae1b60015493c3451f4d60005548fc9e0001428ad502a15556891f8a400007802141220289009e406a65ac0a131f2f7c520244564f0f50a1540a85555a247e0900017f, 0xa7c7a8f50005040f0041f44dc51035b741d4205814027a8a3083142290d61da57036d251ab554ab0693db1e632558ab90000c608ab1000a7c648c9000078a08a25540d6dd1b913aa960ea065580000f0fa2820d6dd149, 0x100f1411f4289009e406a658885beb744fc120a87be33e10840b0266c508a435880cc62b183e5088a00053e4506b00053e358678002fe5040201e1f42881a81a080804f2196b036e8cd2b9150f78550f51b7080678a8, 0x8422807cbdf208f75d60692280014f9042080000f090a2a32284507a0c37470066a6a66cf52148402a0000042823e80f040144804f203532d606dd5be27e440120a87bf084678d6228f78f50a11486b1019da56307c96024, 0x142290d65ba0ea4dd5c19a552315730f319241d558b03452015ba4a356ae95541d13aaec0001eb020d44851519142283d061ba381da2b921c519ef2ba000a7c8710e0006e5da0d25720014f90720e000a080403c2881adba, 0x57a0014f91f23e0007d17f282078020a20800d5009e4b0206907996150284521acb741d49bab8552315730b012668a402b74946ad553db83a3dd5e00053e3dc7b8002fe5047d01e00828820035402792c0a2703483ccb0a8, 0x4889c0d20f32c2a0508a4358aa462ae618f6e95795628c20ced1140ea4dd5c2bb578eb15e8db29e1f55a0eb5fccfc54aff3aaabad7d9134537d1f9c13982f5e61da00029050ab7901321572ae0000780224a35647d553db, 0x24248a709d700001890921000078768e00843c4873b40e0219f090e0007fcebade6547517fb2c2a67500001e008505009e4b026681a9967bd6e9251ab574439f0886576000a080403c3e8182b31b45fc200a206a804f2581, 0xa080000f111c28c1008d206361682d45fc314238415cc295a804100031cff81a14a3659196f0f435d9393a14a002b708d1e25c55a088206b40628c25cd3595f8870e2c6d60000add5c2b94e39a69febc4deaed5d15f800, 0x77c56423c017040280580c93602c00067014028000d918e23851847410906070b1798d600604700031e4224047c2c423c9b79802c23800038d88238004d0721eb8410001087888e14623560020082ba8442d42dc1a03e0d9, 0x5688a8eb8fb3a8d39da3120403084f3f99acafc38b271dc6159f80b5029fe6f80b0004a46ca2a654808628c75bd33ab74d61e2238ea08d05c54880aff5cc7fe3a4c01463b66f4d44fc72c9a4df17a106691c74cf17414148, 0x5cad0819015fe5c17312a21d6cc059d77680800580003d302d98c299d5ba6b0c703ef85f70881dc6159f81d564c6c43cd399a9fc5e9cc3909a1eb82000007a605b3adc5007e0421e2238028c718a4a4952e62e0230170d9, 0x2820c0aaab32fe10051035402792c082444e06907996150284521ac3b466a100f57bc412dd0990ea4dd5c2af2acaf1d62bd1b6ab83edb056802c7593e5fc2a4058009816042114e00a3c4470fc18e3149488c1b28a8ea140, 0x4889c0d20f150284521ac0170848a0a01f21fdefbac20802c0017f008078a08fa3b410051035402792c082444e06907996150284521ac552315735ba0ea6689bc201323d55daae3442c1559422b202c058001b43e80201e, 0x568a54759d799cbf9da2a21523ee4a93e5fe11d8907c7ec7c03e00011021d8db325640743e00000c4682380028207851035b741b44cc200480000f1411f40d6dd07f284aac1000003c5fc02141080289009e406a65ac0dba, 0x148284d6020571605558c92b2eb06b07c4947d48fab97b61c03e0001b43e80f1410080c1599552fea90c358106b6e8450a41426b0a62ab192eb06b15944e315730c72547a55795655c36ed7d913456c15f94f0fb3566f4d4, 0x2980d6dd08a148284d6020570aa6c09e9402790cb22703431507ae60481f058093344ab9251f510e220551073724cc693db0f80000f0fab02ae55d130110000a081e1440d6dd07013b074438002820107d01e2980d6dd08a, 0x4947d452bde26035cdc93313c3cc64c1d5628785280028207851035b741c043aac1e62786b8002823e80f0a206b6e85510713c6e55607014a0000f0fa266349ed89e0000787d130154f78440002fe010a081e1f42882000b, 0x22a35c8a000062f088700003c3e8a0d811440d6dd20341b074a48861ae4100001e11d6dc3351519142283d061bb4d6df1b954a2646b8002820787d0040f8442df0a208002ca6035b74228520a13580815c5813d2804f2196, 0x282078bfd811440d42019b0167a5009e432c4547aa278400690787c0005040201e1f5604059e91440d6dd08a298101009e432c284521ac5700803e13f2202206da4a14a1b45682441a4108a04000007838133328439ef159, 0x1480006e14103c3faa60a2000011300a100168ad207c49c22254a9051d24c44000b44a114348e110002da5a50812e43e0001fc02c200000085040f17f1448041ad8132c790059e908066c3e3de2203d1138a803402c00004, 0x290a08fe1b6768f200003c820c71dd83e7680017f1b6068cb0001fc0107c9340000106d91a2340000f1b524af748d000148504ee9140000786d98e2200000f0041b66d4820001440d46d800282010521fe14a00051201, 0x95322517a4a000a41474ee480000509e490080ebd5792d51feba57641e00263cc847080c000a52084408a1e42123cd13c1f32c804f20001fc011122010003f8798f3000a7c84909000450880a5208469eea27268658f21e4, 0x1fc3e16100053e3e07c0001b6b056080003c48cd83dc5820014f9232460008a110578af4848f344f078cb2bf5800007f22157e0006d81e360af4001411487e55e0009d73a94cabb0012a52524c55cae8004b996c10157000, 0x1b66b507800008a3101800add5c25d474ae56c2d8cd49c36cad9cd6af73884420f480ae9422865773b52c2c058880cb557a8ff5e6ba576110002401a25880015e2bd220451602c17b889d6119683cb0d600001fc82161800, 0x83ab307999659a89d650001b6b356680003c480d6bdb59a0014f9202400006d81e2822907f18e3ba8220eacc0004508820f58ab19639967b6b2084aca000618512d05900007f0f758e0007f21f58c000a08a43ecb140001e, 0xb0200c01800594b4ed14985a8001652a00024f1692d300022107ac559cb3d689965904808abe15a4000a08a403c36c7f1ad3ec7a8cda1443f08d68800282290f52cf00036c0f19b59c002c08010020004420f58a4408a2ca, 0x95ab5a5625b4ad2916e800b02102c14a1b09636c3ada5b76296e0000096216d8000096316d000b0330d6c2679853464f26898327523ad900133e682685b0000202d65ae002764ad4af2b25ba994a92b96b000576a616a800, 0x61951ae1000288342e00011d444203914a0a4aaa992eb7d1fa97902b7c002df080b596f80096a8be5ca444a8b6656ca8b049dac24beb0e9856dd8db14b696f80092aaa52b2509512054e23f92e940002d59d8a656e4d2, 0x2544a09caea086000a6aea5fecb1a21535d400033cf95d40000f2c911c3badbaf25d2000bf8c55ce000bf8c75ca0014e2e05c25ad710610c6b8d72000060acdca2e300019c3186300019c30861000554b62e2000554b596b, 0x782286505e0cd749842e25b83353559223880aeb0642309e843b7c31c492f23fe4a89416f2a602515313628ca8c0809000078228655920bc4613d5d61f84710106410c198ea650d0c6fdbe5e43b8c216e2e231c491ff, 0xcce81810004f4e316e0004f4ea95300010c6d33f27a0005114f1d4000512e61be000bf8b616c0003297f15224800043566bf8328000661186d8301d661d5a0430000ccab0330003707d1411b4abc1980030cad404809, 0x18654cb71817aa2d800184594a855018400022101c8a504b5676184b5e9be6f98400022101c8a504b556bcec532aee4aad95a4b752d4bf509291284a75bea714eca8968b9172ae70122485b0df1d4bfc619532dc605ea984, 0x97b1dd1ba50000221019ac002b48e3000080b5cc229b30e002574ac302610002554ad2e0c080011080cc25a254e1f169c8a504b555dcec5aea6401ad25ba96a5222f4ab25e53a9d53d3ba542e45cab9c0489216c37c752ff, 0xb1d641768009a56a1760005ae22101cb2552a066f2d3486ba656a895b8942d42d3000aa51fc979dd2554eaa794e8b83e2e90011de43a895a60015387c5392225422c9429891aca44aa939294be998a052828952529d64800, 0x15b935a82980b4c0008840668a3cac45522d95387c494b5d64cee964a76d32d39bebb1324a45dc955284a7512b2400088406bb922ca75dc0024bc8a5369ca402c44e29feb74e05049dec958f5db2b56b4ae4a92c977000, 0xf92d251aa7b489911c4895e00012522f95c1016e4a44c4bbc002a916ca9c3e2c95448be524ae080b2400088406b1164a8b4e8b240028b5372f92faef9d6b5578184b02bb6c94d55b8a2c0028b4b32f978000504b4e6aaef, 0x55d285314a44aa939292ef512a4a53af0001205284bd9988e5778005169d1458001102d954a0359325577aae47ebc25a4a44a92e16e2f25e72a16fa61498a365fcbeb5eb7c0028b4e96be642f3000a714eca890ea6d79000, 0x4500c8531ff2545bc9c9022500006d8461e0bd8000dc084bd4000feb7cbd0001861b6118510335665fc342d01e053d75a281d64ad7f12a14cbb8002a994ebb944aef512002574a45b898979800538a2e444a851d1d540a43, 0x5fca08a257cc000017f0eebf4000dc148288c30072806e18a009404b40942fc000291012fb00061975afa0000c0488910000c15a2f9000a902a8550000cc0daf7000acc7f0dc08c36cc32a42fe4a2df13f1e00bd75ab5, 0x1e03c0001c6cc2cc002c85eabb97cafd1be2ac598b274ac0c838ab000619d8b03000370598b3000370558ab000370a0883604000bf8a22820c03c92b000b98813132de7fc3c938256af95a0790001950520a000a9019301, 0x195150ab0008e52a88841eb15702c85c2bb8752f45eabd8941205ee1557c8915f4bec03afc5fac00ce11d0fcc061ca0a256c090c8ab01e2cce146201e0009e9c23840009e9bc16600059bd201e03c0003301e03c00067, 0xaa44420392b1e57829c5172225428e41eb152aa5449c94a5bca197c98944a92902bbc079965ca024490ab1d4670e12ff4154ad82afb60d0ec078001487c9830001b6699828000ca5c1050000665549f1c20005fc3e99c, 0x5120014f91b236000018b601e22107ac558c71a122520003f90c1c6000290a09f116c0000f0db34603c00088406b5245282006b48078030002d8c3888406aa4e32c992ab7e44ac4344a723ca8b950bc26faf34a803d5700f, 0x5bf6494daa0916a851fda20160027648c48322e4ca9947d2356f80099333141ad4000605624b753695256ac90012b0c0ac4000aba5c4ab4a92b96aa8b5aea2c004a494696d4580000622107ac501e2d9291965904808dbe2, 0x9d6a716a4889508c243a655de9ee3ca3c48eac126a4f99891c0024548f319238004f69de6227b000a49474ca5de0012acd24b097d6aad495c936c700bb20aa6c922e8ee9166fcdd4d8b50000041fc8d13058e01764255258, 0x95caed4c22b000b596fa2b4560016a2ca006221415925bebb54dad5308bc0002d200622101c8a50564976a8b5932b96a2d592b3b16baa79492cad325b5d8b500028b95cb56762d75332d6524ac4b691d6a0004c53496c258, 0xf4c3000254538b817095d5c415031b0b0a8000182b371ac2c000670a8150001552ba5740056e614c280056fae2c28004e6acac2400562ac7591840000095fd838000095f96b000080b7d15ad53032365baa145a8b40022b, 0x124bfe95afb3382216320f58b07617a0b62200032a0b416000521d93b200021c5b6200007d0042c0580000041f458cb18000083e8b41680003e8a0804298c3c000fa03c0109b9370001947db0e0000cce930d000b9c048df, 0x2aa514a280056610e04316000658558091d42497fd2b5f6221632035e12a96a00326ec3cb41632c0c40ecb112e8c4d05c4f42685a0ab150003f80221642c0007f00442684c000438b0c4c000db08c5d0ba00032c2ac048ea, 0x45ac2184840006b14a28cd620c5c169e93ded4d8c3196340000211f232fd98c80053e4648c8000083598c000282010f79ef000504021e93d20003382d05a0006e1410082298b8002aa4a8ff8cd19d2dc6680000c33466800, 0x406bc16a2ca9548b58430900683d62849044c4187b1705a7bd8b1586b6c744a88083b1a4ba2167fc2540017f0ca2544a800060acdc431d000554ac158000c70520220440018e049092000510a3638000442035e0b51654aa, 0x5a8b2a5522d610c254e0403032dd2a4b80a865972ae7012249860ab58c37c7519c384bfc5aaf941454e9596e61ac397db12636c558b145634c402489562e0b64cbd6482640dbb206340001839b6400006d990320002d1088, 0xc1cfb250002216320f58a0841bc1d6480018e03706e0018e0a404208400006214428000033de7a4442c5630c65918000067bcf488841eb14cd1a186c6680000403c684d080003c010cd19a0005fc47b2200022101af0, 0x3846717cb0e6240b58bb0c636b9c6f99658cb1520a33417266d110a64cd49b78802e862e2732538a2544a80008c714e280033422101af05a8b2a5522d610c24490093846717cb0e6240b4cb049648c94c5b2600036cc598b, 0x2e0a754f1b79dce7e1a82d652000442c51282b2273bd38aca00015528650c001551f4c999300019232a4cb26000018650ca000acc21c046480000499c32cc9190320000c8ccd088406bc16a2ca9548b58430925089c49009, 0x5ac5d8631e1d4bfd869535ca829738df32cb194e49a6405d0c818b649265932a72b050c3e3286a4f4024b296e04459400000c444888002aa28819ab32fe36c520300340243eab41d6bf91514f152bfe95a021f64f9890c7, 0x624b9505174320c9189c99286c800012844e248049c2338be58731211080d782d45952a916b086123a97fb0d5380b4cd32312ac819418b044c95b811112a0019199a11080d782d45952a916b08612248049c2338be587312, 0x338be5873125ca8298631b5ce37c4419658c80d784aa5a8b2962974320c824ca33417689919c589c200a1bbb7fcc95900001b83f8020a064a00094227124024e119c5f2c398931062c5159180025089c490093846717cb0e, 0x61cc48cb0ab1d4bfe95b2462677ca1c99650000521df3be0019012844e248049c2338be587312618c6d738df110659632035e12a8202d459483d62a4146682e4ccb8647076d10b310050dddbfe64a2cc0012844e248049c2, 0x45ac2184a9c5a483d6292844e65973809124c3055a521be3a8ce1c25febe59152b61ac39890956402cd9432b64694d0847885490cef9d998b266282623b684e3709500019508210000118deb2b0004a113892012708ce2f9]
private def c_0_2 : List Nat := [0x16c210a3b206320005132064000018bc76400007d14128e51c000dc282210420001b807836b140003e80f1304a400002119232000bf86514c298000654528a40032a6282cced80008c36cc28b3000c68442035e0b51654aa, 0x9ae20b60000ce134268005a400c4420f58a4658c946604cb4078b67c4c640000311083d62b287c41b898b2065a0007d01e2624c40001e1b81b83700010851d903280005047d14628c0018c2d200622107ac57c2c6529314, 0x546b359200008cc700600c0005b170863110b20902f55c03a94e00361483d8e92d546db59706051d5cebacd7aef5e18e8005481803000030cf99970002aa329518002aa4b496800144618aaab30608f94e0685465b0ad863, 0x21a0007f0f61ec0014f8f61ec000cb2c85a8b480188841eb156697489e84d0b21e8d22d8a3b304a451a11b310000c60bb300003f80221e43c0001837a65e001642f511080d782d45952a916b08612a7162b1d0180859212d, 0x5f4c044aafb5ecca9770915eabe57e92b1faba06fa035e0b51654aa45ac218486353800d62c9a648a864c90c412cbc1084959acc43518b3de669f7b701ec43634c75664a399990d000619d3b330003707f09d6640000310d, 0xa013e7004f00019c2784f000a9028050000684cf4457d6b099880003c678cf0002aa4bc9780063814c298005480e192000066034068000ce03406800060df4f08001b6644c8800148784cd00011065964120632b85700ea, 0x18748e90000cc0c90d00019c0c81900022101af09d22558d2d45952a916b08612a702000341eb14cb2e0590b85770ea5ea48031af95f4bf43f301256c6486a333346465c2cd20c7840684964814d8b12f663099ca8b6, 0x5dcbe57aa2d610c24c898963adc024989000118710e2000504f69ed000c68c052b1d4cc4a8b34156364c00001b80159a000144544a88001b63709fb310000ccc01800000ccaa31a0000ccbe97d000288790f20000cc749e1, 0x2043f5742ee5f201d642f685d0ad4e9350e93a19a97c64b15d9b2220e800018c1b66c0009e97c2f80005133566a00018bca66a000bf8740e80007d01e26a4d4002d45942557d9db156659640a62544324c888406bc255106, 0x230460000fa1a6ce00029f1a634c002fb3b62accb2ee33408597b3700000cf7ad459422101af09548b4f68955f676c5599659029895308612388864993121d0cd02163a1d0001db15665970980452cb1808a6254364ff96f, 0x53e3406800012abeced8ab32cb84c0229658c045312a1b27fcb79021faba0792ee5f222164120406bc16a2ca9548b58430953800d628843da7bc3a33759afc0c8ac26704624d3360d4c95d2b3517e1d0000dc17e2fc0029f, 0x610c2674a9c5a400d62b377deb348d8f61a0460c8c9a65e1a8270366731a59d33b176879903362be600000fa2be57c000dc1762ec000dc16ecec000dc1fc27d9d00030cea59c8005480d81b000548138270001f434068000, 0x6582501b35877004808ce002200019811022000338110220015213d0240480008841eb160ec41436cb0000fe43686c002fb3b62accb2e13008a59630114c4a86c9ff2de4087eae81e4bb97c88859048101af05a8b2a5522d, 0x5fc3d84f0003e8020cf024000442035e13a56a2ca9548b58430912abeced8ab452298cb04f1b27fc952c821a7847516f5ea3c88117d0e86007110c313265935a22d8044cd02163a0440000311083d62c2601e1b89899e, 0x24c3c9ba035e12a96a2ca3be084ecc9964c4287f9007be4158aa532ea6000b189000c702301602c0015984380460000030566e10ba8001b6118ba905000018829000000cc708ff000018708e10001947f8f20005fc80074, 0x2225d5ef81620a602281bf4271440880027a6fcdf80061e4dc442035e12aa1ab1520ac440008832cb180930f26e80d784aa5a8b15ee9746268cd05b1589c714e28005f6c3c9bad459462588974320c4e4c90a31200044168, 0x4a295d18cb88ee9143a00011080d782d45952a916b086133a54e2d258a0449bb0f0245a17102f09e1d1702f92546584930c61c3c9632ff384c7cedb0d624bed8d98938a77c109d9933689539430f9699761dc6228b129a10, 0x3f87a9890003f86e0992c20007f0dc2822744e80003c1c04309d848274002a40c4188001552c23c8002d459422101af09548b401d7cafab5983b08612101694e90232dd188744a32663ba489c09dec016a8f2a3808800, 0x665171ab0160a60015203b622000198e5458000030e51ca0009e9782f0000442035e12a8202d4512b4a638745948b401a0f58af887b0d066027612161312c81aa8bb37e14e661c54a62ca5c053000071b41c5000a901e9bf, 0x5dc3a8792f45ea480310575f22457d2fc5fac01808df2563f57405310851d94314604585984231ecc45993562f06fd454cc0a6000c33b52f000144ad298f3480188841eb142986e2625e190314604585f0b308468b07b311, 0x4287a8cdd6e5a33718ead10000786d8a41fc5058e9a363a0010c1f1844c7400479b448fe5faa29ad1f23dad15033718a80054f606da22f93e8d96c22c000045782989daa256925b98e9be6925e53400c4420f58ab81642e1, 0x384c898731b8d6c48ee1438e5038c4b15658cdc001867f0cb0000fa1a4c54002f0022a6276ad4594b4944a5b4bd31d3785332cb454328a99814c004795a2a851f2d10012fe3caa19348b1513155a2b44000db03c504520fe, 0x5c2bb8752f55ec4a17c8915f4beccd0075f8bf4c8b013f8b361612b1c43f62bae82f85f0000115a4a2429cc84e71e16a2ca4832651f5a25e0a6276a6f9b4a1a6388858abd055ac641689d7e1db5ce0244930c5f2bec6f8ea, 0x370020c0180000c33ab672001772f900eb20942fb11083d62a4133464614b3700019c2e05c000554b29650007f12da629a47f0004c84ee9be701fc000045692890a732139af05313b54d2d4110b163c24166e659702c8, 0x2ee000aa95b2b6000182b3704d04002ca11083d62c998525d096c5667c059a01776e65dc000332ee5dc000331ccd00000061cc398002b30870059f000590bd5772f95fa37c48888240b807520f47e4319706a666ce46033c, 0x8e4cb0c49fc000044be28a52ea25782989dab4829cc84df38139888406b51654aa45ac21849fc41e659702c85c2bb8751655eabd8941200b8be448afa5f6c6403afc5fac04958fd5d0cde4d33c9325dc10b412b64b551b2e, 0x5e12a916803af95f56b3075a4a2507ac5022a62768539909be704c7b005f14ba8a2eebd055ac644ebf0edae55ce0244930c5f2bec6f9c26444858da0a3f8519811eb546cb47b4bd848694088005a4a2401946604ca151800, 0x34a0013bd809d2a1137ced2f800029ad459422101af09548b401d7cafab5983b08612a2670277b009fa74a849b53b543177000044442035e0b51654aa45ac2184a89006c294ba53950a36b9ce09b09fc298005a8b2844203, 0x9da5f0002d25125de64088406bc16a2ca9548b584309006c2a62a674c53a52d4ed4b6a1abc4cc5295d6bb97c000b5165088406bc25522d0075f2bead660ec2184b0a2ee9fcbe1a551d3a537a849da5dc005759b15dd4ad78, 0x28cc0996b201a06940013d3985f0002d459422101af09548b401d7cafab5983b08612b49449779905f2704c7b00a3a74a844b73b4bb8005a8b28442035e12a916803af95f56b307610c258517cb015d1475769d35e142286, 0x1be024ce30c6443a8492ff110b196920f58a5f05ea7f34a7f0f5b144a70e8f58002fe2e92980032c2acedafb01267172892384828752ff2a622107ac5083348e3a677af0e8ce9eb0000cce39c70004f420841000b4944803, 0x847c8f80053e4788f000618024ce19615676d7db1b5ce37d9108858c24901af05a8b2a5522d610c256928958ab44299eb9c131d3ba7e9d31e136a414173b64ca5bb448f8fe46b3b87ac002d45946596885315676d7dae7, 0x398f30e600054809813000110c5401ac5b009f8e5b2065acb8a3b42000acc21c0b65c00021c5f65a000198e7640000030e71ce000199cb396000442d459480d784aa45a5dcf591e23e6597a0c017e7f14b800144edcfe000, 0x5bc020dd304010000030080100014f8080100000f04229c0147888e1f831c62929118365151d411a0b8a91402e07fd9fb041dc4ed938d900028818033566368bfa3f18e31404ae629e1f4580bd5683ad7f33f152bfcea9c1, 0x338be5873125e811172b08612c3c1689571c11466878000619bf04500037051008088000229010103bd7f8050886e03c2e614e1e8b8b211520200001e08a404a681d67a364771b80f0ad1730a71b01e86313a54cbc4ff92a, 0x14f1c0b0a0778d0386c026000554ad0d8000504f40a7000a256a2ca11080d784aa45a00ebe57d5acc1c048ea124bfccb0ab3b6becbbad13d614da14e062aa5d738df17a5f1e00166c0c823aaa70f8141230400e92dc8f9c2, 0x80b5144aca45a00ebe57d5acc1c048ea124bfccb0ab3b6becbbad13d614da14e00e92dd3fae71be2f4be2d298a4788fb156186718d9c25f2c398f2c641eb15e0016640d823a82662368953c243981f0d099eb4cbb03c3e3, 0xafab59838091d42497f99615676d7d9775a27ac29b429c01d25bae71be2f5694c562a6718632258cbd1629631a02543c4e91dc96a3941828c1d00026fb5f3b6b72821dc000b09890f01e0000a27641e00029711080d784aa, 0x12a3bc00186766254000265dcbe5641285a822107ac53346461307800000c4420f58a340989477c41d0001775a8b280188841eb14cb0093382acedafb5a214c1313128e1d21d82600022101af09541016a2895948b401d7c, 0x5e0b51654aa45ac2184ad251200d07ac57c43da1209d43c86c3c49a910a719e4991de5aa3c87800022101af05a8b2a5522d610c2408c885393a4132c82401d17a2e02eeb49448538f09fa62ce01dc968b5b362c0cc0b0989, 0x9c0da3314d000a901f83f0000c1bc93b0011e4b513a000220132c824000c3c06e34ab51652035e12a916ac51de461fb113000a7c898ef00009970ae01d4be980aee5f2bf048ac85eabf57a12b1faba0441206325dc08a03, 0x9548b40187833c684132e15c03a97d3015dcbe57e091590bd57eaf42563f57407e240c64bb811610c25692899352214e4e96792655393a0f814e3c1a49c09bcc98ee9d0184a68110012214e2f77d6419ba3e72764341f974, 0x51200d293146501e0000265c2b80752fa602bb97cafc122b217aafd5e84ac7eae81104818c9285a8b2901af09548b420289006b143c1a133c44c08a333346459bcb859a944834b77d6648c9ce002200089ad459422101af0, 0x594bc25522d2ee099702c85c2bb8752f42504817bafa6321d0088843da7bd518787c2624778aa846ca1983321ec5e0299f304f1e25f0ee48266857816932fc11f0e279c0440017f15e2bc000307003b8000fa1542a8002d2, 0xa60000b08840600c08d8fb24a0a452ca95560520a339332791a8270002210180302363ec928295560668c9e4af2de4ea544d127c1300011000c08d8fb25606c1d85b0cb6ec4adab1b2700b00051200c4420f58a80d692d4, 0xb6133811000046c081604c99c01c9f55d2e12a00300009c0b00302363ec9088b2614ecb874406a0984309b02a2530a679101e24fa5996f276cca6ab35322cda469c000c0058193e9552b4b80f0000025980e800002596, 0xaca1d27256a110002b2d69ace1d00058102327a688264d12752ba565b12d5312649dc14c000119a2099342d998364413800b020464f07893f2dd2a02600000ec08110f127e4ea6a99c05a5b81100000d2a4b849893a71816, 0x19141c6f5062e237470535a996f81a81a3604fc340af0687e575ab55963880003008c07adbd1519142283d061ba38033535a980d49f8de2e36f80d068068ad575acb36a7f892be315e002c7827b24c20132d802334531264, 0xb2414c5288895296d2d4ed1c489c819960220000f08bac46d448066a2a32284507a0c3769a8ee360885124252060000f030121456840c8a0e37a831711ba3803b1f93ac40c1a2b40f63b80004606007ab15b724745433508, 0x7a44e80013d390480002385452608980004d2252da5a9db3a829ad392ea8160088000294712272066582980002209a44a3804eaa51a0260008d9508270000452da5a9db3a92c026001606c78119a3278132d84d12752b027, 0x9d24e9602e0590b85648ea1e4bd0848585db6495b2b729a278bc0002823e8a489e13c0000181129a568bb94d0003700f0702ee000511b92b40007f2ac29a001520580b00012aa685cab9c048921be3a97f8b517254cb7120, 0x94f37d3c1c8000195101ba00036d409a7348694000dc30c2885231c2806e004ad0250808039a186e0a0d2000038e80d08005ce2e46f9920008e11b1784b696a4717800000c08a364716903e026226aa4f211422130133ca9, 0x32cbb97cb02628b842c1a597cbf0dd4bd00eb80791613912251c236b481f02a9ed3de7e40001c7387bc0024a55279274ac059261cf412e3d67b4000318267ac000fa03c4b8970001fc834f40000073012da5a9db3a9392d3, 0x5f2c09343145c2160d2cbe5f86ea5e95e95296d2d1c89db3a92405396a578000110069a133cc032cbb97cb02628b842c1a597cbf0dd4bd5c03a97d091590bd57eb003fe3c8b09f9302579241e83d6578000110069a133cc0, 0x590bd1700f21d499caf11391296d2d4ed9d4b4d5b47d2bc00001cc04ce659702e11d43c82c15eadcadd5b15e000044019965c03c8b0b02628579529c83f308caf0001f4504a49f90003e80f133390000088034cf300cb2ee, 0x2287911a2559d3301602c99d6bb53959297aa163b24656e4e9702c85c2bb8750f25e8bd4848550b0be448afa13c01d7e2fd6024ac7eae829ac51811ef34864cd20000233aa434ed4b08e16985392eb015020300064970858, 0x46caa6d24869301f2b51102287911a25527480e74cc05c0b2170aee6103a8792f42121542c2f959261c03aedb24ad95b89e29ac50b09ef54a4b8f41eb25c002b4566406000018114d080d2dca99128e11b2a9b492603e110, 0x4ec9d2441a40009c942ab02f0000139e446c9694cabb95f23d602319545780001104c99c50a34914aa52c08857696897000952929574a24a8220000261108e089978552578f24ee25c098000110069a1339a44b52a644a38, 0x4ce658048921563a97f9db2dc71d7da0d288881289604400015984380a944000a241e8800003178a83c000fa282510a2000087165068001b80105c0960003f86e1410d61ac0001e0d62044b4200d60024b1a45232f8f5800, 0x505259192209506c4d8800522a3640a820000451b5a40f8956538275813ad76d923c93b88a1104cf379581eb4828c9101b19509d948cbe4a2001642ee5ea4a17cafb3fa01cd8c2c362000521fd3fa00008b022c2c5035896, 0x97cadcd8a414747b4cb2e5012248ce0ab38476d052203620006d8a4404a04d31f2850880000110072a52a9142205858a2e0590b85770f25e84242b8555f227803aa53de7b4f680046d6903e25594e09d604eb3c93b88a110, 0x4b4aed604ed53257a47a3fb481f2d315e00009cf22363628fcf6a5a57723d602999d06c4001e49d2929604b430e7b40000302209cf211422009a66cc046d6a133da490c1f2d315e9533a52aac096e61d76d922f094540d91, 0x5607b517a4d96a1025ba519509d946cbe36200124a4b97c94400003980aba514a349292e5f1ed00000c0882699b30013da83c86c4af4a99d2b01649875db28ec92552f129d47ab05029e26f9b1000a6cbc4ec2f000013a36, 0x52200141a8d950a240000304c09c974cd9808d933aa99048fc441ed4b48bd5dc8592123c29ad35349ca5acde56010126cb74a32a13b28d97ca080000346c09933cc099a6c554c8247e2212d2bb90b242478535a6a6d394de, 0x6368ea409223eea5c439c8546568552a6000289da2a30003f84388700036c520fe144078a08dc410774c7087b7cb307bbdb20eed0368837c2a5c0017f0600243eab418e4a89092290248800114220b81640f25e8424a689e, 0x38476d05220558001409a49bc6900000302209d604c02f0b1176d929d6a9940a749bd2a13b2a600000c08a5504e450884c046c99e5f4df48cadd44a9132cb9573809124c30ce2f4156b0c6f8ea5fe76c5a9532dc71d7dbd2, 0x8f2a1941000b5f6466fcde4de9b6769eb00000c08826b5099d1b02725d302669b15044408a1e42bd3a6548885805e1625a430ebb43e5a6b24956594a754c8c8d24df48cadd48aac9bcac0f5a8f362000cb2e5012248ce0ab, 0x16c03c8811435a65964109236f68d68001485046d81e1fc820c756e58b300fb1ad43eb30d68001b60787f14114868d0c1f1838b14002864df1e5620000089d553000912aed4885392ea8160291001226769eb504a4400489, 0x5ee87cc89749341a9632098cc7859c9cd180f3963000066734e68002e84a17daf65ea4324cc5531a4211337158c0002331c02689800006210420001285f709ded10c43e00032a264100024cc7754e936d34b73ec00001cc0, 0x610c245b00fadcb81642e15dc3a97a2f523615c312f9122be97e2fd36c1f9808df2563f57420858c43010a0927710d6133823c1a99b3330243019c93b000b85700ea5f4c05772f95f8245642f55fabd0958fd5d037c3f007, 0x2d058de0acc000b096302d594000c337b58c000c33f258400032a1a434000bf8be17c00001cc03632252d02699aa45532bb5a72a8202679dab12632499716a24ba825006b4fb23196f69953da44829fa3aa9994e9ce54286, 0x9512e0d69f646329e5bda654f1d546a41b484eccb2e55ce0244930c3382f97a0ab4347fc950df1d4110e13225f276c4ea0a61c49cef99063cc4962837128b2865acc712178baacd3904ec00030732b34000670bc1780056e, 0x598000199c4388002b9cd95940007f2144280006d0305665fc5103301253c3eab41d6bf854aff67e740e8ced588000019b19129695db0804d6a133cc099aa46b72d354c03c5b4aa6133b64b840588a094ccc65009cd24a7e, 0x2823e8a594b00000d8531d594bfca9af4add2aa4bad15a4b51929342c67f19c2d10015b992a1643ccd6061632c60020846d61eb50001685990419ab255a40005589440b19c82b2b389081dd1e3599145dcb325a20007d167, 0x25c9064d23b540b3d671965cab9c04892618671620ab4287fc950df1d4bfce13225f276c619c7414c397d9df320c79892d1196b496a2c202449d9ac2f5ac49c000dc03c0103aad6000c3d8bb355a80019c135296f7169000, 0x1bebdcba06a7a2ce4f0ad90000456b32518025a21b5f316148f7ad100019c290520003e8691df3be0000f1411f44cca4be13be000a08a41b60788d9f17c068cd18000224ecd88a192e02e44a5a5769625523196f3b54cca7, 0x608340989477c049c000a2608c1000031792c10004975bcbc19aaf126ebc0001867d2bc40030861325c091343c2cd63333826a031b72f0000ce09aad26dc0856f0005c2b80752fa602bb97cafc122b217aafd5e84ac7eae8, 0x5bf2b95da984ac000088033624ec970a192ea818556e0172252d2bb4b13b584309954b3d672414768c64d4b724eb81642e15dc3a8792f45ea4557b8570c4be448afa34677c03afc5fa4303f3015944ad04ad15b2bc05f8bb, 0xe60000e39a60e0001837c5ee000aa830066accbf8a2008078a08a41b67a8cda6018ab980487a0fa0695a0eb5fc8a8a78a95ff4ad0131b18e4f8b82569707952ac313312a92c4ad95caed4c2d10000111a2604ae95a55258, 0x54e1f2d34b74aa95968ae0590b85770ea5e8bd48a8570c4be448afa00ebf17eb002241f9808df5ee4ac248221faf797418b0d8c1c9a87363225190ad664b10c13000642cd409321000619d7b21000071b23190003700f073, 0x60acdc51270009557380912437c752ff16a5b8938b5000acc5117f0600cc6d0090faad075b3f29ebf854aff3aa315730c753a74c623d624e00008a6704d6a0d8c894b4aec9d8a159cb3c9725892f2aa7680b53249e4cda2, 0xaa099314ee4c899d4dadf469302669ad2765e15b4792ba001482629dc4ec000275bf2356a92e0000452c2d358009d50127000044132629dc99e553099141018422d4568d0c0a8b96e2d52a2e05c23c8ae8570aa49c2a800, 0x228440ae8264c53b9325a853b3026693b35a5ba3ca362bc5e24a18794e9051d4a349aab25e95d0016bd3ccdf2dc000088264c53b9325a853a57675ca790e9691898496402e51da645ca9ed215d00004401ae10aeb80790ea, 0x5029d13ecbd8ee4ed32cb1276002444a84604ec0001100615450cc004c9953e4bd25c000088030aa2841326452133493800006099312679dc9902ac9546d2109dce3998a502a8000221549392e2ba8d02a8000061549392e, 0xaa286602a604c98933ccd52a4b89daa790b2524125a3daa524922e97d2c540a744fb37a542432760000880390815450ccd52a4bad42a9980a98132620f969a5325a9244ee6fcb145c9163b93b0000440185514330013262, 0x55d2cd21a3000000d40cbe9bea5122c820f8a9cd880002200e420a1980a9a58ca72bca05394be9bf249452934dd39cc200002200e422a9143301532509bca214b49297ca6d3ea43950578000265244b8ae80002200e422a9, 0x3629426f29552d38e5f27d4608ba4395e51129a4926c366b81708f22d21602f9fb24e000182b37247ec000670be17c001552d25a4000a520865972809124670559c23b68297d9fb3670f0d98001b66ccd98001487ecfd800, 0x4eb81642e15dc3a97a2f55ec4a02baf9122be97d93b00ebf17e95e6027821392b3083f4d0ae844c5ce2a9730004f4b9973000078c618400036cd395e000290fa13b00004401aa90aa286602a604c98933c8424e4ecae984, 0x44019db5f6286602a656e295021e88c31ccd89b3392728f0000087180e50001487b8e480008c728d980008c724d880000c4708e00027a704d38000060441326224e8d954a3f928a782a8a1980a993e4de90a9b244265, 0x4f9378ae92e4caa7a668272096bd364a84865cccb2e70122498619c1568050d0df1d4bfce13225f276ca99c734ec388e2fb63cc6cfb9e088c622210f33d00da342262f2db08e0001b6118bc9790003f9031e8000078c4188, 0x5f276ca99c734ec397db1e6367dcb9bcc137186341e82440000880314330052b403626ccb99ca3925cc001867f65cc0017f1622c4000030220993112746d2152d2a94ce8e02a8a19047b517d656112b8204b0980a991fc94, 0x4320ec4d9730640000e36a2e60000181104c98893a365528fe4a29e90b2093391c97ca0e44055143301534df4b48e0f6a2facac22570409609f26f15d25c9966682732cb9573809124c30ce1cc162488558df1d4bfce1322, 0x3261e42d0501e00980001c73a3c00031c0b416800030566e403c8002aa4c83b8001b66801d80002201e25b110646858a0320003f81814114436c230dc30c5fd5207b2806e1758095a03c1140072701dd5f2b50656f83cae6, 0x4401855143301530264c499d549274708d91fccd90b20a4a25aaca7b532a7c25c5758422f9bc936570409605e08e4be9be489702c85c2bb8750f25e8bd42baf9122be8d72b600ebf17e87e6026e8958fd5d00c81d877, 0x5cab9c048924a637c752ff17a54cbe0412380014a04f0aa6e0b49650ae17c2e0771e4000182b37261dc0018656a15c000dc280154004c0908ab41900002209850cd23c8a808982700000c08855143301530263c809d50026, 0x340104000a221c680000fa2b2564000a2554620000dc282218ae80024e1fc9741f2640006e0fe1264b8000dc2821fc3f8001b8078349270000cce71220000440182614332c13cd25528e242294b5f6465f4df9bc3c97caee, 0x404c6c9f0fb6240a814ce305400033829052000183a4342000088035f2bb98619615676d7db1b61c024491c263c09a65cd25528e2420ea5fe488901535ce37d911925caa501926808226c42c6865a7a0fc95d3111a8ac87f, 0x908a513425035e105131796806841543b290214b984b7066c4d98410003e8649b3000619bb1b1000a902584b000554a4148000554180335662906d8dc30c5fc512a40d03157302f27e0215907b034ad075afe4542a57fd2b, 0x2a860847af898006894a2a18e5c0c2b2a3e469940a029c6a52710703724cca4c3b0e0000a08dc0e02140001e0e021a1d87000000d7caee618658559db5f6c6d87009124709892e5414bd0220ea5ce37c134d232532d54a38, 0x24054d7a1922391f54a0324d137c20b0660a215ec29535e21a1d8aa2b27e4152a33406856392725c0f21e841000c701e03c00036c38086000078768f111c5fa84507a0c3742114e00a2317f8e055e558760fc18ab98a00d9, 0x1247098930c63c6597a0441d40a0a438381a0d8d8800006aa4d03322e60a0a43838180d8d080063829014028000cc8ae89d8a45e4b980002200d7caee32c2acedafb5ca024491c241409850ccb04f34954a389083a97f922, 0x9083a97f9223240c820a81434940d79733664b0a11597ba6208fbdb0820007d1412845080001e1f44b096000006045872ee012248e1312618c78cb2f40883a8192a9342c54d897338ea8c83973000289d41c7000c3977009, 0x908a501926814a4117caee32cb94048923242ad008ea5fe708ed953240489052fb2641066228160cc1442bd852a6bc4343b2b27e4d00410000440190414a09850cd204eaa51c11c8fabe5771964024c972809124709054cb, 0x28c24c00003022cc8429e81e65dcae976640db6119842ec000018112ba5dd990853d1146119732ec0009e9762e600001886340878990930002887f0dc21c214498860000c6078850000440182614334813aa94704723eccb, 0x4c9a11c4979089927728e9c73294a8410000440182620829450ccb9a409d54a389080c88e47d08201c278555f86e17e9382d22ad7d057012c042fac82563f5740933664b0a111a0640000181155224d990853d00d952976, 0x3920000880391409820cd24b047154c9747f2d51787c55ca9d2a1769448f0d08009151ea414952ec5d8001765369ca4447e51a9da3c17600121e47976910a363c2764f51f8bb0004e8a0e3c17600061d6bad523800001aa9, 0xa34134d239272925af29507814d9ca000011314d25b0960f04ac94f63ac12655de9eec858494164ac6d879ad632c458a3c0000022625b13493029c48f2ce5a2573c0000132ae94091d22a9b5612a1279ca00097532c87, 0x47e2c0d388847c5da7729d188729e81760004f4e99ca000a724429b90e7814e97600004401aa947f228130419a49624ac822ec220bc4873c0a74440000228f154a3f91409820cd24b13325e1ca110aed6aa895ae8ca5a888, 0x6098190419a5228e49f451d38e65295392000088030f93492c1ed30f3ba5929d52169a43ce3b5d6a9391ee9bc7d0005abb587b8002bb508a6271cec50c7b40048292f255471d3000024750925fe54d738df5ca106452a9, 0x54e5b03e4ee964a76d348730e5e1394e3b5d378f70880008d91c5aa30e00008803065228130419a4960bb4843a67b5539870f8724fa4ee964ba5485a64e538ed75aa9bc7b8bb00000609a6928e9c6a55484ca3c0974fa000, 0x5408d265cd24c93b947479b229de6f1780000452c234016008bb00002200c1902691410669258238684444843a67d153cee9641f0e4a90b4cba671daeb549c8f74de11000008803064684bb48a04c10669258238aa51f888, 0x580b7164987001645224de392000130880652a8bb4d22f0a891c26492661cd0ab730e002c8a779bc6840018734261c0001104c8e2d148693096d602345e6b71649a1000044134d23c09611a29b5be61c0001100622019026, 0x3c0098f59f756ec216e9f700000c134d24b732cc38880653b584a845311e51c491466a26541f45029da6f1f70011e25f23c3e80008e2c03c0000134d254044ce4800006220190269545da65cd294261e5aa4c392ade3c913, 0x4833a2b530840723c8a1104d132d702c85c2bb8752e25e8bd4848585f22457d09e5a4bf17eb012744ad9b0fd26884d0f3f154a7a4faa5234b08cfa1ae274000a08043ea7d4000654464e8001812752dc2a054000220c39c9, 0x370eb9fb001300a00fc0845384612905cad06392a1e23b55cbb4b6675ceb8000060444389e5a4f70ad0732c0b519a9f483eb58fa00064a4d0fe1f4000a05374df34a000ae88710e0000181154409a692644713b94e496, 0x9dd3a2d229c3435a83e49656e9051e2339501525730840723c9d1965ca0244930c33864858af4156b0c950ea5fe7097c9db10e480922fb6367e8d2ab050e7d0d99073f6a8ca32c762ac81fea060180a9ac83200010e2f206, 0x50d3309d0009d02213c4dd16200276a6c9d922184276aca220000034e12214e2769d33654ca849da150000111100c91a2a05436891f23f8f91ed408320000440198708022019026997348e4910228780fbce92f099151238, 0x60981947a98009d1a00b2eca80012a16116891f30947f1f23ddaf9b8152438b127538d4aa869953a532802000044018328f409e60176468a8150a3e8f96891fc7b01600984309b5f3702a4871629ea4423851ca5274a5e, 0x9800980130a04e9be7027e98c8f52f478910a349d0000073001300261409d4e28e9b89de7027f9889a13523b4cb1de438b1998a1e444a84662c4004871622c4002854dd1dc5880002200c50aa69800c80057397609c00011, 0x2b857000121641369ec2852f000008ace59e4e913996428c749d000022b3d671153464e80001100722a55026004c2813cc04688b5843091633a52da992753714a2869989a51ea5e8f12213b4c44f521e53a3116200001a5b]
private def c_0_3 : List Nat := [0x440184096ea7013002275349340b601ec2813d6e32cb94048923386497a0ab38c3a97faf913a54c9030d2f0a8cc48aa2b4620b41c82b8f88680987fe61c4c00008c70cc38007a519d8b0981300003297f13026000155, 0x16c03eb71891de2a98c1786282598133b844cd5aba1626a52d6601854ab1c3b9f58a6f8cbe877000ba21b3fa35c5ecdfb2e0ee8983b80027a5ecbd8005484f40c018000044018aa312620ae15a54acc8bc000390c55f115c, 0x3920006e0fe13426800011628c08d19c300004401caa1620980113a9a496e74c8a35a8b5843094d044d8502751d1e53bcc45029fd2427b94e261772f95f8b80752fa590bd57eaf45c2c0495a221223f5801ff2cc18c8dae2, 0x2361617c8915f4bf17eb006027fc959661faba03b9c3392518f61884a32f83c9ae0a2f897b90f0a20000310f21e0018e0510a20000880300470c8d8262753485b00f61409eb71a34a45ccc415c7ec5699009d8122691335e, 0x4d734ac925b5db2b96485100000c08c7a9808d005a58592b7e572d50ee0000880304c00985027add2aa4504016203c5b13a9a46b53425b2268b674b08612a3a3ca774f731140a7f4912de538985c0b2170aee1d4bd17a928, 0x4f3b5424794d09b66227195492253a256007fcb30df0fc1842c11b250a054c3086122d807d6e950a24db47897c904c89ec93310ce4da21280d8bc319676160002334971e04c0009d92356a8790000440103204c1443b93a, 0x214f600ab2016259825815000619bc166000071b58b10004f40a015000a901981502938c0a0000ce0500a000022b85700ea5f4c05772f95f8245642f55fabd0958fd5d00081905127409a6904135a44c3cad39d099274b0a, 0x9b89e4208000061440103204cc2813d6e01e2d89d4d24d0104d69130f2c2169b099553b6740404c93a5424794db31140a714fe9225bca7130a242c4789b465972809124670c924151ebd0e30ea088bfd7cc9913a54c905a2, 0x9d002c1330a04e95919cb713090e700415009e26e4a70a8104000110060541300261409e3d0320ef2aa6000b4ad2dc4c2439c092c28ce89889a13523b9991dc20a8f90e104000030040c8288150ef3a0134c48ee9714ace9, 0x9da0998502751ca1274879000044018150ee0081947a9808d25522d610c241330a04e14676a890a93a1342649d2a61424a89b89d9404c40b000001cc08f51e25f23d0a80000880302a1dc010328f53011a4aa45ac2184851, 0xa902e82600000801cce02a0000880304c009850270641440ac7a9801dd1a4aa9db3a116b08612105448580a81e66e27e501382622794d48ee74ccc8ee97147c870040000880302a1dc010328f53011a4aa45ac2184851, 0x4aca26540540a2b4530a6a9881600000302200a3d4c001695a5c0a10ef2a9189814feb39702c85c2bb8752f45ea4a08a8265f22457d2fb00ebf17e9126027cc2092b3163f5741930a309c10851000071cb051000619f5041, 0x1bec88cb2f40883aa602141421de74ac48f48d25522d610c2567a3342095088c888dc1e4111453c61160947221a0fcb015f4370001f80000c4983c80051292c2e80000604536ce04fea603bcc01431e91a4aa45ac218480b, 0x21f26486aa72ee1f04a9116770d16a11300004401c7a98002d1a26a4c68ee661f62224440029d51e9e23bcbd4c76a26926647725d1fda2936444001867da434000a43ce11400003004044048923846717cb0e624c318f2e7, 0x823348792621a08992177048254930001fc09012000060acdc59260001949c92000000c010110ef30050c7a4692a916b0861202e5b85d9d2a6167ace4660fe442e0590bb87516b5ea4a08aaf932ebec2280736d0c1ef23b, 0x4692a916b086132dc2e854530b3d6700709e1557e1b85fa4e0b58ab14cbe82b8096021856412b2404547e9f33beba093195326435f02c71ec3409c84f0000c60d13900000c08802980025641158f402e5c0a10ef2a967ace, 0x6443a8cb21459eb3a110f6418f82370aa28b0489c000022658559db5f6024ce2cf59c720fcc3a24c0000899615676d7d809338b3d6715d2ef0e89000002200801cc01421de74a6d9c11e8059ebadc9fd37ce80b044e5c246, 0xb12dd36ce04df3a0f5d6e5308d25522d610c241fa892220fc00011007381738df17a9feb70779802863d2349548b5843090172e2542462233113092024cc109894727044400011004024491c2338be587312618c79738df, 0x4682843bcaa45a02c9314519a4e0b10895a8498000dc2822244480030cfd4b10000871689c00056610e0392600004401003add1ea602341421de5522d2beb3088c18608cc8900001f45888880002200e3d4c00162843bce9, 0x5660c00487d5683ad7f0c71524f8b84a85393a4d902b73c4e0001551440c019ab32fe36c5201a0121f55a0eb5fc8a8a78a95ff4ad010fb27cc48639705326ca76c330560ac000670560ac0031c08c0380700002200e3d4c0, 0x45ac218480b9d27ad4c26dadd38137a7f9d01625b85d0a844e5c4a848c13d7caee61c1e4cb2e55ce0244930c5880fc5f0ab42837c752ff384c8a539db2f8c497db1b240498071056567109c1d93c678a2a00e000554bf833, 0x20a13e18bde4d41626203f0000188b05800000c089c49802843bcaa8f4cacec9e33c5150278000660fc1f80000c38c1f8000060443bcc01431e91a4aa45ac2184a0301c9de702799d15a8070000060443bcc01431e91a4aa, 0x581610f07384a13c002a407c160002a40580b000003022008559db5f73010a47a0172e03b8a14692a916b08612b3e3731007225d87b1705b019a98cd09e0018e039072000088035f31ea6000b97138050877954b3d6703f, 0xc0880215676d7dcc04291e805cb80ee2851a4aa45ac2184acf09e0602ec6e6200e44bb1705ae31a98cd072000111457181740000302200a602148f402e5c2341421de5522d59e13c111453c62098b38c8e4ef09bb0f, 0x820fc000030220083bcc01431e91a4aa45ac2184a779c002e5c24601d3b537a7f3435b94e2cf32cb9573809124c30ce2f41568506f8ea088bfce13225f276c5e9202f8c35872fb63cc498d83f0720498c11f646cb0fa839, 0x2563f57403f6161242904f01a1044131620c5f597b6f322034000030220083bcc01431e91a4aa45ac218480b59c47cf090d62c65466841104000018119802843bcaa8f462cca99372a13c0001100600a3d4c0016b386692f, 0x22abe448854450bf4891ae37437c958418943f4b0ae804c1b01c80030ceb413000006044010779802863d2349548b5843094ef38005cb848c686b729c59c0e5702c85c2bb8752e25e8bd48a8260c6be448afa5f8bf580301, 0xcd4d44c8838dc13c000a22fe315730490f02e45d4d1092000bf8a2b023157349d96e9aa68c9e1729524f8490000e5989513842481c8000060440127f9802843bcaa8f48c63ba4659c0bd7d0570121f980ac85dc1457a2f6, 0xa563157307a404c6cf292a3ff6f994a9c90f2a0923b719e3e46b0527bc338290001b6288bf8301b40cd598090faad075b3f29ebf854aff3aa0691529c3a5022329bc0a40011a2584beb7c2880003d45464508a0f4186e8e0, 0x5fe75463bcf1c26f4053d41d2065a9082000acc5117f0600cc6d0090faad075b3f29ebf854aff3aa315730c7160705e78780002906d9552fe0c019ab31443e87f0040121f55a0eb5fc31c5493e2e12a8cc22e0348a8a7aff, 0x9db398e8878104200044641f00f9dbb671f23a416c4f0140006d8fe1b80c15997f1441181998601253c3eab41d6bf854aff0356f8040e137a029ea0e9032749bd808000acc5117f060368230330121f55a0eb67e53d7f0a9, 0x100006dab31445fc180331b40243eab41d6cfca7afe152bfcea81a4541e232008010000aa8da060acc6d8a42fea90510041fc0ce550c55cc0243d07d034ad075afe45453c54affa568098db3f3aa3ec9f31263d6f94c29a, 0x33698062ae60121e83e81a5683ad7f22a29e2a57fd2b404c6c6393e2e03ed8f33f11f6f92b2d19708f45d1e54ab26827a0445c0e04bc990a32a8cc22b6102dd848529d202a5407976e3e0698ef7bc335ae02b010740e8ced, 0x14c3855a0a1bebfd3531e3b62cc0c8bd2f80ac16bd740a8301c46101a000231c0070000520db1500b4000a43cc0ac000db330064000dc11802800155060acc0f141148010bf8da54836c6e0a21fc3e8198490168d05c1ea, 0x96e95050877954b3c2aaf529cbe4cb2e70122498600a17cc390a2101be1119112063cc4a371450bb0502c01900000c088779802863d2349548b5843094ef3813f80b9700365ba310721557a94e5f265972ae7124c30042d1, 0x9342612a019056b81642e15dc3a9712f425045431af9122be97d84500ebf416b006030c06f84107e4ad1d90621f26486aa72d85dc3e095666258120ac648d74068001b666416800012248e102b00000c088028f530005a56, 0x23e47a251392c22687b3046a83005f819048d5e6305e47ae041683903200065b260720001837505a0018e04c0480015203a032000018020221dc074ed9802863d2349548b584309016b3d671a14ef5ba7026f01a95919cb7, 0x7fe0e1fe33e4160e0000a276c0f8000dc0082f01d0000040440187701d3b6600a101b3a537ce04fc150f5d6e8f48d25522d610c2567ace056b81642e15dc3a8b2af422a1882e2f9122be8efafd6006b83f3013fe43495ac7, 0x5402024cb7048910f1b85098a8480008000619f984c000619bf849000044010035ce37e3d4c0468b3d671df65857415355048e15acaa11616881f80002200e60214add1e91a0a10ef2a9168ef154c60fe0c00740f87b0d0, 0x9808d167b2c2ba0a8248246a2598582a1b440e0000110060083b80e9db3005080d9d29be700195ea538050925fe72d738df1861557cb0e624c3191009088b94951ff4fc150909963d75ba3d00b468b3d6703907077d9603f, 0x618029871211568506f8445fec89891db18672d7db1b0100e0778aa6307f16b3171800e84b03e1ec341ffbc607e720fcb5e04a1261b19f6e8f8c1600800019c2d84900019c12825000c702301007e00008803004b9c6fc7a, 0x1a00150a3e09a56cba80a00000c088779802863d2349548b584309010a394a4e90a8a113f4ed9c09bc0400002200c3bcc01431e91a4aa45ac2184acf59c03a7680d9d27ad37d6e9c09f82a0190aabd4a72f932cb9c04892, 0x32cbb97cafd25637d7b22814c1883f31a5325d520991632b784a2f02c6b5a2180e000044010038f53011a00897ea519882f0aeb39678a10ef2a916b08612a3a74a849daa1a711153be17c052a05e86599d8bf176c0d820d0, 0x602bd57a1965dcbe57e92b1be01d7b22814c1883f299632c1c4a19e0330fc7b025000619f6019000008088038f53011a00897ea519882f0aeb39678a10ef2a916b08612a3a74a849daa1a711153be17c052a05f4c057aaf4, 0xbe0297d3015eabd0cb2ee5f2bf4958620fcbd91431a01c4b412a414120e17811f5acbc407000060ddc1c00002200c0147a9808d0044bf528cc41785759cb3c508779548b58430951d3a5424ed50d3888a9df0be029502fa, 0xfcc6ad100e0180901b0253224b4c00380280380013d0280500003302839db90140000ccbd038000bc16b3258860940000202200ed147a9808d0044bf528cc41785759cb3c508779548b58430951d3a5424ed50d3888a9df, 0x53202c074989328c504a3b96e0952618b5b30c16b325044116239c597025c0580000404401c7a9808d0044bf528cc41785759cb3c508779548b58430951d3a5424ed50d3888a9df0be0297d3015eabd0cb2ee5f2bf495862, 0x5fa37e6d8f61a04648c139664c101d0b275c02c0000202200e3d4c04680225fa946620bc2bace59e2843bcaa45ac2184a8e9d2a1276a869c4454ef85f014be980af55e8659772f95fa4ac6f8075ec8a0530620fc4a17db1a, 0x321b898b03608584ae97701a02c000fe01a034004237c23dc0680000404401c7a9808d17a1965dc2440680b2192655387c1421de551060112fd4a33105e15d672cf45ac2184a8e9d2a1276a869c4454ef85f014a817aaf9, 0x78c0409894705417a1b1aa6e8f8c1600e0002880801000023851b5f77e040080000043d86841601c000010030220225fa949802843bc7a4692a916b08612a3a74a849daa1a712cf59cbd19891532c0bc2b9df0be0295000b, 0x44000010d028e0400a00030cfdc0800000404401a27618024ce19615676d7db1b0112fc750925fe4883bcc01431e91a4aa45ac2184a8e9d2a1276ae71be30d0a29450d38967ace1de2a98c1fc5acc5c6003a12c0381f315, 0x1bea8461da201c0200007847e0380000202200d13ae71be024ce30c645300cb2141240225fa941421de3d2349548b58430951d3a5424ed50d3882a2cf59c038ef814044c10ae97701a0340000204421238822000194bf89c, 0x5428fad147c1116be5fa869d25b17380d1be2c0040000123a8492ff01654d738df5ca8fcd380d01a0014a8c179a0340013d39e02c000030220083bcc01431e91a4aa45ac218480897ea3a74a849daa6405a2701ab9d622a0, 0x4c0006b7275519300008009320063da60b225a940c7c0020000f0041b63f8a08a44486d6d149b930768160005ce37c5800d01a00001ce3048000042ad044000088030051ea600771428d25522d610c24042ca9b338d852a0, 0x738d4a99601b68800c810580040002c5520b00001100568ad207c49d2611a241948100f022b610c24164e950d3b648a980580014e29092c0b0000db2822907f0043fc0b000a8c9040040001e47e6d5121fe3b52651623e, 0x4684415bcbf15676d7d809338be674a91504a627408891137c3c8383eaa5c1f1aa1130b41c00062eb50fe33807c0000430c056024ce2f961cc79738df64424a36ac242e6ccd8c6a07000001ce352b68954c813c80b006800, 0x95410118cb702c8ad84309070a718683f07c0498c11f08ea8c4b30266a041690282907c0d9b836260300800044e658559db5f6024ce03e85eb589b9fc66ace01f000112ce839c1e07e0000100802200d843098fa89ccb2c3, 0x3b6c300499c5f6c6e5fab70031f4069de9c6a5415ae541474e3a91046890510250020782524a349c0a000003022008042418fa89ccb2c3468440559db618024ce2fb636779738df97e3055b82b5f2c39893221d42497f844, 0x7b0a04d31f23ae3966594a5293561d93308a000a08dc0080786d8feb7c280450753603b910c250700000880800489ccb0ab3b6c300499c5f6c6cef47d056b9505110468905104a49bc7800801000000c0880800489ccb0ab, 0x8a20f5b6b613182c23e80500019c2504700019c11823000078768f111c5fa84507a0c3746c84229c014462ff39e3f062ae618206894a2a28031cb8185654381579561d8550c108f5f0808172b41f6c484699b2601b6601b9, 0x280364aa18211ebe00d12945431cb81856547c8d35910da4c0172b41f6c798901b3a8234a91012547fc335351461c060a9539e6e4eb8451ea6748bcbe5293866593329234872be21a302a0b0131cc26dc8c7504768884047, 0x94e6dc0981b25849cb41a0026000512b80360000401101267015ae5414c14cb0ab3b6c1940afb4410ad1a9e987004c000db00a0140001e33730140cdf1da3c44717ea1141e830dd0845380288c5fe381579561d83f062ae6, 0x1f4010a08dc1445304520f084000042724bb2f41e80000604496127340c54ef9c720e0b80000202202001cbf56e0064bc8a54e1f23e80d5ce37e718c152a024ce02b5ca828cb0402392dd2c2bd5780e2d34cb5d894002a72, 0x5213b94e013948b3967a583db2b81703d94e6dc22c2f216125ee9c723e040003dd2644d024800004046522cf44e6590a2ce0d6b9c6fb0c012671913170845102284c092c6022800144ec0248001f41142280053e33022800, 0xfe508101a02d004c000a20400800001132c2acedafb01267167c384be9aa444ca46a0a00000800404401cbf44eadc00c7d01ab9c6fce3182a5586009338658559db5f6c6d7c82b5ca828951de050a9c3e24e45c04245497, 0x8eea0402b0660a04c88114468b0d104cb8d48d41e43804008c08000060e84100000220200100354e1f140cdf48b2fe71a4e01267015ae5414c14cb0ab3b6c1802ab70031f5738df182a56454974e529d4f02894847009838, 0x1000c820a544e659009323c8024ce02b5ca82859c7779a9f1240ff94e71d3931523f248d01ed3644b08f3e70260000101100602113cbf56e0063ece352a0ac0499c5f2c398919615676d7dae71bec31912e541424808481, 0x9db242d99d150ca32719ce050ea86510a1c2eea0116707a0001801e11689c0f876121454640de2e2315730c21831e27190a5092401e00006007845a2703e1d848515190378b88c55cc20034c2b050002b72755191e810000, 0x56a53cb390e0780f540cde0780000f030ac408045a27121454640de2e20680f876306758701fe20724954866a6a890dac2513e3e062ae605e1e83d95255e5595a0eb5fc8a854affa568098db3f4fd2023cc7d4fb0f13628a, 0x5ff4ad0131b040aa6404798fa0a156a8c3da27c1e3aa0500000f4923da22c4851519089c0f8761920f01883c0000c5e18310000c00f2ad92422d1381f0ec2428a8c81bc60cb88c73fe068a90e055e55875afe4542a47daea, 0x44e07c3b1833ac380ff066a6a069121b584a082491eb9011e4142ad1f0a30f681f000078184921162428a8c81bc5c51381f0ec60ceb0e03fc19a9a81a4486d6128c55cc31cff95255e5595a0eb5fc8a8548fb5d4ac95a94f, 0x1d42497fae71be0ad72a0a9c72fd5ba9518202c00c7d01a040509e49972095387c49d290200133bc8ba5bda65d894140a7c00ac1982ca74e5248f69b203e29c174384408d40080000807c0f80003c0c045890a2a3206f171, 0xc0101144e024750925feb9c6fce30036bec8cdf17a5f002cce0208d1502a139968800800006aa6421cc0200000499c056b95050b31d42497fae71bea546080b7b20140000200604404227618024ce19615676d7db1b, 0x37e83951b693122a811c6e8245141000000400c0413a99ca545b56e38c03c4e810040250402c589a5d00800079604c06020000071b181300000c151bf8a404000008618024ce19615676d7db1b056b95051de48264156005, 0x20000040ab3b6b151020b05c00018397050000199be04600004003022009139965cab9c6f8091d4c301599c5f2c398f0ab3b6bed8d8925fe4ea6700b0208992729516d5b8e300f13ac49050b3644250400ae58a5d231ac7, 0x3e31c01000000600804227b440149d2a70f9339274a40809225bda65d8a04048ea124bfc05a9516d5b8cb1c601e2758619c15676d7db1b056be58731e5ca82859ae71be04113187040f34061740460a01723346a770ec20d, 0x128200572c52e918d63aa31dec60fe005000008018080224ea6729516d5b8e300f13a2cde680c2e804c1702a37e772120200460a10983c40f100060001fc8441e00003c6a014000008078d58230002907f14104008000218, 0x52aa9e6c07c49d29002c8a4d64700080000402001811274a9c3e4ce49d2902024896f699765a244e024750925fe02d4a8b6adc658e300f13a0c98619c15676d7db1b056be58731e5ca82859ae71be8ad698050200e85d80c, 0x5dc2448eb310aebe98082f5ec8a17aaf95fa4ac7eae81be1f850ace22b2280ca724b01bcc9cac606104b080b88802c000fe1e802c000030100081913a91533935a4e23929002800006008044e3002c281913a04f5ce67475, 0x8c390170000040442bafa0fc62483c49054610140000040457a1966620a18190704e0a893827000619f402a0000444b01004009cd9828000619d3027000289558200003705681000000cf6cae018000040110049157a196, 0x494a400c8e24f924a5396c34a09c0c800acb3901380002200954aa70f892a5fca4080031988575f4c0417af6450bd0cb2ee122bd57cafd2563f5740df635228d64ee246af4b62e204e1bc59028032c50b9bd304c0b80c800, 0x1ff0fe311790740002b82f09a8f8ad82e05c000182b370e0b80000424a0a00000300402271c8254e1f002d9197e93800a819be02e52040018c2122cb7b4cbb19882f5f415d80af55e8659772f95fa4ad7b2284322448eaa9, 0x66215c17af52080a0714ed2d6186b2a985c80ba3e83a24e0f0c783d2580a0000e20620f4448730861141e8000082bc2280006610c2180000c3a02180056610e0183d000288188310000ccb903c0000202bafa0fcc69788f3, 0x4f0a0554b310aebe98082f5ec8a17a1965dc2457aaf95fa4ac7eae800f1e1454e75388224ba3f09a56c1d05a0a0c1c7818a074000042f432cbb84891d502cc417afa5ec8a0531ff6820b4b20f35620e8003085e8659772f9, 0xc010089c72095387c00a0059882f5f415d80af55e8659772f95fa4ad7b2285036466fcbf48a8652700b9972902000c610065430289146b1392bd94e9e01383a47c8d64bcbe538a2a7380b0000215387c48b229394a7, 0xc3500300000721198afa2507e2452f432cbb97c8070ae1f97d9fd04f104140852840ea0e8230790ae1904207a09c000dc2822041e80003c6501e0001f455c1d0000ca874140001b66d0138000041f2522ec08169a5b819, 0x5ec8a1048911faba00387e9bf2f813cec00c0ecd4c3f050c441d000038e8c140000073b2421ed002cc417afa0aec057aaf432cbb97cafd256bd9140a60fd38e20a1c0b0215719b300c0a8030002aa4a8ff8061ab3ac03000, 0x766a5718280b40180015526c0ec00011006022412a70f8aa405c7745d22a5ea509c68fe4224e0329752c4ac3da47000b310af25d484ee0c60bd7129c00a68a3ea395e8659772f95ea63d671159c2b3cef8605f4c057e92b, 0xa000018110100057a1965dcbe6412f531ea9d5480b4a01f23ba2e9c68fe4224e032b388ace159e77d988570c00bd7d3015fa4ad7b2284132f4028911faba003c8a34525e3ea909dca71710634ba9627583a4e857a76006, 0x6022708016620bd7d057602bd57a1965dcbe57e92b5ec8a0531ff9c6aa6412a70f801405cbd8ee9411fa0945d2112701959cb3c8a9df1429aa451a292e0192ea588fb29d7491c3db2b14f16d3492225f02725806d58b25, 0xc20b80580000a01805ad3580a800d8060004f150da203600001003010014034ce9c6472521ed49c1f251aa7b4894240a7247e02c0d9e40160000100399d290f6a4e9132d14801b00122e46a3f0160000413a2ec01800011, 0x164408a1093c80344f4aa47e1382048104ea9cad9770461f1aca4e25c1240603f5a8b4805800038e601380000400c044ce00c01400b310ae0bd7a1969c606d50b0a0648fab9caa9b08b540b088f0c24b64e950ca2a7696b, 0x760001d03a0000c8140440740000483200000e6582e000034008010000a000801000bd415828000b84068000220200280b2748d150da247c8fe3e47b50202c0000300401802ce1002bd0cb2ee5f201d9885705f38e67060, 0x92124000490941240000d18c1280003a0921240004414c124002fc5f2bb82200008437c21000084110210000741102200007610d7e8440001557caee08600006ae7084002d149807a0001d03c0780001d9910780017caee, 0x342c058000150a805800076c559960a8000280500001402a0500000342a0540001442931b0a80002a82b0a40017d9db1566582880001ac302800009413c2780007413c278000985bc278005c0130000493fe12800042, 0xba0002e05d0ba0000685d0ba00004aff0ba000750090120000685c0b800015b340b80001582b0000342d85b0001558705b000be42a82b0aa0001d05a0b40002c1020b400055afc5f2bb82c00009e160278000a01282c058, 0x5f41940033159018c0005a0c21840003a0c2184000441fa184000492541680004f0b416c3086309e000068630c600015b1e0c60002e8610c20000e8610c2000068610c2000190610c20009e9820c20009eaa403a0740005d, 0x741d43a8000864b43a8000741c0380000dc0208d870000b2037000010a983680001003c358000102d8350000c21a4348000841a8348000c21840004f0c21a4308000d2ba0348000d21a4000656021a40003a0ca19400063, 0xfa000372f60fa0003d1ef0f60003d07a0000e83d07a0000ec3d07a00036cdd87a000a90240480001943d0650000e83d07a0001e4fc07a0004a164079000194328000109203c000010a043b8000741d83b0000866343b000, 0x74210420000c600a220840001704205c0000e84208400011114884000184bd88300013c410820000e8410820001110a8820001f4408810000e8408810001fa2b081000bec942c80fc0003e87e0fa0002e9530fc0001d07d, 0x164415006b0d40043803c6155ce6c0778f0194ae47554e01836caa0f01f12701905c1d8c583d2e8120258210f6204410831090d84408a1161200003a11622c000030b0a94458000225184500009e838440000b821042000, 0x131710480000e96c8330001680c0180000e80c0180001b8860180000040a82452a02c882a06155ce3a87507a1a4ba0060c00882407b17ed69dd0170313b40b80006605c0b8000ce05c0b80009204c3d80002a08812295, 0xc00b8111102e80f01eaa00d21a83586d6141c2555738eb361538750ec1dc3c07c8f0938328192b805c0c237102ee5ac8830962080b8000f420841000038e88410006104415006d6120f4600bf066cd4240810000e824048, 0x7420c418000c620c4180030cf9441800048a54030010ec2041608207ecd56a2d664b07c1600009e20841000074208410000888244100026ec3c093dd1020001d0760ec000370760ec0005291a0ec0000a82452a02c03001, 0x1202400003a120240000638822400004916223c0001167623800137024120470480000e84708e00018d7888e000054110841802204608a11af804600002294846800074230460000b05e0460000065684400002225842000, 0x5d84015048a540580600218017022482060161140420f5500820d41ac36b0a0e0db255309ae620c202318eb3625baa70ee0580cc7846e194ae08c090cd4470bf0e6ce8478881201586c05970c058000670ac1580005c, 0x6062200003a0ce19c0006e01068c338000b419432800074194328000101b88e86500004455056000054120010c0a5411088058720240480000e8240480001b803848000bd0cb2ee5f201c942fb04f0a41080700000cc402c, 0xdc020e188800000a520670000541229502d1dc0b80b002088470bf0901584508d0ca19c37aa00ac0001d06f0de000371090de000328770ac22846867b2337c418880de194000610de1bc000420de1bc0003a11022000002, 0x9010400015048a5640aa70f8938338408ee1e25b80b05c0048006f210a80440261141b02404111a0980003a082104000020c6104208000c21b0360000841b0360000842d045000074098130000040981300007422044000, 0xac0982086c04209c2406502c000308650ca000210710ca00013015048a5640aa70f893a3b8670f0066d100b0021803d8760ca120240000842b83b0000f409c138000ec2059a86c0000980a82452b1dc0580104421060065, 0x2886b81e0000e80d01a0001b80d01a0000c02301eb6f45464508a0f4186e8e00cd4d6a603527e378b8dbe0341a01a2b55d6b2c8498e3baf700d00007409c138000dc1141380002257c0b80002a0914a8060021800b816, 0x80181101003c5b11b99ccc57d1288f07e0ae5a25ea57c888072e84b59f226682e3c25807000cc417afa0aec057aaf432cbb97cafd25637d7b22814c01cbb8231280d80980700000c0895f26a5dc1181e43c86e20023, 0xe8118230001b8118230000e81302600018c15026000054122950160040b14b26ace00d2a06155ce3aaa700c09e554d80f01f1270190ee1801102600eb48078130000e80780f0001e4cd00f0000e8038070001b803807, 0x9b0a9c3b8780f89380c8132e80f03ab3e00e08c0c02671e11c038000740981300004c0b4130005dc0980000844c08c0000102a0914a80b02c52c9ab38034a803806b07a08966060026060412d25bc09841823042165ca813, 0xb200580000b01600008d8e016000030150808ad45a4c4ab2dc0380002a0914a80601601c09c8d3c92a82022b516938030000067b40980002a0914a80b00c0043002e0440589a94b59805d9c0270352a95030a0e0446b9c75, 0xb24058f24aa96406403800498ab92acb701764927013528a3a44a4a9068c80ccde0352f93b023950064000084e808c00261950a6d2cceb0340003b81797d3ad30a59950064000084e405c0001b5400580000b02c02c00011, 0xe6094130000f409412800074094128000fd0b0128000320680e82304600024b190460002783603a0002781a034000210940340002e00b0320640003a0320640006304a0640001d0160000301500e19d262ae9429565b80b, 0x600002e46d0600001782f0001401782f0000341782f0001510002f0004d4a5ad204a0b81280001a0b8170000aa428170000840b41680001a30c1680001a0a81500004eb0c1500032c09c002c09d2a64881140de18811889, 0x8c0001d8082bc1180003a08a114000080f24ec2280006c1042080001a104208000101482a2200820001b03600016c1b0360000341b0360000ac1ab1f06c0005599606a0001282e5a80c01a13404a00017ac206800017830, 0x154041b10aa0001784b0960002e46a0960000684809000013803022a5c2400001a11c2380004e0210d0470000d823046000034230460000c8d78460001142304708a0003d04708e0001d04708e0003f42708e0001d046]
private def c_0_4 : List Nat := [0x3458041000174d38260000180a80702cb018430951d3a5424ed53323ed11eb2204514a0260540b4128418f13781a0250011dc8811402a0882282a08c11c2404b3ea154180392680d01a0000b41281c8390000342a855, 0x500f81a00000e0596000602ac2184a8e9d2a1276a993d6a524782547d1e03ba420680940000602aa1003ac09daa6647da22204502283404c0b4208480680002e8490901200013d090120001d53a2a65e784800010820841, 0x220b0184a8e9d2a10f5ced50c09520c838f08fc3bcde0541bc310820320fc0c800610b0184a769d24408a02a05a11c1a04b2681141802a0000f8f80450000f81f0000b60f81f00001a0f81f000056c481f00001a0d01a000, 0xa8150000543bc1500001935a0f51f80602a01d84025612a383586a094060380831180cc2a800074128250000985a4250004986065b8450000212483f000092d703000000e6682a0000213582500001d8401500ca500b114, 0x50c0a8d683d0ee94118cb747e114350224ec9f82a82d08e1182a0360961441a0563ea15c9a059068000178590b20002e46f0b20001f1e30ae00027a040ac000068510a200029051854144000363200d8000500a81500000d, 0xe0641280602ac2184a8e9d2a1276a860546b41ea944831e03ba5047e1a82a84708c1501b04b0a2074148450aa0000684508a000292cd08a0001f0290520000381904b2a82001500ca5120c7807f2e18430951d3a5424ed, 0x6c1280c0820e01502b88c0b20cc0c0000b81642c8000741642c8000c710c2c80007415c2b8000888202b8000741502a0000860ecdb054000a5120c780b611c2305406c15c2881d0521141b00001a15c2b8000570f82b800, 0x16600e680b00002c1980b0000e9e88330000e80500a0001300500a00001c0c82500c0558430951d3a5424ed50c0a818299954100d683d0d61a94a2414628fd1bc7896f29c3b83f4a12e01a4c40aa9bd39dad9516a6d32a7, 0x4608c0013d3a208c0001935a0624c80704a0180ab08612a3a74a849daa641e86b0d4a502505f0c41c00508c0160cc1080f2ea0d01c87304602c0007a60e0d00005a0f40cc198000740cc198000dc87c198002e80f034875, 0x6c0014c82305a038228290bc1441983406c1209b8121fedbc1480001a0d81b000012e241b000084140400340000f8a183300008419834042000068340680000402758a0d00000d0660cc0002706e0cc0000d01c0380005d, 0x5280883bc7701608c1684708c038ba0480ec0d00d0214360a634c480582340700009e848148000fa0841080001a0841080006b1901080053208c1680e0d60841482e06d0f563b6d7c81788cac601c0000683606c00013a0b, 0x3120b80002f0280500002f0580b00005c0580b0000028e20b00005c0520a40000d0520a40000981a0a4000503b808c0000d04208400027010718108000326b40c49900e09403015610c25474e95093b54302a5320f43586a, 0x9d2a1276a860540624c80e8f13691f26f0281282f87001603c108830470701c89d034075ac80600013c118230000e8118230001110c8230000e81082100010c1d98f0420011f06a0420d8258330460a41601405c05000011, 0x14a01c030150371f6d7d919bc02c0700f0272340580001a03c0780005009c8180f001248f580e0000e80580b0000ec7900b0000180a82400aa540380000c1b4f201600c00003b0802a0194a0220321a83582535ac241ea8e, 0x2ea03c0003a0280500004c2b60500023f04c1041684801e000038065520555d28e01c19c2000c61014eb28749253b6b556b47ea76b6487ada0380000702aa38032a9498ab9272550552c4072924a0038000084f80380006d, 0x4020600000e02a01d420130a73b54302a016294820060441282f8160725089601802c0001d0180300003711a0300002786102c0580003a02c058000581260580000702a0394200602614e484ed528aa51f00f09417c0a04d, 0x5a4c80c8310720cc9601b23c07cae8217b602c0000d042084000320e40840000d03e07c0002800671c0f80001a06c0d80005006c0d800144ea80d8000a64d4a5819032000068190320002902803e0640000d03006000027, 0x610af15e82502d594d64a69ca4b0ac0175a507928056510024048000b80240480001a024048000130500480001a0580b00004eafc0b00001a2d40780000674c0700000e0180a8222082940580e50804c29ced92003c0b018, 0x1a09c1380004e0e01380000caa42082647e02c0381551d3b94e81803206c118000fa06c0d800092f400d8000ba7280c8000840600c00001a3100c00007201805c8a00eaa40ac9701ca39202a70673b81507c53a03c3391c, 0x8208d5d013578af41281604e6b01013761e048b442505087879bfd0420002e92203e0000300b91401d548150440e404841046ae80982504e6b01414225847c0f95d042f6c0480001a0a0140000500a414000144eb014800, 0x5e034068000b91b00680001601a4500702a0864ba8e9dc0395387c01e19c8e025358c22b281657a0600481f0b6088101370245a00682843c3cc7fbfd0120000682301a00015c4c0460000480702a07c0300b914aa411026, 0xe80780f000160a680f0000440800d00001c0a8090be1280300b914a50d600a04a04e4680a00001805c8a00eaa40a82192e0394724054f3b81507c53a03c3391c610af012816aca6b2728174a0a200487f03403404800, 0x2e05c0006e58205c0000b00e05433cb2498058002a40c803c000065520680486902a01c2500b0440343f80f10e0400901602e8780680007405c0b8000b0ac40b8000740580b0000b000c43016000044ac812000044b0010, 0x1e0580b81a1802080e81c01e0002481c0380000e3650380000500d02a01c0484a00c0880b81a6640680003a034068000030b02140d0000066800b80000c02e4500702b25d47016238af00700a0120e43a8172840580003a, 0x440186e03c0400000900caa40784e014034038150be128110161e602c0908b664b1da880b0000280681500e0242500b00c0880b8c066408045810016000089e802c0000500d02a01c0484a0160195482292ea3a7729d, 0xe42009000018038090100f51faa147d1ee3e077010000040112748d1500080000451a009000018038070000209d0070000541100655201c0484a0be0280680f09c02c0d03928404896087020d45638060000e808010, 0x5281f2590304996980600db0eb6ec5004b1a03d540773dd378020008f12f91a80f0000116d004000012c58040000340780d000046c200f00003406800023608068000480154a8050000452c00b0000180500a0000445080a, 0x745b00680001000c0480000c01c0548a01647154c9500603401009b226866f4b545e9115700300000a5f80200004d472ba01a00001c8200600004004018000048040440100000601401e4500b23925c0480e00aa9d47240, 0x10018058060000200548a0100000200c00a8bc02000010aa4028000081f002000012a9c020000100300480302800c0000300800c0000601401c01aa70f92280591c5521391f22f96a0367716e0040142fa940945d401800, 0x20080080000a0040228e00200001801002000028070086840300000a02a7700500000c020060100154e81803206c028000180140184100a00006005006098040000180151f8060000100300a96a0100000601047003000, 0x6]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 946323 850592 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2539 96 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 850592 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
