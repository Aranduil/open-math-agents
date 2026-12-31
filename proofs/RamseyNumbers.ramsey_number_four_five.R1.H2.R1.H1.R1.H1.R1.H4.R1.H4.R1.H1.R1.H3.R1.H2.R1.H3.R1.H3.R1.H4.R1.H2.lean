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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 480904) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1685152) = true := by decide
private def ptags_0 : List Nat := [0x1c00f18b0007a063000790630002f063, 0x4de7100051c710005da7100c01728b, 0x564710005e271000520710004e0710, 0x568710005a671000526710005e4710, 0x4d4810005ec710005ea710005a8710, 0x5e2810005a2810005e0810004e0810, 0x5a681000526810005e481000564810, 0x5ec810005ea810005a881000568810, 0x564910005e2910004e0910004d4910, 0x568910005a691000526910005e4910, 0x4d6a10005ec910005ea910005a8910, 0x526b10004dab1000526a10004d8a10, 0x564d10005e0d1000526c10004dec10, 0x4e0e10005dee1000568d1000526d10, 0x568e1000526e1000564e1000520e10, 0x527010005eaf1000526f10005eae10, 0x454618005a9310005eb21000569010, 0x51a6180049661800456618004d4618, 0x5a2618004606180045e6180045c618, 0x526618005e461800564618005e2618, 0x5ea618005a861800568618005a6618, 0x4de818004d481800494818005ec618, 0x5e2818005a2818004e0818004a0818, 0x568818005a681800526818005e4818, 0x454918005ec818005ea818005a8818, 0x4da91800458918004d691800456918, 0x5a2918004609180045e9180045c918, 0x5a6918005e491800564918005e2918, 0x5ec918005ea918005a891800568918, 0x458a18004d6a1800496a1800456a18, 0x4dab1800568a1800526a1800564a18, 0x526b1800564b180049cb180045cb18, 0x460c18004dec180045ec1800568b18, 0x5eac1800568c1800526c1800564c18, 0x460d18004ded180049ed180045ed18, 0x568d1800526d1800564d1800520d18, 0x520e18004a0e1800460e180045ee18, 0x564f1800568e1800526e1800564e18, 0x5270180056501800568f1800526f18, 0x5a9318005eb218005ed11800569018, 0x59a5200055a5200055852000494520, 0x5a25200059e5200055c5200045c520, 0x526520005e452000564520005e2520, 0x5ea520005a852000568520005a6520, 0x51a720004587200045672000454720, 0x5e2720005a2720004607200045c720, 0x5a672000526720005e472000564720, 0x4d69200045692000454920005a8720, 0x5e2920005a2920004609200045c920, 0x5a692000526920005e492000564920, 0x496a20005ea920005a892000568920, 0x558a2000458a2000556a20004d6a20, 0x5a6b20005a6a2000526a20005a2a20, 0x460d20005e2c2000460c200049ec20, 0x5a2e20005a6d2000564d20005a2d20, 0x5a2f2000568e20005a6e2000564e20, 0x5eb220005ed120005a3020005a6f20, 0x5e2628005a262800494628005a9320, 0x5a662800526628005e462800564628, 0x5ec628005ea628005a862800568628, 0x5a28280059e8280049c82800494828, 0x5a682800526828005e4828005e2828, 0x5ec828005ea828005a882800568828, 0x568a2800526a2800564a2800496a28, 0x564b280049cb280055ab280049ab28, 0x568c2800564c2800560c280055ec28, 0x5a0d280055ed280049ed28005a8c28, 0x4a0e280059ee28005a8d2800564d28, 0x526f2800564f28005a8e2800564e28, 0x5ed128005a902800565028005a8f28, 0x55473000454730005a9328005eb228, 0x45e7300045c7300045873000496730, 0x564730005e2730005a273000460730, 0x5a8730005a673000526730005e4730, 0x5a2a3000496a30005ec730005ea730, 0x5e2c30005a6b300049ab30005a6a30, 0x5a2e3000460e30005a6d30005a2d30, 0x5a3030005a6f30005a2f30005e2e30, 0x456a38005a9330005eb230005ed130, 0x5e2a3800498a3800458a38005d6a38, 0x460c38005eab38005e2b38005e4a38, 0x5ded380051ed380045ed3800520c38, 0x5e4d3800564d38005e2d3800460d38, 0x564e38005e2e3800460e380051ee38, 0x5e3038005e4f38005e2f38005e4e38, 0x5e4a40005a9338005eb238005ed138, 0x564d40005ecb40005e4b40005a6a40, 0x564e40005ecd40005a6d40005e4d40, 0x5ecf40005a6f40005e4f40005e4e40, 0x5a9340005eb240005ed140005e5040, 0x5e2a4800458a48004d6a4800456a48, 0x5e2d48005e2c4800460c48005e4a48, 0x5e2e48004e0e480045ee48005e4d48, 0x5ed148005e3048005e4f48005e2f48, 0x5e2b50005a2b50005a9348005eb248, 0x5a6b5000526b50005e4b5000564b50, 0x5ecb50005eab50005a8b5000568b50, 0x5e4c5000564c50005e2c50005a2c50, 0x5a8c5000568c50005a6c5000526c50, 0x5eb250005ed150005ecc50005eac50, 0x564d58005e2d58005a2d58005a9350, 0x568d58005a6d5800526d58005e4d58, 0x5a2e58005ecd58005ead58005a8d58, 0x526e58005e4e5800564e58005e2e58, 0x5eae58005a8e5800568e58005a6e58, 0x5a9358005eb258005ed158005ece58, 0x5e4f6000564f60005e2f60005a2f60, 0x5a8f6000568f60005a6f6000526f60, 0x5e3060005a3060005ecf60005eaf60, 0x5a706000527060005e506000565060, 0x5ed160005eb060005a906000569060, 0x5e2f68005a2f68005a9360005eb260, 0x5a6f6800526f68005e4f6800564f68, 0x5ecf68005eaf68005a8f6800568f68, 0x5e506800565068005e3068005a3068, 0x5a906800569068005a706800527068, 0x5eb268005ed168005ed068005eb068, 0x564f70005e2f70005a2f70005a9368, 0x568f70005a6f7000526f70005e4f70, 0x5a3070005ecf70005eaf70005a8f70, 0x527070005e507000565070005e3070, 0x5ed070005a907000569070005a7070, 0x5ed178005a9370005eb270005ed170, 0x5eb280005ed180005a9378005eb278, 0x99062010910620108906201005a9380, 0x89462010b9062010b1062010a106201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0xb5462010bcc62010b4862010ac46201, 0xb1882010a9882010a18820109188201, 0xbd082010bcc82010b4882010b988201, 0xa44a20109c4a2010944a2010b548201, 0xbd0a2010bcca2010b48a2010ac4a201, 0xa44c20109c4c2010944c2010b54a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xace22010a4a220109ca22010b54c201, 0xbd083010bcc83010b4883010a488301, 0xb1ca3010a1ca301099ca3010b548301, 0xbd0a3010bcca3010b48a3010b9ca301, 0xa44e30109c4e3010944e3010b54a301, 0xbd0e3010bcce3010b48e3010ac4e301, 0xace23010a4a230109ca23010b54e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb54c4010bd0c4010bccc4010b48c401, 0xb5504010bd104010bcd04010b490401, 0xa24e50109a4e5010924e50108a4e501, 0xb48e5010ba4e5010b24e5010aa4e501, 0x9c525010b54e5010bd0e5010bcce501, 0xbcd25010b4925010ac525010a452501, 0xa4a250109ca25010b5525010bd12501, 0x9a506010925060108a506010ace2501, 0xba506010b2506010aa506010a250601, 0xb4906010ac506010a45060109450601, 0x94526010b5506010bd106010bcd0601, 0xb4926010ac526010a45260109c52601, 0x9ca26010b5526010bd126010bcd2601, 0x925070108a507010ace26010a4a2601, 0xb2507010aa507010a25070109a50701, 0xac507010a450701094507010ba50701, 0xbd107010bcd07010acd07010b490701, 0xb4927010a45270109c527010b550701, 0x9ca27010b5527010bd127010bcd2701, 0xa452801094528010ace27010a4a2701, 0xbcd28010b4928010a4928010ac52801, 0xa4a280109ca28010b5528010bd12801, 0xace29010a4a290109ca29010ace2801, 0x6a8a31106b083110728831106a88311, 0xb4143110b3d43110b3943110b354311, 0xb3583110b4163110b3d63110b316311, 0x9414411083d44110b41e3110b398311, 0x8b1651108bd451108b545110bb9a411, 0xb4146110b3546110bb9a51108b58511, 0xbb944190b3944190bb544190b3d6611, 0xbc164190bb164190bc144190bbd4419, 0x6a8e5190bc1e4190bb984190b398419, 0x83ce51907ace51907a8e5190728e519, 0xbbd45190b3d45190bb945190bb54519, 0xbc165190bbd65190bb165190bc14519, 0xbc1e5190bb9a5190bb985190bb58519, 0xb4147190b3d47190b3947190b354719, 0xb3987190b3587190b4167190b316719, 0xbb546210b41e7190bb9a7190b39a719, 0xbc1e6210bc146210bbd46210bb94621, 0xabd48210a3d48210a3948210a354821, 0xab9a8210a4168210a3d68210ac14821, 0xa354729083d272907a927290bb9a821, 0x83d2831082928310a3d4729083d4729, 0xb3949310a3d68310a3d48310a354831, 0xbbd69310b3d69310b3169310bb94931, 0x829283906a928390b3989310b416931, 0xab948390ab548390a354839083d2839, 0xb3549390a4148390abd4839083d4839, 0xb3169390b4149390b3d49390b394939, 0xb3989390b3589390b4169390b3d6939, 0xa4169410abd49410a3949410ab54941, 0x521820004a182000421820003a182, 0x439820006a182000621820005a182, 0x541820004c1820005b98200053982, 0x659820006d1820006c98200064182, 0x6ca0200064202000542020004c202, 0x4b2820004328200065a020006d202, 0x6b282000632820005b28200053282, 0x4c2820005ba8200053a8200043a82, 0x6ca820005ca820006428200054282, 0x543020004c30200065a820006d282, 0x6d3020006cb020005cb0200064302, 0x4390a000543820004c38200065b02, 0x4c10a0005b90a0005390a0004b90a, 0x6c90a0005c90a0006410a0005410a, 0x4328a0003b28a0006590a0006d10a, 0x6328a0005b28a0005328a0004b28a, 0x53a8a0004ba8a00043a8a0006b28a, 0x5ca8a0006428a0005428a0005ba8a, 0x53b0a00065a8a0006d28a0006ca8a, 0x6d30a0006cb0a0006430a0004c30a, 0x5cb8a0005438a0004c38a00065b0a, 0x521920004a192000421920003a192, 0x439920006a192000621920005a192, 0x4c1920005b992000539920004b992, 0x6d1920006c9920006419200054192, 0x64212000542120004c21200065992, 0x65a120006d2120006ca120005ca12, 0x43a1a0005cb92000543920004c392, 0x4c21a0005ba1a00053a1a0004ba1a, 0x6d21a0006ca1a0005ca1a0006421a, 0x5cb9a0005439a0004c39a00065a1a, 0x5bb2a00043b2a0005cba20004c3a2, 0x5cb2a0006432a0005432a0004c32a, 0x4c3aa00065b2a0006d32a0006cb2a, 0x543b20004c3b20005cbaa000543aa, 0x240000000c000000040005cbb2, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0x13c000001240000011400000094, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x56c0000056400000554000001d4, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x7940000078400000774000005e4, 0x7e4000007cc000007bc000007ac, 0x8340000082c0000080c000007f4, 0x8dc000008bc000008ac00000894, 0x9940000091400000904000008f4, 0x9e4000009cc000009b4000009a4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xbc400000bb400000aec00000adc, 0xce400000cdc00000cd400000bcc, 0xdd400000d0c00000cfc00000cf4, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf3400000f1c00000f0c00000ef4, 0xf9c00000f8400000f6400000f4c, 0x100400000ffc00000ff400000fa4, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x1124000011140000110c00001104, 0x11540000113c000011340000112c, 0x1194000011840000116c00001164, 0x1344000013340000132c00001324, 0x136c00001364000013540000134c, 0x13b4000013a40000139400001374, 0x143c000013e4000013d4000013bc, 0x14640000145c0000145400001444, 0x14b40000149c000014840000146c, 0x155c000015540000154c000014c4, 0x167c00001674000016640000165c, 0x169c000016940000168c00001684, 0x16c4000016bc000016ac000016a4, 0x16e4000016dc000016d4000016cc, 0x172c0000171c00001704000016ec, 0x177c000017740000176c00001764, 0x179c000017940000178c00001784, 0x17ac000017a4]
private def c_0_0 : List Nat := [0x50287c0802850d14c003c141d1480001a1ec83a180007347ca1380074ced80c05c1ea7f5db00086105612c2784a0021842484d0c00041585f0bc0035e6be6a228800812d86280007fd0722780068f0720ac1683106a0dc1c, 0x1d315c002444142aa2b00002407d40c550005993c24b1ea7e1cd05c3ef0c13ec531861b11da413ec8a0784541f6a05220b98a60012ca111d810936a1e04f150001f8734edddc3b977492dddbbd77cf02291194a48440f842, 0x78813900c5b0000340d27d8b4000b32783f0eddcd05c770ee4fbbba8aa845104572ce9f406a0e43e10e2c3bb1861b0fb4590008590c8e98b00022aa204227e1cd3b7770ee5dd2785025593e81a41c87c21c56186eed0b219, 0x75059e2b0a81868a1d83ac754ea5d384c4ce86874ba80008810f8438b109d3c45c15030d143b0758ea9d4ba70989910e8e9750001d3ba874e001d5bae758eb00024141a2aa2e00044087c21c273f28485423b1cef0d0b219, 0x8b859c94a812520013e9670ba99d190558b80022c15624aa05389672769922d8004e49c09d45800048dd5bae000f1a13bc52cd1551045a43e10e2dba83f68545423b1cef0d0b219788138ff3a8000882139664f087e2c043, 0x7711713ec5d76e7f5d41290001711705d8ba000ab0ba502904b3c5c00059a138e34769e07a9f876eee1dcbba8a695d2c4522348a03604c77af01df45b0003d855a418a6002139668a7165d41f7412171d3ba9754eba2da7d, 0x776ef5df3c08a446508a52055170001664f04a4bc4271c716d1dc5c4521703a1f83ec8a0158e78ba9a50b8278b60009d8ec43084c21c5d00116e138e32cc9e09497817117122a7d751174fec5c00109cb31291c716d258b8, 0x1504a40045e8b64a6139664f1165d40a83ee8a03a3a80004a4b32782f116e2e23b8bd165d41f74121d09cc583ec8a22ec5e0005991dc5b2529e11485c0e87e0fb22805639e2ea098b1178004271ea7e1dba450b8ee4fbbba, 0x1eaf14fea292aa04def3a874eea5d53ab8b255d4495601a8c4ff21609c8653901f24e99dd4000514a20ab45900109defbc4786ea0618a84be7f0263a80008ecfb04c750000b327884e4a4bc45b8b9179d42290b81d0fc228, 0x2ae49d1a2724e085e2c00f3ec14d0c3c68b61b06245e3ee492182742f2a480f8fb42214c001f884e1b06245e3ef1780043051e9062f01f1f68462f0004ee91062c5e0009a5350268b60014326d04cf18003b625309cb33c6, 0x84e5e0621f7860a3cbca9203e3ed088fb0002c0b38fb4e8a3d2ca113ef14d2c20e2340912b0b000007c7da114e800122292160905478c5160002180f63ee95d2c20e16046908a530482c00042776eee05ba3b244555149f8, 0x2aa7d925874160001db12984e599d43b77702dddc955476ee9149220a62c07dbbd77cf02290f623314d20a528b87dd42a742f49114b8c50a600213bb77702dcaaa2916014d1d9223f03ed4286c2f47d9431280228607d800, 0xb87e1d3ba97543d4949664762c0bc24b2aa4aa2cbab2ae49d44a304e49b4ab17a4629b8290b00005991dbb684e14c2e1f874eea5d50f5252ec1d60b016000058269530a589397950492caa8b00005e93513b25085d41827, 0x18a08004273f0e9dd4baa1c62a05bbab4e849c9da82514a2138a183f849021a1943c0314180024e14517a820009c93845847c2f1452882489d0003b684e14c2e1f874eea5d512916030c5bbb0756eb5d78b0000eda13853, 0x49c46876a2d2500002e86f51ea140023846c27d3800050709cfc3a7752ea9d5a824e49c10ba852ae03d44a303ec4905023146c27c92000514a209228500109cfc3a7752ea9d5a8324e4ed4128a5109c50c1f624810d0ca1e, 0x1ea001d31f83e42a05ba28160001d63ad75e188003b0762ecc2e0002cced8948530b87e07a8b04bea0c9215524492d3828546e280fb22225049d268ec4549383107352414c0022545a2a9270004e485c0784349a86094052, 0x430598948112aa8ed4001e0b800119235018598000a03ece987aa7242e14821a181ea000283a64309c4501f83ec10d100f50844a5141188ba3d40005074c49d411552449fd0c05e022a00948004760793325d2740a438a6f, 0x752ea829bab758ec1332282445551da795045e062220478108fb84f0de9b13300001e9fc0e2820003d073a3b4cc0010f21f086934003a63e47e1d3ba975414d1b1fe140ed42e3ac0c42c0fb2221ea805128421c88262c050, 0x4508d47a1184769e013c5d0560492582b000e98f92178b009d1e2604d2310138002505562ca312ae559449280007d9d31f83e44a50bc584789945481c2508ec9400074c14094a184760440f280252001d31f649a7c8fc3a7, 0x3e47e1d3ba9754eac9423c2463a114929000e98fc1f21522e114928000e98fc1f23ee7f4548f5000171d31f83e47d926a660568e0ffa70086860292190847dcfe8a9056001d31f649a14c158f5056000fb3a63f014d00928, 0x5129c893a8624a2e91e2720009e5401780c29e1430001409c0948f5470e98fc12847916134a1908487d0b24d410829428ea2308494280027610850229456554090ec424929278721549751d01d50a0009d0524e29a4003a6, 0x3e438d1e1f81502811c2704463d4948e58b09a521a190c2180212674bc87d4193b050929350c30c20002e3a63e47e1d3ba975414c158a04707fd380f5252a143122f7609c8212190a41393882b00087d0b24d01c1390420a, 0x4508bc003a6056800fc0531e87f00881e460a00aaa2f000e98fc1f23ec7f05405c000e98f91f874eea5d50530b80ac718a8478184582283f8eac31274506ec061a5f0267dd3804f0a09c41580049a04c2128244004c003a6, 0x4e00117a3874c0ad002373f07c829827506490fb2662aa10c08a8042e89c9d9274e29fc278f747884c54827000e98fc1f24509e08c0a81ce7d813c5d04e001d31f23f0e9dd4baa47697c580c30c4ec11c00074c7e07a22f, 0x1ea4911c23b0aa1450d924000e992682b40010d100421ea7fc139f80a63d02f81e45e92808a305005551c0000e01d14822f000108218e347882c2a8e54860792f870186a614b024248001d302b400171268434401087a827, 0x568dc4fa014e009cf91f874eea5d505347697c718701868f14c29676013c123ac42c8e00027004ee9815a0046e7c8fc3a7752ea8298550a28f1300c40deec14ba967580990ba1700009dd302b4007c829a4d0867fd10042, 0x5228045b81203aa043800074c800fc1f21c62a4942084528c028c593fe0391800042ee98f91f874eea5d5053478980621287601891780024809dd31f83e414d382174708207a05f1c68bd2124a16e2f22ca7f42e0010bba6, 0x44e2b1159181d484813800466898951251d82b12622c1d47c80005342e4a517c5824809c380514101c00005342e4a47a82774c0ad002373e47e1d3ba975438d1e2248b039428a420be97c380c3194a614b3b02f21b831279, 0x7e60ad148a976eee5dd3bb77ae7ddf3a1780e8e293a42322ad293a52f27cdfa02b000e68623ec1c6278fb24d7e831837a2205600029ba63f00ad0002724885c7a92945f161182240e07fd118e54104ed3893a432108f900e, 0x780f2e290ea42cf30f98007d8fb5f739a09aeec91a291d0edddd3b93e400015827734e6dce39d1d04900002773414de13d47d81c091a791560006206d0467dc3800004ee69cdb9c0a68f1300c47d8fb5f73ef170fc1f8bf2, 0x1ca06d2181800009dcd05308682071a231ca90c0da5c19097c2d8fa3f8060002033fef51f602301602c0000b0309e405800440879018423fe000158ab04ee69cdb9c7da7c9f73c373af11dbbc5772f1ddd3c877af25df3ca, 0x2f48bc0002773414c0c217478981328c47d8fb5f70b850006d0da2043c1080c0008b04e50b80004ee68298180468f1302651c63111da087d807126a204361080c0008b01341180004ee682980b086061042481c609911a5c, 0x13c1352fa2873a30c5ba4546800113a304768200f0433e87e8560eb4728c0002270a64ed179f60867d0fd0ec1588a11c9271ee9fcaac5946000113827734e6dce05b13c1311a3c273aedddc0b82aa89111a781581b12826a, 0x4b28ad2ba431f213d1d2211543c00002773438c29a34470909119f413c06cfe24315e8d00005304ee6871a3c736e7072a43448278269fc73a2b47d25f1863212823800014c13b9a1c68f1cdb9c0867d0fd0e515a90d1201e, 0x9a8ed04017086935102030843c0000f044e09dcd053478981328c47d8fb5f70b85003dc0d9fa45e00013b9a0a638d1a23c2731611080044e09dcd39b73814d180e34788d09d93945e9c5e139d274edddc0b74503c0760af, 0x4107d93fa210b63c0000181e009dcd053478980718c47d8fb5f73ef170fc1403f17e4fcd018430367d93f85b4428211780027613093a6a4f01c910800734311f60e33fe8784f3f40de3191120300009d138f04428be2c217, 0x4b08f5272300008bc0c12a4427d9140431d87e87600004e16c3627844200117827734e6dce0531c63c062279170f51dc28976e4945d39d47a4e47800004ee68718181e014df63ed7dcfbc5c3f04f2a01f8bf27e680c2181b, 0x4909d92182615ea412c0f84b29508ca480003e8b4248520099240003e87e856a4500010c0f1f44863951a0000a69e47822f04ee69cdb9c1d88ed0405b03c10c0ba764867d0fd1ff4400a4140ac18e13537a9073a1509d0f8, 0x1d89314007000009d1806d01610c782233eee683817845e060298e54869312f85b3f83d056a594ae8ac8ca500004ec9ca712748640e82a4bc9300022f04ee6829a7946030d2425f4f04a9180001e009c2985b4687f07a245, 0x4903952fa4319006d4825000009df63ed7dce69cdb9c786e75e23c578ef21e4bca7968c09d2167988c0003ec4329ac1417952e8c0003ec2764e538a6a274865358281d80007822f03009dcd0534601b43800b3ee10d28208, 0x4903292f8180008211d8433e87e8638f85209940001845e1c07625c4108ec0f25c00009c383ec7dafb829a2f3e48c13c9554a0279140181d83c1242454be06d212901909700022f0e009cf92300303b07805301688c21a08, 0x4861505da404ea9f8550c703292548a8e2f22ec0001804ee69cdb9c0a638d1e24317a395212233e82782680e450e75130af1f097c618ca4a21c0000270a6061178f00e0fb1f6bee1d87c9182792aa9404f2284b89d921a65, 0x15a31c0002773405c380e303014c2da342d07f12124515a039130bb0008211d81e0e00000c02773414c3820847610c0ba4d02216cfa1fa3fe8811411a0203d07c25846aedc4fbb84442ec5c2791881cd28a8705205c0023c, 0x4ee69cdb9c0a638d1e0c742e4e4763c273a30ddba4a7702dc5d80003009dcd05302e1c0718bb4be30df63ed7dc2dc638f04502780b8000a609dcd0170e038d1e0bb4be30cf923001688c0d8c85203c00024503603921226, 0x7e680c2180e3ec8cc4f0f000006013b9a0a62ed1e260188fb1f6bee7de2e1f83f17e4fcd0181b01c9fc5d80017605c0c02742e4e47613b7849c49d21903a04063a215027d80f0bb00085c089272547d91989e18e0000b818, 0xa60600b8bb1e08f10b9391d84ede139d4e2975db93a7708640802824e2dc6381700009dcd22150e30c149f624e0000b827734e6dce0531e09813c939170f09cebb876e3c00002773438c0c0c47d8fb5f73ef170fc1f8bf2, 0x2603d411f78b22e00580004ee68298f476e841dc0fa246a007600001605c13a0847616c63a281e88408d2594ae8ac8c8c700009dcd0532ae04d414593ee2e0638001c6395118bb00085c9c93b7848600c00004ee69cdb9c, 0x2ac0581743e09dcd04d18e48ddc45976e498742893fa0346380004e7c8268ab01605c0c39a0a69e5198c42f04985da5f1d816d141fc02631c001f74121345d80002e8180c02773414d0c04d0162ed0423b18e16c76228, 0x73414d3ca291885e0740bb42010812a1123295d2991a18e0005580b02e87c0c027734e6dce05318ee75dba107703ad132594ae498769194328ac2109e1d89e54006d1f29ad1d0cb15c830058002aa2e11420c15e2b9200ec, 0x7da87df73ef170fc1f8bf27e6fd0bc82518c870118a945227837a22016001f63b7420949dc8ed7749addd82300005c13b9a15687c05c580467c863923770f55dbbd61d0f5cfebd801af65eebda7b8f6c0580004e7c855a1f, 0x4ee6829c5802e95d2c0eb2349c49d2190841c0aaa791881b4fb817000885140700000ae2c1f315602c13b9a0a6464752594229c475850276841138104920901426c1865e03829102e00013b9a0a605c05a3c4c038c623ec, 0x9e8086380002e0ac138534f28a51806d1760000b82b04e13491a290e0000158ab04ee68923b777005d0724d1d48590d13902e000f982b15609dcd05376eee5dd017246ef13cbbe188efc5dc52084465088170007cc158ab, 0x24a9e4368734d631c0002b0e11600b8ab01609dcd05343e9350b13a4322ecaa8b824a31cfe8121e016c502210a28ed3c2674488c00e8ca52216c001f64048d4780c34d60a0372971e000143a840dc3c00002b1569341389e, 0xe02b938827734e6dce39d02e14d3ca291761b5340232f208c00027734e6dce07073a16c15c5802e2ac0593a432108638b72aa2ed0a21803014075a403ea964570ae0000ac0b85b0e02ac9d2190847f42782713c14d19166, 0x2e09d28a550da31c000232aa8a05d8277342e0158708b02b93893b016141cdb9c73a2ac298eb41e10cfb23815e9092181b0a60001182b0e11605727127609dcd39b738e742d81715684075a591da864211fd1d82785d800, 0x562ac05827734e6dce0708b016dce8ae4e2140119fd4581090ca111da02c000bb0e00ac5582713c08d102190861510202300009dcd39b7381c1ce89e0a631c0582b8b02b93885044e2ec119550208d4141270a89ac11800, 0x7380ac55817016ee1dbb9d09a8a62c82343e14d0f00e24aa240580005609dcd39b7382ac05bb876ee749ca4d43414c000277340ac5580b7bcf7dcdb9c770eddcebd57acf5dec3d97b4f6dee01709a7f51480d7ba08c00017, 0x16a5149a574b03dc5700002e02d0fa1e526a500d8ab00008c1585b02e02df13e1736f95f3be0738f79cf3a27401c00001784e16c0002b7ce14c00017016f9815800046f941380001605df202300002df181700009dcd39b, 0x4f8a053b95516e0441224b3eca3c3a0eb00016c0b80b156a51498c71521c13805e4008dc0da20084824278e84c231c0000b0460ac0b85b526a50b40ab3f02b9f2be7232135088bb08482471c5318e0002da3c4c03105d800, 0x9e1550d0eb00008c1585b15631c75be57cefa02686d1d82ed258f0170555048f418e0000581a8b4a4d4a1681e80002d817770faddb8f0000fa9f48ec00005c0585b18ea4d4a1681569c02f2000368802101d4263dd13810, 0x16c0b80b18e7e1380c62302a47585d13e8f100a2d1d03bc0ca631d60000b85b3f02a48c2374543d91e0e81d5161388501d60000b85b18e8790fa4d3fc1702e8eb1768f0718f94c0828630c6000a5d4b0261f20000ba4d, 0x24c0001580b7ce9689492400016ddc0fa00005ddb8f9000278368ef0003ac2686d00008c1585b02e31df2be77d02782686d1d82ed258f00ba2e10481a49a808268000460ac638eb7caf9c3804d1761747b2574b08a88d0eb, 0x79af39e7bd07a2f487a8c447849893a4d0b882028851000144308e54481440023c48488c2f85147697cab85100016c0592a1864a52d1570000adf386c2540010b8510a20000b8427a68649d12700005c05c580304ed26262, 0x2ae928f90c351a55c000170b602d26a1f494848618e9518854141f200002c2d81715659d4a8a82af15cab8000b605c540f841c9647495700005d26a121d28552781224c0000ba1f43d1654480e0c20000585b02e7e092129, 0x4605c5c1551569349d12647859cab8e952a7d90420e3f239c8c04e7ca18d00c551d20000582302e499269574107d85596752a3d8748638ab15cfd8e709cf94ff0e90003e03185f45618c000170b602d0fa1e15659d4a81b, 0x4aa950131f200016c540e741055c0000b02e98d0c81f03e0012ea3f192498000170b69350721248c2a062a0a18a0000b80b2aa9350f9234c71609321903a8213113b03a0000582302e16df29f84b430d250a824c0002d80b, 0x42a93c091f200002c0b82b0b61845c01d4782acb3a3a4bc3147b21f43ca540d92603e555269573f115df38633ec808640c343aa100906e46a3200005b4784ed1f1f218632136a962f23200001743e879252841f83b87c179, 0x43a9bc1527903a4943080001605c921f82523d5e6bce79ef41e8bd20a29813c92742c0749285100005c2d80b1569350fa1e0c25545c0e903a8f0b3a3a4bca540d8c5190928fe12a3fc174f90aa41430d460ca0e48900e800, 0x7d03d4068000b604caa8b81e87dc288000b60ac119240a2f95f40ec1763c091a7918804cfb81300008c0b9240a2f945d8610844e4bc0254be9b09d21d0269294200d4523a88c2574b04680980002e16d269394348209d0c3, 0xbe88d158c84140140280041a8e8092770509752a8ed190000118177ca07d0b1fe09c3a40ea312ac3140001701a04c7b06149a839091180c20002d81701a04c0d0513eeee054bb70c20000585b0562ac28a731e09e87600d, 0x1900002d92a1867d86280002e04c309fd01a06862a1f43c59cff0051900140000b02ea540da8d5180a01320152c1b86400002e02c2d9fd0267e1d3ba9754eac941551e88790fa4d156170ab9f22ce929092951865e00dc56, 0x18a3ed3c0ed00016c099fd452320100b8140329042234562b45680002e08c1585b3f87e1dbbe57ce314263b84948205b8ca00002c2d82b02e7f409a2901a069268057ce315f40ec1e05552516752a9e0319f6170891160af, 0x7f82ec000270a61c07786c0983e52f8fa15a3d00000b15a3b549a942d02b40002305616c0b8ab0260687b0f53eef05f2be77d02a5df8ec76e3c1dcbbe774ef07680002e04d268ab1da3d9090ab0000ac0b8131f8460fc3e7, 0x1401551ba9513e0650085f00016c058550be97d1d8c30e89693c91a0aa0000b85b05602c91bae4e6ee0783b71d8ea9f43a974e4680005b01605c631f874eea5d50bb4c0fd52d2737eceb1fbbb27f0ed1fcbb57f41bdfdbfd, 0x2609c7a80503e8a4558ed0841d09192424a49c2701b46e4a49200002e4a0948004308642912800005d0092700005d1012500002d3092400002d4a12300002d4987400017c63a700ba2811b85f00002c0b81317631d380c6, 0x16dd48f600005dd38ea00005cfc0e800004c0f8e84524680f80005616c0b80b2723a0fc3b77ceee1dcbba778ef9dfc521ec3a949a944c85a07400004602c0b8134b4f35f2bce3f03d5e781f7a04e9e8a167a6f480f800, 0x86109101f400004c298702ae8a13c1f23e68ecab8000b630cf980005608c2d81776eee0fc3e5244f9ddcbba778ef9dfc5203e04d3c0c51865e12685145246629c543ee7c8000171f655c0000b526a50b412a00016dd5129, 0x46c7e92527d5021c812a3a4bc2e43724109c7cc12800016a2c270000a41393725b04a0940000f2447e9041fa00016c5b9fa0003b4951230e82ac309571d03d42e1180847d1141253ea03c2f2333f20000ba003ea0000ba4d, 0x3438d1ba95444178722254749102901c4389892ea207560a05c28d4963103a00018c31c5da090341c8000f409c1380005f04a1380012403e3a0750f500a3d9149291563b4fc9187561083a1232544949381b3ea1802f233, 0x4e648873a282300002d80b18c31d0b8bb2ce0694aa0943638c6201c488a34658f500002c0b9f8234969e6bce79ef41e8bd27a64e931a190323d00000b52a2e40001701616c2f85c18c9c0758c73f0e9dd4baa1761c82e967, 0x18c31c0c8b908417c3a0f41d692c7385c1d03d51d81c1f084c7a8000b62a07a80002e16c7584d3f0e9dd4baa18c170638f52764606212375639c7380024439d140e700005c05a714307d021a094404e80ca6324600005a5a, 0x138740ea1ec4a4129271ea318638190e84e8279f33e8eac5813a0008a91124e3e800005a633e6000270251d631c630741e892c740ea1ec4a48c178758494bd000016968928000165e1d93b476a1bd4ba962f4460000ef, 0x4324e80000b0a898d2f11a0e692c8d00009c090380ef1f204c921571f47f5149550408d502012048000128532483b4fc92a0d81312f9240001381292718e3ac630740323d47a24b1ce5e89d26c0481bd3b9f40182c117024, 0x3f87f80d1ff0007cc099fe0007ec951fc0007ccbd04e2ae7ec001f93e67f4fd0003e6490fc8002f43bcf98000481381297a0003a0750251ec31c758c60e84a47a05423492c0c8e72741cdd611804a0002a0734de1cc00017, 0x41a9651080042a860fd8f84360010b0b9430000fe1fe2ce8580021209c8a10a80041e840aaa120007e4f9a29420001078fa41e001068f941e000bd07041a000fc9f3190828001ff09c80d012060007e8fd9fe04080c001fa, 0x3a86508688e67e21d649076e8de4df2310008998738188a65d17b868508c1188003ac6fdc0a30000c9da618045e0011635e6c06518744588c8b4004486bc8b0004098170360737c44c000ffa0d41c8900001741c8380021b, 0x85f09518a3233ed351c1d78508c4004504650560bc19468d34eb9d969ce55ca42084308a11b8770c70d1c00089e8ca0fb4d3af06a0dc1e83a8d00044f3c28c800206414090fc9f344289217c2582a898f4a2d350d7d9f231, 0x7fd0020124f0007bcf8b9849c00201b23498000c7a456766452480088ac652334d398cd5999ef3e2e612400088a7099732c3d87b9caa460011159d245000e21c31d44840012042869a7012080081272a27a4000105628c50, 0x30a6b92ba5b00111623a453dcd31289a84a6d7db344930a9612c0004aeda8d6a5800112dbca570006852918048ac80c7a530007a51338a3d4948003276985ed2880088ad34cb356386cc19224939ac64e63357307bd28000, 0x614dc2574c200222a4966f11d22b4c4a26a129b5f6b8d9a249854aecf8dba600007b0f73954b600222a4849311d229cc498c8d999c2660939279ca4849412c356350d31ad4494b6d992e252640960001db342d312e000, 0x812d85ff3478790c61d43386e990002584c311524249650cdd301f16b8659c3c093810a227a6284b0bd318003c06cdb3262000c5e22a610011152424988e9152c32866e7099625b4c07c5ae1a86a712530b663ca94990258, 0x6cc9a8001c432ed31348003d8e59ca1ed4d00012c44549092623a454c699da625135094dafb668926152bb3e37c98c001ef89e99204a654cc7a0f83207327953380087ae19c3b9773073533000812d8586b6662461532800, 0x4a09a0efb204b8728004454909252c2674c698623a454cad9a279e130a7299041570e6592835f4d1125371ca0009a5373664ae615370004d2971353664dad30df415350cf937000624d9935a6d000614c52454d6000e21ae, 0x4b098587263394ca1341ec4b6765901db4dc9960ac3289e9ca1c43470f0d8e500083870ceaa6f82a989281db338d3139000458d40cb26f0007b8eda504dc001b331230a915951914a000131a584c3115242494ce72920387, 0x4929c800224442818121f93e702627a4039464e22a583a8655af9a84c6ca124b12638758f018369ccd5a8b5d13044c8b09b598960001c24d096d3180088ac65872496509a0f625b85076612b2085e9b92c00088b11d24249, 0x32690922c45632c39c3a4932cca19b9cd670d28e1b2c3b2c812c36630a6320ab3e4e6001299e5698960001ca48b1160499348113d2c272632925941c085109617a6230ad31b3253326002279956be6a1a63533c070989328, 0x3e6ca124c4f3ac781a8b356ba26089916136b313a80044c9d13a000816dfa069eb4e70453a00082103d3980032672922c454e6750caa74650924be31c65c9c9af98344cdfcd41d86ae9c800245384919a99a82f6d7d3a000, 0x11e9e93f00002e87d0f086064a913d0004367ccfca2b4f2000c9a4288a9c93cb1970e924cb32866e9a0e69ee6949c800272326908e524588a750caa63650924be312638d7cc19a832c9d0eb27569c9e400224442818121f9, 0x69894529b5f6cd124c2a5767c6f8c980088ac6524c4748aa08c2b66506cc12e252640a14002683d877d37320506000ff84e4f282a0ac2f67cd7e12c494ae6f93f3874ff0a141000812758dfb664fe0000ba1e43e0d4eaa4d, 0x3be9a0f63663dc614d94154dec6db818c4e4000c9c45492c4d192264ca78d29a523d0c8da61db3b2cc0e500048b114e5272326654e633349cd699aa852f664c0035a6be6a1428004e464d2144588e9158cb8749265933a85, 0x626c68e532866e9c9301f16706312925831800132b6689e988dc18c82aa19b833e32c630003796f66f543000327115249ca6509c989a45698945301a84a6d7d32b6634e75cc2b516a0cfd9f1af4c000222a49634c4e23a45, 0x49e7bcf0337812899b09866ce7a8ecb7f69a72ce0b266ae60d3000080701203272000949b3b1330c9620ac2f68f094f04286c2980002527fc728eb1e045ec9d22b2031e960004096c2c35ff1aa368619941ca00064e22a49, 0x382a2c0020a4f2a214504e40711623a454b87b92930f6cec4cc325882b0bd433504df094d71a80602021436a10c0c950a6f0007fd44a8a00005d0fa890007fd43a8800005d0f28700091622a6034279599b2481076d97272, 0x4de000eda5c4a28b0c980088a630c9b19318000c631232691622a6066ac9d37a68660a39b39e94a5025131a13d678cf537e69adfccf97c396d7dae9983260018918651c728eb28e0010be12a8b850dad8e18d51c001cb394, 0x6249bd4717c30c921b3a523d0795ada48000a39291e83cacdd4700088b11e24313640918f2b286b2731470006251162398c45905522b274dea0d981934a4c813780064ec4a22c473188b20aa452f8619243674a477cc9b55, 0x5d0fa1e05c0d44787a53a9200044548b11cc622c82a921249856cc99d28a8366064d2932031800222c473188b20aa45490615b32498909bd89b203cad659b9cc4ce99c002523d07959ba6f0011162398c45905522b19, 0x51c000c01a864ed40f72830010be12a41484751c39d53191420aa6f5068bcc01d66249bc003606aa660e1b56506000ea387484754c624838e7b1c9b2745e99d1624988c9bc001d139ece13380009c7fd01a0a4f2920c8a48, 0x3a8669213876c0d44cb1c56a0a380035e6c069d410008a10560bc198a28c5b39d44de69ccdb603186a117980624c64eb446834a092123100075217c2582a905213873aa63137a8e6c0d3ccc1c36a09bc001a8506d41cb1c5, 0x3e7141b39e932cdc1c390d11ca2d3537b6f221c83ac952400103024442890fc9f38a1055473673d28c5a636f70c4344728b3dc6b9caa90382d44ca33c10a41d64a91000d19bc1a45200020ab5f67cd40d3b3f6a26bd47800, 0x530661a7b59000e1cca1a4306d699118f674915a780070e6458ab1731ece8003286367318b80082acfdae9b5530000cf97e52ca5c0031f492a580035a4985f94880082aa0918b4c51ca3d48a9251c0010320a048885121f9, 0xa6df0003126cc629ac800462d322844f82aa39ff9ec3ad005acb5f67c69d9fb5d372d28d836638ce1cea1cb6cea451932851c0022844f51cffe00a31698758f6415504d65b39d4484e1ccb3590011420aa32650a454bb3c, 0x698e80f62d22422d96e2bb094e840005b16c2d80005b1c0e800017a04ee7c0020f420e75cf0000b62e1ce8003e607dce000406138fb1430008410b14327abf09e800514a213ca0a09c80c2009c546e6c0040e4e6e680017a, 0x32313dffc013d902a06415504d9db7a3229eca148a97492a60dab5f30e204cc1a464c0c1b831035e681c94117348c0b0b9b72258c9eba10b21ac4988c592b54859022925197cabf0d424c0014342413907b9c73c7cdcf97a, 0x20eb1881000462d322844f85f095474287fe6fcf61d6802631acb7912666920298650a44498004488401220a514a20ff1fb4307f1031f93e68482722141edf0bd450462d3217c2551d0a0eb1bf318d65bdb7920e21589159, 0x64ca58c8093000dbd8d31b28c5240017f312d14a3000510a2910a2440c091019ff09c9e505093462d322841569a8c9b39d4480745c3b6870cd74480353aa661afb3e6ac4103f9b02049e9bd93d000818122214487e4f9885, 0x510818122214487e4f9c15330204183876d4434471946784f5bd88520eb25188004149e54428a09c80cdf086064a849e8008a10560bc19462d304993d3d89a12d9ed8347b9a8b50330e1cea1946ced79ad1e9470a48e5949, 0x82a905411a7334d7db3a313af0a1208008a10be12a92850904ebb674820022844f1267bcf0415524751213873aa661b333e6b86e9490008a113c499e082ad9d1c22d462d7cca28e70ee04eaa92000e21c319451c0010528a, 0x16c710e20010559e1b569100dd1000484e1ccb3a10007bd9434d5425f8e4abf5f200124b1957e0012117e32a925c3b193aaa8400415482a48e3b576a27b12080082acfe283673aed44f6b9535e715b829200114217c25, 0x334cfd7cb5f678e86143ff802e89a59ab112d4c4480028684107a1209c5e9cf1f3740e8e278e23de780e494a4fe631ac97f74853d6a88c112aec448006ec6818837738a6e9c93a400050cbd39e3e713c711ef1222495dba3, 0x82acf0c63126b2925bd9877446ad932f9000818122214490562844f1267bd20b4d3c0ca044b6752ecf1afa82462cfc42907592e1dc31965aa00110a2440c090fc9f321a23964ac90010562844f1267bd20b4d5050be129d4]
private def c_0_1 : List Nat := [0x11200044c158a113c499ef482d35411e0650d9d4bb5f5aa724c63596de659b833c6f6c49249872feffe00a314fee89931ba35ec944480082b142278933de905a69e0650225b3a97678d7d413535f272518b3f6ae6ad18800, 0x8a113e0a8933c07bc44c515aae8dd236032e909b3a9269aca14b889000651473873aae9000415318c49ac98067ae8c0045089e7bcf01c9462c4920ad5000ca1a69844820022842f84b0a0eb9c06ce8c40042f84ab5444c28, 0xba27d1e055402a540c86000002c2d8171daa51498ab0c22a4fb84244006c383a7752ea807a0001e00005817402a4d4a22003617911a3346c2384a9280c0eac4980f2442f10400f00002d49a942d09f540950296b5849800, 0x180002d80b0680e8b306116e9f11700c018001112251b43755486100016c71a221c88951d0540c00002d82b046181f2be77d02783806c0983b12f8f015a130000600be0151486000016c0b80b3f003c548c74e031850237, 0x2e02c2d84c1d6134fc3a7752ea837bac4b4310bc0720d81b00005b0161307584d18c31c8c06c1761c82e8c476aec9da06f000130738eb09a1cc3084f0de9b03600002e31863a01032109382371401800606100005c06201, 0x1de3e4099242ae3e8fea2904055428a0446a048498000de1c07c8fa1de4911485141c130ab81325459c5c9fd0403287c25921a4450108e12ab2c2880002e7e03780501e8a43780002e1302e24d18e3ac3a06c1e892c37800, 0x89e6c5a8b4b7fe7b0e5c0171f00ca580082b14444a868a113cf01ef746725d236067e6a0cb9bd67c908df37415a2f0d8b5169675cdcb136b82dcc2128000905940b71780019137831a2dc001ea710e18498ad00013037870, 0x32859a22a6188e65d1614b000c9d1798a45ade0cf16600113e0ac178330ca1a41a86d0ee1c950000e8c944158a222543450748d819f9a832e6f59f24270c6f9ba0ad2962f0dda32696c4cd78b7308d58a580082acfc44c50, 0x4fc4a0001508a052cf492882b14516360504651d226f318c4e232bf2a00022814b3d24a20ac5111313e17c252a10a21f1d6880c9d29a824dec4cc42492a0000944158a22254345089f0be12ba32965421443e37f100deb3f, 0x2a10a1201d63d85999418e0009fcdf98e624598001ff09c9e5051d4112a18a5a4270e6f93f1500002260ab3e6d4de8cc1bd67e52c001ff09c9e50508950d1420a9282967a4a81a84a66859f3274b06f947b504de775c1b84, 0x6a02dc400303402b49eb7352c621118008a10560bc193ad06904386706a2ceda080010560bc198a075a0d128112a19021be410820001ff09c8293ca8a5109f9c21dd6a02001813d4100020ab3e6d46590200011314217c25, 0x376d09ae994466000ff84e4f28289434c410c4c44a864086f93f38745a24dbc1bd376d09ae9944660014b3743108b4002086264a044a8682b05e0cc1a00263d892234d475545b8744600105279514a2189b86706a2cf71ae, 0x34ec4d11b5f2cc2001814b27a88c00233250d3044b426e869ccfb5d62688cbf166492cd5b41cb46c0009434c11314119a323d2d34d92684b6764d63744660009434c112a1989a084467b1a6966466e18a59be45a2b5bc1bd, 0x84b055a618e2ccd79b0282328820a5b8770c6f93f1660010a0f627f6aa6b904000250d32281663d2820b3000250d3044a8685f095119be35c6c8a5c282cc6fd983592cc00105279514a21199286982254341546c6f59fa90, 0x50d054a595037cd98dc35f748cfcdeb74410da0cf8516265f85ba490a2001a6b5c3626e5a5a080008293ca8a5102001813d3700022844f2cc7bcf008950d055af360504d6cdc366392e90c70003fe1393ca0a2502254342f, 0x11420540c85f0961405189f055b2b3f250724dfb4c8a267a0730e88b11917a2c25000028c5089e631b8b59314780eb3272500020ac2d6782240045089e225431663c0144e498c6b21440002431d142279663de78094089, 0x3485991840e31400110a2440c090fc9f3222255651660009a0f61ee834d41c41a032cc40a80008a113e17c258510a61542b858224941bd46252cc63593d2780eb36764ed3120241250002279c93a66fdb3b276988c92094b, 0x31400012206448884c64156b2cf517b796f641c42c17832c48c042f84a95d431914cad99c29503148c9b3966702731ad44988c9258f3313406c19f18e0000910322444241c42b4d65063d249872fcc59ad40a8506d60635d, 0x8570b04492850cded1888520e52cc51e03deb558938569aca12497e5f2d4cc7166112000b31ea2cc0020540c461038c70008a10be12c28250a191894b318dee0ab3d89f0a61542b85822428a2f3ace8cc731270a629bb232, 0x11314227c1582f0660dc1e83a8100020a40c090288896d621c42b7a31c001030240a2225b5b8882ade90235e6c04a14107f296628001bd20452c00221448d79b01042500010302444289028c5089f0be12c28852ffe15401, 0x4242c52d3034d80002d8be4b40002d8b11620010197a6f83151b000738e79cf9431a263c962314660002d9ec1c04d96d23100016c688d10009501325d4aa3b9180004067e9079ff4208690e8e94460014528843006d04000, 0x510a29041f942a86dbe21041ee71cf39f28713cf79544668c0bba6c3ac9bd18a6f000841cfa7973c5e91b1f342413907c4f2a87bc8d84517cb385aa6f00016c5a8b50000ac2dc4f7cec0c320be5a0ad0490be00083dbe236, 0x620c541e2234608ccbba6c4de4ed1f0e51b6b74ac0561e2b093e000510a28fca154368201220a286e71cf21046c848ff1fc6f8859181cc8a113dffc01499114ae8514ba8e4388e54ee8f8ab2842e29bcac1902d8c2537800, 0x4ee9f4000244149e4ffa1041e88427203436855452886f8e71cf1434107f9031fc4487e4f98890a2dacb31076d07a9b3c1567865531b4d399142279543de679b015d710de5bd1be4fc0c84a9117fe75a00b6654a93222946, 0x37cd99b3b682bae213f4501ca36d1f8524742895d0c116ab74698b14b4c05658000b63046080040c7f1121f93e615878ac2524000f79cc71f00d4780040683cff9fa420858fc824414869118e94fa9792a87150200015012, 0x802a3da6975384549b015d710de5bd1be4fcce0db9b966ed2d179af3c0cb5b32925968f8281325da46c96845604b392d0b55681140027909c7fcff1fc448e701220a42c885cf1f341050d07b7c46c848288896d641dbcb7a, 0x6786562844f84107d023ff802a3da69c26c0de5c404528d114c6337658739348450007fcff1fc420a21451f942a86d122217388290439f4f28d90904e6f883dcf1f38a113c288896d641e0ab3c84107d022306ceda0cabff, 0x840678cac1f6c08113e28108a9158a94608a00112221436854fca08514a210820f6f88d90945089e14444b6b20f0559e42083e811b3b6832affe00a8f69a5491817508a63ca016c60411400224442d9c448516d641db4415, 0x89e14444b6b31c114dec156790820fa047ff004cf3606f4a19c4189317114c624c32e789aeb3639cb2c0024562a6253e000048819121ff09c9e5052213d4d9c4a9110a2225b5b888a113e0a96620ede9bcb3c6d06f93f108, 0x37c9fa1019e83e811ffc014f8b2d6aad63726ed92b3835e634c797e664d34f60450008293c84e3fe225430516d66f5bd38837c9f93e41567914227b4b3626bd9898d31e5f99cb4d3deb580024c3c4d2cec1af65ab5400450, 0x12ee1cc745089f0560bc1969a8d0aa1776ceb293626f2761491f23a1ca36c532dd2b01595a0a6001015c6c07810be40044f3c075917ad50006f5ba2583d6b2c001ff09c9e50518e0a2225b5b888a113e0a84550c6f5bd33c, 0x802e8a24a5737c0c93f3874f8c404bacb5aad9952b7432e0f0839b56ae88e01af984673a1142114ca44cab1b14c000fda18510a290aa1b41e841be1f9048829ce216286885041fe3f8819cf1f34668c0f6051112e20af310, 0x73c2c48dadb67c0010820f6f88d90918f2805b1812cb000cc5a697e522000f61c47229bc004156c06f8dd2576bb12628a34000a20ffa79414090272035148851244588d055b004531c14444b6b711142279b964a6bda8bff, 0x112dac5334b35e6adcaad530ec5a2318e71113db31d532ec41ae8973de388e726f6a71252b83254a0f111a30270a44a91d72eab2d9f33f1a24b16da910008d8bd37c424139cf1f341ec083225a59cad05ab3f00083dcfb9c, 0x65ac94dcb4b3567b59e42066307cc7a96408780eb3274680020ab6008a14444b6b8a113e22c4614cd2cd7b25468a459e374840b560fa0414c0010502409c80d0da153f28214528841e841be14373ee71cf45082ad8222851, 0xc798744f668d70f7a32398e4db3b133ba6c116b590006e51a3345220011222140c090fc9f33e04584dac846800022851112dae2844f14cc799da3435ed2cdcb343e0ce0c7a963c0775938a6000cec288896d714227c15, 0x112e220ab5988b1191637a6be658d13106b200110a2440c0920aa2c0a2225b59af8a069c8207f89252d2b9be35add1cb2d56f400110a2440c090288896d66bc530458a10558f1a26be69c8207f522d64a5b7935a6ddc8359, 0x5aa63e233a214c001af36034ec95969ed63c79cd19eb726d41293fe7fec4e009c23809318c2423e0735adba2000c858f1d963c00193a2f3228b18aa517020018ec4563a00028889711055af35f32c6898837a00029822851, 0x89f055af35f6785fe2298c4f89a4f01ef39ca599ba7c00111597b2c3569f000221448818121ff09c9e5050450a2225b5b888a113e0a8a66b2de8d39040fe52dbcc2037c9fa0fb744f8c41021e03d6688eb31d6acc9dc0b4c, 0x32f1252b9b866cc91979b735ed28db8000a2225c418c32e6e1b59ad4d2d28e71b966ccd80022144881812051112dadc445089f054d39040fe52dbcc2037c6260fb7488a63223a043c08b0eb197698d6400051112dadc4450, 0x4fc8b22398b522cecf01d664ee4da633a31e6bdd10a6000114288896d70545318b4f8d65b01b788b118c4c494ae114004150a2225b598b4f8d65b03888a113cdb989322de58fb1c3c065d4c33536e000288896d6e20c6447, 0x4d4904f69d9384e4d89b673c472d88b6531a9a8001f03c6731c9b136ce760e0b116ca635350003d89a9aa9b70008293c84e3fe0910305131411588c156c0d78bec5089e225b587f250a08a5c2083e811ffc01498e219e9be, 0x112dadc445089f055af36067a4a14107f2970820fa0414ce14dba6a3de739ad8a60000910318a82acf4df051112dadaf3600fe4a14114b14cdd022b112fb14227c2083e811ffc01498da0c5a914d4e4d969af4d400193b4c, 0x2a4628288896d61158898b71113cf03853aac54711ef21041540a302705d59f2e657c96848adb67e4b13e00031414444b6b08ac44c59b77206b60432d4e49a80018a0a2225b584562262cd79ed65a6dc0020604862822851, 0x2bc298c745005e0b14e0a4536a64680d15c8b385a82c000a29441f93e68351241514c14444b8832e628dc35f064755c398e27a0bd632912024040001755aa440014342083d10a1b42a7e50428a510df0bd39c73ce7e281d7, 0x31414444b6b35e1158898b711142279e070a7558a8e23de298c74150f81f9610f22064416284b67c0b01790820aba57514e28ab501600002eab0178003f6861442152868590904e41e628288896d61158898b710e14eab15, 0x51489110a06049142279ef69a75ca93ff80214444b88314114f038539c298cbb6b62262e0a9be0646e1afb5c3729aa2297d3203f83cad66ae7b57ca7c20261c16374058000a1a7940c7f1121f93e6e7cbd20d44283d0904e, 0x3c2c4c3e000112145c41d570e298cb98a6d61158898b36ed5cd39836a6c6ce102f00114227bff802628288896d61158898b710781c29d5620e1ce71ef69a75c162866f2dd9b3987384930dbb2d36ae40ed02c00084107a88, 0x1a00020ab3c840290000890a2e20c50458a113cf03853aae1db5b11317054160a430e6419e31b32a0b00002c8a113dffc0131414444b6b08ac44c5b883c0e14eab1570e738f7a4c05e1f1c898f810cb9390a400113d941cc, 0x89ed9cf09e94aededbcc153ae0047934c39c40d8fa49636cdcc890300111623187892d7da717f3dac6d9918f206001341ee388e55b79ac1e400110a2440c0922844f40907c52051112dae0ac2184508cd5b5134e4103f94b, 0x70a7558ab873de0b10241f14861c6810505e4419402c0005f0c1b4e6a26ac8800031414444b6b08ac44c5b888a113cf03853aac405341570e0b06835f3408120f8a437a65cdc3766a67bda6a3838440c8280050cdbceaa26, 0x6bad2c9e9ab722d4ce2145000988e713d00062cc81e17fe75e00b4d49860ccfb4236ad2cd79ab65a4140036b6786d41780031411428889711142279e03dee14e702c3889a1c882c000628288896d61158898b711142279e0, 0x112dae0ab5f678680dc1bd6ec5380018a0a2225b584562262dc41d562ae1c531970591420ab4d65063cc818331acd5aea9805ede46819537cd9ca282f000d35249e963e7a9911836cc754cfb4252113dff905802da9261b5, 0x738628288896d61158898b8a113dc41d570e298cbb1005e8c8a70d07ff005b39cc498641989876f21e47f18e43488d40a7d2104552a1015881982384a0d4bd0238008a08c816051112dacca9a76ced74dd98e000298c5051, 0x73ee78bd2363e68482720f0a262822b110f264228089710755c38a632edacc5b1005e8c8a70d03ace822795462a0b1181362ee9b16d2b52362445f2ce16a198002240487fd019fa42085910a154367e4f9a7940ce7dbe17a, 0x711142279d532ee1d8802f464538683ff80211cdd98d6ba1f0bea4c05e0022844f112145c41d570e298cb98a6d61158898b6200bd1914e1a0ffe00b156ce731260474661982380042050c12206436854fca08514a21be39c, 0x5aa0050241f1486f4c3b670cc4055f8d0398441a682f000cc5909dd2020002898a08ac4444b6b8a113d0241f14861e0a80105862dc4047646cd4681ab31ee1dcb3313861980035e50a11c0002c14c628288896d61158898b, 0x366d98178000a2225c40a60580bda622f32e63016000058298c5051112dac22b11316e222841582f064178664d07b0a83504d26a0dc38550cdd8f482f0007b934066000298c5051112dac22b1131714227c1505e631c29e9, 0x6b6e19c39cd330d7053000626c8444b9338e77052365112000d79b168a290001e76b0d70f7889000091032244424103f9a73dac78f5a526267098c30e33ce2a279e072699db2b823aadb8d61020a20001602f08a000f01c9, 0x25abb8680004109e505143738e791fadf0a03851f0890000b2279e03d2d3117b273388b22333b49261590ba234614428800048819122216bcd808207f34e14591a341127a604a263c67a85337f0a2001134096bcd80cf994, 0x16c6e0dc0000910502c3d8199ca9ed654631a83514584a14108188c409899c2632c60c29986dcdc4a592d0000b0c32bf6ce98c810004d06c8d73761c20010c1fb42a50dce39e4f2829041591a2224728af47ca0428137, 0x334538002793fe829030242868482717a41ee78f9c2484c944f6428484dd93f08f4c6db9a2881330689b8b8a10a3709e2d25a224859aba296001cf1f342083d0904e2782c97eab72902cd6993c00016c598b300016c590b2, 0x56c3080005b184308001fc3fc841030242f4df10921b42a7e50428a51083dcfa364a298db71653e0551ae94b2845384293e0ca1198316e2eec111811e5e44780004e2f483d1b2126f8b496886b27cc197c16927c001a3371, 0x424138fe20631864590a513bac9589c2484ccc4f642848473531b6e2f65648f35b284538428465a25109f2d20b2194001436f85e90920f738e791b39f2f6344328460ea3098312116cb6d7a92c08c001be17a73c7cc6106b, 0x2c359542a71aa0580005b1ac3580017a0488291b21209cdf107b9e3e6b483588413ac1968b5d17e2ccd3ab723c0002d8bf17e0010820604882907a1209c5edad94229c69c230856bab444e9445a4118001fb4308401220f, 0x7140580028a5108293c84e3fe83d082060489453442484c7b21424239b0213924f2a8d693f08f06a98db71ac23c509a281610ad19b899802c000fe21041e13901b9e3e6a20ff1fa3fe2c8a1154358588c62a4278adc1882d, 0x4d076cf606672a409899c26326140b0160007ed0c1fc3fc5e90302473c7cca198c322cec68b212b2c4e122512f7098eeb3165ac95319624d07b18736e6310a0d62426ec7360427249e195ad04602c1d43f07f568d746e1e6, 0x64a592279e025b058ce41883405a23448894d69a11ac897131b3831384e1d3f0460ca73c3ab4b68a6680b00033073dae875000db832865000dc58e1870ca000c784608c00016313384615b70653581180044e70c0c40002c, 0x9c8d90902c41e5286e44f3c07a5181342e01f966b001185ad683072882300020f73ee71cf0b1236b643f0003fe1393ca0a742e1dc327e39ed15a599a08c000ff1fb0587fc272794147a4c60514d076c709ec0cce54f6b2a, 0x4067e9079ff4208550b1f93e60910539f2f48210904e514372279e03d26407f079118869408e9224979610710922493b07e5a03540500a000a294420a4f2139019a8060201518d500050d0821b42a7e50428a510e7cbd37c, 0x436854fca08514a21cfb7c46c8490820f3d2d9d95325318372279e063219423428295096173505061d58800a6722746a8414468c09a170092c00a007e0140014428a4107e50aa1b2f4df1180642d82302480028689110a06, 0x384e1dc31d508c000163676266182080089e781a63270a267129c4588e8b00b0000587a4c60510cc7b19500a4c6d9d89986014000ff1fb318144332682c87b1950d002c7a4ed8e172a7b5b71ac6ec028050002860b01220a, 0x56cb405b07e00083cff1fc4207e8ffa03436854fca08514a21be2364247658f94f280640ac04903a869181742d8c04288003f87f9082162ac588f69535fc12400445634a580b0003d20280b0663d811805000654e54209d3, 0x63e53d191644d01984621a502074578891621f8248690f2b384480042086d0a9f9514a21be20f73e50dce39e4f28290414f4648c0ba07e16246c448e547c1409baee1180011b37c2f4e78f9a1209c83e27b010c896967092, 0x73ee71cf08c262b60460000b636446000286854fc8244147cdce39e15e4391fac111a120482b65b0e204604800016c6c08c0008482737c2f41f9670690fc000ff1fb406840fd1ff42a50d07b7c2f48181221209c028289d9, 0x5041f8001de148d94240003f67f81621040c7f11220f73e02a278664d059128325654e54231c43908c8a79d902c3418f851636740448561e21f85891b090118001f33f2091032244421214088c70ce208688e58212000143, 0x398ce04488c000a2944279414139019d3484d313499b6b61004e2a61120001220a4f213901a8a51011989b1b4647559c31a3a08bda61990fce59c989d39ee20c93505042641f35b54c1003f000332754f6b9538ae2024192, 0x510841041f93e68290904e3a6908e7337670755c39c262ac40af8b11a29699708d0f23f94facf0285217b8685f4b14a689459c05000215510a293ca1b3aa4308bae8578038342470d0001913323b8234001d3484755c3b8f, 0x2b24b1408af47eb74280db47c120001432f49e5ce39e09c80dcfa8a510854fc9f3442890712b60881dd6daa22700c14084822ed5d641040900011906833aa0834000670d6cf88680007f8fda0f286df10302444888501a18, 0x89e388f78440c8b6c999385b288c60a7d5e21a0001fe510a290820f2f4848272183f6e7d0aa084f2828a1b9c73c0f84c9d3484755c39d4384c558815f01513d1914f670224711ce66e1a0cbb5332a120258945b6cf8222ce, 0x384e55ca09907c230f79ce66e05024068028000bd1f341e848272183f6e7d0aa084f2828a1b9c73c7558844f3de3899c06856c12c4a2db67cad05aace2b24b1408af47eb74280db47c1a0001432f4e7dcf37c3f48410b39c, 0x45e649160770000b00a04601513cc7b2705e120ea9d0484e219284138a1459932e3201200002c89e118c7b2705e029c3b1009070828841090001cab2e11a640240003f67f905279514a202300a89e1f8e995f484755c3b15, 0x138e4c4d2d72422d96dab60881dc0019b32ad4c2400005913cc62624dad3117b445046982300005802a27846028631b32624da6f1a622f688a08d30140001180a04848aca99dc46320cac3bb1662a7140a00005913c17b4c, 0x62b13ca93ff802e1d479c20ee1f8340b14b4c08ba9720d4c056791f088bc43400028663c688680fc000a1a064f28281221209c83dce39e3e6e7cbd2423aac55a632745ee0528b8f33663c68c466bcd809435b670cb43fa34, 0xc8c08ba972460c057811f0d000107b9f6f85e90aa08514a20fca1b4068d9092103f47fca004a0d4b2d812304a85a90d2f360a0748e889000840ff1fb058df11b21209c83dcf97a7380280a1d7354d9ce02423d8118af9d5, 0x8c755c3b1062a7083444548ccb19698f3b4c80050003fc7ec1621009c5e9be21b42a7e50428a5108491b20f73e050f61aa3aed9c05046380908eab8738412227bff802a3d8a95f2a41dce735b32ed4c3f06828022567844, 0x9cdf0bd44f64e3883bacf0d42459f87e00083dcf1f373e5e858b3e56c12c3b8003165f5a30680000b0d51d76ce701211d570e70a27bff802a3e22a4548ccb22398f66e4f534a514580500002c014050d51ec3aed9ce0242, 0xf42654f87e00005e2b88c00005d2687e00083d082794140b00544f7fe6a8a91d7802d9ce02423aae1d479c23a81200a1910f4c9d971b339cd6ccb97f6a6d14341e062c1f80a00042083d0904e0fc50044acf0fc000a1a12, 0x18c1082f8eb4e0644faa140f42647f914586234000ef0be31c630741e83ad258e71d03a87b1294be8ec8c0b00c4188001912481f8460000267b8fea29190034029670341c05ca875121f87c82e07c3287d15511818c7c22b, 0x65c18a2288d000230638ef1d03a82f8c60e83d8758f425292c7386211a1508d0730324609d3ac0c4000460ef0be49c7aa2818c31c0c8b90841d07a0eb0b85a00e21311a04448a800ba7d05808d00002d3d8910002307a8ef, 0x45865d8d1d34841440002c89e0bcf7b3727ac69210690000b0a1a0a0480500544f64e780179ef1c4234f6b320f614420a42384755c38510008410784e2f48d90939e3e6df22794f0a21dd67069124c055b25a0a2001cab94, 0x3d4dd8d518672ac4cd61c26dc2900040961a6191335f006678da35165071cd8b71128001b344f338781afb5064e7b9341b469a245940910005f98ca8b6e2c70c6891000908e11d570e1dc0000a0a2644c7c4588e1a5a6251, 0x32e67d2134d3b2290c7b273d89a1ca9ee148000d0a6532ec69179ec4d0a0c52000350d98d0a526c6dda08a584a6a1848c0944d02d86b8a81a619898941489cdc39c372ce50ec094000698d435682ad98d099c714e2604b0d, 0x1827bcf1c03646e3e229ec300d59911c63205246080044d02532997484729b39ea710c34d434d6b8290f61d93a0524c7b2265c64060800812c35130a44a2699a69d93d89a1ca9ee148001131ea715025868a63426a132b5f, 0x1aa00204b6144c3546b0d86fc769cab563b2354004096c2740e78a47186d06c0006b878cda3981ac002049b16ac768e2b7e1aa000e52268126a132997484d9c6099f34cd7c6080044d02532997484729b39ea7fcffe009a8, 0xc60001580b02e16c099fd452320068052ce069f3be852a8790fa4d1d80ec170c51e0555252781f018d1587a12ca78068006a2ca4e08d6000250cbb633426a204a2661ad8460b8870c90945b6f30cc4cf53781aa67cd335f, 0x2e7e1f3be576eee1dcbba778ef9dfc52026914950ed2ce7f514a950400686521e43e8687c02e1d29652f21d21a0a015036554954800ab00002c158170b604c068ab1daa4d4a16801e7e0573e72323ed088424f07dc61c53, 0x4ac8a88681c00008c1585b01605c37be77d03b0780707ca131228130c6e10e2b4a3e2ce4559224507c8950fc2ce7f4642950400687c21e43e8ac170401381e95002b00005c1585b3f0f9c55a5f47630c558000b608c1580b, 0x167e0580a84f68a05e8290001346327018e174b381a46e2803011a0180300000b02e16c268c64e07e0638bb0ba59c0d23752a8242f0a012c38c6b85c44439112a3a4882202901c5728712ea20426294140290680e87c2ae, 0x4021080c834074a543084f0aa044088000b604471a251c88f50b9392769c40880002e8042e01840010d09a0b02089c7b8ac486044000100228d4080000b81783d0964860a5128df552acc6d0d247a82c0c0430300000b85b, 0x183ac4f1f84e0318548a046e1744fa3c0aa8054a8190180002d8176266192298d64418c6384d3f0e9d383a97543180e00c0221504f91a46e064b015c14086503bab160888720da1bab940600002e02c3180c09a319380c7, 0x1e0151480500005c1180b0b607c099ee3507e1dbbe57702ac911364507c8ad92a1f859cfea2952a0805c1682c67d8700112768f8728d45c4044001a847ebbc7292f47c0440005b02e02d8998648a6359cb223a0e10318c7, 0x34cd7d2119f6265f9919cb308cb8c333b3427b9a500c6f0130028c71d61346306c4963d05d8720ba38c5c22245c2e80280032e908d41a66be67dc3388098c4cc217e65c7b9a53233966506b33b48a68431b843a0ce408870, 0xa000c217e63e03000197710e18d41a66be6512144f33ec4cc317e1acffe00805396c8e0180500065d211a834cd7ccfb867106858998416e1303786d328618bf0d6354cee279b46960ace0b9100a0140005b32ee19c41a8, 0x3002c6582819283005800016a3005800016a340c0001de318638741e817c75a4b1d03a87b1297584609a9301ce5bcba2f602200122b1a30c03c0044f36865d21386710684d41a66be65002b7437ade00631365075cef351, 0x164903f01000031c7785f4e03183a0eb0b83d1258e70164962c1780221cd2f92324e140faa3703c0402ea800160002d8c40220007785f18e3183a0f41d692c738e81d43d894bab7582c08c23b0e649d128420322e4b4011, 0x3a6648e4b6f6bea18079b43008bcdfa8372ce513432869a0305b9d800a0006ac4f12865db19a1350e21c32426d2dbcda00569ad70d528b01e60008395358dd0ec81116e24c02800626764f0b28022000ed1ee45e74188384, 0x626a18c301061a2b6279b403024d8b19031ad18cf183684d34d51ac65204000387628754c436e03000204c4f05ed30081bf3acd98080008510961700c3dce59ca1d802000122b506545fc06000350250cbb6334235627805, 0x322c540c00003206186c4f36891411bff3ac6aa00b6616ed34ea97e498ce814800516cacf71c172a08c0044f00ade1ba9e0698970eb28b03c0022780531ad19bc375306781a6b4c4b89a00e0006cac58c6819000014f5367, 0x676644148b73c0971a628b3ac0600044f368045943293540a40030d89e914080183d2785b33783aac54c8b22316dc0058b7248045941aa72ae503f018000c3627a4500ad9d899b40300640e01e37ad0814b4c3c09885b9d5, 0x88b11a25c496be5f015b4d3c67bdad02b000764efb53056001b398f3d2785b3378644754c837020a078cfb4d3b2cb9ca1c4052001a111069a765a9b943880780001000a91586c4f030d8db7b8870c0c40f1bd68513624c46, 0x7140ad32b2203c754c83ff6fd004d024c3c60e9a697c33ed7c0f0003d87659703a000dfdc518f4cade1911d5320e1d458343887bd9701e382651ab81e0009a52e26506800205c0d31e014f5b7e828754cb4138249cd8cb6e, 0x32810c003fe89f0013238a8050fc211e36507662239472a7b8ed3536fd102209c3884e1a2181e000060081866ded9c0f3fe89f001a3b8a8045f0211e369a765ca395386769bf018000ffa01b8b084001b3b6f31e04002829, 0x6b51162319f8921322584f70edf9b831b3287acc8b4664462c2780038cd99b71eb4e70520941309e001898433b2ca0f19b43dedbdad03433ea2dcb330098e1ce284d000cc5ab17f098001ca3953dc769a9b7e386715c3357, 0x9e7b0ecb4c6a67bccf8543aa659b335c3d6794e7c1466f04e092736dd12e24c46632645969c338ae40268006fee29c3b7e6e0c6cca1eb68c994c59ce644cdcc8854000dbe05c0d020dfdc5005626079941e33df00dc7a4c, 0x200140c31303c134f49e1022d99bc3283aee51ca9ee6a613db7b8870c6c4ca357030001899e165075dcab943dcd4da61e93aa4f58db37322cb99117d316d5db81b109e00002810030c4c0f40b714dfe0684d7fe72a00b6f, 0x832a1a0d3673d2d98e49bf6980600001000a0620ab616d2ded4344f6ce7a5b31d570eda80081109a0040044f3c2ca18d9d7316e51cab4e6227b8d79946ae134003616ce7a5b31d56d513e0a82948a0058a99120ac8800800, 0x81313c17b4c0207a4eb3678506d0c301c84ac4595c2e018774e2b840a800000c0989e0142682f69813db31d6728e54f704d0006fd34b9409e00204c4f82b05e0ca86834d9ceb9e93c2d35b319f37ed4c2680081313e0ac17, 0x3dc0040044f3686180e31104607000005002062049e90a8c4c2a0000030262784d0220400282f698151b33783aa6fd34c2872d0961705535e0301498609a0000800181313c088546f06adb836d368070e0b110aa00002801, 0x652cecd3983322d6995b3922c26c4c11359808c0034d44d13c02b726e8d08f01eb4b8758d3b7372cd19ae9af372e480e00044d13cf0268358971b90100000140800181313c0c02f09ad31b7a7f0a8de0deb6c038045ca395]
private def c_0_2 : List Nat := [0x166f4d612468ce51cab5351c7549eb1b66e6443f00b0000051344f020c4cf49e16ccdd1940f23ae0400000144d13c02a4963e7a4eb36730cca4081b403808c0800004881910a243f27cda6c4f3c07a4eb36737a619a3245, 0x3bc09957254490fe81a5128a4380f91f45551416704113cf09e94343a52f21d0500a81ea5553c45c492c504600000a2689e0140834c3c0988f7b7463e92405b6f3aa4f58db37322040003133d2d9a27b4c392785941d7, 0x4ba5d802247010b394f11c06eb6d4f8b11160a16090a0080000baab050000779242ae04c951671728a4380f91f4555140f8456d32279fd0407d87105318a06943b9d626674f087d124ae1628b217e43182ac101022d4f808, 0x4521c07c8fa2aab389fad461019c0400004a3bc921570264a8b38b94521c07c8fa2aa8a07c22b69913cfe8203ec3880d28751206c298c5404839899e16507b5991d56363203d94f73a07cebb96392e1cf4a774bc55829284, 0x6ae674128270a61c0778f9026490ab8fa3fa8a46412a73a554a781a0401ecb3a2850ea250720218a7d85c8f805c06c712591fc08c9c2302e80103886e4baa102923a0101f4492b856c338020000a63bc099572487f4100c5, 0x310dbdb39d5092d34ceb5f2fec54c7b326446acd23460100001204e00289a278056987bd3144588d12e24b5362602d9436f3ae7b4eab96636188bfb50694010020006267a6279e16984f59bb663aac6cc8b283dacc8c3b78, 0x4bc1c50e82a4aa2bd1d1260a08f800a2689e014ac190310dbdb39e93c2d98ea9c42bc36d3434d7226749eb5f08e5fd6e8d3644ce4d21b568c02c001fe3f884222c4689712400a2689e015a63533c00bd311ef008560a0990, 0xa02db9374684780f4a5c698d9d89a683685f9a680b00080cff9fa4208680e80144d13c0400b6267a4f0b6665075c7900b0009e5cf39c3f283d0b20a048855019ff3f4840ff1fc4307ed041434340740444588d12e248e9, 0x3c204da60086a60bd421792da069a69623da5d985804000d4ccea906be6acbfb3262a63c0d00089e785b31d53889a1c8b4d27ad69481b5672c999d1ab09e04c000016e8d980822689ec4c021e165075c790040000051344f, 0x2fcd7c0d17f388c55c898f39cce4239b500800000a2689e014080043c07a5a63676266d0c437203897134004000a21452083f28550da364247f0ff21602002d1844588c0051344f00ad99ba44b892010ac190310dbdb39d5, 0xee7b5991ef3c06ccea9ce01076408b6731a2dcd600b32ed5da119e020001ada82306699a300b000645ba31f359119b818900912e2444a0100000280144d13c024156f2ded430186ded9cf49e16cc75481b2869aa5a22987, 0x5802a27810318988c8b270200013ca0a058818121f93e68911080a89e05028a453221e99388d366780179ed6641dc0838671043447013022b058f8fe020000c831f3b22b5b38b70260001600a0281452299111b13d9382f, 0x58040f60660146300a26303006e1442585c8b1a817f028000c624270e9200d80003111623018000c6623991030000160104d07b1370664a07a470b953da02820b136cecacc818d358c659ab71396d2cc0994122d080a000, 0x4713c088ad026c8812800058040f606672a7b40540a85103212c0e85c765a8b50082605958230000b01220a4c2e1a1442585cd45a80812fe60516128504c9a2323466a080001c84d0710d91ae6de07c001e93b6e0c0e000, 0x898b047f32639ed28bfc4889407c001fb3fc7f107a103f48d9091ff4060910321b42a7e50428a510df10b1ec0cce54f6964320561959400920754221a0dc8c0b617661609c000104d0050e21c803807c050663d8e54f6820, 0xb00844f028988e42683880bcf01b33d8199ca81115a04d91011000041340143887200e02502c07c0a000048819052793f27cd122210141e80801403e198f63953da9a0e202039008dc408e21b1380431f6e9118138f2, 0x6982900800046478d1300a000028082680106462298c492710e431a010000160104d113c0a1e04c4710e401102c020040000580413444f028988e202f062720f01b33d8199ca80a010c7dba1d088c3ca2634a2ff12225008, 0x587fc272794150258698f322c6ceaa6530a898209ea71470dcab2d7fc72a231933de045a9c4833e010cb27e68a04c0040944c7a9bfb0d3005ec5301100002204a2661a104f537f3b3114c632c64696c0532e31ec699b9ce, 0x812c34c017b8a2d814701300002204b0d31e040c8b1b44c104f537f3b2755329df022d31c78a40140440002c3fe1393ca0a026e50e53fe812c34c79916367553298544c104f538a3ca7bda4811008659a9a7e33ed1408800, 0x54407c001fe3f8860fda154109e505143738e780800844d025868413d4e29bf9613b2644ac98f1a2c6c08813086078f634c3dece0e82653d6051408af47eb78280de47c0440014373ee71cf0e23de344c7938258b6c0a000, 0x585e8272884060211340961a104ec9ea714dfc219ec6a60400883a88d120e519f7fcd30d980428cc6cf7b383a02410d22306c9e9a29963300c1c335707e07c25082562a909712b05aabc100004149e54528809c80c40030, 0x636ce0481d039e7c57c8200468c09c17567cc083225a184ac95b2cd59eb6c2c84a5d8161c81c504ab04858a35d48e85a05247e080001fc42c7fd10a241e23f8732e140a2a81280015e3b91f823000090ffa79414a28fd39f, 0x43488c0e8122a2bf01000042083c161434368550428a5108d9be21209c7f10339f2f48613c9f93e68850b024414e71cf00844d025868413b27a9c537f0867b1a98100220ea2344839467dff34c366010a30e23deffe00952, 0x827a9c53fe3d80e9939903dec88d29e5342d6c1180041e7f8fe04e2f48d90937c436854fca08514a21019ff3f48410b0110200211340961a104f538a6fe584ec8433d85481d35388d1201014032056044acf0c8c08baa30, 0x82903024442890fc9f304604404226812c34209ea714dfcecb95728198ed32e6fc240e29c3664e183c8fe21ab04140000220211340961a104f538a6fe76411b95728198ed32e6fc640e2b320460001001101089a04b0d, 0x39c65ccdb5b04000016008812041212683d87113701100002204b0d44c104f537f714040088200460a1ff1ec64e7bc1502d4ca304cc9d014cd70d3010000694f29a16b60b4001f93e689a04b0d0827a9c537e6367ac0682a, 0x6fd05124023734c641435305aff8d986538ed5d9917d05e001cab943860b40000844c7b4ecb326426401400082304a09823000040040203de74927a65084794f8399040000040204ca794d0b5b5046981000001102408242, 0x3a4739973536fce1e22c468906804b1d432adfdae1113d4678f3357732770d98e272ad19ff9ca2a5005a2af910e598842814604e0baacb67cc083225a584ad96d85904a0440002c022c9c100088120412140b81a631329eb, 0x48404608b9a70e7540db194ca899c51ea7fc728d99ef6ec1953f1c76eecc8f3990670094002794480b0a1a0f420828122214368550428a510e7d1b2122f4df0fc9f3738e78fe2060110240824261a89808b270400bc3b9d5, 0x44c045c5411222254f539a70e75532b19036094330e104ec9432b214ce79d9c8791fcb080880001102605c0d02090808c11734e1cea81b6329959382505a7b4143963ce70d928250000b0ff84e4f28299380881302e06810, 0x6c0678138000110258681131ec8412b7e04a00008008812898f537f38e76596b0d02263d33b266965f4cc35204a000fd9fe02202204810484c34332682c87113198c0363400d80040c091122213f27cc0440902090a05c0d, 0x588281222103602204b0d022614082428170351332504a09c3b9d572acb5c3bfe7fe72a22c464e675024401703045bfa8f028080f8b5b502d4cd019e68ad18439082cc050000084ca6300dc0961a898f59e771494517b5e, 0x110258681131e61408242040e1cea9c3318994139eb670e29291dc72cff8e51ef6ecd3128a2f4fc68d413450400000a01b0110258681131e0412140b81a898e12733a9045bf9da3b8e51ff3ff802a3d9c1e43cce4010000, 0x44d02d86c0d0209080898f036050c8c453181dceab23658df9c39cc4e6cde089ce3c8769a634a3040200001b0110258681131e04121226028081bf3213aa70cf52656fee28e3a67726e40f28140000b0ff84e4f28280a01b, 0x4142001d000510a28180370000b217031000021c902f00002194028000021a68270000813f8250000b0d482000102627a400288c9b381b0000b0da0140010262784564ed30c881048a901190410220000424102000004409, 0x6be6801f8003d4104e91cc698944239976c06781f8006fb0440b0008120440dc4f04a09c1402f08b0a2128316a0a08d417f0180dc1d18c31e0f5cd9d36cec90f4a97388059b79ea35cc89483422200300002c30c0f400279, 0x6f01080031a054644218000107502084265002821b4c4a211ccbb60328108001ce3dee5c218000587e4f98080827acc798664e0359137039d1159998b014de1c91ba084000041eb4cac35131ea0829081fb4d650654be35e, 0x81a9cc0b1eb12c0ec21265090908219866dedc04303237ca9421000388120c799109212000268660124001f93e6020f580d88ac90e71e466ae48051cc0821200002c61ae1cf5a6507edfcea04208663cc33226e0dbcc59be, 0x6408c8278000100b12100f61ed8dc19913128c8f4b706506f1168b715a1340020a4f2a294402c3f27ccf589607610c0799101a03c0020a4f2a214504e406dbdb80860646f9528430000b105279510a282720370e89a05b0d, 0x36ae45ae9ce0a6000e91cc66a1480000889ee1c28b706ce8c9a6b2852e675af4516be5fcdc44563a924f53226ea62c288000100b0da1bc69aca1b318645a914c88b73d424d8b18331ad18d31976c01440000832311524b28, 0x736c901800068513da6a490aad998c9e03a8d69b8b1c36a60dae8580009252134d3aae1cea053306c458b17c6be6898817f0a8761a9b2c3881540033265e7102a000684d18299ab6aed2ce21b5722cd4e7053000d4da41c4, 0x388155a9990664c88ec055000021a699b0a6154c1b5e62c5f02a800010a294427941413901b27388e442009c5401000000888ac742932806016400008514a210527905891622c4f69ae48cd9952f8d79af858060200d9a69, 0x63e640ac32262c25ca029e59c0f003a234ec8c03896c4eec24ab1715081540028a5108293c87a05cc482104d70e154e91cc0a4c9cc81c4672c88f338e694760bf9a26a81540002c010c48ea44f69ae48cd9950804f4d9b91, 0x107102e197098d68ca8550000202104d0a2e1d890590aaca03e1d20a4c9e231c40b865c2635a32a14400008890d79aab5a34c170002793fc7f107a0309c86d0a9f9410a2944024414df10b21046c8483d02e70e750ae855, 0x1062294e83300ca8169892166ae80300042050d12215010e78fc9f32f480d0904e3f483d06c4f650550f4b133c0c9d620a721443d5aac2124a816803316205c0b80002eaa80b800442890122060107e4f9913130b102c800, 0x62c710f3041724d28e617f0b80cc0039665671020b1c3a805c00143010a214520a4488853ca063f484101a1209c5e81620f73c7cc27c4f3c0c9ceb3951b87a59407c626c80da3353a80b83d37688c1558e0fe0b2e58d7017, 0x818120980c200112221226180001833021782f800010d582f00033868da805d0008851202440c7e4041f364ece40b9f022c26c8989859805c0000870e1082684f0a201a279e064e759ca9e988b118c833902e7058e311, 0xb0d98190007ccfc80d01a0002104d89ee1c278513d2781939d672a01819b3502e1742fb5d3e0185a89cb04e0bdcb17c3cc065b2b676ec6d4ca9ae684018001f00c01843106100089110a060487e4041f322c26d66062, 0x920c60420006462298c4927552131a052001c384209a0181499188a914c6447492120348334a29a51600600002198033000018f584209b13dc380d62511522c47090c7d938690327bc1e8270605f020a2c3d465c14829, 0x67217da5b5d382e541006263e2b4318b7014d9c2780004e69a28a976ce18c318000102f0318003d6759be862000120179e73a0c48288000907bc053fe89e008208480000a18980a66a1202780049c7bdcb84800075421042, 0x81313c2281104b0a2128316a006c1382f5046a0bf83707413cc639b388c90030002fe6818784f00001814842484e202785188a18806b7d7068c81402f32073d9c8060007adc1a520c400003029484e19c404f0a2c9d9a9cb, 0x6ce19c5ba2d15a0700002c37819c003505045fc330004149e43d065000a294402e05c001ca82f05009e22a4531911cbe22c6a06a01b83a736c90e224270ce200e0413821d428b510a20000434f0a2000c898f48a04400006, 0x86e00e000010e442f8000589882880072a0bc140270180182899105c1943319d03810820387708d91891d432a6258e1900be62db8b650cedd83499c038001ad35d0c2789cb0690d200193b1f3b61a40024270ce214581c, 0x722690e735d08e6d40d0000dae103680089e0bc140273d2a5cce86c6bd145a834c032740023643701b40002c4a01b00044f052c9c289d00d20022782f05009c06006038780288193e27402fb64388909c229733ad7a28b50, 0x5600002005812899211ea3c6dfc0f1d43dee1dad1d5892dba2582b000010029900350251330d4847a8c7b11714c88ea02b7fc99001a662f878da680300064222c4f3d2785b334d3a66754817e484d08eab87034750e2311, 0x4847a8cf97c6fed7cea19670e13000232812898f51e36fecd4ea1d26320ac000030080159402b88e8ca04a264847a8f1b8a6fe078ea1d13dee1dae83466a668c884c668714e6b9003c00222c46006ca0158030000ae279e1, 0x69a00c02b420b1114c81886ec078eab873a8c58be35f2fe6818802b00113db31e0698970eb3967286ada33713340780000400a00c0f249056d34261e933ad998fa903a67a8cfa42644d08c194569cd44d58030010251330d, 0x561300f3763106f5873713a80ac0000469aa8415805684908019d570e750264453206218b3762f8d7cbf9a06201300002440c885121f93e713da6a4952c14cf0183698d6934b393ace59ca11613626089acc09800002242, 0x3802d93b4c02002c00006038030178690dae1c1400b88a1312480b00113c289e04840a22283063e1300002f3e313c0c80c0381a5c38060da751b202804e198c497c056c580598b0160000402b056001a680300801550b42, 0x63e2b45b8636ce0c018000050044059d662409c0644548ac7c1e97c0381054b8308a2070000273ac0a14b820060a41c33886841302c2c90600001220610a1600022444241c260000105141800005003121042060e1c0e000, 0x1801a2780b7ff0040e0510327c4e805f810d913902b65c9bc1800b0000a013c4588c5f8c482b68112a2582b00113c05bff8020a00882f04e031939d662407017065080e19c40302fc6419c9cb806d200e00048475810028, 0x88c19436b3964473cc9b4a0b85fc148003201983486d0007ccfcac10d200110a241fc1980002440c238178004488848681c000030030270500bc05a2661adf8be042504909c404133ed7e2897f0ea630e800b0000a00882f, 0x84e1ce61ef322cd6233270ca75037339638c582a9c40de1703817f0e4d28390004140904e872000139092d00e000107a102801bc0021041e550370000160300322661adf814842484e19c40ad6fa1042401c05e0299ac45, 0x89e8c8f78146ce9082138739801a22a4531911d9a98f0669a4e222c4a20180000b05313c0a2326ce0312104270e730033773de6443298964ecd5bb4460e464033055624758edb9572c164030000160a627814464d9c06242, 0x10b703b80041e2d83a00073e83c9087300050dd00720000910309b0b2000be183504d74cb85500006c053876ce7302a0000488283d8290011159a80b6586302a3390c20300044588e63122a693888b12880b00003005829, 0x120014421802a0540020309ca803b8003fc7f0ad0730007cc4602900010a22a4531802d960330220f437b2766a0301485404e1542c8610e0e59ff0720e61d03b87a0940300017a73e128250003e6e78042bb0f4001cf39c, 0x100cbb586ba164380770e80540487a04c0883d87d0a01f8400c0102024002085c6204001431ca2000039e7388f83f0004149e4280500008218607d0008212e87b000a2011022000a214502604c0010da470f400144009, 0x64206020000008088bf195492c641100000a010a73666846f5bb01e3d702586b7e4845f0cb35f0440000619164e0181486505c1081e86f2f81514105f2fed7c399a72fc025893193ba655b23843606240a80900002001815, 0x34c088c19a7672c71a11cb89606225003000d0daa1af04400004003006001b3003008014a7022650101a11bd6ec078f5c096fcc85bba4232c9219825c3867bcf2b4a7326e4018000440140214e6cc655b744b37b125bb1eb, 0x31a00c0018332010820025040e1d869cb3acc7cf1365316dc15099b0a6164000080a614c0039472c1842000034c65d41022000c9d9c81837ee51cb061030001c3b163960600000c322c9c03029084c48eeb6436062401a82, 0x68a6c0d7b460300882c8220007ccfc80858e16400224442410110000488183f8180000910509a012000fe1fe2b000c0004200609c0d8540280f5ff44f0040080000c322c9c0302908402401818306089ae840040d18f8059, 0x840a6083000840fd012024000ff9fa4200740e8004067fd0d081000a21452083f28550da300fe001be16c0fa001092366061d00017a6f81ac358003fc7f0ae87300009c0db35320c9dca39651618004b1c62c65c1eb5a, 0x1a000143130548c811000018644013350445f823b5a34c0080000c00c0a40119166b1182e17f320ce401b270ca1081381b70e089ff0200281b8a30043a21cd8b06f0e01ac3a07d0fe2051181d02420c428220008597d885, 0x6831004480005006dc388832ad684400005006dc39a632e11d891954e87a5898880000a00db87624c713a0663ac0a843000048020f9a0a4427e51202a054001cb39413444d6202a000109c399144d02dbf27481a03539c11, 0x80c2729e0b20001220612a0600039472c0a8049af0c0225a3059030024002241fa224000420186440102200c0a59ac460b8220bf82864e11dad0893606240280500105618c3368a6d1ff44f8009921ab948050fe019b6, 0x12ffceb4016e900ccf0185f2d182c8600705983b8870d6a053608911422c4608d00a0002721259c2340020f16a2300039f41e46c458003e6e795a08a00050dcfb9e7388c444800442420438005100e01c00004882843860, 0x38cd902680900006c12c2804e0a21297e06211c02800084030c880205006dc382201a7300280200001806029322cd62305c0841959380205006dc38223a8218cb805892220bf82e89e8c80a06e28cd15bb44b3601a18b311, 0x102586a4270ce20209cb014ce41382814860dae822000645938060521940133588c17002a4270ce2004a8b0380bd1330d0407283680115a104a33220180040019f34ad680600000c0a4c8a4270ce21458203ac01189189, 0x360961440c04e0a0204256720c4c19906bb1441731961c66ce319f708e0c07801000e59ca28b81c654ec19f6cad9cc682e000008c8801044c9c0302970ce200482e3960e14133934c60dae809000021aa8380000203e02e, 0x40080004589e008000060040052280931e0a18d01b4840040026131891622b2766a7b8249c60440f42a0097100c145809000718f740a04a74e06396082dbdb840e3d27a8df1af6f00240000200c64414b2700208804c0a, 0x4e0a0be282022018211ce32ee1c2fa6038803c1729703ed7c0780000263004827050914be28200c9095099b39cd7c2f8370747100782e07c0f80020309ca881f0004f28284c82e000a214503e01e0000d8483a402400409, 0x220000300100402414c4f0a27bc2f9ce70ce21458193227181804d6c80ac0780000263004827050914be28207a0462280607c10407a61710dbd3031f52e2b628b5f64413cdc1836c8718e2b570120012283e082004c6009, 0x4e0a0cf97c6bea08bf801000018008020120a4c8c4f3c07bc2881904e0a02f9ce484e19c428b7ff0040781138acc8c19906aed2d8fa4c0c67880300000200a2785100c024149ef0be73921027032135b238431267402282, 0x33ee20e29c602263c1431a09004da6011000c9d990480505f0c1c516ae044001fe3f858407800710e192106700cdbc04b2709006413bfe68e0a0be00d000080d728b0120001618500c000008020120191330d01a90824041, 0x11dad2510267b8e33120706840980061a90820b8870c898cf8116cc6941102809002806011000d081e97c6be661a304c0b0b2411000002c352104144c67c0881f64a63cbe1d008e08808800010cc40f80061a90820a26, 0xd61517585a0009e50c05a0a8000bd39f09612c0037c4b413c001431a21340003007c128248004487f0788450000b84583007c1282100073c021ce2da07c000f9b9e010ad41800041e2c4170000da0a4158000488183c829, 0x1080002721259a208000790f01f03803005c1f00017a0582083e0002f40b03c0780005e8160840f2001be1770ee001120a10da001122211541a00039f258194001ff40a18c002241cc13c00042092134278700b41240004b, 0x1473d9a02b03e7b9cc28b7ff00601b8d0e47183701438a1a42104509213c408630fe1943406d0ee1f0380821080c16485410c1a84408a5ce51c0e000410bfc45000442418440002f4df03506a000854fd8f310c0010b2e0, 0x4207fd079fa1d216c001f373cadc2b800058128250000b633c250000021c80f88907ca04250570c8b001f00042a4543200073e83c900570008183b0490005e9be0640880013ca180ae0c00017a73e1101580000207017841, 0x3f29500e0000021041380a03ec68e2813328d2ce7b347311180a06e8908bcf71c6516d99ff9a1802d1a01b8d0380ac180440f01242d2c91100f8250571983343187e0b61403d8640d004c0020a0481c43400042c97832000, 0x4e1200501331e1bd93b3588b118c8003672c88e7862326c95cc28b38cffe00c0371a0f82207d0fe0711182106c124078004061394e849000a281b036000a2010821000004370740ee0701317307c0f8002086140f80021b, 0x63604409b7807adc0302c905e13019004680d10cf811000a29440320640010184e54a0bc0000161a909be80d01ec418d9eb02204c1e84301e0014428a07604c002794142580880000289986a4208203dc338805e2b5be811, 0x6cc7ae0a023734db8c602f064afe2303506c0eccb34533e5f1af8350008b0be027070120c983b0008293c84e3fe80d3d03600001225c488940d40020a4f223c19000514a201a82f0000051330d0827a9c537f01ec41c3a74, 0x38a0d00000105007d8d84838a70d93b960400d40030d08203c0883507a7281402d01405201a4f0220000080f022755b302f064c3420a2606a0a00f84801470c060380086581b34506a000078113ab02e06a2661a104f538a, 0x3400ec0000f44cc34209ea6fe0440303571502e069d5318994f5c14046e698cc460766581a02733e5f1af83400003d86a260827a9c51d54cadfc0880606a63205c0d3d705011b9a6331181d9960900281a3270180802f396, 0x3b80d1cb2335020d41d83e0a010c3f04800050c6d8430008216e83e000e79ce23f076000a1a1515e0d4001fb4305641a00000203d86a260827a9bfb8a0220181a834620e1d3a3223200ec13848014cd40880033e5f14135f, 0x34065dad19533c179ae9dc3cce59cc3ff3940803740168ad1a0186071a59843a810fe1dd3604a5242244582b0e8164380210a81e84500e01c0014528801c0380006f0fa1d02500044888488849000004e231031e1340f833, 0x3aa6418e01304e7459c9ef3cae640b0002f85f94135f32c04c0000102203e05c0d61a899883874e81ccea2734cadfc0b03f0900380700001c09c1417c32aa09af9a001c000009cc4ca748e201344c060249ea0a51162305c, 0x7e000009d532004d8e0273a2ce5931e738ac9409800002c841eb776ec6f81b0360000040780e3aa994c6011817035869eb82808dcd31988c0581401f642028f4018386171bf9a14ced699cb5d2fa060002323d48980c000, 0x73499806264070050cb01568a120050004149e4271ff4fc120001eb3bae28ee3967fc7bd17a51070a080c00000203c071d54ca0bc1901181703586818822e292939a6320d80982803e0fce19dc64ee58f7bfe02200004101, 0x2200000c4f6207541902f0a2030c783d624c9cf49d66ce0d816816632cd4e601704e5f0ca9838a2038078000109d4070000020a190a3201800000a26816c360680f01c754c626502263c0302803e70c0c41464208c051e8, 0x39c0642fb4202c71188b326a6688d5b4602a0001eb673a809cbe4516be63d9384702a081a1016622ce4d11b568c0540002732060c298160005f023a824d263da704002e1540a8008a209e27851624c71939d632060da700e, 0x62ec94c83226727980d0008a27a58944f6227a98f8180329a593847672080200180000200d01800114413a823060580ca6964e11dae8200800580020f42053c0b80004e5f14103d31e02807c4f6cea85afc5174275008815, 0x70e058043223a8061b808d3701103c004034b24118240fea040200042a424120006f85d0118004248d98081a00009105097030000009e962475628b5f89ec440c1ea6e0c7cdc004032c9c239b00100200000803402000310, 0x3e6e795d02d0008548902400050c6e023000004ea818086e1c1f052006068001fb4305780c0002f42480b8004109d80b00042c8e80a8003de1b8c78770940200003d0de63c0500f89e09cbe28202a05cf4a97624d7e289d5, 0x31e7bd9383d464d9c3706f01e1d1360440e012c3c817034631890210467741229a05ac941783206c01c1c83c57ad94279d463201c002035600f0002211440e40028a00e01c0028a0720d80028a0780c8001f33f2b2817800, 0xde02a278040dc7bc0386b0e00203f83d464d9cc60300261cce601566a640038003a82051181d02420c4281500063d8903d0140111936701ee1d8c8130260000080a89e0100401c04c1ec2807e0fe2042d81502ca041aa23, 0xa41b8020070e01ac0b80811a230020003e68d82717a73c8485f008000818fe05600e00000a8106a0541f0294d81c03580400002a2798f0de0f4022326ce0203f881446074090073aa061c39d40a420cc800310a00c0018f, 0xee9b0038891160ac0407011805c468040000040fb963b8c883302905401c0000189e0a00a2326ce7bd9383f6241480c1d503e7b9408350761403f0430080b81f00708a0a83904200800000c4f050051193673dec9c1fb12, 0x1600c0037668a6b405800002134ea8180101f82800b06aa0432932024020002085da0480020847202c000010307544004307c0200003301601c0000101513c018280288c9b39ef0dc07c07b2707e7b9891d570e1480207f, 0x684d182605859201c00067310d0803000050c4d1900400002801a4270ce20068414647a4138282f8a5c1ea826bf1441136f6e06e00180000202a2780f0060a00fa320287bc0200600e0d0043663d677517b4c4a268d41038, 0x6771191634433801c040000589b40380001513d2100404e8c80a3670080000080a48401001b3b2fc01cd345100800000b8870c90801b1567602a2797e00cd9c0399d330d7c038006de01c04819010c9c038000589ac04000, 0x406583634536001c0000101513c01b150087542880869809d1933b3ac0fd9519062ccace28090000040544f04e0511900362a010ea85148a020c019645ec482f3453426c1bb0480100000080a89e09c0a00362a010eaa45, 0x3aa1440380845ed31411a60060000080a0107a401b156767581fb2a320c59959c50100000080362a010eab3b014d98338460401b0e1b9638ae158b1dc3200300400000202a2780362a010ea85104e0500434c01201db3344, 0x3405803818034000030170280680000809c06000007024058000080a0050000120c4048000130940480001000e1400900001c018250100000100464ed300800700000c0d80400000c010020000040544f0069158a804, 0x3206555f80d00000c038010160280200c3ad0a2128313d2718f739638a0359dabf4921040899501a0000180a01a01c0600b3ac7b9cb1c5728774e342884a0c5411e93205f988b5f8a2760cb00681cd89b3b777006c00f00d, 0x35c538070053205f99cb4236a0100000100601c05804014030f49d601ac40eeb2a08274cc785d72b0a21283157e038ea183638038000070020080180b008030051d685109418a823d2035953256a063c209a80ea74d8e011, 0x1663d91339348185a880b0000240600a0060200080700874cbf45100c6419532b38cc41b81dc3606bdbc00b0000040580400e00c0500c0047a4eb42884a0c54100d620774f5b2a64ad402e98f07a1041b83a6ec74dcd85f, 0x2fcd7e28806016d983600d3607b9c280e080d7402800344691bb80e00000c0480401401c040020185fa28806320015893660d863cd81ee656100e2b5d6e06680680000e00c05004004030048082fd1440334e320014e9b67, 0x20000180c01460c0180000601802322006000008033d400c000050080294b00300000c00b670020000080a07a00400005002cec0080000e00ce98030000180231200e0000280a492018000030120280380401802001005]
private def c_0_3 : List Nat := [0x40060080086100200000809010d380080000a0080333500400001808012d44018000060100135d008000008098a20100000101401006297]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 946323 1685152 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1545 93 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1685152 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 510752) = true := by decide
private def ptags_1 : List Nat := [0x5e4710005a4710005e27101c02d28b, 0x5e871000568710005e671000526710, 0x5e4810005a4810005e2810005aa710, 0x5e881000568810005e681000566810, 0x5e4910005a4910005e2910005aa810, 0x568910005e69100056691000526910, 0x5e931000569310005aa910005e8910, 0x5e8618005e4618005a4618005e2618, 0x5e4818005a4818005e2818005aa618, 0x5aa818005e88180056881800566818, 0x566918005e4918005a4918005e2918, 0x569318005aa918005e891800568918, 0x5e4520005a4520005e2520005e9318, 0x5e2720005aa520005e8520005e6520, 0x566920005e2920005aa72000566720, 0x5a4628005e2628005aa92000568920, 0x5e862800568628005e6628005e4628, 0x566828005e4828005e2828005aa628, 0x5aa828005e882800568828005e6828, 0x5a4730005e2730005e932800569328, 0x5e873000568730005e6730005e4730, 0x569338005e933000569330005aa730, 0x569348005e934000569340005e9338, 0x89462010b90620108906201005e9348, 0xa44620109c462010b9462010a146201, 0xb9882010a9882010bd462010ac46201, 0xa44a20109c4a2010bd882010bd48201, 0xbd8a2010bd4a2010b44a2010ac4a201, 0xbd4c2010b44c2010a44c20109c4c201, 0xaca22010a4a220109ca22010bd8c201, 0xbd883010bd483010b5222010b4e2201, 0xbd4a3010b9ca3010a1ca301091ca301, 0xa48e30109c8e3010b44e3010bd8a301, 0xbd4e3010b50e3010b4ce3010ac8e301, 0xaca23010a4a230109ca23010bd8e301, 0xba0c4010920c4010b5223010b4e2301, 0x9c904010bd8c4010bd4c4010ac8c401, 0xbd504010b5104010b4d04010a490401, 0xa24e50109a4e5010924e5010bd90401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb4d25010bd4e5010ac8e5010a48e501, 0x9ca25010bd925010bd525010b512501, 0xb5225010b4e25010aca25010a4a2501, 0xac906010ba506010b25060109250601, 0x9c926010b4526010b5106010b4d0601, 0xbd926010bd526010ac926010a492601, 0xb4e26010aca26010a4a260109ca2601, 0xba507010b250701092507010b522601, 0xb4d07010ac907010a49070109c90701, 0x9c927010bd907010bd507010b510701, 0xb5127010b4d27010ac927010a492701, 0xaca27010a4a270109ca27010bd92701, 0xa49280109c928010b5227010b4e2701, 0xbd528010b5128010b4d28010ac92801, 0xaca28010a4a280109ca28010bd92801, 0xb4e29010aca29010a4a290109ca2901, 0x240000000c000000040b522901, 0x64000000540000003c00000034, 0xb40000009c000000840000006c, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x33400000204000001f4000001dc, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x774000005fc000005ec000005d4, 0x9cc000009b4000009a400000994, 0xa1c000009fc000009f4000009e4, 0xab400000a5400000a4400000a2c, 0xcdc00000cd400000bb400000abc, 0xdd400000d0c00000cfc00000ce4]
private def c_1_0 : List Nat := [0x3d070ec002f9a03e5e000082412001d8ee780d84800027117814007e42212020100014021c13cd0020000a12020047210fd7e3ba3a0a2f9a03a0a004722c0a093001400190ed3f1d, 0x8bc7648301b2510faf03c7c46a38607b32845b0c304a788037402f4e4070c33030002a11142bd002f17a575e00014e37236800da6db70b4780004828760983016d93b8000479, 0x510b47455490b4002d439619686160b4003016a199858168008a37492f40012020e0a2684f000f0e56d0608ca74f2e03c8d470c0627b401f06e180007d781e3e2351c303da006e9e, 0x53ae0807d002288c3f4822800124f9fc281d34228008a45a30608700048bc143b1dc26780c2190c0043241804f4300014464fa9d3c4f5c078802d112351c314300170a73e2f500a6, 0x3e800240a011f50c8777bc0bcf10a1d8eef27984c30180000814123ec5214da85c55cb0c86c3a1e8a88446251302144d08600048148643b69cae673ba1149e279f4d0900a1d88c13, 0x21455f17310885600090280418191f4705815010a2f3313c856f157890f02277bc0540005395b4182c219a2d2411643c2a8eacc540009008065039a1800ce67b40b0580027cfe2b, 0x68b48b22b00028651d4fb75bc5d15000041205060642a43b69ca2b1c4753e7f0a07504133c9e8e0750d9bce8450c001c0e12ea08000a0900854876d39430328a46cb1158d4747719, 0x2c07c00020f978ec1872af1b4870f218ca8828a68824040a18008944025100046a3860860007d0eda0eb943e0028178d05f43b683ae52f00014120c0a87058021445603281d4a000, 0x10a445188b8fc00b95d2ecac2e0004814320fa40d046061e04e000c0fd72ba2b87c000209060a05e0fa4018be3c0108c7f4f8884e640c841a8180009c5cd4138003e861f9fc9e51, 0x9008b43f01b28ac0f0d185ac310b18c2c000119cca2117ab8ac000116874513499cca55132c4c8570cad4a200010241e7a2880130c61d140008d470c47e004f8fd0e7d122b44800, 0x1d28c6e5101b287c5e6b934b8a41f0014a5e2e121485e001d8e0510004848871f9f55a234cb1ca0904f968a2a3250586e5e1f32806763805800d652974bc0001058f476079a42c00, 0x900c349a570cc8a912f00024871fab44651019a440562f068a200652d8aab21014cfc200004806875688c9a69652d8aa43591a400560d35d485c3480004793d1d8366930800249f, 0x6eb79be5c1000024181227d0e3f3eab45423482658e500b0f8c2031028c12672aac8ae535a324ba160021c7ead11944acb622ac88620100010ead11958bc5600008bc793d06cbc00, 0x1c240187811020c831318181cc10f800240c0202020c20400014161907d2068231e046770b0002418568a818681180024024f859b42972881041d0a04cf27a3a9c03674379142c00, 0x4bb5c7a240002824270b188fe1817010b04f1c240180607304460001028302e13858461d27bbde6f0793c42c0005048041f340e0b02b019e4f4703a86ce86f2288c000a090080858, 0x73ba5d48f75bb0220005048042313858fe18171880858278e1200c56850ec135c29cf08f0421dde64783c5e4f47abd9eef87cbe9f633318c0f6654011560b708890b4966b0f02200, 0x478ccf8232288500230002824270b1fcc41817010b04f1c24018c12cbb4228456850ec1353a3c66c2582484c85400e4989611800141213858c47f0c0b80858278e1200c3c045b4e6, 0x60965842316a8442b04912900a2140e57e961d08c000a0909c2c7f0c0b8c4042c13c7090062b4287609ae14e4510a004200050484e163f8605c62021609e38480315a143b04d70a7, 0x582dd24251220098110002824270b1fcc41817010b04f1c24018232db08b2765684c282d5008560b74912100a2142fc483a13000141213858c4760c1fc5c042c13c7090062b42614, 0x5804118085800180505a0016000444221002a152aa268840016053fc300008809fc16000282418138b82c623f9d808581c13d200c56a3c28135388cb6c22c899da33089f10621, 0x3321065d163253a072a1c80c000c0089e52031c40c0001044daa7530684a00091d8281353890000a0c084223811a409e2e5e10156ac2688c001208808080c041b09a6b030398223, 0x8808080c041b0964e611acb20e60810000a0c0842416311fcec041c019200c5f05026245c1005c8f8141e0706824140c0009044302101188fe2336a000876278b97840408784825, 0x2b911586c049201eb1048008a374883c0011011b4100f6b8240011011b4121a4e820000a0c05842121740a070482c18ecad4785027076680c0e0005084303802240824f170100012, 0x11045d0281c120b06021d980145682d32c72800e0e095a15c84b5559ac326c079b4100d6b020000f252c81e00050602c210904404411740a070482c18ec03838515a0b2e85d6a6b, 0x27254d60e4a05d701310351a6010700024140bb4c2e00108cc80930780022ab561381a000930120140482c0021090108207061dd800804820000a1db75bc5d0480014180b0842411, 0x1a010100b060d49294038004211010480808058300e0d201d81e93071b0201c4a9ac929400ae028196a00400120504c40d469804020010844041205020080b0601c1a404983cec4b, 0x3a8e026be6a00c2a894d8bc0ad5629301000052e1043b03800421109058143b04a0a04131701008007e9b8e640020000411108480808058300234039ac386c258d92a01000484201, 0x982012036000c002109028301101018025f1c0d11e4106900ea0709af806892d92da66c0a86d3866028bd88d51400c000a0c084041109018026b2f8d12a363606ccc6d479041a40, 0x308dc04000c028700402810009f600140a000080c4247111e00a0008808c00300060142103004be341c0118047018d4929400800141801044421235818025f1c0d01a8f20900ea07, 0x601010482601000040882008000220018000801018a4020002818080400010021f3401000030088422020eaf05c41202ad5825268180004010080002089e4f41b369d8dc6a]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 510752 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 150 54 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 510752 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 2081952) = true := by decide
private def ptags_2 : List Nat := [0x5e6c50005e4c50005e2c50005e4b50, 0x5ed550005e9350005eb250005ed150, 0x5e2e5800526d5800564d58005e2d58, 0x526f60005e9358005eb258005e4e58, 0x5e9360005ed160005e5060005e3060, 0x526f68005e4f6800564f68005e2f68, 0x5eb268005e506800565068005e3068, 0x5e4f7000564f70005e2f70005e9368, 0x5e507000565070005e307000526f70, 0x5eb278005e9370005eb270005ed170, 0x6a1820005a1820003a182005e9378, 0x6b2820005b2820003b28200043982, 0x5cb82000543820004c38200043a82, 0x3b28a0004390a0006540200064c02, 0x5438a0004c38a00043a8a0006b28a, 0x439920006a1920005d38a0005cb8a, 0x43a1a00064c12000543920004c392, 0x5d39a0005cb9a0005439a0004c39a, 0x6542200064c220005d3a20005cba2, 0x5cbaa000543aa0004c3aa00043b2a, 0x101c0000100400000ff40005d3aa, 0x112c000011140000110400001024, 0x13340000132c0000132400001134, 0x1364000013540000134c00001344, 0x13b4000013a40000139400001374, 0x165c000013e4000013d4000013bc, 0x18740000169c0000169400001674, 0x18a4000018940000188c0000187c, 0x19a40000199c000019940000198c, 0x19b4]
private def c_2_0 : List Nat := [0xa14032661c3806ad83b5009eb574e0129e4e02ca597313a500906d972ede0fb20120c73640241ae4680ad5ec00889a4ca4f5c057b112cc4, 0x26081008b18e8828fd64004080458c744140900980d8b440058fc2830e101070051fac261a1b408100066a2030058fc19401061140e01a87, 0x9ea5380a49c3932a107120065c891c3800e7af878e004ad735acb9390824200d9c59003245fad00ede0f7265f9222dc9000e08e479074980, 0xe1061102003631460181b48b0f806418b2b3e8d79a0058d2f2c00bac4091832006cbb02e03538b4b5680d3a1680b7754004ea2851529c04e, 0x9484180d66a7ceceb55ace02b75bcd772e0c78710a006a74f52e850a007053d7c3dca422fc500d6b6d5cbceb061c58f266cab00479061580, 0xb9c6cdbc6d28ddd2f8306017385bb36f3d7be203111630a060274f3028003103500801163083a53ac01000d4e9ea4fa3200d58a38fd349, 0x4003825670100101830014185851a103000e38082726c6800e08b4790745800ec0b990428025acaa21a1b1636cda20400dc2040076f0588, 0x80009302000870602c0102001014e7808044e580c0a05dbc1e04002a40c1009b4ead40600927061a74f04080020808025ad5c2000e0820e, 0x40428f0200301760400602f0100080c0821c04005020c48600102b90a0008304642800605395]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 946323 2081952 autsM_0 autsA_0 autsB_2 specs_2 [] 7 7 127 63 80 19 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2081952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_0 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_1 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_2 G hModel
