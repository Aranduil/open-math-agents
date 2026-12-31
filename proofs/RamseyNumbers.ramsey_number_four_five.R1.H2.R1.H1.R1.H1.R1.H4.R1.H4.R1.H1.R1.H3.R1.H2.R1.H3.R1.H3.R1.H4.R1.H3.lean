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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 480904) = true := by decide
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1014432) = true := by decide
private def ptags_0 : List Nat := [0x5a4710005647100c05528b1002b18b, 0x5e6710005a671000526710005e4710, 0x5aa710005e8710005a871000568710, 0x5e4810005a481000564810005ea710, 0x568810005e6810005a681000526810, 0x5ea810005aa810005e8810005a8810, 0x526910005e4910005a491000564910, 0x5a891000568910005e6910005a6910, 0x5ab210005ea910005aa910005e8910, 0x5ab410005e9310005a9310005eb210, 0x5e4618005a461800564618005eb410, 0x568618005e6618005a661800526618, 0x5ea618005aa618005e8618005a8618, 0x526818005e4818005a481800564818, 0x5a881800568818005e6818005a6818, 0x564918005ea818005aa818005e8818, 0x5a691800526918005e4918005a4918, 0x5e8918005a891800568918005e6918, 0x5eb218005ab218005ea918005aa918, 0x5eb418005ab418005e9318005a9318, 0x526520005e4520005a452000564520, 0x5a852000568520005e6520005a6520, 0x564720005ea520005aa520005e8520, 0x5a672000526720005e4720005a4720, 0x5e8720005a872000568720005e6720, 0x5a492000564920005ea720005aa720, 0x5e6920005a692000526920005e4920, 0x5ea920005e8920005a892000568920, 0x5e9320005a9320005eb220005ab220, 0x5a462800564628005eb420005ab420, 0x5e6628005a662800526628005e4628, 0x5aa628005e8628005a862800568628, 0x5e4828005a482800564828005ea628, 0x568828005e6828005a682800526828, 0x5ea828005aa828005e8828005a8828, 0x5e9328005a9328005eb228005ab228, 0x5a473000564730005eb428005ab428, 0x5e6730005a673000526730005e4730, 0x5aa730005e8730005a873000568730, 0x5a9330005eb230005ab230005ea730, 0x5ab238005eb430005ab430005e9330, 0x5ab438005e9338005a9338005eb238, 0x5a9340005eb240005ab240005eb438, 0x5ab248005eb440005ab440005e9340, 0x5ab448005e9348005a9348005eb248, 0xa1062010990620109106201005eb448, 0x91462010b9062010b1062010a906201, 0xb9462010b1462010a9462010a146201, 0xbd862010acc62010a48620109c86201, 0xa9882010a1882010998820109188201, 0xacc82010a4882010b9882010b188201, 0x9c8a2010ac4a2010a44a2010bd88201, 0x9c8c2010bd8a2010acca2010a48a201, 0x9ca22010bd8c2010accc2010a48c201, 0x9c883010bda22010ace22010a4a2201, 0x91ca3010bd883010acc83010a488301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xacca3010a48a30109c8a3010b9ca301, 0xacce3010a48e30109c8e3010bd8a301, 0xbda23010ace23010a4a23010bd8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xaccc4010a48c4010ba0c4010b20c401, 0xacd04010a49040109c904010bd8c401, 0x924e5010bda24010ace24010bd90401, 0xb24e5010aa4e5010a24e50109a4e501, 0xacce5010a48e50109c8e5010ba4e501, 0xacd25010a49250109c925010bd8e501, 0x9a50601092506010a4a25010bd92501, 0xba506010b2506010aa506010a250601, 0xbd906010acd06010a49060109c90601, 0xbd926010acd26010a49260109c92601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xa49270109c927010bd907010acd0701, 0xa4a270109ca27010bd927010acd2701, 0xa49280109c928010bda27010ace2701, 0xbda28010a4a28010bd928010acd2801, 0xc000000040bda29010ace2901, 0x540000003c0000003400000024, 0x94000000840000006c00000064, 0xbc000000b4000000a40000009c, 0xe4000000d4000000cc000000c4, 0x11c00000114000000f4000000ec, 0x17c000001640000014c00000134, 0x1d4000001c4000001ac00000194, 0x5740000055c0000055400000334, 0x5d4000005bc000005a40000058c, 0x604000005fc000005f4000005e4, 0x6840000066c0000062c00000624, 0x6e4000006cc000006b40000069c, 0x73c0000073400000714000006fc, 0x8bc000008a40000088c00000774, 0x91400000904000008ec000008d4, 0x944000009340000092c00000924, 0xaac000009940000095c0000094c, 0xb0c00000af400000adc00000ac4, 0xb6400000b5400000b3c00000b24, 0xbac00000b9c00000b8400000b74, 0xbec00000bd400000bbc00000bb4, 0xc4c00000c3400000c1c00000c04, 0xdd400000c8c00000c8400000c64, 0xe2400000e0c00000df400000ddc, 0xe6400000e5400000e4c00000e3c, 0xe8400000e7c00000e7400000e6c, 0xf1c00000f0400000eec00000e94, 0xf7c00000f6400000f4c00000f34, 0xfbc00000fb400000f94]
private def c_0_0 : List Nat := [0xad56eb9005e579a3abb00dec322b1079ab19851eb660089c603a2ca2b5632d1851eb6400d76c231b1000af5fb000351aaa0d780058d46aa875c00ce67b3c005b5035a006c3644fac, 0xad56eb9005e579a1ab265806f61b13536a2968b54f5b60030d73b4396d401227b1145f196b27f680013eb3137bb6d5aab4b9c4e6773c9f4ff5b94d168f49a5d369f51a9d555eb159, 0xd56ac6e3625e572d97cc667379ecfec7642ba2b576cd118a8940a52f2e1c6fd2b9cdf1b2006cf6db6006b3137bb6d5aab4b9c4e6773c9f4ff5b94d168f49a5d369f51a9d555eb159, 0x9dcf27d3fd6e5345a3d26974da7d46a755ab258db6429132e770717aec801b717305864bdc001a8d64f6dc01acc4deedb56aad2e71399dcf27d3fd6d068794d168f49a5d369f51a9, 0xd6626f76dab55697389ccee793e9feb417b9ddef1c45e7b05a3e21104351a8f696e4009517b5378001482f74e2dd80120d2496e8019f60939d6c205ee401acc4deedb56aad2e7139, 0x84924d653e06fb8200913d8427951c6b80007ac4ce25d222e64c49df6fc003a1fcc77c0013c75d7bd9141509bd00474524510c9d4dbd1d05a21114b6f401b49314d0709de8004c29, 0x9ccee793e9feb72995cb65f3199cde785226dc3049db9deefc73c1e1944e4be7c8f8682f8bf0400b9640d1f253829288bbee170c012f98aa9052681a938400149c4ba525cb219904, 0x2817548ec6481f90000f14d1dc5e3211ec7c3cc678e000f43094235f718010f979e426f6e280182c227710019f61138a0e1742391b05849214d28e180364bcd6626f76dab5569738, 0xca68b47a4d2e9b4fa8d4ea949ca616af97cc00626f76dab55697389ccee793e9feb7296eb7dc2e372b9932eee3ba94504777a72c01095272392944bc67940027141d9c900396124e, 0x84b90a684933d8783288f3c005241c99ea133dc439c00d989f5994aae26977bcae5b2f98cce6f3c9047c16121ee667e4ec25312251cd00426f189bddb6ad55a5ce2733b9e4fa7fad, 0xcc667379e8ee7f87c4d9c8a0a84e38035989bddb6ad55a5ce2733b9e4fa7fadd9f1c3c27e6af4a1cfe8731c7ce526cc01b313eb11c8d82f303dd00007a4fcfe78023a1e244a14dce, 0xbddb6ad55a5ce2733b9e4fa7fad2989f8ac20f13dc6be2e73fa2009141430847a43d27cf006b3137bb6d5aab4b9c4e6773c9f4ff5a515f38c1a5ce3f3401acca557134bbde572d97, 0x471349ec17408e3a84913d83c793e46446005e2397ce3d6626f76dab55697389ccee793e9feb4a65ce8f3d08237b748f3d31180172f414a8dabd3002a9052681a93a4005e23b5989, 0x9f4ff5b94d168f49a5d369f51a9d56572d97cc667379e11e7f574125d0fa2d149241c6d0853a1481e224a8460029a128af63cf4401acc4deedb56aad2e71399dcf27d3fd6af18453, 0xd92f382c22873573d4ea8376400e230811c9ea80365c1e230979acc4deedb56aad2e71399dcf27d3fd688f8f05e87183db3e543e5e523c049ebd4006b3137bb6d5aab4b9c4e6773c, 0x26b0b3fabbba96eae33b94504f4eb0035989bddb6ad55a5ce2733b9e4fa7fadca5badf70b8dcae7d4cfeaeeea5bab8cee51413d3ac0060821d8ea52f50004b27b0b9a0011b978200, 0x1f4aeb97a061faf639a85f1d7007375994c4d2ef755b6d5b45a3d26974da7d46a75595cb65f3199cde7af1d6eb0035989bddb6ad55a5ce2733b9e4fa7fadca5badf70b8dcae7d6, 0xeb8035989bddb6ad55a5ce2733b9e4fa7fadca68b47a4d2e9b4fa8d4eaaaf58acd6ab75ce0f37ad005e579a2a52f6ae8236b038e8761b1357aeb826bb010d4ec70401456ab40f5d8, 0xd6ecb8229136e3ae4b5e13c17da75b894bdb6940d1e4986c4c42158ff68002928a3590773ec68422086f6c00bc477649ebe71837b400616efb200dd89f76005f2e4a2715e3d75636, 0xd369f51a9d56cb8229136e3ae4b27af3b4e529ee9c40aedf704220956c80016424c3b80014a39a5c07b358f9db006b32989a5deeab6dab68b47a4d2e9b4fa8d4eaa71399dcf27d3f, 0x9feb45227dc324e2525c92c9ec1de976090922124a7beda6d001acc4deedb56aad2e71399dcf27d3fd68a44eb9dc1c593d7006b3137bb6d5aab4b9c4e6773c9f4ff5b94d168f49a5, 0x24c0e41c04143f68003ba4e07c0000a75989bddb6ad55a5ce2733b9e4fa7fadd909f70c938b2368e529a3b80d24221fb91d97884ba44956d001b6d6626f76dab55697389ccee793e, 0xab55697389ccee793e9feb579b4e6f0585d6e271c9c23e8415d01ed9f2a1e523c32446005e6cb5989bddb6ad55a5ce2733b9e4fa7fad1489fafb86093d927129323680b75a94bb04, 0xa5def2b96cbe63339bcf67edb56d168f49a5d369f51a9d55e3adb4e5003137bb6d5aab4b9c4e6773c9f4ff5b94b75bee171b95cf5777e58deeaa42e24e4cf4556d001b2d6626f76d, 0xa0d0cbc365c2f4aeb9d8759aa7d7a061ecfd509cdf1b00025456f66484d56737e75800bd5292dc6b82b8db60c9899ccdcc6ec255ecab7a3f0faad88ec001b21192fafc1d6652ab89, 0x5d14b6200d6653134bbdd56db56d168f49a5d369f51a9d56572d97cc667379ed908f3fab258dbafc11bec795b652ec011c91180097d752b8f5989bddb6ad55a5ce2733b9e4fa7fad, 0xad56eb8bf5d6c4e3005e57b5760b0d8b64a5e08d5e9ca1489d98d02aec800d5688c0b0b8e500172e314a45a3c1006b3137bb6d5aab4b9c4e6773c9f4ff5abad8c00baeddb6c800bf, 0x7eaaba7da1489987bcdb001aad11915d71da006b3137bb6d5aab4b9c4e6773c9f4ff5a712ef05c9d6006b3137bb6d5aab4b9c4e6773c9f4ff5b94d168f49a5d369f51a9d555eb159, 0x6b3137bb6d5aab4b9c4e6773c9f4ff5aa52f37ce3d62e8d5c8f4e572801b2d6626f76dab55697389ccee793e9feb729a2d1e934ba6d3ea353aa802f36dab260dd4a5e71bd92bd6, 0xcb65f3199cde7b3e23d94e2733b9e4fa7fadabd62b35aadd72bdb6b0586c5ca14899a1dae5003b45e6f9c4bacc72157b40076b94badf3915999da0034794ed72a912490684200fca, 0xbddb6ad55a5ce2733b9e4fa7fadca6572d97cc667379e28b8d7c5c06034531dcff0dc9c4d9f3a541de1801cae92f149bfda006b32989a5deeab6dab68b47a4d2e9b4fa8d4eab5795, 0xd2e9b4fa8d4eab86b914ecc1bd5d5f2f6600e1ae453b6bc6cb5994c4d2ef755b6d5b45a3d26974da7d46a755c7da71185d02738dd00ce7b90901ed9cc25e3d4349b6600db6cb5989, 0x5202a3f0290223860011eb3137bb6d5aab4b9c4e6773c9f4ff5b94d168f49a5d369f51a9d56572d97cc667379ecfeae8343e5747b5b3266d801b6bc6b32989a5deeab6dab68b47a4, 0x6d97823d96b32955c4d2ef795cb65f3199cde7b66506109983c3dcee400261494386d2e3c8a0a3a0b24108e297cc014b29570c004a22c0f7dc252499c886e38011c8d82c24424a, 0x9dcf27d3fd694f731d423d8f3d9e509c10d57549cfe9b21c0b9c005e1e51cc16a0b4f8d5690a79400db2f047acc4deedb56aad2e71399dcf27d3fd6ee787b900768a6df29175c9c3, 0xeb21e9320c72800d4d79ec52d2d7803731ddb2f047b2d6626f76dab55697389ccee793e9feb4a6846fbd8a4e4e748b9fdbe530b94000387a4fcf006d979acc4deedb56aad2e7139, 0xab5b6f7899c4e6773c9f4ff5a23d96d979b9e56cca0c27589816c1de88c01b98eed97823d96b3137bb6d5aab4b9c4e6773c9f4ff5bca72ba51a5241b7dea723c6bc4e086ac9d441e, 0xab55697389ccee793e9feb447b2e25068794cae5b2f98cce6f3d9fabd62b35aadd72bcd1b0586c4d4ec6cc00d8c4deedb56aad2e71399dcf27d3fd6aed80536834521b2006b29755, 0xcf4773ec1273ac14e44694906d27a9ef6fb3003632989a5deeab6dab68b47a4d2e9b4fa8d4eaa71399dcf27d3fd6e572d97cc667379e11ecb899fd7328bdb3bc6d364006c626f76d, 0x9c4e6773c9f4ff5a23da3076c45dc9451ac85cb90ee4a5243f7dd2906e400d25f71f720091414a6846543cf3b600363137bb6d5aab4b9c4e6773c9f4ff5bb1146532b96cbe63339b, 0xdc8bd945eda8a17ed73decc00c35b8a17eba2aee400d8c4deedb56aad2e71399dcf27d3fd688f6228d9ee4bccade30d824cd9802f0d8ca626977baadb6ada2d1e934ba6d3ea353aa, 0xa5ce2733b9e4fa7fad11ecd76c0621c8a62866340adb3003632989a5deeab6dab68b47a4d2e9b4fa8d4eaa71399dcf27d3fd6d5eb159ad56eb823d9c01795e686ac6e4cb0586c4d4, 0xd26974da7d46a755389ccee793e9feb446722f14f6db46091773bd17c4074397ac98bbbd006d88ad7142e77e4a1cefb85bd006e05c286a34cf1b9002ed8053da801b189bddb6ad55, 0xb85c6e57311ef595be60eaeee2cbaef40023deb2b65b36c626f76dab55697389ccee793e9feb7782fdb3508a794fc41ac3a1c8a1fad3296f80178d96cdb194c4d2ef755b6d5b45a3, 0x9ccee793e9feb76bbdca6572d97cc667379ecfb049ceb8eecb67b9df02b7e5241bd7720084c114e4493efc00d36494b7c00bc3632989a5deeab6dab68b47a4d2e9b4fa8d4eaadd6f, 0x1b9ee4cf52eefc00bb650dc5e7c7eadd86551434f7a006c626f76dab55697389ccee793e9feb72995cb65f3199cde7847b5dee7d83b929b285e796a6e400236c626f76dab5569738, 0x6c89b640011b629755ab5b6f789ca55e71a2ac4e747599de92b53cd2d6e7da6ae4ff4fadd46a755b2d9ee600bcaf343564b1b582c3626a6f4e45e5c8a37e563e2ddae2e6800180d3, 0x314e50f6808da2d5481fd410a6b87639133604954fcdc8021ebc6808c6db368b55207f5042a26d70eecc00bc25b14e4d01189b670a0e42e347f5035f66002b1f1bcd7176cc00db, 0xe5076391336049e5b3001fd44d7e5001a0d58d0738e007a3e1566c9170800d068c2c39b9004018a5e3943d78d011ecf72265fae9885d1b9324526556f61456433f36600229b1bdbd, 0xaf62697389ccee793e9feb60160b0d897995cb65f3199cde7b41a13917b66c0829337b0a8cefc4cd16a9eb6600dfb4c6caa432e9f855df80200d011c3d8a722f6ce33b9e171cfea2, 0xadd72bd89a5ce2733b9e4fa7fad80582c36268b54fea3508ca32b8e5335a658e50003bbf3f24626be0905e2fca000761b0422a900eecdf80046d0d9652db7baad5aaf58acd6ab75c, 0x2a8bdbdce002f047b35d931a1b2c4deedb56aad2e71399dcf27d3fd6c032995cb65f3199cde7b41a11bee51e9171ba14a459173800bc11ecd764c653436594b6deeab56abd62b35a, 0xb16cd76ca1b9339426669779cbf698da4ca571a4b730a8c9f2c00011b436589bddb6ad55a5ce2733b9e4fa7fadd9f284ccd38af1764c65652af58acd6ab75caf402c161b173a1519, 0xaad2e71399dcf27d3fd694d9479476d45ea13e3a1ab1ae3c30681f645840023686cb137bb6d5aab4b9c4e6773c9f4ff5b94cae5b2f98cce6f3d57ac566b55bae401795ed05834361, 0x4dc53400011b436589bddb6ad55a5ce2733b9e4fa7fadb06d6f194b75bee171b95cca68e65334f27187dd6ef618cf1cfea31938990c204a6dc703db12ac400b008da1b2c4deedb56, 0x9e4fa7fadd8d8b7cd346948f0cd39681402e3db5635c774430661f645880023686cb137bb6d5aab4b9c4e6773c9f4ff5b60b134ca4cd396f8f10fd8c678e7e510c5c4f47c709566c, 0xbba8540c265140e4b9d9bd23d187ac4c7a521148018997247c8f7700049071e9881c45048f00156aa8c6cc004e2837b4200cfeaf97b452e80016011b436589bddb6ad55a5ce2733b, 0xcfefa3c001524dc7be003d0ee2627141bcb971c7818937aee4a46184c78019f753089db900342c42611ecb137bb6d5aab4b9c4e6773c9f4ff5b60dade3296eb7dc2e372b9c3eead5, 0x639402ede7a9ce3c00685884c23d9626f76dab55697389ccee793e9feb6c1b5ca68b47a4d2e9b4fa8d4eab2b96cbe63339bcf32a3d1dd5cbcbcc209721ea528f0004db37a1de3cc2, 0x63d80f16111ecb137bb6d5aab4b9c4e6773c9f4ff5bb5160bd84506f1d0e6fd55c752bccb0802c377685884c23d9626f76dab55697389ccee793e9feb6c1b58f0b13e2f50b09e8c8, 0xdb47800d0b109847b2c4deedb56aad2e71399dcf27d3fd6d836b78ca68b47a4d2e9b4fa8d4eab2b96cbe63339bcf47940c7b0b28e9a16167f685e8f002c5778f27990f40bb404ca0, 0xd3ea353aabc681845029ef6131e2920e32f53c58400d0b109847b2c4deedb56aad2e71399dcf27d3fd6d836b94cae5b2f98cce6f3d778f144e4ca1628584c72838cb862dcca13048, 0xd5582f1389ccee793e9feb76ba0616d891a1b0b2864d563c44f2731ec25fa83b080046d0d9626f76dab55697389ccee793e9feb6c1b6dad884d94cae5b2f98cce6f3da2d1e934ba6, 0xca6572d97cc667379ed168f49a5d369f51a9d55e340c22817148a55ced8916187cc1263d7a4982f7700342c42611ecb2955c4d2ef795cb65f3199cde7adb56d168f49a5d369f51a9, 0x9feb6c1b5b109b2995cb65f3199cde7b45a3d26974da7d46a75578d0308a17771f24a28d4701d73bf824784519e046eee0011b436589bddb6ad55a5ce2733b9e4fa7fadb06d6c426, 0xcae5b2f98cce6f3da2d1e934ba6d3ea353aabc6818450bbc77720711685736130b28649d63bd0e61755bf6c200719451a825cc1240221100046d0d9626f76dab55697389ccee793e, 0x908880162684783a2611ecb137bb6d5aab4b9c4e6773c9f4ff5b60da944e4ca50b5458c2282f9c60c2e486091d41c780023686cb137bb6d5aab4b9c4e6773c9f4ff5b60b16d44d94, 0x8da1b2a5d56ad6dbde272995cb4e345979ce8f313bd266679a5cdcfb4d9e9fe9f5ba8d4eaac178dad884da061142ef1ddc81c4561289ca3cbe650c9aac74f98a506d8dc483a17, 0xbc0021f1d49a96c3624942c912a912d11912bb802c30982a44910bb10011a8e84d840022ce3423cda1309db7600008b38d012095b71e0052ef623680026f89ca6573799cb6632e23, 0x1409c221230d7d7707e8a43780ee824f6152de00050110917c4e6183e421dbc6811a8e724248ea752ca3440090c0214a59367a16485a4166287d0001208f84e78008255c024ca5, 0x27141df78cdc0006a55f4bac57711a49b70b081224423003bc459cd066d532c9408db62561af8108d93c11659b004dc459c975857c256de272995cde672d98cbe6c000352afac3a0, 0x9fd0a8919735168da0a412a951255f499e0017e6e150c8c92b411900254f305d00003a459566c0022ce342f0db122f9b577135e00022ce3404abe6d5dc4f78002e17a57bb800459c, 0x751399e0011de09822ce341b4cf13ae17b77313acb8a5cf71a0b220822827307d4bcd4230008b38d06d08ef04c774de71396d89970bdbb9d8c4cf653ae74342e296772ecf4f27b3e, 0x1a4023aeb082a62961cf71b4000522a1d7190008b38d08f36846a4541963b2867b6d74108cc88917875930460033021fa3675ba89d19004a23a22ce3423cda0383e4e1d59cc86eeb, 0x132e17a59264654a93cf416130f252441f0c9087744008f08d724c28465903411671a0da13ae17ba052a4f3d0f083da28590f71a130a46e80011e11ae4a022ce341b4275e93232c8, 0x41412404a5a2e6517853f27440071c0c95a00008b38d08f36846c85c8d098508ce81b6ca132e17a59d14023aeb07aa6439e82d843a4a8608c011e11ae59034d0328a022ce341b4db, 0xd2925c822ce3423cdad323e4ebd030180022ce3423cda24875c8db4789d7ba6004860883d28023b0011c791a828239240495a2e6517853f27480082c8909a30047600238f6811b61, 0x8546cf67b0008b38d08f3680adb13450649563c3cec0f7ee9801047211e051f2b8f478c7190c631a40008e011dd168f49a671e8800238047745a3d240c985075a9e1006d3002011d, 0x282f6ee9164411c83419926403e1fc63480011671a11e6d6880adb1308d7cb9bc7254fa446a44b50b246987a7b07a2e1f204a9b594fb391ec008d48c2c459c68479b5217a8756880, 0x98077470ad1003442311671a11e6d015b6263d94170bdd240f4c8f2c4214fa79083c248987cbe609535329f45e3d8011e22ce3423cda0ead2151f44bd4fc788d69c0104721274c00, 0x81e98f6003dd8a12e482478a0475f585250bd1000f6238f688a0beb0a46c50b244aa44b446482c4003d88ec0bd48b8e07a09512569a2d1002452a8288b38d08f36970bdcf16114ba, 0x5cde09400b02f570238f58aee9264414687d254807e887b444de4a005817ab83d88c459c68479b503d041644901fa2a10075336e3e10099b65efc355880023b01eec509d12f524e3, 0x251ec459c68479b4070436d68003d88ec022ce3423cda2514392be5c81d4cdbb14089105912391810804821e6d5a2518f1c1912800914915d7f056392064318f8f47918b10023c4a, 0x252d392b8b1132f00467c75d4633203dfa3f1d494460011ad39362265817ab8251ec459c68479b4db02c023b270807a283475b20c664bbae9fb0384125069086de0011e5cde2c400, 0xce34168db02c74f6cf7592d74bf2c33c0063322e9fa4b553aa4a39678004622ce3423cda024764e0f0e9ee641e59aee50645a0023b00118882084601ec00bb601649400b0088467b, 0x11671a11e6d39521010f488207b45292612a5933c0023b02e17a4a0339520928401800cfb1580459c68479b405804764e7bd287965149426e349f645de0708030180162b02f57022, 0x8f3680c0872a4921628269a181e59488208a9833c01190392d74bf2c2d00023b02e17a4ab108b38d08f3680ccf52aa6011d939edd7280f12d65a5992d106bf030000c23b02e17a4a, 0x8642893c5d2ad0001e0ecaaf000b108ec0b85e928459c68479b406042d1da4b7296192333f320c4eb2e5e02013454c25efa354bc0126912247d11892d6f000b02f446b82508b38d0, 0x6492c667e75b21286d8d4bc01605e88d704a11671a11e6d01810e5492d20690b13b59e49954843cb544c2a61a567802c0bd5c08c9422ce3423cda03021ca5949242c4b476b3e5f78, 0x5f926f0b536c89901019c3e389f030000ccf535817ab811928459c68479b40872965211f45489ec1e3fc2a3479bc0000ccf5308b38d08f3680f605e88d704a0439524b481d88b0ba, 0x72a4124be27919db03862903c7b9133c000611d80459c68479b4db5db0094904931d7c302791991038619886ed7081d680011d80459c68479b4b85ed8894060439524b481b3c0f2f, 0x6415ceabe6f93d9e000308c459c68479b4b467cbc0a0887c024e7b0f2c8873270ba906901b3a5680011671a11e6d33c0a08804764e7b0f2ca29323ca0e1b2f000184622ce3423cda, 0x5a018476011671a11e6d33dca90492f89eed97c883d0103a9974bf8f96112c73f9fa30cf0008d9ee55a088208a984bc00b40308ec022ce3423cda028224e7b9407a289b63c68c89f, 0x2d20423b047936c78d1913edf641d59e000308ec11e5a33d76c02524124c75f1fc604f644a1da668440d4e708fc5114b40008d9ec049240459c6836d691e6d0100f28842a25000, 0xb008b38d06708e3cda784de71399d4ee793d9f4fd9f1a029ee4f140f33c00b48588d811a4746800b4812a606a7844797d0b0308ec0bb606d4c856a031db89b180b590f23821e291a, 0x1181a3d0b72a397c4f76aa14d2db008b38d0673c26f389ccea773c9ecfa7f036d36d77b502502851d93d13460f0ed14e1136427a34005a4080ca953b3c9a4f7633c00b4812a54f2d, 0x783b66f38532a2732d81cea773c9ecfa7f1a9470c0940a12ea8863a2d198e79a40c294c8d1840e0f63800169026788c0d1e85b951cbe27bb54c22ce341b51d93e8c3d28002d204cf, 0x11815cab44701b38d08f36a408c9107a14ce27ae4b6f63e20636cf0023174bf2d22d908040c619c0038018471e5f13c8ced81a916800b008b38d05a3380c238f40a16cf72a397c4f, 0xd291d64ed938221400380184622ce3423cda02b95688e67bb48f2a90c103cb545c2a62866780044055a08dca70ce3423cda520119eb591040268c87c9528c92e981f4cf0008808a4, 0xce3423cda67c023b0a858200ee5d1a396abe8193d74bf32a0d909c1844d8e6e5a8019e7b8ec00e00611671a11e6d49c3cb221cc9d483078d97f0b0033e3b00380184622ce3423cda, 0x45c60e0003801a3cbe819199e0011ad580bb3801ac11e801ed1cbe2340d9e66642746114639bcf6000347846b5604011cbe27c74459c6836ce0dad1bb5660793b3c00700308ec022, 0x653c6249f38000a04f7688c004d273b44400110180c00ce3423c23032d5b6bb601ec087052ad1da5b27ae40c0011671a0b56d9ec0823602ece0068f33cb6b96413c8c8172481008c, 0x2d9726f389ccea773c9ecfa7fada0550e07b6d86e452a0823160f18924ce0009be532a7bcb6672f983d803354ba6536ab56b6def134ea9d3ea550a89ec00060d4aa43045886c1e8b, 0xd868f6db678000d229523161205a8000c9247439492e1108dde709bce0073968af27429144edb73cc4cfa7fad5a106544234aece000032e9da68214a96800032925c924743972ef, 0x306c08c4878000d0e537265af09bce2733a9dcf27b3e9fc2836046242c00d1d6828baba850000c924743a5c2211bbe6f389ccea773c9ead5632046499170467b908300000197954, 0x814e890b39ac6aba1b02571b77babd6eb15aacc2c00064929a048e68885765b34ae5bcc58c18128c98d000482868c6000064724a17022443da2bc10aed885b348a190c55c8aa1600, 0x90239244d27bb14d028eb443eb96196cda278d47400064929a044f2686408b96196cce6d8d09c201363be8626064c7400bb650c87af38d0000c9247439630b2693ddeec9bce14d39, 0x9bce1c3119ca685b3a9dc7278819ebd27c5b9faee142509b58e0008ea32408e4911a3cb92dc6a4e045d2fcb51a00347ac276fb0c9d2700231951a409b5e91a00018321f68c78008c, 0x5e2e4067000170c4f7858000d0558b9491c99033d4d028fa22000003394a04e77c14852eb0c2517219333c7aab99b3c00064923a1c708042e448c902c23b1a8129b932d92bc10ead, 0x8e8000c7072c149c502112340be74290079e84af16d022e148d20967bd216327b328311a003562278573d6160049a65aacf00018e0e582940844858c01496184b3d23128124d330b, 0x5e34458295dca000d56a07c391b940014823113be6f389cc68e0e8482f8072e04b65a2cfab5b7133b9e4fa7fad2e14de91d3cca1aad90001864a1dab5031225887a3728003d99418, 0x9e1c801001d8db1d894c000ef9bce2729001ca0b8c5d6cbcf3309400260c73b1b63b12980003e2989328287679cc0011868c38533a9db6e79899f4fe5e0048379e8568e9f25079, 0x519f1aad41487177102421e441c0001a34705208846e84836604be974a0023250bb48f2a58ace3601004a120ef00b79e8568e80401379c4e406a42e2d98bad97cc196291436daf6d, 0x819409e23202c163220e06408ba6217420f14a4713ec83abec2cad57b1e2ea10080178b6e187000068d1c1482211af9d00348366040149b14b8de2b07194296aa89f2682ac100200, 0xdc8a55a34504d64448fbe9c25f658000ce53839d204a863983644951f000924739ce00072805daa40243d74c491041e2942ac0e40ce2a8000cb020471ba9f3ab20aa00031c002e3, 0x232dcfba481282708083e9e2604a324aa009568de2794a471960003005ca55259c1bb03521f196e231321263378a134b260d12592dc399f00049220e47d31248000ce5dd240950c, 0x3840dce90863988b22950fd14b2894463e99658000c012a931bab058c16452a659c07ea40239d208a843994c3a8f9b590fc1a18238ba199f0000600b94aa4b6e9c0f8b058c8a54a4, 0xd2f64291cf2241e12863e88ab370c7cbed900018f8552655002dd771c206a49732db21b73369b6260d2f74a5978b28f2cb00624f6e600004987081a919722d18fde31249b64004c, 0x2ab6c3705951c1606881b25745c19b2196000315402a40217592ba258cd90673940d9a700dc14f80003004aa4c77376a87c65c1436d90236ef7893d95400068286e5d0973369b626, 0x5b1a178edda8cc4ef5609249200032c1632a65800984b769f0007c2a93096ed2a8000c7c9715402eeaa399b4cb130697b2a822c4d21b48c0d94bb2e0d190550001802ee3e4baa8e6]
private def c_0_1 : List Nat := [0xab25b2007cb2b5e278d0000c7c5b364d2bcb09a092347cb2a1e27726bc920087b044ec26a8c61e00268b984d413c3c00063e2d97905914ab46533412468f9652882d166c8000c7c, 0x5891652450001992260538b750534e81f2511a3225e006c9556c5d5e00584e50e6d44fb8dd325c40a940000c55009f184bc5b58597032e32126d9349264304d294a343451bb62c33, 0x9c56273599dd6a795b9f5727f5d8575caa0003005b2a422930964072c0e4092673897a0a22801b2a42a80584bc5b176512f4a117630f19b359072228000cc21302983b77125f7505, 0x521559c423836522576e94578040db4caa00031c2eee7711451a0a5b34c36d9004164492463894cec928e99c00521157c015cdddca924716dc50e5da98142796b6a9755b6e272957, 0x2a8000c0122af973772ab2db2e5769c0b6415dcaa43041386d165adc449f281228000c556591572be0095ce042912d518372e449e2936c8000d6182c2484917395c000622ae57c01, 0x95486085c0bab83c097147f3cb386078000676906092a65ae17b9e2516218c90f0af5e1e000188a0300c4926c52e1a57629e9ae17ad52c289f25c00018e09220b897b21820251720, 0x142e17a59cf32a18e8d766db20003104852a498000cc25e2d852282ab34d2538297000063414a08550032c8a0172bb4ab030187984bc5b0a76a1e000188acb00b95da558180c9641, 0x87806573824884e25ead41203000183ccb2280606032e10a0b229524c52185ec4b3c8a67c323eb201800b8939736568dba052eab56b6e267f389f4e6793b498000c5c2141498cb, 0xf40dc640048000ce501a908a0147249c4bd874614c296dcb5774baadb71394abce2b139acceeb53cadcfab93faeeb4ba6964c89348c904963cad88878000626109c6ce048000c45, 0x12a45a601000a450db69def128d0f07800bc12d51b67b0f0000c1e0480d484500c0f401982af184b6298a4505d6680c00060480d48450087a06195e3096c29da878000601a900209, 0x86a9000c06995c4c9300005b57b735516cc1de1799457002451ae722800067000a9584b85eddc0a4a48ae5a7a40202400707707984bd1209522d301800024504bb806700f3097a24, 0xa94130358ac1c63f8a4c92a34552b9e31633a6d911f0c87d843f000240205610a41627713491e45003b802a53800c12454981416bc5b388a2c83e9dd49204420a2c090001960b1, 0xa9413035838ddca422b007e702ba4c4cc25c2f4088f90c20248953c7cdac87e0d0c2ca2280002dbbde24f7545e2d8a45e66a4c0006228054a098186578c25b148505e669c00006, 0x48000c8f00a9412e381bb976ca1f8d1e8675b37432752bb344c09000188a015282606b15838d70bd25240b23f843294e344c3d22e6d8fa295932478008a012f374b264711c00006, 0x22871228d49c60081a5cc85160f9019db8f130a55945700070120152af16c5edab289c504a8c982e36a8991c8d699140009008147e1c2693fa81c00138a1d41f8000245380240bd9, 0x30054a1c22d5012c05d978aedb1201034706d4841e127d184ad258422c1200a5def127b2b8008b540e0249c507795ce0dbbde24f60900018081a821c0000600a94125071939dfc9, 0x6b81000060081448040d1c2420f0e21824da69556ad6dbde52ae8dac576b35cad56c08000302402a50e131c6b945c824a6778be92a6165070000152b01765e7d184ad258422c3800, 0x53ab24a5600018d0450052eab56b6def13389fce67d3b9e07000d8d66c80a00048040a046dd2eab56b6def1394abdba7158b7ce6b3709dd6ae33caddca7d5cb9cfebb74a06c52a2b, 0xc86265d5d12fafb018b54e00020915746800018824100010120152b6e9755ab5b6f7899c4e6773c9f4ff5b412f50d76ca669312a452e9c5c74582485729145b4640f40fa8e0511, 0x1b2a97520eb100f60003100800004810adacc4deedb56aad2e71399dcf27d3fd69a2431338250e0000215b5994a5e26ad7bb6d57158bc66371d8fc86441393c94e2733b9e4fa7fad, 0xa5ce2733b9e4fa7fad34652dd6fb85c6e57300a94f776baa3e08932019f826800018ce6700482068b498000856d6626f76dab55697389ccee793e9feb4ba9464a3c00560202402a5, 0xaad2e71399dcf27d3fa0d0ef4a5a31a2914ae58db86680001af268000101256d652eab56b6def13389ccee793e9feb68343381a36345a30da914a2b000e0090215b5989bddb6ad55, 0x6a95800014a81012a52f328d0702590456f92e9c609c134000d0014a979940404a94e0df7c93128e449f04ce7000010120152914bbd68210126700002408014a97995acc4deedb56, 0xc763f219104a9727921baadbebb209a2422e4bbb09670003504e136ac5d44680015808050e6b48a5d9097400090201439ada0d0cac01529a28b47a4d2955202019dc6b97a0a2307d, 0x3c51408000081002005282408050e6b4bc562ebd4e09415a5642e46fb28f67826482071d48b464e0b710100006581ec00562ebd40204028735a5e7ee529789ab5eedb55c562f198d, 0xbdbfead57ac566b55bae578082f87aed9a09130a37009000040a1cd6d7f296dbdbfead57ac566b55bae57809b17237d1a091346982d4178bc007be23543aa25046c120020d05c943, 0x5f08c66eb5c320c40900018341a00004f6ff02d5adb7bca55c3958d6d66bf5aadd72bc0404a78f112722bc5ec22b3343027dc0240026146e0ac001891e222f000040a1cd6d7f296d, 0x4978f64f188bcacd557a7a2470001599bd72b000021a5d334825d12841c1542bb6827230429a0aeb4713d7c5e00018365d00004f6090d2e99a4112841c1542bb684e1391822c303, 0xc0d7b0583c29c362df48a509cea6081c120000b09d60a4a0011e37c3e212200036191e0000824bc050e6b6bf94b6dedff56abd62b35aadd72bc7b209c185192b40c665101b20e000, 0x922b55f158ba792a00008dc9923568ea48ec542440001280f49c5e1bc914ca8e49c000017501d82c31217800017f824bc05a5d5adb7bc4e52af7c0e562fbadacdfabf5abfd6f015c, 0x56abe2f154f2f000017021020e5ea2d400017029560a6758c47a70924459a84240407f055a00002ea268ea332392aad600000ae9be704abae32a6750ea472555a9400011ba454c97, 0x8b2699c0000a812f1691ab59c0055840d05650354d00000a95c0b45daf1d44d173ae329a43a1020e56102d680000c8d5a138b445e6c63c1aa53015221d0e0000a992eeb2693d6b24, 0x2bb6c48be6413cecdd4380002b0533ae483d5800002ce15a1d4cbc75c907a87000059c2b703a89a2e75c65348743801eafd04c84d0a500295684b4a8ad7668671a00001674555b24, 0x602310e0071c0c80cf00006801c02891b4c8039da46fb56af0000167279c078582d0a70d580000c695a00002b6aa090aeda6401ced237dab5600000b393c2b7021d60c0daa396d54, 0xcb157800030643200120a00a1cd69c9e89e5135562004aaad62f48919c81405f070b6c0028412a004e4819eb020201730d2dac4000658ac000ce4f21d74b04aaf0e4c87a03030cf, 0x7021156f48919ceca45b3751a105f300a0bc002c574d1892f148785880138339038d488068800028755a5562ba15af138a29033d6019403561a1f4724a230756a9a4ac5003d22467, 0x4e07b43aad5f24532a1352988ac8e000894813887000050eab62b8108b15e2713ca268c8174b05268d1ad44a354e026606bce00000b8109540815d80da38099d6c7323500001, 0x2388174d80031534d862800027b81a9a47295944510d10505022ba6d6e08257aa36000c75e9d8e83b1c379a200009ee07244441e04e2472c88f0094ae92e0730b198a003dac264b1, 0xeae8823175874000162aa2489c3db612f1b59409101d5d10488eb1daf9d01442b1de47442800f71b06075ac1d0000551243dc8db1024421618e1222e8181d6936000b280a15c4d1, 0x4441e04e23c23890e94280002b478a79512442ae818c83b1996ceb712e18a2672ee96c00031098a001daf9105b8139490b60000456eb5b0ec9b542e978aedb4280002c54e2a10aa0, 0x5f3206a76758ee3ef359a8236b60000568827031680350e0141c5d5cb00b61d000054af53807664b05a3c53cb681a154c9a91ca5666c88a21a21105051acb75d0b8220000bc64885, 0x81a09c16c20ae83405b5d2eab56b6def2963b5592d365b459ace0e0000538a8333201c0c06815741c20eb5c0eb2991c622f69852160e0021d681d81a7150b6070175a1c0e800021d, 0xca55c3958d6d66be72ad56eb95e022351ce43800c3c312693d8ede3a00c00c85c8cce000009ee061a5d105c15446a38aed312b68112975110220000a95ea709a2c50e110ec8a640e, 0x880006a93301034ba6d904af5402000cca94eb201a040d2e9b6412bd50220000cb00b55ab5b729570e5635b59afd6ab75caf0136aeb27685d46102000027b818440b4baad5adb7b, 0x55abe485301aa4060000abd572e0f069744170550aedb2e8620a70299d9f653000040b55ab5b729570e5635b59afad2b505ad94eb95e0f0001d2152bd64c0308c5168042e8175a1c, 0x5f05846b80880034db2b872a940070000bad0e01000f55283a427b0880e25200200c0001024b83c1a5d10466e0aa584aebe6d8940800512780866069c174e40d2035ed5138100001, 0x3e0000204082be48fb3214c0001021744a3354a762810922b646fa308cc0112641d8cd2255abdf63300010ba259104022b93e08ea8dd2b9d1b4fa0984400042ec882105129d8b6fb, 0x2791dd9025329400014fa8de2f7411d9c0b91a9f0000101c84f645020384a5d088ce410329c50f8c85ca7de235413802200009ec8a04070446703129d8b4e420d51ba5726b69d408, 0x894e2604129766410789f13cad643ecec8200004080e2e94e44103e2b648fb3194c000191be8c07c00004080e2e894347b19c8206538a1f190762d2fc82e06ea094afb4414c004d, 0x880c085389a096cb199075e29e42b2048db2b872a9400e8003a873b196065b4296934d3638290a000094c08a555a1d60194ab82a8bcd195d44db6a2d800013e2b648fb31a940003, 0x318757240233ac3e000c87daa1d0000c221d392d08b328994d56877a279449c412b5e71131a14321f6a844000155a1d2ab9759190a0092bf0c082000059c9e7a2be48634d3cca600, 0x80ce24590c4c221f7b2c4a6879905052f388aecc64862bad00004f2720680409c1a62514b54e00014091aa700032172704e0d2068040ba4a6000094d56877a279449c412b5e711, 0x7b2c4a732af9c100c7319ce58f87f06d2e056ad5adb94abd62b35aadd72bc79210aca4e90d800022b173a8560000b1742eb21000021b12bad77a10d8000c1b0d8003669212ec3600, 0x6eae2801c172ec1c9162cc884001289db42e00010ae1caa50036000880c8a7190c4c3ef658cc90e530da8d34a08dbe166738fc0828883f2e20631062fc28000080ce24590c4c221f, 0x5db1c4a276614800140204406733010864f779b1ca4250b321ec9f2100002ca5d8b09cea2900028041944c1c25642e460320005008110187d44f6640c84abb190000660398500811, 0x788406af6914813a3500004280401badc45826094bac85c8a896f15f84035322600029400e01022bb6d93048b926000280408949bab8a00705cdb5d8a098b9290008414020474232, 0x6e108001a20afc98000a01006a50810800010a010220321148c64cd08c97625642e46adc299f2483819000023570050085d0880c21a37b2c6649d37482223b2980028042e844802a, 0xd8ca420e1700ceab812b68b4e426135c0eab082084000a06c0811018c8ea65212edb6246d0980eb8e48c8000319194ea140d810225d1731c84f658cc946a18186a365a5f9ac9844, 0x642e46a03261cdb86e0db68602329c4411231c0e000140206c6521070b84a7b0880ceac75c10a06be1193153121dbee3e10593da36a10880028041ab76a8302bb1c5c4c000042804, 0xd8ca427b070945c11642e4983539b81b83875af4b0e41d9120729b0a9c060000850081b194841c2e1c2f44a11642e46aeb01930dc5d54a66450588a287600008500832908384a11, 0x5385064b059ca428004fa7a38f9370c800037999223160a2a994bb900d03a6d5c850000b6a84028000080e22f3922aa407b581b41cb90ea7d3d1c088000240233ac1c000080c2804, 0x252120e3800004a037758d40003332a8e8fc5cb781a391d30094c44246064007b450de1400004071179844c8a70a3d93f16554824a7b3687572401a381d5a51c98dbe1100445e664, 0x928ec000179c4422a94ec902832650407037758fc2200018042004af817296d96556ad57ac566b55bae5790883748d9d64f26ad4700001aa952663a3f064351c04c1acc1900002c0, 0x1eb087a0001854841660311143c71110000101ab15c3d75b898a894543548b298908000308ab15c9d4fc824a1d53a601d10792e4d4677b9000003562b960b3988fc0003562b952a7, 0x262380ccada9d1f406000073e110685810be6d0a9a0d5030180001cf84580e906858108d6d2f9a02a033549800036740c0001ab15c8945291d33120ace1a4a002a464ca080e02c37, 0x34803a6d03000f60e8e2e53c1d0e80006014eaa422ac570507b2321019c0eb150342c086d15ea8d5609dc86be989180c00656d4e8fa15000020308aa53a14212b07b232541dc43c, 0xeb1c2a16698740003008455c061dc09128a524813aac988f6461d8227054fc3b1d5f21d00184e6f91500006ac57075f86135be4121d001d8eaf9048740003088ed5c3f2045088c7, 0x1531c3a06088ee04ac5716524f64ea7e4acf6aa61d6f28a8f0e60f5d0f40003008440c3b812242abf1e3ac9641820a925bb67a7538d7150017ed386977ae2a0000c22061dc09128a, 0x722f8182a0000d58ae03289462a7c9d4e6fc1500006ac57198e8fc1500006ac570fe387b594c43a003dac238110000c22ae560ec0d024487454c71ea92409d7b198e8fc030000203, 0x454a99247c0ca251c72283f5c1b864f92000060475f2fdc80c1f80164b38e0f400030328946ae560ec3b021522a28f6584826266363f0540001ab80c893ea92402a5c0f060bf, 0x5c998a2f602040280001b01a648270481f14608dc7e00030c144a31fafa080d0635c64000080c0ca3510a9531f1ec90fb0c43240f4400a2e060485f3001a1400050a832633282614, 0x390f9720a0000c020651a88222a0a2aa48a953c0d27233eaf461c9760e45abf74bc024174623a6ec65cbda1d06010080001018a80ca251c81531f920f6621483b890630192387e0d, 0xb000060651a88220a900082ad70b451ecb41985000030081946a20882a40a901491581591b5c100d0b36a28f60dad01a000080c040651a8822aa57491520b49b29ae64050a1f6e4, 0x3a9c5f6060001946a20882a40a9068523e3d98809ecca1c0dc20351d75004000181946a20882a40a90a47c1a020b0801f1c022d004000328d44110548152148f809aec9108ce3845, 0x338280001653d8040a0583410139182800c86d19c360d0006032f40219c1600018040406653da24ae8ec9190a95382e069391a32ee13e4b59d2a015c58140001845f312552ba3ac8, 0x56022460b0000de8673b06df6db560562ec750080000101844f6020a0295d2454a9cc92379a6a088645c202c0001aaa24f45819e28040d83c20db0a00006027b32814aa08449e804, 0x53a6e069394c8e2cf38899164b382434c68e700b1be391f3b016000080c040a0a02e24ae922a4c90349bed68728a32118180bb4c1400018040414052c023140b3d040673b02df60d, 0x5800020b01035e86705491f69b36c4416000080c16b03dcd814025749152a74dcae46f3889b590190b8140955ab5b6af5fac566b55bae57b62391f3b01a000080c1402892ba48a9, 0x8bc49e8670206436da07b6c10361cba8100001834040b553d224f3889b4280001804040b55449e8670d8101edb17029583b8ba858e755d0f06ceb068000601050081a0b5645e4698, 0x769f0100000808072391299972a04115f45f35bee62ae0400012c9040005cdb12099b4040000c040a05aaa24f433810320f06851371f072f810bf5d16804000180416aa0102828a1, 0x12069b4129181e545d652ec120800008060102b6c340f1236824269181d97049524d8ae046af86850643ad706204800020301015b65d12c8a0ada0804c11244541e04e2210f1bfb1, 0x82be9680b0000c020205b94100507891b4129181c46b95f16c0e00010200a5027025b6245caf8b60a82b14160000809c05eb0828000204014ba2582ae57c5b04800060101014100f, 0x4c8a0ada0804e46040388d14a6920100002008140edb2e89413226d13c461009ae8f923d8a9a0e07000080a0b6d9760a04042f5705902000060202810100f1201db4bd5c048b274, 0x4000096d08000100f06dfc1000026241e00040341d7e04000095507000095606800100905df410000252c16000265012000201ef80800012f60700010360500008020505b6cba25, 0x68001a1004d701200068380f5b068001a09085681a00078340959068001e07075601e0002036ae0f0002003840580010090760c10000403c09820400010070860410000402c2180, 0x65c0da4be04449ac62550f9e6e44b21a460d0000de8c80b820000b038083c070001010090280a828fa1e1f11a3e8b15ca04000201601c282000040e010000b04836bc0900014035f, 0xd883caa5c64b377027068000a0902004060dd8bae32a6750e647255503c00010200c0a0205825d6c24a054502665956c2be818341c9924c5b4a0d0001d3e9e7c83800020480c0361, 0x753b06ca89203c00030482c0a0fd893479cd63b562210091c4e6de090000ec93404800070480a44f6241e5ca100000c0a0b04ec47855648c45ed5821e01e000282408020382d840d, 0x4724025b10988ca0df0331daa633cbd9088a920180002048040e233fbd9088a920c134060300004be7438c18220980017cd26ba024000482c0a0300ec79a3c2683c2431649c5bc60, 0x72c097679080e03f240e818000a5cb20600a0000c2e0c7a48146a20882800090280c020203415ca48629409cea056c479118f8c54cc92a818000205179d19e050000a020581c1201, 0x382c0602048141e066588cab615f05e240e6aa8d44f903000160707818100e6aa8d44f9030000a0901804106728c4a06aa572a2480800014160203824020f031c414c76a98ce7a1, 0x10200e151409814cc799cc060003814e208000240a070303411b16f8a04c502730c0e000682c0e06020089e4d2b1799208000340a09010180e232ad857c2814b340400068180c00, 0x6010101cc00100014080175004000501821bc030000c1a4f01800060d2681400030282762030000c0c0d]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 480904 1014432 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 779 64 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1014432 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 636832) = true := by decide
private def ptags_1 : List Nat := [0x526710005e471000564710005e2710, 0x5a871000568710005a671000566710, 0x5e481000564810005e2810005ea710, 0x568810005a68100056681000526810, 0x5e491000564910005e2910005a8810, 0x568910005a69100056691000526910, 0x569310005eb210005ea910005a8910, 0x564618005e2618005a2618005a9310, 0x5a66180056661800526618005e4618, 0x5e2818005a2818005ea61800568618, 0x5a681800526818005e481800564818, 0x5e2918005a2918005ea81800568818, 0x5a691800566918005e491800564918, 0x5eb218005ea918005a891800568918, 0x5e2520005a2520005a931800569318, 0x56652000526520005e452000564520, 0x5a2720005ea52000568520005a6520, 0x5667200052672000564720005e2720, 0x564920005e2920005a2920005ea720, 0x5689200056692000526920005e4920, 0x5a932000569320005eb220005ea920, 0x5e462800564628005e2628005a2628, 0x568628005a66280056662800526628, 0x5e2828005a2828005ea628005a8628, 0x56682800526828005e482800564828, 0x5eb228005ea828005a8828005a6828, 0x5e2730005a2730005a932800569328, 0x56873000566730005e473000564730, 0x5eb238005a933000569330005eb230, 0x569340005eb240005a933800569338, 0x5a934800569348005eb248005a9340, 0xb1062010a9062010910620108906201, 0xa94620109146201089462010b906201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4862010ac462010a446201, 0x89882010bd862010b5462010bd06201, 0xb9882010b1882010a98820109188201, 0xb5482010bd082010bcc82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xbd0a2010bcca2010b48a2010ac4a201, 0x9c4c2010944c2010bd8a2010b54a201, 0xbccc2010b48c2010ac4c2010a44c201, 0xa4a220109ca22010b54c2010bd0c201, 0xb5483010bd083010bcc83010b488301, 0xa1ca301099ca301091ca3010bd88301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010b54a3010bd0a3010bcca301, 0xbcce3010b48e3010ac4e3010944e301, 0x9ca23010bd8e3010b54e3010bd0e301, 0xa20c40109a0c4010920c4010a4a2301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xbd8c4010b54c4010bd0c4010bccc401, 0xbd104010bcd04010b49040109c90401, 0x9a4e5010924e5010bd904010b550401, 0xba4e5010b24e5010aa4e5010a24e501, 0xbd8e5010b54e5010bd0e5010bcce501, 0xb4925010a49250109c925010ac52501, 0xbd925010b5525010bd125010bcd2501, 0x925060108a506010a4a250109ca2501, 0xb2506010aa506010a25060109a50601, 0x9c906010ac50601094506010ba50601, 0xbd906010b5506010b4906010a490601, 0x9c926010ac526010a45260109c52601, 0xb5526010bd126010bcd26010b492601, 0x92507010a4a260109ca26010bd92601, 0xba507010b2507010aa507010a250701, 0xb4907010a49070109c907010ac50701, 0xbd907010b5507010bd107010bcd0701, 0xbcd27010b49270109c9270109452701, 0x9ca27010bd927010b5527010bd12701, 0xa49280109c928010ac528010a4a2701, 0x9ca28010b5528010bd128010bcd2801, 0x40a4a290109ca29010a4a2801, 0x3c00000034000000240000000c, 0x640000005c0000005400000044, 0x9c00000094000000840000006c, 0xc4000000bc000000b4000000a4, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5bc000005a40000059c00000594, 0x5fc000005ec000005e4000005d4, 0x7ac000007940000078400000774, 0x7f4000007e4000007cc000007bc, 0x8540000083c0000082c0000080c, 0x8ac0000089c0000089400000864, 0x904000008f4000008dc000008bc, 0x9a4000009940000092c0000091c, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xadc00000ac400000abc00000ab4, 0xbd400000bc400000bb400000aec, 0xc2c00000c1c00000c0400000bec, 0xde400000dd400000cdc00000cd4, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf2c00000f1c00000f0400000efc]
private def c_1_0 : List Nat := [0x5b8271e008fb9cbf8e003be0c6d36800f57fc680245233ddfc000b55ab0380b004e003448459c0145bb004c0dca2000fb51b39b002454a004007d9c5fc604b09206700092510fa7d, 0xc9000fa71535193a9ba39a4d8ea5b96322009c02f1d900daad581cc7001029410e40007d25e34daef83638aed71963c78e9751a71c003e92f1b1a83384798ec78ca45233e6380086, 0x92c992000c864d960c55ab03a9e2aaa926201da2a4994001f7218e9c2ac280c659c442ef5363723922b64e7b188ccf0ea769dc261f132faf05f399d644006e109596f9300158d8b7, 0x9000520b3fa10a46148650006d091eafe12001f4da4bc86503412caa113a205364d960c55ab03aa15515424002b8f5939500640341248650009074ba93a6948003292753240408a, 0x50aa8ab970013c66ae19800fb383fa11143d92b5e4c7aca3bd56ac4d1c43b274f0ecaad0ca00025383b8a416cb421c4c2a66be5156ac4d0753caa2ae580014268c90394004e02594, 0xbfc8a46d7889f07c455b8e0fe0b8d6563ee77097c24009c642241b55ab039120065b20129c650403864bbd4c333d449af954ee5f31926583156ac0ec4801193a9da130f6f97f3000, 0x2bbbd4caac687895399d36e76449e4f5b0003e87671464d27505472b9a088c977a99547ac6878943042b0d1d13370ce22d85c81072af5a109b0002016d9b11001f6701289134a44b, 0x9000fa21c915b273d8c46678753b4ee130f8997d782f9cce9b0003ee431c129c075b00c659c442a6550128c82a3878d66c618480021c964e311902010007d0ece12ad81da790aa1, 0x24e1f0c430026956acc60753c555524c403b4549092003ee38244bc69b5df06101fd08492195d6ed719048007dc74e32191092b0280c659c442ef53635b1464ea728e69363a56e58, 0xb7db2dd6d8900124a63f20d56ac1e8753b972480188c5450e486009c6382477149fd088a3090f20cb481c5aea60a2ad589a02048007d9c12c8780c4607058922e0f14b7c262c6585, 0x45a843c3b49c4c007d9c10ce21f77925038d8951a8f48365256f4b2c5329d4d8f8027012219dd96715307d024989274c2e9751a626003e87f2456b45c56f69b95cc076aba5c2d775, 0xc3c8a46ab5605626003e8ecaa5f65520007da352691240049d4c9d2bba5d4698f800fb380910e4b2689c9d4c9d3895d96944183226003ec4e701221c7d9694061f906ab566543a9d, 0x3eade71251849b1b808d49f04280fd2306cb70610886bc2b2b0c27569370f2291aad58150a800fa129c10e4b268992f0188c0e0b1245c1e130b868fd2a483ca4380886b6509d5a4d, 0xdd2476b0402b4a49438bbcb6f32ab28ba975014cd4424b3756a050a800301c08a593eee2799444ed2e800fa3b2fd21945d0e27d485b2d80140a52e974007d702e17644caab69200, 0x8c660ae15002de71490e2af100203c669200832fb1a30c4001581b50525c0a2c4018ec9f8c9a404b5a480230dd011a56b88002b036a02d9aa129f6e81692003ece02ac462a1c723a, 0x389b874b25eafcd84479ab4b7955d8dc018f434183588001f42b38a320a8e45a48c1038f0d41a9200c6b84daef5915e92009c2dc2a8218635c26d77ac8ae15002dc2b491b9b5deb2, 0x181c4b08262314ac3a79ae0c03b2fb5812003e84a273805824daef591c4d0626592c78e10a800fa15a48dcdaef832c8e2092ba508b18cc024007dc45242b38c68686e4b1825188c5, 0x751a8d2b84e84efee4178dc007d0484964830a8f06e9438854007d1e02506b20a86928602b3cc6e0078c20dc1a0000c19080a8001258313c424003ece02513058242b8d0d12d0294, 0x2b5454ce3001f68b46413a5d49aa3c94d34e924993a1b09e42fed7011ed925297b8a52f395cba5a7b001f6974da63880071102d5c67b713f8b47b0038dfe5c7180024830ad1504e9, 0x18a4026d70029a248a48000182a43130007d41aad584c0e0753c3b4aa60a437001f412121b9ec799071932a3762b029e20a001f556ac0e075209e6b8ed2a982613000090d831e271, 0x2d8a188c51c8e97ebb220f55a6e0044e31193ab5c007d371d12913229b8007d04829b8011bb5d64030d1b8e88689a508a370042450c462af8731300025b8011b931e21a38885ae86, 0x43d4cec005ec6232753b4257f0f139d8007d6e218dcf10d1c5aebd9287e4d2737000fac900d54d952533ccb754a9b118a391d2fd76441eab5ae003ea18026e6b9152871363254cf3, 0x2535c007d3b4964d276b8f4ae95550ec3c856b80109971035c00923f880ec003e825b801aa9b8ec0c55ab0fc870e0772b2550c98772749954dc003e805e21a389d8d952533cc3754, 0x36529e22a262ad581c0ea74ec3d2ba55544a0f3a11d1119b94660004829b8011b9b9ae4c789c442860da414c31bfb6042003eb7002ab560703a766ba2840315365d557f1e9552ae8, 0x29c792cd30b18dca4f001f5b8011b86e8d4722870309b4b39a3c4f31c749e0055ab03837001f4120a6e004428292c9a8d47229ef20338f86d56ac0e0cc007d04b700346a39164882, 0x3eac898ab560753c3b2aa4c66004e95dd2ea34884007d04829b80110d1a8e451993cd8f14a030fc374ea0f2a0a001f5b801414964d46a3916bd1faf8dc36864a0a0e2c927a712e50, 0xa5389b94e090cc007d053bce20978d109e370da50da3c19930dc33001f4120a779c5e22127854c0208d5d6ee8aba5e2e779b8deaf97b2780014ef10824e2f1368ccdc57102109e00, 0x4829de7178d10675e300f02b5f4a081c68a1b8540009053bce2f1a20cebc6d41086be371406d0c1274ba9646935081c2e75d8bc24003e82414ef38bc6884f1b86d2833a351e4845, 0x2000fa09051dde3083880416a63651e7b469e15a76120fa1a24ab561240801004e6741200024146d779c5e3441984a4e151093c986e59028003743a28404f001f64b2610800fa12, 0x19914d8cb19800fa0910c9ed171b4dcad56bb65b6dd6fb800c2a4b1e3c50c1f1980128810f854000c300a10c0a001f44327944aaeb7d965d2fd71b9824002193aad581d53878aa85, 0x1820466003ed1a8f244e82a0503531c81400a50c1c4b7a71a01400108064e0404828670824b2c2b1202000fa21938269004258f300e0c0e08886bc1b33084dc2e1f0c49001f44327, 0x560dd461d4ea9c7a680f1fd6e8b1c028007d0251a8f240082a10dc313a5d54e24c0a06590500294e224800fa04a351e48010502c363324c0a067205000fb4a0a92c920064bbf1a51, 0x6983cc2008140d4c7228800fa4536055960c28000fa04a351c144500a4534ab560dd461d4e9b14e3d34185961e64a60fe8b1508d9a54672bc4a4f0016846b91180008010524534ab, 0x4b088a6896a04414000e03d2ed3298cc00c46288814003e8040946a38288a4f2840a075e289cce55f0586d92ef7b8cc277f13bf494804098450040018430118f184009c4b964a69b, 0x2a9adc050001f5df7f64bddfa4a498cca00019a58a6976a04466002a9adc04f001f48a3c6e12f1b408d0a8007d1b86c160400c0a067339325def709dfdfa4a6624ca481050a86688, 0x8864e4ee08800fa370da89c044650cd603a44844110e29800fa1c4ba808ea2701100cca8683c8e003e8ecd493653741e6669c388e47001f436ef09dfca04b22c20a0004a158d850, 0x3e8dc3682094ee793d9f4fc54814a158d84f280444c11000dc368223a7d2c886e14c2241351e926618304400a06f1d4110d70440ca61001f5fa370da08a63b49b2866b01d0d112fc, 0xa046afe3100800fa044104a773c0082c6e1b054f67d3f15250ac6c2784498c4628e47426702e17644662c07a0a001f474391da4d94b0131a93edd02819842600281bc5d03c184c00, 0x4ad84ef6860a0c0b7431d006df55ab06e1d55278ae0a00078d6b602002ce0100800fa0102208253b9e028a243454f67c291c4ff242a4a32c189155ab03aa72a9ad3ca16d8f5304a, 0xa410220000c82427905800fb6704d20080a2224d942705b408a3c6e2dc9780c160f0985c30330e3226ab41400b3aad581d060003f9205802ce09a40116c2705441f06c050000367, 0x5b408a4b84372026817a7436286187538a91485d36a82c87400267f4504406460a400c1468204c00040662a1d0059cfa0a9252894448382c4e118bb0c6011001f40245360560203, 0x83914d81d3b24846f4669e4a8f557894460088ae472af5d1083a00b3828229a1b8313aa75515c220008a4c3a110059c020a921269d4a6502c3a273607d62b72c0f98c1d001f6ceca, 0x54909223a753c22043587a94802541c161f47b0c4a1b229b2a0bf4ea398c683b0744a0047b0c0625000c03e287887c01673e8042204358781524a52686e0c4ea01168e3412870b7, 0x9252892113588e9c040fc82420b3c4320f0f25009aad24e8f408003ed9c0225054909223a753c220435879864536054061ba82fe189d631a0ed110ea6d840f68c289004001f6ce01, 0x4143e2029173296a3b33b805200b3c421e0441155be4f338a4007da4380c03c2b32c4a003e914d89411802ce43450e03a003ecf02a003ecec2400b38482200b3a081400b3804fa0a, 0x504424159f4fc3623128a4d6ca05d028342a18b9b83c19640822300005d841001f4963c001805456658b8007d1e0a8007d220a40167008103a1b11a084a0b860a404250059cfa04, 0x235fc984a26800fa4a2500002d226000030c25800080a0ee48526b6812400019091c00019011001672190c01674510800250d8dc0086408a846000207446250e802ce3712800081d, 0x4c1001e00078b0a00f0059d105000006084d001f48a4500010141d118dc8443088482b3e9f8a85c442382cf04925c1e1e4d2093c6246283549446005023450000058c4f001b4ec31, 0x2409068fe018015cb924101be4800154a62439ab97256670fc5aba1f801df062a9e4ac583815400018596000017a958002c299bcaa0000bd0a60000c2858000508c6e2c07ab972a1, 0x6d0019480180018db50a7894984a8f418000785088470683401675585001675603c001d232dc8a490202846372110f2411090567d3f0193496141882e91405b36c94d0078b07e76, 0x59d4c0f0059e3e0c0059ca2090000c080c9e8342a1208dc813480f8b9781e138bde0030059c12090059e8c0d0059ee20c001f68e04000101411090567d3f0e88c6e465b9149203, 0x1c8097c040000c080d938841e110d88c70be014623275088000625090501e421003c0167518500167438480009128300003048301200018304212060008611090000609079084011, 0x53118a3a1c83c16b65dae052b0568f41e000882c2414153581600091802800b396c24000597c16003e8ec22002211c560f0000c1a0d0059ebc0d0000c080d938841e1121b118abd, 0x4fb70103cc68c96922919a4f8e704000061c0a06c1423078e3209620c0c2673393bc2afb8004094996786467053001d3eb52006400017b0540167520500167448480001b30440004, 0x6c98c3c00b3a943a000200c46381d2d976295804833908140c4412000108a2a6e0f0652291b90f8190001006681e93f205722b70798d7d84800040d828160f118483819228a9c0a2, 0xf07064130fa89401734b943e00018703a0f050a8c094c817a04fb779cc940e49c742e1f000100623c811454196e15c798d7d86400030e07576b5010149a2c5984c1ce7778d8e105, 0x50280167a9028000d0186c140f0882016ebb0596c961b18481000b3d88240000bc816000186c1423078e0160809140381d0f06483020987ce67280020001b0508c1e38058202450, 0x94cae5b2e978f1b9081f0a1d2ea349a832133d935c80217ad5be8f130d45a1e0c800031c0f001ceda17b0d1ebb130e518c0028640167ab048007daa044007da983c0001ae82c0003, 0x408cc500b000101a030457c432794cae5b2e97cc2640a8140e68e97516414000503406040457c432794cae5b2e9782eb80f0884ab619abd6ab15905000060d0206f20450457c4327, 0x983c000daf8c0501a0c8001b5f1792900cf6514902331405400037d84efe120001006451f370798d7d84400e9751641e000680c115f0d9049f028184ce4737dc002a2f252019e52, 0x40864e140e054160a0d970e2da4a0088a3c593707c1e0000c280b0406c261626868320e4094878c97f1c4340000c6c3400b3a702a000182c10219386ce4730784502120a866004d, 0x3000060810c9c1e140e0540a127c9702ce102800060810c9c1e140e054161b0d079de0e76b1c3e1140a5c3254162640a17034580a0001828102193ba56469013683e00018101e1a, 0x7732004da34991d41140a5850302747404000101cb0020000c0805070743814040864e0605828365a38b692802228f164dc1f03c00030e870280810c9c0c127d16830e107002ce9b, 0x95cb65d319982c264dbf8040ae9751a970e41781801369a81400019b80400030582036050e83804130c135dc1908204a43c64bfce2020003406050702043270e8700d5f0d83dde10, 0x4830020100010060d04086bf2794cae5b2e0502c0531998180a010389c98292580400045fab452070000c0c0810c9dd41f030000604068081408af8864f29]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 636832 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 331 38 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 636832 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 767904) = true := by decide
private def ptags_2 : List Nat := [0x564710005e27101c00f28b1001b18b, 0x5e6710005a671000566710005e4710, 0x564810005e2810005a871000568710, 0x5e6810005a681000566810005e4810, 0x5e491000564910005e2910005a8810, 0x5e6910005a69100056691000526910, 0x569310005eb210005a891000568910, 0x5e2618005a2618005eb310005a9310, 0x56661800526618005e461800564618, 0x5e2818005a2818005e6618005a6618, 0x56681800526818005e481800564818, 0x5a2918005a8818005e6818005a6818, 0x526918005e491800564918005e2918, 0x5eb21800568918005e6918005a6918, 0x5a2520005eb318005a931800569318, 0x56652000526520005e4520005e2520, 0x5a852000568520005e6520005a6520, 0x5e4720005e2720005a2720005ea520, 0x5ea720005a8720005a672000526720, 0x5e492000564920005e2920005a2920, 0x569320005eb220005a892000568920, 0x5e2628005a2628005eb320005a9320, 0x56662800526628005e462800564628, 0x5a862800568628005e6628005a6628, 0x5e4828005e2828005a2828005ea628, 0x5eb22800568828005e682800566828, 0x5a2730005eb328005a932800569328, 0x526730005e473000564730005e2730, 0x5a933000569330005eb230005e6730, 0x5eb338005a9338005eb238005eb330, 0x5a9348005a934000569340005eb240, 0x99062010910620108906201005eb348, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0xb5462010bd062010b4862010ac46201, 0xb1882010a9882010a18820109988201, 0xbd882010b5482010bd082010b988201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010bd8c2010b54c2010bd0c201, 0xa48830109c88301094483010a4a2201, 0xbd883010b5483010bd083010b488301, 0xa9ca3010a1ca301099ca301091ca301, 0xbd0a3010b48a3010b9ca3010b1ca301, 0x9c4e3010944e3010bd8a3010b54a301, 0xa48e30109c8e3010ac4e3010a44e301, 0x9ca23010bd8e3010b54e3010b48e301, 0xaa0c40109a0c4010920c4010a4a2301, 0xb54c4010b48c4010ba0c4010b20c401, 0xa49040109c90401094504010bd8c401, 0xbd904010b5504010bd104010b490401, 0xb24e5010aa4e5010a24e50109a4e501, 0xbd8e5010b54e5010b48e5010ba4e501, 0xb5525010bd125010b4925010ac52501, 0x8a506010a4a250109ca25010bd92501, 0xb2506010aa5060109a5060109250601, 0x94526010b55060109c906010ba50601, 0xb49260109c926010ac5260109c52601, 0x9ca26010bd926010b5526010bd12601, 0xa25070109a50701092507010a4a2601, 0x94507010ba507010b2507010aa50701, 0xb5507010b4907010a49070109c90701, 0xb4927010a49270109c927010bd90701, 0xa4a270109ca27010bd927010bd12701, 0xac528010a45280109c5280109452801, 0xbd928010b5528010bd128010b492801, 0xa4a290109ca29010a4a280109ca2801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x84000000740000006c00000064, 0xb40000009c000000940000008c, 0x13c0000012400000114000000c4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x334000001d4000001cc000001b4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x61c0000060c000005fc000005ec, 0x79400000784000007740000062c, 0x7f4000007e4000007cc000007ac, 0x894000008340000082c0000080c, 0x8dc000008c4000008a40000089c, 0x994000009140000090c000008ec, 0x9cc000009b4000009ac000009a4, 0xabc00000ab4000009f4000009e4, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xd0c00000cfc00000ce400000cdc, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0xf0400000efc00000ef400000e94, 0xf4400000f3c00000f3400000f1c, 0xf9c00000f7c00000f6400000f4c, 0xfbc00000fac]
private def c_2_0 : List Nat := [0xd53260000d501e0000c361e5404801150582c00033f02c0134ac4980647018028c0393254da030004ac80305bec060001d600600095926ad97d98e4c00b8cd24c31091390612, 0xac0703d71020817d580000d43710002c8d379a8f1101241a544d264b0128d585f31d2364188b81e4d885600003b9590004625dce10be0256000552a2be8c0001cda6a000f4983934, 0xc70000727c6802681241a544c046156104afc5dc522202a6317c962c1b4d8d9648d822e6690bab00001a131800412bee58b000490695130712c54638b81ed4b9000161241a544c46, 0xe6d399c648000346e40000b095631e1cc5a5b20b51e11323580000d35910002c8c4b84640000b41a544d71488828d8cc6e38b129954acdad91b3985cd23db520246c78000728, 0x273a40031100a1d3980000ebf970000eb3960002e4c87c82d5843c9ae466e4434e4924e22f980d1939d13729043b2480104ca850624e41c100106799b72a005b36463940000d4793, 0x81940d140ba235c0002eb1908b45d0f26492c0be20652541a281744524008c56f27912f97c00035156c000bc845a2e922365b2f5aadd807918ae576bd985d160c6e94900194e9, 0x40e42b8b0ae8f1745865036bd9aae800179989446da7b3d0ac9b0f573e8a24325b5b340001db33200058f0c6baaf000161e9aa666e6b206488cba5b246745d02936095d0000d3299, 0xb7666ba0009463278f48bd18e720832ab00005cd52537232d488e35c1a0880001a6d240005d6320908b45d241daec62e38f4800006a34d970e6e27a9671e0005d6120920ee3c3c87, 0xc6e398b29952425646963625c352694a2730858ca147a86148019312085e8900002d203b1ca0d60ae09154883c5a918975d5e910000b580f16a46b865d74838b45eb05865582df5e, 0x53165369e1e290000d02bfdb40080ad8c632004886523923698e2473a98538ac487a4c1d1480058f975890429192841b5013b3680003c442c0003bf42800300f89dd07a0002c783a, 0xac0a72f70b05bedc7acc8a4000b4191074ae2a94a2d17ac466361f1e11a3b1e6c1e84f201ac2a2780c0e0b0b86c3c2c523236b29b4a6148014885530000715542a4381d4707d28a4, 0x69a44a82500160dab62900017168bc62321f8db244f99b1c76db62cbd8496000591074ae418f0aa29c82050f1621c5d66b8ac12cb0d8650c0c76dcc8a4000b220e95c554194a2d17, 0x2c4c202c6371cc59488a552b36b646c33778a4000b128ef21168bc6040ca4a8a05d5c88a9854250002c883a41ab8524bc6e3b20c594a42552b293299a252b9b1b035730b45810, 0xc645a2e441d0d506ae09560a892c79552e5fb88746a00059104b8c14d444f359b8a194d413119f435183b46a0001d40520005910742509255062614c62e21c1645a2e250000d182c, 0x67bf52e49560bd5ac1230bc005524ab5802f24801facf683f89297002310e7b682415a2716b1120002315582ab16a4000d17f919180088c499cfc3db45fe46438022aaa2f8001625, 0x9b4e2733b9ecfa8343a24108ccba2a41e65a101b56c9000050624e41a40005f56b048c8c0000e0f08acd7d7677ad58583621858df42724800be8717c1e10bb3bbfd8227178011890, 0x8330c62970000cbe7f62314723a46ab408be6111920002f9fd622f24a3120c4628e91800018c120e87d07c8d50a8a5e20d427240000d320a112970000ed63013d96cd67b507ed169, 0x9ccee7b3ea0169e6cd272b00003185adf427b2d9acf6a0fda32b691893906050dad9366835b89560046240be7f569348cb54b9d88e056120d2a6f103d0e2aa1daa800ab20ac95400, 0x65bd1ea7422800064518bedb22856546a0450000c61168bad959508c5444ed122b51060d22800064e881e4c90f69b89c6453526dbc13228000630b5da83ec96589ecb67b45a66d38, 0x3f8010b403c800be585b2e8903c5817c00e931ad974481e15d9a5f0000cbe8c4845a2e45acd7eb5618c58ac67a568f330ba1e960c6ca2280118902f9fd54ab231148e0541a54de20, 0x1886c00038acda6e2036a0d6c1b3426d1c0042d011800b4dc0f2790000ed56b3c8000715229eb305f9b4de71399dcf67c793fa0d604d2325c0aa854a383a5f00138fe7f000f890d9, 0x5892684a4a0cfa7b3bc9466371d3d66182465811c7ab60d80007152297ecb6cb3dbad16f3ccda6f389ccee7b3e461fc361b0000e2a5fb2d9ed16cb75bcf2a4472540a1b4d9a16cd9, 0x7e99c00030e2a40c9073b5c180e33bd98ee68700804000181838a90b04dcc0e64146070e3b9ee0090001c44cbf4700007943426c2483188a1f68c0011c9c3e6c97c01158b45c8a1b, 0xc9adae4f0000e2b168b86e30b10128d36597a3d4e6020000e2b168b86e3150a8ac48b369b97d181241a546228473d142720e25934020100004676439c9e168100800030e2a4180e, 0x329f1ee4f00454fe8c4a9bcdc008ac5a2e1b8c389c6673499c00028ac5a2e1b8c215c4e3021a9aeb7098c1bc670000e2b168bc631e12a8544ea7374a55eaa2141209c7f372d9e2e2, 0xdc609ef40128d36597138cd2020000c364f7a00aa1518ac5a2f1822848ce6e0100006020dd42a3158b45e3045c78489e673f9b9189541bd4ec71130c4e8b22f16dbe9d0cb9daef2, 0x2fa55062636961b236730b856d2a3247164d1e119b0110000c04c4628e51a121d229087e22ac56e041e30904af29a550626b928522572a3252c1105349f02e1a398140001c562d17, 0x369856c0a0000c8a023f21188c593ca0743994a36541205044369541899e8a115808001c09255078b2d134789d6c2e5c29f039a46cd515800060a011f88a7f2f9243600090e4752b, 0xfce804303d3a05b110508054ca05000164412e306a1f9acdf253a183a05a3a41ab824920531c22b821a05262405000d06b71044000b12a0c2492220e95d8c1a87e6b372a9519a93, 0xbb8945672c9bba6813bc86c0026ab8ac0003500980003bc0940003aa090000bc60a6a3359bc5a2f1a8e47a4028010c445227dbd1eb2338c9165252db8c3600059104b35c64df2435, 0x1d94560001a2c48000582a6b8c9be48373a1009004ca4a8e020124320124812006c000b9acdf258c9d08005986544454240002e6b37c60285351a90a1941bb254ee824bad56ed56, 0x4a1344c0005c5a2e2e0002c360a16880b18d626384838114a7212a094acdad919b94542e1e261a80f16800169f6e03c8cd417000161b053292a10120a05799b3db6dd68b79e45a00, 0x7a0b4e6749a04c66ee793ec9a714c3dc2e2d000aa22e5318cd3ad92d9c5642d0020d2a2211000360a16c605c24133292a101300016c4120e045907a3d44c0e3a9d1ceeb0983dd8f0, 0x730fcfab27c8182c006439c86165a3dc0c1600098360a8c0b988241c64025340e08ab6967a1cc5ae506321ce1628bdc0c705a358862d0002c141b134605cc41c64024240e254455b, 0x68a22216000b414160906d8820112982c00652541a101444444001689871901032854288886c000b16898360a4a880b18d62638702294e4255340e4ad2c9d36b6466e506058eac7, 0x1309c96da250a00016af2c04c002020526212e3a8440005859060d015927573ba64aea63bb2daee05128bded7abedf040008c64f1e927a165c4e33486c000a130b42c1e120819495, 0xc908028000b20c3c0d0521844665b015ec20bdde84c283d41c4a200002ec825ba5deeb76128002cba5810454000b20c3c0d052010c1288880449231ad80a287e888000a400782c83, 0x153cd8e5d0f00016ca0b20c2810090283e273d335d1649d5cf2446318f064086d3dd65260c0542edf4f1a43c0005b282c83050790c8006888ccb602bd8282a0fbcc6164854eae77f, 0x9aa4a6e1136ad82a0005b282c830902828100f0af3311b3db6dc0db45be4c79490456c087bac8301534b7c280005b282c830a040240a0f2c04d35494dc23925b2ea740826bdd6418, 0x400014141205906185b0216412709f02edf4f1a43c0005858298cc6e3a532a95948785766854000b0b20c242e0d8502a522c65ee160b7dbb327a582e878140002c2c83090b83614, 0x9828000a0b20c241462640119310bd1ea73040001614c66371d2995028481641caca4ca08054106388834c9264e074100005854141412059078cc6e3a532a9594994105b07810f7, 0x71939f6660831eb65e78865c03026869041000020845b63840000b9acdf253c9fcf41a000402c7b8c14d466b371746a391e9004525341f4880425055e41400018281400340f5ba9b, 0x7d9918c5a09051321c5280b191167e60f45647ae56a01231b198010002c103d9acdc8f929d139f611494d2773d9f500c83e211999e1400020163d9acdc8e11494d3180a71500840d, 0x4c870020e0a8e0428f738e46eb282818eedb0080016081ecd66e47c9042744e7d84525349dcf67d40320fb18b45c810f4870a800100b1e84525349acdf24109d4ee7b3ea00f88e4e, 0x402c023d9acdc8f9208a48258c9d0509ce24cbec7c640e31b225a52981e6a7181342ed16a83c0f1161e600c00058207b359b91f2411494d024109d0089d3b7dcf67d401f1918c14, 0x56b14740600020020b1481a6b8c9b8ba91512386e93949a00e154b12837014cbcd03034d09e0e9c0aa780c00ddc2165dc0a0000e94030000e8e060002c103d0081814e2719a80200, 0x95139c930310356c4796cbc1400058209c331c44e29903e9f2680c8783400080082c52c6074d71937175448e1bca4d2142506e02f340c084f060a05000163c6898a23123d83800c4, 0x2c10042980c78f47a838e6cc0300002080580c79181701814d92383c21905f4d008788381000011c08513930904000cb0703c00f47a9d01c000082016038c0b87806056371d29, 0x680227141a018000b0400e302e1e010a606052bc1ac4628e808000082c100401c605d90092241cd927141c9138a188f80d868340008059208f075f1e01c0001c605c1062314720a, 0x400e302e1d0189cd90711d5ebe26018000b268f1c20e00004100b0680e302ec8049138dc74a654e49801866d923cb65e060000e302ec84d008026231474b75c81826ee2cbd1ea23, 0x1c605d90092253e0d03090389d0491d7cbc3c01000010402db2dc270cc0f13591f42e697002400010402c1a038c0bb20124481812476c938663689818002cc82f97a0904800020b, 0x4800100b0080d6c47cb65eb560b093ac40eb192d7457313240c000080c100bc66371cc4948e254b69591c080001810060000c605c04053d1ea73c984912381db100800008201604, 0x417946e5908d73048000608058040409b24eae7922391878dc01000020b0400c08061c00ac93ab9e488e09230f1b8040000c16080080ac97323b654d0abf896f2509d64896ad, 0x40085c048cc6c0a3c2b92d92af3114e3b1f914840a000400404060202496b9442d55e56400740f26591a53a05ca36466188981400080591c0b0702800100b008248f97b01381c09, 0x9611e5cb66c8ec9c36c84c263139a4c867330280006010402c0805c66371cc4c84a4253495226572c23cb9b24e19cc227093e832180400004060b040166b37c911e7594028001603, 0x18000205ad0040001cb0040004030140798018000405b00100001cb8080001058208e010001402040300b28d91b0ce2601000140402000140c060000c020805813198dc74a6552b, 0x1808020bb1004000401016c2020000c0363]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 767904 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 259 41 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 767904 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,5,4,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 513696) = true := by decide
private def ptags_3 : List Nat := [0x526710005e471000564710005e2710, 0x5e871000568710005e6710005a6710, 0x5a6810005e481000564810005aa710, 0x5aa810005e881000568810005e6810, 0x5e6910005a6910005e491000564910, 0x5a2618005e9310005e891000568910, 0x5a6618005e461800564618005e2618, 0x5aa618005e861800568618005e6618, 0x5e481800564818005e2818005a2818, 0x564918005e2918005a2918005e8818, 0x568918005e6918005a6918005e4918, 0x5e2520005a2520005e9318005e8918, 0x5e8520005e6520005a6520005e4520, 0x5e4720005e2720005a2720005aa520, 0x5e2920005a2920005e872000568720, 0x5e8920005e6920005e492000564920, 0x564628005e2628005a2628005e9320, 0x568628005a662800526628005e4628, 0x5e2828005a2828005aa628005e8628, 0x568828005e6828005e482800564828, 0x5a2730005e9328005aa828005e8828, 0x526730005e473000564730005e2730, 0x5e873000568730005e6730005a6730, 0x5e9340005e9338005e9330005aa730, 0xa9062010910620108906201005e9348, 0xa946201089462010b9062010b106201, 0xac462010a44620109c462010b946201, 0xb1882010a188201099882010bd86201, 0x9c4a2010944a2010bd882010b988201, 0xa44c20109c4c2010b50a2010a44a201, 0xa4a220109ca22010bd8c2010ac4c201, 0xb4883010a48830109c883010ace2201, 0x99ca301091ca3010bd883010bd48301, 0xbd4a3010b9ca3010a9ca3010a1ca301, 0xac4e3010a44e30109c4e3010bd8a301, 0xacce3010b48e3010a48e30109c8e301, 0xa4a230109ca23010bd8e3010bd4e301, 0xa20c4010920c4010b5243010ace2301, 0xbd8c4010b48c4010ba0c4010b20c401, 0xbd904010bd504010b49040109c90401, 0xa24e50109a4e5010924e5010b524401, 0xa48e50109c8e5010ba4e5010aa4e501, 0xbd8e5010bd4e5010acce5010b48e501, 0xbd925010bd525010a45250109c52501, 0xb5245010ace25010a4a250109ca2501, 0xaa506010a2506010925060108a50601, 0xbd906010a4906010ba506010b250601, 0xa49260109c926010a45260109c52601, 0x9ca26010bd926010bd526010b492601, 0x8a507010b5246010ace26010a4a2601, 0xb2507010aa507010a25070109250701, 0xb4907010a49070109c907010ba50701, 0x94527010bd907010bd507010acd0701, 0xbd527010acd27010a49270109c92701, 0xace27010a4a270109ca27010bd92701, 0x9ca28010bd528010a4928010b524701, 0xa4a290109ca29010b5248010a4a2801, 0xc000000040b5249010ace2901, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x1a40000019c0000018400000174, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x60c000005fc000005ec000005e4, 0x784000007740000062c0000061c, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8c4000008a40000089c00000894, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xdd400000cdc00000cd400000bcc, 0xefc00000ef4]
private def c_3_0 : List Nat := [0x9c138052d1de56000097010782e000980b89c9400e07098226003d9f02f02002c564537c001f10289c96573073c04d28700804001913889750100188864c18269ce0073c04c462, 0x753addb3677caa4d29943ac0062743a5d5019a90c98304d4d800699a1ecf8179a800d28701cd000620090e0525510499a5c6eb6d5036299254e78984cc000195964ee17029ca6000, 0x2f3bc00018100d9a1775858eeb72f3b401020185cfa0207349d600313a1d2ea75c9e5f269739e6a19112e93437718a47ce440060429973800c42f1b2b1c80071b90c2e300189d0e9, 0x1e38c524200004c4ef7cbe9f6fc3884cbcc762909fa5556150260031004e29377be5f4fb7e311fa5572298e4294a2fcd46109b9826000e8ad7e940024d282e49800c4303890d88c5, 0xf8b580b700004c4e7812dc61254d10d88c52f2dc00018100e6aa64990824b612269286a0b9ac3e2d5badc00013139df2fa7dbf1df354984c84a61b8e1fa9762314485e5d1c80062, 0xc0a4a439980dceed392dcac56001acf05e631583c912b000c4304986d342426381c2605b800c401394096e3092a6886c462978e400009ca04035bb9e6aa64990852b612269d66b, 0x2b28906e01bb69b65f708014c8714b8000622b1a4e2b741afc26e80cba5d4c000005ce7249afd6e0000989f0302b3bcccbf5ba0dce5600198e21b5f800c4017c0c205252b268ac00, 0x188025634b01c2e7393e5261b7d10974fb53091f8377e9b0348c3cb09cc0245b70be020024c48023e0540ede458940400128b1bce60006850c2460011895360b9166b039b00062, 0x31004ac690119ce70386c120b06603704ea61b9c5d6ed5fa0c0400312c5646739c0ca70d824d20b06603704f1d53478ae3711269da0062314bceb0030217088537001078642614c0, 0x8200a050d82c1980dc51049071d8f3a1d2ec773c1e2f2142bc7ae03220912361ab75025c460a0001b1109d7464000063b1e1089972b0239298c3d00044503d320a000c462918d200, 0x2b00dcf355324c36121e2681635358581ede1e8026a93120945c6a0b9f006a6148b5bc3500004c4028143562b281c120b066e1a4502800005da281400050e11400002622b2c4cf03, 0x32000020281159448309190f06823318c800240695e68089a000014195944e0014082417041f422af3237c160f67990000a2833cc8000080a0456018f54ce3090f40062008a00502, 0x70384500281190aa9a05c4cd0d05492cc800310d8a89c34000026201159448370b80c8a72f819ba771b16656640018802a22b20dc0e11400a0464542d0be5c17a69380b23b38ee0d, 0x31178b0dd1b165389b180dc7ca6258000264140f4e4a22b20dc0e101408aa9a3402da0a98992c0400140f4e4a22b20dc0da6d97cc8002b0f5448370191b4db2f8f400011ea88ac83, 0x6609854bd1400002dd2fa68e3020402cf0c967340240d3e845845b65a94a410241d85000140f4e402623148e020011db4db2c11c00622f28896a7232d08e2f4e26c60371f2988e00, 0x604173e91c14cb5c024ba7005000140e6782800110ab588e0000818b4771e80002eb14474ccbf49c7844a010a583e2e3c236602a000063add2f8a0b8eb332fd1a8f498763c21, 0x3e845845d52b2c94101e8203c00009e090761e80002062c9dc5400008a055022e0f414782f1dc3ca0058359c1e0000802eb22c74eec60b910f01e471ac36828f0843c000f879101e, 0x6d97c3c003100404370f155347134409ba0b2f82192d089b382460069f422c214111765b2432ca4103b07800af2613d6628001880237140d83c9a38a72040b6484854ce300359ee2, 0x41c6040600188609a38c941000310043ca6438a078274d1c40c060024c4808128b9146a03298522d6f01800931222cd60807a9852166f02000010f21d4d266a49c5293140003cda, 0x533ac32932138026b64a090d4950b88cd6d24f87c726f098014c87168a800621b0a000013107a0903030954c871409df2937d06df6eb7e3f40c000111486eb12800c4018240c0c30, 0x790ea6033902623213806c9a5b0902600008790ea6213817e9a64c0816360000526270bcc5c6ea99089343e40060429911800c4e87485c00624384c369374065d2ea098000287, 0x5321c26678189e0b3171c1a6507114522b168bc62331a8d8e5343d3c2f808613eb94227b1c80004eb2f318885b558f4000243a99c6291f08cc6be8e1618c442daac720016900fe23, 0x838f090000100472252299dd6191eb1c925e219d4cc04371d066470000404621299c8aeb0c8f40d0382c19b9070f40a1d0f4b9399a124db047643000183c182a2487a00310040c1e, 0x2732424116c15800022713800013a14800013d92c00013e92800013c12400471c92188c52c1200002008183c484d1c4d04e8149524d08999c4248000080262180c606978293a0cba, 0x2110b8082f2cca65f00004ea5e00004f85c00008884400004ee5b0011c721e24810944b03820a456188ccb4ba690f01cbe4c1001c00310f078002713d3a5a000086231000793471, 0x1e9a8dd07379ce1f103a448ea713427024d91d8f400341e285863b3a800c43b1d80005113a000050e39800c4dc37800030637000c505350000303338000267320008e3907160b6c6, 0x41c4f0166c4c9c3d00188603000268e24e074962664110cc000181038000e2f96188070011c72062417c7a042512c0e082b19ca431199a8b46e5d41c7804000183c5c04190ce5e, 0x119ece3001400060237450072a165885b63014885d32a1840040001808dd14079327002928960908349961164b589ca6438905a8e038000c1e1c91c0807198c0c8671e9a8dc04, 0x337450040f029ac2d4394d4614330c468a10a0000829472345c2d000103c6151b54a687700b51c0a00019ba280f215482a02b345a070519862405081c005c2f0941007000149c05, 0xf141a4d1300b0002d02078585334a990e44630cc8c490aaf9ac277024c2a0030855ae1500004f233002ad4a5342a90582c000103c85520b1aed8308b4001e0a2999a512733c2800, 0x6b0280a000385094066e8a0081e0a96c1265380711a84299a50e360d85400040f0552286480b91c851633c66246905400040f0b42aaa518b19eca19985a4a6270540002268cc0004, 0x3013cc8e229088420d061b41200028100c1e5321c26643389cd407719ba64e0838891a2e15a597a210e8717805000066207000183cdd1401c284a25854a8993804012d26581422a6, 0x642130001422040993a26ce261809ee229034187a068000a11030799a9a5e0c0623c322d42e21763b9e0f1792011e280980020eb08800044508000031d050000a042744d9c4c, 0x4b340a0403028220d4d0c0623c322d42f1f76481dc1378489e32379234c7240a08438d3631742a040011040860a8000a1104a68621e668f16a06181902eec773c1e2f24023c5014, 0x669981c1204a4830266082400040299c0c6a3741c5054413044c090018a080600005ce0500018080d339a8dc0583810000d3207812cd0289c789a3310c0a000481460254d034001e, 0x10b88a20f2f0280004330380682490a0140002014ce064d0241a19053ae3c1b2bb344e114b085a6a01402400047595c1a2a0faf8220000cd41a00022680a67031a8dc10089560e19, 0x3c9e6f40980004f50100004f609000080533818120a08c4e5e4e1e298220000cb82200310dc140002024141189cb49c0d0c9c41c0b04800032c0880008090299c0c22069989c0a, 0x57030000404814ce06351b822220693862f74b848041378bc0290706008000404844440d189380a67030282a9214150e09e50904b49d2903018001089830b90a80008050bbb1dc14, 0x83851e0f1790a158d310a585c7e190fd5a11000100a67030241402668f1c63e03cc8d46e83851e0f179031427f1434c4292118b95c7e298fd5a0c000101205338181402668f08034, 0x80c0600005f20600008c805000100a67031a8dc09050099a3c03b8e0f321f051e0f1790301a114028442414c9f8561c5e8080004060340a67030241402668f1c63e03cc8d46e, 0x5324dc629060001205081c4100e040000a0439024000502008600a06a992642038000cfd7f321ff00030000c050381800627e01c00060281c0c00313ec0e00030080e0600005f407, 0x2b82c00070182000040700c0600028240802038201aa649adc521b07268160c080581ede03800026b080000235060000a06180f14c07000140806038201a0c5b838060600010040d, 0x19c4143c1d22c023006804000204ae926010d23048c27300400013600400080201c7008000140c0b0603876b005800c42f070001005180300008030f016000402ce2080001c1204, 0x582002a1008000e01008001206010140857]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 946323 513696 autsM_0 autsA_1 autsB_3 specs_3 [] 9 9 511 63 246 39 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 513696 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_1 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 1039856) = true := by decide
private def ptags_4 : List Nat := [0x5a2d5000562d500003b14b0003b04b, 0x5a4d5000564d5000524d50005e2d50, 0x5a6d5000566d5000526d50005e4d50, 0x5e2f50005a2f50005e8d50005e6d50, 0x5e4f50005a4f5000564f5000524f50, 0x5e6f50005a6f5000566f5000526f50, 0x5e9350005e9250005eb150005ab150, 0x5a2e5800562e58005eb350005ab350, 0x5e4e58005a4e5800564e58005e2e58, 0x5e6e58005a6e5800566e5800526e58, 0x525058005e3058005a305800563058, 0x527058005e5058005a505800565058, 0x5eb158005ab158005e7058005a7058, 0x5e9358005eb258005ab258005e9258, 0x5a2f6000562f60005eb358005ab358, 0x5a4f6000564f6000524f60005e2f60, 0x5e6f60005a6f6000566f60005e4f60, 0x565060005e3060005a306000563060, 0x56706000527060005e5060005a5060, 0x5eb160005ab160005e7060005a7060, 0x5e9360005eb260005ab260005e9260, 0x524e68005e2e68005eb360005ab360, 0x5e3068005e4e68005a4e6800564e68, 0x5e5068005a50680056506800525068, 0x5ab268005e9268005eb168005ab168, 0x5eb368005ab368005e9368005eb268, 0x5ab17000566f7000564f70005e2f70, 0x5eb270005ab270005e9270005eb170, 0x5ab178005eb370005ab370005e9370, 0x5eb278005ab278005e9278005eb178, 0x5ab180005eb378005ab378005e9378, 0x5eb280005ab280005e9280005eb180, 0x39082005eb380005ab380005e9380, 0x61082000590820004908200041082, 0x538820004b8820004388200069082, 0x6e082000650820005d0820004c082, 0x5a1020004a102000421020003a102, 0x5d1020004c1020006a10200062102, 0x4b202000432020003b2020006e102, 0x4c2020006b202000632020005b202, 0x43b020006e202000652020005d202, 0x6e3020005d3020004c30200053b02, 0x5990a0004990a0004190a0004c382, 0x5d10a0004c10a0006990a0006190a, 0x4a98a0004298a0003a98a0006e10a, 0x4398a0006a98a0006298a0005a98a, 0x6e18a0006518a0005d18a0004c18a, 0x6e28a0006528a0005d28a0004c28a, 0x4c192000539920004b9920004c38a, 0x4ba1200043a120006e1920005d192, 0x652120005d2120004c21200053a12, 0x4c29a0004ba9a0004c3920006e212, 0x4bb2200043b220004c39a0005d29a, 0x653220005d3220004c32200053b22, 0x4bb2a00043b2a0004c3a20006e322, 0x6e32a0005d32a0004c32a00053b2a, 0xffc00000ff40004c3b20004c3aa, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x11140000110c0000110400001054, 0x11340000112c000011240000111c]
private def c_4_0 : List Nat := [0xf90086af92f1eff800191aa89ff54d8895315456f6f77371cbf500f7eea0f700da20c1f12eef9bf700706ecbf600a8994df5001e1aa91a00191da91900a9eea9, 0xb7f82f9afce245090ac367f0086ab0b1a19899924c1af3452ac820086ab0b1a19f8f4f989991d529baceff3377f007c499d1d1e991d007c7f82e27c005153cb, 0x93388f16faf449cfe3840246f2a4efcf0021c8469ae4e603eaeccfedcf00cac4240785fa001615be1600524fce4f00f5191aa89f7f2831907f0071731a1986ab, 0x995053ce7f001a19f57f93faab0bfb33ac4f995053ce36003336c133001a1990884fac3734c1fb00f57f93191aa89f3190883a4faccf0bfa00191a903a884fac, 0xb8f223ef9b3100e38a07b3b8fa62b8001a89c44af527930b20c8479ae4e603eaecd2ed65dbfafc00b7ae41fa00f527930bcac4230785c40086ab0bf5001a194f, 0x569932001a3681314e89963239c1212bd5716eda3100f1242f9beeef3900361a19319032f5fb31007f31ac33310039333300361a19f53231899e2793c4f44afc, 0x311afb2f39e296472b84390084e3840034311ac12be27efb964aafaa855607acfb0021d4d571fb001a193390367f003a3436003734c134007f3232001a1955, 0xef9e9b23f500191a3990338931af534aaca6f50bb4b94465b7af00a6eea600191a903389afaa855607acaf001a3989199031e38bc184f147efe22e4a9e92238b, 0xda73001a1939a8f18baf9b922e4988ef001a19a89f3124902e23e2f5954684af00eeef8b001a193990898baff1f54afb3900f12e9e2392eeeffb003119e2a62a, 0xeeef0b07b91d00efc11a1939a89f318d85f5f7708999821d3452e2ac2a0bb4b94364b61d00706ef9f700ef85c11a1939a89f9b4999889520f77371f9f5007370, 0x38b054962821d42b2aa85d006862d25200aa8507390032ac1d311a199088388fb002549628219cd473da0b162b6ea87c46d79103d26407b6bb85405dde34001d, 0xac39341d311a6507625d2a89b7fae25444e14ab09f2569690032311a19d42725a3cb73250032ac39341db352fa385db0623e12be6800e38a620032ac1d311a19, 0x19a83432ac1d5d382fb09b5424965d00199e1aa89089239b924a5d0032ac1a34680769625d89540334001d311a19a89e27209cd4da0b47c99103d2c358030032, 0x1990892e54e22a8447469f95f627d669003432ac1d311a19a89e5dee070b52689089b7272344d6d0807e7678df5d003432ac1d311a382fb054962824d668001a, 0xe2ce466800327fac1d3431289ccf0b5d0032311a19ac1d345d693868b09f542824999cd6da0b2e49218f92e3e5841607e746d2e9dcebed34005d3432ac1d311a, 0x2b20d45d007f32ac1d38b0311a196839025196285d21a8d42b0200327fac1d311a1968a82fe22b8447962824d6680019887f32ac1d38b034311a5d9f962f51, 0x3432ac3139ce2e46e21200027f32ac1d38b0341a19999551c40b0002327fac1d3834311a19a89e27c49c5d072f23d60700327fac0bb0e38c621607d03e12be07, 0xe24703007f321a028951b01990ac1d3107e2252e49b8952007007f34f41a0289199032ac1d2a84b8472ef28baf9b07003102070b1249e22a468402000b07027f, 0x95ac619000bcd121600726f6cda12006d730b005650ce0700554f0300191a31327fac3402900339c4ce9e952e46e202001a02891990327fac315107a8034a84, 0x8445a525f12c30e21900021baac1091dae25003a388e1d000233870307169ddac79227458bf89ad3f14ce3e4e6aae85eeaecb5ed42dc1a00023387070323aa85, 0x272e4ce23132b5be521511c6d0673100423bdc3200065eba3100f4ca2e0035378e2a000233870719960323aa5b5ac625000233870307169d19921a8b1b208ee3, 0x2ee89ae1b090da1d27157da1a0002338707199689251a3121190002338703071999899231aac1081d38c60665ba3100028b338703169d8445e3a9f1f22a35, 0xc66557b5b23b110002870307169d45921a8beeaaf1f22a35282e4c32b5be521511c6d067110002928b870703cd169d21dac7712845d5ccf8f1d34baa5e32b525, 0x8615009d944c15000233870307169d7c199ecd116ea1d8152489ae1b1c5b520e97ba4c2ca61100aa855b08c6150002870703cd169d7c9e921a25e384459a1108, 0x23387113f0353169d48453bdb1a008dbd0c42ab0c00023387115303b33f3eb5be5238c6b9671900023387031153169d7ccd6ed8a14889ae1c5b520ea6ba1530, 0x915be4e696e80915c8c2270d8d1900023387113f0353169d484c42de1500023387110353169d487c9ecd6ecc1524195bc66408b5623f210c281ac84c42de0c00, 0x196465c6190002338711530352c66167d2190002338711530319b50c52c66167d20c00023319b50c871153035a65c60c00020c2333871153033f1ab3845a20c6, 0x2113319b515f4870353169d480c9b8b1d6309ba893538f31d0002113319b515f4870353169d480c9b8beeaec608991a1bf31d1d001e1c2a1a00023387115303, 0x17c0200087941f1f000252968936242a3528bada0a57d20a0002941d00028719000cad15000cb61100023387031153169d480c9b8b19b53f15f41db3f1f20c00, 0x287942622da9ba01f2d1ce38c1e2c23000c02ee8bf20a1a1b0db1d203058794262212da2e1f8c219e7c4d1ed62c21001e1ca71e000cee20d01314c021000c18, 0x919a465cd91a000287b53f0a00020af18bf0211a1c0dd2b405200101000296890b249d94929b48210052212596890a2428a00a000c022303b1362a350eba2500, 0x169d7c0a7778aae0832f7de221006167d21a005201aab30a361a8901000c5201aab30a36b140c01a62141a00020c01b3aa52b10340941fc00b127678d166d205, 0xf09b92514a989f1c1a00530707000c0201ae368703ad169d7c1ab521b3352425bfe0752701007679e12700747ae12500832f7de22400020c01ae368703ad1ab5, 0xe9f904e13d6924a2100020c0107873694b3221af1f21c262eb7c0da54521f98c5e30e66a990d0171c000207879422f1f2262eda441fe1843d1c000207940b8b, 0xaa92f114269fdaca1f4e84d63d477edd1a00020c1c0107940b8736b7c05221aa514098c5880e139f9b4a2100020c01078736b752c01a1c940bf126f22e5498c5, 0x2010c079459872236b7c063c551850913900400020c01078794360b1c1a22aa5141fa98c05240c588ad0e66139fd24a045ca40100021c0107940b871a217641, 0xf8ca260e00020107873694040eb76365c55451f8ca26040002010c04078736419214900813b60e00020c010794128736226a59047641d185066358a2bc080400, 0x5106c56263581fbcb7ccc93d13d94a47db1400015f46db130002010c0794120b0e069b924ad95f49ad0e0002010c9887361b0690c50865bc0600020794875451, 0xc07879436040e221485ee0654ce1ab6bcad3c09e1901704000201140787940e22850654ce04120b3608959ea313093db71a0001020c07940e59872204120b36, 0xcad03873689ae099414499b22621fb64065e1db434691c80517c28d0d1700266bb51700020401873689ae0994928522140001090e0004ae0700048906000201, 0x9e113c0f911b00021f1a00016017000204010cb6ad031440873689ae0994499b22173c054d43de09000102048736ae8909621f910594c8c2260d8d0500040102, 0x27d17b78e11b00016315000911110001641100111503191d360b1206070e144009d99e179b221be143208d932609001503193606070e1d0b1209d9179b22621a, 0x3c841a910f9e1b9b22054d43de0500015f1b0003193606070e15141b1c4013e143052386ab0d130009031936061d121440e113439e2086932613000cc01c0011, 0x5360600030505000c04b105001103191d14360b120607150ec513051c1075a9d10d183eb423621a919a4629d91e1781de0300091303193606070e1d121440, 0xdb0300070304050275743be084802b83e20300031d0300027c040003020200029d020003040300041604000b0901010001080100030b0b000c880b000611b507, 0x20107770100010725020011060701040502030a7885e024010007040203e17be0807d]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 1039856 autsM_0 autsA_0 autsB_4 specs_4 [] 8 8 255 63 216 39 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1039856 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,5,6,3,4],[0,2,1,3,4,5,6],[0,2,1,5,6,3,4],[1,0,2,3,4,5,6],[1,0,2,5,6,3,4],[1,2,0,3,4,5,6],[1,2,0,5,6,3,4],[2,0,1,3,4,5,6],[2,0,1,5,6,3,4],[2,1,0,3,4,5,6],[2,1,0,5,6,3,4]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 1039864) = true := by decide
private def ptags_5 : List Nat := [0x566b5000526b50005a4b500003b04b, 0x5a2c5000522c50005e6b50005a6b50, 0x526c50005e4c50005a4c50005e2c50, 0x5ab350005e9350005e6c50005a6c50, 0x5a2e5800522e5800526d58005eb350, 0x526e58005a4e5800524e58005e2e58, 0x5eb258005e9258005eb158005e9158, 0x522f60005eb358005ab358005e9358, 0x523060005a4f6000524f60005e2f60, 0x5a506000525060005e3060005a3060, 0x5e9260005eb160005ab160005e9160, 0x5eb360005e9360005eb260005ab260, 0x5e8f6800566f6800526f6800564f68, 0x5eb168005ab168005e9168005a3068, 0x5e9368005eb268005ab268005e9268, 0x5a2f7000562f70005eb368005ab368, 0x5a4f7000564f7000524f70005e2f70, 0x523070005a6f7000566f7000526f70, 0x5a5070005e3070005a307000563070, 0x5e9270005eb170005ab170005e9170, 0x5ab178005e9370005eb270005ab270, 0x5eb278005ab278005e9278005eb178, 0x5ab180005e9180005ab378005e9378, 0x5ab380005ab280005e9280005eb180, 0x5a18200052182000421820003a182, 0x651820005d1820006a18200062182, 0x3b2820006e202000652020005d202, 0x632820005b2820005328200043282, 0x6e2820006528200043a820006b282, 0x4c3820006e302000653020005d302, 0x6510a0005d10a0004c10a0004b90a, 0x5b28a0005328a0004328a0003b28a, 0x5d28a0004ba8a0006b28a0006328a, 0x6e30a0006530a0006e28a0006528a, 0x521920004a1920003a1920004c38a, 0x5d1920006a192000621920005a192, 0x5d2120004c2120006e19200065192, 0x43a1a0004c3920006e21200065212, 0x4c39a0006e21a0006521a0004ba1a, 0x6e32a0006532a00043b2a0004c3a2, 0x100400000ff40004c3b20004c3aa, 0x111400001104000010240000101c, 0x165c00001324000011340000112c, 0x169c000016940000168400001674, 0x177c000017740000176c00001764, 0x179c000017940000178c00001784, 0x188c0000187c00001874000017ac, 0x1ac400001ab400001aa400001a94, 0x1eec00001edc00001ed4]
private def c_5_0 : List Nat := [0x595558a1500050534d9d4d0044545aa14400786f80040400c3bc896100a7a8a998aa6000a7615f004aa37db0abacad5f4a00afae5f005c5f60a25c00bac17878, 0x70060a77ea116338599453300584286851d53004d5007500078bdbbc2611008056903077c07004d70b16a504a500078b173705c4d5fbdc2bb61046052691174, 0x16b62033257cb716009ea4a5a63300784a604c5c5fbdbbc26104445107b173427e1617a78aa320257c2000785fbdbbc26160a78a1008050764537e33167c8520, 0x3a9c34000825a36c2000b16a1600785c4aa78a5f60bdc24c51bb6104445007b173166369117466340700784a604c515c5fbdbbc261044407b1b373a78a427e17, 0x103a3d8e423437643a0095962c2f974200783aab5c0716106f0d97790a282d056d5758861f1d7b85223d0078071610208e9529963464373a00524f603700373d, 0x75c8e963412292b8d903666110f096f755f483f6c18004dab2c3997792e90127c7b1e120012188b1200780e3066903639003c36399c36002c2f972c00780716, 0x5f2509962500781e36383a4d07b16b67113a003b3e389c380078183a4d5c668f110f0e751e97280b33bd485f1e00a33333003a4d8f66182509a36c1e00783a4d, 0x11b177760707005e5b33070078183a0d2004040078ab1e363818075c9779282d0433902510050a676d035722850400b16a254d2500786535b16a5c6b1175488a, 0xab97792d0a110503902387276d03007870810511000778110d186467370c39961e0c004e51601e0078110d383491922f180007b11067341100b1681000780410, 0x2200bd080a970800046467b1032a08905f186c24496f20225743c08111937a460283bebf03000423229f22000472a10a5a8111027a2000a33f496f18007804b1, 0x2302000a23720a000704385f22216c341081111479898317026272316f5da0599f48248c250004a34081111479258f2621a0210004a34b41a0250034389b9a4d, 0x82710f0663027a481b8715007804085f216c2a1505881f1d877b240500042a085f21028817151a198f7b29150089831c1b5a59841700085f1489831702477293, 0x30007031564371e96108c90122b03000c03383491921015002c2910000703383410085f22216c250a97154b268f030007780403341008385f2221250a976c05, 0x97790b11bd010a5f1812000c7807041237660e0f1e095f186c49266f754816205758a01500780c07371e9b34660f109512095f186c494875120003360c000c03, 0x9b216c486e76260b0a72a05615000c781210010fb1660d4d97942d01000c780407ab126434694d669b0e97790b11bd010a5f4001000c78040737660f0e1215ab, 0x970200070c780412643410012a944d669b0f0e095f216c2648766e1516058206027a871b0100048111a01483591600070c78041012012a944d660f095f0e6434, 0x6e75095d061606007807036c5f126434018e108271060f0e69486e0b7c148347328b0600131b890b005659a109000c78101202944d660ebd090b9705002b2e30, 0x4d0b0006010c92010006340600050764060002370500010c8f020007780c10126434018e02944d660e055f062101000c7807101202944d660f6434018e5f6c48, 0x50b94050004012a0a000d0c10080104ab97790a110400020e0fa3414b71100007780f0f00085f0e00010c0d08080001780c0d0d0007b10c000b050769070002, 0x2070104b50100050301b801000603b903000204b40700070cb2040004027f02000210090200020f710200080e024b020005040824040010086c08000a]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 946323 1039864 autsM_0 autsA_1 autsB_5 specs_5 [] 8 8 255 63 116 33 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 1039864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_1 hmB_5 chk_5

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_2 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_3 G hModel
  rcases List.mem_cons.mp hpr with rfl | hpr
  · exact PC.solve_4 G hModel
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_5 G hModel
