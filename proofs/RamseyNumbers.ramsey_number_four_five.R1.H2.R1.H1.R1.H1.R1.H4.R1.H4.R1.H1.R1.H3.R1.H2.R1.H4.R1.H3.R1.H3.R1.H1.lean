import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[3,1,5,0,6,2,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 628384) = true := by decide
private def ptags_0 : List Nat := [0x7614b0007604b0007504b0007304b, 0x7c2630007c0630006d0630007624b, 0xc01728b1c00f18b000765630006d563, 0x51471000494710003547101800f38b, 0x51671000496710005d471000594710, 0x49a710005987100051871000498710, 0x59c7100051c710005da7100051a710, 0x5a271000520710004a0710005de710, 0x5a671000526710005e471000564710, 0x51481000494810005ea71000568710, 0x498810005968100051681000496810, 0x5da8100051a8100059881000518810, 0x5de8100051e8100051c8100049c810, 0x564810005a281000520810004a0810, 0x568810005a681000526810005e4810, 0x5d491000594910004d4910005ea810, 0x4d891000556910004d691000416910, 0x55a910004da9100059891000558910, 0x4de9100055c910004dc9100059a910, 0x564910005a2910005a0910004e0910, 0x568910005a691000526910005e4910, 0x59aa100051aa10004daa10005ea910, 0x526a10005e4a1000564a10005dea10, 0x4a0b100051cb100049cb1000568a10, 0x526b1000564b10005e0b1000520b10, 0x564c100051ec10004dec1000568b10, 0x526d1000564d1000568c1000526c10, 0x526e1000564e1000568d10005a6d10, 0x56501000568f1000526f1000568e10, 0x454618005eb2100056901000527010, 0x51661800456618005d461800514618, 0x45861800418618005d661800556618, 0x45c6180045a618005d861800518618, 0x4606180055e6180045e6180051c618, 0x564618005e2618005a2618005e0618, 0x568618005a661800526618005e4618, 0x5148180049481800454818005ea618, 0x498818004588180049681800456818, 0x51a8180049a8180045a81800518818, 0x49e8180045e8180049c8180045c818, 0x520818004a0818004608180051e818, 0x5e481800564818005e2818005a2818, 0x5ea81800568818005a681800526818, 0x554918004d49180049491800454918, 0x556918004d69180049691800456918, 0x558918004d89180045891800418918, 0x45c918004da9180049a9180045a918, 0x460918004de9180049e9180045e918, 0x5e2918005a291800560918004e0918, 0x5a691800526918005e491800564918, 0x51aa180049aa18005ea91800568918, 0x49ea180045ea18005daa180055aa18, 0x526a1800564a18005e2a180051ea18, 0x55cb180051cb180045cb1800568a18, 0x5e2b1800520b18004e0b1800460b18, 0x45ec1800568b1800526b1800564b18, 0x520c1800460c18004dec180049ec18, 0x564c18005e2c18005e0c1800560c18, 0x49cd18005eac1800568c1800526c18, 0x5e2d1800560d1800520d18004a0d18, 0x5ead1800568d1800526d1800564d18, 0x526e1800564e18005e2e180045ee18, 0x564f18005e2f18005eae1800568e18, 0x5270180056501800568f1800526f18, 0x59452000494520005eb21800569018, 0x49852000516520004d652000496520, 0x49c5200049a5200039a520004d8520, 0x4a05200059e5200049e520004dc520, 0x564520005e2520005a2520004e0520, 0x568520005a652000526520005e4520, 0x5147200049472000454720005ea520, 0x498720004587200049672000456720, 0x45c7200051a7200049a72000518720, 0x49e7200045e7200051c7200049c720, 0x5a2720004a0720004607200051e720, 0x5a67200052672000564720005e2720, 0x49492000454920005ea72000568720, 0x556920004d69200049692000456920, 0x558920004d89200049892000458920, 0x55c9200045c9200049a9200045a920, 0x4a0920004609200049e9200045e920, 0x5e492000564920005e2920005a2920, 0x5ea92000568920005a692000526920, 0x49ea200045ea200051aa200049aa20, 0x564a20005a2a200059ea200051ea20, 0x45cb2000568a20005a6a2000526a20, 0x59cb200051cb20004dcb200049cb20, 0x5a0b2000520b20004a0b2000460b20, 0x5a6b2000526b2000564b20005a2b20, 0x4dec200049ec200045ec2000568b20, 0x560c2000460c200055ec200051ec20, 0x5a6c2000526c2000564c20005a2c20, 0x4a0d2000460d200045cd2000568c20, 0x5a6d2000526d2000564d20005a2d20, 0x564e20005a2e200045ee2000568d20, 0x5a2f2000568e20005a6e2000526e20, 0x5a302000568f20005a6f2000526f20, 0x569020005a70200052702000565020, 0x554628004d4628003d4628005eb220, 0x4d662800396628005d462800594628, 0x558628004d8628005d662800556628, 0x59a6280055a628005d862800598628, 0x55e628005dc6280055c628004dc628, 0x5e2628005a2628004e06280059e628, 0x5a662800526628005e462800564628, 0x59482800494828005ea62800568628, 0x49882800596828004d682800496828, 0x59a8280049a82800598828004d8828, 0x59e8280049e828004dc8280049c828, 0x5a2828005a0828004e0828004a0828, 0x526828005e482800564828005e2828, 0x49aa28005ea82800568828005a6828, 0x5e4a2800564a28005dea28005daa28, 0x59cb280055cb28004dcb280049cb28, 0x5e4b2800564b2800560b28005dcb28, 0x5e0c2800560c280049ec2800568b28, 0x564d2800568c28005e4c2800564c28, 0x564f28005e4e2800564e28005e4d28, 0x5eb228005e502800565028005e4f28, 0x5547300051473000454730003d4730, 0x5567300051673000456730005d4730, 0x45a730005d873000518730003d8730, 0x51c7300045c7300055a7300051a730, 0x5207300055e7300051e7300045e730, 0x5e473000564730005e2730005a2730, 0x5ea73000568730005a673000526730, 0x45ea300059aa300055aa300051aa30, 0x526a30005a2a300059ea300055ea30, 0x4e0b3000460b300051cb300045cb30, 0x526b30005a2b3000560b3000520b30, 0x5a2c30005e0c30004e0c300045ec30, 0x526d30005a2d30005a6c3000526c30, 0x526f30005a2f3000526e30005a2e30, 0x49aa38005eb23000527030005a3030, 0x45ea38005daa380059aa380051aa38, 0x5dea380059ea380051ea380049ea38, 0x568a38005e4a38005e2a38005a2a38, 0x460b380051cb380045cb38005eaa38, 0x568b38005e4b38005e2b38005a2b38, 0x5dec380051ec380045ec38005eab38, 0x5a2c38005e0c38005a0c3800520c38, 0x5eac3800568c38005e4c38005e2c38, 0x5e2d38005a2d380049cd380045cd38, 0x5a2e38005ead3800568d38005e4d38, 0x5a2f38005eae3800568e38005e2e38, 0x5eaf3800568f38005e4f38005e2f38, 0x569038005e5038005e3038005a3038, 0x51aa400049aa40005eb238005eb038, 0x51ea400049ea400045ea400059aa40, 0x5e4a40005e2a40005a2a400059ea40, 0x49cb400045cb40005a6a4000526a40, 0x4a0b4000460b400051cb40004dcb40, 0x5e2b40005a2b40005a0b4000520b40, 0x45ec40005a6b4000526b40005e4b40, 0x520c4000460c400051ec400049ec40, 0x5e2c40005a2c40005e0c40005a0c40, 0x568c40005a6c4000526c40005e4c40, 0x5e2d40005a2d4000460d400049cd40, 0x45ee40005a6d4000526d40005e4d40, 0x5e4e40005e2e40005a2e400049ee40, 0x5e2f40005a2f40005a6e4000526e40, 0x5a3040005a6f4000526f40005e4f40, 0x5a704000527040005e5040005e3040, 0x59aa48004daa480045aa48005eb240, 0x5e2a48005a2a48004dea480045ea48, 0x55cb480045cb48005a6a48005e4a48, 0x5a2b4800560b4800460b480059cb48, 0x5a2c48004dec48005e4b48005e2b48, 0x4e0d4800460d48005e4c48005e2c48, 0x5a2e48005e4d48005e2d48005a2d48, 0x5e2f48005a2f48005e4e48005e2e48, 0x5e5048005e3048005a3048005e4f48, 0x564d50005e2d50005a2d50005eb248, 0x568d50005a6d5000526d50005e4d50, 0x564f50005e2f50005a2f50005ead50, 0x568f50005a6f5000526f50005e4f50, 0x5e2e58005a2e58005eb250005eaf50, 0x5a6e5800526e58005e4e5800564e58, 0x5e3058005a3058005eae5800568e58, 0x5a705800527058005e505800565058, 0x5a2f60005eb258005eb05800569058, 0x526f60005e4f6000564f60005e2f60, 0x5a3060005eaf6000568f60005a6f60, 0x527060005e506000565060005e3060, 0x5eb260005eb06000569060005a7060, 0x5e4e6800564e68005e2e68005a2e68, 0x5eae6800568e68005a6e6800526e68, 0x5e506800565068005e3068005a3068, 0x5eb06800569068005a706800527068, 0x564f70005e2f70005a2f70005eb268, 0x568f70005a6f7000526f70005e4f70, 0x5eb280005eb278005eb270005eaf70, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010994620109146201, 0xa44620109c46201094462010b946201, 0xbd062010bcc62010b4862010ac46201, 0x9988201091882010bd862010b546201, 0xb9882010b1882010a9882010a188201, 0xb5482010bd082010bcc82010b488201, 0xa44a20109c4a2010944a2010bd88201, 0xb50a2010bcca2010b48a2010ac4a201, 0x944c2010bd8a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0x9ca22010b54c2010bd0c2010bccc201, 0xb4883010bda82010ace22010a4a2201, 0xbd083010b5083010bcc83010acc8301, 0x99ca301091ca3010bd883010b548301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd0a3010b50a3010bcca3010b48a301, 0x9c4e3010944e3010bd8a3010b54a301, 0xb48e30109c8e3010ac4e3010a44e301, 0xbd0e3010b50e3010bcce3010acce301, 0xa4a230109ca23010bd8e3010b54e301, 0x920c4010bda83010b5243010ace2301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd0c4010bccc4010b48c4010ba0c401, 0xb4904010a4904010bd8c4010b54c401, 0xbd104010b5104010bcd04010acd0401, 0xbda84010b5244010bd904010b550401, 0xa24e50109a4e5010924e50108a4e501, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbcce5010acce5010b48e5010a48e501, 0xbd8e5010b54e5010bd0e5010b50e501, 0xac525010a45250109c5250109452501, 0xbcd25010acd25010b4925010a492501, 0xbd925010b5525010bd125010b512501, 0xb5245010ace25010a4a250109ca2501, 0x9a506010925060108a506010bda8501, 0xba506010b2506010aa506010a250601, 0xac506010a45060109c5060109450601, 0xb5106010bcd06010acd06010a490601, 0x94526010bd906010b5506010bd10601, 0x9c926010ac526010a45260109c52601, 0xb5126010bcd26010b4926010a492601, 0x9ca26010bd926010b5526010bd12601, 0xbda86010b5246010ace26010a4a2601, 0xa25070109a507010925070108a50701, 0x9c507010ba507010b2507010aa50701, 0xa49070109c907010ac507010a450701, 0xb5107010bcd07010acd07010b490701, 0xa4527010bd907010b5507010bd10701, 0xacd27010b4927010a49270109c92701, 0xb5527010bd127010b5127010bcd2701, 0xace27010a4a270109ca27010bd92701, 0xa45280109c528010bda87010b524701, 0xb4928010a49280109c928010ac52801, 0xb5528010bd128010bcd28010acd2801, 0xace28010a4a280109ca28010bd92801, 0xa4a290109ca29010bda88010b524801, 0x5a883110bda89010b5249010ace2901, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x5a8a311083c83110838831107b48311, 0x6b0a31107aca31106aca311062ca311, 0x9b143110731431109ad4311062d4311, 0x6b1631109c1431109b9431108394311, 0xb3d631109bd631109b5631109b16311, 0x628c41105a8c41109b9831109b58311, 0x62d4411062cc4110828c4110728c411, 0xbb14411073144110bad44110aad4411, 0xac144110bb944110ab9441108394411, 0xab564110bb164110ab164110bc14411, 0xbb584110bbd64110abd64110bb56411, 0xbc1e4110abda4110bb984110ab98411, 0x6b1651108c1451108b1451108ad4511, 0x8bda51108b5851108bd651108b56511, 0x8b946110839461108b1461108ad4611, 0xbad44190b2d4419062d441908c14611, 0x83944190bb144190b31441907314419, 0xbc144190b4144190bb944190b394419, 0xb35641907b564190bb1641906b16419, 0xbb584190bbd64190b3d64190bb56419, 0xb41c4190bbda4190bb984190b398419, 0x628e51905a8e5190bc1e4190bc1c419, 0x6ace519062ce5190828e5190728e519, 0x62d45190838e5190730e51907ace519, 0xbb14519073145190bad45190b2d4519, 0xbb165190bc145190bb945190b394519, 0xb3585190bbd65190bb565190b356519, 0x62d47190bc1e5190bbda5190bb98519, 0x9b14719073147190b2d471909ad4719, 0xb39471909b94719083947190b314719, 0x9b1671906b167190b41471909c14719, 0x9b587190b3d671907b567190b316719, 0xb41c7190b3da7190b39871909b98719, 0x72906210629062105a906210b41e719, 0x7ad062106ad0621062d062108290621, 0x839062107b506210731062106b10621, 0x83946210bb146210bad4621083d0621, 0xbb566210bb166210bc146210bb94621, 0xbc1e6210bc1c6210bbda6210bbd6621, 0x73148210bad48210aad4821062d4821, 0xab94821083948210bb148210ab14821, 0xbd948210bc148210ac148210bb94821, 0x7b568210bb168210ab1682106b16821, 0xab588210bbd68210abd68210ab56821, 0xac1c8210abda8210bb988210ab98821, 0x5a927290bc1e8210ac1e8210bc1c821, 0x731272906ad2729062d272907292729, 0xab147290aad472909ad4729062d4729, 0x9b5672906b167290ac147290ab94729, 0xab587290abd672909bd67290ab56729, 0xac1e7290ac1c7290abda7290ab98729, 0x6b169290a4149290a3949290a314929, 0xa41e9290a41c9290a3989290a316929, 0x62d2831082928310729283105a92831, 0x7b528310731283107ad283106ad2831, 0xab948310ab148310aad4831083d2831, 0xabd68310ab568310ab168310ac14831, 0x7314931092d49310ac1e83109c1c831, 0x6b169310a3949310939493108394931, 0x72928390629283905a928390a356931, 0x7ad283906ad2839062d283908292839, 0x839283907b528390731283906b12839, 0xaad483909ad4839062d4839083d2839, 0x83948390ab1483909b1483907314839, 0xac1483909c148390ab9483909b94839, 0x7b568390ab1683909b1683906b16839, 0xabd683909bd68390ab5683909b56839, 0xabda83909bda8390ab9883909b98839, 0x62d49390ac1e8390ac1c83909c1c839, 0xb39493908394939073149390b2d4939, 0xb3569390b31693906b169390b414939, 0xb3da9390b39893909b989390b3d6939, 0xaad4941062d49410b41e9390b41c939, 0xbb149410ab14941073149410bad4941, 0xac149410bb949410ab9494108394941, 0xbb169410ab1694106b169410bc14941, 0xbbd69410abd69410bb569410ab56941, 0xbb989410ab989410bb589410ab58941, 0x390820ac1e9410bc1c9410abda941, 0x59082000510820004908200041082, 0x4b882000438820006908200061082, 0x640820004c0820005b88200053882, 0x658820006d0820006c8820005c882, 0x4a102000421020003a1020006e082, 0x6a102000621020005a10200052102, 0x5b902000539020004b90200043902, 0x6c9020005c902000641020004c102, 0x3b2020006e102000659020006d102, 0x5b202000532020004b20200043202, 0x4ba0200043a020006b20200063202, 0x5ca02000642020005ba0200053a02, 0x6e20200065a020006d2020006ca02, 0x5bb0200053b020004bb0200043b02, 0x6cb020005cb02000643020004c302, 0x6e30200065b020006d30200065302, 0x6e5020005cb82000543820004c382, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6510a0006c90a0005c90a0006410a, 0x3a98a0006e10a0006590a0006d10a, 0x5a98a0005298a0004a98a0004298a, 0x4b98a0004398a0006a98a0006298a, 0x5418a0004c18a0005b98a0005398a, 0x6518a0006c98a0005c98a0006418a, 0x43a8a0006e18a0006598a0006d18a, 0x4c28a0005ba8a00053a8a0004ba8a, 0x6ca8a0005ca8a0006428a0005428a, 0x6e28a00065a8a0006d28a0006528a, 0x6540a0005cb8a0005438a0004c38a, 0x539920004b992000439920006e50a, 0x64192000541920004c1920005b992, 0x6d192000651920006c9920005c992, 0x53a120004ba120006e19200065992, 0x64212000542120004c2120005ba12, 0x6d212000652120006ca120005ca12, 0x543920004c3920006e21200065a12, 0x4ba9a0006e512000654120005cb92, 0x5429a0004c29a0005ba9a00053a9a, 0x6529a0006ca9a0005ca9a0006429a, 0x4c39a0006e29a00065a9a0006d29a, 0x6e51a0006541a0005cb9a0005439a, 0x543220004c32200053b220004bb22, 0x653220006cb220005cb2200064322, 0x4c3a20006e32200065b220006d322, 0x6e522000654220005cba2000543a2, 0x4c32a0005bb2a00053b2a0004bb2a, 0x6cb2a0005cb2a0006432a0005432a, 0x6e32a00065b2a0006d32a0006532a, 0x6542a0005cbaa000543aa0004c3aa, 0x5cbb2000543b20004c3b20006e52a, 0xc000000040006e53200065432, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0x114000000c4000000bc000000b4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x334000001d4000001cc000001c4, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x67c00000674000005fc000005ec, 0x7ac000007940000078400000774, 0x7f4000007e4000007cc000007bc, 0x894000008340000082c0000080c, 0x8b4000008ac000008a40000089c, 0x8ec000008dc000008c4000008bc, 0x9140000090c00000904000008f4, 0x9cc000009b4000009a400000994, 0xa2c00000a1c000009fc000009e4, 0xabc00000ab400000a5400000a44, 0xbb400000aec00000adc00000ac4, 0xcdc00000cd400000bcc00000bc4, 0xd0c00000cfc00000cec00000ce4, 0xd6400000d4400000d2c00000d14, 0xde400000dd400000d8400000d7c, 0xe2400000e0c00000df400000dec, 0xef400000e6400000e5c00000e3c, 0xf1400000f0c00000f0400000efc, 0xf3c00000f3400000f2c00000f1c, 0xf8400000f6400000f4c00000f44, 0xffc00000ff400000fa400000f9c, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x1074000010640000105c00001054, 0x110c00001104000010840000107c, 0x1134000011240000111c00001114, 0x115c000011540000114c0000113c, 0x1164]
private def c_0_0 : List Nat := [0xc4588000616c3385f0c000c2b8630b61600008334610000ed70d3010000df1184f000082ffb0106e00310621c9213c10112258dd8100000418c7083066362281000009f9632482006eee810000ccf8830804f1865158304f, 0xd3a0001b9122240001b946d3800180e9ad3600308668c2adc734e21ccf8c74d00009f86310621c058c733e00c039a000037c0380400037c0180000649cb199c00020c2596000020c2392400037c278c400037c2988400020, 0x40cbf51000204d2dac61f49d86ddf0ab158f7f0e800c378770d80006e518969136ee5180003728a5140003761ac1c89ea10000819ab35000081846a00000dc9612c0000dc96e9f00013f4de20d3844b4eb8cd3c0001b913, 0x1864119f77840ec5531b680690d1b91720ca8ee6a30018670aea2118ec44831069a08cfbbd4c3a0001031062000010336c3200324e58c63885f469cd3a519bbe15c2f8670eb0d0ee08b513ca7a4d2c463b07627d70b800, 0xd4800183877c32fa1f51456e0d10d03610726e5edbe2074c4054b3a6a44bf5300060efa1f5145795a94111f1688d98d06a5000f29eb022d4a000813070eefa1f514567da8846393760ec41c8a7120db9886a3794d50116a4, 0xc2d86f52e157d45170bb700efa9c1cea66c3aa753000d502446531a72c4c455b757b6460dd385d52000f91a06efaa0000223e4ed9b0839d4e001edbe2153a9400617c9396318e21204c1c3be1dd49a97530223e4ed9b0839, 0x764e58470ca752f3cfa6a9001a930fb586af9272c631c42fa30b61bd4cee0558a97c9a98006a46aed61f461fc9396318e21c2d86f52e157d45170bb70d4da858e6a8123aa46503872da98006a46aed61f461fc9396318e21, 0xd42c7048bb26be23898eaa72a2a5e102325ec7b548000ef86751090753aa9caa1707408db0bc20727cddb6ab000081976aa000f29dc0ab152f9354877045a89e789075285cf9b617726e465344d52001dc0ab795a858e091, 0x46c7b56000070e4deda17078ecb5508ed56001f4217639a734e94675ae29a76a93eef2b5480034a7cda16a9000ec1d888ed4c00010311d480030bea46aed63536a9c2e003548ab72a240473b2d5200354be87d4515b86ab, 0xeefa1d4b95d562a70fe1bd4af901c6ac000c1d8e08dd560030bea40eed65f46a6d52ecb5588ed39a74a36aa75addda70253e8f2b548000eec7355be87d4515b83b26be23b55395153ab012821795aac00342784461ba12f, 0x40cd83beae11c68d8530a00008196b1866245991b27341ab8006176b3a9324e58c6388754e167d1854a36ac11c1dd8e1a07d4515b861fc37a975683873c2a5dc131684461c2b9122867d9c360155a940031a6be0e356800, 0x6386835608ed4a85dd4053190c298c32767ae15ba39126267da136201803000037018030006176b3a9324e58c6388754e167d1854a36ac11c1dd8e1a07d451590b70d43a9446b937500e05405373cdb9853277226f752800, 0xd52001f43ea28adb98e3216e0ec1d46153e414c646ae630c9da3b7425e6f5e1ba8000dd1c88253eaf08de83b64fab0001f7042f2b54800621a91a734d04ba9400617d481ddace49cb18c710be87d451754e15c2c519b8321, 0xc638870bb59d481df5080c6b0c4352946d56ea1c98a8018001c98380eefa1f51456e1aa756ba868408498bca750001f43ea28adb990b70752461c29dc751ab1d40007d0fa8a2b6e0eec7190b93070ea754b4234a69b563a8, 0x7d0fa8a280c186c1b2d877c3214f4e69d28ce21c5377ca608b2ab7276d9581ce577bef780680d0000df2b65600008329e5300180300e02d4231045b1c7305185366075185f2ee5b0000df2fe170000832dba8000fa324e58, 0x299aa9b436f6ee6eca5e9d232e39c6b817d5a81a11a3186ec9d8338118e04003b966a13ddf620d420305331069c324068007d0fa8a280cc0030f00b06c0596c3be190a60359f0c4116d99b099f072d0ddb024044f3406000, 0x72c2450bb59d4d98000050296f2b2f800c7a29b2e800258e05af9f7d54cc8f8a17766cc8001316e0dbcc4b81000cd43bbb90a0034963816c0db58fb073e252f1e00cd418f45300d0000831e63c000ee49669f6c0db4f8989, 0x8196b2d000cdc27bd37a58801269d652c9dd03193ee7d5afb187024c18c0002624bf573693467d8de3a07400019a80d0421dd9bb1fcc0f4de902425ec7b3000066a1dd83b1f6380341092c664d81b69f1c799758865f, 0xdf126ae00008312e60000f9df4850664001b6b816300019a87766e03410e606304b19969f6c0db4f89896df97df06ac04814de6be9d38034006aa65ae834eea964668f56000040c8d91800040c9354800652c9cd1ba0, 0xd60000450c861fac00002061ec3c003350eecdca2b320a65298f303d58323136afd43a74890ac652d24df303001881b8e60d5dabc003350eecdc06bba78c085eab1828acc82994a63cc0f560c8c4cd0c896206e39835700d, 0xc79ab196b07cbac418788ed68001f23e2071acc0028dcb629b54be237c6f1c7eb2001a858a307d402acc48c367bac40030366a1dd9bb320a7ac3556ac724cb5838a6741a80dceb000189b57ea133e2b35833d692450df390, 0xd63ac000020ce1ac40028d66a1dd9bea0620d6454eb3372ca4df342716084cfbbfd680935800001aa35f2b350eecdd81b606d1ac3588acd65a8324e58620d67188a9c43accdcb2937cd0810bc177e0935a6153e2c0c006aa, 0x7d030f58000040c8b590007acf1812eb000003581be00a8fa9f5ab16280014683c7cac0c003350eecdc06a8d7cac0ddd3dc72e143586a1628c37106a91566fc27b8f6847c4de021d68efc1200d000cd43b8acd6029b59671, 0x28ec0b5b80066809011bc86dac74a3eb6000514963c87900001282679fad400020668cd00000dd42c1d86eb0d680031004fd3fa8300601607ac0963606da7c4c4e3cc08da31ee0637782359609c14ce19f821772150283ea, 0x79af25d59f4792001edb957d414db9bb73460edc2b607cc690ddb91d760019a335075ae80000d0a9ad18a3030a0ac59a6b578dad9ea12c6c0db4f8947d6fae18e8c50a6d45e6e9f67c23dd93ab42fae400020659ae000050, 0x6c0db5e48240467d98331d6e8ee061989075a81b83e46bae50dc916190d19e48007d0515b6b6078ccd1ea3c23e3aeb5c3957b6dade4b06186c3b5d918684dec461a3764f24003857146ef5d800040c39870007d051429ebb, 0x7c8f74dc853d41ac9831dc186e11b5800772e599a052d72fa5f2945376d81b6b6bd64c274e9b967cef4619f1d707cd0b88c6f2d648c08f70ed8c8b36b000cd35d0527bbae4006b40eecd18a00d6061535c8557d1ad4a2bc6, 0x18cef400334d74f91ee8a60a7a81871b9204cadac912190c19bc80001ac0ddc825770e59b5b140ee09b5aeba7acf90970a618cc3897000790f29b69f325cc5c9700062803581eb40eecd1e4bb904a099eb3446d6ee1e403a, 0x42cc9eabd328a519b031c3e285f5337900003581bb904ae59b5b147704b9bc8217aaf4de53c86c0db4f8e3ccbba835a3586afa990bb1c3122a59c3dd1904b8003bd18cc71e7bc9d68001cb3b93f0f24000372264b586b77, 0x150c39848c4376ddc9700001ac0ddcb6b628de72e8a6c78f644594518996d8e36dd604c9bbb790004b806b03772095cb36b629a81bc8a87cbae410bd57a6ed8963bd18cd818e6ab3e2f25ccb77372de4006a06b0c39ab8c7, 0x150de5b4393313aadb400001a4b82a36b628c0c3b855669ad5e330961c2a0813e56b2d3b5d12c784de4123da60c321cc8006dada0a3b79000f1b2e8a6c78ef8961f16c0c240036b01ac0ddc92e6f21dc13334d72149f2be9, 0x6d1974536716138f358825116514623cf638db49912e000034970546d6c5181b6828afa028379562c38128a879ef21273c16d0000a2be878c4b1ea6b66f2001cc80d25c151b5b036dada1bceb76d00035030e018de40036d, 0xd3b8c5bf621c2cc0cfb3c36f86f18480065aec01d21773ec0c0000d6dcdb5b03bb730f849969f78c13f29bd4c407d897649cb18c710e15760ec90b92e00195061e5b60c1dc1233425c0000692e01a00181b146d64b82a399, 0x6124b006be6078095e982149dae9ddbe47878689869c6d4c500000d7cc0f1e3bc649c095eab09000035f303c6c0db5b71896de4b8a669c72cee7083d9c34094993d661380334e013e3809c2118232df8990007ada8324e58, 0xd54c435080d7ccf81f0850194031ac8c7152239ca31400013f10653ca996d8480001af981e1326124b027e53c40c530c621c6399f2a145cb6f81f085526400099309258035f303c628ee5df054c34515f0bea562c5000132, 0x71ee34ee368000ca5be1bc6d0000993350eecdc06b14258ee9e3945d3ecc8a505363cc500013266a1dc06be609f88350b0962199f18e21c30c04a2be16280e055bdc69c31810b4b6280009904fc40cd43bb09ccf8c710e15, 0x602d2f0f821c36ef9a7038156f8c9900009f88350b09d4ad608112e000035f313266a1dd9bb146c0db9b404f61388188667c638870c615603ab34e3e125c14c55bde6b22a40680066ef9b4fbc73e3ab0123c36d1a77549bc, 0xd56da02ab9607a0f1e2b6b001ad5e68c76d00034ee9c6eec500012e66acd0128237a8c24003d37a408c9900009f8803bb09d4399f18e21c2a4b8991026b2d3810bd304baa8471f77644b80007725c13f10309ccf8c710e18, 0x6e8d0464bbe001a85a23bb3720f5ce39f0004b827e20ccf8c710e15d7186180b0e612cd19a93249c7cdeb314764090fb6ab636515d70540aafadcc80025c13f10667c638870aeb8c30c0587309668cd4993d4698938f9b14, 0x20423350bb273fa774e3143e8e601eb960a8ef9d69a311cd198080009f8835092ed70c259a335264e7c2ab9607a2adb0bc53e8e7c003b209f8835092ed70c259a335264e7cfa36107ae71cb1b90a8ef9d69a311cd19cf800, 0xcd6c2400602c066e702e076020000684fca78809733466a4c980e54cab95b2b8a5370c31a183b048eddea0530a4939f5bc31886e5a512e000c2580b4d6020009704fc4199f18e21c2bae30c30161cc259a335264dadccb4e, 0x1acd19a8257ac4b3591bb3b8e6452b0667c0ec1269c76ee10292b17d0e7c003e37c40e9cc80025d883576600eec1f4e610d6389b1430969ad3b15e6fc58140ee3846d60001066e69c0001be2969a002ffe69ce39b73566c, 0x15158be87a6000100377a788b3c626c4adc7123710019db3bbd30000dde7bcf0019d33abcf0019c7393c8000e7c530c4ce3ac5cf800c0180497344602daf5933573e771ba8540aaac583be8d38e7c0012ec01805a2301, 0x6c24b1deb34076091e1bbd0004b83be6f77a5219c3bd001ac5e43cf6e384184b4ece24bb57e796598a31e66f69b8f82862bc84e11d3e2c7b868722648c8ecb000020c86f70003357a6c89960000419e591384658e9cd0b22, 0x6c27cb1e63d14acf8a292c7a0e7c00600c024b806b9f77ad11f0b6b658cd19aeb2d38771838556ea095eb3c52580f01d33e7c8295b5800c05a74d03617c2001cfe00c024b8068c4c21ac584e7169c2959660237022d86343, 0x66ac8b5c3550a87d1f435018b8a40063bd7189400020c6d89000037c697fc00037c66e7c00020c64dac00600c024b806b6b73fac596671c046e052bbd686cb00012cd3e7c8f8b6677a0009736bd3e034623070aa099dc83d, 0x14cc88006b1790f3db8e7101a295a19b8cf24b9b5b9fbff8931be38c738eb12e00c0381303608c13a7f14b616380f45307704cd6d916326aa325f43a628e241afb22001829816320004bb4fe293e9aada86290019e43b826, 0x67f8bb16b3466a0ec1205476efac29b090004b99112cd62f21e7b7101b9c452e10612d3996600c02eedbb8a6602cfb57e79c51811a6e06c5782304e29cdf8b0281dc708c24006b2c644571480001bac7388a5658c89ddb56, 0xc57acb1634e00188027eaecc1a8184e26c79a8b1f1a1c85ae1ee648c8991d92800040c95910006598030092e01bac7388a56444b183309d3eef59f36bc04299cfeaf7317ff1462469b8df15e38c738eb1288d42e7d19c3a7, 0x6eefaf4f9f20a4c719a877c64001bbb441898b0006b2c598ac00020cb38a00062528b8434d912d3ba7c96380c4a0034f69f258dd9e8912d3984312800d40c25c2610000c89a738400188027eaecc1a8358e26c519c5a6b25, 0xc4ed371562b6447730cb880a402c05800c4013f4f9f2638d875032371ae3cee632d5d9831362769b8a9dd335d538b4116a70738b9ea8516b8fadd79a1114c69a8118632c11b380b37cd01a31f5204e798a83b01600196388, 0x258515dd37614b8cf1a69f639a9c28baf01645cd2363c6c001bbb561898d00062009fa80459f26ad8cc0062009fa8357660c4d89da6e2ac56c88ee62c77ba7f0cb997c4f8f549bc23002db8145c64001f5e2009fabb30626, 0x69b8ab15e2dd40c88ee62cd3e7c9deb6163808b53839c5c145ae1a16358cb1b634c5a0031004fd5d983136a0c6829461bbac680031004fd5d983136a0c678d34fb6167c29b1a000c4013f57660c4d89da6e2ac56c88ee6a0, 0x75eed3218530480eddbb62000c4d9888ec860018d87765803759be30766f4de6426262a854b47c84000ee08b638ebc8a8c3670d2481642000cb1dd80d7a230da1b5637a29b59e32001a7cf931cc5c0031004fd5d98313627, 0xd40cb006b6266acd31004fd5d9831362769b8ab15e2e6eeeecddb9914c2958b3560480eddb8520a6faf16800c4013f57660c4d89da6e2ac57a831680d6581df17377776770ddb8fc647c49631bc8429852b076b6455b11a2, 0x66ada34f9f204cd859f03d28aee5f58546d0001ab12c60ceedb403d6d0001ad80d66acd1ab642048d49b43680000ec123c2c840035032c01ad899ab34c4013f57660c4d89da6e2ac562946188a75e7c9ddb996ee6ef19000, 0xc88000ee0c3774dd852b99374f90de8aa68d90c001dcc58cd59a0c414ce64541ba7c98c86188a75f8c800334624d401da4e78d8c80036266acd31004fd5d983136a001acb316e326d022dcc03d14cf91cc83b150c4b16800, 0xca780f03e05ca60031004fd41abb30626c4ed371562bc5ac88ee62c77ba7db11f26c38c99a335c86cf8a2bba6b6d0dcc9ba7c9ae81d9bd62a02f223b972c93b23bd572a08c29373c92000fb9a56fcf5527647000ac464bea, 0xcfb00601c0444b29b4acaf960001a0372d872b800cac680d0000c41a81b1649c5bac827b2264a7c8ee62ccac00300601ca8ee9cb92c11413f01620caa0032a0a5cb8ea32a00014b8a32d649ca795000657cad8032ae01, 0xccb9fb330c514ef65b88000419f7320000419930f000c3987b0e00006f9ef3600006f98b31000d55a8b2d310d4824335800d4199f18e2125da970ee6a00189427e9bc2b880a2e21c6399f2ae53cb196734800116299b0e59, 0x7c6f045582278cc61eb65e000d8b0f61e001a872de6762185f52631153885f2be6c2aa34a331cd5024465396c3c001abb5920585c00362751ac5dae5cce799f5265e79f8c70bb71c439873d616cc59b30e663cf987f0f664, 0x654ca1bb1456e0c808c328000ed199890cc200333e31c438570c83bd48680f9344c2e2445533361867f2f000c519adb8e1ecbd87800628cd6d8b29b10cbd97800362ccfa9318e21c2a51b2f1f1258d832f000774515b7039, 0x72d978006196500eb1461ec79a8b2d39bd41a931f890c82d61ee08cc8b9232361e001865943996c594f33e5ec638870a946638d841ce1e000e49b8b710018a30ce6b6c4dc729e1eccec435203bc638870a946cbd984cf9f1, 0xcc200350617204d6054be50766e05530ccbc0035090212387d8e61b28d9a30f000c3586f0d800c338a19403a732dc70f3e6072a372f6a2cb4e6f506a4121a85ac102650001b8b62ca7a8733ea4c638870a946639aa0488ca, 0x74200350667c63887526a2c3387446146762d8448310074f981d9b8654694d3391cc2003526a0d44ca30c9b9073979a2022cc2231d83b1120c41adb4807468df2b46155978006a0d45865abb5867e2a7531a17ca0ecdc32a, 0x28b825dd0a5c1ba89963886eefaf4f85266a1dd86b3763e29b3094964a0018f36a077984001a176382daa8906b6d688160d000771d8eb8c1f91f510216a182b06e0bc1600351328d41a930f65ecc2d5dac090153a99d0a17, 0x61999000328c33a89d0e00c0380b1032209f98b3183a7ccf945303951ac1d86e9cd3e465b6945258f45d0800d55aa4d2e6300180300e020762958330c64a6f731000d4180300e2009e4b1c6b8f3b8c8f1e604c7b81992e08, 0xd4ed8428839cccf958d03b370ca9c639128a461b8665000d88816a1caed10f9361072089debd5d4e2333366c3eee77330006ead0862e6c000d8b50b443e4d841cbe573a6e0d2b91ccc0032de647ccf941ce650000ecdc0a5, 0x6f9472880004193f2780006f9332600004192b25000074d88a3666cb2c430b8a9cda001b1657d42d10111f277ad841cbc10766e1863911546f1a3666000e85b1328c3399733ea4c638870ae1628d86f0f902d4395da21f2, 0xc438c733e64746299e3ea17ca0e5d18006c46e453344ccda7de3800c01805f0e4a688f1c459f1746e8c001f2d3ed8725000651865d0b62ccb9b725615c438c733e00cb792f00e4cc9b93b27e50ca39481162c7c26e5d0800, 0xc35a69d1e3cc818f81d9b86182a9abe17119a85d8ba40a2695cc39134d934006aa62024326000c32ca1d0e1ad34e8f1e384c818fb526a237397b50891204c71ac69f78eddc6564b000081f4ba7120e999705278e001b1616, 0xe85f03b972ce8c463b1d707dd943417c8694dc38b742000128266a8e8c000c57d41530cea20a4231d86b8754ca1db8233ecd51ea8227420030cb2874386b4d3a3c79a89c2640c7da9325e4c074f981d9b8c9aca994000, 0xc9ed21a31a37c0000dcb61c9c69b2780020423350ba40a39b326e4e000eedcc1f8c9a003266a0d3af830d64bd34d634f902688f80003c7120325d364b0018798a1460444c9f0000754231f46a274e151d500018a231d3baa, 0xc96d608108cd42ec1d8ba418af801cbe9372149a23b80447d5dfbe0000231d2102d42145d8be6371938d2b98722699f0000754e935c0c50eee9f0cbe0754001f064cd4192dac102119a85adbb0762e90628517d2149f58c8, 0x159938006a4d45a81f061ec99865ac102118ec1d8e4b7ccd84dc37b34ccab271f73f0f17270006ff9b32139314f93800619688d20fc1a5346dfd9537b048dec00328c326e41cb44044efde0023c96003516a4c99a8194619, 0x4ad4da092c378dc19e91870e524066b4c3c0035d3280a01df2d80cc2e15054b10c3c0018a6a2d70231f0000d45a93266a0c32f830f64e62851811132628003526a2d40f830f64c65186727090762e550b852192d85eee4b, 0x3ecefdd0800688eecdce4f000d6053e6a621a830f03c7c5864dc376c9da88466b8726d7327beb718148dcbde6b80002894818cc1f27800caeef5a264e001ae99407725c03750146d4387b0b8a9154c41ac03c074409dcb1e, 0x78cc61e2000c32d6335310d40cf1d0e5073229df2651119949cb83b650cc1d08003e267dbb652000c69cb0c5296fab28800c9cdd9dd1b8ca00030cb106b1a8183ba1d4429c46399761ae1c9baa7c0ca028b5cc9ee5ddd022, 0x230dfdc0a4e7aae7800358cd5a88f8b1a7438675035b678e586294b018fa0a2e517c8e7b2b88f690ce9a311673c001adb3cd74ee1e203b154c759d651ca20019ab34046e05e1340772458de94b28ed21c2b7f3b9944003c4, 0xd4867f2be31cd4e7853b44691884f888c7267cb0b0c5c3451728b200a6e75c39166c6ce847e5e000694df39d73a0008c37f702939eae51000e870cea0ccf8c710b58cd4c419e6a2635858f899f73c29dcce57c34d11a4145, 0x6b022b2d65e0018673288a621a91cc8a7ccc00314619cb59af5239914f994006196b6c1f2f63cd4599350358621a91f008c14eeab0f3b0d70e4c28e4f044efc119f67ab978000c3c7ce1320664001865adb3c115a8333b58, 0x68d9ac0035bccda91cf358118c435065e60eec1d8eb8650f91d5145cd66e5a466d73c001d83b111e68da366d000ca1f26196b6c1db0b6e371a8dbdb5434c088fc32a7ab90b35800c0030c4560170980b330006b797b14666, 0xd74315ec3e70a4e78000207d2f64293d80780e988be214f9bc0035bcccd633539e3e3a80cfb10cbd8659e66b34195db0be4cdcca35d3267880ef358003b86ed913993739b8006196b6d11a46516dac801d853728da447916, 0x6b0c435266a667978006a0ccf8c710e16c32f61cc8a7660f90463337440ed99800c32f91943300a60edb0145cdef9c62b3000195f0d34428a7c9b33d8001865ade5eccda8333b58621a9318e2173d85b35945c34f91b8e6f, 0x48dfdaa3d549cdec0063dcc8f040035bcbc30dc23b576a001cf35b76b95f0d344691a6b0b64a3e4ef710bb46cd8c48966714af1946be57826f9bfa4e76a001d13c649c7ddeabc6001ac5cf67176ad61886a4666ed40039e, 0x73d9b8d0b48cdae84006b271c0e48c3e56da6f9cf000661a91d0b7b000d6dcf3b5c79a89e0b58621a904637bccacc19800076ba89ade3c783a91ac08cd70ca1d839e766c435061960eea8a2b666c0c6cdc0536f6edcd3023, 0x6601dd9a335732e8dad80dca8d619e3e4773ae8550540aad659d3b87be31411ebb680459d08006c3928d03446f6001adb306f6e8445397ca8cc00037bc01805986196b6cf183e3cd458f452e0272eeeb1032209f98c9636e, 0xd40e8727bb5d70d619a33c6919788b66467485cfa0aa6bef088c023cd8f2b3580075a68db1e64000e21a30c8cbc00183b300eecd5d1b5b01b9535012e678dec1ebb97421502ae5737193b543ad690dfcd29186beed400307, 0xd70d50003340a6320a2b26680c6cd266d00008daa1f47aa4b0121f66379ac003076601dddaeb866ae8dad80dca9a819a3b97421502a9b87d79acdcb617be6881d3267bc14dd080060ecc03bb35746ee42a0557d6d6c06e54, 0x22c09062b4075c23d9e000620d6d83ea401ad51d1bb90a8155f5e6f000c4352354078d50003076b3a91886a51540f43bb61668d50293eb77015411bc3c95ae10bbb275c23daa0000eecd1dbb947bc08c478556a8ebb25217, 0x1546e9dfb3c000c1d9807776bae1d083d6c26890bbb266a0f1d1b5b01b951ac334770f7c11855798e9f36e6f75cf405388f732ce99e33c001a81ac66a2586e5b71b86c2d6d9e3076a8d71f0077669ae10b9a2764e4193386, 0x1a91870c56b80019d6176a800338e59caecc19d3443e4d8dda08e67800183b300eecd5d083d078cf02a0557becc00033025cc1c3bb3466aed75c3a107ad850bbb2cd60f1d180d6b6dd5e605272acf1a23483e868da3378, 0x644d38a2bbad4180300e3cc08c975163dc0c6f452e086bb824d260d71c695d9bb442ede000625679a832b6496c6ed32cb306742399e000cd24b3129126ecd0ca2eb167999daa631191885f4be7c2d869eb8aa01ad71b8b3c, 0x7b40881d377d52770de38d7b40002a83d7beed400600c02e8c0033cc79897106a0c20c9427e3d28a4b1bb3ba6f06f59635d6d4fadd7bd114ccc19d30718fa984707770c7d355334046f55d080076edccdeb860018802792c, 0x7099535035cc96e100033e28ae10dc1b9694e100030776af99efab17d4fa1ed3db28acfb2a6a461c29df0000019a81f43ea1865159f0c460c1df0c8537b40e5b73de076f68003e87d4514066a0186c183be190a6c89db3db, 0x418d706800d741dd943e1000cf8a2e10224d0c9669b7c0001f5bea562ed4003307080f055e19d48c2c1d60037d805ba02376eed5c52b17d4fa029945186c19c200037e771f0b8e76a00183bb5c32f8146b997caf6d58beb, 0xc2ce95d308e65e00308640563a6f0c83a7c993d88e3eca999b1e3c6d50ed197800c2199dae631623885e7e16cecc44000370419c1e4673c34c2308e12c278530b336622cbde3890c6ae9988800040141888c5192d631a800, 0x636ec8fb336000461afa1734aeb59b000708c1df0be4660fa30869b5638370d5ffc9ecbdde92c6d6e7d8880d0efad4dc33461dae33664264cc74d09146becbc006107d0ed5f0384660c1d97877612c3b338c5c62d67108c8, 0xccf8c710b7076acc1ae30ec3aea75131ac2d95dec64e68867f28b917520004808c752ea4003b57c0cbc61ea028adc1c23077c2f900692e0ee1575a9b8668c39e10236e8cdb54657cbc45b32336000cd35c3366fed0b2108c, 0x788dfc1db1d64c4518e800ca9999d13a2000ee30c82372ac1d943da0a2f91e13df3ef92f5136266c001dabe0708cc183be17c8cbca28c3d4199f18e2166da91d480c18ad5f0f8c8c36e530b08fd45a99b321765e003526a0, 0xd6b9519a3df61c08de10aa674d45a00c57d0f6f5d94522cdc18e80065ee55dc3b57c0e119833663a240fbea4ca9999bcb6063a001c232f66cee30c82376af835131a745a8333ea46b8c3b18be8c425170ab81666f08cf9f1, 0xd379c4a3e0360582b02e09c1051c0031d0a8cc064b05296dc30c852d499558ab2f6acdd9dd35549ce19ea82365e001b8600c024b01204fd364c9dbbd4c4093b5d602c58db3299b965e00183b8476af8197bb863a0343b855, 0x6603258294b6e0c2f523077c0f04a2b02c798434db716f64489664b6fa6f9810006e0f83333c128b9531e6b17cf8434de715624b327ea878cd918100063a151980c960a52db86a4c018070c85265ef81e0945c79ac5f3e10, 0x18959e3a1c04e8daa112661a8753302d45a910b890768c080062525c1dc963356ecd0ca3945190fa581000660c1d8e854193867523050a452db8147650edc11b02caac54123567aa088a380063a1530c85228eca1db823, 0x6e8f7b0b1b974ce20d1b1d0018959e3a1c04449d1b54604c540692e258dd9a1945190c75993e97cecd75c30e0a823599b92604000dcb2f722e23323330003185330e65e001b50aa67585d8e800d45a90810916b0ed048315, 0xc6388489302c2ec7752315204ccf0b30e6ecca30f945294f5f0db150018949613009fa6f0abd47a588310a4ec6399f16653caeccc006a0ccf8c71091201a4b896376686514a50aa664fa5f3bb77aee519a3350a8ac411e1a, 0x66ccf00011222ec959b0006058975011262acc350b1125c1dc963356ec51ca294a7d2c54006a0ccf8c710912d48c44a2b762584c199e1d696f53511f3699a9988800d4044b4d92c6ec529f4be76b8c45b8e1a62200350667, 0x768e21d59a3678003129456ed95496658c60d31a60000418bda600067986712b3062ac0889336c20d8b2b6b2644ccca2b3576990cee3af28ed2dd7647678001aabd0c88d2c0062560ec558100d25ccb184877ca84b1b4343, 0xcab80701325cc645da4b3c0018434dba52244b0a537662a00312b0262ae8d9e34c28a311d788b66d809bb62025813d81000747ac708671c05965a600062ae8d81625678d3358e10d379c701650cae529a23917d2f9cf92b1, 0x18995731e58608001d93b042ec559e69c63851596bb57d41459a9327a0d45a88006ec44b503ba64a45cdeb5d6f0691963ae75ef44fc3510004b0981327a87cc9900062a515d93b042ecb5f5bab29214b5530412031dace00, 0xc7cd0d8235419023dd2b0400051708112d364b1a1e3c7259031f13229423df4be76b2d5c62b04000ec9d832d62a515a8b04728cd9bb12c2644b99ab28264001d93b042ec559e69c638515969490a4d919ab040ee2435230b, 0x7a413c9724ec41a88f9bb1d707dd943c37786e5bf37c3464c80030461780300e02c40c942792c6ecee8de9a46bac54006a0cce44b18b76c424b30c12ed498758761f65186daebbc3ecc2c0063cc4a5170869bc80e488912c, 0xc2d86b12b0462ac3f0bb54294c45f4b1d28ec100033501a1df59b37076c74003046044cb3492cd40449a1e2511ed8d88b1d62a00181132cd24b35011268789598358c2e40847ea46c6c7582000608c559b1326ec7d8963d4, 0x7651dee9ba73acf0001dc6c067dc8918634db4d09ba73acd8003767746e192800d3fa75c031500067cdc36062200316b62c92c8b596343b8c3c003022659a4966a0224c10f91a0700c10003022659a75065228b99f18e21, 0x11599f5230ec6240b10e16c34519b865766c51dc03916f44612731a6dacf04639d6a2001dcb7514e46182b3c000c3db8336370cf1a1e1aca985b33e21c62cd8003703b8cd70cb25370d0dc88c3231a918731a640408d0853, 0x622c959ab36654dfc29b3c046edc1deba630f99f2a8d66c001eabd649ccf000335c32c3d88b4364ad472a667d48c3b18902c4385b0d1466e195d9b147700e459337a23014c1da4e634f759e08c73acd80033561ec45a1b60, 0x768ecd0b913000e41c89dc6320019461961ec45a1b25654dfc29b3c728eddc08233eac698c92f226ed1d9a176100004508f62044c8980006e0819cb08c23849abe132058519d11361ad103b92d6358544832e2260030cb0f, 0x73251c54113000c3d88b156e195dc062e3e592889b9104c1dc1ee516fecd5dcb5f0a8154d2bad0aa00187b1162b95dc062e6e0d0d92e1966cca184319230c80110537aaedc898232260019412f230d74899f52260018d113, 0x340c71b0b0801a1dc1eb3466ac39f23990462a85435222600184328072f898400061e15703e05c06e8f1764a226c21940397c444c006a4c32cd587399204a34a3be4773ae99e131788c801db080001dc1e826668cd5873b9, 0x28cc55a237733f85ca43607d0f9d8405218ec402a8000aac3c8999f636d80d0308076f89f228dc94f0deb02325ecd58eb6a6e251889800c32cd03beb364e6f584000d3a681b31a0000c3c2ae07c0b80dd1b4362a44deb380]
private def c_0_1 : List Nat := [0x155de9133e2d818d83b048edde18536106e4dc391688df053667c2f8c710e16c34519b836622cd74d1bb375823463b5861e001f13e451ac20006a0c218b5b162c645ac8ee113000c3c2ae07c0b80dd19136e0dbf4fe9d, 0x37baccdc620d40c74278a6662c70d269f768df9e19f561a0019a077652c37106a009e22db5e3c73f8f6ff8a6c48c542a31d188e9f1ba17c718ef1ce3a63a0002a3340eedddef69f792c781e1496d8c74006a0714e0c62315, 0xd3a15400654186229cb94c000298458c473022c000553e2ef5b011361e6830cb3461ad11bbb2c0ef99f0bb27c638870b31d28d86b0e6b3c3e6f0551027c6cf41c14c7b2154006196681ddb831e22cc74003340eec9d86b91, 0xc90c3c006a2d48681946b861c230d0000d45a80a639228cf91846656c2d61aba17d4c6800004f25d9a3106a2c04e8f33ea4c638870eb5861d87c48328c36e6df20ab2980002a84fd3785710621c6399f29b11116531a5658, 0x154d000d725879cd8a86b0d5c5508e60ccb41d8a8000155c961e7c7a831e63fc82f7322e4661e6800694c28daac54077738cd05383b6b2c18550a8000155c961e7c668006ea02985190b88c6c2d64540aa67c2a0006b8, 0x61e0002ab0f230695d936511ec3c0034204aee02a38b190e51c39a361e001a0b1904ad098400067ad25a3918340003500552998f1c963f28d905ee645c8c681878a8735acdf13e4610cd58703c14ed85cdb5911a239980a8, 0x18600064149716ed595000230d081282164197dc5bdd190c940003c070f01900006e0cc0816a0151a90069b8340c435588d0eed99b0b3411e6e5ca0c80a4e31f532f622000813700aac3dd8b95d562343bb6666823c29394, 0x18c23cdf3b277223181ea4372099a21be000239d93946ba32063b2a71269588800d45a904630f000dc0546a00aacc188102d48034dc1a0610c3c1e311760ec75c08f64ad95b49a5654f742a0c31860002800c7d4fa3500c3, 0x676680000a8d40155b80c3d4cc3c069b837ccf88133d692c648c0c300015461ea6d56dc054311d546f9ca3b711ec6dda08d42e51f513966ca1dc1e83c66808c1237d78b944df000d55a9b500c818eed5f5bea712eb1cab8b, 0x7a0f053b616064bde2bc03e829c003c377e7d181800d3fa75a21be001a835094c660c40a33aa18c000546a00aa53061e9fd3a519a237720431b523e8748f9c0688d18e6e1883080a4cd19687764e68dda08f34030c001a0, 0x720003be1977eed8118517aaeb4fb0c772814400055d4c1df512176c20e59f147688f74110c7190ed9f5851186000546a00aa53061b59c2fa84631be6e0d5053bb1d702403bea214e000a66a037da858788c0eecd4a3b96, 0x66ecacdc6b337a0e9c43df0a430c0000d077acdef1b80a6e30618000a2da9e1bbb25e329e2b96156144001b9158dddcb0ca0a20002a8a76aed635330e151a803bea262885c4864c156d99b09b907230c289f3044ee5bb8ca, 0x73a7f4e94637cddc653a77d224063ba60720002a8a76aed635330e151a81b8039d42c7048ea2764034471b8d54144fa33f344e44618ac7921502800c07200350b1c122da88b327186329cb038640c0c118c30001dc068c3, 0x72a31ddb877158dc0619b96d4f14978c3000c85c8b80048c75938c30005334e9466eee9de98ac0001502800c0180003b855d4c5310bb1cd3fa74a3377722cc86380c74c520471a5670dbdaeb2a0a200053b576b1a802a94c, 0x780d94fa021d4cdd5a39180a2000546a00aa53053b586aec3b53039d480343b9b80a2ec8476aa018e581e39518eeddd38c36bc5198e1f464008c97b1e07200053b576b01575030e073a905400d370145d908ed54031cb03c, 0x6a851dbab193b8459a3051000154a669f6e0ecb500a801a6e01cea1642c730b83b154cd18f00c74ee5b0f0380a229c12b75798c64a491872acf4471026b4144003b878052410bcc14e001cb038686154a669f6e0ec8979f6, 0x15829d9083b668031d3e1ed4385c553701506e0dcbc504add58c9dc230d159e902186001b800d0722a3503e10eecd01db0615585daa3526884bcdcbc514e003500a801a6e01c855299a7db80510ee0999a03b60cc9855617, 0x722b34e8a7639a84489a6c2ed24550a7001a805400d3700e42a94c722d130b8aa60c0ed9a32d0eec9d8e9a3378519cab3218ed68d0102158003500a801a6e01c8550a22b053b2107630dc8b2763a144000390aba8006851, 0x18003500a801a6e01c85529814453e9f154e44061a576285d8e3617c20981eb9577215006000299a7f5000c6381dc136b861cd084600c00085cfc6b86ea03006000299a7cdcb6142e698fc6b86ea03055000d402a0069b8, 0xd458f7031a5c10ec70488c42f82982918312d90538000aa031d1e02645a8b5c6b234214400039c50ea32d65cc9394c1e8006080301c8000aa0e406328d70c398780c0000e75005501a0319aeaa6201df50b37c2e0ec4732d, 0x18e8f01322d458f31ea173422a1b831c6c2e785365467c2a000055d4485c063a3c04c88d0b8e34aed053b8d0a2ca331e19c205334fe9cc58eb5cc1190a46fdca36d349951a28a8000c8b50600c0388027eb271cd8b1e604, 0x671828630006044c861800072e8c5600025c53028e691500002ae3c0198f4a63a3c0581303608c1386751322cc6145940a87622a8d289071cd04ee023690c55db8520a2001d8ea2644c14d2b8e22983f0560cc1c2a800055, 0x290000973983e4ecb4f92c6e01ddefb1528daa9d008e346091a01460001dc9769f078f25af850cbe46412946000fa1f51456e0f288c82325ec788c800784d3c54919000cd19aeb811a7d189350076091db8530a4fac65000, 0x71ee34ee12d0000302880dca8cb02aba3c058f31e8a6776e60a308d3e8d404680025c4b18300d7307c86507711a85cfa35a670ec99f9a228c5202a3c90700f1e00256ea451b29f6798d3c63946001aa994ba011c68c12340, 0x772dd4df83c000cf44835a6b6408638000aa031d1e02c798f4a6604c0d8230485101b9506333ec21a7f1611571ae39adb2c312cf496b56764d7db29a30787d9cab5279a31c1e0000400df0132ec44c90486237644b4d1b77, 0x22630c2883c11803446e5418e00183b5b62da7f533526acc4c1208d0001542883c0efae0460000ab8f00663d298e8f01604c0d8230485101b9506332cc202359f35bd3e627163bb67a4571492d07831d0b88c75acfc2a021, 0x25b9645334c188329b09890005181ce542900005403d0724b4068516044b06188a775965f014600044c5469f25a000540c72260001c8c7c50ea32d65c22794c6380007231dddb2c0a389461e596f631c000ac072299a2301, 0xc05aa82883c119aa429bb0346c8c52800c798f59600dcc4295ef36a66ec7ca48537d614c0000dc798f452b2c613989ef0527d651429b0614a000a412d1500f583b3e7c01dd810c3ca58d8d00003126240003d07251889948, 0x3126fcdf8002904b45411314acf9f0147340c08960c3379949e8334c94c8b5924e6786f8fb9bf00008d8d3962284c546b6777e0e8df000072c25810c328a6e4de00025d8b4f899f6ec6e40003d1584b41cb35341964530c3, 0x3f000181b08610000fa12d6e0c20003016060010b9f10720f496e59602000d02170006fcfc1f80007ccfc1f80004b5b21f80007ccfb1f3000624fa14825acf8fb0003787d0001f12262a0f91f300030c289f10006fcdf800, 0x6b4c900031f63e0018db1f63e00181b1f63e001893b163e00181b1b636000fa03c6360018a316000c0d88311628c50003120724b429b14000154de312000c458880042e0f41c8a662200187b01620000fa08c61e000fc308, 0x65823453398776f274f85034ad7c8c0216e452dc79a3d520942a3ca15400305914258318a5800684d549637018c52c8c11470a46000398c9ad0b319a534c151c51a5000c9192b266480010b90264c000c49486b6c9400148, 0x6146940032464ac6c8c14b000c0c8c1180007d055118000154063a3c058f31e94c0a20372a6b80ee2345332c777a7c29b2363ae39869dcd52d085502104ac8055000c798f700601c0588027e04c0d82304bb1761ae055077, 0x7d993800610c200030864ec200030364ec9c0031214ac959380007a44c9683929030c2883c118cf9d8eb8154c705310264814dad30a64a00010825640ef9e4b24000c0cd31a60002942e9a60007e0d29a5000c598f94b, 0x3b8689bab930a06880033161ec058080025ac719880065ccbd97000606cbd978006242b30132f000ca99732e000c9d9732e000cac8932e00014595800652ca995000290d0d95000652ca400327652ca4001f115044ddeb29, 0xdd5dc9ba071ac8dd000622c419cb3900051896e6167200181b3766e000fa14860ccdc001f82aecd80014b1aacc80014b63e240480006060e198800610c3d8780065cc3d8780062cc3d87800602c0cd130f000035c730d, 0xc0c283520015ceb8ac26a200188bdf69e001a0b4869000181b4869000052854690000c48a525a51da080067ed01a000042e0e462340000cbb0833f000c21e133d0007e097b3b000c219d33a000cb99d33a000c0cdd33a, 0xc6cc885380b562cd58b9be3420980062009fabb30626d4189da6e2ac578b5911dcc59a7db11f277ad871933466b90d9f145686fac05852348eac05800610d61ac000296d61ac000620d61ac00025a2948cb58000d05a9352, 0xca80989603c3482a81300007a0e496e546866e3080266aa691810c328a02f2cb4b6600980012d67cce0811a40000f454113158939a860ac138201364ac09818130000724b48983d49cd419e0a660ecf9f002660430de5e19, 0x6b8000a5b5c6b800181b5c6b800052b4d6b8000329651befb1a6800cffa048f000636461931a561ece9a43316a4d01a7b5823cd3409b5b0260018835b6b600096c126b600089a2b69a000d211e23c000a30263480001c8a8, 0x3466f4d11ba070ef9e11f5346003471a561ecc58d918120d7d9b33234c47b41da66b8d75b00006baae15a35ebab66f42685d0fa274668a6ba0015a2b8580af2e635e001622c72c0579a1342df6d0fa274668a6ba000fc35c, 0x28da8000a82268a9b4000150475b380006e4748e80065ed99b30001508a5b300065ecbc0032f6cccbc003116ccd98001486cad98000a825a0e489b43c94d84618510782319f053760ec75c0aa20468da824e6ca00006b23, 0x6e4dc800327644dc8003166e2dc4003036e2dc40014661adc40014607aa0db78006dadbcd2b6d000cb9c736f000cbb5936d0017e6fc2ff6d8000d2b0f662c6c8c0906becd99d3be34c04db03666ceda2d435b6d4dac000a5, 0x26a0018a3796f20018f94b11cde4003146f2c50003036f2de40031265ade400372680ddda43eb580af1b65f6506aadbc00067eaad5580065ea0d41800606a0d4180007aa0d4180025c035222839d0a0c003086eaddc0032e, 0x9fce1400381707759c200007a5193bb830005193db810016595c5d7bb0bd5c000067edf9bf000606df9bf0003e8df5bf00007214406e545382c49ac336fa0019fb7c6f80001c8b16f80019fa9c6f60019f9356f40001b935, 0x628e2cf4ca08fe5a9c643293b6a5c6b8f727521ca000725509623930019fe983920000f41c89771e0010b8eb71a0018fa087180018f9e93d2000fc177716002eb5d4568e200032f4348680032f70ee1c000a8476e1c00308, 0x6becd9f5b3234cde5bd37b6f8df9c038470ae1d0d3888cae52e6397245746502db2d4e66a85b4734e50000a50d21ab0cb9a000c41ccb990004b60a3990006909112200044d1eb9700069587b316364604835f674ef99bb39, 0x3f05c5cf000606e75ce80014a1a9ce800a916d97339c00069587b3166ece58d918674ef99db3d708e1dc2b9b000db6c42c06d95c55e5f66de695b89dc6f15e1a8b0f662cdd9cb1b230ce9df33b67ac99a4352680d3dac090, 0x9f8e840032f488910000a84889100003d4d09a0000a82268d5d000067ea95cf800570ad2ebb9b000d46b89a561ecc58d918120d7d9b33234d5e2c42c0578db2fb39472447ac72d4d07a11cdb9c71ab92e339d73cfb5ca000, 0x44d23246000cbd0fa1f00051943a8700168db62c0744001d0d9b7420008f683d09a1743ae5724e0dc3b51ae3a27452edd19a39d0d36a91541632e6bbae8ada2ce5c15b1d0800bbb7f9673a2000b55d02dd9f37d134244, 0x750ea57a5eb250001622ccab4ea4002e6573569d40001cee8237ba700085c1c8e71ce001a8ba5a91542aa55c5d8b6576aee5f7706f15c7bfcb89d3000a6d521623a500085c7a0f4000c45d23a40004b651ba400069094128, 0x6f2c52fba879f887e32928429361c65775b08bea854a8c839c9400063e8510a000ae2ad2eab8370e69587b3166ece58d918674ef99db3dbeea1e7e340690fadcfce76f8de9a8b266a4d3dac5cc48c4a2e8ba41e8e99d3d42, 0x15c4d2b0f662c6c8c0906becd9a033a690fad99394570ad1cddd570ee0dcfce76bce85bdb7e7444a12236f45e4a000308a008bc00571569755c1b8768069587b3a690fadcfce7742df1a8b3166ece58d91877cced9e890, 0x7ce44958b43d50229d588f6b2d5c628c50004cb1297bcfeb0dbb3ba74c449b0e494fd1f12ba56a83225623aa000dd8cfea0c66229d300006e5ecbd80034ac3d98b1b230241afad3728e6dadba1000690b139b000c0c31b94, 0x440030cb2876e08c1112c04813d86620224088003567aa08811000c4a4c86288f25813f4de2028ac2c45653cb19644780018a4cb12baa28b8434d912686229aa0c811efa5f3b63563aa047800264ccdd51452958434dbe9, 0x9eabaaeb2b85736295dac10b3726e441e30216400356cfeb114ea2aa131994a0d6874314001dcc32cd4119be34391d8bb952280e9b4bbf51a0900033ec3251d83be904596310322d6413cee12c688d29e83ba70c93811bd5, 0xc0899669258229a1912c938972b36142223cffe7f5865ecef078c2002ca2e5918b5052bb1cc5b865b133504414b5914779cc89e835649c6f8fbb957c2d9098824046ee93f68fd21a4a3311d44c051163eca80e002e2e5, 0x77451c111dc660d593f3d00a4939e71be0467dc1236472a45c98be168cc15df8ab18b5052ba940b2378588951be1ee84d40700475132e5190ba8bc4f556d754a558a918aed609fab94164002b94f3284a5000bad64d5c8c8, 0xb9168d7d8590019fe848b152f19a650782940014ea2aa124cc0003726646800037234314000372a623c00302264844479ffcd2778966252f79fd61e8fd21a484507868644b0862d6c595b2480b28b86591335d64c71b0e59, 0xd1fa43496256044c908e69258c104505968623c62912c218b5b1656c9202ca291ac32c899aeb2638d872cbba28e089ab27e7a0149273ce37c08cfb8246c8e54aabe12675052b94a44c8b27ad40700ba972dd65736295dac1, 0xc780331e94c74780b02606c1182406e5418d556b556958ab86a354d562c10002e40d05ba0dab1001512ab2e159f5beff5fd60054c00003a8240d6222a95b12eb09c6006001cc64d122d08a50004aca4d10ce42640033fac3, 0x6eadff5685476a900abbdf551390492560514d6a00df2ca195ff0032a6c10e24ad8aa71801800a814d4288770ab8f00663d298e8f01604c0d8230480dca831a9e2d3608b36ac56badeb1570d43a9eac5820005a61443b855, 0xc05aa5921a2d5a37cb2c3311c0002c855018e8f0161023453062e3cc7b81303608c1214406e5418cc193f32ccfeb0f47e90d24ec1d8eb80ee234533bb731a7db8053cc255591b1dd52e39869dc2942a88135a11cc90d19a2, 0xbad35c02e5d274caa22c75d5a66eb5ab570c2f4c328001a534ab0b000555002598f4c100002a12afb0e30004dea811a4ea2940001e0552980302880dca9ae03b88d154cb31e63d14ce6048bbbd3edc08135a76214d853a3, 0x77c4bde13dfd4d0cce30dc1ac1f2a0b04444ca235a735d57595c5ac41a5be3f328001a3f3fac30b2147486920aa031d1e02079ae0a632cc798f406e540ee234533bbd3edc0551026b4ec429b0ad5200c6ab98122c90d16ad, 0x2c798599800d1f9fd618590aa5331e00cc7ae8f016100a20353f03c155ae1d86540ee2345332c777a7c29b98762dc08135a615aa5921a371cc34ee37f480dd42a3b55504cb4869200623aa03805ca1769a94a3440e183661, 0x650ccd61ba3c058413f0aa76014dcc3b16e0409ad30ad52c90d1b8e61a771bfa406ea151daaa826400c47540700b9730bbe25fa986e0d6a82321112ea8d6d28002e5586b09c45415d4b12b0b440000dcac158000c1db865d, 0xd538413f3b0730c90d1b8e61a771bfa406ea151daaa8264b0c0188ea80175c066177c4bf53344a78d2a32bfe44550562417ab4179675556880033fe8fd21a482c855c780302880d079ae03be5460c5319663d11a299dde9f, 0xa6e61d8b70204d69856a964868dc730d3b8dfd203750a8ed554132cfeb0e72222a8347d6234a0001642a94ccfeca08e958d1fa434963c0181440683cd701df2a3066598f4468a6777a7d99ba3c04dc0551026b4ec429b0a, 0x6ac9ce4a4f12de482e2357001716e1dab5c8baadf356000154a600c0a2cb31e63d0780372a6b80ee234533bbd3f505620dc9330ccac3540001642a94cc780331eba3c058402880d4fc0f0556b87619503b88d14ccb1dde9f, 0xcfeb0d3f00374780b080aa761a7c29b98762dc08135a615aa5921a371cc34ee37f480dd42a3b55504c9a50ad6a888a9a94a3440e18366177c4bde10507be46448eadc0981b0460918da3f48692588372199582cb501c02e5, 0xd21a4847540700b959433323ad112cb576a8010641055d4ad9acdd5b14ae51e8030008f4eacb947a0033fe8fd21a4b49abb5837dee52b8b92afaa22d8d296b1ac8000b2154a600c0a2cb31e63d0780372a6b80ee234533bb, 0x60002c8552998f00663d74780b0805101a9f81e0aad70ec32a07711a299963bbd3e14dcc3b16e0409ad30ad52c90d1b8e61a771bfa406ea151daaa82646881c306cc2ef897bc20a0f7c8c803c0981b0460918d9fd61e8f, 0xb256955829800001e7fac816562263539464468000079feb25415881640068f0b21571e14c018e8f1ee02c2014406b2cca80f1d8eb81541dc468a6204eedcc35ad3edc029b0ad52e3986b243b8dd42a3df00625056b4a, 0xd1fa434916592696e7b2c95fd79da50000079ff47e90d257a2ad34459351aac2e3688002ad003bd19ff47e90d254d171d582ff2652dcd29e078da2000d3e00f3fe8fd21a496222abd156aa414ca693c171a5bab1264bfb28, 0xbce6daf41b6000bf8ebd46ab0b4571a9b98f5b2909b636c00163ac9ac0d280012f785a7c01e7fd1fa4349328a6cd1120b4aa68b91aba5b9ed3917f140b7979e3e212b749ce78c944685bee232800134a781e36ae00001e7f, 0xcffa3f486920a20f1b83210a6ec1d88aacc2c8c8109122cd6b54b8e61ac903c8d53b868cd137f6ea0e35685477ced497bc211a8859415536cb12f4561ab4b1ca653d11a001ef803cffa3f48692a7d4d9042669a53254bb4a, 0x20472089b600179ef42805fcaa68f0c400000f3fe8fd21a496226453a8aaf44e2a30888a655a11a003170c311a03006000c5c30f1e69f60f8f45336e11a2340069f60ed306262e639950650ad7478086963cc7a29849003, 0x694b2677d63ac096c4797d93003000039186c0845343225840a2bd06784c5b1335c5b86411e490079ff47e90d254f4b1ac7ac090a7aa5ba312494b88fa1890c00131c339ff47e90d254f83216358ed2ab05614869fd54ce4, 0x306380c0000e401e7fd1fa434969f0182318112c186229a19f2c9444b0862d6c59240588b15a5170cb2266bac849147660088ee3d00a4cf12702437c08c8be4768cd91ca8d4262f8582bbf1aa2ac468c436c88921a2c, 0x6e4fc4900025a0e45411307b9282abbd604229a1912c2002f2cb6266a51d983e037386411052697ac9273226786f8fbb953e4d9098b0515623401e7fd1fa43492c9ac623d1662e7c209011b4aac06d8bea229313bd2d88b, 0xaac0b2c88a7c06e70cbbd686449b13351161732561001651d980220a4d2f5924e644cf0df1f772a7c9b213160a2ac46803cffa43492c9ac67fc47d5845837c0625b065058ac0927d90d23d22240281a714dd85e10420800, 0xd21a496214cab422c000a82260e41e92d0aa00f3fe8fd21a4964d6311f965983bd604229a19126c4cd5f01b9c320882900b697ac8a3a4e6459299e1be3eee54f9364262c1455e1008347a4c0920820001c83d25a2a089e8f, 0x2a08983925a0f42ab02cb2229f01b977acc1a1912016d2d9e1f26c5ac99ae1928e9399164a37c7ddb213160b9ff47e90d2437c1105272a2af0800c006b26b1d46ab023c20a941174da1a2e32b156a4c27f0820033fe8f, 0x12a22c000a82260e41e92dcb2cc02abbd604229a19126c4cd5f01b9c320882900b697ac8a3a4e6459299e1be3eee54f9364262c1455823c5cf85dfe1001800f3fe8fd21a486f841bcf7a062280588bf88d2949310d0ac041, 0x60a2ae1a49212a31c000a82264b41c83d0839659805577ac0845343224d899abe037386411052016d2f5914749cc8b2533c37c7ddca9f26c84c5828ab0478b9f0bbfc2003001e7fbcf7a062280588bf88d2949305621a492, 0x1f2bf9f75bc0e16e8b84359283a537dc42c2000898a807a4b41ce593e52261d0842980001b96127e0005411325a0e41ee59660155deb02114d0c8936266af80dce1904414805b4bd6451d27322c94cf0df1f772a7c9b2131, 0x15044c1e855604ef44534322402f0829423422c20d34cb2cc1b13357c06e70c8220a4d2f5914749cc8b2533c37c7ddca9f26c84c5828abcdc0908bb4677403001e7fd1fa43495365c831c9f9582c61669f1ff0b85313fc98, 0xd25248639c6444171218c70002a08983925a0f420e59660155deb02114d0c8936266af80dce1904414805b4bd6451d27322c94cf0df1f772a7c9b213160a2af0800c0079fc8d2942c2b11325649247fcac14c2c200096839, 0xb068191c464536000750e8b8c8180035061c228db00025a0e41e8a82279282abbd604229a1912c2002f2cb6266a51d983e037386411052697ac9273226786f8fbb953e4d9098b051565844688b0838b9f08240199ff47e90, 0x373865deb43224d899ae4ad659b99800b69651d9124e6780882902422ed19dd17086b25074a6fb88c38000a80720f4969130aac0b2c88a7c06e5deb3068644805b4b6787c9b16b266b864a3a4e645928df1f76c84c5829b6, 0x2262a01ee2e0aaef58108a686449b1335cb2f80dce190441499800b697ac8a3a4e6459299e1be3eee55f09f26c809011bba61d70da6363a029bdb48005c88d6e1b630016a6bf963698000541130724b41e855605964453e0, 0xc320882934bd649399133c37c7ddca9f26c84c5828ab2c223445841a6808f173e177e090db66e0199ff47e90d244fc9a91d2c75028c53d0087fc4b25b0b85324c47c4443e52119a7dc1c14db691d0b90e8c6112c00096839, 0x15044c1c92d07a15581659114f80dce1977ad0c8936266b92b5966e66002da59476449399e0220a40908bb467756f2dd17086b25074a6fb886680012d0720f454113c94155deb02114d0c89610017965b133528ecc1f01b9, 0xaaef58108a68644b0800bcb2d899a947660f80dce19044149a5eb249cc899e1be3eee54f9364262c145596111a22c20d3404803001e7fd1fa43490c72b058c4b53d4feaa52085c9313907cafe444fba9b0705c866846800, 0xcb2f80060038d94305e08b00044c1c83d25a2a32cb300aaef58108a686449b13357c06e70c8220a402da5eb228e9399164a6786f8fbb953e4d9098b051578b9f0824d1e1044596111a314aaa430820009683907a2a089e4a, 0x37c7ddcabe13e4d9012023c20ee806003cffa434908f234556ac88b44c90446a639deb42ab5e858e2580003d25a2a0898390aaef58108a68644b086597c1426330b111a0001e92d15044c1c85577ac08453432258408d08f, 0x7c208e77ac75a1558b080006e4909200007a4b41c913150155deb02114d0c89610cb2f809f93523b424638000724b4898a807ba3ddee590aac08453e0660d0c8900b696cf020a24c5cd899a9b9c32088296b228e9399164a, 0x162a5e861244837a12101b2c2171f63ee0842747c19a5c261ebfdbd6c73ea4ba6d2c2002fd5dfbf8c00cd00007a4b41c9131518b82abbd604229a19126c4cd72cbe03738641105266002da5eb228e9399164a6786f8fbb95, 0x7744fd31a078f490c0012d07a0e4898a812da3ddee590aac08453e0660d0c8900b696cf020a24373865b1335c95acb371476449381105204845da362e37c7ddcabe1047841dd00c0079ff48692a8f5646388d59698e7129d, 0x2260f42abbd604229a19126c4cd72cbe03738659800b696cf011a4ec5c088296b228ec8b251be3eee55f0bbfcdc0908bb4636cee8b84329223a537898b88e180029bb0570564b690000e4968a82260f5dee590aac08453e0, 0x9c4a745893552f1e900cca4ff7a01936970ce60beac781b4c82e3980000f49683915044c2ab0277a229a19120179ff0829dcb24d458c347c06e5b133504586747d440b8fb02157656f65ec4ab357ed66d03980004b41c8a8, 0xcb2f80dce1958e1c2993ee0b8ea8000a89c9328f5ba30004b4541130720f73f8960aac08b09ff487a3ddee59114f819834322402da5b3c082891b133537386411052d6451d27322c946f8fbb953e4d901261001800f48692, 0x3fe90f47bbdcb2229f033068644805b4b6788931736266a6e70c8220a5ac8a3a4e645928df1f772af84f936404808f486927553d42e3ec2c75d95bd97b12acd5fb59b40eac0003d25a0e4541130aaef58108a686449b1335, 0x16d2d9e041448d899a9b9c3208d2762e04414b59147645928df1f772af85df82436d84006003cffa43491613fe90dcc25b12a0a9323a35522f0495e82991f1b49eb756c38b849486a260b08000720f4968a82279fc2ab02, 0x4596a58700007a4b41c8a8226155deb02114d0c8936266b965f01b9c32cc005b4b67808d2762e04414b59147645928df1f772af85df82436cc38b849486a260f580025a44c1e83915025b47bbdcb21558108a7c0cc1a1912, 0x3c4ef72c855604229f033068644805b4b678d899ae8fd21a480a2264544744b0414486e4f96b2c3251d27322c946f8fbb64262c14db61001800d548bc1257a23643a3fe90e3d25b12aeacf5d8361c8191c47661c002c122d, 0x64560bec7aac21ec2e4347d8b3032062335004805fb59cb7ebdd7d70c1880003925a44c5403d12da3ddee590aac08453e0660d0c8900b696cf020a240079fcb091d44c7898750c9c87fd2dc7a2c20005412d0720f489e7f, 0xa22915b4800ba373d5f30e0002a08983d0724b73f896486155813bd114d0c8900bc205854a6597c06e70cb6266b92b5966e660d2ca3b2249ccf01105204845da31be3eee54f9364c5c03001e8fd21a493f89dbd156aa414c, 0x441481200c007a3f486928f47890087b8f90d16229dbd1520bed610b8fb032369af2e01c32c95a75eedeae40c40001c83d25a44c54055605964453e0372ef5a19126c4cd41168f564adeeb5d4b0cae17aabf57ca49875c9, 0x3e4d9012023019a434906226a5608e9632993bdb4ac4b12ae95fdf7beb6817f8620000f4898a80724b42ab023fe18b3f896486ef44534322402f08161528104f96597c0cc1a5b62d64cd4dce1928e9399164a6786f8fbb64, 0xd247fd2186212a9921a13523a58e9f369b12ae95fdf7beb6817f8620000f4968392262a33f8960aac08ffa4377a229a1912017840b0a94d1f965f0330696cf020a24c5cd899a9b9c32088296b228e9399164a37c7ddcabe1, 0x67984006003d1f9fc20a2412c5854a062ac81656224127f1b21a0d60820008983907a4b454055604ef44534322402f08161528258209f2cb2f819834b6c5ac99a9b9c3251d27322c94cf0df1f76c8088290240199ff47e90, 0xcb2c08453e07741052b257ac8904310c51161040011307a4b41c8a80aac0b3fe4a08295ddee59114f81dd2560b281c9f803ac8905621f20190d2430d63bd1b03100007a44c5412d072ef72c855604229f033068644805b4b, 0x1580f49683908230c463076380f055091d70dc02880dca8409ad3b114c14d85602d52c90d16add1e55d90e612aa315c730d3b8dd5df12fd4c03001e7fd21a487b2fe8d779d63ac9a7a1880003925a0f4898a8006155dee4a, 0xa7ab1ca988b0002a0898ac07a0e49684118623183b1c0782a848eb86e014406e54204d69d88a60a6c2b016a964868b56e8f2aec873095518ae39869dc6eaef897ea601800f3fe90d2418af42c91f34f635ac70c400054113, 0x1800f3fe90d2489920de812d4f6328df2980013334a9e0258000ac07a0e4969131501046188c60ec701e0aa123ae1b805101b9508135a76229829b0ac05aa5921a2d5ba3cabb21cc255401e7fd21a4aa3d630c4906f42c9, 0xa7637d68acd8cb782b4dfb5188a1574e52a60005603925a0f4898a808230c2880d116958463076380f055091d70dc32a1026b4ec45305361580b54b24345ab747957643984aa8c5070e39869dc6eaef897bc2658151efea6, 0xcffa3f4869218a468aa957116958a6062a8d562b04f636496c4ea8196b7a081ac42a658d041619e0d5c0a18e5634daa68eb8ce8d4f3dc44e45be3f0620004b45400d0cab4558de0a62b36b4dfb518925574e52c20005453d, 0x642ccd042668f422c000ac07a0e4968a82261046183cd70145b800dca8231838aa204d69d88a60a6c298e602d52c90d1038643985c730d3b8dd5df12f784cb02a3df76068dc4891d5adfd91ea6c0981b0460918d84006003]
private def c_0_2 : List Nat := [0x2a60001c92d658f7c3416e5c8ffe4f8991706b2631530000f4968394ccdc02880d118c1c53321cc258d8e493116638a600007a2a096839cffa3f486924ccdc02880d118c1c53321cc258d8e5634ac8864988b96a63875800, 0x5971b6198d90bc0001ed69d5a0e006b0d3b8dd43a1858070386110198e6d43fa6f4e7536e2ade0fe000a98174653b018bff1ca1fe6b07f00119e7d8e52a6001682e1a795342f1530bc000899dc6ea54ebc2b9af48d8e94bd, 0x19134a625634f51eacc391241782cacb5a17f2b65696001780003d2264b45403989a14406e54118c1c1e0aa204d698e091d5adc1a683864829990e6161a771babbe25ef09960547be998b185023263a058140bc1fefe249, 0x1580f4208c30a38081e6b86e00372a08c60e2a88135a76229829b0ad53a3c01e3c760c358e32471c770d1b7f658dd42a3df3440e190e6177c4bde1062bd179cebe7f5889057f0eb0ba3db48692411a9b02606c1182463610, 0x118c1c551026b4ec453053614c73016a96486881c321cc2e39869dc6eaef897bc2cffa3f48692658151efa662c6189d81a36fe03001de7bd075d620f60bc885115598b216649acb5a069efe56cad2c002f00015044c1c92d, 0xbc495910ac91f21c635c0244c176780c20019ff47e90d24b3c615febfac006100007a2a33fe8fd21a4967ae15a0a329ad794aca4d10ab25e575aea2efbf6925574e51840005603d0722a08992d08230c1e6b80a2dc006e54, 0x7dc1744b0002260e4968ac07a2a020e02c2030c2880d0782ab5c3b0118c1c53053638ec5b8654204d69856a964868dc730d3b8dfdba8547126881c321cc2ef897bc2cffa3f486920bcb1ea2556184cb1efa66d4c03001d59, 0x724b4560a808230c2883c15580b5c3b0118c1c53053638ec5b800dca8409ad30ad52c90d1b8e61a771bfe7fd1fa434905e58f558612d0a88b869aa214ac188d1038643985babbe25ef09960547bfa980646b44c4900d896, 0x71cc34ee37577c4bde132c0a8f7dd81a3712dff0863c01800f3fe8fd21a482f2c7a89558612e15a14d6bca56526885592f211775aea2f512c3d84e8bc1ac3e6b0dc29c9582e0ac231c899acae489762a989cc0bc0008983d, 0xa6c298e602d52c91c730d3b8dd5df12f76068c2a3896ffa9b0800ccfe2745e0d68ca475132292650cc4b0002262b09683d0722a0310411860f35c0516e00372a08c60e2a88135a76229829b0a63980b54b243440e190e61, 0xd719508135a76214d8531cc05aa59238e61a771babbe25eec0d1854713a9b0800c0079fc4b46b44c49232c3916225549ce24ac308000ac2264b41c8a807a178310411861440688c60e29990e616e00f0556b8ca8409ad3b1, 0x2260f41c92d1582a02f53208230c2883c15580b5c3b0118c1c53053638ec5b800dca8409ad30ad52c90d1b8e61a771bf803aac30910d47ab2b846100015844c968a80720f42f06208230c2880d118c1c53321cc2dc01e0aa, 0x3c702c300000734c970d69a760e1e14650f902c3f860bf900c6c8600000f41c92d1582a08985e08230c2883c15580b5c3b0118c1c53053638ec5b800dca8409ad30ad52c90d1b8e61a771bf803cfe88511564a7cb1072800, 0x782ab5c654204d69d8853614c73016a9648e39869dc6eaef897b2c0a8f7c489a2d5aec0d1b7f647a9b02606c118246361001800f3fe8fd21a4aa3d59872560920922fa436f3de889a5f162563a7c1756118e69a71830014, 0x6eaef89785e1ca1812b3b0346151c4a930fe8988e862658f7cd1038007a3f486924b67182ecf6a7ab26f3de85fc3ac0003907b194588959c41fc000ac2264b45403907a3944b0c20bc188208c30a20344630714cc8730b70, 0x77c78c8e8604ac3944b0c20c4ec0d1854712dfd91b21cc38400609221a4ca26a5b31d1e8a60002264b4560a80720f73f80c08380b080c307814406e54118c1c551026b5a9853321cc2dc35c3b10a6c298e6a9648e39869dc, 0xd1fa434969323a78ca61534b72527896f468482e214c0012463d16f31da5226dc4364482789530002b08983925a2a01ee7fd1fa43490411860f1d88aad70dc02880dca8231839026b429829b0a63980b54b2471cc34ee375, 0x44c5603925a0f4540411860f35c0516e00372a08c60e2a88135a76229829b0a63980b54b243440e190e6171cc34ee37577c4bde105ea649cc302561ca258610620a8141963df232ec0d1b7f64781303608c123180667f, 0x658f7c8cbb0346e2448ead6fec8f53604c0d823048c6c200333fe8fd21a4b4985ea64308728960c09594987f23a8a91301445278c75d3e2995e6c1ab22a61780012d226c723d15331c9c8d6dc6d28ac51b5ac9696b55c153, 0xbad752c32f557eafac9b6cbf37e1625a3b84b4d6bd7d12c00264ce23c6180000ac0724b41e913150188208c3079ae028b7001b95046307154409ad3b114c14d8531cc05aa5921a2070c8730b8e61a771babbe25ef082a050, 0x184000898ac07a0e4968411861440688cc780f1d8862761a3c2f200d70dc32a307154409ad0a60a6c298e602d52c90d1038643985c730d3b8dd5df12f7859ff48692658151efa5911668dc4e1000751d498605395e5592b7, 0xb90bfd5b5a0bab7616219256b7a075a029bc3ac001133b80373fe8fd21a4872ab756d626ec5d7574afd7adc9bee8f47f0730cb01c75800bad752bb5862ec9d539abf57d246fc1684fb28072800d1eac959d89bb0afd5b586, 0x1198f01e3b10c4ec347a00d70dc32a307154409ad0a60a6c298e602d52c90d1038643985c730d3b8dd5df12f7859ff48692658151efa59116309821e3346e27082930a046448eadd4d81303608c1231801d89574afefbdf5, 0x643985c730d3b8dd5df12f7859ff48692658151efa5911668dc4850123ab5bfe04c0d823048c6c2000d498605382c49aa976084c8610eb56f61872abf57d79efcdf8404af66f14c0002a0898ac07a0e49685e08230c2880d, 0x2d0000544919dc4851a5ac2d0000542739233b8b7a34b58584005d6ba95d970dfcbf4bbca98002262b0968391500f44b0411861440688cc780f1d8862761a3c2f200d70dc32a307154409ad0a60a6c298e602d52c90d1038, 0x7a4b41c8a8cffa3f486924009643005101b950463070782a88135a14cc8730b7060878c3e4335965a159a8e36b5d939c919dc5bd1a120b885a0000a856d7613da3b9ce6d40003d4b254d5b1612d09bed65c31337161916e, 0xbc8035c370ca8c1c551026b429829b0a63980b54b243440e190e6171cc34ee37577c4bde167fd21a49960547be9644585023268dc4891d5adff02606c118246361001800c4b14cab2df4b41588723d84ede88f8214a6000, 0x70c8730b8e61a771babbe25ef0b3fe90d24cb02a3df4b222c48ead01800d6216869a1767b2fe59379cda8002d175aea5935ea5a0002b756d65eebd965ea5a0000a82262b09683d0721046185101a2331e03c762189d868f, 0x4657ed671c49b6b08e2000226771673003b692e6dcb63887100028b30d25d1900069ab242ecf6402000541131580f41c92d08230c2880d1198f01e3b10c4ec34785e401ae1b865460e2a88135a14c14d8531cc05aa5921a2, 0x762189d868f0bc8035c370ca8c1c551026b429829b0a63980b54b243440e190e6171cc34ee37577c4bde1690d24cb02a3df4b222c28119346e2448ead6ff84006003ab2a4c61132124a5e3e1b5bd178d012124025a16619a, 0xa8f7d2c88b29898cac00c00696e3e1db87230848ead2cb79ef42c45fd3d9c00c856e3200012d0721046185101b950463070782a88135a76200c7b085bd076c001131580e4968a807b9fca625b08230c2880d4c62331e03c, 0x2a6add5b5d7b2d7617a8c80015d8a9ae159977ca980015044c5603d0724b42f0411861440688cc780f1d8862761a3d006b86e1951838aa204d6853053614c73016a96486881c321cc2e39869dc6eaef897bc2cffa434932c, 0x7b9fca625b08230c2880d4c62331e03c762189d868f0bc8035c370ca8c1c551026b429829b0a63980b54b243440e190e6171cc34ee37577c4bde1690d24cb02a3df4b222c48ead01800cac1658f876e1c8c2190848b42c4, 0xc05aa5921a2070c8730b8e61a771babbe25ef0b48692658151efa5911668dc4891d5adff0800c006320e34330ba308994f62811f0edac45fc5a2f3ac9190002f42125925a0a9ab756d75ecb5d85ea76c000a82262b01c92d, 0xd24cb02a3df4b222c48ead01800ca62634b671064547af23095b9b5b0d7a15fabe40368db60c800044c5612d0722a01ee7f2982552d84118614406a631198f01e3b10c4ec34785e401ae1b865460e2a88135a14c14d8531c, 0x52637cb28650c0a714b8c21d6adc2c5d6aed018b08f3184000541131580e49683d08230c2880d1198f01e3b10c4ec34785e401ae1b865460e2a88135a14c14d8531cc05aa5921a2070c8730b8e61a771babbe25ef0b3fe90, 0x78ec4313b0d1e179006b86e1951838aa204d6853053614c73016a96486881c321cc2e39869dc6eaef897bc2cffa434932c0a8f7d2c88b346e2448ead6ffa9b0800c006321131244837a0f601b8f90352d89d0ba25a1ccf0, 0x70c8730bbe25ef082f25976080061548688175a69a371384001d645277a31e08bc0981b0460918c96c4ea81064258303ee5384d4bfb80926ac95b953bad75072dddbc4bbc4b0001584b4898a807a0e4208c30a20344663c, 0xcc2ef897bc2d1e1792c86276068dc4e100075914989693347c4909600044c540ac07a0e4968411861473fe8fd21a4b0103cd70dc006e54118c1c551026b4ec453053615aa43100c638245921a2d5acb1c730d3b8dd42a3df, 0x648e39869dc6ea151ef9a2070c8730bbe25ef0b4785e4b218806003872164ac263926318001131580f41c92d1841046188c60e29828b2cc040f35c37001b950551026b4ec429b0ad52c719238e61a771ba8547be6881c321, 0x3b8dd5df12f785a434932c0a8f7d2c88b346e2448ead6ff84006293264ca14b85da32d3531968700ac86400015044c5603907a4b4208c3118c1c4b0f6cfeb10610a60a2cb30103cd70dc006e54154409ad3b10a6c2b54b1c, 0x400188d1b89c219ff48692184259620c65263212d8609264d44b0001580e4969131500f44b241cfeb10610411861440688cc780f1d8862761a3c2f200d70dc32a307154409ad0a60a6c298e602d52c90d1038643985c730d, 0x77cf7c97bc20c41792c89644288ab20595883d931c39926560018002262b01c83d25a1046188c60e29828b2cc040f35c37001b950551026b4ec429b0ad52c719238e61a771ba8547be6881c321cc2ef897bc2d1e1792cbb0, 0x37c5bf23b64018000541130724b7250c30a2231b805363c5bc060001582a08983907a4b73fe8f006030208c3c041441e08c6e0035963b0763ae055307638c872a10214d985ad053615aa5c730d648770d19a26eadfc1c054, 0x6466f48b343722d1f54b8e258150ee37569208590396c9a6ede00a962640848b3863845410800c32c8c12916d520340012d14a44c1c9481500f4060a667cf80a39a06044b0619bcca4e98113d0669ac99105249ccf337024, 0x67c0340014976e0841d3187caf994682100052420b7337a4598639168ee401d9dcc32cd010b496121dc64e5b799aa41282100052497821076c31831bd2244c1c13d57acd4ca2a4e7a0d54648410018659a12e658c243be5b, 0x346e3a4e30d3b8dd42a3896ff951839026b5842ba003589592ad5485869f9202a85994d5aa14a1ab532b42e304a002a3d355860840000d26388027eaecc045b54b8e04ac898d1dc3427ddc8bb176645f1308a042e298ae9c, 0x25ef0983891d5b950813386b4ec5d857400750649ac32b1566b22cb1ed0e46ad63ad0bfaf38710777eafda8c30c85a3e8410001d0c2c150760001c92d15844c5403dc9430c2883c15580b5c3b011814db0bb1646c7754b24, 0xa734eac6d8e570178005a7b4ab4c2c80025b5053382bb4f6960916209e000898a825a0f7250c3938096a08414c6104000ac2262a096839c9430c1e6b80a223029e02646c75b08aad52c90d103863cdc1c749c61a771babbe, 0xad8af8630001500f537aa0468b72735595329f92014a1840001e8a8a6ae0137a344ee8ee7c8a90019fe9cd3ab37669600960002a01eb92ae813c2ca664cf69a9aad34694e82f38054a9dd1d86209e00137aa09d21880067f, 0xd0f4e69d2b818d61ea455a580b76cde891900015c2b9b2a3180053fa6d62acaab8af16216d8c20004b41c913007a0741b921195d02c88bb4cb4d15896a7417b42e87d122a461547aa6b957b2d55ba026fcad018c2a4005f0, 0x346689bab7f071ab42a05077ce25ef92f02077c8cbc208213c54c93184594b15a60820009683972423001da7a7422c610c80bcb9861000cff4e69d0c8b10b0064da2b355216a8c8000b0160da21920002f67fd03a0f42685, 0x60e23061b021144b1a19120178413faa94833a8548000b2b4ed30df0c858df604f0002a0560392264b6ba003c94d871e0c3c041441e08c6e12730832c0a6ec1d8eb8154c1d90e54646c788109163ad699c6a971cc35921dc, 0x49ccf0df64772a6858b91460a2aeba003ae60908bb461a87c9b2610774e4a9d04fa6d50550a354e02a6b20c84fc5ee1a4988743606400007a00eb255a4fc5716ec94ad030971d521900001b96d1840001c92d07a44c540a6, 0xa8e9bc614911d600054039186c084512c686449b1335a98b92e1dc42e01a474bed1ca00001d41a80b12ad2cc5a55a06c00007244c5403d25a2999830711830d8108a258d0c8936266af80dce1904414b5966e64402da5947, 0xa6b6a5378c238d2446400007a2a09683922600eba04114ccc18388c6044b06188a686f80891b9774c89b100bc32cd75934b28e08b3733c49c89029010ae60908bb461a83206c2c3a8f591625361ca4fc758410000f561a63, 0x7a00c6454c15630d8108a258d0c8936266a396bd0d858698eacc925975a08ad815c57ed66adea635d55a8d800037df63860c95fc8a8000720f6a05a91be719f63860c95fc6c0001500e41e8c360422896343224d899a8eb, 0x77f842b18c45924b8001131500e49683d14ccc18388c186c084512c686449b13357c06e70c8220a5acb37322016d2ca3a4e6786fb23b95342c5c8a30515608df0bbfc20ee961a63ac6312492c922c00347e9122a00054039, 0x22ba488b54025c9f8bda11930b26abad1ad15bc982155112106c00006e610980002262a01e83925a2999830711830d8108a258d0c8936266af80dce1904414b5966e64402da594749ccf0df64772a6858b91460a2ac11be1, 0x62bc6a12e4fd26164d575a257eb456f92ea208b0002262a01c92d07a0845333060e23061b021144b1a19126c4cd5f01b9c32088296b2cdcc8805b4b28e9399e1bec8ee54d0b17228c145582422ed19dd0036a2360578d4, 0xdcae9490000f56895fad15be4ba88280000611701cad30990002262a01c92d07a2999830711830d8108a258d0c8936266af80dce1904414b5966e64402da594749ccf0df64772a6858b91460a2ac1211768c7c9b23ba, 0xc32088296b2cdcc8805b4b28e9399e1bec8ee54d0b17228c14559f26c8f2f083ba007261649402995a2fdacd6014f2ff5e1552a564a26d92f474a21400000e4968a807a2998388c25830d8108a7c0ee8a4c97510a26ff14c, 0x258d0c8936266bacb37330016d2ca3b2249ccf01105204845da31f237d91db23ba006d446c13f2b1502d49162645013fa7ebd158d648d800044c5403d0724b4533071184fea0158042cc061b021144b1a19126c4cd5f01b9, 0x1f254cbe99ab7cb846c0007dc0c8381ebb7c54c0003d0064c93f17b2885100003d930b24a0568ade4c144497288001692d1bc250000563bd0b24990009255009f91600044c5403925a0f4108a660e231810c3114f80dce19, 0x1500e49683d14ccc18388c186c084512c686449b13357c06e70c8220a5acb37322016d2ca3a4e6786fb23b95342c5c8a3051560908bb463e4d91dd0036a20846c2c44c845969944d256a08aac327e3ac6a559ac77a072acb, 0x260a224b91600044c5403925a0f401d3a14ccc18388c186c084512c686449b13357c06e70c8220a5acb37322016d2ca3a4e6786fb23b95342c5c8a3051560908bb463e4d91dd04f5a62bed312e2889f8bdaca9302bc00113, 0x2b8404ae9862d17e8b580007a584a1c94a3a9acb400006e50ca180006e5acb080092efbc1b15d0000e4968a807ac1c4612c186c08453e07757eefe93051125cae0001beb2568ddcaaeb346a5a52c6191f61440000f6b456f, 0x4feaa4b597ba8f566b1a6f184b717f495ad157ca2295b4d46966aa1bf7605710af00044c5403925b4e9c933060e231810c3114f80dcb051564b1a1912016d2d273cb6c4cd70ce10774d464c2fe22c512d353959a352aaa95, 0x5b85f6d3495334b1570dbeb74b90b58002262a01c92d07a00da88d815f4e9c90a6660c1c460c360422896343224d899abe037386411052d659b99100b69651d2733c37d91dca9a162e451828ab04845da31f26c8f2f083ba, 0x7d8458c20d45a35b4da8000724b45403d60e230960c3604229f03ba260a224b9840000f401d3aad05b566b00b4c4c968a7ebc32616496d0017eafd9865a24043ad397de350b680007a00e9d3922f751eacd63bd04c9378c2, 0x178129f704a0000e41e89d4fcfbaf40323760005403907a5ac01d3a186c084512c686449b13352649fa4c11658a510a20001500e49683d0074e98388c186c084512c686449b13357c06e70cbba66169ad28df26458c3227e, 0x486872391762ed91cab46228c14558d87254e85796b2da6d4a25391a86ec8b04a094000898a825a0e566b3060e231810c3114f80dcb051564b1a1912016d2d273cb6c4cd411619c21260c215c58b5a880a952ba618b45db, 0x61a771ba854712dff08288492aba7616b00151eacadc2d00033fd3728800347d7215e0001e8a807244c96803082d445333060e2300930225830c453433e4f80891b9774c89b100bc32cd75934b28e08b3733c49c894291be, 0xb4e6840053a2da5b40012d28858831ad37245b566d58adeb156e543aa4ac4b680025a510b10635a6e4aaad6a58ab72a354e5625b40003925a2b08983d151928618510782ab016b876023029b61762c8d8eea964868dc736e, 0x55052aa716b2da354d09b55a61784b2e55ec02404800006d44da8c637a6d40058dbacad8de800a6ab94dadb5aa4ae55c5d836a001720682dd5eae3c0c5cc836df57f5906d40012d073950463070782a88135a6e0145a688b, 0xe4969131582a01e84ac958086188c0a214d91b1dd520f0556b86c2c91c736e61a771babbe082c1c81054ca8d68d10380a0cb1ef9194462bc0831e6e04bde13b076268dc4891d5adfd9c6103c38f001b922885a13f240, 0x55d0ce97158178aa21c95d0002b01c9131504b404acc0959286188c60e371626020a214d91b1dd520f0556b86c2c91c736e61a771babbe0824082a6546b46881c050658f7c8ca2315e042acdfe5870ccac1499525745215d, 0xca8d68d10380a0cb1ef9194462bc082c41b85753f1bbab256165c332ba000561131504b41e839012b302564a186231838dc5881441e0aac05ae1d80536c2ec591b1dd52c90d1b8e6dcc34ee3750a8e272a32cc2057565a88, 0x6b4dc0e33048661f0e200025a0e41ee54118c1c1e0aa204d69b825b13a9fa1cd592b0b2d82433b521f0b680025a44c540ac0720f40484ac958086188c0a214d91b1dd520f0556b86c2c91c736e61a771babbe082c1c81054, 0x6105a884ac9430db703c760ec4460510a6c7996602646c7754eb86c22a99238e61a771ba8547be6881c37077c4bde1307205951ad05023288c578092ba5b4082cb5116a4e215829325ced80025a0e41e88c60e0f055102, 0x9592b010c311814429b2363baa41e0aad70d859238e6dcc34ee37577c105839020a9951ad1a2070141963df23288c5781063cdc097bc2762ec001b512ba5b4edd595876a4e215829325e1d8a22ba0005603925a44c5403d, 0x15440b010510a6c8d8eea9d70d859238e6dcc34ee3750a9951ad1a2070141963df23288c57891d5ace0018090425746a96d596b72a053ca9952431962562b4c04800ab35aab7ac3a814f16696d0004b4898a81580f41c809, 0x77c0400495d1aaec4f0c391ec276f447c10a7dc00003acba04a21a1d06b342f096d0ba27439db00000eb2d680c657561944a74b34ae800ac757cbe06f07657400540a78b34318000722b05411325a1042564a1862318383c, 0x762c8d8eea964868dc736e61a771ba854712dff082a04689be732010002b0969131500f41c84ac9430c1e0aa08223183902c0414429b2363baa75c361648e39b730d3b8dd42a6546b46881c050658f7c8ca2315ece048ead, 0x4462bd9c091d5aef8080092ba35401d6563cdc097bc2760ec4d1b896ff840f0e3c3b608561a63452a72af9f72b0490be10c4035256f5c54e72448412097a8940003925a2b0898a807b928618510782ab016b876023029b61, 0x712dfd8f6106e000c10ac34c68a54e5593ee80570ad0a937157257f5897a2df17d4560001c8ac25a44c1e8a80959286183c1541044630720580828853646c7754eb86c2c91c736e61a771ba854ca8d68d10380a0cb1ef919, 0x63baa5921a371cdb9869dc6ea151c4b7fc209f9202a82948c8000391584b48983d15002512dfc08212b250c3118c1c1e0aa20580828853646c7754eb86c2c91c736e61a771ba854ca8d68d10380a0cb1ef919446ec1d89a3, 0x1aa8acd0b9244b7f0d1b896ff84001b515408d137a32ab357cfbae15a043092092aec166582b65e43246357f32d5def5a352e31ecb8800b6b7496a2350000e4968ac2262a01ee4a1861441e0aac05ae1d808c0a6d85d8b23, 0x36ab4c2f096d0ba27439710000e45612d2260f45404ac958f0618416c2785b703c760ec70108c0a214d91b1dd52c1c55091d70c90d16ad658e39869dc6ea151ef83863cdc1df12f78440b2a35a0a0465118af020ce00495d, 0x722b09691315012b250c30782a82088c60e40b010510a6c8d8eea9d70d859238e6dcc34ee3750a9951ad1a2070141963df23288c57b38123ab5df0100125746ab1e6e04bde13b17607871e003457a04a21a1d065c6a3d4e, 0xa6c8d8eea9d70d859238e6dcc34ee3750a9951ad1a2070141963df23288cb8d3ca6a2bd9c091d5aef8080092ba3558f37025ef09d8bb03c38f1c91a14656a6af9f72b30ccda87e0fc0033fc7a36a0a4da8000410b4da800, 0x61ac90ee1a26ea0e3568540a0ef9ef92f232f09118af020024ae8d52e34d69e07e2b2560b11f77008c9728065ed68db62c001200096839118c1e199c41b96a4ac8000722b05412d2261042564a1862318383c15440b01051, 0x6b4c2b54b24346e39869dc6ea151c4b7f61208401a7e480aa1192e55ec018a496b92f0ec510060002a05603925a44c018416a212b253611878082883c118dc1b732c0a6ec1d8eb8154c1f2a32363c40848b1d6b4ce354b8e, 0x67c2318e03c1542442aeb86e014453053762409ad30ac05aa5921a2d5aec001d7115e8029e1582c5501c03a200d0e47b09dbd11f04280600044c968ac1500f41c9580a20f055055c05ae1d808cca8cf853053638ec5b8102, 0x82000898ac25a0e41e855079ae028b701199519f0a60a6ec4551026b4c298e602d52c90d103860d985c730d3b8dd5df12f784cb02a3df122ec001d7115e800048068665646e0950bb6a5ab88e00c000898ac25a0f41ce54, 0x20005612d07244c1e8a8a782bf2a0210061542883c118dc19f602612ec1d8eb8154c70531020a6d69856a971cc35921dc346dd5bf8547120186a96da80b4ed48414fc901542322d7532a4d65ad0b7803000ac757c992fe, 0x75c461e5966195096343224d8b5962d644771f0302016d2d9a94749d9299e6190441481211768c3502e021012475130c88d95253f17b3d7716bfae411c0005446623a051f607e000cf06ead38cd6a51604100000c008d8, 0x224d899ae2dc3217000809a79965f033060402da5eb264445182a4e36c770a3b3c0441481211768c35020ba263591dca821b521f84a8d61bc238642d9afd5fd1c2e49dd70d3788e00167ed02c11900008983925a2a01e8af, 0x5c8744745be8c2baaafde8218ea8ae8001500f41c91325b95061e597c04b19830268644805b4bc5a9bc6120c9dd244452382b11184b80011425da1ccc33e2d99134e114000968a807244c1e8af00c30f25003ae395096343, 0xb3f619602c156ca3ee8962a4a9dd3cdd52ba0015cac1ba2588001131500e41e92d15e00eb88c3cb2cc32a12c686449b16b2c5ac88ee3e060402da5b3528e93b2533cc320882902422ed186a1b6228c1410809aed5f84bd49, 0x9c2b00cc5883f47aa3d4af20a5b40012d2262a01c83d1861ec6b64a15e00eb8e54258d0c8936266b8b70c85c003965f033060402da5b3c04693b170220a5ac9911dc228c6b23b957c2efca382422ed19828ab042378aead9, 0xb117dd5cad4b65526e2ae42e20008983907a4b4540af0075c461e5966195096343224d8b5962d644771f0302016d2d9a94749d9299e6190441481211768c3502e0210135e2eb0975cb526365e85c8490a9897000ad947d87, 0x224d899ae2dc3217000809a79965f033060402da5eb264445182a4e36c770a3b3c0441481211768c35020ba2700c6b23b95c20084472c44c8a75151338cc3583d95d2da25d5c587aee5c4348e92e0fb400800ae22bd602be, 0x724b401d7115f950048066044b061b43c95964893307c18b5b100bc32c899aeb2696770a38226789382902422ed186a001a82239620d6ac90e8bd8010015063322a11c0009683d15044c1c8af00c30f25003ae395096343, 0x592bfaf38970000e4969131580f45412c0a20f0553bdc05ae1d808c6399519f0a60a6ec5b81026b4c2b54b24346688dd0547120e18482600202401ac404ab0aa02d3b504c93f2405513d964940ad15bcb58060000f454113, 0xd1e4c8000a81580f49683922609800e5404200c963bd0a20f04637067cc1b013b1d702a98e0a6204247308536b4c2b54b24345ab403541b52b0aa00652ca25c6fa322640180012da98ac6e1dc42de3a8353f0264002b1932, 0xcd0cdc6106ca2999833e7c0c086180b696939a805b796b111513315ca56335641ac5ee1d0010000e49683dca8019a19b86ca2999f30704c00401d41b52d456154012e9f86c05b2f6cd19a9160b8b449956d30816c00567, 0x14ccc32a3e067c30d811b9ca4d8b5902664445182b35c32088291dc25802da5b1ac8ee5455a4e7960049fa6358600da8ac252b2486c12e0b9a488a85b00044c542c453a8aab24e252a0180003d15044c1c92d04d95004801, 0x228c6b23b957c2efda82635860840497070d2446b0988d90d49205b0000f4898a825a0e72a0a67c0cf896330186c0b2900b696939e5b50c200049fa635860240305bac89fd54a419c82ba1a46c1ac018001131500f41c92d, 0x5897a2df0f82fa54c030001b1715682debf8458005c5afeb906c0002260f4968391519505333e60430df06526c5ac8dcb223b84b1bb330016d2d9a94749ccf30c8220a40908bb4600c2bc01d711a80049f8eba9208d83826, 0x9dc5bc905c40b60001e8a82260e49680158756565826ca8084018a6660cf9f030225830c9fe526ece98059b96c43ada5e19644cd75933c49c450ee147044c6829647048d91ca91768c01857d71acb5246a05c0b77148b2e4, 0x3446e82a38953880404b7060d9859f1026b40e02832c7be465df12f78416ee1891d5b714b72e40d13896180358837012de86a23ac585beac65f438c221d6002e1dc52dcb92195be1d45f540a12a971f1000eb00009939c91, 0x712a710083860d985b83be25ef099f1026b4141963df232b0eacacb01216ee1dc55c83aebf9165a17e82d8002262b05403d0724b4130014c60872a006c95809b2a29c2030c2883c155ae1d836111814dd8b2363baa5921a3, 0x4c00ea55c3b8a1a17216e1d6b1012de8b7d08940a120e31f2b1a005842bc1280022c362fd2d01d6000969131580e45403d00298c10e5400d92b01365453840618510782ab5c3b06c223029bb1646c7754b24346688dd054, 0x41a1e63d8010005bc905c41d6000898ac0722a01e92d0b656000a630439500364ac04d9514e101861441e0aad70ec1b088c0a6ec591b1dd52c90d19a2374151c4a9c4020e1836616e0ef897bc2658f7d9f091d5ab0eacacb, 0xab2b2c0364a6c230f01051078231b833e60d841b2b2c0a6ec1d8eb815440b30a29646d698eea9648688d19ba070150283be712f7c97a9c232f0a712010b656012a735c33bafe5fa1d72504ec391613c2a60975bda4ae2115, 0x28f8424951826a094000d51a62bc048003482a0a412d0720f4a30a667c30df030237394b1b335c32088296b264477096330016d2c8a31ac8ee553f89d4fd7a1fa03200c000560a82264b41e83904202401e5404c00561a63, 0xc20ddae2003a92e4a1abf40122bab9d4c9303106a2374844563b69235cb242f8254c6255323f97e0414b180404c0001c9a407a2a0a412d660f819f0c36046e729636d64c888a30566b864110523b84b005b4b63591dca8ab, 0x930024f04327da4763223784206e724f507c16c001131504b4a41460720f4d2006928299f033e186c08dce19ca58d99a92c66002da5b3c046939838220a5ac9911dc228c6b23b957c2efca382474cd9006b4660a2ade5b50, 0x3b84b19800b696cd4a3a4e67986411052048e988a31ac8ed901180d68cc15ca8ab60ef85a8610b8800ea4b9204c2105e0d68f816ef45e75889047bc98012b08f04327db3909f83eb534f8b18260002a30c82360ac687c8f8]
private def c_0_3 : List Nat := [0x696cd4a3a4e67986411052048e988a31ac8ed901180d68c3a4b7b5060a00ea48093c10d46b43223b12e3210546f5f6baab4b5ab96c4af65b37defaabc0b6000d203d2904b41c9131500185333e60430df06523738db59322, 0x7c0cf861b0237394b1b6b264445182b35c32088291dc25802da5b1ac8ee5455947c2125e9014322c0005703e7da2b8000d40b8fb4758002265201e92d0722a0d2392586299985c467cc0861be0ca46e71b6b26447709600b, 0xd250132118f86342dd73a983ac5712e5c44c8ae1846017f8130003482a01c94825a0f45333e186f81811b9ca58d99ae1904414b593223b84b19800b6964518d64772b5a0c21165129b2ff12e0000e4d203d15052096b30, 0x2e454c0002084c4bc0003907a254153f00b6000a31a42262a0a403d0724b453330b88cf9810c37c1948dce36d64c88ee12c016d2d9a94749ccf30c8220a4091d311463591db202301ad187496f796d4034b7672400401d49, 0x77e51c123a66c8035a3305156f2da837600371001d49ae7530758ae46e454626920b724a48a2c1beb26193f0a3c1904ec7635d14a279cb3235d63d0cb31b0f63792f2a6428ae00e03415a7159353a0380002085657000037, 0x48e988a31ac8ed901180d68cc16724e24fe8aab08eba7e37c0a41a196000d20a825a0f41c94828c44c5333e60430df0652c202489217b724560dce19c6ccd496330016d2d9e02349cc1c11052d64c88ee11463591dcabe1, 0x7c2d18748262b05ec9209201c025611c37db0c84a8d60f71e8f046789a8dc865e72fa32c1f5619ea9fc068003485209683907a44c5409514ccf9810c37c194b080b13738db593223b84b19800b696cd4a3a4e67986411052, 0x4c60a4155a801c0001e94692904d3f03206379c07000226520968a80726901edc4007525c90a6660c1d9f3e06044b061e5274c6e70863664402f0cb35d64450ee34b0d251c1131a60acf127052c8e08da80246c8e540696f, 0x9e12512d80d0012442d8cb0000e16105a01c1a80b02604c0005403d04d2512dc9123b3ee771653bfa488a8260002a0a303d25a5609209292298d2dcf1a053a8ef97f08c456b1582d24b1032c1204c0001e94601c56248c10, 0x25a2a01edc4007525c900dc94d8461e020a20f04637067cc1b0832c0a6ec1d8eb815440848e61646835ad16f63baa5921a23466e81c6ad0a8141df3897be7d48cbc24e51ec13573a988007506a22a03b4900f196594ac11d, 0x5192ca5aae8570001460f21e88ad74d249688553e589586b11532fa54c00561ac484940c822a6001331634111f8850001500f4a31132900e496b096598b983b1ccb630c530ca0a609d919a263a328000ac072518a4113, 0x1d5531614142b839a9f10aa7f6a4efac34c68a4aec4b1ac4360996d89b1acb88e60006c8ccc822e2000898a848206ef416d0002a09244d8d64348680020c6423f15d00044c01ac4ab4b30e80e6accb80995fb3be92e270e6, 0x687964dc3307c002da58e60002b0a412d07a5185403901b71001d49724cb0de0550782319f306c04ec1d8eb8154c70650a6cc2d950690281814dad323347a998531968ae44d137534e0e02a05077c4bdef9f5232f08a9bed, 0xd242aee210d2b04902dc321ac37e33c9e46e43400039150692e2003a92e48034351ad0c89f91d8c912d1b905a99296ba8f91eead2b1578b5ab117310d21a002d4d97592b96f390d0005209683d28c0e4540e60a2c08960c3, 0x21979cbe953a7d218f015d5c65c6b41721b292965c78332002c9d9756e5c8000392262a0a43925c75a06ca4a5dd1e2d52e15e176cb880025a6919856e5c036eedc5b878440ae8005895696619a264b80a98001500e5c9115, 0x5e067eed8f794b779719b2000b8170dfd33e0001e9a425a0e4898a82903982ae4a77acf127350cb2cc098dc43b8d0c8bb461d2035f682821ae488ae92ae90dc559f2006560bd9240b70c86b07b1bc37e3f49e46e6523b452, 0x86a2105e0d68644fcb19b21f155eb12c48ad4f88290707c012614df5a271cf055820e0001e9a425a0e42a93f1092086b115d255d1816592a715a9f1052e55d6be80441c6caad56e5d057d702d187976efe0a3111364d9000, 0x77a41da19121cc0005411307a520968393498407324e01b71001d49724155dee2ec9596716b6228ad0d9e35066051f0cb22d640889882337c77029305c8e091ca9177c22ada33bf1d224d2c1a77db0dc14115d24434cc806, 0x864379a19b8c202489257486efb401c5721979cbe9532bb4fa4303e20f64d5b856bb03c8bbbf30ac000a403d28c44d9e343371842e21073c11311ba33af142e352af182bd2fe1070016f2a617120e000a40a822639992855, 0x28c520d239222ba4b2cb30b88ef5a19b86c5ac82a9bc6447708bb461d2cf098b0560402f0c9f286a560bd9248641ec6f85635d6f23b10c46f16883856001706de2fe20e0005414807a518d212d72445749330b883a61a958, 0x22556ab126e1f05758024d33f414890002262a0aeae033e4c95824a9d8574001131517f282a4a2ba001622e8a7c5c889000290cf2e2003a931c6bc90c46eb96a65aab5aad086800290cf238dc146e4300011307a4b454039, 0x21a000a403928c2a0d2113724474ac0d6ae971074b05c32cf011b431ee434d71128a890482d62aea3e00d8ec2a75861095d2e48dc0d46f1ee000d23fc7e642cae80007a0e4a31a4226358dc610178276ba0e935d15082d75, 0x290e488e8d6007524d3dc41d2cf1a1a4f21b6f238d7946eb96a65ad5684340003928c6906b5741d26ba2a10521b56ab10f82a7584b91125e04340019fbb6448001465894f8b92a75eab9aeb2b7b129556cd9cb40ab57fd2d, 0xaaef71764acb2c08de343660f80a3e19370089e8362016c882924e6786db591dc048fa89882337c45d82e4768ce5474be1156efc49a5834efb61b82822ba482b0d68644fcb18f721b5d482c5658854eb10f80ac0001c8a8, 0x3b89399e64737c158000ac07a4b41c94801a00ea48e60ac30f013250a20f04633e760ec75c0aa638328531020a6d69919a3614c65a29a26ea0e0d3bbe25e7d4d6bc20ac0005414607a5208992d0726907300db8800ea4b92, 0x480aa275046af2b957538801a0014097d42520873000150b129f10ab528a54e0ca1940001e9465894f8855a958698c83ce608c3280011325a5201e9460722a02b37025830cde3433e592b2ce19370d91f01476c4c89e86b2, 0x264b882b000072520968a507a5185400db8800ea4b920ac1a70cb34658c24de0770d46802a83c6e0c198e65b63d5305332d7622a992b65646b09069a363ac64d1375070151df3897be7d40b02d784570655611cd7a161a7e, 0x46939839bc044149810c3ca5acb3732237d91dcabe177ee99b23ea26809081b92006d45612582aa55aa611546fa482b0caa8025d160f73284bc090c79dc16c8680007a51861b024fc5ed08c821ee00161acbab232800568, 0xe0fd0ae80014a58c320de7e04c40011314a0f41c94825a2a05333e25830d813e074c6f0d0334ca5acb3732228ef412733c37d91db20220a4090aa956ae8448001a42904b45403d07244c528a6340cd19f12c7c051de833c, 0x5159af412f5c0b0c7bdfb32ab3abe97100044c540a52900f41c92d14ccc19f1bc340cd1810c37c194b5966e258dd8a3bd06449399e0220a40908bb461d2e98df6476c81a406115d244c69f2c42a7588ae953000294be8f8, 0x3485209683907a44c540a50077100600da92298d03340d2cc19f1bc60430df0652d659b89637628ef419124e6780882902422ed187490d2255cdc91534486fb23b9574cd91f513420602f082c44c8a751555aac33896615d, 0x7c194b5966e258dd8a3bd06449399e0220a40908bb461d26fb23b9574cd900600d007525f51342061a405e10724434895732a6890b8d3e2636a561a6327e81e3f1774feaa520ce40504bcca19520e5c400561bd0574bb800, 0xa59b8df64772ae99b237604845da35497d44d08180bc21711c92c44feaa520d3e9c92b498828b524bd6193f35d6f083a378ec35a2b1c5aea5347643d1d8000d21480724b4a303d2262a0528a66617119f1bc340cd1810c3, 0x6a35cca9a241d9568bbac320e9914ea2a59938ab30285c04befd9ae59d5f476000a7d6a4989070004b41e913150294a314807269001d7314ccf8963e028ef419e224660939a81bc60430f29322341ac88a305012d459a022, 0x4593893f4b152e7368f2c938f308760003485201c92d07a44c540a528c5c453330b88cf8de1a0668c0861be0ca5acb3712c6ec51de832249ccf01105204845da30e937d91dcaba66c803006803a92fa89a1030d202f08392, 0x7242999830767cf80a39a06044b0619bcca4dd9d30227a0cd3596106441492733c0d39b88a103048fa8119be60a45c9a64768cd91ca8e97c22addf9711d8554ab11222a08561258d246baa612f46e158090ca18f5002d897, 0x9e33901f9b20f46d925231bfc6d80003d0722967a25f1451a86b3fd028196781b6000082171b20015b6b7ae233e00065540332000528651be595f81950005548dd722e2000541480726909691314a0f4a35c401803401d49, 0x72445749003a9815b250c3079ae028b7064ad8446053c04c8d8e9a2070ec5d80aa346c65babbe3eaf0ab9854712d970827e480aa0b599f36c968dc80014a4b4a411315030c1e0aa67c409ad003a983a82886a6e0c9583392, 0x17824825bf436c000a30ac0724b4529131519286183cd70145b83256c223029e02646c74d1038762ec0551a3632dd5df1f578400eb9a5a0a8e24db16b36c000898a8248906415e83d8710001481580e4968a52260f454146, 0x11814429e02646c75b8325d70ec1b0bb1346c65babbe3886d8db0002905185612d14a44c54039c9430c1e6b80a2dc192b6111814f0132363a6881c3b17602a8d1b196eaef8fabc20075cd2d33e204d6aa60ea0d58427b1b6, 0x1580e45294825a44ca303d151928618516e00f05533e204d69b0891d70c9446053c04c8d8e9a2d5a00ea606a1d46541c3b176068d8cb7577c7d5e1573724968db25b9e0474f1c7e36c000528ac0724b4898a8c9430c1e0aa, 0xd24428ca9994b46d8dc91d9e12ccd4ba94c60100680014a16e3f4f03c66e4000ac072294a412d2262a1c9003a9815b250c30a2dc01e0aa67c409ad361123ae19288c0a780991b1d345ab4350ea22ba48ca9993726d8db000, 0x1580e4a412d3482945403d28ce4801d49b88030068ecc94d8461e020a20f04637067ccb029bb0763ae05531e64ac8d0690212268d8eb5a632d14d13752060e3568540a0ef8aa3df3eb5cea6119784554b886a1d415939115, 0x14a3acaa9b60002a0898ac0724b45280d00753172573019929b08c3c041441e08c6e0cb029bb0763ae05531e64ac8d069a363ac64d1375070151df3df3eaf09390ec400964aac7b1d800001d4c724158db3a9a6c3b000113, 0x7c00882930218794b5966e6444b0a3bd049ccf0df64772a32cac0069286e40011314a2a0a403d0724b453330340cd1f033e25851de81bc60430f2932249dac99e0220a40933737622ed19d31bec8ed90db0af22443486800, 0x14a2a0a403d0724b5c90a66606819a3e067c4b0a3bd0378c0861e5264493b5933c0441481266e6ec45da33a637d91db21b622ba485782360ee55f0bbf6a0434dc8934b10dc498002262a0a412d07a0e4528a6340cd19f1bc, 0xb7249160df9c50f94e8ae00044c528a82900f41c92d0075cc53330340cd1f033e25851de81bc60430f2932249dac99e0220a40933737622ed19d31bec8ed90db0af6a0fa8570562b00189714c5c4530003a9a6c43400113, 0x3330f86f8ae000690899481500f41c8a525a298d033467c4b1f01477a0cf011a4e60e6f01105260430f296b2cdcc88df64772af85df803ae6cc01237622ed19d336436c2bc2b10d4b04574911460a2ada83ea0178405714c, 0x72690a40a515044c9680d00753172573018e48760a6660cf9f0147340c08960c3379949bb3a6044f419a6b2c20c880585249ccf034e6e228091f535037cc148b8e8c8ed19b21b615e4542b692126434572952ac31c65133, 0x60ecf9f0147340c08960c3379949bb3a6044f419a6b26441492733c46e1a7371143a2091a802337cc148b8e8c8ed1849b6472a9c93a1b677e2bc8a856d244352c01225e40ca604a82016cc68149251e86f99189e0500003d, 0x1878082883c118dc19f32c0a61a9d83b1d702a98f325646834811a363ad698c9a26ea0e02a05077cf7c8c97101e2bc081df3640500011325a03d11c1401e0001e8a8072520969133482945700d00753172573018e4853330, 0x8b02b8000a807a0e4a412d14a44ddee596a0f80a3bd049c24c0012d01830c25051078231616b88281682800014b5c4578c30a20f02ebb0762835001b2094000541131580e4a412d3482940600d0075cea62e415c05325361, 0x634c14126471d4025b20ae15f5c4aa9030002a0a303d2900e4899a425a2957200c0a0155dee4acb224cde343660f80a39a0c326e0113d0d64c882924e6799b88a1d1048c148b8ea012d1a1b8ae6a22bc758ec000771611c3, 0x2a8e25ef9f50a0f08e927225e098d384a00005006b92006b91cd0ec2066f02a84a5855229b2c41d80005414607a5201c9a414a44c96ae4c32144960c36867cb256591266e1983e028e681910a7044f40ee1d12281492733c, 0xe41e8a51570c85889592348c140df22ba48280001580f496839290518d20a502803006b92006cb1849bc0aa0f04637067cc1b0104a760ec75c0aa638c945320d0b440848853364d69851a371cc34d11ba071ab42a3be, 0x4e2140ac05300d0d6529e04482105e0f92a737c1f006000520a303d25a0e4529a42262a061e596603a4063ed156450963433718432513f2b04740343594b2505e0d61f20a225d6222a54c82ac4483a481f4ad26271c02053, 0xe41e92d14a30f2cb301d224c0480c006fb4030afae21700300028c690899481502941e92d07230f2cb301d2030498097da4b1f01477a0cf011a4ec5c149cabe177e2acf93647d44518134337002f0864a58470e1baa2, 0x7a4b4898a807230f2565966014df00527d4c089634337002f082a24e22328ba9d1634f9f80420a60008983925a2a0a414607a4b1a19b8c2030f2cb30c944fc9a907a2e9904600028c0f531a6420e14c000af584448a9850, 0x2ee9fd54d2b5fd79caed565c0b42ff5dd5be018000036a2b11d4d5aa915996fae0bf6230001130720f496948150294d212c187965f01477a0cf011a4ec5cf85df8527d400caa8286a35c49a053a914d96205300051852948, 0x7a3b00a00c01ae480184ac321458112c186d0f171f2c95964499b8660f80a39a014f8419100b044f43371140a49399e31a60a091f5023c8e45db239568cf84558e977e018281550a6d46b89c325e6b04653ea6c41d512c3, 0xbce39838c0214e0010015c8f614c000392904b4529bc6e01dd8e1a00782a848ead0940e02ab257627d5e120d60cc24060af22ab0b4910a0a05701347b0a20004653e0a0000d21542ae2bc25000150518a403934844c5292d, 0x58835b2b1e60c0302988c0a042ad4ac34c68a54e4e608d70453d61bd0398280002900f49683914acd30c9bc0aadc192877638c272db2363a6881c03c762cb4551a3632dd5df1f57846805332c0a8f7c8135ad4cc787b2fe, 0x63ad698c9a26ea0e35682c0a8ef9c4bdf3eaf08250510ba354283514009663d8060005201c92d14a0f4a30a80d2cd30c9bc0aadc192877638c272db2363a6881c03c762cb4551a3632dd5df1f5784058d00a6658151efb89, 0x4e573afbcf90a0e06e9051000d00d2b0f674d21f5a83556140003114020e000542a940180a00007a0e49694814a035c9003018050760060d38659a32c6126f0d00770aa0f1b80a663996d8f32d7622a992b2341a408489a3, 0x431656320540ba0001ca171b8150001a561ecc59bb396364619d3be676cf5a034869ede428853058e767cdb5b62e042880014a0b0160000580b6e302c000c5a0005300069587b3166ece58d918674ef99db3d680d21a7ad8, 0x674d21f5b7b6a2e969b550aa9509662cb0715b2ff5c75c02300034034ac3d9d3487d76a1bdb51ae35dec82b4028175d2d36aa1551662cbad97f97005d0000e2bbd87636461931a561ece9a43316a4d01a7b581cee8028b97, 0xaea754d78c39f8e7d43dd20a200188d26186001844be172001d00e7070c6c8c32634ac3d9d348662d49a034f6b0efa322190a2e9ece8a643b39e7ccfc14e9a2e50ac000cfc538a70000e45c8a700052c4e0a6000d00d2b0f, 0xa81450c9e91731a1390d59dc940288003f03546a80063e3546a8002de835394811aa000fc123172001b6ba01ce0e0d2b0f662cdd9cb1b230ce9df33b67ac99a4352680d3dac3eb6e277028d9db44b55231d95af72afb8b9, 0x89869e770ec058419f6cc520440c0033f20440800037272408003111d83b00012d9263b00032e1b8370003166463700011346c2b0005a8118d00d2b0f674d21f5b7bae2cc59bb39636461df33b67ad3dbcb1402839dd00ac, 0x70840c2a46443339e7cb9fb941416aa68bf241d0f10300069587b3166ece58d918674ef99db3d70839da8d71680d21f5d3e20686673cf973f7296aa68b4441d0f103000c2282107000db41c34034ac3d9d34869ecdd9c8dc, 0x7d6dc4ee37b6f01755c08c0a35f0e92e415840c288002076b6a5107ba56d4282d9bee40c001a561ecc59bb396364619d3be676cf5a03487d6e11c3b9f9ce41c001a561ecc59bb396364619d3be676cf5a03487d60e073db5, 0x5440c8680062cff88180014a0a81500007a0e44a88c0005181ea630ba001a89a561ecc58d918120d7d9b33234c4a1ae3a10a3698288006dac6c8c33234ac3d988906becd8d31286b8d45d0da8ae2c999d3486a4d01a7b58, 0xb526a414bf87d869c8ed54246b30a492823a0018892825000096c9b2500001ea5f246001a01a561ece9a434f5885608c91d000c448c9190004b4a30a59326ec8c80034ac3d98b37672c6c8c33a77cced9eb40690d3dbca66, 0xd1fa404b000cffa002f00034ac3d98b37672c6c8c33a77cced9e8906becd9a034869efad991a6ae2d45b585123b4e1b01354cce842f096700e89c1b8773e911b7aab9d6144001464ce4d40036d6a35c4d2b0f0ba23086da8, 0x6dac6c8c33234ac3d988906becd8d3051cfe25b4935c7444359bb39674ef99db40690fadb89dc6f34ca32947a6adf96cb78b3e5300032f28e51c000a844251c003032724e400312c784e4002b85697548e80011843486800, 0xd24d71c0381744476c42c021ad01a434f6284e4a615371855cb1aba11735cb8dc92980018f9f92e20018f88b11600181b1011622c0003925a7d0a308b116000a303d4ac58c003032ae55c001f42910ccab8003f058ca9800, 0x5797d9613a2298ae9b4541298001b6b1b230cc8d2b0f662241afb3634c1473f896d24d702f682007a108ed8821adc4ee14c6f0df0a600034ac3d98b37672c6c8c33a77cced9e8510bd9ff41003d08e21990906becd8d3096, 0x4205c4001a663646199051cfe25b4910d34ac3d988906becd9ae05ed0400f42340674d21f591db10b015e5f6298db12236f556dedb34e82980018d91866469587b31120d7d9b1a60a39fc4b6926b817b41003d08476c42c0, 0x50f72517a1443d361c607c8ca5dc0014b63e1f03e000298c6c8c33234ac3d988906becd8d3051cfe25b4935cd2617b41003d08cdd9cb3a77cced9eb40690d3d8a2c0b937d95c578bacb593d38b2e35346adc4d283540031f, 0x66ece59d3be676cf5a034869ede58a0d5b117dd5c5c9428a1a6c22f7181f10f46534400028e7f6ccd00d2b0f674d21f5b7b34cc6c8c33212da4886b31120d7d9b35c0bda0801e8466ece5df33b67ade58a0501ab622fbab8, 0xd09a1b443662ee68b44acb3715a8dc9770006e56036c372002c45f3570bbeea9b90019fdb334034ac3d9d3487d6decb194734f388dc00067ea4cd380034cc6c8c3320a39fc4b69221a69587b31120d7d9b35c0bda0801e84, 0x230cc8d2b0f662241afb3634c1473f896d24d70bbba221a17b41003d08cdd9cb3a77cced9eb141aa68ac45f7370ae143dc99b08506a80063e78cdc0002986998d9186641473f896d24434d2b0f662241afb366b800c2f682, 0x66ece58d91834ac3d9d3be676de46e1ba1b3138e246d22244400303388710001483e90ece20000723646c8001508a0dd0002262a1111a2000c6c8c33234ac3d988906becd8d3051cfe25b4935c2eee88869a20a04340031b, 0x21a444a61579da4340033f55c55c0032f298530000a84925300003d28ca20888002ee53028e7f12da48d2b0f662c6c8c0906becd9a033a690faddf3326e2699bf53c21a04db39b86d4688abc0b22263886800602638c7000, 0x69ec500610d4e45dcc700063e5dcbb8004009663d977000c7d0690d000c7d000d50001473f8030bda0b42686d1035486e890a2001a01a561ece9a43eb63646199331120d7d9b1a60a39fc4b6926b85ddd10d5556dbd222ba, 0xec001b6b4034ac3d9d34869ecc59bb39636461df33b67a9658a0d5120d7db89dc2739fc018960bda0b42686d25a4f4435c117a2403e9431d5f9ce9ba73cfb4e20002963a8dd0006e469587b3166ece5bbb486e8ced9eb40, 0xaf9605f73c6000d2b0f662cdd9cb1b230ce9df33b67ad01a434f628716fe1d051661a3e9e10007e0c3186000c7d0b1d000069587b316364604835f0ec62080bef38a000a5901202000fc188310001818760ec00052876, 0x144d331b230cc8d2b0f662241afb36628355a033a690d3d9bb3977cced9ea593c27a7449c4aa84e4d091eb0e7ab43e853d60015b2b8bac7a80068323c4780031f34268400303342684000a528c7d0d09a100078ef51e9, 0x6b0fad9b84602b3980a800570ae6da200000db48a3723e5606bd35c5735e0fd00063e52c408810002940700e0000f41c8952b10d64a09d3f20001c83d8652444a895000519399f7000c21a11f2000518008010006908a114, 0x69090120000690841080007e0b796f000db48a372680ddda434f34ac3d98b37672dd19db3d006e95a8a597d67c9991a66287e4bb80e1027e900368af0b4dae5a86f61740aa01000dc8f93266eed20d2b0f662d49a034f, 0x67a7dda034f006e95a8a590027c9933526b0fadb8b3234c804b79082407e900368af0b4dae5a8aeedec2eab60713b80add64324bd044f9382e0d06ac0582db2e7abf02a002e95ceb636d56ca0d000c225e208000cb89792f, 0x56cadee8200000cbcfd1fa0002a11a1fa000cfd5016e000db48a372680ddda434f34ac3d98b37672dd19db3d006e95a8a5934c7dc0a86825e0380a8003485b8978006061a0340006da451b91a561ecc59bb396eed21ba33b, 0x67a00dd2b5131d71cfbb4069e9658a0dc2ee64e5737a4032450420e4200001ea5b41c00188d2c4100019fa97402001b6a00228dc9a0377690d3cd2b0f662cdd9cb74676cf52cb141aa7c9991a6273605ae08b1916495f2bf, 0x662cdd9cb74676cf401ba56a296400ac23e4c99a93587d6dc5991a61b863ae39f702b52698d432dc7e9002c46d07310810995c805041b13772c09281500069092925000294a31bb376001b91a561ecc59bb396eed21ba33b, 0x1322640000374ad452cb37672c50bb9f91037014097d4007e4003114008000012d94c8000037234ac3d98b37672ddda4374676cf5a034f628a049297d8f86c4001f82fa5f40031f4244940036d228dc9a0377690d3cd2b0f, 0x690d3cd2b0f662cdd9cb74676cf52cb141aa7c9933526b0fadb8b3234c4e5bd37b7d810dc02b7aed6c845ab9b515e0e612f4016b9080006dac210020000044d1ea00000c0c218430007e44c82d7da7e4000a505a0b40014b, 0x73d60969b5cb504940036d02ab12df368228dc9a0377690d3cd2b0f662cdd9cb74676cf401ba56a296400b141aab0908125a9371497925000cdd9cb144240e2f420e24a5f63e125000c4519212000db48a3720a8da1a0377, 0x6a23552c80102a496bfd7a116ae6d48c96f6175b32c33f2b9aeb5ca56f74941aab02a002df5e83627e40036d02a451b93406eed21a79a561ecc59bb396e8ced9e80374ad452cb141aa7c9991a65896f8d8dc0bd0b0cfc925, 0x636461931a561ece9a43316a4d01a7b587d6241afb377de07a7684ebc5780928f92fe5fc003032fe5fc001483e9120bf8002963e47c8003f05fc928006da451b91a561ecc59bb396eed21ba33b67ad01a7beb6284e401ba5, 0xb0ead95c1eab9da1d5fe850024790a00034ac3d98b37672c6c8c33a77cced9eb40690d3c4835f6284e5ae08b34367c00abf420001a01a561ece9a43eb6d8bd92236f5565fc44928be4b04bf8006022244480042e22444800, 0x64cd49ac3713b83723e99e2fe852fc216bf2918eca1843a5fc003089808740011349686000128be4b096aad7a928580005134cc6c8c33234ac3d988906becd98a0d5680ce9a434f66ece5df33b67a964f09e9d12712aa210, 0x662241afb366281446ab40674d21a7b37672ef99db3d4b2786fd97f06a67a073efbfc224bf80028ca30cf0006db7f0d2b0f662c6c8c0906becd8d33320a2712aa1eb02ac506ab40674d21a7b37672ef99db3d4b2784f4dfb, 0x44a8940030897e894000a82269051100060688510800624885108000410c51080034ac3d98b1b230241afdf15ed78af01251f21c5f7216000c0c3887100029438871000690881100006909592b0017f0d331b230cc8d2b0f, 0x720f44e89d0002a0921240008a00dc0d7dc21442800296c7c42885000d00d2b0f674d21a7b1b230ef99881b0648a40d8006114191480014a0c81900014a06c0d8006364607c8717dc8a00036d34adc4ee5e8bce888ebafe, 0x6364619d3be676cf4d3332120d7d9b0513895518a0d5680d21a7a593c27a50b19ebf65fc883266a4d60959eb02afad7b2446deaad0a4ed09c885128852484951481b13b00444df2454b06ad01b000bf57bad55b76e515000, 0x6061d03a000348614bf8006da144d331b230cc8d2b0f662241afb36628355a033a690d3d9bb3977cced9ea593c27a6fdb266a4d61b89dc2fe4ac8801b6d97e6fc2163b28740d80015044d22a16000db6fe1a561ecc59bb39, 0xc0cec9d9000294a31f43b67640005134cc6c8c33234ac3d988906becd98a0d5680ce9a434f66ece5df33b67a964f09e9bf6712aa1eb02a06d8017f0e97c8c2ad5584b06a4a145af7e00d800620614c280025b064c2800, 0x5ab786a49b15c82b2efdc533cb840320a3b66c89282cb827acd900067e7e0f59eb00052d979eb3d6001819eb3d60001e94615029561a7e480aa275046b01609a69eb000c0cd91b2000c48d91b200125cdd9db000c7cec9d9, 0xdcbd17a00069587b316364604835f2fed019d34869f25c1d9db0640c6f383b0005181ea7e3b60018183b076000d203b076001b6dfe34ac3d98b37672c6c8c33a77cced9eb26690d49a034f6b0fac4835f6e27718a2f7, 0x230cc8d2b0f662241afb36628355a033a690d3d9bb3977cced9ea593c27a6fd9c4aa84e58017f0e97f8c2c0e5847640a9b2be06781d97a3d68281983b00029419833000c410520a0004b61220a000c44f59eb0004b6559eb, 0x674d2198b52680d3dac3eb66e7ac1997f414078274ec03c00049124636461931a561ece9a43316a4d01a7b587d6ef99ba18112fbc274ec13a5fe351d943c22400308a0e7640003d4f85fc0033f12424800051036af8d331b, 0x6da0eefe01b580144d331b230cc8d2b0f662241afb36628355a033a690d3d9bb3977cced9ea593c27a6fd9c4aa8dc4ee19e8fa2249401e584bdef09b13656f97098eb8e078001b25aae48d90002f42489231b230c98d2b0f, 0x676cf52c9e13d2712aa01e11267a4b89d3b6fb819031bce078005f35ed78af02281120001d81b580144d331b230cc8d2b0f662241afb36628355a033a690d3d9bb3977cced9ea593c27a4e255403d7cd7b5e2bc04940f000, 0x7249a0a5494b8e484814ea3d6000fc1212420019f94a2940019794a294000a303d150528a500067eaa0d900065e0c418800150900188000777f00dac00a26998d91866469587b31120d7d9b3141aad019d34869ecdd9cbbe, 0x42e0e47b0f6000c04cd99b000c0c3786f000db41ddfc34ac3d98b37672c6c8c33a77cced9e9a6664241afb360a2712aa3141aad01a434f4b2784f481b580224cf5fb64cd49ac01e25644042a2506276e7a21e3b2facd9015, 0x192862e92b7bacb99c1b9f18631800372680ddda43eb57f7dd41aab430001b69146e469587b3166ece5bbb486e8ced9eb4069e7c9991a66284e6d4b5c116e02bb53256e850003141aa77ea53a01cf19d0500063e77cef800, 0x186ae2caaf55cd754618006da451b90f6464e6c61a33b8b6d41c0c3000db48a3723e4e3572435af8e79198006e4d01bbb487d6add485d65cce0c618c30014fe9b578b10b016dda246400188d19456001b93406eed21f58c6, 0xb8230c0036d228dc9b305d680ddda43eb6f60040a9a561ecc59bb396e8ced9eb4f3e4cc8d331427230dae08baed5f95b2b75c9762ebdc35d00e2de0c3000db48a3726cc175a0377690fadbd801588054f933218c8ac76158, 0x69efacd2b0f66ece5bd85d6ccb0c1c02c9cc40822c35b825f4635e72f8000d217c18c0018184508a00000ac4428b0c618c3000db40a9146e4d01bbb487d67c9991a66f200dbd85d6cc30ea554407039cd8dbf0a779dceafe, 0x228dc8f933234c3d9112c434ac3d98b37672ddda4374676cf5a034f6f200d050c34b352aa2351a64e8073c670a65f2d4d416b8998a9b80744d6d0a21a45687db54fc0a6000a3255456000a3251428001b69146e4d01bbb48]
private def c_0_4 : List Nat := [0x6da0eefe1a561ecc59bb396364619d3be676cf4d3332120d7d9b0513895518a0d5680d21a7a593c27a40dac011267afdb266a4d600f12b220215128313b73d10f1d97d66c9b89dc31c9a829c94724484814ea186001b6815, 0x34cc6c8c33234ac3d988906becd98a0511aad019d34869ecdd9cbbe676cf52c9e1bf6c99a935803c4ac1ddfc389550f481b580224cf11010a894189db452fb8379eb7d66ca7647c6e266e298c3b76748564c68a42d45a800, 0x16a0010b8fa186001b69eb34cc6c8c33234ac3d988906becd98a0511aad019d34869ecdd9cbbe676cf52c9e1bf6c99a935803c4ac1ddfc389550f481b580224cf11010a894189db452fb8378b5bc24656fac2a862d40036d, 0x6da6998d91866469587b31120d7d9b3140a2355a033a690d3d9bb3977cced9ea593c37ec0f11064cd49ac12b0777f00dac03d2712aa3eb11267842a253b60c4d92299e8878ec9eb16a30ef09195beb0aa4ba04d13aa4a102, 0x3b62d4924f443c765f58929d813910a2918cdc4ee1391f4055c91a1b4c529675835a171ebf98e1f4001b69a561ecc59bb396364619d3be676cf5a034869edc4ee3145be3eadd98e4d570cbbba02053a87d00060282c7d000, 0x3436988c94a408166d014a000c0ca514a000c48da94a000690af119000db41ddfc34ac3d98b37672c6c8c33a77cced9e81b580144d3332120d7d9b3141aad01a434f4b2784f49c4aa97ed933526b00789591044abdaf999e, 0x1244918a0d5680ce9a434f66ece5df33b67a964f0dfb03c441933526b04ac1ddfc036b015f1e97d6894edaf6be667a7604e4423eaf0af7294b1161da409c000d2b0f662cdd9cb1b230ce9df33b67ad01a434f120d7d8a139, 0xbc4578001a561ecc4eca292fe66c002be58167cbe00068069587b3a690d3d98b37672c6c8c3be676cf52cb141aa4e445a04b523e82e95e0007e07d0fa000c7d820fa000db4d331b230cc8d2b0f662241afb360a2712aa0b5, 0x4b2c506a9391168107d05d0536a0cf00016a6998d91866469587b31120d7d9b051389550ac04e24a4918a0d5680ce9a434f66ece5df33b67a964f0dfb64cd49ac01e2560eefe01b580af8f495e2f9681ae216b5266d6199e, 0x5801455f1a6636461991a561ecc44835f66c712aa340674d21a7b37672ef99db3d4b2dc4ee0012b0579b40547d8678be5866b8b4c21ab656f6a2c85d80babd50c5d22bc001a01a561ece9a434f662cdd9cb1b230ef99db3d, 0x9c494d333266c144e2554248c506ab40674d21a7b37672ef99db3d4b2786fd81e220c99a93582560eefe01b580af8f4b713b8579c914a5ee8596ad4843a66ce103533c5280032e33c6780002084e6780036d16a0eefe01b, 0xd00d2b0f674d21a7b3166ece58d91877cced9e8514b2c506ab266a4d604835f66ccc8d31c4aa8786fd9e9036b001d81e2562d49204e24a5291083545266cbf95e9b406c0031f3dc5780036d34ac3d98b1b230241af8b5, 0x6dab01b634034ac3d9d34869ecc59bb39636461df33b67a1452cb141aac99a9358120d7d9b3eb664dc4ee1a627361dae08b34205400abfb0cadeec5d7700bd5cb9d56f6175b35786f0079722dba63680e6035000c225c81e, 0x672c6c8c3be676cf52c8906becd81aab6b0c22cf52b858006cd301516b5e0780c9b44e857fd9d02a001662c45a76a161acbbc63c0000035c8b6ed15cf6d0151d483b09cb09d3d4916a0001ca171e0138000a82268f01d800, 0xd03a0dc9578b2d622c72c0d09a16d0d9ab0eb9743ad45e3a26c02ed5c5788a52fd5cd73ccf000bc77096e94a000b6d7bdc2256000d2b0f662c6c8c0906becd8d32d37423245a800272c50288d568069587b3a690d3d98b37, 0xb356996a2f616b5e095dcf5dcb9af95f0294679680150019fe9cda6d03a0dc95a95a74e8cf2b8aef636c3d945c1a1342ac05cba1ed1d9bd12b5176d35b04529632e65ef6f2e7ae456f542b8ac233c0033fda6b52b4e9d539, 0x69ecc59bb39636461df33b67a1452cb141aa241afb366646989cac06d80555f801724686cd1685ec0540005106a7a95c2b6580db00db4034ac3d9d34869ecc59bb39636461df33b67a9658a0d5120d7d9b139b0c22c0ab92, 0x2fe5780031b23069587b3a77c24198a293365fd222169b57e4af19b0002a09512a0000dc9512a00069587b3166ece58d918674ef99db3d680d21a78906be446f9af6bc55655fdef516226f012506a0000db4034ac3d9d348, 0x676cf52cb141aa0d63e92a09688892031bd02142580034ac3d9d331336578ecb6f2ff7ccb584b178249f704b000cfc5e0bc0000e45e0bc000c0c2584b000c44b596b000c6c8c1a561ece9df0906629110b5f92bc87a6d4f4, 0x77cced9e8514b2c506a8906becd9991a609678c42df32bcb2ed0da36b812c001a561ecc59bb396364619d3be676cf5a034869e241afb14272686cd15e0017dd082bfb340044280068069587b3a690d3d98b37672c6c8c3be, 0xb42b2caf00034ac3d98b1b230241afb5c42168ef8acb2bc0000db4034ac3d9d34869ecc59bb39636461df33b67a1452cb141aa241afb36664698f18852bd7c565da1b46d7042800036d00d2b0f674d21a7b3166ece58d918, 0x69ecdd9cbbe676cf428a596283549c95e724686d35875707aac42cd5a77f6d12ed5b8bdd6add2b84bd8af000036d00d2b0f674d21a7b3166ece58d91877cced9e8514b2c506a8906becd9991a600257ac3ab65717395fdf1, 0x69e241afb14272686c69c4000d00d2b0f674d21f591129855cdaaedbb175ee92f5384001a01a561ece9a43eb488dbd55ced36a002fedfe600678002b6571738cd80034cc6c8c33234ac3d988906becd8e2885036d019d348, 0xc7cf608500006da01a561ece9a434f662cdd9cb1b230ef99db3d0a29658a0d5120d7d9b3eb664698259c510a5795f19b33c444a61573846d4e22cbb46d72d45a95a612c001a561ecc59bb396364619d3be676cf5a0348, 0x628354d3332343699c901510a06df595eb3561d5c1eab10b4ed11d25aabdd771e13b66c97b16bbe6214005e3b84b70f08007255eacad8a56cb56e759a57c7480034034ac3d9d34869ec6c8c3be44449018de83771f042885, 0x68069587b3a690d3d98b37672c6c8c3be676cf428a596283544835f66ccc8d308557c78ccd9c438457af7df33a0bdaf0089bc44942580038a678af00034ac3d98b1b230241afb36680ce9a434f66ece5df33b67a1452c939, 0x61ece9a434f662cdd9cb1b230ef99db3d0a29644835f66c12c00815036c506abeb664dc4ee1a6420afefb99b5ec911b7aabaee63829835222530abced06a000d2b0f66257af183510a7641a80015044d250850000542581b, 0x69ecc59bb39636461df33b67a1452cb141aa241afb3666469b3f91ed087a8e203500006cd2b0f662c6c8c0906becd9991a602a12c1a85302a00029acb2bd7cc2980034ac3d98b1b230241afda36b83c2d4853000db5a01a5, 0xa6ab72a10960bda0b496840a612c0034034ac3d9d34869ecc59bb39636461df33b67a1452cb141aa241afb366646989cb5c1165f2e4ab65716482980034ac3d98b1b230241afda36b96a2d4ad30960000ab4034ac3d9d348, 0x66c12c4483502ad019d34869ecdd9cbbe676cf428a596283549c896d24d7045853b3eaeaacd355f6b516cdb71e0000af5f31120001a815036144d2b0f662c6c8c0906becd9a033a690fad991a6222530abacb0966d6fbabf, 0x4b2c506a9ea1e16a6c3acc57d7faf7a8b3a061a3e8f00000547854234cc6c8c33234ac3d988906becd825889680ce9a434f66ece5df33b67a1452cb141aa4e5ae08b0a767d6a2bfa6a3c0001a6636461991a561ecc44835f, 0xbcd7917f17c0003c0d331b230cc8d2b0f662241afb3609622428b40674d21f5da8b52b4ec4380570e0dc3b9fb0e78d2236f5573acb580034cc6c8c33234ac3d988906becd82595e06a06da033a690d3d9bb3977cced9e851, 0x2d600096c172d6000d331b230cc8d2b0f662241afb360962240ab40674d21a7b37672ef99db3d0a29658a0d57d64e47816b6b822dc059f706e1dcfabfab34d57dad92f96fadbba00c43c00033f0c41880003d28c18831000, 0x4b6111c2000db4d3015636461991a561ecc44835f66c12c44b40674d21f58351e0dec2eb660a17ddb89dc0a2862acafb2f9792f306f18c5ad9bb3977cced9ea873c77d99335269ed62c422f570ae5235d13420018816b, 0x34ac3d98b1b230241afb36680ce9a43eb664dc4ee1a60962247837b0bad990c050ab278efbafbbcd790be06f18c5ad611a16b8b16c3d3156cae0e11ea20e8342580034ac3d98b1b230241afae425e1a0e11c2000c40e11c2, 0x664699ae0b516a00025ac06d80d40a9a561ecc58d918120d7d9b340674d21f5b3234d79af217c0de3197c16bbecb092236f55622562b806f6175b34e81e0000d2b0f662c6c8c0906bf67698b5c3855e0448006da0d40a851, 0x77cced9ea593637a17d8350362d6bc380190b22ad548598b6ed00c8000db425ac06d83c17d8350a2c6c8c32634ac3d9d348662d49a034f6b0dc4ee3806ccb22c30c856c732ec5d74003200004b34ac3d98b1b230241afb36, 0x34ac3d98b1b230241afb366e27718a0511aad019d34869ecdd9cbbe676cf52c9b1bd0bec1abebaf0e01bd85d6ccb21bc59ca62b58d08006da12d6036c1e069587b316364604835f66cdc4ee3140a2355a033a690d3d9bb39, 0xd256a2ce8966f6175b32bca854c41c2d6b6a6840036d34ac3d98b1b230241afb366e27718a0511aad019d34869ecdd9cbbe676cf52c8f036212d6036c66469af42fb190685ae5a8b0eb215b586190001b68c8096b01b60f0, 0xbecbed642ffb403200036d190054d2b0f662c6c8c0906becd9b89dc6281446ab40674d21a7b37672ef99db3d4b23c0d8de5096b001ab3234c4e4d0b5c1175e2c91c456cba2ec1a1001616baad6388001a01a561ece9a43eb, 0x690fad5b2b75d561eac91129855d769b50a614c0036d096b01b603502a06da01a561ece9a434f662cdd9cb1b230ef99db3d0a29658a0d5120d7d9b3eb664dc4ee1a61e06c6f28c85fc6845aac6700b2dbd85d6cc578285e2, 0xb52da02a2cc398e16ad01e052b05fc5cf3820780036d16a3202581568069587b3a690d3d98b37672c6c8c3be676cf428a596283544835f66cdc4ee1392f86c6f2ac60a7648458c94643240004b580db00d85168069587b3a, 0x67a321c204b580db01a815036d01a434f0a29658a0d5120d7d9b3eb6646989c88bb0ead8f538773e07af35e45f17d92236f5573ac0f0006da4e4d2b0f662cdd9cb1b230ce9df33b67ad01a434f62822db89dc3637a17dac8, 0xbc81bc632f82d622561089000db46404b580db00a85134ac3d98b1b230241afb36664dc4ee1a616b5e06481eb24adc29de6bc81bc632f82d6709145f65855396a5b7b706380f0001922d4d2b0f662cdd9cb1b230ce9df33b, 0x36214ef2dd6b24bf97688b2bd6a2f12c802a001b681e19012d6001568069587b3a690d3d98b37672c6c8c3be676cf428a596283544835f66ccc9b89dc34c4e4449b10a77a2c92c81176a04480034ac3d98b1b230241afde6, 0x96b001a85134ac3d98b1b230241afb36680ce9a43eb6646986401e02ad72d45876f6175b31ea20e0540036d03c3200a81b68069587b3a690d3d98b37672c6c8c3be676cf428a596283544835f66ccc9b89dc34c4e44497c, 0x68069587b3a690d3d98b37672c6c8c3be676cf52cd8711607829d41112b30a4d702504440f00063e224448006062244480014a520fa1591120015babfb0c14c0034034ac3d9d3487d6dec2eb660a1725c1b8773f39c0f000, 0x652cf02580003c0d41a8002269381a80003c0780001b6820780f000652f400f00067e06c0d80064e06c0d8006565140d80034ac6cd330f230cc4483326becd82881b06a12d6036c02aae0b101ebb175d7a8150004e58a0d5, 0x48090000c93ec324001f12262a3250c900052c048090003202905200029429052000cd06400064ec145a80064e0881100014a0e4a418925a088110006da4504980003c8904480064e144288003e224c2880003c12c25800, 0xbb175d7a95e000cb80580b000c9c0580b0007c40580b0006fcac9590007cdda159000ca5e594500052c558ab0003201d03a0002941d03a00032011823000294118230006fdca8f0000db40f0240480019482404800064b27, 0x384001949bf37e000a446e37e0019393f27e0019593f27e001939b536a000f8a0736a0006405c0b80005285c0b8000c4b4634c0019391722e0019591722e001b696b3420006416b2d600064b272d65ac000a5cdc5ac002b8, 0x3a400193980300001959803000001b980300001b696b654d05b903509606c1105204845cd35f6b92bfd775f2be01d4c31007de7300014b200400000c80ea1d4000a50ea1d4002cb27f5c042acc37e7086c9c50004b4c4c34, 0x3b365abc8df3c21f95f9cc574b52a13a5752709bd1533d76801dadbb5a76400329a207ac003290fc1f8000a52901f83f00003c8b0f080029637c6f8006d8564da93f0ba7155f9cc6de600e94803b2001939d23a4000f8a13, 0x3e4001939ee3dc000f8a033dc000640640c8000528640c80001e83914a718e3000097658f0b416e40d40d8220a4091bd1533d76801dad3b5b6716b1ec000db41a81b28b760ac80bbaea9ec3b6c682dc8258220a40908a0b5, 0x6d85655f9cc6deae8c01d23d86d49f85d9007b00036d2b2db2ec1cc3a4601b783503651405dd754f61c110521e0d05b904b0484505ad96af237d6a5493d8719f64800c87bad02ccbe57c0f91863d8000f99f23e400096c90, 0x3de000ac9b527e17640207000db40f1be37c000641be37c00064b2737c6f8000a537c6f8000c94f28100036c682dc81a84b03608829024300608e6203000c9cc1182000cacc1182000db5b911416a12ecb07e1be7d8005d8, 0xbed724e62b35f756ef32f81da001b68516e44505a809406bc02e93f2b26d41a84b04606c110521e00e9dfa04b0edb1a09be40f280f78873fa748ba20a8177246c8ed6d40ee390ed00062496c4a414000d21742e80000f1ef, 0x6545d1b79e9becbfc7e1b4bf57f1781da1fe730ec80031318ce60006da5ad953416e40d42581b0441481211734c618800757de6d0001463685d00036dbaf762c3b6c0a2dc88a0b5012765612c13d87d9658caab35a876b6f, 0x96224ac8ed3b27b0c01d240e7d95fabaaa880d7820b582bdead0ed0017caf81b4416002fddfa36880c0036d02a17028b722282d40496b3d37d8da2ff3b03f2fd5fc5e07687f9cc3d8001b68150b8db028b722282d40496b, 0xbecbdd7422a2f97969b2c70b24ac003924177c95f9b42d0beeef97c5ccbdac21d9000db476b92cff75eec0150b8db0af0516e44505a8093d95516a2f6b6b51c95abf4164ac0036dbaf762c38150b8db0af0516e44505a809, 0x5bab52db12b000db40a85c6d857828b722282d40484b11361eec5d71dae4895af0406bbac258e5a837cf0db5b667b1034641da000a5a0640c0000f2373d8001b68edbaf762c38150b8db028b722282d40492b3b2b057fd5a, 0x3c885108002269211080067ea750f8001928750e80007a9910e80003c8690d0002268b50d000cfe47aaa685d0e84c0036c5dc4aefb2ffb9f629082cc5bae4908000b656d96ca10000565b79803a44adc92cc40f65c95800, 0x6de600e921340f65912af0b221046ead357f6a6e5d865fe3f0a9a28452000c492d8868a00001e0821040032908210400148082104001806de564e9207b2c02ecba1a5a68750fda83ecafee7a214493a11280067eab112000, 0x30074909a0744b6591603b45aafcfb041b508940001b0441487803a09608d05d034428b4000c94588b00003d4f08b00036d1da7a95b0150b8db0af3416e40d42581b044148120512282d4048892b284101b00bf86d0f4e89, 0x6ceda1141d9000c9c440880000e4f8888110000a58ee1dc001b696b41473088110000db5148ed3d4ad80a85c2bc145b911416a024b584b11280d129e9bec6d17f9d81f97f0ed0ff3988940036d6d8dc88a0b50a256744b6f, 0x8fa940ecd8a45a2e49ea2f28813d1929ea4a8cc000c94ca8c8001f809e13c000c829613c2780014a13c278001b2da23922f000cfc9e93d0000dc9e93d00062496c4745a001a0b7206a12c0d8220a4091059820767646cc72, 0x1dc8cc98173ab28b57dddf2f8b991980006e5ccb980064e4c0980006564c0980006da0557fb723b01448a0b51f8d041a84b036088290246d80242e20b304440445f21dc08c7803a77e28d5e1ea1566f8a29590167c8f79fd, 0x578bfc7e20bbe46095f9b4467556b52f842a4c1051f22023b8f7dde3b2beec522d2d02e5c922f1dc00193a1542a000f8a1542a001b68150a2dc88a0b50121717fdf2368db105abf6820d42581b044148121821f8760f5110, 0x3e854df81f0002940f81f0004a8981bf3b20000d8220a43c0520c01112166892a260a48ec8a4000ca6869d9000cfc600c00000e4600c000052c520a4000db4f50150b8db1a0b7206a12c0d8220a40902891416a024df159, 0x5cc60088145344b98000720f4510a200006c110521e00e8258231484a8a19733b33b55fa2fa0720cf4173000c9cf41e80002a0f89e83d00001ea7645e0019f943286000c492d8782900004b2b282ef92bf148765f79f2, 0xbf83b4770006dadc88a0b52d6144ed0ff3983b40036d2d6ca9a0b7206a12c0d8220a40908b9a6ad8618800a4148001b6b6c2bc05428b722282d40495901612c4485c1daad8f522944a3bafb36f3007480fac1442890b981f, 0x2963c879000652730e6000291198e60002b28548893090a5cc0036c1dd7aaff5f258356ab62f7455552a81735c23b8002ba57754cb98006da145b911416a024523515839fc0185ed05a12eb686d11a26fb5c93b03f178dfa, 0x6a12c0d8220a40908b9a630c4010516b000db5b616b654d05b903509606c1105204845cd30512282d404973bfc291a8ac1cfe00c4b05e40fa4b41596af237f421e1bac7315d5f6b923f1788f27177c21fad92a74c8ec800, 0xae37c8b58a4ad27a112910180220514cb144001b6b6c0a2dc88a0b501256405b2a3b25d1b7df6578bfc7e571be45ac525693d0894880c0110288f94e52544a80033f528894000c93d07a00003d4ae7a00036d2d6ca9a0b72, 0xcfe2595d207d25658f08df3983b80036c682dc81a84b036088290241dc288c0182becaf17fd71be57c33f80312c17b4968259fa12c35c95e22880036d6d8145b911416a025a08350966f8ac80b254670439fd3a57d95e2ff, 0x1208c449596de600e90ee6a3598429102573dd7702822881d66596b534f86f9530c8fb08a000682dc81a84b036088290241262d5c958e5ba13e9b11400029414028000324881100000f544910000564e936f6e424c5a84b, 0xb0d725789d9000054258892bc07c5136c06a08c0d8220a43c01d3bf0a2dc8498b5012452fb2bcae35a73f896254c03495fc10b3dcb18283d0714fb1140003254512a0005780a81b0441487803a682dc81a84b048144498b5, 0xd46cb5795a952aa12e15ec7f6d45a95a67f4002cf5a27da9f5e2bd0b28fe8005a2b26f11f60017d95e571cfe00c2f682d0975ae4af13e4001b63416e40d42581b044148121803057d95e571cfe00c4b05ed25a0967e84, 0x2963786f000cfe25b493416e40d42581b0441481209316a56405d963c237ce62ba2c77a8429103e4b3272a25a7c708a9a10000cfd579f2000db028b721262d4049593b27c9b79d21dc7f503d3859f61d78dd642084f449d9, 0x6da8bd178003128bd178003b8b90e8c5845e001b69c33860033f8030bda0b42686d108409fa2ad137a908000cfe25b49159016214881f25988a4f42259ca8a8001a1654d05b903509606c1105204845cd353e38437914800, 0x5a8e4aa554201ae956f81f000564e91806ded45b909316a02c2884b40ee4a9c2d45a16d50322fb8d6c0f62f0bb04aedb689aa88cd1a2135ec2a6eb5e0ac2ba51b0001922a45480067ea851a0001928cd1980007a9c119800, 0x5b2e956fdedbd8764aa8000962588a08fd24234f091a000c9c4688d0007c44688d000c9c4788f000cac4788f000cfc8d1140007e0aa8a2000db0af0150a2dc8498b501212c4481f144450eca10ae2d44e1abcbed7b51b579, 0xbda8d8ec8002b202ead56c5a17f967ae0b0f54178a3346975854e84420001b65792ab9fdc95715a8af2fb1550015e6cb36c0a2dc8498b501246ab8b512aaaf2b65f63fab52ff54a5c25540036cae2d455e5f65a952aa100d, 0xdb028b721262d40484b2b39fdc953823d5c5a89c35797d9b79803a4b52daa0645f71ad81ec420766ab5665904acb994ab78ba0958007259fe9c11e6a2db2b8abcbecb51b90511262d4049c3b6a81917dc60967b1081d9, 0x94207c00015342ca9a0b7206a12c0d8220a40908b9a61262d4780ab28a224288b11bf284592506d53885980064f0705900067e2c4588000722c4588001662c858da51620006406c0d80005286c0d8000acb6f300749039d9, 0x617b42682256000af015342ca9a0b7206a12c0d8220a40908b9a61e00e8498b515608c448516d807c511552564fc2e9d9becaf17f8fcae200c4b05e229a4b41684bad7247906c7162ce1fbf1304191b55a0a773bd69a50, 0x9588ec001898b68dc001a1654d05b903509606c1105204845cd30f82fa1c1fb236000320380700002943807000052c7c0f8000b316ed36420000aa9f62aa000fb2c933d788fb000bcb782f42fe5a3788aa8003484d09a000, 0x3f0538a700067eaa5228001929012000007a9fd20000bcf7a17cae65896291e8006a2766fb1a1654d05b903509606c1105204845cd3159017552ae542596becaaa10ab55b2ff1862001d51b237bcabf97cde2b44729b421f, 0xb44539232079407f84d22c4a026e648b1138000c492d88226c0014b1342680003d0722684d0001382684ddd51340000a83509608c0d8220a43c01d3bf2b202c44ae6480915115d8b15390a72464a128124000192a1523000, 0xae2d449a1c3476271d4ac4bd75696909c0000540f95eba4766fb5ca09622428b721262d404d886820d40d8220a4090515f7256516b89343868ed61a3d6a26082e93f2b26d4118f0074efcd0b2a22e69a9f248ac359163d87, 0x90074ae52e6bb0539284a02a4001939522a4001959522a400194d0c490002b0ac75917a11d80028c6acd580064e590b2000656590b200002ad05b903509606c110520482880f95eba56202889316a024a28893b37dee512b, 0x72407cac80b2a54d919ba04682a51dd9ab44b54e400002adc9a083509606c1105204828b3fd713865149a5382c8d44af5d2b103c02889316a024df1590162259521a5a76986fc4b3226ad1da4048a88a56ce4390920a922b, 0x360882902422e6982889316a024ac8a21399fdc953823d5c5a8964386722aa55cd08b22c25d66de8d4c01d25a85cd031552948bec3da6b616f0a70f21bab4d7409b1380000ab416e40d42581b044148120a21399fda8d38, 0xc9c610c2000cac610c20000f4a326f494002daa06739191d0249000565b79803a520124000cfe47a9c159aa9573422c8b08555b79803a45cd158006e424c5a8511bab4ce11c800007caf5d2b10054d0b2a682dc81a84b, 0x3125209612c00044c5412d072cf8965645889061a46c1ac4b00015eba56200a81b044148783416e40d4258240a224c5a80937c2259567f7254e2b8b512c870ce45a645237cf084f8960a0c89ab456922e524949430a48828, 0x4606c110521e00e9df9a1654d05b902422e698a280b0a2b0d1e92c390b11149c2457688589fe55a91a671fe0007cd15a2b0004b64322b000685953416e40d42581b0441481211734d5847c17d3907200012d3130e8e4000, 0x3fc07caf5d2b1005428b721262d40484b1127aae55873b237cf0b9246ab51035b38c87b12080013807caf5d202a145b909316a02425889050766e512b6a27faaa542596842ff0a43fc00095b513b37d82e93f2b26d41a84b, 0x2268e11c000652939270002911a52700000647b42e8772457ae90152b2dbcc01d25ecb53449682e6afca519b5cd76126800d0892f3f91e496000ec92bbef552a12bf5965a17d97c492b75772ccaf492c005febbe6d124800, 0x1262d40481f2bd7484e1fe0b890525d88096224acb9249b7decd2bf4a29286120c1ee5a2f55eb5a2954003271ee3dc0032b1ee3dc00327418830001f1418830003721262d42884bb6a819272383d971d2880003c8e11c000, 0x16a14425841b5037cf09cc0820000f95eba56200a83509608c0d8220a43c01d3bf0a2dc8498b50122244e1fe0b890525a5527e76561df757e0046512c4ad7aaf5a035a2b36c3d3156cb790689c0003252c25600005428b72, 0xb50b4c9600002a12c448516e424c5a80903e57ac409c0835e6e903504606c110521e00e9df8ab682090a2959016170512bfbee66db79803a4b5077587bb175ea120454ebda96a24416bc1019733ed776f42e8194001b9093, 0xb2fa110e91e41a0019f9fe3fc000649fe3fc0008983d1507f8ff0004f08f1534e93fc000961801dc7f4fe800af2b52a154a01ae49a8ba55c96b57b1593a4601b79feacc7f570de03ec7f4001737527dacbde85cc7f8005a9, 0x16a0242588903f622e909caf2328961fdbef7296cd44a64bed63de841a07c0020dcfe4ad06800258d05b903509606c110520494c8a99e11262d46fd790a2024df1590175c5a8d4a387541250c241912dd02343227f854c7e, 0xba40d41181b0441487803a77edc8498b515614404afabef739b79803b23b974828ae3762eb94d40929cfe800348534a6800cfe4ac65000ba562028b721262d404d793fb7dee52d9a888357d2fbbd02700015e02a145b9093, 0x7424c5a8ab0a202411959016d46a5550466e811a4f21527f92a684aa97608f2cb420942f04a7148538ff00002a12c4495e03eb004e5d20a2dc8498b5012600ec8ee05047b422e62a4bdec5152000054258892bc07d6009c, 0x29b29d27a04b6c8cd1a4e30500000a84b1125780fac0139748653513fc836fb9d92a54e2b0ac83fb7a0a90005b2b62dadc6b8eb910680002ad05b903509606c110520485780fac0ba55104489ca64b20fede82a57dcc10f0, 0x12e48de84f5a837d145a0af25905e80067e2704e0000722f44e0002bc07d605d202a0d425823036088290f0074efdb909316a2ac2880928a5640588913854ae536f300764773920515c5a8ad446a4d0e1a0645f71ad81ec, 0xba56200a8516e424c5a8090962245e9d9af24b16a0df3c36b6d61ec3751905e80003e0a0f18152b202d602be33775c1a84b04606c110521e00e9dfdd840857ae936f6e424c5a8ab68251553d2d448270c0024144172c4051, 0x77edc8498b5156144049452b202c44b412bc07d60588ba40a15f1e3336dbcc00eebb175d022a7a5a271120bd0765348f24dd0807c001806e424c5a95901612c0d9d925837cf09eb43ede91414d0000a00fac057c66cf195e, 0x7d8578003416e40d42581b0441481209316a684278df29a548af00031317ca90006da72ca68002b2dbcc01d29063b80032717a2f4001f141e2f4003270500a00032b0500a0000372ea0a00001506a12c1181b0441487803a, 0x6a12cdf48310e7bcce4a099b495b39910fb1443e800682dc81a84b036088290240ba2310eda945054c3f053396000ac80b2ea29d1699b000cfd53175000685953416e40d42581b0441481211734d668a215eb4e54c320de, 0x77e14450087bec2840014b14221c0001503e0a0ac8bd7063b8653721262d40d8220a43c055b4106a12c120510126f844ca7906b00ce087becaf17fd710b8288af19b3972803eb7a0fa001b909316a06c110521e02ae53b41, 0x16a3c05580937c8a23fca1434b4cc8c4b28870cfe800682dc81a84b0360882902428a4dc9b5a526e000d213626c0000d822342ca9a0b7206a12c2902422e698a285116256405a1f6f48a0f780006a12c1181b0441487803a, 0xa43c01d3bf342ca9a0b7204845cd3145112144589ef23da1342ae5d0e4dd141fd465698a268e6ba7f9769f626e000fb5e0bcf7a168afebc47d80068bd1a7f8001ef036088d0b2a682dc81a84b0a40908b9a628a14458893, 0xa2025a083537c8350eccd9ce6d4c883b08312d079c3ae2834002b757f73d078006e424c5a8df6820d42581b0441481222827e54c20da057ed469f20d000685b92d329a548fe80019407dc18152b22f41403509608c0d822, 0xa0cdb832b22f50692c3fb698da85d99a834003721262d4288dd3fa7f4000282b22f5c18ee194dc8498b51be7f50691e435a1176ae53ec834002134347f90d000289a390d000096785b909316a37c1419b194e0cac8bd, 0x481744621d2594f8151537e4834000c93960d01a00039672c0018925ac1ce580002aca83e97403e0a0ac8bd7063b8653721262d40d8220a43c055b4106a12c12051012224cd93741b62292ac0becaf2b885c144578e5937, 0x1424dd23034becb00f1a54b115c5a89c341b6616994d1ba8c81a000313159190002b28351912c36a4fe3fa0d00006c110521e00e9a0b7206a12c1209316a08cdf0df3c312e779912a71fd19000036088290f0682dc81a84b, 0xa224c5a8096543b81a07d3057defaac0578bfc7e5710b82890595e21eb317758a068002f55e936843c003270fa1f40032b21e1f40001503e0a0ac8bd7063b86503509608c0d8220a43c01d3bf0a2dc8498b50126844487d, 0x21c000d210e21c0005412724e0001b92724e0001a07db1007dc18152b22f4141372bcb44f4df15da8d4005ebbe6bb4af0002b3686cd05d36a4fe3f937000b01b607d0003280fb8302a5645e828682dc81a84b03608829024]
private def c_0_5 : List Nat := [0x3202684d0000e47a8f500062496c4936e000a31b730e001939672ce001959872ce0001a84b04606c110521e00e9dfb721262d455851600b36ad2c2a6259d6f2d79488f04c09800062496c44478000d21672ce001b690e, 0x55a329c18bd050145b909316a026f8aedd1355101a135eeb94bd5e81317f0c3da10ba6d49fc7f30e001a0b7206a12c0d8220a4090b38f037608c1d3bf1262d45585165437cf0ac99504a85198736efbc7a84d8a3320e6987, 0x1262d455b4128a56405aada5a29cbad881940a0120510121705123524e61cda1bb482932aa2035ee260c3800036bb52624d49800194d1649a0019faa34980000f24c482002f9dfc5da6ec00127bf04381a81b28b7e4ac80b, 0x4824dd26127130002fc5712a0d46fc8516e424c5a809aa8956f55fb5ee2604c000bf17e4522d15a44de9b2555ab70c06a550014dac52d74aa000d21502a00001a5f902a0d425823036088290f0074efefc24603ee0c3eb72, 0x19407dc181506a12c1181b0441487803a77edc8498b5156144049452b202da0df9bf091956d2d30f5c5a89501317ccaf2edd1355109ae55ee8f4e409800029cac80b2ea0d40d945bf37e1568ca7062f41404b130bb6f8ad1, 0x720f44f89f000c9c430860000e4f888610c00194a554aa000a44794aa000653832b22f4142ed5e5a26b321356e1042e9b527f1fcc3800be66ed79181000cfca09410000dca09410007e0c09500007e0949290000d03ed88, 0xb9c6055bdf9be95992a1109ee95c000c93026040003d508604000340fb6206501f706054ac8bd682dc81a84b036088290240a224c5a80911226094950bef738a098130e679209014aa934df88613eade6824c5495984c000, 0x16a06c110521e02ac4c38394e328258894ae9615f235bf26052b8000966792083504606c110521e00e9dfd716a359ab61106013def72534b00000ab721262d43edf333c40428809096225209bf03e06c110521e00e811df7, 0x681f6538ca06a12c1183a77ed0412051012226f999e4824052b9860ea962b89c389c76af72461417e5fb833140001b69da3b40000ab416e40d42581b044148120511262d40485c1446d12c0000681f6f981f02a0a1b9093, 0x30227f44df942695019a0d41a001a8b721262d4d08514af7ed800ff3b48dced0006a2ca9a0b7206a12c0d8220a40908b89316a08d68a412024b2272d03954e29f4b26d095c0001f02a0a1b909316a06c110521e02ac4c383, 0xbf28d4c0a3500007c502ed02a0a1b909316a06c110521e02ac4c3830681f653af2b9c8352c2be3d37e4c0a0d00007c502ed02a0a1b909316a06c110521e02ac4c3830681f653d881945645e85101212c44d716a270ced15e, 0x376b7d68575b467f4500006da6cc4c00019407dc1815050dc8498b5036088290f01560d03e89894e28176a0d3777eab330046aaf8f1df03020d00001f140bb46520dacc054143721262d40d8220a43c0558987060d03eca7, 0x36088290241441701a2b803e3c02889316a024448874a8af8f19811417cccf5f44824057a1bf61cadc438003023281a84b04606c110521e00e9df8516e424c5a8095db55101e894260055bd86b9ebd5d42b9b96bd1d2898, 0x36088290241262d46f98759b63ca98647d861c0003457161c3e81f706054ac8bd050578502d13d37c5768a0000566d1d9b0ba6d49fc7f1400000a83509608c0d8220a43c01d3bf10f7e6fc24610e0003e815682dc81a84b, 0x342ca9a0b7204845cd309316a2ac288c11474bc5180042c329c195917adc8498b509661ccf241202954434d049955101ae55eec02f1987000e0cac8bd050bb501e895de84cc3da30ba6d49fc7f30e00176a03682dc81a84b, 0x5da59eaa203d12b957ba1347a28df784da5e6cce347f36a35e5017a2546dc2680009635c7abec6d47a46b8006527a4f48002911ccf480029635c6b800036de89fb671826cc00329a223040003509608c0d8220a43c01d3bf, 0x1be784e33ec9fe1906b80014049e418a3000c9c500a00007c4541ed1400004387d02ad05b903509606c110520482882e0345703280fb832b22f4140231e00e9df89316a2ac2880928a02c44df9bf161d568a042c61ef99bb, 0x33cadd20901a06954c38f5376134003293766ec001488f06ec000a847261c000a36e424c5a9872822706b93f6cf68cf492c1be35c000d79401746b8002b26cc6b85d36b1fcc3800036088290f0074dc8498b509608ed192c, 0x49430a408a3000685953416e40d42581b0441481211734c54c6f0647d821c00015682dc81a84b036088290241441706501f7065645e8281e00e82889316a0241187d10e1355f1e314635dc911ed09a1572e87d12bb4b45f3, 0x1ae3d43f5351181ec51c7fa84561728d67dc61cb684d000294b696d000ca4c3987000522361870000e46b0d6000c9c3d87b0000e4f887b0f6000ac85d27e6d63f8f5000329c195917a0a1c911e147a12a3ae51ae000aca0c, 0x2950ae3ae55c88f6e0ac930e000653832b22f4140a3a94052a15775ca5b6d19f65dab86b316d0003b96cdf72da0001a2b819407dc18152b22f4143416e40d42581b044148120511262d4048890b8288268ee3c761c43853, 0x468b8c54d5a3da0006512c3ecbb6b35eb3b4768000ca5cabeeae1870000a0ac8bd7063d4653516e424c5a84bb464b06f9e1896536bad9e30e02972d545da842f9dfe5a20280012c19402976d5474a8f5722c9b82028000ca, 0xb365b50d14d5a6375191870003288f6845cae49769f6295699732d3b2a5b4000ca6a2e0cac8bd050dc8498b50a212c7a96d0143bafb9873b56090322fb5f6f00a1ec3dabb50814abfcbf9715e2014000ac80baa97add2a33, 0x7c0a8516e424c5a8092b202c258890360a05eb831940d15c04dae2d44e1b5e568029c911e147a1342ae5d0e61c776895db7cca519e4829157ba22be8768f900a000ca68a9da0000a0ac8bd706e4851b721262d4d0851, 0x6de9a0c089fbf20cdf91291dc7a64e9ab2cc0001b9661dc000d0b2a682dc81a84b0360882902422e698a285117411df8847000320238470002e85ddd4174001b909316a6842894d5a63751904d000c9c1a034000cacbc034, 0x13461c4038f1c10fcc01271dc7a63f1ab3560001c8e01c000193880100000f88391002000043d8c847cc380015047c8f80006e47c8f8002cc5e0b30006e424c5a81b044148780ab68329e969412f00000d8220a43c025b2a, 0xc9cf69ed0007c5049ed000d440a542b5b711d2ae43b40000501f02a0d425823036088290f0074efcd0b2a682dc81211734c144498b50126f844e7f7256129c5716a270c8eb88b100d026da62a6378321e189664423966, 0xb147b4000150f62300d822342ca9a0b7206a12c2902422e698a28511620280f89316a024ac80b1135c5a891da7d4d8ed0de466e811a2d5999689061ed100819270ee2a28504a9ed0007e0a89510007cd032060004b646a06, 0xb31658a4bfc8c80000a02a0d425823036088290f0074efd2824fbaa84c0008c12da486f0df9de826515272828340003d4a4824001ab02a685953416e40d42581b0441481211734c24c5a9ed12da486f0dfa7d6215dab9, 0x6df5c693aba41a234e400067ea45068001be4b0f68003562300a81b044685953416e40d42585204845cd31450a22c4050f007424c5a8ab01208c449ed6d0836b8b51386476c404d1bf6a109ce22688caaa2c35897a0e41c8, 0xca44508a000c9c4508a0000e4f883d1142280033f16c2d80003916c2d8000c93960c01800014a0bc178003560280a9a1654d05b903509606c1105204845cd309316a3c055851012514448b11187209fb673db622d191d, 0x6026d0eb6843e84ed601400617b41686d11a256622e10c27c4e4ce9d149cda92742c104b9ababe80c00043f30049ca09e99d0b2cc0df445c000ac80b43eda10e9871002d9c78e011539a1f9b5426600f4a130002a117213, 0x540d8220a43c02883509608c1d3bf1346ac053721262d4558092b202c44b41060fc43236a0553bd285d540893c4dd71a7687d04ad394549ca0a0900006c110521e01441a84b0460e9df89a6e424c5a8ab2b202da082f, 0xd2425ab8b5123b6209605d27e0c1f89da42626e9f1c2a6c810211344668d2ead174a00c0000c8084108001ab03e0540d8220a43c01d3416e40d4258240a224c5a8090462250493f6ce54ce62149de8769f351576aead2209, 0x25b229170003131790480064e7fcff8003e27fcff80028c6c0d8000036088290f0074d05b90350960901193f6ce54ce65934288767789b0000540d8220a43c02883509608c1d3bf1346ac053721262d4049452b202c44a09, 0x11c238001131505204708e00025b4901b0441487805106a12c1183a77e269951b02b27310a08f3feaead1a0943b69114abb4120011534106adc8259be2b202cd0c7a3dc64504a1f9c4895170a42617f9048003e68b917000, 0x1e00e9dfb416e40902889316a024449593900c01a388ba95c50200312c17b49682d0da234489b41276565df333c904809bf42823cffa3206000193a32464000f8a434640004b692096825b41e1b1568d5daba11c82400329, 0x23a76ac41c36a2174ec830342ca88b9a61e00e82889316a024118893c312c238649df4f9098bb1365e2fca542cc001b909316a06c110521e02acac80b6826051252d1360002396608e000d580a03e0541a84b04606c11052, 0x4122e8c3880114228001784d1276911024120000ab416e40d42581b0441481201f0680c0d59a165445cd30f0074144498b501208c44cefa7c84c5d8f22f161d2a1c8000055a0b7206a12c0d8220a40900f80aae2e201a1ab, 0x28a56405889ae2d448eb883b40d0453683854d89a2d5466e811a5f99c65452a4a7114000b3015682dc81a84b0360882902403e02ab8b880686ac8e9da386d44ac9b50ba0c0d0b2a22e6982889316a024a288989611ce4042, 0x39823820b68577622c52b9268000d580a02a145b909316a024258893b22280185e175a0b43688d12b2ef999e482404df88a000564b188f3fe8c85d00002a6acec83001407db909316a06c110521e02ada083509609028809, 0x711620ed034258786258470c80aa9f21f4268245d847000145b909316a024ac80b09600c4b05ed25a0b43688d124d15d16311e7fed1a2a3c25990ea1f8f5388f722545c290985fe268002d21c2576598000516e424c5a809, 0x29a4b0a9d3e43b3bc4536f30129c4500006a12c1181b0441487803a77edc8498b515767929ca724e5046088a0000c0d580a03e054d0b2a682dc81a84b0360882902422e698780511262d40495901622445134ae2d44e191d, 0x1e00e9a0b7206a12c120511262d40482311211c9fb673982284b2ba2c7a48a9cef43b6929f2bb08e000d58476ce0549fb7a0600280f81b0441487803a6e424c5a8ab6820d4258240a202411889ae2d44e191d71112ec4034, 0x46f7cce513400056405a337408d2730bb00011cd580a02a685953416e40d42581b0441481211734c24c5a80312c17b496821bc37f43532b3f6234411dd12228ec8ba5966e6b508a00168d5d2d9a6a228001ab02a06c11052, 0x1acb406d0bbbe66fccf2413760c0000a844c6fc001d9036088ac80b09684165d6cbe77d2ff2a44828591224d2cc001b909316a7b5a888c036088d0b2a6820d42585204845cd31450a22c411d3e6d12c85dba5aa8365082cb, 0x7e40c000694b58228000c80e41c8000a50e41c80014b1fa11c001ab01407c0a9a1654d05b903509606c1105204845cd30511262d4049451120c0238b111822ab8b51386475c45883b40d0f69d927e8249a166aa959961ba5, 0x34c144498b5012514ac80b112ae08e962bab726b8af56de7655d5d111d50510a24162231b44e81ac00005015342ca9a0b7206a12c0d8220a40908b9a63560c2e55f7570476e4d712a011c39096d25a4c452d8a6454c6f064, 0xd0d5e3441bad125ceacaeaaad510be2e01b4b6434d61bfc3f560accb403f4001f81fa3f4000c82964c47e8001901a43480014a1a43480064e3686d0006565c06d0000601f56000a02a685953416e40d42581b04414812117, 0x1e02acac80ba7d4d8a98de4668d1035292624d09a00064e4d09a0003e2a6c9a00064e4c4988003e22a0f1131000764ac9d2300dbeeb1a1654d05b903509606c1105204845cd30511262d40480312c1795d693d041069a88a, 0x342ca9a0b7204845cd309316a2aca2959017745022a7268875b421f9414945d9531be135d2d48aa171ece55c5943a57d90c2180000f10c2180019490c218000a58e91d2000d0b2a682dc81a84b0360882902422e698498b5, 0x2b202d10a245ab4d90eb6843f3a086000682dc81a84b03608829024bac0d02889316a024ac80bbab726c3b6f300748ec8fdae2d44ed1c3578b5086221448b569b21d6d087e740fd000d46c383509608c0d8220a43c01d3bf, 0x5797d9b79803a47656a10c268e811a0e0262d9db42061c0000d0b2a682dc81a84b0360882902422e698a28512c42c4f7b7a30e3807000065343cb1000342ca9a0b7206a12c0d8220a40908b9a6aa171cb78691d2fcc9a000, 0xdb4ec162000dc84984b6ce785b50b2164002f35e45f04d00000306a12c1181b0441487803a77e514ac80b6de600e92bad125ceacaeaaac5f178d61bfd7f4f422510a4a9584e525400028b721262d4049590175c5a89da, 0x2a738a9d88c43a414a90b2000db48290500069082905000054258890140c16007d1acd05b90350360882902403f7581a1a165445cd30fd1e41b070159016894f4096d242c87803a04659a778b30c8fc4598001180a9f8966, 0xbcf7a0590b32a6378323f11640029dd3e58c2cc000151acd05b903509606c1105204807c055d6068224182c00fa3f4361a165445cd30f21c025b490b20a224c5a8030bda0b436882557d87e1625feaf0ac80b3d089459b7a, 0xcff612b8b516de600e91c36bce22c704db4c2ccfb2f65d5570180002e6bcab30b30000c03eac001407c0a9a1654d05b903509606c1105204845cd30891ad7581a0fd1e41b07000312c17b49682d0da20955f65784d1752e9, 0x38607ec62b7b099fcacaea164bd8598d60fa381790fd42a4c2440b2001596fe2cd1fa002f9d6a59a380003271ac3580032b2f6358003271662cc001f14222cc0055bbccb145900001407c0a8516e424c5a8092b20c03e8b2, 0x6e40d42581b044148120a20b807c2889316a02444e7f72563443da7b19694a68df3c2ade259c31647d8b42f21fa2c8000156820d5b904b37c2242889316a0240d8220a4090180a20b8028f558d10f696d394d3c237e2598c, 0x2e000165af24077f1669700003f45900a0607aaea815682dc81a84b036088290241441702889316a024ac80bbacbd58718142c89095593b2a21cb30002b202d0eb6843f3a0950000140c0f51e3b923f40000a0607a80ab41, 0x30e0000a8516e424c5a80903e0c02e34106a12c0d8220a4090510b256e22420970a62028f55d5342ca88b9a6ab35a961aea2f89256faf0b7d6d0348e92de3acbd80019052c758eb000294758eb0005c2acac35d579af22c5, 0x12b2d01dfc5df6216007db92764bd80006007d5b8b20147aaea815682dc81a84b036088290241441702889316a024449590821749f9b52e14c4bdacb5e461cc65474189286147e2e000161aeabb2630005fcbf4bbed6ade, 0x3d57540ab416e40d42581b044148120a20b86859511734c144498b501280efe2efb115e1602deb92b52d65c30d23a4b78eb318000acb6f300748b99870002c8050303d57540ab416e40d42581b044148120a20b8144498b5, 0x3f45900a0607a80f815342ca9a0b7206a12c0d8220a40908b9a656e5c0bdd59ad4ba8dc9d95ed4d4be2d46ad6b06d0691d2630b80003f0630c600019052cdb18c0000c00fab71fa0557917b7454d4c398c2f600005030, 0x2f60d0f55d50463c01d3bf28a56405d41b14765022a70fa5e0d5800342ca9a0b7206a12c0d8220a40908b9a628a5640585142c89095541a6c1749f9b55aa70915dad162b92675c301a5eea117b000c9cbd97b0007c4fe17b, 0x687aaea8231e00e9df93f3b21f4bc2079402184d22d2f00001a84b04606c110521e00e9df9452b202d022a72f05e0001272824a8db00002a145b909316a0240534106a12c0d8220a4090180a21643f40f96656e5c16111d, 0x1262d455851012564058892f66ad0ea1f2f010499d8851eb0292dd14085e00033f2664cc003292664cc001131504cc9980002a2c87e9ab36c87428b721262d40480a6820d42581b0441481203014407cb32b72e0b088e97b, 0xa4024120f003e028180a21643f4b32b72e0b088e9786de6043edf9b10950208012f67142f689d05a2343009000004e2d542f6000051662e04756103003eadc7e8b23d57540ab416e40d42581b044148120a20463c01d3bf, 0x6e40d42581b0441481211734c2880aa3200207c18554a841f40f800420b2eb807d000c9c180300007c4541de060000009c52f7a242f688d05a180f8002963500a80056e2eab980a000055b9035036d042585111224c110b5, 0xbaa1f6aa2cbbe77d169300b155a95a8020005640584b12c68912e923c221e715a043e1f40001b0441487803a09608eb9896345a48f08979debaaab2f259f7cccf01f0000240f80200625b490975d45f2b080200068595341, 0x1621b7dd22b21749f9b5005758140bd7071fc010002b26d49f85d682dc81a84b036088290240120d00500217ae0e3f8020001740d8220a43c0c0b6fbf2950d0b2a682dc81a84b04845cd300900407c2e0a202aaf95b001, 0x3da4b10eb6843e7a45012743c1f6eb03403e1b4448649de1705101556e1f801000291020448001901b4368006e424cac82817ae0ccd81f0fb39c0d07d00072c0d01a00044c0d01a0007cc3e87d0004b64707d000c9e1181f, 0xbf2685953416e40d42581b0441481211734c24c5a809ba56200167fae61705101557c13ee75a056ead8438d7b1a008005886df7480d8220a43c0c0df90669504f9a1654d05b90350960908b9a607424c5a8232b202c015a4, 0x2911dc3e8002b20a05e8f50da0000d8220a43c0c0b6fbf29504f9a1654d05b90350960908b9a61262d428809cfee4a9d11eae69a02e0a202aaf827da4b40590439bdb4da106e97f4503b8bd4940680000f24703e000c0b6f, 0xae6af83ea1d6d087c3f5d3b9ee0c36ab73d3500f688300056405a2c2ea0ee7387e00027cc0b6f2b202c0dd8ab488b0ba83b0ba6d43687d0fc20ca0ccd3de1f40032710620c000393e220c418006534503f0006521f43e800, 0x13ed05b90350480244480a165a246a0030bda234168601400004d73aa8288008d4000b2d665f4164001b909316a06c110521e02ada08c13d27b68c54041aadeb98890000d0c0b6fbf212c0101f13edc8498b52b202c048ca, 0x22e698498b515614404a1d0156249f8b2d1217ab9d68aa81705101557cb0d6217f92480ef42d21febf2fa5f093059cbd20a0140000185ed11a0b4305e0005640583443eda10e883bac605b7df90960080f81b04414878254, 0xbac06c110521e09501a84b0460e9df9a1654d05b902422e698498b5156514ac80b0135cc2e0a202aaf95b5a0baa21d53a04aee9a96d491a994a48108900020c1a002036088290f0302dbefca5413e685953416e40d425824, 0xd15a30052cc1657d10a9112600d0479ff8fa028005405a74f3470340004aec55a45ea2e965dd5ade6797980a000605b7df913edc8498b50960240101f06820c055a40ba4fc448ba0bda2565df4ade678429014aa0080058a, 0x2b202d0eb6843e20ee9af50fd75eea2b6106002fc809ae6af8d0b2a682dc81a84b0360882902422e6980a8a20b83c12a023074efc41d681a880d5baef6003b6e5898106001665f4be0bb5795d4b9ebd4418002b24ac2f689, 0x13f7e40100acff4eab985c1440555f04fb156817a887b4c7f44c5cdb96add5b0d7baa00800002036088290f0302dbefca5413e5640480aae620ec55a45ea4fcda88956d7503e8a024e81805000bab75dc186d11200004d73, 0x16a17027b9200456405a16448b56bd07d5ea20eea22c2eb3ac4c0000139feb9ab6bab75c6bab71060000f07d0fa00089a3f0fa002c557a5aa0280003509608c0d8220a43c01d3bf342ca9a0b7204845cd309316a025b7981, 0xa74d05b903509606c110520495cc511a165445cd30151262d42e04f23c0087803a04762afc87d5eaaf841dd4459a1342d03d0e28093e892e6bbafa07d0019fc04d3a682dc81a84b03608829024ae6288d0b2a22e6980a893, 0x13f7d2fcaed57d74a8181f1ae0010b2249d627c002d45ec61ca50980019fc04d3a682dc81a84b03608829024ae6288d0b2a22e6980a89316a1702791e724262c507d5eab5041dd4d09a157b2e6d0fa24c394a0fa0033f809, 0x31b1f48200064e4748e8006565808e80028c9887f80065c3f87f0000410a47f0002963f87e800ad080d668f500044d0d8dd0001f6eb67f23da1342e87d12026b9b9200406c110521e00e8258232b202c1da2c2eab9977098, 0x16a6f46f9e189621dc90231e00e9df8ab37c565b62be1fb3fe5d1e9054671f60fe9a06607fdee59a9808cd6f9344747f00028c6a08e8001fe474b00ff000565952155b841128960000c9c8210400051995904208000821a8, 0x1262d42e04f01408c7803a77e35c41a0428a56405aa70fa0090b2245aa26c4fd365fe0ec6e81a56a6f4a2087afe3f96a5c71d21a4b798c03400004e7fa755cc2e3416e40d42581b044148120a2342ca88b9a602a3d4a6893, 0xd08bb95f2e6be16804c2d0be80680001acfe0269d3416e40d42581b044148125731446859511734c054498b50b813c43da057d7e4c3abfade6796889b000e4b3f809a74d05b903509606c110520495cc511a165445cd3015, 0x57cb42f807d000685953416e40d42581b0441481211734c0273fd3aae6170510150343d6d35a510e0680001a0139feb9b92a74d05b903509606c11052048288d0b2a22e6980a89316a1702780a1aead83e91e1366f6d4d87, 0x5903f8001590168910b3721262d42581b4824052aa4d10c27e670d7000cfd4d09f000068ec85c682dc81a84b0360882902414421f49096342ca88b9a60135a2aa203586c003eaf7bd178d6819a2fa3e0383ee136002fcdf4, 0x6a12c0d8220a40905105c03400804887b504fcec89b5963f85909c14049d038d900056405df43e42140da4d282271142551b2270002cb3b25640581b42c8907f0853e49347f000596764ac9b50bb7f86bd58be6bf6f1a49, 0x202001a0b7206a12c0d8220a4090498b50a36a6cf0041be784e11e957b4c56b8e1aff60c808da1c2000c492d87c4040001a00406c110521e00e825823bf2afad058643ada0db4ff1408780fa07b4762420ab71fe001a0b72, 0xa4090510d91fe8580100b4484a8d98e136a174d0b2a22e6987803a1262d4119450a20267fce857c2c6fc1c2576af698ad7afe406191191d0202a60e10007cc8c9190004b645919000d05b903509606c11052048368065c7, 0x34008ac80b1260247fa164484a8d98e10d2da8f09191c200193c11232003490960d2b56a654201ab9034800b8603406800342ca9a0b7206a12c0d8220a40908b9a6aff604808691d2fb434800034565a0b7206a12c0d822, 0x1b0b90741f6bd1708809875c2598cd0f82cc0009698988c598002d55a960cb200042c56405a242547640d8220a43c01d04b046718e14ff576afe9a9445a8bdaa11600015004b944000365a0b7206a12c0d8220a40905105c, 0x5101a2f6a844ac2f689d15a30b8000b40afe9aad45b35ec6c167000766d43721262d4ac80b0968591212a0087b4f09602c85995d2bba82010001a1654d05b903509606c1105204845cd309316a146a65425ee0357b158, 0x5a8bd8d15421c200004d4057e14ec359656d762ebaf51b2001a0b7206a12c0d8220a40905105c034008048d91c2764021672e0b529ad790a6010001d9b505c15d2bfa99509c9d9c01abd96b5e8b3eb24fb55830eb7901970, 0x3487db421d0137e55f0a0b135015bdcf0fd75aea2f51400004e0e103426c590a0000171a0b7206a12c0d8220a4090510e110e068015a927e7644dacb13828093a071380000201a0123fcec8d9258b4ed02bfa6a51020d41, 0x3c2580b32ba57750450000008d05b903509606c110520482882e01a28a564058091c221c4e21d6d087d698a03b35015f8ffb2d65093ab63d773cbaaa7ba82700001e47c49c0020f56e1faeb5d45ea3fc00004138b4cac80b, 0x6a12c120a20b8008955a938c21c0203a1262d411809a81504f69e15767a460cff1ea2184fabebf0db15e8e042a446688c10000680109c42c56405a24254d05b903509606c110520482882e09316a024ecda92c821c6c9ed, 0x5640589c4488580d0a0366008953416e40d42581b044148120a20b86859511734c24c5ad89b5221c60ab7b0d5d95f5f86d968cf69e13d238a190da018406e32d71820000d01b04414878159016271122161406cda0b72, 0x42710b15901689095004682dc81a84b036088290241441707803a0460247aacb1fc1a4f0ce89fe27d5f24d6d97c520df3008001b9093096da8f09191b40006089c682dc81a84b036088290241441700d00201226c7f09b, 0x6820d42581b044148120a20084646085d0044a87803a16a2ac11ce80841a67fabe6d928ac40d7ad155101ac35ee5e977de8112bac2f8e000800193c161c00005285f0be001b615936a17565df1be635c6b8000343042e8a0, 0x11e23965a3bab25f1640690002a062842000068011a1654d05b903509606c1105204845cd31452b202c288090b82884e2164484a8501b31821744d8691b53a0020b1576708020006e424cac80b1388910b01a1406cc0485c, 0x22e6986f04211e4501ba2810c81c468860005640581b11c23499a062622340032711c238001f118e2380003729e0dc0012b0bda244b692006685953416e40d42581b0441481211734c56405a16448aec9553e1bc54ce1042, 0x80d0040135cc3492b0bda244b692682dc81a84b036088290242b202ca988610e8a408040454234ecacbbe810000159b48600e92ba11a234001cb080100000a502004000096d24d05b903509606c1105204854cd0b2a, 0x52c4a04000006801159012012b992b0bda274568c0d210166086068ae8479633ff7d10a9112611f4020003b22c84300000406802009ae61a44b692036088290f007412c119590161029f53d344894f41e111b3bc2e840, 0x3007495d1ef0f7504431a20f600194d0910c00098b676d08183d80025617b44e8ad1856405a1d6d087c434e29920d04a07b5747a41a0001508704a00007233c4680067e1e03c0000722b43c00064e1a4348003e20e43c069, 0xa40908b9a61e056405809004068020150815cc4b12b0bc1a43c08dd25a241a216448aec9553e1bc54c1bd4157423cf4a2b26200800096d2400c5d2cb477564be2c806e000ac8340f6174daa329920dcf783400006cacda4, 0x17aef52f311a0000d15087e1ec0014b1980dc00009342ca9a0b7206a12c0d8220a40908b9a602b5cf3f896d25a4c958021157256c01a2a01ca993f20c80d00014b1a2068005f7beabfc02000342ca9a0b7206a12c0d822, 0x9606c1105204845cd3015ae61e034e7f2563c020002008514289590ba4fcdaa329921085883429c0dc3ddf65ff7284689459626c4e0002b202ccf5febd6214881f29ca26c00573cfe4ac01af3ab15ad75af1bcb75173894, 0xae79fc9892b004010500ad304fc8395c906f0fe390b9140001a0b7206a12c0d8220a40911081dbeefc8c10ad000d041ab720966f8f4a2103b68df9191252feefc10e140000e581d03a0008981d03a000049a1654d05b9035, 0xd241a49580300401028d36a7c378321534564c45001a1422fee4df606e3417fad7a9b50ee50e25f249e37d5a7402b458807140000ac80b10a440f94ed16200089a3015a000049a1654d05b903509606c1105204845cd3015, 0xd296e17e2fabcc2e400573cfe25b4969300753ea32d85f96e34a0b90015cf3f92b2b202ee4df65ff728468b11297f8429103e5394590002b2854889308fa2c400009342ca9a0b7206a12c0d8220a40908b9a602b5cf3f896, 0x342ca9a0b7206a12c0d8220a40908b9a602b5cf3f896d25a4c3c0692563c020002008280d10b2034540390b917e2296c5321bc190a9bf2140002b9e7f25600ee50941362c6ed2eb5f57985f800ae79fc4b692d2600c5cada, 0x2577d97fdca11a25058accbfc21800009342ca9a0b7206a12c0d8220a40908b9a602b5cf3f896d241e03492b1e0100010041262d4ac8a008423c475403c237c4303429c0dc3ddf65ff7284689413e26d0a9119961ec00009, 0xd25a4c4e07b43a87e8c0df03422ae48345b054e9901a000024d0b2a682dc81a84b0360882902422e6980ad73cfe25b4909316a3c0558780802703da1d2b202d0fd181beda2710420d20081ba1910c0690f472034002b9e7f, 0x4094b434800342ca9a0b7206a12c0d8220a40908b9a6012af8a807208f5cf3f896257a4b4988a5b14c86f0642a6fc81a000004010d0b2a682dc81a84b0360882902422e698498b51e02acac80b01205420573cfe25895878, 0x48cab6b985c14421c3482817ae0c3d86d7254ead28a31ea5b4348007065645e8281955cc3d853a6a51051ae5a841ec005a32bcb46f519e5da1ec0003509608c0d8220a43c01d3bf6e424c5a8ab28a56405b41bb175d53af5, 0x57afe03dcd0314674430b15b8476a75525c82387409b0f6000c4c5c136001b69ce11c002f8df35e62180032e0f61ec000208541ec0001a0040101a84b04606c110521e00e9dfb416e4090a29590160241a5c9b0f7d8652ff]
private def c_0_6 : List Nat := [0x340080203509608c0d8220a43c01d3bf6e424c5a8ab654d041211737c514ac80b34214404e7f7254eac211eae7a102e0a257cad827df6b34bfd232ad3c237c43da5b265347a83b4585d5734b85dd3f696cebab40a8cb81d, 0x654d05b903509606c1105204845cd3544a64b1c6f0642a7796ed09fbecbe6f0de85f6b2043589140d5859000598b2d6e2ddb06280001a1654d05b903509606c1105204845cd31500e411df909f0000117f8b9bec27000069, 0x22e69ab9896d243783215313e3169aad918a0004a57312da480195910d68da55e55f3785660c111e58cff8b118a002a0841344304003416e40d42581b044148121530135ccac88f2c67fc438b10217f9150bf001728021a1, 0x12c4ae99692d277296c694b70bad7d5e6172000010690f6026b980325625b4909cb942505901a008685953416e40d42581b0441481211734c3783215313f7d8468bf18ab2eb799e13e000d0b2a682dc81a84b03608829024, 0x36088290f01575bc8893095431c005caa5b29c9e8c50005645fdf1be621ae55d2b100a05ead126e2fc0001b0441487803a09608d65da1b1368cf08875db72aea1275eb3f6c9a1d17e0003d86900401004abe1735cc4f803, 0xba4e0c660006e424c5a81b044148780ab6820d4258242b22fef5dea11b72ac452d18ab449e98226f7485e8bf000dc8498b5036088290f0156d041a84b0482fd5f98218a31d7999e5975009653510eb66bb0bf000dc8498b5, 0x32364d0ea1f2553380e9dd19e730871fb15a3406884416e4ec7581d0003202204400143a701e51a2000d213e1a00000e9a1654d05b903509606c1105204845cd33f51c5190569014782b40032e19e33c0002085833c005ca, 0xb95752f25e65ce1100001b044148780690120080201a0f6171a0b7206a12c120a257cadafb2ff17e0bd280510460e9df89a342ca88b9a61262d4df1452b202c6612711a219658b1b43626d19ed3c221dc19b0aed7525c2f5, 0x59626856800ade6784d000bd401d6c69410c0003d8690340080201b044148783416e40d425824012170512be56d7d97f8bf4a00755f9820021116cd7610fa484b554a8431d6e19e5e772ac424b258074002bfa6b51d25afb, 0x44d100c7000564b19ff1622c4000422342fc000b7260445b909316a06c110521e02ada0835096090ac80bab14be552eb3e4608a85e5bc37e17c8ba000dc8498b5036088290f015656405b4133d7f8881f2a5e2dc000ba, 0x3a0000103509608c0d8220a43c01d3bf28a564058b9bec9195681a0340003d869034008023721262d425959012076b980312c4af496931397284a0b213f4f4f08df10c2b45ba152602e85f8b11827309503018e8b96901a, 0x25772401df6342ca88b9a61262d428ad903a3f09a2fba8e0c2eb38b1e41b174bf5b7e198b78e97e6074000c80cc1980057311f9fc4b692d264ac0189410c2c4cf5e0ab0bac18000ae79fc95dc9b94250468ad16f4d4478b1, 0x60002b9e7f12da4801df906a12c1181b0441487803a77edc8498b5156514ac80b682076a2532a9ebed63de5bd0bf955030ab158c47963a3c8943c5505c77c85201d00032540030000d05b903509606c1105204860ab9e7f, 0xcc0015fd475f61109a0440017d8d0b2a682dc81a84b0360882902422e69ab9e7f00625895e92b92076fbdc8268e2c7906c5d37957c5580614f6d02d15a57c80e800342ca9a0b7206a12c0d8220a40908b9a61bc190a9bf1, 0xba28b0655f6bf224c5a8f0156145c953a23d666d2883d086095f8f55eab98b42ee18abeef90fcbbe5ac34800bed7e5a0b7206a12c0d8220a4090498b5b0d5d95fad9a8ebec220030434eac204fb4b6287aae65dd77ef91b4, 0x4845cd315901623519ba04693a44a00019052c4688d000c9c4688d000cac7288d000afea3d35042bed2593410c000ac80b43ada10f87e0f6000010090340742e3416e40d42581b044148120a2342ca88b9a602a1995b5c9, 0x360882902422e6983ddcf10cb66d90bb11a270001a1654d05b903509606c1105204845cd30090040680e815144172fb5f92b202c332b6b937446503b4585d43487bb402196c894afe1a4001a1654d05b903509606c11052, 0xa40908b9a62b202c0481d0b82880a86910f66ad1587d24875b421f56c2584e5c8ba97595faf513f6c96c844042074001a1654d05b903509606c1105204845cd30bba842341089f00056405a1f6d0874d0b2a682dc81a84b, 0x4ac81c31863000b3101d686002b4005be5885f043000342ca9a0b7206a12c0d8220a40908b9a602a2882e002bec06afcabf10c086e484456c1100010f416b3052000348508348000057d80d5f9342ca9a0b7206a12c0d822, 0x654d05b904b0441481211734c0242e0a202a2915f8445b22197d86312c4af495c910ead833063001564048ad0c65a2a12cb332510960630000681a84b04606c110521e00e9dfb416e4090acb2a01280c6a554ad03b5d299d, 0x11f4ef472fb3fd5596616bbe41300053dae62c44b88f11e002b9803a7ab4c4b955a77a38589fe162000d0b2a682dc81a84b0360882902422e6986f0642a6fc859000190130260000057d81a81b28a0743485117c06afc9a1, 0x365140e8690a22f80d1a1654d05b904b0441481211734c02431d7300625895e92b92132fbdc8268e2c7906c5d28b4185e5a7abe169d58a8c710a02e80c6002b9896d244ac2f5f606a06ca28690a22fafc8220982ca9ead3, 0x53f4211c3a0a376b45baf5b542dc000c94e22dc00002bec0d40d94503a1a4288be0357e5b909316a02431da2163682bfad908960e9e93f1be8a031800342ca9a0b7206a12c0d8220a40908b9a61bc54d140b100000afb035, 0x960882902422e698ac80b0124fdb38b70b82880a86657e1106cab61835042088db92374141753d60a00015956e0a05eb831461b69a8280000d425823036088290f0074efdb909316a2acac80b6835ce9f532256689129e8, 0xbe05ac038000057d81a81b28a1445f0690347bcd0b2a682dc8258220a40908b9a61262d404d8ab442c41422811837e9e85c144054330da56c1fae4828000068015f606a06ca285117c1a6d10b1b41628f7df9342ca9a0b72, 0x127bc3182843ada05d8070b82880a84114821d5fe9213e258038006d08740d5f9004685953416e40d42581b0441481211734c0242e0a202a198522b657f7244f8ca082002fb0350365143485117d5cc2600325601d665f2, 0x120745f06900f9fe9d584b355ccf08df0b82880a84f10f62914066b4a0ed1617526c20ca69fd5eb2bcb102894e01c0036d0500a0001a42160a000002bec0d40d94503a1a4288be0357e4d0b2a682dc8258220a40908b9a6, 0x88272ea5d613eb657adb20820000d5f965401cba002142685a0b7206a12c0d8220a40908b9a60139fe9d59aae67f42e0a202b6944381d00000afb01a342ca9a0b7206a12c0d8220a40908b9a61262d4780ab28a56405851, 0x7163c81806c082001b909316a686ea5d6098bd42786309e000c4c620c6001b69d409e000a58f30980000e802bec06afc9a1654d05b903509606c1105204845cd31590160242e0a202a21ed1587d24875b421f148ad84b2bf, 0x1e00e82582343ab3277df2344bc6b6069000685953416e40d42581b0441481211734c3c9c5df9b148b566182be57c1788630000740d5f965401cba002142685a0b7206a12c0d8220a40908b9a6012106b9896257a4ae484f, 0x820740d5f965401cba0021437d81a84b04606c110521e00e9dfb721262d4559452b202da080912c4ac2f692b9213d5b53da64784fed3b4a7a38ff0630d34fad01a244aad56ccefaea17534d83544b928d80700006c11052, 0x328acd8ab408b043d77b52b682e93f36a22436d4c5eb6d46120c4951f80e800034008d0b2a682dc81a84b0360882902422e698ac80b0137e40e84100f5cc2e0a202a1995b5c9ba21ec1da2c2eb680222d91295fc03800, 0xa40908b9a601232ab985c1440555f01db0d73c4387bb5210577203ad0c000e800be06d1685fe0820000100701232ab9abebee685953416e40d42581b0441481211734c0545105c034ad80e8ad0f77c2ec2f2368adc4d01d, 0x3a01c0d002342ca9a0b7206a12c0d8220a40908b9a61e00e8498b504651428809ba975ae42f51e2af8a807208e0d2c55733de8b493a1d6d0258684e7d24940594efa7a8786fc720820000381a342ca9a0b7206a12c0d822, 0x36088290f0074efcd0b2a682dc81211734c24c5a8ab7163c8362e906179447cff4fabe0222549313bc21042000c9c22044000cacbf04400001cd0b2a682dc81a84b0360882902422e698a807208e0d1c58f20d8fd41a000, 0x1262d40d8220a43c055ada4d5532dac9518411c0000312da4c452daa8cbf17c5e5088001b421d0041041a5f5bee07403809ae600c4b05ed25a4c2108a5b55197e2f8bca108000020697d404d730077dc9a00709607c1a823, 0x682dc81a84b0360882902422e6980a8a20b856405a1f6d0874038020697dc0f8511262d6fa8fc2c4068118f0074efc5594501221e7fa540882b6f81b4bfcbcaec2f554e812929fd08f6ced62e118492abdc955ac07c00372, 0xae65442e01510e074005a9aeeb6aa32fc5f1796f3ac3084000010410697dc0381a342ca9a0b7206a12c0d8220a40908b9a60121082e0a202aad80fe92aee2596d0ada6951af82fc5946d2f081f0000742084256d754d0b2a, 0x10e7f6d3002000068d0b2a682dc81a84b0360882902422e6980484106807ed001d56ce2c7906cae60c04b69203a0000d04106807ed00516e424c5a802beb7dc7e01d00e6859534106a12c0d8220a40908b9a6012108220b1, 0x3a07c0d00062007c0f80025b07c0f8006060740e80014a1cc0e8003f060c0d0006da7700a80063e7d403800012ca9b9035036d042585134224c110b50a40908b9a60040680381dcff4eab985c1440555f5f7beb664b10fc, 0x662c6c8c0906bee6dca12c66ece6b98a2680ce9a434f628ef803b3d4b2e4ad12beb404d40d5f703a504774914d0929c781f0582d1f801a000c469401f000d00d2b0f674d21a7ba403e0cc0e80034ac3d98b1b230241af81a, 0x34ac3d9d3be6e205404841084040208006112d02100065c10420800041094208006da4201a0003f05a41980068069587b3a690d3e4881f05a0c00031003e07c0012d83607c0003942e3ec0e800cfe0269d5a65a6008d2b0f, 0x22688c238006113cc22000623490208007244080131b23069587b3a77c485988906bee799bb390139feb98a26e2054c753a680d21a7beb494e3c16805068fe45a0413830a2620440936d41680060612022000cfe0098d918, 0x230241afb9b7284b18a5731aacdd9c8a2680ce9a434f77c01d9ea59724c99a93586e20546e2be008b540501da6d604c757f26b1e8c803073c0cc90902a8cb14168419a61105a08108efcaa1848068fe40e80014a19c24000, 0x68069587b3a690d3d98b1b230ef803b3d4b34e9c90906bedc40ab791b969896394736b4c0d01db3561d6a80a56d4dac098eafe4d63d030320e789082db6334c2204c1023763a00a00006b3f809a756996980234ac3d98b1b, 0x1bedc40ab79091718c739d37413c2400062d01427800606c402404800069096ab10900018183306600052865066000fc1650600016e2123ec0b40055e592b16f281d0015a168acdbf6068000026280273fd731aacdd9c8a2, 0x674d21a7b31636461df00767a9659bb3914422ed281a03a0b42455256cadeec5d7b6abd42e000004e4b3f809a740289cb14ae6355a01a561ece9a434f662c6c8c3be00ecf52cb3767228845da503407416859120d7c18033, 0x5ae0740000234ac3d98b146364619d3be00ecf5a034869edc40ab376724e404e7f7254eab9a591443540508bb4a0680e82d0915482e586aecaf95f98ebf37e2e3dc65ae028000027259fc04d3a0144e58a5731aad00d2b0f, 0xca0000134034ac3d9d3487d6c6c8c3be66e0401fce20c6001b69d50bc0018405c0b80019705c0b80018fb160b81700030160668c2e000aa4adeec5d7b6abd42400001371ee32e4aa4076c32b656f6cc0e80057cafefcdf8, 0x374e7587b31120d7dcf3141aad019d34869eef803b3d4b2029933526b0fac2e37956f762ebd7972e179bdb660ba18df6c0c0cb1c02a57f5c819abd86796e414348ec0ce0010b8ce0d2000a44600ce001809960cc0018f9e6, 0xcb1c02a57f5c819abdd4e0d8baadd5e60de31a09821000c6c8c32634ac3d9d348662d49a034f6b0dc6ec5d772e1795acb71d8414360006061a4348002907d21b0690000098d91803a0259bb39144695b881531d5d95b048, 0x31d5d95b04873c6e833d350d2dedb305d042042710781a8b2c4d56f5c40740000a0cf4d42e8026cc086a3b1b23007404b37672288d2b7102a63abb2b60906e9ceb0f662241afb9e628355a033a690d3ddf00767a965bcc0c, 0xf21b0000a502c058001a561ecc58d918120d7c1080c7346e8338690007e03386700052c33867000c0cca86700171ee32e40420000500234ac3d98b146364619d3be00ecf5a034869efac4835f6e20559bb390129645101d, 0xa6400c4b692d261a6a32c90dba52dc01d0000240ed730054f69900a12da4834d5228ed00d2b0f674d21f59a72c6cc58d918120d7c18033628ef803b3d69ede53910d018112698160d903c369b80da0019f87f0da000a5b1f, 0x370b246f9fa680d21f596e69e01d9ea59aa97956e06f5fc082e00e75bb13eff18f5a21b6634d553048c1c020000c7d0286d000c0c10020000c48100200000821802000000c4b692d26b274a5b80d200005002012076b9d3d, 0x674ef803b3d3ee029a034869efac480dc0134d2a3069ae75312c8d53f534c221930200809637b6cc1741c06d0000096482042579ef42fe0400000131b23069587b3a77cc500480a0d35cc6ab31120d7c1833767228819c0b, 0x6ae1e40049424824a720730000743680234ac3d98b146364619d3be00ecf4fb80a680d21a7beb120d7d9bb39013a4abb896ae6964512b6b0caf96cda16f6d982e838a857100092f0d018c07072000008d2b0f662c518d918, 0x6720427183f1a8b704d56f5a35003c85d0f6000013140135cc6ab37672289a01a561ece9a434f662c6c8c3be00ecf52c80a7d6241afd42b880049786801c0401f87341d2443c8602701800031f0c0180003080f21e40031f, 0x77c01d9e809ae696405337672352a02dc1355bd6887f0000099bb3914469587b31628c6c8c33a77c01d9eb40690d3c6e1932125dc3f0000047e9a01a561ece9a43eb2dcc5004d731aad3d98b1b230ef803b3d4b202848337, 0x141743f80268069587b3a690d3c153140135cc6ab3767228998b1b230ef803b3d4b2241af830816082af55842483816ad19a806afd8835bd79ef4575588ba0b9083000c7d01083000009a01a561ece9a434f662c518d918, 0x1aacdd9c8a268069587b3a690d3d98b1b230ef803b3d4b2074053eb120d7c04cd23701f01c37b6f436648da32d4db07e88710e0018188710e000a41f488421c00009ae60740505d0fe20c6cd89b46addb658657c20c0001d, 0x294370200001c80e86d00469587b31628c6c8c33a77c01d9e9f764cd21a934069ed604835f66ece404d734b22886a8603f41ec3f08310e0c01047a92357aac1b825e0b56896c9dc06afdd310e8c002398503400001314, 0xd296e2e22e425e1a034d3d4b22886aab636364af32eb0340000180a12da4f4a5b8256228011a561ecc58d918120d7c198300d207ef32d35d363eeb2f50401b83a069000c403a0740004b6100740007e0bc86e000c0c10020, 0x1869587b316364604835f7346e833872000008d2b0f662c518d918674ef803b3d680d21a7b37672288bb86d0000740500234ac3d98b146364619d3be00ecf5a034869e241afb7102acdd9c8090da1c80d00312c4af4988a, 0x12074011a561ecc58a31b230ce9df00767a7dc0d10d0181b69e80a120d7dbcb3700625b490df0660c03954659379562d3b04f34c361df0891940b9b881e09c0032f02e05c0000268069587b3a690d3dbc84004e40c13800, 0x354cabb2b601361c962be08010000534b3eb682000003407405002628c6c8c1a561ece9df007680d21f5b796f6d982ec70070152e18d804e0000e80234ac3d98b146364619d3be00ecf4049f70344340606d04f5cc0d000, 0x66ece451340690d3d9880767a964050906f20243953473a1d1b3c701181f269072000294658740000080d5320da2058d91834ac3d9d3be0cac506ab376722880e807662241afb791be0cc180678e0e74dc5c58161ec39000, 0x674d21a7b31628c6c8c3be00ecf52c80a120d7dbc8090ca204138400e41f06f8300cf1c21939d6d01f82254128e09c002170723483f0000355da99009a803655bd890f80000101aa641b440b1b23069587b3a77c1958a0d5, 0x42e208390006021a43480022679c348000354cabb2b6aee0098a0d566ece45134034ac3d9d34869ecc58d91877c01d9ea59014dc40a809afe219699b1af7701622caabd518348680800000d5320da0099bb39144d00d2b0f, 0x41003487208c1180000a004d00d2b0f674d21a7b31628c6c8c3be00ecf40d5324b2cdd9c8a2120d7ebb2b604f5dc184910ba0cc6f8d503afadbc8090cf0ca3804637102c080449c61a01f878b861fc230006021c839000, 0x5cc52990d5672289a01a561ece9a434f662c6c8c3be00ecf52cb7102a0243e05d08c041cc9a2727508fcac30c0001844f008c000a302e05c0000d532aecad80500904f5dc235340f817443860b584ac1380004e06a9906d, 0x66ece45134034ac3d9d34869ecc58d91877c01d9ea5903a0284835f6f209d2502eb87715720d80a8da03004013219c27c70d244b02182b0ca25a065420c60041380028c0ac158000140680e82749570c6c368b8ab9001337, 0x4e100fd340674d21f596e4954cabb2b66283559bb39144d3ddf00767a964053266a4d61b8b799cc4e1bdb7c8f44b23807f1ceadebfdd8baeb4c21b970bd5ee5b8340c000180992086002e1dc525e1000000262806a990d5, 0xba230960330601ec3fc0b56e6e2ec5d78e0e5c2f0e7afeb4c21d7b96e0d01a000004c500d5321aacdd9c8a268069587b3a690d3d98b1b230ef803b3d4b2028303666ce4b23d1b80c00000e80234ac3d98b1b230241af81a, 0x690d3ddf00767a964053790120d04b12bd25a4c198301be229cf4d3088204081a28e0d6db4034000074011a561ecc58d918120d7c0d0270807e925532aecad98a0d566ece45100a64cce9a4352680d3dac3be00edc5bc860, 0x4333e4530278a00d00036d35e09c00692d260740000a004d00d2b0f674d21f5b316364604835f03a068138400681f1bdb660ba0e00d00003a008d2b0f662c6c8c0906be068138403f492a9957656cc506ab37672289a033a, 0x4c6c8c1a561ece9df371020865f603774f142d905e08000004d3400469587b316364604835f73c4e40d340674d21a7b1477c01d9e80a25f7134a01d12d5cd2cb376722886a88baef718fd24a2783727337c6f43e823190, 0x494c99a93586e20540c3974336c83038d8c80ddfd072a869711d4f10c0001b69c00e4001844b30c00000131b230c98d2b0f674d2198b52680d3dac3eb66e1027183f7d80dc21818244fc42000034adc5d3c50b6417821800, 0x278372d70343544d446029a80101bd060087438260a7bac1000000234ac3c04d34662c6c8c0906be4bc0539eb89a500e896ae64e40d340674d21a7b1477c01d9ea5966ece4510d51175dd5b5ae0695f01488c1b86aae31fa, 0xc0fc439049050001818720e4000a41f48801c80004c14f758300006234a8218000134d0011a561ecc58d918120d7c97b9e272069a033a690d3d8a3be00ecf4055c4d280744b5734b2cdd9c8a21aa22ebe57756d718fd24a, 0x69ecc58d918120d7c17b837e365837049000d00d2b0f674d21a7b1b2302983004e0860a00031b230c98d2b0f674d2198b52680d3dac02896e060913977e229830043030001a01a561ece9a43eb636461b8b370bc09c14043, 0x272069a033a690d3d8a3be00ecf4055c4d280744b5734b22886a88baf95dd5b5c63f49289e3eb3544d44602995d13dbd0e703175014049086e7c9e872080000fd24a68069587b3a690fac2186207610c0034034ac3d9d348, 0x674ef803b3d680d21a7beb120d7d9bb392724bdcf13cb8971b4a24a3f40744b5734b22886a88baeead8204e6068119bdb7c6f57510ccf914ce0ecb0720dc0d00000266ece46e0402120269a1a561ecc58d918120d7c97b9e, 0xc4000a58600c0001818600c0000528600c0000350ea7e61800001a014008d2b0f662c518d918674ef803b3d680d21a7b376720242006dd255cc4b05e0007e020040000c7c850400000269a01a014008d2b0f662c518d918, 0xdae0c1780a6f41882ece608c1a432810b8e0e00bd4201c1880001a004cdd9c8dc20c029bd009ba832ab9834a6869587b316364604835f674d21b8815629502c4d9657e1bae586098a64ed72d611d7dc312440c4001844bb, 0x922124460620000089c81a68069587b3a690d3d2833767202465573144cc58a31b230ef803b3d1aa22e48935b50124148490000089c81a68069587b3a690d3d28337672026ea0caae628998b14636461df00767a35445834, 0x690d3c17a500680698d91877ccc58a05c66ece46e009194e0eb986d0d4124833fa8a01e015a1908c0ac001488ba1e00000a004d002a37c118106730690d40000134034ac3d9d34869e9401a00a66ece404dd41955cc51062, 0x1181067303815971013800034008d2b0f662c518d918674ef803b3d680d21a78dc092998d51357f56a0148490000d00d002636460d2b0f674ef998b376723700484609286648c5020c124001f82381240000268069587b3a, 0x144d00d2b0f674d21a7b31628c6c8c3be00ecf52c8340bc02823491020865bd4f90d2196e383802f5080702b0000d004d340140098d91864c69587b3a690cc5a934069ed604835f4a00bc31027057758370600421242a37c, 0x3f5042a101007e83839817000c6c8c1a561ece9df1ba0cb13c24800004695878290bc06805331628c6c8c33a77c01d9eb7102acdd9c8dc326198431b14bb250ad041b806e9cebf0082001622c6bca1040000266ece404d73, 0x26b6a6d40411b86a824cc56f408414d407d6062ea0548201a2e204373e4f439018000009a01a561ece9a43eb636461df3370200fe718540000099bb390135cc5134034ac3d9d34869ecc58a31b230ef803b3d4b2029f5817, 0x77c01d9eb40690d3d9bb391b9a484b5734b22886a82b3544d6a05a9b500a420849043315bd01789e061c681700002804d340681783500268069587b3a690d3d98b14636461df00767ba484b5734b2cdd9c8a21aa09c1581a, 0x7e00a41000034ac3d98b1b230241af8200dcfcc0c0000680680500234ac3d98b146364619d3be00ecf5a034869e241afb3767209c0ba662a60ae4e92b0dd7580b800068178350270134d00d00a00469587b31628c6c8c33a, 0x1c436a10212dc05c0031681209c0001a004cdd9c8dc0404189c9a561ecc58a31b230ce9df00767ad01a434f1160289a88cb536a0148417f20800001a014008d2b0f662c518d918674ef803b3d680d21a78749224d4465a8, 0x2ede423010433031c282f04e7dc8682105c001a01a561ece9a434f66e0b81602c0000d004d34014008d2b0f662c518d918674ef803b3d680d21a7beb66ece5bc85e02e1145c018bac32ab9a591443541002b08c0bc08027, 0x170062eb0caae6964510d51160b8d51351196a2cb02970efe6379ad086126d75b24000b8000a8226d8c248006da6b021800004c500483434ac3d9d53408ac6c8c0b8031758655731aacdd9c8a2680d21a7b3177c01d9ea59, 0x672289a01a561ece9a434f662c6c8c3be00ecf52cb7102a37034865b8f314fd19372621ae01b10ae000528570a80000b8340134d00d00a00469587b31628c6c8c33a77c01d9eb26690d49a034f6b0dc40ab376723709c845, 0x818e14178273ee4341082e0000089c81a68069587b3a690d3d98b14636461df00767a024655734b2cdd9c8a21aa22c1a018014370d51351196a6d4596052e1df84048dede82a057818150000026280240569212d5cc6ab37, 0xecf5a034869edc40ab3767205c1602e132e3dc68213ef6aed90caae75092c8a21aab9ae05be36205c0002e02e0d004d3400469587b31628c6c8c33a77c01d9eb40690d3d9bb396f2062eb0caae6964510d50a811808219, 0xa680680500234ac3d98b146364619d3be00ecf46e02c7da040231aa26a232d4464052fe4d6849b640400031b230132eb04e34ac3d98b14674ef803b3d71a2e0dd028b64084fb8280000269a00234ac3d98b146364619d3be, 0x4f55cc4b6924cce30a9c7f0200001a009a680680500234ac3d98b146364619d3be00ecf5a034869ecdd9c8dc27205c5304c06f7586504eae6964510d51160a00802b12a6a89a88c040dead4da873a11420cc50200001a009, 0xaacb3d6809a02e0000d00958f795645e8ac6bf81000000469587b31628c6c8c33a77c01d9e81a680d21a780a12da493300928e58c230170000680500234ac3d98b146364619d3be00ecf5a034869ecdd9c809020ad9c5971, 0x5b57dec4020050adc14b0eb64b916adc30200018a31b23069587b3a77c01dbcb375ea3d2ea0270761623a40c0ca0a4005d8baebd4140000134d00500266ece46a54059626ab7ae20400000d00a0135cc01896d2405ea0020, 0x67ad01a434f4cc241afb7973c6e9ce867020d99b554081e51cb190d0ca1e63406c02e0000d00a00469587b31628c6c8c33a77c01d9eb40690d3db881566ece49c809a680d0080174b22886a88bd255dec3896374e74c72be, 0xb70b1da55602f9584080f93441f913c6b00600005009ae625b4900234ac3d98b146364619d3be00ecf5a034869ecdd9c81a02f53cb790d4e41000b8000340099bb39014026b9896d2454d8a38c34ac3d98b1b230ce9df007, 0xb02da1c9810b804b0d8b7b0bb6f8319f701c03800002272069a01a561ece9a434f662c518d91877c01d9e8034b2cdd9c8a21aa22c053666d16a40b800004c518d91834ac3d9d3be00ede40d00a0135cc01896d25a4c0be94, 0x4371ea30205d76fd61ac8aa85f16ede1bbebcce828b9aa038005d6b6a41c100000140089c81a68069587b3a690d3d98b14636461df00767a00d2cb376722886a88bd24259f58906bedc40a809b89532a10215c84bc34001, 0x628c6c8c3be00ecf52cb376722886a88bb0eaf9b8815aee639875b2008b56e2dc35c80ac0000e0060089c81a68069587b3a690d3d98b14636461df00767a9659bb3914435445d7756c02b490967d624004810258dec2e838, 0x69ecc58a31b230ef803b3d4b2cdd9c8a21aa22ec3abe6e2056bb98e0140409605d7d6dec15829b620a17add4076e0dcfce7052000d2b0f662c6c8c0906bee78dd39d5b57381402905200001139034d00d2b0f674d21a7b31, 0x1164b02ebeb6f6dc40ad77b0e0a55b828056b690c5d205200001337672288d2b7102a4e40d34061ece9a434f662c518d91877c01d9ea591aa22ebb98e0140409605d7d6dec04dc50900e0158000044e40d34034ac3d9d348, 0x144354458170204b02ebeb6f6dc40a80e31da484b0906bede404d5ea8c005cf1ba73a0a431ab67db0301b8658e809c0c82b0002940c81900002808002272069a01a561ece9a434f662c518d91877c01d9ea5966ece4510d5, 0x67a00d2cb376722886a88b0204b1bd85d070026a902956c082a337102a038c769212d552f2acb58ab9d7f14ab5d615642f8b7c8616ead70fa0b80000a0044e40d34034ac3d9d34869ecc58a31b230ef803b3d0069659bb39, 0xc6b8ab783400179ef42fe05e00001139034d00d2b0f674d21a7b31628c6c8c3be00ecf401a5966ece4510d511605c0812c014026a302e58779ef42fe05c0000101768069587b3a690fac05139034d3d98b14636461df007, 0x7db0301b8658e809c0c80100005c0700205ce74d2b0f662c6c8c0906bee7805139034d019d34869ec51df00767a00d2cb376722886a88b0204b02ebeb6f6dc40a98ed242580482f586b22aa5e52f96f9658c60deb7609de1, 0x6364604835f24a3e40b80e73c6e9cebf401c00005002272069a01a561ece9a434f662c518d91877c01d9e8034b2cdd9c8a21aa22c0b810258175f5b7b6e20540718ed242584835f6f20241739e374e741a55e0020a431ab6, 0x1aa22f4909602e0409602b003532a100e5860bc0080005602801139034d00d2b0f674d21a7b31628c6c8c3be00ecf401a5966ece4510d511605c0812c0bafadbd80907000407552052ad9758200020000102b0e269587b31, 0x59357aac02d5a24c80800001269587b316364604835f73c6e9ce86701c000008af014000008020074e7490090000048a803000007478020000240100a034cdcd2939680c6d8a33961e46198b3a690ef9a780767a00d2c8a2, 0x250614138290002941b027000b3d63d5604000001003014004049a561ecc58d918120d7c0754ba8a0874a2c903a041610170335440d3a15a369563acfbbc038000012655b96e81a000690aa019000c0c2d01700000800d3a, 0x5192d02e0000080180a002024071a561ecc58a31b230ce9df00767ad01a434f120d7d9bb39a9751410e94494074085a758405c0ca662a75440d2cf04057248829bf86203b2e330a0ac0001a68069587b3a690d3d6e961, 0x980601b0000020080180aa8ae758d91837469587b31120d7dcf5575c55758a33a77c01d9eb26690d49a034f6b0cdd9cb7972401806814d255dad5ae44cce30a9acf0cf6c9d2dfc09c0ed610473331d01706508d03db5034]
private def c_0_7 : List Nat := [0x6becdd9cd390cf69d3315359f042fe0375ba616b61432b80e24883b06e0001ea6b07600188d210700005286106e00000802abba64d2b0f662c6c8c0906bf56017836a754e43383600000d0931b23007561b0baf2b96eb698, 0x61ecc58d918120d7c7c9250e2fd01b0000040040500334ac3d98b1b230241afb3aabb55ea2e995c4e78dd39d0680d961017032e21f68b006e07585e96d2e0d000001004e64d2b0f662c518d918674ef803b3d680d21a7890, 0x1000000ac766ece4a99a561ecc58a31b230ce9df00767ad01a434f4cd5d1678202b80f4042bf010000d2b0f662c518d918674ef803b3d680d21a7a720192441e80001469587b316364604835f03205df68cd0300e0001a5, 0x1ec2745e04809000188d2e090000d217608a0018186b0820016e2cb5db5e41e800002842b703800000c0500103ac2cd2b0f662c6c8c0906bee78dd39dd2419c1a2c202e065c4399d2c0e2c9588578b696ddf80117c8992dd, 0x90070190498d41382a079010001808540a80010b87a0a80005285b09c000fc15b092000fc1260640001b34034ac3d9d34869ecc59bbf40920c80e04e038001844f609c0019781c03800181849092000a41f488a12400340, 0x67ad01a434f66ece486a72080070000030020080503434ac3d98b1b230241afb9e374e741b314674ef803b3d64cd21a934069ed61f5e920ce022b9856abd560ccae205c0e0cf0475b8444a61571400f6ea5d6082114300ef, 0x662c518d918674ef803b3d680d21a78906becdd9cb7973c6e9ce80823d4e433d3ab4eb080b81971054d63c107dba102f8b08262480e54407a5707b09d08002000311a3e100003168140f4001a561ecc58a31b230ce9df007, 0x6869587b31628c6c8c33a77c01d9eb40690d3c4835f66ece404533043a512501d020b080b8197115441eda74cc54c0d2cf04057248829bf86203b2e330a0200000223da1342e877420b50d68907a000008020140d0d2b0f, 0x662241afb9e010d019d3487d6e4aa100d029a497206774ab082b19956e042c45965b4b59bdb660badb2fb0500300018d9180501300c01000000c00802068021c9542a9601806e92aed6ad722c7b656f97300800000c05001, 0x1600ddbdb660ba14020000014c6c8c32634ac3d9d348662d49a034f6b0241af80f07ab080b81973203c0000234ac3d98d3a6cc1742303d0000280783401e000d211b0680018800f01e0000180a004005ceb1b2306e8d2b0f, 0x14004d2b0f662c6c8c0906bee79ce80f5b60618a33a77c01d9eb26690d49a034f6b0cdd9c8400ac0f56e847add7c14598625003c0000a5b4db00c39d636460dd1a561ecc44835f73cd019d3487d6b080babc034fb6fb2e2, 0x1000001351acd5b10800f0000040100a0115d161056a7467ea02cb0100000539d636460dd1a561ecc44835f73c0218a33a77c01d9eb26690d49a034f6b00b95b810b116596d36c57e03c2003407a020001f809410000002, 0x5b4db0080003b2afc025f0020000048082b2b3d70532aecadd78e96051622cb2da27e6d42eb6cb9292007000004028049a5636c3c8c331674241af80e056e78dd39d030022b9b5102e065ccbed0342c17103701eb3d70532, 0x1012cf61590168cd1a01a5c4b3efe2ddab42a4be55d58e0a00000201d50806ba55c80380000101c4c81c00e0000040181d6175d0042e201d7f007a100200615fdefbe0010c090c01c002d1ada6d8060005fc010b2c085f3, 0xad811a193ec1844081f048a142cc24cdc01c0000f1e009200194d130900006403e07c0006491208c000ac80b10a440f94ec080000009590164cab70852207ca7603d000008008092f9575638370006262c02b00000800809, 0x7c0019595607c0000500200203961056a7467ea02cb0560000100a012021b909316a6e8259ec342ca9a08350360882902422e698df15901614407392a7569ce18d32a61906f028a900acca0374449012283d5c4b3efe040, 0xadc29d86aed68d6c36c09c00005002012b0a9d1590160d40d94552ad44258230441487803a77e959a0b7204824ccca224809141f4e404a04815123232524ac497098000e581202400089812024000c482504a0019383e, 0xa74564058350365154a84b046088290f0074efd2b3721260948c82a054000b20040080000f24209c000050025854e81a84b04606c110521e00e9dfa562b202ca2a956a2d05b902407c0950e85d0995781b84e2e56597604c, 0x9c000050020020256153a06a12c1181b0441487803a77e958ac80b28aa5412a1d0bad05b90241262d595542abd574270f94bc012d015358e0aaf20120a13c6292330a760c1500028c6b8298006da7582800001400804ac2, 0xba2310e81857e1301500400c034282e41375eadf04e56b644298d858f7a0020006acb94298006da744280000140201a84b04606c110521e00e9dfb721262d4d0851130012fadf7b145887e2d656a54aba84e008001b69a9, 0x1056405804a9751410e944940769d5a7584b1ea8a344700696780e06e2a402000ab46696e80e0000080080a0120201a84b04606c110521e00e9dfb416e4090498b528a564059a13d86e8072c24acd454ad3a0ac0ac1f025, 0x12010043721262d428959a9751410e945923090624a03a0616e1f61ef57af31c358434d6384db4a0600000200600405009a97a500e804a8ab24043721262d4289325a3562fe1c358434d6784db4a0600000300402800809, 0x70095712e0afa03c0801000002401001494020aca0c6e424c5a818374010d0b2a6820d42581b0441481211734cb71081f6ab43dcbe55d04a094001f804a094000c829657412800002060992e25c17f01080000200c0100a, 0x4856405851386b0869a2f09a040a9828a6d521650374449012283d5c4b3efe5de0815b02343218440abe84859004000001014021610046e470c498b50a234c26d740306e917b4106a12c0d8220a4092d2d7b2dee6810a10, 0xac020259ec0085640582104ab8aac2c9abb589655364668d0548210000e00d059a6c09400009020060020082b202c14536a90b281bd5844490122ad107a0840000a012021b909316a060dd04b3d80106fb4106a06c11052, 0x2008050090105640583503651410a9509608c110521e00e9dfa560300402b3721262d4dd1ec0082ada08d6248248fb0255b8b241451e13a094003290500a0001488ec0a00033f04a094000c9188094000090040040c010, 0x560000500900400404004593574178d62b22cced80b06a06ca282152a12c118220a43c01d3bf4ac06008056ae67b1a0b720488cd1a2dd1534685e02a260584cfc9407c0a8001b7054220150003e60a81500025b23c15000, 0x98000008020120116482faba021b909316a060dd04b3d87846fb4106a6f8ac99441913c1594d587694240000020080482a008b2417d5d010dc8498b50306e8259ec3c237c611010575fd618590540019482b056000a4471, 0x312610270002b276c59c8409000005009004004041590160d40d945042a54258230441487803a77e9580c0100ad5cc023721262d455b41048b8aac2c9aba0bced8b31ac0a8240f74d81329003e28667e422150540006492e, 0x3c237c558516820aaabac9ab1578cf2dc056b2ed294d89e74c281cf0a60c86b0920516f28f09e050000009112605650a83509608c0d8220a43c01d3bf682dc81200b0a2ca824547b780f88204e9869004f0c03e46dc29800, 0x2015ab9b721262d4dd1ec0087846fb410485656899eaaeb710a930222b1c158485a05a01f04e48170aefadd05000005001012008041590160d40d945042a54258230441487803a77e9580c0100ad5cdb909316a6e8f6004, 0xae67b0021e1682dc81209304a0a2ac2c9aae0bced8b305467c1f02b09809d30c949dc5840905302400193c180a6000c4916056000aca152604464202a000008050010120941400806a12c1181b0441487803a77e0852b018, 0x682091952c938f55c17ae23b62cc6b02a33e0fa3e02b09863530c9498404900d17024000d213a0240000100101201008012abd5756481000002800802012020ac80b06a06ca282152a12c118220a43c01d3bf4ac06008056, 0x441487803a77e958e68146820919504812e0f88204e9869004e8c03e46dc0a00001400804801030041c954201ab91d2ac20ac020ac80b06a06ca2a9509608c110521e00e9dfa566e4010498b51be784dd1ec0a113ce6814, 0x806008392a8401806ae474ab092b29502556168d57028248bed1eb7c9000200001400804801030041c954201ab91d2ac20ac010095585a2678888082605650ab721262d46f84b3c26e8f605089e728058350365154a823, 0x28a08c150b50a55bc120f007c2ac1d3bf0109594a84c92b46c810080000100480200256405d34a8cb26aed4cac4b2a9b233468e805480800000805009002021b915906a06da084b12602c111450462d4290241e02ac1d3bf, 0x34ac3d9d348662d49a034f6b14d04835f06151964d5da9955d68d6805b54819b3701a11c1a35bac4b280680065e04406800002024050020094d2a32c9aaeb46b455d05e76ea2d4cae6dc8ac835036d04258b31ac24c05822, 0xc227c01100000401004012036b9d34a8cb26aed4caaeb46b400805b548d2b0f662c518d918674ef803b3d05c0bda03487d66c84835f0600ccedd4508847dd00160ce07c5b2ca4100400000201201005001010c6c8c326, 0x61e462a9015662ce8480df690ef9afbeb69e01c181b267a0b806ce452c0fc0802c1329c9360677fa13c0892120404a894d559062c2a5790855895b8435956c6d72ec0821140a008000c400a0140004b60e814000c7cf8012, 0x6be0659bb39aa979aae83b2c25f64b81000076c085e6020000a32820200000200200350ae2d4b00c01800008014b080680000402400804ae74d2a354c593576abd4505eb44edd68010cdcd2b401b8c6d8a3790660b418b71, 0x6be0641835b059041d08df680ce9a43eb6e2cdd9c8dc594e4dc7a4a20447ee0810444b10d95a50236f484bf996072408000010029645795d4b95c401100002005004004004d2b0f662c518d918674ef803b3d49570408090, 0x6be065a034869ecdd9c8170660c1d0c106b6042b1548ab4b25690122faa040a010000c440a0140004b64c8140000100100101a00c04dbdbbc5bea5e9403407567da5024000068080140240100406605cd2b0f662c6c8c090, 0x662c518d918674ef803b3d120d7c0cb40690d3d9bb39ac45f54081402800002003004004d2b0f662c518d918674ef803b3d680d21a7da7afc0753954bd28060000080140040480d05869587b31628c6c8c33a77c01d9e890, 0x74006818acf0297780701f3101daed9855be0440036d3ae07c0030897a0500000801402406802008050d2b0f662c518d918674ef803b3d120d7c0cb40690d3d9bb394cc54c1b8ec72692ae08110220000400a002034d2b0f, 0x120d7c0cb3a69005d8a0dca8b546e307124a3e41b01a086fb88102016062e60814000020050020020240200d020060d2b0f662c518d918674ef803b3d120d7c0cb40690d3db881502e37008de6b7a9c8d69f7a97546e35c1, 0x628c6c8c1a561ece9df0076f2e80070c306e88a3a81f0000200500401ac6c8c32634ac3d9d348662d49a034f6b0241af819628ef8038176f2016a439924030c1ba228ea0540000a01a02404001494e3c161a561ecc58d918, 0x9f6044000080140100300934ac3d98b146364619d3be00ecf44835f032d01a434f27204008a4a0316084581458eb20178100000340482c34ac3d98b146364619d3be00ecf5a034869ee3d250144e40540d01f59e0500000d, 0x2069587b31628c6c8c33a77c01d9e8906be065a034869ecdd9ca662a72447611f026b25655620280000200d004020051a561ecc58d918120d7c0c817af00455a0136d1a3ac2d8b23caf34259bd0ba1f44e8ad1804c00308, 0x6386801e0aa123ab42505564aec58330904d1ec108006220801000025b2581000000800c01001b4f5f80e96fa97a500f8000100280480d00269587b316364604835f03205c19830592d6eb12ca02a0000400a00c02406801, 0x6020050020020180681034ac3d98b146364619d3be00ecf44835f032d01a434f7d6cdd9c81402b69ebf01f03a0834a10d043552aeadd04b568be0140007e012825000c7c73025000c0c108210000e4a412d14a6f1b8077, 0x100280a01034ac3d98b146364619d3be00ecf5a034869efad9bb39b4f5f80f81dd2843410825bcc094000080140240680602069587b31628c6c8c33a77c01d9e8906be065a034869ecdd9ca662a63b24881323e05400004, 0x660c1adba1020c51df00767ad01a434fabb55eb12c45a3695332cf9237f08102904209400311a38084000040040040400a020d00d2b0f674d21a7beb636461df337672c500ada7afc07c12d5da8a0848681500001001806, 0x180000500800c03404825636460d2b0f67405d988906be0640ab5c160e8418014020c51df00767ad01a434f66ece5332c79224081081a024b44090000140200100101201806b1b23069587b3a02ecc44835f032055ae0b0, 0x674d21a7bbe0200500a83004a030104917409780949406403000308a04048000090100280180d00c05cd2b0f662c6c8c0906be0640aba10256940ee940660c1adb68674d70580df020c51df0076f2d008111f018086380e7, 0xa6407407e945c00500000101a025a01a561ece9a434f662c518d91877c01d9e80c2b8cdd9cd51a6d5400816f0381640900000200806806aa154407ba55c15501c0100000200500d00c024021a561ecc58d918120d7c0cb40, 0x34ac3d98b146364619d3be00ecf44835f032d01a434f66ece40ba662a604c08b5b6d40440000801402406806034d00d2b0f674d21a7b31628c6c8c3be00ecf40615c120d7c0c817742b440a2cfbf95b16e81400000c035a5, 0x34ad018db1461e46198b3a690ef9a780767a030ae0120340500781859f59ab62dd00e00006804006019a01a561ece9a434f662c518d91877c01d9e80c2b80680a011b4f5f80e80fd28b80078000100280300401a0240a3a0, 0x300380000958e0600000d00c03807000002036b10170000440780c0280dc0a80000e2a40a000012b3c0980001a0180d012000019d001100002c0323401e0000780701602c000072b203c0000700c8cc0600001200806806, 0xea0940002230c0900001a0360701002100e0901100000ed041080000edc81000000e0d40e00000e12c0d80003401c2901a000068038220340000381b034002fe5fa600064000065ba0600000dab4054000120260540b80e, 0xe2d41680004024c16000040020051c305600007012b4e0a401ae003a0a800006d280740000303a00c00004afc0a40000746c0a00002620009c0002600e09cd302600001cd08270000880382622e0980000765409800007, 0x445f41800004c3e01500000200aae81900000aaa0170000380901702a0600c82404a09c1402a0560bed2830006b800e815000012de8300000256482f0000ac1700d00e1341580005a0280402e1a60b8000070a20b80002c, 0x86a0d80000701a8b81a80000c0d01a00007238c1a0000120cc1980029636c1980000e2201900005d0e01880001a01c230280000081281804e00006d6c04a000015660040000a80c01e0440a17c0320481202504e0a012000, 0x2be0c8000062c20c40002404e0a00600f0220540a0192f80c015017030038090310640cc1a03506c0ec0f83c07c0600001b00e024f083e0000ba3203c0000880f81f000020038380920ec0001b04001c0e02137c0e00002e, 0x540c0120270500601883602569c148030640740180004c3a4190000240601902404e0a00701101e0301983e0560d2d28350793980900000e8741e00001687c1a80005c01c069c2068000168091be0cc000090640c8001f8, 0x64f0840a80000e1c00900001c030018010b203c0c97c0600a80802805207c1903602200006ba501e000018010020000080daa20040000301c0380000da90038000030180300000da6c0300000c01e0440701502805c0c97c, 0x200a01e03506c0540b81803a0580f00f0000100f83804201c0f01e0000781201e00139a665233c80900001a05a2ac0f80003401c7801a00006c0b016000019c781d0000185b01800001c0308002e0000382c0080540a800, 0x100280000805c028038200320200036d0320640018915c0640001608605800016032071df81600006c038230320000d007074058000072020540000623e048000062040400000e01800c0085901e0640882f2f80c00902a, 0xc0000780e01602c0000b48a02c0000f01c8880c80001e0380881100001d200110000280703701e00005009012000130091bc0240000a0180300002201254c0600001800c2cb6806a0f00882b01e040090159cd5ec0e816, 0xe4f88840240000da3102000006807020034001f30200400012d90e0400014b1c80200002e8640180000b032044028050000340383d00a0000881901600c0801200c0567500403a0580400400001002804000018038c2, 0x220640180100001c2000300000401825002000008030040080000501404c018000020a0008000180240200301c02c0880500203c0c80602e0600e80801a0526783b0200480a8010000ba3501500001c09012000c9c09012, 0x80080b]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 480904 628384 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3359 100 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 628384 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
