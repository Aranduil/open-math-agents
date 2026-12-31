import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,5,4,3,2,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 906868) = true := by decide
private def ptags_0 : List Nat := [0x6704b0005704b0003704b0001f04b, 0x7904b0007504b0007304b0003b04b, 0x5d14b0006714b0005714b0003714b, 0x5547100003b24b0007a14b0007614b, 0x4187100055671000396710005d4710, 0x55c7100059a7100055a71000558710, 0x5e471000524710004e4710005e2710, 0x5aa710005e871000568710005a6710, 0x4d6810005d481000514810005ea710, 0x4da810004d8810003d881000516810, 0x5e481000524810004e48100051c810, 0x5e881000568810005a681000526810, 0x556910004d6910005ea810005aa810, 0x55a910004da91000598910004d8910, 0x4e4910005e29100059c9100051c910, 0x5a691000526910005e491000524910, 0x5ea910005aa910005e891000568910, 0x55ea10004dea100055aa100051aa10, 0x568a10005a6a1000526a100059ea10, 0x520b100051cb10004dcb10005e8a10, 0x5e8b1000568b10005a6b1000526b10, 0x526c1000520c10004e0c10004dec10, 0x4dcd10005e8c1000568c10005a6c10, 0x5a6d1000526d10004e0d100051cd10, 0x59ee100051ee10005e8d1000568d10, 0x527010005e8f1000568e1000526e10, 0x5e921000527210005eb11000569010, 0x4166180055461800494618005eb410, 0x498618005966180055661800496618, 0x55a6180049a6180059861800558618, 0x5a2618005626180049c6180059a618, 0x5e461800524618004e4618005e2618, 0x5e861800568618005a661800526618, 0x5d8818005d4818005ea618005aa618, 0x5e2818005a281800562818005da818, 0x526818005e481800524818004e4818, 0x5aa818005e881800568818005a6818, 0x5969180055691800594918005ea818, 0x5d89180059891800418918005d6918, 0x5de918005dc9180059c9180055c918, 0x5a291800562918005e0918005a0918, 0x5e491800524918004e4918005e2918, 0x5aa918005e891800568918005a6918, 0x5dea180049ea18005daa18005ea918, 0x4a0b180049cb18005eaa18005e4a18, 0x59ec180049ec18005e4b18005e0b18, 0x5eac18005e4c18005a0c18005dec18, 0x5a0d18005dcd180059cd180049cd18, 0x5eae18005e4e18005ead18005e4d18, 0x5eb118005ab118005e5018005e4f18, 0x456520005eb418005e921800527218, 0x45c520004da5200045a52000458520, 0x5a252000562520004605200045e520, 0x5e452000524520004e4520005e2520, 0x496720004567200049472000568520, 0x49c7200045c7200049a72000458720, 0x5a272000562720004607200049e720, 0x568720005e4720004e4720005e2720, 0x41692000396920004d4920005e8720, 0x4d8920005d692000516920004d6920, 0x51c920004dc920005da92000518920, 0x5a292000562920004e0920005dc920, 0x5e492000524920004e4920005e2920, 0x5aa920005e89200056892000526920, 0x5dea200049ea20005daa200049aa20, 0x5e4a2000524a20004e4a20005e2a20, 0x4e4b20005e2b20004a0b200045cb20, 0x460c200049ec20005e4b2000524b20, 0x5e4c2000524c20004e4c20005e2c20, 0x5e2d20005dcd20004dcd200045cd20, 0x4e4e20005e2e20005e4d20004e4d20, 0x524f20005e2f20005e4e2000524e20, 0x5e502000525020005e3020005e4f20, 0x5e922000527220005eb120005ab120, 0x516628004d66280055462800514628, 0x51a628005586280051862800556628, 0x520628004de6280051c6280055a628, 0x4e4628005e2628005a262800562628, 0x5a662800526628005e462800524628, 0x5ea628005aa628005e862800568628, 0x4d682800514828004d4828003d4828, 0x518828004d88280045882800516828, 0x51a828004da8280045a8280041a828, 0x5e2828005a2828005628280045c828, 0x568828005a6828005e482800524828, 0x51aa28005ea828005aa828005e8828, 0x55ea28004dea280059aa280055aa28, 0x568a28005a6a2800526a280059ea28, 0x562b2800520b280051cb28004dcb28, 0x568b28005a6b2800526b28005a2b28, 0x5a2c2800562c2800520c28004dec28, 0x51cd2800568c28005a6c2800526c28, 0x526d2800562d28005a0d28004e0d28, 0x59ee280045ee2800568d28005a6d28, 0x5a6e2800526e28005a2e2800562e28, 0x568f28005a6f2800526f2800568e28, 0x5ab1280056902800527028005a3028, 0x5eb428005e922800527228005eb128, 0x418730004967300055473000494730, 0x562730005a07300049a73000498730, 0x524730004e4730005e2730005a2730, 0x568730005a673000526730005e4730, 0x55aa30005ea730005aa730005e8730, 0x5a6a3000524a30004e4a300055ea30, 0x520b300051cb30005aaa3000568a30, 0x5a6b3000524b30004e4b30005a0b30, 0x5a6c30004e4c30005aab3000568b30, 0x4e0d300051cd30005aac3000568c30, 0x4dee30005aad3000568d30004e4d30, 0x5a6e3000524e30004e4e300059ee30, 0x569030005aaf30005aae3000568e30, 0x527230005eb130005ab130005ab030, 0x59aa380055aa38005eb430005e9230, 0x5e4a38005dea380055ea38005daa38, 0x5a2b3800562b38005dcb380045cb38, 0x49ec380045ec38005e4b38005e2b38, 0x5a2c3800562c38004a0c3800460c38, 0x562d38005dcd38005e4c38005e2c38, 0x45ee38005e4d38005e2d38005a2d38, 0x5e2e38005a2e3800562e380059ee38, 0x563038005e4f38005e2f38005e4e38, 0x5eb138005ab138005e5038005e3038, 0x5dea40005eb438005e923800527238, 0x5e2b40005dcb400051cb40005e8a40, 0x5e2c40005a2c4000460c40005e8b40, 0x5e0d40005dcd400045cd40005e8c40, 0x5e8e40005e2e40005e8d40005e2d40, 0x5ab140005e9040005e3040005e2f40, 0x5eb440005e924000527240005eb140, 0x568a48005a6a480055ea480055aa48, 0x55cb480051cb48005eaa48005aaa48, 0x5a0b4800560b4800520b480059cb48, 0x5eab48005aab4800568b48005a6b48, 0x568c48005a6c48005a0c480059ec48, 0x568d48005a6d48005eac48005aac48, 0x5aae4800568e48005a6e48005aad48, 0x5eaf48005aaf4800568f48005eae48, 0x5eb148005ab148005ab04800569048, 0x562d50005eb448005e924800527248, 0x524d50004e4d50005e2d50005a2d50, 0x568d50005a6d5000526d50005e4d50, 0x562f50005ead50005aad50005e8d50, 0x524f50004e4f50005e2f50005a2f50, 0x568f50005a6f5000526f50005e4f50, 0x5ab150005eaf50005aaf50005e8f50, 0x5eb450005e925000527250005eb150, 0x4e4e58005e2e58005a2e5800562e58, 0x5a6e5800526e58005e4e5800524e58, 0x5eae58005aae58005e8e5800568e58, 0x4e5058005e3058005a305800563058, 0x5a705800527058005e505800525058, 0x5eb058005ab058005e905800569058, 0x5e925800527258005eb158005ab158, 0x5e2f60005a2f6000562f60005eb458, 0x526f60005e4f6000524f60004e4f60, 0x5aaf60005e8f6000568f60005a6f60, 0x5e3060005a306000563060005eaf60, 0x527060005e506000525060004e5060, 0x5ab060005e906000569060005a7060, 0x527260005eb160005ab160005eb060, 0x5a2e6800562e68005eb460005e9260, 0x5e4e6800524e68004e4e68005e2e68, 0x5e8e6800568e68005a6e6800526e68, 0x5a306800563068005eae68005aae68, 0x5e506800525068004e5068005e3068, 0x5e906800569068005a706800527068, 0x5eb168005ab168005eb068005ab068, 0x562f70005eb468005e926800527268, 0x524f70004e4f70005e2f70005a2f70, 0x568f70005a6f7000526f70005e4f70, 0x5ab170005eaf70005aaf70005e8f70, 0x5eb470005e927000527270005eb170, 0x5e927800527278005eb178005ab178, 0x527280005eb180005ab180005eb478, 0x910620108906201005eb480005e9280, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010914620108946201, 0xa44620109c46201094462010b946201, 0xb1882010a9882010a1882010ac86201, 0xacc82010b4882010ac882010b988201, 0xac8a2010a44a2010944a2010bcc8201, 0xb50a2010bcca2010acca2010b48a201, 0xa44c20109c4c2010944c2010bd8a201, 0xb4883010ac883010bd8c2010ac8c201, 0xbd883010b5083010bcc83010acc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xacca3010ac8a3010b9ca3010b1ca301, 0x944e3010bd8a3010b50a3010bcca301, 0xbcce3010ac8e3010a44e30109c4e301, 0xa20c4010920c4010bd8e3010b50e301, 0xac8c4010ba0c4010b20c4010aa0c401, 0xac904010bd8c4010b50c4010bccc401, 0xb5104010bcd04010acd04010b490401, 0xaa4e5010a24e5010924e5010bd90401, 0xb48e5010ac8e5010ba4e5010b24e501, 0xa4525010bd8e5010bcce5010acce501, 0xbd925010b5125010bcd25010ac92501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xbcd06010ac906010a45060109c50601, 0xa45260109c52601094526010bd90601, 0xbd926010b5126010bcd26010ac92601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0xb4907010ac907010a45070109c50701, 0xbd907010b5107010bcd07010acd0701, 0xbd927010b5127010bcd27010ac92701, 0xb4928010ac928010a45280109452801, 0x5a883110bd928010bcd28010acd2801, 0x8b1431108ad431106b0a3110828a311, 0xb2d44110628c41108b5831108c14311, 0xb3164110ab164110b4144110b394411, 0xb3984110ab984110b3584110b356411, 0xbad4511062d45110ac1e4110ac1c411, 0x6b165110bc145110939451107314511, 0x935651107b565110bb1651109316511, 0x939851109358511093d65110bb56511, 0xbc1c5110941c511093da5110bb98511, 0x73146110bad461108ad4611062d4611, 0xbc146110bb946110bb1461108b14611, 0xbb5661108b566110bb1661106b16611, 0xbb986110bb5861108b586110bbd6611, 0x9b144190a2d44190bc1e6110bbda611, 0xa4144190a3944190ab144190a314419, 0xb3564190a3564190ab164190a316419, 0xab584190a3584190b3d64190a3d6419, 0xac1e4190a41e4190ab984190a398419, 0xb2d45190aad451906ace5190828e519, 0xb4145190ac145190b3945190b314519, 0xab585190b3d65190abd65190ab16519, 0xac1c5190abda5190ab985190b358519, 0xa31471909b147190a2d47190ac1e519, 0x9b167190a4147190a39471909b94719, 0xa3d67190a35671909b567190a316719, 0x9c1e7190a3da7190a3987190a358719, 0x6ad0621062d062105a906210a41e719, 0x73146210bad4621062d462107310621, 0xa3586210bb1662106b166210bb14621, 0xaad48210bbda6210bb986210bb58621, 0xab568210b3168210ab168210ab14821, 0xab588210b3d68210abd68210b356821, 0xac1c8210ac9a8210ab988210b358821, 0x62d2729082927290aca08210ac1e821, 0xbad4729062d47290731272906b12729, 0x6b167290bb947290bb1472907314729, 0xbbda7290bb987290bb587290bb56729, 0xbad4929062d49290bc1e7290bc1c729, 0x931692906b169290bb1492909314929, 0x9358929093d69290bb569290bb16929, 0xbbda9290bb98929093989290bb58929, 0x9b948310a2d48310bc1e9290bc1c929, 0xa35883109b588310a31683109b16831, 0x62d493109c1c8310a39883109b98831, 0x8b14931073149310bad493108ad4931, 0x8b5693108c1493108b949310bb14931, 0x8bda93108b989310bb5893108b58931, 0x5a928390bc1e9310bc1c9310bbda931, 0xab948390ab14839083d283908292839, 0xab1683909b168390b4148390a414839, 0xb3d68390abd68390a35683909b56839, 0x9c1c8390ab988390ab588390acd6839, 0x9ad4939062d49390ac1e8390a41c839, 0xa41493909b949390a31493909b14939, 0xa3da9390a3989390a35893909bd6939, 0x39082093da941093989410a41c939, 0x59082000510820004908200041082, 0x4b882000438820006908200061082, 0x5c882000640820005c08200053882, 0x3a1020006e082000650820006c882, 0x5a102000521020004a10200042102, 0x4b902000439020006a10200062102, 0x5c902000641020005c10200053902, 0x3b2020006e102000651020006c902, 0x5b202000532020004b20200043202, 0x4ba0200043a020006b20200063202, 0x5ca02000642020005c20200053a02, 0x43b020006e202000652020006ca02, 0x643020005c30200053b020004bb02, 0x6e302000653020006cb020005cb02, 0x5990a0005190a0004990a0004190a, 0x6410a0005c10a0006990a0006190a, 0x6e10a0006510a0006c90a0005c90a, 0x5298a0004a98a0004298a0003a98a, 0x4398a0006a98a0006298a0005a98a, 0x6418a0005c18a0005398a0004b98a, 0x6e18a0006518a0006c98a0005c98a, 0x5c28a00053a8a0004ba8a00043a8a, 0x6528a0006ca8a0005ca8a0006428a, 0x539920004b992000439920006e28a, 0x6c9920005c992000641920005c192, 0x4ba1200043a120006e19200065192, 0x5ca12000642120005c21200053a12, 0x43a9a0006e212000652120006ca12, 0x6429a0005c29a00053a9a0004ba9a, 0x6e29a0006529a0006ca9a0005ca9a, 0x5c32200053b220004bb2200043b22, 0x653220006cb220005cb2200064322, 0x53b2a0004bb2a00043b2a0006e322, 0x6cb2a0005cb2a0006432a0005c32a, 0xc000000040006e32a0006532a, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0x124000001140000009400000084, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001cc000001b4000001a4, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x69c0000068400000674000005e4, 0x78400000774000006c4000006bc, 0x7e4000007cc000007ac00000794, 0x8340000082c0000080c000007f4, 0x8ac000008a40000089c00000894, 0x8dc000008c4000008bc000008b4, 0x90c00000904000008f4000008ec, 0xabc00000ab40000099400000914, 0xaec00000adc00000acc00000ac4, 0xb2c00000b1c00000b1400000af4, 0xbcc00000bc400000bb400000b34, 0xc1c00000c0400000bec00000bd4, 0xdd400000cdc00000cd400000c2c, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xf1c00000f0400000efc00000ef4, 0xf7c00000f6400000f5400000f3c, 0xffc00000ff400000fa400000f9c, 0x10240000101c0000101400001004, 0x104c00001044000010340000102c, 0x1074000010640000105c00001054, 0x10a40000108c000010840000107c, 0x10e4000010d4000010bc000010b4, 0x111c000011140000110c00001104, 0x11440000113c0000113400001124, 0x11640000115c000011540000114c, 0x1194000011840000117c00001174]
private def c_0_0 : List Nat := [0x9c8200caaf364e0016d4e49c8002648c85d01f4460a596e801968f744eaf97c9c25b850020b1464e4fd93800992d0d828f896e00257cb09621f6594b5001326584b19652ce5ad069f12de83cf79e73d65980095f3255dcc9, 0x1912c258cb296623193afb6364987cd09a153d5741e7320ce17ca00a82000a71355f33d4004c964f332794cb9eb2d593800992bed8d8e51f342a84cf5001324640e53d0bee5a87d99537272cdd9cd37993cdf9c1386714e3, 0x9aab4a6a80065abe515b246204f59000099350665ccc99b338462fb6363e667cdc9bb37a6fce09c338a71ce41904995f3273cece045a005d2be6a11c0330c817a953156c419609027abb0a9800648b705581e5eb508004c9, 0x19455d73ae803cc80004c9a8332e664cd99c320463275f6c6c930f957d33e6e4dd9bd37e704e19c538e721535d0c81003381c950d922dc1fe0bd8215300132665ccc99b33a67cd19a53526a9c0646b6c9cb105a60fea1800, 0x5f210417b2ca8e00264ae857c34ea30009993ca79af29973d2584b114a292593280f93d0004c95d0bcc0e2d2578b241906d65ab4c7b8d75f2b289ed45001324721915ff510004c9997330930e557cc28a90d830eb7d802d3, 0x643655f2bd0013257dacd5eb3d0f4019a942327fd06a0141c3e0a414aca00c800992bd57dacd582b203683065810aa309565a2b19430910a4daa4d4a000cb17cd471fd5217c549001420362da380c8d6d83fa900007bacb, 0x9e81b5699876147a15e953001324645412a741a838a56373fe804cb999336674d09a534e6ab2059aaf9618e31eeaf596b0a2af3d0004c9a0a321740e51193fe83500a0341cc9504a0540ea254519423c0c9ea03eccd69abd, 0x9bc2326fb2765e29684ce0a17386864e2a1b38e874e4a1e200e0b245b88a915d10592af15eb2d3cf5099c08b0fa00264a0005ece17c0e4250c155e800992322a0ccb999336671539ff41a805079a02966931b9a7355902cd, 0x86c4c7180065ac20a71530013246a8e53cece18794f1c600052cc2988320004c09873045280099238c460009923543e8009921f6654fea100ee5a88c6360ec000f914a0ed6003b0013246415396a1f665cdc9cb3326ece6, 0x976b046a9265782b596b083084d587acb1c864590acc062af0004c95f63946a92657cba0c213561ebe472191642b3018abc0013247c83b976b046a9269792f65f4bf98a294640e32a68ac56b2457cba0a7184088be56c93d, 0x1a800264abc0772ed60a0112aaf8192cd57a3547cb0f62a4d86a2fa5980c5648001aa395852bd0013241dcbb582bed8d9261aa3e471b156523955e1903cebe565b3861e0c49b0d4598af0004c95f6c6c7c8e36523958a83b, 0x118b241dcbb64139560b21400c56744ea9d93ba77b27382c796e02f6420016d4f164e000f39e8118b259003b976ce10220163ccdc4201e590c84001e71187a01dcbb5826417cacb5924dd878d426cbe966031640002648d4, 0xaf97c9c2648b7020cc40012ed60adc060c798c4c208530c0030a65e542610000772ed60b211f2c55920e31fe8ad7c4b54073040030067e3f25a8009923e47c800992af5908003ce230f42c9642af965886592000f39e8, 0x9e28a19f8a8454b199d86b1f0b6d63ad124e3e97f3411042417acf10013247c0f8000231902c99820ee5dadc5f279cf42c198680c49acd10caf80f2e72aac29879849e28a19f8a858cbac359865af3d0003249888a99fcf1, 0x23164af964079cf403b976b056e4c19e2c798c4c21561091522b59a2195f01e66eb9ca7b0f30a61d88cf1000231902c99820ee5dadc5f279cf44f45f6cbc432be03d3c415ada58c202788000772ed6e2f910caf836b00, 0x9d53b2774ef64f41047d0566130cca506000b0166880a0a0025dac85e4b197801ba080001dcbb5832f25ecf4a033006450224c1f47cb0a3d6bc8650cb5e0b7c73d0300132493126000c5662d020013265fd010013265f4f4, 0x191408650cb5e142d854c265e61449aeb664c78a919463942c0003b976329631eb038b344219b32ab728386b64ab1d6883d1f43998c32b12142c004c9a8f41c005030772ed60cbc97b3d280cc019140a72af23d730997ce8, 0x1a63dd702c35d62459881c59a210cd9955b8c659282f07ac60488000772ed60cc265ecc849b310012ed609eb3d2c2a6132f5e2cc4a9091602244004c91ee3dc004c91a634c004c924a494005030772ed60cbc97b3d280cc0, 0x19140848a28a06bc96450403c2a28350b0d8b68402bc11e2559fd0b000b368288664b42c002be58634e830009b6328422eb9e2b70c389103c2ad83b3100140c1dcbb5832f25ecf4a0330064502a0c32865d0b58cbc16f925, 0x578661901e73d00ee5dac159143049d0d984c859e32c62ab351382c67ec71149c064d438002c65b41fe868000772ed642dc1262accc32ca18001602cd662cc400331a1623164cf15f2709988000772ed60cbc97b3d280cc0, 0x38470592d450000f822032058cfea2800a85516a10009932c6a28009932c2a100058736c1dac10facc436adca1c24688044a820028589119743e8306da200001dcbb58232e832dc108af166d0c064c6687800118b257c9c2, 0x9a5334004c999b330004c9998cc4002c39b61f659331a841b410ac85b9436a2cc265e0c81631c0547041e315078001138f7650cf17c99a0780027f06d590b70e050d382b6d8eafb0540c99f83e078c98150000880faa2afb, 0x5820ed6006c5a41b665b315bab2c92ae40f84e97501f3253967308b60a0c100cd20f8002693199a400264d499a4002654cb662b041dac00dab2c461255c831d742fb5fe0c03e4e59cc80445b196083dc7f0d96201f0004c9, 0x37d39673201116cb5820f71fc365885470013296083b58132d989c237e50272aea9cc7a00fad257c4957208b60a8041832d658be07f1bf00132960ce59cd32d9883b11431d96ae4146391922f5154b48004c91c8390004ca, 0x994b066583b662b003686c0f86fd6187b18eb69720e45ec7a00fb085a428ea187c0013296083b5801b265b3137ebec1854757c1ec63ce55b4b92730e4402bd8f401f65ab4851d4337e0017dcca996cc56083b24a2317fae4, 0x5a5504192d2001419658ac320c22a08005f2c64460ac5d0b48004bc97ab0c002c19960ec63b313ce7a17b1bf00136e72d41078b0665ce6663330f39e81193397b08b670cb9008a49a33366a4d530e54969b000f83601e000, 0x26f396744ea9d93ba77b27a0a7049d4f15d742c65d4700061513b081f13fa59ac39e94043ead29cb3a2754ec9dd3bd9382aa0d5058cacb128c15023376083a2a380010abfce113a5b8b50365410006143e9379806417d88c, 0xa8e542a4afb670c244a0aca96c656e1c2a8e0026d86d0d8b516d13aa960006a07d2a053d82d49000bd83eac096550a6dce562b3a2755479d8cf184b2e9dc8a06a0949dec659382aa8351c004fe9666143ea2761151d602cd, 0xa841f66dac85e41b43654b5a8b697d9522a130d98194a9a00065d0ba980026d83c37f2caa107da8e32d6450b118b2678af93302195e548a8e00166cc39761b41806c57ccb286842a90bd59e0851f0bfea40000fb36d602f6, 0x64a0003e8f95e8b1448b1d000c847caf400136c1e1bf96550961cf4a021f6a39e719140aa62c0a9a0697db2fa968a16e083a1a7041f3250340003eac096550a6d95098743416330638700ca2db63acc80d0905e8068004b2, 0x64a3a16599b106bed6e150060cc80d000078068f454c9b66fe595425873d2808c8a04c943eac03d6bc8928f75c83a074000a0d3c8c287d1d150441ada5b81b074000a0c1f58cacb12824982b042a03a1990e80000858eac0, 0x6203e513b286264fc728009923941e0009b73940d18830ab4d60ccb37e1f01dce6662498f39e857cbd80f08b60eb9d9c33708280501b3f60029c1e8d8584068004db0786fc3ecb2a84b0e7a5010347a0f58c8a98bca812c0, 0x9933747400003536e7298830ab4d60ccb0f80eea14e666249a5a03c96d2e25c8e557c31c452f665a39051b10154b8c944ba5c0394001850f80f0c40e52ae0bd0032f6703e4723106083fc7280030a1f0931885f2cb4a0041, 0x5ceb800001a1cac21744db9cab066588a07750a730c7146cc65a2f69992d8724ce970b9268cb999b3526a8d8974b81610009b73966e2c19963a27308a6625019683c9be28c3e4e05b9386a1ce29c938c45000993378a0000, 0x2a0c6e615089cb3a673886196b21703386482b020acb2003f971900000c5661150636615740cb5c142272ce99ceb2043308686800a7af96203f97c33832ac7d6d02b67000199b0b0564e96d338000c918993e620000cc93e, 0x5873d280cc0a88b49748d426cbfd690000fa4dd7d9509fd2cd61cf4a02615702d25a400174308158b8000315984540c2b1b5d0c20802c06706649f2e060e2a89f000a10c916e0aa08207c362e75a861d9c00030ac2174315, 0xfa3e113ae461079c1050ba0c32e5a0005a46143e8d45c8afea4b1567089d841e704142e830cb670001694b2a8536e729850fac56742279d4c22764ee9dec9c1550619742d7aac99e22317c9986700003e9375f65427f4b3, 0x34395842e89b65417db1044e8a07bb43400be4431c2580b72a5b10000b083e9505f75240d0e5610ba09f0ad456b0188338158c40002d29b72caa12c39e9404c287d670ba5624b4a04320f38e45d0c209f2e415ace000185, 0x32a5540030865a5525c0005841f40d0e55d0c218831545089d603386503dd7dcb410ab906a3091c92caa14db590bcaa681f96c00165af90652d0004db584c418acb2a85396744ea9d93ba77b271ca706a5adc6700016107d, 0x9e9406600c8a041b40e2dc614211142bc65a0c8c40009b6b098831596550a72ce89d53b2774ef64e06872b081ee8a11387d5d0b019c2fb6512d042ae41a92d8418aa63c554aa800612c4ccd4b8450c50c41872aac2d97b1b, 0x65a0bc18b046700001dcbb5832f25ecf4a033006450219432d782e830a34d6f9886703e473b0a310000650cb0772ed60ae81a6b7d632cd108b7035ac75a249c732f81200bd9ab380000ee5dac1196ba0c28ca5e0b1a5e4bd, 0x36b34645025d0c21858861ee1057e2f91ac0bd86b1832c6580003b3114125dac85e4b065e4bd9e9406600c8a044983e8f96147a874b38308351743085c689e5b2f966621847abc6700004a8946872d80006d5b2c51138f8, 0xaf16683232c0001dcbb5832f25ecf4a0330064502310bc9645040dace166d055b406ccb18430abf1140a86726200030a62866513b2d2a60bd8f2fc000ce01dcbb310b2036ac19792f67a50198141282ada0d6b456daf2, 0x5e551022c896ec14558f8626658004bb582bf0c930b1c86457d338000610c2b0f6160025dac19cac7a741c19d4c9e764ef9dcbf0001960772ed608d330a1b4192c819432c422c65e6b7d6501c24ec2981ae11562418c2ca, 0x6720001dcbb196b204a82f65ec6196199670000c403b976b057a1965d0c2065a281eeb203684159a2197cd0712a0bd97b183326580003b976b04c218532c8a113b1432c0001dcbb582614c21885e8cb4a9996594b6418b38, 0x6485389eaf9200000720d326a6457cafa062644001880772ed60b21200ba0c21851a6c5021ad90dab296c2f927a4d56e1000000ee5dac1310c84cb0cb5901b420acd10cce19cb0a26e40080000324c90cc9c1658b698f82b, 0x20151996b0812a34d5e2cb10c6200003b976b065e4bd9e9404c4196200c20a9b1514b31a639910dab20652c699040000185308b64c8b0b07864966991000658c403b976b048004415a8ad7418430a34d6c843612c4cc8b15, 0x582b1c3f13a59a3556b9385ca06d792bd4563fd88af829c0ad9f8d50001ac1e86c274b94ca81b984bc915b1129c610c2b2d61e79c9d0002744e16b93a0012bd5d9960012ed60cbc97b3d280cc03244dd851910000ee5dac1, 0x6421f5795046147a847b332740005683b97632d642c110cb2c7b99162a4ea6113a000354359995b6b597393b274002842dc648c54cb511a120f435d1a644b6e8c8d59612c685513a312ca8bd14a2b4586a8000d60f436196, 0x67acf914ad6000cbe5d8f744eb2d9433c37c6696d4c366665165000976b2160af25cec84c398659ab598903007ecb15e8000772ed63086100b755d80059b414c8b1c32c0001dcbb582402a318815a32d6406c274af166895, 0x196b196a2c8a0a658c381f5ce0680003b976329642c1615309979850fa23ccb06d0d8b2a832d46102555dd0b9e2c655e99832c0001dcbb582c28c2b2f984b203686c0614196a2bb12aaf56532962ab599033a6667a565000, 0x1b0498a93002ae6fc51b0814600264cd82a00007281a0fa4dd7d9509fd2cc9b8000352ed60ac30fa4de7a2cda02b4a605446123509b2ff1ca0026dce5034395743085841f659542620c56742289d53b2774ef64e5548013a, 0x96f514518000343941d93799532e6b4da66335e6615099d366684cd9a7354c3ad30f84981e0f91b0cbca93002ae28d741e75eccf05201a0000689bcca9b439665b319ad35ca84d999933a684cd9a7354c3ad30f83e41e32f, 0x3d0ba045a274503dd8a2be146be49f93d650b70c908b00006a6503b5d532d9883c0f8b4cf42e865b2e051abe24a3657230414855845b099ff400c95441160000d03b5d532a65b310781f1628325f664a72adc9cc705002da, 0x9e453e598a3000b903e83c5d422c0001a076b15755421172ca8306a0432cd740a30d40027a8d31460000d03b5d532a65b319980f26707c11744667d129cab7273d439d6c9e764f09da22c0001a9940ed754cb6620f03e2d3, 0x26c3526003c324bfc6380014828e808a400029051cf41480003507b5862900006a0f6b04518000d52ec3d8000340ed752c50d431c51cca9966fd9888a0786483dae45f64965a06a0000681d86a18ebbea14b21a84d845afa, 0x9f33f67d4fb9f8360000a403428e600c71b0ba962aef3d00f0c92fba88c25700d326b2d0638001461a80d07b640400c45061962b56430a322c8566d4403e0646c00014828c0d4c030831d7530a640621740ad18e000520a3, 0x380b199a044032d19f0f726e0000d0c75d40f17dac503e0c0728e45feb9042d079a4c550093700031d960aa5eacdc4a0ac9a4ca0428e500031c3dce51b20006c0a31b2360004c99ee364000a39f03606c00018e1a83d8a3, 0x3ecb01f00007936d6d3220d80f5669c267222c0032d07822a595429b632c41d0d580be40e12566622c160ac5f64f8e083e6440f80032165ec14c931527c53d8a13e0000683d8c70d4ba81e1e858abec9bac85b82a841d0d, 0x1a83d8a30d8b183683011c80973b036845456a3061a63e9670fe000cb17c0aa1fcb9d670d71f6c18458000d41ec639e8590b7055083332cb04903e5f23dc4500007822a595429b60f96408b38070591adb5f6b341f830, 0x1293ba77b27054b2c42b1a5f43e01500003431d7503c3d0b14532284561118ab2407c8057d88a384704362dd07c000350c70f60697503c3d0b149b88a0da1b00fac65b4704ca88b1fcccd950925ce5516a186624bb4530a6, 0x628cb57c88a1140026dae8a8c610c2843200b1436adc5b04f4450009b6cc665cb2a0d50a5e4bd9e94046450264aba0c2185628b151383265a0f8000d903428c3d86a18eba81e1e858a0f8a9b0865ac56740d33093a977cec, 0x18eba9629e80780aa832e80da34d642dca1a072a2af30f81fce12f929cc558e2fc11c0a80031b9b73966e03e3d00f1742cd114b043e0e89ccb4d6e1404024f66fb2d5f23de705439c3392714e30f80017450630861469832, 0x5f23a0000a303431c3d86a054498460d32002997413a5a8c2865ac65b4aed6450557807d5e8a6000621740ad14c0003d86a146068150cb195419631003ce7a278d0e03cc2d8506d0d6bac55ad730cc1c450000341ec5186a, 0x1507099fabc11e4f80007b0d431c5181a114b205302a58c1b09bcf11aa4017a5065963f89b80018e1ec3501a146229642c60d81ad6badb14c0a89dae70363a0801885e6b2c568fe6424dc002c559a2187f00014c0a964998, 0x27c0809f80014828c6387b0d4068645025d4c2a81d4ca162ad145061940828850f03cb1975b070d66196b8200000ee5dac1197418c21851a6c2c102d90dab716c08427aaf17c8320400000d13714c0a8c41e85933c5852f9, 0xf631c5181a5b84fc362c51965406a9882748a1139846285440050b3d05400007b0d4b197801c2800006c07b0d406851cf39ed4189fac85e407cf5ac53102b47ba27596c507f0861a83a5942e310a3a40001a5d4c2856988, 0x3d6bc864502a98244425061568a16e3186320bcab80014654d96b321245580006a0f6b217381f2aa0005186a0f631d6d2c6a0c4fc6595057655173abc3d423d999500002004aabc2a8000350c70f6b6d63ac65b41f8a9000, 0xf60683550627eb70a8ac65b4548a82c50545540f8c960ebb57883f0842a853956128c989c19360c108000a418e1a8518203d6bc86450233655d92d06596494930f75c8c6449094664c1500894000290350a318e1ec1019b, 0xd428e830940407ad792cb632498492fb66480449000632c20a70a700028c3d8c70341a96dac7a0c4fc40ae72aa7a8f599958a291782bc12a23d998810000685193714c0aa832cb10c3f95e32112a23c56cb5148000518c7, 0x9e6b2e7b0d31eec20490420001ec6386a034b6a869c12aaaf16292500028c3d8c70d406a8313f14eb1a86ae72aa7a8f5ac512a23d998aa0001ec0d06a1474189f86b590228658839e6b1565cf60380b07bb3014e24853800, 0x28032563af1102544418925962507b9531240005187b18e1a86c506a1a20c53acb5f6498490000d41ec0d0d81461097698658f4189fad41a6611672d503ac30730e75c42040007b0d428c21081a0c4fc551250d6b2045083, 0xf631c0d2db614c980f83f6582a80001a58a24880094a06b3453800102290490001b00686c86a1461ec63d0627f3ce7b0e919624962ce82813a864cec5e33b840cef2a2c9c3f8810003600d07b0d428e79cf6a0c4fc65ac5, 0xf8c6c41cb40640003507b03431c1088a040401751400ff436a2afb07c0b01908363e0c80001a114b1480084a06b3410800040084100000d428c6387b26e2296402a0da1b2832da5767015e09511e0c0550ad150cfc6c800, 0x14e1f03f80018e1ec2206d5b81f0000a30d431c3d81a1b0366798810413d836900590baa86832280070cc9c207c54c7b84444ebe65a3434001100008a664cc04703e0001ec6c06a03431c45021040401754f39ec0c8930f9, 0x6fc0f9eb0006583d86a5906fc0007f1146580015757865400157576648001572006440015727461c0007f05455c0007f3d0558000a33085400001a6144940001a6283a40008345039c0008344e2380007f27c20c00081, 0x408b010094e322ba0caac35945380015710cb28002c2596b0c0007f14cb08000a329c538001570feb256000011c8090200018ec550100011c39cc388e0003a4929502ac61cc8ae83242496a1953d6808c380032c1a95ea02, 0x5b0b216e08aa1b3ce7b021040401751400380c8cc9c207c54c7ba27450be65a3434000700001a0da1842d2c5200b604a50359ab600001a58a29a78ac95f26c8d69c26eeb600027f5050f56a80029cb4969800584be569000, 0x95d2b4a52800000d0857ca4c4acbfe0ea6b9c8c8a46c0f80045f8d89b8190000341ec350d8146072830810840a85308a27c29165ac815a36436086636b38183185f08710c0d75a85bcbb3e50380005181a1b01a83d8c7, 0x51ab940028851d1cd72000a370ad7052a5c40028dd1da3f112905228d3492935285c00016c5345ba91a9944d5b000298d335ba0028dc2b89a9196c0002a74d0cc95300066698d3333200123d3289a6640051b85713523953, 0x10b28dafc001272572965f600179c6b954a9d7b0008d717934af30011d23728654e90a4d47c54abbc002b055ab61715345bb4ca26153882a021525492522972a8a8db1d555aaa4a0baa3eaed00126a442695d40024948a, 0x5c54d16ed3288895d581535b11697da5486f23581aaa8bf2491a27e850c1400303560ab56c15391b4d16ed3288895e2d25b5f6aaa494a44e6c0c00254560ab56c15391abf2185345bb4ca222578b4bed5524292517139b03, 0x4e7182142348bec1a5225b60abce35caa4dab90002b055ab61715345bb4ca262545c8a014346a4d2a963f30560a00156ae2a68b76994444aeac0a9c5c46cb622d275898951722805de9417b2868d49a552c7e60ac18002ad, 0xa631112419991b4d69bd3960c9852ac688ae9cd2cb084cf2b640a416100024a496568c15840008c4a3a1446d4ccaae4a30560c0023347f4d2c14002b055a54d6c2e28551069a254500b757248d86f4ca222578b49d576a7e, 0x4dc99a3649446a8ba26b08000ac21baad91a93a1546248e9214428e46b4c62fc444c6c228ed1fa411a638b066191fd82c9756320529c924e6bf11f49b8928cd8300051ca2152aab92ec30002b086f0aa312358be98d56a47, 0x6520029ab27a6f4e59380046b1b13524192f251332b18c120530b270009aa3623588f1354aa98a632b188b25000a023142a90e9fa343084d51b11ac4da374c5172616231b64aa6663e00151b106220011da6986cc4000497, 0x5c8c195842a48e8c613c4789b25d3b51b45caae4ec945632065525661000298c4b60c001582ad5c89398342a8c4a00cca8851cc323324c4c72318fb2561118194c4d46ac9e8ec72a3f48172000a368b993a619290ca40a39, 0x8c11b58632791b0de2fa664fc9191849492519e9025063f1319480060ca013744148c8be23c4d4ed46d8fc9da4125158c8095495993800a374728f31f000c1923a3184f11e26a6e4ed46d1749d928ac6404aa4acc30002ad, 0x9529ba3629d928ac6404aa4accc4002ad5c8c19583298c49523046d66091e13c4789a9b93b51b63f1b24ed2053b25158c809549599480060cc9e46c378be9993f24646125221c92914a2916c4c66000156ae460cac184254, 0x652a3a312546652361bc5f5ca8d13f42865200198c6260ca0220a4645f11e26a76a36c7e4ea57a41251994a956d172552396640018322f48d1358fd20928cc598238850cc80030648f09e23c4d4ed46d8fa4593b4821427a, 0x344ce65aa0366ec10cc0ff6483fc002ad442ca59c800488825fd329000ab572306560ca5319535b0b8a3542a8834d14ea545014ca3e48d88913155b034aea3a2d4606709f945489606002492739432915c338000b91582ad, 0x4563f5a088d000af81dcbb5b81b54ea80100b196f86b5b6b44d59b124e4488cbb81fe000f388c3d00ee5dac10fac3c6a0ff3204d97cacb5f4b30188310000ee5dac13d079c3eb0f1a8c847c88c62a38d0094f5f2cb97d1ba, 0x23164af964079cf403b976b04e10865b8af80f06d1feb6835adb58eb444683d07a0001eb15648c8a6122a07a0017c02b638c018b4c207a3e91433b6823e0482fe5ea2081e8000772ec35ac724ebdd6f82b11e2358c32f, 0x750ec8c583d000ab572306118b257cb203ce7a15803b976b04a9ad85c50aa20d344a8a029948d8891312bc5a670941454618e89f93cc288b80c41eabc59b30ccc54859143049d0d984cf19602c62a89d8e33f3808a59302c, 0x2102c613c4789aded3524516d1b2312955312b11dc408b29e857800250c1a150828822d92310684f11e26b7b4d49da8d8af8d9275c2a954ae4865608d0008ed34c411040014011286e91d1e19f8542d9c087416ee1470903, 0x4c295a36ca195caa8578005c93c5582ad6060b05782c00098d8308c592be5901e73d00ee5dac13846615e50ea90c843e8f961ec54c214f65ccdd018936012d59a2f55ce4a07e0ad6447009cb235d62a57090c07a23523a3d, 0x6191052342789a9b98fc6ca40a7a41c944cc384002ad5c8c18942b007b2214748715e20a20c9948d1358fd20907255330af0012214748755ab918312856091d1e90816309e23c4d6f69a93b51b45c2da3649d906a613f468, 0xab57230656098c860af1c2a0246c378be91d232308549507c44c1fa2bc000fd8c09fa494674a03f4004378be8d21427e92519d280fd000c1a8db1fa654d6905379294ee9f53d1f000156ae460cac24428e61121d2a46d, 0x8551069a0ff3e095140112a652361bc4489867d2b8fd8b41459c275206940be4435daefda803151c5181a8568511b4e9aab554f3a57018302d9c0c0004eaac156a7e4e70a22e3293752912daf38d72a936903001324858ff, 0x119a132645b00b0002ad5c8c181dcbb5827a0461e7640b257ccf1a1c7095e198a90c847cb150fac3ca7b374072d456984126bd5973001f8c88e0323152bb170adb0d6b9c9caeb57c10d10b341a8be95802c15e54d6c2e2, 0x4691ce3ac608da0f5982669287e881bc007a002649182060000c2e4560ab41628091a2bc5780055ac181d9e811879d902c95f33c6871c2578662a42b086e91d2342a882bf12a264a690c2994444af1699c0318871713c8af, 0x1f8c88e0323152b84c22e7272bac94334560ab5723060302bc1ea808cd09a2f2545b09188346521c2da23b7b4ec9e85888d64f2a40c00055ab91832f9384af101b0025024d5848d86f17d23a464610aa20afc4a83fcf8430, 0x8990a22e24426c002304284684600049f93aae0858004ee9d24e8af0010c57e2541fe7c1df08d0004a08f0c37120f40008c0772ed609e83cec8164af99e3438e12bc331521908f962a1f58794f66e80e5a8ad126bd597300, 0x1764501ec3760c91d230af8b442d9c1f44febd5971c06462a5762e125117d181184a894e19c670625b2201813211be409fa4daaa9e249919e45dcc38917e33c002ab4d725cc800055aa39469363020022d4318f094129a5c, 0x9529d56600025046860b87454002354743209a545481932aa914800460114ac3602b000158018502ab64683b3d0230f3b20592be678d0e384af0cc548976b05908f962a1f58794f66e24d01b0096a2b4c22e71f8c889caeb, 0x5ce3f1911395d62ec1eb0648e918468af8b442d9c0cf4c6b8a9a5328989406a2fa37467d10bfa5eacb8e0323152bb0b32db0a21ad9a0303030ce3003112c6a4e5c406fcdac6d3d02b08a51546f5569ad6609600096e4fa55, 0x272bad582ad030a045d91491b0dd3f9f407ac1923a4611a33d31ae212c950f88ff77c0600008c592be6789c25780ecf41e7641438cc548976b05908f962a1f58794f66e80d80018228ac156a8191a9fcfa4371272d456984, 0x91a0601d9e811879d902c95f33c6871c2578662a44252a6b61715348c74c93fa7e89910e494640629421808d0000ee5dac13d0230f3b20592be678d0e384af0cc5486423e58a87d61e53d9ba0396a2b4c20935cec007e322, 0x123cbe2506c8f98270f06a01380051ba654d467800a6d22c4b0004a80601d9e811879d902c95f33c6871c2578662a42b055b2361bd3611a9912745f86a46123a464fe9fa21c928ce0c61825089946e9953511a001582ad, 0x89a918cfc4c48e139411f41e0e09df09c3df088270009924447800086a91854aec385104b685809d0c02636e35a4623626c4811f82700086a91a20858152bb0358f0850138262176dcf983b16172a1380006b0b49f8270f0, 0x60cb9582ad4a8234274252a6b61715348c74c82d28235b1121a44d8991052ba7e33f16a3236e4f0958264a48609402700096a2b454ae10772ed60984272bad5f0436003f06a14f5f4be4e12bc4c84385b24e86a25a458cf, 0x8bb135184310767a0461e7640b257ccf1a1c7095e198a900c65225b5711b11e240952234000186400ee5dcf15827a0461e7592be6871c2578662a43211f2c543eb0f29ecdd01b001f8c88e02db6472d456abe44224d73af5, 0xab612ae2a694ca1a44456054e1527f8c6986322735b09d22d44c8ba9e10bca42f8605f32862231bd52aab8fb265369580008c54444a2220015681884ab8a9a532869110272b02a70a93fc634c319139c334aab613a45a, 0x5b68859a0301a8be9582ad84a54d6c2e2a6917615431a651121a44d8989d13f9f41e067d1845a8c6984e5c648669ccb608d88085cac45f4b6144b31a9948f81b597c1da089f33bd07a4446d1010ec4d9e83b62b4639ea822, 0x8de9bc6d000560ab646c37a6c91c67c2a8631113a26330317e42a3011a000270180772ed609e811879d902c95f33c6871c2578662a43211f2c543eb0f29ecdd01cb515a61049af565cc007e322380c8c54aec5c2b9c9caeb, 0x902585442aa2f927654ab61b4000be23090aa3946c782f800123c314c70a956c5f8d91dd1e26f4d8a365546f90aaa94449912ca2867c4c2f8000ad4ac4b0a4a359610009694a46f2b40014728d8f056000460230a3a2fc6c, 0x4de7bc00482a6c67c0012886f11e26a7819f1184b11e18693082c312f8000942b055a2346d44789a9e067c4612c47861a4c20b0c44680099313698905162dfc8280011aab523c2a86298c6d2532b12151846c4789bd3646f, 0x48f0a93a45a4b088418a508660c40048f9429cd10800560ab44697c48f0aa18a2191b4d867c448989d12645a670234002478547bc4b48b91e33e222744e716a5227844200123c314c70a92644c63e33e9019f460a223646f, 0x441380c2b055a0c698b0687d136262484990c4188000441380c03b976b04f408c3cec8164af99e3438e12bc331521908f962a1f58794f66e80e5a8ad30824d73b001f8c889caeb560ab446c268810d92609691633e2244d, 0x9e3438e12bc331521908f962a1f58794f66e80e5a8ad30824d73b001f8c889caeb560ab41888d86a25a458cf4ff136152470620009411e1862352644c86d4c46797ca6c7be4688d000bf21899920b4d523d36a630ec46800]
private def c_0_1 : List Nat := [0x11b0d226d3648cb769ad1da3f48234a298549fd3446f510a3a42a290014d9232dda6a9221f27f4fd18a1fa882f921931a338e28a40051b8e50b51a97c0010d44b24619f134468000441380c03b976b04f408c3cec8164af9, 0x5795219087d1f2c3d8a98429ecdd018936012d5739281f82b5911395d6060270220622348f0c345346e98b1f19e91a9053686f11c8299f8548bd442829071be3b27854aaad37a634991b24f2939529554bc6003000156ab0, 0x4aaa5e3001b0000ee5dac19792f67a50103130064502a062451450b15632865d0f58cbc28306d0d606d66adb58eb45960931200bc15b41632cfccd8fa66cbdcc9818000ac15683b976b04f408c3cec8164af99e2708cc50e, 0x5140ac002b055a9380dc344534da2624c5f90c69a999036001272b055b46e98b1f19f4829b19f91aa2237aa555606cf7c4704493143476036002234364f00880046291b1bd37a8248c8be23c838ec9e131a4c8d927949ca9, 0x4811f8480004c90d5238fd09c8852d2588b4138002500631808c28d8ee1380027e8c2a3636a6e555200188000370d556ab012c33e26a478882362648b8550c53fa744c71692c2211b4940c0c870572154ec7705e00243c36, 0x55b0d246d1ba62c7e99520a6806d40a8085518a3348348a91d31b0388e8f53546c530a565623b8811653d02f000ac15681b86a25a4588d19f1322244d05e9513204e84d0c0481184608d13f47590ca2a4781b00117e3626c, 0x27a3556308f666b21854bc97b3d280d021913056681f188ac15684e5022ec46c3760c2bd232478b442d9c04e000a04eb1e17542340027f560ab40dc8584a54d6c5345114ca2227409c8862d2b809c00247ca44e6138002b0, 0xa651b23bc4489b1311e28a0569d139c7d4da2ae4c8ca000aad554ae1560001dcbb44e355632da5022ec46c377e4c19232473570ce203293442440003b976b040c100a8c34d65886578254659353102b4c218562889c562ee, 0x9fe302610772ed6081820151869acb10caf0c40ad3086158a22726ac54fa4bc97b3d280d0219032c562ee27a256608d559cba4722e324ebf56308f666b216683061407d7f8c4560ab5101ba12206e42c255b14d23229e, 0xa04320720cb5dc4f44acc15fe355672e324ebf4cbac65b41f9732d011eccd920fb1aeb216683061407d620c4560ab4b226109c880dd0ca12206e429535b119144431867088288366ba36a201ac2dafc82700044e689948da, 0x11eccd642cd06007d7f8c4560ab6090893ee13a8dae28891340da745022ec46ba960c8d5234318b51319c1b84a08804884e0009fe3003b976b040c100a8c34d658865786205698430ac511393562a7d0562e99792f67a501, 0x158bb89e8d558c23d99ac8982b340f8c4560138ed9d790aa045dbaa09c0001dcbb582060805463102b4c2b0a9792f67a501308c51138d35964d6810c83aa2195e3153e89fc658ac5dc4f44acc11aab39748e45c649d7eac6, 0x6152f25ecf4a03408644c159a07c622b055aa045d88d4d66421bb0615e8c1232478bf0c62d263216ce1711365980ac448000772ed60818201518c40ad30ac2a5e4bd9e9404c231444e34d65935a04320eaa7f10caf04a8cb, 0x5c54d218a61a651e23244489b13139a744aa8c22d09157096e54c6c478138004a451526553c7d95a8f04880009d1bd55a7f8c00ee5dac1030402a30d35962195e0951964d4c40ad3086158a227158bb89e8d558c23d99ac8, 0xac15684e855188a981b5c8c1923a3186f11e26a804ed46c7c0cf45c9163349da808f5355374c74ee3653d5314fc44a3b9592554a84e001198114404fd1a12b250942224002b055a9fe3004e8deaac4481b90b094a9ad8, 0x92cae11e4a905e0001784e51d1893f83b976b040c100a8c34d65886578254659353102b4c218562889c562ee27a3556308f666b21854bc97b3d280d021913056681f188ac156a811762361bb0615e91d2345a30242d9c089, 0x3e0b884480051c951582ad037094a9ad85c54d231d324fe9fa224418c8b96452574aca362d4a44f0138002b055a0bc2728e8c51bd3fa685562240dc252a6b61715348bb18e992618891363c4642b09d12aa305369ce5245a, 0x5d23917fab055ab91830ca2a691c589c84c82d8e739e19400183227882a021bae54fd0a08c45f4c8b8a9a53288895d39c5a8b8ce0d1220374ca4650000772ed60900a8c25465a7f3e8755408bb8510ddd523439517e06264, 0x5b09193243788f13540276a372224eb324ae9a91dc6c52aa5e564ab5561380002f09ca392a03b976b040c100a8c34d65886578254659353102b4c218562889c562ee27a3556308f666b21854bc97b3d280d021913056681f, 0x4c709d352808d8a314fc9151320e43a7e8d124d28089000a3817a540772ed6081820151865ac83102b4c2b0a1a6b2c434bc97b3d28098462889c9ad021902b17713d57825660acd03e35563315188ac15684e112b9065306, 0x8ff0991d8f900032979b109591fd5c2754c909a4624688f09d40a6a9231b15828c9209fa4529646716c650004b098e518c4194002562b34769a6364468b491e13a7650311d462899103100025a5729de1546247a91d82c47, 0x1105234274ed11d44a8c9103e40027550116a13a46194000650f95668ed34c264b098e2d0c48d891e13a7650311d44c88906a7e43a7e926a9d28480188002562b84b09d47cc6b84c9912344784ea253546c1f20012c275, 0x39b4829a01b4c89385b28150120d9926a1131b24ea57189105238b1390e78270005609191dc4752aa5e564ab55631000089188224000c45688f535c4a854992360ca8823e52348c84e9da23ab05192424427e91510d198c4, 0x48c8ee4ec474aea56560f900091c589c873c3100002f4a80ee5dac1030402a30d35962195e0951964d4c40ad3086158a227158bb89e8d558c23d99ac86152f25ecf4a03408644c159a07d582ad51c13a1a48da374c58fd32, 0x5571801dcbb582060805461a6b2c432bc12a32c9a98815a610c2b1444e2b17713d1aab1847b33590c2a5e4bd9e9406810c8982b340fab055b0d246d1ba62c7e992824dc73690534036991270b65011b2464831891047cb27, 0x1964d4c40ad3086158a227158bb89e8d558c23d99ac86152f25ecf4a03408644c159a07d582ad5b006d3224e16c739830c448d0de23c4d4dca013b51b63f1b24ed204ae3e91db271c238400495958a547d00005e9502746d, 0x12a32c9a98815a610c2b1444e2b17713d1aab1847b33590c2a5e4bd9e9406810c8982b340fab055b0de26d1ba634c8e6d340369905b2801891048280005e950274608da3e53327f5560ee5dac1030402a30d35962195e095, 0x5bac1a9a24e1fa0012a4608da0c93f27f48e8c07ec730363f400443882951582ad5c8a02494674406e86d4301fb11885a5c4ae2ac7e800a3747634d1fa404d8000e105e950274601f29fc1dcbb582060805461a6b2c432bc, 0xa648c22244c4af16885c929125615528a15725a3aa5c4791f41780056124a448ab520560002544c91cd40058216d75431668ea42c002ad03709571534a650d2222544af18d3fa7e8c923d2b0ab8daa3946c8a216001568fd, 0xa8c620568cb590ac156cbc97b3d28098430a34d8a2cb44e2b0431355d2bb95e50227a254640d59823916d2c659cb357fae324e35d7ead032e1f97302f4a813a3046d1f29fd3f16b4cc384829361fa9902a153a691ce20add, 0x1b3419658865780c17c0d75a8c609f0ad43e5f5f384e0000ee5dac1030402a30cb5906205682f274b196a2bb57825447abd6667a8f4b0a984c359d07d59a0c16b0f744eb2d673281ac6f97eada2700bc0003b976b040c100, 0x603918c2f8154bfc1fa181aec496a13c2dec511383e40a8763bc8a4fc6ba1a3f8496928d14492811493e45609c1f5572a69412ad5c03e0012893c2b89232815787d00028c6c07b0d40684082a05e290452c80d829967042, 0x8650e52528d88913455a568b61f5282a68fc320004448689c85580007c1101f0001463603507b03431d1ba4884e9156a81c8d80ca3142d5b81b436506102109632da2a44fc150a61144f81e4f110007c592cb59c2b55e54a, 0x5933c5852f915a7087f4b557823c6b0000d431c3d81a108b356290004340d640e80d6b9d6dad727634c0006a18e1ec0d0d858a704422da5901ad6dad72761097390003c2100023749109d22ad50391b01942d8c498a45236, 0x5ea2a57630f1a8c54a7afa5ce5480e46285b1de4527e868fe125a4a344672249408a4ff53e4565061f43297b6ca384000a303431d6692658a24880503592be49f31d43a0e2453774fc671fc0380000689b8a6054290801e8, 0x1c28d94d9b3864dddfe8164fc74e1cbcd4945d6220ab9109593645b9569e0708001461ec350c70349151ba485aa0f8424271240856405a59ab148050327cc8505126592be4d69e71d01059d8383d0c2c6b31d1a6b68e0323, 0x8925022927c8acab9534a0956ae0108000d41ec0d0a318e0f8422cd58a248805033d079d858d663a34d6d1c06463a010af55904f820b3b152bb1878d462a53d7d24884e49964af935ac850505a46e9156a81c8d80ca16838, 0x18e8dd22a485ab18a168c84fd0d12583e58a248804270391b01908459a498108d3a06c74f41e7592b216d13e1acc8474315616c3d7aaf90b470020a0a1a853cd6b23676be854aec432fe01c0e1344670b74327fb24525283, 0x108b347fa6226f18c5b0385ba0fa9ad3612800298c3b07c0000d2c512440053ac914d3c4422bc1d14389f04165880d800d32a40b58112759a4dc45108162dec1c0000340f96289220008678894a06b34108000d41ec0d0a3, 0x4971593102184e4163628b0faa255748891ca00828001ee3e521aa80faab87eca0958ae082800572aea500fd0011fa55a5c1f20015326c9223dc0048a46ca2a1c8e100006962892201242488181900000d2c512440053cf1, 0x27c1059620326ec285432a592299800d32a40b5810e661c49c452e78931492b4448ac92c82aba52e1a485c6c55c194bdaa689eda0840b1304dee560b624c1a40023d4871f09300092328d3c90b0008de3124848b0b52b444, 0x5131d223a4c16c9d81c44526a00213a508eea7544c7488f1352627652eab2501050008dd2442748b0b410c62128a02440c81c298a32c320d2940348000349221924585ab144910014f3c4422cd46f1887fa623d0af07450e, 0xa684e80001a85ab144910014f3c4422cd1fe4d49bc274982d89c03886911525a762811589c0000350b56289220029e7888459a3fc9bc274982d81c30688a92d3b25a88f15944a738ef295281380000685393758b09e3ba9d, 0x8f898c9a80052f25e4ca9d26a002364274de3200001a58a248800a79e22116682146e92213a4585b189310ff128a0232c8819038434a3620a4d49c13a24d2712147c4d51b144c472a6a5d4aa4b9565011dc550d20016ec2b, 0x592299800d32a40b5810e661cb68452e72728da3c2612711da32a9d2e8160b6b6327000213a8185a986318c84de9412643591c8f40c28b88ea5d3d9359532952c2934ad2622aa3f2700009aca9956ae09a80026b1b12ec7e, 0x5ac087330e5b4229739392710c930c632b09412645291ca2c9c0002a51da32a9d2e8160b6b632b00003d8c70342496290014f3c6872480d28dd22c2d04309d408948de32030a433d02115e0e827c1059620326ec285432a, 0x49511226a5651716e4816430200213c2d8931492b28b8ad240b21810009e14bca22c80003d8c70342496290014f3c6872480d28dd22c2d04309d408948de320309e8108af07413e082cb1019376142a1952c914cc0069952, 0x450229739395eac2c6b18551723a4816450e160b6c5690cd8d2b2172e12953a3f88761d81c39a1666e0004448691353a268a6c61545ca3a6b2392c2dd50e64254c9451e66c0023d54b128c8000036abe4718500109e16981, 0x2186051b1a2336928dc4474f65900c4a394a9700c000920590b20001461ec0d0c784ea0616a618c62496290014f3c6870613d02115e0e827c1059620326ec285432a592299800d32a40b5810e661c79d9d8435bcb68e0317, 0x1280621947846c0600007b18e0689c09258a40053cf1a1c92034a3748b0b410c27502252378c80c290cf40845783a09f04165880c9bb0a150ca9648a660034ca902d604399871e767610d6f20a5b4229739395f298631958, 0x59c1086c82aa0cb2c432bc060be06bad46304f856a122d0f889c0004c518c34add07d4d69b0940001ec350a3a0c2045213f114b200f86c1b24f8150a65962195e0301164dd321ce16c310348000428dd2442748b0b434a81, 0x8c08dcdc00048e1a63e2654c50b4cd8005ba0fa9ad36302000518d80f61a8408a4114b20360a659c1086c82aa0cb2c432bc060be06bad46304f94fa1c2ec4e216a618651e11b13800028c6c07b0d4068408a4114b20360a6, 0x27ac7a8dc244fe754fa4288c06fa221364e69a0e0c6f53e728004429128d8e080003428c3d86a18e0a880506196b20532cb10caf0c40ad642b341830a03eb9c362ce1ca3917f8855c635d6a13d63c254f01fb8266f800428, 0x8c10a0eba378c49912942b21693e32afc4f249a5626d4772723529b45f1c4f48008550e9291d70000685187b0d431e13c374a4ac015100a0c32d640a65962195e18815ac856683061407d7386c59c394722ff10ab8c6bad4, 0x90c9a5470005f8a851fc7a5560028dc27912a112a2638571c118a8e00146e1bc274a4728eb9e98c4a3114a854a898e15c70462728002fc8e27dd2a000a374768fc275c548131c715f87dd14800913109199f700146e1227e, 0x4c91894fc608da9995e80084f0dcf4c9389546d474629149914242b8e11a550abd45ea594544657a0028dc624c90ae2547149f28d2e4648faba91eabd00110a8dc2484ea394fa9e8c11b639a664c699234c7a8ccaad42498, 0x4fe756140b25a30ae319c8176e80e500084eaf68dc244ff0a22546046eb321ba634c893632c768de9a234a8391c2edd01c888a9653ac569469cd449c15a20028dc2426cb89342648deb300051b8490de139e957a4d971229, 0x84e8dd688bb8c698d3224d8ecbf237c8e45e9a16b283928b60002fca370911da3d8f50a9342d60004a0589086fab440001a1461ec3551b84829815100311419658cb15a2196430a642af1668950d807d6308f66672a252bd, 0x1a8518c755a0a8f39e85933c6872f93846615e5485e846c783153f67d1e32e40013248d91b00146e1243784f1295ea7f1e10a230237598b6215a634c893632c7686b1152ca758ad28d39a89382af40046085146e12437, 0x39479cf42c99e343985b0f614be4e10d4330af2a42f462a53d7d33712680d7aae76022147e322272bad5ea525ca75cf4c625188a542a544c70ae382313940028dd1da3f0921bc2714c9fd724445c5481662734c6951462e5, 0x5c5481662684c71c5464ae5f87dd33ae500109e1ba52a37090ebc62518af514a7e8511811babd00109e1b9d74a5188f4a6351946e122858d295133aa295caf40051b856b8918a858e07a40001a0d428c63d1b86f09c5302a, 0x88a9653ac5b946aad534ad5da001342a195caf40006a1460683d8c739546e1243714c0a9582bd4feb9572100311419658cb15a2196430a642af0ea8fe37c0c03601f3e8b6973b1e2724f56a0cb00146e8ed1f8490de13936, 0x3be23d7fb3310ab8c6b9275a8bf49eb1e3e904cfb2ee4c699126c658ed1ea471ab4d2bc24c2ab4db1087f000362a75f82f000146e1227f85718ce40bb740bb80051b8492953fc288951811bacc57aab215a6349b1963d48e, 0xf61a863ac814c0a87f1e73d0b2678af93846615e5481fc0005181a0d41ec63ac8a370913fc6039432e52c278511291bacc57b1a54daac86e29815100311419658ad1642187f30a5780c03601f3aa25472ac65b4b39738e4, 0x2760005186a0f606863c2786e72865aed894298152c81fcc857a3151c680660af93ecb183606b5b6b5ce013b644b9c7e1985be620568fe00031c5182a642bd18a8e340346e120f084e9fe1446046eb305308f5b0c00fb000, 0x18f0a104acb69ed4c7703a55706cd422f8e80e80051b44e68904bf555600232c7a5569b6212290004ed5651b8490de13c2b4c89363144e51c8dd3f4603ec00213ae24c91889dc288c08dc9d80026d46e1227e4cc8a636a9f, 0x5fe65d6d07e5cc2155fb2c5a00fc7f51b8490de13c288c08de312640a849a31cae5428a634c7949e5994d9735d524651c8a4b69d42cc568b6a3d214a023a0e86691021ed702f3556ac1901d0009924408800099233466800, 0x89546e124270749f9474629149914246954299a5747c47a0e8000c70341ec350a339432e5282a9e2402830a6596218c40ad642b34452c861407d5e0301ca77d5609526e23d99c4a3901b1802f85ce35d6a18462849d7e8e4, 0x92a5a472800992338670001461ec63c6053f1be142368c2910e02db0d64e46a4658eca754497490c63535c988d4908d3c7e6e88fcbf84f04b1317e36675e9286e8556a8394004c9212374004c91ba1900008a1fc72865ca5, 0x49e1458849a53a5d1b01690009a135c792120003d8c703428e1446046d1854fa8ba0c18454aec272bace02db0dab346a2bc406c047e0435f51bd340e54c693c2896642318e483746c22ed358732985d23e39578a890673e3, 0x75eec8f7106210f1a2891b0160005187b18f10a1bc27152bb0e02db5f341880198384af049ae72721b566a0396a3517d4288c07052206146ca7cd90e54c87c631bbe1fe3be15aab2584264e2428f85a63f2fc47e3940006b, 0x5786619ba0396acb904853352995858935eac047e322380c8c54aec5c2b9c9caeb01672e9a2615bab45b581020cf40afc3149f132289fc236f1805800146514663bf20c002648cc19800063a514cb0ad713f542602d278ed, 0x20c000638a303499415100118b257ccf13307095e1e73d0c3e8706d59abd18a94f66e24d738d4396985e810620c000638a30340aa83100118b257cc423ce7a1878d49e270a8706d59abd18a94f5f509e1ba518706892230a, 0xa7912cb480003428c6382aa0c400462c95f279cf430f1a93c4e150e0dab357a31529ebe8d1244614af0cc3374072d5972090a66a532b0b126bd5808fc644701918a95d8dae188102be419faa138c28d919c718ec40cfcbc4, 0x4b3158c2261a6a95630d374490993aca257b4e96bc6f8ec9a121a899572595300b000a79152d70014e69dabd0008d919c768d6bcd1fc8148725d4f22a44800063a44412c55faafc4271851b2338e31d8819f978861000531, 0x18e0685182aa0c400462c95f3108f39e861e352789c2a1c1b566af462a53d7d1d384f0dd85b0a330cdd972bc126bd501b346023f1911c0646190fa0e54a30e0d1244352995739395d72d45d98d01698d269065a2b7622969, 0x344fd47280003428c63c420c80aa831003a70de13cf1118b257c9c2a1c1b566af43d0c28f3b0f1a8c54a7abc330cdd01b011f8c88e03236692d449af55f4cb9859f41ca6a528c38412910d100b91c93632261426fd405800, 0x1324680d000031dfabb21de418000c703428c1550620074e1bc271187a1854f1592be4e150e0dab355e1983cec3d7a31529ecdd01cb51a8be9974420163961446046c7064529f01600063a65352946344384c284d04a44, 0x5d8b6c944b545614508b477b6040afba188c2792e25b94b158911d17010705109e00132491122000b8922c2b5f889117c6a5b0c423d2df00146e8ed1fa551c290d23a4b4a2932d80011ad79a6d8f927121a240013246f8df, 0x3307095e1e73d0c3e8706d59abd18a94f66e24d7392c5ea3517d07313c278000c703428c3507b055418801e73d0c3c6a4f1118b257c9c2a1c1b566af462a53d5e19866e80d80b3465c24d7ab0a1f8c88e0323152b847330b, 0x3d0c3e7888c592be4e150e0dab357a31529eaf0cc337406cd2142428f874185b2e126bd5850d46023f1911c06462a57615f88c96e2b1d12bae5947bd82e2e75ec8b522a002649151440006381a1460aa83100118b257ccf1, 0x165b03232e126bd4e0323152b8585ae7272bad6d843856b89688b121026c8312c346ed1fb8d01be3ce48adf0a227a372424ce2e23e46947aba8511157b63bc4cb446a21184f00018e28c0d02aa0c400e9c603b0992319e7, 0x1a037d2d84606f159a22573a2265ecbdf2e20dc0007b18e0685182aa0c400e9c608508d8462c95f279cf430f1a93c4e150e0dab357a31529ebe8d130a5786619ba036023f19133484f0dceba378c49923198d4a49165aa0a, 0xa1c1b566af462a53d9b8935ce74e1446046f1887f86461435101b011f8c899a2648c66357d1a2a68b74843b2258c2c9caeb1628d92296c65cbd4e0323152bb170adb96a10e374744849b63e47e47aba828a2f23313223351, 0xc8c2d970935ea701918a95d8b85739395d6be8d109ea683fd6ead121026dd912c346ed1fb8f39220dc514a34f329506a4a7b7130af83700095d2f4561440003d8c714606a4882aa0c400462c95f33c4cc1c257879cf430f, 0x4eb15a2da8f9405b0db8377ae6886f9125a2ed03b03a000068638a3055418804f1118b257c9c2a1c1b566af43d0c28f3b0f1a8c54a7abc330cdd01b011f8c899a1d384f0a2304373ae8de312648c66352924596a8280596c, 0x1fc4ece54a53ec0e86c8a4200b24532c803c7a1852f9384b349babc11f2d420b2c150c58e02db05ac08f3b0f1a8bd18a94f5f42b5801082f4bd55651b8490de13c288c08de312648c649a572a18d28a54da4f91524651a5b, 0xa370913f4629149492f4938acab1422728d3121332368da2e00051b8490de13c444e875c9d89e00146e1242711472865c4a94a3f89d9f60749f94748a8c4a113246954299a5747c47a0e8000c70f61a85181a05432e2508a, 0xd41ee8da5e8ac0a89b8b1114b20534f1200622832cb1482b443054614af00f9e512a23c1833363c720ff3a38122d411b471de00213c373ae8de2148a46c32c0042786e75e8dc244fd1085c28e926a30f4a854a898c5c000, 0x8ac32d39c5b46d27133c791de364521003ce7a16481e614be4541c2578b3447af4244c025ab16250420208ad414701c033b06eb6d918b51e71963d26916a0003507b03d46e1bc2749f2450b85168f068080f300028c0d0c7, 0x8c693d2dca25411f255b100140028dc244ff1bc7f1098c6418000f3a3709131a644b31bd342d694c3f80051b8571512c8f30001a80d0a30f631c1d51b8490de13937114b205302a3ae2c45c4288c08de312644a497a31926, 0x13c00298c5488b4ce9a24d86e9222bc284aa0e80043784f46c1d09e0150ad3224d86b1153b9d717118a1446046e0280003aa370921bc2716a9fd3a4608ac9795caba20ca7234a6801498d26afc8fe3f51daa09520280000a, 0x53e8de362638fc95528c248709c8830001020a817a3d48eb555aa6f33709e1bc3d4a29a2141b88c11f00528b4c62d4e0c768fd1953a2734daa9a52caa946a3549498170002144278ac2789323d4b32985a8005ba0ea9a259, 0x5249464bc4846f1896ac8e5022eceb3a025800123a3d26b1595bab695a41a311152584180012c276a3e4a49553a4b000497932a749d8008d925947c6d4ab1ea3ca6325800134434544a865291500091c9ac5688e8c635497, 0x5371e0e50001b01ec3501a1462041550627c2b45208a5901b0a90d914cb2c432bc060c601fb1259c1097c0d70b65b5ae9710001ec350a3957418408a427e2296401f0d83649f02a14cb2c432bc06022c9ba584c893635c7e, 0x12ae81999c83ec0006c07b0d428e55a4747a4d623d061022909f88a59007c360d927c0a8532cb10caf01808b3904dc58ace084be06bad42a51b09646a8f88c5491684a29963146b932b55278519209d4b8c3d4d11e64b261, 0xa0c2045213f114b200f86c1b24f8150a65962195e0301167209b8b184e834960bb8d51f143a5191c8a4000a348f4189f8813d10f4fb20d0001ec350a3034229641370542c49f0a648e402832cb1482b44330a5787540f88f, 0x92e7280001a1463603d86a95691c408a4114b20360a659c1086c82aa0cb2c432bc060be06bad427c2b4a931807ec496aa2950216d4745d92e960bb28b8d617d44b639205b51480053aa1e4cc8e516a380007b0d428d23ad5, 0x91d6ac285ad13623a4985b1e52cadf00091d6aa518d90b613a8b49298540c8586920118a9d4e8aaa3c49594aa416b0008ad29d5c2290010b63d4794c67280023d33641a549ca20c0011e99b48e4d6239ca4531894fa31, 0x5ee00130a519011a15527394abc0002ac92729539a9084926124a708c0bb8000a31b01ec350810540bc5208a5901b0532ce084366832cb10caf0182f81aeb518c13e4b30b613a7690a860b784e89aab249ca54e095a402ed, 0x60abf4002638d118921a428febf52b4ae52325159cad92ca617e8004c71a22b4444b292a5348f60abf40043d84f0dcebadda694d53224da6d4de314452d312d5ea59529158dc27e8851a125256926ac2272378da90d214ae, 0x8909c94d2998acc0e2ec6a47ac1527a5b6212b17e80088509d31c303ef1ad1fa3b95496581800560a3649afe0010f613c373af188dc27e8d11097ba318db1cd3326349b1d57ec303ee8cd4648692692a22272890aaa4c23d, 0x4b728d768001463603d86a1020a817a471482296406c14cb38210d9a0cb2c432bc060be06bad46304f96fc624631aa4a291538bb623aee26d0d1784605fa860b784e5be0017bc3d84f0dcebc624626e13f2fd196a7e44afe, 0x8ea8bd4543088c90d212fb60800118c6d8acbb63aa2f86115521a425f6c0c0043d4fd0dc65afe517121392978acbf80043d4fc32e13c375fa94a49c4214499244afe8909ca2b44449519176c303ef1ad79a3f8fabf80024f, 0x2de13a26c47558a4e49ca592c9c14849b5be00213afd1450dd292645ef0f4eba7e88524d7f46d8e699918c8a6069c98224f5db28d84448554aa256a5c52ca423247d92ac417f0004869097dcae4b91923eaea61000118c6d, 0x10caf0182f81aeb518c13e0d31e531257850b557f2182de13a26aac927295382568fac0c000a31b01ec350810540bd238a4114b20360a659c1086cd065962195e0305f035d6a31827c8a56f8698d51e531257850b557f218, 0x2d60006c07b0d428d818810540bd238a4114b20360a659c1086cd065962195e0305f035d6a31827d18918c94522a7177136869135784285fa5ad0c04e2d6000518d80f61a84082a05e91c5208a5901b0532ce084366832cb, 0xf40003d86a03431c5180a5fd1821423619709e1b9d7370bf61e88a5902981550606e400369e73d0b26789d861ebe46a16c384f595e2cd19cbd07fb1529e528f83c13b0001239ca1020a817adf94cc0cb5ad5850b5924c4d, 0x940a924b1d81ac1b4360541b2b695dace9e2af0c409511e0c2618ad982ccd8f3185f02a80f9cd3907c09391d0fc64cd5d4a5ceb41812e61c877cea0d707e5997fba1818b509e07a28c09cb9b14774d71049100bd06daa839, 0x628f3d04959836f501ca0b1bd011dd82336adb01c80018e1a83d8a303509e1b80a5fa948512fe85118065a4f217295321d75ee498dc49195c9b64d22f898ab12529d5db16d2147c87a99e31ca34eb15815137162229640a6, 0x3709b64d22f4851f127c638c04dc452c814c0a86b06d0d836565ada576b3a78abc310254478309862b660b3363cc617c0aa03e734e41f024e4803f1933566c6a52e75a0c09730e43be7506b83f2ccbfe062d43444f0a3027, 0x14c8bd4ec4c0f4a3e4b039a0c0dc8006d3ce7a164cf103cc2d87b0a5f2b9d7a96c2f42a0e13d7578b34e488f5e83fd804b562c42020a0a380ced6db2342e14454c1a5d8040b33447982641c80018e1a83d8a303499214126, 0x5e92d58b0414147019db2342e1e854aec0f400108bdb2bf1322324a4b69e652c564ae1e80006a03428c3d8c784e0297ea6486e75d7bafe850498dc25249f246300cb14442e5726d9350f533ca55db16e2b02a26e2c4452c8, 0x576b3a78abc310254184c315b3058f2f815407ce69f024e6accf54a5a0c08721d45ff030429a804eafdb484b0720003d86a03428c63937114b205302aa0c400369e73d0b267881e616c3d852f95ea5b0b28a8384af16688f, 0x134d144d000035004989b07d0f960195c134e509000046d2712126d8fc1e8000c70d41ec052fe85118065c275fa992318a286e9497bc3d3ae229640a605493d76c9121716e52a360731d12544c0f43583686c0a836565ada, 0x310254478309862b660b3363cc617c0aa03e734e41f024e1f8c9d4a5cf045682e61c87506b83f0d06097fba0818b504293c3765198a2232408144d3ea2b8f3cb13e97a282ceec1d1340010709a8302680020e80905c11942, 0x304da0988004c89952925e95d1291ea438f8480000c70d41ec5181a014bfa1446084f0dceb9b85fa9917b9261960e63287a14527136cac4f31262dc7e8c68912902a26e2c61e88a5902986b06d0d836565ada576b3a78abc, 0x4a49918520a380b6d878d45f4cba48ca38989b52da750d060a3f46b486aa8dda2352a8be351d07b45e1ecb6805218e501b71c0ed1e41891ed02a033cb2820a4001c251e6f24b37a0c618c0001a49e194bdaa78fc90e56068, 0x384af0f39e861eb357a31529ecdc49ae761435101b011f8c88e02db616cb97ab23152bb0eb9d38511811bc624a448098a674c918d228645c2cd25ac443a27c81482900028c3d8c703475d22c4446f188902f9384b348418d, 0x1440dd850fc644cd23198d4a402d85b2e126bd4e0323152bb16dcb5086b9d7d45b2404c648ca34da96c341828fc90cdd8294945e9b404f698118243796f4670d23b20520003d8c703428c155062013c68706d118b257c998]
private def c_0_2 : List Nat := [0x380c8c54aec5b6b9c14a738ad1112510b2631ba3ea8a47aba8148000f631c5181a055418804f1118b257c9c2a1c1b566c2786e75cf39e861e3517a31529eaf0cc337406c04e9c288c08de31264a68b74840643e23fddf245, 0x96a10db4050028d89ec95b1bee35a68100280003d8c703428e1382aa0c400e9c288c10dceba378c49929a2dd48a28a31a5201679cf430b61f3c4462c95f270a8706d59abd18a94f65c6615e337126bd5850d4406c047e322, 0xab2723ec7c366874b28142685c9ef899420fecceb7a6f2140233440280003d8c71460681550620079cf430b61f3c4462c95f270a8706d59abd18a94f65c6615e337126bd5850d4406c047e322380c8c54aec5b61ad73939, 0x8929cc5d10b8ac93c3297b8cad940a23d4871f0058000341ec518c78929e62ac444c94d16e82aa0c4027888c592be4e150e0dab347faf43d0c28f3b0f1a8c54a7abc330cdd01b011f8c88e02db96a24d73afa65d2b136a3b, 0x340de13c37055418801d3851180eba378c4949322453d0c28464f1592be4e150e0dab355e1983cec3d7a31529ecdd01cb541402cb6064616cb849af51a8c047e322380c8c54aec5ce4e575adba682896ead11624204d829, 0x9e207987b0a5f2bd46a0a8384af16688f5e83fd804b562cc5484041414700f814f658ced6db235f410d0ba2305a1a0ddc1a604628081c6224d3968bbe1ec1d9d934b348fedbd0143e409a03014001324710140001ec638a3, 0x42ec097641a1cc70deb41e2e05d4a63d78d7035369c995d1113980b0001a80d0a30f631c052fe85118213c373ae6e17ea645ee498658398ca1ea318a287a4dc452c814c0aa4e26d8fd2b13cc5b135418059000da79cf42c9, 0xf631c0d014014bf81cc6585118065c275fa9921b9d75ee498dc0a24a50f49b88a59029815506016400209e73d0b267881e658c1d9db0b61ec297caf544e8746a16c150828e1315644af0f814f38023d80b345b6c8c168a9, 0x1ec6381a7fc89c6b8301541b16d1d724c9cd3c90b42d15a2acac2f6194cf26d4771aa3e47d02e81a009b4266db1f50472c6d880b80018e069fd98f34ada5b882302f012028ee416eb9f49012c6ec1ea14902e000350a3, 0x114b205302a0163585686d0d81506cb0a642b2d6d2bb59d3c40f9cd5795297389511e0c0721d4666c798c2f8154bfce41f01f649c3f193356214d9c0c5a0c09732bf28c09cf9b4044e875ff01795c99d36a158011f8dd80b, 0x2800055a475aa7284093e56ead92a80b4f52b5380140d292e354a54632294249692aa740a0008c51a118a4a92924d428140000683507b14631c052fe8c00514d8398cb0a065c275fa9921b9d75ee49a319b814494a1e937, 0x624b38212f81aea4917c465f81941343d50216cb6b6404c0013427492ca6e3c49b4aca9e528260009463642d84ea2d24a6150325e1948053aa1c0bc8791e9b41180047ea9e260170008f52390656490cb5c4887005253229, 0x5f035d6a24788e5f62b02f336b540a0238506e23047c5171b131a4d8ca09813a68928a6e4c26d383219408230010d21ea83503208138001b01ec3501a1471d84082aa0c4f8568a4114b20361521b2299658865780c18c03f, 0x27e290452c803e1b06c93e14cb2c432bc06022ce413716311e2b0234df09e1ea514e90a0dc4608f8a2c96263382a9a3b4654e69b651c5b5248da4c02300028c6c07b0d42045208a5901b0532ce084364155065962195e030, 0x1482296406c14cb38210d9a0cb2c432bc060be06bad46304f856a1f2faa2e3602304d1595d225306fa41480051eadd5b49694a9a15643404c00123ad585049921a3d95208d2c8230001ec350a31020a817ca933691d6ad06, 0x4d00a40023d48eb56144604860a626c4750608d4bca952609e4a26804600123ad58c10a014c4d5591491b0810540be23c374f7294930b80291b24da630468fe32ab68aa9e0118001463603d86a03491d6ac601702041502f, 0x90b1d97e22f0460014e03908e000ed1f98240e4002475aa0a41ba5185b09d24a615031121a4329012153a01750f29647a7306e0012382947ab561bc4d50292642c2485a8c54ea684cb1da3ca6306e00145c4d492a0e12469, 0x27e2296401f0d83649f02a14cb2c432bc06022c9b8c33c2e88240001461ec350c747a91d6a881148364452c8055418532cb10caf01831e12a4fcf402f170050118378d899528c3789aa0524c244d0754fa4968f211d41a63, 0x4aa1a0002865248be230640003603d86a03428c4082aa0c4f8568a4114b20361521b2299658865780c18c03f624b397c0fb08435d4085b91c9355711d9205b4b8be009e3c5a98630008c51bc850a00003d86a147418408a4, 0x8d85a12eca94b21923b4870a25c4358001463603d86a48eb5411c384868f64b8811482296406c14cb38210d9055419658865780c17c0d75a8c609f1374245a031c3d41a9a05dc8e49aaba3cc904c31f63226d93219254ca6, 0x8d41923b0512e21e9344249069854dc781180024b4795369863c07a00091c6423d5aa08e1c24333725c342310d61ac000a31b01ec35497102290452c80d8299670421b20aa832cb10caf0182f81aeb50a943788ea0537c8e, 0x2d01ad1b88c0c70f5069c14d07d05dc8e49aaba3cc904c26b23ec784da874d9a9b7c4fc24a94b0c60005187b0d4360210811482296406c14cb386c82aa0cb2c432bc060be06bad41905a16a95286f11d40a6f4bb23a54a59, 0x9012391fa6d50f19223a4c0441ac000c71b01ec350a30348f523ad50470e12199b1020aa8313e15a2996588627e0f05208a59007cf454a1c8bfd5e0301541b0a90d96300fd8913c628b38212f81aeb50cbb2b63c4dc64212, 0x126e4326d0d0000518d80f61a91ea475aa08e1c2433362045208a5901b0532ce084364155065962195e0305f035d6a1520c64e09dc97462a763b4870d65a0342630a30dc460630005c54088c000b5616c274c2a0537c32, 0x55419658865780c17c0d75a84f8569526300fd890508df1d91ea4350d18831a6f92e16c0a4654b25b6361760bed8c0a0000a11bd228638ca0500a00048f11e1ba4537118237c7647a9bd21a860292a54b86846ca2a29014, 0x14691e23c378714189f8811482296401f0d83649f02a14cb2c432bc06022ce41371621200a4904f128e512ba02800123c370d29300a2815011980a00003428c6c07b0d493123c4786e914348811482296406c14cb38210d9, 0x1c8bfd5e0301541b0a90d96300fd8913c62889e1bc4d88e05247276502a02500488c5242332254628dcdc26390f0b530a55865205049a2484fee4b9bd4d5286362a154ea56538140008f52199b8c48c51bc970900003d86a, 0x1aeb509f0ad2a4c601fb121f616d414900a05b42fc608c61a526c6f190870bb2877c8d8c7885d6a616c002470c71bd32a6285a17c0007b0d428c0d0c787091434a471024f81550615a2996588627e0f05208a59007cf454a, 0x85b11e26a7649711648a4c1180024849105e1740007b18e060222dc0da0851ba4884e91616a811291bc641388c660411c8e02816c2d8000343605187b0d4204530a4114b20362ce1b20aa832cb10caf0182f823aab923842, 0xd223049c6ca0c4fc4082a16407ce688a0d8b185b39e022b684013e15aaf0180aa34cc78f80a659c1097c0d75a85498c03f624b2caa4f1498194bdaa688ad692c25a2552b1f5a4338e7b207811000a2545c9012600213a80, 0x787a2a50e45fe65c3f12773edf0c6901772268002818cd18927a3146f1aa43a6a5131b04c80048e2049b82a84e93e32a658cc2ed0688c0000686c06a1461ec6382149109d22c2d0301116e06d46e16e3109450122131465, 0x5131b13546a3368bcd8a223010f04d07477237a07028296fa102a1d9151dcea1a80a5065b8836050000638a30f61a84088a5902928302a14cb2c4313e15aaf0180aa0d8b6940c883628bc6caf859c44c9f81f1167209b8b1, 0x18e3605187b0d40692288c132a0424081148364452c8055418532cb10caf0182f80d8b388993f03e4f8459c848e2b41e1e8a943917f8aa2a4c601fb12278c50210d75a865d9588557ec796d13749f0b5311cd3e06e230488, 0x412689210363711824e2361180003d86a1460686388127c0aa830ad14cb2c4313f078290452c803e7a2a50e45feaf0180aa0d85486cb1807ec489e31444e861414934fc6b9fc0360009152388c1320a232a654c50b414000, 0x128a002e8112740a0a9a4b88f221314521188da3e26a8d8a754ba958e92aca023b8aa0440007b0d428c0d24348b0dc4082aa0c4f8568a65962189f83c1482296401f3d1528722ff5780c05506c2a43658c03f6244f18a452, 0x48b0b6194778dca25212a788f13636a955432ae53a550300006387b49109d22c2d46e0840c0445b81b44082a0b7189310945011964405d0222300880020aa28460000f631d1b85b8c492122c2d042060222dc0da20415427, 0x4c318a192338ef1b94624247f11e26a955432ae53a5513200008a4884e91616c6d8c09b810a4a88913455a5656016c3e89400116e56a420b60021948048408400011490916168184c292a36c6089a0c944818000a2808a48, 0x1351b63026e0640844dab051918925c441569583e85b13400223c4d52a9e956ca2136001244275010d940c9148b0b5312618c50c919c778dca312123f88f1354aa499572413d09a00092213a80502916168189230d84a262, 0x5471b010cab52a3780009a13292213a8050204522c2d8db1812183253aa2639c4789b1493b2954f49084dc934fd0f119c9c930a605c4ac88a8ec4d80095928d518b8000ab525ca08cc9304d80049109d4028102291616c91, 0x52d154700004909161689b4c30ca13a8150098a3346213426408c4789a9d9248de5749562a2311c0932508e252ca563b8de0009162aa338dc9091fc979588f4710008d51d1352338d91554a8e000109d3b4a0498a1a3526a, 0x1c49fa4cc3487920d1fa85901245354978fa8c44d24c88a26c002585251784d00049109d402810229161689913426d312618d10c86f28955d1b23ba6a54c8ce1e0e09429da2b2551c525e55a9213200121a4290238800273, 0x531116504ac5408ee530de0000452442750026643c5e50322122c2d1369852e46d4869b81905b5312b9214494a02524889b0000452442750026643a4585a26d3146d4dc0844d8004910c808c2750026643c5e50322122c68, 0x88f1353d2ad9443c40009b02292213a8013321d40c8848b0b530c6d06437a48a8c88f1353d2ad9443780001149091616a6184ea014089991121e3683253d1cd372431371792824c1bc9582dca14ec378004448ad1553b27a, 0x85aa054009991121c4d8de8643d87e29e0431b64cc974c49aa344804fc8fe1e09900109d3702104200213a8090f17940c888d80c93549992ea9918c472749d9264451f800213c2d9223c5462b006528a36a554f51587b000, 0x34379628440dab706f000200378100de00008053820000068639004fc9145313e9e3438741e83ceb2420844108c297cb3b450828d6843432b79fc1a21bc0024446d93298930c684fd0ee1e23147725c4d80002292213a45, 0x380194169fa6f04c8d7b657de5207b0001461a86387b48a37a830811244fc150a61144dc9f0443d00f165ac815a5444301f636b68a92ce03223c180951c8ccd8c2f8154bfcc98fb3402159a83657e0b904b4006c0003d8c7, 0x596b205695110cc6ca92ce0601958c2f807e8606b8fb246c496a17b2def99b204e1e815daa8f40001ec6381a1ecb142206d5b83d8000c70f606a441000413c6870e85922984513e0882106985a5cebe420abc5b4548d6b2c, 0x46640400245490b544c81184f0b64445e13690c1902153c9422e98149923d3f43487920d428368931492b27c8aca607b25c9583d11d8fc13600250a564f929a502a01f8000518d80d41ec0d5061021084902a14c2289f044, 0x10a6899aabf05cd0113a097f00b800245490b544c81184f0b44d818203136291069260d93f43c13600125c628cca1482a9d8bb2092627e91e418000328da9863bc684669fa1e1050010b544aae06523e36a7e4c30f219477, 0x8a40ba49c8f496a1a3146890c98519c6d8aa90c192424aca625701800028c3507b18e9153f0dea0c2044913f0542984513727c110f403c596b205695110c07d8dada2a4b380c88f06025472333630be0552ff3268607d9ac, 0x2722a016a030caca9813001ccc38b697b6c82540009b48a9216a89902309e16c4d030254174328a49280c00012a92810c688da9884a80092723d25c628d0a2130c5d8ea9304a80013692213c474f091626ad513204616818, 0x1329221389b030ab84ad061021084902a14c2289f044596b205695110cc6ca92ce06016032b185f00fc6bb122da5edb201800031c3d81a55c1f1628a72002984513727d3c6870e83d0b24208841a616973b0a658af16d152, 0x84a604358001320452442748b0b40c46090a98930c321c426d5728689b21e4ca494d91b14f4628df1d83581800092122c2d02318130c324c43884cc8584f0d64705049318a37c4d4de321472b006e26c000a31b01a83d81a, 0x3431c3d869040b142206d5b808000069200082789370882105b2cd0703fc10000490916168990d606008c6090a9886f2870a118a378c81bc00216a6284f11e26a499209e25125557528d444628de32152aa25272986f000, 0x8d09f88e80049091626c4785a26435901463174100de5aa06213a430640854c24a8a490a570f14f0972331060003c6518f1000915240de5ab0b44c86b02309e312620411b62e832042a7543c8889a92925c529260b880800, 0x24600122a481bcb540c10555f246168990d640518c5d04109e1946805c4800046c064a924b90600092122c2d1321ac80a318ba0806f2d503004613c474f40888346d92e9848ea3b8651a25149905ca548290500092530c34, 0x5304b0000de49109c08a4585a48130c6d4dc90c828990d640518c5d040b5491906030abe48a4205d24d564444ac16e57298254001572af92291e3123146e6e22ec6d49a9ba169234f49e2511230011582dab64ad28a34279, 0xb553f43449514a24a564f91583e82255aa824890b4f2ae6538fc4764040024848b0b44c86b030046138de5aa40518c5d04041557906240986369234dc4a89644987295885c5653037800243490915562aa8889582dcae, 0x2309e16a618da90d37032484416224564949e81148f06cab6504a2570418002560b72b94c2578c4414002454903784dad585a2643581802309e192618da9b8191018722512549188913455a560b61f53c12c9471892b894, 0x8e89f81743c9108bc0c00048a9216a8118c51a11ba7e05d0f2332632748c64bc744768ce4c81800092122c2d84e0444c8180d63784dad512841810c6d4c518a342314fc0ba41434922a1408800128915240de136b540c099, 0x95c95a2224a49724c4a00048a9216a81103090d370e2484989320a28dd1f65713a46d1cd188948c8a017529d45ea5a1e4554cca424b0180008c522a485aa9f81743c9108bc4a00048a9216a8110309893246d2748dd1b48a, 0x2751cd1789400006130c6d4849b921a45490b54088948c42652b1050b72b95ca919552593343449524e50a888e720931b0512800231261889159254931328c54413a88a9644c8008e698e334755009e243455466264000a2, 0x49eab8172804f0256564551e88eccd8fc06c0009d27e87922117c6a4771fa562705f60b800245490b540c09446e8da3148a4fc0ba1a43c49492c1b01800006130a45490b54088944fc0ba1a43c4940d925c628cca1531c83, 0x48a1f1628a72002989f4f1a1c3a0f41e7592105852f96768a1051ad432875fc3fd338378002704db1fa5625b4f316c4d80045f26936a3b8fa2640047d8f89c04a0005ab1893213a4fd0d1258a24c492a294492809f085c56, 0x278c5113a5d85a98930a558c50c918a3741268a3a4877f6a28deca120a0021c24548e2049b82a0d205082c274c71985da0d0d200034a4548ea04244628cc8c51b9b84c721e16a894c31b2194814d490a4b90500006863a7e, 0x342045208a5901b0532ce084364155065962195e0305f035d6a31827c2b53519b444601f51060000685187b0d431c408a41b22296402aa0c299658865780c18c13e44a915238ad27e0f00f9e8a943917f8aa0d85481fb12, 0x48a91c408a4114b20360a659c1086c82aa0cb2c432bc060be06bad46304f83482886f13623a811fa9d8244a044a60c829b88c11963148852e41a3625b9584822aa2f4771a81400051eada4b4ae942a84900001463603d86a, 0x5da4180001a1461ec350c71024fa138a41b22296402aa0c299658865780c18c2124ca2b49f83c03e7a2a50e45fe2a83615207ec489e3148d1109309aa5564140008126e0a85da0d0d200248028050000518d80f61aa47438, 0x4cb1891b88127c2906c88a5900aa830a65962195e030630849228ad27e0f00f9e8a943917f8aa0d85481fb12278c50834564e716d559aa90290933c978d24d982a8552298e52c74508418002658c43f52eca04b31a8f4b05, 0x35cff49000048f2381428086e4801400091d0e122a471024fa13c3d0d212005a658c48c51b90520c4812eca04b2ae2354a260a93c900004ca98640c8e8711592aa7394116d2149760a93e484a24ea4800001a1461ec350c7, 0x1144f82228d596b20569518a42198d952060c601fa18624138b684e0001ec350a303431c4093e055418568a65962189f83c1482296401f3d1528722ff5780c05506c2a43658c03f6244f18a22746c874d9c2f8520a13f219, 0x1482296406c14cb38210d9055419658865780c17c0d75a84f8569526300fd891664b72b251a5054f1f6372a35084823016f4f52813b4256bb1911d8584fd0f06f0001463603507b034915242d51bd41840842124480150a6, 0x26c9594846492ca014ea9e910378002848d32592529d53d1f6322ea2460021a424a689296ec7d8c90a518a805d50f1199200011b5218814909156a93e0169f885c345151d5278de88e3780001a1463603d86a55912922881, 0x2748c440a485aa4f805c6d1bc9c1212b1853228902e28d2a106f00049511226a568b6bb63aa8a45e0889000010292122ad527c02e36a6e4871cc6f49c936a786f0008da90e570814909156a93e0169ba398de24099891c44, 0xf6045322808ba9f9245061022482a13f0542984513e0891481e2cb5902b4a8a4f10c07d8dada2a51d40c8300b0390552ff3586c442b7657e1802a0000f61a9242451022906c88a5909942a264274378510ef0a800239a45, 0x24c9fa1a2808ba2644dc6e95c42d3cc55170a40270540f8255628a78a44005308a26e4fa78d0e1d07a0f3ac908221069ae7614c3d9633b578b68a91391505e816a034327019530262ec007321e61cf98b684e00028c350c7, 0x8cd1fd252808a512435a4d4ac9f13c9018ad1544a8f44763f0270002751cd188360009153f4340309216a8118c4989320a24964e89303612813a1e49105c8ed27cac88e96c1700018e1ec5181a022915242d58c49904a13a, 0x630be01fa1842435d892d42cc5bdf082e0000693287c58a29c800a69e3439648840b414d7c9ad352dc84d80046f1994006b46215121a3d92e264004818fe9b42a00005c8dd22a7e868061242d50231b521a7006c99131c81, 0x4900601742948b0e5254444ad16c55c4d86898408a378da0d921a6e4cc9352cca0258aaa4b4ae522138000a31b01a83d81a48a9216a81105c13932a6113226e83081084248150a61144f8222cb5902b4a888663654967030, 0x4f497a570f9476bf01125009c0022b45b56c3e51dafc4a09725104e0009151b83605c00122a485aa0440c02e8730a530a4a88913455a568b613a3148a4c82892913a24d2b84ca8d0fa38553c9a0300009d2618e64804c800, 0x2470da49a4f50cab623a7a4ed28004800030045322e248a4e89352a8489fa8ed1f490b542746d4cd1a54252187324e91a424a511d2f4ae5214a69384e00006008a645c49149d1268489f9242365370e634aac4cca863e04e, 0x42435d6a16f2d0f840480048a0621227e490b54088098c48dc1746d4c69b9334668d24d940285926a124323153d0fe4da42012001228188489f9242d50229909d1265c40ba4504e0130a6322365011b639c884dc99921233, 0x1d01059daf544e34d6d1c06462a576307273180309581320003f93709c0004187f49091405c620126e00c0001463603507b034915242d50220253289ba0c204210920542984513e088b2d640ad2a22198dace060c617c218, 0x45ea764d8de91e9354344704426c00017494378002d58730a52544489a958c2a4d8b72392ca8b04d2a41300018e20c08a45848b317e2ab4d10e61fc695088be4309b0001ec6399610655c3f8a337e400f41e76161f06b4f1, 0x61f1bd21c7e8ec9be304789361a13697f1362606f1655f88fd17c3f0d0000abb9572c2e46f0005846fc4187b18e1fcab8112013c43e0d35b469c421e71d01059d8435bcb257ca634dea0521a4848a26c35a3d04c8da30c86, 0x536874babe47bea74b29451992584d9fd7863bc00498936a746f00099247c4d8000341ec639961066fcab87f146915240185aa6e1408118c698c4cc652013c47404160e7a0f3b0b0f83599daf544e34d6d1c06462a57616d, 0x536874d997592c9a04d9fd8690921dc821628f5178264da85c77bfd0ecd20080466e8d1812bc219836dca8988207705f45289293427a966c9118bd825000a285f3a117c002648db1b60006388314689d8a94f1a81ad1e8de, 0x37e915240185aa6e237a43022a0631a638fd1963b26f8c01f0800411ad3c4741e83ceb259630767621069b0a616c3d7aaf908689d66abc5b4548540d45bcb3d8a88f38069c9c85805aca8a7b236042a4732ec2da26434236, 0x30b54dc46f48718008a818c698e32c7e04b418492cb27e2b4220863d0c6c1831e0281ac1f4355989a0ea9f449b1a623a831e69ed2ca7837ca3e51ca95460500002391c05126814000068cb0832ae1386386a0f6b085187f, 0x84e2996e83aa694d531a4da6d4de32c768fc5a625a7557b4e9724a353b2595303e000804f80ff77c098001b88deb749d06b0754d531a4da6f1da32c7e2d29d55ed3a53b259532a9946094000a358420cab9bf18e1fd22a48, 0x146028660f04ff1821443784e4dc4502a5a24985da4d91ca2ce0a7309e13c004284864a09b88a0542ec5cc634c693632c7e86a9b45890847b2a8852597012b45a17e72c13c0043d27c02c0527f3711bd340b54e90a121c37, 0x9e000518c727c8a115b2414cbe4451370542a18b32a328b9c9e8ada0c400f3b3b380c8d7a8a95d802e1e8f0600cb13fc6085002a1bc273711bd340b54e80f96892609e2ec4e24d77d238f72b0517088e0a204e72941f000, 0x11e80580128456c905431665465056d0620079d9daf9114b9c9eb2c8c10a13a44a560b90fe48e78c2ec7a84f53e45ce0b872d89cc5fc5c734368990680009d218a7f8c10a237c764d09ad17c945371e24c2568b88fd2147e, 0x60439a3042886f09d31a4d863194344568889657244a1fa7fd45866372ab0ef1c18a72850ba0934457d3cb6f020f4e0d14d1a05ee0a3b17e66301f00014631e1bc2749a98c5300a4fe4f9143153e83c0130d429ebe815137, 0x2ae1fc3e1009e27a04203e07c0003d86a18e0685182a26eaf047b0a27c8a18aa010170f4fa08a5902b68306d59a2980527f1e00981f22b648be4543166546517393d20079d9d9c0646bd454aec61e350a7afa600cb16d82d, 0x3428d398810554189f0ad1482296406c2a4364532cb10caf01831807ec489f81f0787a2a50e45fe2155face084be06bc818e899d21499466182263602e925948a8494a180002ed0cc1a0002ba1faab988ca28fe96c33000, 0x48b0f44082aa0c4f8568a65962189f83c1482296401f3d1528722ff5780c05506c2a43658c03f6244f18a2ce084be06bad40d212005a654245a082c624628de35305622a90288688ac9ce2d8604c26a95581f0003603d86a, 0x10834d8784359a351678f05a20600007f022921228185aa6e237a430290de1e80a4d02d53a02524c0f81181f0280001443848a91e13c3749a07c284634cb18a3786303e0006c07b0d428c0d0c705091e1baae55f09d26c38, 0x48a0513213a05c4980c0098c118d40a808cb2202e8e149f11d2f25b4ed2b011c9c54f1492123f8f90f22aaa34e72840a00046ca2a290230006fc3f81a10628cab99609c4ea1e80b5ab18c348bb0f840020cf11d07a0f3b3b, 0x4e918c6a47a985284243d31c16c4930312b253a910460011db118ab28539818000068638094909161ea7e884b54089054ca1f2342c514e984800a627d3c6870e83ceb24208845f2cecd4843426aad6f00900055c08a48, 0x3800b591b02224b443a37206a08d2d82534510a2da79030001fa3b21da094004ac9441995bc56046000ab8114c605132c6248a4e918c6a0121411ba4890e17527c3788f1352ea5b4ec08e34474515149198e28792ac0c018, 0x4a0011eb050460003f81a0f620c519bf18eb08ab99609c0440a2658c4025242454c64e9188508d48f40c2804d30dd27a5103e1f0800410a73c4741e83ceb259633b10834d8530f5f210d13acd5b4549050d4352b7967908, 0x32c138418110289940c4668c48dc04a48462141404374a207c3e10008214e788e83d079d64b2c67621069b0a61ebe421a2759ab68a920a1a86a56f2cf3800b591b02224b443a37206a08e4ba438fe155ba99d376fd240a13, 0x45010cd4ade0551087282800031c41a4848a0441293a86e93622a598ad0f40a2650311982a27342716d5582a0000956ea45274920088144ca0623328087b0dd2696957b4de9aa5120a418140000fe0683d8a337e31d61157, 0x10610c240000fe3a0208000fe79c1f0000fe55e7883500020cdf84105c000df87f2ae0696108304a0452293a490051328188cca021ba4d2d30f56ec6246e0255ec97a6e90e9a8280f840020cf11d07a0f3ac9108c299daf9, 0x50a501506020a9b539cae054000df86d0c0000088144ca06233009490248c882e06a0f960041108ced69048352b782a854054984150001246441a88405c1041f33b090b78ab1251ceb01694378841542a8001063942a800, 0x37e2a8478002ae6580c8190006fc1803000055c2708f1140003f83c078000271572a8218000832ae2b4408000f631d6d06c00028e830680006fc360630009212281104a4e80a2650311994043749b1152cc5687b18a3fb05, 0x102219399950787ae2d88a06006599b1811e264c98a60fcbfd7313c1d22a9348b5050a50430004db2b5532a99462d40046b9569563d2fc14e99d199aa8dc2a80008318eaac5380009c1f83f000106848530000fe3904c800, 0x289940c4665010f41293a86e93622a598ac024430554e60a93ac624d22d41429405000041a0a172000df8530a60001524349091408825274051328188cca021ba4d88a9662b27587b188220600c60d4342c320a6483613f, 0x48a06012c66274a021bc3d49b1152ca758ac0a921886124154c882e0a69cc1a95607cb0020c5b1084959dad2172120d4ade3440a2558aa4aa2f8680d98380400c0000f631db50d900020d078d00001fcf20be00091524011, 0x4d72985f0004ea8a655a550d200122a48030a061e8280d20a83e02e06a5581f04110834c2ab3b59a218240f059e2a81500009c658abad1154000518d410c0000d30f0aa0003f9f6054000271571760a00001401204532a48, 0x55c3840001148a0a89d2630289957e4264c22d42a0db000915240185030f40a0114869ac6826d1b42d45f4aa4e62d40028187b0dd3ba754b31585aa7316a001359098fa9846d0005030f53426b3941a45f4a94aa34000268, 0x1d11ea9aa55a6f2ad5e89a16a0011faa695a3a00047f95c8fc728000229141513a4c6051328b51cb1fc5a800022051328b58de9200c28186e94522c3d4d29b640a611c29de572738ac3cd2ca318d4394004aa4be9e6514a0, 0x3eea247480086f17a481f751236c000b50229141513a4c6051240185030dd288094cb1fe35a431a109a481f75123400024848a0441513a030a061ba4d88a9662b2772d298d6e8144a30f404a654e716c6d8b592039521a68, 0x1fcea8ed00055c590b2000138ab8c118200144a9e8ec3a4002818849de1ba3f1b69d5348e99472895b0e595aaa46d8005031091fc371d0a9874c761daa7a44a904a925930a689023a4002bd9314dd485358e23b400437, 0x16b1080a01148a0a89d2634ca0261ec374a2b7526c452d29662b0d01b6bf130c6146d099348e292f4d69bd3a4ea956512a61d32593446f1820a0340925864fc592ca0787ac768191de3d4e20b2000659d48f5000659d00ef, 0x86f0f52882a5ba4e931a4d88a5a52cc5616b108680db5f909930d354aa9d534c611c54de5123692f4e9530e992c9a2378b20f8644170352ac0f8208841a61559dacd10c120782cf1de0600004e32c55d150ef00006140a48, 0x676b4930acd0d839c5c8860906a63247d8f03c0e01b75bcb3d368b22102a90b87616a6886849992aa6c0f80045e190704a98b697468000764fd1fbbb41d62d4000c76462c8001965ea0a80001401204532a4848a06140828, 0x4ba966548e900028cb60e0000659738db00028d858d60001fc6b0b500094626c525582a80001802802408a654909161bc3d4a323926aae2751764805004a07e3787c3220b921a6847a0d4ab03e5801063c8841a64942a82a, 0x47a9bc680d00001f05a9912ac0f86b02e06a1059d82a24a39c6986c3802c854aec1081216f0db272b01691a90aa380a90534ca3a62ec794c31e0684762ccd742c4870f46cc30b741a0000df8610c2000df8580b000126c47]
private def c_0_3 : List Nat := [0x3083bc0001802802408a654909145548e1a10a61fa610a009637a434d08f63c8e91a00000c014012915240111552386813a0d63ad26c471a000079a594e71607580003005004a454900445548e03e994280258de17d21a68, 0x1ce000828e991c94623a5d4b32a4828004cb1763ca618fb1e11b10091c40623c5655c956484a94da1924c9050009749aca94da1924390100094524c4d2000007ac798c89847a8004ca98c748ef91c92528c4d1ea00041ac2, 0x988418002d327e2d440aca0787acc38191ea2657f9aa14e414000834263d4000d003e0600a009022995242450a00963785f4869a11ea6f0f8644170352ac0f96004165821092b3b5a4655668e70906a4fa8f05bc6887a905, 0xb098012a00055c270a81500003f8a3642498004768f08cc9180011c539022d320a1a08519105c0f08b83e0826a42ab3b10c47c7aafa14e480000a329e47c0007f18eb08abcc122e000341060f8b34850000f6b0863883, 0x8d23bd19a678dc3bc0003c24c4d07810327e8089a8e3110804fc937110001613c426e000ab888110000ab8e31c60016138826a0003f8a35e84d0002a3498a1a3593300031d9113200006987131000b098112c0006fc1682d, 0x20c65445126150ca89507c22e34ca902e082cb01692c1cc4c4af88623ebe8d1132380c5c6d939676050d48b94910d5329201c43a40f80946f214998c11de176342172daf745c8002ae1742e800408238a72fc1107d078471, 0x3a35c869db0fc29d6a07225a62dd338e467186373844ce33a3487200028c670ce0006597193400020c560ac000b096713300031d920ef000658aa8e20008116988e29c045228e727498c0c06b5f83408503c0d06441f055, 0x88f159572559212a5368649321900007f3962e40008e29cb4c0c01401204532a451a039c9d06b4c6bf09012346e2e64293f16a205650c12ac0f0220600c67ac7118732a3bc361522660645608a0602984cabf268ccc47aff, 0x822e62ec648fa418850d33524942ab2c676654a90a810c47c16848114ca97d12c59e398841310c88d94d9b36e81180b0616981e8662a119d14a2497555ca6641ca24f20240001a7aa338000a3198330002611d31f480101, 0x8b607c001008909752ac560300013080985f4d123d328644022425d4ab1580a000a37090088005a65390208e48a920088144ca0240c01f0e50d21243b4c24002802591d1bc2fc784868f53787c3220b8298e916a0d4ab03e, 0x49a9f12aca40c8a865424147d1fc28000902906404ad4b2190005318a91622bab60be0000a2634c30a53100948e0618f8cf03e94524c37a400954099f4631be3b23a4dea764b05000118a33231501208128008910e12ea7c, 0x48f4c43585f0050d124c488709f12ac490c89c1508724b129d1f26d8d92a11923552ea4e4446f92e9ac0a0000e49063623246b1d8390008df1fd1aa3e8d81c8000144c30a5310094c61429885f00a00a1a25949313a24438, 0x4c498404a47a621ae1a2498909562a0500e50f22aa750a000123d318a80261c44889c4e9262588a0140280000a11be40a3547e0ca3bcac466a6a4c8500009063648046a8fe314a74faa8a518500009893080985205028432, 0x4634ba3146fa5e321378ce5272a066000a6129867000a4a025402818811893d231173251350cc001496540b9000142138144c498404c488711412aa7a50511e2b462a628c51748250120d44c6c4d52511ca3a9021e800014, 0xa654829a5351991646848b33e8c63146f504322202874f111c3d0008b309d4028188119a1b4834b033a360324d52a46800052aa26238ce0001e924c3463f48291524a634ca9a5350a109d31255a4b49e94d2ba583324599f, 0x5049ea314478ac8b86648250120d19c77518a264885000109e1a53163f48066482500a06464838c48ce3bc6e5123391ca3f88f2514c23d95839c005314628be3146f4749be4ac8047e3300005084e9880487a4930d298b1f, 0x8aa9d474800a634ca9a26319918a37c788ec8e91ea2d928a764b4844de330000cc84d4c5172310f520a3fc814d28e64a0cc00048c3d47f9028fc66000a628c51723a47b2503d000028989308090a109c3d0e74931221c255, 0x4832a1591089084b54e27527119a4ba6b0280013a89a27000091a9c4832a15912d92e9ad79c684669f2374a45424b40028552928d4346b47e4b63727c5092489680095b2955392d000a0140c662100023fc8147e40400426, 0x1d2002310e987b2111a8e900042012c3b1d2000088140130c2141230a0a7d4e48450442012c3b0a000080c6d8ea9c519c688dc9c028000012985310140a03321a01849291e244380d71389d25d4aa93531c541d248d1a901, 0x4671253e296956034004340120440a42801a142148e928318a3329c0a91b55aab24e11b9424494f8a42542598af2991e80d0004b54e46d4e29c2409410011be3c2715371b49680002205004c308503a56aa829088c91ac76, 0x6584c8a905a05a700289456e4520d1bf128a0000d35e28a000df8510a2000519650b4000df85a0a0000ab82f05e0021a0090220521400d4c70b923c3d5ab18a340364622514fa9c8bb1d11ea6a5012064b43c9069c150a3b, 0x3906a0b33355a9020b79422a2f3c7718d76e44c0001a7c25440001a6245340007f3985300008343052c001bf07e0fc0007f3c05240014e408b4c4724f9221a08310a0f86441705032a0f09311707c104fd8a81a66b42a8db, 0x8912ac7c82f4b729248a4f28a0016988e40853931811028026174624631754042849f2441794527e2d440aca2ac0f0a48440c018cf58e230e6547786c2a44cc0c8ac1140c0fd83f296264a62bf268ccc4794d5fe0746b913, 0x4dd0ed18945930544aa4562a20013f2709052b64c2902a80013d259890a82534aa5205440023d4771fca280086804406a4a0120521426385c91e1ead58c40d918a9f539176352804d50f24b23b22711d3d44828aa8089800, 0x2205004c30868035254288c4a7142c6d8ea0da49a702a291caa1559369051f47f2a200119c490be9f1482964b3121504a894e8f8aa8004648d63b1540010d00880d49444c74c6250b24c04814850a7236a7006d0c21e908, 0x27c00249a4a8c918614a80467178a88008fd1f11d9130010d0048110290a006a4a2270c0749515aaa09239542b055644c9b4e11b63f28347f12224a7c01a00217430850a6e36c754665561c9550009051f47f2b0000898e9, 0x48e28a142d586892e1ec302a244d372702ab121564a5216a80ad95c1291a8a022f94d1d549a9b92c56c0023d4771ae562962b800223c56280a404a496476a263595b0004f93e4ad2aa0003f93e27c0016a93e4f509c05a5d, 0x3220b8280b506a5581f0411a63582a82a1b6cb19d86c2a41689c82d380145aeb172dc2a57615b000024088148500353242e48eb561ec344970c089a6e2a29c0adc9b0391d639a2f2a20014f81c038000068110280253242e, 0x5010f24422f2b600169a648d4044512d587b0d125a4a927294a027c2169722b44849f1655045245f29a442762b61a04913f102b28319eb07861cca9520322b018058132afc47aff096680d615c2b60003d8c76da5700007c, 0x5ab26cb2a708f85a652a7c21693e23a5b8b32ad1d965000ab150c4892c4f947c562d200004c2885c91d6ac6d06c9c2451650000714ec732c600249c61494588001510120440a42801a992172475ab0f63e46a46256c4a464, 0x4dca80b2ca65265940023d4772b0b60000130ba144741291b918a3d9112693696b0000461a00d4960240a4284c90b923ad52c45445143d2c65953747c47a9a959c5d9588bd2dc3c88e9e527ca58a0ab0b48000130a217247, 0x1450a16ac344965a4b596c466a592dc5b2ca0021a43c2d72953e2798b25ac002ac515140b58009270a55628a467140b48002a203408814012992172471450a16ac3d86892cb11692d692a529404f89722b4488b25b23e46a, 0x9272953e25c8b25b0510000220500480d4c90b8ada3d2a291c514285ab0f61a24b2ca5ae1e2808bb19118c9a4d89b4aacae8b29e4aa80047a91cb623b4b726a23a3149f17648a802d6000ad9652a20340881401299217247, 0x2a20021a43d1450c8048110290a16a9518d80ca3b8f78daa6d19c835010ee412318c52681023d8f8554000090220bd25aaf8c513942a8c4631de4123350120ca8800868024088148500353224b85c91d6a8a22a256caaa4a, 0x7f05bc000834125ac002c2794594002d327e2d440aca07818cf598732a5480c8ac0601604cabf11ebfc259a0358570ad8008710a1249550010f61a0110122880a432850b54a89550391b5374804e0ac51fc938c25a64aa84, 0x56e8da30c6e8f08fd48a9f9051dd4a22f8d720d3195b8c61a08310a0f86441705332a0f0931172440f82088a3fc2a0699650aa36d9633b264ca8a908623e4e41696b3801617d12c62e688732172de4c4971666ba160000c7, 0x496abe152d55032382c00088e5462b43d8680461d44a5aaa055ba578770ccaa8588c1214b2a4945f23a43aae9445c2408c84de93656c644f21600023f485264b80008c121524a8791c5940020429cb4c470118685561da57, 0x8ae9d8b9000868044aa8092a292e152818765c4b880002255404c2a8669ee2502f91c5c51b47850aa22411710000262502f91d0ce154852228be379232e064137c7d90098cb88008751293d9510010f61a01188e5442c02f, 0xb05c56aa7a2f098925c3a01228a24172864081564932e825236a3b038a0e55c774f08ce418580009ea1a01185403631468012052241724625d236976038a72364824d45e00046d952a0d3b4822ec001372709005d00006b, 0x5aa5b6290951e85f40008e29c044ad86820c4283e19105c6541e12622e0f82088a15034c2a8db658cec951326545482d02d2f0700963171cc81d089312da57ded96d00020d0c9780011f235032540a4e531710010f61a011, 0x290a03e19105c2d41a95607c1048310a1a64946b0551b6cb19d9952061b0a90a80b40b4fd1781147019512c62e5fc7310c40e844988382be2d1c9bdb2d40e00004e1682d0002c278e5fc0004e2ae2c4588004ed0d008a4a, 0x84eb540e0208c42c52b4564f80e03409227e205650633d65581e18732a5480c8ac1140c04c94c57eccc47aff18812cd01ae1685a8ae057070000df8570ae0003d86a6925a80004e32c55c620c4000238a723116309c04811, 0x9269f22410b14509cb6171041189189760649c01c01c9311d519a898a40e000009022052142d586892a49ca52162892b27c891158b8a4c04118918c27064a807e4944ec5f41c4525123d07b03800053969809022052140a2, 0x8d80c93546d8baa0d17c831620014c1639342c4004270120440a4288cd178101632260c82b800868045250090290a16ac9314509e52a7c4ad158b90384b89e23345e04058c8983207000008c344952952b456012052142d5, 0xae2c655ca947615c00038868045250090290a16a8a2064a814c462280080b8ca74762c40000902228a13972070ae624434494052142d59269e2488574b9285260b19532a93805700002408814850b54514278688f51d8b1, 0x95c9a91fc7c9589601c0000120440a42807015c9f2b78ac0e000038868045250090290a16ac9314509c2bc478ac95d2b4628b6a447496d92320d570e8513286360325292ae412584d51f02b8000131201c0a284e0455c972, 0xb00e02bc2a5030ec08a615ab1821a0b104ea0d17c8304e0024749055c2c40043402292a1ea4b2805462b05700002408814850b54514278689281c02f4971223113e50b11e2b0e955ea315ba5689d286360328b68c554c82, 0x810a72d311c0461a05807015e152d52aa9861e95b0d04188507c3220b8ca83c24c45c1f0411142a0698d60aa0a86db2c6764a89932a2a42188f85a05a5ace02fa258c5cd10e642e5bc9892e0ec57dcabdb1302600043d, 0x4e00140c8e4f644517c6f8ec9bd31a4c8d85905a000022161308380af0a96ac3d50318e1dc60868555254478ac6152b44a8a6add1b02713121a47a2f16809c000b449a2d0002871911b23795a4d8a914e4959532a9588b4, 0x130000cb38116c0016994e050a049f8b55945582b9eb32a160451d66662600019674a1600007f39a15c0004e2ae2d81c0008680461e8584c29281c057854b55409558c10ee318272a20bcc2c8e8a48d85a4861311964824c, 0x9309852547e47c8fe24c534f8959514a99509647b000502044aaa348bf21131a9c5371be44c784d6985254988ca9b63f2425631252b27994e3a40029c53f2106200011c538142814c80e04c1062146547f88a2544a08a0b6, 0x9072515112e89528d2095b4eb2023c45722aa648a8004952952e15b0009dd3ec5725c0009d24c0221ad408c4868a0d4dc488f09f547a974951512c4a355f2924927c1f80006246f04e9189d43402317e4200d4c6a6e44c78, 0x356da42680037e1342680029c810472d30d0428c882e0784988b83e08258cd90556762188f9645f45a8d716d00031dfe96a00020d0e96400020d0d16300004413a460d6a046213a8683a637a6b4e23d91a2328ec98d260fc, 0xb4c0882748c1ac9d09850231237a6b8683a48aa7188a3d93ba3446513a3b02f558a2d41a634b112a52c4f92520d20a7c9568fe4c4802da4fc5a8815940f0319eb09a61cca86c2a406456030132afc47aff0a4164d31a0, 0x3d60644caff10261c08a7c2f1290b524a3671e0b88005a62d43186c594204ca83011e04413a460d66ac9f83c3d60644caff30e2b15f9520944ea1a02f558a2e52c924f21665195c4986822791500020d0e0f60006fc2504a, 0x2209d2306b5023109d0984688ca274761f83f00008e5a62d56508132a0c0478630d81107784d02209d2306b5023109d0988692111a2321ec5549747690698cd59158911394ba872e319e4924a22a000472d35944fc1e0b5, 0x1bc0021a01104e9183593a1311e1252613ad1bd3582850317e4480d4c71da3f23e1bc9b51fba489f14c59a4d11a2cc0019611a2340008d3d42340004e1662cc0001104e91835a811884e84c29b8f09848c0fc1f80021a283, 0x659c38b30005396981104e9183593a130a046246f0510d09f8b5102b28ab03c0c67acc39950d85480c8ac1140c02509957eccc4781d0fc4554dc784c25307e45f9122cd31a718ca554d58591bc5703786f0001ec35348, 0x1a98cd3c762322cc3bc454ee4e12cc4a5442f52b28f9492883297b6b4194001bf0ca194004a894e8f85e8000ee0a140a4d17a3786e8df76c454c6877000659d51150001fc6f8df000659c48de0001385e8bd0001383b877, 0x50e0f43b8002ae138cb03d07a000270710e20004714e04e1bc851170d0644208db078418ca88a24c2a19512a0f834ca902e6580b4960e62625782501148c1ac8a1282644e42693a130a046246f0510d141a9b1f91e22fa4a, 0x24c45c1f0411142a0698551b6cb19d92a264ca8a902d250450e012c62e3989895e0cb2111a2320c26c8aac7690658c972632182d838b740661dc59c788ce5b426800494168adca349913a27a8b40f249ed96e16600017c4e, 0x1340882748c1ac9d0988688c94f4768de98d358610131293bc5456f2a538ab58c0986404332e0184000110d65553892e8db1280a061000238a72d302209d2306b274260142818683102686f0d04188507c3220b8ca83c, 0x56a556401700ee0008c46d4e21bc0004d02209d2306b27426140c348bf21006a6350b1bc32a618c11b53880d00048e198650001340882748c1ac9d0985021862fc8401a98e252778a8add48c6f4d72a538c604c248e19861, 0x4d725d38ab22ab25004a8516712a2a2911ba0014e285894a513bc851660004c46f8f09ae4ba712aa026198654661dd318770001340882748c1ac9d09886818406a3253d1be3b2630de05130c330ef2651f23f90018400271, 0x13013430a618c11b538c6f50321006c4a4eea462a0770001842681104e9183593a130a061a0771bb2046fc6d0290cc80a3f4c72662fa320c2002408111bf0a619a700286e06f800902405212632ab19d380df00004435c34, 0xc67acc39950d85480c8ac0601284cabf11ebfc2c9ab3405706f8000d64e84c2718de9dc972988a89012b4ad1ba0000882748c1ac9d09809a18530c608da9c637c34494a05382429244ba2500d5180340001104e9183593a, 0xc29863046d4e31be1a24a5028c86ec4a95c0bd42a8c9072493e4481be0f09311727e3f054163088210d0868264644699c007c104a90b267610103ade2de6b8068001068ac7e00029c2396981104e9183590a27e2d440aca, 0x4f4a6957ca49589702680004e9189d0110d6a044c04d0c29863046d4e31bc068a246b17c0680009a04430a618c10d12502748c4e83ba3201b1d61cc5389f1253e02f4989725100d000538472d301a04413a460d64e84c04d, 0xef1dd4dc8346617d2c4ac9569694d4620ee000138a28d88f92081148c1ae2fa80868024aa8320280349d24a09b1892594092715030a5a94a1dc0047e8da13648c9349818622ca54b0a6a5584d0009f07c8610000be2444e, 0x23326920c802624c4001314e04c40013a8db1f898a5895728d3e24c94b139561310011522bab651f2964aaa12620011f26d9004640013a4b495e2a0dd0000461a0092aa0505100d04e9189d06b8bf1b0192804828fa36c7e, 0x4e9180687746b1886ec344962880a0092aa8ca4406b5004c52549394a42c9d24c89e37c1e12622e4fc7e0a80d04c8c89c007c104590d60aa0a86db3b15285d03a110b4bb0af16e7b637c0049a0c329d5916d00002523467, 0x1ec5788238f2e22c07b0002ae2c05800032ce14b8800584ef07b00029c239698112144fc5a8815945582b8440c67acc39951de1b0a90191585e0450301ec2655fb3311ebfc0e87e3565a8d9878930e98c707800053847011, 0x5061e01e12622e3d89f8fc150110421b29381a0991911a67001f0412a42c99d84042e5916f16a35c09c0020411c5380483c24c45c7f93f1f82a071868264228f81913804a81f0411644a06b05505436d9633b152168f6aec, 0xa691cd6ea300f000250a7591ef80b70770009312c4a104e0021a01101a09e1d42a4960340014e11cb4c0682748c4e80886b868024510142aa1dd192358c52212583850037498a4a28124e52a7c4f3120b6a3e4da9a46fc75, 0x6b03fc0028050518c7b0004681e06f80037e1302600011c5381e13f0d06441f0d624c3f08b8416760a8541323802c854aec1b64e42a85a4970c508a4a8540bcaac50890a08b1a7d8b49701387755f2912dc5f0f0a5c3b800, 0x22e684220841a6548930fc3220f820b3b1504c8e00b2080b786b02a152bb19602d1b64e42a85a4970c5088e33f692a150df1ed17e4205150a3fdb5c6f2861cc8249242e5b9f00284d6e563e2710e6001279a37d84100001a, 0x5d8b783b9a10981cd318ff46846037a822c71bd4f28551920a490282285b8d70de2b827c0abcc83e4100a8000fe724820002ae27c4f80005f17e362805049be3048e8dea71444821fe0010208e29cb4c1e13f0d00443b84c, 0xb21dc4f8620001ec3534a13e000ab8bf0ee000df8620c4000ab8bc0e60010214e11cb4e1a01149403525c318550f01e12622e46c9f8fc15038c220840d04c8451911a67009503e082548591281ac1541533b1521010885a, 0x2144fcab2ca32a229998b53d60644c88130e2b15fc3402292806a4b8630a817c3c230a08398628de1bd38a3400627d1847c8ba9ac310008a11213ec5a4b809c4f8003d65254f2850c5208eb06200018ca928551818a49115, 0x4c63da422858de4e80a90a5944fc5a9eb0322657f8441de204c3a4a05e9c636c7c5368f152c899366b8bc26d0c21ce508bc17e688b786100020d040bf0011422424f4fb2922d2b817800224c394f83e4398005a6238a7015, 0x32a3bc361522660645608a0600fc4c94c57eccd7c08f29abfc0e8d7350cd56a0621fe98cb313a20e184aac6317e580eb0bc1c63b8a3bb379e6240a8000fe6f871800034f705e00029cb4c4701186892c3100d8790aa188ff, 0x1a3111a46f006a89184949049ac01800230a080893a0f08c06245d8d51bd358990003fe422631ec1880024b50a4b63c1558c08d8308005a6238a700d0230d125c318540be1e0152144fc5a881594558220600c67ac71187, 0x4808f24bc6f51038800230469214310004f69e22d06100003408c344970c61502f8780561ead55003da4718549911c1101500003408c344970c61543c02b0cc30862230a084ca638ce00e3686f4e12040a8000230d125c2a, 0x4ee9d62d0ff0010ee412301f200008c344960361e2858f0a12524925209e62a8ee0000461a24b02a9861980d8630a817c3c500a0a1d95591cabc30c470c438931c5d5111be3c26f54525a54284521290710008ef1b11b26f, 0x18630c000e29090f4088154c20361a24b8630aa1e2a24d72511829d27498e3390422a9d53ccaa25a00218c2a8b51193ba4c88a4540048392a9b4820000230d0aac3d4960361e43b01e18a422858f0a12522904f315407800, 0x8ab2924927901e00222ca0478956541320005381402f18622c2208416a6556688a2364a8989142620016138a262000a708e1860a01a9171aa644851921244fcca9eb11a0c04588b00020c4588b00031ccb0d51aa00027157, 0x9090f61a24b8540bc1412d8df2054f1311161104219559a2289511407a03c004a0262a864a132262002524924f84c4000e2022055308ee9090f61a24b8670a81780d87855407a3425b1be40a9e48525c988ff9404c92aaa1, 0x94c955484489532a9210ee00038a420030060007143d0220553080d86892e18c3c0063e496c6f902a622d25b52b19c8226d563264018001c50f4088154c30d125c2a01b0f0774841f23fc0780f000538078e2022055308ee, 0x5251747700001eabc7101102a98406c344970c417c3c0063f542c5a8f096d5c2848cf2853c80300038808c3449605530c33854034078031dcae15cc5a01e00130a4b05ea1637c78544a12490ee54a9ae504a191c9f077000, 0x1b0f21a2801fe9ae1ec8488b2811827d9291a9590e992e03c0000d8790d008a4b02a38a1e80f0063ba420f95184b637803000abd25a618670c61502f50b1be3c2a2552a6d424a84aaa425044895a3fd2148f4db26655a58, 0x11bc06c310071461d43c86804530a498671e007aae49911c9d0155009ae4246a4600540000d0071461d43c868046414641f2a1a422824de5564b23656526551a6d8fa0540000387403e472d55043e64200f00000e2543a, 0x1ec556302634992395645394323d1b2798ef1552b0e2000036188038950ea1e46f02a388748ee1f2054002801fe9ae421184e29f6548ee0000361e0038750c6378151c51456ac478c0ab94580f1d2002420f64de98e360e2, 0x8d49ad34c814852665589152c3a40001501b0c401c518950ea1e434022389400ff87b21062118132a7a36a7d4c693250445558a8250c944d28f24aca851295a494804e03880000d0071462543a8790d008c82528a7a42282, 0x4852047480002238930c338689240a80d86200e28c4a8750f1400ff87b2106229e1d29f52a9558a91548a00f90290a4ba6926526550a899432493c80f000ab9264748d49ad34c8148526448a962280025044855c9309d474, 0x1be1e08c27d890ab145ca49249e40a80001a00e28c4a8750f21a011862054712614930cc07c3b904a7a422822ab2395724c50d11e320e95348da372422089b550cab9489e4078001d31f52126d9323a40023c54725a4cab2, 0x1c4a1252279924388004894f32912546e128a851e4a81c4001312648bea08aac60120a0d2648e02a000068038a312a1d43c86804407a624af15a2a8151f3211410f62aa9904824c91cab013c8f4f203c000114c4a004c484, 0x2308c14127d8ba9912d1148ce92a4948f55c054001184f24115724c9490c1252844691ba36a70228002504a1558410002574c40547b4638ba9f4712ae1d2a4a502ac94323d3c81500117d27c758d6a6d534899369b474800, 0x8c04606229b9129e4714a14951b950ca69508f00a80055d291254748dca1936aa1935299358e20009f46f8df0004513c90455c38a520df5591206f80022838a490df5591208a00055d280822830f122474a9622800131015, 0x71462543c8680448a24a5084b63c2918ac4c88a00094d2a11e132000929422a18dc4b4000df4f297071464500450004928ce93c71000943291570df00003c068038a312a1d43c868045310dd4af15a2a8155003fc4c0df, 0x71462543a8790d0089141ff1754a29228050d30a5c1ed2921e8e94603a40001186803c0a91400712806c3c8743fe2ea942804ea18c518c89e6522ae49e03924c8e5aaa091845f286001252848f05000013a01a0561880f, 0x1a0561880f0071462543a8790d00893a1d3155489401331e1480df9483fd5724f8ba03924c8e5aaa091845f01c00008c3401e05401c4a01a3a62aa912810c628c3a8789852b0f69490f5278998be2640013a01a0561880f, 0x8aaa454847813200006c3c8680454028287723caa8624f31de2aa901d20000681586200e2880e49898c07c4a8750f21a01104e37e524551fea461dc8f8df1e14d8998bf1b1378990008c1449654e325e4ca3c4db2b44c800, 0x1b0f21a43d5aaa02474605063a40000d02b0c40726301e00e2543a8790d00889987ab5623c56500a455b8e98de3204c8002caa2d4fc481d23a4004328f08d87480001a056188038a20392626301f12a1d43c1323a471279, 0x1a00e28c4a868044078158620392606f25a50148c568aa9622293201c0000681586200e2880e49898c07c4a8750f21a011132984748f68be4613e9140df1bd48c5504e970378005068d224114000a014148e8c0a0c7b000, 0x50604524c608da9c4a8c3d01a0543c45f4bc96e37c5552205400434007128070fd558ae55d1042a30e806c3c02298e2fa988de95c4c45591e9e40a800006038a8c3d8940361e0118629892f2578602422aa3452b1d407800, 0x1580743c0000d428c2707b03a074000d45d2b10722f2192b1d7881d03a0015d2982288c03c45d8d498935c6f0de0000180e2a30f62500d8680447ea495071b40ac308631d52025e4af1b22aa9502a00001c3a869128070fd, 0x118236a711a8000a708e1320d48b8d51de644851523243f0530bf0840fdfb14d1644acc30bc5a8580648001b0108210005a6110421a912413029b6b1320016994e11c684d103522e354779912146487e09227eca17f9eb, 0x461156352954d326801800574ae408c6f1dc9ad30a499530cc7ec484849323e86f00003c0180e2a30f6252ba01b1461d4340220552613a0df17d2f25b8ab16548c6f28114c3c0c91a8a6c6c47c956a8c0a80056a90a4d8d8, 0x1291b51e81c9591b07b8150000461a24b01a00c048148610f03593a1ba2600724c88b1393aaac8ab16652ab601e0022844655924e52a7901c00006c3c86804401c3a8951440715187a03c0ac841f2a6037a621ba95c4c0ee, 0x603d23c3d50028808820868024aaad54960521800e02a56d3c4648ac9e4ba09494b1b51eaac0392ba244774daa8547a8a92a0540000d87800c07a4787aa00510110410d0049555aa92c0a4558b24f95b44794a92a32174, 0x60240680102b1562cab70020000781186800c0495501b0f123c3d5aaa013c4628ac8c548c8202a0000781186800c049551440361e06b0024b9404628be8d4008000060361e01101e91e1e8154af15a2aa7801e00006c3c, 0x2749d62a4458ae9315b45005eab25286f000004068030120440a43086911a2ac5956c0549d24c89c0bd564a502a00006c550060262cab600203c08c342aa0505143c48f0f56aa808c48c64128551f29636a4a2e91a00a800, 0x8871ce3823650b228078000fe20c0580b00098932c2d01a00000a7227d158018000230d006c3c006024510142ab0c00780102a1bd23c3d5aaa0231231904a154e15b8db1a0ba0010000540080d006024088148610f21a06b, 0x3ae05616832496a4e2205b4ac044004610428da3681500113623a4b4ed1a647a840220009d52a0029fd3f4438550e957c4d88e92e8ec2da3e9952f00f5112291b46d4cc90a34c79a42a9691cae5214a69380f0010ea1524b, 0x9920ee5dac19792f65f4bf98a2950014f65abe5158ad648af97413d0dac4d6c843076000470211de110420925bc120108005a60b87e068124494932ca1587ad7f81d04200000a7f01603d3f4438550e91b46d8e699937011, 0xda000a708e076b4e454433440d48b8d51de644851523243f0a58420862141f98729a2c8b5986278fe56a07525ee64241590860000d3de090000ab8c20860010208e04261d8d11f076c241f03b00055d6101a37e0ec1d800, 0x91f1f8232508981bc002d329c2393fa7e914026218441086b4490b532ab34c882e0a034c4503c07c10436b6e0d8548950d60aa0a99d84b020118e011a10c2c9a90a90debb03a95f08c0000d3d20ea000518cd0de0003f9d3, 0xde00247c8602e5840880000712007ca02740053fc2a8749f8058118c322837c4d88e92d428fd5709da34c5a1e323d331134a003c002d30760053fa7e9151840580f88668a1543a3aea32168328d892e36c7c0869a959c5d, 0x9447ac0e8b2570afcd44470961486c9d70320840008e40853969a7f4fc02621c2a08c0d48b8d51de644851523243f0a58421244fc1f99530e7aca68b20607c0b5821032618d41977f2b51f5b3525e5082401900091923c41, 0x9400d48b8d51deae04d292322428a913a8bc2489f88507e1bcf581d16511d5f9a83ae12c290d90320640014e5a62381d8014fe9fa4546188668a20c3a90ca202343506a45c6a8ef0de8bcc890a2a400e2f09227e2141fca0]
private def c_0_4 : List Nat := [0x3802c854aec2be1d4a41951144985432a2545481692c1cc13010c8a5380721543a9440642326449d0b6501f04b0fb60598b0200021543a8e11a925a6a89b1b0eb8460005396988e0760053fa7e915186219a28830e944046, 0x8e69912747b49713625a460200001dad30029fd3f44334410c2208435a2482836e09804001810000538472d307681000a7f4fc10c220923221046d82e658212219a235a141b70100dab341e03e0ab1045a8d66760a86986c, 0x4dca9a558190000053fc414fd10e1543a0208d919c6d8bd2213326e0321bc01ca20431cd4429e9400c95c25288e0400024e4b1280108002749912747b60c92c0c8000029fe20a7e8870aa1d48a0211b53326e48526d4629e, 0x8da9b82d87d5709d80c8f412a03c000014ff0a80680f4c90b53f4430071200ac3a4971112b44d49d2812d00b0651b236aa946d2b808a804ed104080e80331f81081000000c00a7f8550ea16a4b89a0663628c5132200c800, 0x49c99007a7e88604055c4b9401bd2325a1951322d48f0422411a2308eb219450100009f93fa4b0211b51a2368e5229428100009992047b02000000a7f4fd10e1543a0071200680b01e9912701585b28125c4d8889580801c, 0x8a0bf12c01902318633a6650123d422a18e52000e23c4d84ec088000029fe1d42a49c99007a7e021122270ab4e491925c308a11552c0114cd1b40cc618cea6c0e4720200012825c04e0640047b94c8f0088000029fe1d42a, 0x1aefe56a12f2c01200800011c5396987c322140260b506a418d6b6e0780004714e5a60ed311aa20a1a08519105c4988b83e0820859d8a704200041a1404200000a7f8540413143a49c99007a7e89113855a724c01bd2345a, 0x8f348e928110011a96c23c8f61180001150117e33a34460086398110011922e8214600ca3647c4780440003b11cb4c078014fe9fa21c2a4c8040089a204319c1e0680842489f881594214220633d661c0e8ef2665ac9a14b, 0x48c9fa21c3a8f899a3cc9649711055a578911692149b5212aa56ab80da00000a7f8540453281027403e1d23c8f89992047989092c5585000003c00a7f0204e837a7e8870aa1d0118902ad3924ba3b47c232308d91c91e521, 0x22994078102749193f44387492e220ab4af1222d1a20f12593346d46d2242183c0881f4368000fe2903e8008901e12146d46ca724507800126d484ad95cae03aca00f00011eaa58741d4000500029fe150114ca03c0813a, 0x948a842180007623969a7f4fd10cd10438da99921496936a124903c0d01084913f102b28428440c67acc381d1de4ccb593429635dfcad425e5802403c000b4c1dc433448da448430781103e8430000ed6986d0a00053fc2a, 0x8750a8078102741bd230114a49942803c461176354735002091a29f9251222848a5142ad4ba995372542180f00014000a7f85404532c3a4a403c0813a48c9f836ae25f80f2242728aa96e542668da10d2e2998c20f0004ad, 0x55e0440029a4b5188280008a84ea3486b0869d52c1388cd2513226a8be1202400084d179190480011545e8430009e94ba598be0f00001192d2a14b8110000423623552f18a56a4e54324c088004b2934218100000053f27f, 0x9252913d05000091c0483c55e93a31468510a151ac948d325835a4a9249a81e000926a123486b4951a0b4a644c51d633a4c5012441e00000203c04c484e400d23c5489c4e855a7e4fea654d8114820f02405095ca8652ca4, 0x4ce190368004fe9f81e2668da1b520aa2926a11508784be984084ad8e4ae03eca3498040004715f88c83e8008d1201320780000253f27f4cd1b42825f8d0991272628cf24cb4a84543264be4889009b03680095ca8652aaf, 0x5012b61fa3f12a0028d86d4914768fc24871121394441291a4be2a14c69657e4ad47c9063f8940008d54252153922691a7a172905370942b45865726c47ca9e1b09400121a4ba6a128001244244fd0e2142ac4a71109b273, 0xbf09b51b8890904a4688ccada2425385099a36c7e51a8fa44c9b5008fe1f89500146e15c2a0db1891aa48128ab04ab06898bf1260940011a23142aa634768fc2b848ab129936a410a13317c8da98d2ca8d8cd1fa44a6c, 0x5094854e489a471b53d0b94dc1b400235490ab224438a3709150a668daa714c97c93698d7e47e47c2680051b8484d84ac628de9a04a800a374768fd200da92123c2446a5f131c715f82553fc3887d0a140a539130a519895, 0x544a22524864be4214004d49898e1b46c47c0440000101e0262427200691e2a44e2742ad3f27f0220f13346d0209695cc684be98436c93948abc08000a374768fc2448e920368955590e22427f4e51884a46846a97c4d469, 0x8fc0440011d4c4040000014fc9fc078098902ad3900348e4ea274540212291ac894f404654043090961429625f91e91f00f0009fd3f48a46b185238094cc04550a4a9361b520a5a0a097c4d0110012253d48a8c324d57a4e, 0xbe49aac87402523b068ae1ac08a8d8daaa81e0784ad2b55cab84b316651c6c4649323a83c0009053702c8cf17d2b23595d1892b83c000025322632b10c01600087491d830099148d644a80922931574300591b01923e, 0x5060380044a01291c269558800397e00e0011292380101d0b6138505000380044a48e024aa95b4fe9fa344644c8080280008940252dc4749f140072514ff0a0070000029fd3f4935591213913e8ac134002474c90b410048, 0x5171b23baa851b2a510aa40a000004c3885094523a2f46321e4446f5163202680085a9861926284e4222f4662028bc6402990a0a40044a48e024269558710a21680e4a299623c3757096d2ea782105162f4a945ea8242c69, 0x91444e39a664dca724b0290000053fa4785b09c080314a117a330ce0400c88984d00003a2244a48f134048018710a128c2d84e98930a558640a4268505021763427394a25243a3319d1dc14800516a363b89400117642a58, 0x2455c480029f93fc4448e02d3c28009a1223146846321946c6d4cc9b95513695a958268005c5176322314ad22946c6d4dcaaa5684d0011292380e89a024008294fe9f855c9192712026a4f4a317a3300b45ea2867264, 0x9289a01480048e8c543c6f1902900000985091e1c25185a9853142712921517a318de9bc6448006eaaa4c8a2001129238098710a128c2750118a342314f32165289413400123c4d0120053fa7e15724e2404d4a204216895, 0x55d110048018810e21425185b09d312615002682809490a8c63c46f5149bc6448006eaaa4c85000129647a730a00000744489491e268090020a44ac3885094616c274aa98930a80864268514a54e723e30a90148140a2901, 0x1e0413f02f926ab2220ab078bfa26c3a012a2e36aaa0f095a5697209118918a9895c0391eca39309414547505200000c4a01291c0744d0531302827f4fc2ac4ac9389109927a5085b09c1881001c0022524701d13414c4c, 0x5f24d561360202ae2243a0120f226afe052aa07bc6d8fd2ad46a588c315d2804d9220a4000014fe03d3f02f926ab09b0108882ac1e2fe89b0e814c968d899131a4d8c44223344b462a7148c8612b1d651a8a05200000a7f, 0x26c0401493a2a60c41e46d06d1cd554624ae03a2cca32d88be3ec754a00a40002f926a2d46c96914a701e0000029fc07a7e05f24d561360210e81493a48ebf8a98ab5503de36c7e956a3426c619229401880001e0053fa7e, 0x4cc0c636a8d914a7e4dc6c912ab21d2644c64223f48602e8c61f83600000414a6601e9f93f82f926ab055c3a01204129d1d5c50a634078a3e1213200d02f4822bc6c9561f52c03100003c00a7e4fe0be49aac1571121d009, 0x9229401e00006200414a6601e9f93f82f926ab21d13a5c491c082fe8db1f146a6a9151751883600000414a664fe03c17c3a0129fa498318daa3630c8a53f2241b13a463175404914a044e180310000053f27f01e0be49829, 0x1e9f93f82f926ab21d46d51b2294e29f078c180886b8e40b126c4d022000078014fc9fc17c935580a53346d078c1946c8a53f2241b01150113648aae02200000a7e4fe03c17c9351b2294fc898c20da1d04846321940108, 0x5f24d29c688c299146c6750124643a8a05200123a4887c0440042a8d00261c02f4a724c080000029fd3f00f05f0ea498095582ac1b01102094e8ec68a3e1213200da40c1a2bc724b41f52625894603c0003606200414a66, 0x10e214c6146d19d40c8e0628ccb84809029bc1b0008a30c5260310000a4078014c898a33a8191c93a252744b5151232fc8a29301600001e0413200d0530ea2182f49d0e2470218c319d1b28088321d1982900002408c38, 0x1c60c0fa04809000063b1e0900016107f5c80f0002d30765384702c01f0e214c6146c688148018949d01b0c91330c4919174669181e4718a81ad3b836000b490110a27e205650396360f0000ed2ac7d01c8390001fc1c839, 0x8712394448590c8d11b47287e98d2343106c00007c3805200614c6146c0b01b04809b23a42a888de9a09b06b48d13218a4c0580016983b85268940c6719226618a4660cabc4584d0000f0c8868124b0c9f881088b2876b1b, 0x11c5396983b354984d11050d04188507c3220b82611707c105b5b3b06829c1a0001060d01a00029d4768f80f00212222136a409d13446f06ca041405048cc195788b088210caacd1143c09503d06c002264318b406428000, 0x4ef0f82080005203c00c3805898420821872141230688949d12d4540580000780149c1222586800003c00afc4a1146260480a00001626101f0e01480106d1293a03407c9de2a2468ab146188190820024743f0629181f000, 0x4a298e492fc5580ea222754ab1641d0000520041602f8949d2222495581e1232fc8a315531a4c03319e47a81058000160290020be25274888ab21c80f8a89dd2d04157323c1a0318c28da42a942b448d342580861e00027f, 0x114161999ce12a000a7038050a042208432ab34450f02544a0870b6116001342418f61f00000f0580261c02f05204540a470020ea33a614a6bf03c4548aa9601d0004e92955b25c8b21e00000f05802620029022a061c247, 0x222a1a3b03a0000a40780105802523811870a041d09585318633a334a299531c92202560aa46b5589a24b0178884d94809e95a0b00008e29c0a140a614a724928c5f46a1f2378381160d48b8d5322428c909227e654f58ed, 0x1e005409858945453a45612a0001602901e00404c3805e0e928c2785aa04aa86b8889d12a80e8b328c512ae91e0e80000f0130e01782c01a0a61bc4d88ea0524aac4f70fa47c2d01c98d2ea59946bf0a2ca95411a541c85, 0x3c008290580e852c3789b11ca882f0900a40003a0580341480f00225613c424a298d26c3886226a2504888829052a5d4b3280528008c248c80a36466a31342a92e125a56a9014a0013092014800000a741fb1584d000, 0x84e7053226349aa2d4fc8e1351282444460c13c160000fe0280500001e0a61400905918065c3a85510ceb82f30a8da16a808c322925c908caa7e220198d895d54aa69580e80000f0030de26c472a20bc2442a4c892e1682c, 0x4ac0d80002f074004078480580a6140098c0a064724e12a1ae1f83646d1844d00049c918f789500003c1482c2310a004c608750aa2182f4c89391b45f91d2294029c0df1ca25a4b07400007829850026300010580e84a80a, 0x8a85691b48614a0000080f0530a004c4a4e80b08c46091317d1b2644c60fa18a7748d1501f00001e00417aaf30a12140b068be919322638622680003a01e0a4161188500263000105e122222741352262fa364c90a62e036, 0x88675d5798546d17d4048a0dea7225c724962940000f0520b08c4280131800089a8949d2220a5558a0e1ca36912a0647aae49b146392460d62940000101e0a6140090584604d44a4e91801f28191cab926c518d891937c3f, 0x740f94080101e0a61400906d1293a4440591815628387323d1b48614a91835c548d2569340a7000462140098a20c5262648ca2405280006c0e85280f0520b08c4609120fa4928d07c00007829058462140098c02961d42a, 0x10c57e26207c0001b0215031808c2369120e800021068084004648c69857e2508720841a0360010a61ca4a5581401600001e00414c288c00241603a06d1293a03e50254453c8e14a91a1fc5446d218ad2684df2a014800, 0x8c8a0453a361591801600007c2ae14c394a02b00003b5a668810c674ca324558008710a15603e1c429c0002927491d234440591540783a8710a0aaaac07d4752e51f0a0119184728d94851e5238f34941d0004a296e52050, 0x94e9a01d000574ae53fc608510de138be8de6e14f9c114e1985624f4b6c4255ca7540198004318fe8ec56000574ae6534a94cea82550fd074aba510a700096d3cc650740001493a01e00523a4687512a28a748880b01d461, 0x8de9a11ec7905800213c374a229c0002c05203c00c3a8949d22b151574ae613c378849781d2518703f4522ae8c9146510be20296c3300088915a1ea7f8c10a21bc27573150334634c69347ea8b558706508a70751551dc7f, 0xa540b01780f002024242e08989853103609a0d8000292754a81602f01e0040480d8541217044d4c31863243346ca06138664665c2408da15a00218c4c49e1980002927403c0082c0cc0261c42801a04053a818c917530a31, 0x2119270ab88b28056a6016b16810a5c8b82d80047b90099c5a8004688c0568ad0008f12049715a0012d2588b42ac0013a5c48c02304600146e8e84d0000241493a15a9181f0368861bc108ab8c8a001b0000524e856a46, 0x4cb17e3946c500a151f4881851e92c4a74e717010a338ee308002675452b17d8c20000261526209b47e1d02f01a99407c4116d17e3946c50148290c8ea469389d52a4791e692d26a502d80000907d0e817c2a01a98932836, 0x5f897d1f460936a64658008e498e38afc47d26d4529694435c001180fa98d2c45a47d2012f8cd1ac0012c250944334000cb95832c0051b4b09d635c7f84c9923942d46432c0023e481264650000130a92343a49d1152d262, 0x8e51a54f87d542a892c4ae8b52b11f0d690099866c6d4be2cc002aca370913f8b38d2a85340cb1b4a7e392644c69657e47f47d2b64d8d75322cc0048591ca20ad44a1b40028dc248d29a13fa771972b86b4721ae99131c81, 0x6a6446580027430a2502f0d01a00013a0029d12d4541840001b00f0020261543a4ca9880682f16c9189d24e91d11625a5a1848d1190ca8f62d533aa20432ba27a5f1663364e4715082d8002aca3709059c2a8749912d285, 0xd82004000009c55c4008000034c3606c00034c318d30003343186300032c300d31a6000300600003680f0da00036c0f01e0006fc0f01e0006446d80019a35cf58da0004fc6b0d7000b095f0d60002486680019622c45800, 0x1dc3b8000e429cccc770001da22845000100654768000d43a4748000fe750748000d41a8000da1001a8350001c41a8350001c81a83500032c1ec35157a941a800035088248720001c4388000dd29c45c710000882486e800, 0x48c0f93104da3e9941b00f0022ac1c0628e51b2902404792a53044a05e1202c000070a041408b1d23c42c0380003682c0580003b8788f100035ce70f10003b8788a81dc0007a0a8150000929563223d00008a6543c40008a, 0x3c00a9c11022000088072220000ed0720e4000d74085381c8390003c4440880003c478800116238a710a1e20009f95632222c000b60129953104da3e1a02c2e208d4aa3946ca428f291c79a4b49a940580000245b068, 0x8c088c5f91ca047c8002741605b03601e004048f68d8188232304c2926354800909ad33c4a8de9d14c4a81ec0009d05816c0d80780115a8f22fc6a5029be378c11111c930a498fb239339111ed2993a0f6000a50888f6, 0x16c0d8078011ed1117044c4e895539a61122244000918de4151845f8d89bc488008bb1a9359050000262502f8b891a2d0f98d42451e2429002440002f013176350fc8e8a062fa8c122ae14aca0932c44488008671d11b0fc, 0x102000408420840000f081102000173071020001702e0000fc4083f00018ca68810002046b0630000fc1f8000c60fc1f8001de0fc1f80020c0fc1f8002a4418000ef1de0006e88e1de3bc000cb5a66847b00027491a95058, 0xb00249d24607c244648910003247b03f1022fc5310e2222f0648000c62f05e00008458088800084598870001de298530001de2fc5f800102438408001a6b50870001024381f881000108c310e0001b02108110200065939, 0x23a47c8f8001e247c8f80009c658abad723e0004511d23a000a712a23a000788f01e000076914228001021f422800004a638624507b099132000658991320000483f1022fc530c92262f08a0000845a08980008457864800, 0x1e3c0901254d11be3fa3e8d88d03e9262064a89000029c4dc950001e240c8180003c3b4fd1260000780f00003c4980f00005ccb0930008f71e91f1250003c16ec314c34d435c330cb4dd4082820247d3426ba7325090000, 0x160488990022d88a03601e02618a462403a495a610d70cc32a8120211e2fa684d6a7a4a0650000048a00f24a9a2378470fb1c8958001da11c238004085386b8e408e11c0007f08e11c000580130c5230911320045b114, 0x11e4b8970000766b09700011e4b4968000d86989680011e23c0012b10023c478000c63344788f0004ac958002564ac000ed2564ac000cd0604ac0024601298435c3350317d1a2321945c24012000034c2504a0004182504a, 0x1ba0006ebee1ba000939442720009612726e49c0012b26e4dc000dd5f04dc0011d24e49c0014e2584b00012f1ea3d40012f26e4bc0013426e4dc000da26e4dc0002e6764dc001332680006dad3076668998000c661c97800, 0x2680009e8550aa000ab19127a0005b058122264900012280d8078e925717e364724de11e3792b0000fc648bf0ca244968b60b0264900012280d8078094688ca438ca25d1ec5aa681eb1bc5e29e2732146ea81256000958dd, 0x4087e496000116bb08600003c0b41680023a430168002580780f00003c34c1681e0004181682d0004bc548a90002c8150a9152000151330540006d02a0540005913e1640003613e27c000659c027c000470b21640009a055, 0x28804c000ee2885100006c31a510000b203c3a8750001b604c0980011c50ca180018efd4a1800100508a10000c0daca1000076b4cd51400004bc9f13e0002c90b93e00117e364724df1bd4e12c2064a8960001da4b096000, 0x1e4000659301e4000470ea1d400063bfc1d4000788ca1940007a0f219400032858122264008b62280d807809094480959341520b47b0f02a03808612c4688ca438ca27d1ec5aa682803d4b3c6f28450d4f0131d5215e63b2, 0x23c350ca1940001d9971940000091401e4d0548f024c5407010c25459c651031d43c87b3df27d0da43a5022ca26298de0ee1dc001201bc378001202400008e920240000789282400000f11622c00045b981ec000210f2, 0x46804c32858122264008b62280d8078098f62d5341400423d6378040c4a04140771941f81f8811d22fc889431783783713973e374970210001b03706e0001383706e0003b86f0de0001b0c48de00023c3f07e0001b03f07e, 0x6fc2284500049c1202400034c12024000418120240008105f8bf00028ca50bf00053872412178000350bc0d40003f9d91780002117e0ee000668670ce000df8670ce000078018df2041ca678d21b8002d307668831000, 0xc40d0120f00791be409264ce4aa34903008000078014d0ad09b49707912818a7486b1162a9380780006d83c0780000091401e0fc7492d0dc9a137ab40cf1a64b93b08ea743bc7890e1a8970bc1ba2fc121391b2d7c22824, 0x1b03883c00022c9a8390004801a034000659c1834000474120240003c48d0240004bcb5821000160488990022d88a00f00917e364724df1bd4e0391e04b0020000261942c0911320045b11406c03c04a3404290056804, 0xb02d8488998d917d37c6f50203c048044c30ce3ba3690a304108620ca0d80082d1e0130120340720f022847284fd0198240002c81983300034c19833000418198330003d02384700055c4e0470000a8228450000ec3b045, 0x480006d06e0dc000cb3a70dc0007706a0d40008e8dc0d4000238670ce000418970ce0006b04700020022845000389d98450002001c83900018dfb0390003b81a03400035ced8340000b419833000474838330004dc16800, 0x1e00418a4c05f1302406a0001151829d0d645643c992709ad3ca6d95419c0048592e9ac2280048090a400390000242c0044c30cc108620ca2444c8b601f17e364775029bd1b06b8df2146082425a0cc1a03908a19c3506e, 0xb60900046f8f048d35a3646698e3e9700260005b03601e0040485812226432813008986198244680e433c6f902a7933c850d41b8568710ed128178489411112a8040009d14c4a80ec0013ba588b41c40011588a96037000, 0x20262502f09111226a7355f1724728184eb94330a44ab2801210190293d33a4247f2403482400001004c4a16c0040782f091134068368889ce2e2af91ca061386614804d462e54ab281342a94d72584429c1831aa4ba59, 0x6c0001242a3ae97a238240000053a4564f69781d02400003c0080906c2d80200d0489d22b4444f6ae55d42786e29e2a4a0090935574519212892d8394d04165322f4771ac020000a82b23f8e14da0e40000401a2d81b00f, 0x4fc1bc0183a89128004ab888275e21c5685a0552b2501d11f82da6e00600000a7f007120049d78550b53103a000a3049c880720001780f002a042446389a6141b00000209213c2d06d0a93a27b8ac090002578ad110a8a4b, 0x85a0da1524b88913557c8e896a0232c900731b154a6a54d2b0018158f80e92b45c95c908018008651f52103a000004148274e6054002af05e00e1c0b1012a04ebc2a0df0b5314658c0940464329108d94647700600000a7f, 0xed699bd0b00025381502a0009d02f01f1801d2a28d31e5478759400e80000f05f2409d4609588ec0ac7c8d4ac41ccae940ad81d000510a1a440390004ea34c795068ed51c55940a3c0a8000120101244a05e03e30427, 0x88404d4601300000c048040491281780f8c00da151d74c91362393a8c692d3b2808cb24220a5b074055512d89580e51dca08f8ac63ecae4a016032c520c4084338150002383386700031dfd8670004bc3286500020d13065, 0xa2144000475a60ec428510004d05493e0745407005a218f6caf83a0004bc1d03a0002c90883a0011964824f0720006983606c0008305106c000048040491280181586e9481780101e02c24066888abe4700a8c09cd2b1c1, 0x4299d1fc9545e3f01d05525c168258596d2084000d30b2164001060b2164000d309612c0010609612c0008f0b41680003b3501680001d0aa1540005157e1540008603a1540e8002661542a8000a20740e8001b40740e800, 0x55f12c01c604c693c1081b5531f01c81b0000262502f8b816d1b25b1b12894b8390008f53599089518e4701b036000018364c603c020090491281781586e0e5290010161203344455f12c054608dea314e1c14e717257062, 0x542bda3728a02600000c558b49d0058003ae2692913a8629180500001e012300010120922502f0060561b80b014abd2904891d12e220660271700d84f1caa314e26855325801800026024020248940bc0080f02a02c24437, 0x64622fa818c718005c5114a066474775588da2981b00098d2793a8a29180a80001e01001918002026328903ae02a252740264ea2a24d4ef0d4050000031293a44405803e32a465f90c405c514c89793cc634ee37c9924a, 0x8989181200001e0040481505eabe470213ae1205781500003c020032300262fc6c502a012026a8541be3e25a88a0840000a01e010019188c000404c3a4e91100ac5f8d8a053781b48c30835c6f8e4a700a80001e01004c3a, 0x27493a4744b88aa0125c658831c92c23e9572b147aa294e0900002f0de8f14047c91c9380a80001e010019180120280ac4a05eabe470248bf1b140a80480aa5354900df1f1534459589600500005e03c009d74c693c2413a, 0xd00a531a738cb0c62e2361ca3623f23e4db26c1080005e03c0200323118000c5f8d8054242814df18e4724e12b1bc35a9c8e40540000301e0108c46c48117c178098540549d02449c086470150010a8079188d917c17c60, 0x50c96d7984f0011d017aa75df26a5029209e00214c5c4e612c0002850230c1d0f007a0e80011d07a0f4000f107a0f4000ee0740e8000d711a0e8000030089011e47c07200132263862090000014e803c020032311800493a, 0x160e99c44c23118027c964a0a3e32ca01fe0e80000105e03c244444e8012300090968da3704f09e000078040120540182f0021222202148c09231a8189802d3a00a23118244c744e71712147c4d68f24b29c51e13d9c4a4, 0x213d1b4434ce0e939a798aa0e80045c95a9781d00002a0bc078040064623000101212222274042918122e28c6a041c83a09e8da2e04b4ac0840048993699c2780002a0bc0080f091110108090069181203901401231a81, 0x600003f9e50ce0010214e05e1104219559a7ecff11b24419822000584f20330000129792dc5c8fc9082d800012bf23f2574851702d00088929e5424b4b6bf0258000060840a8098549909d06f01e01231a8048c0e48c460, 0x23a43c350004081a434800146518348001001a0340001c4ed4340001c838c338001465cc220001da0d41a8004087ec1a8004ae0c1710300005384704406a45c6a99106042818000408248c913f32a7aca48670607ecff415, 0x2740e4019180752592329b53922837c9b4da12d47a759400053980a0b60c22e2428f81d5750620b40d81f8551023a41992e21c164888440ce1a0349100d4d71ab85e0921b819800584d58370001a61782f00020c1782f000, 0xcc000400740e80003036e0e8001021f20dc0003606a0d4000270740d4000270b70d0000a70670ce001613c60ce0005197a0bc0008e8490920007891e0920000f0440880008e9120880000780402a02410c2a4c918c17c60, 0x2a0178860d907a19c870680d41b83a0660ac1d43b8601085743808506600045b9610a00045b9c108000300840c00000d35b108000400770ee000303700ee000518750ea002648d20ea000698560ac000830560ac000a7066, 0x5e0293aca00b72901845c06692e262505de0cc000150120861526400803c019182740e63003a92ca6e4d8015392292306f4da12d3980a51e16c1845c4851f0314a405f18d3aca01861681b2805c40d41993415213022049, 0x4c68da3fc9b47c0540000a01e010019188c00240a8218549909d03948c1bc1d496538a6e4549b4da12d478338b49781800a0000100482185400c0aa64274918079180731801d49653726d4e48a0de9b4258014e616947c63, 0xa045d9d67520cc000f023e0c00001501202a1d0018949d01600300803c1226348d1962a2795732b52023e8fc084000090150e800c4a4e91101600f00800c8c4608aa9189d0c28a89dd5c86b0869a133c6f5382ce39453, 0x1da098130001e20981300040809813000584098130000603a4198340600007214e8180d0000d70ae0cc000ed0600c0002043e00c000028502304180340660a0000ee0660cc000da0660cc000d70660cc0015709c65819833, 0x40502c04299c0a8098751293a0030084e81c81395096c0980002a0240543a0031293a4442280b0078040064623002127518c1c8134ef26d2d8be46ca6e56c5352ca652e2ac9410ce3eb119340a2380301e009810800, 0x4c50cc05000a634c802000012004078040064600544a8749d22201502717d4080c48c06e3289000600007c630029d0614540d69600600c0000240543a0031293a02c006010078214ce04c1226348d1962a26d4ef1e835813, 0x93e2592d01b55d27809800524a523b01b00002401a448a746c02534a6b4d98f951505181164820270ca23a4a93b48943d248d9495524a602600001d310268c14145f02a0023291812004c00482a720300000348946c04a61, 0x8629180980000746c02534a6b4c404d36a700300ac27505182328138940bcc2c8e88e938308b402600001d1b0094d29ad36a700300ac2750404d3d98588e04c00003a360129a535a6d4e00601584e912190098a6928a8813, 0x4de8f12051b0094d010a9a2b52a4108000074c40da820131287c82f04200213c5f46006c0001300746c025344894c404a8113109e2fc3348c8d038c6d1a88e2379325311722d25c02a00001d1b0094d298809026a044c427, 0x430c81402f30a09a474474982d01101300000d2251b01314ca8a4a4a116e4f25c05000001d31a360129a535a6d4e00601b5051812200948c8c23626f0431bc1345314b22e472ac04200017a4e91c09800003a6206d1846c, 0x908a2d4c0d48de05400003a360129a244a620240981548c085408988bf0c619a342309586a27f8931bd2525091b1454601300000d2251b0130ca13a568b916d3d81500000e8d804a694d5225310260569b53801806d41460, 0x50b2101300005e9fc2402200000e8d804a694c40482448ca061ba4d4c69918fc9da4148844a774b3492250b9a4aaa64a47f270a9a4f02100000e8d804a6804e9880904891a1ba4d48899219b1f4ad17224c5b4e89287ed20, 0x4c70cd23015a6d4e00622f8eb1d8622820429284b24d51111ca881300000e8d804a6891004c538a4614108000074c404d1b0094d00982448c911324334c6a061b81504292a2982204d1be3b0d45449ad17a2c9280540028c]
private def c_0_5 : List Nat := [0xa4b27693889a5325295d2da5800c0001501202809c2a0069128da564af1700a80001202809c3a00746c0253485493a9aa4b12c99122443a630c837a808be8d08c0ad8db2013801500000e8d804a694d52253101204d32024, 0x1e0129a26463f4c69001349d0e93fa8213006e4101300000c07804a694d44b09887510c17c484f91712ba5a93a04c0042a8949d0050004e8a463100900002401d1ba62c7c02534a6a02809c2a87493925d20a4425a92015, 0x90808a2527d890a2e368d4550aaa37a9895a2e52b01500000d30c2802b0a93fa8201ec7c10a4aa4121246d22a480bd464488de9f46a2a98b8a5d2b0b904400001c538930e417a7c890084000034c30a009a4a49714c0a800, 0x4e60541c25a21693092d250451c83e82600148e908220001c92c24c9469de3149146aa022f81500000c07c388502aa168080000568d80600e0000180700c0212300600000d30c2801ec7c0ac2a4fea0810a4aa4148a9248d, 0x89347d39a5f888021238110044ea2a44f04c995318eb2a8560840b995013c112a08e2a5a55833068105344a3170a1a4b8350011881a497528a1a518340009a551c91068000140301d40cc0012f2c80c00003b5a66cc14000, 0x50518812a310f4a612e4941f51651d82500000d322634b30c0a2ca607200001c3906b46d30c288929f22402f4fc01e98a478a40129a0738daa2e422821ef1b13226304a0d80000300e00407c28870984a00f505e94c2682c, 0x4628be3b03600000c1ad1b4c30a00253400f4c523b1f4951261cc524ac9f22402545ca0c1146da4aaa25403904109e3128204a00001835a3692a1ca618511253e4484fc95803d3148f1480253406caa1504a892c0e410427, 0x4631b0cfc944d40700000306ac7c12d20a3698614004a694d403d3148e082138325051891887a33f251401081120e64631092325417a8c64b1224ea7207200012835a360129a2504991264ea5607200001a644c70c0a2c94, 0x4ad16e24a3a4c30a002534a6b1bd1899f0724201d4278849653f4aa188ac63681c00000e1814507400001a634a109d4127a5011224882f0720000183563e0969051b4c30a002534a6a01e98a4706c082138395051b63101c, 0x3800001c2800c01e14a2e2831880e0000069953242801f46c025340260000180700d0ce8da6285008409aac4971222543a4fa0180000706b46e9880448f4d00e26404001c0000300e0d698a47a36c7c12d20a454900e525, 0x138ab8c60380000324703946c0400800000c0380648f0c80e00f0310a00e00000601c0324786404e14804a694d53181c02807e9b0a72100700000300e01923c324c604e14c284fc0701b23a8df2042a466504ac46246d, 0x714a49703e0846507e06a0d9d60210003b81b03600035cf18360003b81a83500035cf303500007c0e02104a0d4108002400d41a80032ce2c1a80023a094128001e24901280023a084108001e24841080009c55c6281f, 0x35ce28560003682704e000659d584e00055c5704c0003b42584b00055c4384b000145c904900011c2484700020c4e84900028cbc84800023c218430000ec9e0430002001e83d00018e0103d00023c1d03a0001b0db03a, 0xc098070114c400c2900c0080293a4c65602fa598929ce5426790207d344668c51122795401f0e017c280940fc2a8811d20d81d03d0863242c91309011c2484b0981382b0570d2d5dacbcf7a2048090001c853a03857, 0x22dcd84c00028cbb84b00020d060490004f40d01a000069eb81a000368240480000ba0f84800036c238470001fcef0470004bc1e83d0002c90d83d0001b01d03a00032cd383a0003b81b0360000781b03600047473036, 0x1c0430ba81a096130273ac0240003f9cf09c00003c290114c4009341c05400784c09c3d8260000542e827000054300260001dc748258000064d0a843808ea8017c280900682484b1d41302701a0000a82704e0000ec3c84e, 0x528a1a5181a00000c0453127498c09806004014ac05f4b200403c290db12539ca84cf205344668c41368fc4417208a3895401e0448404f52d0e15044f8509441783495616032821946a1a4b81f0244d0548360744f81e950, 0x2a02b0560000b42b0560004742b0560003bc7d8560003b4fc04c0003d01e83d00055c5003d0005381b036000b09e483600022c1a034000b09c60340003c44d8210003b40f81f000810fe81f00000c0453101f0e01785f, 0x8cd0e1500125332ad348308500701283f1022981a836086324898330980f05805603400028b900ac0006d04c098000cb3ad0980006b83606c0003f9e206c0000e01f04a0841a03607a1302b0250001582b85600022a11857, 0xa2144004c91a21440005172e1300001d05a0b40005170c0b40002d0380700011d21a070000030114c40285f2740180986d89e98c26d1f00201e14c494e71112c8022b02e4114712a803c0890895013d4b2679029a23101a, 0x5a0005902d05a0006982d05a0008304005a0000181202601c045310030a40300200a4e9319580be96436c494e72a133c812a803c0890809e1368fc4417208a1403f1020705304319244c1983c0ac2c01684c0a2070000a3, 0x543b01a0120004bc1502a0000a85082a0003681702e0000ba1082e000368218430000ba100430003c481040000075a681d00034c1f83f0004182e03f00036c0b0160001ec63b730780000f03c03c0008e91c0780009782d, 0xa008250060220042f93a00f0a409a634b2944369542b042224c4f4e71105cca85400893384f8e32054b2688c5198092990500c00d4a30380b42983a0884f82381e0420cc1e04902c0fc2401d288138258400860b9db03d, 0xa6203e1c04da3e05a90012558048000030114c426d1f02d4800900f8700bc030050220042f93a00401e14c4989e098090000060229880500400403c290242d51f0064831c8be232934058000030114c426d1f01f0e017c28, 0x33254c08c57a6a1929b8175554e65593800a0000380200400001c2900c0216ed3100a0089d05f00203c08c288700bc095352aa98a9bc44896955398150c912531a67554550ac496a724e255aa74db28e3327400400001808, 0x129852ac6253801a13c4d00e03918c592d925d542f000c0000786b896a015705d00e0000180188803e1c02f01491c08a3527515e25c778be05415a8000c00001802a40c7c07c280310e1288018880bc162734c49852aa47, 0xa40c7c00c4401f0a1310098700bc0525500a018042470224ea2bc4b024056134594ea01400531493111832744aa9322bca34b00480000301f0e017c2789aa061f00e145164040000074818f80188803e142628700bc05005, 0x482b23ac9845e060004278be06d4c4981728f00c00000403c04a2d8c25040b00085518917009000008018052aa03d16a614931e22422e50b0aa2527d00c00001d2063e00407c448510e13102f0589cc0480594a01400003, 0x8ed1f917a3b9300740000386227c0e000006008078095048b698a2e48f1be13a3d4e298e3f4308ec8fd17c980340000100301e0254131f0448b698a7d890ab141c6d1a91bd172910309c249489550a605c8180011bc0c263, 0x2aa03e98804a6801809a4b0130e92382000a00001806026014aa80fa620129a0cf4fea084c01ba70030048000060080295501e0129a22da6201804a8202c0612501a8940bd42c6f4e2071234274c60763f23f00c00131824, 0x8740be244275011040622fa5b20e96272a5749693d2901800213a7a88e03e988cf12c031390f893a2240600000509d404839188cd448099312511c80c00109e3626a01200001a6285003c02534a6204d2382000c00001805, 0xa680193fa8213006e4100600000c010064c50a007d310094d06781300b0e817a4e4971204b00c48c1be184505002ae2f81b93aad9392b79432352828902c8e6574805520180049492a2080b00000603d8fd22a494c467896, 0x5f12a2883115f23544a8b02d2524aa6903000001239902ac82281600000c0300101f0e0aa82f888028060000060180286b90467e2ea7f19e0a6144382ab11017a554e69d0054a548e0200400000601409a6285003e98804, 0x2089253cc8352d1ba3c2701891b40e80091aa2641a799420740f02003a0004702004000063bff0400009781e03c00041a2003c0001dad33740740003b5a66b80e00025e5e00d0000060300253450201802c2887055620261, 0x391be5728c472a9c988fa0300015126b9280700001c0349fc0300503c080140300420680008e2d40840046d1a89c2570200011ba3c2701891b40f0000069fc06004a6801a18c5f00a0be254510629f62c8198ce0680e01d, 0x1001a2f81b53ca769893a8ec00407c288700bc090180000180280850309e2f818a62004062358de9a135c9401000001802010a062fc2700c01523a46862030025340e20600ec488a09f52644a8b406633a7c9420692ac9d, 0x600803005010061412818510e0aac3e4c20bc0d1510180129a0cfa6c25818a4645f11e41a871911b240a6c473254040000060614143805ea061f428010018028110288c69b46f4d09bc6429d92a0dc020cfa6806800003, 0x480680000800c0140c01a01e9fc02484a6898c0dc820300014f29d8ec06c000030d70a21c0a7022918060240094d00d000006021414288705552882f03003226811030000358060094d067d3612c0501895148d11c0c000, 0x94d13181b8ecbcc624948eb25d1ca614e32040e0000040180c28100b210040010094d13181b0349ae4a23947526012233034000018020020129a263a6201a3f81a4c30c119a3b47f2600d000004004025344c601866101, 0x8fe05c0b800006061408164ff0a21c0a70114c40224748d4d01201c00000c0127f8700bd3448147299c1601a00000c0c281010018028019080129a26303606a3b2f30383124a42802c9840b0000040180c28100b21004001, 0x48e8d5209538af258322670180000180600a0200c28102c9fe144382aa984178a74a20680e00c02e91ca9a414d604a4b494036020000030040180b27f850986408088709440c28114e0bcaa80c8880b12389e2a69cc094a4, 0x1804a13c4d00e8c51ec944ceac80fc9895525c1828d94a0581283506c05c060001c853a0b0170003b40b016000810ff016000018044628548d520c6c0240000180101001807c28020556222734aa9861c46285401480251, 0x4cf18a1515589b09c03a3192911139a558700bc0929f12805a5281200109c178098d9175540f79560580b0004b096a3f81600000c01485500226204878e88cc090000060040400601f0a0081558889cd2ac3805f18a15005, 0x204523a3527512e2bc5f02aa022000100000c0080800c03e140104c203240a672ab11139c388c50a802c2789a01d18c9402405a42a8001217643a890020014f8948d92855201600000c0280101001807c2802098406481, 0xa694d4cfa474c64200382386e9864a24d8608e64c2338ea3129b8f857b4f003800a631a2330230a92511d00700000c0300885403e144382aa0413080c002944a9a638cc1500080000603e141558889561c02f00c0223142a, 0x84ea003d4830180c804c6d9280411ca331a0a694ccae0180000100601118a15001a628c402c949308e40800000a0180446285400698a310094d29a99f48e01e13a80518a264880c00000c0100500c0223142a0034c518804, 0x4fd20c682330200254c0ce2d8040000032aa0180442a0251a13f014018048000032aa014030088c50a800d314620129a53533e9852500ca6e9f95ec93a78abc0900000400c0280601118a15001a628c402534a6a67d23807, 0x1118a15001a628c402534a6a67d2380784f11d3b010210a000a4839190a12627a663276240d00120bc73a9807295a5281200000c0100500c0223142a0034c518804a694d4cfa4700f09d4015502511d3d44805eab248c93, 0x8c50a800d314620129a53533e91c03c27210a003d447024056144400ba985264811f08e51f8091f4a60090000060480300885400698a4788e016312310094d29a99f00f09c8427a4fd1223402f07324c0a80000600802806, 0x1001a340058c50a800d314620129a53533e91c03c27210a0248c934a0058000030040480800500c0223142a0034c518804a694d4cfa4700f09d4007a8511002ea6155d2047c23947e0264aa8902a0000180202001802808, 0x180000444a0120000382f0100000280387001c0000300b0f80300000803c0280000346c020000060180442a0240040a4280180040001202001c0280601118a15001a628c402534a6a67d238154fc059462af0123e000800, 0x200480a01548c0580b8180380781381c0000753c81e0000200202c03a000044510380000200b03000000afc02e00001805880058000010081180a8000080061681400001d56012000012220100000313a00f00000402424, 0x3a03139828000022528260000122682500001c102510460001000401a0340000502207c0000601203c0e01f04208c1200f000020a88240000122b023000080038a7042000028038500800000648c8c01245d03e0000480f, 0x46096238124f60981400e4c60b40da9f05c0380000590a0b8000011fc0b40000f03e0840a02388e9ec0300e0520a8b600d8ba0ad4f02c8de0380000c4d00b0000018f20ac000038b20a8000204ba0a40000800803807000, 0x1c1025306200000c7b0600000081d0182d4178008c40340b4884640b40000e46a05006821046421404474c696c0b29803f1a8b60230000109d01f0000380781f01b1894fa9e05c0380000887403c0000f03e05006821, 0x7e000044a307a0001a03506e0e41d49707800003aa007400003a830720001b52006e0001b00100947c1b0000021341b0000021f41a8000024941a0008c40340980f4d2ba92082f0600c55902606407a5582f0000812f832, 0x956110228460660c00001507a9301f81204c0a01803000011c184a747c0c0000400754964c497086a5e5584408a11819847000004198330000807a846000080a00450000748c8440000d811043000074062670800000244b, 0x7e098090300000122a84800005d3a81e88a0992601208e11c0000489811c0000f0460b63100d48e04c0723205e0c13a81e954098200120660c00000126c0cc0003c02a0f41824c07e0481302817a1001d52593125c21a99, 0x969d41e83707e0d52603d00011c144aa04c100090330960000245408e00023a5a0920c00000f0471880980d02a91c180474b41241180000715c248000409802380001e08c16c6201a91c0981501c0c00b84707a12126028, 0x27c100000020760ec0008f0760ec0003b3400ec0000100850c1f80007a08c07a9e8c40352381302a0c00702d53a0bc25a934ea048130280902f41d0400651b8222992760c80002353d1880980d02a03d2383005a0394e82f, 0x881141f8400aa0ec21046046000020011b2118000d3084108001060a4108000020801000012f080100000b240e1000004608a0fc1d93415210021150098431ed96707e0000601d1c013000042098108000cb2521300001d, 0x2a806c0002301c0240527708e0bc0000c0100280500001c08d4082102e8c979a4603e0b41e01b0360000601d0700b40000e01e08d4f29d8c40b40980d02a91c1802f0969d54983d0240981404817a1281d5250860d4194ab, 0x184241c0000180680d00001c08d408210629180fa6305a0bc1946f46a0c4000010181f01900006203811a81042058190484ea0782383548e0701880000e0802803500000c0400c0f00c80000e046a041081748c06c0982f, 0x8bf0b540a6a5010e87bc970de1752093a55c5862281500003811a810420680a82d0360bd1a8328de0380001a01c08d4082148e0700d8000360c40702350208409a6303407c1c02b48f1bd1e0090760680000c0ec0ec00001, 0x48cc0100000b21c040000031c80380001c0100200006c01c060200080140180803a00528c2d8e51b29002255805408c3e8751292323c4e80f805c408a34953cc7904e0100003600201c1000800a01128c72a40a0e362a8, 0xa91d2300f0300900b01e9480140000e00e0dc090438bf1b00f8064d4a054000f02c9051f00506009825cac0509629283400a0000745f5000580383707202001477502014219088c406656291a4b29c0280000a17402800, 0x2605c0195800c420080089502e404843004028040000031c40500001813c048000023cc0400000e0140980f012028018470060000600308200c0000502691d2300f0300280b01703c0401a81200e0000700400f17c1b812, 0x80680200000c038240100000102100e0000100404a010000020280140000200911c0180000801c04028004048134a456eae4248020000380280703e98c09817006560031080660dc0480a0040080000e00a01c0fa63, 0x31a8b623b52329c00800002b60008000031c0050000040200fc628de0b11e82b0040000380800400c02809008420031450140ba2e8394b202e5483a00c00000c69016000038080044200323145f1d80500000601414809, 0x80080300e9e000800002058008000020241500200000c0280401001931a5b03e0091880a]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 480904 906868 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2646 118 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 906868 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
