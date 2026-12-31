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
private def autsA_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_1 : autsA_1.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[6,1,2,3,4,5,0],[6,1,3,2,5,4,0]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 55968) = true := by decide
private def ptags_0 : List Nat := [0x630630004b0630002b0630001b063, 0x7806300069063000390630002d063, 0x5a663000566630005366300027663, 0x746630005c6630003c66300072663, 0x1405528b0c01b28b1805618b00078663, 0x51871000516710005147101405548b, 0x5de7100051e7100051c710005d8710, 0x526710005a471000564710005e2710, 0x514810005aa71000568710005a6710, 0x5d68100051681000496810005d4810, 0x520810005de810005dc8100049c810, 0x526810005a481000564810005e0810, 0x5d4910005aa81000568810005a6810, 0x558910004d891000556910004d6910, 0x5e2910004e0910005de910005d8910, 0x5a691000526910005a491000564910, 0x5dea100049ea10005aa91000568910, 0x568a10005a6a1000526a1000564a10, 0x526b10005a4b1000564b10005e0b10, 0x5dec100049ec1000568b10005a6b10, 0x568c10005a6c1000526c10004e0c10, 0x526e1000568d10005a6d1000526d10, 0x526f1000564f1000568e10005a6e10, 0x5a70100052701000568f10005a6f10, 0x5d461800514618005ab21000569010, 0x598618005d661800596618004d6618, 0x564618005e2618005606180055e618, 0x568618005a661800526618005a4618, 0x496818005d481800494818005aa618, 0x49e818005dc818004dc818005d6818, 0x564818005e2818004e0818005de818, 0x568818005a681800526818005a4818, 0x4d6918005d4918004d4918005aa818, 0x5e2918005de9180051e918005d8918, 0x5a691800526918005a491800564918, 0x5dea180049aa18005aa91800568918, 0x564b1800568a18005a6a1800526a18, 0x568b18005a6b1800526b18005a4b18, 0x568c18005a6c1800526c18005a4c18, 0x5a6d1800526d18005a4d18005dcd18, 0x564f1800568e18005a6e1800568d18, 0x5270180056501800568f18005a6f18, 0x494520005ab21800569018005a7018, 0x4d65200049652000456520004d4520, 0x4dc52000518520004d852000458520, 0x5e252000460520004de5200045e520, 0x5a652000526520005a452000564520, 0x51472000494720005aa52000568520, 0x51c720004587200051672000456720, 0x564720005e2720004607200049e720, 0x568720005a672000526720005a4720, 0x516920004d692000456920005aa720, 0x564920005e29200045e9200045c920, 0x568920005a692000526920005a4920, 0x51ea200049ea200049aa20005aa920, 0x460b2000568a20005a6a2000526a20, 0x568b20005a6b2000526b20005a4b20, 0x526d20005a6c2000526c200045ec20, 0x5a6e2000526e2000568d20005a6d20, 0x527020005a6f2000526f2000564f20, 0x45662800514628005ab22000569020, 0x45c628004d86280045862800556628, 0x5e2628004606280051e628004de628, 0x5a662800526628005a462800564628, 0x514828004d4828005aa62800568628, 0x4588280051682800456828005d4828, 0x5de828004dc8280045c828004d8828, 0x5a482800564828005e282800460828, 0x5aa82800568828005a682800526828, 0x568a28005a6a2800564a28005e2a28, 0x5e2b2800460b280049cb280045cb28, 0x568b28005a6b28005a4b2800564b28, 0x5e2c28004a0c2800460c28005dec28, 0x5e2d2800568c28005a6c28005a4c28, 0x5e2e28004dee28005a6d2800564d28, 0x564f28005e2f28005a6e28005a4e28, 0x5e302800568f28005a6f28005a4f28, 0x5ab22800569028005a702800565028, 0x598730004587300051673000456730, 0x5a473000564730005e273000560730, 0x5aa73000568730005a673000526730, 0x568a30005a6a3000526a30005e2a30, 0x460b300059cb300045cb30005aaa30, 0x5a6b3000526b30005e2b30005a0b30, 0x526c30005e2c30005aab3000568b30, 0x5e2d30005aac3000568c30005a6c30, 0x5e2e30005aad30005a6d3000526d30, 0x5e2f3000568e30005a6e3000526e30, 0x5aaf3000568f30005a6f3000526f30, 0x49aa38005ab23000527030005e3030, 0x564a38005e2a38005dea380051ea38, 0x5e2b3800460b3800568a38005a6a38, 0x55ec3800568b38005a6b3800564b38, 0x5a6c38005a4c38005e2c38005dec38, 0x5e2e3800568d38005e2d3800568c38, 0x564f38005e2f3800568e38005a6e38, 0x565038005e303800568f38005a6f38, 0x5daa40005ab23800569038005a7038, 0x5e2a40005dea400051ea400049ea40, 0x5e2b4000460b400049cb4000526a40, 0x526c40005e2c40004dec4000526b40, 0x5e2f4000526e40005e2e40005e2d40, 0x5ab24000527040005e304000526f40, 0x564a48005e2a48005dea48005daa48, 0x4e0b4800460b48004dcb480045cb48, 0x5dec48005aab4800564b48005e2b48, 0x5a4d48005e2d48005e2c48004e0c48, 0x564f48005e2f48005a4e48005e2e48, 0x5ab24800565048005e3048005aaf48, 0x5a6d5000526d50005a4d5000564d50, 0x5a6f5000526f5000564f5000568d50, 0x564e58005e2e58005ab25000568f50, 0x568e58005a6e5800526e58005a4e58, 0x527058005a5058005e3058005aae58, 0x5ab258005ab05800569058005a7058, 0x526f60005a4f6000564f60005e2f60, 0x5e3060005aaf6000568f60005a6f60, 0x5ab060005a70600052706000565060, 0x5a4e6800564e68005e2e68005ab260, 0x5e306800568e68005a6e6800526e68, 0x5a706800527068005a506800565068, 0x5e2f70005ab268005ab06800569068, 0x5a6f7000526f70005a4f7000564f70, 0x5ab278005ab270005aaf7000568f70, 0xa1062010990620108906201005ab280, 0x9946201089462010b1062010a906201, 0x94462010b1462010a9462010a146201, 0xb4462010ac462010a44620109c46201, 0xa9882010a1882010998820109188201, 0x944a2010bd882010b9882010b188201, 0xb44a2010ac4a2010a44a20109c4a201, 0xa44c20109c4c2010944c2010bd4a201, 0x9ca22010bd8c2010b44c2010ac4c201, 0xbd662010b5222010ace22010a4a2201, 0xb5083010bcc83010bc883010a488301, 0x91ca3010bd883010bd483010bd08301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbcca3010acca3010bc8a3010b9ca301, 0x9c4e3010bd8a3010bd4a3010b50a301, 0xa48e30109c8e3010b44e3010ac4e301, 0xbd8e3010bd4e3010b50e3010bcce301, 0xb5223010ace23010a4a230109ca2301, 0xbda83010bd663010bd243010bce4301, 0xb20c4010aa0c4010a20c40109a0c401, 0xaccc4010bc8c40109c8c4010ba0c401, 0x9c904010bd8c4010bd4c4010bd0c401, 0xbd104010b5104010bcd04010acd0401, 0xbd244010bce44010bd904010bd50401, 0x9a4e5010924e5010bda84010bd66401, 0xba4e5010b24e5010aa4e5010a24e501, 0xacce5010bc8e50109c8e5010a44e501, 0xbd4e5010bd0e5010b50e5010bcce501, 0xa49250109c925010b4525010bd8e501, 0xb5125010bcd25010acd25010bc92501, 0xa4a250109ca25010bd925010bd52501, 0xbd245010bce45010b5225010ace2501, 0x9a50601092506010bda85010bd66501, 0xba506010b2506010aa506010a250601, 0xbcd06010acd06010a49060109c90601, 0x9c926010bd906010bd506010b510601, 0xb5126010bcd26010acd26010a492601, 0xace26010a4a260109ca26010bd92601, 0xbd666010bd246010bce46010b522601, 0x9a507010925070108a507010bda8601, 0xb4507010b2507010aa507010a250701, 0xb5107010acd07010a49070109c90701, 0x9c927010b4527010bd907010bd10701, 0xb5127010bcd27010acd27010a492701, 0xa4a270109ca27010bd927010bd52701, 0xbd247010bce47010b5227010ace2701, 0xb4528010ac528010bda87010bd66701, 0xb5128010acd28010a49280109c92801, 0xb5228010ace28010a4a280109ca2801, 0xbda88010bd668010bd248010bce4801, 0xb5229010ace29010a4a290109ca2901, 0xbda89010bd669010bd249010bce4901, 0x7ac831106ac83110628831105a88311, 0x728a3110628a31105a8a311083c8311, 0x8b1431108ad43110730a31107aca311, 0x7acc4110628c41105a8c41108bd6311, 0xab144110b2d44110aad4411062d4411, 0xac144110b3944110ab944110b314411, 0xabd64110ab564110b3164110b414411, 0xab145110b2d45110abda4110b3d6411, 0xb4145110b3945110ab945110b314511, 0xabd65110ab565110b31651106b16511, 0xabda5110ab985110ab585110b3d6511, 0xb2d4611062d46110ac1c5110b3da511, 0xb3166110b4146110b3946110b314611, 0xab586110b3d66110abd6611093d6611, 0xab144190b2d4419062d44190ab98611, 0x7b564190ab164190a3164190b414419, 0xa3584190b3d64190abd641909bd6419, 0xa3da4190ab984190a3984190ab58419, 0x728e5190628e51905a8e5190b3da419, 0xa39851907b4e51907ace5190828e519, 0xab14719073147190b2d4719062d4719, 0x7b5671906b167190b41471909b94719, 0x629062105a906210b41e7190b3d6719, 0x731062107ad0621062d062107290621, 0xbb166210bad4621083d062108390621, 0xac148210b2d48210aad4821062d4821, 0x629272905a927290b41e8210b414821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0xb2d4729062d4729083d272908392729, 0xb3567290bb167290bc147290b394729, 0xb2d4929062d49290b3da7290b3d6729, 0xb39492909b94929083949290b314929, 0xa41c9290b3d69290b3169290b414929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0x83d28310839283107b5283107312831, 0xb3148310b2d48310aad4831062d4831, 0xabd683109b168310b4148310b394831, 0x92d49310ac1e83109bda8310b3d6831, 0x9b5893109bd69310935693108394931, 0x839283907ad2839062d283909c1e931, 0xb3d68390abd68390b2d48390aad4839, 0xb2d494109c1e939062d49390ab98839, 0xb3d69410b35694106b169410b414941, 0x41082000390820ac1c9410abda941, 0x69082000610820005908200049082, 0x638820005b8820004b88200043882, 0x5a1020004a1020003a1020006e082, 0x4b902000439020006a10200062102, 0x3b2020006e102000639020005b902, 0x632020005b2020004b20200043202, 0x63a020005ba020004ba020006b202, 0x5bb020004bb020006e20200065202, 0x4c3820006e3020006c30200063b02, 0x4990a000653820005cb8200054382, 0x6990a0006190a0005990a0005190a, 0x6d10a0006c90a0006c10a0004c10a, 0x4298a0003a98a0006e10a0006d90a, 0x6298a0005a98a0005298a0004a98a, 0x5b98a0004b98a0004398a0006a98a, 0x6518a0006c98a0006c18a0006398a, 0x53a8a0004ba8a0006e18a0006d98a, 0x6d28a0006ca8a00063a8a0005ba8a, 0x5438a0004c38a0006e28a0006da8a, 0x6d40a0006cc0a0006538a0005cb8a, 0x539920004b9920006e50a0006dc8a, 0x651920004c192000639920005b992, 0x5ca120006e1920006d9920006d192, 0x6e2120006da120006d2120006ca12, 0x653920005cb92000543920004c392, 0x6e5120006dc920006d4120006cc12, 0x63a9a0005ba9a00053a9a0004ba9a, 0x6d29a0006529a0005ca9a0005429a, 0x5439a0004c39a0006e29a0006da9a, 0x6d41a0006cc1a0006539a0005cb9a, 0x4c32200063b220006e51a0006dc9a, 0x6d3220006cb220006c32200054322, 0x543a20004c3a20006e3220006db22, 0x6d4220006cc22000653a20005cba2, 0x5bb2a00053b2a0006e5220006dca2, 0x6c32a0005432a0004c32a00063b2a, 0x6e32a0006db2a0006d32a0005cb2a, 0x653aa0005cbaa000543aa0004c3aa, 0x6e52a0006dcaa0006d42a0006cc2a, 0x653b20005cbb2000543b20004c3b2, 0x6e5320006dcb20006d4320006cc32, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x334000001d4000001c4000001ac, 0x5740000056c0000056400000554, 0x5ac000005a40000059c00000594, 0x5e4000005dc000005d4000005bc, 0x68400000674000005fc000005ec, 0x774000006c4000006bc0000069c, 0x7bc000007ac0000079400000784, 0x8bc000008a40000089c00000894, 0x9a400000994000008e4000008dc, 0x9f4000009e4000009cc000009b4, 0xa2c00000a1c00000a0c000009fc, 0xa6c00000a5c00000a5400000a44, 0xadc00000ac400000abc00000ab4, 0xce400000cd400000bb400000aec, 0xde400000dd400000d0c00000cfc, 0xe1c00000e0c00000dfc00000dec, 0xf1c00000f0c00000efc00000ef4, 0xf7400000f6400000f4c00000f34, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x10540000104c000010440000103c, 0x11240000111c0000110c00001104, 0x11440000113c000011340000112c, 0x12240000121c000012140000114c, 0x124c00001244000012340000122c, 0x12740000126c0000125c]
private def c_0_0 : List Nat := [0x946000f941f944000f941e94200102a4093f2800049e06327c0049c93a18a4f0008708524e80087085a4e0008590e62646a8df0761c2254b02221c0003e515e2601d18e4f9034380007c85c0fc21c9060e80083b0e0f91f2, 0x2cf088000fe1750ae1442a8530a00049e0432b0002714de4e2558004eea4ca14aa0009c536ca895200250ca28410860ec2394f2a00043894d29c001f284aa3a34c658cf1a25300044495446ca50008d51b06e94800250ca2, 0x42c001492560644513e83c0008590c4398af1bc0e8fc0789600e8003e512e1d4478771221e44987b12a1fc418848207f1381749b4800bc48509000208888820001f283d07e104228491461d45287709a13c284d640143288, 0x7e934a1611b09c0025149e3ca13000428089532a430e850001f254a0f01021854ca90698c919693d0a0003e4a254681d4291880f03c0820f50c275508a04698321b28791f86c4348985d01d0001050b218000af9601b4, 0x87b12a1fc418848209c0ba4169b45e42849e0f069a18078000111875510a0001f251aa24358fc44a4fa2c4658b319a33c5a8d116e34c5d8bf1823081d4292ac5e4261a709c9c0be4ca9c1131f5112afc1fa752260c124a14, 0x8d91ae1486b1f88f255a2a2002f10123d84c0c069a754d2236150003e507a0fc218470961486b27c3f112c2a0007c94596751840138a14170906148004e29b4872140007c946a898961ad1e21487511e1d93e8910f11a449, 0x47889463c658cc34d1524417d09d34a18454000381024548a8001f283d07c1e42a50f082158fe5109ac8003c000a1d449678560001e4248544085f23f4080c88a2b457043a55900178912150003e40f21242a8cb1ba3346d, 0x224add5a99c07800143a3c0d61ed3c28700109d34a1850e002558bc2702f9380ff202911220003e507a0fc2284908611a2a9562e07e24121d095474698cb19e3422a0007ca114240784005e20247b09889030170ad15c07b, 0x179098638d34b07d8001f23ec7ed0021745484a2583c87511e1dc488791261ec4a87f1062120827082d368bc84c31c69a184ac08a142aa400000f922a07907a0fc2184729a0ecab179099222871a71c2388c744a1ac3da7f, 0x85b07800438418830001b45727d943a2493c084212904a87d5021111761c11f28e0008f11c08850e001004264d435d5fa2a4540015ea673687ed3522a0007ee55a000010985e1fb0007c8fd9f64010e6264578d51be0ecab, 0x4eb0ac88c315204f865a618ce000da2b948c914808ff4e844548943446238382878ae00137a718a48fc808fd5031480003221eaba290000827d44688e50f1300043842f0a8001f2861094001f285f0880043885d07c00438, 0x55c0010223f5043fd01a3e064a38004261ae8a9002723683655ca8e11c7d50f0421108320f41f8450961544c8a42ee2bc6747e0c93aa9155c3fc1102e5108b64e93e040aa5168004e519c808ff4469d01111152319c00272, 0x3eb1a11f42b48a4453a2af52044c658204ac9855301502a000808ff0e09594014327e1b1184680002ed5daae47c4047fa564e8a001113f52ca7065a2453115c3ec6755c0011aa3911119c0007f3ed27818c570000c888aaf, 0x856a2c9f46a00080d1f2450649d94942b0444f953469001270faa040e240546a8927ca98650204071a00022d84c35d00272176a380ac2a55c7d1018620e07d40a800870855570004009ca130d745a2ed472501aa8a95749c, 0x17a9980a80084c35d16abb454801390154a8999378cb4c2892342892028fd232822265054c2a61020cc9f46f4241bc0a800870849090008d0aee348ca54d1a91fa4650444c9f29851220437c6f5120011ba3b1111bc000fd, 0x45a326342a395d2bc002bc512b0055cad4788e0444ae000949280f28d24fa5328847e3fc4027595a0003842b94c001228701fea3234800552a9cc3c680007c95e2c01a6a24004261968b4002004e50986ba2d02a3c9280bb, 0x4427e010a934aea8018cab0403295721b47a0bc441415632c10841d9620021c2104200021c1f7960001602bc8cf1bc559f6512941290f295e884fc021540081571f44061883820495e00144a524a0b015e46f8ce7ed2ba68, 0xa9d5193e54e0014ba7b2892d0004b195ea26134b2966001449fb1769a259000580af233c6f1567d944cb245a0850f9fd1107f4004383fa7f4004b195ea4d2baa02243291e941200a125900095eb015e4678de2acfb289, 0x27c8441183352f2d400438422844002c057919e378ab50e9d5424b410061ca02925022265a0003fb2c657ac05791be33a894eaa10404b42009a05d9114a2a5c6614453a9d844cb40002acfb49e9680c1082a7516a30364b4, 0x5129c1290bb9700025b29305e4493ccb70000f82028096c0024f031510a313d93e066aa5020cc96a000feac057919e378ab5132cd0f888458a1e589f68d12d0384b596ca214613e968000800ff4d12d80046893c9dd23831, 0x972001602bc8df19c55a879632d12bcaf3faa2659a1f1112c1162a096a4014207048e4f953aa996e331024b800061c0f2a055c08a5b8004aea4c559f693d2d43806c8572dd45aae1f92e25a8005264493a27947a0fc880bc, 0x966000feabc580a8148caf0de9dd090330fe08d4bcb10007d9438620461f9572970652bc002bc512b0233c6f1567da57cb13fb27943cb343e2225822c968a4d2baa00632d4802840e12e108862066aba5c9fd00008810297, 0x60a5e5a0000c4ab8198325612cc001fd512845444b1966941290f247f2d0379f60c40cd572b00652c4002774240ce5a000510844feabc5812cc379f650e188372ae4ea0883f03252f2cc002114ee84819c9e47e0c466297, 0x5123c866a505403325a8009627f544cb43ed0aa5aa8c48c1bd3ba050ff098792509652dc110cd5401fc002974b82f48a26896e00153cb7552a949f4b5001278312ae9672d018a9797208d504b40012cc312ae93ca4d58023, 0x3fe0003fa049392c544cb54a4331502555231a0c38bd546a74fd2b027cac0002894a42f4feabc580905462470de7d943ab01008513b0bb1a893d5800096e201582b2338ac0004b75661fa5b8004eaac03806e0629ee5b800, 0x52f15e58800513098794b54a12c92e0bd17c9a1580005121fd024b11e4ac12807f000a2658c265601fd024b24b82f45f26856000258ab0552a949f28c0fe7f55e28958091c37a8743e1b8442753fe1f8402979620021c1ff, 0x96b2de5a80096e9a12a902286a125b800202a10811444af2dc0025c0fe7f544a6d4e32d5501435090acb38fc5172d4001872889de2ba953389355990e96a0003f9fd552a952e4b14d04054242b2ce4f945a5c0004093b914, 0x2889de2bc2696494064a95338acd42143522a8d342bc5812bc3ea308d27d50f4b4111078fe41f86f08a1ac2586c84a578008670ca1b00086b0da1a8008707f0fe00050f2be349f595e000f944f89e0021c4508a00003fa5c, 0x41913a5a44d0010e105c4e0007f544ab096a7ed2b87f2889de2bc2696494064a95338acd51c684d114227caf54f1350944e9692e0fa9fc95d1340049e0620bd4acb80007ca2744e0010e226c4d0007f544ab096a7ed2b87f, 0x47b13c002894d0ac1290bb4a295c3f8cc288a45421111fe8f6268000feaf144ac084cac25a9fb96495d342508d032551c4d89e2222822320291615aa756000144cae95a8da2800043c87656c4f000a25584b53f61fe5bc4d, 0x4ae9a12e4b51992dca22815081c1438ab30e8c1340005601fcfd22396851102a810009a144ab04a41fc5da5149e2f626a561a913cb3c505029a0002bc581141118700e28f11c0888a0000811014d1140001fd4eea122b8ff, 0x446330a22aa89a001342895609483f9fd578b013ba8448e8165a25c502956269435020022baa954b2c54b93e3f42065328789a0005dc4f502000fec574d0a25582524b92d4662a030e9694a9104b800144ab04a41fd5e2c0, 0x5265122825c0001fd3428120459d44ab04a47f62ba5c2009e51ea865144405da0b4e03f1058003e50e61d4473ee82e25c3b0d71209f44989513469cad42e8543120b00113d2b04142d2b400144044aaa278004a487c38a1e, 0x4d0919442a74d0000c387f28850d3ba683ec8c03ea9552c4453400045e8c045a3000127a5c03f55c9a000187520aed471112888f93b9438aea5a33c6f0fa1c143a5c0001fd40967416a4d2e4682890ad4593e54a1fc00277, 0x41e84837a0f0010e107a0f0008a9000154ae8b539426176940790c94b84047fa46510a9d3400047c91489aa74ed0ad2e00002a8012ba2d0fe8a9394264ac9c4669871769713420347c9141faa79390ac1923f454000c38ff, 0x829a0faa905382344491143a8bd1b24c8ae1ed5a0150000fc20c9c4d0002152ae3e8188469f54b80012a2211ac22cfa03f0832711500002a8012ba2d0fe9ca1322a4d0951108d6116940fa0f21920fd2e49e2027d9232a7, 0xf420aae43200136a6b27095d064ac41e000da141113292528ff952405004a84d64e12ba0c958800000893692aa55a57958508fb2051020551fa891a836046a19400002132004e40552ba2d0fe83d150bb4a03c864a5c, 0x3f43506c25051d2b0a120517c9c9370b8502001552a618ea38001f218e31c001413692a87f9014e29b4fd2271700f62bc9d55c10540aa045b2b102a810009d148142040a81408003e42e05c00036895d504ab4332a0ffa2a, 0x6d107cac2848150922d5122e10ccab4d47fd5843988f1c63b0c744a1ac3da994fc44e240008711d6238008711c21c8003e434d58000282a04380894448d87f9019429c536ca28410860ec2394ea04001415029550c9f5, 0x2009c1202479504507e2374ed2991500095850902a2d170911392190005050022a1fe8892a86e4328dcfa9fa1a83612828e958509028be4e49ba54200000800da14141e8aa5614285481516a891709a138cab5031213922a, 0x620cc1faaf454001470c7851124004384148280014145495a244ac28461d02aa85488b463a2a0003fd1106e554a992f28e3f640102a4048e4fa102810e08de50ca28900013b211066a04001411fe888372194bca389c1fb, 0x57eaee259f640a50837a578ce22a2680093c08419a9889600136a094d64e13720c2020853b28e44844d2929817a204199f58940021c2094120025614240a964001411fe9551520a4d89b92c93820095a274493f68152049e, 0x481278200315403581fa4a55c85017ab189a000a0a0045512a26c502029d88a113480a60a144a0008aa55ca82828890c86e46e1c13b114100a62280002828011544a89a8652f44d000949001412022f53b25140844d488d6, 0x4ae83e281142029da268004948011526695235e524aa1561f51bc5756aac50a44a0005052ca4a51c928002594008a8a0a5289499a54ca489a928fb0ab0de8dd2500093c102552a00623581fa4a55c85017ab149400129205, 0x4948011514151d0980ac4a3ec8ca4f06e17c99936a271ae1c255276062a04ce2b183a2f80044a4487d9252004545049c0be4d714080a7640844e258be000928a0a8e84c8022544d1ae354452bf57686a52088894001154aa, 0x9588b4659f685489d40c4a07f1424e49d4130a0172192269214b0c917c0025642a5251c0111878508155222d18f0a0002765245123800007e7cc464579551400025552240489a768940015fabb560a04002714da2e113800, 0x51d2aa1325149e0bd2928f1b032226a56412000a0a6807e8aa4e2093e72784586f4448161328e44e2e21426f22643d4b248192824000be282af92aa9d574ac21325149e965290c85402f511a5611c800001414008a9250be, 0x8b52ca09000800a08d641232c6ba8e4af2a80a9fb44e83e544a40faad55890e4000022bc9f8549a01fa2a3f089c002594a4a390480040082500000412865048008a10aa4f0310812a90c80017c50504c2a55d27810840, 0x4741ed138004002f95ea0f000505001f693c08420232954a803722707eab817ab556283c46a374761ed00000282800fb49e042101504aa44e0fd5702f562ad51544d42883c000be2828015f2ba5608255008c8df19c55a00, 0x4722ae140003ec8492506f51f28e1020c2012a53593857c0011ba35156a3c0028850c59d2500017c8015eab9560824a0caa54089e37c671567d943c9f11aabd5699c44e0003722744e0015eab950f15d5699c0faadd59a36, 0x48286c0042a18f1d551aa594c61d474750010a8fb0cc044810fa87194c000a102054d1d40044d4c31a0a146f0011295f4a384308e53ca8854885141f82840803587b51c906280009564022680041840254a6b2711280023b, 0x43095a20c49001124114410010e1042080007ca20c3d0010ea1ec3c878000f943c8780021c43d87a000f943b8760021c43a8740000aca84187ee54a6b2711d4004a357d12a5442189b08d394a78a02ecf9c6f8ea86c3587b, 0x8163ac4957d28e10c2394f2a063cad44a1ac3da8d4ff10554a0017cae65700018f0a8fb4419392b9309878d0aa0104410012ad221123f4adc40cae00031d5825895a0015f42a8748321dc3c87d0fd5843d8848209c44e, 0x9620025786f88200251abe3ed0a035a1b5192bd02a8d8eb1265442184729c3da784feac21cc7118f105302442029c90d800518a28b3caf000af8fb4280d728d0da058eb12610c2394f2ba32c665601ed3c21b0010e232c65, 0x8bf17c001f28b5168004388b1160004388d71ac001f28db1b40043b8dd0ea37000946af8fb44140b1d624ca884308e53cb10f689463c658ccac14288c57aafcda4b10007da20a058ea9e258ab08e30e65880095c9fd3e457, 0x54a4f9220008cb1995f46e8db1b235c3b8751622cc5a8b71762fc608c32a10dcb10d70a8fb2058eaac25a2814d2231352c04880fc0e81d0010e00e81d00085a594b40010a8fb2181b07d45588d4752c8001f28c318400438, 0x4ce9a84622800107e5642a3ec82516a5240b2d1388bd4a287838a0447e0c9488d6082a09048001769451e8bd222959488d89680013927027088d2b4a583e0020f41f83c001542a427ca900042a94c910100ca405298002a9, 0x52444d4883f93a80a318cb8c892c9c0814d48ec4624200089a324640012b21521842d2701fa7457a444da26a2249dd25940196325212420010a8fb0bb47a80888a9107eaf55fa181b06d1021f54d41c48927796a00255a28, 0x8b71762fc608c21ac7e4ac8547d95218783e825582284843fca12591963248823e5229f6592bf524864ce248220001141114912d50b26857a6d25526a2201f5131100009594911396a002561f645061e0fc2a96a9095fa56, 0x84507a3306b8b31b22d46b8b71762fc608c2440a10205612724ea1804518a31abf4ad1909c26a1188ed1c8ab2200025622d40a50a15209040808a1000196329292090011961dc3a8630961141e8cd1ba36c6c8d71622cc5a, 0x368aed0480005c8602083d560ae81700027ca495083205c809582b687d0d21b43c1f909512c220f707817000064ad15919c4040010dcb157c7d80e86f94ca915311030ea940e8009590a8fb43b8b119618c6e875096368fc, 0x44c002151f64328985c20c89d0f09c43e4110fe2143d4320024e13e95a894359ff1568d91aa0907e23540a260004f817219560a850c2190004fa1f43c1f889435c1e3f908855c2546f0d904c3408280955a19000af15d08c, 0x83d0022744c8a100000576ae4da228000ac04421b43f27e142400de8980001d8ea9490d80057c86e5886b03a4f912ca88931d502c4a94ca915522630e0740021927d2c10643c0d70fa1fa3387b1090413895295a5a4a5, 0x60ab9052030c4446272214d62f4379384088923520f4660025646841e0025020041e8000020f9508724f03055c8283111189c884809130dc8fcfa0bd41e002584494368700044d4e444654a2120244c3706f47e8705ea0f, 0x93d27e1e030954ab90804007d0f95ea263f00025020046696626a7244895c8886f8a07e0202284ce898fc0009468ce5442089a8e539111952885379130fc1bd1e06b0f6a2d3f0fd46600251ca784308d1c8008748721dc9e, 0x44c0024fc573eca3d0800094128cfc2109510811cc4d8de8990006b0f69053c2b018f19a329f80007d915c9f0f6ae1130003f12821d21c87727d5a2b80f68010f8c741e8d1080000df0a100000940801199f89510e90e43b, 0x844ffc2b0e08d91c0ab49000045a100fcae15a4b083d08a12c3186c31e1a4354a28cc6c470476049210120012b14829e42061d21296198908000234081c0a227d484002562373fe22c11a9e476000fe4374660014786f, 0x89a8925602353c0cc00030064abd590004200cd578330010e10720e0001895749e5568615fa180000fc202c05560021c4515420021c4554fc0015f24893c1892caae5760fc202bc4ce000312ae93c1042107f04208150259, 0xdc1f91f275568ae045c5621d13637a724568925625417604933a7e8a80cc09000542afa29c9e490189572185609641983f0808383faa00400cc000210801fd0700057c920311fc41caba5849e066ac95c10e02a9012506d, 0x338ad15080055d2765624e5208381fa7e000aba4ec9f060ad12700049c8415bab53388b0001f89400491aa3744c8e0fb44d8de9c9124ac458884639111fe9493a8bb11a946380bd0f8958c38cc52c0cc002264707d9084b0, 0x3fe81038a0c000832271384d69b25a20c0010ee18c3a84a8e61141e56c0013f0623fead91b2381569f8004ac4fc07e5c2b40c47fe4f2a11001f91aab65381010727711b1c15b00095807e5c03e1129de382b6000acd58880, 0x8fa7dca2c95320538d2b4928a002494933ee000f91675170ae161f71f90b61742f8610c49f2588650cd301024e4a4889a3e4f42f48799c4dead05dc344a234c6980047e0c9488411aca09358003ec8307e2254c097c358bd, 0x4d6404388d346e10548c524120c8da03d49b274182745665155c39e738e29cc9160906801d922682b841ba710007c85b8b7000d157203b07600244b9f318ae00039e7386f8c6000924514a280028a67ca280028a630a2800, 0x58e6a400037352b1db88723520000aa0595e9c5442862ce9c40001540b29938a710009c61d4b08761ac9f2254e20015227130eaa95313e4e20013893e54aa988827100107e5a27117a94537cab02a816151f64b08950606b, 0x58e001e4bc7398ae8002df6806941b3c950c001cc83b9602dcd49226ee46c28adf6800d4288006eee64fb07d51e5c84ba860e4c45440bf0a2b6428800870b31440006e2ca4d18bf656a18001f60fa6a5960bf652b6439051, 0x3412acda2744de4595c0480762dc86b902809e4fe20102b1a13889b2f06a491377236e0828a86574718df935838f689b9237f2fd8f78510010a96641c0c27597241b8324d49a8000c217e0d861000b1cebacc00106e0c9f1, 0x352b1cea27100105e0a9f1352001eebdf3b24d4003d97b67649180057c7d80ea8f8821be534b083d08a12c3127ca9155187432832150fc4be9805ea514d6404698414129614883249b2d22903d93a0c159945318e65ce39e, 0x8624f9522aa30e8650642a1f897d300bd4a29ac808d30828252c2910649365a45207b274182b328a631ccb9c73c6815c0484de4593a1b49560ec28b794e2e008dadf6800d41d8004e2e0dc29c34e200091b8326a70dc81c9, 0x73c681379163189d0da4ab7320ec8db455806cc1d800837064d99b3000b015e1b2580001c718c732e415c42a73c12028b7e236a195d1c683906c9b91b00070dc011b5bed001a851000af8fb01d51f10437ca696107a11425, 0x50c8580003f236a48112c01aa10102944554a989f11b000858da1b257846c002be3ec07547c410df29a5841e8450961893e548aa8c3a194190a87e25f4c02f528a6b20234c20a094b0a441924d9691481ec9d060acca2b9c, 0x2fa2895e32e2deb00d1342232e09fe1d4234ea5d31d9234001bd87d6e0db8393131362149aac00005dc9e178246f746199363caf0001f218630c003fe804570cb1ad6a6a18002b8854e782439c22c631bf1c6792f1d5d11d, 0x548aa8c3a604328312fcb49569be150bd4a29ac808d3082826291b45220c92683d93a0c159945738e78d003b58e8593a14040246ccd16571cae0241163189e4fe0158d0895c037b38cf28260e2384b7d69a8620c3d0900bf, 0x649365a45207b274182b328ae71cf1a0570121379163189d0a02013692ac0aac771c594cd11b42c468e1b9450c16075ae35ae4287c0bf642cb86311a0007c8630c6000af80ecb083d08a12c313eca3e2093e1f896037ca6, 0x32075dc517d17eb01f00521ccb54548002a66a8c9b4d58000112b0d6741c8323492fa000e4bc978e730b7800076af8fb01d51f10437ca696107a114258624f9522aa30e8650642a1f897d300bd4a29ac808d30828252c291, 0x51e46854abe96107a114258631049f06f94caaa3418554861d0ca0c8543f12fa6017a945359011a610504a585220c926cb48a40f64e830566515ce39e340ae02426f22c630a02793f8804da4ab02a724b7b796fc858a71a5, 0x4d6404698414129614883249b2d22903d93a0c159945738e78d02b80909bc8b18c4e8501009b49560563411a30a2a5c037b3aede5c41352fa0d4671a35a6cb85f8a90007c8670ce000515c034020c3d16017d0007d81d81d, 0x6f2e209a9c92fa4680038c006e5cc61a53425bdbd8046f20d4d22df6844648c800318e65cb9d70080023fc8100601241c8890c00c0003b57c7d80ea8f8821be534b083d08a12c3127ca9155187432832150fc4be9805ea51, 0x8a40f64e830566515ce39e340ae02426f22c6313a1404026d255815152e31cb803232469bdb8a3925bdbc94e320b01f00521ccb856a8f62102fd8f0c130a2a4000ce15ccacc28003e42b8570003e43046080028ae5cc6004, 0x909bc8b1404032ac0ab8c72e00ce496f6f2538c82c07c0148732e15aa3d8840bf63c304c29190000ed5f1f603aa3e2086f94d2c20f42284b0c49f2a455461d0ca0c8543f12fa6017a945359011a610504a585220c926cb4, 0x22c6313a1b4956e288c922682b84d5037070f7c8c80057c7d80ea8f8821be534b083d08a12c3127ca9155187432832150fc4be9805ea514d6404698414129614883249b2d22903d93a0c159945318e29bd83b738e78d02b8, 0xb03ad7190a1f0c848c80028a631bcb8826a9c4be9220002a55f1f603aa3e2086f94d2c20f42284b0c49f2a455461d0ca0c8543f12fa6017a945359011a610504a585220c926cb48a40f64e830566515ce39e340ae02426f, 0x51f10437ca696107a114258624f9522aa30e8650642a1f897d300bd4a29ac808d30828252c2910649365a45207b274182b328ae71cf1a0570121379163189d0a02013692ac8c91a1f64345b9223aeb31c711b42c145ca286, 0x8d0145bcb8826a9c41a8cf2a66a8c9b805beb4c830f417eaf18f32c1620d4001f21622c40039c73c6815c42a090458c603d93a6d15f1d7598011c711b42c68828b447284287c0fb0a20007d90d6a63ec000a9076af8fb01d, 0x4129614883249b2d22903d93a0c1599454e89be5598c0762a48c8356f6e1428b7e5746941a80039270dc7051000af8fb28f8830a820a0996107a114258624f87e25828ae71cf1a0570120c3a6022c630a003d4032750c815, 0x35ed507c0007686e4edbec1ba000e11c350c33c0019635a571a98a90011f63fc81003208008000031f4008009123741d80057c7d80ea8f8821be534b083d08a12c3127ca9155187432832150fc4be9805ea514d640469841, 0x214e41cdc1c386190e42ce7ee434a5996696464003f735aff5fd9ef21a000e4ac7214000390736fae6dcd1c71f600244c8a3346c8b2801152515bb9d491633e00bff3dea18e237f1ba780070f877a6f4f4c0e1ba000cc160, 0x232000e34952980008d9c9244000d4ac738c46c0003d93b0a8262be0e61916711a392428a69a933446da611a000af8a283d93b0a9c839938652ca611a33446da611a001070e410d366d848d00028aae24548b00200c6e8fb, 0x51f1065841e8450961886f94ca909f2aa30e8647e25f4c02f5288350770a90626b20234e5a0418a40f64ea094b0a441924d060acca2ab808d228a02794e87f10081544b22c7104c5a625d6088223246a4a495244e65cd94c, 0x30a002449b72fa0015f1f603aa3e20cb083d08a12c310df2995213e55461d0c8fc4be9805ea5106a0ee1520c4d640469cb40831481ec9d4129614883249a0c1599455701180a8521ccb54a680078af0ce611a000af8fb01d, 0x55461d0ca0c8543f12fa6017a945359011a610504a585220c926cb48a40f64e830566515c53856f60d48d2ba29c694c82c07c0535d017d30a684ef14d000fb9f91952b06acd01a1000538d299069c680003d537eff5fd9ef, 0x51f1065841e8450961893e1f8960a2b8a6f6894c2c959281cc322ce1e85486195335464da50c30010a9f03a924e1519dad518630c00145714538d299059cb003238b30a0015f1f603aa3e2086f94d2c20f42284b0c49f2a4, 0x4c02f5288350770a90626b20234e5a0418a40f64ea094b0a441924d060acca2ab808d228a02794e87f00ac6844adedc294d2e425ce1c8b1c413160882186004018dd1f6429cdc1c0c8721673f721a52ccb34b1040015f1f6, 0x5b22dc618f05c906c82118636c98321cc38a381c248d3b23edd28b7001238290e65843ec001cb395070700003e4380618001361a04c9237bad6cc9868000af8fb01d51f1065841e8450961886f94ca909f2aa30e8647e25f, 0x326434001f603aa3c37cb057d1047e41e8450961893e94c97d522aa30e9805ea194190a928a6b20234c20a910649365a45207a7f24e8305664655d14e104640340350768252c14557011a454ab02a895c839938d071cd861, 0x29c6408d9d721a48c9a95321a0008c88257c7d80ea8f0df106534b083d08a12c3127ca9155187432832150fc4be9805ea514d6404698415220ca5a45207b274182b349aae8a719016e46ceb90d2464d4a98b700048c9ab5b, 0x6520b0160000580b60e02c000afa150325665155c10d794f25e392009cb4d6f90423052cd4ac71866699414d3b07c5c21c0388fd48680039472de33ca38c534001d774048c9a97d3c854cd51937dcfc8ca958356d40a5800, 0x9681062903d93a8252c291064934182b328aae0231fc2809e43ecab02a81c5b90d7320b0c81c68380b4308f05b20b00041c85506c169375b2b906190464e0b4000618370660e1f105a002153ca792480272d35be30c822d9, 0x548aa8c3a194190a87e25f4c02f528a6b20234c20a094b0a441924d9691481ec9d060acca2919058e008d02c000464412be3ec07547c4196107a114258621be532a427caa8c3a191f897d300bd4a20d41dc2a4189ac808d3, 0x6e149ef1d9628461858f6210d343400026a39858bde6167648c314208000bb93c2f048deeb5b3262dc000ab0e27f21ba3f4050d21a882000469ddbbe378184004385960b4002be3ec07547c410df29a5841e8450961893e, 0x8821be532a496107a114258624f955187854865060fc4be9805ea514d640469cb40831481e9fc280a464e8304f28252c03249aacca2ab806a1181609278a469e304e05a1d0d33778d05b41da7486c2085b8685804d4822c2, 0x4b0514008036eeae13046885426cbc314230525858b11ec4216131c06e148869193a80340600a39a621d5b72356028003d67ae7108c8002b86b4cb35121a001d01352fa6e0d51937dcfc8ca9ab6e42dc003c303aaf8fb28f, 0x523274182794129601924d5665155c046124f148d3c609c0b43a1a600200dbbc682da0ed3a4361048943406716e26cbc00a3b255c1b9047bcb082a00a0006a8c99d439a43406837000af8fb28f8832c20f42284b0c49f0fc, 0x4f21f4da11a78af0de31a609c0b43a061014e8cdc3ad3786ec1bc14014000cc1af6e80dc00035058185e181d57c7d947c410df299524b083d08a12c3127caa8c3c2a4328307e25f4c02f528a6b20234e5a0418a40f4fe140, 0x16e000de1bb8282c4001a50d0f243400034a699e38680000d4fb01d51e0b0492be8821be532a496107a114258624f955187854865060fc4be9805ea514d640469cb40831481ec9d4129614883249a0c159945570118fe140, 0x8624208c906320ae9e4baa746f28271cd370b19ee3a0230149c4ae624e4200013e8d0d3ca7139574d9dd1b743026e1d69190001f482108210001a7866746dd0dc1bc75a420001900e8f1c8200028aae058bad77e5f4dc1a1, 0x2c04208c09b1f72348c90469e199ba1bc75a5f4dc3ee7e4654d5b730cc0015f4b083d08a12c313eca3e151191824e560b4f04e4640009b2f0c448c8002464d4e69180007d947c4157c580cc0925710a82307d96107a11425, 0x342ae83400057c0765841e845096189f651f1049f0fc4b01be532a455461e1521941897d300bd4a29ac808d3968106292090141a14883249a0f64e8305660d4160b71251a0b683b28aae02348a3f85013c87d3692acd7998, 0x8201980002c06aaf8fb01d51e1be20ca696107a114258624f9522aa30e8650642a1f897d300bd4a29ac808d3082a44194b48a40f64e83056693504a580141983400a0001a0de40d81e7c03400028aae2081bb75a5f4dc3b0, 0x7586d82f00085417899ae90bc0015c1072400ddbfc1437a4100006681b03c5b9f077c2dc001b481b03c981b03e0d1e081062406f45bb2616e000da06806f040dd98a81add0d80b70006d20a1bb315045ba1b00d0000de1bb, 0x7544604d8fb2100003a874754df5d31be3b241c8380030e264bbb1420e00209c0f39a410001f60faafa15032566515d81b80bd04df31982c00dcf395b0ea1d1db3b26bc6542f0007607d83e9040bd050d783768e1d09837d]
private def c_0_1 : List Nat := [0x548aa8c3a194190a87e25f4c02f528a6b20234c20a094b0a441924d9691481ec9d060acca2b779569bcfe1404f21f55c0350760b24500a91638823092098b044ba741082de464682db0d84122520904cd79982c041da7867, 0x93a0c1599456ef2ad379fc2809e43eab806a0ec1648a01522c71046124131608974e82105bc8c8d05b4da4361048942f1083e0592089af33073483b4f0ceea88c09b1f6178002be3ec07547c410df29a5841e8450961893e, 0x592280548b1c41184904c58225d3a08416f1a0b69b486c20912b770bc6f0589cd06e41c1b80057c7d80ea8f8821be534b083d08a12c3127ca9155187432832150fc4be9805ea514d6404698414129614883249b2d22903d, 0x4e82105bc8c754e988c0991f619c001f216a1780001d960af8fb28f8823f20f42284b0c49f06f94c97d2c2a455461d300bd4332d255a6f85483128a6b20234c20a918a48241924d07b274182b33f85013c87d28aae01a83b, 0x1040015f1f603aa3e20cb083d08a12c310df2995213e55461d0c8fc4be9805ea5106a0ee1520c4d640469cb40831481ec9d4129614883249a0c1599455701181609201522a458e2098b04fe1404f21d01b9909569bc3e897, 0x4c02f528a6b20234c20a910652d22903d93a0c1599064b12ad37a0949a7f0a02790fa5155c0350760b24500a91638823092098b044ba741082dcda01540e6f0589af68e1796e86739a141442d1104f71730b30a00008c09b, 0x4be9805ea5106a0ee1520c4d640469cb40831481ec9d4129614883249a0c1599455701181609291522c7104c58225c0a8b324eb69ed8521320001babe3ec0754786f88329a5841e8450961893e548aa8c3a194190a87e25f, 0x4be9805ea514d6404698415232d22903d93a0c13a0350768252c03249aacca2ab808c0b04948a916388262c110825cda4ab02a81c4cb465cc0e41c8007b8028fb01d51eafa20cb083d08a12c310df2995213e55461d0c8fc, 0x652d22903d93a0c1599064b12ad37a0949a7f0a02790fa5155c0350760b24500a91638823092098b044ba741082de4606739a0e48c0821f619c0000a3ec0754786f8551055f4a696107a114258624f9522aa30e865060fc, 0x20234e5a0418a40f64ea094b0a441924d060acca2ab808c0b04948a916388262c112e64028067822f0a099f00a00001babe3ec0754786f88329a5841e8450961893e548aa8c3a194190a87e25f4c02f528a6b20234c20a91, 0x9569bcfe1404f21f44b8b70ce6bccc16069e3d0a73aa0727341b8003682c608c133607c098068828d1cde92064c19c000370147d80ea8f57d1065841e8450961886f94ca909f2aa30e8647e25f4c02f5288350770a90626b, 0xa019c1b9181043ec0500057c076580370a0028fb28f0df0aa20ca683d08a12c3127ca91551874328307e25f4c02f528a6b20234c20a919691481ec9d0609d01a83b4129601924d5665155c04605824a4548b1c413160884, 0xaf80ecb083d08a12c313eca3e1506f8832987e13e548aa92fa5830e5010ca604192d05ecab4de945359011a610548c524120c81ea4d93a7f0182745669e4a287d5700d6450460760b04900a9163882648c58225c420b7, 0x568a4c3f03e080a3d1205089a3fa5b06700098c889fb4e09007e10095e140004383fc0e40002c06aacc1ba024647fd50835000acd58a023387fd5a0ab1008d81b80093c080162b3562a40ce0405260d40049e93e0c15a02c, 0x1092793f035470ab8311ff5428414984007caf43e8003ed2c0050841f92b40aa5213200147c4110800123a8584c35d5eabf3681f4002b695a05433a0548127d59ab13381a0000154a52c00549e4fc0d5570390c47fd50c9f, 0x9de582384481f8282372703ec83000480a34fd8704cc9186c8fb0011a0658d3000acd5899c4ee35d3a4a40f88dcff86e4040e45b8008fb248fb91516667e4a9a52e0471958b5001248b58b30012c0340b81f8ad83e899, 0x58420ff919044481492a908249c6c9414c88fd450fd266001028151b23f11fa8d20249c002230440794ea22082445331200008dcff87e4040e48c80051f274fe0ab3fe809598308aead08400057aae5438ab46c8e844107, 0x568a4c3f04007c4f0281490012782003e57a3fa5b44d2003f05aa21516aa8a093c00091e1328d16e8413b8d72664dc6aa5026e00123c2651a34d550ca55250c6624626e00123c261a6aa9468b7960ad13b90651e1f81c907, 0xe41c2acc2b60003707046e55c004b00d02e07e2b626e264424af93c9f81aa38448aa9571000c47fd50a10568a4c3f04007c884281411fca2ca68000fb2c0340b81f8ad85a9371322124f27e06a8e1122ae0c47fd50a10, 0x3ce620004118267c0c28005706ecc63852d65b49ab802f0604001232e4490bb1772f00008e1a52e0cbcbb8002464d4d5172000de53896d000ae0dd98c70ae41ca15b3ae0109a1b2306e38b21eb8045ac001ad2585f19a964, 0x3ce791f89a4000614f84123146895c1bd376e78c500034702cc41f183462000011819070c29883e1048c51a25706f4ddb9e3460023e9f733e6880049537e67c0018a7fc7acf6bfd314000f61ee7fa628003e9816795f93f0, 0x11f4d19a238d20a02c8890921cd30008fd200d1800310690f39a9236fc63eab86ee6f4ea39e7a46dce93d1310001f7bf02fa791c711b3ba77a3e98873c6f4c4000912e54c6188000044d1ac7310629f51e4348fbc08800, 0x2fa6da3e9c6367060f29e382e6f8001e42366cc003ea828045d89b37d279df7bf02fa6da3e9a6236790d3000570e78dc9b6000620d32b83606f4f3b9e7defc0db9b3000fc4c42b837ae78db9b8732719bb9d47a4f44e91b0, 0x1c00008bb1828fa8d31be7e2fa4d81888fa7dcd19c692d0160c48838071e414879086200047d34671cff48393481de6bcc3a471c0049793081c0048590c7f8001f78fb26ccf9c70005f4f1b8e3bc776011c000079df7bf0, 0x92c701039c73d7049f41f03bafa4df1e541301241c8890c698003cb3a2f390480071ce0ce89d67b871c00499934700001ec802ffcf79b00006fcd1003344001f99ec7f6ff4f79a6000620c2811762038c53e937cf4c9a9d1, 0x40e71d04b853a2831f93f03480380020c7e2774beb834180015c1df372e61c21d8418000de18c4120023e9f792c71c0000171868e4100890921c040009100200400031061408bb1830698d149b360e42011bc3191f4fb9a3, 0x3ac74201c129107c0ff3e99066f9e700e000620c280e380ec408a078fa718041a2360e14de40234c6a5c1b793d6726093a33e06f9f4a1600070104b8a40e000e89233800000718830a045d89d434c6a4041a29366c0e0402, 0x6b49617c6667f80039e370e11bd1c572072cf239858e4d0d918366a70000394726770f6bfc34c00008c023107b5c21a3001009c81ed3b0e3cc40003b8779ff811000ec40898830a038e03dc40f1f4d19c634c020d4a16, 0x50a97c001242ec6a9992850006f5359d27089bc001ed3d3001fe1da4d6001cf2b8376616099b77d8fb8dc1a334c859c03c24be97c001b38187191939937097c0018c7328c8001ad2585f0e01d93a4f69ef1242ec6a8ff216, 0x728ff0f525f0006c2012d3000825c9b8f7087f8ec1b0720b2c003af74474d63000578ae0f3bec36e6d9610007d6fb4f3abc0006acbd128664a20001d139ef74e780073cae0071bb82304d2f9ab2f44a135a6f708765ed3de, 0x5ae000072d73da7a535c007f8af0d692c2f8ec16c93436460d9aad700042a062d9000e3dc21e53b2748ec41c7b4f78ea2d700122e462d5000e795c00e36e97e0a41275c61504a0739e490bb1aa510fb9612c6596711699fe, 0x3fcb8c001bb36eeb56e800829048c2a073e073cea40b8147956d0007307860b1e53c20016bc1430a7456b8004beae1cf48a01c6ee08c1375ab564726f7daaf16bbee5ae0012fb9e5706edd69858270456bb983cb0620b1f1, 0x5b40020a4123e061504bee75caf1612c65ae75205c0a394b68003993c86a56b8005ae48c9a9722ec97c9225f00097dcf2b801ca21f5bed578fb8f0ada376b7608c1330aec16cae3708764e93da7bc7512f8003da7a6003fc, 0x38cf09868005cd0316630b000614e8ae600097d5c12326a5c8921765b46f6099bb3185b5c1b803d65dde12d35c87f96d0007fcff0f61ea822b900000e2464d4921762e4a212fab88286156d1b97da6ddc19ec3baff9699fe, 0x73cc84c6392728ca4f61d0820cb0002b8704019933283545d89232f652001e8bde7c06e4ecbd2650000d597a250cc19300081b03cdd3210004d4bc31e0006bc9797f626c500011c2e069598b13000631c037b5b4c2d73004, 0x56014025b7b3786309e24002b098fd8ba16a885282aa19447800062096478258003987c09c11e262ba08f000302ae0dd98c6f6e01869a52385c18a31e3a2cb1d81bf65c7acef400578771933ef65800200bff3decb80039c, 0x40acea150d9368239232bd3fe40626202446a454eab303c0c24ea9d0010761a01595ace8000bd202919990001142303686f5001b4000308aead098800960ada4f05d4fc0d5570390c47fd50c9f568a4c3f03e080a3d5ea24, 0x282aa45aa096f67304a8e1604254001383eca3c4642a4a8d04112921b28fc7e941500d04001f651e2315525e27c211a020551a940808f248cd040000a51acc94ea66680000fb01d51e2311400a51aafa5841e84509618c36, 0x4ba32c708001183593ba5741632c4a8003eca3c3f23615715e15293118228900954a698c0f1115249902081e0007d94787e46d15d4986d960230452bd5608140a8fc51b098778ab14b0a9a0911444089490d947e3f540243, 0x11a8a4388ab4ee8d840831942935094a221d08653c23062001480419380c12824c1e4324faa9c11a2250ea2f46d15c3dab44160000ecb057d07a11425862029028bb1c23f05c28d664951330cb19495d4e8e100005463a61, 0x4eead01807e9388891b2020442ac45292446a70188d9192991232431fa82c0025484c0c5058f21b094018800854ab83125c3ea2ec469f9416000189b41b2af55cc4c06200020c9c4a87ed4801584c95d058bb1b09b8faa04, 0x7c15b11e3ed0a94790806e4c62bc9c5688083f23603c2653b88c1143248f00057aac064a524800286480084c8b54e2541927ed2820b1920000ecb03eca3c0520512a385390b857c3f20f42284b0c61b33a85432d48457, 0x636bc4568f65c213c002c4086b385f8ac65a20cceb0c13ac006d3ec7d6d88ac843000544a7bc94980014791a788df5d90e312e138a7ac40860b56708f1b4c004780001c769e0baf37edfdbebb236a8a4002b8290519cf212, 0x40c616130ef8542ac900c914a7c00725043a3c91f901444089490414c8d049c0fd50050554a9c16aae104a07424dedc29ec3607a9fd9da35a4b0be22934e23cdf99f574f224a0e312e1392619158810dce3786c063427834, 0x92838c4b84e49810dce18d0763d8218003222b47b00029e3898d8ad0002f45d80a40aaf80ecb083d08a12c313eca3d3b88c4a832c6529855444c9f23f51a4044e8001332c1029f651f15d3b88c0fc8d8452bd5600547e28d, 0x3ed0a84ca8f2100dd028a526315e4e2b44ee8083f08c46c2ac452bd240ac00ac261f83bd4684f13a888110ca524aa54e0411b22d53223f43cae1048fd6f6e15402433d86c0f52127f6768d692c2f88a4d388f37e67d5d3c8, 0x68001bdb8538aae03824695e81a4f2ba790134c88982a03916804f1b6094319461e6b0428b8e686e64e4034838e2cea0250009050331b59cc8c12825000ae1ce37871a634a331b1bee11c79d509e000c291e3e12c15b00e, 0x4cc9481a13c0680025787e44250652ab00e0918c296293c1002e9f001cae104a076f6e14f61b03d4feced1ad2588a4d382537e0088d3c46fa134a81911c8b406d83409ed3cc4b1b64a518c916d068000f90d209e000f90e5, 0x3a0e49f01ad2585f0d51242ecccc2180030b2c15b11e0872793f03555c0e4311ff54327d5a2930fc0f82028f57a8915805006805655a402003fa5b03400127d4983e93c1015eab00a04e03f0fc1f63fa57a73486a2c800ba, 0xd03f05c24751b0985b82c0fc8dc382464ec364160009601a07e0b848f0993b8d7568a345bab646c8e01c908156228161ff192af490043554089492a908249c6c9414c88fd450fd0580005aab841281cddb7b70a5b4f61b0, 0x93c9f81aa38448ab8800623fea864fab45261f82003e4421415e8fe086a2d55141058002580681703f123a8d84c2dc1649f8ae7d94782c0012c0340fc17091d46c2616ead13b8d70584644010746c8e04502c0009dd5a4b0, 0x448ab8800623fea864fab45261f82003e4421415e8fe278a2d5c141376aa9cf18c37ae29bd96d3a0f80d51242ec0d0ea00872e00dcc96f2e0470d2b2f08600205c088187c41a0009601a05c0fc56c6141a412058264424af, 0xd03f05c24751b0985ba1056caf49986311e000d51a90104905a97631800dbd96f2e0470d2b2f0c60009247d9247dc8ac9509e470278008fa7de4a9761665c19b84f001044164149601a05c0fc56c264424af93c9f81aa38, 0x1f82e02193756c13c31ab809e0015b4b00d03f05c04326e13d23c2651a2dd082771af04416414376e78de8343a818d190630012c0340fc17091d46c2616e8413bab611e6d06aabf4a018c69aaa194aa4a18cc48c18c004b0, 0x25013d37c130c6740478007b8f814284f0000b20a4b00d02e07e2b682210d23a8d84c2dd082771ae4dc27bdc3a018c5aabd57e6d0218008220b20a04f92ef80e80638fa7dce3c9509e0015c1bb6f263138b7b0c600258068, 0x3545d8923bf75a5dc5b91a1a4001d837b3702dc0041457018cdd9d0318275ee3e06f6e14921763545dd5d2d90a2751190b3000dde0a2b873c630deb7b70a5b60989d3a0f804e80000200c8d1d40a30304e800570038d597a, 0x3d3001fe1ad2585f06b8b736e715f73853700b0002b88282ce099bd7d6fb55e3ad746fb96c9e12686c8c1b351ae0015c41416704cdeb9e914f71f00d25ab23a480d57d6fb55e3d03c2e8cea2d91a4000dbc911aa001ee3e0, 0x12c05c22c21c5255c1bb3185359616d008740c0a5273c37d1c09334a470b81c659810e0e3146526fd971eb8007bdfc8aa1e2bf447800058c2c2180029a5255c07d0d12c15b02c82810c478b38266f5cf0d23a4e11bd1ed, 0x3a0605cf08f002dddbf1c371ccb8691c81aee85e23de372730ecba211e000d51762487f86b800166e0dc71d78384d0d918316e3480018c724e38ebb902c9005ff9ef16e001c1b8e724631190046f6e14b79a2802ffcf78b3, 0x69e3ec0043859a3ec0031482103904b853d86c0f51bf7f63cc004b01708b087149570534dd98c302cb0b69d011ee2872be03866a8921766fc5dc47800724631c53857c0cb86b8e50012c05c22c21c5255c1bb3185359616d, 0x23470c7d8006f6e8cc61b857845407bf137c464001ab2f44a19a115000898fb24e0c49224f2104fca4c202280588908003e4c64e13314957aad009237471042073bc412174b111e3e0dede1bbd2a0134c89a71303ec3c887, 0x10420720940e744e797263c490bb001006e00ff1d423c4cc0011a232429fd11e000cb88c919000468e1919000898fb4b021c9383124893c8413f2930808a0a694907caf54a02c1e6005bb8fb39a7a0d792f2fe465ec32e, 0x21cad0401f649c189240fc4fc8908049e5261001f2631fca2caba3f450534a4abd52823c7d93311e0009993c5b4b9a0a1330004618a1af25e5fce8801006ddcf41cd26e03c8f115700ec15e18c3704f00013436460d9b137, 0x5de11c002cc018fe88ab2e312ec0ef2bc3240015d1c33120024f0532aaae002146278e6423959760ae8a804d5de604001b8578455f8bef3ce564001d73524f0002da5cd0507d8009407e1134b00662e10fa380248dd0822c, 0x352831f83f234811c0041081c7c15c3e27c677cdcacb37c00104b943d8674c08001f7278aa8533a3040d792f2fe6049b9923d0e08e6ba422a11cad99d312ec15e1de08e001febfb3de6740049e31811ca3959760ae8a804d, 0x9408991c01246e8411610e568200fb24e0c49207e27e4484024f2930800f9318fe51655d1fa28292ae1cf0df126630b6b7979453cc8b5c1c82617d9a40003ec2392326a5c88c1242ed041049811ae6c1699be720a20061d4, 0x2bc001f8bef3ce8a4003ca71c348ea966336f25af9ca3ee001c7392318dedc00d237e721e51d5001278e3b2e0b2578f59897ad001d81ef3b87797cbef578764d597a250f69429c700074569b833d671c001f89600cc5c252, 0x29aaf54a25208e664b09bb73c630de8931be690e816b2aa14ce895e57462428b8e1a4598cdb5f1543c57e84700011d5c1bb38ee78de961332ec0fb9eb2bc5780049e0b2578ef2bc452768d597a250e09fe2853def797c9d9, 0x17090c8006265c674f412c35b0420720940e174b104b3e07a97b02504a0015c1bb0c6394e806300023cfc4a044c8e0092374212c0198b84584395a0803ec938312481f89f91210093ca4c2003e4c63f94595747e8a0a4ab8, 0x3701995e22935e4bcbf91504a0015c2ba04a625c298c91419a4584b384094002ba57018c12b85318826450669166bc9797f096565f397d1be710efbb97da454128007fb004f40df000ffa011e80960024f2ba09a5407f28b, 0x837070e40630005255c14d9600b12f8fb8266f4238009407e1131f693c842580331708b08727e5261011210049c0f9319384cc0491ba210c49207e0fe51650652a382ae8a0a4ab829aaf55a2944a423c2382c04adedd198c, 0x3d018c000012327a0478002fe4bcd798c28e565d1863628005bb9e839a465ec063000ae0c6c8a2fe4bcd7aba2a122cc886322ae91f91cd2fae09f8bef3d06e4061e126e18c002b891522df717d7d6fb4dcb563c24dc7010a, 0x570021c119d26e735663a4838454b13b07dc5acdb9e336d06d631ca312001d6bed3907960d96b0007795e162000f29e33132bc00047b143123c4ce9e82a0000c4b2e1e2001c815b2784dc6f8000c6dedc288f628624ceb2e, 0x460bf92f35e37ca8380628624f432e348778b122922a37c0015e570ee9d81157dc691d6bed29e644db48a31a5196ab5591c650d200065cae0ee9b7800010db1ef26eb19fcbf8394690001af25e5fc8c0df2a0e018a15e, 0x46a2909c26644250652a064a4eb5f0c8b29e645ab0e4130c0c269a75880701583a69e3e88aa297e2fc8508ea6120ac002b835e4bcbf8632305546f98c28f228c69592c4eb4dbbf27dc45431800916b54a799191cd54ca162, 0x2385c1980ea0006e0333b081b03cf80df0007e2502263ed2c0198b8458439270624912790827e526101141495703f11210007c98c7f28b04aa515a2380248dc402bd29a55c2386381f034f841037ae78a318d9148fd218ed, 0x726e106b98865c779f23f2510564002b83e1040deb9e1f46ddbdb8571451cef19d65c4b0be1ad1ae701f01d228e000f84107c8fc9e826f28e0006a9b79147c2080df370f91f91ab2f44a1378ea5ab23a480fa000ae88d1a5, 0x34801802ac27d8be0d19d93a435def155000b5d5c1bd4d6781c995b3b4779971a4000ae0deb9e36efc0d31a33ce6fd0b3b97943904c301312001f23b07e46acbd1281d4620002b83e1040deb9e1f46dc919352e4490bb2e3, 0x23675c9a978312001971a47fafecf79a6000ae88d1bf3480003340d81eeb4f81b7370f91f9326312000aa0e6328c70b10009163d8ad00057103e069f08206f5cf14631b2284023f93c6dc7d1592aa14cb13bb310158ad189, 0x51655d1f82508e18e06c0f1483b4f841037ae7a4518d28c0acdb8fa28e554ac83b2b4589dd988742b5cd38e438c56cef19d65c6fc0900078ef244a0e460639000189574778d9b9034e0015d11a6286948e170312699c8385, 0x42aa95313e042000100cc48818c002a40572b0c3a44066001552a627c0ac004388bc094004a03f12c1082263ec8e24f01246e8d4198b84a48b08727e49ca515a2934481881f0800808a08024857a98ca494d1f83f95c243, 0x54e910c38220c60561341d87513a1dc3c87f0f6212082709b92b840520950180bb47c940a18f24083b4000330409101125243e084318e443ca4055a0493e0c11d0710e09f43180093c1006b07f1c800128a4f0c6a9064244, 0x8d2878fb80043e91e1444138e001581578748721d8c741ea8955040040a7ce00000d63b558155040a9d221872af0ea1d93e4688c54faa211869c004a88b72b62d4588b255c0028e5480ccc3a19488440aa8000d686c19820, 0x8501b51d07e56892e2e9a755c828314b689c59c5ea04380000d39c04369043d9c702b0761d43b8790fe1ec424107dd369384dc7e116a2485110546b32202941230f234e0012a03f0801fcfc00038f098fda6e1769410e8f2, 0x54eaa0102150010e0fc1f800113d0ba150c47e00049e08083d30a4a95e0cd1286b504108da1ff408a008388d1983f93026417a108004b083d08a12c31132814fb800940049254af8752c10e43b0d727a4f82527c83d49a34, 0x570020018077326a50b1e37e4684ed16f746ec10ba1d442858001d13d8e0d10800746e4201219706e38eba1d000774e13b8432001e3bc92e22518921700105a019f137b0110b00093c1702ec102dc000b716c73a5b00013e, 0x3ba5bdc724b0006f4772de47c0010b14573ce719098c7e4fb9169e0342b1cb7a31746ec10b9234424d4c0a1d46a8dc0019335454c86a35000e8dd81d14620000080370000916a2d000004ed1e023c8b40014573ce719098c, 0x738c855c2371d0154db23e821038c0a073e0f8c8cac73a8780e7bd3232000a298c2329348c80049adece49a449a000eb92326a8d5268003c6464ebb792dae0dd821d3d84640037b70a92c8cb2e38c775fc1190003c601390, 0x7609748c800318ae8b6a5c3b43c5c293c4ba001c815b2787809e000728674e1a5c0006c0c09da49a000a298c720e79ce32157024c660e80aa6d91ba3e334594d94103026c054a3e001070f1c1b30c2a98b237000858a2b9e, 0x37685a06c0f7609bd1f2d591d2408c800234ae8d0a3e000654ac1ab28b0420721640e82526b8527873cb91932a6d409e00081b03cf821600127958021066330a2ab873ce70c60932d8c84b7216232e411f3f27dc8b5269a1, 0x3642a54e800831070cd1e2000790f13f4346000a2a6d4beb5dc2b90346a50d69962b8668b29b26a6570001e458ea50001bb37b03d388004be9b5ca19d4da0012f9de7289b40018c37097c00145570466451b71aafc9f713c, 0x4beb5e081bb4e3036078a430017df83ec34617c001da3c05714a1de72068c004017fe7a4ae0000765155c0464da97d6b8cc2b8778089dc346a754faa483617c782d80be000c30aa634a900019a2ca6c854a9f00078a0e165, 0x602ed288d88e08ec3e2422220025649e95e101482542223fc5da8b4ea944a00d85391c14f03e046330fe1ff52c1f08880093c4642b12a560084a2ab80666dc2fa160ba4c8ddc0e7c47c09e2ec7e079c2f80028aae0dba6d, 0x55408154822198945020e427e50d4827a0604fc0007150e1c046a752800025841e84509618cad4b04f92389995f27a26a6a080af55f9b41320025841e84509618cad4a491c4c88495f2791c44d4489ca561110fe0fd48254, 0x3c8799f69dc00068d07aaa040aa4110cc4087fc3e06c0e000055a381001c13d06c0d80015f01d96107a114258630d8052056747d94790e5690a8191ff1562011b1a300115c872b1338438002b756643a1a01595a4380020f, 0xf0000c603430a81cf6385728b989a9722da64ca9b8021a034c81a529cd341a00073cae0074148186f56386082702c1a0ee0b87c60d0aa3b83c0ca9ab58a2183c37536c799d82d92dedf8d0834000771f71e33cafb4ee000, 0x3066c8071e0318e795c41410c6f6099eb1e1008cb09d6f6718e1aba1e0001cf2b832c751c41dc3a0658003cc7b46e4ecbcd3b80009abd63a0658001ad2f8659b40f0000005ca1c6784ae8e1886000615039ec3a8e149aae6, 0x384f28c81a529cd34430009610760f42284b0c656c366748b07800e48f2be3780e0006c8cd18c0f10515c39e37b04cf588601c780b28a950c6584eb7b38c70d5d00e0006303c4b083b07a114258632b49f0f04823c00019a, 0x1c8a40182751327fd0827d2802ad1c21527e1c1162b806803804003464e5c4341437b04c7816d2de010e819034a539c53e05800380037b78475cc81a529c48c9aac01e0000c618540e7b1c2ae626a5c8b6b7932654c86ad3, 0x360629741cc7880d0e441c10c0023e801006594d918c700df8cd0a919ee3a00bff3927bdc8034000718c81bf34a538082c0020000c639e96107a114258630761b33a86a8cc8893e3ee83d5502055208a56a52198810a1a51, 0x78471807000166e39c918c73cae0432ba2dee419709d782731e41c83c5070d91651522180018a37b0504e800166e0dc7392318219859d73346c8b29c6068e4054bc47fe70443000318e29c281013adf8c285d2641442691f, 0x6500080019a2ca0d0d93ae7423e0e840f19e001cf2b810c6f607099000e79ce1ba10c0025841e84509618c1d86ccea1aa332224f8fba0f4c32ae56a52554081548cc4a22ed381380442651618c01ce0c598866f6e017330b, 0x93c158952ba2da1348f8f0334594d910d70a14c932e51e0000ef0f133a2a4868002da42a0e15b3bce38e41d67423c0001b3720778ceb2e37e33c0014573cb5d5c0016eee01bf16d19e4788541c2b67a11a9de004e38ed1d6, 0x66330012ec1d02d96f0f00005155c03373c24cb600219e3c1bdbca21aa51c841c3bce38e43c7792250b8b12004000a2ad7334594d90f881e4348680021a778ceb2e1524340039050c791c71eb385041bc9d121a000a2ad7, 0x3763b9cf18c1265b1168f04ba85de50e2098b70b9898624434001451e0684db3f17da6acac1953403c0002295786acac1953403c0001ff4712795802128a4652f85f73ce70073212dc264010f036c17c001454bf2782b12a, 0x7e4284bdb182220013591171e4440049e560084198cc28aae114abc278434de98214c266450460766ed0b40d75a9ae45b8f1c4131691731304458c90d00072c701ca3c1060888005788a49e49e560084198cc28aae20796e, 0x7e2fc88ca35360b4dc2b903bee3dc21d827e000e7bd3232000a2ab82224f1f8bf2372444003ed7c46e4888005712784cc8a08c0ec889bb821038f80990003324f21681aeb5f0c10760290c048b37a134712d22e626088bf1, 0x2e44d5b215327e00114bf17e46d89e00028aae088b9e2792288880028b03e0820940e4c8c0c0e93c4fc9e0077daf88a029f46a73dbdb8534922c2691f5d07147038f278000d82d370ae40efb8f708760a000028a82503981, 0x660d796069e4fc0014573ce700713c21afadf69b5222000d595832a264868003306bcb0352132000ffa3893cac0109455700cc2f90d13303cb7111376e79ce18c2788b47813f7d6fb4da85f0004f0d59584ba8c5d1b88, 0x34a53891935580040000dd5712282e91a021052061bb5baeb4d09b30200015c18540e6ec08412728fecf50100001348f90a916b65c841c30a1749932e39062a0dae81c0174001c67003746e8001ba4686e800823048dd953, 0x8c4e0080b122f046099858286f4ae0520baff5fd9e9020000dfa356ee1740005d3a4f7c730525a8148001387c0f789a9d924a14d7005d00004004003732688c81a529c6a5973853ae48c9aac00200006e8106f6e0185990, 0x13b04de09bb163051e02071304c91ac015a67100800001273dbdaba2a4134712ce58219099000408ae0f815c7842755d48b09a38969152130b39608649280264aa356ee274002b87fafecf7b94163046099e924a0001dab8, 0x38722c7138064e6404e80075ab74ef3b03424683c0001d6160f6ad60b00015c1539146ec58c1440e7b1c838539e8d56980d0f052e459c201a000d4ac71ba1e000414780034e10782966a40680057054c1dc8a08c81008125, 0xb0149dfbc2916388261c35a5008a909859cb04324940132551ab770120015c046076036099858286f42c07813a6fc2e85222e375c040c214468290000106884e800076ae245138801008f792d0b2b888187822e2743c000, 0x3803f11286b3ee83d30cab4b0ac12949e420a4c2116796cab8108bb4e0409301f83fe19e0f42284b0c61b4354661014008a4700cc6622c28aae0781a529c640dd93f013050c080d0000401dab89141190200d8266160a1bd, 0x252bd251c01f89611286b56019d161f793c84107a934a4108b3cb655c44530cab0422ed381024c07e0ffc1e84509618c3686a8cc202801148e0198cc28a005c03b301282486bb04521740011a57403429000940049254af, 0x75a034003a094004a57a4a3803f12c2250d6ac033a2c3ef2790820f5269482116796cab888a619560845da70204980fc1ff83d08a12c3186d0d5198405002291c0331985142905d01aedd18abc21a025e118101a000294a0, 0x92eb48a909859cb04324946f8e1a4b1e8002148002b87e2fc9e98a12f66e4e6ad27b8e24b98981385e58b89c0008a55e10d0f00002905d746af02e80093c43514ba3231238298e65a21740049e231238298e65a21480000d, 0x4c07e0ff86783d08a12c3186d0d5198405002291c0331988b0a2ab82220364504607722d6a8e2098148048100ba70829000570b91fe3fe8287bcddb938266f42e8000d67fc198cc28aae02905d0f027086bed79cfb8e69b9, 0xce5155c0464c32ac5da70204980fc1ff83d08a12c3186d0d5198405002291c033198024080580ba1600041330b0502c1bd0b0002500124952bce00fc44a1acfba0f4c32ad2c2b04a52790829308459e5b2ae0422ed38102]
private def c_0_2 : List Nat := [0x56094a4f210526108b3cb655c0845da70204980fc1ff0cf07a114258630da1aa33080a0045238066331161450120402c05d3027ae0a0100012800924a95e7007e2585609491286b3ef2790820f526108b3cb655c0841da2c, 0x28ab5d3685d3d0a51c832e3bc19000052940049254af3803f11286b4b0ac11606728aae0db8100b097d36ad73d01754a39065c77808000334594d90f80ba001f93ee21a160004a002492a579c01f8894359f741e98655a58, 0x9568b0a2852020e78c600e2d81902c0780ba021cc9a91667a09b0603c67760b4028007c4970593debb808000570e784998c93c8dd639360c078e0d1f10f07a1c93943ba4b82cbfc5dc7bc3c0007f0fe4ee8a32fcc543c000, 0x8361740011a57433c2c00091522c230960a4002450460762464584c1c4b042300094004a57a4a3803f11286b3ee9615825242083d498424c2409301f83fe19e0f42284b0c61b435467278201675002291c4b655c85419820, 0x19e986558bb4e0409301f83fe854198cc0bb04c04bc23020240049e56094810945570b5c010910761482c37b70033de3bc97942517d8c30ba668b29b21f103c3012326a7502e80037619a0837b3a218000294838bf4e50a8, 0xa44695d0cf0ba000dc2b870033de505d12c11823000794f1de4973128c642e800940049254af3803f11286b4b0ac11606728a97d291f793cae10820f526108b3cb655c0860f42284b0c61b4354661014008a4701482c380, 0x11489435c1e84509618a154707fc2e8564c32ac952580c81183487910e299b633182063c2f118654c896616508c0013020f4c32ae4f182820f948c1e735814c932ea660764ba168676e1ce6864000ae0521f0300218dc046, 0x41e8b0a2c1e84509618c3686a8cd3029311485410a383fe1755c0910766e16b8586f6e0067bca78ef244a173624becb60d015c30c231d3712e10e21ee804ff825a3581a4d4300460006e1c00cf6f6b5e4f03341e3f130293, 0x42855161455700cc290090ba118a98090003f11286b3fe7dd07a9383d08a12c3186d0d51988a4712790aa604b0ac1161455700cc2339e318df84996c37a16067bae78ef244a173624118000fc4b0ac1292250d67de4f033, 0x5ce548e61735eac28562c10892503208f06856c1a00019f25432000624becb98da5b6178004a00252bd251c01f8894359f74b0ac12921041ea4c21261204980fc1ff0cf07a114258630da1aa3393c100b3a801148e25b2ae, 0x68008000fc44a1acfbc9e0ac83d30cab2549615825255c0845da70204980fc20d3fea4c33c1e84509618c3686a8cc4523842a0cc661674028b0a2ab80ba1182939e7386304996c37aeba073e5098258711603ce178b691f, 0x8c000260961c4b0c1a0004be161bf0cf78ef244a171624024004a002492a579c01f889435a585608b0339454be7dd2921041ea4c21261204980fc1ff83d08a12c3186d0d519c9e08059d4008a4712d95721595602407002, 0xd67dd2c2b04a484107a93084984812603f07fc33c1e84509618c3686a8ce4f0402cea004523896cab810a159568b0a2ab80664a82b25f0045f47409f73c6d84996c0120d02304d23eb9ce63c878833c010004bee01e50cf, 0x123a04f85536c0d0233c43980240000128a00dce39e570119d799a2ca6c8431bd1f10382300028addc00baf7686e8dec1281c7a0cc16035e73407995356561a9046000005f93ee3b47808f009001280094af4947007e225, 0x570148c616d0120d0230f1496e14adbf27dc010f0009000514c625c2da119c295b008668b29b215211800145318970b69c30a2e3859a9d3c6720eb3a108c000a298c3424891939038c70e0e38e3c60d00014557014800803, 0x84509618a150669848126073c5b0fc1ff86d0d5198405002291c2b8126630268aa0d41ea0e0f83641340031627a318c31845fa78a038dc6441340040681229cc231608c0001a1d88120d0001d7246411efbdd3b20d000145, 0x4c24093039e2d87e0ff893318e7255a1d65c6c097059432c86001183de7a829926008bace983408c135fc99a2ca6c87c034001280094af4947007e258560894358673ef2790820f5269482116796cab91614501c580cc41e, 0x432ff0f79ae3d4bacec9d37bc1184d1d609ab28f141c0ecdd8d9046001280094af4947007e258560894358674a48b0fbc9e42083d498422cf2d95702183d08a12c3186d0d5198405002291c14557014807009760e8d0a833, 0x3803f12c2b04a4894359f793c8b03394557084107a9308459e5b2ae04307a114258630da1aa33080a00452380a48c81a00e012ec1d1a150669848126073c5b0fc1ff126631ce0703692ad909e8230e08ce85324c73497059, 0xd25001295e928e00fc4b0ac11286b0ce949161f793c84107a9308459e5b2ae04307a114258630da1aa33080a004523828aae02900e012ec1d1b9c73c8859084635e580f411859875c04165364d9423000940049254af, 0x574684be98c6f2e40eb91b0680025001295e928e00fc44a1ad081f741ea4d2c2b00cf07a114258630da1aa3393c101290422cea004523896cab810a2c28aae02939e73863007009746ec01a0467287a1909d140e4d51a809, 0x68e15d198c234ae8db9a1068000a2ab8068ec02318509a6ddf93ee356560ca89981b03cf8034000118c294573ce70c6379008134268003a256d9099a2ca6c87c04d000515049d140ee409ab792966a5639d408c000a291a, 0x68118be8e80aa6d9cf39c318039bf0932d81355d1a634a538c813f6427b2081bd1dc1716f002000e8dd822158c858d796009af1cb8894624134001a529cd8c2680028afc9f71ab2b06551f3b049a6150b09908c000a2ab8, 0x1b9038048001c413004adc5a01a404800098258712c40120025001295e928e00fc44a1acfba585609490820f526109309024c07e0ff86783d08a12c3186d0d519c9e08059d4008a4712d95702142a0cc6622c28aae001009, 0x22214806802001279582520425155c0090a4e81d68663761820811a574604e89bf70a6c00480093cac12902142a5155c03373ce70c60932d8c849e22d1e05b804a5d7d6fb4da809000331e521712c389892fb2725cc048db, 0x86a8cc211672052d94026055c228fc14342a17c182750200080100094004a57a4a3803f11286b3ee9615825242083d498424c2409301f83fe19e0f42284b0c61b435467278201675002291c4b655c08500a2c28aae001009, 0x8b71762fc608c21ac7e21b4a487c31c9f850aba3101f8c6a4e320400db2d90d1671fca090227211c024fd0090007c8098090012800924a95e7007e2254b01ad5841e4207dc33a5245908a4f03341f09549a618630d8204ab, 0x84b08a0f06b9380255815501a040fb49f52610140abd368024004288ae0394981000023140abd3680380000d488a9cc380d0004425642a2840824e49d0440b8068009392800924a95e0089f2b63810c612c2283d1622cc5a, 0x5ca3c1a0001188a01700093c101140130001ae38c768784fa0ea25012002500124952bce000227d0c612c2283c1ac048135605541080d0040010c1f6436040108000d686e4f0620c6ab80980094004a57a4a3800089f431, 0x3ec8ad1e49f07909d49aae2700f9328210010e01e03c0012c20f0fc8440d212c31084002568150680000143988f0f804cb00683f0068152aa048004a00252bd2500287311e1f009068034aa8334a402801000420a4c099f6, 0x4690f6212080200f03144e2709b8230ab3ea3c85ea500200021423a4341f85ca043ea40438a7d08c000090020841ac10a1c0660361d43b27c8d00849e55c9387683c000ac008010000008090420d63f00aab02aa03410810, 0x4dc0f25601f88c940720bb4a80480000202b2a2271384dd27e4f2934481001088885011a208ab51a7d5990f24a00f0002bd57e6d0108008750ee1e43f87b10904445024000010120841ac10c3a4390ee4f8338784f806c3f, 0x87631d07aa20800f95e8420008710d957084000092b093f278082ae49c69d55c5d50608412a93954a95519870780024f00202b2a21d43b04a0495724e34f174090000040565443a8770f21fc3d884822130100c404a27138, 0x83d0881e00093f278080020252c20f42284b0c61b0346742e13f03549cad1498390800f83f28f448418280fe17490c090004fc0d41a80093f278092b007810a2e45d04b17e304618c407d498400420480004293cac0abc3a, 0x51da58ca80850a03d8134c2a6a55912026000010d38d07cc1003053204c0001000527c09439026ab13ba9395e83c214b008c0480043a8770f10e43e8810f621a08026988801389521180003c83a31c0a8420010c638c25, 0x680888372748ae1f95a04d0009dd13c574e81480008c1aca80280004a82306b07f09a001c037b9285316639b09800149276044405110460010765407d084000091f602004d0808451e9dc1701300111e1c8124390a8fb010, 0x6744393b82e118ad0d1ab30fc8d8452bd5600547e0ab8540c24e42609a82c70a5e04488d490d948c32818a641faa2946a4c792bdc27050000af80ecb083d08a12c3186c02902b3a3eca3c5e4ab1f82e14684d19632828052, 0xac0025841e845096188f4272cc42a8005707d947cb057c6324509231a5197d32563665032c8e91a5449d3c56623d0298007fd008f440d81eeecf805b37f0415d1637941402900003b2c15f00a40a7d947c1e84509618c36, 0x2fe0c46c9af16a991230fd51414c2abc61c4309e2bc3662474298001822b9988550000280ecb057c3f146a1257107a114258630d902b3a3eca3e2bab4170906150537001558d8245e0159b3b31316471c08530005c00bbca, 0x7ca164002b87006304918d0b22c057bc30b20017d31b0ca3d5e2859000460052051ce7d80ea8f104afa5841e84509618c366750a84a8e14e43f05c12f41695d2f228194a422bab40601fa4e2364040885588a552a4911abd, 0x20a62cc639e738b7c1b05667adad631f037a6d4dcbe5048002582be1f82e0fb28f0fc8d855c2a061270112231fa90d452b852515d20c1e8450961885915c4707a323636090c698b59ce79ce0360acdb1b5ac63e06f4da9b9, 0x9388d90102215622954a92446af4bf8311b22d5322465703f5452120b2091c03c631863456bc52a2c6c6133d378eb4be9b87dcfc89417a6780900021219c6964abca9280918d95129ef24120005710a81849c044a481218d, 0x670471e538109c62db5b6c3e06f5631b5372f94120001e84e59c053000d5db513906c000fb01d51e2088c2be96107a114258630d8052056750a87384d12a82c298e14ae9c92f2281f82e0978ca51a9052a2908aead01807e, 0x57c0765841e8450961880a40a7d947c366744393b82e118ad0d1ab30fc8d8452bd56109826a0b1c29786542a061270112a92fe0547e2921b291818a6416aae055a23482a341203b318e79ce0c07004582414806c14d78056, 0x4e6090131181ce208bf92f35ea354521243c64401875626be9bb82d184734240165f8c44ec93b7bcc70ca003000631e4bc723a1d17d0c2662cf4671bc002ddc01bad3d0734be9b8016e91f71e000600013027050f2013000, 0x23a1d1648905f43382a828000029029f603aa3e582be83d08a12c3186cce88727705c2315a1a35661f91b08a57aac00ac2609a82c70a5e1950a81849c044aa45aab83186344903b93a3f109a4115688d490d948c0c5320fd, 0x3eca3c872b4346acc1849d4ee0b84607e46c2295eab002a3f109a411572721304d4163852f022446a486ca461940c5320fd4e6090131181ce2095497f25e6bd468b55148490f2b8700bc02439e076c4de5381322111e4bc7, 0x84b0c4fb28f0150d902b3a21c9dc1708c56868d5987e46c2295eab002b09826a0b1c29786542a061270112a935e4bcbf95e1f8a486ca4616aa3412191006e00143132a2f2401800854af80ecb083d08a12c3186c02902b3a, 0x86cce88727705c2315a1a35661f91b08a57aac00a8fc51b09826a0b1c29786542a061270112a916a2ad11a921b291818a641faa29092b835e4bcbf95e006dedd198c3700ecc68f6740589f03dc39a00c0001d960afa0f422, 0xfc8d8452bd5600547e42a0612721304d4163852f022524365230ca062991548b55702ad11a8d93b22a4686081b03dd6bbb3e016c9841076058cdc0502385c174b3d04e5a5b50240000280ecb057c814fb28f83d08a12c31, 0x86cce88727705c2315a1a35661f91b08a57aac00a8fc51b09826a0b1c29786542a061270112a916a2ad11a921b291818a641faa29092f05be3d0138003ec0754780a960afa0f42284b0c61b2056744393b82e118ad0d1ab3, 0x8630d99d10e4ee0b8462b4346acc3f236114af5580151f8a361304d4163852f0ca8540c24e0225522d455a23524365230314c83f5452124e6ae120a1393a5a40d85306cbdc1301b0000280ecb057c814fb28f83d08a12c31, 0x51e4395a1a35660c24ea7705c2303f236114af5580151f884d208ab93909826a0b1c297811223524365230ca0629907ea735522d55c04804e0982b28a51b040dec0f2c26640db6c0360000501d960af9029f651f07a11425, 0x5c2315a1a35661f91b08a57aac00a8fc51b09826a0b1c29786542a061270112a916a2ad11a921b291818a641faa290916291c090c639e738df9bd91603674606c0f3740280042a57c0765841e84509618c360148159d1f6, 0x738c84019af25e5fc0e9c37fd008f401b000df95d31303a0024518d076569d69b70a4779f93ee3565e8940ea006ec0053a381e06c0d8003e074e06c117b6f7ce681b0000280ecb057c814fb28f83d08a12c3186cce887277, 0x32064001702386945c0fc482ae18996965620d8507569e0a1c100664c0b9e8bde7c06e4ecbd2050000ba92466e0b8001bf295001eb17566e2c8848f764042c14ac8050000d792f2fe12ce1aba234c4c12000424ae00db9e, 0x5745c08e1a50481f9110b884cae0f60a21d9040dd9992c2e79ce18c2da1148b1d06526fdeb0192564858809b10ae28bb976032000d291c2e0ca4dfbd61703f120a065700a04399e656300b530e0ea6a19f8b22123dd67b66, 0x2d214c140000ac088193fe8044b0be1bf672f286016a1ec138c5b6b6d87c0dec0e0500005c426570064e1bfe8044b0be1ad048630b6b9070a4280213436460d9a819001228c683b2b4090002ba234065ff40237e0640011a, 0x376198304106f648c9a9723d8b4cbb1247fc7f80c800270ae1cf39c318df9bc84822cdece8827820158131992c2db1ae9690a60b8000032703f1468b84828195c02473ce70c604822ce001385604c0a0f6410332585b635d, 0x48eb9cf18c2da6e4eeb9070a011f8bed214780140003d665d5c00382103904a073d8dedc03593a273cc69722ec491bc977384f280d8001f8a345c2770fc0c8230d948c3f54521224e88a131f64828195c01b03200c1402e, 0x1190995c0191d6574cb81b050e79ce32135e4bcbf81d0060640018c2da074e1b9070a428e480436460db781d0006341db1d050000cb95d5707ac0d8285744698a4103d80c504b5931a06c0018c2da745c2831000ae0e11c3, 0x3a3040771992c26f40e8d7650769f23e3584098003777b46fcecaba12e38d7f9cc79053cc8b1f03a0015c0036f6e0013b213a215813410332585b635d2d214c0d8001f8a343f2771700c823127444365230fd514505091f6, 0x2f81cc13b6d05057c0c0002a8650140c4052d44d50386da715d49bf77a0a0001f21a20a4001941cc551900280001dc13ac804e00015197052ffc13800706e39c918c738e78729d7720cb8131e804c0004d8b884c39d5c321, 0x78ef25d384a1aebd091826000574afc010360007e28d1709dc3f03208c365230fd5148489c1274440890f4263ec905032b873ce70c639271ce0c24116036098ca1543ac349c53855e2cb80c1e86427420840e3e0d602a12c, 0x2c490bb0362ee639e3816000e80d21e80506fdd38d7246e29d19b805200030b800500015c3a036ee09febfb3dee50dc3f27dc6acbd1281d4a15d193504e0007e28d2be06dfebd43d05582a1a404c185c0026000690df94a, 0x31a0ec1201631200c0502874009c14bd536e37e00ba16f6710bc3c902c0015c0fc51a8481203b31a589d01b704c09c14c017fecb9ea85a02cae88d1a52385c0bc385370fc9f732602c001d02b80060a06fb596f6bc891972, 0x7062ccf412c35a028ea9c904c720eb3a137278df6bf13b400c0041c2686c9a4026000e71cf3213480b8050005706341d82431200c0502705200c0032e804060000fc51a2e13b87e0641186ca461faa29091274450995c018, 0x2cae8d231434a470b8394642ca4f61d08200640037b014c50df9a52385c190b293a274208016000f1de4bca0945457800a0003f1468b84ee1f8190461b29187ea8a42449d1121e08309920a065700640b018006e79c938e, 0x60c0b80011826ac84bc1ec795040a7991332585ae82a000631c037b738e78f41bf642f28a79916ae62c142073a235c9a828001041ae961050000c616d386e51c83852585f0d690a0084d0d918366a09c0018c738e79bf379, 0x1360b8d792f2fe7358a00b2686c8c1b360620015c39e090631ce28d4241f85c4263ec9040c8276f6e00143827282887602a1ce26c171af25e5fce6b142bc53ce11915e0c19ab8562a862db3b2419c09c003213d9040f59d0, 0x14c501380056086cfb42a4388140ac1d06e8413ba8f5681f91b08a2104c64e0ab1184807e28d0641186ca4608249d320fd4e6a2864b4144453586b92318e71cf00304e0c413800700dec3f0b884c021c13941443b0150e7, 0x1faa2813b7905409c002b04367da1521c40a0560e8374209dd47ab40fc8d8451082632705588c2403f14683208c3652304124e9907ea73192d055c39e290120a6b0d724631ca0a284c3b0043806f6e707389b09800c1382e, 0x38464578402800d5c2b04e1443b0f798b6d6c1db61d306c0024a19f298e4418800318e51c93806f6e71cf2054390a8fb2b043605547c1d1f85341b90851ac35081315689de4e07e0642311b0ab114480230411b249d23264, 0x35a7544b8e3392098e41d61ca39c4dafe04c001bd9f695ca3c4da054382e2130e70dc0d9909d18207ace84021443b183036000decfb4ae51e26d02a1c17109873ca41567fe150224ee230450c935e4bcbf9e8628579c094f, 0x5e00e00040165c0602d15f5e4060002b873c120c62123ec0981c40165c06c2d2f204c00059b8e7244b0be1ad3aa7241c41c2686c8c1b350700005c4261c625dc1b8e390758728e7136bf81c000166e0dc73921710980c12c, 0x8450961b28f6744393b88a8544201b8ab3fead03708c2401a05c0fc4041186ca4608249d320fd4e6325a0ab873c5211124129a1f42439c0080c40182806c0e014000570e782418c424e481337e030690dfbc7792f2825151, 0x4ec34143790140587389b0081318a1c603000d663901d828817016000631c037b4388165741e8450961b33a3eca3c872b48540dca687d0d0e71cf028710e0c9a82a1ae5e2013ca3840a00018c700dee574a43ec87102c1e, 0x29a1087389b0080c4e330b598c5001b901d828817027000871028341f8a355c39e1712a0fb42a83a0dd0827751e4c64e2b40fc0c8842361562304512008c36523148090631ce04124e9907ea73514325a0c2629a109bdb80, 0x4e0b1c2b8a628c84d84103a0f80d51242ec5dc13800854871028341f8a360e9f6950a3c1b9319382e1082775681f81910846c2ac4608a2401186ca46570e78a418c090058d2018574df8b6b9c08249d320fd4e6325a0c26, 0x570e785c4a83ed0aa0e8374209dd47931938ad03f0322108d85588c114480230d948c5202418c08249d320fd4e6a2864b4129a1081638571470c1301800635dc58280006300b16d738e790e2050692a20e94d084df95d1a4, 0x90e70209274c83f539a8a192d050314d08470c28b8e04c0606916633600cf401d5e6d6818b9b0921c816818000755ce39e642e0dc7392171098690e7136744e41d6820ea0771992c235c0e81d00009c0b21c40a0d07e28d, 0x3924d0d918371c591cb402006574cb9c25e4d657f01a0e6650aa2fa6402fc5a339030000c60162da0a0021f64388141a4a851e09c4b8fc51aae1cf0b88550741ba104ee4c64e2b40fc0c8842361562304512008c36523148, 0x2c5b4140043ec87102834950a3c4d8b884c39c138e312ee71cf42a83a4201b9319388415a07e46c2ad3b88c1144807e28d064118209274c84595c0d948c520242221faa28a0a9c4e690c9c0c96828792094d084061c810a, 0x48c534212b873ce70c6048290058b6804002021c9394386ae8d291c2e071821819628c85949b03a104002000318058b6b9e57087102834951074a684204e0a002018616b989a1b23070505b96437a70e014133d60100018c, 0x26e7a14a3903bccb80c0007e4fb88a816000534a4c8983d08a12c310583ec239bb0100010e2050690765404229a0105a804000871028341703f2541f68550741ba104eea3547931938ad03f0322108d85588c114480230d9, 0x2c03d8a00b39af2de72cc324fea0e2072a05acaf00b000ed48f00f0005fcd792f032059f8bef3727849b81a628005bb9cd3d003c00800748030e69e8704068002295784540c8009126dc0c0180006bc9797f02c97d6ba6d, 0x30dec301cf2660a4b91242ecf25e500a5a6710242cb0160015d11a2663cc0c00000522cc894f63ed5c7180f00103607930016002449af25e5fc0c01902c0048abeb7da6e4f09370167a1c99df3b6ff0008002fe6bc97819, 0x2487009a100207d84227751e23010c1e845096188020680121b33a29253404001912a355a07e46c22a151082632705592040411820ab024e9906ca3f1faa00a30c9682636454264fe430059bb0cc3e45b41081c6050380f, 0x8544c64e2025604205592051a11893a220829906ca3f1faa00a0a9c48650e4498d9150990b40d81f041d80c52c66f4b480f75b22cc894f1c6b400b84e6d205c002167c904207c0d913228db9477e4620aca6f5ab23807800, 0x70a428e79d403a001584268203bd0398181c0d06b91939e8b5d18f33480684b81a000ae871ac4604730273c80340000921c026840081f61089dd4788c04200a0f42284b0c41a00486cce80414d426070a48015681f91b08a, 0x1180840141e845096188340090d99d00829a84c0e1490030a946931938ad03f2022108d8450ab2401186cc8902e6ec3341081c81c529f00346c169b8572073c999d1354490bb1be510fc9dd20c5740740b80082103904b90, 0x37619a0840e40e93542b8539e09c004891aa6de452b084c0d10e42a3ec3a45025f03a85a06c0f82051cb19bd2b239c4db043a523dbd2d591a544270585ee09800489377040778a56100740001243804d080103ec2113ba8f, 0x3ec2113ba8f1180860f42284b0c4010340090d99d14929a02000c2a2632710128d5681f8842361142ac900461b28fe44c8a4260700b826452af09417a35609d0b40d81eeb60826f5ab2382792326aa140b8003565e894489, 0x118084014366745341a00429202000bab62601c9bc2a51a4c64e2b40fc808842361142ac900461b232644ab084c065f0bed02cf90dd8661de294dcc0e3e073c0f3a370af1de40971c6c08e28e071e0700001243804d08010, 0x1180860f42284b0c4010340090d99d14929a02000c2a51a4c64e2b40fc808842361142ac900461b3225584260386dc0b3e21d2281611bb7c7034a39351ce26d82b043a40700001243907a1142586204d080103ec2113ba8f, 0x42c8240300002487009a100207d84227751e23010c1e845096188020680121b33a2925340400191201c0300526e0706b81e032f85f68167c8198dc94000a002449b702cfb14a0117f40780001243804d080103ec2113ba8f, 0x821038c0a0723235c0280042d03607aed0b6030004895610981a1b702cfc0748a03ce0750b40d81f040a39591ce26d82b043a401c0048900c6dc0b3f04beb5c08937720a5003000032fc5f78163727849b80c626479d8380, 0xc018001c43beebc0300002487009a100207d84227751e23010c1e845096188020680121b33a2925340400185442098c9c5681f91b08a15648146a0208c105581274c84e06cc8900a45403007032fc5f78160ae4a4061bb, 0x1089dd4788c04204d5821c83d08a12c310050d99d2b40fc8d855c2a51a4c64e202210228900461b28781a00401021d0983a29253400c8908249d3223f1faa00a318d9146ec33410362068d82d370a06ce8b5974065e45c01, 0x29253404001912a355a07e46c22a151082632705592040411820ab024e9906ca3f1faa00a313831b22a1300642d03607bad7c2ec24599129e38d8d8de4b801ced3f17de15c9480c00c000ae1c338500803800420040091f6, 0x86cce8a494d010006151082632715a07e46c2285592051a8082304156049d32138193224033f27dc4a0bd1ab67c85903a0949a6ed42b8581c73c0300002487009a100207d84227751e23010c1e845096188020680121b33a, 0xfc8d855c2a51a4c64e202210228900461b28781a00401021ca494d00322645006452af09417a61e27813a1681b03dd6c1037a9bd35ad591ce11e79ce00c0000921c026840081f61089dd4788c04307a114258620081a004, 0x90d99d14929a02000c2a2104c64e2b40fc8d8450ab240a3501046082ac093a642703651f8c991284c0283a00c6dc133f27dc4a0bd02767c85802800420040091f61089dd4788c04204d5821c83d08a12c310050d99d2b4, 0xa0900180692903607bad7763e8078640020010e0019126ee082073030383342a030dec301cf2660a4b91242ecf25e500a5a6710242cb00c0000581700a0140001243804d080103ec2113ba8f1180860f42284b0c401034, 0x3ec870098019631d51cc285601ed3c00100004c0921c8547d80800283c8404228f844a353b88c84a08618c365600d00233a84d224842b4262524a687e9388d9010ab114480648461b210493a3f4c83f5a0a804e651804001, 0x400c0080049000e51c2000600108c4e8564053626e27000c0000157d2783125955c00801cac53c8381f80200000800abe93c189570304b327d4c2930401014f0030000055f49e0c4ab81849f0460894c00200000808012, 0x20ad3a2af227139331fa89020146a870de2ae338040012792cab200600000abe0072783125955c0095929055e08225802000004012be0061895749e0800fd504b39720080000157c00c312ae93d2b14820e07e00800001, 0x8480180000293c0111c83500800000802520081530254e91760e9a789a899120040000040149e52008153025056a393a2914aaa8114021006010da005567174d3cb03ff0744701544891e2680300044cfd08020e01400002, 0x8964030030000053a29000c89d46a4551659c6c20400c001140218983646c25200c0000100193ca401002b4e8abc0228d17c8a956a634cc43c020000020095dabf93ca401002b51c9d0024b011071d0000644801000438, 0x80194b94440836066a520080000100355c18887c4e3f42343e0394748e43d80600094d100041a8361280040000f4449f500800000c9e0072b14820e07e00c0049e0061001f87f5400800180000200a4f290040a3815803, 0x800000c9e0812b001aae03f2e13ba0e0091c14a8623f49583e14445e810458cc3e801c0000152a00d5706221e8812d07c3fe7d4030bd1fe80c030004152a1382722700180000200283e5600355c07d518c754e9054a862, 0x10000fda52194331288070000040149e0800114980355d2e017a570c440257a3d4f20cc5e1671fc3290225b4a40195829b00c000f901400c0000100193c10001aae0c52b00fa0e970a9d4aa7795e012380063f401c3e230, 0x1400000802006aba4f040008a4c17ab10c495c8a44e83aad50a4b800c0294702b3f691c0300052695c8a44e00eac00400a51aa30a180a00000549a5744e6708a28d56313a1480a00000a1cc4787d0d14d80986d07a12c22, 0xc0000080252695c8a1fa102ac55aa1489c7ed2921f0f707a3e22e84402a3a4250170d8064354661b1020c819893d500d60140025841e8450961cc478e499e3d4368f30d006477018000f9478018000f9473016000f947b, 0x56aac52b86289c8520ea690107ed2900a06601c660e44a2020001fb48e4025780a00095d5828e01050d46c2901000000802006aba4f040008a4c17ab556295c3111489c95a0ea6900c029584345370d863c2544b0883dc1e, 0x2020200000200200d5749e0800114982f56295c032765240225b93888802a0ea700164054720319835924806000005380154a43585ea490160000143a8770f21f43f8850f405000002008032924ec00d5749e0800114982f, 0xc00000806006aba4f040008a4c17ab556295c310083f402c0580000202d019f41fe2351ea89178948058000022ed1e9001fea100588d1020e51e07b016000008d81ac924058000024500420317a2ed248080000047fa7b, 0x520a052b00700e000012ae2711100541d9569c0040060000040100355c18a4f040008a4d2b82f56201a0ec4e0144e1040040000040349e0800112b80355c18a5580b4e07e49c1fa94a2354487f3fa055290ca47a40037284, 0x89d001aae0c40191402107cac15682f00e0220eca8568accff8391000180044e0144e1040080011340aa4000e000008020089d14800355c18a5522705eac55aaad00c7e90a10051aa10198071122351d0390f601800001, 0xc8912ba280420f9582ad05e01403a4002b0762700a41043d5788e1b27d402000002011484ac00c95c10a284489d11320011001c00001006ab8022909580192b83e55a0bc312b4566015052723f32a1509ff00a00001001]
private def c_0_3 : List Nat := [0xc00a0f03700f08a0e80884b2b61880a00000c0080400a0080321b3ee0dc0ac1d0100000080400a018014390790781bc228690961b00700000d0e00600000cfb00500000e1500400000d57004006000008020c4011484ac, 0x95b0c612c2283cad95807b0d69e00780001802a3300c0000323280c0000280580c018000018064372a063a5801800005807010ac00580000c008008034368e6542b087311e1f03c01231d1287b4f92ba3780b00000402005, 0x102e1584ad8630961141e01f0a25880e2aaa4c06805000028080022aa0280000c00602a5880a000028034a8026000088105120480000c0160140800e022000050034360400000c00b0a00600001803c0600000c008040b8, 0x40054800100000c0900408200c00002020a040180002404c058040140080183f4d127134822228a480100002204c05a6a0060000180600400402c3988f0f81e0074368e65400918e8943da7c4ff1bc0100000c00c02802, 0xc00c9c0020000080a00808000800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 480904 55968 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1418 95 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 55968 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,3,5,4,6],[1,0,2,4,3,5,6],[1,2,0,4,5,3,6],[2,0,1,5,3,4,6],[2,1,0,5,4,3,6],[3,4,5,0,1,2,6],[3,5,4,0,2,1,6],[4,3,5,1,0,2,6],[4,5,3,1,2,0,6],[5,3,4,2,0,1,6],[5,4,3,2,1,0,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 2067824) = true := by decide
private def ptags_1 : List Nat := [0x5ea710005e8710005e6710005e4710, 0x526810005e4810005e2810005ec710, 0x5ec810005ea810005e8810005e6810, 0x5ea910005e69100056691000526910, 0x5e9310005ed210005e9210005ec910, 0x5e2618005a261800562618005eb310, 0x56661800526618005e461800524618, 0x5ec618005ea618005e8618005e6618, 0x566818005e2818005a281800562818, 0x526918005e4918005a291800562918, 0x5ec918005ea918005e691800566918, 0x5ed218005e9218005ed118005eb118, 0x5e2520005a2520005eb318005e9318, 0x5a2720005e8520005a452000524520, 0x5a292000562920005e8720005e2720, 0x5ed120005eb120005e8920005e2920, 0x5a262800562628005e9320005e9220, 0x5e86280052662800524628005e2628, 0x5e4828005e2828005a282800562828, 0x5ec828005ea828005e882800566828, 0x5e9328005e9228005ed128005eb128, 0x5a4730005e2730005a273000562730, 0x5ec730005ea730005e8730005e4730, 0x5ed230005e9230005ed130005eb130, 0x5ed138005eb138005eb330005e9330, 0x5eb338005e9338005ed238005e9238, 0x5ed240005e9240005ed140005eb140, 0x5ed148005eb148005eb340005e9340, 0x5eb348005e9348005ed248005e9248, 0xb9062010b1062010a90620108906201, 0xb9462010b1462010a94620108946201, 0xac862010a44620109c4620109446201, 0x91882010b5062010ad062010b4c6201, 0xb5482010b4c82010b9882010a988201, 0xac8a2010a44a20109c4a2010944a201, 0x944c2010b50a2010ad0a2010b4ca201, 0xb4cc2010ac8c2010a44c20109c4c201, 0xb56820109ca22010b50c2010ad0c201, 0x91ca3010b5483010b4c83010ac88301, 0xb9ca3010b1ca3010a9ca301099ca301, 0xb4ce3010ac8e3010a44e30109c4e301, 0xaa0c4010b56830109ca23010b54e301, 0xb5104010ac904010ba0c4010b20c401, 0xaa4e50108a4e5010b5684010b550401, 0xb54e5010b4ce5010ac8e5010ba4e501, 0xb5125010b4d25010a45250109c52501, 0xa25060109a5060108a506010b568501, 0x9c506010ba506010b2506010aa50601, 0xad106010b4d06010ac906010a450601, 0xa45260109c52601094526010b510601, 0xb5526010ad126010b4d26010ac92601, 0xb2507010aa507010b56860109ca2601, 0xac9070109c907010a4507010ba50701, 0xa45270109c527010b5507010b4d0701, 0xac928010b56870109ca27010b552701, 0xb56880109ca28010b5528010b4d2801, 0x124000000040b56890109ca2901, 0x174000001640000014c0000013c, 0x334000001a40000019c00000184, 0x594000005740000056400000554, 0x5d4000005bc000005a40000059c, 0x7940000078400000774000005e4, 0x89c00000894000007bc000007ac, 0x8bc000008b4000008ac000008a4, 0x91400000904000008f4000008dc, 0xbb4000009ac000009a400000994, 0xc0400000bec00000bd400000bc4, 0xcdc00000cd400000c2c00000c1c, 0xdd400000d0c00000cfc00000ce4, 0xefc00000ef400000dec00000de4]
private def c_1_0 : List Nat := [0x23ad9704a4c8016ab725264002715a644e003a9007eae1a0dd6c37001a8d2e0359b5c67139389ba746e801c2dc3a38c00c6389c9c4c83a1858ec6003858c732fb218c0071bb0ea75, 0x8b2845065510a000755d319baaa1f9015c3e210dd10e2393841e7c150b1340f000441e8707800eac65d37554401fab87c3764104e8e1639c84e994434110003e2802005442200099, 0x140a9240d7fbf5c8e57339c40ea74834007524a7872646dad0ce0319929aa785489040a4100022a283cabc1a21322794adb26888ced5068016a8a06834005f30b3454003418daeda, 0x5d3aded157dbfdfae472b99ce241998cc83026b6d24bf2d090006a34b589a003a8a072646b36c940332a7cf03051a986430002c5a24b19801d4e912000ea0f5d3aded157d9a5a2bf, 0x5898cc84d11800ea0f5d3da2a0d121e55e3005344503932359b62201a94f02d06800ea6a11b8014781f9015a0a000915e0d07ae9ed154922c54bf353809cb1141909a30001d41a0f, 0x489f0281f0009196492dac0500067af4b624001a4d4e0369ac484d6a1984600379c1c40f002e81e0d640a97e6a34b80d66d118cc484d6a1981a0034355a66612000d26a702bd6c4e, 0x11afc54281daf1ecf77d3e5f00e672a10a60100119a68319f1421d02001ec3311afc5492248813c1f67171b66732b6840003a83476f615248c41f489d81c085d83800f615248c41f, 0x48b3428593e28c340e003d854923418db4a132965449018848f81d00148a2b92a14c1c64333696468070001a0f19810a4515c950a60e32199b4b23401000b4599a01c003a8341e33, 0x1d41a701e83ce2730d2a8d4696f0380075068101c6f380f4e2730d2a8d4696f010002a0d1819cca3106800cd6498834003abd9eefa7cbe01a3311afc54920707440241daa0c41f, 0x6bfa01018140d210402000ea0d7b010f30783038de25053457e631c99054db52a48062e3c00c00f6021e60f060683814d15f98cc8246c8844ca507000f26a3488c14e058a2c9c0a, 0x43049247f0ca98fa1b09a4530150180024144b8480075043d9f6037e1e41a3d1f90068bf572c41c3a1cb481a00359b5be0e0001006f61524982606718922c00402000f67d80df879, 0x73ba0247f1880408970a82526bb2a90d609e1480400030981d300b0ab0928552195888b40200006123f9e4327d09a602a942223d1a462a271400100801ec0301801f6037e010100d, 0x5a008000384048fe790086d4c7e178642a094c37c269321a311c4c23a813a0200800ea033cb91cae673ba0247f00a98fc190a824089849830aa436195888b400800ea033cb91cae6, 0x7339dd0010102c2a08703112e6c0615486046a258b0445a004007501806107972395cce7740381615621f8aa430e27810003a80c03083cb91cae673ba0240e4c254185521b14ac44, 0x52810000300c20240e05855c0c4060592c173da9d02441880808003abb5167983c19dcef781dd30380aa0514545018d4a0278a49221b01000ea3c12b6404003a80e1012071e5c8e5, 0x84c2a171189020081207380166e03b7c0e000185e0e8b44c188c564227c6a365602c007501c32270d87020000300c20240e022612a1306059c0c53d20900172193c5f0750418c664, 0xceb0884c3c24018842a230b89010108b0101cd80c6f825149423804007554af87807001d407088780621098542e2312040482e0736031be830480902310100006758443c0310, 0x1f9015c015f8f47c3702280723a6c00400751f9015c3e02388202b3b010002c089dc0800432a8020200004040100018d46911849c06b012c5ba0f389bdb802001a8d2e0259391602, 0x559b810003a8057e028a45c0839588d0f20a8c01800033ac522aaf8b3a1c8e573b9808003a804043f202b8843d1f0dcf804710b1369a1900400751e8fc80ae209d04ee102000ea02, 0x1127cf60502001c8e50300002032f0080075010fc80ae00afc0cb1118e4740e6900400750181802bf010d1da7983bb8150677bc1e4f37a02098897a818007500afc043f202b882df, 0x200004080300562a00f028567453b285808000080a0966324e40a00018025f048000c01308200005013380c000080cba0500008ea0101914aee80244dce07893980c18889f21e4a, 0x7680800060080cae010000a0a060000a10050000a2804000100402000240a020181802753cc1ddd062bbbc10f0243c4140768940d8b96113c040001014de70660280001019140808, 0x20041401000140202198040002]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 946323 2067824 autsM_0 autsA_1 autsB_1 specs_1 [] 9 9 511 63 109 29 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 2067824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_1 hmB_1 chk_1

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  obtain rfl := List.mem_singleton.mp hpr
  exact PC.solve_1 G hModel
