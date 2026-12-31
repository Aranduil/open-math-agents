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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6],[0,2,1,4,3,6,5],[0,2,4,1,6,3,5],[0,3,1,5,2,6,4],[0,3,5,1,6,2,4],[0,4,2,6,1,5,3],[0,4,6,2,5,1,3],[0,5,3,6,1,4,2],[0,5,6,3,4,1,2],[0,6,4,5,2,3,1],[0,6,5,4,3,2,1]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3), (2,4), (2,5), (2,6), (2,7), (2,8), (2,9), (2,10), (2,11)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 481952) = true := by decide
private def ptags_0 : List Nat := [0x1003518b1803508b1407108b1405508b, 0x1c05918b1c05518b1805918b1006918b, 0x1800f38b1c00f28b0c00f28b1c07118b, 0x5647101407148b1405548b1801b38b, 0x5a671000526710005e4710005a4710, 0x5aa710005e871000568710005e6710, 0x526810005e4810005a481000564810, 0x5e881000568810005e6810005a6810, 0x5e4910005a491000564910005aa810, 0x568910005e6910005a691000526910, 0x5e9310005ab210005aa910005e8910, 0x526618005e4618005a461800564618, 0x5e861800568618005e6618005a6618, 0x5e4818005a481800564818005aa618, 0x568818005e6818005a681800526818, 0x5a491800564918005aa818005e8818, 0x5e6918005a691800526918005e4918, 0x5ab218005aa918005e891800568918, 0x5e4520005a452000564520005e9318, 0x5e852000568520005e6520005a6520, 0x526720005e4720005a472000564720, 0x5e872000568720005e6720005a6720, 0x526920005e4920005a492000564920, 0x5e892000568920005e6920005a6920, 0x5a462800564628005e9320005ab220, 0x5e6628005a662800526628005e4628, 0x564828005aa628005e862800568628, 0x5a682800526828005e4828005a4828, 0x5aa828005e882800568828005e6828, 0x5a473000564730005e9328005ab228, 0x5e6730005a673000526730005e4730, 0x5ab230005aa730005e873000568730, 0x5ab240005e9338005ab238005e9330, 0x9106201005e9348005ab248005e9340, 0xb1062010a9062010a10620109906201, 0xa14620109946201091462010b906201, 0x9c862010b9462010b1462010a946201, 0xbd462010b5062010acc62010a486201, 0xa18820109988201091882010bd86201, 0xacc82010b9882010b1882010a988201, 0x9c8a2010bd882010bd482010b508201, 0xbd4a2010b50a2010acca2010a48a201, 0xaccc2010a48c20109c8c2010bd8a201, 0x9ca22010bd8c2010bd4c2010b50c201, 0xbd622010b5222010ace22010a4a2201, 0xbd483010b5083010acc83010bda2201, 0xa1ca301099ca301091ca3010bd88301, 0xacca3010b9ca3010b1ca3010a9ca301, 0x9c8e3010bd8a3010bd4a3010b50a301, 0xbd4e3010b50e3010acce3010a48e301, 0x9a0c4010920c4010ace23010bd8e301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbd8c4010bd4c4010b50c4010accc401, 0xbd504010b5104010acd040109c90401, 0xaa4e5010a24e50109a4e5010bd90401, 0xb50e5010acce5010ba4e5010b24e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd925010bd525010b5125010acd2501, 0x9a50601092506010bd625010a4a2501, 0xba506010b2506010aa506010a250601, 0xb5106010acd06010a49060109c90601, 0xa49260109c926010bd906010bd50601, 0xbd926010bd526010b5126010acd2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xbd907010bd507010b5107010acd0701, 0xb5127010acd27010a49270109c92701, 0x9c9280109ca27010bd927010bd52701, 0xbd528010b5128010acd28010a492801, 0xace29010b5228010a4a28010bd92801, 0x240000000c000000040bda2901, 0x6c000000540000003c00000034, 0xb40000009c0000009400000084, 0xf4000000e4000000cc000000c4, 0x14c000001340000011c00000114, 0x1ac000001940000017c00000164, 0x2440000022c000001d4000001c4, 0x2a40000028c000002740000025c, 0x334000002e4000002d4000002bc, 0x4940000047c000004640000044c, 0x4f4000004dc000004c4000004ac, 0x5740000055c0000055400000504, 0x5d4000005bc000005a40000058c, 0x604000005fc000005f4000005e4, 0x77c000007740000062c00000624, 0x7dc000007c4000007ac00000794, 0x834000008240000080c000007f4, 0x87c0000086c0000085400000844, 0x8d4000008bc000008a40000088c, 0x9240000091400000904000008ec, 0x99400000944000009340000092c, 0x9e4000009cc000009b40000099c, 0xa4400000a2c00000a14000009fc, 0xaac00000a6c00000a6400000a54, 0xb0c00000af400000adc00000ac4, 0xb6400000b5400000b3c00000b24, 0xb9c00000b8400000b7c00000b74, 0xbd400000bbc00000bb400000bac, 0xc3400000c1c00000c0400000bec, 0xc8400000c7400000c6400000c4c, 0xcfc00000ce400000ccc00000c8c, 0xd5c00000d4400000d2c00000d14, 0xd9c00000d9400000d8400000d74, 0xdbc00000db400000dac00000da4, 0xdf400000ddc00000dd400000dcc, 0xe5400000e3c00000e2400000e0c, 0xe8c00000e7c00000e7400000e64, 0xf1c00000f0400000eec00000e94, 0xf7c00000f6400000f4c00000f34, 0xfbc00000fb400000f94]
private def c_0_0 : List Nat := [0x41f000102868802d04df8003e208a6f800b5598b37a0015ac968140aee9fa2411eef78000a0561dbb000683708dd002d9b8dc80345b8dc002533ca354f0d6dba5cedd72b7dc6e1b8, 0xdc0f8200e006a2a1d0d001fd031306a2a1a0008c4d09e000379bd5aacd65c07e86437c114c29061683ef001028a20c510ae0802ebb9de6f564b35a88849c00c86e29c0006fb7f04, 0xc86e296e005d773bc0d2c856b35abf4321b87c2850298a5b400160bc1e1e00bac3f71bd15869682413c24340087dd457c08c86b82b494cf28d53c35b6e973b75cadf71b8068001e, 0x582c458b4b78a37b04860702903b800034b0588b169bdb6c103e1c80448302513432de000b04e010b0f8844a2689db40175dc8683400de069642b5aaceda22126faddbf8205c3400, 0x835d4001f0e44ae800b6dc5fe260f8722573002185171b9002e2ff8607c38140c416e2000b04ee1130f8720b71002103b05b800034b0588b169bdb7a18517009c0c3a1c89dbc001a, 0x866f00026155b6e975dc00034b058ef458b4b7bf6e76f005cc502ab8dcc016db9896e975b980034b0588b169bdb7dcade00b95b6e625ba5d6e400ba8760c140c42eea00893f84214, 0x6ea030e0e8904f10e0802deb0588b37ab4dc6f02c82864044a280e88624b1006f029bfe06f001c01444c3e1c82f0001008587c4b13e0000421d0a0620bbf004043a2182c002628, 0xcc44482286864016f58f05642b5a84820190dc1c3200b7ac782b215ad424b3080803f07e1802deb1e0ac856b5092cc202914437840058dbf7a2b08ad025bae089847100e87a11c1, 0x9e8027bc3e24fa7a000cca788000cd4f86000cf0a7b3d0006679c2002c565c10022244b20006562b10054f0cb158802533ca35b237218e4823d1f58802deb1e0ac856105a84b85c3, 0x5d0027a53a1003833d9e8027b459e8027b40a0d127a009ecfa7f439e8027b40a0d0a7a000ce8a82000cdb280009ef1387419e8027b3e9fd027a000ce1a7e000cd1a7c009e867853f, 0xa1d0c0143c050c0143c0d100143a0f0aff430050c333fbf50c0143a070efb430050f89c3be50c01439f4fef7430050f853ebd50c0143a0f12f343000668178a1800356fdcdd97577, 0x52b893fb2d28014a0cf0ec94a0052a7d41b1d28014a9ff12c54a000678761a5002914da48003347a40027946a9db34547a4532934ba551c00b191c8c00b1915d8013d265140144, 0xbbf12838ebb802ef3e9fe36ee00bb866818cbb802efc3a062eee00bbf0a7d8abb802efc2a0e26ee00bbf138788bb800333fc3ddc00d9682105f69a5d30014ab452c014aa0cfacd4a, 0xbd8023586d1ea349a7d2e9af600bb48e48dc20dea4a2f31beef40020d26f37aa5da508388ade8002f7e3ed017a005257441bb218b5008694e9838bc6445efb6a202f200bbe42f000, 0xbdeaaf600beedafa00be86683b5be802fbc49fed2fa00bef0a81b3be802fb3ee1ecafa00becfb87b1be802fbc2a06c2fa00bef127fafbe8003341d75f4017bd4df00019a0712837b, 0x6342c897f00402f57cbeedc70366e1b1097bd5dda1a536c984a48bbf418e41f52df80100bd5f2fbb71c3c21adc365ef5776a4542a3521b20cfcc685be1563212aaafc00a453a9000, 0xc95fc0177c7df801006e5daf57cbedef6fab421b06c38a4542a352bf5ff0308295319e7b7b9110e5e722d8e44f6bde8005341b43007c43bdf02006dbfce580005fa017abe5f76e36, 0xc396a02525d6870e009eb5d725b2c4370e00bfe6f0200bff128399bf802fe199fe62fe00bfd027d97bf802ffc2e1e5afe00bfcfa8195bf802ffc2e1e52fe00bfd078993bf800333f, 0xaa0031132c400311419fcc71000c44fe8330c400311c3a04bf1000c470e812ec400311c29f4b71000c470a7d2cc40031019e24af10000cf125588004f46c48bd5fb0378ce6473ba0, 0xa0826ae004fb64ca4b4d5580154aed500154ae5540154a0cfab75400552813fad5500154e2502b354005538741ac55001540ccfaaf54005527fc2ab5500154e270aab54000678754, 0xad8011a9f1a20578ff35095c24a34a89f228ad002fdc178bb04e9f46d60688e4a995c24a3aa8953b8de564009f468beb00009858589f32d551a6eb9a10d9c0ab3717a92abd5801c4, 0x8380eb40001a8894596e00c015c01d7546922580c003e1d31aba000ccfc060300701b25aae002fdc12dd6c3c9f468d0823b4aa3826bb38b849475512a771bcad802b27a40bf93e27, 0xab000ca1f5e3fcec6a128a1e4e536570002c4f996ab4b4687c2c13ab5a5d6f2ad55801884416eb227163f92a1e1a342b4004fa04fd59ad564017ee096d3e8d1a1052a8e0e56ab613, 0xc5002091309876078a000b13e650f858275dc480e04eb3f1b1dadc14574001e38a14dc4c792353e341d9a976905e04f120009995fc2576a04fcf1811baba00162353e1fab3feb846, 0x1d11952c4090b12b2c002a5464c9580047bd494a67946a9db30da2951025732964c65b30974be54000f8f5b18b005cf176d825d04a26c55b401737ea18518ac5803141c8184c290c, 0xa98d4d2e56e24630763f805c401000d50118859fdba40964b44767deca68d86b0d9ac565b1d9230006ea691cab2d0b038f266cac3b728322caf2d001f5c06f3b1a60cff7139d841d, 0x62028a2b60500204f00a9e5892c0010c4f0278054f2c48c0025492202211c5a958b14ea10f27b7b469e218024313c09e0153520576e705128d2d1008003c017ca05f6d02d804016c, 0x165b5464b4f9951a3424b10278b7fbc84a283740a287c423b1ef1500828012a436f5253ca3101108e2d27a561e162854e0155a01dd187c8c6585b6cb407c65051ec2ae200801b50b, 0x421b0c35e83370148205003108e16220989f32a36daa325a4814c50b04e54c42d0cb803a82bc5080a006211c2c441313e6509bf631093709604f83f4a800c4849123000c42211c4c, 0x76bfd1c44960eda0813f4b554e1971d5f286898e9250725274432f002fdc24131a3a5c00c42390265554b400ec7f1ea58000f8b13e8d32d553554b055abaffae0945034babc9475f, 0x130141f14bfc2c173d4bd91316e37d0c7689b98423e25a326400c06211c7544129708d982542ebf96b4cc66955305cc311f1699f31002e3108e180cd54d3329f97f3000621105b, 0xaaaa8646847dc800dc869a42ebcae8013ed00fbfc2c173d434b28669bf2ad13870c6062129232b80089bb6ac7038b99c269ab00226ed7ff05488f1d8e972c925b98d2df3d1553756, 0xfd55354b26029a09f551b9d6f2b4a506132ae0a1f75d0b413188228ae20cc71f4c801727db40dd04c618ceedcc6002097ebc3ed54f2c8a5092bc3b1a5b8e54131c62437e6300065, 0x6e128c6d3ae001a06e88dfb82594363226d4c712f20001f085258e003c0dd7ee09313f5cc6801a06ebf706b8160bc3451112ca1b18fcae000ca8069e3000ff820a1f6633bb72b800, 0x55236c081343b5e48f148a2be6e421b2bd028ab942e43213160d5c05000a4b92614dbd5c0007e658d053413f5c370a6fcff88858832f4a4c800d0375fb828d0fd7052ff0b05d9190, 0x4a8a53ea21407e17323e20464f24a1972190003849475512a771bcc8001b988471d5df1380ba0528749c2c8d323de3401884aa39f263792a8d2135e4c8013d0f930153232dcaab54, 0x768f3275a006212a8e3aa2094720fb05cc8b510f8b4206ce4c0083c4220b69409a57249c7695078b6c9000695b6864800dcc4238d887c811a166099334f532006211c6c441288c87, 0x112f55aca801f70d3f65000f9859eb24009eb73108e36128eb3288d6a5f599900310888896ddb59138b12a49182e066d37c9f90cbf731aab200c4220b790c0238d84a4a6498d5a, 0x99000b05c4fa6c6596003b6239534e5400ed89e572a004364b2995cb5251dc120168b6b9ca800d97ee0928b6d33f6591abf13cb72c0091c924a655f9e74344d060b3b81360d97b96, 0x830a0a57aca33d902e29a3458aa189ed8d95003217253ca0002c8283634001f0b61f108e054c926bf0be1c00160fe211c0a6e1b31a75994342e8354c2f70942490d8395cb3372869, 0x898a88e864624a224bcae1c013da4a39741f420db1abdcae58717a143b6262abcb90d397841499ed7a62309e625b3446395004f4a67e6865c013d6414c2e8dcb0027abac6d251cff, 0x4f42d00140a88e864624b317cbe98496ce5d2385bb77c0e32f07cd8027a16c3c0050ed898a88e864624af91125ae91d981c65e0f99004f5189225ae8a4996485f30009e87f0e28, 0x8c6a400785d130ca9fd40027aef240d51c94670c494aa799934c856fc1d07a70039a266fd30027ba4240d7108e671852831553ccc88595c3f4a009ea49184b292eb48000b04f81a3, 0x38027ba647a91b40746b0c9807007128207038027b87cdc05df990b4010078672e894597eea4dc8570c1507a9004f42d878066dde80671673301d1e945678a260a1f1583ea10693, 0x5d05d3e932661c013d0b40050075ec3e0e83634170eba29b65b061878027a75253609893548aa2ba62236b0e000b61e0028cce6ddf01d1e9457a7d4aa8f70542c3e2a0733a91be75, 0x55694f4cf77be0b50f00555547b3d405f086d2802928e1c606f19cc890563a3002c5bcb2801659c86403f0ca8e1f8bd90b1004f49459a4a3afa38dbe64013d634150a3b76e59907e, 0x1dbf888e8155ea65a90043c3e070b2eb2b96bce9c013da4a3af191c0e71757ad2de4503f2ca00f0dd89af59c74bc800837917bf34a009e8580ebd800a21f8709a0d91996768cc755, 0x791e75e00878580ebdd39b2fd810fe722332146b8010f0f8580ebd051b2fd81d4b23559c88cc851a9004f61e1f0b01d7ac86f16c83909944d0daa000580ebd3ac3c141741a4d52c6, 0x87829748e29e46b132004f40e841087c2ca9499d2f2bd258f9190f000580f0fd382a64c84985c0e009ee9e1e1603af4d985c25fb520a0febb55afa260e64284344e64009e94f2ed0, 0x18256b904ad130e2b92598582d33e9a5bf79003792617ad0017e930bcc800070b07d0932bc829c30f5fb78582988906b52f878000e841087c2cbabce5b303ebc8027a07425faf017, 0x8b1c5608f94cf28d53b60ea371c8f47e41218ca22451900465614642c5a5353b0d8ac764b2d98e28f1da9098b925985bb7940195a719005a2f37900215547b4d5a5e48e4a2047631, 0x2996e88f0c18ed895b00445db076f56eef5b004010d13bf704b2ce76bfeee5bab415ac7a78a025d8f47195a84b2ab76ee001f905918f005de0086c7b7962aa3d2060afc8cddc0085, 0x551ecf4d2c38002d0f800a00eedad9b74f0770e6470cec41a4c6e61566d5387161e9555b004f42d0f8005d067e54a7c562a29ba2885bc14634e009ebb6fd11c2e12b617419fa0a9f, 0x1401c2e83828730e753837c0e00548a9cce837a3db444c3802b61687c00500736e1c2e8354c16e02a733a0188f6d11018009f4fc180c004020ee1716647085676220ad63184caa54, 0xad8002d0f800a264070641f4607004f6928e5d4002e8329c153f583f3e1da5942b6018009e85a1f00ad832fd7803c1dc2decca1440ce8298c26ebc8bc4b6941927c0e00ad85a1f00, 0x4f40e1687c005107ad930dcb146a7ccb7209e260b5b0041c40b158801631158801daffbf5dc3d053d3c5d8b113ac4010f0b41c0f00142ea928ed1e587e48cddf5c998db9dae2a4, 0x49aea928e29d613f4bb48e1b0612ca8df17340aaab6009e9ce1ebaa4a38a7584fb60d4597c43c013d2627db06535165f10f004f42d0f800a00f5b0ba0c1905262353e7eb93b43807, 0x24dbc491eb11b056cc0027b00ad8a00eff6dc3d269fb88ac550cde5cdf577553e0f65982b610b87000bcf29462926ee00408d1542f3cb16e6009eaa5464bb88027a2803bfdb70f, 0x16082b6d06c166f90a3caa9f081878027aff8014c34ba85130b2862dba0eabd1fb15283982b58ad5b004f40f001436dff0f49d6f0e530d428b2862dba0eabd1fb1493984a358390f, 0x21b1f4e003e03f4e6f478e462c7078027b03d3d7ebda7002e83494cdae57c49321d58a95553702c675369c004318bb33600e1d001e0f00431f47fc38003410080027a07800a1ff0f, 0x10341b06128b65750a25165dc0f32a02ee9e5cb0b52182469d29122183c010c6d86200dc396a4013d772eac0db7fd5154813e61c1e9e0c69e2503af9b6bcbe4a10c1e0037b951e39, 0x1d44b62009eb1d7db02112624b93812d49b0002511e89db93470b9d80027b067716b5cc75c9252838b4c129677d78008094218ea25ae004f4a2ba82128dce7d50027a2c8781dfedb, 0x550c4ce8fda000da37476cc013d41008feba82278dc4b746c8013d8a3bb5e82011fd7544826913c6e2d39f04634a31555b1183d36000a006404020041b5f7dd86c52837dbebc0043, 0x830a0526d5f3a06fb14a6cc013d2d8a615b0000b21e07078a052eedf45355b0d9419bbb363ed4da8e520e0e0b96b1341e00bc410eeaac8bc92830da80367043baa9e5b440bf36600, 0x78027b0f0801c580f29ae89960d86cc05a4dabbb7d14739fe09b231d7ea8aaaf2518bb1183d004009eae80e28851650cce741fc969eda8000fb3df0a2150c436cc00ba1601dff04, 0xc160e498492e145e387803c013d29d1364c51e925e09462070ac7c666cc013d2dc2b044662ec8013d5d131274403bfc1e5b236098a0f0001dfe288224d7514738e0eac554926da94, 0x808a04a1d896e4013dc49b9e27c340c977b6004f4040f4fa361e1003aea896d51dc4c2656c624dcf1819f36a009edde4aaa192524724a20027a02878400e535d510989307ecb6723, 0x3cc3c013d038083eff142ea928eca94f0378ce644f35814bed00fc6a1681e009ec3c200207a353fb5289e5b14bdca387169010027a0f87ed4a2d80127cf282468400f44db5c7710c, 0x9e81c041f7f8a01e0adac9773c029d54528749dc53f75a271400ff82314d8e71491927c0004f64724dc8027aff878a52646daa7ca7b2da8036543d9000f22f62ed400e7319b1f704, 0x743acb5c649ae1722cc72a928cf1880800020f81dfe280782b6bc5739b1e525dcd578c2ca2251f64934af38c009ef14040f0501c3eff1439ceae8dac9773c029d56e29fdc5138c00, 0x683611e653518554f85cb64b231d73eb34009e930142c0101e0420373fe08288020b5f0ebf802f80f1208add6e005ff340f004f40e020fbfc500f056d6ab25dcf00a7c5739d4946c, 0x265251cba03c35045187324817ddbe546f8d39a15b6d6891384aa4cd00004bf038b2dd9a5d23948766d8a0530ddf20b1b0e648dc81b7bedb8013d012fc980a1601efe297fb6c4076, 0x47668b77ddbe576a2843c0224e3411c610c91bdb8013d012fedc8d265251d9a2ddf76f955d01dfedb399da0ea471944385e6b6d400025f81e059a143fdb673cd0027a02812fedc8d, 0x399da0010df2e9499a28871b0d62f6d4013db7131a0d8b9184a22cb6a8f7c009edb80e2943919787672e68144c253ba249f6c18f1372da802928e7190734009e8097f6e469317549, 0x25631568134b4f8a00803b9047771421d66ddf0027bb5b70080ebaa4a3a917a20d410451bed45c5b7a965470ee843606ec723125b6f8348cd80b63817a2595004f6dc07dabfdb61f, 0x3ab857e8cde8b253a255815eeeb1899cdae5604041205006f6a729e29050c594a9180b0c699f40a00e292cea9e7299dd87084078e2a37396f8a006eb88025a263b13d2b1629cece5, 0x1899dcac00481401014d16f6843139790ea87c718cecc42b5e0c7d2bb478c0080aed80091abbb8ad78315cf4d1e3000781f4af1400e232268968cda37946051381400644d12d46de, 0x2ddf37c1f7f8a412dc3a9b1c4a975948f02167ba8013d0f809058d7108496054f02400bf71378ea6475385344b466d37b29a9e1b4561b158ec965b35a00a5bb5baed46d80c238cf7, 0x14881ff68004f72bb5b70080eeab4401dcd808184a2d9b5388dafd20b149294165b6e2ea00060fe9eb50027aeacaed6dc070fbfc537110c19b218295eb8168004f72bb5b70080fb2, 0xbc634ef91df449ca70c68010e44862504dbe00411fa3d20b171a009edb80fb2016d72aeab45ac3052803703e21c035cc16d004f6e2a9d916ceb7c6e015056b004f5c44b02a780a00, 0xc064012000380addb5cabaad16bc687c4306b68000e02b76d72aeab45ac57b2b6b8b1a7504b7012009ec0020ee756576b6e0101dc44b02e360d01678f7708063ed31a003abba006d, 0x141f4673b43855275b58000e287f87db76e010ac5418de41f467342b860b99671a4c6fa551ec56009e81c12287fdbb650a209658b8b75002dc0203ed72aeab45ac136d0c401b97a, 0x4f6dc020382450ff6d87dd42b860a90d6bbe1459c7775be0d36d6c423168e1bb1d7c8c248cd80b626824013d260171600398e00a8eb6801d40915a0ad62b0001c12287f87db76e, 0x2480812de813a85628868421d0670637702147a275e4ec68027a090101dbd02158a21a10b75b51c4cbf92d478d004f47181ce168808cb68017504375ac00731eaf1d4007fb6ce62b, 0xb48e19253512e458a4501340e000380adc096f408562886841d56b4143b1a7605239496ddc008013d048080ede810ac510db73aad682c6840144cbf9b9dc9f3b9a9e40a005b80ebc, 0xc182820a638c0edacd2b9514009001f4f4acb6800581346c0d883b080027a4a4e9f4c6f2050027a0228a7516a23b8b1e4333eaf0ec6953024013d012ea928e411453a8b3b92296be, 0xb7154cb8c6a5b8017e792a8f56e004f686ba3761708fdc1930581046dadd410004f40407261b8122042a35440a751442703048027a4c46a7ee40a004f40e6ec2e10980204d0e08fd, 0x8fc785000808a134cb0d044ddbda6d1c500042c4e02ef38e2574524135efe5330188a10d2fe34287bdea31a3471ad3516a5140a000da5d8948490c68003c8d518ec28bbbf8027a4c, 0x18a6cb8627ba34481286b20be221aa742200591e134cb0886cdcb5a6d1c36000d5bd65299e51aa76c90c6e411c8fc79640080bbd0b170f0a0f1a80d5bd65299e51aa76c90c6e411c, 0xd151b0d29a9d86c563b2596ccef80de5006569becb29a002162eef8086ce228478ee26782935c22a4111b822005868a8c858b4a6a761b158ec965b32aaf27b43b684400411e0228c, 0xc2bf7098308028416b0bc350c5987275416e81844e3196fbf0c72d7906c00858bbbe02280d84434ba111b8220042c4e02ef38a90982240194f0d37ea68945943b9444005d1b9fb6f, 0x19cb5f8045b97160a63b19dcc04001d4d2c15800387c402010013dbf5e0e2a4531293a63c8bade4869684632fc4d0027a530ba7c14223c8a00149522a8d022004f412020d2ea866e, 0x1f9651604004f6fd8126010c24a2ca4738eb88a50ca452fb516e8018ab008009e931400475c40cb8c7e350ba04004f5408b260fd0d0e295b9fc0432e31f804005f928a045a75e4aa, 0x3b298949d319a5e4b5004f5228b252c8013dce0fcb28b580027a2b0d8240473103a9789846914a70d4d0027b7ec086c12021443408200523b383f2ca2c08009edfb030d4d0111d9c, 0x1bbb1fd06679ed34009e86c1202bf5e0082b4d2d61a5365a2d6461475eb23943c8b9a80400436fd7865a3b227916bed96009eb70040a25274c6f219d7596009edfb02b0472c88abc, 0x4f6fd78c0ac3230dac14c50009e86c1202021ba928e520e0ec9a1b122003f7211578286494972b72717d4004004f4086ea4a90e276470e036090122f2cc84b184569a5e14d7242, 0x29a7d447925666aa8ebd06c00020486c082c14010002837046928e4c0e050009e9ba928e1c1206c8d4cc00a63f648520b7038845c626088027b7e14238988d4fa88cbb675c34b228, 0xe0264013d5d06926a82527544a03195a4bb94a0ee07053613800046f00858935406d74b23aba152261411d0cbe8485050009eae8044a4e98e4bb9162883500859b02704d98a0013d, 0x552680181bc67322403c8b9f8cb004f586b93093540b5000e2f58158268013ddcaca4b26240b64e9d9418470b94c80004baa1ac89c200bc113236c14007e4e003fc04ba593148b00, 0x551edfc5c5017c94dc4d0016ac3531d632009eac8a6f28b2b154353cb522e0018b3da83a1f1f20b16004f4a44b6ec188e3ed8bc8013d6f14d32a44d2d4908b4b18596378333cf031, 0x830a232f21a8e9a80e40bf9a45c07003874007038013d2992688c7790d5a82800011bc021413934935406c36009e811bc282714c04200b849fe9a472522f19a212476c7292dda878, 0x3ac9275a1041051b9c10da4a3f770b450000256926207fb78360e0d0080eb24a3148a42d539f809d3ac4866c31a8e9e828004f4040759208a2534ea893277160802e124a2a940ff, 0x261cdb09a006211c8851131507554ba04c99004f408de0d83a8607d0868042827250923b62a0c2efe541d494e851280ba43312dc50009eee4718292e07419d2700008de0d83a8602, 0x229b22807004f404046f06c0eb20706b4343140b126a8271d4949a54a754517d9b15ff0424914d8c4890503b0602000267d2c3f99a858b8005988472204a990b315fedb0f871ad98, 0xd8004a43c51ba2b14420a00013c423910f97f038fa350e3d036000ec48423e45a44940e004f458ba023c2040249aa094a24c81c26583f3f99a1c0380004ba590680902d9b15ff04, 0x328bd2607004f458ba023c204020399498a24698546d90e86d8a4962050f8f1761b44cdd038003a1381b12e01b0d80058490b6211c8825184a25748aa16e4c4fa8c652a2c86c8828, 0x3fb493400023c17543012c850c58a700789a004f43407023c17543012c8509481194980a5505cd07c62a99b44a213630099006e49182928fcca2f73b0cea28002e808f01601f7325, 0x2297d6e9900011e1020106975435901c50944ca699b441905d54a83181c01884a2b064cd004f43407023c17543012c85094815698a9a22bfe143c1c9650cd64eb61d10c310ceb64b, 0x28a8db34cbd0306f702faa96e3222a5818009e81204f0039e6ab4bb494c049916288c25151b66f437b8164287c7bb1c4a347c264013daad2ed2f0812aae6324b1206d146c0fcc2f8, 0x39e4a602062c9357216288c2512528db2dc2cbacdb700a2f9ba47060027a04813c00e79aa94c04991605e889a004f550a225264013d02409e0073cd5696530123ad2994185d4461, 0x3cd56960c468b02eaa3e3c91c22525a56a481ba2db261020027b555514d6525dca5134a06c458a44b5f381baf223974e4fed3bc800b96c8fa2c009e94cc2515cc5934009e81204f0, 0x27ac00004160a42f737c088008b6c0d818009ed251cba0123458a403a2d40485c9489abe038027a04468a6928e5d008c2515c9212396c05a200d9580df0207004f40404813c00e53, 0x110027a6128adc90378433c627b6308800f7a9030013da4aea9150a8a38080203906fb52db8e1a00c3094698d9bd41c6e2258118beb7038027a61a4aea9150a8d49f0e41a1a96ea8, 0xa4542a3522980870227c391606128c1c6c844893ce4d7110013a8b199206d07411f58eb0004f6928e0201cb77ddb8e17453a4542a20243918c19a0608916481b2dca5085f134e0d6, 0x394cb77da96dc44bf48b20903664c00a4b07c3916a6a3b2b9482c038027b49471217548a8546a4f8720cca0b75a8008a605bac0013d41145928b24244013da4a3808072ddf76eba, 0x5a824a2b16c0f96a009e8080eb25f9304448c42345894020a5603e589b840ed88c4e62866e2d4013d6cc20a4b100010520783ac4dcb0004f572c929088013d02009754947522a151, 0xf3b5ffc12ca1a60950bafead2d69c5c013d0101d643e5a8697e4c468b09094020a5a11632cb554f818969dee4004f4580726009600968360ca4a55298d0b0004f40ebf260096422, 0x37081fb032d55960009e81c9802591964aaadca04d0ed7c2987993948027ab50d01d7e4c468b004b22425008291f390126eb4081faed89c5c872c720011a1e76c5db90098c5c008d, 0x720f18a79553c8f8b5004f491884a341b0616cb90f29a55390013d246218b0a2ceb9dd00c38cdc8009e92b00d85a8027a07020097e4c468b052b50d2c1c8b9649853aa02aca5a009, 0x5ae092abaa2a0cb10962461385e498c04e9b790028543022c16bb2c120e30e4004f4b6b5004f40e04582d4a64c49ccb60b0002c00407590111a2c1485ed0ff6db416aa63b4649188]
private def c_0_1 : List Nat := [0x9500264e7433a1f86499000ea63743ed0d32002e9fb0a8cca4c66c674a8013d254a400c2739163200725097545a18696b824abca15b24398127094e054ac944d8c1e400a1069c943, 0x5d5161ec273c667833a33fd9c3c878027a59a3001cf19433a1f4649e002841a7225654c4792ea8a759498dd0c367218870f7f0e61e00a12ea8a937939034560aa25367c182ae5532, 0x3633850009ee125400725083495953121f0a8490a1e00a1069c89595311e4baa2c3d5630554f0eb297430d0c437f3e4023919dd5170f00309cf1919d19fece1e4f001420d3912af2, 0x5b4a8014622ada7800a10697543d0bca1ee44a9258856a2cc8687c9539e8c865b3448a807d4a8012931b465400dc93a4af017c3c00f2a12ea8b4387ee7058392caa65851430a5263, 0x1443d2a494a310ac15953f6153c5439c8ab6a997d421415405d06d140027a61a9802526c5b338666355cf001420d2ea87a1790a21ee44a9258856a2ca95634780f5ff3c73bee5233, 0x3f6128489b5cbb550039de09c4550d741aa9d1942fdc14258842248c126c219ca954ac153a1f864950004c1e743ccda3c89ca800bad0d0c350f24b10ac007939284baa2e86861a, 0x41961149c3f3c0ac93951d5d0c3aab10604384bfa641e550a0018220554008a2b272555595001cf4349b0a3233670f2aa30626087f5500339e0ba0d346ab32432a9d1130f1b60755, 0x5cd1a650336c4d9e3c1ab3a84001c8ea2732002e926f221c26540043391ceb99490d70fe1d33c6a317cbc8013d2d39000b96196126009e92cb0000d048ac00a10697543a2b91e428, 0x9e948a4005c31a8555004f4a342002ea8693953109155613a0eb2a002e9261a584a9d075611212b428cbf6ad2a003a0ea5836b09731367cc8783518bceac005d3c9d0752c39d8519, 0x95555768d093a2b55b241d51d5b003a176b0611212a948cd6c7c7082d7684cead800667755d74011589c043c3c41416b600740a11a12582e5264d29296027066198ceab7e1e6b400, 0x72136fa89db8d9b0d60f554015b144aaaa8d092c11c954a24c8ee73aca6c29d6734f8a6c1f1e6c56375c2c0226b2000f2ab78a06c6001420abb06699f8f2abb1000666355d840028, 0x798e4008a4813ec8001423654125812172c3499494adf1b606f19cc88fcf22d7dd6c00485cd4d1ab06c3385aab199a58e7d82b7c3c4d3326dbe001423654125dd56b764242e58753, 0x1ca396095b2d6d26e78c91ead327458cb0d36a0d6cc00ada4e5529a139e3247a355a6511828f2ca00612e2535b00554508d95049615b612e2a76494ae54acb278dd38d7348c07272, 0xa11a120aa4c909458255063973c648eff1e3386a337d0e400484a8a0eb617434c86473e3e4720014235612a09554728e4ad6ecb663ad85d0ce69bc8d879758480028aaa365412, 0x3333d542e09000508d0905506b01cae91d4852121e55a5cb0ea25272136a4c744a6d56301c8027b5079000508d0905506b0499212a941cd4e52e78c91e8d5699431faebb19e1a839, 0x2b049608e52920ecb9521482abe6f8db0378ce6447e7916bec9a0014234ac12582e2a7425caf6528e52b2c9e376cb5ce639000a11a120aac072c25c56ea6ba4729548b927b2d3837, 0x8a2ac8e453539aaa0014234acb01c93596484a84aa658293748ee48caadd6333734f2e6a704a8002846959603926b2c90953cbecc75d6e46400b9659617ccb004f6b8cb000e4508d, 0x89a18b5926190d28269589df70d3f16801c12d238ea8c1325093316193186005eb707e86c42211c594eb3b8b131f085189225d58012a14234acb01c93596484a848dcf06cc58f26d, 0x3cc65a847321e1ba3900556542846959603926b2c9095092add6332d3b9f716b1cb5865a004f712c3000a11a56581212b4622a759c5ae28fac45a0055b828e2533b009d3af15db8e, 0x4695824b0242549aab199688acb6834cdd467eb6c006a3f36d960019beddc81969f878f90abfd88422d0017465681b9fa4d7d8d5a8fc72134006523d19f98c26800503926b2e545a, 0x5c4a57b5359234ac12582ae4bb94abc28d19683eda86eb51f6087342b8207b40abc000ba92ee4512d6585588427f30c74d98c8017525dcbf4dcf040cb596f70a90988f0000e57428, 0x40cb5f2271c800508d2b2c024395d36d73535c3c15725dca54b43322b4d96120054d7465c6341f86e723f5e0001cae8508d2b049b6b8a9bc0cad06a1b900fd7dd19b6006d8e57428, 0x6580570d88b391b68e4aa4cb0331f699f24500802d2366d801b4eca9d19b2f9859c03a014f374fe01002c0508d2b2ac246a65a414b25dc969715394ae633425eb2c0045198e4b400, 0x18251be000f4c9292a00429ff4242c1632002b20c2b0c551edbe0000ac0508d2b2ae96b8698cd2095dc921b7255cae8a4be63b7d06cb002c0508d2b2ae961240aa84e15763ddb41e, 0xb2ea6d45cac11a56559206a8e4aca5be3e1e35e32dca115dff2a4a3102adf000c084f9950008e4589c6400284695960cba9ae4909500b506ad055849dc4722d19bf19954b1e627, 0x3ec0001a9aa8620221771f5f4ab4055401006e1c94ae63ad5400df658a002d058234acab4756e526e5eb96847181bc42a304a4c40153a5ee6d3251bae94b425ec009e726bcac0028, 0x5c1f890c961001dc8dc422072bf611f82ed34a984ae3c5cb5c7c3900237108e440e5a6d030944ae6e5cb52012c729c47200c421c4e94218c558168028600000d556091376885dd00, 0x4aafc8a6a89b987c2125a304800c4220b68e770e4484a7cb4d02240009310884716c949d69858fc951a2357e2796890017691904b7244689184bad09b24ba0c0e744800bb208a2d3, 0x252e91ca5a10dd7a4f34b5ce48579c1460660aa3c0200ad9b894006f8a197535c805a0b046959561295a3a635b94a1cdcbd15bacfa241c80310882da3848862ca759cd35c05b8a7e, 0x68351002e4756e52b2251917b427ea3c48574e0b8016b39b814e184780002283caeab6651c800508d2b2c196df00a56c9b95ec9684ba00801be2865d4d7201682c11a56558e68ceb, 0x90a11a5658195a06ec0bf73a9525352a6e46998c66fa43915ca7181c49063cb5b080065681b9fb8c4054e53465cb71dc3e1e35ed657250027ba01c800021214234acb05c54d7239, 0x23b3867b1893d10b24000ce5523000b89028469588ee4678fb63ae62056000024255de3e670cd5a0e6f80090ef7d0f90e45890387494070027a0e07000ac9462055960000e84722e, 0x799166524000a11a2e6124c90cb2b2c12a128054d9e9e1f0ea460e198c1e700000f88fb191800508d1730926486595960950937c8f0021c25070a91c907c3c7a40000d8924900043, 0x19d755adc0711c1c005c960a4be92000902d5cb4ea70000048508d138543cfe610005c01090a11a565830926484ab2e00314046526008c91c86f98c802483e1e46626f943c6400ee, 0xbc673224107200efa509001f6d3a3038002846958022e072e91c7980004002e00848508d2b2c126796830a009492039340e000a11a56580b89095009e4251969a69340024254c680, 0x6e91d26000900451b992c985f27684a0705600004514903a38242fa5aaed27e408d071731736298db421498f01203dc865d5b0480153a13646ec74b852e02e005251c01143407181, 0x613a1046d8cc164c009ec663200b01d6bedc5ed792a3c22c4e320080b74dac2000782a277f26800040bda12e0049b4ea729a13517adc321e17cdd23a4c0063401dda8bd6e160a4be, 0x698cd6c5d2e2863200094a684dc5e8a2a6d449a7cdc56c411e32e84d2a92831740002529a13717a471454da856c424ea89f36ed0581e0ac660b19002312458490003c15133fa4e00, 0x141b9d0798c8092e99740031095558d23200091b8ad88008a13e93aa25d2aab248f5281e0aa6a4d278ca49fee8698ccfac674000509f2b62002974a925281e0abf8249355c9d24e8, 0x900002561425da0798ce20242c0bd1134002b6202401143a24c974a925281e0aa6ac6bb49bad56f10719866c6411f5c05833b512e002b04802284f9e632024cdcb6d26001582401, 0x8080899515c8cb5308495b2a3dc86c3ac524b10287cdf3b12e00092eb43430d007050f20958000114048ad884bb40f319010113499515caa729a136546dca33aee0830a1f37cf7, 0x1a195889c4cdc4287c7443042d98ac18b0e415381fae706834013e9f8341a00090a228d82fd1a150c000480249620503446df42a188672269d000763e43a8067a6800284f849741a, 0x9068ac0d659252ac50b80400560906802284fa5d2b1924b11060dbb83400284f95824010d25d2a49621f106ba8c996e214068f60906610744cec068012e284f849741a00a563249, 0x6e048009ca299526d0373f4aed3c618da8ad78161c8dd7d0610ea6501c4a8fe0b80002b006e211cbfa299526d0373f52a949854e53466a371000e1204801884aa5156aa180340001, 0x4f56d56384c62800007109424a54048e195c99a9b31a00a8e13eb48b055710800004220a4403b76cb02e0000e211cb05fa568a0d32b41266e7e8482ec825352a6e469be8c645, 0x191e9a0f85a8800001c4250929502110048e103428a2822958e26243a81c32910000c4575021c00b7690c4e20000d4cb0a071154ac0000b428aac4dbb0c68031299ecd238155c445, 0x7fe21108e14115a04c2dafca683848a000ed7f9fa0ebf421b0cb136e3dd0c45006211c887fbb659112da35a07e5fb225a6a1624066f92ca1ab313258e972280062128494a81040aa, 0x2ca18d4d85c27626e61f884748e4612c500076bfc517622dfaf111c896da07e6463c5af914002eced7f9157549a4542a20c2db40fd07640d88a00bb115a04c2dafef97b29eac8a00, 0x2c80c00ed7f96c76d03f1065f071604c0603003b5ffc12dbb11a280f2a88b17259647eb81400216f9418b5904b00704faf9561642cb81fcc12a45003b5ffc12dbb050d03e9f9f2bf, 0x2280003884a1252a02470cae4cd5518ceee11400003884a1252a0422081b4fe4700964b5680cae4cd5500d012e379f5f4e46cc8ce0c10180382ec7fbb4504920a551c033e859f29d, 0x75988d81738cb0fa3b8380c01884a1252a0401238a4568c05c0001c42511c494a80808290b8800718143428a4b75be09907709b00600a11f53a4c000048ae1a11dd3a4b004a4c69d, 0xc000da6467880009045189129b221e8ccda0b80002410237a0438bf606f19dc88e45e0aa2e85261200295487605000038847250244901a541402022a13244949d48ab54ea81c4aa, 0x4211400012c149c4180000ef97bd585c0f4852a91e466a8aaaa41700004077cbeedc7102bdeaf732517b428a4b0105c928931060b0527105c000168514960250881c4183c41dec21, 0xc0bf4739d0b8000203dc85d7e0a92d14cad0499b835a1c0bf4739d0180002bf58524140a0000c257cbedec2fb7d59140f4855bcaa5510b8000238dcc945ed0a286040e23c209ed07, 0x998c400015fd141a1a18a4cca0d0052ace31000057f455800c2e944a834cad049dac566e39a148503760c6a6585c380785206802a6556b14800b96a0c46200a2ee64a656824cdda1, 0x188001a0f0911739810c8003419079141e000ccec32000cd067f3a0c80033c39fce432000cd0283380c80033c2e1cdc32000ccfa81360c8006219e14d4320018cfb89341880033c4, 0x6f40ad6ea140001a0f01865282824a557802020c554425a95852f83329a52694e864000306864500f4a1252a42a28600431552f15ca8949a540713115800044fb42d0420024c9745, 0x423601a000081e92a5472e97e501112170c8a102800035d5240e8ea4295480a093caa35255aa8cc030000c322906b1406000cd0c1a12c1034000306864500f24919290a090a40001, 0xbc6445e0e401df4a0d000040e8aa4aea90f2a8a951d7da96dd563881034a062090656c4471830cc0d000040ebaa1591c21900006928e5d1206cc783a0824000080e928e03ae9622e, 0x81d140aa4a397412be88b6e191c2c5b0841100292baa43caa20752a3afb52dbaac706a680880001a4a397441810e2f191178390077d2848000103a2a92a5472e81a416f408a038, 0x5e8640153279c9ae2200036928e5b0d866ce0c80003495d521e55103a951c8a0503444503137832b5bed4b6eab1c03088b61b41d9c7d068000f495d521e551a92ad4ae3061981800, 0x41a07a4a951cba2486482126f408ec501c272f034c888980697da1a1cfc3c048002d1fbec44000083493495d521e55103a951d7da90336f4b558e0690268178334283b6d0822, 0x1b2429a4110000212a4a397578c88645a77640640001a4a3af191c0e700ea5092fc149c352e832b58034d91420c8000349475e32381ce01d4a125f829386a5d089f6c84320a1c19, 0x5d32052820632486378083000010c81c240a4e5254abf3b23974bb111206ec8600a68491411a418b66707e02d72e87c00720fa943e000084a928e5d32284825c3256a40870a40001, 0x7583570d319844000794d0a8cdc068000f4532a4c180003d17721792868ca930500002035d5240e8e5283424bf05270d4190f8c018481b0cd92f37aa083c1103800021f0c84a928e, 0x5fd151b0213ac03a92538e8ea58383022ce56c51832000380406bf056228a8d5849018ab08a0425025889dee0d5c3607c110001c066e61bc424000081d60bf0562018ab4ad15a06e, 0x162969b475988f76fe0e87a2a290001c0219582fc158855a568ab8698cc3e00099e9561a000040607582fc158855a568a8d35204250213bb1ee196cd4cb0e45c398b419000040607, 0x198383200729d4d68e771d20c721e29459744c070380074a2c82496525a351b8e4763d1f14ad2d986a3c829b4e52c8439220e000c259a79458d0d0994d3ea33e051d81c0ec183800, 0xf800020708afe8a1932b40dcfd056216095a9ca68cd46e200c84a072c8488f0f8000207018457e0ac42c12b4546aac32d03730c24fd818c035043987ea729a3350f6e0338718027, 0x56212a110c995a06e7e87d3822a9ca68cd46e19094575923c1400018040e115fd143265681b91a1e81889fa0ac42c1718c26b51bee4110000e015f864ca0ac42c12b450fae1a633, 0x69c1a321632b782c00c42393ace0b2548c3424bb5569c1e0f4cab62a311047984388426456858000f08867021f006733a190001c15b91c495a02f0880014070783c000103ac17f45, 0x3c140701ca458bda150f424e4a92580c41ed4cdd6b3b3f4aea7a32702a9a3d05400150a0984f0e0a800ca7c710900153722da0255110001e0a0380564024a92588c658d09043d, 0x3ac80419c08452a16248a6a65869ada32242a844000a0780db2cf148f4f61a830a400070503c06b2010652a16cf12444d9678a47a7b0d418320003805b2cf321ec48e24fb4c2a29, 0x1850550117801d8171700006010383c5db90bc95bd581385c0007052c804160c8a45b19093405c000380c1e0c32eb13e27bd8385a000081c06deb889c5200018504d010c8001e0a, 0x385c441617364606e760a42e000501c1e01590092a49a9b4d6d19329540a2e004f75a220003c14070085df22e590092a16248bc61532c089a6b67b994aae20b80006d9518786000, 0x50520308238bd0cbe4ee78ea58c09b840de70868114285020013d30820beb70400283c40402000010181c290184065d8f90f0bd0c9f4cbdcca160001c3eb2088582e1917be42200, 0x111945ad30301800ef809ec2c000183c0e110f8503216043b80cd34ea0405c555bd0c824048000e010782a115394b3db8e533b8812764ab800c576b818013fe20180c00038041e03, 0x180b02cec50970525415858009b660782c000503c06164ed4db2cf519ec58064a8f40c000383c14920b11ddc02e2a540c7b67ab6a6346985800010780c0e920b11ddd0802c18dc1a, 0x4ac64686576b788c060001c1e0a0fd4db209376073c0d6240c76090001c020a94b79c342620ec88fe04800221f048180c00038041e0a0305aa6d34eb4404558c814ca060000db2a3, 0x181c14060f85ea6096cb3d00354905048021604d32ea83024000f4aaac66240003c229519aad00167a05c000a1e8f1b0160000c042c51044000f03804141f0881812d34eb3805c5, 0x2ac21c46e030001e0a0380c02958caada09f1e9b83cde0b8ac0007078280601590092a494046556d04f8f43c176f04848c63f9f60c290003c067b0d41848000500c8c277fcb02e00, 0x80000e0307828dc65060893e107e8792a3db5825002d074b08ced048000e0a32a7c18d4783908c177d024000a078040e1f0302564024a92452cf77d4cb0e45b67b022b31af4eec4, 0x168000601038281e096819444951a2720446b8a677e1d10b89b1073699284577d3f77c86890a40003038085899110000e030780412de08254042c4c824000a018f48ced1a27c3c17, 0xa302400fe760bdf4ad15086242a0001c02643db885e000500c1e0103826042913b40ca224a91868ed4e1243a05569e100646229cf66f7c8b68cce0b1c9802e00005fb0a423620e57, 0x12919fcec09850d0c563b941b578830808000380c140f0eaac04b2023e1db460686d8a491e3122414df058000107828060704c09a065112548c344e3b45227170a9644b1e0585b12, 0xaaac2ede1404834150003c14070080e52bda150f424e1625492c40f1902ade7109cf6ec0a800062c088953f5340a8dd81d068001e030501c12ab010105811112c93f5394a8c3a16, 0x50efc4d0e058027a0b0580385410582c00070080c1e335937a58fe3dc390d750b39438695385800673b29c2c004fb42a6156a0540007008281e03948b03cbda150f424e4a9247ac4, 0x15925a09f758407a1e073fde2330d1f58c0d0003c14010181c080906a56322b24919a0eb6f03824c31982cb0e46ebf0fe7b6302c00070500c02492303866155b2c9a03d06b502c0b, 0x380e8a6d71211bc02162a153290e851acfe2f008000f0501ef77ddbeac8a060007c0c0402000060a04810160d010b022224fd4c686a40a8d781d0d84c98f1b8010000a0780d2b19, 0x50128ade5ae7b028436b8804090eaa43d074102c1acea995d4202001fcfaad068000345d937816000081c0745713781214292a53c273dbb012000380415456f2d63105410240001, 0x6f2d40c020c33c1b8b84405c4851d898c9067b868cebb068001e07008280604a2b796a06010619f9ec0a08f0e1949d4d8ce838790a3b54b5c2860633e06a3334b041a000780c0207, 0x46099d8fe3daf8ce49192dd8e5409a0cf49084038a0de3004046414a83800f8719902000763f8f69f0708f751007001d86755a5500641c34dc6d52cd91ca0e0000414070780c0945, 0xa02c26ec961ed5a090003c020702515bcb50367b020d04209c2753602410000081c1e030503409456f2d40c020c33f170880b881c263a991fcec0d090ce3d72b018e081a820019b, 0xc0e0f0082809456f2d40c088c02c269523008138b840647b2c76824000a0083c060702515bcb503022300bcf60428092f09d98a90d1604009000280e01018128ade5a8181118, 0x8c034280b09a54939ec0aad38ad40189a33c2bb8420000501c020302515bcb503022300d0a02c267b3d2b41c00050040e0f018128ade5a818111805e7b0202c5b883258103dc340d, 0xf3d4d8e108d4caad1088001403078040e0e02515bcb503022300d0a02c269524e7b025e13cf152e12c04424000501d040b50a78c4573fb4422000500c1e070083809456f2d40c08, 0x101008009ee7c08000081c1e0a018128ade5a818040805c60269504834280e080d024f708abdec1e010001e0a0181c0204a2b796a060446016134a840680e06850139ec0a00c8a9, 0xc0e0432028000300819c4030001004080280c1278dfb3c0600038181e010481004054f1e00a000101c0c180480004040301c960800008080c030000407d08080004010e40400, 0xa0300b380200008080877008000202a100c000303005c2010000c0e75018001205040840a00050259e09]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1
private theorem chk_0 : checkSymLeaf 480904 481952 autsM_0 autsA_0 autsB_0 specs_0 [] 9 9 511 63 1013 38 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 481952 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0
private def autsB_1 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,3,5,4,6]]
private def specs_1 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_1 : autsB_1.all (isAutWord 7 243616) = true := by decide
private def ptags_1 : List Nat := [0x5e471000564710005e2710005a2710, 0x5e6710005a67100056671000526710, 0x564810005e2810005a871000568710, 0x5e6810005a681000566810005e4810, 0x526910005e49100056491000568810, 0x568910005e6910005a691000566910, 0x5a2618005a931000569310005a8910, 0x526618005e461800564618005e2618, 0x568618005e6618005a661800566618, 0x564818005e2818005a2818005a8618, 0x5e68180056681800526818005e4818, 0x5e2918005a2918005a881800568818, 0x56691800526918005e491800564918, 0x5a891800568918005e6918005a6918, 0x5e2520005a2520005a931800569318, 0x5a652000566520005e452000564520, 0x5a2720005a852000568520005e6520, 0x5a67200056672000564720005e2720, 0x5e2920005a2920005a872000568720, 0x56692000526920005e492000564920, 0x569320005a8920005e6920005a6920, 0x564628005e2628005a2628005a9320, 0x5a66280056662800526628005e4628, 0x5a2828005a862800568628005e6628, 0x526828005e482800564828005e2828, 0x568828005e6828005a682800566828, 0x5a2730005a932800569328005a8828, 0x526730005e473000564730005e2730, 0x568730005e6730005a673000566730, 0x569338005a933000569330005a8730, 0x5a934800569348005a9340005a9338, 0xa906201099062010910620108906201, 0x9146201089462010b9062010b106201, 0xa44620109c462010b9462010b146201, 0x99882010bd062010b4862010ac46201, 0xb4882010b9882010b1882010a988201, 0x944a2010bd882010b5482010bd08201, 0xb48a2010ac4a2010a44a20109c4a201, 0x944c2010bd8a2010b54a2010bd0a201, 0xb48c2010ac4c2010a44c20109c4c201, 0xa4a220109ca22010bd8c2010b54c201, 0xbd483010bd083010b4883010bdaa201, 0x99ca301091ca301089ca3010bd88301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0xbd8a3010bd4a3010b54a3010bd0a301, 0xbd4e3010bd0e3010b48e3010ac4e301, 0xbdaa3010a4a230109ca23010bd8e301, 0xaa0c4010a20c40109a0c4010920c401, 0xbd0c4010b48c4010ba0c4010b20c401, 0xbd104010b49040109c904010bd8c401, 0x8a4e5010bdaa4010bd904010bd50401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd8e5010bd4e5010bd0e5010b48e501, 0xa49250109c925010ac5250109c52501, 0xbd525010b5525010bd125010b492501, 0xbdaa5010a4a250109ca25010bd92501, 0xaa5060109a506010925060108a50601, 0x9c50601094506010ba506010b250601, 0xbd906010b5506010b4906010ac50601, 0xb4926010ac5260109c5260109452601, 0xbd926010bd526010b5526010bd12601, 0x8a507010bdaa6010a4a260109ca2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0x9c927010bd507010bd107010b490701, 0xbd927010bd527010bd127010a492701, 0x94528010bdaa7010a4a270109ca2701, 0xa4a280109ca28010b49280109c92801, 0xbdaa9010a4a290109ca29010bdaa801, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7740000062c0000061c00000604, 0x7bc000007ac0000079400000784, 0x80c000007f4000007e4000007cc, 0x89c00000894000008340000082c, 0xac400000abc00000ab400000994, 0xcd400000bb400000aec00000adc, 0xd2c00000d1400000cfc00000cec, 0xd8400000d7c00000d6400000d44, 0xdf400000dec00000de400000dd4, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0c00000ef400000e64, 0xf6400000f4c00000f3400000f2c, 0xfa400000f9c00000f8400000f74]
private def c_1_0 : List Nat := [0x36ad1c359ad0beb721001f6351b8e4763e2730abd0cb4708101a0b0e0985f0560da8896b90800fa56300ed831f001f6351b8e4763f21af57eb4fcaed723a003ec6a32008ccecfa7d, 0xb809ae35c19299e00009939048f0ed7001218ececc2af430101a137ecec007d90c6a371c8ec7e76571e30a7600722bd0cb40204c4cfd66c54c53b001f6351b8e4763f21754083a57, 0x80324933b004b6612e9a802653599ccc007d0e9b5552894caa5b2b962a8007daccfa5b3d963c2572995484007d8d46e391d8fc86761d138c18569b50f2d76c22db5b16e36112def0, 0x3e1ed7487798783e140ba2584994f148ec5e5f37c1c608acec007d784a2532a95cb026329bae976361c8e9121299cd6764c273c9e6a63b0edf4e45816160004788dce9d150399106, 0x994ccd844264dd96c20fce187391ece960003eac1e1289d931855c0fae97636118e5ce9d448a81cc8833260e495800250e67cbe8467643a7c18e883854060684570012878c5a2e36, 0x782c2e774975da6f77195e2f97abdac0007dbaddaef7894caaf32b9b4b2692e984b8007d810f160b0001f67b409fce0007d26331f83c583f0007d784a2532a95cb1612d8fcd5c8d8, 0x81455930798159e88e61ce48d083c419ac693480250360b21e720072360d8c3230f59b300032d94131924d74bb1b08dce2a07b21185497000fa3b22361f8003ec0898fcb4dca8338, 0x3e875552894ca90702584acaf2c96bf194cb971a43eba5d8d8463a73a04540f64230a82a0007650832baa960e63483186895d2ec7269004a0182844b0c007d9420e532a95cb25afc, 0x1f5182789c50f50536111828c001f48a8f014a6548395cb26a6989c0e651f30821c28725b14d8ae1a889ce8c00040588734800fa2a7530898b0b4da88acc96dae5929954ac5400, 0xba4deec32bbdf2f17bbd2c0007d460aa42d25523c793c41ce04f4189c50ce7a710f98e4b224315400554a1066930c4d54007809e79130819d2aaa001f4552122a3c080d7e84d188c, 0x6a3d60d2318f28f3c9c5068545a2230007d5813160003e8a954b018132508f099a622360ba1d54003ec86d3419c3c2532a584ae652c9aac0007d9420e532a95cb26b2db94d2e736, 0x580001a63432a8007d15484daaf2bcf27141a15128b472ca0c988209a3152b922230001c17bd11800908a9186d0eca10657692a974320f8a5cc2a000b0463673aa8007d1548518aa, 0x63c148caa001f5182a909b1f68e62804783e41af45ebc5307a5c0046485f10c36430007d15484daaf2bcf10738a0d0a8945a39651902553997a3e5832d524d17c6118003e92c890c, 0x3d000fa8c750aa42af862aa8f45a250a5c6c47314023c9c004007d550a95e8c87ae45f28418f0c28265b141a5689c51aa7a2331e5c003e8a95eaa9743d722f9420c786165c4e287a, 0x8c3e1a2452b20a78830203438fd5e2d86201001f518ea1548402454132d52c5020081a6c0e3f60b299520e5656963566a7a30ccdc9371eaf5541218a2402007bb80b0aa0044e287a, 0x9a32420d7e8115e611e440f51225cb98a6c43000fa82430f004003ea30552175006d3419c3c2532a95cb26b32b0586c563b2596cd67b403504861e004007d463a855210092c88b0, 0x1500146a40d06d4a2a001f6422a460050d3c41ce28342265118482a284c1b47a4399fb4b0252a92aa3d09952b922004007d8931c96aa001f5182a90a1984451e2bd0c003e8045402, 0x8c14226944baa8b08d280023e6170c4c007e63440a050002011a1e8800002a35206c3490492aa3e984d0f6180051a9034944b8f55400afc4d461046002be0b4300055289e00abe27, 0x2580416a35206c341046a00981773bf8e20887910e53e504f620618a210e4003ea3596581db92280000a8d481a402343718898c506944ba28b01c50200000105a8d481a0839a2217, 0x2800fa0105a8d481b0d0409650391197a7e6312106949ea5c4f3e2c0fc88a10e2f17231044619c1723000020b518423f136885c90fe2400002a35206c9a46553423e3d4c118007d, 0x52432d541990426a468f986592b23dae532a02800fa1b42911f8d136821fc510b8506abe7ab79585a23801993823000fa0105a8d48108612c8c50819c8100587111a30f1d91d54c6, 0x5184148058611906949e89cc73e57912706d04505fc4b0b851a2f87ab78be46001f4022a4343146a40d8423e614291eb52d964ac172995118015b1789838e905800fa014602c0aa3, 0x482487a05001f48c011521a3b3d9f120386c14ab852003e8045486234767b3e02a50c6a35206c201c450a55e6d043f82e147ab78be290028d481a4ba5036a05096090003e8045486, 0x1f40b3c9ecfa71410e3a9844c0e000fb3c9ecf802483620c381d36ae438003e804548651a90362941814765647014007d008a90c2941ca6552b964b546a40d86820054c268c647, 0xe0165b2c95d66532a0e8003829028048cc23695db0af7e1b03a8e9428d481b02800fa1c148048a3c6c3f0546cb4a3946a40d918007d22931a42a001f4031f1d95abe8e51a903629, 0x5f2fa3b940000102a712859268000205a6920007d9f11c00059e91800018e0a4007d8d874000bac070000102d5c160000d300a00008705205acd6946a40da143b1d05804007d, 0x921b0000b24014fa018d46e393d9f4e29d58a7d449a56223449752a1d4e8954a35568f562c95c000b3e8040a828d46e39585489994c128165c4e333974d4e74ea5c2e158c3685e56, 0x2bb915eb4131b1c4e33515c00053e82c03588d46e393d9f47a4122919b5f2fa281d9dc6c360000205059f6b11a8dc727b3e8f482452337960d9052232d8e3d36800c515600347a7e, 0x4fa5cb05b7ca0000054b25410ce0b851bc7e0002cfa0102abe351b8e15cda82ac1ad2a08672b02e723609952bc218e54e6c000152ee00a9c800e2719acda00059f402828d46e3958, 0x8e4f67c822b9b480592b3e5f4442e9d92a9f0d25886a7102b0100687900000b3e8040b1a8dc70ae6d415615e6c4b2c4fc800d274b884130e9827f2010000a95e100727f420000a01, 0xa25188156b8849b4f32c15800054a51c8000059f40205ac46a371c9ecfa3d209148c8045578f9c4e336904ba6a4eaf92e67074544c0f428f800591f49e4925930f8007d00816351b, 0x9f4e09a5d7c87cb2aba39be0430a1d1a884d0002c90013e816351b8e4f67d38a75629f51b554a876ca9d12db54a35baab6fb81010056200000a5651a90345600014fa019ecfa7143, 0x8146a371c9ecf89a2a0f9bd5657093f41915648996c44530f5c86b4b378300b000040a7d8d46e393d9f0aa30e0258bd96a61e95c000551a9034560001416013ed607c278d46e393d, 0x7d16800017c93400054a8f4007d00816351b8e02d2e803538c160000814fa3e200c2351b8e4f67c4d1502df2fa119692cde0d060ff187012c7ecb05800020b3e814ad581f09c8030, 0x21325960e2aaf904003e9148a0083c3cd0798320801190e8a4163d71160d81a369f8383e1388d5873031c20f0634200000500a78fc0002a58da00028053e6c001609a5a3b1600001, 0x70a80d15838981e0837ad9264415000fa4422000e436390000a9740002321d1482c7ae20e0f84e4623960d81a36a009a1f2ca099cac0a8d908572b80002f3420003406411141091, 0x15002321c0e8a48c471f09c16e21e95d00560d1b454ac0334024158b0c20445041cd224d739641ce48a90c4c0f4082c01190e8a4ae80058f5c41c1f09c8c47119343e593939db2ce, 0x2c5443119343ebb1d0e4aead5901876ce408546c168c10c007d1d8ec00054495c000b562e83e4d2d0c0ec73360195ad06b8c42a3e7336cc64300006b83e00014029c180000a83, 0x1510870033816824190d0c6f4380cdc6c4300170d01a21c00ce05a08e44315435a65957b9166451d88468a91a889ec860001546830002c86724108c860002a1d0400028053a72, 0xf13512001d0e578880010c167241a090c73441c4f0095b9f84086002b61e393cadd100005a09067267218b4761021c12ad680d10c003600c1288740302304048001203090621288, 0x15134b45073174ec28723bc86601400002ed21800162a218090c89562e9140856b421eaf189e56e37853fc2e2d6dc1cb263730b400ac5d018d857388789a8a0022176870d1b0ae21, 0x7fb3cc82e7f2f982512880016ba410a0621e121685000361580c0318ba0180e818c400310ac206200058a804ba410b5a03114078d81531abcbae73383a0e2800020df08318005a0b, 0x2194400017610c002d058a974280f934b43028174ece41db04c05121b0c500000baca20005a085a2a010a0aeb35e2b4ac1a0300cba7e26894b2cd0904e30513a3a0180e818a00038, 0x39068d8570f0a000e4589aca20005a1d761f269684676411b03433000b4162a1422074391195d5ab2269c8ac1a0300c766b0f9fa1ab655964a2c13ab3dac3322bf9942c14000cc60, 0x3303c5c8e6419006496a0b8000b5aae0886f6a990007d1e0f0000b39225744d0f2f05a1a3f0a0bc58439585402579bd9a1209c61bc3828800d8570f0b4000b168a1768719944ba4d, 0x39225742d15009588a042bcb2496d8542f0b28800ac1209c2c9200059c912ba268a8041e288b9588a042e05c003902c9a895d0b4347e43879782514178b056150f1503f5f19c1d15, 0x169585c51189bc103f74030cb0304000ac150918c7e00288b8167226a25742d0d21cac2a010a15e3c2c9906203543347e135f408ce31001a8e4b824b706ee8859942ee732000164d, 0x5d8b4107337c348aa7418a80428158499afd2c98962c0210b800e8063f60613328ae30ce5e0d4560037820e60b1500850895d2b05a5b2b0fdd00c32c0c5c00058a80428269c912ba, 0x698800c820f000540287925b60a410542f0b1880054af1e2210ea75b92814a947088140015008626e5c07842ba0f001a6ab669c45a49188001028399bc5c582db4c5c00058b90488, 0x90d1e8bc1a8ac00080f168ec6c1802c54025797440880521e1e0904800a0825622a1e4903881e88e17080007d258b80001788800008058b95e5d2c8783c000f1b0ac310480cfc87, 0x410697430141cd586a2ea6408311904a30de741f01cfe04800500b15008101e2d0c0ec6c049cc082b351756288410c424e80603a0608001b19ae6841882ae818800d850182b19c2b, 0x67bfc84686002400371c3d8400009134b4763602c102341068506a2ea643c0004934b4763602c10235d2086028101a8bad26b05c64707f0f8181200014d20c00134b4763602c1023, 0x7c5410000902016090fae84672198e4ae360a85a301600020660b0487d743a152050a3b0900010331402c544d2d1404676411b0340909079588a3843c0e8e1d91136855a8f12220, 0xf800ce99359a9c81e00020367e0482dce120823c1c0f8081d9c674c9adc21600021d4c207048007d2603800017902c00083b1ddf6090002c10330487d74391195ce4120b39c580e, 0x5282dce120801c0008039f8120b7384820a24783cbe9b428f04a2a458704e16000211e6d4c8f01e000406cfc0905b9c1e120823c2c2e608799c070fab8be6d4c8f00e003f0bc4a87, 0xf95c5a245d86800483ed383e003ed3c3c0002d403a0036200b05e718580008039f834140da95ea170a0002c1a3601c17190e8a500582db880e0004968d85716885740b0001c2c1a, 0x35a281e000401c2c150a0242eea8c040f84330b79c05e0b80010070b055ee840b8391e1d00068361436059e0872b8902c0002a90360004050124d03868366c5285dd410218583a1e, 0x401c281a0d8582a1d079b4bcda6804806060ba3c200d8181800140e81c2c150d03cda5e681d1b446238388b18851f02e000406836f04381c2c150a0902e8f07808785e703915a36, 0x48400c0f098481c0d623f40814890b996543f8d46ca90a000f414151184e2623aa572440a000200607bc0c282578d828000320c200004821ea7b3e4601e00038241200031c80e00, 0xa45cf6150a00020060383c267c0a838a416421fc42365e089d22615181bedd2c054000172858000804818207c0784d84c40693dfb123f810f4365798454461311d52b9220540008, 0xaa0864055d85c741a530ed5c440d804020000cc4020000cbc36003ecb034003ecac2e0002ca80a0002ca42a00030a87a400a0001006078511e0e291fc6c02150f4800f000401e13, 0x1800020804bd40400008080200030401e138b0481b117e810041c7809c7aaf33808000f030400e0109c58240d7e812220b41030060a878080008078400c8f0705a651627051e002, 0x2e0100003030200e46238108a053f8a8382762aa444040002410c42a951960500004060f030201246238a838270a0f5a4b033bf808b7441fc82c46595008003c9e21e040000410ea, 0x5828020c038201e2e298597e6108b82005b38b3802000602002f70400018018c034000a0102c300c00024fc0b000140e0b050000810780140006040040e461e8508e0417111f0d1, 0x30081c0422008000a0641008000101238020000809020300034040b0c8080002068240604]
private def chunks_1 : List Nat := c_1_0
private theorem chk_1 : checkSymLeaf 480904 243616 autsM_0 autsA_0 autsB_1 specs_1 [] 9 9 511 63 306 39 ptags_1 chunks_1 = true := by decide +kernel
private theorem solve_1 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 243616 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_1 hmM_0 hmA_0 hmB_1 chk_1
private def autsB_2 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_2 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_2 : autsB_2.all (isAutWord 7 890528) = true := by decide
private def ptags_2 : List Nat := [0x526710005e471000564710005a2710, 0x564810005e871000568710005a6710, 0x568810005a681000526810005e4810, 0x526910005e491000564910005e8810, 0x5eb210005e891000568910005a6910, 0x564618005e2618005a2618005eb410, 0x568618005a661800526618005e4618, 0x5e2818005a2818005ea618005e8618, 0x5a681800526818005e481800564818, 0x5e2918005a2918005ea818005e8818, 0x5a691800526918005e491800564918, 0x5eb218005ea918005e891800568918, 0x564520005e2520005a2520005eb418, 0x5e85200056852000526520005e4520, 0x52672000564720005e2720005a2720, 0x564920005e2920005a292000568720, 0x5eb220005ea920005e8920005e4920, 0x564628005e2628005a2628005eb420, 0x568628005a662800526628005e4628, 0x564828005e2828005a2828005e8628, 0x568828005a682800526828005e4828, 0x5eb428005eb228005ea828005e8828, 0x5e473000564730005e2730005a2730, 0x5e873000568730005a673000526730, 0x5eb238005eb430005eb230005ea730, 0x5eb248005eb440005eb240005eb438, 0xa9062010a10620108906201005eb448, 0xa146201089462010b9062010b106201, 0xa446201094462010b9462010a946201, 0xa9882010a188201091882010ac46201, 0xb5482010b5082010b9882010b188201, 0xac4a2010a44a2010944a2010bd88201, 0xbd8a2010b54a2010b50a2010bcca201, 0xac4c2010a44c20109c4c2010944c201, 0xace22010a4a220109ca22010bccc201, 0xb5083010bcc83010b4883010a488301, 0xa1ca301091ca3010bd883010b548301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0x944e3010bd8a3010b54a3010b50a301, 0xb48e3010a48e3010ac4e3010a44e301, 0xbd8e3010b54e3010b50e3010bcce301, 0xb5243010ace23010a4a230109ca2301, 0xb20c4010aa0c4010a20c4010920c401, 0xb54c4010b50c4010b48c4010ba0c401, 0xbcd04010b49040109c904010bd8c401, 0xb5244010bd904010b5504010b510401, 0xaa4e5010a24e5010924e50108a4e501, 0xbcce5010b48e5010ba4e5010b24e501, 0x94525010bd8e5010b54e5010b50e501, 0xa49250109c925010ac525010a452501, 0xbd925010b5525010bcd25010b492501, 0xb5245010ace25010a4a250109ca2501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xbd906010b5506010bcd06010ac50601, 0xb4926010ac526010a45260109452601, 0x9ca26010bd926010b5526010bcd2601, 0x92507010b5246010ace26010a4a2601, 0xba507010aa507010a25070109a50701, 0xb4907010a4907010ac5070109450701, 0xbd907010b5507010b5107010bcd0701, 0xbcd27010acd27010b4927010a492701, 0xa4a270109ca27010b5527010b512701, 0xa452801094528010b5247010ace2701, 0xb5528010b5128010bcd28010ac52801, 0xace28010a4a280109ca28010bd92801, 0xace29010a4a290109ca29010b524801, 0x240000000c000000040b524901, 0x54000000440000003c00000034, 0x840000006c000000640000005c, 0xb4000000a40000009c00000094, 0xe4000000cc000000c4000000bc, 0x13c0000012400000114000000f4, 0x17c00000174000001640000014c, 0x1a40000019c0000019400000184, 0x1cc000001c4000001b4000001ac, 0x5640000055400000334000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xac400000abc00000ab400000994, 0xbc400000bb400000aec00000adc, 0xc1400000c0400000bec00000bd4, 0xcfc00000ce400000cdc00000cd4, 0xdec00000de400000dd400000d0c, 0xf0c00000f0400000efc00000ef4, 0xf4400000f3400000f2c00000f1c, 0xf7400000f6400000f5400000f4c, 0xfa400000f9c00000f8400000f7c]
private def c_2_0 : List Nat := [0xb98006031535c8006a935c4006a92dc00123925bc0071b70c2dc00388c550a6b75b8010e404442c17b6d744e2871db80017af0802d326e5b4015e0fcc8006a87c421c00874c8d46a, 0xbb2fae977bc000d43fbb800d4d196502874291c924b2694a29167342cac2b741d0ceea721542a1610bb0017cec27dd4006e3d066e800429ccea880c4ac012995ca4000643868bee6, 0xb98ba512abc5dcf41d739648cc3bc802592e85cc05531bc000e57237dbee17193de10ae472a7804fb7e175f600395e14c744e8c00c9ebc000df6fb85c64e7218a794f737e008c873, 0xbe164f2ac738ad4c74153a1ea0811049aa631fcb2022b001a95ad71f8fc001a0ea2416da6989456ea15800d439be002f45a3d5ec006a1d5e800fb395c94e6fb7dc2e206329d116be, 0xbdaf8568a459ccec2a69089b500bb8fd6e7d05bc40ac37f11876e75818c5600350e47c325ec00012c44b68008909400140c84224010186030210044800df6fb85c6512ab929c04fe, 0x6d000842e46a3400886f838ec007d9cae4a7bc8ad0ae47280834a63a25094813b18cf57a5f0aaeedd15800ec2a07329aa10063a8ec00693d410126a9d801797d9bedf70b89ca512a, 0x92c9a523a19dd4e46820a34630c6f1d434e46d5f8b69524131a04e192cc82003524ef37d240b09ccbbf00166f01cdf4006a6d0212779240b208cb27368008e500e6f2000403804eb, 0x1a973349bcd91a00bbdc92aa737db9a37601106162e211d00cfe3b5f12076003a1eb0a04048590465938ec00bb0a8ec4120800827a3118dca41001aa80d1a1d094ca5bb4b24724, 0x93496df4babd5572cb6b26c9e471fb6800200b8fdac003513864465632c00160f89dacb9001aab73846ace4f5c9348e492559800d53846d856723925824b2c934aa50b30057abeb3, 0x92b466126974a25523001aacf2900412c56682000d4dab158e096786430010cb45a61800355aa2d0f86442180086446271586002c9128a4300164b2c10006a9ad269534b15664f58, 0x395b9f66fb7dc2e37a5f5deba76942ce550cb1cb2d70494c8c54217f9d8015ab4491148b449d4430a858404200ad5b0427507022032400084530110802467398c8c006a91c92d06f, 0xe809137343c905c125f0e8ec00350e8ca7a31075aa8704031de3a00351ea0c073564800011e8e41d945ee54be175e1a9001288cfaf15a225fcbb2c8155e811b22400061e1dd1200, 0xbd9e8fb400ed05ca87100496e3a4504017021d002f872925ecb2445f2b12228995748a00221157044001b8f4179200060314fa240072b71bedf70b8dc94efb4a8acec7aba1894c73, 0xcb99ca4a92801f8febe1da1c72b70e93e94184948b4088d059e2025399c8626b8fcd2c61d002f87639496497b2caf95e42928021d6ea0445ca87a08642420630fe4a00390b97d7a, 0x5f0a18c123442ca4003b1c9f8fe44a548a3a7aba976521d001f8febe43a8111a0b3c405292a7e4c2834318a400188821d1167af9af7a308756eb47307c6c9a5792e4c00152f9ae61, 0x3b1c8741e9205ca42614576715e46b2d343018aa03c005f35ef46410255dc26130002e16b6d74502771948010ea044682cf101492abc188bd28be6b878b8e6729283c00b7008c88b, 0x9a8cc006a1989800723b0784c1e00098a43a4aa68cabe14576715e46b2c4c00180c5503a0043a222614318d069858980140a0882dcbe6b994c0955e21c6031092a1bc1f13c144c00, 0x9aa55783a1787dd8d7829804e876f04a4c000321cfe5f2539a6a00b707a48172909875344a8ccec069b9fe70d61fce4aa9f83cf0a32593002673e3f494006a9da7c006a9b1d8006a, 0x4d50d224b29c0abef56ab88181177a28102f0010024f57a8010e7f2557c01194750c0028631a0d30b448021d1118a252943140bd8c2f003b1ae5c26b968600875ba4d4088d059e20, 0x3aa549631001cd2602258003d2617c902e269a22466766bcdc41389ca7e792528c1caa254a0bc0126875b83d4088c4e833467c5440338bc605e9544bb1af7a32185fce6be2dcfa1f, 0x37d02830e89c562f18bd0bd9c4d1c3950eaa3115418ec55b54862f001246b1e8cc76362f0007adc2f37dc84c953d11c62e526874a67003018004d0ea50a6000c9246231004894c31, 0x13faf8445aa443e4d002a8301c541ac3e270840c9a003f1be81419a0cc62c421800d50f884468134a14da8937a2cea8d3ba3cf6913e18839bec6240c401114420090310009a6833, 0x4849a610f984006abe984006abc934001e031b84c6fa05066833bd0e09a355c5f1481f7a144ab091c0003c06370e04c80179be81419a0cd9e7e218feee5555129cc86709352b35, 0x48ac03061000780c6e131be1d3419b3e8113a0c562f181c391ca4a670d63d198dc7470000f018dc26400be683337d02830e89c562f181c3386b198dc763f2030945ae3f63314d238, 0x2dbb86a001343a231223c515a4faad3a2d560ad2a981e001aa9a15000502a8b0a0003c063709a686f19de8ed371c4e2ef397627e79251a9455249308584ee303002f4a4be164888e, 0x5eb06020b1f0f56c40001a87c3e00100526c200000c14400784c8c38a2070ad279460d07051d10e1c1c0000c144007adf70b889a4e881a8e15a3500124c6e51c0009e5183b61da67, 0x1a864320001828800f09adc8c388d470475693ca30683828aa673a22c46a547900f0d5148b5fee85dc0006b1509648c3c612e0760a0041e0c0a38870307773aa5a4592310106c2, 0xa2003d6fb85c44c8c23c9d5a4f1aa0da05583824cc8b39c2016381ddf0b2b1050017ec25ebc8be6408811a8f8098ec0083389e1aa2964b6c225985309e5001ead47000191196235, 0x7490000060a5b81497401c62288870e256030e01df97a568243c3b000340eef0f000e8870e07000060a200e2260f029112b1c2b49e096c41a0e1852a98460a00188c6e51c0001406, 0xbd1686a5f61100003541815fb7c2cac4be0003050e2e8b70292e3b24995782940529da9ca5b2ca25500331362728801fcfcbd16af8595892400070687a0f097519196106120c1605, 0x4ba01184004a2c0e4932146f45a2a900005f1ab08aa0003050e36e0525c80094581c1aea1d924c8bc1684ccc80a53b93b4b65944a2001d818296e0525d008c2022c06e807924ca55, 0xacdc0a36fa585eaf5565ae5360a00018280a03001016e0525c76402d52a4f59b8946e16fa5d5eaacb5ca6c140035560a200200ec0c14b70292ead1fdeabada59900003b03052dc0a, 0x2498400061d9012ebe291d4d828add76715caf1551acb6197c017c2c9116255005c8745229000ae58673404c35200000c0a2d0ed2e572c11d9c3b0005ee4751d800674a93cd2e247, 0x58ae02ca31e990923d000c86a44220000c401c8ce9534a58fe9815a7081729b1c800ab7a4b2f55a27aed7a64624580c12391c800d4391c8002c1f563c072390001c1af231000c865, 0x28ac6f833accd02c00add76b932be2b088001e89ebb326e3ccce66848f400fa719a0d30d1e800be611d818d839224d066762adea6f389ca7e79251a0f47cfa51859c66834c347200, 0xbd2486b343b4de703e7d0b40e8b01a81ec291380144f9168b40033a54d2974c65d382a15001844e32369640afd138016279bd015fa32005f064339a09c00161e9117227aab8eaf77, 0xbd0d536ad944a8c28c03a2c06097403c5b00964ba0f3033cc6022914802e4b116a951e291c844f87b410dc5a0070bdcba3c3b8e4001b163845a002f9840c3b2023072520b26c4e15, 0x37dbee17193862f8591906000061d9004e75b91bcbf6fb85c64f7a1aa6d5a8c5e8a492c101a2ce60d7504c20ca7092954371b1e11e180db9c3000030ec80273adc8de5fb7dc2e327, 0x27c1c120900018df411025cae586701c0018440e00f0e88cd0677a5689c5203048780600031f90a48148000c873f9304e000c220712b3a80c38077e5e95a090f01c008c1d97cc227, 0x391d6e409000e280069a1bc5233a0de80e3f218c490dd0380030881c00c12ec1f8344e290983e160300061103804ab40711134392e75b903400030c222800788c3a5675b90712e0d, 0x39148f40922de986be14576715e46b2c120019d2aa934a58241ad6a8d401200355481a003554c12000323006091d97c817b309c9fa523a8542c844b014060001a20707a03c444d0e, 0x9800e73107800120a2d1bc8ebe01850e55d59d8e1904b5ca64619108a9a40d0000c28063d100e40937dbdf770bd5c57d28bbcaabb2c59d8e1904b5ca64621153fc1200018500c40, 0x34bac108a0282de205002b86837480902615001bc120a06c02df70b8ca254030a11ce452539697c0665cb5872f2cab01e195739cc61d580d1a03748090262a07801cee01634d8e4a, 0x391494e060c8a856d2112dc0ac35191848e778c2016130e821287445010080083420a00b00024145a3791d7c0dbbc000614390a832d2112dc567d2929c0c595739cc61d580d02ac8, 0x1c2f9cc4a72864b89304800ae586701400030a01812040b9c8ae5823b38080004828b4030a1bc8e725f1494e0f021cd4c1d173504706840200800079bc120a06c00b4475f5dc0614, 0x2e0341e1f0980074a026df06891078016f051f03400044380dbede090280004a050406140343a220539080f43f6b81dbe6834c2c0e000250282030a01a1d11029c840cd6710c7e28, 0x8cc6a3d1c0980008387350282030a01a1d11029c841341984c3a4a5407c2d7c5bab2f45e6004c00f4303f9e4642a3cc2c00020e01340a080c2806874440a72104d066e5050a17d7a, 0x18500d0ea0c466833029c840090384c2c285f5e81a1f07b943a604a01400192e03c1e000243a2207099fc70036fb142416000240614030121d11029ca6833a050627158bc602619, 0x7a98361d4382a00ac57ac0483405939982c813a44ad409354ccb2778f00e000315d7c030a015f672020e1cc6f42b943a603a250948165041d4546aaac1c341bb757100038000940, 0x31c9f61dbd1d1284a40b2820ea2a3541cdd86c00227d06800165c4982c0004018503374390bc1600029bc08065f3b2ea566c82400041c3980a6f018500c57393ed7d725381c325c, 0x171a484746f921740906021550926139a00900355d65b048000a6f018500e7a133ed7d7a038000a6f0200c28380382416e5300344c533701c00041c0240e0b729810ae6029bc0614, 0x62d1aaab3443416345c2386e2c5dba4780a000100614049e870e6029bae4a7530690e071735018d9378956e4e55819a0981b86d5e0b0001c0a6f0200c2806135dce4d1bb105bb0b, 0x200c28093d0e0dc0a0ca140e2a69021b20537b7600225b93956e50e81816b84c8dc1600375d060e45729c360b000140614049bae4a7021e870e6039bc0ca60d0b90e0a6a4004a23, 0x153c06000300c28040281c127a375c810fb4f15c9619152157402010000a030a024dd7253810f4387301cde0605064548572b75a41d8008810b76caac9c0b1a3406e154806c1000, 0x200c0e0200804000501a5806000181810cb018000a043681000040382200040000a66080000a92070000c0805032e40a00014fc0c00014880a00015680800]
private def chunks_2 : List Nat := c_2_0
private theorem chk_2 : checkSymLeaf 480904 890528 autsM_0 autsA_0 autsB_2 specs_2 [] 9 9 511 63 267 44 ptags_2 chunks_2 = true := by decide +kernel
private theorem solve_2 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 890528 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_2 hmM_0 hmA_0 hmB_2 chk_2
private def autsB_3 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,5,6]]
private def specs_3 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_3 : autsB_3.all (isAutWord 7 1043824) = true := by decide
private def ptags_3 : List Nat := [0x5e671000566710005e4710005e2710, 0x5e4810005e2810005ea710005aa710, 0x5aa810005a8810005e681000566810, 0x5e491000524910005e2910005ea810, 0x5e9310005e9210005a921000526910, 0x5e2618005a261800562618005eb310, 0x5e661800526618005e461800524618, 0x5a281800562818005e8618005a8618, 0x5e6818005e481800524818005e2818, 0x5e4918005e2918005a291800562918, 0x5eb118005ab118005e691800526918, 0x5eb318005e9318005e9218005a9218, 0x5e4520005e2520005a252000562520, 0x5a272000562720005e8520005a8520, 0x5a292000562920005e4720005e2720, 0x5ab120005e492000524920005e2920, 0x562628005e9220005a9220005eb120, 0x52662800524628005e2628005a2628, 0x5ea828005e4828005e282800562828, 0x5eb328005e9328005eb128005ab128, 0x524730005e2730005a273000562730, 0x5ab130005e8730005a8730005e4730, 0x5e9330005e9230005a9230005eb130, 0x5e9238005eb138005ab138005eb330, 0x5a9240005eb140005ab140005eb338, 0x5ab148005eb340005e9340005e9240, 0x5e9348005e9248005a9248005eb148, 0xa9062010910620108906201005eb348, 0xb94620109146201089462010b906201, 0xac862010a44620109c4620109446201, 0xa988201089882010bd862010ad06201, 0xbd882010ad082010b9882010b188201, 0xac8a2010a44a20109c4a2010944a201, 0xac8c2010a44c20109c4c2010944c201, 0xac8830109ca22010bd8c2010ad0c201, 0xa9ca3010a1ca3010bd883010ad08301, 0x944e3010ac8a3010b9ca3010b1ca301, 0xad0e3010b4ce3010ac8e3010a44e301, 0xaa0c4010a20c40109ca23010bd8e301, 0xac904010bd8c4010ba0c4010b20c401, 0xb24e5010aa4e50108a4e5010bd90401, 0xac925010a4525010bd8e5010ba4e501, 0x9a5060108a5060109ca25010bd92501, 0xa450601094506010ba506010aa50601, 0x9c52601094526010bd906010ac90601, 0xbd926010ad126010ac926010a452601, 0xba507010aa5070108a5070109ca2601, 0xad127010bd907010b4d07010ac90701, 0x9c528010945280109ca27010bd92701, 0xbd928010ad128010ac928010a452801, 0xc0000000409ca290109ca2801, 0x5c000000440000003400000024, 0x11400000094000000840000006c, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1cc000001b4000001a40000019c, 0x5640000055400000224000001d4, 0x59c00000594000005740000056c, 0x5d4000005bc000005ac000005a4, 0x89400000774000005e4000005dc, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xab400000a5400000a4400000a2c, 0xbb400000aec00000adc00000ac4, 0xbec00000bd400000bcc00000bc4, 0xcd400000c2c00000c1c00000c04, 0xcfc00000cf400000cec00000ce4, 0xd4400000d2c00000d1400000d0c, 0xdd400000d8400000d7c00000d64, 0xe0c00000df400000dec00000de4, 0xe6400000e5c00000e3c00000e24, 0xefc00000ef400000e7c00000e74]
private def c_3_0 : List Nat := [0x324b0011c93ca1572939355acd76c369bee06e2e882e195329866c11b14a464958017e521c274a4001f8a1189a184a800331ca95c200709d5b8006cb71b4da0045227140032cdd29, 0x46c112c004724f2855ca4e4d56b35db0da6fb81b82e3baea21128a45a2f188cc6a572c5e29446468d9f91614958023927942ae52726ab59aed86d37dc0dc5d0a194c33608d8a52, 0x5d44225148b45e31198d14c727e4f4b116040a028eec4648885ac5470a47097110023927942ae52726ab59aed86d37dc0dc5d44225148b45e31198d0b8ef2b298e4fc9e96051172b, 0x2dae800834391d56008e4a64eab5d4425112394522d178c466352b1124a5c331100252923893a5b2c458282ac94212e5c00230cd3d2d004ae3927942ae52726ab59aed86d37dc0dc, 0x3192c68a04d80239298ec7998cd67391cce7753addb27943c1e4f47abd9eeba40a1516ab0a1c4fc212d8696a6f08b28d66a1f2f1909b2f954c4645e8f8011c923e1dcab0983cfcb5, 0x7239dcc81004724f288ec7a52cc66b39e0e467bc9ccd07a39da2f575349eceb7bbb47c3940c91f0ee5583d6aa7238f8011c9490502854dae87eca362d54e4740801a66f5d00178a5, 0x2306124ba00128429267800be534f18c42ba18901208e15ae8009c380597400920fd36105397ca6024f18c10bd558014abc2529c00713f06136001c90466e1490fc5828460fc0129, 0x494a9952492accd86d3ac996a2e2a23d80472f2a14c4d1f802392993c763d281f3a102ab45a6c723f19b859eca491b458ba311257e902f0f800ad5d94574004d855749b002e99e9e, 0x3186648100429cbe025e83c007542a2c28774386432008e11cb8b54384517240783c011c239710eb50a044e2ca0e03d34850d044011c5a2e50c5b5aa1c224700470e529198e482e1, 0x4f1f8cf2c62324ea8b3288c2804629dc522d4725c708f00150a69e3f034a8005e2941a463f150011c94c48e4d56b441aede6c3681edb6e8fc00de8e4a4e4d56b35db0da1f83d3c7e, 0x8a8dcbe5e07c4c6692534a88a3261a74c89b0019d88c9361958a84000fa3872948fe291507c4dc25447af14a6723139927e0412d0854000fa3872948fe291507c4e2d178c4663453, 0x33b1516bf8d99006008e4a47c721fc522a3789944f85f079b18a9b019c5240d2327806001f470e5291fc522a0f363146f13289f0bc2a4d1d8500901b0d7c640180239291f1c87f14, 0x8a83e266d3630146c5221349c645ba98ac384e80c011c1f1ca523f8a456265f288dcf80370af14a0d231f806008e4a47c721fc522a3789944f85f2f03e2d178c466340365310d609, 0x8e0f8e5291fc522a031ca3c06008e4a47c721fc4e291507951092d8b45e31198d00d24c38d8a0ea0300472523e1fc4ce5148a83ca8842900cc8ca629ac06002a00c7d1c394a47f14, 0x8d8a116a50a118fc0900012383e394a47f148ac4c06ba11af0da2865024003e8e1ca523f8a4541f138b45e31198d14c727e4f4b0ea8b0501028c4649dcca2316b151c291c25c0800, 0x511ca3f2190010011c948f8e4d56b0fdaf1489b622ada07b7dc0035d011b80919b85246d1432806008e0fa523f899c9aad66bb61b5148a83dbee06e0122d178c466352e17024eec3, 0x114a5e64a19bc93c7123864b8134382800228e4a5d00a254b414008e289020a00089bd1c9481006d56b35db0da6db7412008e00e47291148a3b1e8fc8640030047007239488a451d, 0x94811aad66bb61b419098a400090500c5c2f4d03c00226f472520401b55acd76c36814740c84d0e0f49008be394f18c10bd0500044de8e4a408036ab59aed86d11cb80f0047014f0, 0x6380c00038e4a4080908b84144195328549a36888c6c6118f800291137a39290200daad66bb61b47e088f8ec110002414226f472520401b55acd76c3688e1c1f0023803079dc44de, 0xc271f26e1d82c00ad04ae8b2f9024a41400779ec085d0d2e4120001a795c3d0200239291137808036ab59aed86d024140f3b8a4224170ca994b3151b4d89a5a8f8345a59228c40b, 0x2024b2090002c12582cac816000182c1e2714350dcb6020681600058b978ae640696c6a5b95cb8c05c97c309507800066834b20160001828d2bc5702dde7b048ed380a0000cb253, 0x5ac4b211002bd72632eac416003199d920a000281662844a4081a04af01eaf5c990b8b0048025218299c9aad66cb5db00f0000c120a0598a112902068d2285b024000a0598a1129, 0x5c270b0290000c452931884e4d56b129aed86cae8d0a95c11434000182c12229488c5cbb5e8ecc0a04c0e84a303f1dcec140780012230d02c300f7102c00d48408444000488c141a, 0x114a45c1a783c4e4773b0cc287e058004421539c81e000488c14221702c1e1a1f02c01292f985cac2721819c95663347c000488a52230d324ce6614ab58cc72c1a9701a0000cd03b, 0x8abec22000588a520939268ea30179dc267e208cdc28c52a50740f0000c45290489c7a9a3a8905e2a3bab0261c3f02c000905824000311828220b348a18c0b00024460b07b2448a5, 0x2102c004146234860f0002c441810bc5e00b0000c1622948241e21163c613107842e230c8a0461f0e86a05d2eb76068387e208e518a51a3b8e60b000281a083c07000295d06800fa, 0x66af030ef78339e2e4728e4be963015530b942878ba0243849003c2032138620480012d437268ea30179dc1e1309200808c469081e000488a520b4d1d4602f3b83c261240101188d, 0xa82d240f0c4b50682278600009019c4389c0c164b03c4f860001c0427024592c2e03000019a420c6090019c8707a081e006721906480780004064b02c00030482c1ecb6609c5804, 0xc127165b319a181d9011c0c0e2ed5a377d3ed9c172ca7c18000480d1c7109b2c08a110426210a8885cb3143eab4220c29a25785b080300003348416c1000024e21365b319a70, 0x8000060965b319a71060ad1c400804c2e1507859381f06c4009118a044a6384c83000036590078cc669f0fe166739106e51a8e148170022cde150a108fe1000024e20c459e02a0c, 0x6104168b3785428433f82c00096583082cc6684c16703e1fc2cce7220dca361ca4816000484c18cb663342a0f0802d243341a089e0b0000d96411e859381f06c4008bc8894e2811, 0x25a80160001825960c1e904167419b91ca395e0400a8c1a2a926500280006093a094567a4c81576a326014000304b2c180b3a0cdc8e51c904e07c128ac2c9978179e2bb0f84000cb, 0x66335240b7d045f714674b59f118802c00094932d98cd059c42a8b0983c192d4120c9e0b0000c1a085d04876294e16418000480d24cb1e90466bc05a40bcc14c8981600261415434, 0x18925380600025960d023319a39299c42a8b0784c1e0004b2d98cd068e4e2154584c180f06800120365b319afa823ee0ace7e419fb077f129fe7480056028b8100a060d0002406cb, 0x7800128e068001203658184a2b0583d24991c1791ca35d8f498bc03000062565b319afa823ee0ace8305a0ead0f82c000304b2d98cd05834080f7d411f7056711a0c593a41c0c90, 0xc0c06000f44e0e3881800cb02818220b028001616058000ccb0b8ac1e7c0b3c1e21f5d978be180b00012990c00006250b800e041078405a7909851161100024e21000100820d, 0x18001c10068400006038e06491080000c07073841c00018f41c000301c200b1982c00093a02c0001029c80e0000814dc0600005a8050032c0ae37cc200c017084002000081d7801, 0x3819ae17000040a176b05c000102b542e00058382c092f94c049e040297a160002524090001c160696918100a090682c00058140275458b428770a0000c07018e064a408800063c, 0x804428130b1dd0e1d0c27c1c000616c2a162ca2030002d97172150002c0a170a86116d90603000070302c18049694c120c000040a150c9d90c133ba1c36180005c0e066c05c0017, 0x180c00080204416120500010040501000040882c1008000400c040200028100a840001300814ee050004c0a104385000110584c26000802c02050c844000e0bb642000058040a0e, 0x1004010680400030110c040001808840400008260c3f8080002040114003000040c0f0100028050083814100882c0c07168752803010cc1201000193eb8]
private def chunks_3 : List Nat := c_3_0
private theorem chk_3 : checkSymLeaf 480904 1043824 autsM_0 autsA_0 autsB_3 specs_3 [] 9 9 511 63 201 47 ptags_3 chunks_3 = true := by decide +kernel
private theorem solve_3 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 1043824 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_3 hmM_0 hmA_0 hmB_3 chk_3
private def autsB_4 : List (List Nat) := [[0,1,2,3,4,5,6]]
private def specs_4 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1)]
private theorem hmB_4 : autsB_4.all (isAutWord 7 520096) = true := by decide
private def ptags_4 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e2810005a87100056871000566710, 0x566810005e4810005a481000564810, 0x5e8810005a881000568810005e6810, 0x5e4910005a491000564910005e2910, 0x5ab210005e89100056891000526910, 0x5e2618005a2618005e931000569310, 0x526618005e4618005a461800564618, 0x5e2818005a2818005a861800568618, 0x5a8818005e4818005a481800564818, 0x5a491800564918005e2918005a2918, 0x5ab218005a891800526918005e4918, 0x5a2520005ab418005e931800569318, 0x5e4520005a452000564520005e2520, 0x5a472000564720005e2720005a2720, 0x5a4920005e2920005a2920005e4720, 0x5a2628005a8920005e6920005e4920, 0x5e4628005a462800564628005e2628, 0x5a2828005a86280056862800566628, 0x526828005e4828005a4828005e2828, 0x5e932800569328005ab228005e8828, 0x5e4730005a4730005e2730005a2730, 0x569330005ab230005a873000568730, 0x569338005ab238005ab430005e9330, 0x5e934000569340005ab240005ab438, 0x8906201005e934800569348005ab248, 0x89462010b9062010b10620109106201, 0x9c46201094462010b9462010b146201, 0x91882010bd862010ac462010a446201, 0xbd882010bd482010b9882010b188201, 0xac4a2010a44a20109c4a2010944a201, 0x944c2010bd8a2010bd4a2010b4ca201, 0xbd4c2010ac4c2010a44c20109c4c201, 0xa4883010a4a220109ca22010bd8c201, 0xa9ca3010a1ca301091ca3010bd88301, 0xbd8a3010bd4a3010b9ca3010b1ca301, 0xbd8e3010bd4e3010ac4e3010944e301, 0x9a0c4010920c4010a4a230109ca2301, 0xbd504010bd8c4010ba0c4010b20c401, 0xa24e5010924e50108a4e5010bd90401, 0xac525010b4ce5010ba4e5010b24e501, 0xa4a250109ca25010bd925010bd52501, 0xaa506010a2506010925060108a50601, 0xb4d06010ac506010ba506010b250601, 0xac526010a45260109c5260109452601, 0xa4a260109ca26010bd926010bd52601, 0xb2507010aa507010a25070109250701, 0xbd907010bd507010a4907010ba50701, 0xa4a270109ca27010bd927010a452701, 0xa49280109c928010ac5280109452801, 0x9ca29010a4a280109ca28010bd52801, 0x240000000c000000040a4a2901, 0x54000000440000003c00000034, 0x94000000840000006c0000005c, 0xcc000000c4000000bc000000a4, 0x12400000114000000f4000000e4, 0x174000001640000014c0000013c, 0x1ac000001a4000001940000017c, 0x55400000334000001d4000001c4, 0x594000005740000056c00000564, 0x5d4000005bc000005a40000059c, 0x61c00000604000005ec000005e4, 0x89c00000894000007740000062c, 0xab400000994000008b4000008a4, 0xbb400000aec00000adc00000ac4, 0xc0400000bec00000bd400000bc4, 0xcec00000cd400000c2c00000c1c, 0xd4400000d2c00000d1400000cfc, 0xd9400000d8400000d7c00000d64, 0xde400000dd400000db400000da4, 0xe2400000e0c00000df400000dec, 0xe6400000e5c00000e4c00000e3c, 0xef400000ee400000e7c00000e6c, 0xf2c00000f1c00000f0400000efc, 0xf7c00000f6400000f4c00000f34, 0xfd400000fcc00000fac00000f9c]
private def c_4_0 : List Nat := [0x568010c870d0680024150715c1b0006c46295684400017002000df763e9ff0408bad9c0800af40200340e86aa275800d1177d37c223f67044006b3b0719c0008c8c2200673acd068, 0x7a3d5ecf77c3e5544f1e30128231e000063c2a9d47800009a1daf077bbc004526a69be006fb387afa510e14ea82a0f400681e8d544fa0000434045e8915a031e154eadf003092829, 0xa1cf2070793d7c3d001a0021b088f07a733733874354a00cbe86439e4d27449864901d420f000ec3c9e40001340680894018e4aa751e800d0011e8fc54ce0d010288e6fbbde4f3, 0x4d06816ca659907800009a0221b1e0f51a941d1599c894d06816341f2e5de14792d9e6f47a91c6e971b800d0392a9d512991d0fdd68e5ebbde4f37a0f414f55c8e026975b1207a00, 0x512f49e0f00004d0734321c34790cb38f83f293091a2939801ea7339800d0731fa897a4f6532cc873003387abd4d30054144a238524850aa89c730002d94cb320f40068008e8acce, 0x680002512a320f46706b1c1a00242dd705d1e0014ea82a0dc00013442a123782c1a0f0877bc9e6f41e1cc72553aa641e03052e594cb322f47e146703c00013421c347907b39963f, 0x2d918ea7c0c03400013403df6fc67b41a20d512f46e24278f15a394d8402e5b2f2e01a0000a0d6a120b80172aa2b840006867b41a22a471ac28371e268160d06800020d3d85c20c8, 0x4191870005bae0ba37000dc7824001d9340405ae428170816cbcb808000d09b5b0f82000340041efb7e33da0d169b55acd7068fd44bd1b8909e3c1c2b52ed86c8e5b4dc6eb797217, 0x5c82c9c894e88c4600340e47ca15e1389c003403d9ed06883474101b8e03058120a49e755c8e47ca15e13852003404830a53a9487ca62780002682d91d06a60c0f8526a14800027c, 0x4321cf2800c8e01a00340059ed007b441a3a080906e5811a7d14a7540a8a614529f0240d0033852765bae0ba2a001acec1f1480002680783474101b9619ed068891f6fc148a8dc14, 0x118a8d86b3b0dcac45510b5544e13a74f00a1b000026c4321c346f0c9c84876149dc8a743f0d8540000a190e194020c3a2400004d00d360fdd62300004d80f001a002cf6803da20d, 0x1008000010688c546c1b0e92eaa1f944b0b75c0dcb8170b800b0df228f534580015d44562c0014cb62215c0014208b4d6510004c802c350fc000d118a8164e4e8284c6a1d000020d, 0x412ac1c36001a0022306a552c32358a9d41736381c2e271b95cc361ea68905647080006800834462a36381c2e27185d2a96750c8d62072b986c3d4d1588a8e0b801d2e81b0016eb8, 0x47a38a446021b572140913d4cac110bd04ab07038000110034462a4aa5862720c0c8d6174d0f11e8e29118086d1b2e49c093aa7558221420956160b000021836850244f53324442f, 0xb060e4300ea0c401f2a9111a0e00225361f0f800d0341ca344000009a02e0d360588e343a85800680705cda1e3a8e47ca10b00002170688c546c4aa586232391ac30200b0f4164d, 0x550993a2735868162600004341a000a864a11b000d03e19000d039150003c171005c00012d8a43c1a3523430554185c000137a552c8a188c8e46b01011261600004460d360a82e0e, 0x45860446a11000b6290f0e8346a0c07800681a05c000d118382c0f0b8d84c551cadd70372e1d934101d0f0164d4baa94451080015e096532cc63c00005063a000050039002851a2c, 0xf0a43e1a18060441e00004e422000dcac45472885aaa4f8284e623a2fd383b0f0001a23070581e102205c3c395bae06e222e1d9343a1e02c9897552f07e10000e56eb82e168963a, 0x488c0486d0c01c7429168840e0000a085a00009c452003438c4e00343884c0000b8446002f985881f00006001e00005da10001a1dc0e000341e23070403c171b0340016079d53699, 0x12405a23081844369019b7c6400340d466003440860003434048003433c3e000f8382008118984ee44901c426d018b4480700004de2d000c06696108003e920704010231309dc8c4, 0x4b0c460000683820110408c4c277206c3c2d1c8643a2d00088741d0e80002870f00002860d800640d070403c1f12405a23081844368919a40884c4c844000d070403c17192840e1f, 0x6302d000063e120003424cc66998220000bec200006ac472b75c048b8b4070001a32088b41c1835085240261b10c00d000341c1008820462613b90443a180756eb82e0380095, 0x33848640f0385c326d198d0fa211712518a503151162e00004e0340000502330003c5217368bd422a0381c002d18c646432001a24b1a8ec6e3832000346231000064831000345a2d, 0x5d8a818a14c0b02ceb21018000d170601c115a16cea0f0385c326d199f44249460080cc415284862c17901100200035483453aa0a634002d148461a0001a1807045685b3ab319b20, 0x80a3853aa0a60500004f80500008361e0c808000d072a4201808ad0b675170d1fc177e9b404215997164330c8a40c8c2c81582a05d0a850a35814004002e0842e4625280b292, 0x2083c00019683800689583000010381c01200381c008643c7998cd0a81c006893818000d02a79de05000081af10280004050100074055bae0b8050003404a908015fcfd110746005, 0x301e532a064b01c0f6737c34140800e5ca2914c0ad2f4d02c08003401028ce1a9b838150184d42bc2600c007f429102a0075b3808a25e9340800904842000168340a320901e32eb, 0x13b91cae67382e180c8703a20018903c1e000683d98cd629984ac6078001a2b8ab184a0f07802291307800031100800d10f07000d10d06000030b058005a31068140519928ca4c12, 0xe054307e421181e00028081e744b84c102311098422772080d40a4c954888d050001a311680a33250f891a4d46b35c6412039d1b0d96d00db68a09800040506c580808118884c30, 0x68080a1f124664a326949824d40301dacd701811b069018000a0f0180c002d1883404320901e4b190800d152201802500f0a0549a455703c00a22b15ccaa55a9182a00343386a6e, 0x7339c170c064381d1000c4a26c60480400070304414000306c3c19038001403030180022030180005010341023180984ee472b99ce066309594cb31818000d15b319a66030005a31, 0x403028042601000040603000040802000200201000180e0a0681404231309dc8e5]
private def chunks_4 : List Nat := c_4_0
private theorem chk_4 : checkSymLeaf 480904 520096 autsM_0 autsA_0 autsB_4 specs_4 [] 9 9 511 63 191 37 ptags_4 chunks_4 = true := by decide +kernel
private theorem solve_4 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 520096 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_4 hmM_0 hmA_0 hmB_4 chk_4
private def autsB_5 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_5 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_5 : autsB_5.all (isAutWord 7 514720) = true := by decide
private def ptags_5 : List Nat := [0x5e4710005a471000564710005e2710, 0x5e871000568710005e6710005a6710, 0x564910005e8810005e6810005e4810, 0x5a691000526910005e4910005a4910, 0x5ab210005e891000568910005e6910, 0x5a461800564618005e2618005e9310, 0x568618005e6618005a6618005e4618, 0x5e2918005e4818005e2818005e8618, 0x5e6918005a6918005e491800564918, 0x5e9318005ab218005e891800568918, 0x5e6520005a6520005e4520005e2520, 0x5a4720005e2720005e852000568520, 0x5e8720005e6720005a6720005e4720, 0x5e8920005e6920005e4920005e2920, 0x5a462800564628005e2628005e9320, 0x568628005e6628005a6628005e4628, 0x564828005e2828005aa628005e8628, 0x5e8828005e6828005e4828005a4828, 0x564730005e2730005e9328005ab228, 0x5e6730005a6730005e4730005a4730, 0x5e9330005ab230005e873000568730, 0x5e9348005ab248005e9338005ab238, 0x89462010b9062010910620108906201, 0xb9462010b1462010a94620109146201, 0x89882010b4462010ac4620109c46201, 0xb9882010a1882010998820109188201, 0xa44a20109c4a2010944a2010bd88201, 0xbd4a2010a48a2010b44a2010ac4a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0xb5222010ace22010a4a220109ca2201, 0xb9ca301091ca3010a48830109c88301, 0x9ca23010bd4e3010a48e30109c8e301, 0x920c4010b5223010ace23010a4a2301, 0x9c904010a48c40109c8c4010ba0c401, 0x8a4e5010bd904010bd504010a490401, 0xac525010a45250109c525010ba4e501, 0x9ca25010bd925010bd525010b452501, 0x8a506010b5225010ace25010a4a2501, 0xa49060109c906010ba5060109250601, 0xac526010a45260109c5260109452601, 0xbd526010a49260109c926010b452601, 0xace26010a4a260109ca26010bd92601, 0x9c907010ba50701092507010b522601, 0xbd527010ac527010a4527010a490701, 0xace27010a4a270109ca27010bd92701, 0x9ca29010a49280109c928010b522701, 0x40b5229010ace29010a4a2901, 0x4400000034000000240000000c, 0x94000000840000006c0000005c, 0x114000000c4000000bc000000a4, 0x1640000014c0000013c00000124, 0x564000005540000033400000174, 0x59c00000594000005740000056c, 0x5e4000005dc000005bc000005ac, 0x69c000006840000067c00000674, 0x89400000774000006c4000006bc, 0x8c4000008b4000008a40000089c, 0x9140000090c000008ec000008dc, 0xde400000dd400000bb400000994, 0xe1c00000e0c00000df400000dec, 0xf1c00000f0400000efc00000ef4, 0xf5400000f4400000f3c00000f2c, 0xf5c]
private def c_5_0 : List Nat := [0xe6af20d3e7cc0098994ad300848528d2005b6819ab00aaab54aa00013a165ccc00d3e3ee01ccd243893a0100d2d329d200efcc809120cc00ede3d2012f4b6801, 0xac7353171576626f14540001ad74531815756379147f0001195d7f848583ac755414ad631a5d004c5383ad1c830019d21900c1c2e300015bcce4aa3dabd2e51e, 0x7c6c14416d672d3f4648a02b005daf8e0e449d3f0001cc5d54aa3ad36b3f4a669b2b459d9f0e47af2b0045468f450001797a155d00013dd33a64c3e35d7f5441, 0x462e9b499a2c478c2c002d29d3462a2e488d2e0001c0592d00012b2d3dd3293a642b00012baae23add5cd3dec02adf88e046e1af352d0001cc54aa3ad35d2b15, 0x4100fb3d161e899e290e411470773b3d0078713c41003d292f803d005b0e413d4b913d0089434157a8963b4100a9973c4100f2f6f33f00bcbd582e002d29d32a, 0xe005d0e09130bbb13002d0129d45cd3d5d6e32ad72caf35f0f52ed89c3fc4c5f7c6f8c7fac8c9fc5aca3dcb2900f4fdf6c1c23dc341766e3c3d000d14a57553, 0x68890e5d09150b7b0cb40207b11300012b2968890e5d09ae117c150b7bbb0212b41100012b29685d8909ae0e14037bb50a10ba1100015d090e137c147b0a11ba, 0x1191802e200e3589191d26a713002d1191800e13d21f229d2eab350e00011191801e20f6f51300012b2968895d090e11137c140d7bb50a0305b0110001112b29, 0x9357a49440190011918013d2202e36157e28267dbf3757be150011918013d2202e363839bf7d5724be15002d0e119180222e35208919138727861b24a613002d, 0xf1d1cdced0cf1100110e0e002d0180910e13d220f0f52ef1f6f7f8158916f91958be92a257a5953e0e002d01118013d29120f0f1f5f6f7f80e158916f92ebfa3, 0xdae9dbeaeb133c72ec1100016adc1300012dd4d7d611000e2d112f4b0a0b008968090a000e010b5d097b040a06b00900010e5d0914047c080bb10b00012df090, 0x11e3c3946e420c00016323611100010d10790d002d9ca511c3e30ca4be5358aa9e439796420c000113620c127a0c0021258513002d01a59ce45c901195e6d9e8, 0xb0c0b000e2d0cbfbda357a4be0d53aa0a2fb3b2510c00010cbca10d5375a40f0c0001127c7a140f000176a50d0d0001107b79140d00012d0c57a4be0d7c760f, 0xe022f565234b64e318b05002d0b0e01352f9e09055634b8b6310c7707027a0200514c8b0c002d0b0e359e092fb9b73155b83303784d4f8a0500010305790300, 0xcf046016cdce03000e5d040400b9b755b80303000e02030730695d040300050e0203504e658a0432690700020a05002d0e2f0205b9b74e3155b850338a02002d, 0x3c3ec3980a00050e030152087408000207040e0503ab5b811b28ac825352ad090004050e4e07000305aa040003050e4b03000e2d0501d5d40356b64eaad13ad0, 0x3010407095d080a76ad14750b171c820800012d0403095d0a761475ad625ee33b40c3990b0001030407095d5375ac140a181a810a00012d040353ac635fe3, 0x60102051d01000203ad020002045302000903ac020001025b0100060807820600080e560800010204ab060001080e06010009010373010008050e5009]
private def chunks_5 : List Nat := c_5_0
private theorem chk_5 : checkSymLeaf 480904 514720 autsM_0 autsA_0 autsB_5 specs_5 [] 8 8 255 63 104 34 ptags_5 chunks_5 = true := by decide +kernel
private theorem solve_5 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 514720 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_5 hmM_0 hmA_0 hmB_5 chk_5

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
