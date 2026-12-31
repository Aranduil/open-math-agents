import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 636576) = true := by decide
private def ptags_0 : List Nat := [0x7a14b0007614b0007914b0007904b, 0x7c0630006d0630006b0630007324b, 0xc01728b0c00f28b0006d1630003d163, 0x51871000516710005d47101400f28b, 0x5de7100051e710005da710004da710, 0x5e471000564710005e271000520710, 0x5a871000568710005a671000526710, 0x5d6810005d4810004d4810005ea710, 0x5dc810004dc810005da810005d8810, 0x564810005e2810004e0810005de810, 0x568810005a681000526810005e4810, 0x4d6910005d4910005ea810005a8810, 0x51c910005d89100051891000516910, 0x5e291000520910004e09100051e910, 0x5a691000526910005e491000564910, 0x4daa10005ea910005a891000568910, 0x4dcb1000526a10004dea10005daa10, 0x4dec1000526b10004e0b100051cb10, 0x526d100051cd1000526c100051ec10, 0x5eb2100052701000526f1000526e10, 0x4586180045661800454618005a9310, 0x45c6180049a6180045a61800498618, 0x5a2618004606180045e6180055c618, 0x526618005e461800564618005e2618, 0x5ea618005a861800568618005a6618, 0x498818004d681800496818004d4818, 0x4dc8180049c818004da818004d8818, 0x5e2818005a2818004de8180049e818, 0x5a681800526818005e481800564818, 0x454918005ea818005a881800568818, 0x4d8918004589180045691800554918, 0x45c918004da9180049a9180045a918, 0x5e2918005a2918004609180045e918, 0x5a691800526918005e491800564918, 0x4daa18005ea918005a891800568918, 0x568a1800526a1800564a180045ea18, 0x460b180051cb180049cb180045cb18, 0x568b1800526b1800564b18004a0b18, 0x560c1800460c18004dec180045ec18, 0x49cd1800568c1800526c1800564c18, 0x564d18004e0d1800460d18004dcd18, 0x4dee180045ee1800568d1800526d18, 0x564f1800568e1800526e1800564e18, 0x5270180056501800568f1800526f18, 0x354520005a9318005eb21800569018, 0x556520004965200055452000494520, 0x55a5200049a5200049852000596520, 0x4a05200059e5200055c5200049c520, 0x564520005e2520005a252000560520, 0x568520005a652000526520005e4520, 0x45672000454720005ea520005a8520, 0x45e7200045c7200045a72000458720, 0x564720005e2720005a272000460720, 0x4549200056872000526720005e4720, 0x498920004589200045692000514920, 0x45a9200055892000518920004d8920, 0x4609200055e9200045e9200045c920, 0x5e2920005a292000520920004e0920, 0x568920005a6920005e492000564920, 0x5a2a20004dea20004daa200045aa20, 0x5a8b20005a2b200045cb20005a6a20, 0x5a2c20004a0c2000460c200045ec20, 0x460d200045cd20005a8c20005a6c20, 0x5a2e200059ee20005a8d20005a2d20, 0x5a8f20005a6f20005a2f20005a6e20, 0x5a9320005eb220005a7020005a3020, 0x556628004966280055462800494628, 0x49a628005986280055862800498628, 0x5a26280059e6280055c6280049c628, 0x526628005e462800564628005e2628, 0x5ea628005a862800568628005a6628, 0x596828004968280059482800494828, 0x5a28280049c8280059882800498828, 0x5a6828005e482800564828005e2828, 0x55aa28005ea828005a882800568828, 0x49cb2800564a280055ea280049ea28, 0x49ec2800564b28004a0b280055cb28, 0x564d280055cd280049cd2800564c28, 0x56502800564f2800564e280049ee28, 0x51473000454730005a9328005eb228, 0x4d8730004587300055673000456730, 0x45c7300049a7300055873000518730, 0x5a2730004a0730004607300045e730, 0x526730005e473000564730005e2730, 0x5ea730005a873000568730005a6730, 0x51ea30004dea300055aa300045aa30, 0x5a2b300045cb30005a6a30005a2a30, 0x5a6c30005a2c300045ec30005a6b30, 0x5a6e30005a2e30005a2d30005a8c30, 0x5eb230005a7030005a3030005a2f30, 0x5eaa38005e2a380051ea38005a9330, 0x45ec38005e2b3800460b380045cb38, 0x5e2c38004a0c38004dec380049ec38, 0x55cd38005eac3800568c38005e4c38, 0x5e2e38005e4d38005e2d3800460d38, 0x5eb238005e5038005e3038005e2f38, 0x5a2a40004dea40005daa40005a9338, 0x5a0b400049cb40005a6a40005e4a40, 0x59ec400049ec40005a6b40005e4b40, 0x5e4d40005a6c40005e4c40004a0c40, 0x5a6e40005e4e400059ee40005a6d40, 0x5a7040005e5040005a6f40005e4f40, 0x5e4a48005e2a48005a9340005eb240, 0x5e2c480045ec48005e2b48005eaa48, 0x5e2d48004e0d48005eac48005e4c48, 0x5e2f48005e4e48005e2e48005e4d48, 0x5eb248005e5048005e3048005e4f48, 0x564d50005e2d50005a2d50005a9348, 0x568d50005a6d5000526d50005e4d50, 0x5e2f50005a2f50005ead50005a8d50, 0x5a6f5000526f50005e4f5000564f50, 0x5eb250005eaf50005a8f5000568f50, 0x564e58005e2e58005a2e58005a9350, 0x568e58005a6e5800526e58005e4e58, 0x5e3058005a3058005eae58005a8e58, 0x5a705800527058005e505800565058, 0x5eb258005eb058005a905800569058, 0x564f60005e2f60005a2f60005a9358, 0x568f60005a6f6000526f60005e4f60, 0x5e3060005a3060005eaf60005a8f60, 0x5a706000527060005e506000565060, 0x5eb260005eb060005a906000569060, 0x564e68005e2e68005a2e68005a9360, 0x568e68005a6e6800526e68005e4e68, 0x5e3068005a3068005eae68005a8e68, 0x5a706800527068005e506800565068, 0x5eb268005eb068005a906800569068, 0x564f70005e2f70005a2f70005a9368, 0x568f70005a6f7000526f70005e4f70, 0x5a9370005eb270005eaf70005a8f70, 0x5a9380005eb280005a9378005eb278, 0xb1062010a9062010910620108906201, 0xb14620109146201089462010b906201, 0xac462010a446201094462010b946201, 0x91882010bd862010b5462010b486201, 0xb4882010b9882010b1882010a988201, 0xbd882010b5482010bd082010bcc8201, 0xac4a2010a44a20109c4a2010944a201, 0xb54a2010bd0a2010bcca2010b48a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd0c2010bccc2010b48c2010ac4c201, 0xace22010a4a220109ca22010b54c201, 0xb5483010bd083010bcc83010b488301, 0xa1ca301099ca301091ca3010bd88301, 0xb48a3010b9ca3010b1ca3010a9ca301, 0x944e3010b54a3010bd0a3010bcca301, 0xbcce3010b48e3010ac4e3010a44e301, 0x9ca23010bd8e3010b54e3010bd0e301, 0xa20c4010920c4010ace23010a4a2301, 0xb48c4010ba0c4010b20c4010aa0c401, 0xbd8c4010b54c4010bd0c4010bccc401, 0xbcd04010acd04010b4904010a490401, 0x8a4e5010bd904010b5504010bd10401, 0xaa4e5010a24e50109a4e5010924e501, 0xbd0e5010b48e5010ba4e5010b24e501, 0xac525010a4525010bd8e5010b54e501, 0xbd125010bcd25010acd25010b492501, 0xa4a250109ca25010bd925010b552501, 0x9a506010925060108a506010ace2501, 0xba506010b2506010aa506010a250601, 0xb4906010a4906010ac506010a450601, 0xac526010a452601094526010b550601, 0xb5526010bd126010bcd26010b492601, 0xace26010a4a260109ca26010bd92601, 0xa25070109a507010925070108a50701, 0xa4507010ba507010b2507010aa50701, 0xb4907010a49070109c907010ac50701, 0xb5507010bd107010bcd07010acd0701, 0xb4927010a49270109c927010bd90701, 0xb5527010bd127010bcd27010acd2701, 0xace27010a4a270109ca27010bd92701, 0xa49280109c928010ac528010a452801, 0xbd128010bcd28010acd28010b492801, 0xace28010a4a280109ca28010b552801, 0x5a883110ace29010a4a290109ca2901, 0x628a31105a8a31106b0831106288311, 0x7aca31106aca3110828a3110728a311, 0xb2d4311062d43110730a31106b0a311, 0xb3163110b4143110b3943110b314311, 0xb3983110b3583110b3d63110b356311, 0x5a8c4110b41e3110b41c3110b3da311, 0x7acc411062cc4110828c4110628c411, 0x62d4411083cc4110730c41106b0c411, 0x94144110939441107314411092d4411, 0x62d461108bda51107b5651107314511, 0x94146110939461109314611092d4611, 0x73144190bad4419062d441909316611, 0xbb5841907b564190bb1641906b16419, 0x628e5190bc1e4190bc1c4190bb98419, 0x7ace51906ace519062ce5190828e519, 0xbb145190bad4519062d451906b0e519, 0xbb165190bc145190bb9451908394519, 0xbb985190bb585190bbd65190bb56519, 0x62d47190bc1e5190bc1c5190bbda519, 0x83947190b314719073147190b2d4719, 0xb31671906b167190b4147190b394719, 0xb3987190b3d67190b35671907b56719, 0x5a906210b41e7190b41c7190b3da719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0xbad4621062d4621083d062108390621, 0xbb94621083946210bb1462107314621, 0x7b566210bb1662106b166210bc14621, 0xbb986210bb586210bbd66210bb56621, 0xa2d48210bc1e6210bc1c6210bbda621, 0xa3168210a4148210a3948210a314821, 0xa41c8210a3da8210a3588210a3d6821, 0x72927290629272905a927290ac1c821, 0x731272906b1272907ad2729062d2729, 0x9b9492909b1492909bd672909c14729, 0xa39892909bd692909b1692909c14929, 0x7ad2831062d28310829283106292831, 0xa3148310a2d4831083d28310a352831, 0xa3168310a4148310a3948310ab14831, 0x62d49310ac1c8310ab588310ab56831, 0x5a9283907b5693106b1693107314931, 0x6ad2839062d28390729283906292839, 0x73148390731283906b1283907ad2839, 0xabd68390ab568390ab168390a314839, 0xac1e8390a41e8390ac1c8390ab58839, 0xb314939073149390b2d4939062d4939, 0x6b169390b4149390b39493908394939, 0xb3d69390b35693907b569390b316939, 0xb41e9390b41c9390b3da9390b398939, 0xa3589410ab169410a3149410aad4941, 0xac1e9410a41c9410ab989410ab58941, 0x59082000510820004108200039082, 0x53882000438820006908200061082, 0x64082000540820004c0820005b882, 0x3a1020006e082000658820006d082, 0x5a102000521020004a10200042102, 0x53902000439020006a10200062102, 0x64102000541020004c1020005b902, 0x659020006d1020006c9020005c902, 0x4b202000432020003b2020006e102, 0x6b202000632020005b20200053202, 0x4c2020005ba0200053a0200043a02, 0x6ca020005ca020006420200054202, 0x43b020006e20200065a020006d202, 0x543020004c3020005bb0200053b02, 0x6d3020006cb020005cb0200064302, 0x543820004c3820006e30200065b02, 0x5990a0005190a0004990a0004190a, 0x5410a0004c10a0006990a0006190a, 0x6d10a0006c90a0005c90a0006410a, 0x4298a0003a98a0006e10a0006590a, 0x6298a0005a98a0005298a0004a98a, 0x5398a0004b98a0004398a0006a98a, 0x6418a0005418a0004c18a0005b98a, 0x6598a0006d18a0006c98a0005c98a, 0x53a8a0004ba8a00043a8a0006e18a, 0x6428a0005428a0004c28a0005ba8a, 0x65a8a0006d28a0006ca8a0005ca8a, 0x5cb8a0005438a0004c38a0006e28a, 0x5b992000539920004b99200043992, 0x5c99200064192000541920004c192, 0x6e192000659920006d1920006c992, 0x4c2120005ba1200053a1200043a12, 0x6ca120005ca120006421200054212, 0x4c3920006e21200065a120006d212, 0x4ba9a00043a9a0005cb9200054392, 0x5429a0004c29a0005ba9a00053a9a, 0x6d29a0006ca9a0005ca9a0006429a, 0x5439a0004c39a0006e29a00065a9a, 0x53b220004bb2200043b220005cb9a, 0x64322000543220004c3220005bb22, 0x65b220006d3220006cb220005cb22, 0x5cba2000543a20004c3a20006e322, 0x5bb2a00053b2a0004bb2a00043b2a, 0x5cb2a0006432a0005432a0004c32a, 0x6e32a00065b2a0006d32a0006cb2a, 0x4c3b20005cbaa000543aa0004c3aa, 0xc000000040005cbb2000543b2, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0x114000000f4000000e4000000cc, 0x1640000014c0000013c00000124, 0x194000001840000017c00000174, 0x1b4000001ac000001a40000019c, 0x1dc000001d4000001cc000001c4, 0x5540000033400000204000001f4, 0x594000005740000056c00000564, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x7940000078400000774000005fc, 0x89c00000894000007bc000007ac, 0x8c4000008bc000008ac000008a4, 0x904000008f4000008ec000008dc, 0x92c0000091c000009140000090c, 0x9a400000994000009440000093c, 0xadc00000acc00000ab4000009ac, 0xbc400000bb400000b0400000af4, 0xc0400000bec00000bd400000bcc, 0xcec00000ce400000cd400000c14, 0xd2c00000d1400000d0c00000cfc, 0xd8400000d7c00000d6400000d44, 0xef400000dec00000de400000dd4, 0xf1c00000f0c00000f0400000efc, 0xf4400000f3c00000f3400000f2c, 0xf7400000f6400000f5400000f4c, 0xfa400000f9c00000f8400000f7c, 0xfcc00000fc400000fbc00000fac, 0xff400000fec00000fdc00000fd4, 0x10140000100c0000100400000ffc, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10840000107c0000107400001064, 0x10ac000010a4000010940000108c, 0x10e4000010d4000010bc000010b4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x114c00001144]
private def c_0_0 : List Nat := [0x8860000b46d95d1b234c6b8860001c44488a834000168868341c0008cf22e4981602c00234476070058138d329a87c0b0004d4a5c9282700122c1c01604ea5c0b00004f24c1380094b19e2a0840703a108838000f1e6cbc7, 0x8d0aec440eb4743ac000700ba95e3400002c8d91ba190a319c0020e89d1500001646e8d95caba076a44000384c92ce21a914c800148cb0962a44004ad964a440001607129a4726452329e47cad92524248a6400110e56caf, 0x52a014b94d9160000b0389512a6534a741b11a23c498991351b23752315109c670a32f42e06f464878610d21d609e3694d8ec6012ba6d540458172354260006994d43f1d8000c51aa9aa3680002c172544a90de9fc751ac, 0x41b11a544a994d29e554ac4c92d65ba1397124248a3997b24813c7603084c000ea07524a490004231a2490000b81bd2b4910000e106c461843492106f91d1da47aa10e12400021142a30e4780007522c13a9c0312380003a, 0x501124cc925899136274bd300a54748854aa83d2083d5169d08d4af0000591b2370a2859072199532f42e06f04e958a69801a4a015019995c00248a1094a0001c4b897324e5d0279171da498000743a8432119260000b038, 0x41b11a23c49899136554ac4c92d65ba1389d13e5ec5097d24d1b237522146528c24288a65fc518a43ae29cae4260000b23795d2be5a4b1332a014b94d95c0000b23746cab95c0850548615683d96200254c4404f114a6c47, 0x94f2aa5626496b2de27a3646e3ac288eb0000581c4a895230a534a71a490837a0d88c17223c4989913548c544528c8758271a65363b25750a0b91aa2c22c3ac002855404580ea2c50a0025c49089e0000b0389512a6534a7, 0x22ca211883989e0013822807313c004ad8e51a63846b8df1b10980002c0e2544a994d29e554ac4c92d65ba0d88c84c75c9194aa165c4b989f2f11cc8b9251d8138eb0012ea5dc4f0000591b2370a2a140003802d2a254ca6, 0x4aa9a8160d35681c0172118a20001c0161d684d12ca694f2a254caa95910e5822e5109c08b45000005918a2822d13c0003802c3ae544a994d29e554ac8872c23dc7d901206414854269925acb79711ce4344f42600256c4f, 0x9512a509a854201be534a79552b2218eb9608b912c4f41b1222544c89b15148a974d41c06293d4229c0170e94c49c0000381a714d0f8d205c0755046f0000e069a244c60b80ea6252a3a6298004dea1c8c4520000e08b13d, 0x8ab15a55c578bd1622e45a4de0000b4558ac84c000160712a25320d94f2a6554ac8863ae5844889513226a1346ea451745450a89627c501d26b01ea874df1453cc5227ca410a1680dea0237a7054e348a926d1d60001c016, 0x55b2915707155a0000b0381d684909c578b11662d45c8bd26a4e49d93f28250ca29469be5626496d2de304624e0ab6522ae0509c00001697118c1c885430ab4000161d68d91ba169620b15683b07aaed3800002c0e254212, 0x55634e2180042287c2faae00116e2eaad0000e00b0eb42484e2bc588b316a2e45e4e08e10c2ad46e85a5887156cadc152700000581c0eb42484e2bc588b316a2e45e9352724ec9f941286514a34df2b1324b696f18231463, 0x2c3ad092138af1613d45e55a34cb411643f1411c2188a29450b0628a4a1e2800002d1495da8807685d180870c494a2900002c0e50c0851129462900002c8611885e8a2002218508a00000b03846e8582f2413000740daae, 0x27a469422742486b53b460000180312528ba0000b2884620e62d80002c0e075a124f409d09c578b1179568d38a0a21482310728dd0b28507aab842a8703a9492086127a3093a2144ec460442738a40010821e0c218400038, 0x8af1613d45e04eab469c5245ca39479698b717528a178c08e10c05110a2c90f2bb476308691084289a51d0888a40000b0381d71494728f45d16e2ea512d28493d02742715e2c45e55a34c2803991e87d5d8b22a8a5520828, 0x4c64962800002c0e13827a1d684a291ac510a1c1d21645c218b445048630c92a5750e0000b0384e1148d62885763ad0948f10c94128c6010ea1c3106051c5a08b21f48e3a86123950e00128251167180000160703ad09213, 0x91eab90f8b251ca3caa2182d29041c91a238aed4aa740506b542276248a1000016070848280184711454728f8ba5a50b85143c3086926b8a60001c08607523e2900002c0e10921645ca1628a291844911045304e21875243, 0x581c0eb42484e2bc584e09ea2f2ad50f1422da844a31812223e1848e55d9688ba09c1d0ea43e3a8000381a714e2e80003053d0fc53000a3947c5d5760001c0164e03ad3d21242715e2c45e55aa1e2845b8a409c69c53, 0x8bcab62885091eab8590c31a694843a170760f51528850805c0da654d84589f2754e00001c0161d4a1875a708a2ae95ca12522142478b24a421d0b83d5109e8d6a4152a45814271562491420001d4ae95c8eb4a094443a70, 0x5a4da649349bc0005c1061bd3fa640000e0740c31a69a92b8000703a92ba801d03ac000160703ad092138af160752919712dd384598b49be2e4ac8bc9925b0ea0000e00b2701d4ae55d1ad5223ad092138af1613d286, 0xbca0146aa92989e8000381d420c73a395000001c0e88da9e8000ea02c0e075a655240a493a1f4e03a234a6a8d51d9380000703aa47a1f1d095d402aa5569bc391814969c00003802d1aa34c9e8b32762c4574df1562b26f, 0x50e0014207024a90d4300002c3a81c20d88f1264d44b93727a4ea840000e0750162d03ac7427a18695d354599320622c49842b15e4ba1392c1c24a27a0000581c0ea1d0538b44694251aa358d38d91ba384718e69e88b241, 0x2c4f48ba2843e1415c8001d49a9218845220000b0ea0705a13827a8a687c282918d28a2351168d71ce364718dd1c13d00002c0e0751681d6a1909a188ae17a2c4608b2a1d4425c522000a6114484a200003818434873a69, 0x711a63546b8d91ba384718e68493d29122eae46293d1d69c0742284f249c0b8505629a15d2640e086d278d229896d46aaf560974762af000058cd02d55e89d1a03c2308cd5780056cadccd2ba0000e07525e56239d58800, 0x8c3154000381d405957a7a1d69c22828642715e2c45950e95d2e21f298450280294dc8e10ea1824aad95baba0549790b8d40eaa82280000711740c45991f1622ba135081c22800002c0e234c6a55e5362ea7055e0000b0ea, 0x569814f2b80eaa7d3080d01a0001c0ea02cae9350e852290e2dab80508e10c0511168ad11268191174000381d49a87419a056a7d30a214543189422b4dc0722d8005740a4ccab84fc0ac45a2a4824a0622448ac0007545f, 0x52217d09c608c715e2c4598b4a1d4445c4b68e5082568aaae806a654963122f029332ae13f02b1168a9239284f40000b2ba1a88e0280288b6ae22f0000560694f0d40003a80b03852318128a6a1d090c6a4568ba1411c218, 0x8ae84d4205d0e03ae280001d49c15794d4deabc000160709c0a6c6a8b2aa955c698b06062ba42426491422af0000e0752af8a09e8a694f8b2aa955a6f8b06062ba42426450612844ac4913d0000703a957c5022a9e935243, 0x2c0e07545f8d284a35a910bb1b108c6e1d11c14bc7124f1ce3100002c0e2354598d316247c570ba84e30800070058750eb43e3a1350c324f1a639c6a8e31ae3846c8dd17c002af0311415780007005a3b46a8b31a62c48f, 0x298068c0c654b08a93629f05a88a3300b88a0007501650e4555c45e0509b90c1140c82c92c25b01b11c000163321ca304634731555c02b4708a80b92852a91045a41478312228000711da2244588f23e2488489609e22000, 0x4491108ac8f88b16d3029e8929b8922b805086059460496a78000ea07095d43a244ca5300d181512961152a34d80f805a22892000750388bf18a47a5722aa1e2226a44884e2bc588b517222c5b4c0a7a239248aa9ba31c64, 0x88e3500011529a90d4f0001d40e157a7a4f717e30c6288b23d2b91550f11132a2442715e2c45a8b8a78cc8728c118d1ca8849715544ab8056885154495446b55181c45688805a2b0000e0750164f49ed57c5f8c31892ba87, 0x1d64551580002c0e13d27b55e8ac280291d6352354598d31608ac5752284c6a0000703a80b0d48d28491446b5224f6364738dd1c6380d40003a80b0381d68e08aa8753ca4509a188ae2ca2c4608c71690845c0563522aa4b, 0xe00b0ea4f49ec6a2a18a00613814d8d49bd552ab8d2605211141849586a0001d40e1432a28c40a54baa11d034931aa10003a94325750e9593194c2280a53745f22aa88000160711aa2cc698b115d09a2b50c00143291, 0x3417916c60184841168004caa49241270521c90aaaa0000586a2564f49c22320d2d25451827f524aad2445105006d502a20000e0a79800303ad5024a91e1dd3f80051ca3cb4a7a0003a81c2564fe39d2b000558aa8c0270, 0x51ca3ca81500000e00b44641a84e2bc5855a6000c24a91e2ca31c55532ae83b8281d68c4322980000e155a493000612548f16518e2aa995301d51780002c0e1380d488c8352b27a544a41179681d6aa8c00188a69fd250c3, 0x91eab9120b251ca3d3da7a4a4180140724aca250b82d0a20f930a215283580e01b53a9383a2aa0000591c2318a2aed3d21743c145510000703522320d42715e2c2ad4e08b517a984ca921550eb2a11448b85f0a085516800, 0x78acd598000702107423d8880001c0ea02c3522320d45a34d43aaa4a09463021055f14d4924b5768c0302902d03ad0f82945a0000b2920a20711c2a30a00a01ea1f4fc5a15d80051ca3c302af0000e00b0d488c83551050, 0x52513c2802842287c420702d09553f0ec568a8e238d23028913181c3348894e8d71d8000752a449620e2380007a3b1110ec0000e0750168f684a3e28e51e9e92b2890de39d1ec4443c1c159a2623089c1f02d5691100002b, 0x478179481184600f80e2a73340000b0381d43523da128f83b148ab955c9dd3c05027c8c5389681ce20c75a3d0e06680001607035116c698d434e224531d89955744f0a03b0000161d40e116c698d434c6a47b4251f229a65, 0x8d4a463e19a4448b55c99a0003a81c2911d0a5c938c5562a0037aa94723491680002c3a9092774f04f938a44106888000381d40586a47b4251f234c6a41b1222544c89a3b148c4e3343a0629074ee9e09f2711ce20d08242, 0x248a413706046007016a9f88e0000b0ea88c8363dc7e8ff20641c8490f22538ab1000059388eb2d0a09188284e20001499943ea08b427100045c7592524ead95b87345a000750381d030d352220000581c0ec1a91ee34a12, 0x169501602d0e69594e9510160001c0ea02c3507619a88c8352825145b22958a138af16231c5555aa1e23c6047284121a6a0526650f9685208c52aa7e0c031045a3048205d25abb5760000b44641b181082514a03ad31968, 0x1d002c000ec3343522320d4a094516a434d522958abb52402c8b14e4829a04580b0000e0750161a911906c6042715e2c4638aaab543a39420945280ec5208c43005002e8c028a2a44202d37124232958058000701800e26c, 0x4ca91061210116a41188600a005d180514821cc929244c602c0027156cadc398730000e06122247a8e50826a4544652b25b24915a2ea41000058b421f0a08e10c0510c48c0458001d40e06a19a88c83528a501d88b53500b, 0x4ee9e08c0d40000e0750d41d802d4728f4f66687422252e9a893a774f0460058001d40e0058d44f4a2473c4488caa906a504a2abccd0001d8350cd44641a88805aae8a2140058000700587619a4443522320d4a09463000b, 0x1a8000750384e11422ca6f03116155c5730284d212842284912b0ec0000581c0ea1d11a6350d38d6a5d3546c1a91ba384718e631493a531a8000750160703a234c6a1a69a94ba128f6a3947a7a8f89583787049e3492c0c5, 0x110470000384ac8781685188c8355105091e02c1cc522488a932925238ad14603e23800005aa21640e5292474ea9c84426500094128aaf4820007501688c8363dc7e9071fe4099a0003a86a2224ae9c07627a2a095955a98, 0x2a00007548690802e2320d3349062911c04ea1ca811c0000e22320d42715e2c27055a541179500003a81c01688c83520a7a4ad21a4219a248a3d470d40168792e2a20a00e6478b24a4abd0b91c230900a801c036a9521269, 0x430ae95b2b71649581529e47a5310ba690c622945a650011410fa6a22a904000ea07005805c5223884e2bc588b316a2e2871a809e2ac5029b1902848b4b91951c2532984514446691c54028a170c61d9418760008b1118c4, 0x8b81da304635108f5082398aa9592e2ba29a45645c454d492d1f1ac8bc6655c27e0561911523c250311238760000e08e2138af1622c8d40171483b2419169955d1144ac1d8000381d405805c5242715e2c45950e14245a38, 0x8e89b148a9727a49d142530731d5340174a60000b0381d41da34c6a8d71b2374708e31ce3a00b8a006245c754a69b00003a1088448e0001d43508e0765088ad324681d88f5438760000e07511c1a802d09c578b11662d287, 0x4c0980002774f0461378001d40e00b0d40ec84a34c6a01647129c7b8f89e92b06f4d88451e85003039c6923151a92caa24e5502140c000070a5c3823d49e349360000703a80b0768d31aa35c6c1a802d0911c8dd1c238c73, 0x4f51f12b06f4d8060380eb4de9ed082585124611385105a8e15a03907ca30aa0644d08f062018000059132790a231113a5b234a240003802d1a6350d24849811327927a9cd3912a1929853d80002c89d3a03b4e4000940c7, 0x1061bd3b2ba2504995c0d40000e00c2144204a06927c496465572350a031c0001603114c05a380a00e6282ae4429fa3d8280591f14d86f4961900e076000851080c70c80001c0ea02c02c6a0768d284a3511c4a71ed4728f, 0x1ce8f40591c0311410fc7b2d11f148070230acd180760ec0001c0ea02c06005a12238ae5354538d31a9138d44501422821f8f65a23e0760de145390c718e0001c0161d489c0c00b4244715ca6a8a71a6351160ec145390c7, 0x528c4759680340000b00b928aea4ac8b1a80001c0ea02c02d0911c8d31a94b8c7928aea4a8298c431c0006f4d831c000ea02c02d0911c030ae5350c727c9d841a144841d8282380560f00d2930ec0001c0ea02c4f841a14, 0xe714245876000836234685080ac0023d030ab81485f1a83ac380290000595723d0a02c90c0290000e00b0188d284a350764f04f863c5347cab8280d40de8500d2380340001581a0340000b0180168f935aae0341414d48b, 0x4b887492a7605685d1da460a23211602900018c4502b05600013a8b29a0ac000ea0700580c45350e02d0823d05318d2582b42694128c578b01da2a8c7116a41188600728c13f02d0380a14d82900116a2e0c700006005aba, 0x188034000380742124782b0003a814a8703002d5d27145722d5721f4828923023922a5a0d62884fc96ccc80d8bc92c0680003002c14aba4e3142458290003a80b02950e0600586f249182292ae0a08e228a1829a2c82f0eb, 0x3006806829056ae93881a0000581c47a8f20623bc7842715e2c2ad8ab18d574510a00ac002861d80a4000ea07006005a87052034139240566b01d45242723d0fc608c68e5282518ae5a12245545b1613f0c788e1dd1e247, 0x4251a82e4682988f54b0e71140001c0ea02c0692b0180160e839c694251a88e05c2989094b13e1ce9e113a105720f93a0760000e80c2840524514446055c9943980002c3aa4a0184e32550919a90921e442504a21cc1d000, 0x1d40581c01a0ec2292b01801711815a0d50e98c63c604a09451ca1047a22d482310c0464280394609113f0510ee8851e2470180300001855d144280c70003a92b01801622814a882989924746055c228000160703a92b469, 0x27c9d441a10478179481694600701603e5281dc000ca2569883b00002c8364648d88c0a40d0000700580c01a0ec228064694251a815a630e08442823889e8a118a782d04692d2301901451180c0003a81c0e71a4a5815800, 0x3026b416a9405a0001c0ea02c958060e803002c69a57056a454b8764501401ca6802e1de3114c5381dc000381d43a069a975220ad2ba0d89112a2644d0ee41e2725e47c49c3b8001d40583b2284ac988cca5e5383153c23e, 0x8e462a784884f81f0000703a80b0d24200312bc698d71b0740d352e0600594c8dd1c238c7318a45c9e927472a35140500729a00b82d03889d1a1185148cc1e02d0000701603e528070000164fc1792392827ca6959227, 0x42e49059a420380007503802c030740180168340d0d34ae1dd48a970de1c1278d205b1222544c89a0fa271074782142f01c462070000164211386510718a8f13c05e27ca413f1694604ac0e275038002271074b68f02f0ca, 0x703a8740e8000059090d40000715d02d01806a4a8d40ee32a310d30003a92b8ca0000e06987700005a4a02d0003a81c0160180600e2124268892b8298ae9c22c2ad8aa8be319818a21424785f1643ad2924a0e46000da9c, 0xbe1c8758d30000e2478ec0003aa420d3000030698d444432814a70530aad241810500a00001c5740300c0285704a1212690e820c6a2521940a42f28205000075083106000741990501c54b8ec0ee0681400002c86076000, 0xe22b83e00005c142560380b40601a92a1dc6502b0b8a441f01c0000a12b01c05a030740d30352543b8ca0565315085c522a5d278765382c88381749c05c0001645041c0001c0180606a0ca05266a288d30a121c76488, 0x116a40141690a034d1505102e0000b2301a60000b231050000752870380006a21307c1da318184900a556c55074889382984fe8bcc08170000600602802e0706a2134443281483e4e09203b27f55a6051780c0000e22c076, 0x51834c8d83900005c288180189dd5c80b05022d39a725229e48b01a29b1402821d1883214025a51a9d88d91c0000591308b00006906c4601a229420510003a88e0280000300c0d48c09440b8ca03803531a104ac1cd44125, 0x5229cca6a721909681d23551a0f0058002981708da42074000650774f29dd4893d072000060170340e4650774f29dd4893d02e0000b80c03002c140511169e53b9165729cd3911c07513c280394229f8381295686b41da76, 0x163510983e0ec0346501a4440a556a7045f144280ec4542c80ca524940a0698602a4a400580002c85c1400007030c0d0000163500b8c70520352b08a0e6034000170180600581a0720a028aae1169e53b85022cae627a1d, 0x2c8591705e0740000b22e0720000c01701802c740ca03488938019556355100280529d80d000070308148001d40e07382800002c0c0180000591b01800002c0b8170000591b8170000590b00d00002d4280c00006006017, 0x8a20f01f8504862182f8b21d6928170724fca48a703c0000600ba7003a0654aaab05c53c75850000060058171a806806a1307c1da2c83955d1453527003a065252ab4920e85914f5203ac1727e07aa2d3a1180c09141e000, 0x8864681f00001605c6a01a4260f83b00d8b20e628aae0781455585007e0f553a9403a53c162991d64941e00002e145558500e60b01729f0a00013f29529c1cc0001802e0640daac0a2000058d40340350983e0ed1641caae, 0x3005c058d40780710f2100348900ea9507a0f80ca9d0549f4b4953520a801d0744a40f80001646c8dc1502a00002c060171a80681e01c4480754a83d07e8813383e5165a0a7a555463a41f00001802c6a03c038878b4a90, 0x4fc1cc1503a536948390b349a09c0000c0163500d03c0388901703e04e03553a9407e0a839ab8546494432430a00000601802e02c6a03c0388790801a4480640da9d52a0a81f83d4fa09d53153504aa41d0884a409c0000c, 0x3a0f8a782c0e2a493ea615362141d8d654a0f80000c0163501e01c43c0691222005c09ca61144520e93701d4da4586225504e0000592524eae15b82a0740000601802e02c6a01a0780711202e4200341f0270a00ec1eab2, 0x1a80f00e21e04e0e48a2290348908a8eb05c0e81d0000160300c0171a80681e01c448034138eb2d017d4f2900c20f94ba4c07e0653f29f05809c0000c0160600b8d4034034138eb0be0f00e16853ca4030a3a4a4878b4a24, 0x50807252a1405209c000ea4c80700000d41a0680000b0183500683c0388810f01a5444511495001a0000600b02e3501e01c43c0691222004e0e4a61144520e93714d03a3ad3682e188a552a83f07aa2d3a11a0340000580c, 0xc20e42f82b8f919c3785f00005a3d8610000341e00c0160f874077522315100280a0aa4288000703482800007c1401f0000711a8280000520f81f00002d1a41f00005202c1d03c0000591283a00006a230270520000600d, 0xde9a416ab82512551583a4f24f43a00001803415a9642020c398000180342821043c20ca62b50c21be3e0720001442fa1f0be0000680b07817d489170728702e8720be0001e21142a314390000180f80580d0ee53508a24, 0x7e09d1a8270000340580c1061bd3482d571254940270b80e93ca3222c09c0003e0e8a9ca987400005c1f83d5161d80003e52a1c80e8740e4000398740e80000680c0e8841278280ecaa43a0001d42103b00001a02d48883, 0x51a534440000160a83aa9d10c0001f03c0520600b8500509a415a3b0743249ea4020e9e40ca602500b94e8840008ed230c90740001f0500509a415a944ce4a81680007c0340602b0a00a03782d5752562814d0b83ad46999, 0xee09d2ca1010617031861072a411dc7c22c1bd3ca9618c54d3386300002c060170780601483e0ee140142690560755402707a0fd0ca4e05a9ec428b20320b84229d10c4a13eab04cc8fc311274e41808da9011009c002a9, 0x1a0f00580c0e40f41f8635221d08ba320e80001f00b0185341383943c5a0b4a900c60001f0eb05c1c81f86105014013aa90c20000600d1d60b90821e0b818c308708f81840001707c0300583c01a0a43903d07e1d8b4874, 0x43ca74748832a2a900d0000180341e03e0300a65281c0a017527a1b04e41c9e87029a850140884e4a29399190380001f02901841c280284d21c08d11b46a1c00003e0a00a13482b1924a92a0700000343805d1d617400017, 0x180f80b81a0580b80d87729a09c31a635028403781a0000341e0170c20681702c522a5d4f93d07e06d3401b00005c0d0290780f80580c01a1c81e83f0e89f4152b80391201cc4a2d045e262904aaa462682703a53e2a210, 0xfc0d0700ba0001e80c4200fc0002e0720342e03d00002c1481a0780e62783900002c0d00c07806d1923522c0b80002707c5f8160000380354882700006c1e13d0380000d02920e06c0005f034068000610340680000d, 0x1840026ccda11600260389114001c89ca3a6eb844000981308418000e8f043b00078ef20e08740001c0390720003a8d50720000702e8180529c837870000184170630389cd451190de0001c83e04e5343180007a0310a061, 0xf40601a43431c0003f038184288c5074318000391863140000c01617c1380d0360f0619164388c86205c18a864590c30000301f2100a083d2701d18a0001e01b01a02c0d00c43a8d46205c41c868590c3000fd9fb9d5, 0x1a821444aa405a6000ca9d1a8000630c703005c288634fcac83103b4b434c6a00007e31c2e8c61a64206980003005c05a674fa0641507510c97c6b8d30000b81c83e2983480003f050328000631d63240003d01802d0c8c8, 0x19409c0583c036068630c7192aa0c021c22c8753f0753329754d8d71ac000640c618e02c428891aaac0150d50000fc0b81818c324640c704e3286902d0323503a999560a68429805503540001703009c1f8ca1a431c630c8, 0x54000320c5038914738000180f4170610a218c321194b2190000d207c1cc6b8001aa3506a0000ea320638711aa0000d03c036144318c618e3546b0c443a4583125a50634c3a87500005c0c00b1120ec150755641d4000d2, 0x1843ae6e0ec0003506b83907e1443182718c39c6382e054704c31d5314e40ae0e81d23c52c8602b4d4c7580007c1dc30062520964a686000035c6a02a05c0fc288633826198c3342b44212c8e90000e0798e80003500582a, 0x1365d111a0013666db929b84640038e398229cf1b987674dedbed7e86c0fd8ec18507878ba938a4548b9180010ba17a0822e000799ea228ebe659df22a00263cc92280021041f3fa3cc0039d75e77c788009801d045bc7, 0x495e3cc02330b0e81cb884498003c7980464e11c7860494000ea336490000381e03c00003905c0fc318512333666d91b9bae688d3c7980e50ae0e838eebce59d0885100f0c122be3e19591c0000e07c0f800137dd111b, 0x1ae3502f8c907e18c2883905c1841501818c31c6a86402e0f00581b734465e391c2b33007415c1e0e38c531803eb502211e3aaf508d4d9656584af90f4fb0481d8890de3593f12422cd1c192e15bc2f5d5ae73c244893127, 0x30f1c8e1591e0e3a601192b87547418a7a8c600fad424e3e87c25a824188b0a1d4fc37c428890b89d0181246b80c00000d0340301f05103809c0c017186170a621042886839828074a90c02a81120b40ca665264a02e000, 0x1aaf38fe3cc320cac299415dcc083410c43a9f9ad0c410a8715205728e60188b6d2e215c001b882c82461bf01be0021ec3e41430c003947c81d0d741f8407f4398001a835c6485f07e1443181a1aa320630c705c0e40e05d, 0x824f30af8f80ae49c9489708e719810b843a45972841255054fe8a559a0c0001be3bae6c95000726fccdf1290000e40681c18a06c0d0536044305c21d24e0006486301a0e41f0510383143a81a07806c6380b1a432864027, 0x18c39c1e80c3fa13052acd23800020c123d015c004108227a42080018e3201c82e07e05c0c01c18a0681e01b01617c630e707a0308ccd99b646e6eb9a234f1e603ce71c6bc8e1590601ccfe4211befd4db8c382c4ec561d8, 0xae4666ccdb2373748d12b3b275c61bf0256000630e702e0626c9199b646e6e873728468181e80aee69e3cc0983311eebf53f86dc94c0012e11ce312a239054d7cc624eec0f01f6867100e792b0007ace1bdd24e0000b818, 0xc609c630e718e0b81518f3d2f1e601192b87547418a2563e52c8602c0d609f0001ae3501503f05c1443198f3d2ce18e1082c0964958001921d41c82e07e3506bbc79804648d0300ae638af8f82565707418a6380c000030, 0x318738170300f40643e87a30c5684e59c534001fd29907cfe14c0007f6109af35ce5ca600078e6b8181e9233364ed9b71870fe0a2093faf75e5c158406f8951c640aed1d61ed3c873e16bc03ec51c000391a835c1f851, 0x26651c003c735d3666d9193fa6d4a83a39c07666ebf02a40026ccdb233045fd9d93fafc0a84dd9c0544004e283e540000c61ce05c0c03027c51dfabc735c7a48c94c796fee1009708e7f0a71d7370e38a780029b0590494e, 0x3d2f2e1009708e534a72092702921fb013b64cdfa153001364a7bc13c8548003bf9b253c000c61ce05c0c0c71900706281b0780c09f1e9232f1e6c9ae28efd4a7bce2a275ca93cb84025c2394d29c824ec938148fd1c5301, 0x27ce5e6cb9478f30260cc47ba6e0a9cc63d4ebcf21f3865108ed9cd72cfd0df9530000c09f14772ef1dee9b82333666db949ba548f49533fb084a841f3eb381ccba33d86d1d71530003187381703031c6401c18a06c1e3dd, 0x78ef39ea1af08efec8e41f8427f0a980018c39c0b8180604f8f491978f364a3b972a66bca63cb7f70804b8473f8550eb1b87ea51c000c71900706281b078e520a94d29d0589d8ac6044cdcb3cc37a761d19540000c0a3952, 0x8e4720a9be25471902bb47587b4f21cf85af00fb1530000c09f1477b8fa5e3cd936ee51cb9522a66d9cb1cd784f14f215200031c6403027c51dee3c736ee5e6cb943d275a08bfc7d07a04b1532a60000b8180604f8f4919, 0x2e0604b8472385a40003c036320638ac276824fe1b60e7080ad396718761ccba34006f9d71fb3f30e8b400018e3200d83c0383144b133604568000c61ce05c0c03027c51dee15218676e1fa09828fa48ccd97281cc94897, 0x37aeba06a003c5024b4000981306624c698f3266595335e7acfa3b02a6001f4bdd35c6e1cb95300006c1e0c71900c09f1477b876df49e9233364a90c387f0510493b15854cad3e83f85a2103972d2e2df99be2a4000630e7, 0x79af1dc69ae9b30f61fc144124ec561fd7eafcc94bcb3b8569ea947000f1e604c1988464181e927c51df4bdc3b654a6315335e7ac61c3f72eee1d82093e85a1c5bf337c0c0000c338c5a0b400087f0c8e7c41866eb5059dd, 0x330c6c0fad608cb3029895124b51790f23360001c0f21e40001c10520a0000b81818c39c1e80c4070b0fd3ad09a2a96819a0007e4fabc03320020b41f3d8604003ff35d07e101fd2d0001fabf34145480001b07831c64030, 0x2c5200a3146d8dbcbb014000059718160000e0660cc0000fc3082e17e44d910bf00005c738c607e0b86a0d719217c0c03d0180e4068c818a1444f04a71af34dabc72b23c2601199b30c1d61e37810cdd69f53e30b082966, 0x520f81c8270be3481e8d5054f566c8c33b2e35e69b57464684f04a78e5a0d720982c4e1cc9fd302e28cb20a2b23c2601193cf0d0bf19a860eb0f1bc075a65cf8c2c20a5998d81f5ac119660530ce2496a2d01983c825b27, 0x412764fe9b582ce64b411a714605d1b954021284f199868669d619b3c6f01d69973e30b08296617e0504b13302c0500001b07831c6401c18b07e109fc2702918081600035c1e01b18c1d41f82e192060068e71a832006017]
private def c_0_1 : List Nat := [0x28000638c80360f00a1472a40c1e6bc771a6ba6ccdb2327f4dab8b7273748d8bf412fd04b13302c44c0043e87a7685f8001a835c0b81818c39c3a8c907e0b81c8c719006c1e1472a40c1e6bc771a6b9eb4d941430ccb3da, 0x87e4690541536ae8c2509e59851c0001802e39c6301b07831c6401c18a4640a09708e534183cd78ee34d73d69b2fd4a72093b2fd0b438a2667f09c0a460244c000307ad3666d91928e5480a113796f68ed11a2367666ebf0, 0x29a44ca3bdd2990820a9fc37d0860b13b158520f4176734ed0bf2007370390281400005c0c0c61ce0f40604a13cb30bf0003de71a073b54005d80038a746568ee3cc2900000b81818c39c1e80c29af35e3b8d35d365049d9, 0x2a254400014060f59c6bc736efd4eb9b879a6ba6cb9536af9e101fc842ff0ef1e8732e28a3bb03ec79ca7c3b3f0520001c53daf9ca3800235048f41130003187381703006c1e0c71900c1e6bc771a6b9eb1199b20504b847, 0x750788d6c3c35a000ec9bf3710ee09c163ea6b40042183e7b0d50000360f00e1e826a275821760010c2172072a2001c6b9d384520000c61ce05c0c030232f1dc6bd60286ddfa9d72265204b8472a2050003cd78ee34d717e, 0x3fa8161042b3ec83c0003c036320638c5061365d239d78f300a41170284949d11938e54454976750eb0e83c1771306624c63546b5e71b641d00e1e1fd3ed080d680035e6e106a0e0006d8dfc1641a002604c1988522631e8, 0x24a4e8a88a92ecea1cd3b8983312631aa3aaf75f99b640b00e159fd3c6f2d0800007806c640c718a6b4184d9748e75e3cc029045c0a125274464e39511525d9d439a758741e0bb8983312631aa3aaf39ea1b641c78e01bf3, 0x989364929c7384e69da4c6355058fe84c14a7b1ff9d97a81284f2cf41e0000a03078f3008ccd973ae90a41c72a2ee0d6a0f420764dc0c335a0001e01b19031c628309b2e900a11973a71dd61d078283cf11ad78f300a4117, 0x24d038f0a0f000464eabc736e30d04c3f414f6a604d981e765cc9687148409321285a72ce843329e7e4e6bdb4260009340e3ce848001ec388f6d0800002e060630e707a0308c8143aa6b5e39b71868261fa0a7b40c2604c1, 0x360f0638c878e6b4accc00283a0ae0f0648464eacd936e30d07bdd7e64a4df20a7170fc9d8ac3b8569e638c36c83c0005107e18c1c82e35af1cdb8c32b33000a0e82b83c1920309b282507a13403029d59d979c6be0b1f2, 0x9b27f0db41f2d1080fe84c14a8510a9d075853de11c73f67e50b1e181c850001f23e10ad0b0008770f0fda1500031c6403d01805c0c1fc8322b0ec2d1738138f91f04010bdd59c281e78a1cc2d3a08500005107e18c1c82e, 0x1d43847080007802c0d8c722cb9c890595fa164000170303187383d0187f4260a55a2868002027e67190c0001ae3501f82e07218c288c90be4640a18a78f3007415c1e0565923185a807d0b80002e060630e778e6be60119, 0x3a0eb0a7c4287271c2213c15e2b427218434f2ced11a2367866eba581ce4c482c25ea1640aa670760dc37b492480dc0003e04e0686a83c18c31c0581c0ba06e1242b2f881c2ca1d4fc31044adf4e82f87099d68016400038, 0x7e6852109f62d1080f11fd7a9076019dc0b20001383e0c235c6a05f1921441f8630720b80d83c19039c638c60ba0600b86478e6b4accc00283a0ae0f0648f74d783041e464eabf3429084c531803e478b5a179b336e1e1cb, 0x303187383c016464a78469b2eae10a002742a503c1d7b67f4e23cb714e4cbb0907f8b042239a094278f1ac057b1045d0f65c02e8000381ec3d80005107e18c1c82e06ef1cd69599800507415c1e0c91ee9af06083c8c9d5, 0x3b8801ea1254243d8000611ae3502f8c90a20fc3183905c0dde39ad2b33000a0e82b83c1923dd35e0c1079193aafcd0a421314c600f91e42f365d594f3a10dc5d12581c849ea40f3b87b60ec203fa2e80001b18a32063817, 0x18a31c64014232164a79d0175365d583778e6b4accc01d0570783247ba6bc1820f3aafcd0a4211ed075edc3b3fb080f69122742a4e21767143d800119738edcf39c781e4480020f0b20508c94f3a10de6cbab06e755f9830, 0x1e0c908c9d5061306624d97bafccd7a148420dc2cbab29e2e8e84379b03d9d2b8c73900dfe20040e710fec167c6f2e6b9e39ad1066a1e09a503e671c222485e6503700131a6421700132e661120001441f8630720b80d83c, 0x8403d8001ad232050eabc735c2e9f3c203f82e8003c735c464eacd99b67f4da95083ee4ccccdd24c46e701ec7322e8003c737100cd742182c7f5049bf796f6a1eba53b41640005107e18c1c82e41ef1cd69599800507415c, 0x8767410f8000a20fc3183905c0c00a214232754d6bc72b33007415c1e0c901b85941f364fe1ec79ce650c21e000464ec9e229f0dce8218000496072140001441f8630720b9e39ad2b33000a0e82b83c1921193aaf9cd79fc, 0x7a88390b3a53c67e5e121e0001441f8630720b818119028754d6bc72b33007415c1e0c901b85941e878b421f4306bde72180001441f8630720b9e39ad2b33000a0e82b83c19203737083c181192d104ceca0979c838fdbc2, 0x78e6b4accc00283a0ae0f0648464ea8300b22e87b2144308790f9688327642c8003e04666c9ec768eadda9c73ea6d1e11d085b0ed0321f0001441f8630720b90c0300288508c9d535af1caccc01d05707832406e1647b3ce, 0x3ea7e616c413960c00005107e18c1c82e18c31c6403d01805c0c0f614c2e82c83778e6b4accc00283a0ae0f0648464ea8309b25a0f409d79cf50d7c1f098b3c2539a38f03cf920124ceacf0a180001441f8630720b81ba0f, 0x280020b41d35c860000300b20dd079ad232050eabd417477a0e8f6000e2de59b51740002ca0f0284666c8ba061064fe3ce3d0e64f61263ea53e1b9d00600007b05906e050183c79813650c1fc79c7a1cc9ec40249493212, 0x73aebcf31ad00130260cc483af6e0b03798c165d79f3862734f0b8a1ec000f51c27b81640043b8687cc1b800370e38f41d77481041800007e0b81c8630a2f1e600142b83a0d68f02b2c9107837370164180f6430824ee43e, 0x79ce38d7a2200130260cc498c165d79480290f61f1bb714e8c209ad3bef021a20b3ea735e24197e86bd07a1e43e88110a2200014431b2d4420001f8e8440000170392b887c0003905c5890f00007e3f5078000703f47e800, 0x452000381a0450000751a03400002886365689c00070248898003a4082f04efc418808311280005c0e4afa240000fc7c2220000521ec3e3763d9114133f8f38f43a4746105119f53caf007b0008770d0efa230003d9111e8, 0xf48b80000d0f41e8000ea0f41e8000392aa5540000d072159168003e07ba181c275e77e198ad09c8691600003005c2704e00039c630ad15a000630c713e8ac004c0983311d1bfe3686c8f83ba83e1666322a000794fcbfe, 0xc07b43f980051c539974810500a2244888d129f539a82dfa3b043e881132274508a615a2a4567a5fea2c8408b8768e0646148aaaea6bc1e876800072034290520000e0750e01c00001c0ed1da0026032a45a55576b5c, 0x989318e11ea72efa4d7a2a0010d2199cd7b68a4fa8f60000c2604c19883d876c1d7b70581bcc60b2ed900bbb35ef38f438a44a734768000613000a0ed3d0f39c71fc35f0820f9b23faf70aac3b86872c768003c27e5e0155, 0x24800064092124000068390a614c000e718c2c11880098d0c20b1ec4600001e01b2704e00042a3fa7ddf4c2b3847c21822f000ec0e69f53f2ff6159fd3e10c0e13967d28351700004e0f8b5a2c000318638a614c002604c1, 0x6728d0000630a2969198000781d48f91f0000fc7f0fe00035c6a1964640006281c6025b8004c00a61e83d00044c8b26007a124491ae16b2da1498607a0000f8b716d0000f8b696b0001c0650d22484900003e04e490b5b72, 0x7d27c5d6a3139e1e8b70fe16e3688f8d60f21e40003d1a4328638790f200184b720f21e40003e19847c000381d43686d0000782dc5b8004648297696e1fc47d19a3446a8d87f00007e40d1b00018e39c630270c08d40002a, 0x360f0640c70383149d0a96088b8000c818e2747f00007806c9a87a0003b41843f41430e604c1988e29ccba4082895009db4448907b1df75e80d1540c82d055141e014cec21522c45cf15069b47468ad17c1f7cc4e1181c2, 0x35c6a18a464002604c19886e861c138333182c9af41e8781bbaf3e70c4e6bf443e88110955000f39c71b13746e0d7c131da0000a03087e3b5050793d01e87f3ce71c838d7c1682a7f20f9b22aaeb8f81f245ced43c800, 0x520e104175e77e1a1f588310106234000e5e1f88b9813066201498d31d154c975e72e66ccf9a1370ea9d072b100dd8f64660021f88b98130662014793370aab9743e880eaa3272a6eded1b283eff6631480824ad11155, 0x468fd1f82394745b91c00019031c4b23a0000f00d9334720021fa373d88c1d7202736eb4f2a380010ba17a0246e000640c7148290000791da7a0aacc072e8ce0b1b04688d8e5bc578c79d1980086879cfabb086308900a36, 0x1da7a0aa9b83aee5c20b9d2908a88ba177f332a6591299d3426e21038f0c03c8000f23b4f44c0983310aaa333806e8d88c3471075edc1606f31a63a2a291325d78413bf33618ccf39b340aa8000290fe1f1bb1864e052238, 0x476888eb2270a65051e23d13289c0000d1322640003d1a4c4d1e80018a1457723c0000f81c9412820010fa2044e8ec0022244889d138000e06a11c0001d46a0d400004e0f8bea3300022820b98290554004c09833103c88b, 0x774eccb190066091000038200400003dc7e8905d7c3b4847a879a43000909ca1b178ce5ce9a42000750e6b977826c5210003bf32c8a0f33627f1c5225842734fc442482000a41d647689c6d11f47c900000d2194df11f000, 0x4708cd201153ac7f9ce91500045520b9d3746c60c8f33d4454003a40e89040008398a555218c222a6c4fe22583af6ce6a4187645400155107315218c2448888ff9d722b0760c9b6374911c8b993884540002e0720fc31851, 0x490000eb23b44e3688fa3e44e001d515510731521cc648a758efc3b48c6c4fe2257b6735238001e70820fc193646e9e4246000904d8bff1e6914004c0107315204c642ef5e654ce22490c004c09a0e3d200002aa75dc73ce, 0x4960001e01b274928000792aa05119a383aef39c711575491d13a417ace752288b3806e8d8a1f44072c8b9f4766f61ffbc538937107a1e7b675519248452859ea31d830924ed41748e0006b8d43229240039d29071ca8c0c, 0x28905c6b9d11645d26b8e3c0ec1e315140272ce3bea9b894000117754700dd3b31870f903a4a4966edd9208392e2dc80bf397031e2c373c04f057a4c49a0006281c60c930000c71902bc5780007806c9e13c00031c640a9, 0x8562c05980016013c5800003005c2784f00039c060c61602c0000b311e2c1658b00004f057a4c4ae0021fa084070ad119cd7b67d514a560000600b8434a60001f0272e85d00008398af5e63252000e39e31e04a2001d5155, 0x7fc7a52e00075f0fd299bb1610f8dd2017148952b42a4b6000738c611e960001c0374ecdcb0c37e0711268000f2555d524787e940efa5175e45c0a24d790e2912a533770f900a568610a92524b388f6d2bbc536c6d1f39c9, 0xfa1f4000ea0fa1f40001b2584a0000611ae4888180004e5b04300007a09c1f8841080001f00b0180600b8280a0aa03ba69056865270b210a8444208905a0644327d5601c54e92832c6451f86021040d9d8840007b0f83fd, 0x1660003c95575491e1fa503be945d79174488880a17445078059a4d790e2912a5837696e1f2014ad0ae1824b420711fa3db72c7c12e1b67fcfa51588482a2100024941e8784231f10c40d7a30a2505e17cb430fa2100000d, 0x3d6804f6c13432000288636608440003905c58ccb00007e400bc00087ef6df69c27e8e5859a0a380fa5e41ea3690549600048f0fc3c955754940efbaf22e94529084476f3926b8a44a2cce21cd8610ed01884000f6dcb1b6, 0x1d4c39870003507386a0d40002f8c90420840001708a1140000c07ab212800078ef90d8bc8728705270000e0691268001d4690d200007c09cbd249001059069fc78af2609c2083e8a4e69ba364f011f8002f0659e7211, 0x7b48ac22ada042d999006a30e48c35b0f5d8b04078b64ac9712e8314bcd3ca100f000348652a84bc0000b831062000638c61129740001a43a9700005d4ce9580001b16c2d80001701e03c000c80ea1ac358000ea0f091923, 0x8c5085105b13661d5f0fc01e0001c0fc1f80002886366461c0000d13626c0000d07216c2d80001a288510000180f56594200006023046000465e53d937876dc692300005c2584b0001d4649900620012c253474ff4d93fe, 0x27029025b8a37430df800f0008e51d16e0960003c95548e211d7b8d4448910c9e04505d12897832d0fc0a23f3d4925269eb7b893861a0341476d1d1ba854f2112a534b096ce6a50856f14078316cc0856d0457b46c825923, 0x7326e86185b7d4fc0e100f0001e4aaa5175e2112380f384f5c6105b1367d0f03ce01e000423af38491e1f8792aa05061a0a374805f63c87487252dc2b1360021d9cd7830dcdd05b0001e4aaa5175e2112380f7d27a879c16, 0x3ca746203d039a4b00043f2aaf6df69483bf0d05120c453100fa8fc00021123c3f0f2051d780f868288f28fc7da4b0e139701e000e8b8b7a094ce68b08803f000433136288003bd78e6ec4d80075e211238792aa9449600f, 0x79c865d53bc290786211e43a0f4d1f80043272c61219000939ca1f31e66c50c800980e3cb70003746c5ec0840001e40a15548f0fc4200f1f84b0efa4171a52045883185370ea96e7d86ec07800986e40b700087f0d05120c, 0x4be0001e01b19031c998961649780003c1644f4f413513ac00590003d0e39e70fe0f4050423c87285b929a5847eebce13b148e8ba1820838f035e9a564b80000b81807a030f484a592958002013daf61238002dce50f438e, 0x4b8001cc3aa0f245dcebaf3be1e40007938a91c3c80045ce79d99c00f20003c80f3d01e87f3ce71c9712f3db1666d9c8a601173726e9d59bef50f4b9d29071c8bbb32a28b8078004be709db3ba40e8b930000762ecd03a2e, 0x3d003c3c8064c2e78e19ff3d6f5c03000380210ea0b37227093080001e7a03d0fe0f297130b9e3867fcf580600c000079e80f43f83ca5c75e22ce008477c7526e1e116674220261000ebdce9df114730e59c37602cc421d4, 0x1542a80001802e1342680004e0f8b7a650001c0cf19e0003a8cf19e0007a1cf3c779094c7f07a754ec52fa2e36d0c1ed9d4486864e63af782820f0c2b8762c101c384c8001313b138a91d318003867fcf5bd74c40007f07a, 0x1fc01931b9e4c8751ed8b336ce453000600003c032634c87a1cf3c779096129b942dc708cf265290ebd0cbbc3c30d221233470791061d0818f28d92688567da1024949ade93200009a2a933a680000301eaca4ce000738c6, 0xd2000068390a81500000d0f69b4000ea0f61ec001c0766ee930a6c0008810f95578ef21c53a43a8625323db4d440cfe1b67fa980d922b7fc9ac000d71a863d350000720b81f95f1f0c71320000ea324c498900003cf407a, 0x3c0339e4d6984a425c35a7a5de8690f2001e38062aa03ccf21f73c9acd888431222e6e1d50a875110265491031fea6420671cd907975f0807e24949a8cd1c37a0d200136a2b0a8e2dff34f3641a5fe85400039c6a069, 0xa82ccea38a1081500039e00c03d359c03746c4421d47b69b02a0693e0ffa0c079754730e5baf78a45d02a4a86e95c2a00018c31c55869000f1c0315501e6790fb9e4d66c442189117370ea85481a1e5d92534b01a52b054, 0x7603d8dd1b182692526b780a8000078060a8554eb8797602ad1021f87ef1de438a732e91129bb3a86247b3db4c872cfe26a75e96dfec2b364725ed0f60002cc559d47142ac000b31087505580039879e1a07900001807b9e, 0xc5542a2624c62ac4226c3a87c9ed806000ea8559cc78c72cefb8d156001d52434a4714eb917752ebcef8ab000018aa80f0a82adcf3b03ae780f3c340a8000558c23a8f6dc89b61560000315501e679328543ae5d114079, 0x3c28221dc2b4062c21c25c00003c7b25c730ea8a88f122e71500a07486ecce039439671de0bee3c280e1d8f600070cffbed3a85b9f51ba4b80002a1c33fefb4ea38a7d46e87b0002aaea87891738a81dc53b33801500000f, 0x1e245c7b00f4867312e1c0374ecdec24a4967b1eda6339677dc6a5c000985e2a5786e30ceb38d4c6724e8c2b4c6001e83ef3ca81615a63000320638c52ec984003aa486e607891778ef21c53944a67a03d0fe3968b9e0c30, 0x3c28a4faa6c000f050824a49695d30c3b748ff8eb25b3bb0aded1c94d8001cc3aa1e245dd9bc549492d2ba6b00003d2e1d47b6e61d50f122e3d8e01ba722ecdcb1cc420929259cb4c2f1514a578570da1ba054c6001cc3aa, 0x7b6625cc0f122e3d9e0a6b3689b1c6bf43ad0fd019bb3b70c2153da8188412524b1607a0ba228856ff9b1a2b206085a0ac6264115262c71289b00000d1282500003c2644c8003c101e751ed9174d90c1041c7856fc501c3b, 0x79645115a56997030789c73fcfd13180078e03d2e1d47b698de42534b09b041cc5722fe2631b44dcf812e00018c39c0b81807a030ea89708eb2137000754e61361cb3bee353600075403ce626533cf1d31bc84b094d2e1d4, 0xf1d383bd85694d2c1c84d0f420622b4ac9c4003af3a46b5e82700004b2189e14de000eb0c34d80000788a4c6700dd3913a8309f538d7e0759318001073144525c1ecf1c07bc871e94d2c1d47b6e45fc3ed3689b8ebbe0, 0x4109a13b0003cc7761b275000fc21b9cb4e80007f1381489c9398000360f00e0c526a7a181a72000f1ddf1e1883100f2a0c74094c582710006e8e025c4c65207b00f4d8fc0e13af7743c5df1d34de75d389e18831010626f, 0x2903d80300f4de104f40fe4e273139a773c2f15d71cb7e09d8f49e63ba9e20642b7df378e326f00137e08278000f1dd040d4ec721f7a76000521e3a741867f9d7bba4eae8206a76390fbd3b8004a6960ddc1a3650092b40c, 0x384ee878a4a496ef92ba7600098d2e0f678e03c459c04de7526e3db72c709d79cb3a0efa201ce3ea7861522977b0ad29a584d09bc001ba38098d2e0067b09bdedb964e6708aaa701e3105df1f54de000dd3d838022d2e263, 0x39c9d8da148448888c4bc74b094d3299e3ea8a6103fe8568acf4a7732c5e02ca1140a5d1143da6c640c10b415b44c022a5758e9e53d00001a2453c8000784c0980002aaf1d37bc84b094d2e0f675e9a07e40c3ae9dc00396, 0x7b69bde40f64b898caaa257327393b1b42908911118978e96129a6533c708cb1787e8844eb1744510fc7e36341496c818217b50ada0ada2604c822a50124255260450003204a89500003cea3db4def207b25c4c655512b99, 0xc03cea3db08a7a04a8fc2650ae069e635a7945843b87080c228004109a0990002910aa061e93c9009d79b4384e587e000398739de09500003cea26f4b898ca40f62aa894e727a08aebc78c4241879215a7708a000079d4, 0x2ca0001f9022040001c1022040001c82e2ca4e4000fe0f49cdec1956ca661a11394c29e450afa4e44a0940001ce284508000784e49c8000c235c901980001d46499532a0006b8d43303f0003c74def212c2534b898ca40f6, 0x1ac4412625d6be1712d9a30d8000153874b60001c82e0b8170000c719021526000078440880000168710e0000782ec5d80007c338670000703386700001a29c5380001a200400001d4200400001ce3503606c00031863898, 0x355ad9110000f08891000006c1e1161ee001170bb19c2f47b91017a0006ab3d2200001e0bd17a000628ce19c0000e051078c11788bd19c0000d83c1882ec000181a808c118001fc2843608014e9c988aef19d0805da1c, 0x272409ed1650d899d3082317a8706b0f72209312e91122c68ca598046a96d3910619e9dc11800054cf13b80007c33c6780007033c6780007e4188300007e421390001aadb92d80004e600c00000549f4d180019434952116, 0x5f83d80003c0364bc5e80019031c4706c000e6055845000019e380f1ec9713199e4ca52137bc84a696022b8a7287a03d0fe43e880e126075eed8e5a2e7787861a4424668e1061d03c83f1e540c3647e099402250f6e0e9dd, 0x3a8fddfb3ea402441d39e981100494128000228613f77ec5a6011113de80dee1280003c4d68a222200129a584dc4400002378e03cf407a1fce78229c33fefb4ea16e7eefd87b0014a6961370f70001b05e8f61ec0006281c, 0x396115c6841046000ef9cb71a114004163d08da1a42083e8a4f742404600007bc700c08c7b95525075ca5879760114e1806000fb4ea0c27eefd9c691025f0d0ef9e078c52c001d13cef109780078ee79d48453867fe1fbed, 0x9a04a00038d72e3dce61df760f10e19e6731045cdba7983310f44c67f901dfd9f0250001cbbc63983dc000069813066200f3d008ceb84171a5226321799532ce61cb78c08c001e800d30260cc401e1e5d83c638654663023, 0x27ce50e291776c08c0000f00d30011b9e387306624c642f328a8ba92510fca5ba746c6b4f31e54070ed26000788eb4e62028668d8001514a6960dd93287d0bd0094b00070ca8ccb224732673c63964a129a582650bce2b94, 0x989318119b887e03ccf2652485452614b4b872dd7a08406e6dd6c3b3ca52c0015182d0d12d9e13ea8a61041f75a7b92e00086308900a5b000464e3b9d75e4f8e59d02350d0a79e1498000034c001e08dcf3a9386931d34d9, 0x35a748fcbcb4c60026341687eebc8ba4c4b90d21d9cc40682a15c30855054c09f74c00012e42b4c0794fc9197967552e000856794fcb9b82a6ed3000039879e1240d3ca9700011798d059044304607c21024c00001a604c1, 0x384ebce5c344c110537a0b85601800433882808f0a0b854104f240c2e88a1b8a6f000ebd06263880f6cf09d44e0980000060466e21f80f9806793292498331263416296980e5c344b893131c33882808fac308407c0a5800, 0x79ae68ed94b0004666c9e5714751ed9f9452f2cfa9cf29e52c0000f3cae6ce0bc7028679329c381a7a03cc117605d11422c44cdc41180075a7040a1c385673105c4101e00007806980679328234586e11312487e52ce1948, 0x4f60000a1c1412778ee3ce71d0f8dc3c89b46c5ec26f9b937475bd63d337dfea7a0010660c1fd4de000f294b3ce74ded9f93f7008a58003ca52ce09bc716745fa1c23a50b4a58003ca464a59e129e830e7c2d174709043dc, 0x8e534dd38e25ea00000c61ce05c0c3c84fee39ca9e83ae25c238418205f93f80007806c640c73806e9f813312d3745927c3ae22820b984f0166051c475c794e6c363b49fc003ce7ac6c4f4bfd4f800045cdb0e86ccd7421, 0x83af6cd9a7b843068d73c84fe3ae6e3e27cc308d8b8e72a4be1d9cb3a4ef53d00035c050d9a7a3829fe6e3ca9bc7a54027f000f35e89b39c0f8a71280000f213f8373caef4f9a8072a6e9f843739a9fc000c61ce05c0c097, 0x5046bcdc413362e8de01e1504000e0bc877a6c60cbd836673610c373e6a08000143829e9cdb8b83af6cd99c88426b9e43a04fe700dd3ae766744f53bd3e70dd059cd85afc0f58eb7cca040038e25e75c1ba7f000050e0a7a, 0x900006a0d719217c0c03d01839c0685118a0f8650d27acf38c7b1f044b64242ce134205770da198df0110001d42044080037e824e0b9b9806bcdc42187d04cd9a04362f71d73a33c30c61b9cb506000e0b9b716721d71d1, 0x3ca018a58143826f1c58483a2fd0e11d285a79cfdbce134000630e702e0601c82e07e0f8138143829e9c5a81412779e738e37ea0941bc8740e466d1b1832f60d9cdc9bb0860b8eb12e11c7e9627ac534af8f82fa089fecdf, 0x86ea08003c9028f9a6e1b3117065cca01502000fac417806ea1ba743968a5fa27a0004e05204b452000f39fb79c52c000063ca268e18143826f1c58483a27e5fa1c23a4331e71e84527d61bc28402268001fc3d708066000, 0x4bcfd14200000c050e0c3f046268de048296f11409e83c2f39e01fc3d66ea09a810010fc0a1bc5027f0f5c13374805cca81000050e0a7a792a054121f44075475a325063a54080007e3c1418007d2fd0799cd882f00f99ba, 0x448c8d3d0005020180a1c187e08c4d1bc09052de21fc508a18dd4138326bc2c8a285a7cd420007921d1e028350a6bcb41cd7f2889123f443e88191a860000e41715950a00003014382120a5bc43d0785e008b1da2126e0eb, 0x5040011322c4ca678032813c2f00c29ba6c0f60c4a820003243a98530a00142a837925a0ea041444891fa21f440c8d4080087e0181189a028704de048296f1140a8479c9e8f43c950487d101c285a72c5128350a5a020a22, 0x9ea1f806046269410c33786e9e3bc03c2469c51db3a85a1ed9f55040013d1c387e0181189a5041d0511ba398a11f81c23970b5410000e822de39d49b8fd075a84000994cf0064588990c2823eb105e0185374d813a189, 0x5160008cb9a802808e31ee7b4a28001c12326f9441db735004e31ee7b4a240040f8087a8f8c15510001e3cd93c2469c51d47b67d5409683b6a1c001cc4171054300073cec03c8790009e8e1c3f00c08c4d282788e78f3a82, 0xf2a1943c41516a30d7c163f81cc79cdd7b8f348d9db046000e0bc79b270e1fc4129ea2cf411a714751463f437c76de69ae36b0554580038472e16a8c00070544a8a51703e022883e276a0128b0007909f1e985af72011f1, 0x82c66ccd800415054f81db510f34f40f3746e65c522b09466ccd19b0000600b84a0940008d28a3d0a24001bc78e829449e823476de69b535d0554100041c6bdd741682a7c13d00087e0181189a4f470d411c19b2f1c8ccdb, 0x450a34cd8001a4329bca8d0010fcde3c74f4f34d70f382ca2cfe28b00136c8cc3f41505a0aa8223446d39cdd0e6a2c001db3c6f35d61fa4070b5410003b6799cd42d4069e80000687e6f1e38c33748293d28251276de69ae, 0x79cf44eb8413360000343f0470d0cd8143781221d9cb7e8f701b8f33f89cd14bd1446104118000470d0cf2653867303ca8c336fd1ee1d406e3cdf84163747f139b8a3360021f8061866f0dd19b856a2e069e8235044ed974, 0x382ef5df1e5134e6d48800398a31478000468e11995333c9951f153000f71fa02300c050241c15163cca9a8f77aa40fc9e53a2f2ca98008850ed06290000164f9a8e87652d478008790b4ffa8e0007f13999b516000fe229, 0x3ae79d4084152102a209ec39ceb9c51b0524000119ff2a6a3ce10065226e0d739e7603ccf41d73ce1062143b521028fc441355084e73ae7146c1488002a608cff80678e1d0759c1366f65dea915207004d3b9522000033c7, 0x396a321d94b13400149bbd526001481f9296795e5a8e3a4a4c0028350a6e148a9200014431b24522000a98233fe01947a9183aa49e38eb382ef5481f93caf2dcd9d1134fc44d000523074119ff2a6a3ce1006370e79d81e8, 0x52e000738c612ea58004dc7dca4c0003905c598b300007e4148280000c08c4d1b70e822de39c13fc54cff8eb396a31f8cdc7dc6e9c739577279ce442c524000db9bc78e54c000233fe018a9a1f4407084d01409070549293, 0x79c6c4fa42053a000f41d70830460817e538001c73957727a0eb9c8823041f8a9652ea694d8003d25f94d000116eba161c020a5987e38e72ac88f41d732a10608c105268ac2529652ea614c8000180f5662980000600b847, 0xe822de39c12a6a6cdd29353ae2c024dd53cf6d4f9f075a78cfbcdf9c2ff67129d000f9cd89f4840a7c001c44bd028209d653c000dd006108f60023e95166ce0d00400022cdd29353a73dd6a9d000721edbf13e0a594ba9c, 0x18db874116f1ce090227254e1c299536a74dd42d526414b320c1f8eb5910255b61194f8049baa81eb3cd3d06ccf9c0a354a64001df3c937e082a0000a594e40f53c7914f8007a7030e329e0003242f82504a000031b7, 0x854735ed9f582e6ccf73cd7b4774020009b9376169052cc3f1502a1644f58129e85b702a7084653414c490945b0a88792a000014462af25440015029d79a7ccfc4e283ea84001cb3a1371fb29d000795059e786d03ceea9b, 0xc08c4d1b778e7043a1fe2a67fd1c233524a64022a0542a594ba9c81ea79139e97400100008b7e2a4cdd38e25ea840000f736795500000467fc4d1fe524a64031b70e822de39c12044e4a9b95716010dd1e575aa6d50435, 0x466010cf26551e731d842d3806e882966526a49c5a9979b03cd99e883505de8c0a312841b2bae04a7d56dc3508ca7029892128b61510f2008000ef9dd3d2105f7cdf9baa640029652ea72079df7407994d3ad81871949000, 0x7e8268000d2194e00490009a0e281280075532e60cc498c85e65023000018119ff1346dcff3c70e8704023bd04ae80eb9d681e010001e5884ef8f19c073c7a0ebc1004a000030231346dc3a08b78e704811393fc54cffa38, 0x86e8048bc285320004d004047306624c642f328894ce370018dba855067a0eb82580afe4e29ed0908a5fa21f440a454900000808e60cc498c85e6511299c6e0031b74708cdcf3b03d075ce602c0e4095fc8481247f1149cb, 0x184d074116f1c020231d672e6e43b532f250593c15e7d5ed848394ecce006c17aa494e00018a0717fa9200001011a3846601a60cc436e6e26321799444a6709a524e38cf26547c72e1da993c2095409d43eaf6c4d000]
private def c_0_2 : List Nat := [0x9ba7c8423b31ec3d80000c07ab4150800008268033c7382ec8a8a0873075c3a08b53854ceb40a402a4c75bd67a27154e000008269cc1d700cf1ce0874046a71509df7acf454229c000fd21da99416735f81ba74ef10f2aa1, 0x1fc3d9519cb3bef58cf26547c3d80043b5327855180078e705d9151154135043983ae1d0459533aca847b0eb9b937949aa2374129d38f6000f3e6faa2000f1ce0bb22a22a90404d5421d045bcd36648e0d1c671612a6fc01, 0x134001521cb3bef59e8aa550854ca9800494a91529538770dd5320b5480021dc374aea9800074116f1d498eb79af44d9a1082ea94001d644f0ee1b9cc4aea900040f3be89e169cc5380000209a73075c11a384660194e07a, 0x10fdd5434983312634161ec704a9a8746e80a182303e10807b000867054fca87000eb5cd9e52a60008c81450f106201e539e7e5e58f60000100323347008c4d3c70e8e60e09d77643d9cf1c0374ecc34a9c22e92930953, 0x87e30e1f2a4496aa152000494aa0e5c3b86ea9905aa8000fc1fa1c455000218202548fc1fa3dc4728e8ea0143826cd53816548002633b254b3055380054b30e62aa5001302622a500072e1dc374170b6159253ca705cdaa4, 0x9b2f1c8d38a3b6840b428100092d2526100c0104d2a45027055495355479555cc1988862631f03d9081408000e8e60dd39e78878155800716721ed9f03d8ff95500087672dee1b306e6a9548009b2f1c0a38a50284140800, 0x85a668003c7983312630148603ce0fc207b87b89325c4b80000a1cc9b336c8ca0a407056169cb3347a2079db23737439a73334001399fc4e6001e3cd923476cb43cd36ae8ccca2b094668cd0001350fc0324b494985409bc, 0x4e67cc79aa9000aa556aac7fe7cc79aad0004e0521fc55272dfa2ac7a275025aad00077c20aac0010eca9a0885a730a5aa9000268032180901d03c9ba4b80021843f9b2f1c0a4c19887326341633497139b8a3a8fd0e5925, 0x7e871514a810007d4a9a743827140a25c00026a1f80400ca061742f46f0f8cd4164b9318de2a578f304cd00087e668e09bc55266800119334718f83da3340004d43f00801952281860668e09bc4b8aa54080055272d56bdc, 0x3dd0fa0fa014e67d602c0a85077d548005020100309a1ec668a8c3f548808f81ee87ceba0fa013609cdccaa40010bd00a07186eba1d9b4396eb5ee1fa548000020061343d8cd15187f05610237414808f6a014b90ece5bf0, 0x3345461fa5c98ca9660bc70e8704de08b76480a1f1ba5028d9ed1c69b8a914caa33eaf251b0003967cdee2a40007e5e22362968d800037876f70e5a810000180209a1ec66a1fa81548aa617a0118704d2e25c00054501208, 0x7da534de1d43749fccd0007b8f34de1d687e2680000600826a1f8f63345451b3db82d31952cc178e1d0e09bc76412140aa4404730e529987cecc9e0af3742385ea92008000630e718e321e388f11cf20470000080184d0f6, 0x39e970000041148d8eb8069801d1e388398a1220ea8436630a10bf098c6e8ffb9e46c001ed804980019e39c17201d21fbd73781220ea8406efa8e89d3374f111b000009300033c7382e403a08b9b8a5d4b08a1d826a1fbd7, 0x834f58ea39136070079b9e98c7fccd000008228cd1d7980019e39c17201d045cdc52ea587609a36620e62a367e8a111ca8b4bce393e016374ff9cdcc63d4970f81c64fe7fd4f9cd8528d8001cd3910b13f80086e7cddec40, 0x3a6010000043348d8030ec9801d0451d74b87fdf839e3749700000411475ccd006980f1c7609a36620e629bc3ad069e8a737bd318f51ff81e970004c0486ea91b00000c012603c71143b04d1b30e820e6299a3ae8d8de1d6, 0x14431b264f8000efc333cc744fd3cb4b80008ba5b85077ccd000980949eb9eb3d483d0f40e4448900312f00014431b2f00c00003004980229e3874382e407609a334fd94b2974b90fdebbed29a6f01b9ba3a24bdc73c4, 0x3f8f38cd1ba44674cfacd875735d00a309ad3526929285a77e66ccf524001261ef81b004f4a920010fc0238e73c72900b9c25e70c8ba3781c889122233a66692e3af4fe1d0470bd5166680013c15ea4945800506a153e27f, 0x81876954800511054da9fa75aab4001ef411006069da82a6d4fd3ad5520020140d3e2a8c0019a3741d10c1fc79c6b8b74c19890fc02217994a494f9174988051840d3df004ed41536a665d6c3b3f4a480040e81e7294f800, 0x7b8fd21f8043346e8b70737281d0d72183f8f39492a944674cfaaae3d3008da999524001e71c3819004d99ef51453e1680f418ab8003ce3870fd4faa35530ed569da819004f7aa9000f38e1a8882a03cfcaad000a8d54aad, 0x810aca139d13f2fddf3aae566000e42023e0f6959000812f40e42b1000e2a6cbd1446f71fa43f82c7a957bd03a2ac1cb8f155c28a602af0010fce0a18788288f02b00007a6001b372e445574c055e000e99c3760ab8003f0, 0x56a001e884155e001f83dc7e90fc022923b2f25e8b8a447364dd2af46cad20b4c654b305d51df1ee704d9ab0800744f4b8b524000d839c3d90ba17ab2568001e8a23792fd21faaf3f8acd57800714f24d81f57387b1589e9, 0x3526a4000644cc4200001703031c738c604e0fc1503b4fa1808438266a374300001ae350c32b9000fc1492af3b2229ee3f406ead55b2b6000ad95b9ba7281d15b00071cab95b80035ce50dd0ed55cad80008a73131a60cc4, 0x5645c800292114fc1579d97b8ad8798047f87f1e726533d049fa43f386e78dd3940e8a0d54a2c44c7a5353fb81a2e8da9998690ece61e48547188cab90c0170841a90328f9331722e4000153694cc0000b81803206400070, 0x352f35f21db3f8ad20938a728268ec91974b004da1697266a40043f2e482a0ac1646c30c020f33fa7f15a123714e50ec87436b005e74c1988e4ced96552ea7d4d24c7366a40043f008fd1ee29256cff07997280e7b21742f, 0x3b278101bc986902e041d33d8f31490002e430e1fa36352ad6632a5982f1dd51bc08ae507b9ba3520021f97241430c0241682a6a5eab8c3b6f49330f37c86a4001b43f86c1c53933b25a600a660010fcb920a82b05861804, 0x73d0fcde014232828d73cd3b66bd4540d56c9e8e64343a682de614f3f273ded2bb0010ae199cc56c000d49721870fc024d93746f1cbb8d3b7049491c3980fb5fbbf639444205a0338c445cdaa9000012090c387ee79d83bb, 0x3e0e30e529f81aad8e39e37589980040382c6d6631483520021f8042e430d051a95525b9c50737287643a1bc232050e1abb82d054fe2c14cc76de6a9f55aa2151c3456c73141172000465d2a664cc001eab8c3b699960800, 0x79023929a8881a720f8bda5040004f256510001ce94822eea4db1ec808a8c7984a13d31952cc179023929a825040000603d592a08000e718c2784f000184f1c8ccc1988755c9bda3526d1333a54cc0008c9d57b48500a1b4, 0x3b2e2a041ba0d82f525a4a552ab4000c32e430a1f804505364dd1bc290e75d41174061b05ea0186092d252a95040006281c5fcaa40043f41430cb90c2008e28eca66378521ceba822e80d00c30818a0a01bcc82d31952cc1, 0x866b080043f378011411db82482861972184b0500ac238445d608001e2ebddb434866830dd06c17b10145ac2000a2d05a8b0010fcde00450476e0920a1865c956a031e2eedd7c348666e9319d2800e4ded1b25820020640b, 0x378b05c639c584b18e120322f030ecbc9714f3cf61ba3ab001493da72a6c94900087e5c9410043b7048de2c1718e716120a1863c5ddbaf8690ccdd2633a3001c9bda364b18001db41430c612013948ececc0856280cd68f1, 0x3c8a48001d1798e31e91f941c76a0128a0010d21d9cb504000b90c287e01061a0a50476d494d978e4640a11a74b306621d53b2e4ded3a6368839e6416515318e1a8f81aada1a27a3a69e80000487ea08edc1241430cb90c2, 0x5240001e075242484000c80ea1a0340009b25c88c9d5726f1d3d0047b49989f3a541c6d200c1d3fa9980039e2e43093d28287e010ea919376f21494c1988a2a07bad384931450003aaf21cf28a75af01011c941703216c2a, 0x983310ecb9e4cc4849f1da81f034e124c4cc0021fb9e4cc138569722328c8eacd9714f1d3d0c244087c02412734e95011c741d03607c014469910d068242f8d49138148b049080018a07181ac1000051e3bcc43074cd6c2b, 0x374700421bb7b0e31ce3ce3a6a29c5c0d3904840043f17f03200a0275a6a4f343785a7d4f7c1d51400200c0c81f010f79a90005c86143f008a29c99bb78e99890cc19882fc9f40d796850d49f0242000b90c287f365e3b8a, 0x4188c427a925140000603d5a6a48001bb008a28ecb8a374ee5012923b4f40e4c0e814aa94500079302d56c083d8ea201c00366a480000473d03cdd3933aa725cdbad3b4749e943b3a2a28001721849e94143f008e7890cd9, 0x43f0fc024d99a06ece0084738885614cf99ab18e111485aa9660ba177a749c58bf223000d9ac2000eaa634c1988b18001cb51f0b48ba4b550b08004314e8aa80043f2e49e93328a09c2b4ecb8a0826e911bb041678220441, 0x430b2e6312100082c6122043e70a1694876cb29659bb726745d6a0285502cf22cb0004649f2328249916580041692d25257594001e3bc8376b240007519263964000242a29ec1721849e9412aa3eb05a0ea1e41e82dd8220, 0x83b3195aac654a72c78cc178245de42ca4a6962181323df0360028858400090c3e2e430a1f8043b2f25c51ba760a2a0b2b558c7815a000360ad1c628a0005c86127a5050fc02121514f61551f57990596138a590b2660cc4, 0x4c6f6a0e9fa58400090c3e4cc5c86127a5040115a39e374b096641550e7e4e5baf78245d05aca8570c1042c200030a632b558ca94e58f1982f048bbc84167d5652534b09ae1813236871e06c2b7c6a20e8bd259800141416, 0x81cb400043e8667e5ed1d53a2749c63d285a82cfdc403c7008ecbc97146c1698002430f9332c23825c86127a5048810f80479905a0ea1841e879e41ba760ab910b953e874619ad0000484b90c24f4a09611c275e72e199d2, 0x7c4704f73c482a6ea6307454b305330002e43093d2822430f9332c2382b415a39e3741d1c9cc19888626341550e7e4e5bad78072505c2d24200090c3e2e43093d282008709682d3396a3d4620b3f70a1e71d93c0f24209ec, 0x309331cb58c96d439f515a13a1041f43499800151184a65059f57b08051b91785eebd331f97b5054eaab498c465529c1982f20471ba17aa2d33000718e70e42b4000f60612663aaf68f839c368f11c99ba4cc001ec119, 0x566acc003d85547d55500082d074f5a0f43c885330002425c86127a5050fc021514ccf320b41d98cad5632a53973054cbc7416b0a1f20122eec5d79ba366704cd400788764e8c0a7a07a4cd00098ca9660bc74046ed53ac2, 0x468ff4cd000028484021eb82c7f0661f282707dce201364835c73953b2755cccdc1165c80043f0085c86121f4409e941121334708e1a66554accfe1eb3e4f25ce1d941ae389080079cacd59800402765e4b8a8146c0dd38c, 0x76c76ce588b4f50d0e81cd8805c8004dc79e9e8001c32e48810f99a186a091a1f58630dce599a00030e09c194428d00020f43c885108003865c9e71c244087c0a121402765ccc0a08222cdd2229b8755193e772a4ace09b2, 0x39b0c61baa44cc000e19727d2f3890804799058f519a1860dce6c3186ea90cd000008f300a43f402765ccc0a0826e9cb9bc38288d583953a2668001c30284861f80443e880e117279c669e64164cc884619bc806804ecbaf, 0x10fc021c30285c8cd1eb82c7f0f90f3738f71069bc72e5c80017238605090c3f79cfa4cd266402765cc88b375371cb9bc366705fa3954728e914a9702cff54d1ea06f046051cd3a30a2209df334001f48c37e88a609837, 0x1447456980035e6e959ad00001d1de3c1548acc0043186ea91550002e4484fe19a7e8f70799ea06e7ece6bb085a6bd523bc8626e9068000284861f8041866f1c6b973b66e8db0b3824e7111224388ed9cc9962f07650899a, 0x8834ea3cc7186d9d81cc3f70d1068002e44861f804028835e64165a630d051bc71ae5ced9af37504a003c8364f68883d33b2e65129c439b02e1a2031e283400416008f300a12187ef701b9cd554b41cbbb0430704fa395, 0x3be78216a660007521a1cd7788956dade0006bcd73e95b6001cf3b05a67511ca3a452051f4b971e6704d73c8772e555a08e17ab596c80018a0717dad60010fdeabf43b682a093d23c10d219a0b3f3101ed1cf5a6000b9121, 0x5b27008d3993788956fa0385502d083fd5c67a9f499e4ca491e41b2220f696f80082ab80f81f775ab8c001b2369085700001e30d2199f53f26b5ff2df0000109097241ab64ea22979cfa5330f33d4764dd39938903820ade, 0x41476c88ad379d004cf26539c7304ac40248b7d5d9110010ce0a9f75be0000226687ef55fa1db7a5049050c32425c906ad97187016f9d99bef3a064dd33c99501cdb85a6f0229248690cde41113f2441e591100104a1fa0a, 0x5c89080441a445e64163a88e51d01479cfa4f526606e735551d95666e9cb9c1772e555a06c17ab588880082c89559a18566000909d40290fc619bc3b2e35cbbaf374ab16f266000834b912187e0116ca667aae31fa1c0, 0x2430fd052213793648ccdb4264f88dcdd426001d79cb8690cd31a210004861f8047987500a20d1866f1cebbb75e76cdd1cb8250d11d9cd3b289506800242011e61d40290591021f505074e6a21554b41dda184f63ae6e20d, 0x426a0906a2043e4840243e4ccae4e08e99b822c3a28350ac60c4a915187e5ed4153a2748d71af7a50b5e720b3b2eadd19e981cffd08266000f0219a0b518a30001d54643ac74a831d20008c8143aaa3ded4333f29980020d, 0x3aa7526eb8c236769c5bcb3688d0002b93823a66e08b0e8a0d42b18312a4559bc039a7d5c63d236c769e72347467651a0003f2a31f3ab33a482e16ab3000f39f39d13a4f4a1b9da3b2e8d5980035e7f21028c000444b91c2, 0x30e7ed06800980f1d649bb116e426e1d52e400090c3f0085c8889c241a84d4123473aeedd7a2139698e209cd416e32159c0404eda152ca3c902c888002225c8e12135048351021f2430fc022664688d0002349b24640a4db, 0x732f38eca13000446603c72430fcb93ec3ab37045bc84a70f8763ed3a8f5c4520d8683c4e49ea426f39149d93c0e65ffaac856711118b04070a5098003e8ec2159b63a4f15098003a873512bbc782764789052ccf38cb178, 0x468001cf3b05b2780fdc34442002603c787c534dda9772083400213242445f69d47ae22a6043f0e8b25c6c3e4428361a2231e2668f53e9334000f5a017d2ed8f522100048488bed3a8f5e1f97287cfb0eacdc11684d009eb, 0x3822681bab07207441b800242445f6a3a3a9301e3bd71150fc0221333422e6e20d374e5ce089a442e38de3903d48d1332012e88a0ec837566734e8c28882ab0cd0001a4329beab30001c0d32660003a8d31a600009c1f17c, 0x3b2711cc99a000668909117da8e8ea4c078e22a1f80406e8343a3c8592e3529a5887cfb13721339b0d1118f140676de9c0b3b2711cc8370013003a08a778f04efa1300022cdd4dc41a834004c078efb5eb88a87ee39cb9bc, 0x868eaa602c682ca1d050ad09c668faa8a883101063c141a0020fc20434668004c04a44440012187e444450371d85c9f619a75e3c4e943306e000908372230fcb93ec3ab37045c3e334fb4ea3d70087aa0ec0340676de9c0b, 0x81a765118001e245d008455606e9e0a0b5950ae1820856000022bb04a2a195800006e4861f8044142b42743b427058cd223426000faa8a78288c0020a98cb0952951861304e22ca49692964b8c5546e8360bd55284c0043f, 0x1c0380005f19207c0f800760944e72bb0006e8360bd552acc000370088347891708a84e1f121876ac111bcc3a816d28a230010ec1b9174270f900c3f00888cfcbda82a7466338c7e8a94ea9c9982465e92a711c94d443fe, 0x45eb8ded22a220f201780022f0fd01c30388e310820d312679329cc8540381788e9833126324c82b07d5b1f705e00017ab609e8c4a102f000f30f83da3929b9c6bd23b60bc0001f01c0bdb000e00017c3802f05e0001385f, 0x6e44490c3f78eea83a1bc38222d424dc1d6fd1ee2394746cc0b2815487354caaa5566e8e8b9541a0001b80441a3c48b92187e11509c3e40288d01c3038884125a4a798e3159bc15766d81781479c764f03a485476de93fd, 0x87e885d839e43e880f0291868a1d431ce4142b4270b1880a4827a2f00031c630b11620020b03787e01109a8a4467d54cbab1868051180006e5460b43f87630d052034030561642f3e088c0015183f04e101ee4030bd09800, 0x242010ccc138406e8fcbc03826d00a38c3a8664004c682c4461f9fc514ead082307386660aa0a4048515c9c173676940a297cefd1e91d5332000c499e4cad81408002320526d9d49bafd08da1427c8500019936866400416, 0x9b70ae6e91b555034ba2286e2aa8001193c67a5d63d538eaa80003722283660cc498c88e0b12187e010ccc3487630d051bc3750548c8149b653cea1cc9bae321691b368931e039b3c68c00020d44c8b01b91198331263416, 0x2230fdd6a2f270290fe28a096fd1e02823ea12c0041f8407b8f843045e0001b91105e83660cc498d05942a832430fc0222345e8b113230554050de43b3ea82e1042d3f293215a23000444ea19e4ca73940c2d57261526119, 0x3a4fd1ee2394746cc0b04b0000109083722283660cc498d0fc0a1bc38212ccca827e88e51d2303320000d83c18e3200e0c55b6058d9bdc3786dc61c3f4124ec563024600001b91141b306624c682c664fc9f584066400416, 0x5e83660cc4506a166341644612cea189332828de4d923336e6e91b3b6f54e5c3450e0bc004162230fdfa21f44072d4131850eae45684e46f3650a19a4206640022306e44417a0d9833126312187e0100a1bc38212cccb95, 0x7ba4840007686ee39cf1cc107314441b92300bd4c9ff2300000243f2420dc17c1280ead5fe04b3d27682509e82a298f842f4206a87984c3320bc0000c07ab3ccc80003005c2604c000ad5fdc063e012c000372224861f804, 0x3c4228e61217bafe4fb23000082dc739e398739c78c2428eb9c89ca4460021dbf0372850000720590dc8c1e0428e61048374668e0491180010dcf008a73073090bdd7ea70a1420d3ce7edfe2140010b21da0041a000fa1cc, 0x384eed5980087b0f85128209c13d18a92556001181d787c2894104e09e8c5492aa00031c630ae504000ebc3d4128c0003c7823040aa9e3382ef5118000581c88c20b4468c21d9e03c482608c1017e8cd1c092230001119e0, 0x792fbc760eb3ec6c0e127a83d0b0f19b3736f94e42b30001d045bc79b873875bf55840000c0420840015d9f64df05d5d80083d06e0e1fd5760008c437417109df43b754f1c271bd79022d499cf720e54e71c34288810f8e9, 0x50429d58bd8576b09d78a7001065379ea83eaec004374167d9eec1c39c7ddc52147de22c5e9b0184754e11c34f4f96162a93c6ac5252b10004621ba0b8848c427c3b3c488d553be11cea9e3ab3576108a107438222d61214, 0x554000640c71582b00003c0364ec9d800230eaa1b8a771ce78e71c37e0308538002310dd05c4277d0edd53c73c488d550a777a6f4e0baf5767da0f41c3d4b80538002310dd05c3b88478911aaa556ef8473aa09e8c559a92, 0x78e2c045cdc9ba73dc8395716750f1cdf9c200475bdc367389feab1000005d79b9384fd00080038294c580b000029c8c3aa4170eddf2092762b0dc874790ebcdeaaa3c4e28e73f57e6568e11d57f0aac0038e73c738e196e, 0x3c6ab875cde544ab80011875429d55c4177910158acf55cef90a2ae000fd0dcb8c77c79d6780023029d55bbc566eaa20c40562f1c581cf3a2fd961001584000f39d1798e30d81fb792f88ec9b383cb080043b77c6e559800, 0x10a0ff42e85e8208c00039870dd50a7000461d50a7557105de440562acc00b8e73c74ce1bf87ee73c0080023029d55bbc566eaa20c40562f1c582c27eee55571d30020040011875429d55c4177910158bc716022dcab8b, 0x3fd0fc17bd74146f0f5c1c752470edc01556000690ca6feac4003c78850d0e79d677ae34e0aae00074c6108846c6e5edbed3607ecff902272f79f220f43caad558000a218d98aab00029c441ce3a87143b1187da30cdc918, 0x55c6e557000883100e7ab3000005c739e14e461fbaab556001c739e14e2204500178e309c7a3655630d363d83fee35e69b03786ce10c1b3d6aac0039e71c29d1b266468fd94b29771e3084408a002f1d559b955c0b0392b1, 0x117379511e3736b40de3ee372fc61f9c83fd0b16b00075e520ff26c8686e5680003c0ef9d52ae78eef6209c13c4ebca438a3fc9b21a1b959e001e39cf77a704882c2000228613f67eee3cf02b3416789573d14d8ab8003be, 0x51a3ae6f2a259e000eb26c8686e56d800002aad6b1e078e82cf3876883100583953a6f31c61b03f2f8d6c8003c0b59059e70ed105599d1798e30d81fb3f2f61e49b93b2fc60e20a5ac000f03aa55cf1ddf442584b3c583c8, 0x37276417915792104ff1ff3826c2073b972af6ce4115000731ee9213f6ff16b0004471022120b446001e3a233d078a094413c62c1d022300000555aae78e780ba228754b596cbbe884b3c583c872ae2c45ad04ca678f1adb, 0x824ab8e63c722a485fe1b08403ce0fae014c131d019922a000f49993320002509e332664000767147896c800002aad572cf446731cc3c741679c3b412116b588a8c33fcebce09bc72ae81499d552ea594d2d6000e85cc3c7, 0x72a3ad4ba96534b3c002ab002f1d572cf73088ce62d622a7a0aa841820abcde2de3843ae1640a7e480002115000aad6c80155cb3d119cc8244556f115000e61e38c33fcebc3a1c137822dcaba05267554ba96534b78003a1, 0x75ee5cff1c27d90d0dead6000aad119e022af1c3b44188022c584dc72aacd6780022aaac00bc711488ce62cf3d078a093a10ecb78459d99b937490ce07f8540d84201e6b805304c7406651180078ee7caac1082222ce0cdc, 0x772acdc5b903c6994cf4df5ac79ddf2db5a0a3475801000f1c5838b3c6e31e61b07fa7dded2053baebdea8eb5ac00155a233c0ea88a80178eb3d059e277d1096b2c29b822c3a3c8482ebdcb8b03ac709f58a259e001ca9c1, 0x738fc1cdacf3930b08c00011c2f545acf000778022ab000fca1e1bc446001e39cf1d6a5d4b1187eb0e4de1180004541794d412460001d73fee608a80078e00555915446780ba228754b3ce71d42301da20c401162c26e4dd, 0x3790e51884f2301d1d82d65b270ca8bb209a2a9692d60000f4062d25a4001c83f839eb64002d03fc70e1f8c37226e56b0002a2ec9042d0000005e3bc6382f103a08b760e39ca9189b937911aa255645417a0940c30e1b8bf, 0x41281861c37738b3e162d03863b1ebbdc3d4b6400118002f1de31c1788ec21e1bc87213d18ad63a87296c9d17ee70ca8bb25a0134552d25ac00000bc678e6f0e08747610b1d72d03fd0fc619b95b200000bc778c705e243c, 0x5b6001e380178c7056b2d974e461d82db3fe70c1788a1d882461c3e7b87709792f000f1c00bc6382b596cba77881d1d8398766b40470bd858a2cf2adb85103900a6c5b60021e2995b60008c3c7002f18e0874760aac8a82f, 0x73c7fd4cbaa5c6b78470bd5170ee16206124000e61ce486b8c003af448888ebadb0e88e1199d63747021bade416ef816072124248003af448888ebadb78e7051c2333ad0b5473b2766818022b4718e40e52275bc0013f9b8, 0x2ec4e008b730f1d0302f00875c4938c394f39eb0841d73708c00078e005d83c60e87048c2d65b24bd03a063940bc023db3fee30f93985a02385ec28124a2deac048763acd99bc7b2004001d675e889121d75b61d04938e, 0x3664600004f462b496b00040eec4e012f1170bca8bdd3627c96b2047e671a6e3d87927609780085ee61e3bdb390fcd1bbf28343acd989a5ac00103c2f730f1dc62b4394fcdeea0446e7c9f941a1d66cc4d12f00081c8bbaf, 0x5b63ae6e4de544b64003f579a4a96d80078e705023db83a720de38b7e477475bcd5b2000738c614a294001ca386e449780040e005e3951754e621791709a2a9d7c282304bce52e38786f21cad6874811edbf13e43ae0d89a, 0x40e005e3baf8501d0e088b3804bdee9b13d67ca10c201e6294262d97e6b7a6e2237e4a89ec3c94166f0ccc3b7367615a2d90013726f2a2544001e38eb5bcb780029752cb356f0000180f566acd0001d045bc7382b65cd999, 0x78f080799b25d8754e13905da001fa96979ae2df99dd5d80016c918002b9deeaec3627ac458f39b8bb5738007ec70ce13dd49cbb400076790b648c3c77bafc8f59f2593084d94158407f8fb43c5d8000e51c37f0b9c00118, 0x3e6088001c3722fa8ea2d90004616ca063fe0bc8c000230005e3ad95cebc8e51c325e7003a3c80ece3c881ce8787f9f6bec37ab64002e75b246000bc77ba7acf94215da6c43a3c80ec440d91f67e6f2df043c3ba52179000, 0x412f60ef38e37e120113e59b82609988b164028049cd388eb80480018c39c0b8180780f81381b19031c1c82e07e8260bc192c43f5ec1de71c6fcea89708ee35cb14d2665f4593fd08257c7c022107316634c73d5325d7ccb, 0x13e7720c00a044ff4f4b9d3e2aedd904311e958048000360f0628c7190979cb39104471ce13b322e5445493a2ec088001ad75f0d8e59d03c31081100007806c640c7794f966e1e926625845a41164028000c607806c640c7, 0x4bd0f9cc97d3507b4e237e81aee8f880a0003501c82e07e35c30875036320639de71c6fd04848832f607e9620127f4c8a6f3b8ff92f3967225707431d2401985900900031c0b81818c39d04bd8832779c71bf09005004bd4, 0x4e1c06b8611943481f82e0721200a1de79ce38049b179010c47bd44dc690c817a4126c8053d97cae29c7b94376260ae0e887c2c8be9a8240df87e96263a0280003e04e1c0650d20286c8ef3ce71c6c4dfa09090f65f29bb, 0x2c4c741d80007c09c6a83f18c31c150ca1a40600ba0915c6ee1e97d0acc75ac8fd1c0189a8b7e0766a03783b0000b81c80d1a40f4b105662a158000d70c21d40d8c818e480330b208e0003a8c91ce0600b8c60363206383e, 0x1d0cac1d8000540fc318510720b9ea31f674589ee1d53923d1dd32b08e5702b0007ecfe0e20470001d46483e04e1c0650d207e0b81c9de79c691c7009362f20c817a37e824240144bce59c895c1d011c1dc3e2fa6a1bf0fd, 0x6fc3f4b131d2402c82b40d40c7fdd980a0003180d83c18a31c641c9126ee9db2072745d82b0000ea3246a0d70720b81f8630a2779ea3ce012641c71b137e1201dc11732e90f68f82bf0354f18f0ac3f5ee1d5392ee82395c, 0x2c4089cfb997483e0af9ed63e489173ba7667a8048000ea3240c0171ce3181f0270e03286903f05c0e46b861036320639de79c6900a38e0126c5e408f086640bd1bf412121ea26e0140edc538f728fb8ae0e83770f8be9a8, 0x3031873b8e79c0504f9dc4de6c5e404311e6c92b3da7a69b8050001921d40b8181ce31c6303e04e1c0650d207e0e4170d70c2779c71bf79c824240142f4024d899079010c479a401427cee25687cf4cbe9a84dcdf9f78fd, 0x40e8b82b00039270a06bb340c1bc000c6036320638610a23141fbd41309785938f172bb87c39d290725d991781a81c2b0007e0e592f03b0000e41703f0c6145e738a732e90f68f82be910e204772c5707432b04400063817, 0x7a8e6dd1a04076ee8e4809000779c73ce41212004c210146c60cc203fa02400017030318739de412029ea38e37e051e404311e6c9374207f60881d856014000640c70ac2742b00007806c9a9de7a8e38df8567221bddd3b6, 0x860001e8d262e0ec0020137e01017a473da6d9ed85b3ac80e01c173de088001180027fc179bf412e71d70c386f0f61f2ab09c2b56c80979c330fa9eb43507c05000090051049de79ce38df80935e6e21ec3e826770dd9b1, 0x76275d19a381e2804113ce38a90dec3944ca6791021f38efb901ac9876fbc579f57b7074b29ef84283d0f0481321599635f0b41f43780a00031428af00de0001c0f50b4000068390b41580003b086c45bd07d0900001f179, 0x23d2e8d61260001529411e0006903d6162040005a0dade9a806f330bd83e80007c5c0378001901d43686d0000344085a000f1dd91b20ac001019c77b2120000c90ea64c1100023000405151754e61d99bf3800bc3a076, 0x3d01e87f4043daf8e101654929343e8816f4c444b22d6f0d784f87d0000f81c94313e0007519f12c0003788112c2184080013a2184300012e974d18981322ec4e8001aa9544c80018e318310980003554a89700024cb5096, 0x355c30b2000974d18981322ec5700012604c0980002e04c0980068423c1a88f0002a41a83500005c1a83500068c4c0991762a40001911e23c0006468c23c0001911e9746b0190000f09a08100017c64820040000e0394, 0x5c6150e2c3c486e50eb2032044e42426533c8810f9c7872158f7bee1610e8debf10fb00cdb4042e88a1643630406616c34110223c098b2172150000971722e40007034e2e40011630025d2e9a31302645d8970002b8590b2, 0x8742c02a0005c10545c80087882c90c3b5c06f60a88f000ea9cc001230ecce00741e2ec5e4151014f1c2a3dd3da1f61e1f45c10802a0003ac80dc6bf238e1f400151754e60009187667003a0f1410ec411076790238053c7]
private def c_0_3 : List Nat := [0x7ee4407a000382ebdeb9c3384f75cb24284107cd90f4000f1ce03c811e2e5649bd87e3a0003c80e8f1c939eb71ef74ea3f87da440debec11e00005118002f1ca8baa730ecce00747901d8788544a423d01c3f37a2e490c39, 0x44d9c81b441ea3e05187e0fed0c500430860001e8d262c280000c81401fc0007f0fc1703f0001901f83f0001ce1fc3f8001ce28c5180018a071828f80000f09b0f50004600080a0a83a1d73c73823d0939eb722f74ea3f6, 0x75e3a5118a00003cdef24e3841fc0000a87830c8c0010a83a1ce3ae1e854d3323424e7ac45391720f74ea1653a2fd86143a52e82902c3f87306c9d8ac3b87608e4027fcf44ba2280870a05793c0fc10c000c5038c1c3f000, 0x14150743ae7389991a0430581c9588a02427d0443dd08600045bd7386f74a59b18421fd76cdc1400007a3c81161500500178e10deb9c37ba6c61041f1e62826e2ed5d83add78430003cc05054386f7400bc749c1fd1021f, 0x7ba70c4504378ee44441d4878308ff1d675ef34de1b383628000054014460008e8738eb87a3c82a610dde9e5162e2ce8b9138649dee9b18270820f9f71411020b13c4164ec5607e086000f81b63f2eb8500001e8f208c001, 0x46000bc71463d1e40764167d9df4205c028c001c0362eba1041f417106201f71e800021854014005e3c3c3fcebc3a1c13786c5dec3984107cfb8a300010c2a00a002f74e18a03801d03b38f75e738ff43c1400002a00a, 0x2f1c51c3c3fcebc3a1c13806c61041f1e63f511aec1d6028001c3722f78ea0fd00028c2a2664680288c0010581c9588fd116700d8bae83e3cc3f9fb9b8471769d4146001f4391384470003c77901d9059f675d081700fd, 0x939f41d41fa000e11d572028c000740ecebc2a3c5140735c8b963841500016e728708500000e8ebc3b3c8002f1cdb2e08407d8219fe8786fdedc3b4847082d8c20a80005cc1637a10c000541407ac0500a00010c2a00a, 0x146f70b4bcd3fc30dc5b903747a576a783a86253299e1fa8911138c4228acba2286c608481abe58a2f08e1200fe0004b9202400003819c2400005711c2380006ab812380008c0bc1780000d8bc1780004c8983469746b118, 0x736ad0f41d881e8ed478f43e0721ed854000f1cd904c14a22e6e4dd5bc3adc5b907b8f34ee9e93789e0eb26c374bb05e1ce880b7c8e000398485f9c158285a45e000363081e3c1f364130528f3380614459962f01fe6e4dd, 0x1e8001cc1c0362ece1041f1e6158f722f0d30b92507f388e31eda614009160ca6c0fe001250f37b0f250026182d076019d60fe0000500178e150459c03630820f8f314a130d907f75f0b48e3de49cf61e48eb544665d038b, 0x854b28581338770adeda05390f682a00037e6f61d1330001d8050744d6ebdd8bc8730005e391c3ac906019e80f43f91743040682206c2b2402c21c922000011049dc37eecde2aca3cb0d890000879074df91c0010820f9b2, 0x3986c80a05600107dfd1fc3af0049b00080d034eb935000f1c009c0790b803a3af7621d8051aa3d8b28219223df0a85842b266f6e1d9c840af689a000014005e38540fe1d1e4076762ebc7a1f63f89ae108435c0488f7c30, 0x754e7a178043b86fded3b34dcf4c239cc08b0ade29e508e001cc3fc8206e0f439e2b8002179360ad080f613a80f041399430010bcf61fc3aee7a021b83acf1dd53b276677ce09bf3810ede09f52740002b4c037008dd83b9, 0x37f065d41d62be000118453aee791c23379900ceb22783a750e620937e9d1359430013026085600050e108562b875e0639e370f1dd53b23823c423bcc806758efbdc83a71d049bf7a70dde29d34d611c003c7764961299c1, 0x5c094c5cc1c3ae4d54440108e7bca18004708ce1784798cad5529d710615a0639e046a7153bc73821149014327457cb11c036cf3a021d67b90ece3acc7a47502380098ca942b3c773ce31d9bc5388f91ec2cc37458800209, 0x29e2a6b41657c003b30141d03b3b178ab28a1800730ea82a0013801d89a1e05c6f389a0000027003a3af790239cc054014f1c9a430286b24af9bd268001e3bc80141d1d7a088562c03b43f8707d6109223de57c00208, 0x730ea8f03ce3988d9c89d42f20009a398754150af9703c0b8de7176000f1ce0bb226850c45bb37301500542d22e820d51ec8546ccb138b2d4a8875bdc79a269362002e0000f19e980900d55c3c874814b5000392721f4162, 0x8745a80000a2f30b48b943116ecde397a764481043db72d0a9002043930d9ed1f72400000517985a45dd9801764820e442a818e2cf496a7507f4903da878814900004a6960d9402511031511a93de440e3bda7b8774bd000, 0x85a005e39b23210ac581d17b46ee1ac39374640001c87b46ed0220587f0f0eb990000f140517985a45ca188b766f1dc63db72caad0043c2d45ea1517d3642c20e42b40863c003b2716724be80040671df74dc2f4000f29dc, 0x87280cc78004108161543a8387dcbb00000282ce98767baf39559917425c00039172c7089a0000a802800b98268ecca19762f30b4b811778a6a8f612031e641d92088546461e205875070fb9200006e8ebc371866440000a, 0x42267c0014871a308ce0000a8f15d79342e064155ba175075deb82f384825364377e0734c980078a1521e1908370850543a8387e4c80000a8f75e2baf014f1cff3d7384521cb1d32ec63e159f7160745ed39b3ba6400042a, 0x5926f61e43f3fc64c001bf3ae0bcd3800114feca42880ae6900017832cf3a011d4511006061a93de67c4504182470939be8326001d797832c1500500178a4d0b8190326f38ea0a0374670cf88a384fc0ff0c332000112222, 0x77c795290000021d0e038c722029e3aab8388da16a23398ef921000718aace09a83b8e6d02a04878eb911a3600074cf3b8c446001fa1fe3790fcd40002401500500178eebcc808e380f203b0a04a6b80c99a434ef760e1ce, 0x78e64c3a08b9b83ac009c0382151213dd79cf9df49ba556ad14ba96366535cda9a8424d92100078e64c3a08b9b83ac009c0240150051d4722e313299e4850092942d3507720e4153fc8cd1c23e484000ea38c722738e6441, 0x1869ac003c738202a16c3c37863e0d9763eeeb5308003a8e44e71cc4a4acdc5a520000043a1c0718e44053c755695a16a6146c6f0c7c3a8367dd1b000878fd0ef26100088ce63be4ac001eebce7d2aacd9b8c8428a52a800, 0xa802800bc785a909379fe3789ae0a1ba3665d930bcd82a4a947800878fc0dd26f00070861242000004c987438022de39c1240150054dc1d69092a9d4722994cf2364a50b5309ba4d6f70d9aa38022fd19a3847c8d8001fe, 0x46c004c9874380f1ce09200a8029210077e0f70dd1b37bb08452138528e44e9c3b2762b07c0070007312b3be77aa8e00a0b3c71014a0002f06583a1c078e7f8de26b7af050dd1b37baf34e625600e67c0380046c64c3a120, 0x55c9b207a9c00064de3920378a3c00874380151eec1b366f354a3be398229eb9d652a00111970722e31f42863ca7e601294000a3d1b1930e815000bc77e0f70dd1b37bb084521381f0fd21d9d32400009d8ac1f03e00028f, 0x264c3a1c078e7042a00a240a54dd0c35385c1c62ab53703dd00922400000523651e01c900013261d14a9ba53830ce005478eefa162a73666aa141cc55cf39579d7538000e61f679c789570007d2f34e6092114a9c0008a, 0xa85e4c80ec398ef9dea0b3ef100900000a802800bc73261d0e088b3808d94780724030875aa252af74e625677cef607a0b3d3102011f93ef084038000021d0e008b78e6e9499bc86e82ddf1cc79caacf03a152a00003a8f, 0x4f09b003800002f1c038f479070045c2083e130528f3014481231ba7b1370759d575e641c597a73057ccc9918184800000178e01c7a3c83803ce0fc200a8029eec1e2410b530976320ec890000002f1c038f47907020fc20, 0x5469b207990000aacebba12400000087437422de39bc52630ce080a79a9b1cc3a17407f8f4c2d4f0a6e6ebbe108a9c2a000002f1c2a00784107c798f414a131e408b380481f23e97b8f366e4dd3a8948b4b96716984cc9ba, 0x32000119a38240f38ea3914ca6791f2360010fa1e8bf09c2b5c5a9752c640c98000180f5671900000043a1ba116f1ce08070146f061a930a86ce0b9b1241004c81e981e644f8a057b4a5d4b29a0a8000d71ea764644003a0, 0x51e00000bc70e822cdd0547e0f726e4dd366a3e6fbfd9c33882a00078e151ee1b30e822c009ba7e1370e080701464c9023636305d479e93b503e0c1913e2a3c003dc014e81c5b9b52ea58c84183e303c4928f00013856990, 0x790029e398f8742c14d80040676e0605751e000008543806fc3a39405eebdc6a8f3fc759cc05400016dfa28f0000042a3af72ce3547a933749ad363980a8001e2baf0ec50c501cd5260002a3af00e005ee1ea2be50e1b9ba, 0x54f0fd64a033b6a6e0620b3c10d14d8000027003a38d0a8e514e26c75e1d9e400737a4ec5629b39cf74ad1f436cea9f41ea54e000009c00e8ebc3b3c800e028453983fca3e1f9bd53625490a0b7e4fce212c25380003a3af, 0x880e81c5a24444b08034dc7c46c5078003a874ddf3ae2427d0453f67ee7814ba963910054d39b562001e2b963a6a9c0029b0e8a4dcb29c000150009c00e81d9ca29b878fd4e729b000004e007471aebdca0760a80294e1d6, 0x3227c491a057b50e8e7991000a6dc639178e70507a9c11615003801242ef9dea0b3cb101c5ac29b800c919b35289380180053822d4d85400e02800bc7878f71faa0f43ca9ce09b3562e45c61214acea9df3bd3d482cf2c0f, 0x56a994cf2bb00600124a4d576aec000d2194ded5d8005628161d3f339ead4002db75afcce7ab1000f1c0385441e02a1698f322f34de41b4c25da0e12a4c20000542d41ef1cde054002f352741b4c25da0e12a43c000e09b3, 0xf34c880341ef1cde1c1536150039213e8229c83e952906ceb3ae7d6720b492a8388780000378e70507a9c1161500380a0030b4c7a61322938ea4dc56a644003c738283d4e08b5361500380a72200e1698f32287a6e261, 0x882878e88b0716fccee97000083d4e29b0a801c00bc73826f0c880336648e0d9b13e905dd53be77a879611ea4167edc5c288347950039c006001df44041687800191006f1ce0a0f536151e6a1e77cef4e99d1716fccee803, 0x8005e8003c8116f1c760eb384a88be9e32e000045c2a31e5e8dd054000029e385453683c01baf78ae59c697031e644e88b0716794f19dd7b47e4fbc0000600215c3a40a6440000371aa6dcb3c541e15003bc754e82cb81f4, 0x368984000013806e935c362be83c0000a85a00c00bc779022ce00542fb0acc89c940a6e9c84364d6fbd1021f2bf3707497d000005e41c00065c1e297d40ae6ca99dd7505f40017a392744a9b8c2fa001c5bda3ca78cfc9f7, 0x854120d91ef0021503b1c7406820c782f870fc4ff1223a2735cc13a7c6488003c72fa7040542d0070acc89c940af68f8a0f0ec9850482f3fc488af9b441e0000542d78e5f4e099185681507876006725ed1f11869ac9115f, 0x6005e38747901d929a581610a9041c70b6e60af9bf34e0be06a8879411cf78470001d02a43c0150b401801384281fc2930b66fc2d8000150b40180178e5f5078b031e150911bf41250d358540005f5e380a85a00d078b0, 0x33e6da0205b00000c0542d3843b121054878005c8bc5526734dd4370b60002a43c0150b40180108e700dd4370b6709210ec722f14e684700015000c3c08e6ea1b9c00150b401bc72be704b83b28548202d8000a90f00542d, 0x87811e159c941016c8bc3049492c911431166ea1baa62be81075bef9b811c000070b7319528830150b48b8478568221824b730ea82a43c002700df874876aa1581220001521e00a85a00c038013847a8cb17811416cd391c, 0x274000038470a800c00bc7384ebc3a1c11d6488fa12152a4880008b545370e03be43cef4f1b8b7367455a1e70b7008d89fb792f61ed9d8244000fc9f77ca16c003aa731318fa1e054af38419cc0a80000180a002f1e16854, 0x18600c003c70020280380308e1509108a1d8309d79ea32c5e09d0761167026e3c543c28d058b08820040000708e1509108398a4500508a0063b1d79ea32c5e09d4cb78ef203b20b77d0d2211bd1610cc3b0003e87820219f, 0x981310fd85b8427de101ed851088e11c372ee54d99d17d01d8004c63d616c0039e77288cf3ab472a150004d988310058001006028d79b13f7086101f708e00003bdd014001119d3718795c5c0239e16c038000026e8dc437, 0x6ee150001e03ceff023800003300039cc9b2f75e72ab006781ce41201470529a5875ee5d15288384ff02580a000e31ce05472a81ce8ab484e028004d9883100580470a81d80380a71ce55559d171801c004418802c000856, 0x1d3371513f2792f60cc9bc716e6e1dab43b00280008b9b2006600070581c8e600a3e87ee1084771c3b516226362152100f31e82942607644087c74cdc544fc9e4bd83326f1c5b9b83aad0ec007000f91764dc0ec000690ca, 0x83e2909c1bc86f0ec7c143001102208019806ccfbc1e8386de18c344008121412a384f349d0000ad3026202358c85e67cca99a488001af3630820f9f71460026cbc538222c00cc0398485ee9b184107c798a50981d91021f, 0x989318b800a0b30de1420d2e0000009ae0ad302624c62430789d1bc8365c0000010150de1da092be000db82f186824050009b201de2ab975c0066022c44c00c0544188028deea819a04889d41b2866f0d741e00600210c1b, 0xad302621b737830e1fa0085050c8b9c22f0c68b817d3e416ce1c26842e55f91b32c4ac4ca0001ae350ca17d00014431b282e0000170392c645ca18002be006601707ba50ce61b327507a1102386830d0013a0000042b4c0, 0x2b09da855073655c88b980fd51021f1d2c6148cdc7e4660d7bc900e668ec04e718fccb293a0003140e30200e0026c80198001dd73c5506a140195f2746521bc3b4010a0a19173845e1fa97038600c0000150aa0ce0ab9, 0x5700ac0000c01a0fa5282b1e0564c23190560026c93a83c6b8d98f38422909c0f82740026c9c19807d89d1cc39c28e68122274000fb20b75d300e61ce387109e49e23b0e78d78a384107c79bad5687b8f838b81900cf48a3, 0x72b0cce78f000000d05bc575c0061d93a0e21c4000713ed064799ae0e200045cd9980f760f1cc39c6b8d9cd07e0540d512244087ce10e99bca8a7040a0829a9122220561c40003f0720b86b8c71903c0ac82b632ae8c3071, 0xa99a15f0009c91a9a34ba358ae800274540ac9590003506b82e054754c515d6a6564000981322eca80002749c8a18981322ec9d000054950a18000c61452c93a0010fd05bae0ad302621af98c7acfa3b9147109023f2, 0x9881c4db9bc1870fc51bdd836994cf1cc39c6ce214d024533ce1ccd228b7d023b975ae6c9522c44c78de6b605448c83880087e22e601f61e03ce0a4202b2730e70a39a0488518007e41d8ea959464880af959000574af95f, 0x2b2f70fb1ae1e600c003ce556e311ca3a7d26b8d98162b20011021f1d23a40020641202a6c9c1117301f822043e3a5510a3370e79dcaab408ad1f78f00010f85fa0473628c0000100682de2a85507364e0ab975c22c2b4c0, 0xe23c1ee22050a87d4888b9b23a66e4d0398488e1b9e384a88e09b083a6e61ba0b3ed0b20f0a355675dfe159001364d71b31e7084d80f0001364db9bc1870fcdc87100022e6c80198000d05bae78a1c40543b1e1370e70e9, 0x1173640085698131141a850e23c1ee22043e3a548cdc3993409115922932e66ccf1e0000019c0002a0e600711e0f711028543ea4445cd91d3372681cc24470dcf1597b0f26101b93c50ee0ec413f25640000338000541cc0, 0x38e5461824a496aa4360001e000c361c0003300160723986106c0cb0a86100003e19632c0003819632c000ea0703606c0000033010fa205225649f8942be6100003d1a4c38af8000720f89f93f00014462aeb2b2000019c0, 0x9a030c041d438a6e5ed87944200c001c03869acff39e3721e61a1d3798b4cc30001e000ce006c72e6110a3f03a66e5fa1840003c0019c00d8e5ce71d486efd0dc9840003c1d780317a1b0e008b003300e111730848a684dc, 0x980730018797b674cea43436e08dd7b943841e400001980730360793fc6ddd787900073017c3487ea18fd9f94150703c8000ad302624c60470d21fa874141b0000010ad302620033803c1d786c72e3dcc218698c45c91023, 0x314651069be40ae4dd6b9b25473cf1bcd5449ecc50008667dd6fc1c35e834004218366bcca00041480cde433232e68e79e33b62e9e698a000006601b7046ebdca1c2308002214404163dc000019806dc11baf3fc3c000001, 0x3a8e2800cc0398610619d841274e211c3314ebe16200850789cf40f42887906c003b6650ca0004084a90f00073c6d9079e93bb00506a1400100a069f041e00061a099805e0cb0a0384a0d428732e0628521383f83e0c5000, 0x39830d04a00732eacec20b3c4739e644232870cc521481e85000056981312631224a934a6a1940001e400cc039800c2b4c43a86106199498c48910cd24013512a1840013561742f83f080f7254000730e9c254420003c803, 0x4e4000381ac3580026022c44c98530800003300e19843983dc780790065e0cb1c231495141a852e08b1132614a8000e61ce503106202b9232964e7cdd23678de5b8b1746d1f42610013666da5900000de0b9439c950004c0, 0x52aa5400070342a5400116300600000d56d46000018022c6b06b116000b20ba944526a5000150526a4c0002a6a8a4c0013a210510a200021021cd18981322ec8400018c39c438870009c8ba97500009cba975000458d60d6, 0x526001499604c20009d1602c0000171602c000142a8398062530a2043ec615c9194b33748d93e42503d09000313301432853983dccf2654c2e78f3bcc7aa7e4fdc1c37c775d1bcb59073c8cbd2572a50c036352a98400097, 0x2703e12a00000200c3c984980730782141ee30d049c34a8ebe1628350aa190938a3b0f32071f93f7070df1dd727008e7ac8232f495ca615263e50900046a3e47c80007e3e47c80046a68d2e8d646a000aea9352600015335, 0x768850000019807307b8033b0e29cc9ce38a801e0c4175c8c427a233cb035d19c176e820268aa5a4848000019807307b8f01861e4018569886110a21298d09505a86782951e64213b0b7cdf1e5746610002093f27ee100a4, 0x71c6bc7a39376a720c5000006006600c336e3c1d7bc13fc45ce238a7b0ab8c2000006006601cc0f23c0618f7308849ce38c394800e99d4732eade29943147894fa1e866851dac0d3827a5d2879000e715a069726b58e084d, 0x314849d7bc145482d0a3c5388e648b9e23fce39e741636c610004c07287090a117428001c50143c4e39e71af3ec6a8398f48403cdc98a5098720eab9b7a66650a00036e6f21fa120000510493b158801ee95a732eacfb1e2, 0x4248a90a42586101d01a5187e6e03e87d0007f8e102f82ce5dee9b6428000c207902800c00cc07826dc051bc38284861bdd7e4f009d8ac3143a4ad1295667445e42c5b68149480035c6cc79c213f86280007902800c00984, 0x42430c9d8ac3b0569c52940006103c8140060066020b0fa944db80a37830deebf22762b0fb0e92b41cd288000f26103ec2c00688d358a04124ec5623947401d288000030960382c0e4945162260a888c0042c73805000cc0, 0x428e38361e03c4fe4948000f20500180198061094a0b4a2eba162944540c0022147bb0c0fb2084063d20fc2075b0e0fb830000a514e03041230c180007ba7d94da5e7481053613b1585694e000714f60ec29b000050db80a, 0x746fe4eb26c332771002518607814e2a67a6944001cc178051019bc75ea98001cc3c0fcde99d553800219c253ca94400079002760f40c371c3c1162260581c82a18400082c1807902800660212008f6dd7a2a78af74db1fc, 0x252610db80a37870461bf23b03a5d19dc7e62f07bc3339e4a400129006611d2251082825361840004a4c220b78a005d78794540c2603dd3ec3cd289c272efa0db251000ebc8b8010f28aa0fc20098294798141e800e603a4, 0x410ac4c20000604a5e638c0f205001801980eade09b70146f0e0a12186f75f92003146d8fd8e972b0b1598bc5b68145e0000f2050018019804a5e09b70146f0e0a12186fc8ec0e9746771f98bc5664a40007902800c00cc0, 0x308ebd152517baf39049e2186e90209d7308001e638c0287d8db0f471ce5dca9e23aae91d1bd23d2944000bc4160c094bcc7181e40a003003300db80a37870461bdd7e4628db0e971cf54f1399746105001e93c10b2058f7, 0xf2000018019801e40a030252e31e60bc4166110907d75e8a94e2144a27b117bdd14c0c00042f05e011039ec3543ce1004c14c4d4ccc123aee78dc3c77646c85300073245cf11fe71cf3a0b1b65380005e1290601e401801, 0x98c45e1282340081cd541387c7d8dec1e1467be0607d00082de2baf0610ec018019806fc3c9cc39ce28501e222f095cf2070f20001820b876825e29bf75e00c00cc0454e39cb9e2556709c5399748105119d738904de61ec, 0x5727051021f3ec62948b188326609d8ac00e1994db932caf31c61b60fa0003a8c80cc198000304170ec01801980ebde28790fa8a9fabdd3847d88b8f383280111c253b0e9020a3b3c01e40020b0ad302621cc39ce28501e2, 0x448889919990009ce109fd805070ee1840001f4e738a3c5300e620b0e6a6dec22043e2995513583c6b8799350006bc948f326a00142a8336c2f201a24444c8c9480036c6bdfe0bc00065212a0014c00142a83980051fabdd, 0x7267549a80000200c1820b8761e43ecc03864d4fb41e35c739c51e23983dd42a8341efc07c3cc8426ccfe919805070deb932caa5d4d1cf818eb4e32230002909c0f81f000000cc044087ce142c81e665fe41241e7a507800, 0x308e30e519441efc07c2008426ccfeba5769008f79e981e610001ae75d300ca02314c6aa1f1b33fa811d2c0284878cca0000060041820b8761e43e9ce71478a601cc26a7da0f1ae30888cca425046298d543e7e06ccde919, 0x4170ec01cc00fa730e738a3c44d5d71840e6a6dec22043ee30531ca5547091340f3330489f1e94d4ae4e08604c21f40005c0c01800005c3583582e0004164d5d70030020c21d8790fa739c51e29807307ba855067da0f1ae, 0x73009ab8a7e0789570f73086fcdc3ae87c8190240d3b883cca13500082dcf2aa40d094c20003ec824e701479c704d99e2556f9a108e9452955ea9bf082e54eba3052ca5e1f19026a0020c9ae1e6298000010f2a1541830, 0x37ea44e61ce308e28f11350001f50580375c650f12ab714e65c61c43280003e8304170ed030019804d5ee21f4401e5048a63eca1541bce808e78e61993700221f20f40877206994000004180794170ec3ea0914c7d942a83, 0x98131105c3b0f2a0d4287d412298fb13598c6b82cbdc8588810fa063086fcdc43e4086520240d3327705fc120f2000f12ab714e65c61c432800148aaa39c789c51840001f40087950aa0c1820b87600e601357b88810f994, 0x28610000569813126311424332cb80000610ec008030f2eade0c370fb3021fa1842af760f1cc50c6b87ba8746213c5684e5244d4002855068250082f0086e1cf1d93aee282096842103a0397832c5c03e80006000c00856, 0x3d808dfa1ac3845c00003087600401879756f061b87d9806110a9ac7baa18d60000610ecf3c0e00200c3cbab7830dc3ecc042a7e5ee9d37e88810f9ac0aefecf49ac001039d7a244441d141a856466b00041d7b7084e99b3, 0x2eade087d9803de20a0f85879d2a3cc3a6744ad0147267050a800882709ee0f31f1084d99fd3de465cd2b33c6f2d078003f83e07c00086eead001ac00000401879756f04184370fb3021d9352e06110abdd83c3cce61d3, 0x430950238001ef0856fbcc37a74ce895a726860000ac276730f00147eb01d5ca2043e7618c38a33019803a1500000c180792e06b000bab7830dc3ecc042a7300a3f5382709e042c4a811c238000601e61b9701584ec019ac, 0x981312631ae24f079cf1af2e0000008030f2eade083086e1f542a830ad3026217035811e631ae0b2f720f42c44087cd79e73f6a45e61d308e0001807986e5c05613b0066b000bab7821f542a8398011d0ac41047094f3b9c, 0x2f05d5c370fa11cb84c042a3cc7c4213667f48c81429e73107c415670b1e59d33caf31078000060c03c9ac002f05d5c370fa11cb8285507301ee41e44087ce142c3f679e07c0e3da761ffa15000665fe0413b079c00056, 0x45889892ab9630a04cc06600e79c00285507301fc8f32d0f711222244087d91a150005c142a83980e70948f81e6f720f22043e6d8fda9184a730948007385c2604217988840a3f57bae38d9a2043e4a4948000060c03c9ac, 0x7e87e4e1a2043e70a0140f3c6794ccc12006000008300061e5e0bab86e1f4239709806b107c30252761c52151f1084f3a7b3667f4f7cdc0290b0e6286566795e59290003e05613b2e0a1541cc07b90791021f3da79dcf40f, 0xa2bcc948000703a8720e4000034410820003a8410820000c0238791a2000288636661e40003907c5282380007c0c01800007034418000003300018300f2eade0c37506a143e8472e04a61d9353087edee9cc3a6a187b823, 0x2882a1d4153f23c1da20385b0b0e19f085e3c00043f415054fc8031e080e16c2c40e3c0001f9232eb1cd1f739e78cc0b8b75c6d0780000070f0009022726dc783c645889868854104390af92911a3440000d11a234000c5, 0x1607bdf8b9b3a8775c54044e701cba228302610000d2194dd0c080029480c244393ee5c000117860544d518f3ee528000031e0f19d7c3c003300e11fe87e82a1d4153f2f150a26533c4909a8000070f000cc036e84a1fcd9, 0x44c8b21e4c078a700db3dd4ca678921843230e8e295140e82902b8a09049a1fbad3de3d139c073ad010ba228302120000f000330001bc678a6d9eea6533c490e03af26a45d1322c8785c21041c3d8829029268610e60d9c7, 0x3602c1ce1530900002413500215a604c442f328783af22e00e1e06c3230e90520587eeb4811392253389338d3ac7760312600081dd78019808810f92524c3d0e29f59a0f04930000a218d971260003c1d793522e00401bc6, 0x40a6f5cdbb53ba800a442516000001bc675e3461e001783106204d9372834583c51e0814a99dd7502c00038b736744e4b961e00006884882c12000003878004783af78c4d48b84824c7e5464208387d4f620a40af061ccd9, 0x200de322645830018054180000720c118039a208c0000394548e61cc000a18981322ec72800078300600001c830472c421820011a85c1ca394001181823040001b1823040000378cebc68c3c0033005813c78b108e020d, 0x1a200e1e001980f14720ff4108161d4153fa7dca518f8730a4e11c32c454893000006f19e29c075f084240d18780066039b76aeb5000e682a7de1cc294063fc001dc3ba52201c303de398000c618e2407200007e3fc60800, 0x31f0e6149c2386588a9135000ebc240d10070f1e09b978a3c07800075f084240d10070f09313c783364dca581e0498000f0736eb4a9b8c738ea0e89dd7e65e8e518f1e000104205875054781f72d5099ce2001e0001d7c21, 0x1a8098130000b80d81b0000300d81b0001260540a80002e0540a8002305e8718e3000358bd0001ca4108200007e410820008426f42193382a7de1cbac40650c003af84234401c3c0033007813c1fe82102c3a82a7f4fb94a, 0x200de3226458ebe108481584ec68c3c0fc2c060129182498af84726a50de293c783364c29b24a7054a120a40a4121c8e302a0d81334e302610ac35202a000c91582b0000d1a5d1ac648000d73246100015d4ee60400018, 0x4c3c0578ff4108161d4154627f4a518f8730a4e11c32c45480a80002a00401bc644c8b1d7c210903461e4c0286f14588af874f0620a059b22084a4274b06c87a0544006c4b6b9c1cc09a013fb6105d01300018e27013000, 0x372615ce16a0fc7b8a8a344ccd883f0008407b5eea6533d009fd974450dc43f0002782bc3f0540000981b43a75a8141b0008427de0aa05254e6cee1e38067bcd9b9a06c0021c9bc406eb01300084234401c3c003301d7815, 0x3b9366019b3138002108038783442401506c1fa168ac27600660054850800411f7841054f6bdd3865444e12a2a70384100009a2a96b09c0010e4a79bc10400001c2d0902b09d801980f121d3ad4588990242c0a90a1e0022, 0x3826f8da43a3f27dde10360001205613b1a200e1e0019810840a8363826f80a43a82a7dc1314f7590b42a1ee3870b217a0002a0000ac2109034401c3c06c1f84142c4002720a9f78726f26cbac76a7b81b000408879cdbb5, 0x6099e33af0900547c42083e2b09dc3c0033007805478a6d9eea6533c490e117045eeb41b0000900547c42083e00e1e0360fc098fbc3a75a814130000070f00a8481f107e100360fc7e4fbc2c872800f81bc76b3643f000, 0x1382700002e2c8270001501042080002a6ac208001d73bcff2039ec0fc0021e3b040c1200043c78c6e01b000006004050c378c6e0130000070f068815186054000480064ec560151f1080130363683d1e2cd90a8f040a800, 0x1341c53933c2745e607e00005401801370ec0ff95106ca1541a384673021d84885845d0417d0fce393299e47c4955c9c1104270580480008d4580b00000fc808b00005744e09c0000a99b09c0005f5040821382080013a]
private def c_0_4 : List Nat := [0x54134370060042b4c09880d8dc233470a0d428a67607fd0b82399444a6704815e7d43f1c12320513299e47c8810fa326302c54588d0760c0238c006000028863652300000611ae478588007881f8e6bcc556795d387e, 0x75c8190242b09e8c5490360000c21f43d3760526c81505e6f60982686e00c00cc03eb0841b1c385a709ee1ef768edd650360006ec0a4d937a00d1b83685a0ec92bb77b87bc1b000416b2a16917076001031c5738e28f0836, 0x4346c60103b00000e16bb087b0f82728286e006600a3408e6e159dc718e9423c2a090f156503b39aed4e126f07600141a85572120240002fa2084e0b009000027a3152411c0003087b0f82701505ea08130033766f41b3c2, 0x81c7d512222842f3015a7c366735643dc79e3a418000716e6d014293ea745e608d000aacee3a7104001033ae7387d40495338680a1804f0000d81843d87c1380a82f50504c13437006ec0df83b75ce70faaab3c277210ba3, 0x600000180102a0c10480405e6e1d83c63fe804dba9922f0be1d8367f8f30eb89271ca7c0a8003ea8bc1b00002a00c00cc004d0dc1802f87b04e1f28209c0d81da0609e6fde33c4506a1423bc31042345fc0b8248082442c, 0x3847a8c8bdd79a994cf124506a141b28f8365d8fb92a8380ec00224444c941b00000215a604c402b3180183087834493c3f7610b4d7a033847a9eebcd4ca679479db248269cd0300000042b4c09880566300305e6e0ffbb0, 0x4f31dd86605400001883101060030000066005698800c0acc60600ed0482686e165d7c2d51ca0d428a635c818e1c3d87cf721601444087cfa9c1522470278010000042b4c09880566300387849dd842d31e6bcbc196, 0x2324f8e84128847842a00087c1520939c146150001dc3c2e6dd72040a800000a1f44072d489c3760e787b8573c813c000010824649f1d082453e211e108e00000c258848010642f8668101d8001584ec1303000082c2a026, 0x382ae51306054422de522c39670d40c0c10484a0eb9383c749463ad3dc20800001382760f43d87dc6f20f1b1726749d6c413c27da2143a3c880a060820007a5352610c01800000198072c209b805e824dfc3d8630f82a1bb, 0x4e67e0d99fd4f653dd6119028fee6e9e13867986fc423990e61d42b40413c0000150aa0e601cb08e7055c8e909e89841060366f2823800003300e58471d2ae4e084150aa0d130540c10482b8827a6208000019803a541a85, 0x11a001cdb8b38c2080026a3d27055ca611f2a4c3000098015c27b8e73c70c278000029e02bc1208e1066004f7b86dc619d84250fe6c919028965051c39ba1cd39c1635ea2606ab63cc13c000014f1048238419806b879bfa, 0x3321800000108e77d42a83980790f486011a3dc8c81427ceb1ee3c34ca678e18ba458898e340d2e88a1b884f00000542a8308e13cf21e90c0465d608211af70d71b57f611c00001506a14300143c9300051b73b70e6191cc, 0x7870cd3299e3867866ea2c44c798399f57d100046bcb3dd034ba2286e203c0000108e77e204421ee13e601ae1e67d53dc215446ccfecd9234e688dbc33c3375e60df8722345d3da3cc8080780f000718e880f11a0011021f, 0x816e9d1e2ea38c8b11319e246d80f708c0410084e2cd024048000270be0480900007a3498909c00039c4608c000465cd0821240001c95b11a000008473bf102210f709f30007bdc0146de1c9bc4153648c8144b2469cd11b, 0x54d5c4e0002742484900005c59c49000230230460000362f84600001a1c43c0001d41e03880000330141a85332504299df882181112247b8028dba6c866828951dd37d0fdc5a82276878492b9056099d707174676164068, 0x1382300000d0721602c00000211cefcc0506a143000f4191047e04f444890cc88d0a60d8708cf0246b8799f88427d4fe4012e88a1aea260f0564e1bb03c47388d38a382ae4159b0206eb9a208c124270158002a02704e000, 0x448888ef84f0c003d064410563687903611a1604601423470c51a283c4d71d822601e001d309c44c9b5ae0a300031428af1138000008fc4187055c88c13828c460002ba28c51800054cdc5180046a4184e0000023f106092, 0x44c2c5ae37128806427858822064000933245142c0004e45cc2780003213c0c8000c8d1427800003300cf2652e88a1469d006c8b11337108e000e1bb01ee7301b00023246889ac82e88a1b1a8d4640ac0000150aa0e60047, 0x14c0000d90c14c0004c8bb1460013299e51b045579d4502f545884f67c16051b5c09e000468a31460001e10b1460010e08d0002742784f00009cbb84f0000066001433c9948ca8550672d1021f3a08ca2144006cc609e22c, 0x344298000013860d9d820c399104f11ce55e13c0005f0e00cc1980000203c8c81408f3013299e05670c0c84f06cec1061cc882788e72af0320026026533ca3542a2c44c13d641e82eaf54a235c69a29858b3e09e000518a6, 0x1302645d8850000602204400028c3106200006c8706200025c0d01a0003200d83c03431c630630a22146b0c443a1892d0d31b837a0881a000178578af00002d730af0001784c8bb0bc000638c80bc1780017a14c29800070, 0x6800000c0f066050cf26523336557c0a3a8a05ea8b103e2999f0af0344c05b8625b8b84223ac10e83049046068266159ce0340002f09913200005ae8132000548340680000b8340680004288710e0003234810e000439a3, 0x4ca67815cd950aa0de69ae1e613d162260347a14ac0e7f8f54ba8343d8750233b40c49e4073605422c42233e0ce1f00d0002301f03e0000362e03e000016b74338001a839c338620000f46931008c0002e0340680007387c, 0x7580da2100e1628b1132d467c11019c112d1029c51f5594751edc0e5565a80d000066b20f429581c5d41a18063817033ae1066000468670ce0001e10d0ce0000d9310b80011a85c1ba0d00000f980050e1c0f0320cc8c847, 0x8066cc23800002a0d4281a119300e18f785510a202b906c8b11328101f03ce0968814e29651b181caad504394046f21d41c83c7e81980000203d42a839813648c8144ca678e1c0f05611c0c81a3968810f9d04643de20318, 0x5a8cf8199e881cb282039376aad0e43cc36c7d5ec3e23b26ce1cc1e3780cc001e885422d514de9c011dec3e23b21f0d984087209a0184210eb892b8990800000d937132000738a810e0000c0400800001e12d0f8000face2, 0x35c3ccd9c213d81004598a506a144642a08e6f1593f0736eb4ec9fa838768c82a20c4100004398286e023800726ed4e40400000066019e034ae532a8350a2301b22c44cd801028101e70e079c13968810fa323303de20442, 0x5187e50b07c001300d71b33143ce10be67ba8a47480a3b2fc03100000302903a4a496711e89cb1ef1022125708000141a850342315c80f980994cf1c306d03d162266c0a041003379af44f440e7aa1007b9cc066000009c1, 0x147660c80a00000541a85119301e740f7ac629039f239700e054408847843e000002a0d4288c9801003e3ce81ef58c51f239700e204423c210000001506a14464c03d018a01bcd3968810f8f7881109489f539af60ecbdd, 0x3968810f8e91ef10948bf2854a80d8a027470e8f284000000541a851193002007c0145a2052073d892925bcc556f74c53cd3963de204424ae02800001506a14464c03d0f55c63cc3968810f8e9881109489f536cf99ee9b3, 0x72c734198000e03286901a0340001f0272f8699bb01a0000066028350a03c0d2b91180cc0540e08103dc73d646899916226396d8a204420447860500a0000040781a06602a0728350a230e0cc03d0aacb440a7ba7b4c53cd, 0x71c6bdcecc00828ec2007c558e29db1c44748e5dd01641c6d9fa9d6086b7dd19dd02c00000b9636d085f41f80f800000cc00828ed563ce71c6bc7bc408840cdc51cd72c838db4397eb085f41d64147f60a8400006c4e03c9, 0x519055f44165044ecad0b0000005fabce71c6bca61f882a3de1ca0a150001e9bf23b6298003ce71c6bc458ed3623d2100f30ec1d80042183e7f04c80079ce38d7b9d9801051d8161163b4d88f483f0807987602c00000bce, 0x160ed9ca0b7178838db25e7ea2cdf41d81e6531fd9e64ea774fb43a160001dd3963882dc0038e79ce743b3b67282a1073ba72c710580000021d9ca1df79ce38d7bf54d8758530a81606c8884157a87745400079ce38d7aec, 0x5222e00000a4588980d0b00000040539d980f39c722c44c6bc0d01616072d1d8b87f90485e28c3d2eea069f002c000008b83cc7a620bd33c2742210b800000606bd43a4a7a209e43c31085c000002f39c71af132059ce876, 0x8726ec5c0000303500f01e000350738650ca00000cc03963de153bb885101ce9f54c70ac3c0543b269dec38c39a2c0004398748083c000980880052341602e00d0781b02ecaca790340001e8d261a2ec004c043e8806593f, 0xa8830f21d088215de92a2794788ba2281170adb0bb60ca0793440b388721c9bcb3641500000198072e214401eeb21cebbb458898580b87f8150d7bdd0a800000c2a7765d11436130a1940f3b64d0b29cdc2b774748d3bf3, 0x396e742a0411603de204428542e21587837069c17c337748102a00000298d383cc39a2e00000173a105dda0c3c874220bd24f4f29e788b76ce8ce22584a66c9dd40b7fc69c993dd8567d858000002eed1322c98072dceac8, 0xe01c001f036cee85f0003ba7705684e83a869460b8000005ddcc0396e742a1e8556f74d7899160830f21d08829e9f908b7463d0dd9f6874150000011ef0a85839b8566c8e93cb160000008783dc749e58b0000005ddcc0, 0x3d2741e51f80ae8a0ba22298072cf344144c8b10fa203d0aad15bcf7bafc8d78b88750ccfb1d61e90820cbad14a1305f41d2762b10d04200e990818210cccfd5f2c50a42d03004200040c10b3f57cb155e8b40cc000cc066, 0x75b0ac7a1f60cc001c51e28570e8991bb816e4ce4066000a8845bb673a15d1417488240c2933f39a711dd1a77ba6d83341d868758290007ba180ad0ac5049b20cc3a3ec1980001b25c180000c90eaf4de798e0a400000b9d, 0x3cc7a42b8421ef0aa1587837069c17c337748100d000002e742a1e90ae8a0ba4c039679a20bbb44c8b0e82a279422cfc0427a4149b086503c198dc1a705f0cddd1944090ac210007a4a8845bb6776f75f91af0cc71205a68, 0x36c701061e6716e8cf43cc178744efc420a80002939b716721cb1c036ce8de61e80a40004cb9d1e86c8d8bfb76ce51362104001480000173a6e017a0937f0f61f3ba376811cdbad3cc1080000102c029cecc0396069dd854, 0xa81982901e774058003dd36c700d789944c8b021b8b746f01641e83c42f21d174450829b0bf20ca0793701e0006c821bfb3ac10c000013d27742b9df3ad0cc330000026bc4cb9d3cc149dd1b60a86c821bfb3ac15000001, 0x1540c5e60520f43f9f70ce312150328520009c83286500009cbd8650004582a054000355b5854000770ec38b74671845a7a0a4000073604d019421800390f6d0201e00015cba2286e20680000a73a0580d397084f75fa9af, 0x73a6bc4c8b0418790e81f8882a8845bb6035036061ee7f6f2d464204447da1d01e77410c1019802705a0e9d60260020640d404a8845933504e8c291d42cafb89dac45f004c2a035026000428540a80003234b0a800206202, 0x4ca679dd9243961091322c73a04c1a81a3c82c07bc1b85476e0f0527370acdd9fa83804c000014041e20e1fa0a400000c0d804078f20b01ef06e151db0f1078fd035001032009ee03c00000cc04ca679dd9243961091322c, 0x3d2f28f72a2116798d7a8c8407da1d0783ba808fc41d7dc811411dc276ee9e60bc266891113935ae59424ac40920000b84909200000cc039679a209e975b0ac7b9d07946c8fc05235e7d87a0540010720f1dd0a400000cc0, 0x24872c9f2323aa7408d39a2360680714f8843de6e9e1726e947213281b0acf300a0000040539d9800593299e386eed16226084490e5a2043e04cf31e988206a06054086080c4a32330f28f70490a47e07b87802600000b9d, 0x3f0738f13ca842e508d1b075ce58d54084105f5dcb204b094c81821682b682e0444a014d3cae401caa40980e000234098130000f0848130001780700e00002d7480e0000066000a73a04e6c9190289653299e386eed16226, 0x7d2f74fc1b8867050dd842000004f49e6411030330577b8fd4fc1f155669c4cbe7568068000013be414b3057643030be816000006601483d2798051c232c5e13299e2480d9cf3b009e198ba228398a19122220b2f72208f3, 0x288a9cb81a0863dcef81609215dfd0541e81d9e000e0003243a9970a80000080a4540526014838477d560577f504939c0c0ec7bc503e84bc1240042a856820218000027a4f30fc02c069d6c2b084068000010283d2209f6, 0x3d2f38200993c21da090a01507350739605800000cc0014708071c372e8a80a1483d2798efaac0aefea093ce0ec2812f396166838ee43a0920007b82c0e4dd4160000ae5d11437303400000cc02907a4f300a384658bc00e, 0x7f6fe8b48490013013299e2480b000001980520051c23cc7a4071c34689980a22a72e8b11301a79c0b04c87c0ec7e0503dc3fc776199df5590492f00e000004072344cd300051c2386e5d16226058126211483cd10515014, 0xa815cef81a084170ff205866108003dc7ea7c5559a7796ad02e000002831cdc2b084108002344cc0680d00000202a601c20588a80a1483c8038cb17879cf51e98491321f0b496552e67c54076198550dc0540008a9ea3d3, 0x840000080e980520051c232c5e1061e41f8109cb9c302ce79d84410ae788e711a7a0f3de4a9752c440fb3b90a8814c83dc3f106c2cc218284d80b000866758ebbdc8387c42a000003300a41e4418038051c24588981622a, 0x840b11501401c520cb178034f39ea3d30922654ba962d267c540761986e0aa01a000004054c03841081622a0288991601601c5202b9df8843de2001a0870a90439b1e87d6109ef364fa1e59d10340000b4c00147081b397, 0x2f010dfd99f06e0dc00001058f384c84002877c544428806e01ba0e3c2819ce0370010581bc3f868a1d2da0a15a138fa99a06e000054c03841081622a79c264073d4034520a61697b87f8531db4d70fd0484300002a601c2, 0x4588981601445406935037080105fd9e87f810cfe3e97ba7c4fe9b83b2e6e1f1bb828038000141e83cdcdb8b7d2ad05e043000004cb178448888ef974450c807b97d8548d133373080000054c03841081622a02c038a4196, 0x55e10c0000a01d300e100f79a6b80d037386102151ef7f411ced4153702660e0420007307b840000f34d7014366629fd3e67ce1284f29752ca601b8007f66d4f8b9b034000009b53e27e9d6816001300051c22900380b042, 0x36662821be67baf9ceb82f52ea590494d0320013299e51a10c0000101403a601c201ef340b1ae1e6a154181a06e70c27842418230fc4d922626610843856821da1ec76e11cdc02f37e0dc0041b87476823800399104f11ce, 0x380026000a384038078197ac70ccf26532c5e02484309e15136a79138124000381d436c2a0001a43281e84f09e00006b106f21ec2780006e27d088490000f81b8370000e066837000028074c038403de681606e5d114019, 0x1e6065eb1c373c058248423f10849c0a4132069fd09e582994cb1784222700e27900a1183394400a0001c82e0380f8138630a23140d80d1aa3481e8c618e0fc151c220058deb3032de70d982f121c2453f3101120b53e945, 0x37a02800001980028e100e506a1407bcd35c0580cbd633c70dcf2260920682108c3f04644cbfa00a0702182d6b814cbf2977b476a0a41b370014000582880b400034038070000e51523780e00000203a6000a38403de69ae, 0xaf1d29a58382072013ce36470e00c0d3c84ca1504005a000009eb81a4ca061e48543dcfa01c00075c178194610f8dd81a0000bd048190010360613201e0002b4c0988016634160d80380000386682a1f830076015debbe, 0x4b0704e5a2043f1087bc4039b0a89942b3a4f2cd90491f25d42892b0628c9f104900045828851000355b6851000580210460628c9f1049000540230460000a9ac0460002b821042000355c28420005e0cb17d6400d000001, 0x3469746b05f0000f05a85c00017c648240480001e07523a160000013be792204421ee9a802bc74a6961112243806c47a02d492934f5a288544ca15834774b2a049e1718734e8bcb3f47e5270490a6000009e879879164253, 0xeece01b177cff4f440017c7e4fdc2b0480000080578e94d2c1df4489a8f20f788510029836760a2d67b8e72e8d1330582e88a1101c26ceee8110244ce9e434959812170f085f02604c0005f0c617c000d56aa18c00098, 0xa67642c053000004c7991418160000017fa7f2003e81faaac961cd7e6ef8de853000788fb3fe7fa6c81200000277c02bc711604d511107966c84c82d3d6090e10593d414dd839730c95809800116a88d8a4e7fb3766f853, 0x509a40e96c20ec25b913d0e20e9e409001a0002e05d0ba0002eb4c0ba0012e8d60b8000009df00a04dde3c72f0658e10a033e090298587b87e0f7c2a0a6000ff26b0b00bd04858000ec0e100578e265e50593d4440ff26b, 0x7e24cc1400055669d5a01d0000051417476ceecef805778f1d29a58728f705b9f834f10a153f5264994cf1896c640da09304ae2013c85d01a0340009d01a034000c707e0f46280d01a0000603e0520f00685049e1dd0d9c0, 0x5ae69cda1fa1ea1121cc1d4aeb844386004c098003947148810fa3259011814829000574148290000a99c029000005db3bb3be015de3c74a6960d93cb220034e942b2640741438a3d0f4a059c803a00002c3a592fc8ea276, 0x87e81099bba074000008130a6ed9dd9df00aef11122478e0744cbca492934883cb052099ee0b73f469cda1337eaf6cea026000005e52282e8015e3a534b077d1122444087ce82328850a98e1cd26440d640214ed0ada1bfd, 0x4c0001538404c000009df00a04dde3c74a6960078260480900000100af1d2c25301e04c29bb677677dde222448098eb26c0750ad06442594ee8d39b6060f6ce69d17280a4583ca04c00000bbb78e94d2c13285483051433, 0x3b60345800d000015e39c1468998f5b671e8088fe3b6732280f09cd7980880001300af1c121c33d63d04c9fc0627b4d9399796441e99743d0b20130290ca1441200012e0a4148000e069414800450b202102604c0002e026, 0x1ef1081142a7604c81a42b76cb29dd1a736d0e4ed9bb01a26524a4d04cfd53299e6f0034000013828810f9d20924adf9a703120980000100af1ce08243be7907b97445004dde26a884089d82244450a81a3b6594ee8d3c39, 0xaf1ce09c33a8161ca3dc116099511107967e8f8c2b04c00000a6a3c80d215026000005e39c13be3dd061e488278905bbe026739e7bd0220088003dd72e69c09800002015e3a534b0705141743be88912013048ef1351e4, 0x8380a4003be774b281300001a015e39c138408813013386ec02c0290b204c0000578e704099c034eb80503cb838750882c937afc414800002014069c2044f1ce09df444891df13404cfa5ee9d705e971181bb04c000009c2, 0x418790e842b7940741d1d603a0000080501af1ce0bbb052ed8efbbc4a6960da3cb838440e92c937b0ac144397e24c8e438a3c902cf4028000f75e39c176ce505b9d40526d1e5c1c220b24debf105200000be87b64ccde9fa, 0x277c02bbc01af1ce0bbb76c098d3bdd03a7884ab8a03a0000080d00af1ce0bbb3beef1db02634ef7529a580500a40ec428550e4581323770ae0e1fa83c9b0ed8308009800e80000201406bc7382eecefbbc76c098d3829, 0x77c83131c408722c0181db8009801d00000277dd81c077cf1ce0b963a80a8eb26c0746ea15a0c3a30e5e5bd03b66c8fc9e88000d0000017b8fc0dd0283770ea0e1fa054000008283770ea0e1fa05200000c398367e014000, 0x75404c7b82241830a209ce03a00002bc7034704068137ba70c0e8344aceece001300004c0680578e069ee9c303a0a41a41e0740d00000d3ac9b00cbdd07470dd803a000005361d602603402bc738277dee9c303a0e8e042b, 0x7540880000178e705ee9df754074f31e988219a0f0291ee789059ce3f0f3de4bbe714440d81c07ef084e1859776074000013beea9e39c17ba04c41cc503a0a60f1d67ae45266ccf480751c8bf87da6f4883ec03a000009df, 0x780f00008f1d0b3c1e00078e94d2c3dc79a9b01809a01eec00ea4e1667341d000002f75e39c103ae35ce822184751fc1103a071c1a1e00530e61541e376544ff3ec03a001e3baa1ee0a61cc1e3767f9f603400000422948, 0x988016630230100200000108282cf0c123c876e1c815000005ee3cd006759360150148307bc428640c1051db01cf1dd509a074f21c59d172c7016780a000f71e6a6c060f1c4d1d60740f1cb1cd3a2fcdfb9c3074001e38b9, 0x38222dd6aa2411376061c371cf39271eb3623cc2200011470802bc7290f343a1ea1e6058d98998426c1d0a7355e954ea1a83b90560e2363fc1080008a754ef41d02d07800208ba078efec7a1b25c1085d0a7307400045056, 0x2228e1042082798f4857824111ee1fe3ba9ae199d805f0e8e61217a6fcdfd4152d210800001114108f31e90ae9e02241208270802bc73d43cdfd1fd3df030e1b9779cf4cd8bc81404412f3da16677022000384015e3874, 0x8650fcec2097430e4de92117210800042822015d03c73d43cdfd9fd5c1085d0a7308c0002108a3841102cbdc7f4fecfe8440010484500578e109d01c129015e089c23fc9acec02f87ea3d051c324ef4dea3fa82a5a422000, 0x3867320642b2641600000111472de43a0116798f48574f0a88234dd0a014c0000149c6c4f98f30a0001e238e73c29c2300000272c02bc7290f34d99f313211000001114015e39c2084e82089c1290110f20467b87f8eda6b, 0x76ce505b8410740b5521f43d67a02b9db7767921c9b63b26fde64358707342e80000af1c450440a6704208420b80e8169eb3d0eedd09c00b80000088b00af1c450440a694d2c1c1396798f48574f0a882c4dd71c1402e000, 0x8072df485c000014939153b20be1f1bd0a600000842114015e39cb088104299c14b094c2e3b67282dc2e9e63d215e090580bee39e98b30c0440ee3f3088000021bf0c0000ea25e0be0000084200af1c450440a6704e585c, 0x78e705ce9e4881109dd9c05907a0e9263796f30d91cd0ca76d65c1e7de76432800837068df865000b20f41d4312d8c319750c6000570630c60006ab830c6000009e47d2f74e59d237f109f39f93650760d1db0ba000008f7, 0x11a1542a8001901542a8000c20b88786100024cc91400ce000bd0660cc0003819d0cc000649820c600000805822229d004278e705ce83a05a7a1d0bbb38015cf22534b0172151328561753299e0c6e50e58650b800000805, 0xaa5d4430612d62ec4006b1641240000507493524bc774070421411114e74169e8742701db2c80ae961b30630aa2183096b176da0358550000f4693090c20007c8666c219da68610aabe97b07123eba82a8002302d838800, 0x5a7a02bba13c814ddd8493e71087bc408544ca159fa796440e8bcc36c7d42ac398386ec24800380764dfc187e2b242a80000b044453a0084f1ce0b9d0740b4f43a159015d2c3bb380ed82e24949a6d9e604949c7111d239, 0x12a299f99100c2000f48528026c829000002701e39c10b872ce61f3728f39e9a5e5c044059bda3b817000001380f1ce08f77787e200bca3ec440e807312a978599dc37efcc2e0000021084500578ee82089c14b094dce83a, 0x400b800093020040000170200400019205c0b80002e2c20b8001e907e19833b1c3300fc000a313a5183380010a198330000c8d28330001ca0fc1f80007e3e81f8003ba7720e863000005e3852382798ec1dc86c7d94dc19, 0xc67987a1f41ef0cc8113905cf69f99b21faf28e802e000f1c300521e8935249b60c694d2c1c10f48acf49102caf29e99b24ca6787ec186f08810f82e07ec78cc0205f41995e07105c0003a98b07e0011583f05c041a7ac7, 0x402bc7382124f4c120ae1042108a05c70dc73ce7a6700f591076c8fc7a2e028e0b80000178e94d2c1c13d2799ddc0c3804ca1585c0c0148db0617b60b8fb3bc3988652f02e000005e39e90b8180291b6380185edc1d, 0x7427016783f0000042488a00a798f48578249e0173c877aeb4459cb5453742305079d004e19cc818078e33da3ba771013dc0087e21c82e000004249e982415cf3041114015e39c14b094c17271396e582f85871cf390c82e, 0xc0700f49e62661842e0460000042108a00af1c2482e2901d0e083f396119e69b33e6264170000021d045bc7382228e5bcd3667ce0fbfa8426c1d0a73814abcf625538b371d725281e7955584708c00000bbd41910a201e5, 0x1e8f6124a4d0920c98f0500b00c8000d73181600036463c1a836b110a016033b1c0a00004b8580b00006e054082160002722e214000198040be95e2c70e205c1900015205c0b80002e0c80b80061ebd8351986c812400001, 0x881084500578e798f4bbd0ae704193bb71c70c19000002110209e982479a209e18841e802bc777a70538a2b4a69602b82e114700db0467b70d02fb9447e8810f9d04ca678e1bca8186c8fc1320c707615bda2044e4fb165, 0x22802bc70880c4a4074382e801f8310000042202e08422802bc70820c9d003a3829612982d4927acf4057590a55ddba13c83e4ba9c036c3de21440854f302893239a0c615b947b07451021f3b24ac582327c40c400001, 0x3a5109c81e504500c749f53f3371f1832000228043c7754054a4074382e801f815000004450087540c5ee9c383cf1c0500302b109061e477a15c2903502a0000080379af7005015884830f2057010f1dd53bd0780c42900a, 0x7baf4c661b63c4ec01900038200c7bc42872734f09bb7f0e31e6110368f681e000002f1c1925838294d443aa338e740a822015370881d038f3741a0f785537c1abff3da0d4004df8100d40000178e05405003790ef445a0c, 0x220740e3bcb0683de151b23d62641a000002055e39c104420e62baa3380281e20c3a0fe02f9d4806f75f91fc1443d26591406a00000baa78e054050030647052c25304467144035116e901e1d07f0f28e685f3a86c9df403, 0x6a7401e11973a11022000506a1446044000931042048600f0004241ef08c3c035000004029d53a4466121c973aa0d4288c1ef08c3c03400000405032068ef5c59d206400000832754f1c0a80a382089ce99c06a90445cdc, 0x797108fcc2182c294260300189b0060000020280183298015a6200598c08c1a04441910823403843058f283079630c5284c0180c80043e87a1385680c0180000603d5a2030001f53f308023000003300028230ad31212433, 0x485a81a80087b0fc180120000041901501400e600569880151002301909219835078790e82a202422ddb0448610950143d87e0c0060000060d1024340880016520706800000cc000a08c2b4c498c0c80a80a006799061d2, 0x382ea80ac343ad32e0f41d3f8330db0f47761648a08398a0d400001018f1dde9c17540c80a80a00682e1d09b872790e82a279422cd90123ad0781abf183a73466242776ed8131b602400000a0b872790181bd7dc735fc38c, 0x3601c000a303606c0001b21406c00419158a8845bca39c994cf3cf53678a05bcc2ca0f050a2d654d781ea6d1380f0000381f60f40003c0dede187a6d0780001e8d262a0f000001018f1dde80a025108e80323c8f28d93be, 0x18ea9e38150648891200a006ef52c25338204a213be3c8741513ca1166c81a9bd8750cded41c3ec75a658f48327ac8a24949a2b09daa51068810f9c2048ed9dda0036c0f11d9e279e01cad31c79840c10a2b57ab00388af, 0x60280a832018f1dd50073cc830e90f78850e5c5bcb3767e4d94210240c20e9d67d804c1680700000403a0c8840c8f300a3a4f2cfc80c78ee2cd942138294d2c0f78726edd50154d90fa0f4cb03845009aa510604800001, 0x240011a8ee0180013900b0160001397f016000178233fee7802bc733c994e121f4408e1198040066e8ca874790ed9b2a584a60b413232330624101e9368f49ed165578afc3880a0360280005e0140280000b5ca02800001, 0x350c18240002b810821000355c4021000084120066be3800300027455c12000146558108001ca2a46c81b00025c090120001c0d581200002c0601202abbc0d80c00039c6a06e0360008b01502a0006ab7002a0011a8ef, 0x467fdcf00578e8e119a2733c759ee21f4410751122400800c054193ea7f05244277ca40f21d011c701debca818f483a2533684c8ea3da856fb9e796500cba95e26d0d0081a78060000047e00c1240480d806042d3812006, 0xc028dd1950e8f21db3654b094c16826464048cc189040798f4b4255af3d6b8812650ad0581b02e02c0a806000d04330100360006b98802400000c1d7b801c020038327d6212903c87404dbd27dc7500500000201c179d7, 0x7de5940631c2061a160806000660102f7586af00880c018000840110220000c011022000eba38466655b2998040d096b881036b053680b0000040382f3ae08cffb9e00af1d1c23344e679329d67b87090fa2044489002003, 0x2287fdcf2463ea7f2213ce3a0751fc0060000040382f3ad075ee22244875d1c23300800d1021f04689c029ff4ca679e3b9e00c918fa9fc1484e2213be5207907e1d011c701debca818f483a25326475007c2b79e02c053ee]
private def c_0_5 : List Nat := [0x824e842082378e7a5351e411c108170313fe0e9d00f785494ce082d7604c8051c08565d43285d728994ea1893000180009701402800070014028001a03421040500000201c17ccb00675ceb3dc83a01a6008398a309e3baa, 0x22002603aa412308061bf73c7fe1ec3e2e403c004c0006ef9c89cd018001e6bdc4d802c000070080bc033cd806028450ec3aeea1d4c0436c0180002300a7fce114878f03c3a1c13aee801f80a0000040382f00801845008, 0x1e00104c3e0066f407805244045059f50fc03c00001885095062048480440000100628964a0c59f1080780000e01904cc0114f1c058c201e030d381a790ef40880c00022dc80119b8fd808800566b0a211d17222385ea8b, 0x3fe03c000087400540a80007ef200a80000201d5580c00c824019d72e88a21f0c383203cdfb9c4080480d39b75a830f34428067d40780078e051162264ca679b8812000824ebc3e460aac0180f738811033b9760068ca4d9, 0x754961299c13840893623b83270dcf1bf77c099059f576c6c40d9e98184c8d6c2b01e00016c028426c80d800010055e3baa3820c4aabce386e78dfba14e20600000c00e01904aab01e021d0bc77546fce101537a7061f3bb, 0x41200c2b4c400b318119228270f61f23702282cfa8340fd0c0dfa0273854c1000001801c0320900603c2b4c400b31811c1387b0f8618ad09c8dcde9bb022464fa8343ab085ce21a3b8f2c0780000e0180600f03082401bc7, 0x396015e3a534b0704919107a8994cf1c3398aee06c012647921500700000c03806412030053cd7b802c208c3010060f112022a6fdd80060000040600700c8240782078eea9e43bd38422ce938b35a7987480a5442fc05000, 0x2018e5bcd3bee6018be939870dd80417b8598828c32044e43c9bf742480039dc3cc7a53ac2b3c2079d73da83072139be800e00000c113d00141d04278ee80e0b9d114ee9389cb72c01cd93cb804720f5c0d00e00000aa4, 0x64dd1954668e03a3946ca6240580000277dcc03178e0202bc010150fd0541c8746c8f33a00100000096620a4089c879014000009e43b70e404000002018e5bcd3bee6018be9398105ee007412762091e43b70e403800, 0x7903d0fe3e180617c0600022ef1cf6ad01e8030000191860200000100c72de6bdc3be105cc02e062fa4e1a6533c731d8007010012093a1016790f49db3800e9d04358701d1ca02d39a6254a80c2ea01c002c8300d8d4a80c, 0xe018451df79a3b1e380c01e061559d7034ea00cbc88326c00600000201c0308a3bef34610ec79cea4fe1b67fee45d405f0300020ec0301203c0000100c01c451df79a3b1ce8c2107315e38083ae7f9e73a998c9140607f, 0x14b820f1eb01e0000080611477de68ec3c1011d49f436cf840780000201c0308a3bef34610ec01875007b913c1011d49f436cf84060000020180388a3bef347639d184f1cea3f83aa740e3b90854068a8a6280803c00001, 0x116a766e4393aa5c9f981e0000040600700c228efbcd18403cea3dd1d8f1de43a41e817cfe4030400000096620b318f597832c61c0f0000020300300711477de68ec73a309e3bf8722754e81c772003e1cc2a2e4545f63da, 0x75c8bdda9f245c03c0000100c01e601cb79a77c2b4c400b31a094077f87a42580c0000040300711477de68ec184030079d47ba078f01f475206122c030be01c0000101801c0308a3bef346100f3a8f747639d1073140f020, 0x7b815a6200598c30e0b1d80300000080600f300e5bcd3be104061e87b815a6200598c7300a3e91321d807be80bea51ca00f00000403cc000c7300a056988016631cb7d2265e69df082030f407671c1e87f28c2966d8fe1b2, 0x38a758efb8f7b09d21d9f5040000ebcc00ad310dc4c642ee99c74ca38a4a123c044488893f81e0000040600600f300e5bcd3be104028569893190bcca7b8f913981836e449ca4ce9a00600000101801803cc0396f34ef841, 0x988014e5cc679af70ef84101803c0c05f7d09cd17c063cc7a4eec2b87484c0f0060010bd0081e73104a081b83d09cdc73d838a0780042f40e079d982003c000ebc2f78eea9d91c10402adc702000075d009bf3806d9e7404, 0x3cc7a4eec152253380785f72cf6cec43655c0283015c72ee989400c000e526800f000016600030471086180801c0c00700000c15a604c400b31879a7300e00c1186c3ea30c1d80c000004e5aac71a01c0000100c01e60056, 0x3c20300000600215a604c400b31879a738427f4f400c42f32a659123961166738d7f603cf31e90befd1cb1d83b90d95743a0c057004ba6250030000060020142b4c09893190bcca1e6032109fd3f0038e584500ee35fd9e8, 0x1801c118030ad312630f301d084fac420228321980e000004034c000a0300382300615a624c63fa7e20ac428470c8ee1ef4048ddcd83437aee80700000c0042b4c0988016630f34e7084fe9f801905a0a9dc7f611401c42, 0x180605698131002cc61e600c7b12201c784079f504b0fa10a7b3b87f66e3cb3aaa5d4b14d0220000c8303eb0580780000310808a0c866038000060ad3026200598c3cc0600700608c074168687d40600000c00660005, 0x66001433c9948c80503c754e80ba081011e19744508b11337103c001e68ba52c13cba40236a0584140f2a20780000100d300089cb01815a6200598d084d99fd3f04640a3ac82a730ee3cb104a5d4b1be29c6421c818, 0x98131002cc61e6044e58180090fe0b2733f8ab1e8bdd398751fa20a82b0e8fd0110000182b4c0988016630f303007a1f0191f00600000100c0442b4c0988016630f30309cd561fc0187720881e3826cdcdc1440880a1801e, 0x9880166321799403141a8502332cdb9052cc061559b871c300e600c000004e596620afd53299e3980611f05a03c8f4948940300001c0ea1c4078000180321e40c00007c0640c8000703400c8000720f8a481800001800856, 0x75d0adcb1c8040000030013967cc79804412031e3bf00227500f4213667e022b967301801b01e0000040300441272df81f31e6aac063c74e67f0038743826cc459b08033711b19303c000022ab79c024fe01100000660056, 0x1e7084d51b0766078000060027cc79804412aac0601e18608210a7300eab03a1b0042eccd511781401c001ff3fd03c1080000c0040220903c30ce59f31e6031e39b33fa11403b8d7300e8211ff3cc7753abbb7b478557060, 0x412aac061f31e601c453d73be080ff82173c044303913a8309f80070000180080711477cf9bd710603262aab48685e6511299c0783a2417523f83d0604be080000061e6f1c45cd19b934e6a81e3667f5c6be03aa07800006, 0x4089103a1c1174ef408c027fc6c4088003a4744fc9fa7d00440000100c03003baa006aadcf40f0c07a9df0f34167d6109f83df0a80480000c0040600775401104aab3ff0f61f0a23b87ea010cc4c40240400800001800804, 0x55601c0180873c024303be416011dec2b382961299328190a8f20040000180081101801d5580873c181df0044127e8f2c18804f2cd89d23a21d1cb0040000180080801201c0180c556e78303be3c210511224008f1cee40d, 0x78f0e8149bb1330e4fc011000018009f31e60100620b010f750c9b144aeac7f07a0be97d17134774024001cc3a6e440400000c0040200c78e00dd53bd41678414c3a1370e4fc0997b27a8f59d004ced819807000004063c7, 0x1208008a0b010f74d89ed75601c0000600201cf98f3008031e4153362f740443a050808a89c325e229c83ba3be725c6820000018008073e63cc0200c0130ea1581179022cd8828405032151e453ae34048000020180200c, 0x2018023dd018ef8f9bae8740a1010083f10a8a892f01000210c013e011e0100800000403004018f1c039c1366ef4a99f31e626610bdd8029cc040475590080b1f081503dd99c5386309e88070000040300401801cf98f3, 0x3d6ea80480011029c04000002018063c700eef9d71f31e6020e08110127d8d8a257563f83d20745c01c00001008031ee979398229c89df3a8670048000020180600777c7cc79bae008f21d69b17ba020e639172072004000, 0x39c17c010020000180080c0401d0f9a193be115d23e10be090003980620800000100c01c0200c78f0e80b1bd0120a4ddb9e36d0e60d1f802c001e43c43800580000c00ee79c7008012f100380000c0040200c78e044149f3, 0x1801c4700478ee78e007479094c013dd0387cce62e0115008efa883520940000600200dd50f739c7e0ce4013c807000006002031e3807380f212987402c238db024006ea87b9f63f03ccf539d3c8071e53fd0b8440e816e, 0xe8f213425300e0000300c00e0581282e004e38538271073140185b3ec3cc0100004a05803804018f1dee82777a070e082e000004030a7114f1cf99df1e609c3a1b33610841380071aea4611c039c715d582700001800816, 0x40300c78e0800b1f33be3cc4c9fc366ea4d882402c000030010047e90600c006ea87bc423c2795e5bfe3a4744fe0163da095ccb8e362058001c33d6f841280000cf1dcf42a81a719f2807366e580b000410f1c471c0, 0x52ca5cc80240000180088b0047a00200c2aa0740b1df006ef4f320c3f4f2e211d23a2e58e02cf044001c6822184e426e1d502c00000806008031e38024187e80b402838798f29dc87076964c011166cd5138d490308b9002, 0x545371de9da7a074811000018f1cde1c10047a1e8a849b8771c5a9652e6401700000c004023dd0040320e1fa77b0e8f01cc11409c00006002031e380436706cde1c10047a15600377a830fd1e6885071e5bfe3a4744fabe5, 0x47a1e39c1748ab1d52257140881020c3f479a213cb01a734883f804e000030010047a1560221ee7d8fc1e47fa090000023d001006022790e7c0e822000018008047ba008f400c78e22c111c136706c1202705c3b0749cb, 0x4c00003001022031e39c1044008f4004872830fc026012e35d81e4362ff40480000c004fc1d07b20980000100c031e39c1044008f4004748e6512aac75409013c3a01204564bb03d50e4131f837a6da0d0110000180080c, 0xc00406022040008f400478e7040888b0126ec1243a3f4f68e911071b371561e67ecea8068090000040300c044080011e01ee00dd51f8048265ce9ea048000063c738208810002008024f000304c091c68090000987bc39, 0x79022c110200047a1e380402c6cc4c9f3754ef4f5a0c3f4ec2211b13caff80200000c00406009790088100023d001156003754ef5061fa3cc0362138b7fc744fe1b17b6ec0180254d8fd40200000c004fd1e63a4f2c06800, 0x133085cc3dd0c466c06800002018049f322272ce638d028f58d99e0133051fd3dd7cc6f017a09326030000010063dd05a0c77b300028230080240000e8680100000101800811020012010f00f777a8300100000c00406009, 0x401006018015e408b78e024f98f3114e40f00163663b04cc217bf005eabd6360a594ba9f0105f951808000004030093e603006cc010731521bc842e07a654ce22403000001004018f98f3396731eab8d028f58d99e0, 0xc008041f31e60326008a78e780e0a584a6ea1c6b9d752b80611c07c0440e4bf83a8f39e99f6510eae069ed01800000808396731c68143820300000100c008049f31e603002bc7790020e59cc290f58d99e08426c1d0808, 0x7767000700000401800803416ef8048f73f0020f2400368f29613da37b0d1e39c18242649b01d7ce07006000010030018f741603402005290f1ce080800008c02004000004031f8980f1dd51c171ae74e81ea7be03400001, 0xc004010080063dc04a0b3f0792003ca01d30041cc5754ef96100c368f688a1bd9970d004800004018008f73f0020f23ca3a100001a0b01201002bc777cb08e09b47b4f2cde9dd7e80302c80e72ef9cdb00e000750e1b94, 0xa80dc2181c000018008023e677e093fb3d2044000063fa6d21080e000018008023e6e71e11c1750116093fc3d212c0600000c004011f33bf049fe4073d212c0480000c004010080127ccefc127f87a41d00580e12c04000, 0x3b40ac8d39a237004d4cdd3f07bd03bf029f0391587a3c276139bc282c3900809f02e10c3c8960328f8080000725780b8002340418db1902e0400007531a05c000b103ebd16a81002e0740800010a0740e8000c8d1c0e800, 0x4ca678161df7e00ac3ea9f0207bc4c817000006603dd396114e63cd3826d4141198386f8080ba52ea58c8010000005eecc039607022bcd36b070df0053980a11b96620aa0d428c044c8b0e0a592333642b4c498c3cccf265, 0x382050cf265758f54f98f387005d4b01938c7be17c0e53e7b1fe04f2e805c0000100c020011f3133300e5b8d382f0dd61c685e6aa0381005e6e00c8000100040100698072cf9bda7966ed052373b53640a3c3734fd2091d4, 0x240300000800c00879bd571a7040a3c329eeb0fabfc8427bd4f9744500480900000c006601cb3e603007017022465c69c101800003001011300e59f301c045c69c178605cde9bf82a0280c0170000040300298072c08b8d, 0x10018049f32cc416601cb7aae34e0a8350a0506000c4187e04cc21020728d542b85cac8144143700300000100c008041f30187e04ca0c20a59a601cb012e3541a8518101dce0102660bcdc01000001800cc0396024f980c, 0x22e840700c0000180100101003002bc73827ccb3105290ea1c6b9d338f5c0717832cf80c39d23aa7fdfc43a3a86edf90100000080080800c7cc0480c78ee60e08f1750e342280e7c0748e49d5856f7ca89ef01800001001, 0x22058d9c211e66c1ce012718265e23ad08e720dd3907ce2fce59d4240085f8018000009e5b9b56805c000060027e8f83ad024000030021e6ff1d09b0022000030010047ccefc120747a40800000c004011f3018014081df, 0x803001030830061f300af1c083c81160440b1b38423ccd839c024e30e580b2caa694bcdc9bca00058000040200338c132015ed3e73b47501b26533c0a20a00b240085f800b00000803008002030f980578e041e408b, 0x82a640de00a00000800806010015e3810018f20459f3022058d98f38426c1ce01202e02de52977185947589926d0701400a3200280000100c008f98f3018015e43c702022c08816367084d838c016e40763df2caa5d4d00b, 0x3e27c20700b000004030020187cc7980578ef2045810022058d98998426c1ce01202e02de54011d65d11400a720f9c2180a0000080080600a040063c81167cc0881678e6cc79c21360e7009017016f2875b8c2caa5c05414, 0x4018050090187cdf01cb7aae34081b39b2051c99d40200000080800c008050093e6f80e5bd5018e2c79899842f9cea3935146c0144147384d8d504a13d0be171170d21355081000000403002014024061f33f47f5d6c21, 0x7aa6c0e5bc89800580000600400405810014024f98113550be171c838cf55fc1cb022000030010047ce10899016040050090183ce03c0e7390c0d8208790e6dd6cc03a4115ea8482ca4640a2974ca678bf02b80204400001, 0x6000050090120000300201204405c0e8607bc04800002008040060227e00581001402406016764e6dd6c2f98074903bd571b0a8b29b33de4640a40f52e994cf17e05602c0000600400405810014024061f31e67215a3cc, 0x83ce109f5018000018090050380500b7550c212cc0410b1a1242108c02c0000200c00c04c0e014e70029ea1e7084fa9b0884f203a00d29002c00001012018018023f07be214237587a8d98f33387d4e6bcc01400004803, 0x1d675deb29f01a000030010120080180578e02c068f33d4e74e0bbd02483221010718744e6be301a00000809006f1ce0bbd4191083a1c059e04000003002024029f5884ef9061b077a1d00694801a00004806006eaa602c6, 0x3ea809e64243a2799e58040000040480600602c069fd3f002a2139d0686cde3bac980014d702385e3cc07c3d82a8080500000c0040400900403002bc701af3210c003d4e74e081002aef5df20c3f47440bbda3b50e5ecc32, 0x220fe0168130a60c5d80290aa030000050067016780f00002c0100900a040e0b8c77a03006800002028031d13f4799e580c000015e380b000010028050000180180201202800baa019300fe9f858c08c024231e603e1ec15, 0x18ef406b8c79803cfa8f33d4ed81a0117607ac149ff4030f4510110000240300b00801401008014005de9b62660a4179ff85601e05c2a3c80440000100400c050040100180580501a7e8f300c796e31e61f508cff807bc8, 0x1c4cc0381204d0e964807000010179ff0240000280201002800c2b00f02e151e400e00004805006010040060160340781139a281db38a71e031dea534b0ec15b8531e6038f69a40520680700000400c0400601601002809, 0x8187a40180000602c0300a0020080480501001dce01139a031de80d0530e84dc3904c7e0f23947b3000d8ac242cf8c0780000400c020077380d0089cd01a281db00e00001001809010014089cd018ef40680f728281db034, 0x160000180900aef803800004010058080120140680c77a01dce3a101c00dd812f72ee380d43a04c26c018000040240280301002c0200a018ef403ba101e069ce01139a94d2c00d1086e9e73d84d84bcfa82a8563089901b, 0x7b40140000200e004da0030000040280977a0040000300283000800018008034000040000680501200d6100d000034008033a00380000c00cf2806800006018009f800c00001801014790060000060262100300001c02810, 0x403401be7004000020070046d80100000a02c0739400a0000200738001400008016039d83970080100000d002010e19d47ee0100000100a039fa0010000180280a3ba0140000d006f2c0300000a01c009bd0020000180d, 0x280200275000800]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5
private theorem chk_0 : checkSymLeaf 480904 636576 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3017 86 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 636576 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
