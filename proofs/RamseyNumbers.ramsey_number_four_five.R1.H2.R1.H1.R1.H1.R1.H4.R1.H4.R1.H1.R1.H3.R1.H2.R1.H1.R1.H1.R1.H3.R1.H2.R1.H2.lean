import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,2,4,3,6,5]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5],[0,3,5,1,6,2,4],[0,3,6,1,5,4,2]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x23063000130630000b06300007063, 0x1800f18b1005918b0007c16300043063, 0x1c04b18b1c02b18b1c01718b1804b18b, 0x1400f28b0c02d28b0c01728b1c04d18b, 0x1003938b1c02d28b1401b28b1401728b, 0x1402748b1805938b1802d38b1802738b, 0x4947101405948b1402d48b1405348b, 0x518710004d87100049871000496710, 0x49a710005d87100059871000558710, 0x5dc710004dc7100049c7100051a710, 0x5e4710005a4710004e07100049e710, 0x5aa71000568710005e671000526710, 0x5168100051481000494810003d4810, 0x55881000518810004d881000498810, 0x59a8100051a810005d881000598810, 0x49e810005dc8100051c8100049c810, 0x5e4810005a481000520810004a0810, 0x5aa81000568810005e681000526810, 0x498910004969100051491000494910, 0x5989100055891000518910004d8910, 0x49c9100055a9100051a910005d8910, 0x5a4910005e0910005dc9100051c910, 0x568910005e691000526910005e4910, 0x49ea100051aa100049aa10005aa910, 0x49cb1000568a10005a4a100051ea10, 0x526b10005e4b1000520b10004a0b10, 0x5e0c10004e0c100059ec100055ec10, 0x568c10005e6c1000526c10005a4c10, 0x5e4f10005a4e1000526d10005aac10, 0x569310005ed21000569010005e6f10, 0x4d6618005946180055461800494618, 0x45c6180045a61800458618005d6618, 0x5e4618005a4618004606180045e618, 0x568618005e66180056661800526618, 0x51481800494818005ec618005aa618, 0x5d6818005168180049681800594818, 0x45e8180045c8180045a81800458818, 0x526818005e4818005a481800460818, 0x5aa81800568818005e681800566818, 0x5549180051491800494918005ec818, 0x516918004d69180049691800594918, 0x45e9180045c9180045a91800458918, 0x526918005e4918005a491800460918, 0x5aa91800568918005e691800566918, 0x59aa180055aa180051aa18005ec918, 0x568a18005a4a180059ea180055ea18, 0x5dcb180051cb18004dcb18005aaa18, 0x526b18005e4b18005e0b18004e0b18, 0x526c1800460c180045ec18005e6b18, 0x5aac1800568c18005e6c1800566c18, 0x5ed21800460d180045cd18005ecc18, 0x496520005545200049452000569318, 0x45c5200045a52000458520004d6520, 0x5e4520005a4520004605200045e520, 0x568520005e65200056652000526520, 0x4967200055472000494720005aa520, 0x45a7200045872000516720004d6720, 0x5a4720004607200045e7200045c720, 0x5e67200056672000526720005e4720, 0x55492000494920005aa72000568720, 0x45c9200045a9200045892000496920, 0x5e4920005a4920004609200045e920, 0x568920005e69200056692000526920, 0x5a4a200055ea200055aa20005aa920, 0x4a0b20004dcb200049cb2000568a20, 0x460c200045ec20005e4b20004e0b20, 0x5e6c2000566c20005e4c20005a4c20, 0x45ee2000460d200045cd20005aac20, 0x569320005ed220005a5020005a4e20, 0x458628005546280051462800494628, 0x4606280045e6280045c6280045a628, 0x56662800526628005e4628005a4628, 0x5ec628005aa62800568628005e6628, 0x496828005948280055482800514828, 0x45a82800458828005d6828004d6828, 0x5a4828004608280045e8280045c828, 0x5e68280056682800526828005e4828, 0x59aa28005ec828005aa82800568828, 0x5a4a280059ea280055ea280049ea28, 0x5dcb28004dcb28005aaa2800568a28, 0x5e4b28005e0b28004e0b28004a0b28, 0x460c280045ec28005e6b2800526b28, 0x568c28005e6c2800526c28005e4c28, 0x460d280045cd28005ecc28005aac28, 0x569328005ed228005e4f280045ee28, 0x594730005547300051473000494730, 0x458730005d673000516730004d6730, 0x4607300045e7300045c7300045a730, 0x56673000526730005e4730005a4730, 0x5ec730005aa73000568730005e6730, 0x55ea300059aa300055aa300051aa30, 0x5aaa3000568a30005a4a300059ea30, 0x4e0b30004a0b30005dcb30004dcb30, 0x526b30005e4b30005e0b3000520b30, 0x526c3000460c300045ec30005e6b30, 0x5aac3000568c30005e6c3000566c30, 0x526d3000460d300045cd30005ecc30, 0x5ed230005a5030005a4e300045ee30, 0x59aa380055aa380051aa3800569330, 0x5a4a380059ea380055ea380051ea38, 0x4dcb380049cb38005aaa3800568a38, 0x5e0b38004e0b38004a0b38005dcb38, 0x45ec38005e6b3800526b38005e4b38, 0x568c3800566c3800526c3800460c38, 0x460d380045cd38005ecc38005aac38, 0x5a50380045ee3800566d3800526d38, 0x49aa4000569338005ed23800569038, 0x49ea400059aa400055aa400051aa40, 0x5a4a400059ea400055ea400051ea40, 0x4dcb400049cb40005aaa4000568a40, 0x4e0b40004a0b40005dcb400051cb40, 0x5e6b4000526b40005e4b40005e0b40, 0x526c40005e4c4000460c400045ec40, 0x5aac4000568c40005e6c4000566c40, 0x526d4000460d400045cd40005ecc40, 0x5ecf40005a4e400045ee4000566d40, 0x569340005ed24000569040005a5040, 0x59aa480055aa480051aa480049aa48, 0x59ea480055ea480051ea480049ea48, 0x49cb48005aaa4800568a48005a4a48, 0x4e0b48004a0b48005dcb48004dcb48, 0x526b48005e4b48005e0b4800520b48, 0x566c4800460c480045ec48005e6b48, 0x5ecc48005aac4800568c48005e6c48, 0x5a4e480045ee4800460d480045cd48, 0x569348005ed248005a504800526f48, 0x5a4f50005aad5000568d50005a4d50, 0x569350005ed250005aaf5000568f50, 0x5e5058005e6e5800526e58005e4e58, 0x569358005ed258005e705800527058, 0x569060005ecf6000566f6000526f60, 0x56706800569360005ed260005ed060, 0xb1062010a9062010990620100566f70, 0xb1462010a946201099462010b906201, 0xb1882010a988201099882010b946201, 0xaca22010a4a220109ca22010b988201, 0xbd622010bd222010b5222010b4e2201, 0x91ca3010bd483010bd083010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xac8a3010a48a30109c8a3010b9ca301, 0xa48e30109c8e3010bd0a3010b50a301, 0xbd0e3010b50e3010b4ce3010ac8e301, 0xaa0c4010a20c40109a0c4010bd4e301, 0xb50c4010b4cc4010ba0c4010b20c401, 0xbd104010b5104010b4d04010bd0c401, 0xa24e50109a4e5010924e5010bd50401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xb50e5010b4ce5010ac8e5010a48e501, 0xa49250109c925010bd4e5010bd0e501, 0xbd125010b5125010b4d25010ac92501, 0xa25060109a50601092506010bd52501, 0x9c906010ba506010b2506010aa50601, 0xb5106010b4d06010ac906010a490601, 0xa49260109c926010bd506010bd10601, 0xbd126010b5126010b4d26010ac92601, 0xa25070109a50701092507010bd52601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xa49270109c927010bd507010bd10701, 0xbd127010b5127010b4d27010ac92701, 0xac928010a49280109c928010bd52701, 0xbd528010bd128010b5128010b4d2801, 0x62c8311082883110628831105a88311, 0x83883110730831106b0831107ac8311, 0x7aca311062ca3110628a31105a8a311, 0x62d43110838a3110730a31106b0a311, 0x9c143110bb943110bb1431109b14311, 0xab563110b3163110ab1631106b16311, 0x828c4110728c4110628c41105a8c411, 0x730c41107acc41106acc411062cc411, 0xbb14411062d44110838c41107b4c411, 0xabd64110b3564110b3164110bb94411, 0xbb1451109b1451107314511062d4511, 0xb3165110ab1651106b165110bb94511, 0x9b14611062d46110b3d65110ab56511, 0xab1661106b1661109b946110bb14611, 0x62d44190abd66110ab566110b316611, 0x83944190bb1441909b1441907314419, 0xbc1441909c144190bb9441909b94419, 0x7b564190b3164190ab1641906b16419, 0xa3da4190b3d64190abd64190ab56419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x83ce5190838e51907b4e5190730e519, 0x83945190bb1451907314519062d4519, 0xb3d65190ab1651906b1651909c14519, 0xa41c519093da5190939851909358519, 0x9b1471907314719062d47190941e519, 0x9c147190bb94719083947190bb14719, 0xb3167190ab1671906b167190bc14719, 0xabd67190b3567190ab5671907b56719, 0x5a906210941e719093587190b3d6719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0xbb94621083946210bb1462107314621, 0xb35662107b566210b31662106b16621, 0x9b1482107314821062d48210a41e621, 0xbb9482109b94821083948210bb14821, 0xab1682106b168210bc1482109c14821, 0xb3568210ab5682107b568210b316821, 0x5a927290a41e8210b3d68210abd6821, 0x62d2729082927290729272906292729, 0x83927290731272906b1272907ad2729, 0x9b1472907314729062d4729083d2729, 0xab5672906b1672909c147290bb14729, 0x9b1492907314929062d49290b3d6729, 0x9c1492909b94929083949290bb14929, 0xab569290ab1692906b169290bc14929, 0x9bda9290a3989290abd69290b356929, 0x72928310629283105a9283109c1e929, 0x6b1283107ad2831062d283108292831, 0x62d4831083d283107b5283107312831, 0x9b948310839483109b1483107314831, 0x6b168310bc1483109c148310bb94831, 0x7314931062d49310935883107b56831, 0xbb94931083949310bb1493109b14931, 0xb3169310ab1693106b169310bc14931, 0xb3d69310b3569310ab5693107b56931, 0x629283905a928390b41e93109398931, 0x7ad2839062d28390829283907292839, 0x839283907b528390731283906b12839, 0x9b1483907314839062d4839083d2839, 0xbb9483909b94839083948390bb14839, 0xab1683906b168390bc1483909c14839, 0xabd68390ab5683907b568390b316839, 0x7314939062d49390a3988390b3d6839, 0xbb94939083949390bb1493909b14939, 0xb3169390ab1693906b169390bc14939, 0xabd69390b3569390ab5693907b56939, 0x7314941062d494109bda9390b3d6939, 0x9b94941083949410bb1494109b14941, 0xab1694106b1694109c149410bb94941, 0xb3569410ab5694107b569410b316941, 0x4388209b589410b3d69410abd6941, 0x4a102000638820005b8820004b882, 0x4c3820006b2020004b2020006a102, 0x5a98a0006190a0005990a00054382, 0x6d38a0006538a0004c38a0006298a, 0x54212000541920004c1920006db8a, 0x5429a0004c29a0006d21200065212, 0x5432a0004c32a0005c32200054322, 0x6d32a0006532a00064b2a0005c32a, 0x240000000c000000040006db2a, 0x64000000540000003c00000034, 0xb40000009c000000840000006c, 0xf4000000ec000000d4000000c4, 0x102c0000101c0000100400000ff4, 0x1084000010740000105c00001044, 0x10b4000010a40000109c0000108c, 0x1104000010e4000010dc000010c4, 0x121c000012140000111c0000110c, 0x125c000012540000124400001234, 0x23d0000031d000000ee0000015d, 0x46e000001d5000003fd]
private def sub_c_0_0 : List Nat := [0x47d00e022734fc978b4405000fe87bc040008782cc030008710a08980400122243801004003fa2270000021f08affc003f6442ff80021e0eeff4003f6448ff00021f0b8880003f643c8891187743e001fb21e43e8803c21e, 0x7bcf78003dd7f600c018007bafec01002000f75fd80500a001eebfb008010003fb7baf740013313885e038004de881fe3fd7fc119ffc011f886d09c028009144cc054f701939236161014003fa1d10180026f7faff823400, 0x40eeb4003fb7bceb1eebad774fb1f2a0076a800003dd7f6ee9d6be67d8fbd003ba000f79eebfb7c8eb1d6000008015ef3e37bc000020057bcf89ef00000400def3e17bc000010037bcf81ef0007bafedef3df7bc001eebfb, 0x7deef0003b475e6d1dd80040efedeebaf75e001dd3ac40e81c002087baed1da00075c821f6a08000801d6a08410001f7208410001dabfb7baeb9d70007f4eb1dd10620c001dabfb77aee80020075a821da8007f6eb1ddbbc, 0x7eaf39e700075cebcc93ee000801dd1797da0013527e2d0fb0003fa768ebc803e6000879d63ba0cef90003e17c499d169217c60010f02c7c40010f0590589cdf08004ca998b33e0000ef1d71917be001de3ae3bcef4003b4, 0x3fe7fc003f57f200452bdd000fd5e8801122f50003f57a00043f3d3000f75fd801002001fc3d102af48003cf7eef51e88007f0f41e7bd379e001fc3d079ef49e78007f0f3de8bd0000fd5e73cf7a0f3c003f579cf3de7800, 0x1ec6e000005002821dd2003fe00dfcbce6e07ac7934d378ec9019b8742c5c7a1b800080094929000eb1fd3006943c6048007a7022040004be9ccb43fd7c8f51eebef6e008cd13fb81000103ac17f6000ffb9e7de001d7bb4, 0x7a2fd5379bc742d2e05091378001d63fa7a2fe000bf779c821afb4b1443c495a936180d871b8d814001fcbce002f4402bf77a07ac79301384d35b9160742001fb805002f40ae17b3706f0003ce7f2015e880137070981b4d, 0x820c5d62c11824001fabd100624e0880079cfdc018e582000001bd17eaded7789381e000ffb1981c001e73f90023ca068004e6fbdb829f818001d63ba43c81c3b8670466894fa9f000eb83d40b00091e049293786f000001, 0x73c3c47182354b068003ac7f4eb4788e26de3880020075a5160c8007faff9f227382504d498368290560b29f82f060001ff76305c003ba40080e0b000410bc20a800410ec20a0007f0f440092b82600139c0c81b0394fc0f, 0x43684c3d02e4de19d4fb8d0de715db1fb3f4ee5529fc3fc41cb52b0530afc3085e788178003ba43c7fdd63fa002fdde70590cee6db839e1e238c11aa58360010f3ba7a0f45fcbf53feeb1fd0017eef383387e122295a7370, 0x40eebdd73b5406ecd023b1404fa1e28067e4839db9fb770ed908a0c78c830002b0758eb5f8ab0000ef1da3f0560001da3ac53ef9d4f800768eb1ef3e553e001d63ba7ec82103baf008005e73ae76aef1da21e0ee88910878, 0x8324a5268e258817a0687a000fd9d721e79c01400bd1774eb0ff8598341dd112210f086d09b000f4b10842458367082f3b1402c790885e000eb1003ba410a7d033b2408fa1f4bea7d6f1d06211000eb5001ff758ee94fab0, 0xeb1dd21e7ec7fd042077eef3801bd17ea1dd112210f085c4c86758eb1837ac1344716078e562eb1449893000005e8bf876a4ace2ab738a001d608e11c001d60a278c001d63ba17e2fc004087faff9ffa447c291d39c18, 0x7e2001d63ba402fc0003b576cf9c003f87a00048c3e5000f40008042f4f78003d07ee004ae08e000ff2043e14669152fa732d0ff5ff3ff488f912387a17ef1847232832364498e581b055cd83638a1e8003ce7ee004718e5, 0x8390760f41f841085e242241306494bc34647345fb5d82508c3d0007a2004021c1846001daab78440010f86e842001d7bb43f9080002b07e4efe0f80040eee60f00053efa20e80075c5aa0e00075cef0fd418000eb9d79fb, 0x439008b421342e3f0aa1234769400d87a000f41fb81b036001dda207f8ff5ff3ff7c2f91dea474be9ce003e6808911f627e1f8fb4909207dc84d228af10c27119a187a5020de40b0f4239ef3e582a5f8bec177cefc1f8c18, 0x7a4001003ad180300003fa1b06f0002207f8ff5ff3ff7c291d2fa730f46f1f627e312480b423b42e9390e0fc39b00122a181381e8003fa1ae734004041550091a9bc000fe87b8aa4282a8002207f8ff5ff3ff48e97d3987a, 0xfdc0080533b0a0003ba2b656c004255acf961330484e001e73f800234a130001ca23982425000fe000805291090003e45acb8c72823518b8c001ff5c6b8c0021e8110480002c0889ce040007f4ed0670ce000801dd146, 0x758782160004004fc9f800400eb50142b000eb4f29e5000821d942a000eb0a0941000800a1142000fe1e880525e4bc003f5002014618c30009cd2fc121148a0672e38270921395b5dd0a16c32b852b8c003f57f201454c29, 0x4669fa018b03ca85cad9545aa8c8602e3000f9139bd47bafbdb80e5046a95e99e50009bdfebfe08c91de94192528b5193e24f68a119c0319c30171bd47ba30db839b850b6097c24284505b942a3cb0ac9fbc56770b0a0800, 0x8069ccb427e16085caa232180419de94119cb8d70ad582709216c28330dc1a0c2e282001fc80100a7ae170003fed05a0800774660cc0005b0cae14c2d000881fe3fd8008510e08a20c9bdff04677a91cde0ce45af88b427b, 0x2da83e0f2e32d70bd5f85f57e001de21f0be17c002b07e707dfa42f000ebcb596b000ac1f92e3000ebcb696d000ed54f29e000821c6998000f380080420e41c00247440ff137bfd7fc11a0021c310850453e34668a0de27b, 0x3390c8003f5002010610c2000afc72ac462cf52188005dcde9ea2bf000ff0f2bfd7fcf915fc30250794003ac2504a0002c484c39606a936e06601b430000ff1f22897faff939c09834b1072c0d20edc0cc42306cc194f3de, 0x46b6e198d52744e546c345fe185f8c35799079059280007fddd20075a821d9bcc406815d93cc000eb1dd20486a001de21f0c2184003b57710d0003b42724e4003ae2744e8003ce7f00106a8d500081d57433000fdc00804, 0xef0590b200087c10141000f51eeb4b272001d787b0f600123a207f89bdfebfe08d0010e188428229f1a334506f13dc034e65a13f0b042e551190c020cf91de941512794adc312510c16abd47ba30861b707df0ca140e5, 0x3fd0e00021f09d0dc0021e0990d8003fc7faff9f226f8643944713951808ca0c175c70be0b4181650521a3e73ca0d905025540fbda5b9a860e68003f9002010f543000087c393ef00087c292a000087c12825000ed5501e5, 0x8764a507b03812b8e17975830c9e1a43c164001de3ae3fb0f0003ad2ea5d4003ce0020148443b000eb8678cf000f44008053850e8003fc7c90354643686f0be0c0b28687961c02583cbfa1c8b2000ed1d79f9872001d73af, 0x20ceedff0467feef5efbe0310229f1a7b45100c3d1bc4e686cb40fc4fc2c10b9544644a03d8b2164000593d32722c80026f7f8ff5ff0464f700d39a33180e690bbff476f91238b26e066211c3a8260d994a8c526a7867907, 0x7f8ff5ff0467fe2c9220fc43684d2289c1328d87427b8061e8590007f43a0b3a1c1d000137a207f8ff5ff0467fe91e0021c428258592797c49ed142348064c057a5f42e5a0aa25016400123a6f440ff1fec0042901c4b21c, 0x440ff1febfe08cffd238b20f484d0b8fc2669113d4007c48511a8960f40005926f440ff1febfe08c1e93dbe24f42704ca1446d0183d0004de881fe3fd7fc119ffc034e697c3d21b1f89120021c4285a05827e0f400137a20, 0x79c5708c2f02fc5f563ab71e40d9b8129000fd911a2405e4a00021e7ec2c83b82c4428882d02d4de0b0003f643cfe83b8594428893985a05a0b123a762669391589c4308506b82c000fd911a240f017110a710902c80026f, 0xfe9da3ae75efd9003ba43cf45fc3ac40eed5040017eef382ca734be1ddf0a224421e12393342e265198aa7d85e4db41a1388508011346c5a033c1b0bc4ac51368390adc1b38d58c38c2f0007eef41fc2083feed400bf9, 0x7a07ac790930f2c04e137269a58051000758eb9d7bfa400ee9fb21e768005fcbce3fe8202ca5f7c21dd112210f091c99a171328cc42273154fb0bca1b08a2710a113488400db06783438980079252178792c754ab183785e, 0x4bef843ba224421e12393342e265198844e62a9f61792d019c1b09114adc1cf1a2046b041b000758ee90f3f6768005fbbce4101dd112210f091c99a1713219c5140a0f224c71af06e00d8e2836000fe5e73b4002f4402bf7, 0x3564a03ba2144416923be14e81143c0594be9cc339912666d90b8991388cd0c2364282a8899001dcfb12221b2426252ca613bc2bc4223228a03c2f0362b85ec3f1290f26e02f000758801dd3f643cf4400bf97ea7fd03859, 0x80c9113f0fc4269145809946c1780027b4ea0b0160007f4fd90f02c3564a03b8597c28851125f4e81142f09331087089a4448a3b4160004c4984b3093000eb1dd21e7ecebdfd3ae778eb5003f879cfdc028017a0fd5da02c, 0x42ea18580e20009e9f00a5000620453e31440002f3fe0f41753f0930008781587a00087c3c05e0009bd23a207f8ff5ff3ff08d0143d02c7c2f892d2790bc8710a18880e9e9f002c0009bd103fc7faff9ff84680a1e816400, 0x3d6001fd0f81561650a8ab0009ed37a477fe4c8ea3fe490ff4ba9284fc9d93d17947a5a10ea5f330714003fa1f06600021e0865e40021e0b05d40002c4de91c49bfc1c4ff5ffbfe1c4001383fc7faf890e21414429499c07, 0x4f70113f1c57fe4c8ea3fe4ae914181cd1ba938e28007ec878180774480c00027b47c9bd382878067ac942154668d4438997d89e8e28000589bc7127b38a9c143c033307acfb92847c85519a3510e265f627a1c40010f0ab, 0xbcff8940304fe3880005e7fc7502428612600123a6f0583889a1c57f88642f093134ff93da332ea7ac4ba7e4b00c09927650c120160007fa119ff1c50000b1378e280071449c064fc3f509a451602651b0e200100137a47, 0x4ee928e99374322751b0ae496add0eac12c49816300042a87443ac1000fe874ab70000b0fc1c57f8179ff05d1263891907a4949c89ba191342751b2320007153b2322688644d0974668c8001c54988a49889a4328c8003fc, 0xe69febfe0bc8c9cf2740589ddf04061f48510da131128f6028004ee90a033e00008782239e0008c8161f87f8179ff05d1c4b193a38d12e8cd1a8ad734001fe05e7fc9d0bca1543300098a4249836dc68007f8179ff07a, 0x88110621000410bd2208007eaf4402895880001003ba40d0fc001ff7230f8003ae75e6d8db00075cebcef9df000801d697887a001fd3ce7ee0480900080c3f52541b000861ff05e43684c5840249501a0d00026e2750c40a, 0x3bf10a144447bb054bc1ec5c6f9e17c182f8001fb20075aed4bc1894428883c06841e1b8be2c02f0001259377faf91b838e8260e8e4ab888800103ab8570000ffb8e71c0022142988310e1fc420007fd7ac430010f9b943f, 0x721120001ff720e40003ac32664c003ba37b11c003d1004014e5c460007fdb2b65000f41fb8052c1114003f7004014d21a40000b1cd3fd7fc16cfc23273c9d1f128049701605137430928582397bf0687d23a49e485363d2, 0x703130003f87a00148e44b000e793a3e28890ba2443e6e50fc979bd65633a25000410800ffbba758fe9d9203767124deb006943c4de800410f3802bf77a0e0473960607124001a488ad35b2c3a88d11d08b83694fc216193, 0x87aa02052184942c11cbdf0bc85c903d23bf06d0e3e44b4988db17c0f712a140e511d13627362696d7c1d44f54b128003fa7583c6278003fed89b100085ce85958ce89c0022592f69b132171e46bf134002003c879000208, 0x10e09d3398a400103b39672001fd3ac1c1144003af11b1400008e850ff5ff05b73c9d1f124b26ef9226c4e6c4d2c1d413392ae227000768ebcb716e0008c81639a7fae793a3fe0b6f8925c0526f0687d23a3f093c90a6c, 0x25d1540008e850a01afc5385b0922a42a87e7921f453001058f0b6467646a2a0007f0f400191a234000ffb646c8001001e13c2000470e586433d8645189f14941c340670615d81e2830be2980043c0780f00043eef019833, 0x4d8f760a9783d8b8e17be7830ce4003fd7fc16dcf2747c492c9ba4f7a4862053e48650a2274508a70c21743e87e84620bf0880de62ac5667264dc7af38ae64c003f57f200c53c570007fd79af3000ebcd9c56000fe1e8804, 0x415078c24397860a4304525431441480043ced0300600008781482900081d5d184000801d6bf676a62510a220f01a0391845841c80002c734ff5ff05b3f08c9cf2747c4a0125c058144dd0c24a1608e5efc1a1f48e927921, 0x73c9d1ff05b7c492c9bc1a49477c7d23a49e4842f21816085d4040a472f7d3643d8368722516e326f919cb8e0530520ac167a6d7cf0b906c0180af0007a0fdc0195e0c00021ebd22f052d71c2f653060390cf868f9e1c13a, 0x734ff5cf2747fc16df124b80a4de0d0fa4747e1279214d90f54040a430928582397be1790bbd23bf06d0e44a2dc64caf4508890b95d43a89c5e0f62e385ef9e0c15e000821be44e000dc9a6c45574000161f8464e6a02bfd, 0x576ba40f031000fe0010052a1128003f5004014658cb0006f6144488900015d12f87ccae1f8cf37a6f400232058e69feb9e4e8ff82dbe24970149bc1a1f48e92785e4309285821724106d0e07b2dc5f1311b63260011902c, 0x7fdd98cb000f76174300587e1cd3fd7fc16d1939e4e8f8925c0526e93c2f2184942c10b9542bc9520d0fa4744853643d5010291cbdf7a477df24488a0ce61942811d0fa1fc4188032dbcc558ac61198c1e06309225439, 0x69713c1d2a5052000c982c3f0e69febfe0b68c9cf2747c492e0293749e1790c24a16085caa15e4a90687d23a2429b21ea808148e5efbd23bef90be45371c0a60a41582cf4c65b5f422784f03900c00a4003ac6bed80f01e0, 0xbc85caa0fa4744853602910a89917831052001fd0e91b092c188004640b1cd3fd73c9d1ff05b7c492e029378343e91d1f849e4853643d5010290c24a1608e5ef85e42e551e91df7c85792a1930620a6284441ca239b135f, 0x2f8001e8bf72f8f58be0007a2fdde7bd52f8001ecbda7b65780039a7fa8c9cf274058ff82dbe24970149bc1a8368710c24a0522a841a5a052001cd3fd464e793a02c7fc16df124b80a4de0d1f85010290c24a1608e40924f, 0x1de2a4003316730a0471bd6bf134f233666c0010433666c001b8329826ce400049326a85988007f4ed077993000879da049092001fc3d102e05c003bc75c4f49e800768ebcc81900005f0c997c000fe9ec193000fe8be3d7, 0x5a1b81037c0400007288e54a078a0c2f2d2c45b33cf7aa001e73f90043cde78007785a4b480040028c518006730a21692f15313061c3f886bd4000017eef39043ba00afe5faa003feed1fd19d1c6e05032f51522f5c8ac4, 0xdcb8e17c182d21c9b3311668f3deb42620eef96b3130def50c2c1769cd44dd06e000ee8dd1ba000f400180430a614003b43aaf58003f900400cf8b34000c45b33cf622000bc0200dd04c37000410cd0370007ec82111221, 0x25eb60c280081af756b3e5826a962704d30a0021ebfd7fc16dcf2747c492df23360f6bd42499351228dea86e7a6f956b06e000f91cf27487af542486e54b0996b2b17a84a9a706e000ee89512a000f91cf27487af55febfe, 0x73cff519274058ff82dbe24970149bc1a836870149614b46407d23a431028fc2800bcf9056a174725509e8dc2ce9880b9b64b90f442a2620c1ba171850f6cc55d1bd8750a2271783d8b8df3c2f830bd4003dd30b0a054c40, 0x7c492e029375ea95cefc1a83687014961814860582392ce988db3110bc85d2d1907c90b95d1bd8750a22704d3d8a799b0007a64e5888004640b1cd3fd73c9d1ff05b7c492e029378343e91d1f85ea8a49091f4d8bd40039a, 0x886cd800405734ff51939e4e80b1ff05b7c492c9bc1a83687014961814860fc2f54ae2c11c9674c46d82f2173be968c83366a30a0471bd6bed2cf243a8986f40024b6731106792a812d440002c3f0e69febfe0b68c9cf274, 0x8218eb1d000ed1583ad400ee9d629f76aef1d7bae3fefc8eea0540cecd00be87d2efdf51fa7707f4ff3cb7b07d8d4391350001e43eb7b0001e73f700a39deb8008502399b43a88110e23c2569d13dea8006e513214c3f, 0x2ce988db05e42e77d2d1901f48e9f226c4b8485f6a291806f43db9185cf74c2c5189ebb9b7c2866d0fa23985001035ee98558833cc28007faff82f21773c9d0c83e27c8f559cb8e6e033c1d43a7a8a799b1c77ae6a18eb91, 0x7c492e029378343e91d18510a8a5e941b4380a4b0c0a4307e17aa571608e4b3a6236c77cc8442851111eec152f07b171be785f060de80080ae69fea3273c9d0163fe0b6f892593783506d0e0292c30290c1f85ea95c58239, 0x1015cd3fd464e793a02c7fc16df124b26f06a0da1c052586052183f0bd52b8b047259d311b60bc85cefa5a3203e91d3e430b0f442a292426f43dc4885cd447288e6bed2db144f074a94c2800058e69febfe0b68c9cf274, 0x3782b90caf50000a4161f84e6615fe05e7fc1747127a37a1214323200087c239bd000ff42dbfe30a000161f8464e69feb9e7fc9d1ee05b7c492d4040526f0290c41a836870149612bc5f17aa571608e40918544c8bc18829, 0x7fc174713514bea1cdeb9156e9d8bca724bc5a1a88007f80a4161f86a2a1cde85e48a3e90d212582e440002c3f0ff02f3fe0ba389190295ea5e42427656e855228ae1f4849a88007f8179ff2724bc1e8b421d3303ed23212, 0x520b0fc18550effd3a25f2d0e682f1302488a12c0962a88d90b8ad77e0012624f260e68002326a2f89febfe0520b0fc18550effd3a05e4bf0010e2142d09dc4b2334502b4de13042e96127954722001190290587e1fe05e, 0x30aa1dffa740bcefc9822812c8d856a1342e375ed0007fc1790c24a1603f509bbf000e45193517c4ff5ff0290587e0c2a877fe9d02f25f2d0e69dfa184942285822742e3e9eaa3a44e000909544b0f54002326a2f89febfe, 0x836001da09e13c001febfe30af9188c1a875031d088e7cb1394984d8180015d4491ed0fd8f41a0007fd8f31e000f39fc8051ec3d8003bc75c5be0a8001ba3b92740500084d0b8dd7b6001a8bfd44e871193e27fc0a4161f8, 0x7fd1122444a888001f244e894a61e9abb54456e1332c894001febfe0df05e074168770a94586b8940007288e603120003dd81aa298084d11d13a2200047506e2035a607109ad00040041621000410d69ad0007eaf4002882, 0x6b48604b23315a84d1a8ee44e001fea1c7ccf89ff18550effd3a3bb0bc97df21304988a1230aa12c9adedc05436914c4c151104d91d24e7dc06d244191b28985fc0c09227944c4f6b51121d44987f1098f35a0006152fbfd, 0x16026d0c23739b0192322700087c1682c0000b0fc029464d45fe9857c4ff92fa870bcffd13a772d09791eb5a1fa919099cd1608601480043cfe82c0f7438d6800391464d45f13fd7fc0a4161f830aa1dffa740bc89d0e3da, 0x89e003fc43a8542f2207fc174712724bca183d16837a9d84ba2846a4c4e6a524ae5510b25615a8c80040047c89dfe05e440ff82e8e24e49794316837a9e9138008000a5febfe0bc0b0172794e6ffcc2c0350a3f509a45, 0x48c3f4000297faff81702c0bd0013828030b00c2227c80cefd3fbdb1fa2c122a371368c80002944e8c9febfe0580b9a88443f061540227000fd90f07744211023282088001190297faff81702c44e7160240350aa00fc351, 0xf69eb8f66e5014003e6800c798ec3f7b4001fd3ce7ee0440880075cebc5cb910007e014bfe058179231304309584b1214689445795442ed44002323f0ff5ff0290580b8222797fea082f2271fa84c580af4308dc98406, 0x5922f000208592b24003ba1782f000208596a38004468750011f08a7daff5ff05e7c8f9a1d90f81cc60bf06f818fed83a0f19283a2242f514a382f90f000fd5e80020ff110003b558103000208630c60003ce0040148790f, 0x43c1042080075a80102a05000ed10f01c038000b240047c21dfebfe0580b93cbff7cd0161d44021ea3a1f8cb17839606b701780020b4142c90011f087114fb5febfe0bcf91f340e2fc1be063fb54a67c64c515dd03c5e410, 0x87c1bba20008781a8350010011f08a7daff5ff3e47cd0398c17e0defed450c951c001043a221e0020023e10ef9a2010f51ca2d02c3f08232e0b3f082907565bea7b0fae1e006868f2571a10412f0c2080053efa565800, 0x77a7e014bfd7fc0b81605e44ef9a0004447c9e5ffa5b504eec7eb5180cefded8af4708ddc889c4f49140896417807020bda1ed0ec87a0587e32df828e83ab2dea3ea5140d5d142f8310d21e4387b0f2c89011000fe889112, 0x758ee8f39c0000ef1d70b8170001d73af2e05c000200774700cd000400eb4cd0fd00087dde3ae0c62f000227052ff5ff05e05c8c808c048069cd25937814928208af4268e477011000879fb0774448841682e47010400232, 0x7a2008963e9000fd5e8802124f68003b570ee1c003bc3146280020776eefc003fe1cb03519373072a3884bd46a2f9ce241885ee5000208532d44003fa212424003fa768ebdfabd10022448010d072a294700040ee5119000, 0x89a8ca1945200081dccc4d000eb8ed9db000045fe05e7fc17513979090880712760f4928e68294fe3f45e3e681512180b73708f4c27a8a894001dab84708001ea4135140e5d13bf5c70bdf8c39314e1ded3e95d3028003f8, 0x79cfdc010e48b0001de1ad35a001d79278a6000148117f8179ff05d44089cbc8481c49d83d27f1faf9a2536f8a4dea2444a0000a408bfc0bcff82ea2044e5e4240e24ec1e93f8fd178f99ea28a072efdf8c347cf0e0ed84f, 0x815028002d665023868ac46181f62d8007741f43e80040034468800052045fe05e7fc175102272f2120712760f49fc7e8bc7cd169b9b847ba13d4545a0002395114103d0be0c1ad70f1622cb078b4001e83f70045762c800, 0x8a4ce97080075e6be250007f0f440b01600089c08bfc0bcff8241798008751005d1c49d83d24a1ba948b12620525950d0fa4d45c10b3dc2bc5f13022b39a9fc7e8bc42af98440b84b84c92c1c072912a29c5a7a904e2945b, 0x1c49d83d27f1fa92a2936f67462a2d3388a4001dab38670001d79388b40010f87060a001ea0117f82f1f328a0bcff91383977efc5f384f8260a42ea202f2120712760f49fc7ea4a8008550ec53894b85c387d8b116582c4f, 0x4ec1e93f8fd1790010aa1d7ccf5209ae11cb035962d909713c3eaa15c20010f3ac09612c003d48000450aa1d7ccb862944f588c003eae1000045fe3d4178f994505e7fc89c1cbbf7e2f9d82ae385e13e098290ba880bc848, 0x11d121514532820796ac2f315061c3b387d2ce000029022ff02f3fe0ba881139790903893b07a4fe3f45e3e670916db9be584c13d5145c000cb16cbdd8b600025c4f542a243ec520000a408bfc0bcff82ea2044e5e4240e2, 0x8008550ebe65c31499c07d8bae11b9bdd81a13d452e1000045fe05e7fc175102272f2120712760f49fc5e3e61ca2395134e28207827c2f7cf0622e800052045fe05e7fc175102272f2120712760f49fc7ea4a178f9a2e0e5, 0xa408bfc0bcff82ea2044e5e4240e24ec1e93f8fd178f99c237386103427b38545158bfc1e5c70bdf8c4a314e1e2f000008fdde834f6e857d9c00075c28050000052045fe05e7fc175102272f2120712760f49fc7e8bc, 0x8702d57e8b500081d7eafd000eb85a8b50000a408bfc0bcff82ea2044e5e4240e24ec1e93f8fd494f9a04c536511784745d6bf08e183388ba000148117f8179ff05d44089cbc8481c49d83d27f1fb17a11c13670cb21845e, 0x5b2f4dee9396c314d07b295c70bcc541870ecddf4b37000821b0b61000f5209ad98bc00050029022ff02f3fe0ba881139790903893b07a4fe3f45e40042a875f345d0fa2d62dc5c827174004321ca2395114103d0be0c434, 0x1faf705e21d7cc37515a522ca5890d2604c45787d19a1345f1352162e102917816832971708a08ba12e27aa10fa2d62f38466f17e132ab60a1c571c2f5f1060614345281a57080040ebe17c0007f0004021478be0022f384, 0x7ba4e629b29562c1438ae385eefe0c18a894e1dc38000bcff85e45f84caad828715c70bd7c4181850d14a0698c2001d63ba2ef1800017082a9ad9b80044e045fe05e7fc174bc8484403893b07a4944de0021513a73414a7f, 0x3811492c0b52a88adc38007eafe4020a88b8001fabd10082504a00044e045fe05e7fc1211005d1c50010ebed2f31813019a0529d83d27f1fa8543ec5e7082690b24a26e2745e3e68b812ce044f8a4960aa22b1411856cbd3, 0x544c30a081e89f0be0c4347cf0e027c4d6be76e30800022ff11005e7fc175138485c28f19b9791c49d83d24a26f0010a89d0529fc7e8bc43af9a303ed0fae1d304321ca238cd09a544858a081e85f0621a4385fa2522e374, 0x7ee010afc65000ee848090000801dd0c1182001f2c2654519000029022ff02f3fe0ba881139790903893b07a4fe3f42787146518c0004b89ea8631000052045fe05e7fc175102272f2120712760f49fc7e8bc7cd0c87288e, 0x870f9c08bfc440179ff05d44e12170a3c66ee1e309791c49d83d24a26f0010a89d39a0a53f8fd178875f34638c916d960bf182242183dd81a85a26a8a8cb198c41234569485c45d2ca8bd2e26002c2fc002076d9198003d0, 0x124000148117f8179ff05d44089cbc8481c49d83d27f1fb0c1eeb2d1cd1943faf68b116554b690a614c003d07a2009fcbf50fe248533520fe001e73f7008398730008baf961330c8ba0022db2c1210c1803388ad17400434, 0xa6001fd3ac204408003bc31a634003d1006010e72a9000fc5dfc1e052045fe05e7fc175102272f2120712760f49fc7e8bc800855f33e582717e134646021c43545670824029b5f124d98ebc590a600103b973ae001d71d7, 0x7a00040297b31a0006089042c8499c0d18acc005f800022ff11005e7fc175138485c28f19b8292f23893b07a4fe3f45e40042af99c3c618c42fdf8c1e8ba14e2db2c1210c206b38846aa62ac563a0cb5bd31731a409e6211, 0x72e001fb80200668cd18007f8179ff0bc072725a93870007fd5635200108d54c56602c5cc68d48207416e880194d5d7b12f348cc0650007ea008018ca194001fabd00062004000079cfe4018f43a0001e73f80063506a000, 0x1e2bd8ebb78194001fabf9004299bc0003466922c45972ec1ce54466f2de0734651c83c4003f9006011e70027eef41d63fa3e67c47215d6d2c4c788e4000f44010033947280045934868def18d6d2d4d9a09225ecc1b191a, 0x17f1762cb976ccda5ef0bf00119c493976bee5c003f9004014f9467000e497db788ba00103afb5f60021c4347e2efc08bfc440179ff05d44e12170a3c66f184298292f23893b07a4fe3f6002157cd0c2173dd81a2fc65387, 0x710e20003f7006010d39a70004ddfe05e7fc2f19791a8d0351bb30207272629ab48d2000ffab4568001fc3d10064b6340007f200c021f372e0021c4347e300008a1544e27414bfc0bcff82ea202f2120712760f49fc7ebe6, 0x525e4712760f49fc7ea4a7cd0e21a3f177e3285fc236e62422e9a38b31a59a3976ccda5ef0bf0010e21a3f177f00008a1544e27414bfc0bcff82ea202f2120712760f49fc7ea4a7cc2fdcbc6934669e2eb881202fc003b5, 0x83cfc61a0117f88802f3fe0ba89c242e1478cde308292f23893b07a4fe3f5253e646432a26b973b71a5af9a30c0635c93638ce390001a71cd196348e4668e4865000022ff11005e7fc175138485c28f19bc610a70010a89d, 0x1e2bd8ebb781c800008bfc440179ff05d44e12170a3c66f18429c0042a274bc8e24ec1e9251cd0529fc7ebdc178875f30bf83cfc5f3c631c90c1eec0d89aa29514658cc620919802bc8ad7c17c17030517a168322fc000bf, 0x7f88802f3fe0ba89c242e1478cde0021513a0a4bc8e24ec1e93f8fd178f9a308bf7cb04e1346460318df3b847e22420f4561c8d7e2e8928b2d985f8007e3184148117f8179ff05d44089cbc8481c49d83d27f1fb0c2173dd, 0x1180010ec607f8179ff1797da980cd2150fa9289b8bc464dce11bd48260e4e4b871e305d5a107347160b94536451a4e51d0605184003ba2e45c8003925ecde078800864394472a228207a17c188690e17ec4d8b839000011, 0x4fe3f5ee0bc43af985fc607da1f4af21a4c05f0cd09a42d06468a5845e39230bdd81abe162387170e118b22b8c714c46123518a89a925c4d4838f697f8290ae0b13f780ad4320bf000879d60640c8000ffab556a001de08c, 0x7f4f39fb81002000008bfc0bcff82ea272f2121100e24ec1e9250bc8008550ebe626eb851e3370a62fce04624b1181f6c194c08584d05300014c08bfc440179ff05d44e12170a3c66e5e4712760f49289bc0042a274e6829, 0xf5185f3b847e20e5dfc61000179ff0715f0f4c62b618c20020001142a87414bfc440179ff05d1c489c2427a2ca9150d0fa4d4228bca762c49803d27f0209105f8fd178f99eec0d5f0aac1c84f708b840020075a6fc5f800, 0x2bc5f1313371ba8ace68fd178f98259c089f14a312581401f4990b542cb8630c645562cdc210d216be1b0bd314000083c237a8be0869097ce2cd7b29d8b0091912e97d22cc0021e048090003ae1662cc0005e7fc5e424276]
private def sub_c_0_1 : List Nat := [0x16aa89a918116a0021d42317e41e1d90d212f9df8c1883d0be1c1c47102ce3298d6162d4002085782cc004000228550e8297f88802f3fe0ba389138480a69e8b2a454343e93508a2f29d83d24a2485893027f0209105fbdc, 0x7f88802f3fe0ba389138480a69e8b2a454343e93508a2f29d8b12600f49fc0824417e9899b8fd178f98720b57bb0357c1098c60e5c20a0000ff05e21d544d48c09090002fdfe05e7fc5e4242760f42f20021d7cc8c9b9839, 0x4a8588c427a4d64dcb1a4b4a49a8aa0ae42c044000117f8179ff05d44e5e4242201c49d83d24a39a9fdee40042a874148534f4914b2962434980af0101f45f12226a17e490500c142d0280b22f0a6000504000228550e829, 0x801dd1e916a001d73af27c2800021e768ebc31062000044148537fc8710a05e0582c0453fc4260b91c8eb474715ffa790ba001fe85d7f814c0002980089c08bfc43a8542f2207fc174bc8481c49d83d27f49473429a5a, 0x85f0e20c4345ec001eea2b1404ddfebfc090178313f1830efd13abc3d853459ab42fe83a17ae1000e114e890578001daaf753a000313fd8260e4e4ab444e0007ec3211d1361c4348304f85999e5c70bcf480028207a1793e, 0x478cdd3fa4a26e9ac4e81044a221159224b02d6181e97bb0b87eae1868f9e1c1ec5ed1360a0b30fb19615c1631a5fd7c36e78432d069ec0010c1351f80228fc7d25e438ff5fe048478cdc2f26b0c413cf60b37bc5fe332e3, 0x640b840026a4bc0450e1797faff0241f81c49d83d24a26e9ad1f8fa47827414a7f0208944422b2449605a8fd66e178314307ba7a4f604f7ceaf1f883977e7b000029022870313fd7f81792f1790909a8fc0e24ec1e91f8fa, 0x1fa1897bb6111cf95193733920e55a1c9000189fea5e640d38e4c13072ad1b080040eda1900000529a8fc011438978bcbfd7f8120712760f49fc7ea3f1f50c206b388471557b2e17083421932d5ee001fd3ac1a0340003b5, 0x4ec1e92522b1400a47e86246409438be753afc5e9c5d6bf1644917f04a00103b6b2fe0015dbd37ca3c54ea935691622c97f1a08395342f04a0940021f75a0d17b8004bc0450e1797faff02426a3f03893b07a4944dc14a7f, 0x1f48f04e8294fe041128884564892c0b51403f59b8625069692a4603922417b8257babd9f3a9d8302395d94103d0bc128004bc0450e1797faff0242760c4094473205765040f07185ef9e0c0250000450e25e2f2ff5fe048, 0x4649292f3d31847246544d54d0e06500076abf15300075eed1fd3ae77840077a406be5bce48000228712f1797faff0242760f4f9d4ebf17a7175afc591245fc490004d497808a1c2f2ff5fe0483f03893b07a4944dd35a3f, 0x15c8585a8a01facdd192276e6668482608c0248a6c5b1a232a2e2f65a4b4e1c02500081d69ad3000ed5692d2000f39fc8041eabd80021c4bc5e5febfc0909d83d0ca1e31622caf67e30d21c44d8cd1946500040ec517b000, 0x4789143d33713a9fd250fd0204dd128884562809125816a7b012c3211c7a62e0920fa241b0810000a997ec38124000f6025022871febfc0bc9a92f1790907e0712760f49289ba6b47e3e91e09d0529fc082251108ac91258, 0x7107b0003f57a001c91000020044149ab04a9293f924440249fe08a7fa8506500042a8b5fe82e7fc248001ab0605a0b3bfe0bcff10d8eb474715ffa7904a000088294bc8711fa6a7fa188bc9f81f4ff10a8e24d617824276, 0x1260000824a2489ca191880220a4e9a5a4c0668e2bfc42a2c85e05e1142693f893434858752624ec8959b9234564892e0164b0700f4c5c3d81f4722fd32637a1c36f711158498007f4ed06f0de0010c0474326bed38edc23, 0x1c8000080110529c92512412422849a141faff53f8b212600049810494491394323100441488a428ff4311797f82c92d2600bc1213fa1a4c49d8753374888945f89842c0592c1c03d3170f607d1c8bf4c98de870dbdc4456, 0x4508d4988cd4a48580715447895c91809000fe9e73f801c038003f57a2024048002d0044148e47fc8502f08a7f81051c8af4e0a01ff9854b67a4003fd0f4ff02f2204e09214027c37a7ad3b27a4508d11a93119a9490b154, 0x4ec189772f81bca2827839708be0000624e48c9b98397a904d492fc000ed1d793c47e0000801105224cb41e9058ff90d3fd0f43a9fe2154402291280950c910241ec1260013828625074d3b1ec000ff9febfc37a9d93d009, 0x4ec18a183dd81abe03eb38846e1027a8a326379a545365109c68af80000a539011428ff45927f1fa5e5fe0484ec1892523f5f90c1eec0d5f01f59c42370813d4928a7ca64c6f3046503418a00081af7408a142f2ff5fe048, 0x1fa3a9ee337246894af22b2f83345c08842c970990bf4b07018a2f8464dcd7e4237a904c1cc53658d44689c45c70be0c43487107a1cc5a5d2db9ed378514c01d31070fb1716989300064c6f38b6dc00008a142f2ff5fe048, 0x52ff5ff21c0580b84522d248928129e904a00008829020328499683d20b1ff21a7fa1e8753fc42a88045225012a19220483d8040000ca126040c40110529c9251241242290a3fd0c45e5fe0b24b49802f0484fe8693b262, 0x3d21e87500944a7a4003fd7f81790d25e4d45e4240fb4ec9e92587a26e928650000ba040148257f8179103fe434388760931149782409d4f40940005d0200a5fe05e4343b1100e24328e46da1615a9a92b1241260002e811, 0x4281781608a7f88b4921214ac7e0c2a8004a000088290ba04012a147faff04985e440868710ec194620f4979090be13d0100008692d26033026925a161b6be00005d02004412a147faff1100e20521790d0ec19424d39286, 0x52040b28117faff02f2201c4175392860f43900d0ea4d024d0aa194726f06d9244508592b00a0ba001fabf90140280008a012894498007a0fdc0d01a000ff5fe1882f21213b2620f4928921234a41740002902059408bfe, 0x774788a2000758ee8a20ca000fd90f0774421642da531260010fa0075a1a02e800020044148254bc870bcbfd7f8880240e24d69d8b187a4fe0940002902059412bfd0baff02f22042438843a394322b4921214ac09400188, 0x38cfda02910f6d7e2443085d08e1d37967e001d688f680000474326290c19c32d8aacfc0034e67504d8a0003d232e1f9e65f043c979e9000821a02f8000ee8f31e6001058a21e23d31a0f4800410cfcf4800410e80f1000, 0x3d217465c1787ee81e142e0a27c17c2b8848f080035f628ce43db40038a45e10007fc179fe05d7ca6059d2b80a2e800005e7f8615ff85d1ca2399fc5154a07e0a41682e1459d39d826cfc0020873ae740008e8510c9940de, 0x1148e47596445a484923fc08285cc402c0ba77df6a70490a01ff93527a616018934849893e268194eecf4b3f785059f841483a844bc2e385f060394347cf0f21c20a798f0c3a152308cfc0021e0e81d0003fe7fe179fe185, 0x76ab09610007e10760b4140ba17a1a3f183107a0fc2084283de240c7bcf9561ab10c2184003b5586b0c0005e7f8f093ca737ff00d21282776f080005e7f8e78232624846d9e100005209429bfe0bc0450a0b0426040b2a1c, 0x418001fc3d000846ce88007e107565bea82d0a902a11828ff82f3fc0bb0f21c3d8796f320f1843a21d5f88747cef11e1a0f7deb8de02c2304b0cb5b576946e43a80075a6e4dc8007a000802983586001e8002006608c1000, 0x7a03d0f8b081e4421851cb6ead40ae8f4000eb0db9b7000ff82f3fc0bace8f80515701fc000ca7fc1742f3f083a84430c3c8701d5e641e3a31562f9527e2ce9e220c860f0c3fb4f7de795a0075000ed5043b6770829063b0, 0xbc0450a0b0426040b2a1c1148e47596445a484923fc0826201605d3befb6018934b4110652797fe908f487519705e1fa117401fe09c245f10ba33b1473ad98db86f304b0dce0f433f0303a800006fe400bce00af44013f7, 0x11cb603db5f69713cc11d1000eb1dd21e40e1dc3383a54a6055718200032e1f87f1ed0ba0b85e7f8175f692f848c759d0f41bf13c3797e652a947295d000eb86f8df0008219e0f4000be08792f0fe0019f9f805209429bfe, 0x308f0c3a2ae000b8df733987c6a1ee9a432ebf9994447b4f9609b5e3d20010019732e0002f3fc088119cf121248621f68cb82f0fc3fc2e8523d8ae9d11befb98ea5088e05e04a610f6214f495d000821729e9000ce6140e5, 0x7e01861541483a84565c3c870815f53cc83cf2dec3f13ecf9ccfa0f4147a5280174c221572a2e6280020b4147ce83d71c2f7e1075570722a4f0d728007e08460ec16828ff82f3fc0ba5e171c2f8301ca1a3e78790e1053cc, 0x18905865c1787e50c3fc2e8527443a80077450ca18001801742f42a8286a210a0f188a786200004a14d9f9f87fc179fe0290205943aa730882a808a1c3108505808a472591cf2624263ad169212481050b82c3befb4aec16, 0x6780021541682e5902f3fc0bafb6170f663b0e9ceb700de5f8cfc0c6280019f9f8052040128110a6850581654382291c96445a484923fe0bcff020a173100b0efbed0ea9cdcf046088988553141948a1170854c24d5283ee, 0x7fc179fe1211263289205d7da1bcbf1f0818e85dfab841e1ecb5bf12930bd452c20be17c0002c2ca9e5ffa7385505a0bb1421f0e897b3c861034f831877efc61a3e7274829a493a0005902f3fc0bafb5ceb700de5f8cfc0c, 0x7dc5909085e7f89e539bff1266f09d43f19705a0a05f58f0e9d033c0be001a4c0e1cae80001ff6fad240031e570f5d638003fee095c0007fc179fe1211266f04542e7bb0342f94981c1ee1d2ba0be000ffac729200206bdd, 0x410c6d8d80004a14dff05e7f80a4081df0228710a0b042e594452394263ad9f9f8058620b23c20ea33c2f84673c8b49213d4a0fb82ebed6790358c06f2fd031d0a0f3deb8ddfc392d6d789d0007fc0b0b288a45a4909ea50, 0x8530280033f3f009429bfe0bcff0148103be0450e21416085cb288a47284c7582c310591e107519e17c2204645a4909ea507dcfb62344025e4ea0bc167e10a908ba08231a01f9ba52f0241507b8864e8001e2636741d0000, 0xc5087b14000cfcfc0250a6ff82f3fc052040ef811438850582172ca2291ca131d60b0c41647841d46785f0881191692427a941f73ed27514a0b0cb87ec508793a0010a9d043f1966ea0487b8150a0cbb7a8a4001b9443, 0x427008128000220a4081657da094ef8537fc8710a05e0586205808a7f884d0ba2d472490b20eb67e7e1e107519e4f5283ee0be1182213a874f5209b1487e32e0b4147410463403f374a5a0481f0741ed788100007fd78af1, 0x442f3fc7fa8501482e0580404e266088276018415002bd8a0000220a41605e7f80b83aa42474ff50a21c2c90090ba3924048c4ea564e62c49d0000bcff0e2bff4f21d4000290bcff01702c3f06154005f000ff1fea1b, 0x2b00021543f196fc23441140acfe2d1b962c39606b7067e000dd9b978a6e4003ac3766ec002b8850f5e22b70606f760687b58abbe0845a0010aa1fc3a7a904d5c4287af114cbadd6070403dac8592bb85eb3f0008005e8bd, 0x47c41a30c3a6b6634ba30c8c2001001742e800065bf047c41a2ec61373184003016b6636308003fed6dad8005527298b4261cb03483b221a7161e7b2e8ba001e73f800434c698002e05613309c42e4d89aa508b4001d7958, 0x6c0d7ca213900109872c0d876b20d1add65e4e4e81390010ec83c0d1cb09a15375668de1e7b2f8204e56e119612f7a31b4b5a01ed642c917ab20003f57a001040c63000fe1e8002232464003d31864e56407b2720021fa05, 0x62e1be081d0556b25ce01c7ba8d146340612000ffb8059200087b1d1ecb2000029058179fe02e0ea9ce01a820208f8832790229091d3fd428872153a087e72954c118d032d9fc5a623186130e581a4e56ec3a0c0d6cc6974, 0x196c24000110520b02f3fc05c1d5213fd4288700823e4e641a01a8212c4e60b0cb87e8456443a6126de2e9390008f8832790bcc26130e581adc1ce45a8aec458c060234b75848003fed658c00082e9e43a85e7f81758c316, 0x482e6e1e978861025a7ae385e5b9ef35e2d2cfc0023a67ee820b0cb42311dacb3f000d658b40d738e6e1635900113c8139b62f035ac80088caa584c5d20d13d20b9b87b0c206c0969ee99ef16d79ec1e0f16b67e002239ba, 0x3950463435907e6e94b3ee03e9416e93d34669d713860f656604939000800ac9590011a208c1682904dea43a0bcff01704407f00d4b01f074e3978c2e0f6ae9ac800474cfd6443f197059f8414741074e52a93751748344f, 0x6b28f93ca735706f2141a432e24d6eb3f34f179c3340700001dd3ad400518a2a5167e00008829058179fe02e0ea9091d3fd4288700813973c1104ec030828b54013715e84d0ba391f8cfe11c3a7a904d6443f19705a0a3a0, 0x8d104609bd48740a41605e7f80b83a8117fa8510e4034e6a004e84115e84d0ba3919e37dc035921e32e0bc2e4220e99da960a8e000021e0a8150000290bcff01722d0830fc65c137a90ea118117fa8510e02c02072a08c68, 0x31b06e25c2a52cb7cba0560c0a95b040d5d4001f841d82d05209bd40bcff01706f8420d40fc2f5d4b760c1bc19c68e1a3355c50e06f41e5fc2d17500075e2d05a0003fecd59a800826f503d9705c486d330cf13885e2f000, 0x7001114123e4e62588345e5d48442b9b721c002089ca87508e1fa1121e0f633c291ec7982bba6520bd8873220ae001e70020064388700043c0f41e8000208f8830290bcff017273826f521d0117fa8502e8cb6b705975445, 0x88a0a9552ea0009cd3cc3f4230a887bf085d0a47b1e65201ecb845a4369996489c8201810bb0a19f11625ad85200018c060100468b8add6be239480004005c4b88002720441482c0bcff0170754848e9fea1443804208c68, 0x7f80b83aa42474ff50a21c0209cd480cb82d0a8f133472f15ce81440acba9adac31025d1b491c000011fbbf500af41fc11b10257cb0082238b804080019705a15029058179fe02e4f30e808bfd4288700845a8bcae08d3d7, 0x3c50a07288e6e4dfa174678523da0806061512d6c07b698d89cbc57074a4147c1404e438001640ba17a1942811c07ccfb7e818a78d1959148e554800075a29052000672b5a1707b5747880010e826f521d1390220a41605e, 0xc0ba8003707390a07288e3a0df9840605d4001fe0de5205906fa1b5200008e09c4728d4662900009e93b39e2380009c8110520b02f3fc05c1d52123a7fa8510e010874f520990e2381104ec03082a0057a1342e8e4678df, 0x22ff50a21c020c8a143d788ace5b837b5accfe174100c01ec3fb4c87e0a865b6555415815000850ded9919432f0a99c800400650ca0007cb09984335000cae16c2e6e02383db4b6440017542e6e4e7e143d788a741bdb0a, 0xac000d19a70acf759db3472eddc2b0005c41ec2b42811cc89a5c4b25f0b9a685600069cd1b703c50c21712f6eecf99a0560000442f3fc7fa8510e2ea25ec8a143706f7040303357ba0a8150005d44bc1482c0bcff017075, 0x5530463405684909991428349115b843085cf759f3346ee69e32ad76a61ed554030888f93ca666924189a851518921150a4680e9828800668aa4e52736ca11184a1174d0b1550000acb5d9987b8502399134b8964be1734d, 0x7f817472a8c07407e0bc1482c438000290828e4578a40000441482c0bcff0170754840409d31442e145dea70490a009ac034cc110288000bc0441482c7f80b83aa42274c510ba3a04aff50a21c0ba0409c90e52033c151ca, 0x1e809c67aa35d40709c80082104dea43a4e639606c3b71cc681d4118d0a581f8261968457500043c098130000c10421d03a74505d71c2f82cfc20c42a82907565c347ce815f543c87042cbebd8796c34fb0de5744e40005e, 0x8790e08597d7b0f2cfb2ba6ca378ba30c21c00188a171b4a314f40d2170507a41619e32c6a21165ec51998008ae1514b31400046a340d4604350004136221790b8da7f80b9398440581d52d85d8201809ca8c53d03485c14, 0x2720002f3fc0520b8088250be1447582c500291fea140ea9cc4ea8516085c6d0cc4964500825b312904de22e182419dea1c2e0c451aa430881761d41321c4e59983a74505d71c2f82cfc20c42a82907508acb868f9d02bea, 0x6cad3623aaa0004380885e7f8ff50e1700520942f8511d68501702c500290660754e6275428b046a85c678de2725f4000290bcff01702c500ef42f8117fa8510e01005472954c118d0159f2c24696c8a1842e88acf95d2aa, 0x604a8c1f85419684599800890dc16c80021c0442f3fc7fa870b817d8900a4170250be1447582c5002910a0754e6275428b042e3686624b2280412d9894826f1170c120cef588a350bac058b18d7ca4a96c959542071b842e, 0x300000885e04a17c28bfc7fa8501482c05c1d5398eb5002904ea8516085c6d0cc46aef50e170246438beaaa84d0356c9900389419c93d21c0006a3110bcff0220f467715d99b391ca2380faa26720003011a5bace4001d0, 0x4e63ac5209d50a2c10b8da0884e61d4133c4aea140e511d0b87a01f2e6cedb011a2e600233c2e8ae741478550a884465c1607f0a9bf2050c0f15ab97d2e6b0db3173000eb0b9973000eb0f197d00087c2a855000f41fb818, 0x696ce5f2b490010ba0687f6030fcc6b655540002f3fc0880b0170754b617611c3a826ce61842e0fed36229746f302550c62864d00950e18b678c002001c2384000290bcff01702c500ef408bfd4385b9888250be1450a075, 0xbc0942f8511d6ff1fea1405c0b1400a41981d53989d50a2c11aa174b68700c34927a281283490000442f3fc7fa870b70250be1450a0290580b83aa731d6a005209d50a2c10b8da1988d48a24377a92c081731bc070f1aaa, 0x77a1112d8106990b9d0aba11c6361d36588edea049596980006a3113209cd6cc3a826ae87b30331ad881d31482d0a8d417438ed30003ac774879fb3b50ee885110780ce0dce3ac038e00065a11628d81c806062800014811, 0x115ce82c56d2002173dd6b7040e840f71f0a1b300081af758bac5822d6c0008e7a6dc207c0d820b158bc116ae000148110bc0942f8511d6ff1fea1405c0b1400a41981d53989d50a2c11a91448685d25817140940c80cf, 0x7f80b939b717210463441607eb760a29603edc40002c0bcff0170756aed99ceb708503940fb8f186e85c02f28aed5c004100c0c5d5403f04c32d08ba1000d99b80e56d2e71c0411820b15c78006e10a1ce38f8230a579380, 0x58adca088f6634b14000290bcff0172730220942f851228ff50a0eb058a005209d4861d5428b042e92c0b8cc46aef50e0cf140940c834c0f6d5e1d3d4826e3e082ea6d2b1608b1a73e3d9a60006e315db4aef1cae3c0005e, 0x692989a601104a17c289147fa8507582c5002904ea430eaa145821749605c6d0cc46aef52da1c0ba0420806058a1ecf181c3c4ba84730d58a0006624b58a6400e2502a68b860885512904832c500104209bd487478975428, 0xeaa145821749605c6d0cc46aef52da1c0ba041ea41358a78c3db8f3200712815345c30442a89482418f1800826f521d05e7f80b925a731a878c0e1e2574dc6144291ed15d6fb0389678c004137a90e82f3fc0520b939b9e, 0x221781285f0a2ff1fea140520b0170754e63ad400a413aa14582171b43311abbd4964512d85d020d5cc801c4a054d170c110aa25209063200002f3fc0520b939b9e692989a601104a17c289147fa8507582c5002904ea43, 0x553046340565af090d19a7644b92144296e0cfa183346ee0a80005e7f80a41727373cd253134c0220942f851228ff50a0eb058a005209d4861d5428b042e92c0b8da1988d5dea1c02078cc807b272aa80e34b672f940b800, 0x854814ba3c56be5f40b8006e50b82f3fc05c9cdb8b7e8af1a14b31407e0fc003721ed0a42f3fc05c9ce16c4b0acdc57945727200208060550c281f8261968442b000052179fe02e058a01de85f022ff50a21c2720a83d9ca, 0x20aa9a5b397ca098003490221781285f0a2ff1fea140520b0170754e63ad400a413aa14582171b43311abbd088e792da1c4c4d300b8de0550e9ea4133c50a07288e6e50b87b0f403e4e43d83f8201802b2a86c009c13055, 0x81a1fda698d04e5d01d30c0544180b8003fec381500031aaecba42a82c5c5b233304e000148110bc0942f8511d6ff1fea1405c0b1400a41981d53989d50a2c11aa1721c05d1513d73c451219354c45cc0e0de4385b86d3bd, 0x4302c01380043cfd83ba224427e02d8ad5008a4168260000a40885e04a17c288eb2280b1fe02e0ea96dfea1443817408273500e78223bd1483304ea4350a2c10ba351b44380ba2a27a4d53116e2e63780e02687504d9cc2e, 0x50c144000100220a42f02c7f80b81285f0a23ac0bc030888f93ca7a07e3689a8934a26f00b8004a40986d83f000fd90f3fa0ee8851107842e9252902604e165398460544dd428f7160850130004ac8605802a00094ca9a56, 0x528b5290971348d5142164240387500947889444809000ff9fe8e20a29e8bca760f49289ba2d496948cc2824b42690b2122a83692a23c23a4813510e000ff4710514f4a18f61790f4a0d2519826e92c2d8007faff0de848, 0x44014471062524641f3b847e2089df990000041fea1d20cff00884f0e23d0b990b32000103b212e600211c135240d5d142f8310d21c00e1fe4e40020764c3fc003ae1fe038003fe0a6ff5fe2200a23893b01043a16d3d011, 0xa6ff1100e20a20410e90e4e41e93b27a0228f5428e40126f11409747216c9a2161300a5231984d858d0d0ea44ae45272562468f0500fd17e418311936224e4c84262e6538a69e3708088c80003fea68f18000a69c9febfc, 0x126f11409747216c9a2161300a5231984d858d0d0ea44ae45272561403f45f9060c4640f644862d035b984b78ca24c80001a908dea413524b881aba210104617b028304421a0ff8707b0003ce0060108811000005dff3fd, 0x6def196aabf8510b497943814024000177fc14dfebfc4401447101043a41a18bc66de94a11bd4826b5a193886e876ced80062cde872a52000ef0ab15600005dff3fd0a6ff1100e20a20410e90e4e41e93b27a0228f5428e4, 0x7b2268be26646a218cd8004ac95c99190000801dd19b0b60000bbfe0a6ff5fe2200a23880821d0220a53d05b21c8f542a7217e1e8722761fa024de134450919272164ac25ccc0981408e5361634343a912b91320558ed993, 0x43a0255ba762f2a18148ec424a144c0bf4e40451ea1a0b6418311702b08f1330f02023384d36f44a8643d9bc450919e319857e9b07288e87ac11ea1391e0000678ce49c338003bc75c4048080075c3c07800043a6f08ea19, 0xe2efcb9bf120f0d15386919c000780177fc14dfebfc4401447101043a0255ba762f2a18148ec424a144c0bf434418310112c66261ea34478d50808ce7a88949ca5419c001da3af16e950000177fc14dfebfc44014471010, 0x87a920670dc600894ac07b3b602400017020ff9fea1d0520247621a7f88815b8531c4145090114ec5e51ea8550c640cda463309b21ea4e2468f0502281302fc2d9060c43c0c9b1119c405a508e7bc89425bc64a8a609cb84, 0x1f69e9258971b68e50b0ad1e0001ff3fd2f29d83d2b74949e89ba4b4323ec5721219c0000bbfe0a6ff5fe2200a23880821d20c044148091d816d5ba1a4249d8bca3d50a9c9430bf130640cda2848c938cc0a02469b11e163, 0x20874149702dc5611e2667b23e8df09748c9390d212484660050084d88e4b185b4904586e1db44a950050007784588b000758ee8df1be0002b97aa39336001fabd10100200000902eff829bfd7f8880288e2020874148ec, 0xc4c45a513914612e12b54708a60c6be509f1521543f3c8d947d00002eff829bfd7f8880288e24e41e93b0f043404004a1215a66d3643d0229085fa1d20c0298000a0005f00bbfe0a6ff5fe2200a23893907a4ec0451e809, 0x4909f11e05b1b84f512a5401464c7d1586de28d5fc257a84e40400002eff829a720f4ff5fe2200a23893b0f04340a408a3d020025090ad3369b00d27c01464d210083128f115a481b88952a13d4be25d1c85b87a2fd0e906, 0x4403880821d4e41e80423515a848050fb010001fb3fa4468910e87842c8486da4b1d83a51980a00005dff0537faff1100511c49c83d2760228f40481043a418310291e08690924215a0211599b17e97d3609787a068c4a39, 0x5761a582c3485f060850007f44287d00084b09de9bdd608ca6130f0000f509c8e9000ed04588b000859090db1d83ed25817000ef1d71b5012000080177fcff429bfc43a8807105101233943008010000048177fcff429bfc, 0x20cff0199931d3095c20f02b0428c63e55241c582bbf5c70bc9c9ad706428000107fa874830f084aff00403360909a06a926c41c5828fa77f0bc9c9ad706630003af3184e40010684af4dee8c2608dcdb110714612c7d28d, 0x3b6002139588c4dce0684f51476c003385ecc187fc65870e20c600014612d448a30007e02fbfe0a6ff4710290208740b8ad45666d362720228f4040090f49d91aa5f12e8e47621a0349209e9894790f50c9bc48c16cdf08b, 0x4cc1781713a04a9e8758ad000020198090228f4080293f017dff3fd0a6ff10e8e24e44183d27602e2b515a3533622d2fa6c37c25d0ca393783b02da4643406a1ea4827a4285198c847094ed8a300002019809708dccedbdd, 0x9ea289d000096f194485800087c1582b000fd90f4084481e11082b0861613902b000859091341d892c8e8000bcff829a720f488008a3d0524292311d4ce9a00d10a000179103fe4f814c3d27221400008011052ff5cf3fe, 0x4ea143fc440179ff0531c4040cc26c4be418040330522690c9bc49c280c643d4343b221ad887e844a1c2a7e01916a8ba3362e8001ff53666c002001742e8004253b6630003fc440179ff0531c402019809708dcdeec0d, 0x81dd50ba000418518080660401499805697dcf3fc0bc881ff05350a4744d2193788a02c0ba1fa16d4002b0000a4cc0104beff02f0a37fc14d4291d440641391060100cc08a3d27439447173044aad452a21865605d0ba, 0xb0044278e50445cc27800708dcc2784f0000a47e85b1c81600000801228c56bfc0bcff829a2050a640712720f4040851984be0a48e89a4326f1270a04504181981105708dea4130b0a481aba285f0621a4381fe2e97b02b, 0x66418500e94d813c723d37badcc9d34e8650f50d0ec472321f3bf18303fa0f18c8410e0cdbc47106b0278007786c4d60007686b0cd80040ec90c600075c3f87f00040ee949d00043278d4942629c5cc720000bcff829a72, 0x202894199061403a53643284b0f50d0ec472321f3bf18303fa0f18c8410e0cdbc47106b0cd800010024518ad7f8179ff0534e48807105850a0a4c810a3300412f91d1300443d09a4326f11408b17e0ad1ea4e2468f080a25, 0x17e8f491a3c0563a4723dd7a613c25858130405129934d866dc20c829a8e5948ec2b08695dc3d202000040091462b5fe05e7fc14d392201c416142829320428cc0104be4744c0110f42690c9bc45022c5f82b47a93891a3c, 0x2e6fc61cc261cb0d1f3b2929a0390513941e66de1b835c70bce60e4000ed0d819b0010e0070ff01c001042b329a00008808066418048a315aff02f3fe0a688142990020428cc25f0524744d0e24e41e90c9bc49c2811408b, 0x96f187200e0441c5c200e000efcb9bf120f0d1f380e0d22514680e000020048a315aff02f3fe0a69c9100e20b0044199060f4041429902146612f82923a2690c9bc45022c5fa3d49c48d1e0a00563a4c99341c8f7480bbf, 0x4c413c0003319e12d44a2a11812c003bc24a12c003fc0bc881ff0534e43883d276056000830a30100cc0481147a040148ad7f8179103fe0a69c94287a320428711984be4744d2193788a1270a02468f0458bf0563a42c04f, 0x1fc090120007cefc60f42046a0450a0293182d9ed3e91c8564780585a0354732eb5bc090120007cefc60f4387090c872aa659a3087200040eabc5b0007cefc60f4385121ec2c2a12b2e1153432116001d78b60b0000b816e, 0x50a2c11c8da5042a8fba4b3788b86084b3be090459735183245b00084d034858f4116000148110100240702b7faff82f0257fe9087582e42828d428b04720fc6d2821547dd259bc45c3051a9df4b6f908303347af9c458de, 0x1aa0000410601203815be4052ff5ff02c0221781282e7fe9087583f42828d428b0472369410aa3ee92cde22e18212cef8b67a904d4629e1e842c5b0000104180480e056f9014bfd7fc0b00885e04a0b9ffa421d60fd0a0a3, 0x3f0520b1716c8c34e801f0000a5febfe05c0450a0101aa5647243285007e0a0f482c5c62fc241970b595a110f70a5b22e072f0b04a3741aa001febfe6e6e386486f5dd0503dc162e232db221185839000425652f9613304, 0x4807cb9c2681a42c7a01f0000a408bfd7fc178128eb4282c05523505c8e4fb9df7fe96df2008066040f78d51bca243daa12b207c7210b842b8e179ad706c7e2c01f0010507a4162e2f961336461a740720000200a47288e, 0x52ff5ff02c0221781282e7fe9087583f42828d428b0472369410aa3ee92cde22e18212c0825f16c07c1d0240000a40880801203815bfd7fc17812bff4843ac17214146a145823907e369410aa3ee92cde22e18277c8323d, 0x20c0adf20297faff81605e04a0b9ffa421d60fd0a0a350a2c11c8da5042a8fba4b3788b86084b46a77d2d8330200920bb6282cfc04718d7a6f9615414422ca5b28de1eca85521590d6a754608b0480000410601203815be4]
private def sub_c_0_2 : List Nat := [0x7c80a5febfe0581781282e7fe9087583f42828d428b0472369410aa3ee92cde22e18212d400104be77d2d82485cf7606a8c03f0da1bc230750be0b9ad82cfc21521116cd940f800586204ba35d16c00008a3d0100240704f, 0x6c4eac378e4000b8e178d50010860a0f482d17e1214c196f9e1ac3f7e2be20f4298401617685800017a183dd81aa321b43785f0621a3e787107a1c8b43cab35f7aa01a6ef974a0a8bed20120000228f40400901c13c8302b, 0x7c80442f0251d60b91c8da45c3042583352223115214020161718d58310d1f3c3883d0e45a1e57de22ddf0e40def4db10580000a5febfe0580b9403ff0bc0450a3e40100420c1ad8690e20f0b43cab35f7aa01a6b99f2c13, 0x11c37867b2903e0005180806602408a3d0200a48300e056f91febfe428178163ff05c09542a8248477c581f71543ac1f8da47297d4024b3788b86084b09e07c9529104816158be584cd8946433192038000297faff816008, 0x30e090000117faff82f0250520ba01a4b7c80400fb62576d7c37c6282837a0b0cb4227821606072007c000da0200a4473de7a6f940faa18c4385960ca2548b9b98c18463c5a79a372ecbc8d0246c807c003ba280090003e5, 0x7e12cf729e57830470a2e54232867ab101c0006abc18307bdf384b000fc0fa1866c80fc0000400a005e89c1384d4c1580085d0f601bfd7fd0da1b8d58301ca1a43c87107a1cbbe0df05e0b3f085484565a056cafa9e5bd8, 0x58095380fc03e00008a3d0100401480906628c0721d47cf91fe8ad38a111ff21409ea152da428061781602e3be2c0552804960950b8fc1d63692091c4730f4c4a6203f0c2173dd048aec473de31af9415b6587e8461542b, 0x4c48709ba4a03010457a174ac551269bc4830f53a83367eef62804f0baf7606824514aec67be55620900000801c6d9dd8107fa14dfe21d0bc8807127619cadc8701f0000380fbfe7fa14dfe2864400380001101c90c1485e, 0x2092cdb2144be274521644c48709ba4a03010457a174ac551269bc4830f53a8337dcef427b5f3c118a1606023433d9502400007dff05f0520b02f3fc05c1d52d81104a020073bb50500d400fc02092cdb2144be27452164, 0x1485913121c26e9280c04115e85d2b15449a6f120c3d4ea0cdf745009e175f802411cf4df2ad619ea848103f096200120003feb28258003fec401f80004807dff05f0520b02f3fc05c1d52d81104a020073bb50500d400fc, 0x2097c4e8a42c8988208af42e92c9b8251f88712b24a67e5500c24d3789061e82442232e0b4142f03560c4347cf0f1053cc5ca0900001f7fc17c1482c0bcff0170754b60441280801ceed414035003f00824b36c8512f89d, 0x19705a1520583ab2df5024010039dd9b605207dff05f058179fe02e0ea96d414035000450a0104be274521644c4ef50e04f8790e1e5bd830e7d9b2824000020073bb36c0a40fbfe0be0b02f3fc05c1d52da82806a0008a14, 0x8ce5f5b139211c0900001103eff82f0250520b1fe02e010039dd85f0eaa0a01a801f8041088cb82d0512d8248690606a9784824191d83341f0850a25f13a10457a17148592281b643813c2ec0c7a6f9550a9219e14c00211, 0x3a10b02a2a3520bccd19a772a14c0001f7fc179fe02905c0b00400e77617c3aa82806a0008a1402097c4e8a477a96cdb21c09f075088cb82d0aa0a024868fc60c41e77e356103c4412f0cd32100a6f35e49592e882db2c2e, 0x10eec2f8290580b83aa8280697c4ec5036c870279062040fc25880096000123f01970fe1501103eff82f0250520b1fe02e010039dd85f0eaa0a01a801f8ef50a0104be2752dc5036c87027c3d2b25c51db64066cd1cbc57, 0x3eff81605e7f80b80400e77617c3aa82806a01de8114280412f89d8a0e4179c570b00002981f7fc17c1482c0bcff0170754b6020073bb36c0450e04f0ba8514804b5420cc0e2750a8000123f002207d0a00e020ff82f3fc, 0xe412d508334769d4428180389408f93d45cca06504b000091f80cb87e07dff05e0520b1fe02e010039dd85f0eaa0a01a800228500825f13a10457a1777a92d2d8258a0a4067b2867e50e16af88510b9c5872000091f8029, 0x4381781605f09eff01707550500d403bd048fc065c3f8541502c060328d9025c2c0100002981103e8710a00801ceecdb0297fc17c1605e7f80b83aa5b50500d400104be274521644c420c208af42e92c9b8251f8ef42785d, 0x4380945101214b00603829000020744064d2870b082400002137a47020ff82f3fc38b00df0a734be04519921154fb00f8005109649981100091d3780e0605d53f01000002138a49266038000290220400400e7766d80fbfe, 0x496964b11204ce150000087faff0de8482669e1249280a60010aa191b612c0000803e9ed23a6f01cff1fe9c57c4ff9398757fe0913f2361628b414c0047c911f181223c9152a93303e00137bfc7faff9ffbe20ea7152380e, 0x1b66f012a550bc4810d05f000fe9442451f01600021f05e0bc002791304c91505400091d3780e03e179ff2120a8ff41804b46c3300f80048e849ff3fd0969bd1987a4fc8d8299751621502a00001097519a6f48e02944134, 0x7c49ec2a00003e91d3780e0528b44d0542500bdfec037fc9edff8244fc2c50a218800f6d220991da9141480003e91d3780e2681509402f7fb00dff27b0beffc092448000a50a0290004d10985f13217c000084ba16122c00, 0x4a226ca9a394309585885f000189ff0bc7f80b81601f30aa002a00043e1680f80001091d3781f0200a5441c52682690c8100000389989942e179ff0300a60a40001f052151fe05e7fc0413dab743ab04b126702000014c03, 0x64a0a01a812c81c92e9b650a90a02032000879da0320640000421b4baff03924950236a018930889a53c9354a26f08f23e100000b20eb4361c8000080c4ff8160bc7f80b83a8544b659138a49502482018930889e49aa2a, 0x2bafb48f12182cfc030bd94ad0aa0a41d422b2e1e4382f8815f53cb7b1078fb3f187cf9e1420f3d2290000080889a51f1881460010fbbc094128000084faa060188b0009d53cb9e106000040627fc0b05e3fc05c1d42a25b, 0xc4ff8160bc7f80b83a8544b6a0539a802c81102521b8123ad849ba59032e1f8ad0000205e0627fc0b1fe02e0ea1512d88b2c886d2e8721060cdf321c4289084e21726a33c9b24845494526a500946f0650a38069cd36b9e, 0x1023c1898d38b0cb9e788100100c2223e20ca092d974855058b88cb6308442b9b71e00012dc2e81ad348798d2e8c307480082d0aa08060604aa4e50b6694c3ca20f66c6390002a939469cd1c3f4230a8db99470c33800008, 0x2c812a15269436814759b980a3a50e2d93102044080087500c2223e20c204780810003c0c6b0369a3d8780001d296d860f01ecc0cba42a2e2c35b01d01e00012db4d21e5d0780008061111f1068743a6098e520f0ed81ac3, 0x1c8000040bc7f8189ff02c05c20c198751029ba018491d2a05403093745900f8f019686e1dc3f1d6c744080043cfd90f8770b28853984505c9d0748000102f1fe0627fc0b0170830661d5cf1b74e6844c2c031969f53e416, 0x160850138000c1040d39a3178ff0313fe0580b8418330ea1512db02394aa4723ed2b2e184090647c0fcdd03f001040300bc7f8189ff02c05c20c19b020ea1512d8ad806a082227c09433865c167e10a9028e41026e4832c7, 0x4e91c3b8b01b0860580007ec879fd0774428883c0591ee9ce010464ba86c4e0eb4843600021e7f41dca9a530b23dd0e4022489b4580007f49546c04447c47933a692c80a8003f643cfe83ba2104e0a82ca7308c4dd428f7, 0x4b622cb225d0e420c19c030929cd25a6d2420989aa4d2a68612b35a1141ec13c166366e9acc5d6b713dcd82700096c65c1787eb221d35b67809c003f643c0983ba214441e10ba4704e0a82ca7308c2c142a5626e0980021e, 0x6b4229f6a730922901f8720670a9d043f15a32c1387b6b2741b338008c00004410178189ff02c7f80b83a8544b622cb221b07e09c222464d29ccb721c8007347723e4309288f0b11240fc000080c4ff8160bc7f80b83a854, 0x81aa3c230000102901f8bc0c4ff8163fc05c1d42a25b1161c8b208306700c24a734dafb423416196e421fa113a10b16402769511c13800010189ff0bc7f80ba01a4b05820c3a8544b622cb225d4da4841313549a54d0c256, 0x580b8418330ea1512d9ba4e700d3ea822c86e534ac72dd0010e092000ff81607516c1b15c4057ae8718196e0d80021d44025eb7e141976f41b0000cb82eb261fa118231a16403d36f0ea2012f8baa5d6f9020d90a1b83dd, 0x7d6f600343c5c70d1e4a09420f0c03000010189ff02c178ff0170750a896c41833116590390a407e09d410444f89a42504682cfc2153a0422814e52a98231a0360923722056390604e00004416854815f8211178ff0313fe, 0x4e150313fe0582f1fe02e0ea0cdf083f5046ec198000102f1fe0627c2ae163bd788b00181a1c2e05b93483f0000221543f196189ff02c178ff0170750a896c221ba80612540ba00e40cc0042a87e32df841d596fa902c14, 0x87e32c1984607e1120184950292cb20724369b5d03ed2420983612443022a293591020010e35a1ba9583600087511a2012f08d145bd4328503943608e70d1622cb0708c0004a4555c01b00045d62cdec7284600001a1543f, 0x12ade632895000fe4020037f0015e8bf514e7cce712d6a6b7c4a895000f39fc0051ac2900000810305865c3f04e189ff02c178ff0170750a896c22403092a04392c888e1184900001009c313fe0582f1fe02e0ea1512dc2a, 0xae000160755910fc65c16741149ac84a000020138627fc0b05e3fc05c1d42a25b10305865c3f422249f0a734f2b25411b708c2558e8724929c49aa4809443e171e66dee6c7085708c00234411552291eb8f65becc20db97, 0x88d0e81904634e68c13aa919c32e0b0338bae1a28833000c6d814162dc2050e400124000ffb1c102000040bc4360c82306082009c313fe058ff0170750a896e018497c292d36bed242098361244302282543a6ae1ed810ad, 0x85d0a4e88570000212e8754844d925a5b4da4852b3ed50257430c168710aa0a41e350fc507be708c0000425d0889a53c81826a9401f8000100c82306082009c2a0627fc0b05e3fc05c1d42ba820889a4490ce0660fc19800, 0x45c328ae86155cfc21e438422f320f1527e283172827000020310bc7f8ff81602e0a81d52d85f04e20019be64388512ea4213885c9b03f80692d369214ac2a9f089d082fb424a1b19e0c8230ca45c3120b0cb82f0fca187f, 0x5820c2fa1b4ba1d42a25b80692d3692104c4d4362502480c800008178189ff02c7f80b82a0754b617c4021b4ba0c8138337cc8710a24213885c6793607f00c24be150304925a6d13afb490988082958550574a04d530885, 0xbc0390b3fe4e2120ea40148626a00215064001febfe0581d4170270000205e3fc0c4ff81602e0a817d2e82703820c45bee0649181993542e0a84da2d4688dc6601c0009452815306600004027178ff0313fe05c07045bee, 0x5485d2aa2d1367351ba4a1620a8001351ba940400007fc1790a24213885c9a9364a017c003fe0bc86c0802c7f80b8222790ea09077246438851210a31386f10ba5126a15c000084e2974b20410009c92513607e000043fc, 0x5400004010082ff82f02c7f900c170444f20a92488b26a8a92889b47215e0321c4280604526947c480de093030001ff05e26a8a84da1307e20058a140ae000040107fc0b02f3fc05d00c222790ea104b207243615c2f880, 0x4f05d5298ea4340616083105400008041030ff5fe1bd0900a8d58304f0060000080201040c3fd7f8120de85e0549f43d2782c68ec752125830015ba421328e44d0874ca0a800010082061febfc090178fb99850ab0407216, 0x26e9c92f1672489b4458000200a52d883052000040834da59090249106000b292149620c00008052a20e29341348641480001075140a733567143abfc7fc0c0242781000000427d46a7ac2b8007f81790b3fe0900403d03f, 0x6b497849000010ff02f3fe0206ac180931d88544d2883a81213c093000ff02f3fe060040d58294e692c4d2154706f04c2534f05d49ba561260000425b0520412f9c5134ff10ea190bc6f1ff21a4a63b0baa814ac22c49000, 0x4f03b04989842c4c86da511460011c23716224c0000802009dfe05e7fc9c52480e3a81210b0990640a93e8572ea2004925e4ac59491a6d054000040924b6041fe05e7fc86849a71502750240ec42a269220ea4f01e8b427d, 0x4342c00001004eff02f3fe0540c0d58a34f0248ea04115a00004010030ff02f21a1d6ff8181ab4b69e1391d43ee975338a343a855229881622691e8a742c7349913448c9440c8a3000f41fb8190320010c22c06029c00272, 0x200825b16cff02f3fe42c038d58300a6a212e93423a92d2ca1d2a894091a6a6b499d421622f29191e9cd198001fe9c57fc9cc170b60000201501004eff02f3fe15a120bca5d082a10580923301610a89a15a000b20eb, 0xdbda50fe0fa404000fe868fc4809d75f6de07f00075c62c808008703d17ec4d8b83f8003ae31c3d0000081b1079f8c4a1c83c1e78d8000ed5d38f0000ed5918e40000221c45619c3597b0d8000ed5d48d6000ed5928ce, 0x25a000040fe0face22ab2d23e3d09280076ad188f8000bc0708708e23867c108b323a0000410f23504c8e00076ae908d00076ad0c878006e6cb20990e0000202c09d1b04088500020264c4fb000fa3fa18902000ef04f89f, 0x2ea928710410384c92885b2143448ec307bb0349292d864510464532b2b59940d57ca64e1baa22dc0000441835b0d078438299135940f42b2001de1d62980008094013e5100037a57f08e0987d670cb218140000dd196c55, 0x3568dc241795080706c1020b65c59f9740faa444fb112fb09a06b3a2e80002f3fe2f0a30be8712fa00103acf2fa001daace2f000198b4a2e8001d621e03a5c40000804eff02f3fe0606ac258eb0a65e54205813a8dc9a19a, 0x1d612c29a5d08233051979508660f59c02ea1610e8e24d4928cd09d31013c91a372dc9d5309224607351f9741c23448ec307bb0349292d6510c8d399313ecc9452ee5df04e1bc11176e281500075a2ec5d800010179ff030, 0x2870ba149d131c00144aa10f662c003f57f202c05800010590c4a812ca9b0c398700061dfe82e7fc61c002c11650007624230e001da3af3ba6180005e37aff8240304f02b40000802007013bfc0bcff8151ab0602b509216, 0x19aff82f2130d84912b40430c860081ab18811a0b0cb82f0fca187f85d0a4e884600002140bee4e611014a4b4da099fe8cd7fc1790986c24895a021860206ad40218016f906001c20c6f1140c482c32e0bc3f31633c2307f, 0x52099fea7308821d1c0cd7fc1790986c24810442b9e3109849aa5001295a02186500860058727da119140ca2bb059f80618550500341d4230f21c205788f2e0c1f67ce67d079e9016000042817dc9cc220294969b4133fd, 0x88e78133fe0bc84c3906c2486210c2564c2618049354a0fb8c700b19e128c5c3a88041065c1788ecf204b660f602c004167e0019d02110fe6e8824090f6410001ff598410003fa7584103f800010040c3a6d2caa04d5a4b, 0x10059536a5f2c8624e2a494b8ff1608b20bcadd323fe4fa48cbaa56016000040100820a4c3a6d2caa052580b7f8b042f1bc7fc94c180482ea9c805800010040c3a6d10e595409ab470334600854969cdf6841052071f23fd, 0x42c179fe02e496ff539844502591368264361b0922561548b865072058622023c24302291c1867da1049e8dc26a5751dbf00c307508c3c798f120c2e54180a40001001696c493fd38aff93982e01600004029020104059d4, 0xc30f21c3c4797060fb3e733e83cf480b0010582f3fc0880401704a7410ea201ba8ba41025000020178393fc05c59016188784ff4922181148e1f6a1b08810465c172ba33c2543a88ecf204b660f62000000801604066083, 0x49514cac9255aa1f59c1ac8acf120f4390520000401001633041a160bc0b1fe3fd16c0b940a734965903904473c09936a1b7da1b092188430958451868082a9e122e37832814a507dc2020b3f08550500341d422814250cf, 0x13ecc977a8a5dd04e088bb86ee280b000010179ff0303568dd0d0eb0905e542058134858cd24a02c9442d8291a23608099313ec003e8fe8620580005e7fc0c0d5a370904761812525b0c814b6f28027c148001180a414800, 0x2cff5ff07505c058000080206ac058184b6071fe05e7fc868180eb146120bca5d5087dccc1eb3801607124a4d48750a89a3344909184f3102290b23702c9d5309224607351f9741c23448ec307bb0349292d6510c8d3993, 0x4ad011e12181148e0c30aa73cfb405c2083cfc61a43c4a017c9ea6110a8b86515d7e0ab9089527980580000802002c0c25b02c9c4071d404eff02f3fe434858240990ae1e93c0ea80290c4d40042a02c0000b03096c081ab, 0x826ac56bfc08820d25bfd436098361244ad010c30aa7fcf9005c2083cfc61a43c7ce2020b3f085505108a0f7986a03a228308548058000100a92d8100826ac56872030591369657f8ff5ff21b10692c132730881b0c4124, 0x160000402a4b60400c083082070d59644da595f6a734962b5fe072436f91fe84404cff8361882488612b08a15461a02238784059f700b1944a9172281801186798b89f145b780b0000200b3ee05496c0c0102c89b4b2a73, 0x75a7a00b00001602124a710bc07dfe3fd30aa04d502e4fa041ea9684529310e35a10f000e6a5e4d68612b89c10a84d130dc020000058080bcff0c281f4da9b0c48100000200802a4b60604180b5025953698742c178173fc, 0x940000404f0bede02780076ae582f80076abe8278000110e01504654d1702500076ae602300075e63c1500004d0e21a3f104e0a4c63cf04c00103ba8052001d71ae04e0020f3f18680607f8ba5ec098003ae36406000200, 0x3789302d8862e0c0027c310940980000b0109c4083fe7faff02407a4fa5d4288164bca04b421d20d0012f9bd4da6251d8f9484668132492408584d2193789302d8862e0dbda504a09e184002000f813c0004a83cfc49c84f, 0x1f29451d81a02000004271020ff9febfc0901e93e9754bc925409684da4810b08646a184c989e04c0980000b0109c4083fe7faff02407a4fa5d4288164bca04b421d20d0012f9bd4da6251d8f9484668132492408584d219, 0xed5b50610002e05e01a09ef7606c3751413c0000804c1284704f000ed5c984a000ed5b38260002e02f0bc18ec1507b510340000400b4929c4083fe7fa1e9fe27d37a120ba8514bc0997a9983d687560a1646684890954, 0x7cefc60f432054bb8253dd0e4000040fd5c63560c14c0d90d1f385f8706960f43977c829e187217508c4a4553361d1290d10d800103ae80e8001da1d90e40000580802d060c514c0be1b00000809e3560c14c0be1862c861, 0x310982009314a23f5f31be16a1843e86c034f9df8c1883d0821c07208d1703e3c47ac0a413bda5f209c000088b0690d1bf183d0e138829395119ed3e904edf84002a1a211a2e2f65a009c0020768a200003bc3b41f000008, 0x207ebe70e4fc60c41e1ab0821c046861170254281ca504cf28a82830e0b2ff1970d414800016020c2bfc0bcff83d0574e21200821601c98d0d0fb43a12c452492a89f4f5a2837a5d4288f9486735188b847622119968, 0xa23e521be601c98d0e9884c1004df0bc4930c17b02a7a830dcdb732740e00c4281ca1c4849586510b46892f148a2545b2708c0a80021f75a1982300075c4981c000044e2c7898a0540002f3fe0902f072a8a0700889d022, 0x43a12c452492a89f4f5a2837a5d4288f9486735188b84665a0c42608024c5288fd7cc6f85e0b50520686ac188690e0150ba8462522a8180e8e6c68bdd81ab10148000160220c4348789c5fe1bd0bcff8240104341e93e975, 0x4a28c47e88817009c1487d09eb8c6ac18868f9c150186710c01c38b11c089a73d4030000044188690e20f4392ac629af85f11cf4dbc2fe070001a536f2b00a80000801609cc2bfc0bcff83d0574e21200821601c98d0d0fb, 0x35404114a3301c9d0112632d097dcf09771a088000084929c4bc93612c8601100001002c082494e26145abfc0bc6f5ff21a42c1e8240fb01c12caa27d0ae8753188a2ea7acb41880a28a119a601f30051da4337c4c5f31cd, 0x6b41792f3fe09009c0000b30a2b9fe2150bc3ed0d022000021388185026a93e82204e0a5fe02a37a5a13835a4bc2c80c000016ff10e85e02e0a8003fd05cff8148000160b00bbfe7fa5d5fe21d0905a12f0270000200c281, 0x7faff80f8384be129439684c64d5ad25726c0400000850ea20ea04a000e78e2a7407000005bfc0bc6f5ff21a2ea144240f94bc90cb440043a0b0000080200601128105209dfe21d0bc3b10d027000021389aa0525a13ebfc, 0x2604c003ce7f204c098000109c52481007e061fe05e7fc5d53eab743a58934a152462291602700002005a714920401fbfd30a0a5f13fe4fa0e00fc041541290a2354ee2700c00001002d24a71020060112813549f41382c, 0x1328e4070000109c52481007e061fe05e37aff8ba8484fa9e15ba1d2c49a413a643128693180e0648587502202604c000080169c52481007e061fe05e7fc5d53eab743a58934a150909dc0703242c93d6089a2468682523d, 0x8aa0400000b0109c52481007e04d409853eeff02f1bd7fc1213c00e4ee0610ea1515c2c50922c1d48ecb1a6331048d3480e0000200580e4e204d409857f8179ff0488003ed2101800002005813502615fe05e4e20390b0ae, 0x2983919d1ca35b04dce02c0000380580830aff0940ad16a3c00c3e90300000580e010615fe12815a1045a91d8604b4084381e9079943f10263c00c3e904e001dab44030001d79d80260000700b010615fe12815a2d46b11f, 0x5a20c800008016038c2bfc0bc8590904b16229cfba5547e3ec940ad48aa10df3fe0608dd2e8884d00b21842e0210e20f3f17ce0600d33479e04c6a8e4395118d6b9f0580000700b30aff0940ad16a4700d0d58300619a3cf, 0x238ce9691808261f5a7027000ebcee0480000200700b30aff02f2121f64a056a453eea10df3fe060858258b146e8745e0b5868f9c0c4386f0f3e0f0321c804c3e83f694230d68d560a83da8832000f4dea3dd69c0fc003b5, 0x19cbd81900001c0220c0d57e2efdfe12815a974b805e7fc2f03898041e2cc1600001002c071857f81790b2120962c4539f72502b52e9234aa8fcb80fb43a620582455086f85a8271c20b0193f183cefe1c0108611717b048, 0x3ee4a056a5d2469551f9cd1f6874920bc81a5cc389803e0c120bab40fa5c99aad32201440000e0bc2f04719f0422cc2780001c02c041857f84a0568b57e307a1c02c06508c8d2e181a1200000e016020c2bfc2502b45a8d6, 0x1a216c244347cf0e02785184615c7f8e60be00103b890ae0000400b01c615fe05e42c84825bfe0609c8588a73ee4a056a5d246954e68b56e70c028b741fe3982880001002c07094552615fe05e42c84825bfe0609c8588a7, 0x3f26be0fba73e27c8531d65d253ca833e0cc000073fc0bc8590904b7fc0c0940ad310229302360821840000b01c020c2bfc0bc8590904b1f6ff81812815a9753c2724ee7dc58841160a1053a6348a6f8919704aa73413b3f, 0x7f281dd7bae008f45fc3b52b85e88c32c3d4db1a79fe25cd18390000100c1253008a619a12b73860f759c4278ad07a26bf11e90d036000002f450fa07560eb9da3af76afe5fabbc006014013f81224ad4903906eeddf91fb, 0x686a39b415c2f4cb0400e0106000023f979c1e9830f5100001dabae4bad3dd496c0f4000059857f82f03a4512e2a843a000016038041857f8179ff0302502b4bca843ee9fcf58bc16ace0364301a2c8039074000fdde8001, 0x6de5fde23d6154001d7157146001d63ba3322580000b01c020c2bfc0bcff81812815a5e5421f7494735f34234ba2f05ac347cea383a08312434440074000eb8b6092000fe1e8bf976a81dfb804002f41d63fa2567043d1ea, 0xbc8487da1d7fc17cbc8610604a056a843ee9fc7ca4a3d68592e8bc16a105f69203129d11b23b480b19f31cd0b08c1c88747e30620f3bf1ab0821c28e072359a8a925150c229c3b238c799f8d186b0fc4b30078e28e0e209, 0x42c8486d2210c62e8e0891256bc03d1ea686da0858715562e8000017f2f39cdb041e42e8003f77a0fd5043ba4007fc00805004f44b017b3062097a206704708e5b5c1040013ca752c42d80000b01003a09bd487508cc2bfc, 0x43ceb1e73f77a0f4503804002fe43c2210c6d29b78e003a2e87195c62caace08390f4da0f507a000f41faa08008005e89ff6949cc5d17a0fcbc0401c1736df4f68ba000ef1d73f643efd5e8bf841001000bf976a81da5078, 0x7f4005fbbd0600d507015c6f41cc003bc75cfd9fd3b475ef45fabf700a005e720875aee90021f3fe8788022408e9143c2210c670848883600c0c73905210e09d928a422809019030720dde0aad0e60dc003bc75c87dfb3fa, 0x3ee2c9108304fc2b90b2121b41712e9e71041e81b873174ee4fe1fe7707e8b536b3aaf10ed3a968c4b81b80076aebdd7207768011fcbbc002f40013d17f07ecfcbb83fa7f8b636c3b27a9e234e3ac461a13a32582e8003ac, 0x8005fcbb540e401f0a2408e9cc7c2450f0854fb8b24420c13f0ae42c8486d1e70b818c1b955600380393543824ad9c1ea686da147037000eb1dd3f643efe9d7bae40eed1de3b5008f45fc1007c289023a731f09143c215, 0x524208003b575eeb8013f979cef0020017a081dda24a24e7ecfc9af770e9cfe9fe1e61e99d34e3ac5e9e236c3b21e8000017f2f38023f77a0eb1fd2073d43c9b631f2be381cc87a000ef1d73ba7ec87dd7bb4758fe9e8bf8, 0xc65dcc427e15c859092362644506d25145454ca323017201d2003724e1984111828e349a73043d4381a332d3fc57db6037000ef10fbf640eeb9d7804002fe5daa4a24e2e43c2210b818c3d3b976e7f8d9ba93d4d0c64071, 0x7f2f3903baf768fe9db9fb7707f9b615f2f446cb632d6d038079312618400410007788790fbf675aee9003f57f0f3800bf9758fe9dabaf75c011fbbd040e6fcb12733eef84592240f08841824a08e3e122a150b8974f38ab, 0x3f6ed8108823d43299601d1980010fbf67f2ed4020017a081cf5078442d0c5d0712f4da06500043efd800bce7f201103baf75ceb1fd3b51ea7a83c2216861c410bb76587ec703b854e1a45d00076afdc023d07f0eb9d6001, 0x3d4ed9b40522b8075960a6000004023b5778ed1d7bae43efd4013f979c820fdbb83fa7e47a8a83d4ac49e138460ad9a10b90a429879c1f5a883c63a990a40010fbf67f0f4503baf75ced4020017f2879d612b0f08841cbb7, 0x3fc7e9dc0c7000ef1d73f675a87d0f3ac008fe4028017eef39d7bb43fe821dd2007c289023a5d4e679cfb863068074393383d4cb0ce8e3392a295108d2aae09c0a0603a001d7bae008fe5daa07002fdde821e758edc411fb, 0x41e901f942f2de7e95dbb82f47f9b601d000ed5d7bae40eed9a19fb098ee42700076aef1d7004002fe1d7a1f43cac0ff3b868c7e8a393b562138263f383efd026000008005fca07560ebdde3ae76a7a9a185241eee5f942f, 0x1220010f3ac774fe9fb21f00afd5e8bf8768821583bc76a01000bd075eeb903be144811d398f848a1e10a9f71648841805c4ba2c13f0ae42c8486d11446c928f38ab0c6704e10912563305301d5624f1180b953231c2728e, 0x2aa42dbe0c7000ef1fb21f40eeb9d78047f2ed400bd07ea17048a4a0f08843192711a1e9dcbb73fc6cdd49ea686d383887e5241e8003f879c005fcbac7f4ed5d7bae008fdde820723051c6934e6087a87034665a7f8afb6c, 0x76cc48388c700087c2e07a18e1e8003fa758fe1e8004002fdde73f918e7a8790dc2be5e88db2d6083806380040eebdd70047a2fe1dab6c69e7f8973461b8001da8017eef41d63fa76882048b43736d387795c0e438180316, 0x7f0f39d73b50f08843197a236da063b461a45b1a1abb0e231c003bc75c87dfcbce40e01000bd00b818c7904c6d85e8638e700087dfb3f7008f41fc3ac75cebdda3fa76a81c3c2212be46d96b461c07f8b62a5772c04fd900, 0xa4001e80017f0f3903bbc768fe8ffbaf75c460693685765bd201001aec65180c9172a287380077887dfb3ae008005fc3af40eed43c2210b818c738c76d87f9dc3463f651c9dbb7686ac4388c7000ef10fbf6008f4103801, 0x1507a83c221174460a43680e21b5db1fb3f4ee43529485e529d80ea406670cebb35c02f85d000410ed1ab37c2aa3a8003f9002011da20775eed5043bc75cac0f50e7686ac42913c772edd181fe172321dc2993f483df942f, 0x7ee7fddd3e14481e11083046c859252150b818c639ea1501486511828e521b40ba0e21b4afbb63f67e9dcc2f0d45294a3b01d480ccebb35c02f85d00043efd9fabf97a0fe10f3b575eef1d720741080002005002fdcffbba, 0x76080dd9a0440c2f9e4a9c78e1d8fabc80da001e73f8002fe5da8047eef41d73ac40eebdda3fa1a451c8c3b76d07ecf53b8098db0af96c65a3818930c2001300021f7ecfe5fabf843c011e83b575eef1d720741080002801, 0x778eb9e80017f0f39d63b47f47fd120635228542e1181a413036abb54a554703281deab1450c90ec001fb3f80020110f3bc40eed1d7bae76a7fdd62007748210f9470f08591085c0c61c436bb63f67e9dcc2f3f87f8a5346]
private def sub_c_0_3 : List Nat := [0x98c64a7007000fd90fab0778ed5fb8047a0fe1d73ac002fe5e720775eed1fd3e11648903c2210608d93f24a0b818c5d12711a1d9588ca09c1c038bf285e7e9dc1fe6d857cbd11b2d8cb5b40e01e4c49861000e0001fb21f, 0x758ee9fb21f75aeb9e83f575eed1fd0017f0f38ff9627c28903c2731f0854fb8b24420c02385c4ba9145827e15c8599fa121b44511b03749479c558632ee6203d0340e09451515311e8c05c8075229009390018e148650d2, 0x4a29006ba301721c0f50a811a51c2607624e39c36871528ed8351fb77201c003bc75c87dfb3af0f08841824a0b818c652b10a449c46800778eb90fbf675e2c9120784420c12505c0c631c411270ec139588710e0001de21e, 0x4e88910d8eb0b28e93996503a001de21e774eb1fb3ad43efe9fcbf5008005fc3b575eeb903977310f84b12241649cc318780b811c559f73ce3e110a5d42a9141824a1609f81b8ae42c8491b1141b4cfc0e87a00e0d090989, 0x43e621ad0b600e3a5120b20b80740680700087dfb21e01a160ea0474e8890b20774b68842d00d00087dfb21e7f4fe5fa83408a751108b05101dc1827e1563e11a23342a034068004e859075a3a0680010fbf643c974ea047, 0x7f0ebdd73f700a005e83f5768620bbb5a00e10cda2214381683c068226401352240b2f853982e48e9bd3f12108a910089de1f886d09a4510c4805789c4668a90c08428a03c0aa4e3240d8ae17b0fc4a43cc09370014003f6, 0x15a5e5421f74fe3e47da5d16a38468b388604387288e640725c380f00002c0700830aff02f3fe0604a0569795087dd2513782708c5abe77e3079dfc3844e0c86b0a01a30c087807000ee9d63fa7ec8790fbbc75a801e73d1, 0x52a0840aadc67e68cd205b6fc408518070000380580830aff0940ad16a3c1f48182a8d0928c300b6ce00a80001cfc5fe05e7fc4a056b348cede1e78e4394fa41e39f52a531828d50220000400e01708cc2bfc0bcff818128, 0x16a8d8208b00b69806c1028c028e12b7a01e0000580801c615fe05e4243ed0ebfe0be5e4308302502b5421f74949fd0b04b4ba2d611c3a7a904c5526000b1804e93746c8dc5800701e3601943883cfc4088f0394f69f483c, 0x2f21841812815aa10fba7f1f285825a5d16acfc6880f13a160028344c0259f698984a901b9be68610359c30462d159ef46601e0000400b01c614943fc0bc85a0ca2a4243459f8077fc0c05685f2f2a10fba7f1f687425a5d, 0xb03ad1b2161b47ad183913ee2d44883f1f69fc7ca4449412d2ec2502228d6b4536f45c4468c70220000400b01c615fe05e7fc0c0940ad2f2a10fba7f3d62f05a86c5425c4088000160200700730aff02f2121f6875ff05f, 0x1b84b63281d00002c0700801e01cc2bfc0bc8487da1d7fc17cbc8610604a056a843ee9fc7ca4a42c9745a85800a0d06d2607da625203e639a0462887269d0c06e12d8ca05400008016038c2bfc0bcff8182122502b4bca84, 0x7fc0c0bca843ee928f5a5d16a074aa2510328a0e6a4082a0ba1811a21c13c0e800010038058b507e615fe05e7fc0c0940ad2f2a10fba7f1784b59c4328ca43a3340d87115a1a34a83064c4f8d55150dc170000101c9a7430, 0x822c13046003a16c70a511b0550170dc020f784935400e0000400b01d094c2bfc0bcff8181283ee9fc56a5d16b0c1cbaf669ce6def18d3261f1803168bb0561db7662a65102c2a05c0000580e011180c2bfc2502b42085e, 0x15a9745e0b5662a85f32401108c11f81d392ce9f282e000f760697d03a000b8af74ea054003ed8c098007800016038041857f8179090fb43aff82f9790c20c0940ad5087dd3f8f949485825a5d16a01c0781513a4dd1b237, 0x7cc179ff0bc0e24346428a06e0000400b01c614943fc0bcff8bc8154240c056a843ee9fc7ca4a3d685825a5d1782749b89046c2c02da512a80ba0aa407cc73544a308160d800008016038c2bfc0bcff81812846e7dd251eb, 0x380400b30aff05e2890bcff8181f74944a13fa1642412c56a5d16b0982606d55610c0000e01002df31857f82f02f3fe06084875a3642c368f59f7494735183915124a13f84b15a9745a88206e13a1306d5560f000391, 0x42c4a00ab3f12c16d3a01500002c0700830a4a1fe05e7fc17cbc80702a8487da1d0c20c056a843ee9fc7ca4a3d685825a5d1782d41b05800a3ac1a0da4c08d84b121312945203e639a8c1c883c86010c4690f194a3853015, 0x680f98e6aa15128c20583600002c0400e02a01cc2bfc0bc8487da1d7fc17cbc8610604a056a843ee9fc7ca4a3d685825a5d16a8a13a83439a0357bb404802747f415110cc40eb5f7162381a00001c02cc2bfc0bcff82f979, 0x1f69745e0b57cc73550c158168ed4489068016117a371b40f021c3011a43c6528e14c0f000008016038039857f8179090fb43aff82f9790c20c0940ad5087dd3f8f94947ad0b25d178cfe0ca2a068065301203128ed202f7, 0x26e241632511605501702e0000200700b06c01cc2bfc0bc8487da1d7fc17cbc8610604a056a843ee9fc7ca160969741e2403122213022500a2741e000016038041857f8179093fe0604a0569795087dd3f8f94947ad0b04b, 0xc20c0940ad5087dd3f8f94947ad0b25d1782d41e02e476901f31cd5428c0519541408a99434013eb541700001002c0703600e615fe05e4243ed0ebfe0be5e4308302502b5421f74fe3e525216096974c4c154c00140c89d, 0x160381b01500e615fe05e424ff81812815a17cbca843ee9fc7ca4a3d63ed0ea160969745a82e5ee8ed2218913a4dc4826046e3f80c8884a25511823f650b544f8150000200580e06c054039857f8179090fb43aff82f979, 0x1c615fe05e424ff81812815a5e5421f74fe3e5251eb42c12c7da5d16a0b86388d05c0000580e010615fe12815a179ff1795087dd2e8b57a83314982e0000200700b30aff0940ad0bcff82f9795087ac0aa3406805400008, 0x4fe8590904b1f62b52e8bc16b0982606d514d48648340000380580830aff0940ad0bcff8bca843d60c0fba4a39a8c1c88584249fc7ca160963ed2e8bc16aa462982e82717c260c70a40de2e3e7528fc43541e05c0000400b, 0x1f6875ff05f2f203c0a8d100e1841812815aa10fba7f1f2928f5a5d1782d4209203129d11b2c64769002c2f77cc7351839105cd011503406c0dc410a61940b80000809c43e180360000380400b30aff02f3fe0607dd25128, 0x604a11b8ad4ba2d62d8365ee8ee0a88809e10c87bdd06c001daae70860000580e16b16e191857f8179ff0303ee9289427f1780d810ab15263096dafd0780d8003af2760f0003285aa27c1a000016038041857f817909216, 0x6c2800280001002c071eb30aff02f3fe0607dd250b52509fd1b8fe0688fd140ad4ba0da09c5f4602211daf718f0c1cbc5c5ecb6e191a78cadd821aa9612c2c4a8360011a208c4583712d6f84300002c0700830aff02f3fe, 0x7fca000f80700002c0700830aff09405e15aff81800504410560a773305e5420050000200580e30aff02f3fe0604a0568b542c8487d84b43a17cbca843ee9fd250f90c201c078151a20b93000513a2411b2371c23f81a453, 0x7fa5d5fe2c615aa201b0000161780fbfc500f881700001002c0a9793a6ff94401f4e0088110007ecfe9112210f09213f9351ee85d0a09c044000058072f274dff2730bc07dfe27c7c40540000801c02d4226e15aff1febe2, 0x8e000070084ee01525a7326e93c1b1287fa0bc128434ba9b422843000fd910a220f09dc9ba1849e27090a174743682280001603817825250ff5ff01f00a59a0126c42e4846d23a0860000580e0109dc028150449d0173fe, 0xb2001f342a00c8161fbcb63c4482900001c3689b21314e270270000109652c1540980000700806c4a1fe82f4ee0153a3e24e692c9ba4a087011420474da86c22843000fd910a224de1683c1664d83a13b8454264dc4e218, 0x248850982558089ac0da1b1da89860bd2776f91efa93844f5062c4e0b8000071287faff9ef8200de35607418216f9c2d0007cceece9c3a7a904d49ba206a3560c4347cf0f21c1c80a50ae0b3c0782164e78810a4001fd111, 0x4e64a1febfe03f049cd04c5104851d04e42e2710c1244284c12ac044d606d0dbe61b6eedefc4e0b41721314b81c1680000b01c0213b80508674d4403605e4a20939a4beff5ff01f0984851d04e42e2711b0db50e26d39a18, 0x1030fd08c118d11301ec4025ea5d7604207a0010f842084001001030c600060bd22963194986100003872be625008ca0c1781c3560b3f0875062150064230d102b1e8790e1e59120be0000400b01c0d8178054ee10ce9a5f, 0x3a70ae0b063780f04409cf0840000400b01c9dc2180506c4a20939a7faff80f84c3a697c90a3a1b6a1d4402f09c85c4da73138860922142609560226b03686c76a267cc8d9ddbe47be16a140e50bf03830c14857058318cb, 0x2c070084ee014219d35100d817928824e692fbfd7fc07c261214741390b89c46c36d4389b4e6860922142609560226b03686c76a26182f99e93bb7c80f61d3d4826a4dd10351ab061f39c80850aa1fc4263c0f4003bb, 0x5263096dafd0780f00000b01c0213b80508674d4403605e4a20939a4beff5ff01f0984851d04e42e2711b0db50e26d39a18248850982558089ac0da1b1da89860be67a4eedf23df82717e1340e29713a1905f5b6a3061042, 0xc60000580e0109dc028433a6a201b02f251049cd25f7faff80f84c2428e8272171388d86da871369cd0c1244284c12ac044d606d0d8ed44c305e93bb7c8f7c2145b07817d942b10920f00000e250ff50c2147c916e1905f, 0x430490982558089ac0da367bef4dea3dd89c09862826000038943e41ca2382faa50d00000580801c0d8943fd4ee014219d35100be0939a4beff80f84c2428e827217138851f30db4e6eedf23df7cb04e1340e54a52c11c4e, 0x7faff80f84c2428e86da8805e1390b89c4281a02e2182484c12ac044d606d0dbe67a4f7e2704d0de43e0710b0d40000580e0100d93b8433a6eec02a73251049cd3fd7fc07c2625f2428e86da8805e1390b89c4280f0ad868, 0xd01701306a7440d46ac18868f9e1c1c883d0e436bbe7de1c16111904c001daab90e000005bfd7fc1343790b64105d623de0d827a3338c72e1b4003ba32a1b00000e01602002a7708674d39a5f07856c318367764a20939a, 0x41e681be05c000fe0018042a2010003ad2b40f00000b01c0213b80508674d4403605e4a20939a4beff5ff01f0984851d04e42e2711b0db50e26d39a18248850982558089ac0da1b1da89860a287ccf49ddbe47be0f0ad863, 0x824e69febfe03e130e9a8805e97c90a3a09c85c4e2361b6a1c4da734304910a1304ab0113581b4363b5133bb7a43042905a0bef9872c0e0c305215c3207a0983428c078f74610425b7088f08040b8d1c02000778eb904191, 0x9c85c4d89c4288611b3e62604912aa288089ac0da1b1da898608520b50a07288e0bf122070618290586580487e45a264468804bd6c09e6570ba33b508b31108c9695b4354ad9a0818010000080160381b1287c89dc21805, 0x82e010183fe0bc01539a5f2d08707721b7cc6a80fa87510fba0f3bf8410e0d13c779313904bc83a5132249a966e9f20201b00002c0400e00a9dc1b12805ef7df23fd7fc07c219d377704939a5f510a1dcd04c242f491d0db, 0x6f498cad97e7f606c0000b01c0c1ff05e4383b90dbe603e174471a1890fed9bc158c10113402600002c07004060ff82f0054e697cb421c1dc86df31aa03efb80dbf17ce17107a7c89d012243370360000400b01c32e1fc35, 0x5e0010f83e04c0010437f046000070054e6010183fe0bcff1f741682e06c3782389c06c0000e82c06c6ac188690e1f38cb4230fe0bc2b0080c002a734be5a10e3e68006a93a3fe0bafb81344e414f2906bc10b2204db9cf, 0x84d0361db1e88d100979bb6f41b011c118d0b7d979a4668dd41b0000160380dc2a87e32df8006828010180054e697cb421c7cd000d52747fc07d4385e7f8fba1086f0d6b8e073c0876c7a2012f376de8360238231a013297, 0x7fc17802a734be5a10e0ee42686df31aa03efb811c118d00f5e9b0166f05605c044d0b5d2303e046001da11507c00207add8160f01e8007cb04e133010780000701b8550fc658060080c002a734be5a10e3e68006a93a3ee, 0x7f807c2e8054e697cb421c800f987721b037050118e511d1220733782a1bcd14044d0fee3001b0000380dc2a87e32c0203000a9cd2f968438f99ff05e7f80bc1b02382018014317551045e9a8f0460000580e06c06c02030, 0x8200bc0000b010038470e500a010183fe0bcff00d8381d09b4d524b73d0190e1614c04851480f428228170251da07c2ec0c54a170d09065c6355dfa268310e4b5885584d792e0230460010f83b0460000580e0080c1ff05e, 0x3c0901799311d0a20321c1d09b50a08a2c26a9cf3ee0f65ad9b35e88c0780034b6a90ba1f37288e0d80000e11c39614004060ff82f3fc0360e20321c2c20141739e7dd1201193e03d0621a43883d0e4b5b5e3951198bb7e, 0x80c8710a08a354175b833685d03426c3e54b11e28b7a0460000400e0080c1ff05e7f806dcf0050703a13680f354091f742811c0bcc983603c0780002303c0780000801c010183fe0bcff00d83800a0b89f4188690e20f439, 0x186846218230000200701e0080c1ff05e7f806dcf0050703a13680f80c870b082e0bafba0605c5c63560c43487107a1c96b6bc72a2337b820e858d43b05e0000400e016011f701e89c0c1ff05e7f806dcf0050703a13680f, 0x46f5c020307fc179fe01b0710190e2140f6fb80f44e00a3a13688a354090c984905e1be0baf182c30e1528b0d60bc0000801c010183fe0bcff00d83880c8710a07b7dc07a270051d09b4451aa04808cc982f0df05d78bf0, 0x36e781c406438585300051d09b50a08a3541ec11bd32fcbc41180001003805804060ff82f3fc0360e20321c4281edf701e89ce78028e84da03c2e8237af11417b707bb03426c0f54b040300568a2c21bd3090460000400e, 0x248ff82f02504807c2ebee31af4df297e82ebc60b3f072201908a1705e64cc33310e695e2892a27acc817800496dc21743e574f5c17b7a254c259937b19f0403030f05e001d619605e0000400e008fb80f44e060ff82f3fc, 0x4000070080080c1ff05e7f8175f7005036e781c0243550187424b4389b4b080f4c007a2702305ed50950366e10b95d3096aadec3001b00064c24b316020f23145181acb01b0000160200703080c8707426d428228d524b, 0x6001043580060000701b874011f703000a00939a5f2d0872003e68340080000e01002c023ee0370e95d46785d04dea0307fc179fe00573c0e0121aa1d0e393683a01ed7cf242a899058d231465c008010007f00080194f, 0xa00801b9e070090d540605c3a0c324b04a8710a25d4da22c7696111403d2ba606624848322944c33442a174b84d40100001c06e1d0047dc0c002a734be5a10e4007cd1261f8cb63d05a1d8060fec31f697261a00e08095, 0x70090d540605c3a1258254388512ea6d1da5849208a01e98090a2903c898833315750b87b38e6166088381e000038058307fc07c2f3ee19a2150ba5c26a95cc32ba3c43d867b0303c0000580801c010183fe0bcff00f85d, 0x438850b08a24ce9a53298905e000040230382f1fe0625029cd25b9e38a9b92d28408e86d3698808a872030240000705e3fc0c4ff83aa6f03e615400230000200700231af780dc137a90ea11804060ff82f3fc0bafb802b9e, 0x24048000088000bc5e3fc08807137a2c46c735eda551323752283d0000705e3fc30a0bd3f0444f691df1a6716221d1b03b0000bc5e3fc0880713da47310289f1a6746c21c1b000010189ff01c4deffc5e3fc0889ed23c06, 0x24000042694d0598118000100705e3fc0c4ff81182430a91d378447fe0bd3f01247c29600133428954589bc45a048000080382f1fe02430a0bd3f0627fc9bdff8444f691c118364390012203b07a2c51691e4aa4cd38a45, 0x3704e1d4230080c1ff05e7f8fb8028027bc6340f2734be5a10e4007cc35224c1a6070fc7b0cb6a70c1cbb2f820180142a3024124010000100705e3fc0c4ff8093e24f69f53724603e615cf27c51097d4382323c9612c935, 0x3feebdde3ae560ed400bf779c820da8774428883c21b05a19df41f9402ee5dbbb13fc838c0bb83f4fd1f99c7040a95600e3216df00080001603a09bd4060ff80f85e7dd0187721b426cde0ac0b808b592326807c0700000e, 0x310ff82f3fc4e6e793012145203c1281f5003b41c3d47dc8504507b5e259d2ec3a8461746689c44cf812190600260883c3b2183ea0a3be82c32e1fc4c88ac2def16d38f0786abf12d6fbd61001000879fb29f768ee9d6207, 0x2ceff82f0257f807c0296831022939a4b5009a578b9e0704907680f4c04851480142e4f467a5730c078c11068a2899770c0002000073d4060ff82f3fc7dd035752ef71915c0f00001002c070050080c00d802038870b424b, 0x496621ff05e7f89cdcf2602428a534a1411406e1d3ee0030a22643f1caf502ec438142a45e993092418a4a980740080000e01006c0203000a0080e21c2ce0053680100002c0400e036f52098047dc0081801c4288703dad6, 0x1149cd25a804d2e781c1241da03d301214520083db9142e07113106062c315281e19e1351d86e004001da3af75c2dc5ca3045e4d40f000016038183fe0bc85c0fbee10a3112e25726a0700000e0100140203043859d36968, 0xbafb80281b874006140e511d1321f8cb82c018014007cd018770384369cc01b1e66e1fe020124f8aac2f8010000200700b0370e8023ee0030a22643f19705a0a08e1ca0c1ff05e7f807c2e80504a8710a1674ba9b4b4188, 0xbc2b5ff25d0825d50d0151d898d0ea15310229340a70044912c802000fe1e80140040000580e010014020307fc1780fbfc0020081c40605c3a0128ed4ba6d804a430020000428850e02401000016038020307fc179fe01f, 0x160059f38047e303483c1e2350e2118ce00c0000400e0160080f801356ff9febfc15a974581785c2f5002000016038040013560080fbfe7faff056a5d00a8750a88a14e49091a59006000070080026ac02a485000a5fe0e2, 0x846355d19ad0280000580e010004d580203eff9febfc15a974b80410a8600388b30240000700b01000c8300203e004d5bfe7faff056a5d1601040b02c41e354d68e41e0f3c0480001c02c0400203e004d5bfe7faff056a5d, 0x38606c5a2cd5d234c0a00001c2f16b29204206c00008016038009ab00407dff0304f0ff5fe0ad08298c0190602e2b10d0ec4703052ea371120180482c8690e20f17009e015258db8009c80b05484d0348394d6523fd82813, 0x77e5cc6a8b47a86b5668f079e01000008016038009ab00407dff3fd7f82b420a6300a0c13917500e6f80190602e2b10d0ec4703052ea371120193c0090250520b4170590d21c41e8728a9259314aa4f44bc000285cdea413, 0x8298c0190602e2b10d0ec4703052e83046e2240327801204816434871000b98048465c42b8040000380580800407dff3fd0026adfe0ad08298c0190602e2b10d0ec4703052e83046e2240202c8009e00b054512aac38b05, 0x4e45d4039be0064180b8ac4343b11c0c14ba8dc448060590d21c17009e8a9259314aa4f5230db8009e02a0090240506f0f40090988394d1fe1a611894038a34b880400081dc281c0000200580e0026ac0101f7fcff5fe0ad, 0x608dc4480609e22a000542e6c58c007102437809b7a18c5c5460120007fd5e81300107a1cc0d20e3fe118948aadcdcd971026a35d18097b4fa575809000878200090000200580e00407dff3fd0026adfe0ad08298c02830, 0x4aa9189e80605813e1a43883d0e40200902508e1d3d48263fc730572e2a301a8131bc7b05a2cd5d234c018003c406c09813000ebc508130000200700b00407dff3fd7f8004d58ad082975319700064180b8ac4343b11c0c1, 0x108065141cd4802220aa7501e16c580160a8428482f71fca840eb31392e2c470040000380580800407c009ab7fcff5fe0ad0828692e83002c15002a784e498cba97000e6f80190680005c760ac4968e11523726225c60889, 0xa8ca0c99446651921b9591aa0240000b03eff80b43211c4b5b0c3000e0000580e03eff8180161fc0d003000016020070013560080fbfe7faff056a5d06000c028152ea92845a1913a8dc20a1a1f2964918224c092c7621d, 0x8ca3d2334348ad061a50d513e64e1ba8a0060000400b01c0080b00100a07dff1ab006054ba83049422d2585b044ff5fe0ad4ba1053021a1d88740ca754322751ba59140211140041a0019a012301e01c874301f273520415, 0x7fcff5fe0ad006a20008000160200700203e004d5bfe7faff0568414343e52e83002c150028030440553017549422d25a5943216c761231402750ea3701e06442275450735204150083400334007e01c8743025ace004c0d, 0xa37c51aa20080000581f7fcff45621242c12c310346501f44f99307ea28028000160380401f7fcff45621242c12c968108ca3d06e0340fa010003f57f2030018000020380584a1c461401000016038040050026ac0101f, 0x1e000073bf464fc6184348703d22680c00002c0700803eff9febfc0c4394472a2042f9df8c1877e3541cc372340240000101002c0701f7fcff4cc21d1588490b04b0603ad1b08a1b414d2ebfc0c40121810e23839447021, 0x15884875a3642c14d2ea727fa12c310df146024060108c8ad064a928a027d800d40fa04878b3b34715d6e8130010c21740d544c59ef18d0560480000b03eff9febfc01e1c4080000160200fbfe7cefc60c3bf1aa0e61b91a, 0x39a8c05c037728469453d402e0000080b01c07dff0304e42b10b0530c4026323295f827c0480001607dff3fd1588490b04b0c4f760681413e64d45015000dbc4629282709213c2d0fb0a1770140000040400b01c07dff030, 0x13055201cd4602e1450c35b1104a1009000038058ac03e84875a337fc0c11b3fd42c12c31017326db9b7c281190b6122b45243240b8000160380080803eff8180ac4243ad1b2161b414d2ea4a4e4ff5fe0f90c40260aa40, 0x7e30c1eec3487113632c660fabba2809f6de0100000e01607c5621242c345e90137fcff4258301d68d8450da0c40540ba32850394049936de050460c385b104a100900002c0700101007dff03015885829a5d4948487c862, 0x736efc6881a7e23540c14c0080000080b01c3680fbfe0609c9febfc09614c07810042efc063f16f4afc3a07d0120000080b01c07dff3fd3308745621242c12c180eb46c22801a727f814c020d17a404c0480f020085dfa32, 0x12c8d99f8331148c0440b8480f994487d022a844180300002c0700101007c563fe42c849fe86206014c258f97f89c92525d510160019981d63690ea4446c8cc450048a68fd18088170901ca3e6012d49453d47ba3258b11a, 0x380400b0020080fbfe7fa0c1fe1284e45e4018ad5088a94419842a2b90b2122643652200300002c0080e0100080fbfe0c40c1391797fa4a00b0ac42c8482984b1f2975440fb50887522a4400800c758da26403628971, 0xae398048000060100180000203805809094614fbbfc250179382487fc4c8182160082600200001002c0701f7fcff4181757f84a056a5d5100105621642412c7d8b148a8d858009000038942371262c50ca15378add23004, 0x1c00ce29287f8179ff0304f02f211bd4826a49d10d58310d1f3c3803615c7a00d0000200080e006714943fc0bcff8180ad2eaa10bca7842c4c89a25142412c58a360b610475a5d47a5c0138d10910d1f3c3809e146118ff, 0x8503944719f09ea29a741414630c3ec165b00d065c241a24fd08aab5641900a0007bb0354501300003800808006715fe05e7fc4a0569755085e408be7234fc4283bf0220000080e006715fe05e7fc0c01087103804400001, 0x605d5421794f04c9240166de28c1e134178045cdc48568070f801500002c0080801c00ce2bfc0bcff8940ad2eaa10bc8304f02610b1324a097491a3d7cc2809a25142412c58a360b61047da1d4900585e00d02204db991a, 0x282304fb6f146d280ac3a02e6340c8cb82cfc0b94140387117181d7810b81305573e050002e30bc2f20b3f02e4071e036d0aa0740020857c070003ba2ec0640030369a3d80b80001600407008006714943fc15a9742f3fe, 0x7f8179ff03015a5d5421794f02610b132268945282121f6874049cd4aa9180a1620120000580801c004019c5250ff02f3fe0602b4baa842f29e04c2162644d128a120962c51b05b0823ed0ea4802c9412e8bc2462811ebe6, 0x6940483e8d18b60480000b0100380080338a4a1fe05e7fc0c13c09842c4c9280ad4ba4d12c92347af985024802d0ea0980d11827db78a369405e25819196d060b42e828050e300d0007fd9e8140000040700b01000ce2928, 0x1a2a2e152898570589f81408cf155a8640280010f3ac0ca0500000101c02c019c5250ff02f09842c4c92401617919009013524dcde98e55440480000e016004019c57f82f2321280bc2610b1324900590904b11827e2439b, 0x250ff02f3fe0602b4baa842f29e12e89842c8482593226825d282484a205804a5901448c5023d7cc7352309601a044090a30282304fb6f0120000080b02c00c9a1c5096ff05e0136e70a07288e514d386187d5b00d052142, 0x15a74d420164ba2f1204152143400307d00e43a1833825b08e32c668acde88080c13e64c080130140000700800200ce2bfc0bcff81812815a5d5421794f00251513242c2690ca154704c55ba460120000080b010038019c5, 0x200580101c00ce2bfc0bcff8180094e49289ba191342751b02a424858e98e202c4a056a5d4ea4c92680a2e048cb700c0000200580101c00ce2bfc0bcff8180094948fce68e24e44dd0c89a4243e44ea361d60a894237, 0x476220068000160200080e006714943fc15a179ff0300129c9251374322684ea360828487582a42c8dce9a841c40592ea3f0145c09190a2dc3400311d0fb0c1eec0d24ace09680565108d54c3234e03d8289f714bbc5d80a, 0x214344069231400183e83f00e43a1840d104ce0968108ca016330de8ad0254509f00a0000400b002038019c57f8179ff0300129c9251374322684ea360b60281500c2c474dee15e2f8389090f942c4a11b81615a974b7230, 0x38a024713fc0bcff8182724944dd0c89a4243e4940ad4ba0160aa3b1462751b05b46e0584609f6de0180000b0100040700338aff02f3fe0600253924a26e8644d09d46c16c062121d60a90b12846e2b4e9a841c40592e8bc, 0x202007006006714048e27f8179ff0304e49289ba191348487c92815a9740297082a901f323b1462751b05b0140a8061623a6f70af17c1d68591b816178360330d10280d0078100421f4412328600340000801603800803, 0x2502b52e8052e1055203e61462751b05b42c0585e00d00e345293d4826a480d80f00e0000580101c02006806006714943fc15a97402970146179ff0300129c9251374322684ea360b60a91b8e202c0d0a007d00e01c0000b, 0x7fc0c004a724944dc0292815a9740380d4b314c030e2432269090f92e1055203e61462751b05b1d60a80b25286308c3e8800642480780075c45c0680001002c0700100c00ce28091c4ff02f3fe0609c925137432269090f9, 0x1c020019c57f8179ff0300129c9251374322684ea360548490b12846e74c7101615a9742d80c2c4f70af17c0140145180600f14c06b6f4b28c0078d12810c896c302380686ac182980600280001600407008006715fe05e, 0xa0080100000a01002000006004cd0050000200580101c00ce2bfc25017856bfe4ba0c0048e24e49280b1d326ea110c89d1348d91ba164240a8758f900a92d289eb2645513aa3b82a221181cd47e028ba0e100600005801, 0x17e0040000a0086600300000802004a84008000020062f20100000c0089c80200000c0381800c000024028085100280000901c0285680900001c0712801400003bfc012000033fd00e000013fe00c0000100b03e00800004, 0x10060090900100000c0580a15c00c0000600e8540180000200c8a001000010040050121600180000c01400a4400200001801]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3
private def subTree_s : CTree := (.leaf 11 11 2047 63 1696 80 sub_pt_0 sub_ch_0)
private theorem chk_s : checkSymTree 480904 1264416 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 1264416 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 1264416 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
