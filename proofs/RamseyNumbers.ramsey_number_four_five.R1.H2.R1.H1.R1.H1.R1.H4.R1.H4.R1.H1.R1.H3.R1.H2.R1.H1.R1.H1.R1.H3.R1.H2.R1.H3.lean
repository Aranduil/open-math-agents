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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, true), (58, true), (141, true), (136, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x640630004c0630002c0630001c063, 0x70063000680630005806300038063, 0x3547101c00f28b1401b28b1804d18b, 0x49671000554710004d4710003d4710, 0x418710003d8710005d671000516710, 0x59a7100049a7100051871000498710, 0x5dc7100051c7100049c710003dc710, 0x5de7100059e7100051e7100049e710, 0x5e4710005a471000520710004a0710, 0x5aa71000568710005e671000526710, 0x49681000554810004d4810003d4810, 0x498810003d8810005d681000516810, 0x49e810005dc8100051c81000518810, 0x520810004a0810005de8100051e810, 0x5e681000526810005e4810005a4810, 0x3d491000354910005aa81000568810, 0x5169100049691000554910004d4910, 0x51c9100051891000498910005d6910, 0x56091000520910004a09100049e910, 0x5e691000526910005e4910005a4910, 0x55aa10004daa10005aa91000568910, 0x5aaa10005e6a100055ea10004dea10, 0x5e0b1000520b10004a0b100051cb10, 0x4a0c100049ec1000568b10005e4b10, 0x568c1000526c10005e4c10005a4c10, 0x4a0d100059cd100051cd100049cd10, 0x5e6d10005a4d1000520d10004e0d10, 0x5dee100059ee100051ee100049ee10, 0x568e1000526e10005e4e10005a4e10, 0x526f10005e4f10005a4f10005aae10, 0x527010005e5010005a501000568f10, 0x4566180045461800569310005ed210, 0x5186180049861800458618003d8618, 0x41a618005d86180059861800558618, 0x45e6180045c618005da6180045a618, 0x4606180055e6180051e6180049e618, 0x45681800454818005aa618005a4618, 0x4d88180049881800458818003d8818, 0x5d8818005988180055881800518818, 0x45e8180045c8180045a8180041a818, 0x460818005de8180051e8180049e818, 0x526818005e4818005a481800520818, 0x4569180045491800568818005e6818, 0x5189180049891800458918003d8918, 0x41a918005d89180059891800558918, 0x49e9180045e9180045c9180045a918, 0x5e491800520918004609180055e918, 0x45ea180045aa180056691800526918, 0x49ec180045ec1800460b180045cb18, 0x4e0c18004a0c1800460c180051ec18, 0x5e4c18005a4c1800560c1800520c18, 0x5aac1800568c18005e6c1800526c18, 0x4a0d1800460d18005dcd180045cd18, 0x5dee180059ee180051ee180045ee18, 0x4565200045452000569318005ece18, 0x518520004d85200049852000458520, 0x45e5200045c5200049a5200045a520, 0x4605200051e520004de5200049e520, 0x566520005e4520005a4520004a0520, 0x45672000454720005aa52000568520, 0x5187200049872000458720003d8720, 0x4da7200049a7200045a72000558720, 0x4de7200049e7200045e7200045c720, 0x4a0720004607200055e7200051e720, 0x5aa72000568720005e4720005a4720, 0x498920004589200045692000454920, 0x51a9200045a9200055892000518920, 0x4de9200049e9200045e9200045c920, 0x5e4920005a4920004609200051e920, 0x45aa20005aa9200056692000526920, 0x568b2000460b200045cb200045ea20, 0x4a0c2000460c200049ec200045ec20, 0x460d200045cd20005e4c20005a4c20, 0x5e6d2000526d20005a4d20004a0d20, 0x5a4f20005dee200051ee200045ee20, 0x569320005ed22000568f20005e4f20, 0x458628003d86280045662800454628, 0x55862800518628004d862800498628, 0x4da6280049a6280045a628005d8628, 0x51e6280049e6280045e6280045c628, 0x5a4628004a0628004606280059e628, 0x5aa62800568628005e6628005e4628, 0x3d88280045682800454828005ec628, 0x518828004d88280049882800458828, 0x45a828005d88280059882800558828, 0x51e8280049e8280045e8280045c828, 0x5a4828004a082800460828005de828, 0x5e68280056682800526828005e4828, 0x45ea280045aa28005ec828005aa828, 0x45cb2800566a280055ea28004dea28, 0x5e4b28005a4b2800520b2800460b28, 0x460c280051ec28005aab2800568b28, 0x526c28005a4c2800520c28004a0c28, 0x45cd28005aac2800568c28005e6c28, 0x4a0d2800460d280051cd280049cd28, 0x59ee280051ee280045ee28005e6d28, 0x526f28005a4f28005ece28005dee28, 0x4547300056932800568f28005e6f28, 0x49873000458730003d873000456730, 0x5987300055873000518730004d8730, 0x45c7300051a7300045a730005d8730, 0x55e7300051e7300049e7300045e730, 0x5e473000520730004a073000460730, 0x45ea300045aa30005ec73000568730, 0x45cb3000566a300055ea30004dea30, 0x5aab3000568b3000520b3000460b30, 0x460c300051ec300049ec300045ec30, 0x5e4c30005a4c3000520c30004a0c30, 0x45cd30005aac3000568c30005e6c30, 0x520d30004a0d3000460d300051cd30, 0x5dee300059ee300051ee300045ee30, 0x5ed230005aaf3000568f30005ece30, 0x45ea380055aa380045aa3800569330, 0x45cb38005aaa380055ea38004dea38, 0x568b38005e4b3800520b3800460b38, 0x51ec38004dec380049ec380045ec38, 0x460c38005dec380059ec380055ec38, 0x5e4c38005a0c3800520c38004a0c38, 0x5aac3800568c38005e6c3800526c38, 0x5e6d3800460d380051cd380045cd38, 0x5dee380059ee380051ee380045ee38, 0x45aa4000569338005e6f38005ece38, 0x55ea40004dea400045ea400055aa40, 0x520b4000460b400045cb4000566a40, 0x51ec400049ec40005aab4000568b40, 0x460c40005dec400059ec400055ec40, 0x5e4c40005a4c4000520c40004a0c40, 0x5aac4000568c40005e6c4000526c40, 0x5dcd400059cd400051cd400045cd40, 0x5dee400051ee400045ee4000460d40, 0x526f40005e4f40005a4f40005ece40, 0x4dea480045ea480045aa48005ed240, 0x45cb48005e6a4800566a480055ea48, 0x568b48005e4b4800520b4800460b48, 0x460c480051ec480045ec48005aab48, 0x51cd480045cd4800520c48004a0c48, 0x5dee480051ee480045ee4800460d48, 0x5ed248005e504800526f48005ece48, 0x566f50005aad50005e6d5000566d50, 0x5a4e5800569350005aaf50005e6f50, 0x5ece58005aae5800568e58005e4e58, 0x5ab05800569058005e5058005a5058, 0x5e4f60005a4f6000569358005ed258, 0x5aaf6000568f60005e6f6000526f60, 0x56906000527060005e5060005a5060, 0x5a4e6800569360005ed260005ed060, 0x568e68005e6e6800526e68005e4e68, 0x527068005e5068005a5068005ece68, 0x5ed268005ab06800569068005e7068, 0x5e6f7000526f70005e4f70005a4f70, 0x569370005ecf70005aaf7000568f70, 0xa90620100569380005ed280005ed278, 0xb1462010a9462010b9062010b106201, 0xb1882010a988201099882010b946201, 0xaca22010a4a220109ca22010b988201, 0xbd622010bd222010b5222010b4e2201, 0xa9ca3010a1ca301091ca3010bd08301, 0xac8a3010a48a3010b9ca3010b1ca301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xa20c40109a0c4010bd0e3010b50e301, 0xb5104010bd0c4010ba0c4010aa0c401, 0xa24e50109a4e5010924e5010bd10401, 0x9c8e5010ba4e5010b24e5010aa4e501, 0xbd0e5010b50e5010ac8e5010a48e501, 0xb5125010ac925010a49250109c92501, 0xa25060109a50601092506010bd12501, 0x9c906010ba506010b2506010aa50601, 0xbd106010b5106010b4d06010a490601, 0xb5126010ac926010a49260109c92601, 0xa25070109a50701092507010bd12601, 0x9c907010ba507010b2507010aa50701, 0xb5107010b4d07010ac907010a490701, 0xa49270109c927010bd507010bd10701, 0xbd527010bd127010b5127010ac92701, 0xb4d28010ac928010a49280109c92801, 0x5a883110bd528010bd128010b512801, 0x6ac8311062c83110828831107288311, 0x838831107b483110730831107ac8311, 0x62ca3110728a31105a8a311083c8311, 0x730a31106b0a31107aca31106aca311, 0x6b16311083ca3110838a31107b4a311, 0xb3d63110ab5631109b5631107b56311, 0xac1e3110abda3110b3583110bbd6311, 0x828c4110728c41105a8c4110b41e311, 0x6b0c41107acc41106acc411062cc411, 0x83cc4110838c41107b4c4110730c411, 0x6b164110bb144110b31441107314411, 0xbbd641109bd641107b5641109b16411, 0xabda41109b984110b3584110ab58411, 0x8394511073145110bc1e4110b41e411, 0xab5651107b5651109b1651106b16511, 0xab9851109b985110bbd651109bd6511, 0x83946110b41e5110ac1c5110abda511, 0x9b5661107b5661109b1661106b16611, 0xabda6110ab586110bbd661109bd6611, 0x62d44190b41e6110ac1e6110ac1c611, 0xbb14419073144190bad44190b2d4419, 0xb4144190a4144190a39441908394419, 0x9bd641907b5641906b164190bc14419, 0x728e5190628e51905a8e5190bbd6419, 0x7ace51906ace519062ce5190828e519, 0x938e5190838e51907b4e5190730e519, 0xb2d4519092d4519062d4519083ce519, 0x939451908394519073145190bad4519, 0x6b165190bc145190b4145190a414519, 0xac1e5190a41e5190abda51907b56519, 0xb2d4719092d4719062d47190b41e519, 0xbc1471909394719083947190bad4719, 0x7b5671906b167190bd147190a494719, 0xa49a7190abda71909c96719093d6719, 0x629062105a906210b41e7190a41e719, 0x62d06210a2906210829062107290621, 0x731062106b1062107ad062106ad0621, 0x83d062109b906210839062107b50621, 0x73146210bad46210b2d4621062d4621, 0x9b1662106b166210bc1462108394621, 0x62d48210a41e6210bbd662107b56621, 0x8394821073148210bad48210b2d4821, 0x6b168210bd148210b4148210a414821, 0xb3d682109bd682107b5682109b16821, 0xbb588210b3588210ab588210bbd6821, 0xac1c82109c1c8210ab9882109b98821, 0x629272905a927290b41e8210ac1e821, 0x6ad2729062d27290829272907292729, 0x7b527290731272906b1272907ad2729, 0x92d4729083d272909b9272908392729, 0x9394729083947290a31472907314729, 0x6b167290a4947290bc147290b414729, 0xabda7290ab5872907b5672909b16729, 0xb41e7290ac1e7290b41c7290ac1c729, 0xbad49290b2d4929092d4929062d4929, 0xa414929093949290839492907314929, 0xbd149290a4949290bc149290b414929, 0x935692907b5692909b1692906b16929, 0xac1c92909c1c9290abda9290b358929, 0xb41e9290a41e92909c1e92909c9c929, 0x72928310629283105a928310bc1e929, 0x7ad283106ad2831062d283108292831, 0x93928310839283107b5283107312831, 0x7314831092d4831062d4831083d2831, 0xa41483109394831083948310a314831, 0x7b5683106b168310b5148310b414831, 0xac1e8310ac9c8310ac1c8310abda831, 0xb2d4931092d4931062d49310b41e831, 0x939493108394931073149310bad4931, 0xb5149310a4949310b4149310a414931, 0x7b5693109b1693106b169310bd14931, 0x9c1c9310abda9310ab9893109b98931, 0xac1e9310a41e93109c1e9310ac1c931, 0x629283905a928390bc1e9310b41e931, 0x62d2839092928390829283907292839, 0x731283906b1283907ad283906ad2839, 0x9b928390839283907b528390a312839, 0xb2d4839092d4839062d4839083d2839, 0x939483908394839073148390bad4839, 0x6b168390bc148390b4148390a394839, 0x9bd68390ab568390935683907b56839, 0x9c9c8390ac1c83909c1c8390abda839, 0xbc1e8390b41e8390ac1e8390ac9c839, 0xa4949390839493907314939062d4939, 0x9b989390bb5893907b5693906b16939, 0xb41e9390ac1c9390abda9390ab98939, 0xa4949410839494107314941062d4941, 0xab589410935694107b5694106b16941, 0x9c1c9410abda94109b989410b358941, 0xac1e9410ac9c94109c9c9410ac1c941, 0x6908200061082000410820b41e941, 0x62102000521020004210200054082, 0x6d10200065102000541020006a102, 0x6b202000632020005320200043202, 0x543020006d2020006520200054202, 0x4990a000543820006d30200065302, 0x4298a0006990a0006190a0005990a, 0x6a98a0006298a0005a98a0004a98a, 0x5c28a0004c28a0005c18a0004c18a, 0x639920005b9920004b99200064a8a, 0x4c39200064a120006d99200065192, 0x6d3920006539200064b920005c392, 0x6ba9a00063a9a0005ba9a0006db92, 0x6d29a0006529a0005c29a0005429a, 0x64b9a0005c39a0004c39a0006da9a, 0x64b220006db9a0006d39a0006539a, 0x64ba20005c3a20004c3a20006db22, 0x63b2a0005bb2a0004bb2a0006dba2, 0x6532a00064b2a0005c32a0004c32a, 0x5c3aa0004c3aa0006db2a0006d32a, 0x6dbaa0006d3aa000653aa00064baa, 0x653b200064bb20005c3b20004c3b2, 0xc000000040006dbb20006d3b2, 0x540000003c0000003400000024, 0x9c000000840000006c00000064, 0x101400000ffc000000c4000000b4, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x10ac000010940000107c00001074, 0x10e4000010d4000010bc000010b4, 0x112c0000111c0000110c00001104, 0x12140000114c0000113c00001134, 0x1244000012340000122c00001224, 0x1274000012640000125c0000124c, 0x23d0000031d000000ee0000015d, 0x4450000046d000001d5000003fd]
private def sub_c_0_0 : List Nat := [0x45f2a2540009432e117a2f0012e250ca10012c65a8ae91200258c85105220004b190c25a438009092ce44c860012d242c84911210004b490b21243c840012d24248690a00258c839092164200096320e424840012c641c83, 0x8d91b64aa5892f1224ca319372711880091e01648ca30010b51d23a0012891d4a34740025c4a1945288004a99508be5542d85a0025422f9532a40048f92201a4800087f2de47c9091e0021fcb791f23c004a845f0fe1f800, 0x4b40025448f9432e117c2d8550ba48a314988a633a2a4929521dc6d8ca9291946c88c8c12d4474a60025c4a18c518d14a4c0008bd1d4b894323e544628c89212a4674570dd2744545894e394a093f27a3f46687493251c93, 0x8d910a2323095512e4dca093927e4f2300012a24e49c0012a24dc9b0008ea25c4b0012e250a2c95400216a3246400117c3b8760025c22a8d60025c4a14531a8004938d51ad2e25c0008be5443992600247c9387400247c91, 0x8a915523c6d0012d259c3f96b20c6d8ef20adfa360009072dc8dc3b00120e5a91287400241cb31fe970004839683a12d00092094d1823100128d2d43a4992564bc994b88c6354678d695124c658630ee36c3849491919242, 0x1483198987f1262addac9f0012d25acb390638c868f970b278004b496720e42c3f96b2c65bc8623e3fc741128d846c3f893157255da9ef3f0d924a80096b2d259c8396f2148f8ff1d044a3611b358695acc950008be54432, 0x96f216434b11fe3a08946c2371b48fc954a727a5c88b13e3058808212cd525c80096b2d259c839632de42a538db2548f8ff1d044a3611b93ec4c414a06b8d64d24b90012ce1fc8596862098b2194000242c8687f2d658890, 0x8be544578b10c9234580012d24343f295308004bf980d366080096321a1f89398000258c8587e1fe5f80090b21a58890148eee5f0009632dc60cbd0012c65a8b697800258c8613f2ec004b190a22e5d00096b2d259c83, 0x89d15a2a22948d18e33a54455196164314969261aa4f4830fa27a508d08d223a5b4811d92400046e9112944189e00250cb89448ea5442d8b315627a4645315e2b45088b18a52a2b4588f51f4a48609221aa428eb1d91ba48, 0x4bb150004b89428b23bc794768b92ac304dc00259c8687f2d4e21ea41efc9360009649a93726f0fa9ac004b24d49ad3607e4d4002588d18a00024343f3d113c004b387e70a270009064912d8009432e25422f85b16124247, 0x3c42058d8fb258619752d359c16e310004d48ec0685f0ecba97500096c39546a8e30c618001f33e8a762b80085b28a50cb84748dd224a488329514c408aa001b0b1b1029b8004b84dd1f23c45447895916c314ac0023bc79, 0x490708f420e4d895a1a9ad87252e2c22c88b1de3cc544528a91dc7b8ac8fd2cc5988290a1f4388aa90cd724b8af18908c253e27b54ea98501090fe115540d5cd89150012c642cb387f2865b42d4d68b841248384fc9dd1c6, 0x102eea3100096321659c3f9432e25b26a9649ac96a29104920e145842043d50aa06883146c0814c49c43e8772229b55107e0d8705863570012e25b1c51f6acd500009692de5ac8696321659c3f9508e917c2d9432e1dd882, 0x8b04563e4788a88b51e25d8b30c63d2478808a5abc62688714f11e41f718ddd1ab31530c4ba794e49e8a7099722a615897d17a9d9538a915200216ca19711194eaac3e226611a7342457943cc30012e0f59f355918c00095, 0x8f91e22a22d4789747d9c58b30c63d46348e790f13ba881158d598a452906619fb12f0a53ca7a132a60580bd826a81140bd0012d25ba2f96b21a58c859670fe544a19712d91d3bb104920e11e841c9b12b43535b0e4a5b23, 0x41c9b12b43986a52e2c4626882f5161c688b1de3cc544523ed1da2e2591ee2442b860ba91fa593c48d22cc4130c909672d38d216d1c43d17a0025ac8696321659c3f45f2a25b23a9432e0412483847a10726c4ad0e61ac58, 0x4cef261eb311da268e3a741520025423a97128616a2f4ad0e61ac584591163bc798a88a51da2e8f712215c3047e9651a45988290a34a374710f48a8009692de5ac8696321659c3f9508ea5c4a196d0b535a2f104920e11e8, 0x9709aa5926b45f285ddc6c940d71a694a642c40412483847a10726c4ad0d4d6bf38b02a45e9158f91e22a22d25a8f12e90f42116618c7a778a8150a473e6d122045618a36040a294827ed312718161f488a6d5441f8e09ae, 0x9512e4e33441ca31195a280012d259cb59063a07f91270e718004869663b6458ed00121a59c849143b40048590d2d658cb796d2e13512d1822d84f88b21e841de2a0074d11310d817a0025acb190b2ce5a48687f2a25b23a, 0x38a7911c00991832e46c8e51aa31431873082f14733951671cb016255e024004b62282f02726217800242a3a9429aa434b1105161a327a1b42113d9c71500e906a62560abc04809000a75560a8150000620c54f48e0004b6, 0xfc1902f1872ecbe8540001db2da460cb91b23946a8c50c61cc20af51cce1f78cf3b89f46d00087f2d241cb396321517cb81db2d9354a197220a2c23c8b291e2b24145b0c61625d25a3fc7432149070a1ec3e46c8a07d9e2, 0x8724485b0e83903fc4589f97cc84e1351296c8cbc39e41c2f404c5535c2a0e33f26888a05195946cccc048009432e25b26a9650b535a3a48f10114c4645a8f2188fb3c4714f22381b49c93d2791ca33c5433807457538290, 0x6e8d5c519e23c8ac4169f15bcb115900f0a69c13687d0120025b12d972719a20e51883146c2774e239c5180090d2ce5a4b587e8be5448396f2e258c851051625ca3c8b291e2b22d8630b08d8c1490490689a536c9ba1a9ad, 0x9512165acb49672c641cb796c8e935c2d9432e25926a2363047f8e82251b188082490490689a536c9ba5ca5686a6b61c8b639022c4fcbe642709a894b6465e1cf4589411f23c45445a4b51e25d8b30c63d2478808a623009, 0x7e6694db1c86a252d9197873c8393625686b0e5370a90128b08ac458ef1e62a2294548ed1712c8f715a15c3047e9662cc414850e21f24b49b155219ae6e67c9b942525c8494042405a0ed6f26d0841f5380090010fe4322f, 0x86a304004b587e8385e80096f214d29b66a22a40048696e7bc540009072c642cb396f21a5a43f96b2a11d4b645f2e216a6b9429aa590c11fe3a08946c236c404589f16d2fa5035c10492068b4d3d0529909c22491625cbbb, 0x9432d6434b387f2c9241c23d0839362298b08fe2cc411b439d380ff0010b535ca10bcb001584201eaa4738009512865c25686a9092311545c8aa180da8709346d0004d52c92307d0c49b57906c1b40023bc78954344004a8, 0x3da0025b1132260025a48596e4c90680090b2ce5b9893e40025c22d308001350770ee00130a6810c5d80026a0fa580004b24e05640023a880490004b390c8ea1fcb596d115241e8384839364792591523e47b1fe3fc004b8, 0xba0025432b45000131a601dc7b4004b61d43a8004888b12e51e45948f158ac9602ed24e551248d5119191848629612445097b2f25d8d010c26d3029a22e44e13aa63da7fc7dc2657428d130a30012d87d8fb0012e2509ed, 0x4b90ea5d4bb9792f92d4c26429222744f9410ed2d8a97a62f5364aa8f88f22ca478ad1b25e9248d5118739592c05d83ba569268c92ec7a3090b1a89f241a28d320ea3da2144d3cb1066a9143c94721744aad81460013505d, 0x48e4922b46a88c39d191592c05d851a2d4ec9906808613698d3029a22e2c889bbc84ea98a898c70428c004888b091e2b1592c05d8751ed10a269e5a8153220cd79171629c94d18c2a4e093b0009692149d22d0012222c4b9, 0x8d90ed884a06b8d36444c2490c852dc4e89f140048a86d82a5e98bd4d8958609f91a228d8db6e12a024004b94b90ea5d4bb9792f92d4c26432f63643b6212212444e89f2812d8a97a62f536256926db22c0ff9551f11e459, 0x5420025ca5c4b50ea3643b9752ee5e4bd97d3065000969a28c8bcc249030590a5b8a09588f8d5636ca49000900120e5a0e4240002588d51aa00259c3f38847c004b624045c0048323e28c0043a9752ee5e4be97b2e52e25a, 0x4b4ba9792a1656ccdc2b616704819c9c66ae00241cb31f4ce4004b5444ce000485368ccc00485372cac00485966651790009692149eaea0012e51825a4b90ea4f0098d90ec51c9593ec4e504886b8d65508a30012165b9a4, 0x7926820995a2d25eda73a73d4855fac130012d658b876522ea098009672c642cb4332240a132979200247c91925251de0009692149f3910012c64288c6e800242c3f340dcc00485966655b90001469212dcb94610ee1d25c, 0x7a67a9113f527c00247c3f9072ce5acb190b2de434b432a231de49627cf26489b934083c82a0e38cd748d123826724efc127082b09d1546484c8a5b5127400258c8390b2ce5a43f90d2de5a99527cef24b20f38c8388288c, 0x2fc5a10a22274f090004b543f04c004b596e851b90009667850700090a6d8db00090b0fccf99f000480d033970e6e40048396a438d00006ae28d244b94609712d3726e6dd1c893a792ca49f13e0012c61fc8696a2905d3b5, 0x12d24315686a00051a4836c67dabcb94609692e43a93c0263643b70e47d074267a6e1455c2967d2fa13000969218aac290012c65ac3f1562ac0022d33edca09c2474ee2e12cc2697098004b490d2dca5c250012d25bcb5, 0x42a558b217e1c8e78a115a1d0d623100090b2dcd2c390012c642cb71010980025a4b90e8dcb571469212dcb94610edb099f36d09907b387a66e4004b587e83d078001469212dc3b4b49721d1b96c26da134356a4ef454426, 0x9672de4343f96920e48a147792590a906158f25e99943484f6319c964852cb4b9e29436da5c6300123e5a43f9672de434b59072450a3bc92c8548338581e568bd9c27e6e10f720621cd4a3180096b2de1fc8590d2d241a14, 0x87f2d25bc8677925a4890642a852311c43c23ea079997a6690da13d6c2df48c14a696fa4f74620012de47cb59632ce434b4922ef24b46242b18c500b78f0e1cefb847e45523100090b21a5a1422b4ef63c0009632d647c85, 0x914df8a115a8f0ed4f540f0012ce5ac8f87f21a5bc85969244f09c477925a4240f444528b19647d4e9cf7932765228004b79670fe5a1c93bf18dc037b2c72100048596f2d21fc8626452dd93ed3d118c0048f96b2ce42c83, 0x92c3a207c62922df8e110e824e1c781892ac391a93f53de390004b196b2165a0b7444e789e97e7a6f248700090b2d21fc8696b20ca115a1d0ed4f53588f04387400091f2ce5ac859690fe4346277925a489c43c321207a22, 0x4910e8720e821c00247cb592287d10bd31d000247cb79670fe5a46277925a48c0f1d0390e49df82518c873802c63900043f9692d6434b17792587440f1c8528b238716eca5e48a476a3900048f87f2ce42cb49072de433bc, 0x21c2ad07b5738d03e1a97e65eef45210e0012d0bf17e0012d21f96481e0008720f1564f8dcc3941b098f93579728c12d25c8752780491f41cc799f4c2148f09de9566ae002432062ac00258c861482900013e3730e5ab8a3, 0x8b311923c6a2488c80047b8f89652c8001a31609f12495491e3e4594786e40023a88a4f80013e21c438001b93e50990690e6af2fe3c31e21c0025a48587e4c63c00090b2ce1f9886ae0009f1b98732e51825a4b90ea4f009, 0x4211f14898447861616236396e38c28009708410800096c3947280096c43c878009685e245800950cfd9f8009672dce448a0012c4698d30012c65b8c288a00259c3f90b2d0c41316fc964002569263462c2324b31511e4aa, 0x47f24a35c598830ae182421b50e0aca349292564fb0a9866c661800474c26618004d61e64f8004d70b42f4950009ac3f494001285174920012d89612c00034487b1e4ad24c72a2830b1523da232fea48c28004ac30468caa, 0x97cdc9ee18566a2b5d2cc39551f11e25d8b31e9238c524915a3524188d315cc1772e69e06827d194731cb9730010b4e61cc0013108097698a0025b101202001350239880012b0c11a31609f4798a91a91d92c8f71f22b115, 0x730002599dd3ba0024320172e0025a4862a8cc0004a86609e0004b496e5a0c28009724392b0c122e9712d43a8d88c24f00997ec4e500c714692069c454b22f4cfc786ae3452dc58876c78f948a6c2d7d9033f9170a5750fb, 0x7169e261c4f660e5e451dd5e43965536797d1f1b9184478975ee4598590c63d10f42091d1222324915a3524188ce619dab35685b0f11e752ae50b69730010b4b696d0012a19db3b00043c7dcc56882b44ac11816630fda96, 0x12c65a8b598e00258c8696e2526300096c4b49680090d2dcf7398000d2da8c4f7280025c90e4ac3048bc931a228d2425b8b08c12d25c87527804c6c876d5e5fc784b3280cfb1317a292228d318e5cd06c2530ad85afb51, 0x12c64289099a001081e756679c0001b3cf32d60ab5998108b01593ce002508420840025926d998001358259960013581b0360025ca30146920eec8a4b8969a23291a7328000bd82731dcf4c89920025bcb42f05a191cc8, 0x16c435a699427ac9c4800096f218f79ee83706c0043f90cec9db9e83d000060bd37a86b667000950f51ea0009728c1790a34907764510e4ad24e2c43a99a291e98e876adc911cc282318cc73997ae4d49a8009508bdebbd7, 0x69c6b1f400087f2de434b49672d641c859627bc6d94a2627b8480ba22533da736833238c7c90d64eed04589000120e1fc8590d2d06d94a284569a74cf0010fe5bc869632d641cb390b2d0a51313deed4a109033236cf741b, 0x96b2de598ba42aca4e49df2a8ca4004b796321a5a463648e484a1547da550004b487f20e58cb596f2185b91242a36cb214a434fa1e4b4e3de7e20cc0d0012d241cb587f2de59c8690a4490a8db294710e6c0d7d0624fc3ce, 0x90a5290ac0d6524486d964438fa1c0989764f38f79ac69cfa00048596f21a5a132296eca068009072d4894cf81a92110b296520025bc8f96b0fe59cb190d2d05b8ba42a590a5491444ca4e21e1908fa44f95564eca4004b1, 0x3bb2292d25c875278049e88c6241c932f916fa0004b790d2165a43f9672d65894a2627bc484a32c8ca5da999284fa8e23877922dc4800090d2de1fcb496a590a5215653035f42482c6885d3b2900120e5a43f96b2ce5bc86, 0x82c71c9a80094271ce380085a860f38009632184f09e0009a85e0bc0012e5182f221c958609174b896a1d46c93c025898d19551f12ec7a876d66498a349116087a861cb3291c0ad3ce4d667372826fa09a8009728c051a48, 0x4907764510e4ac3048ba5c4b50ea3649e012c4d2dc3b2e6d65b0cc395516068c7c479165239248d511a2b2414bb1e8c24319264d4e30e54e4a18658c71882f1a534413d31da8bdc730d366132f642604bfa8b52a794f3c37, 0x84b2797939869b3098f1c5012c4e2c0d19551f12ec7a9267891c1844790c4f21dd99313dee3ba6e471e5f2ac65e82c1a2b105ab387297f51a7940026b85a0b4168004d40d01a0009707ace3800970714e28009728c1790a3, 0x4b896a1d46c1469212d97372931a5ca309150964f2f2730d366131e21c3452b0c122ed65b0cc39551f12ec7a9264d4f11e521ead15022626a0021da5c4b50ea360a349096cb9b9498c4d65c90e4ac3048bb596c330d1848a, 0x56c0b4f89e5580b88ac85301f331548523d60025080f01e0025c0530a6002169f13e20012e25a8751b25ca3093cd366131e21c3452ec7a4ad24c51a480130ee5f4ce65e39e45959724794c097f5207ac0026a0487940043b, 0x1cacbd4917f43000120c117dedc9dd9ad52c7ccfdc0b44c000c618e544860004b921c958609174b896a1d46c46127804b13876d6451c581a28f22ca478ad3152425b72931a12b9869b3098f1244bb1ea499eb44888d542b7, 0x98532612b1e89e2a12ec7a92643cf5a1844686c88bbb99c898d68e731c76d4b159500795f41f156476c0026a074fa00010e1a243e5ca5618245d2e25a8751b11849e012c4e628fb14692264c7a9271610c22615ad11920d3, 0x65e5fc89a924301116f135001339490e7088565711600a73310c0004d70b4220440007ac899762260013504d3d60025c90e4ac3048ba5c4b50ea3623093c02589c3b6b228e2c0d147916523c5698a3ed2425b729319cc34d, 0x4d70b42c9c60012e48725618245d2e25a8751b11849e012c4e1d8a349096cb9b94731096633596c330e554581a31f11e45948e492354468ac9052ec7a3090c649c8a3babc9a6cc263d3249a8fb98a76ce33dc830395b94be, 0x3b686266160564565bf3210840ae66a99576afcd9c16416f360c0004d40e60b0002c05640782b0b101d1323756400216a3746e00117c3d44c002508580b00025082b0560024a0532b2b881702d57c860002de5be718ed800, 0x56403db3bc580e801e28007f6c826141900043868cb91469212da5618245d2e25a8751b21d9736b2d8661caa8f89763d49326ae5054230730fce09b727b888cc223c86289087c588b291c9246a88d15920c2c465279a6cc2, 0x4b65cdca0a89728c1cc10e4ac3048bb596c330e554581a31f11e45948e492354468ac9052ec7a3090c61612d46524e4f00926afcdb94137b889111c185d4c9e66c1978ab79609c626a0010c4cc2c05653485886e898dea37, 0x2b221e4ac9f6143ac004b61d63ac004b625e4bc0036262421db100090b2ccc91920012c642889112000b98a349096e5ca304b49721d49e0131b21db947302a09acc0157305daaea5e5335939350010ed2e25a8751b051a48, 0x8b1150c223c9551661624724915a3524188caca6649401c0a82995954eb101705005aaf9850009700a815000970038070004ac30468c588f71f25511547e4fa3ccc38d71663523b92490a20c2b8610e11a36225e3ac6d32d, 0x9ae168110220011930a5653300702a65aa9e0c0009853198d42546495a498c11a31623632783231d3c0eb8a88f12eb0a9551663d22348eef49245638f1a920c465653300732d54ef140026b09ecb4004c6464958608d1, 0x48f15920a464771e63d4aa8f9118c242c86306190b7e18ecfe62c3d998580acc950b00ae1ba2671a8d064cca084a64c1224366a2dad1cb1d48a1c680074eef4bf8295c63953bcca00131a4a0532b2b101701205a04558c3d, 0x777229b94136c4d880046c6b2f16614c66350952b0c11a3161c6c5948c8f1214568f71f075a3d22b1e661c6b924c6e1c42b8603111a272450d880812f5c636a4f9596c400135010020002354c284b3192b4931823462c46c, 0x556090000bd1d0f140024889edb0dcc6a8b12aa2a4c38f6d491f82912b10571ac792a14cacccc2c0e340043b4b896a1d46c9728c24f10e4ad24cb98a34904d5999db36c649168893723048ba5b01331a12b98150c8da6cc1, 0x184cf8610003731a9192561823462c47c88d150c223c8590c62ca5848f15920ab29992501505301c56553850075021f4030556bb0094080009a8180300013324a15954e1426283a55e9d84da64074001350240740001203a, 0x98032c6389767caca662649289d93b000182c9d3c0c79a000060a414bb24c6209577a8911190f99d3324a0532b2b100901156f338004c2980581591596fccfc1584298a3ed5dc0b82d3380031b6a4256650009672de589c9, 0x89edb2611b63248b5ddb72826fb604320184614e58c2000eed2444f6d930a601b98d48c92b4931a3162654c39551f223184478976164318b31e923c5699ccd472cd02fe6053b2724509dc7d9cb19ea41a39cc39600060a41, 0x5560e8004cc0540381d2ac07400051a482e72e5181356666d9e2c3b4b896a1d46c6c4d2e279921492f861372914fb4610008772e451a484b64392b0c122e9712d43a8d85cdac9351128c24f49366676db134b01330189b8d, 0x3b6d89a5809980c4dc6c7c47916523c56482974dcc6a88d13db64c23248b5190c26420e8b01590b003c15a265528dc290427ac6bcd9bca7967e461000182906661769280a897959074039f41f33f67e553a8279aabc2819e, 0x4e09c004c2980580ac85801e0ac73c375528d0293a17ac3a843311396002661760f014c752d14c82544309b79a6bc0026b0f01e0000a34905ce5ca3026acccdb3c521c95860c581a30ed2d9174b896a1d46c6b22264f493, 0x876d649a88945a649999b63b6d89a5cc098513d89b6c71b1f2234543088f12ec598590c63d2478ac905e28c2852cbc5244518f3293c0e535e580e59596fce2c2c02b085229132a963cfb51b8c904edc939bac2da3080026b, 0x4eca08004b62049d8001602b2834f942663d3092b0c11a29052323b8f32aa3e446309256164315801621bbfe46826d9e1af0012d21f96326a000b9cb9146438dcc6a464958609179263452425b8b08c12d25c87527804c6c, 0xd21a4001e08870b2359e0000834f942663d3091e4488d6cf5fc89c3c0001069f284cc7a611b98d4958608d18b05826215935f15923c598828f1214958f8b008a8588d70ae18438468a090489c3fcabd9e9e035e001b33ff, 0xd2002664942b2794dca5692630468c588b291e2b241477314bb4798f52a92b8788f8612188691347b53228a10c26d12bcd556820348002b22146509a798c390407b7fe2680026a0f61ec004948d51a1cb1ed10a3298730c, 0x4b896a1d46c9724392b0c122e309069f284cc7a6143b4605ce4f2a169ae61b24291469209a809626d721c9b91a3160520d318ec8cee99267ee14d7ccc928564f29e00d29191e2428ad1ee3e23d22b1e635c928710ae18234, 0x47a45620c798d724a1c0868570c11ba343c06bcac9600c4072662d20d816d7601c0009ae1685b0b6001350620c400106c2692927e4aac0084eb04d1662ce6bc0023a5fa59c004a12cc598004b894259c4d00045f0f843000, 0x46eeb1f089a27082434800474be9048004d6190320004765803b9af38cb483d85b10c7f8004cc928906352c00a6c31761b30c0c3cd78004d41803000041a7ca1331e984d90dcc6a464958608d18b09191e2428ad1ee3e247, 0x9728c0612a1872f152e25a8751b08725618245e4f35c41b098f91b98d48ca498d14b716004c3b626c7a6113569b0a5cc06964e77591b80112dc9e981c8b291e2b2414771e65547c88c610ff159929254324cc58016021226, 0x3731a9192561823462c47c88c8f24ac5958091c2c04201f15954a414007fd132377c26c8d9a9f3fe00055cc17a6e61cbb727da894000c28732e5182a13e45cd2d25c87527a360699802ae60bd3730dc9f386900028d24173, 0x9c138001609988201e3e86dd0047d9c5558714004263731a9192561823462c4949987fe551158f315235a3b9251ee15a3f8b31052149510cb011b84201ef8554a823500f81ea9f3fe0013583d07a002169a75040024a4cc, 0x1471625c90e1a31f11e45948f15a2a1848750ed2e25a8d8309182a18725cd2b0c122f279ae0694907c9e2c4e44a96dcc3976d8fb5b93d33fe56614c2637324c048d31127f8ff0002c1331b74013c8aac2804e5408200026a, 0x8750ed2e25a8d92e45190e1848c150c392e69586091793cd7034a483e4f16272254b6e61cbb6c7dadc9e99ff2b30a5c280962709a498d18b11f22a18447897618c7a38a820fa0953e67f98db44520714000fb3c4ab548000, 0x4905cc611f25430e5e286989c89589b5c84c3452dc3b852e61cbb6c7dadc9e99ff2b2716551fe1ff309b732f12a34d8d9c50006e52b0c11a3162551158f315235a3b9251ee15c3047f165210da8704bd1a3126cc270ff000, 0x876fb5b94be7a6cbcffc8b990564449604111f11e25d0ef16523c560746bd6f9c6074000b04cc49113cdca56926346551158a83fc3647b6dcb981486e5be8200026b0dc1b8004b921c958609174b896a1d46c461278048a3, 0x8d68ee4912c8f70ae1823f8b3105210da8705651a49493f2557f1672fa5f40035563625504000146920b9a5c4b50ea364b9461278612a138ad3627cc221c958609170127ca1cbc50d313912b136b9098dca329263452dc58, 0x8b30b218c9492a91e662c08ac72d2083a000582661b94ad24c608d18b11f22a1844789743bc5985891e2b1af38c0b4172c109e0a8072a735e0013584f09e0025907e4e013c282be09e000dcc6a4ac30468c589544563cc54, 0x581158e5a4135e00051a482e69712d43a8d92e51849e184a84e2b4d89f3088725618245c049f2872f1434c4e44ac4dae20d84c6e6350d14b71621d83a150eedb938045b22d978d318e9e1040e52fb1f2231af8a86111e159, 0x8f70ad1fc5988290843237396564b00da9984b036355588b98e30295820e800426929256662c001e0ad54bca0a2149411a854872c0026b0a2144003133731a92b0c11a31623e44635f150c223c2b31661643192925523ccc, 0x8f71e92e8690012e45190e3731a91925618245e498d149096e2c2304b49721d49e0131b21d9731847ca1320d5430e5ae3c50d313912b1338ad366144f074db0543bb6e4e0116c8b65e34c63a7835f2a88ac798a91ad1dc92, 0x8e98e259000b957233341000216a6b586b182c85900028d244b94609712d43a8d90ec5ecc799296661135120c8da5a0d38a000d7b578f067dafa0d97ec78d78006b2d71509af000c4d8d0c22e600258c3f17e308000d1, 0x30a5fcc0b800881154a8ce0013324a2370b6b716e8d019c000b04cc9286e63525692630468a488b11652323c48418a2b47b8f81651e9158f31ac364921b50e178aec8570c09792c46871904081356c74670874b2a0c9806c, 0x38c28e2c43b4609692e43a93c0252425b18245c1d06c48f159230d14771e65547c3090c6161b98d511a3d1609981e120c948d816574853410204bb0ce1a631d8dadb6883ec682724c83a86d00038c580670860f6b4969c8b, 0x92671851c588768c12d25c87527804a484b645c1d06c48f159230d14771e65547c3090c6161b98d511a3d1609981e120c948d833a668a41a631d8db441f69c872b031d4984682db0a6b065fcc0156ed4670009724392b493, 0x4e48dc0a8867208d89aa280d80013501502a0025c8a321c6e52425b4b49721d23093d1b21dcbf184b1029ade5430e5128da0010ed2e25a8751b25ca3093c28d2425b21c9586091735e0e86708119c0025c90e4ac3046d060, 0x5800343c00097228e2c43b4609692e43a93c0252425b21c958609170741b123c5648c3451dc799551f0c242c3731aa2347a2c13303c2419291b0d7973102339628da58014d762d50c034c44add5a6b88680cb26639506adc, 0x97f30055b98150ed660ccd5e4c9c3c0000750ed2e25a8751b25ca3093c28d2425b21c9586091735e024b9881688c6e641c50d856506aa1872c8c3c4bf44a3380024826a3447d9b98d495860b1e65e31d390e52fb11a4aace, 0x8f66acf11811322c14c2050012a117b413020012b0c11a3150c223c8590c4b62363c8e389800090c8146d00019c0ea1da5c4b50ea364b946127851a484b64392b0c122e6bc04973102d118dcc838a1b0acb2345acc03c351, 0x73ce142129955266007c7c6764c03c0000f10946703a8769712d43a8d92e51849e1469212d90e4ac3048b9af0125cc40b443143458d8fb99071649c586a2e5227b971b4d5e5fc78940d920cccd18ebc9ddb3b4e4dca08930, 0x4d41e83d000940c9d97af2984d34cc00041b095a88ce000714361590750ed2e25a8751b25ca3093c28d2425b21c9586091735e024b98819263466431b6883ec6707884a814cfb3336cd2ceda2598513c15b2f7da31db9272, 0xb00ae613bb7e6c8407aa90a214902bc9266e410402d44aa90bfa945105040d8168f32a91ea5780abcd048291ccb15028004d60580b000102210d598e35cd2512800530aa0c7208000629c813301ab396987a0b689902800, 0x93d1b21dc8b852e01a6b72984eede9b211507fdb62250010ec51a484b61e04489e19c9692e0c21a7280e286c2b32526603a8751b25ca3093c4392b0c122e6bc049731021a4dcc6a927161a8b9815066245aea70076da6b72, 0xd85643c0c21a62244f4a019c81550c3944ac9d979989844d5cc36470115db936e802f4cc51ff72007099c590c88fe3e4468a861096c955d6b382104075508ca881c0010e65ca305429692e4a021c958609171469212dc3a, 0x356024b98811a26aa49b27716e16668a41a631e6106c636fed9fb9872e3edb64577ea88c87aa20f00025fcc0156ed4360001471601d43b4b896a1d46c9728c24f2484b64392b0c122e6bc349ab0125cc408d13546e6351c5, 0x1cae953ba281600414c288588b0029ccc2c05641e827084aa43c0001469212d25c8752e51849e8d807227078852ba8c2cc163d1e26134d0380025ca301469200e1dd89d1601d43b4b896a1d46c93c96c8725618245cd7869, 0x9147ca1d8094b64392b0c122e5cc3483a37324c68c5867c290698c797cfed9fb72827309bf07833ed64ed881356c6d9a9332fe395d2a774502c008298510b1029ccc2c05641e827084aa43c0003e4d7d37081356cd49997f, 0x876958609170387c9ac9ab01296cb988192676e6098591722868ccd14834c63cbe78ac6d9ab722665fc72ba54ee2c0649af5303fc4ccaa6d91f1850ff0008bdea9af0009712d43a8d92e51849e5d50a6609851469224581c, 0x6b22058d8d130b22d9a8e50d324cbfaea852d3627c583566a8edc8a372a615128815e0453ba7258826429b6c9982a1854c43d71f1452a49545063c94100028d244b9460ba92e25a8751b24f4290f0d5da6c4f8b00e887069, 0x1296c8725618245cb981c3e41e1abb5910324d751db852d34c2c8b0d26e62c3352665fdd29411609cc08ac40a7330b015904e0ac28aa92820001d43b4b896a1d46c9728c24f0091469212d90e4ac3048b9730387c83c357]
private def sub_c_0_1 : List Nat := [0x82650444bb71507154c02d5c414e661602b20ac07aa980e10a2a9af3fe5fde4ace01a5040022f7407fc001f2446e9c9997f74a2c1398115c414e661602b209c15851552714004b946028d244136e40ea1da5c4b50ea3649e, 0x1026ae6144f1fe505f98a86a2db0449f966aa74bf9fa1327143c00045ecc4e28001469225ca305d49712d43a8d927a148786aed3627cc28b00e887069876958609170387c9ac9ab01296cb988192676cc2c8b9146e519372, 0x18316212b352fb1f2234548308f520c5640a001b641e8ae7fc0022321ea88a08005bcb04e30ff0012e51801c9147ca1da5c4b50ea3649e01228d2425b21c958609172e61a41d4931a316245c295d4616608786aed65a69aa, 0x3e524e12b98832d9dabb591fe6a8409ab63715ca0bf501a3ed940e559c0b408a054f43250280045ef110280049104db91730d295a498d18b130a27b8b9a0d5dac9aa1026ad8d8e51fe504ffb9840a7fc0031b0d26e635256, 0x282a59f99f90120025fca02e600116b306a22b0004b196b2dc560780004383483a972958609171a228d2425b8b08c12d25c87527804c6c8765cc0e1f29141e193b8599a2906986c3fe815a5b578f0e2c0e0000d830463c8a, 0x99a291ab0a300120e5a0e307400129a300380012d25c8750ee364b9461278048a38b09212d90e4ac34460c9322e0e83481c84d3183c4451585cdacb4b7286a8d5cc098513cc933336ccbdb642930b15db73c570107887c8a, 0x9683749a14d6a88c0001733fe3bd90a05980894001051de7fc0e3b46e4decf948a764fec5420500120e5ac3f20a414004839670fc778ef00120e5a43f1b67fc0000921c505ab15a0012d24315a2820025a48528443800009, 0x9632d45d0ba0012d510aaf0012d65ba155060025e9851aa5f99aa5c00120e59cb71e096c004bc9772ea614c00746151825365521e442594b40025d4bb7729640048396b2c642c8696841c5732a268535aa25300120e42c86, 0x76f22a45cbc5b68ee6647905403829a577e8b359682d022aa16e00098530251aea8520e8348095062e8b9b211dec55aea5a8731612446d4646e627c4e36cabd2b2468d5321db8c19271652dc8a1509051f9db88cac96d800, 0x5b91591ea478a91663e24222b1ac434388aa90d25add998580ac82b01f01d2580005403a032dd00007214aea30a0e85195a44b30404b1597a5cda6a5a4911426132189d3212db5d8731b52b4933b66e4348d189ea0cdb2af, 0x77925a37c704589763baf1000b76404814bcbac004a845f0f23ec7e4beb740048396a42d6e0000390a41d2ea146614ad2259820258acbc97a5cda6a5a4911426132189d322453f34b71b62c35d8721a5191b94ac306499db, 0x8d532060c464b690473ba1606002614c003802597b15074bf4004a35d50a41d2fa174b6cb9bb469a4156d8001a2bc579a3b5f40016eaf18e09057980045f2a11d4a19710aa192dd5d71564125e46d1fd21c404a094633448, 0x36c9591e46a99030649c2c8631192dc8a48239cedbf386e898078a84691560bb510a21496e30376e609328d81b2cd58897f1d4a49850bc42e8a10b80045ee918500098528e1483a5d51b260cbe5fac852d2488da6e627256, 0x3011e4c00002fe6014a18000128d75429074be8048d15b71b25f217982c54b9c7969a8ed2d46d42e002519855d50a41d0d19551f12eaf3012580ac9840d31b25f4c162a5cdaeb4d8733092d3218b092236a3237313e45c4e, 0x4b895a499db3721a4bf9809980a80705354eb35968115105fc0001c852ba8c283a14656912cc1012c565e97369a96924450984c86274c84b6d761cc6d9169712b4933b61a62c4bc2c05642c02b01e85d54c568601442923d, 0x540382995954eb342bb2d0a00455b9e5024ab11c27a858fa1880a1478478913713000025b1222440025b11e23c0025c0570ae0000e4295d46141d0a32b48966080962b2f4b9b4d4b4922284c264313a6425b6bb0e636c8b, 0x8d4306498a83b6d456e3b75065fd9a8d6301330b01590b00ac07a1755315a15c300a21491ea478f31522cc410ed1f12149522a59e35c384689357f1822eaa514532a75261e620ad7268e1c39d02e6001350760ec0012dc94, 0x8ef24b180000bc575add2eb24e2ac824bd1fd219244ac946354968ceef0bf80045f0bcba8000120701d4295d46145195a2e689660b156bad365ecbc4b50e6614584911b590c4f917138db45099096d2e0d10d26e52b24b, 0x5d40e8c023030b2fc71a536e4e64718009070fe5bcb390b2c6434b40fe620719682aa4f58f1c84a7038c5bb912c535950e30008c2609828f0ca96521738cb051280097921e444894b285c004c15bed34e34c259460800248, 0x956bf80026b08e11c0026b090120003fa780b6d7980090b2ccc5adb0009a823046000932334654a89700042d3e07c0004b487f2c4bc0bf6682fc0048396a41d2580020a7fd1832a4a721e44399772dc8c400020a7fe48429, 0x852ba81d18046061578aeb5ba894ff8ef20a38cc44c0768dca5e37b73296cf948a91292dd93fb17e164f824c00e970300465e60c14b2ba09011d10304959090db9ad5fcd7d818e26140025b0e21c40025439a60600216ca9, 0x9210a57503a3008c0c2af15d67fc779051c6622603b46e52f1bdb994b67ca45489496ec9fdaf317e164f803049801d2e04652cae88c8474412b2122fe6063889db616be6a45f80090a6a4d48009070fc8c9190005ccbfc90, 0x714c680030f2b25826602a01c10553b0f0012e0208410000ac07842552c3c0048323a474004b11865e0001809200e85e9682d000247c8590d2de5a4912f04f4aa96874a8c0b40009072cc7930e0011e26134d352000b997f, 0x450c721222007eca17cafb0bf12c2accc2c0184acb310b0c700022f866cc40026a0c2184004b80aa1540026a0be17c0001105aaa1940009210a57503a3008c0c2b7f3e496dcc97f2f43898d31b022221713da07ec700022f, 0x772dc9cc96800e85d78add6a845d8ab4d6bac3d8e33c000bad6ec967789718e45590497a3fa434a04918e00092cef12e24c920baa149800748c0c2b2a90f221aa11d2f05f929bb96e4c39bf9f276cb75788c77325fe562fe, 0x2d09719f2eb6a8c39bf9f276cbc56e9176ac7c00391d49896cbfba57b45e98d0e2276c6c4ebef326a754c037090b9c9d8004d40dc1b8005d6b762ac824bd1fd21a50248cf800180920ba8c2c29075304d4a53460caa43c88, 0x2d093003a5c2fcce0bc11d678d5dfd31c6ac7c19f4ac5fc8a09da2007eca1f8ace32617d7c9792f83899fb1b03a2d1c38b40009a80e81d00112e55055899330e61602b20ac212a9326002484295d4ee5b903a3008c0c2b99, 0x90b0fe434b11282003f8937641fc000ab20ac4cbc8007322ac828bf63ec4d8713b00121e443b617e000b997f9210a57503a3008c0c2af15d6b75850bf9826a59525390f2210bbb96a8dc9871176fee658aa5b3e522863bb6, 0x5d40e8c023030abc49d8ef6af305a69797325a1878073b664d2d8b40005f88fa0f7dc64c0048687e7a8bf00091292d899790001e2634264604ee44a4b2f21fdbdb1f4b6b6daa09358cb84e313b0001181801554c24c004b7, 0x124214aea982601ab97397a7a8bc973001241754296aed34d4980460614bfc2698c1e1cc96861e01ced9934b67a80049030abaa1497f3008959e1730005ce4803a852ba85a1ff3522d0001739202d25e87898d098bfc29, 0x96c400800009210a575180460614bfaf15d6b745a4c13525ccf513b44aca98f48791085cf91ca772d51b930e22ee645fb152d001d2e31c67cd598d1f02f4fc6122202d0002169ca3940025e93b276000d4cc14a65e65e9ea, 0x982d75abc7863c5a0004859666649d8009672dce49000002d16eaeb920bc4c017f852ba8c2a302d07fc7790527638cc44c0768dca5e3996f722525a5b3e5228e5059764bcc30046060a5953100334d59739f0090aa071800, 0x2f4001069f26af2fe3c31e2d000244c2698c1e05f8e30008c45a03a1680005a0e3012070b4100852ba8c287888b2f4b9cc162a2d0001ff1de415bd973000615754290740248013b2d07fc7790563cdee5fb727a6a0cb4000, 0x90e5cd632ea61cdfd798009072d06eaea0008c45a35c69894c7ccc0984f499030f58c00241cb31f23e40048396a4352980044b330b01590c216198a25001250ac8620ae7a91280045f0d0f500045f2a21918800130055bb3, 0x939276252379051bd2f4928e0be8004a14568ac0023142e0246331568e002588c618c00055a0d3e530987b1e6820025a4b590637483b83678001188b44a63e5c1b1c00120e5acb720cc28002311c65a150a0d3e485e44c88, 0x6af1e19037e0012e250ca7452d9c0023a945291b30002c0160acb620009ac190320008bde0b540010b4d31a6000bad6eb498d49422547f46e97a413490008ea24b49000bad6ecac5fc971de496930be92b49a6631464da2b, 0x783e1b78f80008e9b7b6f0004f9cb4011f03e00023a808e580023184ae61bfbb96e4e4c000b4462c39754895e4a859e37217edfe12b8e0008c572af2542df9acb4c1b896d854c279cc7987b8a00120e5a4b71b8370000b4, 0x2d118c58913222562fe8964fa359ea4785d57530e23c4887c1f2914cf1b90bf84aca11032d7b4e950236f2784f00023a7b6dbc0023a74c810000b4462c397548991121e4a15971ce4df630a6e4e0ddc9566e2811b720e, 0x46316175add4bd2092fafa4a48de234aa8dc5e10bc8991121c9f241662d8a660539292b17f34949d108baa4a6cd105b3ca68a7259de4678d70e11a44b3d48f1c511723c4889e3151f03292d9f2914b5d8eb056fc229ad88a, 0x682d1dfb2dd5d6be88bb496bac54d30c76a80c90108a8011fe271de4be94003c822491908e95649e321b74671943dc7c22b4f44993d8a501c2a9b54cc55d05852800474d189300094270c7c00096c3dc7b80096c49865000, 0x91121c5535c69832a612c0596718528009072dc8d0ca0008c4529751c65a150a0d3e52257530e638dfd6fb0a38cb00550001688c4c44ac5fc5d4719685427c90bc8991121d12af3614dc9dcbd27302ac82ac65d4c398e33c, 0x12d0b811a0008c45a487911224719682f4294553b320ad1da62531f2c399e0f8000bc575add67d1552e4827789092f4968fe1a637a4347e492352518a42a80020d3e438c529ff1dec78528004622d0529751c65a150a17, 0x2e000118cc214a38d0bc899103712db0a194c79e734761e5fc7c13c000b05651c61f0001188b41c685e44c8890e7c906aa12d05e8528aa0123187c4c263ccbc7791a68ec706530e58cb09602cb0b6718930a50008be1b126, 0x96c484710001687181906603606982bf14f0220dc2c45003dc7110c7040680026a0340680026b0cc1980023184b3198f18891470c002311690966332097885dbeb2a20aba9881880002d118bce73adc8ba800168b79659c6, 0x309258bc11d2ac83a30bbc8c88ad98c371c41ac220f7110f1d0189d404431f8a84530de40519b814028004b69072cc0500a001284f490c000c6da20f71ee0009f2c50ab33035b0521822035800474b58860004d41ac35800, 0x143bc82b2079cbc9b93d20140005a23198429471a179132224393c6b2ba98731c68eb7575af12fe2a97d1172e12b18aa255fc31da497561ec80e1c8a5e42fd9db5d6e4ee40d08a8fe97d2848227c4912124f954320f546f, 0x6a40fc001051df21e444896a0ba98737c0340005a23114a85e44c8890e029df3b3730415e034c5e4e397530e67896d8e37268eb7575af12fe2a97d1171feda1129f06a86d5ed22007eca18280a0002d1188a542f226444c2, 0x1b64c47918b6b21fc002316e41ac004b490c5341f8000f02ac3f81a00121e444890152fcbd00a0008c4528e342f22644487014d5e3c37e9143e57931e84a3705fb50034dc9873477720fc03b973bb00005000462474ab373, 0x4632ec7f800190834f906b1c65cdae0f70000685580a2f40fc529f241a321913d261c1ac71b5c2e6294002314a638c00231542320003ce2eac28359ff0fed65e9088114294002315e4228000b4678220004b487f20e59c85, 0x77e6d4002311f266c002319145e8000b46fa5e0004b796b20dd934b20c5d4002317304f00003f14a92c0d0ab980028f920d190c887bbb41fe45d7897f126474e32cc2420005a2d023a0006410c872f4c8b80096a87086000, 0x41c001189562ac0025b12524a0025422f746858000b4406810004a873e80c000b45f0808000ab2f02a8bfaeb9800c80d9c36347a4b51f03860005a39e3e00021696a2d400216a163d20025422f83870c004a87ee6e0004a8, 0x2d400118cbc24a001788aa5f52b17f3492febad6e81a157301da0ff278ec8bab0a3fe3bcbc17a3361644984644a1801832236a6e0e1a026085a8a199a36ec69022166be7792b1e924ad0cab20e7d4b220089d13a00118a0e, 0x3a81b26690e3bc858000b464e778004b33a8750002319744840012107e2952580a13a430cd06c276438dbc6c6b82740023193c6dc004863f06680001a1573017897f13a1ac7192581ad70b9a5b2f4164b509313a0005a325, 0x1d2000779ff7f68acada370002d1c5a2b0012a1f5a200012a1e7a160002d118b9884b31a45100150fee604c2832e2d0b91a654474000a54960680503f13a4844516a42cbc4bf89323a719662c31b82740003f0145a88619a, 0x950e205d80014a92e6009d6983bcff81a1560289088a1905e1df06b1c70949e1737f496c8eadd5d6bc4bf8aa5f41665604644a054302fe6068591034946e7295a04840450c7495b2f81b1640bb4f45c59a0d40900025b0e9, 0x12a117c101a8001788aa5f52b17f3499804f1df1f21defd80a9b83fe8345dadd0c066cbfaeb2e6c287f81a1d25c4ad97c668308039192ac8388eb24722d60d31436a8a8819044590b146a05f68a2ec004b187e3008e800, 0x2eafd8778d40011e2611ff6962ec000ab9803fc92bb414a0025a4852682740001a157300050a5496275a61ff1de121e00ff278ef8f920d1eefd8b99172f0c296eaeb5e25fc5519b0b2119128150c02ecf82023d206c6a048, 0x14a5a8bd32241b0946e40d2ea2ec358ef6f892c230592187c0230009692dcb48590002ae6001a14a5a8bd32281a1adda20d84a5d4778dc176df06a19b5babc4bf8aa958bf82c84644a180181b53866b582046000c8906c25, 0x61c92d9e48a6448345db4b73ac3c748000b275051b211a80017509d07ed40550004622d06e25b614328b984865cc4d750480008c4650dc97b2ea5db2a4601200000a0902756d846242228b50460001216d89d0342ae6000a, 0x2d1188ef63c4159d30e5b6d401fb2e9752ee5e37d73a3e46a2f12fe24d728e938c24c000b41d23dd9d30e5b6c41619ff20ac7906b5007e24dce8e90008c45a1f29142edbe905620c399e0f70008c45a0ef6aeb01882ea, 0x6424018f18565f2ea5dcbc73cdf5418f91d2922278f755efb47480096677c7b800460431ce8e900130a6001c0121e222cbd1a8cbc7790530ac85bd9001a8002614c097acbd8a83a1a80005a231154cba5e4bd1de24c7b893, 0x6baeec1d0f9334cf1f83109120e8000d49853000e2fd18cc417532e654614630001a9300778e91751b08010c4907506333a1d20000e0e9174416610ef9803523610063c615cf37289e3de64bed218000828ef1a930a6001c, 0x8c91ae350d18b716a490d22b69252ac318710de182451a40025442e2b600068a5647630615c3049f0e0692346330b0910d20001a633c5c8d5150c212447a8f8f51430005f88fa0f7ea45c004853584300001c0132ea5dcbc, 0x92656ced9a60180e8004924a81a468cc06209591d9221830c198a4f47f0e18cc411b239cac9600c4b68d30004929561c437860914c28008590c5248c12b65f215c304685f00023b4831ccbe00045e94128c3e2d200126254, 0x6203446945b8b4d0e554922f86164995b3b66980600c0009712601c18c85e600d4620c3a612ea63ed5d9520d9789699e0f991492e5dcba0132f9cf03a276431dc99a22e344a1a541a51922db438d51ae2d169955248be185, 0xb2030060001d2352614c003831a5e25a42ec417530e678c7e4500c8a1139a180c0000706a0e918c96a614c042ec4125cbc5d4e759520d61ccf07cc8a63f2e80483a5062e8c99430180300025c4989523246b2d31a9abcc0, 0x1145a81d000014118061ff984ba84e83f698070000480180300023101931a12b2a5d4c4077b1e311228060000187ca1320d654c79750ef620030000b44622a9974bd9752f195093620c3925b3c63ee747cb57696c3ced97f, 0x242d700e0003fe1218808800131a13478984d2c24000014118061ff074120498ff24a6a44e99b6202201d0004623284e8004632f4498000140e82300c3ff308b517a3365e5a693c07ec89bf878090001068dc6960fc00121, 0x1a8002419291a40024192318c0005a11a65d2245f8bf0000e8874cd276484451de154000052481260001d00908c00005180074000054580380000546d0180000501c97f1e00600a0000282300c3fe0701d30e5b62204eb13, 0x98002369b90d23452435111313a2c35723c395acb6c74e6a856a1b986c991e8fb01aa815a2a65a2440088300a648c94800474bb49180046232a278c622ed459991a000d5c8744e218f15c01170012d0bd90c000348bf36e, 0x43a80dea17165c4a5b7029098e9c9f9575d0b8d530110b60420f85858e3144aa730d0db0ac1095501300022f62e1a00026a0d01600002915a86d64ac70a7330b007a2b20ac078585528982605b80eb8d0393f530aa193197, 0x2e256d018bf0009a82495b0002d060b2f74a5c53c20327e4a45c10f59250c0026a0944fc003a583b079d394c252001188b4490c54650f9640d5da744f18cd4599a538da3512b4932e0c3de98c14646e4348d111313a2c32f, 0x15800241cb41c22fc0023116802622cbd034c546504865e2fc2c8480008c45a42698c1e25e81a88a0258a8ca090cbc5fa4821c3e590357282d3a278c66a2ccd29c6d1a895a4997061ef4c60bc51a24308d100098e9494943, 0xd65f00000c4ac304bca2610c978bd800018028dcc6a8d645630c543085e40000a018070dcc6a0d311a20a3f2d400118b332d2001188d41a8001188c62340009088a1c23e4000b46403840003a277335908ca00024c560bf, 0x4fe0b4e0a982200001500e54e6680003a61e2ea66b572c0d88aca6931003c159bd552f58291930000321bc30482620000b44f0614000462423fdab18000024c7217f1c800118b2b2fe0004983a2d232227cc284a165db9f0, 0xae218d300045f2a21e17d0001184983a038028060694ad24e6130f174430f822384a2fc609b98d45e4688ef99ad5dae969190290c04c023cc4c639851ca5f63e4544784b51ec318ac904c9ccc9280a8cd0530aa44183b0c, 0x17e7c0359e87b90949e223220d6014ae65d014cd49a60d4162661600f45655900f05608411409550a20ac2ce142289a406a0009ac110220009a8108210009ac3506a00016cbe9a6352000d34cc6c41e9131a6001250ac87b, 0x926304348d12d2320450a430113e614c0091139dbbc80d60a5f9ae340e4795eb1082c31d5d2ae30a43c7d8e57082880000a0180e8498466aec3c77ccd6ba2e872256926304b52323721a468969190228698a49841222710c, 0x59aca008bb7790aa035a077e62880000a0741180601c6aec3c77ccd6ba2e8722561825e4b5232114290b015901e0ac5113c56501d2f45510c28800093074118061602b20ac07aa90a4145abb0f1df335ae8ba1c85aa4aa56, 0x4d24bc8812d6e0f5e0b19655c450004b62284400022f7b0288000460742e877ccd6aed758797c0d4288350001260282300c074d5d878ef99ad745d0e44ad24cdc8692d2320450d314913c2444e64696c800a299866829b2d, 0x2d1ce9b500024c1d25b61e2e8524cd89e581b115901e0ac8a11400024c1d00a038030b015955214828a56182622499b98d45e5190691a2400bd44e6ae6e8d78a2531154ddc078f24f103caa80b1f11e42c8628d0deaa5, 0x3a800118c133940004980a0180e9abb0f17439034a569266e8be1b92d232069ccd89e3bc2444e6464526649433414cacb2d0a0b34d7811510adcf2ab4386ca035bb73860001d00c0382ea614c03e05c8dab2a15e3253d1c3, 0x3f9030ec0000220b40802c55a0b00026a0580b0003a77b84cd0b8001688590b000950e310b000462349018004631410100007424cea1688f12fdab8ac219094f4b1e3d40001d4786ae5e88022b3d20023c4bf6ae3712db1e, 0x1024cd9a93300024c1d00a018120ea16833f2fe3c35763c5e9bf0ff2424011595a234d7d013104dc80d2b0c12e2858c60151a2738dc9417f713da89252f0a58f98974500b1602ec0a7330b0159084a4d519388b29091e1d8, 0x6a243892bbb174a0cbc0bd2185c50b1ce02a85c879d826730e5525747a8423e4564406112ea3c25a90662c31446cd5a516f1cc32d4927745086c4202c844a0091a2502a0013583b44a0000e0c51b09c511800168eb510000, 0x43a6e4348d148c9091e4568f88f48acc38d66ac432a243c88000335636394ec00015a205ee0e600024c1d00a0180725fc786ae1218f17a6fc3fc90900456568ea16833e469afa026209b9018694ad24c950c11a2505fdc4f, 0x38028064bf8f0d5c2431e2f4df87f9212008acad1d42d067d0111a4dc80d2b2161826e4348d1282fee27b5121c495dd8ba8b291d1fc568f89051dcc58a8611a542c1962c9142aa059059604cc87a2c80000c0140712b0c1, 0xe849c786ae2c87ba2b3ba001189dd1640004983a0192fc241d46205a0cfc786aec78bd1006fc8ac908ff24a808871412b4430bc3bb2342f541b5f4dc80c68a56182055d2a1d1cc7610b1ce318a59100b202a0004983a, 0x84b2fc241d46205a0cfc786ae33a2789e46e369b226e6d080ccd8d10d295915a3b1824009d9d51ee90522b443e625cfd98a3a0f34c0990132ac04f000950ff122800462e5d1b80007424e3c4bf40434d11a300002d197a23, 0x84a120ea16833f1e25fb571a28399cb7e456d48908ff24a4009d97e2f0d59b220f1b47e4fdbdc2faa0e2a9d63f51c9584aa3a2900fa9d732092601be5552864eb800475135248009072cc7b0f60001181d0930180700a859, 0xd291e2b23b8f295d1f9ce3144923519f8f113ddbbc80d6a0ce39f33e0dd47e2a73f6841ef9a336663c42a9e5529d13dc1614c585320a60012e2509a33460025c4a14247ec0000a08c24c0603a038629239248d51580a859, 0x140300e0938b291e2b23b314056128482d067e5fb390d295a3ca3f3a124e3e1848622987fa376fcf20f220b40eac453000074118063394ac3040a85984b2fc241d46205a0533646d07e4530000380284983a018ce52b493, 0xb28c0eb8a614c0001d00a01824c0e18a8b291e2b09e5b84689246a02b0965f8483a8c40b419f39c299a90343e6b15b244f2fcedc3484447e741042b4511118899582db2555b3362b2770c80d02c0a394d2642b82980003a, 0x8f9119569843e80d50642c2c2ab0f30fc58a1124aab72b21147e000474db4b08004d60d41a8000740304981c0b3094cfc7897edf91188a41c28c34a5646e74249bc855a81cae000074070050938b291e2b09e5b83d88d015, 0x141181d0930380316e11a8b291e2b0150b3094241d42d067e3c4bf6ae8ece715c2423fc51b21276d586d3b77903f0bf3642c2ab4eb1d02fb1d1208fc000070061f43f45f63a2412c20000501c8b291c9246a0d31e51f9d0, 0x3142987e0d141cce5bf22b6a44847f9252004ecbf1786acd91078da7b86c8fd1612fa748fb1d5554a988989e0000280e18a48e4923545641071e231e77be6ccd918f53eaa5001b2000071239248d4744faaa980679ce3800, 0x4d60c4188000180725fb5718ececc0a361922187e000074070060593d31e25fb57456c85070d10d2958e723f1831f063a726764c0530000141181d0930380322ca478ac2796e0f62340542cc2597e120ea3102d067e3c357, 0x1807034a563a124d568315cab84e311300024c0503a08c0300e04897e751880158b22989d96833ed7c8d4256a091e2b0593d2229070d10d29591d9ce47e74060c938f31f0c242c1f8c547fb563f2ab418ae55c27187e000, 0x6205a0cfc5913cd7da811a5b82989d8fc6fc4847fb561b4edc8997d182758fd256550ce4222e158a04c4f00007424c061683a867dafadc1b4edc8d3506ae754fcaa6226dcd9cbc82fc6e021ae158a04c898004d410c21800, 0x181200a8593d28c0eeb4484a750b447897ed5cbe8c148695907373672df915b1b6a44847f93b3ac468bf3566c87e8531ce3e6ab47e0000385f62ac728e32a8530000141181d093038030240150b27a5181dd6890965f9d4, 0x469120d90003a85a1b9b396a45840001c3d28c0eeb442601a4e81f455a4c00003a1261180e1e9460775a21d48f12fdaba0e672559bf22b6364849d9d6234d59569fa260000064786ae754e722b1a28388980007424c2301c, 0x48d15a5fb5730226466ab14f2768668000140700645548d15923ca56cc7a5181dd6892fdab9302c2344349b94648f0e823d8d31d956c7922a264fe9b29251ad3d2ac8850c0661da468cf4d90009429751742b8608ce34a4d, 0xd31d5561613ee74c4c2ab4f22f04c0000180701d09308c7a5181dd68844cea47897ed5cfc8cd3a01a5073392c2df915b1b2ac4849d91a6ac3340001c3d28c0eeb448f0d5cd90cd3ac7411586941c6c80000a018070fe097, 0x460775a21d02d1094ea3503151e25fb572b8ab5571211fe0d451b766423f89dac55d016cae0009427b066800014070061e9460775a211348491a2b1b219a261568993fa9e9560cc3b49f84c0000180280e2a648d158e81d9, 0x9251ae15c3010c90cae0344146c8960fe6ec3fd03b7e56078c4c0001fc4b9420fe0000e9418fe552618f39fb38e865443ae5785787f000942844e3800074119629b20b7335649b200011962ae80b66c80001c0741182c9e9, 0x180706886939c7411c09e00024c1d00c0140700a8593ba7a51842597e120ea3102d067e3c34413c91a2b24794ad987e242226261a836431513da8bc8234b70bf3b71a21a4dca324ac1ad41a3c3a08f6499f08f91e48a8cd, 0x380542c8cd4612fc241d46205a0cfc786af13d1b8da6d038ccd91a6fc8adafa6e2423f1dd8d10d29585d0c518324cea92a4701a0eb0fe0008c46a8fc0000ea3c4bf6ae4ee66b2119a0004f161140278004b190c28050000, 0x1886e43489e19a7751c27231c55dc211340e820888445c644c0001c410a008891100024c1d0460905a0cfcbf226df8908a36ac0dd612e738cc1c29ccc2c05642102b04eaa48980008c2280db565ce0dc898001260e806046, 0x89ed448d2dc76e44ceaa2b642228518ff40e61504157088e11603075c614c88ccc31d3120b2b0222000050930740300e47802a166128482d07504c4bf620255b244f33ed456e3b70d6a0cf811a6a02045025692630468834, 0x40e615040445800a5718e521ee1014800074774f48483a85a25fb574e4ced530435800a5718e521ee108980001424c0603a0381225f9d46200561289813c164ee96833f1e1ab8a012a344349b94acd41b20c406830649881, 0x96c3784c00096c3cc14800074120ea16802b094148ac02a0004980c0740700a8593ba7a612cbf0907518816833f1e1ab89813c3f9a8c01234b7050095222edc688694acd41b20c418324c409133aa63115b2152c228518ff, 0x2342798da0323c3444f00008c0e84980a0180709e4786af2fc2442563c7a4870a82f4df890b56234494bc202200fec0a8293a85a0cf8fc1a21a4dca5623c8584c32a4709b80881660ab0029ccc2c05642102b04eaa44f000, 0x1da2347f48e2220025b48d1fc0025b0ed9183b40031b6883c479800074118499d42d067e5fb572f4400f4b7e21c504908ff7f6d5a2791a6a23780003a08c24c060150907523c4bf6af0949e0a863c5e8f4b7e21c48501356, 0x1e8758341130000308f0f11a2480d03841e20004983a018070234786af2fc2409e1bcc782c8cd3ba8c00a8293a85a0cf8ce89e8dc6d3681c666dbf22b242eec5d0f31f834434a5623d24d0b3611ac4453d0f43ac1a079800, 0x2220001d093018070230f35b846a3c35797e1204f0de63c164669dd460054149ea3a85a0cfb7e4564847f8fc146d58688694ac36860c9342cedc6b0982268e0c09116a4285532ad06ab8d740430290096785825c0000e046, 0x741180e0da05271821ae70280dc2dc020d0160702cf028000060460380a488a861889cda90a155a0d571ae80860502dc020d0160702cf2ae0025b108210000060461880a44c1116a4285532ad06ab8d7404302900967858, 0x222a18840b82ae2340a2c02bcab4ae2d40a7330b01590840f54c9a330ca723e4234191500a000942688c30000384941895c315005c21582b80004983a0183f12b0c11b4344929f91425720098a2bc00118a592b800006093, 0x2bc00117b162b80005a32e2ae00049a3741c55a009110001180509307403139b5797e0541498125c22879adc2351e02409e1bcc782c8cd3ba8c0f51d42d067c7f9251f8d58518d10d26e52b0da642312350c1926edd419f0, 0xb288c5d1681e6b70cfa3776e1acf827302a0a4c091a3ba7a8ea0c42ae3804c15c50c2e05e15e55aaa14004426eb01e383060a14e661603d7058acab0508a682102825eae13499e26e0004981c46e541e396f40ee11e418a, 0x22234434a5647124cab89826e615430e017057956a80142239e408e0012a117b8f26e0004983a0180289708a1e646a3c35797e1204f0de63c164ee81444628c888693724dc6881400024c1d01c0191e1abcbf0902786f31e]
private def sub_c_0_2 : List Nat := [0x8f0d5e5f84813c3798f05902ac85119133ac3f0930691ac238000930740309708a1e6b708d4786af2fc2409e1bcc782c81502823851a231f81a52b0d69260500003a1260300e4786af2fc6f31e0b2774149ea2d067c7fa37, 0x2fa29a2aa438e51591fa468b22380003a126070060f35b846a3c35797e1204f0de63c164ee8150527a8b419f25c2280a0f411c28c7fa3722234434a563a124e00a07500639e38953e655d53098298615c20b80280001d01c, 0x42c5b0100004d41c839000126ef0ae000038030be8a68aa90e3912495494225c5d5fd2ba568a60000e80e0461467404711306eb24970352ae44c0022f7fa55c00046592b9c3712e000a99569b80860d5629130000700600a, 0x3d61c55829a8606400f8004d41c4388009371124e49d0400001d00a0381641015992810a6636282c7ad5829a05007cc845685691e52a35512d99d816e03e0001d0598f0d5cb03e809d33158a9b0ae080c8c2c8628d8393b1, 0x24490a3a3324c51546cc690ea0001d00c8f0d5e5fb1e0b28c22202067619476ad41fc20e4715e0009a83286500007caf01f00057a6616082c56558042050ad4af000928104acab37d00995895e00007e258200ab331b1416, 0x7d0138132ab2bc0001d00a0191e1abcbf1bcc782ca30052a195a0442bc1d66604144a15559a9727c63429c565a8388bb0750000e80500c0380a5430598f12fdab9606c5058ac9880840f43787556aa641418f7f11651a96b, 0x2d067c6d3b7226495f4a0f1470d64bc99456dccfc83778eb0964ae703e3d0eb18e6c607c0000c07404d41cbf6fd1e1ab8de63c0a40f87503e0003a95e0ea000af4cc2c1058f59595541081e82855257800494082894acaa7, 0x48c38920c590cb1762f2504811cc3280027d2ba578654a12c16a4734945d837c680ca00135838070000ae0930740300e0466ae120ea0150522786f47897ec782c8cd1e6468f51dd5b83c40a230688838b097e2acdf890b68, 0x97e3798f0593ba8c1a21d43d43c562813052a98840a61b4334b419f260759e3aad070b9c32855998d88389880ca0000e00a0182989f46a0cb15923c594841c8ac84207b080328002c01ca664380ae1c80000c0144fa350a6, 0xb2775181ea02a3c40a3442c25588d17e6d0369dba0e6fc495f4921456334149d42262980faa648a6e021afe5812b4328725ce6980f8000181c6664942b21c82ba4246d0b0390006c41c4c407100024c0603a03811a3c357, 0x288c1a220e2c25f8ab37e24207c3696833eda06d3b74567501b87554c6e1600430ea0000e03734c7581c2ad0ea0001d046146b25738340ca914368004d41b4328001260e80e00c08c278241681e6b70cfc786af2fc6f31e, 0x8c0723c35797e1204f0de63c164eea303d405479adc1e2051a211a19a0a4ea20e6e6585bf22b2fc55890b6803e1b43a97d3647581c03455a07c000461260e80635702a0a63c4bf0902786f31e0b23347991a3d47756e0f1, 0xac0000603a1260723c35797e1204f0de63c164eea303d405479adc1e2051a201f0d274014aad54c95860860926750b419f1b40e1db9a6580110e30435101b60116f2a0161e3ad13140d5a90580002d17b86d0000304983a, 0x180e80e4786af2fc2409e1bcc782c81f4ac3040a82954c4fc79adc2d067c841dd4607a87881468816066b58314f68359f0234600349d055a182499b91a256c372c134d1542db050a7330b01590840f42b4280ea00250856, 0x314c1429ccc82c1e83b37a8f23891ec560ea0000e0930180e80fa569263063c35797e1204f0de63c164eea303d405479adc1e2051a20693a0468668293a8ab42c1806fc88c450a3064b04d32070b61d56285800002823093, 0x5ce064e32c50ea0004983a01807d2b4931831e1abcbf0902786f31e0b2775181ea02a3cd6e0f1028d108d0cd3a85a0cf85806e6003aac00f47182c000168b2c3d00008c0300e00a4ac3041b8603721a4689a60b6b141a358, 0x168eb04f0004d61d03a0008bb2b82c000168e240f8001267525f99b234df98da0202a0004980c074120f51d48f12fdab81513c3798f059460774668f3234b707881468807c34a569261603ab7e2423fc970a30280002308a, 0x14030200a85b867c6d3b7507154fd0f12c1330208550e64f9283e075c4da2b0e22ec3c40026b0e61cc000930140303306e0d2dcce304033e5664a0420ac1d1f209e3464e1330f18b249c912854c427078800474c2078800, 0x2c30d4178f10ca2983887299912c2a8f100024cae03a0380303706992f264e30988f0d5c0c97833e3050b01d040bfa568580ccc14788f30af331b12264828d6158f10012502b9590ae000060864848da160f300024c1d01c, 0x6fc8383aa569263c40003a1261180e00c028120ea47897ed5c908ff24a808c015a5ce28d8d8a81b47a4eeac2592cea0001903e3c4934933f4958329612fc55c0f0a60e21ca6644b0aa3c40026b03c0780003a1505a037069, 0x4550c4388004752865c22f48f10114c614550b218a4d46911d1dc5e49f0fa3b2440e2000328a60e21ca6644b0aa1940003a0380300c8a86ae49a499fa4ac194b097e2ae078530710e5332258552260001d00c0907525f8f1, 0x13cf909c45948c90a2b47647c49c0013e4928d63a4734a01c80000a018070370651821024a0410aa1cc2b95927c3cd283e075c4da2b24648316618c680e21c0380004752865c24148f10038a2c4808fe39c744a117e3024d, 0x24a808c015a5ce28d8d8a81b47a4eeac2592b71dbc00032a0c0f97808044c371c60d2dce4b9619325fa1a82f5c2194609f948a074102fe95a160384cc2c0d88ac9880841583a06f0e449e2a8f344c6112f4750320000600a, 0xea2c87b37e6368080c8001260e8240752423fd0115a6887a43a80008c0e84984897edf98a97a1a6d103a800074030240153a92fc0cb7e41c1d52b493032000230932b80e80601c090054788143a85a0cfc7897ed5c908ff, 0x3600118cc91e20002303a1260300e019028120f51d42d067e3c4bf6ae4847f9805ce28cad0a81b47a4eeb51800ce83aadc67234434a561f6306499f90dca99698e542c9c80d8af26ee08b78af0000e8498483a92fc0a819, 0x8f0d5c0a01f0907a8ea19f42c762128ce89ed912294e0ea0002303a12607006019028120f547897ed5c57b7e62a5e8450b217428d8f33a5ce1d49e2370b2ce6000f11a21a52b0fb18324c6381b0649c93d2a85202c0a7382, 0x4ac4847fa0217a47860b106be1d47d8af2007a42c9412e2cd499bbb2df30d418ba9548f63e4564ba90662b4a19626dee2777e043c58292032000a640b13626c0003a8f12fdabb1e688164ee8af0000e84980c97edf9010ff, 0x2f47a46f37e03e5049e12124a3f0c03bb0d29585d0c518324cb892a4ee1a0b90750001181d4bf6e63f0d00a0406c54520ba77a06c000930740280601c028120f51d42d067e3c4bf6ae0640d8e333646901b7e03e5e068869, 0x180e823093028120ea16833f1e25fb5723cc403ab1e84a164ee89b89e8dc6d3681c666cbc37e17a2c0730001260e8928ff242601dd91a506d7c7341116000200c0012a26c0003a0181180e0483a92fc8f3101880523c357, 0x8e9b00f60000e94196d3ce27873000550a60cb8750000301d09308c0700a0483a85a0cfc7897ed5c0d8d10d29588f0751cd24d8831e1f631612859470774f10fd6fc494bc0bd1602906d0688007e84aa8079065c0d800, 0xd31f1d545442095d1e8fd7ba44c004b83423f40001c47e619ef0f60000280603a0385a8348753cea0d2b4934651e1abcbf3d2c78ea1681ccf85399a330c65e3e29d501150cb25747aa99ee8f601602c004b69072d40580b, 0x2d48c8348140907a81887508e79dc10f61309dcb796d22649c0000a0180e80e16a8f12fd119255067c119069242d5c241e963c7740a1ea3a85a1708310ea11cf380b8aa714b68f67045bc8980b0000280601c4ad24cdcc6a, 0x584d460031e67426c909251f84696e0951881a4dca565ceedda90c518324c371c6506204fc9f001649d828539985807ec5425d1f11f9158b24a1212f60160011d2ef25c0000e23d1fa4b87e800474c18970000740280601c, 0x42a88609128000030498464ad24c349d42d03f4cfb615d0468372e724e000230931fa67c358e3394d589e23776e454004bf242229bf0fd00024c1d01c01403023019036050241d42d067e3c4bf6ae504540a41b47a4eea23, 0x580b85828980a6e0a66108988a59584162500004983a0181180e0140912fdab8de6742063c31e0b2774629d42d067d418ba55ef6990a2376e2b47f98016113c9419b7f407c4c2772a03803a86843c2c0004b396f2d4ef9c9, 0x1fe8ddbf400136fb4f10310608e13987532c5b4239e753a3d8a011308e0000503a1261180e00c8f0d5e5f8481bcc782c9dd1e20519d0191023112b4933721a4059ea3a85a0cfbbb1fe8ddbf18513666cf12e747071819196, 0x8f0d5c0a4bf090c78bd01f4ac304f497155e2e9418693d4750b419f42ee9ded35f2de8754910943c1a03a8000140e84980c0391e1abcbf0903798f0593ba06434814674314622569265a91900b3d43f4408b03e03c4943bb, 0x6fc07cbc3fb5848086b0751609b9880684e6044e62cd0a7330b01590840ad54847000070231721c01a0340001260e80601c08c9586097155e2e941869090750b419f97ef69afa1d436a48b90e00d02c0000930740300e046, 0x74120ea16803206c058d16e6281ac35215002c0003a08c0640d8482d002c8a8476e6281ac00b0000280603a08c24c2401903649d2b4932d46e43480b0287a8ea1681fa67e3c4bf6ae11e1293c63ceedab17a2007a45d11a, 0x2f29586096a090698432c00f7254ac8c50000e849846696e52278d42d26d9ae8b00008c550b336a21d40003a12603227cc29803bc2444e17ac3d360194ac5e46087b10c16d652c01b811c00046074b0a6680b5c006400046, 0x998580ac82b01e15a029090012a82accc2c05641580f0a9014848009421502a00007424ce52af3e0438a0bc51141d5f993c1ec0001d09389f30a600ef091139ab81959416c930c52e047cbf2021f8fc98d9a01c00001d00c, 0xa7330b015905603c2b4050ac001188a8012e62634c0184475b40c61a4c6c898004633186ac502123186931b21200118c501ab2e88fc4e6ae3bc54009731096633686bb13cbf3c9240c6d628bf59a424848002124fa35053, 0x23e3bc54100012e624505462ada05d17e7e6fd59c0540008c45a1f24b63bdabade23f13854100012e626348a4a6318693f3174cbc8734e89e5f9ac374636b1444ae20ac4fa55055998580ac82b01e152028540011a9712c5, 0x89cd5d6205337247c580092fcd11f90540ac00258cb516e150000b44622a08039898d2292d8097f7302614197172e86ac502b43186931b012001188b415040004c8a3e496c77b575bc4248985498533da732799a02400231, 0x45a22591c3d18c0001d0932c13302832d1de122273577282b044b2359a044092b70240002303a126d5e6144f08e3d8b04cc33414196c4e1df0942c8ce1521d444b5d0ac6dd41c630220495b8c60000300503a12713c77848, 0x185826619a0a0cb42b84789f3087784889cd5dca0a90ea2b0580896bac8cdca560ac38c08853182f4d5b812506795ce3d1568875d2bce2720480003a014070499609986682832d0ae3bc2444e8b30b1239240a631809218, 0x112f15f69000243196005618c0000500c07416480256926304bc96a4653007781138ca20b68c603216c628c60000300e15918c6a5210d210d15463000168c08690001260e9abc4f1521d5e28e018c048090001261180503a, 0x40434dc02fd2184800003a12603005328012b88dc8532480001d093334cb47784889c8b444b230acca09000007424e27cc21de12227357394abe638f63e0400863231aa0004983a92856627cc01de122273577282a43a8b0, 0x928564238c684a4806a8e03343180000a019250ac85008ed5c77c251aa380900570540b59404f24efa0172ba858f44842466b3158d81b153848000093039139abc1179c8209380007424e128ef09130a602ca89c4802b124, 0x91139a22d501a4c00022f7b24b80000a0180e84999a65ad5d878ba1c86e4298d389f3092d9002401acf810c25070c8d06a2400001d093282439e988a0eafcc9e1280000e849a5b2d2320778486ae7a06332817eb3490000, 0x74030050ef09113989ad46861887ac591ea0004980c03802a66169190261cc9087ae700d526860a38831c56266001358630c60001d0932d232090c4f980121898810bec142f8000180702f8315aad4c4085f00024c1d0ef, 0x3941addb93c1c6484698ba149336614c01de122273572c011e660e41a21a4dca324ac5a8bc8c19263e03500e334480299ba386cb4281af5304b85fc5505a7c5bc1300be4ccc28c75a8d0c7a816052a394428c30e17c00093, 0x14031878ba985139ab86a1c870c688694ac5e4860c19267c0dd06b0be5664a00f05733154b62228144291885486ee3ccaa47b1f22b23c4830c5d09bc326a94882247af048a219650c17c0003a01424c2301c0185a46444f, 0x114320b485f1c62748d06a7289589e4937e65c08030f6467c08605f00024cb4a032fed8435000074486614c01de1202f8195943e02d9260be0001d0931a62ea610ef0911398785f394b70f80d521896d9185f0000e84981c, 0xbe37212a0d17429266c4f985301ab8ef6ba38c8d0d47a6eed2b30f1ff24cb80e40000e84984617533627cc29803bc2444e6ae17de2b5d1c6275e9b0f4d8065650c50b617c0000c07424c698ba14930a600ef091139ab921, 0x140312b0c13105e4348d12d2321ab8ef6c2479accc39548f63e4564784b520c314d2f58de8f50000e835a833e0f4c870e40000e849c4f9803bc2444e17417e128dc1c81d56e17c61e9b00cac018a16c2f8000741184980c, 0x2d2b8829ccc2c05641580f552148288c16c46211185961e354bc8691a2430870e3091139c02831ea6e9521bb8f32a91ec7c8ac8f1208618b30c4de2a54d244097a047aec60b89aa1226d5c832a5c22c414a7b1220004981c, 0x393002f8ef242c544e8c86af3088d06a4ad24cb80c189e5a5a893c2f25a9191b9446504452e20a7330b015901e0ac4890080eaca2aa5e10c24400093074070050460193002f8ef242c544e8c86af3088d06a4ad24cb81b9, 0x1232547a959700581944cc65a668350001261180500c98017c7792162a27464357984468352569265c0bc96a3721a468c4f2d2d4416c950885654c160375331b099a23c141aca189870b25523c8f83d40000a1260302303a, 0xe849c942b211c3544f6ae3199406b5062a5e98d50000e849cc29803bc2444e6ae0642d92618a5c08f8fc404d104880008c0e84980c0bf13e614c089cd5c779211905a58aa2313a46835059218d452b16a9265c1878d5, 0x5523d40009307513e614c01de121ab8195802442d90018a3d8580e084a3540003a0d530a600ef090d5e4a15908e3906332d334b00488d518c0004983a92856423c4f985301ab8ef2003d86ab2d3340647005b84a314580d5, 0x84a164670a9160bf444b5d228345192562d45e49299b2003064a9885885ee2a9202daa50b73d08565212323b0c2a062cc318f311d238712ee960339b5266428761230c20005a2ff2660005a395240000744632280000782b, 0x728225a5c4f9801a4243106b2db1c69fa356a606700003802a4a4598590c523864469159e839b2ee520daa09502428761230e2000230930740280601c18d330b01591aa3d42905105603db13579841a87205f89e3bc2444e, 0x74031a5c4f728648b49b678a2ec244c02d4580ac8e71c8fb4804955803d4290510c203c2fa56182d88c402b6ba66c71c552f28c8348d15fa4807fc070e29192123c8570e23e23493e3388f1225e03380003a1260300501c, 0x2b0354000e12f04946700003824c1d00a08c031a59602b33002416a92ab0015b942d26d9ae99b1c6f14c944f1762b22aa561828c86885f1ce03c720617a6fb4800ce28301c7f84c74a4a4a19712b68102600001407023093, 0x620d65b642782c25d580993029cca83a503e630c7a208b23b00000c074070348591aaa0d2b4931d8e960e9722989cd9a8d61d80000e00c4ac30434a1b43aaa1442b43e85c9b601f0523b00003a038a0c94ba783c87954288, 0x2daa3d399482dc359ad31b6883a87da8d1d8000498460740700600a6973002416a92ab0015b942d26d9ae99b177252663622f61306704255209c142991c23fc71bc511313c562564641a468859282eed418d51d8db88f10f, 0x242809f6b5d088469602c40a648c000b470a4500000a01824c2301c074e50b49b66ba66c71bc5324225a5c4f9802ed2b4932d48c8348d10912524accc580d881597b8aa130670e1084a655482804e3b11590063cfb54189e, 0x182565dd96099848c9b0190541049bccb04a1395a2b93aa7e6000250009ac128250012c83f27004a0995b8250000a820aa726e000062561823141b8212664d800022070ab499800074118499f020a120559141c24009d8f7, 0x980121418e4228c3cbd2c0122244000466973005d8ca1f2d74cd8254560940003a1262eda5cc01943e5e2c4f2003dc12bed1c80940003a08c24c0500c69713c7b90017afb54186b1773006535d3364686a0e1372958760ff, 0x3e358340680003398f17a2460001d046126d2e278bb04a17d7e92512239cf82af76e6d9ae91a1a8184760122b21840009369713c8d0d40c23b0239590c20001d09389d13e6004817a9b02396a2b239c7380007417d7e925, 0x74a4a4b890f0922e1140100009a8250495921240003a018070b04cc04d32c5d8e1090fa1588684e63598d91e620db04c8680000e80e00c0b22ec560480d0c41b61f42a025e0f3a54502b4ec0680000e8060e109047814b1b, 0x1a8e50760d10d26e52b089324565918121c23fddd810032b006285b0200004983a018072600bb0b21209196099924c60c4f1580a82984126eb126581042c760b8a386540400003a0181185d2830b22ec560480201a15ca1d, 0x38238fa0370426e15684903cb14250004d4168248003d28c0094bf15ece5070156fc6000a800074dcc241d42d00480d8a06a406c0003a21c3340900008c0e80500c1262ec56048697302278610b2438a0b5d78a38ccd91a, 0x58010c0a800038168222a851054030800074121602c503aab41c17d34c1680003a126dce3c35797e120f4b1e84a77518012016050ea16833e2906d321446f22000fc2fc2bd9c84a14c0dc109b8092b00d3022070ab425000, 0x3a91e1ab9e203c0880fa1658a6984c1c65d210c0003a090b01749c60360001d0930191e1abcbf0907a58f4253ba8c00900b028750b419f6e606c57815672838b08da094d840fa2b2fd0016e1f37da1841117d042699531b8, 0x28ce8eea303a85a0cf8a41b40dd90b518000848d2dc7da4ccd32c00361248f33b1882bc2181b0000e806012016958608370c124c688483a91e25f8430b41842d9c60da698218000740312b0c102402c108609261a40a048, 0x102658191505caa59c11080940001d4786af2fc241e963d0940a33a3ba8c04d8af0c2000090fd8f12fdabb214460847faa67764fc25000126fda0044f0860001d093018048058154ac304304931a31e1abcbf0907a58f425, 0x162180000b46001a00000a07424c0e00c6ae050f49dd8f12fc2431e84a10c0900b3a80546285b8aa5a00d9154ac304304932d48c8348d16747a87e84a1752f8638c91e23fd1bbed6fc66c309e24f49cc7d81d1ccb1571aa8, 0x2a0000503a03803049b570287a4eec7897e1218f425086ce8250973a80480581518a16d604552d006c8aa561821824996a4641a4f519f1fe8ddbf22330ad44308ba1925396e1e23e0e09f6a732da3984f2a80840c931868, 0x35cc6c2512a0c000117b4f0940001d048032b002d81b0000e8240bb020d5e5f8151bc1658f0100001181d00c02402c0a0482d03f63c4bf6ae7a4eeb1e6750940aa5618206c8a84309425c303bb6ac2e8cdb2103e084a7272, 0x99a7789291455ea0d010cd14a6d8244117b46b82512a6369b86b3104e63d03080008c24c0500c0740709dc39154040dc90e19b334ef0a503614cdb0a8278da08d2e205a95a4986924a45157a834041209201143c9cded0d6, 0xa71564a2569263063523224a4521c8101504f0db36876846820ae250ea9cd49c605a348af98780e18030a1e43aaa14c2ba33a6b94ca67780d641810a6160c00000c0741184981c2770e4550101504f1b411a4ad24c3490e, 0x1542961c81084a120180c618a2fc0c853334b3596b280c00001d00a01824cdcc4e99a4389d9de404334550a58720421284803614c0703018c6685fb2d646b35940300000e805046126070061b921c334554cd2767785281b, 0x13a80c9d3610da0002303a6ae3bcba93c150da1a70e3337334873b43bc4843400045eda43080007424c9d90e99a7789291455ea0e1c8aa0210966122b89c318300bf7001800000a0180e84990e277309159b999a779010cd, 0x700fb5980970000e849846038028060681563bc2435725e5826613c150da1a709d337334871b63bc808368694ac5e460c93624c652105c8b21040724754f1591283c1c4a15883592549b84b800074121600190b817000093, 0x4ad24c609793721a468ccd21c4ecef20219a2a852c390202a09e1b60913324a1590c0da1fd91a0603144301948497829c59862b8923a3f05b15a3e0614761dc9531b5ea3604b83000024e273571de1a05e8976960fd2db0a, 0x13715a15a4747b1662a4794844883b4385e08d030800018119208e26d426c0003a08c24c0e13b8722a8080a8278da08d20221c334529b6090c41ac9ae4dc128950610000e8241606c4565604950c00001d09303802806046, 0x99a4ecef0a58720405413c4645a8181600c0564bdc550361866102b45701c078300000e80e00a018438668aa99a4ecef0a52d40c03017b037154b015992a958609889265e5190691a30e4080a8278fec07c0707c0f43091e, 0x90e65e741135af50878b84dcc404c0294e41d8000930740700617a55e438669b68727895b4c45688e13d21d6862e1e718a7b818400093038030bd44e688c6c069e21f6b39442b42de874da80d0000e80600a038438668aa, 0x87233448c4e4040409e42509034434a562d40c060c9392a5e8cd9827003d45f8510a40346b0618241d90e8ad408c419509801a0001d0930184ec5543998443866cc01942440842589d3357e9251ce7c157b8017e305011b6, 0x650cb4cd1db0364980680007424e614cd21cbf492cc019439cf82af89c80a2793b8722a8080cd0900347e17e23efc9a21a0012c6d9411a0a23d4ed81b24c0340003a1260324a4cc985334872fd24b300650e73e0abc9d8aa, 0x980c78739171c80c00003a08c24c9dc3936c2a80813c150035b40610d066c8d0300da0340003a08c2a09e3687f666c3080007424c9dc391540421290e19b334244c0984bf46520289c034ac9609983188d0bf6465e818009, 0x8629886c8450008bde30760000e80e00c872320b04cc92803829841588a9ce304444a0f14c2be50411586c2c8aa908430450000e849c4e0905a06443978a7ca278e77da3903400008c0e849c390905a06420d3e450667b4e, 0x688114000930741180501c01832024168872d741844e78a7c83434e1b4fb5419b71c829111a0223438d069b9464958b517926c3064981908a5664a04201f33154a896c40f81e97b311155f0a820ec6a0a442b6cacb12312f, 0xce2bc0003a018028dc8d19841224a00e0a6104acaee50e4784d8888a82963e0ad000d90ff0a50012e0b289b0002d16909100024c9ac4e41a7c88fc0f7241a00004607424e27030872120b41f20d0d38522234041148f8fc, 0x1c6f4c8d0ad998d885797b8aa2b40009308c0e80500c0d01a52b4930dc7186096a4643461c8c80905a1ae8e33e4835e2c4e26ae0141bd39840c08d1606c4564c404201e279f0aa92cca081f03d8f81283b25d2546a177447, 0xdc2b57d853998581b11592f66202100f8aa19c4f3e15522694103e07a59c3b4aa3511f223a5d08a000498460740300e0450d01a52b493872120b44c269c2901820d89c7c89ab23404321aebc5700a0cdb9361221b8e3019, 0x1184983a190120b44396ba38de29f289c116600ab69cf4c6d2837da1140004607424c0500c039138180c80905a21cb5d1c6f15069f208b3089ab4e700c8c522834046dde98681a21a4dca324ac5a89b0c1926064489c6, 0x90a52a06c912c6e9d0fc1b764690d2bd313c0021fcb590d2c65a48596f2ce4189092cef0031ee00652c4a1641b6528988b743488a0d3b412c534ca1a41164f5929cd1e462d923591e01d800046074035abb4e150115a5868, 0x90b2de4348387f2d25a94b1b6528989ef004449a700549058d10ba70040025bcb590a6950e1ac79c014004b487f216434b596f20cf78db2944c44f3b5004014d29ac3dd06de710d20eda1ac91b0040024348f87f2d25acb7, 0x20e52c4a0db2944c5acb4c1e0535c0b2239a010004b490d2c642c3f96f2ce5ac83296250a5131004010038082c67b9d3a1f16a42dda1943486d1f49c26463c002bce6be41c0100090d2de58c8596852c4a082268cd002800, 0xaed1c193d0080021fc8696b2de59cb190b2d001496778018f7003296250a513115c0109a18b64472002bb41164f59280400121a1fcb196b20e42cb41b6528988b621ac95a693d00a00242c3f9632d65bc8390d2d2598ae, 0x332509c3bea38801c004b790b0fe59c0d764625c0be7388014004b487f21a5bc8596b20c010db2944c64b3bc00c7b8021a469aed0868040010fe434b196f2ce42cb4005259de0063dc00ca594a262011e708226862dbf9c8, 0xaf9c5b9c464800c0043f90d20e5acb396f2c642cb42c836ca5131121259de00300c7b83b00220c851da19434822c9e87f678d644113464a0080048596921a1f94a2620080232900e008004b790d2165a43f966014f7bb5, 0x96f0fe5a48596721a5ac832944c46d8022ea69001a147685544fa0620c6247d1953c2011242018c4db8858040010fe59cb190d2d0e21cd7ec258a6b2500800241c869692165bcb59630fe5993129436c01175264200c4964, 0x87f2c65a4b390600c8313129436c01175264200c49640080146000749030d880dd1e4c880200090721a5a43f9632de4293129436c011752645900200511869001bbc8c5258741a500e00259cb790b2c4c4880648014004b1, 0x4d610180200024c008ce2f466c450b20044f0888030000e85195a6420080043f91f2de434b49672d641c859624c4a50db0045d4c488026400c830049220040332934aed4fc3641ba3c883b227662080080090d2165acb7, 0x156f9de9a830100001d0680902eda58de00801c0009308c0e83400d15044c0134e2011e0020060000e8244bf02ac782c8040000e82300320a4f0540026d0feccd8020000e8498461504f001a0f2742f66144f2fcee8b49b6, 0xfe00023044352245649c69261940f0355501100009308c0e80684800c01cb434e1480c06435d336469018da6dc2818da023bc1a0f90e30100656001b0925f41b821370124000490b65f424800074f9de9a830ec0001d4c0, 0x168e184a0002c1310f59595541081383e5522300001c72010cfd15075e22c0000c038304ea9d648af8cfc98e780208000930740300e0c11eeaa1440803aae4021950100001542b448a5784000003c0d55401e0001b80f157, 0x8d4bf1499e71160000608c211330208739962520a2a729e208004a878620000093074070060f778ae9d4187603c19460c93100209c80431167e417aba48a074102fe95a160332ec210232660410e732c4a41454e53c0f000, 0x92622e66160988565580420e80fa138740000300509867524d8f082117330b03629885644a0420e809e13a935700f8a889a7f11660aa914722cc4b33d1040025c21312c0025b1023389a44a0001264d64a0410aaa449f09a, 0x40754372fe674e4021cad3f20bc2c0800ccbb04c0820e822e6649408215c398552b23cc9f1e509c94158a8b12cf881b15328d0b1f323603a0005a3ab12c0000e00a2c1310f5894560a29589522c515932a4713916445800, 0x554108378283201c944c5613473d4601d000570230930740700600d0900180396869c3686435d23480db70a0060290f90681c61d907a0d78a0218f13586ae9d9231b404124222c503b25e4c99b274558ef01e1eea0c60c93, 0xe5a1a70da190d748d2036dc280180a43e41a07187641e835e280863c4d61aba7648c6d01049088b154195633725e4c87f0ca3064981d48a7e41a3f66c8f00100135fd2b42c0665f226038286998581b14163d6564c429a, 0x900180396869c3686435d23480db70a0060290f90681c61d907a0d78a0218f13586ae9d9231b4041116281d06a19460956336cfd228ed3f25787f3f66c8f014301391c26041acc026000ae0461260e80e00c01403424006, 0x3a000230930740300e00d0900180396869c3686435d23480db70a0060290f90681c61d907a0d78a0218f13586ae9d9231b404124222c53367787b81d06a194608133aace9c80433f45404cb37026000230930740302480d, 0x69c01e3c0040c24000980008c0e84986801a120030073e483464168060d39aebc51483687199b23480c040766dcc79078a086a4d58dba7648808ef049088b140989103a5f41101e0681680300014c2380f00034c0dc10933, 0x1ae2689002804e9f41a00007403141a561823450e92983ae94878226dc0bc0014c12acd4110000740302433a6200a410800018958608c506e4fc0f0385740800026b0960780003a1487784893603a0002303a0d0034a0830]
private def sub_c_0_3 : List Nat := [0x1ac304bc96a1a23fc7bcc2998581b11592f66224a8428aab101a4aa8f88f01b42c8620611a0d87f098a0b03e48aaa53b0274fc0600000c2f23451e25d8590c623a3406c0000500c2d5330b015992a1a52b4931ac8ca3c967, 0x63c4d5013231ee6dc102830ec469e28da9265a9191b90d23455d21e253075d2840044db89504a504c364a04292b3300c42759a581b14c41ca0f80b8947f0ea0f023902e0013501702e0001d09303803034a569264d501335, 0x1ad3854007190d742403f3e41a07180863c4d40319b03a809918f736e3fc8d3c51b49592282105e05cfd3f66c80a40b80001424c2303a0380303400d02ad38540073e4321ae8e301066c0325603a3fd228211011542403f, 0x1260e80e00c08c0180681569c1a0540073e4321ae8e30101201fb1e26a66c0ea026463dcdb8205063fc8d3c51b4958608691a205cfcbf66c8f020e91e0528790eb6e63682143035130ba19a08102e0004983a08c07006015, 0x1b401c1f9f2190d75e28e33364680407663c4d40ea026463dcdb82002e5ec4306048497a6645992810429a4747e5662b47c8a81dc113106c80bcfcaa65727951283c56332d4389a136c040b8000181191d91e1c4bd411000, 0x7250e42416869c36a00a56926304dc8691a2321ae83078ae01419b76462248d11e254d90fc94c3e8e40251d555a758c70162f6b91b10539980580004607424c0e00a0180192b0c13731a8bc96a0d23443400d090055a70a8, 0x380303400d026055a70a800e7c86435d1c60202431000c958609f90d324c0b86e38c0fd8f13523466cbc9b91a3250299595dcbb05292a02c0c43147c1f70c495a4503a0cc0e80045edac0e8000141184983a018070f920d, 0x3a0000500c1260e80e04609004c0a80d69c2a01f8073e41a06435d1c60218f13578a3ddc028300c4d834a5692605c370762343685216a464c400eccc2c0d88ac97b085154fd3e15041289536e5922540e8001261181d00a, 0x404075fb3643aa4799fb6e592ba0468a11006e0190f355a7580e8001260e8060460381a00681302ad38540073e4321ae8e30100189b0694ad24c0b86e234368520c12f2344241f903a479b72c93e82559d02155a6e0eb0f3, 0x2cd1e62ca89476908140278570e06aa340409f53a8d6306c6d4990f02e0006b8d95b20800003a1260302301c00c1a52b49302605c3704802a035a70a807e01cf9068190d747180863c4d48d19b1b4290609791a23dc9b323, 0x363140300008c0e84981c0140302401302a035a70a807e01cf9068190d747180863c4d43b11a336f146d0a400c95a498c12f26e4348d102e7183701d36e77941a027dab3429ccc030581b11592f66202106706d1f25523f, 0x2730a600482f0d04128100b24018f0170001181d00698530006848032b000d92618a7183d1211fe021ae95a02a04c0009389e4686a00800130a6006a1f201c0003a08c03434006026055a70a800e7c86435d1c60200b819, 0x984120043571bc0100400008c24c0980600e0340bb5d08a468040180993300400008c04c03007980034be9a6016d740416a2f61826601708a060098001261181d3576ba4686334b69c2a00c00008c0e80680600ed74cd8e3, 0x5100a5ac98f3191655123c28e6ac75a930280002303a1260300e00d0104f003007150d5871bbb23466e614c0090d5ccf81402a02cb40042f007c0993f0da5c46281e2e4a48058000180e84997d18216d2b0090260001d006, 0x54701c9c0278409cd5809902e000230930740700600a00d3000dc5501a01c0413c150d58cdcc20910958f100456430012323721a4689f21c280871978016eed57a83234ca9d2a1e650b3429ccc2c05642102b80ea6413ab4, 0x8d45e51900d00e4f0543563368acf90e140438cbc00b776abc8d0142e25c90b29205287988359318a580bccc92814e1e9372b2b121601d996fa016ab10280013b1e56249a44381d00024c0e29689e582624162b210815a93, 0x23c050000461260e80500c01001a600489850958f1000046e4068072782a1ab19b1c2808719782352502982a0824dcacac457332c133e805aac40b8001261180503a038030034c0037154040489850958f100004958609b9, 0x31e0500009308c0281d01c01801a6001b8aa020244c284ac78800024ad24c60a320d2344068072782a1ab19b456385010e32f0eec8d01403e5c4b9216524879f8017998582621590840ae03c2704f05939ab01ac2658db10, 0xe0209e0a86ac66e614c00910958f100004959158c121838dddaaf5060510eba52e2858b901b8ab24cdcc6a4641a4689f21c2808bc00b23513cb008c2b29cc2102b1ad01d4cb1b23c4a887b106b285c42192500265f7c20, 0x21e0740000a03824c060694ad24c6b2022f715460988999250aca3237234420053082b10d49c661a3484d2879960993f0178f92aa3c8d74c2990961ed5cc23c0e8000185e468a3c1b10c40b8000140e82300c12607006806, 0x26c244e306e5dc4780b0886c8bb07d8a53f2188319b867f1f21645647231065a5d5b00580001c0140301d093998104dc85326a468cd97b8ab2512b4934641a4688f73246dcef2025886a4e30d2134a1e658d503a7618da91, 0x61aa61410160001181d0c80905a21cb5d33638cf90162f13084807602c0002303a1260700500c190120b44396ba468cdbc5060834f917b999250aca56926304bc9b90d234455b1e9844d5a70a81483680d85303ac8d011de, 0x87ab108642c058ca1230624848f10f438681121d28d949a5c56d2281980740000a0180702303a126120bdc559992512b4932d48c8dc8c82d10e41835d1c64680b0452782a1ddb4e1753017e81b40414ccd2c465a6a4e302d, 0x8d2c12cc00b2c78020001261181d4cc02c060244252782a1ab0e3336469dd81d69cfee5fc78200c780e8000140e84981c018abc5d28384a1212b0c13105ee664942b25e4dc8d19813080db1e246384299372008081322b, 0x1a20340393c150d58cd8e14044680d8149980121ec2c48c8f22b47c47b24a3c8040001181d0160083f40806a696d38540040000e8230fd0202a1a74c09843e4080001fa2eda58f99800400003a02c1226601803a2ec08100, 0x23e425a2328020000230930740280600d00c01c0413c150d588d19b84b30a600481c2c79011000046e52b16a2f2304020c52f62180c8604853321643d008000230930740300501c01001a600489850958f1000045e4dc869, 0x6ac38ddd8ba23530024018060bf501014032315018fc6360500004607424c0600a01a0209e00600e2a1ab0e37762e802018060bf5014942b25f48d0480ae6684332d484042161b90a6b101682e09e0500003a127139010fc, 0x104f003007150d5871bbb174a0e12848029330b015902cd887a97b0a20417e917650024080000741184992601a018038082782a1ab11a98530024019580314e32030f48087e31b02c0002303a12601006808278018038a8, 0x80200380d05a6a64a9c62b2c34b04cc0306694132d5300500004607424c034c002006c0244e01a0209e007150d5871bbb55f096278482fc80c8fbf26b0151c8b2400a0240c328998580ac8f50a20140004607424c0200d, 0x9072d4142b736a91231488b29d0d98927a4c450e8ea408060000460140301d093028014dc8069800400d80401a0209e007150d5871bbb174468240180a60c1622fd4040580001c01403002a569265a9190069800400dc55, 0x16d5871bbb507096610488b30b21887148e1911a2748ac248d9b115c23880a00008c0701d00a01805a661602b2010034c002006c7a8520a203402a320104f0540078aa0ade500f6c49586096a1ce02dab0e3776a0e12cc2, 0x2b203c02a328aa0ae039007008b5e50691a202c8d01448c8f22b47c47b1e4dfb6123d30dac8140001181d01c0140300c016998580ac80400d3000801b1ea148068054640209e0a800f15415bca01e95860b62310050bc8e7, 0x563d5e50510a40600a0a27a07040ec7c4790b218a340080025c4a14d52ca16a3a34e9b43ea704de1791607937cc240e80008c0e84981c0180280c00489c0221280d278018038a86ac38dddaaf50666e6001003605a66160, 0x6f61e003000074414ff806506ec9f3cbf2f433803000074416363ea2820180048387e460028000180280e03a08c034034c000e0209e0a86ac38ddda83016010738108aa06c028d10d28c92b16a2f23040b4cc2c0d88ac988, 0x75300828ef0d8f0941aaf115211fd80d00024c1d004010014828ef00cd449dc4f1b4ec9daa830160004999f01002000093074414779ff2d26d9e28e490801a6342527881491cc00100001d1053fe01a600e919c164bd31e, 0x10ff8ef20a014f942641a320b437b1c80100003a1261180200520a3bcff8080172fc7e81219c66c06b5146e369ab005000414779ff98d0949180d0000e8021051de7fc05cc684a4f0541239800349d8aa40a02c00093, 0x2ea2f5c019276e8dc6d36803a0012d8dc030c785581b0003712db0a6f60600003a0201180a0081910e5ae816000048021d40280000803a0900480000b00a034b98100000112d80d0000118500b0000104e8080000106e005, 0x7424c232021a6c54100001260480681f07402c0f0050080400b0142ea076278077da45d578f103a0000f09389c07c000160080400d81e0000e82304813a06e6101d2782a1b401b0000e8498460907504eb0a4b637261135, 0x8c0580a0080200280900c00a02c0e93c150da010a56182620bccc00bec54928076ba241ea20435af39ae10a1311659524648448a15c384d29891a145166e70128000200202301e02407c06cc00bec541011f1f8d1010800, 0x9ac118230012c9350244e01f93682307213555023000078028930140e80800808c0300581203e0340e93c150da010a564643444800722f3002fb1524a7c15782055cf2e621ce515049a214802e9d23e0b904c0000f03a, 0x2930b218b9b46808c001b579c4e41200003e24c0681e00a02c0b00c0740200a0460200749e0a86d001dae8214ac3044811798017d8a9253e0875e71ad55f04413416046aa8cf2ab5165741180082c08d5527233c29d55823, 0x4c409a0b2aa988641394568565391ea348431522424d01e0000500c1260340f01c0740400404602c0500580503a4f0543680425ec03b5d12045e6005f62a494f8256182581194556f00950ebce35ca90c417925c08d32824, 0x200e80901e0101180281602802c0681f0140300e01d1204f0543689800b5650214ac304bca320d201c8b85f62a494f82af6bb13e4a03d01e3d6660510a4581b117b8aa621bc02543ae65e741135c6b55202344e4405e438, 0x1a0780800808c0e80281c0140300901602802c079592c13300e8902782a1b44c005ab28cd050040084dc853260958609790d234403b5d36c17d8a8178f92a91fc798b28ee492420c50c215c3860ab511a0877a205c00093, 0x404438f2bbb87a2e80cb400f60080003a1260040190517a4e9078480040606e25b614274ea31e7b8ee2611692acd3400800074120008bb1600546f05963c0600003a1272fe600ab0343088e801030c6c8c91369600400093, 0x98113c548756a267c44b5d1c666c70a2b42c3fc2c9413cac79dd8ba6809083dc5903291c29c5659a38808b1000633c0180045ed08018001260e8240c12c0985320ea25f3321293c150186604c2624c78bd0e145685890925, 0x906087c1210040001d0013fe414034c684a4f05412397f30102bfb1140040000a0180e8009794ac6e4b02614c83a82401b0042ec01b4b97e0546f05963c0040009308c0e80500c03806c560bb0900052b0c12f26e4b04cc, 0x57ca541d9464fe044000b4462660030001260e82301c0140312b0c12f21a46893c1b896d8538045a4304e84825e48492a021467c10231943a90a08bda8b30b10424747e8d816c568f88a071077628b54620030000e84e8dc, 0x340551aab910060001d0930180280e44f6151392dbed278371c010c13a11e614c01de121ab9609986e52b0c19260081500e0a6a9d96850006018c28d318eca9a1b130523895628c8acfa06f97402200c0026b0220440029b, 0x740280604612611e614c01de120b04cc372958bca04624c642705c05403a1eaa7112cb50c0060000e84989708f3087784889c3712d803394abe639f064643001800126c292d8dc12e11e27c4e6aee011680323e5fa09054, 0x8c0308635798513c238f69803bc2444e2c133094283174e0003394160224689b94ac5e460a04624c650ea360b84a51405321e2e0adac700c0001d093174a0c23cc29803bcb04cc00c02416328606cb4cd01927e04c03000, 0x4fa2f881a890120008090451c0240004607424dabcc289e11c7b4c01de12227160998438860060d638c92b806bac543a8d3012065650f80b6498030000180281d0939803bc24057334c4996c3d6506e4048090000e84980a, 0xe806160998140243120ba04460a561600b41704f0220001d046018121142426333345d0c76bc7c1d13106544e435bce606420088000740280601c090564b02614c83a8f692f48f158713106b221467a674e23b804a7c, 0x12f3026144f08e00c034250b22a43a8b06ba958bc8e336e305020ba27ec640ca4201c66a2c80900200005093074564b02644c27b400b5712f30a278471d400c7b4c01de4be660061c015c0719a0131640885640434d7e806, 0x2782a1b40210d295a49cc00bec546b4cc334304b52321a25ecc44551aede23c80322d2a91ea570aa9c5bbc7c8ac4bc0312d482bd4048004d61f00300085a470018001260e82300c014564b04cc4c2990979ed1d400477b57, 0x628340018000240140681f1260780e00a0740400600808c4f054368042958608698f28f62b2419551f0ac96099815649a573346e429c6a1a33001032317e4bc96af55e8698031166ee0180001e0740400201c01002806046, 0x2b2580688090069764947c0020000f01402c0e80401200a0340f893038030050460080409e0a86d13001032317e01dae93b002564b04cc042958609792d41a46885f8f32a91e8558f91591e2418b20198ca710f600c11260, 0x1e7c4ac9609988942980e3344c19685002e00554a9957efa15daac43a795e741156ea2cc798e8b24b8120010000780601402c0e8230080200480280d03e24c9e0a86d13001032317e01dae93b00208434a5692617d8a8d6, 0x98024010a56926008008c100e45c2fb1524a7c1579609986699684f24efa10eaba0060004983a020020230050240780600d03e0700501602802c0e93c150da010a561825e4b51b912001c8bcc00bec54929f055e08016aca, 0x142300807424c080140080780b00b01a0300e93c150241b44c000e17c8bb1524a7c1578214ac3064980100400cacc941eb3302885224eaf50ec16574004000051260101d00808c0500801e02c02c0680c03a4f054368, 0xa0000300103cc3c0300000e0312b0070000181080700001808008006119b400600000c9e00300000c1d0a800c0000301600602c03bb70060000289366001c000051268b4030000060340280b03ee000280000224c5e803, 0x38019260040000600601002801028040010010000045580100001449935]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3
private def subTree_s : CTree := (.leaf 11 11 2047 63 1490 103 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
