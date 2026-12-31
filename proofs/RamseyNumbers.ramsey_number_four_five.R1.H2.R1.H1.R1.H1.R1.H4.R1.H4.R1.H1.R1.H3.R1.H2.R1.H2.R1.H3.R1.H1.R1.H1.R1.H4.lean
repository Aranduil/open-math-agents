import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1), (2,2), (2,3)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 846624) = true := by decide
private def sub_pt_0 : List Nat := [0x2b0630001b0630007a24b0007924b, 0x6906300039063000630630004b063, 0x4947101802b38b1801738b1800f38b, 0x4d6710004967100041671000396710, 0x5d8710004d871000498710005d6710, 0x49c710005da710004da7100049a710, 0x5de7100049e710005dc710004dc710, 0x56671000526710005a4710004e0710, 0x55481000494810005ea710005e8710, 0x5168100049681000396810005d4810, 0x5d8810005188100049881000556810, 0x49c810005da8100055a8100049a810, 0x4a08100049e810005dc8100051c810, 0x526810005a4810005e081000560810, 0x5aa810005e8810005a881000566810, 0x4d49100049491000354910005ea810, 0x4d69100049691000396910005d4910, 0x5d891000598910004d891000498910, 0x59a910004da9100049a9100041a910, 0x59c910004dc9100049c910005da910, 0x5a4910004e0910004a0910005dc910, 0x5e8910005a89100056691000526910, 0x4daa100049aa10005ea910005aa910, 0x4dea100049ea10005daa100055aa10, 0x5aaa1000566a10005a4a10005dea10, 0x51cb10004dcb100049cb10005eaa10, 0x5e0b10004e0b10005dcb100059cb10, 0x5a8b1000566b1000526b10005a4b10, 0x4dec10005eab10005aab10005e8b10, 0x4e0c10004a0c10005dec100059ec10, 0x526c10005a4c10005e0c10005a0c10, 0x5aac10005e8c10005a8c1000566c10, 0x5dcd10004dcd100049cd10005eac10, 0x566d1000526d10005a4d10004e0d10, 0x5ead10005aad10005e8d10005a8d10, 0x526e10005a4e10004dee100049ee10, 0x5aae10005e8e10005a8e1000566e10, 0x5a8f1000526f10005a4f10005eae10, 0x527010005a5010005eaf10005e8f10, 0x569310005eb010005e9010005a9010, 0x4d46180049461800454618005eb410, 0x496618004566180059461800554618, 0x5966180055661800516618004d6618, 0x518618004d86180049861800458618, 0x4da6180049a6180045a61800598618, 0x45c6180059a6180055a6180051a618, 0x59c6180051c618004dc6180049c618, 0x4606180051e6180049e6180045e618, 0x526618005e2618005a0618004a0618, 0x5aa618005a86180056861800566618, 0x496818004568180049481800454818, 0x4d8818004988180045881800596818, 0x4da8180049a8180045a81800598818, 0x59c8180049c8180045c8180059a818, 0x5e2818004e0818004608180049e818, 0x5a88180056681800526818005a4818, 0x5549180045491800354918005aa818, 0x458918003d89180051691800456918, 0x51a9180045a9180059891800518918, 0x51c9180045c9180059a9180055a918, 0x5e2918004609180045e9180059c918, 0x5a89180056691800526918005a4918, 0x4daa180049aa180045aa18005aa918, 0x4dea180049ea180045ea180055aa18, 0x45cb18005aaa1800566a18005a4a18, 0x59cb180051cb18004dcb180049cb18, 0x526b18005a4b18004e0b1800460b18, 0x45ec18005aab18005a8b1800566b18, 0x59ec180051ec18004dec180049ec18, 0x5a4c1800520c18004e0c1800460c18, 0x5aac18005a8c1800566c1800526c18, 0x51cd18004dcd180049cd180045cd18, 0x4e0d18004a0d1800460d180059cd18, 0x5a8d1800566d1800526d18005a4d18, 0x51ee18004dee180049ee18005aad18, 0x5a8e1800566e1800526e18005a4e18, 0x5a8f1800526f18005a4f18005aae18, 0x5a901800527018005a5018005aaf18, 0x354520005eb418005ab41800569318, 0x456520005545200049452000454520, 0x59652000556520004d652000496520, 0x518520004d85200049852000458520, 0x51a5200049a5200045a52000598520, 0x4dc5200049c5200045c5200059a520, 0x49e5200045e5200059c5200051c520, 0x5e2520004a0520004605200055e520, 0x5a85200056652000526520005a4520, 0x4d47200049472000354720005aa520, 0x4d67200049672000396720005d4720, 0x598720004d872000498720003d8720, 0x5da7200059a720004da720005d8720, 0x59e7200059c720004dc7200049c720, 0x526720005a4720004e0720005de720, 0x5aa720005e8720005a872000566720, 0x454920003d492000354920005ea720, 0x456920005949200055492000494920, 0x49892000458920003d892000596920, 0x49a9200045a9200059892000518920, 0x51c9200049c9200045c9200059a920, 0x4a0920004609200045e9200059c920, 0x526920005a4920005e2920005a0920, 0x45aa20005aa920005a892000566920, 0x59aa200055aa20004daa200049aa20, 0x5dea20004dea200049ea20005daa20, 0x5aaa2000566a20005a4a20005e2a20, 0x51cb20004dcb200045cb20005eaa20, 0x5e2b20005a0b2000460b200059cb20, 0x5a8b2000566b2000526b20005a4b20, 0x4dec200045ec20005aab20005e8b20, 0x4e0c2000460c20005dec200051ec20, 0x5a4c20005e2c20005a0c2000520c20, 0x5e8c20005a8c2000566c2000526c20, 0x49cd200045cd20005eac20005aac20, 0x520d2000460d200051cd20004dcd20, 0x5a8d2000566d2000526d20005e2d20, 0x45ee20005ead20005aad20005e8d20, 0x5e2e200051ee20004dee200049ee20, 0x5e8e20005a8e2000566e2000526e20, 0x526f20005e2f20005eae20005aae20, 0x527020005e3020005e8f20005a8f20, 0x5ab42000569320005e9020005a9020, 0x4d46280049462800454628005eb420, 0x458628004d66280049662800456628, 0x45a62800518628004d862800498628, 0x49c6280045c628004da6280049a628, 0x4606280049e6280045e628004dc628, 0x526628005a4628005e2628004e0628, 0x454828005aa628005a862800566628, 0x516828004568280055482800494828, 0x518828004988280045882800556828, 0x55a8280051a8280049a8280045a828, 0x55c8280051c8280049c8280045c828, 0x4608280051e8280049e8280045e828, 0x526828005a4828005e2828004a0828, 0x45aa28005aa828005a882800566828, 0x49ea280055aa28004daa280049aa28, 0x566a28005a4a280055ea28004dea28, 0x51cb28004dcb280049cb280045cb28, 0x5a4b2800560b28004e0b2800460b28, 0x5aab28005a8b2800566b2800526b28, 0x460c280051ec280049ec280045ec28, 0x5a4c2800520c28004e0c28004a0c28, 0x5aac28005a8c2800566c2800526c28, 0x51cd28004dcd280049cd280045cd28, 0x566d2800526d28005a4d28004a0d28, 0x5a4e280049ee28005aad28005a8d28, 0x5aae28005a8e2800566e2800526e28, 0x5a8f2800566f2800526f28005a4f28, 0x569328005a902800527028005a5028, 0x594730004d473000494730005ab428, 0x4d67300049673000396730005d4730, 0x418730005d67300059673000556730, 0x59873000518730004d873000498730, 0x51a730004da7300049a730005d8730, 0x49c730005da7300059a7300055a730, 0x5dc7300059c7300051c730004dc730, 0x4e0730004a0730005de7300049e730, 0x526730005a4730005e0730005a0730, 0x5aa730005e8730005a873000566730, 0x4daa300049aa300045aa30005ea730, 0x49ea30005daa300059aa300055aa30, 0x5aaa3000566a30005e2a30005dea30, 0x51cb300049cb300045cb30005eaa30, 0x5e2b30004e0b3000460b300055cb30, 0x5eab30005e8b3000566b3000526b30, 0x51ec30004dec300049ec300045ec30, 0x4e0c30004a0c3000460c30005dec30, 0x526c30005e2c30005a0c3000520c30, 0x5eac30005e8c30005a8c3000566c30, 0x51cd30004dcd300049cd300045cd30, 0x4a0d3000460d30005dcd300059cd30, 0x5e8d3000566d3000526d30005e2d30, 0x526e30005e2e300059ee30005ead30, 0x526f30005e2f30005eae30005e8e30, 0x527030005e3030005eaf30005e8f30, 0x5eb430005ab43000569330005e9030, 0x49ea38005daa38004daa380049aa38, 0x5aaa38005a4a38005dea38004dea38, 0x55cb38004dcb380049cb38005eaa38, 0x5a0b38004e0b38005dcb380059cb38, 0x5e8b38005a8b3800566b38005a4b38, 0x4dec380049ec38005eab38005aab38, 0x4e0c38004a0c38005dec380059ec38, 0x5a8c38005a4c38005e0c38005a0c38, 0x49cd38005eac38005aac38005e8c38, 0x5dcd380059cd380051cd38004dcd38, 0x566d38005a4d38004e0d38004a0d38, 0x5ead38005aad38005e8d38005a8d38, 0x5a8e38005a4e38004dee380049ee38, 0x5a4f38005eae38005aae38005e8e38, 0x5a9038005a5038005e8f38005a8f38, 0x45aa40005eb43800569338005eb038, 0x5daa400055aa40004daa400049aa40, 0x5e2a40005dea40004dea400049ea40, 0x5eaa40005aaa4000566a40005a4a40, 0x55cb400051cb400049cb400045cb40, 0x526b40005a4b40005e2b4000460b40, 0x5aab40005e8b40005a8b4000566b40, 0x59ec400051ec400049ec400045ec40, 0x520c40004e0c40004a0c4000460c40, 0x526c40005a4c40005e2c40005a0c40, 0x5aac40005e8c40005a8c4000566c40, 0x4dcd400049cd400045cd40005eac40, 0x4e0d40004a0d4000460d400051cd40, 0x566d4000526d40005a4d40005e2d40, 0x5ead40005aad40005e8d40005a8d40, 0x526e40005a4e40005e2e400045ee40, 0x5eae40005aae40005e8e40005a8e40, 0x5e8f4000526f40005a4f40005e2f40, 0x56704000527040005a5040005e3040, 0x5ab44000569340005e9040005a9040, 0x4daa480049aa480045aa48005eb440, 0x49ea48005daa480059aa480055aa48, 0x5a4a48005e2a480059ea48004dea48, 0x4dcb480045cb48005eaa48005aaa48, 0x5a0b48004e0b4800460b480059cb48, 0x5e8b48005a8b4800566b48005e2b48, 0x4dec480045ec48005eab48005aab48, 0x460c48005dec480059ec480051ec48, 0x5a0c4800520c48004e0c48004a0c48, 0x5e8c48005a8c48005a4c48005e2c48, 0x49cd480045cd48005eac48005aac48, 0x4a0d4800460d480051cd48004dcd48, 0x5a8d48005e2d48005a0d4800520d48, 0x4dee48005ead48005aad48005e8d48, 0x5e8e48005a8e48005a4e48005e2e48, 0x5e8f48005a8f48005e2f48005eae48, 0x5eb048005e9048005a9048005e3048, 0x5e2d50005eb448005ab44800569348, 0x5ead50005aad5000566d50005a4d50, 0x5aaf5000566f50005a4f50005e2f50, 0x5eb450005ab45000569350005eaf50, 0x566e5800526e58005a4e58005e2e58, 0x5eae58005aae58005e8e58005a8e58, 0x56705800527058005a5058005e3058, 0x5eb058005ab058005e9058005a9058, 0x5e2f60005eb458005ab45800569358, 0x5a8f6000566f6000526f60005a4f60, 0x5e3060005eaf60005aaf60005e8f60, 0x5a90600056706000527060005a5060, 0x5ab46000569360005eb060005e9060, 0x526e68005a4e68005e2e68005eb460, 0x5aae68005e8e68005a8e6800566e68, 0x527068005a5068005e3068005eae68, 0x5ab068005e9068005a906800567068, 0x5eb468005ab46800569368005eb068, 0x5a8f7000526f70005a4f70005e2f70, 0x569370005eaf70005aaf70005e8f70, 0x5ab47800569378005eb470005ab470, 0x5eb480005ab48000569380005eb478, 0xb1062010a9062010a10620109906201, 0xa9462010a146201099462010b906201, 0xa9882010a188201099882010b946201, 0xa4a220109ca22010bcca2010b188201, 0xac883010a4883010b4e22010aca2201, 0xbd883010bcc83010b4c83010bc88301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbce43010bd8a3010bcca3010bc8a301, 0xaa0c4010a20c40109a0c4010bda6301, 0xac8c4010a48c4010ba0c4010b20c401, 0xac904010a4904010bccc4010b4cc401, 0xbd904010bcd04010b4d04010bc90401, 0xa24e50109a4e5010bda64010bce4401, 0xbd8e5010ba4e5010b24e5010aa4e501, 0xbda65010bce45010bd925010bcd2501, 0xb2506010aa506010a25060109a50601, 0xa49260109c926010b4d06010ba50601, 0xbcd26010b4d26010bc926010ac92601, 0x9a507010bda66010bce46010bd92601, 0xb4e27010b2507010aa507010a250701, 0xbcd28010ac928010a49280109c92801, 0xbce49010bda68010bce48010bd92801, 0x62c831107288311062883110bda6901, 0x730831106b0831107ac831106ac8311, 0x728a3110628a31105a8a31108388311, 0x7aca31106aca311062ca3110828a311, 0x62d4311083ca3110730a31106b0a311, 0x6b163110a3943110a31431107314311, 0xa3583110a35631107b563110ab16311, 0xac1c3110abda3110ab983110ab58311, 0x828c4110728c4110628c41105a8c411, 0x9acc41107acc41106acc411062cc411, 0x62d44110838c4110730c41106b0c411, 0xa314411073144110b2d44110a2d4411, 0xb3944110a3944110b3144110ab14411, 0xb3164110ab164110b4144110a414411, 0xa3584110a3d64110a35641107b56411, 0xb3984110ab984110b3584110ab58411, 0xa2d451109ad4511062d45110a3da411, 0xa31451109b14511073145110b2d4511, 0xa39451109b945110b3145110ab14511, 0xac145110a41451109c145110b394511, 0xab1651109b1651106b165110b414511, 0xb3565110a35651109b565110b316511, 0x9b585110b3d65110abd65110a3d6511, 0x9b985110b3585110ab585110a358511, 0xa3da51109bda5110b3985110ab98511, 0xb41e5110ac1e5110ac1c5110b3da511, 0xb2d46110a2d461109ad4611062d4611, 0xb3146110a31461109b1461107314611, 0xb3946110a39461109b9461108394611, 0xb4146110ac146110a41461109c14611, 0xb3166110ab1661109b1661106b16611, 0xb3566110a35661109b5661107b56611, 0xa35861109b586110b3d66110abd6611, 0xab9861109b986110b3586110ab58611, 0xb3da6110abda61109bda6110b398611, 0x9ad4419062d44190ac1e6110ac1c611, 0x9b14419073144190bad44190a2d4419, 0x9b94419083944190bb144190a314419, 0x6b164190a4144190bb944190a394419, 0x7b564190bb164190ab1641909b16419, 0xa3d64190bb564190a35641909b56419, 0xb3584190ab584190a35841909b58419, 0xbb984190ab9841909b984190bb58419, 0x9c1c4190abda4190a3da41909bda419, 0xbc1e4190ac1e4190bc1c4190ac1c419, 0x828e5190728e5190628e51905a8e519, 0x6b0e51907ace51906ace519062ce519, 0x62d4519083ce51907b4e5190730e519, 0xbb945190bb14519073145190bad4519, 0x7b565190bb1651906b165190bc14519, 0xbb985190bb585190bbd65190bb56519, 0x62d47190bc1e5190bc1c5190bbda519, 0x9b14719073147190a2d471909ad4719, 0x83947190b3147190ab147190a314719, 0x9c147190b3947190a39471909b94719, 0x9b1671906b167190ac147190a414719, 0xa35671909b567190b3167190ab16719, 0xb3d67190abd67190a3d67190b356719, 0xb3587190ab587190a35871909b58719, 0xa3da71909bda7190ab9871909b98719, 0xac1e71909c1e7190ac1c7190abda719, 0x62d0621072906210629062105a90621, 0x731062106b1062107ad062106ad0621, 0xa2d4621062d4621083d062108390621, 0xac146210a4146210a39462107314621, 0xa3d66210a3566210ab1662106b16621, 0xab986210ab586210a3586210abd6621, 0x9ad4821062d48210ac1c6210abda621, 0x9b14821073148210bad48210a2d4821, 0xa39482109b948210bb148210a314821, 0xac148210a41482109c148210bb94821, 0xab1682109b1682106b168210bc14821, 0xa35682109b5682107b568210bb16821, 0xabd68210a3d682109bd68210bb56821, 0xb3588210ab588210a35882109b58821, 0xbb988210ab9882109b988210bb58821, 0xbc1c82109c1c8210abda82109bda821, 0x62927290bc1e8210ac1e82109c1e821, 0x6ad2729062d27290829272907292729, 0x62d472907b5272906b1272907ad2729, 0xab147290a314729073147290a2d4729, 0x6b167290a4147290a39472908394729, 0xa3587290abd67290a3567290ab16729, 0x62d49290ac1c7290ab987290ab58729, 0xbad49290b2d49290a2d492909ad4929, 0xb3149290a31492909b1492907314929, 0xb3949290a39492909b949290bb14929, 0xb3169290ab1692909b1692906b16929, 0xa35692909b5692907b569290bb16929, 0x9b589290a3d69290bb569290b356929, 0x9b989290bb589290b3589290ab58929, 0x9bda9290bb989290b3989290ab98929, 0x629283105a928310b41c9290ac1c929, 0x6ad2831062d28310829283107292831, 0x7b528310731283106b1283107ad2831, 0xa2d4831062d4831083d283108392831, 0xb3148310a314831073148310b2d4831, 0xb4148310ac148310b39483108394831, 0x7b568310b3168310ab1683106b16831, 0xa3588310b3d68310b3568310a356831, 0xb3988310ab988310b3588310ab58831, 0x9ad4931062d49310b41e8310b3da831, 0xa31493109b14931073149310a2d4931, 0x9c149310a39493109b949310bb14931, 0xab1693109b1693106b169310ac14931, 0xa35693109b5693107b569310bb16931, 0xabd69310a3d693109bd69310bb56931, 0xab589310a35893109b5893109c96931, 0xbb989310ab9893109b989310b358931, 0x9c1c9310abda9310a3da93109bda931, 0x5a928390bc1e9310bc1c9310ac1c931, 0x62d2839082928390729283906292839, 0x62d48390839283907ad283906ad2839, 0x73148390b2d48390a2d483909ad4839, 0xb3148390ab148390a31483909b14839, 0xb3948390a39483909b9483908394839, 0xb4148390ac148390a41483909c14839, 0xb3168390ab1683909b1683906b16839, 0xb3568390a35683909b5683907b56839, 0xb3588390ab588390a35883909b58839, 0xac1c8390b3988390ab9883909b98839, 0xa314939073149390a2d49390ac1e839, 0xab169390a4149390a3949390ab14939, 0xa3589390abd69390a3d69390a356939, 0xac1c9390abda9390ab989390ab58939, 0x73149410a2d494109ad4941062d4941, 0xa394941083949410a31494109b14941, 0xab1694109b1694106b169410a414941, 0xa3d694109bd69410a35694109b56941, 0xab589410a35894109b589410abd6941, 0x9c1c9410abda9410ab9894109b98941, 0x49082000390820ac1e9410a41e941, 0x69082000610820005908200051082, 0x6488200063882000538820004b882, 0x521020004a1020006e0820006c882, 0x4b9020006a102000621020005a102, 0x64902000639020005b90200053902, 0x4b2020003b2020006e1020006c902, 0x6b202000632020005b20200053202, 0x64a0200063a0200053a020004ba02, 0x53b020004bb020006e2020006ca02, 0x6cb0200064b0200063b020005bb02, 0x6e48200064b82000543820006e302, 0x6190a0005990a0004990a0004190a, 0x5c10a0004c10a0005b90a0006990a, 0x6e10a0006c90a0006490a0006c10a, 0x5a98a0005298a0004a98a0004298a, 0x5398a0004b98a0006a98a0006298a, 0x6498a0006c18a0005418a0006398a, 0x5428a0005ba8a0006e18a0006c98a, 0x6ca8a00064a8a0006c28a0005c28a, 0x5c38a0005438a0004c38a0006e28a, 0x4b9920006e48a0006cc0a00064b8a, 0x541920004c1920005b99200053992, 0x6c992000649920006c1920005c192, 0x63a120005ba120004ba120006e192, 0x64a120006c2120005c2120004c212, 0x5c392000543920006e2120006ca12, 0x4ba9a0006e4920006cc1200064b92, 0x4c29a00063a9a0005ba9a00053a9a, 0x64a9a0006c29a0005c29a0005429a, 0x5439a0004c39a0006e29a0006ca9a, 0x6e49a0006cc1a00064b9a0005c39a, 0x4c32200063b220005bb220004bb22, 0x6cb2200064b220006c3220005c322, 0x64ba20005c3a2000543a20006e322, 0x5bb2a00053b2a0006e4a20006cc22, 0x6cb2a00064b2a0005c32a00063b2a, 0x5c3aa000543aa0004c3aa0006e32a, 0x4c3b20006e4aa0006cc2a00064baa, 0x6cc3200064bb20005c3b2000543b2, 0x240000000c000000040006e4b2, 0x9a40000067c0000067400000034, 0x9fc000009e4000009cc000009b4, 0xa5400000a4400000a2c00000a1c, 0xabc00000ab400000a6c00000a5c, 0xff400000aec00000adc00000ac4, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x10b4000010a40000108c00001084, 0x1104000010e4000010d4000010bc, 0x1134000011240000111c00001114, 0x1244000012340000122c0000121c, 0x1274000012640000125c0000124c, 0x15d0000133c0000132c00001324, 0x31e000000ee]
private def sub_c_0_0 : List Nat := [0xde5c0f78000de1bbb79702de000378f28de1c0778000de1ca3806f1001cab94effde0003796efde3bbc00728dddbbf786ef001ca3776efdde003946eeddc00379f29de5bc80072ae51bcf798003cbcaf960003c67920d72b, 0xdddbc614c0e324950001584a89561213b0007e90b3ef8020849d0002744e49dc09272000ac6f1e5107e020f442c003799587e27e8006f2ddc560fd158001bbf786f23f485a071fa001bbf786f1e5030c6e0f4853bcc006f0, 0x4303b7fc0a7e40e21a8580aa9561841d4fb038003eb7e83177f80042dbcf78eee3f4085f4bff813020c94040770d42ac408823d60700042c4e49d13b4a89f60ea551f30d5c94040005621143d434e48003927231052a800, 0x7ee00395729de8fdc007297eefe1fc8a014000396430e00003799fa42dbc777158042285f5bf42724e89dc0e2b50920315c8610d41da1a4a90613e99283b0847bc300007e8ac1940b1086180003f485850beb2724e89dbf4, 0xaf95fabe000afd6043357e00395438de8001fc0a003cfe4000a07efbf1fc0007efbbb78efb7ee001fbeefde1be9fb8007efca7956f97ee003786ef7efbe1fb8007efca3796f77ee00378eee7efbd9fb800de5ca1fbef5, 0x275be77d6fb3fa1677e0568810947a8dee03c08006f3811c04007297f5bf000158845bec00158849be8006f32b101f7c8003f416b7c00069ad2da6000698d2e1fb4b0007e850ef70007e90b022dec000fd2167e1008116f5, 0x4f7cb80034c818afb7abeb277c0b7b9ff7e7c0cbb41ce5a0010b6f32ee4ec9d1ff2ed002068e02ec0010b6fde545dcbb1598705d20c976000fdcac6f3dfd0177e800140fe1fbefd7ee00206c2832dc0c0034cded0db7c13b, 0xe685de1ea1b80f0887c43d0010f60c19687a00379958277cd10dc07845ccf9a000de65609dc1c87b0ff99a198130847b7340010060e0f8e660037e9fbe64001c9a55e620021343557dcba06254e5fcc0001fa07bcbc00216, 0xe780010b27de76000fd216045ce60ea55e740010b1fa04416a0ef39001bd5f5ef6e61cc79bc36df5cbd0cc3fe70001f5ef6debcc781c363ffccb97c3d821cd79b418e6e0037e959e6c003776f1325cd400216de65609d93a, 0xfe37995842c7e89def5835065ff95c2e701e1241e4303e60541ddfe08ba0000e59cb79c73f001ce39f426e60af9fa7380004e49d13be63ceb81c1d7e9cec6473ce7bbff9f000de70279e800dfa56379c328667ec64407, 0xe8bd14006f3dfa85c70414800567a280042c5dfa2000de3bbb79958e584ef7af3184dd00c9741e8501e110f9e860010c15a2b886a0b742001bccac4068423dfa08002b1bcc9def5e8056a1215c43500206c18190d3606740, 0xde7ca8503f8e53bd49c93a88306a001e332afaa0e975870079fd3f50aa3221ac2769ae4ba48003f4859f9c0b076951a5c2786c9f7a40003f485810f47001cb20643657dcc7a2c26e8c001a640c57dcc7a193a838383a26f9, 0x7e6085f88c31b90a7a580042c7eb96731e909513dabe84e163a513be684eba500042c7eb94ef30b1cb398f484a89ed5f427debd242bbfa0ab1021e0df8130207af4a0005637ef2a88308ba49598326560e9782eb0e3a4800, 0x8705d06303a8169e16043318c001f7bf318c318007297f0283951587f407a1c13b80707a10424e66bfba595be98fd07c8c886d03470afe000fadf815be9800394bf8141cab78eee2b1bbf787287f407a1c41a7e4648bba78, 0x8410707b4211e8649c9c0086dccd0dc377260010b0217e69e13dc338647ee1000042c5609dbef802085603f62b707c006f1ddc5620d74b32507d60000e52bf9fd13b7d6fd0ffc0d273004633e97e5bfc630007f02839501e, 0x5fc155c88f67e70d9ff73318f0a21121b5fc0005044088215399bec5fc00394ef1ddc4edfd2fe18d07dc9c1a7d2fc9601923ca3120e3f31ec15e208c6001ca5fc0a0e54563946f1ddd07dfd01e8704ecad9753c708dfb3ee, 0x7d8ff80f43880607df98c44f7046194293f63737f40503e003776f142c2820d177324e4463bee81afd47c0371c01521d0370008593d8c7862fb8003f38160e070416722003776f142c5620d19218c4ee00c1c272facf2979, 0xde67e90b72a7f028010bef272fafa61e3847092033f38403113dc3886430c630004ee079fa8c3001bc7772162b1bbf7872818c4ee0d1925fc07df78217e230c6e42906e003776f1140fe395216de1ca1fb9588345dcc9037, 0xdea3709dafe722001fc6fd2b1bcd0b13a835065ff9732b231203c1e825ccd3dafe0005601bbebe98576120dc0004ec1b8c606e003799fadddbc4ac0c68030709cbebe9878e030f68426482c4007e7ccc638c485e31800158, 0x8103d42a8003f5bccac6f1dddcc79674857d09dc883d2760dc9d15d27301c6e0f85fd088c939100085b78eee2b1cc79674857d09d2a27b7230749d93ae686497f15b8485750dc18722000fd216e59cc7a40222f3d29f5139, 0x1bd60ef3a7e9cef9e6ff4f3cf780ef41903846ebf97eb0506fb91000fe0b98df00102df52bee8fbde1abf40aa15c002163f5ca4ac6f3e59cc7a42be84ee477ac1d272bfcbc93a7d4163a48577f415610c403f90946fc09, 0x7d6155fb00057dbd49dbf1e58155f9c1ce8efc4006f557cfaf7b6f77e7cffa334c078fbd0dc26df90f77d039e6a7f60bbf17e2003963ebdedcffa334c073cc2129947e2001a672f7d6fd09cabe27415e1313be87ce1c8bef, 0x4f1be6198c780a000fd6fd84100c002be7e90339873ae5e86c1e13b7fdbe77d13a7ea3e070a1983d0f86f8dd7f9004001fa42dbc777158de7bf5fa40c07a9513d93b275cd06399280f000ac9fb820ff8006f5277d1f7bc1c, 0xa80010b1fa0420ee1ac230010a206c1132f0760f8003f485b798555ff0d5a672c8384ef7a9397d40ed2a27d84e5e4cb8f980104400401e581561af47e5cfaa02ef47f29ea19bf518837f9ef0182637600800e8efcf97403, 0xe8fbeba5f4d000af82ac3569909e0e1fc43109605195e960002af2c6990bc9d41ce95d1e02c367e7bd1fca7a7eb0a0cbc2f0008597ff4a0001579613bdeb07c9cbea8470fc1c218df9be9fc9fee650de1605485e00050054, 0x75be6020c81f3cd5faf52ea6000ac3f8de701e1241e4305ce1fc3e7fa377a90007d5d39a674f2744ef7aef91f23220f750ea2001f53f9df8fd41c0df87f0f9fd8ddea0003a442757dd3c001fa077d380042fe584e9f521a, 0x1bcb7eef001602c0013a57d02fa434cea3cc50d42fea90539973681bd540042c84d0bc9def5273d0df575381f08fa0993e6b063aa0007f1bf4c9993000564b999383c64c00139274faba3ef77e8afa05f48e9c8621fa1a, 0x2744e77abf303efac6e0565fdcd7ac800eae0dc2b000deefa9f993957dd5b7ac0c84e4ec2aef80ad073abf5803e56c0f8002b1087ac0002b0574cbc22eae001a672f0730061ff56000fc49c93a57dcb205f55ea30bc0580b, 0xebbbd9fa279e79cefaf000e584ee0ef31e86afa063f4699cc3ae800eb64e49d057435d70003f17ecfce00b4ceb5033ad80085fd37ad0e01bdcf7ad000016d3213c2fe59d349c8e0deafdb9eef9277d646215d814e4fad000, 0x1709bb2f660004e49d13be62e47a473eeca003a5747ec7d900013bebbbd5f5139ec60009d7611f1d880013a27307202f2ce7efaf980e0ec2003ae75e275d7c9cf46dea86fb00002744e7a56f6838155f5f5f0004ef7af2c, 0x4ef7a939ec9d9fb5a1adf3db00034c8184e89def5435beba8a18e8bd03b5735e03bec6e8f5877dac0072ced3032050c5ed400396139275d74ad6f6ed0fd37ff3ce77da4006f32b101bb4000ecd0d5fa73aece0015f3f1, 0xdf90d81e772001cc42abebdec07e1b73fe5e0e46ec3eee400213401ee2001fcf6fde9cffaf139275dc0003f9de9d837cc1e0a9d8bb675eedddbc0013bdea4e42bbeae9c157a6c2fe910b10d0f983dd43b6f6e000fe13bf6d, 0xef00037a939eee003b213a273bd5f8beb818d31f7f75eed017b8174e89bf20b839e880020dc34433dd8001397e2fd3ba7301eddd400701ee7dd000768e7bdcb9c7530af02df58c7e610a07c773001dc600f31ecafafb96f6, 0xe7b2e3a0000e7b34b9f001c61cf39e000e7dd039ecf8e78003e17c4f836d3e0000ecbbef7e000ec5d9ea3efa00396744de9de7bdf7c001debaf77b0004ebbd000eefde3bc800e584ec9d1397d7cff7b746437be60f733, 0xcf40032f653788f0dd3e52cfef15e668b7c39a7326ab72cf84003b976db9b73b9acbcf71cfbc177db83348007c4e69cd00073d9eb92be200199b56b987c2001e2bd678a001ebbd8d98f140039eca2f10003c478af0f5dbc3, 0x767c61cbe8c738eeddbee7e4a001cf3c3e319472e6bbe4ba03443a676797f8d71972fa31ce39d76fb9dd980073daede1f18ca3971d2bb2d6dc69d3719ca9a05cc68c738e75dbee7e4a001cf651cb997b29ba5e30001cf719, 0x202b1e88f81000e7b8c397ca39735a6ab746e5b28780000e79e1e51e4aecb8d719767c632e39c777b9dcdbb7cb7941d1f7f000e79d9bc3e319472e680efbc6b8cb97e4ba334339c776e8f73e5b737c940039e787947bee80, 0x765dff46703078fe9fa83932d0f90bc24845ce444782f06001cf13b78794792bb2effa31eb65c74bc6b8cf804749124ef82000858ac6f3dfa9efc0c0980e31219c323f7e0400216de7ca9f13f84f631c874331889e204438, 0x3f706208159e72001cf1fade6560503f8e53ce89d93a76620450bc3ca3c95d977fd1901e120f8f050784401e7f5e10001fa42d031fa03d6969501127b86be0dff73983a9579c80073c7eb94efd2b00f5d9881142f0f28f25, 0xe52281fc72a57cf0f28f25765dff463b32764e89cbeb142205f99ff839098bb4243fbe08443fa7e4078ba4383fe0010b1fa57c285f9822f087ffc1c360b4954ff8003f5bc7776fd818fd01eb4be7309bc1f3a87a64bc221b, 0x4a8d2f9cbea7e64e53def586be1111a2c4370fc1ca197f419036c83f0a001cf1fa42cf0f28aff042b53c193a7d44ef967392ef0755f740e63098bb80073c7e90b021e4af0f8c651273bd7c0bf3e59ce4fff83000e78fd158, 0x7ea3d000728dddbc4c90f47da1687cbeb7e056c7a000de3bb8ac6f3e54f89fc6f52724ea1221880fd00ad192815088628f981107485a79870b1d68d11f0c001cf1fa42cf8b7ef29140f0f28f25765c6b8cf187e90305083d, 0x1e888d17a1a696fcfa015ce8464a06c068427ec628f78650753e9fb0007eb94be21401c41dc3f070861fd4830c4d2c006f32b07e90b6f1dddbd49c93a80f09064103431e19f502181c0ed2a34b8090fd3ec363240e87a752, 0x42dca8503f84fb0ce18a7932d0e1fa81e32c001cf216de7ca9f13f878794792bb2e35c678c78557c7ff7a9fb84dcc60ea7de783153cc098110e08190b58eb46889fb000e79f16f1dddbccac6fd42dbd49c93a57cecb8d719, 0xde2e7b77f282744ef7a9777879472e72574aecb8d719effa33c03b3e31cb39c9fb57da838f71dcc3d0e0eae34fa9539e31264431550a7981301a1c1031905680f2c77fefd68a9923626ec741968634e3140a72ff341f6800, 0x430e4a1fc3e3243760bc0837c72c8d1279cde1c002163f456050f867e8154bcc1186ad301db4b84f093a92188345d4cac34822001f16fd4468bd0d34b6960010b1fa57c9f605a54077e1800216de0563950a07c4fe379eee, 0x2efc95e1f18ca24e89def57dafa850c11f0f075fa73186a0eda5c078083207c992851d481d3f5696001cf1fa2b1bc7776f30abcb1e1e51e4aecbbfe8c7ad971d2f1ae33e038c435838d309dc36dea4e5f503b69701e120f9, 0x74aecb8d719effa33c03b3e305dda5939dea4ee0e0553f6facffc0cd41c7850881f09ce41ea1be3afcd11a54e690ff30bfe526a7db237107286592c2881afea035b70c43d901c88b22514bfc702ee001cf1fa2b1bcf78eee, 0x7f41c0314836960010b1fa273bd49d9fb7e7d2010f318387ec002167f1cab7e9fa2b1bcc9cef52765df5172557de142ac1cf069ed68c388409e203c3318e7ec001fadfbbbf78f292b1bcdf10a0de1bcb7739e7879472e725, 0x1e8fb60ec27f0d0440039e3f456378eeede6fa81d93a277bd5e1e51e4aecbbfe8c7ad971d2f1ae33e0203c241f2861c943f87c6486ec178106f8e591a24f399f68007e83d07a0003f5bf794be21400ed11a2f4350fc1c218, 0x765c6b8cf182efa8b2c9fbe59ce55f1ffdea4e49d74383ab253ef3c18a9e604c0887040c85ad1a225dc002163f45df511fb7d408608c0b86aaf82af853f6001cf1fa3f6fa85093a2765df513c3ca3c95d971ae33c61a634b, 0xe35c67bfe8ce30e5f66398d94ecf84f0a78dc33363c279db73871fb000e79e1e51e4aecb8d719e31dff46397767971f0177d99b29cc65974d9b1e13ae79d9d367704e0bc1f856dce1dc30bb80073c85b79f2a7f0f0f28f25, 0x5429e70f4098110e3a010b5a26ece4d23a762c97f80073cf0f28f25765c6b8cf7fd19c61cb97772db31cc68ad95971d2bb37c0e9b6d66c7b6f09d73cedb79d36770ee09c1786707e1508000705e0f0440039e78794792bb2, 0x18fc14001fa42dcb09daff7e90339d34c07b09a1aa544f6bfc0039e42dbc379f2a7f1bbb77f28277bd796420d44f0f28f25765dff4671ae33c61cb97772db31ec6cacb8e97c03b357dd0e0eaff5c6bc13ea54e78cc5910c5, 0xe0eafbc1a5407b0db9885a839098bb4248448e912059910fe831822000e795f3c3ca3c95d977fd18f61d9ab1549313c18003f5bbd0b72c2744e5f5ef58610301ea5455aa7e623fe4f7c160e703e0e000ac6f34360f203cc6, 0x4a8a9158a7d83a169c90f98123de10c3c430afc0039e3f4f0f28f25765dff463b30b0dd9c1def0b40010b1fa2b0e7b94bc3ca3c95d977fd19c6b8cf1872e5ddcb6cc7b1b2b2e3a5f00ecf964305fe4e89cef57d60884088c, 0x98cc95b1de2b741b4539e941834a27aff000e790b1fade6f0f28f25765dff463d8766af9f9c0be900845083b7d69515fab15483142d409808afc0039e3f485b7995878794792bb2effa31d9939274fa89d8a17e8afe0583b, 0x1f286204c3c1ee1680039e3f485b788a0ddfbcb7872878794792bb2e35c67bfe8c2eee58fdc11cc208a106a2e30e5f656cccb8e97c03b357efd2060a1102231a603d7d4fcd2a1394f6ab54fef586bc179a3fe87f0a1b8b7f, 0xe31dff46397d95b31d98218470d60e2546984ed56a9f84fbd7a5c24e827f90d1926ecdfef8c1832f0800039e42c7eb77ef378794792bb2effa338d719e30e5f663d8d94ecdf9c0be9008611c1c4a84ed56a9fdea169c9741, 0x44003776f173c858fd3c3ca3c95d977fd1873dd99c22f2794c90217d4fcc9ca7b8050a5a6c36eae0dc4088c8f8d340039e78794792bb2effa31d9b4d670ca6b534d000e790b1fadde563776f157c155e1e51e4aecb8d719, 0x73cf0f28f25765dff4671ae325ddcb1fb045c1383708044000ac1fa73cf0f28f25765c6b8cf7fd185ddcb1fbe30e5f663d8cb8e97c03b3823984112ff0aa16a103ea273bd49dc1c69abf8df15b1b868e120818e057431b93, 0x3ca5e4e11cf69a168bbc1d2760dcaec07845cccbb80073c7eb79bc3ca397392ba5765c6b8cf7fd19e038c3970acfc09c93a7d49561a83b7243e60491a24e65e74177000e78fd3c3ca3c95d977fd18ecc508811191f02d000, 0x1ea5e00039e42dcab799773ca4ef7a93978794792bb2effa31eb65c74bc6b8cf8076665e0e9785c6bc21c1757fe46893d2a2f0000ac6f3275ccc9cc0080e5777a9e5000e7b78eee42dbccac3c3ca3c95d977fd18f59d9992, 0x23449e730c6000563799772f108a20f492765749d41c8343d8adc064aa0010b72a7f0281cf6f32eef0f28e5ce4ae95d971ae33dff46780767c60f293bdea4e4bc41a8003e481c1d5c65d61c2c803c30e8abf52343220442d, 0x3f5bf5fc0c62efcac109784aa1620e435077d490d1598510dd3b9fe81e5e00039e42c7e8ac6f32efcade1e51e4aecbbfe8c7ad971d2f1ae33e020d40037c72c2d03718dbd49cbea0429542c4350770610d4244310f86ec08, 0x3c6790aebf38489ecadc127fe3101080073c7e8bbbc3ca3c95d977fd18f5b2e3a5e35c67c03b306f0684088c37c78ce5c7c3c6001cf177e565e1f5139deaf0f28f25765dff463d6cb8e978d719f006f8e585a1b816800216, 0x1422044634c07afa9f9a54272a7d3def586bcd1ff782f0864a0322c4364321fc18072c959a1597f574a083fc0da2ccf8c4f07a001fc177e56318bc3ea273bd42d13b0425760c9e583c5cc108003f45610b6f30425dc9d93a, 0x8130220343820642d16ac75a34068821d2216228523107a001cf1fadde85b78eee2b1bcf948a0dfaf0f28f25765dff4665c74a089d1eda74cecf82661d2eed3473d8db0f1b64706e107ec10ea0e35c67c071872eafdfa40c, 0x7c4b1c6300042cb8c2d00073c85b953f87c5bf794158de7bc9e1e51cb9c95d2822747b69d36d8765dff4671ae32ecf8c704d2fc1b50661769c23471fb730f6010bc6d900f79cabe3ffbd49c93ae8707571af04fbcf062a79, 0x3f6001cf6613ca001e1bc4741c95d2822747b6b6c1592ee5e38c3b33a83a2ea1e31705fe6c1e4001ca3778b8170001cf6283c6003946f11d03a0006f0644750006f06745e0006ee3a85dc0039ea2a5cc006f37fe564003f8, 0xe87077a505ae769539e0c5542abd3cf3de03da37a10319056916bf918c565fa973e6a65a18c351ead321d8dd3c9a975b9e578c33cfddd2e3c3490490b4aa168006f32b14252a800de5bc104a09001ca3780d21a4001f171d, 0x786f1392bb2effa31eb3a074a089d1eb4767d4f7abeb2767fd1d244dee2060649de5e8644443fdf80f0cb0003f420440800786f1392bb2e359ebbfe8c72cf5b8c397740e94113a3db4e9b6c6b407aecf9cabe3ffbd49c93a, 0x3ffbdc9d40c7e63108672f4369521fa2ce5c0e60e734df83d93b8620db128510e3bbc9f400728de238c71800e51bbc510a20002803686d000281f10620c400378b854ee00377ab34580037ea2c4460037ebe24467900005a, 0x87fcd5bb2770710637e7360e018a0ac8b41b6ed0382a9040f4000a00540a8006fd40e81c006f2de0835068003f424c49800e4a0f4fdf1e32dbe911bc3e30793b405a788ecb8d67aeffa31cb3a074a089d1ed8db5bd5f593b, 0x292093e80042c7e80a014001bcb7820640c001fc3e24ac958003c3e3065b7d1e4ed0169e2725765c6b3d77fd18e59d03a5044e8f6c6da07aecf5b9e53f7c7911a7d2724e9f56f7126fd37fabee7902fa42a4459d390d741, 0x1bbb7914528a001cf48857e00377a9f5660037d1e4ed0f0de23b2e359e9d03a5db1b689c91a274fa917f47dee24dfa6ff57dcf205f485488b3a721ae830ff9ab764ee0e20c6fce6c1c03140f9172c9068a54ad6ecb9a06, 0x786f1392bb2e359ebbfe8c72ce81d2822747b636d6b4e30ecc2d196df5da0f203d4fbbd5f593b3ffbdc4093a818fcf97a1b7fc9521fc2881a8b159f2e072c960e734df97507b2770c48355fd9a28a5fd6383d000e7a382c7, 0xe03be440d191766937e6d84a85e15f3a6043a39ec901735b975a66877f0a0cbc271ead3397b294330eb07023ba8b1d4ba9c0ec1e2670210007e83b076000281f1023046003716e3dc8f8c808007c44044080042cbd42d000, 0xabcb09d93a839d1df9f2e80bbd1fca7a7eb0ccae8df189be7808211ba382098210000f5d993be581560e7477e64ea02ef44f4fe5fa95ddf456d7f1c2786e81e2022747c95d971acf5dff4639674bb682d72e8663138c0c6, 0xf0f92f7f044e81e271874aecb463a3e35b6b6c67a72e087666ca78c0840003de5815410ef52724e9f57478470d4cb21a87e0e37e41f7f27fb994378581501080007a15796021dea4e5f574786bbe9f6f4be906580003d, 0x4faf24ff800740e7f2de6877c9f4003a7cfee59cc3ccd987fc001c2cd6f81d03c373f9f33cbc1cbf951d467fca4f31cb3cdd987f8003e0740e7de03e132c7080003d75a6580077ee359eb2982207a00010e80efae5f3f822, 0x1ca394000a07f0f880600c000f832c27d748ce8003a07879ffbf2e35eabfde3c11d93c259100073d9b97f800dadb5df02f5001c114e2e3000e7b2b29c000fa1f3be6ddaa5c001c2cd67f9f03a0786e9f3fe52798e60ffecc, 0x7d4d3217838e9e86a1f4347663df80bbf001be77d0ddea70bdd9800e581560e423276fab7a93970a0009dc1ddedbd7b23f457dd97a435bebcbcf7a376000fe179af3000e7b1535b001bc5adb4d001bbb78980300003946f1, 0x69903062f3c855cec1c7637da0009d41c273d1f9fbf3e5c31219be80004eb9605580b071f38002744ee0eb76e58efcbc9750aefa9f33760007e9eb3e60000e01dc177ac0010b1792f20037a3f9df84e89def5ec9cb1c2857, 0xeb2fc0003a4efcb8df03a01ca601a6b62088dd89cef57e24ee13b4ceebcb02abe781607e1af71de89e81b8dc5c0fb6142f33b3cf780e272364b4c34449d4119b10007dbcc42af0303fd21fa2be7da001f413bdeb07fb2435, 0xebb04ba9b76001da39ef2c85e3806e93a7d4863a743e824001cf62680e00171939deafd89dbf0699dd7960558170d79725404affe0130d80c0037830d61a001cf637804001cf63c7fe000fd02504a0009d1397e303213f2c, 0x7c428c5180073d46a1080073d7661000069886a17c0c277bd60ef48dedcefa173ced1bfe0a800ea7d23b40f780c003946f11de3bc0000c7c070b35bcc644e81e1e7fefc7fa0313a6ec4efb2731deb01e1ab5b1eeb3380f68, 0x80eb49a675a86ce187bf015980039642f7cefcd0d3f6df4ecd0c43e70c0009d764276b33b34357e9ce9660002744ef7af64efcf81a640c57dd9603c06ebbd0fa06f64bab339dc15e6b08210f3cdf7bfdc370185828d66000, 0x276fc1a6775e58155f3c0b03f0d7b8ef4e5c9e81bae07dabcd2a0dfe7bda012c132368ba0152d5a432d883bec11bb503bc1624b30006f32b141d89000e51bc0658cb001bc1892d2001df89d13bec9bd56672c0aaefdc2857, 0x6edaf9ca3c65ff090003a073eef9db6df844000e166b3fcf81d03c3d02d8b3fba7d3af7dbb6be728f197fb62000e65ecaff6ec001cc3cdcbad88003e0740f0ce166b7999fdd200c645df9719fe73ed89bb0ef5984e77abf6, 0xde8b857691b2514ae1c00042cb85708007c0e81e19c2cd7a35e667f674101d2322efd94dcfec9d52b336cba878cd8a126cbd170a566000782f49e86ed852003519c2cd67f9f03a0786ee346e9d798f95dce7fd02e92116b5, 0x7e9ce97b800277bd5f03a06990315f406e87d77af4155efcef7a6fa4a8b7d0c17864f8857b8007f0b7d6f80042cbdd7b800e5807e1c3bf0aefa9a675a7edd3ba7b861efc06208007864e77abeb2760dc2a95debef9e0e6f9, 0x78fb65d4362848f0745eed77dac620af72751c3baacc000d309cc70e58faf96ef6e8b0da38000273bd49db4ce9fcc60e7478e0fcd93f2e4a91c00034c787d2ba3c055c2fcf7a2be5db0330fc2f66b1c00013bec8bdfb3435, 0x9d00009d763ebbd381c751eab0fe444ce001bf50bc88000f80e166b798c88ff3a02731c21c6f57e3cc00fc0ce7efbc1cb3f87b0f820a776e808d91e385ee000fd041082001f03a078670b35e8d7999fdd2322efd94dcfacc, 0xe9c0e213a1a64ccd61f43cdf3cd420a771f2f99ada17040b9d6fe1f5ce000101757e8080006fd42e85c0041e86e85d0b8005ee4e89df64debd9da640c99dcee7473ce6a9e7ac434430bdc006f6e76faf9e6ffed0567a9f69, 0x787cb3a040c3927015f74386dced2a3276635ae83800de0cc598800ddc724e4800dedbdfb1af7000f81cfba0384f0776bbe85203335bcc6447f9e1bd97bfaf9e36cb78fac57bf2c0aa02c0fc38274efc2bbeaec8d3217bf6, 0xbe0b9c006f16fedfc001fa0ca194003c7d92031e193b5ef41f7ac380aefa9a674e071d3d2a43f87cab50d32666a08d9def9ea23e6e8a174cabcf0450900085932a65001bbd56aad001cb09dd07e710061374372341c0034c, 0xddaea68a8007c0e81e19c2cd7a35e667fefd94dcfc24d3ba2d73b62d03ad5e9bbeddb424001c2cd6f30ff3e0740f0dcfc295cfb65e3ec9d96e528493a2731c21c6f57e2fd83281f7e198b963efe609521ef3155aacdbfb74, 0x566a425cd09001bbd482900007e8398730007e82f05e000b8de242973ef29e46d8db4e85738001401ec3d8007c0e81e19c2cd7a35e667f749df971e5373eb3284ba8a2aefb5abc1a35b8745ae7598001dc3b9dc3468006eb, 0x5cfb2c2f5095ef41f135d9871d9ba8e2848b424003c3dee4ec3f23b93d8a0003f9de9d7aecdf1c4c0037bbf67e84e42bc2f0757c40013bebdbd5f5139bb2001ca05e7879ffbf2e3274f9c9cc387e219439c0ccc4fbd2a2ad, 0x8e10e3983f10cbcc6066627de0f12a43755aacdb9b80be18dc003f9de8bde83e26bb30e3b3751c509171b800740e7de0bd3d038a8003f9de8f81d03c33859ade667fefcb8cff39f7514576cbbe78fad764ea97834683de8b, 0xdeafc5f3c0cee9cc1f783c4a9cfe1ba2c80afcdb9f345463113bdf2cac001fcef4c784e77abeb276f9f288007f3bd09d626bb3d7bb3751c5090b1e000dfa90921000140f882d85b000fe77a3c3d93b2c2f394c6e4e9f3939, 0xdf8fe77a509849a2f156ed77cf432b362c6e16f1e6518e0bdfbabe7598001b16b56c4001f03a078670b35e8d7999ffbf653748b337e509849a2cff6566c5ad72b0007f3bd1913a073f0a71bbc70b78f328ed92731c37baf7, 0xf8b7e9e73ce000fd216022044002e3521d3f98c0cea6af944f416b4d861065c001bc5b0b61001bdf803ebea7958001fa0c218400676dbae671b800740e7de0d1aa12001f03a078670b35e8d7999ffbf6533fce7dd22cc, 0x686001fcef473ee83bf2e3a2aefb3f3d0d174275d07b018f0c9df64c4d767af6f557c02fb3786e9d9589cf65e90d301d4ce4a9bebb4741eaad9baa43fcb8a511d8c508208e03f3268ed0e10011c28a14f3cbabad61130260, 0x9e7610002972727809bcf39e6001cfba0efcb8e8abbecfcf4345d09d74031e1bf90f7bd13013aebef9c9cef57e2fd9f5c0c0ca1cda63ef079dd398254e7f0df98a9003f015f9b730a9cd06242d0832eb14b434c0001fc261, 0x171e868b7c6b8c9d139deafc5fb3f0699613960557ce07df9c35de9dd86e27ae5c1017f254867cd412ad2578ae2014cb69ad7953dfa57000378b5e6bc0009d1397ecfc1a66f57c6fadf7f7403e0e79813387bcd60b9dc, 0x435be92924e950980006f5273bf1f039f740709e1e7fefcb8e8abbe7a1a2e84eba751ad40666b3fdbd1dfadf7e9d9da64ce5adced7b27c4a9cf1fa8255a5bfc6fe04e7bc07b441440e0a86793193d3f51fa3f0008596b2d6, 0xc00e21fa1adf4949274a895000377a8650c000fd09e570001f03a078670b35e8d7999fd666a3750e7fbf2e3a2aefb29e7e7a1a2e84eb5d36ce9911fedc38dc30a60df81715c13bec8bdf7a93947f767af09c0afd381c43f, 0xd1af333ff7e5c6b3351a607539d9cfd1577d9f9e868bd36ceb299fe277d917bca8de8fe77e23f0b88fc0013bdea4e571d15bb3d795c057699d3ba7a54e62a1a5462657c02f2b74108375a540005c6a41b0c20bac003a76fc, 0x47e001fcef4c284ef1375edeaaf805c06c520009d3e7273dd5f8b4c8198500013a272fdb7aae3b08fc39605569807df9c1c1b9cb97f25435868412ad29515440039eaa32a0006ee342684006ee3586b0001c27c0e81e1e6b, 0x1bebac21be6dcd60c260000f81d03c33859af46bcccffdf9719fe73ea5d666a3d37455df67e7a1a2d303a9cec8fc9d139deafc5fb551df8fe714ef47cefae06065e5ed301e25487fcc39fa86433cc5f9f5857a105c7de1, 0x1bbd4528a000fcf97c3f4a9df971ba073f45439a906c2efa465c127ac573b5e3622a76e448c001bc188b11001bbb7913d27a00171c6d8e669a46000ddc698d300073d1ce3980073d1b636800dfaf8900a01000e7a462cc, 0x129cbda603c4a90ffba730e7f0dd0cf317e6dcc2a6fa4c1d61ff0c485a93209acc40279e466a3849a75d2315d178dee0e2a514a3b76dc877c4dd0a3625477c877a77a1d230006f32b143a87000de5bc10a214001bbd4728e, 0x4370f5fe425df5cd5174179087809f2243d151255a8f51e001cf4ab956001f16fd27c4f80039e9092100043f87d223b96f9aa20009d1397ecfc77aa3f7c070b35e8d798c89d03c3cffdf971e533fce7dfce29de8f9df5c0c, 0x26fbe9432593d02933b4844532467c01d03a003792294520010b2594b20009d1397ed2337e3f0698fc77aa3f7c0e81e19c2cd7a35e667f675dfb29b9f52fa8e123a4d178ab76bbe6c50e39781f0dfd581cf2ce7f09aa8f75, 0xcc43bd0a0da5e6c76876084200d8006f063ac7400728de03686d0001400d01a0003f40d81b0007c432865000e58d30d2b0c9515100077e5c74549d1397edbf1f834cdebcbc0ff560721cd2a72ce7ea43baf744372afbb425, 0x85b5101b2562c32e236ca80a60443606bbc3b874dd20420c1daa8e5c040740021658c840001fa0d81b0002162c258400254e6ad337e6f55c670b359fe7c0e81e1b9f52f458518ca971706e44a80a6a281b0343437eb756d2, 0x47ef81d03c33859af46bcccfece99177e5c794cff39f52e4ebaf939deafc5fb48cdf8fc1a628f751455df01d7d60dc6e72c0aaf9caef597e7073b8ef4eedbe77d27a5fcb83974281be46d0cbe88546b12a413e02af1690f5, 0xe51bbc600c0001df97193bdea4e42bbeae9c9514834ce9fcc68a80b77f0bfad626434e1b7e6f9df5c05fd8381383e7b72521eee48c9c9184ad989f1e88411d81b0530d99d8d5000ddc6a836000de2d5c2980073d5001b000]
private def sub_c_0_1 : List Nat := [0x47733b9ac1b87fd537e41868fcc83f48940279ee45c1bacc3429e76cc4ea4601f851e583099724e75d36915211f43a5012f2e40005008f11e001fc2734e6001d03c373ea5e38d5c36ea3c006ee36e6dc006f2dde7e0fc000, 0xec828d2b4213f0003808ab525376af8cf354000678ced7033c00728de0338670007c0e7dd01c2efcb8e8abbe7504ef7a9395eeceb29e6b3fcf0d4b8577d4d33a774f4a9cc5481aa7e9d4e0765c57dd47aaf86ed1d0603488, 0xed2fd3b3ce8de8afb9db4ce6a6b1fcaf64f9d97a1a54e79bf1fac3182ab4b7f9bf1bfbe77d7018284c7b5a184a43d6161aa3f1706558ca40308648a732c21ae38d5f0580ab5d1610007e81602c00085964a730004ef7a939, 0x7d21ad00e29922b180072c85e15d47800277bd49cf642e5cb3b3f6b435be4b9000277bd49c8577d48681d74edf5bf1292181390fa48a012e40009def5272bdfb277e5c794ce166b3fcf81d03c373f455df172e59c03aef5e, 0x18bcf39df63ebb3383ff51df88ed2288993cb18001fa0fe1fc00764277bd49ca8fecebddfa77ee7bda129753190863b4ac6814a4963000ed1c079e93bdeabdfb241f850fd3b3f53cac3e47aabe699d090c75eed32ae1dc34, 0x7c0e81e1b9f2e4a3d633f4eceb25f5751eabd383fa3b40295244a892e40009def55eefd15f765ec9d9df075debdd03a1f3bde9cd60af3c5edbef7ceff263c04fc0f5858b240013bdea4e57bf64740f0f3fb9f51efd3b3ac6, 0xe86b279def43810552a73c7f29f37cefa64ea4b7e4ac2629490c5c10d6c365c56e1805dca750e2e4003776f229c53800764277d9d7bbf4dea4e5e1beaea3e183fa3b48b33a4f6fc112b180013bdea4e57bf643859ade61fe, 0x70272208f94a5c05fdc259230f20f10d1be4f8f47358346bd64836204a3a5b81d000e7a68ac900194df03a078670b35bcccfec88b0ea3efd09345e2adda5c9cfbbe7484ef7a9395efd9171a8f7e9d9d5f2c6ebbd7bb4f40, 0x3fcf0de2e8befd949cc6cc792e593e96100070b359fe7c0e81e1b9f52f94f46bcccffdf971b226748fc0e93bec8bdf7a9392c3a8e1269d749a2f1be2addaef9b1172ed9cb005bbf70a15df562669886bad6fce9fbe77d386, 0x7cf0be1aef45c29e979be8e7bc048d92da5ad1c001397ecfcdf8ef57d7cb6063fee5e07f98774eeb0a12a6fc188dcc2a2ad547102f737f68e0039fd072724e983800d99b29e323f001bb68ae2a2e4000ffe537c0e800ebb8, 0xe9fdf89df64ed886b7a80b70bd6b7c939c4cfcc7cbbfdf8e49c3735e02f988690235e68d64b62000c1da3b57000d1c9daf7dea4e42bbea51e1ff2b3f4df5e1a6723b491bf25008f68e0037ea484900009d1397ecfcda3855, 0xec8bdfb66f5016e149ca547d4ab55987f115316388003f4228450007879ffbf362e59c028393aebe4e7a36f57d60f10d865df9be837a2e449212120006c500605b62000d33a7f316c44ea0e139e8efc5f9c0ceb4d880034c, 0x73e5873ff7e674b8f4597277cf43666cad28e517fa3f6aee90b0800728f0f6ceb56af09331471e5941c9d75f273d1b7abf17d6d31f7f304a9cc61eaad566dd1bfdf06ae0023893a272fc5fb3f3802d33ad40c8e2001e193b, 0x435d381d00beb4effa7ef9df8e187cbfb7250786ff355d6b7e0d61f040cd4003c3e59db09d75f273d1b7abeb69886f986f92364a07c41e5d6b7e95c24000fe175aeb0019f9e33576ae000ffe537c0e800ebb83859acff3c3, 0xd16e7d7197277cf433f3a478fac59aed9e5afae063fe03fcc04abef851bf21f8f80f68677ca4c4712804a800dfa8e11c0003f42544a80027415df528f5ee229fa651f0d33b7e424000f0e1275b2724e82bbeaed8d3193335, 0x3859ade601d770f0f3ff7ed16e7d719727a07f99133a77d9f9d2357d8ef1f58b358484e77abf6276fcc4a8557cf0be1aef45da9e9703e8e7a46c9452912a0009cbf67e6fc77abe07407ff299613859ade601d770f0f3ff7e, 0x78670b359617999fdcff7e5c67ff2981d771a2cb93be7a19f9d233a6447f9abec778fb6758b3512bcb39ff38273da5a613a818bdfaef5ee80afb9def42efd0f9e27c82bbfe06ef9e026fc989189d4254003e07407ff29961, 0x2c3b636d3c62c2001cfbd34fae81e1e7fefcb8de01727a0ef9913c66af9b0b08007c4e544a8007c0e81e1b9f3859acffe5303aee0b0bcccfec8bbf2e3d165c9df3d0cfce904aecb78fb6758ba876ba3880bd903a001f03a0, 0x7f0bed7d800d5bad9e31ff000f81d03c3cffdf971b9f7805c9df3d0cfce913e961d99b29e99c23fcf19abe6c2c20017ff098227f8006d8db4f18e10007c0e81e1e7f73fdf971bc02e4ef9e867e7480744aec9d96584b0800, 0x184001cf939274fa82bf47defd39a64217e9d3e1783a434d277e6f90703e7b743e725079d9f356b5d417df017f6f987bc3484a064b726d67468f3db09bfe6402946b89230861000140148290007c4c258480073d3659d000, 0xce8ff4006dadb08fc4ab97d93b2de3395000085d03e0cbbc61e2680efae5f3fb57000281fc0c318600379bfd320001ca01d7c0e81e193a277d9283f6cdeae1638857016eff3134c435d69c374fdf3c047c90325f078610c6, 0xdeaf11d967f7b0e81f065de590c39c3eb803bd846730e630db97a1b6169537cefa55aacc870f84333120f43e02831968b13a438106746b000fe168ad10007e84608c001c1383708892001feedbe09c3a08f0ce150900039e, 0x3c00200abe273bd5d93eb7fd0337b73085103797f311f0d8d2a43fe7bbe7972ad5668647b1e4447cdb9a41b820dfdb8de214e96e3b62c200b6293c88001bccac5018ec001fc25b4b6003946ef14e29c006f16e2dc400139, 0x13d5a81d800ddc6ec4f00042c7eb78eeede61553dabd86b071a613b84fbd49cbea13c0ec50992725d047c9fc431026128f7076003949fa142d3213be003cfe8483d6071334caab484a284001fa140fe01d81e0750de0c197, 0x435bd77d139492949f56f75700ea536fc1202840003b2744ec2bf2ce71006137437220ec003a07c1975e23b2cfee61d1baecb2e6f513d57b04e77a93b8d702d5f4019101541dc354a9015989d4de89ea0695ddf456d7f1cf, 0x31411ad695a001bbb7898a3140005002704e003946ef1642c8003ce7abba9d56eb746d318b40c57c64ba2c36dec6ef9dbeb4a9cf09cb31dfe9e49d768de886168e1a3f80010b2f0376001f9f48143d1f98c1c324001f013b, 0xd99b29cc23fcbf9b1edbce848f55d7659737b738770ce15126089e5076d335172c3f9033a02be39227ba1c1ddedced2a73c6627537fa79ad9cf780f68de86c06f8c8216924ad2189c357a0a3e98682c987827ba55be3b9ee, 0x7b6f3a123d575d965cdedce1dc33854498227941db4c75bbac9d13bdea56850bea85fd3ba9c0c4a9bebb42be55aaccf222f205d223b74114e395bfb71bc45680013bdebc61ab821740f832ebc474ae55d967ff00e8f45397, 0xe15126089e5076d30ad139dea4ec50beb3f90337babee04fccbb7378380ec0042f14228400055e582849d41c273014706f5de9be5fc95d7d8284007186ae085d03e0cbaf11d2b957659ffc03a3d14e5f666ca7308ff2fe6c, 0xea7d23a7731e82951bfb7155aacef795a0004eda640c57cf83a07433b027a0ef3b4a8cf8ea56f14200010ba07c1975e23577659ff8c397d98e61d2b95747a29edecaf008ff2fe6c7aaf3a123ad75dbaf51659737b738770c, 0x1bbb79140280001a615ae581561797657d09fa68e0e7a378624258146546f0007e7d23a3f4e8389509da1a55aacf7aef91f3bedbfb71bde5d80034c818af8ad3ebe5bbdb7bc367e7d14ad0006990315f3a02724e850bea, 0xca9965cd8de3f880f9c46b8024ea1313be86e441d800ca902c2bc884060039605581615e1ac01273cba02ef54a9bd09db313a831968a7a81b0ccae8c4df3beb8090e2b689040cf55fc500ad1cf13d578fe000de5bc10195a, 0xc715e50727b001bf50720e000f88be97d000fe1f115f2be0037832e4e0003771c738e003776f2294528002164e080c00021740f138c3e0cbad5dd2bb272b9fdd1b97f01a2b666ca730f601df09d5f12608e6779d9b1d36a2, 0x79cf833665d730af40037f043cc41db744a8acd56df07b10786f8c385bcd61b3c679bb5f84e5d892e6208e675fef39c45f34078c80a27b72f97b29ba5744f1f4927b0000ef559bd8d2528e3daa40d6e981a70aba4f8af97d, 0xcf2cb800731ded0db97a545660edba0216feab6f83d81189ed5eb2e7319b1e0bd579d091fef04823c2b8670edb8f8df26e54f60001083be399eb2965de37a2d783a4db4e9de668065c0033f68a76cbc00070989304733aff, 0x1bf520a41001bce7946b001bccac50f8d2003771d03a00037e9542a8001fc2f85f000379cf4812001ee3dbdcefe8007317aee05e567fc637c36b3a7553acaf9966315531eb0007f0598b300074aec9cfe7fca4f05d6b98, 0x4597ccaa00079ae9f4622a000f71f26d64ee8b2f9bcd74fa30e80005e0ee763eca78ebac9ced97f4e7f6b297783b49e7eeddc2eacf01377c84d3484093b9b9b5e2f82a87429a4698d6b3d152412084867d154001ca082104, 0xcbb9e77686577d9933f2240de8ba4222a000e95cfbc175bbb5df3abcfc740001397d7cc77b436e5e9515983b6e9be47c41edf40853decad8e25575e5eca6f1d973d62a9a2caa000d8fb29e3f35772550e86e77c68ab6ba77, 0x76dd37d219e6b05cca4253fb0d21f25486008559954d97b304ae5eca6f1ce822ad16ee762be326677120b9f7c0f6f6bed94ee8b2f9954000f0679eecddaf3d20800077b2f66095cbd94ce813b042f5de567f73ee9de93c1, 0x4364ec9d6f91f107b9af2fdf48661f0dd32037dfa9fddf895010a2a7a4f61c0e80d959fdd6baa55ac634fdf065c7b92f5aa294826dc539300f580039ec0ccb800653cc6eab821fbe3c9ec0013b2744e5f5f31ded0db97c3d, 0x77ae48c939044439d91d09bda09ca9a625d3ae34800077ae734c0184dcc77b436e5e86f7d21987c4ec9d6f91f107810bc177dbb376a7b18cc25eb68b75ba03bee7fca4e5deb000076f05df6eddd900613374e63bda1b03c, 0x79539dca9c325d3acaa000ddc70ce18006130058c32e5a297b4c48814d3d91013e8840aafed4f6a8500c05a2b70825aa0007c4d51aa000dfaf8910220000e7ae048800085961ac30000ee34e5eca674234800042f8357e5d, 0xdf486797c3de6b05cca4253fbbe47c41e87c374c80df1870b41e3f58685d380efc4a90c01d8216e85535c6b937a46734bd673ef832eeaf8d3a2d153cb7b0e073fea655b092f83ce4c47bb3663172819561e63c9ed5340128, 0x4c471aa5c69001bce7648c001aedcfaff7a6ef9e36ecddbad97d93859af5a8c0d68d2003946f01ac3580039ec1ef58006bb07625765a2a73ef4ddf3d2ddad50003cb795ad915000e71006137317224ec9d1397d7bda1b21b, 0x80309b98b912764e89cbebded0d90def9e5fbe90cc3e1bbc04aa6bb2330f79ac1737a0f07c41e32037dfa9948685d2129fd4a8084633096a9a03666ca7b0ab73fb1865cb452f69fe3d220fd8a68d2f81e5eb659a4c29748c, 0x7a79ff766ed74ebeda3138754f4b4ff1ed947ed7fbc6da92dc6c11d9ce720e1d741b00039411d23a001f5ef69d74c8b74b70004e5f03ca261b33654eb7b0f2d569c63ab52f6ca623dcbcca7cfd9220037e94f29e0001df38, 0x1b000329e806a87200003be71006137317224ec9d1397d7bda1b21bdf3cbf7d21987c37780954d764661ef3582e6f4ca4253fa6421a0f883c95010c69cbd94e48b9f77c36340ead7a5bb775ba9e08a706c00073ea5c9cbd8, 0x1aec1d8217659ff2946972f97b333a5730e7f40bbe75aebb76bb2001b3365398ca997de33a6e12bfe24c118d20002bbea51ed31fb74ecb89514e0002c23089cbf1eb7cb06c40c69830800154042360e43b2cfef61ebead, 0x5d6cc9f2b8c6c2a4268f1e3f798e6c9649d97345bce92973c8f7206a7052c006f32b142e79000dfa52ca5800de73a674800196c626f4ec000b8e00c26e630db0d8cb63148742699c5eb5e6c8007f0b5d6b8005a2c4f0dcd1, 0x4bc590086929d8255995cdccca0e55c8804736400154764b8c1debb1b1a2ddb2f0e71006137317224ec9d1397d7bda1b21bdf3cbf7d21987c3778091987bcd60b9bd0783e20f1901befd4ca4342e90952a021d03b2f62895, 0xe63bda1b72f4a886c9d93adf23e20f6fa4330fa766c855a0f37e5cd66e8273f86f45d2fec50179e8000fd21602e05c002eb66586e760005c7006137317224ec9d1397d7bda1b72f437be90cc3edf23e20f03cdf895010ad1, 0xd259ff290957319986a8005c700613731ded0db97a1bdf48661f13b275be47c41e4a93b3646929e829cf4a90ca835668ac3a02cb9008d5000e7ac0d010000f37e0d566e8267d67f02e1be4b8d5001bcb779e93d200200c26, 0xde8b8a594b0004ec10e5eccd9edd3e5d0ca8924214b0000ec6c154765a2d7873880309b98b912764e89cbebded0d90def9e5fbe90cc3e1bbc075d91987bcd60b9bd0783e20f1901befd4ca4342e90c01094b9b235589b18, 0xdf89521803b765a2d783b61abb33656c46feab5f24d17344077338c56f7dc464ec9e8c6037cd997e9786a8000439ff29699730e6b334f4000b4589cd99d80006330965d364006ef56eadc00021ccce50a5e7fca4e6268800, 0x1ab94f4068812a653be822ca4088006cbd90ab5bfe8b5c6ed9b0a90d80e6b73ee5718adef3194000360aa6bbe71006137317224ec9d1397d7bda1b03c437be47c41ee5f0f79aefa4330f86e9901befd60b9948685d2129fd, 0x4394b3ff3157c0ef5d8d5ca7999d93985c7a0756b61520f5f45bb6d8af955cb8cbd836000397d99b2a34bd86feab745bb6d88e2dcd5f5203b995b8d50000ec10f3880309b98b912764e89cbebded0db97c3d4a85535d8d8, 0x782ef9d6eed9a20001db7404394b3ff31cbd94ce82e33fb0c3666ab7b19a745c30000f5de668b773a39cc391daf0c1cfa97783b473ce6c79ef1b64430001b5f98b877f57cf6ca2c860001e3ba2d24e4400361521790fe800, 0xb6f67503d0b000280430860000ec10e53d0025765ec76feab6f75f0cd2f5f45c30001cc55f03b0439ff290d86e8a8e18397d01b33656ab7b0e6334e8b6c779268b9f7c0a32f9cf4710af46c000d95b311fc24cd8f3a7a000, 0xa4eab6f7430000131bfc97d8e90a9380010c90a4bd0f0004e77aa19ed03107b0d8e62af810d0bd98ac1ec381be142c00139dea8677d230efcb8f7e73157c085c03d7be0ac05aecb12a2192165e92d13dd3bc762a29c72eb2, 0xbe0da6faab93efb9ed839a29599aa5b9430798eae000dddbc4c1983001bf4fb9f70004ef7b88b48d25ea0000e5e9509cef5e5dcd10cf681883d86c77edf40e77e731277bdd5f03b6e8a8e1807246142f45e69d5743f65ec7, 0xefcb8c1db8b6a9979e539f7a4efb76eeb7a6ea740b8b000af9fa40ce5e9506c6fa4601cb5df7ee621521693bdee0ec10e8ba1eedb65ec7d8149d56d40d535714b5f5716e3373b8b000af9fa40ce5e9515683bd76edb98821, 0x47f606e0000efcb8eb658114ea4189581001df971de7b02c56c0800b7034904d06b3a410c1d0c9d653ac0800de65628650c000d8472b12ad8000f6206b89570006f2dde7b0f60000c479242527001aed5f3f4819cbd2a0d8, 0x74f98f2ee7b615cc42a42defc1cb7b93b0cb210f3d5cb80bfde5ed74914309766779db51df2e3ad8f6156b7f7f3bd39aafea17710c1b1fa96528e3da3ab6c54b032ebc2b3d8f80073d84af080073d56ead800d99b2956b7f, 0x25d99de76d463ea6ae2b1163a9c1a463ebf2db18f800de2db1b6000ddea694d00007608a0585757d031fa730803cbe1f939deaffa1440d433beb9b413861aed2a72ee680e77e7681883d9c5eccd95999ca0211b04651865e, 0x57cfd20672f4a9cbb9a730802ffa1443f4320e77e7681883da06efae6d04e1838bd99b29bf8d84601c81debb233df971bfce621521693bdee0872f66674ee532ee63cf6195854843cf572b65c0daebfd243cb70f4305d8d7, 0xe5f0fd0cf68e60ffa1440ddf5cda09c30d764652a72ee683107b0d8efdcc41cefc0a90b49def70421c91838bd99b29bfaada4f97b3331f74ee5345e5dcc79eddb065615b12423dc3cebfeae23fb02c7c000220ae4e77ac0b, 0x81a9537e1a4364b49f84a8618c7c0072d1b06500003b04502c2babe8024e6063f4debcbf983fe4a90fe1440de5c8679a6faed1cd8620f6826363bf430d76c7f29e80d107204a9941b00001d8220ae4e77ac0b57d03200bf4, 0x699d3b2b74f4a9d0556ab3520dfdb8b66bc43080001d7c0e7d4b939deafd8ca13b7e6155f3f5f839bd17e27a18cfa39ef012702068f348000f81d03c3cffdf97181d60ea709cef57ec4edf99940aaf9e17c35de89eb973f9, 0xefcb8f8f1fb73ef04ff1c278cc1dd266c7d5d4fa7ea2e9dd054e2546fed9b312ad566a41b8de263e001f03a073e585e1e7fd00e9fbf2e33fc7fde0eabd988fddf1c2cd9b57763a4728eab510c260ec7f3134851e15df5194, 0x51a00049851716f600039ebbee2c001fa0a2144000a013626c006fd4a29440013a5eefd15f13bec9d9f7af7eebbd7ba1f3bde90579e0c65abbe77f90fe02d2040b66000e7a89348000a3c9d13bec9d9da66f57c0e81e1e7f, 0xbf0c7c00728de23cc798002744ef7aa8f5eefd15f765ec9d9da63aa74fdf80ebe073ea5df5753ea3e1ba7f4eed1d04f225199dd512a735df9cca0c0621370a39b49091cd95acbfb53840944ea289b081d20c151bb6a58bd8, 0x783bb376baa7879ffbf2e33fce9c0ea97274a3c9df645efbd7b3bf4698afbb2b1f6ccfaba9f51f0dd3e0328de9dda3a09e44a333baa678cd895062f35df8ea13ba2c8301884de8ed45cda483df7b2e91fd902db9134798c1, 0x7c1df9719fe73ea5f3c66c750f1b476a27bef65d26dc2f0890ed5052ac856b9956001bf50aa15001bbb791562ac00379958a0b414001397edcfdf9ef5276fc7bf72d7d6ff80ff30851bf07c072df349d18430000f81d039f, 0x754f0f3ff7e5c67f9d381d52ec7c9cef57edcfc9dbf3ebf0c02abe785f0737a2fc4f5cb9fc8c681afa12a6fc36437f9ef01ed0fc00fc13270207a6219a3cbf8d215661951169310d44f7dd2177db45580039eab0f7c006ec, 0x740f0d3eeb45006f6a5d12000fc60634c7d7bd61403c437dc9fac1e7f837e85800272377adb1f0004e77af2c7d7bdba321bdf3cbf7d21987c37780b4ce610f79ac1778608b5c926394464dece71ba001f03a073ef07766ed, 0xdf50f493776072acc7c138e6add21f425a1707a0bb095f6318ba1ca65c97a440a6a3d44aac0650c79e289000e58fc6063ef7d60e79ac17dea4edfb3e0740f0f3ff7e5c6e9125091d44b31b0a24b6f940671bd9cf5600072c, 0x7250787b8df473cd612eb9d68f995994574875a62c7eca0a9ccd280a843080039ea85508003e0740e7de0bd0dd9bb5d53c3cfee9cb0f7e03aa5c9cb1fdeafc7ad93be59d7df5c0c6980f1f7a1b631dc600f74eebbf12a6f9, 0x93cbed1c945c27ad23f10325e758ab33a332001f11992ac001f03a07879fcb0e8074fdf971b9f3fc7fc613d02ad4489d13bec8bdfb66f570bcb005bbf4a815df562669886bad07fdf909f7cefa70c0e0438f9487c05fdc9e, 0xe5802c2bbeac4cd310d349df909f7cefa07021c7ca4387d07984999d768e43e49e3320009c93a01789b7e3bfe5815df576470ad32138f9725cd5f302003a31bad3867f637f80af7276f81d03c3cffa01d3b9f52ef043feec, 0x68076b2a3df6191f8000c2d94587403e0740f0cccef57e3d6c9df2c274fae065126980f1f7ebbee3dd37e11987a4981cf3582e728dece7332001f03a07879ffbf2e373e30b653d02e5b275316103a4e49d13bec8bdfb6385, 0x7cf0737a2fc4f5cb9fc8c681afa12a433df86c86ff3de03da1573f003f04c9c081e994728f2fe4486923f3c15c2753763aae3c7ed7fd12ba4c06542d2621a89efba42efb69880007c4c05808001607b27b512000f835b3a8, 0xf0d33b7e06213b24214359e9d0fd2a755740f055987fdd91f946dd2cd89fd5b389717478003e24fe9fc007687864ef7a8cf410c9243c4b2051f8003e0efcb8dcfbd02e5a01d381d52ee837abf6e7e4edf53f3ebf0c3ad055, 0x73fa01d38c2d4db2b64bd02e466588139274a3c9df645eed9ba9f677e8faba8abee9d057b2c3fe82cce8f6add6cf4dd46ecca8a346100003ba0147b66274bddfa13bec9d9fa8abe82bd539940de6cfedf039f52e79129bea, 0x6991c09d13ba0fbd5f5471e9c1fc4542f4a90ffa9c0c566ab41c76898631461000d72f0c6c72c0ab02c2bc35273d2b974055c26677aa54de875198a7ac3f87619a19189da14680042cbb8cc8002c2f81d03c3cffdf97181d, 0x51a94c4ec90512d663f2eeb696e9812ee000e81cfcae91cef9770007c0e81e1e7fefc30b45bb973ef040eee1daaf79cd6c251a00365aad6ff7b8b08007c0e81e1e7fefcb8c0eb9f2c23084abd2d925c9df3d0d77ae765a8d, 0xc5d4da674fe83da07baf77e83177d1e4e9c9509dbe0740f0f3ff7e185a2ddcb9f782a5f649615dda39d466c51b9712989d920274003e0740f0f3ff7e5c7b24ff01ddf818b7d1e4e9c9503faf7276e7de0a9778cab5bfe6c, 0x3a4e947bea0aebdf96f537e9d39a66faed0afbaaf864a90ffa79e418a3dfb2f5499cacfa0f32df8dc606c280c5cd9fd89d12ba01d3b65d68e92f1e505282acf4ea2d3967836a338945848009d001bccac50a2c20000eefc, 0x7879ffbf0c2d179a75cbb95c6075d3c30d68155f3ba4839bd32827ae5cfe46340d7d09537e1b2e7bc07b41d47e007c40f4c432bf84f55f5a432cad6a2d39375689139ea58510a21000f81d03c3cffdf86168bcd3ae5dcae3, 0x3c8251f58372ba2740001d7c007f7e062128b304a000272fc77ab02818fbd0cc3f6040009cef5276075f039f0aaf9fa5ef44f4bf1798c67d1cf78092d2702068c302000ee74ebe4735b097700013a4e5fb3f3dea4edf03a0, 0x74e76746895645b2510e5fd6ac31d23dfd46c34d64a83b2001d43c6d02884003e0740f0f3ff7e185a2dcf89d7814244e8007c0e81e1e7fefc30b4581dcd22749cef57ec4edf9a21d0da01d2095d68bb9d428ddb2c0b7d24c, 0xd16ee21109d03a155f3c2f839bd13d72e5c0fe46340d7d09537e73de03da1f811b10256e8b2fe34876546e87ca8e91866da680769ef9d9001df971ba85a46b32fd4451a0000e9a47c0e7dd03c07879ffbf0c2d16ee2112e3, 0x3fcc346c0d8509521f8c4eedbf1f973112a3e1b98544321883dec9df30b4ff2214707935ac87749a1c39a903b52e8bf9606875e0ec8007d44e77a93b5c71b6421403b4001f5139dea4efafbf37c0e7dd03c07879ffbf0c2, 0xdf4afbc374f4a88ecf2765ea933ba0f32df90a03107e912d6510ba856ce272a38b5127640077ecbfad54e3a4d0e8840009d7c0e7dd03c07879ffbf0c2d16ee2116ba5c6075f53f3272afb7a9d9e5afae1840c7fcfbfba775, 0xceaa709cef57ec4edf9b02df4791260947d60dcae894000075ef39ad84ad80001d7c0ea32a2217344077337651a00373ee56ec8840009d7c0e81e1e7fefc30b4581d73ef01dc4223b3bddfb139274a3c2b93bea6fd1a674e, 0x5a4461a455f354395044079ec5fd009e8a6a764006bad76b7c9880003a3189c93aec8f817b131842274003e0740f0f3ff7e185a2d7181d73ea5c4e9d9d76ef9db28dcbfad9d3e88d014544aab6dcfb974db99749b536cba9, 0x384257641d90002539ff002724ebb1dd9de9cb39c34c818afba1c15df20757bf3be79bff8088113bbe90c27c81a37e0a4284a831ba0764ed3cf9f03a07879ffbf0c2d16b8dcfeb6db4f01dc1bf74908b43e50d744c56b1ac, 0x790cb76d56f3b0930006a3d11a0329bc4786f5dcbe8bca597734ba4799ad126000129cff80139275d8eecef4e59ce1a640c57dd0e0aef903abdf9df3cdffc044089d7c0e81e1e7f6cddf86168b3b2ea340e88d46ee1d268d, 0xe77d0f9e415dffbe78088113a765e0bb94f2ea36d6d5748f03436691280012669d7709e400653d00255e23c3e59bd9f5b4c819cef9e6ffe7a3213cef47f2fd49c93ae809534424c64e7017768b3995ad9b6cb852e7df03ca, 0x13894a53b02001cb3b613aebf6109cf46df8fac1e2f6001b9f7339a3b20004ef5b2724e82ba1a13a00396700ed8fc09d21b273bd44e8007c0e81e1e7fefc30b4581d73e25396700e7fce09cb4c274d9a062f7bb3d8d5f6f4, 0xda8adb73be35edd6c9c93a7d415c9daf707486b7e6fa13825d2924e94ee24003a073ef0284b40000f81d03c3cffdf86168b772e7de089403bbb770b9a7c9b997b75b2724e9f505707486b7e6fa12e93981310000bdc9da97, 0x21fc061f39283c3dc97b09e6a31ba84257cc080eb3d7c26f793a2d0b8ed20532d0000f017debbdd8f05ef000272fa82bf4eeb4efdc370120468d9d3d7000f81d03c3cffdf86168bcd2ee5cfbc11280754be80d0c255d26b4, 0x4a90f7bb0391223e1252b3e6adc61f50b83d05d848c62e8cba766838e097b515b76c20f0002069440aa380007c0e81e1e7f7499404a77e03ae7d4bf5b2724e9f5057ec9db01d34ce9c869a480b77fd6b7e74fdf2e181c0f9, 0x12fbe61f3021f2c277639283cbef9a8c67cc08309ad0748d893eb49001a1b513aa5a0001f03a073ef044a3c3cffdf86168b5c607734eb9712e9f6d6d5748b439676c6cdd7c9cf46deafada603c436c61f7f30eebbf37cefa, 0xdeafdbadbf0e58bd9a63ef433bb3b8f745a10f499ba4e6bad20bba73b9a0177241078001f03a07879ffbf0c2d16075dc9d97c6c41a003c7519a5cfbc1128a5c9df64ed893b7ab85e97cb005939816fcfa43bf698869a4a18, 0xedfbf01e3e0740f0f3ff7e185a2d7181d73ea5f5dbb651a7672feb674fa034409556da6f72ba47329f76a3627539d5208001280f37d09d078001f03a07879ffbf0c2d16075dc9d97c6c41a003c7519a5cfbc1128d249d139, 0x7ae2700013b7c625d274a75a00004a76fdf9d6c9c89ddf5d4ddf80b0aefa89d055847be470f4f1f2e4b9abe60400760f0c60710f98483c7c0e81e1e7fefc30b45ae373e905e03b864d08a8a931d0f82dd23624fa90400094, 0x3d1459660631220004a76fdf82777d6f9078f81d03c3cffdf86168b03ae7d4bf5b03fd4c9c8e10aa02ddf93a7d415fa7c23071d687cc3e70ce4a0f309e03cd4633e6040905df09c4a5aec98ad064d82d46eb57484bceb650, 0x12ae9f468910002500e89ce59dbf7e76ce00fc1f789ddf5be470ef54330f98493a699dc47c41e18ddd612d0b7d695200f5f078f81d03c3cffdf86168b5c6e7ddf2f6d764c546bb8237ad5d224a123a1f2869b520c62440a6, 0xed8fc09d34c7de387b8f75deb0f47c776433cd60f43e82e31984974123aeddb28dd6ce9d9fe807ac25579ab6db3a6dd203c0002444a76fdf80f1f03a07879ffbf0c2d16b8c0eb9f780ee2116eda2bbaf40e8779ce93646d3, 0x74ef33400c2000271f03a07862532903cd6af25d267e138001f03a07862532903c750f374089c0000f00eb97123b31e6b98cbe2500003c7c0f25cb27d1220000ebe0740f0f3ff7e185a2c4a76fdf82741e6f9df427396700, 0x78af81d077ed16d033489cd68e9de66801380004a03c78bdfb45be0740d0334bc97499f84e000078f15f03a0786e7c4a652efc273458c2780ee2110940000f00ebe0740f0f5dbb6185949cbead79ae632f8c20000f146eb6, 0x5ebb65d089cd1c308978005eaa5de0ed1cd99e5e7bc6d8e308003c47302534089c000f15cc68bd1cee44a000cfd941cb0910019eb2971a786f101e0007c0e7dd03c303a0f04a3c1139949cb891d98f35cc66c03a0004a03c, 0x2761ffc349499c1c37e241001dfb8d67acd6e95cfba09a2f05e1eedcfeeac489d60000ef5a03d3a07400001d78ae7dd02977839a84892fd16eaf76bc032c4bc0001dcb6e7d4be6a72ce81e2bb9681aaf5a397ca674171b91, 0xde9be570ad321c46e90a8d000075a6057273bd49dc0beccf0dfcef486ef9e02bf47dfcd20e0594a8dd13baa34597cd25000e9fcc52085786bd1fb2405eb3bd37e3f9482003a7bc385fcb7a9c0c273beba093a7d48ed17ef8, 0x127d383775a64cc5ba8f4f77f0f92a4941f2e191639283dc05fdcc8e6bd40812b34ca2c5f32b604068ca361788459011d4f5a00037e94628c0035c6b7786ad8003c3482d302b939dea4efafa4adf807df58370aaf9caec35, 0x7e02749cb4c66efbf7cefadeafc7b8f754a886798c3d1f0e211643e6e942ef9ab353cadb525f9646cff2329e001bc5bdb3f000ef5e7ea76200000ebc3e359e946f6feb7d737e139df3be80f93a7d415c70f6b45a8609d87f, 0x787cff9c1396984ea06740eba700bbf3b4a8c9cbc56f6f60000ebc3cb7c6b3d3963a024497ba5db4e576c1d65a1cb14f73fe704e5a613a819d03ae9c02efced2a3272f15bda480003bc039623f7a8c43753c3edfdb37e13a, 0x76a519196e588526c30060001bf51923200007765a3f25ee99e19d0e59c01bdf6fed8a7b7e13a7e19ac4e939698cddf7bc7df5bd7b8f75d648661eb8887dcd5ba32382f927231ae61a61eb2a9e001bbb7898730e0000ef2c, 0xdeb0d49cc2f7d5d4e0607fdf5e191da4299d2737e0867120000e901787c6b3d76feb7d737e139df3be80f93a7d415c70f6b45a4ec3f893e9c1bbad751e9eefd2a4941f2e191639283dc05fdcc8e6bd40812b3162f995b1a3, 0x73baf74ba9e0c0e25a624a0af02f7e139eadbd5f5837276155f395d839bd37c85a5c29e9d211b74efa08ed2953c003a5139786b808dd2e74e00365ecc5d6e900074fe62e249d41ce8f017acef4df8fe5c4800e9fcc49df64]
private def sub_c_0_2 : List Nat := [0xed68b49d87fe9c1bbad32667bd47a78554a92507cab355a8c5c941eba72edbff5056429efb1611e43c800728de23c879000de48c518800d99b2de3b89000075e2e8b25ee99a4e5be359e9cb1d01228fdcbe5a731b2f473d9, 0x787dbfb66fc274275f8139df3be9a63efdea46d0cf71ee9dd61f43d710cef9ab7482f9255931c63a6dcd9d77638003771b33660009cbb12186ba6f2b2000075da389787a2ce8347edfd6fae6fc273be77d01f274fa82b8e1, 0xdb3b69c4b98cd8f05eaa9e9e8f1f643ce8483c80001dd5fb39de29e000075e2e8b692f0f2df1acf4e58e809125ee994f2f5d5fb61c4b98cb4e5f6568de12e6a24c1120399c7972c639cff9c1391424e879000e01cb1de3b4, 0x13afc09cef9df4d3185befdea867b8c3e1f0ceda341e18cbcd7de0d7620039673fe704e7b4b4c275033a075d57c278e4f3be869520ab313a9beab4a18750001e2e8b72ef1f2d6c875d0918e000cb6f1745f1acf4e59e18f2, 0x7ecfcdf8ef5e5afae063feee9dd40ff2f8503137e2540a8acd56c406e2dfef73cc0000749d28f7d415c9daf7cadd395c6fa87e9212883894dbf0492b8001d6fae139df215fb5f5a0aa5d9e4800713cb3803a8edfdb37e13a, 0xc01288000a005a0b4001a434b9f24800042cb516a00073d55644800786f13bf71acf4e8010e8c774eef73c717379432dba38e20033fe8c76f1c400436e63d8c9d761273bd1fcefceb3cffa3470001bd46e15be60f3400139, 0x94e001e2bc4efdc6b3d3a0ee61579ef71e5815e058c78503d61d768272f34acf35880fa61ac05de9cb92a747e951c206b38607a3a44ba65a8690d299b9219c9cb3a5d98e936592578e0b76cc7c74605048ea1a46119690e5, 0x78af13bf71acf4e83b9855e7bdc79605781631e140f5875da09cbcd2b3cd6203e986b0177a72e4a9d1fa547081b28ab519b39c73e44eccd1c3298602372ce996a67cce2b1c633a302944448ca71963942360094400382655, 0xe8fd2a3840dad466ce71cf913b306520161808dcb67c58f42448e5b74742400014ee7cb02b85586b0177a0c68e3dc79ec0b18f034e73c5043da09cbcd2b3cd6140f5880fa77aa3a08d3db2391830faddda101d7ee6a84800, 0xcf5dc42b8c781bda09cbcd2b2c0e44c9072db2f66125336694d23a08503d61d6f543224672ba3231ac595bc7add9cb6c177a1400238ca278af13bf71acf4e83b9855e7bdc79605781631e140f5875da09cbcd2b30d797254, 0x9f945abf1182f9ade8f3b47784073ce6c79edf9d33dddd9a575eca4902ead382122f7934bd800dfa8490900012aff73b29779fbaa8f000dddbc4be17c000e7acbd16001cf7b985586bd1fa5470e5902f97254670f13bf71a, 0x73d8e9bf000789dfb8d67a741dcc2af3dee3cb02bc0b18f0a07ac3aed04e5e6959e6b101f4c3580bbd397254e8fd2a3876381bbd410c7178b28a84b38418c0e4493f348694cdc9072db31d26cb24a0b63e0140ed4291d046, 0x7d30d602ef4e5c953a3f4a8e1d8e06ef567083181c8927e690d299b921c61cb50ad98e936592505b1f03b0466fc100be1e5a3ced1de679cd8f3dd33dddd996b4aca4902eac3c10e5a655647cfad2e8a43b00073d23e47800, 0x81ae81e277ee359e8bde7f78b2883b56a336738e7c89d98c3011b96cf8b1c3c187c8e11848e5b7461d8006a57684075fb9a0f0001e277e2f79fe513c5e359e9d07730abcf7b8f2c0af02c63c281eb0ebb413979a5679ac40, 0x639b2a7a3ab75dbaf2d3bd56cec5e4ab8273bd5fb13b7e6f302ac2f7cf0d77a72e7f29e92a6fc81afa0ea01f1bfc046e4190ec278bd800ee61579ef71e5815e058c78503d61d768272f34acf35880fa61af2e4a9d1fa5470, 0x8809ddb8df2570001fb3f3dea4ede285585ef9e1aef4e5cfe53d254df9034ea01f7e07386f8dc6715aa0c89e570001ea3cfda266c003c5d1796dcb1d025fb676d3897319b0bdbbc79da94bd800712f55cc3c5d16e9448eea, 0xe7a6dc81000e7a6abb10000480a6ba6fc001fc0a0024048002b8274a3df50575eefdb2b74e698fd3b4254e9e3dc62a2c567d053bb71be4ae000139deafc5fb3f3571cb5f5c0c7fddd3ba81f7df0a0626fc4a8151162b3, 0x25ee99cc65a3acc41e36a47a9ba9de6ec75af1764091571dbfadf5cdf84e77cefa274fa82b8e1ed68b50c764e9c1bba785577fd6a1f0f970ccc9c941ee03cd5b8b835d63dc813e6c61918d1b7e1a2819d8c4e36e42a40ab8, 0x4a9054bc1d4df55b90c2b80000778072c72c8fdcbf6fed9bf09d3f013a4e5a63377dfbe77d6f57e3dc7baa5443289398c3d1f08b159c3e4eedc685c1ebe7db59442dc8d6eda7a0eb38d3c003e269ed3c0065b72c7411fb97, 0x16e00379ce39440039673fe704e7b4b4c275033a075d57c5dc4f73be869520a9783a9beab721869e0000ee5b72c8fdcb92f74c741e2b9878d96b646a474a758cdab8e58d3f9ff38273da5a613a819d03aeabe2ee27b9df43, 0x17cb7d218cb6e5b236496a2cf507ddab387a0d700003a8fc97ba63a0f179670069fdbfb66fc274fc04e939698cddf7ef9df5bd5f8f71803dd3baa54433cc61e8f82188b159f354eedc685c17be66b9945d0c8c2dcc3ca2, 0x273be77d01f274fa82b9291c28b50c753277d9049f4e0ddd47a7c3e77e9507cbb36648b159b9283dc079aa776e2e907bbe60406b868b23a55ac5bf2da71332335bbb7a8b7590e2506684a4d321000280198330008596d2da, 0xdf89502a22c5671013bb71be52900042fe5b2680013a51efa82baf77ed95ba734c7e9da12a74f1ee315162b3e829ddb8df27760000ebc5d17c6b3d091cb6e587917b5704bdd368e7b3af45b901d968fdcb9d0edfd6fae6fc, 0x642001e2e8be359e87917b25ee995c68e7b3af72db961222dd90bbb273bd5fb13b7e726a520557cf0d77a72e7f29e92a6fc81afa0ea01f1bfc046e4190ec2785b8007764e64d3f67e6fc77abeb818ffbba77503efbe140c4, 0xdebcf77cbed4845711c6fcea62183dc9c9aa00365939deafc5fb73f9344edf9bbb7d6ff80ff30851bf07c0860f7be52123893aeec0073f7ecfcf7a93b935b2c2abe786bbd13d3a45befa39ef0124a46294bbb001c10fdf1f, 0x9aac8f5bf209aa0020e435277d75936f5ea70be6a80078aeec9d28f277d917bef5ecefd15f7659aa3237cc15e65d51dd800277d93b3b4c5eefd37aecb851354948f983bd3f9df5ee79bd37fba45bfc06949189aa0020693b, 0x16efe6a9291c295205beae9ee19162181263e780c3e7250787bb324eee93a82dfa5447058cc835c120d70003f4120240000abdc79675a7e602ef8efc070d3213bf6e8f0710d42387cecf808f7869be47cb92e6b05cbaefa, 0x16ead8f2f043f7c7990bbbedfbf04eef9df46b89c8e0deafdbadf71277cb07c3f0eebbee0f3377de867bb735748b7e1f4176465d30f0b70000772db9647eeefb7efc13bbeb7cecb72e4bde293a277d917bf6cdeae17a5f2c, 0x13bbe77d3c9e59c03b613a7e04e4703efdeafafb8f7587a8910c8631f1ddb9ab7187d07a0bb3b2e8eecba00074ce232d64918c8195f9ae6fceec0039eb066b80001d7aaef36717b0003c9e2e8bcb7c6b3d3963a05ed1fab8, 0x74d969cbeca2e8ea1dd93a51efa82baf77ed95ba734c1bcfd3b4254e9ea90628f7563d05b8b83bdc2dc003a8272f337abf69341549dbf386af9f976f44a8fe53d1d4df9035f401f1bfc046e4190ec279dd80074b96fb7efc, 0x4e062f114435ba03011e0d792000c518b5ea62c006d85eaea1a3ba8000075e23c3cbaf1755b9772394ddd800d91b29e3974000f71d28f21e4001eeba6d3a3c80012f78b96f45f1acf4e58790b75ebb63573a5712e60bde6c, 0x3fabcf1969d5bee8b423a8000077b7efc13bbeb7cbc3cbbb617a92fcb7d6c0f9391c3d4c9d3ea0afd3c05bbfedc1fc49f4e071d699eb261f2e192a43edf707b80bfb566ab79ab71707d41799021ef321f35bac922f0101a3, 0x2f79b1d400003bb617a8b725f96c793c4787975cb3897503c80001d25e2ddeeed87b85ef708f2788f0d71af578a5d384c11cceeedd476fdf82777cbc9e59c03b613aebefc09c8e07dfbd5f8f714a9cc47c43d567079ba388, 0x7980000ebc369f2902ac2f86b02c2d2e1e5cf312a34f001d1fa57632744e77a9d42f188b97bef06fcb0aec05df58850cbcc000f11e2e8b772b8f6cedacd8f70ba3c17aaef373bfd7c70476e70ae1dc31e4800078e63570f2, 0xdcf9b1f1bc17aaf3b6e3fde1d0478670a69e0000e92f788f0de4b4fedef337e75beb807c9cbea0ae1fc49f4eea295159a2c990d3c0001dedfbf04eef9787cb38076c274fc09c8e07dfbd5f8f714a9cc61eab3458dd1c45f3, 0x787dbf7e09ddf2f279676c275d7c9c91b1c04c3b88f883c4c579d2e9aa003b7efc13bbeb7cae378bd6c9c8e1ea6fa82bf4f0abd3bad0f94a9bed56a90706d86f43c9000f1745ae37880f1cc65b72cee5d434fd73a91dc3c6, 0x4336b28480003ad3217f2d819d4c9cefa274fa924093f0d38e676fc9f8001e1bf9de97677b93b0fd2851dce3001aeb5df2ce7fce09cb4c275033af75d57dbd3a1bf92629f179c15df8fb77cf0125a46296cdb0000775dbc4, 0xcb6e59e2bc45c6d3f5debad6b951d0af5db05d0ff4d59b73f02bc0b273bd49dd09df24c063c28e67d882d3a7de8d3c00139dea4ed24238a12155f395d86bbd206a7aa120009cef5ecddd3bac0c7e8ff8627308510a9c3b73, 0x69f36c978b775074285516db4e555c65a692740003dc74ba372d397a2c001e2ba6db3b6b363dc2e8e95eabce75da37753fd621c1208edde15c3b8650a0013575de5473ee81d5bc075dbb66d800cbf951d34d50000741e398, 0x25e0005b83ccffa31e18218e2ee9d03c49aae8dcee50dcee6c7900007996c5be7fd18f0c10c71774e6dd03c4dcf355ce8b700196c1e3963a1ab0978b7570f77473a65c6e87570f216e0036ceda712ae00065b078e5848b98, 0x7d415c70f53ec8267a7751e9e155dfa541f2add486fb83d305ad36118c04203b4f0007e84c899001dbf7e09ddf3cb38076c274fc09c8e07dfbd5f8f714a9cc61eab7520741b0dec69200378b8a3a0001edee73b2fe9dc65e, 0x7f21ec316f490ef9d0cbef87ee280013b818fc02a95d7270d5602c0000a709cef5277d7dfb3f3934b8f7cefa8e031d0cc0d8510fe150f87deb49860c479a69254159358564003e55c60f3b7b49df9d6fae01f273be77d13a, 0x783c848bc516ee8de22e3d16f6c97bdd772f972febbd74e604e3b8d59b95cb399cf6d3dd472ce7fce09cb4c275033a075d35877b9da545a4d12b43a8000a70ac9394707937abf17ed2696038a03efac1b95d7500009defc, 0x2b302e1a939e5dbd52a15de5e0deaa800ecd0339605551e5661a939e8fbd56052d0003c81e09c730f1745ae3750e81e1b4c85fcb606139274a73a075d359ced2a2d29b7b19dc6bb380c9eb050a000d31f29de6895a26d800, 0xe6095398f3ae5ca439a361ae6f955cb8cbd94280003c3b3b19f1bb8735a034cc32ae60014e139deafc5fb49a7e6564f255818effb9973d0aa3121ac32e5d0c800223277034aef747e8fb432efc9081b6ac000a5bcb02aa8f, 0x52ee83b634f3b3b19f1d84770e6a8ae80d33b79d534f00142bb676fdf83c81e09c78ba2d71ba873ea5dd0091772f95a7ebbdb8ee1e03a9dcbbb6c234f0003c81e09c730e5de2e8b5c6ea1d050aecd4b6aaf387e8fbd4e40b, 0x1e4e5d71ba8122f145bb98139b328576fdf82777cb4fe5815405f5bee24e470903eb44e9f53bf84fd93a73861f3c077dc1e24fcd5ad36118cf9a039cb2c8b2e7142120cd3c0050aedfbf07903c138e61cbbc5d16b8dd439f, 0x272d309d40ce81d74d61c0e7695169327ac0f24003c5d17dbf7e302e59db2c2302000e5de2e8b12ee5b666ca792c080075b272fa89d76fdf82777d665772f04ece787c69384bb0212e003666cad567f9a03c6cbf4280003c, 0x7f30339872fde9cc52a405567cd0feb71ae60017193bec8bdf7af677e84e7a9b4c57dd47aabeae9fd97aa1e4447d3bc307fe83cc92a43f99cd85b8c0d850a4159efce6cd643106d7f775a3f0a3b6f12865d73000f0f9ff38, 0xec9017972e1debbd12a3f94f431968ad23a9bf206c287d18130b81f1bfcf780f6860680864f4c8323d70ad12e6b0b9335d2604001fc2664cc003946f0192324003a077276571bc373e0f1e4d732756109cefcdeafc64d3eb, 0x1be6939ef01ed0af3a633882706440a1913d452aa0b040408ee91da54e1ac33ccd578001a78f2078ea171bc5d16e5e85396740e7f32bc1cf19b1a0680d72ee4ecbc3604e857f9fe3f7b238f573e5815617a8f86b0989cf4a, 0x3d351d1b800740ee4ecae373e4eac2139df8fc5fb3f90c50337a437495d897fef93f67938f06d4472121300003bae5cb39752e247960550170bd47c3584c4e7a3f6480bcb970ef5de8951fca7a18c7537e40d7d10cc0fbf0, 0x7839e1dce8e5799b3406b97862461313bec8bdf7af677e84e7a9b4c57dd47aabeaed1d3fb2c06ea8793a740ef0c1fc62f41e649521fcce6e3036142b3563bf39b3590c4feecb5db8fc5151b8a3ba54159610aadf1d8e29a7, 0x46e25d7b097000e81e2e8b5c6e5e85396ccaee74739f7839e336340d00af11bf3fe70dec9cb4c5fe4ea061fbec8bdfaf75d57dc7b7a73be86b446373c82bbff7cf0120642da4237000075cfba05c6f1745b97a14e5b32b40, 0x818fc49c93aed8f254e2bc000075e2e8b5c6e81cfe7c72d4285bebbcbcee5e0bbbcd8bd4613a1d1c3080001d73ea5dd03407819532fe79742ea7670b70003c9e2e8b5c6ea1d039f16e0f1cbb4fa14e5b32bb97827673c302, 0xdf24ef7a939698540d32c919a43c56104b940d8672083d1408668005c64ef7a9397d5bdda622c99006849b021ac412e9ac919c820a01a6a01508f434f000b8d9d42134c95d64836158c08001fa42c0680d0005c60f06c34c, 0x6043599eb3a6040020e4355664ef7a9397d41fd7ab4fdb3976f8efcdeed3213c26674c085c019990c080041c277bd49cb9f604f04778b8cd9509ad2596b6c08006f727624124cc89422e10414588754c11c26000b8d0d6fa, 0xe6bd4b7d21887d09a82a01a15565ad426000b8d009e8a6ea281b420301428005989140fe82800140f881f83f001c61041458e554c11c260010d60e21a277bd5d9f01cba4089cbea0feacf9adf1df8f9b7d6f95ead3f6c8cd, 0x87c9539600b277bd49cf4d69909f7c8f972507ba83eae6b7c77e3e632b0d212821ca7c61f0ebbd739932e9a3604cedd9f01204dc43fab35c7db9a7c2631469866e495928205650506c7a056000042f872e93bdebbe47cb92, 0x3c81e3a812e3084e3c5d16b8dd0340cbd991cb3bb5eaaf39605519bdc42bc0b86a4e7a3f6480bcbb7a2547f29e9696fc81afa1f801f1bfda3a641935951066800e59d69f9f47e9c2b066800cbc1561ac2f83886b7d218, 0x2300aa8a4771c611008c0769e0037830861000396055016af1a642feb509fadf5c7e7be7a70f94a9bed4335abacc0800055e58b8fb88578170d49cf47ec9017976f44a8fe53d2d2df9035f43f003e37fb474c8326b2a22bc, 0x231b44b800dcfb95ccbbb0000f0793a812e3084e39819bab1cb67b605aeb5dae3740f0c48b4c818af9f8f652724ebb22f7ed8a73a1f5ee81d760aef4e6a6b139ef9df4fe53e2df8088637e40d7dac221a0df37fc0704c14, 0x783c848bc55c7a2c4b8c273027066ebbd75ab1dc3c072d4573db0269fd9bba3f4819bdb7baf7e601979d3ef275cc47b254eeceeec26fc7f3dbc3dc37e710ffb10546e6fcd0cef98810b4fe8c4470d85a1bf290f8b09e964, 0x3f41c4388002768b43749469e0000e93b49224250996000f0f3f897078ef8790cdddaebb2a681730334004d177cf041eeed7803c80003c1e4245d439f74025dd58cdddaeb9e0e81ca8e604b80078065866800750e81e1b9f, 0x84e951c30f9e03bee0f0f7e6b095f302032cd3e53ba8928eacf4be0976ea0002654c44c5f0000dee4edf0228b1d2840d018121b65d5800140fe00c018001d3a1f071051a8f5165974a10dad670c6cc25d400014010c21800, 0x72c3c9d93b2000335cfbc3cfe0f1cc4d5dd7bb5de3ced05455f0ba3d47964eb39672fb29f0800cd1b4dcb3a5d95969cbbe1000335cfbc312e0f3b7f5beb9bf09cef9df407c9d0577d5dac70a184724efb775aea3d383e3bf, 0x44a0000ebc3e5909b9ff38272d309d40ce81d74e0177e7695193978adf0980001de01cb3b7f6cdf84e9f8139698fbf7abf1ee295398c3d7108b15db8dbf3098006f171ae34006ef576aec0065ee3194c10f7e74b94b3fb9f, 0x7aaa79e2897d47a8b2cba5754e5b752f0778f3a7a682d90e5dd967284ca37b7f5beb9bf09cef9df407c9d0577d5dac70a182768e7b775a62dd443e74e126efe13c3e942e187cb3244bc077dc941eee0c21e419a200379225, 0x12eecb2d3bd755a12828007c2335cfbc3cfe0f1cc4d57aaa7a68ba3cd0e5a82b9772b3d28b4d1000f0f3f83c72c335cfcd1746e626abd553cf144bbb2cb4e976d1c247eb436442679fbaa8280003a335cfbc3cfe0f1cc4d5, 0x817d99e1f74eeafd2063fe189ddb983ef8510ce02b8756bcd28b573001cc551b74be74580072ca15ce39f8a12724ea85000e01cb3b7f6cdf84e9f809d272d3185befdf3beb7af714323e21f41e676d18632fb5e783685000, 0xa15a8f513aa9a20000e8cd73ee8de1e7f12e0f1cbb9547ee957aeafd0142a7e76feb7d737e139df407c9d3ea2768e51687c0dd2528500003b3f02bc0b273bd49dd730aaf9e1aef40b49e9f473d260e9e7e00003a15c9cef5, 0xaee00066b9f7879fc1e3989ab345d366c7aaa79f089772f4167a396cd0e8e53ba9dd4ff4fdf1ee3eeaa8568077b4140050ae40f0f5bd0a001ae39050a000ed9dc9d9a0a001f08cd73ef0f3f83c73135668e6ccf1bb1cb505, 0x9a20000eecbd98ae3393a374ae274aea13374566880019ae7de1e7f78a25c1e3989aaf8668ba6cd8f554f505cf99c9cb3b274b5dec1d97779baa123cfd90f84002b6d04ef5d4eeab2e001db3b97b9b9ec180073f3d346bdc, 0x4a8c31a2d5bb2e0037834568a003771df3be0009d28f0aefa97bb4ce5b95ba73f4e9fda3a0a5418a3ddc6a775768b2fc505000f8466b9f7879fc4b83c9ab9f1cb3b2d99b2e68ba6cb5a55d29d6746f51e7ed8dd5bb168426, 0xde9bf1fc86000007466b9f7c2e99e1e7f078e5b4aba3d97b33476817a866de7bc7dd5bb36c4267b2b4030505273bd5f8c9a27765c0fefc7f292b7a40c7cf670006f5277d7dfb3f37d60dc6e0552babfa1aef934a77f97470, 0x7dfbe77d065eac0e44ff74eea9508da2484b23c862bb4528d65b5001481800039e96d2d8006fd46a8d4001fa13e27c0001d7c2335cfba6d1cf0f40d9cddbbadde6af7b39fc1e396d2ae8c30505273bd64d13bae765df381f, 0x747a8de189751bdbfadf5cdf84e77d01f274fa924a392761fc49ca13ac0000ebe119ae7dd36819a2f0f3f897078e59d969574767375eedcd6759de38956dabf416d00c1cb38037b84ddb3b793aebfbf09cf4613bbd5f5b4c, 0x3f6eab8f1d6001345f08cd73ef0f3fbc5078e9b40e8e7ba18334677cf6e8f82411733a8f516bddb6e95d5709cbdbb0eb42651a1800072ce00defb676f275d7f7e139e8cfadf7865eac27d2a2bb50d2d94680003a335cfba6, 0xe7ed309cc0c274afbaf75de87ced39afd82a9537d30868a86308afd0008597eafd001c039676fed9bf09d3f0272d31f7beb8029503289f576a1a5b505001a555c3a384c0036a6eddd8e8ceb396d99b2de7a8d0019ee53e58, 0xd04ea613396cd19ed7eba3d46e972f09fedfd6fae6fc273be80f93a7d49251c93b0fe2425089f000f0dde682752335cfe68747a8c1e24169815e05939deb65c3281f13fcbd2a43f576a190ccb5ed03104f800e599ee82f38, 0xbc0e340001d787dbfadf5cdf84e77d01f274fa924a392761fc484a196a003753fddd7c10fdf1ee3eeaa8503d77abf4000cd7879fc4fee87fbbaf821fb7a9c7b8fbaaa15a01de89f000074304d17c2335cfbc3cfe25c1e3bc, 0x83cb7d68d2113e00396738e7ed309cf698184e95f740ebbd0cd09dfe770552a6fa610d150c55a3be001e1bbcd04ea466b9fcd0e8f518970792d520b4c0af02c9cef5b2e07f97efc4a90ff14abbe5ca190cf34ed0e34298c4, 0x7c5c4e828007c5c4a688007c5c45c68007a8f3f6f3450019ae8aba5d4277c000609a2f8466b9f7879fc1e09f5faef15b682753099cb668cf6e8f51ea274b979c6f2ce0077fb7f6cdf84ebaf89d7e04e77cb4c23643bb88f8, 0x7879fc1e06051a27f409dfcd19df3dba3e08759d4ee90c00000ebe1078f0f3f8cd73e1814689fd02e5b666cb570e8f4539b3bef50cdbcf68abf5e3f17753c5b82449d1fa5f8ae6fe14e3786710e1e77c0038d9a3415c6800, 0xf0f3f83c7c2181cbecc72c335cfe6874729f766e9753967516a3d0225e5a89f273bd5f8c9ab2e4ec3281fdf8fe436ef486ef9fb140cdf2fbcf222387f20d0c9d6001a8b5193a51e15df513b5eed2c7a09f000f8466b9f, 0x51a0000ebc3cfe0f1f086072fb31cb0cd73f9a1d1ca712fba7763a9d47a88eb72ce0077fb7f6cdf84e84ebf0273be9a63efdea867ba7758784649773582e754deceb3ac00396738e7ed309cc0c274af89daf7e863d20a9df, 0x51bce39fb4c2730309d2beec9d7baef43de9055fca7c18dbe77e3ed207c057ed155f64d9a2c3c000e7a8eb45001a8f511df5fa0000ef00e58f0fb7f6cdf84e84ebf0273be9a63efdea867ba7758784649773582e754deceb, 0x1024da8e09b0013449cbf67e7bd49dc9a136155f395d86bbd206a7a13600128cd1273bd5fb3f1934b00f23eb7de07e1fefc4321884dc8e136001478577d595ba76fa87e79128838df81884dc8e9a200253e6873e25c1e72c, 0x2762403e4a10c0001cfe6874729c4deebddb45751ea2cb227c9cef57e32689dd9703e1977e3f90dbbd21bbe7ec5031f7ef987e79111a19906944004d1273bd5fb13b7e7d7c4def9df51c063a198510abb10c4de9c04632fb, 0x5c0f861e48e001bd49df5f21cb4e90c3c00129f7a6a3cb0b51690c6c0af840001d74a4c17a03d74e94400139ea6a3ceb00003a335cfbc3cfe25c1e3e10c0e5f66396cd0e8ceb43c4a3dbfadf5cdf84e77d01f274fa924a39, 0x8663112a781747b6b6c05a2f1466ea0bbab400066b9fde894780bc318c20668ba394f416888aa1cb7928e8005a6b5351d050000776d6d82ef3605d8efbe7344000cd73fbd128bf6dea4efafc707860f33e670cbcc31d191b, 0x1de80811df991e7e5b700012e31e152a0dea4ee14762de90ff99bf6ebf1c066b9f7860f2cbbe174ab4fc0e5e236b821e5970004ec63c281f0fa380f62de9ccde1a0261808c6544bcf99648d8cf18cb52ad5970000f5d2f2e, 0x7af848d98604710acb80003a335cfef527631e14733ec5bd128c0d7edd7e3821987efbc1e49a1f0f357f49032efa1f4f0112f0a95072feecfc4303c3cff65dd1a9197611035de46dd9c36d6d8102e54bb9787a3362ab8bb, 0x78625c1e6f9df475b7abf17ed2689dbf37d5d7c63c7081b0a10cf62e663e21fc2ade9dd9e6be87dfcbd500df5fdc05f499782724128c8e18c2068e8466dc8dacbba3523b6b6c4bb2f016835e0e40408e47a36001bd282f81, 0x3c8d65d322c4ee27ecd5de6288a10794e5122952b56f8ec59c8561768ab3c8500003ae952589207b38e470006dc4e9478575eed3396bf4e9e3207cc286dc0009cef57ed269f98c781b0a0ae8f87d7cc1b700075018066b9f, 0x19ae7e472f7276f0f2f6584761f917870929474003596b59f1a280003a335cfa36277bd49cbea5eeea147bf4f0c15e676fc91cfe61b9d657d01a0d897e9d0fd9234ce9fd07b2f546ddcf77ff3c81dd90303c30799c36d6d8, 0x649d060736ee7bbfde1d974088bcf4940ac00f75196730c8edb0d78bb095acb80019ae7c853a394e8d89def5272fa97bba851efd3c305799dbf2471d6699d3fa0abe80cf0f3f83cb22395b0c7613fa8dcc65ed02906cb800, 0x699cf15f78699dd3fb2efcea9d05fcf3286f0379b3fb214e8e53b45a3a7903109fb2e1c5480a3954428000cd73e429d1ca77508d89def5272a3d7bbf457dd942bb4ce9fd539940d7d5e1a676fc7f30dceb40683625fa743f, 0x786e98feb736e80f75b3a5b800012b13a73ea8e6aa867fa8a6c3adc9ed44ace2b6b0e0037e9edb38001cf587b0e002053f207365c006f5df8fb00f95d7d7474003a846cdbb9e8cd73e0f09daf7dea4e4eb28f0aefab7fbf4, 0x4e1b6f04f2248001051f1b9d780006fd3e27c4006fd414828006a3d441b6ef80046c4289d1397ecfc5d449adeab01f3bef4a8fd00fc05e6907253b6ee7afcc6209723218066c833d32a851d87b81a8f51223b8e00066b9f, 0xe7a4ba5383c7879fdcb9397ecfcc623f1935bd560097233d7c303f9c5218b7a43784af9e02854432fd1f7bfe839cd215a600b365d2a4137f971eefa936c2046e02a39ab1a5cc3d1d5adcf162dc68659e5bab6d09aa8921ec, 0x94e4933e67bcb0194fddc7e3c1b4920002148d9d436e2744e68ebf9de8f9dfb3f1935bd5603efc53cf5f98c484a865303fc86efd02c81f0a90ac66b9f0c4492e3ddf74db6b6ca4811f22c9200003a335cf90a274ea11b36e, 0x7117cc92000b8ee974b3a6db292047c8bb8e0036d6d874c92b40dc70019f33de7050c14dc3ddeb34ad5246d9b8000085236750db89d139a3afe77a3e77ecfc64d6f5580fbf14f3d7e631212a194c0ff21bbf40b21521583c, 0xc539c1d2b8707b7783da3856a2ef6ca4811f14ae000003a8d88513a272fd9f8ba8935bd56036ea3afe77a3e77de9521bbf40b207e02f34839cf5f98c4c530950c8cd73ef0f3f83c248e8ee03970c571dcc4d5ce2a8dba2b5, 0x335cf8977508d9b773d2144e89c919deafc5fb49a580fcc6251d7f38a77a4377cf0142a3ef839cd215a54248790f3e7ccf7c10fd853e3dc7e855c0747961d2b630da88f2f5d80f68e053c4e2140033df043f7c7b8fd0a, 0xdb49cd79ba525a0f68c91810342b4267b6428d80001de59ce1a640ce7e4e7b86fc99dced2a7007e1d00ec33eadeea00073f273dc37e72ce70d32064cee00fc3af6f44f9037a01c037e4901eba674bb691b0009aba05cc124, 0x5fb9673dd5061171c004a7cf7960fd9a174a6c38f71faa19796890ba145688c4f95bf5400010ae59dc37e700e70d31f82f7819cfc9cccee77cf37ff01ebdbd13e40d1bf051e18cf57dd0e0aef919ae7f3f83c46cea338ed9, 0x7860f067a3674729ee3ba6793778df83dd6ce951b000e59ce1a640ce7e4e7b86fc99dced2a7007e1d00d8b17ac17780072cee1bf380738698fc17bc0ce7e4e66773be79bff80abee870577d218ebdbd13e40ddf2953a0769, 0xb9d7d4006fd7c48750e800e7e4e7b86fce59ce1a640c99dc01f875ede89f206f403806fc9203d74ce975b5f200042b96738699dc37e7007e1d7b7a73f2730326727c81a37e0a2f7e77cf37ff0112eafba1c15df48e466b9f, 0x7e1d7b7a73f2730326727c81a37e0a20157dcfba1c15e81cd77def95efcef9e6ffe023d616097df48e50c254ed329c66b9f7879fc1e3984e7541cbafdd98b48d63c955f8175681137f5823b8cf055a13551df4b6876790d3, 0xd47a8b40ba521cb46fd374db14853ba2c7c17cefa800db5b65d15fa0000749cbf1e58335cfbc374ca436ceda5e64c2974eb7c06a2a35f800196738ba6bec0025390ae58335cfdf59ab965e4df500042b96738699dc37e700, 0x274fc37cefa272381f7ef5ee3dd10cc3d233cd60b9bd5657d80001d215dc37e700e58335cfbc3cfe25c1e4a7beaa37b609d275d7df86f9df44e4703efdeafc7b8f74eea9510cf3187a3e08cf7684bcd60f41737b7d9cc5f8, 0x2730326727c81a37e0a2f7e77cf37ff0157dd0e0aef94a8f0d93ba8db3b69799d725b82eb7e0b0000757b93b41e0c27eca102982c000a00600c0006f49aa49139ba6db3b697992dc1d43107e06001dc37e700e58f0fb609d, 0xc0cbdf9df3cdffc077ce71db3b6939af374a4b41ed1923020685684cf6c8707800e59dc37e700e70d31f82f7819cfc9cccee77cf37ff0157dd0e0aefa431be7a075ec0c70305e0600007796738699dc37e7007e1d7b7a73f, 0x273031f82be99cbdfaf740e87cef7a415e789f37d6ff81a8e7808df828807030cfc1ee99d41243817d40003c7879fc66b9f2157d5d1897beddc37e700e59ce1a63f0818afba1c15df48e7af6f4e7e4e66727c81a37e0a201, 0x7879fef95de64f35539ba646dc01f82f7e79bff8089757dd0e0aefa472863af6f44f90377cf40ed37d5d2edad6ce8ea81033bf3db422dfc1e0033dd506115400010aee1bf38072c19ae7de1e7f12e0f2faba3bedce39fb4c, 0x57dd0e0aefa472863af6f44f90377cf69bea18253d5072e40f6668d9ecf45cd39c5be4074cd0a56cc6590d687fa6398ee45c9cd78c7000dddbc4c718e001bc18cb1900042b9f939ee1bf3967386990326703c19ae7f9da54, 0xe77cf37ff0112eafba1c15df48e77ca5474d77993cd54e6639d1e06db3b68652f325b464c7000c1e0f48573f273dc37e72ce70d32064ce078335cff3b4a8f0f3fdf2bbcc9e6aa73730c5f803f0e806c51b2f7e79bff80897, 0xbf5b6290b88458f82f990a00042bb86fce01cb066b9f7879fc4b83ce70d32063f057dd0e0aefa4728daf918e24971f05ba331c0001e3c3cfe335cf90abe48db96738699dc37e7007e1d7b7a73f2730326727c81a37e0a2f7, 0x6e8e94872d1bf5b6290b88458f82f998e00007466b9f7879fc4b83c215cb380770df863946f6c13b7d89d75f7e1be77d4a7272381f7ef57e3dc7ba7754a886798c3d1f0467bb425e6b07a0b9bdbf049351ea26e8e94872d1]
private def sub_c_0_3 : List Nat := [0xa15a10788ef6439bd1b000ee1bf38072c19ae7c4ba8ded8276fb13aebefc37cefa272381f7ef5ee3dd3baa544330f47c119eed0979ac1e82e6f4c73a6bf1b676d6a0d42e88c700003bcc49cbf119ae7de1e7f07849351ea2, 0xdf9c01f875ede9cfc9cc0c99c9f2068df828afba1c15df48621a2f7e77cf37ff0112e8e77cf40e6bbed2a13b078f0f3f8cd73f7c88539674c6c58bdde19ec9e6ac69730e5c94aefd96ae2792494154330d0118ee118155ad, 0x4a8e7de1e7f78a25c1e327751b676d2b8b065d1cc2bd8499b1e73d1001cb0c77386990339f939ee1bf26773b4a80f1e1e7f19ae7ef910a72cbc11b124d2ba8d93b9874aea33966c72ef554f4f446c0000ef2c31dce1a6770, 0x74c491d283dcb53f1cbaf547ec70003c3cfe0f08539619ae7de2897db3b695c3a52e8e615ecd5cd95dec1bce6388d8003c3cfe0f08539619ae7cc75f246ce8de8cd5248e61d32b831c003967386990339f939ee1bf26773b, 0x8184e4eb731e82d695f751eaa4e9f5735df10189da3bea9d3a0707f1270620df324a90fe50c285128b19220f29d71ab7a0104659cc3463af05818e000078f0f3f8cd73ee8d1b3a624863885396639b61cae5e5a196968000, 0x86bbd39705a7f29e92a6fc81b0a1f44332f007df87591bfcf780f68541d318677683246dd38f5e6a6945d8ef85d71af9a56146118c35fe8841018e000818fd12501fdf8f440001d078f0f3fb96731b31cb8976990bf96f4f, 0xd98e5dd931c713aca7e34c85fcb7a7c0c27275ba0f51274fab7c24b4704ec3f893942b40000578175cc9c855deb0d49dc05de89e928be8e7b3f00001d078f0f3fb96731b31cb897db0c73b30578164e77abf6276f442abe7, 0x731a8b5192431c25da642fe5bd3d20c0c27275b98f41706ec95f751274fabb473572e79117f54e9c40a0c23fd949523b736d5fc2558bfb566dc6248a8bc43958e00003a639e1e7f078429cb0cd73e25dd1a3674c49168398, 0x2773f02abe786bbd170a7a7d1cf61e11b7647f1cba3f3f8001cbb96d95b301ef09d61124fe1fc0000742b939deb02fb33c3ee9dd6063f47fc311f7f76e610ce02ab5e69459c44fc000075e1e7f078429cb2d019ae7dd3695, 0x7cf0d77a72ea0ab85fca7a867bf1f42a003efc3acf3deec9473966b73046f65d2187866c838aad42e9c72818bc917823550001b336539857b3d18e0005a0639e1e7f078429cb0cd73e25dd3124d47a89d2b1c0af02c9cef5, 0x277543ba775818fd1ff0c47dfdd80ff3085109619c05df8dcfb1219547cd045ef948d5cf51ea2bbe88e4b550001cc549b64bc95cc0001d31c15c9cef5277d7dfb40becc4284b83c7879fc66b965a0bc0fe31c72eec9cf855, 0xe5bd3d20c0c27275b98f41d47a855f751274fabb46f86c30189da3bea9d3a070710ffbff9925487f25214290648810a0382ac179cda281ad1705832410004284b83c7879fc66b965a0bc0fe31c72eec8c77660af02c9cef5, 0xc0d3217f2de9f0309c9d6e82afba893a7d5be20313b477d3838f868370fe67324679bf24707ecd7251ea3cf3368a117ee9943a8514818b1f8896e48e0004284b83c7879fc66b965a0bc0fe31c72eecb4539b31d541a642f, 0x615cc6cbc0d46c4b88cf5f0c1a86a85a392c62408e2c2ced0e75ce9d09ac8b70fb04ee268ddc14ac180003e21f63ec0015ab8228cf3d87aa00000ebc3cfe0f08539619ae7d20cd5731b2c920975a0bc0fe31c72eec91b18e, 0xc58d0ea800003a63a47057273d9a066f57dfdd605f741890950ca607f904c1e3c3cfe334853965a0bc0fe31c73e9066ab98d97dd89dbfe851d8b7ca427e9cc092405e68d939a81fdf815215c3312ee5dd9373ae622dfca93, 0x73e9066ab98d964904bad05e07f18e397765dd3bac0c7e8ff88c8c47dfdd80ff3085109619c05df9cc5b9f620a886549f341175cf7cc2b4c0d91213fc0c15425f496b0e88e79684b38180000b51642cf645870001b408e84, 0x5e07f18e3977649066ab98d972382bc0b273bd5fb13bebe1802abe786bbd282bf94f4b837e3e803efc3acf3deec9448dc3ccd74875099b20e395d3e2c03011a2f06000063a47057273bd49df5f817d99e1e7f078429cb0cd, 0x31c183b7f5beb9bf09cef9df407c9d0577d5dac70a184724efad751e9c1f1dff4f4a8659a7b861f28db80efb83ce98498f7e6ba8f514a184af99d2ad14500836c589458f8264060000074c73c3cfe0f08539619ae7c4bad0, 0xe6af99e29cb54f528c700003bcb1f9c0b85e0eb7e038e90fdba713977ee1b808f784bd737c8f9df7cd5f32540aaf15d03a645849357ed86e242b4a9cb54f5288500078ae0d555ef21400048093db43340001d12ef0c66b9f, 0x1f3bef9abe62cfd392a03870dc047bc2583cf83a3e7f78a181d003c215b68c703bd14b7dedad8a15aa18e2eb72fa1190929a619ec80112346ec480000e58fce05c2f075bf01c7487edd389cbbf70dc047bc25eb9be47cefb, 0x8170bc1d6fc74a3341c7487edd389cbbf70dc047bc25eb9be47cefbe6af9a0f254dee02c2ae7f78a25c1e3e002659e6410a201b69d698ecd60edcbadfd991a7652b62ec40000097e58fcdfb13977f02e1783adf9d73a46f9, 0x1f3bef9abe683dd421f6fa0abd1e0e6f70179fde2897079b68cb1473dd320c703bd14f6cc931c72e4a73939884ce9365871a54cca5d8d14bd854c700074bb6a05a9775b9af6ab97325b33656eb79c6480001d0c0e83963f3, 0x2140000e860741cb1f9c0b85e0eb7e0cdeb9d21fb6f91f3bef9abe6df5d392a055e8f0737b80bcfe25c1e4c82148b0a3ed832c4280001d200181d072c7e702e1783adf8e9466b16071d21fb74e272efdc37011ef097ae6f9, 0x5a385c152b6d51ac9030ceb128a2c718ea558c076992000fe17218e000400303a074bcb205c2f7e60eb7e3f6272efc05f5ce91be47cefbe6af9810038e9ce1b808f784b0782af478384ef7d09731ce9b512d12147bac4bab, 0x3f6114f2ab39aad68f180c18c57e3a236000280228450000779640b7e7d39fb13977ee1b80c2f075bf01c43eeb9be7a385578a0a95b6a8d64338c752a25249f66469d945d8fe00003b0709d939cfef14303a007849351048, 0x4928dac71ee48385c1520656c4000025e5a372b4202a482000303a0e58fce05c2f075bf1d28cd62cfd89cbbf017d73a46f91f3bef9abe604107ba73867f637fa8055e8f073b72546999fc1e16e3f985d2f2d1b95a838f684, 0x3dc428c95ca61e8d80001dc4574d37a6ddb46480002a40cad88500003bcb205c2f7e60eb7e3f6272efc05f5ce91be47cefbe6af9810038e9ce1b808f784b07ba843e0abd1e0e13bdf4d30303a012ee958b100214649d36da, 0x1f3bef9abe60400e3a7386e023de12c1e7f637fa843e0abd1e0e76edf4d301e192c442bd288455940306315f90b962371e840258a9ba6f4dbb69680002725ccf18e45940000ee84d64905288007f0b2920800698181d0097, 0xdf7cd5f30200c0e80806a374c95350a9012e04d1b0716ae157a3c1c2779fde283c61e32d025895a00a8fe0d1d51acac724947db6a833c724fa5172000dfa8f91f00003bcb205c2f7e60eb7e3f6272efc4b813017d73a46f9, 0x5a0b28a080c18c57e37142000500a0942d3c504006fd2825040001d83c4edd06a8d64bcde3d8e4508fad2c98094c58000a00941280001d017cb205c2feb9be9f9bf6272effa703adf80e21f748df23e60f75070dc047bc25, 0x2bf1d1680005c802f9640b85fd737d3f37ec4e5dff4e075bf01c43ee91be47cc1eea0e1b808f784bbef9abe6040181d0100d46e992a6a152025c09a366c21c5abbfb1be157a3c1cedcd333fbc5078cf58b32308b72b0b8af, 0x4a840351ea1520181d03a685e0eb7e3f6272efc05f5ce91be47cefbe6af981003870dc047bc2583dd41fdc3e0abd1e0e76e277be9a667f12e0f009a365c850866eda493638fe16eb9585d680af4a2b282294200037c060c6, 0x3bbdc66edadb1321160cd001cb205c2f7e60eb7e3f6272efc05f5ce91be47cefbe6af9810038e9ce1b808f784b07ba8055e8f0709defa4a9bdc303a012e401abea3d421c5481429767b9323ab9284000001de5902df9f4e, 0x8dd185d2a57ce08d80034c0c0e804b9ee21481d87dcac2e9708500003a64b115d340681c00060740e8fa703adf80e21f254deed304bb4f3dc3359e9423247f0a100040e8195b1fc0000777b8939909bd16622d5e818a1000, 0x746fd89cbbf017d237c8f9df7cd5f3020071d39c37011ef0960f7507f70fbb713b4a80f0a110ab12970b22365c85cd651032041173dd0ad08c848500012e2bd7202a19cad972000698181d0207b94c3d720001be0306315f, 0x8384e77e254df3be89dbbf0703e5c36fb83dc079a8f77cd094101007468b43710a7c004e5d8cd69e2a52e3a56aeb7d5b6a8d64f1f46bda5b240518d8b9f64d410000e58fce05c2f075bf08006eeb9be82af478388b4303a0, 0x80bbd1fcefc03fd306fc19827d93a3bf0deaf15d02b6d501ba6a924004e61861a574c5a15c48958e9102dc9d3f82a4007010747503b06e000858b483a00007405855e599fde286074025e05bf3e910bfa3ef77ec0eba775c, 0x642ae244eda72c33cfe2f425b9ee860c641d83854800e5815c9cef50ab0d7b274780bbd1fcefc7e1da10c81fe9837e0cc137402a56f83b07bc61cb3a534831b6d6d874c168bc124c1c0e811ac7152003b472c0ae4e42ac35, 0xa468306661a0040037a505e5c951f0f81cf64000001de58083ad057273bd42ac35ec9d1e02ef47f3bf1f87714f4fa3b421903fd32068df83304f80f3de5c9533f8607400f05481402535492002a15a1359398618695d3168, 0xe30e5bc0802001cb01075a0ae1561ac05de8181d00a97474149cef5ec9d1dfcefc7e1dc53d3e8ed08640ff4c81a37e0cc13e03cf797254cfef141e50a56daa34206e64335401398618694b448919e7f080396d98e9092cf2, 0xec89e9f4768272fe77e01fe990346fc1907924253802debd1df8219827ddb9ef59851cb92a74a12f4861e0e57c38b01184630cb1c5480007bc63c086e001cb01075a0ae1561ac05de99fc303a00782a5d1d05004b7c1d83d, 0x78fa5054800e58083ad0570ab0d602ef4a0a00bb8f644f4fa3b41397f3bf00ff4c81a37e0cf01e7bd1facc28e941801e4a79201b8548ea2318b28568430039590cd0cf6204370000c00839675a0ae1561ac05de941437771, 0xeb415c2ac3580bbd282802ee3d913d3e8ed04e5fcefc03fd32068df83304f80f3de8fd661474a01633c750adc583308046972ebac92e6fa46d34876a12140038089e0ec4000001de958caf9a6e198003946ef15a2b4003a5, 0x5a1b80001de58083ad0570ab0d602ef4a0a0089cef5ec9d1dfcefc7e1ddbb8a7a7d1cf7ac81fe94181d0097d6442a90c3c20fa86970e50318b22f0462140000e8607419fc1e06e72cf17546b215342b4232156c0ef96020, 0x273bd42ac35ec9d1e02ef47f3bf1f87714f4fa3b421903fd32068df83304fbb701e7bd661472e4a9d2b3fbc50c0e804b83ca0a1b9cb03b21446290c3c20fa8f50e94a5ce98729ac5a4e5ce72f4ce58b2b1b9808c61b65c7c, 0x44e77af64e8efe77e3f0eeddc53d3e8e03cf7ac81f85103797254e959fc4b83c878d5e9713020fb6b6c52174c3bc9263208c61a2c87601e7535071e3ca7ec9a800140fe00780f000bd02d6da2140000e802e58083ad057, 0x8270647af3585c008373a32144d467942a14adb426b22003a190cd52498c9cc1a574cae36d39625a6373dcd8102008006f44f4e808c0ae0760f78c3965a631840d5a2840000e8607401541075a86bcb02bc05de81b9d190a, 0x4004cb3cc493a99c5a06e21cb467d141a8c7acf4ca70dc001abe8d5b2e688a1019fc8c43700073d8281000003b9fc303a0079cb02a820eb415fb8c35273d2ba3f6480bcbb7a3f94f5bf206c287d007fac8dfe7bc07b474c, 0x10077bbc572ec2463469d99b2810014118ab66210000142b4232156c00bba097e89d9c9d93aeebd99fa40cee1bf01cc2515e4e5f7d517f9cd39ac1787dcfc4eefadf3007bc776def9fde2860078e5922088cf6e5d848c6, 0xcf689031969469b336537f55b6e981ad304095c3700073d70d69800664baf0f2340019ec1d8afdee04d5f9144ae2909abc7a3d9ac8a9425bb3e0b4800de48d0a1000e504548a800deef17666ca118ab662135000e7a57914, 0x5be5a59be1eba09a880000d99b289ab986feab422e7cb74c0d698204ae5a40001d005dd04bf44ece4ec9d775eccfd206770df80e6128af7df0f89cf3f13bbea00f78eedcd12a67f78a1801e50a56daa3426b21d0c8437100, 0x803de3bb254def9fde28600781b880396488220b48132ceb7e6203d4ce2d0871eb9f513c08ad1021a8837000283518f59e994e7ac0039678a5a581ad30409612ce7c2d20030f5d04ce5a40076686bcc7b6c2d802f141d900, 0xece4ec9d139ecd031f7bf4cfe1801e770e7fbf04e839df3bea1f06e3f83446703be30ad92208872e0aa4f86e00000ba27672764e89cf70df9cfc4eef986a3e285f7412fdd7b33f48180e6128af7df545fe734e6b05e1f6fa, 0xda88d2c483118e8c866da4aae9935000df5bf036a2390713c862580000740174486bd9c9d93a2721bbadf667e9bddf9bfe850d8c303a074b031f7f344a9cc75071e3f679474573bc9a89463a3be79b76d2771a200001744, 0x15c9a91c07b93a1755fa023c879f3de7c27a14e44db430c9a800002ecd031f7f44ece4ec9d1390ddd6e1fe7f6680f1cb775432981fe7747e9bddf98c403fbf1ff4280a90af7d0971a0181d003de30e95cb8623c974ac38d1, 0x5fdddb98bc512e2300ae96d1d879b1a230f059ef256a4b661ebe2e4000281fc01502a0033f83c72c00ba27672764e89cf66818fbfba86eeb70fd0ca607f9dd1fa6f77e63100fefc7fd0a02a42bdf425c68734e6b061e2860, 0x72e188f22e44b1a5b51b987479c55ab88be6960006fadf9cc5b186d446962f20fb1551292c0000799fdcb860741d98013f4deefcfa2435818fbd2a7672764eb9a573249dd06277503fbf09cf5b7fd0a02a42b87e8677d735, 0x746c0c00659ce2e8d7200003bcc55ab88be69a80001d005d9a063efe89d9c9d93a2721bbadc3fcfecd01e396eea865303fcdf5dd04b8d07e9bddf9bfe85007f7e7344a90d798bc50c0e813550a56daa3420e815ac86b9e7b, 0x1a2002140e8d4a7c0a55d2ad46198b000de5bbcf81f00000f001744ecf9fd2c21fecd031f793b2744e43775b87e8677d24672cfd00fefcdeefcf9a25486a181d050a56da10740ad6435cf3d8624d4b91cc6960da88efd483, 0x86b9fde2860740cd12c2466062b98b5734d434468800005d13b393b2744e7b340c7dfdd43775b87e865303fcee8fd37bbf318807f7e3fe85015215b0315c0f33fa5843fbe9233960c0e81723980cba586886d4477ea41ba3, 0x2c15301026c5bd8359500042cb796f0007f09b1360004701ee4eb1c001bc19530300022c466cc4b000001744ece4ec9d139ecd031f7f750ddd6e1fa194c0ff3ba3f4deefcc6201fdf8ffa14054857be84b8d0e69cd60c254, 0x4a8f1556b7f79d6eb7520c606c735432f65405010160583226c6149654001fc3e2582b040001de89d9c9df667e9bdc0fefc818fbc9d139eb70fd0cefa639acbba3f3189dd5ff4280a90af9a735830bfbbb49d2931f2449c3, 0x5d9a063efe89d9c9d93a273d6e1fbf4deefcf9a25486b9fdd003cae69a8924267319b17230a655b29cbe72cb4e95950007aaa7bb33f4119033a27677de4ec9d775273d6e1fa194c104f7d01fdf9cd39ac18deefcd7f776, 0xee9031fa13b7dfbdc9d139e69dd79a86e7e7d6c0fbfe1890fe0c6fc85086468054df498215bfc1a20ed2c32f56c2b98e32a48c8318b06e0003440177412fd9a063efe89d9c9d93a2721bbadc3f1a03a056b2a65e0003003b, 0x850fcfc34cedf9d4fb4097e9d0fc68406eb1cd5b70d15ee4ec303a01d061823ab6d5fa091c31629c69a50c770d0cbc0001d699031f8939274bdeb7c7f062c58000ae15aad857000de700068800005d133fbc50c025fb3767, 0x99dbf2072f7cfef1449068127b6a3bba334da2b4168f224749ed8ad3873baa50b63a40000134c818fc49c93a5ef1deb0028050001cf5dc69e0015f3c5706ac6f7b320000740106e699031f8939275db3a8abeecbd23aa732, 0xd1ee5d213822c995ef7a2f30299abe181000698c52be7e7d392a3f1273d57a43c574070ea52b154bb32ddb97704c3d95e57c7c60587800ddea95528000c0e800106e6990315f3f37e3d4fb40972724ebb674e87e3418b786, 0x3a1b80134c818af9f9bf1ea7da04b939275db3a743f1a00a0303a062c0ed97f51ecbd23aa73285101bac7356dc3460dc0e5ee4ef3fbc5078538e91a6943c134123815baa359181302001f8939ea2afba413a78a69987eca, 0xcfef141e028303abc569d2d96e0d58def3020001d8dee087ee08940301c7b8ff09a15b291c242705674e90005eaf146f6ca2e8e5f378de00007757bc53a59bdcbc69d98af46f0de00007757af578af1dc4c6957a378e9000, 0xe91d5057732850fcfa725483703ba267f78a181d00970780ed97b32d97b31c15ef502999a7e306b459e6a9810286040001d0c00ed978020dcd32063f12724ebb675157dd97a4754e650a3a9f6812efcfa743f1a095203758, 0xeb1d209c93aed9d47b2f54e650a33fb9668afcfa725483703ba23c50c0e804bb3269ea0544a56bdf3573e1e3704050b3b16a9461ce2878ce3a39d31d20000083734c818fc49cf5157d01ba9f58e6a4ebb636e1a3cd9fdf65, 0x99dccb7ff351a23437e428e6cfec5718172cd14e90e865fabcf2e8207bc60fdba5696188f271e746af6fd0a31268b2591810010376d6d84589dc49d9a56253aea53c30caf40020d1ad13158800078009a640c7e2afa03753, 0x15d0346fc1419fd12026fa78a181d00ea1d00f78c1e5d4ba09cb9fbba5c7998a091a442cefba345b7e92aba665e0000e8020dcd32063f12724ebb62f757dd973f86074025c1e3f3e9101ba9f51e9de1baa768eb0db92a43f, 0x13ce8eef2fd75a0015b1e5d4a049a71e3756001e2ba074cea09203a13c78cf2ea569cd5c006f169cd38000020dcd32063f12724e8c0f5de77cf33faaf078e5bb86fced9d7b7a27c7dbc055f765e87057a0735df7be47ac2c, 0xe87057a0735df7be47ac2c15d7bf806fa4310d025cc418ceac1e39681a37e0a0cf276e81d1a496f2bf6d6dde28aec8000020dcd32063f12724e8c0f5ede9db3aea7c81a37e0a770df8fb7808cfe80181d003c07ae975b6da, 0xdf7be47ac2c15dcef9e2afdf48621a32fbde12e6203c72d0346fc1419fd10631036aeeadd6918d64ecb6d12d5e74659780003a1833fbc5005d103734c818af9f8f6565e4e49d181ebbcef9e2afee1bf3b675ede89f1f6f01, 0x303dc37e0020dcd32063f12724ebb675debdbd13e3ede02afba1c15df39fc3003c72ccbf8c67b231c10fdd0ad09c7d9780003a1800106e6990315f181e019fde2f70df8fc49c93aed9d77af6f44f8fb780f65e87057a0735, 0xc60ddda6e8f15200378b776ee0000106e699031f8939274af8c0f4382bbe7b86fced9d77af6f44f8fb78086065e0ec8c68456d0346fc1419fd033fba0078ae2fd3989ab9684f5de6ae001a640c7e24e49d3a614249050800, 0x78181d067f0041b8c0b4c818fc49c93a57dd0e0aef9ee1bf3b675debdbd13e3ede02cbc1d91856c285e2ea8a15a11908ded65d039aefb1d50346fc1419fd12026fa277d95abba34922a73939874909aef31728a5a3205ad, 0xebbbf20aef4e6bbe77d27cdf70110c40d7db0d06ff018283d467c2c15ccbc1d9181d54295b6a8d08c84508a972f1a7666ca13ce61989c9bbd9b29dae47aaf3940eea7fad3d561e22fe102321140f41b8001fa0f41e80001d, 0x74025c1deccd942a5cc331393aa35966c0b6f55e72de8b9ba85b11e2474ee8c1ee5e6061caca14921e80008118c4616f973152001cf4560f400001744cfef14303a00781b9a640c57cfc49cf65275db0c0f00ee1d0faf740, 0x3aba8a75ad12cf484c08000799fc303a0249dc37e70072e1b801744276bdfb675eebbbd5fa6f49d1ced3e09e4a9cf1f69d4e7bc07b407a72cb917eb98747a5b6d3a50f40000e83c277bd48193918c5cc0a07a5ef9fdcbbc5, 0xe000f33fb970dc00ba206074025c3d13aebf071f8139698fbf7abebe7fdd3bac3def00e44ef76e6a31a0befa303a5b51b98564b90a39674486b83d00003bdc37e139e7e2777c802e89bd7bc06e0c0e804bba521db69d192e, 0x7b959d0c5c80009812edb4ab00009ddf40089d1397d6fc77af44839cc7afe7f78a181d009707851cb398335c0831621f4be046c65e456735634b9811099cb56ad8ccc8cb1e844be001fc1632c60010b25f4be003b86fc, 0x2d135756b985c80000e87aee1bf38003ccfee5c37002e88181d0097275071f8139698fbf7abf17d7cffba7754a90f7bc03913ac2fbb7356c831a1f55184b05f7cefa7f897d592ac9d6754d46d9db453dd2ae4d435194825f, 0x9ab1a5cc396d5a2a597ea8d644148f12d99f372796da278e8e801df3d57803d000dfa7a8f500010231ba5139789df854e84238b88b9b2f001da37a1fc3a91a6863965fa9276ceda5e6bf40013bdea4e68cc21492bf40009e, 0x564e5922088d47964f5cc421ce612a8b40f40000ef70df80f33fb970dc00ba23c50c0e803d25f276bdfb675eebbbd7b3bf4de93a39d939e7cd315f27c18c6c52a40d850fb58b8dfe7bc060a1031ea5ce162e4bbc7f0ea2fd, 0xdf24e9f80e11c1dd77af761c00000ef70df9c001e67f72e1b80174478a181d00970f4e9850924ecd0d7b3f74e71031fa73127627600befdec0e49d6f9df5d952a43daa3dd559f356e2e21fe77684b7ce0ba03c6404cb3935, 0x722779ac25df305d596a321c60568cde459484d43e0a983d000770df9c03a26f418c3839c73f6984e6063f057d3389daf7e869f20ac0d7dbbe77d7012062a41d83d72c6c0858f45a333d1693d9ea38400770df9c004ef6c, 0xebc3d09d75f838fc30a3a6272d31f7ef57e2faf9ff744a90f7bc03913aa439ac25df305d564eb3aa6a36d6d9a8cbcdf052e1c20000ef70df9c0037002e88181d075e275d7e0e3f0c284e5a63efdeafc5f5f3fee89521ef78, 0x2e60041d07a001dc37e700e88f144b83cebc4ea0e3f0272d31f7ef57d7cfe1ef7807227585f3518d0fb7d41728e59cd702043e0a991d8c93a0ec0b09d0000743d6820c0794fdf1ed5eadbb86fce001b801744cfee801e0e1, 0xe0d2c244946287f054e17b7e96c70800dfbbbcf6a9fd6e2a4006f47f3bf00fbeb7e9d4d5f41b80c2740006e005d133f860079c03b86fc0f4ad87089dde838063738e7ed309cc0c7e0afa67740e869f20abeddf3c04818a9, 0x760f5cb3a5696e8f6d0934592c89e000d04180f29fbe3c4e43d002ea7be89d76c0aed33a7f315eefd15f754e650379b3fb850faba743f071bf3a0f86eaa25c4ec0e2ce9509df680ddd101e2ca2e6618810a31940f400a2f, 0x13b038b3a54dffbe8f203ccfee5c3774478a181d06afd4ba0870a562788e03dc4b2043f6952c1303a35cd101d82f70d83db7467644f9d056ea41b0dea13e0036d1c274da58d80005ee4ed17870928604006fc0c5d392a3a0, 0x13e60ca2aca4acd3d59cd52491a5cc07124fab470cf20f7b21049f030325346a04734e72e76993d427c001e34acb05a7d2a15a3840001d0f44e5f50570044ebb674e87e0e37e062ea7da1a674f1efd0798af77e8afbaa097, 0x7d5be97bf6c699039fa74f2ceafb98f54e650a1ac89f56daa0c18e15943b560e3013e0003d1390aed33a783c0044ebb6753df5cc57bbf457dd53994286b2faba743f071bf04b89d81c59d2a13bed19fdcb86ee88f14303a0, 0x35cafc730ed4a20a83d83b07acd1d2e1e582b97646d8db47fd352b33be0000ef31a5d8c8780ed00000ba26f527707398bebdec1ba90e2c1cc398006faeb1cdb9ac191c20000107a13a1bba267f78a1804b83c273d4c9d057, 0x3d60037e41c35cafd2b07b0760f5cb3634472aac810c1c7400f500013e1ebadc9a004fc6066f57de2749de1487e86530413df47904bbf67e6ffa068e12cefac0fefc0c4953a23eae690737b03ccfee5c373c50c0e80c1945, 0xa9be930167856792099df56c79752e823f7c78f59860760f400b96668e9436a2309120d5fba32187f2ce6da385749d325f13e000591f04aa97c00002e89bd49dc1ce62fd9f886ecfe1801e0e601e96cf5149b380f6f2363, 0x13e1bb3f83c218afc008e601e96cf510c00011c24001002001e29fc4700ed9a56ac3c5a8860000041e84e83ccfee5fa23c50c0e804b89fdeafc5fb3ebeb64ee063f37d407e4d6147deffb9a6fcee90fe06c280c43110c8e1, 0x7dfbf21f862433be9301e4826430092c757e660fe47cad40b817000ddc660cc0000f5d6e4d0027e30337abef13a4ef0a43f43298209efa3c8fd9f53f3ee8311f581fdf8ffa1405485703470862e89cd3410603ca7ef8f2b6, 0xed9d4f7d7315eefd15f754e650a1acbeae9d0fc1c6fc0c5da07bf41eaa9537f9e4d5eadb3f8607407f11c59c0760f49e3963a4e95a58a5746af41d800cfef14306a53caad84f8020f42777abf17ecfafad93b81807e4d614, 0x273d4c9d0577d5bebb413b5efdb1a674e3c9bfdfa74f87eafb98f54e820e3996fc8501881d8018963f6731c38fe1a23bc942800040001ddf9cc49c93ad5ead80907b0024f1652560020000e87a05c4e42bb4ce9e0f00113a, 0xc0e80141fc3020ee3b871249a5959b716640f40001d7ec4e49d13bdee008303a034c5023fc940d00ec000020c0e818b02834c0a0003a00e01c492696566dc59902e0000744f87a0dc00ba267f78a181d003cd5fa974102e, 0x81bd9bc34cedf8188f275572ef15d068dd23a85cd70a746407861b0e1dc3d258927b9c423fc86917b05c69fc3d8e5b8a30f0e0001fb139005bddfa7660f5e1a676fccacafba4741ed1bff9e765275d577d00113e0f33fb97, 0x94ee8f6d24b12522c1e80013fbdc0103c0c19fdcb8017e8fd95f7650f5d232b768dffcf3a0939ecde1a676fc05d1dc1e93aeabbe8381813f87b0e9332d981c00001d893c132b6faeb8fdb7bbf457dd949c93ae91d5399428, 0x7a0000eabe78ae826a9248d2e6144ba624fab5a787b3d9aa3594f247d656860ef218001b88479abab5cc070000fd89c802deefd3b307af0d33b7e062cacafba4741df47909d0010799fdcb8607400f4383712491a5d3396, 0xa15a1190e6d278e8d484aa21800224803e124f0002b3028d3d652562180003d002deefd15f74807995b7d75c7edd949c93aea9cca14359ecde1a676fce83da37ff3c3c80073fb970ddd10303a007a1c0862b3028d3d65256, 0x78ae826ac69730a2493b4f9cc7b24a4f228052b820030060001e83c0c19fdcb801005bddfa3f657dd943d748cadda37ff3ce824e7b378699dbf0176faeb84ebaa732850d643106ee88e803810c9aa49234b98512e5b5687b, 0xecde1a676fc0c5d07b46ffe78793aa801cfee5c37060006acda7b3214bb32259d23f800c0003c0c19fdcb801005bddfa3f657dd943d748cadda37ff3ce824e7b378699dbf01709f2191dc1eefaeb84ebaa732850d649d86e, 0xcfee5c01060741bddfb6567e84e7b42beecde189d6ffecbd226713be79d077e06205c0f486477006dc66a9245124f148140953250f6003001c109e13c0004303d002deefd15f74807995b7d75c7edd949c93aea9cca14359, 0x4a8a4fa209dbb3071f5139debcd1b213ceb70fd0cefa3c8fd00fefc0c4ffa1440de638500089f0799fdcb860740b1d5f97f3d87f6a337128135634b9872d645d1ed807a0f4003a570fa5acd3a6491b641e80000227c3d03c, 0x7fd0a02a42b81a38431744e69cd52a41ce620044f83ccfee5c37060740e994983d0e07f5599ec9ab1a5cc396669ab43dd0ad08c8736ba325d3ae861c52193a641d870da09ee703d001bf51310c0001e801bf3004afa063ef, 0xc0e801e13c07a49159b714d41c1461e9be753078387db4e8cb75dfa5d20c0a39657eca8fe03d001792a31800e00000e93c5ea0083d0037d44e5f9abe819bd5f789dbb3853adc3f432981fe34c827be8f2774188fd00fefc, 0x7e6afa063ef4a8fa89c80113e1bb3f8607400f1462931544926f2b334d530d800003a0083d0037e6afa0634c7d44e77abef13b7670a75b87e86530413df4791ff40d1c2fd00fefc0c50a12a744e6907398f5f00227c3767f, 0x13b7660e73100227c1e67f72e1b8303a03601c26a9248d2e61d3396d5a77cf62bf0f7ac8f512e9d7430a7070001beb7e6da49023e459ea0000749cabea8c69a75d4c17677c0040c7de95159b710e01c00001d07a0083d003, 0x57d033adbef87e8677d1e47e807f7e0624a9d139a09dbb30700083ccfee5c303a074c27dcb469566dc6b99b000129dd1ed93d427c0001d07a1e801bea273bd4013f357d033adbef87e8677d1e47e807f7e062699dd3a2734, 0x74a00c00002e899fc303a0078e5c3d09d00200df9beabb2af89cc1c818fd37af5b7de07f9a25487fbf10c862df47901e870e09124d8124566dc53509f72db3365398e159b3863bc00dc38008000e01e801bea273bd4013f3, 0x4a9dd21a83ccfe181d0124003c6037756802ff86243f8310a10cefa00cad53537130dabf411dfa982a8d34de07a0037e2f727400dcc42672d9ef821fb50c14f8f71fb81429d1a380f7a8eefa2389c2a832caa00c0033965a, 0x73be61f42582e3e285870a14adb54684d64dc590e7b72c1e80996726a3d1e3e6f07a000013f45ee4e89cf44818d321aef60dc181d00e61da9443d000698b7d919692001c00001d004fd17b93a819d11f7b4cecfcd39a939]
private def sub_c_0_4 : List Nat := [0x73be77d55184b05c7c1477f942c6ff6d85a610732d12c603f2d6a30ca14dd1a5c8dc8d89f5781e80000e802819d11a676786afd17b93aee83dbbb3efe69cd49ca540799fc303a02480078c3c512e0f605f70e71de37e21b, 0x4e9e2ba0280592276a3d2a41dd2b968a59c0802e5b185a4006f247a4000001d005031f7a540799fc303a02480f559e823ca7ef8f6af56c997a234cecf0d5fa2f7275dd07b776e69cd49cf3100225fb8738ef03d37e21b, 0xe683d20581fee83109cf5b7fd0a21fa19df4019e2ea578da39ecab6202ed772a994703db7e0548561ef9aafed04794fdf1e4cbddb7b0971cc3b407a5b0345a44d1b488841e75c5229c018003f4a9319c4d09a0007e84d09a, 0x7dfbdd7bf674a84eb9a139e6a0f559ab63cba947a01f817d6f7e3fe87f0603dc28433be91c00630c2682eabf58e4f4030008f9274a509a0000740140c7de9501e67f0c0e809203d567abc37001e30fd3a234c86abdc9d767, 0x5efd99a62bebb2fcfb1ef4143ced3e6d9db4952069d73a837e3fd6f8280c07a0007e24e49d76657c1201edd97e7dc3a1efc82a11b7d434430398003f157dc032b406eb00f40003ccfe181d0124003c600174478b031fa34c, 0x360198b480014019833000e03cf485904d473f5d181adb26c0002282013e6c410b5de6ef4b169001a8ee3ba572da55cc3c6ce441c003f12724ebb676657c491b883d7e63d050ba300771dcc39684c3d00001d7e24e49d76c, 0x2760040167f0c0e801e0f4d5fa08b483b8ee1a23fca129c0ec0001dd04180f29fbe3dabd5b00200cfc49c93aed8bdc9df6657c0078c06ecfee801e5d97e7d8f7a770e8641d3e2dfdf9055f6ef9df5c0516c9401e5a67cca1, 0x84ce5b3df043f66858471ee3f4da850a55be5cc3400000c0040167f78a181d003c077a94c18f4076000010067e24e49d76c57dd97b3060003c601d9832d3c03a703de91d479af54831cc8c34280760000e8067e24e49d2f7, 0x799fc303a02480078c00212e3981d868e000f7a8b71470ad81d80012e0081e67f0c0e80920061cc0edf8939275db3b334c57c0078c06ee89765f9f63de9d0fa073b4f90552a73c81b0a37d1ee1be61a0a1fc75000dcc273, 0xc0e8092001e30f1780786e9c0f7a4755ea33392a43fe6bd50fe238df9063990a9a14adb54684d64526141d2664c85c4e8e84db334a8dea3d9adeebb41269dd16314284f535edbbac083d87ca662c1e43400000cfc49cf66, 0x8287f054adf1e82859f6afd4b929bbdefc609a43400074000dcc27384c78cb9b961c79ec7a00000dd9800802cfe181d003ca14adb420a164200f3db9872d0985480003a0ec010067e24e49d76c5ee4efb334c57dd941e67f, 0x78b765f9f63de9d0c54f3b82ab7d2a6fa1e82859f6afd4ba088396945a0b2cfe4a69a2840001d076008033f12724ebb6766698afbb2860003c6037744cfef15d00970781a2ecbf3ec7bd3a1f3b4f90552a73c81bbe8f70df, 0x99dbf3a725407a1a01daf727618000f180ddd133fbc57400f03d981cb5a8dcc35a512e8f4b34f704d0f182ca583b2dcb67049624a508a90000743403b004019f8939275db09df66698afbb283ccfe181d0124003c6037744, 0xd02878040ee9c0f44ef48ea2953aa7328502a6852b6d51a1159b216659edcb0f484c378b38141271fe5094e0760015f3c5665b2f662427055faf7a661e80000e80200cfc49c93aed9d9850f00ea2afbb2f48ea9cca14786, 0x484ae2793a323d25a86228152001fb139005bddfa766e01e1a676fc2744ef2b6fa0761c4009819291df2b9401420015f3327139c9ad28969e1a00001d00200b3fbc50c0e804b83c2480195f3f1ecc4e7b293a276bdfb603b, 0x7400edd306ee881a0f62b31531a5653825838c03400003a25c0170013b038b3e7f078006856846439edcb6b20c0f17543f627395b7d6f77e80f79af5c6dc3479b3fbecde1a676fc2740ec38ba074c1b8508149ab1a5cc086, 0x78a0f2852b6d51a1190e7b72c3783437130c11e6ac69142e60432423f8ae0143a3caf259178280000773f83c00342b42321cf6e5b5906078baa15b70000595b7d75c7edbddfa2beeca4e49d76682bd5399428ed1bff9e03d, 0xf68e0c0c944508125089207bb6944ba3cb1a85cb290281a2ae0c777366d18356805000049892ce40f40070000595b7d75c7edbddfa2beeca4e49d76682bd5399428f0d33b7e03de6adb868f550761c4303a074c0078c67f, 0x82bbe4343983773573966ca54e95eabae53c4a6bb8a10004e5e2ecc7484a695068000074303a0076e9800f180059fc4b83cdefc01fb65681c1c5fa139df5da15f766f0c4ebae415dff01bb2b4c99c4efaa73c84bbf399028, 0x741be77d0f855886685c1e87f0faa8c2582eb7fadb237f94b854b98d97b311a0a9000fe77e13a273bd5d067cce489031af34de6bb6c95f4ae7540cc63152001d03a6e31d11e293b5ef767b1ef5ecefd37a09d272af96ff43, 0x74c0078c06e005d133fbc512e0f05093aebf0709cf31deafae1b34c7dfdd79a776e6a2a7b07376dcfce8eafe0f69618e24643fb295f89a01859cd70a90000749d75fe8907398c36273bd5f7f34e6ad33baf76ee8faf8c3c5, 0x14e7a52dcf92d20029adb330041c000de2724e9f52f7ed9767b195c7e9bd13e40d1bc0033df04cf9d137abf17d64ee0613a838d31f7a1be6fdd3baa54e6807df9a86520d9029efc7fc312ec4287477006f000050181d003b, 0xcf79f06f6f9df45a77abf17d64ed2240cdec4eb99b4c83ddd3baadf559ddac652e5cbb676d2f3152003821fbe3dd109cf53275d7bae93b5efdb37a273ecefd39f2df2e7d010c2be190294648e33430fe141e362edc883c2c, 0x79bd5f8beb276892066f6275ccda63ef433bee0f774eeb545fcaaceecff37e06357e6043d52e3605b4c08007f05b4b6800e6a60db88e89186c000014027ae8c080003a0a0303a0076e9800f180dc00ba267f78a0f054b96, 0x81505a14317e02a1c6f8f58290b0da4d58d2e6094aef78eae2793a349282a8661a1ae2e56880f4b771a5602504a0006b0d75ea35c0003b3a827aef1b40000777d6f90022a6856846439ef592b6050181d003b74c1b801744, 0xacd519e53020009c93a7d4bdfb67702b8fd206bec1905700001dcfe0f0008a9a15a1190e7b72dac8303c5d50ad9d003b74c1b801744df3be8c0939ea64ebb8769ebdd749daf7ed9bd3b3bf4e7cd33a021857c3221ff6a, 0x740102804a5737abf181886fa213b839cddf9bfe8519fc1e00115342b42321cf6e59f581fdf89609d3efe69cd57f09d4a8d33ba6b20c0e801dba6e301b9e2897571b31c492e48d9be4e847ae61e8c0967a19230a707a, 0x830818a29ec64207df9a19655bf1ff2936e2962145469ab1a423b9848cf1e3e2b8cde625d19dfb4795ca20470000a01d802e899fc303a00782a55b0252b9bd5f893b8184ea0e3ef437cdd2a7347e61e9cc4d5566dc6b9825, 0x83d0fe1f41784a31fad9473dd3ac381d535142b425faa8cc872ba9008e0000e83b005d120e13aebfcc61b139deafbf9a364e6a951a67757d6fc4128280c0e81d3001e301bb3fbc50783791c21b72d4295b6a8d09acb9c43f, 0xe7dbeb9e40d8507b86fc143f9778a29862d0ad8f2ea5142e5957e7cbde9cda71e30020000e8250c0e801dba6003c6037002e899fc4b83c275d7e0e139e63bd5f8beb86cd31f7f74eea9539a776e6a11f7cefae66ab10cd0b, 0x5107023800051d7c1d800277bd49c828001df801025000004303a012e0f346471005355ce802000085dd3b7dce0080006012e0f33fbc5005d1037001e300ec1402508e4ed7bf6cbb3d8f7af677e9bd04e95c698afb9da7c, 0xd5277de39c4a967ac5a0b2d94710000709ce7ac0007003b3acef8000e0076971d20001c1f89b40001c1fe1a8001ddf9a1680001c2859470000a399944001ddd0d8a90001c39f8a10001c1f587a0004e438000050fc037000, 0x3b9751b000cbf951d0a2d000077592260000776ba1b001dc37e7000dc28454ef9260710e2000ee1bf38006e1422a77c82578846f9674428851df787a0725a39ac17699544d477584bdd3bc9b4076f0d799d24c84c56f9bd, 0x3a48f60b96e3be614a3269ca1a1d37b610e6a331fa05526003bba0540a000144845180011b2244de003bba2444800012bc47879fd71a515975b2bda69001ddd172510008d832a3d0008db3d3c347af111b000efdc691e800, 0xdea4ec9d2e4000acbb3ab50004ec9d2b2001debb62af001debaeaac001de97ba9f000095e23c3cfeb8fb86fce59d138003b08e1b83d0a1ef2711a63ef07238054a8d43689bba7752d15461f6fadf24c516b2325dcd4d411b, 0x354d8c002e43546a8002364e6d5c0001daded2c0072c9fb4300d3a86680a99f00003b1fd9a0005c9cf9978005c9da5950005c831462800ef5d0d8e000ef492524800ef48610c0005c9cf187800ef5d01830005c85717e800, 0xa6c676b5b36657a49d580046c295cd8005c82945280004632900c4c72a0037a13153efd062f01e88ad5a6025788f0f3fae36c66b340e87524e34653049a75acceb8d001826dfb6471a0011b2876c800062825788f0f3fd38, 0x888ec80001d565285d6800d75def7a131e58a7dfa2be55ecbd5627c851c017eef9e76c3c62f011eb0b3a22b56990346fc143afbe90c25460cca812bc4786b8d9f1fcb38d2dd465f6aee356930dd0286d7983061d44dcab9b, 0x25ef75d9000ef48e51c800e59d1149ab5699def7a2af558a7dfa27c81a37e0a1d704af10dff3b61e31780f005fbbe924ef960cca9e1ae3ee1bf35d1187564b46ba1b696410fe02a75aec8d64dd88819dd5800d0ec4833940, 0x3bd599f8000789b31783cad16484000255c6411e23c3ee1bf39647d9b820c9091dd9420c002d22b4c49ea80004af11e18cf1d4461a5bba44daa5e3b2bad7921bc987d94f5000158b5eee8003c4765a2de53c8797b31db800, 0x3c08ea27e200156357e59d115ab4cef7bd157a9f7e89f2068df828095e23c3e00bf77cf3b61e3178092d44c0a90d8b85c64106b8cf3afbe90c3066559ffb86fc358b5a223480ce329cdd3710667490bc8d164bdedb1b, 0x81a37e0a73b61e31780825788f0c67f005fbbe9d5a3937e9252a6f960d9fd71f70df84b50da2645a4116f82a6aef55d6bf0d02c48a044410619df896c393a8da43fcd923ee000005aa43e8fbfc000b908790f000858b616c, 0xf418d1228c75600012bc4787cb3a2700526a7d5677b55ead57ebf4e77bd1a6306df5be55f30f4f9cd50c24963831606c28869c046f9bf3af051d5a3976ef52860d7800d2d49800e59d1149ab5699def7a2af558a7dfa27c, 0x5c6f11ea1c4db1b69d0e81797a2deebb8dceedb2de8776e710000255c6f110ded9743a05e5e8b7baee373bb6cb7a1ddbbd4001dc37e7000dc28454efae581e812bc47879fc37a51756edc00236ee1bf38006e1422a77d72c, 0x18ae6db2519800003bd20f41e003a22b5698abd4fbf44f90346fc14e76c3c62f0104af11e1ae325a35d0da26db2d2d16904742b7c8c02a3f8d5f40b12668f1842225035b25ea58243a210002b293cf50001fa10821000025, 0x82a0016fb3e80c00396293388ab3bdef4e00bf77c825788abd4fbf44f9034df9d7108af997c28e76c3c62f011eb0b3a22b569837e0a31c78633c570ea230d2dd4226d5283f2faf3060cadabc0072b5af24536b685ea02000, 0x9a64f403b1984da36ea90f7442f5a4698a4cb12130007f0f89622c4001ca3778bd17a001e3825788f0f3fbda5b3a630cba2583739a40ab84c001720ab1560007d91ea0506c000d31a5b260b000ef490d21800770f75db6e7, 0x868c712a3c3cfeb8fb86fca18ea2032b644daa60ae8b797a05692d684ce2521cf21d70f0234527a820a13000140208410005656a61e000e51bc4758eb00009571d0cd02e8745af39faf1de23c3cffb2921cf282c3ee0d8b3, 0x8b2000ac5ab8ac0014f825788f0d9a3d41051240001dd5f0f4006fd3e87d00077a48090000293388cab9629f7e8ab39db0f18a095e22afef7bd13e40d37fc017eef93ae212752be65f0a3808f5859d115ab4c1bf0537d218, 0x82d9ff40ad65c6951696cc696af997c28e00bf77c8f5859be90c43460dcd7b86fc1f62ce69c4908d15a2cb486ae9596467c8b8d410093dbbb99d4d31db8b184006f32b140e2e00046cb216400004af11e1e7f5c643c53dce, 0x9d4af997c28e023d6160df828951832e382ba2de53cb481a06791ac5a4e860b21b3e918764ea91640aa2cb348881aa308003f41a83500004af11e1c3d437cb14fbf4559ced878c5e03d115ab4cef7bd157a7c81a37e0a4f2, 0x5c643c53dc18ee0011b4718e2001721038e20015c4f23e51b8000b3165b2459800196f56338009a6329cdd378c800012bc4787cb3a2293388ad5a62af558a7dfa77bde89f2069d737f09907b4b655ced878c5e00bf77c884, 0x82c095e23c3cfeb5971a545a4c18d620f697aa415334db2cabb86fc8893e4331e944ba4b44d39cce7352024711a3fce3922452ae1ea4f08a621442800e50488910007c43fc7f80014023446800dfa91d2380004af11e1e7f, 0xdf3ced878c5e023d6166d93e8d32068df828329cdd373431c412bc4786d2f5482a668951719ac5a51de220850cd3734919d11b3c842800ef453046800d922cb9629f7e8ab39db0f18bc07a22b5699def7a2af4f90346fc14, 0x56a83da640d1bf050ebb06194e6e9b99dd022147da3e9e45300046184dcb1499c4559def7a7005fbbe412bc455ea7dfa27c81a6fceb884787aa442adf10a0032ff2ce88ad58320f53efd15f2af65eab3bdef44f90a3802fd, 0x203a618c80fc32b6400461cbfcb1499c4559def7a7005fbbe412bc455ea7dfa27c81a6fceb884e88ad58314c33b34e2980084dcb1499c453efd15f2af65eab3bdef44f90a3802fddf3ced878c5e023d616461db27d32ff44, 0x1bf0521320f57ccbe140f58587d2322e34a919de1b4bdf4c1859c6e8a6b663fad90011f26e47f000500d63128f800012ae31ca29de23c3cfe43d79c281eb0b206c202ff1dc118ca6092ae89adf56daa5e3a66d1af71ed2d9, 0x8c397dabf2cef7bd3802fddf2095e22af53efd13e40d37e75c4274456ac19e1e7f29934da419d5ada04a6000526713bdf2c53efd15673b61fbd3802fddf2095e22af4f9034df9d71091872fb57db2bce000c5e03d115ab4c, 0x18bc07a22b560cf0f3fae38dd1fd2e9e9690c487d88510a00012ae3e58a4ce229f7e8ab39da548ceaf957b2fef7bd13e428e00bf77cb0f18bc047ac2ce88ad5a640d1bf051e21bf60c5323e4dc16705a9cc6e000a4ce22ac, 0x7879fc87aaf558a7dfa77bde89f21440de76953a22b560cd322cdb8794f1cc4e8bd934e5dc31b359a7740c6e3bd2122c800662726b94840008d9cec6e000a4ce22ac8c397dab825789cb157a9f7e9def7a27c81a6ff9db0f, 0x7e8ab39db0fde9c017eef904af1157a7c81a6fceb8848c397dabed95e700062f01e88ad5a60df82909907abe65f0a07ac2c3e919171a548cef0da5c5310a29c72c59840c10bfc778a600012ae31cbcb380293388bf77cbc4, 0xe76c3f7a7005fbbe412bc455e9f2069bf3ae2132fb57db2bce0074456ac1862f0169837e0a42641eaf997c281eb0b0fa464342b8d2a467786d2f7d21886829c72c59841058bfcf2cf6901a85e85b20016ca93389def9629f, 0x8415acc04169b88200077a4105300077a29052000025789c0396293388a7d5632aef6abd7ebf4e77bd37d6f961e9f062c0d37e75c424049d42151c885000b64428850005304288500118549c53570b64e277be58a7dfa2ac, 0x3109800608b849b20200004ab8d95ec9d24cc5876816c66b16c80004ab8db1cdc196a4c0074456ad337a0df828a7dfa0c5e024c55f025788f0f3fae3696e35690cb61ba0743a1b5240c187395e3d824fdb64cdf4d8bf99d, 0x908d9b64e8d12a82000025788f0f3fae36c6b4865e81d0e6754953f99ee6e2980053efd062f01de84c7a22b5698095e23c35c75ae0b4e5790a4cd61a6d0286d822d9c12d916c80018bc056cc0404632900c265b20027bc4c, 0xd92d984ae8d3a60039629f7e8af957b2f559def7a27c851c017eef9e76c3c62f011eb0b3a22b56990346fc14df421412bc4786ea36d249cbed5d0c25460ccab3fae3410b64e368b25ef6ddc1d36891b9ddc5335869b40e6f, 0x82ca4cd61a6d0286d82609808d90a400004af11e1f2ce88ad5a677bde8abd5629f7e89f2068df829ced878c5e028206bb4b10aea36d65fe00bf77d2184a8c199567f5c671a29e8b35869897bdb77074f40b448dceee4266f, 0x72a37ba168aa3ae897735350518efc173aa52000025788f0d71f2ce89c014faac655ded57ab55fa521fa73bde8cbda6306299beb7cabe4a8c3d3e3a84308e462c0d85197c98ebae0237dab8f58290b2ce2081aed2ce9d6b, 0x788f0fb86fce59d138003b08e1b83d0a1ef2711a63ef07238054a8dee85a2a8efa2624bb9a9a83a505c0c96e5a077cc2a69cfd94172a6f3a73d87e1c40001c2959d3000095e23c3ee1bf396744e005203707a142711a63ef, 0x808000652019eccf80000c6ae9596ce5fca81a98200057c095e23c3cfeb8e558ab3d31396c8001722e10d8b9001aebbdef4263cb3a22b5698abd5629f7e89f2068df829ced878c5e00bf77d32a9d4cf924a0800052042825, 0xd75def7a131e58a7dfa2be55ecbd5627c851c017eef9e76c3c62f011eb0b3a22b56990346fc14df48621a025788f0fb86fc41035da582a6682e5824591de13f6c20800031780b3e808e6db25148b20021440db6b71a9b97f, 0xde84c79674456ad3157aac53efd13e40d1bf0539db0f18bc07802fddf48621a42857dbe597825788f0f3ff70df813dd682a60981304e084bab58b1364b834d74397f6b90822c800efcb5487e0469032982000ef4544a8800, 0x5c695233b06788f0f3ff70df84c75d2082a27632fedaa18d5c6b8b967d1663082a8c8e6db25144100021440db6b718bfc71a2910820464001ced878c5e03bd13e42881ac1302609c10974b1364b834d6da97f8c20035d77b, 0x3591f340ea320a17833c7d9247190ee9291c0029accf1572140010434d33e3200073679e7b461000075595ad8b20039629f7e8af957b2f559def7a27c851c017eef9e76c3c62f011eb0b3a22b56990346fc14df48621a025, 0x4af11e1a9fef7cb3a22b5e00bf77d218869dc37e2087e8af98e45908ceb557b2f559bd13e428df3ced878c5e023d6163063b14305cb4c81a37e0a0d7cbed5f6d2e34a919f3fb3e8c36d6e317f8e2d9a7b4428c886e42940, 0x53efd3bdef44f9034dfa0869837e0a7005fbbe90c434850af98e73b4a8f0f3ff70df9164233ad91cb7d5b226d520604147d7a87190ea0ad175e497bdb770d12376e5776d9f25989d1bb11b3350cf6d9c006f16ced9c00151, 0x8ff31000025788f0e6790594fa344aea95be0a99f54f95e001e23b8735a6253800e6a600a01ac93d28400158b432780021bcde7ed841a1e3d71882b9b8f933e47000388ab39674456ac18ec65f6ae2176d151290095e22af, 0x56ad306fc14df48621a2e34a919d833c3cffdc37e1513b197f6d50c6ae35c5cb671de13d0dbad08d23a38b669432bcbfcc45acd22038e52a200077a1b18bc055f025788f0f3fae3d03a8ccea926b908230adfd53a148f105, 0xe887115ab4cef7bd157aac53efd13e40d1bf05012bc437fc017eefa290215e1ae3d93aa603249db1b68e13a1d027600008529071012bc4e58abd5629f7e9def7a27c81a6fd042be65f0a3802fddf3ced878c5e023d616744, 0x590abd4fbf44f9034dff3b61e31780f4456ac197191e12ba35dc4a7d16415a447f5ac73740caf00071012bc47879ff96366e00bf77d14810ab8cec095d1aee345b67492f22866cc796760006d8db4e85e5e816ce000a8f2c, 0xef7bd16472c53efd15f2af65e9f2147005fbbe79db0f18bc047ac2ce88ad5a640d1bf05012bc437fbe90c434787dc37e0d7172d2e57ea95be0a99f4616690107784fdb12bc00025788f0f3ff2c6cdc017eef98e2ab3bdef4, 0x6aecfa30caf8eeebee0a5d3d33e66200003bb46578002a3cb0e229f7e8af957b2f559def7a27c851c017eef9e76c3c62f011eb0b3a22b56990346fc1429021412bc4786b20ec0d71732bd0da261deb7d9f461808760002ac, 0x65f0a39db0f18bc047ac2c3b021735cc42a2f10dfa548cef0f3fadf67d1863bcdeb82b55824f90548959a4060602e6e34e7000095e23c3cfeb8d2e9e99f33780073b61e317808255c695233a7c788f0f3fa1b44c8b56fbbd, 0x9d600012ae345ad5f9db0f18bc052a4674f8f11e1e7f67d1863bc7c9bd7069aad5342d227ce7b1f68963fd1f33a639d24f2b048790f000388ab012ae345ad5ca472c55ea7dfa77bde9c017eef9e88ad5a627c81a37e0a2be, 0xcd731012bc47806fd046fa4310d18e306786b8fb86fc45ad5e73ea943cb7675eda4934306b8b92083be3e45908cdc2775c69fad927f67b4100007197c99f3f80039ec573f40002319480625cee000b8de2415743a2f40bcb, 0x851c046f9bf1eb052161513b19ae62208db19bd249fbe3cc86854061ae2e482b4b91d1f01565fca8cd22206a290000a41c4559cb157a9f7e9def7a7005fbbe7a22b56989f2068df828af997c28e76c3c62f011eb0b0ec085, 0x3b00039629f7e8ab39da5460cd3012bc47879fdb3095d1aee345bc8d987359b56b388003960e055fd808def92a200042825788f0d71f2ce89c00a41c453eab3bdaaf56abf5fa73bde8cbda6306df5be55f25461e9f062c0d, 0xdf246354a54cfe821b30d712ad2f46bb8d16719e456bd99b2998a08000f11e1ae3e01cb050f3853eab3bdafd698c19fa73bde9be79aabe61e9f37db1c18b034757011be4620a50a19e35cec0efcde7ed90f1e4100000ee4a, 0x5156d25a04010a001a6025788f0f962ddd16f6ddc3bbcdf9ecc53646974d99599dad6dc00034c04af11e1f2c39acdab5add000095e23c32a22855672c53efd3bdef44f9034dff3b61e31780f3869837e0a0cf751b6b802fd, 0xef7bd13e40d37ef0f802fddf3ced878c5e0246354b4c1bf05067885751b68e26fa49397daba0857ccbd83735df63d6160ae44c3a90c4346389533fae3ee1bf3a24a18b213dcab70d02b496b538a9e2ad491a169181737b9b, 0xac3a88b214b9b252c0077729652c006bba18464e2000d76b8de26d8d6d979d0e81797a2deebb63b252000025789c03961482a22854faac5fafd39defadf2c3c62f01231ae842a3910a00012bc429054450f2ce70ab14fbf4, 0xeadde41de7f5c6f71db6e77bb97f6ca3d776bcca79d2388f80099fc296a4039c65956500d320875652c0066dce2a190400004af1396770df9c00373ef0f40e7a2168e6b05f5d9bd1422a77d43e1c0d33bcbc3cffa218c3a2, 0x7de1e81cf442d1cd60b8a1153be5a677404af11e18d8d76465469bd2904c0ef94bd16718931eb29600012bc4e59dc37e7000dcd33ba6bb232fbc3d039e885a39ac1737af0c508a9df2a34a41303bf544d477584b0f92a0e0, 0x15c82344370ca6b5964471690820000a719772db8000e58a7dfa2ace76c3c62f0157cabd97f7bde89f2147005fbbe47ac2c15dd115ab4c81a37e0a025788f0c67e7f5aa43db36666aed206539bb888200072cee1bf38006e, 0xde89f2146f961e317808f5859d115ab4c81a37e0a3c3cfed9964471d11a016b095691aa5b8343c08cfa03000e58a7dfa2be55ecbd5677bde89f2147005fbbe79db0f18bc047ac2ce88ad5a640d1bf05012bc47879fd718cf, 0xa0d0f1ae99d3d289603e67080d40dba9a9573869e8da9e0ef835cb6878001d13a5e3da7e62000e59d115ab4c55eea1a5d0c41f2380009578f97a2c80004ab8de26bbe59c017eefa472a7dfa2ace769510446757cabd97f7b, 0xdf3ced878c5e023d61674456ad32068df82901b3335704ab8de26bbdf48e52a2088cef0f3fe53608b5487b48194e6ee234356d978eba2625b238c1cc43f79ef54c59d5a3ed8347c4310d18e32aee1bf124a0f3e88f8ec537, 0x57cabd97f7bde89f2146f961e317808f5859d115ab4c81a37e0a3c3cff01b3365eca6d5d6a90f608d206539bb88d0d136a925b16756c3ca18f2f45bdc76cf7773c3c001cb04294b53efd15f2af65eab3bdef44f90a3802fd, 0x1f775754b1a0360028fc7f2ca594000ff04af11e1ce0ac43ed8d6a99c2000503f803606c003f84e29c4006bb78923b45bca797ab65b0007b8ed9eeee791c00012ae310a52de26bbe59c017eefa472a7dfa2ace7695104467, 0x7b8ed8d001b001b9f729658dc682b91a0001bc1a096500009571f2ce88ad58347c53efd15673b4a919d5f2af65fdef7a27c851c017eef961e317808f5858d32068df828f11e1f70d30f69238ffa4c9c40dca502f384b28b3, 0x214a5f2ce00bf77d20804af135da3996d43124f7b53efd15673b61f97dabef4db2bce002be55ecbd3e428df2317808f58587d3a22b541f034ebc3c69837e0a25460cf0f3fbca481ab7401cd66cb5487dfa69032a9b81b, 0x76cc6f73ee58dc7785eeadd02e45e3ad6ca7aa63882a6913b872d3780e5fc0d8006ae09571a9f7e9ced2a467e88ad5a62af4f90346fc1461e31780bc47879fe426c98b3a016a90f8f8d22b30ca1f6a4a9bd3a33a2f6700bd, 0x69060dedbdc8e2eef318bd000214a5aac04b2db2fb57e58abd4fbf4ef7bd13e40d3af0f1042be65f0a3802fddf3ced878c5e023d61674456ad306fc14789aef7d239430c19953c3cfeb8e8624941fb65799f480006f45bdc, 0xcfa9a2218333a0001288596c52f9674456ac1b9abc4d77c017eefa472abd5629f7e9def7a27c851be40d8f1e76c3c62f0125bb6524bba786d32068df8290f11302a75ab8d0d904cbed5d2a2088cf9ff56e81794b59f868b, 0x2f41288596c52f9674456ac1b9abc4d77c017eefa472abd5629f7e9def7a27c851be40d8f1e76c3c62f0125bb6524bba786d32068df8290f11302a75ab8d0421b2091f32fa548ce86195770df84bdedb1b8dc77ab3484, 0x878214a5a08e59d115ab4cef7bd157aac53efd13e40d1bf0539db0f18bc0614025789aef802fddf48e583735df2f0f3fae396d97c0d92d1e286d136d92080a924c7c75aee85e99dd16f29e41cdd01b2841b6672860f3181b, 0x1be73365c14ad625492b0105acb72f6728fad2dab814c102f4ec5fd31486f379fb1c7c7920b48c0832c5e8001d439a728bd001b2b6608310a003bd50710600012bc47879ff9608529606f5b65e290ec9b368b390f200d800, 0x89c050e94f95966740014628aad8a30005c79ef3e1fb50c8f78f71f9574292e0a75be51a7c94b00006c12bc4786b8f96744e00a7d5632aef6abd5aafd10afd39def4698c1b7cabe4a8c3d3e1c0638c9c62c0d850ea16ef01, 0xdf9cb3a27007902f41d9b408e1b83d0a1ef3cc5a63ef153d581c8e051bdd3ba8d84a85a37d6f9aa30fa12e7e25c5479ab742886a037a5176f05ca39d53be52ca319d197365659d24c8b7f54895d99b29bfaadbe02f40003b, 0x3947ace4000db1b6bb86fce01cb15786ee88fbcb42770f40e61f34c1c1d837d77933a09571ba1cb7924d026f76e83646ea3d453b0ce80046c18cd0000051850ce8000e03b476800db1b69e614b00006c12bc47879fd71f70, 0x36095e23c3ee1bf396744e002f76c6da6f6f2c702afec052c1d8470dc1ebbcef956c375f7839236b7cb443ee6add191c171da068ce9bd3908ff65b3517a00396770df9c00373ef0f40e7a2168e6b05da677404af11e1926, 0xe6a9dc77c6b800001a0bba4069b76a3f0000076f9bba0000771a341001df8301d8001cb3b86fce001b9f787a073d10b473582ed32a89a817a28454ef9261dd612efa4a8383bc9b404af11e19c83bf244eae5bcfcedce4000, 0xdf9c00373ef0f40e7a2168e6b05cdebc508edd0ec2e37866d398f79699544d40df1870b4508a9df25137d77584a9507003b7826e614bd0d01bb376bde7544e38f1fb6fb6aaf81f26fa0014bf316fafc0c5c006f4bfdbe800, 0xee1bf38006e7de95012bc4142c7d59b4c1b1d10b40476e81e81cf3582f544d47797879fcde9456fae7de414bcb6f2b4031876efc179ba28790f00003b788f0d71e83d44599483611db6dc6743c00086f6cbcc7e000396770, 0xdc28412bc47879fd8c72ce88fbcb434ceebdd03d0395c67ac671199cf8ff513619ce003b86fce001b850825788f0f3fb18153be79674428851df787a0725a39ac17df50f87034cef21bd28babcc93652f164a7139c0072c, 0x7a05ca8180078ad30b6336ad6c7c000bd79406c12bc4ee1bf38072c0dc285a61c82a25518fcf0790fc0e4000e59dc37e7000dcfbd2a2b3e885a012bc408edd03d039e6b05da67741b10f3401ca24d39dd14f0001dc37e700, 0x4a8c9fbdef455e9f2068df828c3c62f015fbbe44bf7e5c7417406b95aa43db3304690568650a5b8957056cf9a0e001e0f7bde8f028d6edd16f15e86ca74820e82800e58abd561d85c6f0f3fbc978a6ef4768b772f240039f, 0xdf9c00372b5818ab39da5464ef0d5f2af65ebf674735df7be5878c5e023d61677bde89f2068df829bea83a391e4b8e82e80cd3a2de2e7f5aa43db3304690568650a59f3710570f20008db96744ee1bf38006e56b0315673b, 0x11b41c46800a0e25c30669d1741c003c3e59d13b86fce001b95ac0c559ced2a3279d0701a5f7bde8abd3e40d1bf051878c5e02bf77d218869cd77def9efcb5487b66d16d232f48acd2328c6e64bfc1028380046dcb3a2770, 0x6f79b139e7b1e4d214388d1959f6e234350e0000a015583cb2062beee1bf38006e55ecbd7eaac9d1cd77def9e76c3c62f011eb0b13377bde8bace03c34f90346fc1453fa02630ae686ad9131ec31d27d0ea3e75b06c18447]
private def sub_c_0_5 : List Nat := [0x5593a39da54380c9d8fba43b0b8dcfd03782f4376287852a1c0023673ef05e4f2c53efd15f2af65fc017eaac9d1cd77def9e76c3c62f011eb0b3a22b5699def7a27c81a37e0a25464e76171d05d00b5487b66755c78fdaff, 0x65541e750ea2319215b187769afe83800e58a7dfa2ace76c3c62f01e88ad52a32757cc72741c0e00bf77cefa698abde1a391cd82f2411830eadb5fbb4a0e001a672c750f2196eda69675e23800ef7bd3963c3e88ad54fbf4, 0x5fbbe5953c3750f20e36dadb2d2e6212d65a0c0fdb34a0f98dda6bf30f920740e69d43980072c53efd1564e8380f0fa22b5699def7a2af4f90346fc14e7695193ba8db2d2c18334e00bf77ceda61e3178092de6bbed5f31c, 0x7685d0b001ae5e23be52f94f2f2e3cc67ef8f3a278797768baaddbbade0ba9a0f42c00663788f0f33681138e5353507001a35e2f2ce88ad5a677bde8abd5629f7e89f2068df829ced878c5e0295193abe6393a0e0700, 0xdd8b5487baad30be0995261e40011b72c55eab14fbf4ef7bd13e40d2d6f0fa22b59d1ced2a1c064ec7dd23c961e31780f005fbbe5a61d85c7a37632d521ed987339f78341685bb4203afcff37bcd89cc793485b43fe930e6, 0x380c9d8fba461e31780f005fbbe77d32a3b03c9d43c838db6b6c92d7b44074c3b4744adb40118c173a91cd18001def7a72c787d115aa9f7e8ab27473b4a870193b1f748f25878c5e03c017eef93b0b8dcfd03783415e8680, 0x3b0b8d692afef7bd13e40d2d7b19d22be65fc017ef35df7be5878c5e023d61634c1bf051d43c838db6b6cb4b7b40c361e9866899960ba202973b020ab194d228d000e58abd5629f7e9def7a27c81a5ade1f4456b3a39da54, 0xe58abd5629f7e9def7a27c81a5ade1f4456b3a39da54380c9d8fba4792c3c62f01e00bf77c9d85c7b1b472d6a34e7e81bc1a0af43406ec21eeab4c2f8265499e4800792ab3963c3e88ad54fbf49d1ced2a1c064ec7f472d6, 0x1e4003962af558a7dfa77bde89f206f4456bced2a3279d0701a63c378ac7dd2287750f2223edaad6f28733b97b9b1873000e58abd5629f7e9def7a27c81bd115af3b4a8c9e741c0698f0cb58e61e5460e33c9696cb473000, 0x18b035d42dde0237cebc47db3051a592d41e0c19a0141e5a596a922c2b0f5868f2001b6412e8b794f11e1e7f5c6b5487dfa9898574c1fb5a456986bdad1c956c4667768ef0a16bfa1c4889100004af11e1e7f5c6b496b615, 0x4a9dd3ab025788f0f3fae337a5172d863448ede25e83148e8b51a900e72ace3000e59d115ab0624400012e8b17af280dbc47879fd71f2ce89c00e429f559ded57ab55fa39842bf4e77bd1a6306df5be521bc84a8c3d3e327, 0x4c8003b80257883cb4581b38048a1e1bf7ebbf38006ee59d11f79684a8284a884730bcc7bc9b417af29e1a64028b7d5b22638cf23666ca702ab6f81c80008db96770df9c00373ef0f40e7a2168e6b05c508a9df4d33bac25, 0x7879fd71b611cba8e7ca5150e00012bc40363c8e0122143a2e1e1517860ef9674408e61476f70df9c00373ef6981e81cd5135051a0b9bd153be8b4774ef22f73fae3630b37003613003967ca51cfda89e41ca24d7ea513cb, 0xdcfbda607a073544d414682e6f4508a9df5d10b4775d170f0a88e008e617bc83b17af29e1e7f5c63b579a264c9a35dae9850e03d833b7757a8d02b61c7e99000650cb6b2d8300004af11e1e7f50f5ef0020550e00012bc4, 0x1e4c8f34eb4d72bcdf80f2001cb3a2779142f0d5b226296bcc79000036095e23c3ee1bf396744e01a2c5e8f23804881d8470dc1e850f79878615f78392a30f8e40ed4c8bcd91a2617a0007972c04af100d9c0245dc37e700, 0x5c79a5326b4d7396d8c3f03409bddbba291512f51309148a42440f20019a44b9d85c7beb40686ca69444aaeeb40d8532000e59dc37e7000dcd33ba0a12a2464676b939000396770df9c00373ef0f40e61f744ef2285dc92f, 0x87c2845e82578806ddc92f7863c9dc323dcead9136a976c52de3e5bd1aeddd16831e40000d8257882f4793c3077cb3a2047ee1bf38006e7de5a1ba1c81da0503d03987c7f0508a9df2511a677584bbe92a774eacee497e7f, 0xdb5b657998c000e85e368e38c0005e82578806ddcbb8dceed8509511e5cb3a2047ee1bf38006e7de5a1ba07a0730f854ef9699dd7bc83b25ef0ca5bf0260ced799d2c920516f98c38c77cc6000e59dc37e7000dcfbc3d039, 0x25ef0f3fae3ee1bf396744e0011c3707a142d31f7839eea5a1ba0f23199a75a6b9cb6fc1dbe86630e8b1fea26c23c80001b04af139674408fdc37e7000dcfbcb4374ef22841d8bd7724bde1ae32a26315b43dd4cb7c769c6, 0x17a095e201b7724bde1aaf244703a22b54a8c9dd46dadb24b5a677bde89f2068df829be90c1d765560eb703041ee555f32fe6bbec7ac2c9d42bb2db64a6d0d18e5b42ff7108c6a978ecac42e486a0630000bd04af100dbb9, 0x8439a579eb617a00012bc4787cb3a27000362f5dc92f1e4a7d5632aef6abd5aafd244fd39def4df3cd4e025461e9f37db2718b035d4701db5b66c19d725b3a8c60ea1d1ae40d800e59c00792fddf2a7dfa2ace76c3c62f01, 0xcfeb8fb86fc8429b00c1d7080e2da6c07840974eb80073d15ceb800dda3cb75bce3180028aeedd02f0479000e59c017eef9ef7bd3a22b5558095e23c387a06dcfe7f5c7ae685bbe6ccb2238a4cd00b59d0d15690f488268b, 0xdf63d61674456ad306fc14df48621a3c387a06d71f70df8d90eb8d71723bdc597f0811922134b05475c0072c53efd15673b61ed93802fddf31c7bdef4590af957b2f245cd77d8c5e023d61674456bbe90c434036095e23c3, 0xdf63d61674456ad306fc144a90f5839c96628b6b5b577287f1906608c2cfa339d7b911df3b47c9bca1e9caab001bbd55a87001cb3802fddf31c55b29f7e8ab39db0f18bc045e91804af1157f7bde89f2069bf57ccbc91735, 0xcd6bcc96b893f140f45b4016fa05ab9ac5a4b5a899aa195707023a23f9a490f1aa001de8fc1f800006dcf825788b8de1ea617af00c63be56ddef7a2dfe58a7dfa2ace76c3c62f01e00bf77c91855e9f2069bf57ccbc91735, 0x87aad80db9f5c7cb3a270053eab19577b55ead57e9227e9cef7a32f699beb7cf3557cc3d3e218df631606f011be3d60a42c17a6fc8c3c05be631df2ab354b22389d7a282f40039f04af11e073b61e31780a7c4a8f0f3fae3, 0x36e7c12bc45c6f0f536b9780630f034cee84dd5b7795be2861f3232a3544d40e008e0ee1ea975e6060b69aa3ae6148e99d3a6e917299d0001c00ecf13ae0001d825788f0f5343d3be474f59d37485a8d500004af11e1ea6, 0x1de3588e9f8308dd0f5d70386aac00025788b8c0db9f787a9b5cbc0318adb9674417bde56f8a12a238023f310770f54b99d3a43bc8e9f83a6dbdd22ea6826740001dc647e00072cee1bf3800bd0dcfbc3d039e885a39ac17, 0x2d1cd60bb4caa26a21f6faee83801d825788f0f5343d56c06dcfa975c7ae4a8b23780b7cc61373c0675e32ab5e65b4e16d53aef05e98d623ba2eb81d35ec614a32e5d149a4ce800e6bd1023f31076095e23c3d4d0f55b1d2, 0x792f240039c735b09e48001bebcc0c16d900c7c0002573f42c633c47870f7a22c85e65b75b1aa5d4ba800021d61a99e32ea0000edeb1d21acb20000bd369cb3a2047e63de450f70df9c00370a9df2510a3f6d85afbc3d039, 0x9dd4d4ff8007f0b6cce80004af11e1ea687a06dcfae3ee1bf396744e002f43707a143de5a63ef072383ba168aa30fb9a9a882e674de91977c631e050b1bac246368bcd2ed916aea026c7deb33b3ffad84aa217922f400236, 0x5b62e17500003b5316d80018c06dcf825788ef9e1e7f5c7dc37e72ce89c014faacef6abd5aafd244d99fa73b4f8cbda66fadf29334025461f036143ed4731c4d62d25acf486ff01691a2e0a13614e39734d1c80e821b217f, 0xa16ef9b318cd00bede91ffd160ab34c063fe0000db9f52e2f657ab633a04812bc4787a9a1eae3ee1bf38072c5bfae685bbe3187fcda06e0f4285a63ef072383ba77504554612a622326a0b32ea3867aea58b463e000da1df, 0xe88ad5a629f7e8095e23c3d4d0f55b2e338669ab5c16412cc549cf2b390f00001b73e095e23c05c620da068ba07b33658957e00039674456ad33be2af53efd15627c81a37e0a01b73ea5c5ecaf04af11e1ea656d9fd71eb9, 0x63f0f73f8c66cd1c68a3647e08b61e1fc05519d9f447d03a8ce4a928fa1796cc420885fe102d9000095e23c3cfeb8cd62d690ad20bf8e580f11c0074456ad3012bc47870f55b2e345b0f1a59781ae83586d0c71b6721e000, 0xa8a19ce1cea1082100001d565299f8000ef494929000036e7c12bc45c6f0f531ff780631df2b6e58abfb86fcef8a7dfa2ac4f8fb780f005fbbe48c40d37eaf997c281eb0b3a22b569837e0a77bdf48621a73b61e9509132a, 0x56cabfb86fcef8a7dfa2ac4f8fb780ef9231034dfabe65f0a07ac2ce88ad5a60df8288639db0f4a848bbdb2a63ea5c5ecaf87b9fd16b578787f19002a8cecfa30dc88eea6e6f47c8cb7069acdd0d6b54d0cf9cec89543bf0, 0xd99b2d9a884001df18f825788f0f532b6036e7d71f70df9c039629f559ded57afd7e89f37cbede027fc8c3c0318ef842083681a2c73503d99b2e949251060000db9f04af10ffbc05b39af967005fbbe971bc3d4c631293be, 0xeeb0977d2541c1d598f8bd52ef19ca6d9557981368192dc9bd4dad94e87e52c8a49f07e40039e966b640001da9ca6c0001b73e095e22e3787a99e018c77c20c50c3d56cf05a068ba079f9dbe60108f19ca66c3fe00012bc4, 0x26e780ff9f9d03ab1d0ed95565b9729d73a6474fc800e5820c3d0255c6f11e1c3d3fe8b51ef70df9c00373ef073d10b473582e06dcfea6780630f034cee84dddf0a156d0f99195136811f98f7c153be4a2147edb0b6a89a8, 0x82e6f4700bd5c7a04d53a12ddb64d500046cc2cff8001066d39674408fcc7be0a1ee1bf38006e153be4a2147edb0b5f787a0725a39ac17699544d443eee83801db1f17a095e23c3d4d0f55b01b73ea5d71951646f00c63be, 0x4a85a2129f9d7342c6e91918c7ff45ac8cd2ed9169d947af95c61aa6feab5e35f7db2a15368195b220c001f9d72095e208314237745e69e59d11e181b87bdc37e7000dcd33ba119ef8c7dcfd0b3fe319643ef0f40e4b4735, 0x1b27911aa0000957181b5fe7ef8f21be59dc37e7000dcfbc3d03987cd3050b9f789df3a23a29d997b35bc017a0000db9f04af11e1ae3ef9dc37e72ce89c021eea617ac7c419b408e1b83d0a1e62d31f7f56072383ba775, 0x76fcac800020c0db9f04af11e1ae3436bfcff1fb823b278f70b643c368572117a7e555c59d002f40039f5c6f11e066b12bb2b46d03771a2d55800cfe6abbf3c7d01a37653c0770ed7459017a1c3b76bc1752f4f409f9, 0x37a9a72826f1493d8520003bf5c06b3f0001cb3b86fce001b9f787a073d10b473582e2847016e699dd01d825788f0f5d82237ab94ef9d323ec7c007313680ed4bbc33a43bc5c1f86ded05642744ec9d776b0b0008593b276, 0x10606dcf825788f0d3696e148f05ba2b35d4ee8dcc0026e4e3768a4001cb3b86fce001b9f787a073d10b473582e2847016e032d33bac254db544d443e153be92a774eac11c0d825788f0d71a2d47ab652cb1f646fc0c2946, 0xdf9c003734ceea1e81cc257de950508e0e8811f989b407606dcfa9704af11e1f7c44d2bc521d21de2e0fc36f682b213a2fb4edbb534800e59dc37e7000dcfbc3d039e885a39ac17699dd6128a1153be52a7741c011f989b4, 0x775a2d59b1fd74f01dc422148003be02578806dcff2ce8811c508e0ee1bf38006e7de951a67750f40e6128a9df2510a3b0b1485a39ac172dc9b7989b4106a5de1b7430a6c1b7b1fd74ba877ac8780ef94d6eb4e800396770, 0x699dd43d03984afbd2a0e008e06dcf825789df1858a4db3b69798a4001df012bc4036e7f9674408e28470770df9c00373ef4a8d33ba87a07309454ef928851d859b4e63db61683b106f0d34a6d149aa4c71d34e98c5bc0ec, 0x7de951a67750f40e6128a11c1df0523e0e885a39ac17aa26a054ef908fcc4da01b73ea5c12bc47869a53696e5d4614de966372eeb5d2261def05799d7daa4e13a000db3b6979a69000287b86fce001b854ef9e59d10a2147, 0x682b21df3c04edbb61e000e59dc37e7000dcfbd2a34ceea1e81cc25142383be0a47c06d3a2047e622a77c94428fdb616968e6b05ea89a8036e7d4b825788f0cc58ef5d46f4b31b9d7475de0938daade00072cee1bf38006e, 0xaa26a37d16807620c0db9f04af11e1b788787d45c1428aef00115ae54e518c414200152ef818830fb24c400073ef136abc17a64c75b68b77108a2b8006e8dbc98eb6a18ef9e06ebb64508a1000e62a5de1bba6e8dbc98eb6, 0x699544d4756036e7c12bc47879fef818809ae04a31bdd172fe863de7721cc37af6d390f0001fa09a1340001d0e14c9bc0004e9cb3b86fce001b9f7a54699dd43d03984a2847077c148f80da74408fcc454ef928851fb6c2d, 0x780088508a9df24e13a3ef4a9dd43d03984a383be0a47c1d10b473582fbe8239b407620d4bbc35c67d45c28a54ede21e18536152ce2c3c0006d39674408fcc7be0a1ee1bf38006e153be4a2147edb0b5f787a0725a39ac17, 0x52e095e23c32710f13abba3163bd751d73730f0001b4e59d1023f31ef8287b86fce001b854ef928851fb6c2d7ded303d039aa26a01d81b73ea5c12bc4786615b7aea316d05642754ea00396770df9c003734c036e7c12bc4, 0xe622a77c94428fdb616968e6b05ea89a8ee806dcfa9704af11e198b1deba8de966373ae8ebbc126fbb49b8004e9cb3b86fce001b9f7a54699dd43d03984a2847077c148f80da74408fcc454ef928851fb6c2daa26a00db9f, 0xf40e6128a11c1df0523e087dd10b4047106095e23c3cfeb8dba1853604c6861a60267f232d3805204c0073152ef0ddd3746de4c5a0ac877c9db76c57001cb3b86fce001b9f7a54699dd43d03984a2847077c7c06d3a2047, 0x153be4a2147edb0b6a89a8df45a3ab03b036e7c12bc47879fd719428784de2b9f5170a28099b0be062026b8128d2fc37aa7a18f0409800cd9bb5df353b2a9bf282a7000ab553aa9d946c00072cee1bf38006e7de951a6775, 0x340d33ba83984a383ab01b04af11e1e7f5c7d11451423e6a9d2bcab0e619b512a90000a153aa7000e7ac32a70000a1661f3001bcb779f32840013a72cee1bf38006e7de951a67750f40e6128a11c1df0523e0369d1023f31, 0x52e095e23c3148f813a0134fbb6554acc3163bc9baea2706e4eb813001cb3b86fce001b9f7a54699dd43d03984a2847077c7c1d10b4047e626d01d81b73e095e23c38aeee93aacc000edc50f70df9c00370a9df49bf9607a, 0xdcd33ba119d76f04418ad22fd10238e9369cc7be0a9df2510a3f6d85afbc3d039aa26a0b43c377462e002db3724dc001b4e59d1023f31ef8287b86fce001b854ef928851fb6c2d7ded303d039aa26a3bac254a83800db9f, 0x285438ab9d73c0f4345bb9226bdb734093b26d4e8e5e311b64d80130000ed4beedda8f7936b783c000396770df9c00373ef0f40e7a2168e6b05da6551350780abeec2ae0037e9572ae00012bc4036e7c50951e59dc37e700, 0x14ea40ab9b0001bce6f957001cc5e1b74566ee88b800369cb3a2047e63df050f70df9c00370a9df2510a3f6d85afbda607a073544d4168e6bdd612a54ee83804181b73ea5c12bc478604ca89191d245c56822d76f049b8b8, 0xd44edce8800e581e812ae378820cda74408fdc37e7000dcfbd2a1684589dc8ba2d47a4ddd0839e6b05e1f0a1153be870731036e7de1bba30aba8a71a636055c65d383a2efb76a752dc0693e9f34de614006bbd74c8ce8800, 0xe001b9f7a542d08b13b91745a8f49bba11422a77c94428ed33ba83984b0fb7d0e0eac06dcfbc3cffdf0c2be06160696ca863a2efb43a5176e7818367b197364c280015a7b1891e000006dcf825789bb7763c0d10c7dd527d, 0xe62284da03b10606dcfa9704ab8de20134589ddd0bc622e8b51e98571ef4d6468b4ecaeda081a5b2a18043763a3baf39bc076faef4e3b60100000db9f04af11df2f6d76885dc1d1001cb03d0255c6f10419b4e8811fb86fc, 0xd6c9d19dbd622e00012bc4787aa764e53e89be4a26fa08fcc4da374566991dc9463b3b0cc41334647c85911722e00379958a1a45c0039f5c6f107950377da2f5dbb9783b8409800ee1bf38006ee59d11f79684a81ebab047, 0x2a8c4366133000285e2ab61baef46e800e59dc37e7000dcd30110bd0106d3a2047e63df0508a9df2510a3f6d85afbc3d039aa26a3bac2587c5a12a77410606dcf8255c6f13406538b2318ffbc9026f4b45917d11aedd0919, 0x28b67532000437b6366b3b1e793079800e59dc37e7000dcfbd2a0dd567d10b40476e8f0c3d039e6b05da655135028454ef9df5dd6128e0ef26d0aa1d1236a34de94b9227440073178bcb0aa310267b29c0aadbe07440072c, 0xe637c03d039e6b05cde897dd8e7cec2e3ef2d32a89a81be30e168a1153be77d77584b0f92a0e0076f20f9267cb7b5318863448e20b33ba56c8990194b67780c9835e0a4de132275456148007774568ac0002891e9d400183, 0x7744cde46d445880d0ded83f0cecb364cd52df02900078bcb3b86fce001b9f787a073d10b473582e6f450c3edd8d1823b74786951a67313697c029154621b2b662ad0a40011b3c378a6d3b86fce001bb967447de5a023b74, 0xeebdd3989b4076728933c8da852dc43cc260f29dd0f3d9a80dbc29775e14b401eb2361480072cee1bf38006e7de1e81cf442d1cd60b9bd1430fb7634608edd1cfbc3369cc7bcb4caa26a06f8c385a953ba83b78a149c0b7a, 0x73d10b473582e28454ef9236ef4f5eba37a18c001d85c6374509d1790148a5bbc782f29fe9fbe3ceab8fe80a14ef429000e59dc37e7000dcfbd2a0dd567d10b40476e8f15e1e7f0f40e61f0a168dde57df3582e2a77cb4c, 0x699544d40a1153be77d77584a95070779368f15e18520c60888dbbdd75aa5469bd79f247656cc384148003c3e59dc37e7000dcfbc3d039e885a39ac17699dd1e29ca24c18f5d91937a7ac31800787cb3b86fce001b9f787a, 0x5c7df3a24ec793a4b498137a014b756ec75218c0072cee1bf38006e7de1e81cf442d1cd60ba54699dd023bc504af106e85273ef01e90d8d0072893063754dd159ce728adf429000e59dc37e7000dcfbc3d039e885a39ac17, 0xcf7a3937873186a312ca2554e37400025788f0f3fae35201ce558c300045f96770df9c003734c0442f404083036e7c12ae30c7979d1692a06f4b56cf00c600396770df9c003734c0442f4043ef0f40e61f0a1036e7d4b825, 0xe89c001d86e142d30549ffdf2f589c0d66f04cc000471e61547980005161079800e581e812bc4036e7c5e8080c716756bc130b9b11e917143dc37e7000dc2a77d3ef4a9d5841bc3cfeb8fbe744cbcbcdd14f0e3da2cfdbb9, 0x17a095e201b73ef04c2883e59dc37e7000dcfbd2a2b3e885a023b74010b8f34bb9d1c765b08f3b6fbb5ef1c82669d079800036095e23c3cfeb8f96744e004cd562b55fad9b7ca4c8e2b5a10b482084cc0039f52fdc37e72c, 0x17a02171bc01e4ef850951ef8d01dc2f645a4c5108a41480005e808143dc37e7000dc2a77cf2ce88510a3bef0f40e61f34c036e7c12bc47879fd71f7c04445d8c0638b3ab5e08dd9b297879e8ba06f40296ec0c6003be0c6, 0x37230c0001b73ea5c31caf04af11e1a2617a023b86fce001b9a60a15c7cb079822a06f4029052000e7c12ae3788f00425031e60005e808036e7c12ae378818de00a4d1740dc48ddcd618c006ccd962546e800036e7c12bc4, 0xdf206dcf938e58d3012852d16290112970c72bc5e808369d1023f31ef8510a3f6d85afbc3d0392d1cd60bd51351dd612a54eac20de23c35c794dd571ed247ede7e7bd5a681dbbc16e8acddcea2d8db80619343b8a0204988, 0xe14d079800ef806dcfa970c72bd7d8250a5a2c520bd011cb3b86fce001b9a67745c6f10618c62663cde0ebbd02465d0a741860005ef2cee1bf38006e699dd43d03984a28470185da89d1369371e600050f70df9c00370a9, 0xd16290110631e404ddf2f67c84d35dcf3782dd159bb936a617471d93119b148073cc8a011ecab01000012852d162900db9f52e18e578a1ee1bf38006e153be41dbc4ef84e17d8c377cbdb5dbb9dcfb99f21345f03cc31800, 0xdcd97b29e64cf2f696a90f6c8d5d13348195572e20ae6873e58215a0260004181b73e095e23c3cfeb8fbe770df9cb3a270036811c3707a143cc5a63ef153d581cf74eea950b46f9aa30979a94435105ca3f6d85a2f404052, 0x859d115ab4c81a37e0a2e37b44c97c2269f6d0cad3040c6003bd24e0a400012bc4036e7f5dbc1dc3cb3a200856aa7dfa2ace7695193abe55ecbfbe27c851c017eef9ee1bf1f6f011eb0b1a640d1bf051878837879fd719d9, 0x698235a1ea911a00396700010bf77c825788f0f3f90f559df16af4456ad3157a9f7e89f2068df829dc37e3ede02b8e7cb042b42900072ce000217eef904af11e1e7f21eab3be2d553efd15f2af65e9f214770df8fb7808f5, 0x851be7b86fc7dbc047ac2c6990346fc1461e20de1e7f5c797b29e64cf2b5487b646aed206555cb882b831ec21f6291a188d44d4922cd0310a04c0072c53efd15f2af65fc017eaac9d1cd77def9e76c3c62f011eb0b3a22b5, 0x5bb40c42ecb1ba494e6664ad3395b230115d7100980004af100db9fd76f04043c3cffcb1dcee1026d99e4e8012a04c0072ce000217eefa04af135dbb90261480db9f783b85f274456aa7dfa2ace7695193abe55ecbfbe27c, 0x194e6da231b17b71373063026003bd21317a0014bb4ce58d28f15760a40039600853efd15f2af65fdf15627c851c017eef9ee1bf1f6f011eb0b3a22b56990346fc14df48639db0f4a84899501b04ab8de26bb380c9c09e8b, 0x7443ef8f6853f6bfdd0d0c44a8fa83052001cb3a200856ad33be2af53efd15627c81a37e0a770df8fb780f3b4a9c017eef924406dcf825788f0f3fae3026efb76972a2af0745a4cca9089db2d521ed99abbe43bad232f052, 0x1e6003962afef8a7dfa2ac4f9034911de3bbb9c61800e580214fbf4e88ab012bc47879ffbe6535abc017eef921ed21cdaafee1bf13e3ede02ad5a640d1bf050652be65f0a07ac2c609711a1863000095e23c35c689b5492d, 0x56ad306fc14244f0f3fe5eca79996a90f6aed223e0520c60a879e8b7a5ab5e99cd66dbb1d56986353847fd262e09c56bdd516747c0ba667a9b24f8052001cb3a200856a06dcf825788c81df7005fbbe90c32a76c30d8dd75, 0xe5802157f7c53efd15627c81a06dcf8133c2095e23c3cffaec2936680da0079bd2d16148000255c60210472c53efd15673b4a9c017eefa789aed1cc67036e7ddf2afef89f2068133c2af997c28df3dc37e3ede023d616744, 0xa5de939195eea9e7e921e600396744010ad412bc453efd15673b4a814993abe55ecbfbe27c851c017eef9ee1bf1f6f011eb0b1a640d1bf05041bc3cfeb8c633668e2933402d25ac255a46a96e02b8f6343c08cf831800, 0x6990346fc14e76c3d2a6fa24420c0db9f52e095e23c3cfeb8c0985278270193863cbd94d6a90f1e62148bf1e3f6bff3db7b6c99b1abb48195572e20ae148051a188d44daa47dd244871264f94e104eb409800744eaa57917, 0xef8a7dfa2ac4f9034dfabe65f0a3802fddf3dc37e3ede023d61674456ad306fc14e769537d1225c65ca81bbe10bab098eba5ba460fe21e0a40039600853efd15f2af65fdf15627c851c017eef9ee1bf1f6f011eb0b3a22b5, 0xcfe43d5677c5aa06dcf8137819ad57a9f7e89f2069bf57ccbe14770df8fb7808f5859d115ab4c1bf0537d1225c6bcc2968b680ee05bc226ae4c75d3482303290f14c6098218686300006dcf82578804de066b78fcb0042af, 0x7e8ab13e3ede03c017eef92319ef3f90f5aae7de040d37eaf997c281eb0b3bdf4456bbe90c434e76c3c9132a5c7a2da03b816f089abd20690a487dd1f02a99a2d84480f7a1a86ac9ca5b046800e59c00042fddf2095e23c3, 0x1cc495fe06300006dcf82578804de02e32e4efa81f2ce000217eef97879fc87aacef8b5557a9f7e89f2069bfee1bf1f6f01244caba222dd58d5ce6b489ca3ec52000027df012bc478606d7f86344cb7f9600855fdc37e29f, 0xee1bf3be29f7e8ab13e3ede03c017eef97879fd71d03149b28731257f82900001d11a234006d7e482340001b73e095e2013781cb0042afee1bf3be29f7e8ab13e3ede03c017eef97879fd71aff0c68988c2df11b40c52085, 0x81a6ffb86fc7dbc079db0f57ccbc9177b106b8fa20633f7c7990ba2a15c850d88d230b7f918a4d16ee05bc22776d5e903e3690a4b5f39b1f638dccd1f84045cc04dc0c6000b596cd8c45c0001b73e095e2013781cb0042af, 0xa702340072ce000217eef904af11e1e7f21eabfbe29f7e8ab13e40d0266ffa22b569837e0a770df8fb7809225c71fe6e14c34cc11a5b0d11a00396700010bf77c825788f0f3f90f559df16a81b73e04de066b55ea7dfa27c, 0x88d7e558a4080834a15b511a0015901db622900072c010a7dfa025788f0f3faace76c3fbe2d555fdc37e27c7dbc017eef921fdec0db9f5c604de018c77d481491fe81a6fd2a122e88ad44188d39252b40cf2358b48a61ec, 0xef8b5557f70df89f1f68130c7aa56ff005fbbe487f01231dec0db9f5c6f036498c77d481496fa4a420f917213fd9ad5f32f8503d61674456ad32068df8288621a31c52fa2f4934016ec85abe7b690d906508d1663aef435d, 0x37eaf997c28e00bf77cf70df8fb7808f5859d115ab4c1bf0539db0f4a848bbdb2a7879fd71ad521e18f64ea93184616fbbea40a4846d03d96c1d6e9cd66c7f272c678f82ce9c863001cb00429f7e8095e23c3cfeab39db0f, 0x8c37048b800e76c3c55a924bb4805580073e095e23c05c7b2492e8dd94ee281e8b1480003181b73e095e20137819ade1d0a44daa5e3e8d770f6b45e980a4c857f88d00006dcf82578804de072c010abfbe29f7e8ab13e40d, 0x6990346fc1482c18c0db9f04af1009bc037fbe90c73b4a848bbd8837879fd719fe318ef85593264ed0345d031cd87473000e76951169326ae4c8001172987b0991335a5a0499000392cc69d9330007f0f65c926400233b3e, 0x74839800063036e7c12bc4026f039600855fdc37e77c53efd15627c7dbc07802fddf2f0d718a43fc630733be5be4c5136a968014b45852001cb0042afee1bf3be29f7e8ab13e3ede02af997c28e00bf77c8f58582cfa22b5, 0x81a6fd5f32f851c017eef9ee1bf1f6f011eb0b3a22b569837e0a6fa431ced87a54245ded950837879fd718521cda2da03b816f08b46b57156c888b94c3d84c8d334b1aec35c685200114d49932000e7cb950377d3969496c, 0x1bf053b86fc7dbc079da54e00bf77c9225c633c8c6a912ba35dc68ba06b746e86300004f9600855fdc37e77c53efd15627c7dbc07802fddf2234291180a400009f7c11ab7c3181b73e095e23c0cd7cb0042af53efd15627c, 0x1bb058598a4156c1d6e9cd1d67f233db8a7260046800010095e23c3cffcb029366036e7c09bc05c7aa44ae8d771a2cb950377c2175d08500002012bc47879ff960526cc06dcf813780abfbe29f7e8ab13e40d37fd115ab4c, 0x244b8cfe31b8cecfa23e814f2f94ef48414800009f7c10ab7c3180804af11e1e7fe58149b301b73ef0157a9f7e8ab13e40d37eaf997c28e00bf77cf70df8fb7808f5859d115ab4c1bf0539da54245ded952e32e540c733be, 0x3d802000025788f0ce4b31ad62ac00052010095e23c3cffcb1b301311ba2ddc68d12bb254fbf4559ced87f7b55fdc37e77c4f8fb4318c6e00bf77cc7110ab7c0db9f78108a8a364681034dff4456ad306fc14e030a12a32f, 0xe59d1380025788b8de1e7f036e7c4180853eab19577b55ead57e9227e9ced3e32f699beb7ca5461f036143ed43037f80c140266fde005218cd9a3886310ab7c46e8b680ee21168da28255b26c91482af409ac5a511db1b3e, 0x273d933db960d0e60ddcd5ce59b2953a575c5ec94d770a40009def5273d90818c62e60940013bdea4e57bf5ebb215fc33f4be25e4baefc7cc06c00770df9cb3a27004a804c371680260039629f558fd39d813001df3b86fc, 0x8767f29b0030004ef7a939ec878cb98e30c6000297048220949def5273d91e2ba0cf800dcb0683774a894a3fd95c240180004a4ef7a939ec8f15d067b0a4e583439837796801d2a74a4a737a3f0a4000f2bc5740e989def5, 0x10600031b4f4ac20c0003c0c0008297043f7c7b8fd0a04a4ef7a9395efd91e2801042e804b8037309cc3417372c3f4648a2a54bbd7669677e275d2f6cecefd39f670699d015f0c8e7618dd19a1e870361473c30cdcae3aa1, 0x277bd49caf7ec8f140082112ee61398682e63f45152a5d8efc4ef6cecefd38073e699d015f0c8e7657031f35363d0e06c284a9cf37d1866e4c5d509698810b21d8833f818c00538e087ec53f1e4b73f84184622803011e04, 0xa40009def52720041081bde8efc4ef002b8b8801ef90060000e93bdea4e7b200278a004303a007809429704006e9831cd5cf99cb3639674af09d73a90d1b38ddd77a544a4018000060f0300020a5c10fdf1ee3f429fcefc, 0x78fe77e4ce070fd21fbbfeb5d71c36f9e023e77df357cc6f82906304ab7e852b60d1b31cbe7be087ed90f1e04a001e2ba07313573e17672fb2834000277bd7b20250d19f1cc0250004e5e29cb24f3983180027268c813b1]
private def sub_c_0_6 : List Nat := [0x7dbc057eef9011d10340c68e3a3485ad169020c0023672e1a00023672c18c0077e12e0041283c0a40001083c0a5cf41e0005c8468290005c84701e000ef409412800007d8c9def5273d742bf4e83bcc57b80200208430097, 0x772d11f2e81358b4ab45665aca4a9d53811aada1eadf45b811ab8a4001bbd4a88d000021e29d8d17cb3a2770df9c01f786e56abf77d218655a4b658631079ef3e308342eeeaa3b610a00396770df9c00372afef90315627c, 0x55ecbf9aafddf7be7be27c7dbc047ac2c6ae320d62d25ad4e3020ae5be4c55b3403d982ded8e60008d84e0c80008d8488ab000021e29d8d16ee171bc3e59d13b86fce00fbc372b55fbbe90c40c559ced87b2aef830f73ee5, 0x228000043c53b1a2de18c2cf8ea031e5f570ee497903000021e29d8d16f0f96770df9c01f786e55e291db0e61859f1d43db0c6ae07300046c30861000e58fbe0600878a76345bb612fdc37e7000dcab39db0f156a4971abe, 0x868fb780f35df7be4733012288e5db6e7773a04d62d2abc528c3c561d411a77085001cb3b86fce00fbc372afef90315627c7dbc06068df828328ec2e365e021e2f4412e40dab8c86106b1692d6cf7579a406330e395d262d, 0x787cb1f7f7cee1bf38006e55f0315627c81a37e0a3ede02bf77cefa770214340c6107a35b3097d088e5db1185be2919f085000021e29d8d16ee042ae3e58fbfbe770df9c00372af818ab13e40d1bf053bdf4456abf77d218, 0x5fbbe557aac010f17be744ca79908190f0c6d5da43a41fb4907e80046c3f47e8005c83f47e8005c7cb380770df8fbc372fddf2ab0043c5ef9d1356e815de398341ac5a594eb02d521f4908a0005c84a473000010f14ec68b, 0x94319eb4114000fbddc0eadceee5a23e5d0328569568228003be770df9c03963ef0dc149e23c3010f1745914cd240c00770df9c03963ef0dcab0043c578676345885228ee734e8e12eb587e8686cda004280012e76396700, 0x194805dcb44d02450d62d2acca4a9c53a15c2362e2b66aeb7d9f0a4000021e2f7cee1bf38072c7de1b82968b788ed9dc6e77cbd115ab4477230d7eefa472b8d57c0c5589f2068df829ded0c4347dbc079aefbdf245277046, 0xa4f10043c5d16ee5e1f2c55eee1a03a825fb1b6ceda78e40c0000878bdf3b86fce01cb1f786e0a5a2d71bc4818af957b2fe6abf77def95589f1f6f011eb0b2068df829d115aefa431ced87b2a472ed86190377029373ee5, 0x559ced87808156a4bbe0525c6af957b2fe6abf77def94f8fb7808f58590346fc14e88ad77d218ef7ae898e81d586b169063a71996ce35767d8248180012e021e2f7c0a5a2de22ace58ee7472d62063f434366d003f40077c, 0xa4f10043c5d163f44bf2c68030834366d0040c003b976d9a773bb81fa0011b398148003be770df9c03963ef0dc149e22af818ab13e3ede02bf77c80878a217640a41fbaef5d1032302140072c7df03052097ee1bf38006e, 0x781bb22ce8075445c0001dd9c4500000810a291e2f7cee1bf38072c7de1b82968b789d115aafddf4861953b91fa40c97914cb672598863ad240c0077c0a4f10043c5d163f5dcbc3e58abdd412fcb7b676d0632e84500077c, 0xa53ab0b610300025f9db0f156a4971e656ae32230d143594d6389a1cf62140077cee1bf38072c7de1b8293c4786021e2e8b5c6abc428a420795116e5f436ea1cf9fe5fea5f641fb229c79d491777daec613b810620c00515, 0xe01cb1f786e0a4b8d57c0c5589f1f6f0181a37e0a3c478620c67f4456ac9cfe46757ccbf9aafddf7be47ac2ce76c3fbdb2a01025c55eba262a48154ee10a18f56103234290690b23939529c9ac10a00081eca1cc468004e5, 0x5c719d57c0c5589f2068df829cd57eefbdf3d115a91c190290d66c5d99b2dd24db1ccb5a79524414396b16013124a40068b5c6f132a22dcbe86c8d39f3fcefb646caa2b165e011c000f120abdd96c5209791a001df3b86fc, 0xa5a2d71bc4e88ad4640a435830f56bb8dceeef46cdbcf6d9861800ee1bf38006e010f17be052d1630de272c5fbbe5567445de3983467b776ee1f2653ad0b5487d24186003b86fce01cb1f786e010f17be052d16f11db0c3, 0xe59d13803ef0dd031562af56abf55f27c65fbe77dc0d7da37f80c141eb0b0293c45c7a2de18833f833d93b1b8ce215db1290c630f2a22dcbf9f0d611a8e27657fc5c9b6804f393d90a20c0000878bdf3b86fce01cb1f786e, 0x37e020e0085149ab4346535fbbe4732ef190f17a22d621f49061800010f17be770df9c0396735026fbc37052d16f10419c055f0315627c81a6ff5dbb65c7d115ae54ccc6b1690683b3a026db6610a0039a80878bdf3b86fc, 0x78bdf3b86fce59d1380735026fbc4186e818ab157ab50a49f1e22e3d17034e01bfd76214640a4358b4b56868cbd94dc8a1b743b6461cdb25ee7ddf0f3a2a1480077cee1bf38072ce6a04df786e0a4f1041aaf818ab13e40d, 0x10bab67933716973461800eee91042800e581489107a47a25de200878ba2ddb770df9c00373ef026b8db0a545200e61f34ceea28470756e8811f989b47cae31a4dec203b95428836852af0164302020c002164e420c00008, 0x84b0f8508a9df4383a2047e626d3be083dcfb9b628c3684be0428883dc7f0fe8e66d24a721e0202020c0002892e4a4001403d34e073000010f1745bc40a448b96770df9c003734ceea1e81cc251422a77d774eadb9f62bb8, 0xe001489106e7de1e81cc3e69828452083627c7b421fb186f95a4e99dcaed5cd022cf618c110003b3b173d863186000040a478825de2e8b1faedb96770df9c00291220dcfbc09ae36c29514807a07305cdeb4cee8465e1f75, 0xdf5cb03d00878a214440c32640001449d186003bba3a1060004bf2cee1bf3800522441b9f787a0730f9a60a1010f17be744788b8f458fd0448b72f91c23418d7fe7c3f73b38f02200025de200878ba2ddb3c35c7cb3b86fc, 0xce4f80341350440011b1512a8003bba1f2a20009977ce5814891770df9c00373ef6981e81cd5135037c041341184dc6eeccd964fb35c742962089a00003a66ca5800050afc9b80046c1749a0000a448850f70df9c00370a9, 0x142383ab008ef9d100623d0466801067c7c01a09a93400025f96770df9c00291220dcfbc3d03982ed33bac2587c28454efa4a8383ab00878bdf3a20223b0005d00210fa20dd33a5651b68ea93226830caa1370188f411820, 0x1b04d5e22e3d16ed9dc6e7dcaf95a4935001cb3b86fce001489106e698360110971422a77d07a010f14ec0017401f441b2874c4d09ba6f2a830c460dd571961d19350001489172cee1bf38006e699dd43d03984afbe1f254, 0x12e148910a1ee1bf38006e153beb9607a26a089e20010fa20c990220000201115c78a7634596977008800097788021e2e8b76cb8c29122143b9f72be56925a400680ca61a0ae00012fdc37e7000a44883734c142021e2f2c, 0x10f144b82200c763458c81fb9500300004425c29122e59dc37e7000dcd33ba87a073095f7c3e1422a77d2541c1d58da00878bdf3a23c400c0843e8836504c89a1374029bcaa0c3118377666cbcf99ed1a2867c0b4c03000, 0xe001b854efa0102143786f0008d84bf70df9c00370a1153beb9607a78a2444406f4a24a437800010f140377ed16f1029122143dc37e7000dc2a77d34ce581e8646541faee455e8e0de944463ab25396c4292f1b0d0011000, 0xe581489107a00c08839f7e143dc37e7000dc2a77d008156945d586f0fb997560a40de00396770df9c00291220dcd30378d800ddf83d0220e628454efa0102ad28babcb6f1745bc4772d009787d00001bbf052244287b86fc, 0x232b8d2a0225201cea89a8eeb0961f0a1153bebab77ce881a0ff8ddd5a214443b897e4a7468b4282816764e99e5a48ab1fca9e2300072c0a44883d0060441cc043c5efda2de20a1ee1bf38006e153be831bab5e09443e800, 0xdcfbd2a0225201e839f56cf99ed1ea869562ac0007d00ddf9e200878ba2c378fd76ddc37e7000a44883734ce583608e3b8148eec4667b1220000377e788021e2e8b0de3f796770df9c00291220dcfbc3d03982e6f5a6774, 0xe62d31f78a9eac0e7ba7754a804f7d6f9aa305ca21a828fdb616806efcf1171e8b0441cd483610de464de8fd0fa24442888252815288ab3fe23244636148298be8b400c00379cd61680003e806efcb8f96770df9c0029122, 0x6ebcc4303a068b9f33da89e08d3d52681520d85d35d8570e8c378005c83dc2900046dcc7bf06074000800b9866535552039001debaa022000b93a0813000b90eb008001cb380770e89bf3be00878a148911b408e1b83d0a1, 0x7417bd4088869f399ad17c9aa0f68f0147782473614b74cf1d5368ecdf1a9da3dd387af4440006b4d673c891000afbbf00278a004108600f68e1a1c51bde220460005c82d8440005c84083e80046ddf8016cc72eaf800821, 0x8db7e73180611df5435e9c95009852efc00410b750c0e80016cbd98219213820de1f5d89602e62315b0885487b340cf20e2e995c6b374647a4b50c1421bc0077a45028400236efc009c139757cfa8008216ebcc5e2860, 0x8a8a41b08cbb6e01000704008015da3bcd1d9b1d3004001cc9a628f819df8013c50c0e8000aa4687a055b6a874c7b359cf243a8f92120a3e3432ca8ef278a41b0d90118286e708c001de9178a1001de90208c000b9093888, 0x5c001722ca00a0011b77e0020861bb75e63bd201c3569811d47c0c01004df574e4a80e77e2be045d554feff81c009e28607401bdcb08868b398b552a118d3d448a53cea066ae7cbde0503139730f12f528040f08181768e, 0x440152b02e549a05d300ce64a7f7f80278ae584452a9e4b07641f04121bd483619541e18a382b701bc0077e0c0e82553a3629b6ae73a50f0003bf060741c104fe7b3c81bc0023657ddf8008216ebcc4010601e8d3dcb345, 0x86edd77a731004f144b860e7bbe60184786afa947808699d3a0640e0269521fabe99dcd4110d1e6cfec1c8042ce52402a5605ca93408710dfb2f662c17058c00200046ddf8303a0002085baf3186ad3023a8f81804c1cabe, 0x142003bb95d13e000142fe118000143e7110003bb8370f0003bb8701b81c4002b283a1bc0077e008fe412efc05c0e402000051d641c8000e0fd817000e63bd21b80400a0b802000051d84170005c83e40280046ddf800821, 0x3f62a4691ac5a5c7a67d391502a0007281f42a400236efc181d0002248e9a6ab98e031a5d26cb570495d18a59e5a8454ad2c34294007774182a40077e0c0e80873a5a47b69d18a5001c05a677e0021803b3290ec003bba19, 0x61d838418005a9df8303a074dcb92a42a05c2ac7d8d316d739f0a91156003bf060740e98873a599fb68d63a3e099545b000855df8013c50c0e83546c80543496380cc0aa45d1dcedb4e945580046cf15cb9ce24b9ef64704, 0x8d8da34ce91df8008210c0e804b8027f3bf3ab07a0e21e02a88811827ce08df08fcd77d6f98269eb976fb106285f6a54e023d6168769aa491cc1a5618e996a48914a215cb4f2b0e2a055ad2e09a832ae7b74631b6c90a, 0x186268a896726e080060200000a04d09a0008dbbf060368fd00082114a2003202e74000b3d8decf9c10fda860a6195cc71eb81a59d186d4472aa270aa1540011b02e3c81909b8640001c28e8a8001ddd1e0a50000a3b1085, 0x20843000486c1bfa41b405c20f7a437110215fa3efdf30fc528a8100080458aa1860100077748c2a800236efc004109b4110fd042ef91502000fb4cee8311f909764a29602bef2d09502382e004f14300aa614e592c6ca, 0x1dddff0b6001ddd300ab0006d1fcef4110fd0173c51162a86188b001ddd600250001c24d004001df80203b00600c0077a00600c0077e008083ae0250de20c020005c820c41800df30787c8830001c3ad820001df8013c5, 0x135b28010000506b86800046ddf8008970060f0173f3e7a3137c8a8c52081fcc370a90ae207350086d012ef4110fbe128a1156640570607e8084528800c904c5b40d1a00082ea5826ee59009e7cf79f02993db69224c305d, 0x13a174321c1119c043b1189aaad8d2b0c19d22400800050fa0320000e0f342e80046ddf8008970060f0173f3040010da00278a0843073ddf2310528a804afe77a08880afd2cb8800c822c2e8c32a24dc060651a19f0b3b96, 0x78a1a0ae68bd1aee03b00005149c3280000c0800202e3680ec12c70df2180000037860f0000025c60840000278800c0000600200800236efc180008977400840183c0760b8100047e6009b70c78e1bea06c281422147c43f, 0x7de9531485488016616804e60c868541114620340095339b278488b45b199ba2a30997c04d000dde9f84580000c00d4f81fdf8fe77a4050410dca26f93c8010447743690303107b47112c40119100003bbb8a10000001003, 0x14a1ec404a9194a8ed9e546c2268000210061d8fdf1e64342a08e8012bb2784a2d5472a6e582a14a0000100604200c1e29f03fbf1fcef480a0821b944df27ef8f6f70ca88c3b1e9280188f21da1106d1f98b681bcd8d440c, 0x1bc003bd23b1b8001727651a0001fcef414afd0440c3001deb130a5000018010030427ef8f321a15bdd4f81f7e66d0106fc008fe714862de90dc444052881505b40cdf310206befe6c79032a5435104ced2233d2568bf89a, 0x6c3dc0077aedc3d0002e47663800000300c0081e0217f3dbf148620f70dc2a440e6a30d5f76636802fa88d07e7d221636e1b8793a70de1a32092a7362807a6eb3fb9530832a0ae5670f512b4db2a394c34441a00011b359, 0xe90fcc176f900bbecfdf1e64342841adf18d1c47a40be9dd412a7316983dc7d16359240aeb5fd309950244448ca2c47b80046c5f8810002744ef7aef97d5d3fa38f9691078630fa00008403002e91cc4728cb841810be963, 0x3a649c0000600408d009da248000108a74b74409100046d24087000006084010063f7c7990d0a1343437e40b7e7d21a602e071d3a1f25487fd7157b26613be4703bf8e3c05fd85284a3dd480a7cb23e92e0f700008403002, 0x60f01080200d9fc2b888de837e0989fdf246c2ac353f7c7990d0a2647f01544e26856a54135001ddca19340000840180207846cfdf1e6434296ff4aa6d6fcc32d2bfb9507e89ed17a9893b4ed2d8c4cc9320000ec942ed, 0xc1561af470ae2237a0df8264906309fdf21d89a9321974d4d66541fa75345ea626e4c800001788f0c1002e7e631e1414410bbd08dae024f9fc4e83b8e0dbb7d0a187f034022e314e32e541b2d2ccc4ccdce3a62c89b800, 0x21744099000de5bbcf30f7000084030031347ef8f321a143437e0f757cfd02af5a86a15fb8f47e5c1c43c0880729504609f21dbd39aef94f43196fbee23619219f011ea20616d14540488992d12174406800004200c0103c, 0x1860b8388781101544609f21dbd21af35df27693d0c65be37f973ee2361928a4134a9c04920f585a4c83b13c1972a0a01acca83f74592726fb26f005b93050c0000200c0849aca85a456a3b13c000084a01ac8ec4d4002d1, 0x3096dca38005c84348680000c15df574e02651ca580832e017b7bec02600172753296003bd39228e0000302e0f41c42b3f3119cd42b000eee1582b00004200c0103c00c340510f71347ef8f321a15d3fa434c57c15e00bf4, 0xef51f8aa00046ca20a8800ef406c0d8000420181e00319639409f350aefaba71fbe3cc868575a03d0bddfefceb8c99c30387cdbeb7c883e02fee1f195ea03d0632df613810b1ad10ed9fc86e50c6c1f11c97d07f3da360b1, 0x897128aa48715c5687316730d5e0a880000c00c10813e6a15da63eae9dcc4510f73f7c7990d0a1ca32ca389d2970315781bdf4afbaa9510450fe0c4ce1b90a39b6fc7f61883dc4b2a9208570e6b6e618a380046c550aa000, 0x2a3d680f42f77fbf3ae32670c0e37c8831f4fee1f7501e83196f963612b24815fd3081162246516250c0000600608409f350aed31f574ee62274a5c0c81cabc0defa57dd54a882287f062670dc85095b9b6fc1bcfec3107b, 0xc6b1694a8286000108061343407b8a22867a453c4a8eca412a14705c1e8100710f0221f980411843b7a13c1be08e098d0000019f5057e9c51c00021006008030d01443dc4d1fbe3cc86851430acfa82bf4e69804f9a947, 0xf001021007951708cf15d4db0489e1fb0f745b0dc117093739fc54efb3c15600000c1e0025c3c0440ef418c4ca8a076d003f493e8b2a20001e02128795053a5b27879c910cf15d4db0209e87aa2986dc224400010802, 0x3f7c781d9b405c1e8100710f02202b4367e61540208c13e43b7a047e6bbeb7ca7a18c37f976fb14219209a54e024907a88185a50f2a2e1244544678aec123f745bc5cfe5a6545cb3645a400021e5c950a18cb2ac4f07b969, 0x1801821079be91cbeadf81f0a01752ec5e4002b29285d800021005be4b99402c7255a410f2ea003bd7642e60000100628e15fad3bf70dc05a674f027cd5f501edf8f984be5035e4356496b0000840183c0040186809a, 0x10631b7cc711e9d437d75a77ee19fdf010167ef8f321a148e47e8afd172ede29755920da3290d21e6131b68012aa0b64de269c5ec000060420f001a8feb9be82bb4ce9e04f9abea03dbf1f3147cb3548a01af12e5d91c976, 0x613d737cc712d61f0bb3614a8a437d2397cc6561288318c3d3ad3bf70cfef8080b1a07ef8f321a142be5d97b2ea8b632c3d30833adb9750000840183c00c009f507f0aed33a7813e6a07b7e0387cc65612a8f28f0f984f5c, 0xe3c268681690aed33a7bea027cd40f28feb851fad3bf70cfef7cc71106318b5979df48e77e07c070f98cac2587cc252a1765205d41b0f79ecf80b3c652ea000018060420f0b4857699d3c0989a51e51df573503dbf01c43e, 0xdf8f9990d0a0f88e4bcc782ce612bc179000018010210aed33a7f312e6d22038e52ec000010060425a42bb4ce9ea3fae08318dbe638947eb4efdc33fb7d404f9a81e1a0268fdf1e2d65e5649751965d400003042018011fb, 0x1de922979000084031690aed33a7813e6a51df50d01347ef8f321a14079dfa8feb4e1bae3fbdf220c7a47118c5d49f1022ecb443b68012bb2791179e43ae4ba80000c084019fbe3c15da674f1065d9688dfdf404f9abea, 0x905672574a9b683f5b8e8b87aa2ae14ad062f631566c30a000030030040f010862e64790a3c3f0aefa8fdf1e64342a08876d0025764f22e13c8516eb90fe3f59268b1125e5ea59c6e05ee2544f1525f8000213d256ae597b, 0x55e06f7d76857d0621fcce3c9bfc11736df9cc9fd862850378bf223906616250a71ca43610097cfef1434188d177a07eb83d5a26800236502620000060060081e021eaaaf82bb4ce9e04f989474a8fa86539bbad9503f954, 0x61d8a5efa0aed33a7aafe630315f022e642740dccedf9d55f5169d1ba59e488abc05d4bf000ef58a0ba800ef4b18b4800c305eda18d00000181083c00400cfdf1e6434284d0d02d215ca3b4ce9fcc409f352ea274a5c0c, 0x1b85fa43e8b1fa62000006078084010030ed9fc2bb4ce9eabca5efae630315f022e650a06f09d03733b7e0627f204f9a947831cd9fd9e487fd57b42547d45d92b5d6ca99643f90d2a91d8f48d01b85fa43e8b1fa61400006, 0xe6cfecf236e2e6372438fdd165a746b9a7924047d8fea4b49960d805b4b60ec8fe001ca07f0fe0000181080200652f7d1e40aed3206755e9e04f9a94755f0639b3fb87e2740dccedf8189f507f2a8fe798abe045cc8f48d0, 0x87f338f26ff04409f9b6fce64fedfc8620db0a03b0decfe615cddd6ca99643f90d2a86207f680c30255a1aee95da2cb38898c51f4ce0fe00000c030027d41fc3b0576990304e81b99dbf0313f9297beba7813e6a51d57c18, 0x64342a08e80b40254c26c9885c2457904743188c46711ee538b74f733600379cda31000001b265bf810c28000420180180207815da674f027cd7989474a8fa94f9fbe3c26807b21a14274a5c0c81cabc0defaed0afbaac18, 0xd920db848f7208895d09a028200379958a0868000003078008030211fca3fae0576987ef8f09a01fbe6388fa28fd69dfb86e021db3f90dd47be9fd8f4e9e20c631762fa5ad1cbea027cd40f6fc0f80fc218387cc65612805, 0xd178b6f40fd4ce4707f00046cd44cd800078018010213f7c7990d0a13403c2b8fe51ed33a7f5c106318a3bea027cd40f6fc0710f98482730bd69dfb867f7be47a4712ec5f47d0a7df5c05f34110ed9fc86ea3d0066c4a941, 0x401810004111bd06fc1313fbe8d92519513d5009410000181083c006008fdf1e13403cb9bea0ae51da674fe6204f9a8fe03cefd47f5adf8e1bae0387ccfef7c88332a3d2388c684a10c7d17614e5f4b594121f9fde299b, 0x5cfcc0786ddf807c3d0710f01544408c13e43823ef4df5be79727a18c37d2a064827c0413881217444a0897cfe1a9e2e8b0d4000030030040800202e1fb9532f9432341a811a014fa7cccda270d40027ac76894044cd800, 0x2d1bf1977350c4504d719b280438006f39a46b8006f2de0800a080000c00c1e0200080b9f980f0aa22023ef4e5cfe53d254df90343201f1bfda380d110e304d2888c04f3d500943ca8b868860419e4380000607800810004, 0x1011d8680cf3f80aa259b10000f0030213f7c784d0fe0d41db3f820368438636f486e222029448181eb7cbef0e6790b4476e6a500d710e0000f0030020427ef8f09a1fc1a83b67f040010da00f21dd120607a7de07c14873, 0x7e66d3a240c0f42d99701f101034126fc344fe6099a8820340679fc05512cda8007c4688d100046c090120000420181e10e27a7ef8f09a1fc1a83b67f040010173f336803d90d0a01857c63413de809c4407a16c6a208073, 0xc4dd151c133516dc679fc05512cd100000c0b9f98200aa220d2047de90353d1a4000018109fbe3c2687f06a05cfcc1000f6434288713d3633d4da85511069023ef481a9e88700046c690d20000420080303c2b40800202e, 0x80b9f99b4e890303d0b608efbc0f87381b0a07c2542d1bf32a6f9e6a189ba2a33c9cd8c85b782633cfe02a8966c4000210060181e0200080b9f99b43f7c7990d0a27a693a240c0f42d823bef03e1ce06a542d1bf32a1a2, 0x376000030033680bb7a3f9df80e410428e7bc047ac2d0090346fc130dc6d4dc9bb15c46ee59bb001bd1fcefc37604a8a60008c6ec0042881b12e2159cb976dcc31bb0000f0679fc05512cdc800eefdd8da8000060181e020, 0x11011f7a72e7f29e863254df90343201f1bfcf780871826230dda0128795170e0419e750a8d14d4c3f49be8b21c0000100604200c173f3de8fe77e01f0e2230100044f50346fc13e5c950dd8232872a32a1405c3812c01fc, 0x37e002435950846f8001bb4361988648637a00010a2569b654dd80004229c72db33620000302e7e608063881851c047c0643440001083c006018011fbe3c2687f06a0ed9fc1000405cfcc07b21a14438538e5196688d8855, 0x345cf77c8c404a790543f9c5218861ef486f09414873e5f65c444050a816450e544a85a39842d156dd151c13bb76d08c9fc0546c4df06a000084df5d7b207a4df00011003cdecf92ce6f8dfa1b0cc7d2569be0000f17514e, 0xa4409c150e5c007040023638070000777ab07000000313415444047de84386357837e0017093121c000030200086d2067757df65a1f8a11340001083c00c00cfdf1e6434284d0fe3680b8103f30081a83b67f21c288648e3, 0x3950be1fc0c071d577e0270da1fb0c1c1001de90d1ca0000182bb4ce9fbe441c7118c5d8e4000006008030213f7c7990d0a0255e0636f401e1a8da02e0406fc444057e60121bf740f42d8a211903f0377cefce6c7003dc13, 0x181e00304312cda02e040689f9804e7bbe462025150fe71486d187bd21bc250ec07f97d970a816450e7f90e952168290e66c4df2a36247a4dedb3396000108060067ef8f00f6434280957818c705f505728e72015b4c, 0x27cd4a38ae686feebc0c610672b9b41839600003057699d3f98c2f0450315f022000084030033f7c7807b21a1512c510c939615ca3c71699cf77cf4f0a472b98c2f0110fe0659657dd559202204f8d6da1b137ad0e7c9bd, 0x1fba2ce8b94587b244ab01c387380003c6983774b3333395ace88000060180105728f0fd923ea071bf1fcb4c85f033aa89d0367306461839ba074b0fd2d3a2ce7000078e5161ec9c3ec04e680046ca70e600000c15da674f, 0xae51da674f390729b742f0110fc1173d8180e0e5852eabbf01386d39d658e580000c084018027d415ca39c83950fc1c6fc7f2d33a7813e6b0639b3fb85f033aa9cc1910384ea5450cc92da0ca2ec738b38e68c5640c0561, 0x28e7201c1ca87e72c000060060081086a3f7c78de9cb0760b8103f30086fc8cf68e7bdd3a595b8e031c4472e1190377a2541be31a09d7804eb84e74a137a0011b54439c003bb95b2b60001080637a7ef8f00f0d4c86853ea, 0x4f4318d12540c95e380ae15c1287441ce5a242cad4f53aa0011b2bc3820000182100c008351fbe3c03ce09bd0188f431578df872c170200f41c43c06e7e60102a88811811f7a72e5c237d2a4a1826738139bd000019f5057, 0xd93a2384ba144b432ca8ef37e000030020060841e57805ca30ad1e97e60ee25ca99dca8ed9b61377a0784ac3d9274c7d9d8000049a1ca93ac000030030040841000405cfcc0f86e0f41c43c0553822204609f08fbd37cf2e, 0xf61fdb2e883aa00001006006084de86a3f7c7990d0a8226d01702037efcc021d5df8fe714862187bd21b9da518222029440a8164d09e9819dd1f78b6df310216c18232950e073650c1da099a83ac7603d82ad005ec4aaa3, 0x4a8a19f529f3f7c7990d0a7f3dbc310c303c20ce602257d3a3aa8c8cfe754f49bb3ac6ec000060420081e578045cc82bb4ce9fcc4fdf1e8227a4ad2238406ef84ec912ab06f01d83760015958d3b000001f6f7f30de41590, 0x3960e1a600f87f0fba7f5c1c020dfdad15be37cb19668f06f40002100c1a8fdf1e643428de9bf7d415ca3b4ce9e6ef7e1cb0710fe1f75c1c020dfd8c65a237cb1d78024b7cb3478376000030020780842bb4ce9e04f9a947, 0x5dba0168e04b00568750000060080303c043bf00f9fbe3c6f4170200f41e1f98040aa704441a413e11c646f4df3cb970ae0cfe9e92a681d1019184394365c06546a6216f54741bf000084031fbe3cc8685012df8fa82b947, 0x766d0170200dc1e8388780acfcc020553822204609f08e3237a1b5e6bbeb7cf2e4f43186fefb1426892a06486704e7b308e023a8580cf1d03d704ea685a119ca681d1c3747eb998dda2c80aae735315dd84b6d17dd38e33, 0x84010063761a8fdf1e64342b7e1bf1d4fa82b9473960e1a600f87f0fba7f5c55e3837c8833aaeff80bfbea03d2388c65a21486f9633081167b6a384b1e12e0b18ca77000236604754000060060081e02103e1a8fdf1e, 0x28f0639b3fbde806e6775587efa8ee82251e188fdf1e6434283d98690e550e89de1fadc745ea62d2e534b1d1000084abb122807780003c006008640ae1d118b53394d027447ee8b3a20011b1dd3ba003805f1e9ca252a1dd, 0x99d9fce886d44720e4110d091a05893941d1a982400000c00c0103c0d5dbce60c80ae297a8bea53e747446800fe2557768b1125e5ea1d10000840103c0060183576f3983233f808ed1a8c8685714bd4714bf986e15220735, 0x1a23112a43f6e63a5ba1c050da034407612aa41b0e7fd9376039f09728c54ed28c7436ccce14044b430e891da733c8f8048001bc1801d1000084030020798a7b7bf986e152206f40c41a8fdf1e0ae294041cc037d47b40c8, 0x16c8e11e8734a903546290e6c56a09c103f9672e59e10008da969dc0008d8ac9590008daaa9bb00000c1e006004084351fbe3d044dd9dc7f3dbf14862de90dc2a440e6a120da02e00822202944186fce067747dfcc05b6f9, 0x3cc094000015c72a2678cb3cc00001e88978b84236093ca000141e23c6001cf5923c400003003040010171b46dc0951c0a8d10fe461ef4e5e22202968e60dd012800078008108060ed9fc173f3040010da1bb2b27703d3ef, 0x4084031fbe3cc868506a09078751876cfe0b9f98200086d01d825df5be528c7018e68850c0d8510aa1f94410a3e0623087dfcbf976f436a174f1f0134830c630df118fa4c00e50883d67ac13e6b0b92d9fcb387948c186, 0xe12e5390e8b1bbae614b9f794f236d4fc0aa22023ef4e5cb842d3f94f431a19e27df8ab9503770737c012800042018173f30400101d9fbe3cc8685238df5be6380c71430361443f10ac237a0c61beb7e09dfd3f84600003c, 0x5c080023f304a4606467f860154441a408fbd39727a18cb452a40d380191841b2df3c06541a221656a7a8250008da191180000840100300c0f0173f3040010da0480d47ef8f321a150443b1e104a4634068812bb27912ee, 0x89496c64c07b68801b8f211d1a04d52c312a3ee9252c11404a2c2000000181e0030043202bb4ce9e04f98973d73a99ca681d1c3f5b5a10c5c800002363fe7fc002e4cb87fc0000677e274fe800078008030210d47ef8f1b4, 0x3f7c790028feb872041ad140000010803078018010253fa06c2bb4ce9e04f9af310d451d2a286090531f51733f7c7990d0a297031579ffdf5da15f4ce0450606436e47088f7e732b39cdb3fbf90c41b6143fb906d9486c20, 0x840183c0040183b67f3fa15da674f027cd4a61477d47ef8f321a1475547f5a03da8fae386df86f77c9c8107c05fd8387cdd407a00f2c83182910d1be51a1f425612972fe8458cb1123c0b137a0001080604a15da674f]
private def sub_c_0_7 : List Nat := [0xc0080186a3f7c7990d0a090095f505728ed30a6254e9e04cfe81b4001db3f9bd297031579ffdf5da26702287fa8d1c05221bbf39959cd01a20314282f625764aee72897f458dd2f30a599a5573e3ac54bca7916e95e825, 0x23713a8a02a08d7f500000007a224aae1055826fe846400000010217de73a0118037a000108cb3626c400021078008036f9df47ef8f05728e7f4e414b8e2d30eaf5ae9e321c3083cffc05fdad12c7a8d6490d0900001083c, 0x1430a8627011eb0ba06885de837e09be93690ff978c336ba8d28a003f9672da53630c514f2c3d514c36e120000001801820009be4173f318f03614085de837e09efa0771c050c2a1883e02ebe93690ff978c336a511002df, 0x9f22c0678e8a6d82753394d03a387e9b60c31ecdf8000420f00180200d1b4641fbe3cc86851fcb396d29b18628bae753394d03a387e9b60c31ed0200000c0f0109b105cfcf7c82018f0a0a272e009be87c05d119cd41dc70, 0x841e003004018350252824f47b9e40900b810159df2fcc63c0d8500137d0f80ba23042ef41bf04ca272ee6a0ee380a1854313808f585c7ef8f43f37a09c6467f7dec86851a218c800d92048dab44ad1b1369cbc619bf, 0xd47ef8f321a14094a09e427a3df7d6f90900ec17020008689f9c702b231c508c881b0a21543fcfe510428f8188fbf976f40bbc04630df1183d609f3585c6c4de827400568d920437e8206782a89c09400003b697f531a08, 0xe88fcc63c0d190800e7140409286274955c27528a6a61fa4df45a080008d84a204000f11e1ae33586cb3fb98129a044a00004256865c4e400001fce2986f100241bf000f89ac0480000182b813699d3c098000040181083c, 0x400101d8251c61a82997c3f7c7990d0adf5be77d9598e031ca20851f0120640a1e886d42e8648759fe1f88c7d3c04fe02a19e82007827c0a739288449435ed70a080000841e00300c00b7a3f9041be81d82edf31c050c3f, 0xb6e11a2103e4fe84d0f8008853142da13001cb8da03b788f0f64a133e02c8e9a184d00f90f03e0000a2d221e0001c22ea18001b279a93398b7a76584b4260000100304203c13e0439cb8650a0c0000181e00204200c173f3, 0x16474d15800788b808df0178689f4b68d450ee1cfe8b780efb156ed45000380d36146958463e905c0ee3872f3689fd09846be17f46613344fb29a8379215344e91304500001daeb24a74d138003ce78cda3c4786b8c538cb, 0x13aaf04e67f87ec307c05d1186977a1445c046f977350c9c047ac2e7d3034cbf2f868b8e9b25614679cf3134364600f1a1f9ea8a364a2fd17a49db3b801e96f73a8c7720faf284607c001e1a2bd03a5a20a2f0000ec99999, 0xc6287c000210060080303c1fba2c1286a0a6080dfefc03e1e82a8475c20b9f9888de89e83207813fbe4021c11901c4461fbe3c5449383ed2c279ca6a643e0011b0017880b9f982018e0ee3836edf4286152a078601214085, 0x78d4976e3145e0000102107832cad0c869ce512fdf04500000302100400c1e0250d414c101bfdf807c3d07813e2237a0c64100b8376fa143bef7c8043823202a8477e61c44603907681250ae1c123f745a1f237a01a92ed, 0x451a9b6485b468c4b4091bd10b46c021db104a4cc9290000840180200c0b9f98530406ff7e01f0f415423f2e111bd13d4335403183c09fdf7be4021c11901c4460390765f0fdf1e1fba2d1789e07d4db400f75a36011a000, 0x5c2b824aa28d02b476485e9eb2490e9290000181083c0060081297c0400110fca8196568fdf1e0d40b8299bfdf81b80f87a7e61c44605508e2237a0c6e5c9503c0df82627d0420c8da9ea19efa143be4e08c80726d304aa0, 0x7d4db400f7216b44d94d09ea945040000040181080304a1a82982037fbf00f87a0f027c446f418c820173f30aa11f976fb0910b8020df826950e08c80e22301c86e36838cbe1fbe3cc868520c43f2a23695a1964a409343, 0xb38821a7394be1a07470dd55cee7459290000081083c00c0b9f98250d414c101bfdf807c3d05508fcb83c09fdf6122171fbe3cc8685129b382237a0c64109e8327010ddbe8508043823233fef90e238cbe6a6d925144ad54, 0x95009e36a1f0c28300002893287c00158b4c870006f243883000021004018a015a9508200002100c0f00180205cfcc1286a0a6080dfefc03e1e82a847e5c1e04fefb0910b8446f44f50cc021c11900e4da1fbe3cc8685129, 0x401542382e7e62237a27a0c9c04020df8279fc4fef9df46d01d9fc465825b45f74689c45f536c6661976e80216b44d94d09f69451d0007c4a111a00000608403002729a39cc901d02ee4100044100b8fdf1e4188810e180, 0x44a4173f304a1a82982037fbf00f87a0aa11f9707813fbec2442e0082237a0df8269ea1986edf4284631b5382320388391c65f0fdf1e643429a7394d03a386eae1772e663768b202ab9cd3bb4183aace23a1d40001e006, 0xddcb8b40250000180183c0040947186a0a65f0da02e040011f99bfdf807c3707a0e21e02a9c1110230238c8de86d79727a0c90cc948ead4db247418312b350f36ca08ca8102442d01a342dbb898ba2d570ea00008403003, 0x7e67504f5121cd4e0cd8a74040011b129252003bba022520001e0030041a812c3d5ff9b733bbccd8ecb45bc87963747500004200812e65cbe8b57fe6d235a2de43cb1ba1a8000060d40942981305c080753f337ec237e254, 0xf037e09f2e86627f7d0711186d15b660372a807ee8b78b9fd28c7614e32c825b708c8ecbbc439b019d1d80000c0f00fe7134019cfaa3a4760000ecc84740001e00304280a1eba1cd8f05d4bfd41800003003042b48d602e, 0x180182e7e607c3888c0f415423f2e4a8b85066590402237a27a0c88ecea09ea248f3363c1778ff506000e025e0bbd3c17310e6c067478000030030040f01082e0dc07c3d08836b964220200aa11df9ef44f419380804, 0x8519c7362a3142f0455b9f7fb04cd412e778328d02b641a508dc880479751c3a3b0000768b23c0000187506a05cfcc100043680942a88834811f7a3f94f431b7e40d850190370391bfcf7809298266887a9240470b50623b, 0x49c0011b35a4980000302e7e6080dfefc0dc9112a168e5c9180000605cfcc2a88808fbd3973f94a9bf12206e48a0011b30c4880000303c0060b9f98200086d01286a1d48efa240cee81ebbabefe602d9e89290489521f968, 0x11a974002164d698000236738974000060420f0173f3e6a2303881fdf86d01da906c21cf3fde40ed5412c00000c00c1e0550400b9f9f351181c40fefc7f30ddb9b7449c1cf3f868149ab52900000c0081e020191a233fc30, 0x5609900000200c0f12324ce9e0b9f9f351181c40fefc0409120c3f986e5fc0262987e28455c13248953970470aa6d2082524b177c6467f62b0c0d40ca04a60527681100d4d5b6a9d0a2558080fd1b8712eb9a6ac98080df7, 0xc5211c55c370ab04cd44102fe2d8920ca4a49606467f8609753224ed00255a96c9d52bbaf81b9d162d4f82ad2f6dc12aa4400001801802078080173f3e5c11c2a8c8cff0c39a88c0e2930da080d5225746e96770d4f45df0, 0x4ba000030030780800202e7e62303881fdf8fe77a088ee891b38e6c782e7dfe92e778680c443d29c9740034c4953f17fa460000180183c004084173f3040010da246e6a9302088ce9e1c52212903e9521fc18df9cb850bf9, 0xd48321eaffcdb99dde66c765a2de43cb1ba1200000200c0840183c4880b9f98200086d012f351181c40fef8df9d3dfce290c44a797ef486e9521fc18110120bf8a1ee90b4ed0ab8266a06525dca999516a582330f45a183, 0x5462da147442d00103d7306e9cc5e2e7f860dc34017b12ab9dc06c9be0ab52f9bf0001c0ca1940000181e0030040b9f98200080952225d37fbf00f86e0f41e0948551106904f847de9be77df2e18c37cd10488270b892023, 0x6ee5a012f4ba000030020060f0101bfd163f44bc300eda035489548800003002007d10da40c7de5a0100040f5cc1ba23b090200dfe8b1fa25c4d4303c21db402ee12a8300000300c0840103c040650173f3369031f7a54, 0x8962680a0fd9eda2de2ea912ab05321d324c120000060040f010803369030103ef87e284173f34a8a8fa21680081eb98374e6207c11a01418898f52444bba2de2ea912a991e439fa06f0106000078377652ad6ff7c132000, 0xd74c04f51194183774a6ca4c8ab5bfb153d9739221e94880000e870b0291000021006f21cfd03780830000060060081e023402120173f3040010da03be89033ba07aeeafbf9825487e5a398b74546284559a84187f0679b9, 0x1422ae099a81941203d3c548825754880329ad9e539fa06f492200000c00c1e0210408ed22bc5cff0c0021b4818fbfbac3f1422ae099a8194120173f316d0a03d730e63d10b425403fdd062024253a0346b73100f255b226, 0x181e0030040841023b48b9fe18004369031f7f7587e28455c1335032b7d07a03fbf12a02e7e62db54bc910093b5da900e6ed8329d92b4f955cec2b9e9ad388007c4c153580000c0f0108200086d11da45818fbfbac3f, 0x488929d08c849da0538880d17aa5e58954fa8fd062440000080303c040010da23b48b031f7f7587e28455c133503283d048489a2d388680ec32052118861ab7420804880000303c0068ed22820cff0c138895d01a35dc271, 0xf5cc398f442d0950173f316cf15e467fd5237618095602ac34a26462b738f48a752078132000006009d968b796f206ea7300092047c4c4e4000018060420081e0200086d11da45818fbfbac3f1422ae099a81941e80fefc, 0x48bd12067740f5dd5f7f3016c4a41201f4a90fcb4731851bf050efa15704cd40ca48886e1eaffcda4b939273091ad9b98804c9a2d3892f0ec321f2ab97190c148361bd80900000607808410004369031f7f7587e28455c13, 0x345be8508c60e22339aefb348768da9c11906d061efc0ac0901d9ce37a813446a3d00b844aec9d52bb8dce8bc138111792754003c230e8b97a4e1ea8a78c8e833a7ddb4f282400000c0f0018020420b9f98200086d012a3b, 0xac0ef4069d12a8bc942ed24f1bb64e9308c3a0889c987a8ed86bc62e3822701624d2035efa3a568910002162e25c400070a628ec0000600400c1083c0401e82a84705cfcc446f44f4193808040f037e09f2e8669504fef9, 0xd94e119f9334e2a1d095be488000145a74e200010b0dc10b3406dd417250a262640000080182100c0f1cd02e7e61e82a847e5c2237a27a866a80100040f037e09827196193808c60e22339a89fdf7be4e08c836830f7e1a4, 0x3b409c7ee98735a2df985508fcb93d433540b841220836830f7e1c1d44110f189fdf2688630cb9ea1583888ce6bbec327011eb0b52a0c8cfe0941d9b94886c93243d5ff9b73389e790c469b4cf1ba8d07419945e33318ec4, 0x3b409cda0567e61c446735df69e8327011eb0b7974334a8704640c3df80947eaa0d17a61cd24456daa44f1d412b4db402344fe992e92ffcda0b5e44c5999b103a24400000c03021078008100040f01e8446f41bf04c171a4, 0x5e84b4231f88866353a00000c00c1e0200f41542382e7e62237a27a0c9c04020781bf04c4fef9344318122e1489453048cf488000108060060081e07a0aa11d7087813fbe4d1088de831812020008691040cb9ea37e0982e, 0x8666d061efc5ff9b55a0674749d4000020420180183c05cfcc3d05508fcb8446f44f50cf5daa00f027f7c9a218c0901000434882065cf53681583888ce6bbec327011eb0b4ed0c3df80941da64436bff36ab44e619f5b23a, 0x3482304fefc08fbd0daa083b5cd77d6f9df7cb93d0c61be284d106486704f808f585a120658279eba89226bbd11a15501b94e80493ab0d4ec19c06e0e0900001e23a17250a262760000181e02e7e61e82a847e5c2237a27a, 0xc00c0103c232080ca0c849d9fc7ec30d17a00df9263727ac5199c8c49e400006078008da02e7e62d8100044890c3421c04e80001e076d01aa44aa44000008030030420901282e7e6080021b40f41c43c056186154e0888, 0xb6696451cf64e8000030020069187ee8b852e7de43cadb4a0400002006f14340a4d17ab47ea7e0000180102105cfcf9a88c7f3bd0b3f2e0410dca20d1110d0c092795209f032c652809e40000605cfcf970474a49613e000, 0x1341cd7768b852f21cf848000018010207f3bd0440978606d0173f316d0dc329da2f65fcfe09a1340000183c00c00810bf9de82213a73505cfcf9702086e510689942329e53f67f861a0140e88520d853e1e10ca768ad17f, 0x9ec32d709ced108113c8000060f380ef421d8268a0cf134000030020060901282e7e6080021b409007f97efc4a90fdfce29e5c2877a43708e5a37d768156220a2059e6b04cd44103283453a097cb7aee183745461db40095, 0x508000030030420f0173f30f415423f2e111bd13d4330481803c09fdf42877c9a2040190020df82626950071119cd4d220836a094da0444eb279868e8d4ca951d06701b839410003e27c364a7c0000f0108030047f067d00, 0x41027f7c9a2e5c950446f41bf04d3d064e029e619efa142269501b40adcd77d8f585a3233f862df809570e88d026c82f1ce1973d6682d1d0a04a628b34309f227a75504c35422a547419c06e0e5040001e6a6d925153fd36, 0x1bf04d3d064e029e464680488dc04acf579203f4ee898dc18488a915240003845f522000503e20be17c0000f04f811468000433d7020cb510000030030040841e0600900311e87a0f0080021c105cfcc3888c0aa11c121a4, 0x118154238243488204fef9345cb92a088de837e09a7a0c9c053cc33df42844d2a01919fc129b239c32e7acd04eac3552e08ba8b354980000c008108600188f43d078040010e082e7e61c44605508e27f7c9a2e5c950446f4, 0xac0b9f9871119cd43c09fdf7be42a847111bd13d064e023d616a7c166030121a441068b972541bf04d3cc33df42844d2a00c486149293d92a104ac9f5080001e00300c00810a820c01200623d0f41e0100043820b9f9871, 0x47a1e83c020008704173f30e22302a8470486910409fdf268b97254111bd06fc134f419380a79867be85089a5406d02b735df63d6168c81669f14205e0b695749b70216a100000300c0081e0200081802423d0f4704641b4, 0x45f8c6e90eb4f8ab8e9ca5d8844527a9149e003bba4f49e000010060060f0173f30c01211e87a0aa11f97088de89ea198240181e04fefa143be4d10200c80106fc13134a80e08c8368a1262a8400000c030020421802400c, 0xc01211e87a0aa09010004348820441b50c5bf0e080c0f1bd06fc1305cfcc3888c08e27f7c9a2e5c9513d064e029e54128dd44110f1c33df42844d2a036815b9aefb1eb0b46403bd93aa5e4e93d25a242f33133217d42046, 0x7ca185489870000181e02e7e61c4467350f41e04f86273417d49ca530e8cb5349e13c61c000060401e82a84705cfcc446f44f41938087813e189cd05f223296702912aaa4c007772aa554002b6d0a279490000060180103c, 0x17e2fc0006273417e52ccc3eea4c000060420f00100305cfcd1e8711181803d05508fcb92a1ce19616c4a9b40adcd43c09fdf7be410088de89e8327011eb0b4021a44107046403b1669f13fa663a74db18a9230fa634d113, 0xf41e0100043820b9f9871118154238243488204fef9345cb92a088de837e09a7a0c9c053cc33df42844d2a036815b9aefb1eb0b46467f36a18b7e28dd44111278950b7a01421b208c61ee9416414a4f4c69a7ca18548ccb, 0x508000030020060f0808200088f43d1c11919fc173f30e22303c03bd31a687ebe50c276f446815226c889c793a65b127800ddc76ced80000600b7a6fc5a296f406883ca3f6fea2fd167940003c006018012820c01200623d, 0x188f43d078040010e082e7e61c44605508e27f7c9a2e5c950446f41bf04d3d064e029e619aa036815b9aefb1eb0b46467f0c493dcd05f5086c8e70cb89f16a22a7c17c52a666c912aa1000021734911b849b8b48c888d00, 0xbc16f4984800000c030020781800623d0f41e0100043820b9f98711181542389fdf268b97254111bd06fc134f419380a79866a80da056e6bbec7ac2d36a320316fc50961e0b4c5ba4118775f05080001e00300c00810860, 0x2a31b8308cfd84a351021f17e000010060060903002e7e6080021b40761200623d0c41e8388780ac154e08883482304f847191bd0daa08e6bbeb7cefbe5c9e86f8a134495032433827c047ac2d134a813ca825102fcf2a84, 0x43fb08fba820000181002e7e631e14085de831b80944344544996882a200003003078008120483c9be41002e7e631e14085de8318a2060df4284d142a1880107c7011eb0e84d43f7de691041591901782de81d1da4d708fd, 0x3690361fbef85065c627011eb0b4adbe9119cbcac8c8cffb2754bc9504725426c28dc888ece9d76c6c90fc450e961e628740008d911222001ddd1122200017d101118a0a10000030043236482e369a074725f1fb1b830ccb, 0x3c9be463860df4286150248502177a0c6288688620041f1c047ac3a134a80da40d87efbccbc2d348820daf2f1865646403b3cb81065d100e82550ec4fb0f05ae91e5000018018020780b9f98203c9be463860df4286152a0, 0x3c9be4173f318f0a07c060df4286150c4e023d61d0cf541a01b80950e8a080000200c0f0100040907937c82e7e631e140f80c1be850c2a189c047ac3a10bbd06315904854467a8d3ca7940000200c00c108bf05cfcc10048, 0x220f9430a91220003941102200000183c00c008108200087937c82e7e631e140f80c1be850c2a189c047ac3a19ea80da40d87efbccbc2d2b6230ac8c8cfea08d91ce1961d14209549f61e0b5d249e0000183c00c08410004, 0xe5e3201289543a440c38461d09d7532a561b708880000040181e020009be4173f318f0a07c060df4286150c4e023d61d0cf3690361fbef32f0b4ac8c8ba4a4e0b255220cc753110000018010200088f43d1c11904074c69a, 0x22258637291b0e4a2e911000000c01006078084173f30907937d0600402861fbef2b6230e70cb2b2797516f918f0a0429b5854311f4824008691046f418c510d10f8e023d61d09a17ea80da40d32f0b4f38cfa6ca4927844, 0x8dca442f80007800c03021004080241e42b20b9f9efa0c02861fbef2b6230f2ef918f0a81242810bbd063144344310020f8e023d61d09a540690da40d32f0b4f38cfa6ca485fa08e5e320e70cb221b2749e92d12cc42fa20, 0xba474c599100000180183c0047945f82e7e6080241e4df231c306fa1430a81242810bbd063144344310020f8e023d61d09a5406d206c3f7de65e169e72b6230d272f2b232067d365244410268012af2749689d3a4a02f911, 0x83e21d15b118691041591919fc1dd362202550ee80364738659874aa74e8326628b74b533312200000302e7e6082c3c16ba461c000060040f0da02005cfcc63c0d0c0fbe141971eb0b442ef42880ef64e93d24cc493999, 0x85409214085de8318a21a21880107c7011eb0e84d2a03690361fbef32f0b7979591907942f91049f3150c0b30be0001602ad0a93c000060040841e1b40400b9f99e4df231e06860df42861fbef85065e150c4e023d6169e7, 0x9a07969b2665043a0a2c9e0881d04aa1d30f13c2f8000420f15b43dd4c04986cc5b84a95410000420f03072f36919ca2ab60253150c0b34cc0001e0213f833e339e5000008030030782fc173f3040120f26f918e1837d0a1, 0xd248a9aa39fa06f483a000078018018020420b9f98200907937c8c70c1be850c2a0490a042ef418c510d10c40083e3808f5874269501b481b0fdf799785a79cad88ce6afa4d220836bcbcac8c8cfe2fc2fae1d106c8e70cb, 0x18e1837d0a185409214085de8318a21a21880107c7011eb0e84d2a087efbcd21b481a65e169e7a6c17cad88ce6afa4daf2ee5e5646467f04ab874468136473a368cb04f343428440249d586dc2515794c1ea6662a96e9095, 0x1eb0e84d2a087efbcd21b481a65e169e7a6c17cad88ce6afa5041b52b23233fe88d026c8e746d196a36681100882fc7414593c9980003c04201a1eea661af1b046b62debd1ef8bf00000c0303c004084173f3040120f26f9, 0x42c0700e0000060877a0c673e9d5df18c4ea001d039f783c05e027577dae7049d44ea0039e881de831b761365f74713a80007800c010060421d0173f3040120f26f918e1837d0a185409214085de8318a21a21880107c701, 0x5cfccf26f918f034306fa1430fdf7c2832f0a8627011eb0b4f38041f10e842ef418c56df488c348820a21a22b29b8852e6b84f206bb0d39d6ff0220434c96f406a38864434c1280cee691011143fa740e08ea5e440001fa, 0x134a80da40d87efbccbc2d3ce56df488c348820ac8c80774d83a2661fa27b45ab687ba993a910c1035d86d193a473adfe04790810d325b1bba0351c43d306649406773488088a1fd3a0704752f0e800003021005a2cda020, 0x181e1b40c00821ff2f1860b9f98c78502141d9d2c1c4c05c0679924400003c004fbc6467fd10794d91ce11c000030030780840105f05cfcc100483c9be463860df4286150248502177a0c6288688620041f1c047ac3a, 0xdf268830020df42861fbef348010173f318f0a07c42a189c047ac3a0e833c2f9592a293e216a23f809042ef418c5104d2a02b6fa446208e5e3233fc0d3683f44f68b87ba9893a75d006c8e746d196c367c9104dc0351d05f, 0xd1a880d927139c799869860be3336218a70955c2f80078aabaf84c509617c0000200c00c3002e7e6080020483c9beb7c95914231e1fc2a81b0a1f78c42883e0adf011183d61d07411cb842f84800000c010060420f0241e4, 0x40181083c09018397820008fbce08c80482237a0c670a1e04fefa143be4d102e7e69e8da0c3df8fb46fc131343f745c38e5d0cd5011b8519fc3888c348820da8560aa7f0ea02c9ed0f75327526f3e6273f101e11253e98, 0x8030030780b9f98607dee1797088de89ea1982418dcbc3c09fdf42877c9a20406d061efc7da0106fc13134a8214071118704640560900ec7ee8b0be0f8c309e87ba993a8cc1deddc3a6315cc17c0001d74e1d000003, 0xace14173f3111bd13d4280f027f7c8c3df8fb7808f585bcba19aa02361c4460c80aa618a894594319ce724f0000181e0030420b9f99b4d4c4406639f780ef8c61510000841e002d4d0f4da03b69addef86314f86650f110, 0x7dfcbce0888348e14388780ac30c646f436a8239708c13fbf13d0c61bfbeb7cbed8510ce098a134446f8089a1eaa821685fd0293c1f1e63f93da509e708d1882f4c54302cc2f80000601810802040010303ef383a04da72f, 0x6c2962ec315508000108060040b9483614b16cced17f4b00001e3c5e62e0561e31504002fed783f89980000200c084300200080b9041da0e60a6efca8300592bde003f8860000020060181083c0900903002e7e6080021b4, 0x7dfcc2186e54a85a398b8c56ea41b0dec23000001806078084173f30be95397047090080da05516d0a1b986087e287b40f6157040024130f48f77d36e1505a39ac18118274621e4e620901dbc5cfe860bfa664aca0b40a90, 0x480800202e369d12067740f4fbf9843025c07d1ec3f2d0e334de8ddf82858a895df5aa7496c23c81ed1c487233430862470cb5b007b2eafa840ee000006018010217caee4100043681a03b0c8148460dd9dcd5b29fa207a, 0x6ddbe850c3f6183e02e88c34a46e1a40d5c7a2ddb3b8dcbb9ddd965773a04e4b31ae2a465415a196c49498005c64d0d9180625a3465c02c84d41a967b5220000303c0060840168b7703a812e6d5fef6c97918cfef95dca1b, 0x10a2755e09cd920ee3836edf42861fb0c1f0174461a5289cbb9a864e023d61740dde837e09f2f368f11e1ae3950798658a388918813e9339217a6e4c516aa5400236002f11e18200080b9f98c78502144eabc1399fc1dc70, 0x3f8005e203b8e0dbb7d0a1854a81e189d5782733f9445c046c7c0640bafa61a43f5c7b275482a526a549a1b253829c65927d2ccc4ccdce3a62c859000787aa58944e9f310407e8dd12ed54e00046c0041000405cfcc63c28, 0x6183e02e88c34a5117011be6a19380be932fcbe1a1b45c6a84e9aa416a3ef531e64267509a18008d279098003680ece98b51f63ad09e3108ca90000154d066662e81058a8400236040010173f318f03614085de837e0983e, 0x6183e02e88c34bbd0a23c45c046e068df82619380bc35c60f8fe0b244e84f45a93771a9b469d41292a0ad0cb6242c800236040010173f318f03614085de837e0983e3f8005e203b8e0dbb7d0a1854a81e189d5782733fc3f, 0x5cfcc63c2810a2755e09c0771c1b76fa1430fd860f80ba230d2ef4288b808d864e03035e1ae3d91a9913e8dd7e252541e61963ece9cdc2d9a07473b44260011b001040010173f318f0a04289d5782701dc706ddbe850c3f, 0x4c2a827cd2045c4e800236426005e268b7700800202e7e631e1408513aaf04e03b8e0dbb7d0a187ec307c05d1186977a1445c046c3270181af0d71a27d1a252541e62b432c7dcdc3925292aa930008d800bc4d16ee010004, 0x18f0a04289d5782733f83b8e0dbb7d0a187ec307c05d118694a272ee6a193808f585d0377a0df8270d314c2a5c72a0f30cb04e28e36c440554d89d2985a296e6169d0c2184007772744e8006f37eefe09d93a1890237f1ed, 0x1f0174461a5236513977350c9c047ac2e81bbd06fc138550d171e8b77084d49ea9d241849a1b2301a374ebb9d0272598b943dac49488cb9cb90877061000cc4e4d9c3f95529b133ad2a00f680046c005e23c3040010173f3, 0xd5251042ef4236b8093e7f1f0b8c9a1b23013e509e8d4b6ee1dab6a203799389f63ec003796ef3ec7d8006a9077a4f4499976a74f469284260011b001788f0c1000405cfcc63c2810a2755e09ccfe0ee3836edf42861fb0c, 0x8e02861fbc3456a541622b0008d81002e7e631e1408513adbb7d0041f0174461a50020ee380a187ec32543c4786af04e11bde8511701993a62d493f2ee6a193808f585d0346fc138698a5098274b71b66005e426001e23c3, 0x5c6cc5ca1993da74c5a8ebc627da541e69ba56840b129f39ed122135a3a25da8ff456a5aea833425118b0844772594f1a71dcad544080046c0041000405cfcc63c2810a2755e09cd93bd0a23c45c046db76fa1f01744603b, 0x26e2074b693128b46541e627456851d369f27f04080046c080173f318f0a04289d6ddbe8020f80ba230d28015780ee380a187ec304e0b20c3b249bbc4787aa4a26f4236b8093f2ee6a193808f585d0346fc137d265e15434, 0x5c7a074769673a252541e62b43ee6e255295a9b5f3b41280011b001788f0c1002e7e631e1414410bbd08dae00082755e09c16418493e7f0771c1b76fa1430fd860f80ba230d2f2ee6a193808f585d0346fc13854b8f64ea9, 0x87ec307c05d118697977350c9c047ac2e81a37e099978550d17189433274c5a8fb1a7350f32242686c8c0500d1a78cfe3b8c3ad4318b6a4e25855b6a63da250001fc3d88c69b10146884ade1610008d800abc138695e23c3, 0xc9c05b76fa0ba2304e83b8e02861543f786b8cd2abc6182733f8b20c249c4089414e32c9bca8d946c957696b9c664699d30020011b001788f0c1002e7e631e1414410bbd08dae00082755e09c0c249f3f83b8e0dbb7d0a1, 0xf00180604200b45825cdabfc97bb97b63aa1e82e7e6081dc6e53b815444047de9cb9fca7a4a9bf03201f0ddcf43891b11876c0094530719e509ce1020011b02005cfcc63c2810bbd0a2001788b808d80481a37e098f8, 0x368154e088834811f446f4411cb9d13917f29eb496a2d89bf206c280c90cc0f86e0726cb9ef01568a80389b59506887a88c1970b79a894138514f35361d09fefa5f06f21b8000214a919c745f493cd704e00040c33989094, 0x3b27848c430cfe204000030040181e68b048080020254370f57fe6d1d4f6c97bb92319fc40ebbd6cf703777486093897119d1a5644a9e4491aa6861e10dc000018020420181e68b25eee75b3dcd76f6c8c67f05cfcc10004, 0xdf47903d23d009dd040829233aef5d2380520000303c042080021b4818fbfbac3f1422ae099fce885a39aa540f407cf61455d4698d8546a70c54ad0299060a4000060060f0da40c040fbe1f8a1df479012ab6cc08e1db24e, 0x1de964685feb34b2c14800de0ce44e00000c00c1e67f05cfccecab9718f9450efa3c86d39881fdf815216824770dcf46e9b12ac5764ea910028d2c68155adfefb894001bf243ebbd741ec4080000c00cda40c040fbe1f8a1, 0x40010da74413b033ba07aeeafbf980b618807d1ea5487e5a398c0d851bf0508547f3be855c2d3c904cd4029102ed88c9d97ca461c62b9cff0c04a24ed00a41b087312b7a8329dad52f276131544a5ff72dcfa196cd8d09c, 0x1505a39ac18118274621e404825d0c17fbb69992c881000018173f30be953970470aa1e91e81f0c00821f8a1df4790242840ddae840a380dc00001802091a2c14bb67704691086e00000c030020780872f86ed16090173f3, 0xe6adb8f209d0f42d85588c8302a00fa3d85104db986e48c2047ee8b78b9fd0c17f4cca086ea0c12817c001eadb22500000600617d2a02e7e61b951f2e08e120101b40aa2da143730081821f8a1ed03d855c130f48f77d36e, 0x1380014bbc3bf37cd4e89c000008018060c0080da6fc187cbe1f8a17f3bd04427dcb79b44a4eb7a2204000030aa22023ef45c01b8000060060081e0480480943002e7e6080021b407617d2a43fe5c28423968df5da02a8f6]
private def sub_c_0_8 : List Nat := [0x686ad9136a93d82568668d47d29c8656cb3a0a400003042e7de03be2e43400000607800c103f986e010da0c3de8223983730b215216860e5f014b425405cfcd2327373ebfde022c4ee271dd38f687bb75d3be1640000e89c, 0x62b21c3b1fc3d85151c0e695daeb548654fe9744a873be1a2f4b381052000030030040f0173f33680a5518fdd16f15060dd560e06f80290000180183c00408410004ee8464173f33680a5e28d04199fc970dd860ac1c0df0, 0x280120000060c00802405f0dc1e9f781f47b0fc148a13c9be8148000060181083c0040943002e7e6080021b4df8fe7148c3de90df9788880a5102c8544a90ffba7302d1be6168a1188dcc55c131022c814897ca1981bf430, 0x35104f9885485a9514377418965fa21680a68f44e9c090e466771b10bea8c409e92b57042f8000435b2c80810000081082e37ca32549e90be00003003004084173f31887ef8f321a14d0e571192cf3ba311b127a6f946444, 0x50ddd062597e885a029a3d13a7ef8f321a14dcc3da3809017ca093d3628205911916176c2400089d3e4078b2000018010030420a73d9fbe3cc8685060040fbe1f8a1df48e03d01fdf81ec027303680b9f98b6850dcfba8ab, 0x50c2842a6fa1570b609848cc994c8c9c00da88ca093d8da6c42f8d33f9672e204800113a7c8121a6000b225b95417c0002100c00c303ef040013bac3f1422acd44133681eb9873103fbf0173f316d0a02a42ddf40a73da54, 0x6e04600000200c0f0108200088221440d1906d2e253630c516da6a669ce51145f0b7e97c5385f0000840180200c0a73d9fbe3cc868506005cfcc10004369d104ef740f5dd5f7f3016c5a06201f47a9521ff3185014ecbefc, 0x4e03d46aa039d3d4372046e04d000006004085228200080b9f98600aa11f97254e5e1c4461a14106d0446f47f3bf01ca7a8501939ef011eb0b6068df826704fdf1e643428fe59c0be3dc512563b409c07a8d39d3d437204, 0xdc46d2dcf937c000108a719642ee096100001801802042121228200080a73d82e7e61802a847e5c95397871118685041b4111bd1fcefc0729ea14064e7bc047ac2ded0286068df8270ccfdf1e6434287b8a24ac768dc89a, 0x7f3bf01ca7a8501939ef011eb0b6068df8267ef8f118268584df0278da81329cac0dc46d2dcf9230000030020060812285508e0b9f9888de89e83273de02584da3f9df80e6140f585a18397254e5e1c44640d39c81329dc1, 0x1186842f9fbe3c5848c00c411da050c3336a3203711b16519c166095400f82309eb69a9914134000084fdf1e643428fe59c0be17c0002100c0080184848a08002029cf60b9f98600aa11f97254e5e1c4461a14106d0446f4, 0x85a18397254e5e1c4461a10be7ef8f1614110cd90d0a04e4d332653540b46e20d319e4d00000204200c0303c0539ec100040907052285508e0b9f9888de89e9fcefc0730346fc133690a03273de023d616860e5c95397871, 0xaa11f97254e5e1c4461a14106d0446f47f3bf01ca7a8501939ef011eb0b6068df826704fdf1e0be4d0df05f000084030020060f014e7b040010241c148a1542382e7e62237a27a7f3bf01cc0d1bf04cda4280c9cf7808f5, 0xe7bc0438c13142230d0a082300302f8f714426950134ca61b8df1fc07c618a2dfdd4cd3845df0052000030030401542382e7e62237a27a0c9cf43711b9ec6f8002d12173d49a0000420080304848a08002029cf60b9f9860, 0xe885a03d7306e9cc412ab6cc06e4400fd329a2de2e7fd4d0c1b86802f6b9dc05f055a97c1f00004200801806078180173f3040010da029cf67ef8f0480aa7044424508e3237a72e7f29e92a6fc81b0a219864e5e0e46ff68, 0x601814e7c04a3a83506005cfcc10004369cf77c8c43c82a1fce290c430d256f486f09797859cd82202a0a17830b455bfd8266a1de0a307c0f8000060060840103c369031f7820009dd61f8a11566a0173f34a8a8c5b428, 0x539f03b0241d41a83002e7e6080021b46dc31cd111bdf5036140a12882147c43fe88b877a0640bbcbcd219718dc068a08c2863d47ec2dd1679e1c0d00904f34b4f4208f2d060744d217c00003042f01df6ed1e4f4c24000, 0xc00c0103c0539f01206a0c00b9f98200086d01f36e18e68b7d40d850284a20851f10fe157445c3bd03205d34865c630dfe02232098f585a79c9e0a71972a04d2a01fba2de2e7f36417ee5e8019e49c1f00000c00810803, 0x76db8639a2df5036140a12882147c43f855d1170ef436a1902e9a432e3186ff01118820a1c131eabbb4e89a85ba2d5027524e4a1e50cf2acdc29b4a8b7e4f0db18024500b4c69345e880889c93849c5e43689da17c00021, 0x7f292b7a671cd8221e0c30328e7c4bbc81fba2c3b00000c00c14e7c04a3a835060041a002fef9150fe5256f4cd8221e09947faa05de6600be0000183c00c08401029cf81db40095793b252203e0481a83002e7e6080021b4, 0xe21e02a8883482304f847de9cd77d6f9e5cb85f727a18c37c509a24a819209943e022687a8fd85ba2de2e7f3652a0ab30d24e7984f6a64ea20139bc8cd93d1e083e001bd08560e1000000300300417c14e7c1d41a830020, 0x483a83506005cfcc103f918dbf00f87a0f01544406e13e11f7d6f9e5c9e8509a2236950325141fba2de2c381a01227a20cce2200bc0240000081080607800c1f029cf80907506a0c00b9f98200086d02f876df807c1c87a, 0x4712840000d99b29ca07600000c7ee5bcc89742f80046ca242c00046cd141f0003f41601480000c00c0103c36808014e7c0d43a81283e049bd0443d1ce39b12ebc1d16ff5e2a0c778377533ce048000030020060f814e7c, 0x1b27650951160000303c006008108247d41fc2b947699d3c419ca87e0e37e28f819d555f01386e0f8117320529514fe7ccf67302c1fb191c7b8fe7fa1417f458762d2224bce64ca6f51923654461b6ce420b8829ca08c9, 0x170b0eda8ca9f1135a400e59712a551e901c0000ee22278000036eddd826c4d80000c0f02bbea53f1f58b1c3244000030247d415ca39ca87e0e37e0623c8095a628f818dbb9e8c501198243cae3d846000003782f39fe89a, 0xeaa0e009f35831cd9fd808df8188f215479c4884d80e01c0000303c004085e70240aed33a7883394a3e061474a816009f35831cd9fdf556ddcf462c3707cfaa1f83881c7f40d9732ce6e09e16eae836d0a2708d70030f904, 0xe9e20ce543f071bf0311e404a021e288b78c2684a66c2ac55800006006091f507f0aed33a7883394a3e061474a81608c00e782ef84d95600000c0339f796090a3857699d3c419ca87ecf012bfd51f0312a058230fa8453c5, 0x1de9059a100001801003042091f507f0aed33a7883027cd4a39ca831cd9fdc3f071bf147c0ceaadbb9e822010950129e40c4550ab68b1fabc04be6090e46086ab328a775cda56336568731560000186e8247d415ca3b4c, 0x18b0dc1f40e0100a4fe81b4a8a7c400253c81886e9562a90f57fe6dcce3a9b8ab3678ef0e60581492b84de7f1163f556b7fd176e8451a14e0f50ba94562d1f63116e3384f3402dc6ca6e2103ac3d377e41880000077121b8, 0x87e0e37e0623c8d3147c0c6ddcf4628084a87302c118136f204a0934592c8df000006e7f153be13626c002ffcdaf20ab00000c00c1e002042091f507f0aed33a7883027cd4a39ca831cd9fdc3f071bf147c0ceaaaf9b773d, 0xc0f001825048fa83fbc5cfe558df1dc790e7de0bd0cf055800006042091f505728e72a1f838df8188f234c51f031b773d18a088042544fb9c449ba145922f2ccb244a435cda563367700000200c094ab0247d415ca39ca, 0x124558ee1e1001de80ece33b8003bd24b2ac00003002006084123ea0fe04f9a9470ae72a0c7367f70fc1c6fc698a3e067556ddcf4110084a8094f20622a855b458fd12f9433011890e435599dd736958a299b2b43988c000, 0xbfa2df505728f0fc1c00851f94cb4a0cd2c9f44a3cb3da000108060060902bb4ce9e20ce528f819d541180ccf67ef8f321a1451d2a67c0b008b9943fcc8c93065c46867a800006006091f505728e72a1f838df88313ee70, 0x408412057699d3c418802319ecfdf1e64342b3e1ca3983233fa8f81851d2a0587d41fc09f35831cd9fdc3f071bf3aaabe86e0f8117320100a4aa1ed6ca88c36c2090429d1c59c895710649ed00000801806cf8090e60c8, 0x6008108240aed33a7883027cd4a39ca831cd9fdbea87e0e37e28f818afa1b83e045cc814a540fe2008c67ccf617ce60583f7a2c6471ecfec86851e1cc994cf53246ca88c369ed84050453dc415d672270800000f003003, 0x95daf886b993c1a75119410000f0030030040873e0240aed33a78833947306467b101a05ca6a6cfe7ef8f28f81851d2a0587d50fc1c6fc57c04e1b83e045cc814e64ca6c91b2a230db080539e0b8850464c4a2300000303c, 0x467a82f1b11b81f8f0e517a9a2d0ebb8777a35db223b2cc48741410000841e00600400f3e0240aed33a78833947306467b101a05ca6a6cfe7ef8f28f81851d2a0587d50fc1c6fc6ddcf4629180fc78745bb8776ed9f1e50, 0x3950fc1c6fc53f9f33d9cc191a05ca6c92821d843651230460001ea2304600002100c0f001003cf80902bb4ce9e20ce51cc1919ec40681729b27531fbe3ca3e061474a8161f543f071bf3aab6ee7a14809c3707c0214f941, 0x4a815da60b355a9813e6a6d933e8b225bd0a7a8f6db4bb4c070f81295a144286b63ec000741832ae7b400021514a990d9ea000084539e915c505891e1000084539e9b387815b14100001801003100091f505728ed33a7883, 0x82c686265081fe3fc0003c04229cf4d906242b8745c287aa290900004229cf486d7451290d8ca5156d6e10ef15d6728620b000018013ea0260a4b98956a9a492dc07c5ab0d0300000c0841e1e114e7a740813e6a7f40d947, 0x1245599e20bd303fdca92b42721809221596bca930ff0000755958e44200003057698a3e06755045671195d282c6868421300000c01006042fa8098290aed3147c0c57d080539e928f0ff5db24eaa0890959c46570ae90b9, 0x4815da674f1067281101386e0f8401180d4733408c8cffa21b2bea052a3e062be28e9502c420116dfd032ad010dbb9e8523c87a6c88a787faed92038df818b9ac18e6cfefaaf323fa06cb9ea9793b11db68b136f2f5b094, 0xd76c93409e404bcd60c7367f7d5411732116ab5bfa061fe4aca0dd2416c05098ff0000f010db4ba57094543dccea39b6270b6c84c0030365686d058000420f0539e9b20c48570e8ba50f581b014244ac0002100c00c1e002, 0x2af230d3941000018010ff101aec123ea0ae51da674f10672a1f838df8460311e4010ccd9668b4fa2508d12b00000c1e00200c091f501305215da674f10672947c0c57c51d2a0802301a82c43707c7306467fd10d961043f, 0x420087f8240aed33a7883394021b773d0a4460f20800d47306467f86fa21b281307cfa814a8f818af8a3a540b1080f4d9114f0ff5db2404bcd60c7367f608b9940e424506e95b442770999ea6172a2b458e8306bff3691a, 0xc1083c00c00812057699d3c419ca04404f9a947831cd9fd8802301a8e63ea052a3e062be4a81621b83e1919ff443658407847f8a73d30ff5db24071bf0311e4eabccae933325650465301895a48368ff00000c0303c, 0xd2496e03e2d5863fc0002107800c0100604815da674f106728114377d4a3e0701307d033aa94787e0e37e735831cd9fd880230188351cc4a8160646bb6480a55f67fd10d96100086ddcf4291e43d3644fb0ffd028a84d92b, 0x1145e4ba92b0000181e003042008401180d40902bb4ce9e20ce51cc1919ff40a8f81851d2a0587d50fc1c6fc0c479009f35831cd9fdf5557cdbb9e85286e0fa070220100a4b9ebbd10c91b2c203d3644fb0ff12bb25bf92b, 0x3c804f9ac18e6cfed5f0226dc0a44aec955a4af491412820001e003042008030c812af2754862d16ed8ecc6ed845061018006d51cce141000084f48a74b6c4a411110db4a1082d7b0050400006006fa82b9473950fc1c6fc, 0x10672a1f838df83fc3f008230790310dc90e200351ccd0232147c0e3fa06d4f9be11426de58481165d44a14a48003a3e9dc43659c0c22101c00001806004fa82b947699d3c419ca87e0e37e07e1b8733408c851f0312a058, 0xc41a8e6058191a073f8ff1b81fa4395428203b45bb876da34ecee56ca2515b9d0841a48f48a7625640c30e8d4cab5bf89b2eb688168bdbaa0380003c294826b589b00088c36c82128000010060060f0123ea0ae51da674f, 0x3dd96c0b00000c00c1e02428efa82b80e7f3bf01c43feb9be8fea9f04b9811cbd402e0586e83e0000180102107800c12057699d3df5013053cd4a3a54106729478080450fe0c437819cc81c73607cafbaaefc7f62008c1e4, 0x72874740e8e36217dcca994aa404a01e906d5201f03e000f88cf03e000018018020780395b2df04815ca3bea7f3bf01c43f64dd737d34ce9ea7cfe81b99cfd009f357cc65612e1f07d9edca68174817d33816d17745ea20c, 0x87ec9bae6f9ea1be9a674f53e7f40dcce7e804f9abe632b0952a2b687ab7c0b30340e2c41f0258e398225a3902c0001080600434812057699d3c09a4c28efa8073f9df80e21ff5c87c381fda9f3fa06e673f4eb49533da86, 0x7e804f9abe632b0f8633098e22031cdfd472b7dea6a905a2f4000060060902b9477d4039fcefc0710ffae43e1c1c077d29f3fa06e673f4027cd5f33711d112d1ce5021a6bcab8800000181e00304815ca3bea01cfe77e038, 0xd034282fab35bfa2ee8e1f10899c420000060180b0240aed33a781349851df500e7f3bf01c43f64c9505ee7b07ca19ca1d1b69a05b88d20000180183ccfe0902b9477d4039fcefc0710fd9375cdf3be9a674f53e7f40dcce, 0x99cfd39abe632b0961f2541a4210633098e2202fee395bef811cea9ba2f504aaadd99a04438fdd16348000060060840103c04815ca3bea01cfe77e03887ec99a674f53e7f40dcce7e804f9abe632b0952a67b3f6e538f71f, 0x3a20fada0160000181205728efa8073f9df80e21ff5c87c381fd946699d3d4f9fd037339fa013e6af98ca8c66135e31c9671fe0000303c0060080b0240aed33a78134999fca3bea01cfe77e03887ec9bae6f9df4a7cfe81b, 0xdf3be812c71cc112d1c88400000c1e00604851df505701cfe77e03887fd737cf503fa06e67326698059049f0ba22c4421ec8e312c1f00000601812057699d3c09a4c28efa8073f9df80e21fb264a8058691831ff9ec42286, 0x2be0f8000060060f0010240ae51df500e7f3bf01c43f64dd737cf50df4d33a7a9f3fa06e673f4027cd5f319584a9500b1f041374458be0c3e0f84267b729a05d205f487a2c0b00000c00c121477d415c073f9df80e21ff5c, 0xe6af98cac2587c17db8e8bb68cd580876c3f7453385f00000c10806004038fdf1e6434296f8240ae51df53f9df80e21fb26eb9be7a843e1c0fed4f9fd037339fa75a027cd52a0b15667b2258c9362779891832807a6fe836, 0x6434281229f3fa06c2b80e7f3bf2673f428efa81c43feb9be47a43e1c0fec09f35896324d8db43bc6103b00000c0840100307803b3d9fbe3cc86852df04851d2a2860aed33a7813498fa9fcefc0710fd9329f3fa06e673f4, 0x710fd9343e3fa06e67254cf67ed4371e6434296f83e0bfa043b0e8b68c070fdd14c00f8000060060902b9477d4039fcefc0710ffae43e1c1c077d29f3fa06e673f4027cd5f30764725172810d35e55c3b00000c084fdf1e, 0x32b0952a0ffb698e51c876ba2a0cf96817a83f443e8b0ec0000303c07c05b64ea604815da674f026930a3bea01cfe77e03887c8285e87600060c4005f00000c0302107805b64ea604815da674f0269333f9477d4039fcefc, 0x710fd9375cdf2d33a7a9f3fa06e673f4027cd5f319584b0f926016d4c0f8633098e217f1cdfd0ec9880b00000c0f00180202c0f84582428efa82b80e7f3bf01c43e87ec25a674f0269319375cdf4a7cfe81b99cfd39abe6, 0x420902b9477d4039fcefc0710fd9329f3fa06e673f4eb9be47a75087c381fdf01027cd5f334ccfe05b3e654cb231a3890d35e66cd70fa3d2568be8108a82c69c0ff308dc55b0160000180183ccfe0902b9477d4039fcefc, 0xae039fcefc0710fa1fa9f3fa06e673f407c7573db09699d3c09a4ce6af98cae60c72dc43b0000063f52ee5b0be000018210499f07f0ea0d4e87363c1752ff41f0000060080b3c5191a2f2a0fd4bb96c0b0000060f001006, 0xeb9be82fe8b0ec8e6410d00912d44066d0ec0000100300c08512ba104851df505701cfe77e03887fd737d2394a80f80982953e7f40dcce7e9d69a674f4997592c9d573eff65aa69cd08a6c12dcb0a2000000200c090a3bea, 0x7e87573d9cb02251df503887fd737cf50052953ad5d614cd85483261e90f8703fb897208589402b54e2db9841d0ad84000000400c0301604815da674f0260f92600e7f3bf14f9fd037339fa1d5cf672c089477d40e21fb26, 0x7f7c077d75a699d3c09f357cc65414a5402c0f9261d5bad9ed2c8a661272c088761008e44be502639835d6392c8434420e802c0022a03f8897f4c208400000c0100604205812057699d3c0983e498039fcefc53e7f40dcce, 0x87ec9bae6f9ea0d33a7a9f3fa06e673f4027cd5f319584b110588e88caada1ea5c514b7f0208061a2100001dba620000184306ad83b00000c008018240ae51df500e7f3bf01c43f64ca7cfe81b99cfd3ae6f91e9d421f0e0, 0x14c000030030040841205728efa8073f9df80e21fb2653e7f40dcce7e9d737c8f487c381fdf01699d3c09f357cc6541497312f9431c90d35e1d84201039101f3d8433f7c784380000c00c1e02104815ca3bea01cfe77e038, 0x3fa06e673f4027cd5f31954a8b44b1ea3520d8632e361628005e80001cfe77e0243fa298080a6000041f881000001801021048a7cfe81b0ae039fcefc99cfd0a3bea0710ffae6f91e80fc060130525cce4407cf610cfdf1e, 0x53e7f40d85701cfe77e4ce7e851df503887fd737c8f487c381fd87664dd41a674f027cd5f319584a2f751361c6c800588e856d0f56fba161a6486900000c084121470ae039f53f9df80e21ff5cdf3d421f0e07f6d33a7a9f, 0xa14c4cc28ea00000c0302453e7f40d85701cfe77e4ce7e851df503887fd737c8f487c381fd87602c29b7d00c0460fc43a39ea0d33a7813e6af98cac254a83492e164109194d88b17c13d851471cf63a80000300c0841e024, 0x2816407f00000c090a3bea0ae039fcefc0710ffae1c82ed9ec510a20000180102102c2981229f3fa06c2b80e7f3bf2673f428efa81c43feb9be47a03f87c08c060e07f604c149730ec3a8e4407cf6600729fb109c7b8fe58, 0xaf05d8a2810ac3128ad0160000180182104815ca3bea01cfe77e03887ec994f9fd037339fa75cdf23d3a86fa699d3c09f357cc65612c3e4a80580602307e21d1c8a61d57f4b3be0b682887f4655209712f6a302c00010980, 0x3919ecfdf1e04e10f1a887000018018020780841205728efa8073f9df80e21fb2653e7f40dcce7e9d737c8f487c38380b4ce9e04f9abe632a0583f87ccca4c75d097ca09302290d35f8e584823cf6754648c8d02e50e6ea6, 0xe6af98cac3e02c8071ca390f9be47a7501c0fecc0140c6a80058db41ef9ec631cbbfa58d6fe7d43a3aace84a0940024149243a3a80000300c084121477d415c073f9df80e21f0164030fd9329f3fa06e673f4eb9be47a010, 0xe9ea7cfe81b99cfd009f357cc6561f0164038e51c87c1c0fec9f6f9ea1d692a04a8d859efe8c6cf99ed2c9fb3636d01b71e1627a45904a00000c0302104851df505701cfe77e03887fd737d326699d3d4f9fd037339fa013, 0x10e1280602428efa82b80e7f3bf01c43e02c8061fb264a87f5a674f53e06e673f4027cd5f319584b7f5f05b41458e4b3f5cdf48e43e0e07f658c5ec654b82880000300c0081082428efa82b80e7f3bf01c43feb9be99334c, 0x8e272cb587c472348b2084a9e32c4200000c00c1082428efa82b80e7f3bf01c43e02c8061fb26eb9be9a674f53e7f40dcce7e804f9abe632b0952a6390f88e44384a0197f56f9677c028b3e85b43b248ad0e609400001806, 0xe6af992a084cf99ed430873aa6c69b50a1902c422e7f888500d7c4eca08e4420000427ed90f1e10e000030030420914f9fd03615c073f9df9339fa1477d40e21ff5cdf23d21f0e07f61283b01627c805936fa027cd5f30c6, 0x37339fa6f91e8d33a7813e6af98ca84a0ec210081c8cf99ecfd9d5e3c32013843cff8daa79af094000030020780840182453e7f40d85701cfe77e4ce7e851df503887fd737c8f487c381fd84a0ec0589f20164dd437d013, 0x87c381fdf0153e7f40dcce7e804f9abe6699d3c0b13e0942112667c07c1ab2c85fd16f173f90d35eb240b00046c210420005c839042000006018108020780902b9477d4039fcefc0710ffae43e1c0fec0b13e402c994f9fd, 0x21b9fd3f03eaa40f800003078008030240ae51df500e7f3bf01c43feb90f87070153e7f40dcce7e804f9abe6699d3c810844985af3e03e0d59647ee8b78b9fc869af5921280003c0040181205728efa8073f9df80e21ff5c, 0xdf4d33a7a9f3fa06e673f4027cd5f31950525cf2debbd72c183fb71c725302faff842d6c7786a001de8cb05f00000803021078090a3bea0ae039fcefc0710ffae6f98e30f9848161c1c054f9fd037339fa013e6a5ad648cb, 0x1091943b1674cc2100000300c090a3bea0ae039fcefc0710ffae6fa4730f870701699d3d4f9fd037339fa013e6af98cac254a8f8057cf610800003003078128073f9df8090e59477d415c1c43feb9be638c3e61231812816, 0x4815ca3bea01cfe77e03887fd721f0e07f7be5a674f53e7f40dcce7e804f9abe632b094633098e272c0825c07c4f83507c1080f8000060940914f9fd03615c073f9df9339fa1477d40e21ff5cdf23d21f0e07f604f9abe6, 0xdf30f87cb1372414c83a8a14462adab8b67a28800542a6ecf4510000420f00100604815ca3bea01cfe77e03887fd721f0e0e020fb3e29f3fa06e673f4cf67546467f21a05b299fbe3cb44253fb2ecb24af86a0000180184a, 0xdf23d1a674f00b0f8703fbe03bebad013e6a9501f67ccf799329e5e50c7543e2391919fc8686a1922889ec8ab302983b4441d1a98cc3941532881f000e087ef8f3a25ea02da642785e157963f3e8efda11df1839bf10d038, 0x7e9be47a34ce9e0161f0e07f7d6809f357cc6552a471cf99ef29e5e3f6a18ea8c9e3c320511b16264f71b5980861da220e8d4c661ca0a994410c000060060081e04a02c0914f9fd03615c073f9df9339fa1477d40e21ff5c, 0x710ffae6fa07d9411c87c09405b7cf5087c381fd9fd27c57cbb0100d59ed848843d297a4a86a000084071fb04bc7b2c2d10d4000018060420081e02428efa82b80e7f3bf01c43feb9be81f6504721f02501653e7f40dcce, 0xcbca18512010472282180000600803021094058121477d415c073f9df80e21ff5cdf4d33a7a9f3fa06e673f4027cd5f319587c0fb2807c47210c352c91ca32f1b30940208e4503e00000c03021086090a3bea0ae039fcefc, 0x2c69986ba1d6db6a5ab3a1743bd1d5fe0322100000300c0f0121477d415c073f9df80e21ff5cdf48e43e29f5ff9b42f86a00000c0302428efa82b80e7f3bf01c43feb9be91c87c02ca7cfe81b99cfd3ad43e4a99f33de53, 0xc6c040b1a0092ba88351a661a21166dfe1df0842fe6877c459fecd70d8094000210060181e0247d415c073f9df80e1a674f53e7f40dcce7e804f9abe632b094a3c3feb90f87070109410ce5810df48e43e20015ec246303e, 0x99cfd37c8f42e77f877c219ee17ca16d9474138350001401382700000c0f00182104851df505701cfe77e03887fd737d6504721f01f1403001280b43e1c0fef80b4ce9ea7cfe81b99cfd009f357cc654b984304a319849cb, 0x3fa06e673f4027cd5f319584a51e1ff5c87c38380810df48e43e20015e0f8a001692a129fd8dfdf23d07f0761d10f4d330d7421a966a69900064350000060181e02428efa82b80e7f3bf01c43feb9be91c87c094a7cfe81b, 0x4a000030210060f8a01800940902b9477d4039fcefc0710ffae43e1c0fef7d34ce9ea7cfe81b99cfd009f357cc6572807c4720949f15f2ec040b1c82d4408c3563604a00001806078084123ea0ae039fcefc070d33a7a9f, 0x7d415ca3813052039fcefc0710fe1f75c1c1be5fd8160940f8c00258e39ef326530867ecaff1e80eb440700000c0f8250240ae51df500e7f3bf01c43feb90f8703fb53e7f40dcce7e804f9abe604a6bcb20973905d82195f, 0x4815da674f0a4fa809829e6a51d2a1fd53e02d47f5a03c0977e67f070f1431c25d163f5db11c49832052290badb152b8998dca14bb4c10200f8002366c4094002360fa090000060afda38094b8240580000604200812173, 0x6ee362086c781280000600400c1e681ca99fc2bb4ce9efa8098293fa06ca3a54d93aa7492ad6fe96c07d47bd0529b2e881b85d42f0173ac7600b80001c00c0300278a18f458fd238730640430000181e00304200807016, 0x4a8fa84b6cad88ab451098ba528d04896001de9280a200001801003df408b99013e6afa84aa420d57103e9ed402266c84a31082580077a466210006fadf9b9b7387d10928c3e800dfa934420001402583e80046d41c35000, 0xd5710f69454035e00a80000c00df50dc2ea6190ed780940000303c00408740e5402d9fc86efa027cd4a3c18e6cfec11732851bf02bb4ce9efa81484ad10d96101e93c22582f02d10c7dae902d00001b40efa045ccb7e147, 0x454e7e81bd202e0000180e00c0f0013b60aed301f40c28e9532a05802c091f540e3fa5d8b22af0879fc86ac9297be809f35831cd9fd822e650a21fb2403733b7e75557c05c1699a9c505859d6ba8e59cf0e1f02a12ae9095, 0xcfe4356494bdf404f9ac18e6cfec117328510fd9201b99dd555f29fdffd3c14e886cb080f0a5b02e0b764e8955adfc252090fa26651cca3ee0b400002ba56e9aa1ed0d41280000301c0f010b24698ccccd56b2cf87d305d2, 0x5a0000300e00400f408160485d81f2af0867f40d857699032676fc297be9f53b602a22816bb82ea34095a40235b10ee20c125b680a80007803801806004fab4088a76c15da603e81851d2a6540b00581240e3fa59157843, 0x4261a4ab02372a2e656812278b2f6c92a7b53936219f0fa00003022e6415d3e1793437482500000c00c1083c7d42281f2af08615ca3c3f6487f40db4c81933b7e14bdf5038ba8d0256900ee092062d9d65bc8279b28b389b, 0x37038b210d59205cf488a99dbf3aa973d94ab6e941689e1f5cfaffc54ef94523fda8e2d658ef8421f4000210780080300e045cc8a3a54d94ab6e925be3c7ef4c68b02c090fe96459204f9ac18e6cfec0d857698f2d96eb6, 0x6cb080f08170fad511565e73e3cddf17202a0001e00e0040180182107cabca5efa0ae51e1fb24086057458160485db4082d04404f9ac18e6cfedf50296990315f254ca81633ff32851d3f443658407842525be3c7ef429fd, 0xcbdb68ce2cb6791f71196705a0000182173eef9e917202e0001e00601c0080182102c091f503e81c7f4bb16455e10f3f90d59252f7d013e6a51e0c7367f608b9942887e15da640c57dd3c1481b4a99534085802ba2c16e88, 0x64808b9940e02c0912a65edb4790312cb790cf311eca2ce994915d44362e4fa4260fa000070030040181e3ea1fba2c4507f02c0901f40e3fa59157843cfe4356481b0aed32064cedf8fe4a3c3f64804f9ac1853e05de5bca, 0x3c818a260d712cb2f6cdfad30e68954e433fb1373ee5666ed15b6a6b38ab6e90980000f09e5792ce635a5896000038030030043f745bcb05afa84507f07cabc2194bdf404f9a947831cd9fd9fd03615da640c99dbf1fcc3f, 0x24467ee95e2ccf3913828e38e2f86cd3e1320000180200c0381e3ea0fea7cfe81b0aed301f40c99dbf00b0242ec1f44914bdf4559d68fdd16f2c16e8081c59157843cfe43564813e6a51e0c7367f608b9942887ec93aaa54, 0x3cf7103e8000060f00700200c085f507f53e7f40d857699032676fc12452f7d15675ba2de5e7f55e08b99428e9fa01b288a02c09164813e6a51e0c7367f7d5607254db37ea626983f6f6b31ab36e25163e99ad95b1156b7f, 0x28e9502bb4c53eacc253d428b1f4cd6ca55a70ee934b606128000060060381e0160485d8168fd7d40fa071fd2c8abc21e7f21a52f7d022e650a02b94787ec9009f35830d32067550369503e95613026565b3c27825932a01, 0xc038010030420f00a8fdd16058123ea07d038fe9762c8abc21e7f21ab242b94787ec90098292e60b74007d73f8a9df172dd8eab8f1fb5fe12b533c6da8b2dadc211de0b40000300c0381e3ea1141fca5efa55e08b9940e, 0x78058122c955e10ca5efa027cd4a3c18e6cfecfe81b0aed32064cedf8fe61fb24045cc9b73ea81ce7f1501777da0366172dd8ccccd07d75528ab5e9316659c91dd2c402b84b5179f07903e8007f0ba44b000ef494c3e800, 0xdf8fe61fb24045cc92a29f05a1f44b0892f2f29ea65e1ba254ce333791aa6b2edadb16711630dba80b4000060060080703c1fba2d927326dcd336633333528ab58b32cf748572b3a2ead8f259c9ec2580000600400c1080e, 0x2ce26c0a80000c00c0703c0439fd9234ce9fa5b6636566666ab2d6b2b459cc3590bfa8044480001c018018020780840a8fdd16fa83f8160480fa071fd2ec59157843cfe4356494bdf404f9a947831cd9fd81b0aed32064ce]
private def sub_c_0_9 : List Nat := [0x8ca2b8448002ce61abc02d000038010060060f00b0247d40fa071fd2ec59157843cfe4356494bdf408b994280ae51e1fb24036d32064cedf804f9ac18eaa0547ee8b05a37068169112229e5975480770496da596f2110eca, 0x3ce2244b09813399a2e0623d8514cdd382b4054000030feacdb8c44b6e51500099000084018ae1d16dcad19bb20188a2e668ca1fc4c00007800c10c3dd4ce8516e6c1faf05d4c2412c00003003e6cfecfebea1b81f816c44, 0x439523b07f3c91522165a0da59f8f4f93f6524a2e63112000070030780180102102c0f957843cfe434a5efa027cd4a3c18e6cfec1173285015e1fb243fa06da640c99dbf15f3ea81c09014a542ec5900a9cc528d86eb011, 0xd111296186dd0a04b0fc169f5490d0899000038108030785012b160018d30448988841fc3f681d1078561d3640312836e8502587e8fc161300001e02100c503991679f2524a2ab687b670d328aa8518c49031ba826000003, 0x1302b84c967136b09608a2d96b0f2a4761fa8069362eb6839c0a800589b01628a20000181e0023fa06c2bb4c2e787e0b4faa486844d80000c038108030780080b024592500061fd03615da63ea2e718a9b07f0fc8072a681, 0x2e6b24b234801895a2146215c298000030fe1fb330980000f00302101c00c0101607cabc21e7f21a52f7d013e6a51e0c7367f615e1fb243fa06da640c99dbf01175557cfaa07024052950b98152c095964dd6300500b2420, 0xd170f7318d062c0f4a71dc0fa000070060060081097c3fafaa071600aed33a7813498abca5efa045cca140de08651e1fb2473ebfddf22d1faf0745891cd9bb0680177429ec3e84a0940011b09112200007006004058121fd, 0x28f0639b3fb0452b45c8a93b8538fa21b15200003013e6a51e0c7367f608b995c4cbce54ab0a90000380300207800df51fd03615da640c99dbf04c14bdf404f9a94755f0639b3fb87ec9011016048950574540239507eab3, 0xab8accf38bd17d1d83e800528046328be000084ad0e617a000a7156cde2a40000201c00c1e0060427f40d857699032676fc7d40f44c14755f0fd923162e605812348045d54a5efa0fa2a4f399b2b43983e80000c00c09f35, 0x3b8eb7319451520000300e00400c1e3ea3fa06c2bb4c07d032676fce9eabca5efa045cca140151bc04d2609802c10f3f90de6a51e0c7367f70fd9275581c0912a17353e298b017c6905902531607a1f4118a93b8eb733663, 0xc0300e0040f0109fd7d5038b381b0aed32064cedf9d3d5794bdf408b994281bc04d2609828f0fd9275502c0912a173592128b017c07ad2054a0f2ac4f33966f19280d12c7640279ee304a000859670c900000c1e29f, 0x831bf39932485010f3f90d02a3792607d094591a408402a000030020420f0070160487f4b02c9280600067367f6fa8b389b584b07548a21082a444cf912c51442000224447600a900000801973a4d3ec7e884ccd5ecc3084, 0x108003bbd400fa00007002006f1431e8b2383f42180000c0b9f98203690343c0c716c07f9eef907cfc86203e001dddc983e00003803003078008b9bea0ae51cfe81369806f9af4f02c0901f14b81903957efaeab3381143f, 0x420080301505cfcc300200086d1e286308629345ecb191b31db1c1d8bd13ba07aeeafbf980b61b0f946201f84a950b473181b0a1dc6fc142a415cb61719b94436fabd82a98a873b721f442140b611e8c4889001bcb78211, 0xde901597088c52284559a8827dd08c968e600b9f9a466e99b0513c1596ff454bbccc62a4000060040f0018c37f30dc2c85485bcbd2a0fd48da2f396d91a09b1c3a3c1520002383b3a43b46bbd61440011b30a13600007003, 0xc0380103c02a080301b4187cbe1f843cfec55fcef41118a4508ab3500120982e7e62da068e12cfdd08c89b80b0dcb017c65c2a72a666cbe618648a21520000700200c0f001815040010301b4187cbe1f843cfec544dbf9, 0x181080e0060f0013f9de8054101b405cfcc440b681b8a4300c3e5f0fc508e12ce013ba1191370dc42ef980a5a39805907610f3fb15152822541802c8cb855194cccb087eb74c6274f458ec152000a4986af62a800003, 0x1422acd40048260b9f98b681a387ba1191370dc2c85485b014b47304a83f5ba246d16f173fb151b259254160144b2f6ceda4d88f1c3b9f77cf076a0e400003801006042cb8b02089506030057b3f8364000036e660f318d2, 0xd5a270780171f2000010f9192323408e71fe39c002165d03fc0000201db6520e9231c39c318a45703e40003c004018100040778c4e98e682c39c004a8ac85e8730000040180703c006055fcef4110180da0c3e5f8a41043f, 0x1f2e7dc3bca775a34810725188810f833ace67f729b356d0f731d9c0f743227104066003bba3020400003002007b69fcef40410dc42ef9db292002088ee8464301b4187cbe02968e60164173f377c12285ed428af4dc7d0c, 0x1445a3984370b20ef45bc506632740b811ff8c4198000060080300e07808745bf9de8080da02e7e62205b40dc5218061f2f87e28470967009dd08cc052c02ae0989b35028a1b8590a90b442ef9e61b676d2414909b34c3da, 0x2041c8cd1267ca74cc76a9b39430961163670f7319040f71387c8000e13bc8b000078f1464e817023ff18912000038018060040f1fcef40406d0173f31102da06e290c030f97c3f142384b3804ee84660296015704c4d9a8, 0x78b9fc198f90660000300301c0f010bb67f3bd0101b405cfcc440b681b8a4300c3e5f0fc508e12ce013ba11980a58055c131366a0514370b215216885df25a39803b78a44b6ceda4909b07cb9f70ef29ee3bad1bb1373ee5, 0x2c0590b3c052d02a4298e41566a002413ee84644d8a25960cd8ae7f0c6320520c95700cc0000e0060181e3f9de8080da02e7e62205b40dc5218061f2f87e28470967009dd08cc052c02ae0989b350288b40530830dc2c8e7, 0x380303c004054103f986e010da0c3de822398060e5f014b40a90a63482082e7e62da06e2987e2847089b2c80ce5446d62a0473f8c806600001806078038013f9de8054101b405cfcc440b681b8a4300c3e5f0fc508e1, 0x3065812b06a20ea40548000420f03003b62a32c208a9000038018060420f00a820008180da0c3e5f8a61f8a115704dfcef405cfcc440b681a384b3f7423226e02968e610dc1d8a90a6348198d962a32c208330001c290841, 0x7f3bd01043710bbe4301b4187cbe1fb152b59fde286308632052011d981f43e80000c00c0100e0420f03009b040dcdba1831a46533306a50c18d48361cff6cd8a8f90000180180e0040843009b80a080020a91b2cb9b9b74, 0x368fe7148c3de90df9788880a2142a0594a90ffba73016c5a37cc2d14226c8cc0d1c22acb3c130662a4b20f90fb2a0b05fd4cc7f0f393d36239083e54624320f4e7fb8240819800042a41b0db320e0000302107803801015, 0x13cb4528f1e5187ec066634cc6183e80001c0181e02102a0803d055111bd0173f308e9e8327010081e06fc1313fbe937871119cd5228ca0879fd288598ec3942c8002b16502c800006018070020420f00a82e7e618010004, 0xdf49bc301b50e22302c9bd8041f421e540899fc1d251518033025803f81640000e00c0f01080202a08002033df807c3c07a111bd06fc1305cfcc2a847e5c9504fefa4de1c446735df2fb8301b537b00821e54cb41133f83a, 0xccca30370440235ec3e80000c03801015067bf00f87a0f027f7d26f05cfcc3888ce6a0800205938210c4b09e28a60c3e859000562cc87d0000380303c00405410004067bf00f8780f42237a0df8260b9f985508fcb92a09f, 0x1520037e00f08c61a4500f0000081080307810f5343d1fba2d5057b01fc78fde631a0122208cc9e8ddd575f001e0000300e0780080a833df807c3d07813fbe9378601106d4173f30e22301000438210c4b67f13c514c1a51, 0x5c0e5f9871119cd43c09fdf215423bee041bd13d064e023d616f2e866a80020df827be937843ca996b3f83a13c9461eea6518110079fc1536dc53a8a774441bba5fbe003c0000e043bf02004630d98e581fb1c695b8f134, 0x13fbe42a8477dc080446f44f4193808f585bcba19aa04a8180da8040b21003e80f48a3207c9ce4108132986e30c93c7e89ed1654620e9601e0011b1a51f20000180e00c0081083c02a18019efc03e1e8441b50b21003e9b4, 0xe7b1e9180000180103c0420b9f9847e5c951690c8d4d0f46595a36816731d0b450e7cf18cc69a1f400006079a9a1e84705cfccda1511a097c665f06ee1640000601c008018153680b819efc072fcc0f871119cd43d078, 0x3061a85480001c0180183c004084173f3df807c3d05508fcb92a2d2190914ad1b40721c4467350f027f7cbee0402237a27a0c9c047ac2d866a837d26f0c06d4020fd07427b45c3dd4c1f4c3653a162a6121e3622d788c07d, 0x800decae38436838350007d44e77a93b03efac2ac1c80bd67a78372bbbe90cc34284fcd7180c0804713757969b008f115a06e0017191c314d35efc0261a4700039eb364700000605cfcc2a847e5c9503724f23000001186, 0xfa000018210780180100e01e5680a82e7e60cf7e01f0f415423f2e4a8b48446f44f50cd500200c9c04020781bf04c4fefa4de1c446735df2fb8301b50726d1228c81f39fc3e9e515246329e5e0d46c8a2c9e088d7636bba, 0x67bf00f8390f41c43c0551102304f847de9cd77d6f9e5cfb93d0df4de95032433827c05500f585a03d6915a1961a821e548ec3f41d09e14632b4587d30c1640780000c0081e02e7e69e81003bcbd42ee239f19ebd0981d2, 0xb2628778238861d02790a0b20001e006e6af175367f01e054173f30c00800236e18fbeb7dc0d142944428f82886187ac3f13bcba171a432e50c9b8590b2001fce2986f1002a033000038030210060080a82e7e6080021b4, 0x4018018fdd16054173f3041cd41d033df807c3d05511011f7a72e4f50cc2caa00b20000303c00605410735067bf00f87a0aa2237a02e7e611d3d064e021e04fefb30c03f7c9a2008ad8de4130c06d4d20391a10f4da0cc, 0x11059dba1e4826640df8e44306e4719604cc1a8000020780180180e56c3f745bc5cfe03c0a82e7e6180100040b22303881fe5fbf21fc187f21883d8a11366f37a437df5da20996730c7911c1191c8862258e32c09982c800, 0xf037e0989fdf268b7d26f18c180da9a4072f173f83b4cc101179da373a01441b24c92a0640000040f00180601c1655b0fdd16f173f80f02a0b9f98600400104607103fcbf7e25487efe714862067cb85089bde811f7d0ab, 0x9511d986a79c11751ffaf4190000070060040800f87a0aa2237a02e7e611d3d064e020103c0df827cb92a09fdf49bcda1da3729d94406701b820bc030db23300003c01c0080302003e1e82a888de80b9f98474f419380804, 0x3644d34c26bacf910c103a0000f00180e0040181081505cfcc10735067bf00f87a0aa11f9707813fbef7c888de89e8327011eb0ba19aa000837e09a54344f173fefa4a29bc6306036a690a18c808c330200373c660072b4d, 0xaf00e80003c01c00c108060043f745bc5cfe03c0a82e7e61801000456d0f42c86ae6a0e819efc03e1e83c0551106904f847de86d77d6f9e5c9e86f8c64de944d106486704f80aa01909141192412d1d8dc84414e32db85b7, 0xc4514c186a4301a80000e2c05febc06a000038018590c6164002361aa164000030040f00300e01e054173f30c0080020fdd16f173f83a13c514c188c0e207f97efc87efe71486214226f7a6fa15659cf24131c8860b017c, 0x8601aa1ea2d198dcd296884e8769483612f8a1ad98590000180702000818038f2f03fbf314c3f1422ae09efa3c8fe61bef41361890c1602fe9986600001c018100040c01c79781fdf98a61f8a115704f7d1e47f30df7a09b, 0x56d0f75322d38291740e884f2321989c93642feb206a0000381e00300c0081083a01e054173f30c0080021b41181c40ff2fdf89521fc187f38a431033e5c2844def486fbe023efaed02ac441673c8312099908201673fb15, 0xc06d4d203a28699b2a681080460ed6884f2110d949e9505145f8bf0000381e02100c0080a8200b3cd419efc03e1e03d09fdf59fd28855111bd0173f308e9e83270100837e09f2e4a803f7c9a24de31b7d9a4074180c3183, 0x13fbeb3fa510082237a0df826180da80f3480e81706a17e9149265408825808945af61a80003c01c0080306a02a0802cf35067bf00f8780f427f7d67f4a2154446f405cfcc23a7a0c9c04020df827cb92a00fdf2689378c6, 0x605410059e6a0cf7e01f0f01e84fefacfe94402088de837e0982e7e615423f2e4a803f7c9a24de318301b53480e922823249950cd8445a42585394517f1705f80016033adb8bf0000f0030150401679a833df807c3c07a, 0x465b12bfb5517e000108060040382234d3b58e0200e300003803002079a072a020067bf00f8780f427f7d67f4a20b9f985508fcbb7def9111bd13d064e023d61726f0c06d4da49e0887682f49298a9f06a80001c0f003021, 0x111bd13d064e023d6174335400106fc134a803cd126f18c180da9a40720e8da0bf28795340e884f26c89a4a85240486a94587ba9986bc61c678ef28405147693b3bab8419c77b77db309af81005009fd0f354d12f24ccad7, 0x6a57493fe8979291f623b66aa9c46a80000c0080702e7e611f97433040878cca2aba4a013fe89792b5d23ec4afed546a8000060840303c0040380a8200b3cd419efc03e1e83506e0f027f7d67f4a20b9f985508fcbb7def9, 0x1e6900267f0f01a8371c1d106ca5430dd4da05e36b613fbe937888de9be42a82e7e611d3d064e02944d10c6269cb92a3310c037e09a7956c6d4236fb1eb0ba19aa036878c201da4ec19f6c92d84c7d0a7100b84f7c6ab50, 0xf427f7c9a2df49bc446f418c180da9a40740101767f4a21a8370bf3070f75322d38291740e8878c6cb5b4a8196c367aacd1aa111a69dabfc1001d0000780840300301c0085f98387a05410059e6a0cf7e01f0f40e916a45, 0xde86d77d6f97f237d3791bdf904c2228c8880302002308c9982c80000c0f0108030042273f8150c00818ac3fe5eb4b408fd871a2c1d00001c03c1d063086290346cc01e0001e02100c0080700f02a0802cf35067bf00f878, 0x86d398855e89dd03d7757de2d88c8c403f0952a168851bf050f356c2151b98ab2ae95615c13320a8ec386abe01e00003c00c00810004700624f5d6482c1a8000210060180100e1ca6000a83e01e1801000405c2204f86e, 0x1889521fb61b2e26f40ca81faa8ccd68ba967ac5a8b50000180a83e11203c30020074167a23ef17e11e1fec90f0285216fa0f00001098007c183a23ef08e5a03c7356c2824a556517e000108060060f07298005cfcc30020, 0x16a1544409f17fbd0daefa7f237d37efc826111460239506932f6661fba2c0bbca1aa0000300205cfcc3002000811fa272e13e9537d1ce0ba2305f8000420180180e0040f0c002e7e618010004369d13ba07a7de360b4119, 0x7dfcbdc2ad211027c388c3e5da077a1b5df5be44640adf83f5708df4f49bf9a8c454011345c13851c05460172503d406040046f292ac2e4cd9793e0461bb3142e078000084070060060083c18002a0f84480f0c00800202e, 0xc0380107802a0f844e7f0c00800202e368c561fbefe5eb482a88813e30f40ef436bbeb7e0fd1be9bf45c133c605c203ca51997813895d26354000210060180103c01c0541f089cfe0b9f9860040010da0e50f03558ac3f, 0xe5cfe46fa7a4de1777e413850192199e3119c04200e3d163f7409c1cbe8b73311a12a7fb648e30000180183c0040879a82e7e6a812a0177959786e895344d49573c8d526e76c367db4b9cbb978bd34f1450e30000f010803, 0x40010171b4d163f7408730ca39329e5eccdb274939138086cf3ba120f7e829e63ab83cdcf92e918710a70f30000080182177c3ccc60f30000a2878e4000018070030040841f02e7e6180100040aa2204f847de86d77d6f9, 0x3f88e13fdc6c7c899958e30000381080300c1e04480f02a0b9f9860040010da0d51c7d13ba07aeeafbc5b0d82d03100fa5487f0a37e0a11361537d42b1e605de53c8db0d9f6d24a1aa0001e0060040840181fdf9cd48ce7f, 0xe6c9083d3ef16dcc209a54850e0148373b3a7f11c5b756c7b07980001c0180183c05cfcc300200086d21c01fe5fbf12a43f7f38a419f2e5462844def486fbe023efa156221b9b808270405b4fcbe1b693e2a8791677658dd, 0x7da1cd1ea5487f0a2cb9dfdf8a31480a16e65b82a6fa1db0ac721e7d527587180000c0840183c05cfcc300201c7a05b3bc8d963cf7d6f914231c8dc3f850fbdc28850ddbd0938e30000181080307c0b9f9860040010da09f, 0x16dcc08c8c47da1cd1ea5487f0a37e28c5202844db730a9bea158651c879f54e92b828e0eb5faaf63b56583a000018108030040f33f82e7e6180100043680ec71e8b1fa46b40e5fdb47044ef740f5dd5f78b6e604646212e, 0xc00c1e4fc547b6af83c8d963753fdc11aa0000182177cf0079078000084018d5074e7ddf3c01e40e800006042038018020783541d0781139fc0781505cfcc300200086d01d8e3795a2c7ec8ed0397ce089dee81ebbabef, 0x60f0030210f0e7c0a8203680b9f983e1139fc1d251df427c5b4280081eb983732b4183baf681890944df4413b65d0416065c03ca0119e6d04cd406ae62db8543f9867040811e9794355b3bc825cb2c6ed1bb8228c6a800, 0x7e618010004368500f495a4a3bebb436e4844088c8c415194dfce291860cf7a43784bcbf9aef81101504da54157063980b6857706099906e6a193f86abe038cc0b61d023740003cbe16e0c0c169e48e0f62b61c600007002, 0x4a3be84ff7505cfcfb40c484a26d0400f2805688c9b416d0a03d730e6d04cd406ae62db854033b2f0ce0807873e357458fd76cee08d6e7cbef955cb8c1bb7dccd0b33d63540000e00c00c1e021d9837765889cfe03c0a82e, 0x7c2273f80f05cfcc300200086d01d1403d256928efaed0db88109fe6c464620a8eea2da099a88210961409b41035729a441b02d4311e42fe672d99eb146350dcd5e074000108060060080703c074054100040c00f844e7f, 0x1463283edc43a83540000301c0080303c1fba2c0a83e1139fc0782e7e618010004369dd03d7757de2da181191884980fa5487f0a32f5973d7bf1518a1136c542a19a1570ae541a835277d6d8b916a0001080300c0381e015, 0x42008076fc05cfcc23f2e4a9be9378a71ca32e9c1e30587f02048a1c60001080f1bb33c658dd0000080302101e0541000405d2a06502324933e2104414e0b0235b71ba000018060400101f0df8260b9f9f2e4a89e9709a2, 0x780542a847111bd01f09fdf20b9f9a7ae5d0cd500200c9c077d15b119cd6140f585c354020df826fe77e2541139fd28a6f5c2180dae8036403c1d8dd1f26932f0e3a007f0c39d39b857a7a99b59a08ce96081ae37400006, 0xe5cb85fc8df4f49bd2895b867bf209c280c8231502aee03cd47ac2e1ba33ee90f208c3a2636a60b812d04a8c088870e089616a0000303c01c0080a82e072224da5f06a078c72044046a3079000bfb6d12b0e400003803003, 0x86d01df4413bdd03d7757de2d88c8c424c07e1fc28b2e7af7e09b62a150cd16a9510ace9964028cb8062568c43cc000060060f007002075b300a83e1139fc173f30c0080026add003f7458b50aa2204f847de86d77d6f9, 0xaa2204f86e08fbd0daefadf3cb9fca7a2149bd2895b23695219efc0c81d02c88ce5eab81cf011ae4c05d9203c7b6b6c1d36a05ddd0904be14f0231fc5422cb4990000000c070060780087ee8b1139fc0781505cfcc30020, 0x56daa4061ec5193c90e918000018018b502a0b9f98f3546a81514331e60000180200c3f74583ad980541f0200083cc44100de904c6f8f300000c0300201c0841e0b5075b310607873e0541f089cfe03c173f30c0080da03b, 0x1cc5a8b211c1a80001458a2380000180e00c0f001089cfe3cf408153680b9f98b5544a8219f2e0410a0a26f915030c398470aa0fb9b4100c10a850f3d1ec3844eb151362c01d6cc01e0101d9eb3345a9044a83a6591a1b2e, 0x2a0f844e7f01e0b9f9860040010da2a05450ce1442ae5ca40a20a1136c5423f3ddf22a02a8f66e7cd86183313afbc709a88201cf9ab6123035093587b9d6e3459021d6ed9dc11a531a9b64ee5cbf7551eb195198d6b6a1d, 0x6e7bf050b15520d877ca6a0a82aedbe5f85704cd41fc47a39b45a0c6cfb65c3a487754305c83a0000180180205cfcddb3b8dcfb9746ab971840adca8c63279d5b4a90f63980000e04200c1e0060043cf408b50f0e7c1d6cc, 0x180101507c080020b50f0e7c79e811a80e8441c1de997c6f91a827a2c8003a00000c030020420f06a0f3d022d43c39f075b3044e7f02a0b9f9860040010da744ee81ebbabef16dcc08c8c47da1ce12a542d10a3988f8, 0xc03772f9c117e238659879b81e00000601c00c0103c02a1542383a3320b8446f47f3bf01c8607e7cb92a72f1139fc1f09fdf494537ef936a6d01d86e236164681d324e78c900400e8a308526e79019d1d6ca08c3af18859, 0x9c1420aaa3247727ace9702e2269bbec4cced5543b3fbf6350000020064074c69a22676e700b50000181e0020422273f81507da00d902e7e615423f2e13fbe8ad88ce6a080446f44f50a37c864e023d6170041bf04d2a00f, 0x196b4813bba16bc78fd8d41cd97f3609a1340000302e7e60f84fefa2b6231228f9a6c3980000200c0f00702e7e615423f2e07c27f7d15b119cd410088de89ea146f90c9c047ac2e4f9b28e4a6f3c6180da83b4fe8d354911, 0xe5d0ccda09a55cd42f809a0000181e0211139fc0a83e0b3a00d9088de8fe77e06036a1101d3cb0aa11ccc82e7e7cb84fefa2b62339a8204f50a37c864e023d61703900837e09a544a203cda6ca6627243c0cf26661eaf2a8, 0x98d748178d40007e81782f0000380303c0401542382e7e62237a27a0c9c040203e1bf04c4fefa4defe77c8cf3f912e451a216a0000300201c0f00a83e13fbe937889cfe9442a888de8fe77e06036a110f182e07211df9a7a, 0x2a2273f83e13fbe928a6f05ca301d3cb0b2181f985508fcb92a72f2b6230446f47f3bf13d433df26d407820369a00d909a08c2d46a2ae551b291d33139219c3c55edb5b64740262613121ed3c3f653b318c634509813000, 0x4cc254746a987a3203c00001c018010030780e9e585902a0b8446f47f3bf01c8607e615423f2e4a9cbc1027a8510cc44e7f07c27f7d2514de6d4da03b518110f1826454f2970e5edb48bc33ab408c8e81300000c0380103c, 0xe6a0813d4281eb0b80203e1bf04dfcefc4a811a220cf1d061c6a6a64f8cc4e4c4fabc1796965f8ec3542f00001c0180183c02a1542383a3320b9f983e13fbe8ad88c040010446f41bf04d37ef91120ed15128794b872f1d3, 0xb20541005508e0b9f9888de89e83270107c27f7d15b1190a0020df826fe77e089cfe94537ef90c06d41d00f7960980604004678cc00e50881e34005e4ccb875b65f5e8d745fdfeaf2c350721b04c0000303c0420b9f9f2e, 0xc008173f30aa11f9703e13fbe8ad88ce6a080446f44f50a37c864e023d61700434428c6ae66a17570e0c9e1340001080307803916e6c5c28ff18b500f000007002018100119e36c15eaffa150bc0001e00601c00801821, 0x837e098477e69ea1405904c05f4003a73ef4ddf6ecddabec2f28c08878dd571e3f6bfc32701df24d8d9199e5c56c467351eb0b81c83b1353e0642e11bb8c467b505108fd3266c17e320000210048b4e0c9ed0a8d464000, 0x74e7de9bbedd9bb57d85e518110f1baae3c7ed7f9b2333cb8ad88ce6bbe4327011eb0b81c80f0761e1228f9134320f30c64ac33ee2078000084030020060f00701507c27f7d26f1139fd28855111bd1fcefc0c06d417020, 0x3681641339f02eef9e9e80dd9bb5d52fbe3c7ed7f85e5181e0230b51a8abb6523f54bb511d06702e000108030040380303c02a0f84fefa4de2273fa510aa2237a3f9df8180da82e0400106fc1308efcd3d4280b20980be80, 0x1bf04d2a06077dbb376936780bef4408ea666c873113146798130005f209b738260008597d026000038030030420081e0150c00b9f985508fcb92a72f0402237a27a8500101f0df826fe77e4331139fc4fefa4a29bcda83a, 0x119cd4446f44f50a37c864e023d6170df82695137860d1023b5b1b21ccbd0980bf4ac28e7bb0d29c50a9e0590000080180605cfcc1f09fdf456c460f948a080021c10aa11c446f476c0987ef2ee6a9ea146f90c9c047ac2e, 0x3829147c801d10238d90e63cc28c2c800006019dc001dcfb94ed8010000840100300ced87e82e7e60f84fefa2b62337ca2d04ce7c8d05977000773ee53b60980000e00c008108200088b4e082e7e615423f2e07c27f7d15b, 0xd240980002145b951d83a92281e00003c00400c10bb61fb9fc1321b87a3a02ce6cca8469cf9fe5feefb649fb22fc7813000004018173f30aa11f9703e13fbe8ad88ce6a080446f44f50a37c864e023d6170041bf04d2a060, 0x8b29910d8010000bc25d3b3926276502f0000380300307800b45bb61fa0b9f985508fcb81f09fdf456c467350402237a27a851be4327011eb0b8020df82695137e7f0c00983c1c10021674408e1d039b532561464cc9a27f, 0x13fbe92881704da2ddb0fd05cfcc2a847e5c56c467350402237a27a851be4327011eb0b9fcefc0721812a72f00837e09a6f36a6d0e0a45003a20471b21cc2fd2b0a31964d27ae92d0a9fef813305f314092661e41036528c, 0xe67681300007800801821cfe3f516e54cbe1e10d91a73e7f97fbbed927ec8bf1e02e0001e00200608444e7f02fa2c7e80145b9532f878436469cf9fe5feefb649fb22fc780080000c00c1083c01c0080a80f1120eb3f83e, 0x189094508ab8262273fb151361eb987313682da147442d0952cb89d07403dc0ab0a977c1b98d83345a9044a830059300d7c29482b6482f0000f00180e00c00b98731cfefcc0be8b702ac2a5df06e6dd06c666ca8668311e4, 0x62a26c3d59713bd10cd16a4112a0b211cc36529056c90b20000303c05cfcc10004ee8313ba9b416d0a1f6efc0a90ac303ef84a28455f442d1cd4c81eba9761c2580007800c0700200c0840a82000818000f757de0b9f9f74, 0x1f1bf05089b62bcd77c82605fa2c7ebb6096164ca3b8dcfb97623e5572e30c494dbef6c13008411d8cd0832e2c86c29d001001bbb7915311c0001e00e00c0081781504001030001eeafbc173f3ee8312128a115704c44e7f, 0x400f459b405cfcc5b02032822f5e1747719bee3026dcef6506d0c05e0006b8b9b8c0980003c00c038018020420e80a83e1139fc0782e7e6180100043680ec00f4413bdd03d7757de2db98119188fb6cbc254a85a214731, 0x8183babef05cfcc00aa084a28455c133682da147747dbbf02a42be885a39a9904a8a8c44e7f62a26c3d59713a2c01d00f0762cd5827c4c0ab4f59d3d17a9b64b4376c7b13fd0a44c21d5302f3348225411c2c80bc00006, 0x3803002040010cd16a4112a0b211cc36828420000060f00300201c054100040c1dd5f782e7e6005504251422ae09f442d1cd4c8089cfec544d87ab2e2745800f3d705ab216465d86d6105900000c1e00e00c0080a820, 0xf565f9809d1600e80783b0b2e04931eb3345a9044a83a6600b2343c035f354a0a0b20001e00301c01801015040010307757de0b9f9801541094508ab8262273fb151361eacb89de88164cd16a108822546c92c85288e059, 0xb2650683cb3682da14373e622c01de311da63965ed916a00010802300500b232e583806be20a1340000180e0040181083c02a08002060eeafbc173f3002a82128a115704cda0b6851dd1f6efc0a90ac44e7f62a26fa2168, 0x7808002774794257379c23864b8ef8d40000181e020009dd36508b7959bf6d12e3bf430a70c80000380180200c0f00a8200082273f86005cfcc00aa0eeb0958a89be882743d5977de28455c13e600e8b43811352a0b032e, 0x1122c0303ef4a8a8c683cb56c7b0643ce5348984e87ab2f0944de7f62b2a0b07442d1cd4d87307020bc7c6f9e62e1d2450c1764bb6a3ac5b8b22f0b5e4e16e05d80007871fa20607de5a39a9c33befc06bb1dae837400006, 0x3203e37ca545462c01f00f6874295b22610e7b1fe8c879c3506e8bbcde70a181e42fe4bb46881a1929c860810000080703c00601810815040164ca04805cfcc00aa0009dd4da0b6851dd1f6efc0a90ada1d0a10eff41d00f, 0xcfec544dd9713a2c00789a3602d4409eba730584080000c00c0703c0040543002e7e600550020009dd61289b1139fd8af4413a1eacbbef1422ae09f300745a1c089a950164ca0d0796120da0b6850dcfba3eddf815215f35, 0x728d0ece07b7fa365410ed79cb2f6c9c2da806120a4859f21a29689bc2880950b51b68527f881000fe1788b5000038018060420f00a8200081eb9803ae88181f79687020bfba82e7e6005504251422ae09f3532095151889, 0x280592a681c11d5f40780001c00c0303c02a0800207ae606d0173f316d0a02c9946e6183babef002a82128a115704fba3eddf815215f442d1cd4c80f8df295151889cfec544dd9713a2c01d03b1a0121e5e5f47a20764ea9, 0xe5c9ea198010000f0030020060840a82e7e6005500b00740f844e7f01e18010004369d104ef740f5dd5f78b6e60fb6cbc252d10a3988a162bcd4559908260bc2c994103a2ddb298771b9f72ec47cae32fb84d0d462665180]
private def sub_c_0_10 : List Nat := [0x7874847000043aea33d9c112000108cb1020000168b0d4002ce1ec56c16400003160134000060720e40000e4de0e8000068260bc0000321c070000068160540000601c094078000060180a82e7e60055000f0aa22023ef4, 0xdf23d617059a00328519a24a8224300a1e5efe77e01c36a0b81d80b11c35c5c8262604b478b9f680ffd4b8b517632257dc53a832c1a6210ce3506d80003b3346a000004a306580001c1006400000542c5d800006a745a800, 0x119cd4446f44f50a37c864e023d61705909a9441d25403820444d0034436c6ecf91e436c00653cbcb3479000680974850dd0000044b80f51e15423c2f02a2237a27a0c9c041f0df05e2042689fdf49441d72e2b62339ac28, 0xe020f9dc68d44e624774e5d5261ace57b1dc000018060040f2058b008fcb92a03e0762feb21c92d9a9b649d3c2a7b07d9d48b83d80003c077059989d3d4db25609ecb003cc0000112e03e1781551e15423f2e07c27f7d15b, 0x12eada1eeb9274411a025d0e84287b000007a07473b91e6000030030420080768b8162c02a847e5c0f84fefa2b62339aef9e023d61726f111bd06fc134a8438301b512e3cc7b180365908f1b501dda0329b521dc0000183c, 0x60841e00e005a2e058b04de0fb7a0df82611c8706036a0ec7b1ec2016027cc161ca74cf1ba4582d4364a1e4123d8000060060840100e8162c023f2e4a87b0ea4f9c2a395d21e3c84d4080000078084018b0e5dbd13d433, 0x2603d80000e00c00c10802079a2c0089704b0be05a8f16015423f2e07c27f7d15b119cd4446f44f50a37c864e023d6172514df0cc6fc1321c3b8799c11edaeb5de5fb384e9dc45c34428c650b72c2f77496c644e3b800006, 0x111bd06fc137f3bf37c85508fcb92a10e36a0b81d9c13580454600c08008cf1a66950394d20f6201ae729e5e3a8b37041d21ae10000003de84381f3404ba618854440e80b06be2120000010803d768b72f8b7192ec83a6d8, 0xdf49bf7c85508fcb92a088de84384beb93a83d8631a2a243d80000e0040f01f09fdf49bf7c888de80ec2ae53cbc6c968acd17fa48e90d72111d8650fbc1074d608f600000c0700200c0841e40b07c27f7d15b1189bc300a1, 0x2b62339a888de89ea146f90c9c047ac2e4a237e098ee0803db5d6bbca96705f8619426181280000400c1e68b1e61801f09fdf42877c85508fcb92a088de84387b3404ba4283a0d7261884e11d4d4c3d80000e0062c01f09f, 0xaa11c4b95cd566c8340bfcbc3097a100000008610c200000ddc8f6000103560a467073f2a0631dc000010060c618c002e35a46b2b2063000038318400000380180200c0874580112e09617c0b51e2c02a847e5c0f84fefa, 0xde89e8327010c02846f82fdf3cb92a01c0761a86d8250803b87b10011c35c8895cd73aacd91d40d02ff10e5e184fe8128001ecd012e930c43b6b6c1d421da908880004271887000111bd02a847200374800000802237a03e, 0x1904c065b9f22e2d48c4b80d61ac000212e44600000378045c00021208410003c507686c96ed8419b33651991b6400901140000f0e9900000084ff0db0000f0938c20000044b80f85e0554784d07c27f7d15b11815423888, 0x6800010f1e24000001bc123800010d032300000089701ea3c2a84785e054446f44f419380f2e07c27f7d15b119cd6146f91eb0b85c8df05e35c0e02578a134610594a20e9fcefc0c06d4171142083be801a214632ada826, 0x9a0f84fef9185cbb7d15b119cd53d4280c9c047ac2e4a20e8300a14a9cbc6f82f7f3bf0da82e07602c470d71721af5deb9d01aacea621790e7c8c2972382d5e82fcdd8179d50cb24019cfd9f31a8bfca70341df6f69e991, 0x12e03d4785508e2237a01c04af161781509a0f84fef9185cbb7d15b119cd53d4280c9c047ac2e0b29441d06bd01aac2f10820842f5a1207907ed7f86b0013e6800f23441780000112e03d4785508e2237a01c04af1617815, 0xdf2308306fa14205797254e5e37c1789743635179818db048893a0cd99b28ccb31c3a750156ba2500001f088de837c17e80cbc6c8d20c6246cf89380000c00a541230000f0911220000743845e2440001e43d1a80001a001, 0xc9c047ac2e0b29441d060142953978df05efe77e1b547e4a8959220304db6c86726e000170cb89c3207292c26c000011e3258000108e51ca0001602ad744ac006f4039b3365199663874950000aa11c446f4038f141f09f, 0x272e7c8c4eab003214b93818c32e57c8a0ce1dc5006b0001c00ec60140000500770ee0001e2262720010610a73e4608b90a0001ac1a00112e03d4785508e2237a01c04af161781509a0f84fef9185cbb7d15b119cd53d428, 0xbc428951373a8350128000d60d00089701ea3c2a847111bd00e02578b0bc0a84d07c27f7c8c2e5dbe8ad88ce6a9ea14064e023d6170594a20e830254e5efe77e1b505c4a09b90ad77ae74005e24e27872af35e85bd6692c, 0xe6b0a37c8f585c953978810693e43580d59a4881306b00000d4e06b000085690340000044b80f85e0554785508fcb81f09fdf456c46735111bd13d428df2193808f585c9441d0601429500e04d0b2095e28c20681ac40889, 0x13fbe81d06036afe77e12c19112c7df2e2b62339ac28df23d6170a334561c9b254e5e02c35db8c02968068770d60001e23a0ee0002aa8f0c0220daef47f3bf01f09fdf40e89b04785e0553d064e0237c17cee78bcb8ad88c, 0x4a0044b80f51e15423c2f02a2237a27a0c9c041f09fdf49441d06014237c17bf9df9be7972540386d41dbc5185b3355eca2546659892b2004d8758440d62388a11d0d60014785508f0bc0a888de89e83270178a0ec8003e, 0x2760009410426ec489c0000047049b8000428b4940000d40541f09fdf456c466f90aa11f97254111bd00e03b12fb3355eca112cc4e4e8d364280910dd4bad00471c226049c000218ce4880000200d59050000006ee044800, 0x85c9441d06014237c17a540380ec470d717253488eb91aa752805d42a2420a6800042dc0a880024e0541f09fdf456c466f90aa11f97254111bd00e0601dc4e35613b437b24a0b3139241431b1229a000016922820001e227, 0x225c07a8f85e0541f09fdf456c46251075be42a847e5c950446f44f40735deb90bc7504f0a71025469c1b20bc000108a714e0003586a04a0044b80f85e0554785508fcb81f09fdf456c46735111bd13d428df2193808f5, 0x2a7950c30611dc000109ac0d60000089701ea3e1781507c27f7d15b11815423888de89e832701851be7972540381803586a24e5342f0dd2443bb5613bd92cc4e4863141950a986130c18c000060c21840002194254c00025, 0xe5c950911384364b76c20c0d43b85fc5ccbe688938b71dc00001bb224e0003180112e03d47c2f02a0f84fefa2b62301d05508e2237a27a851be7972540bc428350dd2443b85fc5ccbe6882d0b70bc000108b716e0001f06b, 0x7418050815e5c95397bf9df9be4da80b1dc438350c2418453109042567527c8b226c4880891d2006649c6930220001e2a12700007b25d681884981d4db1b689110e21c0001e6a62440000a83e13fbe8ad88c075be42a847, 0xbc0001280112e03e1781551e15423f2e07c27f7d15b119cd4446f44f50a37c864e023d61725107437c17a540380ec3185e11c35c5c811d77ae46a9d4a00546ea1080220001f088de837c1785508e0701d88e1ae1004fefa, 0x25a7ef6486318c688901321dc000012ab0c60000089701ea3c2a84785e054446f44f419380f2e07c27f7d15b119cd6146f91eb0b85c8df05e35c089fc04baef5c8d5ba85149812da78e7d0d85e2ee4707ce6c0bc00010c64, 0xd9218c631a22404c8840000800044b80f85ea3c1f088de837c178113f80940a85508fcb84fefa2b62339aa7a851be4327011eb0b8300a10380ec470d71738842f20c0d43b922dc2c10958770004bb97c94127436bfc6d8b7, 0xc06d40590a0d4421228611e6618a28e41a848895aa52641840003cbe04c80000e6a04ac0006a05c2237a3f9df80e41f09fdf21542381c0164dc308f330c514871101e60001e3ba21c0006ee5f2501690daff1b62dd799fb, 0x1eb0b81d1085103192b5c4210000446f41e469079cd32c44200001507c27f7d15b1180e9228f91cc3ce69a562c4a207300000c798798000800f8446f41be0bcfe0150aa11f9709fdf456c46735df23d61702e7f3bf01c81c, 0x1aa178a28e621008c718c633629c40951a706c83080007c27f7d03a111bd1fc86036a15423e5eca6bcd7a1b2436e7c7191c8ed9b0958e3000085d092b0010bc0aa8f0aa11f9703e13fbe8ad88ce6a2237a27a851be432701, 0xdf2193808f585c9441d01cd77ae46aeab0bc514731081c608c340c612a308cd9412a242c3400000225c07c2f51e0f8446f41be0bc089fc04a0542a847e5c27f7d15b119cd53d428df2193808f585c9441d01c1dc1875deb9, 0x1c84406410e1963b8225e50d000010a8a1dc0035608ce0240ec3933d8fb28928e6001bd1fcefc1ba1a9e292a1c63740000388238c0006100225c07c2f51e0f8446f41be0bc089fc04a0542a847e5c27f7d15b119cd53d428, 0x30c514520d41de3740003c3f02900006100225c07c2f51e0f8446f41be0bc089fc04a0542a847e5c27f7d15b119cd53d428df2193808f585c0b9fcefc0729441d0601429500e1b50161a06eeac1cc618a28d42504dd228a4, 0x4cc1a00003c19e184000032361780002500225c07c2f02aa3c2a847e5c0f84fefa2b62339a888de89ea146f90c9c047ac2e05cfe77e0390c02846f82f4a8070da83b0227f03086811c35c2f0dd1cc444353c525438c08800, 0x13fbe46f82f0c9c07976fa2b62339ac281eb0b8128110bc184173f9df80e75c8e8076070520cfd762786aa5107418050c3336b885ae04f258322261f5ba94f0c684f0002e46790e1c8002140d71723c6ea0cf00003064023, 0x7c27f7c8df05e19380f2edf456c467358503d6170250221783082e7f3bf01ceb91d00ec0e0a419faec6aa51074950658e60ce0c8186d9064000fd03206400158c4c4368387300000225c07a8f0aa11e17815111bd13d03e, 0x7c27f7c8110bc180da85508e071fcefc85e37c17efa075ae4740680643c8d225105c32c06815e5c56c467354f50a0327011eb0bb5d8251aa18619c4c1cd10cb7eb4ba87d40680009e0044b80f51e15423c2f02a2237a27a, 0x85e2202382e0c00f80aef436bcb80e09f7f237d3d254df5be77e02f8501901d2512b60e78088c1ebcd61702502217830ebbd72354740681961107200dc002041a0328ec914058005103192b5c40640000089701ea3c446f4, 0xd310c678000425004e80000c00964867000038b005700000c3f84f00003812024000019fd84400001804008000019f50250000340887a7e80540dcce03e0000305702a0000301f0220000309d01a0000089701e15405a8f, 0x4d207300028e95000ebbd72acc4b80f011be8117324ac33d009e4b8833c00001d7202c12c0e12e03c1101fdf80cf9a9478300237d73608805886ebb09e0342b8a628a0903389d018dc40d86f7f30de410fe1bd97b299a9, 0x225c8680be88090736b9d7603c046fa01a559244211e4b2c8400028e95000ebbd72acc1284f53e02c0b6ff12e03c1101f01ab2c790184d931c818000063c879000437b65bdca41e4000046fa045cc9009e43cf71078800, 0x1a420ab1520ae4a88400000cce895000df40577e0623c846c928000065508d8000065308880028e95000ebbd72acc4b80f011be81173202c09086815017d10678e61e240e7bc2121083eea11019e000fa14243644000016, 0x1b833c0000112e03c0581fdf80cf9a9478300237d7360880581243f21a05412a9fe89aec278cf22218492e5eca642099869125150060e684240c34800078eb49980000225c07808df40581200b03fbf019f3528f06012c0e, 0x7f30dc841362205592439f84286c9c9175964e36ccc72569dc573436251848e38b1222440002144a4e0000033b84d80001600225c8680be880907302503fbf00689211f0856581adb2420000066dc370000030fc1f800003, 0xe880907302503fbf03f00f067cd4a3c18011beb9b04453fbfc1100d73f0848bacbcd7b683101a8ab31c571080000580089721a02fa20241cc0940fefc0fc03c046fa19e0cf9a947831cd8220a557c0340d86f53fbfc14822, 0xcd84e08e2de2813f5c814c0000f14f1400000f09e13c0000550780112e03c1111004a02c0fefc0fc0237d0cf067cd4a3c18e6c1139929f02dbfc1210ddb1b68a71381269de638ae9dd402021e72760004881600225c8680b, 0x59746c311e42fe9cc92c4b2782b8a60582a6618741551a853884000078c58aa80095b768a995490564021153000084f4954000536548422a60000142029a0000580d0361bc0b02400225c0781fdf80cc1282921bd132f99b, 0xdf8fe7a20e61224209b14c9ef46cf209100002c06acb035b68a60000d22440b02400225c8680b04b03806f441cc5903381fdf81f807808df433c19f3528f0639b0441b82955f43f4a8055a6029036089fcc372204210793b, 0xfc2442ba560ce298c30c12119acac12a34e548c6dac0d2000128922ac4d8ac0003c83787f10800005812117374420a60c1181ba46080000d204a600000c4208400073d50c840000d20044b80f011be86e0160484340581f, 0x49086c778910b0931c5891000e7d5f00112e03c0581fdf8fe61b8330a023d0d8910b0931c59080019e49411c1220000089701e02c0fefc067cd4a3c18011beb9b04414aaf80681b0de0581202581c08886bf986f8a4348cf, 0x2b0244311e41bc496258ae2107752b19b17a61add8ef0a086c9b2481220000089701e02c0fefc7f30ddc5cad0a04200000b03fbf00089701e0237d15873e45c19f3528f0639b0440442e452abe01a06c37a5404a0a484136, 0x17a61adddb71de549b2ed81b656b648632b40000115a2b40011b2372b400010b612a40001095a2100001280b03fbf03f00112e03c046fa19e0cf9a947831cd8220220d22e46b8a557c0340d86f02c0921f82921a055fcc37, 0x225c07808df433c19f3528f0639b0440441a45c8d714aaf80681b0de0581243f0524340abf986ee7c8be6b0c47906f1258962b8ad38b2a63bc740d42b40000581fdf8e7c8be6b0c40044b80f7f30dc199dd4ac66caa108, 0x2b42441280b03fbf03f00112e03c046fa19e0cf9a947831cd8220220d22e452abe01a06c378160490fc14c0e21a055fcc370c47906f1258962b8a9cad30c3a1ec0a62aa3536d0572dc3bca75792b80004882501607f7e07e, 0x2ea54c0015a1220940581fdf81f80089701e0237d0cf067cd4a3c18e6c110110691722955f00d0361bf9943f0530380b10d02afe61b95c04c80411cee2362ba5683d1269336d15330c3a0531551a815cb70ef29d5e453000, 0x2a095fcc3719e1f8488a63ba79d2b13b0c44962599b15c550840bd30d6eedb8ef2a4d976c6542fc9743509100002c0fefc02a094531dd2b42440089701e0237d67207a4d89d9270d4f152020c79654f65ecc10c4ec00003, 0x1607f7e033d72dc4a3a5456609427f358300237d7360880885cf3253efe61bdd4b763bcc6850436299241452664ec0003c6682980000112e03c0581fdf80cf9a9478300237d736088088348b91ae0340d86f02c0921f90d, 0x1a06c86bf9e88e7caea972bc15e578e6a2e674819b820600001b202bc0000581fdf82955f0160480960700112e03c1110d01bd10339642b4398ae2562ba000035422b8000109a62b40014fa4811e4cca9800003aec4b80f, 0x124000033f31220000089701e02c0fefc067cd54f82502a51c0402287f0637d7360881a46b8b9123aec2793b22218492e5e206248ab1330d20000581fdf80044b80f011be812ebb09e05488e5e2a64e50d8dc02c091a640e, 0xe8803c0fefc7f30dca26f9ca64083d0720c0fbd2a02e123aec8183308e26c1f7363510fd8a8923681537c42d16d710f38a31968f486c7627654adb9560000854813b00029c72db721a00001aa320600001b741360000709b, 0x238ef0476e933ac7af085000002c1f74400225c0781fdf8fe61b944df3cd8d40607df0fc509b40a80cc3d6f885a9500277405c244238b920c5865005020c0000183c4785840000265c5800002e1972a4f395d0000044b80b, 0x2c0140882482c286c7938741ab2deb0500000044b80f0d20103000b7df0fd8a892e88580fe03e03fbf1fcc37289be79b1a80c295017091d7640c19847137ae45087adf06d01de2901a41a2905011e43ad621b2728b3362cb, 0x20c3f0c71000a0000070fc1f80001e0a220c0001e6a91e400000897017d100781fdf8fe61b869289be7299020f41cb2f0607de95017091d7640f5c83ee6c6a21fb151246d02a033df10b42380401a184fe44e14e5740623d, 0xa000001aee2c40035d95673ef21e56b42c200001c292ac0000089701e02c0fefc067d1034847d7626c020d80800f9fcc37289be79b1a80c0fbe1fb15125cd417091119dd01d80d2ac184280140543649c8f22c848c2bd17, 0x78e5a40000300d3f0b1000006dccb08000161a41f74400225c0781fdf8fe61b944df3cd8d40607df0fd8a8923681501987adf10b52a02e1222d8238041b1aec2009b206142180623c8913400952c21a8b113b4b172c519b9, 0xdf80044b80fdb5b60b616f00001801a4a2d8000ab39f2c4f2b6d15600014005f4400225c0781fdf8fe61b869289be4170910082252eb40d1a588b5edadb23c8b616b00000e8496c000018019692d6001dcb4025f3f36ceda, 0x207d102380112e03c0fefc7f30dc2816187ec54509b40a80cc3d6f885a5137c80407d8a4b586a41855b4696f230589c3ed921c921ed5ac2e07f0a4a8bb6f4e0b8956000084c017100000b4c170000e7c8c1172300000581f, 0x225c0781fdf8fe61b8502c30fd8a8921426d02a0330f5be216f351185137c80407d8a406a0c2305bcb1387db2439242a8b587f0a496b2e14daa7a562c8580b900001c668b800007952cb580008002c348607de95017091, 0x5c24481f4408e0044b80f03fbf1fcc370a05861fb15124284da0540661eb7c42de6a230a26f90080fb1480d080558b906a4bad00b796270fb66fd10e490506d608454c524b5956000100058690c0fbd2a02e12240fa2047, 0x1223139a88cc52034819562c4f14b7ecbd98909c05eeb50268599fc2934e0868bd2769544d00078aac1c09322de000ab05000225c078690081800586a4bad00b7962db2ae0ba1722c40000180668e5c80000b0d2181f7a54, 0x87ec54491b40a80cc3d6f885a9539a82e1222300203b01a5bc26b431b25909185720cb2c896b516600005f440d211c0089701e07f7e3f986e140b083e289be79b1a80c0fbe1fb15124284da0540661eb7c42d4a8013ba02e, 0x5c244460b600803426b43198364b21230ae418512cb1cfad5330c93ce784d8dc16244085100000628851000e5cf0c582a31459532f8c91440000089ad7402fa206908e25c0781fdf8fe61b8502c20f8a26f9e6c6a0303ef, 0xd582cc5100be881a42389701e07f7e3f986e140b08607de9500277405c24462033c52dfd56dee1600002800be880044b80f03fbf1fcc370d25137c89ad748e02396107dcd8d40607df0fd8a8923681501987adf10b52a735, 0x166000586c7d942cc5800000226b560b31441a80581fdf81435d07b0d21804b80f7df0fc509b47f30dc2a0330f5be216804ee80b8488c410c39e618b3000018018e71ce0037d6fc1b07c443169d748e03dc9c1ce0000089a, 0x12e1a43000f016fbe1fb1512407f7e033e6a0b84888c008037a209d2c85827d0e72ac000019132260005800112e1a43000f016fbe1fb1512407f7e033e6a0b84888c008037a20a02c8580598e7166000072c21ce0000161b, 0x1e07f7e3f986e1a4a26f916010364a4210c4882809ad748e03d8472c20fb9b1a80c0fbe1fb151240cf9a82e1222303d6f80086d0993803121a8b588916705a28861226434ab1239c0588d9ee51660000719f2c400058001, 0x12e03c0fefc7f30dc34944df22c0206c94842182809ad748e03d8472c20fb9b1a80c0fbe1fb151246d02a0330f5be216a5405c24459d874ff1443090db696fcaa13b3d52492ae5421c8f5a9cadb3a10821000017d1000897, 0x3fbf1fcc370a05841f144df3cd8d41b40a80cc3d6f885a013ba02e12249ac38eb1444c8430001601002800be880044b80f03fbf1fcc370d25137c89ad748e03d804ee80b848ec910c9082104d1451449304200002fa2001, 0x84218580400a002fa200112e03c0fefc7f30dc34944df226b5d2380f611cb083ee6c6a0303ef87ec552a0330f5be0da0b3264dfc266810e64ee5c842000ab4f84f2d021849d952b6e2cc000b008002fa206908e0044b80f, 0x1600044d6ba017d103484712e03c0fefc7f30dc281610c0fbe1fb151246d02a0330f5be216f3505c2444600407603426b4314436506118d6a218890a20000f0768860002c04d0500842890611879421821000042d9c43000, 0x225c0781fdf8fe61b869289be44d6ba4701ec303ef87e284da0540661eb7c42d4a814516110437b625008f0a20000581fdf81400089ad741efa206908e25c07bf986e5840277405c244620330f5be0da10e98e14428800, 0x3ce29c9db12d0218489db46a64cac3aad4f9420ab6bf245b25115613662108b042001be0170913682cc5ba3d196574f38a7276c4b40861b68d4c299325feaa93b90e16e0001e26a1660005109a003ad42885100014005f44, 0x698fbc0a82f1422ac0080001607f7e00112e03dfcc370a80cf9a80de881a4da02e0c00f83d047288245f7ef8df22312a43f85bcd849315350140b089ad741ed1c0b0080108510514181a844e8d8601c8810b7cbe8f46595d, 0x1c20800077a012024006f2dfbbc00480900002c0783e0080bf9b0dfdf3bd21b8850160000302001e0001281528e03e1f0a5071bf0058000161080086081803c0080000dd540780001607f7e62900225c07bf986e15021439, 0x26e9147cea2d4682085ad10842fcf28270a0144060379eb708518370000380100606e0dc0000200c76828800042c342800000481021000002f142006a05e100000035e00bc0000b02c7f40d86f0a404f9a94702b05e0d009, 0x85bbe81d0c3df86d42a804196030644f5c084b0518500d370b043ff4dc1a40002169a1a4000035c2108000010166d03000f87fcbc2b3ef70a0b848888de89ea1403e13fbe438c0a189c047ac2ddf40e861efc11815402128, 0x1f0fdf7888de9a8b51ad170a0dc211b4e5e158170914f50a01f09fdf21c6050c4e023d6168692a8422dfe044ac1a4000010c003e1fbef111bd3516a35a20f84fef905c247978718143138090b70a0dc211b40ac9ea140f5, 0x87efbc446f4d45a8d6883e13fbe417091e5e1c6050c4e0242dc28370846d02b27a8503d616efa07430f7e1b50080ec348613f80b0ea0411646c8aa208888690424a90fa1a0c306900095851d101080001e04108200000860, 0x13fbe417091e5e1c6050c4e0242dc28370846d02b27a8503d61688c0080ec309fc058752900411082c8429b24101a84d1a478a3083e8d00913d08507404c4c0240000061d03a0000047384d0000063f44280000202c3000f, 0x846d39785605c244446f44f50a01f09fdf21c6050c4e023d61688c077a8b5190b5a21a41384851b8586325610b712df86a0bc34077041b846c86b97813423b392f40820000080bd441a41386001f0fdf7888de9a8d6883e, 0x70a0dc211b4e5e15817091111bd13d42807c27f7c871814313808f585bbe81d08c0080ec209372864acd2672cd84702439f7fa4c17a1fb0e8238900d5ca6184d02d12700c819000042ea42400000202c3000f87efbdc2837, 0x663a38db07d2ca9ac80843000018015670fa0030adc94d01a40000170a1090d8342561070b6d9cd89742191c0d438d064f408200000a1b0684af0b6d9cd82142191c0901aa1239f79022e7a65e7941040000b0c003e1fbef, 0x2720b848f2f0e3028627014360c8650233729141b9b4187bf37c88836a10751043217a8c2080000202c3000f87efbd2282e123cbc38c0a189c046503e13fbe81d08c26ae14210880091d8aa10817b8584f08508648835069, 0xfa00001aa00820000080b05c2443000f87fcbc38c0a189c041f3ef13fbe81d6f9111bd10d83706491465023082fc4920cb3484e03492bcd99c8d011c260e7c1b800003a8b51ad10d20000580107c18007c3f7de27f7d03a, 0xde0028050000020b84880f0080f8301b42730fdf7f2f70a2204f8710adbd37d6f98149e862428e023d61683709a1044be7e117a8b518692162881b8000064e8510004364dc95928db39b08e39f7901a87b07d1160000192f, 0x9522c8000032322c000001017beb51ea244777f4390314524c3d82ab882a00000b3f88e2e20a200079d2b0280500000102805000014501050000010650ca0002009712e0001e67f12e000030a8116003bb80a014003796fd, 0x1160cc0ff68188fcb9b4107e8037a20920084e50dea2d4777d118650502a0580b20b240da18d32502debd8812088f4549601aa15cad0df150000030028da37c0003c3be35400021ad82dc0000b14434c53881b7e5801500c, 0x1b822c1706507c27fa21b4e6d0401421b1504af6c8332a42445b4287de9502381fed0311f900d1240ec9c84d0b240da18d32515ecd89040a62386916e1aa2a40000b00203cda02e1220f830037015be84f8b6850fbd2a0dc, 0x7e46d1fa00de88248078041501cc141084105802b82800002c0083e0c00dc056fa13fd10da7368200a0078dc1160cc5415208e0b8488b6009dd7b4092272194548a216438c5859e050000018e91c60000586006e02b7d00f, 0x3502a0311e42ff6cc519b9c6b72cb08a800025c0083e13e0340f82e122311f900f0088202b9022105504e9b4e6d040d40b61b822ee0e533ce28c3da38975194581679ec2a00000b12e0f830037015be84f81f05c247b40c4, 0xae4af6c8a809a16481b43a184a06b8b91de4b9cfbd652e2d4b729b590e38548b21999dae0a861d2003776f131e2c8000036de2a40009700202c078dc1160cc816a32a4011041082a86d01709107c27c5b428e8811f9b410, 0xdb39b33911c73e3ade406a1ec1f43e800002e7c17cf40d4f287580000202c4b8287e26d01f06006e02b7d09f7e803c6e08b067be01709116d0a1f7a54e8811c0ff68188fcb9b4103500344900427286caa1082048209c6a3, 0x20f830037015be84ff363506d2083ef4a80b8489031da1647480f1b822c1984d16e013ba80ded0311300ffbcfb65728f60004ecf08ed0000049da5bd443ac000010161801b80adf403c6e08b05c0a1f88e90ca86c9416c, 0xdf00eda98f61fe3d80003cc623fc000010161001f06006e02b7d09f369cda080e9050fc4173f4436fbd2a0912064a11e8cb3ce2482c80f1b822c1984d16e6a076db3272d0c1db12d02411a988e1ec402c3c16b703f40000b, 0x5e6508506a1a03d800002242428000400020b84884d0764007f8e21d945c3510a22422773dea718388000035304480000376c4280000b08086c3003e06e02b7d09f7de950170912064a0da7368204e5a1bf401e37045833, 0xc00dc056fa1b822c19a1b07c27df7a5405c244819280a7cd8d41b48203b4748287e2fd11e8cb3ce164268b7272d0c32ef816d0a3a20477f207fb40c47e4013ba80d1240ec4750c2dc441068d5a6f71869057b3c3d8712e5, 0x202c2006006e02b7d00f1b822c170287e23a43283e13efbd2a0337f26d39b410350fd006f681242440203b27286c26859206d0c940b747a32cf38edb663f495ed91ec4122707b054363060e723e4005b8000160076c80f, 0x6241ec1512b1b18336c8571ce37c8015a23f4dc7e910050000019c41fa00005ca90f60aae20f60000040583e0c00dc056fa13e6d39b4107de950140eb7e81f51e8e97e22489c8b71ec2dc0000b05c32cae9e70556fc7b000, 0x361bca3815df220c1576d06e000037500540000080b0804e50d83b3680b80786007c0104883701424b7d7681b827f9b0c41160340fbf47de2da083f27f2950143f11d21943ea3d19679c759d616e204280f609a16481a00, 0x2e7922a86a07a341cf8bb1760000314b214000201224364a095896db39b35c91c090976120fd0000044baaf03fbf1fcc3753efd15f1fd0361bc09825052055260b73bba8ca6b651d2000030023982dc00006eb81f4001fd, 0x46c68c8900000c3d07a00000c380700000020a0a3a5402c86c1b87de64a3df68e9df84a1598fdd45a8eefa231762ec000010801641401604804f9a9474a80950daaf03e42a0c6fcdf5cd8220ae1d24a027ab389d24e25904, 0x71095f02af027cd5f3112df20a870044048d310d9285663f7516a30d2c4c87d521f42748987f9f25185a0000071085a07f0fe000140162e686c588af15844c000021582b0003851582b0000060043e87d00001c44889000, 0x1689300810f3624588c26608a1da210b115fa188c80002c7f40d86f0a40940a83884a090098290ce5c44e94d22c460bb44a0200400000e3d04600000e4ae4580000101625c141474a87f40d86f0fa20c0b05204a057b7efc, 0x4a7f40d86f03dbf1f311202c0908fc431204840000601c47c8f80046c47c8f8005c8f5c8f80012e02c0082802c7f40d86f0a409009f3528e9500a8252722ec1176f0faabf7e6fadf238041f5a070f987a044055094893e0, 0x25c00828027cd40a8253fa06c3781edf8f988928f0fbbe77d75a43643c826a3257b649096e2a05689603625e0000100606c0d8000163fa06c3785204a05409f3503dbf01c42551e1f77d02422c4627b92c00004f9a815]
private def sub_c_0_11 : List Nat := [0x1ccfc6549e78944e0d04f78980680d000050058fe81b0de14812013e6a05412a1b51e07bad07ddf9be81c3e684a448978670205692613023f10cc40932600010d82802c0903395a13a04f9a9471ac2e2acd372564623b130, 0x1ccfc62a4a90c279eddc4a1d03f7516a34464d40002802c09009f3528e86c3389d2b55669b92b3cf1d89a800050058121fd4360682b8672645680d00002c09009f3504a4aa219881264c8000010500950d92809e05812173, 0x524e4f39b921adc4910fdbbf2e80b86a115a39b593a56e8d08090100000af593a00051d2a025114ab65c88a00002c0082826042b7d013e6a51d57c18e6c11012a1b1d24a02782281c4640b0243fa5cc0d0d71723bc9a857, 0x50058fe81b0de14809f3528e05412a9f436464982af03e429fa6ff1d208a0c43fdf9be95f128e6c13c221351ca20480ca9b7f77ca58fdbc6dc48c800006c90a5800016004200811ca0a012a1b25013f7e01604851d2a013, 0x9041842213e0ce5c4b19ad8303460d76f0faabd918f41f42b2391670ed5ec7d0000020a00b1fd0361bc29024027cd40a8252e6a7d0dddf7e3bf07301f070f9a67057eb50943b86722c568ae5370624c0000030560ac00001, 0x620000187c0f80010d8ee14e0a00b024027cd40ab4c3fa06c12a9f03ef9a671120ee200338d60625688f8310000f0400800000040582828e9508c93bd47a890d8ee14e5500b024027cd40ab4c3fa094b993905644498454, 0x1f40c77e099bbe0c40009700202c201fd04a0540d86f027cd77e01e81c29cb981604851d2a76f0443ac730577f220e0c7360884ef51c376ca020aa44a1e279c3f0cf926264b38aa1320000082828e9509d8250621f027e87, 0x5405829025071097ad3860889509dea204829c09f357cc44833963168930e41131e84e43b0458843e80000105051d2a13b14e550fe81b0de04f9a9397f3dbeef8830450602c8ebe6c34c220ae1a60000082828e9508c93b, 0x3fa06c3785204804f9a9474a8054129192a829c9dea2d460c469efc03e0e1f328feb50948907d168c4dc3067df220d260442e258c153e039044c7d4f9c6a444188000020c48c8d3df807c1428f0fbbe4a38153fa06c37883, 0x9e39a2a3f11a6000058314020a00b02428e9500a82527286e2584f0244a27b15f4b234c748faeb45c41b0360007f40d86f0269301282902a3a4a6f5a1f4000aa0a7a0034c000160480541282b22312c5a00000202c14016, 0xa409009f3528e9500a8252720d8a30d3214a3c0f75a0fbbf37d6f9070f988c8f42251083f84f08a93343e3f2762040803600000d1c91900004f9a94755e42a0c6fae6c4280000102c09009f3504a5ccb88e52a419cab95f, 0xfaa3c0fefc0628040b02428e9503f95427712aef87f00002c0082802a0d8220e00faa3c0fefc04404f9ac190628045a0160480950d8e91764a00d04f1ae2e477c54b7777db88fd0fe000058010500c5008b402c7f40d86f, 0xdfe42894022df8af82204f176184869016e32a47eddf0fe000058010628041401602605412a9f4362d01b0441c01f54782203efd37fefc57c1fc538e51023a45ddb7250405b884f9523f6ef83600002c0082802a0d8220e0, 0x2263585c0fd100338808003fa06c3781604804f9a81504a2d37e01f7cca3fad1120fa19f7d09d0211d9260d300000751ea23fa06c37816048fe6ef88389488c5a0000160041b02802c04c12a9f43629c4092f1d2abc0fbf4, 0x43634c80efcede078110b781c4285d9281fa1100d37119c35c5c8efb760680000b4360a018a010fe34c95ed906c058fe81b0de14812013e6a055a614704a07c1c3e699ca3fad11284a1f584867df5be44195a0200a890a4c, 0x464e42c8a2062000058010507f40d86f02c09009f3528e9501282902a5cd0d8314021fc0d1542763ba25476168fc5266fc1cc07df32590afd683395a8c6571ec090db20680000b0fe0d818a010507f40d86f027cd40a825, 0x2c090733f10467f40d86f027cd4a3a5404a86f516a30d285c418050fa88c68a8f01008b9b01f1d61137e0e90c44a23b0983ce0c62749315c18442dbf1e21a8280d0b840f48813606c0000581a0501f54781fdf818811732, 0xec1de240b112000001b261a6000008400507f40b01b0de14812815071095368900fbbe8a3a54698a7d0d84f0fe1dc2fe7e56699488ae5244289818bb0000f30f8a20000f02f85f00001801cb50fe0000080b03403014173, 0x27cd4a3928cd8470243fd3f64f4900672b458eac98808835c5d8000160a00b1fd0361bc2902502a0e2129470fbbe44182a1e9d69c3044027cd5f321b257b64a901a046a7c9c8d60a08348f92c67a241368bbd6c34f1a845, 0x460a00a82553e4e4228760bf54c888fe00002c0d0230180a07f2662324c47700005004c1b15228e9509d8163fa06c37852e6a054128bb1d22dc7d01e0fbbf37d0382310945d80001686c1b12b0340301417302c09073023, 0x4cc1d9b6d53c765780c80000202d0d82802c09009f3502a0977e3e622419cad09d0fbbe47a1473fbd69c30440361bc41efa1760d895ed9034030b98e67e208c9c8ee08a1d87f55323e445918ef92badaff2cd1dc0000581a, 0x16e7742c75a0fbbf1c36fadf2f98220f422419cad0901dc13c0c85f22251aa981900002c1402509e86c0b024027cd40abe622419cad1473fbd69c30441760d895ed903408c0625453e4e5cf91f52e2e077cafbfc0643ba65, 0x34030b9816048399f89fd0361bc29025272064940fdcd813d59b71238121cfbfd10fc84d505b9729fc1107fcfd78c5d819000039400bb00002d0d836257b64141474a84ec0d0233fa06c3781604804f9a81504aa7d260e9, 0x2579b08e0487fa5f29a9882b40d80000b03408c0602802c09009f3528e950b9a1b1cc0d89d9522560647d1281fb9b159b71238122ebbfd2f87ec339202b458eac98808835c0c8000800050d836257b64140132a451d2a13b, 0x14e0681180c02c09009f3528e9500a836d45a8c87ef91a21f511831e6ca3c0402287e1100ff32df8fe6ef86292652c42dbf0d4994575171a00f4ac136220836e303100002c0d0230326c50d9282082045382802c09009f35, 0x450fc0fbf4dffbf15f5df06d2e8a5885b6e1a9b8922115a57473336d77249d27f5748d3610360000a14fef90faa3dfa013e6a3479b0440440c50d928034030a3a540b29945746106c000058970020a012a1b25013c0c881, 0x436064820811ca0681182802c09009f3528e9500a9280620d8958fdcd8acdb891c090435fe91119c3de8120d27053ac85592f80c4000970021001882804a86c9404f032204728a728e9500982902c0554fea321fbe43ea8f, 0x70cf9b7d6f9106110890f40d24af6c8364924b0b70901fd8d4159110be0640000b4360647288103408c060283fa06c37813062932fe0a71d2a3c3e8830d24af6cf3502a0947d1dddf8f98820160485cc8fc212dc0d80000b, 0x12e51cfe815eb4e182201b0dea3c3e883df209409f3503c058121735e606134ed85a04af5186921e3980d00001686c1429f04a054a39fd02606d2a7350de0680602303229c728812080c5260e91f47742c5fc51fd6b7e07d, 0xeb4e18221632407ed2a0692765c54fefa0be0687a4ce6984af6d33d0621381b0801a633b31eb961225aff24c0b00000f813e6a05412be6224058120b8284620960fa06c0014f9330ee508188001622b457eb90500000c801, 0x6985cc730677e2274b1c4e2407ec140580fe35333b3d19c454360809ae2f02c0000421b0360000783343f8000020640584002c7f40d86f0a40940a83884a07d4787ddf251c4182a04804f9abe622419c4e9731ccfc627028, 0xfbbe4878811e851cfe815eb4e1822013e6a095f311202c090364d3a261d8b390dd0c34c428001023a06710d0d80000082553e07d4787ddf417ca3815df27f40d86f1060abad38608804f9abe62240582903884b33812254, 0x4983e8bb118258fc49c495b2764069b090ed54c0280012e0040fa8f0fbbe487ea31ca29c0d0852560d81b00003e068a381551e1f77c9fd0361bc4182a02c1481283884a0912a0d4db02f042be015b44c4280012e0040fa8f, 0x51e1f441efa02c14812815071094121474a8f8056ab39ed97c8c0fa10a0004b80101607d4787ddf216087ea31ca29c12a9fdf417c0d1fd0361bc028f428e057ad38608804f9abe62240582903884a0781212b209b68c433d, 0x84b338a3a54698160538e521e0d8028d4db0cf4428930eef815993c11434c028000052d84500003202c0fa8f0fbbe47a013e6a05412be62247f40dcce0ded30a3a9f10a1dc4004e1a794d84d59bfc930428003fa06c3781f, 0x28e951f00ad9f3139f885800025ca381503ea3c3eef93fa06c3788305404f9a8257cc4480b0520710966725469829c7290f1f594c990d31782009e3e006c0004b81f04aa7d4787ddf417c0d1fd0361bc41ef902c1480a838, 0x4e068000010b00581201f027cd40a8257cc4483389d2e251d4787ddf27f40d86f1060a82903884b3392a34c1015ec673f189c2140003c40e2000000102c0900f813e6a05412be622419c4e9fd0361bd4787d1061481c425, 0x159924698360001000c8010167f40d86f03ea3c3e88300a3180b05204a0541c42522c0314fefa0be06b7c8f428fd69c3044027cd5f31120489506a6d867a0d8339710b11883b0852cc59c7968378ee8b406a31a64ef1fca9, 0xce2741b3e005113a7cbf106c0000c80113a5c412a9f03ea3c3eefa0bfbe47a1473fa057ad38608806c37883027cd5f311299c9503f8318c4cf42707606c59ebdbf10d32a49d83600007d4782502a0e00b1fd0361bc29173, 0xa00fc41448206208c1f818bfc068001fd0361bc0fa8f0fa20c09f3502a095f311202c1481c42500a0308b0c60340d8538e52083e899005000004a381503ea3c3eef93fa06c3788305404f9a8257cc4480b05207109412254, 0x81b25cf83609c0d8000190c7a022c84e0000840183c3f20d8000218220c4000010160640f813e6a05412be600a47ca3a8f0fbbe4fe81b0de20c150f4df44480b052071097ad4ce0485cc6b0b82083bcae06722c4604e8e6, 0x4815d2b12a2b82e40d00012e0640b1fd0361bc29013e6a51c0a82503e0e1f328feb50948907d70dbe42200523e0686a2ff1b67ec18887241c2e85721e1a0d887ba20b1b608b0ba2b8014000160485cc338e62c616000019, 0xd447ec5baff12c17c31800002a7c0b0153fa06c37825027cd77e01edfe51fb7c3f044951f88eb1d24a159b712392eb3614b4ee8b2dbdbb0a017c0065ecd645c1b00002a7f40d86f04a04f9a81e21411052abe81ddbc11016, 0x1085c1225473e0681b0623c837892c4b2ec2b9f88eb9752085e8632f60b4318000160644b801081bf3b782228e95075a9f02c054fe81b0de09409f3503dbfdf890a088fe44195373e0d8310243c912c574ba42ed944a120, 0x27cd40f10a0880581244b15cfe441f3253fbfe0714783085d2a1767e23ae410e9974420b382daf172cc189412da881680003202c008153fa06c37825027cd402efc03c428223f9107dbc117322a6a7c0b6ff81c51e1fc18, 0x2a7f40d86f04a04f9a805df80788504414aaf8a3f6f87e088043f910685c0b0244a80a4311e41bc4962595515c0b52b0760ff77c428000057583f800df9dbc1100c4ad2a44c87600002c20001df9dbc110153fa06c37825, 0x202f7e76f04451d2a0160485d875bf102a7f40d86f04a04f9a81e214110560ae0c32a4169e705a000058160482527744b36279c56000002058121731cd151f8894000058121fd01815d2b0c18c51085709000002c00863, 0x1700000c801df9a8aefa412196024996715e000058190020177e76f04404f9a9478300940a9fd0361bc0f40e14aaf8850447f220ca9885cbd9ac4806302c0912a29f2ec3ac74e7207a4d85320e05a08f08241193a8856800, 0xcd604f9a947edf060dd0222208392667204a0540f40e14aaf8850441200db9900802c090b9dc6c2079c5792b1939bc7317c102533038b81742bc000211742e8002f573eff7749fbe3d311d56cf174000108b817000394109, 0x27cd4a381504aa7c02efc7f3dbc0f0a542e20c040228310fe0710a57c54c2206310b97b3589015a9333903d26c2990711030c2bd008239dc46c575bb4ee3533786c2f819ccd89d00a00005819df87f40d86f7f220ca9e5e, 0x4804c1bf320fa0f6143ed81c42b7e0440fdaec318982519506f0d42a479042c5c15c3a05ed9006e000b3d78306214000370fbcc81e9fd0361bc0b02428e95009a4c1d25d875863000aca0f83d000064059fd0361bc0b024, 0xdf9be470083070f983e0f408844898ebad0e114a963f210206bd8587e2480fd88540208e2503700025c1281505613cfe81b0de04f9a947bfa93094078aac353339b707b57442800042c441e80004a0541584f3fa06c37816, 0x1740001e34b170000008e75820bf6586a586f2f2f8af0000042003704a05415b4c3fa06f3f37e1ce2884289015a0002000b414827648900000f0ec0850000040582502a0ac278163fa06c3785204804f9a837045dbc3eaaf, 0x8002c0c9fd04a0142783715a1f37e01a15e0540d86f027cd40f10a08803015816048d302b8ba14459c5c0d706110c0d000080064059fd04a0142783715a1f37e01a15e0540d86f027cd40f02b698240428122ce3c85c32b, 0x2342f00001900251d2a01569997f5b0b8745a885d00000c008ff8b80000652414ecbdadb6c2ff4e60ac00013e6a51d2a556a6c3a40d01a0004ec539545667800d0003fa06c37813e6a0541280515a1f37e01e03503802800, 0xede0881ba563fa0802b80c0fc13c0d86f027cd40f10a0880277d7322960140b02428e95009167a14ad8790878b3a035681a4020ac5d0bc182bfdcaa72a048b0185d415c068000bc5fe4ac820b41820005e3cb0d42f000002, 0x15c0ac0004003202c0282002ad30fe81b05639d60ecbd92708b713c06e838158000788841b800080054a59fd04a13c1b81a05639d608afd97b25618db2500680004002ad30fe81b10a2884802b0001000581904a0541c6fc, 0x15e0022146215c2880004003202fb78220c605c353f90407f4128230c597b390d01264d90714ec21b60b708500002c0c815013be812838df8068a99fd0361bc09f3503c4282276f04452c100160480302ba5605659e21462, 0x3fa59c12815071bf3b782205618c04efa03454c0d86f027cd40f10a08852c0b02428e950b98a215e2505d0e614e1b254896bbe2bc000017e23ae548ba00002c4a4ee14e206df894000058121474a82b932c4b2507909ee6f, 0x4859c579e78962b85e99b9041b2ef89615e000200190160940a838df9dbc1102b0c605c35009df4068a99fd0361bc09f3503c428227321b8fe40b02415e08c3165ece40986851b1269b09b5c641c2bc0000b03210000820, 0x10bdbc110633fa06c37813e6a0788504414a52c0b0243cf184570c13362745e82d0940b4000190d8350a710484c304000190160042000504a0541c6fc013be80d153056217b78220c67f40d86f027cd40f10a08852c10016, 0x1252f7e6faede0781110ae641100d15305618c0b86a10a0b4250ae9dd12cf265ece4098684551260680000b00a058121474a85cc4a0ba1cc12860a0109400053881b7e128000190162bc0282502a0e37e009df4068a982b, 0x4aa7c0d43f84bdbc3eaafdf9beb7c8e01064483e0f408862cb694f2660dc183e02ce0ac0602307f7f80d0003fa06c3781604804e3144222c46060d790ce9304e99b0560000c840016014fe81b0de05812013e6a05412838, 0x3fa06c3785228e9500aa9f87f0943eaaf18bbeb7c8e01064487a0443165b4a793306e0c1f002d05659879082094214f90050000f1ea0850000f26284a00002c0602307f7f81680003202c0282002c7f40d86f0a451d2a015, 0x2a0141c0090564ecfe81b0de04f9aefc03c428220a557ca7c0b6ffede088120290fe958bb0ac7e22ba5d0300019781b67273e4af6c20c24e1a816800003beb7e6a2d4777d11c930560000080b0321000d0adcfc01410016, 0xea206800001026548a3a542760140b1fd0361bc2929f51e020116ffdf416467de3d77ae5b88090000040c80b3fa06c3781504a06b3f0ad00a0e004efcdf4fe7b795342e0ac5b82d0c43781800500002c009474a806856825, 0xde14812f6fdf80e212aafdf23d010112eb406b7d67e222090a3a54027aef5ce8656643c5e82b4980fe3111623066c18000080058fe81b0de14812815071094a3a5427604c14a9f0201fc070bb0940ac0000e0b803800006, 0x2a1f47004428c058fe81b0de14812f6fdf80e21282055e4480d11153e08c075360942ec1b80002a014888bd02c7f40d86f0a40941c42504804c15a4c07f1888b1183360ac0000b00225c028150121f47004428c058fe81b, 0x800641800502a0243e8e00885180b1fd0361bc29025edfbf01c42555fbe47a020225d684181adf404ca967e222091a602b1038fc1bc628844588c0bb1d0304252b61a848a37b035be0609e01a0000f2e884a00002c20005, 0x8002c00e7e00a0800b1fd0361bc2902428e05412809ede1f557efcdf2380419120703d02202a84a5180d1ec0503509144201808c1f80e2ecfc4158678b05688ecd30120000a8052220581208120953e6995a05600005801, 0x3402751ea27459f80283751e0200fefadf833c3165e01000000897013a8f510050400581201304a0a42c80e3d808a1601ad73dbc3eaaf32651b7c9127ea43c588588840300d00000d03c0d00000603807000ef47bc07000, 0x20b09907110ba80240000112e014100163fa06c37852027cd4a381504a027516a30340201428f03dd68893860fbbf0226f907051887c258c41608b0080000040401a0120540291102ca7c0feffdf977e5d0990500000c801, 0x2ec06845273050068000022900a00001973e054fe81b0de09409f35df80788504402c090b985f5fe7ec9024120b0840d000002064058050104677d07d19e054888220b23c54790a08807f7e73202c093516a3bbe2d1d1076, 0x233be83e8cf02a444110591e2a3c85044040058121fd0122dc4b14517a068cd8574ac2880480008001404808233be83e8b712c51409952045cca1405951e07c67815222080fe81b0de0581208121a1b1b8c42cbf9982b8de, 0x1061f07a131d741141fdfd0120000581900225c0a8052220800b024027cd4a3a543fa5cd4f808233be83e8cf51e08a0c01f7e81677e3f901203011862cbd94f0608f74459c536a23524ee9c0be1023980400001610002808, 0x8a0ac000010120940404f02a014889fd0361bc09f35d0f9503e6fc03d77c748990340001280809e0300482203418f2a00900002012a8f16e07f7e0621300680000b0460301280809e054029113fa06c37f6f0faabf7e6f9, 0x2c7f40d86f0a404f9a9474a8d300f83899c1f14791284b9f9bf07daadbe441b0905420016b3b054000a3a540344ec0482501013c0a805222080fe81b0de04f9ab4c4982e05b81eeb44483eefcdf5be43e0101e9ae84090d, 0x9e0ac940d4055bf3b781500a4443f0f128a2f4048160480880982928e95052abe034fe50b9fd0361bc4c0de0fe958cd86ccbe5d864f3503c4282234ca264f06b81a0000040c80b00a0940404f0564a06a14503405488820, 0x3fa04c0b01b052950378520400148880809e0240d05901c7b01142c56c353b787d55e114946fcdf4449260380f9a1c9d9520218fc408050000940404f0564a32f82adf81f84c01a02542843aff1149cc1401a00002c12808, 0x2c06b7a01b03c080114330360000484104400004a7a04000004f2e03c00000e87036000028470340000a93702c000028130080540000501e04c0000511004000005012134070000102440480000a0b8040000020940a947, 0x15611000028124104000280160140500a00004e1403f000024028c4070000028282d00dc0001387e0c00000900a0905b02e00005402f750560000af74054000143ef05200002860050000123f404a000029b40480002a810, 0x6259784085c2c2180318670d80000ca410ce000058151b218c000050be2383000000a0ec2f8000324142e00012e01409c300b00000cba20a400000ea309e00000ea209a000028f8094000029a808e0001242d08a00002828, 0x2c21db5d87c20ea183980000a0a005a740f80001f17f0ec000040510a20004b83e00a3303980000a0f81f00000a0203286500025c3986f0000ac148300141102382e07fd100d04adf207c150387e41040684d09e14911858, 0xcd60db2f07973e1ecb0d0a56c1f35d07d10e1f80c07f7faa6a58a593ce2004108000002d33082000014710800000653607f0000640c018000064c707e00017c028860fa000200f20f80039885408a12b7c9e40ca1cc28908, 0x5fe2180000391c23c000051d82380001923c2200005f0803fc4300000a17c2010010a0000c88f1060000ca481040000df440520dc0701ae6207f7e02e07e150228590d85492a02b060028220471da105fc84a0540e012a3d, 0x16a28800060e621f44c2ff1de2640005f1482600000b1ae2500000800a32c4980000a25c810920000546c091000068256f91041ecb0d0a0f9ae8438865821f84707b0000140581520c2380073110a2184408ea181a89588f, 0x8811c2082547a039c388a14d431fe894534db258dc51480d453000e620383009417226452b8714cff54d36c963714520351520001403506a00398a97152288520a6001cc5cfaff52e2a4510ef1482940002459029000009, 0x25c2b00073173ebfd4b8a61443bc520ab71c28800021a2a2ac0000377c2980001b05c0ffa201a095be44173103fbf02a0450b2038532ff14a4ae860a500006c0fefc1060b81ff4403412b7c882e62150228590560a41800a, 0xd7794c49052126480f39fbcc62a43f8a5af632686094144e1c5609c7faa68244b1b8bb501a83d63acc0520adc7ccfc738ae10c1ec00040d922b800013c182b40073114c27055b8e138000048241382700000313827000005, 0x53412258dc5da80d58eb301498f824b3f1d42b82480000324c430000277044000050c14c8385300006c1280ee8806b9881fdf80b81f85408a1643606f0520dca902b06002822047095be420bf947a0a80688010420c3d891, 0xb8c2940000b0260981300001c06fa201ae6207f7e02e07e150228590540951e8294a80dc18041070fc81580a08811c3606f0e61ec256f94003b44009289c2182995212397b318821062a62907f128288820a570e22856667, 0xa18250820d45352c6e283563a2bc588b40081f85727067f8f80200000a010020000161000080f0080ec800ff82c3b05006a2e00bc0200002a48c5a00007c6a458800048a6c5780004c296860a915a0000581941c2a400013, 0xa184106a0940302184e3fd008a6a58dc51480d40200016406fa201ae6207f7e02e07e1502280e0529501b830082164360250de0a91e8387e40ac0504408e1cc3da000a6124b08990fe060256f91da20049152af632627082, 0x100248430492c35ec4c8c90fe2b44150c008e1c510040000380df44035cc40fefc05c0fc2a0450b20a812a3d0529501b8300820e1f902b0141102386c0de1cc3d84adf280076880125138298492c2264a957b1921fc56882, 0x5c06b7e23d4a80c01b83807fcc4050417e41502204508e1643606f0e61ec020a33cf12c020000360a52a74406e0c02080e035cc40fefc05c0fc2a0450b21b01286f0548f41c3f2056028220470e61ed000532a43b4256f9, 0xe023d4518450a6000028130c8128000050ac124000050740e800028e5e0ec0000507c27c1a80000a06c0d80000d0140d800e621540f8290560bb7e03007e0282a04408a11d2b1e71473d80780001c06fa201f04a0a41502b, 0xf0000021281a87b32a00e035d100f01b06bbd37d6f90400e8254338b9c04110560c80b4360730c01ec000195e61cc0001925a1b000001cfc190000053441580000f035d100f01b06a9537a6fadf20ec1003a0920fc2545c, 0xa61ec2af4403e0941482edf81bd2a03006e0fc05041df41f43106521041cf20510ec0100005503e0a81c3f2ca9d10148372a40c02082e07e0343c65fccd9e4b091773e1f464d7b0c62003e80012e014142051000004b878, 0x814d2a029076e142a81006a1277a6fadf20801d03f0950cf808221ea190228590f61803481605a01000701de81342786921620034800003480400000d81cc300600003182b4f60f6000049030a600007004ca84a06a1ec, 0x1280002001702e0000cbc7100000020220341540f82a070fc8068294a814f98efc05c0fc2a045687ae8b3d0a10e16407036cbd9bdcf864db42b28607b29c190000051aa1ec000029d619000009044088000034c60880000e, 0x6fcd4c80ed0b21041280eca84a32f817ccc1bf37aff0d42005e09413827e791701202810e94aaac1440385b11ac665edcc1448003a80700004eea8a20001013e0a00001000289f13e0001e1eb13e000029261380000cb89, 0x70fc8068294a814f98efc05c0fc2a045687ae8b387c0b20ac1800a0880df9a99001c16c2889f2e016c0001983616c000040440682a81f0540e1f900d05295029f31df80b81f85408ad0f5d167a1421c3e2b60560c005044, 0x2624048000003a8ee093b120000040df11e0000aa0811a0000202203415414830015be84173103fbf01703f0a8115a1d0a10e95029eba0f81641584406fcd4c802a01c2204e50c0d44ac47aff0ea000020220341540f82a, 0x55a0380380000379c070000080880d05503fbf04182906002b7d08204a1bc03a3d0540e1f900d4a814f9882e07e15022b43d7459c3e0590561101bf353201040705b3ce8743a89f2e023447d061022405887b8c62e403800, 0x48803b4686f0b614c3285900e0000c90c0b2000014a70a600000e9401c0003200700e0000384d09e148038000080880d0550520dca973103fbf01703f0a8115a187c4a814c158300141139a9901da0a81c08000fb336537f, 0xdf41c43a830106000140051421d4000152861c40000900a2303200000a6902d80000a1c41180001608c110000747937d007000010038040000880d7310aa07c1282905dbf01803f0141537d0456861f0038580c47904a84f, 0x1a07c128290540ac1701adf81bd2a03006e0e01ff310c402820f357e41537d044320114f20650a24202c8570ec2308386714627e7bd79140188000051e02800000554e27c000152c0230000220c5bf00881f0460d42d864, 0x1b6139e6ccbe2b4a00b200025dd80ad0000903b877000014041f315800005b951480000282836a288000017e2284000190cc198000080164903b00000a0201c8390000140a85d0ba0000a8130ca1940000237619400744, 0x249100900000a1d03a0000081882d8550340792a035df4174320710ec19850810de8fe77e0390400ff7c84ae023d4228220680ec1d075144194520ac1721b03b8b22503bc2102c1682d4230a40000070b0b5000090870b4, 0xb8000098dc0a60003e24412a14f4684e000010310550200d42d865035bd37d6f903cfe4100c60741742b254df80fc250640760e7808711ea0883b0450cc290880590ee66c2e44329c304090b21b62b8270120001cc30074, 0x21a2d80003e30c2dc000050bc178000050dc1b8000132f62d80000b3722a0000052b6290000094f0254000138541d80000501231c388000261883100000c008ac86200001029835e7a0941486f06024c2085c0b8000028a8, 0x80482705cdf5be4310750e21581807607e0a5c28340702542d8a4e03bd0288641503185086b16c66c538b821a2ec5b812000004048bb176000018bb1760029c55f5402ec000132a22e0000040e20fc5b0bd0dc1785bd10, 0x842a02e80000a8085400003309853800016090098e412c002880420391703b145038000020a721a2ecc18b70edae44a8000802583b0000c418625c5c0580b00000b0c21840000b3f8188000137da1700003e12e6c827000, 0xdf41d45202007e07a19a54068fe77e05ce020b04a99b17a0702f06f0923d4229280f0350c189614e1742caff0422280e0007c5c9845000043c9c108001a8154080350ca06b7a6fadf39b05901e18c1742b05a4a81903a08a, 0xe20c090120000100905809c154080350b61944781ade9beb7c8a103cfe4100c60ea2902b254df80fe1985c0c80d38082c12a66c5e81c0842785a8760240000208300e0482c035df21942a81a021bd02d84e11e28463056, 0xaa0680f2540243e40e051024000058270380001409a024000020070241342785809c154080350b606b7a6fadf2079fc82018cb443a8564a9bf02e7012164d08408d03808b2a02c04201c000050860840003e00a2fc0e000, 0x2c650210001342784e0240437a3f9df81540d0200b9c040f2540580700e00000e0102784d0a59781aef90bc1b8086f47f3bf02a81a0401738090b5a20e41f8f508a2137d075ca91d8109542116fc0e00006bbe852064, 0x2c39c80e021000024120b30380002781203e09414efc0380c04980a125be80900012e1c80e00000e13c2685206ce7f2f0550200d42706e035bd37cbf9040b442f6fc07e1701cf011ea42c228840259c80e05a0421d013012, 0x24088108550200d42706e035bd0516fadf2079fc8200ea1792a6fc07f0cc2e0270760cb80869db02dc2310b0871103b86602400004ab4086000058680640000283204e0000380406ce7f2f74404a0a41701a47a9501b83f, 0xb600009e100b00000384f09a1480913dcde0eb7d03501a07fb40387e415c2184e3ce0bba20320fe19c5288c0a0158000130660cc00024820138000051161180003ee6c10c000050504a41900000e0102784d0a40d9cfe5e]
private def sub_c_0_12 : List Nat := [0x420349e857cde1582c0a90a016c460ba4b6051bf5bf0ba18a860330000145805d00001c0204f09a1480913dcde0eb7d05308cfe41903501a07fb40387e415c2b0580a19781703fe88068b084309c79c238990c3812dfa5b, 0x240001f1490b60000a8580b00000355b0b0000040560ac000030560ac001cf4750ac0001f1ab0a0000038040240eb7d035e880682784d0a40d9cf85308c0cc14a54cbc0b81f96103810c2704706479c133f903fda01c3f2, 0x2b412c0004000a12c230000263d81e80002bcc01980000e0102684f0a59ac1b65e755ba409032075bebb405306a10c4903808dd100681f0520b81084e7e41b40d25407e79cb083311e1402b0580f20f45d4620c616cb3886, 0x80fc9d83812194c0596109a1744c87f0cf70abd86201600000de309a0000581961c02c0001200e0101700d0d61901183b4a8275bf05d2ce118258521002432980ed1a204b8089a6c1a83109ca0c12c0000705c09b3787b, 0xc80c81d023df5da00883b06a10c1c6fc4a9d100682b05c0cc2384e2760fcf383d9534283e08743a12c05852cd60db2f026cde13c280797fa584ad05609a14c2b85d1802385787f022000029d70a60004bbaf09e00009007, 0x780740e8000e00765b81d000048020250660b81f961053d101b95201a2643f8672dc140298530000f855053000090280500000f16d8500000f87084b000014218430008d821843001ddc9f843000048038042e227435893, 0x16136eb9670ba118b817a04c02c00001b460980000702401014a54277d101b95205c0fc1c0250660ac068521259ac1b65e04d9bdd504f7fa5849584809b7eb7605d0a659d6e01d0783680e80002b7841e00000a0740e800, 0x82150466fa0881143389208e27c48653146584538b91402d0088000031a00e80002401c0201111e0c81d04327c4f77d768e880340f8250520ac1703308e1381c037df89502583f3ce5489d85707a1f10e81d12194c84161, 0x2c24caa6539581b82f0a34ad3d8300a70580db390bd73e168130260000f82f8dd04c00004f4b03a0001c0110aa0d4256f90e20440000700802c498592105500888fe880340f8250520ac17033df80752a03007fcc42b80a, 0xa1e80880002401c058930b2047b473de020a83a81d1480400b0307d3bd01c8260a40db2f67205ae7c3705e256168160740d40bc1900b0000148a032000100028c205e0000082f058000090070081c41f8f508a0437a3f9, 0x6a05b7e01ade9be41005ce0208f2986e0bc1801682c01c1a81780b0000480380b0de12408835df21540d01e021bd0100230c9cd61881ddf8173808f508bbe81d06614214885e5e91a1b82f1101092d01180004830c0e800, 0x3a0000900700802c901fb0aa0401a816035bd37d6f903cfe41003a1489537e03f0b81901a039e02038360730e999b29e630847504f06017a3a049898142d770001100001c09672cde4ac0700000e0480586f0220742a810, 0x1a2081cb8773e2b0040a63ce15c5583d22e1f28b87e1f6214040000100e80400000d1cc1d00007c6341c80000a5101900002401014a54277d101b9520540e0128330560982e84d04c000028e304c00000ded04600014597, 0xcd60db2f66f7fa3bcc50480f60c82dc0001e30254cb10f20200003e3740c80001200801c08825067cc414a542760a81c02b05c0fc0fefc0a802fa20372a408c131203f62643f8b40301341800a08811f7d03203a105fc86f, 0x700741703f0de0cc0680b2407ec041611a42472f65308c5a8b808511e2707e0b128334c4400800001c0900402209814830015be92a13b0540e01582e07e07f7e054017d101b95204609419f310de480fd8990301fc5a008, 0x64000090070080441302b0520c00504408fbe92a13b0540e01703f03fbf02a00be880dca902304a074378332407ecb08d212397b298461245c04988f3ce2c6a087b1720600001200e010088260560a41800a08811c1282a, 0xdf42080e80801a134b38260821bc901fb0a223c469e72b40169b2ff0281880e50c00a0000295d00a000090040220941503803a02006829e880dca92542760ac0c04d2ce0981800a08811c1703f03fbf02a00b0461403d8b9, 0x4c0941503803a02006829e880dca92542760ac0c04d2ce11819f3100a5c0160940d402402800012090b7809000048020110560a41800a08811d2a13b0540e01703f03fbf02a00be880dca902304a0cf988180640e45a0b9, 0xa0000381200802c901fb023d100681f04a0a41502b05c0cc1befc0de9501c03fe625482a13b03a08c13008030134b38460640173792b31470f6d0b415c7140a6cabc4004260010000065f0010000655301400004802011, 0xdf5be41d8347f208039875093bf01f85c04e323808d40041b03a653cccd74210980c03a00100002a008010000050080100000201c0965e0421b82a81006a0580d6f4df203b3902d0bc0c49582ce121ab6502f01000000822, 0x3c0000d00147a06c0000b04a0680001801c0dc0c800017d100c00002c0fc0b0000160b80b0000160980a0000200489d8110000392a01000002c1480e0000082a80b0000480200100a01c0401ae880780d83502c9537a0a2, 0x340000480812802400017008078080240040640480900000b9882400005c3501700008c0d81702e0000f0040400441082209a08c00019024548110000420e0108000160a8108000160ac1000002c064010070365844de66, 0x260a00180300001801a460060000702408a0380000c02c15007000019bf00600001607c0600001402c2380a000028070200880280000c0140280000e06003000001018004000230360483b01d00002c0680d0000840d01d, 0x28a2383ed7b0fe3245a66c70e471cf80100000c0288d00c0000481a0460340e8180020140501400e038110110080900f0080040580580c0365c02316728a2380787d0ff75c5a17c70e00dcfaff00c00c00128cd847003000, 0x1a00140000500f94c02800006004040b100a0000201400202c0500e0a01ec5c8010000440201400a00c0080a01d4fc030a30060000a8f300c0000d02301a0740c00100a0280a007044018070120080900f01b0100080b167, 0x14020010045000080000406f2f80200000c0095a0020000201215a014000020379b00200000a0400c80403c0080e0020000140b823]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10 ++ sub_c_0_11 ++ sub_c_0_12
private def subTree_s : CTree := (.leaf 11 11 2047 63 4274 99 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 480904 846624 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 480904 846624 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 480904 846624 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
