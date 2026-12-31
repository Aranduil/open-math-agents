import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, true), (43, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0xf0630006e24b0007904b0005d04b, 0x1001b18b000650630006306300047063, 0x1402728b1401728b0c01728b1c01718b, 0x1800f38b1000f38b1c03528b1403528b, 0x55671000496710004947101400f48b, 0x558710004d871000498710005d6710, 0x55a7100049a710005d871000598710, 0x55c710004dc7100049c710005da710, 0x4a07100049e710005dc7100059c710, 0x526710005a4710005e071000560710, 0x5aa710005e8710005e671000566710, 0x496810005d48100055481000494810, 0x4d881000498810005d681000556810, 0x49a810005d88100059881000558810, 0x4dc8100049c8100059a8100055a810, 0x55e810005dc8100059c8100055c810, 0x5a4810005e081000560810004a0810, 0x568810005e68100056681000526810, 0x494910005aa810005e8810005a8810, 0x418910005d69100059691000496910, 0x5da9100049a910005d891000498910, 0x5dc9100059c9100049c9100041c910, 0x566910005a4910005e09100059e910, 0x5aa910005e8910005a8910005e6910, 0x49ea10005d6a1000556a1000496a10, 0x4a0b10005e6a10005a4a10005dea10, 0x5aab10005e6b10005a4b10005a0b10, 0x560c100059ac100055ac100049ac10, 0x55ed10005aac10005e6c10005a4c10, 0x49ee10005aad10005e6d10005a4d10, 0x560e10005dee100059ee100055ee10, 0x5aae10005e6e10005a4e10005a0e10, 0x5a5010005aaf10005e6f10005a4f10, 0x5ab410005e931000569310005ab010, 0x456618005946180049461800454618, 0x598618004986180045861800516618, 0x49c6180045c6180059a6180045a618, 0x5a0618004606180059e6180045e618, 0x56661800526618005a4618005e2618, 0x5aa618005e8618005a861800568618, 0x458818005968180045681800454818, 0x45c818004da8180045a818004d8818, 0x560818004608180059c818004dc818, 0x56681800526818005a4818005e2818, 0x4d4918005aa818005a881800568818, 0x4d6918004969180045691800594918, 0x4d8918004989180045891800596918, 0x4da9180045a918005d891800598918, 0x4dc9180049c9180045c9180059a918, 0x4de9180045e918005dc9180059c918, 0x5a4918005e2918004609180059e918, 0x5a891800568918005e691800566918, 0x4d6a1800456a18005aa918005e8918, 0x5dea18004dea18005d6a1800596a18, 0x5a8a18005e6a1800566a18005a4a18, 0x4e0b1800460b18005aaa18005e8a18, 0x526b18005a4b18005e2b1800560b18, 0x5aab18005a8b18005e6b1800566b18, 0x460c180059ac18004dac180045ac18, 0x566c18005a4c18005e2c18005a0c18, 0x4ded18005aac18005a8c18005e6c18, 0x566d1800526d18005a4d18005e2d18, 0x5aad18005e8d18005a8d18005e6d18, 0x5e2e1800460e180059ee180045ee18, 0x5a8e18005e6e1800566e18005a4e18, 0x5a4f18005e2f18005aae18005e8e18, 0x5e3018005aaf18005e6f1800566f18, 0x569318005ab01800567018005a5018, 0x51452000494520005ab418005e9318, 0x516520004965200045652000554520, 0x45a520005185200049852000458520, 0x51c5200049c5200045c5200049a520, 0x5e2520004a0520004605200045e520, 0x5685200056652000526520005a4520, 0x45672000494720005aa520005a8520, 0x4d8720004987200045872000596720, 0x45c7200049a7200045a72000558720, 0x5e27200059c720004dc7200049c720, 0x568720005e672000566720005a4720, 0x4d4920005aa720005e8720005a8720, 0x49692000456920005d492000594920, 0x4989200045892000596920004d6920, 0x45a920005d892000598920004d8920, 0x4dc9200049c9200045c9200059a920, 0x4de9200045e920005dc9200059c920, 0x526920005a4920005e292000460920, 0x5a892000568920005e692000566920, 0x596a2000496a20005aa920005e8920, 0x526a20005a4a20005dea200049ea20, 0x5e8a20005a8a20005e6a2000566a20, 0x5a4b20005e2b2000460b20005aaa20, 0x5aab20005e8b20005e6b2000526b20, 0x51ac20004dac200049ac200045ac20, 0x5a0c2000520c2000460c200055ac20, 0x566c2000526c20005a4c20005e2c20, 0x45ed20005aac20005a8c20005e6c20, 0x526d20005a4d20005e2d200049ed20, 0x5aad20005a8d20005e6d2000566d20, 0x5e2e2000460e200059ee200045ee20, 0x5e6e2000566e2000526e20005a4e20, 0x5e2f20005aae20005e8e20005a8e20, 0x5e3020005aaf20005e6f20005a4f20, 0x569320005ab020005a9020005a5020, 0x454628002d4628005ab420005e9320, 0x496628004566280055462800494628, 0x45a628004986280045862800556628, 0x49e6280045e6280049c6280045c628, 0x526628005a4628005e262800460628, 0x5aa628005a86280056862800566628, 0x456828005148280049482800454828, 0x45c8280045a8280045882800496828, 0x5e2828004608280045e8280051c828, 0x5688280056682800526828005a4828, 0x496a2800456a28005aa828005a8828, 0x460c280045ac280049ea28004d6a28, 0x520e2800460e2800566d2800568c28, 0x494730005ab4280056932800568e28, 0x458730005167300049673000456730, 0x45c7300049a7300045a73000498730, 0x5e2730004607300045e7300049c730, 0x5e67300056673000526730005a4730, 0x5aa730005e8730005a873000568730, 0x49ea3000596a3000496a3000456a30, 0x5a8a30005a4a30005e2a30005dea30, 0x5a4b30005e2b30005e0b30005aaa30, 0x51ac300049ac300045ac30005a8b30, 0x568c30005a4c30005e2c3000460c30, 0x45ee30005e8d30005a4d30005e2d30, 0x5e2e3000460e300051ee300049ee30, 0x5e8e30005a8e3000568e30005a4e30, 0x5a5030005e3030005a4f30005e2f30, 0x456a38005ab430005e933000569330, 0x5dea38005d6a3800596a3800496a38, 0x5e6a3800566a38005a4a38005e2a38, 0x5e2b38005aaa38005e8a38005a8a38, 0x5e6b3800566b3800526b38005a4b38, 0x49ac380045ac38005aab38005a8b38, 0x460c380059ac380055ac38004dac38, 0x526c38005a4c38005e2c3800560c38, 0x5aac38005a8c38005e6c3800566c38, 0x5ded380055ed38004ded380049ed38, 0x566d3800526d38005a4d38005e2d38, 0x45ee38005aad38005a8d38005e6d38, 0x526e38005a4e38005e2e3800460e38, 0x5e8e38005a8e38005e6e3800566e38, 0x566f38005a4f38005e2f38005aae38, 0x5a5038005e3038005aaf38005e6f38, 0x569338005ab038005e703800567038, 0x496a4000456a40005ab438005e9338, 0x49ea40005d6a4000596a4000556a40, 0x566a40005a4a40005e2a400051ea40, 0x5aaa40005e8a40005a8a40005e6a40, 0x5a4b40005e2b40005a0b4000460b40, 0x5a8b4000568b40005e6b4000526b40, 0x49ac400045ac40005aab40005e8b40, 0x5e2c4000460c400055ac40004dac40, 0x5e6c4000566c4000526c40005a4c40, 0x45ed40005aac40005a8c4000568c40, 0x5a4d40005e2d400055ed400049ed40, 0x568d40005e6d4000566d4000526d40, 0x49ee400045ee40005aad40005a8d40, 0x566e40005a4e40005e2e4000460e40, 0x5aae40005e8e40005a8e4000568e40, 0x5aaf40005e6f40005a4f40005e2f40, 0x569340005ab040005a5040005e3040, 0x4d6a4800496a48005ab440005e9340, 0x5e2a480059ea48005d6a4800596a48, 0x5a0b48005a8a48005e6a48005a4a48, 0x45ac48005e6b48005a4b48005e2b48, 0x460c480059ac48004dac480049ac48, 0x5e8c48005e6c48005a4c48005e2c48, 0x5ded480055ed480049ed48005aac48, 0x4dee48005e6d48005a4d48005e2d48, 0x5a0e48004e0e4800460e480059ee48, 0x5e8e48005e6e48005a4e48005e2e48, 0x5aaf48005e6f48005a4f48005e2f48, 0x5e934800569348005a5048005e3048, 0x526b50005a4b50005e2b50005ab448, 0x5a8b5000568b50005e6b5000566b50, 0x5a4f50005e2f50005aab50005e8b50, 0x5a8f50005e6f5000566f5000526f50, 0x5e935000569350005aaf50005e8f50, 0x527058005a5058005e3058005ab450, 0x5a905800569058005e705800567058, 0x5e935800569358005ab058005e9058, 0x526d60005a4d60005e2d60005ab458, 0x5a8d6000568d60005e6d6000566d60, 0x5a5060005e3060005aad60005e8d60, 0x569060005e70600056706000527060, 0x569360005ab060005e9060005a9060, 0x5a4f68005e2f68005ab460005e9360, 0x568f68005e6f6800566f6800526f68, 0x569368005aaf68005e8f68005a8f68, 0x5a4f70005e2f70005ab468005e9368, 0x568f70005e6f7000566f7000526f70, 0x5e3070005aaf70005e8f70005a8f70, 0x5e70700056707000527070005a5070, 0x5ab070005e9070005a907000569070, 0x569378005ab470005e937000569370, 0x5e938000569380005ab478005e9378, 0xa9062010a10620109906201005ab480, 0xa146201099462010b9062010b106201, 0x99882010b9462010b1462010a946201, 0xbd4a2010b1882010a9882010a188201, 0xb4e22010bd8c2010bd4c2010bd8a201, 0xbc883010ac883010a48830109c88301, 0xa1ca301099ca3010bd883010bd48301, 0xb4ca3010bc8a30109c8a3010b9ca301, 0xa48e30109c8e3010bd8a3010bd4a301, 0x9a0c4010920c4010bd643010b4ce301, 0xba0c4010b20c4010aa0c4010a20c401, 0xbc8c4010ac8c4010a48c40109c8c401, 0x9c904010bd8c4010bd4c4010b4cc401, 0xb4d04010bc904010ac904010a490401, 0x924e5010bd644010bd904010bd50401, 0xb24e5010aa4e5010a24e50109a4e501, 0xb4ce5010a48e50109c8e5010ba4e501, 0xa49250109c925010bd8e5010bd4e501, 0xbd925010bd525010b4d25010bc92501, 0xa25060109a50601092506010bd64501, 0x9c906010ba506010b2506010aa50601, 0xb4d06010bc906010ac906010a490601, 0xa49260109c926010bd906010bd50601, 0xbd526010b4d26010bc926010ac92601, 0x925070108a507010bd646010bd92601, 0xb2507010aa507010a25070109a50701, 0xbc907010ac907010a49070109c90701, 0x9c527010bd907010bd507010b4d0701, 0xb4d27010ac927010a4927010a452701, 0xb4e27010aca27010a4a270109ca2701, 0xac928010a49280109c928010bd64701, 0xaca28010bd928010bd528010b4d2801, 0xaca29010a4a290109ca29010bd64801, 0x6a88311062883110bd649010b4e2901, 0x6ac8311062c83110828831107288311, 0x7b083110730831107ac8311072c8311, 0x6a8a3110628a3110834831107348311, 0xa314311073143110730a3110728a311, 0xa35431108354311073543110ab14311, 0xac143110a4143110a3943110ab54311, 0xa3963110a356311073563110a316311, 0xabd83110a3d83110a3983110a3d6311, 0x628c4110a41e3110a41a3110a39a311, 0x62cc4110828c4110728c41106a8c411, 0x7b0c4110730c41107acc411072cc411, 0xa31441107314411083cc4110734c411, 0xa3944110ab544110a3544110ab14411, 0xab984110a3984110a3964110a316411, 0xa39a4110abd84110a3d841109bd8411, 0x8354511073545110b31451109b14511, 0x9c1451109b945110b35451109b54511, 0x9b9a51109b985110b3565110b316511, 0x9b14611073146110b39a5110a39a511, 0x8354611073546110b3146110a314611, 0x9c1461109b946110b35461109b54611, 0xa31661109b1661107b1661107316611, 0xb35661109b56611073566110b316611, 0x9bd66110ab966110a39661109b96611, 0xb3d861109bd86110b39861109b98611, 0x731441909c1e6110b39a61109b9a611, 0xbb5441908354419073544190bb14419, 0x7b16419073164190bc144190bb94419, 0x9356419073564190bb1641909316419, 0x9b96419093964190bb564190ab56419, 0xbbd641909bd6419093d64190bb96419, 0xbbd841909bd84190bb9841909398419, 0x941a4190bb9a41909b9a4190939a419, 0x62ce5190728e5190628e5190bc1e419, 0x734e5190730e519072ce51906ace519, 0xbc145190bb945190bb545190bb14519, 0x9b965190bb56519073565190bb16519, 0x9b9a5190bbd85190bb985190bbd6519, 0xa314719073147190bc1a5190bb9a519, 0xa3947190ab547190a35471907354719, 0xa316719073167190a4147190ab94719, 0xab567190a356719073567190ab16719, 0xa3987190a3d67190ab967190a396719, 0xa39a7190abd87190a3d87190ab98719, 0xa41e7190ac1a7190a41a7190ab9a719, 0x82906210729062106a9062106290621, 0x7310621072d062106ad0621062d0621, 0x7314621083506210735062107b10621, 0x8354621073546210bb146210ab14621, 0xac146210bb946210ab946210ab54621, 0xbb166210ab1662107b1662107316621, 0xbb966210ab9662109b9662107356621, 0xbb986210ab9862109b986210abd6621, 0x9b9a6210bbd86210abd862109bd8621, 0x73148210ac1e6210ac1a6210bb9a621, 0xa354821073548210ab148210a314821, 0xa4148210ab948210a3948210ab54821, 0xa31682107b16821073168210ac14821, 0xab568210a356821073568210ab16821, 0xa3988210bbd68210ab968210a396821, 0xb3d88210abd88210a3d88210ab98821, 0xac1a8210a41a8210ab9a8210a39a821, 0x9c9e8210bc1e8210bd9c8210bc1a821, 0x7ad2729062d27290729272906292729, 0xbb147290b3147290735272907312729, 0xbb567290bb167290b3167290b354729, 0xb3d87290bb987290b3987290b396729, 0x8354929073549290ab149290bbd8729, 0xac149290ab949290ab549290a354929, 0xb3989290ab989290abd69290ab96929, 0x62d2831062928310b39a92909bd8929, 0x731283107ad2831072d283106ad2831, 0x83d2831083528310735283107b12831, 0x9b548310bb1483109b1483107314831, 0x9b168310731683109c1483109b94831, 0x9b968310bb5683109b568310bb16831, 0xbbd88310bb9883109b9883109bd6831, 0x73149310bc1a83109c1a83109b9a831, 0x8354931073549310ab1493109b14931, 0xac149310ab949310ab549310a354931, 0x73569310ab1693107b1693107316931, 0xab9693109b969310ab5693109b56931, 0xac969310abd69310a3d693109bd6931, 0xb3989310ab989310a39893109b98931, 0xac989310abd89310a3d893109bd8931, 0xb4da9310b39a9310ab9a93109b9a931, 0x6a92839062928390ac1e9310a41e931, 0x6ad2839062d28390829283907292839, 0x7b128390731283907ad2839072d2839, 0x7314839083d28390835283907352839, 0x8354839073548390bb148390b314839, 0xbc148390bb948390bb548390b354839, 0xb3168390931683907b1683907316839, 0xbbd68390b3968390bb5683907356839, 0x9bd8839093d88390bb9883909398839, 0xa39a83909b9a8390939a8390bbd8839, 0xbc1e8390bc1a8390bb9a8390b39a839, 0x73549390ab149390a31493907314939, 0xab949390a3949390ab549390a354939, 0xa31693907b16939073169390a414939, 0xa3d69390a3969390a35693907356939, 0xabd89390a3d89390ab989390a398939, 0x73149410941e9390a41a9390a39a939, 0xab549410a3549410ab149410a314941, 0xa31694107b16941073169410a394941, 0xa3989410abd69410ab9694107356941, 0xabd89410a3d894109bd89410ab98941, 0x4a1020003a1020ab9a94109b9a941, 0x6a102000621020005a10200052102, 0x639020005b902000539020004b902, 0x3a1820006e1020006d90200064902, 0x621820005a182000521820004a182, 0x531820004b1820003b1820006a182, 0x4b9820006b182000631820005b182, 0x64982000639820005b98200053982, 0x53a020004ba020006e1820006d982, 0x6e2020006da0200063a020005ba02, 0x63b020005bb0200053b020004bb02, 0x64b820006e3020006db0200064b02, 0x5a10a0005210a0004a10a0004210a, 0x4a90a0004290a0006a10a0006210a, 0x6a90a0006290a0005a90a0005290a, 0x6390a0005b90a0005390a0004b90a, 0x6c10a0005c10a0005410a0004c10a, 0x4218a0006e10a0006d90a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x4c18a0006398a0005398a0006a18a, 0x6498a0006c18a0005c18a0005418a, 0x53a0a0004ba0a0006e18a0006d98a, 0x5420a0004c20a00063a0a0005ba0a, 0x6da0a00064a0a0006c20a0005c20a, 0x5ba8a00053a8a0004ba8a0006e20a, 0x5c28a0005428a0004c28a00063a8a, 0x6e28a0006da8a00064a8a0006c28a, 0x64b8a0005c38a0005438a0004c38a, 0x5c212000542120004c2120006dc0a, 0x6e2120006da1200064a120006c212, 0x63a920005ba9200053a920004ba92, 0x6c2920005c292000542920004c292, 0x4c3920006e2920006da9200064a92, 0x6dc1200064b920005c39200054392, 0x6c21a0005c21a0005421a0004c21a, 0x4c31a0006e21a0006da1a00064a1a, 0x6db1a00064b1a0006c31a0005431a, 0x5c39a0005439a0004c39a0006e31a, 0x543a20004c3a20006dc1a00064b9a, 0x4bb2a0006dc2200064ba20005c3a2, 0x4c32a00063b2a0005bb2a00053b2a, 0x64b2a0006c32a0005c32a0005432a, 0x543aa0004c3aa0006e32a0006db2a, 0x4c3b20006dc2a00064baa0005c3aa, 0x6dc3200064bb20005c3b2000543b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xb4000000a40000009c00000094, 0x9b4000009a4000000c4000000bc, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xab400000a8400000a7400000a6c, 0xaec00000adc00000ac400000abc, 0xdec00000de400000cdc00000cd4, 0xe3c00000e2400000e0c00000df4, 0xe7c00000e6c00000e6400000e5c, 0xf0400000ef400000e9400000e84, 0xf6400000f4c00000f3400000f1c, 0xfbc00000fac00000f9c00000f7c, 0x10140000100400000ffc00000ff4, 0x10440000102c000010240000101c, 0x1084000010740000105c00001054, 0x10bc000010b4000010a40000108c, 0x110c00001104000010e4000010d4, 0x113c000011240000111c00001114, 0x116c000011640000115400001144, 0x11ac0000119c0000119400001184, 0x11f4000011e4000011cc000011b4, 0x122c000012240000121c00001214, 0x12640000124c0000124400001234, 0x128c0000127c000012740000126c, 0x12b4000012ac0000129c00001294, 0x12ec000012dc000012d4000012c4, 0x1354000013440000133c0000132c, 0x1384000013740000136c0000135c, 0xf5000000ee0000043d000001cd, 0x15d0000023d]
private def sub_c_0_0 : List Nat := [0xd0a6b8e034c38000306e8700182f0634cc1a0034338315b83000609d07a0742e86c1d8a1c1e24c4f899c1800c15a1704e0dc1200305685c1383304800d0d8284ce0b00182742e0bc1400343681c1382b04800d0da0704e09, 0xd0983856b3d3c04e19c346d1416cabb2565e28069380d1400305681c1383856b4667a4e19c33f3c1a25b61af24ae099d0a0d1400305685702780d7361d12003056861322b5b98ad000e0ce0688001a07429243807000060a, 0x68c3499d34224ba3800609c15a29b4e0e15acf4f037ed12db0d7e8d001a0704e0ac1c2b59e9e027183f0868ac23a2f096896d98534609a35ece9b692a368d4b45000705858da36dd180034205b2ae33192e8b001a0704e0a, 0x6744e8893396a200342e86c14264d736b68233f488003686bc9292a69fa400036b68233f4680067f88745000c13a070560e15b83f0833d2707834537e6d2e9b46e8ec23a3da99252bcd099c8d26d2000d789a685a3c00338, 0xc3b87b0fe20d146bdd01c6382dd9d0000d09a0dc439f04ecd19282a08e21c4f3856b0cb4ac3a0001a1b42e83c15a0742689702dc997e17c486bb48844c318959e9c6c32e830d61bc398770f61f04ee60f237f6a2b0c9db87, 0xd0b82b40e83d0da134438315ba35b4e24c4b85f0c619c3586f0e61dc3d87f1068a35e6d1c1690740e8000684740b14683a664a16dd0000d0da1741e0ad03a11a89aed22cf595b6936985f12618c4b89b0ce27c358a30de1c, 0xc2f8630ce1ac378730ee1ec3f8834532bd1ae81a8925254d59b92c52b8e982db3410ecb7486916f01199732413ad440020e41ae0348800707a2056b2b73cd2823a0d6f1a40001c6382d59ab000d08d4597ac50b6e99a8800, 0xc3d87db0b56702db1a8ba03a6dad61b7f3c8839cc02765edc8e2b49252d5800383d102b595b61678ca015ba0000e0f42683d102b595ac574c16d9a32f10e57191b511a0d09ab000d0b82b40e86707a234268315ada712625, 0x682b0d62e9266821d9695b253a4d61800707a23418ad656d859a325054281c2b4a65c11b49800d09a3413b75d21a480036071071748000d0809c22388d1a00342e0a707a0741e86d11a11b4e24c4b85f0c619c3586f0e61d, 0xd09a0c56b2b6c2d5961b6c684b14683a66d6e802d8cc3a4cd1a302a10e281aeb3b646dc4ac15c1662c1ac158001a1705681d0da11c1e88d06d5856b69c498970be18c3386b0de1cc3b87b0fe20d14cada89af74074cd9b6b, 0xc15a0741e86d08e0f440ad684db0ac369c498970be18c3386b0de1cc3b87b0fe20d14b0c69346d1f888666236f8df907a0e69ededa6959586001c1e8815ad09b61586c2e99b58cc68c281c0371388e19b81e7586001c1e88, 0x6680a82e35d6ac00342e0ad03a19c1e88d09a0db60ad684349a30cc682749619586d389312e17c318670d61bc398770f61f6c2d3dc339b4a22b9cc35d69609caf33465c171a8800388d28af12865ed2c59049646d3c00685, 0xd062b5a136c2b0cadb0ac36a2e99b585b1987499a32f68c0a8ab912676cd99c13e33ae18e239e6e2a544e348586001c1e885862b5a136c2b0349a09d26a26c9b83566485789432f696cb424b51000e0f4468315acadb0860, 0xd0b829c1e81d0da23426832b0da712625c2f8630ce1ac378730ee1ec3e2b595b616d8d0961b5e74094415912730d18138cc668e99a895e27ac919685c3cee15b984758600197b513ccdf1a880064acbc4d351000e0f44684, 0x70adcc23b80001a1705383d03a2341e86d08da712625c2f8630ce1ac378730ee1ec3ed84ac35e4a2e60138ad6560add03566e0cb49f13d64a4485933973edb14ab7e000670cf3586d8003443696c2945cc1e73cce05ab000, 0xd07a1b42369c498970be18c3386b0de1cc3b87b0fb614a2e601395815ad19c03256a2331a8800d0b82b40e86d09a0dc1e8815ad05b4e24c4b85f0c619c3586f0e61dc3d87db0a5173009d9a32b056b0c9513d648cb42e1e7, 0x38c2b59582b740dc1968b15284f99cb6c70000342e0a707a0744686d09a0db4e24c4b85f0c619c3586f0e61dc3d87db09586bc945cc0276682b59582b740d44893252bc4f59689d694cb82305c70ad4400685c14e0f40e88, 0x13a17197356001a1705383d03a1b42683d10b0cac369c498970be18c3386b0de1cc3b87b0f8ad656d85af25173009d293346fcd45b5b8738ce03489e73ccde1b98476a2001c1e88586561af3696c2945cc2526fcd45c3b6b, 0x56e6013b346acdc1969c52524f997b256b428023b856d81719705c001a1705383d03a2343684d06da712625c2f8630ce1ac378730ee1ec3ed8528b9804ecd056b2b056b0da89d3682dacd99e76accbdb99292bc11d91b85, 0x6e6d589f000094179c3356000e0f443515865602e38638a2b4e9b416d6cadb082a10ee15968cd252cedac12627c00342e0ad03a19c1e88d09a0c56ac36a274da0b6b2b0da712625c2f8630ce1ac378730ee1ec3ecadb0a51, 0xc3f8834532b6c209c2db986f80a8f21af658d2c9d9252bcd6dbf000d0b82b40e86d10e0f41e846a2b0cac05c70c71456b69c498970be18c3386b0de1cc3b87b0fe20d14cadb093e66809dc43980b6df0d7b4b6f04a4f232d, 0x68227458b4a6fc001c1e88d06d45619580b8e18e28ad3a6d05b5b2b27ca55cf8d26fccd192887252cb49f000d0b82b40e83d0ce0f446846a2b0cac05c70c7149f29573edcce9b6b15ada712625c2f8630ce1ac378730ee1e, 0x65785f12618c4b8670d61bc398770f61fc41a28ac2c36a274db585c70c7149f1b36e4d2c929292bcd6dbf32310ee019a37304e839cc32c2761700002b094e19c0000707a21a8ac32b0171c31c527c6cdb91d36d6d2caf0ad, 0x4f9913612b4e95b58000b8568ad000d0816db0800d098c9a8800d07a1b40e25c558af18e24c538c316e2fc5cb0c006860b832cac000d06cd09f000d0e2b49d800d02170ab0ad001a1b42b83c15a0744683d082b5b4b61, 0x170ae95d00017068e29001a21b3366000e0f08625000e0f04e0f74c00341e247400034362573e00056b736fce05cf000d0d8b1c0800d078adbf000d024e1b980027d82f06158698b0da8b6b6c2339d2b6b000170670ce, 0x690dbcf002b2b2e599e027388e61af93a1320034460ad0ccad990996640031632e6941231600041e83715049c56de14a62c001a102e681092dc9bc05e0b6a55d1b592ad8ac0068366821d99e2a001a1b05688666cac4cb33, 0x9382f16e2e056e59c8e8d15a579ad62f001828f062e001a219ee2d0001702f899001a0c2e681d08a585884866417c4384a668265a637a2ace8d6185bc66e20139e6c68d1024000d07a1b4460ad0821d9a294c582650733d, 0x4f8c8006840898c40062d6560ac4cb86c600031604841e837150496e4d2dbc05e6c25794a29508ae8dc3b7a6585609d13fc5ae63170480018b02462f09000317b2bc17831bce2f001a2195b2b000dc44c8870944f9bcba1, 0xc61a4f4a048001a509f08710cccb4a0002b0b0da8e0cc16d3044361664e94438ce2b4c8b4a0000918c30660b698561cfba06e6b0da8a0f41b8a9bd631742d8459b8c6ff8cb488ce2b4e19a2b22051a4c0005c589a4400684, 0x166d14670b070ba58006886dba4c0060bc18d31c36292bad2591848c5800024693c5acaf186950562671635e36471317848001a21a0e9500012305e0c2b1a51a639f41ee831537a6e622318b29742e30e36326cda4c00048, 0x698e79b5b8f6ccdddbcba1c62707499d33698a999b2f651a5c95629222e95af1574a18459bb45224ddc0060bc18d31cf36671edad4b1c6c59a4d281c16ee6bf4b32908c12dc2b33d2eddc0005c0bba5c0060bc18d31cf38f, 0x3a4d01a0000c5ad99ccb434a4445a2699001a1319e330018b5b360c70ad774c25271cd94e1e980018b34b1c2d30001af33cc53a580060bc18d31cf37771ed99c736538cd98006886cad940015873ee81d3625586d4705e0c, 0x182f0634c73ce65c736638cde8f09b4705a6c00158586d4719b9f741835cf3666c38c9d2b99c6833929699d2cd11a069ad3200089346c1783314911698e19af373164de9c789e3d1a51bcb2d38867594b22053a68001d3, 0xd48000d79256a7a8c00611671a880062d6560ab508006a38cf50000c16dadb360d73da634ee97d3da7c006936cacc0163316666bcf4382d3c003443306600034cb6bd23a5f4e331d3a00344331662001b369b3a6949af69c, 0x67ae1528b6f2acc98f034c08ecd307e10704d430b1e341a175a309c644c9cd8b5fd1ce7422375092cb4933286bc33f09000c258502e8000ba0a823b8508e00316b9ed4a74f53000d11a93528006dad0492ea3674d4dc10a0, 0x6acc8ccf15c6a4e18f1b876be71005800c15a0f43609d03838e0369196cf528912678559931e069811d9a3536b0281a9371016671afb23388179c300b001a11a33426c044813b44c2800305681d07a1b04e84c1c701b48cb, 0xd4e0019ea51d4e3408935e672d04af19e388cb5b8a0dd4e0019e32333cd499c9e31a4e1daf9c4d4e00305681d07a1b04e84c25838e0369196cf5c2a516de559931e069811d9a33868da8da161422416f47344678e682200b, 0x67a6b8006846c0da8139d26c6da80060ad03a0f43609d09838e0369196cf5c2a516de559931e069811d9a60fc2184805e11d1fa8da9b42d4ee75b004404ee294b38b0584fcf1b2e0160019ea51698c99ab6a770c57068323, 0x368e1d96b53c246799ce12001a0d9a20d138c8993e126bce189304965b8480005f19ecb59e126c2400340e0ad0d827071c06d232d9fb6d67a780ab3826a44a8d733a1346b800684d03a1b0568565e16f44956196d4cf01ae, 0xc15838e0369196cf4f0156c1f841c2b6f4a202db6b3fc2384b45b673a46c5b433c6a43419d34225402c0060ad03a0f43609d09838e000b6dada465b3d70a945b795664c781a6047668e742239a6d474ce335e0be6b8f1a0d, 0x646571a9e89672d0494612000281a93713382c191689000d314ab86010d9da0925d46ce9a9b82141848001d36783419d125254d6db3800c15a1962b6d67ed9ce99c3678dc4681b1674dec9515c672cb404008001a0743609, 0xd44cf4f0112672d189505d6a7a304d6a8001a0f05686d038274260e380da4ab0cb67a7819334c08f83f086a2016a55c305fc24cd1a16146c017413b8a088dc84d6166dada9b5000d07a11a629570ccd02dac5c24d086833c, 0x197a899e9e06d417db6b4124ba8d9d3537042802f800c15a1b40e096d5838e03692ac32d9e9e064cd3023e0fc21a8805a9570c17f091d3679aa19d12a6a4ce4da1106fec9cd885f00182b43681c1383b07e10380da4ab0cb, 0x386ca08933924ec899609b362cb5b83712b6db40060ad03a1b04e0e380da465b3d0be945ae95664c0acf034c016a5707e10d45a90e9b28d50ce8953526726d0d889d6fecb5b815c6d400305686d038270760fc20701b4956, 0x2544e9a0b5f19e6c0003826a1a90929b46a632c001af68e4959d0b213cdd42f800c15a0743609c1c701b48cb2acc999e9e069811c05a950be94415b5d6d4d09b6b41224ca191926644cb05809c360d49b8b702b602c001d2, 0xbfa40578000b817c2f800d0da1741e0ad03a119e35e588345d280b2ace5b0be2464da3413e18c4ce51c4619c4f86b1461b3818719ee1d05587b1068a0bedfcf20cb360d4f51b226b6d505799e6aa17c000cb35fa8da9b5b, 0x8eda40005c08e11c00158d3ee7d61ba06a38ccf01c0588e95aa000d178456200074d894f0000d2255b05b6b6cd8374ee9773da78e000074d89716ea173c9471713ed44e19af361d4c2bc68e32c6855800688c2834400360, 0xc17831a615dc58dc09e9e665f840003313a6d9598029c1e00304e0ec1c001cca50d34d130700073d837048006a8caf16b9f586da9d0351c67a5cf0634c6a4fb08ac4c6da35d10006d2e95b500073ce7dd13a06c38b89f34c, 0x74ad85d132565f83b1362700056161b5173ee834fe33380e95b0e0d73cd99b5e0cc29a58142503cce3996e24c4c00306b6633b8409ea9452cd631200027da7f06b9ec1e21db360cc16785c120f3d0cb5c7365c207130a000, 0xd5200344342d1600316b9e6564f997ea108ed331739872a4fc9cb5b67e00195ea1d2ed7598000d10cfd9280027cc9595330c502184300064acab14087c54cad981b4d28cc0003236504a714000276b0da8b9f741a7f501c0, 0x72b8c843e95d26cfd291e8d5444b55b23385ab1c31396b5ab5acb712b7aa8006a1657a5daeb8516670f4aead0018b5cf35b670d5ccf33a6b42bb560006578b59433c057aac0062d73cceb5493f6b7aa80015815ba2d9d125, 0xc3386b57000d0ba1b0d61a001a070ce19001829c1e1bc3600342e86c3186000683c3987000683c2f85c006a1c5ae79958476998b9cc39510e44b55b23385ab09cb5ad5ad64adb866e079f56800d438b5cf32b08ed3317398, 0x644cb04deb4001a2d9d12ad6600316b9e672d2b58eb2000cb59189dd620004384927dac000695c5ae79a662e740e7f5761dc3d87c9cb5bd584fd91b5f19fabc00684c3f87c00681c3d8780060a7078770e800c2f8730c61b, 0xc899609cd6c00069690c64335c5ba50164f1cb6b5000caf1682a08fa5dd0b5d70a04008000d0ae0c08010000caf5862d73ca5996b23165a2ce2eb2d67a5758b71d6833daf6b2000d29b8b2bc5a944f3b7908ea55c2959, 0xc5ae7995ea108e21dc2b5d6998b9c8398d54d7f56b3ad5faddc33703cee40001586578b45688705411f4bb5d698e154a1c26b2d7b5a9e76b4cb4cf6b7001a5749eb2c5ae794b19e338ce8596ab0204f991631d6bad9b8eb5, 0x69bae0003a215ad5195e2d27ccfd97ea108fa5d9839070a70dacba170facc5715e6e4cfc0032bc5ba874beaf6d402f5b80072ae63196af0018b595b4664acc1cf697670e43551d2225aaf56800c5ae7b45b3a24baa800695, 0xce9a112968400316e9573dacd9ceb8001a234568a00187d9fe20001a131033f0018b5cf32bd6fab750b3008fa5d9fba2698e4005b85134e55cc1c36b2e875c0ae272d69980006578b750847d2e21f563906bacb493a0e, 0xd5d8770f61fc64e60f232c6de67093327160d285037f6c2348ae39c6978c75d800c5ae7b5ce9127dae9d280bd5d8770f61f67f8cb453601964a4d7b53d74003440cb1960006915c6a628344b526e2db059eba001a21a16b9, 0x670d6f5ceb8656945c36b273a44191848700d39a668f3c8dc99615e274d7dce800d11a3f47800644c9c9d1c2d7a564af39d73a001afb87389af4006bb19e441afb22275af0006ab27d8b5cf32bd2226591eb9d758b9d039f, 0x166e7193000d7ed48501b23cad4f5235f27a349b06a40004a0ce13c644d7c66ebf000ce5a092868200316b9e3c1a8b1768bd67a975f00027d8b5cf6b8d16ce8e9e9324ad6f511e0d5faf1ceb9d0018b5cf33ad1674f49925, 0x15b8c99fe1ec3bab9d309dc4ba88d7000d2656195e2d15b8b805e91d2ee19b839b64cd85b06a835dacc4eb3913a0034432664c00341e8464ccf5a6380650c8da13416689475fea46a4dc0502956a64a49eb6071a16c69044, 0xd55a95929ae368cd0003a26a98b5cf35c6c6d8528b72d5f8c71709d712d314a9ae001a4cac62d35ce299a2516aae55c4b6213a70d2938b13a00349958c5a2b5c525172ae25b162e01670f48b8b6e04f0f2b52668000ac68a, 0xd820035093ec5a945cf6ab6bdafb5feb8d16440d8322d80003441b036000355b5e1a1afc003600bfaf80002b132d79a1000656cd356ea1d2ee89ca80b6680031693e669abdcb251668001ce93ed178b5cf1e0c5dafb51352, 0xd885735c68b6462c0d8322d82003446a7d88001c3b713c7b0c0036fd83b0800158c5a94456b4c52ae1b1800b72dabb0ee1e67fa2b5093ec64cb360ac5c24d6c9d19c6bec8f598d0d8200344612c24000ac0ad6c0dfc659af, 0x6e4d4c5912ad17b10001d3d162c84f34f6e4d3c00688682d040062d73c32cd79d36a7a5714129220cb59380f01e00342e0a01e03c006c12b18b5288ad698a55c3630016e5b5761dc3ccff456a127cb17096c3670d4347b53, 0x58ae945680bc2f8630ce1ac378730ee1ec3ecff456b313cdc9bf8ae41cd55bb353d464e5b0376000d29b8e9569fad1af69158ae945680bc2ee5b0c619c3586f0e61dc3ccff456c441cdfc4f68b6744a9a780068da55c168f, 0x1a57169d33a4dd9b23864a38640062d73da55a09c465ad3cd9376000d1b4ae2d73ccac243236e2d29a7b7670c79dbc84727dacf0c09e69e001a992ac2f8600015e6e4d805763227ee2f0b800090c8da7b4a6e2d1b4ae91, 0x6bcd87488cf2b9873589e46e2dbce1808d79aa9ad808001a2004008001a849f62d4a2cadb500b72d8cb5761dc3ccff456c0d84e79a6361d82d59cd63101fa2f0d323c36d05b609c6a58700032264e49b0d8002243430ce1a, 0xc4bb14003a6d8a00067ea2d8800195ead661a5dd1334017ab4003a073fabb0ee1ec41a2995808d53a5d9a390d88cd0000cfd67b10000cf6b6cd00039ec5a33c00334c5ae799d68bd70cac9f39dc65aada111064ed152885f, 0x6f04e85032ed96000f1e946658b71804a73c791a66ca0002cf6513ec62125d0e30c18124000b305221d95b32c18281d0b33c63b280039e731a43173611a4d336429571bb2400296c62e7364000d8c94763800c5bb18006c5, 0x6b4790cf6cb6b2a502f00022412591a5005217b16b2b0540a80060bc18d31bd15d140e19973796d8a502f0004a01242f04900017814887656ccb05e0c140de82f00027c2236532c274cb8506cb6e4179c3294c561780032c, 0x1a4cc991e2bd58a57658006c383715b3a1a444b643236d98ac0015e33cc8f588b16e38ac00112d56caf16888c61ac35eec90bccc80025005444b5db86092c8c2f295d96db0f1b2e0bc0012802a225aedc362d73c12591b4c, 0x6d402f19396d9800316a5173a4f9cf32bd44781cb632d962670d112d77b2c0062d73da55a09d3646d830d61a0004fb16a5173da88f0396c64d6dceb2b70c2bf65b41c33ac9c034c6b4790af32cd7a4eb65800c5ae79ad912, 0xc6783305a52c59b3dbd1e86f2e08589e16898d3678004a58b367a96d9e0012960bc18d31bcba13d18c597b2ac55ac4ae9296bdb3c006096cbb38006add884fb66800d5a023626c5d5fb1f65eccd8800195e2d6bdaff48ebe, 0x52d841aaed200182f68ed1001b1b176d1000219c0b346fc4ef6800010dab4040860004ef4fe27586d47501c074ad84ab886da18a443000d9a4ed61b5173ee834fea0380e95b0ba26cccab4e6ced9e4fd9bed000056161b51, 0x9c55522ba07b64002f95f576f6c000aafb4ef9578dacc6aae6d7000b9b6a6d5afdb58002e65df5bf6a800ad35bd8baf6ab3b5000665ac9b4c00557ca755c00158586d45cfba0d3f8cce03a56c2cbcabe0bc18de9b33a1, 0xafdb84006d6abb5797cee0000daf6e0f50ecec76f8006215f990604c0ea496124ca0db7800687319b740068131863000686200400006861ea3d400687305b700068130460800569adec5f6d800dad57b6c2f9bb576f6ceda, 0xd2c941c762469c0a0d900064ba4d9411166acf893eb166ed38006e273ee80f0613c2b85992e0b705837499b23a4d399f19d250d359b89c36400346b61dc600056958671b880005c0a8150006e0ab84018d565dbf5bd88317, 0x1a08d09a100159ecfac9dc8003051dc3b800342e0a3526a40060a3b476800687c2bb8c0019233b0ab0a800d0e57709800d0e675a7000c12e39a3800dc4e7dd01e0c2785561b5168f85b71b2527d82f0660dd3ee09cf1b2, 0x73ce39cc8b371ede8f08a0705394005666356776e900ad9b6c7aedcc184edcfba0da3a7dd1086c1d899bd6276cc4e4d962c164a599b3476f2d3b09ee333c78e98b373b48ee401a93b9b918aa06b053946d42f34268b499a2, 0xcaf16b6a017ba0000cf6a7b9c003a073e4ef56b3427db3357ec7dcc00342b833766ec0056cacd8309db9f741b474fba210d83b1337a6cd8cb156272724f52932368f39488e29164cdd9ad472caa0ac156762bb940034c, 0x674e7c9289ddd2000896abc5a947526a40004489f62d657aedcf02b647ba5b81e7dd4e61d3625d45a9b52360016d85d1ea4001a23526a40004f4f3353dd400316b9e225aec9f6c94a58c9cbba6c5d895a66a252ac99c2ee9, 0x6564f993e1b3a4c8c24b806bed306962ed20e5b196ee000d1b74eea225a9355b44dd78cb766ed0004435deab73ba91c36906c234b646ec000e770d912647bac0032bc5a265c06ea0018c716b9e698e85abe2e52c2cdd068b, 0x73ba9069386089af42d80027c449a584408800355e2d73daedc36c9d20127773611a4c8f6402733c791bc295160d6422000d1009c13800d08d31c32950b6e4813ea70882cdce027000e35bc6a7d4e0008936bd76e1b16b9e, 0xd7c001d1354657a874beaf017bcc006e8d23b459813e744e8da36aaddad8778b88de4003526f0de2000890a0704268f0b44de0001a3325c5ae799c6aa225aaf526ed688dcb1905bddfaa80039ddd6349996ef0004435deab, 0x727ad1a9343d52cef5a00027c4a84f15e6e4d80590aec644fdc5384c68e5d28e33712b0ce180b6765644db2c67600316b9e6d84f59cb3a225bd000631de6e8856b54c5bba7766eadd7aac8933ad52d144ea51d64d7b5f15c, 0x178bb48ef1d16e775485fd4a2775a6f40018b5cf34c52acac23a5170bad1c6b9874d89751326165acda2b39221ad00062d73cd314aa5170acac2393e0958c929395712e9b18e25d44c9b7a32d3ccdc9a9b786c28344db5c, 0x698e009f3a252bad1af39dd4d869bc378001a40693613a4711b237170ee70f18a0c62de1bc0007442b5aa631de9ae04d6f5683aac4f0b26eadd4006b2c60d259189edea00318ef37442b5aa62dd7d8cb0fb84c3cd870eeae, 0xd48281c10ccc5ce21cb632198000660d26fa330006f37442b5aa62dd17aa749e21d666d1a962ed5dabf0ea51c3cd8d9fb78000d5195ba2c3f87b0eeae017a4716b9ec5cd31c06936c6e19ceb786edbc1b18006a8caf16b9e, 0xd67af066000de6e8856b546eade04d0ccd2ace5b1e32de8e2355b6113c341be0cc001a55959d36c1869b0848132df37a0006a98b5d161fc3d877571e0c5c175ce6164a2d8db1800705859b1127362cb1ce000de6d531689a, 0xd718602e89a3cae0b0b1b16c8d8b191b1001a23461e50004fb57ee8d22e19b8252278795bab4fd484f000363d70dd40062d73cceb45b2b730d17171106998a1c0363000e8856b54c5bbcc666116b678357a51d96d7b666b8, 0x6c2d3f4aeb8673868956cc6c8945bc0006e44435deab736e77520d2089af5a7800de6c9dd10ad6a98b776695d70ce70d6abd982c92893c6c8718f28002786c49e00027dabf7462d73ce9b12ea2c5ce1cacb22658335a3695, 0xd2387805e1dd5d844006f37442b5aa62dd7da575c3393a5b3093eab4a2c89960b26f026c683706f8001c43601647189e378001bcd93b546578b5bc630685bab58690742d84e234fd2ad3c006f364ee8856b54c5a795b934b, 0x224281c43236a434b44b6c6d800316b9ec5cd337513e6f8d1b55112140c8da919e6f800316b9ec5cd33751e0d444fb190cc69edf1c4611c31a554ab6d6f8003446a7c30001b9361c65bcdd13540b7bbf55912d53885b433f, 0xd120009f62d73ccada3695672331a599e25457b44eabd98d086825165ae35b21e76dbad1c6800c5ae799ce9527d868e9088c60d935eeca274cb344800d8ce031080019ed31be00027d8cb16b9ec5cd337537c6a6331a36ed, 0x716c8f5a82c24ccbb5b68c000e8f16b9e724d7128ea4d52e57513a6c4ae540013e6e4e20666f168cdb00033027d8c995ed1dd1bc9b637cd23a3718e2171a44b520d2d56e1b5ea95089a245068c66000067b52d1800067e2b, 0x13602800681d0a028050006a8e8856e2dc3f87b0eeaec5cd337500bd23bcf18ea7d2bae0e96cc4a3ad1c4b6d6da001aa3a215b8b70fe1ec3babb1734cdd5bcf466ab35c44b54ea70018c5c236173a74b536a4166449b038a, 0xc3d877571e00178bb516916d8d85c939564cd1b4ab39199aa35a353014db5b60006b8579b68006c2341c32516c98c89fb936b800379ba215ad5316e1fc3d8775700bc5da45b6b726c2e49cab5c64da559c80ad68c8996370, 0xdcdb474f886c1d899bd6d2586d47501c074baf1b31393655c6b356cdb7b707ac88377b6aae100634ec6200543786a65cc5f3432e4006857066f0de000da389f56ee727da9c666edd78000046f2660db353800c3e4fb16b9e, 0x6a3a7dd139f74021b076a0380e97136d2c19b45bd571db55718d6d7dbdb748056cdb63d76e632c54ccf13edf763b86cede10a86889ea52dcacb591b47d9c78888e29164dbea39c3376a0a5cc40dc8744d1000276e899f60c, 0x1706e15c35c770c0068258f2e40060c276e7dd06d1d3ee884360ec4cdeb696276cc4e561b51d40701d29d146c9f282440000535594293a20002b01e0774141d800d080ec1d800d080780f000d081582b000accd989dac3, 0x2c003420510a2002c2dc3d3e4edd139f74021b07626da589db3139365b47061bb4d9b7ceca25dc307c96ee586289400681d0a45b72800c18288460e29abb84006861c438800686c1423046000d0ce0c510a2001826896df, 0xd40701d2e276cc5ac96ee528d71653ace34dbc4a3000abd57d7c2fabb7bc400685c14698d3000d0e5acb5800d025acb58003ec7deecdd8bb8be0fb800c147d8fb0000b81602c0000a205819d034d80034203306600342016, 0xc4e4e4d916b2c16423ac5e0f77fcf640c8bc003411ec3d8003412d0bfe000fbdbd60f1d4005ffc018058e1f70012e6e193b74589db369f73ee804360e2726c8ec9f7a5a770a341b8ea230a300097370c9dac36a2e7dd069f, 0x73ee834fea0380e94430d5172233004e9c02000ee09388b80000686c1424c49800d0b828d41a80012e6e1edd2018309db9f741b474fba210d83b1337a8bd06c5188c8c5178004b9b86d9b4f93b744e7dd0086c1d8cb13333, 0x74ad9b136d2c19b45bd03b9736176ca6cc4e4e4806dd8538c99985828d178b01da28c0025cdc36cda7c9dba273ee804360ec6589999858dba403139398bc6a300c1f874580de4872c00021d41bdcb0e8004b9b864ed61b51, 0x6a38cce03a5588d8706b9e6ccdad97029732d974d9e12c0ca997912272cde2f000c184edcfba0da3a7dd1086c1d899bd366c658a9a3ece2c0a5b14d47874001b3328646713081600004ed61b51d3ee89cfba010d83b501c0, 0x14a005675c52d638a0d8a50018309db9f741b474fba210d83b1337ac4ed989cac36a3a80e03a5a088936fc3a4a5a689fa38c58cd99bc5e52cd38691e3a90cd5a40da14a9ca220a500182f06379705a50ac39f740e9b12ac3, 0xbc32e6e1946b211d583b0bbff808d10002d638a0d946001b5f0613b73ee8368e9f74421b076266f5b4b13b66272b0da8ea0380e96b8d66ad9b6b6dd5cdb83d4806dd6346881dc298815a2d05e197370ec2ed9b94894a32a5, 0x74ad9aadd83db37717be0852493112c3a0018268c2250015736e900c184edcfba0da3a7dd1086c1d899bd6d2586d47501c074ad9ae1946b8b662c8475db2c1d8155bb137fd672e5c0558ac6b0b5f172912000dba402b45a0, 0x3a285b015b95a628a894d53b096c0060a3b0760006824b68580068242c7440069f276e89cfba010d83b136d26cd8c999e27272b0da8ea0380e942a1d17620ec2a000c184edcfba0da3a7dd1086c1d899bd6d2586d47501c0, 0xde8000fbd90bfe7450b602b72b4f00d1295e6ea89000d0ae0cdd1ba001a2257caf001a049660100051b0613b73ee8368e9f74421b076266f5b49b341b11828a8c26ba09188ed518000e0d35a6b0018252dd180007dec85ff, 0x344150a359060ec0a8c0540007dca359060d7fe5ce02b12c2d76565b3b57ac6d185c74600013b586d474fba273ee804360ed40701d2b66c4db4b066d16f5b66ee146a31b9700ef43b089d185049cb14135ee1a3000304d12, 0xdaf8309db9f741b474fba210d83b1337ada4b0da8ea0380e95b36daab9b7ab7edc1eac14d13064490ea5cd89db2bb2ee559635596ceee40a946183d90ba8b92ffd8dbfcc317bdfd0a8000fbdb9bff46000100dbbb707ab05, 0xdbc6880060c276e7dd06d1d3ee884360ec4cdeb692c36a3a80e03a56cc8fd5d287a0a2940060c276e7dd06d1d3ee884360ec4cdeb692c36a3a80e03a56cdb5c52854344c16b4d6fdbc150005eabda8d93e2b2a08688000a5, 0xd3ee89cfba010d83b501c074b89b6960cda2de8d16dab2015052d5cb8b6636cd63b377fd672e5c04006b158db60c2d75b1bb3bb9000800c184edcfba0da3a7dd1086c1d899bd6d2586d47501c074ad9b69d71344c16b4d6f, 0x71cd98cee1084e71088b28dec000ac6f474bbd40060bc183b883b4c2f26537a6f400182f0634c2b433a13ef4001a1883907001a18770ee001a04ca194001a04bc9790016fee030f874002b1d9b972890001f76cc4ed61b51, 0x38ac9195106d6244a2c19d1f0cd42280073da6316b666d7833058ad73ee8182b1b050941c73996cba6f7b32a646cb48911113c78a13b2f6f4dbcc300c52ca313f33793a64c06000d02030060006d7a6d98887c1982da639e, 0xc17831b58ee20fbd1b36f574cd8712ac4d300331669608adbce2b8e6ca7100600005278d9737927e4e94b35838a001cf62dd2d8b056ac36a2e7dd03a6c4ab11b0b666d783305b1b528115c737948a0a51c1e865ede8ab93f, 0x6b230858ea98b1bb87c6f4001a18610c2001837454272b3889ade23d1c0034468e84e0002e2b3566000229fa3c93e55e8000b8af5548000b8aa504800c14824fd000c147e8228005fec15750ad73c5e4ca39f5878b5d0351]
private def sub_c_0_1 : List Nat := [0x16644850359d56dc40815b6e00400062d73cd31d0abd166e15aee95387bd40060dc5ad33173a073fabb0ee1ec3ecff452a9412bfd82aea5f7996b2251473a855e9e427da4559b2cc64d79c36906c3a3b5ea412755059cb5b, 0xd2fa469234352a441c3326a48003170453f4e81cfa0955332756000706a35468007069c138000c1acaf16aff5d4d33170453f4e81cfa09553abb0ee1ec3ecff456f47318c89f69710f3e50732dd59aa49cb5a65fbd457346, 0x4a3a855e93e19617f519afd20d6da9b5533ce500022a48d4337a000c1b8b75639f586e81a8e3374c8a923361c4ae9751524c65a35b0636c6ac97518cba4800195e9727da4716e34a4894468b5ed4d49000346c5ae79a632b, 0x6578b5b4aa9412e7b7a8474e0a349f5526c2a55cde301a1aad91ebb683bd40032bc5ada405eaec3b87b0faa9412e7823a7051a4faa963252ae631825157b84b5180074a02f5761dc3d87d9fe8a55282716b9e6c0e21ca1c1, 0x7318c04d25157ace30936e000caf16b69017abb0ee1ec3eaa504b9edec55c9cb9a73094750abdc24d304cb80dec001adb5733c9c146b55aa4a577b0006578b5b480bd5d8770f61f67fa29cf6f5675aa5ad99ed64d577a800, 0x6d202f5761dc3d87d9fe8a552825cf33ac24d2dad047d464f99c632134e61a82bd57a00316b9e6758c45732f68d09c598a06e38480032bc5ada405eaec3b87b0faa9412e7b7aef6674d2dad0474e0a349f5526c38c94ab6e, 0x57a280d80006578b5cf34c08ed4dd039fd5d8770f61f67f8cb45398d5249528b606c388f1134684e44813ebb57a00306e2d4a29c146eac65611c9f394d47549ab2bd6b6a54cf3866463435c68b2206c1911b0000db995e2d, 0xbdb9a1753055ff5c56cac8ae55600660dc5acac080474e0a349f524412aa4d8350000a353860dc5bbd1d01b073e6c00060dc5a9c146eac65611c9f6aec3b87b0fb3fc65a29cc251361a45af38670186748295c56d6da96a9, 0x8e4fa922095526c1a8000cad68db70005ccbef29e0263b7397d2f9b1d57eaead26d2002d02e35c96d18dd8ab54c3ec73506acb9b29d60b08be9645596a000332d736ac002d02e35c96d21d31bb156aaff9f75f799733da3, 0x30ccbd9a957cd6002e03075ff80b35000d059bf09000cd59ae920006d39a723643c8ae5000641ca79a5b48005c96a971da0b156d18dc3a6a163db4e656dd7b5ab6555d4c157fd71c04b6564572ab003306810c5acad3828d, 0xd33a75d2e98cd6a756262cd2c710e9e0f742e39bcb2a0fe7a34d3af6f4d1028816066858e8d03cd60034129d53a0018d3052b0dadb360d73eb0d2939e318e81a8b8e6cae99b0e9bc4acc56207610e1fcb0111c48cb5f21e6, 0xb8ae55c800c17830ac36b6cd8347710073eb0dcf179318e81a8ba6c4b9adb2e9e4a5a5c3fe2c74ba61d7a9d5880a428b29d9e0a8892964bcd11d09d102c0ce81e6b000561cfba074d89561b51c1a631cf1006ccdaf0660b, 0xd5228294000c5a7912893ec64e1a9427ad86b1746b600be74f536956abae93d00060aa553fd28d3a0034ed5252b5480030570d4a348a7faa5a7400305d22acea0e99000ae504e0cc5a9c14323e45542f37800706a1943000, 0xd0254ca9800c18caf1684727c9c14331a5fcba982a095739bf5761dc3d87f193984a28e521699aa5a75b79e44f412857d28d70ddb55b5e1a01280060c6578b42393ed5d8770f61fc64e61288af094cff4539ec56d6da92bd, 0x2a61656036f02cd7ea913a262f842c80073c78cf2352aa400316b2b6d402c9f6aec3b87b0fe327309091ca51634bf8fbb05711ba54304ad3a54db7a7a948003169e44a24fb1939ed1ad805785f4f5a99adca46aa6713d000, 0x114ecda333884fba75484416b4d045000114685d988a001a084508a001a19c18a4148003426820ccf84006823de810006823a87500060a4084c40000b27dabb0ee1ec3f8c9cc2424729455ca09634bf9752864e012b4ed0b, 0x5b26e84529f536e19af4f93846ae6088a001a17051ab356001b0e2d656da805eaec3b87b0fe32730e79a61e46f611528a099c27504552d03422800204c5ae79a662e72c751d039fd5d8770f33fd1468719398d42f84dd0a4, 0x6f622a641bc384a0dc354152925d57b596be4e82c8005c6b92dfa944cad66a599753f25e4b800d0250d4f800d26b6562a9f9c32ecd0a83000e0d419c20018b595b6a017abb0ee1ec3f8c9cc39e698791b78454a2826ff9f7, 0x698aec0028363490957aaf0009451ce9955e0002e2bb506001725ff3eec1ec82c85d556335e95c5ae7995b1a5b356971dbf5fcc15c813e6d48255c80bd5d8770f61fc64e6128a39485291b0859699ba4229313c8d699636f, 0x33cf90ba800d03a148f11e000b92ff9f760f641642eaab19af16b9e657a542ce91d2e4f957eaf74d8b95de25698b0dd1ea2c66d8752e8b6c1293526326898d02c800c18caf1684727da2db0112c64d1b1a4a4000e7b1766f, 0xc5ae7995ba6c5caef12b4c586dab510476a38cf4893ec658d1a3343220c99a21ce0018b5cf32b634c15d06af73e4f904ab908fa5c3b07f10ed31c2b5d08a4c4e19d239cd65d0eab7e3acc8f1bc225321a303315cf4dad175, 0x8ef91a8e9127cfc5b0cbb6c0e22609d3c633e755d34a838af20346224d8cba800d098ff15800d078faa0800d0ce0f1ed34001a071e4f9001a170563b98200342e0ac752ec00681c72fc4006867078e1f2000d078dda1800, 0x18b528aaf656da805b965737fcfbb07b208275093e4848e5cf31a5fcc1543270095a74a98c76de9e9b0a9b735510e754a16ca7e1204a001a185b0b6001a092a1ce001a18638c70018b5cf32b2eb8b95d9ce698d0d61b6a, 0x6d402dcb6aec3b8799fe8a4137fcfbac8d1b8c5b088a6b4dee642543849ea4be3070cd9cae68b64634045000bfe7dca9a9b947384b518b2ec7aa38a7a001a08f51ea001a04bb176001a04c598b001a04b516a000e0d42a54, 0x3eec1ec85bf874ba97f55aab19af16b2b73c164baa51d429095793e6d4ae405eae72d8770f33fd14129a61313c8cb1b788a742d5d4a1c3d538c1938b068cce71119cc46c8d96b6113cdfc250006deb92c862d73cd3022b2b, 0xad8ba5645584f400045559b8f7796467fb099f4baa7a0019046867b2ea003416791a000340059114002f7df0be2c642c8006a0b92d52e3b41996b5667ac8dbad1ded6acc432ab057295c6f5d245b2b2336d72c259c3355ff, 0x1966bf533536b6d54cf0cb000e0d3da7b00056316a9b5724c4fe9e49faac40060a3fa7f40005c562a6c001f7634c2eace025917feba285000d41725aa094b9ac83073eeb8ecd59b5f568182e6abfec22b727a636c598d59f, 0x2aa5540068410220400371694565b7000225aaf16ec8d92179b18002b0caf16a9b5722b5a62864f6e014ab76a508d51f50d562000ac62d4a202dcb6aec3b8799fe8ad424fb1929b5722b558b4c50c9eeaaa95d82d834685f, 0x140df716a51d22e19af6bd0923cf642b95f5565873073eebdd8b56cbeac43042f062371916a80419329432546b425a65e025509255fd3f12c0002e2bf57e000569586722808935b102f1c64896217408aac8332a25800681, 0xd3832c005655f42b4ac2b95378b750a5127c32f48b866bcac7171313fa791cb6ae6598cb0e8afc3cd859fe8ad1daf76413a672d6f548f3093bb9b19120881cc5036e6fa25ab73e1408ee2718b412c000ac6a127cd8456b39, 0x6218217831184a5288ccafc036e2dca4a192b000036bd2d835cf158586d45b0e0f10ee7dd03a6c4ab13160c9c53a6a9febd580324003238ac57464d3f19200340e852324640002927c0b318b8f73400306b9e6cd82f4f331, 0x1456e2dc99751d2692d800d0d8284708e000d409f6a1c1a631cf1006cd83305ae4b20b8ecd59b5f4b22acb0eb40c6d83e2cd2c711d0b8e6f2e691869a3d078d91b4465ede9b7928272a2932b2492c3cc8c512adcbdd8b5f5, 0x4fb508cb10ed430698c73c401b360cc16b92c82e3b3566d7d2c8ab2c3ad031b60e7df4e32a58090d2921e71ce6672c522c1891969e23cc235b7b2f6f4a50231394eec91aa97f4b75b97bb16beac43042f0623094474d5, 0x200d9b0660b5c964171d9ab36be96455961d6818db0719621d2db6546094814e2cd2cca76782a1e6348896f0514a5b61b23688cbdd0b6f2724fd32c9623144ab72f762d7d5886085e0c461294a2332bf00db8b729286482a, 0x2003d5cf18c305a606715a854258002e3b40b92d52e6b3566d7d350b20c1d42d655915658dd9f12ce7d61ba06a38cdd3625380e95b0ac427da8705b66c1ae78156292bac8f4a087c55a79989b4054001a813ed43834c639e, 0x3fbace7e91241cd19968ae33cd684b00012d8b5cf32bd23a5c9f6af74c8d51f62ec4ad33512864f749d4ab866e0c9864ac37478cdb0ca419c7984f3752ba00316b9e6a6dc892e3164b8db1a63519c0015ca9ba1a3240060d, 0xdb90a62059060ec0800a24db37717d55eab36358d59d0552e6c1af75b782000800094d41725aa5c6b9acd590b36c1d7d27a50a0a84b02a00025b16b2b73c575c2b5d6d4ae54d80bd5e4f9c804710e748e1b4cd56d65d0931, 0xbfec1f01b0f5ad58ab3aeb2ba0030613b73ee8368e9f74421b076266f5b4961b51d40701d2b66db2beaee096000d989dac36a3a7dd139f74021b076a0380e97136d2c19b45bd1a2db55736f56f60a3d4806dd0a829713939, 0x344d989dac36a3a7dd139f74021b076a0380e97136d2c19b45bd6daab9b7ab78f5db9b748005460a004a315dab27998db1a61cc36b2d9dbaf7fb726d9601772feaf7002002acd8d634b92ce9e600170eae096ac72e6c7d18, 0xcaac4003e5b00b96b2be5900a00183aff3ef80affa7a001570806ddc4ed9b4f93b744e7dd0086c1c4e614c40add79eb2d9d63eb72c12c9b632e6c6896b3763ca35ff5ad46301b0712c0018730dbfc96c00566ad8c58ae800, 0x74c8d51f62ec4ad33512864f6325a1ac36d4f91a8e917e38cdb0cbb9833e69a541c56339a36a46bc347530070018d32068d19c00345e2d73dabdd323547d8bb12b4cd44a193dea5193acd61b526a26d1b0e3319c01c00557, 0x1402c1b89b40007f498a9b572a193dcca3660031937f6c06bc2fe923663380069fc5acadcf00708fa5c43b4c70ad75c862e386749cc359743aaf5991268c2b9ad13f33ce1d9695e41c279bf807001a7f16b9e6564fb57807, 0xd26d0c006a127d8b528b2b6d402dcb6aec3b8799fe8a19cd85bdb6f6598c9cf1b4580d1b4ab39683888e91d327588dabe316b457b5ee306b8c8d60000d424fb16a51dddba4690b0088e1d60000c5a945cf6a1d1ed1a13eee, 0x1e03c00007c5a94595b6a016e5b5761dc3ccff456a127ce78f232c19c6cd6035ed7eb1745ea96ced6daf93a19c00316a51d424f995b6a016e5b5761dc3ccff450ce658e796068b674d0ce9b5b274579afac0001a2f549d3, 0x59157574a85aca558002e45c6c1d85a85b9abe17cd9a50a00329d5eaccbad62800c5ae7adfdc021662a121560018b528ac3722e8cab63319c00003ea127d8b528b2b6d402f57396c3b8cb0f33fd1433b616c0c382bdb0630, 0x3d4b8ec459f4a3a45af3863884fb2999123cb145c2c8151612aecca7c2ba41cbf9170003433831502a000588b3f94cd21ea3ad2f6718b85310caaea425d35945c0005c7622cfe2d73cce729b505c968276477170644ab2c5, 0xc642bdb0b9e3c8cb35761dc3ccff476bd274ce74535bd53b20220a06facc8d9b59162c8cb685eddcd68fe931536ae4156535c7682c41563d42e14c2c8abdb617d59b17000329d84aba58d7c46eabcb654c000d0458cb1800, 0x72dab996632c3a2bf0f36167fa2b476bdd904e99cb5bd521102f0a06fa2e18dc3a100c1cfb956591611f0a04bfefef3528517000329d5eaccbb6cd59b5f4558002e4b54d4025007d424fb16a5101fa45c335e19cac717396, 0xc62e3d62800634be1b336b3c2ccd9787f0e44e4cf3367be444be33553000329b505c96a971da06370e8ab3075907dec25ffcd559542956000b92d535009401c156535c768316ea173c9449f00fd22d79c30ce5638b8989e4, 0x41a5f197b4d272784003663c2a63151e10004fcf432f58a000ac39f740e9b12ac36a38cce03a5588d8706b9e6cd83305e94704de62f29873294b162c56882c458800689a69a360bc198a488b4c6bcdcdc63406520a49f02c, 0xd9e42c896b18ac674783352ae2c400158586d45d2b61c1ae79b5e0cc16e39b2e9b662ca843ce52c0c906e846824dbcb420d65aa600031a5f1835cf3666d783162b8e732d974db316547844387f0e45806ec122d0cb5ef89e, 0x1718347a9822ad62058ac8abcbe17d5db16200171956b1167cac39f740e9b12ac36a38cce03a5588d85a860d318401b336bca6b92c255d5d2be2b2d6babca15792d9b216fee058263c2c4f0a984a40a516a4a3d0c9197e2a, 0x586d474fba273ee804360ed40701d2e26da583368b7a345b6aae6272724036eedeadfb707ac29880004aed66ad95b98db1a4b62593d590bfc51affdc3c072e56b5c416358ac158d5e80040004a6a0b92d52e305594c02807, 0x652002c1a8553000188af7c10a140057a344c36e91e1000166bd3083440030613b73ee8368e9f74421b076266f5b49b322b4e3b7cab000c1345c5c000b001518889600181b02b210a80002a0a5002164008000a8295b313b, 0x1a7e2f15873ee81d3625586d47199c074ab11b0e0d6ccdad7d2520527a118217648cbf156cf2243ccabeb18886746d3353d0002bb3066537b994800c184edcfba0da3a7dd1086c1d899bd6d26cc8d93e32965200304d16, 0x2c04448261565a27997b7a2ae5fd4b27766ad54cb165935214ce99d001a092c19d00056161b51d3ee7dd0633380e95b0e0d73cdaf0660b5f5566b2c5e3d0e39b2e9b662ca843ce52c0c908890408cdbd06b2d32467615192, 0x5f67df068f5304648c10002b0b0da8e9f73ee83199c074ad85b336bc1982d8599233a94962e2c6f2a51b79c5324001859922b0e7dd03a6c4ab0da8e9fc66701d2ac46c3835cf36bc1982d7d559acac75c7365d36cc595087, 0xc597ad592ac0009dac36a2e7dd069fd40701d280153a00ac260cda2e884360ec4cdeb69366aae16769d7aaf08fd43896dacc6c5c56363455aee2fa3c2a618bd6c652c14c959db20b256d5ad1700017d982c04648002ff, 0x60d5658db1adc9674e28001704ed61b5173ee834fea0380e9400a9d005610c9310adf60caeb0533b8217bb18b10b257159db50c697655938a0030613b73ee8368e9f74421b076266f5b49b3292498894ce800b015f8ab192, 0x380e9400a9dc19b45d1086c1d899bd6d26cdb592c571ae6b1176a364f95658ddf347ea1e89ac5001a0b372c400089736b94a4896000665cce8940013b586d45cfba0d3fa80e03a5002a76c21c5ac75836b571ae6ca582aed, 0xdac962f53405cf9c1a1800589849a0000b1d62186331000c418bd7e654002b356c62f60cceb21c10b140013b586d45cfba0d3fa80e03a5002a74e2d5cad2b16af2ed2bb5b2c1af638a000e2d69ab84ed61b5173ee834fea0, 0x74021b07632586d47501c0c198b3083494a4789a3b6f4b82e000684d040b416800276b0da8b9f741a7f501c074a0054ed840042e0e2d68ab75f162aecab2c699558333b82194b05b3abdd64b43002002acd5e66279acd5c5, 0x666daf6bd68ab6674e2d593d0caab7b050ec3e5de2c500000ac2559686c6964d9d3d0002add68daebb2b356c654bd6c19c50018309db9f741b474fba210d83b1337ac4ed989c8b252ccd9a399e3d067400366d3e4edd139f, 0xae6c19a1800c4ed9b4f93b744e7dd0086c1c4e59b34e66b8cb1362a666dac3fb1a206ef881800224c6c83245890ca40069f276e89cfba010d83b136d2c19b45bd216b0800b13b662722e05933669ccd4cf3371b40b71962a, 0xda3899bd0b266c6799b8d252db4988059da6ae802a87dad77155271aa2d7c00563ac1b5977b556ae00332d6a6aa002b7d8360a575a6800d3e4edd139f74021b07626da583368b7a42d610010b8593b92c419dac75836b571, 0xec3e5de343001a7c9dba273ee804360ec4db4b066d16f40050b58400589db31391702c99b34e66a6799b8da27aa59a382d58aca481b43b3ad35ab99233ad7d62800276b0da8b9f741a7f501c074a219d16276cd8389ce0c, 0x42d610010b8164a599b34769c4f4cf33566e3486d2c5ab95f2b4b29be6ae943b4369abb6af6d6ae77a98328156555800800ae2576b66d6b06bdaaf34d00189db369f276e89cfba010d8389cb3669ccd719626c54ccdb5b05, 0x74421b076266f4005b31d1b080090bb4752d8b31962ad9c58272d5caf95a5a6aed1f757aaced663641121d7360c8ea2c8fb001a13410120240030613b73ee8368e9f74421b076266f5b4b13b66272b0da8ea0380e940082d, 0xca60132b35f00190f22804c8c01000653caad0c000fbc184edcfba0da3a7dd1086c1d899bd0016cc746c200242ed1d4b62cc658ab671609cbb59aaed3ae6bbc803061f48eab7aedab2c6d21c5958a0030613b73ee8368e9f, 0xb080090bb4752d3959be32c55b38b011166a5945c5636cf77093b3e3a9b4938ccf34e8ac7de1069355dafd5e6ca4036eedc1e47e2359a93b90ccfc00033cbe93b97f90ad9c002c56bf579b2aed58a002b4d6f00ad9400343, 0x73ee8368e9f74421b076266f4005b31d1b080090bb4752c4e672b37c658ab67160222cd4b28b8ac6d9eee0fb5d8dccf43056ea001832e7bdcdcc0060a3f27e40013b74589db369f73ee804360e2726cb066d1c4cde8009d1, 0x10d8389ce0cda2004e8d8400485e72b3768f8cb1362ad9c58088b352cade94b0b8364753692c5ac6649b3ddc4e333cfc1f96eb5cdbd9f63f000313d76addb717846c33066f0437b001a1ccc198001a04cc19800189f0613b, 0xdb960ded15d0ed5a2ad9c56ce7a0008001f64edd16276cda7dcfba010d8389ce0cda2004e8d8400485e72b3768f8cb1362ad9c58088b352cade94b0b83f1b5eb455b38ad9eac9e8654c16b79f80004edd16276cda7dcfba0, 0xddab14006ad0104f807807d23b1f663865627e0006ad010e7f793a01f60030613b6d6d9b4fe2773ee89d06d110d83b13632272ccf1537a002048e8d8400485da3ece9caa58b0337c202e088b352ca3ecfc571acd5b36db17, 0xa6003430bf17e0009914ca1ae3800681298530006812644c80068125c4b8006c6454e300050b9526e9c100034c76254b7b000caf74691da2df310ead011bcb5e6cdc50dd75437500033f52b75001a086c8d9001ab49f6a7, 0x7340035693ed55b100432bdced2f68eafd8fb304cb8672dac319376d7cd2c0039d27ccaf16e91132da805b96c65868896bb1320035680827db34c690171ee45cc8001b2f84b1ba97220034207e71e003429cb39600342053, 0x27cf8753e31660e11b08ccde53227c26b734e3a86d2617e14dd43df000f68dd8a6868f680068670629853000d5a021628d9d79b34b193e7c3a9f18b30708d877938ea1a2fdd44340a672e934c0734f68006ad27c331ccb4b, 0x9918021d44033c865ec019001ab49f008d98265c30cc745b354b1c46d9a5708c4000033d9cc3a0003bc79ddc864003430e91d2000b1be11b2fc47797a74f0a8006840e2fc40037b7b4f7c49be4001ab4042c51b3af366963, 0x4b4968000cf828e08006ad010b146cebcd9a58c9f3e1d4e4b8ec4647be2901b3a76f60035680858a3675e6cd2c64f9f0b75657ba348ed16f988753b30198028f2e316f6e09c612e446f9215019bb8e9d7d2301483a61938b, 0x5b15a6b78059460035693e198d2c046c7d98265c343ad2a564951c465985f61c9700056995e970104f8ace91d8e4eb66386d7a564006872b4568000f31e176e41800d8c8fa19000d5a02162ebc27db36ec5db85505000383, 0x27cf8595ee8d2388753b30198028f2b27c63b142ec83875a564b99e27ee71c4b6200ecb591eb271623d39ca3136e2825cc8aa0cb10c893948c68be1a1acaf31748eabdcef436cbb001a103686d0006a4ee42f94800329d5e, 0x1ef27e8693214e0035680858baf09f6cd1ed3867c8003061d670ce1000f846c963751384006840ea1d4006ad011a9363c3ad2babf68ee8d4fa4425eb4279304004145f1765afead011bc95ced16f8a196cac51b3af366963, 0x4e629c004145f1765afead011bc95cc32da2df1432c51b3af36696327cf85980cc014c9d95ee8d2388753e3165ac8f59110136e2aa843a92ecb260b1a278e240397c946e9eb2ae9acf5b6f73159f21b6f4bbd336a4c538c0, 0x5c570ee2bbd14e0009da1c5434e1de8000b8a8550800d8c8710e000d5a4fb53e31dd1a4768b7c010b1598386880a55c5b8945a30000414d5a0216293e657ba348ed16f988753b30d9a330051e5c63af36393d4a4e2453b8b, 0xd5a021628d9d79b34b193e7c3a9f18b30708d7e0a005abebe2ec8a717652028ba714e0035680858baf36693e828be2ecc2a6bfbc95cc325b3ba348ed197629f66386180ac69eca363559574d67adb7b98dcf9b137a65cacc, 0xb43629730c3001b1811022001ab49f0cc696f84046cd72230c4a3ce990684d342e1280015dcc197344800589b412ee60800ccb2ee5d800c8394c686666d39ea9267bcd99f1622e797600068641cf4aec006c6576520002d9, 0xbadf318eb2014e11ce27069ee244e93c432a204a056a1608ab48c359b49ea2094001906a0daca880029a579a820018cb1bbe54d0006d16f898d50a1ca2f49c006c6a2d45c0039ec5cd311527041341e8b00070698d31800, 0x4830428597107f04af18a61f9226a8800d025c4b8800d5a4f8046cc132e19d16cdd5ce5b0ee32c3da4310361d1588b11b4f000165cd5f2aafb4d733a2413ab49f0cc696b64046cd657a9363c3ad2babccf6c5da3a9d9838c, 0x4ecbe8bf486aa20002cb9abe4e8aaba09da7ab49f0cc69602366b2b129b304cb86880d3f53d51d61ac9c8b76c364084a000d5a4f8046cc132e19732d9657b4753b30718df318eb0d64979c938b52a9c1bb61b33c159c4902, 0x136250006c60560ac002d90b2e6a89579129506f93a2aae8275693e198d2c046cd657b304cb86880d3f68ea7660e31be631d61ac85925e724029c5a956ed86ccf14f3cae24812418a910ea8d8997284ae1d368962d8a7800, 0x11af36696358a4f995ee8d23b45be621d4ecc06600a3cb8c49e99e70d1012f295aa2e2521322001b1f48a8363453e9ea42001b192114f001ab49f0cc696b640432b0b2e6a895f2af2250a7ea40570e8cf18f65ac8d9132c, 0x27db346600a64ecaf74691da2df310ea7c63af196b23d644404dc3a92ecb0b813c71263d4449564400374283635ab4042c56604fb668cc014c9d95e91da2df310ea7c62c8991eb22203ca1d497aa04f1c4a881e40016cead, 0xd0250c8b12c94e45800681d0a4708e000d110ee1d800d0ae0cdc1b8001ab4042c527ccaf74691da2df310ea7661b346600a3cac9f18ebc972b32e2b2227a679c34408742c94ab8b2043a1c4a2248314591000d5a02162b30, 0x64cce5bb15e6b8490006ad010b146cebcd9a58f68b7cde4825c627029016769b9abe4c6abc2d91295e4748f2b132e4925c31e40017338cd5a02379209a4ec88dc0a287672c8e11624849000685d030789213867a49000685, 0x6535a0962ecaccc66c32c9595716da86a2d838c9c143000fc47797a7564e0006840d41a80013b6f9ab4046a470ca5694112d575f337b5f6caac4960006a98b5d161fc3d8775762ed4dbcdceb2b017a4456b4c700d85c9395, 0x5cc30eb4aca430a7994b3da5d56eb45865d8c66b3143000c897cd2e67a0036322e6440002e29e53c00363218430002c213bd5a021be6a470ca569433027da9f18b89657884896abdd7bb162ebcd9b582af6d8bb5bc57ca17, 0x8775a0a1800277ab49f32b6f988404112d57baf5238652b4a353eeccdeac6af6d8bb4d71738fcbdd0ec002ec5cf11af723b6b8002c213bd5a021be691d48e194ad286604fb53e31712caf10912d57baf760cdd7a50d04b8c, 0xb08d7f69b5510dbca1dca75b052177d82b075f2bdb18aaa00332d73b095ca1dad8ac7589774a7000d5ab957160d0ec00584277ab40437cd23a91c3295a50cc09f6a7c62e2595e21225aaf75eec19baf4a1e6fac1bc50bb29, 0x6cb5900013b6f8b60b24155639bdb2d6400033e0ac15000b656bd84aac002c213bd5a021be691d48e194ad286604fb53e31712caf10912d57baf760cdd7a50c0235faab5c693a09290e310bda1652bb49652e53c50c00665, 0xd5a0235e19e27da9f76296225aaf5256926eb98dbd60abf5461bc838a90dc00230abf589c6437001a221b9370004d89a137be44d8006812684d00013b6f9ab4046a470ca569432bc4244991eabaacb62aad6420d5f158e6f, 0xd48e194ad28225aaeab2d8aab5ef37ab16cb0dc00584277ab595e916f988404112d57bac66ea470ca56946a752cdc75b33027d8c5c4eecd79af591943aacb60b2564aaa4b08f13632241a1be6f562d94a1800aad556c22d8, 0x6b80035693ed9a635c7be07c000348c37b084ef568086f9a91c3295a50cc09f6a7c62e24896ab657887758cdd7b9bdafd60abdbc558af95f485db2d8853cb26b5586b460015cd64ad40018d14fa6759000584276df356808, 0x477119f000028768ef9e9186f6109dead27c020896abd48e1995b7cc43bac66ebd52b4a353eec058cc318b89647af0cf35fac157b78af95f45f90bdd87e2f82b435c5d8a6d1ad31258a79ae000d8c8d51a8002257887e35c, 0x22578ab4b061f88ed0c446c1e002f9d842775ceb72e618657588de2ad349d655ef5d7712c42e2be2002f9d84277ab4046a45f556ac4217592f82b9d68adc30d88d27bdf711715f000181b042efbde000892ecae2b9af10fc, 0xc62e2595e21225aaf75eecd783375eb23d9b610a1c37b477cdae2097197c2acdf12595a4c6a8a5cca06b992c0006794b60f5cd5c4c3a8160d27940800d228614f52ebe2002c213bbe156ef8e0f5ccbb6b8df0001ab4046a4, 0x224c8ccf6abdd7bb14b0cdd7a825c6143ad368693dc3973711102815c945e9c257b1378df0551436a8c0005c546a04006c6440880006ad0104fb66ae6ae2c16f55ed1ed384a1800277ab40437cd23a91c3295a50cc09f6a7, 0xcb50a96a2d5acb5aee818e5e4bcf2dc8bc117f92a19991b23400343cb395e1b800b416257735c0004ef5680858baf09f6cd5475797cdd8bb70a951800277ab4046bc58b7cdccecd2c6cc348ea470ca549f6a7c62e2595e21, 0x70da9d4b371d6ccc14a93ec62e27762c5d79af591df3732a8eab25eab559ebdb5c5b12e5665c391b49c61da1b695c1110e8472c147c44f546003632394720016c556acf56b6696333dab40413e6bfb62aec37bb361ec6ae9, 0xd48e194ad286604fb53e31712b175e112d56caf10eeb19baf766aa3864ae737b5f562d95ccd5e5f3762edc2a25800348d565b156ab3d5ddb08b555ae9a7b5958d39900017155aab0004ef56b2bd2388404112d57bac66ea4, 0x50d0c95ce6f6be01558c145f2aad915d9abd28e9ed0b8555592f31b6340dec4d5facab3241ae9b1ae9eb6dee5a8c38b9af2bfd225edd7d21e6ec5303a0a6a8e611cf06e003429cf39e003444425460009613bd5a021be691, 0xb0f6358dad4619626e82fb77b6fd110e889873c0055e6be4edb2da159b6490e2a1a704900013bd5ba44046a470da9f596bc33ca59a56b627d8c59838bd9ab175f02c225aad95eb0dd7b45be295713a30923952c7a98963e1, 0xd5a4fb53e31010cc348ea470ca59c5912d56caf586ebda2df14ab89d9ab175f6bc828be555b22bb357a15556abf20c921cf5996258d90648b15092000277ab4042c5d79b349f5d9854d7f53e31661a91c3296717af889592, 0xc43a9d980cc01479593e31d8a177790f2aaf0501ba86864ae57caab875a564bdd9abc679ce3896c4b6596b23d649d2af89b71542d962192485f1d388f990f3049ca43423c8006c60344900000bda394c1b92c2480dc0013b, 0x5b3ab4046bcd9a58f74691de4b175393ed98e1a202b1d64978cf41173571d8d991917108005a06b93e6f74110012e56659677a00067c1139e0034094728e003430ba1740035680858a3675e6cd2c64f9f0b2bdd1a4768b7c, 0x91b5cab82e991a0017c3bd864b675680858a3649f32bdd1a4768b7cc43a9d986cd198028f2e31d7910b526c78984f529219874e24038b27169ce08b9a90771e2490491a0018d9935192624180019ec9a2600077bb45be286, 0x10b146c93e657ba348ed16f988753b30d9a330051e5c63bcb63a52432e25c5a73a1688cec4c8c002fc5350da2e002b92e9bd57b67cc9e00029d6c8f2d5a021628d9d79b34b193e7c3a9f18b30709bc85d14739ee9d6c051, 0xd23b45be621d4ecc06600a3cb8c5c2361de46e935b8e90e47a54a23461436600bf734ea29305391a00053ead011bc95cc32da2df1432d9d79b34b1ee8d23a9e46c9ea2ee186025ea166e935ca923d21c9914ca1a300006ad, 0xd79a9c9f6cd8549dd7d3bdaa10458d39ab8d234006ad011af36696358a4f995ee8d23b45be621d4ecc06600a3cb8c766386881a992f38b91b42d11a3025c762424c823c24ded3da001ab4042c51b3af36696327cf8595ee8, 0xd49b1e262524330eb4ab9c6c401c5938b255235f23da000f90ed22326542cdd26b952478d4c667c80035680858a3675e6cd2c7bc9f211e352f7c471a63b07da1750b3429ae35b8e7c800356808de4ae768b7c50dba348ac5, 0x252d80f3800d5a021628d9d79b34b193e7c3a9f18b30708d84661da4464ca2189399429935ba8a420e9cd4ff07400166accb36f90006ad011bc95cc32da2df1432c527ccaf74691c43a9d986cd198028f2e31d8a1775e3da]
private def sub_c_0_2 : List Nat := [0x660330051e564f8c5c2361de40ea869bb14c9ae5511e908979c509c4a511c948002b044355b7215b8c191eb91664a5b86916fe271b8b4a2b627000372c622b4f3b86715a471937f6c083894b53252000ac62d15a79da993d, 0x19802993b61657ba348e21006f92cf2eb25359eb695b627b31c3440afb5ad58eb24bcdd9885ee33c40a7cb4a8217a75b11e630612449bbd4d30801800d8c868ad8005b3ab4042c51b3af36696327ccaf74691da2df310ea7, 0xdd1a4710ea7660330051e5c62e11ed0ba28ea90e7ba75b0146ac31a006bea215c777a865cd1296b800c000c0d5a0235e6cd2c629f793da1743c9628d928e73d6c5586344fb53e31660e11f0ba70a2a915cc32da2df1432d9, 0x896870ea9e78c66e06f800d110e4f3800c14754ea800d0c37c6f800d0c3fc7f80019f058ad800d5a02162ebc27db356c55863567966be48559c2cc12900030053ead011bc95cc32da2df1430f258a3675e6cd2c64f9f0b2b, 0xa499b5623409f37b5821291be238520ba1d942cad92e24462cf3a1a9089784ee1634200c00688870868000cf8d479c00681d0a48891000d0c3b076000d5a021628d9d79b34b1ef239e51c8c92e2ed2a48b15b23c6a47f8df, 0xde4dee858a44e09adc750d8cd21c5fa9b3ecea1c13df0a696a15036bdd49aee3a75dce697d17fbc70e80191277000c000a7d5a023792b9865b45be2865b23c9628d9d79b34b193ed4f8c76285d18000d12b550095c9ca310, 0xda2df3108cc0147951a9da4460e80cd217350465ca12b876628ca63032000dd26b9946a449c330320000c91e35200ced22326519a85a6b0060000c9a923dab4042c51b3af36696327cf8595ee8d23b45be621d4f8c598384, 0x27cf8753e31660e1368b7cde400c5d147412a91d3851bb8066869bb4f69ae5511e353212321d8a42e6a08cb94ad70ecc51943800c006ad011bc801a0927da9f18b30708f875e6cd2c6b146c8ba28ee9c28ddc548caf74691, 0x8c86a41b000d5a021628d9d79b34b1ed16f80da0803a2e34660925714d21c1b000d5a021628d9d79b34b1ed16f8291358368200e8b8d1d90e95c60000d8c84c1d00082110c97036001a04a7019001ab4042c51b3af366963, 0x600067c8125200067c2b18000356808de400c612c51b20675e6cd2c6ae60a8c3da23001b38c25c7606fc103523a61a4122380d8000cf8f837c006ad011bc8018c258a3640cebcd9a58d5cc151860d8470e9824470b8c34, 0xd5a02162ea7b92e685bddc14704451800d5a4fb53e31011bc99851b9730445b8b7001b185b8b700176aee51616e0005baa1b860d8006ad010b146cebcd9a58f796d10063095c81906c8d4ed223264300948e935304219919, 0x29c00344441426000e591c9530480c9e7001b45be00350c30cde0a8d5a021628d9d79b34b193e7c3bca199193966ea083a70325394da35954538006ad010b146cc4327da9f18b30709bcab483a8960da9b051146824a7000, 0x60034443e6f6002ae6ad010b146cebcd9a58c9f3e1d4f8c598384de50d22291c075049d444e0320da9ca9b0a77baf039ab9978e152eebb879c00003379b45be286151ab4042c51b3af366963de45385d0e93cf0d109a35, 0x3cb8c5c26bcc024b6e1944a94146ee5c9822e6896800d5a023796d153653094b7f0002fc534ca3ce00368b8c25c7606f94e001ab4042c51b3af366963da2df379003150a18de0c329ce30972233ce3a45fb7b82072c0ccaa, 0xd26d884e9aea9531851c97388144d28097162dea724506c003430090120014b15815ad2b59e2f164ca1919281460035693ed4f8c404330709bc96283614752828836001ab4042c527ccaf74691da2df310ea7661b346600a, 0x268770a70c3d5a021628d9d79b34b193e7c3b45be6f21be238fb41074e2a0611e76ff328dda7b4d64a64225791c4b49903606c0035680858a4f995ee8d23b45be621d4ecc3668cc01479593e31709bc81b431dcb70c8b944, 0xa9a458a25c3146002ae14e187ab4042c51b3af36696327cf8753e31660e1368b7cde44a4489f675132135c874af2488b5c3972512a6853bdd781cd5cc6b90aaee0a3001a1b05091122000541bc6f70487489d00000e1955c, 0xd9a330051e5c62e13796bc184e442b021bc178e7c89d00000cee134865ab4042c51b3af366963de40d8a39192e2274518c282429848c6606c002ae14e187ab4046bcd9a58c9f6a7c62cc1c26d16f9bc851a9b4f721d2bc92, 0x108ea8a2000d082104200011c7da081292e24b4006d16f8a3554a094e045c8b800d8dbd08b800d047dd685b958f706e15a75c837c00641c862dc0013bccb90461d271460009a432d5a0216293e657ba348ed16f988753b30, 0x13bab4046f286430e938a316f91723e48b872e768b7c4e08249a1dc29cb146cebcd9a58c9f3e1657ba348e21d4ecc06600a3cb8c5c8821b1378e154f91bf9248ba3c5df79896cc838548effdfe21a5106f800d5a4fb66999, 0xd9a4fa150d92c6f87790a81273224c48411e69c823a7b124925ca56b872388b036001ab4046bcd9a58f68b7cde5ba001c32268770618365cc82538527ad370e5cdc45022746f8a8991528fb257253210b880300000c1b2e6, 0x5f2aae1d69592f766af19e27ee71c4b62854b6596b23d64e2d3a55f136e29962192f80d9c8c1011e274ee4a489268641c5db132e52b2ccb87242a629f06c002644f807c274006add4fac995ee8d23b45be62164602162ebc, 0x10b146c93e657ba348ed16f988753b30d9a330051e5c6313224440436e2c94800ca757ac3be41be002ecddc5f027400414ca7ab4042c51b3af36696327ccaf74691da2df310ea7660330051e564f8c5c2361d8a17779037, 0xd4ecc06600a3cb8c41b55c13b0aae639abe6c6c6faf8abf558968aa20d0e8cf13fd65229c5a6006c00356808d79b34b1ac527ccaf74691da2df310ea7660330051e564ee441f0212524405943a92e4f0cf2609144b4006ad, 0x8284d0552f8bb30ab29d5e1b3bc894acc06f6261d39a3277cca7000b155716692900105329ead010b175e13ed9b57eed5568555797cdcbb98c6cc9c3a224418948aa00105329ead011af36696358a4f995ee8d23b45be621, 0xd49b1c15c3ad5e67b6880bd4ecc09a32d646df31880a712c9cf289b432cb0d74144e8aad0de53abe490be3a743600285c4315086c006d16f8825c6270a1710c541ae001a04c4989000e698ddf334a0035680858baf36693e, 0xd64679f09484e06b88c9a614742dd3c868ba2a05b06f3220fa9ebb539a6874982c001ab49f6cdb13681ae06fae4f6d73183bdc1bc004b942570e9b44b16c2d80038c6450511e000128e880cead27c331a5ad97c202366b2b, 0xa1649016000129ab49f0cc696e896c808d9acad0decc132e1a2034fda202f53b306f98c7586b24bce48052956ed86c049e5713b0dba0374120b0048002684780cead010cc09f6a7c63b304cb86da2df14ab894792a5c582c, 0x5f053ac39a5d79b349f5d985594eaf58d5a9740c48d92c6f8595ee8d23b45be621d4ecc06600a3cac9f18b846c3b142eef20120dd55c3ad2b25ccf39c712d8996b23d6423d3a09b714cb10c97c9f024d014a48ca684e13cc, 0xde4b175e13ed9a0b07928686429c4eef18540daca59b4c6a850e50905800368b7cd5a023794b959d70ee2a63542872848360010535680858baf09f6cd06c4d0552f8bb30a8a758734a0b2e602c001ab4042c58280d89a0aa, 0x82994d95ee8d23b45be621198028f2b2706cb66afaf807c0dd55c3a92e6789fb8965ac8f5938b4e826d9617c9076265caccb876c931aa1a980d8000dfb986941f00082994eaf6f15f37318d92d06c0020a653da2df356808, 0x1b45be6ad011bc94da7b46b4201b000b876ba5c82c001ab49f6a7c6202198384de4b175e6cd007050160c2572065c885606d0aaecdc95f200c006ad011bc8162b927da9f18b307080675e2c5d9a309c8856be6364b1c15, 0xbdc1bc006d16f800f5680858a165cd02c4c7bc950a1c06d44af90376355e07903eb3d0456603e00159acf2d959b5881f000007ab4042c50b2e6816557da2df3796bc27db3461d274c6a850e036bc73e6f75cc5dd0aaee037, 0xb2e6a895f206ec6abc0f2059b45be6f24c6a850e03607c1bed02ccb0e23c4a5d761780946aa913a29c16000da2df131aa143942853800d8c9184e800d5a02162ebc27db36152fabb8250002cc9737fd6a5bb11e0027cb06, 0x5f67df015ff00600001ead010b142cb9abe40de890f205964185b1aaf0b66bc8d9d79b34b193e7c36256608fb0f67b0103e5f6ba05506f5b15ad8a313bd3820869440de0017caf8ac42a8005d7baac2c1f000d5a02162803, 0xd79b34b193e7c3b45be6f250d0c95cb10059641839f7bff8097fdaabd32e6e2ae2c10434a2037001b45be6ad011bc931aa143942416000d5a02162ebc27db340185973544af90371e4c6abc02cb20c2c37c2a129771dec11, 0x6f6296d06f734696f9894ae367894837000c15825e9bd0c604a00006e00f32b5f44ae529266d5893e6f6ead010b175e13ed9b682f1dcc60b0a84a57177a1bc00003ccad7d12b94a499b5624f9bda01369b55d5a021628d9, 0x11c698911762d41bd0d48e16c2886f80900067ceac301be00067c7816c00067c6f0de00356808de452051d5658baf366d695ccd56aaaef2c63660a8093163b0ad80900000f32b5f44ae529266d5893e6f68046abab4042c5, 0x9f3798869440de002f9ad8d5a023792c5d784fb66d58acabe5755a1bc149d66dc3b0f2e58dda01ed38437800d5a023790a3aadb45be27071882562ebcd9b5a573355da6012aaaef01349cb18d915024c610ffa17320ad934, 0x22e270006ad011a90890c3b435c2b923960a3e22c0df000b617cd8759a30ed0d705d42d8006ad011bc851ac5d784fb66ad8b09562b2be12c636437af95d4e6ad0de3a4eb36e18b70096365ce455a8b5723db9c9192577dfe, 0x60d78ef487d21af00258001eec120944726437c006ad010cc09f6a7c63b45be2c5198e11b0ecd014c9f7909c52ae275e32bdd1a471091264667859b8b4bcb6051ad92c6c65208dfa4eb36e1d87973546c4d8fbfec3cfbe03, 0xae4bb53f98593a1f4006ad011af162ef2146b62c213ed9a2721d33019802993b2bdd1a4768b7cc4267996b23136cb0c7b91d4e79718eb27148649fb8b096364b1be163355a93acdb86012cf4b95cd7106fd6b626b7ab6def, 0x33c4fdc4b2d647ac9c589b510cb0c7b910961f6a80df0ac12c006add4fac995ee8d23b45be621647b34046bc2c6b146cc156604f86600a64fbca4c5c7b0e466152cd599664618e400837c8b0df00033e108df00030ed0d70, 0xd2388753e31d78c64258c42050ea4b99e712cb591eb215226ea832c31e1f693dc397371140a66a9412c00319d5a023790a3aadb45be2707188256293e657ba348e21d4ecc3668cc01479593e31709af16c0b6b082721d497, 0xd7828eab0095b16106c84bbe75e6ad567258e6a1d4976b86789fb89972b3196b23d64e2ee189ba4ecb061da1b695c0b826a60a9fcc2c9301200356808de428c04ad8b081beab6d16f89c104ac56604fb668cc014c9d95ee8, 0x5cf9c3396740ac0035680858baf09f6cd6377cc8098d71eec42b000d059d425800ca628c1b800d5a023792c5d7800f328046be0dc7900928749ed0803001ab4042c527ccaf74691da2df310ea7661b346600a3cac9f18ef2, 0x75a0c1ac51ec4f83a86fb095f02b6f218749d655c3b8838c3e89c0001a8b63ac0fa002b455b9761bc00003d5a023792c5d784fb66e6544a011afd73b08e5293809a49686b8e6d5dac1562340ab39d83a8f630612c2b55b, 0x102421d70a900000c37d84ab75f35680858baf09f6cdbb1bc4bd3f11de28ec62ca5936d6e28e32d81a9d58a9001ab4042c5d784fb66ad35a57fb01995102421d80a300000eadd680deb9c4e5d8abcbe44e000d9bab4046bc, 0xbfcb6c6f800606312e98d9001ab4042c5d784fb66995102421d70c400001b248060002700186fb0956ebe5680adab4046f258baf09f6cd5f2bb17d56c5ecbd454ae61877ba93acab87712c60e32d81a969938bfcc0ee9995, 0xf5680858baf09f6cdac157b6c0a9bb4364003f11de5e9d78a900015801ead011bc962ebc27db3437d68af956ec209c153579730c3bdd49d652eeb862dee20e32d81ab22938c8f920032ef1b237c8bad3b6c270005e6, 0x6d23c800665ccc3c80009cd5a023790370acb175e13ed9a404c6b8f1b230e938f2b8638cb606a1ee364006ad010b175e13ed9a404c6b8f75a3dc006ad27c271c7808d79b34c6ac520215801ef2b0836573527ad3711650f2, 0x27db347196c0d43dc455f3637566b32f95da48ab4da1b08b2ac65865a6c2b01dfd630312ff0c40003c96210dccb9fc9100021b94c8b67d21a00086e53cf8458000d0c82aef3d90d0003cb32e6c1e400079653a483c8000f2, 0x637566b32f95db5a6d0de0595632c330a1895836c59186f762e7e5a1ef96d8c2f05b58202b000add581738f700000f56808de40dec209c1b37cd8dd59accbb6d0d6959549ee1dc4188bbd7b57e1880004e003d5a02162ebc, 0xb081596b8095b1582afd7baf9b618ddd92f4fc47789c87444b520b320cf19c582146115004800d5a0216293e657ba348ed16f988753b30d9a330051e5c63af0cf13fd64e2d3bc8313800001ead011bc81bd840ac2706cdf3, 0x3325c4adc82130260000cf6b431000568ab6bb84e00019f09c2b000d8c7901b8006f9ab49f6cd3f157004ee6d5eaf7638cc132e19a3295a5008400003d5a0216293e657ba348ed16f988753b30d9a330051e5c63bcb5e037, 0xab8ae498ce3258000046a470cdf14aba472b4a1980d9001b5eb356cdb75c400ead0104fb66d840055f007b1700e71748d83d8f57867321d98e1b6b608562bc3689b306e7f6ee34f658271a36aadda567770da1e6280621cf, 0x185054cf80023246eaf14e0003686f5842860035693ed9b572ee1b37e27ec623cc2f44b400001d5a4f801ee6d5fb1c4cb8669ec95cb632d20158043466c3af5b1eaa140df5023321b2449d039f7c2be879873abcee36b0b5, 0x646cb09312c25bb836b55ede37697c94342efc4fdbcc25e5e8a70c44f66cccf9ae17a709f9cca1500f621df303c260001a91270cddb1dd0417cce100035c6a65fca9632081f79ae000fccd71ae000dc6654f707a6b800019, 0x60cc16f69ae0018b592b9e226ce089800d0444c89800d044ac95800daf59ab66dbae20075680827db344c3e1006e83736af73fb1d4d89970cd3dcb34664baab76e32225bb8506906c2159be8d96e3af59920406e7f4e2363, 0x226cb2b8d66ad9b6dd039f5367f76bb2b4f66ceae57c35db836b3e1258810a1940bb54c5f89fb03a1542a8000aa6a4499370aa0036da9b7e738c0c8c226e6f0e84662392e1f40550aa0036301d03a00378d69ab8b9ab9571, 0x6de15462163b0800ab457c28050d8d1c55724c69893703a7a20689c1e61cc114fe770a24175050aa0014da3960b4c49b800003ab49f6d1d5e0df736c769faa84cb8672d8cb4800864ad18500566c2df4da36fdddb344c12b, 0x5f376c2ab4d63619af9871001a134107e0e2198f79fb40afcc33000131b5eb356cdb75c400ead0104fb66b2bda27f5d06e6d5ee7f63837536265c334f72ccb1a3325d55bb71912b225bb8506906c2159beb71d7acc8da363, 0x132e19cb632d20159b0b7d3faa6f668552bac6ec1be1258810b187eb905e9f89fb79815400163408f85c7a0531af383f000003ab40413eda3abf63b4fd54d1850325dcc265c3396c65a402b3616fb59ab8d5cdad57b6c5da, 0xac158ce69d0000b9b6a9cdaff55b6a57e39a002c005410961087b21afcb5d6c1ae39a000895761315d47e3067946b8000770eb7b84c000003ab49f008ae359ab66db1f608768eafd8ed3f768713663118beaa68c28192ee6, 0x6fbaf599363274c8c38b1a5726cc988c40aa741024e33d172ac4cb953370e761efb8b1d5672e5bffbc4556d6b1b75d87055001828f99ef001b34b1a04d5a4f98d9910fd1b8f2d8f972b3ad89e80017fd6b1f7c06c1cf2800, 0x6e85db7b58188fdd3da8b03b37665071a623147c0e9280ea7721cf26b618984430aa000892d91bd11838800ae359ab66db0023ed4dead0104f810ed13fbb9b57ec706e265c334f72ccb1a3325d55bb719112141a41b0856, 0xc153dcdd424002a0d783e6000008fbd5a0209f6cd6575c6b356cdb6a6c2ad570b35076bd34dace3caed5c634c5ebbd837c200dcd6e6d5ed1992eaaddbb1f770a0286db04cb86c65a41b08566fa3675e9b40fc811029fd, 0x286cb1c7d340aa3ed95bf74255bf6dd7e43286905a1b17e531c11132808969a9cb04c8f1df8ec424003444354780036302604c0034443644a002724cb2800e4536e4705674c221b00182905a0b00017160a1a000e0d48a19, 0x44afcc89bce704480c23f0b3ab27725880dc48000001d5bb477313ed5fb1c4cb86aafb5aae578010d3f76eaad9ad185032572d8cb480566c2df76b8590fc31145a047c20dcda36f224cc991b1aaee7cf5ea176c6815b8eee, 0xab5d9832ec6e7b92ee5861e68b6222120000075693eda3abc1bb2cdcc02363b4f68c449cb63264a265c36900accc9919266c3af5b1ed7d541645037d40a7cf77143af155f6b55c6355ddc7d340aaf85022121226a0fe9f6, 0x52bad5ac12800036b16a515f58c9cb6e819baf50ba3088886c006a115c8380069fc5ae7995847d2e21da63856bada9c862e3fa70d4d9d2730d65d0eabd66449a30ae6b44fccf38765a5790709ea002b800001d5a020896c7, 0x27d59479912ddc86c578441a4cc82200041ce7489323acb8b528eee1b43cc4cb8627ce3dcf2fa15ed84696bdd9085c9405e08911196073140898ce3b86a4dc5bebe13fa0b902d1581a0e422000c5ae78f25526984a0cf19c, 0x64b8cb77143d20d842b6bd664d8d0b9203a084982d9d593b92c430601c1100020e27d8b5cf32b4a226467386089a559cb416ec71359380698e85ad62e3c8e59962c0d1a4e8076bd01c0034080e01c00316a5141c265c339d, 0x682ddb0d1013a4c8d96b8664e3904f2444a4d4e2917f31b804ebc178e8238670006f83ef5693e006e6b736af68db1c4cb8652b4a057800af155f6b55c6355de9a6d73e61642a801d5a0209f6d1dcdabf6389970cd3dcb346, 0x5f67dd846025feb8ecd30bacab20c120e27d8b5cf32b5f55658dd9f73a03b57e2edd0d3348b8019c44b5232370d86f64a9519b8cb783896a609f18b7201c00195ee8d238b5cf62e698e00f06a273ac6d722e3b34d1b4ab39, 0x2404a0006ad010b175e13ed9a1d47b183762480005770b355d82a7bb3ab2772588b5ac19758e41c80007da9bab958c4b2985b56418158d01db991a8ce1c800368b7cd5a023790274354390c8ce001b1925827000b9173590, 0xab2c82bee07642bd6bfb573cb75d83e02becb48720000aa006ab859af07cf6bd34dad5718d0446f82bc7257660d7b8946e63ae1100037c1f7ab49f6cdd5eaf7638cc132e19a3295a5075c006ad27ce3c046cdd78b14c6901, 0x60e958002047c21512599a418f3d2b0001082170424b000811f0b10afcc8303e04334211063cf44a000220011f6086b4d6f620caabf55964181d7ab57007b98eba120003902aed65db578940000895a6b7b65620cab6b57e, 0x60e9800046b31656e360974bc0034360a12e25c00001d5a4f822212da3abf63b4fd54021a30a064bb984cb8672d8cb480566c2df489332647bb4720fb3663114da043fa4c55cce32828975eb63afc95b03b1fb04796ebdf7, 0x5da5d09692c2e80002a8e45da0075693e08884b68eafd8ed3f5500868c28192ee6132e19cb632d20159b0b7d224cc991eed1f66cc6229b4087f498ab99c6505128b54ac978ba1cf4c03b04715b8d062cba000de2796ebdd0, 0x10d3f768441c83ecd98c4537aa9a30a064a159b0b7d4087f498ab99c6505f092d2584b000212da3b9800ead27dabf6389970ce5b19690010d3f768441c83ecd98c4537aa9a30a064a159b0b7d4087f498ab99c6505f0855, 0x140c977309970ce5b196900acd85bea041c87f47da9b0aac14893326460dd966bd275bb4222b93664c6718c42822d512974abd5676b31a2587a12b5e14bc61c960002e957b6b212da3b9800ead27dabf6389970ce5b19690, 0xda3ab49f6afd8ed3da36e6011bb89455c258008a191272d8c99289970da402b33264673d1e14e2e8002b1ead01061cb8d6839ec6c79d8825a000503711202f4798a49913dd448900000075680827c84b68eafd8ed3f55346, 0x132e19a7b46d54e5b1969064a1587d8442515715c93125958eaf559121610010551c8c158d59d592caac1eee287bb4d98c43fa44999323140d85be92d2e8958d092d001b352f05433483236256000664cd60533400000a12, 0x68db98046ee2515709600228758ec20442623ed5c8e45360df5509970ce5b1969064a2802b3616fa6d1b7912664c8d9655eab2240969132808f0e594e96e478de17425a000dd1a68c85d000001d5a021096d1dcc4fb57ec7, 0x141a42ceb610ac4b11037da786d15fb6f25a00172ae4b8a4b0006c64924a000665bdb5c9830e4000154220e460a4a2ae12cb0800ab192d38abb17d192add771882f0c10c62c42c95c56a02200000284b68ead27dabf63b4f, 0x42a71400670ce59d0a70006be961a02c4009b4daad5c6215bd82d701c97b73b04b25ab9f38672ce84b400305ab83ef5680827d58c019e5dcdabec7dd73afb1c1bcb959cc1d8109970cd3dcb5c5c04d1992eaac64a8585928, 0x592679c4d86d649758d549492002abc32da2df14335fd5a0237927b46a3250a800007ab4046f2ca799456cbb5cd5d8e2800da2df35680858a7150925a15a2b4003a215ad5316e2e6988a938209a062b40005c538848006c6, 0xad0bb173d66ad97b98d2f5b0c28d64dcdb1cc1d81dfe1460018dd664acc61786084b400176aecbd295800003b08d7c0480542b5bd6c6f1947b617cee853dab4046f2aaeae768b7c50c4fb53e31d22b15986bcb476221d497, 0x5c56aee05273c200356808de4b4c8be024c0002bd6d3b08be57d249af07cd8d534b0d62164a5e001612ab2d8dab6010aa4900156abfb1842a00001d84013ab4042c527d55daf80542b5be51ad85f3b6378dd87e23bd24a5a, 0xaf55596c2495cd5dabaaee3c200004803d5a0237958414652369d7a5cc786ab2d84935dabaaee14600001809d5a023791484bc4fabd05971faf366ac520263454ed3b095e0f9b1aa69b58c92ef3c2982ff311bdebdec42c9, 0xac002756808de452369ae6b0956d6c5783e6c6a9a586592b2ac45a95d6576b656e62e714d13033ef80c8b91700000c51d60b08982ff1c5001ab4046bcd9a7145197a3c3762ecaf9146000019c5b0802756808de4520f0ed3, 0x51b54f486ab6bc4408925168a784002095527874ae2d73d865af2517318b9a66b44e0a36a99e10018b5cf32b090e01a60453f53e8f080000628eb0009d5a02379148da6b982cd5b22f5bf6aaf6b0181588917000be4018a3, 0xab61644b6d55b15e1779175cc4f9c7ebcd9a63562901d4f8c5983846c3ba348d6e38a689869f73c380d81dee0ea3d8c1bb122e00316b9e412aa4f0e32c3f87b0eeaec5c8a92334c4e0a36861e1000aa504e2d71078774a70, 0x71e1d47b18376228c0000314756c04ead011bc962ebc27db36c25602901676990131ae3c4b6d55b15e29a117622716f7d8f5c56b693dc51c65b0353ad22e0018b05962268986df938a00004ead011bc8018a3ac0522c26d3, 0x69ec977309970ce5b196900ac02355346141bb8895593ae3eecfdc5636c65509efb953ad910f088845c002b9262c6aceac9b8aa84f7ce915a00001ead011bc962ebc27db3451d5b22f94f3290d2442b57367e1155d88098d, 0xd8ed3f5509970ce5b19690010c95a30a00acd85be9b46de449993231c9af50beee286c1976d596581147da09009b4c56917593674c7148644cf4a019f82a2a049c4499029056800b1966584ae5b1a520000a3d5a4fb57ec7, 0xc9011000653089997238440019042264408800320e4208800000855088d55afa58588d0096aefadec16b867609653856e71ce6004000446be961620556aa00496aefadec16f6b40ae19d82594e5ce28f731d7d5a4fb57837, 0x48c0008b044577924fb92dbee7842a22a000b6d7858f3c200000916088aef32e535cdb576a649c0a7dc2a92d28000329e652eb9f33ee7ecfe45c4512d000c2056917001a09682fcad02b4005f75b6bc2c785500011332e53, 0xcf691b3e67dcfd9fc452603ee45f0131d4cd5bebb4bbac6bbc2adf7beb8199085500194d732ffced59585d5cb14b1933000ca799720e42c8991f242fbc935bebb2ef97758d30000cccda4bad24cf99f73667ec2412f38e73, 0x5220013fe53cb09fc0027fc839972ba7f00194f2a27f00199486e7e22caec79340ce39cc25e415f6998fbe0225a9d00022a577906b7ada4496425d8554c12e535000c836a8682daade9800064158c34000641ca79946867a, 0x5acc3ec1562acea657a2ebad8a6400001280aec96a984d49d301ad6a24c3eb3d6263d642ae5593cd6358d2e95c96194c8000de48845641cca9ff2d10dcfc458fbe5b523640682da5317ed88a980015bab1ae753000167855, 0x5d15b0aeaf1b02a640058fb552eca000000399720abb22c4347967e6819c73984b2808a935274b20b694cdfe3c375f044bb642bdeb6305ced596b5d746272e6c45a85ba00400001455904a026a4e96416d2bb25aa6301d12, 0x729e652448a86808a532b99779409721bd4e5fe6237bd71318b10a64000011a194f32ae628030d67e025a6c2d8ed585f3566c6b1b5cb6214e000ca7994008d0187642cd2cf4e9808a02d3616c765cae5acb56037d8d, 0xdcdabcebec76440dc4cb86582dbd602955a0002f8ad858200170ae0bfcaf40058cb0cc258cd8db10b95588005f2bb2c3566632a7c00584002c6ebc559accbb57ca9c59561ac630a538002d4da160d5b96db180a98218829c, 0x58896061ae6b5237d8332aaccd5c005885320056529fabd56558b31633636ceabdafcbbd682ea1bed35aa000c184edb369f73eb0dd13a06a3a8368886381839d2e2646c875512b2da4de93227ca10d34006ad1f628c9f209, 0x538002c7299cc0d5dacb5fabdbc6c9af95a50dee6e5acb79732eb57000d65ad359001a0b2fb5a001a0b2f359000a670613b6cda7da6b9f586e89d0351d41b44431c0c1ce971321d545b49bd2646af76915aaa4e341dac000, 0xb08006c458e5395eaadd686a8d63568fb1464f8046e6d5e1a8ebec74300dc4cb8669ee599634664baab190a0d20d842b37dd7a6d0fa13a6dea79abae70eb76b3820908ad019eceb4b02e461ae6ad56a6c30fc28b1cdd6171, 0x8b2da641ba6b0001730a3dcc75c228fb4120075693ed5e0df63b4fd54265c3396c65a400432568c2802b3616fa6d1b7a9e665bb889218186b2a01b57a5cbb14fbc3bc43e1ab800656491913ff6ae002c00545b6d5000299, 0x5cab9f383404b0d5dac5783e697964ab16ae003568a3dcc4fb57ec7132004eb83769faa9c3396c65a400432568c2802b3616fa6d1b7a9e4303ed04b3d08baf5b1b71388ae498d6a9c13de015863420f564b586b0002afa09, 0x6fa7f8fa3321d04483a86a5cb611abd5b6b4165ac5f3636418403c46ae001c7a05804d680034dd5a28f7313ed5fb1c4c801b0875c1bb4fd54e19cb632d2002192b46140159b0b7d368dbd4f2181f68259e9fe3e83a03a86a, 0xbde016af6f15f2bb564da1b22b686f800532d514e3571bf57ab03581be0017656c5ecbd6ff358000b112c2ef5cc37c6f8006af582ed2e76ae001a6ead27c28f736afd8e265c334f64ae5b196900ac021a3361d7ad8f550a0, 0x2627be74b620017f96d2efb20d74000df53361000dc0595712df58f6bf57b78dda86ed616965aadd5a2d4603b9e784c915d60ac133265cbdd98f2ea9c6b3985ab800d059894e0005336114e3541bf5ceb75685b6b88aee08, 0x6a3a8368886381839d2e26c648fd5d333da4de839287756da409b74001a1009813000134185096d2003420300600034204d09a001b11791dc5ac7118c6c40030690031905cc6000d0e5e4bc8001f628d04aa1573b98eb845, 0x586e89d0351d41b44431c0c1ce971323f46cae9596d26f4a1d3e50d6fe002b615d6436cefeb195a5569bd800b08005655c4ae75a2d42e62bac104a5e26c4166bc25e6356196860c276dadb369f2f23b8b58e273eb0dd13a0, 0x324b997ada0b6756584b7fb1aded708df000d5c6fa99b08006e02cab896fac7ada6badd1ac5596f6c19bfae64b17b1a02e7ce0e0000584595711b9b066ff5ead9b62633789bf800bdcc6ef15c86356196860c276d9b4fb9f, 0x381839d2e263a29314eac2da4de90b292a0ce14005c0b7d6cd8d309632c4ac6de2ad6b857f5fd700000aed6cab370000acab7d6cdbdb095c3635bd800bfcbbebf607640d5c002990036106fd8fb80b2adf357700d56bf580, 0x11b9b57be110875f63837132e19a7b9668cc9755632ddc283483610acdf75eb32408831b1b8a7f8c81c0000d5a022fede8619568a1b87714003568082244f83bb061f8ef1c3800c184edb369f73eb0dd13a06a3a8368886, 0xd5ef84ebec708a265c334f72cd1992eaac644485010fd20d842b37dd7acc902363496efc6f0b59c4e30005590037bef43855df5f98bb20bc55f58caca5a1619c5000b1ed62acdc0ad857590def6f6e017258d70bab45193e, 0x5eb565c8000532d5c6fcb9b1ee0173258588d0173e7071c002c7b58b80e01835ee714c86bf2ef7198309db66d3ee7d61ba2740d47506d110c703073a5c4c7451b29d565b49bd2164f9411c0000643ab47d8a327c02104ee6]
private def sub_c_0_3 : List Nat := [0xd7acc8da204418d8d20b6f100a05df53b1bc2d55c4e871c0018c2ddb10e500015d722c104a5e87198309db66d3ee7d61ba2740d47506d110c703073a5c4c7454eed26f485b6c8a5b90e48002e660b7b5c880042ab66bf316, 0xcb79716d65dbfcd64f0e60cc39914e6631be0006fcb9b8163d4c8016aee3ad03905dee4ad42ca5c9596b5b94bde785c2b11d5a28ee413e011b9b57b1b7c275f63a2006e265c334f72cd1992eaac6444850106d20d842b37d, 0x1bea7000ad3595809c73071876852c571588d0182e70ced9c425e7372a002bc1f3a68b26c438e000006abb5fabcbe6aead3b9b63183afb5956854e0005320046fcb9b80e39afd5ede37697cd5d5956fae22d286f80ee7e5a, 0x6435f977b8cc184edb369f73eb0dd13a06a3a8368886381839d2e263a28d94eab2da4de90b27ca08e90005a0720e4977b920016125cb554b15c6b82ef680c1182e70bd1789b9b18b40e84005b5187684aed7060ae7400299, 0x418d8d20b6f100a05df53b1bc2d55c4e8762002b356c624ea8002e4724ea6b356c5eac86c6def714cc5c2ead1464f8046e6d5fb1d1009970cd3dcb34664b8c8896ee1f83974844f0ac8e35eb8a000c11d23a90017b97638a, 0xb1178af9add60d7bed0311762001caa991bea72c24b9b1ee75d0ae6715596b5baa5c9565765a07297bcf0b85623ab451dc827c023736af7c275f63a2006e265c334f72cd1992eaac6444850106d20d842b37dd7acc8da204, 0x586e89d0351d40218e060e74a7451b23f53aac95d53076c0014c8df538e56c24b9762ed583d18c04d8985b1dacb563352f9b1ab8ec75a95fcec400578aeec69da800532e56c24b9b1e37d4e39d742b99c5565ad6ea9d8b19, 0x5a6b42df4b96a8b6d77defbccc857134dad9622b4094780001d8d865f35646f80161d635db2d3c056f983ae5a69621db0007636197cd59b3aba94c8df539612bbcb965563ed9b922bac6d82373bdd7a2e438c276d9b4fb9f, 0x724ea6b356c632c86ad5e2bdee17568a327c023736af7c3b1c4cb8669ee59a3325c65bb8a1e906c215b5eb326c6e1dd4800762a646fa9cb0d675753b6b42f02c24b9b1f6cdc915d752ed8003b1b3b619752f953237d4e001, 0x762001d0a991bea7000ad372b632fe5be5f2b41d54b9adcd35835eebd8b99d200053237d4e001762ed9d0ad3b196f97cadbab37bd8cae2b10e84003b6762a646fa9cb092e6c7dbe616e75d0ae67536a2b5baa60ce91d0800, 0x6f4859e033733c4fcb4988646d1c59282910f0000366d3e4edd139f74021b071d1da38306f4e54a4f81e00005debdabf3b600163efe5be754ec576aec4ad6a96f3b1000ea94e559634c6589588afcb8d77d8d6057a6f1306, 0x1611db256ae3599d5319ad756ac43c05ccf00003b64ad685725e9bc4f03568a327c023736afd8e8804cb8669ee59a3325c6444b770fcd2039627856471af5e0000c184edb369fc4ee7dd13a0da221b07626c644e7156d2, 0x272747156d26f4859f033733c4fcb4988646d1c59282910f7c003061f93952923b0e2f80006ad1464f8046e6d5ef876389970cd3dcb34664b8c86f6906c2159996bd70ed8def8005ccbfeb83db000f02acd8d632b8ec43da, 0xc0ef68003a153237d4e3a4b092e6c7bb1616c75ed5c47b6fc1db5e953f56af13df748002d0d59b1ac66ad5e27bf681f03e8afcfc0005e9b54b69f400062cb86f4be0000c19efe0c276d9b4fe2773ee89d06d110d83b13632, 0xab356ac43dfbdd78973b0eb9163571db3823ab47d8a315ee689f008412ae7736af08a4c5a36aaddbb1c5036c132e1a7be321a5a4208800276d9b4fb9f586e89d0351d40218e060e74a7451fa3653aae95953082200177af3, 0xc1ce97131d146ca75596d26f48593e50404a002b62f9d5bb347d8a327c02104ee6d5ef843a9d7d8ec881b89970cd3dcb32c68cc9755632224283483610acdf5996bd4087f991b63308f3495b3d16b110763bf89409412800, 0xd5a3ec5193e010827736af7c275f63845132e19a7b9668cc9755632141a41b08566faccb5ea046c7389c38b5828002b9570ae2c12090005f3565755eebd0c56bf0251d800012e0c276d9b4fb9f586e89d0351d41b44431c0, 0x33c4fcaf32368f8a459282a8ea9e97d4544e8a137c1644e0030613b73ee8368e9f74421b076266f589db3139586d47501c074a44859ce51a4cd92923bc274c553d46a5c9ad37a2882d05c00609a57058003834de9bc003df, 0xaf4a1d5d23fa0a8a000684d0413026000748e854c8df539612bbd65ab12e57caeab1f565ed5e98223b1efb048255b18ad7f8298309db66d3f89dcfac3744e81a8ea0da2218e060e74b89b191393a2a77156d26f485a0bb37, 0xe48a1a761066a2c86dbb81be001b369f276e89cfba010d83b19626c5589c9c801646f608896666a8a0006872cc59800626da40b705e0c6f456161b5173ee834fe33380e95b0b33024131b336bb088a033b07ad256000059, 0x380e95b321d54499113b950004ed61b5173ee834fea0380e95d1086c1cd9915aaaa0e89c0029900237d4e3a444eb4dcae02b7d632cecb95f2b417560c276dadb369fc4e5e47739f744e8368886c1d89b191392b0ccf1537a, 0x6cd8cb08296c4e6798d9915152660b8001480cddc3a40018a0e0e29d27a70e08005336106fddc003642ebdd6594e56df5c45a55698559db66bf8c956d6bac61d0800d3e4edd139f74021b07626da583368b7a4e2b0da8ea0, 0x4227cead30763762aadacab7ca893222784e00341211422002c22d3c058309db9f741b474fba210d83b1337ada4b0da8ea0380e95b35dc82f5eaadb07b14b2adf21d54499113c210018309db9f741b474fba210d83b1337a, 0x8263b40060c276e7dd06d1d3ee884360ec4cde9b3632c4e4e59b61052cd1c9eae71d6dcef74464770a8006872845080005c28450800299b0800569e02c184edcfba0da3a7dd1086c1d899bd6d2586d47501c074a37eee217, 0x1b6b4f0136b66619f6962a1bf772acba48424ba138edb1f56d0ea64636a2a8cdcb47ec1c2c8ed00189db313b745a7dcfba010d8389cb3627a4bac200169ccd46dc44c26b0da8ea0380e955552e2850aab9d6e1d25c476978, 0x182691178000d9b4f93b744e7dd0086c1d8cb085845a780b066d1c4cdeb696278424b8bf58fab68753231b515466e5a3f60e164a1000c184edcfba0da3a7dd1086c1d899bd366c6589c9cb36c20a59a3a99b08005a7335, 0xda58ab13939586d47501c074a37eee33669d8409e99e66aa599bc5e1b6d1cf1b6f1da9c8a1578accc1d7458ab96b2adf59d43aa893210248289ddf4480785e0ec0168263b40013ed5a4edd1366c4ccbc9c9b2024751fb413, 0xb7d56d0eaa24c889cc7800c18d9b1393f68e004b336bd3e4edd139f74021b07632c4cccc33e2aaf159983ae8b1572d6559d51063cbc3dc03e50800299b0800569e026d6d9b4f93b744e7dd0086c1d8cb133330cf83368b7a, 0x71d622df2e52840014cd84002b4f0160c276e7dd06d1d3ee884360ec4cdeb693661be8b0a118f634c1c2cb8ebe48fd43dbe43a9928c9420018309db9f741b474fba210d83b1337ada4b0da8ea0380e95b35dcb1572d6531b, 0x2224485933566f8b3083492cc4fcf16ce6de49d9f14237429138833b1ef99aa21d34263cdb26f7ec760fc9c88611806b17674e3b40060995e7200068236c6d80068239063c00299b0800569e021be50aac98f61cc1ec6d34, 0xac0e54a1590bacb29695be1da00169e02b7cc1d6558a2840014cd84002e85698edc056316538eb42c1c76800c4ed9b4f93b744e7dd0086c1d8cb1362ada583368b7a382a66c20016d6ccc33939364b0da8ea038037eee0ed, 0x5b489f736afd8e265c334f72cd1992e32ddc41b483a10adaf610800225558a1ba1acd56520d86b3aba1d0800aac85e243a1001ab4042c5d784fb66dc3b8838cb606a27089c002f55e37f0db0005336106fddc0023b6abef1, 0x5a56f9aa58cbae6dab62e85d9676b4421b1172d7131ac115e188421000a66c20011bf641655d6baf771afd5ede2b4adf58c6a86dab62ecadd5a0f0c21b1172d71005c1109c00584002b2b5680827cc6eb32ecadc7858c608, 0x8540006fdd6baea66c25dc5a5086ff56ebf8dcd9056c8420014cd8400237ec82cabacb4adf354bae3b6ee1e18435661531b6195a2c6ae76e6af6f2c21001622e5ae26358216d310b570a8000dfbb87854cd84003641655d6, 0x2acc62b6e08608c016d59dbf22dd85652c8b80b23e48c9592e18c33c9f94728421001a0b274330010c619c31001a0b26c33001a0b2643100159ab615d632c317adb3b1aaf615800bfd5b973b73bdd59ab6319641676fe2fe, 0xadb82213ada16e89f22ee6d5f91cebec7c9082cfd09970cd3dcb64a68cc9755632c96283484310ad0ce8164f601942fce51ca50a800606c1086a138001daa66c20dfbb8006c85d7bacb2a13c2187756a151e10a90adb9d68, 0x5eac86bd568abd82183ae7b1593d6d43316f0c722e4bc8f92b24435000152ee6f18767cead307b150aab356c2bac56b46085ceb6b278b786791618e47c979232542a00161000aca877bc42a0fb553ab40413e6e75a0ab318, 0xd4005650fb552b4c0432b434b6913ee6d5e75f63a1806e82cfd09970cd3dcb34664baab19112ddc283480da6c2159beb71665af4da1f46c6dbe0429e0cb4d4133bf21e2ae814cc080100006867062ac558000a95c6b615d, 0x156002d0d9a60eb96bc38e634c3aced8d5d0194000dfbb87854cd8400308569e021db0aa1ab73ad0102d0daab34c1d72ac9af16318d30eb3b635740400005586fddc3c215000ad3c04b2adf040c10b898c5880800035693e, 0xca1947295f8bf4c82fc8ab60172eb6c2ac6587f0f61dd5db444e8276f886546d0f1560007daa9d5a0209f227660dd44e8276c150db0c2a000c6f5680827db9b57ec7132e19a7e9068cc942b6ee20daf5d0a27000c1d875ac, 0x2ba195650abb116398c60884eb685b804c8b91f2464ac970c619e4fca1947295f86417e58056d8558cb0fe1ec3babb6889d04edf10ca8da1e100000541f6aa75693ebb8b957160884eb685b804c8b91f2464ac970c619e4f, 0x60d7b83eac5dda89db66321ec0035693e0ea023668cc1c63d9a587d3061f400588b96b9583d78634c3aced8d5d0bc6b64350000056538eb42c1e150008423b47da99b0800569e02553ab49f0dfbb87842a040ac163eead5b, 0xd5e44b520a06d875d0c6bb70d8c81b9fad20d842b37dd7a6d0fda386dea7a98aa486c2df22840000a84f7cea86c0035693e0d4023668cc1c6d2cb61382700021ab1b1ed566b33065d15b6ceb131ec0035680827c3ed8dd66, 0x4b03d8000df5320056538eb1564183ad3c043b400299b0837eee0011dbab47d93e01108569e02552102b7580bf90aadf58c1ed5eaadb075cedcec55eec9f5c6b63aa8666dacec31abd92f25648c8e4e162b4664baab76ee6, 0x3687d1b7a9e1eca6cfe937872b2ac559060eb4f0143e0003ef56b2b8076740ed6aa6372d76319ab30e4005be5a50cead59db66c6d82d668700016930aab50cc002d35f780a18800ae23d982ac46819d825e71ce70840035f, 0x8115b43a4390005758c2e2be7622cfaeb609566ceb1a8820030520040000141d648800035693e0d40207d8405336106fddc0035eaadd685ce4e1622c568cc97556eddcdabc896a4140db0eba18d76e1b19037d20d842b37d, 0xd5a4f8350081f6a66c20ed08037eee0015370c6ebdd67e24e162b4664baab76ee6d5e44b520a06d875d0c6bb70d8c81b9fd710d842b37dd7a6d0fa1fb6c6dbd4f137b3b00e19e0288172d8da271015e1fec3940a802b7441, 0xb10e40060c276d9b4fb9f586e89d0351d41b44431c0c1ce97131d153bb49bd6d942d0e00004097237c008edb7cb4eeb2d286756acedb3b0cc6eacd665d03b4000dfbb8a6400d840803b610c31baf75a1c3958721000043e, 0xc64e20693616fa7ec76be17e3b98eb837408fd04cb86d7ad8c89332646cb07decd656a661cae82f75c6b356c2baf318daf12c772ebe8c46206cef4c3e70f7ba1c800b1efa173c3e0003488955eab2fd5dc31b40e242e5bf3, 0x812e6e20dfbb963e1c6ad27c00f57ec769faa804346141bb5cb632710349b0b7d3f63b5f0bf1dcc75c1ba047e8a66cedb3aef0e46f55a637566b32e88720006fddc0812e6c7c38d5a4f801eafd8ed3f5500868c28376b96, 0x29ec695c931a775667ba8128a5ec5ec1a88400067c1a8340006fddc0812e6c7c38d5a4f801eafd8ed3f5500868c28376b96c64e20693616fa7ec76be17e3b98eb837408fd21cc3e634c66e5c39001566b32e85d96a21f000, 0x3ae0dd023f4132e1b5eb63224cc991eee6583ef66c4263240920d78ab3598bdae85d8f32b5da0256c4d788808915f9f98de16a80f78ce29d0aa221000c1480d0180006fab4040d26e22c1b7b2cd8e3eec45cb5c687c72bb5, 0x8812bd1f4ae00356b2b2626a6c53eb4400828fcb1064691e8032001a08af95f000c94899a179913000559acd11625800acb561744450017721c6ad27c00f57ec769faa804346141bb5cb632710349b0b7d3f6f85f8ee6, 0x871ab49f003d5fb1da7eaa010d18506ed72d8c9c40d26c2df4fdbe17e3b98eb837408fd196112664c8c9332535e265c36bd6c7bb9b88b0d9b114bdc4c79858caf8c4064fce688204af62acd66a5c687c72dee1f88e227832, 0x8d2954000cf945180006ad27c00f57ee63ae0df63b4f68c023776aa141bb5cb632710349b88b06ded85bea04132e18e26bd664449963e1d9a241dc0de16b380a4aa6898f327192b3514c25d2388ba002ee4b9b1f68173d65, 0xa740c80044b6377721c6ad007b989f6afd8e265c300869faa9a30a0ddae5b193881a4dc544d656c2df4fdbe17e275c1ba047e8cb35e93a6c7bb8580fbd9acac00bf39a20822e8190b1629722204af6368fc60662954b197a, 0x871ab49f003d5fb1da7eaa010d18506ed72d8c9c40d26c2df4fdbe17e3b98eb837408fd377371160dbc4cb86d7acc87d801512c6ed02e75883d81955e7ea95498d8a5c888140d8d61880aeb31dc04aa57dcfb6e77b953238, 0x140349b0b71d7adf458363274810fdb6f7e90e6215778960caad588b963790f8e55724c5f9cf70442f4a4ba78991ec959632be47a530c47570690128b063424190000b8a69010001daa646f84097363e1cc42897596bbddc, 0xd54021a30a0ddae5b193881a4d85be9fb408fc5f0ecd2c65e9e60df0000c95d801594e3ae014208000000a991bf770204b9b1e3b61c32bd5bb347d80327c023736af7c2fc4ebec706e265c339669ecb319346d55bb5c46ee, 0xd5a4f801eafdcc75c1bec769ed18046eed5428376b96c64e2069371160dbdb0b7d3f6cc88932c7e2f847decdab5622e58de5c6ca95c9319ee2f4a4bb874f114b1d71ad9694622f55ce6cef48ed0010e35693e007abf63b4f, 0x140e5b193881a4d85be9fb409b984cb86d7ad8f7737116075df8be157770c00d771daa258dda05cf670a11313bb62910263a3e3b4002bbaee0ddf9cd104095ca158a2840015dac41ec3ecd9a57b4e508005585775deee438, 0xacb5617caeaabc955c52e46aef6af4d968223b21c4144aa002e2daab4eb8d73d964aa000192bb002b29c75c5b80b2569d5ac04c6d83db5284002c7832576102c20ed1da002ee438d5a4f804003d5fb1da7eed1be31355346, 0xb2cb9973dec4ae0017caecabb5c573257000aeee1801af1566b32f95d8bb6d05aa594b92c255db60ed9b1256752c46b5def7289540058f0023b6acd66896bb165040b54bb476800064aec76942b0895476800b1e0c95dd77, 0x73a5080025563362171abbb08c6af9a9a5f2e2aaeae65db5c54d000b08be6aebc0752c46b5def728e28002bbb8757acb4381bfab47d8af734a649f209542114f7eed1889c131cc453400067b3a5320015dd847bf7892bd5e, 0x6964fb736af198f85f89d7d8ed1992eed06ee5850632710d842b37d4087edfa43e1db6bed98662840018d319b963b40058f064aec76942081612210400003b6c78325769558d31928556ac42e34af6814d5c0b54a71edbb1, 0x70095c002f9b1f70d69ad0b818309db66d3f89cb58e22f23b9cfac3744e81a8ea0da2218e060e74b8989ca3f575b49bd4194e2a1d15aaaa1695400001284b4eeb2d286756ad9d866370f8a1000bb8aeec24381bfab401a99, 0x4ae002ad5e27bea64005a87257a5f83b64ae0001958f0816f8a12bbb86006d7d9db676197caea87d5798da55b095dd2bc11724a652a800bd2fa303af3532000192bb002102df58f2856bed9d865f35792ad84b3aba9abb92, 0x6fedec002bbb08b9ab8d731ecc1562340cecb9c25e72ce8e000003257763c205be28570d2aa576aea69c02e6ae23d982ac46815c33b2e70979cb3a29a0016a1c929a0000054e2d3616f6d8ed844ae95c00257532a7d8cd59, 0xd5a3ec5193edcdabcebec74300dc4cb86ad4a796036f52adec00032b86aeec7840b7c5092aa57b80d5d4d3806f7682d415d324c1177894bc4d898d5785340001958f0816f8a129a700aeec25c34aa95dabdc0002d62acb7b, 0x4aa95ee029aaaed7eaf5da86ebe5ac65aabb682d4433b9f96d6d5fe4b457576b04bc4def0613b6cda7f1396b1c44036eb9f586e89d0351d41b44431c0c1ce9713139456aab6937a4e2dfe0f8400008fd5d287a16dfc00001, 0xb2eb96cb3b65357a52b2e6ae295c002556238214d000c184edcfba0da3a7dd1086c1d899bd6d2586d47501c074ad995ddc38708ad55271adc649bfaf00b2957042da6216c92b8005c4c62c42550000c95ddc3b1e102df142, 0x5cf0e115aaa4e2bc16259c6fe1507b57a73b8216d310186e74002e264369ab630673a002cbd965cae50002ec5eb5b1c900057695eb4438bb976acbae5b2ced9c52e270b8212b80076d7a52b2e6ae2e28002bb4af772ed585, 0xc1d899bd366c658ab139398303ae0e18866f17859eb1923841340eb001a1cca3b1000aed620f6b860056d310b4f62861c31abcd61d48004af8309db9f741b474fba210d83b1337ada4b0da8ea0380e95b32bbb86e4aaf394, 0x272b0da8ea0380e955ddc3002b9e1c22b5549c56259cb09601bf8f6af4ea6ff4315a6dced3deec055b2d2aca2d6389d89075cb630db55e1d65c60e0e91f8cdccf13f64713459221c583ac002e5c184edcfba0da3a7dd1086, 0xb2ee51abae55f2bb2cad71b4ab99d4d845a70ab010eb0018309db66d3ee7d61ba2740d47506d110c703073a5c4c7451b29d565b49bd2164f9411d4800064101cea57c184edcfba0da3a7dd1086c1d899bd6d26cd8cb15627, 0x15363c7196c0d4eb5e000063a00569a575cee757fd65ad7691d512c5d96352b8005cedcef75a5258b96d258e5fce74002bb002b4ec25dcbb565dca4147b6b39763b6bd156ab356c62a95c00040064aec00a5773a3aeee5da, 0x577716d0ae576ac2ec6d65896ba19556cbd2bd60880057600569d84b86bfeb85655367f53db0b7e171461acede2fd4002a13de98e62bf000000de05847be00051803d5a02162ebc27db355d9162441bd4c08a25a404c6b8f, 0x72d8c9c40d26e22c1b7abf577611b0b7d408264943e163a3eee18df7e27ec623f47eb045509ef4c70e6f1c420cd7ced7b1b6156c2c72e5822003638fbb864b2c6af9b14a851053c884001daab9262a1a63439000c7400ad3, 0xae4c122100006410075a57c04aed83d7876b4d18d30e71d622ced8c5cb634db2e8ad9044002bb002b4d2bc11bb976ac2b94714f6ddb2f9535562f1b0b4ae0012bead27c00569bdfd5fb98eb837d8ed3da3008dddaa8506ed, 0x1f6a8400aca553ab40413eda27e8f7ee6d5fb1d0c037132e19cb34f9e38c9a36aaddaa79c40a01a4d85beebd3f68e21b53154d18c00305bc6dce30000002be4db58aad8b297459d8ba000192bb002b2a155c5862b26b88e4, 0x60aba2f1559633190000320803ad2be028856322eabb00359ab60ed36ca7168463001044758fb0641012be02552aeee18018bb57aacb945a162ae5aca6376763057186378d73dee8c6df1469d713a29e2e800dcc75ceb800, 0x8c6a710484586d71461ace82495c001fa1f6aa6ee58a1bea84f78c451a98e63c63001044190401d695f012bbb860062158c8bb18e324655f26d9765dcb155faf6ada8637a6f1af04ab8222e80000357aacad01db19400304, 0x72d8c9c43461a5aa8502bbb0895daba0908ab9a75ace5c57beb6d7f5e105177d85bc6a6a0a000577612e2acede304861c5d00157aaeaf982200075ead0104f87d840064aeee1a57c04aa608c5db08f7f579d7d8e7e9a7eed, 0x5e0e517cd8cab087d8d14f205146330001d6f7ceb832577044228fb413ab49f008d5fb1da7eed72d8c9c43461a5aa85058408170e2eaa13df05275c1259d050000eb7be75c195c3081174f78fb543ab49f008d5fb1da7eed, 0x4af641509ef4c70e6e5dd608156476b1b619596c6c6057b5b2340001d6f7f736ad27dabf6389970c021a7eed72d8c9c43461a5af7550a0ddc448eba571f6100192bbb87045aba0908b051da9316c4ae6e2cf75ca3a1715ef, 0x646812335dcb20fc46f9fb5427bdfa0c44c70e6e5c6836c5ee3556c799bc62292b286c65209028910e4002bbb866dabf56c5b4d7622c645e15af043138d4000192bb1d63edef9d7d5a4f8046afd8ed3f76d84bb837c625c3, 0x5c4956ced88ad0c64018dfdcdabda5ec7198265c339668cc9776e32ddce2081056743af6330004ae3af5680827c3ef6683257770ec23df7c3b9b579d7d8e0dc4cb8672cd3d9663268daab76b88225bb8500d26c2cc9beebd, 0x64baab76d85728e20503116b0d842b5689f8b38da2049c4dbd4f4680010e52b83257757b78c66b8b64164af9b191980060206570dafabb86f96b2dddade357a1ca571d7ab40413e080005652dab197f8db2f07255b3042e8, 0x4087ed20bcca675aa759610322f47e8fd0010a2130fd1fa003430fd1fa00067c2684c00067c28850003411612c2002334394ae3af5680827c3ec20032576006e2d90146d5d04ee6d5e75d716c706e116f7b9669ebc319346, 0x1f6a86336024afab40413ed9a1015daf936d772bf56c7e2d756d2ec5d0bc2cee081dab892ad78b115a001be11bfb9b579d7697b1d0c0373de3304cb8672ccb1a3325ddb8c8890a0188e23752956c215991b6f9e9af4bda9e, 0x80a1602c000872006342ca064aec75d8c1fb196ce8407295652bead0104fae1d88662c6e9a58d57b5b2303056e75a0018dfdcdabcebb4bd8e0dcf7931198265c36ed18898d4aa869b06d800032872006342cab75632e18eb, 0xd9acac00ecc132e19a7b30d4e02b580b264edd8740da782ee031c00000b975693e7e20207db2b58ad1992eaaddbb9b579d7225a93770a01d0db01b9efd76e1b193886c2159b8b326fbaf4581fb6c6dbc363c18002f1044f7, 0x1d7ab40413ed9acac2003257770c00c398cd1a16558c1fb565ca2d08cafc6eb1b65cb6358655ab96160660ef6965ea006c7057a9357c3a660678b800a7bac9c3189b7b00ac0019e2cac8d96b2c13626c006ad27c33172808, 0x4ae3af5680827c100195c3ab2e502c588662c658dd34b1a4b15ed9dad918182b9dad000c6fee6d5e75da5ec706e7bc988cc132e1b768c44c6a5545cd81fa00019040728aeeaf02b4aeb96c6b1cbacd5d782e2bde16000257, 0x440265c334f72cd1992eedc6444b770e871015b5eabd63240920c5157a002ac445ad8bc57ae076baaf4000fd05695c195c3003622c730a2e0b2aac445ad8bc57ae07bfcb68db000b0d6757456c856bc6ff6075b45c00002b, 0xab4c2aeb362829000006ad0104fae18a35f3b9b579d7b2bb1c1b9ef7e2265c334f72cd1992eaaddb8c8503886c2159beebd3f6d8dff86c73a000201b65ca3f52b8ebd5a0209f03257770c00acab08f7d676e6d5fbc6ad6c7, 0x8a61910fd95b0cfc4fdc337ff611fa1eb0c8003426820c81900002b4ae3ac2003257770c7e9b657ae76eb4002e1569692ceb083f400257064100758fd36caf5cedd605700219c000006d815a570800c95ddc3b08b3b789f3, 0x803af5682b1fb7152bdbd0b16417c93e147abf639d706ed3da36aa01044b736ee1d0e5b19325ddae202b332140d85be89970daf5b186c0c8aeec245d822ed4b8357bfae30db000620c52be970000b949f2bb638425243c5, 0x6c61b0321b6ab161964ef16aeed9715fd05600075a571fb640519d7d5a4fb57837d8ed3da36e6011bbb550a064bbb5cb632710159b88b06de264195c50b0d607dabb0026d90c29e88168576d71ad8ea89baf5bce6d800032, 0x5760057c858bb7755abad30b000172abb5f376ee558676cb254d55ab60c6c2c0000800c95d8ebd5a4f8042570563f6e2d90b7a16051af9dcdabcebec706e265c334f72cd1992eaaddb8c8896ee1403a1c43610accc9beebd, 0xb1642c52d3c0575621307da75e29a5f28630d432dfc2ba160000400657157282b576162af559b1a19075b575c57bdc2d5b636c46ad5af5921600030eb4230d815711d600000d5eab2b4158dca592c6ead0640000ac20032, 0xc40265c334fc65a29a36ed71044b770e81f0d842b332d7af0db18651fa00061da7b8b1d4362fcb1e19400385d5af7c9f008d5e75df0884d8e0dda7b9668cc97556edc64281c43610acdf50220c7f81900002b0800c95d801, 0x1fa00020032b8ab9415abb0b1612b2d77897176ac2ce655bc6ad0fdbaed5d7cae2b1b7f586058000aeee2d8459d04b78c5d654b953d0ebb4f6357456c5e2c56b6e080c97a5d4cf9d5a3ef73334d5c4fb0e875d5f87b63e1f, 0xc10c198229a70bab5ef93e011b98ebeafd8e0dca789970cd3dcb34664baab76e32225bb8500e8204e2228b610acdc59937dd7aa010236343e052d23c407b4a4ed81b36c0500013eb08fe5f09b6001a100d81b0016cad831a, 0x64102e2ae50b03f415abb029582ad896534bbec50ed6215e00a0000641002c014b8ab895d80159dbc4f9d5aadb5fd8cd66608c1af68c3621821c2b7bb20b4d83e02028002e2ae25caaeec245d59ced58d170ab55b6b35b0, 0x800c95ddc55ca1607e8142e17f8f5d78ab35992bd8a616c1f01014000be576dd5b42c2d2b8001dac694e5a11863aeb8d8d5da7ac001706323b6ad2ceac156c4b2ef2e0002bc559acc5c2c55a15da5c00031062981cb8000, 0x64aef568fb4ae4fb57227c3b8cb0f61f5620030109dd5a023792a9da2df14680378161051dc314f62ae2b075cb5e0f9b1a61cb26c6d9d5d0576b65fc5e295c005e9bd0c18f5800616c1f01170000b6abf6076401600002b, 0xc55b49bd27c57a544c3d0d2689151ec1f68fb3a728ff2c116c7d0fa0018309db9f741b474fba210d83b1337a6cd89c9cb065182a12a34783e94b4d13f316cda5018730e000a88c583e5440023f574a1e86abd0000aeea840, 0x381839d2e263a2a776937a14a8587f8000577f8192bbaf05c2e65cbacd5640a5c300380aeadfc5d0c4d78d7e3d6bec72570bdb7a9832ca5638309db66d3f89cb58e273eb0dd13a06a3a8368886381839d2e26c644e51b2b2, 0x8903e8005fe064aeebc17005610000dcbb983e969b0ab0963972db01ffab47dbdf7344f8046e668cc9776eaf71e44b526ee1d0409b66bb70d8c9c43610acccb5ebc46c61b07d000c184edb369f73eb0dd13a06a3a8368886, 0x5f2bb6eade93d6b4d83584bc57b9853137533e6c756bd5bb347dee6669ab8ebace27c8270e8457c3abc3ae1ed8e0df0fe20132e19a7b2cc65a29a36aaddae20896ee140409b0856664df75eb234087f9209849c4f345a92b, 0x80006c255b30eb4d8dd8686b808c38005bcb2ac1987000006acc4b5e2b4eea9340000ac20032576006ff0fa6323b58d55ab10b9567584adcb4eeadfc5f2eaac6b066057887d000bfc0ac20032576006bc559acc5c07d29c, 0x3ae114fd4364a8000bc8ee2d6389d89078308f40002b30e8f6e5dcc63661c0004047b56ac42ce47a000195c35760502c5fe61cc7c7d02b080c6e9a5ca60ebc70158d3ccb953d58ebd0bf91e80006570d5d8140b03eaff02b, 0xd7aac400032b86aec0a0581f57f81580153895169bdbb09596bbd58bd2c11b15e21d861c00032b86aec0a0581f57f815840002c7c9a18753895169b1d7b7596ac5e85f2bfac6d8e5ca4d000602baabe51e8fb5a0f7d04aa9, 0xb86b4d8ed84acb5de22aff609636f49ebbdc4b172ba99f3622c76ad1f7b999a1d76364f9509efb99abd5c931d8e4a01bb4f6593bda36aadda564896ee140cb88490e56317126ab1001adc046af72fb1f196cc71026430386, 0x9e8c8e631fe30898d588c430e001f0a042c6f355880006570d5d8140b03e800934ad8ac6acc4b59561aceae82680009a56c30e0cae1abb0281607d5fe05610000ab1c0575578b0776b4d1c7435562002e5dcc636bc4002bb, 0xbfc3e800ad3acabfef4c4baef6118e82b08061e22b045e3636f712c5caea67cd88d5bb347dee6669ab8eb93e542ae70e9ef263abc3ae1ed8e0df0fe20132e19a7b2c9df8cb45346d55bb4acb882242819734a6c215844289, 0x896bfef4987ad8d6172aceb4b569d4cf962bab47dee6669abaf413ec3babc3ae1ed8f87f1009970cd3f1968a68dbb5c41121d03f02b38cd7a1787d0005ca220363c3718002c458e62abfaf43580000cae1abb0281609a5fc, 0x132e19a7b9668cc97556edc6444b770a01d03e1c43610adaf5b8b63470a243638c89e2601ca20bc74a49882080a61c00588b1ccc58cd345fd636e56025f375d78b072680000a040064aeee18010b17f87d134bf8b4ec2565, 0x30f5b567588662c669a58db94be6ebaf162e9eaf41870000ac7d15dab6102b62e0acc0c95dd7102970c9a2ce30fbc4f9ae6baebc53d1870015b1703212bb599671f3ab55fd8cadac10e175680327c023731d7d5e7bf63837]
private def sub_c_0_4 : List Nat := [0x70383a0000059cb8ab6b9d00156ac42ce5c556ef43165b55f9cb8006323b58d55ab117cd672e2ac156ef7b116b00007d01405610000d662bb56cc3b3463356ac42ce30e002b2d9d594cd00002b1f4576ad840ad8b8190d66, 0xf00020036b007abf63b4f68c43c3c078000f86d7dc36d7a907d803d56d3dcb2a157275f57eee64baab76e323de4c41b909140e21964ef6c2158accf4664cb90224b7f6f2c3c078001a103c078001ab77993b6cda7dbf632, 0xda3839d2e262727454eed26f4cdd0b0b201a9b3163e24428dc9745089a3a485000d0203406800d0e6588500060e7dc3c13ed5b8309db66d3f89dbf3a2703b4707626272de99b34ec204f4cf33552ccdc8534721e92127c5c, 0x68f2314990a001b420036b006d1b57b4fd8e5680030460b7a2c6ae0258e76c7394b861e08910a800dac01b46d5ed3f6390a001634739126084fb56e0c276d9b4fe272d64036e911c52df9d1420196e8dc095a69c42843882, 0x576100158fa6b0cd182305b86e5d8ddca5d156dceb31b1ab82bf2dabd04b2c755ea68d8aebb07c04b4c85078ae44487395a27dab70613b6cda7f1396b201b7488b7e745081c0b4eda383b13139da4de99ba161644fccd969, 0x71017920b611013d1df2044183785ace857055699c70256d6000559002cd225ae8595618cb00030e3e80a02b0800c95ddc3002d619a305608e5d8dd5bb94ba2af39d6636357057e5b442ae65e31d8428006d030e0040a032, 0x56102c458e61580aeaaf9baec1ee6358afc15170311b60d60006d04ab63ac430ab86b694d5b0c104b1c2eadd9a3ec0193e542aa7731d7d5ef84ad1ef3f40df6391220daef774f1658e19a7b9619a567556edc64ccb5e8a0, 0x73b6c2ad57f608c196d29ac10e175680327db98ebeaf2b47bc1bec72243a35deee70cd3dcb10264baab76e32140e21b08566faccb5eb710bc9054006c8a2f111003db494a4ed81b806d600001430e428cb559064aeebc0fa, 0xbaec1c00d845955820036b1f695f55aa155275f579ef06e7eb63a186593c44cb8669ee594f346c6441b770cd665af591a412f74cca842611c2f21b3e20002594d2da72e0036801430e428cb0fa0800c95ddc36b0b95672e2, 0xc184edb369fc4e5adbf3a2703b4707626272ccf1537a66c19da761033ccd54b26866f178810db68e78ddf2416909c81e4912f04b9f1000da00c95d90aaf0050c399608170c7d35805756dcbdb05cb622c730ac05566eaaf9, 0x2238a5bf3a284632dc0b4e2cc21c33ed1c1d8989cb7a66e2c8c993fc58f720fa2c44207c5444d2f029065800da00c95d90aaf0050c399608170c7d35805756dcbdb05cb622c730ac05566eaaf9baec1eb0584002f889f6ad, 0xda00cae1abb0800ac0a0fa30e42aac9966b1612b055b72f6c172d88b1cc2b015d55f375df1112197001b5a5768dabda7ec7028003685b01ce4495dd7860f5657cae5b116398500159570c9f6adc184edb369fc4e5add8907, 0xd9a3ecebeae27ca85049ef08b874ad075c3c44b5dea4c3f881c334fc65a2b556ed710281b08566fadc4ff27598898c6218356210000014ab2be97c5d5bb759975801b0956d69dd76aeed976b18bd00c8005db07cd8815800, 0xacdf5996bd4087f99185e24c610403cd77c428898de35280df3d727f872c383e52260003a9fe7ee428000011a0b6abf57d6403e8005595f4be2edd665d6004683b65db7a2f7040bd378d8c0cb001b417d2f8bb6ea67cead, 0x2b41d757ea4ddc0dda79b6581aa8f89ed19aafe79987001b42acafa5f176eb32ebaf17baf42f4626c62bf56bbd2ea67cead1f7b98ebeae27d874ad3e10ebabf0f11220daef52037c3f881c334f6598cb456aaddae2050361, 0x2a2a750b1f183a4fccf347646a5946629a922b8006d01bd395293293e2003684002b4daf520fb006d3dcb2a153675d92eaaddb8c8f79fd140e227705636c003682ce002b4c68570972ea67cead1f7b98eb93e5427bcfebf5, 0xbaeb4c15800da000468578acc6580a5595f4be015dd5b1ebad8503297232eebdcc5a63e889b05ad75c189d6d59d698c39b627dab45760c276d9b1396b1c43ff6e0f56fcb0dd13816a3a8368e0e3818989c9d174b8ab6937a, 0x5600468014bc4c6ac32f8b1ac39abae262d7a2bf2ef064000008d0029566b32fa5d6be2c7ddbbaa0aee1cb9b080c969d9fbaed5ddb2ed5c57a0158000295657d2f8bab63eb32eb32c004685780562bacfd67bc4b3976d84, 0x745003166106922e1c0a52050c8c4f09fc1cd1e729116f44e53bb3766b214b2832001611c02e615c544004211ed9c1a00ae0000046858459567ec7d60ab6b94192e6da6012b8b625db7cec6b026aeb8988def064002cfae5, 0x27826d2eb6713600368001c184edb5b66d3f89cceb7e745003166106922e1c0a52050c8c4f09fc1cd1c88b7a272cd59b9666ce27c006d0002342c22caace0ac0a0325f5578a8de26356196860c276dadb369fc4e674bcb7e, 0x43627c006d013644b56ebbd48e189f6ab1e6be000eaf69ee590c6ee64bbb7191437111102b22dd7a27c0009fd5ad189f09bd5ed3f6389b001b404fc3ad5a4f9a30cc69667b66801da3ba1986a76f925c05631d65ba993b89, 0x5cab4e18dd5ae2be18158d2ca00000aca0563400a31ab0cbe01458fbaeb958758d13e0036809b22427db5b66d3e6760062cc200a191828001b404d8f3225ab766eab27daef5238613fb45982c5d4edf318eb2d7ca570db89, 0xdcdabcad3e1d8e448798ded76e19a7b9664bbb7193880acccb5ebb80bc1cc4f800acf67c158011a0052c22ca06427ef11655f40a2af58cb0cc2569ad2b1ab96e2187afcd756d2f7bfa0c8002e15bf7f4c3800028006c7dd7, 0x13f89db369f276e89bf381c1c4e4b2b36222cd7066d1c4cde8596d242c5a406b6768e034006d013f8309db7e703b474fba2c1d899bd3663a389c9cb6b800beb0813d33c2c94b33768e3cc6f230888594006d05f5ab40193e, 0x6e4a30fe2070cd3f1968ad55bb5c40a06c2159beebd3687f916b6f9dcafd5253f2ca0019a2e4595636ac2fd5e57f04f80002967eb383259d63c06832001b404f93b6cda7f13b7e744e07071392cacd88900d66e034006d0, 0x5493b981000ad8c14008d0afc095b15e3436003680010560c98cb346363400a2fa01b57ab956d5eec56bf56c60b7b84fdb3b0d2e5795c3bf8b69aeafdbd3635d4cf95cbab47dee63afab89f2a13df874ad6afc3c44b5dea4, 0xb94be2b6b15ad80059a2fdb1ab965c92c60b7bae18d0afcb6ab955ea68d76f4ba99f2097568fbdcc75f575cc27ca84f7e1d5724c4ad6afc3c44b5dea406e4a30fb8669fbba77e32d55bb55f8cd7102835eb6145adf69f9fe, 0x7c3abcf7931225aef5210f06f3bc3c38669ee5b770cd57faab76e321e0ccb5e8a071017916cf34967b5dfaa316aa8c000fbd5ab4c942bf7f915a9f9ad1e8a9151ce6350a8c00685c146b4d6800da0596c78140560c98db19, 0x1b41b5c00d3e4edd137e70383b1362ac4ed989ced1c18be0009129ca43d9b25245a93da7613a5d4d6253351b03c1e5bc70a0140006d0002b4eb63345fac16e18d0afcb6ab6af2ae4be2af6ad1f600c9f2a1573b98eb95a, 0xb1f2e6e18d0028be2af56d62b5b182dee437732ebd725fb634962e5604a8f0613b6d6d9b4fe272d6389bf2c3745001c0b51d41b47071c0c4c4e4e8ba5666de94e8820a0cdccf13f66c44459335c585f11ba213191407498c, 0xc1c703131393a2e9599ed26f4a74412160a0cdcb499e27e66d9b347164a4e46050000004680140560c98db192cb7297c55eb1f2e6e1b34a695b58ad6c60b7b90ddd7b98c1cc6602318003681650560c98dd34002c659a5ca, 0xd7ad8516b7da7e7f9534ee0a0003682f80a1ab47d80327ca855cee63ae569f0eaf3de4c41b9121bdaef5210f9dee19a7b96ddc33776e321e0ccb5ebb877e17838050001b430613b6d6d9b4fe276fcb0dd1400702d47506d1, 0x318b3ad30011a005015832636c66e52f8abd70d9a534afd5b16d305bd086eebdcc60ec3b0158d258142f4ba99f3ab47dee63afab89f2a15727bc98e1d2b5abf0f112d77a9094037c3ee19a7eee9df8cb556ed19aafdc40a0, 0x20ac19319668c6c680142cb63ee54b95f170eaf05062a1c2ebb57bdeba9c2de85a03e8280000560c8283150023400a31b632596e52f8abd63e5cdc36694d0385cc4a8ba969de81f41c00027a62f7a038000da0596c7cb9, 0xa1612add68594bead9d86abc0a2b6af762abcac05fcad8b4d82afd6bad5ef7373b87751a6ead1f61f49f2c568cc9776eafdcc44879ebbd48db10c386ddd8c9c4056665af42f22d0e71106bbc78ac08c11800d0808c11800, 0x6d700313b66c20678282680e014000296636a28c8c960e00034396f0a0003680015a18309db6b6cda7f139791dcdf9d1400703b4707626272ccf1537a0ce1c91434ec20cd4590db7700c8006d005600468014064c658db34, 0x6faccb5e9b440ac8db798e53cb04922297a74d497ab8541656781f4012003683196357cf0613b6cda7f13b7e744e0768e0ec4c4e51fb7a0a0cd8890b21ce4119be2c27e88629050001b430613b6fce0768e9f74583b1337a, 0x1845d273cab342308006d00475b18356e608004685845956a1710145ef5a015b34632c6af9aebabc0caeab09b1a14195eadd9a3ec0493e413b98ebeaf71e1141bec7430cb04cb8669ee59a3325d55bb719112140e21b0856, 0x27db36c7dd75a77552b8e30d4eb4b60d7001b435693e1f76118cb1abe757800ac568cc97556eddcc75f57912d77a93770a06d80dd0c3861e18c9963886c2159beb32d7a6bcda2056468b5b798e888a79609432927ce130a8, 0x11bcb69d78a68c34e2d6e2cb66d655c42de482f7303c06a355489d14e630006d16f9ab4046f24c6a850e0362de00073dbb5cb67ede3032ca0035680858baf09f6cd1c65b0353ad1ce00001bc0b0828eb1ad8d5a02162ebc, 0x628eb1bc0b084810ddecbdcbeec86035945bd87b1eb88594b28003187dc6b80378161051d635b1b45be6ad011bc983303ae359b01b1b61aa355489d5f6c1cb2da159429ee221b0007dc6b80378161051d635b1b45be6ad, 0x5b02598418c2cb5ceb715d62209d0da544af72d75d5961ac5afc8270007dd83b10bf695c001f74a978983a5400180efdb0f6217892a000630c3efd21b0007df68b7cd5a0237929b4f68d57ddfb04e8650d50e04e000fb8d7, 0xb8839cc600004e164018a3ac6f02c26d16f9ab4046f23ee59583a86864ae6c802c59570ee20e72ca000fb8271ae00c51d6378161368b7cd5a0237958abe6b2987e035a6a355489db7429c73dc42ca0006b80378161051d63, 0x11bc873dc34d16c131aa14395cd702e506d5fac72da5d77a01b0005f8c22ce26800009c2c8d700628eb1bc0b09b45be6ad011bc943432572632cd8e7b8ab96d831b61ac6ac6daf59356ab3aeb4a800001bc0b08b28165c3, 0xb0828eb1d9b595712cc92004eb62acd665d0952f55e02de95000027006f02c20a3ac6b60aea54b157cd6531bab20daccdc45d16a0905e0bd45bc1b000006f02c20a3ac6b601395d4a97cd8dd591aec3d8c58a2cbb45be6ad, 0xd5a02379059b92a1a192b93180b05b804c8b91f240066215bd3da351920d80000378161051ed16f9ab4046f2ac635c138592ca0dab72681cf66d655c44c6a850e2546377cd43432573424138001ae59401836adc9a073bc0, 0x6c2586bada50b5b977120bdd7b0b783600000de06ad27c0235e6cd58a09c548a3bb8beaec83612d612e18041cf711652e4b0ec6c6bdada88b246b80014757368b7cd5a02379286864c42b7a7b46a3246b80078028f68b7c, 0x864324648001460dac86ad27c0235e6cd58a09c54ddc006f02c2285add60d771205a77baf62fb3ef809840e7001ab49f008d79b35628a914766073ddcb54bb8905ee1ae0035693e011af366ac504e2a451ddc5f5765e0003, 0x1b418cb1abe7ab76693e71e3086610169663413eaf69fb1c1b00078028c01ead010b175e13ed9a09c54ddc5f57641b598ce0d012c0c9b006497bd56afe09c0002706c35c51d8ada2df356808de4a6d3da3519c39c2ca86, 0x47e563156d26f4a1c54e2c164a599b3476f2d38cf22d3c6cd59b9786903c06d834770024006d06d70034f93b744df9c0e0ec4d8ab13b66272b0da8ea0381b470613d4a4cd996b479ca444f133766adbcbe2734505e00b8a9, 0xbce37d79596b2a4b064800bda3fdae5e3972b9ae62f787179ecb2f225965461000da00ac00823ad8c119a3196357cd835ed028bac68584ad15b97b809baeb4e18e02baa0db0613b6d6d9b4fe276fce8a00381da383b13139, 0x45b5ae222c153cb406f1499cf0986280900163eeab09b1a4b26b1f67e73501a8d7001b40ad1127c20357b8f30e779ddc24d16b4d673ab719c003686ad27c00f57ec769fbb4eb8fbbdad72f1cb95cca6cfedc3b98fc17b8c4, 0x632c6af9b06bda3400a2ebabc024616add9a00c9f6e63afabcad3e106fb1c896bbddccb1c334f72cc97556edc64281c43610acdf5996bd6e26d1023230bca01b798e1921f9c7a05188f38958ceb1f2e6e19ef4c635d790f0, 0xc64e202b3616fa75c7decd668c658d5f3bda1f8620c2b872e6c7dc4b72b916558dad6c256f0ce50a35c00682bf95b963dbe192b7aff5e95f6338005c0b54bec648005b5821889eb5367f5f80c2001b40158010475b182334, 0x665af5b89b4408c8c2f13a388a01b798e1aed72f1cb95cca6cfedc3b98fc1509ef01a3cc398c498a7cddc1631be6e0738b58dd658d4a035cb2f6724de56e35c003834c239c006d0d5a4f8ad003d5fb1da7eaa140c9776b96, 0xc4ed989c8b252ccd9a3b4ec264f4cf23066acde970f029506473800da0024158010475b182334634c65835ed1a005175d5eafdab7668fb0064fb731d7d5e569f0837d8e44b5db2c70cd3dcb325d55bb7190a0710d842b37d, 0x1fedf961ba26b978dc0b51d412e5736d1c1c702e1dccc4c745d296b1c40361c6d26f4a74f9d9642c4b172d951cf8b120252442d1e72c524ee2a049d109b67606b800da18309db7e703b474fba2c1d899bd2c36a3a80e03a5, 0xda039f5693e0d4e3f668cc20238da598d2d8eb490000da18309db66d3edf961ba2702d47506d1c1c7031323f43ae976937a574a8943a64a1239c006d005600411d6c608cd18cb1abe6c1af68d0028baeaf0d7c184edb369f, 0xd448162b4664baab76ee63afabc896bbd48281b6037416861c3632658e21b08566facc9b89af368814fa323500dbcc729e7a34d4af96c292312f22192cb37a8a9a805f2b5e71a10120000d9333b6f54b2800d8c938a4800, 0x19d63584b34ab0ba4c600001208c158011a0052c256e5dd58017ad3bab7f174b1266835c005d76ae0bc006d00460ac008d0afd5b1823066697b58cb1abe60246bd84ad15b965311b518216d5c31cecaf56ecd1f64fa13b8f, 0x23410e5c30b17f8048230577a510afbc04bfd9a5e76248d400571bdac11108001ae08c158011a00525cd8f5dcbe80698c0b17faf4a1cc056f8672ca8248700031d5fe79ac6da86a08700058f5f4bb868004b896e5722ca, 0x234183571b87ab49f3e16363ef66ea76d9b98ebeafc65b1dc438ddde265c33610b6348890a0665af5b8b7d0bc810f78fc0eee1c6f0b51abbc4f9b8cb62e3d0287e7ef39c621a83fa7d95c8c54c6fcd0983537b34c2d800, 0x6336c59183765863804b12d54c94503616fa6d1b7b713884eae1aa13de0befe2d357f0dab59fa5fc7dd009ac8ef2fb729ac000cd2e52e937a003686ad27c0241182b028c586ba1c46abbac785b00656b76ea469e16c006d0, 0x1bc357789bd635730d62e0643695e1def3fc1a5063f80d2003680011a1ab49f02302816c4e15a007a91cb63269fbb5c40d2664f8757ee6225aedc36bd0bce1c6f6f13aebb8159bd635730228fb412d725cb061f81dc6ab8c, 0x6423557d00db2d5fd782dac1016c000011a0884deb1abc77317355edb0354006d0d5a4f8118140b62700195ad48d3f76eafdcc44b5db8672d8c9c40d2d7a17b550a06c2df5023326b92e5f0809056004682ee60c3f1c3877, 0xda0c1b0613b6fce0768e9f74583b1337a586d47501c074b89db31392258a45933727e621a3c1c504306a38c100016c048230560511ab16138d706acb95c0bea1c5960d200004823056004680140b6271ae4b9b861a51aae0, 0x14208c0001405608c0485b0d2bbac78c113835d8b009001b418360c276df9c0ed1d3ee8b076266f5b4961b51d40701d2e276cc4e5b5c003a2a750b3a997370cb58e2182cdb09e1027a6794b33768e3f11dc1ca6253460800, 0xa0b44050a71067425f69b8142003412971420031360c276e7dd06d16f4dadb3632667a5dd2ac36a3b495da9d3a32e43486900194f32975cf99f76ce7eb139fc4523f574a1e82869000e0d2985b001a15c19b505600343383, 0x364dad99e9774ab0da89221142855d589b412ec50800c4d8309db9f741b45bd2bbda4da48b641142048ea1d1145465388337ccfb4608a1001a14e38c1001907298a23710c0770c1390b1851000c1982c470a41dd33c60800, 0xc4d8309db9f741b45bd6d26cc488450690de8fd438a11420031360c276e7dd06d16f4dadb3632667a5dd2ac36a3b489108a22caec50aa24c92e684d195749c6ad8a1000d9b1962665f8ab6960c276e7dd06d16f4705d1139, 0x45635dfb1ea05a000ec0164570046b800c644fb56e26da40b415b2fc558309db9f741b45bd1c122c2840b22b7cc2880012211445b20e53c184edb362673fb49d06d16f428411a1605616c1686f47ea1e8c8a4066ecc50800, 0x5616c16813420877009d51ae28a170ee11c290a6cd558c08c0060929a534006889585340011937469a308a20018c89f6adc4db4816e410b64edd132f2726c999e9774ab0da8b9f7404595de536d3425510a237469a8c816, 0xc146802d80027dab5b31221141bd1f93b586d4713333d2ee955d6d2c18e7dd06d16f4a1c11b2fc547048b2bbc8394c09a1043a756828d7099440dd271066fb5f30c105a0031913ed5a4edcfba0da389b0611657790729823, 0x3824373f11644605915c13a0b44c260384f8fd9f505b098003420380700001693ed5ad989108a0de8fc9dac36a389999e9774aaeb6960c73ee8368b7a50e08d97e2a38245b298a102c76115c13a0a131f33f60b60b400685, 0x6f4e89b332f2726c999e9774ab0da8ed22442288b6530de8fd5d2870460b4dd1a6099442858123a8aa828bf60460032982d34d994e593ed5ad989108a0de8fc9dac36a389999e9774aaeb6960c73ee8368b7a50e08d97e2a, 0x616fec2600024422b20e654ff96886e7e22caef29be197281260b8f0cc8143f58f1897fcfbe5b2149814da7b5cc7f6cda633df3155082d0004fb56e0c277899cfed2741b45bd02342c1a41180027dab71360c276e7dd06d1, 0xb20a44349f7c044b4260005a6c2dfd8690019949108a71e45886e7e7e61b5fb89162215320e53412bbef7ce049643c62bbb78416c2d800d0c34c2d80024422837a0522caef20e65ca67ec22d6358c30ec82913ee4b7012d3, 0x3507f8edcad05628688cb437428800682394284001221141bd02b8f22d9042ad63b207edf89ef7fa18400684d041842d80024422837a0571f99486e7e22caef20e532155b988854098fcc36bf73fb5d9302c64241a86185b, 0xc64d9b56808661abf63ecc132e1b48361740e7f5761dc3d883456cbc478882b346d54281beeed1b20b54c12dc8216c30ac6b2199486e7e22c3c9a0671ce612d48e024cc500fa1280244884506f40ae3cd7e5302cfc436c02, 0x73fabb0ee1ec41a2b57ec7d99b2c4cb86d20d8711e22d544884505668c281beeed1b20b437a0571e6bf3290dcfc45879340ce39cc25e41ca6a609686158d64148e024cc4a0a01f4144ff4fd9d934d2ae5a0a10c20015d823, 0xd5fb1f66099740e7f5761dc3d883456cb70da41b0e23c44159a30d90c21155d85b025aa89108a140df77682d0de815c79afcca4373f1167fa05836c023507f8edcad0574468aa6b0560015d85b02408f19366d5a021983a0, 0x81b3247956c0342993796a3084840900019f28490800d8c0680d000b216f53820908a16e81cc345c068f53ff03400067c241e400340e8524234c006857066f860800d110f451000d0b828d18a100194c11e326cdab404330, 0x413995732bb0b60489108a0de815c7b71528dbd96332224c8d95e414ff96886e7e0567d0f788c14363c61daa25a1d4ff1f7cb6a476aaefc0684987883216c7981ce078a28ab3d9fbd03155aa833563046982e596b8d6fbc2, 0xde815c7837d7ad8c8b2bbc839972984c0b6185730450252edf8d767fab18fa5aa02400329823c64d9b56808661abf63ecc132e81cfeaec3b87b1068ad96e1b48361c478882b3461b3aab5eb63140df41beed05a13030845, 0xb6152c82da543822763185ee316c43b70622e8524c40aa003051e9098003051ee0560034360a11206800023c64d9b56808660e81cfeaec3b87b1068ad5fb1f666cb132e1b48361c4788b55122114159a30a06fbbb46c82d, 0x70d87765e90c3cd8710623d158882b6aaddad1b5eb63140365b8b7d05a1bdc7a050240681584c0ab58d736d5aed9243a9fe3ef0089686ab1e0480005524422837a0571e4595de41ccb94e5d9fb7e35babb3fd622a6d731fd, 0xacd5b00d3a9973696e2ae50340036869f276e89bf381c1c048048140036104e56062c30c17b1a61cb4f015d560eba57c059b3b6347392c03400329e65c82aec2210d2459f845023c64d9b56808660e8357b9fd8fabb66099, 0xb080057d2f8ab77555ead30b36c017b2a5c57a016800abd5817d02b001b400d69f276e89bf381c1c048048017532e6f75a6bd8b95675a5de35b582ae6b496416ec31ad608c006d0d3e4edd137e70383809009028bb983571, 0xda0026e2ae5029a7c9dba26fce07070120460aec201ab437b816d59b1b6598d0eb5cf642ad83263761b7202d001b430613b6fce0768e9f74583b1337ada406af727c586d47501c074aac9b3236013686e2ae50280481182b, 0x3402400dc55ca0b4265715cd0c6c802d001b4004dc5d3e4edd137e70383809584c19b471337ada4b0da8ea0380e95b33050883933b0f6bd8b2425b4046cac93e59d29c3f573abdab6130000090030c6c82e65db57822000, 0x996357c05500161ac630b0980007edaf05a0036869f276e89bf381c1c049aa0e762016411800da1a7c9dba26fce07070120120500081a0476101582d69b7baf62e68636400d000da00534f93b744df9c0e0e02408c15d84, 0x2c00e000609a40224006090c21840068896018400304ab2c6acedc5258b8964d8d3e63ad8032abfa158006d0d3e4edd137e703838095840355ceb456e2ba1100a02b01230ed4ae55c55b6f42c90460b44b2ef621642bc0eb, 0x1b434f93b744df9c0e0e0255cf136d2c4ed989c9b26d7003060383b406d18bfa1127a93ccc50360036869f276e89bf381c1c04ab9d84c4edae00626c55b4b066d16f4706841bb0709e430bea112724c7a48d26cf9a3911, 0xd3e4edd137e7038380902b0135cc61859dba402c2568adc5742236b003003133330cfb4b13b66272b0da8e0cb216fcbc8ee065096ea81b55ca941c0894d69e6a581b0018268f089001b434f93b744df9c0e0e4468c69b838, 0x70ab8b04038001b400d60c276df9c0ed1d3ee8b076266f5b4961b51d40701d28126cc0240a001b095a2b7573056574618555d6c12acb166355face85643aa89320e75b608c2cddd4af821712f7036b4d83e0203600368014, 0xda1a7c9dba26fce07070120120680dcb9b8ab3b78844b1568461b91ae2068006d0d3e4edd137e7038380901b0132e6e2ace3e789b6960cda2de90b2c36a3a80e03a553ad98e881a003b781c5febd29e8b85edacb0c422000, 0x6e58c54b27771297147c859345842a800c5ae7b55912675a2c880444a3abda2e2e3c04f7516b1d4ad4b598440018b5cf33ad16cadaf05fd22110ae36a016cb54deafc387f4f22089fa1100005c578110005a8b7cbfc0d800, 0xbfae1a28b00be00316b9e27dabdd3625d458b82fb886c2d456180bd22e19b8326d4827b4ab5325470db205f0002cf4a9c6386d902f800c5ae789f251d5e7835105dc5cd318eafac64949ce1b1134d4ccf17f65acedc9b61, 0xb54d40250b10b355d7359ab2166d7dafa3eec23015b9616bfeb2e765915658da46af260b16b2b73c8389f00ed56d0822346d2bae19cecc4a3abf176e83c1a475105d0aade1b0ba36d1ad30b39b27826b1885f6a786007000, 0x94003680090280049de9f6fce89c0e0e02406ac7dc05f557aac8ebb1a1117704a5c76f969d84752036f75ec3e6bfc61970b3a068005c0b3f6a58dd346336d583e6aacb8096984a001702d501b5c603ae284400168171ae4, 0x888120faa071a501f5eb710e6899403b8a2a0b8240000120058eb0ec0562967a9c1d61540000902963ee02faab212ad50444e9636af0eb0940000a58f5f556404dc00032ed7755e1d612ac6ae3b7cb4ec200dacec6d8cdb3, 0x900036801a1f6006ac809094156c6ae5b8b2e6b431bb68c6ab715db3ec12b2ad3c04aa567adb0a9ab49f06a028bdcab427c10c402cb8f240b15a36aaddbb98ebeaf225aef520f3140db0f99fa416861c36eec6436a80b88, 0x5f4be2eaad3ac35625cb0b8ba120006d009406b5693e1f60240a001ab2156c6ae5b8b2e6b456e636576da59f634c12b2ad3c04b3c245d560e7cc2c92058ad1b76ee6d5e44b5dea46d8861c36eec643c0a1b8888834916ebd, 0xab34b98d124812278002052621644d000b095965cb04b8ae744600003402424590147ab49f6afd8ee580904a028be97c6d876c0bc2e85f5d6bb6d4de85c40bc005662bac6ae505f00168461b91ae21740004a01205000848, 0xabce46ac85d634d5ceb8451f68241bee669faab76e32710c95a30a01a4d85be9b46de265c36bd65812995814003562e5586430a7960b1b135b911309e4421582b8223e93a6980b928a2fca60a20ac00067c1e14400356b2b, 0x63415ab8d6c2bab998bae06435a2f0de8c112e574d960bebc01780005f56404848b2006851ead27dabf63b960255782eb1a6ae1280a08c0656182b2f7bdeb6d7812cb2c158006d0012122c801a147ab49f6afd8ee580902f, 0x5d3714762ceace2c4005596355b18b801ab16182b5fe0aab4ec6dfc5b81580056c05e0519085fbd0bb82b000da1ab49f0fbccaaec86812cfcdb03eeed0900002501ad5a4f80481409164051eafd8ee580902fab3579ab85d, 0x60d56425009002156c6ae5b8b6a65cd848622b82a800abd56425009028006b8d6c186c6858d900ab63572ae0b8b2e6c24315a615ad4dfc5d2b72ce856001566af009ae230d8d56c62e0bc2501a028005730565a1612b2cb9, 0x2bab6d835efb52b88460005a6c2eac0560015641784a0135782b3060ab641ab8b1b436a58d2e21195b4192c9b0c154000090ab6401785660d57aacae660a3dab95ecae19d9a003215c12ee294e592b9ece94816200017856, 0xbd16a57108c0000500d04a05e1202aafa5f1756ed80900230c2b5906ae23046000034128178480aa0517d2f8bb6ed9730091197146185f5c4c1af408c0000500d04a05e1202aafa5f1756ed8090032e6c255b5a7641abae6, 0x15a2adaec0900023adbbaf0c3817800b156854e2e65db5c40d0000120055d92d59e7dc0a0000020500481a0940bc240555f4be2ea88c5a615ab0c5d9720240002f0341282408cae2c180a0555f4be2ed809b20d5ddb2ed, 0xda18309db66d3edf961ba2702d47506d1c1c7031321d48ee976937a544af93228ea142300001a0124b017dffb08156d28ad5f8576b70550017fc243080956c02a800094c6d826e40940018db1aacb677722ebab56696484a, 0x1f0db1c3632710349996bd7861784c12a0000050c0fb01ea6d1ca9ea62484006d0225668792e51d0c6c830807884400055ab34b247900027cbeaee3f13f702c76000da02335693e1021ab668cc1c6421a596c32aeb858800, 0x2bac218dd6edc8bf2ee8f82428e22313c1a94c4b694c144484006d0d5a4fb76b4658babf73112d77a91c30fb6d98c9c40d2d7a1784c6ee1f0ccb550a02553c05cbc3278003686ad27c3ed62b46ddbb9b57912d77a93770e8, 0xb52500ffcee2800002e2b028000368112636418403c4278000049a2b095c490921001b42b331a003ab49f2c5d5e75c1bee6d55bb47db6cc64e2192b46140349b0b7d368dbd4f112664c8f5dea470daf596218263bb95c809, 0xd420458ac568cc97556eddcc75f57912d77a905036c06e4c50c386c64cb1c43611a4df5996bd3687d1053230bcdbd4f0ecac972888121094bae99ee4044c3ca02e52db6a5e90ae32a6cc62110001b406913c80c2e4744f3, 0x60e166bc53471c7cebd0e724012b722fa38bab562b46adc4fb736af225aef526ee1b43f3556ed430e19cb4461418c9c40d2665af5b885e44c9d5c3d1105c128006d00341302acb9b080042b00911868995eadd9a3ec9f2b9, 0xdcc75f5783708bb1d9609970cd3dcb34664baab76e322243f0503886c2349beb32d7adc4da1f4134c8c2f13a4eb3683ba8b1885b0c8c771d0e30a68002589a2dd940000b9976d712200036801a09802400855973610881f7, 0x990534005666355618704c01217ee55e9636500a6d5ab10b24a0000da01318d558637b90a6e0c276d9b4f8e76fcb0dd1059702d4750307da3838e01f7c4c875d2a4757db49bd2a24c8a3a8514d001b418db1ad5bb345193e, 0x2b80036811076c06826009acd5b18d558280be97ab8a8547deffafcbdd69d81d8e592233568fb1464fb731d7d5e0dca6ec7658b01a795968daa8890fc1d028197077718500001f329a5340043bde230d38045412ae498a86]
private def sub_c_0_5 : List Nat := [0x118ded95eadd9a3ec5193e412ae7731d7d5e2041b845263b1d0c32c9ead3dcb29e68cc97556edc65383770a07107b466b61816df4921f43425727497050c516390c432a15800147233294b8000412116644e0374684ea4a5, 0x26f5b8955ee130bf0ff1f7b74c1cfa0596b445c0004a53845c2500003413004910280572e292cb4e0beff8ad22f612d82c963759ead2eb22e0008804c9736102b1f760f0aabc5345d7b90ae000da12e6c204c002158049a2, 0xaf4fc4fdb07262ff4fb87b414ff8a0000da01297caf8b35ab49f6ed68cb1757ee6225aef523861f6db3193881a5af42f06c3ae0df55325140d85be9b46decc8742e50340240093cab4b3ac22d31e48614f440b3aba2b895d, 0xbb85025c938ab65700001a0120beff8ad091694a0000da1ab49f0fb094be57c59a5cb7700d00958ad1b556eddcc75f57912d77a905036c70d8c9c43611a4df75e85e0d845ca002fbfe2b4245a522e0035693e6572e4fa55b, 0xbb96697291705e5025cb95ab60bc001170340241788c1ce7dc2cb0705e000252f95f16697281a0121541782d6100bc0004a5f2be2cd2e50340248b95c2ea1541782d61045c000b12407dc2cb072ea0008b84a5f2be2cd2e5, 0xc4cccf68e276cd831d787b08d3949fbe37b215423000d0e5882a800052ee5e40d808c0036860c276df9c0ed1d3ee8b076266f4b0da8ea0380dae00366052d1d4b046c59841a4b6f3c40a40022b5549c68604a0001297c2f9, 0x2f23baf7303b1cb24230520f68bf162964ecd1eaa13f1a4cdc23000da18309db7e703b474fba2c1d899bd2c36a3a80e03a5c4ed989cafaa189db162529cb5019b95e0f60002e0520a4003680296d70034f93b744df9c0e0e, 0x19a655b0b326fac8d0517e0f7771f89fb7a81ec0000953844022dee8fcc0c3d800da0025839f7bff6117d001c184edb5b66d3f89c806dd6fcb0dd1400702d47506d1c1c7031313948ee9599ed26f4af833a8e095772ed110, 0xc64dbc896ee1f8281c415964633472b2e6e2d875e8776fa87de1a0a3f713c188ec47147cbdddd26a0780f0003ba079e981e001b4004ead27c20766afa6f9b47736afd8e0dda7b96658b01a36aaddb8c8ac912ddc28062388, 0x1477b8ebb0329b6396481e001b435693e103b36d9d895f5772cd0f27e2b258ad6d03c75f5e2c532a5e877908760078006d0b66b8f5693eb12beaee3f1dd4207668adb40bb368ee6d5fb1c1b89970cd3dcb32c52addb556ed, 0x4129c3731d7d5e11763837132e19a7b9652addb556edc64dbf770a0710335b0b7d13411abc2b950d3203d80052ac6945cda08c0001781a012006d05895f4bb2b356c6357cad9b073ef7fc56d845a61187d87b50c0794e110, 0x88c3600002fb36beaad5dc3f7b1f5693e1f60780d009002c1d5c9e53ef3dec230810282969a1853c3c87659d5d0a98aed31adc8e173ddf1d80001781a0135e2b33075d87ded55ff366d586c000da1bab5693e1f6a717c8a3, 0xd5a4f81781a03c1eecdafabb8fc7750fb01200768ee6d5fb1c1b89970cd3dcb2956edaab76e326de44b770a0710335b0ebd6fa7ec4d0d8634c6ead1431d816769bb5610e3c3321871c7de049c5b3abeeb72e85cf7b87e238, 0xd9a6540f09a224cc991b86d7acb0ac82fb363b17d17e61f7723f1fb1b0003686ad27db340f02f0340243dd9b5f5771f88d83afaf16297a1de09c2cb073ee204ca9087601ec006d058baf35693ed9ae3c8098d04e09c006d0, 0xb08b4d4f2181b0a717c9104121142640b1d9380921a13d45c2394e928a360005a7b54bf076000da1ab49f07b6f9b4757ec7dcc0dd6001a13200404b073ef7fec229e431101a7eaa68c283770cdddae5b193886c2df5050c4, 0xaaee5b196ed132e181bb2b5f21152f04c812e3b721244eae1e8882e05c0036801ed5a4f83db7cda3abf63b4fd54069a30a0dcc0dd606ee19bbb5cb632710d85be89a188c95960fbd9acac17809002c1d5c9f7bfe204caa0a, 0x6f9b47736afd8e0dda7b96658b01a36aaddb8c8ac912ddc334500c4710d299932e6c2c8dbe89a1b0166bc53471e1f8c69c5adc0bacdafa2fd7723d9fb05c003686adda3b989f6afd8ed3da36ee3e650c00bb54315e18d534, 0x65aa585934e27a679a3b3566e8ed0b8db1f91188b8000b8ab0808003749ac19bed3702866bc013ec3c8006d0d3e4edd137e70383b136d2586d4409b691b0002cdafabb89c515aaaa161ec006d003c0bc0d009d5bb349f07b, 0x586d47501c034cf98fe37922aa59b7e2c0220440060a022044006d0c184edbf381da3a7dd160ec4cdeb13b668bcde4cf13f310a594125cd9d2208a915001b430613b6fce0768e9f74583b1337a6d7003156276cc4e400b70, 0x1ae059fb1ea022003682eb6d70034f93b744df9c0e0ec4cccc00867da589db313936542c8085222e04609bf6a207a8e7401a3204c08800da0badb5c00d3e4edd137e70383b1333300219f13e2ada583368b7a382d989c9b2, 0xda00bb13b6b801a7c9dba26fce0707626c55b4b066d16f470599ac36a3a80e03a56cc4e4d901e05e06804801aae16769d7876b4d0f98ff6108fd5d2875a619ce29f7adcbec3daf94bc132e8b8edc8b26e2dad1b03c8089d8, 0xd40701d2abe6cc91f1393936566eb01102f23b8764250260c029016067430180007ed004f503000004c26830a1404c006d0c184edbf381da3a7dd160ec4cdeb692c36a3a80e03a5c4ed989cafa095772ed1791dd0943d800, 0xda04ed61b51d3ee89bf381c1d89b69013b363b8bcb6b800ccc33e27c5583368b7a3823ca860527ccfb4e49b8dca63d9f48f1b6155d384d001b41b5c00d3e4edd137e70383b13333002026ffd840cfb4b066d16f4a3961b51, 0x3c0bb0613b6cda7f13b7e586e89c0b51d41b47071c0c4c4e5d2ed26f404583900dba7deffb0848eaf9475840f766eb00305f2440bc8ee3b0698265aa1d90957e2c4bdc3d98356661c136db8d75c6044005b9b70c0c6b800, 0x5c00368011abd66c26584ab2c6ae531bdc83aec6ae3b8a039835715cc025819a6276df9c09d8c19b474fba2c1d899bd6d2586d47501c074ad98009a261091d5f28e60f71adc04d03c00046395ba4068006d00120040d02f, 0xdc9578d313b6fce04ec6276d70034fba2c1d89b156d2c19b45bd1c1002ccc33ac36a3a80e03a56cc3aec6ae3b8a03acdb062f35c57301e3ef7498385905c8fd5d2871b03c9bf852450fb70819e371b943801e0016b6d5ae3, 0xc20cd8180006b8c0ec702f001b430613b6fce0768e9f74583b1337ada4b0da8ea0380e95b31f7ba4c1d38aaa0b35e9bf82e000046af5591d7634262e3b8ac6804dca03c230739f70b2c1c0f000da0132c2011ab2c6ae531b, 0x52c2cb61b366ded3b71a6590036e8d1dc88684429000da18309db7e703b474fba2c1d899bd6d2c4ed989cb6b80163400e2cc209490f49a68f3968d05566e739b384d001b4313b66d3e4edd137e7038389cb6b80026cce912, 0xbdcb9b6e0f5bb80c2b6af762b602b61f960a1493ba6f4d6d1dbcc674a5a689f9e3c591599bb6f216996dc4942d4078006d0dba4030613b6fce0768e9f74583b1337a586d47501c074b89db3139ab2c6ac6801a185295684d, 0xdc6cde9f8db1e652a0847a0aa8063e852001b430613b6fce0768e9f74583b1337ada4b0da8ea0380e9713b66272046af5591d7634262e3b8b6118d0093b02380f01a01c0b8d124757ca397e307094b12e30f66107d817ee4, 0x1eac1c806dd62a7deb624757ca397e30585214b166104a48e90f3479cb1413bb37dc25fedc49a32e078006d0c184edbf381da3a7dd160ec4cde961b51d40701d2e276cc4e4d92d3634a58593476f2cd92913f46078da7613, 0x2357aac8ebb1a13171dc50120680701eb1d66981951b52078006d002357aac8ebb1a13171dc50120680701ec184edbf381da3a7dd160ec4cdeb692c36a3a80e03a5c4ed989cb6b80161000aee061b92d49f38775b5736dc, 0x66edbd9a8fc4ca36c3844623084430889376148006d0637b918360c276df9c0ed1d3ee8b076266f5b49b5c00c5589db31395c771400e2cc2094921a1e66ccb5a3ce5222415413378a4cd4c408d2cd220e74d711276829000, 0xb362300f0005c7716c20090a56aab708c1ceb6c2a8520001642a21b4af7cc2a800da0c6f7260c276df9c0ed1d3ee8b076266f4dae0062ac4ed989cac36a3a80e02e3b8a005835710a4a58593476f2cd99425227e8ecf1b4e, 0x5c7716c20090022b97dae65367decd9a21022c4352b900e7e007ac568daab76ec73fa6cc98a9edcdbb85036c18938c66e3232a5b0f6b887a4d84f537d0c200008d5eab23aec684c5c7716c231a01207ae505215cbed731f7, 0x27daaae2b46141bb47db6cc64e20693616fa7d1629d7135b9b57b25368dc4896bbd48e181b86ab09b93668093442058420a242ae5e9306608a0278356bbb3745c98112228838000da007b5693e1f7b3408d5eab23aec684c, 0xabc3aec6ae3b8a024ba86a58ad1b556eddcc75f57912d77a905036c06ee1b1932c710d846937d665af44d1f46461789d16d8ee6446228b0e07dd83aa93f5b4ce2d6e6063f03bc799e61ec5cbac0c2003409800f6003686ad, 0x27c3ed95801b08b4c08d5963557804dca0c366c51a09dcc75f5783708bb1d0c09969ee59a3325d55bb7190a0710d846937d368269b7a9e582278920570f502e701ed0ae0036806109961008d596357298dee403dab49f0fb, 0xc64e20693616fa1c19658d098449993232dbaef52386d9ab8d8d07a3442057e2b95882407b1fd5366ce718c43d4655e3c792161e80013e3ef74983bf13f6166bd40971e1e80020a3f47dc38000dc962177061001b400f6ad, 0x2a366a9a0ae0f401cfc6c7da2d3c17800da1566c204cb1ab8c30d34d5a4f87dd5e01200562b4664baab76ee63afabc896bbd48281b603770d8c9963886c2349beebd3681789d36f53c1cc3d1310f4003680a0d5a4f87db6c, 0xab23aec6809098b8ee285705e07ab456e6367156dd886558217b81e0000bc2b81e02357aac8ebb1a13171dc5b0802430d3460e7dc2b0b1b34bb83d5a903c0002b81e1f6046af5591d7634262e3b8b6100480e0c2c6c17da9, 0x1d763404ae5b8b6680d028d5a3ecf993e60e1a8fb881162b15a3325d55bb7731d7d5e44b5dea4ddc3cc5036c06e861c3632658e21b08d26faccb5e9b43e81c191a2d6df020b6ac18880bc6a05600051d04c1a05e00008d5e, 0x6d8861c3143c65119c42381a5af444800da18309db66d3edf961ba2702d47506d1c1c7031324774bb49bd2be51c12825000bd97baefafb6107dc3d800b555b98295d0f4000142e9ace15c006d002357ac201e06400569d59, 0xab57703d2e70f6234fbb070b22409db66d3e0b9bf3a2456e070702e001ab41388927dabda7ec712000368009095ab76693e102fc4448cc2103bda59952f4ec046800da1ab49f0fb60c00562b46ddbb9b57912d77a93770fc, 0xa34278006d0a6801d8d6ad1f67e007ec727cae54ded106e4c4fee9153db31c339669ecb271e3268cc97556ed2b2e23778a0694d84690b0388a25becdd3426ee5d057001b402b011abd6100f032ab2c6875809b676758d857, 0x667b49bd06751c2789ea5266cd1e728b24eecdcbf84d45005c0b800da0005b5c00276e89bf381c1d89999867c19b45bd62ac4ed989cac36a3a80e05596358b14b0b268ede59b13f45a78f71b376de36c79a657711101a211, 0x9a002cd59f5d20b800011abd56475d8d05cb8c0bdc502e0036805602357ac201e06556475d8d0120057180eb3418577028a696a6b6c3b60e01d8a9f7ad8c142be0c276dadb3627201b707ab7e745001c0ed1c1d8989ca47, 0x9bab47dac568cc949f6e63afabc896bbd49bb8786aadda0dd0c38672c28196632710d846937d665af4da32345adbcb6ac18880bc6a017000046acb1a03d57ac203202f56d8d8ebb1b66d7282eb3b7140488c0a47dc572fb, 0x735b989f346d55bb757912d77a906f0a06d8e1b193886c2349beb32d7a1982f01eb196e8194b9b3605c006ad27cf8571ee4b8ae1e5cdaa03c00368011ab2c6aaf0ebb1a02400d8403c0c80bd5bb36c6d72dc5b340b8bad9d, 0x1fb1d0c69153d5909bd9d03c002ff8f6ae6b117e01700000408d59abc3aec6817b1568461d7160b5c16983215d632e2ae302200368011abd56475d8d0120058d017bfe7dee93070b3b4ddad343e77c87f8275f6b4f568fb, 0xb10ba426800da0c6b568fb27cae55088105fb98ebeaf3de4c41bec79ded3dcb346d55bb7196ee140e2066b619e0df58d870b670203504d0003ed5ced1864df01628605e00000aca03db707a900dba518170001f600403ab9, 0x51415c006d00127df5693e1020040a5ffb08b4c08acab6c3ed509a2572c699534658baab76912d4843f731d7d5e281b66ee3de4c41be322873bd9638819a565b0b3265cdf52587077f02031056000c6ac604d1196cd8dd9f, 0x6ccc12f431b4a090d1bb479cb165498a612305a6f89e13c003051df13c000008140127deffd845a6045655b6345ab47d93e5721582bec70c3abf6882c6f8a182b000d8c91030800da03ed5cead27db304cb8669fa9e1902c, 0x22004049f7bff611652e5b66c6d9a1a2654c103dde8acebf16fd6eafc15b0613b6cda7f139006fce89c0ed1c1d8989cb7a13d8b14b0b268ecd89fa1749ed399bb3521e36e25056001b430613b6fce0768e9f74583b1337a, 0xc184edb369fc4edf9d1381da383b131396f42892813d68f3959b296504cdc888b8310cd6441661440036860c276df9c0ed1d3ee8b076266f589db31390038b14b0b268ecd89fa3b42ed399bb351f836e230a2001b418d014, 0x1124487e0a0ab4cb98d877b66e3074057000024460a2b675698d8560000040a011634cd0049f7bfe689955845a6b2adb58c5cb6cd8d856ad8b7df05e85d3568516ad1f62249f2b90afb1c30eaf059b454337c05800368001, 0x344006c22ca5a76d98d33409ac380bd8c05963574057ad15b8ae82c001b4000814022c699a0093ef7fec22d3595631871a2b6c1340b82cb1aba17c2fcbdc15b568fb05e4f95caa13afabcf793106fb1e77b2c69e565a36aa, 0x13566ffd66090c2000814b08b4c08acab18ba2db56eb51105aa2db5b58202b800012050fb8170037fec22d3022b2adb58c3440b816559acc1217430809b5bad44416a8b6d6d6080580017e306bdc13400009028044fbdff, 0x5690d8f61f7c06350d5b0a4911de541180ca00301dbb638350006c602a0540020953cb619eead6584f99585b0d5665650c35733a4a2d64812492559cb232f9e388891720008f11f0b2224000cf6701a0006840d0184001f7, 0x5b0cf4329f3af14d0a18b9186c6a04d86248b2655da9b8a72c7e05b7681940006309eb2a74d9918a1b1dd59f1f82e40005c09e13c0020953cb619eead27cb984c0453420dd958b9b8619550aca02b3a6ccd8cb0c064362d3, 0x5367f67f4c55069aee5d1c45a36000599b19618352d3bae9a301b0a5a4c0eb38d700166c3506cb8a2e4006ad27cd84040d26fa686add60b0844b5dea470ccc9b8a94d123641bb6f647aaf776bd6c6cad7320908a260e6a9e, 0x2a13c31ad81b20dc50371528dbd4f560ddc1a181b0facf67ca1ad20621b06c59d26f7b875afcb743b0003616fa262f71fe1d73fa628c514cee87580017e531da3a837657e310eb0000ddc3371528dbc6c5e25075906c000, 0xb60035693eb0956eb18cc68c020896bbd48e1b55eed71034b5eb616c62e5650d75b175c765d6c06be17e308ab2c6ef9ddf634ba6ce8ef001ab49f584ab758c6634601044b5dea470daaf76b881a5af5b0b63172b286bb2b, 0x6e281b8a946dea7ab03256fa6bf773320d018ab3d9f2860c43658f1b16749bdee1d6bf2dd0620016116c55bac0c187e077acd5b02db16ab56017c22d9574b8e5862548aa25c062001a14e6062000448a1bbc0b618c315c5, 0x1ae3bcf6ad30c4c6c83566ab2ef9832e82f636aced6d482c4d8c533bf8a0ca82b51d909a798ba11c29018cc40c4002b1d841deb4f5693eab6331a3008225aef52386d57bb5c40d2d7ad85b18b959435d9581509e18d6c0d9, 0xa66b68a82b6c105965e20c95a48c3291c35119c01000d0ae0cdf865001ab49f0cc64a02376b886c2d18690a06fa686add60b0844b5d8d906ecb3523866e2a51b79af664c8f55eeed7ad8c3432b0cb58d4f2d817218c27aca, 0x6364198c3a1afe0096c563daa00800012aff5b6b7584c4dab49f008661abc66346225aef196ed710349b08d906ecb352386140dc54a36f64adf4d7eab389af5b1ba073e1a001566af0a7982280b516743506c48370ed25c5, 0x956594e5cad0ca0016c03770cdc54a36f53dab49f3616fa82422b3db33632c306a0d813969dc3b8b6c6783115681521b2ef3d97ec27000add56c09560b0989b5693e198d18046a4661abc896abdddaedc3632ddae20696bd, 0x528dbecfcf0b10a0ca82b8be6c443286ab336a1748650015b809584c4dab49f008198d1b196ed71034999112d77a91c36abd7ad85b19d05b0cc3578d906e281b8a946dea7ab03256fa6bc345c35b582190d6ca6ac1114da4, 0x6c2d18690a06fa75031112d77a91c36abd7ad8ed459d0d819432800c4ccaf5693e198d1804112d77a91c36abc65bb5c40d2d7ad85b1b30d5e281d039f1b204ac2560ab6cc8e837d3a818ab7325342008270b909e0dd96371, 0xd57af5b0b633a0cc3578a0740e7c6cd84ac156dbe9d40c55b9929a10041385c8635b05741bb71528dbd4f6ee0cac109bd67b3e50c36599b88ba16d559bd092d8b10f77e19400012c4dab49f632010cc357ba073e33376b88, 0x64a686c2332225aef52386d57af5b19d05b03641bb71528dbd4f55bac1bb99580209c2e43184f0cb5f82a316642c46bc57fbe6ae4a1cf0ac8ef818cd81500080062665604b5693e010331a3632ddae2069332225aef52386, 0x1000009626d5a4f8040cc68d8cb76b881a4cc8896bbd48e1b55ebd6c2d8ce8560b08281beb30740e7f579d40c4009650b95cd6a83506cb8a00800012c4dab49f632010cc357ba073e33376b886c2d18690a06fa7503156e, 0xae135832fcab2bb000814bff611698115956317c02c5f372d7404832c05edb1a2d5a3ecb793e536a87731d7d5e204f79fd06fb1d964ed69ee58aca9e68daab196ee14089c66b2eadb398403133db7d2f24080c200a07a03, 0x1485e004000da18309db7e703b474fba2c1d899bd36b8018a961b51d40701d2e276cc4e57c2f9b96c3c894e520c34859b366504fd22946d87840c511e6de9ca4d91b25c13827000c1213827000d112cc27000da0024fbd66, 0x37fec22d3022b2adb58c345566b31965f0be4245cb61f73c2b84d0118309db6b6cda7f13edc1ea5ac7137e745001c0ed1c1d8989ca476678ab6937a0cea382733733c64c9fb36836444590a81fccd716166458f722b81f, 0x2e006ffd845a6045655b6b198309db6b6cda7c466dc1ea5ac7137e586e8a003816a3a8368e0e38189923ba5667b49bd2be51c04dd60766696a18cdf361156c2504e1db769730130000a17756709c0036802c012050fb817, 0x580240a1f702e006ffd845a6045655b6b1804f568fb2de4fb731d7d5e204f7837d8e8604cb4f72cd1992eaaddb8c8503886c2349be9b40e0dbe0429e0d44dd9a5a86337cd8455b09d19476af9026003680080580240a1f7, 0x5800000ad30280456558c538be419013000050088090027deffd84594b4ec602c01004c2b31b6117cc04000002b28049f7bff5a05684dbdc27181dcfb1c15c76b34b6615858ae5d5a4a89f06a0ac0017c8320ae00368008, 0xbf20d8006d000205008b1bb0804ee5ad3595632f12e96680ad7c5f360c13ab8836c184edb369f6fce89c0ed1c1d898ac23fda4de9438a9c58a59a3a3b45a184bc26b06c00304d2a0c2000d130860f7cc2b0000100517d8ae, 0x132e19a7b9668daab76e32225bb85038819adb9b0b324cedf591cc73fc611468651881940018d71e815ea865001622cfae90c4000f5de81442402b000012c3400814b08b4c08acab18c6c09dcb5f1636f985606d5b9f0311, 0x6f4ac93e2bd0d000000ad30280456558c0c40256fd6c6081ec32865001b4032e0c276d9b4fb7e586e89c0b51d41b47071c0c4c8d9d2ed26f4ac93e2bd0ca003686add9a3ec1393e552a87731d7d5e1d4f79fa06fb1e78b2c, 0xf77b8480a206c003682e70d0caf568fb04e4f954aa1dcc75f57b8f3de7e81bec79e2265a7b969e4d1b556edc6483d03eee71101466b610c6009be90a0f60036860c276d9b4fb7e586e89c0b51d41b47071c0c4c8d9d2ed2, 0xad7baf12fc5cf7717c028ba55b580b15ad80d80055bad00240089c606c1876ddcb1ccd2d9ae572bab49c13e2541a82b000029610098015a60456558c012c6d8683660ec682ced33e6716d5b34adc1602b065b1abe1745dc, 0xb195657c5cb61f598cb34664ab17556ed225aef52106dcc75f578a06d8e18fd037431bbb1932c710d846937d665af4da323482dbcbda9ea660661308e1793ec2c00002961016013002b4c08acab1802004836ad156ebd307, 0x27ad1e72b36518cdc88861326cd40f9667b81f400014b080b01b56660d7baacaecac0120088015940235693e0b01f6e2065d5ed3f6387b0003ed54ed113adf053a8d0ca003680fb553ab49f0090295e183813002b4c08aca, 0xc184edb5b66d3f89dbf2c3745001c0b51d41b47071c0c4c4e4ac236c55b49bd27c0fb8b14b0b268ede59b13f48a78da73370c2dbd9a90607836ddf07b001b430613b6fce0768e9f74583b1337a6d7003156276cc4e400a50, 0x1005008809003611652d3b1804c1b578ab359983af8090ba2e5b0fb1c1eeb75a84aab6efd08c163ab455b4658a4fb78ea444ee5b19036001b400401406d5e183d8402600569811595632acaf8b9759824196058c1af707b, 0x13a3103f059be6c1c4e80051a98e6c89d00000569814022b2ac6013d5a4fb57ec772d8c9a7d78ab216183af8de372d13858001682f135cb96a644800060ec6af907d001566b32ec0f6000040145f60b2b8d7060a0b0006d0, 0xb2c1ef9b1b61e20083559acc659df0dede30497d913ba637ecc97b5d11a6d41f6130fe453800da00d801ee6d5a4fb57ec769faab76b96c64e219295a140349b0b7d36875c1b8083f5b365c814022005652d3b887bc2c31b, 0x69fbb4041d73f43ed54cb9028046e22a13de29c6228d4c731c53800da00500889d06d2e6e20fad5a4f801eaf3ae0dd966e62b444b5dec770cd3f76b96c64e20696bd27417999323d54281b0b7d408f8766809bfe020b187e, 0xbe778ae5b8f40abadfdd66754c34c756ba783e11c0d988c1c69d0b59ce530628c00e2003632141b200146814538361380d8001b1b560d80007bd31cc71ae0000a30776a2e400009ab3635868ab001b435693e06c00f57ec7, 0x16e01322afb1b01c58db0f10041ab319677c9046f451de239723d8e9e7920899f200c8690cccc00c003680abd5a4f8ad112007abf63b96c64d3f76b881a4cc991eaa140d85bea04dcdaedc36bd3ae0dd966ee7c23ec04801, 0x5d6690f92deadb2f9fe0c10b410a660060001702d05a001b400409d173ab49f036007abceb837dcdb1da7eaaddae5b1938864a568500d26c2df4da36f02804453a81440b90896bb70daf42f332ddc7e9f08fb552025468d7, 0x6fb9b63b4fd55bb5cb632710c94ad0a01a4d85be9b46de44b5db86d7a179b89c4408ccb770083f4f847daa9d9acac0a01101227453ae4440a04558b900c3103f5f3636c3c40106acc659df2411bd146090e55f763a79913, 0x368dbc896bb70daf404dff002c659a5b35c888140871ad8c544ead66075b44e800ba67ed73cfbbdca9d1c53a13a0023044560374838800b1368004dff6b8be806deeadb56573b15ba55b18080d001b435693e06c00f579d7, 0xfa2403880d7530e2f75d36061c40003697201ad05890f6020019d73f43ed54809bfe05008801a68c6583b34b66b284e8715f75c438800da0036c4da0d5a4f801eaf3ae0df736c769faab76b96c64e219295a140349b0b7d, 0x8a3520eb053803010fb0d6001b434f93b744df9c0e0ec4db4b066d16f48598db663a389c9c9f166e678c996927ecd9a38b251922853800b50b2ab5b135bc7aefd38513a0021c2faba62400002c06d2e404dff011682c487b, 0x2bc8dd9ad321b049c29bde92acf80f9b90c2fb8dd806001a1cb70d8001b418dd666098309db7e703b474fba2c1d899bd2c36a3a80e03a5c4ed989c9b26d700000a52d344fd22e2c66ccde2f29669c418693293c6d206b27d, 0x6d6d9b4fe271fedf961ba2800165c0b51d40c1f68e0e3817cef0626272745d2b1b61eea599e2ada4de94ed59acc658e0a161202763209460976eccbb6054b28358fa00829ee4a6c1acd1f674e552ca30b0337c5984088993, 0x4f00b0006d0b864edb369fc4e5ac7137e7440a9c0939c1c0a8001f7c1a65083c220540018dd66ab20258780602804400dff4d0c22c25b0594b4ec62f85d163ad42e5010003680140220240080806d7fe5c82c0e201b0613b, 0xd9a3ec3293e552a87731d7d5e160fd0373dfb1ec209970cd3dcb15a7c2c97556edc64448830a0710d846937d664dc75e9b40bc201df0de8240b06228d1ae020000df0fd672d82e45ca99ecccc75d00b2d44d63fc0b000383, 0xb74b4ec20b90fd7cc1b000da1ab49f6ed028044035c31f6a85629d7013aa9a30a06d98c9c40d26c2df4382a905831366808af016183d84be61f81b00051a35c16000da001ae18140220258db0fab3598041f7b176f0156ad, 0xd55bb4896bbd49b98ebeaf140db01be32710d846937d368dbc1b5ff611612f9aca430a7ad7c4006c00368009d5a4fb552c53aed18506ed1f6db3193881a4d85be87000d70c0a011543b34040013eeaa4160c406cc36ddae4, 0x5400368006b86050088090100d89db66d3f89cb58e2054df9d15ff344c21c0df3c1c4036e93983e0200000800d70c0a01106c16013859be60bc1b000d5a4fb57b4fd8e160006d0d5a4f87d80800c05008809002d1992ac5, 0x28044150fb543ab49f0080027dec586555275c2c1ef3f5bb4160c406d6105c8dfb98a71048459d40a8002ca5a76e81b0000100180a011012004155ff15b612b455b594b4c0984a0f7692c65dc5d21397c5a663365ad9ae5, 0x205008806b86020155ff34405c56865b095a2adaca5a604ed258c09d72ead5dc05c236f70060000200301402202400dff15b612b455b5941eed2319b660d972da509ac1432800bff5a056da6138c0ec7036001b40035c3, 0x6d5a2d200802613582808000aeec2001595692b40060135b2d29875ca04581db3b977ba19aeab1804c0055bad16104e04eacf63169011000026ffd68ab61ec1b0ad57761000aca02e68ae182e634136d9da55ca02000009, 0x6336cd72da509ac1404000010aeee1809bfe01934308636c3eb75b06317f56d2e1afc04c00009bfeaeec2001594688042686115bac2db1be76bcaeb1aab36c172da85d1666c604a5f4deca1008000026ffabbb08005650ad, 0x4d0c22b715d0280b455db0592c6ead5675d6020002e35ca1ead4014000022e2806b20026ffabbb0805cd10adab769d7355ede20aeed0485f2b24255a5b0cded72db502600004dff57761000aca01004c56836ad156ed207b, 0xd6417c809bfe02096d840556fd87db4dc962181afa5d75b82f82a00001ac8009bfe02096d84593bc4883b6026bf026deeacd5b181b1b0557f57a02a00163aad2c9054002b75aa5b6b8b04013000026ffabbb08022e2813, 0xd5e162b75aa103aab7683726211763b465b6c585036c6593d4896ee2178231915919a43d97332496f2c15000012c20035905f20aac302db437cd76b19acc0a800006b20026ff80825b610d131a6f7598462edb5413416800, 0xcc0d66ffd5bad001ac812db0805edfb03b52b9aaf6f1056be5c92d2b27602e6c37cbb96b2e02d001b40035900137fc0412db0805cd102aab3578190ab636c3461ae6634caac32e30a5b92dfead1f628d8193e572827731d7, 0x5a0d964ef1186b99955ee09a27181d6cab57f58a82a00001ac8032010024150adcc0d66ffd68ab61ec96d8402f61ac631a1876d77882bb22d5169437b9f96b2ee5c06c00004dff0104b6c20575f357819000010024150ad, 0x19415800009bfe0d816d68ab61ec0412db08004152ca6696198284e0515b2b6b15050002b400601227181dd606c00004dffad156c3d8ad0104b6c2001054b2af705605a00004dff0104b6c201734401ac802a15b5a2ad87b, 0x5b5a2ad87b0104b6c2001054b280b806bacbe81431909d59ecfd8c06026d84ead1f644b5dea41e76349f29bd56e1972987b895b2bf2a15b45bd82dfd3afabc1b9fd3de863774ed19a50d4f6bd8888a69ac4a0ac0c000686, 0x1b4004dffad156c3d80825b6100082a59405c168281db7719a5b30942c7568fb68cb149f112d77a93731d7d5ee181ba1826ea796036f52a0a0000300137feb455b0f602096d840020a965011050c6414000da0026ff836, 0x138c0eb6588ab461c5158d657ab47d8a376c4f904ee63afabc2c5fd103aab7683708bb1da3325140db19609970c4487e6eec64e21b08d26faccb5e9b4414c8c2f13a6df3ec4c0c82a816de2c7e1c25dc1682d00033e1682d, 0xb0c0c2b304dadc0da20adbbde0d800009bfe020968175cc0b5845840020a965032b0c0c2b304dadd565db5996e80d80031b6357cc18000da0026ff80825b6100082a59405c030adad156c3d828064b9ac358cbdc1358cb09, 0x6d630272fab331042b05b001b42b355906c02416b08bfe02096d840020a9651a200cd50460b15b7ab5a32c5c104f8896a4620d12f9e3261e89eeb56d5d6158005d68661380000905ac22ff80825b6100082a59405c192e6]
private def sub_c_0_6 : List Nat := [0x9baab76b866880dd0c6eebbec154d9fd1418c88138844ed846956d6fadc75eaf435e6d0e22416df1214f05fa666855b4baa6a72d14cab09a000a1d6d9ccc4c5a56b0be00004dff0104b6c2001054b2816b08b0c0c2ac806, 0xb7566b32f860d75aefb0f0be00003009002c6c185df668c0d74dd60b6003680360120b5845ff0104b6c2001054b280b9a200d61ac6030ab3598272fa5d7665aa08c16216f568fb68cc9562d6e27c44b5dea4dcc75f57afc, 0xda04f9b58811f60bd5caa1dcc75f5785806e4c4f7ec768daa9964ef72c4488590fddc280ac8cdc64cb99924b7961940002d0137fc2fd6e2ba1358400825b6100082a595565745a88821582b00009a0d80482d6100a8032fc, 0xc2891f6937a51ca59a3a4f45a1c43d26f0e200304d250f400304d2c0e20036830460b7a18431bbe6c581830d0cbab60060c276d9b4fe27200df9d109e703a5b166d1c1d8509ca476f4a585934727e93d9b90b21f17032800, 0x68d3bc4cb86225bb8669431e1af62222d05a0036803600c026ff80825a6880b82ab080056502d0bf5b8ae8566100c19a316afcc6ef9b2a608c16f404d0c4b8ae2065badab60060c276d9b4f9006fce884f381d2d8b368e0e, 0xb01632c8ad286f73f2d65dcb80a0006d00137fc0412db08004152ca02e6880302d6100d82685fadc5742b31b060c5af9b34afcca982b045d018af45675c571032dd60e24f9b58fb05eae550ee63afabc2c0372627bf63a18, 0xac06498402bbb412aaf584002b28d10326f7646f9ada4b40c800009bfe0209682d05776aaf5840020a965308060cd2c32e85f2576b70f70b60d800009bfe0209682d05758378d5eb08004152ca02e2b6b4028cc0e4819359, 0x74bb49bd2ba554a1d38d0b0540000480601180d8f1565e17e41400000c02400dff0104b40bd84054b2816d600577681430806d598cb07badcbc0195d609cc3ec65cb87c01620e080100001502806d598cb009bfe0209682d, 0x442be80f559bd2ca81900001001aea590c06025878010f6b9d81b1abd97baefb3460a0ab568fb04e4f94dee63afabc1bec74308e44cb86a62a796036f52a0b4006d0c184edb369f6fcb0dd13816a3a8368e0e3818991fa2b, 0xc060258782dbe772c152fad5a3ec1393edcc161f8eaf68dbb763912d7642c79b6c70d8c9c40d2665af41905e05a0018f08378e0c80000800d75014603012c3c1683205a00000806b20340045d4c06026b74385ac7ceb3d5a, 0x9c2a0ba056001a221f84e00001804603012c3d7c586b18b4ab3b035fcbacaebaabce1340000100d64068008ba980c04b0faaed7f78ad6b0958015aca5a464ae5dba4aebc2b70f76077b80f02e72b7101b000da0020035d4, 0x6c2349beb32d7a6d10285e6de1582b000da044991ec71f7b3404006ba8006ac85611c3c05d5865826380c12f7a6158006d001201804603d5a4f84190b2240050c6c71f76406831e3eef1c0c2c188851ca1c283e662469c26, 0xc4c4e51fb33c55b49bd06750e14054e2c52c2c9a3b3645ad38bc33574836c2b000b0d664a40500a00036800601180c04b0fb96136f9836d5a3ec1393edcc75c2c6af71ed1992eaaddbb1c1b912d77bb85036c70ccb319388, 0x2f8dbe4d2730a0003686276cda7c9dba26fce07071390120180460363c94b4d13f4948b59b33769c42d9ac561e016c006d005a0d804006ba96430180961e006f9dcb09b56455856c184edb5b66d3f89dbf3a2800e0768e0e, 0x25d1543d08e0b73701a000c147782d8001480d22abd82600d0006d0c184edbf381da3a7dd160ec4cde9b5c00c5589db3139586d47501c00120180460363c136ac8ab0a016da3ece9caa594816066f8b30811132ecb59a9e2, 0x1820d0006090be17c0068896a17c006d0ab2dac00c00d3e4edd137e70383b133330cf83368b7ac5589db3139586d47501c006c01804603012c3d8f1f768fb3a72a965205819be2cc2044482997486cb59a9e22ccdbc1a49a, 0x495a5b163368bcd38f1b3569036d39103668ba2b34172364b82f87a18217c006d06d60060069f276e89bf381c1d89999867da58ab13b662738301b00800d753019f70135641a252d349299b34e66a36dd24172324b82f87a, 0x66a788b336f0b61962aa4326d59a453dc32c0f01a00020a402bc0650004edbf381da3830041f700c238524dc0f416c2d800da00d1b5801801a7c9dba26fce070762666619f13b662738301b006b20023019f701294b4d13f, 0xd56e1b5e8d2d218c9b6631166e2c28000da01581683600201ac80d001180c04b0fc184edb5b66d3f89dbf2c3745001c0b51d41b47071c0c4c4e599e2a6f419c2855a5a56301a05f68fb3a72a96520583166101704451632d, 0xca00067c7f0be003686ad27c3ec03008c060258780168d0eb4a8cc0b0d2f68ee8661a9c1399e6f9a464ba9ec6216759349dd4a19c49b1708ae6193234ba16e9f5491764122a85b001b199d85b001b435693e1f644b5dea4, 0xba87dc2834687416c660583b04b9a5ed1dd0cc35382733c65dbe69192ea7b18859d6417f75286712ae417c320cac8d2e804b890a033d491d288c7183a2091381d000d8c19c3380073d8b9a628647cae682867001a1b05095, 0xb6003686ad27db35a343a198161a5b306eba9ccf05b27e02b5905f6c0028006c66da17c006abc5ae7995e95672d04e99d227ec8db2088d9421c9d32c0b60036800800d80c04b0fab4b4add034d5a4f87d85606c006c80d0, 0x13412591b2c338e1885d5a5a5633668d0ba84bcecc7b0be166bc5ab31a7bc6228b4c73602f8001f6020fb8065726267bc2817817c006d00120180460301442f56ea42244fb66b1eddbaf82c24a04e16417dc45ca88874453, 0x1a00180460301216769d7838b6adc7937adc7bd81c05bdc18c0110a00400368034d5a4f8035900ac0230180961f6201d05bd4fabceb837015a90896abddc163550a01f6db3193880bc181b88b06dfaec00a1853d101b0b7d, 0xc020db099c6e2df4581af134dbd4f4400be0095c815063016040223574b45e14709d0a0d31898f6008001ef3e971018800da1ab75385864a4f87db6cc64cac35015063470dd0a485d2b8c78150000059a037d5a4f87db2b, 0x58a44b52050dcdabd16a18ddc3c0a1c4401400368034d5a4f87db2b0ac0b41b00100d64068008c06025879f7ab56216b2d2b196e81d00a225aef5210bd5616f53b6c3ae16357e3206ec9755218ddc1242f388658280a1b23, 0xc0642c8930363cbe1748f045b6a22b4b94916e80a8000c03374800bc64e58058006696197480a000004035901a00230180961ec782b034004136ac8ab3ccc6ac30625d2b96b3dc40141601382f0b2008006d0d5a4f800b46, 0x5ad59ead00a6070498f6add9a3edef93edcc75c2c6af2b40df556edd8fbb8896bb0a0cb05036c70c1789d632016d29c43616fa056c62feb515ae5cbaab876ed400fa5cb7eed8b110fd7a46229b3fafc00a800da002403008, 0x1418c99180b6583e1c419c6e263a27b61160395beb6f40881540bcea744acafa9b88d1def48b53e486a74002000004035901a00230180961e00ac22d6acf568050151fe0c2acd665d6008006d000201804603012c3c68584, 0x76c576f482d001b4003008c0602587b1e003640680025c8b2add8abb08b5a09567ab4c0d75af8acd5b0aed58060c497a0ff04ee6857d6bafbab7668fbdccd189f112d77a90283e171fabf556ed688e182485e4708801beee, 0x160dbc896bb70c3ef7685e016db3193886c2df424b23025b3595809c06c7aaf0abba48242296d01cb04351f42484bde803100002403008c06c0d10802b090457302d156b92dedaa9720bc0000201201804603606885732eb, 0x5eb2ade82dab357855ae60ba038294b905e000016d805a0b4006d00120180460360600b568fb1464f82c6ed6d804817831db00b418800da0018040015956f4010a33afab49f6af06fb1f7305868dbbb550a00a0cb09d34a, 0xc0602587b1e0020bead5885acb8d64d84b762af29e6522c435150d05f2b9b3f2efac2b9c0981300000803008c060258782fdc959ecfad65c62ad7cafaac20bc006d00040180460301200581831277a7dbf3a270383809221, 0xc0602587d5a5ac0a17c814b095782b814001b400100601180c04b0fab40a17c8ab5ad62000e6521a488090d0cfc2280a068d5a3ec5193e6d81637681400002403008c06b5809d8c5a5612b09169760a2b702800000803008, 0x5ad61ab3b1a060c0d108c35ccf82bf5f95dec46f482800004c0a04d1575640100601180c04b0f63c0ac2bd86050c681856787630d81ae67c15bafcb110500000981409b56401001ca7994680571876198d02f00000803008, 0x2600803008c0602587ad6acec0c15815ca79955da2a5cd2e53001300005003008c0602587ad6ace0b6ac82882400a088136340c0618ff02a05400565b0cba41580002804c0100601180c04b0f63c136ac8ab05f57814057, 0xc0600809ad6adb59e894123e7bc58f2e601b7ba5cdc3b7b6ec96362b7578c65b0a62b596c357e04a050005840de04c0000601180c048020280a009d84ca79949122a5cc22977dfb6235bac0cbb607586f42f200400014014, 0x972ea6dd92cd5af7edd13edccc2b5795ab0db1f771122161417c0f04908b62b02800002403008c0600809ad6adb59c0ad58632c4eb356b60a0540000900c02301802026b5ab6d675f0bcaacd6b62ac16b601500002403008, 0xad6ea975d593cc356f1c381bfab47dbdf27ca6ceb858dda7f4623f04f60280000900c02301802026b598f567ada052c801501a0a25cdc3b764b07d5babf77a585064b0cbc806800da002403008c0600809ad6acec7806dee, 0x70a19356bdf27dabcad6c722442c2810f4909362e01400002403008c0600809ad60155698f0016076825cdbdb764b2dd2fe614cd006800da002403008c0600809ad6a250498f00101ad7181cb9b876f6c5dbb25802add2fe, 0xdda1d4ad1ef262a8763837ddcdb0896bb0a028277b866598c8248cd6dca25c4323161361b09844c6df4621fe562054006d00120180460300404d6b00dada02aad31eb412e6e1dbdb764b07d5babf6c2a25d6562b5b182de9, 0x2ac6585313ab35983dd6b5d1626c64b9b764b005000da00500480601180c010135ac036b680aab5448f9ef163d12eb2d5862b5b2bf2e860b74ac6dee6e6ea412d89b99ab7668fb7bf6425c93e573b98eb8585c970f57eaa, 0xbdc07808800012018046036060280100d0df56c3db1963559f725e25a56eac601115c3b5732f9abc0340000900c02301b0301400800ad6acec658507bb132e6dedba594034000020120180460363c04d6b00aab4036b6814, 0x6060280084853f5c6ea2e772b7bb568fb2704f9a32c5d5faab76912d77a90280a0dcc75d0c037ddce182f137016a79b8b6f16004c0000db0c00ad9d5b0df7c80480601180d8180a63d67c08ae5b1a1217cd71ba972d73b95, 0x1b4006d9db0c00ad9d5b0f61bc0480601180d8180a63c00408813ba406973ead2717b89f34658ac1757eed7e244b5210b0a1b9ab6218ddc8e42485e62a0cab68ea28711808800da004406d9d0056cead86f01201804603, 0x607b900155b0f61bd8f0135cf9c2e93405f41207b5daad8b9977b15bd00440000601002800acab7b640fbe60bd97b9acae6cbb57b78ed8cb8b26c9e5a86e04c00002ab60340480601180d81b1eb66046c5dbb5ceb96d3011, 0x4087f8854ec07a5326c2b14c631006800012018046036060456b56dace00a8900d63c1ed8ad6cafcbb2e92e76e604d82d9d0260000100900c02301b1e0df56c08d800a8e49785d20220000300801400408acab7b64004e03, 0xda00280100900c02301b1e606036f9011a24b5ab3d72de204ec4dca97215ee1dbdb764b2e62e5b4cea756ecd1f600c9f2a1573b98eb858d5faab768752b4f84f7931d8e0df7736c0a028277b2cc6417866b6e7102c1b0b7d, 0x64620db0b7d022310b1a25bf77a57008421ef2c09800da1ab40100dad000c9f6afd8fb98ad6ee3ae0dd96058d54282d04b9b86018045bd1f6a8404e0363d6ec962d6a247cc98ab93df3bdb70b0225aedc32864d336008800, 0xda3838e06263a2e976937a53a85b6f5fbbd2e1409800da002403008c06c780100dad16825cdbb2596f6e1ad6a247cf56ecd1f600c9f2a1573b98eb858d5faab7695a3de4c763837ddcdb08910b0a028277e3209217866b88, 0x100240360363d6ec965bab7a028008135fccd2198140020006ad59accbac0a000da000806d68b412e40400900d80d8f5bb2596eadedc3a24b5b789f301559eb956d6156182bdcc05c04f0613b6cda7dbf2c3744e05a8ea0, 0xb876f6c5dbb258b96dd00187037f5680327c163768c40270cef08115fd78eb91b60020036800201b5a0045a097362c00c38007ab49f6af2b4163768500bc37c626ea01201b0190b224fc57d0f306404c0000201b5a2d04b9, 0x4923dab9ac45ce0280000100d55aaf866b082596c562daa3dab9ac45ce02400001146f7eb12d8010003681162440480108a055ab47d82727cdb02c6ed00c00037d120040036800900c02301b1e00402806d68b414496b4b9, 0xabec6c400090b202ab2d58b08035f0a047f64c49481116c0280055cad2ba808800b0f6797400d0000049f0090b201aab55a6367edf8d5f5b0592b100a7c2811f9bcc2626a48cd697deba85559db0eb200500000201aab55f, 0xc0f6796eade5d971464cb904a0005b804b6f9176ae47c939200f000ca7995156d503400000ad7ab4c3c0a015004050000015b0b5ebad62abf5c973015000c0d7f5e10280018559db0cbf97557502600000b2c27c01aab55a, 0x9ecfecf80140000058e2d85af58aad0135900500d0155fd9d80f0f6bd57b5a02e709653809800ac406aaf81eb1b56b6aae6aff5a6b7af6bea096f936260f70013dc5050078003549720a0002e25bb81c13800002925c831b, 0x4a4a6c680d2f6c5544c4c9a26a5f587c0f2f2c5610e9a55f50182d0004c5434d104a00368001ab1595752f9aeb7bac6acc59b6a861da95ceea571ead1f6f7ed993e412ae4eb858d5ec6cad3e106e11498eaab8e44b5db8f, 0x6d816376813001b4000813acabfaac31caad612bbd5fae556ab6814ac57721c0dfd5a3edefb4b27db98eb858d5e569f0bf106fbb763912d76140506ee658db0623860921788493ac64a552fb23016d29c41266c2df4fda04, 0xb0d1b771d706ecb1750f82e6e081880000355ab2d5805cbaab782f001596ac011aeec42bed7f5e6bcab102e000006ab55aabeb612fd65ab0095752f916d685862cdb1a0b4006d00260b48b1220240084502ad5a3edef93e, 0x2c8f3018d865900cad05e111f2e5820f8c05696cf172512ea26d07440102c19000da0b9d830771f97add417106400368001d5a4fb579d706ecb02c34622414024b232c8be418d9d591636c3b0c062003686ad27dabf63ee6, 0xad0b600aae760c736f5832001b40008fb00d55aafa09d5a75c9f6af06e16355346dda1402f112092c8d966e624c28363ebb70dbb805b6cc64e21b0b7d0157c8fd93a6942c1f8ecd0275686fbe14083127127016a0b417815, 0x4083112f82525203544b0c9a3634d48932f713234beb256082178b59c52985e81984c02800001da1ab4eb93ed5e0dc2c6aa68dbb42805e22412591b2cdcc498506c7d76e187deee016db3193886c2df405006aad57c19584, 0xae6bbd6207560c3f2c158364243d25bca06400000ed0d5a4f9f88fbd9a01aab55adcc75c2c6af06ed1b556edd8ecb0896bb0a02837736c70c4e82485ec64d299180b7102c0933616fa7ec055f20655896c565ab16106fbe1, 0x643edb6632711aa8506c7dcc44b5db86ddc02d049d708ad85bea049c42d41bb2c2751a5f0b060ee3f1d41716aa0d177976b2f608adadd21f7f01a0009777af33da25cf9a334e70a4984b3683400000768112aac735aa8f6, 0xabe02aee04541204ead2d802a590192049c51a45a831b0d7473c2c8bfe0d01b3046003900f031000005642d800d55aad59e636c32f081ecee3daf584b6805381b000003b4003556abfab49f0080b0d1aee6af0a01277685e, 0xacb562c257705ebe5753e14080b5dece21882d4a0c692e60cad0098750ac44900a000c6c3f5c706400368001d5a4f80355601016355346141abf63ee6225aedc30fbdddbb42805e016db3193886c2df424b233ae0dd9613a, 0xbb85e47707205ebe57503159b684806dd84aebc1d832000036c6b0c06200000ed000d55aad55fd5bb347d93e011b98eb858d5e0281bb46d55bb763ddc65844b5d850141bb9b63864121149d05ec64d2805b88160d85be831, 0xab40a16458db0ec301b00000201aab562abf61aceaeaadef697785442abc2d98287280a0006d000202b0613b6fce0768e9f74583b1337ada4dae00333586d47501c074b89db313900d55aad55facb562c25778707454ea16, 0x590054053040270e2b42e76077ac0f00a00000419006aacb601b0aab0d9e33b81560958809d5fba20e9730f6bd6d002594e0260000083200d5596c0361556196456202b57eb7aef6aa07affb03aec0e800001064b6003556, 0x502a80980000201aab55a064b600a8361556196400ab3cc11763001c97840f30f0140000083200d5596c03615561964015ab4c6d8600aced78581b0603c3daf5b405ce12ca700a00000403556ab4c318d8325b00d855586, 0x3e00e80000100cb62c259e59b63972dd62520c93d5aa06c00000ed000cb62c2556ab575aee3074f50e06fae73efab40434bbdd7798413e3ae16357b8fc04569f0837263bb4348501f84184585e7742601900000361803556, 0x1fee6857dbeb81ab47d80868c1149893e412ae757912d76f85c7eaa06f3d8349f00640036800101563acf2e3b0cbe403577b08b96d9d56abf0e06fae7d5a3ec0434bbbc4f904ab93afabdc795a7c20dc22931225aedfdcf6, 0x5d95fef0add42b79c1d00000201aab036ae1674722c8b3c0d80000100d55ab96d301563aafb04b3cb8d72d86b6604d6683616cba8195aa06c0036800100cb62bbd84b3cb340558e5c6b96d9d86aad57c192f907574ee3b08, 0xb0c0c8140aa0280000080ab1d67972806aad57d6c2cdb095dc618320896aaffa7ac060c80000107401aab55aabec1182815bdd5d6ac584aee0356601459b772d52e70280000080ab1c01aab55facb6756c2c8ac5636cf6d5, 0x40809631de3c04bfc190005c6b96d98280000040558e00c0d80a0285c6b9409ad859ab56c25c05a80500000106c02ac7006aad57ec3d9e88abb16c015ac404d826d5bc35fd0aaddbce0a00000101563803556074052cf2e3, 0x4b182f1da55ce0d8006d000201aab55a028c6ed98135b16125cdc311f6740558e0514d2eb5dc5ab0e06fd8dd5a3ec0434b88a4fb731d70b1abed295addbb1c1bae7225aec286ee140db0623860bd8c94aa5f016e21b0b7d, 0x6d635aaad56babbd715fd0260036800100d55aad0146376cc09ad8b092e6ced8601563814534abeb997cb9487037f568fb010d2c9f6e63ae1635795addbb1c1b912d76143770a06d8311c305ec64a552f80b710d85bea04, 0x6c00000ed000d55819584aca3d96257202602ac755a028c6c144385cfab4045a027db9b5795ad8e448286ee1d087d1c0f889e0d800572ae0c101900000202ac7006aad5680a31b05157ec3013b66b62c208f97370c192f9, 0x35c0e80000102602ac7006aad5680a31b05157daa8f6588d001b2d8ac4bbeb7d825ba0e973b56bdb68047ae2bfd7f17f8360019c0a7596096be73b677cf00e80000100c3d9a000ab1d55aad0146360a2ac036bb99c17cd96, 0xabe0dab12e6ad204c0558edab5fc13d5a028c6c1453403d70168b62c042dc26e4509a002b7b6509abbf23e49c901340056309a13400576aeb5897704d00091d5f28ea1e120006d0d5a0209f058d5fbb4423460a043c2485e, 0x22414196164092c8c0f000003b4005006aad57c1b2d8ac5b540a2e6db781409d8eafeb7703af0ba75a6ad31b0500eb0613b6cda7dbf2c3744e05a8ea0da3838e0626498e976937a584a482401e09ac3826800002b6003556, 0xab40518d828abe191782ddbb95fc17aef5f37f6c6ad506800000d56ac40bc13800003b401b01301563803556ab40518d828abeb600ad62daab9abf827db6b76d0605c0ebc2e984d70b7ff5680803c4f8ebeaf5a25681b834, 0xddc28196538274a05a536f16004c0001eab11157cde5bb8b9c270000020d02a00603d612b280ab1d55aad0146360a29a55fbdf5b7045d6bb8c11882d5b156356d2f5b877965cae7b401340000100c07ac255802602ac7556, 0x17a0661300a0000057cbdab1ab556a5fe06800000ed00681500301eb095601b01301563aab55a028c6c1455f09ac55715a009d6356aad4bad70177ae6bccea7568fb0104f904ee63ae1635795ad540df63b2244044b5d850, 0x4e04c1a5d6bb8b561c0dfb1bab7668fb010d2c9f6e63ae1635795a7c2fc776837d8e44b5d850ddc281b60c4658e182485ec64a552f93a64602dc434a24c5edb0a896fa810fd8259a31a6261a91264adf582085e2d6714a6, 0x16db3193886c2df4fd9d706e811fa32c092c8c9313a6943112fa95d9b56805319b0f6780697b064bb2b5c69898c4c95d6dafea02681a83fafa6f481c4325268a01300000768006aad56aaf80ab1c0529a31b05007aac584, 0x6c2df5021fb35e04c94acd59966ac82e34cec2ee25bebfe1c0fbdba60ea342ccd90cc75850d1f9620fcd53f30260036800100d55ab12d8bb96121c6ad27cfc5f08df69656850008d5fb1f73112d76e187deee0b1bb42805e, 0x4703e22c0190000047da095f2c89210b6ad2045735700280036800101401aab55aac57716c58487037d95ead1f6021a593edcc75c2c6af2b4f85f8eed06ec9763912d76143770a06d8311963860bc9071929527402dc434a, 0xd55bb422837d8e44b5d850ddc281b632c70c1242f2412058c89d323016e21a5361160df5b7a04028fd092019038b3461a4203c310bf1638d2050000014e097e6701e000b9b6ad69adf5f58a01c00000768112aad5cab8032, 0x504447163353c4081b7c9d51008000687320080006d060d89db369f276e89bf381c1c4e768e0c63244a728fc66c94920a3b69d1619a9020320036800100d612ab55a014c66afb2bd5bb347d80827c827731d70b1abcad3e1, 0x40358401555aad55f5980521c0201ecb11a03a9ce1682c28ff02800368001c184edbf381da3a7dd160ec4cde9b5c00c5589db3139586d47501c0b08b318cae6038b3461daa7537b98301966e4fccf18868ecd996a96, 0x6ab63177c335ff80eff01706c002b4d6f7d0c5303836000005833047235dad42cc050000008060400556c013aad56805319b0f6792b2ec5dac12b4de762809c0000102601aab55a014c66af814b0f6792b2efafb5fd89820, 0x104f82c6af2b5bb4421120a03f0878490bcf284c02000000405006aad57c098205b005413ac80500d81fd69adec5177e07026000032e61ed7ada02e7ce053aca84b5d59d81f800002b216c556abf5b9665a8b880d9732ea, 0xb21685665dc5c6c2d782e7b7d79affb14bf006400001da155aad55fac55d6b4d6f60cc5177e04afec841003ac184edb369fc4e0a40cb7e744c91c093f33c620cded1c1cd1f136d26f4a494b28293e064006d0642c19c2ead, 0x43605000001ab5589733556acbbd66582b40c601000000201aab55f032082b101402ab218303f032000008190140196c2cdb08052cd590b14b32ee2e3616b9edf2c4bfe3d8fbafb040000008130140180cad859b6100a59a, 0xb3cbb009d5fac55bebb2efafe8542a5a05e12e5715970320000081300d55aaf819028082b156faecbbd66215b40050000015b0b36c25aa5980800000103204c03556ab557c102d859b6100a59ab20b32ee2e3037681785ff, 0x2b5b1ca79120a03a37721f2051441b000003b42e1806aad57ee2d9787037f568fb010d2c9f209543b98eb858d5e56b768453dfb1c896bb0a028275b86ddc17805828000006ab57fafac4c1380000201aab55a014c640a587, 0xc6402dc43616fa810fd8097e978c06d6b626c530400900000403556ab40298c814032b62c24b9b6009ec3d9e5d804eafaf9050bbd7129abdf78c1b028000007684b902804c03556ab40298caf070b65ecaead0104fb736af, 0xc644e805c51710d2870361528df50201e9c43105a94128802400001da00180cad8b0955aad00a632052c3d9e5d804e5cdb0051771784381bfab47d8086964fb731d70b1abcad3e1ddafc41bec7225aec280a06d8e1b7705e, 0x1889ed0cccb01000000ed000d55aad00a632052c3d9e5d804eaf8195b161004da0b54c62b6b04ad76a16f6085e0e16ee6ad1f60217c93e413b98eb858d5e569f0eaadda1141bec744044b5d850140419b632c70dbb82f241, 0x14310b1ba78e05d8098004168640500a000a6cfea7b996028006d3008c416d58a01200000ed000d55aad00a63204c0a587b3cbb004aed60b58aee5ed5b0bc2c2027ad70e06fb13d5a3ec0460884e4f94d9d70b082f769fd, 0x403556aff82004d6d010beaecbbd6b804c7f859b92c400a000003b4304006aad5fc046add9a3ec0193e84fb98eb858d5e569f0eaadda0dd05ec7225aec280a01e6db196386ddc17b1913a0161cdc43616fa812740b5, 0xc100240a43803204d6c005ab804c00001da182004006aad5b57757f87037f568fb006d2c9f427dcc75c2c6af2b4f8776bf106e82f63912d761405036c188e1b7705ec6486405b886c2df5021fb7e8ba6f6a9b3fa9ee65819, 0x5dd5fd7d3bd6b96a96d5c3b88b7807587a88c6d8857bb92b607fb9a15ecaf56ecd1f600da320b27db9b57912d77a90283e1d55bb41bb4470dbb82f0a0c6402dc43716c2a51bea040fcff0620434bf3480a00000201aab57f, 0x70dbb82f632016e21b0b7d032c402cd410cd61ed02cc0260036800187037da5ead27c56850003d5fb1f73112d76e187deee0b1bb42805e016db3193886c2df4042fa25378ec38666377cc0c800da000409e0801001aab56d, 0x31806400001598fa2d55c45c80a00000100d55abfd6d010be9783bd6b8c442cdc7b920c1885c6b04ba56c5650280036800101001aab56d5dd5fd7d6080260521c0dfd5a3ec01b4b27db982c6af2b5bb763912d761405036c, 0x6cb601fd8d252b358d590aca9e809800002b516ad900757fa5cadab860fc000016b80e96d5c33180e80030d5ab7f81d000ab9609880360000040981401001aab56d5dd5fd7d5e905161ec6d415a8c42c5569032b69ded96, 0xc3ecff1968a730944f232c274d6f54912679aedc36906c234b6401900000404006aad5b57757f5f406409d87598051722cdb896096d01300000566129b20112ff9f75f6c1f698140000040c81302801aab57fada0217d541, 0x5b1572bb58206c166a0d79b0eb200cadab201317dae93ef6758430bc0404c00001da001ac20085f561d645c3b8848011b4658bab4890501e6418eb93e032e3f578490bcf1839819000caf16ee908ee7b173a073fabb0ee1e, 0x43612811800da00217d4007e2dac51858d5ed1b769120a03cc830490bcf1840043000aeee1ada00b6c815000da00217d02ad5a28c9f05871fabdf8b462241407990678c1241180000202003556adabbabfafa02761253d68, 0xd5e56821837ddbb1c896bb0a0282bcb6c188e1b7705ec64a5405b886c2df5021fb0cd7cd881b3b04d7ef6ad803cba4118000020217d58702601aab56d5dd5fec2568ae75b96c582dab76402af0af608c1504327dab5ca844, 0xb055ec0282a0000040980800d55ab6aeeafebeac38235c8b36c12ef5b4d7eec805b87712bdacc72b5a35684327c08c006d00020217d58702601aab56d5dd5fc11acc6b96a8222d4bff74a1c0dfd5a3ec51b4b27db98eb858, 0xd761405036c188e1b772f00bd8c94aa5fbd202dc41fd4f6d866837d40811c00001da001804556adabb809823055506bfafab04bbdafb65bb30e06fead1f628c9f0214341637680a18808400001aad5fec2568ae6b618ded5, 0xb2ad402680000204c23def042b6003008aad5b577023054be9783bd6b8c44185c6acaba426000da000410ad800c022ab56d5dc04c1182a5f4d7eecd5d87037d74ead1f628da5d6b27db98eb858d5ebccad6ed06fb1f04112, 0xda00217d006aad5b6bfaee02608c150215b011d7784cbd2b987b5ed680ba6ac31a09b0e06fead1f628da593edcc75c2c6af2b4f85f8eed06e11763912d761405036c7e8e1b7705ec6481005b886fad8409800002ef738596, 0xddc163768500bc02db6632710d85be9fb40875c1bbf17c202009af75f401aab5edbcebc9fa2d804208ec3d8d054b46c35e1c04b743331b19d6c423800634c66bd82a000005642ccb5008c000015a823ec6da859008400001, 0x5f4ba5822381f0fd026607088b52ffd8d5900a2c62ff5fd80c1400000202009af7c0ebeafe2d1b1ab2166028b881100dadabfc110006d0224c7d2690e8b4130006d00030e06fb4bd5a4f8ad0a0007abf63ee6225aedc30fb, 0x92c8d92be1d9ab60b2575798accfea7b2344be7346d16a5c6ab9b333e70a653f307a110006d00030e06fb4bd5a4f8ad0a0007abf63ee6225aedc30fbddc163768500bc02db6632710d85be9fb40875c1bbf17c202009af7, 0xac4a6c55877e0c6ee1da097215c000fb36613abb856000006ab5721f75d4089b309d5dc29000d8cabc27000003b42b3ead27c00f57ec7dcc568896bb70c3ef77058dda1402f00b6d98c9c43616fa75c1bb2c274d294ab6f, 0x7e8bcabe8524be15ef4a0b43334814000da00061c0df697ab49f15a14000f57ec7dcc44b5db861f7bb82c6ed0a017805b6cc64e21b0b7d408fc5f09d706e7ec035560103cc620470515c8223f4acea55b7afa5667f53daea]
private def sub_c_0_7 : List Nat := [0x60a158292ea25362ac3da5404c658dcb9a756cd10044001b4000c381bed2f5693e2b428001eafd8fb98896bb70c3ef77058dda1402f00b6d98c9c43616fa7ed021d706e3114ab6f0103cdf8be1026bdc0355608e0a2b9044, 0xaae6cccf9c2994fcc1e828001b4000806aad0e06fb4bd5a4f8ad0a0007abf63ee6225aedc30fbddc163768500bc02db6632710d85bea040100a1775725cf7b94d9d73fb39ab39fb06e3114ab6f7e2f8409afa7e8bcab5a39, 0x20200355687037f56ecd1f600da593edcc75c2c6af2b4f85f8eed06ec9763912d76140798a06d831196386ddc1242f632274c8c05b88694d85bea043f60a1772e7ae559ef729b3fa9ee730b5088b60b23cc8da46897971, 0x50ef409af700d5581531bb66b22c6ad45a2c3afe5c0bfcb782b000002b60042fa0500f5dedd9026bdc0355605411ec3ac80a4002df04761781eff31408e002e25be6bac2c23800ad3571730440000056a5ffba40f4006d0, 0x680bbb383e8b2c06d6401b0000056c0085f40a01ebbdbb204d7b806aac11029056591712df586b3abc974e07aead757f852000004042fa0517656c04407a04d7b806aad61ec6d960acb46b3e025dc3382b000002b60042fa, 0x5f40a1deb5c63601aab541026bdc1fd7b62096c290005c80500a00000206c042fa0500f5dedd9026bdc035566abb4c020f6ae55c1aeb405dcba5f404d4f413400001010be81403d77b76409af700d558293550083dab935d, 0x9a414919259a1e098000c72a70a0290000021340d8085f40a01ebbdbb204d7b8065dc15af4daa5c8b7ac3d8dafa0eb6a852074000042ee09a06d7d02807b76409af75cc052c3d8db2c14b03df75e433aac3090ac00000808, 0x636c558cad5b41596ac5c0bfcea57903413ecaf568fb0075f6fe13edcc75c2c6af43482d6d15a7c3aab76837d8e8828c112d76140798a06d8cb1c36ee0bc8b71913a016e21a5361528df5b7a04502ff29c02608451d53542, 0x21815c006d060bab47d80327ca6d0d6e63afabcad037015b1d10239225aed6053a502158000015c84a6e02fbc04bfd85d650a40001d0265c8b8ed4826001b4000806aac0eabadeeace06c042fa0500f5dedd9026bdec3d8d, 0x5cc14ac3d8d636c558cda0acb56182af2afb7f18edc0bfc15b0613b6d6d9b4fedc1eaea42b9986fcb0dd1400bcae05a8ea0da3838e06263a2e9599ed26f4a743b21676416812041a0c090006840821040068404809000686, 0x5f40a01ebbd0496fae204d03776409af700cb9894847acb5617faf26bb5f41d0000020217d02807aef4125beb8806eec8135ef61ec6b1d612d76ac6075e409800001da01340d8085f40a01ebbdbb204d7b806aac0eab3826, 0x6200900000101004d7bafa051765de83d0480981d01b08f5a6d0acd03600000ed00740981201b010be8143bd00d55815db3acf7babab1b04171dd4ead006e689f6af68dbb5c79120a03cc830490bcf183981b00000413008, 0xaac06ec22d801004d7bd6e5dd5d6b3d72094c3cfbe035f60ac0055f00abdec18280000040d808026bdc035845b160ec05c45b555ab72eeaeb5c977844b2011d882fb3447dc1300000206c040135ee01ac22d8b07602be57a, 0x54090040135ef5b977575acf5cac1d80050c4177859032b6ac82fb6167df0130803200000806aac06ec22d805402009af7adcbbabad67ae560ec02fab88b68135d9051572da84327dab415dbeb80b457ddce04c00000806, 0x5dd5d6b9583b00b200cd86b3a045753100b209ac82fb5fe7df01308032001722dab560980000100c06ec22c8049558040135ef5b977567ae4b617d02a04cb940cd5c0897647b843b4c4f9caead03200000806aac06ec22d8, 0xb623fc7d80fd8e4a1102a1d22afe9e01b001b6eb7df56200640000100d61ec6ad461d75c09800b0d67406ae963759c0400000201aab0085f404d7b81badcbbab3824636066c380600000412006aac06ec22d801004d7bd6e, 0xc006b1ad95f6c1d3554103600003001ac6b66b101363759d75af8b1f756ebcb95a2aeed2d4160e0657f807036092bf83603200368024753ab40193e0b056b76875224140740fc0bce30120005c4b76f382400001ee1dc5, 0x64f95cee63ae1635795ad55bb498b25d8e8801b912d76143770a06d8e19960490bd8c89d323016e21a53614eadf5021af3d139c620b508c238d31d94792b8c782b000007682d90b35047fb9a025ab5e034672da9013000, 0x3ef6ec0ddd404c0af0613b6d6d9b4fe27201b75bf3a2800e0768e0ec4c4e4e8e2ada4de90b036c59841282436473946e44903200368001636b6459296514cd8cf1679160d800001da001ab1826b36c6d6cd625f176f568fb, 0xd76e187deeedda1402f00b6d98c9c43616fa810eb8376584ea7346d16a5c4e782b00001800d635b358809d9e5d75d6b38ff201b776e0f5b612e51258f28cb52ffb0fb6f80d7d81b00001800ed0ac604d6cb1b032b52ff88f, 0x3367975d7560b59eed807037ab7668fb00603f6393e5367e37305872c569f0eaadda4c41b9fd3678c8286ee140311c405e19a58db0880056df60688e4081f9f9dc6bba1b40d800da1ab40185827daa8ad0a0d5fb1f73112, 0x1fee6857b2bd5bb347d80368cc94fe93e537b9b57912d77a9028106ddcf87556ed71e0dda23860921785032cc64c8c0593a710591b082b6fa3a5022058daf39fb91c1124d40ec3403200003001da158d6cd6201004d7c558, 0xc0040d55605e06d642f9b3abaa51d75adfb5574bda42a074002c85996640d80000201ab1ad9ac40656658fb377fd721f7b0d67574d67aeac3d7de03032000036d000358d6cd6201004d7c558bb6066cf2ebacf5d40d859, 0x16df4f40c45169c26403600001800d56afeb756f5c597363ed52d406d7d583836001642df8366060d8005725cd6a6baaca06c0000080603a06aab587b3c2a976d86bb75d6b7ed55d6c1abfa15c0eb756f5aab8b2e415800, 0x1f603d916c7440a8748aaba7001c00001da00180c81aaac07415b1bab40201302f6cbb6eb7ed5c0a0db03b85d5a3ec0193e572827731d70b1abcad6aadda11498ec706e44b5d850ddc281b63866581242f632274c8dc4361, 0xc1d899bd6d2586d47501c074ad991b27c5654380e800003b419081aaadab45193e0b1abf7688468c140878490bc6b8078000020180c81aaac07415b1b04d568040365cc01f6c5db00b64ac6d825a896ec7cb95c5716d88ff, 0x1b400300103206aab007ac1b557357fb002582a576aea16407e0c276d9b4fe272f23b8806dd6fcb0dd13816a3a8368e0e3818989ca4c74bb49bd425584a480ed9c3c212181e0360e7dc03800c184edcfba0da3a7dd1086, 0xddc281b632c70c1242f63264602dc41646c2df50220c79e668622864e13200c80000201b6856303555ab06d55cd5fec00960a95daba80f60d8309db66d3f779bf2c3744e05a8ea0da3838e0626498e976937a584a480e80f, 0x32b9aabd5fdb176c02d875d5609662f2b1f5ad6a5ff04373983e0361ec0eb3805001b400081a00ec6807b65adfb540e314c0981dc2b11d5bb347d8030b24f95ca09dcc75c2c6af2b4f87556ed10811498837d8e44b5d850, 0xaeb5bc0cb1459963ecddff5c87deccdc4154ba56d56b0435ff03b0363180ebcb0700a0018d014616becfbe02bfe0700000100cb66ebdff11f80d87d676060640a5995d36a00a000027679758190000180080763403d6c81a, 0x280000300100ad5769b10ade01c07d9eb1eb300780000201802b55da6c42b7e65aad5c80235fbfe23cfbb07c06c3d81d5abda051753046c5666cf47501c03c00001ccb5587230500e0000300100ec6807ad900b5880e26a, 0xbca84f780b9e002000006b1eba53d5d5baed757f3625c56fc0e000003996ab5721ecd01626d35a97fec69f7b762a983e70ce35633c603ce6c0c25dedcee06400006003996ab572da6b32c7dff3eec1f01b03bdaba6ac01b, 0x732d56ae5b4c0bb033ef80d8380f000004036d000ad5769b10ade01f32d56b055c87b2c4008d7c07b1b0555680a00803363e5c81cbdaea7568fb0064f95cee63ae1635795ad55bb498ec704844b5d850ddc281c35c5, 0x1140495d8e7241ab5efb4672da9004000ccb94d73274b200140000600201732b55da6d7c020f6aacc4162340ae560ab7808ac6d5ac25836c4c62ad00fb1eb8ae2e70ce39cc25e765d20500200000d63eeaae25fcbfedf814, 0xd76e187deeedda1402f00b6d98c9c43616fa269020377f6c6824d8fbfe7deab5aa130429fbdee122c0d833c9c0641983d7901000000ed05b1994869220248a86867e114014042600d1ab47dbdf27cdb02c6ed00a00368122, 0x1b68001d5a0116c005b0800c2c13eddbb34ad6aa141abf63ee6225aedc30fbddc1402f00b6d98c9c43616fa1f86238f3af66c042e636755c0400000c007680045b0016c26ad27cf84019d70b1aa8ad0a0d5fb1f73112, 0x5cc53dcc808000ba42755801e000036d00020116c005b0800cebead0b04fb5515a141abf63ee6225aedc30fbdddbb42805e016db3193886c2df44d20406ecb09d34a528dbdf0d8faace3dfdb1a0115c01900f09d67810008, 0x2f23bab84255d39aeac00800001b6c5dbb1aba8075a801c000036d00020116c005b0963eff9f7b3755b568fb0064f8eb858d5e56b55037d8e44b5d850140cb1c313a694a51b78080b2ae583e0361f59ead303b5403ef6d65, 0x2e002ff5ff61f80c0a0005dec52be80f00000402005aacb618259e636c6aad5585d203800006da0004022d800b612ab58fb36b52ff9f70104edb369fc4e3fdbf3a20b2e0583c75201b7707603272c3eb3d5a6076a8072e6, 0x2e00000ed0008b6002d84aac021664b9b8a05eb2b1a1fb67ac38ff735ab401b4627dabc280e8dda1242f06c27959ead2eb01000000806008b6002d840112e6e288f5995580756773ac6ecf58701b116eddd507c03d85814, 0xb3d6c07fb9a15fab7668fb006d18f793e543b9b57912d77a90286eed55bb41bb8672c17850632016e21b8b61528df5b789a0fca0c6226398ca1abc8276275b4612800320000080400b5596c5700655cacf31b63556aac2e9, 0x1f600da31fa27ca8554ee6d5e44b5dea405853c1ba205814ed4180e00000403004010b356c005b0955847cb9b860640756dacec618dd9eb0e03622ddbbaa09d85b5d03200000ed0b86010042cd02eb6002d84aad596b5b1a, 0x2e066c7ad4bff634fb80eacb5ad8d314b3c07175d5a61ec4f01dfa5f6c1cf58596220100056dacec4c0e00000201b680045b0016c2019b1f7fcfb80859ab52c6d5601d59d8db0fb3c03701c45b32c1c2cd441fee6857ead, 0x228585f4c9c8fc1d137bd699855407000003b400355b70bab40185827daa8ad0a0d5fb1f73112d76e187deeedda1402f00b6d98c9c43616fa831021d706ecb09d6cd005558b19998e00200000100c0116c005aad610042cd, 0x629822c157097223d6ab0bb77757012fb3d6e1756ecd1f600c9f2a9dcc75c2c6af2b4f87556ed1087eb63837225aec286ee140db1c332c09217b1913a64602dc434a24c5edb0a94500df50220c0103112fa8d9a06a0fb469, 0xb1223d66002aacc6acf5871c8bac55562abf75576ed56155bebfd8e628b8b0381700000403004ab762447acc005596b5b1a04ec5189d8701d75efeaf961575407000da00040300400555aadd895995958d587b3cbaeafd6b, 0x752caf56ecd1f600c9f2b9dcc75c2c6af2b4f87556ed0ea4c76383764444b5d850ddc281b63866581242f632274c8c05b88694591b0a94512df5b7a043fc42955cdd79a088c1d0b1889b93855f01c0000080601cb600255b, 0xa1bb87e0a06d8e19960490bc3c31913a64602dc434a2c8d85bea0435e7f8854e78dcf34110b51125c88e933768e9e1a4b236e0d4541a799a05c00006da00040255bb132e566002aac0396c017b957caf08aa60c04ec3da5, 0x2e0000080600956ec4acc0055580755a02ec6acf5875d6038006d000c00402002aac03abcd5aab76265caccb95596f0af860c04ddeda5752caf56ecd1f600c9f2b9dcc75c2c6af2b4f87556ed0ea4c592ec706ec88896bb, 0x408ff2689ad36efb00b80000c0040255bb132e6e188f59800aab00eae55b40bdcaacb7856c0151555d57958d5a37f1715c536d6989f3a9d5a0380000100c0100155601d5caadd8911eb318d01cb0f5ad6c0aaaeb76c1f2e6, 0x67d40cdc1d9879028d501d0001705f01900001b680010097c80157d62156ec4acc01d72806ead1f600c9f6e63ae1635795a7c3aab7693106fb1c896bb0a1bb85036c658e182485ec644e99180b496e21a51266c2a5144b7d, 0x4e676681819001b4000806d3e4edd137e70383b136d2586d46ade0cda2de90b3663a3a80e03a553a0eee536b800ccc3962ac4e4e4d958977b2e6e1acc8bcde49f99e52db3991b2dc5837488e293c4edd9ab6f03249d39d4c, 0x42000830f35f4c6f05e0c9caddd2923048b15010800d0e5a010000da00040369f276e89bf381c1d89b6955bc19b45bd2166d700199872586d47501c074aa77153663a389c9c9b227e679a3b2365a37506a0676edbe05019, 0xd613c3181d032cdc10ce51a42cf58bd74a48b4f1b4ec2608a81b6fa709b4ead489131d82991c352fc80c800d0e088110000b852c110006bf5589dac36a389dcfba0d3fa80e03a52aee899bc5e225ac4b3820ac00a010d7c, 0xab7625660135d55d56c5ee01b63587567062ef6b6d72be52e6e188fafac42ff2e2b1d6a5b1017c184edb5b66d3f89cb58e2201b75d4b7e586e8a003816a3a8368e0e3818989c9d174accf156d26f507d4e8723828581dbad, 0x6a3a8368e0e3818989c9b23a2e9599ed26f507d4e88242c0ed363ad0d618c3c1121baee44740a8188040c80000c00402002aad5b6add8959803ae500d11e04ec6b0e032bc979b31bfce740980000c0076800400555ae500e, 0xd8e4a08905021fbb9269098b8074006d000201807004be556ec488fb9404d7cdd74f400aab56d5c56a57c58e154b556600dacec543edf5621808fbddc02b57e5cdc3c184edb5b66d3f89c1496b1c44036eb7e586e8a00381, 0x5d16957c01dbd2ea75680327db982c6af2b5bb43aec7250448286ee0bc9348745c1e8426c70e87180740000100db400255bb1223d6600eb9403409af9bae1f701002aac2a96aaf8acf5b58aae2b1c0675680327db9b5795a, 0x2b4f87556ed0ea4c41bec7225aec280a06d8cb1c36ee09217b1913a016e21a5361512df5021fe21479c3e3ca7f825c1080000c00768004be400aab5ca0262aaadd8911ebe6ebad559803806d67adac543edf56218093d4b9, 0x26be0552f9abe056eb87d5ab7d58801d0420880b819026001aede94f408800006003b400e80400555ae501315556ec488f5f375d6aacc01c036b3d6d62a1f6facb95d16957c015ae57c9d4ead1f600c9f2b9dcc75c2c6af, 0x5d24d2f9002aacb8abfb10b040e3042d8d5a3ec0180827db98eb858d5ed2cad6ed06fb1c50112d76141b60c470dbb82f63252a97c05b8804ad850237d02a0000300100956ec4acc01d72806df297370c47802aad5b6b3b15, 0x5d357c0a817bee1f6ebdfe7b404c0000100db400a804ab76256600eb940340988f5d24d001556abf2e5825a5be570d8835d0449e9d4ead0064f82c6af2b5bb4950500d81780b80000db4000804ab76256600eb940340988f, 0x5c56381f00f03961f568fb0064fb731d70b1abcad3e1d55bb41b845d8e44b5d850140db196386ddc1242f632274c8c05a4b710d28933614eaa51bea047f9338d69b77d80540000100c0380255bb1223d66002aad72806813, 0x40dbdeba7d02f52244d0555c4c94254f82c98807800d0e05c0b8000b85480b800dc4b0da8c1975614419816a0605800006da000402002aac03aadd8959804d8d59e60959c4780dbaac2ab6b0bbb72e6e1b05aeab6013b5d, 0x26c6acf30560800aab56d11e036eab0bbb72e6e1d67aeab6013b5d5c56a5b31d1c4e4e41f0ee2d6388bced2c19b45bd216586d47501c074aa740b04f0c70653607f01e35185572bdd6c0894e51663499b24127e93f61e10, 0x2726c8e8ba56678ab6937a832a743fa1602c9b03180f6484fccf15e68ec8d96a961bb8b1db9e246e05db7d3288ea2029891a0b038ee8040001706301700001b6800102adae0069f276e89bf381c1d8999980e00956ec4acc, 0xa01400006da000402002ab7626ab2cc11f2e6e180e026c6acf587b6003582b04bb77541f575bdd5cab6d67614c2d6c0276bab8ac75a90800570613b6d6d9b4fe270525ac711791dcdf961ba2800e05a8ea0da3838e0626, 0x5db78c0b00000c00402556ab76118c2d8af6054006d00020134f93b744df9c0e0e0255a56c58470b799d4de36303fef9813001b4000e9f276e89bf381c1c04aab582c10b61c2d8401e00002801aac03800004ca799401044, 0x6de4e59191166a04aab55abe75ed6c5847523fee60170326153f49f03a0000356bae0bc9735db032000033047235aeedaf202e003680060020134f93b744df9c0e0e02555ab6d67630c66add89b980e1664b9b4d67ac3ba9, 0x9831b362727ed1c9db7e703b474fba2c1d899bd293336c8409556ab57cebd81d5b1611c28ffbcb7318301702e0036800100c0109dac36a2df9c0e9fd40701b5c0074583b1362ac4e67996e0cda2de9b313f68ea5b161e2, 0x5c4b325c8110e405d7cdc5b3a0840b800da0dae0069f276e89bf381c1d8999986bc5589db313966c4459a8d87ba084006872fa05c0000602c04c0bb1803b6240b00000c01000b1963156ee62ccb3d61d7681d001b4000806, 0x6a3a80e013f33cd1d91b2d52c447163353c4dbccda9302c05d6c565ab0c1410aea93f7313f318ace0580068730c084006d000c004026276cda7c9dba26fce07071396d70031362a6464459a81202acceab55caf6c62c4dca, 0x3a2c840bb18b137300ed65ab0ba80b800da0004030046cc94b4f93b744df9c0e0e02555ab3d5abe6296e601960a3e51c45a02e0036800100c010078136438309db7e703b474fba2c1d899bd36b8018a809556c4ed989cac3, 0x27355999e2a01e04c0a81666f178894e521fac5a733502eb62ae57b6316257101d5992e6e55c3b8a044550f10e438acebc10d603c006d000c011b324fd3e4edd137e70383b136d2c19b45bd01202a85961b51d40701d2a9d, 0xd5a4f87dd69ab806851d5602a75c2c6afaf65681beaad8ec60896bb0a0cb050386b124e97101d5992e5a55cab877154a0116442a950b6fb3aaad105380260036800100c0130613b6d6d9b4fe276fce8a00381da383809626, 0x7be16376b6c0240565cdc502c75ee19ef542b32e66aa68c28357ec7dcc44b5db86ddc1402f00bc64e21b0b7d408f8525837632c4c0e82701b61c323fcbc776ef31f9412102758170000056c56b668c4c0b000da000403004, 0xd8fb98896bb70dbb82805e0178c9c43616fa811f09d706ecb024b2324c4e9a5294496c62c4dcc5c4b325cdc502c05ee55f25f2036c6a89662bcabebfc35a80df64d136e05c00001da00100300f026c62c4ae2d5a3ec9f2d8, 0x5e576c0d0453ed731fc87e0723126825f02e00000a947e80d4374ce7f26dcd43e9034003680060924491c3041f0ba4263cabb75f5fe06e3f2fd00c800da00100300101fab47d93e026b61ef858ddadb009015d54d18506af, 0x3a000035db0341140d000da00180200101fab49f0fbd9ac8409ad87bfb98eb858d5e0dda36aaddbb1d96112d76140878a06d8e1b7713a09217809632694c8c05a4baac055c429424cf85b0b7d40805eb3d5abe6066b5d70, 0xa02816c037ddae19cb6ee092179960c4c64c8c05a95710499b8b616fa81010ae9bb61140f00200001800804ab68112fa955b000aab56db132e56613e7c3732b801a5f36356adfd6016940ede31307f9fc8210007f53dcd0, 0xab0ba6af8085e2c6d7502db1378ec72cc0d84a804000008004032d8b080345b3e4010003681124824098cc5800600002001da00180be0801fab49f0fbbe6c440155bb98022ab0032b4d2ebdd6dab5b98eb858d5e44b5dea4, 0x44224de45fa264ac010003b476f57b96d8e088001a926224d09821001b4003004003ab47d93eda216376b6c024b62c26aa68c28357ec7dcc44b5db86ddc1402f00bc64e21b0b7d4080dd9613a694a52ab2386083e001d77, 0x1fab47d93eda216376b6c02405eab5825b161355346141abf63ee6225aedc36ee0a017805e32710d85bea0406ecb09d34a5295b592802c11b352f808ae15940ea41204c66d0acdb3cc19405e39a0c44489a80b378109821, 0x4000eb80802e00000804146f7eae2d80100036800102f82007ead27c3ef66ed1dcc16357b46d55bb763837225aec280a06d8e1b7732c0bc04b1913a017559c45826c2b61bed84408830010c42c666638002001b4000804, 0xdcc44b5db861f7bbb768500bc02db6632710d85be812aac1259181706ecb09d6cd004b60b2569ab804ebdd7f5de82d0d5576bf582eda9b3fa029020115e73906247016a664c5c15bc841881093bc31acc180a00003c01017, 0x3404c00001da00180405868dab49f6aa141abf63ee6225aedc30fbdddbb42805e016db3193886c2df40900ab08811f0d5602e0dc012ef41757eedaf3ad6ff174885ada03c0000100c013680080b0d1b5693ed5428357ec7, 0x27c0202c6ed6d804813854be6c440c800003b400405868dab49f6aa141abf63ee6225aedc30fbdddbb42805e016db3193886c2df40900ab08811f081706ecb024b2324c4e9a555601ed56bf827afac8487885acf56979019, 0x225aedc30fbdddbb42805e016db3193886c2df40900ab08811f0d5602e0dc01013b996280ca0b5b570e5cd8fb88b52ffadead6191fe5f94362158b01aacec1009800acd67aab2cd5c36080d000da001802013b9802b568fb, 0x202b4f93b744df9c0e0e02555abf85402ae1407800da0004016ad1f60209f058ddadb00955601404eb2d5801a03d79d7d014000008060097309480d5e2c6d74d6701a0036800400c0040405868dab49f6aa141abf63ee6, 0x70a008079980afa7c9dba26fce0707012aad89db31395b15a6ae57b5ded7eafed8bb60576e011858ea411d876360aaf081500194db28f502a003680060020100780ad3e4edd137e70383809002b095816c2efab804c006d0, 0xb1f7fc2a802001b400300400202b4f93b744df9c0e0e0255580101503203d77d5fdb176d79d6b5d568566adab240480000405c0640c800af75700caf3627576bfaef032002ae57dad6bbc08d5d0320036800100c01005013, 0x9a402800006003b40026ad27c0235781706e44b5dec770c163550a00a0cb09d34a528dbc24b23dda1787d929b98c6c83241b3d4ed821842a15b46004217e29848ccb014000020060040280781370a04ae658a1feb6ae1cb9, 0x1e000036d0008006c52dab872e6e22dead6036ac55c25373356ecd1f60200b85627c86b73058d5e0dd0595a7c3aab76ec7440cb0896bb0a0281b6386ddc4e82f63269402dc42946c2dbdbea81408ff0055f30fc3110ca5f, 0x46e36223bde14c07c3080900001b68001008daec5400d3e4edd137e70383b133330d783368b7ac54b0da8ea0380e9713b662724a6cf305609572e61129ca418690b366c4fd22ec369d8401036f66a9f4734897884c81e061, 0xbd2ea40500000c00768004b144a6e6584aac0256d5c39737116f56b01b5600560c276dadb369fc4e0a47fb7e745002f983070367b68e0e608c17131393a2ccf156d26f41ad0b00f6484fccf19368ec8d4b28c22237316335, 0xd8fb98896bb70c3ef7700b6d98c9c43616fa8100b8376584e9a5294092c8df0ecd3d77a589816130c18c25ee2147f902ab10b231101a5f7f93482100f00000403004005612ab0ffbe6c6c0a59eb600ca5cd8fbfe7dd7dde0, 0x1f7bbb768500bc02db6632710d85bea0402e0dd9613a694f8766d8aab95598d814b0f6796ac4506403d7db055367f4fbdb7ad6fe6ff81c07363df84b91896c03f012001b4001001d5a4f8046af2b4163768500bc203550a0, 0x6c2df502012be759ead20571e1f9fd8c44be04cc703f8dd6348a12b5f09d6edcce11c699f281885c2d67397018b09804800b0f67975813001b400200200201ae612901202b5693e010163555842b428357ec7dcc44b5db86, 0x1881f8b1d898dc23e5cdfebab70d6abdb57f6eed0a0186c0280000200201b68004b0955ae6129ab8024056add9a3ec0401727db982c6af06e569f0eaaddbb1d96112d76140248a06d8e1b7713a64617b1934a24c02dc4294, 0x1ff62447cb9bfd756d2bdb7537a409000da000803001009562ab567ab404ebddf3b09ab7668fb01005c9f209dcc1635783708a56b556edd8ecb0896bb0a01245036c70dbb89d3230bd8c9a518e016e214a3616dedf50201e, 0x300000300100401009009b0961ec6b1b632b52c4dca05f5965cad55d570eff5a15b40540000400200803009b0955abdd67ab404ac6ad45ab7f977ddb5e6ba6b58120000100080600555aad567be6026c22f9db0bad7780a, 0x5dec66cf0325da7af6a8c3bd2059835ee753ab7668fb01005c0793e413b982c6af06f624ad075d55bb763b2c97244b5d850092281b6386ddd70d9185ec64060c200b710311b0b7d3fcac40580000830c22a705427bd31cc4, 0x4020115d4b36d080f00000403004b08b32c7dffb12c3f01b1b3ef55aedd58b32b92d08c37b75c2b900c1f603d04aa9020030000cf360040000cf02003c0068701803000001008008036d0013612ab01202abe6edd58, 0xcad5a57d80c00194cfbdcebfebeab000b00000402006aad6100480b59963eff9f70195eeb3acdb436d171d9901f5c2d42fb60780c0480000c01000d8459963eff9f7b1355987e0301803eb5d70acac4d79afbb056856680c, 0x600000806da0b32c7dff3eeb5003af901f676f6dea753ab47d80827c827736af55256b63b22225aec280fcddd4fc0180c006003632340180000200600355abdd5fac0b32c7d89b88b52ffb0f0160330180b00155da1b07, 0x5a3742fe2fb5e77f8018000080180080200755804ad8af7572b4b5f00ebbecf583b04c6d8cd89b9423d7caeabfd636ceb1d6197f1792ddb1c01c0000400401800d56012b62bdd5cad2b2005aefdab60eb92ccb120500181b, 0x1201d8f81100002c060040880400000b0080306180f00000daa80c0000140700600e026afddb5e402c0000300581c0480000603802d7f00e000028030060000200100c00aab0095b15a6ae00300eb9aafed8ac176ec6ad4, 0x5bd666c64b961370ec6aebb4a102f18ffd5bb347d80802e6949f209dcdabc1b81868cc97556edd8eb0062125141bb86687e1a2df5b080a00000c0200500404800806ab009ef980abfc3fc47d890140000180500560009000, 0xc917ceb3d5ac8e3fc09b035e4bac0a6ad1f6020d2d9927ca87736af68cb79106c7225aec2810bbd3bb926a9b21d4ea2e2330040005be450280000080200a00c0700900c010066d002430d6c2e60695601381cbe75680980a, 0x543abc1b9fa3ded1b556ed6580b0896bb0a02809d0c49e4634b19f040f1b80200000e0400780e01abe00b55a00e000080015b00280000100603802812008018016d00180240381118602ae65d75a97fc47d8dbeb80f24b0f, 0xa0096adf5c93923238140080180100001e02d1e8fb02e825548453f50d8030000200440580c00c0140500301201007ed0024004070025ab7d724e48c8e052c6dcc00f5601381cbe7568098ffd5bb347d80802e6949f2a9, 0xf020004012cd0020000800102200c0600b]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7
private def subTree_s : CTree := (.leaf 11 11 2047 63 2894 112 sub_pt_0 sub_ch_0)
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 746529 453408 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 746529 453408 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 746529 453408 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
