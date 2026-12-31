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
private def cube_s : List (Nat × Bool) := [(57, true), (135, true), (29, false), (30, true), (71, true), (43, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 746529) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 453408) = true := by decide
private def sub_pt_0 : List Nat := [0xf0630006e24b0007904b0005d04b, 0x6306300053063000330630002b063, 0x5547100003c1630007106300065063, 0x558710005d671000556710005d4710, 0x59c7100055c710005da7100055a710, 0x5a4710005e071000560710005dc710, 0x5a8710005e67100056671000526710, 0x49681000494810005aa710005e8710, 0x5d88100055881000498810005d6810, 0x49c810005da8100055a8100049a810, 0x5de8100049e810005dc8100055c810, 0x526810005a4810005e081000560810, 0x5e8810005a8810005e681000566810, 0x5d491000494910002d4910005aa810, 0x498910005d69100059691000556910, 0x5da9100055a9100059891000558910, 0x49e910005dc9100059c9100049c910, 0x5e69100056691000526910005a4910, 0x496a10005aa910005e8910005a8910, 0x5dea100049ea10005d6a1000556a10, 0x4a0b10005e6a1000566a10005a4a10, 0x566b10005a4b10005e0b1000560b10, 0x4dac100049ac10005aab10005e6b10, 0x5a0c1000560c10005dac100055ac10, 0x5e6c1000566c10005a4c10005e0c10, 0x566d10005a4d10005ded10005aac10, 0x59ee100049ee10005aad10005e6d10, 0x5a0e1000560e10004a0e10005dee10, 0x5e6e1000566e10005a4e10005e0e10, 0x5e6f1000566f10005a4f10005aae10, 0x5ab01000567010005a5010005aaf10, 0x494618005ab410005e931000569310, 0x518618004986180051661800496618, 0x51c6180049c6180051a6180049a618, 0x56661800526618005a4618004a0618, 0x5aa618005e8618005a8618005e6618, 0x4d8818004988180049681800494818, 0x49e8180049c818004da8180049a818, 0x5e68180056681800526818005a4818, 0x494918005aa818005e8818005a8818, 0x596918004d691800496918004d4918, 0x49a91800598918004d891800498918, 0x59c918004dc9180059a918004da918, 0x56691800526918005a49180049e918, 0x5aa918005e8918005a8918005e6918, 0x5a4a180049ea1800516a1800496a18, 0x5a8b1800526b18005a4b1800526a18, 0x59ac180051ac18004dac180049ac18, 0x5a4c18005a0c18004e0c18004a0c18, 0x526d18005a4d18005a8c1800526c18, 0x4e0e18004a0e180059ee18005a8d18, 0x5a4f18005a8e1800526e18005a4e18, 0x5e931800569318005a9018005a5018, 0x5565200045652000554520005ab418, 0x45a520005985200045852000596520, 0x4605200059c5200055c5200045c520, 0x566520005a4520005e2520005a0520, 0x2d4720005aa520005a852000568520, 0x596720004567200059472000454720, 0x45a720005987200055872000458720, 0x5e27200045e7200045c7200055a720, 0x5687200056672000526720005a4720, 0x4d4920002d4920005aa720005a8720, 0x4d6920004569200059492000554920, 0x4d8920004589200059692000556920, 0x4da9200045a9200059892000558920, 0x55c920004dc9200045c9200059a920, 0x5e292000460920004de9200059c920, 0x5e8920005a89200056892000566920, 0x596a2000556a20004d6a20005aa920, 0x460b20005aaa2000566a20004dea20, 0x4dac200045ac20005aab2000566b20, 0x5aac2000566c20005a0c2000460c20, 0x4dee200045ee20005aad2000566d20, 0x5aae2000566e2000460e200055ee20, 0x5ab02000567020005aaf2000566f20, 0x45662800494628005ab42000569320, 0x49862800458628005d662800496628, 0x49c6280045c6280049a6280045a628, 0x5e2628004606280049e6280045e628, 0x5a8628005e662800566628005a4628, 0x5d482800494828005aa628005e8628, 0x498828004588280049682800456828, 0x5dc8280049c8280045c8280049a828, 0x526828005e2828004a08280049e828, 0x5aa82800568828005e682800566828, 0x5d6a2800596a2800496a2800456a28, 0x566a28005a4a28005e2a280049ea28, 0x5e2b2800460b28005e8a28005e6a28, 0x45ac28005e6b2800566b28005a4b28, 0x460c280055ac28004dac280049ac28, 0x5a4c28005e2c28005a0c28004a0c28, 0x5a4d28005e2d28005e6c2800566c28, 0x49ee280045ee28005e6d2800566d28, 0x5a4e28005e2e28004a0e2800460e28, 0x5e2f28005e8e28005e6e2800566e28, 0x5e3028005e6f2800566f28005a4f28, 0x5ab4280056932800567028005a5028, 0x5d47300051473000454730002d4730, 0x358730005d67300051673000456730, 0x45a730005d87300051873000458730, 0x51c7300045c730005da7300059a730, 0x5e073000460730005dc7300059c730, 0x5e67300056673000526730005e2730, 0x5aa730005e8730005a873000568730, 0x5a4a300049ea30005d6a3000496a30, 0x45ac30005e8b30005a4b3000460b30, 0x460c30005dac300051ac300049ac30, 0x5e8c30005a8c30005a4c30004a0c30, 0x49ee30005e8d30005a8d30005a4d30, 0x5a4e30005e0e30004a0e3000460e30, 0x5a5030005a4f30005e8e30005a8e30, 0x516a38005ab430005e933000569330, 0x5e8a38005e2a38005d6a3800556a38, 0x5e8b3800568b38005e2b3800460b38, 0x560c3800460c380055ac380045ac38, 0x45ed38005e8c3800568c38005e2c38, 0x45ee38005e8d3800568d38005e2d38, 0x5e2f38005e8e3800568e38005e2e38, 0x5e93380056933800569038005e3038, 0x5dea400049ea40005d6a40005ab438, 0x566b4000460b40005e6a4000566a40, 0x4a0c400055ac40004dac40005e6b40, 0x45ed40005e6c4000566c4000560c40, 0x4dee400049ee40005e6d4000566d40, 0x566e4000560e40004e0e4000460e40, 0x567040005e6f4000566f40005e6e40, 0x496a48005ab440005e934000569340, 0x5d6a4800596a4800556a48004d6a48, 0x5dea480059ea48004dea480049ea48, 0x5e2b48005e8a48005e6a48005e2a48, 0x45ac48005e8b4800568b48005e6b48, 0x460c480059ac48004dac480049ac48, 0x5e6c4800526c48005e2c48004e0c48, 0x5e2d480045ed48005e8c4800568c48, 0x45ee48005e8d4800568d48005e6d48, 0x5e2e48004e0e4800460e48004dee48, 0x5e2f48005e8e4800568e48005e6e48, 0x569348005e7048005e3048005e6f48, 0x526b50005a4b50005e2b50005e9348, 0x5a8b5000568b50005e6b5000566b50, 0x5a4f50005e2f50005aab50005e8b50, 0x5a8f50005e6f5000566f5000526f50, 0x5e935000569350005aaf50005e8f50, 0x527058005a5058005e3058005ab450, 0x5e9058005a9058005e705800567058, 0x5ab458005e935800569358005ab058, 0x566d6000526d60005a4d60005e2d60, 0x5e8d60005a8d6000568d60005e6d60, 0x527060005a5060005e3060005aad60, 0x5a906000569060005e706000567060, 0x5e936000569360005ab060005e9060, 0x526f68005a4f68005e2f68005ab460, 0x5a8f6800568f68005e6f6800566f68, 0x5e936800569368005aaf68005e8f68, 0x526f70005a4f70005e2f70005ab468, 0x5a8f7000568f70005e6f7000566f70, 0x5a5070005e3070005aaf70005e8f70, 0x569070005e70700056707000527070, 0x569370005ab070005e9070005a9070, 0x5e937800569378005ab470005e9370, 0x5ab480005e938000569380005ab478, 0x9c462010b9462010b90620109906201, 0x99882010b4462010ac462010a446201, 0xb9882010b1882010a9882010a188201, 0xbd8a2010bd4a2010bd882010bd48201, 0xb44c2010ac4c2010a44c20109c4c201, 0xbd883010bd483010b4e22010bd8c201, 0xb1ca3010a9ca3010a1ca301099ca301, 0xa44e3010bd8a3010bd4a3010b9ca301, 0xbd8e3010bd4e3010b44e3010ac4e301, 0xb4e23010aca23010a4a230109ca2301, 0xaa0c4010a20c40109a0c4010920c401, 0xb4cc4010bc8c4010ba0c4010b20c401, 0xac904010a49040109c904010bd8c401, 0xbd904010bd504010b4d04010bc90401, 0xaa4e5010a24e50109a4e5010bd64401, 0xb4ce5010a48e5010ba4e5010b24e501, 0xb4d25010ac925010a4925010bd8e501, 0x8a506010bd645010bd925010bd52501, 0xaa506010a25060109a5060109250601, 0xb4506010ac506010ba506010b250601, 0xb4d06010ac906010a49060109c90601, 0xb4526010a45260109c526010bd90601, 0xbc926010ac926010a49260109c92601, 0xa4a260109ca26010bd926010b4d2601, 0x9a507010bd646010b4e26010aca2601, 0xba507010b2507010aa507010a250701, 0xbd507010b4d07010ac907010a490701, 0xac927010a49270109c927010bd90701, 0xb4e27010aca27010a4a270109ca2701, 0xb4d28010a4928010b4528010bd64701, 0xaca28010a4a280109ca28010bd92801, 0xa4a290109ca29010bd648010b4e2801, 0x62883110bd649010b4e29010aca2901, 0x62c8311082883110728831106a88311, 0x628a3110734831107308311072c8311, 0x62ca3110828a3110728a31106a8a311, 0x7b0a3110730a31107aca311072ca311, 0x7314311083ca3110834a3110734a311, 0x8c1431108b9431108b5431108b14311, 0x628c41108bd631107b1631107316311, 0x72cc411062cc4110728c41106a8c411, 0x734c41107b0c4110730c41107acc411, 0xa354411073544110a31441107314411, 0x73564110a3164110a4144110a394411, 0xa3984110a3d64110a3964110a356411, 0x73145110a41a4110a39a4110a3d8411, 0x9b54511073545110a31451109b14511, 0x9c145110a39451109b945110a354511, 0x9b1651107b16511073165110a414511, 0xa35651109b56511073565110a316511, 0xa3d651109bd65110a39651109b96511, 0xa3d851109bd85110a39851109b98511, 0x8b14611073146110a39a51109b9a511, 0x8b54611083546110735461109b14611, 0x8c1461109b9461108b9461109b54611, 0x9b1661107b166110731661109c14611, 0x9b9661108b9661109b5661107356611, 0x9c1a61108bd861109b9861109bd6611, 0xbb54419073544190bb1441907314419, 0xbbd64190bb564190bb164190bb94419, 0x6a8e5190628e5190bb9a4190bb98419, 0x6ace519062ce5190828e5190728e519, 0x73145190734e51907b0e5190730e519, 0xab54519073545190b3145190ab14519, 0xac145190b3945190ab945190b354519, 0xb3165190ab1651907b1651907316519, 0xab965190b3565190ab5651907356519, 0xab9a5190b3d85190abd85190b396519, 0x83547190bb14719073147190ac1e519, 0xbb98719073167190b3947190ab94719, 0x62d06210729062106a9062106290621, 0x73146210735062107b1062107310621, 0xbb1662109b166210bb1462109b14621, 0xbbd86210bb986210bb5662107356621, 0xa314821073148210bc1a6210bb9a621, 0xa3948210a3548210835482107354821, 0xbb968210a3968210a3568210a316821, 0xbb988210a3988210bbd68210a3d6821, 0xa41e8210a41a8210a39a8210a3d8821, 0x82927290729272906a9272906292729, 0x7ad2729072d272906ad2729062d2729, 0x83527290735272907b1272907312729, 0xa31472909b1472907314729083d2729, 0xa39472909b947290a35472909b54729, 0xa31672909b1672907b1672909c14729, 0x9b967290a35672909b5672907356729, 0x9b987290a3d672909bd67290a396729, 0x73149290a41a72909c1a7290a398729, 0x73549290b3149290ab149290a314929, 0xb3949290ab949290b3549290ab54929, 0xab1692907b16929073169290ac14929, 0xb3569290ab56929073569290b316929, 0xb3d69290abd69290b3969290ab96929, 0xb3d89290abd89290b3989290ab98929, 0x6a92831062928310ac9e9290b39a929, 0x731283106ad28310829283107292831, 0x8354831073548310b31483107314831, 0xb4148310b3948310ab948310b354831, 0xb3988310ab968310b3568310b316831, 0xb41a8310b39a8310b3d88310abd8831, 0x73549310ab1493109b1493107314931, 0xab9493109b949310ab5493109b54931, 0x9b569310735693109b169310ac14931, 0x9b989310abd69310ab969310ab56931, 0x629283909b9a9310abd89310ab98931, 0x6ad2839082928390729283906a92839, 0xb3148390731483907b12839072d2839, 0xb3548390a3548390835483907354839, 0xa4148390b3948390ab948390a394839, 0xb3988390b3968390b3568390b316839, 0x9b14939073149390a41e8390b39a839, 0x731693909b949390835493907354939, 0x9b9693909b569390735693909b16939, 0x9c1e93909b9a93909b9893909bd6939, 0x73549410b3149410a31494107314941, 0xa3949410b3549410a35494108354941, 0x73569410a3169410a4149410b394941, 0xa3989410a3d69410a3969410a356941, 0x521020004a1020003a1020a3d8941, 0x4b9020006a102000621020005a102, 0x64902000639020005b90200053902, 0x4a1820003a1820006e1020006d902, 0x6a182000621820005a18200052182, 0x5b182000531820004b1820003b182, 0x539820004b9820006b18200063182, 0x6d98200064982000639820005b982, 0x5ba0200053a020004ba020006e182, 0x6e2020006da0200064a0200063a02, 0x63b020005bb0200053b020004bb02, 0x4210a00064b820006e3020006db02, 0x6210a0005a10a0005210a0004a10a, 0x4a90a0004290a0003a90a0006a10a, 0x6a90a0006290a0005a90a0005290a, 0x6390a0005b90a0005390a0004b90a, 0x6c10a0005c10a0005410a0004c10a, 0x4218a0006e10a0006d90a0006490a, 0x6218a0005a18a0005218a0004a18a, 0x4c18a0006398a0005398a0006a18a, 0x6498a0006c18a0005c18a0005418a, 0x53a0a0004ba0a0006e18a0006d98a, 0x5c20a0005420a0004c20a0005ba0a, 0x6e20a0006da0a00064a0a0006c20a, 0x63a8a0005ba8a00053a8a0004ba8a, 0x6c28a0005c28a0005428a0004c28a, 0x4c38a0006e28a0006da8a00064a8a, 0x6dc0a00064b8a0005c38a0005438a, 0x6c2120005c212000542120004c212, 0x4ba920006e2120006da1200064a12, 0x4c29200063a920005ba9200053a92, 0x64a920006c2920005c29200054292, 0x543920004c3920006e2920006da92, 0x4c21a0006dc1200064b920005c392, 0x6da1a00064a1a0006c21a0005421a, 0x6c31a0005431a0004c31a0006e21a, 0x4c39a0006e31a0006db1a00064b1a, 0x6dc1a00064b9a0005c39a0005439a, 0x64ba20005c3a2000543a20004c3a2, 0x63b2a0005bb2a00053b2a0006dc22, 0x64b2a0005c32a0005432a0004c32a, 0x543aa0004c3aa0006e32a0006db2a, 0x4c3b20006dc2a00064baa0005c3aa, 0x6dc3200064bb20005c3b2000543b2, 0x1640000014c0000013c00000124, 0x1a4000001940000017c00000174, 0x1f4000001dc000001c4000001ac, 0x8bc000008ac0000089400000204, 0x91c00000904000008f4000008dc, 0xcfc00000cec00000cd40000092c, 0xd6400000d4400000d2c00000d14, 0xf0c00000ef400000d8400000d7c, 0xf6400000f4c00000f3400000f1c, 0xfac00000fa400000f9c00000f84, 0x100400000ffc00000ff400000fbc, 0x102c000010240000101c00001014, 0x10740000105c0000105400001044, 0x10bc000010b4000010a40000108c, 0x110c00001104000010e4000010d4, 0x113c000011240000111c00001114, 0x116c000011640000115400001144, 0x11ac0000119c0000119400001184, 0x1234000012240000121c00001214, 0x12640000125c0000124c00001244, 0x128c0000127c000012740000126c, 0x12b4000012ac0000129c00001294, 0x12ec000012dc000012d4000012c4, 0x1354000013440000133c0000132c, 0x1cd00001384000013740000135c, 0x23d000000f5000000ee0000043d, 0x15e]
private def sub_c_0_0 : List Nat := [0x32a6d4608c3be002bcd761a6a3d4e08a55c0017cafa5f677d56800af2ab5572af1a634c00511a2b44800511af15d28a511001446bc574a2744400579aed446895110015e6bb511a22002bc8d51a6ac2bd800af35d94757a, 0x280b19528b355c000efaae554002bc5741c4aa4005121aa77d540005ceba1749c13be00288d771a75dabcaada2aab80c2aa5f8229751df550355472a90fe0694d28c11635400511aef5dabcaad030bf28a9df33caa54d07f, 0x53cbe5799fe064b4d4ea8b11ebe400579aed5d2bc0d3538a79478e2280a755b0322a6bcd810995f200288d155babd4ceae900034c590ae1322757fae800034c4708a15c2c9712e7000bb5699a311ea9557800a235e28a99d, 0x11ea447c9325eeb047a8f50015e6bb57851eba173a9caf6a394f2e95f20697d1fe13cc1555953036a2d7c800af35d94f57b51cbe40d28f5cea71742e9164bb5699e033caad6e08f064a757d000af35d947ae7538ba1748b2, 0xaed4454f57b51c1f5478ae164b9d4e5155d0be47aadd5dab4cf0afa53a67447aab538000192dc33cbb023848616be800578ae95ecff09e60a54d45aa51e806d4faec22a12185add001446bc574a2ac216e99d280bc152910, 0x34c4508e5cebbc4c89d5b43e400511af35dabc57453d5ed4707d5554568b51751e500ceaae58ca955788f13a27948af55bab9c7cac02214617f08f0015d94f0f95863994c048600b30aa0f9000a4d6aa9c5ba002bc8d3, 0xa235e6bb0d3ae823d4f57b51c1f555515a2d45d4789d5ba228472e71f2bad489a4546518aa2f9220be95b13213ca7d6e800aed446ba2aaa2b45a8b95453c4414b2c0064121802fa0015e16b2ce3fc54d82af90014617f154, 0x52cc14192d60015e6bb0d3ae95e14e29eaf6a383ea8f5aabbc4508e3bea456993255cbacd22a3228519670e22a6a51828325f400069d79aeca3c452dd11cb684cad353d5ed4707d522be88a1325f2002bd914166a7c8a000, 0x5ca6797c8001a75e6bb57851ebe84cb032a6a714f57b51c1f57c88e53ab9819048166bb15281b5f200069a915b44c8451145ccbe400579aec34eba5785ba23ebda9e51e228470f95d6b68d20995465197cad659cbe871153, 0xa702ba9c9541321f400579aed5e14f08f51a1f83eaaa52ca514a940530a5c7387d0015e6bb28f11eb9d4e29311e002bb5745ba23d4f2d6526a75732f9090ad98511011e002bcd76538a7947af95dab4c4729d5cc0c8242ec, 0x45a2b800511ae95e2bb5790fb5de97d15a2d45e8c526a6149e98d28a654a699d2aa694ae9ad2ca6d4b69bd2e08a0bcaa08f001446bc574af35dabb8d351eaaa8ad16a2e1f4710f458c44297d18a614c699533a694d69b537, 0x5ea780007d0fea740051228067552a9c0015e0a01400015e558298000aa149a96000aa47111058ca4c005741e844000578ae81f6bb8e222023cef8d51e82b9528452a8388000d3af223cefb0a5c02c4452b02a800184307, 0x3bea7175ab65315eebd29f53a4c94888b386aa84d2d65bac0d4f2d55c012d722e145abb4d0aa35f039d7caa45c8002bb87d030be40007d09612c005770fa11570000af054d6e80054ea9873ad6000b716ca9e554002bb87d, 0x56eb917d0345f8a9d528e303ab3d5118854e0017d29daf4b7581a9e60a26cab2fc5deb54d201c386bb976aa25668b0732cc5f80003e81c0380014ed7a118b817dae15dab4c581a15dcbf00007d092bec00579aeca357d000, 0xa24a61538d45f4a76bd2b756c500ce88d58c2c56909b60cafd7a29e1f4bd5538003bf4484e2b75d6500ce88d58cb4858ab70002706a2fa53b5e8462d95a4aa94f0b1160c1585add5c0b396694656e0014c1df514a715b2eb, 0x28067570ae4592beabdaaeaf4abc4eaf55f20797eae10001f40f01e000a743f29552e39d64af91f4bf564800af35d9462e400077ca051233ab194e08d1a82c57d2d25c2a757057a5ca2404da9260cbd14f0fa5eab84001df, 0x1ce7817cac8228000efae15f4bf975a94af6a9c192ff5224c94f89e226b696ea9e60a44c0057baf4acd6d2d32264c94f114600b556704728cb348980011c705552ff0005014e2ae13cabd7f000a234597e00054e77e892b6, 0x1c8c1d6a89953c5617c81e5e444c0007d06a560000d3aeebbd6289913a56073b035794628c8e3a354768dd1c132002bdd7a5c012c592ed3427817c2c85f2c1c001fe11d5eebd2dd2acc0d4f2d55c012c592ed342a8d55af8, 0x1a746d8380053b5e97d8b45da685622ee136555722a1032bfc002da5a6a797dad55e400089ae13bf448a019d538b255bae457800170aa73bf4497e5175f55eebd2fe5d644d720d453e4c94888e382bfd481fe228a99528e7, 0x54e0d08980054e44d4ed7a578bac482940fcb90462aa5e4ac553800226a76bd2e154e240e0aff5aaa7981ab15baac4001dfa24bf28b88f606b4558d195c146972b0761147471ace58a8b40e2ed562002bb8d3a38c2000577, 0x52812976ad333caa8001101aaa4d5b08d5a426d832bf5e8a787d2f55620014ed7a2203554991354ead97a88d5f2b497e89b1f4afd550001380d16929411aa9c0007d06644c001dfa2444d548e2220b18880005c244d5e294, 0x5da67859800aeca695e000220a95552fa1a8a6158ac616635549abc56cabc4eaf55aa3d5700f5000351720b35fc2794a2ed5a60c8242d25d86795e0001a62295880054ab18880d5526a7564d7a5c82c5552b1138b497608d, 0xbe40f2f85dcb80ac2d55c2001692e53fc2c9612ed3c0b440003409407576ac90003d5720d4162be95384a03abb5550000360c8242ec1ea000880d5526b1952aaa5f435059a985c8ac47aaea5787094a2b60641204f2ec, 0x5ca2c44e08d5a4264000d5526a50cea98562ba8d01c2542af14ea975a250972800aeca6d688001664406aa931eab91552c95f55eebd29f54c4c96b0e7522ac445aea520bf0725175a28b488ae1132b21741e05b8bb4ff099, 0x526ad9740d411abe9752d253a0c1689c30600015fd7aaf6be83f03052aacc99030000a7418a9157e4c95f8001aa675742985caac43f2ea578709790000fb5e6bb28c5327094d07f51ca6c462e80002cc880d552626545a94, 0xaf635045a9f5d4b5847511000264880d5526a2c6a2fa53b5e94aa9716039d85ace5c1444000b32203554989956c675742f257e2c42428a132000599101aaa4d5b19d5d00c14507e5f4af2bd88b53eba96b08e57e000880d5, 0x5c8ac43f2e65f4b82bdb0baf412d6680022035549d1152826459acdaf4a994e8d45f4b340009922035549d7a53ea9873ace5c012d85aa60015ec582fa616b340eae0544b38c42cd0002cc880d5526675742f2a221f97d2bc, 0x166b3572abf132a2d4a09c11ab484c80054cbe966910166b955f8991aa1f81a01d5daa897dace1ccacca22e633aba04c8002202cd66ae5af6351532a600035549ae45cabc80dab65d80c9728001324406aa93a22a5166a98, 0x16070d85ad35c044d808300002cc4c9105bab4145aa657eb3572ae65e4a7982ad8138ac54c0b300034e92af20015de922e60015e291ae50015e6912cd0015da90abf0015e2902a60015e68fa8b0015da8f0b30004406aa93, 0x13ebd40d0000fa12424800aee0cd6a845092bdc24800aee0bc19af10660003e81a034002bb5795d467d4d87f034a354d28c116068000992804414c2b15d450cd02a13400004c940166ba06a08d060be9750b153a11abd2d1, 0x5baa295b07e538ba0a1800060af959099034aa56ea8a56ca70e12e85781f8598001324406aa93034a515b2dd060270192e403400182b0253c0c000099220501740b3060a60d02b15d450ce12a15780640d29d092bd2bd2f9, 0x5c81f9530005debe556a93580b555f0305baa6abdafa53a071492a2262620a22975660d14d800af4a757d28c1a8a61589df5d6bf94d000af4a757d2a053e23898a91518000d02a0120a2c002a056277d75a9c3400004c81a, 0x136be81829d5bab455b1405120000d2f955aa4ebd29f03c39d51a9a000bbd7caad526b556029b57f5e94d29d062a4144afa1a822d502bc562bf975a89000be556a93af6a997d29453a07168aa22806214babf0015ec4dafa, 0x2ae61d76acc08c55c002ef5f2ab549ad522006958a8a530a6cfeaa6af4a7d4e81e264be951a912aa689662ed15eafc002ef5f2ab54981a514264183005baad980a9c090ba14d8005debe556a935aaa2488099562a614d57b, 0x512bf56aacd530b91588903bf5e8ce8315280c1552dd59caa80009c060c016e8b159cb34002d55de691448005debe556a935aaa255fac034055d58a981380c1802dd162b38ab8003beadd75ae45fc5017d29d0381f94baa2, 0x55a0014ed7a06050d5aa8b580ab5692ec600a9d7daed5a6679568001602c4aab0b5c0ab4002d55debe556a932ae70d44ac428cafd602aa514a804857a518a755f2fa3fa0c8aaad35c8b3057955000bbd7caad526afd60157, 0x616389452e3340505659881ceb294f84aaf6be96680052cbeabdd7a096b80182b50927844cabc5baba55f80056a264182dc5ba7095b1e1000be570af8af4786bd8495f41240029daf40c0a1ab555aa61588902aeb805a2e3, 0x5484517d29d0fd5e97209b118b716800056a266bdd7a53ea749929159c70574adc228450001c1386ba9670005c0c2ce1ace548be4d22f83480017030b1c4a2966946386b2d67141540441668005c0ac573ae25f412967000, 0xaf4a7c992913c27f418ae45cab99482e93c055964000af4a757d2a45902c87baed556780f0000aeca65730000344406aa935f55ec45a9f5224c97280056a2654e87eaf4b457209b5d20c16eae20005557030b1c4a28d2049, 0x28caa8a300052c2cd56afaaf75e9492d52aac014d847518b906a292000a5956afaaf75e825abf5cea606a2cd340a48001555c0c2c712d05c6b20d02b1548be57c01e1f4a48d00005a05557030b1c4a295a849132b897d57b, 0x530b904f0f911cb4d7c81e578ab9772fd52811c0d8325d82780014652455ebd29d06212d7d2e41a8b34d0157000b804da98168ac4482e32ae001492d52ae5184d890530518002962aaa48fead52ae70d69ab3224a2551a9f, 0x60559642d551270d770e6160398002c25f4b4d59afb1ecb31510e61cc0014b28a0fc3e55b0345c8bed56aed03ab200029d5f75e969aed136071560b45feb515680052cad545aaa000a71740f9000a594eafa0343515aac0, 0x3fc2d000296034b02bdafa1382c059aec600a9d691315f6acd7699e1cc0014b57b5f4a283f2e41f2ad81a2aa13250c73030568b50ab2c82642c16aaef566b300e1445440d000296af6be94507e5c8231480f956c0d04c943, 0x608c0cfe911000a587328a068a49530f6000a580d2b558055c4f57a1682414c09c118b48580b15dcc2d44ae01cc0014b57a068069602b5af6be95a2d45a23994c2e4168ac43f2ef5d6070a02a252e620c3acc2221195f2ed, 0x645594c2915ca685482ed1ee2bd61114000a59452b9000a595b2aa0003d8a1a8b1f2a9d4580052cae55380052ca2d45800132a788899e2865617d57aaf650c0029628650c00306608b74cf0005c95e9732d111851000030, 0x572690192924580014b29d5f55ed4f9a403cbb95184b5aaaf8471a2540a6cff2ed458b5873956598690002912244c898ad357c7f95f00052ca294eaef096b517711459a690d200052cbbd7d57b53ea295aabf228264991fe, 0x660017229853a1fd7d08e280a71570e655e2747a0003beaf1589c25d42380029d5f4aa91629e2860d55389d5622396d07f000aa01a8350015debb579af15d14782f5601fc1aa8d60cc106a153540a947a0350003dabd0e6, 0x5f75e962d7b310a895700055c3d2bd0f653ca604f99e5c95ed7d07e52ea554a1132863915c1c2284acd69ad422450800296528a500029652aa54000f4af43d94f29813eac4482db55c002bdafa1ecbe40e0332a60003e833, 0x5d47095800052c3dabd0e656ab00ab9a455e000a98f6286aa953ab7562505522a10003d14ba97000a78a109c60ca5c00158af426c4fa982840014c2e41e95eabd8f62a627d7d29e33c44c3f297284a840caed55c3d00029d, 0x55eac14ead1288b380c8190000657c81c066064001135a61194e87e52aacc989123feac97619f032b1157019000a754f1ff284679832cf064acd69a95224ab9770f83fe0014f1ff3fcc18ff80055ebe95e57baf40d558aa7, 0x2220640e30761147419add59e67d4e913af4aeebd9311caae9511421f0bb8892d33fe0c80eae454a2700e800572a504e1c2530ae1589ff000a596099f000a595e83300023c0e51a0674640e00055145c19800550bf00e000, 0x5a6bb5631a3038002bd0f6288a2d4b81c03ab481988d58c070000f4162234002a833a0cc000f411a074000f4038070000f6286aa950ab7032070002af53c4440c81c60ec228e83303abeabdafeaf4a9c1aab103200157a9e, 0x562b681a8001ed5e94eaaf5c8a417288d0000740f0330015e80e01903a001550f62a6a78a1b0628427c232a403ab656901911a505782ea066064002965401180057aaf63d97d29e2264456e81c0fcae54a29703ab482308d, 0x5baa4818aaa1f23e00029653e3940009d5de27c0008b2862740001d08c22c000f453abe86a0461161fd4e08e08c0007a29d5f4352bd8351f222c4580054e22c4580052ca304580053abe86a0f911aa414f14306a22d5389d, 0x2845100001d0fe5080011228044c0008b1324480001d05e444000f453abeabd8d41ca118992915ca3e0a1ab959cb99751575a845423aef0300797b2ab0360bc0007d030060005770300bd7781800050c7b57a0342648899e, 0x1f2a880015303a274d22a1000274a32970000754a295000118a181a5c012c179a05386915529400022cffa9a518000a228b516000a99ff556a2c001a3af67fc0019f5f468c0001d53a67c0008b03454c0003313eb8088913, 0x58ab14002ba1eeb14002b857aa554baa1554a895f000116ae873abd00054cff8e5574000ffaa35700015829056e0004599f55cac0000f45caab80028b54ea9c002a554ea9c00153558a9c0028c52aa5d50aaa544a9400153, 0x590b4168000346b3d680001e826967800516b2164000590b3d6400054ab3d6780013abcd6780058ab21640001162754dac8000b8088913284b14002c5516a2c0028b590a2c002c6036b2000153572b18002b758ab14002be, 0x164bc000297542aa9512ec000b6575aeb000b9d58aeb00022c882e7000b45712e3000b4d6cae25c40016d9a25c40016d19f522b6c002ba1164c96d0005b244ca12d9000ac1752d900027d70111226509698005a0bb568800, 0x5e0bdd7b8005e4bdd7b80057abcd65af7000b814baa1554a897980057aa554baa1554a895e800288bc5772f2000a5d70111226509788005e0bc0002ec5e0bc00001d096bc0002e35d6bac002eb5e0bac002ec5e0bc0001a3, 0x5c4b88002c55fcbf8002b8030bf80008b1f0ae0002fd30e61c0003330e61c002b806627d70111226508198005f0bf17e8005f6bf17e00058c1217e0005f2b157dafb00027580afb000be57c80013a8b17c800516b097c000, 0x5c012d709e059639d82800aef5d43e85160800283d08a12a0d810009993366724a600002baa2f5fe00069d75170bf8002f752ea5c002952bea5c005752be57c0029552ea85552a252a0017b9875fcbfd7b8005c4b1d7f800, 0x340b3424ab5616389452c459638d60932382a455987e5c870400291566a74fed7a5b82315980056a264712ce342704f0ae93fa0c8ab2ed5208b47bac2382002bbd7503e07c0001a2863d872d7a132691161563fc518ab88d, 0x605594eafaaf6395162ae52068073ac41eeb09169fd4d87ca2b30800007023143034690a304b5c0c2d4eaae458b98478995ba0c0ab2b9438b718342d3e409da7b07000aa0eab060015e0b9adc00119238a53566000aaae0, 0x3226440057826e4dc004ce9ad338000f408c2656e830286a757d0d43487f516035af6394994cd3dc48dda4ce0009812fcd699a0003e86a0d40007a0ce998000fea803f04addc42d00007023143034690a304b5c0c2c4cadd, 0x276ebe8880052cebdd7800af04ec9d800ae95e06e8dd0001184cadd0605580d143348ae54eaae5cc3e09b99169941e8442ca120007b57a28c12cabae107d41e1a5080001f41f03e000088118249cf41c00577044088002a8, 0x13d27acf64d73d0002b3038118a181a34851825ae06162656e8302aca757d57b1ca8b15729034039d620f75848b4ab8495cc23cfe8f9264ae50e2dc60ec21564a969f0b66606a04f33a6b456a1249064d11730c1c000dd, 0x34039d622e02ae126890750270ee898000fa1d43a8000527e1a8d1200085a7acf6000980f7c529ea0007a03506a00242c738cc0702301a286690a304b3402656e8302acc15163079e91f0ba0674d8d3d83800aee1f433867, 0xa300017234c63029a8b8001e81184cadd06050d4eafa1a8690fe8f803ec12bd8e5264ae683d16769458004cd4c097d27ce78e345541466a2c002bb87d0c5454000d3102204005136a34500004628651825a9d5f55ec0d0e5, 0x5848b67b4ce85b2a582d16750ea0000462865197004b616a757d57b0343941a9a01ceb107bac245a7f5572e61f04406e93b746ea0a79379753f68b829102db1d4000a2f4628b8005c8d328c3188a43168c0005c8d318c094, 0x29e0a65d36c102ea06dd1820745e16507a32002ba103206001540eda30002ba0ed1da0006d0db8d636c00574af03686d00053abeabd8460343941a9311f007c4cadd06050cd22ae5cc23cfe9465c012d8595634039d620f7, 0x3d05351c00040e8d51b00036e8c3c5a34002ba93326600069d751002000029d08cab97330403450cd20f803e2656e8302ac23cfe9465c012d85afaaf63941a9a01ceb107bac245b3da6713185b4509d8dd60aae4883a3, 0x26344c0001c08c068a19a428c12cd029d55c8b17308fa364c49880008c50c0d1a428cb8025b0b132b741815653abeabd8e506a68073ac41eeb09169fd55cb98479311f34767b51199d0b689b512620009b9916f6f168e51d, 0x1ceb10062b992a139202e06160e0990995ba0c07c01f8cd1ce42b07a2724616cd69d895583800038118a1a2c53aab94830491ebeabd81a1ca468d214609668073ac40189017030b5720e04cadd060c147c01f22146440133, 0x607f67b4cea440014e84655cb997d57b03439499290a3f0b43ad206d84ee9080008ca757d57b034394992ae5210b68a52000147a41d1f000a01414fca3c0000e0462868b14eaae520c1247afaaf60687291a348518259a0, 0x5848b57308fa4748a4c23b47538a85a6fa420000e046286068d2146096b81858995ba0c0ab29d5f55ec72a2c55ca40d00e75883dd6122d5cc23e90d229ad42432b68a460003e8650ca00023143034690a32e0096c2c4cadd, 0x286690a304b3402656e8302acc15163049f724689d130013e64297c9f4d467d800aee1f4394fa0013e67d4fb5013e40001c08c50d1601a3482656e8302ad23d2029d55ca417d57b1ca46a90cfd28c12d7030b34039d620f7, 0x34ae64a84e60923d2014334851825ae06160e14eafaaf6394d00e75882656e8302acc149922c55ca407c01f2200308d307a4344e16cfd99d358be4fa9308ed1d50b4df38832a61699190b84cc942c6440b070000702301a, 0x106000698ba1740024251fa4e0023ed24a4c0024acad49b486925250015663e47e4db490000f453abeabd8d41ca118994879111d2338755044b290a4d9e91f8339264dacfa91800a269363ed2100152eaca4da260000e046, 0x45b48a16ca93fb3d8e0a912ae441823a8a2d449a887502719a39cbe81eacc44529a54e868e2103d4de62a52b750002ba10aa560014b3796f20020dc033dd4a80013732345dc08bc17420e944a2a520007a0c5a5000069883, 0x1eeb0916d2285b2a55cd2509d49e931c12ae124fed1901aab1d41032414a8d63a23e27aa3c45249f1de38a7c7500000e29d5f55ec2301a1ca4c8a1a2c55ca407c01f132b74181a45cc23ca304b5c0c2cab1a01ceb107bac2, 0x132b74183052204cc4029d5f55ec0d0e5286690a304b34039d5722c5cc4dc41b85a32000fea5f3dced28b000038a757d57b08c068729322868b1572901f007c4cadd060c1247d234806917308f28c12d7030b2ac68073ac4, 0xa520000e046132b74183052204cc4029d5f55ec0d0e526450d162ae52069216946096680739561f2b9a8b4e7a33445a88758cd39272b85a32000698c49ca000b84e39ce5be72000af05bcb78009c739272a5f9c60000e046, 0x7500000e304a461180d2b991e9029284ea4e50cd2146096b81858995ba0c0ab29d5f55ec72a2c55ca40d00e75883dd6122d2ae1257308f60a7f47c01f2213da913a81004cc9880d5594646d903a524c4001fd7d497cf7452, 0x2f93e98cd2f00034c66d2e0015dc3e8570ae0000e04603450cd222c572a75570f8220e8683d2c6d128440d2d0003d0230995ba0c18294353abe86a1a41f0ae68394c6954b0004648e294a910008cd1cdd451900119639255, 0xa453318cd7b1ca8b1572901ceb107bae02ae124ab1fd5cc4c87c01f572c1296937323425a63db01b41c3285d558ed252b4ea609485e0dc600ce475d2d000aa0758eb0015d0758eb0015d2bc0dc1b80002b8baa5f4c00052e, 0x2f93e98248f480b80ab84953aab9162e611e5587c01f5f55ec72ab9a5a36e8c10323e491a64a5a0e17601c2c69c6b006ba25587c4a6d309614b40057423e47c004fa0381180d143348518259a0132b74183052f92454eafa, 0x8087c602000038c1291846034ae647a40a4a13a9329d5f55ec72943348518259a01ce2656e83060a4c9162ae5203e00f91026324616c658e53f68cd222f933296880266e28988000381180d143348518259a0132b7418305, 0xaf606872aae52068073ac41eeb09169fda5a4ad401f88c9162945316f34b4000f41574c40004603450ca304b53abeabd8e534039ce0ae0616ab97308f1f32a68a0dd27701083a1c7634b400296762ec40057420e41c0041e, 0x3fa51825ae06165597d57b1caa40d00e75883dd6122d9ecc155c8f826e644d652d8cb1ca7ed19a654ce914fa2f9472844cc637420004a9922942998003fb4ca7acd6a64000feccd3dd14a9900008c50ca304b5c0c2d4eafa, 0x4fb4d8002a81e43c8005741e43c80029d5f55ec2301a1caab94814328c12cd00e75883dd612e6a244ae9a379a634d40040585c65e9a00055065ccb800a28d467ed199f54b40001c53a11957143458b98478995ba0c00d1a4, 0x1e82a69a800038a74232ae2868b17308f132b741801a3487f4a304b5c0c2cab2faaf6395481a01ceb107bac245b3d9769c12ae3e68452aa234710852da6b196395193dd48a054cc750de63c90d1e54da229d6a100023bc71, 0x34851825ae06162656e8302acbeabd8e552068073ac41eeb09169c111e4c948957953011081074394d6995376a34483a8138cd1ce07bcd56622295b7aa700014b37a6f40000e04603450d160f953aab9730dd276ec69b800, 0x96b80ab849558a755722c5cc23c4cadd0607f5859565f55ec72a9034039d620f75848b67b191a714e67ed19a654ba8e3a06f23cabe0003fb5ec7292b5007e232458a514c5bcd390000714e84655c50d162e63586449b81a, 0x5f55ec729a01ce705572e6952d4602139afb03e32c72a6703c0004628651825a9d5f55ec0d0e534039d622ae5cc23c992912af4483a8138cd1ce07bcf56622295b7981e00154194afa002bc1392720000e046286068d2146, 0x5f55ec72a9034039d620f75848b67b2b9609494271c12ae125828f9a100355657ca554468e21081f4e632c729fb464f7250814ea23ccb44f097a98510adb42000300adc90a8948bada002bad6da240002301a28651825a9d, 0x9ce6b29c083256a00fc4648e316127d31af8e04cb813816ec5980276600000e046132b741815653aab8a1a2c5cc0695c93ba6f02d6e02769f5f00001c08c3e00fa9d55c50d162e611e2656e830034690fe946096b8185956, 0x5ba0c182c727daa096e4739f05d28400060923c0e5234801187c01f53aab8a1a2c5cc23c4cadd060068d21fd28c12d7030b2acbeabd8e552068073ac41eeb0916cf657349427527a4c7047c910a1036e8c10324647e9952a, 0xafc0000e29d08cab8a1a2c5cc23c4cadd060068d21fd28c12d7030b2acbeabd8e552068073ac41eeb0916cf660b4a481d1c420e152fc64a114ce9cccc9fb465c517caf80000e29d5f55ec2301a1ca50cd214609668073899, 0x66020099d7c1b44de88d2da72fbdc55316600000e046132b741815603450cd222ca5b5fa32c72a674b40001c08c2656e8302ac50d1635153abeabd81a1caab9481a428c12cd00e75883dd82875027199f04e43123a032b2b, 0xa675fc0022d44aa04fcc58afc00235d2daf800234c6a4c34b400131038c1291846034ae647a40a4a13a93d26286690a304b5c0c2c4cadd0605594eafaaf6395162ae52068073ac41eeb0916ae611ec14fe8f91f007c884f6, 0xafd2a6489c15cc23d829325724427da242f7451a882aa690b8401331e465e8dd1d76745a149ea42515214800af05ecbd80008c0695c84c09d2ea4e4d04dc8ec2d302a152f937d800001f42d05a0015deba84c09800232c72, 0xa2d196739da504f823347397d476724e549cc605d0bc6012c475a4f66f604000f408c50d4eafa1a8690a30f857341c1f451a3a0000e046132b741815653abeabd81a1ca50d162ae520690a304b34039d620f75847f57030b, 0x714eafaaf61180d0e5286690a304b34039d5722c5cc23d480db20648dfed8300036e8c10379b6080001c08c2656e83003450cd21fd28c12d7030b2aca757d57b1ca8b15729034039d620f75848b62c4a9922bb582932, 0x3402656e83060ac0267965b080018257c038118a181a34851825ae0616ae4010381f007d4eaae458b98478995ba0c0fe9565f55ec72a9034039d620f75848b6bf4919ed49cbda242ae12614b5101a0a956581b0560c09d81, 0x32ecb20282ab0c002be1431ed5e82581a1ca39d625275c0c254e93252236e8c10379a3c8cbc2083276a3247135ceb60e11f2131f9d6800aea69cd3800af0592c2800af04d09a000ae95e06b8d70000702301a286690a304b, 0x1a86907c2b9742cae83ad800149c4cd7ca4a5eca18f6af4069551a428c12d70309616891491fd2ac3951608d2aeb84f00e75883dd6122d5da7056ead8572eb6c358775900d958243c00014b3ac7580009b99179b61c000f2, 0x5f55ec0d0e52868b157290348518259a01ceb107bac23fab81858f803eae41c57eaf8b9847a2d9233dac04a92f6892932ed3823e488581b0835c9a5859389b91d850604db4d39e075ab61081ac808b60000f408c50d4eafa, 0x248cdec48000381180d143348518259a0132b741830553abeabd8e526539e724e549cc605d0bc962cdd27d88000a757d57b08c0687294328c12cd00e755cb9888514a68fbc99d810000718248f00549c230995ba0c0ab29d, 0x458d454eaae5cc23c0d1a43fa51825ae0616beabd8e552068073ac41eeb0916c919ed2a5769325221d409c668e72f9f051d1d1621309eeb13148c70bcb14638002e4656c409b8a6699628000f6af4a74730e555e4c930865, 0x132b741815653abeabd81a1ca50d162ae520690a304b34039d620f75847f57030b1f007d5cb040040e2bf57f5b123e93d7c5cc23d16c919ed600bda242ae12582b5105560406aac02663ac118e000070230995ba0c0ab143, 0x348518259a0132b741815660aa757d57b1ca4c9162612481963234c4e05c19ecdd09f60400577aea13c278008cb38538d1d000c1247a408cd1cd5981c08c50c0d1a428c12d7030b5720e2be18ea32cc1404915b00000e046, 0x34039d620f7132b74181565cc3e00f9106084dcc8d09358d31ed9891d0cb685d8b4e2daa32c720bb6300023a4e29963958b00013cd3b2d65a002394fda449bd3850bb109aa3cd8a0009f53c502b100024c4910381180d143, 0x92ab9162e611e2656e83060a3e47c01f572c1197bb0a0e5bd0b58d74c194080982a32961a31a7e6034522ac13000069898130000b7a167d563400296760ec00001c08c50d1629d55ca424c119922beabd81a1ca690a304b, 0x26650d1629d55ca408cc91034690a304b5c0c2cab2faaf6394d00e75883dd6122d5cc23cfe8f803ea00fc2718b142d109a713036e8c51b7b66247432d1300002781c08c50c0d1a428c12d4eafaaf6394d00e7588b8185957, 0x5ba0c182943034690aba2c1f2a75572901f007d7d57b1ca441822802569c63250b09ecbe70baf4c26e2054d42985440001c08c50c0d1a42ae5195c8f8a0f00e0503e1480018248f48149a4c23bb18070230995ba0c182910, 0x2a2a08960983f0646849ac8c948a2c00d10907a98907438e81d89971300018248f48063abe01c08c50c0d1a428c12d7030b5720e098a2c53aab9483309304651dc91132b74181561f007c4c0a4698368a895100007023099, 0x2a22600004c09b340a880060923d2001c08c50c0d1a428c12d7030b5720e04cadd0605594eafaaf6395162ae52068073ac41eeb09169c15cc23c992913fa3e47c01f92a13983b30a4f4996c1319232608ca3ba3b6067158a, 0x55ca40d00e75883dd6122d3fab98990f8220d328bccd85b4506e93b74653c14cba6d8205968008c552d8380060923d2001c08c50c0d1a428c12d7030b5720e14eafaaf6394d00e75888b1572901f007c4c18e01846a1484e, 0x53abeabd8e5458ab9480e75883dd6122d5da55c249325223e5730f803e441824959ac13a16d20698cb654d281004cd27b7b8ef1c4c925c50476a88c798764812714f76f3a8f932d000118a1946096b8185a9d5f55ec0d0e5]
private def sub_c_0_1 : List Nat := [0x605594eafaaf606872943458ab9481a428c12cd00e75883dd611fd5c0c2ebf4a92f6b9847a2445aae5a8d14054ff6171064243ca2b3b33d4cbc00261a2a070230995ba0c18281a286690a304b3405c17030b5720e0fe956, 0x5946200054b8d2cb40030491e9000e046286068d2146096b8185ab90702656e8302aca757d57b1ca8b15729034039d620f7584c14fe8f803e26183ce38d71a6be1704c20308d32dafd24654d8049ecbc4c0000381184cadd, 0x56a124990e72484404cae5588355730f7582ba57695645ab08aa8005f55eebd0653fa9848d1e5462621994ab3d6032922558703c0eb3b7582002ba0f01e00008d1e5768620000e251439d4fac1af66217d04a094000c40e3, 0x29ee79aa8801425bc9bbaa4652565aa243aa87222b2f0015e0b41680005c1273559f054126c6792a8c9650005c93d2acc7c49c19cba4d112e53d8eb59190b04000d312e25c001fd2aab81858e25f55eebd0315c835166a9f, 0x5953444b94f6aa5a197b309653e02621c624734ca0f064a3018e8277444cc4037d2aa00192b9a16ac94000d3aea2d45a800706f3c6052b624c480006718ec75980001a631c63800538ab197b2f000a59544735c8b2a68897, 0x66465000296550a48fe95756a069452a6af40c57229d5f4a7d72a9028c12d7030b340129620f7132b85732e92acb0857aed264b2c71abb612490329104c2cb6322313ca5548d188500a0a8f3323dd1cc062553b50ec14ac1, 0x4bd43a88256484c964e32f466932324b64fa9b23ba330012664927565e00233c9545cc9400575ac4c480053aa96b2aaf2ca000b069d55aab8b280053fab356eae53ca7cb0400194482650002faaf75e832b044c24c89211b, 0x8cce818224123657d8056e6646228905d8f6d116e3af001252332ff7400011fa4191ee780046391ea069d55964ae0d26b9a0012b63a22e7060029d22e45c0013099491f4eaa5d59a24b2ab056eadec4ab824e8f31fe39a57, 0x2bc0023232d31149247c7049b4e940b25876001281ee2203554981a5140c97209baf4a7572a9053e48c990992ac7f98224123657d991880bad116e5598f6ec0002503dc4406aa93034beabda9f2464cabd0992aca28191fe, 0x4db3b67d17c62ca4c000d3aea244488004a07b8880d5526069450325c826ebd29d5caa414f9235cc23c990992ac7f873aa35963ddd7ac27610edcf23fa7556689c70438b7237325412579409f944aefdf60df1be002bc15e, 0x88b3e8be3835027e512c626b518237162420825f60df0007f9281ef4311c1409f944b18231000ae73e622800aeb58e1d8008c8622384768fe9e536c7775e0004d1326089048d95f8c8621da4708ec245408ce5009e67ec77, 0xaf4a757d2504bea606a28a53ea80992d61ce44172a91546b2c6a81e282ab17519d56cb747a830520268ab1231eec0d610af5da6856a1ee1bea4e333af73c8fe9d54bab3449655608e11feb756f6250ed3686aac95c4ba572, 0x34a295357a53e37cac0e75c0a8d7781e1ea0004caa90349052823f8fe955cf53aa255b9d057a53e37c738f559637c0039e47f4eaa5d59a24b2ab047fadd5bd8943b0d5592b897418f5ca22d2e9f45f18e8f5000c2c71309, 0x13206954a8a1360c16eab6280ba03f2fa5795ed671c2af437d6a2d22b0b80243011360004caa9034a287aad45dc6794f2895c0c2c6fd7b5f41f97209b5cca715b1fe592ab44d8005caa76bd09b118ad16a1151360004caa9, 0x28cb80abab5034a295357a53ea741884b5c2be97230b340b94252e6520b2d7495591e8cdcd53aab226c6fcab8e6a0825000a24b2ab756fac15c18924e1be000919ee4be4c8719fd5775eebd0315c89404dbaf760a4c4d800, 0x90d4794eafaaf619596a9f348ad96029c220264991245d0af0291c228ab39992ea5aeb507e91a56212d592985de2680f29a344bb551a261acfc1a10de2f638cb78f5780358005782963d40057829c38c002964c2cb632292, 0x680014b04a4c31914e8655f55ec4f29f3483595b2c0538264991245d0af0e114559cba96a04b08ebbc0f29a344a8d662c322b2ad2ac738f29f63ba6b43d1fc29160664d087e96b7dc27800231466454002964c319140282, 0x49b3d160c7e49d576af564ac30ec4600091f4eaa5d59a24b286fd6eac11ce3cc7fadec4ab8571a2a5c2b94459f45f29b26c9028ba5b0572cad282500052c1284f57a0680695aac01682414c09c118b48580b15dcc2d44ae0, 0xaa183d4b9c71a4bd9d92e0980e9be41620028988c60f38c02469a2a5c1301d34a93623bc711209892e9daa0cf903c89c6ae2c0005782ee2700007d0f21e40054b8d13992e2618ef1a91f89000152ea6804a9c01000513, 0x5c83dabd29d5f43994fae55203dd610af5da3e55b13213329a680b095a2c4b79d142c2d27cd1e9f93ea322b3258359dc0b00011ce49c794ff205194a69a12b65b2602a090daad10a1d4552b4e31ac001542242f6765e68b4, 0x4968c8588d68e2acc8aa543af1ce3ccf79ce9fd2badca21439231413baf98a5800af0610a08004d69b25ac81464454002828e694e3ba5c1ac3580048891c9f86b0008e91ea40ab34e69fa4cc774a62c40029655124e4d04a, 0x96c5945d53071f344b814e00092d190b129635a38ab34a91ce3cce78ce9fd2bd10a1c9dd214b8162002324994e652c00296927268252e41ed5e94eafa1cca7d72a901eeb0857aed1322c12594b8c9265398b0000aa24d493, 0x8ef4292226ea0932d238b000134253493934980a7282a3d1cd29c774b8974a85131191f2464e3a9b27e6c24ea9f562a8955aa5556aa1500015d6ab9550012b65aa6aa15419371500012993057a53abe8634d08e2acd2a473, 0xa3c5bce8a161182d256950000a581a0f6af4a747329f524518ab9fd062b8025ab55c83e584b0b0926804cae5264ad873a902acb116584a462468f2c9a9268ea168b05582c6534d02a11919694b5054784647395b2d536a6a, 0x58724e534d02a0868b115000058a38ab34a91ce3ccb695a9fd21d10a1c9593bb072c400154260384ba8d9945586a01410d644d0a231c730a6584df25395b44c4647c9c6b70ead157ac560c61620015d9ae158000aa23232d, 0xa587b57a160398d22b6538a755e2ce5a812c7c847580bbd4d2cc03cbd0e12ea344c29808992200d14515046216247d3aa97566892ca1bf5bab7d608e71e63fd70ae2c4a9b5153655c93644596d3e8de1aa6cc58800145, 0x5046740051349a2c4b10008f93dd360b10000d0b119d46326a498b106800247d3aa97565170df9031ce3cc7f4d94d8ce80091e8c920184a4b5f0c200091e8ca56c954808c4b14bf8cd1ad411778c8950c2000a269363e177, 0x194ab0ebd169a34b0c44343a48cc000991b7460818b43ae002bd3197281d4e98001e828c51800247458d080091e118a198491067691c870051ae352824609864919d00061233c7491123dcf2310691acbb9624da95255c64, 0x2668ce9a02a5120000e29d5f55ed824662a21180d0e5286690a304b34039c4c97b3a6e796e8302ac8b1572905883dd611fd5c0c2c7c01f5720e2bf46b91e4680622d5da55c24ae611ec149949c94c1411da6ea14c08c0b1a, 0x8fc98d448006080702314313123d2001a3482c2332329388ed4eafaaf63947c01f458ab9480995ba0c09911a463298d0ce033a9b98126f2f6b9847946096b8185a2434039d6200c5720e0ab0f7584c148821c5b8fd9f60a3, 0x476a757d57b1ca3e00fa2c55ca404cadd0604c88d23194c686704665133e637a6f4c4c0944800038118a189860923d2001a3482c11949c476a757d57b1ca3e00fa2c55ca404cadd0604c88d23194c6867019d4dcc0944cf4, 0x604c88d23194c686704665132d549d2228c12cd00e7588030ceae0616ae41c1561eeb08ab8495cc23d1217b4dcfe5810a34de74d198cf054ab21701546600141276a4526949800038118a189860923d2001a3482c11949c, 0x5f55ec72a2c55ca40d00e75883dd6122d5da55c24b052643e00f80c16046918c6694c686702339f25f27d26f9b94b21a5183a46211980060923d2001c08c50c4c01a3482c11949c476a757d57b1ca3e00fa2c55ca404cadd, 0x8cd1ce8ca8953cacd2acf83b48716e50879e4cebec1e5400000e04603450cd21460966804cadd060c1673ce4a2ad2d4f000aea8e131c735120018248f1308ca4e23b480070230995ba0c00d1433487f4a304b5c0c2cab29d, 0x264a458291094ca9a393ef7f3488998a3840e50442a60009bd412938e31e25aa6c4ff3a23ca6354c0000e04603450cd21460966804cadd060c14c09fd5c0c2cab29d5f55ec72a2c55ca4073ac41eeb0916aed382b9847910, 0x8cb1c9292b2a6d1e55a0001ed5e94e8e61caabc9926d0d44999cab20003dabd29d1cc395579325044b03ab3a55a0024e4a765e931548000381184cadd0605594eafaaf606872943458ab9481a428c12cd00e75883dd611c1, 0x5cc23d19d27a4c890bda6e6054294f2330000702301a286690a304b3402656e83060a6051629d55ca417d57b1caa815311d494ad2c4a9e53c0025381c0b4ad15a0008cc07023143458a75572905f55ec0d0e523aaa5252ad, 0x3b2ad40007d188310005771a6340620760c45c0c0b1c188000b84e49449855000060923c4c2329388ec0e046034ae42814334851825ae06160e04cadd0605594eafaaf6395162ae52068073ac41eeb08fea401f007cced7e, 0x33a9004cadd0605594eafaaf6394a1a2c55ca40d214609668073ac41eeb097030b2ae1257308f60a8cc261519493429391d494ad0072242f69b95032fa2ac0a85181188d5d565283aead55dbcb1468cc002966ecaec002a8, 0x286068d2146096b8185a9d55c8b17308f132b74183055724411217b4dd4d1814c105435c9a5866d8db5e39b82b52e919800aea568ad00060923d2001c08c50c4c2338d75f01a098000c12478984652711d81c08c0695c850, 0x476b01b6cf960f2164197c9f4db043998370b2662bac2b546d600000381184cadd060c154eaae2868b17311026e645c0bd210656a522c900034c438870000714e84655c50d162e6b084d1b69104dc8cd811a75800000e046, 0x132b74183054620d2684a72cab480001c08c50c0d1a428c12d4eafaaf6394d00e75880304c30491e9017030b5720e04cadd0607f4ab22c55ca407bac245abb57308f264a45828f91f007c885841ae4d2c2c95938546bf050, 0x2aca757d57b1ca8b15729034039d620f75848b5769c15cc23c7c8f803e442c20d72696164ac9cafc890bd8504769ba54d806dac08d3bad3c0eb1081ac808b580009860923d202c0464b49600000381180d143348518259a0, 0x6084752558965f19673aad1891cd44aac4a6ba25895a5dc00006ab578eba00001c08c068a19a428c12cd00995ba0c182ca7568596682e1000c1247a405815f29352713007023143034690a304b5c0c2d5c838132b74181fd, 0x26a984920655d0fbe3232f5587685d8d0634c986b8a775961d74000aed5e593b1a00034c680d00003d05d8bb0009b98101c08c264bda9d55c50d162e611e068d2146096b8185a245720e0d0157092b7418305520beabd8e5, 0x130001d64a457620d938005dc645d6326000aa0e8aee001271373020381180d2b90a0264bda9d55c50d162e611e690a304b5c0c2d120385ba0c0fe9565f55ec72a9034039d620f75848b576957092c147c9105dd3425315a, 0x1ceb107bac22ae1257308f264a45828f91f007c8809858149e9357c5ac675192242f7271708504769b98150a302ba0263009493406b9341885c28aa4a558d5d9780d3aead694326758c9e174437026b051a1012f08e5d888, 0x8c0695c84e2a2b580001c08c50c0d1a428c12d7030b132b741815653abeabd8e5458ab9481a01ceb107bac245a7f50c4f55800018248f48007023143034690a304b5c0c2d5c838132b741815653abeabd8e5458ab9481a0, 0x8c50c0d1a428c12d7030b53aab9162e611e264b7a163e67cc00498922070230995ba0c0ab29d5f55ec0d0e52868b157290348518259a01ceb107bac2382ae47c110a12d32838a485869e8c01085443910ba68a27ccf9800, 0x2f7191a51d2a0f0b19300093524d1d2769c0ba00001c08c50d1629d55ca4247afaaf60687291a480b004cadd060558d214609668073ac41eeb097030b60a7f4994919315fa16a3b4753f6859f39c71acb85156987cc0001c, 0x9e605a5b6d0008ed1d4ca6b80000e046286068d2146096a757d57b1ca68073ac45723e283810858c9c0001c08c2656e83003450cd21fd28c12d7030b2aca757d57b1ca8b15729034039d620f75848b576ab91f147d41075, 0x64d2ae913276b93813a36d604dda6539a74d1e53ea43a047cc0049b74c9aa924b649ae98002ff47d26dd30004da9aa3ba7e4fb419cd000034ae44c850300d2dbb000af0600c00000381180d143348518259a0132b7418305, 0x858b7a2d3fb196c6a803f09c62c50b442575ffa210015d4ae95d000070230f803ec1247a40286068d2146096b8185ab90702616029d5f55ec729a01ceb115722c5cc23c4c80c5ac7cccea321608c63346b9a0ba0b7a16, 0x2de3e00fab9070b016e8302acbeabd8e552068073ac41eeb0916957092c14fe98e5b12464c5252628ed1084e232d32c0d07020c9e52c527b6034742ac6da2f297cfd5007e0958758b0c469884e000ab6392b24a51e69b36d, 0x32e04e1037600100e28d870543c8cbb3a8407696c000038118a181a34851825ae0616a755722c5cc23c4ca242f6fc8c700042c5bd770b42620004c01c53a11957143458b984781a34851825ae0616c1247a403e75f10b099, 0x96b818595653abeabd8e5458ab9481a01ceb107bac245abb4e0ae68e746559a553b506ec3b910003dabd146096b8184b0b44855d4ea915f4b6283b76837626332ad8e47ad595228f303467d36272e44433760004dec3b4a, 0x1f41d03a000070230992f6a7557143458b984781a34851825ae06168916e8302acbeabd8e552068073ac41eeb08fed7e45abb4e0b05264ae47c3764952d5c89d319f1929114e7340000e046132b741801a286690fe946, 0x2868b17308f034690a304b5c0c2d122167d04ccab849262ab1269565f55ec72a9034039d620f75843e00fb0431c40051b9a0980ea684b374c038ba0c76eee00783ad000aa0780f0000a59bbb770012d926d598f93dd363a6, 0x5ba0c0ab29d5f55ec0d0e52868b157290348518259a01ceb107bac231c28c803052205ed7308f5c0c2d123e82667f516aed3824c948ab91f0dd9254b53a633e32522836e3c42376000070230995ba0c1829102f65bd4eaae, 0x464eb5c046609c0000e046286068d2146096b80ab849132a755722c5cc23d859315589350b16f5ba0c0ab2faaf6395481a01ceb107bac260a3e00fb0431c40051b760980ea684b374c038ba0c76eee007838000007023099, 0x5b89522b3081211de388276d52313ca5dafa58df35053bc58c005782c658c0050b49b3d0f9b804ad32e83505492eb40026f512e00005598ea7cc0009860923d2001c08c50c0d1a428c12d7030b5720e0f9d27a4d5f02719d, 0x3a4cae323e91aea08bfcb97d0890ef000038118a1a2c53aab94848f5f55ec0d0e5234901600995ba0c0d21fd28c12d7030b2ac68073ac41eeb0916aed5cc23c992b9b092464c134b0b5fa16a3b474d7256cfd75a01234a1c, 0xa4ab580004e0381187c01f60923d20143034690a304b5c0c2d5c838130b004cadd0607f4ab29d5f55ec72a2c55ca40d00e75883dd6122d5dab9847b052200316b16333a8c8582318cd1ad744d02de8599395a26b469e2991, 0x286690fe946096b818595653abeabd8e5458ab9481a01ceb107bac245abb4e0ae675093959ca23b4986c3c1b75e0000e046132b741815653abeabd81a1ca50d162ae520690a304b34039d620f7584b81859fdb09246c2d7e, 0x286068d2146096b8185a9d55c8b17308f132b74183051f23e00fab92200e120098580138ef527a4d5f12696f42cb58cea324485edf41332b4c02684b31ae4d1251e00b4e99d7c9b4c6c0a6426e09c0000e046132b741801a, 0xf84c14433f3bc0003e87c0f80014eafaaf61180d0e58dd1b5309240ca260ef3af4bd22e46a771300024648e4eeebc0004653abeabd81a1ca4ca42d1e0ea4b19e1de0011b6374847511e52f48b91a9dc4c00060923c0e046, 0x760f58004778e29f92e48e7600004c1de60f38e35c6a75e95d2f50e91a9dc4c00008ca757d57b034394991de49b484f9c7e24c1a936a5691d2343e130510cfcef00008ca757d57b034394994818f52012b1260d49b64648b, 0x286690a304b34039d7030b55c8b17308f1325bd0b3fd7d2002374e14c2f98000f41422840001c08c50c4c39e0346905822c53aab94848f5f55ec7291a132b741815628c12cd00e75883dd612e06167f6bf4299232a634a4f, 0x6e4001cf01c08c50d1629d55ca4247afaaf60687291a132b74181a43fa51825ae0616558d00e75883dd6122d5dab984793292326216a255027e51d272906ee23217b1e4f98b7a167d2f34e93b80000714eafaaf61180d0e5, 0x5883dd612e06164c9f342d44aa0641c642f74a1305836e4f980001c08c2656e8302aca757d57b034394a1a2c55ca40d214609668073ac41eeb097030b5cc23d829329f6890bdd14b07459f4c6e6e53928e3fd7cc0014b372, 0x85c0000e04603450cd21460966814eaae458b98478db206fca170000381180d143348518259a0132b7418305458a75572905f55ec72c9395626c4d8000381184cadd0605594eafaaf606872943458ab9481a428c12cd00e7, 0x1ceb107bac2142031cf11a5cc23df303609a26e8fa242f70b8b7a167e40d80046e73c07023143458a755729091ebeabd81a1ca4684cadd060558d214609668073ac41eeb097030b5cc23d829324485ee175166e53928e3f2, 0x4c3481a63fd128419eb000038118a1a2c53aab9482faaf60687291a132b74181a43fa4c9b9038a506204a0001e82501c000608070230f803e50c0d1a428c12d7030b5720e1dc48f132b741815653abeabd8e5458ab9481a0, 0x85cace218008f4f993f48a85c0023d4744eef980001c08c50e33b04130e780d1a48dc2c11629d55ca4247afaaf63948d14609668073ac40182656e8302ac3dd612e0616b9847b051f007deb0a106cc1e71c694485ecb8515, 0x7945cc0054b01354e3a80009cf580e046286068d2146096b8185ab960919c4c151076135cf46e0688b14eaae52123d7d57b1ca4684cadd060558d00e75883dd613053fa4c87c01f7700d8d089bafd391fa51f95284984481, 0x886c1e71c6990c890bd970760ab1fca5385b1ce5d4c17ac0000e04603450cd21460966804cadd060c168ace5973304004fa2f94b98dcb9000aa0b9c86000830b99730015e00254ba9ac1ea79ca2c9546a94757cc870ea973, 0x63621e21800038118a181a34851825ae02ae1255639b9cae6c0001c09cc123389873d1b8231430688b14eaae52123d7d57b0343948d1a428c12cd00e75c0c2cab8495cc23c4cadd060c14990f803eae5eb04c2a21358003b, 0x9cf455cd9d79f321641c6fa3e5f14091f92760e5b90d268dcc26b730012a67d01c08c068a1a2c1f2a75571106d910c438be6e6dcc000f417c2f8000f453abe86a046286aa8d21460966804cadd060c143fae52213e8be36c, 0x28c12cd00e75883dd611fd5c0c2c7c01fafd2a4063044dcc0827a334cd0ba40ab309e0018201c08c3e00fbb8286068d2146096a757d57b1ca68073ac4018e79162ae52123c8d2e0616b98478995ba0c182c6e12836e8c123, 0x34039d620f75848b6bf4919ecc123749c91e468064295da4c948b051f244027cf990b20e5b97c9f44d1b619810eb25198a41b640e21c0307013c002967548cc0039e0381184cadd0605594eafaaf606872943458ab9481a4, 0x5883dd612e06167f47c01fafd2465484f8d2ec12784f00007233b04130118a1b9e034692370b0b08266c2951220dcc2788009e001cf01c08c3e00fa9d55c50d162e611e2656e830034690fe946096b81859565f55ec72a90, 0x28c12cd00e75883dd6146e8ce261cf0347ac13ec20a1b0adce4e3079c71a5373af4c2ec004a5794c94df32774d94425a2490120000e04628719d8209873c068d246e1602656e8302aca757d57b1ca8b15729028c12cd00e7, 0xce5d1a7b6c000c1e34a603bc2423bc8e4bab24002548f4f992ec8a3bc0002329d5f55ec0d0e5264260ef48890f38e35c6a0eaa08965154c24919e04f0001398248f0381184cadd0605594eafaaf606872943458ab9481a4, 0xc100484e03813dcf2c908c3e00f83609ab01dc036000c100e04f73cb241b04d06c0023a30491007027b9e08c068a19a428c12cd00995ba0c0ab305458db12697709b1be921de9571914104d0011d2339772c4935364f4, 0x11ac0e29d08cab8a1a2c5cc23c0d1a428c12d7030b8dc8584c96f8cce7a47add0605597d57b1caa40d00e75883dd6122d3fb3d9743269574929124d09b20536b2600120e37d1f09a93655a6d902dcc004772ee9fa3d04d, 0xce77936464952da9414cc10d3f5cc17c06c0000481c53a11957143458b984781a34851825ae0616c102704f73cb250b0992debeabd8e534039d6200c91eb74181565203dd610f803e0d8ce8b0462dccc720d4025459300c, 0x1f007ec2134b0a5441b3b89ec980f78a18c862026a81952945931206e8030002966e8dd0000f4190c980001c09ee7964a9d5f55ec2301a1ca50cd2146096680739325222656e83060a8b1574888e8934b11779e91be92174, 0x348c124784e01213dcf2c9018674582318ccdcdd7d363bd1914142e956936920090000318200909c07027b9e592118a1a2c53aab94848f5f55ec0d0e5234690a304b5c0c2c4cadd060558d00e75883dd6122d5cc23cfe932, 0x9813970157092a755722c5cc3e00fab92208dd81380a149c91d9fb8e099858165a614b15600d2a30d0c8c1681469d928002e1455a515100126e5b24e1600029d38364b44c27000ab352e9d4668e637c060000381180d143, 0xadf5c2b8d7288b3e80e04603450cd21460966804cadd060c14be1564588dd8126fa149ca54b514cc59458383000025173040195656556062552e9d512add5beb8571ae51167d01c08c068a19a428c12cd00995ba0c18297c, 0xae35ca22cfa0381180d143348518259a0132b74183052f85594eafaaf6395162ae52039d620f7584b8185ae611e3e11715e412e0e4e16f42cfa1e2a2532346248b513de35c9a14a748e0c0022eab2b2ab0312a974ea8956e, 0x15dc2d85b0008baacacaac0c4aa5d3aa255bab7d70ae35ca22cfa0381180d143348518259a0132b74183052f813970157092559163836a271cb2aac96d4b8ba330706001541c738e002acacaac0c4aa5d3aa255bab7d70, 0x64e000065595955818954ba7544ab756fae15c6b94459f40702301a286690a304b3402656e83060a5f0ab29d5f55ec72a2c55ca4073ac41eeb08abae61f0d282db4e1b84e4a69746710348011d314fd19398a000aa0c518a, 0x5f55ec72a2c55ca4073ac41eeb097030b2ae1257308f1f007d5c91045c57904b2593944cb7a167d089486b8331435c9a1656592d843b275580359800d0005bd773c56600000e04603450cd21460966804cadd060c14ba330, 0x348518259a0132b74183052f91b86f970a2b205a55859389898126fa1499a3fd6a64a002bad69314001820090195656556062552e9d512add5beb8571ae51167d01c08c068a19a428c12cd00995ba0c18297c098138ab29d, 0xadd5beb004cae15c58957288a5f27d00d64b44e40c7a2e819d2b34e659614b2b02160e0004800aa67ceafb2caa554196000abf53ea632c001565655606254ea8956ea975beb843bacb59cc500cae35ca22cfa0381180d143, 0x8ac28aa22d514b7c241c253211400009554066bd0460343e55cb0491e0dc2984f06e0004c04f8ce13c000095541182901a1f20dc00577aea0dc068006080702309903450d6e9a40605198284b3400269d54bab34496500c, 0x344b1d671575a811d4d2cc09cb5c0688e03e8dc28302701429391838e0998581aa0902605283c6cc4e1c331c15c140005751a62dc57000aee0f01e0001a6294528007d714c7a8980006ca8ab660900003ed77aec388478ae, 0x2800bd702ef03caac1bd4b60211406a2e2bc71c2849c42ccc028000012066bd046034ae5550f90a60dc4c95e45cc100629d55c50175110ab2b2ab0312a974ea8956eadf5c2b8d7288a6f27d04c5785147c02f5c0060a1aef, 0x8cab955099280ba8885595955818954ba7544ab756fae15c6b94453793e8262bc28a3e017ae003050d779a258ec0422a9a01a2380f8df0912049a9aa1028716e45772614c240001a625429800012066bd04603450d55099, 0x59cba8179575c00356baef6020dd4d045a7552eacd12594032b756fac0132b85716255ca22cfa3781402446ea265bd0b4818a6260da86704424c4ab6963020404800af05644a8001a624c498000a0c101b80c012066bd29d, 0x610874260001ed5e94e8e61caabc9926d0d44999a048000a58730f653eabc9957a53a1d54112c66a0dc0000908ca757d57b034394991244c21959901f000a58f080d000c1004aaa0335e94e846220264a18f855c5000fabc, 0x6f3f6674984768ea7150b4de14000009038118a1a2c06aa757d57b034394990995ba0c0d201f9cf3581bc2d8e72a42424e0993e0280000381184cadd0605594eafaaf6068729434580d4d214609668073aa31eeb097030b, 0x242484002882a8564002961cc3d94faaf2655e94e87c260cd8aa000012121274f816e0023247149e25400009038118a1a2c06b23d4eafaaf60687291a34851825ae06162656e8302ac68073aa31eeb09051e648067428466, 0x54ab1d9ba319e24c403712420000484c12a07023143034690a304b5c0c2c4cadd0605594eafaaf63951603534039d518f75848b5572e611e7f4992b9a2a2de39c792b295e9b27da2143927b324544862d33605c0b800574, 0x73033ce2800012070230995ba0c0ab29d5f55ec0d0e52868b01a9a428c12cd00e75463dd611fd5c0c2ebf49191e46a5482e8cc0dc4d89545abb4ab84955cb9847932522c155c8f82210a67d9c54485edf0351b0605479198, 0xaf63951603534039d518f75848b576957092c14244f82e87167c97c9f4f80edaaca5cc9ce28000381184cadd0605594eafaaf6068729434580d4d214609668073aa31eeb097030b2ae125572e611e890bdbcb7ecad69aaac, 0x265246549a112a1327382e8cc0dc4d9210b403a67ca74187163c9594fa7867948a484484002961cc3d94faaf2655e94ea6ba6d2b03512666878400009038118a18379232a44a8995ba0c00d1a43fa51825ae06165594eafa, 0x2649008d0502428c81a2319a129e334a66b80dcd0cab9c0122912748f256521a7da1d40a882774df3e490800012070230995ba0c0ab29d5f55ec0d0e52868b01a9a428c12cd00e75463dd611fd5c0c2ebf48f234ab97308f, 0x96b81858995ba0c0ab29d5f55ec72a2c06a68073aa31eeb09169c160a7f48817049d3e1369f18ac84e94933a714a8e280001323c0e046286068d2146096b81858995ba0c0ab29d5f55ec72a2c06a68073aa31eeb09051e6, 0x992440e046286068d2146096b81858995ba0c0ab29d5f55ec72a2c06a68073aa31eeb0916b053fa3e5572e622071673d334be7b891cf88a45d28e2137da4ce9c40fa22714005198e6acd404a90992440e046286068d2146, 0x34851825ae06162656e8302aca757d57b1ca8b01a9a01cea8c7bac245ac14fec73a32acd404919532f8261c50b40e94cce7a6697cf74f88a45d109bf738a002549fd2e093a7c5334da7c5fa456426a64005198e6acd404a9, 0x5463dd6122d3fa5c28ad174aec227e97c9f4544a8800012118a1946096b8185a2d3faa757d0755049fcfc464a211629456da62c805ab08000a757d57b08c0687294323c932c4aad9acb7c002b3750a014c800038118a181a, 0x2e1445b44a13a6204a88000132542314328c12d7030b53abeabd81a1ca0d4d00e75463dd6122d3fa5466a4e72f93e93c25f3dc1952f4648a54426651cadac65900b52a20002314328c12d7030b53abeabd81a1ca0d4d00e7, 0x8c068a19a428c12cd00995ba0c1829704af3067ea7fadb44184000038118a181a34851825ae06162656e8302aca757d57b1ca8b01a9a01cea8c7bac2414799828f955cb98882405be5464c23ba3a491308658c8d3266137, 0x381184cadd060798a181a34851825ae06165594eafaaf63951603534039d518f7584828e2c953fa8b576957092ab97308f5721310e2dc952a663ccb42a34d82d03a0aefdceb3de01eab1844d49ce9e12f56da20c700001c, 0x28c12cd00e75463dd70157092ab97308f132b741815660a3e088170a2ac215634e7bc3709c94da6f03618133420d01f40420840003e842084001541ca69c002394784fece00057f9232a54109564a00159ba8504c8000240, 0x3450cd21fd28c12d7030b2aca757d57b1ca8b01a9a01cea8c7bac245abb5051e6572900e2b1c6411e69b3256709aceb4b42a20e82b82108535273a784bd5b68803a000026583008f20714eafaaf61180d0e52868b01a9a4, 0x3d939ca88004811999281c08c50c0d1a428c12d7030b132b741815653abeabd8e54580d4d00e75463dd6120a3cc130214658e49424c23b9c562821000480a084ac719309b51da719f138a85a630840024a81c08c2656e830, 0x7bd5f4e28000381184cd265b850c0d1a428c12d7030b53aab9162e611e872335275ba0c0ab2faaf63941a9a01cea8c7bac245a705829fd2aeae47c11004e1a833c728f0ce1f6a823f09ea461338b13ba0f222359156051ed]
private def sub_c_0_2 : List Nat := [0x34039d518f75848b4e0aae5cc23d829fd2aeae47c110438b70a8b4f07671536c778e34da2b279501332464659fa7acbe4fa63ad0c299339613ba050543586c1b80540015dc2a054000a757d57b546118883ed7ee4cc0741e, 0x5cc4417d1519d52c27c17c9f49b43547169f3309cb196d4204f60000381180d143348518259a0132b741815660a8b0ba06769e544000090386763332592b49823143034690a304b5c0c2c4cadd0605594eafaaf639516035, 0x28651825ae06160695c83b33ac96932c245aa757d57b1ca680739c12ae124479fd8e53e14112c3f05d2324718b071698909420de8648bf558de4078dba30f24848000381180d143348518259a0132b741815660aa755722c, 0x24e0000481c08c50c0d1a428c12d7030b5720ed4eafaaf6394d00e738255c24aae458b98478995ba0c1828f82205d193b4363aab09985310a03daf197372f2dafc0c4440b6109b900034c428850009d13850438a0024a846, 0x9f46e65805794b26e66d322469a937d1c60542dbca283008ec93bfb0580b0002af13333ec2ca51ed5e94e8e61ca4c95ca9228c55cfe9ee062b80258491f2234d02aa24639cab3c15880b1a9b3d01c0840843d058002ba127, 0x178c442100091e9009081c33b49e9303a8ccc964a846286068d2146096b81858995ba0c0ab29d5f55ec72a2c06a68073aa31eeb090522d55cb98479e660aae4210543d80ec84a6d0d51de38d364f2a026648c38b1967e97c, 0x616b0916aed3acf7a5a32592a55c24b05264ae5a7827870719560428cb3f42a05d2f93ea9852f694c005e0da1d6cdc740009ad1c9290540000242314328c12d7030b45a7f54eafaaf6068728370eaa08961f81d116156d31, 0x1eab084c659fa1529117ca5ce505e4994e89a6710e8000c02939fd5047e13fc589175b511109a20f40c2909000aa0e4909000070230995ba0c0ab29d5f55ec0d0e52868b01a9a428c12cd00e75463de3cd366709acfeae0, 0x6f2e068c109000070ce82c91e90090d27a4c0ea33479a6cce135cb453abeabd846034394a19a428c12cd00e75462656e8303fab81859564580d47bac245abb4eb32592a828ab84955cb98479e660aae50e2dc7bc3a02d057, 0x53abeabd846034394a19a428c12cd00e75462656e8303fab81859564580d47bac245abb4eb4952ae1254112c3f11922c531212f79a7826870718212ac0840000e04603450d160f953aab9732fa2d03709cb7aa6eec45f997, 0xbb0e1a51c61b44dd561a9174c00210001d6635959a9000aa0c698d0000702301a2868b07ca9d55cb997d57b1ca440b40dc272d282eb6a102c00939a9a206e498081000a59d91b90009592127792a49c00479a6c9ae5a01c, 0x5923d20121a4f4981d4668f34d99c26b968a757d57b08c06872943348518259a01cea8c4cadd0607f57030b2ac8b01a8f75848b5769d664b2550515709279982aae5cc10a32cfda445f27d2789989f58cc8a102f79a7826, 0xae16a4a846286068d2146096b8185ab9076c944cadd0605594eafaaf63951603534039d518f758482916aae5cc23cf33053faa08fc27f52716245d6d9c488a8823b30b26262d0a7e34e4aea281b640df98810003a00e19d, 0x11e799829fd573254ce83a8ccc9416479a6cce135cb40840ec2d05760020632cfd0a9488be2789989f5fcc8aa5688893c5aa207b6291036f34724c23b9c5628160000386741648f48048693d2607519a3cd366709ae5a042, 0xa669b4f8ce48ac84dc8bea2660e8000953fb1e27c27c49c5d23bce74a67ba292137daf3c99d7d8080e80048f48048693527038118a181a34851825ae06162656e8302aca757d57b1ca8b01a9a01cea8c7bac24148b5572e6, 0x438b71fb3ec79e40051933afac195dc1e558e44538420015dc3e8760760000e046132b741801a286690fe946096b818595653abeabd8e54580d4d00e75463dd6122d5da70582aae5cc442bfc91952c944a84c8cd1cced03a, 0x94d455aba4a01ccbde5d28146aec21000750ace56c7896a9f12547765e94c3b000038a757d57b08c06872943348518259a01cea8c4cadd0607f57030b2ac8b01a8f75848b576d198cd1cd599da38255c24aae5cc23d82910, 0x9ce9fd2bc8ba209dc1600001349e4e26ea140702301a286690a304b3402656e83060ac08c083b2f6a755722c5cc23d7030b449498fe9565f55ec728351cea8c7bac245abb647c668e7465599dab041083b0484aa45a73ce4, 0x840025ea819741080048f038118a181a34851825ae06162656e8302aca757d57b1ca8b01a9a01cea8c7bac2414ab97308f3cc7f520121a4f4981657e4485ec1d2329388ed37302a140ed4f04254c9295a32f6409863cc65, 0x381184cadd0605594eafaaf6068729434580d4d214609668073aa31eeb08feae0616828f357e45aab97308f60a4cac2491953614d0c9c9cf2991d82e55319a53a4f2cb1de9b04298a96137d040840027ccba084890fcc58, 0x91f1ce8ca8956676ac10a70ed2cc2412626a459d60db3583a00029675c36c0021c5b8fb1e795a60d291560c414e0000e046133254ced85b082040002c038118a1a2c06aa757d57b03439647a40234140212325a410800240, 0x45a8297682c08549e93081afc890bd83a464b864e23b4dcc0a850e86411e453cb62cb292682574924868827703800245a4549343c908009389b98117b4488716e0a77d8ad4ad2ac948310538000132729308f2860684c910, 0x12a74baa6d0d4d14408004d80ea3e042000025362dc0d2d141d000012a766b4cd0c65c5a102c00123d2001c53a1197d09903450d5757b5ba395161a40600d5730f928c55cfeb052ac79847ae0096125859a01cea8c7bac2, 0xb153894ca610cb1e5a1499a6c5a1079ab43c9adf7424140219c49c900034eba8a014000004a9d5041ccbeb47352002334735323a00000933a1180d2b9132a7648ca9058255414668e610840cf849d39c319714bed0853800, 0x9232a4160378cd1cc0fce716e9381d4f43d800004c8f4800700cd7a5541180d0f9132a74a02bc28a50c17ae05de07951ace55cba8abad408ea696616114e6764aafa536b3cd12ed60223a930e83531963902ca452613823b, 0x45a001f84591c67b400019af41184caaa2800bd7001a1f2a755e2ce286ab9751575a811d77a9a5985840f2a328a900f61ed3533f66b02c03f2611da3aa17389379ec00119a3981f567359401ed0000242301a57250c4ca9d, 0x8eb307230108a238884668e7215599ed50133295cfd9ac0b0209244c21940fa55930d0a55a701ea45e4ca9e35693071bab62ce54d90b5942a9800296780a78005770821040019d08eb30231439232a44a82ca3e899411ed, 0x2d69563cbeea6c8791680091e9015a4f48fd1f0daa6c43f0915a0000360e8b421c60d12de31c656800004819af4aa82301a1f22654e94057851417ae059c50d572ea2aeb5d6a2ef53407951afa536b3cd12ed45a6764a8e5, 0x38066bd19d92a1184cc8f55450017ae00343e54eabc59c50d572ea2aeb5023aef534b30b0afa536b3cd12ed03caad51b0108ab5ca2ab922090116aa63533f66b02c9308ed1d50b4df389308658c8d093849941e6ad5a4ec, 0x9983d55a3161c63754f22d0015dabcb2356800004819af4aa82301a1f22654e940578514a182f5c0bbc0f2a359cab9751575a811d4d2cc14eb5c470e55f519a39c85566a02664d6716491308651c63754f3421eaa9800009, 0x8295588cab1b01040000991e9000e019af4aa82301a1f22654e940578514a182f5c0bbc0f2a359cab9751575a811d4d2cc2c229ccead71ca3e17d1ec1fa8b448aa63533f66b02c9f52611da3aa169be711244c219632342, 0x68438d2a968686fb81f82c0015d9b59ed000066bd19d92a1184cd8599ec002baaa0343e54e940578514a182f5c0bbc0f2a359cab9751575a811d4d2cc14ec0422ad71ca3e17d4668e7215532b31222d5404cc3db3f66b52b, 0x55450017ae00343e54eabc59c50d572ea2aeb5023aef534b30b09451f0060d12c703ca8d6b8e52209024a99d14e724f622d1fa4dac2b00abb33ca5057582104d4cfd9ac0b0de4fa9307b51da3aa169be712df4c219609cab, 0x68ac55931360000244a846220a757d5153644da39c79a6c9f527b26914d08a516a692e24380806b61c00007d0e01c0005782d85280008149d3e09b000012a74319714bed085380044889e418410000240e019af41184cc8f, 0x12b81f5b420780f0000090e01187c143220a757d0819f019cda8981403f4b60be64ce19a296a1300000493661ac546e16c0015dabcb2226c00004ae05f44d84c3eb1225a9a2b1564c260000095f42941e2118382018a16a, 0x286bbcd12c75f4a6d67aed0343e5671575a811d660455ae2395c9109232a44a84237c89c53ce70e1199928988f31fa9b24f64c0f0500fd7125b0b505c6840f0002fa8cd1e69b32649eb801e16a270e25f70804210641e000, 0xec5a10e30679e170004739381184c94005eb800d0f953aaf16714355cba8abad408eb3022aef344ae4884e72a1454d9166494161b3b2f4a72c4d505c7f4170005754001700000908c2654e9405785147c02f5c0061572ea, 0x11c4401a527a4c890bdab54dcc0a8505c6409be3cd366709ad0f4e80e06fa1593a10cfb9c48a00b800004a9d68f4883ac650e00000483b53a11957099280ba8881bf2860d24e04505eb815e1458e6fc14485c4c21952ab42, 0x7a0002301a5722654e8421032d42100094f198231434629282c2a923d195b68980000242309953b47d410752f6d1c380009381184ca9d280af0a28f805eb800c2ae5d450d779a258ebe94dacf5da1140d0f959c55d6a047, 0x14f48a701be4ea10a3cd364869f48aa1ea050ad378869d04e9f7389140108000098cc1c255c9c08eb3023143084540240fda4e9b98126f4c73a02100094d2ac1e9502a000004a9d4da1a8b5b452a000004a9d7d60f50cb42, 0x841d0bf28168e0640048f4800700cd7a08c50d550992800bd7030108aa757d29b59eab9752bc5de6897682c0820687cace2aeb5023a9a598584a28f8030b1c0f2ab546238729100788ca4e23b0b919a5387013129a684ab, 0x53a1197d57b0343949929191e9000cc6baf850c1a0990a07b15511a2803e459ace05e0c5702d45de11d4d2cc08400004c8f48007155019af4a742309903450d571405723e55e2ce5d40bca29575c0b5177847534b30b082c, 0x522108382945aabbd4dacc344b3c472ed0340007a0af11c0014e8465f55ec0d0e5264a44a1a4053439d77aa35c012c17b0b59aa717480d0fe7f8f30352343dd6120aafd2465484c49e2dc2e0700011de38a7e4b93cc2e000, 0x2348e80fc2d9353f4214648a49c283c9966472d265187b733c4c585130001d6cad1300004e8099fa10a39c794b85653c48aa209582100013a025298482ef3b02100091e9000cd7c8d31ae71a9d08cbe80d143af63941a132, 0x8a42020532a322210cc381216000a989d3feae80e91242c67560498922a8c7bac2348260742994431e530a5e8c922d402569fb4413c09800054c4e9a3574b180eab85b467c049122de675604989227f87bac211cbb4d248f, 0xfe0d4d20e75964691d42d9fa5f27d10b22b1e4aca78a1d4152b10b0002740481d2253f4244ec956934263ad0b53d0ae15122a000a9ac603aae0cfada5ce274049a35b6034ff08e5daa703f835348fa1a010ba6341d9ab16, 0x9f45f02bb1b94224c4c00022b1cac526da6d2328325622a0029324d5049c69150b6713e2462634ad4188a800224b6ca981d1167fd5d2da13a0254d2ef5c00bc25acd5d2900069e6616829604a58ccc250b16f9308ee48a9c, 0xfe0015d2db2a6274459ff22468d6301d57123ccea9a5deb801784b59aba40d24001a799858e7546a703f8351eeb09052c09308ee4888e3fc69165b092de8584c46694a42d10ad622b1e69b3384a548a2928099941e7eb4c, 0x2a00000ec96a7542a622ff48723c0d23b4ad418a80006054ea4b0060febfc85cc4280002baa382160004e88b3feae8a981d224a71552dd0605583f8353485194a0e75463dd6104b5c0c2c47c8f034261052162de5ed123e8, 0x13a0255d53a5563e977a945c012c73acb05ec00a015f91f2597aaac562034ab0984580d47bac23487f585a4029082abf01a581245190062b4c250b16f31c28c8000549a0212b133a15310a823b0af44283159234e69bb466, 0x63415dd32639f0499353772a2300e4c669d09bc518001ed5e8730f9392aa9491a4392001250f6af4a74730e555e4c9720f95caaa9481a423a7a0b51c90007f5359253e2ee8b500099530d37151000b9d6d9122a67fc4581d, 0x486500002e75b67fc0e912116ae8a989da7401403496600c09558fa5eaab15880d2ac8b01a8f7584bbd7004b52839d659a43fac2d8482f280520ae95f2b523c0d0984808290b16f49b5f96018e92240051a322a00ec6838e, 0x1ceb2d7aa2c06aab235c8f09e3108d39ea1407d1d4da00c000a99ff116ae84e81d604aac7d2f54580d69d30092c01802808146f9926c674ee5017f90b9880140001d57427404c676014ea4784f8dcebdcf11a06856667d10, 0x240ece51875c2b7d129165403e1510015dabcb242a00018150a216500001ff116ae8a9809604aac7d2aca9738c032ff216bfa4dce5a2a02051800aed5e59080800054cff88b13aae80ece3a96c09558fa5deb8025a94, 0x5c012c73acb2be01680151236904acd0e0f461468b172a2000a99ff116ae84e81d012aac7d2ef528ab0a895d0ca9798a50e2dc1e868b172a2000698d11a2002bb87d0f41e80008b574074891ff5c012d4a0e7597391c295d, 0x49a8716e3ec1fc5b93081f3d932ec2a0c7ec7b4002664e4cbe54a308e07b00001d2a67fc45aba13a44804aab1f4bbd7004b52839d65aac9cf39272d156285b80001d3fe54d5d08b13a0258110b5ff26d558fa558bf977a94, 0x9639d6595f5eaac4069564580d47bac26167b421a2562d3f0560ac00054cff88b5742740e9125563e97784b5c0c2d84be649b19cbda243da7f80009d3feae8a988b03a44a4daab1f4ab17f2ef528b80258e759657d85b09, 0x19a2e0288726462e00009d03a7fca999f57422cff4f9936aac7d2ac5fcbbd4a2e009639d6595f49b19cb71941585f27e2729967b5210ac0012368325e3da00173adb2242740e9ff116ae8a9ac6012aac7d2ac5fcbbd4a2e0, 0x9e469cf01f4000000e9533fe22d5d09d5563e977ae0096a5073acb5eaab0b84c119a000ff88b57454c02b025563e9562ff28042e4d9513fd3e4564748f49092b49c96c9c86fcfc1702b00007d1702e0000d3aeb5debcd76, 0x4220000eae75b654cff88b574274894675563e97aaac562034ab22c06a3dd612ef5c012d4a0e7596c2d84cf94008953949cb0a831fb17c019215000002a67fc4589d5740767cc6e5563e97aa2c06b3f066d709cf5be89482, 0x47e469938489f08b4001533fe22d5d09d03a449558fa5de12d7030b6129350e2dc8cf1b90017b4488464e2664e52a510d12594032b7d60ae15c5890cdae51150000003a2742783473c8840001d22412d7030b613615063f6, 0x9fc8e0000ac00b4290022da008e24da43a1d4354420000007640c741be13c0539e5670b91c0002a67fc4581d57427404aab1f4bbd7004b52839d65af54580d5563e68e91ea40cf948495a4e46e4e437e7e48209e5f27d52e, 0x54cff88b13aae80e805604aac7d2ef5c012d4a0e7596bd5160355582b10023849b1b8625709cf5be8948f09e469cf01f1580018147a9028e1f32569f31b9378df90a8e00048160498e7c26d8f51d11c4664df3a53f274, 0x2e831e47159a201e8c28d163c2b00001d00ac08518ac9e9564f9ac18def9aaf561877592b2d673148024784fad4e793647c1460000e9533fe22d5d09d012aac7d2ef5c012d4a0e7596ab0afaff216bfa4dce52e14558a200, 0xc2b027b9e5563e97aa2c06b23c8d3024013e642a6f19b42a3722d49a8fc0009d012f9893a4d91d1b92b959a20800001533fe22d5d01d13a02427b9e5563e97aa2c06b23c8d2ef5c012d4a0e7596ab27a1f38df1f893867, 0x1ceb2d5648c914564694ffa1c8e83d185a146041d8d063e340001533fe22d5d01d13a024028a3add448030ac09ee79558fa5ea8b01ac8f2348fe461599ff4391d257a151b91c24d47e000a99ff116ae84e81d00a28eb7512, 0x2a67fc4589d574074028a3add449558fa5ea8b01ac8f09e0188d39e1588fe480d030342916a4d8dd39c0f806000075812384de936334e703e604001533fe22d5d01d13a024d1b9e5563e97aa2c06b23c8d3025deb8025a94, 0x4a71dd2e1814c55663e0d000142a4d24b92652d820d0958bfd8056e94744858a623029712bd0d2a890a880d0001412832463020028524b5051c5362549ef39e33a621a141a822461a00014127f4af442872774852e068000, 0x5120029d54b5948b99647a4848fc004638e093e3ba5c4b14111c00052c8c9258e61eca7c1a2af23726a49a3e47452e850d08f491a8225c45af9a4553aa96b29960d0000c1e8f4b89069096532c45a0028549a49724ca58d0, 0x15d6a2aa90015d6a32a60012b17fb004853ce832665120024d24b92652e852385011c559a894d89527bc769ce9892327a3034412ba380014291fb049260de4d24b296ace41ced9589b97f98160128d2e2572a922a88242, 0x5247a0fe8313f4b91deae523aa411c00052c92c7b57a53a3994faaf0686508db0493524c6823e2960dd1c2718c71c13026549f39e3ba5c4b143d44a4e9e951e594f854cbfd332a9a0c90a9d53c98927e9f544a8150ea08d0, 0x45317cc100052c92c7b57a53a3994faaf264a444ca8a5068e0d22b65383e4a2ace0b21dd6a04b08ebbc0f29a546b30b39826a81dc0029655e3dabd29d1cca7d492380624b5722905ca8e0002965063987b29f55e4cabd29d, 0x5c012d72309616681728e7520b11658f72beb0857a0d3053851c2160c11924cc5b4e07be318e1000a59578994705bc730f653e4cabd29d4c0971a09540c14159b2461c2d20300000fa18030000a971a234a60470001421fb, 0x4e019231a8e0015e6bb28daf6a382c24a2ccd354680052c3dabd29d1cca7d57932522a70e12bc5d4b1c001df55cc1271d4ba2a6c8ac2bc0015d4d42ae000a583ba4b608abc4c8f6af4a757d0e653e691491463d07f418956, 0x55e4c948a9c59c709751575a812d7781e5463e423a9a5983904cce12dea393025c366ea4aa122a0acd92b07aa1a488002961ed5e94e8e653eabc99291538b38e12ea2aeb50258f908ebbd4d2cc03ca8c4c9455151924ca8d, 0x2ce4883f18351c00270d064ac91a87922000a583ba4b6083dabd29d1cca7d579325222648828a1c2ad94e0f938451563ace0b2ba8abaae5a812c23aef534b30b39220fc60c708000fca103c3540fc0014b0f6af4a747329f, 0x1ed5e94eafa1cca7d472b6348a48a31e83fa0c4ab2e0096b91859a05ca39d482c41eeb0857a0d3053849154b8d11a53028e000a59258f6af4a747329f55e4c948899514a707c9c228ab1d670595d455d6a04b08ebbd4d2cc, 0x524518f41fd0625597004b5c8c25859a05ca8a073a90804b10af9701eed05ffac242e834c1077000a59258f6af4a747329f55e4c948899514a707c9c228ab382caea0fc55cb3ad409611d77acc534b34002960ee92d57899, 0x4c53581bc2d9591c12716a9f04880020c395615e60e1000a59578991cc3e55b156496c11454e1a168e08592242c1822d8243ded043000052c92d822af1323dabd29d1cca7c3b8e151c42d814dea1745542180932b355b1a4, 0x32477070d3a6014f05ad3e620039ed1352441592ba5ca065502b000a7e85d3121035950aa1c0736151154aa6a8e93812cf36be1582b000aee09412800a815050b80052c3dabd292062abd4eae45caa407329f264c1c0226e, 0xacffc8303e6822998639615c158002965503dabd146096b8184b0b450a48fe8315c8a757d0e653eabd72a9034039d620f75842bd76acb2be55c24b04264a444c91051537a8a970682ffd0c0a620cc31990805fc245942ac, 0x1cca7d491463d07f418ae0096b907cb0961668172ab61cea41732dd2acb116591d6063dcafce45842bd068603001582b00052cabc4c8e61ed5e8a304b340b814f8e75973914903153ab9172a905883dd6115f616c2582228, 0x963987c84755ebbd4d2cc03ca8c4ca9d53e4c9489453848c5a5a8d088980da3f383480822000aee11022000550264882283b818273d15364ca06d0ed206f385300042c744b7bce0c00014b07728092d578991ed5e94eafa, 0x614c04882ae0b2b1ca287728092d820a69c342cb7a163a242c220648c63b5fe3c924472a2241aaba718d9ac18c893540c74088002baa05244001544633a285906202abb1120d2c1366936323dc50271a3a0ed000a587b57a, 0x2808d9820990ac6915b2c708860270d0b216604acd0548c958f9c8949a8fc2200052caa1578990683987b29f2375e94e9941a08c51b05633c4c9489a456ca71672d40960607c847514bbc0f2f4036bd94d2cc2ce709751a2, 0x8f6648001593c33c9361772440012347614c3b673a57a1d406a5242a74c029e55da7cb050bd43a88aa553547a91524530004ac7ce44a4d47e3b40054b8d11a52e24f8ee298002960683987b29f55e46ebd29d32834118877, 0x9ce78679d1349a2c4f080056678502cf24d85dcf080052c3987b29f55e4cabd29d4d61a89333440a002381924f33ca3ba6d3c2000ac8a6a2095e71ce72451c23b1929e4746562b34da9e63b8a60000dd3c4d33a200289a4d, 0x244e9a602b35031c27e2319348f91d4cb2809b8530005fe8da68077000a587b57a53a3994faaf0686508db0426434118a360ee5002223e14d410c0a4548c7854524e9e898a7926d0d44999a0440013cd31559162a28004e3, 0x2808ea382053c2a38002b33a2501334ad96b3e13924a49d18d97a609ce784001d14c55663dc7c4d8744004ad8f49b940a379047440050647c42e858d0000a581a0440ee3dabd29d1cca7d57994236c10acd104af38e739d1, 0x14c0002207714c34147231494a7e4a8f6af4a74730e555e6508db04566a06382053c27840023874cacce8940509265302538c65dd394ad53e000530d00881dc7b57a53a39872aaf32846d8249a9260de564c0566a068f26e, 0x4fd1c0f0c7740a94e5ac994947840049595a8e12b24d3e6a7c004b69580de49a313c2a3a4aba6470a38002814f71c63b26c51c002384634d89463bc7192a9f8f08000881dc530d051c8c52529f92a7865b28a2809c933470, 0x21742d428a696cacd354728f12d53e24a8ef265298a600144e96ba649a9aa3e8a60001103b8a69968f885d0b088001820e61ec3955791baf4a74ca0440ee299472b33c28c64d4934740de8f1409809b853000566a7d40a75, 0x264a444cab995b2d959a81751479373022801d885a554da1a8931e19891de4d27c4fc92a46a3b8e07242c3391ae47459832062aa94e14559c1f96a18309611d77acc5341d8002814ca9b6384774769f13f48d3c20024e4cb, 0xcc001334704ea3dabd29d1cc39557932522ae43c33d2322cc19031554a70e11b737cb396a04b08ec058521c4490ad47000ab31f4f0800566ea1402668e08ee8f26e4aa9b4f0c6d2ef3683f0000882987b57a53a39872aaf, 0x88299820f6af4a74730e555e4c959ba8504a028f4c04dc9d4a007e8f09f23ba5365b265255213c329832924664198368004cd1c13aaaf1325ec7b57a53a39872932572b71472e41f2b95552903484654933d2ac19836b59, 0x504e9a32c950ca49197b3249534033477a6c9f92228a9e250133066000a06562824d93de38262ad4c08a010b0cd312425125955beb05706250ecc5565ace198002618caa0a38a6c4a93de4ac6d4c45013923b8e01f800076, 0xaee0ac158005009287b57a53a39872aaf264b907cae5554a40d212b5247a0fe9f87761f8002804e520ca026e0ec002968b149b2564e32f4c41f8a02664e53ac36800088c107b57a53a39872aaf2642983b06d9581fa3232d, 0x1cc3d872aaf23d5e82d24a53a4c9488995721b65697b4ef3cd24c78a2095e514979209842e2788ca9ae75a800ed4153387e0e8ce895929166cec19031554a70a2ace5ae679a902b14c4641580052cef88c800af052453000, 0xb4acdd42b28f09253e4774a728a4ca4e4d13e2832690cc000220e61ec396bd2af0ccbfd8056e9a14492505a23d4b490d2705649d59ba85651e124a7c8ee94e5149949c9a27c5064d20ac000440ccbfd8056ea2549e68121, 0xa4e908335898ca1b63c48d46429a382800fc1cd9d12b1ba2cda903228aaa8330001ed5e94e8e61caabc99291132ae4e4a6b0d11f19c8dc24ad4059945064aa85300048a92679cf14d91de38a7c0da000730f61caabc8f57a, 0x2529b4351268eecd13e0fe91afa92ea1665a524001e190144d26d2d25200125d898caab6562b3564a023c1e18e09f1194779011b529a4d65a4640002b4961107b57a53a39872aaf264a444cab95fe1688f300add61689121, 0x1ed5e87caaa348518259a05c0395578e759657d85a9d5c8b957308f6084c84c9494c219492255664786400fe5b8871f6949000acc730f6af43e5551a428c12cd02e01caabc73acb2bec2d4eae45cab9847b042642667246d, 0x5da91232c72750984924f77727ae1f0f03acee88c8001cc3dabd2b9056110331190b23e5551a428c12cd02e01caabc73acb2bec2d4eae45cab9847b041321fa382322932b1410378c83f930ce48dafa90b54b8d4910000e6, 0x51a5bc7aa4444d479413fa1bc5ec71a9e1bc00025a9d8e4ea27b9687f00fd0f3504880003302b4961107b57a53abe8730e555e4c84cab9232165720f95caaa9481a4042a48a31573fa5597004b09268073ac41ee039610af, 0x4651b4b7a165dc951e4c7469c5ee9d28e1bc0025c484a3ca3800465a3ca09402269591c1fd2322f71b63a1292ee9b47a80055e2647b57a53a39872932522aa8a2a9c384ba825aef344b0c23a9a59807951a610ca4923232d, 0x2320014ea800e65f5a90f500019815a4b0883dabd29d1cc395579325222655c91923a2cc468590640c55529c384515672ea5a8b5c25847202bbd80b0a03ca68d12f4546b31618d81bcb1e328f58c91c559cac0ead48bec70, 0x59836154c724d6464190001ccae42ca4b1ed5e94eaaf1323d54826b4d8a7a404f88c88c941463958a99274e72de191a6aa9000a743197169aa980026b4d893e40463464a78004778e24653e4785200017d57baf41a0bab50, 0x572164195898caab6562b3564a023c27c8ee9b14f4809f0cb51924e8c739cb7864458aa8a2b4d684570190001ccae4158591bc199258441ed5e94e8e555e4c94889923a2cc19031554a70a2ac759cb50258475de0794d2a3, 0x15eb816595f6167f56eb035cab984791d088378e4c720fd1e03302b496ab6c4cac5665253e23245d1de31d2d4d8a78644f8296938ba0569cee207f1ef42c246290560003783302b496111820f6af4a74730e555e4c948899, 0x53abe9578992ac3944694609668073ac41eeb0857aed2aeb8024c724d8a7a404644648ba8f2823b5225a443f1b00a5a315c0015e0bc8d80000c9720f6af4a757d0e61f2aa957899348a48ab0e511a518259a01ceb107bac2, 0x1caabc73acb2bec104ca5540a84e720fe7d40c80002b088c10730f61cb5e9578661bc0c87c9c911aaaa3947823a6903f245524518f42e009668073ac459657c2b05501c5723bc714f8038000f6af43987caaa348a48feae4, 0x34039d65b0b1325ed123f207c841a03f70525362e055000a48feaed1ed5e8a304b1cc395579a01ceb117030b2642663bc71a3ca093e1da8f05a8f8c5d43a0ca564ed5fe364bda24600f2c758320003987b57a28c12cd02e0, 0x5247a44c9561ca518259a01ceb107bac25f42bd7030b41a0c935a6c9008ba93d2d9f07856595f3fab758180e6084c97fb00b0aa802a8569daa08960378c84614f3bb3f01540025349d2882b00028cb807b57a09639872aaf, 0xaa15a562b34a6a024c94b8c69913449a4bc966820320003987b57a1f2aa8d2146096681700e555e39d6595f132a48ab3045040de320fe4c293e723ea6820f82b0000880ad2588d1ed5e8730f955469157a9d5c8b957308f, 0x566eee2f48d8f0986564f71b2895171d69c8bfdfa4eda5ac01082dc1d6f282a8000563dabd0e61f2aa8d2146096b8185aaf132a48ab0e511a68073ac41eeb0906ae453abe8579e95cab984780e4961101926b4d91e240232, 0x9593ad7fa806015b950464b0b44930bf4a5b1b50b0550000c87b57a1cc3e5551a45247f57229d5f4abc4c9561ca234a304b34039d620f75842bd7682b5c0c2d06acb3d2b957308f01c92c221328e11d94012b3f09193d464, 0x9ef391f510607cd00be4f99764ed7fb2e1086b98a08016ad79c7d8526b27e0921004d0782a8000640ac7b57a1cc3e5551a428c12d7030b55e265491561ca234d00e75883dd6120d596a75722e55cc23c0724b08815519149, 0x5029e643c764641540002b0880c82ac71504a02384eb464524190000643987b57a1f2aa8d2146096681700e555e39d6595f3820ad491e92aea75722e55cc23c0724b088c117d132522264880555044b01b8758c8acc7f261, 0x96681700e759657cab8495247f54eafa2642655cc8765ea0638116773624f59ed48d3c52f56d5ff0f807aac5fc33dc517c2f73e46c800497266324728cb1dc2aceb0ad4d93a48765e9fa830660014cd194638e09402b000, 0x34039d620f75842bd7682b751195308663ac4c8923040cacc87f32d8c8b816595f3d2b75818d94648b82b4765023382acfd9145f27d38a7ded0048a23295169f89fc1b200125c654c32653a2af1cc3d8729247511cabd146]
private def sub_c_0_3 : List Nat := [0x880ca32a612495e94eb040cacca323a81f2aa8d2146096681700e759657c15a923d2264ab1fd496366564eb5fe46140aa077321cf7232682364000440651c87b57a1cc3e5551a45247f57229d5f4abc4c9561ca234a304b, 0x10d0720ea2746521c0c0001a6288510004d64646c80005692c223041ed5e94e8e61caabc990f911aaa8d22923d20ca32c72750984329248c9265990d94a05a93591822d1de564634fa9e53a270a080c8000e61ec39557932, 0x43f0ac0c00055e2647b57a53a398729325228b15529c59c709751575a812c23aef534b30b3945496ae42ca610cad363258933c0600f2f4036bd8d12c3546c2980910562be9411bd8e4ea0b58d90cc9110f20c1f6c0051393, 0x56abc4c8f6af4a74730e5264a441922c554a71671c25d455d6a04b08ebbd4d2cc2ce514d12c303ca8d8091055cb1d5c859496111822610ca492c4c64664d348c16f0312b1d42551ea89954c788e09f1194778cf200db1be, 0x1c0c82ca2c554a70e114558eb39751575a812c23aef602c280f29a344bd151acc58659c0c4659343d4a58864651c14829e01c0023294b8da868948668ee5dd2ec7a10c0017716f29699d2a4748f42d12ea5645b3f833000, 0x6eab433118934fd4808180003dabd29d55e264732b98c8cb54116f9aad343202b00092c6ca9e4d91e2324992972013e2824c92691748a928e8122a49601411212680da060000f6af4a74730e555e4c94889957211015a4b, 0x9aa7851903755b2008c49b2169d98150b4c40ac000f6af492c730f95721655789953a3949929128aa71671c25d455d6a04b5de07951847534b30b38f5344b0d162f4614c04073040311c11946d0569810d2549cd3564016f, 0x5222655ca9c1f2708a2ace0b2ba8abad409611d7781e534a8d661671ea06015c6454ca0a6a8180000607b57a4963987cab90b2abc4ca9d1ca4c948945538b38e12ea2aeb5025aef03ca8c23a9a59859c7a80e60897d29463, 0x1caabc73acb2bec2d8480e60826631cd54640de400fe5b8871f68320003dabd146096b8185b095247f4070e61caabc9946465a52d412809aae80f71238b6ee50b11d9af31d9790b9c40ac0024b01c3dabd29d1cc39557932, 0x2be7a4fea4b01cc109902b4be94a3c25b064a00959f84f4eee2f2251561101b95966ae828786f600cd83302b0015d08e0660007847b57a096a757d2af1cc3f88b4764d8321bd0dc210fb4220003c23987b57a28c12cd02e0, 0x616a48fe80e60839872aaf264a00959f87771788ea259349c4190374ec4624d832000e826ba544c13b670268217318190001ed5e873018554690a304b5c0c2d5789952455872a2c11a68073ac41eeb0906ae453abe857acb, 0x3df16c0c0009af385978440000ac7b57a1cc061551a428c12d7030b55e265491561ca8b0469a01ceb107bac241ab914eafa15eb2cafb093d292c07304064a7a382328da982734d52de8581bbea1fc0c8000f6af451825ae0, 0x2969cd32a6098c5026b90b4dd3880c0001cc3d872d7a55e4782d0a60560012580e1ed5e94eafa55e264730e5030aa8d222c524518feae411a558f4ae0096c25859a01ceb107bac215e834158328c8cb4a5a8250135422216, 0x8894a3bc710aa110004724971924c8554cf1dc220008e5195258569ab21d2825f65f3ae324994da9a941c773029f94448d0640012580e55e2640c4778e29f28f2825011e24a4d5740c02b756db0b44a46a320ad1c015c9a, 0x4a49b6324f750335e76a4d65a298004778e21542a80001d25125b041cc3d872aaf2655e95ca504d739a38a819ae5de76a05230ac82c8f911aaa8d20215245a8430007411ca32a4b064111282659c042d42cc606400239465, 0x4e926e710a65fec02b7512a4f22935cf749af98640008ef1c53f48d4b726597a7414c3200027d4fd418530000311ca32a4b01c0c8530569ab21d2825f65f3ae3232da169b485c779c49f8bbc7a0640000c4728ca03843055, 0x53a39872aaf264a444cab9348aa94e0f928ab382cad409611d7781e534a8d661671b2364004658e492c6405646494935a6d8c9264224765029d1382469fa50270259a0b441452780880023946590e3212926d8c8cb64cb2f, 0x311963900e4960c8640560891c540cfd0aa3dabd29d5f439872aaf264265491463fa7c418ae0096b907c88d616680672aa24a39d6e9563d2b1165b031ee57cbe2c27142bd068918baedc548fe6f4fbc868a900092c7b57a, 0x4d4f16650324dd49c190005500c819000ae83a41900001c3dabd29d5f4abc4c8e61ca92c0c4658e40c86422e0ac1102ac7c1b2a48a31fd3e22a418ae0096b907c88d612c2cd02aa43839cab1e95883dd610af41b1740c000, 0xa240acb302b0009ae3881801cc107b57a53abe9578991cc395491463fa0c57004b5c83e4469c9612c2cd02aa9a039cab2ff740b1165c9b94ea08640f72be42d3a46597eb09814994a0a0457ce68c6bb5d316f42c828e9205, 0x8d297c19000030039820f6af4a74730e555e4c9488994d71c4191a4554a707c94559c1a16a04b08ebbc0f29a546b30bab45056a0864465088579282818f939a4acad49a0ac004654a118e6a96119011000494740c02b74d0, 0x191251d0300add3428905823c48693ab27cc5ed124f75b8872008450002a69d54ba24824af1c7adcbfe53aee2de859e28a900149c1905592b271371404769ca380a9000bb8b7a160882d2568550005dd26a6d9ee110004e6, 0x5247f54eafa5582ca93c871905ed12494740fbe6820323c168f42b29d6a04fcc5e0b000232832a4e2a42ac8719127197a6e4be5026aa720aa0023282b030039578991cc3d872d7a5de5180f29a348bd1553011f211454c87, 0x616c241581801cabc4c8e61cb49c190555560797a9a4458a48d008d2ac39c7bacb58457c2c0a992b2b4220450005ed122817df1c1050a90003987b57a08a12d5789901c06015ae0612c2c2aaab03cbd4d21a01ca39d6595f, 0x4e3380578006083dabd2af5040de38a6d96cbfc8c4d055a168578008d40c82c000a7552e8956e5fee8253ba65049b63885500006007045a7552e8956e5fee824dca774c32085a6a60542d1b845001196910f6af411425ae0, 0x561142ad2715f2564e4a765e1d9372ff8e05026823b23c16a36aad4bf3541580001c060228550b00ac5784415e0000701808a1569382b1cc3d872d7a55f2b457c947413408f05a242ac93bceb0daa003b4649914153010b, 0x674154004725051c63249b94e42d3b25460542e56c804dc8de418550000600702b4953417fba093729c85b025271965fd2208a9b535477a169f9373079085dd1bc7a05600253cb674d44c19045000060070e61ec396bd2af, 0x28a2cd672ea68ed4818ab15a812c238de2b62cc0057a548079662a32cc378000f6af41f8398c80013552fa6049f1b64ac9c8e09b91d94015e00015c72030039820f6af4a74730e555e4c94112c06e1d42aaff2313412505a, 0x928e818056e9a1449251214929169385824e1b459a804f91dc57c994d141a8228403000007055740c02b7512a4e3dabd4940313402d0e61caabc8f24a0571c98229d264a444c9108c91c45787e1908b19d2aa2563754e1c2, 0x93725253a3e216c0a8582b4629291c0558c91c52a4ad4dd2e241aca46ecb23d2560560013a0550aa00118a4a3a32654fa6050318c2a8009280dc7b57a53a39872aaf26526a558454da1a893334056000070180571ca3c055, 0x3046c073049372511f0379352ae9106d0011c4158e61ec395578182360398223146d26e4a23e2160dd8150b0aa9b1315598f61540047147f20d374fd9d89b535c7648c915455104f0154000e61ec3955781823603982077, 0x1ca4c9720f911ab955512b5cc69047a9228c7f4fc1563d30b57004b776521859a02043ada0a161cef25620101900014b375166001258f6af4a74730e555e4c94889957216516073554cd4a28dd6a42bc000551cc3d872aaf, 0x4963dabd29d1cc394992b9a4497c194ab06f35457ae41f22355512b348b759aa9228c7f4fc3032ac7a616ae0096eec48b0b340408758e758804c7bc3158410c55cd716632021800464abc4c96f8c897ec2a4b1ed5e94e8e6, 0xa3e8f8a5a609c535d371404751c127a664cb1dd3f27c9e41540002b1cc3d872aaf03046c073048c91c42a86d5fec02b751290610e49c9a06e8f855a6049f38a6ba6e0ec5023823a0860026ace04e22ac0048355e266c2c64, 0x190378749774d23a4004749e4158748002b2966820de0009192b0ed3e68c8598c8000989374741660002182b03003a7106d48c958f9c8a9129353f2328e82bc000e61ec3955791b60834282a882a81b400280740c02b7512, 0x1bc00126ce2508988a00eb00010c730f61caabc0c11b01cc11d0300add44874c939560c9280489d6a066bced0883a40000e740c02b75120860ad258e61ec39557818236c128fa800ab31e4d10b4be0ca4c8af65ea126b940, 0x47526631c764a49e63b8af0008f885d0b1d20002182b4963987b0e555e0608d80e6083a41bc9395697d2804865b2667ba74936bfd8056e979448758de15e99d41d363023780024b4bf26597a848e83791947648d3ce88278, 0x5c83e4469a09fb1d1551251cf3e82b2dd76eb2c67303122520be3161da001820e61ec395578182361202182b496038578eba6c94a4ca74509380768009e73c5230eb00003a7304305692c0c0e99373817fb00add44857a83, 0x9cc10c15cd5500a0649cd710c110430001bc10c730f61caabc0c11b01cc1076cd5500a0655ced0903b4000de0860ac730f61caabc0c11b6095e94eafa2642641bc9395612076a6b1b31de9b29228c7f4f8cf3062b8025a7e, 0x2eea48a31fd3e319c18ae0096b907c88d340339551251ceb75dbacb606244a417c62c33800043502c10730f61caabc0c11b10c0de498481da0386f4e605692e7b8af08898a33940464a123b4994f294a3b8fb0003b4070de, 0x96125859a041839de52c469c3dd562c2164608248001cc3d872aaf2655e9360d95247f4f89e5062edc46925202002ac8b11f6001820e61ec395578182362181b8ed01c37a730430575e94eafa26426540cfd9f43ed360d9, 0x5deaac0f108000aa0ec9ca3aab72c297b7ba408005766c4234000f6af4a74730e555e4c8d222c5247f4f2849668edc130490003c157899b0a92c7b57a53abe8730e55c83e446ae5554b98d208f524518ab9fd20e558f4ae0, 0x5692c730f61caabc0c11b6082642408606f24c674630ac58a338fb5b840457a624eacbd8114098494885c9b092bfd5556e97944a7d108092001820f6af4a74730e555e4c948899220a70e11be59cba8abaae5a823425902, 0x55e0380c11b05610c24a3146d26e4a10b4e83a41bb0210c8fc57cfd9d8122c40eb3923654903101c00140a6e9042bc00262ab31ee3e26c10c000218e61ec39557818236039820de0932ac1ba809aa124000ed01c37a73043, 0x7cc3ec338c72d80ac0009d01c10e3384948449e4e0779f22e1394be0920004e80e8f41b5332729521240024d4ad1e82180003b36e6d01f062002455009fea20158003460264550051034a871500f4060003041cc3d872d7a, 0x9639d6595f0568e818cdb47007cb702b0000c421c6709320e41281062000a99ff116ae84e81d22410e33aab1f4bbc25ae0616c25f31fe2f68910e2dc0ee844248008df1f23dbe64d80c4002fe60442ca002b0621267a46f, 0x55801451d6ea24c080310b5fc0600714005749c00be606249e4695910d41a54a728ce1129082b001418248860008ed3347a0920026dd2d0620004e9ff116ae8a981d5563e9560051475ba8930200c42d7f018280bbd4a2e0, 0x3a7fca989d57422c892ab1f4ab0032fe60442d77a945c012c73acb2be01451d6ea24c2d8480e0300ac7f11ba4e0c5f30af8cf1b45c1e1438b71f682b0014ce91281170000b1177a429b4578003fe22d5d15313a025558fa, 0xc0ad20b02216501558fa5dea517004b1ceb2caf8a300abd5562b101a559160351eeb08d21fd616c24594808f07850e2dc7da0c53327219d1c1182013047a4f44d01a4001332729523380046d939388f6a5e48540018800, 0x9553554127e9093f9f30de00092d254d01da000a989d03a22d5d1a33fe449558fa5dea5073aac3d8999392524c297e384d54612a9410cf908e28bd8de0011b64e4e20627b6b683100068d73adb2a67fc45aba13a07489467, 0x2de3f9c2b7417c348000060569058110b28028c02c678da34818a721bd4cc1880013a074ff88b57454c031408ce01451b022160ad208314e4a106946d5563e9562fe5dea517004b1ceb2cafd6ea2437a3d0ed93294930a5f, 0x3ab9d6d9122a67fc45aba13aaac7d2f5558ac4069564580d47bac23487f57784b5c0c2c591ef4c0862300de0002740eaba22422cff9535563e9562fe5dea517004b1ceb2cafaf54580d585b0995324528c80a664963558d, 0x5563e97aaac562034ab22c06a3dd612ef096b81858d25027e5128de9424064dcdb46924a552548f52013da564ba9ae3b4fe4723780009d03a7fc45aba2a6025558fa558bf977a945c012c73acb2bf394b8515628404001a3, 0x5563e9562fe5dea517004b1ceb2caf9089f32ecbda8219ee288c80013a074ff88b57454c04aab1f4ab17f2ef528b80258e759657e7d52e2f8c588400003ab9d6d9122a67fc45aba13a0c40302b482c088594000a28eb7512, 0x9f92651cc704a31e9f325a912378004db9aa4849480050324a552548f52013da564ba9ae3b4fe4724840009d03a7fc45aba2a668d558fa558bf977a945c012c73acb2be4065126118c5748e00013a07445aba2a6448d19ff, 0x4820c46f47490e4d48091c9c72411a24d2112b27a06718e4d81580060442ca049b9b68d0909299252a92a135000a09404d5252001302519326491c9210000c40302b482c088594000a28eb75121bc3b48c91c9b64a490a60, 0x46b23e56c9528042c80a349c732cc92661460000e9533fe22d5d09d5563e977ae0096a5073acb55952eacd125955bab056f6255c2b89019cb454b85720192e6228310007fc45aba2a602402aab1f4ab051d6ea240197f02b, 0x3fea517004b1ceb2cafcbe498fd0ca5337113e0ba15b000ae84589d012acd402999d846c24149000421414fd28c0004e80e9db3cc845369fb2413faff9e52d13594500068c049622ee93464cf426c19c6f00009c0ad81240, 0x4c342a6d23a28a0000eae75b654cff88b574274890a309c0ac02b025563e97aaac562034ab2ef52839c25ae0616c250b16f13042d7f10101c0612b0de95b61506145566518a4cbe2b693063bf49f14cca280003a67d5d08b, 0x5b8d11c502727653e88c173583ec0001d2a67fc45aba13a025558fa5deb8025a941ceb2d5625ea201e8c28d162e57000242491228ad80003a54cff88b5742745184e604aac7d2ef5c012d4a0e7596ab0a2ce38d28e2968c4, 0x97d1dd332894982f1934f87245d05180033e07573adb116ae8a99a3224024ffac6570275558fa5581397aab101a5580d2fe5dea517004b1ceb2caf96e4c3190ca527203350841249c7255160f905e9542b4ed1f6a25404cc, 0x4ccc9a79cf87105d07d8005ceb6ca981d13a448cfaba11668cff82b00ac09558fa5eaab15880d2acbbd7004b52839d6584e1465140d4952be50085afe20203ac295b2dc0626a1944c24223215ca0c8ec7dc728f0a013e4a9, 0x596c2d8495f3283f9a15272fe891f4145000b9d6d9122a60744e99f57422cd19ff056015812ab1f4bd5562b101a55977ae0096a5073acb03457ca010b5fc4040716e03138c5c1944c31ca3c5278c8a012f27c24f2a683477, 0x1a559160351eeb0977ae0096a5073acb3487f585b0905e2c80fa6165b1910b16f50251647a0a3cc46a7b527a4c2be4887f4643b45da4a22c4ccad39a96a15d2aba628a0000eaba116024cf9124c31903281f5c012d4a0e7, 0x5c012d4a0e7596516722f5558ac4069564580d47bac23487f585b0905f23d051e65815fa48a320683b525527af949857cb52f68903fa16266569c8b7664015dd316a000b6ca99ff1162740e91257468d73aab1f4bd5562b1, 0x59657e723ea70a3f861959719440c28c300068c0eae75b6448a99ff116ae84eaab1f4bd5562b101a559160351eeb08d21fd5de12d7030b1647ed422294e5244f7a60431184bc8005b6074a99ff116ae84e9125ceaac7d2ef, 0x74a99ff57422c4e8091460ad812ab1f4bbd7004b52839d65b0b612ab07d9452d457ca010b5fc404070189c65e52b216a0c30c8d959a201e8c28d162e30c0011203aae8a988b13a024ffaab1f4ab17f2ef528b80258e7, 0x1803f8b60670d54867c0c3000b9d6d9533fe22d5d09d2240240e8050620ad812ab1f4bd5562b101a55977ae0096a5073acb45828c61a4046ae7a4795f28042d1a4cb4e51c2412662f72d9a33a80eb2f9254b54aa9964d0a3, 0x1ceb2cafa612b92647da3d2a20000283105690247b9e1464717f9019c65458110b1869852ac998f09787da3d28a00265a42a0c3ec0009d3feae8a991211607480ce35563e9562fe5dea517004b1ceb2cafb0b61339caed8d, 0x34628c02831056aac7d2ef5c012d4a0e7596ab12039e91e57d7f11c5fe516561518ca575410c69245140009d03a7fc45aba2a60141882b48123c80ce373c28c8e1515fe516561089f249d558fa558bf98110b5dea517004b, 0x3fe22d5d09d147264a2c6465a0141882b5563e97aaac562034ab22c06a3dd612ef096b818582f5285b8a889891e1fd40a0a3cd49d600349225e40009d6045008580e4e0a100c4a997c3ed325362a20000e9533fe22d5d09d, 0x9220d293c658365ed121dab0e520002e75b6448a99ff116ae95c01d13a5163232d00a0c415aab1f4bd5562b101a559160351eeb097784b5c0c2c17a942f22457f01a13123c3fa8141549d600349225e40001d5ceb6c89153, 0x8cb634bda2442c76899d878365e40019f346b6ca99ff116ae97381d13a448a28050620ad558fa5eaab15880d2ac8b01a8f7584bbc591a43fabb57004b52839d65b0b6120bc8a32d8c85e4999482be0684c48f42ca05052c0, 0x562034ab22c06a3dd612ef096b818580506323d0501a28aa50bcc98922a05400988cb3691d17f00067d6d9a32a67fc45aba03a274892e75563e977aac164ac406af53487f576ae0096a5073acb616c241791433a0d293d7c, 0x13a074a414500a0c415aab1f4bd5562b101a559160351eeb08d21fd5de12d7030b52806a47a60414798bfc715669525b19e9312465a57eb162626d19e00123e40a3233c0000eae75b6448a99ff116ae84e82b5563e97aaac, 0x5fe5ba50ca24c05200001d2a67fcd189d57422ca2805062c09558fa5deb8025a941ceb2d5614818c678af90b5fc404070182dc57671a602369586f491244acca4a812440004e8099693cc91122000b9d6d9122a67fc45aba, 0x5b654cff88b574275558fa5ea0ad562b101a014188a328a488a448f3cc5580d22c06a3dd612ef096b8185a0a580690fea94931246bf098a5b3691d19e000074a99ff116ae84eaab1f4bbd7004b52839d65aac2bebf88080e, 0xb5340a40005ceb6c891531167fd5d01d13a514518050620ad558fa5eaab15880d2ac8b01a8f7584bbd7004b52839d659a43fac2c9114803523d051e65805fe322b38e6678cea320695fa3294e23a16956922000074892e7, 0x944bfc518005ceb6c891533fe22c0eaba13a514912618c8cb40f8a300a0c415b025563e97aaac562034ab22c06a3dd612ef096b8185a9403523c4c20a3cc46997a815802be48a3222d624a43a699695531cf829c0000e857, 0x2fe678cf000224558cf000554a88bf80029cbb0a895100067c4eabf2a2000a72a1554a88a700013a55ca7000346238470002245eca2800a254eab71220007fc45aba2a6015558fa5580c4519452449863249929cbf880951, 0x11e75447800392754ea8003a2754ea800560b78ea800226508e88005f8724001c111e23c001c1382001582e63820017d9ae35c001781ae35c00179b0b35c000cf1a03400015f1da3400016888e5f0544cf0002a2678a8800, 0x42648c9180057448c9180056e84c002c83dc7b8002053dc7b8002a1554a890280033c7f8ff0005b662cff0005700a014000aee0a0140003b27b0f6000516f5cf60003b2784f0800012d18f08002a2764001ae11e890ea800, 0x48a91400112b1a914002974be7b891b2f4353880819143e88d13be845a910002ec45a8b40008b1fc8b40000965089c001ae11e859118002245bd0f800382644c880057c0400800003a0400800054a8690d00013b1010d000, 0xbdca614c000ae0a614c00068e94292000b20fd9fb0005fcfd9fb0004894ba1f4c088d22bcd4c72665126945b4605f26444e5b25885b520000e0d874d20015ea634c6000ffb854c6000d708f48a914002f048a914002bd, 0x953389322568ef41a82a885420027e1d528b35485a974811c0f09ec0507f9222909cf389979fb52498ca613853ca7cdc244000b9cdc1b80005394fa9f0002760a29f0005394f29e0002760b29e000bdc9c138000b9c9c138, 0x558ac4069564580d47bac26173ce7695944a5ec7f3e81fc0000e9a313a0255d08b3fe54c074915563e9562fe5dea517004b1ceb2caf929503330a34d71bd3b6760484da4988dcb1a4ee28638dd6f4a90004649329c142283, 0xa452ec939081fd38a6ba722be0004e81d3fe22d5d15322468c04aab1f4ab17f2ef528b80258e759657d85b092de8586f4f89e43f8648672e8c547f0005ceb6ca99ff5740744e80922422d558fa5dea517004b1ceb2cafaf5, 0x1e465c152326545208d1166daaa40046c91e1969d54bab344965560add5bd8943bac95c5274e52e15ca39c45a5d3e8be31b552000ff88b57454c4e8a300ac09558fa55850085afe01cbfe6dd6ea2406150a5f922a9241c71, 0x2cac4ab8571a615ca22aa900068cff88b2a6b6c0e9125ceb1804aba13aaac7d2ac5620357aaef528b80258e75971912faa93cc559160351eeb0985a0a164690feaed3a4c241781a906260b7a160fe5ed1257e266f362c491, 0x5b02e80001d2a67fc45aba13aaac7d2ef5c012d4a0e7596ab2a5d59a24b2ab7560ade59589570ae34c2b944556c0000e9533fe22d5d09d14657e3302b00aaac7d2ef5c012d4a0e7596ab23225f9ccaa6acd125955bab056f, 0x9a21fc998ba9a08c48ed2615e781bb134174000d1adb224b9c0e953116ae84e9ff570b18cfada5563e977ae0096a5073acb266c2585a242f6bd5562b101a559160351eeb08591a43fabb4179142b42e8c738d3a640049a31, 0x1753e93797c6ab42a83a3b8a429a3ba528e52ad188a60000756d9122a67fc4eae757422c158051471995b48f5563e97aaac562034ab22c06a3dd612ef096b8185a0a0347996049146452184a162dea504c0e75963e417cf9, 0x25a40ba0002740700e000b9d6d9533fe22d5d09d3464496301d57028c15805604aac7d2f5558ac4069564580d47bac25deb8025a941ceb2cd21fd616c245915f8ccaa5410cf56c0c80d48f1305bd0b20a3cca0560491, 0xbc0548a9000af4548a9000448548a9000be0a886e000a067e1451473558110b9b650015aff244a9d7f2eb52e681220a601c06254a7754293d302928ef38931a7c4b0124a55103c22e8370490015dc3706e0007645d0ba, 0x17d3b65896c0ce2a4001ae13626c0006e41426c002f00aa154002bd7d4154000a354ebad40cd50929051b0a693426c2a8490005fc4d89b000a067e0a39aa0ad53aeb52e126394651529402480035c23c548a90001b8548a9, 0x3a6000d1ccc24200051b0221736e6ba2343e50015aff54ebf975a974c1265380a914c90090c709da992588672be31cb78a90000258a96f000bdcaf95f000a54ba15f0009824ca835fe4894bc9a46c1553189b45b1c128a64, 0x4e84296f4de0017388510a0017b93a2740017393a274000eca4448800145bd34880000e85d0ba000cf1d23a40015f1d23a40017b94f29e0015c14f29e000e093b276000eca0a41400004b414140015e9d33a6000ffb8a, 0x60442e6d940056bfc912a75fcbad4b8499ae87c54cd5252a9090a70480904e9c994151ca32c8427653c6e9d20ba949224b13fc9bd419f124ae9c2480042649492800574494928005907c4f880040a7c4f8800012ac1b0a83, 0x68d932b700093123d06452aa655a804f92a679266552002998b85004866baa443e88cbc3f35520017b9782f00015eaa4548000ffb94548000d72294520003722945200089585542000479ae4182f0001a31782a4000a3, 0x23d0821000045178425586000e1914228000bfaa529caf88a11400054ccf89d228450002d938670c002db38670c001c131a6340008b57446c8d8003b2b0961000516f8161000012274aa154000af55fabf0007fdc92bf, 0x48e9f2834f24cc110002ff600932680bc54290876a34216aa63b9544da2e135cd79da110220008eec02680bc542908914ab964a028f1a09529b15bcf257e57c9d4ed512514aa2c22366363eac32d0840c71540005fcc718e, 0x28d8110b9b65017f922600a9d7f2344983b40c4718c920e682420934892fcd51fd35e7127203000249c9a4e22ae5489509200051b0221736ca02ff244c0153afe5d61251a24c1523b40c4d048411249c9a5012a532954, 0x5ee4f09e0005ce4f09e0005ce21c4380029c534a680013b05ca68005ee39c738005705347380003a54c45aba13a68cffaab1f4bbd7004b52839d65aac1925d1c40c9000af4fc1f80007fdc41f8000b20c698d000814fc18d, 0x9252a851b0221736c15aff244a9d7f2eb52e2992f9d24a490120cd58e51e23e98d4f51d9362b79f07e0648e72745a0a6a0a10e4f01197443404c5300057c04c0980003a04c09800012c58ba00040a08c1180003a08c11800, 0x33c758eb00057c758eb0005fe48953afe5d6a5e3c27a492a523b4891749b0a0cf89e632464800224504a080003a1bd4a00013a1f83f00033eb699d28900022d5d11e23c0000e85a0b40010992b2560015d12b25600022018, 0x5860005304403124a551401460ad202411933563824f54a00232caa5fea9d75a974e263495c9a0b44794487e02632536a6b3ad2c1528251ceaa4648003b2aa554800012d11548005700941280054aaa55280013b10554800, 0x1abd4d21fd5de12d7030b6122ca6bcfd97a859401294192e8f7a608b67a453000502a027e8490001117fcbb030060000a360442e6d940056a9d75a97088060532a501c1251b4655869c46489b4769167084400135654895, 0xadd44815a40146aac7d2ef5582c95880d5ea690feaed4580d47b9565c00be7ccbb14ca04bdcd58e0d19284728f07692c86f7af225a418b27ed9402800af04fc9f800346074ff88b57454d73adb13b2ec518055563e9562b1, 0x1642c80006e11c2c8590005a0b20590b20005fcc10b20002397c15111c00176203110001762110de0003753506a0016d9a31100bc002f72d20a40020501a0340001d052034002e734654cff88b5742748901d5b602558005, 0x5fec0153afe5d6a5d8102b14650085cdb0893e6484a80301266acba01c3b52024114d1c002c6528a754d01e13d8034ff2909c4cbd492632984e014a9f05ee1c1abec0de222680b21ee014002c81ee3dc002053d03dc001ae, 0x9a02f0a886f14c001641512a2000bf9e92a2002a5d4d1f4000ea9455fe3b5802977d0220c706f5423de680a60002383786f000b422d86f0006b8220440001b90c044000b201582b0005fcf782b0003b40723c2173180c000, 0xde4004417b2471a82a8da2f60016817b2f60016d3b92f60010990020000037100200000a88f79a05a40000e48297d304659ae298ab0005fe060769226009ba7102b4c12653984414c87c020faa9f546a94754ef41683249, 0x50b42cf40000dc848ed0000dd470c5800426410820000dc410820009f80157faa75fcbac070ed0309048e4d52ac608224d79c49b8ab00001c9057f8ed52f288bd9ee2980e131982000b201c038000bfcb480e4823b491297, 0x4689326815b178a84549da3160157f2974be93cb71ef8ef1f26ba4728a755370d07ed1a8b41ef000af4f79ef0007fdc79ef0000157faa75fcbad4b9e84be5ba6ba6e9c538485a8598c7a4000055ff266511019ae9ba7110b, 0x628848002ec07c0f8004d74dd38885c97a173154292e0f27e901a11044088002b8044088002d0422844002da7828440019f5b4cf5018005907e8fd00040a7e8fd00003a1e43c800116ae89712e000a9d758443d2bfd80122, 0x9a128cad994a66572bfc784b29f287d042a8550004a99233f002aff244c0153afe5d6a5c22104316768f4a34499341508bc3df1a41103e2dc848ca5338fa858b403e000bc10b216000af5fba1600022d5d19f32865000009, 0x600bad1a24c1531a6682a11787bd0b21f1b4088110005e08590b00057afd10b0006013405e2a12451a648cfc5fcbae999239640886f21f31d3b4af8c757e7bc00156922bfc9130054ebf975a9720338e514974689305490b, 0x5b467d9b8f700124e4d14b15200002aff54ebad4bcf992012480cd597403876a410302a4a29d54dc298f7ce29782202202b4c03dc378a6000bc0f79ef000af5f79ef0003b5804d797a11015a60178544378a90013f17f922, 0x55a48ca99f8a9c0283e2a8088f42515d60ac532ff244bf94bc6943e2a51b05a23d5fc6926348a6805f22d11026cb606f2974610d02829e784548009443dca585b3c52cca58002fe788f10005a052ca58005b4ed0a5800, 0x54ebacab4919f80141f1540447a015aff945264531225fca5c54a414795fe350d248a68139a1f4808f516a63a1620c1429f4340bcdc13ca30df54f1fe296e845480057052ca5800aea78ca580005053cf0828000b9c41883]
private def sub_c_0_4 : List Nat := [0x5b4cc90c0005fcbad4b95f18e19cb78c70014ce48ca94a2489802a75d6a5d20a3cafe34a3c1a04808f52cc893c65146c4ad1749083e5061a40000e87c0f8000f09ec5287f85d1b827e78c001c127e4fc002b0012d94dc000, 0x4f842c74cc58f0994110002ac0fa54c919f80157f922600a9d7f2eb52e550111e8933289288a9a6648e7c0d28d287c63ced28a755f422d110860c70100b64d13796c06af3611997044000e099732e000e09342680000499f, 0x11e880aa0001a4ec493000544348002ba11649854800a5a0c8190005fc6508dcd70641206f4ed1100000489d090120004938ca8d81f00000abfd53afe5d6a5e7e1569232a41125f4c093cf496e9ae8d12626e8ef24e4d4e2, 0x2b8a2a83032000bfc9103e11149d802fe5d6a5d11a1f1bd2b676aa11789b45484818efce3e12645b2c4aa1563d04e50da4c440f29e318924c0008a2f084c880001145e10810d8003824e49c8003835f4f400011e86cab000, 0x58c1782f000224b70a680043f3b5269921393d12814d4149bc2e926000b204e09c0005fcf909c0009b463cb11100001128007c485408a600abfc9130054ebf975a9711149ce993c138374191269af25480a5523925cad90b, 0xbc178002050bc178002da5750b42f0009571c91b032000089400329571c91b0220000894003e242a04532ff244a9d7f2eb52e0c920a3490e74c8e24027853e6b8889da49a718048d053415a50552a7c2f13810684819000, 0x4c01780002248319007236236bfc912a75d66349585e14c4980994f93528d38a3e203261304d79c41d82f0004820394b9944be74a50a1a0465310514f000b2093126000814f29260000256d19f66a298002130bc178002c8, 0xafc558002c82a85500017f3cc550000225fea9c532341db190aa4914be298002fe5d6a5c07464586318a7954000bb0ae94f00068c630c60013f0112ff9244726aa603d22980002254ebf975a9748203a3205e5872453096e, 0x9c542c858fe0000c82f2ff244038110a68f09e8ae4a12021624c2718e320d8049a49343c938fe9af4743b15d00119153afe5d6a5d3025f12a5ba6bc6d8ec26caa1562b8000d71562ac000371562ac001682c82ac5580017f, 0x480324c48008f097ce94e69c057690a1f90090244a0a48817cff0ba3704fc2f80003a17c2f8009af3893915d00042d1e4c62b80001905e8f02993d0225fe4898000e9071c63215c94326080a710b05752dc8a24e3fa6b876, 0x4f698e45d109e65286887a1fc6240000962e3f8000225fe48953aeb52e0c82f47814c9e87f2349552488e15c0be6263695d4813823b24f0be0017f92206417953aeb52e29a3c27a1fc0891a4922385702fc6aa42982404e0, 0x8d462522a6044687e700ab4c6324421e53cc7a49e8050007049e93d0015e09e93d000bc0f49e9000af5ff9e90004517842a3cc000372063ca000d1adb108210002418d51967bafe5d6a5e6bc6d2bb389204e04c51d94927a, 0x1101d8b7005000038914d70ed38a8e90b98a1d8002ff24417c11005a440f82f46a01d1c535ca98c920d53aeb52e915301de93026d388c9934930440000be08802aff244a9d7f2eb52e9051a0a69552488e0882b89ad29465, 0x7da2980008f35c8704400003a1943280057422c920760000164a1010bd38e562a75fcbad4b80e5672f940949532378ca16e0be0001154bae017800122a7544ab7822000a9d7f2eb52ebfc1105f00a03a38d224d60fa5485e, 0x156518e9945180000d18cf1560001105f625566b9022000b2aacd600be0001154b0bd5c41100054ebf975a9700b2525610118e17a7a05f48230c3b0654ab3e0a68883f02986022d156014000096182ac002f014c298002bd, 0x4c3295292546712da798c81900012f90b9b8c08e94e3482a5c619454dd37e85a2343e9c4fd3cd7d11c8648cf4a50ca55023460828648005d881c678005507606480035c30c618000dc8946180000a4227caa75fcbad4ba82, 0x2484900006e41a490004aa4968c24acad8c7484c918d3e24946791c000b40678cf000b69e10cf00022d5d12c19200120cf95d738e692614bf26e52cd1216c0a6e00b18e3266a4fd4ed42c644aa4968c256a6632402c0025f, 0xa59bc0eb00068c5d8bb00097c85b02483114114f95fcbad4bcfd1929da8591c4a4ce23e8b34c4902754ad8c631ca8924496634640eb258adc9e9f82123200017f2124240006ea624f40008e2584b0002d08bc4b0001ae, 0x49a400c74af1ae3ac001ae2124240008e0dc42484800590424848002ff1888480093642d812419f2bf975a974bf39a528c828a9ba85a7625d1c8e9a524d432a5524b1772725b0eb44687d2690031d2bc6b8c800054c758eb, 0x5d6a5c0590193642d810c89243ae7e8c94ed42c800049e91f463cf74a09ae5291c01600059a6246b2b48000060526e7caeb28a9ba85a7625d1c8e9a6a1943ae5a4a54a03ac004450453e5258bb4612725b0eb2131a111a1f, 0x54ebae6949220326c85a7660542c6426e1d64027a47d18f3dc92a6b23816cb71031b47a48000011e40c818005b467d9e16e00067d6d33e238000d708f4503ac001123003200001d0ea1d400241180014844450453e553afe, 0x3d0660cc00054dbc91d0012963191d0fc1f80021323a474002ba23a4740046d8e8950c700044687cf49890011964da7693492a52a6094f1b51a980000bf975a9729e3186300000a90405c651921d4844450451a8604f9, 0x5fcbad4ba4118002e32c6a20031a4d9802168f13b4aa60542c3f26e01600175c659369d98150b1903acc4cde934324c72400fca4927a638e11d86d2584f4476810ca1985b4ec07e000af4ec1d80007fdcc9d8000bdcb696d, 0x4dc3180000b00a4227c87e2360de7ecd320326c858e96049b83f0000160380290888a08a7caa75d6a5c604658d51901b8c645b26e52a452169d84ace16052d1370c79e93a93107e0000244e83706e0000290888a08a7caa7, 0x1a23f8028005fec022282201d2e824c71a452ec1924c06f3408d95b6711e279a7a4d93c460000016bfc02a414681f83f0002104665d9460fc000029080160383f0c618119130a5f94a02c004f92366501bc9b9fa42c74b02, 0x18c0029d2b61800000253f0fc0029d00ba7a02c0053aa7602c002a75d6a5d7f0052111141100b5fec02484a820231c3f00e1812e81f04906f1925d91b45a932352459a1268ada764e3388a04e0514a493fa63917440a507a, 0x1f83f00006e1f83f00000519923dcf2401a23f80001d09e3440000554ebad6554ba7402c2f8220180c43f31288a3024d8c69f54b9c00c7604cb06522e46f2725b51319800237043194000bfb2718e0017b8c618c0014a97c, 0x5d73e62282291e346be5262a83f00d0980fe88d0f8af2acc9519100290404841161da404002f72b44580009d55a4200017f6ec4040021322c400001c10fe1fc001d913026000295130260001d90340680001d03406800213, 0x33eb196c1650005fc12024000b1812024000765aa95a000bdc99933000b9c9993300001553aeb2443b6478d1af8c94aa0fc130558768005d64588c946000bdc8c919000a5698119000bdc8b116000a54b29160000dc02aa7, 0x2fe0700e0005ee1282500052a1282500000aa9d758370eaa0a3210118c518910ed91e346be5272a83f00d0980fe98111a1f3aa5589995a64a091191002ca5201200033c594b2800228bc0b2965000af8e097f2ca594002da, 0x84c80901000ae88d1010002741a034000bdc7e0fc000a547e0fc00044a720fc00001553aeb8ca092334730183a29684a5663440e1541363b4bcc91048000d708f1da3b40008e1da3b4002d05903b4768002ff3d876800, 0x16330348e6acd404a9922a9d759a00944049300c90a5945089b910754a2c2e2da3784a0de0005fc4a09400023cb696d000a54b696d00022ec116d0001b8508a100001553aeb05c46a739650005fd6011a0005fc1702e, 0xa0e0c00017fb066240017f7706000000554ebac0d098446754a29162f80017811622c0015ebfd22c00175ce38d345672a4e4a637a588b522cc605a8000120206f00000b19a39ab306803153aeb5012446f4694c03580d0d6, 0x2fe58c2300004801553aeb8cd1cc060fc0940d159c8524c4046b4930b49308f0b52f9220c01d528aa06171899529b0183b0060000bf8300600000e8300600007a046132b741814353abe86a1a43fb5ec729321f0ae59bbb4, 0x3b23506a00052adb06a000060a9c55aeb0480142510124c0d140980952594508d49f235a7d0ab0000255a0d60010b9d7a6ca6c350002a75d64980281a1362602317c2ac350230005ee3506a0003b23506a00052b3ec6a000, 0x2020de4985a0683f0230368e319159c838f277855a5c9ce50e452574ef4401b00003ab7ca1800012274ac8ab0000c153aeb0480142510106f24c2d034156352338f82680d81b0002fe0d81b0002ff6107c0005ee3506a000, 0xb44981b0468dc1298055d1f0465608d49f2600a18360009353042e8c850c000058dc2b021a4d91922a3d27d4bb1902500000a0c06048f048a9d7590106f24d1885a0341190f8460000da9d03106c000182a75d60900284a, 0x95293c1800000aa9d75824060302479262020de4985a4988c41b4e38d71a466d159ca3f27e8de16a11850c812ac132548240005fc2604c00076423046000a542304600007438046000014180c091e09153aeb2020de49a31, 0x44333c560368e919d268360000141802444333c562a75d723c0110106e498c00369f54b866ce723450c508d606c0027ccd3400ebc55a57a1c0d80000591ea9d75ce38d51a466d159ca498808341bc0dc50cfd2ac119d8491, 0x1363b652a3274c88c4c465a4d49c57a450eaa08ea9452671c41b26d4d21c27c19715819c1b000012d78560003826b038000228bc20d8360000164782454ebac1803603426c4c1542ac3b648834464c81d30300000c012005, 0x16a2407dc8c0600017b8b516a0014a8c416a00233488442a065f0360000164782454ebac1846b06c0082510199e0dd18c93060000028308d723c122a75d60684d9541db2941b2e84620d80000554ebac0d0240611ae47954, 0x1553aeb0480c16554ba7402c2f8220180c43f31288b26c634faa5ce0063b026580da37043048002a5a2e46f271d303600009002aa75d723c184668e6acc1b01a136550bccbe23533d408e89302611da3a9c71a685a53, 0x9a14882447908a90c55a7d28d436884f94ee0d8000fe0480146648f54ebac0300224c4041801f9cd19825031abb4f960a1719550803000a754f01880003a07c0f8004260c0180005900c01800040a0c0180005b4ae8d0830, 0xfe4ce4789b2a8260ab1453aa0690f91a0480de3921ba441142516d3a40410c0b50007642504a000a2df204a00067822845000b6ccc045000a9d7580519923c031541fc0684d91a0484040fc668d60dc4c1569228c918cab, 0x13055a48a32a4e1fc99a2319a3dd8808219a000d1adb104208000d219a3340008b3c03340008f20e31c002b812624c0017f0540a8002c60540a8002053d63100014e1803000009d814300002a75d6018028cc1fc0dabe527, 0x8cc2d480232a4e1fc999453aa88d0f8afa4c091414724361142516d4d2748080c02b43127d02a9a3150498c719a5224dba64e82aa4c8d41760a8001536ee350002ec1542a80000600a33247aa75d65507f01a1364681b57c, 0x3487c8d0248cc0aa910458e4ce23c00d1545685a8a4177230150003826c05d8002fe2905200029c2d45a80013b0405a80040a7dc5500011c114228005a11602280054ebac028cc91e018aa0fe03426c8d036af8260ab491, 0xc00153aeb00a332478fe0480180d09b2a84681b57ca4e260ab4914640a851a6103e5a9374642012642294874d32d2aba84d11e23ba7c00a0004ed8908a00153aeb00c014660fe06d5f29387f26723c4d954130558a29d5, 0x724520a4000a2e248a40006b8518a3000b8d078a3000b89ea07f000bf41b0360000cc1b036000074d4836000bf41502a0000cc1502a0000745382a000bf412024000448b0824000274c201a0006b84780600c00089131, 0x67c04b42176000164670580000e99d16a0016c8aa1540016d9bd1540017e8a714e0001996014e00002c8f1a35f29381943e88c032ee034262929870480aa48c981d08ec1b1158e51e6915364e094a4c87f1467185201a, 0x8f29542403d1883300052491e0691d0a730f4d93ea529142ec3283d1943100ca3b15695a828cc000300620c4000ae87e8c4000b8c1e83d0003001e83d00027d6283d07a0000e83d07a0014609f5c04448994213e001790c0, 0x11a2340000911a234000d41da3b4002db3683b4001421a8000e48cd19a0015842819a000479ae082104002e30821040028230e06a478a7054a045ac984e00b10f8cc9d92acbba5417726432a4c94a3300001a91e29cc38cc, 0xa06a478a730e10638c64a4520d308cc00c87d2a03d9d83101b83d000066370cc00061c0d48f14e0a8550cc9220d1188410331b82080000b2445a84130e0197721f4473e5b98cd9f43b44687f1f0104000d43183e0001d1, 0x8e83f0001774a83ec000cc8cd190208b51312464c4a58e89c126c99a489325589e0000150faee07aa040304a9f23182080033c76c1e80003523cc38a70540f6334734c219420ab31772450fa810580a80001d13a27820800, 0xaac41c00553aa83f80054ea9e3f40017f0a0140004675922780001a8d523c80c6b0691a583ce308cebd2e0ab4af22a882770540000d46b8d29840d00000a06a4782a24c4041801f8cc3301b89e1f63f00304190606800098, 0xb642604c000b9cd904c00006a3546b0691a47d0049c723c931010542782809b4c12764c0fd4748eea8cdaaa51d47f55520e2423c8b749c132585580540004e8b716e0013009015695282cad484240001072aa41c00575, 0x82a200002e734e148002d93a2020040003460200400000938ea5b073beac54c57baf5454d92bc4c323e6d46a93414859a312b08ec40498010314040002222945280022244ca1111000b9c4009e00074428050000024ac050, 0x23cd70e21c4000628e21c40017c8e21c4002ba004a97536a7d51aa51d5838e28a24291222295aef10e1e78aa388002ba22e45c002c83e8454000c53e044c000c518a000e18c518a000e8af15ae31400114100200002f1, 0x9c62423c8b749c0ea585580740016311233e0e81d00000a3e24ece30983108bc2c1c43bc851191c40008c931232001583ab2620008c919000bf48c9190000cc8c919000ae872119000350d310a000b4c778ef00022c778ef, 0x58c1901500000a06a47ce360e0107d46a8d71a68a83405461c5384c0a02786f29214a24e4ec919303f51d5519b5268045529c342e3a8fe59214aaa8f810041c899152963881d14556aa0448008000b89ec090000020c3804, 0x3523c1a0198da331108a7074a041e04c0c80640000933ed1c320005fa130260002245f82600058c1d01e00035c0e81d00006627c6a03a0740015d01d0780e80000530e87c03483a3f49d40c9314e8c648a600542ec1a000, 0x95b2611d0340741903a0a41000d0000d431e200001c90e81d0002b08441d0001ae4081900009f58afac1d00003526a478080320b241c648e27785aa609308ed2a1875671e639a5c06d22a762564d74165a249068000c3808, 0x50124e478a75dc2d4c38c40e81083f8bb055454524a11191d2569c60e8000602020e8002478a78cc0ea7d0c40e8358401741ba0e80000961c200001111401d00000591e29c0401905888d0faee16b1c6324834a877876a60, 0xa7d1e50ba49a854152b031000275590900003001c8390000741c83900001511a1f5dc61c5d82aa2b26250a701192663a4ad1007185208c000b8c40080000301070800004499807f0000140401905887d118340924841d01a, 0x32000c3a600542ec1a0000100641621f16a61e478a70632453002a1760c40000591e29c0401905888d0faee16a0681a0495004864983a0e81fc462601f610a4c47495b3b08ba3a4e08ece35241482f04003906330a67890, 0x568c48d0349522844d91f0721355b82400054dba03900084c1a034000b4164034068001028340680015d2da3100d0005598de0c4000190102d47e4a92ee9b01200001006a479870322d41621f0631946882406924474036, 0x740014a83a074000459d70740017b8240480014a9700480000c80891e0901c8981f800a4424d1f6404f9c644ac126470ab4f14400100000a01940c830720000281901006a4782400c0c642c83a3f49d2684192649880a60, 0xe83583f93310e201d1802000ae04b880000bb03f87f00022c8687f000025a0074000bb02684d00022c8304d000014040190040700d46d1988841648f24c60080a812ad192418a15240e82084200054db90410006b84783a, 0x380b00019f6ac0700001d0c6068002fd032064000332e2064001a3010020000f41720200048f004e79200d100400002c8f0340200c8020380b273c6d19888412126203454c00429520b85089409a0ea7cc85a3e31a7d116, 0x56a1364e2724dc5003180000a131508bc7961340019e398130002c80841080017f3f2108000055032481e04c0592613949c146a85a703a56a755e583a000008174f91ac2344383a000b641702e000b9d5702e00061c0c81a, 0xa16054262a117842c3584d3da80cbc248484261e64fe136054002a813626c005741e626c002131302600006e21c260005770d61ac002c602a054000760ca5b84b8003dc48c46094000b404608c000b69df88c00001461945, 0x490636a8102a9852f83a0988d1184a502a0000110b60498520caa2b8949d04728fb2013b262a16130004e29c09c81d00000b19d408024831b4044924688c26783a18610831cf99084ac4a49894a8e5392710ec1944bc9c, 0x3f6a782900000a0094bc674831b40425f3dc48c2098b09a5155a9d54d21acff3c712e8c04c32f0df270a88970001b9008980000094bd339531f6400be29a7e04b8001a48cc358009f33f2424faa3c3246b08c10013400467, 0x4831b4290989c442e6f8830d626c29000938546710185fe26c5009b000538500a0000276088a0000b9c4d89b0015d4d289b0012711846700490636a619328f11c9ed3029dd2f48b13000233b2f4dc984423022801ac85852, 0x19235a4905210e2004209874a08c002052fe2604c0005700756350713000004b310a40024880252f19d20c6d0105142902312734435cd50073e84217413021c11800560db84c00046119c012418da9844c32f0d600118002, 0x8da020118760a440c6d4d51373e418c8418d3e88fd1e1921d05049295417450c803f0534118003462fc50800012ccc5000035c23c4d89b0004485a09b000af829052000ae8770520012451800800490411cf99f92127d51e, 0x460401448520405a41000057008010000aee080100005a0148290005b4eec2900000a0094bc674831b4040970461043b05220636a6ab7b1367fa7cc8418d3e864b8414621c11800012ca85180000a25e48a30004a5e33a41, 0x479272711ed0d69de99cbe3e72017f8a36001480011220428c002344612f84b80024697d41075193248b723446014832ccf94eb0950852000678e2052000020012419f33f2424faa3c3246b0800412452f9ee24613426800, 0x9a2340a0001a8668268005a60500a0000fa0500a000a3c4a43584a000016338024831b54b82345a134a2ab53aa7bde38529228c0359299252a8e92520951f6401681102981180000b19d5a94500490636a5f0a425e4cb2f, 0x3010c8b400126597a3c9c4128000059228c2338024831b425492954985294d58fb2000a0754d8221830a514e7540a00039229c5380051713c538000040ba7c88d0a4294002d90a4148002e7378148000050040b95a814, 0x2ea344000050040b809190198048001d119833000009198330005766c0330002c6024048000bf29a221e78c4000aa0e68bf000b4c5d8bb00022c750bb0003505c8b9000b6cdf0b90007245a8b5000a2e270b5000b8c5a0b4, 0x15d4a38c4000b9cd68a8000510200400007fdce8400003001f83f0000741f83f0003127a01214e100540e2024000049361c4000888a8150000698a8150000d704008000163040080001e78a71a229c002fd1a234400033, 0x9220081746d1689485acaaa302e4668840822ec093e68f47cd3f0bfa1a29c1f8ac0812c57fca71b291a7450f4f00fc002f11b23640009d1b2364000404de2a0624d11d020020000288bc61d0e8000bdc620c4000ae0620c4, 0x460ba33a418da02248a300291ca4214556a75435cd50942d12903f16b2aa7d0b99a2334093e68f49f82050d0821c4090005ce6c4388003a21042080001210420800aecd902080058c1c42000000b35633c843aaad4a2c72, 0xd61ac0006e43a1ac002614bf398118000049063682302497c200120001027ccfc14b3e82000000b19c012418da5155a9d50294ce54c7d9000fc4430679e100002fd07e0fc001122ec0fc004670048c03584a02800002802, 0xd6a111e2752e742a56a6214e002a5c699328f43580000a5155a9d579e1000008f35c0540a8002252180a800a6724654c804a20500000500490636c6702a0498380428aad4ea82308005299ca99001aca6b0679e048001ae, 0x83ea4f0fd02b546a94757cc534443060802d665c875fe521414d023c116730cd9d62423c2594934102000019b1d256a3219a0013125193919d190cd00023cd70b516a000890b516a001540a716a002a5c6900927a4cc92, 0xd21e3a52149a7cc66a569ee7b5281290280027a0024aa1a894c9b1c46084282e1983340001d0d41a800484a3c2d4000051903ac228600c0000479ae0c0180001120c0180002a80c0180002a83b81140000500450249307, 0x9529463a47a00c9592d4f9a1f4313c014000014090024831a911a1f5dd1964949916a8f11ca7300c5024d4740c0934f9ac14ad57646d0649332c5e2a169cf242000000a04804002482051184929328f11c94008088c300b5, 0x1000920cf90633f24251e9f4934218c99542946b4808f522d368c61009ad2ea7f9e25681050d0801844b8b5040000698cb16a00004b0f12e001630610c2001098400800015d12f080000028120049040a46a0808c04bc91, 0x8e948526a549e87cd60caa95c95aaf282253236b0a610c2202b598a12e93a562ff2b821924cd0178a846ca16040002830860c050043000ac959ab40970015aa7598a49d592b35681000018943b0c20000921f02898248a30, 0x99680dd44ac0d80200007d0d81b0002132503340040816a0bc6580011c2d45a8005a11805a8005004acc688c1000006a0200400004eac704000001241028082350230280000281202898248a30ad800920a1f44608003487, 0x92926c85a7660542c59842000906394874a0a064923446126e5a10b4d4c0a858b3084000028024831a811b079c6050090080ec194100241bca5c4988310121ca29d55021083a1d3197248460444688c24ec9802a8e5390cd, 0x5dc050012410d801818c8449a10e3d48b01401d3d860a1f430212494873405e2a169cf240380048321e3a28026a180212349252a92a06c0012524d90b4ed42c2100002800920b070091a8118089cc10804000084a0249234, 0x1521b03e80000a01818a4d0872023d48b4f743d3f87c014a225626d0d42a43607400067d6d33f0d800045aba2600280000701005009002482bfd1a4929549852a18e8f49593dc8ba1f43124a5794601c0000502402111a1f, 0x43ebb80a002482a00038748e9485269f358295aaec8d0fa20e600864da9ae7b8070001d464a4d3e695920d219548c0464f74a221a4c10b4ec99a858860001a85491c118000028bc542d39e48830009fc3e00a5112b13686a, 0x1180028310b4ed42c4300000a00920c828c71c12fa509331f4278a30e80000eb00a7492d1accf09ebfc278008db388f6814000020a02724cd1c0090004c49b8188080000140124102402003c8490e0180380000a04804223, 0x8da01e46c7a0252700a23c0e8a043b48428a1e4ea84c09e2f1508937960500000569c24c004920981300000556a1e4000020242303b0760000080910b47942c970790e8a013d4764d92a91a4944c21d832a030ec0013f886, 0x14600002c8490e0182780000e00920c6d8ce050262772821d03b04f905271391401903ac22bd10280000284508a00001241484a382784f0000143b076000aa0ee87600023cd722a0e800245c894b29ee3184c00119c01241, 0x280000124100e05027b078d51a03ea594b5234038008ed22528be60fa000028070049057721f44613c51c74a42934c91f358294535a56abb18e468835012a91a07d9802193306028013c0000500c0c64124d0871ea44a7b, 0x78240278850a61f41082e1463241e000012d7c648005b228c518005ce700518002fe0841080058c084108005a01f43e8005b4ee83e80057014c298002a6de827800ae84a81e00048695e4d82c00094238145212a041603c, 0xe902340024831a8170530341403307d10a0006a1af0fa000e48660cc0015841d0cc000d70530a600171a0b0a600002b0609e002882418f138e56a350d724a4cc9ea0a12490a7947899e8302c9621e93c4ed0d42a436066, 0x19600089172196001402973dc110d00ba2f6b086c0440014192ba5ea20214000024831a8118074811a0022599171e1284700280f0a684f10aa5c518c9028000ec8c919200145bd5192000028a3146000cf1c814600002088, 0x8d00523b2508e49467948904738d1a86b9252664f23c54224c42d060841f02218705c32c0d0cd0a03782200000a3786f0001a864c6f00000a334668005c4334668002243346680055033466800af0728b23dc19a0017e8cb, 0x760016c9d10760ec001120760ec00004a96c1e348508d723d200b39b20ed4250a076002719df3654558103b37e1ac1d800aecdbc35800a971a4023073be35453a3457926c85b024c49ba56c7446a140000024831a803a40, 0x1d200024831aa340230291da44a514a13ca3904495b2d4a28793aa1414b9233dc78c4001400008c1003b1960682108c0a08d0a411e0d63dc280001801ac358005744143580058a27dff0500000141d83b00023cd703b, 0x6492886b00098111a1f088901208508f1441284703252b51a883925265802800928f11eaffa0d26d3c3a89da140002604809052cc764a294256c7246a20e49499600a091e23d7414192f0500000140300600001577044, 0xa2e220a70007243586b000ac20d06b0009014b8a34881400022343e111202414c01423286b95a8d441c92932c01402824e6bfe5f49a0540ac921510de0a80026030e0a85382a000bf4538a70000cc538a700067d468a7, 0x2fa1f4000074800080a04443e88c0302a8c6140c382e0a61ac538ed0fb2b51a8b392526465a7019b2600a0005fa3346680022459c668005c4f706580000a718598000040b9269920d21f46607d000b1834869000724538a7, 0xa3d2082221f4462342818d4c00a8158b51860500030744687c2200748120801241909478170530fa1cc5288d14e9807686b11a000c3c9214e8d11a84d98029c0000509a134002e27ca29c0001d0e61cc002fd0fa1f400033, 0xae048891000a5d200a34892484a23446b39e53c9c92b298092724940aa5b14099e938640eb08b3e1ed3ce15235c9a10314e2d4380940003486d8b5000349d60a70006781502a000af8e582a00001d2000248205183c84, 0x9054ba401469112fa924c72725323d0249c8a00c808ae085702a9553197fca796c94c15000938500228c84682d52502a16d33c658d7054000ec8cb19600145be2196000a9abb16c000d18b616a0009e887747015168a7, 0x6284081802482a5c03a401469124251e9044acc68944bea493189113c30c15235954a39278bc54224e3b12c6fe9e8109511251e25826d3ad2d2250c90263709d0e7512e885709200022c8c0ae000ae04909200034c49092, 0x78a8b5d1bb5278f48098a004a0980002604a09e7c0250005fc13827000b1813827000814130260000741302600000a7c80748120920c842566354b8a3488c1c18d1e12897d4926313c2445391d0542491a88351c0a800307, 0x488904919048cb1a8153c550125516a3510724a5555d52493d60a6355247c4f13912424800009652248000051360a800197276f4813800004a5c03a4014691120b079f20c64251e9044acc689452497d3189e1220a88191f, 0x52e01d200a34882494918b0700a9e2c9546a20c32492932c0037a70478bfca8cc912400012892004a5c038a304c09d202416f6278488948e47c63daa95064e449000256635d1a2d80a30c9e91d1280001300252e01d200a3, 0xa0d3852f0a700124a4ca3d4e74144e0008e51952809b0000094b80714609813a40488904128928e07c44e09b12d1ca7c0e72de278488a701a04e19892000ac004b6314e0016409612c0007a09612c001641ea13600013002, 0x3dc0e2354e76f627848c0b7470d5169e80ab3d0818a816c034001c11a54445b00016a245bda92316f14f10640de2d40000d0270cc5a800482a5d200a34891c04d8273c229ca289e92aded1aa929252644e2824788f539cd7, 0x480910130271282494018d8661e64aa359252a94925f49edee3547b13d026058700e00014b9ee071195bd92b31a27848ba31288b4820551280000a092004a5c038a304c09d202444831c04d8a701a04cf61451bb2551a8b5, 0x1aa3540029530a35400574af03806580057a30c618003fee30618001e8308610008eca0e058111510da060b516a000e08b516a0015419b16a001641f61500015f0110220000e811022000f413919229c0000248201c51a97]
private def sub_c_0_5 : List Nat := [0x78b254322353c41bc0680001a0504900252e01c5182604e901222410e11ca3289b8ed1ed2cc8ba2029c5a89e6f662c613c51868b49f8cb1aa36ddb0de1521c00014e1bc3780009d830378002f71b636c002b82a436c002f7, 0xde1c0000d23721bc002be39c1900002a9388f43206f0e00a80008e0e01c0002d08c21c00017f3c81bc001ae410190002353c41903782a00098d0901004e000038a3004a5c0a2404829101302701a250380916f6a48c582a, 0xe00aa3805517c9423c47d3f09644714d1b84e64489227e32c3782a00076449092000a2dec892000af8e808e000244068071460094b8144809054918b0700a82a9231011c84d8648ed1ec64a5918429ca68dc91630c9f8cb, 0x6f8e70b614d18216e7805b00034c608c1000154690db0008405f89417b1186900011e8505e8009e816c5a8e216a000698bd16a001541cf12800003a4000490645c894f41c000002482a5c0689104e01c51814480a48c5838, 0x1460094ba4048318e3420aa300404c4655004acc68707668b46dc7d8f67c53592519e16c0000d00e28c012970289012089104e0aa31c68415460080988cb39d40080a2a1c04a0b517e36d1685b1432a91a23594e0a8000b5, 0x8ca16c038a352e9002a98b4c6278169f30e02fd0847078c2f49c82d000451782c817a2f4002058082f40009417b0bde413f1422d4169b805a0010282d05a0000e82d05a001640b516a001029fc16a0017811484228400007, 0x45a2604f02700e90232838524202380be1462fc6d8946f8e70a68dc2723084913f1961bc6f00000e28d2000248322e448708e03085f0c17380586d80057c0580b00003a0580b0000125406080044ee844c09800000920c6a, 0x48322e44a5913000003a400049063ec7b4a00e00000d05416c038a3004a5d202418cb1aa8c19105a8b44c09e04ea481c0809051c05f16c1bc7ce3e894022e70610921b0784f601305a0000682a0b600920a978d5460c882d, 0xa543780000d05416c1683817e01c5180252e901208271b71d8538c94b2308a68dc91630c9f8cb0de36c00002482a5c0682705416c1683817e01c51a401369405f0db8f07e04a25929a3709c89227e32c378db00001d20002, 0x3168484f0db8ec940ed0a61c04e453000228bc20f0e00009646d8e01424fc6d8005e03807000057afc4700000dc8546d80001a0a82d82d1300e00812300e28c0124132236c4f22745a378690d2000451782c81bc37800205, 0x1244fc6586f142000f71234be964614781869406c4707d02009e9d31b00006f0db4b31e2882500c81c4538c91425346e0e00de2840008f1c03800057421e380001ee24697e3b09b4a02023c08e1244fc6c1b83c2a506d800, 0x13c36d2cc784a0190538c950637012ba201a0001386f04e000472591851e061a500c84fc658a71925346e06f0de0023b25017d1e0fc08e29a3709c89227e32c3788e000040530a113c09c6c4764a02fa3c1f811c5346e139, 0x5a009c138005b4f0c138003824dc128000045a27a2c1053576af5610c359250ca40305a52592404b38a700b20300017b82504a0014a82504a000892a004a000038a3004a5d2024101a0a82d82d070260694e360e28516827, 0x3a60b4002404688d64e49596c0482d80052e901208409548d11aca708000232c728c6a049084916d35ce9cfa13c0a81685d08000004ab06ba0b4000096860a80000748000920c8b9121c1430b50811c9359253e209c13800, 0x8c71a00c0278ec325548118e51e13d01800001d204680300946d4631460094ba4104e52816a80256634204784d6494f88cf04e0013d0921740582000000e9023180252e906394848ca9ac203a80ca0b44f05b954a04908b6, 0x19e1000005d3ac04467aa93e2174002be0ba174002ba1e2174000071460094ba400e0100a5040000060038a348000920ce38d408ca61382462000982d0000094bc8204e784f6013026000a28b604e000038a3004a5d20241, 0x48000920a971460340c0298e52123289b4be0e04c4708ec964120c9552044068002d05367183c04812831a349400900001805a100b44f40700a67382900001c5180252e901208da04a04d4012b31a1023c05d1929ac929f1, 0x780004eacd0780017fa342b80e0004e29be42c1680002290632c994788f4124e2a0c00d2f5100060012046348200dd405b925266510494788f57fd069589e0018004788f442ce204800120a3446a16e53ba80220000a007, 0x13eb160006400027dcb85d0008f11ece208000008a418cb1c82982e480066318034a42d130caa0d6a049c49505a0f01e00008126e702ff0952841e03c000bf42504a000448c184a00042c1c3029b92946403c0800006a03c, 0x8c72a835a811092542ece2070572528cd1001903785d00027d62bf51000017585d2160e0ae30294a320758cd7e61903785d0004445106f00027dc8064000bae4dce05fe12a6305d0c81bc2e8002221bc378001a62b437800, 0x100001718640c8000602260c8002384764f40f00049c46b24a4c89c4789ce834e14bc090002404831ca32811078175d426100724a4c89b4788f4124708ed41a510494b2bfe884ac4f000c0005305cbad2004093297d290b4, 0xb23343e06900067da807c000b182c859000008171874b895e8803c1181f00524f9553bd4006449c202560b95ff3b58006907ea844986c1083c0470cc0d80000288e11c0006a19611c001713df108000e48801000015841f, 0xe0500680330e90120c9c46a09034a618c74764c05919a1b0120005fa1b0360000661b03600003a3d43600000401c0a00d0060924e2350a661d202414bf39e7086ca0c2181c4ac4a6939354aa9e93e23c28029a0f25f069, 0x1f256530129e72d92ba49a2003c0000f19aa85804cf5fe03c0007d50061c3600f0b21f24c0844e32b24d05a01e00169ad9332210002e27c21f00000501e03c002c601e03c000096b6024002d90d21a4002db3661a400002, 0x1b33e13326228003c001879593b57fa666005015089308a3204708e000b89f188e00093d2983c8f14403e2570cd3cc4308600035043086000b6cdb886000b8c3e07c0003010f07c00098673d150d20ba31a800e72a804a53, 0x121ca4c0872d0a498d80900067dad072000b6431062000b9c288620006f02885100034ebb579aeb5dcd41b2114a3c288620e4d6c28800500a0a5f0860009867382e01e21a55280504192380801732544724e9e92c57fcbe, 0x38000091870ca9567c24e9ba42e64a720f012a318870321940019f6b021c002c60f01e0004b594c9540780047a0800185305c61d202414c21a673d1501e8d11a85b92b29929a4e02492a7a4f80d421a7486297c1f439a72, 0x1142280028b8982280049b08529e6790b178a8449b0208a32075bcc0480000100702803401a400488f404c994688d42dc9502403d250659ce93a7c06a4da070048000382180e0009e9454101879d218a5f07d0e607039168, 0x9a000e48a614c00145c4d14c00050c7807893d364632521ccaecbb67014a798a20ce2b0510005b2288510005b66d8510004a49ae4d4704e2284004b19612c93589c00118e3824f11c001402820c822a6b88009a134001c9, 0x23d2cc1d04d0000ea552800c82e44003a000420472800fa1cc1d28949e2701e4784da1f03309f2740e80009f58b0044f8001802704e0005744304e0009c40917fb0005c61c5e2a11261365508e0d81684e0a2280114758a6, 0x9320340185305c61d2024107422c6b89c0d92083c9d528af2c1d00011e2704e000ae83fc4e0005a622c458001163b04580030f29e4a0cd5041b25508e0f80002cca72901980002e4820917fa340712667104d92a52268012, 0x8038140121024ca4001a14c0184d30e1f17f8380752c44706c19a22e68038000bf44588b0000ccb308b000008038140121024c80d00661d2049b5fec001d4959aea854106c9542381d0000040264daff60001c0a040, 0x49d3e13686a0380440008630e98529ce749d3e27486a0c52f93d87d0e71d8390d102200003a350069000124190804404c6813696a3b00d0000192b4ad3e69340480000e9000101401a14c01809080134330384688d653803, 0x4f6250a08920380000680746a00d2000960f2092b07002800001807480009208098d51a12d0988ec9dd28cad01200003a350048d001a4102223404c6a04008c2103b0220011aa3448016e4e49594e8f40900f49404432ce7, 0x1e0b8298111001040a014000350dd8140000743d8110009014b8a33d803c000074800091a23501a0454b8a302816e4e49594e04807a4a99e070a28790c67b00680001a0440a02900e8d64a8a3004a5c01a4060f20813070, 0x20620d804ae5ff33e562461b293a44c789f05043b27c07e13c1c026000b89f38380000b8130bb16689c6d518206e7c41c486001bc130003920981300051711c130009552484701c00000c03a40004904ea9454ee1e645c89, 0x92b18c0180230e0801349947a9ce7089824ec017fccf0b233417826000bf41782f0000cc1782f0000755302f00001d2000d038008170530c82001781450535c1018792b1c2318034829843488e52539e8a8261e44746d518, 0x1841340009e122e8c210005ee5e81f80035c0ec1d8000dc8ac1d80052e5043b242124c0017aff10c0e8002464b49de4a82f00001c5180252e00d20241130940a0c7802c9640b0001242e80b01600005003a4001a071414d7, 0x292540e2829ae098d02971460a40793b1ba05a354e707522e44a7c16a9181dd0d10cbfe5d02807e1340b85b13c2442122d0ab0188187102603c0000252e53c608c20b60000281702e0016301702e0014bbc845a109bf14f, 0x2e0017e81602c0001998602c0013bc95484c017fccf48c3663b0140000340180700403c382804ee5043b495484c017fccf48c04cc387d0e61646681401e000cfb52028001202971462480980001a00c03a4000490631c70, 0x182244140a822a0a42a2610801767f03a0760fc1c011000aa0ea03f0000ccb583b000b881d03a000b422103a001266492700520008a02805000178c0e050001739ba04c0017381c038000698890380000281702e0006a19c, 0x1f1940809b4be2623b4994ee9651e495adabfe3802905f324078000040454ba4101f19403a40030828280100200000124101f1963900d00601d2018705c050f9c8b9121304c28702205a4acfd8c743420a4602e07013498, 0x1a00c012414ac90a3502393c0440000f00601d20002482c1e424824ac1c00800001a00c03a4000490407c84904a38382422821d03b49c92a9c93d9400261147581001e000e481002000145c500200000680300e90001241, 0x68e02221f44620c04cad00c0e6410090008e0bb9924d802400002006039804cf5fe01c0000748000c0781191296804c6300600007810012034018074800092d2468d12602221f4460a4280ed05c14c3580900003c08009, 0x97d39d929940220024e4954e40080180e5fe0465b4be16ec948d8120015d64da2f91f1b91d81100000e41c8250203c0000900e0080680f11013c0814d01a0005e2a1126f28080000071f23da6c01e0024e49502403400007, 0x8ef1f279a580f404c0a0d102c27c6381100067d6d33902c0000e8680280014b8d517404c000099392540100f4dc501394630071c04ab0221603a524d09662c03ba4cafecbd3e08e8ee0480049c92a9c80100301cbfc08812, 0x2c0008901602c001540e102c0001bcd79da07c5bce70280026b4eca6604c001d528a1e5e58120000240380200603a4e49501e9b8ea94560450085a728c71c008ca49a12cc090b00ee5208f24c64b22e3c32f24e9ac48510, 0xafec940e1a058451676cd749c0700000200603abfb250c82283ccd7038070002d9038070002e70380700024e0a33b40e0009f14cd35a65963269260180005e0252c234005c000451903ac0b0160000140b01600023cd7016, 0x2b697a830190000080180eaff2e84a807126a845e0166045014201703007273a5f9329301b9870f00640d08702e0012fa844527ec919ee04c8441783700084c1782f000ae89682f000bc013026000af5fd8260000080180e, 0x53204c00007126a845e00900400c074828c71c04a8120260504311b002bfc0080000400c074ba8c71c04ac8200e24d508bc0120040b8190393e00c26b98b1de5890b49091e8300100001c018029ce0b66fa5f0ac42e51478, 0x5fe4202d02105c28810800164084108005ff31a63a4c038001368a19da16926108034000012ff006005404648e2024038954bf1d81e4e702f1e28826d9e73b52ba7897693050a932813880b01800090943c8a02e0026bced, 0x1b4094138210007641b837000a2ded83700019c3a8035011900100e30e0b85d82d1680d8560a41882104a0370700e81b00018a7d41d0005c40e01c0005a10f01c0005c40dc1b8005a10e41b8005b20b4168005ce6d416800, 0x4038570189309c40d4780789900e10b04257676a990300000101100200c07007178a844981203126138a808e31905701a8f00f13201c2169ea449279f0bfe508090ea2313fcf349c19c10a4c93496c1b2973a457c1b82a, 0x2932940d0000071ca32d220040393589ba6d26252a70034068002614ab26679cb44909ae3b81a0000440080900e0080180e5011c40c0245332b25a26b8f0ce13d4f39129080c00000604400a808c91c4038bc54224c09009, 0x12cc741300018a38c128005c4090120005a10dc120005b2b4cca821000bf40e81d0000cc0e81d0000744081d0008a4632a404c2080e0210380008a2f084e084002f7038070002e727c070004650020080180e0351da5a259, 0x418bd1e4b4e06600232c7200e0080180e4d626e3bd3693096e798292b609c000025ff3f67d0038e519691121012038351494db1de9b25b50d1d8e289b9332612626598e42e7101c30e0b8550bb1a2074560c40420a012025, 0x554a707c9c2356b3975157562b514c04b08ebbd4db016140794d1a21348317a2a3598bb40db4e1c887a1244b35a2fdd58331b406c002af1336147b57a53a398729325228b15529c384b39751575a812c239055dec058501e, 0x1c0697f8ae04c09e3b47b960965430179312863bcf34e01512480ab112648581b16a07042ce2014000fd81c03c0bc0e0005a00780f0005b4f100f0005f206c0d80013a06c0d8004d63dabd29d5f439872aaf264a44882b9, 0x4db1de3e2798ec0694ba2d18c74cf782a13c2440d93917ac4c1a80a00023e9581b0011c93686a0071969100230e0b8550bb1a2074560c40420a01202512cc740d000022004018188e51969112100e2f1508930253f404802, 0x1400003811178a844981200202401813014052394659fa122910184d71d80bcf31569e28800a000004038038ef4d93ccf39129080c000022004018188e51969112100e2f1508930253f4014fa01522c93d104f13cc5486a, 0x90747e9380f24335a7611b3281226b8189f49ac528d69687584f0915fe06a580dc27239dd10010007640d01a000a2def01a00001c088935422f0048030040480511b02935a764fd329488244d70309ae3b0179e62ad3c510, 0x4769b8a000900001c0180201203400ce360e0107d4691fa08ea8c6aaa446e3a80a4ee03d3730228042d394db11c2dc2e0010000088d8031d2342710ab4af440078000293580500001201c0100301c0455089300202a7c831, 0xc00109920022000bfbe901a0000080700400c074e360e0107d4691fa08ea8c6aaa51d5f30094c139a4c0204768e82300d95a9080480013a1b40680060e01c020fa1fb546a94757cc00801c690471a88dce30020293b80f, 0x603a7cc83a3ea041f4fc9f42946300901aa8449ac201200253cb616e0340000507a0240000900201c0100301c1110fa231072b4030399f347e93cfc9232a67d11b0ee98052ba6056498630480680c006cf80221fc338a0, 0x28a1e408c9c4dc5011da729011b69980900001803802006038049941700345e2a112604a8f83293642c74b0202c0240007794e03400002236018038039ce024ea9450f20443b80d0120005e2a1126f2c0880000d39c03802, 0x9e69793c510024000068060132563a00200603a7c011922c965f4d79dabfd270190220023c47201a01804c9500e00c010134f4ce04650f484044000060132563a00100e0080b23b2800340000600201c0100301c026939d5, 0x2f5b678a5e030000068060132540380300442d3a50bb11265354f32b60500000200603a99d220920180481301b254008074e004a7110ba176213558b9e73c40b8120000080180ea674882480601204e4a8075329841495b, 0xa2095c0c00000c034088129c31967380992a0080180e9232a5928954d72fa6bced8eebfd2726a4f92c6b6a47a0c0500000d00c0264a80200603a99d22026124094984be9400a4c99c4bfd4c8189e69793c51002400003803, 0x1d246c008070072727101f9cf38407a3a02e90a8250c4ae024000030040180480d0223a48dce201407c0300001a01804c9500e0080180e02204a73c659c205009a80a3a9da38cc99c49b57f81802f5b68227f0220027988c, 0xc004038020060380b1404763380546701a0280000502a028000070060080480a01b38e3480f4c1398048000040288d80301e34055a57a2003c0000700605d2150fa1895c0780008887d1188301a0007487799602800002, 0x19c020a00020014b42c0040000180100301c0240500400325467008280004000020120283b80600201c01a4d2ee588304f45829b18155ead442eb098a936185270970020000480600200c010048d2988119409b48e802000, 0x120000085e00e0000092200c00001b120080000085f00600001445004000008220040000180600200a3e0b18fa9b4008000060180080415e00a4e00729a22027810004000018060020105780a0052540100000c0080180e, 0xc03007ace00c0000300e01ab280300000c30803000004048020088b805a3f8f4c092138001a02c0000700d40006d0ea1aa2006800a0090d2bc9b01a0000500929a220278100160000507e0140000080b01400000d3a, 0x3540500000538e014001122bc04c0008f35c8240900000e0080580400c02808009002c09c050a01e2c17f80d1952046f811000006a581000000405d1393803c0780000603933272ad51c00780000213807000006010c5003, 0x96a9fe49a5e19400e3ba408d89412cc7600600001a6b4db5aa3f80300001c0580600200802011026c09c050a01e2c17f80c9f419c0a0c62be0a80a000002008020060cebfc064fa0ae148168146d2050002d9028050002e7, 0x5650030000080230270000c010000020180380b0094280680f160bfc088120260140a4790065043a07679000c0000400401803b027014280782c007440018000040100380600202c05010510c09c000d160bfd2480c, 0x43ac0180000200c3a0010000040194100c000008030ec014000050031e8008000020080700ba260224e0010000100100146e01400004017270020000060400500108887d1184302404c02bc50080000100902000d96003, 0xa0180080300e009e8801000010010c80040000200208a01c00004]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 3017 90 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
