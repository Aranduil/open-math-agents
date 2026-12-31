import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (33, false), (101, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x5e14b0006e04b0005e04b0003e04b, 0x5e24b0003e24b0007a14b0006e14b, 0xb063000070630007a24b0006e24b, 0xd063000430630002306300013063, 0x49063000290630001906300015063, 0x52063000320630005106300031063, 0x640630004c0630002c0630001c063, 0x1801738b1002d18b0005806300038063, 0x5d4710005147101405948b1802738b, 0x5d871000518710005d671000516710, 0x5dc7100051c7100051a7100039a710, 0x49481000354810005e47100051e710, 0x498810004d681000496810004d4810, 0x49c810004da8100049a810004d8810, 0x4a0810004de8100049e810004dc810, 0x51491000494910005e681000526810, 0x3d8910005169100049691000396910, 0x51a9100049a9100051891000498910, 0x51e9100049e9100051c9100049c910, 0x49aa10005e491000520910004a0910, 0x49ea10005daa100051aa10004daa10, 0x5e6a10005e4a100051ea10004dea10, 0x5dcb100051cb10004dcb100049cb10, 0x5e6b1000526b10005e4b10004e0b10, 0x520c10004e0c10004a0c100049ec10, 0x49cd10005e6c1000526c10005e4c10, 0x5e6d1000526d10005e4d10004dcd10, 0x5e4f10005e6e1000526e10005e4e10, 0x51461800454618005ed21000526f10, 0x556618005166180045661800594618, 0x558618005186180045861800596618, 0x59a6180055a6180051a6180045a618, 0x526618004606180045e6180045c618, 0x454818005ec618005e661800566618, 0x41881800596818004d681800456818, 0x45a81800598818004d881800458818, 0x4dc8180045c8180059a818004da818, 0x566818004e0818004de8180045e818, 0x516918005949180055491800514918, 0x558918005189180059691800556918, 0x55a9180051a9180039a91800598918, 0x59c9180055c9180051c9180059a918, 0x5aa91800568918005209180051e918, 0x55aa180051aa18004daa180045aa18, 0x51ea18004dea180045ea180059aa18, 0x45cb18005e6a1800566a180055ea18, 0x526b1800460b180051cb18004dcb18, 0x51ec180045ec18005e6b1800566b18, 0x526c1800560c18004e0c1800460c18, 0x4dcd180045cd18005e6c1800566c18, 0x526e18005e6d1800566d1800526d18, 0x566f1800526f18005e6e1800566e18, 0x554520004945200045452000569318, 0x458520005965200049652000456520, 0x55852000518520004d852000498520, 0x55a5200049a5200045a52000598520, 0x55c5200051c5200045c5200059a520, 0x526520005e45200055e5200045e520, 0x51472000454720005e652000566520, 0x458720005d67200051672000456720, 0x45a720005d87200055872000518720, 0x55c7200045c720005da7200051a720, 0x5de7200051e7200045e720005dc720, 0x51492000494920005ec72000460720, 0x496920004169200059492000554920, 0x498920005969200055692000516920, 0x49a920005989200055892000518920, 0x49c9200059a9200055a9200051a920, 0x55e9200059c9200055c9200051c920, 0x5aa92000568920005a49200059e920, 0x51aa20004daa200049aa200045aa20, 0x49ea20005daa200059aa200055aa20, 0x45cb20005eca20005e4a200051ea20, 0x560b2000520b2000460b20005dcb20, 0x5ecb2000526b20005e4b20005e0b20, 0x460c200051ec200049ec200045ec20, 0x5a0c2000520c20004e0c20004a0c20, 0x5ecc20005e6c2000526c20005e4c20, 0x55cd200051cd200049cd200045cd20, 0x5e6d2000526d20005e4d20005dcd20, 0x5e6e20005e4e200045ee20005ecd20, 0x454628005ed220005e4f20005ece20, 0x498628004586280049662800456628, 0x51a6280049a6280045a62800518628, 0x5e4628004606280045e6280045c628, 0x49482800454828005e662800526628, 0x4588280049682800456828004d4828, 0x49a8280045a828004d882800498828, 0x45e828004dc8280045c828004da828, 0x49aa280045aa2800566828005a4828, 0x55ea280049ea280055aa28004daa28, 0x45cb28005aaa2800566a28005a4a28, 0x5a4b28004a0b2800460b28004dcb28, 0x45ec28005aab2800566b2800526b28, 0x460c280055ec28004dec280049ec28, 0x526c28005a4c28004e0c28004a0c28, 0x49cd280045cd28005aac2800566c28, 0x566d2800526d28005a4d28004dcd28, 0x5aae2800566e28005a4e28004dee28, 0x569328005ed2280056702800566f28, 0x516730004567300051473000454730, 0x5d87300051873000458730005d6730, 0x45c730005da7300051a7300045a730, 0x460730005de7300055e7300045e730, 0x45aa30005ec7300056873000520730, 0x45ea300059aa300055aa300051aa30, 0x5aaa3000568a30005e4a300051ea30, 0x460b30005dcb300045cb30005eca30, 0x568b30005e4b3000560b3000520b30, 0x51ec300045ec30005ecb30005aab30, 0x5e0c3000520c3000460c300055ec30, 0x5ecc30005aac3000568c30005e4c30, 0x520d30005dcd300051cd300045cd30, 0x5ecd3000568d30005e6d30005e4d30, 0x5ece3000568e30005e4e300045ee30, 0x51aa380045aa3800569330005ed230, 0x568a380055ea380051ea38005daa38, 0x460b38005dcb380051cb380045cb38, 0x55ec380051ec380045ec3800568b38, 0x568c38005e0c3800520c3800460c38, 0x568d38005dcd380051cd380045cd38, 0x4daa400049aa400045aa4000568e38, 0x566a40005a4a400049ea400045ea40, 0x4e0b4000460b40004dcb400045cb40, 0x59ec400049ec400045ec40005a4b40, 0x566c40005a4c40004a0c4000460c40, 0x5a4d40004dcd400049cd400045cd40, 0x51aa48005a4e400045ee40005aad40, 0x568a48005a4a480055ea480055aa48, 0x55cb480051cb480049cb48005aaa48, 0x560b4800520b48004a0b480059cb48, 0x5aab4800568b48005a4b48005a0b48, 0x59ec480055ec480051ec480049ec48, 0x568c48005a4c4800520c48004a0c48, 0x5a4d480051cd480049cd48005aac48, 0x568e48005a4e48005aad4800568d48, 0x56934800569048005a5048005aae48, 0x5e6d5000566d50005e4d50005a4d50, 0x5a4f50005ecd50005aad5000568d50, 0x5aaf5000568f50005e6f5000566f50, 0x5a4e5800569350005ed250005ecf50, 0x5e6e5800566e5800526e58005e4e58, 0x5e5058005ece58005aae5800568e58, 0x5ab058005e70580056705800527058, 0x5a4f6000569358005ed258005ed058, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x569360005ed260005ed060005ab060, 0x5e6e6800566e6800526e68005e4e68, 0x5a5068005ece68005aae6800568e68, 0x5ab06800569068005e706800527068, 0x526f70005a4f7000569368005ed268, 0x569370005ed270005aaf70005e6f70, 0xb1062010a906201005ed280005ed278, 0xb1882010a9882010b1462010a946201, 0xbd622010b5222010b4e22010aca2201, 0xbd0a3010b1ca301091ca3010a488301, 0xa20c4010ac8e3010a48e30109c8e301, 0xb5104010ac904010a49040109c8c401, 0xb50e50109a4e5010bd504010bd10401, 0x9a507010b5106010ac906010ba50601, 0xbd229010b4e29010ac907010ba50701, 0x72883110628831105a883110bd62901, 0x6b0831106ac8311062c831108288311, 0x728a3110628a31105a8a31107308311, 0x7aca31106aca311062ca3110828a311, 0xaad4311062d43110730a31106b0a311, 0xb3143110ab14311073143110b2d4311, 0xab1631106b163110b3943110ab94311, 0xabd63110b3563110ab563110b316311, 0xab983110b3583110ab583110b3d6311, 0x5a8c4110ac1e3110abda3110b398311, 0x62cc4110828c4110728c4110628c411, 0x62d44110730c41106b0c41106acc411, 0xb3144110ab14411073144110b2d4411, 0xac144110b3944110ab9441108394411, 0xab564110b3164110ab1641106b16411, 0xab584110b3d64110abd64110b356411, 0xabda4110b3984110ab984110b358411, 0xb3145110ab1451107314511062d4511, 0x6b165110b4145110b3945110ab94511, 0xb3d651107b565110b3165110ab16511, 0xb3985110ab985110b3585110ab58511, 0x73146110aad4611062d46110b3da511, 0xab94611083946110b3146110ab14611, 0xb3166110ab1661106b166110b394611, 0xabd66110b3566110ab5661107b56611, 0xab986110b3586110ab586110b3d6611, 0x62d44190b41c6110abda6110b398611, 0x93944190931441907314419092d4419, 0x7b564190931641906b1641909414419, 0xa398419093984190935841909356419, 0x828e5190728e5190628e51905a8e519, 0x730e51906b0e51906ace519062ce519, 0x73145190bad4519062d451907b4e519, 0xbb945190a394519083945190a314519, 0xbb1651906b165190bc145190a414519, 0xa3985190bb585190bbd65190bb56519, 0x62d47190a41c5190bbda5190bb98519, 0x9314719073147190b2d4719092d4719, 0xb39471909394719083947190b314719, 0xb3167190931671906b1671909414719, 0x93d67190b3567190935671907b56719, 0x93987190b358719093587190b3d6719, 0x5a906210941e7190b3da7190b398719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0x9b146210731462109ad4621092d4621, 0x931662106b1662109b9462108394621, 0x9b9862109b5862107b5662109b16621, 0xa31482107314821062d482109c1c621, 0xab948210a394821083948210ab14821, 0x7b568210ab168210a31682106b16821, 0xabd68210a3d68210ab568210a356821, 0xab988210a3988210ab588210a358821, 0x72927290629272905a927290abda821, 0x731272906b1272906ad2729062d2729, 0x73147290aad4729062d472907b52729, 0xab94729083947290b3147290ab14729, 0x7b567290b31672906b167290b394729, 0xb3d67290abd67290b3567290ab56729, 0xb3987290ab987290b3587290ab58729, 0x73149290bad4929062d49290b3da729, 0xbc149290bb94929083949290bb14929, 0xbb5692907b569290bb1692906b16929, 0x5a928310bb989290bb589290bbd6929, 0x62d2831082928310729283106292831, 0x731283106b1283107ad283106ad2831, 0x73148310b2d4831062d483107b52831, 0xab94831083948310b3148310ab14831, 0xb3168310ab1683106b168310b394831, 0xb3d68310abd68310ab5683107b56831, 0xb3988310ab988310b3588310ab58831, 0x9ad4931062d49310b41c8310b3da831, 0x9b949310839493109b1493107314931, 0x7b5693109b1693106b1693109c14931, 0x9b9893109b5893109bd693109b56931, 0x72928390629283905a9283909bda931, 0x7ad283906ad2839062d283908292839, 0xaad4839062d48390731283906b12839, 0xb3148390ab14839073148390b2d4839, 0x6b168390b3948390ab9483908394839, 0xab5683907b568390b3168390ab16839, 0xab588390b3d68390abd68390b356839, 0xabda8390b3988390ab988390b358839, 0x9ad4939062d49390b41c8390b3da839, 0x9c1493909b9493909b1493907314939, 0x9b5693907b5693909b1693906b16939, 0x9bda93909b9893909b5893909bd6939, 0x73149410bad4941062d494109c1c939, 0xbc149410bb94941083949410bb14941, 0xbb589410bb569410bb1694106b16941, 0x5108200049082000410820bb98941, 0x4b882000690820006108200059082, 0x5c082000540820004c0820006b882, 0x4a102000421020006d88200064882, 0x6a102000621020005a10200052102, 0x541020004c1020006b9020004b902, 0x6d10200065102000649020005c102, 0x532020004b202000432020006d902, 0x4ba020006b202000632020005b202, 0x5c202000542020004c2020006ba02, 0x6da020006d2020006520200064a02, 0x6530200064b02000543020004c302, 0x543820004c3820006db020006d302, 0x4990a0004190a0006db8200064b82, 0x6990a0006190a0005990a0005190a, 0x6510a0006490a0005c10a0005410a, 0x4a98a0004298a0006d90a0006d10a, 0x6a98a0006298a0005a98a0005298a, 0x6498a0005c18a0005418a0004c18a, 0x4c28a0006d98a0006d18a0006518a, 0x6528a00064a8a0005c28a0005428a, 0x5c38a0005438a0006da8a0006d28a, 0x6b992000639920005b99200064b8a, 0x649920005c192000541920004c192, 0x542120006d9920006d19200065192, 0x6d2120006521200064a120005c212, 0x5c392000543920004c3920006da12, 0x6db920006d3920006539200064b92, 0x6529a00064a9a0005429a0004c29a, 0x5439a0004c39a0006da9a0006d29a, 0x6d39a0006539a00064b9a0005c39a, 0x6d3220005c322000543220006db9a, 0x5c3a2000543a20004c3a20006db22, 0x6dba20006d3a2000653a200064ba2, 0x6d32a0006532a00064b2a0005c32a, 0x653aa00064baa0005c3aa0006db2a, 0x64bb20004c3b20006dbaa0006d3aa, 0xc000000040006d3b2000653b2, 0x540000003c0000003400000024, 0xa4000000840000006c00000064, 0xdf400000de4000000c4000000bc, 0xe5c00000e3c00000e2400000e0c, 0xe8c00000e7c00000e6c00000e64, 0x100400000ffc00000ff400000e94, 0x102c000010240000101c00001014, 0x10540000104c0000104400001034, 0x108c00001084000010740000105c, 0x10b4000010ac000010a400001094, 0x1104000010e4000010d4000010bc, 0x11240000111c000011140000110c, 0x11440000113c000011340000112c, 0x12240000121c000012140000114c, 0x12440000123c000012340000122c, 0x132c0000125c000012540000124c, 0x31d000000ee0000015d0000133c, 0x32e0000010e000003fe0000023d]
private def sub_c_0_0 : List Nat := [0x93d24c0049291f24e4ec9300124e6a4d293924c004d69a726e498009213524ac9200135648c90929240004d592324249c90001356484929220026948f921246480009a523e4849000134a47c8f0012f119a3300131a1642c, 0x510a200049451680d0180044935945a8b000a3146a2444800027cd651aa340004f9aca31460009289c53a04f09e0026bcd34e89d0004934e32864a0009a735d38a7100124e69cd694124c0049391f24a4fc9300124e6a4d2, 0x4fc9f8002884e49cc1e83d0001ca69a734e600249ca59260024a82e9272924980005d24e51c9500125138c9394524c002894e29d01702e0000f827a89512001442744e40f81f0000e534d392720009c53a0720e4001124d8, 0x7c13d42a850010b119c2b85a8ca1722c46112a4f8008588ce15c2d4650b912a2a8872780028d51883e498009269f93f0004fd26e4e27f93a9f8002884f22624e80092a0ba6c2794f20026ba6b9380014628d22f26c0003d, 0x4d934c00283321294002249b0a0d4180051aa2c8c4a400135d36ca3000a31468ab944000174954f5284001a31fca0a500000e49c141000502a247f0fe0000f546a8c9ae0f93ca8850245d35a82130a040028551268cd1800, 0x92125e480009253524849692000146a8c4308600028d516841080004fd2865149c94729252a829b468e6da849b80026aa839249d9440219b60024a82e4ec9d8004d39ad3664dc9c9b400146a8b1593640003d50135800072, 0x8588ce15c2d4650b92a21892d25c0028c05c1ca4a28b51aa22492839ab2424acd74ec9e54283d4488124b27b1302b14526c4dc4588c02193126537c9a10a735439ab37ceca4b00051aa31124d8408750f03e292c002494d4, 0x4e4a35462799ae1c45589c19eab0678004e89c432ce2000ffe272459c2002162338570b51942e4528a917a308d93800027351810c218008588ce15cc79970b51942e8650d914ccd9bd37c004c99bb378004cf885374004dc, 0x58c4b67380091e4b4968009aeb19630009aeb296500051841673000945366724d328f3940028128e51c004954eb3900028c92a1c940a7650aa2d46cd750645c8c2754e09b0738871589e1369909c600139a720e21c400273, 0x4df3ac000431393a675000518a35392734f335c55a540cc311544e9000a304e09c0009cd390669d00021623381b021fd8438570b51942e4210c914a2a4591b117ce14710320dce248a8fd20c8a90433c38ce3939396732ca, 0x9c010e1623385b0ad01c9c93b36672cec9cc5b5634ed9dc4b677b675953c01d2d16c13c6790009ab248ad4f10009c41d03a0009cc11cf0000a3084cef00123e6a8d89dc00247cd41e13b4002762da5b4000724dd3b0004d7, 0x9f4b88d73b17588267d800516825048009226b8d700050a6f67d000506a20af4f9001248f69ed0000f543cf80009c42a054000a14e6cf70009da4d4f60012424ac989333d4002762cb3d00049451645a798009b89fa4bc32, 0x42e0013f2108a10b119c2b85a8ca1720392f0ca1b4df4548a421ce08948b273c6c9d091a43cea9c73ae4e4f293b366728119a73b2734f39e85b5634f525f3be7b2ca9ee0e82a4f86c06ae789ed5a33e67dc0e9ce0027ba53, 0x8588ce15c2d4650b901c3286c8a914c594a685e794da9e72927ac9c9ed364aa4ec2da5fdc2cfb00013dc2b850009d8bf97f0009d9429542a80013f2174a70b119c2b85a8c9019eb3eefc67900007c13df8bf100125145a17, 0x4073ce524f59393da6c9549d85b5c2b882f85f0004d52f85f00004f710e200028b41a834002734e41ae7e800810fed1b4fc0010b119c2b85a8c901cf29b53ce524f59393da6c9549d85b4bfb858cc00233c638cc94e31800, 0x9fc0022c46b48e834000438c6842162338570b51942e818ffd1dc668bf3f22ca2987c8bd182478d695a7ec174bb20d20a0d91c5f269cd913d271554e31925f000279192324004d7554aa80028b13c2780042c4670ae16a32, 0x38b406810c50faabcbe0000e4abd578009a52443e87d0009e4628c50010b119c2b85a8ca174758e88a681000448eca8080050a714e28000e4bcd798004f2216800009aeb21640000872727f4e31393fc0049c9c73f464aaa, 0x5102444880051a280500004e325022d04000a3545a19a060013f42c4670ae63ce799932c21a1093d3ee16a3285c80cbe4e24a716514c3e8868c106cfd9ff28a6cce59c734e764e69d6b2279cf4a004fd3ecf79f53e1799ab, 0x8b28a61f44345e8c24420d9fb3fe514d99ca28271cd39d939957ceb5913cc7f4f41234007a93f4fb3de7c5055e665cdbbd975a7c8be0009247c8f90009226dcdb80050aa2648cd432e658cc46732e000e287da0541400279, 0xf400248cd432c65800283510584b08009ee24682d06a0e002833aa3e4f75d699da0c00248cd433a674004dc9f065cdbbd975a7ca830009930d6338004fd3710849e9cf3ee31c2c4670ae16a3285d31e664cb0865f281d04, 0xa12bce8539167228276b33a0c002698fe11a0d599b481e34280002e9aea34394945172566a48f9c69ac5626c22c9d53d0f01e318c788004e4a201a83500134a4908d11a000cb07aa10c2e848009ab244a5d0800134a4887a, 0xa0c53e84d0a6663c57fb440ed418004d29221d83b00092abfd7f80094538e75d008588ce16c2b40631450501a140013b14f29e0013f4d99a63fa764f494538e75d009e69f683c2c4670ae16a3285d3de7c1ab407418b09e7, 0x135248a8950b0b119c2b85a8ca171993371d63a229a160013f4dc8588ce15cc78ce10e17c9e9f718e2842d4650ba2ca2987c8bd1848841b3f67fca29b339671cd39d939a75ac89e63fa7a5001ea4fc8e27d9ef3e0d5d07, 0xa004fc8e27d9ef3e0d5d0ea1e65c3d5085fed9c3b4f05684fc004d99a73ce8550fa1e0017fb440ed43c0042c4670ae16cec2db43669a324073b89c385a1c001409382700013b18fa1a002162338570b51942e45e8c23650c, 0x3a00aa3946b1e891dfdc087c465a76aba051031ffa38a200013a2890500a0004d8448f89f100091f3507a0f40009cc1502a0009fa6e42c4670ae16a3285c8a6818438a080e7ecff94536672ce39a73b2734eb5913ce7a16d, 0x871421649d94536672ce39a743a731ac9e743e851215feb284483a6c1448004d2924224448004fd2726ccec9e93ae162338570b51942e3586ae7c1ac0011ce39262a220026e50ba0727a162338570b51942e4068c28613f, 0x6ecfc46a9253545c1b80091f3546ad17000a0cc0981001450cb42c4670ae16a32406fee045010e9454142ba06e1419fa9f11b458002710a0140002725100dc1b800818ffd1c5150009e4425140000f53e5130009fa25503, 0x8588ce16c2b406f89df98111a0d54929aa2f4640002e92a9ee8c0004fd27a8843ea223d2162338570b51942e4531291646ca1740c21c2f8a080ccb51293928e4dca49c744e6d09c19e7ae35d163020dc140357e3458002ba, 0x6560026e49e8588ce15c2d4650ba8843e4531291646ca0610e28203a2d46a514d99cb44a71cd39d93983d5083593ccb6aff6ce1da780ec569458004dc4fc10e162338570b51942e93928e8c4a49c67526d09ca327ae8d000, 0x93d18e2842d4650b901d0ba2112a1f22c453446360f4a2d3b67750e9b227a4e51894938cea4da19ef88f5c8777e7c89688d06acad4d51a3273c55cb5c06d4400027106c0d8004919a864cc980091f35076d1a0012541732b, 0x94539671ce621ab228d800518434868004e3250238470010b119c2d85680ccb508a12fa8b4184434e128b0009288690d0004ec610c20004ec5a0b40009b0891f53ea0013713f2109cf3ecbe506a070b119c2b98f19c21c2f, 0x20e002162338570b51920308e869c21713126116c381051435c2989000a0cc4989000a0cb89710010b119c2d8568ca172302da5a2763819b25b251d1c001350ed1da001372162338570b51942e45210d01bea7c411cea518, 0xa0d429562ac001123bb7760026ac9129d47c0048f9aa37a8f0008588ce16c2b4650b91851e9d8e066c98d9466340028331a6340027e8588ce15c2d46480e86cf470b368141075b0ae28ed1e00135648949a3a00145907, 0x1354bc1780010b119c087f70b615a3285c84114c3e4611acc498d0a41a290447471030142d15a45c4c48004e89c4355200009c4340680009cc290520010b119c2d8568ca172308d71c90198da3d47dddaba2ac0a1c298d, 0x42139e7d97ca0d40e1623385731e3384385f27a31c5085a8ca1722987c8bd1848827f1ca35a479f91728b51b3b53b68e1892f05706851e2c147d9f8d00009d8b0160000c35c08d030528c680004f2340680009ab248ae15c, 0x3105a0b04a36cf364e94ec66d3d04abdd12a0026949212a25400283310620004dc4fd0b119c2d857129165030870be4f45019e1c671c9c9b3396764e69e8b287d921358cda87096a1ef768496031a0013ca8812c2580027e, 0x949368f5a3285c80e9108d17eefdf89da050cb55c193a44002690bf17e0017c2fe23b48800517a34c2a908008588ce16c2b407405c888e3020d585a9a9db45d495160009e54408e11c0026e27e8588ce16c2b40665a84509, 0x3d74583a521a442107830b77e2344a8009ae0ba4aa8950335247a7b4d63cc780f28d03c00028b0e4a1541cd7518a341ea791569ac8ba7c1089b4749184e07353e8dca46210004d591e9d86c0d98c948c0027e8588ce16c2b, 0x3e43c8ceb4121c0014690e1e40013b16b1a000269492120240004dc4fc84273cfb2f941a81c2c4670ae63c670870be4f4638a10b51942e4063428644a87c8b23618d90f1ac4ad1293928e8c49b94938cc41d4a273684e514, 0x98001460a91520024a10c21800247cd51ca394004d5924590a90009ab244a9117000a0c748e90013713f42c4670ae16a3285c8a51646c9c010d01ced9dd43a6cc9ca31292719d49b433db3cdb3d721cb40d077e4b5b5b81, 0x91e5386f33d1bc001468a41480026e27e8588ce15c2d4650b914c6c9c010e5109c19f27251d1890f1ae4dca41d2750c451350536a8a4f79b67ad3ed193b4e048b9521cad0486399152130b20cf00135d561640009cd4604c, 0x12091e7e51b8b865a769daa38624ae39767e28c8610d9c82540028c14628c0050385f27a2842c4670ae16a3285c8a688ce00fa2422522c8d843867ce393936672d1214934e731960f542279aff6d61d8448de19e00248cd5, 0x99f158a70008570b51946381b0392a4328c88a929c3327e0024a28b41c4380049e93f0fc4a8cf0012828809512a001084e79f65f2835038588ce15cc78ce10e17c9e8c714216a3285c25467c3e45e8c28648827f1ca3587d, 0x9a727050ce32f8270b20009aeaa0be0005162845080051642c858004e6a302316b0013721623385731e498cf9950b51942e21d0fd1843e45253a1993f40743a6cc9ca3138cea4ea7c4590004cc29d338a7000998538a7000, 0x448ed13680051881d038008588ce15c2d2db435192038b917cc4a673146350300009ee1cc68004ec628c5000928818c480051a428850008588ce15cc792633e6510e0870b51942e8670fd1843e45253a4b9649de5ac85ce5, 0x1250823990010b119c2b98f24c67cca85a8ca171644550ca4bccc87c8c08713f9dc80e8190a9d7270d65009b2282762069f881d23c4b46d07136aa8558d058638700134a488816820026ac912a2ab0004919a867154000, 0x9fa6e42c4670ae63c9319f32a1949729d33216a3285d0f91810e27e10d01c9c9474627fc9b94938c749d48ab44d414da13945123cf73d71a53ebbf7322341aacb0a8a7c57aa76640a82a00092a0b9993320001c965acb, 0x9ca086780ec0463167340156819c3b27b0001c9548670009d13906704600138a734f2a341707251725144492507356484954eca314283d0849e8ea0234f62605628a4d89b88b0219312653ac9a20a3b0e69b3568a1cc9021, 0x13a9ec004c9997332339640010b119c2b85a8ca1749319e4389fcee2c88951543287c8bd1848825ae1c2a4d9a1c9ec2a0009b90b119c2b98f24c67cca92f3308704385a8ca172039a73b25250d2da81a4e1ac6cee167e4a2, 0x45e4bce9487896aa4a0b5c11a2fdec33112146980b310012813f43b9a73cd96067a3464c19b01670240f535c6b80024ab01602001392880660cc002812825040046e8b6915548008588ce16c2b8c90be87225866a280028d, 0x7680014198070e0013c8c618c0013f4dc9410b119c2b85a8ca174c799332cb24975153366f2299a729275cec9e93ce7acf69ef3e0d149c9cb276801ac2db43627a039dd439b3b85866740764e29f489680c3b8e28b226246, 0x81b03a742539f50cd12c3b4591312322f25f12d54941920cb033b5c3260cc763a46ce575450004ec574ae8004fd372162338570b51942e4532725149d35925d018c611c9e1c8ca570e7a9b3b653a0ed1bec900013564915f, 0x9d1390600c0001419762ec001409356b80013c8c418800146906662002504dc4fd0b119c2b98e150b249799233c4ac4f9970b51942e40734e764f39494367a16d9eb3ae4e1ac9ed3953dcf79f0689454cd9bc8a598810, 0x380001ffc5b0c01aa4c0004e29d1408720d44f96486a00128a49a108cf11222ce818898a7e8c955d240004d755cab80027e8588ce15cc72c93a26dcc985a8c9ae4f27ff0cd12c3b4591312344b2ec1816d2da0001c96d2da, 0x13e0026e42c4670ae638542c925e648cf12b0b51942e406a2a6cc9c9474624dca49c63a5989d4a26a0a6d084a28f88d14f79d03113eada85e89619c3f88b2411822993070125c6ea40ab97907e5140026baf25e4001429c0, 0x4670ae16a3285d31c2a4c912a33cb24975153bcb5d139cb27251ca49c63a598a8213f4527ba7d2110bd12c3387f115182295b5261fdc900a80026e49c948a0a8c1a29c670125c6ea40ab97907e5b40024a1082100014609f, 0x27c9b67a9c335f3d977cf7386000392ef5de001429af35e001429c33860014093e27c0026bacc5980025149c94726e520e966344d4106aa293dd3ec99000a35042080008ce043fb46f2fe1f4be45326000449992a280042c, 0x9c675289ccf7c45ac4fada5b40024e49ba2738e740c45b533c003fb89091a670008588ce15cc719f24e1689585e8961fa2c5148ca174454528c24ba03818ffe2da55a411764c2089d091a24060a2b26671ceb9386b166500, 0x939366764f49cb0b119c2d8570bd12c3f4588ca1723090c8a59588d17ecc0e90fa05af1d681e71eaf55680009aeb41680004e60b41680091f3507d0fa001254173306600026e42c4670ae16a3285c8a5184974072728c49b, 0x9a73b019cf32db3d67b4f738a0b4168009b8bbe8e9936562fd981d205adb94e17805a0021623385731c67c9385a25617a2587e8b14544589e1525127b9c6b416800093936669cf35a1468c9aff11a1e99e2d00009fa6e4a0, 0x99324e1922a87f0ce701780a880e514e59c7399634e82d6fee043e2a2a08525c4e5a000138c940845e0004978c8152162338570b51942e98e25467c2f92689627c3387f11516230452a2a431c34971ba904ce5b53653dad0, 0x502518a30004e89c438070000e6421292a06235df9040009c545c940e44582120e208b1c210009b90b119c2b85a8ca1720398f25c16cc92f124d6849ca3138cea09c9d4f88b589f2f80b40010e8588ce15c2d4650ba4bcc7, 0x40c0026e27e8588ce15c2d98e0b633c9319e4391942e99453914c3e4610fd12a2f86410e3185440727251d189ff26e524e31d27522ad135053684e247a293dcf5c4b8d29f5cc904046ffe8ac1747a8fe4207028cb2c82000, 0x3590b119c2d8568ca174c705b19e498cf99453914c3e4610c88720340c91c11c4b818ffe8aa3583917103a0e4daaa16d0009b0891f1a0e0004126ccec8588ce15cc705b19e49c2d4650b867cca29c8a6192039f8f8903503, 0x5de0013b14a294001388300600013ca88114228004dc9e03b15e2da0010b119c2b98e0b6339049cb39a6ccd394538e16c9319e4391942e99453914c3e4610fd128435b4085ffc470465062aac89fa0840010494538e75d00, 0x85d31c16c638cf24c218cf21d328a72298650f91843f44b1c48249d94536672ce39a73b2731ac9e73d0b6cf59ed3de7c0215b481862a4752512c452ef238c09af0900420024ab026040013f4dc5780c1a93382b8650a536e, 0x5a00024a82e65cb1c0028510e21c0027650239c738004ec34c698000e4b1d0300050a720e40007f712d23104000086162338570b51942e98f24c6790e9953324bad0865271154a486736a7902d0009f82a42c4670ae16a32, 0x9c82d05a000891deb1a00135d7b2f60013713f19d370bc99e34b054120aed1e6dadad092ef000a31092120009cd460480900008b95267c5480042c4670ae16a3285c8be452298e2c3c578b4600c687a1172a4b1d9f193, 0x24034c67b310a8818b24974650ba65ccd9bc8a51644c45eaa4e44711cf460d11d43d734c43c4f4065d8300337fe916452d00ec54977b3e3e60e9dfaf642427e7e84863491a044980b42e55803a00135d582b00009e45c8b9, 0x45eaa4e44713d736e69d1366338e2785440c0cc1d3522ba7cdbb9936706a5d2892768480468c481a0e8004dc55cc2c151200013713f42c4670ae6382d9930b44a82194936a7943344b0ee71c9ba2745272ca31d2a0a7ba7d, 0xa102480042c4670ae6382d992254b202185a8ca524da9e50cd12c3b4591308203a9c53a28ac080740013f4a08588ce15cc705b32467c9b9cb28cb209585a086524da9e50cd12c3b4591308217650525d1942e9973366f229, 0x24132467a7b9cb2751942e9973366f22992e256278544a73ea19a258771c51644c45eaa4a0acc0541495a9215a0f61b29f35de001da090a42c0568000922a166a289044480004978588ce15c2d46480e714e8a091a280b85, 0x9b33b28696d1253d269cf39eb3da7bcf824033d3dc9d12b13c2a20344a50638acc9fa0aa20ad00c0f60ae88d70a19d0b83a0013713f0218588ce15cc705a5901d1ac9393ae804d99d94361696d1253d269cf39eb3da7bcf8, 0x9d9434b689270a576844ee7e2ebc1851d326ad5b30ec0740010bc6605a0021623385731c1082d9922557783a86685e330210013713f42c4670ae6382d2c925e16a3285c08664ccb99b37914aef8b6ffe3403a35927275d00, 0x36ce15c02de9fa0aa90472882df8c1d158fab78004d530660c001d755c5a03f4715734796f0000e4b78eb80051275cdb0004e8a24130260009c41a034000a14db0540009fa6e42c4670ae16a3281c80e75c9c3594026cce5, 0x5d6bac00288506598b30004e6094128004fd3725042c4670ae16a327ff03016c3347703810c2e40731e65c4f2c93364bcde45316c1d49b94938e89ce550536a8a4a3a313dc2a4db3d63a4ea3f14faf7c1a15d11a39e8d026, 0xf4ae07810a77ec680027e93926e89d18947296524d69b6a08d1a843453c0ea1925c6bd8004d75c6b8c0028c14c298004dc4fd27c1a51834528cb342c4670ae16a3285d3ecbe4325d622d14ce08d9128dc1f374ebbc004d7, 0x646d9c3a0d368c7580027e94528e52c9c9372926b4db50468d4202532746a89d14466a495c089138659debe30e86d991bef0000f827bef7c6001123b077a001971d674a7580047b8fc99dd28009a8755970004a918e4e08e, 0x9e45e0bc0009fa634a232728e52c9c9372926b4db50468d425183b20957b51a466fecf5a03634758eb0004fd28a51ca593926e524d69b6a08d1a843ad31919bfb4a918cc0993a347ad01a32a2745074cf74fafbc7810a, 0x8a0ec47603a68f17c8883a000a30889110009fa6e2de8588ce15c2d464ffe0602d8668ee0702185c80e4dca49c744e72a829a736a8c0543d6751f8bdf068234ec82536d27e283e15df25e2cc5f45229a1f1d641a2f27f1d6, 0x8a4eb43e4867580028c51a89119a043568a61f1b441eec0eb0005024b0960004fd372162338570b5193ff8180b619a3b81c08501ade3ad3ae4e1ac9b339669cec9e74367a16d9eae167b5089dd3ddd7cf83286d0d7bdf, 0x41eb782fa439f710c62a0d9faabd645071ea83c002734e417c2f800518a3512204356ec16f0004fd3724dc9c9b33b27a4d39e73d67b4f79f10b119c2b85a5b4d64eb04280cda4509f61da8e8c56ccc26780eca113b95aa0f, 0x9ef3e107c979dec69d82de8013c076076a3aad43d14c61283c00276298530004d8448f81d80000be90d6331a0009fa504dc9372726ccec9e934e79cf59ed3de7c4eba00086162338570b51942e8b317d149d69f88bd18488, 0x1370168218588ce15c2d4650b901a0f9cb2728c4e33a8ec02fa431794564fc089d31667da2987d3f906a0f0009fa6e03aa090b119c2b85a8c9ffc0c05b0cd1dc0e0430b901c9b9d7270d65009b334e764f32593d27acf6, 0x85b0ad018897c0e419a8300f4b89f08009b89f812d048588ce15c2d4650b901d139cb27251d1894938c749d43b2a0a6d5148a13dcf5a7d210ae03d292178fbdf00ba74a2e8004d2170f80002895023bc7780050aa24ca995, 0x2db1420441c9eb3d9f0bef524cd6774ef8fca6a2f9704da12a678ba000b49b84f099e00139a8c094128004d52e05c000341394e963347e0011ea3e2688cc001429ca3940024dc9c0f43155c4fb9defbc004a04fc08616233, 0x7de000392cd59a0021623385b0ad01ca29cb38e77ceb358ae2803bd0f483d493e10009e45ea0f0012826e03aa090b119c2b85a8c9ffc0c05b0cd1dc0e04280d079951de094db0ba9373ae4e1aca01365decd39d890e8acf3, 0x2bad4e67800502494928009b89fa162338570b51942e45341219821406654778267c327251d18937292718e93a944d414d39b54504fcf73d69f4842b852542045bef72034c3a3067de0013f4da9b6af0292cd3ae4fa8f471, 0xf54218483a0010b119c2b85b3667616d9cb3bd01be15b5475b32da0013713f5048588ce15c2d464ffe0642e40727251d18937292718e93a944d414d39b54504fbb09ee7ae8a8602ec9f5df41c6cc420459ed1a8a494d125, 0x2bb3b9ecb9102079d680ba0009fa6e0218588ce15c2d4650b901cc77ff03816c330754105d4cb89e59266c979bd37d14c5b7df33e514d99cb38e69cec9df3acd64f32593d2804f59ed3de7c2da0c0ec16f4f01d81da8eab5, 0x760d9819977a2f4759e3442ba4716634b9fa0aa3937da3efbc004dc9e03b15aada0013725027e07536669cf39eb3da7d42c4670ae16cec2db3d2514e3359396639649973366f44f4a608501cef7beebce8076a3af95c110d, 0x55c0a85d0004fd3721623385731cb24979bf32e66cde89e0e929c339c408616a0394536672ce39a73b2759ac9e73d0b6cf59ed3de7d4f82402e96d3ef6cd45e8eab81740013f4dc8588ce15c2d2da6b11942e45208501ada, 0xfcee63909072a22c19a9299e001123b97720026e02a59a3d87a5027de00140a891ec3d80027e9b90b119c2b85a8ca174c72c932e66cde45325c1d25386738810a031752728c4a49c675269cda7be7ac4fbbe116c8057b2a, 0x45325e6fa5386738810a0313f33d574fd0a412239319116e403a1a551eee5ca8d32ec0d9da3068765e508b8b6320024a2114220013b1792f20028d42c4670ae16a32406a497f026a3cf8e7883363310690319001450518c9, 0xa293de6d9eb4fad71f7b197c4efc6215d99ed9dbf2ae1a85a27e852579104130337c6c64004dc4fc0ea4e49ba2738e8a4a31d3291414f74fad7073c2c4670b615cda3d734c43a3285d460ea44f17464e8d4c72c932e66cde, 0x9f0ebc904ef570d1013033238e0d9e2cc6965dcaecfd054df63951f17400027b837060026e27e94113c5d193a350b119c2b85a8ca174c72c932e66cde45325c1d25386738810a0393928e8c49b94938c749d4a26a0a69cda, 0x452a0a524eb9394026ccec9e93e0eb23041b0c9219b45bcc640027e9b80e929c339c4086162338570b51942e40731e65c4f2c93364bcde9be8a45d51a326c66514d99cb38e69cec9d66b279d0d9e85b6803bd9eb3da7bcfa, 0xa12150ae97b77ece5c0a1334a675dc319000a3509a130009d86f8df0010b119c2b85a8ca172296333de7b4f59e734e6cd1899f27e1f43241a834004dc8588ce15c2d4650b8ea203486765d84cf0009fa162338570b51942e, 0x4866d16f3190014143ec717020026e27e9400841d2531748367ec2c4670ae16a3285c8a619ce240727251d18937292718e93a933e89a829b545064c9f87d0ca21cf79b67ad17c974fb22231b5c7deb348d13e21837e23b7e, 0x1350f0bef0009fa1623385b0ad01a4399f462514d99c73b2759ac9e9401de9b53693e0da8004fc2e81d2539c4086162338570b51942e4528367eb1994536671cd39d93acd64f39e94027acf69ef3ea7c2f3702abe85432, 0x9e93e0bcade75ec6a779790013713f2829493ae4e4d99d93d27c1208588ce15c2d2db3964ed003590fa4b82140664e8eb665b474a77d01704918aecee2f31ade10116f6620d71ed6f0eb1f7cd62f200145a8d78cf6910cd6, 0x3a944e8a1887f6ef5d82461886a412aef6f0efd0903a000891dd3780013728c49c93744c904e30be2f17597c0f66200027e8588ce15c2d46408529c3336b3864bce285c80d414f39484b27aceb9386b27b5009b33967d4ec, 0x241368f5a032f2695c82ee00135d771790013721623385b0ad018250beec05d0004fd37010c2c4670ae16a3285c80c1d4e24a70cc5d3198b31ce8649736b27e2844a9c31b0bccf70a93da7acf39a736a6c9eb9394624dce3, 0x7c4bbc004f79ed3d679cd39b3272719930f2f7d9589f0f20026e4339a73664e49ba270b119c2b85a8ca175183a938e6d1b586d25e2ca2941b3f45d4fe116bb83b9b50009fa6e42c4670ae16a3285c8a669cd9a312724dd13, 0x46480dc1b8c2d0ee80004f718e30003df65627dbd8009b92813f42c4670ae16a3285d34e6cd183a9368f5cdb04280df13bf9d13e5b39686fc75e8584706ce25cacf16320026e42c4670ae16a3285d460ea49c9c680c6209f, 0x3a938e6d1eb9b608501be37200983a29210875d831689c20013f51a9e734e6cc9c93744e71c2c4670b615cda3d68c9018508d73c5f1b9004c1d14fc6b0013ce69cd993938c73bba04ca69490848d6002900478588ce15c2d, 0x420ea799b52c90be27b192d734e6caef93926e89ce3a290b51942ea3075251cda9b639d01b7ba351ae70cf19ce09819b8377a350b40743aebe04246b000a494d0849ce0013f4dc9a73664e49ba270b119c2b85a8ca17518, 0x9eb3ce69cd993926e89c2c4670ae16a3285d460ea4e39b47ae6d83a85e08501cc78666d62796492f1903caef6325ae3588b77cf8dc851a04c1d270b062d075dbf04706d42dca879000212842b89c20013f4dc8588ce15cc7, 0x1173c6738891160013f4dc9e734e6cc9c93744e162338570b51942ea3075271cda3d608501b900e8c18b408b53ac655c93e219409ca8901160003e9a58e6c640027e04211e90036a04e568587d61622c004dc9409fa7bcf6, 0x8570b51942e9ef3da7acf39a73668c1d49b47ac1d42f04280e63b7e8c719e67c36a06f89df83511c22dbf0009b90b119c2b85a8ca174f39a73668c1d40750bd01c975df19045ce82d6f89bf00032746a79cd39b327271ce1, 0x9470b119c2d857368f5cdb1ce0ea178214650b901cc7a3464dbf02504c591ffbe392ebbce04f11120cddd3837f6ef46a1689d01d17c08462ec657922987a91a671a9458341bc2e1098130000725c2b840027e9b81e616233, 0x89e90c3a0000433de7b4f59e734e6cd1809914227ccf0980013f4dc0f30b119c2b85a8ca174f79ed3d679cd39b3460ea4da3d60e810a03098ef9ef889142cac260004fd3703ccf79ed3d679cd39b34624e49ba2648271d14, 0x3a03d5b32c8a2ec640028c4e6a2d468464331650c80092f18cd649c0f5429708000e80861623385b0ad01bfb77a314c98766565a00027e5052924e4d99d93d27c4eba006b21623385b0ad019b4486ef43c8008588ce28400, 0xa10dfa81bdf6d23b28bab46320026e0748588ce15c2d9393667616d9cb2751942e40716514a0d7a93f4e80f56ccb228bb7e0009fa6e42c4670ae16a03358e40180749393667616d9cb2751942e5c4ebd0cd03452835ea4fd, 0x9d85b672c9d85e8ca172037200c0f3ab41d8dfa81c59452471af35e000ebdb3d086fc0013f4dc098a0a5203a0421e61b2e19386b275d002d017e4bc630e9366764f49f048272c2f8588ce16c2b406cac3b0897200c0f3b19, 0x3580ea178214650b90187993f0da4bc632d017d70b19a34d7a788895ff3b9c129aa0686514a0d3ad3f517ac89103d599d072d00013f4dc0e8c64c9d1a074131414a49386b275d000421e61b1680bf25e31c2c4670ae16cd9, 0x1d2162338570b65249c9b33b0b6cf39eb3d8aa4e53588c901b83258bfc3d2da6cc64c132b83ac0028042c4670b615a0341e1e1de8780009fa6e4a00e8131414a4939366764f49f10b119c2b85a5b672ceba013ce7acf6, 0x8c81d26ccec9e93e09042d2db39679cf59ed0bd1942e40675a77cee6cee0a784f12ef45e8eb9075e79c3d297432ccc585056fae559e8de21b1cd0c8009b90b2859d067b1cc7a2190001d2799d69e345e8eaff0f42359e1d6, 0x2a000dd12d3e46dc0c0180004c0fab430300000b01894f2a40b00003a078969f236e4c0fa9ba686c64004913746e8004923ea7d40048f2604c0004dc4fd28219821098a0a524eb9386b01d42c4670ae639682c925e1b078, 0x9493ae4e1ac0750b119c2b98e5a0b249786c1e2320749b33b27a4f82410b4b6d009e70bd01c334333a0b5bfb8114051bd080f5175c132b9e25de8bd1d2e2e417fb846fe79d0d32e7ea0540a8006332ac0b01802a05e53ca9]
private def sub_c_0_1 : List Nat := [0x125e1b4648588ce15c2d9b33b0b6ce504280dde8169de5ac0baff7c21e846833678058000740430b119c2d85680e8bd1a656d983d2da02e0003a42c4670ae16cec2da80e873afa101e9c12ffa2e058004dc4fc08426282, 0x75e8c9c115c7227ae6d4f39eb3d8aa01670606000285366058000218588ce16c2b40731c1d04c5053ce524eb9386b2804d99cb3b0b68742d05924bc6486c1e00a81632747595b660f405e875015b53a00a8009de5ad6d017, 0x1dd45de100f3e47d4dd3967ac454e934324e4a642115000a0494929000a2c8a9150009d8ba04c0009d8ad83a00137010c2c4670ae16a3285c80dd78182954767b4019ea65679bdf9a67526cd180300013f42c4670b615a03, 0x406454d649b94944e6d1923d6d9ddf95c22a0013f4dc8588ce15cc702b32410c2d4650b901818a10e09b383a3a93c28c49d94536672ce39a73b0764eb9e7434265009eae1619c3f9ec92ce02302952283cbbd36f1382fab4, 0x4a4ac42b2b00013b1582b00026ac922ae4a4000150430b119c2b85a8c9019158c703a4bc644a70cd211279b53ce524f59393da6c9549d8e0c261150009f92142c4670ae16a324067acf8be324e0026e27e8588ce16c2b, 0x5e05a00028b42856c0027e9b90b119c2b98e05664cca0430b51942e406454ac16d9d93664e4a3a3126e524e32cc75267d139b42e9efbe277e4809399406a4fe19c3f3e88b11848687c8a4a74979d2bacc41b78a2e9c44915, 0x2ce0c458009b84561623385731c0acc999408616a3285c80d414d39b53de6c9279ed2728c43387f3d64dce33a933e818a14588c0add13a282e89fc3290c4811494e2d65f03b8bc5d7145d81b71165a1bc46a0e21c4004d7, 0x4670ae638159921c679cf59ed3dc3c915a070ca7042d459218adcca4650b91494e2d685e3210b9493ae4e4d99d93d27c1202db3964e9ac4062e9630ee6cc0e8a53be7a20c0f92e272c6dcb88002a90b119c2b85a8c90194a, 0x4fc4550bd038c80861623385731c0acc90e33ce7acf69ee1e6194e085a8b24310b949272729ac9948ca1722929c5acb8ada36f4227815b9d7366764f49f0480b6c9da00b782fb1a5a23b81d3d172c7c8ad8009b89f810c2c, 0xe33ce524f59393da6c9549d85b46bc33484131c18150009f838ca49d70b119c2b85a8ca170219e73d67b4f7939366764f49f14000a96d116b7a63cc90f25508acca40740c85c32452538b595b6350fc6ba4270635c004dc, 0x3d47c81dbd28d23ba7eab4590478ad8004e4a201d83b0001c97895b0009fa1623385b0ad018d70cf420452d17200c08a8000e4bb06b8004e89c42f05e00133c3cd189ef3667b4d39ea51c388000430b119c2b85a8c901815, 0x9104fe194a4939394d64eb44a80dc80302b6674dcba43e40d62acfd2e2f5c771740012915a11e5905c40027e9413721623385608616a039b5290d63900608ca170154553ce7acf69ee1e61f23045f2209fc9c9ca894adba8, 0x9490c97093f9393966ccf39eb3d8d622504280d4b2b42e22d47602a9fa120bbb7e6651542238148eee0d999d0880026c2247d86cc0007255a5dc0027e9413721623385b0ad1942e02a8a810cda9e73d67b4f70f30f91822f, 0x4853ce524f59d7270d64f6a0136672cf71161e67c2de87d0c89fa2f46125d70c889985388a974114cb0770449e0149bf2c84263d4708b5664e2dc09177701100028b21e2d4004dc8588ce16c2b4650b80aa2a87c8c117c88, 0x794dc040044001356491621000026e4d9a312724dd13240086162338570b51942e3a82ea71d14948a0a6781545480cbc88034eaa9de8bc0f20013f4a09b90b119c2b98f3266542d4650b80aa2a44a08501d0d9e8e0e6d05e, 0x1ac3580027e9b90b119c2b98f3266542d4650b80aa2a44a085018449d93664e4a3a3126e524e31d275267d1350536a8a0ba6cd0fa194f73d649cca23092e9f66614e1cee0c3ccfd0a515523981896b441a823819454db41c, 0x50529275c9c359365c84ec3d6130ba15b1ae6e4878004fd0b119c2b98f3266542d4650b80aa2a86525ca74cc8c60e9128214073de7b4f59e635a69cda5dd364f5cfd93928d7b3908aa1d4c0b066ce1e84690a67843c00276, 0x8033d4cacf39a736a6c9eba30ef8ea0440013702242c4670ae63cc985a8ca170154540861f43246043c2f8ba7f675123d18897364264ec21e0013f42c4670ae63cc99950b51942e02a8aa1949729d3321f0440740850190f, 0x33b47e8f12a69c454002812544a80004f71a45c0027192812c258000e4b708a8009b89fa504ec9b32724dd139c728e190773293f9df455074605bb90f0009fa6e0218588ce15cc79921c616a3285c80c2203a21e52a8ecf6, 0x406110ac16d9d93664e4a3a3126e524e31d25b06a1d4a26a0a6d5141753dc93a7d21e1e4154fd09014a2aa478971a45e115074359c828e0ea110004ec9b32724dd139c7452518e9948a0a7ba7d1ce45425870366e2c8b8fa, 0x8940e6549729d33231c3e460895019582db3b26c879939460154fd0a5292719d48ab3685d3bf48e49c46835896cc85e0b153e1e4004dc4fd0b119c2b98f3266542d4650b80aa2a0421c61949729d3321f23045f22112c71, 0x9cb38c764eb358b86803bd030cc82fd08120ad1c10ee074f500c0000f30b119c2b85a8ca1701545408663cc90e30c82250392f18d01b7e7c4d9cd618193728e7290f0009fa6e42c4670ae16a3285c0551502198f32438c32, 0x1173d80c0009b8062162338570b51942e02a8a810cc79921c619044a0680e4e51893675289bdf328110004dc4fd0b119c2b85a8ca1701545408663cc90e30c82250399525ca74cc8c689638a030f243cea4f03a14624eca2, 0xa3b0b119c2b98e0840ac9e0e25924bc2d44b1091942e4551c501d1893b3667616d6cc74163bd81201100027e0301d0c9876a3b0b119c2b85a05512c2f2bac244688e81a110000218588ce16c2b0301126ccd39d93ccb6cf5, 0xf222e7acf89ed3dc770009b8688458004fd3d03c8009b90b119c2b98e0840a81893c1c4b249785a8962142f0e88ca1722a4074743b193088751efb66a085b6764d9938bbe71b2015eab96382a0880026e0440301d0c9876, 0x85a0551281885e80c10bdfa08ec263c9e0e25924bc424650b9151582daefa7608a9b327177ce3640ab85793f001370ea1170010b119c2b85a8c901ce2a080d1f89150009f81a0340009f8f590f00128a6cce39a73b275cf3, 0x944e59e24e333a56e75c8a33c5280028551267cad8004fc7a8a50009b89f810c2c4670b615a037601100aa2503127838c420e88ca1722a8e342c150f427ed9a78d172ecef99eca33d624107cda60251c9f8004fd0b119c2b, 0x7c64fc0042c4670ae16a3285c45e6382102a0624f0712c889501bb027e529b31582daefa7608a9b2b1d778b16402c40027e2b05600042c4670ae1681544a06217c3b4060851942e22ef7d08bb093c1d0224f12ecefa5194a, 0xe2591778741634689fce7114e424dd13a2928c74a829ee9f51942e22f10915471876efca515b6ce350ae92e67c588d492e0000f5af962000af0292c55b1478ae8004fc7ccad8004fc574a50008588ce15c2d46480c30033, 0x948a0a7ba7d8588ce15c2d02a8940c42f25c422698214061126d10f22b31e4f0712c8bbc3a0b1a344fe7388a7201d51942e22f1091547160c5746a12e0000861623385b0ad018449392926d10f02a8940c42f22b38e63c9e, 0x938bbe524e39b443c8a8118833f464aae022002162338570b40aa250310be4e4a49b443c8acd350538e6382193c1c4b22ef0e82c68d23285c45c2220327f39c453900ea4ba7081165cf81918110012724dd139c7452518e9, 0x8802c4000900facf5ca8b51620013f0300600021623385731c108150312783896492f0b512c424650b9150ee93928d778119c65d9fdc419d13f464aae0220021623385731c108150312783896492f0b512c4285e8ca1722a, 0xc00540c49e0f134e79a250e31098091e1c2ad14d8521c200010811a3128a71ceb02a0624f1ac0f10b119c2d85680e8004477b36669cf398e1c4b24974650b9152258e30ee178749e345dc8030162c048f14156916c30245, 0x294588004dc9e0574000b10420468c4a29c73ac0a81893c6b03c42c4670ae16cd99d85b5128718841d1018e1a34d996392e1c20026e1d025c0021623385b0ad01811a3128a71ceba00110109ac77a8ca6cceca1a5b458b83, 0x220026e02a0540000c0740430b119c2b85a0468c4d99d85b458a034650b80aa2a44b0be4f07188531cb249794538cd64eba014344904477ae0c304711c2240b1366a341e0a5367534f844740d2e20028c49d2ba4b968bd8, 0x4670ae16a3232c05607018000a154499802a002162338570b51942e40731c1081503011112a2a0e927a17c710e2592214970234624eca29b338e764eb359434b6d0077a24858b830c03844807d2c4d9a8d1717b00a87a2b9, 0x406896904738e5445660b193729289cda34a43dde93f162001429c61620026e02504a002162338570b51951a1df004490008588ce15c2d46464ccac0108800008c2c4670ae16a329da08607021000a05448f304200008c2c, 0x9e729180ceb9386b03c0e10000861623385b0ad414da39043d6693f0d9104708004e89c83606c0010b119c2b98e11049021030ae012cc985a8ca170b18e3109148b100140a1623385731c220920420615c0252c925da5c2d, 0x4280e75c9c358b32803bda4011c1b0331d43cc0003e09efdc750004fc0d81b0002a8558738ea4fa39c002835023a8750000421100c092696046162338570b5193ff0502c43ecc75700966496492f37e17c3b4a6916200e1, 0x21f2709fbe39c6fec448c45fc588000e78588ce15c2d1c2896638441240840c011464ffc142b804b324b24979bf32da5c2e40733529cde4523ce4dca49c744e72acda2869651bba77a5d8ab0000230b119c2b85a8c9ff828, 0x3e03cc0028d518880708009b809c138004e609c13800019298060000421100c092696046162338570b51942e98effc142b804b324b24971621f4709562c53ce5234c1e671514c4616200010c2c4670ae16a3240734e6d4d9, 0x4670ae16a3285c80e6380c8010043a07d0bd326652b80e209c144cc29d0328aa2946a6da0441741d0fa1945c06a8f51fa4f45e8c070b3c9071dc450f32acbf8b12e121f2926d0f30000f827bf42c40024a28b44455800288, 0x46a53a2e4664533f0ba43e86491c1aa3090f12d9e08a3dabf9a00bf284c00a100091e508a1000922704ba0000310b119c2d85680e8211575e43cd64da9485c40042c4670ae16a327f70228a96200024810844030d2c08c2c, 0x421100c34b0fa0995c0110505881ab3c112bf949c2c4670ae638272c81c4a149e85f0d823d2006cb84bbca4a066d4ca00007c13dfc17700024810844030d2c3ec2c4670ae16a320220995c02881931c139648c70ba65242, 0x945396718ec358ad0588009b83b0760001e624810844030d2c08c2c4670ae16a3285c0995c02705118e061b62c40d59e17132804a810143da654cf3cd21f36a79cf59ec71638c564523cc004923de678004d43ba65400092, 0x8e31091499400140810c2c4670b615a25a411ce39511598a52718c9284000588118588ce15c2d4650ba63827050591ffc9319e43a654cc29c50914c3e8e28c112c3f1e6000490448588ce15c2d4650b8588261e645caed18, 0x8570b5194c71623cd5c1780860984a8cf2c8ffc02c97066cf0ca07d3528961fc3349694e20464a402354a0b10010be1da4533f100e42829e729180c9c4f66a40043387e910cf8008588ce15cc72c925e16a3285c04046942, 0x114c28450004fc0e87300003008408c2c4670ae16a3285d31c2209269742c5880c01c02e004010e81f68f9da04d326652b848609c1414e2c48a41ac3e864cf0452fe17eb8462b0061b28c730b100008422018124d2e16233, 0x3f26e4004a01de3bc004e61def0dea3d536c3bc0028d516878db0008588ce0042b85a8ca008600e806010a035c4b681836677c398798008588ce0042b85a8ca008600e803058818042045a5ab8a161f68f8282c40d59e0e6, 0x8c001462739289c4230458ac1140042c4670ae16a32803030929620e84aa7acf69eea0a5249c9b33b0b687998f32672ce61dd274d64004869083000d01806010a03a165d1a38ec6cc399df0ef0606e57134006a49400492, 0x9632ca5a4b680131e64a4385a8ca008b10300840888a2553d67b4f75052924e1ac9b3396764e62da3cc1440c2c44951a835970cfc2309008c0021623385b0ad018189eb3da7ba829486b1d78214650b8b88456048a570c32, 0x34acb5cb89024a002690c118200279cd39b24aa1623385731e64a434853283001185a8ca1702705053a06162a2a8a51ac1787d0ca7f4b847a8fd17a3048f1a64207028cb2c450000e90b119c2b01e0380600d9512aa564ae, 0x8021d0ed19595418264cca4852b121cae9632ca5a4b608c05a7b4f59e64aa69cda9b243e4e49b9c744c3b88a58a8194908d17e30450b9124a53a4bce98650211523887f06d1623c28c02c0049505ccdca30000310b015048, 0x4e4a201c8390010b119c2d857272524da21f4624dd1301928cb301804280da03f07560380780051a4480700092f0b119c2b98f3266f80d0013709000c0002c40c0210230b119c2b85a8ca1720398e0300680e01f2a005c00, 0x1e312753be174224be00f0000364bc2c4670ae16a327f70227e18801f075d280f001272524d35050b119c2d85736887818406e443aa3285d4608bca30162c410d1d35c1d9828d401e7b41cb525761180780091e49023000, 0x93744e8a4a31d33dd3ea3285d4608b80b162085df3b09e222419b051a8a7d5e0c48108dc453f06a611860c7c1140024a110182001441ee114002498710e20021623385b0ae5149c94936887a3285d4608bc970162c50180d, 0x42449828d451ed48620337f6480004a293926e89d149463a6522829ee9f6162338570b51942ea3045c058b10300855c2bca3a34d8291200006010cf1a3acf08800001f28a4e4a49a6a0a1623385b0ae6d10f03080dc8875, 0x18084196bbe11203c004dc3b64940042c4670ae63cc90a41422112000003e5149c94934d4142c4670b615cda21e06101b910ea02c1088a6624803b0896782280000b2210b119c2d85728a4e4a49b443d1942ea3045e518b1, 0x857272524da21e8ca1751822e02c5881804280c3b08977ccf1988c0000060108900facfc450008588ce16c2b945272524da21ea0a4dd134650ba8c1170162c40c02102280dc880f0e2228902baa161f4d29a75290f622925, 0x93926e8980c8588ce15c2d4650b88bc970160600789f114518068ba5d65f03b00f00010c5d0ba0000854a49c94934d4142c4670ae16a3285d4608bca30162c40c2030e23017f120a2ecc5b30d456aa3c3a9460010b119c2d, 0x85728a4e4a49b443c058217f7034ae1a75fd45d4d05f27e035989a70010b119c087f70b615ca29392926d10f4650ba8c11792e02c5881804280c3b0891782e5df00d6628dd5c2b00b469c0042c4662344740d28c00251518, 0x2ec6a4004a06f47500042c4670b615a253911062d8603526a40027e9b67400042c4670ae63cc985b10a22a2538c0021623385b0ae4e4a49b443d1942ea3045c058b104280d7f5175342e806b317604fce080028d0b119c2d, 0x112cf5df331138034d480001e51a1623385b0ae5149c94936887cd34650ba8c11792e02c5881804280e63a9434f3e4e0876112ef84e09e992034e33314533f55c34b35347cd3800a1727198ca49b4741414a31626a4ea444, 0x1d3291414f74fb0b51942ea3045c058b10300844ab3138cd2c57d1d5f0c14699db0010b119c2d857272524da21e8ca1751822e02c58a0377cec27893f5347040042c4670b615ca29392926d10f4650ba8c1170162c501876, 0x128a4e49ba27452162338570b51942ea3045e518e90160601080f28c69c4807d35277606b4f2b80dce08ba3b603c001a71201f4d480f28d28a7c9c13b724e751dd000034ed9db0010b119c2b98f3265149c93744e8a4a3, 0x26841df4f13da679b33cd1a83e1a98100014624e0f91ee3e2400f800123e6a0f71ee00140a891f23e40042c4670ae63cc9022040099da1630b51942e38c8a638a252850fc5fa2c66004c0042c4670ae16a3285c8aa88837, 0x6b24e4eb4f61e00900001f38e4b821a040de38acca40040004978588ce15cc794403c1bc320e3324ca01018003c0001101e0400a1950250b119c2d85728a4e4a49b443d1942ea3045e51c970162c410a0398f32406994, 0x4670ae16a3285c8bc90b650280021623385731e4bc320e332407ce3042b309042d4650b912d2008e0da2d81312b0fe19a304971b8098008588ce15c2d9393667616d0426b00c4e55b402c58a03760d9a78d1d1d4b8830013, 0x162c501871174b1a8bce66cc04c000108588ce15c2d01f38e4e4d99d85b669cf30426b00c4e55b52764b80b16280e63c325981c4904c956a04809c4285f0ec15048458b41b115b029131083667873c4080009393964ec2c, 0x2da2e8083669ccb195c2e10eca48098000300868ed17570040000218588ce15c2d4650ba63c9701f38e4e4d99a60411481399332c06cde38c04a66a108c8758078008588ce15c2d01f38e4e4d99d85b4109ac0313956d497, 0x98e03cb242d4650b809c9b9cb4608b8ba9c744e8a4a45053de518e94fb36887cd30e318c0c02140627067b99084a4a652c511a284a73910a41d4890140010b119c2b98e03cb20710162c40c02185a80e4e1ac9b3396762da, 0x9470b51942e0174608b8ba0202c5018146cc35271bb01792926d4d350518c0c0218b31ce8646c9e50fa2542f2d434023ab50eaa7c468561140d94d8470000f5b08560010b119c2b0a00dd6d8470009cc2b0370010b119c2b, 0x460770b607801e0025037c0f000005c2c4670ae6380f2c90b51942e02726e72d1822e2e8080b1406051b307103008408c9e9f611d14c4387c7703c50b054ae8238009414703c0008588ce15cc701e59038c9f93c04e4dce5, 0x29c8a5ffa420e30f91843f44b1c44543299808679ca4604b840a00001e0441416206a02e8b910026000058b10230b119c2b85a8ca1720398e03cb207102726e524e59b528e8c1d022e2e8080146cc11e6512729c8a61943e, 0x4670ae638272c81c616a327ff18c5882185d3292114e4530ca1f22f46091e4443f89676912c71114051414d39b53de6c9d09ed2703c4f59c6394950bc600bf85f81400003c088282c40d6162338570b51942e04f31cb24ca, 0x9484b24e1ac9b33967616d6cc3b03c344a080b4d7c5f762d1c8880b00065a76d0f0f00021623385731c0880f04e5903881419f3ee4f0282c40d616a3240674087cec22afc66cd039386d65204700004c078110505881ac2c, 0x818ffc169af4771662f91c276d1c098008588ce15c2d9393667616d9ca6b00c021406b685d0106cc110492b801e0000c0210230b119c2b85a8c901cc716202c0782705118cb240c7fe1c40981493d3ec67c9f87e8ec23cda, 0xfc5df84732ce443c00050a6b4238001e83da810140010b119c2b98f25cb207193d27e1f8cf0e80601081185a8ca79ca45c203c140137fe588960355fe1d844b3c0260024e4e535802c0c0210230b119c2b85a8c814171, 0xec2257701300039e1623385731e4b96485a8ca170139a73668c117174a0a7bcf69eb3688787193d27e1f8cf8c61d005814030086179b527c4306fd030f0041c636a0a82495c0780000461623385b0ad018282c41e01a878, 0x857368878180428ca172031241e15c3e327f3c444bfb77ae0c620751a8be03a800030084490265701e0004d24f32440f81f0001d2162338570b51942e98f25cb207193c33c09cd39b53668c1171741e27945941a8a67ecfe, 0x98e1c4b200b85a8ca1722a44b1c68f4d39b34608bca39b443c0a2030eaec1df08a2ec22452b0a162001458a514a002162338570b51942ea3045e5180b02880dd836a2ec228000e750534e6cc9c93744e7181f9470b119c2d, 0x8e347a1da2c9b443e179159a73668c49c93744c45ce35053de7b4f50261d00a01804204458b31420ae22622f24a411548330c07219e3ff5e4518a5245240122450c06da2a5868af51ea5c698a9000394a90c00010b119c2b, 0x15200269cd9a312724dd131170b119c2b85a8ca1711794659a718130e802c0a0180428951549e8e21c68f442153474c987658e2403e8af146ea58288a28c35198af8146002162338570b512c9e0e310a639640168ca1722a, 0x4060415c51a6ccef86a0891633f4244726d5478600008588ce15c2d4650b914cd39b34624e49ba2622d414e303f28c74cda21e06010af20fc69553b3969023858800a312724dd131170b119c2b85a8ca171170301c45d2eb, 0x8e4daa8f0b10010b119c2d857368879159a73668c49c93744c45a829c607c098184650b901cc715332cb24cd9bc8a46013f77a695794fd090ee4600008588ce15c2d4650ba69cd9a3045e51c9c9b443c098740160500c021, 0x162000738955053de7b4f59a736651c9c8588ce16c2b9b443c098740160511942e4064546051d3261d82a3831a82c639d1e6d4430794428641c4588008588ce16c2b9b443d01a3285d34e6cd1822eec09f80b0282c67e848, 0xa0a7bcf69ea02e6d0a31633ca178df21804e1b1d09a73643a014a3a64cea08a12a300000e75053de7b4f58588ce16c2b9b443e69cd90261d00581146480e63c3312a2c617c3636a4f8860df2c809c450440f0f8dc64f1, 0x4c3a00b0230b119c2b98ea0a69cda9ef3667b4f51462c67942f86c4306f8712c809c600d00ea2283a8008588ce15cc7027368518b19e50d838964016a0a7bcf69eb0bc9f02185a8ca1721038671a1fa2946092e370d0, 0x35802c0c02185a8ca1701099a0b66f229238ad418120672bcca338155e0400025305a0b4000118588ce15cc70e25901387594804a4e4e535804c3a00b03008616c643ac71a1f91c458ad5454ce0604fd9c81028c5714d010, 0x4670ae168759492726ccec2db394d60130e802c0c0210228ca1720398e1c4b20275b404112a2a23c50617c3b55316d1624545f1022612c689474c9b6602000008c2c4670ae638712c809e658759e73d67b4f794927272cd9, 0xe2254e311c35808519c2b02331cb202756a0c19c94685a8ca172290243ba6cc9d9e604c3a01487f0cd1623005aa2a434645fe494f951a7b8040488908e4040004a065e0400007594804c3a0110213ec1380d01e0340042c, 0x77c398080008588ce15cc701b32616a329e72927ac9c35803e7b4d99cb0040b4ec0f05b47981000002e162338570b51942e0261d4068cf12a1c4e3229020894a0c2f876aa51622f898034000180eb2924e4e585802c068cf, 0x1387514901211e0480027e074359a90120010b119c2b98e03664c2d4644392112780336807ca401e00008c2c4670ae6380d99332a16a3285c1c61922929c09c05a2aa234780a20302134e6d4d921f2728c0a91e445c2236a, 0x1b32438cca04204616a3285d0c91494e04e040bc012949271634e59cc0400000d0205e2162338570b51942e98f32438c324540466522929c09c07c330174468f014042a0a69cda9ef364e810f9ed27054cf59c647422399, 0x9b32727189c85a8ca170719940424b94e4530f91810e87e5e05284855404c0042c4670b615a3285d31c06cc90e33280849729c8a61f23021d0fc058180433ce5211e2833d64e1ac88f3da728169ccd10090008588ce15cc7, 0x7ce04c0001102125e31c2c4670b615a3285d31c06cc90e3328a722987c8c117c883b5330058142f043a1fa25024a0a69cf79b33da4e4ff9eb155cca478d204cd982d096b2c0900051a450168008588ce15cc701b324094d3, 0x4670ae16a3285d31e64cca02125ca72290e33f67f077178bba288890300000901102125e31c2c4670b615a3285d31c06cc90e3328a722987c8c117c883b402c0a01804280e79ca423c5045acf535911e7b016688ebc49213, 0x9392914149ba2738c0fca31d33dd3e81201b3689380b8588ce15c2d4650ba63cc99940424b94e4531c68f0118c61c61f23045f220ed4cc029154c0a478d26cd0982d096e25658d60160000900d9392926d12793744e71c2c, 0x170fd2100f7fe0a0058008588ce15cc701b32616a3285c04e69cd90174605d117016002162338570b5128124650ba6380d9921c66501092e53914c3e4613326cc9c94938e6d12703115405a4714a12225aaa17802c004d9, 0x40a0b40023302404c0c4bf486084004bc97a06000012026050004c699300c0980098d320090000160400880091f3507581000002c0680f00123e6a8d201a002162338570b663a3285c04406cc99941c40849729c8a61f230, 0xe32a43c0000161c6538780001c68d0770001c4c987400002e53071000110388740ea110000e74f01d40004b0e81d0002832aa1d00004ba281c4005139372726ccd39d93cc3ccf59f13da7b84b0009e54288608800146a8b, 0x9463a6522829ee9f655c808fe9a23e8928e31d49f52012a0780ecad95f2c65908aa0642966c33a088d259bfa152000738c91469e0518004f232c518008eb1c5308950014452d0920011ee3308a0001e25581910c0003c00b, 0x1251d638d2012b1ce3949c94729271ca59a628c54c321808e91c89f1430e054800a302c5340e155d0c8b58b5a088e51996498f0448b8ba41c3000028d5188105d00098c5ae8241016a0026e1e51620003c49c9c726e89d14, 0x9d81e669cf39eb3da7bcf83972ad3447d1251d6389c5a003ba72c9da40256398e11142185007a8648e91cc3342e42c6016b5743d89dbd868032c678004fc7e8658007f859119cc78226ac5d26d1800003c4ab9011fd3447d, 0x8fe2a6514e39d72026ccec0f334e79cf59ed3de7c1cba003ba72c9d9569a23e8928eb1c6900958e71c87088a10d0c91d23986685c858c02d6b307b13b7b034065891a12d00698004fc580680000f11fc54ca29c73ae404d9, 0x9d93cc3ccf59ed3dce28cf1a740e198d44690fa59c044ccfea822f355e6de7d091818359d6a281ca3987520e1d80b467800940f30760009247a4750009b87887300051274472800940f646b0008fb1e91d26790035000078, 0x9b33dce2cec0f262a7c1cb1e6ea9cc0cb1e60007394c9f43c87980009ee3c790001c334e6d4d91a7461e30b11ca0013f1ff1a60003c00b9572023fa688fa24a3ac71a4025639c721c20780ecad95f2c65908a10c2a66ccd3, 0x9dd421cbb3f21a32c0003e09efe48a0004729661f11200039d2997f1e4440004c644c8ce0641b82f021280f80001e255c808fe9a23e8928e22563a81e03b2b657cb196422a198f3468fea598f300038679ca49eb3ae4e4f6, 0x9493d675c9c9ed4026cce59ee716760793153e0e58f31f0441fd23487e99a1f11299204919c9882e97865a4b90a8f9279158220b4d5a6d19e00210c05474454000781cf2ae4047f4d11f4490958e71c47088a10c450790cb, 0x24249c9f94178a508004dc3c8504004708e89849f8004fc7f093800928a2d0e1210003cd2c1200011d63a2621e60013c8cc1980013a2710da1b400281286394000781152ae4047f1c29a23e8928ea25638c728e633c72cf3, 0x1d3291414f74fb34c454ab4cee947286d8fa9a0661208e51bca109527e54850d03814ac05aa292aa0012a86d4cf29205a254552f20510a287410a33fa8688d4a90009c408e079460001c967943001272524daa311ca37895, 0x34e0004a93f9d724cda1713280024e4eba006d9311c77725c4004252d45b00023d49cfecb500098d098b10008600851496098c94e079600011620922a2c000138a7450a1c8e68654a66f57a8650001e25149c93744e8a4a3, 0x8209700996246c5b0d69af0012726ccec46604809cc60312f09f89545498a3799434e6a4d641082740d2997f31e6b4002765172502798f30c87130b8e31e0012a4c23580000c1a934e6a4004bc9850ca182273520025fcc1, 0x4e20f01e0004f2a204a0940001c97b9c80001c9589c60001c97a9c3001066054bc4aa99d28c1a44afea07a3536b10125a659047040041981493cda800939366760799a73ce7acf69ef3e23913f12b1bd152292c106a63012, 0x9ed3de7c1af8688d51c4b38050c0d68cf0001e04549c9b334e79cf59ec72a7bcec0f32ad33c7d2411c84ac6f74a9a03688603c194d7cbc815064e0a60816894a340f3866d4629ba84a718e4094078eb8d78004fc0f01e000, 0x4712ce5ac028792de5e1ad4c89965ca2a3912ea0d26a976982409c80012164225f3900025e22d35a000788f01a2554002791a2344000789560780ecad95f2c65908a19e99caac7d9c64824e4728df3652acd39d93cc3ccf5, 0x1e0430cf32c554454ab4cee9436c7d2411ca3792127e954e44340506be4dca49c744e72a829a7368665149473dc938e94fa3955da9528670850b973a20003c4ab11499e3e9208e44fc4ac6f74a0780ecad95f2c659235, 0x1147527acf69ee715412ba9493ae4e4d99cb3b09d8799f072d5db400707500027e0700e0002710700e0000789567464047f4d11f4494758e34804ac731c2218679962aa22a7993e9a73695d4d91a727054b9893670a899d4, 0xf033cea02804e7463fc804d12ae3e8928eb1c47c0958e6384454eb9394026cce59a73b2798793153d67b4f738b3e0659cba08fe91a43387f40d330c0224300000789567464047f4d11f4494758e34804ac7310c33ccb155, 0x19e0d4708862b82344549b9c7394548f23083254e9c80001e0454ab4d11f604267124086064758608a0678000f022a55a673911f61a1204ab1bc6580011433ce8c808fe3853447d3a80a06049b9493966d0a91a645060000]
private def sub_c_0_2 : List Nat := [0x3a0013106b0d60013927350735cc806b30eb743580001734e79a2855e42d0ba9428047c9d9d16941cc8f8009a5244398730012557d9d1000a048f91f000a04a01400001e073cab1972013447d1251d638d2012b1ce390c0, 0x7f432c000cb03b1fc0e8000f039c65c0c9012ac0e8861807c8ae08d114385340cf8fa0d44947512b1c639473a403e0e44eb9394026cce59a73b2798793153d4794f69ee7167c1cb23e28c4886ba070cd798d436f0f9d6a66, 0x8e23e04ac738e43840e88a94536671cd39d93ae79879a013d67b4f79f072c65a537f48d21fa6649644a648124672620ba5e90a93e089ab1749b4658000f12ae4047f4d11f4494758e27167b8f8a402540e88a866bcd1a4fa, 0x1520d0a33fa4668d00943f026998890a90001e255c808fe9a23e8928eb1c6900958e71c8708861805704688a19727251d1815326e524e31d22c689a821934527ba9d4fa37cc22946d8554548000f11fe402689571f449475, 0x53cac14a9842aa429b581d0001e0450a903a6be71c9ba2745272ca31d3291414f74fa39655a678fa4823913fa30254a0c6f242e95340c006a0a01a1607d4704a90cb0001e00e8c01152ae4047f4d11f44947512b1c6398f8, 0xf938e7587c0001e83e46419e000258c01960026e197180001123b71520000e87165c22800078956218450c011a5700e8a94cee94369af8fb26e524e32409a0665139caa0a3946fa2928e8c4f712a4849f8e94fa504728cb, 0x2760003880b46605012d1a326448083385680c48f8004e4a20188310012466a1912240003880ba3464c948d401ace07c0009ab244a40d400012c3d8cf9c734e4e4d919e00279cf59ed2924e4eb19e1f03d4fa8d033c004a2, 0x12507f8ff000a3480901000a2c4d89b0012924e4e52004084d4c6978004cb80051a2684d00051640881000518400800000161ccc8800016220b00009a524844088000074401520000747114000123e6a8e21c40000eaac, 0xe27b4ed00003ad04eb1d6000075542ac618758002720a2144000719e27500007111272c0008a1f047db83063827200013b280548b019135ece8e080032ea0a69cf79b226e7b49c9eb38c808ff1332f0009af000a304c899, 0xe8720e59d414476d5a01101e6bd830a2000144189d604a228e59d43b476cee30e01e5a59d29b712501b630c144288002832d25a40002597889c4d0aea30aa8ec9dc001370ec9d90009e4570ae00002c398d461c76c0001d, 0x350002489a835000146a023d60022444a35a7a8001e20425fd29cec8d13668c1d987c928d6c4b484790f29e90000f827bf63ca0013f1f13c80013b0d91b2000a51dc2b8774f10008c71892a1dd000528ae4643b800012877, 0x2993da7acf31b336a32a539a67a6344d993928e8c1013b30f8f524a35a7acbdc876f06a0412b4062d48e59d45381ec3087c0009c430861000a495c07a8c7196312538d01f24e49b9c744c3d87b00134a48882104000059a8, 0x2283b8743b4548f70f823ec1cb019135ece0f780003a7a4f70009a5248499e9001361123eb350000aa8cb04eae0bd80002931903c2283e20851000928a2d0f882000110128770e92f010c3044e2a4658cf14478a84462, 0x292c14ff8000e202cc9876a3a4a4443053f4000ea1f43e2cf0fc8000e345cfa0006e0229b71d43e2f1cf43a27a07c8cd8f33e600142a8933666c004919a8664f90005107a0f40000e3474f8800506614c28000e2074b81f0, 0x3c0658000713261d8cb07a6404c00000b0f01c43b1933ff474759fa2aaf1d014ab03c218981b033ccec0f0009226c0d80000161c4fd19378e1d8ffd1d1d66b8f6b3a7943dd010009ab352478d21d6c147580092335653148, 0x2a2670004d4923354ce15160e5440001d682810003405760e1010000e2074231e00007e80f19135ece4980000161c43b1933ff474759fa03cce49846310c8080a8c08d144d2a1969371968c4eb9b26fe764f83a0078004dc, 0xa265957211000c19b81603226bc4536e40c7d0f8b3841a000388899e2c250300019e234f995504e7e498205396768192b85a21dcf003160ad4cd79f30009f8190320009c419032000cf0f0202408670b01917348140001d, 0x196086184bc422c4109b0e3e87c57c1019d6850e711b69a8640004b39c7380049c9d6bf90a34b0fa1fe3aa1400136669cf39eb3da514e39d6d2d7f1c50fa1fe38a140001c40ebe0426000138cb97889cc89af1342b95ad18, 0x44400073cee10938e4e4d99cb34e760db1ba9e2328c64a91a11000003a2007134043e0010f2d15b01450f0000b2095b7155196aed0f0004e21642c80030661238a1c000074c1983000086181f341a864f98004325550c800, 0x161c40e97001b39651100134051899752ea001419752ea0026303805707d1e0009b80ac158004e60ac158004662e8804be9cb27251ce3188fee5f9764600000581d01a041a095145a0000580d020555b389f9df38e72c9c, 0x44433c0a1759c64046209f9792f9e13fb9272fcba80003a1c40584b028041971559e2f1e75c9c11727672cef78524cbabd14a85d4004c645b36669902144e60bacbc0025d40000b03a050069e9478a6018bfb9f85d4ba800, 0x1767619325e001350ec1d80013485d8bb00002c0800d60f2908149c9b33967623020062a6324b4b00024a82e64e92c004a06508c00000b03a1c5102222aa0340832e6dc8c0b81752ea0000e80b0e2040aa80d65c881b74f1, 0x9393d6719011fe92c0e3941389800a2644c000139a8c0809900007103b3664e4e37c02784e438142e60249894bf0110426000135d52a5f0009c64a049092000851088220700007810c06c0e4ac9612b80d80003a1c5f032e, 0xa3464c46b3c9dcf807c32e60e200a8a6593928e8c4e32cc0304fba3756e51cc2084ca0000eb071012766cce51dd34e77b679ac40918265000074058711120412f01b11b468c987a678035973e060e200a8a829a73de6ccf6, 0x97d461fd9d997e9940000b03a1c425b2e7c00412c2829ef3da7a8ff49734e6cc9c2032f271ca301ac1c4025e036544449936461e846a604ca8612a3947302720401409262d3225f4c00014198b3160000e8714bc06c4487a, 0x4ca99400071360679cfa65000881111af45a03c0881498c554679756e07c0a936e79498012a9606299675c9c4cd2766cce59a73b2779024b0e6053bda4a93f21141f3145d40028d14e29c0004b1169980049b9c6406728c4, 0x118a9553aa911800247cd41faaa4004955faa9c0049505cca5528004fc7d8fb00092a0b990a9c0013181fa33a026fc002719280fc1f8008c605460468a269524dc628cb3acfb9bf9f00540027e3ee7dc00071036218d71ed, 0x3c1d8c99ffa3a3acfd15504e055a3ab51ee118712f811d18a32a174a6528fbc689b465a79ca4a313d675cf6a006fd4e016118ffd52b9f0b07a604348496510c48f202a001409442880013a2720b01600004f714a94001f6, 0x64023a314653ef36a5249c9b33ce7acf6a3a85ca53694a71a00d9b03fe3acfd29c118058bc10e676ffe1a1bf24c8ad4743f0b092918bfb7c51393224302404c4600091e49893000940c88df8000161c47381b360218d7463, 0x1281e7a3100131a1141f314760000713b02300000b0e20783b1933ff475829fa8c69940ab2011d18a32a174a6528fbc686d336a5249c93b364774ec119318b6a334566fde421002a0026e4964560000587103c64c3b015, 0x292f0108a986010e498a244eaa4881200deab1692c80a24400000b558ab00048f232ab0002744e41bc37800448ef1548009b52924e4d99d8408d780f0220526308a4c0094463703e05494b1d89f80c518bcd3147da0b2a7, 0x4388781396b6dc228129c160c33c46a1f794e6088031092a414b2132ea0000a4c64405546781101e888d7a2d2ea2344701b02b18a328343ef36a5210254edb8fa1f02213f20c16a2d909d261100012726ccec9d67390b80f, 0x3c4db0f8140276704c29ce3967cd0f2a701ece83e000016351538000164a50f0003c40861830e52c23428c625b00d0f98003c4050128218603e08f975068b456c05139c002633fa8c501e5e02186089c0a1f33e0548a013b, 0x9a73b2734f34b07616286e314a411803158ece0f9800016449638004e69c83706e0012557e2c50001c43b2b10007cd56a1e54ece8f98000163ad568009b0891f31ce000086184bc05a0503a0771140943e0a22f66a0f7bc6, 0x83eb1c0882b674ad8189e30012f113acf1e6255141e38e708c730e6000a24f19e3000075f7acf000075542a80000747bacb00078a5e02d042738510140870c2631a86d87c0a9140276704c29f356272d0989c9c72726cce5, 0x92610e7fcfd9453967190d590434004930863ce38895a411ce7fca29cb38c86ac85a0000f1021860dd8b4b6e58e0459d16006287168c62068870002d152c5ad09b1019e235cc21c000399542cb97889e631f06ec5a50e36e, 0x430c113c9387c6b5b5ad021a98e25c6c21c4862190d00078a5e02186089e1f1a9495195ff40b11a439859ea15cb7131b105c298c0023385931a5e16e01b28d62cd99e734d708005065b8b700003ab6d6e0009a431d6d800, 0x1e4ffc9a23b8344d0000e71e43c8000713606c00002139d2f2182273e898c8690d000086180e6550b2cf101439d24cd4cbc44f0f9248a208678d0e1f421a75131a1c0007c4fa4932c23784ac739ff274773d44c6000f14bc, 0x1cc870ed152478435bb1692c2db96381156c0c42c13467139a72c9c947462719664c674c4e3a67a6c268f9fe11a0688680003a7f8ff0009247f8ff000096031318003c4ac5848cf11ad1c0dc628ca6c1251f74a6d2625cda, 0x552e60fd9da7a07f8002883f67ec00021860398d43c63b4548f71343e6f1d0f16060e3980000b3e67cc004d439e7cc004bc44e3cc4a9204511ce11a562680025e02186089c0a07c39d24e1f1ad352924168a23c47cd65aa8, 0x110109ce9266a65e43044f0f924ce69cb27251cff94938c74a821393dcff27d78af41cc9da886f1890aa88d8e61250cf439195680000968710e00018142184a1c00058448b0a3fc000ff2a8350f18fd9da7a07ec00044, 0x2f66a6731969cb460730000f8086184bc05a050e74931446a4868e63f637067aec3a93ade84e3122271950dc000084e74305a0370fd8dc000086499a997833d764eb93738c80ce513928d84b2a1b82b97c0dc00012cdf2ec, 0x5627c43e0218612f1680ee93928e5216e9b4c14ba9f742319446975000ac4f8cbc44f4625109a9c6c167596e2d26d1bcad000012cda1b40006b8981fb00002c0811256ace4189ae0001c40e9ae21a000220cb0422a421c93, 0x430c09a07d3e67c87a2ba0a21a5721913febbc0000b3fe7fc002720d21a4000141b839886ab13e209c659550f80861817558e045a3ab55dc1455d51f0fac283e80003ab417700091e4e5680001b855465827028398fd9e2, 0x35c2357900004f3a0e719b00066cf9aba1e63d87b0000f80506e0e63e2ac57810d04e32caa8218605d4cdaf156ad1c28aba5dc3d879975000ac4c89ff5e2000f919b1e666c001af55abc0000141b839886ab104e32caa87c, 0x892f010c3044e0b40a4c60f8370aa8cb04e398f8ab121a7ecf12ef5522897817558ead5a38310a25007b07d8e2256399fe43486e0f87c000a310da1b0007c410c305627f963b897865a532af23fc000109ce33655465a19, 0x9aeb74730002d6b1c089ae144788468dc3acd1cf03445621d1848dc000045638dc688781a3a04422be86e000022b1e5e2274310c95890d368d1e759e09c627d08af81b80000587102044a8bd1d688288004628ca85c3e800, 0x5760e015c1f2ea0000e8710160400f22d7c07a5a0046678ae2788251d65d4000440280861807c0fa370b5a1897889c730f6432844f8140276c3909afa202b315611b268d408d80060c834e08f60012f11396e2d239873000, 0x1dc1297b432000fc8ec42f01d029cb3b4c15e508a41a00010c300a20c40a07c0fa370b591b3c47f8c89af67246c001f92eace5539fe60abe03b9fe00072d09b525f4780ff00001607516a1f029318068102eac1c7bb40, 0x52cbbc001cb426cf1029e058ab740016b2ea7e40a4c641a865829cb426d49029e058a834000140430c03e07d1b85ae5e02d98c0c48d88d13e7e4984e39393644d4d39d85d679879672a9d06a1960a72d09b5240a7816291b, 0x44078f62360003e07d2d6086184bc05a0506e11b41a78846af251ea5c078dc000644d7ab55e40009820d2c0644d7b3941a000fc96b029318baa8f56a27d53ce393936669cec9e61e506add60abbc12a0d00002c94888, 0x6123700007c0fa5ad0c4bc0430c11382d1b9420658cf2363984d0ae938bde5206c0a2a096045b3801b000072580b000049c9c627cb5aae5ee000eb28f062144733065eab1d9d2cb3c0501862f84263980001d1007a5882f5, 0x60cc2ce7aaf0008625e2272c02b99c2f73c0144342b60d000008ac70427c0a91402767059d03156c16568a962d6ac4e5ab423e66e73399139390730008eb1c530c728e7480358a355d36669aaf2161ac000710ed47676cee, 0x9ab23e53ca995631c5c1572be7998baaf1aa524a40d2670664004d292523e6acd492329e54cab18e2e0498815ee55ca40d22cece98bb0b272490a499967a55c004d291f2466aca79532ac638b861cabc6a9491bcbdc004d4, 0x131a664100d8002634100d6000224bc0430c11381498c1f10c16b8641f4361559dd3be72c9c947462524e32023a4b71d950427c7b2069ee370359d658e9f4844077f515c73068620bdc340000161c4ccaf700134a49491, 0x350b2c15ab62d200073afc5fa00027b8e5f8000224090430c035c134a70511445a4ac85e31cbc44e050f15089dc39a764d993926d7d9e82ee86d5490d15324e7f9e80000f5aa2fb00131a084132fe398000127f81b26507c, 0x11690dafc2eeed17e00050661cc38001e72f24e4a394938cb7282192c058116130747a8fb1061a84d873020001c678d1767ac34000e7636c08004f710f3da69cf528ec04001f15621d184b000000861825654e5a57ea1b, 0x4511692b0f30b085ceb1691ec61cf989a15d27185ca42c3368fbafc350229033d02d200010c300d01ae5e02d82694e0a2288b4c01814a28129587985842e3d94baf56227cc1a1875f8c2cd42dc114c40f198700039d7e2fc, 0x392724000440d102410c300d72f016c134a70511445a4ad3f47985842e050b495519661d478345f8aa486a043c62a57d0433c0bb95c969000074ba1e300032caa960322bc99c83430e000344090430c035cbc05b04d29c14, 0x60ecf278be061c724000448c61e846aa95f85a4000440d102410c300d72f016c134a70511445a4ad3f513c5b1e685c3e4630287a0b487a11abf15490d3c62a421c935d50f8f51ad49418643aed3921840001d39272400491, 0x29319fdcfc81e90e0c4bf2d45b25f02d82509d260680012f01082d8601a035c0982685d29c140b08a079c5a4ac184079af2028b64e4d99d8398b49c952e0d03080001612c0e8710200791680d60c554602f56803dc230e2, 0x98529a1731ebf6760d09b25de4e1f7949369548001cc606764a39b291c0028d4028040043e98a91e1e1e8000060d39a99865a4004090f81ac0a4c680490d1b40482e0b51ec132c50a12606800005030cfc0d102430800, 0x9780b609a5382885c1087c0c2052631693527a8f42274030f2209ad45d22923aa9a231103c2b99612c6594b596f2e25ccba9769320d2671043c8f81523066288a3899d82381a04313ca697680003b2b95c80003a1e256078, 0x8dcac83807000135d592b20002c85fb0217e000058b2164002690b2164000d6a2e8dcc6c0025342e084b0c41632aa58c800088bf2394443e4ee4f8854622c64000e754ac44004d8448fa17e000450bf4bb9612c200035868, 0x63280671a5304318d1445a868c6e7e8c9890910cfc870a82fc381eb564de0ce8700001125e4d9939291414da3eec6500a5304318c908a5877105222288b50d27eb1b90f12c2a0bf0e07ad5937833a294004d8448fa559000, 0x62eabc6a9492903499c0a500005176c930d61a25e02d82694e0a2170421f2634d9939462521d9505368fbb194022943843c8831c8d6a2e6361e2452b99612c6594b596f2e10d2551e4450a90700001125e49c948a0a6d1f7, 0x9a929e54cab18e2e04988114a9ea71a6f4d62605626c4dc4593aa7f9ea5964d1cd50e088789992bc3606ec634a84263446437aeb1cc2217b4784eab2a14a0026928d51924a48cd591f29e54cab18e2e0558f010855caf9e6, 0x50b2466a0c717024c4095e1b0368424634f538c78a544de9ae91c688c82144c0ac4ea9fd3e9bd4a69b88496539aeb1cc287442089ed1e13aaca842800925348174d74f21ca4a4954ec0f544c91510a0e6ac8f518a1545a8d, 0x4a91a0cc32a64073c408009aac398b96715600052afe14a00247cd294d29e54cab2324e57c2fa170294004d292535653ca995631c5c0a52b4215873172ce214004929a535647a8305d35d3ca8892a1c94627607aa2d46a89, 0x9eb3da5249ca407152abb98c2868628f21027c0a9183314450428340b6b60498004e616c2d8000e4a98428000161c44088100124a6948f510a0e48cd5512a166a4a79532ac4089317031c428a51aa3b4920ab2bcd00a5c63, 0x904974498000881a25e0709a72924e09a5da052759b49d90251cc930d60b609a538281610b8210f81866343c8826b51718f9151c83c2b99612c6594b596f2e049c5a6362ad00bb90f0000259c7156000224ec31f1ca69cf3, 0x39824c0041a10a93036c1610a000392d610a0009da1f0f0002048145da8e43406b9780b609a538281601087c0c3318384d39492704d07844e8a22d8f38b50d18d8c58902052244b1269452624182d1e51d86d10a1c000428, 0xe00003081498d18c35c090d12f016c1342e94e0a0585db24d1c8703c5422770e648e1e2764619b327251d18948598b72635042153389382cead260b83b42fdca0623f61a0002710c4188000725ae2fc002762fa2e000285, 0x9272f27408519633d4b89aa30765033c210a0000a0610d06b00c1a79273a26339439675168825064da5783fa2aa61cd730510a0000a0610d06b00c1a79272f016ce83c5422771ae5e47ecfc97541ae515a9cb54ea5982825, 0x43ca9d9c0d5000bc94ba8f01e348001cb3a876d4d0256d2bc0aaab518e0000a0610d06b00c1a79273a042a1e54e03c5fb94672b88ea15504ada44280019633c5f9cb3a88194d02517e001e11c817e0000a0610d06b00c1a7, 0xe86d1b4ceb2aa32e718d2188214000140c21a0d601834f24e7425410a2386388500031c658ed3967510329a04a31c0011b390361b49f41da000638d22aa46c6c1c81cc7d0638006d2f08ee0e60003554b960322ce06c000, 0x3069e5e4e8029318691559de7598011b9cb27251d189483a4b71d9504a5d034f72c06446c27d5c87808433a80e0e0768000e02165e02d0c21a2740cf11a27e71c9c9cb3bcd720d18e0000a0610d06b00c1a79273a0429f1, 0x9474625216e3b2b016920642e36203bfa3e816568870000110768cb236c00eb0850c21a0d601834f2f27401498d3be72c9c947462520e92dc7654129740d3dcb01913823613ead23c04219d4070704240004410a184341ac, 0xa04a29190013187cca49c6a08624f79ed3d472c1f80e4207230c6d8298848009c728a518e21c91f07200080efe91a8c7000ffa05a3b10a00030868358060d3cbc05b3a00a4c60e0214638ed196c008d90951e268e0c9c, 0x1c52ae3e9208e51bcc79240010512a415858c31b608e22308816bf170a4a49c80094536669cf39c93b28691982a3e471b6c14e445bfc222de0b5c292400128a6ccd39e73927650d232389d2c7d1c63393c0e30009e4670ce, 0x9dd3b47cc9d94536671cd39d93cc7f1194ff1f67a1202731ca3798f216cd5ed88e03200141a882c64e40042c94d29e548f9828952344ed9dc42675c9c93b28a6cca19a73b279919a1b3d53fce49ed3d277cf79f068892139, 0x48079a2883c3f8004f7394390720001c83cd2ac708e2988720000daa0a5249c9b33b2510f18e51bd2ac549dcc30c787a21670c720001c52ac0c8190000664e4a3937292718e41d344d414d303e3953ecf703200071019, 0x3473646c9088e51be4e4a3a303c18618f2429864dca511ca123a977230390002899a92466ba8b51a1c81ea854f8089379184e0a00e69fd3f8a188c00098c3e67ba822323920fc161fd1ca3793f4b89860d475454966100e4, 0x4f22d85b0004a93be3436c9dc3c0004c680f07c090131f33cc6c9089a73664e4a31e0425b606c01c12a654201fc160b72d21b20026341f02404e0f40246c3f80042c94d29e548192493187c8e49ed3d6798e550534e038fe, 0x94d29e548e49561180c92402404e630f983e3667acf69eea0a524eb939276514d94ff28478ce49d84466dcf83443c23186c9dd329860fe18b2f00c10998469dbfa391c8002530b60b05b925a980204482da8e5681d884800, 0x9392765127f1e3390849118130612a4ef49d1a27730c11c1e89c9453128d5529e50740640001202731a014174868e21d1450012f09c9390002d82c2985c83509c8005052924e4a21e23c231cee618db03d10b3864240042c, 0x4a91a2772d21b25b84a00014e445bfc094a8364004bc5052924e4a21e23c231cee5a43646a3a17240b46a000506a20ac8d9000250f4c7d128000728d90740009242c94d29e548f9032391338e50db3d67b4f72a8729414a4, 0x270b2630f9128350784630d9026774ca6d900885a4346d02e0202d4da8388906c001288539118130603324e4f105c670d40009c939a839ae640331804a8b7c33000128a0a5249c94528675cf83443c6164bc0b035088c09, 0x32492164a602404e630f90753d67b4f75052908cc9c9443c67247e0d81bc36c7d83f078233e022216e5e0b60b03c147463020036773700240009203a9eb3da7ba829492724ea7f9b33b27a4a29c83c675d002325500c812, 0x3c5420ff1ae0d8000308684a91a0380588180c6741559dc0481603a0000b163aa71ec0b00011b6007599d1523de0641600040cce0fa309426a79860130320013a28905804c0001902438871ba58cd27133ce38fa33009000, 0xc21a12a4680e0161ffc0c10b31863a3582c9320d05e48485c18814358060d3c939d01b04a2b139684c718cb17e46cfbafa9b4464718001a8ae0fb8773c03657d0111c6002503c91b2000ff1ae1a800038a9253545c4a000, 0x53936909afa52a960098f00001c4c9876a3ac165e2332dd31a51a9c9b205a69cf69e73d4720009780b4308684a91a0380587ff03042cc618e85c18814358060d3c939d038cc89af135272524da3eece6840bf1c60025e02d, 0x621620602c1960e871cc67fe31e5e02d10a050d7a2d3923915d9f743204e6d29c4b084c7180068ece5021f75f53684d4a49383c4000cb07438e630610d0952340700b0ffe060c79780b4428319d0051639911c87f90c9f7, 0x3c12f0168851c6390c889a673270fbca49b438c000e45f0d1109aa7620390002cb01e6bce4af53ee8c66d1191c60001d4c60c21a12a4680e0161ffc0c18f2f0168850633a0160cb1e03c4088e3058000308689d095234070, 0xa101b0c89af6720b00003a9780b4308684a91a0380587ff03042cc618e85c18814358060d3c939d00b1659e028038c658bf236c30fba139b4be25209a9380b0001e09780b4428e358e044d73443ee6d26d4eb94838c00140, 0x9d0952634680e00c42c3ff81821463a1705833c468c49c73ae4e2663692766c89a72934e761d43b41e4bf83a2aa5d43602c0006b9a9acb2328c43600002924db488a9acf6a11239074000308684a91a0380319d00e8161e2, 0x358060d3c939780b67425419e238620c69c61d675c9c70e998da49d9b33944d4d39e6214aacef728750ed03a0740000a4c635c7e4ba86c0e0b758288500087953b390e00003b8255701b0000140c21a0d601834f24e5e02d, 0x358060d3cbc05b3a12a0141e13ae4dce39ca212518ed3ac5b818af51ece71638f000055649a663694624ecd99cb34e7793872902c718e43b535963831550e70780000e4a9072000940c94718005024dc5f80005805030868, 0x358060d3c939780b52a0f03c43b4eb3002360c478cd99cb34e7793881638d63909674768f78e66707d0780005965007cb6c212001459131f20008db003ad2f251d182dc7657a8f640cb1d9c33a3c03c4001550740b030868, 0x35e268e0c9ca31292719d9504211034f71da759803384fa1600c9e022708d9d1194728f0458190000768c49c93744c45924560d04458009aebd09200003a7a4401559dcc308c80050319234135226000aa83a05805030868, 0x26a000259bb24c000389261e000203bfa4683b4000440592f01686198c2fc0c8ed4fb3cdae28280efe8e03fe8168d00c8009ef3e9414077f44e1ff40b4683b4000440c20b05f9550741a0d601834f2f2742540283c0b0191, 0x28a00263267127059cfa4d24d0a49c8000e26789b8000894200d9e298d2f01682c504701ff40b1db34e6cc9c202064308689d0b002c031358060d3a3a9463a66d03a4a8780783533dc34d5841607293614c1b49c49849b51, 0x674ce0f00f10007b8a929e6188f09c80098d2f01682c504701ff40b1db34e6cc9c202064308689d0b002c031358060d3a3a9c60e92a0143c54200d9356a472cea1da26ebe27399127308e0d85b28aac1cfa0426a001429bc, 0x29000078cd39b20e830868358060d3cbc05b3a12a01498cffa05a3a11616e0fc234ce514000942f684cf02fa26a0000a0610d06b00c1a79a73668c1d997927080a820320e81602d9d032ce02c00624d4eb3002723c503191, 0xda394a594900012ca594b0000766d4d32aa300a1abb11ed054a94b0001843425405894e322c797934e6cca32dc0ea740191e26446a1e21ed27080a8f0b06b00c1a702908e0da394a05212908b9180acfabcd292001449df, 0x1ca166119244724d4004f31e205030868358060d3cd39b3460eccbc9465ba4e1010320ea742c7322bc46a28f3c41607b1355ea514a48d4000b1e5e4f39a73665196e074184344e80323c4c88d43c43d8164c64a701ca4a67, 0x1540026c2247da524001e04a701e3206d07106d282529187d47835628a0013c8b3166001390550aa002798f19a73668c263979270808190740b030868358060d3ce84a8052632b5672d1c2c1e23c0d115889428a94e03bfa, 0x740b0168210c21a27425498c3515ab3926a160f110d5504ed021d6688a79882118786b42a8b328affa058ed12708e0d86e094940a424d2925885504e296550270009aeaccaa00051aa311194b0009cd4604e09c001460aa, 0x98c7467d0853c4155538aa16684d882fa2802a80000b5f01cda20b30007d0f01db5f484c55000688781a3afa408154000190752f0308689d13ce69cd993840427160062a3c270009e63c65e4d39b328cb749c20338d41019, 0x9b226a760aa02203c7886c10a7889aa1337ec394e04c032000308689d00b01d01909c6b00c1a70293d67b4f7505292759b49792704d0aa01f3667602d620960a01d852a0ac9a8001973e86a0f1001254173241a80027acf6, 0x1ec38c6e83a00134c814ec01e184344e82ea7881d213620960a01d852a0ac1d0009d80526309461c094dfa9c0980e80001998c0080182d058000308689d06b00a4c6978060169a70580e80c84e9eb3da7ba829493ae4e1b4, 0x4004554d39b34625181401b0260c41f2d505c813fd3b848d21be08042502c902001028ee18b62048c0000b01a0412a19681ec18a5102000a04918aa0000d01ac0f10a0000580d0205544230609c00007cd39d84081d155, 0x2a21da4e4e3a2928c74ca45053dd3e8ff2032f28c00c496c1d918801c45546034010aaeca2a640282f1fdc020f8164cb2eb81462d1cc178309380600026aa5e3195c28a0028c02732c48c9a8009aea8c9180001607438cbc, 0x22aa69cd9a3005006810204aec7b8461c403149025538c807587c32d029fea398305b0a29486e63ac002762e6520004dc3bc5140003f9789900100115534e6c81420416e7e02b9f20304a1020001c40581d096034083e0, 0xd13a01d4d993938c8084e01a5d41d0000172f25f00d0203acf130652e0d01a82710afec35cc797e5912180d00002c25cbc45a0340826407e0080088515534e6cc9c9c6138758c060c350a50eb0001c40e80b07f2f132002, 0x2400146a8b442524004a07005200003a1ee788812a70aa3dc000555624357c3473c015400102426be1871f4204001882fa2804080003a0c21a27401498c7e4980700d83ad829e0426be87b800678ae0e58325383ac00061, 0x2947886e8ec7960b4a50000888780c8610d13a00a1d6272c019d2cb3c0c8c6ab464267502fa9a294000221550c21a27425493928e524e31d2a0a6d4f73a09f4420f63ac4e50f2a76b84219d39c596500091f76d9184a4149, 0x927009ca032396750ed06760a8e84514b024002503db296000220681ee1841d4c62aa350094e526d3be6ccec9a63ba4e8194a86b00a14a1ec7886e81e1c60b65f3fd98124da33940ee7d0e5b052940003c9550c21a12a21e, 0x5a00c720241ee001638190c21a274254358052634be004ff6600249266d2012e27280c81d0004e8a2412024000064308689d0950d601498c0e87b9551a804a6cce59a73b277879294a9c7b1e21ba0787182d97cff6054c0, 0x50eb139600a5d0f33a3c03555a20604a3dc0002c032184344e8029318092c7022154aa8f73acc00122e25c817c2dc0283e1640900002404563855032184344e84a9318f14ee10948e324689c739129ceb9393be6c83a]
private def sub_c_0_3 : List Nat := [0x5f4b2ca88005f0c803b9510003dc090cb0c21a2740142363d8eb13960087953b3a596781918d54267510329a04a46c000121960b0308689d095163811048a3c7bd081b452a340f7000112845238c89f67d14a000a0c6d0da, 0x3e83dc002b1396ce03b9e078e788eb1396742e0000190c21a12a01498c048658f71a846e8414c0373da7acf322734e6cc9c947460a880f202ff6051d9472c820c213176938b641717062d890120001c45d8bb00054509b23, 0x79a7da0882d8450147691b0001c40e8461c4b414f3e05b6bf8230000293182d85983e3dc0001235e644b00610d13a00a0b81ee1d03b88a04ace0ea1da534f28f10b80003dcf13c73b4f2965aa86743dc000f6600819848d5, 0x293182fc021eea78aa1ee2a8000308689d0048e09af3222e0aa960196ce4f101998c0502fc021eea79022546741196591b28a550aa00005a26845a394d10ca108922a8001fec0a472514000190c21a12a01498d060b6145, 0x2c0184344e84a80505c155196ce4f1154128ac509b4453c781a3aa823690dfe9881342e0004c603255c308684a80520111b0dc5160f02d80b0851a11b0000e01cc1e2ae000091af3222e0aa960196ce4f11c1032184344e8, 0x2c055c7b9593c45695890d738cea841e08d0a48a50bf2b4000f12b45c4782843538d0368a515a0005515a2e22b21dc65a062b20019c2e23c032d9d1d62b2000f8ab1534550002430beff44d17c310ac48d800024704d7991, 0x438c02341e26a4368a50120007d0f02be56c554eb0e610948e77ce42be000af2b45c478065abe56c75a840da8d0528af000562434aa2e456d420f04685245285f95e000066630140d01852a4e802446e0102c170090d7991, 0x20448512b5672090ac0037060b45c0000d0184090c49c727272c9d9d6998470cf4a8580c89af134ce4aacef7960e81d000058064308689d09500a4c6024580c89af1700908dc022b45781284306457d9c1f1562435720cb, 0xc33a0624e39393940ccc602817e010320862385c3949de3dd9e1e0576810161755201c01219c2240000ccc602817e0105e06410c128680c2048624e393927675a6611c33e74254368ff5e889a2aa0785c0b800002c73cc6, 0x9d046d9c9752360001d0b80d0184090c49c72727288e19e0b2740142aa441104ef2240900f39a3b4e71e52a8236001711f15621d1473699cc44800061024238340cf0320526305f8040c85c1122c0645cd0b80001a0090cf, 0x2240900f15a0ee229a33704867c0a9140276579ed34a3160b0004d75b25780036e3a8f09e8c932b40008da1e0741a03081218938e4e4d99a73cc470cf0593a00a4c63f25d55a82403cb74363052940001d061024238340cf, 0x2431271c9c9cb3664eceb4cc238678194a8050aaa209de568453702a44edcc3da9ac29c70a308300b52737182e62c0c8000880e85c0680c2048624e39393964eceb4cc2386782c0333a12a014236878a515522088277936, 0x580000a0123f2d9a4984394539671ce603209cb5bbf2c07e982b3c396064002b858c7e978a187220640001498c184344e802433c470c49c72726ccd39e60e8162c754e0780c9f92eab7436305024000162a758e0e834061, 0x2405021c93138184340cb77ec80b00b80007e582960322e44340004305acbe061000d98ea1f03f2ef86596060cc82842130362ec16b120740003882d05a0026a97205a0000901419e7e5b301993938c4f89c60a580c8b91, 0x40e0b03c368596aa05c34016a768342b1138cf271ce693939489000550d015da3c17000065d0860c818b03c7058000090140580e821c9317138e75c9c4cd276728199cc32d762c67a2ff67416b396f89900b60320025102c, 0x61c46c000cb19ea4a7416b7c44480008a43c3e1e51da1700000ca1e01e1c065bc73b4f29a9acb0320000901403318e049120f41e0fcb6640eda165aa8170d005a9da0d0ac44e33c9c739a4e4e50320000cc098c60480a03a, 0x138b1a7196300012cad15a0001c40eb2ea3464c401e9232ae060508618568001601962283bb0664742109c63036448460315de7c016b732940006787a8c633c000cb396750ed3ca5de0c4894630f54208d92900002c94888, 0x4a2280900f6d081dd799145aa59a00582e63f8ba8001824467ace59ed2727bca45045cc000b50280943a0124333a1dfbe25de0c4b90000280641288a0ee1d0090cb1704a46794a794efcf70b5646a48ad1918c6e410c493, 0x1ee17a742e42c60907b8001cee0cb18000240500c8740ee228129630f07e43633c396768b906b0f9026714142ea1c1a2368322c1d4b2040b0d007f1730320000c9633f20503a06c0eecf0e59720d738a0a4090f87685a878, 0x2858ddea3682e8f51fc292ea0002201958e0480a0430be5c886baf77a2d4d71720000502f84304a06408ac7672580381f90f0049a38f735c0c45abb13370242d9115313945349c9c65c8000140be10d6381298cfee0107c, 0x8130620fc232d472a0bcf69eb3cd413012fa8e11ac0228600073b0f2fa000f001202931a7e1752fa81e7306b0f9050c04e51fc51929a679381b4a1ca42860007398d300002498434a93a0624e3938b1a72ce62fa00022012, 0x3203f8728c130050c004e84a831271ceb58c6d0cc80008878008ac70240526340983107e1196a30e394c6cf53206627b0162c661c0028c416660004955f26400022476a6340004b36261c0001158e1540a4c6688781a3943, 0x58e0480a35272061cb900008806408ac70240503c1f96721c0b9143562d10c3baf16aad4d702477a5d4b1c0983108cb523882e50c0009c9cd38e72c9c30e00008ac72c01540901498cbbc12031286435a39e030f3f0cc87c, 0x8617de13bd16a0c54799900084ca18cf032045638142c04097d5083c118d5a14d0480c4ccc9313938d89ceb9f8676742c63320002599d33a000df5088c6674000444260480a3bd2ea2f18999900012ca694d00072c0c811, 0x110a18cf032045638122c046d7c5083c118c0dafa29a3c10234910654c93162830c54660a64dae181884d53213400271928134268009ab244a995300134a488831060002214319e32c0c81158e0480a1cb2e4580cc825, 0x39c6b8004bc16d272522820320464dafb9c6084a18cf196b1c090140ee7810e3533b4e4021c939d418632c303802b9f8b2a4507cc799a300050c678190220517c30e51ea583bd0816a10e3199b3440017c1e06a6be8f719e, 0x22b1c0901498c6885b49ca3126d7d9a3670ad0ed03204a10da9bfa4386b80dc6826f388d8bf07e46ecde16237a0024a215378001462163760002249c9463a6522829ee9f67181498c3040741f0b6299581b10009510c196, 0x9c6becdd8439273aa1822715c145550ae000064089da6a72724dafb28633c091bb5242d6743827e342271462376000ed51819e0480a4c604a0c90e1ae7f406e341379c46c5f83f23766f0b11bb0000865e19909a50c67819, 0x376ad14902416a519f884d0001100901408617dde9bb00050c678190220480a4c60ee7810e3538c606cf71571e0a545a9469d0fc67e024830b04321a30009cc32064000064de8240432f0cc84d022b1c0a0b63472719c49b, 0x3466ed5a2920482d4a33f109a0025e16e16d28c4180008850c67819022b1c0904d2a45009db532c04097d50842718c0daf829a3c1a48832a649a0c31514c331368210626882680028633c0c81158e04a6319909a678571a3, 0x58e044a18cf09a7c55887421a8700d9b029a2b97c2652c0064001e01e0d24a680028633c0c81158e134ea1f43e0ce0570d52c084c815080362ec16b1209a00005b525f02205700028633c0c81158e04a6304d43c5c8cf083, 0x9787b85b3929386c671a1814d024a980002405021b827c62d54f05b0b908ca98004e81702e0000287c558a9a0be10ca01912c0434094c606476a0139297820c5b3829386c671a188122982529e2860001a0270d613400019, 0x106ad4a985828600073b852a6000c896021a1d1589f10327880901460032da384d56aa682194377c54c12143000050f8ab153417c21960025319f185e2a700841953000050f8ab153410ca0300196644b010d0243dca9b82, 0xb054c0a8005627c40c9e2286055801db1961540a80008850c86ab103204a630cf11c2343ec628ca06c0a8343ee94cd82c756b368a6d010b13cdffcf53213d80b0150001100c9e2024644a18cf11c2343ec628cb4041a253, 0x9393942682115210e732b809a0002201911a23a314653ef36a5249c9ca0500a8cf0681b03e8127f74042fac754eae0fa4e66cc13400044032788090143e21d00a81101edb978b6619613421ad12a82384687d8c519680a53, 0x23e3e1b39990012f010c3044e438b94372e4000224bc0430c11384d02a064f101498c2a4a18347f4438b943715200010c9321c6a61f24a35b12cb90000862515c187286000220150320506788e11a1f6314650687de6d4a4, 0x8724cb9094352fe8c389c9c73ae4e2ec9b22da69cf39eb3da7d4140b0af14b80f152000d10a91961340c9e20240501299912872cd180015232c1084d0327880901498c0d1fd06b2e466c3b999396751c100f106be0d1000, 0x2a7880901408724ca189434e6a4b48cb39661c4e1ac3447a0ccce30d61f113ceb9387aa1e2669ca56cd6bd66c03e87d8fc9123e8002815123f07e0009b83ec7d8005107e0d10000432f0268193c4052630a9196688d19ce, 0x2c00c54b8fa0001340a8193c40480a0a906a3e87e1cb3a876c4a3af04a32d030a90003e80c8a906a1340a9e20240507d8cb0d8ebd6399154eef94b8311f8000ccb697be7d163811720360188fb000064548350420625e04d, 0x1e20c2a8830001347e0193c4050548b539625012a06196750ed9da1f52f00a8126ccc38088b6167270f049b68e6889da040b6a78d100007ad5cd1000032788268a916a3e80a812028e416399154eef98306c1963f00021e, 0x9c73ad632ec0f90260120746c9b56399154ec185480009a0540c9e20240525e0211522d47d08308724ca189435232c4e2183ac4e671c0993881c5b39258ea9d830830002a45a84d0327880a0fc3967504a1db04a818659a2, 0x1f86ec4a1cb426e410f160204c40089f060c6886586c02a001b33be2b0688000a90333184188509a054f1012028b1cc8aa760c32c363b06cc17cfa2b81f80002201998c20c4284d02a7880901408724ca189419661c4e1d6, 0x28c00093bd4866ee6304d3e0c41098610d61f0841903e8134000619df394308000880500a955600049dea43376a68b197517813604875431294af04d0009e45f04d00072cea29a0320000901498c064f101509a20c428a9, 0x376065c821e2c0134268000880500a955600049dea4397f2fa6329760c0900880309ae09d79533a87d0f8310426bdc418a981e9521922aa22134004fa6b93da7a8a90000566306b0f8d70c80830001100a95560c0454b824, 0xf86466329c17c2f8000152aaa9d6388a6e05483b8126ce20c844f59ed3dd414a49393667607942e646630fe32088a3198a11a52c5f00002b31a0786b1893be71ce593820c000152aa1356399154ec182680002a55580012, 0xe85d4000152aa0480a4c658e64553b671064227acf69eea0a524eb93899a4ece51413bc3e4638130085f08d46c90e0ba3d2c43f0e5bd14bc2f80048d91c9a87e00002aa9caa81258ed9c419089eb3da7ba8294927272cef, 0x42e4209d8491053d4e1cf69ee2ac0004419e0540901456272ddebaf72090e5f8bc1072fa71a172113ae4e4e41413be194638268a846d118b26c455ba2156000059b1362002491e63620027789f9c868c000152aa049efbaf, 0x37a6c5ce3da5506fc0001d3726f40004d17c33c0a955025318ba88321068e3187c11b00855960376769ce3ca5502ac00071720ef8c99bb0001345f0ab19e054aa81202931a3186b0f9024468fe5388d80f0b8114ebdb820e, 0x21068c2680002a554093af3e21d1b49cc0002f86781202931a3187c11b009219bf75ee44f8a1e7047200007c98d0123188d8121ac678152aa85c844139eb3da7ba829493ae4e26693b364504ec8641e5155118b27cd2c8d6, 0x9e73d67b4ee8c73b06ec654a9190a64689cb3bd1001b3c4554093af2eae44f8ab10e8434d801143c5807ba9f106534558243902ac000e721c909c19c8000056633fa320d7055800940cb04180002a134678be156720e6083, 0x6033d92a4642982ad639917be0783b88a04ae51919da10c811d604d0001c4c9c9b9383ba4e8899f23dcaacee8c62192a4ef3dacba6b08600136669cf39eb3d9490c51eeae07b8000f4532320f70001340a8849c72726ccd3, 0x1fc8d8121d64da128b9ab61ee000268b598c2140a955024f7df10741713a1bf4631560005a8152aa0496399154ef89834e89dd18c4300002a5540901409a78a770848c738d1049c9b339669cec9de36e798791ba1d67ac65, 0x9a2d40a812a02732744ee8c61340004498c134a30b502a5540901410c2ac088f79d0fee0440f9f94042fd15830090b516c24c190c6ab72ac4c499c8c9c83c0422b460019000044022054aa81202931a3187c81305277402, 0x2531a3187c9dcc1846864062218453ca6e0548320000e2ef94e08910c00153ac702a554094639dcd9c5ac090c87c1b82d2056190002a758e054aa8126ce2d40a2d16cc0943200002a190268be9dc8823184d000110320cf, 0x9de376329ac4a869e344643682a5d78860001340a9550240516399154e190431e29dc2111001b9c72726cce59a73b2778dd7beefe328254bc0c67429f0c80000a955024c19b3cef13f39671c9c10c0015399158e1340a955, 0x190000059312620026a9672620013c8c8190002503351f6000430152aa190e60cf600134090fb0320c87b80010c054aa86439833d8004d0240507da06032094558000c81340c015024052770848c738e75c9c9b339669cec, 0x29319fd0d41ee044cd87704a6655a1d4048c46060c71ee0026ccd39e73d67b4ec09b2f05b08602a554321cc19ec0010812029318549381e2fe8088f704666e184370ee228129991da1315a1cb1f7179c10511904d098a9b, 0x3b227d033001f4e406400010c13410cbc02a554090ab336320ccca33a85b9c10c80003dc6404d9782d8430152aa190e60cf6000840901406866ce487704aad0188587e2320000c809b2f05b08602a554321cc19ec0010812, 0x5500adce2e40623dc000c88122183204d024051c821e0623e867ae20b6b916913b2660006406b02a4227acf69eea0a5249c9d718c26821028370da0a03523dc000860c8134108152aa0480a0c816a862779a99cb2728c4e3, 0x3202345001129af287b80003a1c5974bc466084a68148126a4eca397b4534002883d85340004d978320358152113d67b4f75052924e0b693b3ad330b58121f2318860c85540a4c61ee4cce59da40ca706788d1406fd1cbda, 0x1901ac7b8ab068191e119909a000268c802a1ac320861ee73054c140b055467b00024050ea2067041dc1280f568190000c80f81ae3188609b2f00a9550293185a9089eb3da7ba829492705b0f70e81dc4502526672ced019, 0x861dd63874022ad0121530c8666631460060099c49315294e80a5417f0c9a322a3114466c9f33633b06f0796d63585208e10c2ac004a0666218000152aa049b3ac709a05035c0915281dd8b84276190000152aa04826886, 0x2aa04909a5e1f6090c50824ce600320008d1190548030001107c0770e805026c93086054aa81298c665b3ac7022ad01200200654ca3064156fea0790e4a82fe1934645462219cd927134c010000883e0090152aad9c0a04d, 0x9c688275c9c9b339669cec1b63743ac656033a0d625434f0c9fe80303035c870fe0c8b1cc89a677e979d12ea53e0bc010009a73cc450770e80502684302a554094c6722b88b006432004471b23454206888640013b045015, 0x358950d38037a2060473003ac35c870fe762824249c31900000a955024b1d53b671560000a04d926054aa9e29dc21231ce39d72713349d9b2f4669cec4a83763282f00005026c93086054aa8120e83e0011e29dc2123181b, 0x9b24cd61a70313a0094c68043f87b92683081d1b26d0300002204d024050b512633063493000028134218121aeec5048493863dc003fe8668a86d8009b334e79cf59ed3dc7749d0040bc5581409b24c218152aa04a32ce8, 0x194000558152aa049d8aa8276db04300019136669cf39eb3da7b8ee93a008178ab028136498152ab0c9febd111ac00eb0db21c0604322a824084d48180013640a95502516288a27194f88431f310c0013c8ca19400022014, 0x9eb3da7bcec0f328a71ceb0040bc5581409b24c0a955025318640184a8bb280cbc0425ca184377f489e2188640e8260fc5e0928689a0ca3861941a16172254d0f018000435541d611a52c650ca000074650ca0006e4ba3a2, 0x426a4650000880566ccd30304e2514e39d605026ce59cd3b07749d0040bc55c93086554094c64a8bb280886978084b91ea40f0c1fd24483e89e1f44349263d0d46c9fab20643d46d6340640009b83d46400008936669cf3, 0x1911a1e888d6007586513324c58a0c0fc40e6e936bb346c4d201018001251051340001105581409a10c094c610c81e0c41f330625fd0345c5008b541731b4547a8241ee4cc004d8448f907b8000963d47a8009b86847a800, 0x9c63a5414da9d53dd3e8c8978084b91ea1945ba183fa6ce89dae43e8873fca9a493a68a079c6d3e69a63612124e585e995b030000220120294067e126830320000440040bc5581409b24c0a95502531a4ecd91dd34c0c138, 0x9b025038861530502c0212aa33ceb49398c1f2020ab0870c113a281e71692b4ff9fa6a2514e55960ae71ce656cb21561330001100a04d40e04a634024da8d893000088008178ab028136498152aa04a6301893928e8c4a4, 0x40000c0150d60081781409b02503886153050aa8cf60124e6307c80918c090212665a4f42278786b51748a25a6dc1dc9b9c73944e4a34385b8f83840760000a04d92610e4e4e59ccb299f03b0760000c0150d600817814, 0x9c73ac1d80015605026c931940865e0023b4750e584302a554094c63ac0648db9240f0260fa543130c1fd2279c40d221bf1434584178003a872c18aef0300000a04d926054aa80205e2ac0c07c81281c430cf3ac4986503b, 0x10c1366301440f07cc4c93978084654094a90c113c437f41240a910156008ed1d4086048968310a2e459d08d06878060a655d4b61a294f220000011d439605026843024bbd723910684b40001409b24c6501519e0bc4219d, 0x860080c4931940865e01298ce44f102f2202184688e21a81e31c653bb0c0b941883e89cf543e88691124a1a0620bc000218601340a19819e10c0908d06806e32ae226eaa4188517271b17512d062000259c425a000178cf, 0x21c3f8c806455a0c400044030008ed1d43961340a955024052632c7322a9c55be260a78a770da114f1a31a074409520f8d464748e340491048113e86505e0000101409a10c0a95502406017ac7156efcf10180000ec0a04d, 0x94a0900003105e060011d43960502684302a554094c6236c010301977e1dca3011568fc41203b0000bc0c0023a872c0a04d926054094c69dc2123181b9c68806449c4a93a26cce5a470c9fe8038d1192733914a6878b00db, 0x480000101409b24c0acea9df38e72c9c0300002201409a10c094c6004060178243c42140c8cf11d404010000880bc0c0023a872c0a04d92610c0a9550240c41d8cfa02e444321e5de81db382481254e744ea4a8318af075, 0x60c008000152aa062318249dcb1cc8aa717cc180c00000405026c9302a554094c68c61f204cee80481c93236550759071bf0480000101598c0603ec0f0484203a0dc3460600000216a05026c9302b3f1fdc094313bcc44e5, 0x62000010129d60924e19158f0120129c41e0bc0004b3560900019158eac43a1ff0300015399158e5567730602a000012330240000a01202a55426c930042d40c4bc194860854638132727720716c2807d1d6272e4963aa7, 0x3e0c4004d99392914149ba2738c0fca31d33dd3ecda3a0b34eb93ea3d1c40f800004048c8aa752e99163b06196a0a524eb9380925f02f0632fdd817821c35c17800024b1c18bb092643a1c0310013667624341f0e0ed84c, 0x76001cc9785700c40019154f18c0a9023920d563b061960be7bcf69eb3ce6983128610a1c29c13c0bc000120053665199154f18c0a9023920d54ba6458ec1865bb06cc7d0f8176570c425f85f0c02065f43145214a23895, 0x54e64563c0783c92d0b8cc42717ced8513e0da0320005162a028800096694268000880480119154f18c0a9023920d54ba6458ec186582f42f40dfd4110493ae4dca49caa0a51cf71d29f418bb06cc7d0bb2b886417d14c31, 0x6ccef8ea03b00000822012322a9e318152047241aa974c88b563b061960ec3b88a0d8ae21884d69647272c9c947292718e950534e7ba7d0c821a010a86d0838a005a5760ec00049182aec540000b2aeca00c16d021800012, 0x6cc7d055800024008224087f6a9e3181532240963b0698e5912185f97f2f8124eb93729271ce55042f251cf71283a53e8280c9454430005024883200000464553c6302a408e4ac760c32c0c03552e9901dcc7060590a186c, 0x872aee4e25328129271b8462134c530518be2d40001200464553c6302a409169c958ec1865818076fee0408610b03d4ba174c82ae1884d0a4ae97511c0b53955dc9c596502524e3620da2698cc0a317c1d8000be50c362b8, 0x480104493928c74ca45053dd3ecd39c664553c6302a408e488552e9901d940708c405305118317e03a5317c00009002322a9e3181520472442a974c80ed16ac760c32c0c3fb81103c55c3109a1495d2ea2381802d4e5, 0x5053dd3e82f8045e1db10c16b1c41780051aa310e8b500000822012862a9e3181532240963b061967244284d52e1495d11c9cb272518e9948a0a7ba7d9b4061750b54c88b43043917caec2d41e150165073fa1147dc1782f, 0x3920be638862c80d4a186c52e99055bb005e00001012322a9e3181520472563b0619606042a974c80bca186c156ec0178000041100919154f18c0a9023922154b83b58ec1865818862134292ba5d4471564e593928e520e9, 0x8110491bc0a8328f928c27076002630ba80c80d19cc707659121c0510c8ea0c9b548109c1d8007ff01a05c1a48094a15086000ffe034be4a86b2054c080a8ea05c1a48094a1503b000008090188c60555399158ec18810cb, 0x4068cc1d88680afec5abfd17d06e1523b8170692883b0009060d427476942060be0010145aa3a83490120c2a16a001fdc058326d52042716a0026323397d31e5fa43980590d64084708de120860013185d2034670181dbfb, 0x819410644f318334c6545c9b33f2519810760022e45d1c2328001645ff3291a8c814c446720c8001172660c80009d1388570ae000fc81854e64563b0539684d9e1e030ebe9b30ff0773d45acf6076001429aa16a002630ba, 0x1b49f5d5847182605ffc1e7f68e07d000940dd46d0000052710a4e5558470640cc0004fe398c80000080946302a0be841e23f21e00c2a7322b1e639640761dc4506c04acf1839cb3b48114b3404c80c02bb687940a1f8bff, 0x27180880008c605417d083c47e40c2a7322b1c7d30507472cc3b3c1fc0002201207718c17d0802a7883c01854e64563877114cf183b68396769022f86803324dca49c603a72a829a7368534a3a313dc289d08c059874a63, 0x9eacc53192a2f3011149330008ccbc0432c90e663860804498000021fd0e63181505f420f11f954e64563b0504c3e94b2641f40000146302a0be841e23f21e15399158e3f932122426c154b0251fc00183a982204880002b, 0x48fc8eb60a78109a9533855da00eb0000081dc6302a0be841e23f21e00c2a7322b1c7f4318721347d1cb426cf0910774c81481d12626729083ceb9390e1330249b29edfecec6de6087d000004a0a69cf79b33da4e518, 0x3927e43c0771140ed9e3073967686629668126e524e34c939669b689474602880e14c59931bab8bf40cc0d011f4000128268720ec000128c6b1cc8aa702a060179e2a100ec7d1461d60bc000121d61dd5c33c0640ce010eb, 0x4110091f90f00bc2a8eb3928b4a30fa60a72d09b3c2449901d1878723fa69cec20f0e0bfc077f431cc4c604daec5345038c23e80004402461ce5cd913d27251d18870cc4b326374740cc0d011fc000010440240bc2aa2d, 0x9473dc74a7d29b41203bfa3124e400012396a4818833804534001e0272a0a69cf79b33da4e4f5936e649fbfa0954114a9390000f5b193f00129083c9c9b3396764e68705fe81934272000650fe3124d00043586d24c7f000, 0xa0926e524077f503e72a829474627b8e93029f46093f1c25589c8000e336a8d40a0d68ccf21562c90c66395b45251a2d86a2ac000352610d400208c5745256c004fc3b208e1d46146a558000443b472c9c8cc93729272a82, 0x825840004402472cfc87819926e524e550528e7bb011d29f4ab01929a0cdde94d000048a35042ac5846395600039d8e96100039d8c1560000482202f1f4581cd1da6726bdce2a8780811c89cb3f24e5deb660661dd5c0cc, 0x9eb2727b4d902d3b1ff879154364a68000247e83a2b153c51a821567f4c04872829e72927ac9c9ed3640b4ec7fe1e4550d92720003c02f1f45819cb9a35e769c8b9c550811e013929a1dc1d161a0901dfd1891f40000ca9e, 0x2725355dacb3c0da1490432f0559fd11142f17e1c2091f4000090023f4435ce1da67251a821267f503c8714d50534e7bcd99ed27251d189eb26cb31814c6e65ce9569270c914c5a8ac1a8a680007ad68ab0003f41d279ca4, 0x30b18237c7230854203cec4a627a1c1500009d8c315000012ca814d0000480104324c5e218bfa80494c3043842101114c3e45f12626a45272000012641a44440001205e1e0fc8fa5621d0869303f41a01d39c672768f7157, 0x638126510af80f07a4e4a35281be520e08c134e3a8954a607ca6800096708b300002455dc904909501e0b41e3ec1bdcfc6025a9363c162000048ab93b2a0e4a0f0492a0000220124260bd8819c2a1079368492c20003786e, 0x240094b8523e87c15c3100c084c6649b94939669ca32ed2fe5f22986511e8181f12a2956e01f00002c528a5000008090fa3c42148882f2725504a2b85c450d099f43c10c54a8522aeb617551f29a584b01502c4aa0b33c0, 0x94538e75d00466b78a68009aeb387d0000880489cbbd3760cc528000243e8f108529a07c0c8320670080f8000880487d1e210a444179bb2c07e82abbd75e8b455c3103e6888d87711484d5c3104965015d8490b49b40f800, 0xa3464d91955180cf02c0340b00003881d814cba8d1939b33b03ccd39e73d67b4f79f128a71c63524b195c3e041e9ec605086185c0710fa29b3183587c9f500a30c1416c1b42c2e15a2160004d99d81e669cf39eb3da7bcf8, 0x42e0840004b4660840a06b8126a4eca399274602c0140001c40ebe01130287749d65d468c9c634662da6311f4961603d08d728cf2821559dcf68400380f8c1cb705800135d6f87c0000743888923e8cc0a0258142d9f032e, 0x412e6e19a2a0280003881d7c081c35a1716d0d4c486b0012541733416c0003881d09481df043813c824e306b00002c3988850534e7bcd99ed2727ace30424044c89b1fe0042c0000e33664e4e3112d9dc83921382789a438, 0xe60ac09c6063b030df2184a80845550120026a630010420013c8b70420000e80b0e346844b2e7c118c46b230e664c443382b8c30401d61f00502c4f394865e7ac9c6cee41c90219ec9ec9a4ec9eeff61903442e1e435c5f, 0x870e6e1983408681d1511e5a318204ac84b614a2d0210001c5973c06d02002c00001607438be01121d8398886dcf1e8b970670dc010a9e06a0d0cbb67a068600482100002c73cf39eb3da7bca4939366760799f139675d00, 0xe6e48c9b909e729010cf59393da6ccf79d83ecc520916d0e01a4fa04a35c358000161c40eca4939366760799e73d67b4f71dd274398880ec225f0021a34cb99c30c32e5c040367720161e55034309ec7d98a2928245b3ce, 0xe207405c637c02259751a326235918880e6ce00a1af0280000e871016051973e08c623591873110570448f8326d9dc85030d734e6c89e9390e27189c0280000581d0e2050448f88c6571b3d0311a759973e061820191888, 0x3f420658f6600c18b00a51281ac160730d60003880b03a1cc443e0112cb8c9bca7342028407a6181cc0001242718e840cb60c5807b3673ac0bc0a36e3e0dc14f11005604cabb9209301e0b1f6378935cfbc18f03d435800, 0x1f81d8004919a923cd00fd6841cc00071a2f46968b6e2ba1ac004ee2aa1604520678e16000155232f282c0000240be3181f197421830f6600d9cb00a50d62168202c80efe83b88a03a4a4c49bb03e0000e85803a00017c63, 0x2c0160428763dc55d4f0760000480146303f3b8aab70596c018316005e3d85285810a1ac0cb38376d9ceb3920ec1244118953cb49fd10842f17c532079c739218c38238149082c88088a43b00080f058fb1bc73ef047a873, 0x79ad59751952063f1c992d134000090190640ce01089000048f715753c2000000f43c548a013b6741e80000f3c53ba840700ec0000902f8c607caacee60c3d98016014a160428763e0db94d01403e0000946303f3b8aab06, 0x67232c5c20678e07c0002f03e1e84009a1340004d1f116e2680001f1123e10f02f8c6ac4aa0dc4384e4889bb16e0000101f01e2246a9e005e1e90f463674aa1021d653c5546587056a445e00a5376124a1c0782d0c4fb052]
private def sub_c_0_4 : List Nat := [0xa0642a4e4d99d820c260c0000048a308503e044178b72aa32d9c8b7000048a308503e0450f0b72aa32c380b80000080f95d0220bd801d61347819c2b440c0ec5b800024ce95b1571340000902f8c607d0f00f0ec26842858, 0x8c01b8710002ab41203c1121540e4e4d99d83ecc50f60000482484a83d180378f50001100900217007c088b72c0408aa9d66005184295d05e4e41da0672941203bfa0bc1661cab60beb2ca03bd6182e909c1161230071000, 0x2c0408aa9d6600bd4a30852ba0bc880f578d41203bfa0da166302b40dc7d13691b17484c7b3101ec000010440242e00f81116e580811553acc017a94610a574178e25687d0f011b56c84c883101eae62820f680e2e836a6d, 0x220be3188516f3ba843390aa5805b800024008a308503e5740882f8c62e05b960204555801d61c43d95b1e0280ad18813907684d0321c5eef086450425cfe9e832a0bc30048c342b71c9308b70001100900217007c088b7, 0x1f65387e8000048a47d8001c541004009a063d8000120894047100000531c5b8000040be3181f0225745b8b8112300aab003ac360f009a43c5814b81f0002255aa8f196581801d6670268f00c00013ba842b51700000901f, 0x2b6000b14e62ce00272c9c9c65880015c5fe584001479a73664e4e32b8000a80542b6001414a4938344a8000868ffd1312d0002b4deaac62ecfe8f91f00002c568ad001348568ad0011662b45a4c240c001647fb0da194ca, 0x938344b80000405a8b50001dcf20b50001dd272718ee0005a81016e040000b64a32dc0006896c0009f81002000135541c924eca20100200005a64e96a0012727196900118c3a0dc56207c5b9648e225496c3321c56cb0967, 0x3e2dcb20113e2ac43a2f001ed9821c9355b18c6e21c3f4435848940503d81a868739410ed0fda0640c8f95ba223ed3116a8de1911292d17c47c0001217c2f8004127fd02c5f23b8362f8001700c8190004f59ed3dd414a4, 0x3e2dcb24938c61d06e2b13e2872820281fa3da819812dc5ccb3a322c2ffc0b17400051c0b0160013da7a9479a73664e4e328e000b517273c5cc004f79ed3d4a3cd39b327271972000740adcd993938cb50009409dcad800, 0x30a0000904477a608001742005d000162004400800002e03fcba00003e2dcb246302203cf890d0e8ac4fd2f06cc8706e49308647cf1068738769e3974524780b3abb2dc5d41c9812f847c000128105f00016c2f85d4001e2, 0x3307e4361cb6cccf0c399800047e31cee03e2dcb25080d8788fc81101eab578160074e6a498433b4a48f01672dc6349f98132e660000129f865c0019327e4fc0049b938344c980030cbacc68004c74606898600090e49982, 0x6600f97416e5923181101e2283b8252b466455a921965280a3ca028000cc01f2e847c5b96402203ca18ab3042ac0001f16e5901288a8c60440795560cdc0b01f00b0a680a19900007cba11f16e5923181101e78a844ee, 0x2166840019803e5d05b96402203c558cb6dcc18eb2063e87c0b01bb6e124c21acb5245690982153c66cce838092e48d00002b8674ce80092ac0cce80028f3e8cd800332084108009a73664e4e3332000a52c62b40027194a, 0x2203cd01556dcc18eb2066ce7c0b01bb342dc0219a553c04c158a98beb886b857412600548002e435c6b80005644054c5c070125c90a900007c5b9640867b909b920ce81d04c5f34a000d18670ce0026cc9c9c668c00199, 0x1520000f97416e5900880f330050548ab2aa139033672c0680d33be1fb24c0a00034a428d3000938344d28002e0420d00000282a4cc01f2e82dcb201101e2ac65b6e60c818fa16077c10c4e292156000cc01f2e847c5b964, 0xee59db31aa0000500f97402203d831c91960a01a8f63520000f97416e5923181101e555833672c14102c03515265d21c5c1fa69a818ab8be8c8cc267104600d40002b6628cc0002b73664e4e32b600009412156000093fb, 0x2e847c108cb0503307b1cb06ae681080002207cba00f6cf411831a88c740cd58350463b010a32198585ffc0c0588d4450b67947b810800294330660002d43b07600016e590cb8ab8b917d191984ce208c01ab000044079f4, 0x7cd49600421905b96423e5d0c281402203c1a0351fa2a4be197a2b170141d66cf40e2f8d3104e48d58001d834c698009b52924e0d11d80000f8b72c85d0d511f30a0500880f0423f6820346cee4465821000050d401f, 0x2e86a4b002135a050d418502203ceb36736f4107ed031a665c1190315ebf95611a6651c4a08d30006e4a0941001460689b90005c08d11a000008578af0011722f8d3104e48698003e81dd0330972061cdb800396271c81ad, 0x7940a07b1812dc6a86601400007c5b96423e5d0c281402203cd41a92c0084321ab35a34c658287227e5cd3ff819410ed0fd73940d54093206f022f8af40ed98c107710cbf87daac2351c4108002a024c4980003e2dcb211f, 0x9320860000085d02100118c0f8b72c847cba0213c5422771f90280c0430d31382f0c10140005800880f5dec14128d30006a86633c396218004630433ba841e203e2dcb211f2e86140a011722e6a821da3963f5ce2a8, 0x24648c001b935c6b4000f6396ac4c291f35465cd49ab0006a1761a90013ae719a8000080cb997000529ad997000ac44e0bc30447c001cb562044079f96781dcc3b66728084431002d6860698f6000618698d300135d728d3, 0x1a7895881402203db38cb04eebca19ba000860d71ae000048011ae35c00115a5435c000d5bfd97e950549ad00004a5f1ab000084d780d01a0000a0f61966ac430bc1ec000e58212006bc4e0bc4c0f08d696b2462f00016c, 0x285ad0c1ba042218801af2466e8000144305ac7b01101e6f8f88746cd24c219ba3740000a2182d63d8c29ba0be10cc11be000a48ba9aa3740000a2b11ec034c291f3546b4d71ba2d66f8ad1820863d80014a6346f8000f6, 0x2444889000022710d69ae01ed98e13df3e2620139cc0005b0c4188000710d69ae0873a8ba9c604e724000127c4718001be48724ce11c4000049d81c2000044108862006bcd693537cc80df800372764df0002d84d49a800, 0x2ae55c001722d4eb0dd00028e194328002b66646e8dd00058a77912000050088f63746fce61aa39c4482f8433843d8002922253a0711120006fcd50110e80946611239c0000a0f637e6e8089c93981d03b82575e448e6000, 0x10c034df8bc0c20007b155028044079cc10847ce23670c26802182539cdec30800024738e70000be5e1d81ce0005540880f224d9ce31e29dc3752a4e877f192340032c07e9d7a2d086ec5710d7060824329ba2ae73000012, 0x1525f0bb237247080ab85a092a59cc3c6426980161cc058000d69ab9806b0be46546e6fce04202ae04c24914398000b625f380000a81c037e000c31232460026bae82460012a4e82463d80016b43048c5e0000283d8aa861, 0x40754ea80030ce8cea80045a0b00a01101e2a4be1ce2d61f54bd083c4b900f05a5c474c000bc1ec4d4e31d10009510c1ce39e000e30e21967380016b9d009ce31cc0000500880f042218ba10035e034d69352dc8b45e0f6, 0x3b032e841de102c8c452cf64072de3bd036274c000c88a43ecef00002203c0a1d39d0a5cf101e058744d722d09c1e1720eb5c4190ec182082770c006f3b0000090444da770001f9066180eab3c2c675cec00034acc4eb800, 0x2eb11a6586016e798f4800025008f30003c22784f0009a72924e0d13c200065afe5625eda59e35c8104ee39207277c001700841080002c02203cdd9d4396d997f0773b0000b81132260001601402203ce89ae3a73a14b9e2, 0x3d66ecf636e3e87c14f370052c2c6f029000379da0de0000440788a03adc0f81405a2a54209ec00072d032fe0ee7ac001ea3b472de508a59eca8f500078e2283bbca6b26f4f5000528108ef9d78643ec6dc429ba27a904cd, 0x3da75e1b1ef196554f4a173eae44f48001d87dcfa8000ee7d15601101edb8f14ee3d47bc001707327b4001d32c00b03081402319089c683bc94d560ad3b07a4f50293c484d7f1f40eec24f6000558a501601101e7a8f1300, 0x376608199f8000c000880f032a69710de3e1425b82cf3ee001801cb4266ec6f29d616b3cf91197802d99e98906d0bcfa8003beab014afe4267bc002ac058050aa9df3b077c001d315aab0f61600581840a01101e7d03bb66, 0x2a07844388700004407bbf6ce788fa8000247b0f60009808de614083d8000e99df1902bc7dc718ea7a6901df0005b1571e90007b0e996005804407aac15a7a4ef9ef108c01b39a03ea7dcfc178656229b81f0306c5cef800, 0x2c032cfa8113c42128446442e069560ad3d4068004681082a4b00872dc0440a02c3983222981a8a4248578b24c502e37c3c3ee8953097a3cc7ec210e03b0068001a51c0380000e763c7ec002832f45e80043c860920fb800, 0x1e7d5b39603f48b4bd14ca11190cb00028e530a60005c4b91d7bb10825e80002c0280440d0b24a8860e301a0006e4cb0b200074cb00110280b0e61df3566b6050d33d832c0d3003ac609043923b8548f703953c0680002c, 0x587300793b5508114f36808274c0001a022050161cf39803ccb0cb3a6581c89e23be658001df5c4ebcbd13b408e114f0413be000f890d2a8e09723b108277c0002c022050e61cf0346586580f45aa5cbd1e203c74c00011, 0x8ec3f18fa9236025cf039333a6f0250004f2a204b897000a0cbf17e00004a0b9fb0000440a02c39803d4b9603ee7c4868742a8b91b30417247701c9f70000440a02c39803d4b9605c47e0e9ae4082e48ee0393ee00008814, 0x1e771b4039596d004b800034050cb1123ee7883c0110587300784a5c4e68fc1da396e70662a8408781b42950821280001a028658891f73c41e0fc8110587300790d0e8ac57239c6cc7b81c0392f87ecee38749c5f82084a, 0x2fc6b6190fb160320148290005a4580b00002503597e2b46c0001694f65f8000020d61ac001f83760647e000299422320970000680a196224044161cc01e7dcf104a2c07e916ae25c825c2083a3041dc19b3c0940003c011, 0x106000cb04a1960441601439873c0d09760003d4b9601f8448d81780526f10b9ad8643ec580db19041cf79ef00066483907000570de1bc0001c595affa346f000011058050e61cf0341284b8cb60003d4b9601f865889213, 0x3b8410001e644b0ed1644c09412800012208128003fe15420cde0740ee098663ff3360a4000110280b0e79cc01e068cb11209432c4ba976005807e1b02f00a4de2173367bd080837fc098553ff034000cc8aa154000d1883, 0xa4000b10022384700001280a7bc0017e4200440a02c398184078677fd0ccbc029196128cb10d208aece99405963e5b40290006647c8f90005c8e19d3000330cb1e032c0000881405873019b9a3c474d5d90432c0002d041, 0x33a7f00015b2fe5fc0017e4200680881405873ce60612f07f0cb1fd32c0003a10d2f00a4bf210022050161cc0c00cc820d95762a8f03ff2c294cfe8002d43646c8003de12a22c44238149311f73f8000a52cc3ee00001052, 0x21c41e1b4dd89456a66ccb16e7983043a89c914fe0000048bccb000022050161cf39803cbf02932c32c4b9f536085cbc1bc0520001497e022050161cc01e6584a2923c45fcf00783f8aa10236852a67424996000e71011ee, 0x52554891f50520000d0110280b0e79cc0c203c149ad8643ecfe0db88a8a8ff4369925e05b95a80e1dcc48d93b4e49e02a80520021944536c5fd0ba5355254e1d4420ae058449fd3fc000b51727367f4001ad8643ee1e996, 0x1d63500001a0520c0089fa2c0050161cf39818407955224d9c6a1ce3c4532770dd1b238d0817e86619cff178066128338002e45a9d21fe0005806c9ad864779151b110235991acf1c6000b50d61ac000d18e31b200016014, 0x5873ce606101e350658eb762788662132fcc40d6c323f87c0a00db1f6aec64445092104c19b65b014ccea530a6000a9afd0a614c002740a614c0000f198c38fa0cc00019c0d029060044fd1600280b0e600f6ce350f114c, 0x60044fd01405873ce606101ec18658cc4265f9881ad8647f0f81401b63ed5da171910f622c361a901cc1a4624a849151b62f0624cc2d83b853034acf36614c001a34605300001281e350000670525811681a060044fd014, 0x224d9cce80002203cf88746cc53000029022050161cf3c425c299552247d5d79fa0ce000088140587300783a0e81dcc12b86780cc298000340440a02c39e730078292c07e8180670a67884b8eb052000298670525811681a, 0x3566b6600cc0000b0a6011028730078fc60c58033800022050161cc01e0a43394c1f8330b00cb60c0a40001405819cce829034044e600f3043f0b003045a33109b103e0501b32bb1141dd25ab8092168ee0cc00004407955, 0x366770540a80005c0540a800004a0f1b3000530b701101e6355c1760eed98ce8000740a4f10840a614c0002c2986081481102873c078cb0ce788425080751923408a4a7194d60cc3bcab04096015a7601d00064620440800, 0x35b0ca1b43a1f614d29c46884986900a815000033acd1500025249c1a219c001a523a14c000290340440a02c39e7300794c3040e8298fc0ce5801815545a6745405a57622ca02cb01cda01d00034a038070002d822c45800, 0x9ba2de66ccb3b8000c69755625d40003a0520440a02c39e730ec1dc31a5d5589d80005b8eb97657139d589dc0000e8148110280b0e79cc0c25e0300a833a22c8205a082aa08e9d80008dd041dc23aaa0ce8000248388e800, 0x210e48a908021000024882312fe8842179ea70e7b4f72100001d029022050161cf398184ec1dc3ae7d4189783e2ac6739d80005c018831000840f78a93cc1285bc9033ea28fa9f500004a671f50006b6190fb2ea5e0f3436, 0x966e0840000040dc1b8000740a40881405873ce606101e760aa88409cd9cb01a02102de6488b86c22c000610580440a1cc074760148842aa03db384e2c0680840b79925b8e79f52ec675b708b8ba0742488b000554eb407, 0x22c6583a0525b80d0110280b0e79cc0c203e3250860c7598016006e5a0fabfa85e5d8ce8506dd17445370308a74568af1900dc004c916f01cc4b922a4200b400035b0ca1b0fb2f10f4cb0372105a01b80030c5a0b4000, 0x11632c08aac15a7a83580035a330fa8500000dc458cb0740a40d0110280b0e79cc0c203db3b0634085c210e0191109560ad3d6a501b050a405a0f34460d61800d0003265a0b400007ad74b40002dc148579e953aa50700e0, 0x3522a5a58293e81dd8282c0005a5078290006a0010240480000581a034002489a4034000088140c20b0e61cf0520e8458cb06e068f1084a111a1298428ca6b0281de0d6204452cf64072de3bd036205000160052068421e2, 0xc2184001a51d2184002ac02806817818322090d59ad059028f60a906e32da59f40ee0e95697e0580000880f3e81ddb303a000050c881101ec18409e2114b3d901cb78ef40d88370000501782435aab00d01832204407a54, 0xd20000a19102203c659bf60d1a28406b000185560140346451681802203c35c650d232e843060d2000be2ba69622cf00695761a40004469e22c002ac028068178183226b028037196d2cfa0773aeab61909e1b61ac0016e, 0x581a4e21ad35c62054cea06e7090c82c000050178110d22c92a21838c1a4000110280bce62ac034060c880f0d20e9a58cb0d6c181bd088ca1a4000140301a4188420d61a4002ac028068178180d21ada59d72ea77054060, 0x2a011c238002d850826800004134160000280bcc88110580844310001a6b47b1352dc2a4bb0695e072c063c759e6c5e800c0005b00600c0000b0800143220bc1088626aab00888a0ee98191afe5b81a40001405e060089cc, 0x320120fb2dc25638c7594b1c834d20146a50458002e04f834800190050179910422188000d35a3d89a8bc1525f026a3724098a124c508e1a4068000d22ac348000241a43480097d2fe604089888de0ca3e4a309c34800, 0x2f104478a531ae2a0001471e23c40014a1502a00004b2e22a00014a0d61ac0004b3281ac0001405e0300880d39822cd69ab8147b06402c030644e89c40a42a23946f242480fa8310841ac21000088ee4900004ae324f48a8, 0x5066388a8000220501780c01a7306411c1513f5311f7150000091151e20000a00c0220bc069cc117028640422382a27ea573ee1080001405e0300880d39822cd69ab8147b0640183231ca3786b12a2a1081ef15412912c15, 0x5741227e88b090000223bb1160000a02f018044069cc1166b4d599101f028f60a90847ec78a4e1505b84384782a9424742a22a4809f1421760e8e1292114230133732fa7c02100051a830a10001cec589f0001cee2090000, 0x42400d59ad814310f60a901a0000880f02864417a2d0185540a84e224c18121003c4374e30d94a80de054648d000e290c88a69884946f0ca6e9129570180000a02f0183201600d0849502400c000044e621838c32c5911c, 0xa080280382300e000f08a108400006c639dc5540880f042218ba10035eff6054110280701b9f06dc9801da9606e0011680c8c62346781101edc09108a3dcdb9cc1d4410f081b8002e0d700e00034a5c00e01400003110222, 0x80e3b62f84e1161b82482b23a1380008b1424ec45800124284508000e4b80508003a136a5249c1a22480018624822c000e109c9a08e84e0006e45884e0005907e9c40900021c0db3890c80a0007fa050e20b72c80280016b, 0x11a33e190fb8631651517315702cfd25a1163183aca516217c21982116000af1d43e02845408a1620007737f150000100a1142000773d11420021d46147622c0001101b18e7715501e0ddb380c19e108d0007014050240b7, 0x2203631cee2aa03c1bb6709c6840608d19edc06c93b2a48e8dd0d900013806c639dc0304695502203c68b702a4364000201a2344000ee7b4344001851622ec001a83682c40004e04804406c639dc554078376ce6840380c, 0x1b18e7715501e0ddb384e34201c060cf04822d080bb2990c47d8d922a2563ac71a404809208b0005c97992400051ce292000013806c639dc0304695519e0440788a59edb8709d4362e688a800040384708001dcf6070800, 0x9264e4eba9606e72c270003265581b8000180440795501b18e770376ce138d088b870ff86c8aa7fa4560aa4394a2a43a8c601a0007737122a000124381b70c8c28b11b20001b8111166adfec0a420364f608a38422c00011, 0x3f204407c150464810414c074708b1ab804c4900000c19e04407b68300b2d540135764800000d01833cd5bfd8147b05488e3f2044078862e8400d79308227986222d09c22dca33ca087815db402ae364001cb064a5845800, 0x2980e8c11c2678644451da45ac1db434014e0386c8002d229c53800356ff6051ec3de0305488e19e044920aa08e310e213e870580fd04245a609d8a082480001013e27c000c339d27c000060cf01a6adfec0a3d82a447078, 0x1a2ebdce0333745ed5c29642e0a01846118f0e61d0bb18e000d4044024008ab15600012d6f1560000389f1500000809f13e000619d593e000234474648d119529924000034060cf02203cd5bfd8147b05488e0f036492210, 0x19e044079f90f0cf1b31da114da0639603227e1e53af7385ed5c50400e0a065042104558b440c15431c0016a4625a0001473945580000c19e0343c0d904203c089f96cc229b403a298cf0e59da45ac1da015014e090ab0f9, 0x42030679242ace44b022d0227e8710c701a7e59e1e00eed01569872e25fa190fb8633a0bd2bb06055cba8003aa75cb8800018490638d901a33cc88180488b4651da3aacf0eb956000e61a01501940006c8210745300680c, 0x23c3380000c24831c6780d0f03641081101e85d29956722388b022d7625d4ed340194b2c7c97f60e54c538aa8c3068c006f19c930c207506019a0b1893cc8e21cc3a92619800172308610000725d261000012842600000d9, 0x20eab0c2b40374b2c7cb68240000869e3696614000d9048030920c719e0343c0210222ed084381b70cdff1cc12a3385511e2406c50439c300434f19e0696480000203006000014a6c86000002023c4780014a6c447800199, 0x310000c98560ac0003300c24831c6c82119e044079202a04350219c2c0645c889fa080510843231a3ec21c31240000060cf01a4903c0d904204407b40596541b4150000030920c719e0343c0d9042044079208643ec6d8c8, 0x8e54808f1f71a0244b5a9b1fc5e06700001849006aac37a47867000018490638d901a198901da3106246dc337fc254671bd23c1980021020e65cc4800240768ba866018490638d90420340889f028842190fb0a63202b1bd, 0x5109e53b28b0e524542cd405d2566ba8951aa3271a6f4f49ac5626e1309b08b27f2cb3d64d1cd50e0893a89d20af52189c704400038d21240000b49a80fe1fc001da2ea1980612418e034679f986515cbf0ce1902563a91c, 0x5cb90170000e33c4128260660c8020057f48401702e00039c2b83f7060b800066018490638d90420346781101e768670fb190ab0deb3f6b21fe8f9f20ee6a8900225625f8e620586d01e6882e044000014d005c0001ec94, 0x19e0343c02102203c7d8c85580b8d8b9c550615b41e035441cc04452928a8b402e0003647d8c855808812066018490638cf01a1e0fc82102203d9f9e30ff47cf9340738781659603f4d65b43073964d053b0a3991755c049, 0x220ba194574205f8110c812b1d48e472a40478fb8913980f47f178044000d183d07a000392ab07a0003302e8ae0886c824018490638cf01a1e01081101eab08f1b106ce45ce1f75505adb4134044000110d9048030920c7, 0x1d849c1f8000443641080c19e3104f9561c40f4000220184906380d19f0c8eb82e558614a81da37ad641700001849063c32420044110d90427103345719e2563ac33932108bc1561c50d46202e0001980612418e3641080d, 0x1383215600c8c62346781101e7e43c056362ed0de8900347803b92027ebc167a076d0088001857380600d34b0340000600d1b2490638660440b87d85307a3fa2b05621c5e0f683f06c1c4068000ce1c4388000e4b2438800, 0x10c5d1ca1d4116da6021be05c0021880c8c62340681101f24c2189c044554d3084002d9c108860200880016c020040004d75400400000b02128a4e49ba27452518e9948a0a7ba7d9a6221df9011fe2644dcbc00200400431, 0x7e000060cf0f07e40880f10c5d0d793045a0b9a01e067872c45a963cc0cc1e8003dc55d4c02e0000323188d19e044078c8862ab01102e0ac6c4de81a3c00e9a01af4086701100001a0306781101e554d3084002d9c0f021, 0x80e5983234b818ab08d0718de3cc3f8005024f43880001833e3188d0f00f4078113f2d98453682980e99e1da2dc03516b076802981f8530ad17e2e5034a6e09d798108e2a4be5150cc000490da0ac000b80c10a6000f0851, 0x696ab04411a1301a5fd29b1371d5210521f70e04e9be074000c32e313a00073b8c136000b80df13000237c714c42200000c19f18c4683d298198c8baf074044b01f8571410fc80f6cc2299e1da7940a1ce0786d008829c5c, 0x338da0b019115ee45cd0423b472c9fa9b40e14a1c09d42026c001702181fc001b9326198330009b84603300001918c4683d19e1e0fc82202203ca603a6cccf0451da396da0331603222bcfc3af738ae0215040fe4fd0d966, 0x44ab0440698ea3ce390662821fc4c03a2720323188d19e7e40889b680768ababb1585dc215047f4438f6c386782703a01e6142bc3f80002451856000044ab0440698ea3ec4c03a01918c4683d19e1e0fc81101e43554204, 0xa70807d81a1102563ac72a401a85189e526254001700ce1a835000596780060cf0f07e40880f130068b0307426b7177a930a4068001da37ad644c000044ab0440698ea3ec3f8981370803f80034a4f04d8002e04e84c000, 0x1362bc638003da61c4f44933e3040013911148130d118e4324351d73db0f84d8a386b010cb09e89267c518002d93fc518002d8aa84d800a401a94989e0d40003f83a2720323188d07a33c3c0222dd2940880f3c0b2db400e, 0x12c3f07e000434f1b3f1b20d81b00030c5e46c80019c2223ad110cccfdac9da6804fcb30660006144c34019c0004a87f0744e40646311a33cfc82214631cc289868031c000773ae7b5fd4041f70fa21996a4098460aad, 0xfc000445209fb1d6390fb44b0185f07e000c294d82a0540001d00c8c6234679f90444e43f89518e1983b9d73dafea020fb87d10e3a99606cd00de95767eaec3f0dfa3e2b28230a2ee3049083600012c6d0df001370cd0da, 0x3de8240d0001101a9308c98e41900000c19eab00d0ce0340001d03616e5904e0430220323188d07a710320cf3f20880787755a1a0578420541f95607f0540003fbb467e1fc000dfa3e4803f8001101f84d8fba23019128be, 0x6d6f29678010000e84404d1a03cdb586914637ddb04d00012c1d03a000e5de28da0740000102a06c001462000540001100c8c62346781101e1e01e83a06c2dcb21c40860a80d088234190334755963ee88b683568965f856, 0x38c5d0549ae35a5f11bc1947c068d7a2d1a8218b717601e2100e36ea2a9814b0260b4c4491a1008eff81124c03800009427044000094250340000680c19e04407c6311a0880d15534c21000b6703c5d01b03a09aed0d89bd, 0x742a467900038388121ab97e0a40c01138c554be00f1571945508da2a1a0140770f6cf01983d0005a46283a0005a45001c000034060110023104f8b238c0701e88d06d194008001d8784478360000440600113e034590c4, 0x338580068000021c03c08a0e81ddb434432209183c0a14e0300000f0220306780d0020708003a1525f0e30e22aa090d5cbf46f0651f03d4a3230110aaa2b09129a388c4234ca9f909a58ca10010000487b84d00003006801, 0x1188f8a104d01e000008cb0e01e05497c1c46440c0243572fc14a370d102a0c88a0ee8f928b6860ecf2461ee4084dccab4001e3e4078002d403c07800940f78078000021c0fc80c6cc1a1589cb4265f99e3fd3c0091a3b91, 0x6120f40001940c09432000022878b029707a000011553acc000fcc72c80bc089e0670ad1030250220002201205f18d5b33a0724660434a2202fc0880000232c068703f22a4be0e201e0923181b3ba6b4bf82946ee0834419, 0x196445a390d286e41de81906619800002088048f01f40ee0f40fcc72c80bd801d60c8c259d21330e5494f2fa618e401c82b132d298231c0cc198002831d01980000203f31cb202f2aac001e95d4c80c0323383761dcfa187, 0x9dd4219c8552c01980001f05f18c1e9e29dd4205c3390600f40001f07a878b003052e0f40000207a07e6396405e198348cb6001919c03d000008092b5222d10ae8742a810c2fbb00d2000010440240f40fcc72c80bcf0066, 0xc64c83506300135d6206a0009c831863000008220128c60bc3321e2c0408aab063acc000f83007b31cb204304a17d033bd7f6e5011d04054c40a02b60b71822e06d0d200001206426bdc6412e054f41952fc1220a8001e2, 0x7a334e7612ba073cc3ca7d6953dc373ac8b8628348000040480fcc72c92f831bfb4872fc318000041100903d43d18c178662c0408aa9f40ee07e6396423661db4d04426758181e056c08c880b60db1803714582ed288524f, 0x9f817d21c5c568bd8fa0639b33948d8ba9a73b27321375e42d8845f3141a40000208804a3182f0cc878b01022aac18eb3005ea07c1803d98e59034ab40ee7d0f0206236ad909987620da68206317445dded184872766cce5, 0x241a63182f0cc878b01022aac18eb30003e0c01ecc72c81dcfa1e00c68715b11742661e8c3106d2ef66cce5a0934e7612b216d283745c8be6283480002400a3182f0cc878b01022aac198001f0600f6639640d20d01abfb, 0x404a3182f0cc0f40fcc72c8878b0030204555801d660c1a45d06356810c1285f40cfec1a823054f0988504280ad82dc5c8c01b4150000041100946305e1990f1602045558001f06131cb206956810c2fbbd0d200001044, 0x5e2e9324be0c6ad0f00697f690e5f86300118c178660540441e835046ce5a98cb2a47b8eb30c56c4403480000404a3182f0cc0a80883d03f31cb20250befec1a82367232ceb2066707d0f03096a6ad909952220c3031800, 0x36ece0ed206724229e503406b3f1f145c10517e81c368653291494e012000091551960a19cd1506b020048000041100906305518c1786607a07e63964022ad0f006936e32c14339a020d004808a060200000202407e63964, 0x21ac006e21c050ce5a38358113f1a4460288020000440240081546305e1981e81f98e5903180977afec218350105742c3391966dd9c206252228040000240083182a8c60bc3303d03f31cb205f4872fe5f0082ba15c049d6, 0xcaa786408814e14815461a231d4fb871054000ad98f0540015d84603e000009023225807e3443c0d1c9da04708a782081100032c0680f01203c00001074950040090000082201203f31cb202f8c60f43302a0107c558874, 0x82f008e8390b0000e597e3faff61922a1f71141e8000021d03bb440740000915805e000009022c0644152b13963f1a21432fc41dfec323fa3ed154450540000090232277c4a0113e2435c13477625e0f01401f2104b081f, 0x7884700906a0a8150000020a817aa70f40e82c10d2a8d1dd8acb1f21a4209bb3840cc1500054e1e817a9e3dc29c319680f8198348002b65bc3300004018c318001dcf38318000023f1a21433c041da3aa8408a781e894]
private def sub_c_0_5 : List Nat := [0x1a1340000119603cf102a1525f07119154e090811ab11a4925f81b3ba0a51ba5383254c34a3e0d4068fb071704c14a108c09a03c001ab97e7c0bb02d0e2c49842cb5507b8398710003b9ba07100051c5a86a0005a461869, 0x77e0341796019e25d8300d00032c078090540340780000203c041cc1962a47119154e0601228f2046b4f10291d66781800f00003c6584d15238a3299154e090469ab0f12fc14868114da1839ee4086e9a00f901e00047009, 0x1e034f136754e1e8179c611c545801d6010026610cc0550c87d8b01904c585acf1e8c30f59ee1aace8f002a000004079c601a238f136754e0d58002f1f87580482933a250199041aa0a8f002a0005287d02a00003ce3009, 0x1285e0de2177fc20c340f811203c0000101e7180480d3c42381ab6760054417aa71f80a82697e420250f79780d0798068002b65b434000002a9c3d02f600759fec321f62c064131616b3c7a30c3d67b86ab3a3c013400001, 0x6670815000002a9c1780d0105ac078742a80a8dd9c206603c0000101e43553b00196d1d659e001a020b59545622ec3d02f4205e0b0a177fd0cc3404a100674820630f819815000002a9c3d02f01a020b58581f832cbf210, 0x12e198c8818048a3c758730601e4000200e61cc0014a6aa1cc00001672154b0066000004079e212e1c007800002a9c1780d0105ac0782a0c65504a15a2ce41c1e80f0010c9fe96b0865e0fe4361b685c318001f86ec3a154, 0x1a020b580f0f2408b019105416065b0036010cbc0632fc840de2177fd0cc4184a0ee0cd9c00f0000040780d0105ac3c9023225801507c0b04355895468e5e0f02cb2c2da10b8411f274c2c0000025009db470f8000009e2, 0x379324068000242140e0000024c0380663f22ccc887760a0340000d01803c060000020710c00801e000078cf24803006000002030381f96cc128c882460aff4bf00c000004fc870672580fd30568884cf019c68e12800001, 0x426ac048a997e5f11bc1901a1a467a3e05203c431e211a06e329dd4a69441a515044ad57923254e068fb07152cc1430077622160bc063000570c8058000004048a9018084d5cbf05290c43008352034f10d20380d0138b7, 0x7fb028319ec1520d6740230e60201796019e1e0fc922426bbd8283b018000a50630c60026babf0c60000080c0426ac430091532fc1480d19e18c980703f21e425305322034000013f21c03b83a67864419a960f20000080c, 0x5c6cc7ad040da4503c8004d01be3007e00008454809814ff4f720414e1e5cc0f1a0880e088790005a43c8790009e466879000588012da0e60000115d0960000100d01a0002580d01a0026e19201a0000080c042218d580d, 0x5de1f8078092f88dc2d4195301fd1f1ee408781cc3441f2200dd1845ce945018820340f03c8002d45c9d70820006a0d90800005283f87f00135d6107f0006ae5fc0a3d81f800021152026740237fb0283ca980fc3c501c11, 0x1765921c8b73cc1780b2963045f841000002030258210f233c041a90c61fa740a90f2000109ab0180343983a0f20d40e0341522de314bf4860a4b24c911a09d958790000040600d0f81cc5102135612d9c8702c01e65f829, 0x7045fc410000022a674009104ff6190fb8620206780c01a23da2167122000b480229a23c000010182882580d02c22d2134410a2300002010a214001621dc5a8778850000040600d1520d67400819ece4b007014408c3c84b, 0xc600000b0012809984a063e8ce002800008015080040000058006436ece0460000022a40487901812c06ce806a08c040cf144ce438160104ff61943a1f6322189f33622321b50412243558b47762bbcf02ee1f210c4c1ba, 0x128014cdccd2084b66f2be08c22002800002030068790e633c6580835225c25a8f2c0230600b799218c269fc00c6c03004d0000043c80c096034548091041cc318cf19625c0428f180c00b00b711e2326480400a5f81e9fc, 0x2ce41d8483d03200000b0040c0cc3bab408c0000082f2c04080c80000218c3c80c096034398cf196021479a92c025d80005720064198050000040600d0f21cc678cb0106a44b84b51e580460c016f326659d60c6134bf1bc, 0x2ce3ee1888200000893082000064678050c61e40600d1c405c07d041a82dcb20fd4861f40016200405c0b80019e0d4268e20e60004688e0fa1340000100a18c3c80c096034040279d05ac711a912ec000c846670e40fa077, 0x2c01c05104b02c90845b4410a058000010c61f40487e00a08e7400c01a064678790e6ce4b007014412e18c391f618219296052244000010c61f40487e00a08e7400c01a064678790e6ce4b007014412c412965625f9a2432, 0x374059540190005a8a5816000882774630180000080c01a12c3c86300a064678a20e6ce4381600fa0244109148617d4b0165630d9d7d0400a0000080c01a0646787900a1cd9c8630fa0243f0914870c87d8c83627cc11c3a, 0x106000b5082104002503d210400000805018020890971bb3b8f11553b472c0c86311420d0823a814084121de722f7cf99b10f23843e800002014aa80865405c39be50f2000b48a40e6000100630c6000774d60c600002955, 0x42090ef3913620bcb00850967cc488d64541f4001a31c8244000012c0ff41202100a5540430622478a770dd12e388718850000040280c0104484b8dd3c41f4418747287f90807d0000040280c0104486e9e22aaf0841210, 0xee59c731a100e254003fd8643ec1202100a25067924722448d0c592e68a84a000002090108052aa020890943c425dc8894000005801b7122ad04a00008617cc1091000004029553c4032770dd12e022329129d01f5fec32, 0x190090108052aa2543a2b160aa58f98430be2a44c0a10650d8f3079018e080b9a1a082880b8000482dcb20bb8643ee2ca2a2e626c180a20005c84d89b0001c97309b0007884730013000000824042014aa89152cb895a1cb, 0x34222803c596e0579151528163444a07900056cc60940007c0ea0052aa490060a16e02283c800002ff4120211280bcb00173e27d048ab402e00000bfd0480840295502e33c4b80852ec00b5891704ad0b3817000ff6190fb, 0x4805c2587905e21404112398efc461e202e00000817096ff4108052aa1e442808224efdb39e20f2001fec321f60901080519e491c8912343164b9a2a10a0000b84b7fb0c87d824042014aa9fa1222149200c0f2d9db7112, 0x8c602046cee19ee68ea0956d2684039735c41a0191e60ec0000087704aad04a800002a9c178174862a458c9300a554890791187d0f00776d23983b1da0364dc783560ec0002201268c2300016226c1e40000100a555fe821, 0xe09b488604a2556899101a0d58329619e72dca0a10000043b01716324d2188f28b028029552246863180800f17c46cee19e8e86b9fe866094ea06b4b4db8f98e16eced03580000205c58a43926014aa82f54e2ec43076, 0x3e626c6b22a12a000010760ec0026e1d20ec001dfb6705e1ac000052aa05e49a4316223e050760d6254f10dd12ee50ed01929218dcc2a802e000008a9142750fa1f012af081a88e1b012c431c212a0004537001a12c4a895, 0x7ba26c001a312e25c004a066c25c001992700580000502eff6190fb8624486407d2aa2546780312eb3c8c8160c600c000052aa25c483b461625c000052aaf146b1b612e000029121f6320120212aa389c8ce805e6c5b384b, 0x8741d8db07388ac2c4b51fa3cd38018003324b04b0002c44bc3b00002eff6190fb87a014aa87d0430c48906b0ec320f980302d0e8cb1b178a6d839c454850da2524412e26c4b00b90e02c0000b1d402c0016a13626c004a0, 0x62084c428003064c456adc6201d8000052aac2db58730e6000483b461602c0000502eff6190fb862448640210fa554359f3006f15b5bb40060000bbfd8643ee18c3d04201489024016e448407d2aa215800c80d67cc01816, 0x3dc84d9d3173c07506a8030001f402955006491800177fb0c87dc31224320120210161cc98983a3f479b3b0d096e083b0852c02418608a40cca86f03d20e02c00001600758f7213674c24f0338568118bc0260082400030e, 0x55387a05e014041120fa555801d63dcce8f02cb016355b603d14e1a06888903802c0016a2e4e841e800332424058000021f40b8052aaff6190210483ec6443122400c921d660002d679f36ce7381787a262205860b0, 0x674228a030c0e60000080b01000c3e8052aac198804b3e0a5d874e80522a4398003220358303d0000040280822400c3e9553e81ddb4b092fc0700000100a0208907d2aac000182f54e1e805b0c1148199c1f46d2c24bf00b, 0xe684c3b160236c18f804b52ead2740a92f85d91b85a150ad96580b000004399ee00a5543e80b07a070041126007580bb38674750a02cb6e0db0258a712011a0508f0ec000008052aa1f40583d038c00eb0732c0ce0ed206, 0xec32218acf36225470881000810f700b24833c0e40a048e70029551a22283e8731f6dd8709b11a02203b0000044b8398004087b80592419e00c0b80514ee60891a18700651d01c0000040187d00a554041d660002c0e03d, 0x98130000015960155a2b60ba2a44607917e44047800002ad82d17c3f62244785d264a442e8004e41742e8004f230847800024111a5089000005021ee0164906781c814091ce0052aa3456587d02e7c40f04b56c04e30816, 0xec0000592419e1f40b8052aa7b909a040390286882104822965b9c05e2044a9f46dc12c3b2ef862174890a92f53a00e000002810f700b24833dce02f4261f40b8052aa2284784b10c0c035b6e0b0448d084c8702540015b, 0x82db15408f0ec0000084b01a0148901c016490678030fa5543b0218141f8548799d0231688813c01de52a906d21d42089518c0e4379140ec00078a033cc6cc2c89500135d6988100012c068e275f3a0bd2d1276a61c2041, 0x5a209988978008204000200f21e4000ee7961e40000100a4480592419e00c3e95501a1d81787a722e68109d43b50283f39c152aa03cb6c1188203bb690ec0000084b01a0148901c0164906787d2aa1d8ea1f43e0e515a298, 0x3461e43c8000e4a843c8002f01d8108e27633a020ae40ec0010840a0fc820f79e676280c3b00000a4480e00b24833c0187d02e5543b06b04221a0507e0f22a417ce822b2943a8c6102750f8394530dc1040131e41d40036e, 0x21a1d15881803c12c3a9396d268403c385c855c0ca3a1a2b2c2e8763cc1643c8002b8b143b000002bbd4709a3c01d400001016490678030fa014aa9120ea7c4868745620600f3690968403b2965dea383c9e00d026834000, 0x7280b8d08191a30e11d09500000402a900ba1d8f30590ec0003c8170d05905b81c0164906787d00a5542588614a1ac179a16dc22983a4b2a46600c88f0000c8199e6102000008170d05905b81c016490678030fa014aa9f1, 0xb20ec000170d00143c80b24833cb20b7102e50d0c3800655447876276aa04a8d10328e83b0003b40b9cd02f12a000008170d05905b81c0161d8f0140596254e58320b01d8000010f205c3416416e02c920cf006014aa8d5, 0xf205c3416416e0700592419e1f40295501aa9c1236e8141f88a88a3ccc1ca9094032685ca3821162180e0000f205c3416416e0700592419e00c3e8052aa205ca1a18701d806aa7048671b740a0fd0444503b47479832a4b, 0x24805c340030388421c1a10765905b9392fc1e467875276aa04ab6c1a28203a8000962183583b0001e40b86886202c6787d00a5541d81c0ca68403ae20a4ba96c076a3e2200e00028e53c3b000002da5d787710cad032800, 0xa1a0b20b70387d03a9a18701302c1e6052070000010387d0ea07902e1a0b20b7016490678030fa014aab940765f89ca8e0ea0000b8682c82dc059240061f4029550385f9081398706841da960eaa9c0e00000a5543e80b, 0x6000009f121a1d1b4a104107bdb620359626826000038644b000b24833c0b8052aa448d08072c82dc261da2aee68868745c8f1c2581700005c029123430e00e1912c002c920cf006555ce0195508e86884c00000401817, 0x3a85f0078e2042218d5aef97ee711b90d02ead0f00170000800b817000529ac017000004018cf3520200580000a5543e80301633c9201c2c06440b83b722084e0c0a0fc131cd1d43b4e715436c0c68200cb690ca05813311, 0x10d2fc14a37421064ff23e1ba0592883da2b2303486a034064168715320f00e00000200c078052aa024e308660aa583b9780b0064000030122a4078052aa750e583302e64406aa738ca5843017000004018091520cce59da, 0x1c4084430241526ae5f97c46f0651f029734e50b02ef4205e02d1fe0fe944f00220b080c168000025f0549ab97e8dcf89f43e05d86aab4048168120009aeb541200002e00c0497c15203c0295532203553818048719ca1ab, 0x1e014aa817038388108863572fd1bc1947c0901690d0e820041b69420209288224063521001a09855c24b9802e0000180901e388430405ce188260000041102004000089146273466ec9720400800000080301205c0e00f, 0xa2a944112320347d83482906806cf100f2aa64406aa738c1c4432d10321818881900002c0b9e200a5540e2a707a070000010060245480835c6b41480b02e7880295560003c7108608c0908db096701dc0e000006024be0a9, 0x6024078191c4218be0a902e07046c6335c6b51b9dd0687896881b0b45003f81b000b496885a0360000580301203c0c8e210c05c0e08d8c66b8ea02403400005817006070469dd0122a6319ae35a5f11bc1947c01632816, 0x40d01b01600c0480f0323884317c15205c0e08d8c66b8d6a373ba0d03f8403c04346a8160000640d01b0f400c05817038236319ae0125f0549ad46e01632816a2b0651f2510448ca101e201e124368f200a0000080b, 0x26ace59da3a82a4be03397ebbd1bc192468f886ab43c002560b5626e0f2458090006949400900000c3080500000c02803000004078091525f005817038236319dd35c6b41a237032388430050fe1000b1e021a0cd5a005, 0x5de0599d10d4082755a2903ae02cc1017000004019cb3a8bbced1e0568a388680b02ce48070160000800b016000619d001600000c00809396768ea07e0669517780819e239c8b9c016811472903c003c0000213202c00003, 0x200ced00901e05c408b70327804610d2460380d0090000040181a01606c040cf11ce600d0000063107b01b00000401b92762580678081ec0680000500200d5b10d4082314800b304244eb96435a0640000100672ced1d4, 0x4019cb3a83127428f5445544206460046c4818202a0000080301c72cea19154ea59828810661dc128b7152590621ae5f00548980f0006e40111701c000e59d401264406aa752cc144083304a2dc5496403602400005, 0x120840700f39c055778170347881a959012000008030120840700f39c72cea032066054b00170113a0d701a3c40a8e48043ea098ee3091960540039177e32c0d00019e239c8817000004408b70660540416411c2440f015, 0x10c7686201c704078218812c82dc0f0000062386781854e6444304b0765555c078046c1db415307e11c2b01e0000540188e19e030c0878194c1d0201c00000cb701500000401991396750edaf810803c0000300272ced1d4, 0x39c72cea1e206a2388d82a534020e48320666b8021f504c771848cb0400000188609672cea19154e0618288a0ee03c6781e1525f0e30332aa5ec3dc630502368a87808ec1db405607e078000033a8a9ce584b322c143b88a, 0x640880480000a0043a07711808000086096078e71cb3b47506781711c0bcb03051140e80e1550760700000310c12ce59d439c0800d02f2c00c1828810ee0886783a2aa2103581a000004019cb3a802273ce804400000803, 0x1c08106401f03e000019cb3a85544230904c000018860967506784d08427c25155108698d001a0900885bbfa048000761e40440004901a034002503770340000180101212c4301e39c0680e00835a950e207e040708fa9d7, 0x400cc168cf08427c1d1a63400281a014044028001b90680d00043586c7641a00000200ce59d401139ce602d00000425809396768ea02404c07c65b20612580f1353794b2c1480000200c4304b01073ce604a0f8154f129e, 0x202814809396751778163c0ad886835010098b5abe02c0000080319e134212e267201cd3035000004019cb014751778093b4ad14710d016ad80b00e05a33c26b9c02c000008740ee0815a0330520000180909621814877, 0x9ab91ce5040461021792d01400033812080100002829b415087c0508000000829396750040262d6a3d5a9604389941e00000a004018160662a4408b70140a4461e056c065020211225906203c04c064004e8188a541e000, 0x9c734c530518be0f00000331aae0d301d000004018861142dc1816403af28aa86c6a61e28205360f1705301900000c0480a3a8644e580d54ec143b80f13e204128b72c805800003012768050161020c8198a90324341e0cf, 0x7871218c38058148112ea7f54100480002a00ced00901464406aa7030750e5b050ee03c6784d13e0594b01910c1084501da0801c563fa1a8698818223021e0160527fcc1db40d908e3ec1e03c00039e0ab8514140e4e4a4, 0x396750c880d54ec143b80f0140794b0810662dc54964188028000033a8644e580d54ec143b80f19e0602109f870590110b77f4204d050457002800003396768ea00901464406aa7030c143b80f19e1342109f02ca5843019, 0x450d4d0504074ad41200f000004018cf3967500e0295de0784701767208405955108041473693ae05c0000500200c149cb3a83880b0210165544201051cda4eb81e0000482234802c000018810662dc5496418803c00003, 0x118d4cf000f0000040780801472ced1d40453a0b58271520f01481e5de1181321c3c4d4d329e05680780004b10c7301e000006004e59da3a939d4d1e00ee7884235305e58177b05096088000030020286780f02e1084fc38, 0x48078000010100881e00f0002182580406610ce100a000024ed00a03c2041903304003c258860ae0c0e10040821701f0040000f827bf307c0000280101e0280f033040098040a99d072ced1d456aa3c65a1c2c0c25329e2, 0x28e59d4322a9d4b019000004050043961dc1482551c64407800006004020093b412c431c40142283a07704a0b46781c09a1084f81d00e6981d0700f06440cb681583d40500009672cea00a01e078c8aa760a0280001c, 0x3a864406aa760a0640000a396768ea2ef0320746781703813486b9c02e0000080303a02c020080453a0e60a901c90e5f9ab03a00000819396028ea2ef01e769471e06744350201c04cbe80e80003272c051d45de05c1a81c, 0x662a46246319e0102180f0147515a8b82aada40f00000200c0b8331022a4470cf3b4435ce0400380bc624630141080e8b803c0740009203c078000725a8078000170662a419081a0808e1792d03a0007610f038000079cb, 0x16994c10040000140080302e0cc548c411c33c048040b610c0780a3b475006091118084f013f2aa211b484234c01c69809000054018170662a4470cf00810c409da3a8435ce04003a07811b110186046500c00000c00817, 0x3ae02a73827612788420ae0140000180e35a0248680b0965e00507e2089509197c46e028000039262a4faa540140000080400602cb033872075c0480000200cea1cb0080280781706610c54819012020134e856aa3d0e160, 0x1012c071ad014c385e1353c4211e10ae3ae028000030020100400e35a12cb000b0124340500c2d68603f0d315232c07a1c13044c5700a00001002801010780afb3a1120e407800008e09f71e201800001801008020071ad, 0x2e00001801010029829600167300630902e32caaab50140000200100602804305016730e796077ca69848431965543e01f1c01046443d6d02b56781724acb40b8000042d00b800006010f108478e1986580c00000402003, 0x800402803014ac40401703a2181e01e39e47c4f01f19615433016062024f11ac0a06361943602236d0b8110000040b9516dc5800601f000048d101e000004040192a2db8b000c03a000008cb04ead40c8000065544236e, 0x1aa024eb8bc6d203c0000100800c0400e35a12cf10846a475de116b4302f00780921a03c000010060100400a56284c0884b01c6b40481b1784d45497c46e7002d2b43ae075e11e20140013ca8d9aec25b48bd20c9ac0e800, 0x140bc060cb2aa2c813866032154f104b10c380150c82622b58bab123e2780483131a77003060012000020050020283d02f01003c06309600759098d53c0ce84483953cad81e00c000004020030140bc0404b01c6b407b00, 0x1aa5458308401400000805006010048740ee3e0103382c0028060843ac215831400962255b2b40b402400004006004050740eece0b00201f00217c15142612c072fa56806ca017c530168060001965541d00a00000401808, 0x19e02400001006024c880d54e0201e951108020000010060100481854e034c880819655459027204a3cf10863f2cf03b9716cc020000010127c4fa00a196555a20090000100281500200c040093e27d04617635a0399c160, 0x16e0740000801200c420770180342580e01e009b484234c01c6981100000c071d73db010010b7086590010002d80097b0020000200200a0061dc4f9ad78475c078000140100bbc705e03000003010238468368ca02800008, 0x88008030c01694821307e5f41204704800033824048000392c304800001887044000008085681741000000a004050090080200180d096039cd08c5686acb007e97e17cd339403a310be05a46e70091a0403e0009c964, 0x2c81245ba4b048000040040140240080302207c6a817114211b81527945809d94018827c5497c38c0edca3980426b508020048bbc1301208e0480001204e048003fb81083c5ca374bf0903782700019c130260001c95e826, 0x1205402801006210088d503e05c453702804eca93ca024090211a6340094ea93e068070df18b8230e04482139011c0880012409412800940dc8128000080280488a7945801db947300917782503a0900000300284c4e290, 0x860740880002a5da5f8100000140088c04003000003002024050040224343a2b10300302580e024f080baef72202d470103ae02c0000800610c0e8c435a2a4be05a46e48c0b8000100240184234c01c698120000200200a, 0x3edc0453c70181084f9a6340094ea81c2ed045fd0210287088700b0000280480400200c1100b3e27d00f8841aa7c1b808a78e581542cb076d9dca021356030080a90360454721313ca601301308e048060001cec5009000, 0x24220098004fc79c09000124520080000060280200e0181d0fd3c7018000008090140100a8030100381080b3f21c19e0776dcf1db31602e2c14d7181138278e3438084030000010100280480402a00c4200b3e27d0f80d5, 0x960099cb4702cad5e12a804610a820072066043981a020f40769b10242200100000a0240080802a00c0200a01802c3c1f921a1d158818672129a38162c012d6581b56abbc1181778410a820072066043981a020f40769b1, 0x78e580fcb05426671a000c01e1e14c12205c0e40e17c02408c0a0000ceb00090000020240200a00602c09b3c0ee009e380c3f21c0430306cc75cf6c04020000028090020200a8030080280600b026cf0078773c01e0fc80d, 0xf00400000b014024fc80f00002c048010141c006000004554058000020100480a0161c0fc87801804d9e1e00ee03c013c72c0c1509b07338d0008298244050158384a7170010000080280480300202c09b3c3c01c03b802, 0x80200601000400c0080b2c07e99e1e00ee12982a13338d000301e7282182109f2440b81401c02404c0000b0120280200201804001b3c2e275cf689c13c2c8b243100c0445b82c05c04c2900600019c9981300002c0480a, 0x280080580d03200800006096050000122c004c0000d0120040500b6720480000601a0340000f014024020080180400100300202c09b526727803b991030d4d829ee00c079ca08608427c9102e05080c0900600003c05009, 0x5dcd640b000024028048040260400600800405406814006014030b72c807086a04728a602140b1271802d86e13a7ed1c9b502c000070050460540000d00a02c0480102c014000140020340480b56a0380000600603803000, 0x300980f0280280100b0080180b0030221381bc043da0440000216e5900b01102c000078140240080189c022bbc088000040040680902803c0181501c048050040162dcb201668e7819e2b15de17c2012d3ca114441b1, 0x4b269cf44c3002000b80e502e000031ab0240000900f0120100880d0260500800c01c02c0501702c00c0101500a01977ab1426cf1ca09d5307828213f7f41b80c1fb8726d51c80f0005c0950180000580a01001804c17017, 0x40040b1e60020000080f0bc0040000101e1800100000205401439002000020110140200701601e04c0800c0160040480d00c0500180202a0480285f3cc178f2842a0801c81c070b2a610234724605e30239]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5
private def subTree_s : CTree := (.leaf 11 11 2047 63 3066 82 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
