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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (33, false), (101, true), (86, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x7604b0006e04b0005e04b0003e04b, 0x7614b0006e14b0005e14b0003e14b, 0x5e24b0003e24b0007c14b0007a14b, 0xb063000070630007a24b0006e24b, 0xd063000430630002306300013063, 0x19063000450630002506300015063, 0x52063000160630005106300031063, 0x640630004c0630002c0630001c063, 0x7c1630006d1630005806300038063, 0x1805938b1002d18b0007c36300076363, 0x494710003d4710003547101401748b, 0x3d8710004d671000496710004d4710, 0x4da7100049a710004d871000498710, 0x4de7100049e710004dc7100049c710, 0x354810005e671000526710004e0710, 0x5d681000516810005d481000514810, 0x5da8100051a810005d881000518810, 0x5de8100051e810005dc8100051c810, 0x354910005e6810005e481000520810, 0x416910003969100051491000494910, 0x498910004189100051691000496910, 0x49c9100051a9100039a91000518910, 0x5e4910004a09100051e9100051c910, 0x5daa100051aa10004daa100049aa10, 0x5e6a10005e4a100051ea100049ea10, 0x5dcb100051cb10004dcb100049cb10, 0x5e0b1000520b10004e0b10004a0b10, 0x49ec10005e6b1000526b10005e4b10, 0x4e0c10004a0c100051ec10004dec10, 0x526c10005e4c10005e0c1000520c10, 0x5dcd100051cd10004dcd10005e6c10, 0x526d10005e4d10005e0d10004e0d10, 0x5e4e10005dee10004dee10005e6d10, 0x526f10005e4f10005e6e1000526e10, 0x5e701000527010005e5010005e6f10, 0x456618004d461800454618005ed210, 0x4586180059661800516618004d6618, 0x51a618004da6180045a618004d8618, 0x59c618004dc6180045c6180059a618, 0x4606180059e618004de6180045e618, 0x56661800526618005a0618004e0618, 0x594818005148180045481800354818, 0x5968180051681800456818005d4818, 0x5188180045881800418818005d6818, 0x5da8180045a818005d881800598818, 0x45e818005dc8180051c8180045c818, 0x514918005ec818005e081800460818, 0x596918005169180041691800594918, 0x51a918005989180051891800418918, 0x51e9180059c9180051c9180059a918, 0x568918005a0918005209180059e918, 0x51aa18004daa180045aa18005aa918, 0x51ea180045ea18005daa180059aa18, 0x5eca18005e6a18005dea180059ea18, 0x5dcb180051cb18004dcb180045cb18, 0x526b18005e0b1800520b1800460b18, 0x51ec180045ec18005ecb18005e6b18, 0x4e0c1800460c18005dec180059ec18, 0x5e6c1800526c18005a0c1800520c18, 0x59cd18004dcd180045cd18005ecc18, 0x5ecd18005e6d1800526d1800460d18, 0x5ece18005e6e1800526e180045ee18, 0x5ed01800527018005ecf18005e6f18, 0x5d4520005545200049452000454520, 0x5d6520005565200049652000456520, 0x55a5200049a5200045a52000458520, 0x5dc5200055c5200045c520005da520, 0x560520004a0520004605200045e520, 0x4547200056652000526520005e4520, 0x496720004567200055472000494720, 0x49a7200045a7200049872000458720, 0x49c7200045c7200055a720004da720, 0x4607200049e7200045e720004dc720, 0x5549200049492000566720004a0720, 0x556920004969200041692000396920, 0x49a9200039a9200055892000498920, 0x49e9200055c9200049c9200055a920, 0x568920005a492000560920004a0920, 0x55aa200049aa200045aa20005aa920, 0x55ea200049ea200045ea20005daa20, 0x4dcb200045cb2000566a20005e4a20, 0x4e0b20004a0b2000460b20005dcb20, 0x45ec20005e6b2000566b20005e4b20, 0x4a0c2000460c200055ec200049ec20, 0x566c20005e4c2000560c20004e0c20, 0x4dcd200049cd200045cd20005e6c20, 0x566d20005e4d20004e0d2000460d20, 0x566e20005e4e200045ee20005e6d20, 0x5e6f2000566f20005e4f20005e6e20, 0x454628005e702000567020005e5020, 0x458628004966280045662800514628, 0x45c6280051a6280049a6280045a628, 0x5a4628005a0628004606280045e628, 0x454828005aa62800526628005e4628, 0x458828005d682800456828005d4828, 0x51a8280045a828005d882800518828, 0x45e828005dc8280045c828005da828, 0x5e08280052082800460828005de828, 0x49aa280045aa28005ec82800568828, 0x45ea28005daa280055aa280051aa28, 0x5aaa2800568a28005e4a280055ea28, 0x5dcb280051cb280045cb28005eca28, 0x5e4b28005e0b2800560b2800460b28, 0x45ec28005ecb28005aab2800568b28, 0x460c28005dec280055ec280051ec28, 0x5e0c2800560c2800520c28004a0c28, 0x5ecc28005aac2800568c28005e4c28, 0x5dcd280055cd280051cd280045cd28, 0x5ecd28005aad2800568d28005e4d28, 0x568e28005e4e280055ee280045ee28, 0x5e5028005e4f28005ece28005aae28, 0x569328005ed228005ab02800569028, 0x456730004d47300049473000454730, 0x49873000458730004d673000496730, 0x4da7300049a7300045a730004d8730, 0x45e730004dc7300049c7300045c730, 0x5a4730004e0730004a073000460730, 0x4daa300049aa300045aa3000566730, 0x49ea300045ea300059aa300051aa30, 0x5aaa3000566a30005a4a300051ea30, 0x460b30004dcb300049cb300045cb30, 0x526b30005a4b30005a0b30004e0b30, 0x49ec300045ec30005aab3000566b30, 0x4a0c3000460c300059ec30004dec30, 0x566c3000526c30005a4c30004e0c30, 0x4dcd300049cd300045cd30005aac30, 0x526d30005a4d3000460d300059cd30, 0x5a4e300045ee30005aad3000566d30, 0x5a4f30005aae3000566e3000526e30, 0x5ab03000527030005a503000526f30, 0x49aa380045aa3800569330005ed230, 0x566a380049ea380045ea38004daa38, 0x460b38004dcb380049cb380045cb38, 0x49ec380045ec3800566b38004e0b38, 0x4e0c38004a0c3800460c380055ec38, 0x4dcd380049cd380045cd3800566c38, 0x45ee3800566d38004a0d3800460d38, 0x55aa400051aa400045aa4000566e38, 0x51ea400045ea40005daa400059aa40, 0x5eca40005aaa4000568a40005dea40, 0x460b40005dcb400051cb400045cb40, 0x45ec40005ecb4000568b4000520b40, 0x5e0c4000520c4000460c400051ec40, 0x5dcd400045cd40005ecc4000568c40, 0x568e400045ee40005ecd4000460d40, 0x51aa480049aa4800569040005ece40, 0x59ea480055ea480049ea480055aa48, 0x49cb48005aaa4800568a48005a4a48, 0x4a0b480059cb480055cb480051cb48, 0x5a4b48005a0b4800560b4800520b48, 0x51ec480049ec48005aab4800568b48, 0x520c48004a0c480059ec480055ec48, 0x5aac4800568c48005a4c48005a0c48, 0x5a4d480059cd480051cd480049cd48, 0x568e48005a4e48005aad4800568d48, 0x569048005a5048005aaf48005aae48, 0x5e4d50005a4d5000569348005ab048, 0x5aad5000568d50005e6d5000566d50, 0x566f50005e4f50005a4f50005ecd50, 0x5ecf50005aaf5000568f50005e6f50, 0x5e4e58005a4e5800569350005ed250, 0x568e58005e6e5800566e5800526e58, 0x5e5058005a5058005ece58005aae58, 0x569058005e70580056705800527058, 0x569358005ed258005ed058005ab058, 0x566f6000526f60005e4f60005a4f60, 0x5ecf60005aaf6000568f60005e6f60, 0x56706000527060005e5060005a5060, 0x5ed060005ab06000569060005e7060, 0x5e4e68005a4e6800569360005ed260, 0x568e68005e6e6800566e6800526e68, 0x5e5068005a5068005ece68005aae68, 0x569068005e70680056706800527068, 0x569368005ed268005ed068005ab068, 0x566f7000526f70005e4f70005a4f70, 0x5ecf70005aaf7000568f70005e6f70, 0x569378005ed27800569370005ed270, 0xb1062010a90620100569380005ed280, 0xb1882010a9882010b1462010a946201, 0xbd622010b5222010b4e22010aca2201, 0xac8e30109c8a3010a1ca3010a488301, 0xbd0c4010a20c4010bd4e3010bd0e301, 0xb5104010b4d04010a49040109c90401, 0xba5070109a506010b50e5010ba4e501, 0xbd229010b4e29010b5107010a490701, 0x72883110628831105a883110bd62901, 0x6b0831107ac8311062c831108288311, 0x628a31105a8a311083c831107308311, 0x6aca311062ca3110828a3110728a311, 0x7b4a3110730a31106b0a31107aca311, 0x73143110aad4311062d43110838a311, 0x6b163110ac143110ab943110ab14311, 0xab583110abd63110ab563110ab16311, 0x5a8c4110ac1e3110ac1c3110ab98311, 0x62cc4110828c4110728c4110628c411, 0x730c41106b0c41107acc41106acc411, 0x73144110b2d4411062d44110838c411, 0x6b164110b4144110b3944110b314411, 0xb3584110b3d64110b3564110b316411, 0xb41e4110b41c4110b3da4110b398411, 0xb314511073145110b2d4511062d4511, 0xb31651106b165110b39451108394511, 0xb3585110b3d65110b35651107b56511, 0x62d46110b41e5110b41c5110b398511, 0x83946110ab14611073146110aad4611, 0xab1661106b166110ac146110ab94611, 0xab586110abd66110ab5661107b56611, 0x62d44190ac1e6110ac1c6110ab98611, 0x73144190bad441909ad4419092d4419, 0x83944190bb1441909b1441909314419, 0xbb944190a39441909b9441909394419, 0x931641906b164190a41441909414419, 0x9bd641907b564190a31641909b16419, 0x93984190bb58419093584190a3d6419, 0xa41c41909c1c4190bb984190a398419, 0x5a8e5190bc1e41909c1e4190bc1c419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0x62d4519083ce5190838e51907b4e519, 0x93145190731451909ad4519092d4519, 0x9b94519093945190839451909b14519, 0x931651906b1651909c1451909414519, 0x93d65190935651907b5651909b16519, 0x9c1c5190941c5190939851909358519, 0xab14719073147190bad4719062d4719, 0xab947190a394719083947190bb14719, 0xab167190a31671906b167190bc14719, 0xbb567190ab567190a3567190bb16719, 0xa3987190ab587190bbd67190abd6719, 0x5a906210ac1c7190bb987190ab98719, 0x62d0621082906210729062106290621, 0x731062106b1062107ad062106ad0621, 0x62d4621083d06210839062107b50621, 0xbb146210a314621073146210bad4621, 0xa4146210bb946210a39462108394621, 0x7b566210bb1662106b166210bc14621, 0xbb586210a3586210bbd66210a3d6621, 0xa41e6210a41c6210bb986210a398621, 0xb2d482109ad4821092d4821062d4821, 0xb3148210a3148210931482107314821, 0xa39482109b948210939482108394821, 0xb41482109c14821094148210b394821, 0xa31682109b168210931682106b16821, 0x9b568210935682107b568210b316821, 0xb3d68210a3d682109bd68210b356821, 0xa398821093988210b35882109358821, 0x5a927290b3da8210a4988210b398821, 0x62d2729082927290729272906292729, 0x7b527290731272906b1272906ad2729, 0x73147290b2d4729062d472908392729, 0xa394729083947290b3147290a314729, 0xa31672906b167290b4147290b394729, 0xa3d67290a35672907b567290b316729, 0xa3987290b3587290a3587290b3d6729, 0xb41e7290b41c7290b3da7290b398729, 0x9b149290731492909ad4929062d4929, 0x6b1692909c1492909b9492908394929, 0x9bd692909b5692907b5692909b16929, 0x9c1e92909bda92909b9892909b58929, 0x8292831072928310629283105a92831, 0x6b1283107ad283106ad2831062d2831, 0xaad4831062d483107b5283107312831, 0xab94831083948310ab1483107314831, 0x7b568310ab1683106b168310ac14831, 0x62d49310ab988310ab588310abd6831, 0x83949310bb14931073149310bad4931, 0xbb1693106b169310bc149310bb94931, 0xbb589310bbd69310bb5693107b56931, 0x5a928390bc1c9310bbda9310bb98931, 0x62d2839082928390729283906292839, 0x83928390731283906b1283906ad2839, 0x73148390b2d48390aad4839062d4839, 0xa394839083948390b3148390ab14839, 0xa31683906b168390b3948390ab94839, 0xa35683907b568390b3168390ab16839, 0xb3d68390abd68390b3568390ab56839, 0xb3988390ab988390a3988390b358839, 0xa41e8390b41c8390b3da8390abda839, 0x83949390bb149390bad4939062d4939, 0xbb1693906b169390bc149390bb94939, 0xbb989390bb589390bb5693907b56939, 0x9ad4941062d49410bc1c9390bbda939, 0x9b949410839494109b1494107314941, 0x9b5894109bd694109b1694109c14941, 0x490820004108209bda94109b98941, 0x4b882000690820006108200059082, 0x5c082000540820004c0820006b882, 0x521020004a1020004210200064882, 0x4b9020006a102000621020005a102, 0x4c1020006b902000639020005b902, 0x65102000649020005c10200054102, 0x4b202000432020006d9020006d102, 0x6b202000632020005b20200053202, 0x542020004c2020006ba020004ba02, 0x6d2020006520200064a020005c202, 0x4c3020006bb020004bb020006da02, 0x6530200064b020005c30200054302, 0x543820004c3820006db020006d302, 0x4190a0006db820006d38200064b82, 0x6190a0005990a0005190a0004990a, 0x6490a0005c10a0005410a0006990a, 0x4298a0006d90a0006d10a0006510a, 0x6298a0005a98a0005298a0004a98a, 0x5c18a0005418a0004c18a0006a98a, 0x6d98a0006d18a0006518a0006498a, 0x64a8a0005c28a0005428a0004c28a, 0x4c38a0006da8a0006d28a0006528a, 0x6538a00064b8a0005c38a0005438a, 0x5b9920004b9920006db8a0006d38a, 0x541920004c1920006b99200063992, 0x6d19200065192000649920005c192, 0x64a120005c212000542120006d992, 0x4c3920006da120006d21200065212, 0x6539200064b920005c39200054392, 0x4c29a0005ba9a0006db920006d392, 0x6d29a0006529a00064a9a0005429a, 0x5c39a0005439a0004c39a0006da9a, 0x6db9a0006d39a0006539a00064b9a, 0x653220005c322000543220004c322, 0x543a20004c3a20006db220006d322, 0x6d3a2000653a200064ba20005c3a2, 0x64b2a0005c32a0005432a0006dba2, 0x4c3aa0006db2a0006d32a0006532a, 0x6d3aa000653aa00064baa0005c3aa, 0x64bb20005c3b20004c3b20006dbaa, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0x840000006c0000006400000054, 0xe4000000cc000000bc000000a4, 0xe0c00000df400000de4000000f4, 0xe6400000e5c00000e3c00000e24, 0xf3400000f1c00000f0400000ef4, 0xf9c00000f7c00000f6400000f4c, 0xfd400000fcc00000fbc00000fac, 0x10140000100400000ffc00000ff4, 0x10340000102c000010240000101c, 0x105c000010540000104c00001044, 0x10940000108c0000108400001074, 0x10bc000010b4000010ac000010a4, 0x10e4000010dc000010d4000010c4, 0x111c000011140000110c00001104, 0x113c000011340000112c00001124, 0x12240000121c000012140000114c, 0x12440000123c000012340000122c, 0x13240000125c000012540000124c, 0x134c0000133c000013340000132c, 0x31d000000ee0000015d00001354, 0x32d0000010e000003fe0000023d, 0x2b5]
private def sub_c_0_0 : List Nat := [0xad95aa93d1c0015bab5d26a380028cd6ca3d46c0056da354668ed190015b68d519a394640056da3346e8d000ad54628cd1aa32002b5518a334640056aa31460004a7950a0a54000aa2a0941000ab5572b95730015763dd72, 0x5c6b8c002e45ca9c9390000b95b972ae5000172b72e45c80028e2cd5a01702e000adf5ad682d000147166d2ca38002b5d6f59ab340051cad75ba95d1c0014728c51ba554700051cad95aa94d1c00146e8c51ca514700051c, 0xa375aa93d2ea4e002b756ba5b49c002e059ab402504a0001701dae05c0001675705a00ec1d80011b5ad672ce000b356808d11a00172ae319b498002e45ca33066000adeb1d638005cab8c9cd1e00147171937a3a0013956e, 0xadeb2e958005c8b949c52a000235652ca0014a168d2900012a93d36a5000293acda394d693800a4f5aeb7534a4e00293d6aa374ce93800a4f5b28c532a4e00293d1aadb4c693800a4f46ab6d30a4e00293d6ca314be93800, 0x37e0002e03b5ba4480052aa56b1c520cca4d4b296d2e225476978a400012825ad9a5e00046ac8a5c0001d2d2a5a00167d7059c0e81d00011b5ad67acf0014a169d2c000b7c520a400012d392df5be001702d059c12c25800, 0x4c74d4005735054e6684cd9512a699d340014ae99d33000a0698531a654cc002e3a395c42e2094b0a4cf3c25a64002b89dea620028e2e349b4c0000cc5bb4ac0008d598b740051da3cb1c66526a52b28521bf198000891bf, 0x3a95e400574af14debcd2faf54dc0057024d5e8005285a95e400527a714dc0052809549e9bd270015d163d780015d8c9d770015d2bad760015bd64d750015ba935740003329756e000b957224ead6002a8d53a6c00172ae4, 0x146eb6519a3f4640057baf96080056b5055dd31d810015febb2634c6001722e54c7601318004e4a98d5400b00002bb578af6330e0113af95f6bf57f0004497018aafc00025adbafa0001d2deaf80029bd2baf35ec00571, 0x5bf5c570112a5012c9313759033564acca70751052cb5a4b7851974314b4d6d91319a0017208d5cab8eb784ba335c16fd280955c5052cb272b2066ac9270b6690ad122649a910a35a8b4e92d24a464980051bad946690519, 0x5a4001645295a20029c80f01e00272ce69c8a9966000590b5d64800af14a964000a565d0ba000ae25d0ba0003155f8ea0002264dc9c98a0015d09c1390000ed6b1380015e2bd137000332be91300149e8e08d5cab8eb783a, 0x5b20016b2d95b4b5800571a46b6800571a48b64005375acb580004aa4ab58000bb5ac2ec00528a334856b000a514885d800adc06c0e8005c02ec0d80002a06c0ed3aa7d4f00a8005993a274aa55a8001642d25a6000252da, 0x1398cb1ad1dcdde74800ad43b877000ada6b4d6800ad436673000ada658cb000adb468b84e5001462b690a214002b6d1b305390001532ab4bd6f00059eb383c2db000825642d85b400295a09412002b8a09412002bfd2c, 0x21539063d1955a3c28fc816ee639b6520a42e9a07928a3200172928250002b551b14d4840056aa3423a90000ae27228f800add5dabc2cc9d4a940a9969ccd908bce99a93547837769e4228c800a315b08b917000b8c638c7, 0x2b398cb10a5993a952ce90293526ad199049e2409af6ee345b6522a47490c14e900146a8dd6d2e0609cd182001462b68fda48002b6d1a2d148c0056da365e291000add4debb5785993a95281501f3a66acd4029398cb4e5, 0x9d3465ec8f09cae828f80f9cc65a6a3934168788dc4069f48a909176c15f400518ad846c8d800ad88790f000ad882d05800ae95e257c7571845da793c680ef690d250015b80a8ee1e135478000224b80bf5190015dab700f, 0x4b5611133bdb0c4a292440422f72c3800ad884508800229615cd58600146ab61c1b0a0028c56c2284500051b44c898000ccaf6f5a2891bb0800172ae34b49680028955b2c2c1800a6e332b75745993a9528159c84289c01b, 0x5a5496bed8390361d3c588a45486c49176c04517383e07a0b016803a4a0016757005a0b4002cd0580b0002cf07a0f4002d05c00f81f000af0d3da013cb12002bdd8688562000537af0b300ace4215395d051f01e65a584d5, 0xaf44e00dce69d3465ec8f0a4a0500b1ad36a3d5bd4e90015a87a8f50015b4da9b50015fc66578ae95b904ac8a6eb316a2a69d4a940ace424cb616f10aa5f5e89c01ba522ed6b52c1d73a68cbd91e1395d051f01f398cb2db, 0x4da9b40000f02a8450f38ab1400172ae349f61c0055aab756c00576af664cca57cafa000078154228910f3f2a4a002b6224448002bc574add5fd04ac819805407996215391661265b0b51534ea5bca96948bb5ad4b075d2f, 0x80f2e51a05752f0f25d2603812461e000aeca08e0193b16700002e45ca9c8cea59528ffac58005c89813000059eb902b85700146d1a2340009ca03c07000b949612c000b3ab8034068002b6221442002b7b0460800172ae3, 0x450002a8d52aa955a57d574eb2b6c6000a6e332b7576ae95e2bdd7f02b391662d454d3a95290aaf44e00d81435a03ccb377a32f64dcd7c371395d051fb149b61dc8590d61c0badb95ee4d822892368841a34f22e4b0a544a, 0x90ab32752a590d61e7480f32d394854e424cb616f529176b5a960eba5f5e89c01b6ef465d03d9a3f629caa6d87960d1458c81f29e98a28000b22bc56eae94bebd1380374a56927896161114453513631c64a722f56ac48a7, 0x59a210420005a0b384308600017214c29000b2294ad207a29d784a70015bac3c0f81a301294b095e9e21e0005ca949290005c630060000ad5468480900015aa8d8aa154002bc56eafe825640cca6f5d2958150286b56a2a6, 0x90b61d6dd29176b5a960eb02a428932d85bd3a576ce59c8b49369b9af86e0c9c2910c2124858d5433eac740f2fa0f453af0b1c00104ba08767c61525fb1c0028e25f4be0002e42a8540016f9f13e20024847f53f634002d0, 0xa6e03c480aa02a6580a01635a6d692acc5a8a9a752a590d2165455aafb4c67290a9c84996c2dea522ed6b52c1d6b6e97d7a27006e1e4a7a32e81ecd1fb1d0f00057f5914aebdd764132a2ad282598b51534ea54b21a98a81, 0xab55f698d5bb0eb6e948bb5ad4b07590a24cb616f4e95db3967252faf48a055090878e568fba0a32bda53c0f81a3005f84fb1f57590cbf0be8a0002cf0be17c004b08ec9cec78005c82fc5f800af15d2b757f412b22958cc, 0x97f58ec98000a5642c8d920009c9ff591000b3d6706eb2000167ae40a41480056eab75685509081a3005f84fb1f57590b2797e17e1e000af0826bfac8a575d29bd6e02a03ccb01402c6b4dad25598b51534ea54b21a42ca8, 0x2c6b4dad25451465d03d9a3f639caa280008256452bafe8a1662d454d3a952c8690b2a2ad57d5054c6ad8150286b6c3adba522ed6b52c1d6428932d85bd3a57680f32d396724a781f0f179b6cb24342aed5fb2758514000, 0x15d2bc57badc4e00dd22a42d108a3846c04a0553dc894302ca000a4b485a23832296380058688149400578add5fd04ac81994deba4e902a03ccb4e5215391661265b0b51534ea5bca96948bb5ad4b075d2faf44e00d814, 0x28565800594a45485f3344229654005867cd48e9239ab280016757006d638002cd06a0d400537ae95babc2ed5993a95280f02a4e00dba0a3f63908d9477b61ac452487a2a9c636017b481ee40f25813d75588000b8c5e8bd, 0x5e02aacbd51aa71d640c97aab6623446c4a56640004b4e51a23400059b47026d980015b866578250509ee46c18013e3b4b06329e0964afb2e00046b1963200025a728d91b000537af0bb6c7035a5f48a90ca768956a4bd51, 0xa32bb552d574220d6c7595a3f65ac359774cd11e11deb2a002b8d1aad5569411de11d2a4ef000094f09e10005915e294d2fa49666cd12828565dee46c5e613ecb800aa31d640c97ab42f1ee46c4a5668002e41782f00036c, 0x50566c0051aad8710e200059b4702c59a000b3d720590b2002bc56e2502f05ed51ab4006cc800214d10c1520b2c00104d7f5915e29bd2b5a8a9a7552faf4b6e948bb5ad4b075acc24cb616f0159c842a7280f32d3a514588, 0x9c939514586b2b65accc36b3416690524a5f5e807996b1146552d57b2e45ce259bab4a0a4858d5433ea8b59c8866191a3df81a9bc27cfc63294ecb8005c694d29800a38b8d37a6f0015b68d98630c002b6214b380024bc98, 0xb3cf7027d9d5e64b06043c95f2c1941b387800046b28650002bf917389676c8c0d05e2a979d9e000b3ab802f05e0006656e09ebcd8c8c0b3a002bc209afeb20662d45b74a45dad6a583ac0a90a5984996c2a69d4b7a74aed, 0x5915b914015a52b505dad6a583ad661265b0a9a752de9d365a924e49ca42ac3595a5f5e96d80f32d6228caed54a4e29059986c166cd59710d0f247c98b3ea086c59e9051d9ee25387800241c9453d67c00578add5daad282, 0x86c4a2cc04eab95cad049153e8ee504434370f000475902a22d0000120166cd597b3b66027498b3c00167ae409c1380057f7b96448b82f6196740056eaf16746012c8ed2c257c754f165c00578aa2508a1000ae95e104d7f, 0xa4329da236c5e156aae1142842401f5726c20085fd1f251675140004135fd64578a6f6556a2a69d54bebd2dba522ed6b52c1d6b30932d85bc0567210a9ca03ccb4e94516228caed54ab4ac3596a490f1b62f06c347ca159e, 0x92163550cfd9d20016784508a001682e008c11800518ad847c8f800a355b0e69cd00003c0ab6f6d939a1e000afe82564537af0b30932d85a8a9a752dea522ed6b52c1d6b6c07815a5f5ea7210a9ca65a74a28b114661e522, 0x5e31db6d91905152ad04fa6347c1eb32b420029436d6da0016682e05c002b551a1356540056aa362d6c4000af0826bfac85a8a9a75529176b5a960eb4510f28cacc24cb616f2db02b4bebd2d26c47348faedb1163823045, 0xae95e2bfd92680c04a55a2b2368c002e55c8966d1000adec0580800af15d104ac8add5febdd2ba6eb51534eaa522ed6b52c1d68a290c3ca32b30932d85bca956d80f02b4bebd138036b4a74d88b2b399b0117422ba9ef02e, 0x362a8485a31812c1e6a782592bed1800af15d104d7f176b5a9652faf44e212d911c368c0005c84b094002095914debfacc24cb616a2a69d4b7a948bb5ad4b075adb5a54be90da1228b9c1e82cab95cad18bf1c1646d0800, 0x8aad3c8dda5000b7cf49e9000b416706f0de00104ac8ae95e06656e54b4bebd1380362ed6b1265b04b12d4b079b63c204b852d2f47a34f6f6426d200022442484800a50dedbd8005a0b80200400015d2b70ccaf14bebd138, 0x14e8ba8cda35df64aaed5fac364d3ba2795f692c882f0de529ee4253d3696c23d6a3e46c834226ca25ad0800ad54684b096001462b690620c002bc5745914deb755babab4aad22ea5f5e89c273970a5907cca97a9f9160f4, 0x5b603c0ad2fb42a0ac6142ab557254572a436897382d7b845d08b406c539ad0800ae95b96452baff5e1048cca6eb30932d85a8a9a752de54b4a45dad6a583ad6d80fa5f5e89c01b5a5686434850292a298d5aab6a041eca7, 0xb4c00139402804001670660cc00166d1c0a214400585a413a67480001e2400ace6154a0ac655aab95cad140d38768dee362423694002df11f68c002dfae070ce1800afe825642285984996c2d454d3a96f529176b5a960eb, 0x5ef65c33402b4e002ba2095915feb7578176b5a962d454c8a2d0da501e2400ace6154b30932d89d4b7952d291d6b6e97d7a27006e544e981a3023b4b0b4c4b257c754f16980056e1995fc603cd63346428af7b2f1e833402, 0x412b2295da1450b30932d85a8a9a752de54a03c0a8bb5ad4b0554e6121696d35a781b4c674ca99d2002ba2c8add5e06657fab74a45dad6a583ad532dba5f5e89c01b1802fe3b58fabb2e13d4c952f32070809258f358cd19, 0x5a8a996dda760abb59a1600d5242d380059c1a835000adec1582800afe8256a2a69d4b3033490b1b00950859b350aa7d25fb4e0028d1e13c2000664a962a452d300011ac558a800ae2708e1000ae95e1753012956940057f, 0xb7cf29e5001468f21e4000826bfd37ae95e00a80fb22b516daa6b4a1be129e105ef72752ccaf569dfec67a328c60741ba3e8d1c601703e5288a20b680e28674670015a8670ce00146d18a31000ff633d198ce002ba578, 0x3c3622078c7b4f2140a0174ee3b8f24af60906ca50430ae8d1a7c3923719c002cf08610c00537af6b31528152296198491fa3ed922a519b4e002bfa09a576456a2db54d6943780f84b19cf21e5a25451034670015c503206, 0xb494659186609f00ad4000ae95e17530125969c002c8aff4dd04d6eae95e2add5a9d3685142cc24cb616a2a69d4b7952d29176b5a960eb5b603c0ad2faf44e00dad2b23696c902f0df576afbdcac20b0e1593b4ca0612c67, 0x176b5a960eb5b764828d5fac364d3bcaf4b563e5f0801e4c12d480059eb3840080000b5153557b5154e3ad55b5000104ac8aff19eadd5a9d28a1661265b0b51534ea5bd4a45dad6a583ad6dd2fb4b64828d5fac364d3bcaf, 0x9d4a94932d85bd699409c2a522ed6b52c1d73a633da7b24146add5fac364ead52faf56a655c755fa4509625a1a0c26c7b4f6f747e5f11d210e4ed5000ae04748e800adebf57e8005915feba467ab7569662d454d3a952d29, 0x97d1d6c7a5ab520016457fae82ed6b52ca52ae079304b5400104ac8aff19d6a2db54d4a45dad6a583ad661265b13a96f4e9b4e145145a8b536aa3ac81b4894a8cc027bcc8ec75a80015fd04ac8a6f5dabc5745a8b6d662a6, 0x54d3a96f557a522ed6b52c1d6b6ead55b8cf69ec9051abf586c9da805817ed482f6c034182277aa71d6aac67000826bfac85a8b6d53529176b5a960eb5984996c4ea5bd3a633da7b24146add5fac364ead5a80bf6a952da9, 0x6db1eed4caf8ea9de5d27e99731d4b47b0015e1664ea54a52aaad53b50969ee5a99a93553bcf39eeaded480019c82da7b6520d6a40056e5993a952c769609e068cd469e46c83365b5000104ac8aff4deba4e95984996c2d4, 0x229615661265b0b51534ea5bd4a45dad6a583ae97d7a95f1d5c6277a3f2e9cca974fd46665b6c52c3528639141c3500056c41c838002095915fe97ad45b6a9a948bb5ad4b075acc24cb62752de9d3696c906f05f19e54557, 0x5b0b51534ea5bd4a45dad6a583ad6dc671a96463d5a70a2350002095915febc4679513a6d0acc24cb616a2a69d4b7aabd29176b5a960eb5b74bed282f0df64a3d851abaf72ae1141a852ad4b401a8002bc57f412b229bd74, 0xa3050ca1800094ee9dd000aff5e2ba56e5914de95d7b50556aae5725a40fe9794254b5e89c01b176b5a9602e7b80b4e188f81b47cf3b64895464e1800ae279cf38005beb9d8488f11e0016783f07e00104ac8aff3a566126, 0x5dad10230451af2706a000afe825642d454c352c6282ab5572b95a2a5e50a74da15984996c4ea5bd4a45dad6a583ad6d80f02ab481f9c36daeead194381a2d4f0aed75419ce180059e19c33800a3546eb509a16ae685a800, 0x8a35e4e47b0015dabc5241ff216338005993a952d222f321a42caaafa70c001125c05e4bc800af15d2bfa09590b30932d85a8a9a752dea522ed6b52c1d6b6c07815a5f5e89c2d2b433a46a28228470d79aeaa3250dded88, 0xab92a2b9522a4768a3d83f81a710f0c3405a23e8fb64a32ee4a1baa95419c47800229615854aa0015e2ba57f412b2297942504b30932d85a8a9a752dea522ed6b52c1d6b6c07815af44e1692f35d5464a1bbd16abb5a2046, 0xaf44e00dd55aa664ebeda8af9209e0177513465b251f748784f3ce977419918c978d966ad0800adecf674800b201481fc688f6002bfa09a6eb206a2cc24cb616a2a69d4b7a948bb5ad4b075adb01e0556952f505630a155a, 0x5ad4b075d2faf4d02d0c757196a6d451f974e913f1e799731d4b5a10012be3aa77b52002bc574adc826bfac8af6332bb537a574a56a0bb5ad4b075acc24cb61534ea5bcd00178d495148d6908f8f75cd52d575b603c0ad2f, 0x5984996c2d454d3a96f2a5a522ed6b52c1d6b6c07815a5f5e817da12865285ac75718bb6bed1f0cd209d34974016840057140080000578afe82564574a6f4ac3782f1a92a291ad211f1eeb9acc24cb616a2a69d4b7a948bb, 0x902c16bed9590503c63dae0014debc01501e50c172d454d3a96606592f23ed616010ca7a40cfdafb6a14fa8b9476b4002cf59c216d600016af0976865b56001668650ca002bfa095915e2ba537a56352545235a423e3dd73, 0x6f56ac0056a1a634c0056d320640005182ac5580057f412b22bc2d211f1eeb98d45984996c2d454d3a96f2a5a522ed6b52c1d6b6c07815a5f2a291da18f414634231b5650da05adb5c4ccb046cb4200172933266002ba56e, 0xae94dd6a2a6b52b30932d89d4b7aabd29176b5a960eb5b74bebd5a49a8c108d85f726c268fda40015dabc57f4eeae134908aa6ddeaad1980f692d20005cab9134a690015dabc00f02a50da00d069e5580f0149a864069908, 0xa474c6435a1000826bfac8af14a56a2a6176b5a960eb5984996c4ea5bc3516908f8f75ced0d5babb57eb0d93b576a56d815a5e2d5a20d0b48d3d7614a2582025f4b98d01fd4c84097b690002d059a1fc3f800af15fd04ac8, 0x81ae606012c8ed2c257c754f023c002cc9d4a96434859515f6b25a10015fd04ac811eb51530d4386b30932d89d4b7a948bb5ad4b075adb01e05697da15e6baad2da7a3250e343bd46223c0052b1a8b316a2a69d4a96d0da4, 0x6882fe8c91f79ad887158584b6ac0000f02aee5cc519a40dbda04e6b480000797a202350e1c67b42e6291da10015b68d97a2f4002b6d1a2d440400518ada4046a000add5e1662d454d3a95280f1a870e3388f154242d0d23, 0x6c447d76d8e92163550d161bb6b5b95ae0015b4ccdad0015a86e8dd0015e2ba57f590332b72095a8a9847da101e5e8808d4450b30932d89d4b7952d29176b5a960eb5b605697d7a27006d695a4a42b9da003e07b39ab9b6f, 0x18c00104d7f5914dc0ad295a82ed6b52c1d6a9a752cc24cb616f22801e3508097ab436bad7d955b647d08b81a3ee7188519b1c0d653c97ac96c00053701e0556636f6c546508b9c70347ed78005a8a9ad0cea5b603c0ace6, 0x5b13a96f2a5a522ed6b52c1d6056bd138037486d75afb11656d83de18c31ed8d197391528fdb00015fd04ac8a6eb30932d85a8a9a752dea522ed6b52c1d6b6e97ca76c2bc2ad49892347c1f59ab1b27188161b62001720c6, 0xb68002b7537af0a95ef0c7b65465b0d1f09ec42d9933b6800295d7665b3a4bbdb300023596b2d0015ee9bb9c8a947ed90008d10d017db10015e2ba57f412b22b757ba6f6ac8a52f284b515308fb4203cbd1011a88a166126, 0x1e5e8808d45993a952815b1165463b1d23e4ced95197d16ce8fdb60002358eb1d0015fe013deb1c7348fc0f5db622da800a6f5fd6a2a6b4203cbd1011a93a96d8155996b9755afb11656d8db423e845c0d1f62163827c02, 0xa634a400578ae95fd04ac81995b96a2a611f6840797a202351142cc24cb62752de54b4a45dad6a583ad6d815a5f5e89c01bb565088a5b0b6948206db5b6c13d75319180b6000574af16d976b052676d80056e1995e29bda1, 0x94e29e8cbcd1c4ba83459f9293e95086cb6ebc8655b8000b90650ca0015fedbdb70009ca01db7000b403606c000b40340680015b8710e2000331e6bcd00082612c2500013d755abb616d00056e1816c0000cc6336ac0052b, 0xb716dadcb23a32e72dd5bc5db6f499db60015e0999330015d182dbd00003c0ad889cd6ec77454b156f00057b8a91500056e18f6ec00537a3f6e8005370596e40028224cb696f2a5a5e4dc9c81d5a2b4ecd059b690361283d, 0x3ec00176dbd2c1700005782c0580000bb5acb66979372736547bdbeb7e00104c29b7c002bfc02b70001662d454d3a952ad890d2a294a81ab403c47817b5a052d097a202351141265b4b79688bb5acb6475adba5e4dc9c81d, 0x5bd6fee0086b7c7dac73deb7367c07817b5a5e8808d426e4e40ebae73b6e91f8b306cd3e8c8ddb64269005b20014ad002000015aa8d56da50268b837f134002b82ce646da01b0360015aa8d8b31660028da3f47e0028d1f6, 0x27207568ad379ae72dd5c114ee620693c4b52bee0800236b9db913c1e2e4ee0800ae8e4dc9800ad43c478800af04f09e00002ab600a5b6598b51534ea54b21a545295028a2ad28211f686dc52f5b6b445dad65b23ac932da, 0x176b596c8eb5b603c0aad3a5e23c6a1012f56856c48690a0500bca8b5b56940d295056dadc5bfb81639ef5b9b6441ae0d1994e0d9b7b9881b6e89e30c95e1443347b4b52c2c78d197f2f97b08011e002b70d11a200297937, 0x15d8cedb60015d1c238400013a5400f02ab32d23a46800fadd4e668847dc182d00400ec3db2000b9d6c12890c002bc12825000290d997312140055ab315ac5e2d85fa002ba2fd5b0001142cc24cb696a2a69d4b7952ad1, 0xb2b1e9f606523ec42e10005a8a9ad080f2f44046a2d15b62ed6b2d91d623d7eca8450b30932da9d4b7aab815a5e4de42c8609d5ced91422284a2d75538eb681c22eab5f556db498b756563d3ec0ca47d885c10000e9f63ec, 0xb8400168ad45b6a985dad65b23ac47afd9508a1661265b53a96f00f02b4bc6a5a1b83482c2dc2681399a236223f704002d45b6a9a4304eae76840797a2023527555702ab309b9422516baa9c75b40e11755afaab6da4c5ba, 0x5bf46ab69cf1365c1b11700012a27500f02b70ee2344286d00550907316ca915c300013ab9ca801e056cace668045ca18b57554881f5a06c161c16803b88001643aa75400007815a47616e14e6680d808bdc3000d11b111f, 0xb8c00169926754e6822dc5000331e03c00015b85e8bd00170568ad45b6a985dad65b23ac47afd9508a1661265b53a96f015a5e4de4304eae770e921422284a21e481b40e128cc91b75634b0170620e82c75886c45c000570, 0x210420002d454d3aa9793727207568adb176b596c8eb11ebf654170a43665661265b4b79528bd7814663b4821795ce905c145003c0aad35ef7188f9436d16e9d20903cebcddd03f450002959e73ce00169dc5400f0a4c045, 0x3546aebe2620014acf92280015c4f91f200147171a622e0000078155a8b32979372720745dad65b24996d2d15b6a9875cea54ab7847afd951704b8521b334805ec82781465144e616a3c0a1b4f6ee558844d411e002bc576, 0x9253f151dc7001206492a2b820000a90a11f39d312cc4505c1529265b54be054312c36e80057f81502800272815028005bb1f10c6be0004130c6188000b90c618800adc3e07c000951212ad282908002bb57b5a8b3152cea, 0x118002bb52b2ee5dc0047fb375454159a936ccac3864b9372c002d059c190320004505c152d5a5055aee45c9afa18e49b3253aa8ecd4fbb94001682cd0c618c0020984f7240005c84f09c0057fb9172000272801720005c1, 0x15b86c0d8000b5047ce7598a967552f26e4e4b822802b656be5ba266b44635c701e50d311265b4a0ab5dc8afb5de49d8253aa8cbbd1391f2827f59a11859ee63c63c88d1cc08c000129e33c60015bd9f5cc000b416708c, 0x2c348a90c835e00f8460005a823e73acc54b3aa979372725c114015b2b5f2dd1335a231ae380f287399311265b4b4ee59619062324dd871b1735a088c0014a1a0b410015ce4c59a4a0cca120642031ed79dcd00147128250, 0xb109880eca8a47482c2af068372a23587b90a08324989071dd425ca0015ee2344600023e73a62598a965383e93120e3ba84b940016a08f9ceb3152ceaa5e4dc9c970450056cad7cb744cd688c6b8e988932dab952a2e588c, 0x78b48e53dca000331e2bc50014bc9b93959823e73aa52e08a00ad95af93a9312d45a36e8998c6b8e232e555aa52a0ab5ca9b9148c46000118b5047ce7598a967552f26e4e4b822802b656be5ba266b44635c701e50c8fce6, 0x272b3047ce754a5c114015b2b5f007ce6b109885dad65b2b46e54a8a47481b62f032c351a0dcbb9a19241c771eea120559b18d728005738e91fee428552926eaa587aa77340028209d722e5800a5e4dc9c81dab54a5414a9, 0x5a01803000022463cc78001a8404bd39890e000851823040016608f9cea940a88cb942d6e75222f321c46000118056e50b501f39aca88f9ce98966170176b596cad124d29ead3aa9503187b521814db0cb5ce00023297937, 0xa446097bc87b94a0ab9dcf5e614ac85ceb9400047ce74c4b30b80bb5acb65688e017f73ae7800aff73ae70004e5016e700011f39d312cc450a94078bb5acb66979372731d23f86610d20d798901c2cc25898f0c0c9ee5000, 0x1180004608f90939d3100f02b72ae952194edbeb9996b9edb2e5000b9423047ce74c4b30b800f02a60a43af7ba2c8579dcbb9f5cee9000ba019ac847fae6a0ae88008e973941052ae77400008c11f21273a625985c007815, 0x83374c00524228f75b0d99ba4001678410820029b831b940016683106200047c849ce989661705a34bc465242851d2e4128b3354d78554b96a52b988c00023e424e74c4b30b800f02a232e5523a40bc1b7dcb32d5cdb65cf, 0xba4b4d6a041450a9407815a5e4dc9cd73ba8db2e7dd40015cccb0d42025e9b7c11b2b5f0295cd6100b6ea0005a2b3047ce72e098a4208cb9574969ad40828a007815a43480c148781c2f2b9dcf6c845ce221190ada118d95, 0x682404bd05182375c004e6120dbd7f30832d746eb800ae8bf97f000adebf97f000af0528a5000aff75aeb00059cb91678780ab756eb0004e4b9172a828e90014324eaa954eea80011f2116608cb9539d315d36c361568970, 0xad5468505d7000b34398730015e0a915200023e73a625985c2ea282baf722ea0005a823e73a62ba82314147fbad1d166170b97212e55d36c361568dd25a610552cea45003c0ad2fad754eaa492294a3951ca3a6175db62e6, 0xba600047c8459939d52cea4c48a0b800f02ab5168ad311972820dd2ba775291d2230521dccc0ebb15cee7b6422e71108b986d08c6cac191180014156b09d1d23fd53aa8a1a4928e54654a51d14a6128039b0b5d375eec000, 0xa4054f0dcf5cc50d855c5bb2002b980f11f21292523a4521ee7ad45a6b44460b059939d1417081d5680ad2f26e4e40ea3107f064e6d9588174ea882db0eb98a1ae878b71aea000ae756a3a47f50aa524c55440154e4dd87, 0x15cc0788f90949291d2290f73ead2d45a6b44460b09ce989662282e0054935d482e710f0be087b76416c748fea15d54982876e928341ba8002b980f11f21292523a4521d664e72e09896a2d35a223058228ba905ce23e0, 0xadc3a875000a355a9852e811d76800528692d240052f26e4e40eb4177879eec800198ef1de00011f21291ad45a6b44460b059939d14170a4503a92573ab449a3a47f50aa52aa3aa93154edd26bb0f26edd000a38b8d35a6b, 0x948e1874dd40014dd0da1b0015cc0788f90949291d2290f73d6a2d35a2230582cc9ce8a0b840eab4a967501583362118c17b75546c3dd9286d26e2dda0c920d60c9353aa8c7551369a51aec800a30518a3000a50d35a6800, 0x2c2a758440a9480b6ec8e9545101cba1b72e002ba39772e00172ae44d97640008f90948d6a2d35a2230582cc9ce8a0b852281d5cead00f02b4bc9b93903b752e55d93c2736cadd382f5451883fb0ecc016c4640123d4ea1b, 0x26e4e40ec174620fe0c9cdba6e5d0044678a0b4a1b0872e0016608f9cea96ea0bb5acb669793727321291ad45a6b44460b04505c29140e02a03e0ba3183374c6bc83b2a736b983f17b490c155a9d4988932da78523e4c143, 0x53b24d453bc87e50c16dda72e002bdc3f87e0000a80f59823e73a285a8b4d6888c1607860ca3154b3a960a84926ee94eaa328744ca31e475376c0008f90948d6a2d35a2230582cc9ce8a0b852281d7505ed24ae603c0ad2f, 0x377400573ab5722e6dbaba77524c5dc0009ad60c31ba80023a47f50b6e80055a5a8b4d6888c16023e422cc9ce8a0b82a501e056979372720745dad65b348e9252281d7505eb973887860cdbab108c46bc838ee11aedc8f, 0xbb60000a80f59823e73a285a8b4d6888c1607860ca31b10712ad5dd2e10389418272f5cd52d2f26e4e40e8bb5acb65b9c8f930a7422c93b7435e41c77bbca29853bc2877780055a8ee00d4502d87f778005286e6dcc00551, 0x1182c16608f9ce8a0b840e250609cba6254a03c5dad65b34bc9b9393c3066c45debb777e18a6bb357346b8645e376c00015b10e5c47ce74c4b30b80bb5acb669793727211960dcd1ae19178ddf000b3047ce754b20e3bddb, 0x1462b690ebbe002ad5ddae6b5169ad11182c16608f9ce8a0b800f02b4bc9b93903b038945db82e8c41fc1939b74eef1436100b62044640123d4ea1b94910d1addb0014bc9b93903af09e2a00bbc0000ad5abbab5169ad1, 0x54a056979372722ed6b5e01d524ebe5d46e6d24850ea000e5ead08c59823e73aa59d42ed6b29d5463aa89b4dbc377c75000a50dd6f080072f568462cc11f39d52cea02a2ed6b4e5b2adcd0049353aa8c7551369adcaefde0, 0x5a22305840ea437241f5e0a5e50ab980f664c2ae510a286bc6732e66821481fde18717880053705d784004e5b2adcdffaf1b3578000397ab423e424e74c4b30b852fbbb76e908ea2844a2e45db000e5ead2cc11f39d14170, 0x4a2319feb7332d788002e44a29440008f59939d52970450989cbddcaa35696a2d35a22305848402a2ed6b5dbb0f03ae4d2107d782135e2b341664c5db0002ed6b01559823e739704c5569cbddb54a8a2ee551b0f2116a2d3]
private def sub_c_0_1 : List Nat := [0xbc573c6a1012f50445fa5068373c005e211eb3273aa52e08a131397bb954697942176b596cddbb463aac3d73ab573dfeb6d4a173c0055a93023d664e754a5c11426272f772a8d2f2842ed6b2d9bb768c75587ae603c0aad1, 0x5a22305808f9ce989662282e0a940a8bb5acb6697b97bb9544a15dbb463aac3dcf7ff78a728ea001055ffc31307788001125c060cc1800176b596cddb11eb3273aa52e08a131397bb968e97942ae75696a2d35a22305800f, 0x5fd74446000ba9065995c708b7540008f1d4a0a3fc7459939d52cea4c48a0b80155a82ed6b2d95a372ee43971795ae49553547551474a3a61266d1dd4b8e3dad62feb9e00272d95400bc6e3dacb46002bfdd572e0016a2d3, 0xa0a5488fafa3a8004a811e23c0055a5052a655a8111e00168ad3a5eb316a01501e23e73aa52e08a1314ea908230580ea5051d23fdcfa474929140e90ee645e56b09d762a9d54294a1a492a351d28e98499baa786cab08, 0xa6e456f2800224444888005be806f200015e252075e30015aa8d8af15e001720c218400259560bc4002b551a128250005dba053fd60ddb000b0aeaddb00173e81ac1baa0028050158573c004a892b569414950014e408811, 0x448db9b70015fdb75e7000b7c518a30015fec8de6000252ad282acb56d42d67abf788615e3bccb24668854c6804002ce59eb7eb7a0a58421500b3d10a0004355a07a29d992efbc80bd6d36022257ef2ad95d03daf3000, 0x95156847d6b1d4a0a54d29402250435e410a28d992d9bcf6e4dbde9bc77ad88120264f7af6000a384c899000a6e48090000af17aaf58005ca4baf5000951569414a907b7a1715e90015ed712e20000e9712e20015b8545e8, 0x22257d6c8ebbe178c1e8a75df64828d5fbc48040057fb25648000c363b7ac96defbdb68af8000bdb7ba59c7595f5793bd629b158ef7800ab5226f7000abb2caf6800a384b496800198c758e800adc30c618005c630c61800, 0x2e12caf90005be7cef8800a355b0e39c7000c8d9916cbe0002b6d1a2d85b00028203979c53de85c57b0000a31ecb241e8a75f80700001c03408a9d53ea78068002c110d2a2ad2829534a47508fad756d00c74bcd7b16d2c9, 0x7ba60ef2bc1bd80028c14f29e00160886ab4a08df9b7222b6af25f0b737c842df36217d2fadf6bee001eeb2d4c97d8002e55c699132000a315b482df5001462b6119be8000901327bd7cc001c72d97c5eeb645e6cb6f0d92, 0x10b7c0631c72d96e5ef3644277b00057042684c000861463d96d5bd2bea9a9aaedb917d6fb80002b256e7ca8ab4a0a54a8192d7540897a4020691a5db10d4a47508fad71d2f65f75b228c7b2dab7a57d76df4beb7aca7af7, 0xbe97c8001c71297c9f43e68e884ef9000aec0a014000ada44a8dae00500a00003a076b556a8000225ea4aca8ab4a0a54a8192d756ed886a523aae788fad7596ad8154037b142d67abf78afbad937e6dc88d825b498ef25bd, 0x25cf7497000a347befd8005be82afd000664c844a592b7b59d31d5fbc57e40055a2f85b2fab326216e41edf383260efc000adb46cbe17c000b044355a5046fcdb9115b5792f85b9be77c8b65f56217c8005e4be4215885f6, 0xb720f4bf1efbe6bdc4a5e310ac42f597e00060e725053de0024aca8ab4a0a54a8192d756f25fabb621a948eab9e23eb581a02b06e07dfb2642158812ebd7724bf000a34b4170112adf5b28c2e55967be0c8422fcc419e919, 0x2ee2bc61c1965a7befe8005bf5c0e79cf0016f457de3186c76fa5f57d114cc1dfc000b2d76df4bd6f76faacb00178c61deb63ab2c0001a0228d0bd495951569414a950325aeaddb10d4a4755cf11f5aeb2d5b02b792fc5f9, 0x7489ca8ab4a0a54a81a5223eb5dfd63abb5320ed129726ff000adc3b4768009515687528211f5aefadeb2a9722fe800af0550aa00058221aad5b907ab2ededfc12873efedfc0015681edb95837e1885f47bb7ae74dbd, 0x5052a540c96bab76ee7ac110d4a47508fad6056f652d5aa075711130504def92d91ee5f96d15fbf97fade8af128cc8e75ff63b7d2fac536467bcbf000951569414a95034a447d6b1863b6e4dff0014dce71ce0015c4e71ce, 0x225ea9488fad6056e4c5b2d8252f2db96c845ce2308c020001d85c8b716c002ceae00cb00000ab4a0ab28770f31d2dd287acf2b139aa89872f554abd9b53b94e5ec000b41670790f2001682cd0ee1dc000112f52565455a, 0x59eb902a8550012565455a5052a540c96baa3aae788fad756c0897a2fd7b23ba875091d2f32dbc02152565ed55168a6e5ef4eeaa65dcb95305f8002cda381502a0002fd2a2ad282952a064b495b9f756f647750f1d300040, 0x4e6aa0525a24b5306612a9a3a001414749674d66e2775532ee5ca98148000522d75a43368e9765bb4b96e52c04e06d6a8270015aa8d2df04e09c002df2ec5d8002828e81542a4acbdaaa2d14dcbde9dd54cbb972a6300800, 0xb04430542e04b58e95fbe6b6adcde4be14b800112330660002818eea1143ac110d4a6ad282ad7596adde6c037c813ad9a3a5c096b1d2404c8afada19b79051df85aa3defcdb907af7a1b183a5800140c77508a1ead4ac, 0xa523a847d6bab60440ac7750ea123a52c1a8404cc52e95947539aa88d0293016040ab7b66e1c055360a6099fa580008919f33e0019183d04eb24df8cd65b6d9325edc07810002df59cb3cf987810b80c0017c2d97d5ce602, 0xaba942d13dec0e73c4a0c3b678200057460381c004ac9669cd5425a97b63e5e29cc0c00160886ab4a0aada875091d256273967812345a24b5306612a9c08002f5a6463b8140017e92b2a2ad282952a064b5d5bb773d60886, 0x19b7905199781eb56b403d1ef5a5995351296f704000ab72b3032a8a6b2f6f6aba57aa1662e0b000b0428d5db4465c66d825b45dcafe05c0f8244a60a0015bd9c6090017b1608865034a6add2e6476e6f9e05c0909703051, 0xbe844e2a13739f7f19960d000218518855aa2507bdbdc180007b8f65ab828004a892b73ead282952a064b5d5a597b0bf5db58221a948ea11f5aeb2d5b0220546a101c05820cc18336f09413ad9c1582cb812d63a4c8afada, 0x2bf7cd6d5b9bc97c30700095156847d6b1d4a0a54d29be4b670502758221ab2d5bc1b8149915f5b4336f25f8bf303c1ee0d0012a2ad08fad63a9414a9a537c96ce0a04eb044360c5b457ede8af12880461d2d5aac741401d, 0xc14b6488df21a8407012da7ba214e3d2c000252f188507ab269600092b2a2ad282952a064b5d5bb773d60886a523a847d6b02b4b2f6608be409d6ce0ac1a7bf07605b7a80461d2d5aac741401dbea44d91937bf87bc00086, 0xbe05f0b65f5bf9790e740e612b6964de5222f79f5ad943567110e0a87111d78a5116689c53b8e0300001d38e71c002b621a434002b69a4bf8000f797e92b2a2ad282952a064b5d5bb621a948eab9e23eb581102b6e6965bd, 0x1a84057439cbcb7d1eea21001256e7ca8ab4a0a54a8192c056eddd5a58060dbad9c18b68af886c156f4bf2c10237d58e8ed5aa8046a101c04884001ef2fd2565455a5052a540c96baa21a948eab9e23eb58180220680ab23, 0x92b2a2ad282952a064b5d5bb621a94dcf11f5ac0ad2c0306dd6ce0ab7a25110dc94420024adcf951569414a95032580addbbab4b00c1b75b38316d15f3de23eb5d2910d82adede31282bc1397e1d404510dc81d8b55008a7, 0x3b6b6132d56e4319008005903316e38e000054f7ca8ab423eb5a829534a6f189415e884bf49550325aeadcf58221875011030cc8dbde404eb656d60a2bf7f96aa0114e35080ae8c04e72f2df47ba8040056a1ce39c001ef, 0x2fc000f797e92b2a2ad282952a064b5d510d4a4755cf11f5ac0881536e446f960e5b435080de4c04f74e3df46205f8001ef92b2a2ad282952a064b5d5a523aae788fad60440d01512839ef1a0107b7a413ac971c6def95e4, 0x474002ad5e5b72ba1e08a7a58000dbad9c1409c4355a505596ad8cdbc8b2efc5f932f59eafde2596002bfd76b00b2c0022192b2a2ad282952a064b5d5b9eb04435291d423eb5815b725f813ad907b829659202657ce1b183, 0xabf648bf000a50de00e0003df2565455a5052a540c96bab76ee7ac110d4a47508fad756c0881a02a8850097e03060cdb8275b382965ada2bf7f976ad5be97d4a7df7038f76f2d2c90e8e9fec694a0946afde20300028da3a, 0xa802c058000aa30c0700b0f202c00495951569414a950325aea886a523aae788fad756c088153de062f6477b92a1ce396c1291d1eeadbbcb6e4bf3ff264c2af21ce5b4da088e0a5b20600028436e661b201c22e712b0308, 0x12a2ad282952a064b495b9f756f6477508a1c088901554a47508fad756c0a96cc057246a601bcc7bc004a8ab4a0a54a8192d256e7dd5bd91dd42287022240555291d423eb5d5b02a2bc4a5c9c0202ef35eb1a8e70bf000, 0xae8e55ca800a347acf5800ab4a0940dec8eea1e3a6005b6a1043529ad756d78b6824179565bdda3b7b6565e68d0aa2f40a45c56d853d2d6f00029bacb5960002a0317bab2c001cf240c28900001b836d6aa2100157ef1201, 0x10d4a47508fad60640d0156f060cdb99804f79ac90bfb6180528da2a5ab56e4c5b050074f5dfbbca44c9030826f0ec8b94672a8e11d1f47470849127f8a00640057b8a114000518ad8488910005be7d0fa000a368e11c000, 0xc1d4bb02e042fc000088181552565455a5052a540c96baa3aae788fad77b23ba878e9800bf1ef0336e565bdd6c3476f4c680320000c1ef951569414a950325a4add5b9f7b23bd5b508a1e3a2db402884bf600022240555db, 0x9809e0bf000af04b0f7800ab4a0940c7750f1d142086a535aead97eb9271e2ddb96466dccc2d964382ac920154c252de97e000a063ba8450f5694156b2fd79ad851d2e163e584be4f0aad54cdd9b94d4bf00058221a94998, 0x84b6c0f792b01202142b780014709592b000a0943a84bcd6c0f7805b242fd982d507a07571378000064088181202aa4aca8ab4a0a54a8192d756edd291d573c47d6b02b1dd43a842fc5b3015c91a979ad851d3de5c2c7cb0, 0x58221842e065b4a94afb1da3a00140d2984b569415f4747721eeaa6bcb819d2ade74600104ba574a0030592d74600142da201002000019022060480aa92b2a2ad282952a064b5d5a523aae788fad6054be16cc0505c6a378, 0x53932c6d000951569414a950223eb5d2984b6c1608861d556c040074020268e9ef128e8e96606b7a8a06d31d5b3838db8080012a2ad0ea50423eb5d3554d722960005034a612d5a50556d008093dee8e8ed3554d7228e800, 0x330c8db95e9a5c0025455a5052a447db0b44e8e5e27a4ff31e8e800951569414a911e9cd3c4c07460025455a5052a540d2911f5aeadc25b60022aedba50b6886d27895f3125daab5312e404000951569414a911f2f25827f, 0x50325aeaddb10d73ead81102a060480192fcde0042875091d297201a5980d6d1115b382ade8ec1d6b5404000951569414a950325a4adcf02b76eea8180222400c97e6f002142287034374550861d423eb5a21a3b79a345ad, 0x63b7d5bc5a2bcc4069752e0005e8cc4176460f697000951569d1da99b6de0005674025f80060a58221a5455a5052a5408ea11f5ac0c47450f1def65feb7a252ff8c263b722fa819000b6d530ebb7a06000495951569414a9, 0x2fca16948ea11f5ac088af1297270080bbcd7f46a1012f4e72c000092b2a2ad282952a064b5d5ab75940adcfbb602168d2f26e4e4932da2c22ed6b2d90325f942dbac14b4d60886a523a847d6b0237fade8af1283b2ffc77, 0xbd91deadd6502b76c042d1a5e4dc9c9265b45845dad65b2064bf285c14b4c7508fad6046f30d42025e8cc6028d0dbc53df20012a24adcfab4a0a54a8192d756975ecab75940addb010b46979372724996d161176b596c819, 0x325f942dba03ab4d60d291d423eb58110354baf66008ef602f960117e946d15c97465b1ff983330db1b201c14f6711446981f2c11d1ce8d715d2bc57000b8d2ba570015ee2bc570016025455a5052a540c95b9f25aead2e, 0x2b2a24ad5aab7596e7a82952a064b08658376eea808a5e499688bb26eb696b1392c2b67050192fd6ea2ba848ef7b0aa8ecbfd7000400092b2a2ad282952a064b5d5ab75940adcfbb602168d2f26e4e4932da2c22ed6b2d9, 0x8120012d1e785d73c0020985d0b80005c85d0b80052b3f7700005713f67ec0051c5c69a134000a5c6cec15800015d8d99b30015d8d952e000aad54cf792c0028150558325400501a06b0634800a7d5022b800a754f00c800, 0x5513de7c277aa75524928e9eaad6844a3b009a0108158125f0d01a98e102c13a274997b2f90000969ca355ec000b8d2624c0015fe05c0b0009ca05c0b00012d394708e0000891a9352002b69a0340002bfc0981200139409, 0xa7d1a64ac969e4aa1425cf96373c005dba0204404019a7d1a64ac969e4aa27adc04d0a125eabd972a0a7bcf84ef54eaa5cf50b59eb2c9251cad6844815392d5535359117cae78000220200cd3ebb71a680c9592d2e5414f2, 0x6f8326fb800adc324648005c632464800a50df1be000a6e0cc1980059a0cc19800bb74064a8110100669f46992d3c954282b9e06810c57a85512a2d468f4a1e5eabd9631ce7bcf84ef20553535be57c8005dba0204404019, 0x2c34befc8001297e2fc00038e5b1b25f8000046edd010100669f46992b25a792a89eb701415cf0340862bd42a89516a347a50e9a27bcf84ef1f142c73962a96f94b54b50b880890924a395acbd57b4215d58002a680d4c0b, 0x100669f5db8d34064ac969eb3c9544f89ef601345c0108b040d0218af50aa254502aa093bc81b9f51a3d47c8e6a1d42cb154b7ca5aa5a85c240809c47c20cefbc04bd77e03be0561f7e48e2da24c054005372384700015f, 0xbe40000ad05a08b0a810110100669f2ac55b3dae780003404404019a7c0862bd42a89516edd018d325560c969eb3c9544f802b56ab9a85972af65ea84a911eaa55514f95313c54e926abd5ad50a0e054005514f89f000011, 0xbfc9be19ab3bee00104c338660002e43386600295a06bfc0000ad05a08b0a7f8110100669f5cf9e940953d735112ed5fcbc5075680d0218af50aa2545a9152aa654e8f91ce7acf8aa49d93e554b3f316a85f70013fe81200, 0xa08b0a7fd02b9f3d153cf59ed7dd414905632f284a8957d2ef0200002b416822c29ff40af92a54505c2ea60100004404019a7c05682d045853fe815cf9e8a9e7acf8be5766ad5735112ed5fabe978a0efbc908f4a3650d09, 0x9eb7dd414905672513a4f656206810c57a85512a2d488e752aa654ec032c144cbb57eafb02606aa14180d0000220200cd3e02b416822c29ff40ae7cf454f3d67c5f750524159df2bb29beff433c0c000088080334f80ad05, 0x9e8a9c0d283978afe586019f13d6fba82920ace4a2748ff566a9c8aab0a830350b8faa0300800aa95570300002b416822c2a0515cdcd82c08002bb1b9372002bb1b88ae000088080334fae7cf89e805682d045853fe812a7, 0x50524159c94034a0e5e2bf97781300d6bb714887fd7da46642bb98f8fb21e96d8251d5f8dfd0b226b649b94a1e44e70437a1f40200056e1f43e800090154e6304000af15d87f8ff00005682d0458540a7f8110100669f5cf, 0x274acb662e2002b6d1a2e25640056aa342744e800a355b0e801a00002294d5aad65588d906022d95d4de5278f71b04af1a296a58015001460ac81100004404019a7c0840ad05a09765615029ff73e7c4f454f3da7adf7, 0x9082316a2ccacf57eb0d930ae2020b0c926931a5c2974e73bae7800a384d09a000ad546c5c0b8000741750aa120e74e80009515687528211f5ac1fd9273a404e80005be2544a800a30578af000a315b48690d000068b8971, 0x200b80f3c8784e21011212a2ad2829534a5662d4908a9a752a55b60584610d2445789f94d6ccea5d30f528d7c56d2c9222b644a9d0688d3ee78d1638740000cc638c700008d638c70000161702765455a5052a6b2d5b, 0x74290c5c184b9e8611220f06ef71b03e65eb464d4d9288009c53a2c6ab7dcf79d00016a657cef4f17dc002c86aad540053706e0dc002cd06e0dc0053741e83c00537430860000b8308d9ae7800adb46cc218400146d21a43, 0x1e240e21016cab316a48454d3a952ca8ab4a0a548ea11f5aeadcafbee9e14bcb09dd4cc1a2f4b2557ec9d617420028da41482002b6d1b2fe5fc00008951569414a94f405807890202710b8ad4908a9a750ea11f5ad661d0, 0x9e010c13ac971c6a6f881dbd08a590af05ab2c0378c24b45a9ff000afe5a8b50004e546ab6bfe8485a8b50005a0b802204400003c80ca8ab5596adad4598e8700d67abf64eb0ba10012a2ad0ea50423eb5a94b4579b00800, 0x59f5bd051f30f0cf3020000100511f80f3c205cf24a8ab4a0a54d2948306cbfacc5a9211534ea52c9e8808901d423eb5bfe5e964a64cca4b41bef33fe0012a2ad2829534a5662d4908a9a752a51d4b6c47d6b01e1101e4bd, 0xab43a847d6bacb806b3cb8b1e8312d3dc7fc0029ba0c4180000408c95023c0a0175a92115355a1d4a0a54acc9d4a9407890202710f09e402b4a53d2963a08fc5997f48306dd0a77b5289dff2c94fd812788443a00016face, 0x8c4001662d454d3a952adb6398116f2daa4e00293d71a70468e4309390002ad4af4f12c299cc74fc9fefbe0b00003ce2101120b316a48454d3a952ca8ab4a0a5481411e2ccbfb657fd6a657ba14f09fe584c7a66e84004a8, 0x9d4a9407890202710f09e402a058b8d295b75aeb2d5b3a0e8705e017fd59eafcc697158539d8fb269693bbdcb73794e45270ae1fe1cc5f8c48dd2e2e28a30591c8150015ee28c51000b912e25c000b811ba370000ec2e462, 0xc0ee78553a1000b3c23847000b34308610015bd9db3b0015c4f61ec000b516655fb27584e800002803c48101388054b6896394d940a800a355b0e51ca0015b68d16d2da0000408c95023c0a0175a92115355a1d4a0a54acc, 0x95e9e2580155034a56dd6b118e84eadfa272b69ff111c0eb647645f0016c0714257fc002b82df3aa7540008f9515696a48454ca0a54acc9d4a9705a7abee9f80ad295b623007e09be27b16d2c9676444308475b2c204a93f, 0x308000ac98421ae78ac80084af71f086fb7215d90b30a4e6a44aad9a70002ba304a4e0000455a5055adff5b027379a12bdc22c1bedcb08286519d4c620015e08b116001468fd1fa000b316a48454d3a952ca8ab4a0a5488f, 0x308000042cc5a9211534ea54b2a00788f02f568752829534a5408150287d8fd0962da729b2c62b1e2a96dd6bacb56c0b4afc0359eafd61b272e13d296992a5d3f4c89e34e0f79597e40689121806ee79f78b8a32be223844, 0x54ab6eb288f11963e5827895f806b3cb84f53254bcc805f6ad6f14d5b4c6ef8861660fc8000cc636c6c0008d636c6c000080287284b0173f47d8b6815951569414a95034a5662d4908a9a752a51d423c07b658c52c0c2278, 0x394258b68155034a5662d4908a9a752a51d4b6c47d6bab78052d55fbcd58417a16b264e40ebfe5c4bd02185f642cc28c9a9393145bda735e80016fd703927240057042c8580000f22e0565455a5052a694acc5a9211534ea, 0xab582d3d29641f7dcfea7e33f32d7a000af6fe8fe800598b52422a69d4a965455a5052a47508fad756c0798422efca99af4b532bf05ba34f57dd4bcee3fae86c955fb27584c20005be7f4fe800951569414a9308fca99814, 0x146b9d6d2de8c4002bdbf77f40000400f3083500aca8ab4a0a54d2942205ed69961d5671f5db9119795845e102c5e8ac8143945b5662d4908a9a752a5ab623d3ba78960bd0cf582b6d57ec9d617e4002bb19e33c00152cb0, 0xbcac22f08162f45640a1ca12c5b6adacc4b467ac15b6abf586c9c624e72e107b6913a2e1cf4132694e0002cc951569414a9a536e56a4845b6232f29c801e612438143945b5534ea54afea8c9a904eb6513c5103b7a16a8eb, 0x951569414a9a52b316a48454d3a9528ea118846ce3ebb737958402fbc2fca57d38b1f2e13d20f990da54b89d171325cf5a226904df9000010b52422a67e52bc079841a80565455a5052a694a1102f6b4cb0eab38faedc88c, 0x2c054079841a85e8ac814394258b6d5a5052a540d2911f5ac465b9bcb21d8460c9701b428c25c18001682cd0da1b40027a41eda45c4508968a70600013a069b4d380000200b01501e6106a17a2b205ed69960287284b16d, 0xad709606e0fb561be64297992702968cdb04b26bf03d14ef368c8b00658400057059cbc1b0832064000462ccc1c4b62ce0f0014dc8d60e000a96b5d5d38168866c255b41b56f5abc1a001662d4908a9a752a59612a2c7bf2, 0x9609e30660d9709e94b610b453253f4f1c222e1cf1228a112d2160c000b8121242000021b4a184480ddf42f8a3211223e110012a2ad282952b316a48454d3a952d8f11f56d6dd29502054079841a98365c27ac18fc8bd0ea, 0x81aa0612bf2908b6e5c4c64e6a5d1646298ab270786fbe2c32310002b22e209b9e1924889a1fd9709cc648000100580a16d12c7280a80f308350bd159a70fc8cb4a8ab4a0a54a81a52b316a48454d3a9528ea5b756c47d8f, 0xad756c462ccc194cd2d19e81b60adb55fac364c64b6944918907a187d1464d4c4704e89e3100002c050b6896394054079841a85e8acd381192a2ad28295383299a5a33c325b492273d60adb2cc5a956eafd61b2623eb5d29, 0x11e03cb6896394610cb0d42f4565f95388c56a657e0b4f09e94b4b05e93bd3f4cb33e7f491224430e79f45193530f413a2c308000040160285b44b1ca02a03cc20d42f45669c3f232d2a2ad2829534a56a48454d3a87508f, 0x4f0a5e772a59606100ad2902c0504600f4580f5118aa2f48dc20171226c20ae13f760bd0005782b85700015903513d11c4b3fa5fd11800ae088d11800034489cf01a0000200aacc5a9211534ea54b2a2ad2829523a80b014, 0x89688dcc0b82784fda9b9d16688c002cc5a9211534ea54b2a2ad28295223e57a78960b6c4623708044dd0e0726f7e89cada1d84456cc4b000f721a17a7e4002c1028598b52422a69d4a5847ca8ab4a0a54a7abee9fa65caf, 0xab56a5414a95993a95288f95e9e2585333a06100ad29ad688d64dfabe2e842960f75ce909e223001609662d4908a9a7529611f2a2ad2829529eafba7e9972bd3c2979dca965818402b4a47556b02c0504600f050bd1f95b0, 0x52542d38ab2b6ed4c002e55c69c538800af6ff17a00095156d6a48454d56ad4a82952b32752a511f2bd3c4b0a667414b27abee9fa65815a52b6eb588c4476e6f2b08080149cc2f45937c584c2425a88c004a8ab6b52422a6, 0xafc67e06ade07af3453d19160bc1a9800010b316a48454d3a94b4a8ab4a0a54a7a02aa947508fad756c0b81601f6a657df74f0a5d3f4b09dd32e999d08bf648cfa23423671a9a23000022ad282081648ac996b5afad07af4, 0x73b8388db938be001e6a398a0f509144b000331ea3d4000448da1b40015b87a0f4000e852d19ebccff0004c9990a5dd080002b2a2ad282952a0694acc5a9211534ea54a3a96d88fad603ce05a2c034b466d8284a5e96d2c9, 0x9529e80aa81a52a94752dbad603ebf1bf226b649b9391d8ff01786f9950965ea5ab1f2c07a1b4a4e1122f8aa2f4decda0002264dd7108f95156aada236a7596b39d04eea0a54a7a308055662d4908a9a752a502c0504644b, 0x9d4a9658582951569414a94f43a8078aa2f518868b606d883cd0bf58c4002bdbf57ea0000b00f2f42a8b88148c446c833658c4000c2015118b31a7bb029b1880008f95156aada236a7596b39d04eeb316a48454d3a94b282, 0x960d4d4b4ca52f2f6add65ace7413b9845b605c0a60ca4e15c400448bee740e91b20cb55c540b430321c93920000edc9392000b90640c8000020788ee1663d068b9d272e08ab01122cd2306000076e09c1000598b52422a6, 0x11949c2b88008917dce81d2ac46c830115ab4e20585a268321773b20fcb7a4a2ed0f8168002d00f81f0002d00fc1f800209764ec8002cf5c81682d00002c054acacc5a9211534ea54a88e5455a11f5ad414a95034a612a5a, 0x73a4e4ab11b022755a45e50f9464193610be7243f05a0015bd9e07e00107a239c90f80000400f7253980b8dd02c054aca2395156847d6b5052a540d2984a96a422d46a6b31534ea52d3294bcbdab7596b39d04ee6116d814, 0x1663d068b9d5aa4e4ab0111d63909bb485b24fc88b5e6bea843f000010b316a48454d3a952a2302b2a2ad08fad6a0a54a81a530952d4b052d2f5a9ccaab7596b39d04ee610752db02e0504600f8c4e486ece60b42cc7a0d1, 0x1642e16ab6918483d0c3dd484001700b2164001662d4908a9a752a596023e5455aab688da9d65ace7413ba829529e8c201608890b022e25b512d6f0c8000022422d452eb31534ea52c6100aca8ab4a0a54817028230788ee, 0x5e1683f0aa2f45c4643b0764434888f45b2b547585a00046c8336521a000869227ea320002cc5a9211534ea54b2c0c201502c5643f0c873a9083f00002c0508311ba706100aad4908a9a754a8ab43a847d6b5981f210519, 0xaf46464122000235960c80012a2ad08fad6a0a54d2902b034c2484118b516639d44eb26f8c2475c4b43f00036888da9acc5a9211534ea52d2a2ad2829529e8c20155034a55288fad60580a08c01f32a12cbd52e96a584c8, 0x5a8b6e5455a1d4a9a75282952b315281530956d11b53acb59ce81b40b41013d06f7429680788fad7798cb5ad2444188d8162b223064b6941e8601bc595f09082bc2d1920028e25b484000041062363c4770b36e50e43e0d1, 0x41ebd0fea924e72525f068100c53022de5b405c0000801e05e5455a50423eb585a0de3a911ad49092a53d35374296af35ad32c0580a8402b26d2add65ace740c22cc54d3a952adb02846c831221934e06480001005242017, 0x9d4a956d88cb56b78a6ada6377c430b300b40000408f95156aada236a7596b39d04eea0a54a7a30805540ad4908a9a750ea5b75ac0b81602823007acc3681682006f2b2e852d5e632d6b43f15623641864a11b38faedcde5, 0x308055414a9a52b52422db11f5ac462cc81a325865f13d8b251383d840c211613f244488002c876248800015951569414a9a52b52422a69d423eb588c598b7896ada8497c46480002f2a2ad2829529e80ad29598b52422a6, 0x3a12e14bd8f98a96a128c90dec32f8ada5924456c8955d42a9ff40d0fc4e51391b0b485a1c8140014709805a0000556a4845b623007a2302e1692d0c9244c30555f15d4b684a9115b205c0001795156d11b53ab5596b39d0, 0x5052a540d295a9211534ea1d4b6c47d6b118b32128c9bccf7037db9bcacc190df1a326a56d2d929625489ae7bd1035dea3102e0000aca8ab4a0a54a81a52b316a48454d3a952adb11f5aeb2d5b02823007817c16d4eb3cc6, 0xa820540008c01eb51664a811e05a4255aab75ad532db5043aa754a954a0540a0d422e05cf792bb5382dd19d04f53bec951d4fd81cb887e5b26a488b215b4186fd33b028000760eb5aa1f80000801e050a19171a80565455a, 0xb04052b9da9aef2e990a7e02f31c0fa961c94456a8d3170074593605c444c3120e0500f49bc1989e8c464800b0a082540620014dce10200015d00f81f0015bd8181f000b3c310170000200781403207c10015a860580053f, 0x7cd48290e0e6204c24125381f6f82314d000b515355ab532be3aacc9d4a940a60b4f09e830cef52e9fa8701f1a64c0002df3d0488000085a8b6c462a69d41f96c9115b57eaf8e09598a94df9a901e405941e73c271048475, 0x5c41888a03d74c5f49694d0015fcbe97d000b7cbec0e3e65f4002720970023517d2fa000042d45b62316c9115b57e9535f1c12b32752a537e6a40790165079cf09c41216323ad8202956aadda9ad75dce83212456e431de7, 0xab55dd90de726120adcd6b29a47c853de4a64c0000085a8b6c462a69d41f96c9115b57eaf8e09598a94df9a901e405941e73c27104858c8eb6080a14d8f448ab9da9ad75de5d3214fc05e6381f52c39288ad51a607459360, 0xb164c0002d4118a9a7507e5b24456d5f1bf46fec12cc352a956d80f8eb6330490165079c649228f556ab5d7726179864800010b316a2a69d4a9407adb1181f96c9115b57eaf8e09121630df9a9202ca0f38c92451ea3ad82, 0x25b091ee86229a0004600f5a8b3190bfd25a309862d522e075ee11305a52af31840003256a08c54d3a83f2d9222b6af89bfb04b30d4adb02803c809c4642ff5ee02d25a30831114260b56b981d164b89cc83d29a002bfd76, 0x37f609661a954ab6c079961a85eadb30cae783896a82ad613a08c81660c8cc20b20c54a49cbe83680d64b9e80014dc1a8350015c1129b4000235921840003256a08c54d3a83f2d9222b6af8acc352b6c0794d3083518660e, 0x92f26a3ea8309a0000404eae7661664ea5b26a4dfaa502803d6a3e6446846c38bd7d1544015a0bcf394854e407d39912d254b62c17a000074e1d2d80007511112800af6fa91180001053464ad4118a9a7507e5b24456d5f1, 0x756cf000498938b0596000010b304660e09d5cd4a5985a8a9a752a55b603d81ddd9036805ea89931245b031d06aa7e734a04b686c6f386648002cc47a09ca9ac384d49f80e4c30300120a3b28349e0028e2cd5c6b9426a4f, 0x648002bfb80700002b6d1a2e4da40020975ad7c0000802803c554e61bad6da4137a414849cc17164d6c002905456315100001003ca19175a8a980a2cc5828019e59f6a74828936028c376733486bc00271c94542d4c00209]
private def sub_c_0_2 : List Nat := [0x1bcd74a3800590d2da58000103256a2db598a9a7507e5b26a59084eae6a52cc2a537eca0461115b57c40a00f5e983986117286c92a8864b0e4a241289658215af48f53d2955129fa2e519adb60a41485af98216ada6ebb80, 0x9cf3a0f987854ccf43c00001053464ad4118a9a7507e5b24456d5f15986a4dfaa55b6050079e8650c8427598ae6a51920622280b63d303bba00a40da017a0f944c9892379cc160853e2aa7332d2872820bb4b108a78a38b2, 0x91e86c87beb10a00004182118b648880f700799055df21f449228005a82c1c72cc15c3a60dca147967c570005c09151e000736d7cf9a0a000b811e1f3000790f35143cc002959e63cc00150a9f94a7a0002df59cb3eb7a0a, 0x2064ad4118a9a7507e5b24456d5f15986a4dfaa55b60500794d28e240809c43c2ca1909e709d662b9a948f55443202db0e4a17a36090583a90521512cb1ccba63041e0428b223eb54f41e64142b922d888367ce4a084, 0x3df6ac96e0eb455cd414769604456d5f1028cc0273dd7ff6e48a25290f2041e83e4f0e39d2cd403a8a45720b2731e90b10f0becdcb69f67c41e0a3d9a29b25ec710f0015edfc94d000b8d339470000ea2610f000448ce0ae, 0x39071096be021e000040c9598b51534ea0fcb64d49bf54ab6c4600f10a7bed125aae71dad5b285058389699621e18a94bdd7d013991d8e06b25c4280001003d662d454d3a95287e5b26fcd4adb1922152d3282f4404cb08c, 0x5b6b31534ea0fcb64d488c222b6af88858ce05291da1192a94dfb284b443e9100f64e15b0712d7c1010e204c84815800008598a9407ad47322c96a8c2808132121e13390983c0560ac002133a62666700008c01eb3198309, 0xa4719e914d45993a952cd521eae27958010a1596d80f37e6a579b2864f822d803322ef84c58009e73dd5b90f000b9571a6a10a001662d454d3a9528140fcb64dfd8210a15864cd59a94ba79cf756e1580056d316324002d4, 0x56f702c0056aaeb6c07d8205091533a5a3df68a3b5ab6515cebeadea32b6afd5f18349a800475c0e9e2d84764ce000429e6c0c82ab9a948eb81d3c0901c11da172d51c491400282aef54d05000aff01cf30005a8a9ad0814, 0xb4499c0026a2ee62c13ad454d6840a5238cf48a6a2cc9d4a966a90f57160042856aaeb6c07a82b529dea9e063cc968f7dabc10b7979adaa32336f88288349a80018b5b209d6a2a6b4205291d225993a952cd59a843d5c4f2, 0x9e4adee058010a03e968cdb04b6abf1bf5bc44d6c937272914f30d4202baad5c2e1c4914005a51c0914002cc5a8a9a752a59ab35087ab89e4adee058010a15aabadb01f684c5ad94d55cd339e648aa5296e071c062c00267, 0xab520953c97930a15228000109156a2a65b6b32752a50ad3566a26731643d5c4f256f7004281602803ccb0d42025eadb5ad85d1d703a789cc3763b3721c548290ad581b215228005a8a996dacc9d4a942b4d59a899c87ab8, 0x9a8b32752a59aa43d5c557ae6a093bd53c0d2e54ba999953cad4c81b0720939c7a527702c00855b6230079e61a8406d5ade25ab6a15df14ce0016a2a69a8b32752a59aa43d5c4f2b002142b2db4ce914f32948eb632d4a78, 0x904a654ba739951e949ba14ce7bed5e0e5bc4b56d0cdbe29a97a090388bccb8d19352c920a02749889cbec350c45c400209648c900005c864c90003370becc16c5205e8000808ae66e09c198437c50ea8ca6a0009156a2a6, 0x4b494ad3e0e25a99e0aa4c4d4002bdc4a4ce0000423f47e0000423149800031523a40d8122800010784c58000acb316a2a69d4a96abadb02823007cd59a80784290fb00ae2795c056e62d22d735056a53bd5390381ac1cb9, 0x974a5eb9a8254d55ea9c81c0d60e5cc82555242c6aa156529940a798f525e61a93508e867ea8057d42d5f00010aa09662d454d3a82b2db01e404482f3352b6451ad503b7c68ce0731671152d571196015c277aa7207031e6, 0x5aa074898cd04f466ab8141191eb035a541554c96b6dad74829097d2fa002b9acc5a8a9a750565b603c808905e66a4138cd0517c6fd519c0e62ce217154a05042a6a57d5aebba788ed2092d2897b908d05a4c47f0e535000, 0x19c435cfe0e25b0e15f00019ab6d536075f4d80169306069a8005735043356a2db0aca9807890c0e405664ea54b55d354b03ce968bed5b3a09a55c52e4ee79aa9e062fa001412cc5a8a9a750565b603c808905e66a56c8a3, 0x202241799a904e334145f1bf5464e217154a0515f52144cbe9b042207c0f6dc82d2fa0089126a2fa001662d454d3a82b2db01e404482f335209c66828be37e80a1c448b4670398b2e2a944641a8329311fc222fa48ad126a, 0x4d4519d4914a48d81ee0bd2511da414815125f4000082869a80001401e240809c448ab316a2a69d41596daf335209e8ce07316232fd0cdbe20a0bed228cf06a0cb99aee9330712dae70e2d117d000b316a2a69d41596d80f, 0xb4126248a9f940d75af0355dae000000823ed780038370c86dae800011399ad800a3849d9e800a304e89d0008ed20944af4000968f7dab57c0002b2cc5a8a9a752a55b60580a00f120404e218b3c981d2297d5b4b7ad3aea, 0x90f799d5800598b51534ea54b2063aaf4aa25f4b88565b605007914274e01c38d42f4ba9cedae44c2f61a392000020cb3870000508a2cc5a8a9a752a59031d57a557aa354f032db02c23007de667a2f5b04866b637427573, 0x7240002b2d454d3a96d81401eba85535bb48ec9fa800011659d9000598b51534ea54b2063aaf4aaf546a9e065b4b79648565b603dc93ab5ceec243bb1bcd70e983ab000020c13b10015441f03dab4009d800002803e908bd, 0x19c5a0002e54923640000811c2380051aadb5b28c56aa72704471686c68509236069036447000ad546c5c8b90008fd20bc17560016a2a69d4b316d2de5925f42b2a55b605007c7557ce49d5d205ceec1fa8d44d4915a235b, 0x1b2000663152d00000b17101e9a8a33ab2fa1596a2db54c050b41c1498d120952019d034260d9a4e36400008b10704000162e203d35146756350be8565a8a9a752db028ef5e0d191726191a2f311d049adc0d098365a2527, 0xe480a00f1a88508a1287b88500000f4d4351c92d454d3a9662da5bcb242b2db02836690ae76880f5add5aae781db02455280b6e25e642800007a6a1a85f42b2cc5a8a9a752a55b60506cb212d0b9e8cd87a40ef606a4c, 0x62a045a4011000159662d454d3a952adb5b4b79c9214b4eafad84af9611d93c214000e496a2a69d4b316d2de2fa5c42b2db02803d0a2ea154d6d24bf5a42899a239d62a850000082acc540001401e4509d12873afc913249, 0x19c3b8598c582946579b6f70e9240056e18a314002e318a314000081dc3b8003817bb48290d1981ce480001401e2a924914274f75ced1944d0f52480002803c08e080c5481b0c35a329240000f02c375ad8aa0294851339d, 0x700c3135344724705add866c0fd400008b2ae48002d45b6852fd2a62fb7c7048565993a952a5ab451dab9a4917a13ac3ad8492001662d454d3a952adb4297e8bedf1c1296a5808c57c4b7071ef2e21580a00f492e4905b8a, 0x118b3096e0f84818a00000492b510a5f12faa9aabadb11803d66551aa7819fade61a8c3096e0f848189fa800598b51534ea54ab6d0a5fa2fb7c704c815e954524b3719a1580a08c01e2f6982d809c132b98028576d81f12d, 0x20c5fc6cba673f485c95196de3640000835a6b4002ce0bc178005f154cb6efd56bae61b8313306060b59c00059cb3eb786e528ce0370007ea9256a214be25f42b2db02803e0030c1a89a9ee062228e986cb92a42d1203800, 0x85066ad45b77e95317dbe3825fac07ad75cedb12802c05007a6a28c366902456b6375a40d900003d352d44297c5532db2fb7e9fac07ad75cc370cdc136d89424966e5c42b2cc9d4a940a08c660c0c2605e856798969ad, 0x5b2e48e0df11470556adbc03afd400014a4018807816b38851ad8dd70c924000084228500017d598b51534ea54ab6c0a08c01e852fd0cdbe38259ba497eb01eb5928ae76d99c0d961983896be6857464264116102a9228d9, 0x5b6050462cc70e5ead6beb22882e43d2144c045ceaea20d8396f2dabe307a8cb676de3ba0380001e05ace2140c4925fab87b5afadfa8000294803100f42845cb8856598b51534ea54ab6c462ea5e78396f12da326a5c1ada, 0x220020380f1b28508b97d2e2159662d454d3a952adb118ba979e0e5bc4b68c9a95b4b66f88a35aa07489937844e561743b8a89b6038004988fe0f42e000e48e0dbc82b088000d97ea03c0b59c42845cbe9710acb51534ea, 0x22e853043985d4bcd2660e5bc4b68c9a9880b6813dfa19b7c41440e834ce20380021c619fa800a355b68c17221ce6c870002fa5c40b01401e3648ba14b38fd6038aa6b637408914274e19ced2147e906218d900003f04011, 0x25a8d21c439000b316a2a69d41596d8d9b42bccd4827a3205291c67a445f55288c01ee617524cc1cb7896adabf4336f882881d0660d4326711019c000010736190005a8a986cda102948e33d222fa159664ea54ab6c4600f, 0xb2adaa2500083d05d134440001f28cb687df0e43e00001087a1c8000f90f50587c00101d6a2a61b368633814a445f4b88569d4b6c0b00fc0ebce8cb384d47bca33ab8729321707c39282e1eb380000584600f598ef5e0e0e, 0x2c0504600f5985f46cd228cf48ed08c97eaec603b38154d6c6e8114d4519d587c393838e444474cbb6251d143886dcd9f3896d7e4a111108268088000102684d0000c818e5044b0015c10e21c00146ab61d13a2000041cd, 0x600ba96f12d5b57c451ad503a44e1113772a4ce134150988fe1d04c000020851d6000240e238a2fa0000a1710221f04d0565a8b6c4600f598727073a64d4ba9860901b2000041f61340028d1d60f8000b88565a8a9a752db, 0x22258e50d92fab51534ea2dad9e8c8163f40503e2cc3ac9a98ab080982a9ad8ddc1070e90a2607cdc9e49a8bbeb79af84c000448d41a800003d3535e598b51534ea2e2044e50960ac5b5b39a95b34640a07c134a956d88c, 0x6cf464d4ad92fa131d494661029b03aeab14b7896adabe228d6a81d2270889bb9572760e2a23f8751444284c00005aef80f28c09c0a08c598d6c6ee08a420f5a255a2a029853000ad546eb6d2814c5e1ba8a600003c2b171, 0x10a0016a2db0aca9b03814098450b88113942583e16d5993a95288cc1cb7896b67b14b6a8c9a9be2b6451ad503a44e11137706e5690af481c2f44280002c5c4089fa3942580a07c1345b42b2cc5a8a9a752a55b6230078d9, 0x2e2044e507c134a9a752cca326a4138d9392cc1d041708c1141f03d9383640000f4d445c6a01487a3646c800a454851334488e450553601b20000b01444c8fd20c1b14c000b8811394258b68565a8b6c078855d43508bb65, 0x98452921177ccb516db2102c519350851ba5c4089fa134159534ea5994841f43c2f0e88f9986928d8c4208643886e7ca4100003d350d4028e820b978a430f0fb000011390bc00001e9a842b5b5a8b6c2b2ed15405026114, 0xa48c840781610a3748a1710227e83e09a0acb31534ea54b06cf9986670d8dbac940c818ecf40f2502f4275dd670000420866eb66e4b859aa303c9437500156acc2828d9679ba80043886e25c9410821a7cb3800003c6a014, 0xa337c60bc4744c3640000f4d445c6a0856b62a80a04ca48450b88110f82682b2cc5a8a9a752a55b6231768d9642f98e49f6482ce0bc43c6eafc95f597b18eac6c8000116d5d5800250cf45e84ebbadd4001c95a8b6c0a04c, 0xc1c905b3811000b316a2a69d46a413d1901e214550142e20443e2db118b7896adabf57c704b3082305ed103dae69040030c7927268cb673ec000078851545c4089ca12c0503e16d0acb51534ea118b308b8d9c1cb79b3ada, 0x22b51534ea54ad91f007e0a21496cd7337ea082625a8eb6a4e84baab69fa3d4c70dea5a658560015edf884c00003c42811120044001710222680a07c02c7e85300f10a2a82613a394258b68565a8a9a752db118b306c9f6, 0x14706611c15ae6b54e1d2107a4cd3681d6c12a9d11138a9668a8151b1d3e42b0005a8a9a752cc5bcb684612dc1c03ce209054b464d4c385b21f851ad503a44d339374b421453000ae8e3042800118b3096e0e01e71080890, 0x14c6a488b6c5b41faf8b0974c0f816a6abced0ec801dae6b881e8a6000b6c13ad907e1fab9ae707a2980001401e240809c448a058f218b022b316a2a69d4a944660e5bc4b56d5fa19b7c42b51935229813ad94988d01f828, 0x9e1e0fb000096eecb8800504b516d5f10ac050078902027112298b022b6d531c3a4379db006f228c25d303e07a9a9c734303a3640005602803c481013889140b1e43160456a2a69d4b6c462cc4988d02041b387485b0114, 0xb72e99d8a6a2e3819051f6184ce033497b704c9c600002803c48101388915d898b598b51534ea54ab6c3c2f7482ce0000083f49040059516b62099c0f3f40016a5f10ac050078902027112298b022b31534ea54aff61319c, 0x3acf79dd800022a08535b15a823088adabe26fec105602803c48101388914c5aa6aaee99d8b5e4d45c70320a3ecf786104f6707d80013926eb54272825a823088adabe26fec10a60ac050078902027112298b022a9aab914, 0x48a058f218b022b31dd84f81f09a1417808a9812fbde9f40d5c600009ca08461115b42980a00f120404e22453160456a93926ee32d89f6a48eec27c0f2f16e1ef58e3ec0016a5f10ac03cc5acc54d3a952adb0f0c4099b5e, 0x844000fb01d5c4139412d41184456d5f137f6085305602803c48101388914c581154d55e755b10a2e3233d77414e65d3481c0c2c9af1338f4ce207bf108d01c00063b72eedf88000761722ebbb000b52f881401e240809c4, 0x6655deb5914b62e3027b8e81f0980e9785aaeac610d90015bd99b33000a096a08c222b6af89bfb042982b01401e240809c448a62c08aa6aaf3a8271f680e452dcb9974cec4593388458183320a92f6e0991f60011ea34051, 0x6209a8b017189e00008d73b21569662d454d3a952b03b0f630324825e8cb03c0678980021a3dc38701c00333612452921287b8ce0002d41184456d5f1bf46fec10a60ac050078902027112298b022b6d532821b27d999b09, 0x202710482450ad7eaf885267113c16c7a3cf1d8c591474c9aa260bd903681a14912c16362c800028b51532db01e404e209048a15afd5f10235cc29338b215685318b80f132a8c81005776d047a17b2464c58d07cd8032c67, 0xac05007890202711228115b6a9ac805267101edc82db2508a91459000b50461115b57c6fd0a60ac05007890202711228115b6a986cd5aae76402933889e0b62cd928454886c800598b51534ea54b56808d73b200516d80f, 0x2803c481013889156daa63ed5ad999f600023088ada1b228d6a81d5c4b52f8dfa37f6082b01401e240809c448ab6d53459ae67d999b096715dc8a360719485c60001184456d0d9146b540eae23ec0f4fb0005a97c6fd0a6, 0x44290a601e71080ad454c0520382db251ee911f60001580a00f120404e22453160456a2a69d4b6c461115b57eaf88d90fc28d6ab8c3ed56ab9c4f0a44519c3a68980b535002bbad006c0d9000e316a08c222b6af8dfa, 0x22b3152adb3ec139c644f3ec002ad5908ed208f3c7ab181917a32c0ce7aa74c4f0014acf51ea000e32c3b8c00156808d9001e404481c45a8a9a750d95b21f9b21c90ac62d6dd51bbb6823d0bd930db032c67620d013538c, 0x612cc88a52480ed8027d2181eeacbc44f00013a4356b17b2063aaf4718000079011207116a2a69d43656c87e6c87245305602891408adb0a47d984914a4901dc01283ec000079011207116a2a69d43656c87e6c87241398b, 0x14c0512298b02355c8a5b974d089356060df54ed41e78b29dc2fcd4a4e33a2c800598b51534ea54ab6e5fcc30feade6ab1c62b164002d454cb6d664ea54a1586cad90fc7dab9b8c50403c80890388d90e48a6028914c5811, 0xae713c1ead454cb6d664ea54a1596c87e718a0807901120711b21c914c0512298b02301e2e84f62075899af7b676ee2780081eeacbc45d000364139f6ae713c1ead454cb6d664ea54a1596c87e718a0807901120711b21c9, 0xab6742d4a5a8ece86c7a7a9707d80000f316050481013889156a2a69d43656c87e6c87242b45989f19dd326a0222996dacc54a7dab9b8c80e14541557c0c1bea9da88be96a27800ae76a65d27e98f32d4b45f000364139f6, 0x289140b00f3ecd013514675313c00114a48d80fb0000ac050078902027112298b5a8a9a750d95b21f9b21c93ecdb233ba66809a86c8005a8a996dacc9d4a942b0d95b21f8fb573718a085300f38840408c5980e14627c7a, 0x9d4b306c9a95b21fa27d21a322992281154ab6e2c914a490f4e4ba06205e2310528cf5cd4145900014827d73756e32338000294908a2d454d3a9660d9352b643f0a60ac03ce210170101c9446200005807bb975251a2c800, 0x8eb681c03ecb6c29800011598b51534ea54ab6c0b01401e240809c43167912285614c3668c9a95b21fa27d218b2759353b92294923143d0a4726b9c19504e30e0c678bb6f49985600005007890202710c58163c81596a2a6, 0x2515cdf905289e0000a524228045662d454d3a952adb14c14a27d73504298001d66bc14a33d7371917499dbd3836ec6cd19833100e4c4f000759af3e8b667246c8000294908a1d66bcb316a2a69d4a956d80f7e4e3094573, 0x352446c13e85b4726fd44f8c4fc8945538eaccf0337509cd8ab9b5bb6d79c530001184456d5fa028450eb35ea48b316a2a69d46a5f41c9022b6c295738b2f789404e66718800011598b51534ea54a13c998788b2002a8a82, 0x5b4b2488ad90fce04e4a1b73923e8cd5a5e00f6350000294856a2a69d4b6c461288c4b6964911760b664307e8ce001534755b77e866df16676d8275738c40000a524228759af0115a8a9aabcea5b623007acc14c1f96c9bf, 0x19b7c43c39c0b3465f421c43723e7d24d14c002bfd7649a934002e45ca9caad2829f7205381bd49a64e01a4d000b8e8e2e45cb5694149049a93a51c818eaa1948c7d49a00007814a427d8bd5242281596a2a69d4b6c462cc, 0x5b5464d4dfa19b7c413ad905028d6a81d2264dd26928882ccdd80a6000b51534ea598b796d5f13acd782b4007bd165268000294908a00f4d4759af056598b51534ea54a058460a6a42d89ad9f62f56b5f5c677bd7cc99c6a, 0x7484b56a2a69d4b7b070115b603cbd04074a0f999d6bae61481fbe004e6a527000118b302b0a601e9a96a5f17484b7071d66bca9a754877309320cd197c0f8e2ca4d000759af2d454d3a96d814118b308a52414d8396f3e8, 0x592b7888ba45b2255c655aae60fdcc1c3a42b9ed924d00029807a6a3acd782b011598b51534ea54ab6c465fabe2e930712d49a93a353e32664ca40878ad6166ad49849a0028c9a982209c2957307b5ad99c6a00023166056, 0x5b6058462cc5b4b256f111748b64e489568116573b5b1ba0f416b72ae76b6c9459000759af362702d6e2c80049a29807a6a0ac2316a2ccbe2e9096c0084d1652700014c03d351d60ac045662d454d3a952adb02823126ada, 0x49a9396d2c98b2b7888c87c10e61faba45b29311a03f39225607c1bae6d90999323a375cf81f1505465b54fb8db6ed38c547f75f84a800af6fedfd8000969ca36c6d0015c4f81f000005290ad454c70c07a6a3ac15808cea, 0x1175f904f2e40016a2a69d423088ad90fcb316f0565b605807bb174ce68533f5498bb5cc146752746eb9f06d42801a8a00015aa8d56da50280b937f140000040b514c0002b011598b51534ea54a0584600f6bc759350a6, 0x9d4a956d81411803d6f1115b21f850114a4913d26b105dac74e4b5bb76e062e8bd250cf5c65dd1400000781102825450114a4913d6a2a69d423088ad90fcb316f2a5aaeb6cb912867ae32a9c818eb5cf032888f526032a4d, 0x1ee9988114a4913d26a4e7e413e1340f1849316ac171649340012867b54d99e0609d1eab98650cf2612700001e0440a0955a82816d5f174c4529244f5b6c41662a69d4a94b912871918ab9b800a493400095022b316a2a6, 0xae613ab5b3314000007ad490f188944590010660ba4c6fe000462cc49a4b56a0a05b57c42b01154d3a952c0084c1442904fae61e1412528eb6a62f9d00de102adc2249c0016a0a05b57c6fd0950ac045535579d4b6c0a08c, 0x7b90019c02d8b20016a5f1bf42804a856022a9a752db118b3126928ad7131d35733904b4293e03531a81383f49c002a8b33b301381f00249a0002b0115a8a9a752db11803d660a05b57eaf8a4dc1c4b52737fa33165f0052, 0x5b806d6a8a32ecb74bad8b51b338cb5914aa2fe1536e3bd210002e44aa954005712245d4ba8005be81d03800ab409cdfacaa4cb1e952d719ab4aba9931fc5a655b9aa445a40003a094b85708000ac0456a2db54c05029592, 0xab756a7f8cd2ed4796ed752eb298c9c84abb57946ce837065e7dd914a89621547da629500051c5c69612c000a389512a0009bd58274000ab7212afcb2ac12100055a04e6fd6552658f4a96b8cdaeab1831ca632681ecc51e, 0x3266f0345914aa2fdefb6e43877a2dc280b3378b812d0a9385ec28a2f8ca27c8002246f0de00059eb384588b00009cdfacaa4cb1e952d719b5d6aed5e5193a27d9b89080024802737eb2a932c7a54b5d03ac6b1b25c31d98, 0xb3009cdfacaa4cb1e952d7a3cb700dad5146334bb2dd2eb6452a8bf6dc77a1426d9c25c0f9427a5c00031aa18eea3e41ad404e6fd6552658f4a96ba07116b197082cb3156a8f2dc036b54518cd2ed7e96ead2aeb24a7ddcc, 0x5bb4a9691758fa0169892c84e5c096b1900a0024b863ab71fe4858d58c95150c779093e6afcb2ac0950004970c71fe4825454320e3b99851e09cdfacaa4cb1e952d740f6367fce4215394b48cdaeb3e4dc4dea5d3e400063, 0x37eb2a932c7a54b5ef8d98a3cb74ba80584f4c64d47d514014005980c65a4139bf59549963d2a5ae334bb5918ef20eadd5dabf78a8f2dc036b55690c225ae818817c0d0bcc028c000a002add5d0c7660139bf59549963d1e, 0x180969b03013bc30a1380500018cb4ae1059660139bf59549963d1e5bb5e6952d22eaf9e98c272e04b5943a02f93e40002737eb2a932c7a554796e01b270b5efd1c442d824960000c71de41c7fab7576afde254d3a96d827, 0x64e309eebfd84c46827b1000a000139bf59549963d2a5ae336baa77365206530c8370ab55acfc3640023fd5babb57ef12db04e6fd6552658f4a96bdf154d334319695c20b2cc51e5b806d6aadd2eb3aa3b8050de4b1ee4f9, 0x6082584c4f63ae000610af84ce81295f57fa75c005713ae6c8002cd0ba1740047fab7576afde25b609cdfacaa4cb1e952d7be2a98319695c20b2cc55a9214796e01b5aa3356956100aa85529a9b2617cd9604130764b7af6, 0x270b556b8cd2ed7d082be61a085a5d59152e96a62cc88fa9e88c800adb5b28c105232d84828003b230857bdd7417d0fd8002f97d5d01d90001756d82737eb2a932c7a54b5ef8aa60c65a6cc51e5b806d6aaddc086c8fd9d7, 0x59549963d2aa3cb700dad55af5d6aed5f99a65af12a6be2b6c02acc95937e5985d3ae6bcecb273f6bd88cba0620c106423e9071dc34005000b811f23e000ab539c9a608002add5dabf78aad02737eb2a932c7a554796e01b, 0x43a0016602737eb2a932c7a554796e01b5aab5d70aa6be2b6e599fb2320b82886d3ae0b80003b0b9168eb80004e6fd6552658f4aa8f2dc036b556bdfac12c04491190009524bcff9c842a728632d2b8416598ab71fc139bf, 0x4fe9fa84a064df0a9808000c65a57082cb3009cdfacaa4cb1e8f2dda54b49820942d8d85f33dd3bc461325eaa64c658200004e6fd6552658f4a9692e13b2f99ee9c52317a9863040015c4e29c500164028d91602002b821d, 0x4fd42562a064df0a98200004e6fd6552658f4a96b8cdaeb1fe7fce42153964bd980c6b841616900a5dac582e9bc6e2484df5413ee4951e5b806c9c21d32eb312a55bab4b74bab016081e63bc5b908a4d324b08ed4c53c4bb, 0x5980ba6f1b89bea810ec929f6c065605d6081e4ec9ae7ba990170005c209cdfacaa4cb1e8f2ddaf34a96b8cd7d49ce6d8c835c6b80016c3b27640055a37eb2a932c7a3cb74bac838ef16d3258f51526a98a739b69de5da7f, 0x7cc6b92fb04378b15efd15b386b800516603671820000761722f30100009cdfacaa4cb1e952d719b5d67d4fb3706b80002737eb2a9357558f4a96b8cd2ed25ecc4ff9c842a728632d2016c5a545c20b23fc90a3cb700d938, 0xb3098600009071de7506815e4662d00004e6fd6552658f4aa8f2dc0364e16ead25c2a94b81f29071de2de0043a469d03101621a08cb19001394854e404e6fd6552658f4aa8f2dc0364e1502a643ab52b01d9abcf7667196, 0x5aa28efd2dd5a4b848d51f438e818845a5426a64a301181348cb3fd0a42ff04b2824495db71de84c94529cfc180000139bf59549abaac7a54b5c66976b174796e01b5aa28efd2dd3301a1fee096503012b922514dba7e1de, 0x58f4a96b8cd2ed390854e52d362e3ad5a95e9de8f2dc036b556ed314f136e585f11854c88ccceb20148cb5912320027210a9ca5a4138c08b6f74d48c0001390854e504e6fd65526aeab1e952d719a5d8b4d8b6334796e01b, 0x58014139bf59549abaac7a54b5c669762d362c173194a92428f2dc036b5451addaf37e9690c025a46654d3932d179f551f438e818845a542c052fcfa0ce16704c6c12448a90b6e124000d49d99d51780002737eb2a93575, 0x35215808adb02803dd331022967427c26b7c30842086878014160009ff394854e492f56e3fc9004e6fd6552658f4a96b8cd2ed5d570d980c60b0b4a5400b62c171ae1241503c8318b60140047f9ff390854e592f66031ae1, 0x5e02c8612d505c0002b011118b3096c0084c13c188005a8a98501c3bf57c527459ae6a080a52112a15808acc9d4a944603e07a09dc71bf3520756a8a305983a0004c0a36c12d5e78be1bc1700071c0756aacc5a8a9a75027, 0x54c70c4ad575b6231665fabe293a2cd735040baa9c818eaccf0303e07b7981625225b0981600049cb52f8dfa02828290aa638625408acc9d4a956d80f05ccc818ba66707d8278aab6109a584764f135257a262747bde4d19, 0x2287da8cbdc154d6ed83839611d933a7845335223c391240016a2a69d4230162da222b643f2cc5bcb240a0a0a4270c4a856022a956d80f74c450fb3dc1556c0294b08ed5cc1ead80649e28ccaf7387bc1700002828290ad4, 0x1414844aad454d3a96d88c5980b16d2c95bc4456c87e05d21acc3b0251711a202c000b51534ea1180b16d1115b21f9662de592280e181105c7244903dae614ac93dc05a0b800014a42b51531c35993a952adb01eb6173af0, 0x2f405290ad454c70c2b0115993a952adb118b7896adabf57c63146ab0ebc0c207e37eb64600005a8a9a752cc09c0b96f2da8c513017000b3003cbd0d470e05290ad454c70c2b4ea11919dd35b2be21f96d2d92220b800014, 0x49c2541717a1a815808cea5b6231662540fcb64d4911646b6af8b9c164b546142684813e1e0005cebc08a519702e70e4a5400005807b5b1badc9270000294856a2a69d4b6c4602e18119e433a60fd7c56cada2220b80000f, 0x8b20004a8a00580b82b011598b51534ea54a2316f12d5b57c60003184c144290784a55ce3ad8cb5317ce806fab71e81880012a2801602e5a8a9a752db5990f16f2dabe2cc818c3c000b51530a03860529080f058e1c0b5ad, 0xbe2b6888ad90fcd01c09140580002b0115a8a9a752db028231663a66211662d4250d16facfc940b366a7d2a191e9807e8fd0015fc7e8fd001472b6d184e5569411271fb00c7e8000a413eb9dbe50421adc45a00109a1204f, 0x9d47261902e724232f8ada222b643f368a321580b01401e350bd5a1b5a0c690da487a4504a80005ce4a190147069388a340062000044e505c0016a2a69d40580a08c01e254501c3a420b1c38d4b5a0b92743c07c0c47e9c9, 0x12a045662a5154930203bd4d40c493cd503c43e6a20e1a6ae1b34f2346ade5e831000448d19a300082c6738a24e0002b0115a8a9a752cc773034f78510a51d657d8c8bf5cd3b86f3a108aad8fd0011021ea4c1400016a2a6, 0x7060f416d73b240780002c12ab51534ea3930c8173921197c56d1115b21f9b451902c050078a02283f5fa8aa4980c5dea6a68049c0f20e1a6641b301e00005007c32392b51534ea05ce48465f15b44456c87e6d146450114, 0x1417748a3b92d09a81684d5da0780059809d1e826a4fb59260268005a8a996dacc9d4a94462da222b643f38cab40b9c9432028e0e435c32280c40002c12ab51534ea1197c56d1115b21f9649c97250c80881403c70e90892, 0x5da19c32c980620000884eae7641662d454d3a95288c0fc2c96cad5222b6981dddb402f648b481d20c40002c05ce4a19011598b51534ea54ab6c0a08c01e726f8ada5924456c87e6d14644a81e71956ab9d9007e0c6908bd, 0x22b51534ea598144291efae71d6c65a98be74037d5b8f425400056022b51534ea5b60580a00f598451d23097329a8a35b905a0c426c0d844144291ef0df1d62f89200005807a4c468f0426800022b516d84eae76423d031, 0x9031d57a04d0000b1c901e1240b82b011598b51534ea54ab6c0b00f90efd5d23097329a8a304d12b01c7ed9809c0c6b9d510c961e4120065923c33a9e436bb652c4a1643a56a83100146417392864f81b40b2184b547e800]
private def sub_c_0_3 : List Nat := [0x1a89a8a309507c0b5a23480fc376f3e06b201bea9d7384b5ac0f00003c0b01739286415808acc5a8a9a752a502803c49031a48d8826bf27bc1484ad7324ec0e6acd421e9dc18800274269d73030012063aa5224e000940bd, 0x4eb652602814707d6aa5a03a99c1880007d6e5d2c7a0de248003928640b9b15f1bf4b6d5324db0f5ae4155aae68024c067c06bc64b82d0620001602e7250c82b0115a8a9aabcea5b60580a00f03c0c4e1d216c4451d2309, 0x4b494a8c84cb7a5d03f2d980e001f1c3ba3301c0001401e452923e8141464490005a8a9a752cc03cb796d5f119b7e84612dc1c0b01739286415808aa502803ce1d216c445018c240a21484ad735042497884f7c7464d4c3b, 0x5980b21902e03d8396f12d5b57e866df106224a43c071faf820041135209c1f828ae706ab581e0000442957312a14418ad454d3a96601e5bcb6af888c25b8381602e7250c82b2a55b603e43b984981020384f24f5ae2fc0e, 0x7240456d8275b21f978340124fca27b3d9402480003d76156ab9ca125123c35bdebe766988892000b3c3586b001462b61240620000781403d480315236c4d6d6a2a69d4b31f43813521f96c82c00015808ad454d3a84600f, 0x7d60b0e4e0e43886dce5191246fec11247bd0025052967b660b4092000a0ac6573b6d000005bb904cb694d9a91e490002d454d3a82b2cc1180b30700f02807a90062a46d89ada452f4350e4b9ca3205ad6beb436870189d1, 0x5a8a9a752a570288c3f1a95b301c0035e864b6e51c90b1d6dd880cb392dd9c087e6ec002bfb766ec002b70cb196001718cb19600240c755e84900001403d482918620acb316a2a69d4a956d81611803db135b48a350bd5ad, 0xa461882b2cc5a8a9a752a55b605807d5aa52a089256b7e583dee0d4b5a5e927376afc6fd712d907a1f92a2540000500f520a461896a2a69d405807a45b5adda03a1c6c6f7df70cb6ec002bdbee7dc0000a01ea4148c312cc, 0x6904a1f70006bd0c80f2d45b6a980a08c5989147858280f000e4e0e6200d6c74977dc0000781403c914bd0d45a8a99664ea54a49241476a4148c310561195f8df99e226b66579370fc21707589b5e3c0780001240500f520, 0xfb80a01ea4618807816a4093ad6bdcb0f5444935e1bad6eefb48864b51534ea5b6b31c007e5b30f0d4d8e7ccc40e4c620015fdba43c0009504935e02807a905230c4b316a2a69d4a940b00f248fb9ad8dd49d6b6efbdc, 0x1e0500f46248a5e9f7254125482918625a8a9a752db118b33072de25b83dc0ada87161c66d1916554640c75b6c4e6b99b409d25d918357dc0000a01ea4148c312d454d3a80b08c01eb305524eb5b18b0712d7cd0e28cc62, 0x7000001ad8e92e95000014a4005847348bbe2380001403d480310115a8a9a752db1250c9af2548c4915f74675b21f9c09c96200d6c7497b36a0833d73124001af4325a8b6d5308c37e446c12da8017c588035b1d25e33800, 0x2807a918625a8a9a7508c01eb304938748a2a9c060e25af9a1c5191240004601403d48c3100f124e1dee1d648ad6c0b0dd11ccf4945515a8a9aabd53c0d1e8175200233a96dacc7001f96c9a97cc725882540cae1a47a1b, 0xc4b51534ea5b60584600f59983896b8070f6b41624e7021f96c9bf35301deed2909c95191b80000b51534ea598b796d5f11198384901403d48c3105654a03d22be61556c28ccb08ec99e1e9da453079c0000a56768ed000, 0xaaf4a63d6060df54e2fa5a9607693c3ae9a84e88db400fc2c96cb828ce9e5b13901dc0b00003b720e400001403d48e9000f70e05ad6a4e7001896a2a69d40b1c087e5b26fe33c07a520b00001112414ab9a8202807a90523, 0x274e747800070004449052ae6a080a01ea4148c312cc5a8a9a752a502c03dc3dad49c0b23b4822483c129d6b7bcdd8160000ace000797a124254161c97380500f523a40e1c0b5ad49c04429573504144312cc5a8a9a752a5, 0x598b51534ea54b55c0b01401e07831523a402482885212b5cd413800589145535b1bb6c2584763b54a63d606aa69e26a0f03ac2389d3ae73a725133e687b4640f00001e0586eb5b1540512736230cda6efc326bce89a423f, 0x492e1a90b9809b034295b0ae71d9d0a828f563d3d4b809a0000881ebc20bd662d454d3a9528520595ce3b2824b51ead4d5b3a02380001103d78417acc5a8a9a752a50a55cd4147aab6742d4a5a74363d3d4b80580002b011, 0x54c9311a4433868c118000081096f30f0504b8ab983f460001702301e0002c3d30aa31e84a80005803c0b01eb388502b014a414845ec0d4988d22189200003c0b01eb38046f082f42845c2b2cc5a8a9a752a50282a9ad8dd, 0x2235cdb63fd5b44b4615f15aa074592e27380fc1600002207817de112a2481604d01e45c2b2d454d3a8462cc461034e1de6505569b69a9222db1feada25a30af8ad57382c91800002207817de112a0b007816b388502b2d4, 0xf0cb033a3000003c0f21402948e900925a8a99664ea54a0b09204d0237856d88cad7569b69bf352444c22da8988c00039205cd884900009a0440f5e105e03c8b8565a8a9a75014118b301609212a8c291d29bccdb5411a9, 0xbc203d0a2db118249b69bf352444c22da0c81e19606709a0000781603d6710a05681a9311a443492001662d454d3a95282c9041340881ebc20bc07a145b605046523a40249185e6505632ad5735e8db4df9a92226116d064, 0x5993a95282c2480440f5e105e051180782515aead47a49270e9084d09a0000781603d6710a1170ace61262348869240023002207817ad454c051249c3a4379826878000b316a2a69d4a941658c5e8a0ab9d5a9041340881e, 0x50161140c42380881ebc20bc2b2d454d3a96dacc8f556adc84d12aa06f3425a441020684d000a9492168ad6b7af32daaee3342680002207af082f598b51534ea54a0b23b04d0a496ab9d8cb531e8e855b0580016a2a6, 0x5b57eaf8ba44204b6354115e02c8160000284503108e01e0788b856118b32123a425a8400001401e0788b82c0c44502b04d5055cc08d510f04e40eae207ee629082d5a8a9a752db118b316f1115ceb643f1d00015c108078, 0xfc0440000f058b51535a170e0580f59c4296b5f586202845243811bc20bc8b85619b7c6003a44211e8605b90220004700f03c45c2b0115a8a9a752db0282316602c0c445026d515040b43c5732720757103f73070e909d0, 0x7d56ab9ca19071de4786b0d057d8884d000b3008ce74505c1314326bcc401ad8e8ff02941059ab526016000adc2c40f00002c0504600f5a8b31534ea03c45d0a59c058e1ed0dad7d61888a487a4293808ada5bc445a02d9, 0x88d4a6478566204c8afc3109a0000a520a4618807816b5ae1d660119ce8a0b82a54c4d89f5be81255f0e88314361359185691f56a94a829351d03304d000b3008ce74505c152d9a1090c42b0005980467397054a988465cb, 0x8582c8002cc02339d1417054a98ae582dbb8238000119ce9880a062a46fa035800592b6807816b5a5e8808d470eb3008ce74505c152a620282316a3a473818a91d20082939a030c03c2c16a82c6c4fadf409209a706be21b, 0x28f8c35c87a43489f408e610302ad2828e91fee4066bb0c8c3580011c03c0b5ad202e1c08ce74c4050462cc180bc592b237241ce5548f264300002cc02339d1417054a13c2c8b20df1d2cd498504300002091642c80005c, 0x5a9640294ad1809d45852d33b2ed4da9a3869f2879d04208ac0051b4568400004b4e51bce80005ca92ce1800aff5d8ce99d000b9172a7233aa512cc0533a00025a728dc300002cc119838079011a8e1c08ce754b3a8b8262, 0x59804673a282e0a95315cb07cec047573bb9725b0d524568c2aa4ad0bc9d59ba4912e92c002df12e25c005744929240056f6049240000f2f4405660119ce8a0b82625a8676d152d8222c11800059804673aa59d45c131014, 0x15c110220000b3008ce754b3a8b8262505762e424b00005007c87a454842686b6bd0c96608cc1cb6888ad95925e8808d402339d141704c492d8430a5e163a2cc7faa2a0915d734560000a52201e05ad6b87a42938bd101, 0x78ab56ea57c6e68c00000848690c0051a3b676c0057829c5380000f09a1ad0a35e864b304660e5925e880b8702339d1417054a9880a2d490f4869122b08304525d73bb8eaad1551aa4946aa43181505656c964408fe23a2b, 0x924c8d92aa351c1ce51ca0a52134000119ce9880a22ba46b304604dc1c5c0313dda40d840786b428d7a192da222b24bd1011a8e1d52cea450b52ad573bb88c2a8d52aa961e56a75976a6ca729aa1e76dcf2104870f40f0b0, 0xb5a351c3acc02339d52cea2e0989415cb8e91fee4397ad724aa9aa3aa8a3a51d3017b281272e60ccc8d928730d600007816b5ae1d660119cea96751704c40504604dc1c1ad15862a46f7518282b975ae3a47faa7551cbd8e, 0x95a9d65da9b4f93216a29a01e05ad6b87456c94470647d120e3ba20556a4d4523098126d342a99de8ac0003b0b918d18000ab4b3008ce72e098ac75ac7c72624da6b456002ad2d45981cc3aca10ea001678750ea00007816, 0x64a166cd4981700000797a202350ac81159939d52a282e098aee57302d6b5c3cea11c191f44838ef0c91228a92726d51a510b3766e61d03a375c5c36b170000042244480003aaccb9404673aa59d48a0b8262bb9546a9554, 0x43e87c0057b7da9380055a59804673a282e0a953122b8156b0434989370c50024b0015682cd9a9308ac0001159939d52a282e098aee551aa555256a7597670ec3cea5369f2642d453543ead00f02d6b5c3dca0ea8ae050b8, 0xb7cec1d800004673acc54b3a9141704c5772a8d52aa92b53acbb5369f2642d453556807b8711961c5c24b646238324838ee67d49a8a981315274939360b14ee0e91eaa10faba4613c12caa98142e00051c4ca96400537, 0xbf403c0b5ad70eb3008ce74505c152a620d75ceee19d170ffd15a655961d44732509a00008ce7598a9675551aa555256a75976a6d3e4c801e4046a3874505c13108c646238323dd8ef727072933b0c32603ae0a416a15a65, 0x226ffd65d7e4576093299d09a0000a04da4803c0b5ad70eb3008ce754b3a8b8262118b51415cb8e91fee4397250cf649499aa6a8eaa28e9472805e86b0acc8d92873170000045a30d60000a00f09b48a91c8709a000268cd, 0xacbf9adaef3ec0bc5c00002845026acc02339d1417054a98807d73bb9546a914225044dfeacb03a14ad12d56435505f86495b724ec05e48acdce20b8000b3008ce74505c152a6202803dc384d2294905c573bb9544a1128, 0x1eb51415cb8e91fee4397ad724aa9aa3aa8a3a51d3017b264358565fcd6d7782f48acc985120b94758993e30d600026acc02339d52cea2e09880a08c01eb505c282b971d23fdc872e4a19ec9293354d51d5451d28c5e86b, 0xea00008ce74c41356617054a8a035ddcaa354ab9a65aa973a754ad4eb2ed4da7c9916c2e80b802c05190aef0eb48290bb17ea92d92875000135660119ce5c131294b4573932800170135660119cea96752282e09880a08c, 0x59772707327a40761879076da2380001159939d52a282e098835ddcaa354ab9a65aa92b53acbb4f8136e74ea5373212c4c59816c16a29aba15680a0750c817a41c77492a2a49c9b53a94647aba5513c26b2a919d029b69b7, 0xae7772a8d524cb55256dd0b9c9d65da9b4f9322d8075b0e23990aef5974803c5c927236035800022b3273aa54505c13106bbb95443ad87aa55cd32d5495a9d426dce9d52ed4da7c990962605b0ba15680a08c11c1902f3dd, 0xa5a62e13332457669415774151d05c554932968f7a81604c44000cc604c080008d626c08004748ff551430b800005035d24a4603c8b9c4610238000140d74929188c599728e4075000135660119cea96752282e09880a06b, 0xd748cb8228b9348a0752409a9884600f5a8239f0311121821981ef25610413ac971c6486681d8f8b56bb8bfae6238001123246480008e59804673aa50281ae919704517269140ea481353100f5a8d91f001e5c410458330, 0xa48ec426cea4c4b503a88eba17441786fb20f82b9851504c45b201e5c410458332a5ab5619392aee829f1b131715506c492546a3a5188e000bf9741336260000a06ba4948e9100fc116c0f78096220003aacc02339d52814, 0x9d498807ad46c8f81f781e0a2b885852daee82a3e0b84b47be49499546a392b44b9471b4caa794692f1cc2953172e2ea22243efed11000a6e88911000224654ca8005ca9592b00059804673aa50281ae919704517269140e, 0x281ae91970451724470648ff1d143590ae698826dd10c74900b08c01e62cf21e984ce989948f932a76beca30d4a3ae636b0001ad660119cea940a5232e08a2e488e0c91d037cb131f642b982f0c748a0752402cfd5d884d, 0xb922383247f8e948a075247621353108c5a974437d909635ccc7a22c1d729b5d544154b466d825926fc582d95eeddc778ee9a68880001159939d528140d748cb8228b92238324740df491b58b27487bdb5800022b3273aa5, 0x17155249499294a8d473a494712cc5995437751fd82c000045664e754a05035d232e08a2e488e0c91d29140ea480584600f5a95cedd49151a8ee25c6d26a955cdc243c88ec0051c26a4d40001159939d528140d748cb8228, 0x11803cc59e484c158993107525482b00009a04673a625a94b466ac90822c1798b000088808acc9cea940a06ba465c1145c911c1923a063a4503a920167eaec426cea4c423007ad4c1d728162f303cb88898b0a5a8eebba0a, 0x4c4b52bba0a171552494990ac105c701d03c4e5b22160ac00008acc9cea940a06ba465c1145c911c1923a28e44548a0752409a9880b00f5e60788994a0ad091cc2564691b42b0000281ae9252359804673aa59d48a0b8016, 0xae62fc2b000022b3273aa50281ae91970451724470648e948a0752409a9880b00f4440b058056ae68eedd2c971d2449101e51b091b225522f1b5cc2340580001601159939d528140d748cb8228b92238324740c748a0704d, 0x160aa15d2b19e06440057f1602c0002728182c000576322238000140d749291d2259804673a282e0a944600fb92238320638e80b0486088484acf7c7c0ac8eebbd2d19b6085fadaafcc448994b05800164b8e19a076bbad5, 0x444a6d4d08e19d43dbd0d34760006498e9f08880057631c638005734cb546a95540232b53acbb4f939d3104d5985c2e72a59d4a6e6425898b300161c30d62396a29ab0f5680a523a4805a913f59071dd4549353a95e47ca1, 0x4ca8ee3a5d3b755524c553ba961e4da3b0015cd3282c0281ae92523a44ec426acc02339cb826201f546a9587aa892ee81910c88ed7326a14cba11d8000d6135660119cea96750145a954541552ae6996aa4ad4ea9da5dcd6, 0x59804673aa59d45c13108c476a082756b4af1d23f875aa62e2aa492546a3a51d3017b265735d15fc480533e32644800000f22e0b026acc02339cb826250413ab5c740eb54df05543de95c0002c59804673a282e0a96ad573, 0x22e9a8a30416902f52bd5aae777525a655ee0791dd52aa9742e7330b600b61f81600003c0a06ba4748a926084af5cead02c02c375ada6a28cd205eacc02339d1417054b74edd4989377511d80005805035d24a47489d884d, 0x454078005763560580000fbea0500000f2f8044002cc01e05008ce74c45c02686ba4548e92120c108ec0b1174af544c88560c8f803a80f0000b00a06ba4948e913b109ab3008ce74505c13101601eb505535b12037704417, 0xba23d17bcf61dc92c0022a90ebcd1d80001e6ad150002f85b2fab9935600020adbbd86440000fbc6570001d40220500b5ec9160793c04d9b41d4900000d65703a8002260743580005813426800198f582680003a0b0002e0, 0x7e692c00576328650000cd5936095347f8e94d5259201a89aa965c8a4948a9198e762570c88a65ee19ac723b64eda0480604aecc09000001e71d2b80054d4d6c10cd3a8b249052cb914929152331d82243bb12b86451db77, 0x5a01d83b0005a0b3840881000448d61ac00003c171d62f076532800ae72bac08cd593608ba1d4ad6a9a9aa821fe6507518e91748a91a4b54a3b40b3b132229a442625ef56ecd08406b575ddcbf41892c005286fc9880003a, 0xe45fd792f81f83e47d5081f4002b70fc1f8002b9a8295d5aec092019ab26c11d454d1fe3a5359743508ba6a497720088144ca6b0d1dec9160f53c4f69b4aac40875928c70268763501c8bfb256521992580059e1c839000, 0xa6aa9a5dccb8e95529b56bb034b6c10cd3a85d1649208ee92c7d0ff3283aa45d22a46a9476816c1121e4401cab75747d0002e8b64ea56b5051fee40110286b0d1dec91629c1ea789ed369558810ea3ce4a31c09a1d8d42b3, 0x22f7857c6096197e96f2da622000ef24b4ecbe00000f2d871c315236c29d80000f12892c005203bd2a0ef000a56778ef000a574c8d180095f1d47e4764f0480005739612f2615a94eea6e5d8fc00130e5d4ae9a35cd4129a, 0x1acaab76000dac148290014dc148290015c68d56c5bf5c0148290004e5b5800ae71d6b59206232ceae9a34b079ead8629511f8ebaf849f787049e0622002959e03c0002b9c75ad72de68c5fabb56e541a34b079c311d7, 0x950be0ef06254b1fb04b3705220476cec7daae92a59a776fb4003ed4ecfb4005390c548dc83d6618c41353ed00003c82bd60010c849390000711c03860014e44810148ae00004b74b079ceb917bc3825865fa052dd96d37e, 0x52ec4552cb3abb56e3f00a3463f13c2b76fca924a2ae57526a762ab01400249ca3582ab5a9b7e0003ea5bcae5b6c4552cb3abb56e544ba52f5ce3aa7e9975ae61cd15041897c37e1f802887ab70f8e19f682f0a275c05000, 0x14368729652f221f70008bf2cdf68001f52de57c759875cd4100a8fec453c4c26fca962fcdaa66aae4a59f567280050009112ce99b7e0015cd4148b54b22259d5babac44004baae63ea3aa7e9975ae5bcaf9872b9412db, 0x96f2be61a828ff369bf2aa5562062fbf39fcaca5028ba102215dcfd7f7608669d45b41d4b231e1100006631e63c00046b1e63c000359642c8002bfd767f6fec002e45ca9c9381bd806fec002cf59c22044000566a7a503f3, 0x9fd3f5555d9b705e132b878af1b1fed2d80a30a03800a454841f2f080a0025050851700c002979dcb6cea1740ea3616cb1c0fc050a62f063c05cb200001e530a6000a30530a60000152eab98fa8ea9fa65a80afaa049056b, 0x4b100d41a9f542aca054071082200057395d2e87d4af96e02a3ad7d4fd32d40282502fb8444c352f3b8409645b72a27b120ad73462fbf34b100d4fab280eaae4ba8310902a060008140518e31d62b028000c865a6b605000, 0x1910301f0118583200002c7810b00040aa5f030001372730280007f1033b040800556b02772c00016b0434fd2c80027b0fa24002a5d5738ea9fa65d6b96f2be61cae9a2a0940d7d5012a1f70885b6a5e770812c903259c7e, 0xab602a5d5734fd32e57cc395ca0a7b088952c46412db52e93e3f48f92ea2e51a9f52ca78b22c09fab0b01cfe5b4205592de1913b18e1742b6b65688181ec0600029f2c8b6e7eac2c073f96d2b25bd3b18e13a210c54adb14, 0xa2ff5be80001f7f18a00056ea94ea1743586cc768f4110320005286fa220000fa8eb2ddf6d5dab72eab9a7e9972be61cae5044800c27856ec464124f52eab956c7e91ea594f28b9d93fa51ab20300007d1208eb2ddf6d5d, 0x64000046b20640000359668be002bc1662cc0016b1111771640049a926b095acfe898001682cd10e21c002b29fcaa956c9a896002aed5b9515ceb5a8294142201a6f5483f0642b5b0545ebbdb7b5ac50c346d07d015908c3, 0x9733b043c4c55aa0d35a009fcad464582aef17edc1d62f0e1cdac6c6560f817865954f9c64000af6f9df380011acad958000106d4da80010ea854fadb2c980d6d4595b21fadeb5b1ed81d68ad50d458a2fb208be00066320, 0x1cec140056f60cc18005d9b705e132b878af1b1fed2d80a30a038009752baaed5bae6a0952c8852eb6e3aa7e538fba3f4a8ad72bd4faa119130a77258506aca03cfeafaaaa4d0c8000a854fcfd5391d6b5caf5049e15bc4b, 0x1422e60db05000b7c508a10015d183b070015bd83b070000222fc5f00117d9a45f0015d0f8dd7664c1acac5f000be0f04e9898002aed5bab9206fd4af4ef2baf8adb9d382432c4b0000207a8f500003d82b050015d182b06, 0x8c60000796c8c4002b981707d12c4d1ff67317c000083fe7fc0051a3fe7fc002dbabb56e545738eb5ae25c4c5b50362c8aa5b381c3f44b000b3434869001576adca8ae71d53f305382e487ac4b5b51656cc4c8be05c1f307, 0x97530c7d47595f2deb5a7e996029f6d5dab72a00c2a55392223f3ee5b6a5dbea9f5423228b2ba550211608810473b279aab56526abea78984960f3a8b9f901d828698bf18e2644b6614863124b5e00280002e134c8d9bc62, 0xacaf5bdd58000007df4564002594c652c3e8005734fca0940a7f4f3326772ab92125d58abaa1331a8328b19000040c7e92ea96412ae580204002ba550b067649a5562040029853332c11800aba8040c0009a35cd414ae, 0x66f0ac2bbed00118925af87fb0160697a6fa0013fa799dcc14002a1940ac162ceca10b0d58000ae602ad4aa603156e544b60f33454156b4ef2ee6227e53132840d7d4fe322648fa346960f38625f075c8bde1618051600c8, 0x9dc960f3aa0542ade7f4f49d8a5a3f24f4c876c7f979aef48d20c877628a8ae42445adf52b9db0000e9f837d00003c8b9c4428da0e3df47488b40037d848fb4311db0f9785f93dc45a078bd4203b60017022d45a0021207c, 0x7e6a2e7f4a3540fb400554aacc14002b8ab2ac0005730156a5534b6046062adcd15052e6aa5364ee3225dcc44fd3287d2b0928c14eda9c96b20927abf91f3f945aa094676c002a61f55cd3bd6b03156e5407950532687c03, 0x4b0a8150ab19fc09554dd992ea0e4d57db70758bc26570f1b202bfd57efb461deb7b22040002c7b2f64000cc7b2f640000f15efb40018a1e0afc002a65372d40c55bae6a0961a801032095fbed8f93193f08100093e3f48f, 0x5f075c8bde1618051600810015cc055a9504a9a5b018ab608cedab85612eeac305a6c32040c9454328162ca3a109fc11800ae602ad4aa696c76d5c4bb56156182d364fd3287d0c8ad731011818ab72a03ccd150420664c03, 0x9a224005734fd32ab5a828ff3465448854a1dd4b48b98d5f53fcc91029e66d080556aa5f9cfd56300d5e0899fcfeec10cd3a8b68640fa63c2040006b1f43e8005782c63e80006b2ba320002d059c224448003ce960d1862, 0x5b6a98759632c6002b58bc5b058c00553176b596c9265b54bc9bc748ff5504d8fa39e529432fe2ba1984349d200c22918209500800011220040000574710574002df3c63e8002df13626c001d45040440a1acbd9369138c8, 0x138aecac2710734e74ff39c0001d85c8c8e20000bb5acb66979372724996d481924a98aa2a09216b04349d9c44003c8ec5ce400006003937d1849e30002ed6b2d9a5e4dc9c9265b41e4aa8ec5ce76c0004e176b596cad1, 0x5b2fc1741265b54bc4d9617c77c8e689b0002ed6b2d924cb6a7290c5d026c4e5021360008910c218002ca89b139409f8000add4ac4e09c00023047d23a48080f19db2007382308410d3fe4bce539b4c24d26d7c70ecbe3ee, 0x5b0b9caa3ee000c284652f5fc26cb047f92078cedbe323f3fe815d41287c57e3340e8270002ce0e81d000578aec42c4d8001195ac47d23a49488d584e5a22f1410bb5acb64101633b678df73f05fcc4c4d9ce0400005dad6, 0x230d589c6142ed6b2d9a5e4dc9cbee8fe5807b921a0af8cc11210015c0909210002705dad65b34bc9b9393b6fba40c9266aa80fa4908623ddf7000adecd59a8003b6c284652f136581f1c9023f3fe815d41287c59a074, 0x9fe47e03800b5821a714030011d23fd54b1c219433e3a0a609f7000118b4ce3df43c6c25ccc7f08210ad60869c44840008c3562ed6b2d9a5e4dc9cad15a6270909c7be878d84b998fe104210f61ef3884e0005a0b8021042, 0x12040000059ad623e91524a46139688bc50458ced9009c44cc2339a200000461ab5055aea984e5a22f16989c242fb8b19db80701c230847353fc8591f7c62700057421642c0057558e42885d0121600201ce27101141ab9a, 0x812ddc778ef000b9124208000cd4bbc92903706e3cfc9facb4908766684840052b4104840049290338a58dc1b8f3f27ea9156d2c085800ad623e91d24a440804e08c3574e643a82aa6139688bca5e4023a5d1aa8529842e6, 0x614c4c998c6903248779633b6a82714902c20800056b11f48c27020a4840185539a44271688bc62631addd032873997313366a5dec11821186ae43a82aa62ed6b2d9a5e4dc9cc748ff552c806f1ee42c90cae9c2820c68ed, 0x1186ac47d39aa74bdb40ef1395523a1543e8e98778001186ac47d3990eb4569a31422271b23e01202fe0c37d1de3bc005763123bc00487462845b23e01207bdcc09c000a08932da5a34bc5e56b09c23e91d24a440804e100, 0x84c4cd24000903248c6c7f920a80c68008d260a4088c35623e9cd53176b596cd2f26e4e4932da10c3dcb0af720071efa6003131d0f0d54294e90c6800118498e3df4242624002c876a484001821186ac77b6839e4000039a, 0x10c3dcb0dd53044017b9c7be8627001e18e8e92aa14a3120015b4ffa04b055b00011978cd5d2f26e4e4c124816eda0e691f1dead80059516a2dc99c0f16e001700b716e000c147fbc66ace3e003c772431c97108bdeca8b5, 0x11978c47d3931a6263aa48a0140d60989000232f19aba5e4dc9c98216eed52436839a47c4e39a490000c108c3564996d52f10c585432f78e9801b41cd138e69da80011978cc69ab11f4e6a98bb5acb66979372724996d2b6, 0x24cb6968d2fa7d404114951083d8b0bb52a8a8176beec0073db418377a8ea36bc126c73c003a6bf6ea49b1468208e91a3b97dc002bc13626c0017293626c0023a5ba50f2d9da80031223e9cac256d1d5244ffa04b055b000, 0xa5e4dc9cad3902a9a3a47fbd8a1c430f70832c57baab3054fa80cf255073c0008cbc623e9cd3aa786255b48192473ddac7f920a80c4800304230d58bb5acb64932da5a34bed60f62c2ed57b900c00ed40008c3562ed6b2d9, 0x1186aea9d2f26e4e45dad624cb685c5db0f2554c10b75ee118420868d898a4bc904da4ceecaa5543269dece1503636535162cc8e9e08b700023e9cd5331273c5c2a68eb76d24189000624465e335623e9cd3aa782ed6b2d9, 0x903248b31823064329f5018d208a4a8841ec549dedec2a82dc00042474bb5e09522a4000465e33122dcd58bb5acb669793727259a3fdec10c3dc212f72cc002494811186ac5dad65b2b443caa6540636485ac1ecbdcb3000, 0x920432ca8b59cd6207b40f286d02dd8d89c328d5190c00124a40aa0920a9847d391194bc9b9395ef63ad636838e78c31c99b35098f0a00749384a1aa368928c6c10c000232f188fa734ea9e0bb5acb64932da5a34bcc48b7, 0x93a232f19ab11f4e643d53a5e4323a5ecaa8108a51521202a9cc10c0011d04652f26e4e57982f6c871efa30968018c6c488916a94a900016f414c149d925204465e335623e9c8bb5acb66979372724996d2d10f2555532a0, 0x2182de82982902232f19ab11f4e643d53176b596cad15a74be3a47fbd95514a14ac1042c20ce21ec54ae51006d047c858009117b6ad952001414460bb5acb6697937272b4579dd105e1bd7bb64b2a3d8e390baf842c000b7, 0xaa642c8739b5f24d86ec1d6c87d086475aaf1eaaa90c0014dd0910c0006185caf9216000461ab11f4e4c109c23f1d4778ef0002dc465e33562ed6b2d95a32064950530443085aa654138a485ac1ecbdf001006d047c80000, 0x3e226dd489b000b4569dd95851b05b0455eebb44d96600154c800b816e232f19ab11f4e69d53c5a2b4d6d879c0138a419cebb2b0a18c0f71101e481f116c9103a33485018e4b8efa7d4081110c8ae6e6c110c00023e9cc87, 0xa083beca8b5b104ce078b6000608461ab6d07348f8ef7343bc0010c2002dc465e3356b45699ce9c57656140f71101c5b2f71df15e815823722d80008cbc66ac932da5a2b4e97d04bb2b08b346c9217c8aa95116c11618af7, 0x21c0016fa022aa001534e21182ed6b2d95a2a850e2a09fb45c7da3a6d44387d80016e402a98b821826c465e335623e9c8b61dea9a3a8b6000608fd36839a47c4e39a1de000865532002e05b88cbc66ac932daa5e2d8aa966, 0x35778c5b9001704304d8b638f7d20719c2cc7847dba48482a8f7af3aa91ec2884000c018001fa30554c5c08fa72231699cd3c2e62069ef8ea3ee4815583043a8a51258b7f937cfda2f041230fb0008691d14621ce6db55d7, 0x176b5968ad338e26cc88fb422d91f037d17e26c003687c62dc630fb0000e9fc0b700060a4389b6d0f8e735bb6c8bce415e14500704d80030521c8fa1116ad91f02f7b600d63b26245026c0008c5a754c47d39a4749291487, 0x3060004dc0e304232f19ab9534e6439265b4b4569d2f32210ae49001f7802e547f91054a01863b7538a6f2c12c2430b30001984308600011ac5886000118b44e691f422e9afa3647c0df45f900000608465e33572a69cc87, 0x3de1810049a927208c4c7d0cd82551d17a26b14c48005ee2ed6b1265b54bd3149791f67cc4c7d8ec198a5aa596263c303270c00012c5b08f4bcc33189000232fa1c73574bc9b93903a2ed6b5de78a80136a6286d72adcb09]
private def sub_c_0_4 : List Nat := [0xa447e8c108cbc66ae9c8bb5acb4ce3df481c670e69e1749090a190e3068c4c4842083802e55c98ff221314030c6800861830012a69cd2374845c4652235721e979372720757bb0908c62431db97e30fc27bfe5e6624002f7, 0xb045dc5dad624cb6968d2f3f460c77b6839a47d08b9a6c8f80480bfc116c1bec7d8ec52c04d5dab6181144884c4b6c1aaf70120002888c95348e915e300c3fcd5d3990eb4e074260829417bb300c01183000095348c030ff, 0x8ec94e133f0400bde4b866312000030ff95348c465f461348a07182bc74e697937272076730901558221211728643ad83a687e626dcdde306000465e35a2b4e3daf31202fe120600012a6910061ff48cc108cbc66ae9cc87, 0x2ed6b2d9a5e4dc9c8ce1e83ce7a8f4000a0abeca9a723fe9152390e889bb8ce1a13dcc48005e6a0a54d39176b596c9265b4b4657277313090f0ba6286d006834f6ee55884cf82ac00028cb2bc557eadc7a0df2d952c82, 0xd5f654d39a474887fc871186aebb89b2cc180c15e3b045dd68df4306bccab18d2862d5d33445da784c4dd18483d1531ef6ef2bcc70f40002301028200d5f654d23a4578c7f9aba7321c932da5a2d00c48f469eddc8498d, 0x136598049cd23e844804267342d5d32f7be9639b23e01391fc4804f54d82404800504080030ffaef5f654d23a445984d809304232f19aba7321ec11775a23d07db687c7656733645e671017c248e813d534e901200141020, 0x8ff6ea825d523e000663c8200002b62171e8001414a9a7321e97937272075688901558220691717f6c0f7c3f41c26d3f4bb4ef30a79cf756e2d40003a7e826c0008c040a080357d95348e915e31fe6ae9cc87aef608bb982, 0xbfd039e355ba8d576f086061010831dc90c00001028200c3febbd7d95348e91539a754f004d3e0426405a822a8150aa254511978cd5c87a5e4dc9c81d6c871efa0f481c635b323a28c34dcd900baf7f9a6d5ba8d57430600, 0xa6b6055b87f58621ec10cd5b4b2444dc801256cb131e0420014108c0400187fd77afb2a69cd3aa4748a9e009a7c08411540a84642a254516a47c8b98d29e180e20090012a69c9171186ae43d2f26e4e40eb98468e6c805fb, 0x14002b9d81b045d16c8cd5934b69aa7ead6a087f9791d55f4c7d2390e570c8a2a916a6e648605ecddc2bdb0808180000221e5024300005c831011000ae6a0811c74aa94d8052779769fa654c4ad76a440d5baba062604c6, 0xbd94b6c10cd3a85d00b2c95b322c1e8a71c29fd77cc933e08c005735041b437c7a8e956d53018042002b9a829a202ad48238e95529b56b4ef2ee620218ef2da9ad81b04334ea2da0c17200881402d7b24581e4f21366d0c8, 0x50f7b29086054b00e41ce207c07954af18e0705c908182a180002e44cc20400018ab75cd411528e95529b2770151fd4386f9172d549cc056e1fe6d2a99c46a5f9ad9928afc710f349218000011ae69fab5a828e81be9ad81, 0x16ded69866431b41f08c0015cd41474aa94d93bcbb4fd5ac0547f50e08ca9018ab6180b84b55273015bcda55338812bf35632812fdb76282268b8600015d8d3889000062adca8ae6a08a926502318a3a554a6d5ac0547f, 0x54f42670ac65853f846000552ac4128c40000200a8150015cd41474aa94d93bcbb4fd5ac0547f50e1bc305c8a6a990a901896a152ada9399b3015bcda55338812bf35632525025fb6e2328bd147f62d6c10600015d8df0b5, 0xb6f005478c4b349ae6d60555e4ce84cfe58c320005735051d2aa5364ee1827c4bb4fd5ac0547f50e1bee45354c85480c48b96a152ada7f5272a287ccd9813180c815a87512a2d48a9552ea654eaa167d2f88c51e3126d2af, 0x1e2094b20815e2705c94151e200045ac6a2ec51790f11ba92478800ae6a0a3a554a6c9dc304f80152ec4602303156e54539032054a92654fd5ae3fa874c815245cb54fea4e87cc098d50ea2314a8b522a554ba9953aa825f, 0x3156e54011ae6a0a3a554a6d5aef6226a4254932c624ee02a3fa878e03c65059f07c402712a596b36949a689803c4005ac102bc4e0b9282a4000005703156e54521a7299408c62aa94dab9a779769f8052870dea3e4a03e, 0x4feae6d34a36e6e4137dfeb770cc460009932d54d86000002ab9a828e91feaa06f50f4dab5a779769f8304f8119188088140465480c55b9514e4645eca423c5548c49c528152877b3f22e5a83e57e389778d4202c3011800, 0x5612eeac305a6d5ad3f06052731a3d0c492125edc2a051eac6850255757667f0c4000a980c55bae6a093f0605271ea634b2ad6aa46208c50e310004a0530a9a7107954a6a54f4e111942137db76282268b88c00128132814, 0xf2bc86e8e75f40940000f1ce39c004fd9c4a7c8f8000de9965453992125edc2a051f66a8baf1628705c935b64a320788396bc451f5900000b3ab803907200177ae61a83c40000f3b232000265046a980c55b0155cd412b8, 0x18899411aa603156e545390155cd4156b4ef2ed4c27e97218037a939653188028704a232d62f1382e49ad8c85de9a88f9012860940000fc0450c001125c05ec8f80050e1bd53018ab72a29caa051f45e7f3145840948f88b, 0x4ca0463102354c062adca8a7202ab9a82a420f862025a6d1f2aa06d5272e44647d9832d54c35b120afe5daf12009a52a2276c4188ab26482856c62000a567f8ad800adecc4ab000058b8880000ae823046000adebec46000, 0x15d8d117b0000463102354c062adca8a7202ab9a82a6d1f2aa3050daa4eac47d96aac1324c12cc5e42f84e81c189c31da86acdf0017900099408c629514e4460aa6b624178c174a8189b1179000046311de17b038b3000, 0x2a8485b081a688000d019cb567c0d21a400008c62720dfc80890388d80c80005ca974c7800028046315390c4e18c4c350a8c306a117b3a916d818d0014e5c360030460c710d422e914c48004aeac986183000dad0e982, 0xb805a0b400005008c620ae2003fc0b9f0418b697f73e3480001402318811aa603156e545390155cd410c42f35ad3bcbb5305ed3f0605272ca6047a0de6351540e22863cc80d23449242b8800ff02e7c1062da5fdcf8c4, 0x46a980c55b9514e4055735045e6b5a77976a60bda7e0c0a4e594c098d1e83798d455038d11144c863c2a1901a4924680ce5a2b567c2b7168c727a91d0b43ccd3ad94306c5f205a000448d89b10000b2289a70001ac8e91d, 0x7a89c46414120768ad956008000c11cd875050e55c09e47380018a4527340002354c062adca80b54840a011a7202ab9a7704b2ec1ea7e200180c117931a6f88b8250000ea241be000b21e618d0006291b97900005008c62, 0xb24802d5146310005214d29929c83d44e230480258281697c15604a002959f50b4000ed15b2ac0940002354c062adca8a7202ab9a828c40446205aa420969b47c0095518286d5275625aab04c92e660a989769a4e7100, 0x416942793e343e738003e87cc850ad800a6d55149b05ab0ac260cb95312eec02694c8a0a3e86da7348412900189030c11cd39cb661d24b15c478f336c2562a8ad825001028ad95b00012de815b000dac8f11e0015e08f11e, 0x97760134a645051f436ca8a72094e71cf0c4779c31da8287870018266e40021825000f742708c1550f50a3e88805e0f080081c2f42708c1542420b9cf0012a12ba4b450be23f1ce228f75b08bd39c001f153990eec4ad9e6, 0x17a344b50b6c00bd82fb306424045b000a72f748a48716cddc95e0816c0029c9e16c245243bb16d8dbdad9e60018017805f64e350809833c20029c8623bce18ed3610658002fb373b40029b5548f8a4d82d585613065ca98, 0x4c92e660a989769a6c00257da2da909e17c4d84311144173c95bdc0066739b63271201e4389da6727b4128005be7b4f6800412768ed0000b90c0ed00059c1c4388000da35057101610b641e8c439c00254539504738ed1e6, 0x14869136f3cc0029c8b63bc338d13982284e96034f16c0029c87116c778671a26ee1c4005393c2799b086216c0029cd2144cdb055090b610483880000808d53018ab72a29c80aae6a0a9b47caa8c1436a93ab11f65aab0, 0x16c1503cacb7fa18ad840eb934841f2ef3c200193b210be2d8002b74d17027c071496fb45b1da64ec842f8710001503c9da3b40029c8d423e4062239c0c4b005b000a721c46a38723e4045b52144c798f0b9d1dcd9c8d871, 0x596c30ff00052730038d39496fb4f08d423e405ce5eb3dab00fa8290c4452d840e61017c1e9fa492260f080004e6fd6552658f4aa8f2dc036b556b8961313d84c000adece8fd00001e2bc4a4113ea000359543da001f6a4b, 0x3fc1888a3080e20012ba283e8fe8e58333f48480053920217d012574507d1fd1fa3968080053739672c0057139672c00539202350ff062228809d25eb4040029c9011a81888a42490ee92d803d3da924148983f4808002c0, 0x1a0089b636d4966c4b71da3b4002b896e2dc0000502354c062add735040953bcbb4fc18149c7a0df2cab58049514e4f087116d7282a3fdb60db1bbb641a045d6aa023da1c4002c86a4808002939801c69c8d433e40501212, 0xc441c801ed2dc7690115ca420f577907000ba99095c07a5b8003dd0c4ff6d800a03156eb9a825271e837cc09652a29cc0c5aa5e4ed3215e617df695ca420f5b69be20e5b8e230d20e002600793b49242b8330fe8c0ed000, 0x92a29c9074c97ac2a3210bec60834f856e6c4c09099eab656d126bf428ced11c5aa7e8d38f32fafb4838005be7f0ed000224b80c09810001c40502354c062add735040953bcbb4fc18149c7a0df2cab5804950ff5eedb0, 0x3c200007df82fa0003594b2960003880a046a980c55bae6a0812a779769f8302938f41be6000420eacb001826423882fa4963041a7c2b73633d56c8f320e0003880a046a980c55bae6a0812a779769f8302938f41be604b2, 0x1467e96c890362bce7c3ed2fe82e2398000017e545395b4b262c83d344925b68d04240002fd3922e1bd49cc02007b47114b07a9157997d5b4fb4935fa19a5bc141803f4e7cc591c8327f126180000786269fc0004dc8981d, 0xe01c00007101408d53018ab75cd410254ef2ed3f0605271e837cb2ad60125453920e45cc05ca0a81e565bfd0c56c0beb64b925729083e5de41c004a8a7245d412938f41be603210be600149d45aa608bcd827cc1890916f, 0x33e406c11803066c50952142e4518405f07a86002000200b241496f3f4860001fe6c292d0b800a724046a487344451601fe5d492d090000c4be0ff1b10001503cacb0e01888a39861017c1f03db92b24f616f672600002cd, 0xc032594b270700ac1840b70263cae022000b3ab80380700027a4f89eaadc3000061017cfd249046258794f504a002b752b13208c0000aae6a0811aa603156e54539008096b5a779769f83029396531a3d06f0e241c6a11f, 0x2e8b6466ada3a85dd3bcbb11c9fa96d7d1d54e692523a4521c0514b1c2094e209b044b99810d05269241c4c0066088001e10560e00057471e0ac00577b045d16ca7797623a96d6b1d548a925234554e64385f492340110f2, 0x5269a63ecb5982992c00098084af040255e6ddf000716c8f88e208e1a2010002e668017cf6b0d23c2380002312d3d4388001d54e691d22496fb4e7825000010055735055f4114748faa99498188f556c11000ae6012bbd82, 0xa4548e43991454571798250015ce57581b04751412a68e85d16c8e119ab2696d6ba6a086e401102d7b2458a707a9e177cc233e088005730083aa91524a468aa9cc87014a0811536aa8c163a55854cac00c4b9ab6a623d4bb, 0x4a3082ae0711c002b9804b532b805282044a4ec9cb38f5586add5f044000024af8eb5cd410fc8fa9e0110000155cd410210092ba5d53554ca6a3a4bbaa94dab5d81b04334ea174592b64708221d40969c804000a0875524, 0xc121c02ab3b8487743800005026cf641fc12104838006770842389b0014aeb7093126000024af8ea02ab9a823a85d0712d91f83853c47d1320023aa82afb5dec11d42e8b64470e21c31f4470008eb5dc66ac9a5a3aa9cd6b, 0x3cf59800014acf71070017e814ada1c31656c893000266c1573014012d4cae11d1d65d27ead6a09498e2b6024e66d9396731c14979ac357eadca820eb24620708c492ef8af823c68a908700015fdb891e0011d53f56b, 0x1321c2680fc1542413c0931378256d855622480380008ff7214381128720ef60d407c41c9000011ac8883800014088498709a024055004240266c1475ae76a65d27e95ca09144b3abb56e44297be2b241409b20e6028709b, 0x28647d779dea4226e5489fb92df83b8a90015cd414a895356eaeba39789e93fcc713e001700a91360004e899a1c26c4f2d95b51644c8005be8144f0005be2784d800add4ac4f8990015cc05004b532b8470228eb5ae57a82, 0x284819801703e73c4c8a900007d870e41c6b4686d112c473c0000f1c638c0056a1c638c001770c4781eea2318648000070ae6028025a995c238114759749fab5a820e4b6c2a81fb9118808dec132ceefd0295b4b24a583d, 0xae8e44e7800ae6012d4cba02e088549c60e002a5708e8ea9f81bcc7a1aa4c7a2249a027c80a0e5de2829089f00003c7a0f4000b7eb81c638c00038573014012d4cae11c08a3acba4fd5ac54e07497826fd0295b452d86183, 0xe001303c75ae76a65d27e13e38e86d1110e27c0007000981df689fae76a65d0170442a4e300a95c23a3aa7e39e752c10fc52733480b216cc6844f8001535cc05004b532b8474af8eb3407e1014f041c7e0003c273ce7800, 0x96a65708e0451d65d27e50581d2589f03e39071ad15aa04a86d1120262d618e6a1ca5c7cc7f5b2a1cba4591f938e41b2b2c03593da93376bbe39814b964b44f800412ed8dd8000d6580b00002246ec7e000a7204809000, 0xb90a1c7d462022052f60d61cc1dee54319c6214998fc368e80e08040000edcb1b4000dacda0fc00078442885000012b9a82967222b38e41cc002b25651c8000720e35aa04a889002023981ec835de3586b0001521c2b980a, 0x1d5488380007da92eb9a82045798809f573830896ad10e000002573504350f7de6044002b9a828f556c0c47498d3154b80a000028110040de010000220091d6b9da99749fa5756b014a08470701527184f8725b61540fc7f, 0x1cd21cda3e00e40008b9c47306d00000f1ac3980016cbeac246b000ae6a0a3a55b030b6e3408ea4208af309f20250c548006c2bc2dc89f0003aa9108e000fb525d5b0315cc38530ad649061c1187071039000ae6a0a34070, 0x8d0239fe022bcc405c395928627e90de96461a24a19b0d8a48f7205000235979ee000448cd99b00143e871dd5887ac0050da22b0e87d0e52e774005735051d2ad8185b601254c7d4b41c85484ead658d6c12467a77a90970, 0xda1bc055735051d23d55b030b6e66821080010390955029e9d0a5a3d71a10288e0c208af310170e50d9186890725150a9292142041072000b38410820001b43780aae6a0a3a47aab60616dccd0800104aa814f4e852d070, 0x90c7d5110000155cd414748f556c0c2db99a0104ad294f4e84f5a5a0e11a047022bcc5a880a42286e71d24a740a4fce841352e2750703d5e085c538e26aa274005214252a50b8003157a109000590f4d0700001e8e102800, 0x20208aad8180e11d16da29420a5e5c9d01016a92e1342d4e78ee1340015c4ee1dc0015cd41474ab60616d8708d023a90a1004579880b8728679a53af06b60f5a020e27e8a400282952ac96d84ead658c9233d2e0720ef386, 0xa0a3408ea437996c1011867d502000a564d09a000ae28109a0005cab8d3709d0001b43780aae6a0a3d55b03157e3a4cd04210002561b261c92bab213b2a63ea5a4444d0ee9eb52ab0c925104fc1c8005735051a0475e6, 0x1029aa229000ac92badb09c58c9a22267ac25c31dc3650b4d9000a389289a0000095cd4147d4b52a5592578e956c0c2db3ba7ac4eac32694413f481248a2649a9152529831a7440858d1133d648c24d909d00147123a22, 0x7f8404ac943738e91f6a0594e4fc9dbae79c72cfe97f3033da7acf8570274002b24af5cd41474ab60616d8049531f52d09d3651a04752142008af310170e50dce3ed5e079a5383d6b63d4802c9188d009fb9e4528384f09d, 0x11c08af33fc202e1cac943104c8c1e89eb724004fbdd5aa3087a000a437a44f0000df1d034483928a84cd86c525242841ee1042080000aae6a0a3a47aab60616dccd00895d5909d12b4a53d2737427ad2d0f48d0238115e6, 0x15d8db1b600083d060f51ea0001d85c8ca3d400004ae6a0a3ea5a9531d2ad8185b62a63408e045798cf1012867d4619844476e4548000801b4378210e52b04e80aae6a0a3a47aab60616dccd00825540a7a7427ad2d468, 0x9ba3d4db0c91207a8e2220700ccc1080001e404e25f84400016d9fd41d48a919921926d243b985b2fbd3507e440299b40c9000fa191d8e41c0023101102839a089de187218fe80070e6d8fe9b60015fcfe9fd0009ca041fd, 0x165299520a90008244e89d0001721789d000240f51c4440e0199872000012b9a820801b43782199b1ea3a55b030b6c050729582747a4a98fa9685484ead658c9a2229024919ea8993524d48a9294c9ed3a50b5792e5554f8, 0x6803508ba453fa0029820ea443d10a4401eafb56aafd36c000164461ea001f03641863d0001fd41d48a919b47310f5353ed21829ac7368192001328a976223a9089f49630d998b20523b4548003bd48d7c1dc13e27461a7b, 0x18779c5907e19200007d394985e918520a428c50a44038f7d1cca3000003cd5df86c8e66fa23100003e9ca4c2f47f514d224617e1c0b99be88c00000f22e851a0440be88c00000f20ad006a1176c08a40000fa7218a91905, 0x4ae6ca562a52e02c854800a6124d4149a8e858d9eaa6ad649240ca92681396d8a9192188731b65fab616ad212c029886368b1c2a40024b186ccc590291da6d8005309352a63a2db54c3245524c2f46da310111cc8c0ef523, 0xae6a0a3a0185b6a9a6888f0e44d092281a530949a00090223d414744082a8bd5e6a4948a91a2a482ec4649b61e88b49a00001e78c6480000956eae8074b55cd41474030b6d5300a9a34c02756b95320492289926a44390a9, 0x1526ca54819a8c0280c4744f732a5ea974fc9d25c9dd97eae27a015a87512a280a0000112d5735051d16daa61207a8809c4440e02f3338aeeac80a52d7c0d90611b6000a0940d29afb096f310136400054804ab757403a5a, 0x50556eae8074b42a405063b7275ce221484a77a94ca9a47798cf38749cd89ef5bb00e00054804ab757403a5a031346b9a822686ca549b6015094311dea4675ef321433ce1d273627bd6ec050009a35cd41004ab757403a5a, 0x53e4d0003b1ae6a08108078f51d268804565801d23994d4fb576a540ca2a63f48f92e5c1458865e928e8aa9f58d2da7f29e2680000790e1520011517d72429a0ca6a7dae91b22b2032000315233aefc81f00a00134402573, 0x8403ca8a495cd4147a8e934559600748e65353ed5da1963f4972e16b09a4b58fae86582804f32f49a00004201eb9a828f52a2922b2732fb63a6009a2e91352ed0cb1f8b848f762950548042695f64ca8b5133868a515, 0xc00010cd100f2a2b9a828f57842884e0150941f468154930bd17dbcd0929222a7620649a0f46c8fb5ccc19bd70c8db204488491bed77268000618c25a24b639c7e49e91000004ae75f4cac8129aa25020008fa130ca9b6, 0x4985e8bede6a48325153b17c03d1b23ed733066f5c32317094db204488491bed7748c0016d87996c4d00057350408403c7a0a3786544749a21380513420262cf3de68fb4929157d8d0931cd40f2672664093254c01a5aa64, 0x9513452308e0457988097a70f094a1b2380a19525bed8fd25dce07056445107070001346b988e044a0af31012f450e128079511d123cb65b61c20287000050e908793b7015259f57484b52380000f2a2b9a828e9346340aa, 0x494002bb1bd37a002ba248490002b7aff490000025735051f545a8992691800021ae6a0a3a13400c01e3d051951344380623bce1a91af8045798bd387286c8d782547dafa1ce2b20e000010d735051d09a00600f1e828de1, 0x9a21963f48f92f26434886b5967d230bd5e092df6a4a4b90e0faab2120405c03093ec1a4000aa2f4914fb3e01929700057350401e3d2468e8010b824a96b2c1d0a795012f525000516a2670cfc184a7e96d141ce921791bd, 0x499205998294069993400005915133000a5680d0180090ec299926a2fb8212e8000435cd4147426801803c7abc32a268869646758173874952a9f306900003ce3df4620928005730e15ac10a828e84d0030078f4146f0ca8, 0x4dc000f0c454d200292522a468a8db000ae61c2b58215051d09a00600f1e828de195134402069a4948a91c87762325f02684a81963f48f92f264b808648d67cdb19551253434800762975c9432316bdd25bed186c260bdeb, 0x8403ca80d26d932d730e15ad4147426801a3d4d11cc45137521720a552a0656c51fa47c979327044324619167d5f9600e000007df052a00008c62ae75ac022823202f45e47d5ab4b4f390082edfc1424c8649a47aa89, 0xe7bdee40c5aa13978a540cd56d9ec7f878060348eb0e0001ce3444d41a40006b29401c000219a35cd410079511eaf08060d2994db0700c4779233625e2950030000c46d8ef39070c05008c62382d6c642454d45e9ce246, 0x9e2740055b031574ef006042012b9a825e219a3fc90878a38350e80fc9223bcb1ad69d2dc4ac97013cee27b1642752109d0002a8bd245294000311de720be010cd170c01817804ae6a08088144ca919b135e190930a18d4, 0x9bea9c0000f3f69ec002f0064156e426e0000866880605e914bd5293bc18802573b3018c053824b4400ee03d4840001643f3b8002948700c4779c82f8043345c300605e012b9a826de276cc00a4b51d861dc87baffc9a24a, 0x13a705ada451a85e9212a7ad6ad9781fd702f599edca572274005286a0ae4001c17dae81592af8710552d127b7694a3b493924a8d5b000a6a30c922af000d79c8004ae6a09373ed4f6e8168ab2580f74058c325ac8d7a035, 0x3bce417c00605e08668804ae6a09af09d2f0e1df3360564d6c553a07dad1153a6e7b818d2d4778ecad8801dc07a2740018a47cad8003ed09ccf57840c082401538006bd56c0c55da521c0311de720be00302f04334402573, 0xe02755e2b2ab6060a52f870c77ab98d470ee71b13ed6b6908feaa7588002ad818a521c17c0219a2e18ef06200c0bc02573504f593706348402a3b8aa3de969ce47656c400ee03d484001f33e870eaf00055b0314a438062, 0x7cce417c2823ac5e1d03ed484138050518e77297686609f25e3608480aeed2a2c4000bc0195ca910908000700c4779c82f800c0bc10cd1ae756c0c09d578ac9623606b6d88eb178740fb52134454e274000219a201817862, 0x54b1de58afd8b24f56cbae69e1c44bac4000825d7afd0015cd414b5b66a9a9adc85f6001af254620be40009d0433440302f2941c17c3863bc18802573504d81adac46c4dbd2a3ed5e2e702700a3deb10001de05e189b035b, 0x50cb2eb5c9251c66a503250e61c000576334668003ed87b5cc2703d7ba400df0c25aabfc0009d0433440302f2941c0311de720be1c3004ae6a09620d470ee71f6b616de909ad84e0147f428a5a8e77297cbde09f6ed292fb, 0x738e1c02006ae6a089a47f50c0beb5c92902cd54719abd65dd92c38588146984739401cd868005e2275c91c1b770556200011ac984e80000c0bc10cd10095cd410623bc1c0a509d588ac9eb3e6578e1d2a2ff6464d23fc88, 0x95cd411348fea198731600ec881484ead6cd5870001a87bdee32200005008c62622d80480aa738c58000140231888097a738c440039000c0bc10cd17ccd846a1012f492df6aff738c35603dd016c38000219a24046a17a, 0x332002b69a4332db0cc8007d76dd0d513a289bd948000095cd4128e334faedba1a64cc980028e4e34519300001e8690d000720018178219a2c39923e66c25e9c3aff52ac38003908c40518b3104d4c900039000c0bc10cd1, 0x382d6edd9336c0404bd39c7dac98d206a332fad0d1d3a2745ee62c52eecb8cc80011acb99700072066689d173786216c8c407b06e219d33320016fd703a674c001125c0620c40006c4d6d94999a274528bac534800007999, 0x3001d50d5b62d45d210e734800003004ae6a0987199c0172a3f952910a182a9a4ad74c249481916a3951ca33320000302f04334402573504c8ae4316348001872b24aee400302f043346b9a82494cc8eb35e4d4139b13de, 0x9cc91692d20017cc9710966adf3de3ac5e1d040f7db015870000435cd410060cd1fc9a02f9a20125b018ab6be64b865b351cdef2a570f2d5ee25a4840000306a008a38178219a35cd4104ead74d924555aaea98c14b6, 0x9534e69099669539863b6c84d7c44a2d46700008555bab51fc139bf59549963d2aa3cb700d938af4b5d6a8a319a5da9856b1792a6a9b4aa73398cb2ef6dd642aa55dabf556f155754ccc40004b786cbc001d98bcb5153326, 0x694ceac6df174d09a1385918ea867d4fc2a0819d6b3a00009cdfacaa4cb1e952d719a5dabad60ad2ce6b458b99c65a733fd5de1499d000acf5799c8009c8428139bf59549963d2aa3cb700d938af4cbe72c7f5aeb5451c9a, 0x5b806c9c57a5aeb5451ae15bb5e5693dda60cf45e49a7d4d29b09f218e2c60a8c700009e3fcff9c842a72b2600b25ead565ab7240dfacaa4cb1e9551e5b806c9c57a5aeb5451ad2222b74baae13844558532f662ce0780a8, 0x162cf5988c70013923fc9004e6fd6552658f4aa8f2dc69b2a4c2539162659781f2a431b0588009ca6fd6552658f4796e9755034c613c26543250f919832d4e63cb4d000ff59084f3e400013c7f64d568dfacaa4cb1e9551e, 0xb221488c80004f1fe7210a9cac98df8542e06116552658f4aa8f2dc036b556b8cd2ed57666d6832d5a5908c25e02a23604fb22f701791a00009e3fcff9c842a72b2600b25cdfacaa4cb1e952d25c2ce863e0023547d883a0, 0xad0bc2c58a899ce68cb1157ccc8417852b2231c0049704e6fd6552658f4796ec7f9ff390854e564c014b48c70a85c0c25315034c2952d225b56ab2d5b920b5c66976aeab859930922a46ac591954c6bab028d673330cb321, 0x3082a23605918cbb48d0009c842a7296904e6fd6552658f4a96933d662464004979ff390854e52d2016ad565ab71fc139bf59549963d2a5ae334bb51e5b8b75695755c2c98639700a8612985312337c4e4ad4ac15a44a339, 0xaf34a96b8cdbf4b4aba9f1be27244a4de37137d50264bd53ec8d0790e97302cc6c32d2a5f558522b0a1d493535c000139bf59549963d2aa3cb700dad2222b85408a86c2d1c8a99600009cdfacaa4cb1e9551e5b806d6aaf0, 0x5b61e43a6009bc6e26faa04c97aa7dba015e7c8cb46c0b231ae630640c81eebd153e40017082737eb2a932c7a3cb76bcd2a5a52a5f558522ae98f90009ff390854e518eb30ecc972d20163fc905c209cdfacaa4cb1e8f2dd, 0x58f4aa8f2dc5ba5d540d311511b136cfc58a81937c2a40c001661d992e5a63f82737eb2a932c754c992f54de234e805791a0006ba7fce421539463acc3b325cb4c7f92009cdfacaa4cb1e9551e5b806d6aad719b7e96ed75, 0x9bd635535f15b73ea6fa065e07ece1338664d34d70009ff390854e518eb30ecc972d2014139bf59549963d2aa3cb700dad55ae336ba9ae3e446a6f9b89bd634614fa5e08188d00040d26a54a6da431b10300004e6fd65526, 0x18eb30ec9698ff240139bf59549963d2aa3cb700d9385ae335695755c26b8dc4df5408767dbdd384c282cc263e2ea6141352700024bcff00a4648d4e421539463acc3b25a63fc9004e6fd6552658f4aa8f2dc036b556bae1, 0x2f5015ce3ed162001c82823ac5e1c3ba07b8fb427a6e2e418c1edbe00a2105880004e6fd6552658f4a9692e18ff25e7fce42153940296918eb30ec9192344e08abddc00726fa3a06202c40280092f3fc02919235390854e5, 0xa2e37473b8116200010d735040183347f2680be68804644c59f3361578f74bd3875fe30d2a5b809e75d40c76308678638000435cd410060e06643347f269241c802f9a20112bab2348c898b24261c2c6dc04f7b8fc8eb901, 0x5231d88a80000c0129b5555aa0bc10cd1ae6a0a3fc9093555d472a69252d97a2891da770850aa22a0001d38b2140015e0a002231c0007000c0bc10cd10095cd411990cd1fe4828e0d42c46384ead74d924555aaea9a5b2a1, 0x370001f33dd70e154d232d35c00171a61348001c91c18c40460c9690015d1831380016b58a3e623400289d1758a46400004ae6a092b5b78da618c4514a2c2d5fdd8216a00003004ae6a0ab58bd17845543492902a3a51aa3, 0x1e8e8e100000c0bc10cd17e42d43300450c96ab9a8223246adb8cb0a04e0e0b9281e5a4d726f35c002b9a820433440302f23246adbbdd348f99c380450c198659387252827dd5b0309acd70552eebeee61b835c00007dfb, 0x2d30f45010b498d7a1912e35c0000302f0433448abf2ae6a08d75142356dc284a316a198022867ccaf1ee97a70ed7a1943d7da708971c15ee4d1658552a47240040f83775c9c5bb65c5dcea12e1b11dc9700001e4b897000, 0x1437320d829174284002e01742e8000a140eb656d459142002eb8b98362e40000605e08668d735045e0e0a4c87a045f6bdd5ee4d1658552a4724000060cc0114302f0433448abf2ae6a085a9ae9474508d5b70a072408a65]
private def sub_c_0_5 : List Nat := [0x5f6154d700000c6b83500451c1994311505e08668c0f1424e1ad969b76f995e3dd9265e9c3b5e87afb45d1f2234708971f20015cd41513a2f455509f353d06ca91d34c10dcf90008ee2e86c0ba0000edc68ba0002e68bd15, 0x22fb5f33dd70f6e027a52392bddaddbb9358145d2a1a2e468e141b25c74cdc437b666905d0000433440302f18f0c9af00422afc92d2860cc6b94706a392320f940f7ccf748c97a70e2e61e9383856ee0d9d33710dcd24b5, 0x5e08668d735052414706a3ca455f95b823494ae612e000fcadc04f2340002756b22a4540056f66c4540000605e086688c76bd0c85d43d4985e8643e6174000035735046ba4806a008a3810c7f269344178c7864d788abf2, 0x50c198d240e144d7925600b94154a90a2000010031e905e08668d73504fc85128e16a2880002f7e46b9948a20a11b4c3188a2e28800138b9879051514144002b752b1442880006a3cb730d700009d5ad9a9a4000010031e9, 0x39200003066008a1810cd10e02c6908ba14462dc9257564e6417b227e503981a5a25c6b9320c3b7a7240057396b2c29a90f9029de7c4f456e6b800573505802e50552a44b80025700c08668804ae6a0a0cb7f2f0704f492e, 0x392a86c6cb639200289ac5a2a724000701634845d25700c08668804ae6a085102e86462e0ba4c3931fe4821c51d10df598631145cc3000043344380b1a422e92b8a231705d2643200c012b9a863935ac5e2d5a5a40134828, 0x7da0445d2b24ae018178219a2012b9a828ff2409a21c51c724e111a886d7a192f974cc42ad972030cf4b191a00001802573505241470218fe4d017cd12f0705262f72355ac5e8bc9252696aa893b8468005735052423fd17, 0x50524ab59723c8c422e9d23ac7097bd13a2e466dd9f331022a49b2e8ee7506c08a000b416688a11400159257620759af2f738310e0da1a3a544ce9000a6e748e9000ae2748e900005ce497b9e40015cd4160025d720b9000, 0x1791fd6a8c900ed93041d2000fb408d735044d0214b6082400622d523c2f0c30000e001810804ae6a0858d211746188d2860cc229470b5ad62f640ca3546a463b0b10000180228e05e08668bf216a2d4003ed022ac92bd73, 0x1a0bd9764e1210c5552cf4213378ab9090004996d2d1680341a7b772104267c109000ec643bed0220bc3347fb7013c2cd9ab376e464b641202aa069f20001c05891476208668c877da0440302f0095cd4104e30cc8d78066, 0x7da0440302f0a85c17b9e4382d6c5340f2fad91355bb5656ce9aa029c2318ab800ae6a0810cd100c1c0589143a47c9d8c877da04417804268c8d7b9e4382d6c5324181e064beb646d89aadd9e95653a5534ae96c8082f8c6, 0x847c97803d3f600013ad32227c80013430c7c8c30007da046b9a82b904786203d5e01082acb63e4000481016d8748000111624503800604334402573504ec4e91f22131fee42862af220a95b90aac8c8480076208668c87, 0xe0018025735051dcfdaf02681de3fc882a4a182adc8ad74c249481916a3951ca340c0000257309c0f4c31f23f600212ba53de618000b12281c010cd10095cc08bed213484e918680abc0fd84e3df094848007da0463bba5, 0x2a48e8005210435cd4120680a0f89a23ab901542a15240c000035735040849a47f0cc011431091624503802f9a35ae40afe724d6e551a46d89a81497a680acaf5c3861a9682d2074740001626740e00010cd1a4274858914, 0x920a38351c91ce53d74a4200003ca794f000c8d9902e4ac0010324ba42424589140e001810cd10095cd411348fea183323ab915ae40afe382e4a551a482a759af26a2ee7a6ddac47494c15948829b76121000ae6a082a854, 0x3a906503a4c4c2000480aa82e908000b12281c00302f04334402573a4281925a4209d6e41f03d3f6400f909020262e061d46869a8f7ba67faac86192d0991ccf3a0600081925d2116245038006042012b9a82484c252b066, 0x25ab5168828184df5760003c314d6a00018601810804ae6a0a3992d818499688075b4309a0cb61b0b7a45a6e000e655940e0433464380605e01061a618e64b6062d100e309dd4b549896a0cc25316984000513470942618b, 0xc11034f7a6e000ec410cd190e01817b9981cac921231186985372ec3ce62c264193a893103a6100030d5900605e08668b7f82f0c9262ec8187509684c29b1f941aec0010c861deb56401817804ae6a088026640125e3f286, 0xaaac0c10b92864f8d2904f924c8d78a8e2682f651c8b546c340053690355c5c3030001c05891440cec410cd190e01817804ae692cbeb5b1202ab0436f00e7bd6ac0d178bb0000219a321c0302f0095cc275b94c25f4480aa, 0x61a454002c86b8c340006b2a2544000b1228818381095d8e655926e76208668c8700c0bc025735055ae9b5556077adf030d6fe7a587286920a38351e522a454000060095cd413359241994749061c002b9a82ad601802536, 0xb0537ec0a61001346b983e07a7ec801f212062da1ba64d4818001091624503800605e08668804ae6a09034877629b9763994848c48ac0e4c37aead80b030958610665a2b563fc90b7163496a8e2a2166cd1c99be39d20933, 0x4747060adbb028e82b9b352b11de5b2ec3a8afd62158000052313a06bca088022e847606c101690499940dca910bb0005735051fc3bc882a556eaecac4c240076c824e7368ac04d44e89a7b1580001acac158001030ea132, 0x7cd794849266ecb688a8006d6458848008eec24a7b0b3cb75cc32e96ec8485880000c08668804ae6a08380b12284248ac620289951552140c3989a47f0ccbc4e0b926b6e81353407487a4ac2860e000290a655e2e4a31134, 0x1d423eb5a820aab6ee41580001c2545735052a6948210080194347f268cc940c77920a864a04651c7243555b03163447d6b05f3460c8b122b6e22d5d926675e12ba0bca794a792622c454002c876e458001d64cae1dd02b2, 0x5a22a939d8f9793093d27f4ef31a8686f2764730401a03400296ad52000a116227034c680d0003c31558d0009784017604361c1be3ba9c1db2f6938b40de0006630e61c00046b1a61c000162ec5d8000663d15d800254564, 0xbca4fc37a2c47211e0bb1b4ae0be1e81a0012a2b22829529e84852950223eb5ad57fc401688aac108b01e86f61047017923238000164502460029b923238000163d40de0025455babb334485645052a694a8111f5ad6abfe, 0x4de4d67e3a21f175d868470012a2add5d99a2407217eac8a0a54d295023a847d6b5ab4b5ff26303401dd1da9984068004a8ac8a0847d6b1d556c7217ea5a98eaeccd1212a694a815aaff8802d115450cac01a9709ea6491c, 0x9281188a9c208f03e0da523cb094238000435cd4100400ca1a3f93422a045f6af0920a38e49c20e12a254d29664a063baa19282102306aab6062c688fad60be688b194e84af29003ae29e2d52d034759c3c576c93e90e301, 0x1c2545735052a540d2911f5ac0302f043344021d784a424f49013ca4008e22e4bf08dfe81124600104c2a2380020cc0f38413e0dc253ca454000210e12a2b9a82952a063bd2911f5ac0300450d1fe4813451ca85991c9, 0x3213090045c48d6d0cd847604b08000d6584918006286a24f91500011c108709515cd414a95031dead818abb4a447d6b00c0109a2a666419a4828e0d4d4d509c908c2126fcfb54a454589234b563e5c29699542d3f0b1, 0xb6e2c4000210e12a2b9a82952a063bd5b0315769488fad601817cd100811c58c7f0cccc8210552b01de074260289948ab250d41dadbc940a075e129e92c2705262f1424400038a72fd4b6f2d8161537c99047000129e517e, 0x81e140000210e12a2b9a82952a063bd2911f5ac034d108e0b8c5c251625852b1150a0c94238000d4142db85000019827db82c200010d730e023eb5ca85052a694a819a262e1282e8ef56c0c0062685623f9150ccc9435050, 0x8fe0863bc905432502355b0317c564d2911f5ac17cd105ce1cbe8900350945384f81e0680007095156c0c0478c45629624b4af5cd414a95034a447d6b00c0bc10cd1008791919d62f0e1d8517d7ccd6c485e5b7b09653a52, 0x3337a45a8ba0082288d286114000eb02e4ca928ac050000a083316109e5e01746cb7c0f44200508e000384a8ab6062b9a82952a069488fad601810cd108f189259585e01400d16184a2411001a0012a2b9a82952a0403066, 0x9a2012b9a820e12a047ca9ab75ae94a8103006adcb223ae96823999bd22e92bab20a022a072421441569ab9286462def4174a45eade8c39606b86889a21aeb80d000ae61c047d6b95006adca829534a4032810420bceb847, 0x51c2f651c7654611c005730343aa919b6a4948a1939276211db43ed0433440302f1409b925b9990f7ac05a68aef4b5be8c20a000010cd13175cc0d0ea36d48e9152400895d59399748fb4f79e40844b85904700001817821, 0x87a9b92e9348fe8e94340e3481c000047ae606875523a4549010cd1008240556084d47bd8540d09c140005730343aa91d22a48ec410cd190e6d80302f008a09c943208eda1f6a4b1409b82840e7c0f8eb5a5a4a449e492fe, 0x9272094e88a000010030500e0acab981a1d54929182f043346914872fa11dd326a7487a5ccbed7626d8972f74833a4aba64a6b1ce5a9e7114000238219a35cc0d0eaa4548e9248736c018178045045f5b23ed832dfd261e9, 0x36c1384555bb7218c0c477084bdce0a4181f3a6dd8a23a8ad99688a0003aa91d222003d51ed7d838288005730343aa9100605e08668d23a4921c2817d0e0ac9ccbed08ee99d89b61140261319c2651fa47c99b955f57bdbb, 0xae606875522a474924380605e011410470a05f4382b2732e99353a43d222864b098fe8e8215ca50d1de5b488348648c8ad918811c0000400c140382b2ae606875524a460bc10cd1a4521cbe84774c9a9d21e96bce65f6bb1, 0xe00001080608e19802573505241471c90d51fc9a01a1d46da91d22a480be688c90a0c243814fad6c2e9b5d7aaaba5818bc3dab542800090ec24a7b0b3cadfdf6b64155822069ef0e0002439f12fac2f041460a000010cd1, 0x7487960d8460a013a0835e0e096827c267e31ccb825f8ed28abe84f0015cc2804e0433440d0eaa4548e9248736c01817804114241b23ed8329b92643d14400243b7f7dad905560881a7bc4500000c19ab9a82abb56c32c97, 0xa480be688a2564e65d31c24d4e90f2c1b820e6d2604609f0d2dcc978e6eeacd13584d288b8577afb60866af43a8b6a7f0b109e000359671620002382100c19802573505241471c90343aa91523a4828959399385345d326a, 0x7626d80302f043345b43ed4dc28017800762ac9ccba41521c000257496da028000043346b981a1d548a91d2490e018178040a01382797d1202ab0440d3de13c005730a01381080608e19802282920a38e48700343aa91d22, 0x4b4b99810bd04200003004610cc08b9ef7c17ac0581a000012b9a820433440301a1d54929152336cec4238668ff2409a28e0d4725fa84f7250c8c58500e0da0178e7613128a79d16160180004f864e4ab981a1d548e91524, 0x5055f50253660668eaac7a0cc00010a4c8331021904f0010d2069c4042001f6b994540180257390e9080d1c4317065260211877ac17b211d411c39577a5adf46101a000ca1039d408e002f580b05e00115006009039f01ef, 0xae6a093b8a21353d0300a916b25c510005be7e05a800ae27dc5480066ec842f8a20010c968ad525a99a3f2000d40029a18b8640bef58c3ae613925806504198924824895dd004ae16f25c2fa77552cdc3009a0cc00002573, 0x9113743f01a0015cd25d34034138ae3ed7320114125a09f6e43324c82f1a0f3c7325b031dd0070cc00125d34034fb6b984e00896827db973257017deb18721d153b1505064335e60d430a570a2a6cc0eaa8660014d0c5806, 0x6fee485d000a68010480aac11034f78b50014d2b9ca81d56e4ad8a2000e4a193680cc0029a487454ec40357350492df681a732138ae0c3bd60bc333288ed2c25a9773a85d0611005b2b469692d05106abba782b7366dcab7, 0xcd4d2438060082e8ab88a2ce2404500001e584b3800356bcdb20540aa71efa6007320342116100003006a6401a0029a487454ec40311745b82120af30841502acb69c6468ab8008e71f94211a00121d153b1484d90e222d, 0x8ff7207b99590666400004ae6a0a4095745120abedc87fab6d2d4b52fc002b9a829111fa399340f2a1271957000020778ef0014d243a2a00c0685aaf37637ac4517d45a1511d0554832ca3f1340f2a127188a000ec51501a, 0x18d1e9974fc518fd4ded173ee0029a2140095cd41474b90726bb900a5a3ecc89d1000dad0b1c9000a0a060093db720ce0008fd1cd28199000f8eddd735045f8ccc888fc7b49940c2fc001f1dbb4501de4114d3a85d0f6ad9, 0x5b72b93bcdd3f126a4bd7d264db2060d811400143aab8fb3053c9f8000229153b1a6806a438b56c8851f19c400cbcd168a60083bcbf4243329685d042b775cd4119c26525e47c990e67449a2db3db2d6019d45aa7254ed82, 0xb774d1b211700cbceb98ba2651fa4ca283a2b6d014e118c2e8005bb50503168809200319fe9919c2665140ba0014d11501a76321c5ab6445a2990a1c400cbcc0257350422877be3b765f85d42408496ae49f790338ce8934, 0x14d003117388c20510000354d243a2a76201ab984e1442d579b6436822aaddb90c60611805508516c450007628a80d066a6921c5ab6436893207a2d482298e211700cbcc453a41741511d0558e655c9a2934c92d445000, 0xae6a0864b09b9410a44152082400f90c45aa2296c8ba3242f0b90ba001029a30ba000825d408a0014d243a2a762012b9a82034198450a26c8d6f040b53deda13556b7c0c2a9b58e4a956e980189354d640b035135563e81a, 0xa680186a1013065f80025725c3bcb95242a40025455a5052a540d291d423eb5dc9b901e4778002296e6540ba0003aa920b50014d0035735048aa4381a4aeac9ccbed1741385aaf325d802e50429117243181a000fb559257, 0x2e0d6d294df5ef6690b000a6801979890155035ad9d1ae60685a8042b6f98eb17805c85207a52408af976a642e166a6fa120017aede9f7b350326f92d408000f0b953ee0000d53400c010a917e5e6240551833df034e8800, 0x1747445abdd424404bd40d4b4351b0a8295023e54d5baba0629aa164732b25f92d0be9dd68d271a085800006ae617539cc261c9dc9dd275a23411c800ae613a9a01a1747445abdd424404bd40d70e35003004504af9753ab, 0x4dc2d03a8000589b937000af713937000ae617c0326ea4ebd9871082100002fd275ed6013700098443c6893a872d9cbf96d73a9a0000060097ad322be4ba0026110f47a0009d0ce872d9cbf96d73a8e400004ae613a9a01a, 0x96b38932157585766dc46c2f01d4005730342d4271d1174d85eed340088486a1012f4e1e06be84b48510b23947a9743a9083b8b543a800ae6420681080014d10a57316a2e9b08064d017c840d11a0339872d59ea1d48ecf8, 0x1754d00300450413d2d4b58ed2c0615350aab456ad2d57c400968282109e26cd8f56f702444739ba3b1bb2d95b45d3023280be2ba61908000786209080000685d57309c2d5411d17ba1d42a23a0aa4d03c81896556d4991a, 0x7da92c8097a82e47400004ae6a0884600b945ca3a47f9115ae9828692522e40a8e54728c8400000cc84bf1080015cc0d0b5a680180228209c2e83aa4b2b830c842b22a45f95f59d7e47103a8000eb5cc2715c186fb52581a, 0x8fd20d358d81ea8f4002d52014b41417800c012b9d6b17a9a47aa8937241d1e8000aa106e91005aa858004a82b156c0c2120015cc0d0b50ea4229a0067da474a94a8ab6061909583a20008a15b7cc758bc02e429494a9000, 0x8a0990a12228549b095b7cc108bc02e4288580c4b6ab68f6e95990a903e5911a332a4e715e696a31aec9c94c87dcfb8000355cc5a875210744033214254d0a921603156c214b6228f990a15b05c5e1b0ad547ab2e0791a, 0x81a968ee0d847b6e2df20e5968e82a93403046aada68000421eebe86bc01802573504948723306468392ea5406a1663fc90ab737cf88182e1636f8abe22c5451e80059615659199ace390720003a35cc0d0b50ea4229a006, 0x4b4bda5f8d04eeba693cf423610d81a68000129e7b030012a2ad818a5884ab9a8295283139ae9984bd8004a8ac823d3b8ea5e09b8682e9000785c9a6e0015cc0d0b50ea420e8d343eee1c3317a202011413617d16650a3dd, 0x9512a50955b502cc191a0e4ba0601ac7f9216e2c6df13e29482ccfa22cb6a6fa5f24a595809650014dc929250004508488f2120029a1f72f44046a1d1ae60685a875210010802682292a047a12ab627ef2d6baba06206d2c, 0xea420e8d343eee1c3317a202350022824d103084b617d1665eec0d4b45951c9ae5961547201896b6e2ada641f855c72000008968843dd7d001ab9a82660c8d0725d06b6e1294df35c8a0d7000210f75f435e00c012b9a82, 0x229796540e4000068722d10ea452f2ca80ea000722d55a35cc0d0b50ea420e8d343eee1c3317a202a09f42141f8c8d0725467b036dc23d0ea0021eb615aa400210410312d88555b1c47705e8d859720c8d0fc0015cc0d0b5, 0x80860732257cba8619d10001d40a462ae60685ad3400c0119830c09c45d911ae0014d03a81a1c842808c62ae6a08b292e67b03897000c0172a44165000046310fc3888520bc40498428000111410f5af4324983207e000, 0x320b548052d02318921014008a08d71c4317065261d109d5ac5eb323b8118229e70e51ea399aa00e80a711f71dab66458ec35c000df877352a94c21f70015d8d51aa0014d03a8118c46b8c5c1949871121014ae60685a806, 0x306ba9a07502318921014ae60685a80681d4d4612ea4ba0891e8000d76952e8000343919e9d147a000d75340ea04631242ae60685a80609c2f1982ef2028080001a5a2390971d135ccf4d70009515cc0d0b5a681d5688e4, 0x8fea1ab5d3090324a45a8e54728c3a800a68018025735040685a8758c4045211ae3a24ba06202ab60602aadb81d1d0270bc00ebbd8881a0007443a81aa695cd414a82ca45085202000069011d147a452541d10008f60655b, 0x11d4d0e218b3d2f7211a5a499309762273d2001011000508bc0018a45e80800282ad74c240c8b35405ac11d1000351889ae00005008c62ae623a9a0060094b6c10cd3a8b240383d14ec4577890154e70970000095cd41474, 0x5de2e81eb60200724e88000095cd4155b030b6e3a47f50c068971aa902745328140231882ad5d11d4d290a179524000389b45e29d88dc95a21dc724ac9be9cc9ddf33d2e71d724c152320548000095cd4147400e4023fa86, 0x74d09a6f932152002b988ea68018020f1b720f5b01003928f4000118c54d0020901547a6089ef45e002b9a82ab60616dc740aa06a9a0048c4044549ae3a2240551e98227bc5480002804631090154e70f4800ae623803004, 0x9061508d1d10014d0d74620342a654521ae6238032828e92211d07745e7447884e07d72497000ae60684753400c0114155b0301556dc748fea183adc88c4050971ae1526a917a3da437a50b90000e26c53b08b92b44c5877, 0x5b72a290d7311c1525911a52738a5a8c34c87991e9572e915ec11570014a1b823d00006854ca8a435cc4753400ca0a31011028994d712e5b64d03c9d15ded6c480aa45ebc42a254964d894991496a1a46192e0001381f5c9, 0x2f1055292fe933668510000342a4975346b655c550900f24d16dca8a435cd4116511d2c88d2939072d41f0a2228d84fa9997209a14300001e9a13400012830e18a680004bab9a8215259403004144c21f01ef1440003c934, 0x2ca23a9a0066b6240ab8d470e799259d1610bc48a2547d055c0001a1524ba9a35b2ae2a848079268b6eb988e008a185104e3a2ff51425a96a55c0012e0342a654521ae6a08b288ea6801051114720b2db095bad692df69f5, 0x70e6f88a0f139c1381f03d3a31ea39c8320092d142875aa79a5adb818ca2a709cb0014d1c397a2032bab988e6c2fa125bed4286f913c4783c728df00039472ce64f23940016fd70398730000792684b80d0a9951486b9a82, 0x202e1ccd30864a4512a3e8144002b981a11c55d1d12eb962a5414889514869a0065ded6c480aa1442880012e0342a654521ae6238031340f255ce5b6c5de92ce895700055c3c9345b64b80d0a9951486b9a822ca23a9a006, 0x11c01941330646c2125ca70ccbc07252142efa1074a8136d781ac7f92156d9e9f10316e2c6df10b33e96d11624a4d458b01152002b981a11d4d0030045042a65416525c55e3a47f9108eae5dc872f5ae4928e9401cc510d4, 0xb9309152a5a4a45357da5426a0020624b7dae7096dc93eaa952d47696073623c1e3944b8005346c2fa17fa1424a0000d5731520f4802d513c13a9a1ae1445f84755b13f6e40c3dd1844580053435c288bf387202352b981a, 0x9504948a1fb15d1ea399c925cdbc8f35b5d44b5ffdbb18c4d5145f19c22a40053435ce1c0d0a913d5cc470041a8404bd0a22fc1381f03d200458622d99504948a1fb15d1cd4147a3924b9b7c0c00cd6d7512d7ff6ec331d4, 0x7ff098171160012a0548a2ae60684753400c0123124b642ff5eeaf380a0f52d1146b6400f91fb3cc750eb02e650cf11411a22c0005157303423a9a006008a086a1012f4e1cbf1ae1521381f09e07a401648c4818b556c916, 0x352a2908a91455cc4753400c0108b09038862d102ef84c0f81edc9200312061d45b24b9529a9098ff52d1160011f8ccd9a264f818801425c000548a2ae6068470060084599842407c0f4f7a5ab92401861d4028ca152999, 0x3ec0f81e9008187509ac738fc79cab81474c8189911ab7c55c001c43a41306195700006ab988e00c2a57783d188b64802d58187c81f0a2a685c096ba6114819351a925cd01f68c231a4d40018a25c4b80057e46eca097000, 0x3960020534a31a0024447323520e4a28c543280110000352a2908a2ae623a9a0060091880a3306180f81e9174d47bc110073e4311914255b2451d308a7246a5a611a00e0008b01a95148454d7311d4d00309038862d102ef, 0x3a87ece4de64b4ca0619706c20888a18600e0000d57300c238548a22ae01d9083d201030621f207c45a54521a68011413e62287ec1117025aafaf31cb4965f5ad9e6688758fd8001454d003573504c31353a6724d30c6a87, 0x7ba27c611570015cc0301a11c2885491609d4d0022828c40518659d3de55c003216611888b00015228ab981a11d4d0034a8a4201c273215df1884833000e0000d4a8a422a45157311c0180228222c55c03b2107c0f4801f2, 0x57d69eff9570002a45157303423a9a006008a0803d5b03055c481c4440619908e65de05290a1711e402b58a75a34b4722637b8afad3dff00e0004f5b96c061800007ab6060548a2ae60684700622c1384f03db724016a957, 0x15228ab981a11d4d003004504240e218b2ae1381f09e07a619b01f21882e96ca06114088d4aa526aaf9fe9350014d0e209000eac92b8a91455cc0d08e00c011411081ccbbe90a1795023c8055bad629c0c2d1a5a39131bdc, 0xae6a09ee5e63924d4000070c54d0021176442a40001a00e778312578c492db08a200001eb98eaa460680053400c012b9a82034238510a900e95d59135306458f784e07c2781ed9d84b798801f21882e8e580700001d59257, 0xe778315340095cd411001884d4f7a5a2ae72d8b1e939379cfd80000e778311727bad842a8c396a72c0000426a7bc039de0c4018c195761918925b612ae000021354b4750039de0c40180a3d67baca06195700001c31004, 0x3124d0005390c4778c4b9058056dd01d63120013281100e77831534ae6a098b143428931b13de8816ecb28f5a52724000078c4be10915700001cef062a68012b9a8226a55cf7a5a3960458b143428725264748818009a800, 0x15cc270073bc18a9a0a9268c44bd38724a5f8b91250015cc270a900c7ec1e9343064d6310146184d0000073bc18a9a3612b6f99f69784291009a80026a2a4039de0c54d003157392848b93dd6c256ce5a3a7da02cbc134, 0x5def98adb5b154850bc39c05ef7608c15ad6969291345fc752cd1079334c03a8003c25749a00000e7780d06224a421b0beda68012b9a822f4e1dce3e805e851eec3dad66f96dc748fe1d5cbd8e9112494719a940c9439875, 0x152d6d17b24ad6d892a55ba520629aaaf90c0600001a24a01cef062a6801ab9a820ea994d72ef6b68bd78b620aa9500c55b0ea0000d12500e18a9a1080ea3508bbe60ea000039de034188929086c2fb5c853400c012b9875, 0x68928073bc18a9a0060095cd41075030c84842f01a85e9c3be87dac8d072144a91fe1ed2937c2a461bdd82258d2d33d6040100001a00e188022238ec678548000ea068928073bc18a9a006ae6a080a26535cc3177917, 0x5b4244515eb4c92c2c78d1110d3c830a9000448820a2000b7c488910015c4b58750014e4098130014e4080100014e69d81a000710039c69980600053738a01c004a81d559003000a6801c311de03428802090202711b0004, 0x274f65408f02b512b256ba8aa09eed468f01d6c8294244b66692da12228b03aeabd601c00004642f9ac81c400f330038000084069c81a02004809d3d9503bcac015a89592ad854a8aa0aa347895279c3aa94244b66695ef, 0x1de5623fdbabde3e943ce84c96f935ce1210001752f314441000004030d85f31011534e40d01002404e9e807950056a2598ac818ea2bdd5051e6a34780da2b94a1225b2b68488a2c0ebaaf580700001003901a7206808012, 0x26b4d96d165c0172a2cd64b74072b5bdcb9015490cde3acd79283de2ae002a8d5226a002aa29424a000022b2a72068080120274f65408f02b512b255bad7515415468f12a6af59052848a94a819a4b6a2cad9122413005ca, 0x1a960abf19e7794869136f2ba00007d5a9514e455551aa5632aa4ad4eb2ed3e1c32baa6e874c8b60300e82382ba00007d5a9514e45548c8eca6ad80c03a08e28750ca20b0cae80000801c8418b20224159018b20494912f3, 0xa294554f97e00003dde0d422ef821f9c7be98003102d6125c80000f15e5f2ad4a8a735ce90d226de0b8eb3876897d082be005a45eed3025e019d6dc802d600007d5a9514e5ad8aaaa24a2b995d5296886017c15f738ceb87, 0x3c5797cae768aad4a8a72d6c555518ec5acb957e03a8fac1139b6c4dc3c52f2fd82291d206de415d916b00003cb5c7615e5f2ad4a8a7245d353e07ce71efa600a46c25d93a65da1921948d9062288708422298a47a9d, 0xb4556a54539120d6c5517290ee61d89174d4f80e3df4c0078dd32ed0c80b61910e2fd24d48d17a26b14b580001f0c8e3d73ab48023f48f43767c2328a8862c8f9aa5a2d45e462a22fc000078af2f818a91d206de415d9172, 0x9514e44835b1555ced116b82271cb6094870851b402e3ac5e292c3ba428adc1ae805a5ac0000fae768aad4a8a72241ad97c15e5ae90d226de0b8eb3876897d082be00c40b48bdda610bc033adb9005ac0000f2d62bcbe573, 0x22e9a9b43e0864946ed431b28118cd00054d7ba4622890156a545391202aab9c11b602fc292515aac080e8d422eb88c4c1787e188c4800a43488bf10782a05a19321877800c48000105f8bf000b1139022af12fc00007d5a, 0x334002f748c2e0624000540ab7b8b580001f56a545396b75449415d2d7631535ee91920152a2891a190c497c15e66a90d22064dbc3107805c7589cba603a5508995d00003c5797cab52a29c8906b62aab997290ee61d89e3, 0x5eed101adf46d06f80000f15e5f0b5d5a95066a39c7e33ab9d782fcbe948a91835762da0ce80001e2bcbe520a42ec57b86506acc1b41c733a00007989a6a5aead4a82e12097a168b7b7d096d2f26ee55af03569348290dc6, 0x514e6a3bc321faa7887516a2ea887e80001e8001aba66d071ce280001e2bcbe4a8a731ce3f24f37d48290b9876245d7b8849072511f2a487f24d419c300003c5797c37d489b79053acd10df00001e2bcbe5392e4e61d8a6a, 0x3cc4d35b185aead4a8a72241ad8aaae62bcce86405a70cb8476904bd2de8fd37d23ecfa8a8eea7a52aa2a2e375aeb5e688d24968fd00003c5797cae74d6c65a2ab52a29cd20a4321dcc3b122e9aae312d38b23ecf846, 0x9051d87e96bab52a29c8906b62a8cd5bd0c80b487520a42e620b91738f0f48700001f5cead32c0ce5ae54539120d6c8703570671efa30c6889a887000ab52a29cb5bae723ecfa8a8eea7a52aa2a2e375aeb5e688d249690e, 0x6d06740000fa72668e396c706d850a52287a6680000fa721a482d22a4705ccd00001e3f4c496bab52a29c8901545c24110e1283096aad103a4b571168780e703202da434893532c720c41d004521c00007989a6b630b82f4, 0x5cc3508baefbf148a0b99d00003e9cd20a4305e43b98bf045cae800aa24a2ad4a8a722a9ad8902ba5ac7e90e8e71f9278c333a4380000f33b48290c177626ace3af76d00d4ce80001e6683102d1acb9d782fcbe94881abb1, 0x45348a0bc877317e08b9c600156a5415d3fa674e319d00003eb9852ab52a0ae9c682305cb5d221acbc0e300001f56a5415da725b0df1c35e148a43b98bf045ce3000ae614ac816b5b6300e1800bdd231141be00003caed39, 0x1810e0f19c900003c8755125156a5453938c404e218bbf091518d21a44db2fab4074c9a8e300021d5449455a9514e6b99c62f48c03102d0f04e40eae207ec208ba31a43489779c600003c8755125156a545392ba7f4ce82d]
private def sub_c_0_6 : List Nat := [0x1ca00025bd23e6000e641e16889a7c1cc0007304b4479f02d0e60003134d461400a5a7400000f38c2508755125156a5457348ad80168785de4e6c805203ab881f9c92d6624618c21acc24c22d137e4b5b6c7e49e72c0000f, 0xaa24a2a955a9514e6b9d223963508097a3a1044295a25cd632aa0641cb2b5535ee919235528e500003c16d51aa5552c60947397d3015224ea17a5da494f8538e61393aa4dcfd1133e625ebf2106a888e870e51ca002b70e5, 0xab52a08753929c915ccdf4356ec6b9c1787a62ce582d0f1064295a2272b9ac601d4d57ad714aa456115f1c9806a7300000fab57d2fabe031230c614765a279c96c73396000078d42f521ddc862be90f4a700001e7184a10e, 0xbdd23246aa5398002ad4a8a727108bb9cae614af0c118e6d04968e500003ce309421d5449455a9514e6b98e529c915ccdf43989320cc3272462c5002d0f04e40eae207eb999826a2d6ba21da2b140000078e538c252a8928, 0xbc20fdb6b8e4206fc0ea4e5ab6ec61415420001643bf420002a886205a1e18413907e0757120600003ead4a8a722810a1c422e7184a10eaa24a2b9e027397d072ae60c8730fda44822945f1c3b2f03940055a936cb0fd800, 0x618758b5b6282b6ee41493936319689328fd23d4ea1200003ead4a8a729310a1c422e252205f4748ef691892420c30b5dca82b1f909132420000253be42400007d5a9514e50a1c412845d26440be8e9291bbd3acd8849573, 0x4a5262ecce93ab7ea29ac946c8f80028436edb5290000fcb64dfad64462ed528ed2231ce3f3434d6a1249c945488f8002db0f32351d00001e2529a8c3b1888d7a57e2ef08d71236470002d1251b19056f5a2f00024aad3a0, 0x686b54321f7164624610a000003ead4a8a722810a573aa24a08b9c440c438e3210a4424926094aa4495730644257d2fa9cc3f68bd1c23eb9d6315322f00003ead4a8a729304a09282a8ace63e8ae768ae723a54c8fa41c77, 0x9514e643d51ae69320cc323171001687840c4e48ba6a03ab89e283f400cc24c16b7c0f8d288e500156a545391ca5e8500a000003ead4a8a72280e211738c250875512515cd03210a448bc295e107e10239b416dae388881d, 0x3ce33d3ab024921785a000afede45000001e43aa8928ae754892d5a9514e4e309414148290c877337d07295d38862ce5c3d8336883c58c2720748995495a9d4d5c470568fc5a4f8056002b820d35600007b99be86add8d5a, 0x38c000078b421d56a54539a435449452090e0acbe0af388d92b9d5224a33ee71e354c190e61ab0006269a8cf00003ead4a8a7348087521aa24a2439c4bf062c1597c15ed92fa3a64d55cea91250a5689755cac011cc504ad, 0x3aa00007d5a9514e690d512514824382b15e5f087573aa4494e218bbf0d92fa3a64d42d0d5d8c38c72cb5e00b9c7180000fb1956a54539a435449452090e0ac5797c21d5cd79b090c87ec33a889d272c001d53d44e5de01d, 0x6811cd0692b41a0029434541a0000782b15e5f0875512515cea9125ab52a29cd20a4321dd89c673045d355f86c829afa1d5b947aa39dee256105699c60005af005ce3d40000782b15e5f0875512515cd79b095ee190339fb, 0xaa44969cd66ab8108b5a10a448a5b602d0f0e1c6a1016104e5b7b4003ae4afa2e20837b917c8c9006f99c867af8d06554936bca75f1c8f2648e0005609128bc0055a9507f69cc8741ad908b9c47308400000fab57d2e51ea, 0x2f95cea912538f7d106b403aa9a85323800003c158af2f843aa8928ab52a29c9c63fa8e11f52290e9488ba6a6c829afa34438c00007c87680e62fa1c46c8948002295e00b51f00001f56a54551250438158af38c7f4be573, 0x2f40ac5797c21d54494573aa4494febb1470d908b9c4428d01033684b4b99798642d67ed1d3e3b9c9451c000ab52a29ca144995cc1fde15a6e3912c7303a4b56abe318c9680000faa24a2ad4a821c0ac579fd7634e4e317a, 0x15e5f087573aa4495b21173888510336850c0fd2d2c971ce900e9bebe2b54500a350c00007d5a9514e4871c62f40acbe0af6c8850e2117aa24a11c5207635cea91255e6c20b58647c67ed1d251b9ca180000fab52a29c9c6, 0x2515cea9125471481d8a8638f7d05a3a44d4299cd1d5bbd728f512b8e62d00000f50d7d0e3a38ab52a29c9c62f40ac5797c21d5cea8d5224a62c5a1ab3d472d79dfa07eb245a00001f5449455a9508e2903b1a72718bd02b, 0x1fa00007d5a95148a90d396d8d6db79d605c24015d73aa354892914284d848291338e0756a8bf3d4f718840522e7ed8606716800007d5a9514e48702b2f82bce317a1694869136c05600007d5a9514e4e324c2f40acbe551, 0x95148a9082ba72db1adb6f05c758bc0b46883f6fa1050c40b5782e82d68ae1343b37d6396d90e16800025a728e24380000fab52a291521a72db1adb6f3ac0b815d736883f482bfd0c40b6d80525d11d883a2b37f0991ea28, 0x4a2ffc49000ab52a2915218640b84906205ac257416b456ffc4900001e2d04a55a95148a9082ba735cefa0fd7baff416db00a4c0883a6a37e438d59ab000022f01ab00018aad4a884c8ae5510e001568c4a441fa00007d5a, 0x184b540eae2226508b402d6c045ce239c6180fcd580016956a545220575cc491422260756a8bf7fa6246109200003ead4a8a72241ad8aa16825057d22a420aeb99ab73845d35092740e98bc0627b96c05fda28ecd2ec6264, 0x3a44ca12e2a5b0006a551aa44951f3403fa552120c037c104e3000ab52624da6b16800007d5a95148a9082bae62d0578941246adfe8525de190169fb720945ffc152f02480000f1282bead4a8a454869cd732d6624618fd, 0x38c002ad4a8a454869c89270e718b5989a6a741784006de0b6c135b4535f8a1113124002ad4a8a72248bd10170f48a9082bae6ffc5a2513eadbce335b38c002ad4a8a72249c3d22056ffc5a5212025eab9a513eadbc632d5, 0x1ac00007a65bea5b0be522a434e4e30aa6b624034e022283508bbdc38c00007df5a454869c9c6396d01a226a38c00291521a72450a1362226852bf1f6b05000e580001f7d69cb92382765af26a680450a13de2276eebf24e, 0x9514e6b98d422e9a9779f648ad80339ab5e2e48e300001f5cc2955a9512a9d3067be97d64c3aa7c01949347325a6ac0000f12556a545220574e6b996b3134d6c65a238c740d58c21542416ae0203a45c89bdc284188168d6, 0x3a0002bf11326e4e4dfad9ab52a291521ae76892c2496da3cccfcc426e0002903f18072c0055a9514e6b99681e270c1f9c300003c6b0924ca5b0be55a95148a90d39ae7232401cc02c190e32c40cebbc8097ac047180055a, 0x22e7110a212180000078d6124996fa96c2f956a54522a420aeb9d51aa44969c9c654c6aa568cdb049d564d7e37e05889c76904508e182d0bce40e59371805e92636d82aa4d15dbb3a0178000083a0740002f16c40f9089d7, 0x7ee380ead52721e1c836082a8505a0c66c417800539822404e21f648ad80e482d26e00007d730bd632d10d61245b0be55a95148a90d39181044809c45ded80168c000003c495f52d85f2ad4a8a454869c97a498bbc16b60, 0x1ac1785535b12030034c112842fc89ad503a1780000f1ac24aad4a8a454e6b98aa1207d7015b017e14ad10d48ed4b6c61aa02c73083864180000078d6124994b617cab52a291521ae7546a9125a7217ac65a21804dcbd24c, 0x125034315236c21a40000f38f56a5453912017815d73b602fc295a28ecb46c62644510d6398622280b495b0812400007d39120d6e0b862a46414cd39c2843508b9137e55fad83e70d200007d5a9514e6b9d211245f0b65f5, 0x1801a42f02bae7546a9125ab52a29c8cf81c18a919fd20b0d4a111303a4e50e8d61a845d228d600012de58d600003c3485e05756a54539ae671d3b22081b68ac60cf86a4501699d1800000785e05756a545391201a4e396c, 0x3e91862a730d21edf4700e706a245b60f9e1fd7e1ac00007894ab52a29cc17bc6240809c41fa7d9cc8c000017815d5a9514e6b986918035ac65a233b05c809c43ec8c43480001f4e43152320b0d08b9c47386740000f, 0x302ad4a80d34802f02ba735cc481014408c6071143134d61a58cb443000000fab52a034d200bc0ae9cd7312978e0b989a6a3f4e258c7336888a4341800000785e05756a545390d2250600621ac45ce239cbe83f61a869, 0x6fe394b5989a6ae48a15bd2263080ead5180002ad4a8a727108bd732288184900001e17815d5a9514e6b9869a402488b9c47310360b914b4471cdf435b194d43480001f56a54069a40178158c081b05ce389287a5748a092, 0xa40915c81173888521b44038f7d1093a0bc2759b6b6237f6ed2706900003ead4a8a721a4bd0aa0bc0aeb98c0bf103872989a6a4529258c7b96886000001f56a545390d29302f02bae67110a09286d101158b4bb271d28c24, 0xaa3548929c442824a1b0b44a2396125ce37d7c56dac95e60fc4900016976515d5a9514e4bd0aa2d66269aaf3b7b786ddc739045c07280001f4e4bd0aa15e5f291d206d83000000f0bc0aead4a8a721a45517a49830031523, 0x2f42bc493641809302f02bae6674292f3b951ce3f25081f0da1919d00003ead4a8a722a83497c2f42bc49364be97e06002bae7546a91257b87aa922f3612100321d733a00007d5a9501a4605394985e8550af2f817815d73, 0x24b56a545390c4450168782726d2fc364be878d848a02d6109080d7b923000000f0d22bcbe02bae7546a9125ab52a29c8aa2f4300495f86c97d0ce91405a1e0f1b09272280b584241b7246b89200003ead4a8a722a83497c, 0x1241a45797c0bc0aeb9d51aa4496ad4a8a7235ce21b481a508291135e6076e56005ab7b8500a3082b246b80001e2bcbe573ab50d0292f3b9580239dee14096020c3f59207451ad51ae000078920d22bcbe05e0575cea8d52, 0xab52a29c8c070e1a45797c05748e901fd6de50889d7e03b6096ac0019effc5a0c61ae0000786915e5f2ad4a818148e9036c180000078c01241a45797c0bc0aead4a8a735cc6bb643886d206d240a4f757996b180000078c0, 0x86c8ac6b80001f56a54539180d6c348af2f8e1c6bd23a40dbc6b800ab52a29c8c01202482f02bae721e0694217e44d6a81d1ae000078920d25f02f02bab52a29cd73180e1c808d790f036925a2b1833dff8b44a23000000f, 0x81a14ad15b017f6323b2d55a233c0e913284ec7041b44d44ae1fc7305a8a19810eb950c9b402b00003c6bd5a9514e46035b1241a45797c0bc0aeb9d51aa449431523a405c9b09056de508eb1782260756a8bf8687a90a2ed, 0x6d06521904c4c88a152c26b928ac3230a0d200007d5105761ce3df4b94e99a22f786436115bbb86c1184900005a179b45ca3901a40055a9510c9cd4aa08a0d64c05e00003ead4a8a735cc1585e0d25f057892180d6c480d7, 0x1a82480055a9514908a5396d0f750a16bbd6d91750d4124002ad4a83cd54415d87a735cc5509081a1a45f9425aa44c0e86900156a545391202aaa882bb0f5ce06c87c106d2d15b017e9aac62d55a207495ae28e61a4493e6, 0x5a35c0002108075c600000d356a541e6aa20aec3d39229490490217e45e9262147fb0d8b5a2b5ee2480000f28444c0e939ab52a292114aa20aec3d73aa44969c852b45630495f443b2b53acbb4f89fe642588e6b2d79aea, 0x4a2d9179c98b949423989200003ea882bb0f5cea9125ab52a29c9e60d224a43a2d6c97e1188d70a4bccb0842b9580106dc9bdc2806c0415aab245186900003ead4a8a7321db25f4bf154415d87ae7548929ea5e6c24320c0, 0x6d88f8168781a8404bd16b272d02121c97fe076fa0424576ed71113140c2820b5ebdd201140c629b4b4cfc0096855049000076172300a000154415d87ab52a29cd730a424a90d221e28a4168920015cc2955a9514e607c87, 0x5ccbcc3216b08516cb080001f56a54539124850e21170d2d6dc955105761e90d226808a51f5f405a5adf18f18488aef0b0a8e6d049948f0e67c19a0d700003ead4a8a721a5ad9c172554415d87ae7548928921af48691229, 0x825840055a9514e44921438845c34b5b382e4aa882bb0f5cc6bc0f90e6d1031612f81906c3085aa0fc632251ae002a882bb0f5cea912584a1017996b475738be00001f56a545396b75cc8b9c440c8c2a882bb0ed02fa25a, 0xaa20aec3d73aa44948ba147bcfa1158c638f7d24c480264e8188041c00b25a88a31ae002ad4a8a721a5ad9c172554415d87ae62488b9c41ae1498402d2c348691229124002b9852ab52a29ca1481f21cda2515e68c240225, 0x2260756ad7ea5f56a545396b6705c955105761d15dbb18d262401322c25accebdd14671efa2c9740104b080001f54415d87ae75489296b5b6f75a8df433a002c124a6c97da0016100003c8981d5ab4bead4a8a72d6ce0b92, 0x124002a882bb0f56a54539ae61a5ad892229490a152f1ae3c06a3dc0a44ad79c735961a40000f0d356a54092229490a10d72260769cb5b382e4aa882bb0e585ffc0f7bc5ae908f06bce0482b82b7c929750681e0000078d7, 0xb0f5cc8b9c4428c31ce3de0a410115c256461908280001e25057d5105761ead4a8a723508097a7397d1eedeb8014b46b8c21e00001d3e91ae0000786912954415d87ae754892d5a9514e4b5acb7baffe39c7e4a07aa12101, 0x124000078691282bea882bb0f56a54539ae62487815bbe8415ee052b44c86c60642c30c9af3a062011915dbe12400007bdcab52a29cd737bc94640535bc7485b03626b65840000fab52a29c8691e056efa0921282bea882b, 0x1877d0829c43161320c9613ce931354737744b4b080001ee66fa55a9514e60cb7f614930e25c54ce4b4f3c732c20019841707e4140000f0d225057d5105761ead4a8a735cc49522a49039ccdebbe9632d10214991020cc32, 0xab419e4c4800ca30a39ad125a6ac0000f5c556a541141282be9cd7381ce664396b1877d19090507e710c5a6735679d354737744b4ce80001f544490782720757102dab52a08a0691282bc15d87a735ce9119481ce664396b, 0x15cead10e84cff515a5166526165a508e62480000faa20aec3d73aa4496ad4a8a721a457894124450168782720757116133b484e1bff456bc5ad8f10a40fc9b86900003c4a55a9514e4b5b236126ad90b3020270c00573, 0x2a84ae5a4734502480000faa20aec386905c758bc55a9514e5c389212871eb996b642bc02952176303eca5862848ad0a5e10434bc89c7307e07496a255aabb46310e00003ead4a81245ad9932145703e90af015e6add0092, 0x108075b64985aa240338bf618f708b81d00003dee9c7be909ae4ba04561092510e00003ead4a8a721a5c39783ac0baa882bb0f5cea912512471c4a10e7faf74295a22281e2c358c2734840eb6c226d6c485b017ed11842d1, 0x2d756a5453970f5cc0ebe63882bc4a361a4303d15aed6b6bcc290212f80740000fab52a1883a04562be07b61a422bc0000faa20aec386905c758bc0920c80b48716bab52a29cb87ae671d253a67408aca10af81f6f889d21, 0x8e93323d101b241385e0c95a2cf49c80003024080b602260029cc7815e00002007564420481013a4778ab8948e980179d9217b1f4f3c7aac96605e0c95a2cf4038005040744a00001f54415d870d20b8eb1781241901690e, 0x1b2001944b0b1e5d068cc06f66ccb0800b70f7adf0866bcc40ab8008e801df68183cf33e3e9013162f590bdc13c5720c8c3b56ca13512b3a85d1882d1200b64230c208a3b2711540000109c9e799f1f4808bdb244e400004, 0x5646ccc110005070c5b4db4e69e2600b60011656d2d61765d2c132116c9dc2f96f980c3c9d8b60007861f1c30011d657da94f136cd98000fc3b0c147595f6a53c4db33a000021789071dc2328a620d79ef1334a236670d35, 0x7da0609c9549991e88098b6436604f0637b8571ccc191865e1261571202da3ec824a67180000418780190d987b96883189e564fb4b08d933ab645b2a61851d657da95aa9e09e4f609a8fc5b0000085d2c1600643661ee5a2, 0xa72042674d295279c8f8a2b0f0f5ee8c396081d3c1cd95f11ef591b792718000182a8f9880ccf99879caa000030ac8aa282129591c04a82a8000022b28e980057901226778e35648f479caa47db242f4aa0008e980159007, 0x398000025399504949aca95034dac3d29529338f3ab2b216af005ca2b11fedd1c81f53866f5be4d6730004de9c2b04e40009512a540d29ab630effdc8b926095287ebde71c000042a84896d125a6c4d54a0077da061f3101, 0x74ce81260b62971dccec7fb7572090855a58c4257a782793698e07a0f40016707a0f4000022b27dae80ef3a67b9592062d542e4acae0b61856e8908b6000010912da8b2b6492d3626aa529ccce9a52a6c39c7398524a5c0c, 0xb9036490ce13acd79ef2534d76ae6f5ca1b2002545643bc1569632195f6a44f2787330667b13c47e1346c8003bcac9f6e0033a5bad5b211b227a0c8b60000114a12526ab6a2cad9a6d2a6c39c7950a06b21de565641f6a6a, 0x4d57cdef4de4a6152d58d90000109293550a946dc0b6000010ef2b25b51656cac924b4d89aa94b20fb6544a9ac961d409c77b81e85b5bab90366062d542e30a0c9219c25e1af5f37bd37929854b561e80000495361d595ba, 0x20262c899de0f5485ccc192505e1263dc2b830c5b0d90ab4d4614af5aa4f022278917208762ad96f38cce80700120a3b28a33a0018e04d08810d1fcf70880006c9219c3031af26a2dcf79298d90000b1e696e00048670b5e, 0xab75154156ba8c2bdee9e70eb6414a1225b33496d0911441e960607596562f78070012a2b228295223eb5d5b5d4b2cac5ef4c92c2c78d169e2208307a0000100c0077da552c829424a4889ad365b4b262cad9122719591cc, 0xf6e5259540aac87038ae122b64e30000094e65455b0260480d53d020056a2545a8d57ab22822a9580aa0000094e457ca852956ef79540002411007a0000100c0074ae92db0be62034e40d01002404e9eca811e056a2564, 0x260480d53d020056a2545a8d578f3ca900f6e4c008f49695ce35eba6a992b04b0b1e9e25d98f38e34462896166b9a0b10940a81ce300069e220831c70000103d539951591410af52934ac801302406a9e81002b512a2d46, 0x616a34248a73b21240040a3b27640004b78e764002cf092124002c87707540006b01f7f4e8000145164821c70f2344774836de660820009b158ce60000081ea9cca8ac8a0857a949a44896d0188b2b644897d14447ec855b, 0x5284896d4595b2244be9c6b901256dd2cc0e12400004a732a2b228211f5aee40af5293496d0a25932a540d90ab604c0901aa7a0400ad44a8b51aaf5b90c5580aa5623989de5da7f4fd2f139904338530a79d01c87556aae6, 0x244b24e30000095914104900e18847958a595ace35900a42bcb51c6000012b228200f6e590e07202a50579c60001894102d12453c0000400e0612587aa72068080120274f65408f02a602a21b8ac95aea2a82a8c2bcf3d90, 0x3320f952dc90a20023a2db7dae658483ea4379c6207e761726c39d50000100386203071a54539202749b22b212859579d90b251e85e9e78fa7180000409201c31018ac96e5411c6a72450809d26c9485590c9462c263a041, 0x911772c3aa591678c003215deb6ee40bdad722eb25dc910a94ec80000801c8a1010c40623a2db0a36e464b217c0148288000091d1532db00e450c590138c124310188f479e3e9d5564f82d105195f1d590a78b0f2c21315c, 0x6da48a2cada38c0000200722862c8094f0921880c1c60a36414a1252454d96d2c98b2b64ecdb93c6144001e309c0f4ae1e3000fb4f1aa60fc3ad6ad2d0508181f003b9361cf18007330655924c3f6818001e18927ec005c8, 0xb72718e92f3b2164a3d0bd3cf1f4e300000801edc851a6a450a78490c4fb4610c35a2b5696900050718982948f479e3ed87914ec096b9938c0000210000f6e48a18b20253c248620312be3aa0607d4841e8034f12c0f3c7a, 0x4f079c3acb05b230ee45c90fc14400158a5981ce300000801ca79010a32a0ac4a9b734c190d920a20000210100e53c2486203045028855a6a71990a56613649593641846ad68d6b25aabe455300a2000020510aa4040394f, 0x87039e72050ea0003a8c3bd76ac3a80029e18ae415cb923b084a175cc1d40000400e53c28890a722be54158b20a5048db999cb65908750a20000200729e12431051a722be5408f2b14b254d905296e69828138d2be67321, 0x38e2a4820ee8ff6e9b78fa2427585480000801ca78af529348912da14447e671e7a7223e54ca8ac8146add5eac1588e62779769fe5e4595b224564a81a61640aa012020124310180eabe8842ea1a37aca61d0714c010b91b, 0x8b2b6448a9499c79e695900a25529c84923e2883a8efbd699054bed2dc425733b942e1d4000040a255024d391df7ac0394f15ea52691225b428a54ca899c79c47d64ab757ab05623989de5da7f9789ce2cad9122a06c8010, 0x102880729e1240c5390242bcaa4a811f2a6c8294245592adcce5b4b24f3d5e8b3582b12d93982453bcbb4ff2f139875642bbc778d131e9242b88008735d4c04b9d973d0787500012d394720960000200729e2bc912da, 0x74ce653514c44ebacd38302bd73ca6000058578af000af7158af000010578a60004c92c0840d1210000022648ed2c25408fc0363d3c4d89769253fa7e31e15c40043a1f35d4c04b9d973d079080001888a5212cee65f68a9, 0xc017280600c000010808900301508400b6c8ac8b28a9ab7806f79080000102a16b8b27c8c59011201880c5eb4c82a65408f953804841e77472b00e4db418fb53bcbb4fe9fa878e329829c68399070424840000c4b456a8e4, 0x2cb802b2474b915ac92d360bc00002062564d91f015cb4417ab58bca6cb56aa1ed8e8178000040c52002f2517c6178000040c43bc8a3b1019039ccab27c168a3ad6b90017928be3298002ad4a8228d782f05e000fb421364, 0x29e12431018642bbc2f2da24c48872474c001e5b23ed1360bc77be0a43688ae0bd8fa79e3d564ad62f23aad53da1780039911485c4d89b0000103a890202bbd9085100e53c248620307c8840ef229485d894c0bce65f6b64, 0x7335ac47d21bce3101f95e3cf1ea5620c7df11d13a263033dc2f0000985b8ea15e0004509408f2100000200729e1d48085eb24148480490c4061593647c03d017deb4ac6aeb588f8eaccc3917709826c000040ea40448007, 0x29e2783a89b07ab2462122bce1d4000041368beaf09b001592ae09b0000100385eb732a29c90112053e3d36d2451656d0750000100394f0921880c075120404c585eb2014ac9474136421848c974cd91f00f44d4fb4b5854, 0xe00002480bdc26edd15e8f52409128d3cb284d59512a1030d5800590eb0d5800ab95c917d6650ace63d15e0000100385eb732a29c901120144a7862030749b21655e76409cc7a1364200000400e17adcca8a7240448051, 0x498150b83dc5f22d9ef0d9a6b81e578c2278b54222783b9209298490000100c0070c4124a78510bc2eadcca8a72404c5875210fb5ccc19564930d584eb24570178c3bd611cf3c7a8e6a509112d366b6a063ba916b78a5cb7, 0x2454d964d6b0a34841eaef0bc000f3d39202241c3007028046310187330388a055a6af73038c31856ad6892b0a2000024a8a7262c8089070ca0803a65028046310188f51cec82942451f16d2c9ad7165b6d2173306607114, 0x2e16ac6c92b24c4200000409279e545393164044838650401c0a0118c40602f4748fab6c3ab99832450fb24c2144e45ec340a36882f000a724044838650401c0c5213ed79c730c407a1d4000040932a29c9011216414a125, 0xe05008c620311d23e908a421d4fb5e7c001e5d30c44d40f5a02ef0a41b41fc388ef2c461a7996012400004504124f3c7d0bd2a29c98b202241c30074ca05008c62030e660c9143ec9308513917a59a1a1655f2f7928999, 0x1869930390800061a90aef0bc0000228200e9940a0118c40625453970c2408098b0bc126c81252454d964d6b0eae660cc0e228930853dc2ca2d97c8d97bc5c0cc8490014841eaef0ea000020493cf2a29c98b202241c3282, 0x9c76515309a421782a5e70a4310e483f272000fb1d23b2002ccb3d5a2748000048fb2a6c95e6b44179ccc0e2284e42a10838f2089c800bcc94edc3deb1c71c00004b4564a549143ed48607054210cca410634a655c9c800, 0x81d2cc8a26421520b0025338ec41ef35e272000022828fa79c0c0070922bc481013172a5c31399591d00a0118c4138eca22454c2464d210bcb6c3c913bce149060c47c20fe23a27303370c0800008a0a54a6502804631139, 0xb1f2c0144c03869e0e4800210050089b3c0f2be3a8c24f04f16a9d93c6000221003b2000c085154d2cce48009bd384e426bb7c604000045042bcc59011211d0248074ca05008c620312a63eb863ce4e4c0d92bcc17ad1399, 0x40ca0a985923160463110922685cb341921478cc11e30000523122a61261903000009689411010934c2c9281a5262c4855b00e9940a0118c40602f41973303926114215800841574a2724f1aa6305582708d9201579298cd, 0xa61798e488fb4564940d5b02804507cb03b279c9e4af9773015329827736e5cad1100841249d9000a08680f2bce8400008f029189d1a7841b2bd5320f000010c59e7abd6aeb026a302c4022a0d0000100c00709224080d29, 0x40d1d2985e639223ed159250262d32814023188801d9832320c326a5deccad5aea14e79d68d2d746390ab9c74a3385534afb5382c9e4f64f4136fb9eb14a5fcd08e36f429400004200060038495042bc481012734a503474, 0x3c6001702403b2002418148c4e984512338e0000228215f1d09c9010934c2f31c9b4564940d29316240038118c4060f18a52117fe075c9c0e61952aa63422940033284d6682ccde3420000201800e125410af1204049cd29, 0x49881cf3ba314936cecaab4ee818301c70000b2c2206000011410074ca1249cd3015e406f35293171d052adb5031883cdc90a956ed15ef4c860528db8907800e488f0280440c0e47bcd79d024c40e79dd1cac1484ecec84d, 0x1204049cd29a6164852e0038e726dc9095de8a90b8a500001c0c1131f885ce4800008a0803a650924e6980af20379a9498b8e82956da818c41e6e4854ab768af7a64302946dc483c0072447814022060e39e324cb6891ba0, 0x4eb2ed3e27f2f6726873661a634c0036b4327240016bac963303c7a18426ce38005aa296b24a8a7262c8089070c01c0a462454e9a90a6a226d003c4748f579c4d8eb272002a88780f0001b58780f00000200750412457c74, 0x26e44c000041a640052d649514e48089070c01c08c742728aa9091305abbc731cb2d65080006b2844e40000414b59254539202241c30070231880c1d45ab6089c9143ed66690bdc81c42ad105238e6a8c10cf1371d256c7c, 0xa72e184810131634c801422271e8f389b8fab6c9bb993ec2f63dde60a3688288000091f69cd213ece9984a6a760d02c39d5b2430ed59370000106990014b59254539202241c30070231889ca2aa4244c16aef1cc1481f96b, 0x9511ea92386a446d8f389b8fab6d530ff6c8bcd5947b07ee985ea524d444c000047dae660cab249881c7a0c3b445723ad871fe00141551ac83fe54386a446d9d88691a6002920ff11e2940000403001e31011028296b24a8, 0x732aca1ec743cf1eaaddb90e4ccabbd6b08c116968cd8d1038612dab457be712de0e4000023862001e88089003014a3d83f09d5ac64b647c03d1f6a077327b41787226e000394750e4000024742001e8c59011201440c564, 0x316404480510311d0898ea11c2d5c31b60e58016db647dae660c9ed05e930ae43d09c530390008e844c288ea11c2d4db13770c4003d18b2022400c23b7dae64f68728fa3fc39000008fb42888e03062c3d0ea70d065260b5, 0x8f479c4dc7d54c44ec38bd8eb6889bbed184e65f02b2226001b22b274cd01351370011d2b247a136a996da2a1fed9179ab2844e992640f4564ce74913000570610ff0001443928227359254386a446d9d88690e40008007a, 0xf462c80890030fb5ccc195649321e9422e31e84adb92b80bef5b3312a0000204e178254e3da20a42304a800564f807a5eb24871c000183ce4ac260f42e2002051712840000222a0a234e3a0725aa0a43d18b2022400c564, 0x26b64159165732bcdf687200014403072a721440005100d48852b860e41c8000511a71d0391d4b04b543d18b2022400c22a2275dc4ab6426eac8c10bc74d2053513328503d260720001c8ea5820a244ebba2a1a6b5414c0c, 0x316e1828922592b689293552806168ad5a5a0a0fd9edb75222458b4930ea8a9a682be24000004030144912da8b2b6448b647db592c816b18611c611e75a31cc96847000010db52214b4e43d10170c144912da8b2b6448925, 0xb5263a6d90f12082c48000074fd8480000581c839000af7108390000094e5c352214aec4db07a316404289225b51656c89124b4d89a818ac81c9b23ed733064d5a4c08e572c38901d76e85a3aa7c6d7823800008fb6b2539, 0x8b2b6448ac924b4d89ad9003029691047ad6241593a6732fb51d967c0172820c260136ea6f13208e0000205124b4d823d77b0475296d6bafa6da910a5a721e880b86244b6a2cad9122a500c3647da5707fb991877ac394af, 0x214f705b0900ab7286cdef4c82400000424b4dab58074ca2da310113170652640e028e64912da8b2b6448ac952964024a820304206cd35b4f2bc6113c5a2b54221414f055cee4824a624000004a721e8c590170c144912da]
private def sub_c_0_7 : List Nat := [0x1a61d26f0b60b2f71928ba12a002b89e21a60000200702318a070540aa051cc9225929940c4193036e9428b608b241ee1e50e82e99a09500001092d36ad64894a59009356c03a6502804631018a72e18c5b998330388a24c, 0x4d4ba871b665eadf01b937000b240a462242c4022913000010912da529642674d23cf6aca494b8183640000424b4dab580702318824a821212a694c0e028e6540a94ab69940c0550a97bd320953163e809cce8ff242dc314, 0xad6b254a59009356d41007028046310909534a540b9981c254840d93170649b9b3c0f2bc6113c4f0b54220440000100a5905284896d4595b2244840d9316a0a54925a6d5ad64c620314d506ba39b69de5da7f4fc5ee87913, 0x84969b56b244b694a04950401d328140231880c0442034e6674d295279c8f8a2a52a05dcc0e1201542a1544c85b884c3d8698005b47f3023e8220000084896d4595b22454a590210364480000084896d4595b224492d36, 0xb20a08038140231880c53902133a694a93cf4a540d8f9613613c22726ebbd0b8d1070434e539f070000020070280440c11f1445b9e4a17236b9a23909c00e42dd18126e00002044244b6a2cad9122b26c85390ea4044a800, 0x96043400004244b242203d5b51656c89124b4dab5a94b20126ada8200e9942a854bde9901c1013161d577ca93bca04c0dba50b242dc1e50e81659a03800001024d5b0aaa502a5ef4c84896484407ab6a2cad91224969b56b, 0x7ab6a2cad91224969b56b52964024a8200e0523101820262c3aaef9527790b8a750309968d2db921e43bdba21b7fc185819bc484990300012bdbf0854f12f13f8d503e73c180300015b86a8d5000012dd1813552bdbf278, 0x2969bed5cfc5140c000004244b242203d24b4dab5a94092a0803a658c40e01853903404009013a7b33a694a962805694a81a89726a28790ef51e3fd491f4a1e134945181d992d9aa975341254faa00900000407048964844, 0x13434edc4149bc2043b0000084896d4595b2246c800702804631101316bbd0b8ec4baba95326a74044c1c0000084896d4595b22454a59000e9940a462b9320e3b890210a1c8098b9216e177b3251a79547d9a42e1667d11c, 0x51e6b2a24fab05515fd9aaa8f3ee57d4955552e6b890000010121225921101eada8b2b6448a94b20a081c07654c1fb0387600001024d5b52933aaf00702809048010244b242203d24b4dab5a824ca0463156239889cd08fa, 0x5034a4121225921101eada8b2b6448925a6d5ad4a59050401e3147fb743e999086b7d20e4a59a9bc24080aef42e29e9690d3557ff03890000011415ba9bd1fc12125a6d5ad4a04900e0500d01002404e9ecce9a43640aa8c, 0x5b51656c89124b4dab5d90092a08038148c406294a816120c08a87654a3648098b070bbd9947fb7429c432d1b7d67c7259a9f4f7146a55b6e090000045044969b56b0884896483d04812694a810602543b0900ec00002049, 0x70c4896d4595b224492935b208a9d3030a42bbc1f0449392464c58dbf212400038ae76e942c90b1a7a252c7751e11000573ac92024695eb7524146aa194a0e0002c874e0c00028212a092548240000104a824244b242203d, 0x6f60600005100f2a00356404801c000040a24896d4595b224492d3626a0629cb8620262c3d04700e090088144cb590249143ec4a1ee52181c2d8b5c80922be546a557d96dcd30070000102884704959003814a721e8c5901, 0x81c1569ab30c1242257da9bf40a49e2789ecb698e04d9611642e97f16668dbd81800001003ca8ac8a0847d6b00d64b00ca95034a4e3158a58fb47f95c661824844afb52b56fd1776504f13c4f65b468d8e04d8b2174bf8b3, 0xa52cc08402408e9259b8510462596cb1c9e8b589d8bb0ec00003a4966e1242880012e1c42480000956eb205d0bf3026c55eac011c004a8ac8a0a5488f4ee9e26d82400001003ca8ac8a0847d6b00d64b00ca95034a40c011, 0xd648ba2d68b36085dada1c81e8482739b13d02b8809aea620596f20c5fdcf8900012a2b2282952a069488fad72c26d9a310133a6d10ac0024000007bf4924fd0230e276a6d87a00001003ca8ac8a0847d6b00d64b00ca9, 0x1e43cd68cf82762cc2684d00136a7729812a000bd8240232a2b228295210d39cdb10034a6d2981220026c4f40ae20021cd753102c8316d73e10c0000411f2a2b256b5052a69481181d56c0c6010ec152f7a640492ecc797b, 0x50423eb5806b2580654d29ab60453296981c1d82a5ef4c80925da7f4fc5ecc7d0f120b6462091492124fd02909a9cc688c59e8bbc598ba73ed888311b448f902480011f2a2b22829520925da7f5034a6b5cb09b668e60095, 0x2fe12c0000400f2a2b22829534a447d6b82e2460cc6c3fe26928c2d12e001702331220000380495156f00ba3abd5801256450423eb5806b252a540d294921e868ac96d8bbdf68ba82ee420c9814642400000400e06254564, 0x481265456450423eb5806b2580448047096c847784b000012545645052a539818ab7805d1d5eac1360248901006cc124bb9aea625c80611f5aec90475de3442bcf44fe9fa87a810ec63c3cc77906a1ce40977da815bb84b, 0xd64a54d29030124258511de5717981800001300ca8ab61d82a264bde144000040920625456450423eb5806b2580654a81a526cc124bb4fe12e584db12a68c402490f4b6a2cad90a23c877ad50a81340e3ed09600002018, 0xac8a0847d6b00d6499bb0c092c9ece96d020240001704c97bc3b00000f2a2b2282952a069488fad7092075c902210824b0c096002d81ef093474958bf5a2124004a8ab7592aea017474b2615a9092000024a8ac8a0847d6b, 0x158002b70ac158002bc1401aa0000200795156f00d6450423eb5806b24060258760492a694b306182e82389002305d210c599d030958d27b834c00537230348004a8ac8a0a54a811542b63c8c5000b80568ad00001003ca8, 0xab61d8d982497663e948112f705d210c502133a6940c0527516a9091596085f8abb1ef726c0d21b215e0316d20ceb85600000801e545645052a694c1704823eb5806b25805409fa43026a0341930224440dbe1b2000c50ac, 0x4d70a44b80000936047ca8ac8a0a54a7f4fd43d4085710135d4c0799d920c1ba8450e722480054421ec4ba8d0e836485a051e40dc0003a8b03c80057042a364002cf0f61ec0000400f2a2b228211f5ac0359203012e54e01, 0x81b79a128aa18a5e44981002733a062d521363c700ab7b93616cac91a4c6c1b9fa134768c089750aa62484ec51aa3c43d0a06e000dfacaa4cb1e8f2dd2eb56ef6dee5051d23fa94aa8a16f7d539bc992b5c8b9c2a0698ac1, 0x3012c698370a80dc0000400e34c47ca8ac8a0a54e01ab75ac0359203012c3b0249769fd3f50f1ab4a456037b602fc24ad518b05c37a0506e00003804951591414a9c0356c3b1b30492ecc788f1aa9f93fd6b00d64940d29, 0xac8a0a54d5b11f2bed4a782793da584bc5d8c38619704f45fc59def6ce0cc1a4ed9af3b14b83700001003ca8ac8a0847d6b00d64b00ca9a52060258370ab4d5866090523160bc0d0221240c0000092a2b228211f5ac03592, 0xa52718ac52c22d2bed48ba2789e1f30ac81b79a128aa18a5e44981299d0325e1801a49fd3d3186761740bced166000038048c495c47ca8ac95ac03282b252a69495822c2e9eed2c497804e35b017e1256a83718a2b0004a8, 0x50423eb5806b2580654a81a5356e06bfdbcd094550c50ec5e44981002455084824b1e4ba58180596d865d8d19b063c699fa85a15c2b8004971892b9ca2dad9c6980000801c0c24b8c495e5456450423eb5806b2580654a81, 0x11f5ac03592c032a6ad857b602fe8e8495a2b56af0e418b582b13dd3981d93bdab9763a93fa7ea1e15c004a8ac83a847d6b596a0a54bdd0aa0deb12c04c8730b727740b2ed3f8d50de3a80000400e2cc0c24b8c495e54564, 0x5052a4478f39789fc7d0000092a2b228295356c47cbb4ee9e0124bc4509e8e64c7ac557879800008019b6601951591414a9ab623dd1a734f0346af4f46ef5808334f1e434879000a50d58790000082cc0c4624af2a2b2282, 0xc032a540d29031189258b30ae5f5b62f31e43e8d1cce22e404831b304936e5d8951009243d0d05b4b462c8e4038b2c0c0004971892b88f951592b5d5b00c8a03b2b97ba39083000951591414a911e9fd3d4c720200254564, 0xac8a0a54a81a5223eb59a399c68859cb31e47187f95c5a24b4858009672a2b2282952a069488fad756dbc07654b7247900095156d259c6bdede1140b300005047ca8ac95ac032c03a04242b8000092a2b228211f5ac03592, 0xd64885cbc2035788d958960460e32b2a52cc3048ba052f746283781a12491000bdf5808d800951591414a9a5223eb595c186460004a8ac8a0a5488f21b2ee86a784f52f08a800951591414a911e9fd3f50f21a0000a4a8, 0x952a069488fad756c03601b24061590140af2bed493c2169e08acb09789fd3d101abc4608d9c62b048856116301036f342517431449be6818cec6901761d3b42e817000010038180292a2ade010ae23eb22829532bd3c56b, 0xad605c85ad518b0368ed5e502ff88aad11c8124032c0a59582b11cc4ef2ed3f8d50de8160b96e4ae991ee92200001003ca8ac8a0a54d2911f5ac560bf9a50348f90b0002a85fc0d158000bd11f9a40600000400f2a2b2282, 0x2160000380402f2a2b2282952a069488fad642d68ad5200316068491c8ff89147b06e0dc0000400e23e545645052a657a78ab72f080d5e2365601b98306e00047ca8ac95ac030377ba0dc0000400f2a2add645052a69488f, 0xe012545645052a69488fad703696281ab601a0b8ef0841d82a48304936ce44bb4a2256dc2a9236002545645052a540d2911f5ac859a399c2cc8e8f238c4600000411f2a2b22829532bd3c55b9612f08c10138d57af7d60, 0x1a60001706626e0006a12b15f3489314b5b44b8000044a09466f1220000100381706e23e54564ad6a088047b230742964a9a53339d19011a8475c3aea236418124db97635486895300201cf2490f481426ada5b316426800, 0xde0000200702e0dc47ca8ac95ad411008f6462964a95034a6adc0d09a68eaf115ac1588e62779769fc6acbc4e73d09112e0de8160ba4b1a613400007951591414a9a5223eb58064ae6009bc0f2f070521a3f6df080688d3, 0x7fef78e60768649dcc0cbbb742d93fa9899034c0000400f2a2b22829534a447d6b03103429118a58a06ad80602004a674d2347578958aeac15896c92239828d3bada9769fe5e2730df05d863ed1de1088200d0de001258d3, 0x6f18808c1706e00003804951591414a9a5223eb58170310342900606e136062d52124616052c0de3508eb875d4b2c69ba32032b08d93b4ae419a7b619b63401b8000094b2545645052a540d2911f5aead80634757891562, 0x2a337acd33464a1bc6806f0014acb98d00003303786f0002358f86f00001e545645052a6948066609583404d0015e2bb10306e00002007951591414a9a5223eb581706f6894a40d8f05e80b80000e05e545645052a694818, 0x8c2890680005c69786800000e012545645052a694da211f5ae1201700c4c2968cd59229d1703db045d16ce015291e1c39ae5030948fada3a85de3a037738ac82bb76906134ac02f0a8dbc9b9c11f03de11c90b70a2099874, 0x14e0f6c11745b38054a47870e6b8ea474952a0694da284b09037bed064dbd783922b18003c8549063dedc0c69bc6045ba841a12b0378000092a2b22825291e10a60100c23eb5930b0467ad14a94189ce5e27f4f43412cd0d, 0x100bca8ac8a0a54a81a5223eb5806c024c14a52db043363c4743a85d1649ae70eb641e8a70de95d259376debc0ac0799063e07bc90b707c43a0c6669384422289bc1bc0000400f2a2b201750401847d6b2614b466ac9, 0xa5223eb58060b29454a903921279439b88f17999a0d42f56b4299591602c0001f10e8cd08180095156c37def0af591414a950320e3ba4b4ae23eb58066ded84848e41b8499688bb6d8b696b0a25b2ae47ba84b71378630d0, 0xac95ac033fd7ba391688bf14edb06800002f2a2b20065052a52ba4bab61bef785732c0f540c838ee4de9488fad634053ad11c8f753200d0486065d90d31ea60585b850f2e554aab9b82c00000400f2a2b2282952a0641c77, 0x951591414a950320e3b81700c424722d123629c6e36c25c00294358236000020179515901ea8211f5ac035926432a540c838ee92d2b937a5300d43903bcd278dc42866814dee8e45a22fc53b6c20c0000224b4ae05c47ca8, 0x3024182ca5120779a482851600000208f95159037d5bbde0180ba8295295d2585732ca063bc83160660682640492ed3f27f07b5aec93213ac4de94dba20d240f8aa02070a04212e06429e96c579f69be84a8d4ab79883000, 0x9bc1648300000e92d2b86f02f2a2b2282952a06948068ef20c58158a5827e59a1713c1b54211638c660570dc4c42c000004951591414a950320e3ba4b4ae4dc37817a5223eb5d5b00d7bc2b99607a2c0cc5926423413200d, 0x952a069488fad756c034afbdf2cd3c1583463684f86d5082b90b9c64c4370970000082c125a5726f2a2b2282952a069488fad601a961060f36eae41814c84180024b4ae05c47ca8ac95ad4100613f29c4f0e4646838425b8, 0x9294a447d6b49695c9bdbe1601bc0bd5b00d2bef7cb34f0560d18da13f29d4609e1c8c8d073e806a166c6cfa25c0000224b4ae1bc0b88f951592b5a82ab6018835ef25c562c932113e2788300016092d2b86f02f2a2b2282, 0xb75720c0a6425c000020b049695c9bca8ac8a0a54a81a5223eb580625d4b083079b75720c0a6420c0009752c951591414a9a5223eb5a4b4ae4dd40906b7c05c0309f94e278723237d00d42ccde20c002545645052a540906, 0x95f2cd0b89e4f068c6d06d38c459c38ae15eb64708b0000010830b049695c9b86f02f2a2b2282952a069488fad756c035ef25c1e44fca742e278721007ba29d3252d30265ec9321280000024a8ac8a0a54a81a5223eb5806, 0x20c000020071608a125a570de05e545645052a540d2911f5ac03158a5827e53cafc1685d3c27a3d84fc804b0bee68dff22c99c2cc4291707ee784280000e92d2b86f02f2a2b2282952a069488fad6018581062805629609f, 0x4ae92c5822810a6ceb00240af57a673a39803ea6d9060a81dd65c7790665884a0c5148b868227030660cf9fc29a850428000092a2b22829522c11406f10a6ceadd60abc405d18249762566d88098015d2581700d29d8e13b, 0x8ef4254950a02e15c0319644e68e564ce100355ff0d05724ed8f106090120002d05c01202400005841883000198f6c830001a845db20d0000012545645056e8974de9c2800580000081bc0bca8ac8a0a54a8111f5aead806, 0x952a0484a1720c418004a8ab6560378851de152f7817ac8a0a54a8126e4b83c84821285c830480000edc290600001e5455b2b01bc428ef0a97bc3b08fac8a0a548249769fc4acdbad74a540937302aa6482b14fd2c097079, 0x1de152ad86f0ed7bc586000900180b8570f26581e8321a2418124bb53023d3fd295035add19a399120ce4285920a353f47751f42939cd80db578868d52802b4750d422ef98a00001a09258d88010f3b0a000002f2a2b2282, 0x9d8cd2a85fe02a000024a8ac805ead9580de21477854bde15c032829521d8586000f26581e83214eb4483024976a6047a7fa52a06b584874668e644770db578868ad1c23a96c8491a4409ee0ad000012545645052a4ac085, 0xac8a0a5486f2b156c428ef0ec0925da7f4fc152f78b05314a540d6bc00121d19a39901e6419c850b24146d098eea3e4f8744e73627a2840da05c2b80632c0f49b90d064344a001aa7a056a2545a8f526a6d4f15a9244007b, 0x7aa1ec0004a7ae1200058f5271de58a74034002545645052a54095810a3bc2a55b0de1daf78b00f320e3be000ae0900b80632c121d1a730daa127a10602a390932d15b429c0d0dc208db00a800236759b781a00001047ca8, 0x1cf42856887a0d7f93791c1000018f2ee2762b6060ad0001acad0ad0012a2b2282952a06419c88ef56c37def0ae0900b806212392dc9005a229cbf0487472b26da0c44e69c24000ac8069424f49b012113b150f61200004a, 0x5dc2b418a171d40540003b7123a80006b2902b4004a8ac8a0a54a81a5223eb5dfe4de4704a8000de0925d90d1c72a2b2282952a043cc833911dc478d54fc9feaddefa535add1cac96136c4a8805532403a2a05634248ca92, 0x13c40014ad5c122fc2bb8261845c4000000821437817951591414a95034a447d6bab6560778540ed7bc124bb4fe9f86a90d1601e54c6008ef20ce40157da38c240803461b6642859201d147a8d93f42a848e712b41843b1b, 0x2384fd8f03c0ba2c0458390fb3f0754beb7439c3718213e1f4002ce0fa1f400320bbe5189b1ee79d42c580b000044970185160000e9dd76d2d8c4380000801c0a8850de05e545645052a540d2911f5ae694250a4cc05d03d, 0x9077242683d0c2400f940c5aa4fd8f05d9592f8b812d566090580c2130d5c3e800412ed05800000801c37ca8ac8a0a54d2950223eb5a7a9769e25e1a399c4f00a88502e01a4fc9409aa285d03d13c184800878180a4ea179, 0x12a2b228295223d4928f9791d2642785312ec4c0000092a2b22829529e837a81a5223eb587d4fd7de84a8d8e8a62644b9346ac5d1cef0fa002545645052a53d01510a1bc0ba81a5223eb5cbb2789e25e1a30faa3e3a2a1, 0x4f40544286f02ea069488fad601afbd0f13127e4a0b009aa34458ba07a27830c7420021e062d53044709f8ca6c23a8718315dc0c400004951591414a950223eb580692942826aba07b3e964dba19aa827ddd958515edc0b0, 0x738609f6b610720003e83106200018ac512a0c4004a8ac8a0a54a7a02a214378175034a447d6b00c0c53f4bb4f12f14949f9281345d03d13c1848008705247065a711d40e445b071320c40056f67e22c00004951591414a9, 0x848e8d324bc048a4a5dd0853015c000571000544286f02e23e54564ad60185d03d13c4006240c5aab641c87d99c2b8958d27b80e40000700823e54564ad6a08030d422f675b00bf0fa000020079515914100661964020474, 0x7a1848040c052808bc93fc121ba0fb1eb251d01e0d43d6f390283100001c024a8ac8a0a54a81a52cc026d909291d149297a101340000400e20018ca8ac8a0a54a7a02a21437a81a5223eb5d2c072cc026d900a41b64a474, 0x1000544286f02f2a2b22829534a447e0b09acc30483dbf4b242680000801e545645052a69488fad614836c249665c02680000e0104001510a1bc0bca8ac8a0a54a81a5223eb58064f40c42bcafbee4f13c4bc3473387904d, 0xac8a0a54d2911f5ac033306182e81e89e200312062d55b21f66712b1a4f72690ae0720000208f951592b5a8200d642c947835c0c4000070081be545645052a69488502a2001884d072cc2c806d8e931e62a9802a00003831, 0xad668c0a8120af348578310280463101815c50d6c8a2188b68930cd1464acd52d584958070a6404963e5d87a31e10c4000001e6802b800072056314a8ac8a0a54a81a5223eb58540ef7242680000e054188148c41bc0bca8, 0x99c68c0a8120af348578100720c532814023188034240a89929a82496163e5dcd831e10c428933f4268b698180ca1440db80200000a8310df2a2b228295201977a491a22140000400f2a2ad86f99d57ab22829534a54088f, 0x860000208095156c37cceabd34ab228215e05532ca95034a447d6b00c0405b0125a34b4721aaac048a743de5090cadf0100000100bca8ac80f40a83100c29c5faef0240000380402f2a2b203d100a0a54d2950223eb586f, 0xab601857cceabc200081005923116a90942e335c81aaac010e122640a2a16dc43c18c040004a8ac8a0a54a81a5223eb5ce89c2605000510000125455babd5800aa6502918ab2282952a069488fad60185b0bf24460428c26, 0x4c80925da7e4fe0e42a0060206baf328184a99408dba50a1e700490b701203a2a051ea342c8c6bb2f728493860832c24000951591414a95034a447d6b9bc60670a000860000380402a9963106f02f2a2b22829534a447d6b, 0x97650d4c12b9722915585100001c020150206b81ca658c405e545645052a540d2911f5ac034258497982a264a6a10edd285091242dc2d50e8a3c2c90093e0f58a3250900000380411f2a2b206f5052a6948158c55ae12535, 0xa5a6a9688e45aa9940a46211f2a2b256b00c1466f043be77fc2b9c172432028800590d642b80000801c0ad2d354b44720480200e532c620df2a2b2282952a069488fad601add25116c1e6dc3de907725af4324c83201224c, 0x8e91fedd5c91b52f2582873589fd3d494b04a3147aa4a0efee7e4fa4d680213010000010268154ca05c47ca8ac95ad410060206b8240510242fc802c918903084a1719ae41b05e73548505b3627bd378e093219004000015, 0xab6e47301700001003c620212a2b22829534a40a3a4062a0447d6b15f1e54a4b30244aca4c245b4156fd60902a00206126296b68090000092a2b2282952a069488fad756c0306f02b1881c84d0217be59caf5b6154d1a78, 0xa5223eb5806c036499083d2162b0700af02e000038040212a2b2282952a069488fad71880a22a748054d71174d5805d34af966e493c1a396005c95c0c5a2402ff8a7688054000078c4042545645052a69488fad601a123dc, 0x2b0042545645052a694806818499688bb200b696b2d902e0e4244788e921c75ca702e000020070212a2b22829534a6c82941c04618403d090002545645052a5408d41451e41c80000e0105dad65b3030802d1951591414a9, 0x9ae620692b09a00002007951591414a9a52a0447d6b346120268af5282b96c8c40da0181eb304ae92c4fe0742e384268000212a2b22829534a6439ce09a00003804951591414a95034a447d6b84b1ded10da95e9e024000, 0x5052a694a8111f5acd18480da0180b84d6436e70081076242c28c0dbccf70628931a4b5704983156fa164a13be31fc2880000801c084a8ac8a0a54d292562fdcc2d518a14400007951591414a9a52a0447d6b3461200811f, 0xac8a0a54d2911f5ac030152b005e59e01260a5296d8219b1e23a17459321d6c83d14e3ad7801500001003958951591414a95034a447d6b00c68c0b8480da13700b210a20f44f1000538252ba4b13e05c000070092a0ac564, 0x1003810951591414a95034a447d6bab60180adef2a9804985a25280de43b8735d4b6c10cd84b1d0e71d42e867964cac5b363c1e8a7610324242f06de4dc3cc830d03dd855b86bc3185b81500092eff848000010084a8, 0x951592b5a8200d64990851000010038150212a2b2282952a069488fad756c03158b941503bacb2a9582e4c779076e6af24b450de09be012600ddc3d2d6103ec3435e6140dc004a8ac8a0a54a81a5223eb5a2854a5c2e484d, 0x5034a447d6b00c3500c387610c8ec80528e9094f599f10456440800008042545645052a69488fad6018aa1b3c024c243d2d19a29d64880000010084a8ac8a0a54d2911f5ac03601260a52968cd8f0b26438a70de0000208f, 0xd642c94781a921dd203d25ab24930810000100383702a134084a8ac8a0a54a81a5223eb58060a2bc125b0966095ac80528e90961206825b20ced8510000dc2886f10005e673a32022065805100001003810951591414a9, 0xac8a0a54d291022081ebb110adbdb08a6306d79350137ea869f581300001c0a810951591414a9a52fb5bfb992a84b4612d110a0000380411f2a2b256b504018802c905233704930104000020070212a2b22829534a447d6b, 0x3449fac960703e2cf04881026002fd2da8b2b64148e3a1b445618f9a1c2040003700d2a009a5749627c0980000e01a54051b72e40085645052a69488fad604deec2484cac9d23a625204c0000700d2a028db97200dc0a810, 0x18c05400010951591414a9a5204e310314540547308207a04c000138c4056545645052a540d2911f5ac2a077b920540000400e05426810951591414a9a5223eb580606e1440989e0de20257e0b02e9e13d06199d2c2fbc87, 0xb72b01d252c50356c1e89e200b25c840c5aa335d307d260759af4ce2af7cdb155e18d3a00b800026042545645052a540d2911f5ac030144ca8a8735b907a279c8157200b24f90c474d0316a8cd114b65af5f33546a5b14de, 0x9b090258d34773380c00000801e5456450401847d6b19a4c0084a9a5205409db9580e900f817a580902387a1201240c40d0300000208f951592b5a8200d642c94781a807c00007008042545645052a69481502601847d6b, 0x6617ac2942402a0000380402605696010951591414a9a5223eb5806b72b01d2017732fb40f8185b40e700af3096241320470480540000400e042545645052a69481502601847d6bb72b01d201f02ee65f6bb119a4c00c264, 0xa090b8a72000c4000070092a2b228202b2a69488fad6a06e4879b751fe3a0771de0400bba4026b5696818354e9821b9209015c0c0000d65100c00002a04c0a5eb1de05c0000400e04c084a8ac8a0a54d2911f5ac0ab09, 0x876e83cc77114e924194574d0c8171f2c0001adc83d7d08a80c00000e010084a8ac8a0a54d2902ee900f81550223eb5806b923be120794551d00c0bf0620486a1171e26180900000968a545645052a540c7999c04895812, 0x42e29ca5ad1bcd2e495a517476e26daa906e00003804951591414a9a5205c0828102a0482a0134c94d421dba0f31dc453a4906515d302e11f5ac03059b596e00f80000e012545645052a694817020a040a8120a804d32535, 0x5034a40a8177480482a264a6a10edd079c011de4188a28ae99c901803eba01ba2a7324ddf681200001c0201395159141015024151325350876e8120109534a40bba45021e445039c032ed4c477906515d302e3e423eb5806, 0x5040182cdacb700600024b8c495ceb35e6d005c000070092a2b2282b7404a312574964dc084a95034a447d6b00cc2833859b58c22df490b70210f8bb100aea61421714e2b49552dbcc65c0a80000e01009810951591414a9, 0x99c0540000400f2a2b2282b7404a312574964dc084a95034a447d6b00c054eb017030a543c9038ef20e4849e50ab0b051b88f0b659a26a5ad165840bb0d8471af85303e4d9ffcfb264054002cda3816c0f80011f2a2b256b, 0x274b0084a8ac8a0a54d2911f5ac0330ab72279eebb114c9917b8435960600000400e1bc094624ae92c9b8130212a2b2282952a069488fad601add015b72279603b1030fa1af0a6734bb43cacb8ef20c48c0d73034c248d0, 0x274b2545645052a69488fad60180c1d66bcfa2dca9503effd32054086060004a8ac8a0a54d2900c758094624ae92c9bb5e7d16e54a8170274b140dbb9c28a0974de0f240c9948392049afcada03e0000a8128c495d25937, 0x1f49b529c2551567e7dcfa58cfec2449ea5b6dc18bf509000172ae44e01200001802a04c09462a587580b837b7766a70cde4500e4000128c495d25937951591414a95034a447d6b00d6fadc08606e0000a8128c495d25937, 0x374060000128c495d259370274b0084a8ac8a0a54a81a5223eb58150300e4245be06e211d8cde42e0c4269d09c215c7c0150000100381802a1bc098128c54b0084a8ac8a0a54a81a5223eb5d5b00d66a744deabc135d1ce1, 0x8636d42e0a0631e135018001029a1031000012545645052a69488fad604a312574964dd40dbe00c0544f813a580dc430188ff242c10792611dd45068330454799b54fe9f94c32b9900c547a8da14060002d01060c400112, 0x312a2b22829534a447d6b0251892ba4b26ea06df013a58018eb35e02effedc2649c2537051745b20e400004951591414a9a5223eb58128c495d259375036f8030156c36e44f813a580400c30a3ac05dffdb81f09902a2d5, 0x84ab564848350e7406e4786809a80800000e012540124ae01925c6202ad86dc89f26e04e96010ac8a0a54a81a5223eb5dbe0300e58503710d1fe480793e31ddd4c280d06618436c255799fe8ad4c97ad6ace168836c0c000, 0x20166cd01f9d137addd5e09a1ddb78248ef20d45198b1f80660006000060098128c54b02cd9a9bd3842681f000010038189500492b8064971880ab61b7227c9b813021591414a95034a447d6b61405c0fdba4a231881879, 0x90000080072f4351ce0430002940f82406e0e40001090e0dc00006a4609000006a4407c000101a8060000102f40540001070e04c0001035c04800006a720400000495001ab255b5052a54081302495e3124ba580544f818, 0xa564ad897a0a200003806008041532824af18925af802e7c4258b5228b01b0acb0af4845604d0a564ad897a0960029caf31a8ba9595ebba41340000626ee69d488ea4227da20543385402580000c79824800496fb417843, 0x50421a3fc904d725d534de4daa827d84bab73a2af5210a2cc0318535807f8268d422efb4ae59d644909322538ec5842980000801c08006228b002b8ac09a13400010022994850c881c8721925f886fad809880a600002010, 0x2288ac5aa6b0b2a084347f54d378230535978006410a7214842980000c0108a22b16b6ec2c84650421a3fc904d725d534de4daa827d84b0a6e40642c0740fb41936f00a0f63d84d0a60000200600e0408a22b16b6ec2c846, 0xf21d02a5c984818d408524a71f58447651aa768a85b28c16c000cc0b616c0008d62e16c0000602001edda2b0b2119410868ff24135c9754d37936aa09f612c5a9140a6759af26a6c5484289fe028429865ca0a600008006]
private def sub_c_0_8 : List Nat := [0x9f612eadce8abd2482985b0c2cc184852bd70902980000e042dc8630c2992f586b84a675d257d1a845dee061000012d12538ed63e584c04f01ac00007009726122a5b4494e3b58f9613013c06100001c020104d725e4847f, 0xa4618add861580b2cef390a52a08379b1643675351170c76892986b7cc5298c9823b80f43d00002001803d2335c350d886f000018ef062a46e41328c86c4d783080000801edda2b0b2119410868ff24135c9754d37936aa0, 0xc2be240a820a3649c397a1a8dbe1e3ed188e71172b28464802980000c01008007456a093588692f56e4847f08c16536dbb54ca82744de9253eeaf04b0a6188ef5230c2b003d59270e5e86a36f738fb42580000e04003004, 0x9f73e96307a000018080074d69b66fc8150525edd8625f148e9486159614c3d0d422ef7191253c12f9cbb85300001803804a4618965af83bcc30c1bd67ba480b806ec131d911da233d7983d00000c010080073bc18a91b90, 0xb25092129b270e5e8b80638ed034c25213cc750cf43c96e3b03e80000801d35a6d9bf205413300c620040c769609e257930b44a5066c25bccb248f83d81a208000074a6a2a128810005c152dc9100000032cb0b64503e800, 0x194158610a1444280000c01c0826b4db37d658824ae92d14361a4220e068aa2f4bcc428000089b640da24a72be3b4b04f020c0000402001c0326d4d616515a8210d2403d04609614e6fc8192f1fedd87d10564029068, 0x40020064da9ac2ca2b50421a4807a08c12c29cdf92f6ec3ec62022994d75921041502dc0e229485c8362190d783e80000c0411584610c12c29a6b4db37d41497b761f52ba4b02e8a09b88310b484f309f70e151fe87d, 0xb2416c0000600e04052d2273503526053000018038040208ad410594d69b6dd84610d24025c810a61e83e8a5a446dabbd7d90eec696d8219a2b0bbac98f616d2597d45a12c0000400e9ad36cdf92e16c373308fa18c4085b, 0x54c1e6710870000188a3dda6b37826acb09a00008006009484f336170e451b6344bd7721fe9ed17eb544280000e0192bc624964dedd8174d69b66fce34501dc418530b703690c0513f67e4787d0000400224b8c42a8bd2f3, 0xb29ad36dbb4af1892581726e1f4438a5a4521dd885045b638bec7f9202b15307a3e2b466f0572a0ea43d00000801c080174971892b88510e14ac940d2f421c0001000e95e3124b02e21426c87762140ada54b1d6e63f916, 0xa44296439b654d800c10572002b23daf31160000300400e040529b6a44ec516c8726eda1b23a6b1c2b23fad53da21c0000600e0400252214b21cdb28290337e71d770ef4b4668ac592bce3d87d0000180200702012d15a82, 0xa446d9d887d7da571ccb7f5657ae19481aef4b45b8ff0fa0000301000f48852bb136c1f443b5e4d4da1d22b20fa0000300400e042910a576321cdb28210e22e3a59024a82a96d821585d179a62b9421c0000600e040022b2, 0x91e0facf895000a9a9adc81220000201000e019f6a824d69b66fce30eea9441c2411c10ec933011f7e96483db3ae648a09000001c0206ec1379ad108f00001152a8225a49968ada184b7a3a48b5286cc4700000c040038a5, 0x23a7f81f5b9b3f23c4c80000801c0800654b2c23b077660fb5413283a85d0802d907a3b0ae37f4851d29adeb1304958639966f4d88b9f64f036023d9f91e2640052b3f22600000402001c03424bd610ec959d660452dcb99, 0x13c2886a4873fc4504f00000801c080520b2ca1799d41587b6da0574d4288000060207981eb87200ca0ea09e0016ed36a6b4561642587a0faa08480919bd3884c89900001008007120fb54126b0ee256d10524a6cc04c8d4, 0x13c00003806020291c397a3cd0345200000804003806b24bceceb0c1544513540d689484520000200102c852b689a86a0575e62fc51000008040038064d616515a82b769b42587a0fa2466f4e254a1dc4cdc884814929b30, 0x801c0800635d6480a30cb3a9a88a22a6894844f00000f6ed36a6b4561642587a0faa084c89e9bf38c3baa5107090522b225a8109358e5b51fd6f099000266dda6d4d68ac2c84b0f41f5410919bd3883baa513d7ac510a4, 0x590ecc578000230381e83e1897256c9a915c00008006008a08d75920222ac2a07781d20e714e3a420f8d52efa5a2fc558000200100328235d64808cde9be6a953055a5a336f60bf5921d45580000f0904f0540ab37853800, 0x660c31350ae33337a6f91b0c66aa9a92bb93276c11ac0d61ac0000402001c0322b5056ed36a6b0b212c3d07d1326bac901414e2ad8626a66094c571701072c29ace20ae6a56c8c41460f490a2a130cdc2f90f15e4e857000, 0x660c308b8a79bd3884aaa535294e3b4b05b23101ea2a6fe908fb0981a2cdc2f90f2742bdcf9262fe4adbdb650661ac000115046a95353519b7b16483d14e000020070208ad415bb4da9ac2c84b0f41f44c9aeb24050538ab, 0x6c49312a58e42850e94c3c48af71910bf4a6b563b47d7ce384d601696e1e80004b0b28ad35a6db761e83e8990d62ac3580000e2ae120540ab378558000080400380645612c3d5bb4da9ac2c87d0d62414109935d6480a011, 0xfa0000200600e0403d06ba46188ef3905f012d15a820b29aedd8524a61f448ac09bd388d8acb0dea95350a28ecca1f6d292e8e81b99780de00135a6d9bf38c41aa50fa0000380602001035d233bc18915a82b76994d7061, 0xb7612c358623bcbe29187a0de1f44ccdf9c6b2c5159d11cf5825800020e1db7bed11c10c5100000e04048ac09bcb2eceb87086dbdf689900001808007a467783e9ae70e5e9b79f50fa00003010a46778313fd7b89950a362, 0xee1ac378144ca6d8735a66c47482580000c010038770de29691192192ec56c8506d031082bed0de0003bd303ee6116c9d43da3b0b42f03a41bc00006902188ef523268d88ea1824ca88c3580000c04003a2b50416535a6d, 0xbb4d783780000c6d9328140231882756b5e3264ef5213a4e643d000ac9266c386b0561bc00004ac92624bdba2bca983580000801935a6db768ac2ca8209613ab5d3693320649125a611d1532a09bd24251886b1d00d51c9d, 0x1c0200696e2c89812d14b48a91b990f40000206f9035aec3d649300ae4bc8fb7457942c7a8faa2e524a353e1bc0000400c1bd4104ead61ea9b499924bf892d303bd484e90bc8e8ec464ad55407b651aa3858fb49bb68, 0x7da92e120c25a2b5496939612e65d202da4445d910a2000018311de132be29187d7205ae74899000b7cef89900001003d648fd26037c97b7457b01a855b6b6a3d5bd8b292df6ad91d61f968d2d0f41b4a4b0c25a1f61207a, 0x600b8348ab36c13c1800000c0400380435c0521225f720f729091781a13d8621b07ef7c621a55b213c000062280b4730ab000cca74864bf40a646ada6ec4e41803000001ac62dbb7a288311dea47131c80a200001c03010, 0xdf5923f48f9332612887a0602649a925b7a92df6c242e12d0408646640b8349b615613c180004d723e3f26db7612c37d9f102204000990562881803000001c1816b47580039c240c9189259f026ecd01800000d6f525bed, 0x801eb226b93094536c998fd6ec2586f0f42641816bb950923124b02e03c9b85303a00007d73aa20aec386905c758bc0920c80b48701dbd7632d155a9514e5c3df47cc711b0d210422a8be00f00001003806b769b425a6b, 0x60188ef2f8a461f5c816bbd6c40eb35e6c40c00000700c0c03d424bd6264170690226d85584f06000008007664c40321d64d509434b0c2861004c8008c492c0b9e401e14c3d00000e5aee54248c492c0b80f26e14c18000, 0x2eff6f58545da1e800007021092f5854620c313507a0000400300735ce1cbd40d3cc92df69f50877ac3580000c188ef2f8a461f5c85eb0a8c40eb35e6c40c0000044da9aedd84b0df5924c47e91e9440e86b06007400006, 0x228bb5f6b9912a0f943c2512a0003587a05d0c84c8a28c41405100000804003d928497ac2a59d6616e45100000c01c52d2236c142125eb0a8e657bbed132000038100f4294298174d5091d25eb0f40000206bb241ea3124b, 0xe040528537489a84a8000081bc358304af1892581726e14ef30917fb37af5dba50abb4fa4900e8a80f8dcc0f40001807a05d0c84ac620a00c000004020018038300d61e81743213364af30a292f092f58546196759826a, 0xbcc285428114cadfe90af18780f46209500001008007b75092f586bbcca16480a1b3accadc8a1000a83000741422840000600e040509d64d456dd211414200003010270e988a15b2f0e81f6885132284000a11724644c800, 0x26f80050800008040038a105d648515b92b7677000a200001c0800605ccc178e00a4256c9b9147dae645100000c0b8089b6142452dcb995e34845080000e018081b672167690e002142840000402001c03424bd61ad41095, 0x3bcbe291d290fb7ad3248b12a0c00001012a6b9c38436defb44a80000e041c83dcb3a85300362706758bc3ed740254000070081bd410308fc1ac3d424bd74d66f5ba12a2843d00002001c030a1144296913a47329a9f6aed, 0x1c083106189a85800000e040034de0c4451d226a0f5485a22e87db6e41f03d91e40050d9f1442b80018a478288002c87b0284000070200188a0627489a9d343205ce65153ed6d0bdee507a0000194106f0611f83d062, 0x16677a908b54c81523b4b0660c30580d11309a86a117864cdd768c70befb4c110f7329088013a85c2bdcf92619a5fc958286ca9a419a789800cc0040e2b8045658b03c82d4003901617283b85459716c08a6586abc41f0b3, 0x15c29c5c800022fb6e40541607905a80000c01c080a5a446da91a0a748ec5ccd824d4fb4ba3a65ee4dd315ca15e000030070200c14106f54d3785703314b488db523748e65353ed74c4dc4583300001003007020a98295a2, 0xbd81d41300000c01c080045051d0928afa6c14ad10b51734d53205415d22e5830c1602cc4c2784d445e191dea42cde5d8c766105c2fa7e08e9301348f1429551aa1b86e0980000400ca0a3a12515e2d6e45ec4cb48459af1, 0x20b545fa6b4a33788a0624a61480ea6db7612c37c0ea423c6dc83e07b23e4c880b3f1da582ae14451d3c1cd9f00ce1d43908e0001d4520660000800400c0c0292820de0ce3a12515e09a6f263a6a246968cd0226b85fac9, 0x76321e0715c5ee199b422d084d79b25c9bb42fc31d2d9335dc1300000c010085bb4da9ac2581d06094529826bd6051592820deb0048dc80c4450f6ad517e11df685f76321d16b6408e00003014564798429d60be00002006, 0x5f092e312570a4a0af58471237202f84d9bc7b5d8c874507511684c0cc00003010008be125c62504296913b190e8b4be8bf5ab4b4f6a0a8e849423800020018025bb4da9ac2581d06094d2886f04cac80a5eb08e29691523, 0x2f479a068300000180800403aa0936a6bb7612c378304a294c13462496be00b8665da13452d2276321d1697d17eb542b900a6a6441300000c010080175f092e312570a42444285709a2fdd8c872fa8b42680000801808017, 0x1c020060609ad368269be075415bb0961bedeb6fb941503bacb3bc4ddb4424b9138ee49146bd68929adbbb56a65bdb99b925cfc066000040030074d69b4134dfb7612c37a578c492d7c0174516f49b8830a814dfeb87, 0x1057e81497792eb69942878b22065bb731b028a45866000010080077dab6964c595b23b0149d40dd60af31300505ea0f8a2000040311de7e4d890a0a10000101826b4da09a6fdbb0961bc290832e1038311de7ba2cd59098, 0x81c150b859d10619800006008040038304d69b4134df902075415bb0961bc331d62f00b9c3d86b24b2ede88f494fb49037f0cc0000800400e0c135a6d04d37c0ea82b7612c378667da2605091d2b8242f35920a85c14a06e, 0x5920a466e0938020800006a421503bacbb924501f2f15d07584080002001003521504051329ae5e36481f03d166400f90622280a44508f0ee1e80000402001c1826b4da09a6f81d5056ec2586f0cc0440a1ae0f5648599de, 0x8651a1cca4c46cac96a07a0000181826b4da09a6fc8103b6ec2586f0cd4843d0810c4b2dc85bd9d37e8902c94940f4eb2f10cc000020100f520541081b7afb441256b2014ac903d2d410c8012d81820400007008cc01e900, 0x36cfb4ae3996ff05c61ab2864930a6a663a80980001000e010035bb4da9ac2586f03aa08134819be0c0330a5a446da91d7776321e96d8219a2b0bb9d45921e82a19181c5700622d03a000038100091eedee099d21b9f6da2, 0x7620c116c870195903496b2cb091b22510ad200c8825000018020070200c291d22aef4b4668ac5920300600000c010085225051ee918a590eec4db22d2ce8c40602501800003523a445700583000001803810a4748852bb1, 0x19259e3d8402007ca1284b0c621a4548f6b4a78b25175201980040a65e12c0000600e04002522a46296439b6a5a334562c95e71ec1800000d48cdb03004b5469b48124e2e099853c004dc128000200180380414b48cdb522, 0x4151d09286600001a91d2214aec4db22b0d32017b9910cc00003025a4748852bb136cbdd15a820615de4086604a0000301000e0109982536d48e910a5762bdd15a82b348b643d3624f1d45c05384903619137154930382b2, 0xafa22a9b47424a0940000700c042918a50ccac9d226a03a09812d227626db0008b5ee1644500090524d519191060000301000e0100e82604a296919b6a44ec516c876c84ddb40aa158d7a06ad5a5ae9928900bd67b433282, 0x5a2b569692b2000a03304c4512cccc85aac9062bb82500001803d23a445de0c5773282d03300000d48e910a57626d80e8260cc096b222b0d25957b82500004003806008074130250cd48a918a5564e91353a68641c041a82, 0xc04002025a4548c52c877626d80ea5749605c2813745a5f42d22b5ee5adf025117ed2c5a0bd0cc0014104e614952c75309341680000600804003d22a4629643bb136c0952ba4b02e4dd16d940a65f5265a24a36c05fe08, 0x200129152382e93052bb136c1a5bfdd3ac961e9b00224a6563d582136a9a40da092220ec68282ab06841800590f104180000c04002523a44295d89b60d28aeb202590e8b57b9652d6da1b23e06bc9445fb4b1682f438000, 0x3a8ac348707dae65bfc175650cae9a4c1064cc37932818499331ed1dab6a40ce3b0e48e4d06f00001c03010a4548df6c17498295d89b60d2dfee9d6403a20c5a49a05857af22d55b43ae2cad9106000163c505800003806, 0x6660a16d8331140000301000801e91066a4705d2637f864295cc8250de1394156ba6c4963a0c93daa996a8331784158987980620c000250df5ac2728214a0764d53017b25d89d9a0e00000300702019812d23a44295d89b6, 0x9488335237db05d260a504a1bc27282ad74d892c74192dfe19440484e66439b6114b241f9056100bd6d9177c0531288830cc0000200700c04291066a4705d2637f8642941286f09ca0ab5d3624b1d064dfa19b79041c1a, 0x1c08462028e91a226a116000193624ca2280000781a20c0001d0cc1bc914e196699038000008944378000096883300000c0100e8a5a446da91bb104a1bd4104ead74d892c741921c0331376d0d782d02500001803810, 0x142001153b113095d590c9128e658496508572ab256bb90154068a10000189bb686bd63aed09800001003551a6c4963a0903bd485150c97624ddb435eb1d768480000095469b1258e809589d8e11418845af05b61e601890, 0x6c4bc6c70b50000188a0a100001812890143484578621167997814f3acd117422b0b366ab585f16a1de6f4dfbac2400008680738eeb0b5000f58578af0002bda21d615e000045c215e0000800700c284311de2e47f4cd0aa, 0xd4846380012028412bd67202d4eb1784ca04c193615e0db0638944ae315d00c500028412b61b94e41eb0b874031541551ac85ac941990fa31c000b923d1d0620ba08215c628000083805d0000096e85c80000cbe05c000, 0x2a8639de1b82b07000002001c020ac1580000380690a370000101542a80001022e36c00004b24368000c71422f6cc8f55aa3500001042834c0001305c32c662571a4000030102a433000007020dfc6580050424865000, 0x1a404cbc0a103af98698d41b4f759085508438c778e300004c0eacb7ba39e70ce29bc990db81c244a12f34b71d43bc000045283a80006f1c979873800008a14720001a636cbc1d618e7780e8aa1c0b542b8f50de2f4418e3, 0x1c6ac9f30d31a836cef0c71a436873b210843c87783a1c03480003a7280e80000642c3c800025120314ef0c71a404c171781420744a0e34ae3c8e90d42cabe4718001b4c84212cbc017202a80d1e4000128c53bc250480c7, 0x3bc2f49459913ab56969772003e4140fa20200003c181f4000025b61f2000ef0ca18e076d62c20de2e7001371de054418bd348274bb8f3000040ad8ef0000940ed64456bdcb5dcd5b7200af0e3000074480c52f004c50825, 0xb2041000007660404001de194284799015b61563a5c82044a29b0f3000778650a103b38480c741d440a9b12859772244076ab64040000424a408000c73bc2840ee000f23be01815202f75658834c8198914b32020000a8c7, 0x6c000020522140000e8da1ce418b2e000ab56e3a4e10ec3a88480000e458830000209307180000f05c690000204286500018a31cef0901420940e8ca1a438c79b2306d6692b9012081445e9d29271f647c7a5160d800004, 0x2120000981214adbc5e9d28fd1ce4524f4c8314000130241240a81d04adbcef0701062f42749a06c2400002503a240508c53bc31c1b462022050090ca19634a190e31a903884a822735911596b818bb4809322151fa4784f, 0x34d9e3f21f03400239cac5029ce419819eb258870000251f511a5833f1ce564779629d08680000c01d1c90b00004c091de048dbc848000260482496b0a95ae9b1028e9801b40d318a0dc8490b18a000031722160000814e, 0x4af8006580d084068000d31425ac2a0550300540910b87a1083010f4ef3d27c2b70c00027b4f5b52aa5324e2390180004320cc284528540aa0600a812a6d1d4813054c91d2ac6000f242c8690e4b12c06890f56018279580, 0xb7043a1193322a000034aa21c000080f11e20000213021a000b58540ab7be59d5b18b2225b8791a2000081ce18a000ef0c7196240000106b61800016b0a81540a813024124480c52120dc418a5142199b7db87bd0c80d060, 0xa6160a3e99e22c000b585407210c8adebad74da3ac8a2043e6985828fa6788a800090069c90900877ac301c12d6150098127ac188508cb1a23a886c74b043343c9773a85d0cf2c95b28f63e83d5023c641c7791c3dc3422e, 0x592b651ec7d07aa0478c838ee3dc344902063e80040f1061c08b80017095c0ad6ba6c40a3a116bd6990fa11723031c5e0fa5ab4b4141001f40001c818024d01b08a12300000c0151f3608ea19e2dc45c005362051d6450f9, 0x1d443696d8219a750ba19e592b651ec7d07aa0478c838ee3dc345b821c319af0b71a20001c8120c4779b09150001200d060724704b58540aa0e40a81222a95c5c0fa22e31db09181437ac688ea21b1d2c10cd0f2750ba19e, 0x6eb56968a1250748800f92ca0a1f41c31a6068000550a85ac2401a0c03e82100dc0045468d6b22d7ad3211818e2f41b9d28fd1cd2780d0001542a0fa08403700048034181c91c12d60e40a81302445c63b61230286f58d1, 0x103386700067c1c8130d0a284e8fa0000e409c838ee1a14519f13a37000037030120821021a34d82703eb0e00c2400000ec206880006e068068398e91e96d879136138628f1215784500480000e40c015026048638dc, 0x3400003ba41b80001c813024069b786001ad848c0a1091592cc530ad63c48210a8e91f56d8791b83ea588b21409d069de1958f8d1401d904120000071642c800392026048cfd821f31d4f6ad51f5388630677c6439af0fa, 0x86198851161a21381f59800600ac381a0004a29b4752051d16d9ed8180a59e8fa8f81384d91600001cab0fa0000408e8f100001cfa8480000681c818026049b78484aeac8b2e001b810eb22a767b1fc5c91e0850307bce2, 0x901981c9de0c4e405c01223626ef74808f91e83b8e4b0f26a4bdd423a0016dc88bb81dc8d8003bd592cc530ad74d8814748fa466d80662142308c80000c04003d233bc188d717a0647d48c80001a0600a81a496fb4240f1, 0x7ba1885083718e04dff81d0302806883e07b72641c7720092c8d2d56de8a0634e11400001b9042151e862de11402800000d07205409812034188ef1192ca4748abe8ad6138242540cc4297888c0c00680000d02a068b2915, 0x29b828ba2d901a0008ec0c5aa4c8634de23a000f6923bdeb68868cd23a0001c81390526a3ea28806274ea19e3db7bc4e8000205a88a80001a0e40d012b91801ee8621420dc3cadb0302811d09b07d1e8689041400001c812, 0x13a216f7a288ec6cc4280000c92e312576ded85d891413a0000826a0340000901302a0601c80d034ffee401dc00b6c3cbdd0c42841b8c714156edc8d1208428241156de4dc3011813aa0641c770d040c874906bc475144e1, 0xd650818000208b4428000f316c315c949718850c775b75900688503e340300470192380600003e92c300aa02e20da204708e0004eae614010068000020948500000203404e80049718aadd647fa369b60661a2182d801a, 0x14a285ee91800031cef1151a23680c992188b641f8000080fc0c8000f20362dc838ee18850dc98c492c060c72287043001913a45468840018000081b422a00003810032064000a10c4ec63124b26e2140b90321c1188a000, 0xd7688f800503590ef0c72b8460300aa15847441ad5a5b1f63b066214409051072e8b6470cb73da059ee8a17623445b01a0ae46000010344474001de18e5708c40e022d904e83f14a285ee9180007786395c8c45f44e83f, 0x1be2b40000700c6686f8000c42844588b0002a8300ad1be1f441bfd03e2b40010ab60c086f80026e1800d0db23ed11f04030cd6c05fc908fab54910ad3dad225b8df2534585680002037494800008a34910000082fc5f800, 0x74d00c1749ab700740600000ee709a00000f07c9800003e090ae12e000461408ad1be2940f92a048649b209d5b2454688c40322b40000636c4a8000da5de37c0006015a29450bdd4ca2d64d5b803a2b4000aa0c02b40888b, 0x13a40c163ed8640761d90700077863a2a22a2b5b23ed15a000038062ba2b40022a1556c08abe002c0003cadb01a0314091815a92df692e1b437c300aa09019ad80bf8ec41d6ad2d2ee400141303da0589a3dd03418850ae8, 0xf0449f80014a07c95024140274500005b379cc913b000bbc5292a5cc2749b00049646046048164101778a5254b99f00db2300003310a118230000aab601208c000a61590ef0c73a42f1152d5200058568e30323440d0db, 0x1556c0a0be01b634c8936814a07c123b12240001936f0c4284eb2e8807268890d122400033ce20d0212588b29bc4495722880936d04112000448d81120011880893f2820029b1021184d89d8c4032281b64620224fca0000, 0xaee460000601556c03e941106ff40f87d0011d0821123bc31ef615c022276e40d114a448000df26c4b889000ac80356d8790194c2b5d362051f4839129071de4728a33b24d492a394c03000530ac95ae9b1028fa460a0060, 0x1db00c89000ac80340647f8e83a881536ad6448300aa0fa460a15c8022994a214116abc46d8bf116b569690040e0a0769fb807604060000207a4a200014a07c9502425c261d89420011d081536ad677863dec15804696dc8, 0x237b006000a6d5ac5292a0480249720a1a250895d820385d0a280000f090a1000ac91d081536ad61f48901f0488285652d224002b21181541823a102a6d5ac7547fb90994a214116abc45f88b5a2b569692b9592cec7d81, 0x2054d8820b9ac972008a65bd831c3a85e7204006d8d381850def0e31904cd309329bc1d40000728650c000060bc178000060ea1d4006004ae07c125ecb9210889000ac803406257c0172a3a1042054dab591228a37ee40c7, 0x198755e6224002ad8b98e93787507691738694a003021d40056401a030275b90c644a2d8770841e6f601f07b7203a900154b54a08bf01800006063b735902700dc01728895c80ea044555ec2820f45f9005aa44800474, 0x22a2b041ad5a5a19880028aee70ca3000ab64483b19d28d4a4a3000ab644af7deb0ec18c3adb928a1c0a302e864f78a30001556e6b25b017f63d68ad59584009583d28845c7797828c00055060106f70638d312ae0d25945, 0xafa9a4a60000088d8a600004ae480e81f048295d892a0ed7bce419dbd75f6ec8dc29a318fa1d4a5b0708002829600207c368645240017d6c8fb6204198645200002403e294569151410f5f69470016e6b20aa28c2940f824, 0xb0001722e5a38b36b7a6c0b0cf82c000194f98778d32f00ba1b1170e039ef34901b248947c43a2c5306c8000208d0a600014a07c9502428e38ca41491b634c0e82514c52d2094c818b54990c69bc52c000e303e4007a94c, 0x9f0fe5fba1e036000139bf59549963d2a5af4796e01b5aa28c66976804944634686e82a00d80004e1e6419b78ee6fd6552658f4aa8f2dc036b556b8cd2ed7eabaa8252955143d5392064d5007451f00a8bdd90b031aebb06, 0x99806d612a99733d55da9857b44278a7795724a9d2a05694f28553e5254fe8a541a8b5100d80004e6fd6552658f4aa8f2dc8ef63d1badd9054c6982735c35e5691115ae336ba975505242812a003664c7f18c924ea15616c, 0xab759006db90c61d43cc838ee518a59120ec720ced291b231c1eb902003100dad5bcea1c02db88783180280004e6fd6552658e1542a0970f203af54833911df0055bbdb7b966084508b04dbd4695920ac7a735514c26d858, 0xb1e4ae560580005f42c0580000185485800156c890760377bef582718e329f30ef1a65e21b01d0e120a70a811b20c81380000f094190001be2a8a2db017f63d68ad59584aca216e064fb4138000eb22d4081b0000302a055, 0x68825c00010c101d4000050181502ad5b01a4483b5efbd606c3c8270c47785c5291bf1d8305b012a09c0055b2257bef58761b409c508d10341606f8605d0d1201a4b74c0badc01d0b3384138001b631c2c0aa15847441ad1, 0x29236c3803f1a20c8200a900009c1212a03e2940280c0a8156ad80d12e0bef5def0cc3a841c741541e49b3641a178658c779589d0540000484a80f8a512e51c719481b6371a024b12e0001201f14a1805507522b0f40d3ed, 0xea20c3310a0ec1606f80004e0909501f14a014060540ab56c0682fbd64def786610614c5501a6c80fc688320802a4000270484a80f8a500a0302a055ac8034540a91542b08a8835ab4b4331000515dce18a80002b471948, 0x2771dc540000091ec2c00015009c1212a03e2940280c0a8154068a91be2b47f0581863d04e83f1a20c82003f0000905280c0a81540681b0f21600c8401891dd6c9920b0000688580b0002ad8662141d8688581fc002ad8aa, 0x3e92df683f1500000824207e0001201f14a92df682f73209c0000c0a8156ad80d00a09c5281f0480fc540d11522a85611d106b443312b0ed2b2c78050003446d9362fafb417b99152000069042141623a0831881e455040, 0x1e8000138540aa2a45401c0380001212a03e295b20d0bc31dc0e1920380005282403eec4950600ea2a00d3685d00d433cde1500005282403eec4950540aa3445481a0c0ba0543446d17ac1a8df9bc2a400004b4037c00024, 0xa8148ca3222002cc0540ab590ef0c73a42f1152d52003f925bed05ee647f000ac95aecc0540aa2940f92a04809c0e0bc5aa4007f01c0003f85501913a3447f00026eec4568f40c0069b439a23e0d422cde1fc00003b98, 0x8fb1d2cc11503c3700d3a605ce49002f19bd00c33c901f4a8101c92094002cc0a167b0302501e1c4bbdb00191b64d00f00024cb6a58c7703c4f53a07b03c0016404a094000253da094001cc8cb142e408a800222bd249111, 0x7081280000d0180147f564ad74d8814740f20729847db301502aa4b7da30c0582f904444250627201ec7133d03d0303902f00018055134034e808f846377388f917e1c400177b60bce36c621340321ec00530ac95ae9b102, 0xf20707f02f03c1287d014bd6db09b8df0c137a7136f10875985005000128714626d8181a20171f40006e01a688e99c90e2000188250af0c0128000063fa12800564ad74c050b3d6c2f5a06462022078250724c8078001e1, 0xa91ce4416501a0307d0a16c318808a650f6180452f14a8030000540aa4a8548a8bc2d90060000181542a005c000700d80500006e45d300360002a965c0156e3a0761d40700000c0a8156b200d00b6629856ba6c40a3a47d, 0x5ce800e0009c47200d8000aa15002c880f203af5c7e8e693cb5d6b09c2f69b10201892df6827036188508dc034e98173925e300e4843c0e8a80742480180000280d7201ec300aa268069d01785e2d892a01b0014d881005, 0x94142546280a14078004b18ee9e4178000aa15002c880f203af581c04efb52581b0191fadc01e382e48633a05a24c80f0000aa15002c880f203af581c04e0323f490b710f03a2a003b668744e12717640f0007da92ceb178, 0x1d0001328a10f6391ef5e61a62a05492b17eb447400000c7d854800020c585400003a39e7087b0001542a0059101e40d80c8fd1cd2780e2d60341391203c391615e64b12c0178224f337154cb9530aee5da77924a815aab4]
private def sub_c_0_9 : List Nat := [0x734318992d11d0000639de454328508470000302a85400b2203c80ebd65acb281e1d0294950241c411c4eb4003c0000f0550a801644079036030075eb8e6594068fa142d86310114ca3a2dc01d0e0255ee1c118c34d6aa66, 0x1c703c3859a1cf766480745402649c0c65aa36019022018000639de15a45c509787d045c000aa0ea45c509781de4ec0009d1542b041ad12564440012a26e3a00d09d0a62fc95ad11fc0009513714aec43a8f46c838c42c0f, 0xa8014062649155ae440790aa594068a514244a5b91a1b33880700000a152440790aa5940680ebd6078ef0c708e03125bed04ee646600c000034029650a91fa3980c0ab2203c81b03c778638fe49e0389b911276d9069917, 0x56f765614f6b706b53281b47a5d00d80011aca80d8002d61500280c4c922ab58c39101e639c7e0aa594069de18e11c9b91101cec43a8f46c838c6988581ee69209329c6b448d0c696e2dc0d80e000010e001b00031cef16b, 0xa85ae3f47301830d3248a01c06c0f82403c0300001e14a28413b6103c0000819004e002b5bb14544443ab6c6c83a2bb8d316e0780000e2d61500280c4c922ab58c39101e63985501a368894b7b5246949cd89b938a7187f, 0x76206c2a0d310af8c531339335de968fb036001b23e00ea4ac2a00000a59495137048295d880c01206c2701e7c6d792a30a036000120a504a4c85301e0004dc888f41c703dcd132036000028770f32200700000a59406855, 0x682f8c0f4971c92005ba0a0e80002a862094d849401186a1540000c00a5940689b036154313610221c21a8dbbc2138a2136036000080fc0e00002a0a16c23282a8007628a9b7b6c0c015000005136030b280d14a4a812009, 0x7c61d00000c00a5940681b8e71e83b8ea8f81545292a048ec43a0600ea2140d3e017ed116ad2daef2005c95e3db2425b951244a3c3cd1625206c002c869c1e40000d00a5940601b8f43aa3e055048295d892a204d904e8d3, 0xd4944680000a5940601b0e8fb52580d2b84546583f1a4050174327c60743c89bad613a9b2ef11840ae85e10fe1e4000060209703f80000a0363d1041d4bbe3e04eb0f2024d15e0f2001f6a4b14a4a8123b1196e4a19025, 0x6c8f802b01b0011d081536bd832ec3a289161e4004742054d802c880ee2e40624b7db7b2b5d8793174e4ddd40ee000060052ca0340dbed0e81e4313900e006c0008d0e036c6994388038c380001def98eb1781a623446800, 0x360380600501a0f83bc77906b6e3fc7450e1dc0003e03f1de469d18c492db60550ee0000f83d09c401fead517e1540000c00a5940681b5b62e63a4882054d83b85514a4a8121377621e42090059303066d77930079f18d3, 0x6c20d80001b03e0300296501a045f684226ed85b6062142180249d60f22344cb0a07c1551d042000030029654a900c4cc977116684c80010900e4b8990011fc5cdc88072018504e11a001f681103607d6d84123c3103c800, 0x2054d8060054961205fd2db026a88d8790000340d81f5b71d0822ef15440a9b0ea8fe1080600550e24c1b24b0902fd6ad2d2000a09858135446c2a80001a06c0fc74208bbc3047f01c0300296506ce21af4324a90c487462, 0x6c2640d81f0180345cc74900410812efa6c182b5af1b909943c8008c4995789c1724180642ef034428a18b20801540001b03e0380296501ab6e3fc742083a9778600ab2dc3c83610cbc4eb02e4ca439b08360002a96dc74, 0x27ed85ee9d62f02fc0e11f82ab54941ed24e0d80001b03e038060052ca0343b8361321543f860154bc4eb02e614439b0bdd0900703310a22c1dc0000d0180380d81f06c2642a87900adb1779042151e82407fbc21fc0000e, 0x1066442b0560000140e8b49342e4af2db0aa000ae1373ac5e1d883614af742100000d6181b00001c030029650361dc3103607d16c2700300561c0d80003607c3b8627202e02100e018014b280d06c1e43f8990c02a82aaf1, 0x3bc31cae04701c1805607d230095b42d58fab6c890e76bc15e711ed50f2dc3c80008e7786395c26f03e133ff1c6294048ad1e820c958168e71d914077000014b281b08e7786380c2b84dc068010ab03e133ff1c66f8528ad, 0x18e030ae0052ca11c068560ee0764149a9261e5b20d36d07043e8a50122989947e91ea742b00000a5940d8473bc31c0615c26e038068efb90ff4738365b66667129d91e4cafc9265b41f40000d00a5940601b0ac1dc0ec9a, 0x2006440480000a5940601b3bc31c238420ac5700700d1df721febff142b6ccc86f03a266714e14502006c40c3a8b56c10ac6c82b4428e314c4ca4bc8f0fa1cd974fc37afd68bd142451e92c28c9620bd55cc10e60000d9de, 0x9961e4000100ee1dc000081381dc000052ca0300d9de18e11c2135e7c64cc04c970ee0240007300a5940601b3bc31c238420ad266bec981725796d877000014b281b08e030ef0c7084d79f181a0e6570069321d103004c80, 0x15cc92d3626a00c1c0440f361e48c9c51b636502878ef0954f2552391b4f85fea287091a4170f20002249c071246c6a878ef5cd4a56400400ec3ca88e72216daa695e9e03c9a33cf480f006e4969d83c8009612f14e27f, 0x86434dcd3e01c62b47a01617f1d968ad525640239a281210c420c802bd25e4d2c10820000296503611c639de018034ae137084158398a5012299cd36810a38c3bb641e82b088ad5a5b1ea3e0d8aee1e40480000e0403c879, 0x8e31c0700c084f8c0e85593524eb58bca6cb44814748f51f56da58526a2c4c8b291e4312581e1e607800009082014b281b08e77806c324a8c28870a51de108000052ca06c238c73bc0380600d17a13800928762155f1b5e, 0x122f4069d66bcf8c2a933ad62f24cad12640240001b0122f40296508e31cef00e0180340f17805cec41b10314a330945991a6fb4795365ab4b46a1022000763d47d050e2141a691f125d6103a01a000048410362f402965, 0xb56a0c0d8006bc75802be3266036c3d369332048159a2651d23d2a61361381032301c0000ec8293524c04d6b1682e47215e0192865029f01a002b247a8faa2e524a353e03000481924a8c0480000a024028002ca0300d847, 0x91437d6c17025a23a70c0c9c458160c970400000d35e3ac079f42f00c428525b0903c000528245ce3712581e00161e9b1028f51d05e81a3ac0164cc819257ae9aa6454026e4804e036c8c528245ce3712581b0016b032ce1, 0x8f51f5418200012289217003c0000701a6bc75802d8717b4d8814748f406c102a69151d46f97006c4b40f04e923634b01d4b045347ca89b56132f081b001030b19609236341b00001c06ec3d362051e85e8051361380f5eb, 0x7d81c3a84200001d86041001246508b91c80301d00092f6364d4a194880160a6f58b7fa198360000380d9892660824bd8d935286522005829bd62dfe8660800000e0366240d35e3ac015611609372616a8c26d018175104, 0x749814fca094610962dfe16926e19ac10840005c8e4018108001892e04b645c828184980e8f85b40d9bb1609c60800001b01c068029890060049402001a0d81d0428e81314fca001a0023a00c098000820ea082c49258b8, 0x26e06c0000e034d78eb0057d01886e24b02e16c300f468031c0b8006bc758528a17d00380035e3ac0140701b01b7ad320cf09c5a2d30a57d00340001b01cd78eb01ead662406a4426eda01047e91010a4d03603a03400189, 0xb04b501404c0000140f824aee3d296d8219a0c0719773a85d164a4b7da30c610265b21620c82003a3b01b3928d900d7a07a08400003e0906c000022828e922d4a1b30400000701abd69924101d02e07c120f41b838d25c0f, 0xac3682c0000208ec2b0006bc7580d00d01c06c0f0427d01880b805496fb461a4404120a3b01db701304110421436a3d01549e68e3f03e0aac8e0185500001c032470aa0000d35e00a3d01b8cb1c636847dfa0525dd01ac9, 0x1c035af1d600ada0300580b729c9947e4502000f00001c0340d35e3ac0140d81e084fa00b8620aada03005818e16e53b6c25a1dc110320360000c0662152cc688c507c0f4399f20ee00003ba50e6000034050b600002837, 0x26ed92078e503c0001200e03407c3a839012035af1d600af8c9701d168159b249a1c97863d01b000035af1d600a06df181d26720a4980903c4babb830012001af1d67c603402bdd0c40792595c284428cc9011000f80f000, 0x496570a10662146643790107c2027094d54c5dc1b01b000035af1d601200c0dbe802e1880f24b1fa509f186f1680240035e3acfa03100e00ada02d8600b00780000901c0340d01f0480e43a8f4036079258fd1b806c000e3, 0x26e079b40600aa0382c0c75e04cc0e8170ee0c8112289c2535535f13a85d16d2c95b2dd81ece39223dec68770000743310a33381d142a69c21dc0001d2841083310a0df38703aa60aa002e4c2654a664210006bc759f181d, 0x1bc630325a20889687f00031c0282225b29da0c98938a103e8000cc42b03877000d78eb3e80c40340b8057c77200db6803c1803b86f18c0c968ad5a5a4c8f690d92f81c7206d8f406c0000501ad78eb3e80c4f8ee401b, 0xfa48e3fc97b70ddacd2c1267235968812ee1e83d00004492c02d9f907252500a251f1d03e800382e493301d1f16f80f00001a05c0ddeb6bc759f406201c06802b6803c1802c0770640883e92d0fe022dc008000022df808, 0x5e67a5802000006c040c37da92c06817bd6d78eb3e80c40240701a00a1e83310a95f1d41b2782ef2c0a69a3b60132398c725ad043d00003602061bed4960340bdeb6bc759f406201c0141902225b030932d1200b686101e, 0x120380681a6bc75802be802e1880ddeb01092df68c30f408096c7e8e60bc1f0370983684794d2ee0200001a3ac3459186505e00061deb818499688bb1b0b68612d65b20823d3411740800009b3660808910d6ec0dc62d82, 0x721d47a0e302f1e8820ea5e71f00dd7d92f260720080000201200e03407c7a0e30ea0e40480d00a05d25bed0e830c0d8dc1977ae4bc7e0d44b46140c136582bec8102e0001201f496fb41341940006c000566c97840b800, 0x6461964bc992c006c000050124123a2b24ae4a809144286368068191b8400940a98180a4c13336ea05c0000648a034000073060240001a00a022310142540482394428610482019bce310040000340140680e0120200f824, 0x5eedbc6e0651c04a24bad593258010000034020028092091eaf081756495ceb0da036180551347dabddb78490ca778700f492eb549416093206c0001a00a020048da2091eaf081756495ceb00d1b84a0548bdb320056a84e, 0x214ac92bb5e3ac06c21bed040099a02f01420bc289d70b605c000a12501384daa68ea37c7cbec05e0000a9de18e370418a12516656ad2d2003e4141c304c0000425756406c21bed034014049048f57840b90a3ac180848a4, 0x100900f8a514cec49500556406db42f74a806c002b204807c52a4b7da1d0618d219638e190174011f9e112d0360001201f14aec49514d4cc7500b8000340212bab202e294120dc0100000d00800a0248247abc205c36c74, 0x1007c5312a762bb52a050612da012c978fd23ed6086437260270870615de3a86628420d2f8e38d6081f29880400001d85c8cc0800002403e294530257624a87a0e37350c8280dc564da1f1bed18605d0047e7844b40b800, 0x14a299d883925401576b444a8141d330904080012af3154098180ac1060bd6a8668f44023e03baee0b24d84502e0001201fafa3603c83b0002a8560835a24ac1780017a13a4d49bb58098001040cb1e8128000482940d805, 0x22a3c4040051a83680d95c0124ac61c0c7b2080003ed496e64508cb8640b8690e31e205c040058f43aa3e1280365721b0b618607670bd91feb541000000e042ce81b0002940f82403605d25bed73205c0001b01005c1201f, 0x5840cc198000088d42600029a998ea0490000515943205c075003e38fcf0896820000fb5258cb8640b80b8057324545082003af785e928b320056a84e2000ec0080000e0108283b000081f6a4b1a438c65c3273228620017, 0x2e33010049186f8dc924b00b03014ad50960cecd32309d74c2e47a0ca26c5e80c0752814f80c00005e3d5e71363ac328001c8132402a60b8000038040dc130002b21c6fb63f48f2a0a75e0c932982f6c3d15691264260e9, 0x720285c902e7da92c040056124057890a0320949fc7e6924b4060007da92c0b80800a3c4690cb07e38c1739286400559014198080248c32b80308002c0762f6c384ea6d74c811ed0ca37da58010010c80a2b205cfb471808, 0x92c618edb920cc000010180f41003e02e31dc80a17240b925808658d2e48c801d2309a4372b9377c16513a2e6a019dcd0580014f1bc350b651e87e066002bc5762200b00004e0400800003e76000ec382000005c008c7, 0x292c0280c0580f81e8b90891e84d9a354c3081b049018000025900a533cb5049000005f6a4b02e4000603e7600801e8030582e42247a13668d530339600e93c09a95e1248901504000003806888124002789e93e15b83a, 0x31ab64ea58221ab5414c0c05cd304302c0882fc24a630304ae405e78e612d529a99c21ed000ae7ff7ac220008ef20d4384b0000c439a870920001906b50f7982200000a1301b47a2141b41902c00005c101d4b044356a829, 0x18ee4050bed4960155f83e61240473184564410850c38e91e8225e1088000030100881100025c870110000203a805c008c7720285c924b010014062c93e4310c6de4088afc1f1011cc610850c32840300000872405dc80a1, 0x2857add3043036284248000921382200000a4059902592f1fa47886b3e0800000118efb52581700ae40508200520302204909d5ad8490149a12ef593f214030000151544100cde718812c0000300561c248000407500b801, 0x7557e82100049605c04005038c402604c0008aedc5ac10d270260004960301004400231c0b80800a401648295aa3348682c4c6124850bf0997ae1304203a1be7082c000fb525ba6086104548db098000063ed49605c04005, 0x880b01e84c0840c8a10490444b4932d1185202468b91440800024b0180800082c07a10861866006ec0225eb95e9e2581a38e71e8968385a2308210002141981004402e02002c260840751586f62092a708147ba24450836, 0xc0400500a00005c009de0c4e41f6a4b0100140e3a05f2d88e080c000fb525817010014008c70180801f1016644282586704a1224bc7e9300b00e3a6740284e08b5002002f592d11cb46018c20580000600149605c02820, 0x204b0160000021880bbed018ac8ef3900e00512580507c110018021b4b00f008f004000825e18f40800000c028ac8008627da05c02be81de34d2a01587ac8c2403e08830c0502225b0316890040e3081ea930711e805000, 0x7d10f4698020000288500c028ac80b8013bc189c83ed4960143800209c0f56010011e0a401000028ac83124b5800da3a9200580000601456405c009de0c4e41f6a4b00a02809be60e00819083e08800af32c007a0b005000, 0x91f1f64cad5a5aa2c80028926065449c30040000b80500404df33210400080001700afa191a540040000b805002188062b20280288500264204df43234a80040000502e0040600a0cc42816014564189f680208804c0a83e, 0x8fd23e4c21b7d66958a2d91880649f970718a9844c03a2ea78160000249940a46220c104ef0db6c40300600000c0412300c000052312ed620e480500000205c02af03bc31c012575644052b309208144100258f42f494599, 0x8acb583e08400003810618bb53503e000dd6ccad1070000e0b9219008000047706e40e08c8018000008170100140100a4a8030820200591d02388a702180010002091d00b8121b442932814023188008054a819c12c97, 0x3b91ce3d47c1b0201944b02e89e16ccc01c2ade6202c00000800817010016310110289940900a4a8030160206c47786383f4540e1d5c0e03a1082401b0de030000121b4052312ea13c36c23da721029e7084800004191047, 0x81ebcc550ac106b442419925a0b0000170180b1ee80126e31cef00800abb62ea54332120b80dbb68120000105781200000c00205c02be85ee9502380002e31c289de01800402a57564024520181b611d798aa17e47417ad5, 0x6ba010000041bc010000045200e00000c004004040053bc31c1603809cec4532f708e099591c592f262d602c00031cef00c00205c028510581817981503020d750775800b00001718e144ef00c002014161377ba11cbc013, 0x7bc026cd05192f1fa4785b10d67c128000100140b82c72003000b61494008270040c0db00c0090ce0964c0040000082700502e0b1c80017ac031b0a575f2d8857813250db29b1028e91e84daa68ea37e454914b60e0024a2, 0x58d840280404a36804bd64ae06db60bf5a24ae39ad52014b4303905f20212500292f23c435ac436d76cf85717c16c48c5c7bf0dc1c01d30ea767e002000042cf03800001002817058e4000bd6018d852baf901092809818, 0x1dce8470001c4118965713d811800aec6bc16000004188064978fd23c4359f04a002cd084b7c0300008b0400100000102e0200280c058e41eb3614ae9297c80404adb0303622f000acd08486ceec2d80200005c06001, 0x451643982200005c008055e000850862010181b7b4405c04dd8ab20be4486d05b95e096de82c64e0f0153ef6ce36c1184747a08a2c873046001590aa08e12024be217e4b56884700001e090490015e024048000b9498848, 0x60000080502e008310a10b016dc902556404dffdc803a1551432d3a87b43b83233f2c01d2781dc0f1370250000190583c00000402817004188508580b6094ba2d61764b5ffdc803a15596a28054000010a10c40040ba3d, 0x20157ba540a0da15930909c098e2c979316b0020000042843100102e020028045e000c2205b06e150018000042843100102e02002af0046db02c01303016db7b40724088152d9188ec01e80304a4b4932d17543d83fdb8, 0x31cef005b5819c2cc6c0ac114561005aa0080000501005c008020c4284018c7454ec4530375ee951b4050564370020582243685202f15847639c7a16c15c4888f2ee24d944b754a004000021421880400318e299153b1, 0x6778638a676221402af706e006b20aa0ea2b08e88305eb56968570cc400ee02850270ebbd817563be59d974ae200020003bc31c533b110a0dc00805b72c252b9142fa4dc4c0ac8ff2416a8573e2a7ef8ba99fab6858803, 0x43e7b00300031cef001ac8015d88a606ebdc42802006ac89bb686c9638550ac8ff24041ad5a5a5443310a3daea63a9f1aee40477db9004000ef0c714cec442837002014018040ac5f48500861218c0180002030004000, 0x14231c528513bc015600085e61dc0a8170100000802102e000528a1564f75600c70a277800d5bac8014300aa15820d6886625b6a659def22200c0210b6d004cd690664ed9c2e83411135e2cadabf57c41b00800001867004, 0x2e01da2e80c2f034e3acafb520766f8f527800c16278630011b3cbc0ba0d13d4d79db3b14b804000778638050042845285101005c550830cc18176801ac804c0c3ab0820242cd9a0a013485da9006084002f35d40600b800, 0x158475768835ab4b4331000500848306300836c17be63b870d2b8224c615c2c845292008004af9669e0404b00440000080214231c5285100a778109060c60200b8aa106198562d50c0bb48ed5bac8026d59377ba3bdf3264, 0x4068020a1b720dc7a0d11b41000c90a1880c96c9920040000101a6bc758639de0020140200e7d01d47a056080064850c4064b64c900400031cef0054aeac8048dc0a22940200018e778008050042945085101005c300aa, 0x3da0584e80406231002000003590029de18e00acc5303a55ac5e3b106f4d968ad52044023a47d1924dc83804034299cd3680b40200730a08a0d66f2a60040023ac815120380012d2e05a0040001a23d00c80400031cef001, 0x14d881474008008008055e0b9c6481f0737ac8e88c280340190220000100100100a27c0f91d0ac28085040064084002575643880b00004812804000004006b2005b314c2b5af0a6cb605281f0480e4812e78e91f5595eb, 0x6082abbbb12051d23ea810456e411c75902199208536d0d780b00007225c0fdeb3db0d62d9d45aaad85632814042820032046000040165ceb60f6ad515823068032044000020020035900281613e084185770c60896c021, 0x5e0012b202107a401648c40523348f10d8ea0da57da92143689e00312a0607706069e084000010040140b0a55e018c4fa57142f59c80040a3174208b002e060179120712cc4002100001001001ac80140401604227c9b81f, 0x81442081703036c553dc17f6c16a9dc02e000028020020585289f4ae285eb3905e0012b20211220881e8518ba104580170b2068300ac0ae084000050040040b0a513e4006218223c088000050040040b0a513e95c50bd6, 0x7da92c028431b406c208bf1b61780180000359002802008058528a113ebc1eb25704205c1e900592088148cd21b1d41b4afb523689e00303008c128020000183e02500001dd702300000410d2900a0080b0a513e95c50bd6, 0x180814a02e00000db9b3000c288027da92d592c07ba30c02072a5232c7882e1de058000050527501b58221a01000001b736600156407a401649d45aa33486803564b01ee8c318488cd9803000006b203d200b56dcd98, 0x4202469be802c000013ed49600402d98b7218c0185102c070218412243bc0d0db0420fc690cb2b8088840e3864b54024361846083dc7f006001f6a4b1a432c198e38650d9ec81d044001f6a4ba5205c108210000186b021, 0x3bce4000d64ad74c1f6a4b00a4282593f186abcc21243a97ae1601c268cf59181a24c19c90822000fb525801ac80146910107612c800bc5aa0840000300492c028160c43c4808da02c000018024960040285164240409818, 0x424282593f186abc925eb0396989a168646e400d33d0ce49890821000006b256ba6000c013ed4960159090123210c61deb24808400003004fb525801ac80140b530ad60841132123210c61deb2480580000200605810862, 0xa4108504b1b51d09f81364608a94a810641a24a4833361b150db75e43040b00002c31c25802496fb48513f04236821deb18641001801ac80163e9842485dcea19e2004c11702200005863803004fb525801ac80169856b, 0x2c650c0d3a022600c00001ac80140124b7da00c5281f04834865b991c70c9594400e96e6f583b200b24148cd6675dc0100000492c008050060840b32120204c0c062a520250749ab700740180004205863803004fb525801, 0xa50c0d0db620e801000d08c2d40b47f92126a1e01d1896e022d6ba6c40a3edb001c5069aaa09c545d5080e0000400b016000d6d32b141badc80b0000040489501402318800d6400ac24808a120836a3a1d267a12dc8126, 0x17e4016a816000008028148c44a8090010076606d0410340806ddb903618cef52901a184075b008d1d9f3c8335803800010648038000020244a8019de01c2a825aef0060000112a006188ef3900034a40926502804631564, 0x40ac01800002a080100000a006b20028c40440a26525404801d98b723688901b0820680701618e2401f8d281d0c8840e37bc07437bd99c201053801000038028020291889501200200ecc0da08236edc81bac809db003d, 0xa1b4461b2c32c48ae872da4fa28c0fad9185236f71a903e0000a0118c4778639661a45ac1f10a0800c80f80000c06c0d800a304f80d8000055900b000006016c380e000006a8805000008008a503e4a8123b10d201000001, 0x3ac5e1f6be67bb630698c30cc0c8109394cc0780edbe234b0496b4903c0000140c5aa4b4615ee0420000100118e07c4a06901eac9d8bed19807c000050020380180218f188089664545a4690cb1424e46a81b1c70ca062d5, 0x2040940000126a0940000e02d188a1426b92664d48240000040700202c0780a0118c43700d02074d0c9c802d1561e17416b2008aca110a5de2fd68b4b25611639c3bb94088000020020380b09429e2483480f564b01c8064, 0x4030090130d20300000e02c0080180500207c0f462022051329150442849c8d5036e42062d557f436889625b428d6c8242d609a3f00cbe6c400600001c00812d0da22b0e8708052d1de41c8d57a7765a4e051409800025, 0xd2b4eea9991a018000050020385c0624ea7625dceb0cc019ee0231b6018000062740180000200a0041280c3bc188098181e0dbdb084a7ac1809c8d5037030ea2d5a1b446c1162800b68c10a303e07c0040a6a207c00001, 0x5a206895ba06971cc228b304e0001280201c05877ab21b634c9a3de032104f52cb33209800016004039c840c5aa06c6d8d3268d89ef0e318ce824c5f3048000073dc6c02fc0d80000a004128020183540dd0da22b0e8727d, 0x1634c61a660549ec6bc800500ac1480b00115cdcd820560000b0d35645e168d2d25a0a23f473052a0ef09b96500a8004235a80a4148000040580701f018778313901703bd59006010fb41210004cf71b001703642830134, 0x4e0a00d020190c41a584504e000a18090320a00000201c06c610d3900d89ef0c604e000061de0c407c1380b042ac80e0061f407c0000e6c2f740e0210420000080e0045e0eb1de0c4e405c100272021f681c564b01f33dd, 0x51802e54ad8fd1ccec02928608c7182a1909409782b04600003c2b056000313de02e34c1500001c36dee01b256b441480000404932811028090803900500686d820190c400db4b08a0a00000202499408814048401c816b, 0x4ca0480302420008c0d0db052080643dc0371cda590a16611403000002008070230c47785c0124ca0440a024200020a18a828838c150191a6b980e8410c8998b58ed8b608c0002502c004071de010049328140c4e405c027, 0x484d08001704c03000001008778a78ef04202c0580002c0380200100453c0d0181b6f99ee2575644284a1de01ae401481b0c11cd6a8b32004e40434b7da115d00080000100300600003801016018188ef0b872007c08814, 0x6c2129eb139086752c14001f260a56a759769f13f80ba1c814028008147cc0580004a0100081600453cef39017002005ab2018db07d060272dbd6a9d617e7a804b105e019c3249893821004800002011f68b83bc020a781c, 0x3a4e56ac0c2cc5ac618c263b7ba405f30df23c2780c0000163100b0000140a009000015328080000140880600001403005000010008020d203c17013496fb40f09000c000010040020140180604a020a79de1700240a8f0, 0x60180400e00401000809016058028c7120599151691a50c8b58a17bc8ac060420140340c840bc2068f90c400f1cd6c9a900600003afd00e0000844f01a000018010120080401600a0180580401c31d150a11210c9ef22b, 0x1b603c0000800a08006800006068040000020140180404600c000060024e4008000140240400701601806004048018000033bc030000030c40280000301400c0000901001c05806008004110a12720900500000a04803800, 0x19000c0000a018011c80030000080200e0140240680c01600c5980200000c8500300003c0500701c011ee0030000080b4730040000180701802802029004000068080200040100c6960040000f00e0300500403604000003, 0x802006010228010000188000400002002803]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9
private def subTree_s : CTree := (.leaf 11 11 2047 63 4515 71 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
