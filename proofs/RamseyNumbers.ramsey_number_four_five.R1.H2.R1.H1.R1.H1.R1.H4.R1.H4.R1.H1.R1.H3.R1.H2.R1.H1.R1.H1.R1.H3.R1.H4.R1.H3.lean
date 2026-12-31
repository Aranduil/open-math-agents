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
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true), (71, true), (127, false), (33, false), (101, true), (86, false)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 480904) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 1264416) = true := by decide
private def sub_pt_0 : List Nat := [0x3e14b0006e04b0005e04b0003e04b, 0x3e24b0007a14b0006e14b0005e14b, 0x70630007a24b0006e24b0005e24b, 0x4306300023063000130630000b063, 0x4506300025063000150630000d063, 0x51063000310630004906300019063, 0x640630004c0630001c06300061063, 0x76163000680630005806300038063, 0x1805938b1401728b1002d18b0007c163, 0x4d671000496710004d471000494710, 0x4da7100049a710004d871000498710, 0x4a07100049e710004dc7100049c710, 0x514810005e671000526710004e0710, 0x518810005d681000516810005d4810, 0x51c810005da8100051a810005d8810, 0x5e6810005e481000520810005dc810, 0x416910003969100051491000494910, 0x498910004189100051691000496910, 0x49c9100051a9100039a91000518910, 0x5e491000520910004a09100051c910, 0x5daa100051aa10004daa100049aa10, 0x5e6a10005e4a10005dea100051ea10, 0x5dcb100051cb10004dcb100049cb10, 0x5e0b1000520b10004e0b10004a0b10, 0x4dec10005e6b1000526b10005e4b10, 0x5e0c1000520c10004e0c10004a0c10, 0x4dcd10005e6c1000526c10005e4c10, 0x526d10005e4d10005dcd100051cd10, 0x5e6e1000526e10005e4e10005e6d10, 0x5ed210005e501000526f10005e4f10, 0x4d6618004566180059461800454618, 0x518618004d86180045861800516618, 0x59a618004da6180045a61800598618, 0x4606180059c618004dc6180045c618, 0x5ec61800526618005a0618004e0618, 0x594818005148180045481800354818, 0x5d68180051681800456818005d4818, 0x598818005188180045881800418818, 0x5da8180051a8180045a818005d8818, 0x5dc8180059c8180051c8180045c818, 0x514918005ec818004608180045e818, 0x596918005169180039691800594918, 0x59a9180051a9180059891800518918, 0x59e9180051e9180059c9180051c918, 0x4daa180045aa18005aa91800520918, 0x45ea18005daa180059aa180051aa18, 0x5eca18005e6a180059ea180051ea18, 0x520b18004e0b1800460b180045cb18, 0x45ec18005ecb18005e6b1800526b18, 0x4e0c1800460c180051ec18004dec18, 0x526c18005e0c18005a0c1800520c18, 0x4dcd180045cd18005ecc18005e6c18, 0x5e6d1800526d1800460d180051cd18, 0x5e6e1800526e180059ee180045ee18, 0x5e7018005ecf1800526f18005ece18, 0x4565200055452000454520005ed018, 0x5d85200055852000458520005d6520, 0x55c5200045c5200055a5200045a520, 0x566520005e05200056052000460520, 0x496720004567200049472000454720, 0x4d87200049872000458720004d6720, 0x4da7200049a7200045a72000558720, 0x4dc7200049c7200045c7200055a720, 0x560720004a0720004607200045e720, 0x416920005549200049492000566720, 0x558920004989200055692000496920, 0x55c9200049c9200055a9200049a920, 0x568920005a492000560920004a0920, 0x5daa200055aa200049aa200045aa20, 0x566a20005e4a200055ea200045ea20, 0x4a0b2000460b200055cb200045cb20, 0x5e6b2000566b20005e4b20004e0b20, 0x460c200055ec20004dec200045ec20, 0x5e0c2000560c20004e0c20004a0c20, 0x45cd20005e6c2000566c20005e4c20, 0x5e6d20005e4d2000460d200049cd20, 0x5e6e2000566e20005e4e200045ee20, 0x5946280055462800454628005e5020, 0x458628005d6628004d662800456628, 0x5d86280059862800558628004d8628, 0x45e6280045c628004da6280045a628, 0x5a062800560628004e062800460628, 0x5aa62800568628005e662800566628, 0x5548280051482800454828005ec628, 0x458828005d682800456828005d4828, 0x55a8280045a828005d882800558828, 0x55c8280051c8280045c828005da828, 0x560828004608280045e828005dc828, 0x45aa28005ec82800568828005e0828, 0x45ea28005daa280055aa280051aa28, 0x568a28005e6a2800566a280055ea28, 0x51cb280045cb28005eca28005aaa28, 0x560b2800460b28005dcb280055cb28, 0x568b28005e6b2800566b28005e0b28, 0x55ec280045ec28005ecb28005aab28, 0x5e0c2800560c2800520c2800460c28, 0x5aac2800568c28005e6c2800566c28, 0x5dcd280055cd280051cd280045cd28, 0x568d28005e6d2800566d2800460d28, 0x5aae2800568e28005e6e2800566e28, 0x5ab02800569028005e702800567028, 0x594730004d47300045473000569328, 0x45873000418730004d673000456730, 0x4da7300045a73000598730004d8730, 0x45e730004dc7300045c7300059a730, 0x566730005a0730004e073000460730, 0x55aa300051aa30004daa300045aa30, 0x59ea300045ea30005daa300059aa30, 0x5eca30005aaa30005e6a3000566a30, 0x59cb300051cb30004dcb300045cb30, 0x526b30005a0b30004e0b3000460b30, 0x45ec30005aab30005e6b3000566b30, 0x526c30005a0c30004e0c3000460c30, 0x5ecc30005aac30005e6c3000566c30, 0x59cd300051cd30004dcd300045cd30, 0x59ee300045ee3000526d30004e0d30, 0x5aae30005e6e3000566e3000526e30, 0x45aa3800569330005ab03000567030, 0x59aa380055aa38004daa380049aa38, 0x566a38005a4a380049ea380045ea38, 0x4dcb380049cb380045cb38005aaa38, 0x560b38004e0b38004a0b3800460b38, 0x45ec38005aab3800566b38005a4b38, 0x4a0c3800460c380055ec380049ec38, 0x5aac3800566c38005a4c38004e0c38, 0x460d38004dcd380049cd380045cd38, 0x45ee3800566d38005a4d38004e0d38, 0x5aaf38005aae3800566e38005a4e38, 0x59aa400051aa400045aa40005a5038, 0x55ea400051ea400045ea40005daa40, 0x45cb40005eca40005aaa4000568a40, 0x460b40005dcb400055cb400051cb40, 0x5aab4000568b40005e0b4000520b40, 0x520c4000460c400045ec40005ecb40, 0x5aac4000568c40005e0c40005a0c40, 0x568d400051cd400045cd40005ecc40, 0x568e400045ee40005ecd40005aad40, 0x569040005aaf40005ece40005aae40, 0x51aa480049aa48005ed040005ab040, 0x5a4a480059ea480055ea480055aa48, 0x51cb480049cb48005aaa4800568a48, 0x520b48004a0b480059cb480055cb48, 0x568b48005a4b48005a0b4800560b48, 0x59ec480055ec480051ec48005aab48, 0x5a4c48005a0c4800520c48004a0c48, 0x59cd480051cd48005aac4800568c48, 0x568e48005a4e4800568d48005a4d48, 0x5a5048005aaf4800568f48005aae48, 0x5e4d50005a4d500056934800569048, 0x5aad5000568d50005e6d5000566d50, 0x5e6f5000566f50005a4f50005ecd50, 0x5ed250005ecf50005aaf5000568f50, 0x526e58005e4e58005a4e5800569350, 0x5aae5800568e58005e6e5800566e58, 0x527058005e5058005a5058005ece58, 0x5ab05800569058005e705800567058, 0x5a4f6000569358005ed258005ed058, 0x5e6f6000566f6000526f60005e4f60, 0x5a5060005ecf60005aaf6000568f60, 0x5e70600056706000527060005e5060, 0x5ed260005ed060005ab06000569060, 0x526e68005e4e68005a4e6800569360, 0x5aae6800568e68005e6e6800566e68, 0x527068005e5068005a5068005ece68, 0x5ab06800569068005e706800567068, 0x5e4f70005a4f7000569368005ed268, 0x5aaf7000568f70005e6f7000526f70, 0x569378005ed27800569370005ed270, 0xb1062010a90620100569380005ed280, 0xb4e22010aca22010b1882010a946201, 0xa1ca3010bd083010bd622010b522201, 0xbd4e3010bd0e3010a48a30109c8a301, 0xb4d04010bd0c4010a20c4010920c401, 0x9c906010b50e5010ba4e5010b510401, 0xb5107010ba507010ac906010a490601, 0x5a883110bd629010bd229010b4e2901, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x728a3110628a31105a8a31107b48311, 0x7aca31106aca311062ca3110828a311, 0x62d43110838a3110730a31106b0a311, 0xab94311083943110ab143110aad4311, 0xab563110ab1631106b163110ac14311, 0xabda3110ab983110ab583110abd6311, 0x628c41105a8c4110ac1e3110ac1c311, 0x6acc411062cc4110828c4110728c411, 0x62d44110838c4110730c41106b0c411, 0x83944110b314411073144110b2d4411, 0xb31641106b164110b4144110b394411, 0xb3984110b3584110b3d64110b356411, 0x73145110b2d4511062d45110b41c411, 0xb4145110b394511083945110b314511, 0xb35651107b565110b31651106b16511, 0x62d46110b3985110b3585110b3d6511, 0x83946110ab14611073146110aad4611, 0xab1661106b166110ac146110ab94611, 0xab986110ab586110ab5661107b56611, 0x73144190bad441909ad4419062d4419, 0xa39441909b944190839441909b14419, 0x6b164190a41441909c144190bb94419, 0x9b9841907b564190a31641909b16419, 0x5a8e51909c1c4190bb984190a398419, 0x62ce5190828e5190728e5190628e519, 0x730e51906b0e51907ace51906ace519, 0x92d4519062d4519083ce5190838e519, 0x9394519083945190931451907314519, 0x93565190931651906b1651909414519, 0x93da5190939851909358519093d6519, 0xa2d4719062d47190941e5190941c519, 0xab14719073147190bad47190aad4719, 0xab947190a394719083947190bb14719, 0x6b167190bc147190ac147190bb94719, 0xa35671907b567190bb167190ab16719, 0xabd67190a3d67190bb567190ab56719, 0xa3987190bb587190ab587190bbd6719, 0xbc1c7190ac1c7190bb987190ab98719, 0x72906210629062105a906210ac1e719, 0x7ad062106ad0621062d062108290621, 0x62d4621083906210731062106b10621, 0xa314621073146210bad46210a2d4621, 0xa31662106b166210a39462108394621, 0xa3986210a3586210bb5662107b56621, 0x9ad4821062d48210a41c6210bb98621, 0xb31482109b14821073148210b2d4821, 0x9c148210b39482109b9482108394821, 0x9b1682106b168210b5148210b414821, 0xa35682109b568210b3168210a316821, 0xb35882109b5882109bd68210b356821, 0xb5188210b3988210a39882109b98821, 0x629272905a927290b41e8210b41c821, 0x6ad2729062d27290829272907292729, 0x83927290731272906b1272907ad2729, 0xa314729073147290b2d4729062d4729, 0x6b167290a394729083947290b314729, 0xa35672907b567290b3167290a316729, 0xb41c7290b5187290b3987290a398729, 0x731492909ad4929062d49290a41e729, 0x9c1492909b949290839492909b14929, 0x9b9892909b5892909b1692906b16929, 0x72928310629283105a9283109c1c929, 0x6b1283106ad2831062d283108292831, 0x7314831092d4831062d483107312831, 0x9414831093948310839483109314831, 0x93d6831093568310931683106b16831, 0x62d49310941c8310939883109358831, 0x83949310bb14931073149310bad4931, 0xbb1693106b169310bc149310bb94931, 0xbb989310bb589310bbd693107b56931, 0x72928390629283905a928390bc1c931, 0x6b1283906ad2839062d283908292839, 0xa2d4839062d483907b5283907312839, 0xab14839073148390b2d48390aad4839, 0xb4148390ab948390a39483908394839, 0xb3168390ab168390a31683906b16839, 0xab988390a3988390ab5683907b56839, 0xbad4939062d49390ac1c8390b398839, 0xbb94939083949390bb1493907314939, 0xbb5693907b569390bb169390bc14939, 0xbc1e9390bc1c9390bb989390bb58939, 0x9b149410731494109ad4941062d4941, 0x9b5694109b1694109c1494109b94941, 0x4108209bda94109b5894109bd6941, 0x69082000610820005908200049082, 0x540820004c0820006b8820004b882, 0x6d88200065082000648820005c082, 0x5a102000521020004a10200042102, 0x5b9020004b9020006a10200062102, 0x541020004c1020006b90200063902, 0x6d10200065102000649020005c102, 0x532020004b202000432020006d902, 0x4ba020006b202000632020005b202, 0x4c2020006ba0200063a020005ba02, 0x6520200064a020005c20200054202, 0x6bb020004bb020006da020006d202, 0x64b020005c302000543020004c302, 0x4c3820006db020006d30200065302, 0x6d38200064b820005c38200054382, 0x5190a0004990a0004190a0006db82, 0x6390a0006990a0006190a0005990a, 0x6490a0005c10a0005410a0004c10a, 0x4298a0006d90a0006d10a0006510a, 0x6298a0005a98a0005298a0004a98a, 0x5c18a0005418a0004c18a0006a98a, 0x6d98a0006d18a0006518a0006498a, 0x64a8a0005c28a0005428a0004c28a, 0x5438a0004c38a0006da8a0006528a, 0x4b9920006d38a0006538a0005c38a, 0x4c1920006b992000639920005b992, 0x65192000649920005c19200054192, 0x63a120005ba120006d9920006d192, 0x652120005c212000542120004c212, 0x543920004c3920006da120006d212, 0x6d3920006539200064b920005c392, 0x64a9a0005429a0004c29a0006db92, 0x4c39a0006da9a0006d29a0006529a, 0x6539a00064b9a0005c39a0005439a, 0x5c322000543220006db9a0006d39a, 0x4c3a20006db220006d32200065322, 0x653a200064ba20005c3a2000543a2, 0x63b2a0005bb2a0006dba20006d3a2, 0x64b2a0005c32a0005432a0004c32a, 0x4c3aa0006db2a0006d32a0006532a, 0x6dbaa000653aa00064baa0005c3aa, 0x64bb20005c3b2000543b20004c3b2, 0x40006dbb20006d3b2000653b2, 0x3c00000034000000240000000c, 0xdf400000de40000006400000054, 0xe5c00000e3c00000e2400000e0c, 0xf1c00000f0400000ef400000e64, 0xf7c00000f6400000f4c00000f34, 0xfcc00000fbc00000fac00000f9c, 0xff400000fec00000fdc00000fd4, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10740000105c000010540000104c, 0x10a4000010940000108c00001084, 0x10c4000010bc000010b4000010ac, 0x1104000010e4000010dc000010d4, 0x11240000111c000011140000110c, 0x114c0000113c000011340000112c, 0x122c000012240000121c00001214, 0x124c000012440000123c00001234, 0x1274000012640000125c00001254, 0x133c000013340000132c00001324, 0x136c0000135c000013540000134c, 0x23d0000031d000000ee0000015d, 0x2b60000032d0000010e000003fe]
private def sub_c_0_0 : List Nat := [0x1456624c598d3140051598931662800a2b3126200083d1ee908008ab1ee900008f547d3047b00147629d1e8f40023c47a8f69ca3c0009532a25529e95a00254cac95aa7654800a3b1428f51f0013e130d1e00140628d1d, 0x9a331c00516a34a9d5380098f45a8ccd098e00263cc498b33e6380098f45e8acce98e00262cc498f3366380098f45e8accc98e0028cd1699731c004c5a2f32a62800a3131a62cc998a0028c4c698b32262800a3131663cc6, 0xaa28daaa0660cc002a85533823c51d0c547a0ecca0001e28b2a95520003c516550aa0002a75541e03c0009c00326480057eaf918cc80001428cabe57c0002851957eafc004c754eaa82805000146a8b2aa55400263aa7, 0xa333666580099745662cd899600265d1798935e6580099731a8c4d699600265cc6a313566580099745e624d499600262d1599734e65800a3345a694cb000aed53aaa07e0fc00050066aed5d80056c5dcbb8000a00cd5b2b6, 0x548a90002b198eaf48790f00094a8cabd57a0015f2bf4a4948004cc996ab6670009974726fccb000ac666ccb9bd32c002b1997376668009980fe65cdc9960001fd1c562ac40003f99736e66000996a9e63cda99600265d16, 0x54a0002010f569340002b811622c0003fa3844087ab8576a9019832572ad4458a355f33c002a9a36aa0190320000fe8e040570ae0002bb554aa020040000a8d5f2bf220440000b2a34a8d51800548afd5e8b216400087878, 0x1c23840008b9ad35e6c08b000a915d8a39b00001903355f35c004d09a333a694d31173526a8249ac0028c2b698aa955d824048000192ac9aa0028e03f575350002b83af34c0010f220ad669000546a94764d10002ca8d2a5, 0x8f34826447a1c23c26ccda29b36e6e4dd9a809104cde7c478470800064ade6f000a36ae0d44dd0002c819ab09b8001532a411936c002b654c534a680021e1e1532a600044159cda000ac6639059b200158ccd1e03c0002b6, 0x9f1156294534c0378004e08f10760f4554e71e62ca724b116a92000a36a8c80d230014669151900146262954a440026fd166cd4640051898c4f28b000989460714df000ad89d93b00138290d1da3d074bbcce11733e3c273, 0x890869403f183279e93000550a8c1903fa3946d52ab80662ca65ccc548a99549105633828ed1e8a7141304552d8ab06fc7883a9ce3cc1e0c45415d1a83ae525582b255a2306108f068acd6011ea4a00262518546a946f8de, 0xa520026251798a0cd5d90f080a9551ccb998441532b898ca928ab4713afbe8ed1e8a7141300bd6863bd8ad263cb49df8c2b434289a788c146ad07612b55aacc1152800145e629e542efc69380057746e8ed1e8a714130447, 0x8b300922d29000a8d5f2bb56d3168acc6a2f462624c7562a941903fa38d1c4ebefa3b47a29c504c1154b62ac15a2146f956a511e00600d0210760f21719e9cdf8c7934a3f8fc38165e39c8596675af4e2ca6b50b0ee13266, 0x1bf4a5a3b300f450cad0e76c94a4004c757aa8e62d1598d45d532a4a31311528320a00cd5f2bf9c0040062172a94768f4538a09822a96c55837e3c41d4e68c00688513a33df23f115a6947f1f8794e059787a1ce59a94bad, 0x98d461532a46f6d88710e326c1ea16c9192aa121680054aa8e62d1554ca92624c6a313800651da3d14229a608aa37e92d297de5684eb476601e87113c6c637c002a354aa99524c698b462624e00185528ed1e8a714130455, 0x85d0a9fe05c06e41c710d91b0b962fbce86e39c86132384f618604709c13c2230704128d21a5a4cf2d694a7640e8fa0aa070014122f52900146262d1598d45e620df1bcfbcad20c13afada3b303323be16c2d00131152aa3, 0x66aed552a407f4728c4c457ea8d58ab898ea9d5487857aaf92904085a37c6f51da3d14281260461154b616d5585415d1a83ae524d9ab0564ab4460a311e0d159ab468e2144e8bd68666477ac062a0a013c192564aa0e402, 0x8050ba1505c20e36172c3726449a4590c47c698e1089806c296184747c00263aa757caa41fd1c98af618604e09ef4e5f21747c0028c4c585a53a8ea07a3d14d03800064a94594cb998a988810f98b45663517a36aa266850, 0x997331532bb548aa48810f08131a62d15a2f31154050066aaa63ab157ea8e8dab840e37c6f14e2a34762ad1e4625b0a8453558ae8d41d72926cd582b255a2305188f068acd5a34710a2745eb431deb018a8288324ac9541c, 0x21700c0881319e4b06a93164604c0003298b460aa3ad8070b5b115265949e934030014628bcc62726659642d00014019aa957cafd5ecc75621e15541c8050a824a4591691083b0758817201800a30ad95f03207f471528b2, 0x2c00263abd064a99524c5a2b4628bcc45594768f4504609804e8bd0261ea9434385c3be9395462a0580c92119e355918e51eccbc0980098c0c95f4c5548af68c2bf54731d58d15988275f20ae5582b45e8856c839c8c90c, 0x56ca955f2bf07f470282b8a36a90198b268ecc0529542ad2564a15548aaea011a8178ac00c80054aa99524c5a30aed5b23e40e37c6f51da3d141304552d85b409b470f4059981542ad0b80980098d3168c4c428656873b64, 0x57aafc1cace06e0a013c196774a02300600a8f6950000a0ae263ab17aa719b63d420f4a0004c5a30aed5b2a5546af95f83fa38ae28dabd16414019aa42a855a4ac942aa38d22aba62a6a052ab08042f20180057b3168c2bb, 0x55531d53aa957aafd5f03254932e660de806cb1b136414af008610b79740681260a3d4aa0e40206eb382404967722e94c8aa0a9c9230ada131695652b4a62d8b2b3e2ca00285481a560015daaaa36aa266aa79973315f2a9, 0x72b381b8276764a5b7317118d24002aa576a908810f54b32e662be55294820050066afd51cc7562c55b141c854d241b8a35c6b395a2b51d80e156c341b1478214268230089510c21641e45b49000a8d5883fa3814019abb, 0x54aa8caa1561c72540c80098d456624c5a300fe8e2bd57ea8e63ab147c81c6f8de0264d80b01910a2745eb6423300e16b622a45958ab494c0f2c85bc073e8c88410786204c002bb55533553ccb998ac5522a662acb1b1349, 0x576aaa8daa81dec54ccb622a459483b9f15c43085c3a852f2d3e284a0215e5251e580a081b8288c70893840300132e664cd54eaa81fd1c98eac5542be552cec13ae359c1602bbcb85e42c353c0860108b280098b4615dab6, 0x576aaa8daa86c4d905710c2170ea14bcb4f8a128085794947971a8206e0a231c224e100c0051598d45e624c5a30059a388513a2f5a19991dec55b23622a4065a4c03692002634c4a2f3168c2bd548afd51cc75620fe8e2a7, 0x36a42d623cb86c18d0627c80cdf61d236a58002635159893168c2b157b31c87878a37335542a75540599808513a2f5b242d232d88a932c2cb00dcf907090911672ef05009c2c05783f00c002bd548afd51cc75620fe8e2a7, 0x48aaea47c9235075ca493e560ac95688c1462ec1c2b3569066132e40af4b1b788636ab21b605a1c04822dbdc2ce1505b90559ef1c4908600010262515a2f31a63ab107f471542aa98a1401990f57aad08c9346d90283d999, 0x590db02e12023d15de38b40a42496d52d00014019abe57f2564a40248b4b0002be57f46d5283316532e662a6576a915491021e10153ab898caa28c4c40a0ad9554c75620fe8e4c5a2b1e89b0de806550ab01992b250aaa85, 0x8131158cc6a2aaed5510f2a85580cd2c92b2520e42a2aa60d42aba55923e491a83ae5249f0a4560ac956d0111828c1c003566ad296919264db21b07b4f8b121d0374d2df69680098caa95883fa38aa262d155c8dbc429b5, 0xa00cd51ab154931d53abd57ef020110c2162b82448b85291a9800054b32e662bb554aa67c51e2d540681aada5d33c1b2ce0720e21a52f00140682420a5c00262d1856c0fe8e032a36ae152abe0662ca65ccc54ca9154910, 0x554a9d5eaa421e1e263ab11bc37d03a3e0271e89b01669221a96b3010a2745eb6485a465b11526594be9802804e0dd9dc1f8380e54252a852104572ef73e41c09800576aaa63aa757caa5b22e359c0e69804108400e98000, 0x1ded24004c498d3168c0e0272549b123e00145663517988af5522be98b31d58abf5471ea8ed1e8a08c2158960fc37df1bef3323bc550a9418d988390801081c004c57defad060df00131a8acc498b4628daa899b32e662bb, 0x98b4569904508d1ea7024d4968da11d1e84418e0e00750841a2f48b6c4a150648f7de25a9980057b0a60da36a64001522bd98b4555d833064af85509613324d578a9a620026351769237cccd300013168bcc47de831f5b62, 0x57f3168aa845070622f45fa02a0942c4f91e8c44b3e3a6a00154abe54f31d542aa548afc198b254746e6290f080aec228468f538211d1e84418e0e00719c419583622028315a3ef43b4d0002a957ca9e63abd550aa95faa3, 0x99aa9d5f19905009dea41f1494069a00057caa663aa757aafc28033576aa81fd1c9891ea70046086116995338754d11ed358390081bb6278e4669b533000af95fcc754e43c3c2bda03479188419f4bc67da368454d8002be, 0x550aaa62d150640cc592b854746c878405760fe8e4cb998a946f47a9c05391f016026e7e99b9b1de0a1b10924180ddf7c1c12c26557ab03504055d2b443b06e49c9242825c66424572ab4b5080a68c5a99800a2f31a8daa8, 0x47c05809b4933237c4b5338392564a0630c2a1522c1973747823501840d24002bb0662c951d1b54843c20531132e7dcdab0a644044c2b4a660028c4c5a2aaf95fc7a29d380098dea66d244b53192b25122b490014628bcc4, 0x640cc592a3a3643c202bb07f47265ccc56d1ea7019929c37877b621240a009d3012c058ab531132d25cfaaf5604055a21d92724a99097198ae5568802d74d18b3490014628bcc698b455542a7554afd5f2a91bd1ea7014e, 0xa030829a80098b4555283fa380c95c11012d2564a155306ae9561d712eaca9a000a3145662cc6a2f3128daa8576aa8098de8f5380a753012c664778286c40dda4c1c92b2522da858af0652b349000aa26251898d45e8acc5, 0xa31455522be55331d5384022043e8d83207f47152ab857ea8e62b4902637a3d4e029d4c04b23ea692564a28548b249cd89808c1155a2b520225d0daac5754d68f16c83309a7d4fba6c6f4833f36c48329b8009f69969b000, 0x8c10c229a82034d55a51e43a58e49c9260e25c6628549a8d95caad9230a22d0802949618a4598fa6d4e61066c4db01b9296dc9812cc506ec5907b3a86ec00262d18576ad8098de8f5380a701647d4c1a4d372ad4cda4800, 0x146ad04cae52164d1e943b13a32c342d7a700022f507a6e00262d150640cc592be55331d53d1b21e1003c2bd07f47265ccc570ada8d4c654cafd51abb554ac68c517988d24098de02c8fa980962ad4c41c89973ee6d57ab0, 0x57aafc3c2aaa1d4428f42619c4a62b2539071691b23d60f4e94543b1961a0942c3a760023846f4af4e8004c6a31310a18e75cb4e40051598d3117253810a6d56136c2334e0002a457610087aa798eac41fd1c98b45555069, 0x988d24098de6ec538a8d1d8ab479191502da5b2282ba55940a871a83ae525582b255a2306708f06833559c928330983f0630c416a00510a0d4dc54c01a714ec71376000a928acc6a7233a4907ea3d09a9c53ba76001522b1, 0xc618a0e4622a29811f53012d4d24aa8548b249cd89808aad15ad3520225d0dd1e558aea1316c9f50869b1bd20cfcdb120ca7600262abb56caf55f83fa380ca8daa55702ca65ccc54ca90884c6a2aaa954aa80a00cd5f518, 0x1bd4d68f14f83f4c13023012d4b29e80055531d53850066aed5b2be57f3168ab760263783084583918a0315148b4c24a896a78001552a8552aed5b51557ca9263aa708044087d1b0640fe8e2a5570afd51cc56ecd24098de, 0x98ea9c87ccd5620d1720488ac94e422037eae407bd3e00131d5eabf4608ca0fcf8a7a0015ecc70a00cd5f53b6ecd2409d3ca6b4f68f41fa04981185068054dc54d3c0000c819aa457643c882bd98f3168aaaf146ad556013, 0xa76dd9a48131bd4f5ff8a992825a981518394f81bd3e000af55f4c6a2b3168c2a507f4728dab80662c8882bb54931d58abf54604c6f0aa1532521a0960fd47a9841f29d154a82ba35075d582b21474f8839080174f8002a9, 0xa7af88a714fa3add800050066aed5b2bd5493168a8131bd072031511554c04b49392b24942d3f000aa553aaa0a00cd5dab657d3168ad3c08cdd8098dea7c1860e4062a22a69849412d4f8002a957d3168aab6576aaa9e046, 0x12c0de4ac94a5916d42c198ae95a9d800a30ad82803398b31a8aabb5540fe8e4c7562378a715185d072010960fc0ddb63ce20f4ec002be0660c95daa422043d54aa75553168c3496ed4ee9e046a7cab1578a356a0da9f861, 0x69200262d155540c8198b254746c878405760fe8e2be552af55fd306c425a9889906eabd5810156887649897572201ea04600a0191ed3c00131a6251754f3355451b98b4555daaa692dd814027a7a3bccc8131bd4ee98362, 0x4180ddf7c1c8014c6933766ec0012904098b45e073ff420795f8b7600131a8bcc455133553cc5a30aed5b03fa3946d52ab80662ca65ccc69204c6f3763323bc14027a7b4ee9e14e2a34762ad1e2a10655d1a8292ac1568cd, 0xa2aafd51c7aa3b47a282608aa8c2814ca832dd823045a0d4dd428cc152f8c4b491a11498834594af1ae8537600133265aa354a10262d1555a3b18b37c125498004c757a948204c5576aa8280338f54768f4504609826540e, 0x2637a6534926d4763d51e0f514281260461154d996c574ab0a83760c61881441ca0837e0050612c5584cd3702804615b4650a3303d89217c2f45449155ad2803a843f05da2d3a835a94cabbcf3f00015eaa998ea9d5f4c5, 0x272664de2582cc95e823067511ac15b76000a8c2010f548aec59033a36a94762b4146ac0f5176692e6da480054aaf55f8782ec8f58134900131c192aa55346d5405056caec19cc6a2aaf5524cb99945d52aa698b4601fd1c, 0x6ec0015eaa4154261f1d3b00131d5e83254ca8c2010f550aa55f050066ad95d83fa3946a8c51798cae15287899aa9c762b426d1ea8ed1e8a09822a9b3574540b62ac4614089c06a50a2a6013e33048744bab9100d2588459, 0xd6c429e00057aa9a8e03fa30a9487840576a90198b2a2b31a8bcc4a3731663ab157ea8e8d2a85544da3d51da3d14130455366ae8a82303f004c762b4146ac1bb53b9262583f0df7c6fbccc8ef3d4831b310721002d8806b, 0x998ae09b47aa3b47a282608aa6cd5d1502d8ab1185023f004dbb2ad1981fe49b7600145662d3c12d2424980092924e4828492000263517988af5524c598eac55faa3550aaa8d0df7c6fbccc8ef154831b31072114a405a73, 0x8b2960b33067500b015c6a40e0028acc6a2f3115eaa498a948204c7562afd51aa85552404b07e1bef8df79991de2a90636681c41c8452901724c35c94000aa55f2bfa341191e31092600263abd064a9a8e03f54b462634cb, 0x64a9a8e03f98caa55f4cb99814019d18a2f3115b10f080afd51cc7562a943c51b551335539368f54768f4504c1154d9aba2a05b156230a044e03d0131bc81dbb4940d4a14660a955b49a010ec1c03bcc12b47374ec83105, 0x77f1e4551084e51662d25840e0028c4c7064a966351557aa915f4c554c0fe8e01326d4763d51e8a1409302308aa6ccb62ba55854103c780180360ec1e4e62583f4797c6fbd395051542a50f45aa0e6b529bd1018001522bd, 0x932e4101d3c0009612bc84a6e0029bd06928001522bb08043c51ab41844816037600145e624c756214019d04182b007792020b0008280098b456634c757aa915faa30fc25a983639c11e28ec7aa3d1420ea604609ce2ac1e, 0xa2b3155fabd552aec2010fa2f311520a356823c1a50246547a4809620adda0e0cd84d251320c14e6b0077d3e19d4f8002bf57a8ca9bc8c8cf1b29e25e4a7005ffc6846d4f8002bf546ac487c598cf1b2381084ba9792992f, 0x580f388ca0ca835040010f98ea9d723930915022b45a4a75040041c8549a6a000098eac55faa320e42005ad0000a968aaa4a3145e624cd54f47a0c8de8b319d2ea5e2d29de5dc7418830d392c08e238077ad065c0bc17800, 0x40e538a8d25a3b1ea2ad1e4645b0a8450558ae8d41d7292ac1592ad1180d047ab3a7d06466c1c8042aa9b82f5a15048f36c5801ec17800a36ae059033576a9e63aa454c0fe8e4c498ab902441c350ac051c564a7168619bf, 0x6533e80d1e05e030098de4608c63d4fa9c053a9809755f4fa0ca739f75040003254a335428cc86aab0b653e0013168c2bb56cafc1903fa3946d52ab816532e662a65524402803357aa9158cc6a2a030fc0131bd2404b07e, 0x21e100192a65713195251522133e80d1ea040bc061f8026378460a35694fa0cc9240f494a7aac04423d5990520a00019033164af95c51b07f47262d1854aabd580a912e6a1f1aba29c5422ad42000af663abe57f3168c033, 0xf058d03d3b7c65581cc5c6048fa2e00099aaf6639e9476ffea180098b4615294e2a1156a0800552a9280d02a080bc060131bd33ea0d4220b4f81a207a5924867105000af55205006733c17813a84414550ce804414002bb, 0x570a955190f080aed5b03257b31d5fabe5480fe8e2a85534681780c3f004c6f50120aab4a49951d8ae9562b415258d5bd4140f511182310851ea7053012e2615cc921001a942b0b20a0002803380550e2e544000ad95daaa, 0x9973301780c02637851aaf8a48c918c7a007380b553055a25e67c520000c95d8b206746d5c2be5480fe8e2a855346851ab0350abd03cf88a400a70042a6025c4c2b992420035285617148002be57f4c522c95a8a00265ccc, 0x568ad4761015613251f53012e2655641c8552569a2724c6a15cfd468a4002a34f89f510a0cc26a6d518002bd57ea955f2524645b001c238833e51a3ba4e73eea30009f13e67c800a0310620800576a901983257aaf95faa5, 0x99e58e2e2ada866555bc520013168c05006644087abb56d32e6603254a0bc061f802637882d1f9c053a98207a8b14a01099a84ad667963a88ab55b99520a0002011021ea9551d1b0662c95d83220a0bc060131bc05903c52, 0x98c04c6f00c20a54503cc9a600be4aa859242615a10156023040d454e48ee9fbdc3334fc002bb56caa15525298c378a8a3e2cec0438854776c20251b5614eec0003322043d5dab69973315283240f32698545132abc4bab5, 0x5684055808c56a86d5d1d756751600d341023b01c3bb8b647a9f8975581eccc9b57fe8cea10580af065e59bd418df5f68bc2d8d1220a3468800087878548bb5600bca840015b2bb08043e8daa31640cd532a457b31c28517, 0x566eee2d91e688f51843624661602ba0c84cf2ce93f32d9105b6a3468800154ab1220ad95d840a36a8c5903354d4568bcc698eaa153aaa07f4715c4c521ea915283257c04c6f00c20a54503cc9a600bcfc45292aa1649098, 0x55ac08caa3b56ee6cf4ab7000ad95d84021ea8e8daa90662c8192a454cac663aa854eaaa6283fa38ae15291057c04c178de018414a8a079934c2a29f880314a4ad3450b24840898568ad47610112e0e10dab0558ae8461d7, 0x8a4479845420f6404002a854eaa95f2a90b015c2150f6db4422900098eaf55fd4592b4d142b9f83309939a649f71067d24b465111b68005540cc8810f576ad9524cb9981e152abd98e0ca668992ac0e55789756b33cb1898, 0x57cafca7151a3b15518905000aed5b04021ea9551d1b5520cc5903fa38a91532b8220ac66351505e030fc0131bc414a881640f3251f530a8ad115bc95a694fd42b9f9242044c2b456a3b080838436eed582ba8b6230ebab3, 0x8743b0002b157b31c8790b496e0dc1800a2f3195f11098eac4cc9b57368d220b72217148002a957caa153aaa0841602bc206daeec004c655331d53abe57eae1841b561413426441a3c8c60ccfa37b3eda200098b4615dab6, 0x98ea9e7c30b834105a4c1f568001532a408044087aa55460c95c2be55331d53abd57e0fe8e4c51bc8f80b495a68a15cfc9291e2044c2b456a3b04b838436ab15d1d7688109dd841840db67c2328a4f1d06383a8d0daa027c, 0x662c95c51b07f4708810f576ad9524cb998afd5ecc72020bc061f80263780b207a603b04c956072abd5839f12e6a15cab599e200b189855b24942ab44648c614a4b1d80015f2bf54a8c4b55018411060fc404c88c40051a, 0xe90ec65b4a6343ac7fb411d600158cc754f31a8a90b098b097288529e0015f033064aed5211021f3168c02f01804c6f0a9558abc51ab5568538a7d1d14600103d30a8aad00002f01804c6f10540f4c0765451d800155032, 0x8ab0095d51e2d86a0eb949558ac1592ad11e2329f0ce068ace494260fc53c759195c6b003d88c000aed542aa5620fe8e4c5a2a26475ae56de1d094c3b7a432c9409d6343ac0051598d461542aa56d33558ccb998214a1ac2, 0x55e0015fabd47a8f40051a620ab4002a95501a8eb8005482604c00056caecb19630014701fab935000262d18576ad82803fa3946d52ab80640cc594cb998a99522a9221312635151d828e0082f0187e0098de29c546a0d1d, 0x3aea164ac5c55e66559bff8348f5598002ac665ffd3347b1652c1664aeac1d402b3f71ae351bc5660015c1bc3780028d9fb3f600153ccd0560ac0007860cac0002a52cc598002b6576558ab00098d45ccc999000f5156a3d, 0x9b02667d4d09a525691a1b50b3520cc269f74d8de91f7e6d89062b30013150620c000a8c8f91f000ae0de9bd000aec4c899000a94b62b40003780608ca608f809a0702c28c7610105e7e04b9a89a534c401639b02626e492, 0xac66390b216002674195741605da3429f1058800057c8d11a000554aa02c0580009cd1e2ba60c001293ba5740015fabe4788f0000330a10095c800a030827c42183e9cd5a8001bc0304653002681c17d1e5673566bab4, 0x5e0015296a2d4001552bb0720e4004015732569a285924262684d29a348c4ba1b9b935269b066213ee7cc264c910485a4b689111a48bc696c1800032696d2c002a41782f00051598c215a4800220dc9a200098eaf525a4b, 0xa2e7d451800a2e7f04600098eaf51802f0013128b8fa0260006f0130180be64d2540e0300010105e030fc0131bc3b05188c40e8fa982b3a030820c2b560c2641ca849af372490979baa14661a89a53384045c2d4abe0f9bc, 0x16c2d8002bf47e7d4002a52d25a4000960fcf8db18aa1524229bc5934400151abf210420002be1522a4002a457a2a855000a2b3183f07e0014566289612c00262a2320200262a1e1f40028acc513a274004c6a2e68876000, 0x43d488fc26305b0a96903943c00153ccd05a0b4004678b2f8c841f56c6c61f551616c12cfc1fc3c629df5b9d2a6878002b657654ca980057c29c5380099a78cf1800a342c96e1fc00133265b3f3f000154abe09612c002a4, 0x993489184594b11691fab9854911319f846000263abd48891000039508b48fc02d47e0023d51f05e9828ed1e50a88e132b905c0e569230000aa28d82e05c0015fabe48a88c000de569354d1272a0f42695a578ce978b4c68, 0x8f29ca815058aaad26a82f01803c4600d14749664cca0263b06f36402c2747d101344879183e309288e2ca588b491122cdfa2cd8c808005a47e016a45000aa55f0490920027047aa3e9820f478a3b47a0ea738f29ca2a82f, 0x7023f8c4be56642c50f00057c2c458800064ec4c480098945c7f0fe001460c49540014546a8d5001454678cf00137c7131813a4f0004c598931a8c1541c44f1b50e2000a915307a3440027047aa3e9820f478a3b47a0ea73, 0x2b4568005151a43480051598a28851000988490920001bc030760139933823d1013444f28ed1f4c11555a478a3d0753982f01e230068a3a4a0404e8cf1aacbcb31548b319d2e96943c85df1b7e210878004c542e85c004d5, 0x8b28c0840fa6fc4040051c07ef451800054c6b4d68009c11e8809a2a3b47e81478a3d07539c79a0a9822a82f01803451d25021324098ec1bc4f10f318248c68510d2702cbcad1668b24215cbe30728c122d0743c0028c4c5, 0x1462629522a40028acc5124248002a63666cc002a62704e00051898c4d89b000a2e788f100001804c6f4e08f132406d25a3b1ea8fd1ea0498017c1d8ab07939ab48f335682a722028784b07e7c62a854c5aa6f41cd6a53, 0x1502a00051598c1ec3d8009aad90d99a21c4f8df5b7e124548841076861f8550a943d4dc05ab30100b4fec590d6b724626760c0028d3145b8001552a80d61ac004cd3fa7f400032752acc0051c07ef490f00056331c83907, 0x8aaad26acde60c259a187b124f88538a8a086c2341ad4b094e4f314146268abb2f67e0028c4c52ae55c0051598a2684d000a380fde7b140009792d1b0972c510b1b00013150b2160014701fbd0628001531b0360001522bd, 0x99c404f134317ac6093371634225b680057022444800a2a2f45e8005520d01a000220ac95900054a4dc9b800570a94a4949000ad95d9512a20028c4c529c5380000c1d804c711013c4379b2136a3b1ea8f9a22714093002f, 0x7a000060131d83799f94e2a350482d1d8ab3528f4dd9a65249bcdc5653381a2e505a0ba1336d12c1f866b6f43cae483b3f00053a8ed1e018378099518ab5066a1371d934d590345ca0ba134379bb3726c4d056935447949, 0x20c00280d037074ba82ba9762b481683c882ee8002a90780f0002a9070ec400501a0f0c1d4800a380fde3b83000030098ec1bc538a8d416db4762acd4a3d3766994926f371594ce068b941703d84d0a866b72000aa95d83d, 0x20e910242ef7a00003c10f5debbc002a798e12024000a3cd89c1cd97c41097282d05d101e7800552af821042000379b132c7d6ad2644d57c429e6c906566e0dd8a85a049162cd06a1095dddbc70011ae853bb000a8d5f906, 0x7a0002698a89b241853ab300e010eba8538818d56bd1000aa9540630c60015c1c43880015299532a0006f362658faddd51e78f3e9e7bd0151364834fb00829e6a9629a8fb66ebc7000a94b1162000e6df104205eb94169f8, 0xaf07215266648001552a70ae15c00501a06ee9c1d2e99f36682cce736ea66884948ab488382e648c90000de6c4cb1e39a89a533e6c4ce9ae655e8b9b7a140681bd2707415d49d7388915b790778e000193ec7a4001e7bd0, 0x23646c0051517c2f80000c202788098ec67e5690609d6e4fac4b5226484da8ec7aa3e980179a2a05155f13435682a03dcd514f410d846835a96129c9e6283e99f8007d63791f32c0f6d89e3b24a3cf3e0cc2605cb4972839, 0x13a4b800040704e080002e3fcb71b9000a367f8ff00067e4da8fc7a05e98296490a3b47a15a85922a10060111466880a1013c404c6f3430f62485e8be7d6f898d15615046c9745a35ad9c4d15765e4b8004c425c4b8004c4, 0x1bcd92481d750b254ab32413335e6e0cc12f37691cce3505a8e231b6e4f1c002bf57a8c91900067f240060131d83789b51d8f547e8f26005e68a15d2c8aa75d42ab4367354970a9198f8e67097133344d44dc388dc9c131b, 0x92af3e674cf4373526e9bd9b8d8a6c11f9a0f40003eb1bcd92482327c4f1e4948f488a115cc954c0f3e674cf437350e3b6f7ac065920979aaad281b1ca5c8d1e3800220c718e00054c71ce38002933466a4d0438f3c003eb, 0x4b0ea23f0a37d40011ea35604b7021bd20001e18130200106a142357a20015fa3546a001522bd14a294003eb1bc8f9b249078f3e27d3d050b3fa4ac1a2ad3f192531132e6e6b906199499e38009f13ea4849291f065424fb, 0x7d62740b33f920f1c52bea92523d2228492aae5e78bc99d37267cdd437351e3800018404f10ec02637897364418cfc0b09d78e295f13eb47d240eba8592b244ab2846494c44ccd79b825e6e9a89a4710b1bd67a2f4a2c966, 0x4373526ecd338f371b7cdb032c91cd8979aaad280d036894b81e046468b95de3e04c90662ba8a0a51fd809647d40028c1642c8001540520a4000283e07c0001293bc77800154abe08c1180000c202788760131bc4b9b220c, 0x3c404c760de25cd900b23e418275f5bc78f4fa942c95922559423248370a69889973735e9923b47a3304bc1a99c6a26919538858e6f3d63fa8c40600098eaf51da3b000fac6f23e6c92424948f7a09114249579f33a67bb1, 0x1e43c8004c6a2e670ce0009c14828ec78a3d07539c594af1ea3dd24a3f40a3cd0599003a6500ca76e60970480934ae84a31001468592db25c0019f80c29c546a0b6da3b0ba6a51e9ba52615cdc99c3340600067f24006101, 0x3e8f8d6d80057eaf5232460013823d5209b7370a6d21a3b47a0e97799d33e6ecd4049378f0a09a473423c4d71833247093ba329ce3dccaa488c4ce0f23e4ab5b302a7620e404a31000aa28d82a054002669f23e400262517, 0x99f3766a0249bc7850493b1c347e814784e71e682cc88f6991331e4648db50dd0791922925b6d0013268cce001ccfc063ef746569b68003383d5b333f000a8c7a8f50000cc284046480028d9e43c800291cd09bb3512321c, 0xa3679cf38009c11ea904db9b853690d1da3d074bbcce99f3766a0249bc786648e12774663c2738f29ca6400e994db6131f30d60317a398210f1c0007821ebd17a000a367ccf98009c11ea904db9b853690d1da3d074bbcce, 0x41347e814784e71e682a729911ec072db8b4db5e3a5884d0de1546750a7cd3fa6c4dc79cb92634ba97a8380c96afa9dbc8a4a0fb25236d000afd5f24c7d800263abd4a09400025276eedc000330a1015f500056c5c8b9000]
private def sub_c_0_1 : List Nat := [0x7d60310d89673141e40b432102d5a83201ec3d4004c4a2e3d87b0009c14863c51da3d07539c794e51ee64cca1ea7cd9faf484c0e5e38f50010721526678e0027047aa4136e6e14da434768f41d2ef33a67cdd9a80926f1e1, 0x652f1e151a22e498ddf3b79148d1188009c14768f41da431e0608c29ae4ec000e19c14868ed1e83a5de674cfa3f40a3c2738f3415395209911e80700d9925366d93b9af3728c8c19bb350122099bc78518adb6db169298f5, 0x22d36194b689ae2d8508c167cc8c728a10013128c0e51ca002664cb67ccf80051598a284508005464588b00098c700e000021ee29b68009c14768fd028f147a0ea738f341683cc91c34640700ca425de904c88f71e84b039, 0xf8fae91096730ca48422316d41d9f3201ca284002b80f81f0002b8a36668cd0009c003806478a3b47a0ea738f548290c794e51692c467a3e94c7097799d40a82cc801e03664ccaa32e60842235e941d18b666f6db43f1c0, 0x14200151aa51c638c004e001c0323d51f4a747681478a3d07539c79a0b4826400d9934884b398652421118b6a0ecf9900e54620027000e0191ea8fd218f14768f41d4e71e53945a4a6384bbccea05416904c801b3245099a, 0x9884b096000552aa038070000441bc378000101294108040015c1b636c0013227384d3ee7cb8a000a9e66829052002705218f14768f41d4e71e53945a1c25de674cfa413200700c1428266a4dd9b9360612316da38c84398, 0x80482562800a2e7b0f60001c338290d1da3d074bbcce11733e3c2738f29ca904c88f747e3d00e01b3266545a4a6284ce0f25e80a814c26715201e38396dad9a6c07c36d35e6e4dd9a882601223902de0380d3258b1450800, 0x366f5c672c4055099daa668085f61dba60d00b97f405000aa834068001460be97d00050cad0e71c5010004c4a3039c73800a31318a1943000949dabb5000a90670ce000141ebbd700145cf79ef0014828ecc8a3d374f9cd4, 0x8d0d613d2c50002c9ac358001454620c40013828ed1fa051e28f41d4e71e682d07a411e806cca4b094cd6c814602681d1fc8a40015483a074002700109927bc7919c99d33e8ed1e83b482645218f71e8074caa4a0d104cd4, 0x12d016133b578ead01ccd5588305628009923ca7051da3d07690cca3e60aa6e2c4185014004e001f324f60f2338285230f51c34868ed1e83a5de674cf8f09ce3ca72a41322653663341f162cdc80b009dfa85054b12290c4, 0x1c8a12915197c66683e2097cd3526e9b39b8339a1ac411e1ae6ac2671460d331b6914f65198a100131d19a33000141ecbd9000a94c1983000ad8720e4000285230e19c14868ed1e83a5de675209911ee64cca8f03c962d22, 0x9c939a744eb9d93ba78502a0b4863dbc7855099318cc9e541e40c050002aa9051d9911ee3d4d59ae588674d47ae6cd628009c14868ed1e83a5de6708b1eb36870ccf8f09ce3cd209911ee3d00e99332850a4658a0315cb98, 0x8f71721bcb14cc9ae1dc5c0013823d51fa431e28ed1e83a9ce3ca72a409623425a4bc03c0800d01d38a724e69d13ae764ee9e11ed3743b96e98d48cf292d17000509a57148004789c14768f41d4e71e68f80f020034074e2, 0x13823d51fa431e28ed1e83a9ce3ca72a411652c4684b495e3dd24a05416652844f714a2e27692f2683792f5eb1fc0007821ebd57a8005624bc97800554a9c3786f0013823d51fa431e28ed1e83a9ce3ca72a409623425a, 0x1d099c53c74cd0ed3726b2eaa0ddc4b34a243a51ca5496c90d18137b2de8d11a5110cacba800a2b3184408800131a8b9a534a0008837a6f40015c51b34668c002a357e4388700057eaf928a51000949dc3b8000ad8ba975, 0xaa154a520800e0354100700027047aa3f4863c51da3d07539c794e54822ca588d09692f2578f7490bbcce11736a67cc89921f84b0aa58b0163f9758054963f8009c14868ed1e83a5de6708b8f09ce3cd209911ee3d010, 0x1e0400680e9c5392734e89d73b2774f0a054153947ba411ea650a1a491652ba588d09792d47f25c1a9e3c2a84c98cebcf2a0f204350009c14868ed1e83a5de674cfa3f40a3c2738f3416904c85081ae291750920e29286a, 0xa3b47a0ea738f347c0781001a03a714e49cd3a275cec9dd3c281505a431ede3c2a84c98cebcf2a0f2060800099a77cef80054f3341297500133558d179883b876c5014200270521a3b47a0e97799c4ec7a8e18f09ce3cd1f, 0xa48f1d331be8b31e61da584e49b941a6b8d0ee12f25a9632cd28ca596528d258767b2b74d98da9a93541207c001468592dd5ba00154aa80ec1d8002b837c6f8002b82744e80051898c4e49c80092b24a47a848fe0023c4e0, 0x25c1f84b0aa58aefc4787c0013829051d8f147a0ea738b295e3d47ba49484bbcce99f47e81479a0b322082840d714824838a4a1f1da87c0011fe0cc262726d89d4e08f1328084cea3b1ea8fd208f7485322732fb33c3e4c8, 0x4e71e68280d992a14955075d8dee2902a12c2d5a83201ed2c4002a32544a8005208f54755a13a9bc5b4002a52da4e8001639b137a6e1629bb3506d0009c11e8d1521a3b47a0e97799c4ee67c784e74826447b99332a9207c, 0x99f40a3c2738f3416904c88f623e58c267154c5331b648c88decc8ca0f22925cb10013829051d99147a64bb580548a988009c14868ed1e83a5de674cf0d428470cca27747cbaac011f1e8ef8da9a03d4d12e30f866a81478, 0x83a5de674cf8f547c351df1b43d4508e19944ecbaac0344b8c3e5028f09ce3cd054e40366490848c88e2d36da0e94c5b52212ccf9900e5a7e0027047aa3e1a8ef96d1eb4768f0a11c332a90c1d2ef3389d9755806897187c, 0x78e998db544a45458c1bd96dedb485a849141a8001081c73829051d99147a92d4376b340955440002384847aa86001520901200028acc511c238004e0a414766447b9944a8e2aec7ae1aea1000570714e28009c14868ed1e, 0xa3b47a0ea738f33647852099147e3d5252daf88ef8e1000ac48f07c00138290c78a3b47a0ea738f29ca904c88f747e3d4c99945de674cf1c23d49d86a1425d4efac0344b8c3e0da9a05b658cd52c53529fd4284ce2a98bb5, 0x9a148e6e4dba3d07690c264cd1ee3d1a27b31e1c54d19ad34a64d2511eed66ad16306de24510b96200264ccaa442581cace23c000354789c14768f41d4e71e6904c8a433243e4d91c2eca915167846f0df4da1ea0023c4e0, 0x754fe9109667cc807284b0011e27051da3d0753980d993329c38f67d0d54ce02a334c229f800164d55aa80055214c298009a13466713b0d53828ed1e83b4826447b993099e391e80549658bb536d466988009c14828ecc8, 0xa62000354e0a3b47a0e80d9931e29109667c504ab8e56cec80cd0a77374c40051898c504a08009c11e8d151da3f40a3c51e83a9ce3cd05a429ca9000d99332a684d29a348e6713ba62a16292578ce97a3425316c7f02984b, 0xa62002705218f14768f41d4e71e5395209911ee3d4ca097360484dc9bb35298c26804f1d0e0395e812c0004b9b13726bce08f42428ed1fa051e28f41d4e71e682d214e5482642853e71492b8b58ce97a34253a62dedf18a1, 0x78eae61b8a12eab8db29ba0960015c1ba374002705218f14768f41d4e71e5394ca23c0e49dcce9a2f3e683022c7508004c91e53828ed1e83b4826451f8f532a3c4027c64a8509753bf341718da378aca9f800a87512684d1, 0xa905d0ba0013823d1a21ea1aa8ed1fa051e28f41d4e71e682d214e51ee6504ba0ea16133c75081a57a0e3a6350a9f84b000aa9538690d20027047a3441aa8ed1e83b4826447ba3e04264cca09638c920f2a634fd0bd42, 0x4af1ee9200f020034074e29c939a744eb9d93ba784c99950aa085314c733a794cf27725d6e92e0aa1fa02b0858a6fa028005521542a8009c14828ecc88f747e3d4c929465668bd79a0670b1ab99bc77e9880056cae0a514a, 0x43a0027047aa3f4863c51da3d07539c794e51a12d5204bd3284593b9b4b743b4979341bc97af50ec0027047a3454828ecc829536e674d799e4ec4791e77f4c4004e08f547e90c78a3b47a0ea738f29ca904594b11a12d25e, 0x9911ee8fc7a99268825d248b295d2c4681750153dc5c5ba670e407699c65668cd02c62410ecde7c677c2580054c720e40009c14863c51da3d07539c794e51a13dc7a17468a904c8a621da674d19a02410ebbf5ba0015da1d, 0x5804ee671959a337a6816355c00270520a3b3228f51f8f532665478a2c1d8509753beb00b693b76533853995174720004cc996ab85d0009926728b4e0a414766400e202e603b0001ea1aa705218f14768f41d4e71e539520, 0xa8487692405001016671499a93829047a9a33410506a23cb762e0000961aa7051d99533c9d91e5bb4941a2ca80a0007a84b55c1a8e44e0a3b47a0ed20991325f18f26f6d986f19a650b74004e0a3b47a8fc7a994284ba9df, 0xd53828ed1e83b482645218f71ea64cca8f03d4259c855d0155cbc71e5098152e73346f0df2b27ae6ce6a024413355f10a75bab104b04b0001aa70520a3b3228f47b8f53263c40599c524cacd19a93566820a8b829e06d22, 0xa431e28ed1e83a9ce3ca727f0918552315ba00059351462000cacd19bd340b19c80013828ed1e83b1ede3c260961aa90c784e71e539520a3f1ea64ccaa442596702a820cb12b99a1e11652345a462284baaae5c66887a800, 0x5882aa2e0000d51e27051da3d07539c79a41320784d91c2e5e028001eb3828ed1e83b1ede3c26a4347e3d4c9994284ba9df39133a6788b1b534291cdc9b7368902e3334b74ce0f2054b91a880039133a678da9a148c25ce0, 0x344d4602c5c82095e2cc672109192ea5e4ef169b6cb616c240fe37b0e045a4b2f60eabd8002aa54e1d43a8000f043d7b2f60011e27051da3d07539c7b8f532a2e108a484b85545c00138290c78a3b47a0ea738f29ca652f4, 0xa3d0763dbc784c12c354784e7480074c98b8ab81541020295d944593344228cb666521f87a8001eb1e27051da3d07539c79a3e03c0800d01d38a724e69d13ae764ee9e14863dc2a4c73c9e3c374dc9b21304b4e54823d4ca, 0x5bb338fe9c80d400019b4d5ba000350f523d1e27051da3d07539c79a4347e3d4c99941f0780e180a284ba9df5947216e9a299c670794cf116d8e6d08f9b735c708000d53828fcca5ec3d470c055945d47a8005ec3d67051d, 0x78f0987a800a32dedb30de0fc671948e100012c354e0a3b47e81478a3d07539c79a0b4853947ba411e80700d9943d48f0e18b81203584984ce2a84c524cd2292bd0c8b342c8424690116a4636d0e1360fe4d716c33c69aae, 0x2933510551d9911e0cacd514f47a0ed1f39077df119a77c68a64c05a32038708961ea405948f50013267047aa3e1a89dcce39077e68cd0a405266a20a80b4768f41d9911e0cacd514ef88cd3be3443863dcca338b9c1c82a, 0x9be405cc3292102aa920f5000548a9ce0a421a8004e0a3b47a0ed209911ee8fc7a01d3263c04b0d44ee6714932b344e44d49ab340efa0a14f015f119aa32ef8d10f52103ca92101154ca4258009c11e83513b99d34668520, 0x7ef4da880099a798f3000a305ecbd8000973828ed1e83b4863d80e992790098ec84c38835a0f854d34002bb41e83c0004b0d53829051d9914863c32872e25053cd75ec0015d89412800270520a3b3228f47b8f403a648f2, 0xa3b47a0ed20991328cd2e769aca9ccbd3692274858e27a60023c4e0a3b47a0ea738f347c0781001a03a714e49cd3a275cec9dd3c2794f49ed324be97b808e99951a53ccd244e8d56a33dc513427a6002664cb684d080051c, 0x92e00262131262002648960fc12c354789c14768f41d4e71e6904c8a431ec074ca7430164b398334da97395a41e121d1c2a3c679035c89912000060ec286e8e4b00001839c09ba380a0028a8c718e0027000e9930128b0f5, 0xa62000883927240017b3d392eca64b8001ea12c354789c14768f41d4e71e68f80f020034074e29c939a744eb9d93ba78520991324638c4913010bd97d656cdda489d19e3880992c262e65918a6216e5e794f43cd3d9a14f7, 0xd53828ed1e83b482645218f6040074c99951e17b19a7a725cce1ef5ce0a415426714f1d331e4072c9298b3318ed29a489d6d487885af60013823dd20a3b321920f50961aa9080e8f02526b8a7126ec824c8a5ba42dc909d, 0x9914863d80e4c70ee1526e86e991e99a30260b97502a072dfe014d1093339bc08b7a60002037f6fe00025ce0a431ee3c51da3d07539c794c70ed090f5a413200800e992c91f890b13ad298c0c77a60015da124240007a84b, 0x4cc83e1336a7040a84b5235893704a531001380070ec0271e28ed1e83a9ce3cd1f01e04006ce29c939a744eb9d93ba784f29e93da6499ca429b935c379ee0b810aea05325c004e0021324f799c1eb1e28ed1e83a9ce3cd20, 0xcda7b4f0003d57b0dea4b3800700c7a74c4084c93de12e90c7b13a83d6eb4a12831d8ad440003d67001001d3269f89d694c6063d42001380084c97e2df90bd3f001324ce04b9c14768f41da431ec074ca0263b24bc3b, 0xa2d011b1b6c73350ccd4d272e0d119a345d8b997b06706128c3380054f33418030000aa43386700122a83af600012e705218f60400780e01b3247aaf61bd494061ef7a74c6a112c263511f88a2424d3da509419e355918f5, 0xd5324988e26de1f99033a1ca4c4004e001e0386a80d19e4b098b232620027047a1ea6880800e9923f8f79a50cf0164b3710ce0027000e021324f790134a3fa3d0f534412c3551da3f40a3c51e83a9ce3cd05a4132265522, 0x659014cd53f5c750c1a4d2a7e0027047a34412e9080e9931e04a4d71266a26907d120db00b5160fc671985310013823d0f534412e9080e9931e1a493112935c499a89a41f44836c6c9458ce4052620027000e01a33da484b, 0xa431ee3c543a8d3401482a9a3099c53b54cc6d824b246df22885d470013828eccaa4b50d7d4d20695180004b0d538007101743510004e0021325f8b6342f508000f52634c67047a34412c3551da3d074074c99954583f19c, 0x9c14850947a3441aa8eb65a8751a69068068b9aa3800989460748e90014626314528a0027000e99349406363339508004e08f43d4d101001d3269fb6ca85496a3c042fae9a9f8009c14768f41d3355123d1a20961aa904c8, 0xa3d0763c45ca621adc553f0013828ed1fa051e28f41d4e71e682d208b812024c5291495d25c5991891a988009c11e87a9a20961aa90c7b02003833d3f2b427507d318770a88f54274c51474d4730019c002b63006000004b, 0x7655208f09414f35c8f0009c11e8d104b0d54828ecc8a3cefea1d469a01ae68bb5a900002586a9c14768fd028f147a0ea738f3416904c8a4332a9f8949ae29dcb99a5ce1ac3484971514a4525749716646246a8e0027051d, 0x989460700e00000cc284008000011e9066db52c004d0a46ffdcc1567ee8f48336da9400158929252002631c13820002586a9c004264a17072fc6a354900019c6f0f50961aa70520a3b322908109931e1ccba62fae8cce547, 0x50013651a417b4fa8d354a000ae28d9a634c000283da7b400263a4148200154abe09a134005182de5bc004d89a148e693f7a96e5e000e06da9c861b4311f354bc506a10eed01bf570e3daa600054a5e0bc00054830c61800, 0x9a333866d235093240654a124549a1a3172e8f48345a16cd41900f60220024828592336e8ecd89a50b104cd49a736894c7a36747d305020693228f0119a1346670cd5093243580ca95530ab3a12debf1d182d05d0dddba7e, 0x3bccc8925880dc1b02804e7940280647af54000507aa794002a799a09c1380055146c14028000aa41b036000aa95d83706e0028b9e51ec002625171de3bc0049050b2466dd1d9b134a162099a934e6d1299900463d4d0, 0x1de3d9ead4d3cb539d9828184b10088004a4ecdd98002de5cdd354e001460b997300143a81284a951652c2578b48ec542c408d419ddd08a9a0011ea3ca971697a5102ac961298286531ae350b60e0b7aa5000a342c96f2de, 0x72600151abf218430002a457a2b85700056245c8b8005464608c000050b50970344e740681d2e5a8000593486900026c4d09a333866cd29b724142c919921ac0651d8f547c0a42ca3d321302099a934cd9cda252044f1199, 0x7b531c9c7e8faa352bca10220026dcd89ad36a68523691348061e21ded1c4e8bd5a8b118a82723107c8bd01412ff21654f20753c002a357e40c8180013b361923991b239dc9d4f000a906c8d90002b88639385800087b93, 0x9fb530002a798e10420800554aec1a8350001e17eafd000ad8c118200124142c915093243580c9b7362684d29a348e670cd022239a43292ad35a6d129a9ed0c490bd68e04d6431805a0b88191886f10140501a0445e1da09, 0x742be813d50000e8d7e1fe05b102a800057682d058009b948e685432c6a10062fd8370a41a84108400e7cd4c3d753dd08bd2dee8d9c1fda9e002664cb670ce00000c650d18b7a697470ecfea7d86d53c0003368cd18004fb, 0x5a800006347026789643186860b4173388805be7c0a772e40ea90000688256b551001468592d65ac00008cdca47340b1cd7920a167f4919921ac060cc153338ca9829bce62a7a324160be7c4fa8350a0014fc0854f6a816f, 0x13a2b9e2d520014050520b9f000a7e80056c500a0000a2aa92632b854c0881100002337291cd02c73766a4d7920a1648a849fd3243580c65260a674cf04937aa8d01a074baa90bd686b5077ac404f07d5acf94153f60d9eb, 0x1d804d7536a2780b41715a13a0f01eb3888245e8f43b86ea00110000d6032484c950b245420119af3726ed239a9342a1d505a8ca47210730455a674cf0455466d501a06502974fd853549a39e26861ec490a778404400349, 0x6e8cd00018299d33e8b5229be1ac060cd044d1da489d17a389a1919332b118ab6605009ca903606eb529a80600a40a8f23d766088002b198e4088100099932d9a2d40013108c91900060a6708b9b736866ccfa2d48a6f86b, 0x11733c3580c6e8ca8665506e80028b5229bed244e8bd1c44669a939332ca2a80006cccd173836a6a00008ce011c08a6e4dd9a860a6708b99f45a914df0d6d1da489d17a389a1919332b11b302706ccd29aa85aa2dd000110, 0x9bb48e6a4d004858dba0345fabf14202d9148781e3a40000c9d237400023a700110d737e91516305338114d79b93766a3740275441100011733c7636a5d40f016c416f00d104a85198b5aa88000230127008e04535cc14ce, 0x6522583f0ec9c0789d096f749338cacd19a058e6f4d89aa5266a1522721aea8a851533f9e139892753de723ba0908e812098635440051c07ef39e70006e80d17eafc5080b64521e0795440047a11cca435ccf19b35e6e0cc, 0x14e1191e4c8084b556a800a342c96aad50000c9fb3f60000323d022022239948960fc3b2701e27425bdd24ce32b346681639bd3626a9492a44e435a851533f9e139892753de723ba0908e814c886308c0000c8f40880888e, 0x9800280c33860a12118009ab35cca8cd99ce90000118f4238060226521f84b4e00d63b0f13a11c04e4a916f6cce926714932b3466acd02c73626f4dcaa308dba3f6a3cb5483908aa6548003728867f4ffc8baa6001e1398, 0x4d10a2643b32933466a4d0429550003295aa2a883c1b852f390f262aa20023d08e01808994ba42a4e8cad1430221f84b4e00d708d428cc1533fa6739878a524cacd19a058e6c4dea9e8792584c888b71f654f000a9e6384c, 0x57eaf526a4d000e8594d51aa8e60551078c30a50f45e4c55440051e99010a7d41a5f53f013c1f92940aaa0008f5381d0999653546aa39899010a0d4285f499c1b3fbaa2000193fb7f60028f0aa20f06e14a1e4c517d1e273, 0xfc549d19432b45bea78e7aa20880036a652e91d086ba3d5448412a730f16680422c6be97e82804ea120fa1e20492c262f1aa20003c10f5e2bc4004fea3ce8d94d511982a66739878b3221424d31b10ea880054a634c6800, 0x8becec2323d17a019aeac80b88d59254a000aa82e05c0002c9aeb5d00133265b3b676002685239b936e68a60a1d40a6900c652294d151ea485bdd0afa1def541402776611aa54948bf534a90000220323d4e011c08994896, 0x9a533cb1cce604654f4bafa9a000193af75e002669e93d2000b79708f1528000903453498503483c002685239b93466751f4c11540632914a39e8f152509528b7c789950760f1781844b8a9000018e857d4ca05009cf13b3, 0x6d4ba8ad03d7460b417437880a013043ba9400008c041ce50c1106b018ca44709014b47e684d29ace6281260a4623c1a4559b935504cdb9a93689595250a918e2b7883d529d0afaa9a16e4a152000aa42d85b00009d7d034, 0x83b15539d378b3154003987482a45551e0d6e86a8d4daa2001d20aa1531dea880020e4222fc5eaa29ccccc778ee0020c4568bef3a2f2534789ce2d3b32933466a4d042954400072098c92a7800554a9c390720010143580c, 0x1810817d1f9c0789d096f5f80b417440aaa0001151e92d5283580c7471568fce011c5bd94ba1aa35522a800084be814027a7b5500000c7465681151e92d52835d0205e981cc10721087aa7c1e652e90550a9aa34a4b7ce0, 0x8beebc0006b7482a854d09a56ebe4548b4cea2e2cd2b0000b57e0349a533cb1cce60e654febaf75e0003c30760e0024b00c6529160f09d05a87aab80001947e12c18863380169e37425bd7e03435134a69a0a9a95580051e, 0x4cd53e1db0c0d0478000118085484b07e75e54800496a3c0883580ca95156aab9820e422ab26075e5690f02d83cca455524aa25bdd78000d608a2ad1e92d5280655573041c84556a0555dd20aa1534a5d7d2b91522e82a67, 0x9c0040d2cc93de3f825d1da3d07690c7b01ce8ea240592c568f3b6b86e8493343b4240027047a1ea6882586aa3b47a0ed209914863d81001d3263c11e80839ca195aa92da8ce1c10ecfbea1d462a53483484984ce281a48a, 0x1b38a724e69d13ae764ee9e1482645218f732aa1cd09a53444783499c4edd7c264cd0ed35c550d21a17f54f9e53d010cf69ee084004d199c4ee91cdc9c14863c51da3d07539c794e53297a2c419d154003a40d6b11d7800, 0x7906708f0009c00426491e3defc5d315f23c0028c4c52be57c003ef7474888f0000ce37a70520a3b3200800e992478f7a12a2d011ccd47043489f1821001326700100ce3788f2122fa03a020f58f14768f41d4e71e68f80f, 0x11f35691c78a3d07539c794c6f1e1bc260d547e81505a400400700d993010c2a12a8c0a8ebc1091341e4525767463e2c8cf1a4d7d3fa120002c9afb5f000a94c798f001460c29850013800800e99247a02143424fc50bbef, 0xa3b320338de424e647ac7a34412e90c7b0430a90791ea8734268cce2773481a51e83af1e1bc260213255cba38b94c4be86609abf909000550198330001eb3823d1a20ce37825d218f60861520f23d50e684d199c4ee8ecd2, 0xa3d07539c79a0b4826400e992084794df202e61d190820e56a2c91e4af51a290490420027047a1ea68825d1da3d076904c8a431ee648671bc085e3c2a84c83c8f5439a134691cce9b84ee6da123380a9ebc5c04200270520, 0x9c0038808ec8f46882586aa3b47e81478a3d07539c79a0b482645218f73266fd4473078cf210820f22e1bd248b29b1371e74af0edf545241e19c24d46780fb126ca523c0015ea430ce0027047a1ea6882586aa3b47e81478, 0x23d380071018f468a9051d9911ee64a125721d9cc455a45341df890424002654e0a431e28ed1e83a9ce3ca721ea0848f2f401c4042586aa3f40a82d20991171232441291666ba5714e24e29397350668f22e784c71109000, 0x14690ea2489334cbca08e56e690c004e001c0345180f1183b00984b0d53269117b69a389d58fa2828c1218009c00388080d14603c460ec02612c35520a3b3223dcc95721d9cc0392f6d34713ab1f450472b690ec0007a821, 0x8f403e6491e4241d8240498a495e2cc6748d1685b243a2c1f8e054465e668f194130a394fc37513a4c48b0760013823d0f5a431e28ed1e83a9ce3ca7204247909076a4147e81505090126292578b291a2d0b64a60388080d, 0x42e084004c746e4c4004e001c04c764c91e4671b78de0961aa3c51da3d07539c79a4132290c7b055099c52663c90edcbc97466f65eb14a093339bc08b23c0027000e01a084518f5a3b47e81478a3d07539c79a0b48539520, 0x84cf1d331b6072f65b7b63a7e1d885cb19163d4002a32661d80004b0d51e27051da3d07539c79a4132290c7b8f4040074c99943d4d10210263b03b19c1e47bdb78de23cb9d7519a05c0b5cbc3792e6ea1dbea41e4c5b5351, 0x9161241c4b12660007ace0a3b47a0ed1f0425d450cca8f4ab8d12e333477ce44ce27612c354c9a2c1f99611e0013823d51f04277ce44ce99e36a68521a3b47a0e975143329571a25c66f89dd209911ee6499c1e4b9015029, 0x2eb4768f0a19951e9571a25c677ce416da051e20ea738f3416904c801cdbc7393384d0dddb9d737419a83c8a618134998009c11ea8f8213be722674cf1b53415751da051e28f41d4e71e682d209911ed323c70ecbd835869, 0x5c66fa3c2738f34826447b26698e1da6e86e6d9b7bd92164cc004e0a3e084bad1da3c2866547a55c689719df3905b68147883a9ce3cd05a413200800e26650cdb42686eedceb9ba0cd41e452e609a3a57f1330013828f821, 0x4e74826447b2663d6083d74ae4222c8f50013242586a9c14768f41da3e084ba8a19951e9571a25c6668ef9c899c4ec7acdf65825a678da9a148e6e16d8f752067108a483d4004e0a434768f41da3e084ba8a19951e9571a2, 0x8f14768f41d4e71e41087c3786fa6d11e000722674cf11636a6d4d09b748e6e0f500012c354e0a3b47a8fc7a993328108a12ea77d5716d3444787aae45f537c108009c14868ed1e83b47c1097514332a3d2ae344b8cdf478, 0xf0c150900057c2bc578009c003c073321aad298c0131aa002700109927bc079ec2fa5ec638c46646d8004c99bf48a3c4e0a3b47a0ea738f20866c8f00961aa904c8266e5c6f5422660028ed1ea3e284baae426600270521, 0x8f14768f41d4e71e410cd91e012c3551f01a03a714e49cd3a275cec9dd3c290a72a413223d4ca1bcad09d5252db354ef80c7a67b0f7cf273a6d9608d5144349f28b13129742a8af8ce848b325a46e034004cc996d011b800, 0x9b86a16d87d55a1f4004789c14768f41d4e71e410cd91e012c3552099147e653975f45d4080008f13828ed1e83a9ce3c8219b23c02586aa413228fc7a9944ccd100d72e5d4efaca3904ee6700d001326700102fa03cbdcdf, 0xa413228fc7a01e03a64cca01a1f4082ce275494b6896188c08ef8aa018efcf61b365cab4b4adb6b00340013b0fb338a487d0013823d51f01a040b69df0961aa655218f14768f41d4e71e539520274c095a4d5a4b3204a093, 0x8f147a0ea738f2084784d98f547e9087c1ea77dcbd251bc036815058f73247902a84ce29e3839a85008d10497a6bd8068009c147e3d00e9920368b19c020404b69df01a0008f4789c14768f41d4e71e4108f00961aa90a72, 0x128a50a8b0960024eca1940a54108009f347a7d80f4e604000501a074b80780001a0600f4e19cb38c070009c11e00751d8f547e90521a3d3220ea738f212c350210f83c26c8f53bee5c0690101a0002586a9c14828ecc8, 0x54c6e06900054c7505780084d0de544ab53b0ee1528012800006ca995ca7a5580e95b47808501a3a03e70a679c73941081d9ce12d45ce993d19e75a860faa727649f8e89593143b9df1c547cf19ef3ce7a8930013e12d87d, 0xea000283e136c000d29457346bc004c635e624004c6a2e6589d8007b04048f1337acc3c2411e000ae0e6933000a98dd91e000ae0e1101000a2df629e15e34a6a0d5396ac9122091e0348000404a504478000a34c486a800, 0x1270f270ce39ca12e1bcad95608545c9e50d27d49290a000380ece79d33ae760944a81be133ec8b319d42cff536a72a64b68eb2d67d2629910620fcef8e53c53a8759e718a7a8639ee3492811e26c4ecc49af36c6f8d7311, 0x42a2e4f28693ea480d3ec01c6e0fe9bb7323d8f7971742ca1cbcdfa454583d89220cd98df00054a5c4b8800066142059bb000fb14f1c876e640c7cde370001529903200003c9a28f46b80051598c1e43c80001b2ba54a9e, 0x39133a678da9a148e6e4db36c7356619031f378db000548a98439cd000034dd8f60627bce106a1c04e4b8d1974672c0000d650e845f17d59a708002a8a360c41880001a6ba54cae53c24e1e13b26d38671ce50970de56cab, 0x39adace589f9a4640002a413e27c0015b13c2e8e5800650b5165027384000068f60627bce11be000a8d528e81d0000069ae9532b94f0938784ec9b4e19c739425c3795b2ac10a8b93ca1a4fa92034fb0071be08472c169fd, 0x4720015fa3946e0005934e458000feba33e40aa0c2fc5f41650900054e1642c80057c8b0ea00001a6ba54cae53c24e1e13b26d38671ce509625010a8b93c9500d4ab86e03a568e832063cb8cde3fa6f8e10be656d28af8e9, 0x8321ae0e2d041efbdbf0fb4b600158ccd1f63ec002a52a0540000de29c546a0d1da410fe6a51e569376699498793566e2b299c1d26dcd811e0d06c4da9a0b089a243000aa9540740e80021441a9f13ea134439fc9a27e422, 0x20d365c1a605721222fc5648c94e2d25b000034061a226d4768fd208f747a812b43670fe1e4d59a85412d896072d0de3ab9124ab82404914f4a4a800008094a072ae000034064a953d2a86f3e37d612024892a52d0d320aa]
private def sub_c_0_2 : List Nat := [0xd212014b1162400019850814c440051a164b656c8001f60b572ac239ac140000d18e2f99625b000031218de2a096ca800001a8f92dbe37d6120248926581f855363210b400406b4b600006a3e12c0e59607b124f89b10a8, 0xad8c718e00035c6c4d76ea0028d0b25b0b60004f801f40d5aa64a0b065d49d76b000154aa80e6d38004f884d0de204ab3ae199a684201f40d5aba9a0ad340024b53ac156cb126810c5a68009f13e93fc199f69b5a0000, 0x10b40359500000346f00c95290ca823214a0be7c5209c24da71a3e9ca0792db4d69ca7a1443995cd01ac0425b0dd66714932b344c730d9aac78429a31fc3a4873a010e0026351554ca915f08510e2b65608500146986b0d, 0xd6a76150850013e254b4e53cb62574426eb338a499531cc366a885346e7c2442f8301ad31c1c10a00006ca9272380353290fc259b34f8a4138671ce503c5cc63acd6560c418437892a7817c287304218f000090124840aa, 0x7d675c954d09b135d6ac587ec751018da788fd4519a034327dfb00054c684d080057146cd01a00010c61a8697c20027c04206a009e980001aca49c8e00d41f84b3662a0e6017a3263c2141a8850013e00104210b09a204ab, 0xa473726dc0a862f4434bc57c02741eacc10a0027c4fa25509a0c82e9f74da1cb402e8fd97f40a0010be248657ec001538650ca001529742e80027c0027c2fda1341978f0bc34be1000035d096f746ca49c8e00d4d98a8398, 0xd4e0e12c31476421234618b42da058bc4b335e6e35b14ec807c911944d6c004c4222444002a31f23e4000336b6d6c0041c85498e0580001a21dd09391c01a99487e12cfadb3150730f991902f10a5be4b3a37a6f8505cd0, 0x6b600280a53225211900b582000006d01a054a51e046a402391f1391c135e6e0a79bac26074564a644a4232016b038002b1224448005294781191dd058b51485b053640d40fe0f981c0028d30961200006d2011c8f89c8e0, 0x91495d1a4598ce9192f00a4ef1d13317776f0380000d10e21452b98092121d08e00d53e29008e47cfadf1096072d6e80d024c14a60e4358548f0842462e503a6c4d09a534691cce7da0926a8a782115a05c8a3f08d06bbb7, 0x38a80d2f4986d8fe8891a06e70400000d4c107215172a0340a94d1e14a3803523e7c48f20745f8ac42123253a6e02a2d4848ce9dc545404bd2620848c5113551a3b732b03800501a054a51e2608390a8b951e47741605c52, 0x93406815294c0d6dd086a12c0e60e42a2e4e8e075439a134a68d2311e826674dc9aa5e208272a0b02e2948a3f095d01b751b3165fd4ab48c28e2d49e4a6fe80000da028266a1391c01aa2fc5621091929d3701521233a77, 0xa9e6384508a00006b5b10e21452b98092121d09391c01aa80d024c147a94bfa7d750e684d2a4623d04cdc9ab3526d9702f0e8dfb90848cd98e2c2683268d3248a918a7525bd97f4000b79709525c00008710a295cc048, 0x46702c5e4d78210462cc8290c8f12ca870df1624748d5ea2d4b8a9e2223dddbc9f65e62c4280056c62cc58005633347b8f700095d2c1139032157a86f822001519132260005e4d721091a9bc618b429c5b25964128888c10, 0xd43809c885344ca43f0966ccfaca83987cc8c817bd363c5be4b3e17466d105cd08150c5e886978af804e83d598214002a63686d00000d10ee847006a10a295cc048092d6dfd51f8310961808ea3c8f9f5be212c0e422a3b, 0x79c381b351f29d38671d1e0690bd8412b0c216605c5b5f89650296f79afd6729a093ef84002bb40a814002aa54e184308004153490482486135454b5b0000368f88e29c8c9e9cf863c5bdd1afc05c0b62008700003443ba1, 0x67a0005934568a002631b93720028c1682d000262a104200028e03f792f240000da3e214a708e742ca4350e02721f9b308773041c844316b73526ecd3367371fbab29b73626d4d07c203e181781522e84380001b0949c86a, 0x68ae102100fa06ad51e5059b33edd4c19a4c3304380014ac21618450bd4f5c20005501782f000080e11a280001a295190920d53426b5239b8d166da3c47b36807929084c201b84583916d9ea598b51a13a27400133265b3d, 0x20e9117a38400096d94b9814a9d00000da3e3789b23e658e6c3d892706d8a6ca5b0000368fce19c621443beb0d4249d0b2c1bc0309b07e9ca079b1bc903a96c9221020e5a0623657c6e6cdca3214b3e27d2749b135e6e523, 0x6aed5c0000d27347c3c86a1c0d89c1ce19c73940f01d2e685c5f11542c2e1b41a4288cc8d2bcc7824c4a2000a380fde63cc0014626314428800263517348690005151702e0004c422a4540000d2df259d1a45780275f0800, 0x75288e0d4284ce1e40043121088d60c300845100000d10e2593a51f9c338c42ba16521a8701390f2295f13836c41151db8484a8cdf0ce52880756211542c2e08436858c4b8d21c0478c20078556af1985a8535b41e400032, 0x2dee8d7e02e86e5117a2c4186690000638321721dc2a5005100043c87e1d0b90d85a421c0051f10e2583c94e11cca43c80001a21c4b51f10a9d03c8de0184da54a3e6581ec493836c5365f123214a51083ac108403e81d05, 0x1aca6a1cd0a4737268ccea033481a08ea40e849c8e00d40bdcc51e4c140883a44349000e004508d25283223a10eed2ba038b28f62d25316d2798a27433eb18004c6a2e67ccf800164d693a0005e8b10541c000003470087, 0x6d08f4542316d000006ac6a02ca6a1cd211f3541a4d0a46239d0d1ea04da28223c2e08c5d1afc71a0ba1e368000034b78bd746915c680001b3487006aa0315a2fa532248f23735a406da00010f71ad680010848c701ab800, 0xa873481a08ea40e847006a05ee61303687f5072151720b8bf1b40009ad34291cdc9b736a6950108a11a2b45e4a688e2fa3d8b51ba342574069793db5a9364bdfd00001b40594d439a40d268523344e849c8e005ee6171b57, 0x6d0001d1a4505c0b5dbc8b14c8d497368000035949a27424e470501a3c0bd3008ea87342694d69a348c1a4ce9b936d633683ca21cb7c0592ce35d1afc05c0b61343776e51026b08589228809264fcde96300001ab1a80b29, 0x730381abb293448fa80d1e4c140a684d199cda20516f71abf09723c47b4122b2530a24497ab68000a9c288510012a44a29e6f4fea050009532b9babfa001468592df6f400006cd09a3349cc0e06aeda0b7ca9078135a70f0, 0x65268a80d1e4c0e8d22b8d952252081fe69c68e144ae954b71e029d13cc1cd421d81cf1ce241971a0015f0ad82000006ba305ee60703576526891f501a04e35f092e4788f51ad0491715816a53224bf17a85171a0000682f, 0x5ee84352c67c4381cc2df20e910e02df00003417b98742380352c67c4d5e80d1e4c0da26c4d771a5be5489453c1ce574ce31cb7c002a85522ca8d0731aeb7c3980001ae856302f0d4f89b44d89b93766b963730381abbeb, 0x13a94d6946a0b45d9dbb2f000a94bb176000aa02d05a0000349c8e00d51651ec5a4a62da4f0a365e55ca08e56cecbc004a9128d394f4ae954a747daf871a0003c10f5f0be00000d2df2a44a34e53d02a574ce31cda00000d, 0x746915f5b29344f85e884346a95d2f2fc9172e4299f642c2316f3f916a33e6bca2138230002bb138270004cd3ec7d800260a0347817b98a0411423494446da1d1d0665268883a44a10eedc6c9665e95d4b41a7a28f5e045a, 0xa3c9828108558cf896f84508d25111b2f8ad17d29a3d8dd168464a9128a79444ae9551b44e08c00099943c698b6a693dc981380003c82f7421a842ac67c4b7c22b98a0340823494446cbe2fa3d8ac94e3425a8dc9828f368, 0x9bc575f79a31f6c196300056caecae95d0000343c82f4c1406813a17301a8701391181f84b0aa6cc41c843cea087da002728b494e412588350a0bc267519356460a91180011da3c8b506a2ca583ec001d086a0f20bdcc501, 0x47d3959601d03d39e7487b1253addf3629d936676adf000230064a90f298280d1e128a79218de05e1f84b3e358d48214136210d8d6300001a1e41788c01890c4b3e31552a530501a3c2514f4aa95ca75a70de10aad09d307, 0x128a7a574aa58cb7e90015569355831a26861ec493eb7c42a053d043611d6342534ba960d6c64628a60ab89a936b441d815000aa95d83b07600006a3e6581ec493be6c4418540a79b201003a6660c00006a431bd3849b4e3, 0x8e9159e38283c80e5c2079802214000799521e4002bf54ca915f2a5065475264aa95ca761ec3e0f4d1c5696c5581e40000d0192a54f4aa48637877d043c6991a3d267f40ec0000d10a1e680d024c00be8f08c1bc03254a43, 0x9524da3dd1da3c2514f34ea40ad26ad1fa050fcd12431bc3bc540a7928215f1b7b09288c83c0a6f517e93410118791f24dc1402b4002bb1402800051b3d42300000d26d1ec0651da3c2529051f9523bccc9b08eb1a14ca53, 0x1ed47e8152027090cccc942d8f8d5ca1642e6c0428397ca7a91d4d843b37183d232ba932939e402e0002037c49800087b964740015ea3a3d400006b15952251a704944641e0545f67733a931762d8002621212420000680c, 0x500dc2308502e0000300547a2140000d0192a49b47ba3b4784a34e34490c6f0151de2b58a8174c88f20cd264984aa0545f0d21215c81700003406136030378d10151de2b58a92402e4863dc3f9534768f09453d2a94eb4e, 0xf2d1df24012ba28024a2360f3712208c8be05c0000d53a031218de1de1a849210676c54839247c6ae41ca8460e57693b811f62b40000d02a6889b51da3d47e8147b0182501da431bc3bc0b86a124ced8a9077c6ae41cace, 0x3321216702806e09e0e0793cb4a0a541999d47a6780f06c2800004610a1e40000d3323bc062431bcd884923e7c6ae697d2a07600006243952054d11362714768fc7b0310fe8f502128d394f4aa53a0ec0b8ad55c990f2494, 0x56c59cb380056c5b8b600001b1ee70ce39cb2a54f4ae4c716d2ca8a93e4e00000d3323bc062431bcd884923e9520ec5033b04eb38248ada3c2514f4aa24302c3583b00147a0cc2f4c940a82121001406180ad000034490ef, 0xb0120f5440954a78f50003c64e200cab4967a80000d8f738671ce54c066477a431bcd884923e952cee128275c6b382c42f0d675c9c4ab53a98a571b090b289459b00005b12c9670a85b8d80000f0c10b70005541502a000, 0x86e0a1492905c65b981a680ad19e5b29b0e2001550560ac001552a80e21c40000d8f738671ce54c12a47799953d2b90b45b06e99971c1f0b08e80025951527d0b00001a0301d9b04c066477a431bcd884923e95209d71ace, 0x760000680c4863780a8ef33205d1f3621240ed301b00e21a56702804f07e7c51e2d403e6703699e05c0000d0771ec064e19c73940e9682d8980cc8ef486379b123e95b2a4f523a956a765704b4b259e4fca04ac1c54b41f, 0x85f37035cdd27135255a9d4972b87815c3600015295c2b800256ca9a3d02c4a06b2421c40000d02a3bccc8de0192a52181746429417d209c24da71a3e6c53944901e62a840923651100ed71ace084d35ac0170000a013d3d, 0x46692c5e3be9af3726ed239a9340f541047498e2da873112059d0b53100015b18831000019b5e4740002404915b47a1786b84b23246a464c70c631c5b428a1e08c823d400052b9809012456d1e95a78dd18718f69805e08e, 0x93d3386818567c340000326b8ab0000490902b681504a0b1493040b839229391ea86b22d2ba678b27a80010848d169298b667cc80c28e693c7a8002a354a398730002b41219d84915b478529a2a3f0961788e0d6059f240b, 0x18463dd9c199168f233a5e4ef1d0f5000a3c1ac1cc197dee29fdaac11e6200000d652295cc0480922b68f0ef332cecd81e2746568c4502a0941684c523d41ac1cc1984cfbdc508ea86bda863fba413428588f4af346402ac, 0xa4721a6e2461871698180001a24856c8a58d50e684d2a4623e6e4d518663e2d48b48cb7c003e477c8d16300001b0729489215a294d15058a502e452723d4f91df2343d40028f0a511d50e904d09a495e68d2311f33a6e4d5, 0x50e1ae2dc85606a21df46d1503400000d124ca452b98090688cc9e217ae8cad188a3f0621288e7c8ef919988000034490480922b4529a2a04982949888390a8f54564a6b7d43c85606ef9630a75586200008ea8748268257, 0x1a664493be952251a729e6f502a570a699c524ca98e9aae8c539a33c67924a3c05b9174e209e3502980008ea874766903431000006b2914ae60d119909012456d1e1a0248c44a995a6c20c4568bc9812989453c9925745d, 0xa33619f35a134298002a530e61c0000d1a0b384932914ae60d10ef332ef9ab8a683078d19ba37c8568aecae6485705e4d49b93745300001aca4d119914a249df501a049828f0a63c42f5d1d4f2b4de9f223546717c53000, 0x99d370d24db3ca3400000d652295cc1a21de664682ce5f4248c43be150299c20a6000034682ce652688cc8a5124be8c43be1503bdcc3576c429a12cad917406811e2746569f23d146b17e2cd042269612b98714ebd6504d7, 0x9b60621f8f62e61c9cd04783879443c0a6ae21c004a914ae60249b00d74a62eb8a10e00006cad8f70fc390182e74768f0872e4bf823847000034b79e274661c0006a730ca483848488701df08ea866228ec7b9a147a68d23, 0x1a3803523c14f1666acd74b044cb84d85ead69d1a459a40e85eca09ca7a8004ad14a9805e4189b878d19cdd746f926a15d2b92b8d200001a298c3cad3323bd949a214a341cc08ea866228ed1f8f73428f5029a348e674dc, 0x9082a14432093e2684136710e0028acc61042080000d14c66477b293442946808747c1a9df3986ae7a8c3cad952da04a3a369c78d7e4188ad17d298512248f57a9ea0000367c51ea0347407c189c28f11dce325c7a8f5000, 0x1a1a81382814a688cc8480931760c45e0d69802341c77c23aa19880313407b1739a348dcd4ce9b811c0c00001aca452b983443bccc8a60d4340c3ca910e8f9df1a43d4124d80ad8bd0622b51e47894c890948be4212345a, 0x14ae60d10a620e910d23be11d0fc3904708e002548460f203e8f09471aa79d1cae2e4690004a914a68a0c456a0340929d1e128d394f4ae08e11a4a2238be8f636c6e5102980006a77d50cc44d05f948cb94dc3cb36c23800, 0x73068a3da6017823a0c41f9b8e0c83a449f13e68f4dda4624807cd49a00d8d44cf99cc84cab744467127f36ca988522d25916c961904a222211c0000d10e09c1432914ae60d11990d461c0c0478f6980473830300025686a, 0x92888e83107489421dd8b55bf1a9299128b4c8054303000a58382de5be00007d02a0d25235bbb4a74223733b150b18003be34823a8f51d3d4001df3b3a87346681a40000dc3c9e5295339d9ccfa3c0d8078a6000035948a5, 0x8dd4205433b60c0005b30693f1b459a3da411652bb060002d94b0d48b328a4323d16716a345204f697a4db06001454598b300003407d1e83f40a4a2233443bccc88f6c4c0e2b33b4a62a236c6e5be2d58200001f47a0fd02, 0x1de66407d1e83f40a4a223348b18c64ce32b3466acd016a2416fb628d4c0d29b3b8da2a0c600099e03e8f41fa0525111b049ab35d832c65bf1a929c6d1508f59d459318630002a53186300000fa3d07e815069282d9833bb, 0x155250548494473566bba432b3620e3b39a458a6a0182980dd73b0220e8f62f9a4000d99e710729800152aa62980600000d02a3bccc81765268852b9810e0a01381808e298f504631805c0018c0901262f18c000034529a2, 0xc8314910840563dd64864000a9153084108001540640c8000554616b0125ac000154c0a308182c62a66a4d29aa091ac00001f47a0ca72606c12aa3570001acebc626080011d9e97667218180001f47a0cd3d83ee6281260, 0x7888849103a944ba08883a000aed111220011b54b0702dcbd488c9e9443dc62be81f000267b66a3d06435d232550d432203074fc1104864b231636af573c3e032000a363e07c00056caecac8c5000fa1e69a033f19636c9c, 0x464296aa0425941aceb8928b07501d4ce295346681630c882d263c61f06b52c959074000283df2b200006c0b8552b62018e3c4e8c32000a3d33c324d01b40e901be879a680d0c6d074002684d89b93766a163498f187c1ad, 0x4e3bccccd89af3726ecd41f02a8549594175343595009102e0e42a6cc1c507c9643c1c4003a37de568ae4ae2ba5640000d730294212ca5aa2487c00001a788f1cad0c8000068ef33203e8f41934809e82502a3ed5dac398, 0x9a53447c042068e61d9bef154568fb4a9210835b307100003668ccea473706686474609c779995f43e2569b0816b289c092956d994ea4b2a0c447c00001abea02c962b4da8a812a730f15190a57a2b29e10921f000006864, 0x2b663e6a4dd7f888d42be95748d0ad800464f4e7c2fa83275cd080035134a69cfd9a867c0000d74605c4b07e02a664acbef9a856a69ca99caac8ada0d03d355e30c71ec278d134a270000068647460e877999a3d06438cd0, 0xa034756a4e111d38c9c15b0000340a8170fc2581d0ef33209c323a30e34068ed039c341671ba927067cd0b981542a424a233ed3566bae732a588adcd820eece6a4a99a135a189a42310164b3440e20015c1b1348000ca962, 0x5ce0de1241c2a52a44a26731d118ad8004c01ac2441c8ac6c129c5a3620015da153600000694c1242a81b0345f4b28eb950090688484566d894c8948434280c4800021ee40d0800746565f7cd42b534e54ab241a5880000d, 0x1df4f5cc14c1546a2694cf9b133a6b9953902a4feb74957478b141983f1dd751b13620015c1d12c4000068153323bc0b87e12c1c69eb982982485503a74656e8f41983e980b109035134a67cd39b133a6a4d74142a63b9b1, 0x7a738c079381200029e94c7301c40000d02e2583f0151de6641d071a7ae60a615b3c46c41b09083041c242e7074000a64a941b2b4168fba029828f094832a78d18906d4f20a81085b90a0d9890000034f14ad05a3ee54999, 0x6cd2a6568710c8e8c4839815441c84138a034093051ea094144a40b832a79d24ae8502a4b95378a5209442878cb1a54d03a0000344b07ea3f38671ce503c31c7b173656688473c92700000681530e8c85282fa40c7a70842, 0x53cd3a5729d0e2530483ef1f668dbf3c82a0422142dc3661c4000aa2ba83e0e06b748c1c5496392934906890000034064ad95ca75218ef33209c3240b7de1acaeae760e4209d4280e20000681712c1f80a8ef3320e835187, 0x1e1c40000d02e2583f0151de6641d0de0192a5218717c68c85283ba7b3e2905260c84da67bef78cb8d0684201e0e80000d01890c6f0ef3321c68f936792db0838710000345500c95a90e548de1de66680d024c14784a419, 0x95290c38be31204da8ed1fa411ee8f5025682526aa641534124a090000034062433323bc140717c62aa56ca91bcdb083950210f2680a60a3c2514f34e3c92ba143ef53a5749d3071200006f2329f14827d1369f6b8d39842, 0x2b2f25301b1746fbcad15d9522525729e2b2000068103c47904a1b1000034d10ef3326c4accd49bb34cd9bf09f488c844fb6689ccac80001a3bccc9e23c81904a14c4c01a8492d4362000838485ce56c0000d0503bccc80c, 0x2a0be81ac0b2a4e92180a93a2000068902b20a077999a03409301b1746744b7c0592c569b5150210be81a1a89a534e6c2ad9b8230d88000212a44a29e4c92ba8249431c53024cce0d4bea678343a2000069991de0a0ad810, 0x59431c7b0c2458c1136c267eca79a73fa5ae0780000d0740400a8170fc258480281de664ad95936306217c250c8e8ce89383c60d5058f89a03e0004a9154042058940d6e91320a901f534f180001b0960c16f80b258ad36a, 0x50240080f87308c852cfa9f62313980f084078f1187746b28ad09217afa5e113846a054000b26984e00000d074054080170fc258480f87308ca7d4fb1193726c4d09a33393980f08548270ce305e294144a99cac780f554, 0x9c7394109d4084074c49ae2764da56cab517279432688d116a4f84b1289500d42686e038df1c20f62f99597d424722674cf1b534291a2c4fe8dd1c8151200a8f63ddaa901cd0090000af5178900000340a99902e1f84b03a, 0x53c3c04a0352b2000069b635d2a65729e1270f09d9369569a270ce39ca08545cad93ca1a4fd00035098214c89f46404806a1c04e68c93803c8e6114ff9f8240005191e4670153665962589c00001b32254cae53c24e1e4e1, 0x2766b8481a528a22195890000034d74a995ca7849c3c2764da56cab9c338e72821517279432688b406a133ec1206e0feb991d0640ac95c9a934c57ab23960f0c48f233c0a975090000a98cf19e001005a38aa31200254bec, 0x5684b40000d9532b94f09387938671ce5042a2e4f04b0352adf600e95a6247d9fd6343d48d92425edccac8001f604e568fb0003c8151ec6c6ba5990961d03598c12d000a906b0d6000ac4968e80012a65729e1270f007136, 0x24835961b4209c4b4002a798e1382700001b2b654cae53c24e134ab87938671ce503407410a8b93c12c37a864d11a04800e34b0dc8094511127c99b2b1bc90cb412d3731684a2547d83c0ac9cd13ef5a6924448c27a18cd5, 0x69ab926f8f224807980ac3844178ac80001a3789b14e47c4cc0000d1212b654cae53d2ac49c3c9c338e72821517279432688d0a5c25c3793ea484a25403a06a133ec01c69480945110cac6f16825a10a6434d60ab90ddb4a, 0x1b2a65729e9567352189095a24e1e4e19c739410a8b93ca193445a0962512a3ec2b23c1eb09f48891a6943113cad05d19000003654cae53c24c4a43c9c338e7284b2ce4cc6f0909569a010a8b93c9503781a86e038214c8, 0x1270f270ce39ca08545c9e50c9a23429c52e12e1bc9f5254000d09484cfb0e68d63206728b01e8449b65bcb3362f62644fa4733f27f9900009402710d3626d82b1b10001e087af236c0028d0b25c46c4002b198e43486800, 0x42a2e4f2864d11680d3ec01c640ac9891e4670f7b636942587db182b2000c48fb6344918c096154f8cc480001a6406f0909532b94f09387938671ce50352ae568422b2c14ce07e68e5640000d1bc4b4484ae952a7a55cad, 0x3fae64b8b285a8ccccc931a45459ea3c94884b40000d3841a87013927146594989000034968909532b94f09387938671ce50340386f2432b22f8510c76ca46c923152b200006a431bc24256ca995ca7a5589387938671ce5, 0x1270f270ce39ca12c4a0215172792a4ab7d8039942d43843d832042694e647809f3973483200001a5649689095b2a65729e95624e1e4e19c739410a8b93ca193445a0962512a01a84cfb0070be14431cc4835084f30dc3c1, 0x102001d0beba446c40029e84c670153c612d488c4acb3e4108dc19000133265b36312000068e02e7465958f63defad9489613e00006ca995ca7849c3c9c338e7281a01c190351736563d8f7beb6862583200001b2ba54a9e, 0x4d116a134371de4e19481e155089cc26d11932116190000cad6683113e0000692d2b224256ca995ca7a5589387938671ce5042a2e4f2864d1168258944a8068070640f62484f9903623be8cb2912c205e3064000a9153081, 0x53c24c4a06406a4b4accad9570f270ce39ca08545c9e50c9a22d01a84d0dc071be6565f4c83a13380a89c2cb20c258553c232000006ca995ca7849c3c9c338e7281a01c56496b2b2fa2483d8940c80d656cab042a2e4f286, 0x2fab0c188663764b57d2cb5c8178220aa1e507dcd8270880028b07e5964b4005173ba3b4004c4a2e3b44f80001b2ba54a9e1270f270ce39ca12c4a0215172792a43701c5649686406a27cb99c23201900000d1241ee54cae, 0x347b1a61fc7bc2236542085dfa8c5750eacbd84400146cfc844000036574a953c24e1e4e19c739425c3795b2ac10a8b93ca1a4fa921289500d4267d8039828310620002215959a138189bb062002664cb672564000e9, 0x3fa110dd8db96656536a37320ecc1880054a644c800001a6ec8684e1b61ecdcad46ca4c50bc0d15491199bc9a2c36c0038377c4c46d80001a841073659a9374274dc96e6406d84e000a906d8db0002c9b0990000ae0ea84e, 0x517279432688d00680703117c31d99cdf2f6c54778db65cc606b031000a8c8d0db00003654cae53c24e1e4e19c73940e8641da27c484ab95a08545c9e50c9a23429c52f16825c3793ea484a254034fb00703106a108dc0f0, 0x1e410988b051ac00006ca995ca7849c3c0c827c484ad95738671ce5042a2e4f2864d1168258944a806a133ec0621a87013947c5c68c83560a4e1cf8aa4886241880001b2a65729e1270f270ce39ca074320ed13f2b655821, 0x538a484a2540de36db1092420c5479124658d944411a09cbd5c08e80880001382883e4680000d0f70b58a8f21b6000068ef20ce74580db65cee43d8923a8ef85800057a9006d800548af4580b0000258408aa792d8ddfa84, 0x6200006cad9532b9f629e95624e1e4e19c73940d04b12808545c9e4a8a193445a1201904f831486358b381d2d04cc76c681601102200001a03a54cae53c24e1bc3c9c338e7281a03a12e56cab042a2e4f28693e11134468, 0xc8258408aa792efd420a59911891ca85160001960f20547b163b531ee190004dfa45459b18560001582acb60aa0028d0b25c0138000b516f35c2200001a24254cae53c24e1e4e19c73940d06413e0c5218449bf48a8b363, 0x49350b880032a092674cf0480000687b124e0c7680001a1591f0961022a9b1b9b1e436c0000d0ac8fa134371606643d9b90c8258408aa6c6efc920a55cd0886b05e1600003c10f5da3580000d0ac8fa133625c62481b91a, 0x9a10889791f646d684903100109852cc88453e91ccfc9fe3140000d8b41be1323e0ac2c0779061b65c4320c52f62c00000d0f6249b10ef20cef8ea3e7786680bd80001a8f968b3a05475d8207b1243b5b10611de5b959818, 0x552aa031044000036574a953c24e1e4e19c739425c3795b2ac10a8b93ca1a4fa925214004a2540de0740d3ec01c1d5344685382401888e170110270551603784f91518a6e0781fd7325726a4dd9a7371594db9b02f10fcda, 0x86f2b6558215172794349f524a428000e03b39e74ceb9d82512a06f84cfb018a678b319e7fa9b539532344b59f498a6441883f3bc224f11a53ce7a84e4a0478311363700c4001fd0aa6ec3100099a8042a8009653dc27000, 0x1292ae70ce39ca08425a8b93ca1837a5493f4014829206203e81c4a4cf16633a859fea6d4e430753532344b54f94167d25086707c31232088720dc4ce26c90e6791e1e089057cd406200006cae952a7849c3c9c338e7284b, 0x4cc9c62bc658daa013ba5890c2400000d9532b418a9d956a2143c7a875384314e39cb2892bd018941d4004ad062a7655ca9542a3a5b29a5311953209c8e5169350620010e61434009c00006cad9532b849a9e7d90de1e426, 0x50e24c3aa5e96a18a592988d32d9332718cb1b43ea53892188004ad062a7655ca94baa8007c654c824c004a995a0c54ecab510a78270904baa8007c654c8240004a995a0c54ecab53c139442870ea97a5a862964a6234cb6, 0x1b44ca682f8254570002b12644c8001153d2478ae0000661420411e001334fd1150012b418a9d9561ca6898e18b341839631a40015298118a0015fabd49e2c0004578ca9dc4a00057eaf92509300024254cad062a7655a88, 0x95625133469530a6a2dca94c90e929cb51609ea3915c85e5c4bdcdc9bb48e6a4d044e884c0981000101294173020026dcd89b5358bd8000d32b41887253a4c894af82e200018cad50e1c94ea856091851e8d299d33cae0f5, 0x2b800263abd4922400000d9532b418a9d956a2143a9e12018a7c5209f50e6144e19c73965149f126a521d253128991334fb8b71a54d1819689e53d46122a5c60c42f2b81880023d1ea5ec8acdc23c7ac8a80095a0c543a9d, 0x9532ad442870e516e349715351953215c93f20e72b045f137c7912b03d340b1b0731d33a678da3bf47e70ce330200006ca995a0c54ecab510a1e34a9a8ca99007810852a7848253a3f06217ce19c7396512579f50a27d95c, 0x53526cc8a534b107e7c1be00003654cad062a7655a668caa654d4b693f1b672a7196a6465925aa3f386719910000c6569320e4a743b9353206440007821ebe4c80005624d49a800554a9c3b8770000365683153b22214932, 0x956a2133465532a6a5b0758da64538c3a3220003103195aa1d4ecab952a213346553526d31a9e0eb3e21cc1f52894e1d07500018818cad50ea7655a9a9372a54ca580ea1d4000629532b418a9d956a2143c2930299931c65, 0x31d3380d00008094a0b1be000034314a995a0c54ecab510a1d4f1be32316e34a9a5309ee32c984c803ce5a53a3f38671ce594495e1c84e5292d0c880001a0c656a8753b1ea1d4e151d38e59ce5529288e58009532b418a9d, 0x3670ce30ea000069912f737291cd02c73766a0629532b418a9d956a2143a9e0e42403ac5b8d2a694c4653960413225301f47e70ce39ca06a512574433ea1cc2809d3ed4a1159689ecae4610d2a15119bea4486d83ccf, 0x9b9000460620012a65683153b2ad442870c46447a97b9b937691cd49a006a4fce50eb47e9051d4af26d4d47a3be0bd054651200680049f9ca1d6905239a13766a03195aa1d4ecab9529913309c01f16a9d08c47a851f1090, 0x93f3943ad1d8f51ee8f4c84ae18a2bc658daa6a4d89490d164358909b9362684d199c336050620008f66ed239a93410521455c240004a995a0c54ecab51127e72875a3b3223dd1f8f4a1d322661394e8c0c5a1ea5ed1e9df]
private def sub_c_0_3 : List Nat := [0x3973ce7bcf503a0023281093f2714aca19444562195c87295c07c444c8454000108874d94f4fa88895cae000020a19464a4872a392bc4c89a03d361150000c656a874a69628fca20eb3944e0009532b418a9d956a2143872, 0x340c656a8753b2ae54a995352680e8000632b543ca953b2ad4f01a03b4821c8755273965101a00006a54cad062a7655a8850e0383109c8f50e83aa8e9ca07673ca29d2a4d2bceb22b40407cec53499234a6383f3bc3ecf1, 0xa411e84e4c88f747c18cad5311c531c0b22a8ecae4dc9bb48e6a4d004858e6f1df3d3000c08000d72b418a9d9561ca54cd82f7340994d1257339ba8cd590570004688b49ec8a8000340c656a8753b2ae54a644cd1bc31000, 0x41532142adba6e7540001a0433943ad1da3c18a0c81da411e84e4c88f60c656a8753b2ac394a9322a6238a638171c0359151213726c17b9a04ca6892b99cdd466ac83960024dc9a4ba6440001a0433943ad1da3c18a0c81d, 0x3b2b418a873031a531c714b51a0e5d1da3d066814c80254283929d9521acae4d79b9376918909a93401220a2c66c26f2ae3be2a0eac5f5094de84506468118970961982a607cce2ba609839cb00148e681639bb350124de, 0x8d140a64012a152a54ecab53c1ca6bcdc9bb48c484d49a117c1220a2c66c2844de55d418ef8a808c4b84b07e152b7249be336e774791f25f0240004ad53a4ca55cda3a6774002b83a674c0001a0433943ad208f42728f862, 0x8d072e42a853ae2426dcd82f7342691329a333a0507e1994fa6aac5048be26a4df0306cd83bd72e441dd99b70340011ea3b8be6dc0001a0433943ad1da3c18a0c83195aa1ce5c853aea169047a13947c0e9818d298e38a5a, 0x2b902e2b46a514a2010c859caa14eb87585121e0507e199355628245f1350839b37ae1880001a95a0c54ecab9520864e28803a002568310e4a754381a0433943ad1d8f547e9047b02547a6409c03a18a0c9818d298e38a5a, 0xc537291cd09bb3510509012834a33cce47933d572131380000d4a995a0c54ecab53c1ca412dc2e274cb14da1200000ece50eb1e80919ca2c0780f0009b134268cce0632b4bd9329a536c0d4a953b2ad4f072a029828f419, 0x3be07a3d81a95a0c54ecab952a212b89c8d434a0589c000076728758f547e91cd02c73766a0249bc77e9020aa3b3200d2845b72086900003b3943ad1da3d0663dcad0352a418a9d956a223540b0d747e81504a4095e6447a, 0x8f53766a20aa3b3228f963049378efadb53c1c80f2dc2c4ac8d18d243b35e9dbef6f4278ae00003b3943ac7aa3e77e9051d9911ec0d4ad817158f92445723480001d9ca1d63d51fa41476640629b948e681639bb350124de, 0x2b87bc4f37a18e2a9a53bf35c038004ad062a7655ca92c4ac8d181d9ca1d63d51f9b948e681639bb350124de3bf481054d7a3b320b909e7c8278004a953d041fd4d599c654b900095a0c54ecab95207672875a4137291cd0, 0x3be2780701e9532b418a9d956a78392dc5f0588ee8d2000076728758f404a6f8f202a2780001d9ca1d63d51fa41476640629b948e681639bb350124de3be0790551e83204a54cad062a7655a9e0e40396d8d20d68756e1a3, 0x3be270072853ab16240d07a0b192352985146440700001c076728758f547e9051d99018a6e5239a058e6ecd4049378efd1e8331ec6902a3ae1ad5c80b0900380001d9ca1d63d51fa41476640629b948e681639bb350124de, 0x99140a3d00e4c8f1e824948ad1ad421710d295c7a97b3bf3700f09e9bb48d7c38d9a82426810b414a15119637c9008aed2260e0380001d9ca1d63d51da3f40a904c8a3c06a5683153b2ae0c8629b937691cd49a0090b1cde, 0x39a489c00027c4851f12000158ccd1dc240000311e4a16480620000787949106200158ccd1e6078002b8a366740e80001d0140d00001c39c0980001c04c090009532b418a9d0e52ac0d01d9ca1d68ed1fa411ec0951e, 0x29452103204004c880057c29052000570748c08001f6348172ea2e4002669f02e20007995c234b9cae80001a3bcae00001a664798002161317509c13c349952fc14a108008ee0000067c001000038760d2000038a189e, 0x17c2f80000e2b47e80000e01a5bcfc800120378e91d5650da8ee89603806e751e33e000272ce69d078c0000e01b538ee80001c274ea80001c0345e9d200108a1d26a39600081cf88811086f09c13c6059c4d43220905d19d, 0x343da0f0000349ca0e0002704f33841a00214c3a4f8804000901bc1881501da3e1d481cf89f43b8aec2586d10a2017153c43126972a6d1060f84233a72c52acb3e0d299c1f93f4709b50be12c0700dcea3c63b80000d, 0x2933466a4d09b082a6e4fa1193ed1380059cb111022200003470220000431753ec88347a2015d3f27e8c6b9799c8d421ccf116b9d7d3789b20d142c2107eab4d9a1f0014701fbcb07e0010721242a000480de1e683d94212, 0x3444d98ad2045e6ce014d4a826640001084d0bd303c70720be80d023c80a11384945f4a59db334e699282cfb91543284c529f542d2bc809041c1231fc9182d93145a44e00055049a529924548c53a92d9222f000041dac02, 0x14f1852780057a8d91b000220c95250005a4688e90ae44e88a4604482090124800220c892000001c0348ca27000ba96409c3440000681002a3c8ce1991de0a17382a05309a179e4a034093002f78e0e5b306a12489c6f36c, 0x39858e7d30f9a135a9b853a471b1aaa991ee3dc001106eea64002a63987300000d01c8310600041ea2de328c0000344928b000121c227146ce5d3d8000d4839b32710005c9cca4969c16a4622215c83d73a2044ee5d25236, 0x488120cc8f833893c4b172732d382d48c15cca93da2044ebe87b988532002464279206647ba0e36ae5dbc2363791847b80001a038da9b5001318da9b50006b94649033204173b0878c881063976d48d8834d98b4c0a7d8b6, 0x532bf2481991f0671278961ef23183af87140611380f8b11866a15b4e214c1220f72eca179b019aa8f45a8e63f83980004802109922432532bf2481991f0671278962e4e645727b6548811398872e3dd1b38a8c23dc00490, 0x1cc00008426091241224321f0670b9199a24e65278965323982206301e3de30c62a1ca691b3974409c47300060ebe0a696344e42e684d29ad4d538c36a4736907b284fb3709a43b178a6800510a223dc0004802109922432, 0x3a4b9d13a4a630a6df10a814f1854e00011ca6a8ea9b00023ea1cd25340000989e344dbc2d1ae444c60e9299000b05721ae49e002480104890c87c19c332122130e63f204c4f1fa72eba9b534e0b4259bc2229ac2a0b1b02, 0x41ea2ce92e744089d8c1ae310ef854106604ab40c29c00093d691a23a47544e22762a621f20ae218c1d6e018538001224920210c8ccc2620e120b90e61bc93d4ca9c5a4689249d23aa89df23153109240034e0b488907a8b, 0xf62499fd195a2b5c004928640556880092124942ac90000421324420e122194922e54884b19949288d4e0de540168d1013732b485710c138c1d6e0184920011120f5ce881cb8a820cc0956818540000b924f532a702d222, 0x808a680000d01cb24084260e899911cdca47340b1ad712d4890dae002a6666799c99c639691cd15c2f5eb34635cb5c002c90e94890db0799e63a672e000137291cd0021009055435af0916b80001b3716481011900083346, 0x384da84908170ed1c778a37ea8580000e1c747c4714e0e8b21710ce102f1d75035286b317100001c38d64af8808a759c2e2000038084260e80926aa23a02981e3a840d2b256bcd89a134a68a1b99d0086c5415340d1daacc, 0x84cf1d6ba845ae0000701084c0a43480c730f1caaa0b804a68002a52aa5540000d01ca6a8f81084c1d1332239a134a68d2343733a6e4021b05eca708e268ed471ae20521a5e3c5b06aa290b25940ab09664832225bca195a, 0x2de50e0215a22e450e147c6d424840b8768e3bc51bf512400152984308000084260e888d0b1639b13714d2d7416b6e012c912c5550dae002b33d130f2339338c72d239a2b9753e41f6734002bb44c8980022342ca6a6c010, 0x340701084c99a2da8a37cf1e1947a0e824a680ef9b042884c9e222b09788ae17a276a93e91027914d0920000cda929a000ac66390921200151abf2144280004071e3bc0000d01ca28060749a348e674dc1b05ed662c2, 0xa6d0e4271092140021944c50442400024446040491c89bd338b1ccf42c86e3d432804610a73b51240000701084c1d13322339b1ea192843e4f1e2d80c730554719848042381aa051243ec73c015983bc570920001e17f8ef, 0x10039c0000e01a88d888e717a2ba1d282286569a1b281001a8701396cc2f40000d01c0a07b2caa9c568004c397ea84a180001cca91d0e72865684036a1ce00007a64889105259fd8027340039876a7c8e41be000042134fa, 0x17a0008501084d0c9423c78f4248124d54465384703537c554719849bc7c8e6a0935134a6c0bd1f668cf202e7fe39d662c23f27e99436a51629c5408142cc98318458b601d0291420ce1c5e8000f0bed0b0003a4755a1b6a, 0x2c687164ad11e4670149723c8168d101360eb48571d57c8b5c004262e4888e91cd3c86b8f200099d3458c8de6547e5d92ce6042a0f200041eb9dea220150c08e680012c25e494d213039c002230210c85ec0279e86e674cf, 0x3c042132ed026bccdf333764748e02c80b4bd4002f25927c8c24de5e6000074045e4001951d2588ca0142ed0007c8c24de5d00000820b41511a7d5365c40028ed20414826692e00000926aa2302109a0115543639e694cf, 0x592670b92f54409c57a8005ae2f57014e0493554d8105ea571cbb2814e41807cfb9f482904cd25ea0001481e0493556ba9b4460417a8e75f2ca8e93281e60a17399c102b257a80003c04c4f1fa5e6da8df19c592be400029, 0x5c0538124d5536b25795165f63ec6902e2e4388349d578eb301aafb0013497014e0493554dc016542b8eac10858e4d7c90b41310a232605f6000193a75f2000082d717ab80a722384c249714d09a2ed66921b04807814ae8, 0x440205388920000926aa9b0207486080f4133e96c5366320000680e3c4788000249aaa6e00aff3f204c4f1fa384da8e908168ebfc000249aaa6c0832a3a5040e12f944082538cfa1034d9a1c3909c569414c05fe00071ae2, 0x5ae0000842605c3487dcd356452511bb517a60c719729aa1a41c3b178ea6db50353f47556613e000a949f0bd00088c08426049354490bd5aea6d7014e5c5342694d1437339daaf51c6bed423c74c00d57f9e205cc64e1343, 0x6481ee9c2c00b43ac0036f1d6d26a7ac21d6000d18fc6de3f00051b1f83f00000e02cbfc0013726d4809b8001bd34d5914ea3b4801a1375c8bec0019c38eb257a8001253500842627cb5c0f0292e4670e3ac927c0000700c, 0x344b489a0ae64890c0000e0f61ec000de02109a0114e2a350521d1da413515a4dd9a66ce6acdc56536e6c08f06936a680fc1d623c000eb0f63ac0000d632465b63150f61ec0036f630d258c80001b362683c71d64649a36c, 0x6322f03d8e712cc795a4fa7a14d9063f363c0000800f4c90e1a5a184d8755f8c492e2c780001084c4295a00f4c90e136449486c64004328989f1218001bd3626817b02109a192c911f4884b07b17890c2d22239a73400307, 0x17acc80009c3aa749b532244ec880009c3aa74a910e264489d928008049c41a9c264400071b2a026278fd2f36d4d1e9a2f30004f8494d49a6aca6ecdc03088c084261bcb5c0f0295eabec9baff39b009722843e4f1e6f057, 0x59300992835644001795161c4ca8e91c24409c5928005e43ec6902e1c4b30ea8e200024a6a01802052511b1e76a60e6f0e317a4fa69ab25e674992ac93e4c8a9a3431e65719b322000ec599534050d0d9b0002aa0666a2e7, 0x6d50ec85a7d94729140af300024a6a01802052511b1e76a60e6f0bd27d3766e17b84cc893005722f0c9421f25e7004e90ae67216877af1026bcc0000d66cce4002ca5803819b00002024a6a149446c79da8e384cc8942156, 0x8b63b42a0b75b4668003977660a07899a5ce3c40051b1e23c40000d47cd080002e0e813188b3f00015c8bae4644000080929a852511b1e76a60e6a8e317a4fa6ecdc9b133a132f378ea10ab2c95e4ca9cc9d51383606bc2c, 0x55a9a0e3588cc907b320005ecd73c76442f26c4d099c040d105a67f0d93e43a334d262db4c61083878a1646c6680017b2281505bac76980026c4d02f6308902c4692000bd9ae645362680105c8d09b78f136ab9c904d9, 0x64a4500001084c88c494d49bb34ca48189b8ac8bd93e63ced45e9831c73566f2f335ca6e01038a4455a9a2c978e7c85e4016446691390b86c9f21d3320880a031b4c8b61151b0b71da01d901bd228db0490000661420334c, 0x1242891144c909c082739f73e904cd49bb3726c4d029334c1a0445e5458b92fb732668d7091610f1d071b55083c5bc48c44e8d97a2f3000aec488910012417913e6546680000d01d5409f000a4403c7b834a1d47ca708e, 0xa2cbccb93996547558f410918fecf92f300003aa931e00134a6c4d7a87241795220521a5e38351c5005951d5820fed79800920bca8901022899139c279f60d27d2099a9374a4cdc99cbcc148695af235e38741b024566114, 0xe86381a2fc6aa0000842635134a67cd39b150e674d469a6f9cc43205267105ae23325c93318e654d18e9352000546a0b4d00024a4801084c38e914022286a269cd45e6546a0b2500045267cce39134a6c4d7a8724179522, 0x91ad386bad26aa0003a0d85a4c640001084c24a482d73380a4b90de64ad4a010969ba0609bcdc5fe1ecbd9cd5087c9e3cde178c898c9cd000d49aaad769a0a4ce4d45f6d480001084ced4df398293346190299a9341714fd, 0x7366a0249aa04213092920b5cce0292e4c95a940212cd56191996b533a68cd02c67902d2d260e754573e439a001abad20b4889458c17c51845435a0007546bbe49182b9ab80004935648096508f3d0e4ce9a148e6e319, 0x92004213352804258e6bb537ce60cacd18640a4ce4d59a0664b91636aaed1ad1e40b4b49838ae39a00008426026278d134e0b4de0f208b6aa00049490020c95a940212d0986f2d7052670e68135fe688d705a630888e91cd, 0x492000e681084cc946f2d7052a714ca843e4722674cf1b534291cdc6332383b26534518c2d349538000e6c7f021099da9be731346190299a0664b1aa00b468809bb45a4c1c5732500024a4832539a3c96bb9839a00192892, 0x6b941139c632ee9c90b355000f1e2b45f4a89962dc8e4ccd7000501a0411031d048b71592a35a000c942205aa0868a2f8134caed24590b6aa0011120f5ceab510106764c94002d7730a700024939b1fe910965383c96bb98, 0xa9e888fc1d26aa00124c8fa44a70790960210be80d0284ced4a49959a33526acd02c6d55e7c324c0f1c1cb5ea5286e679e40b468809bb45a4c1c571e4000040222223c8305af0009a3340b1949a03409aa83978e15d3035a, 0xa520e000227216db1eb1b56aa00247896a4404217d01a05098e91d5138cedb7bc0a0848682a27216bd9b63b1378ac97b000a03408b924f53215daaad26bc74a82222088a640024f344b49139d262acecd7188684d780005a, 0x4c81111120f3a4b9d1015c44ee5d250a7014000248390120292300900092647896a4404217d01a050994e0f23c83794c83978f1eca8a6026c4ce192ff5ec7e1aab6f36adb1ea1069b33ee2fb3b9f4f3d5a4ce9ab33c60838, 0x6c25d90ea657466de674d07dd22e919fd9b90e98ca83876d9c0000d0d44e5df36100003a4b29900140681172532378052233c8d782205aa0868a2f8134cae664590b014001112e741ed78002202b8e5c834d98be79000529, 0x3ac7580000da4ec640021d9a148e6e17b9b7346672d26327561dbd94344a1418ae6d04a00010f72ada0002bb4348680000e2de5bc0000d5f85bd7d16f0011e96bb2911c6b94cd01a041102d028a08c29d0b5c8be15c351f9, 0x35c239b392805c1d1d19f93f4be9e0057098f1e1dc8b5069361d038001488790f88f4b5c4b32911c6b80d2992105bc2bbc743b34291cdc9b64a0fc9fa742b39e00f33c4c64e937a4ca93556c3a50619ca1bda3ac4a0002a6, 0xf4b081280001d4e5b38002eabf16909c6144ee3d16d3be924001750202841705a250881071f95c6cc0d71d2580758001755f4b3907b082771e8b69df250000084264930be47d2212c0e00480a1e44216b8f8652b454cc7a, 0x69c1d1b448d11c539d8b399a474a6c23a6ea0000700d806da0003673accc07d8d25ca758001d213865972ae344e7580000d85a65800175020284eb2493f204db392804a0a0e932c0f40028bcc699aa9d532a432d14229825, 0x3aa271eb1190982381f9190000388c9190000359b2c029c465b21190001683a34e05c040509750f41a5e3c8d8f6981d893b9a4da26c54329c8e99c9d26ee0000c81014309a17c8f2ea2587907a072f1e3da606b44eceb02e, 0x6dcddc000386ea41c0f0190202861302e0e8169bbd1f276cd9be39f660130ea89c07f0d81abc78769f59b0000e82797fbd606a131e3c3b86c9f5be000a3f0983a02e232cc0fcaff29ced57d4d10d33411d4d866c0028f9d2, 0x147c8381e021099bbb7c3100d4a73c776acd49481331c5ed8eb1d000bfda13301f6348f1364658e6d0620f1dad8a6cb7c00147c839d23aa271eb3776c80fc85b77000078cb107021098c403529cf1ddab3325252910177, 0x70dd40f0190202861333663a5d43d06978f1ec9d9d66ce110140638c4ec6694d8534749980fb1a4b958e80020e078080a1a3e4ed8e9d605018dbb9d2138cb1851330d2ed54d4d19b13418e8006cf47dbe33011c3ed61377, 0x3726e4002be4708e00031d12d24073cd504935008426070dd64928478e06483c7f79eed4a8c2b2762867d3d0a6d3edbbc3909cf511ba8271b3010838f000035082100001012941271a0027d9bd6ee00280a605684299b000, 0x340708610c0000800f4c91061c3554309b1a238d36a8e1ea3750000401c0a184c065ba90763a25a484928ff0ac73a84130f3c9dcd578f349da95166ce3d5a00f4c90e10c26c71b12486a384a0d95ea4c0372c740000d, 0x9a93ea7db776d8f508338f0004ee3d16d330dd4002a63306600031d0200e050c2692123e4947f856a11e793b29cf1e674cf116ec50d9729a93740c4dc9b1341ba8865693ea7db7723edb0430009ab378739f20f62185e086, 0x702861320f36a659eb36f6aa431cb3b14368896e05a72c002694cf2c7362674de9b8786193cf3e522dcb00063a0401c0a184d3ea9b4fb850429c81b537adbe6a35543710a679df99c721ca8006d8f5083390000040122b4, 0x772000d12d2026eac0036c7a889e6c9a21da16911396000e544b52263a0401c0a184ce59b63d472089e6cb6f138349983a79a533cb1cd899d37a6e1e1864f3cf945f72a0026a3b14366895685a74e0026a39512d4898e810, 0x14ef1000010070285a12ff12d4898ec2641e6d4cb36f6aaf0c149f85ecbd800010142b91111750b40fdd59d578600008038142bfc43096a44c76133959a6061594de762b90bac2f72c3cd079b54b6889eb1f20b4c1dd58ae, 0x200e050c2610d4884b37571f4068ec2f29cbd9b63962b80a52d8860002184b31d0200e05087b71f355dca9b71e0026a88612d4898e810070286132ff684ee57b36c7a889e6cb6f138349983c4052b91cb1757720019dc5e, 0x2aaba1d8cd45c9374bacdc9b02f16d0f336af59b7a276aacc81fc360c68313e34c6fb0e91b2da00043dbeb7d0013626817b5c8f1c3db6c7a889e6c9203443b62d85a0a82dd6d2da00025a47c928fea11e7d3476ae3c0031d, 0x722180001010ce3d8e8381421ed6d52276a524cacd13913566829b9b0bfda12f69b8e55d936c72089e6ccfb6def127d09c1a4785984323e4b680031d0200e05088671e1ee1349091f24a3fc2b508f3c473c799ced667983, 0xf62384342685e91024492a44bd9079b5444dbde185a216eade01d5664001b62273441691128b1daefa6caf60001200480900004050c26a3f1ee1597578e259278395b40018e8100702861308671eb689dd1f8f65d5e3a4f, 0x76429d89800a34c4d6d0005706a8d500055146c130260000e20ccf812d24247c921cf515420989ab35e690249b6ec66a1a47aeb902c0860000401c0a163a2196d13b012b90bac2f6649104b4920700001c31d5b44ec080a1, 0x9f0955421f27ae7226dcce57535c5a1fc14ee3c000464787f0fe00092124a3fa8479ef5e674db99f3710dcdd9a8cc8000388af0644324f0a547807d1d9f0954d71a43544da6a2da0485566ab134407e58ab353a4c7400333, 0x49e0982c51ea02c75994256aadbcd10d2a9ec74000388af0644324f0a41628f00fa3b3e03d88e684cca9138f8c0e54ca96a9aaec853846444cc800419a3c03e7c4574ab3395d0b43f82a1ca8008320994e4570a41628f00f, 0x9f09543d88e684cc9224928c1489c78a02d5338458b46e0b79118a0000441b8370000e5c798a03d428000046150889c7800a3d4743d88e68493c2902601f3e12a8ad4471656f23c169338b51e472edb079b320000e20c886, 0x63a6254e02972a002911562ab2558e80057146ccb9970002181c419a3c03e8ecf88ae9552785263a280d71a43544da6a2da2aa88e13b32666c55100a000083ce930f75616d9900063a0e22bc1910c93c290260b147807d1d, 0x83347807d019f115d2abb47648f0232348b310613a33496ec62e8ed889349dccd87880026bcdc1cf37691cd49a086caaa1c99eb3a494ce0527200a9e17720029131d921351d8cd3564e580051ea3b4067c1ae32e6909b4d4, 0xed1eb09e72c0000483910c0641c419a3c03e8ed019f05a8a713399caea678467632421a0961e4161be1d6232e540001e1e523c500000710668f51d9f02185000972a1ec472ff684e59e216a99d33c45bb16e021800009, 0x3aa271b23cb000e59e23b27a8839e2000833478078464691051984c8ba5bc0f026538f10000860320e20cd1e01e025cab96788839a13d446910613a4b763110cfb950000260cd1e01eec91a44184e92dd8c4433ebfde23c4, 0x62000111995306ae9f800012e25a48097000bfd9837c48a41df08003aa271e803f614131ef800a36780f000072a2180c83883347a8ed0178841e47c2512c3c8c488e5fef2de833048af10001d5138f01e80005fe13085ad2, 0x1cf241880000710668f51d10c0645031035c65c9b29c65241c4b48f10c000430a00320e20cd1e01f47680cf872af10b514e26733a67ad704c7826e4db7bef844b0971332423fcd5a8afc1eb846620c21eb1b562000007310, 0xa3a27c6f00f43688e67a9c1e4f10d708e72cee51036164229ddc8004471826e4dd9a8c766bc19a3c03e7c3b208c29d1dd32773175dc8009a13626bc19a3c03d89a203f2c859a9d27880026c4dc9bb3524947f438e5400096, 0x6213726ecd463a0928f51d13e37807d01439181dcc3084edd21981e0533f5c7bc472e3ccae1e25ce16cd13ab027041ccbb90001a8fcb617c46b8f1335733041e20000710667c0862313426c4dc9bb3510e3959aec418ed1e, 0x8ae9562ca3c9b135d881639b93766a0249bcc7680bc48c087643256838f7c79bfa77c6b9949893e4fe80006a5160ddd92ce012fe8003977c41a9ef8002c73626e4dd9a80926f1eb428f89e20000710667c0862313426c4d7, 0x9163ec0990c732218002202b8419cb8840000e20cc579f14792ad01a3a2186f09f231340b1cd89af3726ecd4048c766f310772fe8473293120a4f92cb0a4b696f08410420d584a299c62c1c00057020c4180083347807cf8, 0x1e087af75ee0020f95d54018422c00316000b1cd89b93766a0249bcb2c1acf8a3c82807c1b8528f0f5a6872f001501f94d2cd62289c0b6b704f8000713626e1f306258e6ecd40493781521d3e521a0e42a904171439a2, 0x35a510d68002c73626e4dd9a80926f4001e6570f59e5845168d6a536e7278889ad000aa03606c000441c638c000ae0e71ce000101c5b8b000748888cf640fe80000e19e33c004c54048080050104327a51053224bdd4abb9, 0x54b2c1ac59108d78431ad13e2327e0639f50010523d836218000de8b2210472cb06a27cc5d017720d1011ad35a0006f2cb316ee488ccf99c528d44599b137291b5e7f4cd5d59f966683d45b73716208e72de7181b11e437, 0x9a95320d4f941462e0dd014ae085fd3353f2ccdcb8a87180011015c108ccdcb84608a2a00238b0000426c4dc9bb350220280c7001a304515001e0dcfc4153e950000540d78ae1ad000378473290713626e1f30633fa6ecd4, 0x86ea0148c4f13e0006f08e6520c4d6acb06aa81c5cd89b93766a38c13e62dfdb970d47e59abfa042a5849c9f8028851080008094a0a4010008f022a3d84516929c6a8d6a59fd8001bc2399483135ab2c1aaa07173626e4dd, 0x540e2d108f33c427ea641a9f28288998b836dce808344af33c10cce7f4208d494a756b759005c1507944f80098c6a4d48006533626e1f30620a8d68275960d67f2a02c73766a0249bc27cf598b845169052538510d635289, 0x66cd928630c307cd48009f04607a000a363d04f8001bc2381c329054b2c1a9639b13726e9f39a80926f03110c27d0e9f286b072151893c9405af2570b8085d5bfa10c0006f08e6533626e1f30633fa6ecd4054b2c1a9ad, 0x3ba884005049286a4002fa610838c58001bc0e047329054b2c1a8869a13484f834a0203e819891e862d42c277530d282c1f4c90dd4026c89c218000f401f4046f1a935a62c2218b00148e6e4dba02379222847af0d60e118, 0xa054126751e766c19632df4af1aa2ca5347b1b5830009b74786f046766881071787a87962c8612269612bc5f6e6085220828b4c8061a910014768fd02a3d1ee3d49002a0a8c59a908c111d9a0e3f27957e14486f11cb91ef, 0x378c5acb9b74768fd028f74823d291a08c190738b718a44001e50f2e300018b3f2e2d7e38b0007e68ed1e8f65102e43788f0aa1d97269c5cceed4f732e8ddc1ef087245ea27d48528dc580057c9092100001a5ccb9800, 0x2a4b18d12570b410e2cc377b2f591ea804da7c53f3ea0dab785b46822a97a5b86d0001ca8ed204af1ee0e51f8f41b836c6994645520a539041b4002a90da1b4002aa0dc1b80051b3e27c40000e2a4548002fc0b410ddbb06, 0x444ca1b506d0861a9f106e0000e04347a8f6b826a4dd9b9360bdcd00da27c95a9c1f14b036800a3b1e9704d49a6ac81a4dd9b936e901b329347e8151e8f637910a853aeb2cc5a9b9aaa44220280c74120041c60c7e40989e, 0x2622a0599548d6cb415954000514afbc13e000100a7c5432321dca650a2f0d6cd713e324a9000066d804f8003aa2701f88600093612c364023790686e0dc0010abec88347a201722ba430480dea3e1d57521f670748ea9f0, 0x7d91068f15da3e1b8473df35c21926c2586c80620172218ba81f8740867e9d31522a8911423bf91b0a9428bc92b3704b4dd64a87c003ec49b294480de11cf7d1a9ae918a153f3d18b330089a5851295cee9f05ef16a4fa38, 0x77e8cc4b418920a1142c950dc0012690c7d83b8480de0c40a80ed1f84b0da20971a3c576201724021b8d708e10cf7d0f89e302e9a6a02429abe0aa0740865483700035c911421f29bc534b1bd79a02f291cdc29a000480de, 0x2a8000d7244508534124d49bb3726d8bc7ae5340051f49642c261a25d4be04e09e36a3485532a35c239ea3bf46625a0c490508a164a9520003b8480de0c40a80ed1f2189343704c344ba97c09c13c6d4690aa6546b8473d4, 0x9b948cf9cd02c687c4b49052213620d1e8805c83a09f94c325630005f0c1c09a910006b50fa1f000074d73bf0c40a8aa4dca467ce684952c6258d6a1f442001cb21f086ec9b0a1f000689d581315cc1d0f80035d36c5e3d7, 0x9b93526e94d000a94b0160000ad95d9612c20000e8ee0541886f0902a50961b20129a6ba8f88e10cefd10a7d58d3605e0999a10edd58f40e9100a680003a0a8310de1203b8a943684b47c4720129a8853e9ae77e218b8cd7, 0x984a89928006c2ec96300035c2406f244482e68f83e52c2faa619609a9374a4cdc99d3605e0bb9a14c9109f0001344480de1e2d8510800a3e238d701d0541886f0901dc54a12c362e2804a6a417347c1f29617d530c5e160, 0x398dcc6e00035d47c4708684b0d8b88900c40a80ecd89a1346918f499c5762017264a9f55095489906c6e1f26befb9fa2a24213046e0009b0074d73bf0c40a9928bc2a90ec4c874756c94001718367c93e3ee7e9131084c3, 0x4240000e82a0c454a6e9f35b813620d1e2baf7c21ae755a418a680003a0a8310de1203b8a942586c5c437442a3e6b84714d3e0efd632361b93726ed233e7352680242c7378f95328b487d2c0968b31f4421115e810d6e1b5, 0x3780e82a0c4240a920d42b10a1b42529b3726c4d09ac3d0aec407be87d75227026b9d9c04615c2199a20150a6cd6e21f0008542687408684973a2720d365bc38350b23956a843674c90f8001203783528b424ca17395c, 0x9ae04e083380dc000480dea3e1d4aec4072e5c9102713ba1b44b01b03878e753600010da12b2509a10e20ae7a3c882202fa0e80d61543b4fac940020d5d489c09ae7670bf0228463a40d407d1e0685760fcd20c7361a3325, 0x6d8ce0d24109a93541236000083879b9743e0028f8752bb101cb9724407e5389dd6707498a896036070f1cea1dc001070f341eca06e0000c40a80e8de1203b83715284b0d8b88dc42a8350fb256c14787a4419a01366c2ea]
private def sub_c_0_4 : List Nat := [0x8368f8752bb100b93f43a4754e136a3ba2580d81c3c73a9fd00041b47c3ab386947e4fd3286d42f84b01b03878e753f40008361b4259908ca20a0109a2b975338026e2c000ee43f3e1b00ee0008368f44109aba913813, 0x6d8f5119c1883ea10f941c3903d4904ce9a133c6d4040000d5e984246400e01800a3e5383102a03ac948584c5d42704f0d2654c940051f29c3703706205407612c3664a5c47740364a0028f94e717109e990c49efea7c403, 0x2ad2424aa85808000370620540768f94e64a4ed7207b06a09a01c0484b0d906c406de04c863388842b900a0a9a134a6b4d1a460d1b84ce9b8a146c0cd91cc94004d84153726a4dd4140003102a03a92c8584c6debe0da8aa, 0x5418a039b56d8f526cc0500147c9b0de5fe2196904d88347a2036f07e89d0635e0861695740700147c9b0de80a8cd2dbd41e70140051f26c37a12c1880adf0ea89c7a0d9085c060000a8313cb7ac6d5b63d49b301400522, 0x1bd015e83d66f86d46902a0c4f5127b6c9b23b5c1a224180dc233e410a0997b0f010a0020351f26c37a02bcb2160a5be1d5138d9202800a3e4da028ed1bcbfc4337c0541896922280e10cdabd480a0028f9361bd0144337c, 0x44f16556a580871697c23680c0028f93677f01042896920a164aba4199338ca8999b9374eb8de5fe4cdeb1b51a4f51cfc930c403db63902b936610c597065992ba0c042eb1f21d880a0028b9d83b0000193ac7580028f936, 0x508265d24dc199338e4405810a72053d47363cc428007a34c8f0c0a0010168f93677f01042896920a164a8999b9375d249150875c6f06280c6d5b78fb6aa4321b08607eb70b8a7d07a1344fca6193020003d46d8e41e8d32, 0x64e472040005624708e0009b9375423a450a1881501d80c6d5b78fb6aa4321b08607eb70b8a7d07a1344fca6193018002e4684bfde58865a41362084210aec821b5e44536476c0500147c9993677f01042896920a1648c95, 0x1881501d6c70144b49050b2564889950901a0424b2161317c405000d8c4b49050b2544ccdc9bb351d20979a46a172042a4633248a849fd0d8434414fa135f64425b88c8da962836db2202279f2162a644e4289f864b83, 0x2bb34268cce9ad3486e0971994d510227650fd0e941200103973b15086749d5c1100088113b3363074a070001b8d80aea0d884fb0864416f0a15e8bdf08493dfd4080013e1b0360000c943706203b015b187b12d242a2c06, 0x369314d0007ce6ea0d84b0d8b88dc0c40a80e8ee29a4311aaea55a10c77000a3e4d89d8dc6c1100b915d86d0966b408717048772018222b9953f4026fd00051f26c4ec6e3604646cc774d404935608c1282400220172, 0x921515b000049642c263cb5f02a9928000c40a80ed1f80c4ec9b0ee2161317509c13c349950ee00147e031362763719286e0c40a80ec2586c5c5b03f49b1370f9cfe1dce2e7d44281106a7e3ec21822e2094d085039fd0ee, 0xa3c10a202f683f3648e3be516831113810c28400d81c04207c298b83d8cb8b43b332b3466acd016b360322c76a73724f0f9038000471ae77ca2c59b3a2c8395efbb358e760a504a23c7942a01c00006c0e1e39d406c00096, 0x83f1142c01f0001881501da3e1b8771ae11d015b1b2510cd800e3ab44e43026b6c6bd10a20a0f36a10e6451e80e0fd0fc40418f0d5701c00147c7708e0dc6ba0286203ad8db002a64b0d9a12e40eadbcdab6c2b868826c41, 0x6d86d4152e40263ede83d6780e650603d04c1282d44086eedc2c9f1374526689c8830f626a4d03e49066c3cc9b87ce7f0643c30a512c8e43529c4faa2145308370009f506a7e06400107d57045094000078440b71042c872, 0x1f20028f43736a47a6e4db7b22dc5e41b16e0028f0bc88683d070f94729a22cd3a2cc2dd9d0b7001376919f39a93407ca259189fa534a523c478002bb4544780048e43529a53a511f200164a7f42f2fc770000c4075b1a27, 0xb27c4dd4187b091120bcc1dd3f8320b70786a2694cf9a658e6c4ce9a9370a53d923c4b221a2591c86a5389f54428a5f04a000ad26f0423c2f891ec59a745992c0545604b0002278371685b2584b2c82510f923c0000712c, 0x9232540781f508ebc4c8979b86a2919bc0dc9327c0584650a44fc3b53a0f41f84a0009f50d3cc13e001062107941b80006203ad8d13b6c36a83c7982a5c83ec0e07b6bc07e8f0427a0f59e006e4180f42505a08818e20437, 0x8407c00ae714a8545b80044e0703102a03b47d7236c36a128a708e06a1ec6e02680627dec94a9b733a6788b068dc26b8cc0940003907488027c0006203a89db61b541e0a97201ca3e1d5b184a12cd824801b7aca14dc842, 0x1dc294c8cd59ae0926dcd89a93426b0185fa47942a46258cd1079b5480f81d204a00027c2205b83f2342ca8484a4b0004284721d88f00012037809a271f747c3aa15654748e106a2712400da853bb244f89718923b800103, 0x133a68b6c41e6d58b41e780930000ee0840d1e83ab12c5a1b1b991208a8000de6c6b90a7151a834766a0349a6ac8b400001f40d5aba9a0a4b0002e45f83787700002689c7d81c0c40a80e84a1bc241cc9039f027c5b98b, 0x36af595ab60152d8dd203586aaec0007b756239e82b500004c7d8de120e65580009f007415062026128772271f60724812c0848a8d44d299f34cb1cd899d3526e1c83e73fa1441a862190f929144a9a21124c1bc241cca4c, 0x12e9e00044c89a9f92f80003a0a8310130943b91381ca3f3e1262859fd0a20d4310c907d5d84201e00800a678709fa1b8769a058e6c4dc9bb350124de3e4a453445a5e896430c698b69e12fc74498001428131dc89d5836c, 0x50b3f9b600fa3e9e001cf904d5315dc1b5092459294e11c3713c000836d8d0ecd26fa0d84b35e64a000da80f37eb7133a68888aec002a637e6fc0036c01e1601ab634be9e20fc224d512a24a7e4f000107844378d79d7ab2, 0x88259af0db0009311910303a0a8310130943b9138dba993e601c226c61104b35e1b6001262328361880ea27206db07982a0261287751f4e68f2110260b10aa0e3251b6eadaf0860c24ca0c0f53e436c0014e11c37192800, 0x9b13726ecd49fa00d5d80029c5a1e83607569e00050301e9300e82a0c404c250ee44e40d1936c1b708dd4b70869414de05883e36c0006203a89d261036d88c80782a026128772859fc9e24a8db57753231cf94e500e0fb63, 0x7875018b42586d1313ea41374f68250004c49aa1b3c30002aa482c9153255d238b00007415062026128772271f60728f8db560db15a9b57ac9e1b03996c60981aabb9a135a68d236e1339dbcdc50a1d8bd8cd91c4d06d800, 0x37e165f683f418930000901bcf01cc9fa4540001702d8806e80036c6de6d46d8000381881501da3e3ed138130943b9260dba3d3215836c56a839079b57ac9e1b00aa716d8d1508e06b34a67ad42c682a6729183652a68a62, 0xb736220c279ae0b454a2a5962393c00003a188250db1203780e02aa3e3ccdab255d49327c4f9a3c3d08180f9a0f7d1e4d8a993727f1f34980028f89064a854da8f31bc6e91510316e294c8cfa317354124d49badde1141f, 0x596294c8cd59ae0926dcd4030bf602c258301645b800488a11f040500025a482856172566e8999b8fe80051a616c2c0036a6cc831fa000120379cb22a648e64470353f4b2db536056a0006f51f9f14787a10301e07e68396, 0x11c294c890333a0066acf8084090aec069a81640c41883ee0d7e9f20c61a9063a280e2dc000d29f02426a4dd9b8fce6c18115f342218a51788861223d80e001752fc13d018002e71b637a8faea4f027cdd2b52062ddfa3fa, 0x8403c0092c14aa159ab2a851068482676c70e18e09619206d8d11b4980000691b2360006909e138b90c5890654e64c890333b35e7c0599b107e10cd023e6740004a0381881501da3e36c6f090498b9c5b89c13c34995399, 0x55ca2d0a222837168308b63b8795ab25980e00019b566ac0028f89e1a4e644807b11c6d5103b75ed07dd9cd980c0027c360154d8c1ac460050ee15034500e90d44d286e2a669962919351c92257240006909e13947c3abd3, 0x36a12a6cbbe516831113820b216a12c36844904b8a6a76c6ee2619280c0015b1923240000e82a0c40705b99d1a46d44f15c09547e7c09f498e59cc8907241ec4740629252a689c89a93426c4dc3e73fa0d4310c84192241f, 0x716d8c470358770a9404494faa860c4c023831d8d406000074150620382dcce89e1a4e641309036b47c3d88e80d07dc1af64183c2030000382786939980e0741506216e67413406391346684d89b87868f8900f62384fb96, 0x7482654209719937214c1b9a533a6ed2332b3517ca1469ce0de1c4d4fc32593c1100003e01b6312d24142a5f92b2444ca849b90a60dcdd786ab60fa738100000e82a0c40705b99d1a42784e04aa3ee59cc89004c27e03360, 0x8240020e40b4e50da0da7c8240014280f8751353f26f98046cafc2a92a0f50bb812be0006909e50906d342629489f4b8c3b74c0f4afb812be0000f8d236a2784e51f0eb0227c826654239b189692006d4291b9fd25648d4c, 0x7bc001531d03a000221c4469d0580000fa07415d4a859fd3e413058a9857caf8002bf0943940b876869404148753013111b836e150e95f00043dc2b85000a0e14c1b7870500000fa07415d495f82457c004125090a60dbc3, 0x482e81c09bb2c257c001b516e1280e0620540768f99d80f01881cc846403e8181f8221ed1108e1daa326cd05752a14af89f4bf059e1c224e6ab62ccdd2922be6e4ce91d36da4c1494ea52341153a11d9ef0b0160000283de, 0xa800007d03a0aea400d1f29c3782c16a99d33cb0c4d4fc8626011b7020f41e44533a002094250e502e1dc142c20005bcd903a0a8310b01bcb90b451f29c348da89e0940728f04213e215df3605168311105984b0d8b891c, 0x5a28f94e10aef9b028b444674004d91bcb90b451f29c6d51001f33a15042bbe6c0a2d1105400003e81d05752a146f2e403e004da89f0070212fc1678708939aad8b3374a48af2cd3726748e602d260a05494f1a54a115, 0x160378a71685c815076b8341857c0d89644407e8f04283e3c17b0540008308da1070257c0001d054188580de5c85a0da89c16e12a8f8759b257c07d0303e15282ba950a675190a58510683da6712d0e18e01b19246d8d054, 0x1a46d68f8758302c0ceb83376241cc9034982c00036312c57c0d9bb000278771a21a42728f88e06a83595026806e58552f853b0ee152804fb124ce800a3e1d46f14e2d0e0c4b15f0362c0001b516e1280e0620540768f875, 0x686740009e1dc6886909ca3e109262325ecd8c474036540992600001f40e82ba950a2728f87512c06e48c95236e904ca8412e3326e2f88366a291a62787106269624fc32593af60003484f09073240d261d0000278771a2, 0x540768f875138278da8543443b8584d933a378a7168376259df4900361094291b01ebda4aa3214ae921441a63499c64c380a80005809e1dc68a8f9d0498e59b00aa6c6be04703533a83605a6253ae920db9215282a184d2, 0xa3e2c1cb3971093660c421488674472d415106d054d01e86e84fab533a001e022a07a0b4dd4360b10ee1527d33a000480de20610a7c00125803cdd0a550aca21441a86274933c386969f8604496945c45800016e1280e062, 0x2e31242a0000381881501da3e1285ba200a8dbd750de33a62d3c1ba13ead4819bb14a6466acd704936e6a0185fb01612c180b21280036f120379659c27f4749b532a3f46ec0006203a1282a36f120378152ea16e5711001c, 0x83e7742c97186c2dc0004a35d47c9b02a5964ed7d1c23a42dc7d8136542dc001d25163703102a03a1526410346403d778460b62a98e3c212e262690b70007483101da3e1d67c1ba654278fd36a12d2400da8517d0c5a51f1, 0x768eca480133f4114230a850a1520c00f92b479d228437425e0dbe49a48282a0004407e538bb46c04e00004a35d47c9b02a5964ec6e06203a1d45b86a4409c57393892006d42cfe923255d228412f348b1afd4653e0321ba, 0x6a6ec000b77323ec6902d6d4ce0ea99d00004c4f1fa6d42dc0051f0944ec9b1ae1b80703102a03ab2c5b9385f4709458546cc5704239708a1185400700818c2a0000946ba8f9362760743101c054b2c5b938384be9b0096, 0x73207cdd51e33a000d751f2764d8ce8dc376ccce93350267e98c06d7c8788dd3979f1478d20f401e07e6a4d09267410e19d00029c544d56040900c4d43a0001b0096768eca481fa50b2544ccdc9bb24c07d1e37427df2324, 0x65009cce800138349950b000004c4f2ea0a80028f84a2764d8d70dc0381881501d0ea150ce84203eb9d1015c44eca0581d281c6ec5b8960362f88db1a03e0028f9362766b99533805a6ec0051f2764d8d70dc33a880fcae7, 0x34840e6a315048c405d01f00147c0e82a0c4070251ae2764d86e01f0a8bf0582ea1f689dccb2a5ce108e900f33a9c43ab152064b142c2883499cbc2f90380028f87512d2400da852e677648c952e2e92251591921d4002d4, 0xa3c0426c8ad0ea124e800008094a098750006b86e01c14007d9433333a5717382991f0be12896a3c2ddb30ad16083024bf478a42c0f800038281101f94e20e00fc1984d0bc1484a5ce07c000440b403d7e042094000d74f8, 0x4990661342f0525c9950133f41502d34e56a7e57d01f00109a0c8383a410a0180f84ed2d5aa73620305d3cce292ad4000327e4ad4001ae9f069081cd40493558833563004d2600035c370500b76cc2c0dda275d40a617c18, 0x8302b44b40b7621ec2c2569a423a2d9636841853921656a0000e0a083309a178293a0128c584201ee2939c389f69b27d44946490d260003f204c4f0546de16881afa9f410a7d80f4e67400001c1406b86e01f516748e8038, 0x57e8b91700098a81903000140d399389692472a47b496ded2c002843e50a8e40f526933a684cf1b4d24001b5394c3ce5000570728e5000444eace93270011062244553abd8000108ae0e27c2322074785051f0520e647c25, 0x47cdb0bc14e11c07a3387d4f29ea5dc7440c9ca361705f8a60130587310aaa053d45c362223927788d0a98008321f638d1e01f4067c457670bf0130587310aaa053d45ca1d4c4447252691a288778a60000404a5055c9000, 0x284505d4cce7780845a2235be508002b8284508003106c1355de19540c00193b106c025a6acd792123e4947f72a654120999a0ef26a41c46854df8170000034a995300133942285272380a9c198af3e28f1183489568e80f, 0x8aeb90294f84ab47a673bc1162d1b82de4468b8003106c025a6acd792123e4947f72a654120997e13426a41c2a65c00051e0380e27c232206281720585ec0422b852a0603e8fb4b2e01350307b444d799908e4403b580d05, 0x380422bd1e01e0e27c2322062828fae40b0bd8a105b08c5c03dbab3448b8e9227510084598f9640508000108ae0e27c1035c81492ad1ea3e1edd59a211c748432272168b8a4cd19a8c866788b168dc16f21b45c0003d810, 0xefce6b528fea60000f49a13626e4dd9a80927c103a3c03c080b71f689d582f947c9c426a345f887dcb8585ce29813a7a000101c423e0002ddb188e64a2c1b636f44e8b80001c1400e1264f8206ad4a101313cdbcb8000, 0x2dcd701f1b82c16fbf43c4881d0b210002dc5832a6d47556f800a3e0480981a03e5c1172b50530961790b9f0e6481ab500089c0d01f2e09c68fa2e0269ea17c192ba9314c2b02170d8b8ab5670ca0e92b5000238f82b5, 0x762f3cd44ce116e9c002b5a3e2dd90a2e7250bc14ba33c4e85102717240028fd1e9f046081b529a8091c40297930960c43011cc94248b07acf5119b92000e61ba049710001a5cdd6a40026e34b000cc88c1180013426c332, 0x1e2dd1f20c6d4e44da8d25cebe41b16256458800040722e44002b5724fc80f970724001d3896070a65f83292066b9b7bf20013e1ef426832b469b43985013884bcf02b33a4808b7626a1f80009f13e9ef0000732424ac92, 0x78d018000a535cd8c480de518f197386a418571f7bdf3d88da6cb2e8b51b05c253a3efc8002a52f85f0000106c6241e48ada04408d4bbf71491a454329189814ea4b6483ec691fd6f072045cce722002684d89b93766a024, 0x4772321084d5114dd7c4838cf1b1138b652a9748b25e9452ec888b8646458001ae6c637808426722120b9246864294484901ccbc9cc8447149ce13c8c9f73ea9bc674ba978be4bb7e43ccdaa7b80c89d3d8006d4de1061bc, 0x5ce830dabc87e40027c25535cf7db0bc41e6570f52e736029a382566c2000d73630204593d8a52064288b0000710093d80035ce4408426920d8c480de518918244322e4294732f27329ec07c588c26a68151f2baf7d1ea36, 0xa0347407d0315b09dd4cd077f415230488c10cdb084647a8d23387d4bd2e85c3f2440571139ee13c349cc8b8000d8c7a4d09b13727c103120379463c05d48301e83c7d733cf74ce65c528be3d95f4160f70006c70647a23e, 0x86c9f4d68001cc910490a93446b42d16200147d174f8a3c04007c574aa40c7a4d09b135d3d162440570423978b336453ad411c2e08b00035cd8c5c22377e29481cf82150645c00035cd8c480de22d0662bcf8a3c3d12a903, 0x8329919fc412e00027c3de84d0669b33f884740002b572407d4caea6de40e7c4268326e8e83a32e00000e0a003e5c08b42f8329314c2448642de1317273347d171629aeb7c470bc78e6b57c24b86c5c4f801f00027c2643b, 0x3a4cfd9c170000d38dd09f06b00de3c4535a0d1da1a8117338ca8ba22c2a4b8000064eb48b00056ae480fa995d45c05bb2122ce8cdd01f000ad5c901f532ba81c17035cca44b3106c123e490ba5080926a1d099069007c26, 0x76a9e8b1b0763c92d9c2b5000a60b196300134011cdc530002622b1a2f3368daa304608c003329a29e80051f6c62385b8480d2f1c1aacc3a42719cb6f0c60a113b4c4e21156a1ee00147db188e0f62dc2d1705c8ce424069, 0x75a829ef442a6c5c0002984148280017b268eb40036121736cbd9347b2e48003322684d0003635c80d68f88e0f62dd9c3614f45ee6708b3500d007b704c82a622b1c264c70001636a4c1e6a29d5c4d84002985c4b880039f, 0x276d8c470b72e147a7c01004c78007ae44f5338459a86e01255ab393a4b319c02d098e7cb800006c1183aab5000d2cf01e000147c0f890276d8c470b784d0be0c9703dcb90b9035806f1d4243256ac704e2ea7250d93ec3b, 0x2e0001a920a9a8f79715360e9109b0b610010be1341978ea121951f11ced5da27a35a58db0b07670c79f9000a3e2409db6311d47a7c01004c78007ae44f40a66741886022c249a856ace507a8b6d8f0a6cb9200147c0f890, 0x7109a0ca4c085321723de74f4d84b04e8730a03d90914ac700041985e03d39b8a9f70e1ef26c46512521a4c00147c0f93b1202ddb197072509a17c194980a57203578ea12193f26c29ea6708b3500d007b8a88a1d06c31c, 0x30c084c300001c614c280086908cb80005af3e0d71a4653351880241745080051f03e3789b14e6c6bfd8e51e9f05aa6708b350dc1d8ae42840996b81f00147c0f8902765c18e51e9f0098f02e44f5338459a86e0ec40f800, 0x4c40c0f8a0a3e618a9953001338459a803e2816bd1f746789d0b4211cca44b3106c123e4947f6022e94221b8390aa6a1530e813503153000cc8a9953000a61cab01000b5e8f00f0207e57f88e652c41b00ba57411980985, 0x652239b237c3aa61800197284508004f807040c0f8a0a3e0996ba99034508a980974e2599488e6c8df0ea95300007c50026034a656bcf807040e8f95332a2e98832911cd91f09d52a60028f4f80708c82c1705ec0422b852, 0x117176671074f461980896620001d38960120e67c0108ae9568f00f30c780ed27a99c22cd43b186909d2b4a240d215442477787e5b39850b6ea0ae0f35c6818002be48e91c000330a102503000a36768ed000a3eb5d4c81a, 0x29c8600040970ae14004d88120015485f0be0015892524a0013d4ce2f736dcac2a7622edf0407000038a7be0000c45f00d27620009907253abc5ca80003e2827c03820654ca1206a3c03c082d7532068c5b0a0b7105a2059, 0x4e90606a0b404f288c4ba82c8508004134e89d0000239a1362098006844cc472cb8220010799670a0027c3103c09ea6708b35007c5003820654ca120646547807d1f12cd804cc9091f24a03c364f8496269b643017dc298b, 0x99c41cbd88b2a6ae8949a8464118b23084686d5e2b0a0788180027a99d47a20af68882ed82a4b53ac44b200077ef8c9d9530013e0084574ab4780781f14147c1c1032a6509033103c07693d4ce430e1584046822ae884107, 0x40c37848103316a65cc30a1f041c2da7888909525a06000420838319223e07c0002854780781003e2810318b4301182dc4105a1302cc5d20e1d5f4a0c40c001b3afc430000a151e01e0427c01f14147ca71335ae5a9e49e0, 0x7d2e7cfd4140001d43520c736fa4f1388001478078109f08d0268756ce1a95d39b4f4788f03a362000007b9677e239f0441468f51d920e60a000240498609e0004f8a3c37848103230e21a90249a89d00051e01f3e00f8a0, 0x46459203a3486d051de06524a049a72f040c0028f2064f007c502742853e28fb05464c4220c44497050090d205ab9582800a3c03c0831071011a0a41544083971b10000c427c0123c4349d0ae578a781a71fa4f4ef20a800, 0x548af4560ac000a610a21400050a8f00f0213e00f8a0a3e818d713632e69194cd40482e9ba0a973040d828755161a8e120600011853b3960a000a151e01e0427c01f14147d032744f0c14a71335ae5a97fbc92a67815d069, 0xa53e12ad1e01e6b8d21aa1b82b02323c1aa2b00051e40c1627c02603e2816b9a49a80905d1ae652dd054b98464bd86e0108ae6a8291424aa1d5c43db5161aa0824733aca15d0211aa7893d21465458cc2acf2dc2b056000, 0x440838203524f4ef1440d4042fd46a8400000387d0d500146cfb8d40008f2338469a8354122083402e8203f514e9e9011fc99d2886a04000008c20040000101c704000008e6e023000a8c9192300007c5020604cb5c08457, 0x15807c5020604cb5c2c14202147d3d0d41f041de4c2583023a05b2919d18214a621a80003aaba0d43500001f140818132995ae0422b8520b050a7c255a3c03e8fa3c8b319c8407d246e61192f6469051e29e24187e9d0beb, 0x5ece85b24103c42396a1e98c04020928489b02c64c36634494200009aebda0842591e92e05923874c69a528324840261900000d2c80100000a8c80100001404638c998512a60aa12460016bd1f20e2a5e4b2911c3e800040, 0x192f096bb98516831260427de708470d4001064140f32b947c4813b7a8b8d260421920003520e7842b00001f14147e8f4f8020509030260b0b5d4c81a1581006a4d72c6d4a6a0246e93787d3980eae2081a325161a906186, 0x9b4ba4495fc1942ec182000015385d0ba001264c8085066133f0746128b79ba192000200d407093264426832f7a9b04e8510e48484203f0bc838a0736570798281921c57d3f00e20000f84085e41c5051f158e6cf10f3, 0x853217184a2001280051f266839101f90810661301f1400e1260429903244813b5c6128800c90001020cc2603e2828f8d4070930214c80e27e51020e2663244813b5c61288007100018e7d4fb4e6c12132650b50e480100, 0x7bcbf27dd3609d0e5fb1745fc128000c9a3e4cd072203f207c2042f20f06613090276d084704a72ced4a527a3905d8b1cfb7bc352192847ae0d571be00b4ce077b1e094001a59e11a80028f93b1204cd072203f30661324c, 0x50b2349180009407c2042f20f066130a05aea640d2d1730e854224c085320f10283a0f79d1afaa6c7e9f804e8730a2213c57ec3254124b320400002a324e3240001f0810bc83c1984c2828f9f9266129cc3a349810a641ba, 0xe910a2314f416e7c0b0160010bc83c1984c2828fa4c085321ef53609d0e61444221232452be024e5397fb9f024348dd2e524e0020cc2624ed9d0c39f7ec0497812700016891afa24e0003a1232460002634e05cc4a1786b, 0x6a53500b03578e1a5423f2864639710160002428f93b24f0bc83bb54f458ce4419140f821b20d24a0586a43240290d3e23636c8582f0160000380b0160014809dcf88333ea7dc264cb0e61426d212526689c861b340ef82e, 0x48ccec055040929ce82c1a8b31492b80a0014368104a00028168b987422a87c1e26531e9d188e3f4fbc20000a1b47a0cc2605f321ef10a8514d80f800a3e07c2042685f064838710944004813b24e0e1df94e11ce59daa7a, 0x45cd4a3d2e09a8508000b7310c959428b3a4d99954d92e4f38149090002dc2bbc72eb4354200a3100d1928b035022e6727a3901785539872c1c4f23f46cc42d0621e200001a59f40e200199b353a41780004aa1aefd460aa, 0x46c44d2c2f89065bc3617400012083a445ee5bc0050da1c5b8000162ea0e286d1e284524500f85a2e863d0aa3c4ca4a788e2840000680ea6053c0022e6c71ea900344146a13d08b99c5240003802d4368f3bf730ed45027a, 0x1c680d000098c724d00000702dc0b50da3d098b93997a25b913cd91086422c8f74ae640000f78d744e8a0f7000881cb884832110ba4d514eca11108e4f6398549900010667dcfa84c654123b59a8399220181250c981459, 0x705d42042683240168c32924665cb909518ca05c3bf2842dc148e62e4e65e89903926d5e420c3e91652b913042e1c6a9900006d4f09bd2c6f48fa00081352cf08002dd435e320c79056c220451ee95ddc911340dcce4800, 0x133265b3c3e8000fb5043920001c3bf02d4368f040833098051e40106dc24af48b411529c563200000b50da3c0e0ba84083309880492864b44ccb97212efd46328170640f200836e1257a45a08a94e2b10000005a86d1e, 0x84c5b8253bf518ca05c19005291073172732724fb9fc4ae89c420f72c41105d1741cc0005b816a1b47a0cc262dc7dd2ba582263de2d4835ee1111b2890d8b9d839b5030b70fe0008b2ee51ec5a4a62d8fa0e528255db49f7, 0x99c9e8e4100864a10553987681c4f23667e883085a1e0e2001a94d4414b81ef4fb118e5dd0909200001a588c1180000b50d2011ea900e6068828d427a1173387300002c5d686d1e8324023d42b332e5c0ad202840e0200b7, 0xcc890100000cc88f8e600008dbf8e1000058ba838a1b47a0cc260802dc731ae1b817838c0215524a192d1332e5d9428b3a4385954d92e4f38148710000e00b50da3c5d4200b71cc6b82f0b01b909a0c85778e0d0d408b, 0x6c64da902b417547a15c7a35c3860141984c12814a442e4145bda8b418c55f20a93534dc2227371516633af49185a4faa5d4bc8d9cecbb3d84240017b2ea15e86a271cc401bf4003ab3658c0a9a6f1c2360514a64bd7b851, 0x804384d71364f45ee3d5208573395a1991162e88491f44e401bf4004187566cb1879c6d4900a921200286d1e83212a94b8a6f04800050da3d00a0c84a6f6a2d063156fc2a4095297c8e2885c8a23e002868381bc5d56b8a0, 0x2120006f016a1b47a0cc2629c546a0c7aa405b615cd43be8295a01526e5ec5d0a05363f0758eb000038758eb000cc87e0fc00005a868712125381a47aa406a10508b4f53383880002c5d438ad71403782b838a1b47a0cb63, 0x26d0accc942052911278a9a0e6a69bd050889cdc546c5d8dd929a278e120dbc06f394508000386c66b93d4ce1165ee86d1e8050661311f44e401bf4004187566cb18584f3854b4e36ade0a10001bd481ef136a6cd8e14108, 0x1bc3ae011098f50c89b244154d8d4633b141411c2b2c088b8cae0eb00005a86d1e84d0641c0eb8044255a0de27450a6f0e11a83e0848004f53384597b02c98286d1e0703ae010de833098252b42742ea6f1df5ae3e1b19ae, 0x92121c880a0100280018b5f8168b100002d4368f0388043ae0cc268649105514216e178d7363014240a100002d4368f0388050c85547a1d6280203851204ede32ff518831963c83c4271981420001c41c016a1b47a0c84a, 0xa3c0e2010eb0e3064250b7014240efb633906b89dcce0bd480d9cd40482e8549a90883059c80a0000e05b94202d4368f4021d61c60cc260146b82f0aa924665941d2598ca81700a0000e05b816a1b47a010eb0e306613162, 0x7005a86d1e83309a0100a140100481425fea30b115070acb0ae0285c60280014202d4368f0381d6028201df39133a011072102820c84a35c4ee901b39a80905d008666e15458c179d410a10001542a4040080005080b50d, 0x1200287587107005a86d1e8321299988e2851ea9027a3bf338ba19014093c24848352cedc550591514a84d0c4ae80e85c9e4612004194167c5d000385658570142e3320002049742e8000192bc2e80014c54328400075871, 0x466e64090d26f05d00020f516749b324a44e728002a529652c0000a0e20e00b50da3d0661304a1205d107a8b3a46405010820e1e9e7049a0941539c528351652b9740014368f41909493c3db6c092a6d139a9494e28c8000, 0xb40910c4d42766ce90008000a606d0da0000287583802d4368f17435c1785b8402771ea902e0367350ba0000143ac3883802d4368f41984c128ba04016e178b108e5361242447a856b805d1a9333351c5397297228e533b, 0xa3c5d0554324c0028758710710661304a12077ce40f599c22cd40da9b60205b9992c4124241a94e6e2a7dc8a918f7925a9da6ef64dab6c200794e54d901000204d3c3940009dd205c06ce6a199000240841072a00217d0ba]
private def sub_c_0_5 : List Nat := [0x3eeb29458a779d410200000b40a1663283a47dc002fa5f8168ba0001d61c41c016a1b47a0cc262e8020200b72c4be97e05a01000286d1e1550c93041984c1282484845e6a4090d27144824548c1167f6671c82c40000b50d, 0x8514d80500002d4368f41984c1c47580a010ec9daa7a39058ca104012077e3d13b72c5d02d1fc6ce020002cc1de2b8fe0005948585417400002875816a1b478043b54f4508ca8ba7641c41c41984c128203981b82dcba029, 0x76aed1cc08e4f4240ba93b2c6b8cfe05a0f400099a204e28383504aa1a9105514c21141282c594af1482487a0e2ca5f588e0f4000071870e20000b01f0108391006a0714368f4190949ccbb50476a53020000833099ef10a, 0x2ea0200007a02c07c040384409c50706aa1b47a0c84a0813edef0eb298420838f8a094162c8902ea1112bae38a46cc24aad080002013b54149e87580002c07c040384409c45020e3f34368f41984d1ea191330141003d402, 0x30032c850cb00133265b412140016b8a0a1a3781c3636d85a0a720f2c54818aab45362e8848001bcdd4ef8f52da390a73630f40006f51f26c539e4b6377e41c200001c737e3f8160000580f838010881388a00f410084ad7, 0x3aaf898c4d91542a4b10513534dcb92ee71519e3603d91897929b2446d1a028800070b5c500b7a1b47a0cc2678e3780410935c4d89bd209a8ad2a08ba6f647c70a8b4180a52227a2f6c55bf17299c2a49a3e46af0ec85a7d, 0x29cd8ddf85620f23c288001bc0e00450d4c147a1341978e1e96b8a011e32d138516c65a1b79621386d43d990310144002600100e286d1e833099e387a5ae280478cb44e570250de35c4d89bd209a8ad2a08ba1c2df87320c, 0x41222cd408f0014368f43283309a3d0380100585b85192123e3fa4439a1e8c20902ea4ec4708f19600047b6c41e6d59cbd60b47f04780044089db789c36ab31ea05a2e823c002854460e20107a0000e0040de0801463d136, 0x84c0e00401616e1460108e64a2c1ea3d621215de3a8423e880ae4d9650f39459870000200b5197e883085a1e23e0001c00802c2dc288e25beca9139d24e2b28fb9090014363d0b76c68b8471750f62a8479630309ea6a4ce, 0x45e6a682a738a51652ba430011760c102a03408480de790efc4f0d2092e64d4b8a4e722a2fa4b48d2311780021842e45a0800122d32a9e8bf22a82049088b11030001200e00401616e1446e0b07e847d581f70014368f419, 0x1f642dccabc000da92509c54e0024627b49737c84396512002691a190880d3d8001201450f9b5a1b47a0c84a01005a8223308a6f1582c42401252380001005a8f426832240289e4070a31030b77903484e39941013164049, 0x7a8af1459b764116962abc00020841c9f5780026bcdb9a13460c4568f494e6945d91f4068f102a044486f1a97149ce4545f512b15232bc76a830ea8e379c928da90b7aca24004d79b74068f10212037962a4676a38d792a7, 0x8bb06081501a046b8480de578efd178494187e8d4bce7149ccda9bc91517c843781f642dcca2f00117647c18a03478814562246b8480de11d50d4dc7a5c1342694d59ae94e6a4d19b73394484976b37cc1c5f3c86f5b9bce, 0x1604242bbc750847d1015c72eca26ca8b79c23c000380100585b8517e847c0939923e00065d0da3c02a1941984c12a3d0510700200b08f12061d220aa48c790fb88e51881921a0ca326d523c5f45e994deac45b816847800, 0x5980a5f5ab906aaf000012732ca8858ae86c8052180035c239df9f700023e3d0380100585b85183123c659871b82c08f9bd0006b8473c930e0011015c9b2e5c658008f40e00401616e14686d1e84d066190cb11e6b89d8dc, 0x37a00167c1b16e37121bf4440571cbb2815090c004f802115d2ad1e01e1441c00802c6b84722e1704622ca3c5e0c4000298788bc00047a16e910fb8b0486af167800578da95e0001b8fd0ae2df5089105ba0c3aace016aea, 0x4860200b0510702dc478906c62399e1b57a8db1104d95a82a20da8472108506b9204c78203b3e000dbdeb35586cce1008ae6780023d13b1200200b2440910c97202648600047c7a0700200b0b70a26f567c32836c4058243, 0x8f423cde890276d8c4724384b06217d1e04cb91f02787acd54da8db7a9364478008f40e00401637a4ec4836311c23c5b851486cf04e1b541adb1ea3554413656a0a8836a119f426832f1c1aae45840a59fa430011e8de93b, 0x1386d6123d44133666a3ce8bf1580c28b4a7378c19a9088e299c88e53692962a439074dc984704f60019913026000204a7b4860004803801005a8fc258310bcc393ba3c099723e04f0f59aa9b51b6f526c9bd0000e004016, 0x2cb901c363391338459a81b423d3050da3d066133c71ea2dc28a7b6aa4d19e48b87711834180412bfa6a34e03122a6f1830d0001990766780001c00802cd8ce44ce1166a06d4dba1b47a0c8f511e980250511b6dbc73100, 0x418755bdb185988805485a352b28609900007226708b35036a6d88f4c14368f41984cf1c7a84a0700200b3635c81a0249a94e6e2a7dc8a7bc9ec6db6f200270da9903ca33a6cd373941a0002272164c9b63d936a9ec00008, 0xa2b90d7197276664cc42683347e901c80946ce674d43200905d190000240478380100585b85137b434251753bf478e4426833338341ae27666690402367350120ba3201a00019044eded45b3962a11054d049286400037e, 0x5f0cf91397e000441c4b3e00143681a7b0006a539b8aa0b09e108344146f4e50008126f4de80021e441ca1bd0000e0040166c706428cd71749ea6708b3500d007b707150e13617e484ee0bf0000d01204808f0700200b0b7, 0x4149ea6708b3500d007b8a883115aaa9d13ebe0c80007bd3ee9b3908846d5aab6f3200003409011e0e004016488120c80262eb09a0cd1f276d8cc407b2fc2a6839ca4f60d0deb52415351ef2e29f74d84fa738851854ea14, 0x9b65515abd767295907a8b944db10115c7ea1a0000683202400401611e665720690525f81c0b70a2042133c74c07285e1ee0b44659fb382320014c20b394000bf06812023c1c00802c098bac26833008cc83578ea1034990, 0x3200006e3057842b1459c22fc0001c00802c2dc340511603724791f44057065b2879ca2c8c8000700200b0902fc1a1b1c0232e1a0001902fc1a04808f0a20e004016332b90148692330662bd1e9f07812a9daa1a03e2899f, 0x354000d70dc6ccf091015c10832d9442114e6cc5d4d40486400006811e1441c00802cd8e011aea3d3e00850d01e6ce2bcd43540905d17e0a46403ab7b9b229d102d40a40005b8b01b8f8d4586a418675b540f61e42c14c25, 0x7bcb8a7da66108231a33665166a8000350700200b0b70d0144d70b011e6aa8f03484d0be0c9a878e7344586999c5c93d3995bed48861ad5b86a8000b735c2c06e00f33e6414586a4180d99436a78a57085ae784a0a434ab9, 0x7266a8001e441036ccf8000a41a0478510700200b1ae3544268f010a1a03ccfab5320ce5459900001a2134192124240010992123e3f8922120003405135c370478380100581a9aaa1b4781a4268326a045cce4f4d49054d4, 0x35267dc5246915231258fc0001a0478380100585b8510a46411751fa411ee2a04a415478a4cdb84d06484ae47ae3f14d8697322e8cf983352e290105200080a451d56aa92d2548c19c8080048a6aa92d539aa19c80800409, 0x1b8464a4a716cc56d4599d6514341451e832148000521f86b88c8484881a0288380100591015c44eca1cbadf1505ca30426020524000520d023c1c00802c2dc28a2e6c747e9047b8a81290551e29309a0cae41f812024b99, 0x2c3f113adf232042131092e412034c0278e0d4848002320e00401616e1a0288b01b814938b667e8a2c092b0650ca8858fc84d0648482842456c34c0278e0d47e000a3d3e08c4419af0407e0000d01441c00802c1487e1ae, 0xa1a03e28b8a3ee23a1c0484d8574b944973237cf81712320000700d1be37c000fc0d00e20cd1ea1b144c39f7620912301090001a01c00802c2dc288b02323f11015c44eca1cb8a82130663051e5794347e0000a21a01c008, 0x702385c0680a2f7c5b909021098b93997a26b9461f70a423c2227325d1652ba58a6e44c10c5a9062a57b8b346d35c1606c292be0aba2765a9c436000812684a480055146c1602c000424084261f8148340380100585b851, 0xd80b22d4614b116442265708168190a99ae7850619f86c42d259aa058000241f02e267c001a26f442c430320008f51dc594ae960898218cd20d7b8b34ba0b2398323202e5a982c001334f69900000c9aa0320003f004016, 0x3da79d510df97e7bcd080097ae34f78f6420facf680001a3d87b00015c934854a45449465eb8d1446840010b09892d7c0320004648481084c3f0d70520d023c1c00802c2dc28d1f3ee239220485182e0ae9727bee646fbd1, 0xd8570142e70d80007e00802c0e0470b816e144341090210984782c4c0f1c34972732936141b55085b8251190a4f7c361c946c6a47bc5a4ae94ce645993c21088b730d8001ccbc7508041a70748769f4c04a374c68646242, 0xd05c9cc8329245b8251191f86b82908e1706843610c2227c0cf8df7de3cd063c60d8002144a497a7b4f80005449b651c5971495e9bd041ee7b40017d74c7bc7b0df2220008481084c23c1626078e1a54200802cba97c1b5, 0xcc83b0760001d885ca40ec0029001088f2fcf69f0001480040162120421308f058981e3a840d20e05b8510d05c9cc8329245b8251191f82e088c478909f65f9ed342000040162120421308f058981e3a840d20e05b851, 0x35045111d204149e81626078ea103483816e144b9399065248b704a2327c0beba63de3d9059ed77090a5184d7d90784e89c18e4288a00001c2744e8009a9375fe35d13a274004d40ed29132981404da90620b00104dfba02, 0x1ecffd059c93daee128a37947165c52571ee0b00027d8910ecbe87474cbf8181140004240842611e0b1303c71f86b8340510d9480d0a0a9b645120a7d890f68d786c0004243401084c1b0d080802c3f14d8ba11eb826a14b, 0xd0144362202b8e5c360000d01450f82c91e020be83802c2dd3891f72e3487b3a60d80008481084c3f03408f0700200b0b70a24641604a2dc981e3a840d3248b93990641b2012f339a7dcc41425c14813d1143e05f5d31ef, 0x2328be825052427251d9838b54de454524a68cd01c9e7ac8c0d01190003f0848100710094d8ba05923c0417d85e12a1306811e0585b8512e4e65d30323de3d9ff9193066a64538a232002459c94cb17c8c8007a887c8a000, 0x5c02e93d4d42966a08a11919c684d7a2f3da5c8c1ba68be7bd3289d22800204a893da0000842f095436135042428ce51a6c470ee0d7800732f58691a1000144340fc35c450848100710094d8ba0590bc2550d84c14847808, 0x2400001648f0105f48481084c23e17a6078e3f0d70520d00e00b0b70a315917a532e4445d329b284b80f79ed4466de2fc5a4ca3384e9190014801648f0105f48481084c23e17a6078e3f0d70520d00e00b0b70a30094d942, 0x2227906917223e58917a4740c2e00011405923c0417d2120421784aa1b0987e1ae0d00e00b0b70a2466821212409e8a1111024348b9406092450001090200b217c260a41a01c00802c2dc28cce35e22dccab01a45c890049, 0xd00e00401616e145362a2a0930e2b22f3009b929a8f2e51a5d31153cf0011ec24a7447c004c2982a848c8001704505c00097f2f65f2a2228000848100590bc2548f84c3f0d70520d00e00401616e144361143ee239460b8, 0x2fa2e08481084c3f0290680700585b85174ce68b913145e148000b811e4240802c85e9803405123247e6025054250df5055390ee0901219bc47c002a5328484002a5326480000b82120421308f0590bd303c70954347e052, 0x70000040160701445b88f0d03f08481084c0b247c2f4c02e08f8523de3d83602ea9ed39cc9119142394d9425c02ea6a18391682132981404da90602c0005f4d70303de3d8d2afe310445f58d20dc1b00011f0d80b247808, 0x9a93382a0ba0a21a0e807b9906912606c00040c293de84d0669b33f8841a0003321e81480002c03f47c0401635c294c888e6381445d8510000382885100003696956a68144000380a20e00000d9c61440003807000006ce1, 0x1ec0b00fd1f01005a912f23de2e0888f411c3f0002df65489ce92716503d00002c03f47c0401602434975b6a05a830eabeb6702385c0005633347f88f0000b00f80802cbc85bc9091f24a3f9562aaf3dd3b01a68910c1ae8, 0x16ebacaab010d07426a3719906912603000123e492844891fc1601f01039c090d2170bacaab013741a0e84d46e26905c0000112423f9831752487fbcf60239e67051654d0ce90e70000b00fd1f0100586f8f411c3fc001a5, 0xd000004016a445598eb01a6924247c928ff3513d1835d13385d0510d13e08c1a40f614400008a452423f98391f249743a70d80b00f81684c574b90e70d00001601f0100581808f1ec6947e48f9251fcb8a445082e04f013, 0x2d23e4947f488a10344f87bc028e842683293052d360842c16c4393aa031b50120d00000700c018000063a674623c0600054a5fc478000112423f9839246126f48f4881443602c03f47c0b1034648b9009ae63cca99c1fd, 0x5beda8f11d5170ce0be82d91eba81488f00037195bf417c881940b80001441601fa3e0200b1ae14a8b881cf801423c000510601b01601fa3e0200b0682fae98091e21a4da9063eb11ccac5f0c76861a0000510d80b00f808, 0x3a02e00002680623c0002c03f47c9d890010059b185674ec71720260d00001601fa3e020180de20a4d96b85692123e4947f306ba0180000d80201806811e049d317d92123e4947f306ba0180000d823c5805105807c04016, 0x830ce42e8300000b00f86811e0200b51f2762404707b29d24247c928fe91142183a68ba05b8b89f07811920180ec799c0e700123e3f808925240c1ae802c0b00fd1f2762403408e0f6a129a24411eb90a7426832930f74c8, 0x5807e8f80802c145170b80000b00f83086d47c040161204ec3414e11c23c3dae41cf242478b80921a414cf83c101d190680005f4639591ce0001601fa3e0200b0301204ec3414e11c1ec47ae41cebc8be8c759acdc329d2, 0x2c2e0d71361b81443628b3a42f9b3227236c68040000100583402c03f47c9b0511f81b0d70b01b80c21b1c2650674211e22b8ca96fae73aa42d3c3c50d8001102711f8000160081704156b85692123e4947f306ba05c000, 0x970a5d4fc259349f6434854f20200000f22846537aa28b330140a828661440011423207e134194990be643de9f74d939c2809d0e6602814e09f2308300000b00f83001040e7c3de89706624cfb4da0200006805807e8f808, 0x4886d89a9251ea5ec161f22c6d48f02d7061350c902499cdd045c046e05f8d70300001e1800300005ec1602c0004415582c0000b00fd1f0700208a11906147a7c01046515d2a85198650e6043a524a42511e39d52be5807d, 0x1ea5ec2a86c0f0144000330a10303c0006968003600057eaf9270680000427c2555291b428800a3c03e7c8082284641826f544146a64c0528a4e7f282908a14180002284668f00fa1b3e0044c32861de6027e8605c219858, 0x49658da90789a8c44121fd9bc2e00034b3e61e0004f84c3404344659f69be824200d80027c5004aa1a00051e01f434084f99fd53137c4d89494150a7089d06c2c27c8301464128e8db1a12b48622b1a65b49b0c21a06b07c, 0xc28f50d8a20e13d80f0213e40405150b0c21197086741d22282a0b0ea26a6fa993fc3406c1291a92e4678ed2f14982190a78c37a959d71b6762699df3c67924b17136cbd8ff80aec4979a0052ba4288006644a87f800, 0x4ad1963507d4b8a3e5b8b80001628f50d8609124845101f3e0040689aed48f00789a8b5c1206c6e85fa6f9ae45c1b0002984381b00005892147a86c5101f3e00427a1ff338458bb6e04d8cb9a49a80905d17ea44071ba068, 0xa801dc0005887547a86810488a124ac8e53a9a61b45b4ad1943ea5c96e1dd479b68d446c9a9245d83d4139f26981dc00425830988848000a34793d80fa1a0427c80886108cb8433a0f09e8286c9fd53133c8e53a9a61b45b, 0x78f1427800552af82784f000949de92b0000896b8df2ace8dd09f9254000189072520896b8f52f67f4900df2ace8dcd9f9242001a59eb240000070220440027c0263c0bbcbd87d23e0019912b0fa0028f50d87442542077, 0x5ae8b8ab299034dbca5800011010c00fc0e6538471595a82f8588008121cc3980021ee0039800010a14849214969a13f1d79ae58da94d40488526f1fd2404a80e4043046005bcce116330d407325613d210b163cf09699b5, 0x45c484000084f53386697b0fa52c589ae024c6090800826d74588000110e85c1d706014542d1e01f3e67f54c4789a03bd4023ebda8690989b1454ea6294e9f49084f4f5338668b103852d6b9ae65213c0051ea1b14577826, 0x2c6d48accd40488526f1202e20896b92a7d6348ab03f7426b8fcb46670748278000100780e40416e588d713668cce0e91710005a117162000a61131590000208fd1ea1b1453d17b1b33383e8cd6f44840e40416e1ccdd94e, 0x36cd302f95c1e6b8c2817109e0015c1b22e2000283dc0a000177907a3c03d1e11f252b5c7a97b24058da92fd9a90110a3e6242000180510110e85c2853af47807cf99fd5311e2680ef43484c51a8047c27c364fb0ed34921, 0x2fe0003f096aa45fc0029d2e30a8b88000b0a7525bb16225c4090d205ab94b8800921255428b8001478042852e01b03b800a3d1361d05106003e86cf90102e1429d79fd5311e2682121dc278585de0c48392192b23892269, 0x18e651a508e328000072073280016bd2212cca4c31ae32600226c3aa1b14407c4132464e6f9247366d91005f1ac648002e449e6b89b0962fe2dd9c1930010e8f115c1ec3582f85b36c49074a4f0a831cbfb313240000717f, 0x84b0620585849f37c9219470a6d98405f3240028f9ae26c624ca0000102e28f00f9f213e0d8779fd5311e43a06143628cf82e3104c926704cb5cc9b1e3286b8d220d670b70fd04d78a64800193158b5d174df736618f10f6, 0x34200027c1b8740c28f50d8a20205c1921e4072022f22fa6858f1af49eb90639ae26ccdcc9000a3d436288260b058a151ae26ca759c1af00147a86a441550960c24f816160d08000102e027c1ba3d1341800fa1a649220aa, 0x3262b20a39b3c46bc0004f8361dcc928492347807cf90113faa623c89b0e81850d8a2684d7cdf2486d82f8d6440571cd9a100147a86c5101e02127ae412ce90d713632e5f8d78000100c40e24f5c8bc8be8c72fe6b89b337, 0xa988f228cf83420982c2f64ce6bcd901c808bc8c3b1e2c46ec9b1a4160b70d0800a3d43427c1b0ee03e7c8089fd5311e1925092461d425496684131af0b0bd933c519f00896b9937922dcc3b1e3486ec582dc36400018cdf, 0xa610e9e30005ec3e9af0000c28f50d01093c131af044b5cd92f22564ac00008808608be9112565c895800532068ca36f3640000401c3de6097917d7404acb91af0010ea8f50d09f06cc928484a92c3bc9101f3e4044fe, 0x9e1dc359d70549e05c4302e109cb885886c194db11b2483a46b05b1f44ecf03704f422e6704f000b5cc9afe16e3e80004f8361de8f44d8754367c008324a1211c9184a9f9259a1154908958319be650d7cd73c078c7d077, 0x3483726a0241745f82c4125a8a2c53bc21f40028f50d8a24ec132e40ee00027d1e01f4367c4f90101aceb82a4f05c219c270b01b13e4fe86d530b8a6791ce543917b5e258cf00135ae3bc3600006147a86c5101f3e00443a, 0x17cb50b88002781de8f50d8a2020a5962038558a580085306d77d400b04f00024409e9f036030a3d436288081f4070f7c045e45f4b11ae26c2c073ba62560487380001c4f0958005ae1b027d1ea1b14407cf83263f0b11ae, 0x5d4b70092675f23e80051ea1b1449b1ae831094b08593761619c9d21f400027830a3d43628cf80101b03b8e785306e1993c78652cd7136349350120ba2e23e8110a965301179111160048958e70000200e1ef8085f5958fc, 0xb2cb1b3ad23a43e8002d75320699488e7c2d90ea8fa00147a86c5101039e181d70ee3e8b140412c070d90e700039e8f50d1f4bc85b99412c3e8004f83493501251ea1b1449b1ae9f2022182859fd530eb87709e03c580fa, 0x9be0203151e01f4367c3851f441c3618604c781844db35e118283c206e1b0000e79be0203151e01f4367c09670a3e88386c326098f030835e5902db675a4c284e13c00002031385a3d43628c258310c0eb8fa04cc2208827, 0x31617c2f800220c7cb8800a3c03e7c8081cf3e0f00ff9fd5311e1af04c0c0360c727937c31051a1a41cb240715899e1b39b91c804f10f61b2584b2000826d7cb08005aea640d37128a6959588e68453dd09e21f40009e0e7, 0x32e6914c81a65335063896048c685d3743aa2a5e2b1e8211101800006039c924df01018a8f50d8a24f0360c71f45902fc303ae17c000300d831c9e0e724937e8f50d8a203e7c00804c7813d4ce2c90c0c3bc9198b0ca7171, 0x5a6ee1b1d24fad1a53a6909e000120ba35c3711e008920a16488b80be60a6708b1986a109bc229841d102275a8c60e905f0006b86e0081700700d329642e2cd7bc242817c00030a3d43628cf801039c314df24817cd7136, 0x20e4a4113521eabfe6a1200a2851f3404060000112d7746d08f13a10a20027c80806124142cfea982e248a8485306d3451ea1a13de19d723e1462880f9f06b89b1a49a817e0201c532ca490adc132160b1ba5240e84951f9, 0x6de1b0000220a2bfc2880001124142c913ae0780e2e4082078000b8920a1648a848370a539a6885132286a5f78707c2f8008350a13404f0000228f4f99f003c81a320612405c2853af3fa48d4c5088f20d91f09e52c311af, 0x11241428b8922a1214c1b09f32007830a1a97de1c1f08817cebc0403c1b0d7cd76a4ab4de38535025c360000102e20201e0a324142c915090a60d84f99003c1850d4bef0e0f8443aeb90ae88f684bfc76b2c8114ccda812, 0x305338639af9ae3046612e03c001721626c623c638000d8022482851712454242983613c184c801e17e2c8c7a1a75c0f0511f4b91b188f03c000d79076a439dcf3e89a83e87d00054a5607d00069676c7380057e8b463800, 0x8217c0047a060022480b850a75e48a8485306c27cc8a1a03d2fbc30bf07c2201e35c4d89d8dc55ad493d1af99cbbd738cd80703839c0403c0000449050a2e248a8485306c27cc801e0c286a5f78707c2205f3af1e83601e, 0xe8484000460103fc843c25160d88f9a81164840002362c47c0001a1f8b7dd09e21f4001658dc010189778fc154be8362850f06a66d8ce08c141e103719c0005b8b04730a0b92df654430eabc50d8002020966520a80e2cb, 0x746bf01723950a3fc841a99aeb546700019c3e80d2cb1b8021d0afa3c4570143a38447e9f7822242a151cc1a85013cc6c29875339380ca19850e6b8f62543d8004134584a8002a4194328004223524851cc2809ea7978c8d, 0x806be8950003c46e9d09f90d4bf1f5c03254000ae8b71e82c0091ba5d43d80000803c6ba3d13627617c1850d094106640ce9bebc977ac11602a83628518b338459a827c669660126d4de01e06c000370040ce1f43d8fc86a, 0x2a04f0f11ba7421a9f5c03584bc58f13c0006ba3d1362760200f05f0d80a87d3292a0370183a33f27e9d0bef2b846a01b391aca2c543c22780000401e35d1e89b13b0be0c0360f60c537c9506c0004a9d19f93f4e85f791a, 0x5941101b1a81173388fa7a2960000406c054078d747a26c4ec2f83027937d790fc27c3d19511a3a4755653ef8064f0000b001017c7e030024788dd36a418754d8acc8064f8000080d80a80f1ae8f44d89d85f0603e80d329, 0x279434250419906a4958fa034ca4a814b74257090b391aca2c543c20d8000d4921088484000fa1b8020350ac5aa8f26bc1a1fe52c000089bebc85814b02438895c374729fc330c55b33386412b0003f06e2df65489ce9366, 0x7467e4288002b8469718ce0011e83600845c1880f4df1ac2381850d094106640510a20000447a45c1880d0511b8ca4671503ae6a4a5ba12b8b8c90851000d08a7ba13c43580001e8f40c0041ae26c4ec6e05f0d81aceb82a, 0x790349cfd3250835890af140242e1b12b0014c925a4d46d0da214224f932226c4c01e9b09080001027c2684391ac20eb8d60001b00405120ab5db18620a20003601e8f40c00422e0c537d4c81a1acc9428c035ca338dd3a1, 0x786ea52f92b0001b082b6379241c0406203c15a3d133060485cd8f319c4840006c6c6f24838080c40782b0302566d490c140246e9729210006d490a012290d8921b9216dc4908000d8d8de49070101880f0565fe0c1e320c, 0x2b0000a5b529a852c0029844a52c000080d8415b186203c158183c920e4842112b27892d4ec143fa7207acce25222dd89a89b6368908004f603e21a01889126252644fd07e83d052780013d80f86d10220a014c908a0fd05, 0x8745c5428ff504d4a1ccd47d80908b1710001882b4fe8350a1e8864218e6e1115c1e69c1b1143418840923812e2000311089fd0683242209f0a61d0aa4e0da21ac4f50659000363010048693c85ca0ba1bc434721387f94b, 0x105c4214c82b0324b8800011435e492b27892cb88000a21b00f47a060020829336c615831121a1a5d6641582c9050649210005c52684e8510e6260ff192d48bf4d430c324002984526180002368a5f8000562c81897fc29, 0xb25c4000121a46e9729580001b00f030010d8c2b0622e25626450d79241c9593c8287f54e9c81eb3389488b7626a26d8da278000b886c03c159b1851060020b21582ea108009580001897fb9f2c85900006c6c6d080f030, 0x3240004f86b3aec4a46c3169c91a21c1b21264800367598270eab0a78a12218a4685306c849860011e89e08e2421b00f030011436019582e2b905b86b0549e188be913e75566171001434040629bf0513c10743062e12c18, 0x1334ec99400131d15993000020c9ae416e1ac153e96227541eacc324000b8cc80851e89e08e2421b00f0300106184f992326b903582a622618000629bf050c98000d84863d13c11c5c4214c830c0c00419218e42083c31, 0xd80c03d8aa85306c258e89152343904b000d382dc3767213907a676d8c25138af6de3a0005401f82dc251a9990109661d21387559cae543c11913a9d4c4db246c561e664d2a2861d0651ce45b4860dda93e761a55c2584b, 0x5c6640428f44f0471210d8078c3192096b926f908596c2c550185fa12c004c8084484360300101aceb8480964227f2398501914f42291523427b950e85edb39631de12c0004a01075cd48480d73202147a27823890851, 0x634328002851ff22a469630d6a117e993000d9cfe2cc2c62707f91e5ca4780033223c478000121a40b9729860010de2184e49a5c40017511e23c0006c060020b884299012c090d25cadbc174378868e4271081fef14a584b, 0x4ae128ca000f826f8080c45c4c311e09a1d0c9cfe8350a03224d21908a14c3a4e050c920ca6e214044107634878ea850000022143d149a2b214b9b2b83cd71bc24180dd0f28491a140ebcdb616d4828000138279980ca, 0x20150625c81400006c8f40c0040512424f04704b11ef80282e416e1aceb92ba1b320b89933f8b300c09c61ab948604b0001343a48d32600212c366708045712b00012e3d13c11c4843601e060021f005099143465050, 0xd675c8f3356ce134c9c412e33208f00059675c35be03a42b999c433f264c9591ea1b3208f0002b061a869719904f00006c060020090d22b0619b7d0d86f10e6423909c3fc28921000144b1b529bd35012051000d2cff851, 0x3273211cb4e0e92349e000a1a9e04fb1132600035b5247427c3a50d86e416640664729fd6c91e1124f00051a61c47800023636414000300d84f00f04b12c0220247a0f6f803111e20a4cd7f8c96613204350d192001f02cb, 0xd802025c0403c2589e1d2326484280300f6325cf96421041ca72d64730a20d4310bc75d4f04a22c6a4bc1a10007e57f94e11ccccc98002421b02801e096258044048f40c19809e026bfdb3b6f29c239658c90d675c9e0ff, 0x8081b23d0300a0e149093c3a464cb24c8a1a33801b2c6d104447278192e7c648002787544e12103c12c4b0088081b0283858f40c0d088e348d90b22276d85900009c3aa2b9b242987442c86086a1b322144395046900047a, 0x2165707995d29ad889288b418e04d42110960000f02f01007119030024788691586de1080792c50b06a18a3c20ee6c208000600200f06c0970104b0c908210a0181c006da0090d26ded90eabe16f89e00f00003c12c4b008, 0x21907d6112173610e6cac05c683c208001e6338908000d841c844311920003db636c01b0003420820791952005e2941800801e4b1429d79fd0a20d4310c899d1e4418709be2584b20e31c3db600960017fb42010071cfb9b, 0xa405385284b192ce571a0f0960026c9068423240003003c0bc20c032b08ca9014e7bc2940404608b4f6108639f8c127f218596a1421bfa9206482580003c0bc0401c464f7852830684bfc2084b084325cfbe010d10221536, 0x67283ce92e359889c8e1236350dc6412300147a64449896d00b200020e4221893c0000c00f02f08300c90958010071193dea4029425b9b3f2881070ac73eb8df04408854da0f8616981ae08bfa0960000f02f06010601a32]
private def sub_c_0_6 : List Nat := [0x9600017a3225818422b4c8382a89804b0000791952005e2941800808253a0184b278b903d86b3ae9e0243601550c612c1816e592059ca4f533891845260104001ca37a5ec30c628b61112ca0506d211219d426100498000, 0x35e609a94ce9a8c2c458427a66a007a13478f19f30f3082000040418080791952005e294180c70f6d8c5b86b3ae53a0192c2b048425b393a4b319c09f7c10a9891ca8630613d16499c48c2580005475c3584ba7a11031b04, 0xc9011948cc18e044a692300003808811000880ae3a118e00031232a404ec9b02f14a4aa6f8e39202e2489af3044a66bcce1163326d2d6368108010020000566f84b00007817a320101060204b0c537c7193c9202e20d1d7, 0x13c324220820001800803c8c85282fa401049b13b2464c2020fc16e3d8359d70542e09613e084ca8e11d203c0000e01565231e480b87483314281129b3f8321300008ca9013b26c2943104b9202e1429d735f3f8014d7, 0x84507e1d1cb4e112c9f00035c078810901bc0c00440400537c918f60544c00000880807881103120378184df5e44f87e0f665475ce912c3841089180035c07881103120378180089202e1429d79fd0c47b2840050a420802, 0x15488d68c957486c80001e12040804130038068d70de65240def03002a2580092a6421083595027c3fcb1b529a80926f1a19f6231d09f97466e877acc63c6840042283e64d391e96986840023d477084c98009fd06832041, 0x170008d92859fc1920f8ec3f2e855b91a004000d0c900106b80f0de2044c00e0906522e1d20cc99c7200109913058ceba85060e8cdd0ec60e3b00034b1d83b00000e1d83b0004dd1d87f5b94401d80014c098130002480a9, 0x12cfd1f593c1fe238b1acc1de5fc9800003c4080401c00440c480de0610a20d13e14a05594c9017075dd212a7f43304c84299c03d33c384fd0dc7618d7464a80034b3fc3b00001e20440c480de060020d7130038ca4d0c90, 0x826fccd90000104a94281e1bc2408101c18e40e903a33c4e843520e260ca4471919ae2e93d0ff049338d088b2f0cd098000826fb4d080003c2406f102010071d19e27428383503037440c9528525810a4801518e0694cd20, 0x2540000f1022062406f030010070952859204b00a8422607e5d08f32346d02f8fa3844f07fa8b78458cba05f000078480de2040200e1303f2e84f11fa254a140d299207480471919ae2e93d0ff049338d908b31ede0da000, 0x9ae238013c81a42bcd90010000202fc04004078811031203781812c27c2950a923170045463c60d4831943ef3c448c000080bf0100f103a402406f2851c72407e12311c4a86f9b10243490636a258000f115c1e6fbe8ca0c, 0x100c00f0de12040c815207bc0082fc042460a8310f62ba294471911740926a001418f1857b77844004004d49ba6d4dfbc87da8305780003c0c0041230543784805f808408310f63222e8124d4207480c38a527c004b2201, 0x99c22cd401e732f4542a46a642f01804e88d0dc3a3ad5d40c00024d4492301800099c22cd44f83f4004040122e4ba9db83c7a2de14281e000021e30f37d60a831168002f89dfcf89a8d493d1a13c2919e8b9976e5c801000, 0x20229000235c4d9950b01b8048f13eb7c40a83101e7e89e842078834008004f8a407e80080877ef18da8f37d6f88150622d05886e0020601e27f41a7a21911eb995610880f2ea2946e81ea607b2008004f83f40040427a, 0x2e4baa1b83d8550ed400300006b8011fa3aa004040dc6542c0091e27d6f88150622e43f1fa2ea1086ee86d1e03ca143c27a99cedc4584d6f0078001e28b295c1081e1aaf34d61419a924dd602403c000070a303c000fd1d5, 0x8b28d8422f415e0016212e10828c000023aa004041ae03c378201365af4363d47b2da0a83151e6f657113be263041a6c8300be0f5751b579c7c97c1594f533a9f0cda6f5023645a4a60780042a5ba9e866cce0be000040d2, 0x862bd6227a15533a990cd1790a857800010189b182a2d0a3000bbf5d40f42184d15e5ec6ac2a17845e993c959e3d8000010109ea6708b19ade1622851084b86a80009813620843010188150019ae1e0518aa1534ca9bc8c, 0x880d8232ae2600013d4ce004078043c61e6fac313632305ec00bbf518f88151681b87e9cc9b51ec89c5790c3aae2c550cda6448c5e5408544d21b9f11905853fadc410060cfb0722844496000812db4918000101881503d, 0x54188b40dc002f88daa8c77e008fd3991ec89c860af258d483c2dc15e0000100103cefd463c61e6fadf1008054188b40dc3f4e64da8f644e2bc863633aa9e88c4ce1166a0962c46f4b489804550b17a4819f22245096000, 0x4f4461db80200002015062024ba81e9723f4004b1b520f13527f0249bc4b0181ba76e9819114a282de4f9159282000b90123f400404030374edd30057304bf4ac80069754ca0800a3d3e407d4c4784b00001e78c02079beb, 0x5f607800008004079f786215e379bf37b44e0080000215e6b80401e7de1885b8dc1e8d98ae0af000f19e41b515e00001008024788693eb6d41880f000002020fd00203cf18da8f37d6f88150622d0d8c6e0af0245c87b141, 0x9465f48c8f40002dc0080203ce647e15c44e210658f472e6b8471888f547e904540945b87b20f36adaa0f03d086136150d51aa000043ce610118d4a851ef1652b8f60000080f0b71b83d1b315c15e000042d72a3504154d4, 0x36a83d3d4ce1166a26d80861410c26ac458a78491a0246ca16460f6000020150b70020080f3991f89ea6dcce1166a06ab6641e6d5928dc43f1ea2a29b31147a0f04309a131622fa75eb145c42a2461d11b4379187c53f3a6, 0x16e079cc8af35c2394d94231147e3da7a9b63d0254ce1163d8ae227196355cb86b3aef5cd4848468f39bc1b515e0013d4ce11747c250028f4b826dc7b03c0040436636a87c7b06b3aef5cd4848468de24510b1ec001b30f3, 0x101896b8d59be12dcc3a18f40888390841c239e73291550a60da724c518e45a681e8000010010102bc312d71ab37c25b98532e8e3d02220e7e4fd08e64ae850f32979c09ca840b5f40d4578001700446a800004004040fc, 0x3c4e84040d51a4049b51d5002e5c5b8dc650d98540cb79c3d95c8355983881683d67143425260a3d06e2192391c934a5bb19b6388002853086a4ba046246000ea8d2024121222ea8360b41eb388549807b00015e78801001, 0x1166a01e441a3c0c0dd260128000579e20043d00f0011f8e5c690126d42dc040e235c238a136f8f547e9047b8a89e88c2e02a812a154ce06022ceb9a96f08f11a20276e919325378ce2514528890a250000021e80787e0af, 0x5d40b47151e0606ea1bc7b1ec23992b286cc2a065c1b844f38f91c81eae8a671172c62fc8c31a0040019911d2300023da6011cce07b000a1b1459c08e1c4000578d20243d1b500203c3f0f100874225035822304baa6702d, 0x1280006901203c022020013f42504b38b9202e1da1d7132ba84c04d15e0ca20830a3c250001633940d57e8af0007e8ea8d202407804404002cd4369ae6de25000001010008578123c43487a0fc16e079b53973aa25015172, 0x17e6b8c436f0a0a647a000631038e931517e0000f008808004090d21281b5b79ae631038e93151280004a0d20240780440400225a480b81aa75c4c81c2e4ba84c142a1a0b457d1e86e9f9401f1984fa9a788812ad45b590d, 0x1702644c0f4138ba8eac041aa07286d1e15ed4a6a38b15d0a5052e07a20e1d901b3ba7c47f1a586edac3a21a8763d800142026e659510c15d0a214a0a1e80000f008808004368f444e04c0d02a49e6218ab353a41b40001e, 0x3e3309f534a110255a8b6b21a17c0000103c2500406d12d241428b81322607a1421b9010eb8af1aa070253529fce2ce909c5d43d992138650ec8ae4935cf4108c05c0f23d800298540460000080da25a481d70020784a285, 0x8be99935c37986a88368000110100085f0c40c56b8d58f4258473290be0007c29c1e40c648285062000044040020784a06d12d2405c0d550a75c4cba4038260a10cca1a2be6751e1e83d99505f13c7e82a18ea9f0dd3f280, 0xa8d528ea1d4001531a71ec001531481e400204bee12a000040010c4b5e023982113f89603120e6de1141b6c0ca4d749153217dd1a2a3f27e9d0b190da5ecd78b149a8d621c5f78e8cc8bc251280008a1193c68e846463, 0x77c5ec4a9fd8870e9e386722ee0d19bb67b05cc790f622850c779195420f81f0001d4945510fb142fa9f28582c10de6a02e34734c7c2b25d60f81f0005520f81f0001f63a8130a186ee34d19606e33507c0a1000a94a38f8, 0x788f1a9a1d899a470ea000004040028080c4312d773042083b6070a17d949ae77c6de0dcfe25831db1491532250f11b13f27e11f83e2c6d4a6a0249bc7f61d067142f95e0b8d34c250002984322840002d3f278a1141b, 0x77c4b0dbc22128749e80f67467e5d0b3b0508cd6748b3aefb245094000020008625ae00a023982113f9b03850beca4d73be2580c44a3d015d10ce910736f08a0d8c76c52454c9e23623a8d78f207c8d6458f600104d188f2, 0x250040028080694cb6f0be005df2d718ee61d1a2a3f34c9d0a4448c6de7f12c8440a17386b3ae3da4748b53a8ce21b5c7063e00024d46afb221c6391a9987b00000417c0440400218818ad7730d8083908652e167f1ae, 0x53a3ec000080050116bb2935c17dc280177c8edc184a3c4e84fc8c7034a644a35e5d4e3c16843352f40701f81f6000069390d4ef8700e0000035cc0494464e4702441a01182280f70740997d068374211ebbb8b30692b8e0, 0x489089c2b2935c3e0f13a11280694cb6f0beefa4582d5d41acebc8e07ca766bc434cc3aa310a71d40016b808005011c2b2935c3e0f13a13f22500d2996de17c00bbe7308edc18fb0d6120dba468534caa03d022e7e0bdb26, 0x6526b87c1e27427e400b9812817e0da441d45c922c437a02b8750001d40056b808005011cc41b48c912113856526b87c1e27427e44a01a532dbc2fbbe0d675c7b3c07a07e01f0ec29710c75000002b5c04002808e620da46, 0x12817c00aae7c45701435e1d80004a0020be022020015aea640d0c7652e14d73be6de3a80ac9050a75e48b5e5d438021ba14547887500001000a023850be0056bb2935cef9cc0fb8363a92312c9fc3a8002d701000a02385, 0x4444185445955a961a945a9b6911423d71f6000040ea0542500105f808005923d07c8eac1e8f8000004091723440c0783d1086d79111069b283c5445f8b2ab52c35236716a6da44508f5c7b00001000a020ea0394368f02a, 0x1ee689d58541dc95c2990c5bcb7067b5293d2893d17b4a64be670830a800163ae910420e4f883000f453016e095434008fb08a118219a91ee689d58541dc95c29a272182716f36c5b833da93b99b6911423d71f600000b5e, 0x41eab477000344eac8609c5b83ec000081d40a84a0020bf01000b247c87541ebab1f00000400280817c4a0ea05407286d1e4c03d8008f80a8820d154f08722daf2359b317c770002dc12a86bd11f683cdaa2208a118219a9, 0x116928d423469c0f078118000020014041d407286d1e0940a84a05f0023b9428783529e8234ce6bc8899388b44e748539a84948d1a703c1e03b8000080050107501c4c14368f02a12817c7b0ee1f0f44d98fb086d7911106, 0x1025be92f00018e0e35a246000e40951b5338d408b12a0020d4598be95c7b91d0003b0770080050107501ca1b4782502a12817daf22264e571139069b283c5441b23117d569f26a42548c0003a40040428579e6a6670a7, 0x1d83b88c04508c6a54291d47a41a0dc22050254f91233c64bc181a2410ac0180001d83b8040028083a80e50d2dc460228460946a54291d47b06e8f4220be0a04a9f224678cbd90625e45c1509400210c2d2b01f03c018030, 0x2dc1284c8986a458d42c919fc75c2f8280c6190223e2a084747ba3d2ec95e0dc5a8fa94e3225a4ea6423ac6918c3a819a0f628680d5bd27ac3a8000336b20cc002982443a80009400417c044040023a81501ca1a128b751e, 0x604bd1100ea000020014040020c04b38b53807286d1e170e904b9a82dc2644c352920a16489d70be3a95704508c3dc8ea3d7f706e2d2538d41c0e72da0e00000400280800418096716a700e50da3d2405c3a41993384b9a8, 0x8f54c9eb1ae26c3704d000a1b24142c1a8b295e8f0b87483326704a9227252c47e1d92653b0ee18d1965d19065c3e08c12265afe44d09a0014626295e244001a59fb2300015298a1f00020cc714ec3b80025e4b51cc76000, 0x53875c4cba403858da909812f4342516e3501c07509a18c3e0010005e08f47c00001075d42aad3794108e8c6000020014041280c04b4903ae2e04c9631301c075001716a700e50da3cd494285f55c8f4542ad36a8387989a, 0x4b49d63aa5d9780c01bc0068c4185b0b93e80cc728706460c0004c4a2e3f4380000102e142c9150875c0120c0d4a2c00b0280860a670cc06018883be30600017a0a344e379bf0300000040400280817c4a03012ce2e480b8, 0xe000025504a1b35e0dc5a4c094d2c41c800d1a2b46493c4185b25a4ea7d23a8e54ba2e591cbc0661c019800a1b4780404a4e66a542cfe0c94104616e004d4a6a2142c735c3528b0022e248a841ef06e2d2574c094e3ec64, 0x5314ec4a000010128d49d750b412868020d4a2d421e38ac1c12b8948f4269943461bcb5c9b0570a01c0004d70022d4fb8aa5bc1bc15b56134000f1d0d9ae009458014c094da311535c2d634bbf0de2a96f0940011ba37a95, 0xa3cd7078208128379efa3591723925a8788721929a578dc26800023704250000020d4004041f2488b5dd0be38081c00050da3c02025273352a167f06411858da94d4049378012140d4a2c008370661c0919f253425019800, 0x6050126faf444e211bf0de06000019830a1b4780404a4e66a542cfe0c875c461636a5350124de004851060010e0268f18b91bcb5c3137e024821f209a0000083528b002ca0d73bf154b3851cdf17200025273a091584650d, 0x516004092277c84321425893c3e44d096920330a69ae6d86d479bd2800268003156402d84d0001bcd4a6a4d7418a2c041686fc6b91394d62a22c661a835284c19800094009a94d442858d0606a002021399a93ae0c01989a, 0x4d4a6a2140610893004a2c735c3528b0020206f2d705418819c046040dc4d0ea2b841a0009a00036cd714d62a22c4b9a81d4000010085ae0a8b1b529a88503504aa1b47818062067011810370f037a1145a4a69826ba0c, 0x6542a457410918268000024181a9459e21a4ca1e41ae1fa000008080d675c150b83520e89523c7be3e4000020d4004044041d4c083582a1700547c0000d4a2c1b87972eec90f8276c0299999ae1d4000228790f200286d1e, 0xd40207c8fd7c8fbc311f2410b7db51ae36ab9c1b8a60f209dcb8f9000d2d6d9180014368f0026a53510a030844980251639ae8303528b0020204d0841f03e47ebe47de1885baf406f0703cb9743eecc138a63046b9d9333, 0x66000013529a88503528b0114342551e0610893009a1f2b5c15062067010f1898838b381b830000004b1b529a80926f09a2314368f0024280c211260094a2c040841f3010f18980623a85c2c40740a87c8000022100120c, 0x33b0961b1ae3eed8ccf89a0000ccb1b529a80926f0024180040403a1faf91f782a0c47c8a9425074000198024181a945801011010f18980382e199a9c742a640d03a35c912113648309d013ace07400000808080b5e0201c, 0x6a5350124de0048503528b0020201851f0662101d08c6503e20209a30e1c018000038e847c00006658c0106a0020201d41b1350107c01c538e85b00f310e09c2383a0000ce8f8024181a9458010103f5f23ef0541897a032, 0x16eb7c7d3992181e2140f900000945b529a8d34351426507886e05f002020ce83a0c42694e32974656c7c83a000038e88f900018a6f8d51340000128b6a5351a686a284ca0f105f0022dd6fb9921842e2112b4140e800163, 0x5ce1ac1d00099c22cd406a5174781a2ca06e0a03cbb30600000106a516004043529a88501805f284d35940843c42301d50da3d089050f91342dd6fb992190a21c878018460060006967a08c000004a2c353283c400404031, 0xd4a2c008081e6488ebae70502989100092135e6c4d66689003f1220008f139bb32300000f0020d4a2c008086503701850d33a0e97382a1f20002f8b703c2c00120c1b8fd000a8b0d4ca0f13992168780419d38456c1aab9, 0x4f53380106a5160040401e1083e4d708e53662048c7aa3f4822a04aa3c46282122352e5ceba3d5c84a81bc1c19a1be2b46b50895e2d49e16cc80fa0e50de0012991222a20e3486f0de0013d4ce1166a26dac45e8b1495000, 0x96e854e29903478883bef12cc6599b3b228464d70273ccd91673f14e875d08c62a089c93584a84530e12aa24c70de472650de0000627a0041a8008080de1884d2d7538e84189078f4239948301554360dc292120c00000c, 0x6f0714241b0a83d9f2054000cc8788830001bc1800c4f5338458024181a9458010100cc0e0841f0ccd4c81a32c788d73e46c80fca92743ae4619a07d0000c00627a99c22cd417b0048303528b0020203107d1feb5c5c4df, 0xd4a2c0407da1a128b751e0a83796b82a59c93c1b8360af072821a9676019428f750839a7f0538371698a86416c9616f0540001f686d1e0941bc1800c2f69e80120c0d4a2c00808108ccc8c1aea086a59da853aed7991083, 0x870717e0571ca0000627a99c0202a04a0020083550da3c0c0378b62306a4661d71083345c096516b9dac12a1b87dc728000954340427a99c3345c0961166a06f36326c4de3dcd4a7c84cd48b60001bc0627a99c22cd4002, 0xa1a1285b51e23020cd49d71ca0000120c0100cc0e0fd7de394000300189ea670024180202a0cd170258728330383f5f78540001bc2a0080189ea670cd1702585b83000483035001a1a12a8f0b62303f4d4be43ae20c72837, 0x9b60083528b0020202a23d1ca1f4788de5ae0a96724f06e15e0015c01ac54d7054000035ea80d0003943ed0da3c1282a23d0de0313d0020d4004041181066a4eb8f10001511e86f0600313d4ce0041a80080819a2e04b0e5, 0x66488472800010152020024180c00606f0fa3f5f782a002f90420b74f5338459a80d4a2d6203706c03e8f08346a10c3caed35cf204e1b56f54d5428b6000831458011bc101b1b7e16c6b913b150fa0003780c4f5338459a8, 0xd4a2c008080189ea6708b3500c0378548082dc3e8841faf91f782a16c3345c11122846472b281b866973a7e06e0d814027980018a1a7000c0000402a2f68303500135cd8de43bf0a4394cf9b5792b9c91b2208a29872800, 0x22ddccadf216370ae00c9aecaa08441a3c2c10621e15c430b1b529a80926f0060100a83c1f25ceb724603705010c54c63766ec8c10300000180120c0109ea670f9116334d40b812cfbc152e7a6a0dd42c630180000120c, 0x9274342516e23b410180001b80094586a650788ae00c2c6d4a6a0249bc019060010102dd6f8b073243085a1e0603e9f78f918a60a140f48c68282a0370de8581a830000a60d806f000a10f9244572150000025161a9941e2, 0xd40040440412cd804c0979202e14e3b272cb26991a8038f467f4599234342516e2589612b9c98b44747606f08d2646325d1dd1d93a8540000180106a516004043281b8788ae00c6a40c2020966c02624829c764b24eb81c, 0x560ac0003035c0180120c002020a105416e3f5b1bbf7def21cc8aa0541e0da832835165739136e668010a57a1a2da1b19f0a8000480dea0203e0c04604ef7c5b000024349b50980000204b0541702643e8006a535c03002, 0x1060ac002364d2f64418000101513d4ce19a2e04b0b71166a26d83035c0180120c0d4a2c00cfe83516631d4c06f3e57388336a3cdb53c80242394d988122e663d45458a4a9723d74109612ba3b2265bca482111a55cfa32d, 0x1643180051a164b845900001c3180700098c73c630006d4878858b6000009060fd7de20c000080a89ea670cd1702585b88b35136c181ae00483145801056a169a9b543eda9e401211ca6cc4091732b158541c0861349548c, 0x560000402a3ae9ea670cd17025803002418004470918f547e90454854ae42551ea6e120d4c674ba978facbb16c270da80e18c6aaa024b8b5228e60dc468f740700057a9206e0003ae9ea6710c216eb64543709a1993f8c8, 0x1135da914277efbc550a90f14ca0d4599274dc07854000004158cb0600180406b05420ca10915722a82400e8be03800030004830008080a89ea6dcce116334d40b812c2dc159d705420c4729b122ae42409858ae640700b, 0x6d46d4d75323542f2a04348390aa2d037398a358430f90a14c298000109ea670cd2f603815a27004831b51b50d4004ae3971960c0d70069fd06a2cc632580dc8030883e6202b8b9a646a92c5408b42e4001ae00c00906001, 0x16e261cc82b000009060010606b83e8b7130039cc80e00000835001056571cba27060830040986d46d4070544f414e670b819a0380000e0041a80082b2b8e5d1383035c0213d4db99c3345ca850a62a9dfbd712214c0020c, 0x51706a2c8fb226135b9b208822d4410210a8000230450f203c140f80945b8d4a8523a14c0002b01c0083528b002020091e272ee84152ce34410c1800001c0090606a5160040402b80817d99be435c349e002b00000906001, 0x422080b800002021393034d4c113644c0fa0000106a01ca2c044046666b82f82b00c83000ace06e14dcba1f7a85701402714c0159d8364886a01908b99c6553d0ba2c6d482a07859205d4cafd07e15c2a00035cdb003002, 0x540716750d06f47829b9743ef501402714cecd9d8574c09e9221635fa0c00000e00c0090606a516004044040becccd70300a81aceb82a17031ccb017742a700d3191b61208a2746762b48c87d83691a0d45922695db9b20, 0x6014d941ae41805c4c0b7056038008085ce28d8422750a620d14906c6efdf791109a1308a48a33e15000006004020ae0f35ce0dc1402700a0d8d408b99c314c14630a60000120c02e2605b80e00c1a945801010ccdd19ae, 0xbe000180170560380120c0d4a2c00853650e5cd705436ada9e4227310b11850430a80000128b0d40c029b2835c005cb8170560390605408c10cd122721817dbd09c790c28c4054000021428c56693384585f0000094586a, 0x16c3e41d04818aae63185706eb280700002e0202a02a10675c358024182601580e0d4004a108e5369e848c7aa3f1520e2b95c012a8f0483522d84e2ac468fb026b97766275e3c370cc9fd371e716417e618a201c00209bfe, 0x59cfbc4b030000020070628082684182b0000200706200c0083528b0021aceb8b89be12dd0a9c8f4788839082a0e8c56c1a8b2ccd2b8211666159d0170000180120c0d4a2c0080805605c5b8300a81ac1508301cca05815c, 0x2d20325d8f31887b19700c000020072d70c40a8198de8f615c9b2e402e000030024181a945801010038310170560c5d0a9953841c8403092317d9482712cb2841a1e06a08a0580e00041c844918bf37c25ba18f47881388e, 0x1bc0216b82a0c4031b024f0ae0094586a59c0de0e01e002c543615c44e4da0015f08a4522433b4fa0880000e010b5c3101e0674346f0060048303528b130d8dbf1ae26c89d8ac7aa402a9c5ab41742a69bc598ce1e12ea5e, 0x6c64da3d82a0a60ccb704aa1a0180100106e0ae00022000020060228080300000e066378042d70541880636049e15e86d1e2dc128030020d4a2c00ace06f070111ae057000ae0f3a540880004508c6a54291d05600007033, 0xa1b478042d70c4078150de0048314580180814c4c36381edf8d713644f4823d96d62aad05d0225ce6d45b0705e80c037a7a99c33066c2aa80eb6464378207c46434a0440020e34619a60a67030000038042d70c43780f404, 0x540081b8625ce6d5458220d4b380601e4180045c09681e2d8382f40df5013d29199c1346648c0180000400e5ae0a8010370c4b9cdaa8b0441a96700c03c830008300debd0f1a8481e2d8188004f43366703000003007033, 0x286e43700c000088070085ae1880f02a1bc0090606a5160dd6700c44edf8af8960280300001b0280e00a000004a2c0400e5ae0a81106a06eb383101e1bc0c45c00c12c4d9b180c00003819d0da40ad05d47a2745b4042d7, 0x260330d48050000200100601c3796b83305418a8681ea3c05c0615c1e6db1739ae06e0a01380529a0d8459a80040001100e010b5c3101e0665b82550d0540180106a5160040641c8000ad670306a41e1a32ad35c6d4b4096, 0x2021b61ae32edd49dc7aa3f480d9999330128bacd43903d4124ce17537845963350014359d78386a498305672dd95728b00a00079802120571b613b8f4660e44ce1166a2901b39a80905d51f2ea128cc99700202173a4f, 0x1ea36812376174ab98280c000020eb86b869478028b89be1887995c3c400848001a3e4ed7fb6241801a05c1883e41de3bd773f36c8589400c0000151f276020eb86b86947a1500184a0fe201073a6f5c030001e657001090, 0x22c99e45a8790d2152b8170004ecccc7a01c000041d70d70d28f41c0040040304a2ea6a40602806e119570060003ccae002120b8c0613b99d1e8e4198018000459a81e657001090002b8cd7375276b023d5205166cccc4d4, 0xc0380b921a3e6201a14e35022e6714a7ae41ca818900c0000100601c3ccae0902ea05d71817000020eb84a352008ba80601c014358b89bf0d21541c0c43ccf109000209c2e0466cef50839082a115a1ac5f6607499d978, 0x4687e48b03100147c0109000254c0d8960440017f81b73e06c004909bf47c0406200424000c3402e41deb94a99c22cd40345fe54dcf896036078003cb6f82180d8008310960581700001401090002020359d71710d26fd1e, 0x4400001026234018028f33c40200f1af2c6d4a6a0249bc08883908279061568d43d22321101e000020029af92137e8f8060c43ccf10017a8088a703172ca120c425466088003529a8090b1d1f002539cb53241464e30b02, 0x440c66d9af7ae078000f3002f500102600c020028623c458da94d455aabe4982411908807cde1a90d5e8bd613ce7e0218277f3381a08b3500c40011a00c0147980201041c9e41802e6bcb1b529a8ab41208c9bc350f4c22, 0xa41c8445f04458da94d4049378ef9208440880010820f2466f8022ea240008089b66bdc642a06e171e73676c09241100000a3ccae0021200040401e19cb8e7c1e004f36cd7c187ae41c0f00000a0080080804c4680f285, 0x2eb350e402499c2ea6f08b2c66a0d78b883937d658cc352030980050000147995c0042400080803d4342516e2eb47971828044f5015a3d84477ce44ce1166a06d4db35ef5c0f0002b8008480f303c5d5718270514368f006, 0x2eab8c13b6c0020228684a2dd47930028844019ea1078ac9513d0ff35f3385c08b9be6a24345b06e531b1151122d81659d790a80c49a968020300002b47a018000020020200280603c6b8cbb7527603a3d51fa406cccc04a, 0xc4788839089230626f8275c60d57fb426c4f2545a0c6c0cc04e3642ca078000f3004240ae0058f64edb60010114342516e2ea9828f2e305009e110067a841c061088be58da91209bd3501200c000014ae0021203ce3d93b, 0x808e58114181e6f504815c6d92405c28535e4a4f18f50620880034b8140c4000f30040163d93b002079ea00c010240ae36c0c409d71835684efc42c0472c8cc4337c12d2405c2b7044000060081e60084815c00b1ec9db6c, 0x9a822d049a801800001090002570798058f64ec0601e7a80881a8ce5c74782300f00a0000f00c0103cc010902b80163d93b6d818800b6277e2150640472c0884b37c138219b210b0440000081e0040163d93b01003042bbf, 0x6101183180700e0004f8021205600406b624358198000051ec9d8017a8238a8890010db17184508d06007d1e83e18d8200c03d37dcb218086088001519202e0d7a847482bc6618299c078002cb9be38c5c2d635e609a94ce, 0x2761400280101001d079b541cce5eb2d4044f8030b4c7370961b06b0bab926f925028b98dc807000b296a0450440023d88e2a20089d890002021ea02244089c834d9192b50e90a858401cf012c9fca14340070010620f833, 0x13cedd3d16339485a14909096000241509be6241d00000f1ec471510044ec4800101083cdaa0e672b50110610669e182048a3c11212bb30b29e9b39633943be11262070000010905c8c288385984a0cc0047b11c54401090, 0xe5440147b276240008084f0c102451e089095d98594f4d9cb19ca1df089310540002704f20d5981642980007001e3d88e2a20089d89000202171b086728811386b3ae9e0241d217147a12ac20981ca46b4e0741edb78aa, 0x10b90061087162aa7f4df15e0ccd78ba5a02a41c0000493500c51e852bf420ab40660000147b2762400384b067060838485c801c0003800f1ec471510044ec480080a60cc358480a82e035220a32db0c495006600030845, 0x440305d984b001338459a8094020eb9a90d74368f47b11c54400b5a06ceccfcb353a412e4148140624d4b401096000459a801075c358050046512a35090a34c4d84b80212c002be15612c000074c14363d88e2a20089d890, 0xa3c9804715100a0053d04b1740926a0180a6d68233b33f25e19a8f23a414c0027a00424000ae36728808c2168c630c2980099c0e0a80021211ec9d8500101ac5c4df70a4200384a3ae6a42450da3c238a880160a12d71b39]
private def sub_c_0_7 : List Nat := [0x35022c8282e31c8e8258004730a0c685f000d4a6a1630946a686d1e4c11ec471516b4151b3acc1de178e90414408248f9a81161740005b915234390540000e0a80021211ec9d8500101ac5c4df70a4200384a3ae6a42450d, 0xa3c008480016a40613d05d76648d9c9d259899026bb70ba000231740ba0024548d53a14c000080701ac5c0483ae01e86d1e4c11ec471510042409d8502105426fcfe70a14e6bb520973502eae3672759102273a41782fa09, 0xcc139db86c4f43a0289160d80005b8083ae1ac010903506f445cce0d10dc3306c0a8ce5079d26d841513870000b317f09c0d8c3036000570518360000042402818622cd39322cc0be7491391f0d0001b789c58417c0050d, 0x906a42587b6c02a85b8fc85202c2985d9a8090340ba18ac16673b32463059c8380010a47e0b701075e8f00212014000824174c14382090d86188b29e4c81e1d98684f41a00034e1aeb603c00001075c010900a00061b971, 0x41c6fdcdbb39a90113d2147cc1b0000021201400280101012c230447a8839cdbb3808609f334c06e12c000021200059ca0f7a8b8c538a84402e90b0240313502580000f4368f2600951ec471510044ec480010100e0359d7, 0x2022020562a72448380c0000084847b276140008082a223803d0d0945b93051e07012e821a950a75c8eae40181b00f4df12ce590c18b0862b038007000ec9cd8422b83cc142e30e00024881e03c000028010110891ebd4, 0x51ec9d89001075d72007684bfc2800543062c0f107070d8019bc9a1a078000336c00cc000028f64ec480083aeb9142cfe00e1400095315241c550ba7920cd30033000cb0e92456600e00000172cb182181e0000089d890, 0x5c80300f03377e215cdd0d0945b9300380d84a1c2b2c056a2c8336203c00002b9b0020204b0b85094ce990d27ac1b0004910702581c0008f60084813b0a001c042853aeb900601e684bfc0280120e0e1b003308143419800, 0x77ccc1139069b2349b790820f17c1c00000e0084847b27607a48056684bfc28005002efdcd89670acb1459d2150d89be33044e129300d25ca6a60db647ac8d11f83d91a0cc000021211ec9d807684bfc28005002021429d7, 0x35eb900f000004240008088f64ec2800768407a480560660e1b00aa6c6b408415020e6bc56bc92c6d4a8f04a4c0bf66a30b35306cdb86c8b29cd0a2ae00e000028021ce599d406c000008483425fe01400b85658a2ce9362, 0x352c14982ae6ec1c0001d7198b2c360000040203583335c4ed65c7aa400c0d99982c73526f024066000fc8080d6bf107220004241a12e36d8078b1b52284b2c19908154c2d7ea0a06600000bd472c10c198000042400406b, 0x6d818c3e86143075e1a51e83e128d48467a8420839508bf158bc194174a6d661d2138d41728cf0240848b0d10660020e42a0b81f400002120004041ae32e4ec0747aa3f480d9998095350e40f50493385d4de1161b0b19a8, 0x47b501cd9af07041e6bb526c0f2454cd4094850d4aae4e620c0000500424000bbf73625883385658d8945882000008480336ea1c1a103300053a3d51f2da77c3800041c880351f900e0084800500202019c1c0e0141a12e3, 0x5fe01c02801010efdcd89670acb1459d26c4df198227a1a128b70d25ca0adb230807a1ae1508300001c010900102081c107154d80a83c9a1b478419df391338459a81b46be0e42a5a14f90c18b0b8208000050020220dc29, 0x1052405c2853af245721075084a4d7b9b1ea0c5eb39f1a4208000021200044136312ce141c39010620800082106420460820011660d0070100e083b602a0f262fd0d09541282a578a42a45d3a4569070c586111800001090, 0x6c005c341df0d00000109060a0066708b107479d9844182ce44180000424056b7020e20c000021200040408235c65dba93b8f547e901b333012a6a1c80493385d08b3501b0d4b05260ecd9c8c110400002802120004042ff, 0x42080729b00a24182b9b1069e9a94d42c672003d1e0d02310520935022c48acb5fa2a8340004f4014010900101ac2442a0162a99605e3a404cc71051220000380886ac2c3588c00000807007120020842465c81ec35848, 0x1c1a26bcdb00e079eb8900f6d805b8aa8382e8124d4030015d5540187231d73390b60482f85f00135d3d4ce1160b00109015b0d1b81291220000108201c01c02890536c15cd8834f4d4a6a0681225c0340005313f448800, 0x6de0b0003aa75d500498009ae9ea6708b35136c1600212091962c5f70a1f1b602c000008480121a4dbc2f80000e0084100e0d135c0f0019b6f5c482e409005e150ba0493501607b6c02dc2f9df72a1764505d00000401082, 0x5660902e8003520084100e00e004040689ae9ea6d891a3c4600f3d70583fc83c358b317d2bd058a40b000001004208070689af36c0381e7af0713d091a3c4605d0249a8060028905c81200b85d11d1e8ef85f05824c4f013, 0x5c8be90c07d35f35ca12cb152e6dcb043044000010820e0038038900020b02505d9b6079eb817044121720220002082551f11c9ee8f0020e0038038051210a80b89f20ed9d6639b3a408811000004208380059aed48344d4, 0x70df0e902c00000811175a3e4ec0401c120005b195379241c1500000424000808066088150620381403b84a35cdd49d80e5f51ea901b3331350e402499c2e84586c3506a49802200001c028021200040408201c1c0111d7, 0xd00000080850af441c3d729536e674d71981740003050882a9903800106212a33066000010222eb47c9d8080380140082a058259b0490170e59428303c658da94d47360c66f024054000010222eb47c9d80803824002b2c, 0x440a8c40080045d40e0050d60c1d21636a42a66a02456611853b025a88ec360000440a81a8022eb47c9d80803801400b9b72c0cc2e8680d60c1420382c664e30b0208c0e0000350045d68f93b0030d1eb8342946a26708b, 0x99cecde38c2880b52058770000e0553600440a81a8080045d40e02600a1b21501713e41c240b70ee2a66b8ba4f4092674d4116060d4291068a746c8e20d80001ac340686a0de88b2c733948995a80acd810460ee0001c0aa, 0x6efd44100099c22cd451e412ecc8c3de9f62500029857624c0006c0702a9b00220546201a8022eb47c9d808038098028018390a80b89f20e1202f8b70ee58d48893a811698141b3b82081bbf51220014c2041040020e27a, 0x116070028387482a5a94d4048acc358aa6c06204127283eb50de0634e674956896210208003529a8090010222eb47c9d8080380984805f16e4593236c20a89c4b0002c6d4a6a0249bc020010222ea07002c5a60506cee082, 0x7ae070000220546201a8022eb47c9d808038098480050020e05506c1220c1d23521262a66a0340486a15988b128528411e541e6d4de2d423e89db7907278d6e12c1b8529881c0000540880117504c0d40409106024c1a1a8, 0x8021416360038000010222eb47c9d890002020150353100e03d98920e0726d9af7ae07000001004088bad1f2760a8c40900701ecc490772c0200e0057360d4134d72c6d4849b139a80d0121a89bcacc45a8599c0c4a5284, 0x4240bad1f276071a118806a8810736c2667e4130010100a9ea3960580cc2e8680d60c1421ad2c6c1cbfa4b6700a800490170a14184917a2829425320580005510727805c1820a8370a48482a000008111750020200e070, 0x6a01c00002120004040222eb47c9d81c44083899b426d80d4c402a31241c164db35ef5c0e00004400848175a3e4ec0e3423107e49982a66a7491020e6d86248383504c0044983435022e6711f2945ddebb6e2520b000022, 0xe00384801e5c8d48a10e39a8230f020a41212c0782a00001c0107001c0200e4041200045c3d785537ca54db0bf33a6bb5228422e6a07b3503306d06886864a8f209044128ef9a9096088003e013e836212e521808800007, 0xd61200b84a3530d28f0508083f03800500202c5507b11c50a3d27a5c0461010f251602c000e39be41e4882a00001c0100e03824004022305338459a8054098ba98806824c181af0f60880001c010088c14ce1166a035802, 0x2008380080390101102a1f801c070905c81ae0e1d7869478240170946a4058c50589182808367335c6184083677c160000100720200551630c1c040001025fc03800011831bb30580000401c0440a80100e120b90eb807, 0x8080141c2728ac651fab5011a17c005208f4004010700100701102a01c241721d700e1ac240170946a61a51e8083f0058c523091a9bc674bc9dcef97b8550702805f4180dc25d4053b1d10f10036ab8c2e800812ff425800, 0x3ae01c3584802e128d4c34a3d0107e00b18a4612341c1701400288e8f5480efd378ce9752f17c9761002e8380be9c86232e67a1a00280099a778340000042400705000e0200e022054b9035c1c0169182401711d1e8ef840, 0x2ea05d2241c3100980401c8080a87e0700029e83bcce1166a01a27b86800d429c983eb50610030000700418299c22cd4007004038480262ea6201a0930606bc3d80b0000b0a100500a000008020e00200e022054038482e4, 0x168f8028f477ce44ce1166a06d175006070480080ac0785c00700000c0401c8080084813b6c61887180c00a0000e00201001c1100504c5d40581748800c4983435022e670c586a82a0dc29a8000c0002200e01405802, 0x17137c7e0058f70728f8028f477ce44ce1166a0b6c54a3c00c480010c20dc319306f6ecc021060020000401c8082e26f8fc00b1ee0e00735d47c0147a3be7226708b350368b6c54a3c5d4b704a12000461b390c6019d980b, 0xfc0505f11b634008000080042400e0058f547cef9753903d66708b3503680086b1c80c12780100001cd7005a3e00a3d1df2da5d63d803010072020901710aa6faf2002ce507a8b3a4d996622707adf8008000160200e404, 0x31309a0c8258f54802501f05cd38ef8eb390126671a95583040380000200945a202b800c8a0142326726f9b10fc4b42f06b0d2bfcc49972761280fc1980511c24a6c352014002273a42f88db1a006000009d2516ded13b18, 0x210124d4aac4e63022fb1a23801c0050da3c07df33b54f4720b19df2e80300020f0040157180700a0000080792002005a8538936a4892900e0015c1c601600247c92508020000013a46726f87e25aca59a86b0d265c9d813, 0x25abe80a1f92e62f99b8050000050780500e031762e30d60380419ca2c1f994805000004e9227006c600a07e018000009d251683c03ae3440571138035844500a11933937c3f12d18e1ac34989a1a12a8f426832619a700c, 0x312b0a86d1e84d0642d005000004038055172400a0080060743580b50a7127f491351369421296f6bbd60811060e2c6d20a3bf3e03211a83ef9822817000004ab0395964b44cc9001135ce209735001c000013a4014ab039, 0xae03f81700000507a8b00a05c0a0080060756bb750e0d8802800002014e928b41e6728b07e5aedd4383426c4bfcae227018cc16102d3f0a1034907252f85cd8f515077e0d817000004e900502f4583f12d66a1ac34813, 0x32cdd438342658788ae315580d88138376761a4839290363d4bdb173beda00d8000032400401d0d602d429c45af3fa489a89b4dd438284252d0977ac106005dc58da99c77c6a01c9f019090c1f29ae6e6c81e000ae09e81c, 0x1b53380e02202231c0d37b6fc8300280033077c6a4f80c84860f91f9b2881cd822000004ce5160fc4b599b290d61a4fc98966b4342501fa3d09a0c8440b46a424bb57689e8e40ae2c677c7781e0000040281e3394583f2d7, 0x4180f1bdc41237479b8c3720206c0000192002142c910167126d12903a0457fb4200f010a78123c4df9f5a0c0220016bba3742788038000020140d80767207a4800803a1ac05a853893fa489a89b4a1094aef5820c00bb8b, 0x892128b71df05636932a370ec2c5e802b000004059c49b44053f2806caf6a1d90e21a4ca51ca453cfb07802c000004529ae178980111016caf31e090d04a001c697e8924341100036a6e43701e000004090d230cbb9bf02d, 0x580006d038058ab9df05a1cc83c9702c0002a0830f2058000044904fca025302b0000045280b389368949a850a1acd728b418841bf2275880dc1b00fa3c07812d280f20b21bb8d0569f486c3b2fc4d01280000347a1b81d, 0x350a164880b9b44a40d811508bbc12b7b05c57017000002014d70110101ae48285922a10059c49b44a5778a53513f80eb7b44ebb9bf03d0780ac1651e258d11df1b505c00052a8435d0dc161df8929f61d8bc1a819064aae, 0x7a0cb1e595c07ed893000d01a00000c90010710d43a412e0b80000100a6b9a12ff02202035c9050b2454200b38936894aef3500740a01b05c0c00bb8b1b5338ef8d40393e1cf9217a2e6c0d800002014d70140101ae481c4, 0x5de294090d230c0b61b9014fca01b8bda21c43651ca431e135db81b000004028080d724142c9150802ce24da252bbc529a803a6b97f81b2ac0b9c280d5a4cc0090d230cd910603d7740f015d1e86e034003856847484e1d5, 0x2840c23dc540e02940ea1870a06c1c1f913cbe8200630b80dcf53d90861400000103a794030797540a020000660eb84e0d915cf641c0000020140688e8f71528f29b1745093d1ae0221c00406b920a1648a840167126d129, 0x167126d1295de6b808d1f3beb80a107014a0744f0133f4d9cd501b0ac934dc3d90e81ca1b9014fca01b8bda9464342b000826ff02b0000020340406b920a1648a840167126d1295de014472e09a8060d7011a3e77cb704a, 0x311ee2a51e35c0468f9df2840c0380a503a0500d89d0970ed4027d3010dd9e1817b20c9269aa3aa4284405d6e2ec07f01b000a906e85d0009e81e874096edd2684b000004040508080140688e8f71528f06b920a1648a84, 0x7190a530011000004029ae9200200e86b016a14e24919b4a1094aef14a0440687011c50a3dc545c09e81851e0a10102b01b5dc0484e90c678edc068000021580405080803435c9050b2454200b38936894aef00a239704d4, 0x6594341451e832140000010fd458ce32c67609c258000020343f19ca2ce14029ae516749b133044e3497281b00000406d1600a6b8ce07e3ace143580b430b496b8703a4271e80ae684b95e5b2c44e218140276c4cec1ba84, 0xc67942b00084d0642d0500000040687ea2c670029ae3ac0442808e284a6e8fd208f71513d0ba0954795a419430ed422049352044000010220368b00535c6703f1d668406d9604b3c41a5980507a0140003425a4f2ce9086, 0x6606181c0000020144747a5c13500c5208f71514d8ba56947a8f80d3394580a9df28536d3d0110fce14d70500d61582e85c2890ee1bc470be618e0b30070b984e2831d23f9ecbb015c0e0002aa0c017c000793ca17400306, 0x4029ae070d080880d0fc6728b3852b889d9628b3a4ef9980a89b2348c302d1dad90fc50d07aa128f41b84d0dd302808761580000101a1f8ce51670a014d708e5374823dc541754795a0385c6880ae2fa6581ace9426, 0x35c04452c7a11cd080687ea2c670e91a4096cb1421e25dee7c8385600007c0524c9900e00000101a1f8ce51670a014d7011070d082b3625c6a2d06037096cb1421e2050cc03c89c7a0130268ae07f10614d1e4c014294011, 0x360020485c0b80008791070c1700000100a04452c7a11c0343f5163386b81c06b0b8159b415848b435420a45df35cd78560000040281114b1e84700d0fd458ce1ae0d615969330024348c336486e0f54043b0b800000805, 0x55806c0000101a1f8ce51670a014d701114b1e847342036b8ceb15c6587499802d3f0a1034aef83641c5439b0220000080d339458029ae0222963d08e68401c3f3850ad47a7c00f3c09e82e4ce06c2edb12f62b816d9601b, 0xad0dc80a80288f69b8c3b3ca1008687208aa10104564b494e3400600a0003a05a7b2ecc21856000004029ae022bfc475208f71514d8ba56947a3d0a52849e9b39f901a1f8ce51670ab8d7d15c0d6cb2133b53a4619a7049, 0x307479740110981c816b1103600007c410b6044000010fc0185c00d0000043f0819240180000100a6b80699ca2c1f9c28113f227809aff6ce238a129b8f547e9047b8a8b813d4db1742940a9df0945ba8f4d45680600d850, 0xfd45a3d89e026bfdb888e5962fceb8562487288a44324a43429bd809a14c0033224c1580000100a2e03f51603b1ecc307469d234eb82011c54565840000e157fb68660980e90ce65808000001a2d2405c49592414247a23, 0x70a1f63dc37202168a72ff0b8f40783304180486936277cdc5ec1040b40000085003ae1426043880ef93028b6d0cb0f105c000004028501701f80ed1670a1f63d85376e1782188e77cecd458286581680000186e404028b8, 0xb8080780121a4831b8bd86c4ef882053000004280050fa1021b9010b42e03f01da2ce163d85300e1782e88e0b8da0780121a4831b8bd86c4ef8820530009e8e41df1a93e090958658cc0e905d000004028501701f80ed16, 0x6221680051e01e11a7c47b29c1697fbd099c22cd403677c3cdf11e017605d6085d20e06606819000cc16085c0ba000500620b80000087e10205e49017000ad8b585a0000040287d8f61400e8b8a2c1f9c284086e4042994e, 0x20145c07e03b1ee8682fa3d321b4437472238a89016807156591e0cc14c0000100a1f429d1e9f1434078460b709e2084c0e40b42cc186240642d3b244691083c955de670968151787800c8000034585c49592488cc1ae8, 0x3e0bd2a51e03a2e21145b0fc12c619d2474180000056241758885f0ba0000085f03a17c000013381424951e0207c8079c808cae82f80000291083aef14a8c960cf80fce2c2805d0000143e8740e40468f05013e14c2d000, 0xa05621b81d1701281790109c1fa21a396e2cb028a850ac748d4b180b6291250190000640287d0b417426011a3c140200538801000001900a1f42e8600b30968684a03e0be8f4c8a081011c85450a17400001830d6a2b50d, 0xfccd4e93150752348b0740b427ccaa6076f10c5703a0000042651e0a075c0e85b09a6a5cf84a0740e80050d0221303905962506026000002d084713300b0449688117124820000002064028400247886918605a0468f4c8, 0x4808666180e8000121a4b940c8000020143ec7b03606499b4211c1001d0121a461816811a3c140ac43717075c251010fc6a5b88bf0a849092914022000008050fb1ec0d819080d08471334407e42651e0a00745c1d7, 0x98238a731509a0e8000011701f82f01da3d08a2604d3f83bdcf9085a013e6406709cf602680054c70c270002c6134270ff8c6134002a52f2138002b62f4134003856d0d8a0e037098001301df854721d6cce1b422cd4040, 0x80000008115ca065b3805a1a128b751e07509a0c828246f1c318440531ed3045b3534107b81a8640292a257103279981d819e749a803a00000686d1e09404572a27032d9c0281d17075c0d07e352cc0221d20750dc2047a, 0x44e121cf90b2190d81fc420ca2390530c62a9e8e092599cb0c44850980144002a454c2282800000c101981d5a3f2400a48f092e7c85c3607e194a730c5fc51427800a3e89c2608e29c6242439f25642c268000020a4ce48f, 0x760ec00227660130e908665842c1dbd0076000008115ca065b380507547c2781d1701f826b300a2748259336846244703a0000e808ae5032d9c028060801342785184b0bc85d1e73e9e027800002065b3b303aa74a8fae5, 0x66c74a2dd041ee2e92a16716a7d026000002045b380501b47c1d85c3380764ac9291e1017a9f25dc861692c19a87207a94e049338434de2164c8b1bd08542f05d8380760028f811032d9c0280d6602717283a03486208870, 0x11c539e3acc4c0754fe3e9074000088196ce0140683ba1b478263856602717283a44e0690c070684d8810037838080000010774368f16e094045b380501a170ce01d9212564948f856102134195dc86208ad2582d2431844, 0x6f0722d84f02095a2b8510010091903809e001c1b7b36a89d7284d0000068b0b891f25649490306ba11182708a185a604c00147c0c80501a7484e1d55cafa51390b62a0fc4703b0012424aa231714340fd1e8050ae13419, 0x4028116ce064105169202e24ac9291e059119833082f5744d42aa0ea8f83b09a238a72cc0220000080504013008b670334585c49292a61247c90306ba05ecd42aa0e91181609a831f4b7e0a213400227216431bdc42, 0x55c08000001a1b4782501f84d06491bc70891ed301a92764da19092489254df5160360000081135c01406d1f2764d80cb295960742001900000408d1f26c6b80280da2c06c260b802c064e92cc58404c0c8005a8c5510019, 0xe075971aff68457113b2c3a4cc06918605ad921b9f807a405b891b22846492aa29864d4bdb26032000008050220640d81d040b5dba8110000040d8b8a2c07686d1e0946b806b2925a0389d9d78f51ecd482f83811822037, 0x38a85a0d4591d8962340180000042501100a2e28b50da3c0640681d70ab8d102fa3ae6a4ae32c3a489ceb2ff660348c302d6c90dcfc03d202122153717369808d8a82284661126c0360000080501a0745c51670a0456bb75, 0xa2e28b01d1fe4226bb9b60a0e8000011714580681d2b888196018094be8eb9a970b4368f2603be0be0e1c81ea1f26711811717cd41c59a8c2504820000004252205f475cd495c03a12283b9ba0a29c830a81740926a018, 0x686d1e0320140681d171459c284a022b8d1015c44ecb17d1d23ae6a40d8180411e84700c0bc00c4f1140753f81091c634dc428101980060001142334368f4568be65137ba828730cc2c3a51e086510414ae08400001, 0x44671c27cd474e5557d01b000004ce5166d006400001a1b4780880501a0745c51670a0640c32918e6b97181800000686d1e0320145c04a022060d700e276ce496c7aa40a2ceb9df05e6ccd49c89a9338120ba60a30557018, 0x4345a4849591e2480d800652b2c200210000440db393a483e86d1e0310980f80501a61971a2044e0316105c02c1d1a72fa47523424a7a76a080000010314368f42600b065e3a600150ca3d81101a6b84718668406648495, 0x9bc9f2214390f0679f02816232954e81b0000451020e5c60640000100a03686d1e03109a0cbc78f69821900a0365449b1860332424aa2338e13e6a21b79e6a26708b03000000d0da3c06213005832f1e3d81f01a06c1013b, 0xb8059c2b2c5c65701780051629c3a8200000164aa239240628f93329c0400dcce4f4f3c70c0204006c0012702c0800000100a042133c70305624949538f350120ba44723e8f94e1166a10dc0209e0e1263de14a5b0b2536, 0x40c51f2665380880501b2540a49291e88ce3cd40482e80dc5783347a7c16a01f338459a8436080178295d0b5ced03a5c6dec0f01b00057113b506fc2d0eab180740000880501ab3814b85658b8cae0290000440280d, 0x220140694e266bfc0dc90339459c29d65c65719625b51674876b309b20b4ac3be84b47a7c2324890cc0d8000020628f94e5fe4cc0880501a06cce51670ab8cae32c4b6a2ce90ed092cc26ca457c2561df2449f08c97781b, 0x68b49200b254e3cd463b23e481835d02e80a0160360628f81101b4780800f8ae0819c88e074b8dbd81e0200027c15c44e57df59e03b49e81d4ce074000008295f545a484954460bc0027809147a178290000040c51f, 0x8302382f40e0062788a1250cac69b88509806d844a0a99c9e80800000206c0c51f0220168b0169212540a49291e71cc1cd45d0c740812103c080473390180400022709e57c64be60400000c51f022b8d07b3911cdec0f01e, 0x77d0967c23209041d222ef0060000080501a064080b8a2c07408b855c6571961d244e0628f94e11c17a070033122788a125634dc42810198000c0001b03147c0880501a0bc082fa080e14eb2e33a057113b2c73674a6cb7c, 0x3a4c55a195c00a0018c3470240140000501a0440c51f0066b89b13b6727480802102cc600901365400c0000101a0745c329a2c040000010300440280d0320400e8b8a2ce14eb2e32b8cb1459d2006bfdbe0ed66136416958, 0x3c0016b81100c00d949885fed080381b000018019ae0220600c936652172070bf62a048099d2654044000018f51ee2a51e8566700a8190004ecbad1f030000009ae00d4580b4909251fe479835d0014cb93b85604400005, 0x91f488ce29c05a0000099c0281704e1d56c804913b7b4201b9f899b0420001031544f0398c14e3aadf8100003a40098c14e026cd410000002044030030374580b4928fe014e39889a8c740f01b00053c091e21a4d91f5a0c, 0x400000081b338080040210360021747b0420000081100c00c2e19c081240044928ff23cf922338e7226a4ce04822d744de35058d0d820310bfda10215a417d1128b6f689dbf03d8541605e02d070080004194461e849402, 0x62a048099d26600a40000100606c1317585e08016d16338044032ff05edf198029374b480880000606c131750400444e1d510cf41b210b05e00000c1984d240044928fef1d221c706b3520121b79e6a26708b05a0002124c, 0x302fc0807e05c0a4000010220756b8706eabfc0d80000200c0d8262eb0be13419a3e08016d160225381abc75081a61902925241cbdbb56c2828c718d88c0440000100606cbad1f022238a702685e08016d1633801a070bf, 0x6270d630a8507000000bb26662a0059af25336a6b9c4627184178000021f806ba492002c948809b40b40000103604c0881d0060a41a98817e1f806ba49203541808004c5d4499a80680a4000010367e809811006bfdbf1ae, 0x99c414c703800000c1ac2a13f070e901313c0453d0ff99cde8458c235107c1a40b6891014f03800000e01bb2310ccc5403502306c17c1c0709e87fcce116308d441f0687da8803a05e00286d0f074001d933315106e6ba0a, 0x40882d03a00c17aff35c0619482f0000040882d0267e40e80306a62194b3304c5d4e902f070a10ebc2a8680d0d408b99c9e8c710505e00000d1f02207401c037304ecc40350267e5999d205ea12150381260d0d408b, 0x5ae1c1ba9754b6df2129e2138755cfb642160bc0000107006c0881d0066b8c434200e5d5be4253a4270eab2c6c878885b9f05e0000181b0520bc1d1ae310bfc0d8000020e00881d006625949750740000087e102b2648838, 0x44405b2bc121a0e0000010701f80682e0280441782d03ab5dba87068400cbab7e418decae11b737365c19b5372dc41d80000200c0881d5ae5d5ba87003696dbe1e21387544339f6c842c1c00000206c0881d0060e01783a, 0x3ad080397504c0e00939f216430434426f81f84081701ab26670303900c46a2c6194108188000020bc0d81103a00d6b8706ea098ba8380fc2040b80d05a052670690600b8e403b02489dcfb7b0644310843688435065042, 0x3a00c189ae030040638076521a83f02d6f60b80800000206c0881d006d08039750620edbe09c3aad90188000020c40181b022075a10072ea0bc3f00d05a0501737e418decae11b737365c19b5372dc41d80000200c0d811, 0x62a0c60e42a0769ea670d886f10080856216dc40700044000cc40351260d0d408b99c47cbb83b000a10349af35a58d83831000004018350221f806ba49200c0400933500d0180000020746ab290fc0b4000010700bc0d811, 0x2345a4828592202c0e81c99c05c02975a3e2e0a01c49b4052021d20042f98c14e06a04d9c3372646021d802000006480b838802c94cda0160000081100606c178380200d4c402d01c098ba88f7680c02f3354407484e0ae, 0x6044074040046200e9ae03c5d68b0142b889c8d95f7cd365c19b5372dc4028000020468b49050b244059c43500726701703a00c028262ea0628f80262a880ae227630270eab6429c0d41a08f01e24c8c0f200400000803, 0x8080a9bd810000004028110fce2c070000020440e80301d45a0201c9202e00a4ce3aea14e20179226a005a840046b8c401e04c5d402b7b516831082c46fc0d80900f7d2094210322181cc434406f4089a709f05601400001, 0x3a07813005a2c0a801490170e2ceba85388b12489a806ca101280f0e6108111016caf05e610d04400000b4201c0440e80303406c1301b000005458130240759832c138468372ce38275e4801b00000407005022075b1385, 0x200000080e022074019ae0304d8013290340000081103a00c099ae0300080d0130000040981201c0140881d006d080828b0360528b01a660cb01308623442d673d04f0108098000240440dc0404406c00001420a2c01811, 0xa044018073100080807007441c14b1566a748038000020756b82d0200000080e022074018102eab5c039ae004ca4038000020440eaff68407803c0400e0000080e0220768f813034bfc0820c6c83484e330a2d0100a022, 0x2965f84eca74500080000100e0440e80c5ae31c06000002030070072b80440ea2065874945b8500a00c131750303b57fcd9660ef8dd0425a49e0060000020380395c0220751032c00a00cc400c02041cba8703120300000e, 0x91eba0c180c0000040b80699c07003800004378028000042400180000200c0881d00a0380395c44e0328b40405400a480b80286b8c41d750a7108d81e2bedfa48cfe350098ba9d5488b20dd09f0780ae2482c4fb0a439ca6, 0x7c70100980000200c02d1602846d1395c44001e4840417075d428df7d72446928b4188414200b650dacd71a501cf8c42397780f94518f206410d20a429aeb2251c10022000011032042967c13e01c00000d169200764947f]
private def sub_c_0_8 : List Nat := [0x8ff23c10a4438e60c474d4174d0d8ea8b7cd364830a814e010079cd9f7321ef004000004010032b801e8b49002324a3fc8f48871cc18139a82e98e9917d6d0d4581100000c00d167c604d8ec928ff350e38130000040ea9c, 0x1240d62bc194ad3e02945b02e8281b86f0d4858088000468f80b80000200801805a2c0201088e91f2492200c00e0500f9039f0f79e99d084d0669b2d83a4d0cf115a0280015313f022000008032b801e8b49002235404492, 0x240bd007000826d20088000020080180c00f45a480089251fe47a4438e60e6a0ba63a0440981f2066467c3de3a109a0c820a6cb60e91d5686fbcf10080000040180200b45a4947f38f3518e81191e0200b00c0092400a52c, 0x2200000803019458040d580801c079e2686fad4580f0000040180ca2c0206ac0400ed1df79d501e000008020060228b49050b244058b8508710d400c1aa75e0200400e40c8100e9f00460d2d66a4368214d401e84df591a, 0x92001c060040110105c1d750a35648a84016038079ae02237df5bdf024349061c078010d642f815c01000001006014079ae01c0228b49050b244058b85080306a9d7808010039e21e6fbd061d53f4ef9cc9c0086b21bd10c, 0x88672d332658c60300000300a011cc3601e631c4382804e3a82380b0000080090320464452cf81740289f02438b350050000021f80682e0100000180400a01cf13a37de7e80380000a00c023eb7421a80380000200c02d16, 0x6526b8f13a33f4f91458715320242424420eb38194290500fc5724d1d415c58afd2c60240000300800802807730d80f13a33f4f9038c9167612d8cace2280e4248094e803245c8e49698e21b048c66388c009000fb126c8d, 0x916125f648a01600001805008009459e27467e838807532e61f23606526b80580944691a19d3285306e8f24b07e0301c848a80cec8b9e91ea0240000300801545ace0503a9d98574f4bf4b180c00000c0200500e02dcc360, 0x10e0a0230273180240000400a00801807010ca4d70f3014025df1e27467e9f20717314c9222469220ccdb80b633434e9114a3d08836a7a2f62c66711746a9346145f875070989e6506fa8058000094c92249167612d19ace, 0x42e2848a17b5421548bbea01a00001805008025d086a00e0219480a7bee14d70c71c034023045352e0c2500c00000c02005012e8403808652029cc1ae92088c704910160000180500801c04329014e60d70f30e2025df00b, 0xa650a60dbd02127e1229fd53a0e47ac2a22e01c000040060140100101605404ba13f2e8c35007010ca4053df70ae60d729936f06c4a80d3f08fd229fd4e90e81f04e0ce285e080d000004010033aaf405703387413833bca, 0x271c008000100263f80b00002004c92014000038013380240000700207404000006014020070102380832900c01c0000400601e3d01902a354040000040100180500e021949ae014e6004bdf7427e5d180b02a03006a46, 0x10080048000060088100900003406008008028028090066f80180001602511809000026480090000340105201a0000696301a0000080d9bc0340000a01801cf900d00002004c8f0180000082400200000cd40020000500b, 0x240080200601002acb002000040060060000380808000800003002008c88010000045d00100000c0480d]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8
private def subTree_s : CTree := (.leaf 11 11 2047 63 3675 115 sub_pt_0 sub_ch_0)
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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
