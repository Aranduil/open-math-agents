import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 946323) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 432800) = true := by decide
private def ptags_0 : List Nat := [0xf0630006e04b0005e04b0003e04b, 0x2e0630002b0630004706300027063, 0x1001718b000780630003a0630004e063, 0xc03528b0c02b28b1c03918b1002d18b, 0x1c05528b1c03528b1400f28b0c03928b, 0x1401748b1802b38b1801738b1c03928b, 0x59471000514710004947101403948b, 0x4dc7100049871000516710004d6710, 0x55e7100051e710004de7100049e710, 0x560710004e0710004a07100059e710, 0x5a671000526710005a471000564710, 0x514810005e871000568710005e6710, 0x556810005168100059481000554810, 0x51e810004de8100055c81000596810, 0x56081000520810004e08100059e810, 0x5a481000564810005e2810005a0810, 0x568810005e6810005a681000526810, 0x514910004d4910002d4910005e8810, 0x4de9100051a910004da91000516910, 0x564910005e291000520910004e0910, 0x5e6910005a691000526910005a4910, 0x556a1000516a10005e891000568910, 0x558a1000518a1000498a1000596a10, 0x5a6a1000526a10005a4a1000564a10, 0x55cb100051cb100051ab1000568a10, 0x5a6b1000526b10005a4b100059cb10, 0x564c1000560c10004e0c1000568b10, 0x568c10005a6c1000526c10005a4c10, 0x4a0d100059ed100051ed100049ed10, 0x526d10005a4d1000564d10004e0d10, 0x59ee100051ee1000568d10005a6d10, 0x526e10005a4e1000564e1000560e10, 0x5a4f1000564f1000568e10005a6e10, 0x56501000568f10005a6f1000526f10, 0x569010005a701000527010005a5010, 0x5146180049461800454618005e9310, 0x456618005d46180059461800554618, 0x5d661800556618004d661800496618, 0x49c6180045c6180045a61800458618, 0x4606180051e6180049e6180045e618, 0x5a461800564618005e2618004a0618, 0x568618005e6618005a661800526618, 0x5948180055481800454818005e8618, 0x5968180055681800456818005d4818, 0x55a8180059881800458818005d6818, 0x45e8180055c8180045c8180059a818, 0x560818004608180059e8180055e818, 0x5a481800564818005e2818005a0818, 0x568818005e6818005a681800526818, 0x5149180049491800454918005e8818, 0x456918005d49180059491800554918, 0x55691800516918004d691800496918, 0x49a9180045a91800458918005d6918, 0x45c9180059a9180055a9180051a918, 0x4de9180049e9180045e9180059c918, 0x560918004609180055e9180051e918, 0x5a491800564918005e2918005a0918, 0x568918005e6918005a691800526918, 0x556a1800496a1800456a18005e8918, 0x498a1800458a18005d6a1800596a18, 0x5a4a1800564a1800558a1800518a18, 0x45cb1800568a18005a6a1800526a18, 0x49ec180045ec18005a4b1800564b18, 0x49ed18005a4c1800564c1800460c18, 0x564d18005e0d18004a0d180059ed18, 0x460e180049ee180045ee18005a4d18, 0x564f18005a4e1800564e18005e0e18, 0x56501800568f18005a6f18005a4f18, 0x454520005e9318005a7018005a5018, 0x5945200055452000514520004d4520, 0x4585200055652000456520005d4520, 0x55a5200051a5200045a52000598520, 0x45e5200055c5200045c5200059a520, 0x5e2520004605200059e5200055e520, 0x5a652000526520005a452000564520, 0x454720005e852000568520005e6520, 0x556720004567200059472000554720, 0x49e7200045e7200045c72000458720, 0x5a472000564720005e272000460720, 0x568720005e6720005a672000526720, 0x4d49200049492000454920005e8720, 0x496920004569200059492000554920, 0x5969200055692000516920004d6920, 0x4da9200049a9200045a92000458920, 0x59c9200045c9200059a9200051a920, 0x59e9200055e9200049e9200045e920, 0x5a492000564920005e292000460920, 0x568920005e6920005a692000526920, 0x556a20004d6a2000456a20005e8920, 0x564a20005e2a2000458a2000596a20, 0x5e8a2000568a20005a6a20005a4a20, 0x5a6b20005a4b20005e2b200045cb20, 0x49ec200045ec20005e8b20005e6b20, 0x45ed20005a4c20005e2c2000460c20, 0x5ded200055ed20004ded200049ed20, 0x560d20004e0d20004a0d2000460d20, 0x45ee20005e8d20005a4d20005e2d20, 0x5e2e2000460e200055ee200049ee20, 0x564f20005e2f20005a4e2000564e20, 0x5e8f2000568f20005a6f20005a4f20, 0x569020005a502000565020005e3020, 0x5146280049462800454628005e9320, 0x4586280049662800456628005d4628, 0x4606280045e6280045c6280045a628, 0x526628005a462800564628005e2628, 0x5e862800568628005e6628005a6628, 0x456828005948280055482800454828, 0x558828004588280059682800556828, 0x45c8280059a8280055a8280045a828, 0x59e8280055e8280045e8280055c828, 0x5a482800564828005e282800460828, 0x568828005e6828005a682800526828, 0x596a2800556a2800456a28005e8828, 0x564a2800598a2800558a2800458a28, 0x59ab2800568a28005a6a28005a4a28, 0x5a4b2800564b280055cb280045cb28, 0x55ec280051ec280045ec28005a6b28, 0x5a4c2800564c2800460c280059ec28, 0x59ed280055ed280045ed28005a6c28, 0x5a4d2800564d28005e0d28005a0d28, 0x55ee280045ee2800568d28005a6d28, 0x5a4e2800564e28005e0e2800460e28, 0x564f2800568e28005a6e2800526e28, 0x56502800568f28005a6f28005a4f28, 0x5e932800569028005a7028005a5028, 0x514730004d47300049473000454730, 0x516730004d67300049673000456730, 0x45c7300049a7300045a73000458730, 0x4607300049e7300045e7300049c730, 0x526730005a473000564730005e2730, 0x5e873000568730005e6730005a6730, 0x516a30004d6a3000496a3000456a30, 0x498a3000458a30005d6a3000596a30, 0x568a3000564a30005e2a3000558a30, 0x45cb30005dab300059ab30005e8a30, 0x5a6b30005a4b30005e2b300049cb30, 0x55ec300045ec30005e8b30005e6b30, 0x45ed30005a6c30005e2c3000460c30, 0x4a0d3000460d30004ded300049ed30, 0x45ee30005e8d30005e6d30005e2d30, 0x564e30005e2e3000460e300049ee30, 0x5e6f30005e2f30005e6e3000526e30, 0x5e9330005a5030005e3030005e8f30, 0x556a3800516a3800496a3800456a38, 0x498a3800458a38005d6a3800596a38, 0x5a6a38005a4a3800564a38005e2a38, 0x59ab380055ab38005e8a3800568a38, 0x5a4b3800564b38005e2b380045cb38, 0x45ec3800568b38005e6b38005a6b38, 0x460c380055ec380051ec380049ec38, 0x45ed38005a6c38005a4c38005e2c38, 0x59ed380055ed38004ded380049ed38, 0x4e0d38004a0d3800460d38005ded38, 0x5a6d38005a4d3800564d38005e2d38, 0x49ee380045ee3800568d38005e6d38, 0x564e38005e2e38004a0e3800460e38, 0x564f38005e2f38005a6e38005a4e38, 0x5e303800568f38005a6f38005a4f38, 0x5e9338005a7038005a503800565038, 0x596a4000556a4000516a4000456a40, 0x5e2a4000558a4000458a40005d6a40, 0x55ab40005e8a4000568a40005a6a40, 0x5e6b40005a6b40005e2b400045cb40, 0x49ec400045ec40005e8b4000568b40, 0x5e2c4000460c400059ec400055ec40, 0x5ded400059ed400045ed40005a6c40, 0x5a6d40005e2d40005a0d4000460d40, 0x55ee400045ee4000568d40005e6d40, 0x5a6e40005e2e4000460e400059ee40, 0x5e6f40005a6f40005e2f40005e6e40, 0x5a7040005e3040005e8f4000568f40, 0x596a4800556a4800456a48005e9340, 0x55ab48005e8a48005e2a4800458a48, 0x5e2b48004dcb480045cb480059ab48, 0x55ec480045ec48005e8b48005e6b48, 0x45ed48005e2c4800460c480059ec48, 0x55ed480051ed48004ded480049ed48, 0x4a0d4800460d48005ded480059ed48, 0x5a0d4800560d4800520d48004e0d48, 0x45ee48005e8d48005e6d48005e2d48, 0x5e2e4800460e48004dee480049ee48, 0x5e6f48005e2f48005e8e48005e6e48, 0x5e2b50005e9348005e3048005e8f48, 0x5a6b5000526b50005a4b5000564b50, 0x564c50005e2c50005e8b5000568b50, 0x568c50005a6c5000526c50005a4c50, 0x564d58005e2d58005e9350005e8c50, 0x5e6d58005a6d5800526d58005a4d58, 0x564e58005e2e58005e8d5800568d58, 0x568e58005e6e58005a6e58005a4e58, 0x564f60005e2f60005e9358005e8e58, 0x568f60005e6f60005a6f60005a4f60, 0x5a506000565060005e3060005e8f60, 0x569060005e7060005a706000527060, 0x5a4f6800564f68005e2f68005e9360, 0x568f68005e6f68005a6f6800526f68, 0x5a506800565068005e3068005e8f68, 0x569068005e7068005a706800527068, 0x564f70005e2f70005e9368005e9068, 0x5e6f70005a6f7000526f70005a4f70, 0x565070005e3070005e8f7000568f70, 0x5e7070005a707000527070005a5070, 0x5e9380005e9378005e937000569070, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbc862010b4462010ac462010a446201, 0x9188201089882010bd862010bd46201, 0xb1882010a9882010a18820109988201, 0xbd882010bd482010bc882010b988201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010bc8a2010a48a2010b44a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbc8c20109c8c2010b44c2010ac4c201, 0xa4a220109ca22010bd8c2010bd4c201, 0xbdaa2010b5622010b5222010ace2201, 0xacc83010bc883010a48830109c88301, 0x91ca3010bd883010bd483010b508301, 0xb1ca3010a9ca3010a1ca301099ca301, 0xbc8a3010a48a30109c8a3010b9ca301, 0xa44e30109c4e3010bd8a3010bd4a301, 0xa48e30109c8e3010b44e3010ac4e301, 0xbd4e3010b54e3010acce3010bc8e301, 0xace23010a4a230109ca23010bd8e301, 0x920c4010bdaa3010b5623010b522301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbc8c4010a48c40109c8c4010ba0c401, 0xbd8c4010bd4c4010b54c4010b50c401, 0xacd04010bc904010a49040109c90401, 0xbd904010bd504010b5504010b510401, 0xa24e50109a4e5010924e5010bdaa401, 0x944e5010ba4e5010b24e5010aa4e501, 0xacce5010bc8e5010a48e50109c8e501, 0x94525010bd8e5010bd4e5010b50e501, 0x9c925010b4525010a45250109c52501, 0xb5125010acd25010bc925010a492501, 0x9ca25010bd925010bd525010b552501, 0xb5625010b5225010ace25010a4a2501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xa49060109c906010ac506010a450601, 0xb5506010b5106010acd06010bc90601, 0xa45260109c52601094526010bd50601, 0xa49260109c926010b4526010ac52601, 0xb5526010b5126010acd26010bc92601, 0xa4a260109ca26010bd926010bd52601, 0xbdaa6010b5626010b5226010ace2601, 0xaa507010a25070109a5070109250701, 0xa49070109c907010ba507010b250701, 0xb5507010b5107010acd07010bc90701, 0x9c927010ac527010bd907010bd50701, 0xb5127010acd27010bc927010a492701, 0x9ca27010bd927010bd527010b552701, 0xb5627010b5227010ace27010a4a2701, 0xbc928010a49280109c928010bdaa701, 0xbd528010b5528010b5128010acd2801, 0xace28010a4a280109ca28010bd92801, 0x9ca29010bdaa8010b5628010b522801, 0xb5629010b5229010ace29010a4a2901, 0x7a883110728831106a883110bdaa901, 0x7308311082c8311062c831108288311, 0x728a31106a8a311083c831107348311, 0x7aca311062ca3110828a31107a8a311, 0x83ca3110734a3110730a311082ca311, 0x83d431109b5431108b5431107354311, 0xbc1431109c143110bbd431108bd4311, 0x8bd6311083d63110bb1631109b16311, 0x8b58311073583110bc163110bbd6311, 0x7a8c4110728c41106a8c41108b9a311, 0x730c411082cc411062cc4110828c411, 0x83d44110bb5441107354411083cc411, 0x9b16411093164110bc1441109c14411, 0x941e4110bb984110bc16411083d6411, 0xbb5451108b54511073545110bc1e411, 0xbc145110bbd451108bd4511083d4511, 0x9bd6511083d65110bb1651109b16511, 0xbc1e5110bb98511073585110bbd6511, 0x83d46110b3946110ab5461107354611, 0x9b166110ac146110b3d46110abd4611, 0xac166110abd6611083d66110b316611, 0x73544190b41e6110ac1e6110b416611, 0xa3d441909bd4419083d44190bb94419, 0xbc144190a41441909c144190bbd4419, 0x9bd6419083d64190bb164190a316419, 0x73584190bc164190a41641909c16419, 0x6a8e5190bc1e4190a41e4190bb98419, 0x62ce5190828e51907a8e5190728e519, 0x730e51906b0e519082ce51907ace519, 0x9b5451907354519083ce5190734e519, 0x83d45190bb9451909b945190a354519, 0x9c145190bbd45190a3d451909bd4519, 0x83d65190bb165190bc145190a414519, 0xbc165190a4165190a3d651909bd6519, 0x9b9a5190bb98519073585190bd56519, 0x9b947190bb547190bc1e5190bd5c519, 0xa3d471909bd4719083d47190bb94719, 0xbc147190b4147190a4147190bbd4719, 0xbbd671909bd6719083d67190bb16719, 0xbb98719073587190bc167190a416719, 0x7a906210729062106a906210bc1e719, 0x82d062107ad0621062d062108290621, 0x83d0621073506210731062106b10621, 0xbb946210ab9462107354621093d0621, 0xac146210bbd46210b3d4621083d4621, 0x83d66210bb166210bc146210b414621, 0xac1e6210bb98621073586210bc16621, 0x9354821073548210bc1e6210b41e621, 0x9316821093d4821083d482109394821, 0x9416821093d6821083d68210a316821, 0x939a821093988210935882107358821, 0x7a927290729272906a927290941e821, 0x82d272907ad2729062d272908292729, 0x83d2729073527290731272906b12729, 0xbb947290bb547290a35472907354729, 0x9c147290bbd47290a3d4729083d4729, 0x9bd6729083d67290bb167290bc14729, 0x73587290bc167290a4167290a3d6729, 0x939a7290bb987290bb5872909358729, 0x9b54929073549290bc1e7290bb9a729, 0xa3d492909bd4929083d492909b94929, 0xa316929093169290a41492909c14929, 0x9c169290a3d692909bd6929083d6929, 0x6a928310a41e929073589290a416929, 0x62d28310829283107a9283107292831, 0x731283106b12831082d283107ad2831, 0x9b5483107354831083d283107352831, 0x9bd4831083d483109b948310a354831, 0xa3168310a41483109c148310a3d4831, 0x9c168310a3d683109bd6831083d6831, 0xa358831093588310b4168310a416831, 0xa41e8310a39a8310939a8310b518831, 0x83d49310b3949310ab9493107354931, 0x83d69310b4149310ac149310b3d4931, 0x6a928390b41e9310ac1e93107358931, 0x62d28390829283907a9283907292839, 0x731283906b12839082d283907ad2839, 0x9b5483907354839083d283907352839, 0x9bd4839083d483909b9483909394839, 0x93168390a41483909c148390a3d4839, 0x935883907358839083d68390a316839, 0x939a8390a498839093988390a358839, 0xb354939073549390a41e8390a39a839, 0x9bd4939083d49390bb949390bb54939, 0xb4149390bbd49390b3d49390abd4939, 0x83d69390bb169390a3169390bc14939, 0xac1e9390bb989390bc169390bbd6939, 0x9354941073549410bc1e9390b41e939, 0x93d4941083d49410939494109b54941, 0x93d6941083d69410a31694109414941, 0x941e9410a39a9410939a94109358941, 0x521820004a182000421820003a182, 0x439820006a182000621820005a182, 0x639820005b982000539820004b982, 0x5c9820006c182000541820004c182, 0x4c2020006e1820006d98200065182, 0x65a020005ca020006c20200054202, 0x4b282000432820006e2020006da02, 0x6b282000632820005b28200053282, 0x5ba8200053a820004ba8200043a82, 0x6c282000542820004c28200063a82, 0x6e2820006da82000652820005ca82, 0x653020005cb020006c3020004c302, 0x4c3820006e3020006db0200065b02, 0x65b82000653820005cb8200054382, 0x5390a0004b90a0004390a0006e582, 0x5410a0004c10a0006390a0005b90a, 0x6e10a0006d90a0005c90a0006c10a, 0x5328a0004b28a0004328a0003b28a, 0x43a8a0006b28a0006328a0005b28a, 0x63a8a0005ba8a00053a8a0004ba8a, 0x5ca8a0006c28a0005428a0004c28a, 0x4c30a0006e28a0006da8a0006528a, 0x65b0a0006530a0005cb0a0006c30a, 0x5438a0004c38a0006e30a0006db0a, 0x6e58a00065b8a0006538a0005cb8a, 0x521920004a192000421920003a192, 0x439920006a192000621920005a192, 0x639920005b992000539920004b992, 0x6d9920005c9920006c1920004c192, 0x652120006c212000542120006e192, 0x543920004c3920006e2120006da12, 0x43a1a0006e592000653920005cb92, 0x63a1a0005ba1a00053a1a0004ba1a, 0x6521a0006c21a0005421a0004c21a, 0x4c39a0006e21a0006da1a00065a1a, 0x65b9a0006539a0005cb9a0005439a, 0x5cba2000543a20004c3a20006e59a, 0x5432a0006e5a200065ba2000653a2, 0x6db2a00065b2a0006532a0006c32a, 0x5cbaa000543aa0004c3aa0006e32a, 0x6e5b20006e5aa00065baa000653aa, 0x34000000240000000c00000004, 0x5c00000054000000440000003c, 0x94000000840000006c00000064, 0xd4000000c4000000b40000009c, 0x12400000114000000f4000000ec, 0x174000001640000014c0000013c, 0x19c00000194000001840000017c, 0x1d4000001c4000001ac000001a4, 0x22400000204000001f4000001dc, 0x56c000005640000055400000334, 0x5a40000059c0000059400000574, 0x5dc000005d4000005bc000005ac, 0x60c000005fc000005ec000005e4, 0x674000006640000062c0000061c, 0x6bc0000069c000006840000067c, 0x7940000078400000774000006c4, 0x7cc000007bc000007ac000007a4, 0x82c0000080c000007f4000007e4, 0x89c000008940000088400000834, 0x9b4000009ac000009a400000994, 0xa1c000009fc000009e4000009cc, 0xa5c00000a5400000a4400000a2c, 0xac400000abc00000ab400000a6c, 0xbc400000bb400000aec00000adc, 0xcd400000ccc00000cc400000bcc, 0xcfc00000cf400000ce400000cdc, 0xdec00000de400000dd400000d0c, 0xe3c00000e2400000e0c00000df4, 0xef400000ee400000e6400000e5c, 0xf1c00000f1400000f0400000efc, 0xf6400000f4c00000f3400000f2c, 0xff400000fa400000f9c00000f7c, 0x102c000010240000101400000ffc, 0x10540000104c0000104400001034, 0x1124000011140000110c00001104, 0x11440000113c000011340000112c, 0x116c000011640000115c00001154, 0x1224000012140000119400001184, 0x13340000132c000013240000122c, 0x13540000134c000013440000133c, 0x13740000136c000013640000135c, 0x13a40000139c000013940000138c, 0x13d4000013c4000013bc000013b4, 0x13fc000013ec000013e4000013dc, 0x154c00001464000014540000143c, 0x165400001574000015640000155c, 0x177c000017740000176c00001764, 0x17ac000017a4000017940000178c]
private def c_0_0 : List Nat := [0xcf989f3d629c5200322e22c47b8c00645c91b8800621c8acb722800d6f5f77080adadb5c006c35c7b58005c1604beece6c3001a82e0dc100002ee0dc1001aeb6a6d6d77afb506d7d8402f6180b001adef0ee1001aa6bed7d, 0xdd2cf0210416c5ba000113184e17748008150233fee680ed54de1be67e30860372dd000205408cffb9372b3c184cfdc2ee6183b9c0040781210373000084235b16e5000d7db008ddc800322e7ecfb9ff42680dc7a0742e25, 0x6c1bb400354dd86ece00c417edcf76800c66cfb76000cffbaa04eeb67a11020b61dd4000620c1709bac0067fdd2cf1c23820842fdb136380e11375000cff022056e7dd0d81afb53084105aac07379ba00040a8119fd9d6e8, 0xe1dc30a2de4001edbdc479bb40067fdd1bb7726efde1bc4226eb67bba0004068100ff788006c3bb0468c467bbc0006e8cfeceb75406ddb02777b3b17e301c36ed0019ff776e6dde001b13630880fe03eee001bb41f844, 0xdecfeb7a8007c9bd379ef26de8150527c6f39b9fc8a2cde6859d02d6bed15b082a0a04f9b13480aa81dea3e3740114d3c0b79430b7b000de8e01f68a214e30d9a3c034239dd1ef50018cf368a240ae037a0007faff102ef3, 0x738e5c9e6f8001bd77b6f4de4fe902b8014429c89b3e67acd1c1844342e8c73bf3780154613ff8043937b800de8dbcddef6700815fd379cdd9bcd0b3a05ad7db083fdec0005111367ccf59a03f342d7da988ddec0037aa05, 0x7f38845166fce19ecd0e7cce2ceb3ee7205b9f9afb45ce60a89f13fce8d21cee7540f9d9c4678252dd33cef5001bd77b6f4de7bc9c00a214e44dbcb3e65acf71a6356681131b1a180f8ddd1e391cf8ede063d18430cad3e9, 0xcdd9e9fce6fce19ecd0e7cce2ceb3ee7205b9f9afb2f6c39cc1513e27f9d1b134873b9d503e76cf1bd894b886ce6ef7b8c00ab02df1845de80001483f7c9bdc00374cf3bd8006f4de6dbf7aef6defbe102a0a4f8de73767a, 0xcbc29903bdd6ae235ac20c34ee8072bc0184305f5efa000e1f2f343cd788b36623c4989b14647c904eb1536ac57bd494bb8773be0fa0a46e9be4003df7bc69f7c0006cf8b37a8006dfbcb79ef4deadf9c2621144e0102a7c, 0x180309f3efb001bd32f343ddadbdc0387df2de5c213a666dab7d0a47bef79ad6f83448f1063a6740db9ab8e511af01a90c21820a9f5b52000ccf2f33b6cee0c94b6cdf4f79ad6f8478830153a01caf00610c17d7be8006ed, 0x147bfc000501c656d98efe00081c5237fdfa001a96f4cbcd0db7bde6b5be11e0a9772d5d9bb6ec482350602b7fadfb7e386c4588f7e000df60ab7e353251bf00002a694d4c9e38c180309e04061ce6e9f36fc000e78723c3, 0x7baf7c538a46fcdfd04b7f000d4b7a65e687bb735b6fdf82937eb866fee7b1166cc4789313628770ee5a6ba4c547d315ba7c59bfb8020914edfb7e0007c87032f3dd6ae69dac3c1714148973f3dfe9f01fbe8e0000198b47, 0xcd6df9c237241588b36357c462f816e247727d0d3b65758ec871365000dbf803976ca4adc51c07c8fb0280406c6d94006fd7ea140adb31e000002895c699bf400352de8f75ef8a76fc82904bfddf8001a96f4ddadbf7e1a2, 0x40e0a9ad352000dfdb7ef4ddbbf0d13356d8d4b2f343cd6ff5fe13a6ca29c89b57706dcf1166c34f88c5f358c48235dc1f46e5c01cbb6625ccc4286f76a4001d63b21c4dc8003fcde9979a1bfd274dfdb7eeddf86899ab52, 0xcd881b11b9ec4989b143b969ae93156f834e4b828e2b148e2b16387381bf85f404820389b98006a4db19a829dd8dcf76b5940cdb00065e6b2d6400365144dd1b9800342ee1dc9f46ca001b7ef4cbdbb5bfefc344db19ab52, 0x6ae390161a8df0f0dfa37518444de033d0a4dcc00373cbcd0f35e22cd988f12626c5191ddc3b969b920fa029c54e9dcf62b0a18b19937f6ebbe5b98008230407137f000144ae3321c8cc80065e6879af7fb38dd8d65b1e22, 0xcdb9bb3d66fce19ef3e671cfb9cb3f673ce99d73b6e4758db000678ceeeb0003736cad49c263367ccb71a6356698db1be3840adc5d3913052cf5afb5311ae900036c6a597b76b73708e18523df7bcd690320b478e7b7dba6, 0xde211375b3dcf200322928cffa01b06e4666d24d0eedd039e19d8a36b2f75e323c088f15e28006d8dcdd2352708e1889b8367a290173de6dc6a33c000c67978513a4000ce1ac9a26e6001b66796e6d95d2621144ce9b8a05, 0x84f85e00501ceedb77800786390733e17800fc61c0bdde001eebdf14dbac003a46a5bc85138467ccb71a63566829c14e36c6f8e102ba31cef00610c37d302c1feea0019ff77e79dd9bc062333707ba85fc06cf200377e7f, 0x17dc00003a43422899a6ef000e91b6352dd59af76b43ddf88b3662317d8937a373053c0375000df8f841f840817c00000500a2dff7e0006a2d68d1ef4001bab76ba46d8d49c238667dbac53913052689abb83148d6b778c0, 0x6e39bd02eed345be5eebdf70829b37800cdccf814bf87f29f337800cf59bb10e22cdf9c33de23cf99c73b624cfb9cb3f673ceb9d337000dd5bbf76f01dd4003753a46d8d4b35b436e60a73c622e0188f7a624e0200336700, 0x666da9a933e052db3383b57bcd6905a3c350d5dd036e05a395e03f0184145e1bb5000e119a1a1dd7bb5a933e052db0521a314ce0dab88d05ad61b120b350e8072bf00a2141dabb5001bb4d16fa7be2933800070edb1a9375, 0x6a4689de33877468cfa1a67bcd3daba0b11ae81998550a44ea073c02b46fdf33b5000e1da938467ccb59a0293424a376b33dd6ed5be8a47bc82d1e1a86aee81b70e578030860843816fa01fb2d000e1dc2334343bad96928, 0x716140b03d4ce400198b41252235c7b4f25d9c40038714868dbebbb052cc5a092e11ad1b3800067188f11800662d85a088d69e6a097346c4600196e21c4588dc3b52ddb891dab597baf7c149a6148ee9beef9c4400376b6c, 0xc979332764fca4815c3b52028d073888d350d3c0a000052df729b8871c6ec603c2716f2a05850086f4df93330280500036cc4468596e21c8f9272564bc9993b27e5240ae1da923c14c699dd336ce19c414e53710e3cddbc2, 0x342cb710e47c9392b25e4cc9d93f29352028ce1dd0293e994da7b8805c0fdd03c20aa0500036cc4468596e21c8f9272564bc9993b27e526a4051a73613e80a5a7e5305ce21d01bb0aaf080a0006d9888d0b2dc4391f24e4a, 0xace83380006d9888d0b2dc4391f24e4ac979332764fca4d4b11829ca6815beb870299c1c403f180f300a000052df729e54cab958280e47b19c000622342815c3b6c6a59c80a0a4346df5de3bb0526a1b0e70028001b6622, 0x342cb710e47c9392b25e4cc9d93f29352c460a729a056fae1dc403f18102de1b8c1c8fc8ad36a6679c5de3ba258698dfb89ce200338a0b34ee81a7856ce2001c7bcb25c115a7e71001958d10501c8eea089f42b4d3d9982e, 0x34391f24e4ac979332764fca588c14b7dca79532a814ce0e233883f18102f3967369e0b9d0055806391f915a0acccc0a000350e3c9712f6d59cc003bc774694fa1bf71cd3de012d2580b999ba008a575cce72000051b6622, 0x6d8d4b75014cee0a596eed6e6050006ea6a40533b829682cc596b7140b9b5b1b61054235fd940418d19968006a5ba80a6770526872362365a0000a646cbd9b5029a16e20500066f65a05337014000cb710b876d8d4b11205, 0x7b99c800645250685c6e71001917316700019eb1c622c539ef378001442f8713c4c520019a37378af1b11000c8b8d9e3000c8b8dde2800c698d5b9800c8b8a77412878b9e60440adceccda4ee9028685c16ed78c28d96800, 0x1bb73c0a37bef75e10a414e699c2b6dce882b3a800cbce11c16727be2919fbdd6b2cf0718e8ce6dc1fe9a5346db5d839e0a60a5fa3600579d00065e05881db6be17e2fc0d28bf0a6ed0d23587820b820beace6000540a3, 0x150e10529136ae2359d3332519e400624dc7979eebdb6ae23724113708e0851e760019159d333251920006452506e9c6814342d605423c7baed400387029979a1ee4666ce9a012814991defe4876ad0c00675704e0c89e75, 0x7baf085223c67ee15ac04011b9f19e6750019171992865a6eb38b8dceaccf726ed68702dc138376b9db3c88d14cd859f840cf8f901482e6fafa1050c17cf9f4000501d0f85ff829182fb5f520acf800322e24dc7979efbde, 0x67adddb693acfc81773e7d0a814e08bda76e38dd93d5347ba80064540a4e9c6ee7000235b1358ce4f7deebc234a8f0d20e871aed33e853cfc0002182d7c59f400645c66cb4dd128ce302dc6eedceaccda1ee4cfa28defb59, 0x1005fbece060032293a14868db5b9ee040a4150407e8ffd3e2ad7d5c0800645274f95e182a73c68c9539040bbb781000258695a2f01000ce9b888dcfad882a053764f55ed3b7347be800645674dc719b3c70823416b62, 0x7fbddccc037c84ac28940740d31b13f90ace8ddb205252e4382800374d39a79f4e080032f357e060001482a7d9c08000a3026f8009800c8a28dc58e81c6dc49d0a46d6ddb809a3e04e79d86430520a809f0372affc60813, 0x6620fd9880007dc1e06be31c40bd9eb3c227c1c0003e0ac3a1b133ddcc2fb8380007cffe038561d22f99ef060018cf2367f07d9205f03e000e7781b456c2d7c2870578ee20df129732e84a00297d1c140035f6c2141ce9bc, 0x275b9c1f361662dd1b5f0677e0fc603ec662001ba36b149c18006457f8ff49d3b273c0f9abef3693c1b7bf076620bc2abe3662001b7b606c4cc5c237e17c0b742361d0bbf0713b2662001b0113186cf59833717c4ba03408, 0xc5b89f15e2a09e000d2b4509e68ddfbd33786edccc0b734574ca83e253035f1bc17204f5063ea6e2e8c618e267813c001a568ae79d933105481ddfbd35b657e06bb1782d302792b34ed85cc83f37cf2827800c8bc0dfebfc, 0x8169f1063fa7d44e956b90804579ca39d252ea0df84f77acc40070173a68f179a5e06d15b0b5fe0aefde99bc07f025ccb9c256575f1c0227a501fd04f7c8fb1b7baa40ad25eab9005fc1db134f6d60a87333c6f7b8f17625, 0xa300cae800816f4caebd47e282dc5bca280ab6013992bc5740015d5b6d19eaba340a831fc95d00102a05f046c2d6da2be40a0f4d9895d5b6cc1ea8e8028cc40039e81af51f8b316f6cc4003a36e239c71633678dec00645, 0x782159eac111c8cc400371dcece8740136c411417be3026001b8ee740a38f7d3611d0ceb7201377ecc42035be0404c0002f7f2f8f738456b6001b0bbf7a810052f022bacc4003616b60ff81b456c41020540be08cc4ae850, 0x7a7c24003e87d60ab848004f882df9f0800190c94f0700191719b34c698d71b6377518e09d20571bc14006451d38cd9a6480adb916db58750e100a0a571af3cad3a80019156d8e8151039ee95a478e35d4000c66d899f845, 0x6e28149d2db708e199f3756d5c1dc80a47c0e50d1709180309cb3957c4ff8971604f84f828ba67ea81b8480079629784f0900190320e42e12140b03d3344e7b2182a40ce59f603fe12000d3f087d7c241503f74d00cd10e4, 0x664cf1e98a66d6dd895634000f59c9be0252ef5d99a5e16001b8ee4146f59f03c21482fdbb1a5346e7dd802d4f882428b617d0fd414f0a001917198e9669923720566c5b9b1a635c6d8df1c639c778f71f63fc81907213b5, 0xc6a0016d8e9c66cd3246e40acd8b733b56e3c171a358cfad5d9e0a5c68003228e9c66cd3246e40acd8b733b56e3c171a635c6d8dd6de38c724e902e3bc7b8fb1fe40c8390b848e8e14e4321f0b150f205f84080300de5843, 0x7c80a5cf6fb1c89f201ba618069c973e868c11460800c8adc50293adcfbab19b3adc804de10a3150e4321b31182f51e085155b00deb84078e299b5b7625404c00633dc839600e7d182d85e4634c6af54288c10000fc20403, 0xacf91e141176c0a4723d573c68809800c8adc50293adcfbab19b3adc804dbab876d4cfb83b90148e51f01a2182141cf3b2df78d1e0bb134e04c006e4052ab422bea6c49f015702180cc5ff3f41cbbec003957fc57998800, 0xf7b2f34fdf0691dd70b000fe5fd82ae120019d371e07beb3e8e40a904782800e06f6f7d343147be8000a6148f6f7d80070ee17390c10018cd9d6e46e38e31cee740b8ef1ee3ec7f9072101367ae142288d05ed85f1855, 0xcc400046b3469dc385f1bf348cbdb88a505edbb8700069c690963bbe1c0032f6e46b41177308d7bccd19e1ba14bc3017a086e2e8df10e7e1a0032f08d6c2f8db70550adbe1db70c000f79efe5ee1789371b3d150295c270b, 0x7bdc2c5284505fc3382800c8bbab19b3adc8dc5f23c2183bedad3de417c1784e62275be0003de47998b31000e16e5386e62cc400322e5edc8d6822ee611ad85ef65fe1d98cdd662cc0cf0618a56e20bdf1b6e0aa15b7c3b6, 0x146d65e16eb67ee142067c02600322b8d7884e8ad63ac798f77d000c67b9381bdd7b60b7728c1146fa86033e052f9f72800dd58cd9d6e4df1c2deebdbdf428c2833edf00019d371c67c145338770a3a052b5878211785800, 0xce6dc3398008178cf7d6ed147ba5efb597ba2910533f7d410014be7dd200319ee9678e082133f6b429374800dda28defbdd78429053b85ce9b940040b79a28f393c970a3033e000c66dc59d6e4dd404f7c40bdcbbe80a6ed, 0x7a43933e0000278ce05e7370ccf9c26fb18030889eeb6b4f799ee7c7dafa414a066ad9cc006fa029bb5a90a7418d7d033c07ce1482982c7e99f000013c679f376ee5147ba5efb597baf09b06e46bed4c520a71c6154d1b3f, 0x22630f75b5a7bccf73e3a3dd405376b5214e831afa0678014829bc37e8300163e7cf8001d1bda1c8399eabb2802f8b748554f8fc77500040c68851b6fdd200322e3370844d9e8c370dbed9f0e7802f002a8a7e1ad24ad40d, 0x693be8ad3d57b238f7d00079cf4471efa00191719b3c67a235a493a6eede13e6f80019173e6336b4f7c51e726acf6f76b3ddd4cf046b49275c25bba7cdd400322bde7be30f82b49275c253e20b7d5ba80063370ccf9c26fb, 0xce80031988d0861519ebe218a3a787eea0019173e633dd5c319fb852279c862b3c7baf0b870e8274f07878a96dad273f67e000f8de0a08e1e001bd377059c3800633149bef76b3cdf19cb7d3c2cfa38c2a3d5e1800322eed, 0x1479c9edb85df4cf3753492b4f49e70e4ce600322e337bf9c99e8a37b630c73f0d802d247195a79dbe800674227bedc2e7400191772e336799d051e727b6e17753492b4f38718e48219d000633678f75e16eadf42933a385, 0x74e054000e3df5be8000e4806f5c602db79100556efa000f5dea0e4dd4000628e9783b94000430a9ba9e067e0018ce05bed7379d06033f081b91a9b4a3784a5dee7c000fa5cb93bce800322813c679cf3e67e747b973a3df, 0x782f5d56b317fcd2029815000b6c2abfe6c610b860007164edefbccde64f1a402add4d7f19e46cda288d0a056e3be80002c084fab75000c8ae8cad6ea5b7be9df8c0786f2dc62ad802f882ab636960b00abfd756e3c9513b, 0x784303866fa001be9e03d355a28dffbcc181be8006fa55affdf18c0786f31c605314682caf355754e38d392a763be8003ca71228de38c0786e30af6fa001915d195a692e1319b3cdcacf5c2815146f09e60e3180f877d70c, 0x7a6001e00a47a638c723e478500c60042790d5454a0b37cdb9d99a77a600054ee5dca00322b84c66cf1d195a69205454a3c67ae177d0e31c8f91e140314682c6036e78e69d56bbd7c66f96dbb302a001d1efa5b6f4c51bcc, 0x7a6001a4bd371e8f1c7800149c3156be280282471bab7a869786855760d2cb012971ee3c000450aad5386800148f20606fae18db5f81a577ad55d582a6a6d289493c73bc3000209056faf860001c639201efa000f01e9aad, 0x34eef5aa12c052e75a513b03200029b55698579c712a278e9dc70000a4f95fe8536c6d301715e7c6e2556f0d000301e384237cd57860001488f1e0bd455a38c726fa7c8301c43d36daf9cd293b744e749e3d300082415bf4, 0x7c429da48450adc3c0a800c8ae1319b3c74656b3f34902bb959eb85148e3c293d3032db415be355ae25e38c0e1a0b09f34c02a000290a4e19beb86b8e033008162ad6aad31c492c032001ea38e804ab5e53897d4065b73f1, 0xc8b8cc09e73c718e71de3d02bb9c9d2056920659e384df19f846e7d05a10c62b620a6db5ed3b7822694743ca7822a009800c6644c61b3d70a234178456c2f8c2b0558230047301900191719ba32b59f00a91318639d9ebc0, 0xcea04d9de40704e0c89b7102a065e993ac758f009800226dd1b3bd37a600089bd36b0f79ee676346299bb3d300044c52bdd7b62a1a1b8f7a6001c73bd25468dca38f00068894b9371c0031c639c760640063dc7d8fc0a800, 0x1bb451bdddd66991e20a70ae7c620e5782ed400013c66cb59db8270644f1bbd3374ed5c6e760286991e0c4782ea072e3973e829d4000746f98dd639000fc71b371c6e0032293ac6c003229287e200322e336e78db1bb2d, 0x1cb9cc003db7b9c1452efb70b8fc006edc7628defbdddd629d1e20a70add8621a5782e7c72e3e001bb719b8667c051a936cdf7badb06e4694818171a2088fa1de8c0254e331d800026cb4dd38dddaed5e9bb50019e1a1bd3, 0x7baedcd2e3f000e105fe33679bb451bdf6b2f745223c414e15ac36d188695e0b701d014903bf37d00bb1f000026ed71f3b50018f9c6b49c7f9cdc36fbcc5c0f3e8541ccf6b1f000c6628deeeeb67ee14898c414bc2de0f0a, 0x146fa5efb597ba81c5223c7fae15ac02e1898d1f1e3f000e131de3b000cb5dae390266e9c6eed7a628defbdd1488f1c28c4c68f05e9800026cb5dae3e71b8fcdd3b5000e1319b3c71ad277c08dcfa0b7393620a814db6bdf, 0x708f38718e48204e8003a876ae19c292825000322e722504e9b8ba32b43a5e8c0d1c64a0006452b4f4c00013c66cb5dae397a6dc71db8d6939f99e357227989c28a676a001b8eedc7628f1fbdfdca291c2e3b001bb7198bf, 0x7c6ddc00384c7dbe3393ce000e177de3edf0de4001287bef79bcb784f882dfd378000f79efe336b44a3396796f2d8105f096f200319b3bc80ea00063ac784e8003a876afc71b3a37a64a09d3d21c9036062db2500037d8a4, 0xcc79bf3865f1824a09d000c8b98094000c66dcde33c565a4a09d0157503046080076a304608007e2cb719b7378cf149413ac7af4dd18136f0de5bbefb226cfdbd648183b91ee82a412fe0608007098f9bbbce188f653e0e8, 0xcf5a101568d17cde747b7ad23a4828c0f7cab6c74840084f89e03b571af271b1617facc1030566baf38000a2dda829acbfd40ced400645d20de800645d1cde4001bb37902e0503e17cdddbc00066804dbb800cdbb8b23b2d, 0x374d277263bc7c291f03da1463919f3b207fba5f0e3e000e1851bd970b8f31f00017e310718e87ff8f0003907aaccb7f411c7600060e220338e80032dc66dcde33c51820671ee38c6cf4f1cbf800038b4567bd0ba2db1b61, 0x668305b1b610559f9febfcdcf988006e31c5a2b3de856c6d433d6840558905f3fddcf988003386de0a7300006698f809b6067a050748a9188f0720000ce3b9db8e3f000fe196e336e6f19e28c1032055d46380278e773a05, 0x6c3bc33f08d71acf4748a9782584006e31c5a2b42b636c2d434208d0a98905f40c81c28828b8d81e584743302c2003303a1cc4143378e281b0316de620018cd9a01307f98c6204467b9bc006337ff8d02b33dcc600331633, 0xe0eff5ce93ccea00330672052e87398501c5036062dbcc000319b346e6305fc3c6692f14d0e38754817398006a998b718e2d15a15a8684c482fb38e720018cd9a0c17f0685a4e62001983310292c398000161c66cd009bf8, 0xcecef5d59bb252fa5ce93ccf0000df12a7399d8000c1ce38f9fc013782e2b1a05670ad29a9e76cf0300ddb9c77a03c078007d39d1ce80f278eaf3c000c8a03c078007faea8dd92e7d2e749e6760000ff20be972f90814e60, 0xce2e3773e400899d77234a6a603f3c67305ce81b763401e000dd9297d2e749513c7579e00035f66804c220c1c458e373bf871a03f3c23c73e0adf18557aceccd380f000cd060e22c71b9dfc38dce204c07ee4694d4d1e3c0, 0x668cb71d01575004f1f0c1c458e31fe7817efe1c6e40dce11007e755b639f723c1cf22a5c280f000e1319b3c7fef8de08e41c68f054c0267a0adb6f0c14828dec6790018cd9f38401e39f3c000750cd060e22c718f9fc013, 0x1c7b95a538870a144520a37b0e080034bce44a71f800c66cd196e3a02aea060e22c718f9fc01371b8ff73e78c802fdf480f6c39d446ef36979d0078006c6d841508dcead2b3a800c7cfe372648cc4d2f393532539d400633, 0x34ef95d1346790108951c0730e74cae4f000234dd84081610f3ebe2780dc4161c17d6821a312e27ae6104000c9793f2664ec9800322e4ec9c001acb5834f9e000645c8f92b24e74000d91b8ba3c66cd1fc00fdd8e09a4e3f, 0x24689a392925cd19cb1c0c9e10821c0b024001f13c005a8f1b8bcd38393c00651410049c40120019472908dc9e4a7299bb080d1c1540b34e10f3eb467c4e61b8812382fac09000c8a0480900077e14728e5225394da382a, 0x6bb92c94bd37cda39cf82c056e05fbb6e740039e10c4376fadcb04232ae574800034c6fc96b89d1c000fa12f75af4df31c171469cd435dcf8001a834f25ed18d39a86bb93c00647dc59d1a83616c7b9046b4fcf193328a08, 0xcf8ee5dde9034403b7c6f07c4e7c211bf79302cdd80e0000b015b6ede02a378000082f8815b6e7403a062401df000376e4b7a6f9b4739f0580adc0bf76dce80070a8de01046240101c001f5bc8379bc000333674d05acb47, 0x78882b7800001d91f716746a0cd1b0b63772d3c46e7c084f89e002b6dce8074be678882b480008166ec0963672ed2c94e7c00102cddb637ccfb9f48e205592dacb5634404800647dc59d1a83346c2d8c09341674ccf1b64f, 0x7d2e5c9e690000ff5b2371746e0b718e2d15a5207b61d2a144298be024fb9f4e24084289f13c06bad700c67c001a4007647dc59d1a83346c2d8f7d0420259f37388dcf0048003e2781bc0713adc96691acbdc345be8003e6, 0x6bad70d13b5000dc49d40dcf99f0003716a8eadbc3fd6c8e8f3e0e7df438b4569481ed874ae960a22fb4c0127dcfa74c842144f89e035d6b80633e000c8ba634c0002278cd9a3f870ad27486fa00039c53bc018430df739c, 0x344e9b828000520a9faefb0018cf720a367c0fdf0ee940cdbf31aad380ff9d8adbcc600320e42cf8000a012e6dcfb800371746ed5d3b5379ced4003646e2e8c7168a6c3a534a8be7dc109d5b546f0fa5e767c5b6f89e03b5, 0xc6844c6236a67c001ebbb434ed6c00633dc828d9f38407f98c280e478630b82bd76b681b7db6f6c469c17ba067c00319b5b7cecf53e02d14afd1a293e6b6001c263367db916d8567c4f01b133d4f82977d91368cdd5b512e, 0x71acf85235b6ded859e03fe0aefc7233e001b905366378ef001f8546c3c14002ad18500b318000a99f5b7800c66b6c2b67d67acf31a0a655af01ad800692e3719be0728cf9c8643254ef4dd92977e391adadb0ad9f59eb3c, 0x7c4db815e72000ff41502c7c2fcc71b5b0018cf7201417fa419e08d67a3a4548c47823a40063e7f0cb719b7378cf146081902aea31e81371ad24dd6e4c839099f371cfccf1bd913186f899ebc00ac11787b3e0018cda4ee4, 0x2aea05fba301edc5fc349dcae15feb54696fb9b23a76a64ef3e38872c290519c0ce4b6f82bb17b038f85000c6614c7333ce0a0037601317ed6711638c7cfe1a3b616c6cf9029a16e23a73970772fb959eb5b7dce58209c0, 0x3da7b30ff0c001914aa95500170750ea2001a87516a1001705969a037249e5e70b0019149392700191492124000045b702b280e5820b6d72a04008000c8a04008000022701cb01100191408811000ed7766336efba19a63a, 0xe22003723636c20a82882d0a8f95f1042e24001c6814e2014071b636ce144adbb773a4ab88800823011db1bb72e57094b9de2000322e6ddc8569e270d054fec17a0c282d1b87000cdbb91b1b62052235fd20a27ed1786800, 0xe1dc47893bf72fc4f87000e260a9fe02940c4eda3f130019b5b18297f881c9e348e26001c6814e24100de363672ef41f8c0736d9c94f1200102dce1bb17eef5b392ae2400336ee46e3c4789050053bddfe3a172e4f094b9d, 0x68ee750594168c4fc0066ddc8d8db1050052235d0bfa7f84a49e34873a8249fb4527e00336ee47cad8db16f705e1142abe37ca00336ee4054101fe3e5052d873e8537ca003246e3c499c5b8ee7cdb9eb376e4cf6eb33bef6, 0x68af6505711000f949fb88cdbb9388b636c41401488d05e115d0bfa7f8f8cd12070acf65a420a27cd1788800cdbb90150517f8fedd102940c0bcd1b477c050106346e2200336ee4e26efc9f82a0a2ff1fdba20524ec1792a, 0x191787648dc789336e7acdda277267b7599df44686d086e9b8ef67ca4fdc4711054ff1fd82940c0bdb0b47cfa5002a05368cedd061a37b44fc007117ca4fdc466ddc8d8db102911a115fd3fc7fe81c2a856690e849f1a2, 0xe280016f2e0b9bc4c00614c2c44788800b31a276cedad12002cc5c3db3b716fe89000508a2145000514a25b228800322942284002e0adad10002e0939cee00322939272002e0aab7f8002e0a3a7f600336e38c442889fbe5, 0x5efc536da8743347b8c800bb77756ef18000a1159216a23c5c006d95d4ba8006452604c0005c11e987d56aab9c31fca2c14099a25967114ef28ea5ed9db5c4ee35d3223c52e1715aa5498fd716000a293f5dee2a0036e2fa, 0xd740140331b64767002800d40c6d91d9cd40002e0b23546b5119a3c5d5c5f8cdc763767b8d32065767f8da19a3dc6400633088d8f0ed9f108435430308536d05671b00186f0d32be34001755b0b65c678c8005d48f179f18, 0x50ccaed071d01761d85b10c13c6c006ba017aed79b23d7d71f6031b016002e4d9edb4b7f6e71d001c6b19d9eb616c99032b1e75ff0eb0f10843587429e3817b8e0004796cec7a87432baa8f71c0008995fa94a300180057d, 0xe3438c153fdc66b6195e1d108434f6c2911f6ab8f8c9a7b5c936a6cabf380ac9ca22b10ad78895b0003229592b2002da5ae3947c13ccf1e3e0038d2f3e29c76edddd65693c7c9cfc3b728869ed5c3206d0274e3c0038d71b, 0xac8ece6a0e34b50518a40a6f636c85f3f0b6344e1ce3baec05ebed85b13636c8e3fc80f9620b5e7c390daa5b00017e2e5bf7c840059ce35872cf2fcdb217efd9f85fb684e52e59e3142d5026e4000364dbde3e002e0d9c, 0x7098cd9e08421abf6fdafcb4032572429b6011f91000b3d47990720001914c39870017076cb23b39a838d6337083119e8446c6cf0208bf056f9c153fd148f8829bc36dad516c1f850d6d2d01ca1589d0861ec8fcb60005c1, 0x288002c5db05d5c940030b619c8b066aed53ab392000d55ab356000618c758e30bc0bc88005c100ac8ece6a0e358cd9e689c39c7445ebb0176bf5f6c2d89b1b6471fe45c870ed845548e791cb430dc740030b5f979791800, 0xd40a8d6a233146f6071bb17ce0a9febb46960140371cdb3b6b8df1e5b051002800b828cd6a2a300a01991d9cd41c691e633678105c25112892ccc3f20db217e2171d6578744210d852326da5a01e9c9392d84536b3516d19, 0xe38002e0b2d2286a6c24b388461f8d800395612dad84000728e45afb54226c2000c8a4508a0002184370f2d80007b0f6e1e288002e0b2340adc474b8417f9e7198c467acf0208a4088d8daa1c07400adf10537aef0f8cd9c, 0xb83b676d6a06476738d144e3907524884e4187579f1465772793000b39c6851db5b5c72b8f61e108434f6c5d83a80c7a71db55c80002742187b38edaabaa3d16f47ebc08f87c9cf903c78001f04f24424371d0011fa0e821, 0x148d8ce03a0056f8829bd7787c6750323b39c696c39500aa8d6a233146f6071bb17ce0a9febb46dbb642ff1be4dc8288a861596d78d800b83b676d6a0646326dadaee403d179f14b5576eee9f04f2441278f939f20b90000, 0xb937317d2debb9c98007201562b2daf200016738d2d8a2347864b20b6b6bb0e0f44e96ab8ef2000170596e336e6f19e28c1032055d43840278f71f33e3438e102b717f03a45fe79188cf59e041088d2f20e426a9c1dcbb88, 0x7b00a9febd747838dd8a33c7ab51cbaa3647c67503b4b39c68a271be40b61ca805353c994348e656c8b0e5804e8c45884a3c1a91ad558be3ac531072600170750323b39c696c5b5b5c0ca0e8840438770f71d657c7ad52f3, 0x49291ac05aae3b880459113e31be123151096270eb0b628c4706f2700170409b2dc66dcde33c51820640aba8708cf19f1a1c70815b8bf8c7c3a45fe79188cf4208446a8701d002b7ced2f20e42e0ee20523637c414de18a3, 0x72ee2052363380e8015be20a6f5de1f19d40c8ece71a5b0ed051bd81c6ec4a239500aa8d6a2337ce0a9fe940479c6f90726a23478a132a6412cf44e1c30e9d251f27b6b6bb8edaa393c7979af7b934780059ce349d16c144, 0x2227c4648ab90d4f536f1b001c6820f1c8fc9d30f61c640cae470300bf5fea530f61c9b2c7d900bd528005c165b8cdb9bc678a3040c815750e1009e3dc7ccf8d0e3840adc5fc0e917f9e46233d6781042234bc83909aa707, 0xc7ab5151b23e33a82ce71a00a5116c51e32c7d6a508fb55c6d3a71edb3c839353d1936b8f82799e2014001364d95ca68942e4c0032293626c001430acb6bc800061ec38c82bfb0f61d62f069df4cd3af8f000b83c77105ae]
private def c_0_1 : List Nat := [0x9ff47800608c12c6989000b82c4874800b8204d96e336e6f19e28c1032055d433e3438e102b717f18f874b8417f9e46233d088d50e034bc8390b83b88146291b1b3c082e8015be20a6f6071bb17ce0a9febc37aee55cbbb4, 0x23535e8f000c8a4688d0005bc8fae9d52514a3aef71900185b8888b83d908006891e987f20f134ef71b8888b83d9040054adb3c4ee9f14e2b736a923ec820036cedaa9400319b3428a4c2be8053c6b42c18e9b0ec48efac4, 0x3f88faee6420018cd9a6a91d2016c1e410018cd9a1b62aa304cf813376b5f864bd14881b82bd855ae54e059c7f92f33bf0bd1187ed40de1e8178e4f163ec91a8fd1e82813344b2cc836cb21277e3373ee6afa57377286a7d, 0x3f973ccdcf29e400146a8ebc173d6f64200190a51d4bdb352b89cabaa5494fe1f9bbd2ac0027ee2bb72f05cf1f293e55cab0007d92351fc84a038b5e0b9e3e546a3e95777b6e27da956cb21000514a3aef71600154a929f9, 0x9e400319b3400a78d35cec95600251d4bdb2a1a518006daeacf7689658ff1fdbfd1e92ad3bdc4c85495115cf5bc7552bb07d756eafbae53aa002e0b024ae001115cf5bd781d5bfdb80b94eacf24a895ef45eb5d875400222, 0x6dc305f2955dd0ff0db19f7f72f33bf0be18ff46f1d5b6a3cd2347f9469de55e14b33712f0911220b86792573a49515ddd851d6fee7ae43b782b063175db7b8e90004beb10edce53b600292a223f973ea920e4ef47ecca86, 0x8e426c1b122067553347c08e000ef9e0c1875400328213843072703cf1f4848006da7bb44e0ac197fd8b9dc0f360e2632821211e5060e4e011c003a35af671e9b711c58cd9a01337603f72b85d20db5d59eed12cb3209c0, 0x206001d1bd3692dc47163366804cdd80fdcae1748640380db815b6d7567bb44ad7b39904523fd40dc15ec0c17ca557743fc36c67dfdcbccefc2f441d2b4e3cd234e18fe11c02d8362ec4881e0a3aa99a3e047000db4f7689, 0x6e2e8e06bd31c4b5caab496978ff19b340263071d6e801fbb2ce70c7cb901fdee57dcd99a536136c67cdd8157f92f5c2b96cf8f8452206d20703390106dce31c882b4794782390332f47c2380035440c8180065a6a4d5db4, 0xb5e3ccefea94dad9b44b27b2d84595366000d99905836cc00187b12c14755331048f8d9800610c1c9c0851e78fa9b400633668dc49d0053c676e761df001705369db000720e4db53a4003443fc7f746884800756ff5b2354, 0xb9b35ebc14997a0011fcabbb53dd6f1d1b9b2f40023c5f488a934ab0008f156e7704d33751dc23dcb7aebddae2cbe9115269460025e51a2b3280005c12b2564001d2b398cd9a0c1dd06d89219fe178e80aba803417a78db5, 0xba2cae51800a252d0a2ca00017050227e0016705fb8814828dec3a36e3b95b738c55af849d4a00760f6d7e201e82f248ca39e29f8f732bc2c0ec003887c27d9cae8909b4ee9a1ed28b2d25ea7e50175d3f00072b2f6ebade, 0x4fd3c5235b555ae31cabd83ed281404e55bc3d2d768911413445cec97b70a48910922000f69ecadb17410cec00128f4488a11775eed4ab9ca000f75c6116227546a3d4ba9e51800501c5aed5e0116a3744ca33dca00005d3, 0x1914a3947000ff5daeecc66ddf74334c74055d40bf7f0e8da4b7101fb95c2e90e14e09f0b5475674860e3d36c67f1fb4acf8e2051e725b611c84924e164e9b2361697900083ee72c291c89c0e0adb815b6dd44d9a2803b, 0x696fbb8563f72c701b702b6dae20520a36c8d2b3e672e0af616daad72aeac0838c722e09f0e3d27411c84d9c3a4d9a2803b4fd3c4fb246b6b281404e55bd244f732b97ba8f52089d4d85b5408a0760026bd7829251eedcbd, 0xbc13b0003959cb2f56f4d7001a8cf69ec04c2270bc7f221244002ea3ec91a505b2508d980010339065ce4cb4b684502380076b8cd9a0c1dd06d89219fe17a89fc3a3693bb1bbe3a02aea05fb7101fb95c2e90c80d85aa3fd, 0x113864f76891156b10ca87a41244002ead448f1568bf7c2e207a1c96ccb5f8661504c227106192207ba3f9f648d482d92846cc000e4aea17eab5cabe1710d9a48cd75012810b5b29d970844e2004c4423fb66000b796ef16, 0xa3c0005faad72b35e48db39e43d02f41e1c1880888bdd47376be1599e40005f91017838351d7c1c00036cdb1b647227900042ca12504910002fd56b956cd2456bcd7b66859424a06cc0010ca8794135c002ea478ab786615, 0x892d980044922244310449000b5d752ad2755e0478f41e632c56db4a412d0261308939dcacce189200156b4983c0682f47f4fd9dd3ccbc893860260de8d45168f57db66b40edaa250f4f6bc000b82a89510005d485942520, 0x42547d43a81db74978a21ebb60ec002ea43284b6dd25e28a2aeda12000baa24d1f432859075b3b6549676449000ba942287b656cd6ecec5bd78292ddf43d124006a217ed2772bee72cab5caa3c7c2e21a53669e4b5f86615, 0x424001dae33668307741b624867f85bf8746d2776377c74055d40bf6e203f72b85d21901b0b547fad2df770ac7ee58e036e056db5c40a4146d91a567cce5c15ec3ab020e31c8b82c7a0ed750476ccff1fd9095afc3224dcf, 0x9047e91ea4fa2b2deee949946002d25a2b46cae4880036c67d09124e16baad8216564a1248d1e968d98f704c26045386615c3f8646f08922306b3b9599c3124002a65ae8de89366000ff1fd9095afc32d22eab608594251f, 0x8ba00354598b87b676e2df946002d50bf55ae55f0b88947b642fa868a16d6d70265004425ece53a03e9704823f493e8acb7bba51d40000b542fd56b957c2e21b893ab61246d103050d142dadae946099401109e32f4e80fa, 0x380db815b6d8936716bdaa249c2f5138c704f8650103501a90f69ecd4d176d84a397b14019030006a00003712742241308a09b6be78e16ada0c8980238712f400689d5128c00364db35282fa869471422e84d11209810d6d, 0x32c72abedaf00b1762e800b60baac959664b174003b5c66cd31d6e8c7ae8daa3ab18203dfc349e146d8cf83b424dc49d364dd8d85a5815751b95c2e3f694ddc5fbfd7dce5956e7c71028f390a4c81a4008391478e5782bd8, 0x33fc2f1d015750291b893ab612f4cb4f14fd9dcefccdd53396766ae628c97001df00162d894ec001aaf56ce50007d4fb5b097a002d56336e2cd1fc349c800adb6ba301fb95c2ed90be7e22ecf18a0098fc000b558cd9a0c1, 0x2aea05fb7101fb95c2e90c80d85aa3fd696fbb8563f72c701b702b6dae20520a36c8d2b3e672e0af616daad72aeac08391478e09f0e3d1824e8db12433fc2c1da12892a00fc1df3dc7b6d103b0016ab19b34183ba0db124, 0x424a00003fb7f9a210b2b250944d090007f6ff3445ccba6879452b8a2c7e00071ab3b6910b2b250877f443fc7f744cef800e35692cbd9db8f8656e1f1112446e65c83a03e8334213be001dae33668fe1d1b49dd8ddf7463a, 0x7ddc2b1fb96380db815b6d6958f460bab6c80eca261ae347b8ef9f8b39856e3e193e222488cf2b42b72e65c83a03e833421076000e4c499e40007a05e83d1240071ad10ff1fd9f8500b7ae45cf43ca295c5163f0002d0da8, 0x478dc49d3a3b427b975212a3c85942239a993f80d1304fd9de1c9f800074ada8f348d1f8f7000c3b86b8d1df10a7e30ae193e22262c1df000ed719b347f0e8da4eec6efba31d0157502fdb880fdcae17486406c2d51feb4b, 0x3f0001d180f6e38cd9a3f8693b95c2ee8c74055d42d8c3b879bb8bfd218f460e893f03d02f1c98fc7d9235788a1906cc31762d63b05b103f0003056086176600023c6e24e9d1aeab3c4c10951e4733f93f6778735e00061d, 0xdd18e80aba81838f7201df5b18751e13a3f00f445e89656216bc5a13dca01422ea42d3fa9127e07a0007a05e393076bc00074603db8e33668fe1a4ee570bba31d0157503071ee403beb630e9f86562162c2801e8178e4c1d, 0x5d56790951ec328e4fc00074603db8e33668fe1a4ee570bba31d0157503071ee403beb630eb7717fa41b6a3c07a680dc9f2d12216bc5a13dca1175216a440f4005c13726e4005c1340680003a301edc719b347f0d2772b85, 0xc66cd1fc349dcae177463a02aea060e3dc8077d6c61dc3cddc5fe9007b66c7a05e3935e23f08548c7e1406a9d5990402e19b0765588b2163980b5703d0016614058e620c2f04a80000c498d1d50e382e0d9055000030ea3c, 0x11c64006336698e80aba85b18f460ea9d80016e1d83bcfc4f5d715b860035e6bfe2a001752e3b61c4c000e95368b540592b54c72e1e13b860038eb25c4170c002eab60ac9422163f0a00003c0a21471671f8000e8c07b71, 0xe373b0eab0bc181dc82f1e00b396ffeae6380f40059263984cf407f21708f8f000e338751e6336698eb1e8c15d56c109713e36b72e3a39657c7b8d8005d547ad871e0018cd9a5cc014016f3b1263582d76aefbb7c6c006ba, 0x3aac330660b53c998821df00b70ec9713bce8bd4071b000c7709a7021479e42dc3000c3272e00d5cc74ef800c66dc59a3f8693901d180fdcaddce036e0568f156ee8c74055d40bf70ba431e8c1c3d87554a773be0f6e1d98, 0x6698eb1e8c1e33c6f0de1ae35676cbda4425c4ee3adc014016f3b12e3d83305b136218638d80061cc5305620627c7800719c66cd38dd7e6258227631de2779c02e00c24c398e61ce360011e2adc66cd31d0157518f5bb8c1, 0x3dc0011e2adc66cd31d0157518f460f1bd53b0002f201084375ff26c8364ad531dc26c93101f11124461271b000a0389de7e4c0014da2d500a00006bad79aff5f800d81c6aceda442571d6e715e2779d4da2d501c8000633, 0xe4c0017f2fdbdbc9c002ead81aff54eacd5dac2f1603d64bf54dacd45b65b9031fbeca51132bfa2fc98006b3affc80002eac396797e2e3bf765800633669aa402eacc8360ece71a108436bc1eeb2c9d18ee1cd5cc3d8fe01, 0xb91c6b0daea746b6d71a5757f6cb0adc7e30b757d71457377ee5edb3a09dd74d083ad1627f026a10002e09d63ac0035febbd7daf8002ead81afc4210daf1c998ee13b04c713810a3cec330e30ee4f7d971db21e6918e447d, 0xe8f7400fc66cd1fc3496e3b95c2b77c74055d40bfd20b6f8d9c06dc8f156e40c7a30754ec000bafcf72eae4d86f0d71a10bafa845e71d2a6d16dc7e51c62d92b2508858fc1ee000ba91e2ade28bc36da1950f47394000, 0x2aea31e8c100e02802f2962484b9571ae59cb40061bc357230af2be3cbb305dcb621cb00060ac18c3b95800624c3392508c17872c131a63f5ff95000b0779d71f2900074ada85ea1186f0d71a10b13f93000108436bc508, 0xb87136b20e4c00369d9eb0b621876d3001c67746336698e80aba8c7afe1a480f183c997572db64b72bc212b8fc6a8472abce014efe08bf97b98eafdb0565987578000b8d2bdb5b39c684210daf15e0002eae338cd9a63a, 0xaffcb80072b61d82133726e5a000829e08f9c98006d90bfb4c0008404786f69000e338cd9a63a02aea31e8c15d5cb768ed2e4dcab69d9eb0b4218761bc16c3768800424b72e3f2a001c6719b34e344368472a8fdb4f94a74, 0xc8a4dc9b800746b6c07b71c66cd1fc349dcaddce036edd18e80aba817ee174864007bc6cf75781e6918e46d1da40f4006d2e344368471c8fdb4d3a72ec39b48004efda513c2f6d3e5d8730d274da400396e0bb1f6098d31f, 0xa1a49cf91f087b6b2e2826060b7570d3fbaf77157d78da2a281ac553dc002a15163f3b44001ac33545abc000b8249c93800918444885acb8b198182dd5c209aee53f55f434d619aa2d434002a65afc2c84c8cb5e444f7000, 0x6c3c299a3f8746dc71fb4a6efba31d0157502fdc400f693b95a5bee72ce17483827c229320010722e333e0a3ce40ec1eea2380db815b6de0af616de3d1824e84210da11a8f5271c8fda989ba024e928cf759cd10ff1fdb2c, 0x6247548247c4be002846bad87436e7addbc174adf9d00cc9dd7245507221884f0bd1237a4632cc29b48eaaed2058323e25f212001895eeda4001fdbfcd10879452b8a2d434002a646eb5c84d08000d51b23fd756ed776633, 0x5dcc5aebf2f001709b893a26fc2e78a7ecee0993cc5087b8802f02310dc6d2fdceb9ac5177608e5c00305e09629c6c00371274e8e844ef26e80884f188ab73eee2fa2120038c2ddbbeb792faed5df8222a800c1982ec7a6a, 0x5c93aef826ae620030660b4be9ab98312da57c572f2e000e8ece2d76928df9747e9c051480e0cc1697d3505ee60c4b044eb0f04821f9010007548247ce60002e172d203a26e6f2f3aac503bdaf83617880800c138218aaef, 0x694ddf7463a02aea05fb8801ed2772b4b7dce59c2e90704f8452640020e45c667c1479c81d83d380db815b6de0af6156b95c7a304f7109b38a991bad7202b762aebad87cbb98aedbc0879452b8a2a40400312c13823691e1, 0x696fb9cb385d20e09f08a4c80041c8b8ccf828f3903b07a701b702b6da406da85e3dd83305f2e4d5b0f985ecbd0b9480800212c4b040793c3130f70003aa1dc82c1b212001aa3647faeaddaeecc66d87853347f0e8db8e3f, 0x5cbb4971abf52909abc8d6af20018963366979af8ae3afa01799f343d042e0e73500181f0187fe6800301b12e66002f65e85cbcc8003546c8ff5d5bb5dd98cdb0f0a668fe1d1b71c7ed29bbee8c74055d40bf71003da4ee5, 0x565ca56aa703cf37d6a800c66ddd9a63a02aea05fbe1c7b83305a6a53dcc1896080f15e6c45825655706b08100bca799f34bd97a0858ff0db0cebc800c669b6fe0812170d440800c198cdbbb34c74055d40bfc7a17b99735, 0xe68001752dbc66cd31d0157518f460b12c13823979e15aa9aa3e0d69bcacabedb200bc62f3eba604b54005c144cafd812945f771d452b843d45181000624b6f19b345aa01799e064e0428f3c7d5aa0018957dbc29b6fe5ff, 0xa991bd20e6e00319b34c74055d463d183ae8025eabd6849592e90b6ba3103668696070a8fe6497cf9b000c14c597531a62b79ed62e9432a1f9a735b656b5092b2e52d9af5df8c2ac0ed6800e30bb977ddee6a0035d302, 0x2035e796e895aa75586077e4c4253305ec14c5ad6805afa8495928442dce1b3101001a270531670b8cd9a63a02aea082aea478ddce02adc7a306d6c89432a1f9b737e7095d8bde7b5a00310615e71ce0002633e04423ff38, 0xb82b715928442cd9ae3a3a5b4aae89a3a000d51b23fd756ed7766336c3c299a3f8746dc71fb4a6efba31d0157502fdc400f693b95a5bee72ce17483827c229320010722e333e0a3ce40ec1e9c06dc0adb6f057b0b6f1e8c1, 0x585a26d2ad5592b13105023e44040030d58538282137404b8a6bddebb82e8e8496584003512ab5b4c3b8f6085b4003512abd12b571031462d8216d000d13a8955b712747c13ccfe9c280826d208b00e56a800d4785555800, 0x6e38fda5377dd18e80aba817ee2007b49dcad2df739670ba41c13e1149900083917199f051e720760f4e036e056db782bd85b6ab5caa3cc7a3049d10111e3d079db5b68ba8658ad474849b35c71dcb6b0660b4d4a7aa455c, 0x9c15d18625d3bf83002904b87649610003e09e6788ad000e8d6db71dca701b723c55a4e9750cb15a24ed836647484ae3ada1dd83305a6a53d5229e2c2b44b570c2c44e9380498006a8d91febab76bbb319b61e14cd1fc3a3, 0x74603f72b77380db815adbdd18e80aba817ef85c2e90c7a30449cec3aab0a845a49dec312e9dfc18014825c3b2424c006336efba19a63a02aea05fbe1c7a03dd1d9cb54a996b8adb5c2ac64ac2584002766336ee2fdf0b34, 0xc169a94f730a79522bf3122a0358252c41027a03f90b8331f49b04a0018cd9a607c0001562000c8a538a86082a0001d1cec585422d50adc407c58a4f1c1898f982c20013b2d24ef6189770673058400319b71668fe1a4e40, 0x7faeaddaeecc66d87853347f0e8db8e3f694ddf7463a02aea05fb8801ed2772b4b7dce59c2e90704f8452640020e45c667c1479c81d83de0af60e036e056b6d56b954798f46093a20224d612eab608495928442cd996d60c, 0x3e04413cc7f196003576035840014dacd45a4055928442d440a80005d56cad829b45abaf9471820200185583bcebab9a2fb1036c2d90936136e2fc5fa5c8b96dcdb35c2358005f7bf2b9049800564a110b366102001aa364, 0x8fa7e0006a255771ece37174632d659f8202a1065800b38baae3a3c55ae8d65a9b45aa0175f283f1c610b5b23f0003512abd52dc49d607c1ac97101f04f33fa70a5c4d6b2d69d5b596002e0ad35a6001590cb20381d92e20, 0x5b4b68002b242d4c56d000b828c9190004568a28fad500170515a2b0017054ca99000b2e9e5103fc7f8006a9500b027050226e8092e2c7e16b2c0026b53f51d63800b82b1d40000b616c879f185f577aee2f5c269c0851e7, 0xa35865e411d2ba9095e7b616c92b893612c1efd6895fc128006a9d58dc49d3a3b3971d75150bcfcd1610cb3f0ac96d0cb000a110b1fe362a654bada405382a5ac04c53796d000b829893100042cb5754d12a3eb0168232, 0x16cad80936136e2fc5fa5c8b96dcdb35c232c003546c8ff5d5bb5dd98cdb0f0a668fe1d1b71c7ed29bbee8c74055d40bf71003da4ee5696fb9cb385d20e09f08a4c80041c8b8ccf828f3903b07bc15ec2dbc7a304256a9, 0xb61c616d2fab8f74c74d85634bbf05ada0016cad8718478ab6ef5dcdb8b7b6dd9bb5086543adab8eff1fd8e9a45622c2b165b400178101b0ab68005b2b61a8b9a71819695f0cdc75567c488afa11377aee0663a23ea109f8, 0xc80701b702b6db8f460d7d00ac1f6caea0bf60ece4efb503a53a312b483d0f760ce6099983800d456c2d90f33f179d6d307c3371d55aebe376158d3070016c074d0db0ac4ae9b1a62f82c84aef5da17aea59be36c1c005b2, 0x1dd252ae2fabb7774e7cf200177aee1d0ab80005c8dea2558901548001ba319b34c74055d463d7f0d24078c14256a32085e1e87bb0660be5c9ab61f30e654340061fc66cd1fc3a3692ddf7463a02aea05fb7101fb95c2e90, 0x5567c488d0da902e46f10cae96b40048c9283baa4000ab8beaedddd39f4340061fd458cd9a3f8746d25bbee8c74055d40bf6e203f72b85d2190015b6dc7a305d5bfd2754370cd9cb8eaad1d2b2508858449f12233caa448c, 0x8aa0002f0f43dd83305f2e4d4bef987324d400319b34c758f460ea91ac0167780074603db8e33668fe1a4ee56ee701b76e8c74055d40bf7c2e171e8c1756ff70fb079e56b677da44e8c1c0061fd442fd0923a564a130cdc7, 0x8c002e75d1a167404c00008d76570aafab942c23000a1a2621085708d42c230001a22c44c515130003513a34d566eda8f34bf15798b14e4da8f52a66d4f82a51b164be00079d08e68bef8c4551276daee3095f57eaeab04, 0x1127c488c509e3b4d3f0460af716330219c0abc4c26abb957127ce308c000589ac4ff42ea632b4d40028ad413f22c40028d4a75044c0002189d2464e019215c005aac407c6d7491b440c195d7408cab84c0575c3192eca22, 0x8c001d1bb5c66cd060ee801efe1a4e3ac7ad51b23fd757bb1b0f0a6e38fda537702aea05fb88dcad2df739670ba41c13e1149900083917199f051e720760f56df057b012983d085ae8dd531c06dc0ad5693ab542b7105ae, 0xdd003f19b347f0d25b8ee570bbb1bbe3a02aea05fe90e158fda567c71028f392db6a8d91febab6c2d2df7396704f8452640020e45c603b07bc15ec04a60f3bc60e3da10701b702b6da97ed504615b6c2d8e200be224f8c50, 0x7bc15ec2db380db956b954798f46084a60ea991bad79de11975081b65616bedb01e6016bc857c1361884f260608666b85e3ff4d6900982f566ca2cbe62d2c91929aa441180064530826000735635ae9815e70ae001d1bb5, 0xa6b3f9010ad001a8955dc76e24eb0ce203e04413cd489fc2e89ba02968128003546c8ff5d5bb5dd98cdb0f0a668fe1d1b71c7ed29bbee8c74055d40bf71003da4ee5696fb9cb385d20e09f08a4c80041c8b8ccf828f3903b, 0x1efe1a4e3ac7abaad9081424aaee3ab2474dc772b85e0ab6c0aba8e36224f89118b11260f0ee15a4270658264ac9f0757f00ac698ae0392e5e97d18400176eeeaec2f40018a316c10424006a2556dc49d689b5621826279, 0x756d85a534b7dce5852640020e45c667c1479c81d83dd45c15ec2db3818f52301ab6420498212474ac9425c7557434250893e2444c2449a91aa75615000ab0992e136498622f8de46540a99ad3308003513a3c66cd060ee8, 0xcf828f3903b07ba8b82bd8c7a3049d2ea97a612d80812608491d284b5b71d55d0d094224f8c5810821ad104a000ed719b34182dc49d6ec6efba31d0157502fdfc3a3e158fdc434901fb95c2e90704f84232ea97ad51b23fd, 0xc16c40c20001127c48898448d126da98400044444da49d8c530630bc3e21086c24308000233546c8ff5d5bb5dd98cdb0f0a668fe1d1b71c7ed29bbee8c74055d40bf71003da4ee5696fb9cb385d20e09f08a4c80041c8b8c, 0xb6000e488022600ca5a7376cc4dd85b2bb8abb178a4055f77285d413587c8000bf7c3a8ed56a548c06b53db5b5d28c7a0e03e422e0f0e0001ba319b34c74055d459cc8261351ea5b49a9d2301a9476d6d3b2c1e9850f760c, 0x92200a5ef376cda91958c9d4d66644ca362a610006a2c66cd1fc3a3692ddf7463a02aea05fb7101fb95c2e90c80db815b6d7c38f46093a308a996bd089de380449f1e371400d01b9d8c53063133e5b4c700005ae8dd534bd, 0x631852ebb2b95632400279192324000c90343d0f760c626c4b996c3da57c5728c90007c1d1d085ae8dd53371dca4ea761d562782b0607920a6122844c3dcc3c5668909b40a741451924dec3cb43ea324006a26dc06f69832, 0x48c06a51db5b4ecb07a6143dd83305b103080001eea2c66cd1fc3a3692ddf7463a02aea05fb7101fb95c2e90c80701b702b6da29051f057b0b6d1e2adc7a30553237a113bed7e20193a8ed55c20343d16f1eebb583305f16, 0xb39907746336698e80aba8b493b3521d5d4d28cf960ac18c5d0c879db217e2625f0013b319b3462f60c02b28b207fd0c800bfb39759eafd627fc0059cc833b2d263366899985904c3e77c02d92b867c80059cd47a96d26a7, 0xc826112fa461bd6d4230006a8d9351184b3829051bd83ec9180d0f4b4f13cf760cc16c41356161bc2106f00062185ae20865e237aec2deb9f7357d0de0007c08848ca1e3786f000658c6344c5f0982181356da7680935000, 0xd51b23fd756ed7766336c3c299a3f8746dc71fb4a6efba31d0157502fdc400f693b95a5bee72ce17483827c229320010722e333e0a3ce40ec1eea2380db815b6de0af616daad72a8f31e8c1274118250e0193673443fb, 0x210435a2192001d5dc7a1ba8955ba35d56c1593fd6e24eacde203e04413ccfe26e80a5a0ba0732521c0ee1a31a8acd649c806f6d801e28902ee80100074ace5a4c83a8f524ecd4c756519f2c158310cb1461872acd84a, 0x5d440f82e3d1836c10923a5648588a2ab002224f8c5819237b52184d4d5fa51b25213608008001c183185b13c306100030c62986470000c3fa89558bf7c2ff5b893ab4413042d35ae9699010b9ac53fb8e81b4929fa2f8de, 0x8b02b484e0cb04c4193da6afeb898adc415a001aa3fd756ed7766e8c66cd31d015750e8c07b717f0d2772b856ee2ff4870ac7ed29c13e1cf8e2051e725b7901b0b4b7dce58e036e056db5b20a4020e45c603b07ba882304a, 0x4040040027e04c9e4f91f2000ba90b284a989180d45f3e4003512abb8e722da114746ac8cbbab6e24ea7f13740411c5d0398b10e04481ac41590881599291a8771ee000680dc92796a378006a255771d7561fc32224f8f1b, 0x6e2fe1a4ee570addc5fe90e158fda53827c39f1c40a3ce4b6f20361696fb9cb1c06dc0adb6b64148041c8b8c0760f75104609440f82a3c55b8f46093a002720cbdb44248e959114b8eaae868ad1bc7b81345807221a8f1f2, 0x70ba432013a4fd9dc1327996b1630c62017a2b4f75a20987caba0260002e41c4941a338e85a535f5774f9000557a90c26a66255fa51b25212b10f7000cee9f89ba029822b4003547faeaddaeecdd18cd9a63a02aea1d180f, 0x17ee17486401127ba2c5a219208c2661fb462e571494a1634426000b8eba9d1adb6e3863102774e82e444911b4768a4a4585c413068d0b15a00319b34183ba06f6a255771dd1adb01edc5fc349dcadb9bbe3a02aea05fbe1, 0xb608491d2b242c452e3aaba1a378134fe26e80a5a0ad2201330c8ba9283ba350bdc1583395a97d13688bf9849a0004003133018266829e17a001d1e336683077400f7f0d271d63d5d56c1092abb8eb6db8ee56dcddc0aba8, 0xc03acb59826000d51febab76bbb3746336698e80aba874603db8bf8693b95c2b7717fa438563f694e09f0e7c71028f392dbc80d85a5bee72c701b702b6dad9052010722e301d83dd44118252ea206ab5cae3d1824e8009c9, 0x929160770393f08588a04c9fc7cb3b9558d40980038cd44aaf101f11131601cb712744dd010ad9847242600052daa7562c2d44aadb893a3e09e5924fec0d84d2e26b04cb1e7ecbd33a482591302636c8130003d07ab576b0, 0x404c7423db09a645013000d53ab1616a2556dc49d1f164b84f03a703cec50264fd4b898a7f04c0006ccce9e1b13470cb84c00171dd1b71dcafb8523912a179f9a50dd44aad7538c206b6ce036e27409b0c620172224f8911, 0x704f8452640020e45c667c1479c81d83dd44701b702b6dab6f1e8c1094ba800ea900a099095b0b6472000800d53ab1750bf710291c6103d44e8db8ee57dce451e39655a4eae3aab2a0b081304cc33880f82796493fb09937, 0xb553b11ba3cb6065a90026b07a81905903fe11c0023c61f82989e20e36a7917d1c04c00175081b616c8e4005000119aa3647faeaddaeecc66d87853347f0e8db8e3f694ddf7463a02aea05fb8801ed2772b4b7dce59c2e90, 0xdd8dddb0b496960571ee40dcafb9d438517fa438563f704d29c401072cf873e0a4146e45569c07199c9cab6e5b7c1415bd86da0ec1e846206005532375af422778053a411f6cd848ba4542fca01bd1089be772b33a000800, 0xd2a2f9aa3e9792f38d135307a000516ed6b26881d800002dc5d1ba76a6f3808000002dc5d1e33668fe31d6e801fbb1bbb4902b90372ba8ceae145fbe174fa41c1001000d91aa371274e8dfebab76b8cd9a0c17f18eb7400f, 0xe1e040003717460040863301ed873f001000005b8ba31c5a2b4a363dc9a55e70be7d2e9c2040b376040080002c2ce0080006e2e8daa36400238b45694d2a2f80803b6ba0f4d11bb6b902c20001000d7400b7174638b45694, 0xd18141b06e46be15415f0f74011205847c499c4516e76a6f35ae3ed344061debe902e05c003adce869325bd008e0033fe8308c00000b717478cd9a63add003f1ee7e020dec1e8006698f809e7e67844c61b3d7c4f0022056, 0x37aeec20800c8fb8a073cf0aaeb8238470018a72581800005c2368417db8f126711458a745c0c81da30286e76c1b91afb536b815420be30560b9cfbfd754fb40b1a27d2f810381600011b420bedc6f89e06f01c5a2e0640e, 0x6dc128003c4ddaee9dc39f345bc1ee8b9001011bfe47dc4f9b1b3b615bc40ddc0015a001a6b7207fbf5cb8ad00101323ee27cd8d9e235f69cd5c1f9a647829e00710714cbddc92b098001e0be34181280004408302da71be, 0xa8cbcafb8d145c0de823c02e0002368417c05c0b647dc59d00c66b094d89b034f6b1c037e02a053031fe8e27882e60020c37a101f581600011c713e6789bb42084a0aa130468ad172698fa3dd772eecd11a3742f78170a9, 0xd0ba2f3d684d1a2f9bce8f6f5a4749050df8f92076f76c4b6c223c107b891e8bae34e0f4000a2dced79e4bfd40e0f4000e2d0a0596dc0f81a39f4535f65fbf0af95e698060000016e2e8c1e8e2d15a5342e9502c2f96d8e7, 0x1891ab6f40940000b83d6a6dc5d18e2003a140b2db81e06029b55d14d8b4a69517c6f1bc40b754110173e308c0000bb7174638800e8502cb6e078180a6d5745694d2a2f81ebe974e0fcde40b07a00014e60dc638b4567b, 0xd16324003b87727d05e800173b8d969bac499c45d00007a131969bace22e40003d1821300001802e0f5a4bf808c0032bb3407a0000b8016e2e8f718e2d15a5342e9502c2f96dc0f03014daa83d6a6118250a2792d78d1818, 0x19234725e951dc44c9437a22ba4732665ccd99f34120de84c4a835f6c014c238122bc003490512a00005d0bd7a4ebcd1931000d5b349200004573811500191730915001a3347e8d6f244c0066acbe3b800693d2834400693, 0x37678400647cb0cd37165a32e65c00645cb665c00161dc40fb3a03d2bfa07266512feab603408de26eda81800005877167407a57f40e4cca302603ee6378d44bf800caf91cb0800d05a00af8001742f49d657ce82e5e20e2, 0xc487e0003d35b7038fb00005cfd93e6367f47c80003edc591d96e3e27e2f8f70007ccf131b66ddc591f1f3e5dc7890f500007cd7f723607462f5ae3e07b2d74d1855778d45dd9c13e8f8c1582e73eff429a0780410b753e7, 0xfc41f34e25a6fcfa32f802db8728e5001044f91f8c6cfd9d1be6052fc41f3f20a2d4517a40dddbc6051bf55aee1f41bc3f00031cbe66682f920000432d09178007e4df4722190019b7713f9c8e0a596e48c7cfbf14ee3, 0x14a000dd3b87727d0fb0003dd8d9d1bf107cd89b19f21ca234170450a0ffda703f25a6fdf5345e1e4b4000553ec7c8fc0e5c6db89fcf09e1b9b723bc465b8f85f13f1ca0002a9f63f0234f93f6746f98148451cafa01f8e5]
private def c_0_2 : List Nat := [0x25af99e202f282831a312d0000f8f7636746fc4968a5dcc114e0b4f25a000f763614a7e1f90500a3044528000520a9fe9f80007bb1b3a33ec0f9203f16c2d400708d08614da7bf725e7d01502c660d19b6be734e294ddbca, 0x7e20f8969c1740db8728c56c2038290c50007bb1b3a37e20f9f18e56c6d87730524800389680025a294528002820f85288d08ad85f18e514a000969413dd8d9d1bf107cd89a78a5383b98528007ccf131b3f9e13c34a0800, 0x14cdb415a097fa504723f77e8568293ad4a6001beb40052504001ea3dd8d9d1bf1d1cee1dd0c507dbb4d16f46b2f74fc23c7e4d60281f225a0005283e3dd8d9d1bf118b93db134f3f0705f93e80a01471a8c50007bb1b3a3, 0x7d45041f95a001919a736211accda8b6377191d9a621cb196724e4a6e294cd1ef469192c9515a4befddfeb31282390a080072a6549f39673e110e08527d4e801725f001919a736211accda8b63770cd310b8877ef1c95348, 0x746fc41f12d69e704979a87144b4000a53d47bb1b3a3cc44b4513f107da39a701418a0adcf95a6c614e08bf7054fc9be8e325a000f51eec6ce8df883ed1cd386282b73e149b68a5cc44b4511f205c141febf2054d0873663, 0x5697c28c117ee0a935240dccab5f3c08376294003416fa38d350007e4f54152067fa97c0015a25a7a8628a53dd8d8f902e0a0ff5f93d505481daf253000294f51eec6ce8df883ec9ed88fc3f20a01460895a0007a8f7636, 0xc6ce8df88bdd1cee8d10c5776704979a87145680035fdc8d819a0bd6c6d40d13566b828b1180e68014829c111c6315ea3bb3504b4003bf6886f0dd929254e68628003d47bb1b3a37e22f41f0a518a4b4ad2536c6d85a835d, 0x1c8e7dc082c4a60001f3a325ad7f7236017ad70d13bc77468cdf9f47b414df102b058e81fe85540d004223e87d66f1030003d40f852b5fdc87bb1b3a37e22f5f915a6b8818d13fd7740b1039bf7b4f8829a40000294f51ee, 0x3d40f8f7636746fc45292ddc8d819a0bdd1c569dd1a26ac289a13401c90442a8e36a40b9d03e33824b4001ea07c7bb1b3a37e229496b5fdc8d819a0bd48081b473ba344d58513404a70442a8e36a40b9d03e338281800053, 0xf41f15fd02600ad2064809dc000e217da1520240001a0b422400005877103edc8d271b12d3c28180065ddc8ccf2464732fb8b2e6367a6f98f092d2b4000f503e14bb90f7636746fc45ea066a24b5ae35e3464b400206, 0x698e749dbe81802fdf5b8405830df10c300039d6db84cf22fd4b80008ce90af04c52dbb7366e3030f9b120e217bbd064931226deb489506bed80298470240480015e0982fb362960019ab3595e0001185c8ba2bc2f93b846, 0x26a681f8c1c458e31f3f8692d5502e40dca051d584470a0ab483e86780b9ada9e000cd060e22c718f9fc0136c1b91afb4a6a6111a4a05dcae14619bb253a41cee79254155d5b552780b1f43f305ca6800044ce6ef41712a, 0xc15832c0a6820ac9183eaed41395838005d560d83b17d12c3d8761fb5092163d92b48c71838005d560ece30fd12c5b105af490b1ec95aa648c1c000f43931f1638002284588c5b35880001f29ec8630c9570773a30c00334, 0xe345116c3387f8fedab4ec6b7c92cc30bc3b63995b17d12d780061ec3968153a3832d47dad800d523a59ed836ac002e0b2367a001a4814b556b8441f022110a126770432199c000a116aad7307d5235b503070013b0eab13, 0x6f200276109617831bf8001104421237b000ab01d620848441bc8004788e15432ba42de00023c7f8fee843569d8d6ce5d23659a251c2a8a3ed6c0071a6acfedadf24b30c2f0ed8e656c5f44b5b000749a4814db217ce5b07, 0x1ee8dbb8177f0d2720044dcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f873029e7ac8f1e5bfe37cec0e95aa2060a5f982b7fa5116c61c106de5bde204f4445bfc86849b013a88ad7d53ee65c94827138a4f7, 0x3f0d31cb2c46bd6c0cb35bb5437b6d803922de344b7954c8dd6bb66969484923829d8e138d90962360f50322c0164592b7900188189e0ac18c32e31c4560bbe85384001aa46b6a0704003448010318cdb8ee86698e80aba8, 0x968328241372490573b9599d0e10000010318cdb8ee86698e80aba801ee8dbb8177f0d2720044dcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f873029e7ac8f1e5bfe37cec0e90c1c7a0a5f982b6dc40c9d3fd, 0xcf830dc40a3148f60723e1052fcc15b6e7ac8f1e5a9e7fc6f9d83fd3f0d3330396c7a3049d2c4206749af5b032c379addaa6f272edadae110441c271a288b619c37b09020f0f61c54e8e2894b42b0ce0000de54c8dd6bb66, 0x7f0d2720044dd18e80aba801fb95c2a975340ff7d6790aa0533e33c186e20518a47b0391f08297e78f68144dd1009e78b5b000e8c0c00f6e205f19b347f0d2772e40002ddf7463a02aea02238552ea681fefa6799e42a814, 0x2ecd1fc349c801137463a02aea007ee570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1052fcdfee60c7a3068185f49138101b5b3407c4f8534c41a21af0006e2e8c0c001c66ddc0bb34, 0x30e8c07b7102f8cd9a3f8693b95c2f1a003ba31d015750ddf2004452ea680a2d807fbeb3c855cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1cc05119c61ec3a20d95b5e1941220eb5e001a25b8ba303000719b77, 0x5340516c03fdf59e42ae7c67830dc40a3148f60723d6478f2d4f3fe37cec1f0e60288ce014bf37fa7e1a663d182d793a8a19c092281a3855144850800028518650481bd2338e0a12224412462091ba21fe23855146850800, 0xb16a6d66d707220007a2478fce1000238551c2e5a1328fd3b47a27e4f547dfe6206bdaa54ca6254476ea3b790013b395b136bc0016c958c3a5600001874603db8817c66cd1fc349dcae178d001dd18e80aba86ef90022297, 0x693b95c2f1a003ba31d015750ddf2004452ea680a2d807fbeb3c855cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1cc05119c0297fa7e1a663d1824e850ad92b18753ab79c3820f9238472251865048828284004ec, 0x52fccfc660c7a3067050340617dad9a03727c4f8467c4009f4453f3ee0038d0e47c29d5c247e195381c8958619c930e238551c2e76a7ecee98e5e4cc6bcc4d4ce0da78b34ac0003ef2f4a3000030e8c07b7102f8cd9a3f8, 0x56db808bfdc7a3049d0a128c5630f61d106cad6c9f71941238e0a1001a25b8ba303000719b7702ecd1fc349c801137463a02aea007ee570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1, 0x220881f083ca640027a3e2446431f7000061d180f6e205f19b347f0d2772b85e340077463a02aea1bbe40088a5d4d0145b00ff7d6790ab9f19e0c371028c523d81c8f591e3cb53cff8df3b07c3980a23383f0d3014bf3, 0xdf59e42ae7c67830dc40a3148f60723d6478f2d4f3fe37cec1f0e60288ce014bfdc7a3049d0a150a2b246b2bc3a9d5c247e97a7dc388480c2d6c881f091828400620d10fee9b35b0010754ce206ad3b3959d50e24120d871, 0x7c2d6d4285f491c707a5aad10ff2bab5b000f85ad8f47092353b32bc3ad6c0023cb556a7443fc7f6cb2ba8ac91a8e15432ba60d6c0001874603db8817c66cd1fc349dcae178d001dd18e80aba86ef900222975340516c03f, 0x3ba31d015750ddf2004452ea680a2d807fbeb3c855cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1cc05119c0297e6ff71e8c1142d6c6504883bc7041a47491872d55a9470aa195bfc7f6cb2980a1001c680a2d8, 0xcf830dc40a3148f60723e1052fcc15b6ecc1cadaf1e20f51320db12208de40060bc12c31af000b9772970b5b0016d78d08383a3ced53569d96639230bc3b66f0632b62da2524000030e8c07b7102f8cd9a3f8693b95c2f1a, 0x796a79ff1be760f87301446700a5f982b6dc3052461ec388e15432b6b7afb6072b6bcde4f107a1e7132d53fc7f6c6698248000e8c0c00f6e205f19b347f0d2772e40002ddf7463a02aea02238552ea681fefa6799e42a814, 0x6dcff460e1ec389d51c2a86567ded7bfc7f6d5a9872b6bcc64f107a898e68000010318cdb8817668fe1a4e401436d430ba301fb95c2f1add18e80aba86ee1114ba9a028b601fefacf21573e33c186e20518a47b0391eb23c, 0x1420013af243ef3b2d7b5674e001240010318cdb8817668fe1a4e401436d430ba301fb95c2f1add18e80aba86ee1114ba9a028b601fefacf21573e33c186e20518a47b0391eb23c796a79ff1be760f87301446700a5f982b, 0xe340077463a02aea1bbe40088a5d4d0145b00ff7d6790ab9f19e0c371028c523d81c8f591e3cb53cff8df3b07c3980a2338052fcdfe9f81824e850db50c2921cd08383a3cdd3e1db36cad3d1f13efa2501b7f8bcd58a34f1, 0x28c0c5bc0710016aad4bfc7f6cb29837f001b678d2d81c8f8441a0349123595e1d4ebc91c258bb12c3d24000e343907a0ac194e479261d656b6681a48001b66da8030ba3ce0ea03000061d180f6e205f19b347f0d2772b85, 0x7fb8f46093ae345116c0a1db3b6d2461ec389d438db500617479b79d80d5b5f5afb97c60fbadde2975438800656aa11c71a07e391f0a75db20516c1441488f1e58a3708dfcfb871158de0ac1460e20036c80265605252071, 0x6dd98352dc2d4eb7651dc51147ce280a1000ce00c633668fe00b8016e3ba31d01575003dd1b77693900226e570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47c27e1a629ecc00a5f982b6dc045eb23c796ff8df3b0, 0x760f8414bf37fb98195d99b4c9d850a994f47c6b645009c560000010318cdb8ee86698e80aba801ee8dbb8177f0d2720044dcae154ba9a0ba3071e871a11a899c03fdf4cf33c8550299f061b88146291ec0e47c20a5f982b, 0x533c6c84dc5b1f8316eb115e373924000b6a05c0c633668fe1a48016e3ba31d01575003dd1b77c8011372b8552ea680a6d90063cc2e8c1c7a1c6845af5aece01fefacf21573e33c186e20518a47b0391eb23c796a79ff1be, 0xdb200c798c1c7a1c6845afdb6e096baa66700ff7d33ccf21573e0c371028c523d81c8f8414bf3056f591e3cb53cff8df3b07fb9809d158d12ab13da48b84286be2dd2b2386e84dd94dc509ba3ebc1549459580016d47985d, 0xcc080e468226567deccea3d4b70b53add947714451f38a080c005b5db200c79a4821a7c488f1bb4d24188909b1eaa0005c1d46b6350a480016d40b818c66cd1fc349002dc77463a02aea007ba36ef900226e570aa5d4d014, 0x260cae359580016d40b818c66cd1fc349002dc77463a02aea007ba36ef900226e570aa5d4d014db200c7985d1838f438d08b5fa899c03fdf4cf33c855cf830dc40a3148f60723e1052fcc15b6e7ac8f1e5a9e7fc6f9d83fd, 0x2efe1a4e3ac7a1c5c1508d44ce000b7102aea1bbe40089b95c2a975340ff7d6790aa0533e33c186e20518a47b0391f08297fa7e1a63f327cf591e3cb53cff8df3b02756d401db3b5e3ccac2a8d4680d3d1f12487b678da6, 0x6ee055d404470aa5d4d03fdf4cf33c8550299f061b88146291ec0e47c20a5f982b6dcf591e3cb53cff8df3b07fb9813d1f1e3642678e0c48e78a76104910c558d599b07a8191600b22c9501800db2e8c0c6336683077400f, 0x1423106a2d46e096ba3754c0fc723e106217676313c1982933b0ce4d71899146482bb577cb46cd76c9b92456138ea09ac26400038ea2d47a93534a3db2e8c0c6336683077400f02efe1a4e3ac7ae0a843386e3b9720001, 0x2efe1a4e3ac7ae0a843386e2005bbe40088055d46e570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1052fcdfe9f86999809d203c40a64995a565766520b1862782499000b1963987a41, 0x67830dc40a3148f60723e1052fcdfebd6478f2c9d6a32642b06536628d4f89ba75e1608678a7a042002e0e33669c2dfc0139e3881021394f32f266bfd2799d5a503c0430f4108000e3a8b51958db2e8c0c6336683077400f, 0x186e20518a47b0391eb23c796a79ff1be760f8414bfd4f47c67893200182f04a67e4c2b00015874606319b34183ba0078177f0d271d63d0e34216ba3754da899c371002ddf2004402aea372b8552ea681fefacf21540a67c, 0x1838f438d085aea9b513387e60adb76607fcf591e3cb265a9753ca35589eebe4f11c3298509f3b344e4003a30318cd9a0c1dd003c0bbf86938eb1e871a10ce1b88016ef90022015751b95c2a975340ff7d6790aa0533e33c, 0x432447a2471594209ce207e60adb76603e62318c4500bb6952088c00056000818c66dddb8ee86698e80aba801ee8c0bbf8693900226e570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47c20a5feed9043245238f4, 0xb32c46c1ea0645847079e82169c63e821000063746336698e80aba874603db88177f0d2772b85002ddf2004452ea794d03fdf59e42a814cf8cf061b88146291ec0e47c20a5febd6478f2dff1be760ce060e3d0e2e08ac6d9, 0x2720007a0f3b6a230003a30318cd9a0c1dd003c0bbf86938eb1e871704ce1b88016ef90022015751b95c2a975340ff7d6790aa0533e33c186e20518a47b0391eb23c796a79ff1be760f8414bfddb256010c911e891c5608c, 0x6938eb1e871a10b5d9c371002ddf2004402aea372b8552ea681fefacf21540a67c67830dc40a3148f60723d6478f2d4f3fe37cec1f08297e6ff730132c418594c8480c3586d2a762b000188d83d40c8b08e0f3d042d38c7d, 0x1c7513386e2e8c0c001c66ddc0bb347f0d2720044dd18e80aba801fb95c2a975340ff7d6790aa0533e33c186e20518a47b0391eb23c796a79ff1be760f8414bfd27256351e142b000010ba30318cd9a0c1dd003c0bbf8, 0x42e8c0c6336683077400f02efe1a4e3ac7a1c6846a2670dc400b77c801100aba8dcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f591e3cb53cff8df3b07c20a5fee602b04e42fa04264a6710158001a8f0a204, 0x6ef90022297534050460211838f438b82a11a899c03fdf59e42ae7c67830dc40a3148f60723d6478f2d4f3fe37cec1f08297fb980ac2470356d6d7aa8656c4744d83b1fa8191316c237f593958001711022e153371554000, 0xc7a1c5c1508d44ce01fefacf21573e33c186e20518a47b0391eb23c796a79ff1be760f8414bfdcc056305e0915875482a4703506edadaf0ecaa30532b62da24ac000031ba319b34c74055d43a301edc40bbf8693b95c2801, 0x7c20a5f9bfd3f19809d24703451adadaf142a653d1f1222de04504ed135b0112768bc9d80041e8fe069bc0002b01c7516a314228400018dd18cd9a63a02aea1d180f6e205dfc349dcae1400b77c801114ba9a028230108c1, 0x796a79ff1be760f87300611424c94ce20142000ac018dd18cd9a63a02aea1d180f6e205dfc349dcae1400b77c801114ba9a02823060e3d0e34216ba376700ff7d6790ab9f19e0c371028c523d81c8f591e3cb53cff8df3b0, 0x796a79ff1be760f8414bfd1185613b0ac1436698c60ab1cc68508004ec063746336698e80aba874603db88177f0d2772b85002ddf2004452ea680a08c0423071e871a10ce01fefacf21573e33c186e20518a47b0391eb23c, 0xe2284ac061a116a99c0883e11413b0007053b2845aa60f66ad2b13482560003a30318cd9a0c1dd003c0bbf86938eb1e871704ce1b88016ef90022015751b95c2a975340ff7d6790aa0533e33c186e20518a47b0391eb23c, 0x8a18303a2ec898c46e25ce115a9344ea8d4c0840002100206319b7102ecd1fc349c80e8c60ee801f8eb1e815751b95c2b77088a5d4f29a07fbeb3c8550299f19e0c371028c523d81c8f87300297fafcdeb23c796ff8df3b0, 0x6683077400f02efe1a4e3ac7a1c5c1508d44ce1b88016ef90022015751b95c2a975340ff7d6790aa0533e33c186e20518a47b0391eb23c796a79ff1be760f8414bf37fb980108a1b553b0ea9580c29db105c5e367c58a2e1, 0x6e3b97200016ee055d404470aa5d4d03fdf4cf33c8550299f061b88146291ec0e47c20a5f982b6dd980f107a89906d89104142002845aec40e080a4ec3aac503a60c20906c55b6619560992d92d5da8272874000e8c0c633, 0x7119e42a814146f58523d81c8f8414bf3c7a1c6846202645194f23c796ff8df3b03e2e0b8ddae6707e1a66608a01d0460a1c198298d0780af13350121afb0fc98074000e8c0c6336683077400f02efe1a4e3ac7a1c5c1338, 0xdcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f8414bf37ac4e8991460e81876985d06200e48b664063283a0006e24e80c63366830400b77dd18e80aba801ee8c0bbf8693900226e570aa5d4d03fcf9be99e0c3, 0x1c8f8414bf37faff9eb23c7964eb105ae0e9a8f52daab85a9d6eca3bb2ab13dd7c2b33749b8a1aa48f8fd4f1a4a6803a000518a2b8c0a1000e8c0c6336683077400f02efe1a4e3ac7a1c6845aec40dc400b77c801100aba8, 0x478f2d4f3fe37cec1fee602749f813a7b8a16bcdc9f348f4c056139194001d1818c66cd060ee801e05dfc349c758f438d085ae8dd536a2670dc400b77c801100aba8dcae154ba9a07fbeb3c8550299f19e0c371028c523d8, 0x264000dc83a178de05e0000e3a8b51ea5d4f28c0c6e8c66cd31d015750e8c07b7102efe1a4ee570a005bbe40088a5d4d0141838f6845aa1181d1c123754cce01fefa6799e42ae7c186e20518a47b0391f08297e60adb73d6, 0x299ae9814ad3ad6fc24c5288c1ac358000e3a8b51dc274606319b34183ba0078177f0d271d63da116a91baa6670005bbb7102aea320044dcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f86a923e3f53c6929a0, 0x2aea1b8ee570a005bbe40088a5d4d0141181d16baa66700ff7d33ccf21573e0c371028c523d81c8f8414bf3056db9eb23c796a79ff1be760ff4fc34ccc02f2be1322b22866ede0248b79280fa3a0a2ed7cf79c7c60709f3, 0x70a005bbe40088a5d4d0141838f6845aa1181d16baa66700ff7d6790ab9f19e0c371028c523d81c8ff9f093a0ba3285e06baf84dcaccdd0d6001d1818c66cd060ee801e05dfc349c758f438d08b55a8b51dc25bba9753ca3, 0xdcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f591e3cb53cff8df3b07c20a5feea3d4b6ab5388c9461aedaa471584e502315631828358000e3a8b51ea5d4f28c0c6e8c66cd31d015750e8c07b7102efe1a4ee5, 0x796a79ff1be760f873006b3e0222286d3220e0814bf3056db9fe88c6f01740d4901582f1899e262582275a641940030558e6342f00007474606319b34183ba0078177f0d271d63d0e2e0a846a2670dc400b77c801100aba8, 0x8a1b4c654ec62600830c911067b08637b0040000124109168a819ec0040000c633746dc40b8016efba19a63a02aea007bf8693900226e570aa5d4d03fdf4cf19c0c1c7a1c684074cf21540a67c186e20518a47b0391eb23c, 0x216084358004ce41642821000dc5d18180038cdbb817668fe1a4e40089ba31d01575003f72b8552ea681fefacf21540a67c67830dc40a3148f60723d6478f2d4f3fe37cec1f0e60c7a3059c0715af421c10210e81ac441f0, 0xb38d5b0660a4d01c446074b076399e85dbfe328851e70fd0703a0009cbabafe0ca0001c6ce356c1583189317e4da2523f2bb501d00059c6ad832d24ec61987c38d92d5ccf6728710018318e06bbff84d9e871000781389e8, 0x6e205dfc349dcae15bbe40088a5d4d29e0280ff7d6790ab9f19e0c371028c523d81c8f87300297fafcdeb23c796ff8df3b00041d2ce356056db8564eb3c44c80059c6accf4652470356a187689651840851e70fd07070800, 0x6698e80aba874603db88177f0d2772b85002ddf2004452ea680a08c005671ab03fdf59e42ae7c67830dc40a3148f60723d6478f2d4f3fe37cec1f08297e6ff7302681c22b09931a1c200000818dd18cd9a63a02aea1d180f, 0xb1ec4870800005671ab33d194dc5d18180038cdbb817668fe1a4e40089ba31d01575003f72b8552ea681fefacf21540a67c67830dc40a3148f60723d6478f2d4f3fe37cec1f08297fa387045fd0d6cab088e100006374633, 0x6accf465001031ba319b34c74055d43a301edc40bbf8693b95c2b77c801114ba9a53c0501fefacf21573e33c186e20518a47b0391f0e60052ff5f9bd6478f2dff1be7601d015b6e11838705e003c49c4f410b8fb21d23904, 0x8464c800001031ba319b34c74055d43a301edc40bbf8693b95c2b77c801114ba9a53c0501fefacf21573e33c186e20518a47b0391f0e60052ff5f9bd6478f2dff1be7600083a59c6accf470da49d8c2cefe1f1c20000159c, 0x2aea007ee570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1052fcdfee600e8386c1b123aa1d88213211906f6981a9102b18d074001671ab5836244103b5a4b24c2f0fb1dc26428f387e, 0x2aea007ee570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1052ff730002b38d583a1d2b493b038b0b3ab87c991df67a00800002b38d59b8ba303000719b7702ecd1fc349c801137463a, 0x16a00308055c66ddc1fb88146291ec0e4088e58651ffc124283f07886a2b05a8b4c182d4004d0ae0544560000e28594232a54a8db08cb3e2e5503a0005468cd6a7170e2001b8ba303000719b7702ecd1fc349c801137463a, 0x634a751760b1c24c8a91320018cd9a32d182658d4cb226400319b3465a305b9bc678a0671eaeab60659595101c2001755b05098cd9a63ac7aac9bb84402aea01fb881488f1e585502828dec0c10e21d2bf8b516a0005aeb7, 0xc66ddc1fb34c74055d40e47c20531e8c1d53784657296247fc9960a0ec4109c958c267cd1d72ae34c44efe1d272000bd2f6bbd77d789f3001aa4656332141fa1a958001aa4651ffc6782eff06b10184a1a90a272001755b0, 0x406428f387e84680c001d5c66cd060e3ac7abaad821202aea30986b3d042f05a03e53ae80417a3e62051b5c7397c536da0300164ecaaea46c001755b05098cd9a63ac7a3049949c3e68eb9571a622c770ea03000baad8284, 0x37cec0ea9f86980a5fe80272cfcc15b6e5882d49c8c15d56c10b2841bd8f50913a4078330506b26584f9490a3cfae804021d442049b2003b69ad55cb39fc6114f9249a680c001d5c66ddc1fb34c74055d40e47c20503b104, 0x5098cd9a0c1c758f50960cc144cb94eba011a8840aab308c52d1619e56990000010318cdb8ee86698e80aba801ee8dbb8177f0d2720044dcae154ba9a07fbeb3c8550299f19e0c371028c523d81c8f873029e7ac8f1e5bfe, 0xc16ab30aaab617a8ae5aac00171d75313c316ad882acb88ab0002ea65982abfa7b626c997bf14c41b6d8a327bccc12f95f35d2ab0002eac15614bd2dc4f6001092eabcfca75d0082f4206e3f145f5b6edc2e94ec001755b0, 0xaa051c40a37ac291ec0e47fcf84fc34c004a79cb0297e60adb72c416abaad8284478f2cdf3b0cc18f460a03b209913b1325580178d719617c4f0f61cbe6c318fafdbcc4c8002125d5caae397ae28beb6dddcbbc72d762ed, 0x16abaad8284c7aac91e3cb37cec330132afcc4b04e08e522b2f41b253983303dec1687a0858ff3b12685a0003646cf061b2000e8c00818dd003c0be33668fe1a4b71c81b95c2e3a02aea1bb84452ea681fefa6799e73e0c3, 0x63b68953cd3ae8554a70009a15c099132001914a7132000e8c00818dd003c0be33668fe1a4b71c81b95c2e3a02aea1bb84452ea681fefa6799e73e0c30aa051c40a37ac291ec0e47fcf84fc34c004a79cb0297e60adb72c4, 0xd75c5435ec0c27a8840aab628c93100b4000baad828456484b94e07d75c576008129c538002eab60a1319b34c758f460a9b59a8b4708e1000baad828456484abf589264a6d4e729c0faeb8aec010253899000d44aad92e19, 0xc66cd060ee801e05dfc349c758f4012eab60849b8ee5c80005bb815750111c2a975340ff7d33ccf21540a67c186e20518a47b0391f08297e60adb73d6478f2d4f3fe37cec1fe9f8698e59620b52722d356132d5c3879494e, 0x21479c10932000dc49d13600406319b3418205dfc3495d56c10b6e801ea11004b33b6379d1e3ac7a84b72b85c80ddc0aba80021114ba9acf80ff7d33c187a8840a6b53eaac704fe9a64909c800536b3516d101c2001d1818, 0x318cd9a0c1dd003c0bbf86938eb1eea90e2ac9422161c3ca75d715d81ab1b88016ef90022015751b95c2a975340ff7d6790aa0533e33c186e20518a47b0391eb23c796a79ff1be760f8414bfdcc04cb5714e0d678309939, 0x7fc6f9d83e1052ff73013ad53ab0388e1e53aeb8aec0d44205559325844c0a76074e27a192cdfc3388169ad063a7c2ba50236c4c8006a2556f849cd895395c0ff2c036dc32ba14e0001ad8a613c40c909c800004baad83a3, 0xc326c8002eab6084b510815563818a5a2c33c78a70001680080c6336683040bbf8692baad8216dd003d4263ac7ae8d592126e2005bbe40088055d46e570aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e, 0x406001755b0e53832f66074ed5faf42713d042cec25a1ff210ff0005d56c1593123aa53b05b1a59f400d98005d56c15914e367c6986144c3acad6cd0329c000a72eab6084b951b2c2b6a58661fc336618b1b30006118a72c, 0x5567f85657e308c513b5a2c33cac56000d44aaed805571028c523d81c8ff8df3b07c20a5f9939c138214e2680f15c0560d726080f0990a3ce1f992423c4077484acca0a2b0006a25569c4f4325a8f37f0caa2542b4d68573, 0xe23295960cc17802f8a713d042e6fad6d6c777691d84b43fe421dd0001c4654e53ffabcf9eb1475ca89cb20e356630e1dd001acf5aeb4272001755b0508ac909055028e20518a47b0391ff1be760f8794ebabc202351081, 0x70aa5d4d03fdf59e42a814cf8cf061b88146291ec0e47ac8f1e5a9e7fc6f9d83e1052fcdfe9f8699981cb63d1824ead82b25082d0991b31581c45ade11944c3899dd29d8270429c4d01e2b80d72b1843092a54e351c56000, 0xc12bab99857425ca75d008bd1cd7510815562d30ce2061cc9181e89b4b606dcb15620bc6e20b400042592dabc26c905a000b6415ecf30e61b8742b800004ba9b8ba303000719b7702ecd1fc349c801137463a02aea007ee5, 0x5c7b4884e12c2279d952d6a02424006336683071d63d0e2a11592ea02aea0723b06ee0fdff3e10289c4f410b2121d3085010fc560aa0d7a7806a2543e242424000b52614f26fc7d1ae544aa0f08f0424006452cc2d400608, 0xf02d084ac4206720e4db45641c43a5e1195841719c521479c3f158da435e9e2439f478af80fe0d90885a000c1182575109afb6c99ef355e771d8dd9e656c3b0e909001825756336698e80aba81c8ec31e8c15641c6f08ca, 0x1947fc3a000158009d181801edc40be33668fe1a4ee5c80005bbee8c74055d404470aa5d4d03fdf4cf33c8550299f061b88146291ec0e47c20a5f982b6dcf591e3cb53cff8df3b07fa7e1a666072d8f46093ac138214e268, 0x3d620aaacfd8384c89b20016f2e82b800c8a4d4990000ec4121310900179d09276e537af5d008d4420555b14c40c0efbdf861240c002c4390726da2120e979d3b729bd7ae8046a2102aad8a6206077defc3091ae00038874, 0x2aea1bbe40089b95c2a9753ca681fe7cdf4cf061b96cf21540a388146f58523d81c8ff9f0e603f0d311e3cb37cec014bf3056db8010ac16835dfea673aaba89d5e72075f6d95850ba3cd4e05721361b032e9bd579113294, 0x8817479c1b9111f03b0785385189a8742601d0002eaafb61951a335a8ace88935d740109a8005a88cd51806be0a0d74555bc87f49932a2074049a800c8a488cf4ba206001d1818c66cd060ee801e05dfc349c758f5b8801, 0xc74055d404470aa5d4d03fdf4cf33c8550299f061b88146291ec0e47c20a5f982b6dcf591e3cb53cff8df3b07fa7e1a666072d8f46093a16875482a671ae15c3a5b20e2328ff86b6558442b8005d415414bf305605051bd6, 0x37cec11e63d1821d038aa3466b52d9585390a718d22eb0d4be8cab365454a808d70e800319b3465a304da19e1692ec6b800c8a4885a0001947fc35b2ac221d0000ac004ba9d181801edc40be33668fe1a4ee5c80005bbee8, 0x1e6a718d22e2451f084d8626b7aca75f32a2910ec0ff906488005f3bf6b90a88005d2518a700044ca5296146000b909aae8bf04d4002e85c97cd13294a584d4001053c01af0990a3cf21c91000624bab19b34c74055d40e4, 0x56306aacb90b66722b85b0006bc59c9a166002886336698eb1eb7718235e7493640076e8daa2a7eb3169d9ba64c31628b706d0643b72bb4b8695026ba7c35c003124cf8cd9a63a02aea0829d55d48f00a0c1b65614e405d, 0x5884c163c7c1e635ef08ca3ff7f9718b50d6202fb6123d642a74a018b62ce5c85b3fa16c00018c66dc40bb347f0d27203a3002ddf7463a02aea007844dcae154ba9a07fbe99e6790aa0533e0c371028c523d81c8f8414bf3, 0x3ba007b776e3900223a3dcae171d015750a5d4d29e07fbeb3c8550299f19e0c371028deb0a4478f2dec0e47c2ffb300297fa6f9d80ac0ae7e1a60742448594263d564c49339053aaba9f982b6dce589d51059e54a8ecb2, 0x40016a598b503e0009b20096711d6205a89416800018dd18cd9a4fbaa66bca70004864c80fd4788e4d80f8003686785a0d73d744659d595a6b10981db9c24d4005c13ca35c0010a3cf08c5980000406319b3418205dfc349]
private def c_0_3 : List Nat := [0x5c6063746336698e80aba802efe1a48016e203dd1b77c8011372b8552ea680a03fdf59e42ae7c67830dc40a3148f60723e1cc0f591e3cb53cff8df3b01677ccac0c142ca10560297e60adb71f8698e589d42316e07ca7136, 0xdcae154ba9a0280ff7d6790ab9f19e0c371028c523d81c8f87303d6478f2d4f3fe37cec0eae0a0ec2ccac0021828594263d5642b1750297e60adb71f8698e589d13503fae8045e9bd4204373095590d2f9c881e016800002, 0x7fbeb3c855cf8cf061b88146291ec0e47c39814f3d6478f2dff1be760754562ea052fcc15b6e3f0d31cb0c116616967d00a78b115601a87c0145a71903e07c00018dd18cd9a63a02aea00bbf8692005b880f746ddf20044, 0x7fbe99e6790ab9f061b88146291ec0e47c20a5f982b27407c4103604151eac93059f33eb786e03e003229530dc00000818dd18cd9a63a02aea1b880f746ddc0bbf8693900226e570aa5d4d0146258283b158004a131eab2, 0x2a5400100b30b4ab002b11e3587586005000baabfe0a6240ac220820fc0d8102acab201588f1ac3ac3010000002063746336698e80aba86e203dd1b7702efe1a4e40089b95c2a975340518960a0ec560012eaafea131eab2, 0xc66dc774334c74055d400f746ddc0bbf8693900226e570aa5d4d03fdf59e42a814cf8cf061b88146f582da2ec141d80163d53c2911e3cb7b0391f0bfecc00a5fe9be7602b0fc34c0e84895926720a755753f3056db86081f, 0x42ca131eab262499c829d55d4fcc15b6e0224e82da2ec155fc3b005c261ad392a419551c0d13003e54a094cf1e6080377174652d61ccc4078014005c130e080002671c8ec2805453901b86ccbf0426780f8000aec4800818, 0xe35ca8d961503400186598c3c044000020318cd9a0c102efe1a4801dd003dbbb71c80111d1ee570b8e80aba852ea694f03fdf59e42a814cf8cf061b88146f585223c796f60723e17fd98014bfd37cec0560573f0d303a122, 0xc66ddc0bb347f0d2720044dd18e80aba801fb95c2a975340ff7d6790aa0533e33c186e20518a47b0391eb23c796a79ff1be760f8414bfd3f0d333063d18215d8907424484802a9dc1406b51081556c5189e2000a00109011, 0x106216d985ad45b01adebe0b400351a99d49a9a51e18550cb02d0002184370f8570000875bed8016c0af38e95d771c1b000d6ec6c6b021001b000febeb9007c001445b1c700f80000b82f062f1034000560026e2e8c0c001, 0x40bb889f9610ec0001e8c17ca8143a000d6e1c55921650884870f29bcfb635f893e31b0184b66b7171d7d06b000052d905d5c2b74e40f3b6691c0f82106c16b8c05b03e002ee5cf5f416c0005d1e672386057e392360ea47, 0x81505703166000af66cdc7890b0ee2c4d8a31562bddb9ab16082146f75efb59478291ac0931c4ce9bb08d34ad3841000cd4d6023bd05b624c006eddc789335014686db37235f6c038b1f84a08e14d6dc0f1040003a0a2, 0xc6c208af66cc4d8a31562bddb9a99d6f56e82cdac23c6aef742a36f05a689f139f77b9d8168000ed9a99d6e40e9b8f12161dc58d8413742bd9b313628c558af7a88d0ac0bdb08b369cf8dd00450886f78939b7d4f9c9d8b3, 0xc499b0b0ee2c6d9d04102d1c434726e96c9c2cf280d6126d401d8d9ca20b40065ed32d346c8000e83883b66adc68f054a0c6aef75e7b7c6dc69d6de6081ecd4250531ac00059e9816600322e971660003a076dc7890b0ee2, 0x65afe31f04c1046eb388d90003586c8d6001707640d9001707638d6001707620b30001300781002e009a4ab2508858708820000b49d63671ad241f36f6c29001eee8c740431e882020000738e267820800074dc61db3515e, 0xc8a4788f91f0004848fe0b23e003105ab62c39c006bfd81adf608b3d8a35b64ed8d58b086ce07b1abd572dba1b2003778a2dd0e901ee3ac7a03f1f2f1c1ac69790d91d3632e3ae1042c46cf8d9000cb46cee3c538906c800, 0x9fcb88cf9b63df4849a800bbd7707d2503a12089100023e674d89da9654428e916260b2c8b00000badf562c20040637400f5d56c94203d18205dfc34942cdc49d26853839d92236c26a91389e89fb51c8f99d2612c890800, 0x2435fc8b135c26c931027a2227c4912fabb77757a0e1000014012eab65ca75fec0d44aaee3ed8d6fab161018dd003d4203d18205dfc34942c00409e446e39002263a02aea09d2713d0c970ce2063e440f85a59fa98131122, 0x70a00409ee8c74055d404452ea681fe906799f061b881499e42a814146f591e3cb53cf60723fe37cdb415b6e7c20a5febb0084d3330396c7a0175beac004ba86093ab641c55921650884870f29585b635fec0d44d9ae3aab, 0x1064880006b5d5b02cf61bd7c48490800e30cac90dcfbb8be890800657c602e8141e6721752ddbbebbd76d7f22cbd98f613c041f8f390a838484006a95d402d9e871b8f6c97bf1822c0000c00f6e205c1ebf8693b9722640, 0x3900fdf084472dadd7505a2420db8c05b5bb77d77aedafe4597b61329d80f012cd536200f5d0083847c5bcdcaf41b85b8000fc79c8541c29c0001e8c1c898eb1e86b0ba0500aba81e6ba810ec0b3c4875f32b5b167e14b5b, 0x7f18e807aeac7ad240aee5c80ea1c284452ea794d01407f9f34833ccf230c2ab8814828dec3d61c88f1ff3e1796108df029cc0d31b6bb07fa0adb70e10d64882d0b7242acc1b5b3e3016d6eadebbe1680006b0ba05079bb0, 0x5340501fe7cdf4cf33c8c30aae20518a47acf611e0e4796f85ff1becc00a5d839f7fa0adb701f4241ac41071e52b0b6c6bfd80086e3afa5c576d7a0d9c268db0305a26a7880d0006e20040b8180042b002e4407bba0098c1, 0x16e002beb3d1d379d2bed81961ac006b7dde28b743a407b8eb1ebf801f8f9090820e371f94821d7fb001b000d7c0db6001f00028b77ba407bba009e3ec8005c0100115803c0d3f8c74111756e5d6fab00ae3d706e154ba9e, 0x505103dc7dbbc07ee5707ba1d263ac7aba80fddd16ebe81b5b20d6174e40f3bb37554c8b70000505103dc7dbbc07ee570ae0f743a4c758f575640bbf7747d2fa0ce0dad906b0ba72079dd9b8ea6410f1a49172e18083, 0xc1982c0a03dc758f57563e1837776c0d9afb6cac45850ba72079a47634424709165e781f9990b4e27a23e8c1001766eaa9922c0019ea57bce384006d8424b7171dd9bab6f6dfb031b2001752fa5dd822c2a12bb3755898c1, 0x52ff5ff29e7ac8f1e59be7619831e8ac0040685b805c163046cde05bc3e8e8250b11609092f5b8e32840f1a0e3c64a22d8e5320588a75c3a068006b7194328002ba5f4bcaeeed85148796e57d5e779d1329457f4506c800, 0x34118096ef145ba1d203dc758f407802c7c8481b5d9b8e01440e0bc18c62e232b6218701b00008c04b778017482881ee3e01fb95c1813c801100bb8552ea681fefacf2155fc6e8c740573e33c186e2052014146f60723e1, 0x279002201770aa5d4d01415800975036b643cc1fefacf2155fc6e8c740573e33c186e20520a37b0391f0e607fca79eb23c7966f9d81c80bb5f6f0005b11617062de6344248b7321c22040001f0d771c10d9eb94cac10800, 0x8c04b778a2dd0e901ee3ac7a0097500f1598f82d60bd5807eefdddbb8b7ac12f55edabb5857fd67ac81b000034118096ef145ba1d203dc758f4012ea01f8f81b02100a20705821000118096ef002e905103dc7c03f72b83, 0xbbf7716f0c1000050799c80bbab00fddfbbb436ee2515bc3e82d5825da2070994ebc580d7222d59ea6edc8b72a2968ec0ff9002dc0029444cafe8b8b700002f8c2fa5ef77abfaef1020017aaf6d5dac2bfeb3d641680001a, 0x279002201770aa5d4d03fdf59e42abf8dd18e80ae7c67830dc40a402828dec0e47c20a5febfe53cf591e3cb37ce7dd8660c7a009750acafb6c82e9c81e60d85b805b116170624763442460af3c0fccc85a713d11f41b000, 0x16e3675b8820e3ca6f3db85d208400046025bbc5601a0420081b2dc183772eeddf145ba1d203dc758f57500fc7c01705e0cb04bd97ae0eafe1c58d7334ec364006d9db62dc00021034118096ef002e905103dc7c03f72b83, 0x5d80daee2dce548eaeaf1a627662cd03600072079c8806c003778a2dd0e901ee3ac7aba9fc00fc7dadf5601fbbd7716eadeb6420838ac25e8bd6ca01f00006823012dde28b743a407b8eb1ebf801e00b1f02106cb72eeedc, 0x5cabcd19ad45476f40300600042d389e88fa20800733bc48cd6a2a35c8b94035fb0e20030660b06c208388cac00366ef5dc5ea0d80072a475c698ee1dc3cc406c800c19ca53b607db1cceef5dc5ea208002125d4c498d104, 0x1efe31d0445d5b940ae3d706e154ba9e5340501fe7cdf4cf33c8c30aae20520a37acf611e0e4796f85ff1becc00a5d839f7fa0adb701a04207c02e0bc187881b57db65622c285d5ba72079a47634426ee7320e220af3607, 0x3e7d1dd1a27ba82853b6d0340005d161dc401b1b01a71bb9f768bd77668def20c152db80f8001742e45f2964ee2880d000cd5913416930258a40b800c679181f70e024000233a402428b7783ddd004f1f64002e008008ac, 0x6c4d68469a56ae1180001700c1d83a6e3c48a5b7681a02068c10bdf344ed9a80508000fc2040b06c0000b961dc58db73b8dde9bb41080000c0680801f65b8f85f01f0000f4c00be03e0005d161dc42f403636035b9dc6eed, 0x72e07c0001700c068083490ec1d14b6e3c482b4283b28000841f8408160840001700c068080760e8a5b71e2406cd45de3b70a2eca001bb08102c1b00002e0183b074dc78900d036770ee5b9046df8d85a867811a0d800017, 0x2fe1042080002e0180d010043b91a53492540d83b296739000de0710000d8ae39d25256ddb036000ede0892a2b6e741b00002ed4f7202100005c0301a0204e80f80fdcef1371836c48085b1b546960edb9051823014ad840, 0x256104003b97764a81d8002740180b63603e0000b8060340400fb60043b91afb4a0e2d241b3bd6aaedc3a03b0a61060601602c0000b629d0c2080b000c8ba1c4100002ecb4af84107ba07723336922882080002ecb4c06f1, 0xe20000bee302cccf720140301d8af6edc499b0b0e26dc58a31562bdea105debba3464a9efbde7188f1060a837cd5dc4b6e11a4ad9804100005c3b6ed02ccccd11297bef75ceb8b3468291e03b380dd9ac38add6235b6b2f, 0xa3044498000342e85ee57ddad0f7a08269eeecd1bdf7bc688518a8478d41b735705c83046bfd6fad0015082001bb40d0ba17b95cfa1a869cee9ac08d344ccdac8717a624c410003d47bb1b3a37e2294969e13824bcd438a, 0xe8f779a17cc0f9998a9dc9bcdfb8296c6d84298ac00191b23ee240adc5b2b33dc80a9b13636a223414b4e34cd149634834629c1fef7378fb42a84537ef8dccbea27a2a40038878f9d8df8a700005c0b333dc8df5f90e3, 0x71592dd69a834eb6daebd181f0342805309430c003ba07cd3b7236f0862342a3716c4039cfa083827e1cab967d04f46180065adc4dd671e1c130260000ec005b1eef024004000171041d85d016667b900a0933f02b0070ad, 0x22cfa85fbe7710e54151a3258d208b0007c7c3da292c27ae65cb1bc22c0002282f7c64240034f2c3b8b3a64b75cb6c070471b20001f34e186d3c46b337a6eb5d72db186001dd03e69c5877167407bb8c61b3a66670497bd3, 0x22c47c8f8001ca0ec8f80007cd3dafb6123eccde98e575c3940003e6c2d7dddb4f08a159d03ae05cf4dce929742141ff83f378fa9ccf0f27ad148f8001860f9a7bbb1b2f4d99b67dc8234228566c2425f1b7105c6fdc03fd, 0x6a2118208001742f45600002e05999ee40281045d0820ecf9856b62002d4446b4e3e8698df92178068f808ac78edadbebf23780fc720e3806104006e411ad149638c690100df1f87d2f848f8510a10449080000cdc4260bd, 0x7d394c6185400005c0b333dc81042304c0302f4b0ee21059d3266526c4005a888d0acd38fa1a6242e80d1f0105c29dfe9bc152e73299160020003b02d10411800017dc605999ee4028104563b26e80607187682389028bb8, 0x301305e8822c3b8b3a64cca40042a1f414eeec0080002e0040b333dc81042304c0302f4b0ee21059d3266523e8699a788d6c2d14fc121258df7299a36d6459c40c073829c0001702c13199ee4774d384685469e039041f8, 0xcb4209ba6e204b246e4026fe31f63a67ccfdc2b866d6dbc0ab76188d85d4634cdf8f1e0be30a22a1ec70108c4a8d1b900260037202f4f8d89d2efb08c001c6f0e7f0104000160020f43a04c0020000b816667b9020846, 0x19b884c025b903a333d1c29c0003edc8ccd9d34d6bed70ad206de8f4c6c9f475ab6c29c0f0e80001e8130260000a80fe1c4e82a00017403f71818c49b9c0780003e0577113f2c21040003d02a054003f802c00409815, 0x150cdc908003827d01f3c1714b6c97b9f6660b372043410e89ff05123e0000b04c00204c0c0bd71aee86192a252e746c8003e86fc5691f18000003371098048fa0a769e2b446b3315a0000304c024294548ad000f4c6c8a9, 0x778d446cb8e344d9df00a46e0e1d038931260000b8c000205999ee4c76f55be851054fdc6c80002e05826001026061c68c01b2d44910c000005c0b04c00204c0c0bd71accdde3bb3e8d386188d23e4a490922000e4db51a7, 0x2e0040b333dc83006cb631278edeab7d0a00a5fb09300024c600160980040981817a68ded3e07284a9b38a3dd2e1d0c89300005c498c002c130008130302f599ee41b268ded3e00a297c6c80002e3000b04c00204c0c0bd, 0xc984f40003671ef549a800158dd0910000a83006c8000823031b00171a3000001708207f3a371126f99e9e4b77c2e46000002f9d05e8b919392c898ee6f44a348915cc999733667cd04837a1312a0d81af85301c11c5c800, 0x27a0040b36b7282909113571c68c5d3bc29c0000b80171a7b80b333dc98edeab902444d45d67427ae75ca1292b6ef1a83ba74269414bdbca79332913d00005c5d674dc84a8ae03b778d45d14113e80a82834eca623729678, 0x2b0000563b22a8001eae562a60000b81626ad9c9e801667b90a70501c6d8dc3851148f68a700002c4d5b393d003045ec8e4146e1ca700002e05999ee429c4d4563b2245bf8ae41126a000a713d0024d5c712a174ef09a800, 0x70e291f06e9ca994b26626c504d4000172be2e8a715402c4d5b393d126005c6b33dc828df03937b268dde3bb6a27d0e092e69ce5846e7d080cc029c021d05980014e2a80589ab6727a004ac3e0346291bb15f00028cd1375, 0x9e695baaad78e6f05f95de042fc0013d002058ac3e0346291bb14e00005c0b333002e34499356de427720bae086009e8002121588480002e05800813dc6e3599ee43dc4f49ab67dea538a9954caa57c5d180ce98af15166, 0x5cb0ee2ce80599980171a24c9ab6f69c4f5b0909dc8539c80bf77a4a5ce9212a6d63260bf0019472938f25594da882a052e8828bbf07e101f615300005c0094e7204f40b33371a24c9ab6f6c2425b16e4254e75ca129, 0x18b717154000e3f1794e00005c9e816666005c689326adbdb09096c5b91a70bf6cee3ca73bd254e50279a555af1cde15d07fc085f80002e0585fb672c3b8b3a13d666005c689326adbdb0909dc84a5ce9212a6d632614e, 0x26adbdb09096c5b909dba12b6efcde03fe044ec000170020585fb2d0264ff71e24c4b89f1562bdea4a9ca13d71eccdc689326adbdb09096c5b90279a555af1cde15d07fc08bf8006ce4a894b9d2cc0009e8166ecdac9515f, 0x264ff71e24c4b89f1562bdea4f4a71542bee3d99b8d1264d5b7b61212d8b72166254e50bfb3614c4ecaebe178e14428663766b6c9d80002e0585fb2d00204c9fee3c4989713e2ac57bd49539d27a538aa16671eccdc6893, 0x71a24c9ab6f6c2425b16e42b81431a95c0000589e93b77a00449b3371a4d4848bf65a04c9fee3c4989713e2ac57bd4949216d4e74a715471ef85e415c55ae89f3a7c27cdf1cc0c42be001c534608a56c0001702c2fd96801, 0x2122fd9681327fb8f12625c4f8ab15ef5252484ad94e2a8e3db136fdc857c201bb2ba571ea2db7e09f1be0e8802ab5e5beb4123a0000e82c0da87400002e0585fb2d00204c9fee3c4989713e2ac57bd49e93b77a4a5ceb33, 0x7739d3260e86ae6909d80007cd60228567823a00001727a0599980171a24c9ab6f6c2425b1013dc7b905fb2dc484ff12e27c558af7ab8f276ef494b9d1d04f1d105177e100ddf0217e0000b80171a0599993d276ef449935, 0x8126f0c00002ccf4cbf80002a3474a8c9d18900b30b9030ce8af9660000552064809857cb30002b903206adb2be0001f6e46de425b0b620a01460815c001914c414e00007c20e360024d45fb490e9945b793b2780000bbb8, 0x1040b81f0038db1b94e2ecdc44112f46689854980546a525d187000704979a87144bc006452ec5d80001726a7a8f763600c13052b5f15aee1dd18055b01a041bb3000000b9350e27a8f763600c131dd8a56be2b5dc407, 0x5089155953d3640000f8d90838dc9a84cc9057d96a944b2afcd31b100036420aa34deb52a21a600007c6c93c126538bf8a540cdc441233300a8cc3988d40ba8d08cb344000b3a165092ccd0800c8a59cb3800d7fc6760188, 0xdc8e3dc9b6134e54dee64c2a60001f161dc59d01e8be3ecee5dc34d00aceb28b6fc98d5c741a437a0000aee3374000208d903e68996e37c90130d8aa326a57d379885a9a81751b21966cc0001f1b21071b935099920afb2d, 0x34a11556b6278e0fc2015de041140003e2c3b8b3a03d17c0ec8f9f6770d3402b3aca2dbf263571d06901d8000760f8953517784a4a99f469c47cd41a7726f4dd7bad0a647c0012a7784a41d83e2c3b8b3a0056740b5b7e36, 0x6f41f161dc59d01e8bedc60ec22b4e7744a5cebd3c96eb56dbae7a103e069a70a6d1de884a0a00ec0003e2c3b8b3a0453e86fda78e511accde9e4b75cb6c0704708a0001f0056740b71b6e46dee3dca39d6c24a5de84f, 0xce8dc449be6076f4c4164b07a0000b81503f8d9b8e3705a0172ebc42bcf4f360b90760000b997cb8015e238d7a60b4000154ee2f80287426a2940280007a5845f6e237a0ec619163e801416e36720d9cac3e0346291bb005, 0x5ba2340061cc3cc382780003e05c208456e224c260470761284121e25e8dc5498054ca2a5b845001914b704a001914c58470001071b27349c0049a8052ccb5d5c32d54ca2aa08450001041ee36002e341e80002e07c20854, 0x22c0014a259a803a00057d00fafb610b3d8c35ad80e5b1182d8d5e7be2bcd72f1f1ca002cf5b2b615f403ebed842cf630d609ec3b0eda161acaf04dc7c3230d8a316bcf85578721ba9b24728005e7c6046afa18600060ddc, 0x2bcbef6c0042bc00394de7bd6c0efbdf86125780071a09e560ae800b31c9185dccc18bb577ddb2b0000bd2ec5f5770a9800bbf77577afac117717691f0001041ee36002015969352ccbab6c2dc08a9395c28ab0a3955f8e8, 0x2b237f442d72aa36a3d9bf0017046f8df001696e82dd35000304b13c17b62f5b03b6cbb6ef5df5c4b76c05815f062c0011f2a7828aeea2619a8d8a15eb8cbc176ddb2dc0018a620626578af0002bcc6c655ff648578005e7, 0xdeba89558bf2444f44b9af3b4a3ea16774fc7066b47ba2d3888819a6eada88dddfbbabbc4b800b82a4ced000d44aac0b001027500e0a543fb50a8a0bb8f72a8c9094726da84bddfbbabbc4b800b822ec5d800b82960e0800, 0x57c774001ba0838919689300350abbe774fc6d88dd789c66f4002734044de6711b0004d56bd9c5d5a8955dc702c004099bf1b45545fe0bc13c6cde984c4186589f1ec15688c5abb12e25c0001600204f71e24c4b89f1562b, 0x2cc4f4de8df3ba7888d9a03cb54901254a2b500cd1af9c446c0001503ecb4db0b893c794001ba082005c69352cc6f4ace2465a24c8dd5236d38ccd11a97046c00041002e349a9663ba56449a7e38246ea054151e788005c1, 0x15aee1dd12d37646dc59a3252d10de8003766f1e611b0006e80a84100224c9a93d71a938b32b800acb71228a12e46cdc8bb3b4796a0a0226e9528a9bda80668eece412e00000e774fd338de80037405420e2465a005c6935, 0xaae80f11e547838cfa0c523668cfb0006667acf29f21c6155ffaad088f28fa0003d6ab5f18550a4f58f5800794f00220527c67ac003416a40b8f2800740f041702b55a111f51e200005c9a8713d47bb1b006098eec52b5f, 0x3c2d80949fe68e68cfa0447908f1008002524a9c91fe00005cde9350e27a8f763600c131dd8a5dc8d01af8ad770ee8969e16e2d81e138b3ec4a5b1e2301cd10718520a668dffbd755a8f1e51f800005f7233325a1c4f535f, 0x40b88c5c1b71e64424620500007c0b84169e7e0deb711056c95684450cd8f1180e0f280c62052896fddb73d705806d1e54ca4c809028000a694dff20300005cfc1bd26a1c4f51eec6c018263bb14bb91a035f15aee1dd12d, 0x3d47bb1b3a37e2294969e107cd81afe8e0e2eed9a3df145b91a02084782f5dd1fe72c655c484278614d2980e7acffc2a855000e8c5ebc1796148211bc01cff82aa538228200001f02e055b88bdb64ee8e41f069e7e0c0044, 0x28282a95194184da0ca000094879454b8414002e08a01400000b84103f8df1b37117b9d04164b7a67ab473ba3907c038bbb14a805a21a36bfb91a7b2e25a6f42ab643e8184fb23c83c7c9fb1e26dcfa1230c84f338504000, 0x6bcc3b0ae89b9bc6d6eaedc416f989a0cbca82000316c4175d94b05bc883000619b42c53512ab4100000b84102a07f1be366e22f73a082c96f4c38bbb14a805a21a3dc87ab4732e300a28dea1e0aae590434232a2ec50110, 0x514d119768e69eeef7235f346ee8451d540a155cb1946c8d09a416c2b237d699f40c27d8a0c154788b8f941153a23c7a1e26dd0e5040c846483184531a4854941cb212e002e0a254180018d312b116d2d9d9cb8e821712f0, 0xdb0bcc2521e51579d132942ed2d8a900023fc616e85b1900002081702a07d755b2afb8558a62062786795da2c35a270531a5e1618c5dcde30b89769a8bae25f1b637076dc73a08243c2f725bd33006f4fc20125a7a8388a5, 0xc69785cd5db779712f8b00788005c7b38b70ca000082bab0ab14c40c4f0cf2bb455f6d9097191b6179de73160044993571a938b32b800aafd96a8a1d025c00041076548c580003e05c20e37ce98d9b8882c96f4cf5180, 0x15f4655ff5b8bd08fa12001b616e2fbafb79d8da08001a9753a05000bab0ab14c4186589f2bc156884b99423e322d2d8164878902a08642be194dc412e00181a08be4c22ccdc45c4820003036017c904000be17ad71a05, 0x22c5b8739e222c0017511f2a782987af03c568b8c5813c40004bf1ad44ba8af5c2b2e81576ca341047ca9addc14894738e70018298b21263781af3afbdb16e88fdde5c4be97c580b6e89584dacbf0b951280062ac6305225, 0x1c00002081f02e458260936e20f41d92f152600412ea12ec307061f557663511882b0b714504a43c3954a17644d2d84b800082ba81ee360024d40296665a4584bb0c1c187d55d98d44620ac2dc49cae1450e557e3a08b000, 0x825996ba7354d4f88b00008207c0be37c6cdc41e83b25e2a4c00825d56154216742c38008f1a1ce0002081f02f8df1b37125e2a4c008254c8dc23cb41c00008b09312e380b70e73c425c002ea07ab7022d7db0b678c5b0f, 0x44b5f58dde761fa258b5da5dabbee6a3a000104b3245564a108b22500171cae9e2d4457b51dd540abb651dda62c820005c761fa258b5da5dabbeed9e20001057503db0a39c0089326a01522966564cb542116023c6873800, 0x1914b11620000576c0991643bc690fd1f90a02cc2f15c3304a5144a2002e08fd1fa0038d6b762477f0ee1e62292185a480017feff321490001865c75d5a897da25d476c18a620bb566d76dbd606b96fda4000171f8d2fb, 0x65b89312e27c558af1613d1a84ca3c86e16926e6f9c51a80000f8bf2452bc829026d6350bb8208f23500001f17e48a579008344e0ba39e8f23503755b1a80000a84103e58b6c0b52291c8750f84b11e52c0001684da3ea58, 0x26c84e65a642ea5d0ed4d24d0002e09752ea003229752ea0028c4ba270990000151b02da9ea600001040f81527bb606a13649b1e49c13223926d2f9cd1a80027148019897c006452384700064529a4e0001ba08207c5f922, 0x17e48996e24c4b89f1562bc584d4b3001db09a06a2981b026c5b260adf4449b2139969926797752053d393bf1a80005f93d002059ca7064e4000dd01f02a1045f92265b89312e27c558af16001db09606a0d81362d930511, 0xc580076c2581de3f47e4a24d09d800015cee9fa0d18c73a59664c771289a0000bf318558a7b9e77e980ab00002e0599980171a24c9ab6f6c2425b16e40800ff812600002fc0b13d6e8005c9b6a14653c001ba03e05420a58, 0x65a768dc8bbc482e80c07671aff09ab492be058e29c29372604c8d215d4514b800634c3f04e89c3986ae4b16e48bbee32930008009b4b352000020a77a96a0c006774fd2d53b8003740540f84117e48996e24c4b89f1562b, 0x1740631207671ad24afb2d5440589fa90a7ab52f9afcbf6bf4374b333c8caf38d85a62edfe15a6ded84419096c46231059bb8d86790aed5276496e21c56d754442975331f73b8ea8730bc2ca970014fe709b9532000dd015, 0x7599b8af922638430653875444354853da9366d6a721be6a68001ba02a4d4650ba0318903b38d69257d96aa202c4fd4853d5a97cd7e5fb5fb876f3bfc52ec5b44b2bb8f6716e2f0b9976d76a9700005cdd015195abb56135, 0x3df14c6d80008306a5167753c00020cd2a979dd4d0003741040f8bf244cb712625c4f8ab15e2c09f4f8ab4b4506a5c4f29a1b6981dfa97000054dd01702cccc00b8d26a24db7b6127a2fc10b9e0a0425b1051c6b89196ef6, 0x2e35569be7feec16d9560006e80a84103f71c27b0b61987595e8962d76976dd5c416f581df0491c8d9259b17e48996e24c4b89f1562bc584f49ad3e5b25593b29711c6594d1b91771fe0f29ecee164860db88add5d891a, 0x6e3a140ce9ed3e5701b374665bfa08819001a2b45e94c97a131e819c45a334b69d4ed9d34c69bd3406400645d389d80001702cccc00b8d1264d5b7b61dc80a5f2050212d8b81260054e88ab3fe7d4b6d3e3f42ac0005f935, 0x17e4f5ba0136fccd93e00c7520300003e6c3b90d395b2564b997b456d403318631086e7828efec6af21569c07300300002a0538c81f8407d810c0003edc90220504355bb99b13390ac309f1b3c05e389b882f0000f99d6e4, 0x72c030000174c00599980171a24c9ab6f6c3b9014be40a0efc84b62e0404c9e8bfdeceb3376516e9b8dbb0a47c028f7ce4c0339d017e25c4f8ab15954018398613fe0180000b816666005c689326adbdb0ee4052425b102a, 0xa006406000c6afa0150297ea064001ba082f8e9e62465afa0062a003351ccb1db532b4d64572018001485470320000ba6002cccc00b8d1264d5b7b61dc80a5f205077e53cab1096c5c085f93d5b6581d83fe37cab5de80c, 0x4c00bc002ce58d5800c80002e6e80fdc761987595d9e09ec2f44b16bb4bb6eae20b7ac0ef824826a5985f92265b89049801692425b136f6c24f410883b3622128a58e46c93908d41b6a615553c59cb1ab027c018981cf051, 0x78214428402df78d42303e7cea80df549af6ed0eda905a66614c80c00005c2089326a005a4b6f6c2425b113d17e084b35605b6f8c178510a1bef1a83e541526bd9db5a757c2b0007c8f0814a0b7cef055683e0002fdcf3ff, 0x4deb5151d3d018000dd01f02e1049a96617e48996e24126005a49096c4dbdb093d04213c41dc761987595d9ed12c5aed59b5db6f7105d511094585b03be0c6b91b21b00921927214b003130a691b6a61550190acb65f182f, 0xc3a064005b0afb71c72b1bbcec3f44b16c4176976aefbab6f6e6b036197eecdae503200020897b8e39d046d85d40f40089326a014b332d474c312004fc3ac2d95e89b3cc5971a45564a13105da5db756deb03b2d7c12400c, 0x592b21cb3fe55a0f8000419a2a403753d07c0015194e9a20d800010c88cec08000021b9335682d2604b14810000cb8953402740180d6360200d9a48a252d001ce1bc0200032b8a914a0bc00208db171c0cafbe356798632b, 0x36aa8141850ace158519f949ab4e8b4844182c86a0500014525b1381a80032293314600020d67ad69342b00003e05da7a564aae81f40520880382800003e05c20b2bd138df3a64b07ca88daaa04ef4fcacad33bb34a87190, 0x62d882ed59b5dabbeeadbd3e1c8581d96e46762f8324642c69245e406c0f8632b155c14268a900dc082a48561b67052aca28fe430e21e5740db8290dda140f8000bb1412d46d80002e1040a9f837a6033a64bdb0a885b289, 0xdb159eb58cc3b72ba548fd0ac0000a81f083b60691dd9523307c56a96076c2800002e0542081fc6f8d9b892f152804fc1bd3000bc5ebbb021b934734e774d3f3a082c97b62e39675c6a110b0e0e3413ca230c61787595e89, 0xb8e39d046d80198db1b83b6e39d04112fd1c2f725bbb152ee8ea98037a8040c9675c6a110b03e1c090d1ef1a09ec3185e1d657a258b620bb566d76dd5b7ac0f90f23be0c91240360a003000050ace1595b0500001040f815, 0xafa328ca11f0acbd1096125e2bd6ef097001772edaee0ac002f383d06cc6ebe83e2ccf4c0089300a8959683e0001040f83d26a6031b03b2cea11b888242c3801f000e3413d7e5f0bf6c417ee1d06c0000b81f082ba81e897]
private def c_0_4 : List Nat := [0x51425c002fbb3ccad8761d12e00006608625825755eebce0fae38975e6376d85b2e6a0f80004107a374b32d4564f4c0089300a9bd22b2d546a129e8dd0001040f83d26a6031b03b29ca8db88824666846e800b8e03304609, 0x6e24bc17bbb0200400003e0195f770ae30180001f00cc10c4b048975c63776c7330ac39aefddd5de030002f4c278197aaf1bbc3980004107c03304312c12ba81edb0b65cd76c097b8e62c0089326a01527166570afd968e8, 0x612c5add5deb5eb9c955a2b02b957a5f325c0016eae1b45b649500007b8286e845e34044738002a647c6e8004100fb05097000026eaaed5d97801f000628c4f10009000024043236376700400008207c1e92217f8db1b83b, 0x570b06b92b80035beaa2c00035beab2b80009d248e52558000cae344cd95320c237fb0e31d639876ffb10274000655fdc20c730f04f63b800998000196736c6e101160d890971ce5b88f8dd5e0c3d8d5cdb6fa26f52ed, 0x2c0002765ee2b8582ea98bbf6b9181dae2c0001822e5b5e62c000ca5e8b77095b55eab96e0160001782dfdd95c8c0edadd55bc5700015cd5a328ffeaf655ac49cdfed6c4e40015c2c0570006b7d705800015c2b8000ae15c, 0x5db756deb036497d4cc0006243280659c07a1148f96e2a782affb0f5e0bd2e6960001a880659c07b60cb060ac117f4af32ad4770aff6115dabb0f9de008a5780000cb076701e939c133b0b004523e15b9adb5b1cb7978dde, 0x8667502e44d34e002e0908210002dedbf6066600030c5f6c6edeb03beb7ecaf2e5b24580003142bc5780031c64985caf000019670ab6a25f65798916033182804ea3b84bb5765e0012001890ca0196709cb0fd12c5b105da, 0x2a07f1232d27a006a21364009910619c13284d2fd11334708e68aa99322c939089246f80004156cab93ea89a884d900264a2284cde0003741040a81f65aa53122591d06b0572899c4714eb11c339260819102103f48149d, 0x2ea080bf4b6832900812550006e80ae241746684a4984800000a81f2b237e3ba3a0006e820815c48cb400a0c33826509a0884497c9b1db400170cd1c2981072649301545669fa120006e80ae243fa6704cc84410000dd041, 0x65aab95b54436937e731c5424000209ba02a07c9e8bf04222196a94c4848849a59b2a69d570cc56c51cde1be5442d8da2124749552b0aa35322cd380003e0563b8a0a272e106a560006e82081f65b89312e27c558af16127, 0x1b01ba34a760001051e8a365aa6670a693729a4001ba65a9f4d4e243f28f6709a024f2e1348003758900091432c9866019e4c20000f81522871634c841de984000410039dd3f4c94b00000a84165a2d8da2894114512a800, 0x7ee86531a5d9da930003ad75c1490900037405c2081503e0faf2e130120301e96657ef4c0089327a2fda48054b208484b6f65b891b13615281dc3f88334e28d1e9f949a8492ad445a6360372584c29a4631424ec69c00015, 0xad437ceecaea282512e80003e1040a935c6e1c5dc9f07767a0f06366e220852a0165c6f4c02ed1468f526cd415c930e31c44b1bc8861109289300001f02a41485c9a9423bd2c00008207c9ae370e2ee5dd9e0c6d3a526381, 0x1a496121ce29ccad92c00002e1040f935c6e1c5dcbba3e0eec52a0168868f1b371104d7f7234f65c7e0dee89702d0b7902c0f2154861109e91586206a6dd09011a610001040f81526b8d9009bd3004d8eda00974a266a147, 0x8649a4752970007c08848c4d20000b81503e1049ae3714ad7c38b4f424ee9dcbbb3d07831b371105b9100b2e5dabbee6e8962d6bf101c63889848290b93508c778fd0f21d6163644b01709b2008789840001508242c82c9a, 0x65cd131b1bd3016714d0aa18c238778ea8312b8370202da9faaf4d48864c144833a22e5918990982a78006452da5b4004879184014d00062d880f85da0d4a5d4d29700112a2687910ed914d00002e07c0a85c6c788c2c90c, 0x1be42081487154318475134c20000b84103e0558b5da5da4d71b371104976eae370e2ee7101f077678052b5fdc8d3d00b2e300bbedddaf52ea786c09b16c41e8c48c5622a84751152e0000b81503e1049ae370e2d3c52a01, 0xa04a881d03c966f9da3a314f3305fb1570740000a8bb14037c8410290e2a86308ea26a5c0001708207c0ae8962d882ed5af5db75577dcd26b8dddd24c14ad7c38b4f424ee5dd9e83c18d9b8882402cb8c05bb4c2a5c5d8a0, 0x5c2081fbaa4d71b871772ee8f80a56bed3d0920165c6014b83a918a688383a00005c0a81f0837549ae370e2ee5dd1f014ad7da7a12dc8805a263625a7e0de980154318470ea95d0cb3ba7e0d409e21b9f2c45b426cb5, 0xc27656eadafc400241e9a726a6010087114b8db1b83b2eca519734f776ee77235f14edc4412263c07a1dd2122887c12625d4c218c3d83a38c7112c453702d0b7906a0584308844373f250a384d0a62b84a5098234515e03a, 0x3e4d71b871772eec52a0168868f1b37110429dafee469e4b4fc1bd635bc8f2e233d61111e22e0aaf2e961415381ec000f41e7bc83180008205c0f81507d82b44b16bb4bbd76dcd61803361e1d643c8eddd9c6036f2f2b22, 0x6c389c2f0831118ab15e2c34e431b516831864a2023100007c5f92234ee1db50f42d06320a1a700044079c2834e0002081f07a4d4c02010e22971b637076a51973bb77229db888244c725dd1440c61ec862692ae00020817, 0xbd100b116888b604324252103e23ba4c0006e80b84103ec481f60a01967187e8962d76976aefb9ac32eadafc40c68f103dba066361e1d60379191321b2a0eac91572ccf4c0089327a2fda480504248884b6f65b89312b62, 0xc401f4325aadb9112299928a2791cebbd2584b00057d00fafb610b3d8c358c40e1bcebcee3f1fe34bf2fddf05fac2f0ee096209840057d00fafb610b3d8c35ac460cc16c6af3df15e7c7d72afde4b87985a580000540f8f4, 0x3524b0005c7e344b305608b0b66008aeadb352b0e5a0c3d621902fdbc77eee02e6dbcb91706ddb54b8589dd92580000bb61b8fc6872a585d5b66a504f4c220d7e31a624c3efddbf6bcc2f91e890db686c3b16831c8573ae1, 0x37405c0a8ba0319238713fc6c4d4af8cc5a8425b132dc4989713e2ac57bd5b7a6f5461d8ad0f815c02f5f6c2167b186b2f367a6206a1fd33826506208a893245a0d733cafc9c1ddcefc7e8b4e41764b0752135628f63fd11, 0xbc835980f1f1f89862005988a51c8d2979266bce29d62386724c103140422631f511d1f52600003e054750ae1291c05d8a01bf4594b8003741040a81f26ab5049a6fc48cb4981422282d4b153d9bf1c9411cd1284b130800, 0x46787697b225340000d0bacae2a49681a0006e80b81f082055c3900618bb6eaebe07c0240659c07a0501d8051264d49eb496d4cb7126252cc425b7e276c4d871507710622315e2c31864926592d409bd51ec2c3a2cd916c6, 0x619756d7e206347880483d498d837235f67592199b4117b9d002e361044bf473523cb92c0d3bb152ee9d01eb3006f4fc1f03d87d82923c45c11208be81c89e53a3fe53aa6ac91c99da90d1e850d8651b0eb010a0003502a3, 0x7d8280659c012c3f44b16c416beed2edbaabbee696009e43028050000c481f60a01967187e8962d76976aefb9b7571031a3c414192723b7b6ec1d309bc81400001703e105c3a316240fb0500cb38c3f44b16bb4bb577dcd, 0x28000dd01708207d8903ec14032ce30fd12c5aed2ed5df73586009c416beea960c3a13d8d1e207ac06f23226420eac0d922ae599e98011264f45fb4900a08484b6f65b89312b626c389c2f0831118a8d3e2bdea0e800312, 0x10622315e2c31864a0d4401404202ccc688a7d44719628e46a3ea973c9080a300008205c0fb876340040a36cc6d8ddb06e46bedc453b413ca20897bba7408cc0d3bb1527d8291eb3006f4fc4114788b9518441c94bdff29d, 0xd8000dd01f02e1040ab870a0c481f60a01967187e8962d76976aefb9ac3004e20b5f754b061d09e7881edbd607c8f90dfb2bcc847fd920280ec0289326a4f45fb496d4cb7126254de599ba821212dbd51e276c4d8530e2a, 0x1f062196e244102b9061cda2c4b0ed12c00051c51ce4498000dd01508207f1232d154318470eaa234f46f19e13690cf248435e790001ba02a1309fe3626a903120ba9306b08d4772eb2d8fe899a891c95f9e40001b036dfb, 0x95c7380001515c252932510006e80b81503e1040480c07a0ec0289326a4f45fb4965b891379665a808484b6f546d89b086c10622128a613c90a23805924f9dcac97585f249200cc3849321d12c3c80013792c258000dd015, 0x3f07c0f61ce6c8d08a09f4088a751e22e5340e80001708207c00e37c6cdc45e92f7760bc54a0168868cfc1bd300760f068e69cee9a78820aaab5550c4df080db70527eef5c15a3c472f9d33a5a4a3250d69cea4d3e0fc9db, 0x638c86c95e4e42c042800008205c0fb1207d8280659c61fa258b5da5dabbee6b0c013882d7dd52c187427a316347881e8500756f4a3303e47c84885fb2bd648f2001c6d8ddb88bd1044bf4701a05ed3c54bba69db90c01bd, 0x1c80c293d72bc0000b84103e0071be366e22f497bbb05e2a500b443466f77268e69cd3dcb055796655b2342690504610872bc578000158e83a8af1188d70536c85f2bc00246c1ddb217caf000638c86f9de460251800723, 0x8e63a8f100063478af2b1c6437cef23013c40002081f02e0071be366e24bc54a013f06f4413005221ee6a20c4265d45acc13c40002081703e0071be366e22f497bbb05e2a500b443467e0dee8e69cd3d1c89e2bcab422363, 0x288c3185dc6c3abb428146bcac02de15e320e5956844554d8c072030a4f5d1ccab2bc0002081f02ec68a35e561e0071be366e24bc54a013f06f4af4b73c4a466a15e0001040f81516a5d400e366e220a5bcc83c42808646a, 0x402d10d19bd3c1b934734e69e20a5ba8e0aad91a10690e04147a4618368303ac650ea0002081703ec3f44b165e0c6800e37c6cdc45e83d25eeec178a9402d10d19f837a6034734e774d3c4131202011579a1e094a2b8d04f, 0x12a86d071903ec110348703e4fd9cb05579707df401232a3eca0c7418406800006702dc426012053b91afb600e8ccda102ed1c4bc163a073e1480900002ed8e2d0793200000b84103e0071be366e24bddd8bd392c58178a9, 0xbbc4aac0af45f164af9d80bc8b96fdb033aec230a30035017c0d17272cab42228e956d8c072030a4f5c0d00002e1040a81f6356057c5e45dba2578001c6f8d9b88bd25eeec178a9402d10d19f837ba39a73ba69e0683aa22, 0x5c81c0000412ccafc7402e001b2765ecd0520002081703e0071be366e22f41e92f7760bc54a0168868cfc1bd301a39a73ba69e2080803a6240240659c61ec697868962d882d795e2dc574bd5db23f4357db1b46e11d532ed, 0x2fd064d380002a1d4c80fd2050ccc80003740540f875c48cb49ec2f1d45788a2978d2080c800003f22e490d72bc0000a9081f10bc3a80003f84d85d8127a2fc108830ba1c36807f11069c8010c20ee1e128f40e8002fadf3, 0x8345e4c2c192f2000dd01503e10596e24c4b89f1562bc58400861076d5094d398c18c3be201302282d63c86e1684da6f9900006e82081503ecb712625c4f8ab15e2c27a1642e19020041cd3c331de3f4af47022817000020, 0xb8d877630501ac51814de5b0384f6782e0e97ced507f110170c81790b80000a9792103604d8b68502a86308ea225e4000152f22ec500df20545a12a0d15431a899790000540fc281de5e482b6b30462a3cc3e16a5e4001a7, 0x2f2000dd015c48cb45c0da13b4483a00002e6e82081007a032ce31207439c0d00565b89312e27c558af1603b27a2fc10935126d2484b620eedbdb096661fa258b5afc40c6804ebe08abcd4524e571c6827ec261820d858b3, 0x27a087288e2deceb33713b65a9cd6baa6a8c69c0001503e1049e8fb20c5e4d38029164c0a11e39c05e4000ba00475f1b0020004f40b4699162d0eb80003e450e299034e0009ec699362d0c80003740571232d15431847074, 0x83a490f21e20006eb1232d36c67f859e400007c20d9c1269ce0a47024849f3bc863c4000dd04102ab5f1232d1762806f9a7a359dccf9d783a450d49961b636c000151be2ec550c6ae675c0001502ef4c5f80171ad2449b6f, 0x3e056ce31b2605088a4e024878cf248b924420f100037405420d9c26a5996b8934e6cb5536241b6788550c611c458f60de90d9dd3f4c61b6001969b6dc62ab1219f11d448f60000825989814222c4580001f27a7888a492, 0x22c7b06f486cee9fa6301a0006e82081f02b6709aad71269cd8de2465a4f4f121b3526591746986e26d188000402611722e0008b85046a1702765a22e0012d6608bb13b1a9170000820540f93d0044224947024e86c00041, 0xb940e8001ba02e05420809020032ce03d6240e873b0f5e006b4483b00ac584993527a2fda4b2dc496bcb3021212d882e16e2ba5eaed91f5f6c6d532735aebb6e35de2556057a592be617972df62f236c3e231154318471d7, 0x180f40481ab060d8c383b00a24c9ab2d4de964b32d457ea8d4a5440120000659cb07a838d05cd7cbcf610b3d8c35b8f8366180fb0f5f05f80d800609c100d81b000e340eacc158c137b81b05c0018730f5cb657cadaf2f1, 0x2a7f49947999626c3e0003741040fb2dc4989713e2ac578b05a1859370688385e0006e82081565a2c8ed1afc495093f1c1af145a400940b80000659c1ce4b804d7d00e47c6eafbb0e0d98d2f0b0d76d70aedbbc06800041, 0x421ff124791363e08390b0eb2e9bb0593387f6401cd388732250db000106a01fd2654510e5189741b82f0003740540f93d17e0843fe2465a6bc5905c2b237cee85e0f897ce6c9b20e42c3ab760b2730e244a0b80002081f, 0x2386723c8202da614c50d488ae510e05942286a2c87f0006e80a81f082cb712625c4f8ab15e2c27a2fc1087f0ee178691381b62d0101362da614c54456d6e502c9052170950409296c8710d459124000dd01503e1049e8bf, 0x7a0ec0289326a4f45fb4965b89312a4e2ccae0109096dea2b13b626c38a83b8831118af1605c124a885b1b40fe264690fda81450e09323342510e54290532d699d631541dca2c84354e42e00037407c9e8bf0421ff1249b, 0xa809365856b1b02480004137b7cd5b56b3b6936a826c4e33cdfb9c4560ad67f89200005c2081f02a0071be366e22f7473ba3e04bc549807779d04164b1322c87e8d40f6330860f29289a4e207f0006e80b84102abcef9810, 0x5ed3ddd8a9774d3b721e03d0600de9f8402510f805f514d10d187f1246c1488db934415c0b42058155cfaad0a414deba399561700001503e05ebe8102103e08390b928d08e207989636c0004103e055009bd9a84e099092, 0x6e24bc54a0137a600bb2949a81fc0004102e07c1e845afbafb610b3d8c35b648e761f6798d5865e16ed735bce340a767af309ec330e946c26c2ef2e8962d71ac3da10217cf6805c0038db1b84a6e39d05e88225fa3b25a1e, 0x135f40659c07a39c0d6be08abcf6171a09f60c59b0c61ec6b635a1c3ba246b05062db271005c1240044993500a938b32bf570cb47428a0340002081703e0f71b637076129b887f25ea28549801240002081f02e0071be36, 0xb225c006dedbe2480054adb3b716f85c00010497009afa0301ed8306c61c1d8051264d596a6f4b25996a2bf546a52a203600006897009afa032ce00712ebed8903608a00097009afa0300d312b07a81798070340002092e, 0x448b468a8e8000468e6a08a292d89c0e70006e820b2d529890b32bf512954171f91ba000dd015082cb54a6242ccafd2cd4416c6d144a089cc7588e09705d450fc8970006e80a81fc48330a3cb6334900884993a871a29c4d, 0xc4b89f1562bc584f493992930da8880f200005cdd01508224c9a96656c374370d865b89312e27c558af16294002d25b7b61212d889e8bf042afd2cdd505c28cfcd141ce830ce5079921477f1752fc64b1aefb9b2e4eab298, 0x4c83a0001ba02e0542093d17e086ea89326a005a4b6f6c2220419096c58919696657e9644bab61d06b0570f2217388519f925425c0001f02a00664c771404a80001f3ad260884993a871a29c4d0b242c001ba08207d96e24, 0xa964b32bf042425b7b2dc49895b136152989c41888c558af1609726c801268e805c330a38f23344a8ba99296ce4d062154491723105905c0000f81527a3c885c774be3f4790003740571232d3582b94490b9c497d5b099, 0x3820b80001709f12e2707910ed904900037405c2081525c0241b01a6240fb0531ab0d61c0cd4a0b9b800659cafac3f44b16c416beed2edbab734b030cc3ac04496dd5c213ef2321bcac88280450200f40089326a4f45fb49, 0x61987427b1ab0d61c2281007ac06f2322642142f2e1305d8db1b83b2ecdc73a0bd1044bf4764b44c0bda7bbb152ee9a76e43c0600ab9443e017d4a5921b61ecf410c220248e21c69282b8660940ff450518d23ba97672484, 0x7b8db1b83b29cdc40a0bd25fa388611005ed3ddd8a9774d3b721e03006f4fc2012887c02faa3688738491a36906a88c4d10280000f81702a1040659c25c026be8366240681f60a61fa258b620b5f76976dd5032172e6960, 0x540f93d17e084440832204207e9026d50ccc6064881114b202f0001040f8170340d98903ec14032ce12e0135f587e8962d882d7dda5db7540c85cb9a5802782eb7bc8d8e30cc3ac68283226077ef90998b0d61c22810, 0xc8246141001f9096498f81220000a9082050944880002e6e82081f65b89312e27c558af1613d17e08449935002d25b7b6111020c849a024e0bc3db9d726da8864281d82463bcc62ca1ec0018c8351021e96b2b6cc04f87b, 0xb9734cc16009fc8c1e89326a005a4b6f17e08484b620eed8441888b0e70ce5b37122dd87f90500a2487c0ed84b0a03210c8a6da8938978e02440011422f61c4b80003f262499d61240000b81f02ad842e1ca38ecda2a0f5, 0x61fa258b5da5db7571009326ad25b7b611104b804d7db5e0642e5cd2c013c41891220da8c619212f1004880002e0540f82e0340d98903ec14032ce30fd12c5aed2edbab882deb03bf60400a13d25c026be845032c6ac35af, 0x32172e696009ec330e82e3316f7918140020149e8bf0424d449b49212d883bb03bf61b43db6f6c222041c4d122dd48637b1220000b9ba08207c0803d02800402b2dc4989713e2ac578b09e8bf0420681b31207d8280659c, 0x33161ac38450f6244323876d4dd4c61928800bc4b9649251dc7682f00007c861108503dc763379310bcf79d339a191dec563981900001703e0f40601025c026be81a06cc481f587c14c6ac359c61fa258b620bb56bd76dd5, 0x2e6e82081f0200f40a00100acb712625c4f8ab15e2c27a2fc1081a06cc481f60a01967187e8962d76976dd5c4024c9ab496ded844412e0135f6d78190b9734b004f1060badeb03bf6425b106d0eec698661d0a0c8af2723, 0xc4b89f1562bc584f45f8215db755b0888106006deb03bf6b9ccc05c70eda8828ff31864a229472da468b20641762806f9080ef0b6498f635e67234264304871ca46014c1900001515c2528b07700007c9e8928e03b432000, 0xc558af1602f0b21908611085e2b8660941d81ec488922b25d49643a01200000c1a9925d10643a1240000f8912b306a3818c2cae744880008246851b2d499508dc8910001040f801cee9a23807b00005cdd04102a07d96e24, 0x37405c0a81f0820f40659c0204b804d7d0341141b31207d82ac3b0f6340674485c62d882ed5af5db756e696061813f0e82eb7a66181850bf60500089326a4f45fb4900a5996a021212dbd96e24c4ad89b0aa3c4e1b441888, 0x64ac9d8d2e41955fd8daea02805000592b396a97db13bed881928140001040f81065a1531be48098a99451352be9cd272b85af5040800003e3009e37112611c2517f3002955328a40c2090f23796e040006a3d49a9806000, 0x5ca068000d9624ba80cd7db116c18df32bcebec0d00003e065b889309859cbf98014aa11030821c08580c8000838d89e13565a8940c800d4403251ea301382f0630b308c4f105c5b34bc5765dcdb0bec085bd60979af8dfb, 0xb116c861836c0f86592814000c117ee1907c00004ea2d460518901a05f671755c7bcd7b36b713afb622d90c3e660d992e1907a00189607e66c741b000bdc0baf8e196080bc005eebe2bf41700062406a7658fe64beef75f1, 0x8a0012c5850a000175188c16b8f89d88b6561461b0d08b71171045000c6b8cf29b3d67d868450018330583d310c481b02e5c75f403af307c0030f61d6200f400009d45a8c0a31203571ece2ea05e0f41f5e8bc5b5b89d7d, 0xc80018902e0a00017505007c620ab60cc160f41d61cd7db0859ec61adc7d7ede6be2c7d8d57f07c0030603e5b8c2c1d03e00182f06598616c68170590000270660b0280f6e3d9c5d40f9859dfc398618c0450a0650a9dcb, 0x182d2c2f2b0b6f36cd4a5cdc52dd883000bf6f35fb63ab92c907b00002705e0c0280f422859074140efebed842cf630d60c8c681f61ce3ebf6f331faff78f6cd4a0b8b9b6f6dd5e3714ae313b541b4005f1bcebf579f1f, 0xabc76e545651be25c000411b207c48b7109824cbf8a540c2090f1805142e4250d43b424a8b0910000546c81f082dc4260932fe295030823002e4ac8df4152a13f0920003640a84103edc4260932fe295030821409fa54091, 0x3b6936411c39ff3b56426c7e427c000151b207c2084c6e224cbf9801727746faae56c330528a77741c521a3dad676e411c39feb295a3a07ec9244f8001b21040f8156e21304997f14a81841180172bcc472133ea2455b2ae, 0x2712c26a09b16ca0a888d400007c208d96e21304997f14a818411805142e5009bd094bcf3ba7e3b682ab59da271350600001b21044997fabd594ed8a90003640f815082131b88932fe6005caae56c330528a777437c4fd5e, 0x2a1304997f14a29ddd37140c20900b4414083116482a7270d5a5027ecb05383f21c00000aa0137a601761389a8769415131408b241531386ad28141157a36c000411b207c0ab7109824cbf8a540c208c00b94026f6b58d2, 0x17b7cd8ee131265fc528a777479c38bbb3aa81841620053b3f681f13da805a21805142e4fc1bd0957997f5bbe282dc662b655c27c54a4347a3006a2001b6380741aa5053fea82b44e0fd84f80008344d482a21d00006c81f, 0x1727e0de9da505508accb54592f8c197c72d35956844524d8c600db000f0dc6253662300000d903e0542081431011404e0cc160f42c83a07c140ef86dc38caf5f6c2167b186b0645e57118c5c55d8bcecd07b10625c26371, 0x3e055b884c1265fc52a061046005cd6b1b12c04c8b2a28380000d903e105b884c1265fc52a061046005ca0137a4d8eda0049a36e6a1382655006d8000823640b81f098dc45e8932fe1c5dd8a5402d10d1b2e14ed7da7980, 0xd8c358322f2b88c62e2aec5e76683d88312edc4260932fe2950308243c601450b90957cc14ecfda0c76f309f1b6350e09fd4862446355eacab4c488001b21040f815098dc44997f3002e4700d25632c06a0d81a8000208d9, 0xaca27c0001f0823640a84c1265fc528a7774dc503082402d10c00b93b680126d652b237d699dd1248287520c45920a9c9c35913b5f926c1240006c81f0820540a18808a0270660b07a1641d03e0a077c36e1c657afb610b3, 0xd842cf630d60c8bcae2318b341eef9829d9fb42e2aec107880c43711261305e84a2fe600dea010e22945ca8a776818f69f11048784b89116a4c0a14d43b424aaf09f56c244000d903e104263711265fcc00b91a9578e0ad3, 0x13324a3c90812e0006c81516a4509a96627a360448ef1fa5784900002a07c6c06e8f22240004103e05c2a04cc6e4d72436f6c2425b16e41122231008800007c6c84102811404e0cc160f42c83a0a077c36af307d87195ebe, 0xcee9fa630e00006e86c81f0824d4b362465a86cd49c21bc352386772b33906d80002a1045d8dfa849dc6a0003740571208e32c86c4f8003743642081f02a4d4b362465a4f40091416a4c0a10929be6d05a0d733d4f6658aa, 0xc4b89f1562bc584d4b313d1b63bc550c61d43786a0e81c1208e68ec27047076c9b1b03a0000419be90e730ed00007c0a8011d8082604791363b00000198d05d062320b132e201851d8000209c5385202411c11d000020801, 0x2bd1e47e83e000054841070eb0a02c0580006e86c81f02a4d4b362465a004778aa11c31a600b51251e6888b6124000dd0d902a4d4b362465a25c4f8db1c03a0550ea2343786a48212e0006c9ba08207c0a89717e48996e24, 0x8a0270660b0280f4c40590758701f6be657b08281df167b186b0640dabcd795c4631716cd2ec0f77cc14883d9fb4048e3649c4f00093527a2fda4b2dc48220ad16657048884b6f514d89b088412e4d9000920b11a48a0b5, 0x930900d60e70da0000f9ba02a1071208e65a2ab1b9621464686f0e09c8190000d9082a29275400b2000dd0151b207c20e3726a1332415f18d8904732d15476d48114260a642c00008351288a000a0000dd0d902e1040f815, 0x4189025b05000007c6c84165aa271b935099920afabf4b2a506ed4049a160001ba1b21040f8151d58dc9a84cc9057c6362411ccb4550505a63615b0580b2190368bb14144c280001b207c20e3726a1332415f174cb63b927, 0x3743642081f02b8dc9a84cc9057f1232d1323f42c0d81362da8c0640001040fe371745788a4698e00802c0003743642081503f8dc9a84cc9057d5fa5965aa53122e3154238630ea0a0a894485857051d1d256a2649cba8a0, 0x9166d08187b000054660770ee0000f8ba384736458750006e86c84103e0543263726a1332415fc48cb46c09b16d462a219c26c9352f86d0ea1788d1425706f82f00065a6b0574800ea0000a8018d226c5b51898084c36800, 0x8a55804e0cc160f41b05e0b02803217516a27e630580003640f9ba02a1042f07565b8902c0bbc6e4d4266482be2806f8770c82fc91625c4f8ab15e2c0f697c51a4e3f3754951020405fa3c0640006e80fe24174cb4e299c, 0x1046c81f0138330581407a114c415665a1301f294c6e4d72415f4b2afcd303661787171d83634bfef1b1fbccbf75f6c2167b186b0500b1b24280003743642081f02a0fb1b935099920af814310afd2ce240eccb54a2e3, 0xb00006cdd51265fd009bd4bb512a9ad30dd426b54db5a298df90640003642087fa8028c2f00028e6f26a05800007c6c84107c050c42e308a55996e37c901314a1352be9655f9a6b061401d050000c481d598616a4f0603a, 0x27824cbf8a540c61c1b30bc38b8ec1b1a5ff78d8fde65fa0eb5f6c2167b186b6c914eee9b888244c2f438bbb3da8059734f300a505c9f837a5d82c05e514a26eab13c41714f89ad51019126d44aa6b4d25d097ecb48fb00e, 0x5e26b54405e0c920a720df0bc00020a4d49751c320001b207c0b93c1265fc528a7774805972066be1c5ddb4f3f0dc45ebfd700fd8fb63c6c603a4b02c0a4db6858dc0bc0006c84103e05c04e0cc160501e98808a5581f050, 0x7c6c84102a4f1b88932fe2950308244c6014a0b90bc1fc5184a0c95a86f85e0001040a81fa81450e089495c1900001f0823640a93c1265fc528a77741c5ddb713002e4fc0bd01382f0628a15ca253edd5627882e29f1, 0x3e36420809c1982c0a03d310114ab03e0a04f04997f14a818c383661787171d83634bfef1b1fbccbf41d6bed842cf630d6d92c45b888244c2f438bbb3da6014a0b94026f4bb05838290c2f2b628eaba6a55e5149352e858, 0x6e22f5450aebaac4f105c53e2bc4d6d0957b045fb9f66c788c0702cc78db64b0dc0c80000a8411b2ac4ee8d21265fd009f837a600662b628e2a66a24347aa2944a7dbaac4f105c53e26b544480ade71d5a502822af42f000, 0x7740dac1b0b6340e988e1cd7cbff615e3166c7f63582bcc3597eec90b07755885e0c81fc5184aad5754e0b13aa1882e2d9a4f47c5fbabda13408e18500003640a81f02e4f04997f14a29ddd20165c819af871776d3cfc180, 0xc41714309f15e2d8f1180eb881548205262aab5d002b036f9e3e4f04c6178005bb0b96158d2eeb076f17485800007c6c84107c11404e0cc160501e9882acb8c2813c6e224c5e9762fe600de87114a2e54a3bb40c29cf6987, 0xb7dc4d7205e00007c0b8d90a005022809c1982c1e988afa0f89e0932fe2950318706cc2f0e32bb3ebfed0071776dc45e8a77747544120168868d9735f69e6f403d880b0bf6f331fbc6c683c5832a4bab89dd539218d89c4b, 0x5dd6f832000616bb364dc55fac62f35c463f78d8d2eeb076fb89ae40c60006c8140a15f403ebed842cf630d607c11404e0cc160f4c413c1265fc52a0630e0d985e1cb40cad7f85e5d9b26e2afd63179ae231fbc6c6977583, 0x6cc2f0e32b5ff67c03ebed842cf630d6b4018c2c2fdbccc7ef1b1ab07c4d72064b88c631058817e48b12625c4f8ab15e2c0eadbdb0ee40ba425b10841101ddb590d2223d214058000634c9c400ee000b496873a1d4002f1, 0xc16050c403d08a0f82857d00fafb610b3d8c3582f32dc6f9202629426a57d2cabf34c0d985e1cb40cad7f8630b17555c0590280000b9ba0823640f809c1982c2281407a142be85e65a130c403e5298dc9ae482be9655f9a6, 0x5c14000724c277d98e2fdbc41140005c029adf566a3d45b035f0365f57782d71416f728c432b61b672bfaf763d84c1f5f65fbc9ef9f245e972c1f0005d3c4efa2dee4f6097683e001772eaddb5f40d80001f1b210404e0c]
private def c_0_5 : List Nat := [0x5a8bdcd957fb38bbd916040bc00190b1cc041400001f1b21042e014d6fab351ea2d81af81b2fabbc16ae5188c6e4d4266482becb41f59ec381402c2944b2afd71b1134d60c1f0005c695ece058001c902e0455ef5fd8d2ef, 0x565ca566a655374f01f000b616c96f2ddb0572d768500c80000f8d90821731b935099920afb2d5469bd6a2f73655fed82ef5bd6083180003e36420814d81af97d5cabbc1731b935099920afb2dd6f67b0e7240a184d51a6f, 0x65badf566135e9abaf12c25fab3532a9bbeca512cabfa861900031d63fab82f601d6618c006aed61ac82f00003e1046c814d47a8b606be06c6231b935099920afb2dd6fab02e2fabbd7282d03e0bccaece063c2619142245, 0xc9057d6a26f65aa8d9007bb38ba8d95b20f60019e87b0f6002ce5c75d4bcd7bd89e301ec0030e61e1df068770016c8d959c656c8120dcaafe1dd87078000bc57ce040ee002d52ea3656c03a80003e36420e3726a1332415f, 0x1b21040a6a3d45b035f0363118dc9a84cc9057d96eb7d580fae4ddd0c619151a6f5a81d78c0785d567195b20b941dc3dde3618bfaf303e0000535beac0c7c9c3dd7fbc7b66a52e6dbd7d36eaf90f60006c84103f8dc9a84c, 0xd6ea8d37ad40ea6c43b878bdcbf43fdfb5d46c9725b207c0000a6a3d45b035f0365fa572e02dd0f76d43f800b557556f07b000c339260db96bb03c00003e1046ceb7c6e4d4266482beb5137b2d546b3532a9ba8a1dc0001f, 0x57e190422c259a9954dd4307c0018eb1cc26210006c0d7c6235beacc3972c318640c8003606be311adf56075be6c7432045b96114002fdbed7ec31afcc381d40001f1b21041f014d47a8b606be06c6231b935099920afb2d, 0x65badf566aebc4b083aacd4caa6d4a25957f50c4880003e36420988c6e4d4266482becb75beace48212f12c20eab3532a9b5289655fd4308a0000f8411b38dc9a84cc9057d96814d6fab351ea2311b035f03607c1154a259, 0xd7c1170e0640c7772ede130b8beae3b2b122c92cd35b0d7ca566a6553624ade87508a0000f8d90838dc9a84cc9057d96a944b2afea18920001ac5bdb0b6567acfec0657afae3f18e281ac0001f1b2104c463726a1332415f, 0x7c208d907c11448e3726a1332415f65a0535beac5f6191612cd4caa6c490970000535beacbcec28326aeafd7897edfb2a2bf181d9a1220018e884c278619206400007c208d907d8dc9a84cc9057d96814d6fab0c46c0, 0x3656c2d9081187c62c109763bc802f097000c6d7bdc712e0002081f1b20fb1b935098cb40a6b7d5811448897db02a6c1ac25d419065a2508a0000f8d9083b631b935099920afb2d59a9954db0ab38ba865a8448aaca9e0a9, 0x17a0030682ebe3c903c2fdb976f4a98780003642081f12e0535be3726a1332415f08ab5137b2d547ab2e3d9c5d46cad859eb6418c408c3b042d4000d908207c0a6b7c6e4d4266482be1156a26f65aa8c05eac637a82e3aea, 0x2fe29503082300ba8d0db0b64b905a80003e3649e093d6e538bf8a540cdc441233300a8d16a9b08b2ec4b800c8a60422800029adc1f0450161dc4b9883622d43c30cbdcbf6fdafc607870278bd640baabf83e00162d725ae, 0x628c7185e050fe0018eb0ce4586192313c0a1fc0001f1b2c301f13c1260535b94e2fe295033711048ccc02a3017ab2f72fdbf6bf05ad9cd402f6c5e1c09ec0c31b2065778c3fd7fb95b657cae6be818c0001f1b24f1b8893, 0xc800017014d6fab2c1ac25d4c74426130c662360729d7d6c835dcb5c2bd2ee063000364175835d40535beac58579f516a30c8bec0ced819618c0003e029adf5600b34425c3182e0f1abb5131bd461fc170000ff8670fb25, 0x7c4f1b88932fe60052a061040b831a2d5361143aea2615a8ee3d9c122bad7506419659d0b2849640b8006b7d58623606be0c81d6f9b1d10984efb61cb96bf97a5bbbb81e17d0750001d6de878000364bf9805285d9134b9, 0xeb60d612ea1960670fe19638c970987800007c6ced86142a6ce13c5d4dc4498cb2fe114b398014aa6d422061048b50b4b20ea003516a305c0535beacbcec2b0fe1907dabaf13045f97ec31800638c970983e00007c6c814, 0x584179822fcb2dc82fdb1e5c780ad0db25e42341f00005c0535beacd45a8c064a30c61e17d858d8771f0fe195d5c4c1f5b2d5d7896105e608baf9071864ebeb8a61316eba6fa32164d710318001b3b63516a305c0535beac, 0x638bd70983e001b035f5ccd6fab35757e584b7ad085e0f0000208d903e17996e37c901314da8426a57d32a4559aaca9e05e00007c6c93c6e224cbf8452ce60052a9b5088184122d42d2c82f0005d58770f18807dababf5e2, 0xc86cad936541fc0031cc26bd6ee2fabeb6f57e0780003640f878278dc44997f08a60052a9b40c209168640c80000f8d9082cb71be48098a6c9a95f4cab344907800018c17014d81afae661ed6fab2e3d9cc320f81b078, 0xc3b8781f13c6e224cbf8a540c2080a6b74666015194e0a1ab35757ebc4bf390df0b42c40d0e02b38c88318000ee25c2800005c0535beac0c66236061ec3bafae603e6577242e59ee52c442f0640f1ababf6020a01fc3803e, 0xee0001761e6380535b83e0177330e850d5967195dc90b81c2c5eaf617c8f58e0de40bb57bdbd0e00000a03e0a1adc1b5ee617607068815db6f4380000280f8286b7016bf390dfbb6b63cc588106c5716e83600007c6c82e, 0x5dadc9e3711265fca718014aa8d0308246618f5131bd41a8ee3e1f5d4686d85b210383417b0b0c60000f8d907c4f1b88932fe29503082029add199805465380582ec3d730318705d4686d0db0b6430d6f0770c600390dbd, 0xd6e0f80582e05f7330f050d596843c5b0e4abab570700f00016f077bb976d7d0780003642081f029adc1f063c6e4d4266482beb5137b2d546140176a2637a8351dc7c3eba8d95b0b642070682f6160bc0001f1b20501f050, 0x1cdccc17800624c697960abb8bb0170005f5c52dc0b75d205000014d6e0f80582e36602c0001f1b21040a03e0a1adc0582ed5818d96e37c90131519352be9bd6a02fc3d8743c1b2b381c195eaeb937bac585c06c0b800014, 0x311c680385805e00004e0b05e012c46c35d5c4ed958506c0bc0071811abb81b00001382f066d736602f6b5ec05f672c181a6345eaf485c612bfebfdf8b447cd72d8205e0006ced601382f066d7366066e3814bb7774bd02e, 0x6be1ac00017dc818c0001769e160000d95281400004103f8dc1f000dae6ccc42570160bf8d5c8c3586f56064b8f6702c615584bab8986bb64ba5712ddbbc236e5af5b4384f03b24642c3976e20be8c117f5ed06c0000582f, 0x7e429e088a916a29c0001f45e2d40001f4a62a400078126211f90a5122ee900b2e0e018c38bbb0b02485609714e29c0001f4d429c0001f3ec25c0001f6e2248000d914e244000d92fe210000d92781e0000d940c1c000017, 0x6882d4fc1bd5f42f4220c472a350ca9710d01bc29c3a7ee254fd27a8e32086d86f0000547e8db00005db18d4000365568bd0001071b0b500007cf28a9000f75ef8a440edc0d29a377029000078126211008a565c24435863, 0x442656923951ce1bc000d914239c0001703e0386e80026a0f838bb914a805a23bb346cb83806b0c6160969bd0a41bc2abc11a88f06e06f0003640f9f41b80009a8a50c60f8388580e01ac293a0152ee5dd9f13a029d00b2e, 0x5db10f60006eb128f50006eb120f2000365b78ef000364848ed00007c910ec0001052c8ea00007d998e8000364b30e7000be89a98037a7e10092d0e22941f1760a0d102c0630d61c1970a7148898378dd088371cb23c, 0xc5841c319352123b47b0660ec9c8b7993216f811da1f87642c0003e17e3b1968f21eb89c80103c5853cc496820e18c849351de3f02e87e42e8d21b90b00007c2610900007f24107000107159030001071510000005db08fc, 0x9c43360bc801b63340013d17e08476001720e7b7f0e8126be9e45574f811b843e27e6f81c9bd6234881139a5281450910cd2904466ac172ea4a80001f6ec488000d95184680001708c1180003e17e3b1968f21eb89c80103, 0x73c1477f63519a4b1f38bd2344b8378005f4b6d5cd7625c000420934f89489512c000be96dab9acc4a80013d17e08476001720e7b7f0932542f5e3be78029f1293a6380ef5d99a57285bcc98cd19a002009c077aecce89d9, 0x6610dc888a61210ac530005f49f12955125c0005e91a79155c97708258000963e717a468970cd00095d926200de39c422bf00224c9e8bf1d01e0750ec0423b477b2d1e43d4440f61f81431390b0cc401c81032a98c318843, 0x7c9712e0007006237525c0000fb752580004213d17e084498e81da3d8778fc002e407607865a3c87ae2720040caa630c6210dcf6fe0a38d46685d0fdc505b8bd2344b1e455725cf81c9bd608cfccd29683125011a922, 0x8029f1d33e83804b1d990a3d241c5300020e18c1f0bf1d8424790767204d4768f61de3f1968f5c4e40081954c618c421b9edfc1471a85d174f1df3a7c4a4e99f412a802700973bd258ecd980f334a4ae0e39458864e20907, 0x77668d970700d618c2c12d3f06f57d0441b8e591e22132b4b6923955164a8002576498807388457e0044993d17e3a03c0ea1d8084768ef65a3c87a8881ec3f0286272161f88039020655318631086e7828efec6a334533e7, 0xbe8c86e232614c4d4c01bd3f08049687114a2d41f050688161ddbb90d61c048b2e12429c520803e268d133ba39079c950d42563742a8f321431029c1c6dcfdc0d82b4f53c03780002e07f1192b0004d41f07177229500b44, 0x20e0012bb24c41c505b9353006f4fc20125a1c4528b507c141a2058776ee435870122cb8490a7148200f89a344cee8951c83ce350958dd0aa3cc850c40a7071b73f70360ad3d4f014c002bfa576498817af1416ebeaf686f, 0x65a3c87a8881ec3f0286272161f82e90072040caa630c6210dcf051dfd8d466907790fa13e046e10fcdf03937ac500d29683128d59812286e034888908560340001501a034000ec0f02f5f3c014f8e98e012c766428f4907, 0xdae6cc06804196ba9ab5830ea01000036dae6cd2bafbd8602c17dc7c2abab89eac0c96c9617180b6beb8a5de16ebd574e13c0ec9177aedc41862bf86f6097d190dc464c2987388457e0044993d17e3a03c0ea1d8084768ef, 0x2acb49e8bf043bd9d666e0de4dc92155a8d23c5c06f0006e80ae2465b1b45c0da13bc2e8d47f1401bc0001502e6eb1232d27a2fc10ef67599b8009a932c378231372485567406400004e61c6d13a118005c14f003400036, 0x5d832c000cabfd8258f1ff196002d25cfba76a16f0a6000a292706f120001fe00da841bc00017374054a10c6564f4c5f80171ad2449b6f27a087288e2deceb33713bc48cb4d38640de7d423137248556a348f17019000017, 0x2a4d8101081362da8c5443fa620830988d441c00356dc2029570901969209d72919a000c425719432c66de762477f0fb1c6177fc658001944cd95328c237fb44b1dc3f876cc30d19a0030d5cfc3629b958cb61ac43045d2, 0x745630e61fb97cadaf2f15d977010000e344b096000c37868955c8258bb0975cb2580017631023f82c97000c19cad76dcc258002e78a6e56bb2efdd25dac430592a0006e996e242846a4cb0de55c70944ce4a287e491000, 0x2acb4d60ae9261b400017374055ab14218c005c6b2d7f98904993d17e0877b3accdc0359ea760411a436908136622601063eb289399378da080001ba02b60d8914218d8919682020e008d499696a8b9191884194609112c, 0x6de4f410e511c5bd9d666e276cb5fe00dd10ac8631426ac1906698867a95d588e1040c48d78b23201b49603a2b18730fdcbe56d7978aecbb8080001ba02a4206332d7f989006aae1f02424986d3855e0379a047b1fc36800, 0x9c2680939d6da2ae0a38cc97066a498991a40e865a48275ca41d0003740571232d67a35d5b21c9174605b03a000621ab00a1c2c489603a2b18730fdcbe56d7978aecbb8028002455094fc3200002e055e980171a2fda4893, 0x31095d410aa3529f437ab828e33036b3d56c0084dcc020e3489c472004000c43561969209d7290da000dd01702ba21e9893002e349e8bf04238b7b3accdc035a4b6fca24ed96bfc040190051884aed5b1253f5042a8d4a7d, 0xdeceb33713bc49a2196bfca26830500de4ae0359ea329801b85a1362db4454486f5703324119a98e4e08e4e60de000dd01702ba21e9893002e349e8bf04238b7b3accdc035a4b6fca24ed96bfc0401900503a47b890fa930, 0x33e80a4303a0004dc921559d00e8001ba02a05f443d3126005c693d17e084716f67599b806b496df9449db2d7f8080326243100281d1304867d51e8020de1b55c0900040000b9ba02af4c5f80171ad2449b6f27a087288e2, 0x65aff01006400469c1d0aa3521189b9242ab23ea30b80040000a8173758909e8bf043bd9d666e0021be709303ea118230003740571232d3c923c5c09de161bc001ba02a24c00b8d65a1931253f2607d43a5131bc2801d4c3, 0xd2a5980782069a2ff1b0066e22e40100002a05c64e8cce992c68e951dc4a08ae64ccb99b33e6824193727650226deb48e5117fbd31b15000cdc49882000005c0abd31c5a200089327a2fdc6b496de08728ef67599b80693b, 0x6ada8b51ea4b31a9a51b17b07a81940cac20c703780002a4d4f51eec6c019b884c14a4b4f088213afec07bfc1712f03200050885a8f8460008581003a000a10b3cb5040002e080f01e0032299101e0000b81500432468e8c, 0xc6c018260a56be1c5b00ad42436b5107441c7ead20b4ad21bd57dd20e8002d3b569d969185ea3d49662c76a662f28c5a00002a05c9a9ea3dc60032137c6c018260a56be1c5b00ad42436aee5cf3f81beb4da7ba4abc3a000, 0x1ea3b8b5dc06a3259604db891be0ac62da60c042d4c19600344ca30196916f5a831c439b48c9000d5b511353d47bb1b006098294969e10e888aef5dc41d3b2d22edd461bf063135d97143a00002a05c9a9ea3dc60032137, 0x1be03d9604d8df05769830a980d419a8d8c57484310c14c0d4005deb880d442c6206a0000a81726a7a8f763600cdc4260a525a784413fb300ff292b5f15a7e1b00446c66f77234055a80dfb82c6db88c6219501c1c5090df, 0x6e24b4f0e2382238df90c46dc655fe08213afec5c51ad441d065835d1328c060a631c439b48350000540b9353d47bb1b0066e21305292d3c2209fd9807f9495af9f86c0111b19bddc8d01568ad406fdc1662318803838a12, 0xc84df5100f3ea858475632840d506aaea4aa28575691461d19604d8ed05c19833001a265180c14c638873690e80000a81726a7a8f71800c84df1b006098295af8716c02b5090daac67e02236337bb91a02ad406fdc1636d, 0x6be1c5b00ad424369fe3fbdb09f52b8fb1634946621e3f32a6a91c106a0000b8150044d4f51eec6c295af8ad3f0d802236337bb900334055a80dfb82c6da131b892d3c388c6219501c1c5091807f83684109d7f62e28d0df, 0x2e054011801544d4f52840e27e0f763600c131b88a525a785b0044c46311b700e6be2b5090df01ecb02681bac650a37c1506006c001308df0540d81b00005c0a80226a7a8f71800c84dc5c63600cdc4260a525a7844109d, 0x3d47bb1b006098d7c56bb87741c5dd9fe688600321377f8d81090da6e27844109d7f62e28d6a23f06f77234055a111cab63c46038caa03180310293f77ae0b1b6833a3ea101a81b0e82c51128ea4a0cc005debb832458800, 0x1547bb1b006098295af8716c02b5093fc1b4dc4969e1104275fd8b8a3437c078b1dc2020831dbb072858913048cbb2375b5bbeb805880002a4d4f51eec6c0192b8fb3832a45880028e528a65de0e80000a8170044d45292d, 0x6c0d01b21f4478f2c613ba0e2eeddc1f63e4fa1d04117ec7f9cb195690d11093fc1b4dc44109d7f62e28d0df0c84dc078953f55a43a47516354864a8b5d977b04af1162002efddd5163240001702a008c01353d4a11ab035, 0x684505a41fe72c1909b8b86e22084e9f87f8fec535cfe5649858d251926b56ea4f5d969f0498f5e33d45880002a05c0118026a7a942356d13a8a5180c14dcaee7da406a6f4198553dd8d8030a56be2b4266e4684504969e1, 0x14ad7c38b6015a849dd5a7b6a49542c6e260508658cb000e8e7056323232c0001502e008c01353d4a13514a301969344b5606a0ccf763600c1305292d3c26f5b06e46bed002ab643e88f1e58ad7741c5ddbb83ec7c9f43f6, 0x66154f763600c295af8ad099b91a114125a785b03406c87d11e3cb184ee1dd0717767f9cb195424ff06d371104275fd8b8a3437c32137d4403e5180cb482c465f18142886928b100005c0a9801544d4f52843dd8d80304c, 0x26a7a8f763600c1305292d3c26f5b06e46bed002ab643e88f1e58ad684505dc3ba0e2eecff3963001905c371104275fe3fb5080d458b2ca6063f0fda721b6938c05b5ba326e95254420d40001502e0d40118026a7a9421bd, 0xb4905427028a6063ed3dc5162b76e782800005c9a9ea3dd8d852b5f15ad802939f300ff0033710984b4f08827f7b91a000f65809e9841531e1230fda716e436d20b1b9f7496e8cb0002878a525e308785880002a05c19802, 0x26a0cc2a9ea3dd8d8030a56be2b4266e4684504969e16c0d01b21f4478f2c61071774eeddc1f63e4e81fb1fe72c655091807f8369b888213afec5c51a1be1909bea201e0d68f9f542c23ab1d4b28432e51c6e019b66a505f, 0x5bd4c2f004e49e73c7cd699ea1d024c170660000a81726a7a8f763600c13052b5f15aee838bbb770748deb60dc8d00969e13ec7c9f436e7407d11e3f64254686fa465bb58ee914221f4c27704e0c30541980002e054011bd, 0xb6a43e9832c0925c97d5dd8eb76c7c84e00173aef2de0920010f28aa4a0d40001502f690de93514ad80f51eec6c0182635f15aee838bbb771b91a012d3c27d8f93e86dce80fa23c822fd90951a1be29ae792606769eda90f, 0x3d47bb1b00668015c38b60098d7c56bba776ee0969e13ec7c9b71bd3e88f1091807f8dc4413fba3437c07da41180cc1a84ee3028510d250660000b9353d47bb1b006098294969e16e2209fd9807f80d6d2195dc8d0007da7, 0x44d4f51eec6c018260a525a785b88827f6601fe09d170118321376be1c5b00ad424368fc1bd777b91a03b87747d8fa0443e4fda08a3c740fa0090e4714f2029195346ff8143cb72430819b680660000a8170044d452ee4, 0x2c428c251478d559c6fabba700cc000170044d4389ea3dd8d80304c776295af8ad7704b419b6368e0d4141a30500000b9350e27a8f763600c131dd8a5dc8d01af8ad770ee8969e16c0315a2253253045a39f606a0000b815, 0xb49c602da0e5bb322ef9710d05c0533690723ea1884e00005c9a8713d47bb1b006098eec52b5f15aee8db9b8c3e1180001702a0089a9ea3dc4df1b0066e21305292d3c22090108e7f6d7c38b6015a84807ed841a95d2a4c8, 0x18080db04113ec038293d7478f2823623188fdc163e7dfee54caea242415d5486fb48138e95b591c125086420c93206fc6a8f4cb251d282c76ad34ea5d4e15c00210c853228b14b28e526ee86400187ed3a7509c15c00195, 0xdc20208426b9421a00001726a1c4f51eec6c018263bb14ad7c56bb87744b41a9a323615556c067f815c2b80002e0549a9ea3dd8d803371098294969e1104fed0100f26f2f1af8ad770ee838bbb06a68cff6e468046c2aaad, 0x6e21305292d3c2209016a27f7b91a000f1624d127b6819773c8806f998334006a3b8432c0001726a7a8f763600c13052b5f0e2d8056a124ae9515dd671620000a9353d47bb1b00667a42135ca11420000a9353d47bb1b006, 0x774d8038bbb771b91a01e13ecf08f91eb478112088e418a68de5b71104fed0100f26e6ee03bfc9781186138a32a865d03f64253203a516a703241a1ad19a5c9465de06e2c0580008412541b83700005c9a9ea3dc4df1b006, 0x5c9a8a5dc87a8f763600cd01af8adbb60dc4a8da00005c9a8a5dc87a8f763600cd0066ddb49e256548d100005c9a8a5dc87a8f763600cd00fda0f9531ac4aaa7b9f87c378cd00005c9a92d3d47bb1b006098295af8ad, 0x740149cfa196ad1a8342574a83f4508b00d3775108cd0d00000b8ca26a4b4f51eec6c018260a56be2b5dd3600e2eeddc6e4680784fb3c23e47ad1e044346f2c2338a32ae802939f7ec34686a211b576c34af4bbd8497a869, 0x14ad7c38b6015a84b708084d7286af0d80d20000b81526a7a8f763600c297724a50aed09af8ad098ee9dc12d6c01c5ddb403c2d90fb3c2376504f91eb478112088e418a68de58c26e2209fda0201e4de03bfc978d21c5195, 0x770d00969e13ec7c9d005273ed0a088e418a7adab6a23f72a44a8cbb9fa9037ea6c3f28cefb1de5f8006880002e4d452ee43d47bb1b006680131af8ad77176d070953376924a86f54f87c6680002e0549a9ea3dd8d80304c, 0x8e72a43a0d2ace3440001702a4d4f51ee4a895f1b006098295af8ad7741c5ddbb8dc8d09a036025a785b21f682239062a197ec2847e8d1bbb76d27895952284000171944d4f51eec6c295af8ad6c01c77236400c131dd3bb, 0x15aee038bbb775b91a13406c04b4f0b643ed044720c5346d21e10443e47ad1e38a6dce809bb7110480b513fb01e28468895bb832ee7dbd19e1bc58e1fa74bf581dfb1420000b81526a7a8f763600c13052b5f0e2d8056a12, 0x3dd8d80304c14ad7c56bba6c01c5ddbb8dc8d00f0ca50aed90fb3c23e47ad1e044685044720c5346f2db88827f68080793737701dfe4bc08c504613a00a4e7c66a213f62845080002e4d4f51eec6c01a52a544ae13052b5f, 0x740fd9ab2120d0508348a19902c03a516a70324d6834162a30b95db06f7787d06800005c9a9ea3dd8d80304c14ad7c56bba35a4ddb892d3c2209016a27f6ee0078b126893db40cbb9e2bc37c949987c05880002e4d4969ea, 0x2e576c1bdde1f40dc0001502e0089a92d3d47bb1b006098295af8ad774d8038bbb771b91a01e16e22090b08e3eb294198576c87d9e11f23d68f022342822390629a3796fed0100f26e6ee03bfc978118a08c2690e28caa19, 0x771b91a01e13ecf08f91eb478112088e418a68de5b71104fec079bb80eff25e046184e28caa19740fdb512129901d28a0c935a0d01bd6726893db40cbb9e2bc37c949987c01a00002e4d452ee43d47bb1b006680d7c56a8c, 0x6615db23423ec7ca08bc23d6e81b70e43761111e05218b01ca0b8a73e68dfe3487972f0610460d037e351420d295d47a134a87741a0cd4427ec68d6712a33eee03300005c9a92d3d47bb1b006098295af8ad774d8038bbb, 0x6be7a8f763600c13056bb80e2eec1a9a301c14de184225a785b00527ae8f1c4c1168e84898145ac60d00001702a0089a9ea3dd8d80304c14a4b4f0b71104859ab08e3eafec38bbbdc8d01afb6015a849dc3ba01f29501137, 0x6be7a8f763600c13056bb80e2eec1a9a301c14de184225a785b00527ae8f1c499537ae8015be7dc8d01b8e2382238c2abf73f0601fe5a448f6a2da98e50da259601bb5951abe27a0ae001421aa3576d41b80002ed8c9a8a5, 0x6f29498057d47c303780c4d387ed3dc5946a193fb2c03723abbc6fa8cabc3427a48f4dc2b80002fb649a8713d47bb1b006098eec52ee4680d7c56bb8774d82765a400675751b5e03840a0ec1b0e41a0000170044d5b18a5, 0x15aee8929b8c3e1a40001702a0089a9ea3dd8d80304c14ad7c38b6015a848aa9376acd8ddc3bb06a68c07053786108969e10a4f5d1e38932a6f5d002b7cfb91a0371c467e208e3c0aafdc14033d44601fe0827f6ee8078aa, 0xad0340675dd0e8001d00723f88fe5c50415eaa6e907400177aee2500e40009a9ea3dd8d8034ac47a07aef5dc4a00780001726a1c5d01ea3dd8d8030a5dc8d800f23f8634101c01e00005c9a8713d47bb1b006098eec52b5f, 0x3c220aaf9f52612d5af8716c02b50923dad051c0f07403c0010f27d9701d00001702b57ea313525a7a9569eec6c018260a53c28f1e535f6c02b5dd071776ee3723403ec03829371c468480f07447a332b401e00157ea3074, 0x1814080f0740e48ff6cd040710a8195370067c51f6a3b840780001726a7a8f763600c13052b5f15aee9b0071776ee37234025a784fb00e6e388eb407495920686874000340675dd0e80000b9353d47bb1b0066e21305292d, 0x1c149eba3c7947f86037110557c981f596aa100f1aa3576d40f00002e0549a9ea3dd8d803371098294969e110557cfa93096a2a9425466be2b5dc3ba0e2eec8dee468015556a036c1044fb00e0a4f5dd03f7058f9db69fe, 0x6c02b5dd3bb771b91a01f601c149d0074e301c97d1fcba4a3557d161600015727dda22bc000066e2208fa8a11420023f4a53322840001726a4b4f51eec6c018260a56be2b5dc3ba0e2eec8d85555a78772340406d82089f6, 0x55a80e089f6c46038293d7478f28623a07ee0b1f3b6ddfe7f8600824244dcaad461701a40f0c62842865aa8406f294578740e48ff6cc8e5520e2d38b085400c1901e00005c9a92d3d4ab4f763600c130529e1478f2838b5f, 0x770eec1a9a301c14de18420a4f5d1e38932a6f5d002b7ce155fbea23f1b935186f01987ed3ca3072a199601b8540780e27ab581c80001702ba889a9ea3dd8d80304c6e2294969e16be2b5dd3600e2eeddc6e468068c8d855, 0xc470471e0557eed1c2b8690e569123da8b6a63943689db22de4732c036aa6d601e4f57096e9a8ba5c500d80002e0541400226a7a8f7137c6c018c00337f8dc4260a525a784413fb01ed7c38b6015a848aa83496a2aa52b63, 0x50c7df52ea7946cb08946f0ae0000b8150500089a9ea3dc4df1b0063000cdfe371098294969e1104fec07b5f0e2d8056a122aa0d25a8aa94aee9ddbb86c60d4d180e0a6f0cfc037084149eba3c712654deba0056f9f72340, 0x6c6295af9ea3dd8d80304c15aee038bbb06a68c07053786108969e16c0149eba3c712657723406e388cfc411c7806db482826e60019bfc104fec07a122aa0d25a8aa94a6f5d002b7cedb42abf768fa8834872b4891edacc5, 0xa4f5d1e38932bb91a0371c467e208e3c6d2601fe0827f603e5ab5637ae8015be76da38c2abf742569123da8b6b31543069d1328c3946f40bc6d8cd8f61cc53040690000546f911af81c80032c2251bc3480002a05c01135, 0xc78155fb828067a88c03fc104fed093ba01e4dcaa83496a2a81bca5036da42b869d47c303780c3ef87ed3ca398aa199624791d1bc3401b00005c9ab6314ad7cf51eec6c018260ad7701c5dd83534603829bc30844b4f0b60, 0x42403c558c61e72d689cec26037c269df8f50699ead307164aaf54b4dc0d00001702ad58011356c6295af9ea3dd8d80304c15aee038bbb06a68c07053786108969e16c0149eba3c712654deba0056f9f723406e388cfc411, 0x7ef87c34718e29b72e928d55f45aa11fc0ae0000b815658008deb6326a295af9ea3dd8d80304c15aee038bbb06a68c07053786109b00527400adf3bf74ead58969e17ae8f1c4995dc8d01b8e233f10471e055300ff0413fb, 0xb73751f2dd4d354a565df19c254d74649c87c6d608ad124ab95e0962019c0035eb30bb83480002e4d4f51eec6c0182637114a4b4f0b5f15aee9b0071776ee37234023615556a038227db1180e0a4f5d1e3ca1892385bba0, 0x15aee9b0071776ee37234034646c2aaad407044fb62301c149eba3c794311fb82c7cedb4ff0c050db664705755219e765a400675585ea3b30073061020f306c0180002e2dc034a5098038d191b3fc91f8c5a8e29b7033869, 0x25aee1dd9a377446c2aaad3c3b91a02038227d8070527ae8f1e53f7058f9cff0c07f8dc4413fb1432d660a8406e2bdab4a500769eda81c48f3b2d22296176622d60c0f200c0001726a7a8f763600d2942637114a4b4f0b5f, 0x771b91a01a323615556a038227db1180e0a4f5d1e3ca189bfdfb82c3fce54ca8c0b4f6d554c6c16872437864b89739962debbd7445783983b5383001c0000540b80226a7a8f763600c13052b5f0e2d8056a1218c03ca146a, 0x98294969e1104fedaf8716c02b50914201e80a60bfcdb0ab906a571fa95368cc85142b851ca90720000a8170044d4f51eec6c018260a525a785b888201efedfe01e6be1c5b00ad42450b510034053050b1f5978319dd3bb, 0x6be1c5b00ad42431807b7125a784413fb7f8078a146ad44ee9ddbb8dc8d00d191b0aaab501c113ed88c070527ae8f1e50c47ee0b1f39fe180e5401a029832f10b01c0721393a86fc3e00c0001702a0089a9ea3dd8d803371, 0x7ae8f1c499537ae8015be7dc8d01b8e233f10471e0557ee0a019ea2300ff0413fb424ee807ea3e181bc0661fb4f28d3ab2c0692949846a96a37c1ba868d81a123dac4f47c401d060060000a8170044d4f51eec6c018260a5, 0xc78e80159bd0aa0a0199807f8209fda1201e2a8630f31192d689da7b6ada4980df2d54899604d8f50695482310b5300e00002e0540db560044d5b18a56be7a8f763600c13056bb80e2eec1a9a301c14de184225a785b0052, 0x3d41857f180b7b738a2dd5dd74b0531003c001ab71b658c6744d8f61ac530401e00005c0a803b4806c011356c6295af9ea3dd8d80304c15aee038bbb06a68c07053786108969e16c0149eba3c712657723406e388cfc411, 0x3d47bb1b006098eec52b5f15aee0f89bd6c60d4d180e0a6f0c213600a4e8015be77ee9e9dd003b487480d92d3c2f5d1e38932bb91a0371c467e208e3c0aa0a0199807f8209fda1201f1aa60cb51be80a52a47b6aa185bc6c]
private def c_0_6 : List Nat := [0xb9e87b8c05b0460000b8150044d4f51eec6c018260a56be2b5dd071776ee001da43a4d8c1a9a301c14de184225a785b00527ae8f1c49bd7400adf3bf7822d1d0927a3e2078981458ff3846f81e00005c0ab56e360089a871, 0x7ae8f1c4995dc8d01b8e233f10471e1bd0aafdda3828066601fe0827f68480793028b295014bc08c9a411aa991c0b01a32cc2d1e8128df85544c1802300148ad5a860680002fc1d04b6a26696a058002d25a7b8a5916ecc8, 0xb516d69ba8616f1b2d632cd13cac12dc5bad76188714c17826e7aed03c0016eaaf4ff73e8b71443dc601280002e0540f00226a7a8f763600c13052b5f15aee838bbb77000ed21d2036d8c1a9a301c14de184225a785b0052, 0x2a00ed201b6ac0089ab6314ad7cf51eec6c018260ad7701c5dd83534603829bc30844b4f0b600a4f5d1e38932a6f5d002b7cfb91a0371c467e208e3c0aafdc14033300ff0413fb42403c0f0238d53065a8df22080a52a47, 0xc6c018260a56be2b5dc0717760d4d185501c14de1bba25ad1c94828067a88fc1807f8dc4f08827f6d81096e401e06c0181c03d37502ca365985154838b4f0aa2404d11608ca14b550c0cad6003000f0e9bd1306408c00017, 0x25044723a00a4ff8c03fc6e2209fd80f96a03a5281b50a309cfea206291a15439b49c303780c91b87e51aa710acb013d5a038001ab5a8b6a91a765a43bec319ed82b24c740d8004044de6080e00005c011bd26ad8cf51ee, 0xdc8d01af8ad770eeb95b10c17825871053ab2201180002e4d4389ea3dd8d80304c776295af8ad91b1ac9301e00005cfc13514ad80221ea3dd8d80304c25a784deee46bed00fa23c15aee038bbb79068de5bba3ec7c9f43f6, 0x308debe826a7a8c03fc03ca9f9582304b28ed5a054f2c4ead6096300780001726a7a8f763614ad7c56b600e2e802939f300ff0033710984b4f08827f603d9655ab3209c2443904a0000b9350e27a8f763600c131dd8a5, 0x6807d11e3b879068de583703969c37ea26ac7d8f93f67d0049c5195822391d00527fc155a400e94a06d4281e14c2d061212046cb012a04e238582348c3e208c0001515528ed5c6e40a7c13c91115f71824d0d560bea86023, 0x3e4fa1fb012822391d00527fc03a5281b50ad581188785412012d80643656c9b2a046001880bc04a0000b8150044d4079ea3dd8d803371098294969e1104fecc03fc0500cc1000396a2a9af8ad7741c5dd9f86c0110deee4, 0x5c9a9ea3dd8d80304c14ad7c56bb877528e82a053e009c0001702a0089a80f3d47bb1b0066e21305292d3c2209fd9807f80a0198200072d45535f15aee838bbb3f0d80221bddc8d00fa23c770f20d1bcb06e072d39f6, 0x37bb91a01f4478ee1e41a37960dc0e5a70de7d8f93e87ec04a088e4740149ff00e94a06d428c26ada8811d3604ecb015e1404a1ff05e09bfc414eab3d91160d8b823000d5815d83624c5d89e0a056003503281958419202b, 0x4e0000bb5626a1c4f51eec6c018263bb14bb91a035f15aee1dd0250ff82f04dfe20a7559ec88b06c5c1280002e0540113501e7a8f763600cdc4260a525a784413fb300ff01403304000e5a8aa6be2b5dd0717767e1b0044, 0x3d60c1600e00005c9a8a56bed80296e43d47bb1b006680dc456b1262e77a4450020a3570582c00005dab1353d47bb1b0066e21305292d3c220b723406be2b7503283cdb84655fdc2122813a234546184e4ca04e00322973, 0x7f6601fe02806608001844dc8d00fa23c79068c2ab487747d8f93e87ec049e5c111c8e80293fe184e28cab6e6ada89094b51540dc074a5036a140e5a70de08c6fc6a8dccb012a0405731092c8d9187c70b2a7e574c0bd827, 0x2307a368b6a5ac0f00002ed589a8713d47bb1b006098eec52b5f15aee1dd1d22313b2d25a803677ec133d63b6480e0000dec330f81b00005c0a80226a7a8f763600c13052b5f15aee038bbb37a7e1b000f6e24b4f0882, 0x5c0a80e0044d4f51eec6c6f4fc0a56c003c033710984b4f08827f6601fe028066080018446be2b5dd071776ee3723403ec7c9f43f60247d11e3c8346f2e088e4740149ff0c2714655b76a215548c0f0b42d63ddb4023, 0xe2018263bbdc8d01dc3ba3aa0952f317abb1f3930d5c1609c0001726a7a8f763600c13052b5f15aee1dd071776755b0052c154013302504a0000b9353d47bb1b006098295af8ad770ee838bbb3abb91a0488e4c35705825, 0x7f80a019820006111dd3bb771b91a01f63e4fa1fb0123e88f1e41a3797044723a00a4ff86136e6ada899602394a8089bcbc08d23553e1f0de09f04e0861a81388e169187c41380002e4d4f51eec6c295af8ad6c0149cfb56, 0x2e4d452ee43d47bb1b006681825896080583d2d458f61c0b00001726a7a8f763614ad7c56b600a4e7c034a54bd5764f8d50580000b80226a7a8f763600c13052b5f0e2d8056a1201c508981bd3f003db892d3c2209fd980, 0x946032d202c3aa0c2528254bd37b9347cc163541280002e0549a9ea3dd8d80304c14ad7c56bb87741c5dd9d56c0848a1130184654debe8740601b892d3c220b723401543d00f5a854fcae8fa6640537a75563a9ab0c18000, 0xba1c501100002e0089a9ea3dd8d80304c14ad7c38b6015a848071422606f4fc00f6e24b4f08827f6601fe02806608001844774eeddc6e46807d8f93e87ec048fa23c79068de5c111c8e80293fe184e7dc536e6ada8813e89, 0xe6008c0001726a7a8f763637a7e052b600880182635f15aee838bbb771b91a012d3c27d8f93e87ec048fa23c79068de5c111c8e80293fe184e7dc51956e2209fd80fb4807a52c2a4044dc11024d1369cb5ccc0577096edd2, 0xcdc4260a525a784413fb300ff014033040d7c56bb80e2eecde9f86c000c226e46807d11e3c8346155a400e0380976c9307747d8f93e87ec049e5c111c8e80293fe184e28cab56d441bc0601bb4f28f0616b658999b4023, 0x6be2b5dc3ba6c003f51028066081ab0033ec7d0221f27ed0451e3a07d00487238a790148ca9a37fc155e58c26900389801c04bb66a505f0441bc06023b4f28d894ec2d760c0f368d40ca13680300005c0113501e7a8f7636, 0x4141b59e8b31c3b19890d6e3e0380e0030000730fda7618bf6fdde65c8c76c901c001c8c0e31cb2407000724e436a00e000d9d73f666ca01c0000b8023f06f49a9ea300ff0f763600cdc4260a525a784413fb0e2eef72340, 0xca3fa170240012e0b10a328f2d68b2823bb452a01fd0460013ea8996a4c0a15135a74f688a0004400187b17d12080002a608e8de5e01e00000cc42570044d4f51807f87bb1b0066e21305292d3c2209fd80f6ac02b5f6c2, 0xc6c018260a56be1c5b00ad424dc4969e1104fecc03fc0740281158340200dab1bddc8d030660b616c458cb1ac3987ae25995fabc6fddc0bcd7158eb1f62764af1d7f5c817d6fdb5b2ab7aea4d82c45b61cc370d41f5b1e23, 0xc1305292d3c2dc4413fb300ff01d00303c02905188b069201102200005c0a80226a03cf51eec6c018260a525a785b88827f6601fe03a00760c103566be1c5b00ad424028088220462510e0240440000b80226a03cf51ee, 0x83ad8c4300200005ee21353d47bb1b006098295af8ad7701c5dda0168868cfc1bddc8d01dd12d3c2dc5b00233ec7d0221f27ec8f02abe8024f2e9814154e048000175e2d8f1188620918e0d8620460000113501e7a8f7636, 0x6bf8d8568066e2130f0bba770d01dd8827f6601fe1bd074d5801a01688078c400ad7c82836ec267a95c708b3041b1b050d6e34512cc71f6240470e61e3aa08b05b2b5fa23906b19b337998eb1fb255fce905f0248e04f1f4, 0x8010001b306c010016d60160bc3aebfd5960d616c10062cee3e15d8a0506b5b7bb777764b091ccbd2fd5b8bc9819822e22f5866c52fee30b9744a36b58c98020001b20640180002e0540113525a03cf507114a7b9b06e4, 0xd7c65360012028000020e5b0a04800004db095c095c70284d4c020125a2941f1760941400cb440e0cb8538a444c87a5b004000365450190000136c0e7108afd5c0930f03a9968590a005000004db095c05afbe34048006d7, 0x25a2941f14e032d103832e14e291198220460006c9a10440006caa30320000200b0297230de1ab38bab0ad7db3b6c8097185bbab17d5dfb962342d5a1b04bb440b0ec277d990afebdab91825efc40c4192602024002ce2ea, 0x480000a0140000500a0000280936a814001b635e024001b635d81400167005e1ac36050090230138330583d61bcb3040120000135b85ebce08c738845a824c3c02465a6c80c823000105378240000102f5e7d6e4d4c0201, 0x9c14f8db025001b8f12025a7ab41698d85329f813d023c67b23e827001b8f120d73731f68988e04e000cb1145214f56806e5a72cd19230a680940004148a090000140480500060ac1182ef35ecda85e8f9d7fdb3b696fedc, 0x1049b82c0001050102700005d6981600204d99ee427a2ff7b3accdc09d682a253f5cc098000820ac158003b6a894fa6ba960ac000d95080a0001ba1b21040f81565b8931be48098a109a95f48aac8128273b69ad4c9bf, 0x109a83e14a1ac3885816a245090a7402cb896b441495ac12ab104f444158270000544d82b00007e58027000054690250001054802400039c422b21261e01232d1e4094142a253e6d0158139be450cb28304e0b25a013, 0x600c4190335620d01102b8fa71e8703593436c1b0370480000fcb106e0000a8fb06c000820a96dce806a83500005517034000054630330001054853d5a61b9684b34648c29a0320001052a03100010521830000104e082f, 0x402cb896b4414885835858424eecc05820b60916986e5a00891923043b4d29c2b056f0446e897048002ce01326a0f853a0114acb896b441481c10b18005059c12071772eec118b5122ee8ea86b0b084831809c178301382f, 0x424858122a253e09e69898058556a32832b2b4cee8300655ad1922c4e12f9fb17b12ed1c120001b20e8190000829dc13800008652ce023013833059f3c2602f0ab13c40c12f9e000264d41f0717722d45289177479c380a7, 0x29c06519822032002ef5df5e209c00004b3808c04e0bc186535e8125d402f0ae080295fd3d9536267cc2daf7bbf8830c600b0584d822debe604c9a98037a8049687114a2d41f167050d102c3bb7721ac3809165c29c523ba, 0x580038c05b5f57784685ab040a0000045e6baef3824000012d95b0afa026c2e0bb10c6861de704400002012b3865011809c1982c1231a0ad79c138131958017a81900004c0c8130004d41f0a74022959712d68829038180, 0x6d40e00008427a2fc108ec002e40498e81da3d8778fc0f0cb4790f5c4e40081954c618c421b9edfc1471aaea7902f41abc77ce9f01badb5675c41b8007aefd104837000365438350003654d83200010532830000c11835ed, 0x27a2fc108ec002e409a8931d03b47b0ef1f81e1968f21eb89c801032a98c31884373dbf828e35608ba9ceb930700e4c98a8742cdd05be817a0d5e3be7348ecd6dbf44b64faaa4413b4a3ca1ad5a200e00001f2420e40001f, 0x17e084499351d03bc7e05d0fd79c3c32d0643c8760e759a0c0b41890730dcac9754640e8cf02b4600f42141308c31e5cd3433ab4273842000054590460001050404200007e3c83d0001050003a0005a0c4c378728c81c800, 0x26bc234f90f81240064523c108006452f00e40000417e4f4109351263a0768f61de3f000b901d81e1968f21eb89c801032a98c31884373c1743f5e706439d668300700e421048070002e08480900032297d0900000213d, 0xc6210dcf6fe0a38d6f383206155027050a5732cce85607467815c850ae0000a89a0ac000209320a0000209fd09c000025e71261e1968321e40c00083908412024d540f836c1b04a09a0000fc7b094000020930f03c9968bf, 0x2a98c31884373c1477f635070861c998909a15cd78460921f0ce859976178da05f06e0000fc9b0be0000a8b60bc0007903a33c0ae420590000109e8bf0423b000b9026a24c740ed1ec3bc7e07865a3c87ae2720040caa630, 0x14a805a23bb34629d9712d1481c03585837a6006a0dd0aa148298387ae0e0000d95b40e000004017855926206097b4165e7b380044993527a2fc7407806039d668ec0423b477b2d1e43d4440f61f80cb1390b200e401b903, 0xaf2c82c8f10c00b0000844022959706b0c64b4def1416ebe81a8600aa3506e23c443490300001b2a043000002a2642c80008207c0a93826539a580d80ae0000f8d928214c0001f6841340001f0822e42480026a0f838bb9, 0x25855926206080b2f6e895fc0dc5a83e108114490a73006f4fc20125a1c452838158124193440b0eec3186b0e0245970441b8290d19f145aee9cb23c0aa720f38972d8f2c26b480a6fd8f90c2222a553836e9213684791d, 0x2d10584a8eb8770541c060000054500380002fc760930f0cb4790f5c4e40081e2c26a3a0778fc1da3d89e8214c0e7828efec6a0dc00004b38ba80cdb2b615f41100bd5809014081e3016d7d5de0b57db09aef5db79f8a0b7, 0x35e1182fde70643c8180010c40e83e06497720c2b064000108cecbb0c8000209360c4000020930f0cb49e85e36817c2f8000082fc760930f0cb4790f5c4e40081e2c27a0849a8e81de3f02e8ed1ec1b03327229e5bcbb992, 0x80000020371261e0791351ce006ac0620f9366a1938080000020bf1d824c3c32d1e43d7139002078b0aa5e70644d4740ef1f83b47b13d0420c2f99af08c183186310be19021d5873c1001f851dfd00c1f80000824c3c32d, 0x80164128db06c3c07fd17a8610c2885605e140188732df28a0942787490925168954fa0a789617af1c1880003edac288008510bc75843000012f38930f0cb4190f226a39d66830080178da05f2386704483d972188cece7, 0x11a0fc18e320540bc30630c620c4000251b63c07fd4305e9125382f0000101b8bf1d824c3c32d1e43d7139002078b09e82126a3a0778fc0baba840df31da3d836024e30beaef066bce0c873acd061ab02d5f65debb78a0b7, 0x1d839d826320540fc3004605e084000bf1d824c3c32d1e43d7139002078b0aa630c620fc0000406e2fc760930f0cb4790f5c4e40081e2c2a8ba840de70644d4740ed1ec4f4108e759a0c356024e30beaef05abed7cd822ed, 0x4514b8da05f9f84703103d0420000a90807e0000202a06f79c4987865a0c87903017e0041783f99c8ad1952e36817e7e11c0c40f41780002a4181f80002a274178001b60d82502a0000dc9a8931d03b47b07865a4f45f821, 0x7d0182f0003648082a000012ce2ea0336cad857d04402f560240502078c05b5f57782d5f6c2a0b2f9b04c3388176de711a0480089326a2fc3c0301ceb35968f21100c81b831072108240210541801784a0700fe67230, 0x36b3703712368e1106e06112ee582aa3c822654b604d0a6f2de08e41855e9b40300963ce09031000054698300002d4490ac10829500b4407c1c5dd9a314ecb8968a41221c0358583f06f4c00bd0880a86a0dd05e149eb82a, 0x600d9402c0adc0c0000414d60d8000413b60c00005904a36c1b0f097345e460303b921c1585e06e0940001506e0dc006451b05368c0370000f85a88414a245dd092158805a207177668d970700d618c2c1800924b4fc1bd, 0xbe76701283041813911a1406b2101b05ead754d5d9dd06e0e6b7025000105310390001052e0370000546c0360000f8538844022959712d688290de9800c40ea6e4be544a7cb651f72c0d41a80000979cc00329724e02bd17, 0x3b0290d1a2d774720f803104a768153960aa6546a3951b825c8d23c442fd9e5a7948ca56f7b180614a4478388fe094000440f4185cb4362d80c00000407c29c4220114acb896b4414979c3822d0e2eecc003216a24824845, 0x714a41800002a2ec1800000967175019b656c2be822017ab012028103c602dafabbc16afb6150597cd82619c40b9309aef5db79f8a0b70242d41f08408a2485398037a7e10092d0e229456032688161dd8630d61c048b2e, 0x7c2101502512429cc01bd3f08049687114ae5b010ac688161dd8630d61c048b2e32a201948a4346741dd3950aa720f811a1a81346e06112e3e91e2217ec7c9e0a7948c14a7b39f03a0c210c7f07823e94c5b46406400030, 0x5cbc93db13bd3b73100b760c076d5812001b62d85b2e3016d7d7145ba2dc0e8210016e6dc2e803a0000259c5d402f0a819afb6c2d9022d580938c0280b6beb8a081bbc2345bde75da16977e13bed5fc165f3609880108b5, 0x3a0000200b025c6804e0c020068bd05c04400f8a0b75f454f05ee1010076f3dae622c62e2008000172c7d82634bdabf81900002edadae5bcc4ecb81300001005d9cc2aba809019db1b8410823026026f3e0cc177b18931a, 0x72a3708d23c44349c120001b2a981180001383005812e340400d17a5f5770a981db8a4bae205c04400f05827d456a9028c19476098aaf6afe0840000b025c6804e0c020068bd05c04400d7d153c16c4d8c5aac2830588d8f, 0xe229456023688161dd86b0e0245970a4346ee91b9d53ce0905e84450c350958dd68f34c179042141488bbd704c09643814000054470250002d4490ac10829500b4407c1c5dd9a365c1c0358630b04b4deafa72c154ca8d4, 0x4808400015154090000d922c084000414e60740000401383005812e340400d17a0b982c13afabb808801813032236d157f6407cf09de703b88010808d7a051825f32a77149771416e2d41f08408e2485398037a7e10092d, 0x6407cf000141264d49e87803a39d968f25ae08cbc82113e380120de04a0cc131d790c020000153d8098000930f03c9968010693001282b04a0000fc6904a0004987865a090d4a1b04800005f1a1ceb5c3c32d03a00c109e2, 0x63779c0800000802c0971a011add8531bbce0200000401604b8d01001206b0660b2f409c2e2fa04577001813032236d100861f79d8d93901000002009c1802c0971a020068bd05cc1609d7d5dc04400c0981911b6880457f, 0x200240d60cc1604995b11d1379d8dd7d195800ff80364f63f105da0f6c4c0180002002705e0c01171c05f1a034049765d9626c630a01200004004e0bc18022e380be3406ae15ce626bc6ec81200001005808b8fc6b5bb0a, 0x6212bb560055f59ed83624070105980236830f2fdbf77997231db240440004101a050000d97f804c0000b020c480900001600c74810000024025e70160000480367a02400008afa0240000300402000004016022e3f1a, 0x788e372ebd3c6cef9b88b90320000c161dc40040ae36104dc40a800030587710050020571b296104dc40c80002a05f2e8a20021d9fd80f09865f2e3d33007a9fe20a02a0000ab2d1740602a0be27f8dc9a966571a2048018, 0x55f59ed8362462005257d7db0859ec61ac01b8d59dc37b381480e03383305d88620b96d05fb5c8018003560055f4056bed842cf630d631095d9ed83023c7f648830305877101900c05b1b00600005c0c8182c3b880a82d, 0x80283c00600eba80c585b616798d60b01cc3827811b421dc038006240458d60b6bcbb6e981100182acc2ecba4044005cf5db781762ddb0e0380000b0200200187865a04c5a9351cfa200a02034f614032ea0140000fb56, 0x1a59b4400534ecb5fe00100007c0b8066ac03f1b6376e39d01d882c96fede99803d4ff00f01400000c0580802004803ea2015616d85b2634c5f05ca30180380a007000040018c80280500001f0320500000302404005808, 0x1401d7505c003830bd0180040440e5bd004000040100060483c0070b8ba800e0c2f4062c400ab4973d762debc00080004103e019ab002afacf6c1b1200206ed200e03247ca9e0ab0ebc38c001000019ab01400224c9ab8d, 0x2e000045b002a0017505c0020540b00100004306016000048bd01500000c00801000034018140280000f815028000050070041c0068000044240100000e0145280a000014420070000084980500000c0800b01204802078, 0xd44070020000116840e0000097ec02000020d780d80001600d8b81a00002d8d0190000480480403802400004b7a0500000b020044088000280040a8190020000a0170300678c01900002d78019000022d901800002008585, 0x40200400002c01820008000008040020000200802b69175004000012e780902c020062debc0020000125d803000008021620040000240400400e01200008814008010000095d405c0a8180320697201b946010062e5, 0x1a0280280b0040006c81e016000038030260280000500603c0480000e6000380000400c06bfb0100000480b010028010a4004000010a70140000500865c0200000700a4b405800010029a200900001d008080000100b804, 0x4002ba80080000200800800006018010000020080080000402003809]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6
set_option maxRecDepth 400000 in
private theorem chk_0 : checkSymLeaf 946323 432800 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2694 98 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 946323 432800 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
