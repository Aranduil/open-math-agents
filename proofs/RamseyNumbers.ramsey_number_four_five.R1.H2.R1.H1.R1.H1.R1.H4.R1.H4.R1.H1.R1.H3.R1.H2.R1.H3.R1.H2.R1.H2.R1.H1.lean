import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 105120) = true := by decide
private def t_0_pt_0 : List Nat := [0x1d063000630630004b0630001b063, 0x69063000650630004d0630002d063, 0x73263000780630006c0630003c063, 0x763630006d363000762630006d263, 0x7c663000766630003d6630007c363, 0x1c00f18b1003518b1001d18b1000f18b, 0xc03928b0c00f28b1c03518b1c01718b, 0x594710005147101400f48b1800f38b, 0x55671000516710004d6710005d4710, 0x518710004d8710005d671000596710, 0x55c710004dc710005da710005d8710, 0x5e2710005de7100055e710004de710, 0x526710005e4710005a471000564710, 0x556810005d481000568710005a6710, 0x5d881000518810005d681000596810, 0x4de8100059a8100055a810004da810, 0x5a481000564810005e28100059e810, 0x568810005a681000526810005e4810, 0x5d8910005d691000516910005d4910, 0x5e4910005a491000564910005e2910, 0x51aa1000568910005a691000526910, 0x5a6a1000526a10005dea10005daa10, 0x4e0b100059cb10004dcb1000568a10, 0x5a6b1000526b10005e0b10005a0b10, 0x5dec100059ec100055ec1000568b10, 0x5e0c10005a0c1000560c10004e0c10, 0x520d1000568c10005a6c1000526c10, 0x568d10005a6d1000526d10005a0d10, 0x568e10005a6e1000526e10004dee10, 0x52701000568f10005a6f1000526f10, 0x5546180045461800569010005a7010, 0x556618005166180045661800594618, 0x598618005586180045861800596618, 0x45e6180045c6180059a6180045a618, 0x5e2618005a0618004606180059e618, 0x526618005e4618005a461800564618, 0x4568180045481800568618005a6618, 0x45e8180045c8180045a81800458818, 0x5a481800564818005e281800460818, 0x568818005a681800526818005e4818, 0x45691800514918004d491800454918, 0x45a918004589180051691800496918, 0x5e291800520918004609180045e918, 0x526918005e4918005a491800564918, 0x59aa180051aa1800568918005a6918, 0x526a18005a4a1800564a180059ea18, 0x49cb180045cb1800568a18005a6a18, 0x5a0b1800560b1800460b180059cb18, 0x5a6b1800526b18005a4b1800564b18, 0x59ec18004dec180045ec1800568b18, 0x564c1800520c18004e0c1800460c18, 0x568c18005a6c1800526c18005a4c18, 0x5a4d1800460d180059cd180045cd18, 0x45ee1800568d18005a6d1800526d18, 0x526e18005a4e1800564e180049ee18, 0x5a4f1800564f1800568e18005a6e18, 0x56501800568f18005a6f1800526f18, 0x569018005a701800527018005a5018, 0x4d6520004565200051452000454520, 0x45a52000598520004d852000458520, 0x45e5200055c5200045c520004da520, 0x520520004605200055e520004de520, 0x5e4520005a452000564520005e2520, 0x49472000568520005a652000526520, 0x4d6720004967200045672000514720, 0x4d8720004587200059672000516720, 0x4dc7200051a720004da72000598720, 0x5e2720004607200045e7200055c720, 0x526720005e4720005a472000564720, 0x4569200045492000568720005a6720, 0x45c9200045a9200045892000516920, 0x564920005e2920004609200045e920, 0x5a692000526920005e4920005a4920, 0x45ea200051aa200049aa2000568920, 0x564a200059ea200055ea200051ea20, 0x568a20005a6a2000526a20005a4a20, 0x4e0b2000460b20004dcb200045cb20, 0x5a6b2000526b20005a4b2000564b20, 0x51ec20004dec200045ec2000568b20, 0x526c20005a4c2000564c2000460c20, 0x4dcd200045cd2000568c20005a6c20, 0x564d2000520d20004e0d2000460d20, 0x568d20005a6d2000526d20005a4d20, 0x526e20005a4e2000564e200045ee20, 0x5a4f2000564f2000568e20005a6e20, 0x5a502000568f20005a6f2000526f20, 0x45462800569020005a702000527020, 0x458628004566280059462800554628, 0x55a6280045a6280059862800558628, 0x59c6280055c6280045c6280059a628, 0x5e2628004606280055e6280045e628, 0x526628005e4628005a462800564628, 0x5548280045482800568628005a6628, 0x598828004588280045682800594828, 0x4de8280045e8280045c8280045a828, 0x564828005e2828005a082800460828, 0x5a682800526828005e4828005a4828, 0x51aa28004daa280045aa2800568828, 0x55ea280051ea280045ea280059aa28, 0x526a28005a4a2800564a280059ea28, 0x460b280045cb2800568a28005a6a28, 0x568b28005a6b2800526b2800564b28, 0x5a6c2800526c2800564c280045ec28, 0x5a6d28004e0d280045cd2800568c28, 0x568e28005a6e280045ee2800568d28, 0x5a70280052702800568f28005a6f28, 0x554730004947300045473000569028, 0x4d673000456730005d473000594730, 0x458730005d67300059673000556730, 0x5dc7300059c7300059873000558730, 0x5e2730005e07300059e7300045e730, 0x526730005e4730005a473000564730, 0x51aa300045aa3000568730005a6730, 0x59ea300055ea300045ea300059aa30, 0x45cb3000568a3000564a30005e2a30, 0x564b30005e2b30005a0b3000460b30, 0x55ec300051ec300045ec3000568b30, 0x5e2c3000460c30005dec300059ec30, 0x5a6c3000526c30005a4c3000564c30, 0x5a0d3000460d300045cd3000568c30, 0x568d30005a6d3000526d30005e2d30, 0x568e30005a6e30005e2e300045ee30, 0x5e303000568f30005a6f30005e2f30, 0x5e2a38005dea380051ea38005daa38, 0x5a6a38005e4a38005a4a3800564a38, 0x5dcb380055cb380045cb3800568a38, 0x5a0b3800560b3800520b38004e0b38, 0x5a4b3800564b38005e2b38005e0b38, 0x4dec3800568b38005a6b38005e4b38, 0x5e0c3800560c38005dec380051ec38, 0x5e4c38005a4c3800564c38005e2c38, 0x59cd38004dcd3800568c38005a6c38, 0x5e4d38005a4d38005e2d38005dcd38, 0x5dee380059ee3800568d38005a6d38, 0x5e4e38005a4e3800564e38005e2e38, 0x564f38005e2f3800568e38005a6e38, 0x568f38005a6f38005e4f38005a4f38, 0x5a7038005e503800565038005e3038, 0x564a40005e2a40005dea4000569038, 0x5e2b4000460b400045cb40005e4a40, 0x4dec400045ec40005e4b40005a4b40, 0x5e2c40005a0c4000460c40005dec40, 0x5a6c40005e4c40005a4c4000564c40, 0x5e4d40005e2d4000460d400045cd40, 0x5e4f40005e2f40005e2e400045ee40, 0x5e2a480045ea48005e5040005e3040, 0x460b48004dcb480045cb48005e4a48, 0x45ec48005e4b48005a4b48005e2b48, 0x5e2c48005a0c48004e0c48005dec48, 0x5e4d48005e2d4800460d48005e4c48, 0x5e4f48005e2f48005e2e480045ee48, 0x564d50005e2d50005e5048005e3048, 0x5a6d5000526d50005e4d50005a4d50, 0x5a4f5000564f50005e2f5000568d50, 0x568f50005a6f5000526f50005e4f50, 0x5e4e58005a4e5800564e58005e2e58, 0x5e305800568e58005a6e5800526e58, 0x527058005e5058005a505800565058, 0x564f60005e2f6000569058005a7058, 0x5a6f6000526f60005e4f60005a4f60, 0x5a506000565060005e306000568f60, 0x569060005a706000527060005e5060, 0x5e4e68005a4e6800564e68005e2e68, 0x5e306800568e68005a6e6800526e68, 0x527068005e5068005a506800565068, 0x564f70005e2f7000569068005a7068, 0x5a6f7000526f70005e4f70005a4f70, 0xa106201099062010910620100568f70, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4462010ac462010a446201, 0x9988201091882010bd862010bd46201, 0xb9882010b1882010a9882010a188201, 0xbd882010bd482010bd082010bcc8201, 0xac4a2010a44a20109c4a2010944a201, 0xbd4a2010bd0a2010bcca2010b44a201, 0xac4c2010a44c20109c4c2010944c201, 0xbd4c2010bd0c2010bccc2010b44c201, 0xace22010a4a220109ca22010bd8c201, 0xa48830109c883010b5622010b522201, 0xbd883010bd483010bd083010bcc8301, 0xa9ca3010a1ca301099ca301091ca301, 0xb44a3010a44a3010b9ca3010b1ca301, 0xbd8a3010bd4a3010bd0a3010bcca301, 0xb44e3010ac4e3010a44e3010944e301, 0xbd0e3010bcce3010a48e30109c8e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0xb5623010b5223010ace23010a4a2301, 0x920c4010bdaa3010bda83010bd66301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010bd0c4010bccc4010ba0c401, 0xacd04010a49040109c904010bd8c401, 0xbd904010bd504010bd104010bcd0401, 0x8a4e5010bdaa4010bda84010bd66401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xbd0e5010b50e5010bcce5010acce501, 0x9c925010ac525010a4525010bd8e501, 0xbd525010bd125010bcd25010a492501, 0xace25010a4a250109ca25010bd92501, 0xbda85010bd665010b5625010b522501, 0x9a506010925060108a506010bdaa501, 0xba506010b2506010aa506010a250601, 0xacd06010a49060109c906010b450601, 0x94526010bd506010bd106010b510601, 0xa49260109c926010ac526010a452601, 0xbd126010b5126010bcd26010acd2601, 0xa4a260109ca26010bd926010bd52601, 0xbd666010b5626010b5226010ace2601, 0x925070108a507010bdaa6010bda8601, 0xb2507010aa507010a25070109a50701, 0x9c907010ac50701094507010ba50701, 0xb5107010bcd07010acd07010a490701, 0xbd907010bd507010b5507010bd10701, 0xbcd27010acd27010a49270109c92701, 0xbd527010b5527010bd127010b512701, 0xace27010a4a270109ca27010bd92701, 0xbda87010bd667010b5627010b522701, 0xa49280109c92801094528010bdaa701, 0xbd128010b5128010bcd28010acd2801, 0x9ca28010bd928010bd528010b552801, 0xb5628010b5228010ace28010a4a2801, 0x9ca29010bdaa8010bda88010bd66801, 0xb5629010b5229010ace29010a4a2901, 0x5a883110bdaa9010bda89010bd66901, 0x62c8311082883110728831106288311, 0x730831106b0831107ac831106ac8311, 0x5a8a311083c83110838831107b48311, 0x83ca31107b4a31107aca3110828a311, 0xb4143110839431107314311062d4311, 0x93da3110ab5831107b5631106b16311, 0x828c4110728c4110628c41105a8c411, 0x6b0c41107acc41106acc411062cc411, 0x62d4411083cc41107b4c4110730c411, 0xab14411073144110b2d44110aad4411, 0xb3944110ab94411083944110b314411, 0xb31641106b164110b4144110ac14411, 0xabd64110b3564110ab5641107b56411, 0xab984110b3584110ab584110b3d6411, 0x941c4110abda411093da4110b398411, 0xb41e4110ac1e4110941e4110b41c411, 0x8b1451107314511092d4511062d4511, 0xb31651106b1651108c1451108394511, 0xabda511093da511093d651107b56511, 0x93566110931661106b166110941e511, 0x62d44190941e611093da61109358611, 0x83944190bb14419073144190bad4419, 0xbb1641906b164190bc144190bb94419, 0xbb584190bbd64190bb5641907b56419, 0xbc1e4190bc1c4190bbda4190bb98419, 0x62ce5190828e5190628e51905a8e519, 0x83ce51907b4e5190730e51907ace519, 0x83945190bb145190bad4519062d4519, 0xbbd65190bb5651907b565190bb16519, 0xbc1e5190bc1c5190bb985190bb58519, 0xab1471909b1471907314719062d4719, 0xb4147190ac147190ab9471908394719, 0x935671907b567190b31671906b16719, 0xab587190b3d67190abd67190ab56719, 0x941c7190abda719093da7190b398719, 0xb45e7190b41e7190ac1e7190b41c719, 0x6ad0621082906210729062105a90621, 0x839062107b506210731062107ad0621, 0x73146210bad4621062d4621083d0621, 0xbb566210bb166210bc1462108394621, 0xbc1c6210bb986210bb586210bbd6621, 0x839482107314821062d48210bc1e621, 0xab5882107b5682106b168210b414821, 0x629272905a927290b41e8210b3da821, 0x6b1272907ad272906ad272908292729, 0x83d27290839272907b5272907312729, 0xa3da72909b1672909b1472909ad4729, 0x6b169290b314929062d49290a41e729, 0xa49c9290a39892907b5692909b16929, 0x72928310629283105a928310941e929, 0x7ad283106ad2831062d283108292831, 0x839283107b528310731283106b12831, 0xa39893109b56931062d4931083d2831, 0x8292839072928390629283905a92839, 0x6b1283907ad283906ad2839062d2839, 0x83d28390839283907b5283907312839, 0xb3148390731483909ad4839062d4839, 0xab5683907b5683909b168390ac14839, 0x62d49390a3da8390a35883909b58839, 0x83949390b3149390731493909ad4939, 0xab5693907b5693906b169390ac14939, 0x62d4941093989390b3589390b3d6939, 0x83949410b314941073149410aad4941, 0x7b5694106b169410ac149410b394941, 0xb3989410b3589410ab589410abd6941, 0xac1e9410941e9410b3da9410abda941, 0x4908200041082000390820b41e941, 0x69082000610820005908200051082, 0x5b882000538820004b88200043882, 0x6c8820005c8820004c08200063882, 0x3a1020006e082000658820006d082, 0x5a102000521020004a10200042102, 0x4b902000439020006a10200062102, 0x541020004c1020006390200053902, 0x6d102000651020006c9020005c902, 0x3b2020006e1020006d90200065902, 0x5b202000532020004b20200043202, 0x4ba0200043a020006b20200063202, 0x4c20200063a020005ba0200053a02, 0x652020006ca020005ca0200054202, 0x6e2020006da0200065a020006d202, 0x5bb0200053b020004bb0200043b02, 0x5cb02000543020004c30200063b02, 0x65b020006d302000653020006cb02, 0x543820004c3820006e3020006db02, 0x6dc8200065b82000653820005cb82, 0x4990a0004190a0006e5820006e502, 0x6990a0006190a0005990a0005190a, 0x6c90a0005c90a0005410a0004c10a, 0x6d90a0006590a0006d10a0006510a, 0x4a98a0004298a0003a98a0006e10a, 0x6a98a0006298a0005a98a0005298a, 0x5b98a0005398a0004b98a0004398a, 0x5c98a0005418a0004c18a0006398a, 0x6598a0006d18a0006518a0006c98a, 0x4ba8a00043a8a0006e18a0006d98a, 0x4c28a00063a8a0005ba8a00053a8a, 0x6528a0006ca8a0005ca8a0005428a, 0x6e28a0006da8a00065a8a0006d28a, 0x6538a0005cb8a0005438a0004c38a, 0x6e58a0006e50a0006dc8a00065b8a, 0x5b992000539920004b99200043992, 0x5c992000541920004c19200063992, 0x659920006d192000651920006c992, 0x4ba1200043a120006e1920006d992, 0x542120004c21200063a1200053a12, 0x6d212000652120006ca120005ca12, 0x543920004c3920006e2120006da12, 0x6dc9200065b92000653920005cb92, 0x4ba9a00043a9a0006e5920006e512, 0x4c29a00063a9a0005ba9a00053a9a, 0x6529a0006ca9a0005ca9a0005429a, 0x6e29a0006da9a00065a9a0006d29a, 0x6539a0005cb9a0005439a0004c39a, 0x6e59a0006e51a0006dc9a00065b9a, 0x6cb220005cb22000543220004c322, 0x6db2200065b220006d32200065322, 0x5cba2000543a20004c3a20006e322, 0x6e5220006dca200065ba2000653a2, 0x53b2a0004bb2a00043b2a0006e5a2, 0x5432a0004c32a00063b2a0005bb2a, 0x6d32a0006532a0006cb2a0005cb2a, 0x4c3aa0006e32a0006db2a00065b2a, 0x65baa000653aa0005cbaa000543aa, 0x4c3b20006e5aa0006e52a0006dcaa, 0x65bb2000653b20005cbb2000543b2, 0xc0006e5b20006e5320006dcb2, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0x12400000114000000f4000000e4, 0x1640000014c000001440000013c, 0x1a4000001940000017c00000174, 0x1cc000001c4000001b4000001ac, 0x56c0000056400000554000001d4, 0x59c000005940000058400000574, 0x5d4000005bc000005ac000005a4, 0x5fc000005ec000005e4000005dc, 0x62c0000061c0000060c00000604, 0x69c000006840000067c00000674, 0x78400000774000006c4000006bc, 0x7cc000007bc000007ac00000794, 0x82c0000080c000007f4000007e4, 0x8a40000089c0000089400000834, 0x90c000008ec000008dc000008c4, 0x9ac000009a40000099400000914, 0x9f4000009e4000009cc000009b4, 0xa4400000a2c00000a1c000009fc, 0xac400000abc00000ab400000a54, 0xaf400000aec00000adc00000acc, 0xb3400000b2c00000b1400000b04, 0xcd400000bcc00000bc400000bb4, 0xdec00000de400000dd400000cdc, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e6c00000e6400000e5c, 0xff400000efc00000ef400000e94, 0x101c000010140000100400000ffc, 0x1044000010340000102c00001024, 0x10640000105c000010540000104c, 0x108c000010840000107c00001074, 0x10dc000010c4000010b4000010a4, 0x11140000110c00001104000010e4, 0x11340000112c000011240000111c, 0x11540000114c000011440000113c, 0x11740000116c000011640000115c, 0x1cd0000117c]
private def t_0_c_0_0 : List Nat := [0x165c1804d00174af4830060003115a6b7e134180421f244189030000a8d5c08c084000180426a20c000622bdc47c5604d546134005fcbfd80300801002002fe492006002fe5fec012e001003c0d80b0200200184b09e23, 0xcadb808d0a6cbb130006fedf6f4d97548bcd7a2af08eab04f624c4acadb808d164cbb12000c4414057aa35543e7128006ecdd05962400165d525e9bdcdfc2209c55f7a40062213a11551aaa1f37b80059708626d575e9, 0x55cb2046e28000ddaf4b306a389b13b2b6986ff13000b2ee15c3e245582c5798b06e8bd05062600165c292af5a2b4857051090dc312000bd365d5237d6ff8904faf255811d68ad208d89b12e276ecdd80059715a13957627, 0xc4d89595b4cc52bf48fb80702dbad062ac518b1c233ac48235562f4162dd80062206214f15ad12200c9b562c0000c429b6d5a20cb15800b3b67acfe2a0017a5a632bb2ea90479bf5bc5b3140316dabb8df08d68f8a400597, 0xc4ccaecbaa4b31666cdd9c6dd892d059db3d67db7000bd365da63807020c71262cc5789c19e24000a8d5c08fc4e002cbb4f708ceb1208d558bd058e2400165d52625c4ee1c278ae55f89800622bd365d52598b3366ece376, 0xb2e0c5b76246dada819910c4edb8001be064b2712000c44dbaf4e266980c714b2bb2ea92cc599b37672ced9fc4e0cdb5b6d37cd25a530111a4556e2f25fc5c84801e5b6db80062223f67acf800c444407cb12b3c003115e9, 0x2e362d91589b0edd800622b2f662ccaa4b37672f4b76c4ccada66296dcab9692d0c502341959d690d29662b611c0cd79add6dadb0b71712224598e3030a4281a832e08e2c9bd3832ff67d8b2ff380db800622bd3899a632b, 0x23f77ef6ddebd9636c662600188b135a8ba777ad3dd5bbf75aebdd8c52bf44d17f5bd7600008c2d8b7b14800c44dd9a508c5bc5b0b7da7bd36a6d5dacb616b6d7e260016c95ede900188ac258511cb757796e11ebf5a409a, 0xb4eb02d48fab576cad65adb616bd8c800c44db8185d8c523e6cf34a633894b730d6320031136c5a4b42df5d8c4d69edcda8b776a6de5abb7b6b48fdaf624d96d8052bd2d80b7834690ad4e062c00188ac2585b0e3e6c4b12, 0x56a11acf59f69b895c085102a00314e2c02a054006225d6b684d1712e0bf5940f9c58000182d05a4a817b09a6ae11c2337ebb0003112b66dc0c16836c22d8b2c7111632d9ad4034b4ead7149c0690c640062256cdb818319, 0xb0b61f14d89690d2ac5d8cb1b6380a916bb011f16046c5a27953aec30626989b165fa3f00a800c44bad6d09a2e260d7eb281f38b40037e6ab7bb160006aed52f75d80018884736eb09616c3d89b178a4182d0bb00557d2ff, 0x5a4c64190356cc056d3ac0b536aed65adb5f6c2f48fab676dadbdb809ec5823dd865ededbf16e134c956f0ff304c0c0a80008cafc7f983540b684f5d8000d5daa04513a60955316001889b70305a4c64192d006ad995b584, 0xbe6aa00036e060b495b01562d8a58cdee088d45ae3375fb8941909bc4cc355458e1f4054002f8657894903416320031136e060b4ad3ac0b516a6d5dacb5b6bed85e91f4be0221806fe1144e982554c580062256cdb8182d0, 0x886031337f02a0002289d304aab13000c44db8278ad70e1408f842b6c0031136eb09616c3e29b12aa2f7319c4a13d893652fe0cac5b526a400195b4c37ac64006226dc0c1a8afdc4a47efb5dfbdb7befaddebd97c6fa5f2, 0x5816a2ddda9378442de5ab084bf6dedad066116d7b4cb6013edb050bd2a85c334270ec587d12511c5b981af75ba2681ab78bb0c58006226dc0c2df2d202ad4ad3db95816a2ddda9b796aededadb5f6c2f496d62ca86db32b, 0xc4a13dc338715aa8490125b1cd4aef58cbbecc1bb88c08ebd5b9051030a800c00006177ac65dfb1800311030ba7756ef5e0bad78aebde3bb2268bfdda55576c19ddcbbb6300058bb1b631a9000c44db8185be5a0b4ad3db9, 0x9e141c38ad240a86db0006dc0558b018b1b7bac63196986f019acc02a0031158d3784417ed8d001888185d3bbd756efde0bad78aebde3bb376aedddcbba0cc210f923eaa99808cb1a003113166dd612c2d87b120c1682d2, 0xc4561ad3de9b536c6d5dafb5d6b80005015e48951db6001889b7584b0a056c3588b140c2d3da86a563ae55cb59026adb2a3554ac47e08d644c8da1b442e0ac4006226dd612c2815b0d622c5030b4f6a1a958e590b4822b19, 0xdb5b58355620031136e061612c2815b0d622c52c8b4eb02d4352b1d63ec8ab1670bf6d888d2da23d7bb2311c5c9a301500164da23232e56c4006226dd612c2d86b11628185a7b50d4ac71106a36d88fdae6705b59c000, 0xc44db818584b0ab4968015562062d3ac062d6a2c458a6a4b2176d8e02a002c458a6a563ec8db111a5b550b226465c87fafa68c60cc288e6acbb41aaed001889b70305a4b400aab1b09616c358d0317bac634c2200cc21018, 0x11b64da1b446465c176800c44db8185a7b50442c2585b11629a958eb1f6440adb10305b713ac906623986aa209c484283870300031136e06169ed4110b09616c458a6a563ac7d9102b6c4b6e27066c342704f0a0e1c0c000, 0xb26d11913232e0c58006226dc0c2d3da8221612c2d88b14d4ac758fb2362c0a81864cc9176b1668cb26d8e27b26d0d919700300019c31908811421b7fb620002704f0a0e1d9c0002e2d0c4688e5ee26847afd62c0016e324, 0x11c055b70302dcb75932c10643e97d84369813adb04f70f754006226dc0c2d3da8b09616c458a6a563ac7d91b160548801868ed158b62711d72c19dd52dcc99720fa2dec000c000644c34b8b385837540009a11ebf6e5800, 0x2dc3ed64afcb6211313b191f96d9890180018880ab6e061612c2daebacbb97b83161a138575b670f75c0009a158d46eb000c44db8185a7b51612c2d88b14d4ac701568ed14475d56445c56eac1064c34275b609ee1eea800, 0xb6c0031136e060062d3da8b536aed65adb5f6c2f4815c4c10dbf844302b0576800c44db8185a7b51612c2d88b14d4ac758fb22061a1b16030003110186dc0c2d3da8b09616c458a6a563ac7d91b16056ea88dbae5b5932ed, 0xb576b2d6dafb617a576af8b6cd09a508d2dac99922dc308c658104f1fcadeec800c44db8185a7b50062d4dabb596b6d7db0bd36d97681523e2b0210506980c6eaaee6da234df34abae0031111006610aea8001186f0b7ade, 0xb6d7680ab49684d284696d5b80c4e1319b62d54572d15ee1204d37cbb2003113305fa47eed000c44db8185a7b50062d4dabb596b6d7db0bd2bb57c5b602b7644716e5bac98df16d698d04275d9001889b7030b4f6a00c5a9, 0xb536aed65adb5f6c2f4db65da0544716e5bac98df16d698d04275db00188976af86dc0c00c5a7b516a6d5dacb5b6bed85e902b7644716e5bab04df338699764006225dabe2ebdd96dc0c2d3da8b536ac0c5acb5b6bed85e9, 0xb576b2d6dafb617a6d9db402a0c6eab6d064449510426163e96e31009ccac4e045136dfeec800c44bb5b703003169ed45a9b576b2d6dafb617a57c5b6baf766edb42694b342788d2dac656e2ed00188aebb6e06169ed4018, 0xb09616c358db18bb40062202adb8185a7b516a6d5818b596b6d7db0bd36cd76db4b6b76418dd5b6f75db25b809c060006226dc0c00c5a7b516a6d5dacb5b6bed85e9b676d2eadd91f847d895d9001889b703003169ed45a9, 0xbdcd3154000c45612c2d86bab632dc000c456ddb7584b0a062c3015c52aa2f734c062db4df112064add540000300571284e70e484278ae5456dc006226dd612c2818b0c0c2ef5dfbc178af1aedc53759542de2ff6d400622, 0x6dadac8a9be56eaa00004d546b416705009ce15c3924162b6154000670d3019831064db40c000c44dbac258502a062c3587b136d5a958eb1f6dd5459165764ef704361b635ad83102a0031136eb096140c586b6eaa2c6db8, 0x568bb1a605009ce15c38b15ec278480b065aaa00004d5a0b38198315bcdb5b5e2437cbb1a496f6dd6c976000c445b2d35a7b72a92df5a8b776a6de5abb7b6b6d85af6dc000481c05d8bb00004d546b4167018550d3019831, 0xc5375eec800c443e4bfafdbae00311584b0b61ac3d89066bb6c6845698be02858bb16002c5db72ff62c003123796dc272d209ed099096eb6e001a0b202db6dc0062206162ef1dde69778af05b50001357c2a35a0b3954302, 0xc53636ee000bb7772ed800c45616ee000c45612ed80009aa8d670155a00617c2a85a6bc2ed833062badb691537cadd5400009abe1682ce030055a62d90a013aecb8570eb049216e56f76c00622b09616c3587b136d6c5ade, 0xb52003110f9bc00031111069600026defbbcc31a5df0bc37a2f05e4bcb79af3b0c00188af15e00018888fddd000135670155a0a8d54045086bf5bfb7d0897704faa9302b64198316b6aa00004d59c055782a6bb661160d86, 0x8ad46e600009b776f7dfa618d2d6f5e0b4ea92d4ddbbf77c6d5de1b597cee55aeb1178ae658abeb735a95ceb9f7407e58e53d7dae88502df78c2731b6745b6e500009ab316016dbc6003115f4bc4003115f2bc2003115a9, 0x6d6d801b0525a57440005170ad80298345a4db01add1000136e82d209e0c9b2dd000013818b64ba000019dce69773c00045b98d46e734bb98002e93666cf739672cf069738005d2b9b69c0aaed5cb73800622b5173400033, 0x3043f2f1af8bc600026815b4f735a5b121f85bef184e70ad05b23872da6f427b265a25b81b2b76c4ba8920b05a778c0004d624d44c10155a4b416004fba25b5c33876caad892835064c0d502e96a827af1800ba2e19b1034, 0x1341962437cdb966acd000be1b836f37c60d66b1d2df7900004d551729670155a17300c2f8b9eb7af05e3582af9a60316da6f95b8fe5a6ad1762ec000136d3dcd69778d67aceba378c0004db4f735a5b126a2056e82d9, 0x550001b6b6b064448e0ab755000026ace02aaa2e52ec555782d3de3b9ad2da881a698b64c101a000135545ca5d8aaaf05a7b9ad2da8abebc6a91582d059c0c5b6aee6c80cb15ab2702e180d5e43056c991acd678cecb801a, 0xa0139c2b872422c56c2cd000135682ce08a10d7eb7f6fa110c0ddc13eaa55900009aaa00d2d059c0c5b6832224adcdf2aa65611421b5b560000285d05540002681a59c055682a35543f2d92d906244db6aa859ad0d6536e, 0x1fac3d5400009ab380aad0034aa158033b9eb655934c0a013966b8570ea7d532e9242c288a1231fac3c0d00009aaa00d2ce02ab416f2b05b23f159018698b442804e59ad91c2b8753e0d890b6261448d5800009ab41672a3, 0x6c800026ace02ab4d532e9248aa1852ec000135c2ace02ab41b20365d4db1b10b05a6ba48a923614b3400050b9f78d895e056000026ace6981416804e70ee140c0155b2485510b153ea9974aa861573c7e31253e0008a123, 0x8a10d5937f6fb73c221816b6b4554ac106c27ef03186b2a98c1a9f000135670155b2b400c34c5a21402738570ea7d7c2b059b739760b155eaa55158b2dc4915f2c95686f2dbb496c85c0483105b60d94f8002da5b8b7b4a, 0x134abd7889f120cd58c00009ab394f8335a00c5b5b6d064aa95932b37cadc8aab4224c080aad3c48b440d2cd6b627c242af6b2230e03495d8001bfb7e090b340004d5a0b394f83106611421b5b56400026ace02ab416ca9f, 0x1340d2ce02ab414f833062aa9b6b6b064b455932bc486f95b91222ab4d812b45d8c602409e69ebc71588c134e05a4b5303cd885629f000135762ce53e0cd680316d6db4192aa564cacdf2b722aad08930202ab4c0d379, 0x564de84d353b30a9157d995d8c63152c65922455900009ab380ada5565661522afb3227d7637c630d4f152c659224559000b4168ed0b5300188ace31800188acdaec0001354f81a1357a9be5eb13e10954984584afaf02b2, 0xb176d6cdab200161ac3d89b3600026abe30860d92d8b0001355929f034b380ada55a0269a9d98548bc6cc97f5d8b098c62a58c241a234658e244b8add6520c8e0ad92dacb8270536bccb41b09e6acd880004d034b380ada5, 0xb3eac8001711faca2e780009ab416704302ade1bc848b38d8978aac13d6dc0004d57cafcc1d9c0001340d2ce02aac9782a6134de9be1846c4b06c58446f2ac8005dbb6b66db100009ab380aab26c4de9be0446f227978ddb, 0xb9eb74b78325b37700004d564a7c0d2d059d76ec308cb1ab299b35906c701b5dd00001354f81a59c056d2ad05656dc4d353b30a9178aacb325fd762c26318a96309068cb1c48971090abd6eafa65a0cae7853160b955cb82, 0x58e242ee000564a7c0d5dbb0c108465e0594cd9612c32e0cd80004dba0ab2ee5d00001355929f59c055685985e366576318c54b184834468ccd97d32d12214c582af70ae0aeeab9bb8b098716f228b65ac9bfbb80000a971, 0x13cbc1535db306612c33280857815300009aac9670155a0bc6edd86b1ad6c188365d4b280004d584ab2ee2c2000a7c0d5dbb0c108465e0594b2d612c32e0b080004dba0cd9565dc66c00026ace02b66178d995d8c63152c6, 0x86ae87eb0260ad2d6535169848961000062121b6ad1064b280004d59c056d2b5354cafed3dcdb536ad5f2a453e0695d2b56965c2eb2c6b58ae80004d564b40242cd6fb62d6100009aac94face02ab419b2c2090b35beaca, 0xb4ad4d535a7b9b6a6d5aa456406968359bac0dad636d6d6b18e09c068cae80004d59c056d2b5354d69ee6da9b56af95229f034afd5d0fd572ad1a5970bacb1ed62b400013567015b4ad4d535a7b9aaf9592d05856715fb7d, 0xbda232ed01a0001355929fb6edfdbeace02abc55609e13ede55784454c00026ab253e06967015b4ab41a9aa6b4ea915f5cd584df95a2ba696ae5830fd64a611630ac6e8dc891a9f000c6829923704b180004d568b0967015, 0xb6b6255c800b2ea91672cfbaeac95a09c6f8dec4d84855cae4005975eeabc4db7a6f811d5a0006f0de4232b20016995eaac00006826acf618d2ee8dca53e2bc9129e54c0000d3807021454f80009a0695929fbd57b1535eb, 0x2d96fd62d8659cb3eede285685fd66abe5ecbdd5788d08ed1dbe89b140ae8df9be5dead0002cdb7e239a3ac913811dbe8485746fcdeab157c001aa355068ae8002b256827047331568003112a5573612c283057b61aebd87, 0x164b29c30460a4dbd5c800698dc0df0515ba5b8b8b1c594001980155ecbdc46b41690d2859340120ae56316e304b75a61be572001632c211cd29630005c8b08b734a58c0004696d5c6b08002b463ab84b82b9000ab152ab9, 0x692d0846ad05ea2c59f2ef634b8d6e2b4304c655c8002da5c95a2e263400048091692bbc0004d660055672cf13aac98c89a5b8a91792ae2e575c58b1f70a14d6800009acc00aace59eae44eab2134abd7a2f311ad05a434a, 0x70ecbda305124a27d6b32c120b400004d02ab3967dd137f738de34b11eae5a3b4511cbd97bad815ae15c3b2e0a2490502d565a2416800009a055672cfba2ae4479bf61b738b79bc584d1c4716e5c8ae400015660ae44734a, 0x6826acf54d776e8b4bb9c44d59a9e572a980004d02ab3967ab95a0cc198b3613aac84d2f411a2b5a0ab9000cc57b88d15ad059b00015c239a13310001355c81559cb3ee888f37f739a59bc5a02357baf55ae2b847386, 0xbc169ee6da9b57776f1b51ba2ac5530326cadb02936003cbe19ddcc304702d92c7596db80f00009a0c4deab659045ad6ab567c07ad8348b645bc0f000c456bd9f0005b2d30c1336000c496f0ac66200026b4bb9abb6d3ad0, 0xbc5726fab19bec139642c02dacd80004d618a92edda7b536aed65ae636ce8b6b1900188ae12cb00188ae0ab500006826aa65a0ac40addd663745a8de0bc6cd81903103cdb07e111b64ad98c9c2b98b1d65b6e03c0000d04d, 0x6fe0780004d588b02f02c40000695883237ad717c04467400026b0c697679a8b12b4ea92d4ddbb576b2d75883043f2c52f86a56394f31909cb016416d1f800026ddbb0d7015aacbb8969ee6defb5d716f8dc6bc371ef9dc8, 0x34b400f2d15a5746e50acbf57ec4d0fc03c0000d0fc090d641a0366d63f00001a6fad6c230366b23f00004d54cb400a81ebdf7e9865f1bf77859b5f3bc57d6fb2b01f813c915ca7082684604e598ce96cac42dabe022180, 0x37a249a22cc0001355301e549662ccaec63005578122b3eb96ce8316d40c9622af592d0c489220016ff122c40001355301503cbc178922160ac1c1aaf1624880001a54c0540f2f05e214858383560001c138009c4880004d, 0xbb4bf47cade15ee01c08511f20002681aba2b300004d59eac00004d58aa980001e5fa4880004d54c0540f2a45e2489692ae59967d583827002c827b8303c00026aa603c489572d2549662ccaec63005578ae5b3a0c96436a, 0x6de0d05736c5b00d572ac15a00000aabd59eb38292c15a4b401a36c5caa895b8ae11ccad6800022a3ed812e5000dadaa2eb06c2c5b62d8248449812d000188818584b0b61f14d891f36d44d17f5bc3e40062202ab3d67351, 0x5cadadaa2eb5f04459d30b5a0000890fb622ce8006220616f87cda7b516e6dddbcb7a055672cfba247d5e9bd5d6dd8df2eb0016d8deb4a5d60000aabd59eb381a36c06ab0572aa256e238e0b325ca0000aabd59eb396834d, 0x37cbb9a508d5a00001a36b06cb00b6ab61f445981b6b000cad7c3336b6d541a36b06c709602b61f4d800035b616444900fa620d6c0033a242d6c0062202a0c1672cf1f2af6df5a7b516e6dddbcb7acc4c12b21357448fad0, 0xbb45bd72aeb1f2001758466fc60423ac15d6001abb7d068601acac0090bac00015566af567ace656d81ad8466a8b9572800c440c2df0f9b4f6a2dcdbbb796f40aace59f7448fb3157a6095909a5a0119b05b66d6d55b62eb, 0xb32c6176359000055581bc5983e48fad015e23d9589d1f8b957709b6fadfd98b5700006823b31000135572ee000135692e50005b0de2de5a000026aa423e00311030b7c05567ace1f369edcabdb516eede5bd6637448fad0, 0x9ab015f800564de1bcab05a2cc40ab7c54e2797836255a614c1b2454e00026abf55a001592d16f0cc5be37954eab4c29836c4c915380009aab55680009ab4568800034ac95900002a23d53357119675acb74000136cc2a4, 0xb3c00153d8b6f767ac5800b3c10ece09c136bd2cf0005cabb82209bb396780004d5576700037654e1217709b140bc6c580009b7a9be80009b7b1bc80054eac168815088df1bd8436ecd8978aee140dd8002ad57e615bb000, 0x13557aaf000dd9be37a662a9dbc981308c89be80009ab05bc8006eca9dbcb7db16d8af5dedb3d736cfdad67d6c2d3180b5eafcc08486f6dd8005db64cca5b1586bae5b2d780009b7a6d300009b69ed5da9b3e00026da7, 0xb7800153dd72df6dc002c4b6edb4199bfb76b100001e5716ec0003137b6dadb80009ab22db00054ed4ec580054ed66ce3766a78a9a1b446f4df4002f05e2241bd00002b695bb00054edd9bd37c662df5b12af13827d782a7, 0x6ed62f152c45b36dedf16d652b70b75c1b7c001acaf1c54249a35c1000df6ce3596ed62f152c45b2bc578347b6cd14b737a1236f16eaa95e96f6df32db7e121ab5be000068235bf0002c05935fb7c0000d035b7a00026ac7, 0xb6e5b6e0b292dd710005be23edf6ce3596ed62f152c45b36dd78af068f6d9a296e6f424594b28b78b7554836b7b712de000b882797d3551fe10d7ddc4000d35aa5c216010c2235e6ea13ae200003414ae100023edf6ce359, 0xb6f671bb58b5e2bc164dc568c5b6e0b7a64eca57a2dc38571d7c8fe1fb722e080003cc2ae400013c27da735865e2c027dc6b8e0000d03206ad76e3000694d1c4662a6b37140004d592b240011f6fb671acb76b178a9622d9, 0x188ac2585b0d635a8da2001682d15a4b400000d38270814adf000bb762ec35bc000a9c4609a24562c0035923edf6ce2f05e2ddac5e2a588b66dbdbeb785b6e23295e8b8cb72c968d705bd1c261f71c5832c6ec0008fb7d, 0x1340ada0654cd978aae672ce40004d034b20492c7672144593826720000f04d02b696d030cbf57bed662a6b210af8dfbbc37cef15f5bed7dc285a2b4f6aed4da00000782684202b688bf89a08ac4aeaad9bf1766fcda2, 0xb3ece567a9fb7d7eaeddfbb36d4ad229e54a48184b0b5423ec90b836221445903569ac38230476fc5fc4d5c15aca84000fe1faca2e0800b1c2b4902a1b4800026b39618b15645a2bb761ad72c02dab200004d58aaaf145a2, 0x702a7d67da0654cd978af0160ab80004d03cab8272cf53c14c903836164856280003c135865fa02ab3d4f85315ae0c572f45ef7ec4d5cb15ed45982c5378ab80004db7cce567a9f542aad570ad5420002681a03cc31645ac, 0x304bad68aad6605c192339000114221806fecc00004d034bad7580003ca8d950006e8dd9642c80002b2de58b618b1564000542b15bcac5000a9d50ddb66cb1564aa62dcb140004db5cb14005be542ab95080009aab962b80, 0x680f04d6c0b30002a6688d0c0ab7abb761956aaa646c88b82ad000b79952cc656aa99caaa0000799cb39000a7952b5b672000c12eb560b44220326b8b30000155b2ca99cb4c0a0b3168aad0316d95f97255a0016f32a, 0x55ab78b62eb23ebac002de6545b1b70f9b4caa9665b3b68be0c12eb5a2111982a357e10d7580003cdfdb0045546a8c0037f6f8269b0000560b30c12eb59800159ab05996fd993546b8db2de9c16f2adc7dacc0000681a35c, 0xb903e95431b64e5fd8d80003cc2db000003cb556a80054ea8572aae708e0968a9f15e269782af162bac0001a0a2b30002de5545bd5680054eb7956aeb24575ecf11fb9a3e6cfdacb5acfad85a6554609662f8b676d155000, 0x2c0000f3807000016c1245fce00002eb5c8c65bd0005aab847f3190000796c2eb000a8575ad15caca94faae0a0e118daaf54576c90ab353d6398cb52b36a7c002a7542b9557384704b454f8ae162a959ca9e5aaba490b60, 0x6c03e9922bf67c5c591800592bf00c04467c002d7b7964acc07d172030ad991800646c88b832200164ac831b00005ad85ad67cab8002a7542b4572aae704b31c230cb17682d659f5a048aeba9f636d01a0af66f4bddc0016, 0x654268562bb1f6af18433e088d6d95abb000079adb5b000d82e42bc6103e822331648c15b9354550cf80001e60ac140001e610c200001e578af0005af6f2c947d172576becc032b09e139c3abb0000795dabb000c89918fb, 0x7980323000078b70fb602c880031b37e6f2e731b000b7b1496f6dd6998d800b16055551bcbaac5ada31600048addaf853c1158b000b3d736cf815bb76c96caaeb10b156258a576d495e00054e055a1b4462cc6d91323, 0xb3eabad9b1663648822b3e2dcd29a4b6e2dac915f8fe030e016ab02702b46df970120c0d6db6b22ce098804e6d600195b4c37e0ceddb8200006826b6b6d60000f2fe7020000f3097000000f3016dc001915af2da3e991b3e, 0x6a78a96389068acb02389e6fc5fdac1c25b8d68b90435860616a00065447d5e015b3d736cfaaeb66c598d92267c115b5daf6f2c94b6b486463fd6a3832e02416d1c0b7adb188b8209e7000001e5fee0c0032a23f67ae6abc, 0x5e2bc1ac97fc54b0d6389068a5c8492dc062709af2a3000135678b05a810d518441600002681e698cac0c62b37eae16a00009a06967da5548bc5783591642c2e32d462c11c22378160001be37b086279bc3160001340d2cf, 0x68230476e60c80001a546110218316bc0d81a35d6ac14823373062000188326b40c40001e698cac0c031064ae1b69bf5460002681e59e2c151b4c65606018832570db4df8b000013567da508810dbfb7c546115a9aa4, 0x2e45b59e0440000780d044086b35ad1822240d585afc6ac3e8df032b5ec9c29171676a8c0001a300121a703462b6bc7d9815f8dccb896e0a4cec2200003576daf036068d74290326ac60024373302c9994b62b0d75cb6043, 0x57ece2d883162010c0004d16014c18aab53ca94218310000680f043698cadb80466de1499d30b1f4446d7ab16446fc2180003c10c2211106cc2d87b4e1f6122d7afb2e45b59e043000068222a308e605ab5af0683e987afb, 0x160000de3576ed62d8daaa0a400091351590b7956ab402a061bb04308800153ddbb0d62d6f629bae10c0011fbb767ae6b2a38162162818b14aeda9018000055622d90865bad7b792dacc2db0180300000aac45b2b25a396d, 0x690be5960fd0a2b899689255a0000aab35fa274c12cf59c118e01811f6c2d852d86023e9922e32e226da42fe1fab884932d0a24959db7515ca8c0004664ac99608fa08ec258017265abfc288fd61c0d01ab5838000026abd, 0xb50440de2a302aacd7e89d304b3d6732564cb90c00fa138b5d85b046005c9a4aff1fab840bb2c0a24919e37515a05c002fd304ab592b265c86007d3046005c9a4b2d5fe1447eb2c5c2245568001f6c2d853011f4c9171971, 0x5c826c4697f66e144006221f20c2d3da82206f17e98213a05d6134a11c5b9720170018887c830b4f6a0881bc5fa2740aacf59cacd51aad02e3ed85b0a6023e9922c02e21217cb2c1fa1458783422cd580b800c440c07cda7, 0xc440d1b4b6706a44c892d2616c295b9111f4705883270a6d3987846036be41a800c4405ec2585b0f626da8f902a0c167ace0a26f0dfb666ce0d028800c440c02889ab97768885dfbbc144005d70a2b09a5051000238b72f7, 0x3b75c1ab686cc44489b0b612c007db3a248ca59430e2e406d7f8170018880bd84b0b61ec48150a2acec9d91b1ed4ada8f9060b3d6708c2d80d5b436622244d6bb0b61226c7db3a248bed94b2869ac38b901b03abe80e800, 0x656be1addb4b66ac00e8fb060d81990fa2416fd5fb106aa0d8230001f6d81b70fa2e2c90180006b606ed7b796a83eadeb606224840e80003c068269c0036003110f902a0c167aceb096140bd87b136d428ab3b27646c7b52, 0x64ec747faa300007ae59c0000b30593712260019588f690d288811000006965110000ae457af65ee234568a065c2300011f160cf9632b02dcd91a50516dcc915fadc1fc6f41b3026ab6fc2880002a2355a34a2de144005a6, 0x3823591aa30018880e01c000a9c0aab06e84884e89a656d308faaf5e8bcc46910690d2adf8a037cdbc89addb845c5b0b5cbaea8d6d110000a9c0aab0656d30e008f5e8bcc46910690d2991dbf140240df113706b74b896e, 0x549735a5dcb5ee235a53002dcc95930ff1f4c0d5680011c055585bf118441a62eb5ecbdcdf9be140b74b7171558ad151aad558000492ad668d297097155a00049090668ab4002a7baec9c0aab0546c71662a3000e0d8eb3c, 0xb2c074002a73802c158122644b195634c03a074002b4304ab0002a7380b787cac211cd1c7c800696d4ae5d8e5b0b907d8f9000a9c8fd9eb9b67d5758b1603e5ab81708c146d796d694d20472ac55a1440004d55aab4005a7, 0x5700000aab061a2b99789c13eac5aa0486b8d3d8a0532e4cfd58800034ae95880054e5fd56800034af87c800bb610ec31bc0a20000ad9e23e146e681d03a00153aa616176ec458a6a563ac79c0b23652ca8f92de4880eaac, 0x59eb3847af711a11d6f16f56811c001bf6aaae81a0476ccaa4de18468ec4cb7047000d15a41bf6af7395e80002b6895837403a2387cb4755a235612f55c6ac55c0f9000dd95c81556047cde83661ad9d8a0af2e4d19a4ad0, 0x136ecaba000b25bc96e1f2000dfdce0a4075ba0511f2bdc4788d61ad1cb796e5c823c0004711823c002b915ebdc46abd15acb84daf65d6055581bf08f739aab576b96d81b35f598cb5b9890248b542380009a11c23800, 0x584b71ba0af37a489a609d5a800153dd75a4001539c0380000880af5940031159a59000163ac858e00026d9959000163ac7000136cc2c7000a9c4d2c3000bad722c05820016cabe1f6b000029e6ecca80c2ba086b6419abe, 0x242a897a5c2556aac000ad15ee155580054e2684d00009a2684d0001342bd5589a000ae40eb74594700579225a42384eb4a692db9a608d37abc9772d45b85c99431d59814dafb1c6b83f96db815de7000037657247edb96d, 0x120bc0002ad5680747dabe5b6000912c36ec0544eab0380cac4d2c7590ab4b8b811fcb52e42da000b516c31f246c79c28fe24ad816a0001fa3fd8f360246491c32d8000c9d900fe1fad818f9255a8001bb015560701598ae, 0x6ecdd04e800244b0d63b765900544eaad5607019589a556d0990ada134000912c36ec0544eab0380cac4d2c7590ab56d31e598e19a00ae220b68001225e0b0dbb2f45e6b28880926822b488000244bad7baf65b6249bd348, 0x5ba5b5625c2b7a615b92fb5b4b680001a09b7616d00003cc19620006503fd6c3805560016caab2dca782704e000055622d9592d1cb6abf6401381884e0005b87daab5f8aac0016e1f6605a3b606985b4903205560016189a, 0x6c03e993ae32e25c1a3ae2124bc00004db72b10002d92da3e9a2b475f6244241805d2d55ae2bf000a98582bfb6c5b4560005b23e5bb09d15813ad7aab642c95625c26e4c78c184e000b647cb765822745604eb5eaad90b25, 0x5b9613475fa002ed8430a2bc976af3560bd0005cdb9d678888356d0bcc0001a09a0d41a800b0cb48b62f2000b216201d030b1edd2be0a43e9a334754c5bd71af0124be578af0000b59713271fabc40001e5acb58000fb, 0xa2a980c08f0006fee705211edd96c8512deb156d04e57c061580ac57f6bd93ac02dcb40270006c0db97e184302bc1682f857c5bd7eade0a46fee72d0000bd1bb0155a05b0b7aa65a00017a37602aac16f2f35a0bf5532d0]
private def t_0_c_0_1 : List Nat := [0xb0d756c6dbbbaf62d6c845574e095204f70ec84900fb6c013c005dd02a142d2842b4765ecc2a4b43667152ec630a90002d22d8bc000339656b40dfada000dd952b3e5a0000df83354cb140011fba847c0004dba6afc00052, 0x36cccbf972650bf80001e5aeb5c0001e0841080032864aab57a0001f63e9b02ec000da9b49c2574000de5cdb9d6781996c560acd528356d0445b02b62240d9b4aa1000ac168815066df6e704f09e00153aa102b76c21851, 0x6b2bc2c58420876316b84fb9cac97f35b3017059e2d65f444cc1842001738893116d2491ae30e5fc000b6aa65603e9c00fb656bf959339242c448ab54b7ecccb93256505fd590002da3ed5932b6b6485889156ccd51abdbf, 0x5660544780009cddaed84fb7962d622a6b116e847d8a576d482780054ecd8478006ec139952be11eafee711f066b156d2f009ea9550af36c04487dabab5e6002130009e0000f3076000007d360700bb17a16d688afece91f, 0x6d4da41b301000ca9555ce066acd7991154ada9b4112b7abad842b71387059909f308b856d0002441102781509ca982959d6b37380eaf06e823ed7ae4542cac4e37f6fc6155d800b5eca1720ae622449b05c81fea84002be, 0x4882204f09c0540eb7411ea99580525e1738c2ae2650b69b02d76004495db0156c110000a0136234493335760002212209e054272a60a57380eaf0560dd047abb5b4e01b02d76003f88909b64ec055b2ba30acccc2800, 0x304b7c0012255a6096230403011add2a655c6080030460cc100030660ec180004db56c1c0004db54c1800304b3cc10005cdb52c100009d554b7956ac803a060582c757c5bd9f16f0006156b3000006157b2da0001104e985, 0x2fe5fc00015572acd9138770a2b890dc2544c980012015ab5d9100030aca98c00030a23d8b00060e13c2705202aa998a80060e1398480060e13d840000885bd83800088b7d830002de2757a2e255a0740c0b05be13d4f322, 0x122bf1a4b350a56fee734d224d71b4b30000bd56a8b21fab5998000676c799e31f2e0c7c0001d02aae5532f0560b3058b1f5c2b547e924b90c80002b964ccac0aab0640e156633c63e5c99709b5eabdc58b12000a9da8b12, 0x656accbfb12640bad7baf66f4b907d89b164c359e112120249982fb6d444589000690d14de3300000740aab954cbc189326656accbfab0138c818f33b63ecc1942e22e22c97e2d75ea3ed77b0d0a444888b6a640000b8330, 0x24ac98002f057cca96f32164d7207dac054a0cd90800642e19c3ad424ae01930005eebd8593120000540eab964cac15332b5e0c49c3321598c799d97165e270c23205eebd889af00002704daf76400000e815572a9978326, 0x6d8c5db48335b0ac15285356c5c8b6b44304148298006baba88a321000bc15f37670ee198932164ccd2d7b11224b647d3805ae454592e95ac48da6b0e13e3f5bbb2555ac48002f057cca87dac054a44819b65668001b05c8, 0x57c4842996c70a5b418ab61585c8293400a60007f8fa63a5b4005c2248aa56a8b12d80018905370ab32e12d10a6001892f057c485bb5db24ae016b924164c8489053228c387edc164b6196916c0a600092b805e0ddad7b2a, 0xa6c495f5c82425b1c28315e56196b2d7164aad8fb1b1640016b376b5eaf9620186f36e9528311f42b16b8525560c400383646249558005e0ddad7ddb556bc9928531fed80298005e0ddaeddaf556bc9625ba6f206192b12, 0x2405b18fb1b1620016ab817002c8b88ff692b884816c000b8d93b812e2d29a4970124b8859000062bc15f3766543ed602a5066af0bf853000c49782be6eccaad7853b90484b63850625fc590fa54ab6419831000bc1bb5db, 0xbc15f31206214db00b1030a947d3242feadd7e5c2308605c2b6f2400c4000b10a6d81782be030a947d3246ecb12dd5c80625c4b73430a4609c0ad42fe00029aebb90d8018b125e0ddaedabeb0cbc96a2d5162e158f326, 0x222a95b53686202b48935cb7a4955bb1d69c704c1af93060002230755a6100e84f5560002218555ab200e818160b1d5f2d0304610000455605fc00307b9c2c40004554c14c003180881142804500027418b2a2de141c1050, 0x5f82718f000676c7491b1b000c718e92362e000bfb075fcc4800015566a980bb5b656bc000185088b596f8fd5b0001559855e2b50001855aeb100004430a5fd55b075be3fd94af1306af000380654c9d718b237973979833, 0x66a001559852fec799a0006323eee0b2763c45090b0e246cfd92b1e0002b448b24666ccadfb25000c904e32400026c57375648000c2b1e64200195b1e1fa3fd8fad72e426d7db1e000c719e12363e00195b176363f8b8aeb, 0x6f4bd9722eb1fc5b1a0b42000e05c18906820007da9e566b19a000030a0c59c000600b698430962ac58298b1579675c0360588d656a2d8224bc189369642cd19b0ad66e000bfb3666c00089335602ae95b33600044490b63, 0x2e4d216e800706b5ae42e1632bd5940922e0d21a2800652b75a2000650b904734a6925c96e8005604415481b54a2c1652d25c8b2800122686dd94f2c35d63ed722dd55aab0895bd036d500d80003ab29692eb5c8d01a1800, 0x6a22bac732f6a42704fd9b606cb2edacc5dcd4d5c0486ac1200001a6a6d4c0003422ad85a9800698708909206c6d4400111384c50e100022445589b4c000c718eacc638002e71bf6946f5b536822ad2c005c85bae0d8c890, 0x2e41200001d090b78dfdce0a2055abda25ad7218cafd61a23046af711c2bd58ab81180015cadc5c66f457b0d15e0015eb471202397d08c1180016b5c802aac16934458ce0d6f3456822407f34864e2356ead75ee239a5b1c, 0x6902496bae31f45c8e13286983f8e1000554708de5ce6d4444e10005ad721c1890118d21a80922e4bdce109f6c6cb0902cc63a70800121248cec4600003a054242b4b6e1200001d090b78dfdce6ae23194b285c8239a3b46, 0x572da995852706d15650906822704635058e0009011266aae4002b1086ca95f2b454ab6419ab80003ec7d5af5680000e818160af87d8fab5eac40035958edd964048384708002d6b90055582b354d675abad2706d15a0890, 0x5e56195c01509023d5a2c7b9cc3429120242e0da2aca120d056434864827171b502e4d31940fe086001c1922566b5ae42ef682d219909213eb8da82b22e4d31940fe590002e41c257012047815bb6ac6c32f25ac0c488912, 0x66a001839852ff7398aad65ba611630485fac9c7fb1d000c5189b5c5fa0016bb2311ab740018508aaf9682d6000db963ac8001721758915aab86e7ac70006156b043706ac55a0005aec8c492b100070aedad606372158843, 0x6076fd582a002a2796989e000110c2984702b21c03353063fd7a2db2d8d040017f088bd17eadb5b6000b789d5803ec0aab35b6139632db000114c297f60ea9847ab4308ca4c1983000c1cc2dce62a6116b048688c76e096c, 0x6a4278000346d2d9cdf034001748592d96cc055672cf0680d0005d2b9b69cdf2e86d4bb48b1bd59ead81b0b2000a7959ab0380b78dfb44700c084f3815ab6fc5916c1feb897789055ed2596b3137cb31ac30e6b827800302, 0x3415cb600030a11155ad570227848aef692d296f9722e0c9c59000670614228445ee61175ae4680a95a12ca160a8c56ab4700d055cab311acb84f09b13c0017c09d57c5bd5ead503aab6c705037e2796334abb6246cd834, 0xced9e123246002e71116d0c408a12561eba0002cf5acb780018508aaf959acf5a6000c2b075d61384736e59e00022b07165739a4b6e694ae88aaa06d0b3800112380accdf9bd694a80001be224acce00000341e03c000, 0x672c95a6000088615558b2568b7d788ff696000c2aab59c2c95a2f55c2b62e7b4868c249a380030aaacbfb0708ab38592b4b9cbd570ad8b823f6e7b605a6b79741235e6ce5972bb68c0017692069ecb8000ff22c4458a2ed, 0x6a6399c5b5d00061555ae16ae000bfb07c24ad05912e2b25b03c5ce68eb09a98e6716d5400612170d4c0004430aaac592df5e2d2d6bb23698b59612c200012046ac215eb5c7fac2000614220452fead17b2df2e4d2448923, 0x6dedc4006122d8dbc0017f06c0d80017fb7edb40017f598db0002ab6cedac0032761c3e88ab606ce000bfb5c6cc000c2ac06ca00022aa56c8000bfb256c4000bfb5e6c200199333b7ed780017fc24ad05912e2b25b03c2c2, 0xec1d80057aaf69b1c10006eb261bf37f00011000b77006de1be37e00027418b794a85bd04b7b6f80004e8316f25bd2d2198cadec0030c53ede4002a7470de0002a7484ddc00002bf924a5f4aa504dd40017f0f0dc80017f, 0x4d4001fe282aeb2493f5840014de9c2869240019c386088c1d22a5d4b6e1d0fa258d0ff0002a7486e1c002a748a91400338088de5c30005cad8287b821c45583b39378e39ec00be114e11d596a70a000c2aab7f8e100001a, 0x9467380037f6e239dc58a20f961e11ba439c7380001e84708c00386b0f61c001022310dec3800c444608c000c44408810000b02e473b8b6de001b78585a21600001a0b016000583b00ff1415849249a93f574b0a0030926a, 0x52986ec4800a07406c3d8800184931d870012628d27a60cc016d6126e42c9aab4b2b24b96a2d86fed8162323330649ab9726bad259a89162c14c461236c2d89bb3646caba8c03116ccdadb632d6dad581b1f570b615b79ce, 0x50ca22765394f76500029452b542c980060ece1c3044b23648002a7b236440025b47e95ec8d9100087d09466b2200022387b200030926a4d95e6c7800929392c3d8d00186b0c58c001626c54e450d862c48004f1856c5000, 0xb2f63674cf5b309a85f800a1f4313f5980004d89ab60b2e000c2bddb2c0000f3dd7ba0028d51b4f56540049866ed5711e1239d85ec4589b19866c6ce49ea9aac7a6caed6413dd92a73652c9a887f960ce700052964e72d80, 0x39c738002a74808fea71ce0014699b8b25b0d5daeb4b588d819ab065a8c8cb93495b4c00489236c4ba9b33616c86018b08c6cac45b5b6c65adb5ab036c244b8acb71c46dca4c1ce9c4ed45cd954f4e2f0b8bfb1365ac6619, 0x70cce1245a7000112d2da6000a9d15da5000c1cf69ed000ce12c5a400153aa6d87b460002233870cc1ecfa57425682d0800088e199c3076f095104c64b4000153a3fb3e00183a09b3c0019c3864a9668000446f166400044, 0x588d819ab065a8c8cb93495b4c00489236c4ba9b33616c86018b08c6cac45b5b6c65adb5ab036c244b8acb556e388db93b54f585ec4589b198654458d9c93b29c9ceb3366acf5a1b47542d2264b4137cf6da6b4f17ad4000, 0x12248db12ea6ccd85b218062c231b2b116d6db196b6d6ac0d9bb0532b3849b9003a74e1543d85b5400311e12c2f622c4d8cc33636724ec9ea9aac7a6caed6413dd92b294e6c9bfc51160ed480017f4699b8b25b0d5daeb4b, 0xb5d6c545cb9b64002a7d4d4c16c400612b476b9495b0001542a8a65b5c00143287a7b4ead0dad000a1d4329452b49ad6000b07601415ab000a199b8b25a946983355b516a4cc27a5b0d5daeb4b588d819ab232e4d256d300, 0xc6183829052001b3539b6c83a21db70014de9c99ab6c002d0d93b6960d415b5001602bf593b680027c553b0aa56d9800a34cddaada8b529e8592d86af8498012e2b2b69b95aab56dbed6287a032a6d6da3b616cad5000, 0x2e4d256d30012248db12ea6ccd85b218062c231b2b116d6db196b6d6ad469aada8b5280ccc27a06cdd829e1225c565b8b729c96ceda803b6d6ddc2c43a75614149b621239edcb8b0f8e140017fb736e4006122d84b9d15b9, 0x6d8cb5b6b5606cb970912e6aadc68d0bfb516a53d3859d93a14353db0aa1c679410d5601c4a9017368ed74bd4c4a2d49cb917e0000d06a0d4002c0d8350f614005aab1ae15c280066e2c96c3576bad2d6236066ac196a323, 0x8736e5291b68e89480033870c936d400060e7f9da8005ca1a9b01415898489737176b616c007c4e8e92dc8033aee1400337164b61abb5d696b11b033560cb5191972692b6980091246d89753666c2d90c0316118d9588b6b, 0xd4e245c8a270a9e8d4a29a2eed6d42529c40826fda9b4c0800004470cc1d9c5a9b5200153da9b52001181fe49b176d4800630c1c10020000080109f07133766f8b9040002714e00402e5c48200000d97286ac24648fa87c, 0x54e8251c25200095104c6141200153a3046000311a86c3185c5fb37164b61abb5d696b11b033560cb5191972692b6980091246d89753666c2d90c0316118d9588b6b6d8cb5b6b5606cb9429e1225c565aab716e4a1c67941, 0x6465c9a4ada60024491b625d4d99b0b64300c5846365622dadb632d6dad59aae2350d8630b820a754f6ccd9ab3ce168ad1749f6a901c6104000022232b540019c24f49e00183b8570a0009109a062de51824d3fc949c2800, 0xc24d0ade32834e642df2d568b704d38000b02e473b95b7c000c28586326a0c88b91cee56de0004d49aebd5bb0017f24edb79fb3e9325ba0017f24d5b7000e182230767094ad980017ecdc592d86aed75a5ac46c0cd5832d4, 0xc2415c5c12e71469c0001a0e43e0003072fe616e73155686102c6124f41e2c19a764eb856d8ff7004b8751595ecd4c7338b1d4000bfe121fee00970781d56f87c36f1d4000bf878c243fc753806de564750002fe6143c184, 0x5a2b944e89a59ac15ba05213eb6564aa95445b8c08fb5f0b34000fc2de3f00017f1f1848971507156f00001a0f21e40030730a5fee7315568611a12f664eb6c390ff70069c000721b81c80001a0e41c8000722a069c39000, 0x5cab447e018b9c060003805a2b34188180a4e04482ef692bad54aaf5805c6ed81503ad0d7eaf2038c9c0c00059ab240c381122bad54aaf58176c0ed8603000182b765b21447c81854c060002c902a0755305111cabd82800, 0x8004807b3101ec0000f3ec1f2000219391d40003c0795a20700030730b7398aab43096eeb75791d55c2ad58253b596b18185aab86e0818000c1cbf8441f0cd6e7315568160d38b91ce375cd879b78e000c1835be3fc0c000, 0x30a11175dc8b775b93d583039848c22c81eccc1c092e2b2dbd7aae11243f56f81c000c1c221856dcd80752ebb909eac1dbbadd5e42c612590cc1c092e2b2dbd7aae11fabd1711a818ae205a87d742e90d89d011623c918f9, 0x93b4602c5bab773d2bcd0fb0e990132019ef54ee72895215b98a984568061b02eb038b2075570ab5609c095753b596b18f81ec2e46edbc038000221852fe1617aae11fabd1711a832268c628e379ae383c8775ca3d800307, 0xaaca1964800a2f6defe2733a137eddcf4af361d4ecf53a0002dbe1200563e7ad874cb3eaa92903a00019c386088c1c012454ba0052d3771f260c0021944b19c7c80060f739001ff6d41600031860e614bfd17b6e004015fc, 0xa64a56c9d53b3e95d095a060a0002233870cc1edbe230077f30bd89b18b26c6ce4a653ee7ad8f9be992a9d9f4ae84ad02fd0009d93ad835e40028bdb700600941183a6558d371d0a68b253bce8520a4e7d54eb0eb3400555, 0x9eb5253d289b0764dba000b6f84800dfc9e93e9355bb51337db7b05000b36dbe12a2e00efe55aac7561372fd4f560d82a8650f4d1a1cf44d56ee6fb6f9f56857e800aa552532b6f00161d4ad266860002233870cc1ec6ce4, 0x9f74cad0dc400185e72e19b84002db80160aa26c3d4eaa0a31f6555b04dd2df000524a56aabec000b36db8015fac16c3b7e7d89c2742895195397e80060b556ab3747d8002dbd87a2e006fe374b1f37d32553aa0a25ba000, 0x9a94e57ab7c0028bdb759abc97edbe9f1712b1b054e161eaad536e8a56c12fd0009cee25879ea9a94ed79b880027a5524d4a3ea4dc40016df11d17b7d58eac273c2f7127a4e44d5862b8286b7c002dbe2300761f0ddc2, 0x52b37ea9d50172a26de5651bb71c005b7004740c1d65b7d3d2c3a8eaa7541485c600145edbd0f4d56eedf5c4af544654a735015967637eb8a0028bdb70029aadddbeaf559254cbd306a02b858d9c93d6a4a7a513606c9dc4, 0xb8c000bf8782b2ecae48002fec1d8c1851f145edb801bf95c2c15c74d563d70cf4af343eb74dfb8361d4e82652ad8254553aa055d40a899cb594750f6b8e000bf985b6e1c97b6122d8006fe570b049aa7a579add61d4ea6c, 0x1119c38660f712b75b79e961ebc803bf8dd25f5644dea3aa9d50b3e95d095a0a68a1a9e28850360ebd27697298aa2a684cf37dba0002ff6df0912e62a610b65171f0542e35c7b935bac0a6ab776f93d57a9eb2a6c6a80, 0xa7b4f9445c500184b0a5c4001855ba27aaad680006154e2dd000583b029e57e80060f45c0e05862abf6e2ab46e8805a081c00145c0e058b6e00ae35c49e961dba183ac8a3aa9d50520dd0005c4a1edd2ad5824e09daab374, 0x1f42c186ad965d71c66abb7b8bd4598e27f4f8c780f11e20007f0f16c052078800a9b53ca4148001888780f0000304612f7b8e000c2ab468261193b1d1fe23c8a0fa2280018a313228450002b4682612e0adb64e3fee3000, 0x30a5fd9c04411e4fc461236bc9251922d85d2151d5c9000c1cc297f6701118aab4402d04c2130b8cbad643302283f57a2e232eb4ecb8f15c62496f1236bc48124a3245ac422f9b13590656c800088114c28fd5e8696cb93e, 0x7ca92592a3245b735bb48512c8ea1923a000a9c4b09600153ea88d6b9a000c2d3c5ecb06e38cc7c772c6aa89a4b730000d51af53ee580030ad259a88f27e6115a341b82b86e489158372ae38cc7b9724002f75ec2eae5000, 0x25b72560dcab8e331ee23a000ce0bf84430ac1d8c33511e4b44888c246d7924b2545ab022fb110426c8d6ba1b92001c31856705fc2234966a23c9f984568d06e0ae12ac4e14053c4caddd2d5c924f730488e218823091b5e, 0x4754f272a884740017ea705e55593d4b9af53d51d56e528b66a3a89b920014a296a9eb640031870cce02230730b715382196ee9698aab4402d04131845014f259288a60b65b02d76477059a9385c2b6d9388f2e44fda4a3a, 0x1e2002bca6c4cf3d546d47a8898ae48000389c800dfc306df9382fd5e52e6d05c4c473751d271b935e6b726cae13d546ad9a8ea251d0005375eab84f5b8aa35405b1a4aa26e48005e49c25cafdaac9eae2dc94d95eebca80, 0x6477059a9382acb856db273525c8c91a46926697b5ca1bc3a1fc19a000114bf8911c431091b8e64a1d952ae53346542c862792668003070886158aab4682610ad930b8c45175ac85a63f5982f45c465c78ae31bc3a05d3e0, 0x4c4bf6aed70a443c5b02d73357059a9382acb856db2711e6a4c91a427ef81728767f0155e1927b983886238e1e2000c2ac1b9571c663dcb98000bfae579a1b033bc375849dfc0002fe1643d3cd7c0000c2ab4682611b02d7, 0x15eebca9cac860d385724ea9eaab19a000c618397f62aad100b4104c07001802bf89c91d375ac8dd1388f82a171311cdd9b77254dcf551a996d88f1aa56847880030ac62d8a65af5596b2315568d04c25365014f292a90, 0x9ba5b18aab400600941183a68a069e069ba17440061225c501d65d0000068348690018570b5cc0009c6fe57a474fe0c1a779b75925cdbb5335aeb62787f000138d7a4d08e8c1a77ac95b14e278ad6fe0005704f49e2c0a3a, 0xba95aeea8f10018613fdd50014f29ca82ba80030a615ba72eec527a9a974c002714e731ae98002fec555a137bf89b26ee232d96eee65d1adc9e2ad5826fc9c2ab5d2a78a069ed305097440017fc301a6e85d20005fefe26c, 0x99400dfcc3373311cdb4c153944d494d89febcdd100186f0ebf800171253cbbb98a227353c52d8670de1d3340018c30762aad100b4104c070015fc1e32768c271334fe2e8e12b8974e6e4a797773133a81b149eac0a77, 0x1fabd0cb9a5340f443b0625cb768004f6568d04ab5c6772ee8315d9000616ebb3527e23eec0006c0b4c9f5d70000683706e00154eaa265bac00132a60a8b74c005fc9380067353c4cafe2e8e18a4f73144e23a9d36d305d1, 0x4e57f24e3150029c70f564306df9382fd335746ed26cb1f3da6da654c153944d2751160aab276bb4000bf844bf9271c15195faad1a09370035c2e2a785115ba982834fb2e6e9cfc9eca2693dd6aa41b8a55d876f765b0114, 0x5ca164313af1d80000d0710e2001b05c8261778000449ecad1a0bb7bb2d808a0fd5e865cd29a07a21d8312e5bb2001364f6af29954dce551160aab276bba002fe49b93800dbf375ac97254dcf54caa367e552b4377000519, 0x3aa795d4ba9000004011de3bf0b0ef80003d0b2160000885fefe49cbb526dc151962aad1a08013069c2e8afdbbb3d6b8265b8aa227e4f651375aa928d0dca50a5530add762ec932270d82ef1141fa3b17a1a5340f443b071, 0x28a514003182fe154363cd0d800022b182fe00948280a78dd55a0016c0dbaef2de2b6a98efba9bb3775ed0550d8ec9d48000ec18972ddd0001156f2a66dc754f2c2bbb20000f42b856000bfb1808aa99d78590aab943b3da, 0x93926dc15194e4c555a341308004010ec6eb592b2d361f0542e4a9b5013d69e26551b3f27b5524cea41312fdae148aec3a9b82cd49c156b8cb6d93aa66466a4b9192348d25f02e50ec1b1dc9453bef68ea9e58561b000622, 0x26001ba271b8988e88cdd1d83c40031860e072fe0264023c68cc9c4e576b0ac9bc4736eee06cc3d87c764f5c42995469dfa8e1b0005fc93727000cfc9eca2536375c43724ef8004d8a6ebc8ec0005fc22dfcbb585711cdb, 0x526a4ac19df0009e948d56bb20027c1836fca32b74b994a9e1795829e2a11d48000277f26eda39f077d311836ea77c005fc9bb88f0acdfb7604e7c56e4f156ac137e4f32627ea624c9534ef8009f000c0080251368548013, 0xbc00000f3e47c8000370d529577eef8001c21d4aab91bbe0000d0220440000d0600c0002cb9385a7770003824d95e53fa80a7b7680001a0ea1d400013bf83c67c4dd9bf27311dbbc2b68cefba9ac89ca7ea6451753e5cdd9, 0x30a556efaf61c431012313000079f3824000614228442fe1b83aab4308d04aa94abb8ee4300225ca092f03606477059aadb64ec4d8708f2e4ac8c02cc6accb6df8220005fcc2ab4682610a11141fab8aefaf55d2342e3be4, 0xb94341c4b13000110c2b072fec555a184bb8c4d70dc11fad81b72c85a6bd1713300a26f0de000222d6c7d16e676b71660926786f0001116d4ca8198b054a145c0b4211cc6c900ae6c6144001bc0a26fd5337d02a1440017f, 0xa3744711a724d936eb2579a26df9448759dd76a7ddaeb634f0370224006f1c02d57024c0a13135ca181beaf603635470aa573d71c0d8001c43106b39e6fa000bf8590d6c4c48b4969472ceeba2626000bf9850d61657baf6, 0xae146589a725fb36eb26236fca26e8dcc9f8a22c62657f0e88005fc1e33e000d19a269c933a6cac974d44cfc62600001183521592d728eb6353549a8b9726f00001a0be088003382fe114c2b82bf807078cf862aad000e15, 0x457f078cf862aad0012f61862789b8579b6c4ee8a3a306a42b25aeb62a3af00002fe9b2bc8750bf744001551c2e382f80003584b0992e17015c2f8570018542f937186e202f8002724ddc03e70013e2fe0f137987800a3a, 0xdce816a955bc0ee40d800a9d534a55e00005fc2204530b7f1d158f9b73e0008f17049b2bca9cac8a26d8d133795c93aa7aaaca32a706eb5c1d411315568612f00e21acdf5cf49d1869a16fba0182b5d718ff740000c297f, 0xa1d4ace70d80000e5fc0d83c70f0133be06e4dcdc9776c53c3a0ac860dbf5814f46680d8004e4a3a7eba00005fcc2dfc0383c67c315568005c101b0446f1d126cb1f5e689d729b6a703abe74ea9eab2556512a32d8d4e, 0xb469bb0aa629729cd3aa93b0356ac55e2000dfc09cf8bf860ef0cdd9bf27311da3b77855313a9752002fe1df9b788ec7da3c2a8ea8ccfc5fae8af08005232e54628aacb58d393a200098ad8d4eb472ea53294b049e4361df, 0xa9d68e5d294bc93f0eda73937446ed0130005fcc2d4e0dcad25dd34bb41a6888227cf7956ab8113c245a4b4a3a2788edbd63b6000bf869bc0501dbde500099547cbbbc8002fe4dbb46a4e5ca6e5153f2f1800bf93764e623, 0xa9353939a9d9393dac7a609b6dfc0017fac6dd401802bf978af0a824ef78e99262b6353ad186e974a52f24fc4dd55939d18937771c15dabcb5b29ea675015e4f100062a00c015fc9f004dbfba9ac778af0a82a6578d315b1, 0x4d8a0abcd4bab49fd32a789cb79c005c497762af30007ad61ea4d50b1e9926fde200151dd4db19b73713536f7ac0026ecdfb76ea4005fc6fea3dd4d4f6fe002c3a8f9bb36e5d551a96a514aa6753b60ab6277752002fe4fb, 0xbce002e25e6b98a76ead79bd2002bd37fb8937ac5268ae15b13bb7f001525b7a6552952eb82674ef5b1bf800ac77f0f137f7ad78a6ecba94d79aeb5e7a929954a4fcab49b93bde83c4002b255651ca525d5e800000c015da, 0xae09e1434f5a7aa5140544af299ef50002ff84b1196cc2b7309bdd2ba4002fe5e79bb37dd4d47b0e992a9de700179f0958f6df526c3de700158c01802bf936e5d4a66ff7a6f3dda4d8a0abcd4b4fea3e72a734f1466c1279, 0x9b72ea535e7b8976af55706fe9813c2894c553e8c4fbbd6dfc004d54f2a52c15eb001732c5618ae16093fa87af34f940de700004d8aab400600afe375ac678af3da15214caac5d29bb36d315eab897a6c55703c4001c15da, 0x60e07000dfc62aad00d81304c805a09e2306df93837f9bb37e4e3a9c4774abcd6ec2b4be9e58a474a06c153d4f2a125cde751351e93d870260027eda34c379c002706ff88ec7dd2c2b5c297d3c4f1556c0a836fe00000dfc, 0xb02ea6e1a7a5233f1bf800c4784a5cd55b40c4ee180060f73900cf8002a26d1a8c596dfeb858f6fe00000a89b46a32fe4df9381627ede7972a4d495826fe00001802504a4e4c4b94c4b2c002a75967880004db8606c00318, 0xa2778c00307b9c8067c01cbf988dbfdc3bc762aad5826e97aab1b7f0018553ca73a397a800558adc3c6df564bc6001ba80252168d312cbbc758eb2a725173f6e180060e07311e15b9c8067c001bf8a26d1a8c596dfd3c56e, 0xbbd7945bbac5aae20a10d6bdc306085ec00033867af6bdc002fe0f1741592f6800bf97b25d5811e3592ad2724f5466f60004f156af6271ac77b00055aae16094ea79a2746139dec000c1efe37f9bb73900d1b9374442c26c, 0xbf83c5d05e6ab36b94aded000c1cbf98503978c115fc6ff36e6edce4033e0018026ea98af62825216c6a706ebdb58e994ba4f17927e5510b07fd39c9d9e2da9b45e6a6876d06dbd42a1a42784e5ca23c2c903224d82e42eb, 0xb285cd81156c0badb75de5a6b78db83554d16152d9d2d62ddacb88114305f7ae33183fe22df00006155a3805aae044f1301226c1a4b4a74272cd8000bdeddef78002de27418b794ba969228f9b9cca9629ec3cd162f7800, 0x1ff114db800670e18223072fe114c2dce4033e000dec5137f1bfcdb006009414984c5538f9def5689152e81cbc69e26edb16ee968112bf23eab6f3382bb56b932a959f95642c1ff7cf27678b6a6d0a01ae5bd3f35e572c67, 0x37ed29a42ff2e2241709710001118397f08a61633dce3feda9b45bd5ca8042c5149e2a02bcb5c4d1260f9ab457e47d56dda0b35b0d827522b56db02eb6dd77969ade42e6dc1aaa68b0a96ce96b16ed65c408a182fbd7198c, 0x6b96f4fc9b7b897330c069bcae016a8fc13c35867a175cce755c2d136e000218c15eab8d548ff5c4b4400615186aa4003816dc2450b800700b95688fc70224177b495d6aa4e036a6d25c47e00003c5c4b8800222459599bd, 0xa333f1002656d4da6e210522d731c0618bca6dc0033870c1118397f08a616f85fc6ff3766ddce4033e000dec5136c4018025052613154e0dd7bd5a2454ba072f1a786ee968112bf23eab42c1ff4e6f9e4ecfd9e21b1b5368, 0x554ab30a42e002fe0f19f8c4d4b4bb3f200183dfc6ff3766ddce4033e000dec5136c6f181c4f17b6531b7b049e4361b7000110bfb07bf8dfe6ecdbb9c8067c001bd8a26d8803004a0a4c262a9c1baf7ab403978c111b7, 0x1e33766dcf80037b144db1bc608a6ad6eb0298aa706e3f2160ffa7a4754527eb6a6d12ed360754476f50aa655ca16568b805aa3a8d804f09c23c892eb1c435a09b9e1823c40017f0ea45482217b90ee6f02d10000790ba17, 0x5d6b4d642de06ad21529705eab847eae25d0c6d5db2e06a000bf985088f9c110d671a30461ae35be3fcb800060e61422844568afc8faadb9ce016ab811f827848adf6923fcb83271f8000bfb0730b7f00e5ce402dfcdbcba, 0x31061af636e000b789d65573819ab057e47d56abe54abcdc03606463ecdbafe066002d7b282e43f5c19b70005c2d12b536000026dc02e00002217f08a61583d4e0dcad15f91f55b7382c1ff9fada9b45bd1f8456f0360, 0x8ac1c2217f30a00c00802bf807009abfb9c47d0081b55b3e0f137f9bb36ef1822bd8a26d88f15057be4c2b44c553837035a32801b53696024148b2b6360e01b02d75746f6cede0b8223dacae15fc0ccdbb1e71abdae5813, 0x4ba9154125a6ef260fc1fd8cebfc00386670111838010057f26ecdf75378af3a626ea969bba8c5a297522acb3f07f633ae60015b93c279b04b44005fc9393f1301f90003c400e02c083c40001cbf980078800bf97f80e000, 0x88c615a3806824c0a11f37581241bc60b4400138ba0ac91140033870c1112d377706e0c003073f07f633b830013e24c2626fe001853800864e5898002704dee430a000ce1c304460eb98fc80300200afe5e2b1e9891d375]
private def t_0_c_0_2 : List Nat := [0x2e4660c9349728bd97509164a48dca0002fee199c307088c618aab40440085d5d17288e92ea4544a60dba8490420de3039400011583dce6d2a82f60002fe1a437140294edef18002fe1a4372b4b44500a53b7b8000183b38, 0x9bb37f0916c25c15ef3af636e2e5c4184000614bfb60bd8c54c22b4b82c9d70b235ae7e4115fcb62982a8a612972766f31336ee50deb4cba28e8c1b754c5524370d571ae50001852fec54c236056970593ae1646b5d9aadb, 0x670e18bfb0730a089735b1bf8982a8a619bc7e64eb1300497522803504dfcfe801706dd531529a969b2a4c45a6558d39d34b80c56e704e11f78ee4043224611b51840005fcc2b603f208afe203bd8c54c22b4b82b85ca137, 0xa969e5314d5026001c33380885fd8384530a7e6fe2e64c154530c9d62737ad88220060040125d48aa09bf9fd706dd53154ba529b2a4c45ac74c939d340d370027315366a9aceb59308e016a8432846ddc63a510461000044, 0x4f311400563ab09cd3c55a728002fe49c9f87e6d1d4e9757913c2ff0000054bdfc4e3116b25b14e46126fde75cc0026ece04cc61000002bf804e8ad1693382f04e071e33e4fcae64c154530c9d9bcbfcc22fd4749e936582, 0xc1c221856705fc22abf23eab55a5c15c373afe2f659415da4cdd380981b53699f880d6580060f7393720106b3a165835000e198c307670111fe5ce4b6e1d629e9939700000526187b12ea458b3270005587289e28cd82, 0x7581241bc6006a000223072fe61422abf23eab6e72d76c0ad191dc15c2c9d65dd15be5c9a49c0122da9b49bd11e48d7f31e672b2c00307088614bf84557e47d56b6056970570dcebf8ac42bb499ba7013036a6d33f101dd1, 0x2a5d73445b80ad1fe0034f74cab1aff4e74d0348226ea9a6fe03530937cb65a3ba579d312615aa27a951b717233dcc835000e18bfb076701118c2b47cf738f98690049152e822b620d679a624c13a2949fdb44b2ca0130, 0x5be002dbcfab0eb2c00001026a5dba8034f60081ad15b6f45e7d5bab4761c2c262aa149dfe2f213c7f6b1a8e06a002b2d6252e7f40026e4e75914753259227800001026a5d735635fe9cc1ae12bcd2e81a8002fe61401013, 0x9749e6c129450d54a775914037397f00060e0081a8f1c0f827058030269ed483fc9d173900ae600000409a970057f01ad18a2d26e7dacbc2b88cc25b1b5c9967e0587f8bc97eadf4dd7a146d585b29e6c10350007f6b1a72, 0xc2b88cc25fc9360081a8f1c0f8270580152edd5348034f6e1d32afe4e5592aea8d4f29daa956bb22a6ee7058ad8806734ee510bf80004470cce183813c2b88cc25fc9369968c2e60040d478e07c1382c01a7b002a5dc3d32, 0xb0ea5aa92ff0013d672a6a5115ae9e2865fe0028c2e60040d478e07c1382c0081352edd5348034f785711afd5fd3d672aff5114f13fa869755ad39276ababf800582ab49e53b4baad6a6d7f800088e199c307a30b997e813, 0x4d47f6b1cf451d61ea9aff000111c333860eb98010351e381f04e0b00204d4bb754d200d3db87a30bfadbd170b0bcac8aff5fc0017fd82ad89aa7a56bb0ea56a9aff00188f0baffb0360ec4d8cc336367255352abfc002ff, 0x9c93b14aa01aa773ac8835000111c333860f45edbafe5cc0081a8f1c0f82705801026a5dbaa690069edc3b1eb237382c2019e33b2c2d95b055b143a6aad6c78002ff4f5606ae5834e74d14358d9c954d4ab1e00156ab6273, 0xab960d39a6ea692e652a865e4a12724e752ab9800001026a5d732fe06ac781a80088a9c6b255a4e49e28cd814f4c780004470cce183afe5cc0081a8f1c0f827058030269ec00a9770f45d8f275b03572c1a73ab54d14358d, 0x9b936c09a5b70e006cfa57b23738ffb6a6d0e8d629e988ae8c0009d062de6cfa573c315e2280030aaacbfb0708b6f47c2b41f84b8a81156c0bad69b6e5bcbcd532a51b6e283eba33ca77a2bba300136e6e16c5fc0013d581, 0x4641c99835e5ea2491900054e8f91f00054e8d91b000c4443c87800c444788f000c444f49e80060e112e7315568d05d79416c04507e8ee5e8644d1bcb346000bf869280ebed10002fee199c31860e112fe0359329be4eafe, 0x9729be4e80152f58c7c0034f74d57f4dc9b696dc38024037390fb15568d0497150b454f4d186a5ca199d914527a47887c6846c8f919360b82b84d38b91bb6f1a08005561118397f30b7398aab46823a88a5c6864b61642de, 0x17f01acdbc4726409affa318568baf29729b9379fd5fe002fe0359b7264018134f60054bb1ea2eb9aad2733fb58eae2759729be4edba7473a17fb415333927ba645fe000223382fec1dc32ab30b7f01ac990269ccfea75, 0x3546b4d64df3540029d53b41cd04001b536c6d29d9b60001111da3b000ce12aa55000111182ff00000e8ad1749f6aad9a030273d68426a06a00183dfc0040040181352e9ec1ac999b6bfdfe5ce4033a2e1a90a2f6e82c013, 0x76b6a17fb859256d92aa3b8dd4e4149b6682425075b98a547cd507e47f54ca5a640deea0e1cdf3241f1d1bcc06a000af9af7daf300004d798e8c0001a0de1bc0033870cc1c2223f47e00153a3f3588fc00257425188d6000, 0x97aa3945d32abc9b5e6000b076013a3a3000a56c9d5347e424000209c96345fb37164b61abb5d696b11b033560cb5191972692b6980091246d89753666c2d90c0316118d9588b6b6d8cb5b6b5606cb95bb0536aadc709035, 0x6465c9b02d86aed759aada692245b0d15b54c0091a4f004b11b12ea6ccd90c0316118d9588b6b6d8cb5b6b569cb49d01a3f213542795834c8ff25eacd51c424002884f539637000a78ed6d42ff212e8d4452747f68ea8264, 0x696b516c360588c8dab9726bad259a89162c23091b616c4d91b2aea300c45b336b6d8cb5b6b5617e082c6ce406b4f1e6515a2e65484a0e33b10d018139eb42135020000082c6835a78cddaa8bf9c8f328bc6e60c2c96a34b, 0xa64d76a9d5052110c0026451d2f5ae8000897bd66800a2f1b9434e40053d67da6a503422bc8356ab7005fd83aa6a5484800670e198c307088e1ec8dce4b6b14f4c4517e002c85927f954ec1a9506a0016d30060ccdc59355, 0xc245b03c0e66a6e2edb00050d4f084d178dd39000802886a56c9db6aa7421482894d5572995484e6a72b244300145d4353c8dd3928a8010057f14ad93aa6a41448bf5ccdd6b9262503516a42674d137edb00000200ac1acd, 0x2406c588046000489bb2c353ccf9552a65623ead783069024971adc55aab088b0408d739570300003edb703058eb4818000630c1c135f0000614755ef000aacc2ac8bda00155dc1bce000c2aab6f5744001855eb70c0017f, 0x164d54ac92eb6d70ee8b571a0316f3b60bdab7af7942690f70490ba246d866fa4fb54992a9d50520a251fae6be0118848002fe110c2aab08ac1d6c6122d84bae0b886c0b4c5bb7609ea95680336dcb207d0300facc091ba1, 0x9f69aa8427bb1f37d32553b42489550b16aaab0ec1e18aa4240059ab336ad4ad93aa6489555b5162d55561d83c31555700060ec6162aac000e199c2575540002259f244001434e4a2f45400802bf8083094eca7842621ab4, 0x5172e484800b35666d69225542c5aaaac3b07862aadc00139693ac358600272a7a006004012aea4eb0ed1d93aa160d3229397aa2e5ca6295460d66b555a400148289a6957139ac300145c01dfc50d39084d99b34ab93d4f5, 0xb1aa51436189e985d3527a5874f540585af55dee03fc6aa4240026a52984ad5adcaa49966fba94d69eebbac300145c018010057f084ce54f4b4a7a4e49f49a961a82b57616932dcaa55253dd75aee9f935d239bf2a549260, 0x4fca66982c3000111c33389e9391d4dbb50ca1e7153da75695243784a9202d78000397fe218000397f40e00050f615d1d805214059f000a7aa1d73304000e8ec05859d0a41730004f4a5a802d200188efe00200745c84acb, 0xb76ea6715a7b4d13daad9ebe317af900060e7c2f8800b4d69ecd59961214ce49d889f13c0027b4fd5d6da80052988ec6a86c3185d694f44d44270930467d4e961dab886b7300d01aa49b6d42ff4cb6be5e27b51f5d6bbd64, 0xb2164afb00070cce2fadf500096d2e575bea000901161f4c42fa00008ace6f9800088bd2f9000c4784ac6a9450d8627a6174d4b4961da3a9e9965e28f5154c2f928050f616bd577b01701fe3555860013553da75666cd5b5, 0x97968ea7a8abf4002c8592b4753d30cb9526a46c2dfa0016a17fbb548690c0030767011121a43000a9d4fa1f48696e31a43000dc54aa6476d7e400553aa1522fb1cebeeaa911d758cc912fc0000889112200060e84afb800, 0xbf4a1d400baaeee2c74585b00ff2fa8004d4083092b41644b8acdb66af79d6f5edb86d20491236c374569b60240c92f9ae96c97d07edf2302aa19636d6b16f5aaac3212dc5b94e450ea01db548aef64121d1aa029eac95fa, 0x16001c324748e001c35f8bf40031111dbf0001538981300000d04008000135020c24ad05912e2b36d9abde75bd7b6e1b4812448db0dd15a6d8090324be6ba5b25f41fb7c8c0aa8658db5ac5bd6aab0db8b72beb7e2fcce4, 0x8e7110201870595d53ed37b42f327602c000261fa0e81162add24403557ea1cbab48f37ce3d725217ec26a8933c965e73cd87e0b016000acb58d4e3ce000e192ca59000135e704d0012e00e5ffc0380c05e05bf600005e06, 0x76a8fc200000418495a0b225c566db357bceb7af6dc369024891b61ba2b4db01206497cd74b64be83f6f9181550cb1b6b58b7ab957631061edd829b6e6aab0c84b716e49aafadbbaf5525db28034a88ce71a8451392c9df7, 0x5bd7b6e1b4812448db0dd15a6d8090324be6ba5b25f41fb7c8c0aa8658db5ac5bd5cad55619096e2dca7282c9e97e6a9d5008146a87a7abde31426df67115d2bb0ba978a6139d5fa60a253f534058000bf86109a002d42ff, 0x5d2d92fa0fdbe46055432c6dad62deae55d8c41bb0536dcd55619096e2dc8162869c97e6a9d5039caaafb8409d9686495394aa8eeec0d0117191c49b61756e43e87b9be0b00017f0d622c00020c24ad05912e2b36d9abde7, 0x24774569b60240c92f9ae96c97d07edf2302aa19636d6b16f572aec62014db737150d3b2d0c92a729551d8d027c22e323b17126d83edb90fa000106125682c897159b6cd5ef3adebdb70da4092246d86e8ad36c0481925f3, 0x6b16f561b716e41f6d1d50bf33d27254f4d4a1855d41a7b4e93ddbb952ed945a929721f4002604c4986710ab0000b1aa87da7b4ead087d000425aa840beeaa8592b404184897159b6cd5ef3ded5bd70da40926c2b0ce702c, 0xbe4d20491236c248192364be6ba6fa181550cb1b6b58b7a0b03ed53bf339280a86b50bfddad3da756cc16000058083092b41644b8acdb66af79d6f5edb86d20491236c374569b60240c92f9ae96c97d07edf2302aa19636d, 0x50d390163090a6b0c84aaeb33668ec2880fb3aec427a0fa000163090a6b0c84ce5a7b4eaccd9a3b01f68d5014f4ab8c380061214ed42ff39f1483e800586424106126e4ad0593552b24badb5c3ba2d5ef38fd6c0b4ef6ade, 0x94f2ed40d8aa733554156aafd5f13d28548f39a71caf4c0964002754ec9de8e24700184b0a4a6928dd0e70004d5381365c44ff7564aca7c2ca754d9aa9416deb026d36c0014da9dac66a8004e89f09f933575ae89a8d4000, 0xfa00161d5330ea1a722956ba990161090fb24a9ccaea58a21d1d80b073e0d42cdb809f9d25740fa0012cba4aea9aa5329c537591d20004fcd566629c5334bdd20004d69a257b550015debc26a9c09b2e21b6965250e7615, 0xb7200184853b20f30f4c448e6001c33380889361fc4400073d1845487e0019c3864b6f30003090a7666cd1d88a4eac0028752b391d200058754c84d279d0a1a7253c52aa21d1987000b0ea990930ea1a722950fb3a2e2ba3, 0x4d41f40051aa029eac3d80aa6a570000030eb0ea982c61214c84da85fe73dd5c92b73526f9a6abfb3d1325fe000c2429cdf9c57e6fe800088e199c248b4b7d4e4df90008c0e7a4d89d7d400549b1f7cc0027e8e75d2baa6a, 0x58b0d3f20c17f2728fd9350d3924e00061214c5fd907987a68fc9c50ca229cc9c0001119c49c938002c1d8093927000574aea9a90600060e830c3800058b0ea987d30ee92ff51ab113e280e004f4abac1c92b809faba575, 0x9bf33531126b2c2e05d5c3c0800302602c04003110eb1d6001539762ec0002244588a00022614c340002959d6b227418b7914984c3f30cc280002930cb3e95cf0c5361800153894c2600183a1442800143287a757f80007d, 0x70c4622280030a0901200070c2a45480062a2c50a3090a678555122c349aabd5bb611675acaf062c076334451105a5c21762be3ae0e604520652b961d0ec0b572b6805c0b80001a05a0b4000457ab87400612bf781b01443, 0x6159141f00061555c00800001c324c498000223386185ec002a72f62a400315162851848533c2aa89161ab3ad658b30803a0bafd0a90497be228eb6c0e131216987507c7802e000c1ee761f2258900036a6d280f0f800, 0x4d55eaddb08b3ad657831603adc8170a9130e10bb15f1d7070bd8241e1812fd43e5206512640089b8747341f5421d816dc3ba2c9312b685440b40001e544a88002a256ec2c471115f0a88002ab30ac671280055661550aa1, 0xa1e9aa7aa7a0fa0b084820bfd3929cd9305b5d53e569ae4a4016800bfd4e5354f54f55eadd82d4fa9f257572886a4300e02c0c0b40026a9eb6eea282d526a12574434bf8065f28905a0018a8b1428c24299e155448b0d27a, 0xb7ab942686b040000c297f0861aca13ac0d6002cb5ef2664c5b02c4b6ca8b120ccba234a04b0b000615512a2000079f0aa200188898931001888999330002c6ef12c201891620cc18b0044c000c242e05d5c305c0028d2c3, 0x5b92a6d1db0b64260006124d563d3627baec0b40002c62a2c4c3d1a0fac258b30858642410371c2527287a6ab773d6bd27a05b2f66c580b06a7148285b475428fa14516a1a5cd5ea729896682e130c2c62ac42237bdb5368, 0xb33669848533b0262a85a355d64d3227a97ad756e28ba5eab800623b0f86ee12dc000c24299225547862a8980000b0100985b89f93da0c04000287dbb75338a27adc0000828d07d58784816cf5b6a9ea87dbbb56aba72287, 0x748a2a5ed4f4c8ab80007d5864268d0209313b1434e5a7a9eac2b04b4754131293972a3145d34aca9cc10000a341f4163090a6b0c10492b33668ec098b47541574f4a9e9a855d4194a9ed4628aaf4f38100005860b03ec92, 0xb501f57f9cf2f7542d1aae616e8df0c00a01399aed5e4db2a9314a5972a0d57000156a465cc00000b0f11a7a8dd85e72d3cb13865f08005860b184853212082d407d5fe73cbdd50b26e927253d50cc2c005a3518a2e9b565, 0x586001bca3049b201570001f0370a8392212000bf8f81f000148a6093d2e53828b5155943e8005ff6a184bab0a673c16000212b0c163090a61f4105a85fe73cbdaae75747d434e4a7364d443a30400016182c61214c84820, 0xac95754c29d4e89deb35494f727000554a9e98545a9597b270003a361700226ce6616001d1be14c49861f4bd51d1340055e98e9b61f00094b2e541be1000a3145d64abb2f53a2934c333484cc7b4f69961b0b000ce0222ae, 0x5682c9c2959162d1d610e60fac2e8030b0016ddd1d50a9d27c3ece69ed47c16385162d1d610b256966accb0b938f86c4cbd51d57936d63b6c9b14eca7616002a4d414f76d8002604c3552c4800a9d542dbc9c51727938565, 0x9ed40185affb50c2416053925270e7a7c2f7812fccad4d95d6a4c73c4c002dbe044c32f545a8e87d810005b793d36e5ca708872fb00e024e959b03604000a0d44538938000105b7747251433725b347e72d50a9c9ea4f82c, 0x746dc85930905814e4949c4f98a26dc43bf380701629acd81b140004da9d25f6290002c98a8b1700c258b1116d4da2deae522414d3092c97aed945a8ec4f0fa6f5f9c50000bf859c4e000105b7747251434e54f527c3ece6, 0x5c2268460911340004d2e455a6097009a000114c2aab57cb4152b76164ad1a5ab8060b2091ab800061130589aa555316a6698f3314762e00133a68a95c5a00315d634db8b00000198180621e2b000a3884d64ac29b715000, 0xb9ca987d88d57a2bc0009d57e47d56ac82de1216334411ac65a48910682340034458c0c56508e694db8468af634c657788d000afc8f81b3c45c1532b511a6f5738fb000115559850882c95a2a557cb419cab86c17047db3a, 0x2e02591f1793048f4ca16b8425a4f2c4a8b0958b800070c9592b00030aaadffa3d0002ec6c3e530400153a3d2f2001539792e0003110f21e40031114d29a00311143286001c311c2380031111c2380002284415e3ec0016f, 0x798afc58ace4e847c4d0fbb3ad64b818210e362161cd2d7150b4b9805e15a31bf43f4da4df2b562cd82ef3b62236f5b40d8000114e02b5000c602b056000c618382f05e000c29823040000f3eb3040009891c28653479433, 0x212a7715d494da9ee63d75aee9a58d49e57a001704a54e0a654c5656340013e27d4fd4f97000094e9b2a4db54f74c2baa9857a0013125f9b6ae00062b4db31e72ba35ff6a253d644d8a2e26be1a9362533d754871cf17590, 0xc5cce9cc11f4e87347d9702e0001368e65ff6a13da438e699ac83cc924b39cc4ad9b63ed3162e4e86086f087588fae1613011c244e6b166911509f1d438f090e680030abddf58000880cdcc0006b2ddace8fb674002dbabd, 0x39e93629abd000e18540a80005fd809cd000614e11c200061421970000398105b7747251434e54f527c3ece69ed40185b72c558af1626d98e3614eab857b5264927e2e15d46c0005709b4732ffb5090e39a66b20f315fcdb, 0x670925ff8000888ad1580054e8ad16cdb456000105b7747251434e54f527c3ece6a00c2c6c5c82e07095a14b588c2184b15058c58298b19254e8890cc27e7357286f0d4e3c4b0a810afd06c000088af5fa000b160c40b230, 0x6ae5c961349162cd448b85246d864949c4aa8ed3e604456b0ed3bff9b636000626568082dbba3928a1a72a7a93e1f6734f6a00c2f140d8b86d5da3de770b7b56f492938d213e092c0848db0a554568ed61da77ff36c6c000, 0x5682c9a3c582aa565610e6726386120002fe1d62c000aed5e14044d00148edba7ca8a9b253cad53b10f166015369b67a56551d09000020b6ee8e4a2869ca9ea4fb0b0fb4027b4e6c4cad0591591b0b698334b5a8b61b0323, 0xc4c0001049450d48edbaffb50dca12599b340b1c2ab4164d1c58959584398c3c61b173cd3f27caf3812a492255521e120008b055470b93c0800183a01b160001049450d48e4fdb76e54ea1250e89aa02bda7e4871cea28b1, 0x9e8a3ab15654db8a800020928a1a91db75ff6a1b950ec4d1631453a89aa02bda438e62c55a0b268e564aaac21cce4c70e26001161b902c70aad059347162564aaac21cce4c70e280015153f57ba92a00912aaa77666cd487, 0x5ff6a24a5485010910a462b1727a86267c4c00291d454fb09000020b6ee8e4a2869ca9ea4fb0b5ff6a06c52384989b155454fc99ea4d7a93c1013ee2f1634ecc3d99b351846c00060e7f900dcec5e002dba6c94ea771629b, 0x50096ebde310016dea9840162aa8915265ff6a31326c94ea771629bc618be31214a4661f18d74c652b6ccd9a8c3898004434bf80701629c0d8c80027e4ce9f66dd738869d300e02ad581b1880093d43133e3000149aa9db7, 0xaee9652fcdd89a9b06c0005544897fda8c6537719d907992231a0005015e9c127f92b8cc00599b3521f13000616082dbba35ff6a24a2869ca9ea4f8d8aa7498912aac4d43a26e31501222bdd901b00019c386c638c40044d, 0xe1852639000c1cf9e380000826ec9450d89a494adc6ca013ed0fae9641e6488c6e001c1635b20f3244636001136bba6cc6a002c1d80520c2c00020928a1adbda85fee8d858d8528a5a7a2d2aa5254912aac4d4e940634, 0x3fe7fc0036a6d27d4889ff5ae304664013fe000c2addc7a000c2ab1c78001b536939a4595b2c45778ec000b137cad58b3606b7778888cf6d1006de8b75caedb13e3a00061575b5b000aacc281702e0016301711ecadad817, 0x5682c9a3ace6758e0c39595843984d6391f605f1d36a6d27371da296cc45972b605898f31ede7174c598731263e7fdb6124032cd12abffc7c0ca451788d50e204175064000bf832064000891216a18f80038603206400185, 0x6698f863c8d82e0e4c602f72c0c8002ab64f0e000020928a186c51a6169ea72a949e8a025025f9bb2b4196350640001049450c3625025f95b3768d30b4f539532c92244aab1ba949e98cd5c4feb2b36edbb72bec2fc58858, 0x9ca9955c2949fd3d2cacdb55448adbb725018cf1aa7bbed641e60bf9240c95f8b10b0ad05934759cceb0991fc7061cacac21cc26b1d1761f6da9b49cdc7605d14b6622cb95b02c4c798f6f38ba62d0e18731263f10600819, 0x4f554ec0295882000100d894146a4a2864bf36d85a7a9caa527a032a756844c417a229a53dd750640022c0b16e4ad0593472b2555610e67263860b800b422c6cd599130ab0ec0980000824a2861b146985a7a92b2812fcdd, 0x8a8000526138a9150000b256923d15e422610c6f3c3862e3fe188006b70c44e4310002c95a360c798f6f3b1fc84002bd5774cd904000b159c2699d0fb02ead32008ec8000183834c800019c3864bb8fc0004448b8dc00294, 0x29a4ef0e96b23a794ea1c7841094bcdde2584995ac34c764740038623a474006228b30848e91d000afc8f8b118e2222a4592d78747a48f56ad81e4111b7ada321800162dab0f911802b105d48f0018887a0f4000e183f454, 0x6b77b6ef5ef22235867b4824c744491cb82108aeb9790002c71c184799641402ce134ce87d81768eb08592b43b47718b34823a158932bac78ad4889306d0edade91d0002c95a3612468adffc5e24c0015f91f16390dc98f4, 0x23a0018b41f222ae5a7b5bbda750574913b4000c29793a80004fb206645e4003180880f01e0001638e13098459c269a3ac2164ad08e9796d4da4e69165cad831e63d0de1a8a594124cea0f191d0018e1611be426ad58b360, 0xd574ddf01700190058ace134ce87d81768eb08730b2568565432949ca9ead5c9230f60d42a7ea758ff1bb7250105eb8d77c83516c83cc30936e56ca44c374e18a5523a0f11d9da6c18f0a594156ad84e69e33b8b95d406f, 0x9416ddb92b4164d1d671595843984d64062c476cc574b20f30c22669b72b40b930222da9b42b5b7ad6d72e2776ce2c5b8170019018b0b159c2699d0fb02ed1d610b26c0b1191e422965055a8ba5762b4e69ff920b953606f, 0x6e45c2f79112aeda9b42b56cd6f50a9c15caf20269452b2ee48eaf907a385b6b8e8e584d1a43307a0000d03d07a000c2ad523a00022bdb15a0006c51a04125143032a02a5272a7ab57248589879f09fa9d441b078ff1bd53, 0x282448629cd5ca1bc353a810a58ce09da1d676800280b3ad655f91f162a194a4e588354c1eb806c0b10a594156a314e6ae50de1a9d40852c6704ed0eb07a001559857f6768001853827040001e7cc70400458162a194a4e5, 0x6e439b021d6000115e303d0003628d020928a18195015293953d583b5724942cf84fd4ea20d53b6edc85898702ec259baac3d97018b44dae95d62c0ad3ac0f4ed1116d4da0895bd56e05c0059d6b2afc8f8b1700d816214b, 0x622d99b5b6c65adb5ab0365ca1bc3538f6400015a0b22b2dc91a360bced5d610e6c088d0000b2568d2c889d6b86d5c7edf23b58951a0006b6dbaf6ade134d215d89224ad844e1da000d3dad1126c17209012567849400159, 0x7a8d19034bb8c450eb35bbdab79e40fdb86d2037df21c6248d03936c248c903246ecd91748d3302aa1cbc366585f00b8004682c95a360588c8ca5941bcecd56db57870758b92da6922446b0cf118d8491b626c8d9575180, 0xaf150cd528bac8c80005a6b4f8ff1b83dbe3180be00060e8941e8004dea314556506a0013d2d99ca0c8000d8a340824a2866e40ca7c501529396a9a7a88360ed5e379254e93f28502ec541ad845682ca26d748b0554aca80, 0x584399904c453842699b5a000a31453ce640002ff59ab336b2d6d9ea9a98a6dda7b4d7c62f0d80000824a2861b146a5001706560ed5c92a3f4e94a5809e9406a7d4d50098a4f4dbc82a165ca8c06a5f20bb20a297000b800, 0x4940022f469092ffd1722fc844b1c5c307902cca194d1c4f95ed80030b729e400054e8bd1780054e8b917000630ce0248490009ed34d7578c001c339772e0005261390ee5c000b16e536d2fc4fa9f5355a0b282ed1cace41, 0x8400018b3e65defec935efc78fec002ef1c42dc930247178f0953fb000d6de412d716f98004645398af20316674e5c58ace134bc1a3ac2c7125c2c5977b68ad95bff8e8929274768eead50835bbdb22d9909f7b6001c324a, 0x78d5ea888b1130d1d610b2568a09ed9094e78aeae2897b600141122b32aaacd098674e5c58ace134d1d616404bf3771c26294f4cd4e62b512f3937530b6a61eb95114cf5d6a2bdb7f6f6c003fb8401262f3fb000c6022037, 0x66d778b68008c97ef20316162b384d33a5e0d1d6163892e1613b0a38bd1d115a4a6571d92747756a841added916cc84f96d0002c95a0497ff9089642117428e1116d146000c2aab5c70880017faf95f43c1591cce2e10800, 0xa032828d5feb356667a28750d6ddb90b16b498b1c54d9fc4895525f1313755a0b282ed1d6733ac80565610e6134bc1cbb1678d446bd3dbbf6a25e726e4e74c253d3330e5b5fdd7250a28e2f22b840cadf341f5de2dc9338b, 0x68eb08592b45ff6a1e3336aa5525b7ca7212a3deb62c66c0013154d244aab1333600169ed316d55c001c3044670de12a2ae2da0001049402f6b27a5fe50ea1a8d4a0a02361ad16d4f40c84c41778d4446c0000412500bdac, 0x5395eabba7b02e00016385162d1d610b2568bfed45b17ad548912aac4cf5800260a469965390951f8b1eb0009fd279ad260aa4d68003866701124f4feb6298acfa57940935184876b4001573369b6cd8002ae9ba0b1c28b1, 0x4ea072732911b0002a6d4e51a070000021b09b40e5ffc0380c05e05016000014b84da36000020928a1adbb7202f6b143dfe9e9666cd0d8b50bfc1662870aad059347162565610e666d381ad62f8c261deb4a54e131c84d33, 0x8c48521280004125143017a7aa1edbca07472d2702809e8a5272c244f49b2873fb000a1db9573c6b1cd5a0b22b290da38b158439884bdb0016b80e2617ac0016cdaea9c9859b000b6f28136c9e9b69c221be187d2e6afe01, 0x50c05e9ea87b6f382504aa968e8c05a6d4e93686c336c57096afa70862fee79d73534360005895190c40002002f2aa4a286a7aa1edbca074636005a749b52d2703d67b6a01343fba1909717c25000bfed4589080489550b1, 0x824a28602f4f543d8366d6de72c95528f6e7a2807b600279ce34d29f6b9c2500010058affb50ab0bd9cf2f60019b020928a180bd3db6ea514b2d99e8b4aa9280c692571abfb00005c1049450d46a7727a66c00010494, 0xa8af6c002875008d2b9d454d30d800020928a180bd3d50f60d9b5b7038f6e18d27528b49ed80004125143017a7aa1ec1b36b6e9b53855fabc071edc31a4ea51694340001005897b68e426188005682c8acb7258439884909, 0x862c5ab1c25a1d13718a80469222bd5907b600133a9da8b094000d804125143017a7aa1ec1bfba9d49d2fbdb9b6f6c00020b6f25143017a7aa1ec1b367f753a938402f79018b0b19ca9e86c4258694d1edd6386d43933a9d, 0x2e0824a286b6ecfa6ec9f7b7396a727a608cf8002865295358225f52d549ed80004125143017a7b6ddeda947f6cfaa6b3e000f6c6c020928a180bd3db6f396a7527608a40912aa4becd93d00b9b76a17f8402f74d058e40, 0x656445b53688e0ad4d689b6b60584a40d128002a854e1a90340055181a8544a00054e0584a0a40fd1380b00074760e8d2939729b945d5b86c000100d867d25143017a4e98a4f4e5a7aa1e4fa7ab072f149a6e9730d0000d8, 0x8bb39af89ed7c22c53828ba695944a2acbf2250005505172f458b4759d901610e6134c584a4706576920fc7c222869b02c4c7844af60de6c48a60a8940001112047000190029b16162b384d33a5e0d1d6154f8bb18ad2642, 0x928a180bd3d50e3619f0945293d1401ed74760eb8ce852698a5ccdb5199069a1aa02e0004a2941b0081fda965b3376a925f3da0019f0d804125143017a7aa1edbce5a4e9895c49e9b7542d3da68690d99b27ab50bff1787d, 0x67ca3ad74a782aab0f64513930d0003072fe1bae72b4164d1ef02c21aafee0a80019c1a4a038f7f6000f6d61ac92119b33e000e199c25a66c000220d83da002b0d646ee360002934c53484a000a9b6c549cd2040000105b7, 0x9a95f94802051b6ba53d8db6e9d25009486936e1b4158e4a713fd43af57021b000b035fadba749a95b687a67b815d239000b035fadba749a92ea1b56da1e99dfe57486c0014e27fa875e9fe436000a371fe37b4f698be0b1, 0x59acd95a0b21f22c60ab4794f4cd61477adb43d3626752f5d4100008e4a02bd57752f1dc0017fbbf1c80058db035fa5d4d4b6e9d2502900402521a28dc7f8ded74a79830d8f6d6459acda0a8f986c001838f91f20025d581, 0x127a62a6fb0800141434c7f8dcf6d61ac8b359b2b41643e4a50b168eb086ac36a714ea3e477ab60014ba7eae91f00017f7f70d80017f0dd0d000581afd6dd3a4a09a92eb1fe37b1aa401028d1290d26dc3651c7b6b0d64]
private def t_0_c_0_3 : List Nat := [0x1256117adff0005fc34e122d8d4c67389b08002bf581b1b6de5d4d44e80827c5019d10d146d5b51d612eb5c07f929d5a0b2162d1ee5140294b086ab8f19c0800017f0d3728005019f1281475d6a0d29ec2269ae95d53fd84, 0x5049ad47d77b80ff14baf1a68d18002ab30ab3b092b41644b8a02f1646d21a5dcfb08b857880060eaacc2ab41645016761225d73affb46b08bd978b4b5aed316b08e5e20018384530aad05914059d848975ce574701b034b, 0xa909a93650ec880002233870d84ac057e9a16c2ffdd6b3e95e44643000a55494febfe00183813bff468ff201b9c804000587f8d325ca764eb602ff8004dc9bcfeb4c00161e7a26ac2563680d524e8996fe00100737e5e3a9, 0xa3493518274bf781805e44af95f666c434cd2a93da7ea189ab01646b0164e7228650f4eb230005b347d436459d7918002885075b322800088ce1c351a0178492db8750b2a93364350725a9f4e6508a4532cd19e73f93ea64, 0xafe9eb244fe9ff61f24800526a4694e48000e199c044bf6a5f2349e92696dc3da3c8ea1549caa9d099926a30c86a0d48d29c8e0024f493af95f666a669549ed3f50c4d54353d580b2739143287a7591c003866701124f493, 0xbff4f69f5d6b22a4e7f5879ff92a760bf5683f0828ea6d2d80830fc0005fc34e122d8ad07e64bba0e00981427583f00017f046095b4e4b0005fd5a069c245b1728fc0c37407e00070cce02224d46190f2500050aa0e9f284, 0xc262f8e3488480d78e5cdf3e8644e43ca922650fe3ef0a20030916c25c2e1c40a60002988c84a7101280018520a3a9b4b6020c4180004470cce1839850268072349ec2524d2db87bf781b23e0288733542e49b015fa68284, 0x3e8578e43ca922650fe3ef232001c3307556ce0c28442fe115a3b53568419676121644b95f91fb9c5b12db87026d0ae08fd6c0b4d6f2f45d0bcc88aa654ac6c28b68b3acb92c0ae364d72deb592f2c3d7284a0c2299d0c54, 0x2bc0015d8a0690ccc48090000a9d5215e000e1983b38088614bf84568ed4d5a10659d8485912e57e47ee716c4b6e1c09aca3a2ae8492b12e46f97a08f54cbb088aa5636da173b2e15d6f4bcae50c2299d0c5417c72ce34df, 0xa2c9c8c84a0a20002230759cad07faf4094b58b703411c1280018508aaad8384470cce0bfab41fed1da9e121644bae716c11ea99af1235e64452015e4b0da9b42e76b96f587ae5094186440a6c261280015e65ca944d890, 0x20d87cdf1c036423d53360223675a5b686b36f428ae59d140430a854fd61c533a19733cea9c54516990e34c33faa5d39d640a20019c386088c1c22985557701fe2ceb9d87ce02c8690d81a5ab420c9152ea5b70e04d485a3, 0x380c043a800c4785c8cd8d9d33b27ad984d43f00001340324e4f6231f89d1fe5c00a385c8cd8d9d93d6cc26a0a200178e182320002233870cc1cc28452fe3f1fe5c068eb3900c9ec24ad05912eb9c04d3a6462d924d2db87, 0x11e96dc3984929280962664d27ce79d0c4c53a2c4a7b95d3794005974272daf1231388b5248ae923180fe16e000c1c2297f68eb38592b4b9c3f0c24949409a679d0ca1a989300752aa9fe81d0192a528375df4d8d2db03c3, 0xc244b8b63a154d675acb874b7150e3613148d217899152168d3104a4b12613dd1fb0e7122d84a000614bfe125d73a280a7bb0f4ea9c55319e8353f26442a35a79cdf4c072e0835ebae8e51642e322001c318560e5fc22338, 0xb7ab943096ec245b0970a68a85a4254e99d975142a7ebaeeb0320687a4f54ca04a000e18222ab30a1158397f670ff2e75c059c701b01be11e445b435c568d2d3a51a0ea2cadeae50c2d1c530c55c63fd87acc5e6b218db2e, 0xaacc28b2568d816bdc118ab856116e00033c663eb0c8001c333808861555b072fec60228514b6e1c09a5d48a9d1fe5c0a34afee72b4164b39a385823e1d48361f37c700d908f54cd8175ac85e6446ceb4b690a95b4359, 0x4ab1163d0200001159c2ca3e400155985684744002ab30ab90e400038972c62c0938800058ac4222daa021f23880024c187584190c8d968137bee5ac4322000c396ec7384cc893e7126440003c099184c8800670c602604c, 0x4184b11b71b0f3d1a3290b473eaa7a934e89968d4bc5152e5310ab931389415bb4d7486a1cf7b80ff0252b4164bc55f8b1232d1d6733ac804ba9c11f42985d61353134bc18b18732271067b5b7d6720e89f218aa8ecb5a4, 0x4b000279ce34d29fa552400015f2bf2754580000b820a349e94b58d389701fe34759c7cc4d6189dd2543261750588e904ba308a42eb50151ca36ada01000616f71f30017154153ba74a20e20009a52793a991001636c0d7e, 0x5c800149a915255517200002e0828d27a40200abe22cc92a91008004b127952000088ce1c35fb52e9012db873092512c62e4c093518293af95f5434e552953ecfa579109600018494099934cce9e698930501b1355268a95, 0x940a6d3fca74d9376d3da667cd1948094a7ef2800501aa8a39a3000b1accd3f5984195d679cba940a6c4a501aa956d473330013a24c290a9f61e4f0944d33cd99800af88b2b3a855c9716b52805ce001724e3506a154253e, 0xa229fd0080002e0828d27a52d63500d0f9f14453527f9752827729b50b5f0e2637c7ea4319d4faa3375475a7b4ccf8e2000a3405c10296b1a805739c489accd3abca4fd3a24c2904d353e695874020031fe374195d2bacba, 0x3db586b253366d8cd404ddae769ed32e74718e2900d8666f2832376610e61ea800b86d1c6630879400183a196660002233870d5906c25a8be3600033870c1111c238000a9d1c2380009511c482470001422879a4b9c00495, 0x164d1d6733ac80b088f9501b82697831619d3ba4abc6a7433c3235b7d6721e41d13e4504890e8546da9b49cd5728a572c050d4879e040400128287d11402a6d3fcee7aa97e6ee33704fbdea800538a6e99bef00153ea8a8e, 0x6759016111f3e633c4d2f062cd6df59c83a27c832112546da4e6e3b83e9571f3ff6ccb964547461ccc51da4a6d8cc8ee1e78b879c002805397162da9b78d4ea9da88922002b0d6451316c006384d23e14dd75bec2fd5fab4, 0x4f497d5c4dd9b69a679a75ad7010f3ceeb8a7cd3fdd1aea336fb0bf6ece60f38009229e8f3d5b78d4ea9da883ce0013fc95a749b13dd78ab6001349e7c6b5d653a7f3ce000c3c5b4df57f1c2aa2457d85fabf0b0ad1a3ace, 0x77d77c0030708aaacc29712e20015a91259d01184ab500011559c04001745a38cd610f54003074308600051152e9faba9e700005c1051a3232825d5b73889eacaa96b1af54f3d4faa2a3547561ac8a5d34a62a7e710004ba, 0xaeef56fb1c400005c1051a4f4a5ac6cba9406471c1c4a033a2aa4f868d0d1469edac35919b2978f879d3fc95a66a031acddb4f69a2fa18666f54638cf6b6b68e42b583177c3230873031c0036a6d2734b8ae57001a8a094b, 0x51d546aa12255521ef700002e082e2a96b1ab4aa7d52244aa8e2618a7585f11db7b50bff134180017154453b131685a38ce58471000017040a5ac6d1a4f431f11d87b1185e7a54fc31755445113897169ddb518e001401f3, 0xa6810136d51ac2a3b23800a5b48136840ac955147647000115559856819180011dba2d5dea8cd5b0c55b209a6920c1ea80008a0c01800002e0814b5c583161edbcbab50bfd46dee5114a147561ac89b60c000a754ceccd9a, 0x92b85c912aac476ded42ffc698d92ccdd4be31c0058d7aa33ce42da6b761e1a5b7974a3723ab56d4da4e69715cae015b06a2823f8dec3862cbb1b2064bbeefaa8d542945ed5a17100033ce435b3e6c57233640c991dc2d29, 0x805ed9d0a712b21dea80054e2544a80070c29c53800ac359136aec0016370c017040a5a7a2d2a9f54a802809d52570b9225548b311a90b6f356d42ff4bf8da6e97100005c10296b1a31e0c3d53e7860b8cf45a553ea9280, 0x9cc9eb26623b0f85e7a54faa57554057aaef7d85faf12e2002c6db797577f23cf4a9f5493fa80c695df2600051aa3976647001546aa0402f6d1eef80002e0814b5382e361edbcba51abb147551aa8f54b88005ff6a0912aa, 0x8b6a426ea6fa607ceb756b4d27cc006333e67cc004a09e953ea92804bf377199f3a71256776354f7938002803e69febbdf617ed1cf9800b1b88ec3d88c2f3d2a7e18baaa0288d77bec2fd78e4d00005c10296b1a5c5441f3, 0xac359327a80ca09fe77599ca2df15a0b268f1c9611f3000111be37c00011328e51000de328e51000ca9bbe510005bdbe5ce13a0c5bca544b4ca962e51654000ec1e68ad94400511aeea5f28000a1f5ad34e4f00098a71a5f, 0x78d93400533a609bcf980018e05c10296b1a5c68d5954f59365d4a0323939469f39d13e1a32693db586b2297ae95d53fd38b33945be2b4164d1e392c22e200326cbab1b93946820a34646502629c68b13a9f3aa3475471ed, 0x4ea5c4000170405c60c51a18f3d287d8794064534e4fa189d46380002e080b8c18a349eacadc518ea5ac6e4d5109fe9dd11c9d61ec454f38831c0051a940645e364e0014681058dc314e2756174eb88e694ba9407cd4dd11, 0xb3461e6eda7b4d17b2680094005e5d1710414693d5c552d6360c53ac9d949f7d4faa556d2fcdd8300025058d51b4cda329c51d56ea8cdd4bf948000172e2082e2d8d5109fe9de4e8300028d0209e943ec3ca03229a727d0c, 0xc4d94c000170417154b58dc4761d6954faa585f0c288a776844c2f1ca40000b820b8aa5ac6d1a4f593711d87b1185ea7e185114eed08985e3934000172e20828d27ab2b716c6cba9406471c418a228053fbefa75935c1599, 0xc6c9f72a800b1b8600b82052d3d16954faa4a024ae179dc48955623b6f6a17fe34c6c9666ea5fc9a0000b82052d71726e52b6f2ead42ffca6a229d65451b7baf7000a9f548912aac4d950002ffb514a29de47a9f548912aa, 0xc678d53de55001664f6d61ac9945be6505682c9a3c7258595800647b50bfea8d54244aab1365500005c10296b1b936c3db7974a3653d34cab46a7727ac9a00146d87c8f6a17fa6daa355300d5f244aaa21a7051937671cf3, 0x9ed39b23da85ff7593e283aa35ac912aa5018db2b800b1b862f7017040a5b2acf45a553ea9495c2f88f2b4dd9c097f2a8005018cf1aa7bcac002f7017040a5ac6d87b6f2e946ca7cab468b8ca04f4a032b34651d5452fcdd, 0x6d0ad6deb60b90b4d5b9b237d138299c95782c9a3c72cb6002d35a74c497ea8d2051d5906c3330b13cd3f27caf796800587c8f6a17fd51aa8489556369bb3812fe59000082c6a804fb432b5a75cb0002c3cba0416368d49f, 0x23d161b536856b6f5b05c85a6b955b9570f46f829d9d578d64553931c6386e1e5c000e18550aa0005fc3d07a000e188f11e000c1d0e21c00161e504ddc8369ad3e3851b1772d5549f0d1934d641b0ccc2c4f34c3328fbb6a, 0x6d9130a200057e47cbb587974a36b22183091366ec3430f2f665284af88bd9f11ecb87de3a65d09894474c3b86062c86df2cbce01b0144c4a5046ab8f288000c2aab5c5978006221d23a4003384a2944004378ba5db2e800, 0x974a3696803040a5a9c4a7cae6472c58dcb3654b8e5b45d2826ee41b4d69f1c18718f5527c3464d2612b20d866c87199a1857e47cbb1444c33ce9fa2c0b08be3a65d67c955288e930c4792b43b8610e8c58f241f7ca3a98f, 0x2df739bb033b70ce4dfb2b066000c798965063c00256622621503286c0b4d79988000c1cbfaab5e6bcc000457a6ca00030708aa8150000556ca12b0009ba97d312693094fd2880093948148a96a9c618005eec9b9540bd87, 0x9bb9062c5a6b4e6471c595a5b0d0c3e5b45c5113125fcb5544c35208e8a3abe255ac836117b36666cf95f91ec7e47f2e8e9860946bdd734f997129cf3a7e628c418f99521486a31540cad84e3d21a000220335400015f91f, 0xb4f8e25d28d30e00d4b2624bf96928d5130d482bda8eaf89f2b20d84993cd9994467c8be34a3b54062204c01166cdd61347288000c2dc731000183a112880000bd8d040a5af764dcaa00ec3cba51b29e9c657cb1964b8ca0, 0x65e6f9088002de6fd08b60b90bf08b1be6d4844001bd22cd29ac1be22c000b79bf56027508abe11a121c0a512488440023561d705a12fc11c9440035c6b0454df2fc46a001681125bada888a110001111a98a00161e6eda6, 0x110198330006fc1996f13a9471f0ae5f0140238330000cc282b013abe181add11a459c0b6846a140002eb5f82b84732b4a20015f91f55a0cc282b02de27595b7037e234242cc702944df800088aac22a1142200108b50, 0x3646fa0c8532b80cc004bd30f1a51da375412141988d6daad6353696cc0cc001854a2234002a72fa140005644307b65d1879e74fd16058498cf917a3e8d28ecc52a08de62107c018d4db51e211066c59a84852242ddad847, 0x224c082380002e082c3a96bdd9372a803a712e946ca7cae646c6e58cb32831c595a5a31e6eda7b4c43622a4a2895527c3464d2610f6d641b0ccd5f91f08e9865ecca5095f12633e45e140199f76d4da15a9fcb7b0e55b8e9, 0xb2a5c650638066e0b1aa69b20a5eb234651c98aa8cf32457d85f8585682c9a3b3ac80e60a52c262c6206ad97802f8de40ba27e4ed6243386a4451889f6d4da023833000aacc284708e002de8475d6add6388e66411c00115, 0x802f205d0b316ebbd62422812444960ff6d4da18dab5b7a2b9ffa5565cb963a1d4c4e92a474760568402382b000ed25e90c50f2e8238000340ac15800bdd9372ad3830e00c63817040a5ac6d87974a3653d2dcae6472c659, 0x9e8b4aa7d5250185f1182b9409671a02b00005c10296067402c6e185a585f1199197554aa7aaa245256f74f45019372ad3830e00c63e3857097e7f4dd948e0b1ad907998d2fb0bfb2a1615a0b268eceb20398584bc18b188, 0x161e5d5b7869636e5647c99544bdab4164b08a014a1aae3c23800b1a0cec3db79752826ae474e955005d7c4592a949ce350a0cc004f4a9f5494027f4b35eafb0bf5e36de50634066002f7017040a5ac6e18c9b95401833, 0x5113993d5eeb1b61edbcba51a11eaa64751c5c6b0d645009ff2804700005ec3cba51a0814b02b511398c8c34bdc9e819d8db9431c23d952e2a013fd77af49a686a7569957f285e8aa37d85fab4164d1d61140294355c7847, 0x7902e86eb9f7206083d071114ca05696915a000a00ce7c6458003ccb2021459c577b90044416924e455f897622c220000eb2bf0708b00060e8188a80011af709612d6c0434000b616efac4680030af902800002e0814b02b, 0xc68bc18b6384d33facba750b06202827b94994086cde11045856943ac83e06e390056001480bf164ad0a05f657e47d9d3981f7901a3bccb20aa891288b944587814315a0aa3340922a2b4003076300a81500028ea5893bdc, 0x8e0000bce09bb69edbda60562c6f8da92e363720d115010601980002e0814b58d18f7b815dca5113993d03308f3d2a7d525009fc912aa4bf442bbd7abec2fd5fab4164bc5a3b3ac80e607dac223e502dbcba322ae26ecce, 0xb42a729d382c6b7d8638009756dec6d52aa8a3723a8e2e33e2b0d64a66a5d4063515a0000bcbab6e0ac5882052d6366ece0b4f69af8da92e20cd3fa9b9dc11e9688868c97ea7d5151c0cc005641b0ccc44000b3d666cd45e, 0x5c101914f52eadb82b162a5ac6cf4a9f5493f840a232820c491bed8d46c0009756dc568c708153ea8e4718e002c69719dc31c6380018f53ed0d3a5018cf1adf618e001468c7aa2a3ab0d64a66a0319e3552e31c0045b, 0x1b00000b8204f52eadb82b162a5ac68c71b0a348b554c8ea38b8cf8ac35913fc18ca0a006380002f2e9468203229eadb82b162a5ac68fbb2a5c65027f4c54460c2695013cebaa75becd32a8d5fbd19408b00008191ea88fb, 0x6631e4aa883232e8158b152d636ca9714029fe0c2695015d686b4c4ea5132752922d7daa791600129290650bed54aaa28dbd0510000170409e8198c792b6dc158b1b1b69ed35f1b525c500a7f8319054013b000a370e61e, 0x5200cc00017b1a0814b02b1620cec3e529e953ea92804d55debd5f6056000158b102e0814b5b79740ce8d500c8e3eeaa03300005e5d5b70562c410296b1a9e8198c7b892570be191b153ea90409404581980027605c1027a, 0x4876a17fbb5aeea02e28d870aa229d0fb000ce1838441b03600029fa774f9290d80000ae7acf402e0cc63a7aa3545c2054eaa1506002436415e863800b035f94854eaa1505498ab7f92e6bd32018e0000bd4fa009eac0d7e, 0x5049de93af159b701baa0caee9a5e74b94dc4ec004f44d53901581718f526808fbb035f88b3fc4e8dd506577a2b45d34bce4ef2e5370c70001119c30722c458003794e897522a25002969bba198ce458003150573d53d517, 0x4c25f49d8009c537cb797d0009a533575ae89a8b7800516a28fe9690013927a2804d725e54a9c28ea2d37a999e651c00517abd55536944ab09dca38009fd401489440014067a26a05752463ce402f606bf27400200e8ad17, 0x5849f8df2899554d134872973562b1a774e7468df8002fe1c8390002fe6f8df000abf578391be0002ae004b9b02a4cc500018e0ae7a26a9eb39309017a9354ea95012769ea8b947aef1cd78d274f74e13f5455225a65cdd3, 0x9fc6fc0002b9e89aa7a93b06631c58ce402f5debd54837e5a6d1cfea8a2fd4d2b4164bc5a3d235849fa9a072ab158d48273af94693b8c70000ae7a26aa915eabbcf52760cc638b19c805cc55a39fd5145fab4164bc5a3d23, 0xa49ae93b00156136a8cabc31c0002b02f3d27226a9ea4ec198c75009ae4bca95386feaa9f7522a4ec083300031e7a4e45009ae54a9c2760ad354f506725cdfd5e02f556d1cfe5129daac30b4ee9ea8d1f70013d19026f, 0xb16bb100d0eadd431031be9738a53120f000a325f262926a613e27ea6a8180026a539521008000660ac0ba93b029e948d1aa2f39ad42ff511271418c7277542ef97b0806fd5a0b2162b0839530a68a30fb800244aab131bf, 0xc198351b80046262a5ccf64c499e71235000a32b2a985153d918800a1d5bab5a19972a314c56544a0013397d4320014728baaa844000173ef5f015d50244aa9485814f546a8b97bb50bfc638405682c9a38b1428b0a31072, 0x6e384ae1b5753eb614f800174379c529f0002c6e417056ab11b53691b43a10d2293eb01529800b4f699295f1b52948000b14a2ab2fca520002c55a0b268e1c96125100183a5ca6246f8a704cc3c0f10f19605c068f00060b, 0x9a9472ec1f0d75b8e1262a90d5a0b2af44b8a829f0e4b698334b5a838ae69a9348649b03e079a558a5ae50ec1b5c886d0003e1b8e124a2c2184b3762c0b929aa0700474a71301b8e28a70001f1848971500e4a7d50000, 0xc7d18998c706647a8f1baa18e001b5368b7ab400031867012d29800088c601d03a0015b6b5a6746a00000a73aca60d66a5118e00019a0f4c805cfbd7cb029ea8b8c751cbb112a354188f1464beacaa29294df29c1003686d, 0x4e94568ba7a18e31c000c7aab55d370c7000992be274bf937d484f2026005b8e1251c31cde564162b354ba8c428ad05934759cceb203987052e4972c26a6bc18b18846b65dc404d07494d728760deb4088b60c84558a5da4, 0x3795565ca8e4c47aa66242ac358939ad20018ff1be1266cb347cab4164d1d9d6407302c4972c26a6c58c4597b2c908000443d47a8002a73c69ceb0d644847a800565ac4908f1800516a3137565378001078173ef5f01986d, 0xc252a4f5564ac2a319b2cd3152e47cab4164d1d9d6407309885892e584d4d8b49850547e902f1a6ebe2cb16e18a444a13eb5a033572b89116c08000b130e8532033a730bc1a3ac25697be22906c856912ac7a5f00013257c, 0xa2140d6d18e000198173ef5f107a6442231d6906d4e8a42dd06d00146a51a62972a32b2d644e6b48000170667dd07a114c95f0158c7a349eac0e37c7eb4a8a9ea6049ceabd65ac4cd9668f94a231c0057cc7f8dd48371, 0x9fea21354eba794e6b727513168416d6b5682c9a38b19509f96126e94a6f934a8997c7dc0002b06786f118170db3967adc24d431e9e53905b2a0fbd6e4f75d2bb27e530a7652d5f4c48665f26451354036800527752be1f7, 0x534a62bdb02532b4800017b027dd3d51a0db68e8b8402f60cc15a88a46a0d07a6aa8a9f169558aaaa6abdb02532c0c0057baf29f535ca960400128c5b51c80569000a1d5ad3e20f00005ec086db460ac19e1bc473967adc2, 0x5b89ea8d50e92d6a17f97b0809b31b2f1848c0c0057c4589de8d2d20001b6d1aaa2440cf0902b02f604fba7aa3545ed42ff2f610181ceb92cbc691ad2add439365454fcb82e2e363ee002d18402f69a969545ab09b6af560, 0x4e95f2bf2d2016a0d42cf35c93ae4b5c5955346f9a7d4cd8d4fb800c2405c36da3244aa8fba900055f2bf2d29c792541a8560746a75c96b8b6a17fa80c6c1b4000170db68cfba90afd5f0012aa2440cf0902b506a16e2d3c, 0xc240aef9a7ea4f7154427d9d78d521c735e2cc400545ad69a99780002e7dec0d17a340ac36d5306784941c96be6c82a2a6a4d943994000b02c0daed584daa6aaf3200009f941a84a7cc0c00517a340cc1586daa699309017, 0xa7c9d13edfc9bf8d5fe5c05e2ce4004f8be69d26fdfc66200015833c3788d3d46eb85751940000560cf0de2302f6053d46e9eb7093553cadc9f9078000da0ac0b9f7b02ca197b3192ca2107d274d49faa49f700145e8d06d, 0x50b3a04f0004eb60542a779d0dc0005fca2b275792854ef3a19c8003ee0cc1586daa69900bd7c65e83d943314fcce6745274f89d2b6dfc0034553549d9eadc254a7daf0a5cfe89e13c0014726faaadc0005d4c249fa74527, 0x5d65ecb1001d245dd54393283a400185556fd9d500070c45c8b800c4445c8b80060e89dcf8005349baabd6551ce04005379bf2ba55c4d4ce83c003fcb80bc4fb8000660ac36d534c805cfb89e672dc279cff41e9eabf274, 0x5b0674cc360324d5de49562963886b04d5ca1d837b917ec000a061225d729b882eb0845de6def7a6001559855eab856c0ba18af75e680030a45c8b800700b5ca012e1a0e248b800c7e9dd5f8b15e247dcfb08612cdcc4316, 0x5d9594a72984871360c000a349dd34a199b54393b497a24a020c00013d38c15d230661b6a9a646e38480ba2c4eb60598a77b113a141003a6f728fba0c41ee0652a694325f651d6d89b5e29d8e962aad0593d35b4c19a5ad4, 0xaca538a70004c95565ca8e4332a626c1900090e39af18300004f4e305748c368177ed46a8ba77b02a2275c96be7061062438e6bc5fb0000561b5fb09ea4605e71d1a4ef60544496be73ae8b833aa69920c4a54e1561474a9, 0x13d48c0bd815100cc36d534c986f118d84f53d681dc24d54f29c82d4f737e7150855c3600002b13d48c0bd81510fd997ce30db54c19e12a3545e75c96b50bff17c188329c0a74be1b09a71ac4d634360005814e1561472ec, 0x51c9925ca699985f6be6124e845afe0010062c64ea9759aa0a0cab4164d1d9d6407314f16131631165e1984d5cab40f89116c0b115adec1a083a47c330005fc5343300146a8ba7429c0003682b02e362a4d6e4d43600002b, 0x2781586daa60cf0de2302f3967adc24d40386393bba95f06c0000660ac36d534c805c4f5239c6fdabe32f1b0cc4a7328484e067acb94d45f51a89e0015f13227a7035565ca8e4d27aa664339d128d41242a5690800555, 0x1b005c1989e0561b6a9a117ec9eabf29aaaa909fe5c052e946afa420003600b83313c0ac36d53422fd94d4b94d29913d3289530652ca7d9d2909210007ec7f54ba73ac30cc00564aca9cdfb000adb5ad0ccb9534a62b2b28, 0x23a4b0a1584876002e5371c24ad0593d360cd2d6a19d330d80c93c92ac52c26ae50ec1bde1c35000a159cce84e8ce400527a60a159400002e3613d57e13c0cc1586daa699108ca96510cd3520caee9093ed27a70a0921000, 0xafc9094913b9b12f6aba8b4e6ca19cd2f94a980fbc3b4189080057e3ee9926c2694335b6b8c3589b0ec00264c252dd41003a769d21ab0962acdd8b0b1877720b82b5588da9b48c51a07c5a0c8f86a000175ca6e3849e9917, 0x51749d5752f4f70eeb3a4200138e49d154b2a029c53d9cb49930ce29529814e28babd4c21dcf68989cea95634db281353ec9b4a0ab45804f50ec004f6a849cd44d63898000db267aeb0ec000d813c0cc1586daa69900ba7a, 0x8760000b8d8b021b68d5884f49080009e0660ac36d534c805c6c2429f152598a6aaf95f805d79522a489da7a9cd2f6b1a88516a75940d80002781982b0db54d3201748546a8b94eaf95f9692915244ee734bd9a2a224e283, 0x4f6e1528a0cab15554d46a00149e8fdb605b19c005539cd259305f39725a54520cacaa6a2b80048405c6c5810660ac36d534c986f11a7a8dd3d6e153ca720b66fce2bf8aba26000b029914913b97b56145d5e4db4568ba75, 0x4fe646705b7c9e1b44f000af95ad3a269adc1b40002b02e0cc36d534c82786c5814850ed08c4ca2ebb22ba88a4f1aa6fce288694957558a3e9b70083300149d765f38cf1aa9c27eb7283121a51ab09b661e018871a80002c, 0xaed5e534cd54e8a9121000b035f93a0d800005c19cba9296dc15cdd93f3826a1914f51bad3da69cb3d53fcf413c9d46c4ff4c4a4681d292da2780027a4ea61a7fa5faa69854729297a360000339280ac0bcd493e9ea72cf5, 0x8ea0001583392805d214d294193d5209e9749a6a2d754c098a19b4689800131290a9d0ec004e59ea9fd52000067252db82b02e360c8a7a4853967ad7c4fe9d036cd54840004f0339296dc158173229e93ace59ea9ff1850c, 0x4c53cd16275877606470008989080b83397525015d53a0340e7428e4f50cec0d7eaeb5d1412854ff4e24280006690a5009e02f2ea4a02baf934b27aa44f56061dd53a033e14744c8669fd4dc7594f4cf1ac4c0009fd403ef, 0x975251474f4aa4a703ee41af15393fe2a0fa0001982b02e90a5044c91d27a6d991b03246a9d019f1215b838194a908002934bf53a4880006690a5049405605e474f8a1ea913d581afd0ee470008980cd214a005605d34c85, 0x9601f4000339b699a4f0179a56dd2151a1b12ea4a02baa61f576381aeb5d14d87d0009993baec702c0d3f55db8a9b626a7dac4a7720b810009de52a70acb5754c27652513691cef510e040002baa605c19db74854686c09e, 0xc609dc36b8100005c19db74854686c09e97525015cd293d36d3bda7b4c1f6b73814bf5254da7f8eb29dc107d00153aa81865245b6b9dc5500e04000339b605e695b74854686c09e0569983ea5fa9d50548cf69cc9b144283, 0x9bcb098b28e510bb254d271f05406e3c6a7019242b900d4b94e6e2756b779da0fb0004feebc850001f44f0170672ea4a02b703132bd549500a71314a9a8a9a1c08005369fe3aca77051300007d4854684f033b6e05e8756e, 0xaf1449302438e73ce918b1c818bd37e3891c9b69a187960cad15a3b8d23ec003ff4ab1d258000abd57d4dc8e0001f5c0a6902e0cedba42a343604f4ba9280ac7dd75a8a2c639a664c098ac4ab4164d1d9d64073140273553, 0x676dd2151a0da3604f02baae981314e6a4f2713dd57000e043ea691f75d1e659048543819db7a34bfed409e05753aa2e2aaa648955488aae0003eb814d20cedba42a34bfed409e02f2ea4a02b1f6a6d3fc755d929d364f6, 0x1f727a552859c6a4ea9d8951d3300b80093f27a7f5004c03ec000170676dd2151a1b0bfed409e9740ac3eb814d23ee7a50eae9641e65575113993054ea8b5b547553244aaa4407d000bb0fea9dada0003eb814d23eeba017, 0x97253ac14be52aa31380d89a41f6f9c578d524c4f29ac8a908006124d49b28709e00099130cd20fa001762619992f67126d524982b14f653a99eb603300160abfa740560000b82b0676de5d09e4854683ecd54e95f16900b, 0x5192e4df4e04c13d933a6cad890800017a3545c15a92afb8a419a8babd2e547261a013893003300005e8d517056a4819a4270340019800702a4948ba3702002becb9c52a2ab138100090a4fce24c890800017a3545c19d7d, 0x68e2c528cb22a0b086e4d550f4f6e514072090800017a3545ed42ff0560cea9d502f61015a0b268e2c5612425272f936a8cc0357aaf9be8863e0a80dc929356522877aa6fe9edca280e4019800a2f4680bd7d29d8a66bcbe, 0x66d55c7cd95000111bbd5700000c04ca4c1310f03e03c0a02400017aa75422ba935215f63500002f60a5f28951800700d5eabf10e522429412604c5a14a315c004be51200700c439483e155122b50bfcbd8407ab8995a0b2, 0x726058a515e2d1d9d640730851f6537584d4d8b187b3c3f2cc2f84d565ab7d6c18a99e06af80002c5625c37d6446068e26d504d10c0d0010346ac0d0002c6cb9883ff658895deb3c0030963fc6eff2c7d0f7053d539bce, 0x9ea991354f45f000250017afaa42354b94c22ae712f841950933af800005ebea90930a0b074b946e026352619c555a8fca0c240cecaaf8b80b36c7d0f704f3a7aa735f0002506125682c8974b9157482a7a619473880bd56, 0x81a98697cb7662a5d065084fa966ca800c7f8deabacd66cbc47cc0d00005ebec6a520be13a001007456dbcfa6ea60e792824e18493229759b2e6ab4e296ee0928d8fad899d3ed79a5ea017c0008d40ce502f8516a31fb4cc, 0x4c09cecf5b8b755819b2cdaaf1f07cd37a70bc6cf0009f1405aeb4652b0ceb5d764cf6e8004ccac6d1adc000afaa093556c4fd4ae9bd3881a7dde7259b3c0017c017afb1a93a001007456dbb75306a09382cda4f2e6ab251]
private def t_0_c_0_4 : List Nat := [0xa0340e7c2954227aa19a0c5349faab3ec8329ce9bb2aac566528b7cb2a0002232a654001bc1e3ac4ca99500054e78cf18008d40cd7c59594140e7c59e516fda19a9a418be0004a0a0299271017afb261414f8c7f8de5cd56, 0x234468002b41645407c37175e22d728760de19dd9145b3c1cadc34b5b0c75b03c362c55033800164ad161072b70002e1b575b00b8683dfb3c000c2bdf7be0000f3df7be00001b7e654945950005f12f80bd828d40ce50498, 0x222e01b0156296f0c510004fa9b68a80366cad05925125cccc3391a20e50a32b60588c8ef3b578701cadc2da60cc763f99d3305c8c924f892d25b1446144dd9fb8950ce000c2aab7eefdc0062220e41c0038623446800622, 0x4e619c00371b2abe25f0179af60abec6a0672e6ab2614e738af9a60aa4a55f62113d50ce54d6241906536a67bf945679508af127595527a5219d8430962acdcc43161620bacb8a239a1355ab88bbc19c000b15ca1d837ad0, 0xa830cc3380002ebe2c146ab2a03adbce09aaa56a92607032e54580e0016557c4be02f35ec146a0cf3d5354f44c8b714ace201d5bab5a6c5355daab29700290e39a5101c002caaf897c05ebec6a06619d45a70a2b8a576562, 0x4c099ebb57889b0d51e0004e89de8a80e0011a819817afabe2c14d797c03a2ba8cc1d2e6ab2611568de7154f52b355088674d563d3657652e00404a3c9300240062947958aa0d4253a8f000009ac40b539cf50120027ad70, 0x4de83107ca51d299d8ad76af11355a0b2a76f4d6d306696b516c19d330649b0357792558a58e21ac135728760dee441980002e0ce3500952560abfa9301d261414a0a073e142d37a707dd1e501012001062649c52f545ca5, 0xa4548d3faf8000a153bc985a4002bfd7d4ec8f00057e5a4b9107800066026a700e5212824c501aa699142ca39c69d8748000135380bd82afea40a700eaa72824c501a073e3093714c8a0942ce297b28c01d37a7138ee51f7, 0x135543a86b04fdc00576ae938133ca5926a694c4c7aca9bd4ccf7aeea39364f4b89325ba3d30012ca57a7e7860013b2939c6e04000331d283c04d4e02ea56ffcf49c88f16927794748d7c4a0a036eeb45f617ebc595000, 0x4d74de87a7b4190d5340e9000f4eba43594a9fa1a80078784abb574954a6a52ae04f95de5b26c86a001e1e12aed5d14d29899759536299aeef4c00576ae938133cdb7877f1e9a7e5c09f255498aef4f805a6c4e92d1fbbc3, 0x830964a38004ea9d941a849df15c005159fd3ce71b20892002b75704d5118000e997c0cc04d4e02e00afd80b5132827c553a02a5d4ad68ace9a995000066026a70e90057ed07b2aaa6a26552859c6e053bcf79cf28e50287, 0x4a31a8004f401353a50498a029aadda6b5135152ca9a4fc9ee95c490003a41980902f6066ac4628f4693acf39c6c0ca38001d3356c0b2a97c0cc04d4e8929c13ad17c5357b00c438af48ca3a6451d30ca3800a2f3d272147, 0x28ea56ffba49e89da4bc494e11feb830591d8a4a38001d32f819947bfea553b3a492f125384f4654026a746ab6f8a717da85ff80647443a8b36d34259b20f3121c6316288a3f80060e889110004d69654b801abd57d21c73, 0x484908000091d32faa7147aa6a240097b5682c820347b5180621ca45fe6fc58ac289205e6b8338ff2526ae2b50f769214e7abe9d94d4f3892000df58f4e0a6a79c7f0012fa704d996c6f941a709c71240032a1d32f819817, 0x72e4b9612f062c14c0eb53b2c3ac99baa7c43944535b7d6720e89f284cad4722a38718ee6c95e5f65741980070cce0af15e00007a13426000615f13e2000079f13e20003a65f009a9c51ea9a8906605e24d45ae0a6aaf55f, 0x2ba0025f009a9ca2400e018872900bca0930262d0ab4164d1c58ac237c3a53550f4f6f4ca3800a8b5c14d0e9000026a70170663a66bcbe65451ea9a89244aa800e01887291214a0930262d0d99b34ad059347675901cc0b1, 0x94851cbd840b50bfdeaab4164ceb2039837ec58af4949c13566da8796f4f4469407bf77896947000026a74be512004a38401625eda3ac2b5180621ca45fe6fc592b402e6f9380e99e738e3fa6a5345765b15e001432bca7c, 0x2f60804c9494135543a959e93f93862f91d516b815e3e4965212fb0012961f2685392a5210004b35d6a0a7e9552625ba6b4d16de6da6d887804f90005ff6a2c83cc48718c58a222bc0025f0179af60804d4e51200700c43, 0x7bf55aaf51aa02a3939d625f60017d80101353b00c4328f54e5f017a8b5c074d5e7bf3d13228e986f7c0055e0031aa61a8e5393f92ce2f2bcf7c00001a9d80621817b053d14aa6465f5ba61a9a51d5799500000251ea9cbe, 0x4b8001b88b14a21618430966e6218b02eb2ef7df1380258445c42d009ab96130000e44b9abd9ebce509b03e20002c6e417056ab11b53691a07c5074017be002abd99ca2df128b2a00051ea9cbe0660240bafb6549aa7a8e9, 0x4fb38e9bb2a9d14f314dfca2f276133155682c9f12da60cd2d6a2d86c0b1191b57296558b92c21c4359a4b1d122c58461236c365d27b624b96a9223e56c8ba9b2881300d9988c1d61c6e9b646365a80db6b566540019c25c, 0x9c4a5d3657628e0017d94797c05c19d7d013516b80e952f2e6bba684335d9954e4a02a0314cb73e400dbf651a46bc4f900097cbec0bd7052e026a28331d32e6bba684335da715569ea51ea9cd7b055f54ac19aaaa3a54c24, 0x29cbeea2a7e9c748e9bc0d7eca3937d63aac9cd7d800c2405d3526caeca5e19a8eac69ceab26f9c76617d80028e05c19d7db6f2813a1f200005c19d7d5f651edbca0c5251c002fb28f54e5f0179af608f926a9e8a553256e, 0xaa67c97d801007455ba983504b3458ce8a4ead0593475e29c1614e4aac1c93252f6632dd4ba0ca109f52c8090007c80b833afa026a714752154d3a498a02a09324e2946bef00ca4886bec00017afaa0aa72909f140681d53, 0xa1cf9521a9aa497d80052aa1e909f20000cc04d879e89ab0958d02e9d24c501504a42a6d4f526996b64e2b769ad3f259a707dca380001361e7a58d00400401b7560aa0a06a97a7a9654003300005c04d4e0675f4a3a90, 0x9529954e552a9f57944947000026c3cf44d56340b83328f7eebfd7d41f5a143e0660acaa4c4aa0160cc0026ac24a153ddbb9c525db7b8165400143cf45f74eb0144395d6ee0c501bec2fd78b05000bee9bd1e508a5690afb, 0x4d405c19d7097d8494b9be4f729221e01a9b53d32cd95235b14d27ea566f800009b0f3d1350170675c25f297b056364c4184871ce9e8b15682c9a3d855846f93829a9fd5b14928c523550df000b0f849062595349ad404e2, 0x9669ea7eaea9aa505b787ca714dd33654002c83cc37ca56aa5ae244aaa4430500154aa7922555220df00050f5c1365daaf29fe2653ac57952a8a9528e00004d8d02f61e7a26a0672fab814752e6f800833000026c3cf4, 0x4d0a3d4c49e9ec9b995000b6f282702595009fd954197df31d4d426832001384939c70353028caa90980043ea60a6e0c800a754f6504e06549f9f14be4e13ce4f40d4c0a32aa32a0013ce4f28b4c32a60680050aa0ab33e2, 0x4ca9b4a3b0548451c0024278690800259501282dbc19aeacaa1329a4db0faafa42538b8254d624d0a3e6dd4288780521000aeb6de502595012fa63a745395a254a864d134a4f27784c002dbca04b2ca92129a5332a699d65, 0x1ca908005ca280339c814700005d32cbbbc96dd3a57d0169deb1c9e51a9827f03300005c04d8d0676de704a005651d3a57d41e02d3bdff50f2aa4f4e750ae0671d544c002400033b6f2817fda802e0ae70009b1b35e5f4d5, 0x80a8111336884c0000bdb70572eec6809acb58d468f89e8a714dd7aaef90521c7399f36c58ab4164d1d9d6407309a4a82c21b8c5ab614795a9ee9ea427d2324679826b65620c80030aca9f480003cfa59500027a504c135b, 0x136a17f83383202d36d62ac0a347c4f4538a6ebd577c8290e39d9079936e6f4a4162ad059347675901cc2604d22353de382a0b086e3169fd5b0a3e2fa7b18ec2a1884d00902368222899624051c80cc000b114e25464c61, 0x52539d02000a020240ba044be99aa6d7052681000501a3405e67cdb4c16c67f2904eb5c17955c9e2a253dca44080000ba65976a367a29b06746ac68095015eab7e4150f36c102604d33fab62751c80000ba65977792dbd8d, 0x84c00004d0f44c9a54d4c483200287d7452e89800501513536d8a8c9888100003302e9965dde4012a367a5015363910257dad934ed8a695215c07200002f2ee7a29ba0346902575aeef394e562952a253454d93ca4ec12f2, 0x9b69a53457a8d400004817b4f69b20c494d15fe4f06c4791a800637c7f21224800aaecd932d8d01205ebed6c9a698134d70af53e148637c7eb347ca68a9b05659c3e00155d9b287b055ff1be3f59a3e55a0b268e2c561477, 0xbc8392b1d6087d55d9b4ba4cb6dec68098d537a6b497b4f6993b44993d1dd304f8966a2635000aaecda6f4b3b4f69a3f8b182aab25a1e68a12cc004de9c27265a000b4d69eabb36be2cce2fc7f0017eeb42978ee00004c6a, 0x164d1c58ac28e51a8000331c805ef2563ac0812abb369756361f46aaeaa5eb84f8526a2679c77c6f8fd668f982b4f69d28287c002bfa3c0d91dc0003302f79072563ac10fa5d58d0131aac15700d89a53b49e8d400019817, 0xaae8123f8b1b6e9b64fd8d50e080b89914ff8e22fa1ca61559424b30016dd36d8d02f2ea0cc268d50f800582aff1250200051ea36630e40016340bde40663925d563ac08120cc2687d1a819800aae9fe9ed3ab33945be2b4, 0x4ea9d81006cb2a002dba6db1a024b8d0f44c1b134a7693d34c00009b4d69c0bd7dad9126b829a4d32e66580002e0266eda7b4ccdaaba04b6e9b6c6c3e51b2ce35171a1e8983629a4d355a4f2769680000b8099bb69ed3336, 0xb3d8e24bca98bea725d5ba4d35c27c511bbea2549c155586e0e4c50370001839b83700017253db8f77c00285bfee0671c93aa89825e2735154c2e3800aeb3ccc22629f16e8000099bb9064f268aeb3ccc22629f16780058d, 0x4df39e7ba8053343eba184bdc0024f60b9a750d4ca9ca196e800607c1334c0055eabea365a000013376d35a7b1a05d9b5574092d320ccb9a66e1401b80000266ecb4c8205ed3da666d55d0247f1636dd36c9fb1b34ecac9e, 0x5c95fb05000c0d8230560800169ad397cc6f8fc58e3873f18306000a694c142e090000253749ec0f81c000331c96de6ec4393f634049b8bf780701e05969586f75604dd81e4f5ee000a2a79a69532a62bde07000a3add270, 0x37a08c82bad36146847b88b3a935180426b2a958fc540fcaed913a191271ce380001369ad3817a195e687e2ac8a002bfd7d5c989abf381bfebee9516dc54001422854f94fb1300002f5a2b4d434fea06864b54d183400287, 0x164d1ee72c26037ed4ba5b70f469186449c73a549af1a709ee555272df61f25552522c880017fc244b8b6353842c04003075565fdc3338088114c2dce68eb09670b2568afc8f81b3c4d816bb23563704e03276d4da580e1f, 0x1494685306123000022985670e18223072ff73809b874b7848b62b41644b9a3ac26a671c479116d4da2deae559c6c95359d6b212980851644418308a674384e2a1c6c879253d4e3afea4d48a92aa87180033870cc1c222b4, 0x2feaacc2b07c245b17ab7a5c2b6062846b90d149784f7102dc2300055661583ab459c4616b2c60682381a00060e110c2845670e18bf81370e96f0916c5682c897347b9cb09a99c711ea9888d9d6d4da1acdbd5ca7188c24d, 0xb9d848b661f20c700d936058e445b435cb7ab94308465aabe5a9dbf710d3aef10064cb30beb4f67aaec8c580afc7f073c0738c0013d57fafb92671b81522986aa1180005fcc2e122d84b853388742bd42307b17537c23000, 0x14ce84e51ab2fa462c04071806ac00044670e198c30730a12828a5b70e04ee703409e1396288fb3a7a5acc5488946b0f9126c0445b45c8b7a7015b834000c1c22985c3f738e0360578bace31c0000c1c22aab30a5feceb59, 0x6bf6f57286174272cbe9f4231602038c0180000c2ad65ba239a5af718a7000033860e110c2aab08a5ff093155682c89716c692db9a52cab82b8593ac26a6c04b909256289d7a340160a958e351567638deb52b3776d77061, 0xa714dca058423000022aab30a6ad8a9c011e5b9a58c018aa95718fa18000155b076706142217f62a6ace008fc24ad05912e2d8d2c888c55eab8d7b8916a6c047f8fa66089d8d92015ccb92f3632f31a1233326bd6fdb9acc, 0x5d211afa181550185962e5b7e095ac0c00001119c3865566158397f62a2c95a51a43e96dc39ab1802688c2f56f4b84472d8b8373c47b606604455d89224ad784e08e000617092b41644b961353602f7534cf35273a13da85, 0x61ac51768ae2409799735c6c65e5afacc6e76fdaa2468d07e8fe57f046000bf8230c2c3d72acc04acb2df89f6b008c00185556111838452fec54592b45eade970ad8b823f462b605a6b216f2f466024891b5e240c91bb2a5, 0x14cbd84888c246d7992aa5580ba8c03116b880db3b565996fc4fb73046000c2e1225cd4d808c57ba9a679a939d09ed42d38a6e502c20a6000aac22b3830a5fc220b2568d096c5c11fabbd80b605a6b78118a618ab8c7d2a5, 0xc1c22985556128288130687f881315a3408d532d65bcd116eb35632d2c471180fe701a48230001119c38660e114c2aab2fe0d18a8b256804cff51a20487c250514b6e1cd788e18008d9391463ad816bb2311eb6cb9349, 0x4f69fa754e911ca4ec41fe49b73978ac53d30fc11800af95f64908e00143286a6a068000288130957ed4ba40c0c08cc24944c18b9312939555f2bea7b50d4ea492874fd6028627a5014027b29436d47ea46024c38b621823, 0x50f4f69d27b046002ca4e4b62a18c2618c4785c5300047946a8089f929281334ce528a1a20ce513e0004fd88af95f70009f0009dd3b51ab11602bfa7a13e001c3338630c1c220130957ed4b8514b6e1d200234b00d134caa, 0x62a145532de66a1440017f30b8498a8b25684b8b610235f08c603015ecd2c73ad7646e2c3e0510009dac9d4da9e0d65cdb14c538a705bb09400022386670c1c09b870a212811e2fa341611e09fb228b05327ab0164e72286, 0xf8bd570ad818a2e9ee8510005fd559850f17ef17cf8a1f4682c27a204c56c02b41649d8ac84ac0510e66cd0b5b252c6cecc244b9355bbb42e0a494ae4fb515310510f8bd570ad818a2e9ee89f0002c95a2c26021f000045, 0xf013962e1411f674893596c1722ef2bc1d4445b45bd5caadc309b208ce216a8b808c00183dce68e1f03c0002fec1d559859298493d4d070539220d939d21e0ff10262b43e762b41656eed0a852b24ba574cd4fb3cd31051, 0x6f09351807c9c1695244800f80018c307670e1ae7254b761e2712c5366760e4a488b41f00027a13f7ee4a4e99c984ac9c4151380a21cd07041442329350aa1279d32a6d8994e5790a20018c3070885fcc2e1fb9d848b64cd, 0x8c0027f4f46b584adddb295229800044670e1a9ed3a4a8de13d09f14cd6b0958f08cdbc23000bf7849a1cf49fd6ee54db2c0411a218460017ee5e4d088780ac9cf49fd53d454b90f93e1314e09c56ec53000088ce1c3254, 0x70cce2dda7c4fac0a575bea64de12a48714c0019c3860894691824d93f25ad7d93b5980a74c43753432bca7c0a200022386670c1c4fa7a0a2a1943d3da74de12a5c7b593d27f0463fd3e2d6d4f14d2f1454b94c5382715bb, 0x92927ad64fea0098023000bf61468d00bc2563dc10a69e93fa8036f79ca4d3028a97229800386630c1d9c044bf614709382b1f468ff5ce0168c126a94b276b2a4e029d33aecfa57886574534f35261e1629b361829800044, 0xc0510e68dbb4c85764b4eb704a193ed2614c0028d00bbf72524f49f50c3ed4a0519e753933e02af710d344d10a20024fc9e9289827b267a18145315494d86aa5385100131cdb57a500a72934a94c21440009fbf6118288a6, 0x670e1afdce29a32f6d2a48886a670151f2db49d49a629724940031860ece022612b9d63dc15495261e1629b36196b9324bd5332e533a609ec4600031860ece0225ceaa154d4987858a6cd860c0000a5028e12bf73ce71da3, 0xc0573ac02862314328fa6aaf552540293b8a1e1bc25458a6ccec45224a00183844670e1a8d1fe49a8c0602649a24624b125af69f249d389c56952416c2db49c8c000c2497d3154ea9a98cb600024b6ed3415d92649400044, 0x97a30055a8b9721180031860e111c33380a3468ff5ce0168c126d80bf6a50530c04c93465ec43516a3b01125a654be75a835101e28fac5366de12a1d88a42980004470cce18c307bf61468d1fe49a8c14a0a618099268c43, 0x4c2a3a5e8510014693be120a33ce71a8350b25ae2b824fa14400307670e182251a4ee5111824d3fca4d488c0a933da732924d4a06861180a200183b866701104f846b009ea8d1fe49a8c0288a69e93fa8026ab76a5948d49, 0x7182980031860ece0222c5366c304f800b0f7924f8510017ec2357cafc9ea8d27701651028d8752d27a4fcba99d3da7328d88699d4428394f593014f3a616b9458460015f2bf51a4ee512fd85193d2ea67443c05542a7292, 0x95c9a02880070c5fcc28ce2801a62996324a942440a923112875c3214c50c5db2a152001c348723049644448bf03ae0eba53a4494002a72ee494002a74664600031860e5fcff59d6b20983f1b214cda4829050001a467140, 0x58a6cdeb9d80a200149293aa7551478a9000c6183b3870c11022813a347f95f91fb9c0991824d0473ce71cfe50b899424aaa555eebccf6a6d4f5e729ca64146a725fb3e95c4fab4164b39a389a5842beceb5920abc454c9e, 0xe02bc003072fe116e436009c1a5df942a7ca14ec3d715e0002194c086000bfb1860e11409823c0c1191e57dafeb92bf5ffbf7468ff02601773828a93aa954ec6a87a54a1649a6093f2f26828a15310e986020d2bc57d84e, 0x8525100001e84e4940010220c418004d099e9948280060ec602233870d542c6d513fc09b0f8af5682c978906bc727a7a4feb62ea549ce0a556952416d15e0018c30730a5fee702609cb14d988f224d80888436d16f5728af, 0x4a09400307670e18220133ed2a54e5a54907c012de4ac6969bbc5f04a000c2aab60e5fd9c04404a2c95a285a7c04cd7925368748a21282acd8169ac85bccc0ee9236bc4812f24690c8e63642e072094006222504a00001e, 0x1d57941280008a6c0561e203606c0004470cce1839854916967c38150b4f93fd7ac4c04c1284f09cc54e488fb9d87ece91244e885acb605d775c0b0ea222394703e482c330128002fe9febd0135682c883140bc618572e4b, 0x15e00022b072fe6155301b09cb596e8610b2ad075142260eb05600008ac1cbf98502608f03046aff5f51e2e4afc146efdffbf7542a8afbb1a2be7c50f5269fe79cfeb475e83749e9409a08282554c06c272d65ba1855a0b2, 0x20c1a4562d65bcd11632ddb82c65a593064e33ac20ff93cc71249280c209972be4c96700d7b4a24a76494000556614bf844630ad16b2dd260d2d6f3446322c8a006914ceb0e00c50b20dda4b4a5dc72c0b1280016ed3449e, 0x704a72990b228004c834aa4af67c308265cb92c2d9f635e848929d22ee512ef1560b6001c304460ec60592b4368748a25f821c536335a22c64601b8218d65dc002a748258c0062221c438002ab6705fd83b1830aad059140, 0xbbceb02c8370aab95db94328c186e761f2236f5b4037000ce183b862fe111a4257b3e04cff1af424e94309ddbf0439af46648c58e18061000c1c590132ad890ff1af0c25dc003a528874830800088e199c17f630c1d5a289, 0xa6d4fabca9ca641a4560af95c0dc2784e62b850f088fb9d87ecee2444e885acb605d775d5e8ea222394703e482c3301280030aaacbf844630c1d42a89046e094e5320d22b2552939fc04d5a0b220c5009408f0b65ddb02c8, 0x9ff3a4602854c81e2714df58a726d2a48bea0dc0060604604c2357fafa8f17257e04aa1143ce904a0019c3862fec1c221850a204c11e0608c8f2bed7f5c95faffdfbbbe097014439a133dc15d6526e0544d9f4af3cd42e26, 0x9ff54140a92b015ff241862da144004dd75388e7a617b0f8630ce1b09e002fdd7cafaa1d4358092b3970c2945b385e7a602c46a0221b829ba1180031860e111c3338929636724f59cb63d35579a1ea04ff24d4618be9e5ce, 0xc155fec05fb09f10f010515015e93527f9d539542ad952d3ba5d54f0161642c800088ce1c318609f3d2bcd0f016b72705a54905b428ad90b32e8288000b2a369a059000a1abf4ba52ca36a8d6451c164004e50a2144004f5, 0xc46a51ad04f0f816c004f8a1f4453527f93d282754e5a7a98942cfeaf95f54a0590018bd1e4f8a1f4468d27f0b08b272d3da75684252d9b001280003708c16717a76a356013a84600016719cf4af34316e26793c16400046, 0x82ab16fa9c90f80002233870d5f6bfdfb5262a6aa52a97641532c439c580ad2a48a425b43c000630c1d9c044b9ca1abf4ba52d61d78d4faa4b14d9b0c0c20018384470cce01b8593fd3aa72e18a7b4e942e176f0952be57d, 0xb697142896daf94e943023000ce1c304460e5fc1b8593fd73805a3049a16d3fd7aa1b3d457bce952a7030d7fafab92bf5ff0f138e7f2850dd2aa9507c13ead059347294b086abfb0b60018c307088e199c5ceaa2416d2a48, 0x5fc2504a00033834b9d0940019c25e08c0018b39f8c009595aa183f1e488a0a6c0b12f6625b963310b40906e0002224604a0002233870c08c09dfbc0c0941b8460941642dcf4af34316e49e4ce13e70443b4a9230162a, 0x6e000592b4294502e543409570c6ac360940006b8d071e1280039fb4d69e0ab08612cdd56316b3a725ac81606e1199582509570de50d71371b488a0a6c1026f621606e0021a0d519c12826ae55a0445053608137b10b04a, 0xf11760adf106e00004d8dc1805ebfe0a0d99153fe415c8a5706823b950d27c059526e041b8b162a2c8252da60cd2d6a2d833a660d0b606aef3cad1561ce38826ae50ec175c98370018e01b8370000dd8a8b2094b6161357, 0x41e0dc000331c927ef7564c0f57edbcdd88727b0580902f56aab60cc1180abfae4b1b82b0486c52abef06984c8a9ff20837b3c9a1574f3a549881b800013832c6817afe1b3052e452b83411e0bc1169ad3cb506f6a17fdfd, 0x9d548a839c613c000331c805ef755aac80266eda6b4f27ec6e07aad8241bd954ef5fcbe637c7f83058ca573ea16304e8520a4e0aaac0947b228837000c1cd704a00005c198e493f7bab2607aad56a6e80993d832bf837, 0x950a3827d7daac9d030a6f9cf3dd40299a1f5d0c20370000240bd7d2f82c71fe37b6e9d2d35a793d8e2300514c53e134d6ca1816d5a0b268eb0a3906100169ad3aac0b67262885b000c1cdd85b0013cd204e35329f2bd851, 0x16de2180902f5683086ea020ad3a277bf683f0549ec177ff0452ac04ab97d86100097d49d4d0dc002b2017ab53d2db809afb5593a607a02f394854d4c4a2e4f4f74de1840003393f376dbd8d02e392f7564ab40de5e4c6, 0x3c61b8005b79bb10e4f8610dd40405a6d5d980701d5fa9b81703a7051731add06100005edbcdd0dd60a4f8094bf5353128c93c26eab2f250ea4a7386e00134a6a275136000048170f94052f86ea9b5594606e00002d3a07c, 0x1205e7a500aa553d2fab85133026dcfebf72907c29b5215c134bc6ad95d53a8bfbec081822b4164d1c58dca280541610dc19ce401b800b1a02419cdd93e0de7a06151f2f2634a853613f20bce539588373369960cc00044, 0x12186d35a79740cec681766d55e1f20499765543a9593c13eaa04f0012e819db7b1a0240bcc09b69b61f41984c13e7c26952f5d430800aaecdac680902ea253155152b60abfe37c7eb347cc15a7b4e94104f0000cedbd8d, 0x9dca0860520a754e03248571e0f02645e09800183a081800024f4c44dc27c00033b6e05c1ba8d9741862189fa340ad36a95c035441b800b6e0dd468618860cc27dfbc0380e5a560c0a9b939c9ec1734ea129d5314344f800, 0xb804a0a3000a855d2ba9aa25000287d114fe418000e45682c872dc36af79db02d33b4444750001ab0d0a54361ca0019b8c01c8001610b26aeb60600002f82c6d35a7c7f8de1a4600b6ad059347675901cc14a5843558b436, 0x9800146d634e7634049774d24a2e03fc2f25e4000b256852a8dc3468eb086ac369dca0a901792f20021a2b4164d1d9d640730529610d562c6221b597a7019242be32f200287e332ee0027753a5045b40058d0123a883269, 0xac627d39cba0676dec680902f5454ad82afe0ac260b12f9374a31064d2ff09404c000024be4ee2daa08bb8057f851800017b6ea365d033aa2a5415d7fb040deb189f4e763404e38099374a34ee2daa08bb97900aff2e0075, 0x676dec681728c5e6bfd7d8eea1d4a8a94815502c97b0803a85894600163404a7420c9a4bbdc07f83a85897900163404817b04a56aa1284d2518bb9460015d2baa7f2ee002fb0bf1623a8a3000ae0a753fd7925000146837, 0x2f35527c2950565e40003751b58d3994692a1304fcba067634048174c497e6e97952160ab828753b76a9d5791316855a0b2162d1e390e42f2002bfd7d8eea1d4acea9e74f6942834f8a16b917900013146837ac627d39cba, 0xb429ec4c0b168f5d15a0b21c91c82600051a0deb189f0125e5349464e72e819db7b1a05eaa295b055fc15d1b9dc5b54153850b5b14ec4db80ff15a0b2162d1d9d6407301d4a50e41aac58c41c1b2e1d40028d9740cedb817, 0x9e805e5d020458a6d3aa90ad95c1348750000dc19db7b1a0240ba8d97558c2651a93f3d815a9d0d8a56aa5514beae26da67ad93cd3b04c0000dd46d639756340481713e130a31794d21d5312408eea42c1287b2b4ea9ed6c, 0x2c55ae3e39a0e572839000c595a6426565489622b85f0c09e9ab0016a17f9bf2f20015512201205ca357dad8a4134d7028c0013b4979db46e88268b50bfd3b977251641e648828c0002600906753ea92b89fc97e6dd00, 0x16239070e4062c48acd599554ce9cbb985e097e6de3857e47e6e9bf45c8bcbb1ab7fea863a43715c6348abf115c001a38b11c838720316674e61780b25691d21b9157e262ef91a5870c5c1cb606b77b5970ae3a85d2418ae, 0x3048f47b85d0018887b8f7000a9cbd097000a9c4b85d0002c4720b2674e61b02c46465695aabb6d4da4e6c8a43cb963c4760ba81de38390019018b0b1674e61780e445c8bcd5c1f072d8088ad069eb941c038000262d0b47, 0x71c5e41255b15c929260380739099592c2228adb446985c4201c000c80c5858e3857e47d5a33a730d1ecd5997ff07d270392a44455cb6a6d0d3dadded4468a0ea0e78f122c2ec8c4708404bc6f0720002222a12e0002e897, 0x1f0a6ebbd7abec2fd348b168ead05956c1c8370a827528ec129d3c6070001438094bf3766daaa2456dc0ba734dc51a4729d4ff1629d53d9db256ccd9ab422611e0b168eceb203980b0ad059290c703917839762c55470d97, 0x1c8bc18b155098b1191e4257707e468750002c6f79116d4b415aae577a13426000704f193da6caf00e400582afea401c0000676340481706e1327a500aa553d5c4fe0ea0e2c157f5200dc000094bf36edb81750e0e2b1bce, 0x670e18d614600039462dc315c0013627f9ed4d304d3a072a15e74e34dc25c000094bf3766daaa244ae22d81797756944e2babf2914e3824d33cd3826fa3546c1ccf1b0b8d53adf617f641e656c162ceb203985682c936458, 0xc7062d5ab60baf7bc281ab000da9b4c8f41c62c000ce1a170cbd000b1a5d8588ea559868bb000b1a05c1c290afa83d4392262a1015a0b21d4164572da60cd2d6a2d8588c8dabb1d2e4d24489236c4ddb1ce1328c5d800307, 0x1643a8d614a162102fb8591586b98334b5a8674cc2c46466bc660836ed031d40850b2000c2aab7f26bc001ac2f439428357bdf79db01ae000500a13803580000ba90afa0e107a855c8c1143809612c559b97b62c2c4bd059, 0xc70390672f072ec584690d88a3ac98def2066fdf6b60c848bb1f12d5430bcba883001634198370eaa400b809976ae12fcdb9bb5f6dbdfb5120e107a8712f5a27f5ff4813ce71ae48681b29426750ac1011cf6b945d8d5ab4, 0xc1cc2dc85681398a88fc48138005ca159675ac8b11c8ad059347c80e60a00ce62c234ba92c222e25686275ca4b00064062c2c4723602dcad5b536991e838ba8005544884c599b356855a0b257e2c5a3b3ac80e60a011f, 0x32ab6dfa99d2580018a8b2568d82f3c3803b8f58b12d21ae24814451d6085f6c3a3246252b12c000c6183821042002e50ac1638e07212c610c270d08d62c5e8479ac21b7bc81b60802ad5b536941c40c000b11c8139ef88f, 0x1817bda59302f4f706000062a2c95a5f74eea42fda5f9bb36d5536064656af39566af0e0962da60c3007117266a091a4b162051149889125a8fdb0a2e456096180c0000c54592b46c179e1c1acb945eb1e349258d904d18e, 0x2ad048a21b916a0012fcdb9ba40d8a8b25689dd485fb180f20468b56c84b0bb36064656af395625b0e01218920511498a2b04a8fe1822e180000220455646240034b1f42ea111760006155f12c00097e6dcdd206c555a1ac, 0x2c4083f639c2672e29b4938a09400307660408000b2568d81623232dc56af38c1100b6e1c3766c84b0b9189c7384c96b49456096299c53c106c1280062a2cafb5f74d0f205a08d16add9b212c0fd8e70997647ed80b7102]
private def t_0_c_0_5 : List Nat := [0x4b46a78d10a2925c1cdf6a754ec818590016dd485fb512f380b838afa83d438094bf3766daaa244ae25da7747946a78ce792f46d37609b9420e9d8ac206c56fb2b43583005a8256964c0bd0c571370df5e2784012577aee, 0x9ba0e02ccf40ea20e7b26c4cf5b13b5040d8a3a5d0590013d00b8388b7636cad7daaca4137d5a0d89c0b888300002679e304d35e43a80002e0e004a5f9bb36d5c0379760cedbd8d0eaa42fdd7d41ea2543897ad01653ba3c, 0x37030279a69704a0057ca918000019d4f06f5465d28eac9584dc017ab2082db883a34644b8cbbb1b656ab26e16b508feb82898a02b64a94d03000026c4cf5b05a80005791d4acba1060000b8379760cec68098b697d5c4db, 0x33a649b02c4646d5d8e9721acc59a4b8f122330461236ecd95ff8a788e25c000ae35c2b800551a9e2c60ab0962c288e684dc4ead5b05debde1ac8100002f6dc19859a9f54441d1a06f2eec6809974080b899151c98ab2561, 0x12f3766360caaca614cd7b12e0000bdb7066166a7d5110727804a629e69a687ce306e3014ad5951d5fec151a8692eec6a67704a014c8afabf55827e0c50a25f04caea7d446e510262aad0590ea359780572da60cd2d6a2d8, 0x9e2c2184b37310c588197ab2e6b02812c0005c15a2c4610c545b0c10b0f7c81800b56a168e9020000cc2cd51a9e05c1b8c052b565475b710746ab1d6009e2bc000330b3546a781706e3014ad5951d5fec100993c98a79a69, 0xaa220e8d0c052b60abfd5951c25c5789f4dc98aafd5609f8313ae099ba408572692ef701fe4150b20028d434b1b43c833825013c69f12c5682c8755e015cb69a5ad86c0d5d8e9561ac3898b391b2e1daf1ae509a2b80053e, 0x9d13e01bd8d0135584bc9e4d33ce8626152560abfa8250b8329c4ae4fea02b789700005c1bd560b36dc19d52aa820e744f8a3563404d954eb60abfdab50b2969c2692ef701fe0ea16225c0001706f2ec19db7b1a0242cd4f, 0x4c2a2e655593faa54bb8ad15c0000bdb7066166a95541074684b89f4dd3e0049fd4ccd1830d630c20004b85902f6dc19d52aa820e7c03797763404c9e4d33ce8640d516a02b2561370a5f1a89f0001640bdb706754aaa083, 0xaa820e7c0094d34684b89f4dc0dec6d3faea5dc56cdd98d10da3601ac94ce598ad00027c2c817b6e0cea95541073a01bcbbb1a9b056c4d52b1de9d5825042b40005902f6dc19d52aa820e7c0094d34684b89f4dc0de5dd8d, 0xe813c00020c2498c048174be5b2a6d4f972a3d49d5a06e0014026b9520cc00017b6e0cc1b859aa954841d1a0c22b427b46ab2a54101910400000bdb7066166a95541074684b89f4dd58eb004f09e0005705902f6dc19d52, 0x2e0ad56236a6d2378faa1e4150082c8002f40bae5371c246b08bb89260184005ca6e38495a0b22804b82cb4b05c5e9c48590018495a0b225c502e53716c179cab15a870d5ec265e324674d23cb09eb943b07978e1640017f, 0x5273f83a00004184931cf479c9aea6d4f5149941bcdf06e000106124c73d2c6833538f394026b4d588c04817aeb5a14c8379bf2b932d4fa00a401c570ab556134a739732970bb03b6ab830c53e0b2c559b8b105c5e830dc8, 0xa017d88ce170b2a1c3a55a5215f5078590009cd28d630e8002570970b2000106124c73d13558d01205d35a8092e1641ba5f0e92b84bd705215f51e2939fc0dc005f64f6bc69e897000083092639e89a80b8bfae0a42bea3c, 0x15c00135033af55dcfea8fac95854b8ad00005c106124c73d135037adf5eabbe23b1b7d978919c2e27d28874ac74014789f00156a9a2904f75f69d53850827c0000904184931cf44d40df20817adf5eabbe23b1b37d32d4f, 0x22e531a5872b8635c62b8d0b2001b8b6020d79d6d3571ba2e6de117000e01b0072bced5c830002fe1c038000164ad0725b8b86d5ef3b605a6768888c0000a4dfe57d15e001788aeab54d149a7bad94e13f0ae00094547d63, 0x540393e979427c00020c2498e7a26a06f5eabbb71c47634048175682c89705913f536a7cfa4c4994568ae48746857d5a51f58e5e4a81f0300a82917c368ab657d5178627be1706b24d3f53d3461a97287009a199d9133, 0x1849328b1af4dc547d639792a07c2917c35b145cf706b24d3f027b905c0a7ab570073497bb304e0030926551f2a2b18b120c5309f1116d0da96821d3e844972b5b0e036c4f91d1710186b8cc71f0081382700006813827, 0x51e2b8002985155084f80001205d2f8385205eebecd0a34b913a859001506b429006e0005fdc0a9d5f5498350000240bd8d04184931cf44d40debbd7ac8216584b15610cdc5fc04a9b53d3126515b37c13d5ab80a4ebe827, 0xa5e4cc0054eaa0a4d45d562580030902701205c1a8374189aa845764d29b02cd4e15ca4e5c8350002b94cd43258a2ea68ae0004b2bc577a866a94c564ac6a3896000aed5014c565ac6a6547543258002b2d6453027ea154e, 0xae16eebd3ce4e67428d14e0577f4bdd7db605100061262a2c584853808cdc1380902f592ad03525897d48002afa5ef0d05952746a87b82b1f516dddbe5333d40893395c2629953e0c25eae42b56d4da4c59f50220014027d, 0xaef5205fa64a9d53d312922d32e4a200002e5101ad8204e9aa7a811c24024b8976a34fd939d6379c806bbe4151c2fea74dfb616c8c48008e65eea09760000240bdfca2f4564ebf65e49beb64b94d25c4000274d53d408817, 0xb6098a39d6b9733b13727e9d20d40001706b608a24f404f3d4c4a6452a5c6ac17651d469fb17600009e7ab1561214eceb59013542a42aa2442fcf0d75a115d9fa2695c146a52bf65326240002701205d3514406b608c4a6b, 0x2893d008e1204e024bb0354c95405fa0caec9a53629d9515965e3e14f8a6649cf74de0d4001762898481380906b5412f8bf9bf5d9360350005d80b835b045127a01104e0254ad5851d5954ed76a1c9985fbf69bf5396e4fb, 0x26a445b436a5a0874fa228224b95ad84d1b63d88e8b81cf014c480020c55c390f61ec001558f61ec000bf9851ecbd5708731fab95710771c6315c70f600006839873000dc58a8b1613012e417029ead5c01cd25eeccbb000, 0x3132e5310b7c7148cc75c82e04b55ab8039a545d9811000c5458b09808cdd8410626a445b436a5a08748920b5cad6c268cd1ed0088e8dd31c0015598516e2dc000b75ecde9a98b70003e14ee1262a2c584c0466ec20bb106, 0x9c048172880d687d790235c0c4d4eaa098949cb9ad8a6145d65022000bda900046240014406b5e687cf4022dc58a8b16130118402701205ec7a9d951596b1cbc5023e1474e5a4d5412f8382f737c01517a2aa413ac46, 0x1205e7ad70af40dc1aa5f5700e0bda90c341666dd45a3543e67d7d4d0f394027392f2b812b811306ae9f0250016dd8485301205ea755006a98ac14db93ca4afccb9a346f0a200001205ea75504c4a4e4f4b9afa6f0a7035, 0x9b74685fa69a8b5d0bbaa4a4663aad534520a16be8110009cd4dd6331c00012811b6f2501380902e97c1c17b9bb46a87aa48989fe5d56350e9ce9d526a7b5682c825000a0abfd7d52aa4942af80b200008db7928c2429827, 0x1297c12d0f0b3252762859c74dd3a82d9a05100001704f5381c290afa83e7a29501297c08a870d91de93381480b92866269b75a578df60b20000ba6a928a1d3fd3aa4d4f42c82500009c04817023252db9444beae0bd825, 0x5ca1d83cbc735c0014825f9c6e053ac979a06ae6dcabb7625c4b8004d29a1c11ab001252724ec52aa16a42015334bcca80004f5140bd4e070a42bea0f0133d287a950b29a6a44ec532a165285900005c13d4e070a42bea0f, 0xa7d3c69ea833588f2685ffa90f38d834b2725e8280c5b86fae112ef17ad21f48f3364584928810fed242c800556615ff1b2001728592b46c0b12f39562b50e0d762709a6bf2f198324675e49b0001728bd0c5174e64d7800, 0xaf208caf0590000254800e4e90eea7550973454de0350000441380902e16531293afb2e54855006a6f145bf69ea3f01a26a15d43c578340000455a02701205ea725f070a4267d7d41e5127ad45ad0fd82c99550e25f13285, 0x6a000088b256809c048170680d40157fafabfed429341f2453bd4e99f3fa7fae49c73ceffaaa244101fb4d050989942d269ce2c72053e808166b48250475223129c0554cae5140360445b436a5a0428893bf06800001576, 0x4a000088b256809c0b834a3545ca702b5ff6a2bea9341e9dea74fe5c938e79dff55448820284c4ca16934e716390287569a6d01012823a911894e02aa65728a0035222d80ab15a56a6b8e68230002c5b436a5a0428893bf, 0x2f34c81a80004f5380b823ab5608088b25693fe8ace39e6101420b168f498720349281d0394eba649f141a7eae40d0004f3a2a0252f81705536e6e8754d29feb8034000100bdaf10540000bd5ab0545e8aa754ed5728c273, 0x2e08ead02a2509fe6da69a8a16400027a9c05c11d5ab040d13b4e7a04a1291859a2e9cd3ad5c0680000b823ab5608088b256810058b471c80d54382a9743e0a80dc28e1640004016239008b4702e08ead0b25692529b872, 0xb042c95a0818af48c1a859ac63e0a80dc28e2040000904f5392f82a9bb36c0b823ab416612d0e0b20000bd5ab049d6c0d5c52a9ce724f454820400027a9c05c11d82b035714aba49c93d02cd3aa7a5e43f80001209ea725f, 0x5a0b942788b75e5481500016261f2040459c2699d2f01c8d83212b52429563f0810005fd7f07f00008c12817b0409ea70340fe20671a8412ea0cbcd3e06800142283a7625c0002304a0d03f827a9c100588e4022d1c0bd5a, 0x2f56ac12849cebca865986073b2e155c4e62040026a9eb52139bce0680001182502f56ac1011164ad0138095ff6a01a2625255412faaa244ae0204dc0fe4b9288b1c8158d0a4048c562e49a84a4c0aa99179a762049f111, 0xe95dafb0af0009ccc73cea902040001704756ac1027055468408af9ff38e79a73ab8c0e87d7031c0a8002764eb46eae27315e0001551a02e08ead58204e02531292aa0ae31183410324e52a754dd570408009e986e87d1a, 0x1e60000b823ab4044592b4ac65407c565055608138099e943d470bdae95aefb0b168e944720dc92851d43d2617a00134cb94dea667b8bd00002413d4e4bf4680b823ab40467f4ff9e69cdfb56351c20687d984d34d66da7c, 0x25cb705c4ec4f661e9cc01198b109f1112a4b417284f116ebc57800929375438ce280434284ae4f6510004f55489aa4a12100009ea701704756ab18bd79c3cd4d8fc00002413d4e4be05c11d5a0235c2a2d774d37da6da51, 0x972a767a50fc9f5dafb0b159cd1f200e4135010c45972883016e52f15e00004827a9c97e8d02a02e08ead5820222c95a0af1f89cd374f59cb46e5ca9d2433d287e4faed7d858ace68f9002c0e4c7026a02188b2e51309371, 0x5175405edf6a1881abb0bd0000a8048af4c52e68d26e17a2f4004f4a3546d6e4ec2889bd3756528800249d9828800004a6293cae0de5501f80028d02a02e08ead5820222c95a0270135392f8af9c748c7e2734dd3d68d921, 0x4e484150170475680488115ea2ea82b84d55b2a4299102002b2a315155b27b1aa15e001fb0815162040002a02e08ead02701346857a629723f05e921068fd94583400143c1500915e98a5cd1a02e08ead01104e511fb074, 0x2e08ead0110132e440d4e4bf36d3557006b45cb88744d77dabb83500008c0b80904e0aa5c881a9c97e6da6aae0489550345ff6a01ad77799642440350000aa5c88104e026a725f9b69aaa28344d6a66548334fa0d41a800, 0x162d1eb18e41f0541288dc928a1ca3d260b20001a01704756ac10270120d53154e10345c57a6a5372525d5630b2a1e9d53d2f20d40000902f5c2a2a6915e000048354c409c908170475693998eac6f387988100009c9082a, 0x1d94d66fa8122f395a59391ec0e9299461020001acf4acb58d47017047568088b25685407c034055608138090da10058b474a23906e49450e51e930810000d67a03405405c11d5ab04044592b404e0268bd0e0da1014ea95, 0xb220539a9d9cb5dabcdf67996405e8f30072693dadca64164002ffb5122079800162391a38b25683e0a82511b9250a38bd000164910094be0d41a01704756ac1011164ad013d65ac620401c9aa1184928813bed686b7579, 0x9cb48da5dc608057569d170264d47b03a4a65182c800244aa81a01704756808df6799641288f3ac745e8aa6e1f800004a5f0b336c1a83402e08ead011a115d82029d4a358c40800244aa804a5f06b3d01a01704756808827, 0x4e97c910811f95babcd8f53b2a26fd65ac6a048ba51181395a5dc6080b4e8bd150264d47b03a4a65180880006a0d01501704756ac1011164ad013809a9c97c9105997336c408fcadd5e6c7a9d95137eb2d6350245d288c0, 0x9e80a80b823b0409c048594c40455c4d2aa0a54088000540242ca629720d67a03402e08ead58204e046a828b52a992b2d58ad711912a7313e2067d81100090e39a51102000150090b298a5c83506805c11d5ab04044592b4, 0x9b6a3074a6a9e808e79d74ad69c28d50f6989ec364ec04e0013529aaf363d4c4c20460000481704e08ec102a06b3d008d70ad89a65c8340b23f2bb577530a66b281100153aa828b0ce8c42c8009b73492fa95aa00d000035, 0x552501a29b8eb1622627f97748c5a839af13c45fdf65682c858acec805544d404098d816213f56a53c5b36a39ab94350737807fd0502a0013d2b586c0680013532f05b3d27606c05400004a5f022a265c29094805c1c4b9, 0x15f290008170700aaafc8eabd3d2ba56b52a0d69328792816687cec4f60a80017b0809442c800022a2400834a1e5ec200bd06a0005fdf617a0d00000904e98a79a5f022a265c29015f2900b8384e146937562ac130937d1b, 0x948005350234193cd3851aa1e9d45fa7bbed606763045e208c000094be04544cb852009d310af0549a4338239293766044c4cf5e4138000129a408a8900297eafc8eabd43ebc8594cf3743380001297c08a89970a4013a62, 0xae93cc1aa76a46a122bce7b02a541180004e0252f8115132e1484a402e0e1460e9047300150230000240bc949b7374154f34ec9c28d275b03614364f19e8a6e3acbb0720a8002694cf132bc82a000045460094bea265c290, 0x9fd5b1062764e09ee78d1ab0a9d41180001297c08a89970a400b82304184931cf44d55c2c6ca400357e5fd5e0b2989e3269a353fab620c4ea0d2c0b0404e00004a5f022a265c29002e0e013823abf2feaf26215f23833cf4, 0x94aa4ec1292509542a8d21b1a08148e124c76c27a4bc4d4a3eb855fb6aa5eabb36a7b5dd35cdfb4f69a3f8b15e2ab0f31c98a00440054eb46080138000220240ba5f5120e2524b852008ec6820c2498e7a26aae009d4629a, 0xbced5cd38cf1bafa41380060e87c13800012082c3cf44d5906bd017adf84aa9265a0363411a9704f30811800a035494bd5f4e0a2a7f02700156811a743ee00e9a27b046002be9054eeb901180001205c0882304ea31314b9, 0x5cad6c3804d1b60d08e83580c3046bb8d0540026dcdc1700d4003710e56f2e18b4182e341a00030a10c1500010200d3d8021f0f32c8371c24ad05925125c54013da2a7a300d186a5ca199d914527a47887c6846c8f919360, 0x4cb4053537101205ebd6419be08d47cc29792a14bd631f02068ad175969d6b62697c2d328c4f704ec2184b1566ec585882ab905c0a7ab570073497bb304600058e124caa3e5e4a87c337c835ef054445b53685a0ad50d9f4, 0x2f54a80a6515a08d06577ad0a654e26babd37efe2744db56ab1a8f040002c6820b0f3d2a90adc2499680a6a01205c11a805389ae4bcdfbf899815d700f89d2b1d7d41f8191e2e49fd7fc3c023001634105879e954856e12, 0x4e758d4ba0c929318bb8b5a75134218009732954283500004680cf804154c04817524fb14acb9aad93d34a9bad80d00001104154c0bd7fafa83c11a95a020a80001104154c0b80e4ef5fd07dff046000105879e89ab0958d, 0xc70e7c674040624542c866222d80b72b591e19c006408082c56709a1c8da8892136b67686a4100cc003204045682c4ba9302224e5682e5c4e134358590001101883100027522b87062de52da5d8d00c40055e0129a40bd56, 0x4d53d132612bc537d3657652f57a61a8e0e400008820013506a4a6652e0040255fabd6d840ce800800008820aa60240bd039f13a280d1a0695fec128206a98534cd697aa3821e0c50b37e9bd384c05ddfe5c0162d1f200e4, 0x9e80441055301205efe072056a494acb90da1c8000110133e0d416f94a1c80001101201135072bf81e136cf83505be528040017f27a01104154c04d5fabc9489db5d0f12e72787800154e81a954e34043c000022082a9804, 0x51c01ab1bec4e760aab3393ef4dc39000022082a9817056275494b913e0013001104154c048175ff6a015b055241b44e8004d584808820aa73d1320729be9b2bb46713d7880201700400e7da7b7eca39f6532b047dc3c000, 0x5ebfd827f97000714e0e95583a00001204410072a83525334f500954c0bce8a034693da647ec01a8fa8eac6fb139d82aacce4fbd370f000002612022082a98174d53d132072bc537c4f26c8cf5d83c09fa073a1fb27b, 0x4154c025b7056a4aab4b992802534d6c0e55d0bba9ba4f47df62aeb6337439000022082a98170096dc15a9297202534d6c4c3558c2266b63379f609f5361c80001104154c048170081ca7ad41a921e03a292ad92e534804, 0x4c03931c0ce80935a901752604449cad05cb89c2686b0f0000025b79280441055302e0ad494b9aac1caa48749e953ed8a9b4ff27e630780e400139a8f9ca1e000017022082a982b52555a5c8097d8a554d86d0e80000b811, 0x120d2fe0029343c669b314189a41a000022082a98170569d14957d0680000882001205c024940e540e7c4e8a340d2bfd8250547c3c1774d29fa528040000441051f02f60abfc94aa6024c22667f97026d8b168f9015a261, 0x800033804c1c0441055301205d1b834b04a4839549ad89a402000008044105534c38391b8170ce0d2c1292afa1caab0749e954890a6a5369831649f4e61c800011040026fe49a1e337e69df34189a439000022082a9a61, 0xaa72940200e8af6054acf45089da4bd4e0138bc1a4db98910f00a6dab4a6ea4d45c829f94e536068002dda6a4d7516bb95e0680000b823b04044105539fd45679c9ebfec822300e0000441055302e19c024b95255fec100e, 0x146a7c2759e738d8182500001008820aa605e5cca501d3e274501a340d53f5829e6a55b800e0012965c804022082a98170476094200e8ae9dac0c9752b3d01a5fc00326812dbb4d49ad4bd7701c0000bcb904760808820, 0x4a05ebea82aac010070099f09a6a2d1aa066393548e536a5eabb3692810cbbcadb4f6990203400005eab004022080070099f09a6a2d55c9ea6c1a0000080441000e0133e134d45a0354c0bd8252b60412d56aab93d4d825, 0xa701058ace134afc8fe381c8ad1a3c60086cae0fc901218ee111ba2e91661c96b0860002222d0860001280e0120467c269a3540674020a0754c0bd7daaca0939834ae899a19ca451c89ab183400004680820aa60d14ace8, 0x2f5d1334334f72914753744d58d39cbb0875fd07c77086002e501104154e19a8eb20f3004e3fc6eff2e01f7162b399d6405682ca5d1841c8e7c4d2f08085014aa6c0635c421bff09390898111272b41d62e509a10c00640, 0x875b53da438e6a3a9e2f1018030000094cc05e520034da90e39d5aab02f4218004d49fe4a034000038020110400267c4e84d351679825068a169184304a00021a6a4ff250218000233a142d1a4ea0267c269a0208281d53, 0xa4f48e2ba84b034e94ad9ab333d1355b75ff6a3178438c22c4c380c000c1dc333841210c00011040038020250462bc0bd82aa60d27a295b029d6875170195b8060000220800700415ea040bd82aa60d27a29504a02534d74, 0x5376dd36d27a475557fda831ca55d20fba758becd599b67184589870080001280e0080441055301205c11d8215e0328ace39e77fc6c2844d225d41d3e88d5b9574949751326e80c0000441000e008094118af02f60aa980c, 0x22080020170195f412a74006a0a93dfc93408eab5539e9421323313eeff2e0297a64944218000037ed3a0230000300701104154c04817b040127a295ad75b9348040000441000e0082bc0bd8201955812d532429aa47034, 0x29d3a14100e51751534a994fd2af20825000fda19a9a4180380001104048402553bf800801c9aa2f4554126a4dd3a293a707ed58de728eaef390fb80c0000441000902e0381280cafa0113a5fc93410d35549ad89a402000, 0x1205d45a8e9e78ae5d26e52b31ab1a97aaecdb1acadb4f6990207400001008820aa605c33a8e0e52eab7a950ce0000201104154d45a99a8a1c8003f6866a6aba867000030088202420a9350250860000201104154c04a74, 0x2e0313a4e8a02a0821c940ce0d29c53a4fca003a3f68667aabc07852b2e94dcbbac29b19b4ddb4f69a2480c000044101213d4fda4a034a74a0004817ab29cd4dcc6ac18d59b4adb4f699020780014e808820a3f25002553, 0x4cc61219cdb948a2d472970eb58d3707400010c064f40545380201104154eba576534a61fb56351c19c0000c9e80a808820aa73e13a5fc934991988430000a8088200193e2a4a744d57f24d00c0000441012105453aa9809, 0xaed40d4d29801d58d470780000327a01104154d326120860a8a70049be9b2bb0754e940e7400e504a2d474a452f58d374e3b301e0000430545380251593ad303a8000860327a02a29c01008820aa6026dba74a073a141067, 0xa3543812d174871cead558054a385ecdb9bb5b4078af13a03c0000c02f56aac0810540000229a4e143012800022082a982a0193d0218744c81e27a8250cf7f03a80c00010c064f40545380201104154c04878bf89993a20c, 0xaa6a540200fae95d94d298ab15954700f00005c06582022082a9a9500802407843a06096ac28e3fa9ba7fd15a18a48152699a403c0001701960808820aa6a540243351d5614ba9aac14313704300005c06582022082a9a95, 0x1c4690c919d6c0f2ca5956116b94378767220a8005a85fe3e0020b117a39184b0855873c17404b3ad641282a73422d72ad0222869b05ec3ea83a0102a0003686e5c30540005382504a000410958a40940001701960808820, 0x54a6abaa0c9293765d4755375e25da6c0540000882001e4840b80cb0554d4a80401356aac28e5363e1fb565aeb5de8d5175309a67b07f9b936d4526406737e54ceb4fb0929b82a62aad05912e2a0a814fadacbcb51a58d6, 0xab558d39d172bd8bc1500002e032c1004022082a9a9501e0a821cbaab09a9322971d330d4580f0000a80882001e4840b80cb0554c04a8e86746a8ba438e6bb128a9b9b69a457d6c52410c0000f02e032c101104154d4a804, 0x4407d01aa53d00b80cb04082a98090549a81a5b79b73765d5275ff6a134a607493cd7c53ac5f66accdb38c22c4c382a00003e7a4e40120aabad774d21c819cdb054000088209e848680d52018012a98172d23a6a2cfe, 0x819d4d55a0129a66d8430540441000f9e848680ce401c0ce8bd771021d400004022082a9a8b5155943a00008604407d52008082a9d75a8a5a43380005404407d01aa53d00600401205d3529b9b7376ad2694c09c279843, 0xab43e03a54e9fc1d54e26faee20401d1793a04d3da73a4f4d6ae5ca04ec258ab0866f0105897a444184bb1062224e5b52d0224b95ad84d1b7741cd11d17003c0017a1637293786105d721cd2b51b62f06cc0f0c200006017, 0x2e032c101104154c048724d40d24a4baa4ea014ad3aa02ab81500001f7f221811040012a9a8ba9d80404a6601805d474f4a02a7136d77ab4a6c138000180100882001205c07ce49e954a8092105410c33a695341fe6e4db, 0xaa609c154f4ae8a554d55804e0001380fbf910c0882000954d45d4ec0202533017019608155770869aaad4ba4daa568082a00009c07dfc88604410004aa6a2ea76010129980b80cb055debc26a3552e936a95a0210c005fc, 0x674391b035b222381b51da35b0380b0720017f2fcaac0ce001839ef0c2002b2d604da1340000901e998060049755610629a0860000480f4cc05c06582008044105539e95d14aa9aab00a80000901e9980b80cb0401008820, 0x52ae9272552a032a57fda85d813539a8a9fc9c317d368baabaf8861a754ec588342ee39320a982f419c59347c81010392b52ac569b536939a4450d3415cab103a8de8220a8000790ec38873b930ea003200538082c56709a, 0x875863fb361628731c45f0080001502701203d335a6b4f7f0022ffb50bb1294940869a54d49eacb8bd4c45d89b7c69b0b155c19e9d0bd09a002bad7453610c0002701203d335a6b4f7f00b80cb0401008820aa60a890843, 0x180240bdfc55c03ead52d4da02400011040012a481701960aa98344d4a6e9d4ba74803c0000402e032c101104154e7a56e52a038000170196080201104154c0480fb4f6993302705413681d01a34a55fb1ea01d6054d191, 0x444ddc700e0015c1e300c0005fc2b80900005c08820aa6032c10049f1524071210689aa93c94012ea6dbc4c5ff6a25d4c052ae9136d52a75568c7074b35664160fba46e17178b18c261c020000220800254901c0d293cf8, 0x9eb71146a6537c05c0000497558e5327950e1b24bce737c98547d4502e0014da7f94c04400004b040b15a0b270ad1c588e401336c0629b01f2993f80c00001004c5853655470cba94c9e543ced186038078002fe03807000, 0x9ba09d38a9b9eb5c146a654d36c6a9575ad8ae31a284a44030004ba94ca1c13800009731ba618a6408000004b056a17f817c469a9ba570ab14c93ca8783125ebba6b02e0000258297d36e6e811ae09a6babccb2005d38b74, 0x51a996d8d52ca90c5ea97b081606672b4164b39a3b3ac802c55f9500a63908f8dc7d24f4151823643a0452c47d708a160ff5de959a41682cf5941a000c443b415000008dd2c555802e000024beb040300bd3d04188ee24db, 0x22135388f89eaa3532db1aa59521897b0816055a0b268e2c5441501c94f0a38dc0180025d4a650c134000040196a17fcdd0692ea532789cb25532a94aa5952a7aaa2454f71b280068000024dd9b6032d42ff4e2a6e7ac95, 0xb438ce9e8720002605fd3dc66184000045373d546d52b629c9444e6a480d319dc5952262d0ab4164b3b200b1bb85004d404388434c40570003e05fdf65682c9a38b12a0390a38dc068000022ffb500300be23b8936e6e834, 0x222da03c00011b2f858e381c84360093d210609b40e8222b103c000002008410c98aa174c11de27b0782e800008c7800802cac1d1f493d054608d908a2cd0b03a000002008678a710425464b5b8aa174a09de83c1d0005f6, 0x2a01d03a000008afc8f8b11c8c794dcf551b6c532d52244aaa84813a309c87c2fd004b39a3b3ac802686e4040a61d2e2ca9b356644685d0f0311adbeb25a3a1ef18227a1d00000411b2f858e385fb0043c029270e41b0108, 0xc805404d0dc5e10102985d0f166acc987102608ade4249f2c0408000a6ad25f6381c83a0452c47d656d77c2c690498f40810014f5f4c850f0000538950ba1740000463d45a8c2fd5374267aa650aea36a95b10c2ad0390b2, 0x554c7a8c272acb2f858abf1c98e08f881612c204c2ac809675ac8900ba542e417056ab11b536916c3310521e804204000780ba174000dc1bd70c48000008afc8fcbe1638e07231ea309cab2afdc2b88e8b002568b39a3b3a, 0xf014c5388212b0ae2a9de13c0005781d060269a48af000114580af00176c56d8615a002ed85db3627ec735215a00022a9e13e0015a09713ab131e8cc8081e04f0002b64c0c10e85dd89c3d3b213a00022d9c12e00002122, 0x4cb5495c074a454928b5185fb4242b92255404d395651f02058adf6b42ad2bd15013cb6b2f2d4696b60d21a9324d81abbe0270558620e25ca1803b38e1020000253d62ac7a8c272aca3e17e8011202785681d15e27d6b5d8, 0xae15b13485d0000100631ec2b88e6dcdd5373d546db1936996a91225552f95c5184e5596848f85fb4582b874a4948840b801645c184b0866e260a94040a60744805d13a17400004018c794dcf551b85711cdb9bb6c65f49b, 0x89b7144c5a182e030002a4528996a93725b2184392b4164d1f200b12b3010726381cc1d098152222b4172e2709eec830800162391b02c456a2e86f36a6d28a50f4050e80000200c63d85711cdba3145a5f29b4e55753b05d, 0xa64176c127950f25e9b53d4fe4a320a664d75d534a9998817400004a6558eac5fc97c05d43278c4739547a947b754aa7ab80ba000024be018c7b0ac9ba3188d7ecdb9ba1765d56394c9e5525824caa516c84daa4186849aa, 0x12ac3944f1472c12790e40000200c97c9c5ba29ba2346e7ae235fa9c946d65abaa3ea954f57097e6dcdd4d2f19205759dc9d82bd6c0c2000024be0197f15705d4e2a6e7ae4151af3947d52a9e97c060000092faac563, 0xa3788d7ecba94c9e55258252cb654a552c56a24308000092f806061ab01cb0ad1b10388d7ea7994d609522d95282754b25faa403000004529856e26239b737532d521316860bd1178c27400004c2b46e776234f2136c1081, 0x4f76d50629aaaa9d948ce315a0025d0b0b46a32aaa915255445a00000947056cf8b762c26d5a3518989f0ba29cc2b4000041316855a0b268e2c4048e41600013527bb6b5dd0626b53536a52bc615a000bf82213c00002615]
private def t_0_c_0_6 : List Nat := [0x4f347139d60aaf945be2b4164d1c58be71c802461ca604e29a4b80fae09eebbd755349a2620ad0005fc530a6000012cccbac469aa235cc4f76d50629aabd4beabe51232df05a0000081853c5819749e93551c15a2d27c505, 0xc2548a91a63192002c14465353ceb6276180000024bac4773309555abca26d1a62522f86a7d3c4c786f0c61917a000024e80c29e2c12799e347013a734d5582b828952f68ebba0c5184cc5e0000080303089eb322b6c10b4, 0x17a001465a39e738c5829aae15eae2a7d1780000606115b3a24c0bcb032e9350bd51968d44a5fac09ce8e4f0181715440c91b2a693ed7a15a000025a34d55d679a6f9876ec5fdf65682c9a38b10123906c80000988ee6618, 0x17aea544de1b613685a000abd2e93558152f5dd06133169295f0db5a7c2d0000049749aabba6b41988f0ad814d28665bd0a1689e85a0000089c05e0bd5355d54b8014871cc58ab4164d1c7200917800309570a9298d4b552, 0x9323b400004aa55514ad824f0a51520e900001311a6ab1560ab82791b357ab027053436ab628c524a2aaa0db0009aa79ce35355eadda994fb2a46d0004d49b54bdfc93b5dd358d9000012c0cba4d42f2aad5e4db7f05a5bb, 0xaa43d8000db94c9c076cf35343d94c57b500a6654a681f69b715d4da9ca5147883aa23b4005fc9323ec000049e602eb04c64db7f28b4999f29e305a671e360a69d784f29a24e8f60009c06dca65183a54556098c9b5305fc, 0x182b45a0db94c3b6af4c44db7f26e8f6a312753c58204e1b2d8a891d23f007d70ba6a5d3457701e0013fd3dca2df95a0b268e2c4078e401e000025c49af732eae18ae0a5d349771f8000022fd4f36093c2a4528b654b289, 0x1e9c54d8ad0033d546d6251f53f00c43986dd311cdd9b7548912aab895ddc15104f6f32c82fd1e615e4c5824c46ae79d6c4ec2d0000045369c688d1b9eaa354b5524f7262772624d215e798570000113929ca202b400004, 0x8625ecbc8b19aaad0592cec81714722622a026a0209020d5ddc13ccb206f88280000353f00c43538a0261d24a4423642bde25b7788300000800538a9b9eaa36c0afda374414e56251f54aa7c3120a002c156c4ec36c00004, 0x9eaa3456d6251f53f00c439b730c5a268a1abf46d9050ae15c000046e988c00a715373d546a96a9f80621cdd9b746d394c30af5dc21a680ae0000200f6e988c00a715373d54690552d53f00c439bb36ea95c45ff6a1ea840, 0x8dd311a71b055c14b843a129b68dafd4f335534cb994ac0c82800aa553d448b400001007a715362b67aa8d6e988c00d6251f54aa7aaa24580621cdb9862d1340430af46c82d707996407985700001007a9b4e2dd311801, 0xa9e97d5c4dba889a42b80020aa5d4d04301e0000200c01e9c5ba29bc477127aa8d15a15d9b55716841547a659bb382fe5a7b4c9b51c4e85124180600098d5940e28c20c000022719eaa35ba5c420a2d147a964cb2f082800, 0x97c41886d74a88611332659b7549311060009a66de414cd5d88410d000c6970493210000024be4e33d546b74b8988eb8547adc4192fcdb9bb724830005b353eae28f20c000022719eaa35ba623a374453900f97d59547d52, 0x9eaa35ba5c4c46bfed410520c436ba184799641329be20a002e26239c0f0d32bccb206f88300000815c00a719eaa35ba5c4ae151eb74315b353d47a65978414000044e215c831054da9c28b05700001138cf551add2e2623, 0x5032a0830000089c681ce5a36bf5ba6230189ee4c2669b69a53101c9fe0d29e288b049e53b56b20c00002374c469c4064f551a15c00905a374453956251f54aa354fc0310e6dcdd4cf5d2a227b5712602b80000815c00a71, 0xaedd2e26234e20328da7220ca348b9199bb7f0830002329b08bd76a069ee4c2669b69a5315442320026ece030910ed3da6aed5014ee014bf594374e866c8e08c8004ca9b2a31170000102bb74b889c4064e520d5d94ea6c, 0x23c000021060aedd2e26234e20308bcdd9c0612fe443b4f69957043aed5017fda8c029a54ea5f4db5729ad52a4aa053e296a7b3aac1287c5f34ab3c5dbe22c4720675682c9673476745404d0dc484fa45389558646400004, 0x10830576e971311a710184667291e4d95daa327b24336d304ffa889a65f2970038bcaf119000011ba6231f17f1332438e72c858ab4164d1ee51401c85406e39019c484004dd9c0612fe44355d5daa060153aa0536d35, 0x59c2697840415f18c1292623cfa5b0642234ad5ffc746d2814128001638e2020e48c68601291e6c0b115a8ba6d4da60120e24c00058942222e416808b5ca4780005380834012ac47d7088af8911fec6dffb2e8bb0dcba025, 0x18dd2e2057c4737536576b20f313dcdb4e246546ce520c3e17fda84871cc58ab4164d1c721501b851e5926904b62e79a624c047aeb29751d57582a92ad609400262b1375a61a8e23c00058e381c8d1d5a0b228f4f32033a, 0xcead059347675900a80dc8081e0538955861e0000040aedd2e22710184188ca8d9ca0948f5764f64841280053a9b140ca823c000020576e971311a7101936e6ea6caec09400d18a2ca5d394beaba9a53ca76ad609400004, 0x60b60ac184d06441800563ac0a5c3c00053a9b263057000010062716e988ee205704b5babc8ec53a47a6ece09792a272dfcb4f69946d474be0716cd4f4c5609d13e1a373b54628795e1e2f8da904a002fe2aeb4d69c588e4, 0x1c86b09b8c319ce308c80000809406615c472ea53057aed5e4c227b10241a5f2669b69a48c84db0409d3cc979ce1b130d4420c00002615c472ea72d3d22e09d4a5822320003c184974a5c00d5ec56bfed429a4e13cd454f6, 0x4e6a767b28f23388ee6121b035614bd5e534a2997cf3a889c30dd1c9e16313b288b0449800004c469cd3c5824f37aa8ca438e62c55a0b268e390049210000104f4ba94c9e2c10274f34f69f51ca3372921c73162ad059347, 0xac12f254623aaf732c6146a8e2d144da3518f86004fd4dadfecce516f8ad0593471620247210600098f0d9460000108302501849aba57653a9b08f057ac72a311a9a4f851093000b994c30c374a5e5100000404a0313d878, 0xaeaf0c869660009ec8c91900158c3c575786a6934cc42ba0000210604a032b856eaf29e2c54f5c46a52a392651f53f15a8997cae12fd449b73753394e00158eb04c6168994930000080940610624cb46bca9d4d84782bd63, 0xae85c67ad0d52836ec106c2ba00012a732325c40015d2d05ae5f297535578b70004d299a6d96b0015debb3c35c0a6134ca52d0002a7d52c56a265f2b84bf5126da692ce000020259745388300c51f3d53c273b049e68e119, 0x2ba5388302501830090d77aecb814c4a54d08646000000988f0a921ab0a5d4d55e2420000215dc478553994e20c094065744f6486c0d58ad6a5eaf0bc9d14727828c180a21418c9180000a710604a0325d4a62ba598b396e, 0x8030128c0c25710e74bac2b7330c58ab0535d3c86c2429cc94119ae95d8b429d018002b1d6098c41aa3a89b635366228c242002b1878ae8a6934cc420c0001280c20c538ae8c0ac61e2bbd75aeca69704a54d086460000, 0xa734f12a3789004640061819c1a4a038c0d2002bad6c799641491bea8aa3c6000000873ae2374c257330c04d25160a5d2790d935cb3825ae9510c22664c136c1280000873ae2374c257330c04d25135cb716b53b5d812800, 0xd809e73cd7c2a03001928bd4bfed40254fe30134cdb98969ed30ed0ba9fa49e2f8bb7c4588e40cead05934723230c1280070cce02217f23246400119c2a4640024d4618589b8220d27388cca79776294457eb029d08c800, 0xf0184833c30c2000020034db29a5d0f60c29e2c1027a7525cbba7f5355de622680c200002612b8873ae6374c312e826d829ae9e436025ac7580908fc4ff36e625704cca68bb825000012e2374c25730e761809b60a5d279, 0x803030a7104a00c601fd308a5d394a4a3710d332438e78066a8b168e072d7109516a3ac15b21da3000001c525542a8d2151aa3d48a84979296d88ed000030308250875d9e1a9a4d32953e2e0a734ee54635180002b1d60, 0xa23596b126d1800000200c0c29c46029b15b596b100f0c20000200c0c29c4128c097d5953951b20a3b421d764d847a545384f83000000420a3e13882501800cc22664871ce560b15682c9a38e42a0370a3ce551a45c76800, 0x1800c308ec97529ab1d6098c9b5c11050af5e540011a7418400004ae14453c1050000103082501800d388c0add5e47e0ec23d3825e4a89cb4ea9c28d4f9512a3ab85b347ac12871d80000227120b4447e0000089c54d8ad, 0x1f94467aa8d51f53ea90402f70c458ab4164d1e6a8e42a03712fcdd9598cca3d3a1b80000200c97529876570af41353c492bfd3969d27db06a516ca80a8951f15ab85132f87600094c09406057af35ed40011a743b000025, 0x1f92f94bca48878040e106a3c3f00000394910f00cd57eea1a975825f76c8830000080946e06153aa6ebb1841d89c4b5a661db5126dd034c43f00029b51a45c760000c23b06e29b53b5e46e0000083b07c2710c203001d70, 0x1b81841280c536a76bb1841d93947e10623299876cdba069881a01c1da000024be9aafdd4ba86a5d6093906c232000c20039594e621a6697d3554be01b5ca56c1583510418000044e20946e06153aa6ebb1841d939406003, 0x1320001287430456c8c8000089c476cf551a18547d52a9e370060030692b221a66c032f807906000011388ed9eaa3430a8faa553c6e00c0875dcb429c1f8a02974a901e9a25f4db4be3f0004aca6e97d3f4b21f800002271, 0xaa4228000041b8184060034e23b67aa8d51f53ea92aa2443f1e65903082fefb1061e6ad05934767590058d38a373b8a80531c8bf53f090a1a36c84cd54cd36e524cec7003c8c8aa13222874459588794adc2c01e00153899, 0x9e63cd5a0b259cd1d9d6401621ca8d881135010726385fa9e6c104d924dc8ac8e6a7461c3a152222609b50bb4018e8408009b603e534ba0c2094065d611560813a95a752baa9589ba75113f8990000125d04d4f13954a28f, 0x18370408aa97ca5c4080000929a5d55ec56266c158309a9e16cce5154001439f2a434baa6a8b132000020dc30803cb5a669b6264ef881102000020dc01e99a602979b65acc259079929a5d06104a03001a625544885fdf6, 0xad953ea8d20b8815c6ac34295214324f671e9cd370680d546e79ae5516a30279cd224d81ad952188f14e09190d000002134232000020c41880018c0680d0000025cc20c0025d04d1da22a72a8c5295347e0000089e076800, 0x153a1da60a0b40d3989900000c3c08194d2e83e2979497eeaf2667f97014d0999302c55a0b259cd1f2009a8081a090d4e51954145969a0b40e19868000a3c7554f2420007e0b11c800c3e4a69754ea9c51fc30a1547906, 0x6103c08194d2e80186898e99a6d806b62ff2e0274162ad0592ce68f9007209a808265478ea8685286ad20a754e256c850c8e3c350655cb89c279cd224d81addde2a4ec88cbe32423128d8680000106192100006832865, 0x8695fdfe5c0162ad0592ce68f9007214a1350106a85e13227890b8d0bc0000213713c0000209e13200058d3d9dc9d28c5169f8622cbb8d0bc18172e2709e734893606b7778a90cf764f8c9e85e00001030060000c602f05e, 0x1a13d9840f0206534ba98e99a6ddb10bc1348ca8faa2a56bfbfcb802c47505e00136ed8d4eaa098930a609d18b53a4fb9f89cc8c80030931d334dbb621a13d87810329a5d53d04009ee205ea4f5393105e0009ed4a28f, 0xb4d69e535fbabd580be0fc5195394784aaf35ee7b2804e74f68881102200058e37c7ea754c511ad8e7e30068558128f64510940004cd4da9d0d0588e45682c9a3de013c35490b8d0d0000408684f61794b8239812613305e, 0xa2c30c61800b62466abb36a9ca52bfe3fc6eb347cc150d14f64aceec669d2bccf916a9dc940001f81b08c80094d2eafe07c9f00459b557232dfd464c4022002d35a7bf9536a73db4083f0361190000113c8fc0017f03e4f8, 0x2200149a77a9345861c342943544c93471a4d0004a69740466dcdd9816c49437f4c4982c487c01645aa5cde93b3f1668b10aead0593471c9524a50d55290d05aa77a2c30c4c93471a044000042684d0001856264d000515, 0xa2d52d3b8b529c002a6d4f4c4a3ea3d49a4e9fc9b800ac731e5d04d1da22a72a625295349a00094d2e808ce093008c3e00b22d7f1668b19b6ad0593471c96c4942603f354530cde96f276ed3825015e49a0b509a3b54a4e5, 0xbc618172e2709e34b2f2d4348648cebcb1a4000a51acb950d0bd0e571f744690b373434800004bb8574005caaa353858c151c8c258417a207010c41ac14565dc662739a180895de76240c0037f4c40aefe1f99ba9cd3049b, 0x2ec0004c89ebca5d4000046145d00009986835490b9d2e20004cab416578c4f16e00040e88dc4bb459800004c2a40c00563a9ca3ea89379f33f137273937462ed382a229dc5ad6caf24ccd5d3da7d4dae510362aad05915d, 0x162c555a0fd4ac670d019579e65c0000432e6540063873e639cc8c26c8c204d03069264400049841180c7000133546a7434b945b984b15611010588e42f45c6e191dba22e8ba175185720b83992eceeb13982000524a5d4d, 0x1854e0120822743d1d2b842be090006222744e800434568529db9416c0d6d6991119e76ae18ee0010d058b15568529dbdd8282d81adb6e5bc450420fd1dc6712b16532af3c4200008af64ce0001330d0b8b57b877445d191, 0x15e529dc90ebf43d0a6c401ee651d93d12557789599f588d5c5d0cf194e7042000c4ec258ab088087348935bbbc33c61388b862d8420002e8266a743432e2107730962ac2156404b3ad641235b2ec505db824000074640cd, 0x2822f8280be0010d0a55e7773778a6b8a1900017284fc4e5d2a728f4e73d84cc341082c58aab4294ee4a68c819ed5ee1de717437aef38a108001f5dd17903786539b19000172e272e899e79899a9d0d31f91973e2115a068, 0x5b4c016c14a6ae3583138d048000020620c4000c29b70c4000b3273a385d09bd4e51f3c27b2679e660a9ea9daf4266a8c34c6f8fc1206a0cab971384f0c42105f0d5242141c6941295720120006af70c5d0de736322e41c2, 0x62ac205888d1c85e8b8991ba20800054e51e59939cf64cf3ce7851caa24dcc153d048e008e8b22e018984b1580814c58abc222355b436a41a85432912812d6c678240000110106500059939d1c13353947d5126f0d0ba024, 0xac731c9a4ba94c4dc8c94ea9ca3ea8d7fc6f8fc105fcb4f698be08316259b1c0688c016c1000010217808d6398e4d25d4a626e464a754e51f546bfe37c7f300690832cc26539d1c9e13d94ea679e75b0125c49ac082e516e, 0x529394120009dd4454ea7faf216c005a6b4f7f2a6d4e7b6466bf82b2f93ba8884a4ff5e41200010217808d6398f29a5d13426e466bfe3fc6e53aa728faa20826edfcb4f698be0831638e23005b82a1a2770200002042f011, 0x5155401a8ab4c36c4fccf89440ac7e02400017840ca697404663d6304136e620241da9cc250271f84669b4e7a9aa2c10000b4d69efe57f0565f27c51353a1294c293ad8128005fc02358e63ca69740914554f23216c1584d, 0xc80025d0ed94c466bfa82c6f8fc4cd63ac13199b55759a3e55a0b20d02c5a3acec80279460e424226a0203514c9828fd3aa71480a50d590a191f184a0012eaa6824ac731ad88359b6a32fe4f80f80900054fa9a3b539a8f, 0x9ca32000119a22a76bcd7b548a013fa942db5fc640009eaa914ed7917c00001003504190004a69743b412119afea080182b9f012939d1353a19149884ad80d54c024000a4d3156c9c099c4200053b53a8ea8f50b482b627c, 0xaab5f4690ee000012c50d200155d9b63fc6eb347cab41642c5a38091c817800004012024004a610217810024207710320caac75826307c70544536579548a009346a040002530be190a3ea78ca00129a5d1191900ac26a94, 0x51f53c9a0001dc4ab11903b46032b80ed02e3d2c0a8c17a4ac0026a53b5e495000c4641881da3c2558eb00ee01800d36cf85183d2b826ab1f5e654281c3147e8f2631dc00076d81aaa6187a000ac158f1185e0173e146293, 0x2a4445b52d0224b95da04f3040031be3f2f969ed30b12beab0f61c98a2594000b11c8ad05934701257c005a326f57aaa85e52602e7c14e00168f0928a51953ea4a6326e00002022044000bf8220440001161504400309263, 0x568279b882225ceb045ae50ded81adb4b2a4650175c31bc341ef0de000011be9940002c95a0e4012d5ee1de76c0b4c889da322003090b11c861c171826c0b115a8de1a0da9b4a1a3eb008c10002bec26020b16e3848b8130, 0x1dc4a89a549527542bd6232069cc111066e3848a7555af8a2945d4f9ed3f27323128c9913a56bb19866664a9a394c9415372caea4c13155682c89709e323761d608bbbab94378deb8c52ddd0de00188c8361228d63059103, 0x32e0003c182abd2e54ba6997c6080028a5313d8c10007f9700af92b0015f6be0ed1dc00311903b463b93992a2564d2a85495263786956c30437800182972a2d18982000989308ab9c53d8a7182000a6133cb929c002d192b, 0x50a3d2c10f400168d4528ba9f2f53219c0000806f07826988c81a7320d68f090ee2560328f982338a2aa7cf628ca770cd6ca5805d4b9820000806f07826988c818ee2560328f803aa03d2aad8252a65e8f418338000025ea, 0xba467c00292256a4c01606b0180948c43aa53453219c00090e3995f304003119030e43d121c732be4d00000463c3d000020c2588ed190320c3783c134aa06094919c1e98630c946a9ea46c1d802560800055e52f4be9927b, 0x50b4bcce000c4640d3992b00460a8e606c0510ec83cc044dc45895f1c8c205faac9d1416ce9e94f6a141aa8f6b31529c537aa7728ce4e34789dac04d19382de9db9919c474cf9742e04bcce000700d80979417584bc00004, 0x9c77291e26f4ed2f6c00b7938e669d8ce23a67cba17025e2dc0012b00460b119031dc0898adf65682ca7419f4f6a169b9a300188c81d5e52e4d09599c1dc6700055e52e4d0958023041e3118220406718adf65682ca7419f, 0xae03b40bd815122f40b80000729300c4325e003119030401e13999c16e0309a00352f29300c4316e002c83ccc4608881b7125600afde061dc60b0151c88668c5895f1c8c205faac9d1416ce9e94f6a15453598a94e29bcab, 0x354003119031dca0dc08c9afea20648006175f8cb9a8000a400118908057cd3800008690d2000520a4ebe57d4f06900012ac2552531a8faa44a80005e51202e7c19c0000300192f02e4aab1a6d5133e00b8000184bf11903, 0x11549aa00129a5d08a355526b628f29d52ca7000355768d50000097a4d50000402dc0b9aa0037ec11a909f02dc0002016e05f1190333958d3992a348a40016061dd80a219a7a386a064d1392d3c2730b050aa3e55c25, 0xafb5fe6dcdd99e9dc138a91f8e0a79c974d0538004f80402df1588194d2e93a5fc1e21926dcdd9a782d1ba7729d58d669164e0ad05934716383b078e4c21844d5dda6df526b629429c002fe5c4936418111aa13d860531ab, 0x146e8e273366001480023121017fda85682c9a3ace6759005889a5e101072638c5e9dc51c5d84023610dde25a6c8004f39c69a13ecd192e3f0d7000975344138fc92e6b40002016f8ac40cba9f053801606c5980845443, 0x99e3485f00016e0804094e5218ad44cc74be6b66ecdb57000ab1ca6974e08d72683646cd1e0ed17c3214054417c000100b710253b15a8998e97e6dcdd5206b65d2b87046b8d926800558e5304d1db3ba9d0be190276a20be, 0xbf510a72e539a449003606b64446b0cf6d07060490a2140005886a5a01bc88b60296505db94e00017e2c05f0017108190604434b0c4cf7f970058ab4164d1c7209e354298640000402df1588197453944a9098e97c5f5c4, 0x2ba2d5b05de9ec54888a8f5a149d72dca28189c27baf36e001fe5c0c81010588e468e2c95a2901329cc4f12114c4293a0f10c934e93e0b51e9de7b0b52140004c89e162390908a64e7758d9ce8a0a9ed305d3a754e279987, 0x56a734a70004e945a8c2773102d67b1b9000ff2e06408082c472347164ad2eb1b7a066ce7428f3704e13dd522dad81add381aa33c888c430eda1b506542b024db8000084e09c00051e3aaa91b80002c53a064a2d4613b936, 0x3824486235b2da0000205c0b80000d05c0b800320404162b384d0e468e2c95a5d629d728a00a6370a9281a7437345a8c260185511adab5296735dbae50de538000b11c975a72a8faa50d0a50d571a6e4d996d188539adae5, 0x2da9d01d0260061928b51805e9dc302e5c4e13ce69126c0d6eef152188ecad114527a3de9ee1d19e12df18d104c0002218555a688ccbfe0960019c31860e0981300004c12e318260002c472503366a3c305525ca5286a9cd, 0x5682c9a3acec802c4011ad2b226a020e4c703cc4682f1cc6cdc58fcc4f601728745a044410000bbc4b41780004d5f6bf8a91f93ccd9a7704c0014bd90798a41fe5c0162ad05934759cceb200e415e269784042146dca705c, 0xb049e272a6552953f00c439b7301343efaea17000020ae8832ba9779742294e8ed513135524ee98f4e92f89d09e00136267aea12c0002016f2ea53081c562f9e65900f06114bcc72d699a6d8c804cdc8452aa2442fefb290, 0xaa42dc40ce5016a0a6aa794f160840800aa42de9d53d4b341681881504bf66aa7a4f3608408001029e13d57e1020029d53d4b37ad410815292e94e28da662dc0057fad09e5f7cba1020027053aa7a96400dfb5053553ccda, 0xaed13469286c461726385c0000102e05c0013829d53d4b217040a659ca2ddf7cba4f29e2bfd82504170004e04cb5d45ba7e4c148c5b8009c15d54d4db94b7f221a7e5c126136e01a85505328b7000206a12891020029d53d, 0x4013d34a679315e226d694fc9a254a990b92eb11b7120608840a88b954ec5bb0962a2fa020b11c80b9cc8ce196474cf9742e0e203a1000e80018ab090a7675ac87ec7384dd58be00188c112b416467c5b80000851040800, 0xbf75e226d76ad232ebaa695349f9344a30b92eb118b71039454453b0b80013527f97432076ce51960025d04d1daa524a926190002b457dafe9b142a92ad338d238be000080d9874ad15f6bfa3c53ab92b48740006cc015fb, 0x1ee0001004b0b950932a60a9c170000200975a42e074afb5fd3bae40b800005d630056a17f820ad3136e287409a22a9d1bf0e8002e2802c462dc8182c1dd4ee4e07400008025802bf61d2b1a89bad3a05f05c0b8002b1802, 0xc469965d4db9893d8a2d66afaa694a4c7aa497ca20002149d6bfc93b8aa14a28000415a6bb44daf03b88010aaff7143a0ed50a0d68e4ba9260cd37944000b912390a0003b93d275afeb9080000ad35daa1265a9ca91488ee, 0x1c93d932aa41325395a0b268e278310a62a4000be0b1b4d69f1be3f5587b0e4c5129c0029d53d5045140026c0975debaae094aa614d5632880001005c2889b2bbd755c12954c29aac61700005c041136bb5691ee51081aa4, 0x332002a151d4c05b4000202895d82e44d28a9fca955e9880d71185e20758d39cf6a149953a5419d0a40a9000040170a244d28a5dd4d1522a4002b18202895da26d780b8a6419d369b731d410644fc5f29d2749262c4d9a6e, 0x4d29a25bca992ea093f299a765b6af290332cdaabacd1f2ad059347162390d12a44ca3aaa905c0002644f06214c6880002089b5e0bba6892e9a6e556398f88db88b72060898ab084e62c67b0e44c00b8bd240732484615d1, 0x5f53416d00008226cc60af5deba9685005a00005c04040f11cdd9c131afe17c29c9d0589529dc5154144da7015d3f5752a400081e230405dd34cc4530a6abb0ae548a40dc1520000802e63fc6e512bc44daec514bb952, 0xbf85f0a7274162ad059347366390d11520005b4dcd5e94a0d42f2e09555d8b2a6b9be6e80029a53358c19a98aec6e400577af0478dc0000b808226968c4683083618c32478a3577500b82a02902da4221ace82caa0a559b7, 0x5b2170001520b8080dbe2320d860dc16d3732941aa7d5c14fab4be136e000015fb041376704c68869a66229a5302bab4a5fc0422b0457dafe6dcdb80048f82e49a83508a169f1b70001701015236e514bb9b8375376704c6, 0xa269d47b8000057eeb1cc60f83de7c2891960002e020ae8832ba97797415e26945a754f4015fbacd5a48557f1da32f140ca09e13c000200b8548015fb36e832ba977acd2ea6ece098c5a14ed3aa7b5a55710aafe22827c91, 0xaf5a0268ed9cb4446400b530228654c798897c25cdd0e80002e020af232c3a04d4ff5a03a0000411369e8020e83281207400008226d3da755e65d0f71dd5f44507413168688c170e80001044da7b5a485285afe3b43a4ea, 0x52152ea4a8f190002a154151e2280007409e1702b88a0b61913a4f8a22a401205b0001d02785c040a626204b9bb382fe17c29c9d27c05b6fea403405b00158e632679b77f13a4f8a22a40088241140025d04f0b808001074, 0x3486a28e0c992d3c1338351960001005bc4641b0c1b82061706f04faf20cd4cd5e33958c9527334f44c3a0000b80803a63fc6e16ebcc4d28a1353f8c8ac758263336aaeb347c8b11940dc751260b6002a5d494ca3280008a, 0x354278120240005fc34824001713094ba1a440c1001153aa6139d7798899d344d69443f008800b8840f09563ac131933cdc9897f14d07c9f0a24088240220002e04f0b63783a0cbac7580ce04f00188c81a982549cd481a7, 0x20c34b0c1770235daead68c7f8dc2dd63ac0cdaabacd1f2ad0590b168e3901201100013ee261297434810106c305dc08d76bab5a2bc1031909ce8527432f359344dc988a6a6397c29c2c5a3ab41643901205b00040c83022, 0xaeb3814c26998813c000110182a86e06197400c1057889b5da9d27f2ee136b408ab043f08cc973669a17fda84db8a66dda7b4c97c2ed524fca3e49aa4c5e2662edf116239033ab4164d1c4f12114c13c0002009f84ae24ba, 0x1809427e2341841b0c6193705180b9b9abc16e26d76a769ae4b85c7c2a20b6a69b046665b8fc1689faaaa604ed38c08800008bf42e00041815ca24a52da16c0027d4f94ec2b80002e3780b800022094100611b813c2b944, 0x2660953f26996e05c004a6abd4bc1acb9a654f14185ead20940057894d5d935e232068314d299a652f53f5375043bab490a02e0001001194c83006017a734dd3e27eaf15da9927d4d6a6a4bcae96e170b7be101800010011, 0x4a3782da7325432e899a7018002b1d6033816c0000c0400465320c02e09427d2f06a9f29e025000a694c56309e0001001139c0300b94494c8331196d4d26e012a59102f4c128004fc9f25b02500129906578aec9ac0bd2f, 0x162d1c2de329b7339344319532f6bea7d1534882e8000180831180fad35a084d7c458a0d49ce30b6000060115373d546820c4603e88823b89594600b4bf89966e825000011ba0200000113881100008008ca6c468308180c, 0xa1a8b13bc31afa0940000c04188c07811af2a6e7aa8daf6a7012a8fa9f446a59895200082034716208c5a4f60baa0254d364d194e6de320b616c0000c0235e54dcf551b446bda9c04188c07a8fa973daa7d24312a4001040, 0x17f7d9480b168f7ef03602887338848fc0701740000c087641e6020c4661007dc4022a347654faa5435482aa2442fefb22c1e62c5a39093668f02d8000180831180f0235e6bda9b5394467aa8d04aa3ea5cf6a9ea400105b, 0xb011b8348000180701062301e90e39a74162d1c34909b691babe186c909ec3a0000180831180fafb5fc548690000301062330803ee205d04690e39a745ff6a058b47c0d80a21cce212c16bf8610000301062301e044d9d03, 0x5880c6f608a1747ba01031000da1b50650ca000588e41522923d0a5000e18520a4000294520c3148000588e46c0b115a88a174da600aa22022a400537a7233045000162030105c41f04c0889425a0b971388b75e20400069, 0x7ad36e5ca665189ba554934f748034e3fc6eff2e00b168eb399d6405682c87221430e269784042a0240a3881588c8f212bbb4907d2a8a59200c4188000180831180f7f82c472090b81902022ce134612e20652227ed0d360, 0x8ed1d0548a9000011258a9000160c440114a0005880c0417107c130222da9681125cb89dda38a11a2040054faa4a403480004a03021d90798083119849ec03ee20f802216e7ace55375183081cb5c1d0d9d035275ad4acbd, 0x220c6fe00200200c09864a2d4626dbfcb80a5e550b159d9015a0b21c826a021501201a440a8d6c02a672c3b56b4a5b536941c0c4000b1c80b384d33a5e03931c0b2568031b02c4c84ad6f38b67feda9b48a56cc87853b0e, 0x30088a9a3146d7fda837ca35475020b60001280c02210de65900627f454d18a36bfed41be51aa3a8103100009406043b20f327b0110622a68c1b30b6bfed406137c1d0188000089c854800018083118250866127b00f, 0x1f018546d4faa41a55512217f7dafde061e6ad0590b168f80a4c1501c910d3da7e1212b29c1470b6001e65900b67f406020c465ac078f80233943081ca9e1d281c985269ed3f53711cff2e00b168ead0590e42a0240a3861, 0x9c12f25429a4d2f842d80004a0301062301e0467b0310b75e2bb542536a727ad0951b54834dfb16818534a5f9b60c4005659992a93427e06b24d37061000030106232d616c00b7552e16c003ccb2016cfe80c04188cb580f]
private def t_0_c_0_7 : List Nat := [0x4c00d5451690e94081a000008b7c3a0000b609406020c465ac078619549ed3f5376ea046e20313089967281c9fe0d28195ec5e0d00029753408e4c27b4fd4ac3080006209406020b8988c08843af15d94da9c9eaa3d32d65, 0xc0c9d1485030c20002d82501808311cdb4cd7f2e2031308994078110c21f281c985180d4308000b609406020c4736d335c40626113280f0232a81aa8a2d21d281061000030105c406388c1285b308994078112d618655034, 0xc460942d9844cb3d54d8614c13fc0785d4ef5ad21c734e82c5a3d7d2122380000c04188c1285b3080c430a600397113280f02346e818a95207f40105d0ba00006020b880c7118250b66113280f02336efe4430c207300e02, 0x5360d030a600393fea205d0469dd4bd6b11c008325186eaff2e02901521d07e0b168eb3b202b416575a5e8e421226a0215011a0bc48026714206ea6270acd81622e526c52c680600defa5dc93c0380001a00c022082e2031, 0x4d842686d7d4ee0d00000c04188c07dc44caa3e5e296afb5fc8503100007006020c4603ee2011bf800a6dcdd4d899e7add351a1a413000038030105c40233d67291e04a00006020c4603ee20f80220941885b3089967ace5, 0x66c2d2248310b600006020c4603c132740f8072e228d06353ea905b06936d2fe329c12a936035aeea614cd650680000e00c04188ea7d5206899e6ece04be16c0000c04188c0798904c101a38b14e8072e20110878ca6ecce, 0x5300d41300001809546831aa553c106239bb3812f85d0000300882506946c54820c4603ee226551e0c66ece0acb5883763fc6f69ed33369080c40000c0220941a51b152a340e020c4603ee20ec53b37670565ac41bad3da6, 0x1e0000600f01800008820c477100781c04aa341a51b0b744418869a9f5482e8269b7338258fc17f7d81c347162424078000ba0300882506946c54a8d06353c13020c4603c34dfbaa4a26b281cb8910d2fe029318182184b, 0xac32c81a47f99c0d0004ec9dc9e01a0000187b6b0d64a734f012831000032bb5783db586b244d8eb4ceb45c55100969d826001665be025000032b0d69022070100000198df1fd643dacd87c81c001606c1a950220030de1c, 0x5295642d8000187b6b0d6403802eb310a4eb5fe7b29652353a2dce804aa169b843000032bb578ac207013034ad15f42190a04c0014da9cab210c0000c0627b6b0d6451163299906c460d012d379389f6b3034000032b200b, 0x1638e1cf8e4c810116709a674bc0592b44ce23417b8809389c2b0555cab4088b60c8579f1f0465430e0c717e872630c7856000c602a85500128c4682fb2c1840000cac3592565398ff3554a85bab2a2076ce50ba00006295, 0x56839037357b8779db02d33b44443a000164ad0a509e8682646a92171a1b80000c4ce9b14845b15346e8e100afc3b6b45801dc6904cd44538e0a7b8bfbecad05934759d9005889e135010721210c215a4ba8450f4882b000, 0x7ce2a80017011eb105b0900000315a0b20e82c6d0d34a78204372dacbcb516c34b3246758eac46465c9a48916c248db13645d4601b330e6d8cb5b6b5641c7d62108e000279abdc35b179c628ba1a0d82ef3dc284204000b2, 0x11c000062908b62a68dd1c2015fac01a44d899ea28562322382b00011c98c4700001800afda8995823984b15610262020531634d29e61a1c8240600d523a204470001630d04c8aa71a52893b80222b4172e270d630000004, 0x34ebfed40409b733858a6711d3d456d0d4ef8bc5ac62528852a2056000a40d20ee9e69dc4700001916c54a6c52146e8e1a41dc402c057e0ad36c470c0a452ad438b09e2158002855093c46000015298d475459ef8994cca5, 0xa229bd1e0bfbec135b92b41642c5a3ace6759029a609a60564720afc702697840478c28cc38e611a0be9d38bc4e156102e50c0b40351116c19089b13fbd98f950a5576f1787810b2f10f0518000189b1480028b648955056, 0xbf6a266d87f05d4c858285a6e30c0062320c2645be18612c56e50531638687202e732339ab91d33f72312a5632066c61bc905c00002196186000060564d8a40015fb51316d551039eb88e5d4a69b66b663a67097434d951b, 0x5b0d2cc919d330c75b03c9808558ac6270eab9464000132298908a6000264912aa1623931c0aca76262cd5995682c9a3b3a72e2a8530ac0002c4725ca1585e82cb0961186a0208d1200bcd60aa7b82b0002901463b82b002, 0xa8a32131d441962dc5fb82b76a0268c974ec15800522a64a146580001828cd22679e612d480ee13200afda890ad58e5d4a635b31c76d7f4791dc13d1ca893c537609b942b18adf6b42ad059382a762a8408a65b5978722d4, 0x9c747085002bf6a262dd79af6f394e26e94c6b663827c133c456315b42ad05953b1546c0408a6696204002901dc690015fb51269d3bcce4806babd88e00028c61a670ac2382b00052028c771a40ac9b0015fb51299c25cf3, 0x73e48430e3814729a5627ba694f02c8d014e2084aac47d708a2a911284bbc7f9de6d0c6e1590c08cffc8e47808c001349211db5fc7e51c15538c4cc7750e29aa24f1a7017de30a3000030d229099c3b6bf85611c3b87e0c0, 0x51316c770466e20b847579b7d4c858285a6e1180000c8b6206bc57602ea704700017f7d8af8810000302b08e5203b8d2002bf6a24912aa99c3b6bf90a1f95a68e0c01022fefb2b4164d1d6733ac802c45509a5e1010298e4, 0x7d630ce8ab55478ee0fc8d14a0002291018600054d1b1475e2bb29c158001e65901e628c0000c52011881e2399c158015fb51316ebcd7b539298d6cc7548a01342b89e66ca8dd112cc8f13f89da742740000c0aca40015fb, 0x55411881e2313a2b2530a508c0000609d08c40f1185652000afda898b6489551ad98eae134a4036546d37a3c09b4d272e09a60996b34f617f7d9e65904f6ad1a3ace67590058d3a134bc2020e415f8e0c388d14a33dad9c8, 0x94b25d44a7e0b956ae288e000033119038b763eb80561db606b75beab0a26afca4518369378bca381fc000044741580000c8b6a40015fb512158234db99a1ff1190305c23abcdbea642c142d3708c0000605652000a2d922, 0x5a0b971386b0b2002c2a754f55aec1119190000008f45122f00004baec2940000c8b62042589daec2740000c08d16e6d87f1028304709daec9b2bba995c1294470004d4a72bb89d00003040a0c8b6512bc5765324cd35d5e, 0x14b7d8588e417f902022ce134d1c592b413b16c54846244aa84f12117828e8e0615709a71c4f3a881d1474e71912b13d859a7948c358c8001214280cd198fac358005682c84f0991623932040468e29a9e0591a0b1098111, 0xbec28d5a0b268eb3b200b1a382784d4041c848430ab89e633ec08edab4a5e5227b9e21aec286b00148a9206b0d60013aa7a16a33c000ac15a9b0560001522b28c0ac0000322d8a911c489550a51914628d8a31900000608e, 0x17f7d851ab4164d1d676401622a84d4041c84843085f5709a6798cfb0760476d6c1b92b29127b5093c430800b0229ac2b04a74f186e0004ea9eab60cf000030232aa24516c640ac1782a54e4f751c2384ea6c4ce12ee98bf, 0x1624c088b6a5a044972bb6c4e320002c46479095dc1f91a2b000098b42f1a0b8a3000032604ba5123b6ad09d0000322d881096832bc2695332faaf2890d60000608e08d16c912aa1522746429c9eea38560991781aebc512, 0x59c2699d2f0164ad155049c4e156102e50c0b40351116c1908a0936bd98f950a5576f1787810b2f10f0248006e44895544dc622fefb5905682c9a3ace67590058959134bc2020e41cc2b098111190b4046ae571789c56000, 0x4caa50b38a3bfd4eac1a8015924b1aa6c17f7da882b4164d1d676401625644d4041c98e0730490aa4c06438b11a124000b11c9902022ce134ce9783476c0b131e64256a2e9b136a6d2f9a042290aa000589871c82bf20404, 0x8c125c107f0aa1847688e94d2b054a9ca3146ebc9794d899e594f5570a52a206b000030230490fee0a2dd70ab49b144d79980a7030800add2e94e055000030470460c21ae604ba94c27544d5a97c135b92b84d33969a4f3, 0x2c488ad05cb89c982ce134d1c720ed50c39a76b8b1f8234640a30002c488ad05cb89c982ce134d1c723825015b943d8219039846b8b13a001c109d5014ea9e898130002bc9174ce416a217b4c40065f28913a0000645b, 0x6d47c451d7922e99c82d0da8962d27a624292fa312895fe0044e80001916c2aa861daa711a2809804169d4eda7aa24bcd9a97d45a848137fe93cf9c7430e28c0009d162445b51126b6d1c590e414760ab80e74d9812bc89d, 0x8c125c107f0aa1847688e50d3954a09813aad04c000018118470498b6e083f8550c2a1876ce5528263204041645644e89d00003030c5b08c125c107f0aa3b5434e55282c47237211c489552ce6759004d2f013ad83212b5, 0xc3c2a5485811789e830d1c2f6100bcab4164d1c58cac04839023000008668308000097982480001916c2308e092e083f8550c23b435a861313954a09d5014ea9eda108c002bc9174ce416a20404c40065f28913a0000645b, 0xaa2a5ac08d8ba94703f97011eb106288f001544818aa0fe530a53800fe0021a0222061fee18c511ce343f800aa15446b88e0010d0111aa1aae343f800008e8035800a9d541308610000322d846c257125dca709240c26cce, 0x6aec75b032379f010969512e422da4ae512218db0bb945643afd13a8d058c8c42f0c60014427a52d3984c0000182c4835b1c3c03f0c9030e8c204688fac994566d3cb02a20478000182c472106b6387807e192061ac54a8e, 0x11e002a104b0fe00006046c257125dca79821266e4de2064181104d99d6c70f00fc332b030c3411ec555a0b20e8278a5098b038ff1b83dba8a080e4b20d62a5472621b154673cf7a389a03fd3f5b59796a2d8696674cc1a1, 0x1581586e2b41642a8640c80011627b099868c258ac04162288721cd224d82e4139190474908d51c2e786e0008b10d0a5217772320000a399c4014ad8015800006561ac8b340e07416228c0057baf0a5c4e8000195866028e, 0x5b4e36e68ec000d2c9806eb862e87438b1d8001dc9566c04507e8f54ac680cabd11cc001c011d16418984b1580814c58abc222355b436a0ca85511912816d6c710de0009b025d7052e3700000c133586b24f613b5094bd79, 0x39aee86f000b5c3784f0ec1bc00132ce61330d0a50ec612c558440416239079930222da9681125cad6f138c271ae20598ec0002c5b03ba56a734798002942661a265b5c1d073076bbab95dbe270f44f476360bced5c37062, 0x4c7299475644ca321338de1462b07700b99ca4e8e2949e68f05600001818c235b1b5c98e5328eac3591328c8096a5dc12674d8266564340ac3727e0ed5d933ac0cd5add471314f31bd7215a170612c55c0404162ad4bb174, 0x295214c43e319a331f587c000032b0d649cd3da7e0ec096bb14bd111d800140a6c92a3b00000c3db586b2265ab20413654252f5e4644ee5d945a8c2704ed5586f000b33945be2b41642c5a38e48e43200000c08d6c431dae, 0x2223dc000e468eb38e68d5134449059886c0d6c888cd6d10250a8f5000c258ab088082c4e69881c98e08920b6c0d6c888cd6d10050a8b38123cc0000c0f802e8b518306b36ea270162d1d676405682ca980e41aa26a0215d, 0xed76df2aaf1c44240004578442400185556d107c0001c82c8ae94a0270d07ab7ea792147c5e72acd5c6a8c6188620e4364c8c3d40038d7caf8c300e218cabc630001c82c8aeb5b6dc3dc4d5c33103346abe31f0000ed360, 0x2283f52b1a5340654865c318838ae6bfa2120005d0e8716430000b2b8d79cab2c4870d5d6d99235242d6d0c4b9a318858000f589c5d0e872a42c000b22ba5293ec341c82bc7a89f808b4ec71881f1900ab352c4a426cd8d5, 0x340655e89170001d83010e296574ab3b9220001c00b2612c56020b15a0444870009e404ed8dae1e64255a109000032d8dae4c729947561ac93c94bb820270d132e270f43cc5914a2ba42458b7ea7976085b606b7779a595b, 0xac27b45605b99c37a772829aa461360c8a855b94b8de001445e3118000032d8dae4c7299470de0b699476561ac94ce1a2ec0f945a8c4f2b03355382974c54c1c156e212b943b060220d6ee419422e3780035723a3f52b1a5, 0x1624a80000c0c6294235b14c6996d711c52aa502dd82afe0414726c9813dabca970f131e9a2625049029c26e50b5588f0000182965d28eac95854bd6eaf29b133d11a1b5ad3b91c000030235b10c698d32dae94d2b147564, 0x4c6a5dc1280a671a82ad705284780000c08d6c431a63b5c2948f084975339470a3ac9586b72971080000611e0c62946f046b6298ed729552816ec157f51d300955794d82d44213aa684a042000504a169c13a001701fe074, 0xb5d6c53188f1bc2108f051aaea5dc1280a665169d53d8d4a38059adb3394688a616f81a0288000196c531a65b5d5929a28e97558e63a9552898abfa822754805ade80a33d9370510000313191eab55914a28e9744780000c, 0x162d1d9d640730528720ea1ab012394acba944576516a30574c438d03418172e2711673489360bbc508633af29a168000040340680001a0b40680055766d2ea5304d52b60abfe3fc6eb347c8ea1622100000c08c18d3287f, 0x182c95a14a7050d058b47675901cc0e41ab01239570a22bb28b5182ba621c681a0c0b971387a39a449b035bbbc56c713b27ca5346f00001811ad88634c76b847851108a382dcce4ca1fd4bb8286828d6681c2383b15a0b2, 0x690694d00926c248d159207fec90443640423e9c4bd41160840045842e52a1a4725b438ae6b912a0002022d366a51c000b25683909447213f011698f8c4a4a0000e48e4d5ee1de71ee4a00000cae1445442eca78df88f000, 0xb863846ac13042000680ba712478005c8568c258ac04162288e6ab51d800006265b636b93188451c3b02dcd5b021fd4bd6e70555e1a2b41643788f26c1911629e12828e541abdc3ba2b62f38fd1a02e9b05de5bd7b52b142, 0x5004784c288b8b44690653ca2dfa0a8210015c2b72804fefbc8f00008c18ed75b14c623c2888451c16c2d5814ca1fd4bd6e7052b056021612c5728c041634f072288ae0370760a2c4e22ce69126c1778a11116d08551191e, 0x77c7342d000b94338b891e000032d8a63b5d5914704dab52e94ad7f4cb4814153e9cd2983f96e82aff02d6331075e68b0b54ee168000043b61680005108c18d3287fb5d6c53188f52ee084228e0b616ab75819aa98810c75, 0x2f4479abdc323a2e8badc856b895b53692829590719b324fb8a0800556ca4a08000196c531daeac8a3826cba52b5fead4a6b949943fc34a40a0a9f05a62b70058b821c8a02bca6716b3cd3b96623c474badc82e05055a94b, 0x314aa8697b36896051000030235b10c76b932a630fe14410d6451d2ea5304d98ea56ad262afe168a09522b14453627faf2084005c07f9054ac00001956ab228eac620e8b4fc4ee9baf41520016c61a16e62a2c472638, 0xbc5480000c97d369465b052b55ac0a884f5398a0800c5b29a564b251ca0a5ecd552a1680000c08c18c10d4e4c01fd31061b6386ed761920d88c47e2d0a32ea6aa8e039592548b152eb34723825682c9a3a8023827853051, 0x4c41fc28ce5a3f6308362311f8b42d1419ab3694a82100003149a8228b4d146297a61559c127d1daa02b594100011810d4e4c498030db10c76b82885ac465048185100003311d4e282a4c771524224b069141000032b2561, 0x2b200252cb952560ac1a834f4a467315800003145d64ac2a694ba0c0c600023063b5c0866de23b4640c28ca5972a4d49141b0560d41a7a9cc118004b9800a4ac19410000314628bac8144000460c76bad8821c3753830a60, 0x2c77a0756092c600281cfb4e858c0000c7f82c4725c068e2c95a12a13c3b4535566505780000c08d84ad1de2b5c18eaf959b62982c487f52f591471347d84ae6895900168ef1063c4640e52cb92b0a16742771f69d0c1008, 0x73f8e08f18eb866bc090000190d13a0037054353bd56bd0a51669169748448e2b4164d1d676401632a4a515d135010726333103543e38d03418172e2739a449b05de768508a68c60f8000065c07f8a5c58d6451d2ea5315e, 0xc5a23c3f8125175914bd4b9f09b13a270a9345851812000030accdb4c1546d8846b138b71be3f9bc1fc47963a973e1362674e9524321f993b4a43e0a351d2e94a556025825669160e82c40900094c2644216e024c54588e4, 0x2d00000654e52e9eeb224000c9bc9551b2d0002a711e4e820e672942ce000064f94e15914726fac74653711e0000300954e2b336ed8846b5d7125dca709240c26cce1462a435d064e81f00000c2b336ed88464c1626a8cde, 0x241f0b388fa9d0d13a4f99e404d3b963aad7a14a2cd22cad05934759d90058868bc026a020e49374608e0d54cae0a7e1882bae34302e539a449b035b222389b421544702cb40009b623cb3cf89d05a0b38002d001404282, 0x2b336c04260b121fe6f0080016c6a753f4ce9a6bc0064d128c040000097ac030002b336ed88460241f0479672d13e2740062c6a08028050000200327b00c0003e012a9c5666ddb12d000a670835285a00000c08c5666ddb1, 0x96801900010791d4a4ba024000060052b336ed88469f13a00427b948a5eb255a0255394a4bab02a394b5510100000600501011a7c4e84f72914bd5aac8566564dbb62982c4d51a0b2b9475859741341901200011a7c005, 0xb6211aa888f0253c88f0329775686e297a960c80000c9f93ca7c803aa36c6a74345292ea6ad8151c9d41927aac97128c11c52ee083e529b8aa2319d30212b943b060220d6ee419422e0c80000cac8a5c01b7eca23783e000, 0x704d6eef5d7768312e694d18c43000357b864756c15dbce425b05de0c056d72e270f44308480023ad5e1a11729579eeedd776e42400434b90ad0880f35ca20c0000c00b538192659761254b5810640000654e010014accdb, 0xac8a5dc107cc674f144530106cd801c340341817287a1e62c86f15d294ccc860c627b7608d10790a3d4720af1e40aa1e90b000115e20f50002c8ab14a4f5458ae803869544858e41ea3544f8c63103180000c5cb89eb2297, 0x32d8d510fe04d4a5814f54594756452ee083e633a78a229808366c00e1a1105ca1e8798b21bc3188633327b7608d10790a1c47a8e415e3c81543d0e20021a14a2ba559dc90c000032d8d510fe04d474a95296053d516, 0x5d87e67da7a0e2000061599b60c930046b133783fdb1aa223f1680800b0d0092943f204e4ecba9ab6054727aac92f654d16238a5d496334e01f2a5b82a78a229808321242c38b606b6b4eef5d726a6503b5dd5caeb313812, 0x1642c5a38e402432281832000264551210be0480026d4e141c04000018118accdbb6201419260b135466f08f0fe022ad0dc52f52c028002b336c19260aa211ac480800b6c40907152a3b65ece551c134040000192eac0a8e, 0x96296bc54b0e2a0a742740f816a5326951d41eb22774e15583f8005005165b9774d21f0004ac95ca003880001936c235899bc98047d5a1b960aabd4b9ec2754aa9252f356ab21114a9a6548ecaeb136560089d166728b7c, 0xc1c20c004ba09aa5076ce50fe000064db08d62716cde11e0141907f106a3945cba94d83aab2379a63c53a4f89d1701fe15e274ad0590b168f40c728e406400006260ac95654ba92a962d4418000180ca6d846b138b66f260, 0x772182f82e5c4e3cc940b11b8072c087a1ca318004726af70ef38ba1d0d82ef15b716394000dc5b0d5c6e0008691616d0e41ac38858b151645290bb911b80005910e62ab942c0f318c0000656452f3e1760f19a782d1ba70, 0x39a068301126b7779da0d6286f946e0001d93db28b7eb35664590b168eceb203980b0574724043103845105f39a0e929912427185b035b1ee454888d68263700000c5d94c0635279ca1913d58118c0022c43418c5290b95d, 0x14b5e2a5cf689a1c42d269aea372740c850540ec0a7a0640000604600aa3841a60b1337825d4b4d35d6bc0a51d93da5ea959535917600893b41c630dca52a22c081c59a2c5a3b3ac80e60590e48086210b95d1c22882fe27, 0xca2df8590b168eceb2039842e574724043103845105fc4e7340d060224d6eef3b41ac50df28dc000030f6d649d032328d99a062c9be0b168e3900908300003047cdb00a119305899bd8b41907f51d590f6cbd952a544184b, 0x975e038e2d0653ceba8ec9ec23c028460b52994756497b2a54a8835d80224ea76aac3186e5295116040e2cd162d1d9d6407302c87240431085cae8e114417f139cd0341808935bbbced06b1437ca3700000c51d590764f6, 0xc4e7343d01a224d81ad95b1acec9f29431e60000656452b56476d181d0172e2e516fd05c740000195900e2cd82e3a0004ba94c1fc74c4d2ef1dca28e50015d66d84baf02942362d1b91d626977974514748dc0000326d8a5, 0xb02072ea2cd162d1d9d6407302c87240411a85c090e11440be8c627116734c415d7104480d0606c0d6ca10d6782f94a18e8000031475641d93d93ad564f57168c6516fc2c858b47675901cc2172ba392021881c22881785f, 0x1ad02db42150740000628eac811a7b0ec10602d7647500a072ea2cd5042c5a3b3ac80e60590e425101046a17024386938a205f4631388b39a620aeb88224069b035b284359d7be52862340000c51d5923a8ec9ecfbc740f3, 0xac92b041aec01002c7408d074a542dd59b071ba9e6516fd05c1d0000195927b0ec10602d7654b9ab6053ad564f546063288a79946cd5996fc2c858b47675901cc0582ba392021881c22882f9cd07494c894616c0d6c8a911, 0xac35902185d04b2ca3f8460741613288d000032b24e8a7949d7600851142aab2750b00026d84baf02942354b0749a53405ac5a1c626ca996ea39414ba1d20e80000c9b612ebc0a51d93d81908f00a11abacf31b839547475, 0x79f50a200012ebc0a59752983fa9589b608a2a824fe1f06507c000030f6d61ac984a5dca70baa2012d3c11a0000628e0415dabc1edac3591065758ea10c2e8259651fe6e84611a162e24bb94e26081843000031061ed, 0xc80e610b95d1c9010c40e10be068302e5c4e7348935bbbced06b1431441c40000c51c11a7c2ec93b5900281c59a2c5a3b3ac80e615a0b21c9010c42172ba3842f81a0c0b97139cd224d6eef3b41ac50c510c6000614510a2, 0x4d441aa0d8c8b6a22740bd1b29c13b55617a0025947f9ba1c43e0000180e932cdb0975e05283211e01423268c5a1c43e28eac92f654a9589a9f42d4e34d33e0652ec4e142a4ea76aac31ac0c6ea79945bf2b41642c5a3b3a, 0xa6e14412ce80101f14d44618c00141a929c62f40000c0875dabc28eac35905e83389b2a699a689b71fe6aa9550d5642180001810d47020aec7b6b0d6417a0969b85d6049f85e800018a3846d61ac987807d3c0f988d31b5d, 0x20a9f810000018080f6d61ac8234188bd511630836230ba0943e4b29e71fe6e8320ba00006031040236bb5783db586b255952a2f6ab0c61b93cc6d05d0f80945e8000187b6b0d640a21f654a7d4180202ece804a370004e3, 0x5354467c5138b61448006859a10c0000cac809821ca55355c288d134f40980000cac35913f1e70ad44c21800a7d715f0d705340980000caed5e147561ac98780782004c10c2e83389b1d654d754d136c7dc938febb26ac98, 0x9d116c3e0000195d6bc4af4fa10eb48a3a8316e7c4e84fc10c0000c0402c472576af0a3ab0d640671363aca9a675d5344dbbf8bb021d69022b355a0b268e3a95205d0660005309e0ba0001304306af869f043000032b0d64, 0x4fa0980000cbf942a6ea7a0e32ec2c8000195d6bc564086bb2fe50a9bb36c2ca6808600316a7493a1926f08f9b6b348b0b2162d1c2c8e43458e02d0590015d6bc0434d12f654a954fb4dc3e569af84282180001828d41541, 0x6c0b4d2b05a5e644590b686d41489032e550cf55d859000aac29052000615642c70a4addb45bd0a400183ae80b40000609e1322c472576af00249085faea10c088595d809a5eca952a9f66acaf4d344c2b0590009a1aa826, 0x1b33a0130000195d4588597002c984c04222439729cd6d0856bb57823a449ad8e21ac39090a238161942187c0237f176026a392a6518564fa9a6578260000326ecdb0e29a26407c0002c4720596af70da3de71fac25842ac, 0xca2d569ca7d116ee047800019586b21e666c7b6d3da639314046800a374709c843000030588597002c984c04222439729cd6d0856bb57823a449ad8e21ac39090a23816196b0d64aea09b092644c72a6a0a7d8b74dea4e51, 0x39a444893686b6855118d61c502c3282611e2f57658ba0e0980000c8b09a984561ac947021b8e27829b2888396516c46cdd00a2f40035b5cb4de9c88b718ee0668a60000322c26a5cb586b207cbf8bb021b8e278236594a3, 0x610c26022b52e07355b2ba588aed7d36d11ecf150e25242e017286f296266bc5762ac1d9dc974bf800e8549dca29929e4dd9b62405e8002fe44c478000084c82c800018264588e4aed5e02cb8023a2c887121612ab172c04, 0x588da4e6c043cc52cab3665caad837876576ae9dcafa0b25d1b688f69acf09263e542cff128fe242d8a1c0bd5d83ae8e04e18d9469bd3911461df840a1de5e0b0c1e04c0024c4e811a11a6ecdf4c8318000b11c9720e12b4, 0x1262862807b000e18508a1000a9c49893000264588e4b905c15ab80588da9b49cd2965585d08a6cc7d572c030de485dcc8f2e94702c8000182641982057e47c588e4aed5e1471edac3590135c85685c0e12b5612c2156380, 0x2623adc03aa260370ae41a0b2001539731b800058d96253778982b57787346c800132485ab91dba23f46125634a6545e8bd000115e90bd0002a849b8023a4c090d96142000550126aef36f3dde12600006561ac8cd8f687b, 0x3299ca71322c472576af15902cab4164d1c3a09e24217ebad414fb16e984f85341640000c132afc8f8b11c95dabc1edac359184b08559010f359d18cd6728af00074de561874fa236bace08b01643d8a1a382f46c89e, 0xb02163288251ca3940000caf02c90bab451d160230b168e390708c65d820e81d1c0c4038728000080380700068e2c4720e1c810119d398af02c90bab451c0168549d2ba6202f81a0c0b97139cd224d6eef3b41ac50df28c6, 0x68eb3b200e11350104182f0f41e80000c162392ba8e1af085d475645d80228527502555a8c15d31017c0d0605cb89ce687a224d81ad95b1acec9f29430f40022c083a074703100e1060000628e3db592bc5758ea11a5ea95, 0x51d586b261e01e09a53d8c20d88c2caecbf800e794dd9b61f22d83a01141d32d300b149df1008000031471edac829425d78aeb1d4230110b01e8128580000305284baf15d54756408d1d408858ca22c90bab41ca014588e4, 0x207713118330402c472576af0a3ab0d645d802efe0039e542a8b509a313766d87c0749967285859b7515a0b268eb3b200c642e5747089a8080bcc405f034181729cd11789c893606b65086b3af7ca50c0d0000180cc10578, 0xb2000942655582367005800003081dc4c47592a0d110b69954d4e096335134be107400006576ac95d41345ba854fd460ab9725054982f00003081e233db586b24e8a063202d928a6f2b15608d9aab3542d7c04c00006008, 0x51d586b2578aec0805883301040f1181a05e0ea2dce8a06098f385ba6f2bdaa91897b35541569af8428040000195e081e2305e1f2e2576ac95081d0260b0166a70115190001d00001840ee2623ac80982c54e5182ad49cb9, 0x9be0be3f8b1034000c8aac11a0bc0000c04099e6ece0bf89a5764f804c000065649b77f1764f89d0a693f4a504000006564aee06b092644c72a6a4a7d5348665281a000032b207cbf8bb27c29a5c129534a679c00680000c, 0xf553834128a221f0002924c52e43d000019586b23363db59eb74490b200134cd294ac0c1d000019586b247f162ab0468330000314745b011593092644c768ea093b5189b25cce24c40bc0000cac35900d026c24991364e2, 0xe9350419280b29a652be18f92c6770ea106002bbd115c09a2528830000326e833ac35923f8b1b4d69e2dcf25d8a543d4d4a9c1a01d5110b24a01d00001937419d61ac91fc58da6b4e06a2dcf25d92f6652955313501d059, 0x7556441d4e0c32965ca7c5272c40895828261a8dce54705006753e0a04e1b01116d0da83320d074000298b20a01fb098c402c495ad9c8186714ee14b6c3072380500000303e4dd067586b247f16369ad381a8b73c97605b, 0xa833153603a00099c81dc44d95de88a9a5c12942800001806a2dcf25d9586b24dd8ff69ed30b10660e94d051a9c1a02dd110b24a01d0000181f2b0d649bb1fc19e40808ce967347164ad0588e4b4d69c0d45b9e4bb19b1ed, 0x1c8ad0593471c2278aa92171c0bc0000c010a38f6d61ac806a2dcf25d80bc1d4e093099c280590b734a6a8a352602812e510d00680000ca9d5054626c98a1640000c03516e792ecac35901d0464cf1fc198b10a01a03a28c, 0x162ad0593471c84a0aa8e10b2a9272cb15020200012101c1640000cae95d62c561ac9712539030445dd40831a794e458e511c8ad0593471c2278aa92171c0e80000c8b1586b24e036c9b2595c494e40c112810634e458e51, 0x5e0390592b4722199728605a04451036064790af3938bd98fa1c38d42c1043f61383ae98b51647e61040017f0ee198000e31c0fac1d00001940aa855315316c0d000018a3ab256101006906575ae91601783a4d93763f833]
private def t_0_c_0_8 : List Nat := [0x182c4723470100686a8b256852a1a103b8988c94576ae89b01d0a99cf3dd3ea99a60a04754b107400006103c47711364ddbf9902020b159c268722b404cbb22dd1baa350c1d0412ae551b003a00190029c04162b384d33a, 0x20788c282e09c1295348500000301d509aeb5dc5880803440f11d760821f28dd11152f0d705644d2a6a5287c0000300d103c46bb13a0a953339eafa7d4db4c252d5a1d499c3ba940f800258cd45101dc00567ad0a5020800, 0xbf93ca6ec5bbac1400000c0100685883aaef5d68487c15b592b09ed5d94442807ead35a14b551aa916c1d000a22a6a8db3620788c3f1e74fb2629f2697c336c2e5a7b4d1243f0000194c2528ea4d34de590065041f80029a, 0x3004103c477101d050a362a6b25610431fe705aebad16c1d000b8988e6ecdbbac084108002061405487c9ef5d14e05000040f118a9a3139e7baffb50ed53ea9c533296bb2679bb382d3da6be31743e00001971311aec, 0x4388c284e0b4f69afe5f1b5350ea88a953939e8e576ae89f54cd3094a1f0b72699a92c476a81ae15a0be07e0009eaecd569c69d43e000018086fe443b896baeb6018b697d448a99552fa7ba905383baba0a550aa6652850, 0x5ff6a1dad76ae89f54cca54cf382d3da6be31743f0000180e8046230437f2218509c169ed307ec0297ea98741637c6d4888a0c2a42800001802010e23074142705a6b4f5403a0b1be21fab08880fc0000603a0115403a0b1, 0xac5f01a000019592b09ed8b7542a8d870e82c63fce0964994128490153545187e000032fe61e01e1408358cc320e804553b0e1d05887eac95857647f9f141a700067877580e259976126bf034068002fe0a99cf3de8329c, 0x933794b4ceb0207054cf75389a2ba034000030040469bb37ec3a0caa116c54ce79ee9f53429994a1400000cc3c03c28106b198641d0080681f854ce79eea72bb5744faa6652a684cf28a712694be5b1315509621a140841, 0x59b2ec24d7e52c0180000c62a2c454cf7a0ca7033d76ae938133a99bad314280000180201085020754eaa5879bb36eeb4bb0933794b4ceb0228c54cf75389a2ba03a0000300403a068142a9d54b0e1d26ecdb16375a5dcc1, 0x94a99d345fd94538a8da5f2d89a6a85510f93626a06c962a042085629c0180000c00c0eafe034011592b0aec8b60cea855193161f28ce0014995668499aa0280000c0757f01a008aa7552c3850ac958576033a0d380035d6, 0xc02a2663caa97d88c582902064187758c50b8669b808000032fe006b0f2ea5307f092466c157f0700aea1dae9c05f0a70b10e83a8a2cee89aa01415740af4e0040000180201a03abf8018050a99cf3dd4e576ae89f54cd30, 0x511258208001da3f01c03a00139e7ba994fa9a252834000032a9d879bb2eaeb04901400006006bf8022a9d879752983f84923375ac157f0573827c4e82f8539410b10e83a8085382509faba0080017f22180601186ea825f, 0x32c155a53555a97b030f80026ecdf4c81b00000c00c0201090320c028234dd9bf84ac3946419542c645b0680e8208500ae1b14810a1dc0200000cab511944a9aabe1b00027a5112582b800afd605480500000e185a7a, 0x7053114c8830000325d04994d1371a84b4d9312baa990fc0000600800c1b03f4db9752983f84952b5fc3884bb045de269450e20000406c08c01b09623b0e5190610320d7cec6144c3205c0887c1daa22ac53c5349fa9787e, 0x231183e0370015d93556802e0dd988370016081583802f3e0618000181c4040069752983fa95aff566c163fc6e1f8a29771075e2bb29998957eab60c98e21166b36aaea915a0b21f22c5a38e40ba2940000c974124a204b, 0xa069d3d51302e0000620cc257f2219440969b2f9b82a8297e2d850c02a65f0a89a5f5569e4be50a12c000a5b0f848030372889b2f9d70a835a14803700188c8361228d6330ca0cb0e02132071bf801abb26aa8230d4a837, 0x2e1c4040060ff84b11a6428c40c830d29c56302b811afc5941b8000e37f22180800c29709623b0e5190610320d6330c8371da12ebb26aa838040b811ab0a2144a6da794e67c5b55354bc0b800aec9aaa0e232063b40bdf3, 0xc0000603702e1c4040060972ea534c69c0a56acd7f29c5f058b4714a30c63577aeaa640b8001c82c95a4581c24a0aaaa40b231800576ae8a6061800019312ab60c14a0001b8170e2021324e22cb5a2bfa6a52b59c25800, 0x52b5e6a8553502a2497d3c1600200000c52e006afd2c3049ee7408151968c0b800c4640c69581ab015d3d2889cd4c69e5394f60b6f98b0aa168c9b98a010000060060100de5d8170236094acba88d88ca320c0f841ac6619, 0x4c050404000018022c3806ab405e23297ac2a3aa855310205c0000cab56080462320d848a358cc3361c032951f9542a9cf78b6a24978815382c2b8579a78a040b80001988c8361228d6330cd8700c022c155a02f5c22326a, 0x1637f0940745d94441b8009ab606a728c4c52e66dbe12b061ad3da65488e29e0370001b02302d001542a8a9602e00006006c2588ec394620641ac661901005c695810ae9e9444e6a794e53d82da935b8585beaa168eb228c, 0x6568aed54691980025824f0f8000c28710e20000f3e80e2000660cd7d612c0000cb020180ba8eac95841ba979f0bb2fe06c00a0dc0000cb0205d475640113540302d4cc0dc1b8000195b8044d551d584f6b3606e0b63f833, 0x87a6781500030aaadfe89a000391b209a060d2418000018ad05914a51d5900356152f3e1765fc9376054b0089b602c1b8f19a782d3806c02600eb74d5162d1d676401bc3931c0d513501273288a674c24284b0e3664c387c, 0x542186a8d65b40a80001d164ad1abdd1bce3f46136e5bc9584305332a378b01b47e02180001e8543780000cac3590032979f0bb0019ed04accd5a0b2294cd8720af06012c150d56af70ef3ad31ee3340007123441c1509a, 0x66609694dc55114c1418cdbb00a84bad60a6218538951051586f1de0540016b05310c25c592b400c1c4688851a63586f4146af70ceb9d221eb62f38ba1c1778a6bde10c0000f42d1c0000c2aab582218002b41645280e84b, 0x90a208430c28022d859ac4812445b436a42a0a8000b11c8d6ee8ab51aada838911296e004300016282d0536a1040000628eac801ab0a979f0bb28c5fc9376054b0089b602c1b8f19a782d3806c02600d9b1ed5682c8a50cc, 0x52ee0a1a30962ac2328c0416220825c851c98e0430c28022d859dc373a652ee886000032c0a9651d5900356152f3e0042ecbf936c058371e334f05a700d804c01cd59374601530962ac2328c041634a6e28e4c70a229804b, 0x42a88e05895000030f6d61ac809418d275102180000c51d5900356152f3e0042ecbf936c058371e334f05a700d804c01d6e9ab6061a296a960a84c8984f529e99d309cd465c10865682c83a09e295760733b7bba0a800006, 0x177f0018f10d936e69e0b0555262608613194693d3c5100a8000b11c9162fe06c00c04d5a0b22aad1f200308083842cc9ba30e084aab512e734302e513000058ab526c52ce6bb95ca1bc4b800162d81ad911184359b436a, 0xb5d759448460038062182a0000300400605412476a949eb3940d28651c046b2561510a5e9c8319634f136651af305c088000113541b82a4be11a6e82a00160415553aa8a58150000180dec080800ca3ab256152f5ba7c2ec, 0xe61e5c9086001540592b42942a9a59570dd70c470e318af944c000a362668e551aa169ad3dfc1621a156309b3a7260235902c0ddb05c822210ca62d0776218000b11c9546a82b5c48da9b49114488596208e1c702c1b800, 0xb4f7f2f8da914e0027c4e84f6261439f2a43536a7a8a5167f44c000a3ca56a8506b1a9e44c00052b5421a5511f93dd4ccf34e14728d89910cc555a0b20e851c4c36029f79cad4386aeb6c371983426996d3d11ba39c332e5, 0xae02199b5578fe9b458cf8a36a26a8074558724f345010c000065fc886a547e4f79ce464035fbabf58700e0353954302d799a6a069688651826157270c172bc538b11c819c182b4164d1f2004b2943560207190a218005a6, 0x1316b802a8e4cc0ceb856e9f04a2a728c0f41e80000c01021a6a811ab560a5d8069ba612b856e9f0161470332515394607a130002a85510b02a54e4f70b000006011ab560a5d80800c4654a8fc055374c24e09637f2d3da6, 0x9761605887ab5c0154747fac21600000c01021a6a811ab401a6e9848ff5bab0a8e152a727b87a000030430119760200307a131374c25fcae15b97605851c1600000cb5c015475fc5d82600000c01021a6a811ab560a5d806, 0x82a1a00851b18c9bebccf353002c000080172ea5307f233608040000180200301197760aad086b0216005a8e1520aa7b9840aa02c0000cac316d4bcf8016bb2fe0f19b734f05a70aac9d93ad190160000600810d35408d5a, 0x14612fe4f80560280000c01731eb187faff5665300800d542a8dae9ba612fe17c14a538158b1514d1c3a0ea02146c6326faf33cd4c00b0000303fd7fab329804006055374c24c69c17f0be0a529c0ac58b479f0a414612c, 0x3081e2e03fc98ead059347162998724db06490008011aac57b04d031d402c0026f4dd4700880001956415a770c955a9a26f0bb460080000715fc040069f00aefe0f10c81b26dcd3bb582c6527716a02c0007f00c02c1c5d6, 0xa2346c6326faf33cd3629898c128004f80113824c3825333cc08a6f09546c1c0000181febfd5994c02003184b80ff0028b1bf899815cc7930a5d4155fa5aa2c7554e0200000604994c4640507faff56404006c560e005a97, 0x173e14812c016002bf82b0461902f5320160000604994c1fc8cd59afe028058100700aefe06c00a0280000c0fe0227c02d2580e2afd5614b31e4c0842740e00000c0fe0227c12c05aa2c1c17c29c2c425038001299a3874, 0x25602d98d534c802c000080152e8a958752168ea829342202c0000c0100182480ac4761ca310320d6330c80b52a3f2a8553102a40d3802bf63b8ce0c0a654dc5800a0000300562320c124a358cc3234ac380800d566bf92b, 0xd00400000c00d818015fb01587807e23b0ed7483550aa76330104108d10c05800010018054bac2588ec394620641ac66190163babf0102015fc2ba88a734f27327b5237ced18b00140007757e2140400000a97561c04006, 0x5d8a5d9b4f8a22a4ea70101915e5364e0b4f6991c00b000032a700a02ea3ab24989dd1fc19a8882b4f0080000195febf57c00d818015fb01402005cce8878080b98651d590f6aec52f3e1498109311fc1986801600328825, 0xc4602949d4e0820426a0984ca599c14eea234f0a80c7020000042905261040b82dbf80413a010000a0942d1d082000050081521ae8da740700000600a010018015fbc0d5f2bf57f01640f11dc499d10f0101730ca3ab21ed, 0x1602148038ab32f408561020000060085200e0f6d6420771311e37c7e0280301c52ecd966b475682c8084d20c20b44c265054e0a8891c2a0040004dd9c169ed348405a000060085200e2b22cd164ad00e34700ca5c81dc4, 0x4ef36f0585800002c0500802012854d1ba309d00800001840ee26230118df1f806ac9584f681c52ecd9668b168f9027c02d1640c2022747060a9c15fca3145a6d91c094ad4ab1cd5ca1d830097094001ad8951c41280000c, 0x10019470a99eea702c506521542a8d872555e435ce09316ba5dcc908205e62cd2518408208004c099c20d6b082001480052f85384a0680d600002cdd00a0000528e1533dd4e00800c9d2fe06b93a3c5480349a754eb5d87, 0x52ecd966d4905b05d365790200000600800c02f1fe3702026420d64ac27b40e0a32a52f54bb3659a2c5a382d5682c87212113c1a2a9cf8a929d02fdfcaf20c8134f3ad69dc05800010a42a80685261f4340000180400580a, 0x5200c94705b97b538308515272e40800001802008290016126d7550b0ea5002ce0ab25f0a70381621d01900001802c2480800c042a9dd6b0f374c25fc9f09d0080000180231be3f0161240500651cd76b25613da16c0e559, 0x8410208006c0b10aa0df1440c80000b0203f14a8eeafb4094a01a00002c0457cafc428080000180280300b092040015fbaff60076a941a53d67281ac46a194428ea732c69e031ac89b13de51af305c0580001602804010, 0x52a3f27381a508466c3caf8693dc24806c0c00afd80a01040e8d8215d8bfed4277886a7271ceac04a4ed71849c12c6bcda7b4c29d408b1a1a3931c0678baad059347c800c2f814a1ab010191116d0da968041224eec10800, 0xaa3382d35a72332c4108998683f27381a5094dc050b20e82c63f8a7be35928e047a680c96d65e5a8b61a5998342675abb6079e374739512b422d728730f2e4819000164ad0a509e1330d0375c311c315c683200003005810, 0xb4d10f01551064c258a83389f010298b1b3b7e4e48e46b2dfc0b4e30234c02d8d71ab70c0b000a3826420b60b9010ca638d0b6000588e456b891b5369222859072c48123402080001802c0829500d818015fbb0f37621e02, 0x20a540d10a02d54ea8602887340230100000300581052a3f27381a50846424806c0c00afdd8795e0840b5d6b5c2b30144302c000060210160414a8fc9ce06942119b0f2be1a537010428036060057ecc24e09bb2c65e5a7, 0x5395ac0780001805ac380802006948005c6f8fed3da62f85399f0b10701d01080002d61c0800800c06aeb1849bb3e2fe2740340000601001001ae20492064a851cf80b00680001001154ea829002c0000580800c00afde06, 0x100431fe3701403d471523db592b0b3605a07058acd00ca5c05a9514640c255c4520262889284d95e40b0000180400561e01e0200b587034a4002d51bf89d010ce0930995415c494e12650ce120c28f0c8a9a6f3dc1a285, 0x300b54e0100431fe3701403d471523db592b0b3605a02d4aa929a49800329700b7f13a37f5054803eca90382c566830990e0a8fcf80a3559442355014dc2588212928d0a640808d1db035b222350620658120680000c, 0xa4e17540dd400a000060160100400500f51d592b0acd039902020b2c7f8dca91ed66c0b45880652e02d4ad4e00aa4afe4d20fa9d1304c89f0dfdc1051128a0aab4a3a3f48144235034ad4a49382ac7357286f0ec181dc805, 0x5fc1d80f0005fc1400b0000140654dac95862d99c00c0280000500d51ea4a6a01000002d25a449f8030000180180400a01604007a8e52b592b081c52eb3458b475682c87201600aa40254f8a922649089e4e817c32579, 0xca16a3dbb6623b80500000b53548002bf63b9448cb01e000060056dad998aab416588c8189ebced5c04ada16f48811106c244b9b8d4dc3cfe2c61510e6375c50b992e4fdd600b01e040915f78e202c0000500d51edf010, 0x1622f02051ca28a653ed5f92ea240c01000188c81a9034e3b86051c6164000580000a0318a8b7a9a0200545b0140000280ca9ac545b80801588c818bc08002c39289abea694cd1401400002b1516f48b1190301402c07d25, 0x2e4d25abac466b537090b70134896d091118d8491b626c8d9575180622d99b5b6c65adb5ab0365ca0280855200c996a3cf8b76ea453ce201400311903162c545b80b178040205f64fd4f278a7c4fb5e00800001916f11903, 0x3125d3402094aa640d0004fb25d34020538a6662018000032bdd7a4fe6da538a77053740b00000b29a9152500d51e7c010af69f54e4970409a00800062a9f258d394cee166ddfc020000028b162b719918b256979e1c2db, 0x13227a1992fa70a5ee51400bb32663cbe758b68a8bfcc4e3748022c5cb600ad0791ce1cdc902d000005baa9706400251a43bf92741680003408534a689c125e51a6789a90efe49d050000104a553208400005a8f3e00b280, 0xc040e01d81105a000088a7022000065a6b4f7c6bc5779d146e8e01108f4e140d3b9518d65d8494f48b2c097c0220021aa59076000b5e0697cff01c0000180a00d315164ad2f3b574d338133d12af00b4968324873a28da7b, 0x9ba0ec0000c8b7380235fc88610300e02a374724c4a35120d264cbe5204030357e17c3b41d8000180400d02d4fd3a01c4aa53557d4ba6da16f0c0c02d0009a453cdb070000028100355367182805a08252cdb5357f221e01, 0x1dc9d03205b0000302b58152e3b6ad058000016a2315a9a11f11a0c16e9a881881a4402c5e0560814702500001916c235fc88697f00e0251331e5f29c5209670304700011a6e84600001458d4d0140b41d80a0000ed2f846, 0xc20000280caa53cea20b162b719918b256979e1c2db2e4d25abac466b537096236e28305b80925c9a881822a454956d54513c2453288c6c248db13646caba8c03116ccdadb632d6dad581b3ad19f2f13755f0b068d42cf8, 0x469d176243c0d80a21cdd4cae095229c94c1840000509554a79d440c2611fe002486194308000cb47032800018014774f3a884011658009230132af8a8a194000050193e13b8231dc4580e2740c94969a0164fea72b604d, 0xa4a9feed4a70de00006315ac83d2ad2431da0502ab8502d2b00b000bf910c53e0197c9b4370009c13745386c0000328dd185d890c344e09ba29c3580020771132b82548a72530680000140604aaa5512a686120746e8c5c4, 0xd60000655a9772ea6ad818fe9d66ecdb9582d63ad780d600076a7ab021840000501812aa94f3a895343086b02d3e27451c4f64bd4bd5a1da9eac0816000014065520d61b0370164e01beaf816000014062974db465bf056, 0xe1963fce00de002abb36c7f8dc7c872000192fd92f5041bc0000c62a2c95a5e76ae0496d061977569bf06bac38af0092f53910d2ccdd9b60e43580001956ac14bb62aad059155bced5eab8250d65683a89d4b29b23fcdd, 0x65adb5ab0365ca1ac3787307b8ff1ba820e81d91597c9b72b1ff9778c129cfa836000032b225998ea703b0009c1374be0740000140651ca373cc77065200a165e5224dc5df04873000016a684a9d01be8d816aa555c12872, 0xde0000280ca4b4d0bb86b00001406277acc4593a064a4b4d0bb83d0000140600a1621282d816aeb54a79d4462b719918b256979e1c2db2e4d25abac466b5367451ba380496d091118d8491b626c8d9575180622d99b5b6c, 0xa309c136d5f06c00002d4d05a0ec16800018016a68b10155127984a0b60581b03d0dc1bd3855f4dadfa85d255005de9e80a0000140606caa4c56b206b0df29a5629c70b42c378000195d58a97794e995362a489a3d29d385, 0x5883915b09237ae01abb47c4b79d842a15f4aed9e36d11e16c0000a1c8c555a0b2bced5c1683d05a0001e81607a0000284a9e75118a8b25695d41b4582aa3843b059a360f45386f07a0000280ca893cebac582aa3842cd1b, 0xf200006005ac954aad1d6b02a59524e5a4a1dd44068a729ec3780000a032a6d4408f54a7980a2240b5b5111588e00724f89d146e8e1844f6484090cf25f5142c0d74ca196e24a7048106ea041000448e681bb3ad65b5111, 0x9e61e44c89e24217ea287aab43b54b5810f200002d524ee3bab62741daa58324d4a4a994d587a00001406564a9b51023d529e640e8c5c40f3442a28ad4cb8ae534dd50110e76e0209b81aad2740f200037a774e95f6be1d6, 0x835d41b4582aa386b205920746e8c5c40fb568eb4bab02a714b5785493953607706c0013ba74acc1f400005019536a20479e60288902d6d4445c00e40821e53855f52e9b68c5190255142b07a0820000280ca9b51023d52, 0xa758d4430000189c136d5f1080000280100742c3be51a4a5dd4053d0fe000358f40c81dc0000ca3746020a704db57c2080000a40ee25520ec1ac3382c9bb2b132aa40820000280ca9b51023d529e60288902d6d4445c00e4, 0x11ca06bc217538e381987b1d728dd539631a2380000c8b8589f819333112c470000195d4bbca71179469d44d5008920788c000032b0e2bc02a7221d789ba9b045800018bb03e8840ec1aead0670583b66ecac9745dd4e4a7, 0xaf103d1207300170315ca60fcb34a2cc72ee53934cdb12a002704dd29c2500000c0c35684700000a032a24f3a9a11c2087f10d47274575119488c3a5511d945f108b0c32ec4600094d4704cc586104be5608aa72cd8f340a, 0x1dc9d04a2cdb817f0324dba4b4d13f890af54f940023000016a6d4408f54a7c4e8a386113d92f52e23ae00650ca0000280c1c8be85036d11ead2a6d4408f54a79d751c21049087f10d3e27451c09c232b208e0e62504aa9c, 0x9c1374338230000155a54da8811e798e424219411d198e62100a2774e83b811800018bb25f014ab419c160ed9bb2b25d0558995e80a00001808c3088e9769c04255faad7f14ba759bb5c2b926c0460000280c568c213b823, 0xaa00006005a374623997b5d951ea90689c1374338360000140654da8811ea902d014448e681bb3ad65b51115883915b09237ae01b4b6657e47c1b2b45f4c21b68a011ed359e124542cfc7f3628701cc11d1ba311cd76068, 0x17f26d8469f09a419097000154464db4ce1cc00c9d4d0276bdb754d21cc000051211cc39d470e6000060555d81ce6da67af6a653429c92e4cc3980008c5eefe0900017f03988c00110c33e01c058a7030730013826e867, 0xaf297eafce0930a2533cbe06a26000005018392a68360e74704b8989f14522d84653310d2fd5fc04a27034be52025c00005018485b4b6aa9a5acc20bf9300193da7e25f4e271a9719d2fa64dc03ea62d16100b014ed43898, 0x42a013449716600002d4d12001856bc34b20614002192e9a0580000ce9a66d8ad000ad1840e4a374709084e13088851a699b697e7427e0435e2078df1580004c4a3930f0d3f0474b2085340a30000327c5148b611c23299, 0x4fea629a4ed06ab9eb98a000162c60c0f140000220420840000280a05a16c119126d4445620e439aad8491bd700da5b354d568be98436d14023da6b3c248cfdb1097158154480b0a8e2cd2cd780ce99e6d8970000140c522, 0x9037c2c59b112d138511c315114c5603f07e00022bd8158001c30a81500031111b1500005409610b14c4b00000a0307254d9b77f221a5fb4f699762ffb51806a95474da2cf20d7b8b055470a240b21a2408a09269f258ca8, 0x12d54aa38b3af75e8130df8b05543405907e000064e08b611c23579bf910d33e015132fa554c906ae094c896000014722bba9a281ff83f08c97c1f80000b8e0722bb37b536a38b39ef5eebd0df4ce5566edfcb4cbfed445d, 0x42829d801f0005fc0f81f000032fe5344fcaba9c0b500001472006049712a91f54cb1745058b0bb3fc5600000a39003024b89549114e04ca2802ed185493fd7fda878762e31d9014400293d234fc280000051c95341fce0, 0x147255258835d0b4dbbf910f00a6db50e00125c4444ad80d8ceb945000fc934fc1c4541431e049e3dbe91357c05d88773b0ac2a16176007c0017f0a8150000051c9549620d742d36efe5a85ff62c60c5d8fb0240f901, 0x51381a5f29007e00002b50588e015b01b5cb5341fa5c03e11c235fc4bf8c9e181f000015622b61c8aedc054d00c288b5a6915b36efe443b4f6997fda8c029b45648116a1740f85403e001112a49ff5dac58c11be42207854, 0x224392a682d57eda9b49cd23e445b301b56ce016259d37a249ac85b04625ef3c38624c38211246c8c7d9a01903f46e8e09807f54a740064fc0902ece3a714c2e25235349b93288e978a088001900011afe4434bf807010a3, 0x42c35eda98711502405800c4640c058bf0ac02c00005019472916232075340fc5b01623944d5f534a668a01f0013e00301f00039049612c46dc4c899f20cc217d618576db6e508f678a87128b8354339cc81b0000140600a, 0x4ca0b4275199456e6dd82d000014725521ae85a929876100b604dfc1140b01680000a392a952542c35d32987753026da88a05a0031190334e5ec5e0230000169119161188c818e4a9b4702701fa888313554501754a7c4e8, 0x32000c2aab58c0640018509002c00005a9a0287211203388cc8822612c555636a6d27342dd9d222ad8d5359700b100d80901608c16d44a8e0180500000b534c880b0474893502d0115141680000a9aa92d52c4640cc8e12, 0x13f010a3b091f002c720b23239031283d076042a901a0497100cd1b9d01753f5239c60a29c5304ca9ed4d4e09bb5900880a000014054046122c84f8190163e07f63d8703fd8b9471c86472062507b5341d8100349701c0a2, 0x4acc258ab08558da979b680b414954321240cb99eabb0220000280caa553405d44025516ba9844f699497dc452e09264cac4cc02c000050195480327e04817671d38a6171291a9a4dc994474bc5044000580000a032a680a, 0x349941caf8538f880d81a000011ca01b0000325d8490c29eabf2820340000280c62b675acb08a36264055c86c010e8e2d394d4894e564ac279b28caca722343d93e9c0284534a7032001b02d3222392e400b6af70c7e8f7, 0x4390426066022000b5bf7b808b08058050e06c004e89f09ec51a6989f36c0d00000b46c90899015721b0043a39536a2065aeb16070b8e2af5e00c97789b1d69d62b0359440c800018016a2076ac95d6a6847aa513e6ecdb, 0xa9a0413f0280325acc227b25ea5e64bcd260064002d3b90d82bbd780cc38ca980e03200002ce89f146c4c80ab90d8021d1c5a75347201123a2c88712162aab17281900c9fa7181aa7033ae538c3594ec0d8a389a9a4a9cdb, 0xa89534bba808eb4eb1581a7c423aab8250340000600594ebe2981264dc0680000501802ae451ba393e2743600222c58ab4b16402ef6ade69170c493616b648d69920648ba5b25f42283f52b181550cb1b6b58b7ab9462843, 0x164db96f5ed696d208a00b0a63f6e1a5618a249b0923240c91b22e91f57d0c0aa8620cb1b6b58b7a066a2016aeb160aa80e77a225d381a94d4894e255477592b09ed062df99b01b3986d62b00b000111bd81b000016bacf3, 0x4189a867d4502354a7c4e84ca9ec0192f0b04af034d0c0510c0880000a03005d444d48328e51ba9b16c40d14b7615adf49701ea000880000b5340584707f5100580000a0328d899015721b0043a38b4dadcf89d004458b15, 0xb76ea6fedfc0100031182220c40db8e125a7721b019f16f8608eb09b9414d5e0ce170485cc81100002969dc86c146c4c80bc2588db890602207ccf8b7c3047584dca0a6af0670b8242e640580000a02f0951ca37536a24f3, 0xa9a020591915bd7b5a5b4822857c0492e13c3f6e1a56124d8491920648d9174df4302aa19636d6b16f5d701903401aa380800188c819a70802f00d00000b535355bb4d601922577b2406400005c2553411d5200c022a3a65, 0x41802808d22c4608881b71c2402d69dc86b6d80591915bd7b5a5b4822857c9709e0123f4255c34ad49449361246481923645d37d0c0aa8658db5ac5bd75d6ecc15b50060240000501404711822206dc70900b5a7721adb60, 0xa337014b88e0320000280962a2c6a680b010240584f30822183f8190000158a8b1a9a02c04090a8951c398b00120000280b01553709011a44022a220c4d551404b150462c6a9525118995d4982b6a00c0400000a022a226a, 0x62a2c42a8020034640d02159a1842b4bbbb40680000cac83d29a2774ff5b2bd04d5380840000562a2c4485250340b097cac4da19c46076a8ef0c0f80000200e8c5190c99444701a0000158a8b101002ea681906d1cc01001, 0x32026a680b01007d8a8b10aa240038844db3cf158b38995e8038000180158a8b10ab5497606861214c0a0764e97e6670070920b1b7dda00e000028190135340580803ec54588900e60da7981a1080513a2771dc0680000c, 0x16305e2ed81c7026e694969380640029c975298268ed5013b40a00000a029b00076962c8045c8bf94628cd0b93b36c23268a895d43b81268edfa92a802ef4f40480000a02005d4d1200240d007a3142c3f8b300e0000281a, 0x8f548058095d8029b00076962cae44f3aea1f44255a0d6052bc0194d971253849206088bba81b0227a9ca9670a035a380d00003002dc40926a81252501b4882fd49a8a9f806800018212ad4bec5f6a17fcdd0d969ed32ae, 0xa032a680808e0680380bab406424c174d81b00c800018016a680808f54aad58152cbe13e0b34fd5cc0c88e92d3bd33a849a40640000c00b53404047aa402d760070d13fc0c81900001406525a689fc0d00000a032a6808, 0x78607c0000c00a9b6afe0153510ea38460200000280901002ea684701a2cebb8104db8040fc4301a0000608b98207c000050115342380d1675e2bb80900e02c0d0194e95a80fd7cafb8a20bdfe02004000277c4d38c0f800, 0x1b512bb01003f51c033c30709a458b4767536c888af1ee092218b56d4da2115c4c02500670ff4ac42010e410120000281fa8ef0d34d765029b2540c39892946ea1d4fcfa69f1431e483438bf210a5886f0210001192f896, 0xed2c595c88878070126dc0c9d314d5a0dc9980a347af75e83c81903200002d4401201c5900801602ae45477985ac19243162d1c5102100011afe63201a0000600501401d6f0536c0d2db70b201002d69dc86b753404aec, 0xb90059a3879024a5ea28560f401c00009014d8003b4b16402005dc80333cc0b08468e1e40c80000a0200ccdb9bb5340580901a084038b201572059a67af6f30b5a43162d1c510190000140600b5d95340400901a08405360, 0x9752987e3a3056a5876aa40120000280c00f534b58325d82a715cc74da02000005a9a02c0400901a0840cdfc9bb36c038b34cf5ecb583200e000028080337f26d80201353478cd3c174668c0010160341080a6c001da58b2]
private def t_0_c_0_9 : List Nat := [0x4ec9a65f4da13a9a0050000182a4055279d002f1181220c05b0c8197f008409000c3d880108004ff8840c800aec51041e1202c000c1134002a5c090009741347e58201600002d47be72ea530fc5496087680a000031760a9, 0x3004dfc9ba2a43426f9743b47e582aac9dc0900000b534068080140200000501551c0500000b54803809bf800a6ecdb4cf5ed344de6de9957c27d9522a4054a628a9fc050000182a4050060249fa71d234df57d64ca5, 0xa4adfb28d9916390011c049aa8d07e5820320031c1870f8cad15daa8d208c000070b93cc6dd4552c0840000c00b59000802aa4070322cd162d1e92ab4164390d5c4cba60640000cbf936e6e801975298248f6ba6192ed016, 0x9e740ea2af80169bc76a85aac020004ba94c3f1525821da02c0000501801ea680daa4022a24f301200401813032a5d3dd64a4b4d054a6f016b253b80800003002807aa551004dfc9b7374018019e604ab201603208626522, 0x52003c010c92000ba4b0020000140654d8b788c81807512006fdd5f5209bc020da008000022d10080000280c00f5340445b08c2a52fe2b98ea240400000a03004007a9b54a7c4e83089ec97a97ac82a65d4c70925ad32d44, 0x206dc709007a9a4d0959a31dc2c4af8cb1c8c2408e1880816ee50b819c189cc82100004c0092f3049ee74001000017094f8a8e9aaddb6f9bf38afe0a7bfa57c0980000a03004623206dc709007a9b16c4083a15214002558, 0xe00a916232060050654d00c9fa2d83aa782a428532506a6aaa80800188c11106206dc7090b702386184b15b95010588e40b62e0670627320080000501801ea680800404c00a97ac8084548010000140400202788c11106, 0xab203c0000cac2071690ee01e000060050115480200100f3e2a380a0133ceba819bf804ac5cddac82c40b37e8994940500000a01000d4d08e07ea200800001406007a9b88c8180201004e2d83a0082a6ac00f0080000280c, 0xa4a006bad44aa538017a65a06025380030c942b28cd55e505eab01200001406007009298549edac359004525aa4df812aec9591fe7000fa072853280f0000140600700929854d61ac87b40452504b2b23fd2201f3547e0ed, 0x1801481dc40114969100f16261c0380494c2a6b0d6466c7b6a95fc0073766dd9ab3394532e388cb9028181603205800019656ffd27c7403200115daa8d2064003073f00580000501840ee24f301e01c024a6153586b2008, 0x6c17b6eb911298d21b0ad03c8b94380197507ace9d787de7540e00008af680c8001620c32033a5e014e020b2568393211116d4448290f702ad218dc222e40540004430ab3d7581d55a0555832b678271662fc676b1c0a800, 0x6740c20201583e0709b2b539b8ed7286003a17c0900031029309c8103a00006005a440229280700929854d61ac8cd8f6812207712a94f302cbb281a659bb69ed300f0660552ac824760f32040459cad2588b1a88006bac58, 0x2623ac9b3aabbc370ae41a03800006561ac801000cbb94e125444d5ad2b340e0001623922c0b268e5542c8e102c0000280c9e603c588e400e012530a90035d6a2008aa440ee201202cbb281a659ba0ced3da65682c9a3e40, 0xaeb1600e5c85685c09b05bca2e00310e1958e38199564b2048000050180484ccf301eafc8f8b11c801c024a61527b6b0d64011496a2001aeb1600b30961194556003a732b2ce9e65d80cdac87b9c096417af017a070508d9, 0x203cbbcf34df4c2a6e2ba88022a953aa7af8ad5e51ab402d4b01c0000140600101e5de53d75a8801299c4d05e9b019cdd0240027980f02501184e4001e0000280c0242667980f1623900380494c2a6b0d64011496a2001, 0x163161b05ed222d21b0ad03c87ad728190e00640041f1623915a81cc760740e0001624d95ab8e39a1817281c00001407d440115480200100e04854cba1f80714007ead42502e00bb04a580900000a030038040242a65d0fc, 0x6740c00a8162aa386022a44cb3826edfcb4f6980e0191529be5d0fc82e8f2c10a50320000600500203cbb80800e012a255294f5d55a0165489966edfc0133a0f6ce0b4d69ea688bac8cd91c53802a9564123ba6713720404, 0xb802e5d2961f96080780000a0300901900203cbbca7aeb5100455200801ea6c4d5006d9364ddbf97c6d3da611622054827ad41d02e00bb04a580900000a030588e400203cbbca7a895d62c4f3011548020075682c9a3e40, 0xba3900300000a0300780a0115480200197412532ce04d20826204f5335e00c800010028078060080041301289a0480000f0100100082004d2a6bc2680240000280c0115480200100f5127980f2ee04a9d533a7a7cdf10a9, 0x9729f973a915cc01c00001516a667b80600013e6200400001c0080401403c090a900d5d9e184f4d33100080000a0200500f00c01000807a9a2a715cba0323f05000b5481353fd7fadea66622699c01d84a8725682c858b47, 0x52d1b952539008002b55734e8028000272675aab9a7401000000cdbbf802145a9900d532bc0a90080100000500354a52cb9522a11d1d839d00d40400000b54aa0576a8ef0d3480415201a528074fd4940380000336efe4a5, 0xbf954a7c54701201a73cc4972a714900a01000002801aa4982704dd4d37f27c54701339e4ba6100e00002801019548038044c13826ea69bf93e00486c00c2c6af8674daad00429c9ef5dd308160352895700a52555a0b8d8, 0x5182b80500003e11c0400000801c0400a9d09fa49ca54de0180200000a020020079b77f005540aecf0c8681016aa069dd3e55c02800005018020020079b77f2a900900d57e624a54daa713f5770340280000500201003cdb, 0x9c13753ed37a4b69ed32380080000280c003592b08b48b6a30044a5972a454985cb06505424e7014000008054c56c6700080000100400a0160100000500202d315b19c002c00005003502a7cc4972a7149d4328202c00001, 0x16357c720674daad05934701f5e80d01655c1bc082854e955abe41700e000065304ff4dc080005384cc0780000a00406552009592b082052e9827c4dd5d97f00580000a00406004ac9584f6b361680281002600e982bc44d, 0x7f8c805800018010058079b603efe0102d69fa554e84daa6aaf807000014008079b77f00580faa53e2a380900c0625cd4c522a49d181000124e52a6f00c03c0000100a03005d5200801d304e09ba612fe4f8a8e02436006, 0xa374701f88e010a4e5c818000006624c74c40480000c00a0040580708d7f00528cabe9b5448b401003e624b9152a4e8a1414fb39c0800001801005a9a52f57c05800018014008042d661003846bf802a63cbe9922a549db2, 0xc3001c05800c4608881b71c242dc08dca612c56020b11c816c670b8242e640380000e02805810008a640357b152a62b18040000140081000e11afe00a0080485481801b53c0400f972a4549ba3282a127380400000408007, 0x956aab293c1354809807a4a0d53016d2fb3dd308070000300356400988c54802a654bd3f01301a3f007802000014818d20755fec151e50403c00001ab15554980d00003000d64516a64030a9ac6a294c54a00c00311906, 0x1623902d8ce170485cc80d00001692d2f4fc0600000c00a0040262300e34801006ac840c07cb91dc1a53001002698855ce2068048000010085b4becf74c204000005002a4ea9525522a16bf53750403c0000c00a00401006, 0xc460346955aaac04549a9202739c0c28701a0000080c00c01311822206dc709582aaca4f048130302dc08dca612c56020b11c816c670b8242e64088000180180262304440db8e12ab155406e090260605b811b94c258ac04, 0xa4a0340000194a172c195850939c0380000201005802518a680980600001400804c4601c690060256065f00252354a922627c20080000c0040131190311d4707a4be00e34806806ac92e436a69b7c0080000c00200803004, 0x202d25cd561dc9806905eaab6070f05752d631fc0020000300280100802c0155f168a4406a600221726c8104c404c080000180140080401600aaf8b45220353005e01ea4ec00131f80400880000201405e2320601d49835, 0xc055d3034d300c00001001018016ab4b9abf88c818d21dd556b58044c401adf5bb8b738ad88040000090612b52f2f80300000401400e231a4832a90134c04acbed814c2a5aa98040000140080c00988c819060160080355f, 0x18005304ddbf9381760090d805058cf70ce9855a41794405a6a2965491ba58811000014060089bb7f2705523093e17626d0129d0360141635e8720675682c9a38160de0400000200b5d2a3984010000010460117f221847, 0xaac8dc02006aa4982704ddbf8020085663093e176009022053208040000140100101957f0723700d549300089bb3800857502204876cba9a97668e0a9ac80ce3fab402c0400000501154a8dd0352d3502e07412905c09000, 0xaea05a0bd1bab23f00c00001800576009516a727b81400003000cf85d8a2d4e54c02400002801019549452609c1374044c6b4f69808564ac27b59b47f1628731c45f02200000a8b152a727b8100000140080201957f074b9, 0x5d9586b20b11c861c0b30961194556404b3a799ac87b143720b804e56a16d6236a6d2484451f5802058002b402c0580000cac359019c7f5680580c80000a0040100c02336efe55251538263010024052b25610667f63fab4, 0x9d1586b23363db75a5781662a0c412ab416547855155126b6b2f0e45a8b61a599828ed5d8eb60588c8c71053292568b900e0ead244009174e069b09233bc8ed2ab62037159b28292c2755e800e00007a1401a0000300cdfc, 0x2c0000600200a004025520233482480eae951c04169bac044000050020080604902336efe55203175932a8b5d93e2819691db5d6aca6caf0038bba87a660380000c00a0066d849aa4996fe2eca0606476d591f94722c099, 0x51531a5e4a8308a5854d79ad95f6ad4e75029d03a094a694728d8b1568d1f20015504264722140602a890c04b4947a9c41f0960dc414854aad81c61482221a81e34f5caeee3203e02a00000846bf910d5c601c052fb03290, 0xad9568959a4ba95e68f2815054d00a80001800800805ac8047119031dc01135010ad958c6928aab01a40a80000a00402011014a300a84702153eb1a8a0220000100c00201408846bf801028a8c0155d2b584902d53ed9550, 0x80080280101951eba552522a28b4cbc3fa1e2eb26015384824cdba0d5fac0dfc4e80440000200a0040201141802c0ad52027495450633fa1e13d8a9007418c100400000800805018047119031dc02d06004518056b58d2, 0x800ea929141802c0980da4a980bea7b4c29ae9bcf750a1700400000401400804aa4a46ba5470220200580da4a980bea7b4c200e9b98250b4182e0030000300100500351eba011abea5ea90084c136d334be9540d404000, 0x120000280400203001d5252341a73cf7746bb013a9c022000028010080226edfcaa4a466a4e001a00c048fc9d16001ae0c0120000280400203001d52522172c0d83092a4aeb5069cf3de6e827bf8a717600d00000802801, 0x200802552522021454bc4c000c0700d9b72e807d7ebf8040090143fb3a0bb93a0040000280c008006a929101003404a609b73141adfcbad3a1493a30100000280100802006d525233826edfc0120454958074783274035, 0xabe0240000c006008028015181465f55a01188ee22b8a9f6b80ba8a9780200000201800c0080451956ab205120634847558b022a548d0401000001004002a4c0180000a01000d52522021454bc00584809863bac00800005, 0x100480a00a00c04002002a445a52497cf85310050000180580a0000100280900200801806b06a46a78b45712f8030000100080080401401a620a994aa49424e700c000068020120191b80600002000e0e01a0000400c, 0x40180082a00200001801008a480080000a00ec180300001b09006000008028039b200800007002009310020000140180a008020038070000288180a0000240180cab4024000090143480480000d88c0500000a00ec0809, 0x9]
private def t_0_ch_0 : List Nat := t_0_c_0_0 ++ t_0_c_0_1 ++ t_0_c_0_2 ++ t_0_c_0_3 ++ t_0_c_0_4 ++ t_0_c_0_5 ++ t_0_c_0_6 ++ t_0_c_0_7 ++ t_0_c_0_8 ++ t_0_c_0_9
private def t_0_pt_1 : List Nat := [0x1ce000003340000000408906201]
private def t_0_c_1_0 : List Nat := [0x350911211b]
private def t_0_ch_1 : List Nat := t_0_c_1_0
private def tree_0 : CTree := (.node 57 (.leaf 11 11 2047 63 4567 88 t_0_pt_0 t_0_ch_0) (.leaf 2 3 7 63 3 4 t_0_pt_1 t_0_ch_1))
private theorem chk_0 : checkSymTree 480904 105120 autsM_0 autsA_0 autsB_0 specs_0 [] tree_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 480904 105120 G → False := fun G _ hModel => PC.refuteTreeSep_sound hModel specs_0 tree_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
