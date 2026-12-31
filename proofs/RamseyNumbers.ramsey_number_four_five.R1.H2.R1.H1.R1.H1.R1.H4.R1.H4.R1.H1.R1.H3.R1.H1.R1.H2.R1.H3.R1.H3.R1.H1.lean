import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,2,1,4,3,6,5],[1,0,5,6,4,2,3],[1,5,0,4,6,3,2],[2,0,6,5,3,1,4],[2,6,0,3,5,4,1],[3,4,5,2,0,6,1],[3,5,4,0,2,1,6],[4,3,6,1,0,5,2],[4,6,3,0,1,2,5],[5,1,3,2,6,0,4],[5,3,1,6,2,4,0],[6,2,4,1,5,0,3],[6,4,2,5,1,3,0]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 666115) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[0,5,2,3,6,1,4],[0,5,3,2,6,1,4]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 477984) = true := by decide
private def ptags_0 : List Nat := [0x100001031c0000031800000314000003, 0x140002030c0002031c00010318000103, 0x1400040318000303100003031c000203, 0x23063000130630000b06300007063, 0x19063000450630001506300043063, 0x61063000510630004906300029063, 0x418100003d610000314100002d4100, 0x5962080041c100003da1000039a100, 0x4583080049a2080059820800498208, 0x4564080049c3080045c3080045a308, 0x45c4080045a4080059840800458408, 0x49a508005985080049850800596508, 0x456608005a45080045e5080049c508, 0x4606080045e6080045c60800458608, 0x45a708004587080059670800456708, 0x4568080049c7080045c7080049a708, 0x45c8080059a8080049a80800458808, 0x45890800456908004608080045e808, 0x49e9080045e9080049c9080049a908, 0x458710005967100045671000460908, 0x45a710005987100055871000498710, 0x45e7100049c7100045c7100049a710, 0x4a0710004607100059e7100049e710, 0x5aa710005e4710005a4710005a0710, 0x498810004588100059681000456810, 0x59a8100049a8100045a81000598810, 0x45e8100059c8100049c8100045c810, 0x4a0810004608100059e8100049e810, 0x456910005aa810005e4810005a4810, 0x458910005d69100059691000556910, 0x49a9100045a9100059891000498910, 0x45e9100049c9100045c9100059a910, 0x4a0910004609100059e9100049e910, 0x5aa910005e4910005a4910005a0910, 0x59eb100055eb10005a4a1000598a10, 0x5aac10005a0c10004a0c1000460c10, 0x49ed100059cd100049cd100045cd10, 0x4a0e1000460e10005a4d100059ed10, 0x5e4f10005a4f10005a4e10005a0e10, 0x314618005e931000569310005a5010, 0x456618005946180049461800454618, 0x598618004986180045861800596618, 0x45e6180045c6180059a6180045a618, 0x4a0618004606180059e6180049e618, 0x49481800454818005a4618005a0618, 0x498818004588180059681800456818, 0x59a8180049a8180045a81800598818, 0x45e8180059c8180049c8180045c818, 0x49491800454918005aa81800460818, 0x458918005969180045691800594918, 0x59a9180045a9180059891800498918, 0x4609180045e9180049c9180045c918, 0x460c180045eb18005a4a18005aa918, 0x59cd180049cd180045cd18004a0c18, 0x460e18005a4d180049ed180045ed18, 0x569318005a4f18005a4e18004a0e18, 0x4565200059452000494520005e9318, 0x598520004985200045852000596520, 0x59a5200049a5200045a520005d8520, 0x45e5200059c5200049c5200045c520, 0x5aa520005a4520004605200059e520, 0x456720005947200049472000454720, 0x45e7200045c7200045a72000458720, 0x49492000454920005e472000460720, 0x458920004569200059492000554920, 0x4609200045e9200045c9200045a920, 0x458a2000596a2000456a20005aa920, 0x45eb20005a4a2000598a2000498a20, 0x49ed200045ed200045cd2000460c20, 0x456628005946280049462800460e20, 0x598628004986280045862800596628, 0x59a6280049a6280045a628003da628, 0x59e6280049e6280045e6280045c628, 0x5a0628004a062800460628005de628, 0x55482800494828005aa628005a4628, 0x458828005968280045682800594828, 0x49a8280045a8280059882800498828, 0x59c8280049c8280045c8280059a828, 0x4608280059e8280049e8280045e828, 0x5aa828005e4828005a0828004a0828, 0x45eb28005a4a2800598a2800596a28, 0x4a0c2800460c28005deb280059eb28, 0x49cd280045cd28005e0c28005a0c28, 0x59ed280049ed280045ed280059cd28, 0x5a4e28004a0e2800460e28005a4d28, 0x569328005a5028005a4f28005e4e28, 0x4567300059473000494730005e9328, 0x59a7300049a7300045a73000458730, 0x5e4730004607300045e7300045c730, 0x458a3000596a3000456a30005aa730, 0x5e4a30005a4a3000598a3000498a30, 0x45ed300045cd3000460c300045eb30, 0x569330005aaf3000460e300059ed30, 0x458a3800596a3800456a38005e9330, 0x5e4a3800598a3800558a3800498a38, 0x49cd380045cd3800460c380045eb38, 0x460e38005e4d380049ed380045ed38, 0x456a40005e933800569338005e4e38, 0x498a4000458a40005d6a4000596a40, 0x460c400045eb40005d8a4000598a40, 0x460e400045ed400049cd400045cd40, 0x596a4800456a48005e934000569340, 0x598a4800498a4800458a48005d6a48, 0x49cd480045cd4800460c480045eb48, 0x56934800460e480049ed480045ed48, 0x5a4c50005aab50005a4b50005e9348, 0x566f5800526f5800569350005aac50, 0x5e4e68005a4e680056935800568f58, 0x5e5070005a5070005e9368005a4f68, 0x569370005690700056707000527070, 0xa90620108906201005e937800569378, 0xbc4a2010ac4a2010ac4620108946201, 0xb4e22010aca22010a4a220109ca2201, 0x9ca23010bda22010bd622010b522201, 0xb5223010b4e23010aca23010a4a2301, 0xac8c4010b20c4010920c4010bda2301, 0xaa4e5010924e5010bd904010ac90401, 0xa4a250109ca25010ac925010b24e501, 0xbda25010b5225010b4e25010aca2501, 0xac926010bd906010b25060109250601, 0xb4e26010aca26010a4a260109ca2601, 0xb250701092507010bda26010b522601, 0x9ca27010bd927010ac927010bd90701, 0xb5227010b4e27010aca27010a4a2701, 0x9ca28010bd928010ac928010bda2701, 0xb5228010b4e28010aca28010a4a2801, 0xaca29010a4a290109ca29010bda2801, 0x69062090bda29010b5229010b4e2901, 0x7146209061462090594620908106209, 0x6188209059882090814620907946209, 0x8188209079882090718820906988209, 0x728c20906a8c20908a8a20908288209, 0x8bd420907b9420908b5420908354209, 0x6b08309082c8309072c8309062c8309, 0x83c830907b883090834830907b08309, 0x79ca309071ca309061ca309059ca309, 0x82ca309072ca309062ca309081ca309, 0xb38a3090938a30907b8a3090730a309, 0x82ce309072ce3090b3ca309093ca309, 0x834e30907b0e3090730e30906b0e309, 0x83d430907b94309083ce30907b8e309, 0x7b98309083563090731630906b16309, 0x620c40905a0c4090b41e3090941e309, 0x820c40907a0c4090720c40906a0c409, 0x72cc40906acc409062cc4090b20c409, 0x730c40906b0c409092cc409082cc409, 0x7b8c4090b34c4090930c40907b0c409, 0x835040907310409082d0409083cc409, 0xb3d0409093d0409083d040907b90409, 0x7b94409083544090b41040909410409, 0x83564090731640906b16409083d4409, 0xb3d840907b984090b41640909416409, 0x624e50905a4e5090524e5090941e409, 0x824e50907a4e5090724e50906a4e509, 0x730e509082ce509072ce5090828e509, 0x62d25090729250906a9250907b8e509, 0x8354509083d250907b92509082d2509, 0x731650906b16509083d450907b94509, 0x7b98509094165090835650909316509, 0x5a506090941e5090b3dc509093dc509, 0x7a506090725060906a5060906250609, 0x82d0609072d0609062d060908250609, 0x83d060907b9060907b1060907310609, 0x6ad2609062d26090729260906a92609, 0x7b9260907312609082d2609072d2609, 0x83d460907b9460908354609083d2609, 0xb356609083566090731660906b16609, 0xb3dc609093dc6090b41a60907b98609, 0x625070905a507090b41e6090941e609, 0x825070907a507090725070906a50709, 0x82d070906ad0709062d070908290709, 0x83d070907b907090835070907b10709, 0xb410709094107090b3d0709093d0709, 0x72d270906ad2709062d270906a92709, 0x7b127090731270906b12709082d2709, 0x83d470907b947090835470908352709, 0x7b98709083567090731670906b16709, 0x9312809093dc7090b3d8709093d8709, 0x83568090731680906b16809083d4809, 0x6b1690907b949090835490907b98809, 0x6a8831107b989090835690907316909, 0x72c831106ac8311062c831107288311, 0x7b083110730831106b08311082c8311, 0x6a8a311083c831107b8831108348311, 0x62ca3110828a31107a8a3110728a311, 0x730a31106b0a311082ca31106aca311, 0x8b54311083ca31107b8a3110834a311, 0x728c41106a8c4110731631108bd4311, 0x6acc411062cc4110828c41107a8c411, 0x7b0c41106b0c411082cc411072cc411, 0x8b5451108354511083cc41107b8c411, 0x731651106b1651108bd451107b94511, 0x6b166110835461107b9851108356511, 0x83544190bb9861107b9861107316611, 0x731641906b16419083d441907b94419, 0xb396419093964190835641909316419, 0x93d841907b984190b35841909416419, 0x72ce51906ace519062ce5190b3d8419, 0x7b0e5190730e51906b0e519082ce519, 0x6b16519083ce51907b8e5190834e519, 0xb3dc51907b985190835651907316519, 0x6b16719083d471907b9471908354719, 0xb416719094167190835671907316719, 0xb3d8719093d871907b987190b358719, 0x829062107a9062106a906210b41e719, 0x82d0621072d062106ad0621062d0621, 0x7b106210731062106b10621092d0621, 0x7b9062109350621083506210b310621, 0x731662106b16621083d4621083d0621, 0x94166210b3966210939662108356621, 0x93d862107b986210b3586210b416621, 0x6b16821083d482107b948210b3d8621, 0x9416821093968210835682107316821, 0xb3d8821093d882107b988210b416821, 0xb41e8210941e821093dc8210b41a821, 0x62d2729082927290729272906a92729, 0x6b12729082d2729072d272906ad2729, 0x7b927290835272907b1272907312729, 0x6b1672907b9472908354729083d2729, 0xb3587290b3967290835672907316729, 0x7b9492908354929093d872907b98729, 0x93169290731692906b169290abd4929, 0x941e9290b41a92907b9892908356929, 0x82928310729283106a928310b41e929, 0x82d2831072d283106ad2831062d2831, 0x931283107b128310731283106b12831, 0x8354831083d283107b9283108352831, 0x731683106b16831083d483107b94831, 0xb39883107b988310b35683108356831, 0x83d493107b94931083549310b41a831, 0x8356931093169310731693106b16931, 0xb396931093969310b35693109356931, 0xb39893107b989310b35893109416931, 0x62d28390829283906a92839093dc931, 0x6b12839082d2839072d283906ad2839, 0x83528390b31283907b1283907312839, 0x7b9483908354839083d283907b92839, 0x83568390731683906b16839083d4839, 0x93d883907b988390b41683909416839, 0x941e8390b3dc8390b41a8390b3d8839, 0x6b16939083d4939083549390b41e839, 0xb396939093969390835693907316939, 0x7b989390b3589390b41693909416939, 0x941e9390b3d89390abd8939093d8939, 0x6b16941083d494107b9494108354941, 0x7b98941094169410835694107316941, 0x431820b41e9410941e9410b41a941, 0x432820006aa0200062a020006b182, 0x6db820005c382000543820004c382, 0x4210a0006990a0006190a0004190a, 0x4318a0005c10a0006a10a0006210a, 0x4c20a0006e18a0006b18a0006318a, 0x4c30a0006e20a0005c20a0005420a, 0x6e21200062a120005c30a0005430a, 0x6e39a0006539a00064b9a0005c292, 0x6e2a20005c2a2000542a20004c2a2, 0x4c3aa0005c32a0005432a0004c32a, 0x653aa00064baa0005c3aa000543aa, 0x240000000c000000040006e3aa, 0x13c000001240000011400000034, 0x1940000017c000001640000014c, 0x1f4000001dc000001c4000001ac, 0x564000005540000033400000204, 0x5bc000005a40000059400000574, 0x604000005fc000005ec000005d4, 0x7740000062c0000061c0000060c, 0xff400000dd400000bb400000994, 0x10440000102c0000101400000ffc, 0x1084000010740000105c00001054, 0x10d4000010bc000010ac00001094, 0x112c0000111400001104000010e4, 0x11840000116c000011540000113c, 0x1654000015440000132400001194, 0x16ac0000168c0000167400001664, 0x16ec000016e4000016d4000016bc, 0x188400001764000017140000170c, 0x1984000018bc000018ac00001894, 0x1ba400001a940000199c00001994, 0x1bf400001bdc00001bc400001bb4, 0x1edc00001ed400001c1c00001c0c, 0x1f1c00001f1400001f0400001efc, 0x200c00001ffc00001fec00001fe4, 0x202c0000202400002014]
private def c_0_0 : List Nat := [0x11a25d8301300003e153405f21a40900001f16008c5e8ba0440045902204c0b45a8b916c0880089e03c078008a003c0901402f14629c5201e0021644201a034001dc3b6768ac959000764eb9d82b0560003e17c4f8cd51aa, 0x328d580b800857068419085f40580000f01b06e0d0f08544e6141220230ae07106026454678142e45b9c53a30d21e1830130010a9a0afa0de0500000f85506809915682be83781300003407c28835038b90af2dc0488aadf, 0x1e034d199e7467600001668275c0000d8570aa0d108222e2c0b81600003615c2a853068c80172083e5d701400003c06c1b8343c21513985048808c2b81c04c090ab2e40580a11102ee2c67b1314c2dd9e01300003407990, 0x3b600007c2a836ec5b41363b400007c2b85306e0d1061da3edb41d900003c068118570aa14c28837068911391e004c400583ae4187d915762651a09722c65b9d91d80260000780d8570a6140143ae5c8b196e764760eb800, 0x835038669060fcb784000002676408c2a851038560c03ae1600000f01a04c08c2b8550a61440e0d82002c1d902875c561db19a68dd917e308cb8640b775c0500000f01a04c08c2b85306e071da308ec86819e63e548a3b7a, 0x5be2bc4000001a03c0a0130230ae14c1b835038ec85810075db41523b85f82dbcc5d6320820dc626160000130230ae0731f6d2340ee00001e0340a0130230a60dc1a81c6102b2de1b8c7ca90f228eb7d8108d3ae00007c2b, 0x1b0ae154280de2344b8837165c8b73063b20000780d02804c08c2883706a0708011a25cec8ed5d4c085591a60c2000000f8510396f2f91567640000d01e0500981183706a070802223c88aaeb1a8371898800010a2072fa, 0x10a214c0e856048678802c40500981163ebac2d81600003c0a0118570aa14c288350382c1621003000b172024764830697140480000f01a76615c28834048831155f45b9d1b060f07640000f3b30697d11502c0580000f, 0x308cb80b00001e034a91476460500000f01a04c08c2b8530a20dc1a81c050090cf1005880b0d41b8160769d7626cb87c81200003e14aea63c1582c00001a03e0742b02433c0a01302306e0d0162a43c8a3adf11a25d81016, 0x230aa0dc0e0b06102b1dc278548a38145d43203637a76468c2c00001e0340b41a85604883c291f804c08c2a8370398f1523b85f82db2e5d63205b86c75c1600000d01f06a1581220f0a47e01302306e070d41b8050ee17e, 0xb000007c1a85604883c291f804c08c2a8370380b05819a1a5b41da2a41b0ee2eb0b60580000f01b0ae0705819b068091078523f00981185506cc20563b84f0a91473b6de8360786041a40000d01f06a1581220f0a47e013, 0x2c3020d42b02441c7e0138364f0a914776468ccf37a0d200007c2a81c0586041a85604883c291f804c08c1b3b468c2c3697644f02c00001a03c08c2b0270aa07016181068091078523f0ed1a38502b0bf163716640ca3bb, 0x251500a8ea23c4cd9d06c000034730690000348d05800003498016000034a381300003407c2b8550a61441b835038088130243f0838161583002c1613081a5b49a333c761c511a26cde80900001e036148110b06121540e, 0x2605785494763a5f80000d2fc51c000128a805614c2870aeb0af13000004a2a0188570386808302b0aa0d9331741997491a00004a2a0188570688440e1a020c0a87b1964156e8e6000034cf08000106e150168501620d069, 0x3ae3e18bb6e16a51ddb1d700004a2a01585706882c0e1961ee0dc2a02c1a4083500c22d56b9d700106e150168501620d0690251500811825c3919a99e0001b20d8128a806009c2a02d0a02c0158570a6070d01003988d385, 0x602234eb80001a234468000251500ac2a33d06c0c0130d8de4eb9918561ec0b010852d8ca39840b6edd808613ae00007984308000079913220000945402b0ae0d10581c32c3619e83606009c2a02d0a02c0690210a59d15e, 0x20667a0d8180270a02c069852140a3af35ac5706a31933c000068d41a8000068500a00000945402103a158c60e9068818150f632c82ad73b20003619e83604a2a0180270a02c41a0d20540842b852de43d9d72b81387c2f3, 0x261b0bf1d72061d0631d933c769b39842c63f42daf65b25706a0dc6521b00000f1b8370000128a80420742b2fc75c6307483440e0dc2a02d0a02c06902b0a47d0542bcb5d9d0ba3b40000945402103a1597e3ae3183a41a, 0x1e2f45e80001e2ac5580085404a2a0100c30a42742b0e9038640b77505f80000d16e2dc0000d190320000128a80621485b8343f61416328e1b00841b81cbd8521182b8c596c8d40b60000945403004215c2985106e0d40e, 0x2fc000094540310a60d0fd85058cc21470210aa0705b09c184bf1d7148ce0c819476e16c0000f3286500000d3206400042a0251500806185213a15874030610a386c85106e07316652460558bd33ce0ceb80001e334cf000, 0x8a80600a8108570a61441b835038a39842c616c720f8206db5b017e190410400783aede43d9d700004a2a0158570683d9055b41ec000128a80540842b85106e070cb152de5ce1183ae000068780f0000069042080000794b, 0x2a45480040e85404a2a0151750a0548d685632c084298370696b30c09c184ed8ed1f6d89c11183b8000078fb1f6000078ed1da000079063b6000078d61ac000eb86c0251500c01085706e0d0e4206d81b18803b400036012, 0xf6ba8973a90a8150000128a80560dc1a5ceb68752ea00004a2a01585506c998665ceba4000128a80540842b8550a2070cb1522e8ee0b5148e08ee00081c04a2a0151ad0ac6581802106e0d1dc1c8c84a917e6f27700000f, 0x34b716e00003cb917200003c4b89700075c360128a80600a8108570aa14c1b0a8d80973a8320ead750e6234f15d4aeb2340000797f5d6000079a35d4000eb86c0251500c0150210ae15429837068820800f0d8cee2e9, 0x3b41b00945403004215c2a85106e0d40e2341d0633162304b837897222b598611517ad448d00001a18c8a80001e4548880001a4444b8000251500c42881c1bd6caf615e1bc000128a8062154280de2344bb382e45b98286f, 0x81c468640b720cd81d412e20c0020742a2342dc09454030352158c8850298eb8150210a60d8c620c7658c9302304b8c8b9075a5848300001e584b080001f0ac3f41a20d038668128a80408187418cb608300001a29853000, 0x2bcbe4000128a80421441b6ece708c2f900004a2a0108530687c04e0d806215c0e190410400783b8b597487b234768000128a8042074281490a85a81802b0a60db827ac5788f13c6cec68a391a0001b0094540210ae1541b, 0x734c143f07e00003c3f07e0001b0094540310ae15428835039c096e14c18dea994708ce0840cd000034078128a805615c2a85306e070cd0fc67d7c94b266ba18d8632feeb03180001e04a2a01585667c0c1a38530a17cb64, 0x23c4cdc294b00004a2a0108550a20db792304b9c094b00004a2a01081d0a85ac1b25c1b05b9155c8334001da025150084298343e21415c0310ae150cd3204543f3846704203f0003b404a2a01085213a1415c0310acb916e, 0x8a804214c1a20c3e0274282b81b00c42a837038ed07e25c334a596e14c18dbb8ed2424d97abad0ac1580000f0ac1580000f26c4d80006c85106ca5b9a6ee484a580001e4849080001e04a2a01802b0ae1542883668ccf94b, 0x11abfc31800025150084298344187c0560c703a158c609c1b00c0158550a20dae411ab98608af1b81f990b202fc18c000128a805615c2a851038658a9174e243f0000251500840e8563183a01883420c681085b218c00012, 0x20c570270f80ac3183186f12e444332d60fc4545eb510ac000094540210ae0d40e2063198607e0010aa1440e14c2dd9a866000158ec8128a80420742b18d0a48304e0d80600ac2a85106c970cd0c6298640d4260b9899866, 0x66a40dc08540fc0002b04e852140eb86c0251500c0108570aa1441b81c2908c3195c8304680747561bc004290a10a031c1a0cc04a2a0102b81387c2f309c000068f90cc0000695d0c60000945403004215c2a8530a20d40e, 0x83640c63335632460378008521582841a0cc04a2a0108570382a1030e83196b05400004a2a0188541bc3f1900ac13a14c280c675c0ac2b0a8ead750e6734e644185400003cb78830001582742985018e0d0660251500842b, 0x251500c0108550a60dc0e3ae1582804e0a8184970b5632b906a04e0001582742985018ceb8128a80600842b85506e070541903505b86f7022908c3190a80020742a0a82dc094540303502b04e8530a031c1a0cc75c0842b, 0xd90a5723160a0244000128a80421541b25c18427054030548360155fec003787e00003c4886f00004a2a01081d0a85ac1b25c060271520d83506e3210ac0000945403106e0d0f285049a1513c02a3a88f13367c1500006c, 0x2780421495c1f0ce0308000251500c41b834138790108550a60706116a1583f08d122b647c05600103a15891190158094540210a85ac1b25c1840c41a09c3c8364290a0235b02d9206244000128a80420742a16b06c97061, 0x4a2a01085106c0c42a09c4f20d0f224c1599c1180a8548360150a0bfd8006f0a0000094540210a20d8188541389e41a1e44982b338231038520610d90a42808d62cb646a0500001580945403106e0d04e1e50a09342a, 0x20616c641041001e0ee3205d21ec8d01200004a2a0108350ac2810383639027054030548360156ecddc2b05b00003ccf8560001842b0128a80620dc1a09c3ca141262a50a89e06c0210ac2db382301403a3ab5d4201bb850, 0xc20020340480a6e43600009c1400905b137150d545f114560a19565fc18400407811024dd05b0001382808a0a8000091c238270c4f0500000482704e00071ce21c513e1380040e83506e158128a80400c06c09c150280e4, 0x88b1183f44811a0000680f88e1f8003fc7f4fecd907b0000461d00e0301d00043a8770f0d50180df0f83a4408821e23381800117cd30780000361f87400117e3306f0000361e81800116008818022000ac8610c20003086c, 0x20c000088e63083e40005009c3982f0f91cc000f61ed3dc6187c8003de7c0f89871cc0022189f19a000d545f2b0564a18540c21d03d88d12312a2589e2a227c4f800024bf04f80009c1404b09e00003407c491220003a443, 0x9c5744316f2ba000fe9fe3fe694b78003f8574ae8003f47ecd215d000038a5956000398be94b0000380c130000454730f80300021d01001c038000118740400c010000454730fb2340000911522a002051bb22a000732eb, 0x88a1ecd54468be2286907e8902462544b1b62597607e0005d0ba8b22fe000f29e43cc5d4ba8003c4784f19742e80002804e024384704540b61b0d509b8be228690df5da5bc001cb398734708e1000728e41c91c038000050, 0x1cc4540918637a5bc7e1071e061c3a07e226440700e12fe654c79936a4658000e6022e2dd916332a0007301122a3f47936930e0002804e30c1c4c39860007d0fa9f632a61c001f73f07e4cb186000140270122de38470443, 0x2783c99f1a50005748a8e6022618401040261600b1a36783f0838f06d2610b1bbb716650d200030c63cc9bb63460000915d22a39808986100410b78740fc6f47e1071e0440899963206509e369308eecc79936a067c0015d, 0x1cc454ca19033e410b78740fc3807097f37a5f4c09a43464b80bbb71f66980015d22a398c3011208200d236c2fc3a88f13329cdb4b08fb308695b199d6d23f1a596e34c6400b9a3348000c338b77063cd300030c0448a926, 0x32663cce9a17ac6e40015d0226187311533e410b78740fc640ca1a636463cc99b976e3e1a8b502246980000f224448001861cc454b787431e1f87daeb6a268c7c1b9000618088e622a650c80177763ecd9000024574c3011, 0x37af59c49032bccdcae118348704001861cc454b78740fc64cc7bb71f0d45a81123760000918622a57473011100698dc96f0e81f8c99bd27267c820e01c25fdb8b68026160ed8566d2d2cb18837126e8001862ba5bc3a07e, 0x3740000901130c5748a8e637a200b793934c6e4c38740fc64cc79041c0384bf9ba1da5489b17e242da4dd96302c70482b5267c708af1ba0003988a8e41f0db0e1000024044c31152ba398b78740fc64cc79a61003807097f, 0x678de47d8ed02c539b89c2000044b71726967040001122a398b78740fc3807097f682e247e95e7606ec000122ba618088e622a698cf8802085bc3a07e1c0384bf9bd27263cc99b930e6e8b08fb308bada5bb82dc5707c338, 0x374000ae8121cc454c30112de1d03f1bd3844ccc88e01c25fc401a6374654d099d33e3ec888ed776d040b1266e2de4a21c3000048ae8111cc454c316f0e81f8700e12fe200d31ba32a684ce99f2086f5eb12e3765b8931c1, 0x2e4705d5bb83b6674c899371467c000111cc454ae9862de1d03f3387083f4cebb871664ce1000024574c30e6022454d319f100410b78740fc3807097f37a6e8ca99d342708c8933386705ab340682058b09211e4dc5bc944, 0xac415b285802cce8d30000245747311530c658cf96f0e81f8700e12fe6f4ed8fb2243b5b28690b00599e193372ce9d1883348000090e6022454ae9862de1d03f0e01c25fcde90410067cd31ba2fa604d20e425c460e1163, 0x1c0384bf9c134cd2c2c3662fa604e1056712d908f1a6000048c30111cc5748a96f0e81f8c998f7706107e9bd6ca6e8bf1036c8d48829c200039808947308f14dd000024398ae91530c5bc3a07e1c0384bf9bd2c248441b89, 0x386000ae8112de1d03f0e01c25fc2b1a17165b8b93a33720000918622a3980895d33e5bc3a07e1c0384bf9bd27263cc99b934c1a5b317d302ee0e11630ace25b211e34c000091861cc574dc96f0e81f8c99bd272690cb19f, 0x30c0448a95d33e5bc3a07e1c0384bf9bd32c690d31b938664499b402e420da0b8b1e4675ce37923069000012022454731862ba698d21962de1d03f0e01c25fcde9bb2c65c8931c1760d0034aeb3024d9b8995288538ceb79, 0x38a000090112ba454730e01c25fcb79bd716d05750801f83c0e23a30c6161b31c5000048730e01c25fcde961242da0e20000225747319f2de1d03f0e01c25fcb7172746675cd15c34cf15759c3000574ce9a178869800012, 0x31e64ce39036a4ce07d15c3467080b1a4000048731862de1d0700e12fe6f4e395c390ea00b1c70000487316f0e83807097f37a5708c3603900008a8e62de1d03f0e01c25fd9c3911f0578dd3b838e0008a95d2ded04e2907, 0xe81f8cf9a4320650e105633a3807097f37ae1dd7058302d91d6133386000ae91530c398b787433a40c3f0e01c25fdd6bd82c23ed7598f346cdcae1c20000480895d22a398c319f2de1d03f0e01c25fcde9a45d4420e19c5, 0x20e5847db4038e000c315d2de1d03f18f326f51ea8563860000895d30c454731a4328640cf96f0e81f8700e12fe40ce105638663cc99c77585707d15e66c708001861cc5bc3a07e31e68ddbaeb38e000090112ba398c316f, 0x1cc454ae81130c3807097f33e18ca38662de6f59e0fc20e3c1c388032cda49e1a4000044c30e62ba5bc3a07e33e690c819438470ce397d302699e23d80ac67c001860225747311533e690c819438470c700e12fe5bdd73bb, 0x390724e79de204329ba39722c74c2895a7d0c94d78b07eedf0d89ca000140270960e2194f38517d06bdf48b60c4b5ce48000a01384b0e11c0218649de7d0194d7be916c1896b9c800004a07c1038e000378788ce70800012, 0x35e734004343986a8378788ce7300043a88510e27c548b10b619c2e8650be181cc00117e349a83960000904e2ba618088e622a140708e01645bc3a07e2fe67c33190100658e09128be348450965a8708de8ed3b6498b9147, 0x16c1e6309cd392000c30111cc5748a84e0a117e301c22de1d08187e1c0384bf99f0cc64040196382448591ca61675cef0653922d83cc6139a7280004e8bf180e106f0f431e34461396734eb800398fa1f4c6339a73400464, 0x394720e49d90c8fa04b0000a0138388e11c06bc5f31814a75df49e80a6764001dd39d064711006e8724000e6024618ae9153845bc3a10337a4b8330e11c072585b183907745c0be7d07200004e0a117e301c23ae778329c9, 0x8c1185f29c83900022fc62350720001861cc0440915d22a1382845f1c2380691c21145bc3a17f37a4984019f28e6403f1917704b9b19030cc658e09120c6db88f34329c3b47d9db38f046094138290560b4178302597bad4, 0x2de1d0700e12fe6f4d2190100e2c9319f28eec8be87e3025c83319638276dc51917704b9b190322418db711e686ec07681612c721f29a8394bdd7c07d12afdc49b000c4779ed8a5162ca83e8000a01e4288643ce728001c2, 0x8be5bc3a0e01c25fcde9a4320201c592633e51dd917d0fc604b906632c704edb8a322ee09736320644831b6e23cd0dd80ed1f61f4660db390f94d41ca5eebe04abf71b0c60528b63bc1f4000e630c0440915d22a138e145f, 0x38276dc51917704b9b190322418db711e686058e43e57d87297c09614a59d8cb97162354cc2e40c4231ed896000048c304e2de1d0de92e1c238049b191aab90310763bc258000b618e778498001cc618088122ba454271c2, 0x2ba6180884e0a070a2f88a320200cb0e01c25fccf8630cc6f4e3c1182504e0a41582d05e0c2f85e2728e4be817c354000e630c0440915d22a138e145f2de1d0700e12fe6f4d2190100e2c9319f28eec8be87e3025c833196, 0x6c640c3307e320658e09120c6d0c768fb3b65c98c319162fb4b3b971aa361f41ca336bddd2894162000091151cc618ae84e0a117c708e01a4228bf9bd38f046094138290560b41783035c5f1dd3921f16a0d80000488a8e6, 0x28e640403b00f8774cb1bd02c5fc3186638f046094138290560b417830be17409416cd30bdc197664ac5b0001aaf98638b63d02d8000ca1727a06a80030c398088122ba454280e11c02c8e145f2de1d0bf9bd24c200cf947, 0x22418db711e686539d80ed3b62c8588a58d0f98e5be81b02d97b9d70ca14cf40a5000574c30111cc1402719f28e640403b01c21f0ee87116c75c299e816c0008a8122ba618088e609c1422f8e11c0348451c27d02497099f, 0x3a2405f217c3d6665f7bf33601cc0004e024384398c237c1cc001f23ac5005c800172328ef0b6000138eb8653bc2c4001861cc0440915d22a138e106f2de1d0700e12fe6f49308033e51cc807e322ee097363206198cb1c1, 0x38276dc51aa0fa25852c5f1a47084506f37a498c8bb825cdb8a711e6c6ec0769122223ec0b0631271a1f33ed396fa058af75f01f04909416cba06c0d71bc2f8f3bda0bc3744eb6f64ac21718e32865687b1cf72e6705c873, 0x82504e0a41582d05e0c07117efdcc4bd3766d3ccc1c921e3dcea8b01c6d6c6f89b5c42c4001c28be384701a816cfa1858d70f8000091151cc574c301109c140d2190100e2cb787433e51dd917d0fc604700e12fe5c833196, 0x160f6a1c8595f0729f44358710da1b8b00010c6194331b000007c301aa00007c2f18400006c2e17e00006c2d1720008a95d30c044730120a013a2f8e11c0348451bd2de1d03f3b23025fc9317d322ee09736e29cd8ce3c11, 0x244547315d30c044270503486404038b2de1d0cf9477645f43f1811c0384bf9720cc658e09db7146a83e89614a444de8ed1f6645dc12e0e6c6093319224d8c8187c7ccdb88f0636942c4ef0863842e45f8c21aa360ee9e7, 0x454ae986022398090e01c25fcb78740fc6f4d219033e51c403b2302e2c9317d2e4198cb1c13b6e28c8bb825cdb88f3632063b4891111f618cd545f3841f44b0a50e6c618c87c7ccd28589de330f4c580be318fa039800, 0x320200cb0e01c25fcde9c537644479191266d01bc883230e703e0000240447318622a574d2190100658700e12fe67c319470cc5bc3a07e37ae2dd917224c704be9813b6449c51917704b9b1b6e206479a187332e599cb873, 0x348640700e12fe67c319470cc5bc3a07e37a200cb07333a6843e17224c704ed9112241f5b1b792b83e08f3430e60000911530c5bc3a07e1c0384bf9bd1c84b88c3527066443e8000245740891530c5bc3a07e0e6684ce9a4, 0x738dd88c073000398c3012022574399bd348058c80e01c25fccf8632de1d03f1720f8e8cd099d7342588c0a5000048b78740fc6f5bb97e6ec258000e622a044ae99f0cc3807097f3b6ba8e09960f8000091862ba04473115, 0x206294ce9bd2723807097f0c651c7d11220a44ddc3b06965f5751c41600000898622a640ca3506a244852800024398089152ba618700e12fe67c318662de1d03f1bd3486400b07314a7148411132c6e5c5b4b37667441933, 0x22a398b78740fc1ccc998f33e51c700e12feeaddc1081f45799f0b1000048c30112ba4547316f0e81f83999331e6f49c99f28e1988199d14a2c1a910830e5f4c0bb81600000918622a3980895d2de1d03f19f0cc1ccc7993, 0x33e51cb78741c0384bf9bd162640ca13c3862005f15c230d8c588001cc618089943205bc3a07e0e664cc78e01c25fccf863720e3c418be000618730112ba454b78740e663c700e12fe2c4ae0f8708ce0840b10006180895d, 0xcc1f0ae0f8688d488887c0000480895d22a398c30b01621f0700e12fe5c8b78740fc1ccc998f33e51cdebab7704217587d754d889b07c0003988a8b016267c3316f0e81f8700e12fe448899c11ba0000918602257473073, 0xe83807097f0e65b4b107e2e040cceb430cc411d707c000048c30e6022574b78741c0384bf9bd33e51c398b01624986e87c3206505f1c32b8460403630e6000c30e6022454700e12fe2c0589722de1d03f07332663ccf863, 0x1c25fcb78732441d0b69620fc5c08418733a685ce0b0000048089861cc454ae9bd278650c816f0e83807097f0e65b43f1702c65b8b939031e4b83e07d1f0d0c8239a7321583e000022575b1aea100e683e8001cc5748a96f, 0x2de1d0700e12fe1ccb69620fc5c0de87c160d14721031f04404b0563422c4c7bd87624107db560f8000733aa70658458800024044ae96f0e83807097f0e65b43f17037ae71750807322582c0960003980901122a574de8e0, 0x66c4486eb441be0000898622a574b78741c0384bf8732da1f8b81903281f089105226375ab18f326d45c11030f8000090e622a574de96f0e81f8750660d22f86e8001cc4547d10420ad905f000024044c315d1cc454ca190, 0x22a574730110f85bc3a0e01c25fc3996d2063e058aea756e10b18e30000480895d1cc4543e16f0e83807097f0e65b43f17037ae44b196e2e44986f8e42063e03e8df0000448a8e01c25fc3e16f0e81ccb687e2e0e44b916e, 0x2425c858345224414898dd12cd58ce816762dc57514776438c001860221f0b78741c0384bf8732da1f86f9911c63dcb90b067037c001861cc454ae96f0e81f86f9911c664c700e12fe1ccb696266e76c7db837626747b800, 0x7a6620d51c28be229cb3b2308dc4a90ea3bc2d8431d32b4d202e3010ecf98503e9140000270501cc4546f09a35e720d50f55aabc0500a00000488a9862ba3980896f0e86f46f92e31e1f0700e12fe1cc9116d2c41f8b8161, 0xce63095b1a7d0280b51172b6dc0ea9af7d231c3b2e51400000881222a398c315d0a0138700e12fe6f4e3c1182504e0a41582d05e0c4192de1d06f87c25c1f83996d2e02c1a290512c6740b1622444486eb440c6d984018f, 0xa0138708e016445cad9dd3aa2187a8001cc0448a8122ba6182804e2de1d06f87c37a4b83f0e01c25fc3996d2e02c1a290512c6740b1622444486eb440c6d984018f7a6620d51c28be3a9d91846e2549b9b967123e8388bb, 0x2ba6182804e2de1d06f87c37a4b83f0e01c25fc3996d2e02c1a290512c6740b1622444486eb440c6d984018f7a6620d545f8c0708378ea764611b89526e6e58500f51ee218ef18d3131a2309cd396280001dd3ce5687b800, 0x13a2b8000e60224540915d30c1402716f0e837c3e1bd25c1f8700e12fe1ccb6970160d148289633a058b1122224375a20636cc200c7bd33106a8e145f72c3a87d36c140721f29892ee5a4c61e83ba218500001cc0448a812, 0x6f613c2eaf60ba0007301122a048ae98609c140b78741be1f0de92e0fc3807097f0e65b4b80b068a4144b19d02c588910636cc200c7bd33106a8e145f72c3a87d36c390f95f61892d2630ee886192778f431c09e2b97b3db, 0xa0454ae8e6022048c304e2de1d06f98835470837c5f37a3807097f0e6588910630f863c9707e2da5c05834520a258ceb66100ec8c23712a43a87d36c38f046094138290560b41783072cb48c98d07398d18983236cf4143, 0xe837cc41aa8be384700d23842283e18f37a4b83f17f0e65b4b80b068a4144b19d2c448831b66100ec8c211238f046094138290560b417830175f40ce0fec996a8db832738590ad3bcdc89685e3aa174001161c47386d800, 0x1a2758963e42d877cc518e7d4f9cd805d000138848d11106f06880009c140431f23a24247100031a626309cd15a000c305009c5bc3a0df3106aa2f8e11c0174ee9e7164178ef1d525a17400115024574088e630c1402716f, 0x192fa0648000246182716f0e86f46f92e1c2328688c70ecb94638008c27346880022a398ae81230c1402716f0e837cc41aa8bf180e11bd02c3807097f38f046094138290560b417830174431dd2d22c88b3e88322b4e78e2, 0x1c25fc3996202c4883a07e2da5c058345224375a20630f837cc792e20a258ceb66100ec8c23712a4e24750fa6d8f4dcb3733106aa2f9c28c02805705d0e22ec3398c256c68639de3d05a82f0d13a613c64af50ba0002807f, 0x12c38cc7912226375ab16233a1f00b12268818db3080764611d885d32e6aa2f8d28c0708453891d43e9b607117619d8d2e017031df41de3d02a02f0d12ee13dda2f52561fce98a00005748a8e6022048c305009c6f4b78e0, 0x3371a0ee9891647785700009c1422f8e11c034a301c211437df40ad3bc2c8ee9ce19c1fc802d515c0022fc603841bcce1988d0344e58a800004473115024618ae84e0a05bc3a1bd1be4b83f0e01c25fc3996d2e02c1a2905, 0xfc3807097f0e65b4b80b068a4144b19d2c4448898dd6ac058910e368818db3080764611d885d32e6a8500a815ced1a71c20de3a87d1cb3371a0ee9e716429c7b093634c71860da1aed68498003841be2f8df1c2380571cb, 0x3ce3dded3030b81fc001dd39c4006380009c5dc311e81700008a81230c5742816f0e86f46f92e0fc3807097f0e65b4b80b068a4144b19d22463c3e2f55ec1fc4c3da87229c00115024574c30111cc1f0b78741be63cde92e, 0x2e02c1a290512c38cc7912226375ab16233a1f00b12268818db3080764611d885d32e6aa2fc60384228750fa6d82e45f8c21aa360500a815cd39da0937d10d61b43787029c5c0d118e2c8ef0b60cac698e0da1aeb6c3f892, 0x6ccdb0403b2308ec42e99735517ce107f390f95f61983362283898c3d0ed0bb85d000140270b01be5bc3a0e01c25fc3996d3ba79c5905c3bcbd83108a00004473115024618ae84e0a05bc3a1bd1be4b83f0e01c25fc3996d, 0xfe198820696cc674d0b990ba0008a96f0e83807097f0e65b43f170686d108907f0000488a9861cc044ae85009c38cb787437a37c9718f0f83807097f0e6488b69620fc5c0583451f4448829131d43744b3566886740b063, 0x1142c04b05620a685d8b3e308bac99bb26dc200a90136ee1740001230c5748a8e60225bc3a0f82066f46f92e1c0384bf8732da58cb717224c1f445000024044731152ba6f4700e12fe5bc399220e85b4b107e2e038c2e96e, 0x67c448828dd12ce24ceaea100711bd3440b01740001230c5748a96f0e81f82e99137a37c9707c1c0384bf8732e040c450b012ccf88288a0000488a8e630c5740896f0e86f46f92e31e1f0700e12fe1ccb107e2e0174818f8, 0xe60002e9158161cc000120223988a95d37a3807096f2fe1d03f0732e0588b6922114174b71720fe198820696cc674d0b990ba0007301230c4540895d1145bc3a07e0ba644de9361be4b83e0e01c25fc399222da588b80b0, 0x6182e8b7160000070a715c000ae99d14e0002e8730222bc5000011424da2096000454089111260008a81112e228001152ba4103f8000221ccb707e0001cc3e0730010343e07c000564ac1742ea4a43e0000e61748ac0c, 0xe62ac710000221ccb90e1000398399611c00003996d1be000c318f1ba000398e62b8368001860ba2d46b80001c228648ca69e33800186310328001151923240000d218324000732e02d80005d0e62b0560002ba044ec0b2, 0x30c4b8b6000258500a7000616c30969400004548912d00000c0110c21e4ad4112c000174ae8cb2560002e87315243c001860ba2e88600022a3983310900000c010e31603d540901000174398a61ea000ae85d19038c0005d, 0x22a5740890832c0008a8e60223f4c70002ba4548398a00000c01001508a9cb11880001cc731622c40000f01d2ea5f56697f000618089942fa000c30113205d40000e1ae380713292125386696c242c60ba0000e648490800, 0x378000398e60c66ec0000e1c23746d0022025d00f17f310690dc80001c29cc50dd03c074018020023686fa636825b0c719619a665e319f20c605c4aaf34269000186322684000e6302604000731cc578cf8002ba684cc800, 0x174f11d619d320ee1d818f3b0d04b719d000454730fb2c2d2c533281b2359899c300057473115208321940d91acc4d948fb37c000d31be346e1cd180030c3980895d16e641940cb17435994961308761d81be000424ddb3c]
private def c_0_1 : List Nat := [0x1f841c881131ac68d860fb1f6000ae9156526786b3cc616410d180022a044731862ba68cb70a665032c5d0a91acf11d63292066407d99d61844c4bb3e33a000731150226f8b098438625cceb28654350ce80030c574088cb, 0x652424a730c19a674e1b18388000399183860008a8ed33a000070e11c037c6e8da0060080081d03c6214618a14e5d4bea63378abcb60cd20e604b68000e617483907000398b695c1483ec8380022a398ae99d208320df328, 0x19a5b090b182da0000710730271c0000e1c4384700d7004404ba3292fe425a0b0c1266e40000e1c037c6e8da1ae00c009b90385b4e20e31603d5c398a14e6f131bc52d871466ad23325b40015d022ba8e280001c368700e2, 0x3467580005d34668c001151cc3e8ea800258539858bd25a725a01d1000454899c90006182e8bd17a000070df1ba0080e81e2fe6214e9a40fc6e40000e1be3746d0d7004380708e22da06cc418a372071461752fa6f1dd9c7, 0x3c6468cea663c8000ae9153b678c000030042f4f0a833c40002e95d33c7840000300400535aa83b4770001860224f0ed000022398a39d90003d4dd9d762c760000730b075c0000e20200c009d12121fd60ab620c754c08a7, 0x174398a43c8000071012da37c6e8da1ae00c009b93ac334b61d84c629c591e43cac583f816726cf0be8fc32a6e40007332a654000e622a3f07e00000600800aa44c8058f280030c0580b000006004849d93b807cf130c, 0x2da37c6e8da1ae404dc81b310628539eb03a7b4e88cd2d8761a59e3234675b11b90000386d1090fe7b0f2b403cc2f4f680023478c8487f78a7b00000e2023686b9e253a6ecf316c3b07ac0000e19a1846d1e420eca4831e6, 0x2ba158f88002ba668f800001a668cd00022a5747f8ff000574cb9970000380101a2fe0780e819006005c73802c4714f72a75a229cf78002ba044401ee0000380f01d0341f8709eb53a37cf68000340643f0e15347ac0000e, 0x23747f9682cca68419ef508589538ff0000380d01933229dce28f3dc7bc0007310620c000732cc598000732d05a00000d2d05a00000e00406a2a0dd2fe32a2181d03200cf7b8e32e3fcf80df16ccd1689963e2e707f800, 0x760a50f88ff00003a2a1663ea7d40000e03c0740d019006008008da1bea8c53b9838a7b9699f5000618c99930005748a9033e80000700300400551a801b47c80001a0325d4beacb3de000074543db10c0f01d03406401802, 0x3c2c4cfb00003c074010011c03896230c3762c1451f6000038c534132c6385381e03a665ce19f106ec1459a13ea000ae85d19e33c0000e03c0740c80300510e2a1ed1fe7bcf91f414e65cc41933eace1c898e32c67c418b6, 0x3ae7e8d20002c44898e1fa0000780e8e02429b4fc8000e64889100001c29ccc8b67387e00001a032714f72d13ee000070193da0080d0dd2fe078c41a414e33cc50d703a00c00b4111424cfa8cd2d898c0c14b3eca69488f5, 0x328041db92e16ac647e9f961cc888197e6c4c60cf1fb0004547315d1f4578fb2eb196359948c814ce14fc80022a398330636747d80000e03c0740d019006008009ed1ba5fcc40cf14e690fb1623ee7e0669223f2a687a9bb, 0x1f4578fd95c1f0cd8970b53f85b85305868a3b4bf097644c306b0580003980891530c040ae0f868acd84b92e16ace853058616c846b0580000448a95d67425c8230e70a32cfe00030c044731152ba6407d15e3ecbac6093c, 0x618088e622a5bc30858278304c80ed3f6c38fe8fd23cc74768001da7f1858a63fa0000898622a1849e16f182650c8010224d44970ea6447ec000111cc5748a8970cc411870fa20aeb0768001cc618089151824f0c8010, 0x203e0658a91ac444890a6618198823ac152000ae8c814ce14530001cc574089151ac2a4658101f0570fb1fc7585b85310468ac30889110006188a8e6022574b78610b04f0608101da390818f862ec64bf184630d88cf0ed, 0x44c30e622a1849996f8170320691e1d4040c80583ec3b45a8a476ccd87c0ed0006188a95d1cc0443096f817032068ea266478c81f60b0304d28101da32c6b0a914c445949841da000c33b625c2d58c911000398ae915, 0x8170320695c222478751fb15e351a2b0b12e7ec0001122a618888612665be05c0c81a4787530e3fa25c5bb0b3f6000c315d22a044730ed0c25f89996f8170320691e1d4040630b5148e099b3910ac3907c1636c4ee175911, 0x3f6cd8ff0cb25c7fd4216e6867f0348b76427ec000112ba455a2b89210a10001152ba0443096f817032068d015ee24ff800022454c31110c24ccb7c0b8190348f0ea1b8359871fd12e2dd859fe000398089150203e03096f, 0x12e0008a986222184b7c0b8190348f1331d4694bf0103fc3f48c12e66c3f4000111cc4558c0dc1acc65870fd1fa0008a95d0c25bc721036c4c60cf1fe000398ae81122a618888ed0c25f89996f8170320691e1d4040ae0f8, 0x5d451db18fd000454730112ba3e0818611c85be05c0c81a58cb717224c2bd8cb63148ba84039a1da000731862ba0448a8612df02e0640d0203a88f13334a3b4889fb1fa61175bb825cc64680af1a87fdb1b3e19640c4bb0b, 0x28e15865bc56443206e329174000730112ba454c3097020184721031f0444b78d0210c899f0ba1740007315d22a3e882b612220008a9862ba39808aeb0203e0818611c825cb7c0b819034c81941824f02c0ba6442d5d53b7, 0x2df02e0640d2bcbac080ba16a2908c3913222e8001151cc6180895d1f040cb78b5222ea975118000454ae9860c25be05c0c81a3185a8a4708444001151cc574088612df02e0640d2bcbac080f82063904b9fe2a42e9b1b79, 0x1a8c39910f21740008ab0b6401a45a80022a574089861cc25c3096f817032068101c840c7c0ed174d842b0cb62e2d4520fd222651d53832c21580015d022340401ba63a54809b771fa000080ed1fa2e85d00022a398c3061, 0x7125d4bea892660005d3173aa4b80005d1742e80019f21ec5c8c00038a7b94991100038090a6a206000070ed1407ac7c0da6323f4000110e64987c0000221cc731631da000ae9150ac25c3096f1964145d0cb0000448a8b5, 0x2604c001150d21a40001a03200c009c53dc5794d1bb3ae990b0800006004701214cc578001751827699110c1521602c0000ba1cc2c058000174398a91520002e986022304608001fa0680c803004004819d82224609710c, 0x780e9c53dcb4cb78002ba174630c60000387f81d0340646b9a40c20542b0972d832c7e9331b4160b096f5343d4ebb2021843dc49610000680c8e2106484af3894f078c86069026c319116e2de0000885d1a85b800011, 0x28e198080ab1903505bb2a2b8cd4c7b872e0d0c891052263e9ab1910200007311514ce15858631f4eb07d00022a044731470cc0418591261837055b2a688570558002e44acc2194000d48453506162c0c200022a57482972, 0x61db4b381f0350001862722dc0033831c64dc899476067c5580001c0680c8da1be198669c32067614e87c000038c999471267c879070201980005d020040001158170300807c02000073063020040000111cc5748a986, 0xc2064b09f218c7d00e8da38632c998fa0000380c9613e4318fa00203a7bc0f01a006004f68a73105bc3e33831c228498ab19a2dc6a14b1f4a69438f517ac303e00001c064f90c63e8068010011c03896130c3762c1430fa, 0x56eb40cf87f504c2c861120005c8eabc61fe0007087e2ea5f5c98fa0000380d1010320080e8ff2c21f07d1ef3e40542b1eb6703184509320ac307107c0007bcf5b381262280d019534a1c7a8bd6184140000e1fe1f00a897, 0xc010011c0389612a621278d861130000386f8da1ba35c0d0191f444c6696c1fa3f40000e0061f8709111403b4898a77646059510c256ec0898000061f8709111403b4008ff2247c495ab86544188980020200c01001, 0x14ee2c7e80001c3686f913034064018012584e5c58a7332adc891d5224000071c51a0658f71f761c29ce49336824e4001752faf60998000ba574088d01a00000d10103200c010012ea5f489a8372678cf09bb618a903f913, 0x3200c008da1be3f4fa1033ee98cb60cd224424dd9bc2ea44da59e3234ae07e800006004700e11c4ae1c59e319ec4c89800582b0883112000454881030000386f8da1ba35c3e01a03200c008fd2264486696c20676131911, 0x64b041a99376cb8560cf7164e49c8001c4380018020025d4bebbb54c424f1b0c2b8000070d70f80680c801226a68dd91219a5b0ec1130001f00d101032004700e2584424ddb0c53278c4195e19a44c0000e1ba1f00d101, 0x24b0a008a0fe5855d1f13325c95db0e1f2341d9170000754cfb452c200080803004004ba97d548a0c3f9e33c2c30ae00001c3f48994b1ba35c3e01a2023889c8cd2d8578909e3642c30349390000688095c1c4380f5819, 0x4c629c591dc3b23e58b32902c2f5c99120000383e01a03200c008fd2267d00c2632d8334891bb532a68418fd0000387e9eb1ba35c3e01a2020640180122652c9ca9a376570f117019a5b0eba784c86743fb0c22600080803, 0x548ae8ba9992e4655870d031e0014da990fc4e40000e1ba35c80803004380708e22e8a6ca588319a5b090b210d275c0b30c50278cf729250a29cbebb1226000070fd03e3746b87c0344040c8030023686f9743ac334b61d8, 0x3b20680c803002a3cf72924d03e0d200001c00c009d84c629cc8b160d2d10f191a6522f5c53b12c46440000e006005318a7212765a226b3b878cce8133dc2c9bd122322000071010060080092c16c67ceb1d12962288487f, 0x1c3f40f8dd1ae1f00d10103200c009122264e4c78cd2d8644a59a43ca7b8d29da3f69a07c9120005d4bebbb3f600001802002aa1428ed34a00007003004004849d9376d10f191a33a69053bb16d05f4912a8164690001bb, 0x383e01a202064018011ba3f40f9123e806081a632d8334899d9376b0ccfa991be644d20fd00000c009d9376ae4f70b25a0664d2000006004708e23cc764de2b92ea659a099100000c00ac156c418c09ee3f669489800, 0x2240000701916a7c8631f403440401801212764ee01f3c4c30f191a33a9988900001c404f91f418c7106f8da004004961d6326b29559753aa6107e80001c1f00d1010060046b8fd8a81840a85612e5b0960cb16a994ea8b5, 0x2263349099163675c0b286226000710e12126ed862861265d59c191000038710e10327c8631f40344040108329c4e44501f6707bc8980001c0645a9f214e318fa07c034404010011b437ce20fd19a70cec0b2224aa98b016, 0x3ae52c8d19d6e27bc5b91200000c010010fc75d321ee50a5d4be9da7769a07c9ef000038f90a73e8008849bb688a18f199d2ea058d29ee164de8911dc00063cc99a4000b2966175322000070193e4318fa01a202008700e2, 0x3e4e4c899f3422bd32b375105c8498c161c1f00005d15e2bc001151cc04605c0c81a58c930af63a2bc0000e1b470c971a40000380c8b53e4318fa07c034008009122264140f939322690669dc3ca7b8d29752faa1955337, 0x1c598d51c20df17ce598c8d03dcc491910c7788900009c140430860000385f9c36c44140018626c2fc000733822e4000b501c2fc5a80001c2e45a80001c00c010010320683e0b53e47d0631128a81840a89725869089905, 0xe6576109ef0003988ac203b8000ae87383e7040001283c644000e622b074b18000250709b0002faf9489926000fa21a8ee2a64de1b35b86f0e61c113000038b31aa8bf180e11127d0f94568ee26e3dce70862d677889000, 0x7ee4a44d9de5f0218289e750a0002705013626c0019d2b04d8b1991382770f79fe2b2468f19ce3bb08c4326a0a27a17c2d60c4231d53f72709ac0004e1182300004e0c4188000500a21440004e0a0179350000a1088ff000, 0xc81900004e0a01c4388007b8fb2338780f00000716635517ca19bc1604245c9c20de1f87697d1b435c8926924c72cd418c8d06248ca6b39e49c79b5b50aa194380023478cef1cf10c3bde3bf70a226d7c2860003b8aa1ce, 0xe2778434275150942f07227e590e0000024700b20000a01c83900009c1402f1df3d25902f0000a10994500068228076b196782c0e106f8be674ac9583901e1f29272ae520d43164d61c4322f85ac231fbb5c1de9ac00050, 0x36e6e1ff1ab36d00dfb1ad35600200bf43566ac001df7fafc0d59ae36efd8db800804ff8db9b7000fc5fa9b836eff5f84037ec6b0ef8000a02504a0002b04d8b1991382770f79fe2b2fa21a8ee2a70da1bc38872d31ad929, 0x78c8d36278a6b0d6a8550c4a4e71dd846219351e8358001ad9ab1dc6b400064262bdd7c376128530d59ac0006adffbf235afc5fa9ae36aff5f81ac35600200bf43586b8001ab7e4ffcd69ae804ff9f83f436a6b4001df, 0x3511a0d70710c4b656b05111d08cf39ad39c21894ba47443bcd8b4d1de0002808e11c000500ed6323e03087e1c278dd198a234d88ac1362c6644e09dc3de7f8ac8b035849cab9486ec545ac8ef1e6fdce70645f0b58461ae, 0x1da598d50a73145f46f8dd1b435c01801184664d09c7302354849bc6543605c90f2344b482a662b056543a6b1de3bc001c20df17c500ed6323e03087e1c278dd198a234d89e295826c58cc89c13b87bcff159160d48e01cb, 0x1267b096b0e3a25b8db0002585f4d09a535c340cb17261c6d40000300400552a8233e6b80000e372070b68df1ba3686b87c0040040e81e516a5cc417d518b24d28ed140714cb1ee5603bc6696c1f0c647780001c2d45007e, 0x1746b0d60000386d0d70060046e8df2da6e40e0ef36e5b0ec1b834a77c5901b14e98c77800004695460d01da3e18c9df0005d4beb93370000070df1b4334da9b6714714f09a52eae4c7a9bb3cc6dc0000e25862853b40, 0x1df1503081512e5b0d2118196760860d6258074b69b9038445359752faa24778008a805465897230185c49ff1da3e18ca6b00000c011b950678ce29a52eacedc287f372000be8bf34a7b9c28b002cc84dc8001c04858c16d, 0x1c078c419914e0740100150e694bea8b2c47e1578ed20cf194780001c29ce29963dce683f1bb2c26994380001c078c419914e6280e8030045f545a8316c78ce2b9c50a1f83fb9950c0000898602ea140000e1ae00c010da, 0x2b058cff1913de704ee1360000385b19914ea1cfc0ed0fc3fd55ab60005748ab996864115580003c0754e9f50fcaa80000e50c074f101e31029c67a8f55452d47800004004d2ab038a7647ca9465caa8000e31eae694a000, 0x4d4214abaf65beb8c460d26607bc0004e10a2140044b8987bc0000e0fe424fa018788770000cd0c2418c0b2e3820003f08a1925a1848c3166dfd9a17d3220002e9861662cc0005d2ba30c61800006004f191a57658c00136, 0xe2778434275150942f07227e5902f0002b056430874626425e20da296cb87001868c4a437be83971a22f9a82861522708a2face06b8dd61ed048e92368ae70d5c4d1a07be2509111a685d638c318624ef1cf10c3b0f3b95, 0x8469aa1228a23ae7c431e87965409abf7758534bab776704bc2f0008be151f407e2d309da12f223a48dce1ab10847400050108210003e86264243087478852d970e01b4e683f01826c564ac3462d24a4f7b831bad0091b5a, 0x1d073ca680001c1846699914e381899093cc7043fb9a0bc178001c2626770849e62b01fc2f11d0bc001f411a1c039c8db4623a001f43132121843a3c4296cb8700da7341f98e0186c82289b1592b117c379cb3511a02f10d, 0x134c444d0002b2560aa45f2862682a0d21bcb844d0000a01384d09a0001402b857000560ac92956e000e71dd846219351e83fc000009310d4f956c2de1a213c1008c58c7bc0004e0400800004e09e13c000500d41a80011c, 0x3de000280981300000745f8c07086bb0c004004ddaad26c564ac14d3de7f95b91b13473cef34f2043780000e56e709f2be865c3e62fc601ae1846e9362b25606898939e7787988684ea2a12a6a0aeb616f08c7eef05981b3, 0x117c7b95b10c9bc001e83bc56cad8008be1502a00001c564ac45f28635d861bb65c3e40100155a334d087e0069bd3a8de0e24c8f78e7236738f780001c1c62fc6038435df28d115a189a7bb3718b616c8c72b426091bc0, 0x2ee3dc7389810cf95adbcb362268001691ce738738008463d86f0002b25622f94319a684018011bc2693109a0000382a45f1aec30ddb2e0fc564ac26f718470431e73ba15d5b91b5e073c4d10e134000f41de2ee471f491c, 0x5545885b2b61347e03f3995561fc96b44134000071013c43349b1592b03bc6b87c006008009c51a0658f7111522a0c3f1bb342585971634c8ab47cb0c3226aa2f9c20bc7bcaa1371344c9fbbe9312189a7bb3718b616c8de, 0x2d06a8e106f8be72cb4c683fc624b18003844d0c63e5238000070cd1ba3bc018020020740f18819e29ccc89a1c038471083738714f72a67325f47a9bb3eacb8b109a000038668dd03c620cc8a719e6280e8ef004a194781c, 0x4005582c91f2eec8e1637ca6c4569511d6d94ff26f3dec355ba6258273cef30a2047bc000b4144739608002b2560b41aa8be50cdd8f526c00c0094d3fc9bd5ba6239e778431023cec29350c565a7bc003e87ca530d8800, 0x1ce9bc7bbe586a4d4430eb86c73a1bab72b50e1cf3bc0c50e56c884236000e11580e24d1313e510c46dce91b00117c9b1583bc7a15ba6a2ef08ce41ce2689880000e2b2560b41aa8be50e301c21aec38dd8f519a6849b003, 0x25ad005b2962d06aa2f86f3847bcba9b23f63e56011b638b29378f726a219659cb3511a1e5977236000e13e51d653ce73bc2b4b2c00168354708ac071268989f28862d2e756500001c5a0d51c232c340dd9592b035c8e91b, 0x1c3344d0dd310664d71a13143bc6b8020fc6ec8d9f8516d00db01f23452cd29fb2360005a80e3763d43f0cd134374c419935c684538cf3144b0610d51b0564ac0ef1ae1f001802002714681963dca1d4196161c52c0fa65, 0x12652cfdb4136c0000709a19a3747798831429ccc9ae34246d4581f5562d8dc34034a78cf739a236001ccaab0fe4b5a22ab000038cc9ae34229c018023dea0c5b1e3732d103fa8b00000c0118a3326b8d0b4050678cf7800, 0x38a7c5a23b257a424fd9063a2000070a7332a40db00001c4b03f0f53766d8ae1d11141fcb0b28296eb8bab417167246830e2b8000dd87e2c42d94d81c03e788ae1702b8000071bb0fc00cc50a7332a40d70b6342d00db11a, 0x7ca3456a1985aa001d23a2538b50003e87ca6bd4e00001c5d8d51c20df17c6697226c564ff26f4c4add4699839e722340ec8d672e3529c0540a80000e2ec6aa2f9580e24d08e262390f48cc2cb000398bb17600000c009e3, 0x26ab5ce59a88d0624bbbd27966601500001c5649abb1234d103fb86160334b9133734228ac0d77d0f94568eb69ef48e72b75aa1949910e638b596b86225eb916b8007dad1cd9ad70001e07593429ed6d6b00009c19432800, 0x54000071b8164694ca81c2967589980001c35c038ef1ba3344d11b036570961590f800c010011585885b2990386d54d8ed1406d8e8bb1234419a22be5860404507f2ecc39c339a2666a8e497255d17c379c28c09956582a, 0x386e8071de35c6689a054380708e210646c7a9bb2e8538a588a3f6cb9a28ac392d041500001c46c0d98814e665ce3993dc46c0029b5320708d80001c01c4d0cd1ba3bc6b91b036570151b826629d4581f34a714f739a, 0x4da000e29ee734ba4001880364cd731b816469573000158588911b65c86957300038a340f72db63e7647cbcc5c8000f71c52a404dbd2db000044a9152000588ba1d91f27ecdb0002c42b0609223b4c7cba00003807d4d133, 0x22a3c0780002ea5f4fdb87762424719e3618bac000ac244c797500001cb9853ae94da6e0d281c03e4cd4e81b4da000072e614eba4b112236c6940e01f26606d369e36884243f9e54da00001802002e694187f17ed113691a, 0x75ce288d07f3c2c317c0001587e97900001c9b4700e11c4484b694b5d4bb0c52ed682bc445093038c3080aec000d04d29965e2000ba9fb378bb4000e01c4485750e15d6e2d761c503e5797600034a714cb3686823c176000, 0x1de35c6e82a2d8bb01500001cbb03f0f537675cec14b5f2bb0002f91c038890b1b5f2001792f9314be978b4103e228499e2618be40017d3f6d008d2fa000bc97c38b5f27b80e1e55f2001c5af13dc3c1b32f90005d4be9fb, 0x38bfc3f0f53aec319008a1d443da2aff000789a20ea174430879b95fe000349091d42f8750002ba2f85f00022a3a875000202795862fe0004243f9e53ca000018013c6468cea665f8000018012589945d1d55d800007007, 0x1bc3dc4a35b10c6cde430100003801001194bfd54b00000398bc2ff000034bc1780004bc7795e000464729cf1de000070d700e3bc154540c20544b96c196bb00eafc5fe388af16d5fc7142c01c34a0a8002ec03abf0f12fe, 0x8d4fb4d8b015de7f9b5a6956e53c939cf6b63cd348000a917c6699f3aa4d8ac1343fc9bd5ba8d39e778431023cebbc2aaef0001402a855000c00d51c20df1a0e5be88be722303403d82c00100115a19554b4f71ab696e17b, 0x5defb59609e18ab817780032c3409415710a73e1cadd1e619dadaef000140338670000383e1a538a7b8dd0cd0c23740100156006c0f2c320cf15801aa3841be341cb2b25622f943390754d71a1258bc4cb1360065449a46b, 0x6d6b9d6e067128c0de01274d2000e63e53ba738434231e69a82a9e85ee1946891928ad35818006006aa2f9c83841be341cb8c1184e68b00e219580ae77da279808001604c8a4aef7da14c4f2da604000270530a6000681e8, 0x2b25600c1f41ae1f001802002694e29963dcba4dd0df560bc5d181b03c33ccc92c35cb0cd09063aa67dc9b4078a2c0f615e6006aa2f86f3851802a1c82871a2309cb7d10d61b4378709a53727439a701813015de9a8bd853, 0x4bc72b585de0022fc603841be340d1396b9c002ff35517cce17b3d09d0002ff35517e301c20de4bc9f4688c2fb4e59cd538670bdbc839a000e13e57d866c93b9d4dc000399f63ec0005a80e0c2334610d51b040c6e936, 0x118da5f4ae027af822f9433386a5ba8520001d1d5bb21bab800004e1042080004e1102200001238c718000500be17c001ee0f2144473c90f2000280790f200079c233a49a87f1e91fc0009a0675c04fc001580e44fcb2072, 0x4e8b9c72aef67aadcff07227e19c9e8fe5b4b743cbe886b0da1bc38872c50690c4624f25351e83d217ce30880a478029000398f95f41af13c220ac92a3a838cf70612c42b03a0df376764849582e65c4923f90a4b7182082, 0x78aac08301b03cb0c3c80016a038308cd1843546c1031ba4d8ac9580307d06b87c006005349751826e0560df16ca197491b2583b5952681feae48301b3f6621601093ec6657fa85732b38d51e312638e2f9c20a850d371cd, 0x6966e0f191a126695800d05d26a99515e8be1bce112c3911a0a181d03c72d41a66592a5c899b1224da8290000e61747d8d2000038309031ba3340c0523761e4ba9fb3644183f9a675c1480000e0307d00100134a714f71ba, 0x1a0658f70ca3746a98cab08be1bce1162302bc4691dc6c2ca83f0b937843c6b11a25ac60d89cb350632341893fc49c3c1ac1f60005a80e0c2334610d51b040c6e9592b0060fa0d70f800c010010a4588c08d2212764dd9bc, 0x2f6a71e4104000038f81aa384060fa1b129866cbcbc71900000895d02e05c00115024618ed90427805cde8c019067989817000449951d92e60002e9be2240000706119a374c41992064d8ac9580307d06b802002695649c5, 0x7f04f0000b501c56066861182060818d72e641876b1902e7d1b10c83e06a8e107f2ea3086a8d81ba4d8ac87127c410312e50ab08cf39ce33649df44356af0da1cc378704100000e3e06a8e106f8be060fa4685cefb4e599c, 0x632b01429b220c6a80bb623849b8643202089d09e19b2f2521e48170000385a9592b117ca1854384184668c21aa360819360307d1f44352a83b8a9c367290dd5bc383fd0e43913f628311e4a6a3d217cbe1832c8f74aa94a, 0x206374668183e835c3e0030021493181b3106647d817376528b11811a405c001fb364418ee14a0000387d8c12fa5d4308cd1ba620cc8cf2065600c1f41ae00c010013705886f8b650cba48db99258a09670ed0fe38cb99f0, 0x46000401aa8be4bc9c2e731a5ede8bc83385e00000e14e629a0b9c1be51c000112ba398c308032051ccd1782e6e9c4000001a62cb980001cca47c9065c0448d31550005d4bea891f600194906224ca1e212b0a400007061, 0x212d60583f73769a8f43c110c774391e90be718441e0254750bd3b5318fa1cd9b33dcec9d08cf1404a18ab276be314bd00038517d7f9792f8f90bd1a77d65e80008035470884801362530a79ca2f2b1d7b82330600028023, 0x1b040cac9582f05e8931cb3951a17b8e513c73dac9282f0000071592b0200d545f2867080c1f40060055c01b19a76430ae0332f18cf8cf1fe40d8f9836e69d1738e528a5e9fb9547d0f1ccd97a00117cac159286708e7929, 0x332c4de31e323467d41a66526ae0d081b35c7d94eabf10037cd545f3845e0e43e525e394bc9cf846add9fb9d31866de89550002d4071f4030334ec8ff0c2b80ccbc633e684fb080354708378dd12651c5011a3c6424610d5, 0x7a2cfcc601700000800823128ac5639370460000701703e070308dd19a0606b803222554b118153a3480f1d92587bd9538b1405540000e00605c0f81c222788808612063349b1590307d06b87c004004aa9093b23fd700cf, 0xc2334610d51b040c6e9362b0060fa0d70f800c0100102e0700f9013c4148849d93764447f8fb2aa98db181b310a74679992c437c5b1f8626e64f191a126a0d332bf342bfcd71f6354708931ca2f2bdd6e423046fb137127, 0x2f4000bc01c03e404bd183716ec8b117800033cccb1328e24cc180001c00ce29963dcb45a081b1be621cc9992f400007002002bc4b10df56046c0f178000038818183e8ca47190178a070e29f134ae70a51c72aa0005a80e, 0x2e0000718b3b077cd28df5d26680001c320794c800003807c80afc3c4c4cc80001c45b4c580001c7d06b86119a374818171c0384710832aa5e80b8002f46ecbd00001c76484803004004bc1752faa14de1e31bea988d81d, 0x4a1947aab0382d9551a7000714cb1ee734ce03f19e000038a58da31006c0f15c266694da9c566eec48d19a00001c150170540000bc5402a1580b80001c35c0c0172d862c018013e898c0d9d81ba40cc40cf320668db1b8, 0x3746dd5801d302a0dd49a12b80006681b03c6a40e01f1faa68ae0fd0000780d8cd334008009b7558a20769a90000386d14b3345d4beb37720468dd9fb334000070da33429ccf38434a1f80f9a75166680000e03c620cc8a7, 0x37cc4ca009325a431a915c000038849e60fe2286686114e33ccc9c1788060a5b3865c3848d1bd66e6f8001993421d05397d352ea4cf01837a0003a0a72fa684ccbd6352000070cd1fa620cc8a733400c0100134a714f719e, 0x334070809cd652424bd14e14e078c414e0000386d14b670638cb08a76460ce680001c695789961bece0cd00001c334cd15c2ea5f4df1bb76e4188d10766e5700000e2fa5d4dc3901be6f8000cd1fa6206795c03807c809e2, 0x258610d0bb138a695d919503807cec8df2e0570000cd29c628c401e2587247e8c137cc387a88a6163f4000cd2b8380708e2106538a700001c538ba97d39aedc849bb378cd46f94e000038ba8da2967ec849bb66a7340000e, 0x162ce0e68fd0001cc588b10000387e9e418c538beb8366e78ca700001c3f4f20030043194001b310334cf38434a1f80f9a7516538000cd29c3f0c51c91fa380708e22b83f40015c2ea5f4fdbb121278da895c000038c401e, 0x543f4ae1701be669a081c03e24d7f1e23340000702a1fa01d36b381ea6eceb9965e4e11c58a72e00000707e4da368e194e2b8000768a01f0c64a700001c00c010cd1fa318f2280036620cc94e1c038441b9c704714cb1a1, 0x1c368e198b2e00000702a1fa01cae1752fa6d8df0fa1ea6eceb9703f6be48d1e466e5700000e2963f1dbb402345c00000e0543f40395c3c89b4b807e2b80000702a1fa01cae1701b437ce19d8334629c58b22b800007007, 0xba618600c0000038150030043f4ae0e01c26f8631e450006cc418a3a85d4be9b639aedcde15c000ce1c21963a8000ae0e21c2380150fd2e0668ba97d39aedc849bb66a6f80002a00e6699c19a000658499a55fc070cd000, 0x38a340f737a63e04c6a00001c65cd51c27d0564ac45f286152300b065c2803f071672d515bad50caba02b89879acbd718c43de0000719735470a2f9c87ca5dccc145350f3cef80001c65ced80053a070d28b233c2b8df000, 0x3c0594b28000a01b43680021273dc90e81d82f87600001c7d0cb3380fc3b534b5234310c0a8a71a82c8b126d000038fa0ea886054538d4164589348002fa351d90d032cce03f0e11f02c85612263e350000bf2fa3005b8d4, 0x11e0005a89b398fa1f286119a3086a8d886b0da1bc3887279c3915826d095454272b2778f41f32ca780e31bf1381dc951d01e8d70d9c003606d1f70770001404e09c000048df9bf000730480757d67800004e120240001ea, 0x3e8d48632d84d479c389d30fc3b4f70d0398f95f41590c24d8669bf14f08c611c92e4754950b21aaee0e80ac2c4360278f45bcf361ab551362521b08f2510dd8fc3829f0e5b21b37bc224a12fb138000270891120002708f]
private def c_0_2 : List Nat := [0x398f95f433718c9a8e99e70e21a8c92d86a49a4ac86126c33453c2384a7545928a7702d8278ec0ef09c3b80001c658669f46a4184e4a6a26d08cf38713dc29c3f0b22c4f34632d8158b78368772ca270440770000385a996, 0x32cce03f3444da334d086114e2c85b38f0cad48b91592b07b8681c5398fa06308839e3b079876138d516caf51303b0000710d47a17a876138000270760ec000e60e10fc77832ba2748a704400001c7d0cb3380fcd10848ed, 0x1b10d61b437870684538b216ce3c32b523aa5c8e4962158564ac1091da7b8680c60ee3b0949dd0d41c96c2de3d23d036c39136251e088f2506cd8fbde29e225b22fb2841dc001cc79a17ce30907d6fe4458f4000038fa337, 0x71eee03287710c180f44234d41800000e398fa063061296060ac95810c778f41296721c8351f35b0b78439c60c0241f5875116f383000009c180300000a021c4380016a038e63e87ca7d19b9966701f9a226d0c2334610d5, 0xfcd103f88a160cb99bbe83627bc303cd65e218621de6121d55b8c70ee0009b86a5c21d40000e32e6a8e13e88be9a82b9e85d0660302e70c0000071f466e658f73381da1f9a21094da1849b0cd14e684593521582d8e49d5, 0x8d05dccc3cb0c00000707132e6a82a1c265cfa0d88750c0f35978c40c00019cb5424e21c0000e19a1f896b4417c65cd51c20df17c3f9d52b2560a894f1d61dce59a88d05dccc3cb0ee000071592b065cd545f286150e11c5, 0x30a5f0b23df1d2519f5089000038cb9aa8bf180e107f5aa4c8741cf10e0000719735470837c5f3966a234177330515e7877000038ac95832e6aa2f9433841bc3f0cd25ad103f88a66e2c0ea8be2a253c7587710e180e59a8, 0x6881fd9b8b026c564ef8600ee21c44ab72487f8eeb3926421a11bcf4d41800000e32e6a8e13e82b25622f9430a81fd970710e44e83a8893d09a9e6b2f1882240000e32e6a8e13e88be1fcac886330f3573a6a1d07a4e905f, 0x4d4f35978c40be000ed9aa384f95f445f0fe5644319879ab9d350e83d27487a05f30a5f0b23df1d24958385f00076cd51c20df17c3f8cd3aa564ac32117c6c4e59a88d05dccc3cb79e5404480001c65cd51c238a1f86692d, 0x59e070edac035517c379c20c02242f9cb3511a0bb9983d0f3c9d88b00076cd51c26881fd9b8b026c56443ab724817cff1dd6724c84342379e9a82f8003b66a8e13e82b25622f9430a81fd970710e44e8350755b0b782f9e8, 0x116000070df1b4000070da1200003f0ed2b8334c982a3286b80f01d37c2d99b12d392755a210977022c458002ac1f87695c19a64c1519435c074f101e2b23000387c0060045b38266ce3c5712d3aa2c133b447601fce2911, 0x20c3d00000e20e3b00015c19a64c1519435c074f108b1562406d0e91ea6ecf308b0006b80f01d53a070d2996164d48571d57523a400338156658558002b8334c982a3286b80f01d1da1f8458901b4ee14e9d5038d48d2996, 0x3865080008b0544a4cd33817a24d9b92a0005705b8c005401c3f1252c43f0c81a5164678571290003b4500f863e4940001c03e404f2afc3c4c30838002b80a8669931165d4be8a52121fc7a3373c6469d688b000240763b7, 0x1c318950002b80a8458b72545d4be8c13b4540481426327647cbb71160019bb90234674dd9d776edc4ab15000001c459070544a8480da284760d29c5164518c50ae212d2c8d1057544a8001ee1642b9d436002c5180000e, 0x3a84a8c28001c220cc9b911205906d194712659a91d51a4ee0ec929000038690d20005701508b254590b297d3a84a4669932f822c00003004a000d99e3a8695eb07e03e5c8df33616c5f00038366e78cb280001c790b2000, 0x3b032d7610c1ac074dc92e0000a8ae0c0116380708e23205d4be99719a2dc90b1e2acedc849bb66a590b808b0005f4ba99314a2288487f1e8eb4b09f175865c0008b2b80a8948cd30a640001852c85c0c28001c43841519a, 0x23424c9692a376eb4ae3500fe41c0008b0c20a803907254750cf07e34a0700f9e55f8d10838001171500a86105401c839a51a06599c07e2b8d48968ea68841c001a1218cdd8712d2b80022a01512e1844816428446097107, 0x7706d0000ed0fcead749b00000388199a0011500a85630a000071f420e0001508b8a81840a9071c2614419752fa640b2170116000973511264b5a29900002287534525c00045c5402a0a80392e20e5d4be8c166e595c81e3, 0x276b51500882f6bdde4092040bb8440000a0248490000c26686693020e4186f9dc1be0000711a20cd2de30df5d237c0013020e6c1c21c53dcba5c19ba376f14da0cd37e75c5fb77386000070e437e0008a8e41c8000d0906, 0x212368cd15911072cd4468232394a2b4d110000459072603b43f0df78a334153aa3426b80e8070f8004f901b0c26055faff35517e301c21b4a5c01a667a82c0cf9d52122f4cd1362b2560b23e87ca4dcaa3031ee9bd5b886, 0x64440e2b052e998cd10917233c501592b02218f8927d072cd41798d0f1c8c8ef10c4e1d20880007089b8ee2a6739dc95a124000459072603b43f0df78a334153aa3426b80e8070f8004f901b0c26055faff35470837c5f, 0x7706b85c98103aafd332975fe6aa2f86f3842218c8927d072cd41798d0f1cb38863bce909c07c0000a8459072603b5d59ee38a1f8308cd386368591991bef15d51a135c0740387c0027c80dbb8302afd7f9aa3841be2f802, 0x3e248809e23767983e00003807d4e8920000a8459073e406c9800234aa30e29963dc64cdd3b83aa67d9f0880000a8459c30c2368cd0cd2b2560b21073e406c980070f800c008ed0fc281d58b238a7b8cc8df754f14d0909, 0x376764848ff32620d9d0ef0005f4bab901623d4dd9e33c2ea03fa85626300770001164c03e02a386590df9d820e7c80d99a1b4248d29c51a07b8a31ba212c65a5952234d883e00005422ce19073e406c308cd1b41f04401c, 0x20e0a83e1752fa3b86d09f1e8eddd40cd1f27b8df9da6c61f00017530a668981070e86f04f8002fa1d06e89f3c6469d50740001d06e8c01825f4ba90337676484b3b1c0389d531338a38dc09e41df10c4f8e43b4c644f800, 0x76eea8848743c6a14150000f8388708e0116614cd13020e0a8721641b45c066883110070809e6212764bd3ab18064ccb31367c4b4440001c238098107708714588e419a6fc90b621c800070883342e4472000116614cd130, 0x63ab2c459cb0ef1a14692f4de1dc000611102b9ec2cb8bf1802a1c20de559d891a688334b91c926cfa16ba624de7f84328d56e79d6a9cf0ae4397808b0000386e8880000386b87c0000a845907260614cd07c1c0220ba97d, 0x782c44ab91900117c76924250d71e08e82eeb9c8c8008be4c8978dd390f98d78ef0004c897be91ba000e106f8be184570882b272e3412f2ee7a0cc3d251a631378d70007083786115c1f0668882acec4830102e4f60acb1f, 0x234d10671aa0ee564ac45f2867083e0102e4f609b3e87ca22d32b641de465ba08756e4a0ff0721fc91819a565683a0bbae7232000e13e58be50c2a0ed7647b9ec1960fc2c85011910e73de928d1e63a137ae727e5dca28b4, 0x57c5c8f73d8006a0c560a026c564ac0771aefa0459192a854d32b641ba0c52ec231ec3f82baf00e49bc3b800006184440ae3100786692c1da1f8501560364cce8bb23dc2c8560b60546592e139034005d890657c009571c9, 0x4d8aca6f3fca355b8871ec0003088819c6a8e13e58bf180571590e22b5a7bd218e21d5b8dd000184440cd15c6200d81e0541f8999561daec8cb25c392745d891a688338d50543841f09610602000800aae1642d89c81a, 0x762469a20ce3547083e12c20c0400100155c2c85b139034af8b91ee7b02b0501362b256001be5116995913641ba3d8390671fcb948c9cf3bc3a03b2e7232000e145f1da564ac02a0040055b92848c0cd2b2b41d05dd73919, 0x57cab8671aa8be1bce107723272cd44682ee4e0f41987a4a34c626f0ee0022f86115c220ac87c0e26243134f7a431ccc2b77441a09aae5270000270680d00003b861110334571880360781507e26655876bb232c970e49d1, 0x15c6200d81e0ee6d4d081c35c63cb92430ee000150030041dc8c81f47ca0cf18770000a80124034a6588c80019a184440ae3100789601b2ac0a8018020023b43f3b21644cce89963dc2d89cbd87629700d11a20c724b9344, 0xaeb196f082382000308cf314220ac9580e23bc6131c06053c75a531de000678cd382665b20c20002d4610b500007cd393351606cc418f0000a80180247ca0cf19540003b43f2e934e695d928b03e4e4000611103343e02a, 0x605a8180002b0709f29592a317c45001376b108d1e220200d73bed29a4398e1cf29eadcb52c5690a39351b33d0c406296a00006c0100105a23027ab238c0022f91a0c233cc501b26c564ff2b739e778870865ce79c16a6a, 0x872d6c4d0007ca564ac1b12a2dddcf1322eef2c4d000384f94ac9588be50cf10612ac004dd81b5884684418819e404c505e0a8334aa1a13326b84d02a4be1fc0ca58004ab49b07c1de7043906a0ea3f96c2de38cb9ca68c2, 0x1704dc353775b0b78a6ae711808027ab20600022f91a0364d8010013fcadce79de21c219739e74d415d6c2de118081590b8000709f2c5f8c0ec0680611104d8ac87c0e22b5d9b8c1bc3dce708656e269bb1325ce2e16c884, 0x1840009886426e1a9740b8000184668882ac1dc9c91903e7880e00131e6ec01a91036b108d18819e404c502a4be338d505e384228aa1a10048fc5b33e0fe0652c1061f2665568b51aa360ac9580f8f961ac3686f0e01809a, 0x362d8c41f5060000308cd1105583b93923263cdd81f2a8684f101c2025601500300400548819036621622ad31433c8d23f4be9605b0ce35517c379c20bc0c0e590d8d02e0e7169184e30c483000117d5b96939e77947102, 0x38b60770001f01506119a220180772320700f98f202788ddb29234419220d2036ad8c40300003b43f0a034e63c961a536aca8e2a8720c605d8877000184440cd054008ab0772724640f9543420c0f19c53e2911c49ae, 0xfc2807c0ef8a80544b8cb644430878d6258074dc9540382fc809116424c8349d56863bc000ed1f0d9c990000fc0a8010882acb98c50cf15c4957492234a8fc9981b1de0001500203807c809e22a82fd908693ae0591e0c2, 0x60240778771845388c8300000c07787e1ea6ec8c9e603e788778000601846d08819a2403e0ef0382480d81e3ac3bc000300c23684407c054008d29b732c2c80f18a4a43bc0007c0601dc6111929c3bc180000601dc3e003, 0x3966a2341982ee7a1e793b05c0009b07e688324d50de038424450b01403b4308ae2b000c01001638c7d3389c05c52098a5505c0003f3441926a8e145f2b2fa1f288756e4a0638711de270bb89c00022973b551d03bc0007c, 0x3a798f102e00064cca0e90be000308cd0603f4c98c02b20a8018020025f11d92a15c0640d8ab3283b43f1ae03a788df1542c42d99b38f25a724ea8b0688961dc3b02121fc649c52226a96781c8be1bce12c005c1804485f, 0x164248d28e90001f8768020025587798856033c491252444c4000c016e494778000fc2585002e06017c4e35234a6840f9541d2000cb19e6a44a8ae09c0004b4753440be0001806119a3f4c982e1205906d1940be6b87a9bb, 0x1006a8e13e57d117e301590e24bc56ae769ef44bd99c18ef215b9af73c0c00002e060240b21421845388c82e0000c074b382327504509312c07c950f53c4c30180000540081823b0360b83f0e9886054989b015c62077962, 0x3c633caa1a11fe05c9b0037d0f94180e90e41d49b8fe63c2d1738e505a5152a131000709f2c5f2129d0bdbd13d02d03d3145eeb704a0b40001383d07a0001a83aae12b06743a80026c564ff26f56ea38e7a741cab9c74800, 0x8d0bdd6e0e525e0b4e7a5428a2084ab1f7b24a04a80009c2544a8002b2560171070fcba4d281c054008e187c202334c299a26007cf10522128f044133036620cca3f16ce64401aa8be50c2a1c22c47ac008ed1beafd24093, 0x3547084a87d630498e51795eeb72118237d89b893bd139c6301180005c41c3f2e934a070150023861f0808cd30a6689801f3c414884a3c1104cc0d9883328fc5b3991006a8e106f2c433caa1a11da3fc500172b24c4e59ca, 0x464640e01f202788291093b26ed241781262d9a08230000b8c29c31101f0668b51aa3609b1583344c08382a0040047687e5d26947f81c03e4cc809e23d65500d8523426211f90919e664b10b64789206f9ae73224d5f880, 0x1bc5ec7b868128219f6b5b7906cc1100019a754500ed004004290950ceb696e85311e0895a0220004d8ff1e756e218ef095000280768020029a82aada5ba23c112b40a4000270220440006682e30a6689810705470c3e088, 0x2b000800871312aa5c68de1ee738938784aad6ce00210a4b70108000a0204290000a0084108001da069801aa8bf180e106f19a685a01ec12678c3f39316067cea90626c008009c88d0b9ce5be80441c456865552e357badc, 0x26c564cd13020e0a80108847e0789632a20c754cf98147a684aa39368007cf18933d81e5c524719e0692bb0035517ce10222bc42d8cb6204273d5b9673fce34c63e5380084001c20df17c0d3403c6e284987e7262c076936, 0x276288293143966a23434d2162900000e0c618c000730ba18c318001cc455973130c64418634314818c0000e10220400115214204000cd0c24c0839c53dc2c9d51ba33237c110001401f87682e30a08c6d16419a2d46a8d8, 0x2120762f9c20c6afd4b9431bc2913795b10c428bc8b878e084000543842f5f407526ec789d34c6282888500026c204d50de2b25622f9430a87083798519e3b4839307566585007e3341c4e70f756e569dc927108c7d71adf, 0x208c6d0212320700f9013c4798849bb490924f191a036ae01080005c614118da19a4d8ac9583344c08382a0040047687e0427c9d5819036714cb1ee1640891f8924b233ccc8bd36868440bd4752f14d71aa160754cf981, 0x2121fc573ae1840003f0ed1825f4ba9da05ce4048164284c64170000f81dca702e8a80544b85805c000769741103e81700005c41c9802137e08c8c8c20f8590e18210003b43f0f829c1f4b20230000b8c299a26041c15003, 0x1c620cc903030004989063024e4a50790300000e01f5884e40000e224698988000fc3b41097d2a807c0e8c12ea1846692c184240b232a36e754cf9932204a00005d0e67f4880007202583e08861ce4c969722c42d9a22ab, 0x2eafa1f2c351a219e1b2ef5bb0dca28708710e58a26106209d8f02700014038070000bfcd545f8c0708849362b27f84aab72f2cf5f28d11ca40c002ff35470837c5f2b21c4979ce3911a173ab73965ecce39e790a703c800, 0x1267092b8de04e1f5b126e190411902742785e4cd94879205c002ff35517e301c20de41c668c12601f19519f73238c848613024187f88816a3546c19a2b2560ba8794e840c139cb2f266e343c95de4f4a2b1f04e0000f8c1, 0x2ea0b8308cd25005c6d09f1f43d0440170000101082e2504c08397d2a80746692c26c184ac07e1da07c6097505400c01001720ba43e017110ae47fb2a7260640d90633e60456188030b011e999212bfd673996766a8719e3, 0x1bc0b8e70f72d2569f43e586aef21b05286eb7e1c08487209c001592b05a0d545f286150e106f182b298e93d0f0d218893f1440b8000611101f0109752fa3046695403a4b0611bb1ea07cc42f80362d94d8270000101097d, 0x2fa304668612a8074960c23763d43e08804eca08318177609c000611101f0109752fa3046695403a4b0611bb16a3546c13603e0a8018012aceec7c90604e628678ae332be8d91ae57a2d84529003206d4b2be4b25a0d51c2, 0x16e1e4000213b45f4aa01d1821f03b8318a80544b92c6441c0000770f8220db1b81ea6ecec1565f4be0c5031000084be95403e074ba86119a09cb21b711064c7a0a521209c000cd0c2084be8271facdccb91a04e00010975, 0x37627c8d8b6030000c28880f84c00c01b5362d8cf8d2030000108c12fa5d4139da0e01e448164284c64ec8f976e09c000c12fa5d5c816566e6ec951e323424dd687f0f31500a95c14a1e4001752fae40ddb37234edca81cd, 0x2e09c8393030a6680c0cd37e768641f21dc06cb20da632934c70170005f4ba87c110760db393190000139853344c0838212fa5d40c0ee1b43d04f81800009cc299a0425f4aa01f03a2200c0da13ebe8e381800061444018, 0x65c318000e21c23183f9ee626a15c58cf18c000070e21c23806314b65ceec67975798e2ce28c6000038710e0788ca4630c600005c668830c2388708e00080a8010013106285723f2f45889c818000010150212fa304aa01f, 0x334309fb2ac588c08d218c000308880f805c668830080700f901030078e20c61a26840c00005406c0f24335c5c8688000c22203e0cd106388708e000600800aa63c67c58608a212585a28c6392318000e01c431856162, 0xd275c0b23c1a20000b8e11c0010308cd0303f4cb929030000308171c4384700040f82200c1192ea318dd8d11b46f07e18a5d6060000171c01f0308880083840c11918c6ec8497d19a20c1500268646c969c903a079288d1, 0x3040c688e21c20108c81c2027519c12a11424d8611b000590b81030000600b8e10081f03b98b1a20708c8fd8a80544b8581a20003e077316484710e0110559751fb5da6ecc52eb1fa0003b87c02e4847100405400880b21, 0x60c28880f8668838171c438470004106554bd0d100005c710e00080a80101824234481a3b03646cba97d25910c9d01576e4ecab0c016ec780c000054008db18847e6289d8002126ed9a93a00040c708833204b000017, 0x460ab88602700009c9401800005c7001820e4c0c299a1a20a8ba97d76eea8848743c6d580b800008060838d13e406cc299a26005c710e11c00a8721192c83680e101652424dda490540000c13002e3883e0d119a6fcb68d1, 0x2722b8cc81b03cb41558e333e0a81380038a7b974bcc15c3440007e234419a207f04e09c000272ac5886902700005c0180200209c0e01f5482c01522f54e33c1380002e0040d81e46c8b46b02a000280768170040055801e, 0x1b23640007e1da3f0c50b27644a0000900023b0e39062060700f93958406c8d8001403b40b802002ac11601b2060005007e12c09c84b4425ac39a190f04e000139562c46046902700009c3f0ed006008008d1550ec80e01f, 0x1203688d9092502e4de1e323424c968b061c364860d62564ecc0aa503a07915a6654c8e00c81c592885801aa8be1bce1126396632341893fc2549385135ab702c93c0001402c85900005c0090303807d1b2310364ec0005d, 0x1c62c1521500004187c81700600800aa85603400f23055c430a58000c22206687c0fc2809e1752fa3e86d0b61844309593f70a4b43fb442780002e9fc27e000500ed030028308cd16a3546c08826c5603e01700600800827, 0x3c06c0b803004004560b668a5c952955218cb91b8dc2d4000070b01eaeb9cc8a72aa0000f01b1b83591b954000174088dc1b800001802002638cb2a82960000b8030040048314b03807ca802a45ea9c6782a00000c01001, 0x3bcb7d7b082040ac8100000a01702e000158cb8718b02d8eb8cc96d00038cb10b62aa5b00001719a5500f01b0c25581516a2d85b8582372182a4b500019a185971401b25b00002a1141fcb5341314f31c59c52d40003f88a, 0x2da8bda28dc17a7846b01a25a8d1ddaaf5922cc0e9aa54a9951bc5f0deb588e0203905447594f5cefb4e735a31a140d9ab712ab7dd026a104efc0c0000a01384e8500001844400200200d538cf3144d8c49fe12aadd3505c, 0x252cb08d22daad8aa2a70b80008302a1a4588100000c22206687c02e004ab02a0300700f9392a006c0f22e46a3580c0000f8184668882ac0a89e018014564ac0170060080094b2c25a9582a731433c57199682880b60b6, 0x3e4e56101b030001a0b3e314684d1bbb1600600013c0c22206687c030424dd89668858496b4516c43da08103140400013c0c22206687c0301700c0000b8588c08d20b8000100010b80700f93958406c2e00004005c01802, 0x2fa5d40b802002558548c21ea2cc0e17f45a2cc0001700600800a3003ca9d190cf166000609752182a454800278184440cd0f80406d0182126ec4e98a682d2c49810000e2c5909d000368480011d871c101d533e060a581c, 0x27852da29c9682588b696a000388700170020700f95045c4f0000611103343e0102ea5f4599093766e19d8da16c4b5a1810000304ba8cd0c23188d0f920c2cd9510c21e358958a6618eb03f8b3000174398a614c000760c1, 0x20000418e21c2380b51093b26ecba343120368bc0fc378d04580936185a8000170060080097803e8ac0daa746233cbc0000060080094b550cf9a09c5342629d89780004b4e49726182c0533563425d0000831c438470018, 0x545e0bd01c03e794a821e5f875da202a00005c0180200252da098a1e0a9dc5adb0363411217a00005c018020022b09116d4402f4f095454c07cbc0000f818466888020380710832d45d4631093765d1a18da6783f0c52eb, 0x2343e483178038aa0681ee442d900997c00005c009e52a0879a21d72f0000481a429c7608c10c712658f733e70a7540b36c1fa0000802a0620a8000311fa0c40007c05446c0c02a0000403e16a0e00283b81700209c2e156, 0x2f8000080700141dc3e17c2fe754cf8ba218a103f18f686070f297c00005c008ed1403e11098f0000403800a0f800c010014ca0757e17f54c784c43446183d4bf8000fe1a5b218800005c008bd17e87cbf80002e00c01001, 0x120368a709d314d2da08932fe000dd9090bed0c8791e1742e80007323c478000100ee1f0150971965f0ba8c13b4161913192304306b0f914cca4150000201dc3e0170060047e97c1c038471121278464a580a2c287d3281d, 0x25fc65990174380708e2106485a192d3aac307196e160e14861a303807d40a1f0145fc000170024651800a03a87cd180019625cdd9d91206908c10c1ac7fd35b193dc54809b856422c0c80000546ec848100ee1f0b50ba, 0x403b87c0542206589702e00c010012f8424ec9bb3202e8700e11c420c90b4325a755860e32dc2c05310c3460700fa8143e0285d0000201dc3e02a3b25fc608313b425d8c858054000151bb3b2424080770f805c01802, 0x2a0c44407702e00c010012343e45d17803852d541c51a07b910952026ddc572db1e0489a08ba0003e48d0170021f8500f8688884f281c174000080770f80a8440971962e8ba8c13b4161911186324306b1d91f22999482a, 0x22a044791a30000403800a05510c0a8311101dc3e0ba2f05fc5d0002fe2f45f97a2fe000c7b182ac5e97517a00052cc797c7765fc0b17f00063cbd3bb5e42c0bf8002c43f1a097c0000700f9785f85e0000100e002815443, 0xee1f001802002259a21e32346757e01f31eaa0bd17c5d22f5d88ae0e00000802a886054188880ee1f05d0e01c23889093c2f4464050ba0000401544302a0c4440770f82e8480da29c7604e98a15cd04c7196346d8c5d000, 0x5510c0a8880622e8849bb0e0380708e22424640e01f43e01c05101478c840b010000464bd00a2320005d1bb2120401544302a0c4440770f81c0480da29c274c534169624c380000201c0050ba3767648482a88605418888, 0xc20400c10937609c6d02a13a629a0b4b126060000cd0c2280940b91264b5a930e2180a8000183763343081004e2599c0270003343082a2360600c00019a184080270b87519c15615c638cb3b20540000b8020021f008077, 0x1142c18585c000040308cd03064cca0c025205c018020022ac7687e140259a912d3aacdcdebb854aec0ab01e2de8c80e02700033430810030384b512a2c87500c00019a18408018254590b29d433c3b4d81a92acec80c000, 0x25264c1392a2c8678ea3d60fc5c84b352030000308cd03064c0819404e240380ba1d8ee0ec827000754cfb527126585d0001da1f8503b820c754cfb5227e17045093160c303800001c1702e0001b82f4f08d67547d1a9110, 0xc23340c1752fa294951642ca4e8700e176e65ce6818000060be97519a184080272123d0528b366e3807099714a0003f9092fa5d4f191a75a2cc0001818c2cc700a5000304be97514ad448609325ac381380019a18408018, 0x202240a10da2e0538ec09d3142b9a098e32ceac80800020294709d46702b8c7196716ec8b1101000040528e11c4ce045093296c309e0b02742e8000180420285281c03e5e0f2afc376d1052800030040a598f67029400010, 0x212765a5aa83c6468ce8b26c42b8808000200605d1422e0240ec0da28c4045b8c00420280b80143a06d100fc006009540f92d41a4098166969cddb9e315c414bc0006dac585f8b076e5a80001c03e7957e34b2320000c010, 0x76e0400017d2ea1e49d0e01c4484963b7886054e695616e3018f0790000405d12a2c8750528e114a0000c0ba2844062a01512e32cc80fd1740000c0ba28405c008902e00840521d036760018022022dc600da4403f08c978, 0x40c299a26041c100a52962e9a097c2da2f4f0bb178a7e0f7020000040838030040047687e550ba45d0000204c0018020020700f9506522f4f0aa614a000721c30300000801814a5d4be8c13b41e448164284c64ec8f9, 0x1be000dd9d9212334081853344c00b8011402e8720bd45606c80a31470588581bc2580000818526000c0100119e36553b2a3024040001030a66898003004005531e33c2d2dab0ac2c42c09d8e4000334980df20c4ad950ba, 0x1c43847001030a6689e14b6825f0b693b0003340818526041c0b803004004101093b26ed74aa803807c960df276a995c29417a06d1c0ac19ee2c1000020eba4c299a3c67c5a5b9c16c4ec000cd30a6688d0df696664b13b2, 0x3b0538838170024f03e81c0265410f13b0003340818520e080700e11c420c9d9d9202e70ccb8b764588100000204c00b80127807d1581b30a340cb1012f88c480800020614980170060080094b5505f0682b045806c9e000, 0x236d048d800020614cd13020e00c008180f8220101bf29c62cec02101498c0d93b3b24f03e81c03e464a90132449f0100000204c0c28181101f0101bf3160840513b1f2294bf93b000040981850302203e02037e62c1080a, 0x37e760a71851b466883821014464a5b41110519d58f92d41a40b34b76e78c82905000080b201030a4c083817006008009c71d8418ea99f14a52c8d88818064d51b3e0363b45023214a000101640206147610614a52c6d19a, 0x3dc2c8c081903666595300592430878d6354a962f86f3840750f8e424c72cd418c8d0578c49fe24e1e0d6021000040c299a04036852909376d2c49b412c80700f92c20a0001016414a3348297014a0001016414a33408130, 0x14a424081853340806d1bb69624c669d92c84c001802002d0482aa820608411181342ee010800020614cd0201b4294849bb69624da08a03783349691a0420285a8d51b04d8ac9583b25909810702e00c0100155040d16221, 0x770658eab3e04200066821106388708e014a7648481030a0806d1643346f0808b0306e2c1100019a294dd9d9212040c28201b46689810702e00c0100169678c8d021110300c9aa3756ea9dc01b1a02f4c0a3146407c10800, 0x46406c008002faa14f191a762088000cd0405f4ba81030a668980c6234419a0131224589d7021000040c299a26041c101641b4294849bb0426fcb834b3c6468ceb62040000529d90206149810719a08470883044220c9bab, 0x40040c299a20e318849bb13e5886d0223327e1cc9ee004000668202fa5d4081853344c0838011101d0770f4002000668201825f40818533441c0b803004004109093b26ec4fa851742b0b10da3c608974aa63320740fad2, 0x38aeddb19d9002000100013b4040df8c12fa5d4c2930316c64641d91f2edc010000405f4081853344c0838cd0021f0b20ee162384419c53e2e70008000405f4ba81030a4c0838011c00084407476e004000cd00220c708e0, 0x2ee7a0cc3d251a631378020000043f8cd2e4ae80d05438517c308ae1642d8561c5260258acbe51162f9328dd00e3d90386741e844ad87610ab9c178e84bc0080001020e4c0c299a0405d4be80137e7680107c2c83b8588e0, 0x168c80f230256ae80d0030200080001241c0400018600600c0000d08200c001302341f9a20ce35470837c5f19a184571561f2ec8590b638a1fdd70961404195801b03cab88630e4605c8022ba034af8011cb35035e34138, 0xc4b5e341cb042000730200400000783e0400012921c00a05c000610fc2b8ab0f97642c85613012c280010060128c90b81b004000009592b04c08d07e688338d545f286150308ae2ac3e5d90b21581fdd70a019a41801005, 0x2927f98e934082000e106f1ba188e5c6807c000671aa0de184ab07f15ceb85813012c334ac0be638b581083e09e1d8f40210000042a45f2b2560e42e72a23ac9a3ed39c1415ba0d39e4381f0008bf180e106f0c255898071, 0x4030041592b04c08d07e688338d545f2861506686115c5587cbb21642d8561c50feeb84b0a00360790ba5c53281d220052e4068102820200841f04109e1d8f40200003348645f20c3e49b1592b07217382f1d09052f2b7, 0x20c0080e01f0400180482107c9451780b018040f580200006c0f21646a3581f0002ba0442682100007c0e1c5526b4cb780401806d5d235256080000610fc2b8ab0f97642c85613012c2800100802e06c1021700c00800001]
private def c_0_3 : List Nat := [0x1805c0d81e42e9700297250413c003ae1f21040f2a746401426800002564ac1aa8be50c2a0cd20c3e5570050168c095aba03400c08041000004ac9582604683f34419c6aa2f9430a8184571561f2ec8590ac0feeb8580cd, 0x4b832800078116ecc5280001c5d84580001c3283c00019a1843f0ae2ac3e5d90b216c2b09811a6881fdd70b012c280830ce0042f4d084f03807c100060128e01f0020004c0278060128710b81b09e0003095626033426808, 0x3a7b5052cf5923907b3e8396632341fe330adcef1010001a82b8951ec0003598d312fa47200009c1ac35800506a080e8dd000004041592b06aa2f9430a84c00280b42e0641c8101ae00007039072000730390720000d81e, 0x1ae9416481d4148f8720f67d072cc64683fc2555ba6a39e7783b0855e8ef9e089e1e2fb18fb66290294000011f233483130140c38860a535470837c5f2561843f0ae2acec8590b6158715d711a26c1340400c19435d410dd, 0x2ac334830f915ceb9d90b01642b0011c961c3585281c03e080030094700f8010000023e4669062602803f0960c2008e4b0e218294d51c20df17c571567642c85b0ac234d103fbae26c564ac10100c0250ba011940651900c, 0x53601006154460c30860ce09e35c000cd20c3e48d0617647e0c5199680ec0d08a5000184ab13019a4187c91a0fcd103f8025d2ec8c50a50040000706119a66453bb0342d005b3997381f8528002604683f3440fe25850061, 0x2a88c186191218105d6101000184ab1301f2335d90d032c35da09c968ac38878d7000184ab0f97646586813019a2b05b34539235c0b808464a9c028d7000334309561f2ec8cb13016cd14e48ac3dceb8580d020c4680d81e, 0x1a06590b81b202725a2b0e21e40c000176822b080800004184ab13019a4187c91a1ae628678ae332404fc3b06806846b8001f2334309c51a0658f72e96822d8808170108c9580052020014a0cd20c3e48d01b03ca400200c, 0xe24bce70f7390b9d5b96910c439cf347538438000012b2560d545f286150668070560409600022a0ac158003dc7156996f036ae88c91b00002006244232000b912b61c414000612ac008529301ae018049031ae00066861, 0x3e3408291b314d045b34538a7b8572d10367dd4a2e919e3e45a8d51b04d95d22f00801541aad17a6858619135517ce105e2589610506a0ae3da118e439cecdc616921cf961a89a86d0e21b9380004d8b41aa1bc70a2f959, 0x26c564ac11b31433c573415d2a51689f716c06c9c0080180e52fa58414338d545f384150a1810016a0c5e9a10bceb0350571ed08c721ce766e30b490e7cb0d44d4368710dc2b800002184ab00214a658980cd2344186b81c, 0x3807c8285700c0241085e392d04b603e134008000010c2564ac3414be2b06722f4366a80611917b17c2a01947c50c05810134001a2b0e21e1780000119a4c0309560042946819620a35c0f81c3dc714830f92342d46a8d8, 0x1a06580b9c93dceb88311a26c564ac2505920743c20a47c6aa2f86f3843907b3e8396632341fe12aadd351cf3bc1d842af477cf044f0f17d8c7db31480ae0000704708e000ae84708e0008d0cd0c24c0ab00214a340cb0d7, 0x2024030cd0c2418010d22c43e55b3b21a06588296c234ca86b30c3dcf10860b61588050b81903611d1a017464724060570162943c0c9142cc82b8000ba1cc508a1000004ac95835517c2a1430202940000119a1847cbb2, 0x8d07f8cc2b73bc3900023254e0146b800036078652c3010338000cd1f2ec86819620a7b86704d0100300b81b03c85d4100509a0006686120c008691621f2ad9d90d032c414b632a1ac2b08d00601215c0e01f07c8e02b800, 0x764341950d66187b8cb105788431d71c516c2b01004d3923386b8080183900280b42e0642023414a1e0648a16642840000e08010000186080100000012344d830a501ba074f6a0a59eb24ed9aa8be1bce10e41ecfa0e598c, 0xae000e29ee798134000cd0c23e4830021a4588269073344c4893b278834095b2a0040006686120c008690b62c42b07c91a56cec868196654414860d62d8c302b8a168a7242681c03e46c268000fc468669061f218469162, 0x52c58df28eb582c341a8000e60d41a80001a0d41a80022a0a41480001a0a41480017a0155781d04cae80d2c914a1e0720000ba0981300001e09813000036078aa29000835c00078116ed05080019a184269952da2f4f0bb1, 0x25a7b8e28ae3140d40e01f5a27dd5d81b072021288a50160d4000610ae33d970bd776334c507e6822d8b085e3322b86b90100e0207222f0348d05292c0060d41a80000e0213281a0fc4d8ac2a55921e0d50a538447014835, 0x68267cc7093760d00d0821000334308ed0fc2804b2ab16c67c87bb061c68496b4006a000308022ac15c5718a19a714681961a2a503f05e25a0d4030092060700f82107c268108000c25582b8cf65c2f4508cd1a06583f05e, 0x48ea0c0f0054322840001f272ae00d8e4000e70500ed1ae05c042a84640145080038a7b9e289a000008668610422682b9623023481080019a184c50ae50e6649883533ee704d000004334309560ae628571990420d4fc39c, 0x3ba6242aab74dc73d8c8e5236001f28ad0aa254890005508c8029030001e040b4e1e20004d39c0fce6471b291ac1fc500a100c0247881c4328600f0a10005510e0f1000269ce07e73238d949e117a1fc5081c03e3900400c, 0xfe280768d7206020060dd00a02d0c81a0062946b800002334cf9077381f9cc9d50c2669288dd03ab490481959cb24f81aa38446c3398c7ca374000cd33e41c3f3993e06aa2fc603841bc500ed260564ac11239666e341e7, 0x12aadc2a9cf7d839493b191c8000ae848090000068480900006680204241c9806133415c67999262754cf8a1126269ce07e73238d948bd7767843f8d703807c720080189206e8000c26685e8f13c2334cf9077381f9cc8e3, 0x120400e21943007801000002024031592b0184cd0bd1e26aa2f9430a8708668d61c61fc500ed33e754aa2324320300d04802002d28ac903a8011e8e40ce631f281000117e301c20de2807693026c564ac1123971a0c49fe, 0x4001804a1b07c12000035192d3c2400030c5cc1a8000303343098a15c664ea19e06a084000cd0c2084980022c460469002000008109072602683099a19a15c67999262754cfb9c0fce643f8e36522f46b3bb14224c6e806, 0x90000ca84d042000668610040842404f0ae588c08d20040000c11a1f2cdcda04f000008108612ac1202b848000184ab0020303348d0f920ccdc5e9a137a651d80d032c7b84e33875c7243f0b0164d10560b609013c0e01f, 0x3e3c49c8920183c40001b03cb09680080181fd238f1000280508dd02e0206e8001da280818dd00006c0f2d2142000308cd1d8240860d609e7985809c000174399f909e000450931721340006119a664c514771224cd0b40, 0x5980150b808082ae8ed88b034ad41080019a184010901b471c761063aa67c1098a19e2b8cc89a0901f85004d1383c403009206070891e617ad00f621943007801000160299c99a12240010e21a03c40c0004d0fc2686e81c, 0x7d01a863b5456e49c43b1f112180300001926a8e106f8be1fc241cb350434c64686726615b9de7481ac240008bf180e13e80d43d86398d56eb54240000fe184ab007010af00d02958029445841000334ca3523aaeb00d81e, 0x3305dcf40710d631dd22b7040000009360c20084401819a2ac3f19312cd4896b441da1c0eab3737a1fcca3ac160ec0100a033c55868821082300e4a1c0082c85b0055047b40ea581926a8e2acf414121d98de3842f4ac958, 0x4700f81000043885c0d82100000430802110334c98183282ac3f0966a475496b440feeb05833737a3b5d80b216c1c0ab0d133c714e48a01800801084143801002a8203a7b52c2cf414324d545f0de708243b30c072cd4468, 0x5c0e2cb103e000d104b12d68643d85b0e2dc080000cd0c2008441930402407609c20c754cf9840b841cf30e3160ea0010000c2334011931802200c0ab3281f8500966a44b4e49d566ed105e87f7582c0100060120840e01f, 0x21201405840432294042ff57e2240001f0384cc0200c46cae0f0887000008dd8cd3b242410107260ba45004833e184c0ae0332e64718cf0306686e8936262f46bb560c0001e332a256120000cd0c20f8ccbc673867c20800, 0x2861500c8df1fe0609b2bf0603a43906a0ea4dc7f2134202d13315b5ce2087282d4c0270003e53c6184cd13020e3345a8d51b05618cb622262680001900e0a05282800003814028000454140280007d9669a11160000d819, 0x32765748df2603fc0c1360603a43906a0ea3f909a1016856d738821ca0b5300300003981e03c000004dd9070c2334981d95d2b80ccb991006a8e102821206c718cf33486402208394f95f425f3c6015419a117a564ac45f, 0x78294183b515a1d55b9fe0e44dc7f31e6bc928920334a83957399c0a67a0180003bc73c3d0e55ce1d40000137641c308cd332e64401aa3840a08481b1c633ccd219008820e53e57d097cf18055066845e9592b117ca1854, 0x11222c4003005024d2f830000004011bb19a42410107260765748df140120cf861302b80ccb991c61804381b03207c0e0cf1fe060cd1362b2560401aa8be70a301430508652f80400a78c49247410a0ce50bd7d0f944d09c, 0x9605c49b1317a041ab010000024031bb3b2424668610360781e237458430061f647a91c4000b034294258002ba12c1e0000046ec849d919a08083ae91be4c07f8180c26685004833e605700cf332e647186003807c4381b, 0x696d0449830000008dd90919a184100180202200800019a008849bb0404c0839d95d23fc0c061334104500300900180499f302b806799973238c0801c03e8640d81e46a8d86b01000038c308cf19a604cf80914066898109, 0xf0201c6882000334860611b401002a9755c200128a504a0002e82504a00007166100000040073b2074162be14abfc3d00022a0b01600001e0b0160003dc0700fad122206c022380ea00066861164655d81810c00004e98a, 0x68500610203689404d19a008848b925ac386c81700e6f0150b51aa3609b1592b06a852c5f0de7081a00324ca5d649cb3191a0c49673fc73c511271e6c440180001c0d01a0000e60d01a000034020038611b4a98018a5, 0x15c1d4480ce02e01c040030547dd1c025006000041d903a1e961819054000500610203689404d19a008848b925ac386c9d91203380b80800e6ec8290c0c02b88d1e33780a80d07a57099812a21468208018785fe30dd3003, 0x20368668a0250134829091724b58710c0c02b86b10f1b26f0581e31201d4019810f405c042b0464014018000360786500845801002a820f4000011bb0c20406d1092502e4f19bc1603345012d09ac386c8d63b241486060, 0x1724b4268a0006c38030091b20840e21543206c018000c20406d0900046ecec90919a280940b909a6f0f191a25a415870b01b24306b06015c00c241811ba0700f87a1248e00200300006c0f2b84b40203d0000c2008ec9bb, 0x604a05c92d09a280481d9654b0c860080769412b80b102294410001cc0ec1d80001a0ec1d8000c2008849bb020368180a0120764668cf1b22c8cab2a3021e8000801020d599835000008308101b4424dd8302506f0580cd, 0x2b0ed5c68de2ce73c3886839c92cad127066acc4d0003843903398c7ca22c0000320e184080da004424dd8302502e48d1e309a280481d900e021162b800a0b1560a50f0205a782c0000680f01b006334308101b4008849bb, 0x790b70d9894780268000010c2008849bb0203681812837800c4101e0343345c92d09a06c162571026a8cf890140765160044120155625011717cc09072b257885b194c62684d000002334308da250135281a141317c9b159, 0x40181e20e06cf706119a008dd8101b42c8ccad0034424181281724b42682c4ae204d51c20df17c4118133e33cde0b023478c500903b28b002005412ab12808b76a268e446813c15573867396fb44a9e72f6195f4086, 0x3911a04f0555ce19ce5bed12a79cbd8657d0219e42dc366251e002c000004308101b4008849bb0604a05c9e300641c4811a19a1349680b4a0685d52091026aa2f8a03b2564ac15e21659d8c9cf0e21a0e724b24e0cd2a868, 0x3b233416048142604ccae00580000081e03600c838020c20406d1093760c0941bc1603345c92d23478c268903b24d8f70b219e6656801a10467cc082c4ae204d545f0de7084d00c0768245280b4a0685d508b76ae346f068, 0x3b202158005458064142c05fe0a80002c00641c308101b4008849bb0604a05c91a3c6134500903b2335950481b2430878d625605ddc0070100a95c1f704a8cc140c30f0201bf02500000c83861004424dd8101b40c050090, 0x1b4008849bb0604a0de00306a3345c92d09a280481d9036079162370184308792b0c09412383c0160685282a000184080da004424dd830250134500cd058094c082a02e33c5919504a00001861004424dd8101b40c050090, 0x60d43d02503807c150060128640d81e46a8d86b00300007c0e10719a0a8490040188655c0280540000d81e570b440400c3dc91c2419f0540003d061020368011093760c09404d1400941500902e0940002501201808061, 0x7707546018121267cfb0b020c18c49b521026aa2f94338478c83baa334cf8dd9361bc2913795b214218bc8b878e0a8001d90108c802aac0320a1602ff04a000308101b4240011bb3b2424668301404a05c9bc3c6468968b0, 0x5f60d4001592b117ca18611804d83910a1fc1340008135517c5802c07642cb3b4d3501941aaf7076000e106f8be2c0e44685ce72c328355ee0ec001c27ca1544a423698c50510350001383702c000564ac06119a64c441d9, 0x6a42cb39cf04a000669d90c264c443b83aa67c49b3e140604603272b2561a908135517ca18543841bd281e320c41dd519a3ec2c0dd90926c722342e7396fa01aaf70a67a1dd08f09a7f84aab707a73c799024aad78a99b1, 0x3cb31680050160a80d22c14a02040a5706a000c3045054000009bb0c2368480883b2334c9bb83aa300c090933e7d8581060c624da91077562c8cd33e1404d812a1c00801524a0b4a00680ea5952e204d545f054c9c1dabf, 0x21267cfb0b020c170318936a441dd58b267c2801281b03c0d5660060120f005a2c01891c0d25714a204128000c2334011bb02036848003110764c9bb83aa300c090933e7d8581060b818c49b5220eeac591993dccf85001b, 0xc2240ab0572da62857199682e70cb00300033430802212764dd81012000c440c0326ee0831d533e604fb05c16018cf18936a441dd582503807c3a8064708d80d802000008dd861020368480031107646699377075460181, 0x4309584f7580d4000cd00420c710e10c2340b70102127641283520e6681f1830200000810919a008418e21c2184ba30c28024c8633e06a000dd90919a184481306865d01280000438870003652040000cd106388708e0, 0x420c710e00c200d948e31603d41a90778a7c45339934271ddd803000334010031c0389948e31600d4418610766384532a2e8604883bb3420d4000cd00400c700e265238c580351c2184be30e75c7541d83b000038d303b, 0x76424ec9bb04a41ccd04532c0f8209831b42c19e003000334418e11c0184be3411b4104e29ee732664b93b167c684228000066ec848cd00420c710e10c25d1a18da06a65849b8b6186285833c0760018733e2180d4000cd, 0x20a365559553f42b8593b2006000668022541f0b20183a81f8708965d2594d0b527ac5c80100019a184010e01c23884180311064c94907260040ecbb8756754cb33e004001948e3160ea00800019a008418e21c218408003, 0x346c318c8b01ea1dca13350760000107e1c25383b9420e0258ae0250000084800316c67c8791e15e040c71a363a00c0005e682724080001200080192e2e8d0da28f5126c30018002ac240010ed0fc3842f82012cc383f869, 0x400c710bd3c2358080901b4508761a4714418bf0ae6c400c000031ac7845e8e20040d43f0f53aebc80838a126629a001000017c4b30e06a0000100304a0ec1a8b633e348018000041041a8350003a8ba04100063845093, 0x801909376104480da2e05081814e006000100e2106105a184100000c6e0d01405b80817c08aca4700f920cec8760d256c00c001561202806800208a2d8cab41314114000a01b8105a28450005b86e08a126c3008000, 0x1260f8710836183d5a19723aa1041f0002ba0448a9081e4d9c20800126228100f53aec305e8d666ec803b83e00000801907260668df94e3167601f18e32c68db18030005f1a08da16cba5ce1f83e25c81f33e1f2685d883e, 0x82134278190ae1151f038070000398110700e0000018a86a82a05b0d826c0c84008a15c0001f2668580204f0000043fc543541502d86c13601c040094c80681484509a0000921408a0000e01b03c4cd3b80a082000c708a, 0x17e0e02086009a7142e0190ae114238395500d400001004d483b869121150d50540b61b04d84109a1700c85708a9402383903aa983000042e9700201d4881700001b03c3293d007082000008e10fd150d50540b61b04d81f, 0x1c65b85836414c04c86322070000010f53aec81b210c21e7b9c48380002402b07e1c20d41010906a000008908a86a82a05b0d826c4b8560043b43f0e11403e04b05f0400d48286921843c6b2ab310d489f9060ee2c19099d, 0x8a9001b0390080290f8360001cc1b03600003c1b03600085d228040b800003808012135329c503aaa10f80509a000038080129993281d09a0000d81e5368dc0204100025c2b0026705843b8cb3100e0100e2106d1496b0c, 0x3761dc100cb1c448441b4525ac30b70b014c6848631d0260d80e01f05696d2781b0ae0ac000018a86a82a05b0d826c4b8070100253c26503206c158450560000080224238870090671150d50540b61b04d84109a1700c857, 0x4c81140000e8940f80000e2880e00019d17ed001b0000d21fc92b6619e0d4000020061584b82b284640658fd0060002b02b04a25c0103e070ce0849bb0ee080c582b0002801282500025c2b0021200f81a838670584849d9, 0xfe2403f0961f02807687b3542344883e8962782a321160eb8678ae5d2ddcf184d0ac05c1081b03c010028064e2a041901a0241340001242404800007010025340560003843f01c03e1142781b12486c0204d00001c04009, 0x11a2441f44b13c1504b05602e0840d81e00801938a4206406809057000004090120003b43f3b21a2134000e100710c0a9560041fc348351e04881b04d17a785a03652340d40000100438401c4302a5581a8f02440d81c069, 0x1c21f876835688468f199d09a2b8c50cf528c7c9133c02c15c0e01f0b61800da9d5880301a8000383843f2152660103000000e0213605b000008500ed1f0558708ef1201f81ab4423413467b1f070628570d10061ee221aa, 0xae000010a01da3e0ab0ef1203843f035212d108d1e333a135d90cf63e0e0c50ae0061ee221aa11a2441f44b13c1504b05602e0840d81e00801938a42064068090320003843f2e915c2c9b412209a000011561de2407c0a0, 0x4e68842380c0249300e84f00085d2700509a0007087e03807c2284f0362493e00a06a000010f81403843f0ed12055877835212d108d1e333a135d90ae31433d4a31f2440c80e01f0ae1800da9d4320101900000e02004a66, 0xa81f84b0381f02807687f2121a5b31621f8e8c591e33c2cdc5f8350ac13c268c003606591821160010028065029301201d0240900005d0480900000d0480900007e1c22ca221aa0a80087c0a01da1582681b03294805805, 0xc91a1e9af32822a04637d7ee18c3280009c26431800398fa0300000028102d80000282c2b800002804278001c21f9a21e32340700f8570c006c4927c0140d40003204a1ee221aa11a2441f44b13c008a71421c21dcd80ae, 0x1b61381e86b772260301cb35072a343f75e62301e8003840087c0ed1b60f5dc9d30a0219ed9e809c1380004e0b41380001d07a6093ea7f1300f4000e10045083f3443c61dd9a81633ade8f71c20df1947c06a0c072cd418c, 0x7ba3280229c5087087736028076bb86541382d26f7842a0639de2d61380000517a02c0e85b2681a8210bb44e1680000517a02c0e85b0d610c9a8bc450138000e10fcd10f180266a058ceb7a3dc469b41c20df1947c0ed, 0xf627a221aa0a8708d80961f02807685609a06c0ca524b202c02a734ec884278470180482b81d0b6a5c328db07a138283b90b2f693f84907a000f71c20df1944c0500c072ce54685e6504460766fa140001ee0044c82704e, 0x11a5083b8383542444b1b00a80f85744b13c091a233523478cce8b002cda1bd1621f87b81a85607a134600196460845e80400a0194181d04c048120001c2008a71420fcd108d07766a2c0f1b8a17aca40b19d6f47b9b4025, 0x7643e4ec82617eeec5803204c0000b1fa064000913685d4784130002ac2419c1d432c638573b204a000ab0900042205bb383a8658c71a315cda412000004384121072606fc118230000087c0a01c21f87683204a5383dc44, 0xe1ee221aa11a2441f44b13c150ab0900469a15401300a8800d81e5240dc0901a4e0888718370001cc1b83700008c010f537675cfd34106c24d90b4017a0d80000204c275c59bb3ae7b9b31961e0d041a800004488562e4, 0x5d4c8c8d069688124000232ac0d46798a00401c0400906e3d4dd9d73f4d04cb18e3469a01b8000465581a8cf3142b8010250ee00c480965d2d041b8f93b20f45fbbb1600c81b800244ba9b88bd02ceec1e80000448804808, 0x506094001561200f57911a1c62c14a2813c20190d83d00054809a784f806c270001f27641e8bf7762c0190320000dc1195606a33cc5090004259a08492021700d837000240b704933ad10848695e41240016e1b8488ab090, 0x2ac090128e01c44857503568222849b0c1603d59e024000008c50f06d0e2ce2835000558480230040943b83515c6286783612c0dda081c03e4882483263e5480984e00e028059330360f484b44478468f18b05d48645e806, 0x160d811e10906e000099523b0c580a1093c2d11b111a07a000010233a81dc1203506e0dc0002306c1700d8370005f1a09011580215823200a0d80000701002531aa803601510035000370b701404a0000881402800011802, 0x17a2fd8c0490000099c0930200ed9b8bd07a000120230040dc181d82841dd9c1d432c2b9c58370002741818a114d041800004808c010da2c4488560260642b8c51d40ee7603e8965d204c1283703807c2700701402c1e8e3, 0x4da41285b04201002a400ca00003808012aa1338050368742d8006ccc587185a0000085b8881b45899c1d432c2b8c3859000370b705033ac308486962c15c0016e1b8c619191a0d2c30280001f27642484f0005a80b3b7, 0xdc00000a050d800000a0c0d60000200c4401a80000a01690034000004ce0a10651f2764b506969678cceb680ca000590026d204c3281c03e1380380a0161a0718b06cc8f08486500004ca9316028424f0b4b6d046834000, 0x5421d40001d00a1b2221aa8ca1ec1604326a8a93f0a30c6a883a80000a1b00136904aee1950700e61b49a0421768a43800075670a32a6f7862a0ef1e82d69a8eebb9336260300730000143602c0862f09aa2a0e000000a0a, 0x2490002a340d8a60359c20e01d5a90760e21b62687a0c113838000385194c00987a0cac430c42b6f0c3d0002341d83035389c452268760006004c3b90ec0000e8050d81a8013692a5110d50750e61b49a0424529f451098, 0x84ee03d06089c0500001d00a2ec212294724584c29f0840000286c8886a8e107105810da93b80ec0b00001d00b110d54650f610c5e23a45418c8baa00860022207b13c6a82a0026d20959c1420b61340cbab0361a94a847, 0xa8ce0a105b09a06c0c8680d49014a80508e0480ea263c2e8c71814028000013692a4050f0b682342f412b3828416c2681903604dd587b13d110d50543841a92006b530a54028470d88d00901d4ea1b8383200581cc36c4d, 0x245b80d2154441a4150008886a82a00228401c040090acaa0a900543a06c0ca950680480ea7244c78416000004ce0a10b26d25480985a2120500e01f09c01c0524823478db40140000085936904a549d58650f627a221aa, 0x580000102411008d9c14209e1983dc443542344883e8962782a0591802dc160680540100602143a3700d8190680480ea26436674150000461a03dc443542344883e8962782a002110ce0a10591809012680503607815021, 0x6705083344411a6a84883e897130278141f80a80e01f05815d8c9520261380500b12406c1a11a3c61258c3a32122f471a155060180a0006968f83f90917ac590b0b000ca041a00000e1398c8dc2dc140ceb0c0fe42434845, 0x38a3418c952026ddc0a000046008120141c45c0c58776700401d8100000901180206e2205b8c007a508ec04f0ae0518c8ae2a404dd59ee38addc0a0000480080a18e346258081426320500002306e164590c00042dc44024, 0xd801d88e0a2f241e800736de08f83b000708378710c51a1739cb0a623de532c10c331c41e778c57c1b8000028201a0000028081600030c03c0780001e110078000080310e82a000614cd024000008df93020e13dd59ee, 0x2a4c608d0136422c071b60212d589102506c0780dae906a00c3dc443542344883e8962782a1c204c90035a9b00a03c162370240681a27706e0f4431de3d02a8901712c0c91e31af08403c0013020e180470517926acd1042, 0x4c0d41b01b03c0a92029200a0f0078123c20694a22200600011810260220be002048d04910ac06441cdf98b3b0369748350fa0941b01b0549000295201e88c078000204c0011bf046090443411b4760c59072f82b01907d, 0x60018c32123438d2fb6021203c000020206fc11824110d046d1303b062c8397c1580c83e9220060700f84e006000440030f7110d508d1220fa2589e00408c08024682488561bf1b44c0ec18b20e5f01907d04a04c2a2e9, 0x1e0344b80d0000362b00d00115e2a80f0000081181020e4c0df9d831605044003060638d18da0fa00c00010260008df98b3b009083823110d04be0da1580c83e95202600c0380a0161a09981c03e06c079e117ad891f11a, 0x2a0000719334238c580f52d8d01c388314ee640a000006304be9750fc3847d0201842d83f90c70a04c001562602400197d2ea09c9d0b366e384701fb32e040000020066140680f056690a112b3203f40180088805407800, 0x19a00c481302c22a46085e25a41420823008031190230005f5428153545d484bbb1c0334481302c21fdd60c104006452839080b01192ad00c0a541a5903aa5932aca21c9bc1180026024122a9b012075488200003243c34e, 0x4c0482ca21c9bc16000384099f6169108e7415800398f94130000065f4668c11204c02f12d50a054ba9097763803f96115208c0e01f04ab340281145e2948c819046000c301108c0440001f03806c0f2d146a01812800, 0x1fcc45a40a206a0000197519a240981611824143f9097582a42f12d26c3788702e4de0d00001f2fa33496a8502a6a8ba9097763803fbac2b03058fb1d058c95600eb26853c1835a0640007593429e739299691440fd97830, 0x582f9ae91d06e0b00010926c560738c7246ef01fa5320109213a8a06e0000f97d19a4b5428153545d484bbb1c0564ac0360583ac9a14f12ab01ad25307e0b00013525e4f9f68360007089809026c564ac0031821c49e872, 0x58c7016b5d18eadc1b1de39e408118002602409f12f5ced24740360000288487f26c564ac17506c5444a94d3fcf99352b705aebd4f08505a0000fac02b2560be8cd25aa140a9aa8ca50ce1175212eec703400feeb098090, 0x2ac040440231f2764fd82300000c608cd260414ab0902b2560be97511004c2f16125a72454a850fe425d73bb7582b8678e0028309a00b63f07140a9aa8ca50c1180701402d1f01f03a1042e06b0329654b02b0640d192835, 0x960d000024006304be9757765288312b6540c8000032c46044f8d205a00001975058368169bb3786e0c50fc1c03897582c0005f4ba8ec38eeec8302d00000c609052ea04c2f16125a725952852181fc84bac05800066803, 0x5091c1b21a0340192bace1026a81331f4dc19c4f05512a4f897bed04c000409aa8ca090ac83d04c720d41455de098001362b019c2a8c73cf08c9199b6ae0f4000014120d8001070100255c819050b38f802800000c608a1, 0x6090608ba3f6425429e373408866ae91fe1201a026008031190260001f8838243f6425429e37345d466ae91fe7d86097d04c0741ea1c00a01941826000304be808012a991900507a0006690c20e3fc7d07e2b256060975, 0x44ba4fc02600033411888058090838031825d43f0fa5d22e8560b61fe7ecfb109218a14111e3332a501301c07a010200094308640f02600000c121075280f40601f0385f443aa61121000001f0384cc7d88907a0003f107, 0x65f4ba8da1e84244f8270840000188804c3e4ec8c604c0004402319a00c1602d06427c130da04c000668231100b0168030480c88482233227cdd90704c384419f87327b81300019a08c4402c04841c01826064424dd89f, 0x106098000032fa5d5ddbae20c38c54b0b04c00066803046098210270863e4ec8c60460000197d05841c1202d0644244fa851b478c5884300000cbe97504e41c120741dcedc7002700000cbe97504e4e859bb766e38013800]
private def c_0_4 : List Nat := [0x37e1e41180019a08c130230000984401008409c13000126638450032fa5d5428243147247e0260886ed9d8e01c420d75b431b40980000350a0906097d2eaeedd71061c6ca9860d608800049803114a141209004c6ec4b343, 0x60000668031204c0b08a92b03049a03563a0b8001592b1194a185438400cba97d7763e466890260584548c120a4d86f02e1ee738421692b4c45de0a20a448d710290004243f807010024960a55740a40380000608ca1077, 0x2ea5f5ab1097763e460b1f38a054d5465286150e10e062254cab88413079d7aafd4d40fd2989b662314ef0627dae80d7835000564ac4652863349697d2ead5884bbb1c0d00e107f7580c05f35d23a0dc180001d653c1835a, 0x5900cc03800032a58ac9588ca50c2a1c20065d4bebbb1c033460890260178968eb2a2530e72b7144c44ab8987daa797aafd05e0e83108c77a0bc000032fa5d5ab0153544d8ac95818eadc51035846402124275140d400003, 0x19a00c98161152304209c52b2560be85e25a5d5ab015355194a1909776381a01c21f21fdd71057580800c8070421ad2c80500c8f80ea960560a592ac00722941703063ec708e8e706ad747595105e7395b8a262255c4229e, 0x2ea2409815620a04c2f16125a72454b560fe4240abac776eb80a0e015c33da00c216c7e0e280703807c12acd01601408a2f14a4640c80700000cba97d19a304481300bc4b5ab1097763e4b08a908201c0200c46401c00090, 0x59c0d92b9f0354709370670aa31c4a9e724e41195b27188018000e137641dcc9ee19a424bab3a2185606097d464014032835720740c82859c0d9601f03549b8820670aa254098000063e4ec8c6022000440cd04c00c6097d, 0x3c64684f8b61586ec838237327b8719f81c20180e03d0800280202a01206d0c8060006ec83b993dc00c6083400c0100623200c000709bb20ee64f70031823348497567443195024632560be813010870028065068f00e81a, 0x6304118063b401c0404f632018000902601e40400000c08c0183126062c640070003341300602010813843022018000cd04c00c440070220b01683213e0186d006000334038261100441602d006090191090446654292d, 0x76e3800800000c024038022fa5d4669302ac4e8b28e11c065ddd80d00000c9500900000c3e00700000cb200600000c0306130a01ca10770f200c0000300c184ed00f01a304ba8cb0b0c898c9182183587c9d914cca403800, 0xa9c51083c0180494c81a0140000e01f020028022250080000313312406c0800001201c0338166a1fc0700001c034068000ba34c0680000e018048cd0045d4be80d162714f88100483b8708837380080000601201c9d165, 0x98128d5811000024303784f2128098001d647ce7011000005018010000050301000000c0380900c4c0010083a8384b29561da350cf1a90f7110d508d1220fa2589e0a8034928f00701f84b0ef1f02802b0170360792700b, 0x1220fa2589e0a87085f8bd01a494781220701f84b0ef1f02805801665c469a207f7340102b00a02e06c0f0ca49c02c02a714f48840803c2320480d0010221903003b324681eb0010000240381e0369e938811026239eba7b, 0x1403e0779252ca6784b0382443c05e8bf1a86a43dc4411a6a84885407d12c4f00e160058008042121580b81b03c938058054e28841e00c0249080d00100000c0300900e4c0010083a8384b29561da350cf1a90f7110d508d, 0xc7500280000401c018060f2010000010c200c0000130a0080000600e02401001006090df8181dc5d4be9da1c02c5db9c53b2d8c0080000e018048010041e4ea0e136000c0000300e0240300201a4c0ab0083a83b43f0e1, 0x18020026840080000a0240300200e5940100000602002007004d480180000a0080300812c020000080040040180600a17c0180000a3840280000203c0080000a1f80400000801c01009]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4
private theorem chk_0 : checkSymLeaf 666115 477984 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 1986 99 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 477984 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
