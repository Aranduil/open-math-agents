import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,4,5,6],[1,0,2,3,4,6,5],[1,0,3,2,4,6,5]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (2,1), (2,2), (2,3)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 1624864) = true := by decide
private def ptags_0 : List Nat := [0x47063000270630000f063016af923, 0x1804e08b1404e08b0005c1630001b063, 0x1c01b18b1c01718b1004e18b1002d18b, 0xc01b28b0c02728b1c04e18b1c02d18b, 0x1001738b1c02d28b0c02d28b0c02b28b, 0x1402b48b1802d38b1002b38b1001b38b, 0x5d671000496710005d47101404e48b, 0x51a7100049a710004d871000498710, 0x49e710005dc7100051c7100049c710, 0x520710004a07100051e710004de710, 0x56671000526710005a4710005e2710, 0x5ec710005ea710005aa71000568710, 0x496810005d481000514810004d4810, 0x49a81000598810005d681000596810, 0x5e2810005a0810004a08100059a810, 0x5688100056681000526810005a4810, 0x558910005d6910005ec810005aa810, 0x55c9100059a9100055a9100049a910, 0x560910004a09100055e9100059c910, 0x56691000526910005a4910005e2910, 0x496a10005ec910005aa91000568910, 0x5deb100051eb1000526a10005a4a10, 0x5a0c1000560c10004a0c10005a4b10, 0x568c1000566c10005a4c10005e0c10, 0x4dcd100049cd10005ecc10005aac10, 0x55ed100049ed100059cd100055cd10, 0x5ecd10005aad1000568d10005a4d10, 0x5a4e10005a0e1000560e10004a0e10, 0x5a4f10005ece10005aae1000526e10, 0x5aaf1000568f1000566f1000526f10, 0x5ed010005ab01000527010005a5010, 0x49661800494618005ed51000569310, 0x49861800458618005d661800516618, 0x49c6180045c6180049a618005d8618, 0x4e0618004a0618004606180045e618, 0x56661800526618005a4618005e2618, 0x5ec618005ea618005aa61800568618, 0x49a8180045a818005d681800314818, 0x460818005da8180059a8180051a818, 0x526818005a4818005e281800560818, 0x5ea818005aa8180056881800566818, 0x5969180049691800456918005ec818, 0x4d89180049891800458918005d6918, 0x49a9180045a918005d891800598918, 0x59e9180059c9180059a918004da918, 0x5a0918004e0918004a091800460918, 0x56691800526918005a4918005e2918, 0x5ec918005ea918005aa91800568918, 0x49eb1800526a18005a4a1800498a18, 0x4e0c18004a0c18005a4b18005deb18, 0x5ecc18005aac18005a4c18005a0c18, 0x59ed180055ed180049ed180049cd18, 0x4a0e18005aad1800526d18005a4d18, 0x526e18005a4e18005a0e1800560e18, 0x566f1800526f18005a4f18005aae18, 0x5ab01800527018005a5018005aaf18, 0x494520005ed51800569318005ed018, 0x45a520004985200045852000456520, 0x45e5200049c5200045c5200049a520, 0x5a4520005e2520004605200049e520, 0x5aa520005685200056652000526520, 0x45672000494720005ec520005ea520, 0x49a7200045a7200045872000496720, 0x4607200049e7200045e7200045c720, 0x56672000526720005a4720005e2720, 0x4d4920005ec720005aa72000568720, 0x458920004969200045692000514920, 0x59a9200045a920004d892000498920, 0x5e2920004609200045e9200045c920, 0x5689200056692000526920005a4920, 0x498a2000496a20005ec920005aa920, 0x460c20005a4b200045eb20005a4a20, 0x59ed200045ed200045cd20005a4c20, 0x560e2000460e20005aad20005a4d20, 0x566f20005a4f20005aae20005a4e20, 0x569320005ab020005a5020005aaf20, 0x4966280045662800494628005ed520, 0x45a628005586280049862800458628, 0x49c6280045c6280055a6280049a628, 0x5e2628004606280049e6280045e628, 0x5686280056662800526628005a4628, 0x494828005ec628005ea628005aa628, 0x4d6828004968280045682800514828, 0x45a828005988280049882800458828, 0x4608280045e8280059c8280045c828, 0x56682800526828005a4828005e2828, 0x5ec828005ea828005aa82800568828, 0x5aaa28005a4a2800498a2800496a28, 0x5a4b28004deb280049eb280045eb28, 0x566c28005a4c28005a0c2800460c28, 0x45ed280045cd28005aac2800568c28, 0x460e28005aad2800568d28005a4d28, 0x5aae28005a4e2800560e28004a0e28, 0x5a5028005aaf2800566f28005a4f28, 0x494730005ed52800569328005ab028, 0x45a730004587300049673000456730, 0x5e2730004607300045e7300045c730, 0x5687300056673000526730005a4730, 0x496a30005ec730005ea730005aa730, 0x49eb300045eb3000498a30005d6a30, 0x460c30005e2b300051eb30004deb30, 0x5eac3000568c3000566c30005e2c30, 0x55ed300049ed300045ed300045cd30, 0x460e30005ead3000568d30005e2d30, 0x566f30005e2f3000566e30005e2e30, 0x5ed53000569330005e303000568f30, 0x5d8a3800498a38005d6a3800496a38, 0x5e2b380051eb380049eb380045eb38, 0x5e2c38004a0c3800460c38005ecb38, 0x5e2d380049ed380045ed380045cd38, 0x568e3800566e38005e2e3800460e38, 0x569338005eb038005e3038005e2f38, 0x498a40005d6a4000516a40005ed538, 0x49eb400045eb4000526a4000518a40, 0x5ecb4000526b40005e2b400059eb40, 0x5ecc4000526c40005e2c4000460c40, 0x59ed40004ded400045ed400045cd40, 0x5a0e4000460e40005ecd40005e2d40, 0x5e2f4000568e4000566e40005e2e40, 0x5eb04000527040005e304000526f40, 0x518a4800496a48005ed54000569340, 0x59eb480049eb480045eb4800526a48, 0x460c48005ecb4800526b48005e2b48, 0x526c48005e2c4800560c48004a0c48, 0x5ecc48005eac4800568c4800566c48, 0x4ded480049ed480045ed480045cd48, 0x526d48005e2d48005ded480059ed48, 0x526e48005e2e4800460e4800566d48, 0x568f4800566f4800526f48005e2f48, 0x569348005eb04800567048005e3048, 0x526b50005a4b50005e2b50005ed548, 0x5a4c50005e2c50005ecb50005aab50, 0x569350005ecc5000568c5000526c50, 0x526f58005a4f58005e2f58005ed550, 0x5ecf58005eaf5800568f5800566f58, 0x5a5060005e3060005ed55800569358, 0x5ab060005690600056706000527060, 0x5ed56000569360005ed060005eb060, 0x566e6800526e68005a4e68005e2e68, 0x5ece68005eae68005aae6800568e68, 0x566f6800526f68005a4f68005e2f68, 0x5ecf68005eaf68005aaf6800568f68, 0x5a5070005e3070005ed56800569368, 0x5ab070005690700056707000527070, 0x5ed57800569378005ed57000569370, 0x910620108906201005ed58000569380, 0x89462010b9062010b1062010a906201, 0xb1462010a9462010a14620109946201, 0xac462010a44620109c462010b946201, 0x89882010bd062010bcc62010b446201, 0xb1882010a9882010a18820109988201, 0xac4a2010bd082010bcc82010b988201, 0x9c4c2010bd0a2010bcca2010b44a201, 0xbccc2010b44c2010ac4c2010a44c201, 0xaca22010a4a220109ca22010bd0c201, 0xa48830109c883010b5222010b4e2201, 0xb5083010bcc83010bc883010ac88301, 0xa9ca3010a1ca301091ca3010bd08301, 0xb4ca3010bc8a3010b9ca3010b1ca301, 0xac4e3010bd0a3010b50a3010bcca301, 0xb4ce3010bc8e3010ac8e3010b44e301, 0x9ca23010bd0e3010b50e3010bcce301, 0xb5223010b4e23010aca23010a4a2301, 0x9a0c4010920c4010bd243010bce4301, 0xba0c4010b20c4010aa0c4010a20c401, 0xb50c4010bccc4010b4cc4010ac8c401, 0xbcd04010b4d04010ac904010bd0c401, 0xbce44010aca24010bd104010b510401, 0xa24e50109a4e5010924e5010bd24401, 0xb44e5010ba4e5010b24e5010aa4e501, 0xbcce5010b4ce5010bc8e5010ac8e501, 0xb4525010ac525010bd0e5010b50e501, 0xbcd25010b4d25010bc925010ac92501, 0xaca25010a4a25010bd125010b512501, 0xbd245010bce45010b5225010b4e2501, 0xaa506010a25060109a5060109250601, 0xb4506010ac506010ba506010b250601, 0xbcd06010b4d06010bc906010ac90601, 0xb4526010ac526010bd106010b510601, 0xbcd26010b4d26010bc926010ac92601, 0xa4a260109ca26010bd126010b512601, 0xbce46010b5226010b4e26010aca2601, 0xa25070109a50701092507010bd24601, 0xb4507010ba507010b2507010aa50701, 0xb5107010b4d07010bc907010ac90701, 0xb5127010b4d27010bc927010ac92701, 0xb4e27010aca27010a4a270109ca2701, 0xac528010bd247010bce47010b522701, 0xac928010a49280109c928010b452801, 0xb5128010bcd28010b4d28010bc92801, 0xaca28010a4a280109ca28010bd12801, 0xbd248010bce48010b5228010b4e2801, 0xb4e29010aca29010a4a290109ca2901, 0x6a883110bd249010bce49010b522901, 0x62c83110828831107a8831107288311, 0x6a8a311082c8311072c831106ac8311, 0x62ca3110828a31107a8a3110728a311, 0x7b8a311082ca311072ca31106aca311, 0x6a8c41108b1631108bd431108354311, 0x72cc41106acc411062cc4110728c411, 0x7b94411083cc4110730c411082cc411, 0xbc1a4110bb584110bc1641108356411, 0xbb545110b3545110ab545110bc1e411, 0xbb945110b3945110ab9451107b94511, 0xb4145110ac145110abd4511083d4511, 0xbb165110731651106b165110bc14511, 0xac165110bb965110ab9651108356511, 0xabd85110bb985110bb585110bc16511, 0xbc1e5110bbdc5110bc1a5110bbd8511, 0xabd4611083d46110b39461108354611, 0xab9661109b56611083566110b414611, 0xa3d86110a3986110a35861109c16611, 0xbb544190ab5441909c1e6110abd8611, 0xabd4419083d44190b39441907b94419, 0x6b164190b4144190ac144190b3d4419, 0xab56419083564190ab1641907316419, 0xbc164190ac164190bb964190bb56419, 0x728e5190bc1e4190bbdc4190bbd8419, 0x82ce519072ce51906ace519062ce519, 0x834e51907b0e5190730e51906b0e519, 0x7b9451908354519083ce51907b8e519, 0xbb585190bb5651908356519083d4519, 0xab547190bc1e5190bbdc5190bbd8519, 0xabd47190b3947190ab9471907b94719, 0xab56719083567190ab167190ac14719, 0x6a906210bc1e7190a41e7190ac16719, 0x62d06210829062107a9062107290621, 0x6b10621082d0621072d062106ad0621, 0x7b906210835062107b1062107310621, 0x83d46210bb5462108354621083d0621, 0x731662106b166210bc146210b414621, 0xb356621083566210bb166210b316621, 0xb4166210bb966210b3966210bb56621, 0xb3d86210bb986210bb586210bc16621, 0xbbdc6210b3dc6210bc1a6210bbd8621, 0xabd482109bd48210ab548210bc1e621, 0x731682106b168210bc148210ac14821, 0xab968210ab56821083568210bb16821, 0x7b988210bb588210bc168210bb96821, 0xa41e8210bbdc8210bbd88210bb98821, 0x82927290729272906a927290bc1e821, 0x6b12729082d2729072d2729062d2729, 0x7b927290835272907b1272907312729, 0xb3d47290bb947290bb54729083d2729, 0xb3167290731672906b167290b414729, 0xbb967290b356729083567290bb16729, 0xbb587290b3587290bc167290b416729, 0xbbd87290bb987290b39872907b98729, 0xbbdc7290b3dc7290bc1a7290b41a729, 0xab949290bb549290ab549290bc1e729, 0x731692906b169290abd49290bb94929, 0xbb169290ab169290a31692909b16929, 0x9c169290bb969290ab5692908356929, 0xab589290a3589290bc169290ac16929, 0xbbd89290abd892907b989290bb58929, 0xa41e9290bbdc9290bc1a9290a41a929, 0x6ad2831062d2831072928310bc1e929, 0x731283106b12831082d2831072d2831, 0x7b92831093528310835283107b12831, 0x73168310b4148310b394831083d2831, 0xb41a83107b988310b39683108356831, 0xac149310abd49310ab549310b3dc831, 0xbb169310ab169310731693106b16931, 0xbb969310b3969310939693108356931, 0xb3589310bc169310b4169310ac16931, 0xb3d89310bb989310b39893107b98931, 0xb41e9310bc1a9310b41a9310bbd8931, 0x62d283908292839072928390bc1e931, 0x731283906b12839082d2839072d2839, 0x83d283907b928390835283907b12839, 0xac148390abd48390bb948390ab54839, 0x731683906b168390bc148390b414839, 0xab56839083568390bb168390ab16839, 0xb3588390bc168390bb968390b396839, 0xbc1a8390bbd88390bb9883907b98839, 0xac1e8390bbdc8390b3dc8390abdc839, 0x731693906b169390b4149390bc1e839, 0xb39893907b989390b35893908356939, 0x83d49410941e9390b3dc9390b3d8939, 0x93d894107b989410835694107316941, 0x5b182000531820004b1820003b182, 0x5b982000539820006b18200063182, 0x3aa020006d1820006c98200063982, 0x6aa0200062a020005aa020004aa02, 0x6d2020006ca0200063a020005ba02, 0x5b282000532820004b2820003b282, 0x5ba820004ba820006b28200063282, 0x6d3020006cb020006d28200063a82, 0x64b820005c382000543820004c382, 0x5990a0004990a0003990a00065382, 0x4210a0003a10a0006990a0006190a, 0x6a10a0006210a0005a10a0004a10a, 0x6390a0005b90a0005390a0004b90a, 0x5b18a0004b18a0006c10a0005c10a, 0x5b98a0004b98a0006b18a0006318a, 0x4ba0a0006498a0005c18a0006398a, 0x6ca0a0005c20a00063a0a0005ba0a, 0x6cb0a0006c30a0005c30a0006d20a, 0x5c38a0005438a0004c38a0006d30a, 0x6d40a0006cc0a0006538a00064b8a, 0x6c992000649920006c19200054192, 0x52a1200042a120006d19200065192, 0x5c2120006aa1200062a120005aa12, 0x6d212000652120006ca120006c212, 0x6ca9200064a920006c2920005c292, 0x543920004c3920006d29200065292, 0x6cc120006539200064b920005c392, 0x5439a0004c39a0006d31a0006d412, 0x6cc1a0006539a00064b9a0005c39a, 0x652a20006caa20006c2a20006d41a, 0x5c3a2000543a20004c3a20006d2a2, 0x6d4220006cc22000653a200064ba2, 0x6532a0006cb2a00064b2a0006c32a, 0x5c3aa000543aa0004c3aa0006d32a, 0x6d42a0006cc2a000653aa00064baa, 0xc000000040006d4320006cc32, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xb40000009c0000009400000084, 0xf4000000e4000000cc000000c4, 0x134000001240000011c00000114, 0x174000001640000014c0000013c, 0x1940000018c000001840000017c, 0x1bc000001b4000001ac000001a4, 0x1dc000001d4000001cc000001c4, 0x5640000055400000204000001f4, 0x59400000584000005740000056c, 0x5d4000005bc000005a40000059c, 0x604000005fc000005ec000005e4, 0x6740000066c0000062c0000061c, 0x8940000088c000007740000067c, 0x8d4000008bc000008a40000089c, 0x99c00000994000008fc000008ec, 0x9e4000009cc000009b4000009a4, 0xa2c00000a1c00000a14000009fc, 0xa5c00000a5400000a4400000a3c, 0xaac00000a8400000a7400000a6c, 0xadc00000ad400000ac400000ab4, 0xb0c00000b0400000af400000aec, 0xb4c00000b3c00000b3400000b24, 0xbcc00000bc400000bbc00000bb4, 0xc1c00000c0400000bec00000bd4, 0xccc00000c5c00000c4c00000c34, 0xcf400000cec00000ce400000cd4, 0xd2c00000d1400000d0c00000cfc, 0xd6c00000d6400000d5c00000d44, 0xddc00000dd400000d8400000d7c, 0xe0400000df400000dec00000de4, 0xe4c00000e3c00000e2400000e0c, 0xe7c00000e6c00000e6400000e5c, 0xef400000eec00000e9400000e84, 0xf1c00000f1400000f0400000efc, 0x101400000ffc00000ff400000f2c, 0x1054000010440000102c00001024, 0x11340000112c0000111400001104, 0x116c000011540000114c0000113c, 0x11b40000119c000011840000117c, 0x11dc000011d4000011cc000011c4, 0x166c000016640000154400001324, 0x1984000018740000177c00001774, 0x19bc000019a40000199c00001994, 0x1a1c00001a04000019f4000019d4, 0x1ccc00001cc400001ba400001a2c, 0x1ddc00001dcc00001dc4]
private def c_0_0 : List Nat := [0x4a823945a8c1c496000288512a287128a0013c278db5000980a2ab95745eada000350b616c9a7b66002952584cf6c6d92614c0998a2db10009b53707db64002795b09e13c6d88004da9bad807db60001332544aa99c495b0, 0x540f56f2b00009b53704f55e00123d18a3946936000608c15044f2598b2d582af28a9ac004ef48e91c0026a4d69b03ea6a000c0581303410c040052ab621f92c5b60009992c2d75ac69d2c000a549992c5b3b693cadaa8a, 0x2029a9772ef5c47001eadd5829f13e0004eca50779014f4bb9779c054aa0871a7e30cb216c0a12b05053e27c000b65651411445653f27e000278aaa514f4c0e8e000060108272de606000c208d2809e981000af15e67d57a, 0x28205c3f24949e3cc7a0155300540026209e0b134a4f28805c0027e4107856eac04f405d571c049c0501687e4c60500014149293c7a0141e4a580a0001c6a105d89049c13d2c9164e89c07824e000aed5e0174fc00123a94, 0x22a0540056baf95f6b6d6e48f3c278a6aaed5dd823054109ae8ea6c9e73d67c4f955eac18151c5283bc80a7a4f80a9532de07abfd802c63c2b016ea7e282051561c030eab80a8e350c2ec48a4d09e9688b2964de3c00a000, 0x51aa387124f492a51391e222a9708d20949cb4047ad25324612c8004dc9b43e8e2492abc8bad252e23d27000580b74a29891eaaacc390452e468001431e4a5c7a8001ea4053d04f00027961294180469250170002ea7d24a, 0x22a9e92e24e2349ac47ad852e4c14e9e12b2af957aa4056b8cc29c15040540025c4dc9b43ea4f492b654c9305360f8ac2bf55ea8c15ae430a7054126b0009b93687d1c492504a4e5a023d692992309380026a09c9b93687d, 0x11ca2d460bb4ce0014428917613c00508a194240b800ad69aabb56daf95babe81409c9b53707d02a9b130a60a3a99d331450280013504e4dc9b43ea479e13c6793029e73d67c4f902a05d46a8e1c49252784f5289c92c955, 0xa0699e82a6bac141ab1507ac605eb250dacb43e89567a275a6b5272608c1578aaf07a0500026a09c2e92aa72001586b026b0015ad35576aee91d2655fa0757682d0da0d41c0bdb009cc1182acc09f5e2bc82a5bc0f6bd28f, 0x28002b5a4749940e82d06a0ec1182a0809e99e86817598b2d3a08e5a869d6984f000a2d460bb4e8002b5b0460aabd0426a5e2bc01eafa5f678533800ad6052baa47adb5f2b757dadf5ceb8d72028002b5a6a48f5d80a24c, 0xae80a6a3d60ae14c69852ba5d4bc14800a654f6add7409b526b1581052a187790154e0a40024b4ba235430000520f16f8290014f6add7409a4505ca4b09a0000a55e4f80000a57b4ce0000a56c09e002b5b0102813d45272, 0xae80a677d6eafb45e95552ab5556acd56ab155c14800ab75d28bd270533be94d7da8953ea3548a954aaa6d4c052002ba517ab7542bfd44a8c0a6a4029001542add7405351eb0570aff4f29a53aa6d4e69bd380520029ed5b, 0x410b95478003820a973289000135352880000508a2670001352384f001406a882909a00277d17a554cc27a67ab95bebf27cae360135d72ac75ceb2029acb598148000280a414800ad15d277d7da55572af029ac20a400568, 0x5cba4002cc30cb4134050598001692690a2b30000ef202a9d658005101354787e060b7d642ba572980bd2ca000a216351c590002a8a47aba9f135db556158a7bac60013ca7acf356000175ae95d470152000054c1d83289, 0x5ec14580af85060000a00b60a00026aba5725e93007d0a095d7b2fb602be182000572ae8abb01000050062fb000ba81e82a5e0a91789845f400170aee5de701788003c4bfd801e15e0002952584d41041eae95d4000152e1, 0x4c33c400014a413c000014a3cc14002f05f8c10005514d56c82083d5f8b300004f09aa215302a51ea91652865964055d2b95dcbbcbd1c04c0a95662fa5062356500009abbd771c0574ae4bd2a54f098141b044ac38982a57, 0x51aa387152b000bc14d5270013de7ccf8a3a00280d17a554cea8db59e73e67acf8a3800280a8a4d427c1ea55a24001662496093c686a8a13f43c0028b51838a86800aa29a98203d48f54eaa2c6a514a536305a3f3c290956, 0xa600015a2a75a4405502a122d4c00001422840553d2f000235811844c09e8a31460005054adb3a5600293cf82ad3e40052753f4ae7d52e4d54068bd2aa67546dacf39f33d67c4f80000f44fa50a5c00293a484e20f5280e3, 0x513529f4d947a8fd20a433e536a6eb6496d24a6028d6d0bdd30a694c0005314f4b0563a0907d4c96eac938262172534000284ac27da64000481434fb4c400247a605e8a1ab65a0abe98000a5ea85502b4a60458a22b6, 0x1a959438000289a94fa6ca3d47e905219f34ad49d30a745ec7b2604961fa980004a29ea9787e060a8150d3a5bc04e9d0000289a92384e0a6c1d830130260012c2474994a294d2f540a85431304b76d0a325c526a502153a, 0x4d00003f29f9f54713529252a2393c82e054a953c2e60a40312b851080be006000028030512f80180003f17a5821382930760cb995282a4f2a1d34d3a284a49342c707f4e8002694ae69c5da6850a0b29d0000281f416a87, 0xa433e698261572ae8bd2600fca188a1014d09596080c3500300007e09c14983b065cca94152794ac958002874ae2ed2b2850589580007e2f4a7e7d51c4d54e8065b311c9e4172a54f09a02807d5a09a4d3a680009a12b090, 0xb6b3ea8eab00193d27b00c0000514fcfaa396d68eab04d89aa8f51fa414867c80c4aebf57f301a56b0549a68540a85430134da9b81f00c0014bc7b268000050468b913cb092b800028a7e7d51c4d56d68eab04d947a8fd20, 0x5689fc092d0000b1c481a7a60abd7badb2aa61e98a7d54a0485ea7f5ee0016914056c9f40953000013829d1ea4000183b0622d478001402aaa527b000582b78c2a95b673d000014a7cb9800014a6ea1c00014a8c9a40029f, 0x5a00000a29f9f5471352a05436d406519a313caa2d46a915252ba4ba416c924a5b4dc9b69ad36a6f4e29cd3ba794fa9fd40a833e68f0ba4a092a95af707cb24d38915a0abd7cadc2aa6213f8122889f55280b01600168140, 0xa576cc471854f2bdc002a75be55568000028a7e7d51c0194668c5b59e5516a3548a933d92ba4b542a829ad36a6f4e29cd3ba794f93553fa815067cd204da9bad925b49202d04ad0a562492800b0009ea9a2a5382bb176807, 0x9f547006519a313caa2a69a915252ba6aa6b4d943d38a734ee9e2e6a7f502a0cf99e802c77a514ceb417ba9320ebb1769c05f213936a6e00ebdc0025160ec1957a080fcb7552a49a634c963af9000a7e7d51c4d54fea0541, 0x14002d902e4d40a9390525ca0300024c280b793951e1809e545a8c28eb5d6b00a0140014fcfaa389aada80ca334d6a2d18a6c9a679287a914e2a4d394af4ee9e2e6a7f502a0cf99e802c77a515ee96ed907e0160014fdb5, 0x55d4c00003f2b098a7a0002283bd762ed502944e00e3500be4005b20fc9a81502e018bad60914540a852e98b5dcbbc81af700005280a4c48e451659140013ea8e5b20fc931350ef540a8525a5d0140a8062c1316bb977903, 0x821f8052515eeb797ca720a4a8150a5da3c3013ca8b518a069852b5634c54a800576af0bd531000a4e982a5a634c0005315c60fcf0a625c804816a63a620008182c5c8988200124c74c4004f458eb8c479035aeb24c2159, 0x9f5472d907e498be52e9a8496a85502de4e414a8f0c04f2a2d462810154c16ead301400169ac7140b25721885a6000d3987592b8c502d30013ea8e24c01450169ad434e0280052707b4dc0029f9f547005a4c4b6a494adb2, 0x5bc9ca8f209a4095536a6e1c62496a294a4ea956e95ba69480002f707cb2572188a4e00163ae330ebdc001403089e96a000016a7e7d51c4d549e9b89f4aaa040024b4ba24c4980052a02d4fcfaa389aad95375ee02805000, 0x172002955514ae24c0001417204c0028d51c3880580053f3ea8e00ba0693282d06a0ea54052494b14208a2a054224d40d20a1a38c4929358204d390be4da9ba8f5309ec9ea9a1c154a028002fd5fc0fa9800022824d2626a, 0x53f6d5242de4f2b80274f7a3cac150268a5ea4cbdd2b5709680000a4e202d45013584291492fe5fa38d2429f1c424537ad217ab74c484ea3ca852d53049a55d44a795c09a165a9356f4ad26800582b78c49890009b537530, 0x4e202c09a9fb6a920525b1a593ca96d2813d4a56fac2202a8150d1e09cb056f18b1480000528a4e202c09a9fb6a92046a57584bf57f0a45242e526a704b40a93b28f09cb04c4d2b5d6c067bab01480000527101638d45013, 0x240012bcef6049a27b2bc576920092755322440900052e9cc482480014fea0189000052870a400005288893000a7c0528a4909c6da80b02624c524f89f34ded8db211a95d6155d2b89f298a6b4c0ac2b14f70140000528a, 0x27e894efa1f6c52824a2ac04935517a66c09342865280f01e000a8202a8b5b19df4868acf0a2824c52017312b9a9e012a2f40a82507a0c048005b19df6c92da490254669ad3ba314da9ca87a70048004efa3e04982a6c, 0xb6451a8ecfb9f89be7b0f14f53f67f0f09fe942802da5c22e8e0aa64e00027b248578aec78a75532244788004ceb2d378004b44095226b000bb17682b4b40012e24ab6623926800a1f44814a6a07b6c41e5b24ae9240583c, 0x4d53bd7814650c9c5339014deae95c97a4c0ba52b2a628c00277a864a299c8095c5be9c4004ef0fc108a329458499ca3000a1e95c14a6a078bc14900a4da9bad924901693535a704c23c0092700013bedaab04ae02d26829, 0x5fec0005d41a843c2a184e502a527b1a85129fd3a9572069f54b09028c00048afb5a2a240000b9de99c77a7c2ae9fd5b2fb5020015a27d1789f0004ef50c94477a760000f17827154c924292710009e55304e17cbd138800, 0x529a8a35b1b6c962792705d34a0d45294ba99e97901584278ae2ba572a98bd2560520016bad634e9c00050f0529aa7783c5e0a48052574e051a8cd355494629b02a50ebb176d383814e56ed3ba78b9aa02714ec1f821249, 0x4baa50212b7000b456798653e000281174bca54001180a297d44800600bfd782fc350a0562a8100051ca0d314fcae14080028c61046a7a4e2000a017ba2e931302860fc51800267a5e4056f95c0780001e2f052543e77db5, 0xb636c8c230211a9813d17b4e20002784d5100a67883c07abe978271b6c9612589e026a057aa7009cb0144a955d0bad38800582b3d4fad156eb9d519425d45195e1565a54053502a548611782f15d60014308d0609e969000, 0x7abc17d2ed5d87016ed19a305017e02950c2343f0425fec013f0f05033bc8ba739ee2f13fa7549e3ce7c0005fec00504f7000a215084e412c1a7780059ea7cc3118530a840000a540a84982a000013681d055f600026a71, 0x9ea217d03d5e1466842ec5db462839c02814196eafb0522367c2514ce4c4212f509ca9940cef41045d68a9630cbd40004d09ea228cd18a1141e832fb07abc17d2ed5d87016ea869f01095304e412bd67c00009e135442a0, 0x9f05ec1e2860fd3bd302d058d3bc0004d09ea20bd8efa50ae294901078b794982a28e505772ef5b0b64c303c00013427aa79dea1928cf8a5f4628ccf8000a2027a6f5480a97cac64af3e0000305bc109612715eb3bc0004d, 0x5f2a90154f8000134278f65149317dd06a0f4208a2ca54e5012e87e4a943677ab71ec001442de5820a9772ef9de23a778005b0b64c34ef0006112eab7060b79650005943d87b0009f13bcbd8f65403c15c2c69ec3d80004d, 0x5f80016f26a07abc17e2a60845712589e14b3e545a8c4a8a25744fa4f14c54d1415a223d4b2cf22ea68000f01e8a694d00005a4152fcfa00143471cf9000b796098b58800026a58598b117eafe35078561ac300013d4426f, 0x780f00004f09aa22810f6b6b3ca94529a594b6db24b4ba2796fac45f49c553504000135440f64b16d9264f84bab0d682c4a24be820aa65f89c16029252aa25742eba040014404db6c9757d2a64b0105409a85aab014929a, 0x13c26a880789bc80aba572b7cbd2604ac2797eafe6029580004d09e9317dcf822941adb507a10a0c0028807abc17a0f6000a202784d1ed6da96502b6b4b679528a5341080adf13c0f1532ea054a3d4183c00013e97a68, 0x51e95a9aaa4550bb176ae0a6d3c8779c050e95d592a55bb4e128d390fd4ee9e2e6a81412870bb4ff43caca56000a393fd42a86028988f353b43c0028d4fb50aa180a2623c94dd0e0014c8ac1e14929f4988bb53a9fc79d04, 0x13427a88b6a0f02730760c82147ac69e4b2c77a76a6aa91762ed5641fa9b1c050ea956ed38a094e69dd3c5cd502870bb4ff43cacaa800013427d28a534bd3417b526ae0a394159c9a00004d09ea22da83c09cc1d83208, 0xa1e001621845eb4380014028cb815d2b92f54100004d4c0b800004d4b0b2c000139f2aa15c00009a9515400009e99d4180009e99d2b268000a201e04e60ec19040f65069592b00051013c1e04eb6a959342c69e4aa12ba56, 0x9a9b69600009a9ba95800172c1294d12a540005ccf1a52000268b917200026d1ca4095c5cd280013c52bd200014052adb21c69528e00009b6ca8b800510a914002a5d8bb4e0280000a0d5c24ba1e14e888005974128727a, 0x11b4d963287a714e69dd3c5cd50299d374da9b92d26b3169729d0005100f02753700150d83b0656550946a8e1774cc002a0a2f4a29552da609ea990005973da97ae02f74c00004d4c34bc0052ba586112d26b31697296800, 0xa7c00026a884b16d81eaf05f43d97e270524a5544ae75d0a7d6b80009a04d452584123000628b5189e56b9a828eb34a0d3156251c002d75ac23d6b800540b2e9953aa234f40004f510134c2519a6aa9284518a0e502832fb, 0xa840014402a0540002680c0180028450aa1400027d07a8200027d06a8000026a4c5ae00026a88b6c961258139f251d6bade5820a8171a8544b953c2d52834f94953f410ad57c15928e00159af62b14fc00295512acd5a97a, 0x5d40016bafba815054550a22942525a5db62b2d7500c0541f5622c1a8497d29a655debb8d409430ca2d4803f140b01492f8230a400004d4ca9940004d4a694c002d75f7502a0914a12976d8acb5d40a83eac44bebbd77103, 0x9ea51612674ce0029ed170fc92c09a8a9f2a00c250b28ea41752fc588a0420a70581508001a84d0b795350a082a054d2810001356029258aa694d0000a4b7820d0a54cbf13829252aa2575ae85f80014403da1400026a72, 0x5ae9d0aa8944c750d382d652650808ac05560b0c32a55c85640880009e044088005634c6a1800510a3d6100009aa8133adfa756c6db2580794dd610525bab00c5258000b094f51e4bc0fd4e2c20007842029c4bf47961000, 0x5ec240002c159e28c482c0120002d907ea84974d42c0082b797b02e07ea94ac2b34c45ec1f800582b3c20ac05ba61c172e7a840028b8520a2be16b000a7b45c3f24b5401f52fd420794dd2c307a74149613065869947b09e, 0x2294052603f4a8241458e34e62856025b1464c160ade5ec998f0a9453a5548327d54a3c848000a029512609250a999330003085004a27a50a00071892582b3c51add30eb9d429c11420007128c12024000090124b00518a1, 0x54f4e9312704c84516a81903200026a644c80028b8415c8419342a00fc97925a5d18051d3c9404c54c48a00f206a740780009e03c0780008256171914000a2027106000bfa8ba680fc92e7ca804bab04482f81289d050800, 0xa2451292660001341fa52001406d928a4e41497a1140001352901900145d3407e4973e43ead75141056b0a120c0317202d4f0b9407b0660e06407800a2e1054500c5c8bf9342a00fc97925a5d5ae4593a29e52225060155, 0x5aeb756002e05a998d42705c89dca050a05803c002f0229406d907e48e9a974a4c5f2974d4270a0741683507a1061125add07e9c93a0a55fec00abaac4c40b0160005a2ba0c4272000389545174d00b816ae45b9429780bb, 0x221057e2c005a0029ed170fc92c078135153e54018428eba962011082bf140ac04e003c002885f40440053da2e1f808a5e496a801e5374b0c1e9d51e0a4c1961a5f13c03d3a040128b013800f00003e8ba680fc9743e819, 0xfcaa27ca654cc001442560781392451e4eaa6448a65000bf57f1e14c80028887e49604e7ca8051403ca3aea05a6a14089405404545a8c5debb8ab82d00142d482644bc23c81a65522100502c0524bd88b9570001f9382c1, 0x4929216b00009b4616a80009b4d56180009f46548800b636d816a684ba03c4f000b636d93424b4bab0c16a905beb5c4f02d000b416326a5200016bd2a4d49a80053760ec19040f64d09916026601eb0d539404d40013425d, 0x4eec056482f000510c42ba4ee3d048a494ee001762ed3800bc0028809e0f02730760c821602ddb6a959500f651eb1a792d09ec95d4302f314ac96b26549e9248d0f55269f47a0bb55a9d408010000821602dd310a6482916, 0xa5a14e872600003be7b0ef00013c778ef00013d4384e0014a009a57a400413202f000a212b03c09cc1d832081eca3d6eac00200bc0800005f6d93825d3500bc0004f09aa2017a6c540a198287ea3e982da4f0526bde908f0, 0x28a971760001e05592e2c5282b98002883126240004f5ccb580004da76a3c002904f4a0e7b2870009ded8db64d09452c0134ee0013388d4a29e9302684e062c83a5c4ee00134101a594ad2d27000013c8090100099d50258, 0xa58bd95983e2f4be13f8bd4923c88c27352ea6447afc000b0695d2c1e05152daf75ec0f97c29d230be40052ba588208baf85360f97b80060cc1d57aed00013557aaf0001340a815000108f115ca2e93e98aec2b8001730f0, 0x5f200005aa049a3c4780f1000be52780b1734c160d2ba589404908e4b6b616cafc5ecacc1f1425f09fc5eafd0002f08ba735f80005cd305414c57cafc410ad4bd27d1789248b8f352e9d54c88f5f2001500b9a614c57cd2b, 0x4f499cf152ba58a813fa75260a5d5183e5b60ad741c102cb6568985282aa40b000284aec781564b8b140b0160014ae962bf5b850815aa35460005e9184eabf40052ba58b2c5caf949eb817e8f14b6bf17b03e5f02f48c275, 0xa609e9339e25400595325003070562ae111c4092e016000a22970180014c1339e2540b980b53102c002982a04ce789732bc0169ea95d2c596b800b0e24e69f498299284af96c2cf4fc2396e24a0569ad421c1030aa40b000, 0x5f33c4f1029a6005927d315d8244712b522e3cc1f09100099cf12a01c4b9959ab52f4388002a01eaacca28f04b8388002af230acc1f0f21220014ba734eaa644783e000be57e2fd02c058000164904c13aa991220580000b, 0x574ae4bd1460000457aa7154ca10000294b6b79608304906a13d2c64ce5552400009b6d124000596a296bafb55150286d41a102e5652b79de3880004d4996d83f2d44a93e45c800596a8048d2d4f54c05ccf112200150267, 0x2b645c0028357092d65a091222f287ab75bcbd81827a22f3d97017b574accbd0bc000b197f2e06025ec8b800496b2d040e249045d398bc49e5195ba975bc0a8182ee5de9e8c317b532ad4798bc000aa127a845bcb48a0146, 0x490001419861e8920005b630c14d6f2b75ea9c4c300009a5ec09a7aa629b53725c494968a0945308b616ca940125196f09f3c4b14c30004122e966946000a354700901200133a8349614d5bade0540c1772ef4f470152add, 0x22f4a69827a490b79609c154ab7447d3f55ebe15a95928a00298aa028a5047825b5b0b6538a9d1e64c13fa7311e23c001e12b2a6d3f8f211e9f538800570a0c5e117a534c13d267496b2c149e25bab00e0aa649093d700f1, 0x22f4a69827aa574b125aa03c25653f8a25329708aae5204b8d5680700e0015c0bc22e94141d29a609ea95d2c49692047284504b8d568075320014400700e00047185504a1000145570b2d6c2d90136cca3248000ae1418bc, 0x5600141aa01e0618c3000506ae05e117a534c298aa05ba01c7808f52601c000bc5ba5155c117506a8128007532a6d49a4854623805807000921422a3000454812e553600295d2c5c80ad71aab2b0a64000bc5ba5155c283, 0x2b8a9a978155da3d45e2dd1ea00133aa849e3d47a800178a0d5c24ba6201cc30293c4b007aaab20861d4b8f5000ae1418bc22f4a69827aa574b125d3100e704c3250056b029391a12492403800a574b14c9e12b2b8d5682b, 0x1e0b0015a97000248472cd49c002d8d28a2e8257c986000929280f02b8002d8d28a2f4aa9827a308a814528d51c02c8ba4f49201d7681522b4bd2e11a11e45c0004d49c45c005175516da9652b4b461133d2a4e14c1501e2, 0x2e88aa4a508002d8d32a2e921422480009292e284532002d8d28a5545e9827a496238058f5382a1142000b6d4b295a5a3089c28ba4f1eab788ba971ea0028bd2aa616c69452ba58a829895c174bb4c30075509392e534, 0x4f85095b27f17a2f400277540a6d51aa9a66a6c0007e0a7444a2aa9000a2181aa3000a829652b4909ad4d800b634a295517a609ea992675409292e2994916cd6c2d95da96c04a84122b00f12de382a9447a71a7ebe157a48, 0x2f40215b29d230020002880100200009e522b5684541a80bec17a7658ca1c77ac3a6c13a9c53951f4f16b189536a0d342ed4e041d2525c316a90c2ad85b20245d5173822f6d9a5b4ee78938af855ead17b15828400127aa5, 0xa22908bd00013e8f84e0001353600900027948ac3548b5684541a80bec17d364ec13a9c2c61de9dd43d3951f4f16b189536a0d34270a594ae8baed20e7052525c316616d9ad85b296c048bd1745096eac513ebdd5a2f6, 0x4b83c08102b00e002d8d28a2f4aa9827a308b044808f55ebe15a9591200028bdb1a5024533d2a5bca98f10295803d078ae00520016ba5d5524608c000a5545e982a04cf4bd7053100e78976118000a2292907000a22910ef, 0xb634a28bd2aa609e8c20075da2e96088e5f223d5280700145ed8d28a554c13d1845f2b06d9a5b5414c67ecfc9f646847d1d1214bd5802b11e00027db5056002d8d28a2f4aa9827a308a80c32a55bb4c403aa81202e972a4e, 0xa514aa8bd304f492d338910243d4e09025baa08f10070240028bdb1a502455052ca569ae955304f499c0582938201d6e9e20240028bd2aa616c6942a000e23d252502b804a98aa5122464038005100480900009a95447800, 0xa1a9907ea0824400517a5eb80bd8900000201484e0000248080f4bb6da952c64d4b282982900040407a5db6ca816b80960a13a780bd1df48e9210723004a9bacea4c024002a0a649217681222a048002a0a594ad35db1, 0x5404182900c1803d93cd431e0a4cd414159a3d0000e20a6388000e20fc388000911de3bc0000817a3bc0004f4de2f400090122244000080122440002d5ae0bd3d0904d0a184887e55299c5e8101200015395b5c0b41630bd, 0x3505054953e23200015b029e44600007e0220b850a785ba100aca63142002950905209e95c07e5989753210720e00153a7a02641c838009f34052a51c5bc148602dd580a2d461a85a641c00283a654443f2865ae5014524b, 0xa905ea4ba393e554052a0497420ac4582b7977aee350250a082e516a313c157a7e5002800e4c4ad4bd00e00092e8e4f95501492e919588046852e1314a4944cfa5d04640024ba393e5540524babbd772f13814493c2c1, 0x5d4aa029011a1410578ae1314a4944cfa5d0148002a417a92e7caa84bab1160ade5debb9551a812850145a8c2ae148002a417a92e8e4f955014a8125d232104072c15bc51c4a14105c50145a8c4f14fc280bb4c4ad4bd00e, 0x1c1400007e4973e56ba8a01e0a80882e142bbd7727801c14a7a2f64101417c25e08040d2f80e00092e7caa84bab06d9894524a2d46295512bd97c0a00a4001520bd4ba4600700e0000382900e000a89520bd4ba92e8e4f9, 0x8010005aa8eb62230907b1a466c1d84b5961ac390700162ac591900163ad546120e002c1583b082500004e0a4148000ef1221482900013d3d82900009c148270001de14029000120a4016d2a58c38925a5d5705007a107, 0xb0a55c0015700b6780280023401402800235674ab800009666cd5a02344680011ab124680011ab3e4680010723450a3d11a0008c50b49a2840010520f9152411491a00087d1dc9097685883800b54012d58040016a883d82, 0x235684df00000875cdc800008734d900020203d2edb62fa62cc58002b06c0c498a3160008080f4bb6d8ac95b74a6280004f1f0624000043726140000436460c0004f2b656c0000420056c000043065640000437c56000005, 0x2b262a11a0a4940000a1ef3de0000a0043d87b000582306250aba0f8a67d5240000287d4fa80030a60e2a20f00013d0520a0000508520a00056cac9583703ecc03aa3ae000278fb1f6000021542a8002734e79d090ce6800, 0xa228a26f0016c699528540a108ba594b200026a594b200183b0659c64257cb03d49b0001ef3f70cd350000287ecfd800b04920f61ef7ec9200010101e976db1d7316562c118a414920f61ef4949540010101e976db158, 0x4cea80148094d8a8e8bd28024965452fb551502a081714824d37a70a2c4c526a5b02cb00f12de00e705358000143c2d8d2ca5745e952ed02457135ad022aa29542a638240803d12146b8498800014a809880a000a228aa70, 0x5b5401388004b2630c600023520641483428964004af9607a89880020203d2edb64cea8014809a2f4a1768124b2a297daa8a815040b8a41269bd385162629352d8165807896f007382048004348667d53600020203d2edb6, 0x13aa1d4128351e7960c1c8000a0941a1451e000e6aa023ae61cd12b42b3a675284486a1c0011a8f8a1000215504a0d0a21500046a42a8300046a422820009648e91d000a293e2574f80014728d1769f0004fd9fd3fd3b000, 0xb0460c4a1573726c8c298b88071ce695820203d339ca934024a51542b6976db1592aaa80eb9d54aa9210526a4d69b0f6012a6eadc3f30760cb3959208262630e42715e89d93e0809f93ee8eab0056aa1332749f2939b2293, 0x7355028751ea455212b75aa1c0029b53aa8952000474a8a692a20008e91ccd35440008d46853a00118a844893a6752435360008d47d522000d91838929b000582306250ab8293726c8c298b88071cdf1c8b4472000029, 0xb04721362a73046f5553ad390000278fe554000ac02920203d33d82306250ab9b9364614c5c403952680494a2a856d2edb62b2554e69beb4475d2a9d54909a80926ba6e0c15bb0760cb39591314f863143a932822393caa7, 0xb38770dea6c3900008d59b56600153ab09348a55129d560001539d9374728d844056000002d8554e25156ca151e83557aa70012b65721d55e0008d47155a001214dd9bc9055380012855c149b930a56c8080f4bb6d8ac958, 0x3fe0009eab9574001e6c382a8ae400395568ad6061fe56c0000a0043fc7f80043881a5655a80009ead15a0000284495a0007baf4cb0a6c00062c4a15730b608c195820203d338293646e6201ca934722482b045285559c7a, 0x8025520338f414af80002920203d33d82576af0e52163d301a5d9b23df0d55e0000287a4f48005760a48080f4ceaf2481ce5780001490101e99e1a9ef920a9cdd1d9892af00002920203d33aa73747fcecc375760000a1ff, 0x574000ac1e9414629618005785509fc0671e8295f0000084fc9f80009eaf15e0000083b95e00020203d2edb60124f4c798205299ec12ba2b0564ad983578af95fc23574000f320a572560c52bf000050f31e6000554e5216, 0x29a9b09dab631e6290524a586f14f62c400013c72ac300040407a5db6c63d0b2ba494805250000288050080020203d2edb60124f4c79824ce0a4aad82574770e3abe79a560ac9838f50050aac380c6c9584bb3def2a01935, 0x56c63d62aba3cd018a51ca7ed26965aa253ab14002293b26e8ffc8a3d2728d84315960004a15730b608ff1ec86e83cf32c5000010b8170000720c58942ae616c11832b640407a5db6c564ac2670520250b1dc37b240ecc49, 0x30a561659ff53b0c5511e9934b480015b20203d2edb62b2560c12aa75ab40001c82b640407a5db6c56562982554e5562800b04024149585892ecc190101e99e3d2155605344a1573b2720c59852b6976db1592aa9b0b813b, 0xa75512c5000010b2965000720c58942ae616c11832b640407a5db6c564ac02901299caaac48f52ed0a9d9560535629c72a6b41361705a4b4d5a1e675b0c4c79fe80cb10003ca8027b16980020203d3382912855cec98b, 0x5a0720c58942ae614ada5db6c5640495538e54e201517ba595692d63fc7b1ffa0f3ccb6c002d6802b580025db6cad0f33ad80c63d6b000b0460cc590101e99c149ce12855cc2c402b0976db1ef8607a64d2c53ae745352d2, 0x5a0b6ce40942ae614c5adc2a29b17513d31e594ac47a42a56cac9555a4e3d6b20a3d90c1690005d4bb55a2ea0003989ab925da000278e61cc0021aab53d8ba8001ce3691256e000052562c110101e99d621ce3071e90aab0, 0x12b10e72d042c770deadc2a29b17518f494628ff20a586f18c5000b0440407a67052b10e71c8316250ab9853065612edb60131e9682155b6b70a8a6c5d463d691ca93495562ad000040407a5db6c026c11834ce0a5621ce, 0x5649f0a0a935a492098a6b318a1d240002cab41e92d2000af0a80e8270b11680002a84fdc9ac400013c740e800050447279282000c2c4020203d2edb605275ce8c3f494000e418b12855cc2d823065608080f4bb6d933829]
private def c_0_1 : List Nat := [0x30a62ce418a37d688eba484aa7292514d4d64cd61b8f314001e93d32d69ac0049a9208a52a80020203d2edb6b04628df5a23ae734c59832b6564ac02901299caa8942ae7392514a3952692a9d54d404a9b83056ec1d832ce, 0x1542a80004f2444880004f222444000142224440004f1fa3f40004f24e49c0000424e49c0004f1d43a8005a996475c00259b507200011a009686365a3b4f692d35a53160008080f4bb6d933829012250abd822b0564ad983, 0xb6c4ccaaaa0332e38751271fa4449138f7930c49f9ec3d2f2c095370780c15bb0760cb395927c10c505b6a931543c13a0ad7b611d1924a5222a8002685409206111d61092800259184308002880aa920002590aa15400014, 0xb6d0b2dc000b59422db00091274cea486b580004f21e43c0001421e43c0004f240480000042404800004f50ea1c0001400844d4380039b608c59c820203d3382939c6280494a36510cea9d79145404a1573a253561a5d, 0x9774dd592a056eb392edb660ec193e1415263c13ca080fc0f1e49622ba20d542669f296dbc8bb15afa1ef24210600079a751769f5398f2176000799304fe9cc5d8f300095c41b791060012c95d2ba000e68da9d33a921aea, 0xa6eac9502b759c976db30760c9f0a0a931e09e50407e078f2543bcb12855ec1083108db9b68871102c93348c7c296c9812f8306380025931c4c00008415b2ca460f21e62100048991e8a87980099b3324b22743d25479000, 0x2644c8002154af1a93a800b5a8512b80054e6391d8000088ecc70009147a69bab2540add6725db6cc1d8327c282a4c78279078f2543bcb39b1990aadc508ba8c70018030b49f001000b395913e27c0000a001002002452dc, 0x3406800048a052024a52c320203d2edb626662933955540250abd8271ea1d5e12024f019e5b8e3d243cfa93b332049e4ba6a6e0c15bb0760cb395927c282a4c00a3b976b6d0aa8f4ea474fe39796d1ac991e47d200400259, 0x125296190101e976db13331499c4a157b04738d914d886744ea9501540047e98171c004000290125296190101e976db13312855ec1001340651c70ea222489e4ba62180040004f218430000142184300000432865000004, 0x4f8505498f04f21f81e1cd12855ec1282506a3d489e55b84ac6d083108db9b28879f2aa0418004bb6d84a157b043a89391171ef24ca10c74c2a8000290125296190101e976db13312855c00c3f3a31007e98171c00400029, 0x96505867000736db2a06dc21d544f96f03384c27d5b419c1231f7ba16076b650b000144024048001440670ce00026a7d4fa0008d31a4fa001342a00d234492b083f8001440690d2001e4d37564a815bace4bb6d983b06, 0x254dc182b760ec19672b24f8505498583eb0adfca3b976b6d0aa8f4af1cc8ea0072f1d2601323c8f9c00800a6eac9502b759c976db30760c9f0a0a931e09e43f03c74ce844a15779220d2411d1847f02c0ad10922433858, 0x3e07c002880700e000130106e5dea20e1080012ca101060009d9817a6160001cdb0462ce410101e976db02901299caaaa012855c99ac3294004dc0fb3006d5c6ba13a2542201ce364534eb8aa71c6809db8f50e482031e9, 0xe80013cab75272295024823a308fe0840490504c0800cedb1b4c891922100048c1e51141c0d7612260002880e00e0000c24907341c24a63825c670983189f56d48c04821c66b7d0480012c97c10e0001c01f5b40e000288, 0x5227956e12b1b41d25da3b8ccff8fa8980e6255e20aa5b4390980f7804260002593883dc00283505336662111c80012c8f71540012c8e412a001853240fe1cdc4c4512a2a1b48730009643f87f00006819c2f13000144074, 0x526210780840000100a2051ee0008080f4bb6dac119405299ce70942ae024a68014d66e2451ca39a62ce41d77a65ac751702a26007d858364628aaaa08647a4095370780c15bb0760cb395927c282a4c78279108a0941a8f, 0x4820c120008cd2690717c000f161814d1300001490101e99ec11ce12855c0494d0029acdc48a394734c59c83aef4c751702a2976db1801f66c8c51555406504c2877548ec7bcbb024b6e9b83056ea3d83b0659cac93e141, 0x2d63a8a8a5db6c6007d8583645555038e108e9886120130ed8f48127f34dc1e03056e7d583b0659caca13a7c4765063329342a3c1422795d409141283522390f292b0e84703981a0670b8120004b24708e0004f25f08ebd4, 0x520244a157b04738d914d0486e8dac907a4728a8443048002c1009052534d910101e99ce7001314250aba6b7a66e0a8c8a394091054328627f81200005240407a67b047384a15701253400a6b371228e51cd316720ebbd3, 0xb043f4dd1b55a4f48a816b87e72a480739349a809537060add83b0659cac93e1415263c13c91c4144c5d18806d8da4e23d97a83246480039a19d0ba91388000423f3238000ff1f58aa2100000443e1cc0000131440407a67, 0x3006d5c84403a28140048a9341cd0000020203d2edb64ce0a4049d5370f58741387207900002400240407a670520244a157b0432535bd3370546201ca915268398c90000248080f4bb6d84a1570021601218a05299caaaa0, 0x12855d00229920738399b83aa976db0092184807343374a7d4d03a31d43f5e48c9000976db2bc27ee941200031440407a5db6c99c1480912855ec1001048324b28e626a791001ca40af5a1f9500020008080f4bb6d8148fb, 0x60eadc1e0734bb6d93e90f3eae6cccba384049c98ba5068c78314484741b05937049422d47aea8c8188004ed9dc9157500006806d6d034000a200d81b000a201a034000f2e199ec4fa0007413873687c0058220203d33829, 0x8663a1d983463e1b22449915a4b9b74ed9dc222704df47a0040010f3eaecde483463e11e2449915a4b9b74ed9dc222704df47a9280058212855d002299201cc1225db6c87c31062000e32c120012855d14c904d54dd67306, 0x300e983600009e3e81a00031440407a5db6c0a404a672aaa804a157b04004d817d312801149d5371240399ce4d404a9b83c060add83b0659cac93e1415263c13c824192188ca13574aa1c93c237464c49d981332711253cb, 0x5ea000021de3bc000423c68625453e80020203d2edb62fa02499d823680d0bf86c31499c148942aeb2e481313947a4423c6862545250003023f5d39310006e4e8c431f40004a157b048024822915a0008080f4bb6d8dc0fb, 0x2fe1b0e698b3906284a1579212ec98adb42aa3d2bc734904746127d5eb10cea9503aef58fe1707ae19d0f0a85eeda9b5ca319a2a0002154831d2602144251aa4422c5ee0008080f4bb6d8bf8344ce0a4049de2a86ca331e4, 0x5263c01e25db6cf595e13f2cabd54892b464eb5eb99b27c7a1d33fc21e7b21593e0009e50724823a309eb9fc5ea0008080f4ba005250120600a404a672ab4dd592a056eb3adb30760c9f0a0a931e09e41e17d267608da034, 0x332e992500020203d2edb659414c9f00005240407a5db6c00525012a6ec1d8327c0605f404933b046d01a17f0d86293395512855c5423b3748a52aa7d8cc8556e13e1d04e1d30a8001198e698b39075e9bab2540add67141, 0x5263c13c9fc476976db13f340f85d387c24e4897e3a61c2219aa2fc000c4d858955f8000e6d82316720ebb9e4bb6d9500942af1990aadc508929c79a0738489d319b7524ae74cea486bd40025db6c87d43abc24eff9ce10f, 0x3140a404a672aa0c15193e60ec19672b24f8bd57a800540adca0a931e09e6c126773c729c61b24bb6d90f9cd316720aa8942af10cea9d75ea8ee5dadb42aa3d2411d184bf1c7a8757849de5b9c21e665d32f5000a815b941, 0x2af608009b40685fc360ad3946c07d0a8262829618844fb014c0801001608009b406840407a5db6c5fc3618a4ce0a44a15773c728d838c36510ce8af5024b2cf49311090c498800b04004da10101e0d12edb62fee78d806c, 0xb04210a14bb45299cec8ad394976db155150b0dc624a364e3e219a03a4e7088922862e98f319a8182a00026715a7292edb62aa250abd824fa8290fb8c494f58d938f27e2a00000420e2100018a20203d2edb64ce0a404894, 0x42a40407a67262ac0a6acb3742b4d818a4bb6d8360a84d64cc36000052250ab90101e99ec100110850a5dacb3742b4d81ca314976db0092aa0d0bf86c1504ccc7a7d75279883c293d90061693f262000278ec20e0004a157, 0x20203d33931560534d92cb3b26e8569b0394976db1550d8430900a8494b0cb0b8f7f8680f338e8624443600020203d2edb6012250ab8587a6f147520a71c9280013331ef16149e6150002c1009052250ab80110850a5dc7a, 0x2af6082c3d34943a8f638e8648292500020203d2edb6b041b0ca009052250ab80110850a5dc7a42a99c98ab029a6c965a293742b4d81ca3144ccc7a6b1f6601d52878650b4f30a80016080482912855c008842852ee3d215, 0x2af100a88fa4d86d8988001fa604dab8e1f42a0000942af608008842851e90a98a20203d2edb60520253395515b2ece51b0374765659315606c8a686c3282a1252c32c2e3d43abc865004f306c0006288080f4bb6d804894, 0x20203d338290d8738da0942ae0044218a4bb6d8049651cc4d4f249a3948161fbd62a03e80058220203d338290d8738da18a4bb6d8048942aeb0ca50a88804c47d0e626a81454000b0440407a670521b0e71b400262804894, 0x3cd0b55d0620000a44a157b040044206c36850a3d21520203d339ce5606292edb6012554540fa0b04c4e52003aa6e13526b7a43f4b5ba3238828540001f56088080f4ce0a4361ce3680244a1572626d61fbd22a04c400582, 0xb0729001d53709a9693d64d65b0b58fd238eb0f32aa5a60040058220203d338290d8738da0942ae00442142314976db0092aaa80541b0312800649d53709a809537060add83b0659cac93e1415263c13c862328e9543c23, 0x12855ec11b23721887e9118802a0bf862000250abd82820e30c086c1500001a10c8681b0000942af609c73b43020d2200620006288080f4bb6d8148094ce5544a157b04004421428f4854361b439cac0311332fa63c7d131, 0xb040d0861201cce3c8e1313c80004a157b04680ca4252620009e98279447000001567670f30942af6084218a0520248080f4ce555c7a87578ae864c0d37a54e3d40142a7a562a001f4001e6c382a63240010101e976db029, 0x3d909535000002acece1e631440407a5db6c0a404d82718651c7a87578ae864a0549400000ab3b387984a157b042108080f4bb6d8148094ce554deaaa8f485562c9a3d30b6009942a6e4902800002acece10101e976db009, 0x1d43f50b2cb3044f5e61e4000250abd82002acece08431440407a5db6c0a404c7a976ea50a9ba56841d552c59349f5e6ab02a8b2c00267394250abd821090c8649e927f0b55800012855cff26a7984ed3e80012855ec11fe, 0x3d8e7a1a9b44940001a10c86a79000001567670f318a20203d2edb64ce0a4048942ae1887d13f340790ff111574325c71bd554765d60fa00040407a5db6d608310fa328250ab9a0002acece1e64ce0a4049e4494739ce39e, 0x32849dd2af50005515e13f72ab4c000015676704a157b042101490101e99ce520058a8563d1bd4bb6d804a873fc7b1d29313284f5252d239ce7925000068399e52d200000559d9c05271c8080f4ce7292edb63056095d1e4, 0x3d8e960d1a05ea0004a157b0400559d9c1086288080f4ce0a4049e61f4728e3a0058a8563d1bd494ae95caf520e3e8000942af60800ab3b38210c510101e976db2670520250b1dc37ab4d5cab52c26c8dcbc73c8829c93bc, 0x23c0002791e1f40004a157b0400559d9c1086288080f4bb6d8148091f4bd43143250e7f8f638f5f86803100012855ec141a80a650dcb8f5f80012edb64cf608a51ca048bd5e399450ee957a8004bb6d84a157b04f1d439fe, 0x58a8563d1bd5fc7b17a97f26af143100078ebf96993d5fc0015cbc74024fe11afe000024312c34146288080f4bb6d814d8223c5fd7aabe78ebf40010101e976db00912855ec11fe3d90689d98178cbd4000983d90c9e3954, 0x29abf8002b420eae53eb03000804de9dc86ec04003c55fc5357f00078abf576ab45fc0021ac092febf40010101e976db0092fe4d5e2af5000250abd82002acece08431440407a5db6c99c148090c4829618fa5fa728e3a00, 0x20203d339ca400b150ac7a37a71d2edb60c463c04933314bf9e39545a70e15a2fe00000559d9c12855ec108405240407a6739480162a158f46f4e3a5db6c188c7809266628aa9fe3d8bd57f1b4069240dd1d9602fc181b92, 0x7f8f6308634000dc9b28bec200058290cc14000015676717f1e612855ec108405240407a6739480162a158f46f4e3a5db6c188c798a012ae61c1073646e4f22ed778e48750fd2fe9b136000002acece0942af60842029, 0x12855cff28760a4c5caafe00040407a5db6c00559d9c0c463c4a157b0421133829012728e3a0058a8563d1bd5fc799362873fc7b1829315fae54e7107920c693e9ba4d80008080f4bb6d80497f26af298d00000ac158d305, 0x5676703118f0124cc42267052c14ee31c75a4c4f343178c5458280020203d2edb61fa604dd3ac638002c11ec4d840407a5db6c00559d9c0c463c049333140a5339555fc7988f2f53680d165b9242c804a6bf060a002c11ec, 0x56841d5cbcd3b85523d2b042a80162ab00010c9e39546340008080f4bb6d800ab3b38188c7b055549f582800b047b000ab3b3840407a5db6c0244a15756841d8d27d4d46053e800b047b04a1573fca1d3610101e976db001, 0x2acece1e631e250ab90c648814649b9880ed07eb2400040407a5db6c00559d9c31e024998942af608422670525509f9652e1035e99dc3750b65d9ef6480012edb64ce770a9bcd5784fdd6ab9000250abd8256767042267, 0x31e99c4a157648da8aa13f2ca5c206bd33b854d8e3ca554c9000324002acece5820120a4c510101e976db13323c798c78942aed94deaaa638816200e62a2f4db500086af34a9b650016080482931440407a5db6c4cc8f20a, 0x60ac68f32b037a63c4a157b042123d21558b268f4c2d27ec910283440a0000482920203d2edb631400559d9c0c463d82ab04d8250abd82108ae61c1b2648790bfb9256000000ab3b396080482931440407a5db6c4cc8f1e6, 0x846528d040571c444aa80086e324ff205000250abd82002acece08431440407a5db6c99c148090c44ccc7a6c60ac68f32b037b1e90aac59347a61699440a73965c292181880010101e976db009002acece02931418899a6c, 0x35a6252edb62faa1cff1ec4fabf9d29e63406520d26c00000559d9c20203d3382912855ec10840c46c1002c542b1e8ee0094bb6d8be9890486b4c51ce365240dd1d940a7990095550e7b1d2c1c328814002672aa250abbf6, 0x846ae4002673b8250abd821080912edb63406515841319276500ba38404455c80012855ec11b237304d5800020203d338293b8976db201576bf6481ef4fa00000ab3b3840407a67052250abd82108188d820058a8563d1dc, 0x3b85f4c482435aae95fa012ab08cec9a0840e8c8882400081400ab3b3840407a67052250abd82108188d820058a8563d1dc35a6252edb62fa62804a6c4faae4f32bf870790839b9724ef0ca12774a628000942af608422b9, 0x108188d817d3126b5002c542b1e8ee2053144f4122873fc7b1d29a03290220d1b93cc791251550020004a157b04e31c794d340fe9ce0ea2aa00000ab3b3840407a5db6c024c513d4ce0a44a157b04210311b0400b150ac7a, 0x1e001b227a4d145e97ae02f6188000140082d4148000282981200012855cff5823d84c4c11943404f56939c1d43f5e600f00092d2ea86a5003e7cae25e2aa0f100e5bc024000942af6088080905203d33a5db6c00559d9c, 0x38e0a4000e626ae7012000415608f60942ae7f9438015ae0901482f0c47a56f810394e3cd91b91505fe1a0fd302e3808000a553c408264020000f30942af6084220a3d87f9438012b24c4c100f5ae2241202905ee1c31216, 0x798fe8d696529af69c614a16a000a018227a68df20a6001608bf83412855cff39c4d43a8c113d798188000942af6087e9810480a41a17f7380a4000942ae6047ed823d87f94391c0526e4a8b8f7f471c83b95052001c740c, 0x1d4529c700f000502c11ec12855cff1a1277241ec3c932a5287314d7182d4000bd50e250abd82108e96990015214447a1182800396f2cc0527b0ff1830685fc311a12762985a95320ec21ca862000250abd821087b0ff001, 0x151020a51a0276605ec06c0c47100dba473ac998f05c0d800257cb0396188001d539d01c080003cc250abd82108828f61fe50e0040781017aa40f4ba5a644607a5112800396f2cc05218a2b9ad3042d53513532af25ea951, 0x744c8033101000e758f03716a0000082d1202f67b27a05ea42942b80fc9747a00e5bd44ac11ec01e6fad11e9400250ab8f74aa7ecce995020c017faa6540a297dd40a8205c520934de9c28b0f0012a0514a0a3fca1e039d1, 0x5fec0143a0a0d86c9dd062388528a6aa6540a297dd40a8205c520934de9c28b0f05028a4ff0b50684047d8e87902d40002d4f54a0480bd520ae03f25d1e80bc0728173ee818f9a0202f259d8fd0cce88808001200b49d8ea, 0xd86c8a6bba2941885a81b202e7c911183060d1ed39c2e0605ec00f0003ec743c82300004802d2b24fded1010000041680f120a40f48bd9ec9e817d285701f92e8f401cb7a895823d86fad120012855c7ba553f6674ca810, 0x2620000089017a14007d823d8250ab9fe05ab0cc486c8345fc9abc516a0009d98178c1b0005820020b4079beb44241481e94007ec4a1574523dd2aa0a3d8a1c5ecf64f54a15c02f0fc9747a19d32a0396f5120120417fb00, 0x2aa0000089017a14007d823d8250ab9fe05a4c4a51551fa6041241a78a5fc988000022405e85026252807d823d8250ab9fe05b151e30342fe4ec7539c2aa0000089017a14007d823d8250ab9fe50e0b57e1a0302e3e189b9, 0x58b1e90a8e900043c8c1180016080082d1202f4284f64f54a1482b80fc9744a1573fc03cf6181834654ca0fd0483dd5002f514beea054102e29049a6f4e1459000ad2aaacd628e9b38855f58298f47e8bd80099f34268a39, 0x86ead9008fc2f6000c113d7c03f0000011202f42800f5203dec11ec12855cff2a005b3d93d02f514beea054102e29049a6f4e145a942b80fc9747a00e5bd448048fd30a6041241a7d85fcb817b230555598fc1d3671f1216, 0x3146fad110f33306474800002242c102d26a2f42814d9ec9ea942905701f92e8a638f02576ab43140000089017a14007d823d8250ab9fe50e0b67b27aa50a415c07e4bafb0a893b80b068ca17f32b0d08c1b2567670e39ad, 0xa13d93d528520ae03f25d2d66d4cebe22f60000089017a14007d823d8250ab9fe50e0b47494a5f8681c79b237317474800262004480bd0a003ec11ec12855cff02d9ec9ea942905701f92e8e92f6398a6935719068d093b, 0x17a14016cf6520250ab9c735b0dd5b2011f85ec000942ae004480bd0a003c16d823d82d5439fe5f852a0d1357d83a8a88e9328e7e7b27aa50a415c07e4ba654bf8f72f6acece1c7052ad100b941f80a4001851205c05e82d, 0x3402d45e85001f608f61fe50efb1e494a2fee3e019b22620005a8e9262004480bd0a003ec11ec12855cff28705b3d93d528520ae03f25d834bf0ca17f26a654a539f7d854414c343645ecdf5a22d6600cebdc05200000890, 0x9ec9ea942905701f92e82943e489cd98033af885a800008698148000022405e82d0a13d93d528520ae03f25d12855ec12873d803c5a8e9052684d013b302e7cccab3b384c4a693531500c0780012855c0082d0526044813b, 0x12855c149593402d559d9c38e3a4c12aa5da4c4000011202f4282b3b3871c16cf64f54a1482b80fc976c10e9400b150ac7a346805582b51d20000089017a140e382d9ec7290b4517caac09e8e90000b4d039c2b22405e850, 0x22405e850b04398a682d26ae30a516501f3d93d528520ae03f25d12855cd31a13146fad121f332fc5cd90f3600020d39c222698001512763a9c897b000004485821cc2f42814d05a4d5c616501f3d93d528520ae03f25d, 0x65904cd48450c666e0f19b000a2031863000a2022845000964d49a900046a3d9fa000964af95f000004480bd0a16087314d05a4d5c614a2ca03e7b27aa50a415c07e4ba250ab9a19212ed0b1beb4487cccbf173643ce5800, 0x2f80015044977c3fce980012855ec11beb44004480bd0a0744e698b390a40fd9d715a0b49a94d5413d93d02f514beea054102e29049a6f4e145a942b80fc9747a00e5bd44804aa6976b710aa8f4ae9d52415f3f474d983cf, 0xa8205c520934de9c28b0f05bd44804a8139a6fad121f15a489f89ca7367ed7f980776744cda3b8ccf890a9835b874cbe3a473a8140db2163c170cd80083ee91cea052cf3b6774cd99888502800478882462050005f0e4a91, 0x8d28e90280063cc85d239d0b83c80020506a3c990b1e0b529d7521e94c168002880b4168000011202f4285821cc534169357185284a1575206c0f79cb738445e31272ca03e7b27aa50ae03f25d05e3d0072a6540a297dd40, 0xb043985e85029a0b49ab8c38e6b44a1571093d93d528520ae03f25d05e3d0072a6540a297dd40a8205c520934de9c28b0f05bd44804a81036c787906740a3900ec49896765028005100740e80023521242a1442c50a4d468, 0x3470355819b000004480bd0a16087314d05a4d5c614a9ec9ea942905701f92e82f1e8039532a0514beea054102e29049a6f4e1458782815bc250ab9b03de72dce127222f18cd8840b48142d00040b2425da1640a00000890, 0xa24025408942ae06c79067388a3d02ac53de8a4c51cb0000044802db043989aa1f2ca03c4a1572b649c12199736f2c7d9b0001608008905207a5000bd05a1427b27aa50ae03f25d12855d1d9a1452acd62d9c42a798e3c7a, 0x5701f92e8f401cb7a8905a3d2800cdc907b07bcc51beb447ecd819d02072d7fb000c4168005820022414805a3d2800730bd0a0534169357193d93d5285701f92e82f1e8039532a0514beea054102e29049a6f4e1458782de, 0x5701f92ed820b4728988009152415398e3b2684ffa29b446f95129d42b1e9009a33b90302d0000022405e85005a250abd821cc5349a9312f61687e981048090000011202f4285821cc5341693571852807cf64f40be94290, 0x308600ce93879c72c0038c738004480bd05a1427b27aa50a415c07e4ba250abd823606fad121f244e6cc019d7c46c0000011202f4168509ec9ea942905701f92e9c78266089e9a37ca6c0000011202f4168509ec9ea94290, 0x1d409007aa005b3d93d02f514beea054102e29049a6f4e145a942b80fc9747a00e5bd44804aa63608ec423df9212ece69be3d2b72d121551e87c9118b49057df8b9b390cc0e59fb35675d964bd0c66c0002593566ac00140, 0x5f7502a081714824d37a70a2ca42942b80fc9747a00e5bd44804aa6b048ec423df9212ece69be5b96890aa8f5a0488c5a482bee6ce4330396674d59d76592f431a0500160800890520250abb9c223020f78bd0a0e30a50fd, 0xa815040b8a41269bd385161e0b7a89009503608e69beb44b40910ad736600cebdc8cc8556e28441ca44720782ea075a0a0e000839d239d2f020e76cee99b33110a0e000250ab8fd0022407502417aa80168509ec9e817a8a, 0x43e48914b9b7b86010280071960800890520250abb9c223020f793117a0b4284f64f54a15c07e4ba6c0aa20541c71e09982347144d800040a250ab927048004480bd05a1427b27aa50a415c07e4ba0bc7a00e54ca81452fb, 0x7185284a1572223f47502401ea4016d82792f4cf793140aacece1c735af762593d403035250000022405e8507185284a1577384447e8ea048a42c14083de6c0c1bd340aacece1c735b124d80001203a87e8bd0a00b67b3df, 0x244675cda910016084a1570022405e850372928c1b8c24e03c16cf64f54a1482b80fc97498a6c37d688911d1736eeccea7d000004480bd0a00b44a157b04210e3a64304aa9caa6c000241484388a2805320000022405e850, 0x42ab164d1e9394f19363c135a60c83bdd4fa000d1a0181a928000942aee709380f0022405e82d0a13d93d528520ae03f25db04e30d81b949460d3e8733de698f4a00522acd62d9c42a9b23d2b6360001009a33b90355b000, 0x1d449c7e9113606c9c7a7d43e48948b9b400600f49ca8347bd029834d87350718b7c47211d9d7976b710aa8f49057d9832c39618cd5cbd2440000089017a140a502d9ec9ea942905701f92e8942af60959d9c10871d2547a, 0x503608df5a243e665cd8fb21f074f4a0015af60f791802060d7fb007961895e01b3883c87900004803c0089017aa80168509ec9e817a8a5f7502a081714824d37a70a2ca42942b80fc9747a00e5bd44804aa612855ec139c, 0x17a1427b27aa50a415c07e4ba604d08a6b0456cc185835af7483b9272a6c8d80000022405e850294250ab82d2446049dcf64f54a1482b80fc974d082401e0bc7a00e54ca81452fba815040b8a41269bd385161e0b7a89009, 0x2ae004169223022409d8bd0a13d93d528520ae03f25d3420900794a1e471c531b0396aa9818f2000250abd82108004480bd05a1427b27aa50a415c07e4bae49699b24950365d9e639cf1d321ad396000008942ae0b44813b, 0x5a250abd823327ec081cb0004ecc0bdf244000078011202f4168509ec9ea942905701f92e8942af608911a11e4af9c61b271f018ad9273d3240399ce77311cd81beb44664e8c111e40000089017a140f31ad1926c000094, 0x396acd62d9c42a71c5347a812804e5800b043c89010c0680900089017a0b4284f64f54a1482b80fc9744a15771e6c8dcc03151040f49113fe4ecc0922400ee4399cb566b16ce21514c79a3d4093b82a0000011202f428290, 0x5701f92ed823944c5001cb40a674fd810396002c11310e6004480bd0a07290002d9ec9ea942905701f92eab358b6710a9c78f468d5b2b040a002c11310e6004480bd0a07290002d9ec9ea942905701f92e8942ae6849d981, 0x108480860340022405e8505207a50b41a78a444ff9ad3c8ad1dfbc1372790005821e448086034048004480bd05a1427b27aa50a415c07e4ba250ab91873e600ce938790800fa9e9834838000011202f4168509ec9ea94290, 0x1202f4168509ec9ea942905701f92e8942ae71c531ad8131255a201372f050f80001f6087910c15072c0089017a140a502405b3d93d528520ae03f25d12855d072b3b38210e39e4400b150ac7a346929581e4000250abd82, 0x520ae03f25d12855cd093b30266559d9c38e29a06b9556866400199230e7ccc8000022405e85015052ac10f22404301a02401e0b67b27aa50a415c07e4ba250ab9cb3c86849d98124416039a1f37d688cc91873e72c00001, 0x372664000ea1fa445e48f200003c0089017a0b4284f64f54a1482b80fc9744a157b043c88612015072cd919941cacd02d9c10871d253c156841d552d21500000089017a142c11cb3642a0791202180d01200f05b3d93d528, 0x270f710280012855ec10840022405e850520528989c73966c8f21e6402f16259ad40a0004a1570022405e850373608d902d2390d5842aa222e50f20001202f4168509ec9ea942905701f92ea4a7823f15a40d396001c7b8e, 0x20697d4f0400800007b21f5bc0a90f8005debb9729c043e000480bd05a1427b27aa50a415c07e4ba600ce9387b8838000942ae0044802405b6085417f1e42f4284f64f54a1482b80fc974ca80f332814df5a2230e7cc019d, 0x4e482167ae730e100002674b051c46ad79f2aa14007e054a1560d0a5e00447b29252aa2573ae853e0a8002674b051c46cf95006115407e5ae50145a8c9ef4296f02a05cbb977ae54f010149295512bd97c0a00540027a29c, 0xa2560854195262c017f94a2fe09007809082a044a15739a6fad11183162b4e41e941d074fd9f53aefb0a896b7b86d4db81f86915d93b1f3ee0dc1aa1f0543ce44c580808c8504e99d490ceec4d206001214e09be90450000, 0x38e3f88e1e481a3f8000942af6084200105a2405e8509ec9ea942905701f92e9952fe79900bc577c6b4d92641fc00002014a02931238ee226400761121fcf34760000020b4480bd0a13d93d02fa50a415c07e4ba3d0072de, 0x20b4480bd0a13d93d528520ae03f25d150654bf82401e250ab8f240aaf0ad8fe71c6e6031e90b42b6482b3477672239b01fc002c120524056c0082d1202f4284f64f54a1482b80fc974541952fe0900782f2944c4818ec, 0x20b4480bd0a13d93d528520ae03f25d1506544a157206665c79113646e6029e90b4ed4818000020b4480bd0a003d5f5829ec9ea942905701f92e8a832a250ab95b24ee38dcc063d216856c905668eece44736040c00582, 0x839cfc1d21e4700000105a2405e8509ec9e817d28520ae03f25d1e80396f512b042a0ca931600bfca517f048a995028a5f7502a081714824d37a70a2c3c004a814002b5ea86258a06d47b210ce0edd21120016087f10c, 0x5701f92e8a832a5fc1200f224500df5a215a470f49120004c40089017a1404a157b04210e39cb280002c100105a2405e8509ec9ea942905701f92e8a832a40c988fe2185fc1200f364448f491c567670e3a1677d12d55112, 0x520ae03f1ae36ef70b596d660f7dd002141b28d7b940000a20108210016080082d1202f4284f64f54a1482b80fc974ca8ad2fe3d01780e5bd44804c6642ab72289b77b9130a811c00040ec100105a2405e8509ec9ea94290]
private def c_0_2 : List Nat := [0x24e4c4178f401ca995028a5f7502a081714824d37a70a2c3c16f51201210540cf92388ee5dadc5ac8552ba758e67e8a04383ee7e10f82a59e1013c4502869193142206ac7d900640540014795f05a9ea942484ae85639890, 0x600bfd532a0514beea054102e29049a6f4e1458782815b895cfd1dd9d4871193a006a000e6d8237d688c59c80020b4480bd0a13d93d528520ae03f25d150654078ad3d2090bfa0e83a7eceb90f224af08194a2b6f1c4a157, 0x1e0bc7a00e54ca81452fba815040b8a41269bd385161e0a056f1cd37d688c58ad41c720f4c1d3f643ceb82a06b2ed1dc662f8855d02844653a675243054000e680105a2405e8509ec9e817d28520ae03f25d1e80396f512, 0x6a000d91207780d4001122b6004482bcb040b45e8509ec9ea942905701f92e8a832a40c9894a2fe090078942ae0a8421c74949907e1ad81af1cf302a0016080082d1202f4284f64f54a1482b80fc974541952064c4bf824, 0x5e0396f512012a044a1571fc43081931224af09382a3646e5dea3b06a734df5a23162b5072293907a60e9d78cc43d0abbb5b8541ee1b503e74da117c0770881500012855c0089017a140dc92705b3d93d02fb043b0e3835, 0xfc974148942af2ee482dc3d28590a9be8cd688ce9fb16b064860350000900089017a0b4284f64f54a1482b80fc9744a157b042a0bf9950546849102a0016080082d1202f4284f64f54a1482b80fc974541952fe090078f4, 0x2b2090078bd0a13d8a516180af80dc9ad86440c00216976a9cec9a13fe2a07f0003267a4e540515000000890520250ab8353fe0b41513fb04650d00b515a430f4c1a0c80000082d1200a89fd823282f4284f64f54a1482b8, 0x1d2f1cd6903000ee9c61b2224000322b3b380044829012855c1a9ff05a0a89fd82328680ac8bd0a13d93d5285701f92e82904803d0b0fe206f1cd68e97c1014a99b94c840c0006456767000890520250ab8353fe0b4151a0, 0xa50ae03f25d052090079033d27990005a58a8563d1a384a431ce0ea24e3f48914a1d2f4cd683500019159d9c002241480942ae0d4ff82d0544fec11943405645e8509ec9ea942b80fc9741480f834431ce1272061688914a, 0x134e692392240004a1570020b4151a0b046501a83473849c322b3b382409f95917a1427b27aa50a415c07e4ba0a40785a2245287490135a40c0006456767000890520250ab8353fe0b41513fb04650d015917a1427b27a, 0x328250ab9a02b22f4284f64f54a1482b80fc9741482401ea8017a8a5f7502a081714824d37a70a2c3d0072dea24025530642aaacece03506840d0b0fe8f4bfd8021558aa74890692dacf9f101d985336661b739e3a5c6035, 0xb04250ab80105a0a8d0194120a401a9ef3d269890034834444ac82401e2f42840371c6c8e74320c86fad11183a2ed8320000020b44813f2b22f4284f64f54a1482b80fc97414a1635af95321530c80000082d1200a89fd82, 0x2ae680ac8bd0a13d93d528520ae03f25d052acc74d9c35a3a400582002241480353de0b41513f328250ab9a02b22f4284f64f54a15c07e4ba0a41200f3d30683214a78e3f9598e9b386b4320001200b4fac197d64e07f000, 0x520900782f1e8039532a0514beea054102e29049a6f4e1458782dea240254094a2023a45a99d3f60d20c8101e44617fb000c406d8fb201fc711d13a00cc06c000011202f4281c73cc6c0f20fe0000041689027f608ca094, 0xcc0000dd820c8800008905200d4f782d0544fcca0942ae6805e8509ec9ea942b80fc9741482416a674fd834240040793ba71c6e412000b0419100001120a401a9ef05a0a89f99412855cd015917a1427b27aa50ae03f25d, 0xa13d93d528520ae03f25d12855ec102a052564d019427e0d43220003609159ac5b388563d06616a806190c935a06c0000105a2405e8509ec9ea942905701f92e9a3b047bcf31b088e738ee40916a0004a157b046c8dcc10, 0x6a7d42c0001200b60ebf12700d400004029405262471dc44c800e51f0429e382a00006cc4801120b0d0500f17a140168942af6095f31a2b2616031b237209012000863100ff1113060d1e3bb45860900000f0022405e82d, 0xe460410c0cc0004a1570022405e850373608d91853060b4e3c495606083200012855c0089017a140dcd8236406d052c301e625e39853060b4ac8249ec9ea942905701f92e9a1276160363d81cc444e53bd3de628df5a2, 0x5b3d94814215a839df0fc3d3074d940d1d23b8000143ec3a4001cd31674ce417c3af0880f83b6843940019d3f70746480012855c0089017a140dcd8236406d052c301e625e398505a5641206437d6881a9f578c198750b5, 0xa1608d901b312b0d0500f78e60c1685816a4d5e290c12855cc2bd31d53d93d528520ae03f25d32a6e41213177a8edea9591e80bc072dea24025408c94d65ae332155b83947d1c71dc394000942af6084200f0022405e850, 0xfc9744a157b04acece0841f471d2547a782854e52c54002d4000942ae06d05001120b0c0798978e616c11830482f4168509ec9ea942905701f92e9b90b02d49a9957aaf4c750e55676707d1c742c3f1ca058000004480bd, 0x89407ca6bd21dc0000089017a1401258205aa427b27aa50ae03f25d01e06d052c3312f1cac8b5192800e505805e0a84a1571083e8e3942782394000580020b40da0a120b0c0798978e564120bd0a13d93d02f0554a1482b8, 0x6a001503296883b4768009d33a9218f8000a80168501213d93d02f514beea054102e29049a6f4e1459485285701f92e8f401cb7a8900997674d1d94d7823b47fbe01e400016a7aa50241482b80fc85547c6649057d1db2c, 0x14824d37a70a2ca42942b80fc9747a00e5bd44804a8154c250abd8278e564c19850b02d4648354007d4e506c41ef18861ef2a23a8b58e539a62ce41d71dcb71424bb1e48ecbe42283e3e03c1754643b64486f0b8c89a0935, 0x5096887c0c95a01e0baa00394bfd800580d8f19f60fd30a6d4f7bd2976d04bf81d47713266ccc3a273c33058000250abd823fe7d65dbeb3de160000240020b4480bd0a13d93d02f0360a8c4ac341403d5028a5f7502a0817, 0xfc9744a157b04160420fa38e929e09ca4003256282a000250ab8011200d4b85822ca0b49f8bd0a05501201b312b0d0500f5413d93d02f514beea054102e29049a6f4e1459485285701f92e8f401cb7a8900954c734df2db, 0x5a062e3332c3908ec39b303ae18c0fcbd7a4f38d580f0000a90a80105a2401a93f17a140aa02401f3d93d528520ae03f25d12855ec108438f1e9250240000041689006a4fc5e8502a80927b27a05e06c1520a01f4a1482b8, 0x78efc4c296b7b0090001655a0fac0d8000022405eaa005a1427b27a05ea297dd40a8205c520934de9c28b290a50ae03f25d1e80396f512012a984a157b0403c0da0a5866241a93f2ca5c01521551e920af82439a6fad10c9, 0x94a709d943a1541980028804e09c000350b11ea3329b53a8e51d4d30b00010aa578fe1600046292f6b6d702ab5e0d4005ad4180a8005820022414802d17a1427b27aa50ae03f25d01e64c569ef4007ec4a1574525f49981b, 0x4e145804aa68e01616da8f4ae920afc730ccaf0aa170774f61981850433811ec80952709d943e1541600005805a2405e8509ec9e817d28520ae03f25d1e80396f512600bfc04aa07b4cd4ad98504ef62771513be8f623474, 0x814f61a19850433826f86c3a90a8bc4ed9dc8f45a80005a241480509ec9ea942b80fc9747a02f01cb7a89009540f06288ff0d80001689017a1427b27a05f4a1482b80fc9747a00e5bd449802a0514beea054102e29049a6f, 0x4f29e76cee5d47123223a8488a1098e594927d1ea2c9b32964721a04800141a82b5d6bd060e50002405e82d0a13d93d528520ae03f25d05e3d0072a6540a297dd40a8205c520934de9c28b175202b7a89009502af0aa170, 0x16a002c11beb440041689017a1427b27aa50a415c07e4ba03cc9a003f62b4ca99d3de040398942ae8a4e697d266a8017a8a5f7502a081714824d37a70a2c3d0072dea2402540aa60488282c215548a107c0782ea2d5ed344, 0xa8000168905202f4284f64f54a15c07e4ba3d01780e5bd4480498504ef61a21700120010aa8454929e76cee5d47123223a8488a1098e594927d1ea2c9b32964721a1da002c10942ae83c0089017a14016cf67b4594b83ec, 0x5bd44940aa612855ce69beb448a4ce9fb15a1ccf79952020417fb00048a1cff0b54141610aaa45083e03c1751da025ed1542ca5c0bc3ba0d8fe8311c93cf2650fabd474630c8464098c99a3854012001440540a80012c854, 0x4ba03cc9a003f62b4ca99d3de0404a1574525f499809108404c7bda578550b801b88ef60f326c3029a80d800b040041689017a1427b27aa50a415c07e4ba03cc9a002fa4cd5002f514beea054102e29049a6f4e14587a00e, 0x276199351dc56cac01200012855ec10091080041689017a1427b27aa50a415c07e4ba03cc9a002fa4cd1494233a7ec569ef32a0400d95b30af60a893b88c71c323c189eaa80d800b040041689017a1427b27aa50a415c07e, 0x40006d62a158f4804c78243fe6861282400002400890520250abd821080b45e8509ec9ea942b80fc9740799340006d62a158f4804178f401ca995028a5f7502a081714824d37a70a2ca3cafa484ae5f49990131f1cdec170, 0x36000480bd05a1427b27aa50a415c07e4ba5fccabd50b00000082d01e5f44813317a1427b27aa50a415c07e4ba64c4a157b0460cc282426a655ea85400002400890520250abd821080b45e8509ec9ea942b80fc97407993, 0x5701f92e80f32606cf785a3d85f4998942ae024421017b4af0aa4474d809000009002241480942af6084202d17a1427b27aa50ae03f25d01e64d0001b58a8563d2012fa4cc8098f0a8f695e1542ca160121814d4ada23a6c, 0x4ba03cc99332fa06cf7824306f5404935002002c1001120a405e85005b3d93d5285701f92e80f32606cf785a04860cbe9337aa536210942ae616481ff2187b0048842025ede319b012002c1001120a405e85005b3d93d528, 0x122a40310004893ae762430b0000078540a8000122170a8000078500a00001202d0a00014405905a0000081b048002554ab9588740d800012394078000032b40480001000400800b040041689017aa40284f64f54a15c07e, 0xbc002c101b92932a65867504a0d088f200131e644c944e3b8000b51da3b40000f1da3b40002423e3b4000ef5402d40000f15a2b40002418c2b4005170fc2400009e4f8210000ef56e1b0000ef4ba1980000813c61032000, 0x200c0180023400c0180024c34c8030d0d2404000ff474400004d49aa8e47f80049296d328fe00003c7e0fd000a910e2001f80005a8fa1f4000078f81f4000120ee1e4178651210143e00000a23e31816b0c0140014405e, 0x9b8904910000484708e0004b36508e0000484648c8004b364c8c8002304648c0000096488c8000096448c0000076408980000963c890000064288500021563485000006448018002156308900000240c8500023446481800, 0xe00012790153a1c0b6070000ca9f30470e00005a8550b20014412200a49ec287025235c4a01b0aa396568c60b247d87055000a20911271ae4a4380c20aa47584855000016c289403649e5106724e0008d47224e0026d4db, 0x6381540000f092124000244d0a802a91123e0b4338c61f0126378fc1668ec39cbb0920004f1113fc99e169a0728eb0ec8b300012459b0e092000488032a64cc0000312241c8380012200c989310002789e93100000c48870, 0x584b39591415263e87e8540b11e0850ed0a02b43309049f194718fe202a74891132304648e59598330912c7a9d73b1010595056b4f2a084ce0f1f507026241c9981a0661242a8b3034000488b3166002173c32a22cc00008, 0xa816232a82b5a1881e5370c8b0983b06564b383306c410794421411202b549a4f1da3e8718fd1fc99675cec2028094e81a26505c19c1616411c87b0d034000018330660004f19a0660002904e8f34dd83b061081883206c, 0x26a192b0fc0001496f27a0923e07d2ae5800b07c0001de3e87d00052aa2573aa15d03e8000ef9f43e0000b51e0388000914fc2cc000910e01c00000813ca14380001de3882a80013c0bc248000104f8238000a413828479, 0xe0a996f041a14295802ff1663887c2920800f41618855c0680009e07a0f40004f51013528d281f89327c2a04babea7ca5407abc08a2a6514c117dd06a0e05c52093a294568b0f0350a616883f05845931a5e0fa0f400528, 0x5701567ca8b5181993c02e01ca056f041a153dc1f8a10800fc000ef534284000ef07e0fc0007e4973e5290a15bd428208a55baa693a1a84e40fc000ef01c0380009e1e80b80005209c06823a7a09230071ab80aa9e03302e, 0x11e3e0a28bc5620540a8001220540a8000100540a80016a5707c000010048090001223d07a00013c0216a0f400027a940a10000681f81a0001382903f0c54dc322c260ec19592ce0d89e4421411c4a4c1f8000a411d3d049, 0xa43f13811627a2909f14028451d7d9451782eaa194a000246a0147000246a09420000204f5092800000409ea184f80013d1264f400014a204f4001164de45800288a26458000b5a2c3f00005209c2853d012a594ac3e8f4, 0x58cc0a7b2944f4770ef1bd2b10e0098001223bc4708e0002784708e00002e95d2c1e29400c08ea4e238000b59f85f4000b59f65f000008a3a584000912b85700009e9ea570000912ae55c0009e9e655c000ef49654c0004e, 0x3080005a9843080004a932290e2cc2000122550aa0001224fc9f80013c4fc9f800122af0c18004b2520a40008cb1e409a380a72680980001e870298000063bc098130002780981300013409a861ee805530534da9b930a5a, 0x2c25f0becfd11c061415ad0ac1623c132290611a408a26227044b726f66fc0c0000062244480013c224448000062704e000010278c109c0001384e00481e2280009e00801000004114010000041382700004e3064fcaa184, 0x5100e81d0000a49e87a1592b66fcc11850003bdd6982000020ad95b000278041592b20001218c114000488891120004f2d3112000270520354ae964790a82853d0123823d03ea4f016054a525c1c404e764eb0ea0acab95c, 0xa008c4920314e70c480013c650c500013c680c4800002008010002340080100009c41c999311131963cb9550f034fc98783b018a5bf12d84e4aa9390002440196c2d80001214b296000079e830e0001d4ed9dc1e81d000, 0x1a0e0daf8fb24a5540200016a494928000103ec7d8001ded9cc38001ded909400009c01083933262225439283125b1b989730e2be1b43831625c0000331662c0000836c62c0001415e2bc004658f27e4c3bf1297178c3800, 0x4b8389530ad5056b42b1538f21502c46e8f00acab95c2c25f0bea769fa9c44725b0273ae76075030cc898907266225a43341146143fbd10088ee5da250bb305a8930008000291071da9ea32c798f40e89c80412e4a0c39aa, 0x43d2b65721d11c0025dc900a6060000ef02e05c0009e4c005c000b502604c005125e0b5d7dd40a82a2ad8d1711e05d540a41269bd385161e0a988a8be5e804c0005209c06850a7a54a7047a52ca561f40924f016054a524e, 0xfa284a9a250bb305a8930260000009572b800026b1b2ae0011b22c8dc538000019244d8000979483c0000b51ce39c0014e26c39dc90e700025c5f0be000006488be0003944b8002352164258211d24d144ca99684447800, 0x49e02c0a94a15aa0ad68568f21502c46e8f11951d81844a1ce608021e423c5f0e72d87d0650f04228f92093606b2e0a70577f0cd0591fb0baddc2b8000485742e8000e74b29587d14254e3c05d2b815da41300ae0029652b, 0x11ba3c49a2c2b1553a292c2000b08f047c584000979505840052ba593ae760752ba00232c7947014e4d130000138999072622549914871439c000b512a2540004e0a441c9993111206850a7a54a705530f4a594ac3e812, 0xa594ac3ea5b1429e9529c11e80492780b02a528712a61da2b5415ad0ad1e42a0588f11942baea1cecd01d13030b1e8aebd16902283f939116584be1aa6d852e1928730e341afb7324c3a14e83a000244740e800003cf597c, 0x1423d29652b0fa9e80924f016054a5282b5a15a3c8540b015cae9326901d40005209c06a95d2c8f2152764eb0ea2853d1c15056b42b07d1e81623c33226241c9988969021de89592b66fcc1057000148271072664c44481a, 0x3b84e40005209c06a962a51429e8e0d2b0fa93c0581549c97002013a4eb01668f40245287115302f1e42a0588f04c49983a5b41d43f9303c03dc7383a00000c738e7000020738e7000560dec381ce00001a010fe0002901a, 0x374630000242fc5f80040671ea1cc48000a4decc398330e00001ab430a0000088e3040002a058476061128739823c8af1f4194d01fd81d168dbcbe8004b2578af0000a413850a7a02454c0b87f2724c0f00f71ce52c00003, 0xa42853d0122f852e3d2ea4b83b47a52ca561f40594a2a605e3c85430a2d0c389d1aa22e079c33125f8c7cd6332668000526f4650759990002d4758eb0003bdb3194000148270a14f4048a981754e7fcec98c86263c00008, 0x2789d93b000244a893c000149415ada594ac2b0a12e23ac9e37b63a22c36b491d60014406d0da000018ec1d8000040ec1d80002914b8f4ba92e0ed14202d3d15302f1e42a18713a35445c0f386624bf18f9ac664c3800, 0x8dd194c38ec2483ac118d56f6d7c9f8d372ca74198230001493d1536e2de98c023046000270522971e97525c1da28405a7a2a605e3c8541d648a6b0a02784eca8c0e6f670c4e88b31263cbf0eb000244b81510002449d93b, 0x1224788f0000106d0880001aadd875b5f2b6a1de68d50004987429d1d6000271836be4988829d7e40cc6a8001220cc1980013cb40198000a51e42a0582c22700d4782965752e0ed1423d29652b0fa9e80924f016054a50ad, 0xb11e2962a51429e8e0d2b4b804e93ac02965743ea5b1e80492780b02a528712a61da2b4a98175056b42b46e8ca15c3a8950ba4c84e17d5d45863d1822f8668118d01aa27445c0f69270c139892fc63c0c08f22047811800, 0x264611a409c0ae1d4680b46ec3adaf95b50ef34020000a49e9bdb7237e1d4002da2904c84ac790a81604ec0f2b222e1ece14763dc0c4708b6894d61851693042bb0a0ae000af0576de15c0025918215c0005209d1e42a01a, 0x2d4492dada49a0e8098040002d48103a0003bc0b0160003bd7c8230001482701a1423d29652b0fa9e80924f016054a50ad5056b42b4790a81623c46554a938e0a5c1da3895300402749d2dacd5800e8a595d046cc96d05d, 0x82e809aa5382a996f01614608c0200016ab98118001223bc0b016000278788160001482752ca561f4508f44f4048a280b04605851d124b69340983a382b84098000a41380d0a1a594ac3ea4f0169e8090f4008824118bc, 0x1e801c0d1c103400077a97034000290a14f40596f007382058000ef00e01c0000800e01c00052a594ac3e8a11e89e8091455514c47c0a35ba058e0aa602c0005aaec02c000270520342869652b1e89e83e81249e02c0a94a, 0x2c8245e013550058000521429e80952ca561f47a15302ca280d14502c0007781a0340000401a034002d8d28a5545e9827aa6499c059171ea788e0add034000290a14f454c0bd311f00585d01a3c427d7a01600014850a7a, 0x2dac544e8009d73b0ee875000124020168cb1e51c0531fb228770f21981781685700025c1682d000a2ac101b95a3181695705a0000783a07400012164074000778230460000409e59408c00052a622869652b1f09e83e812, 0xa4012989562b40e824a8a02c1423c8540b1195415ad14a2b5802ff38c15c3a89d2aa4004d0b4154ec1d70ba0ae000018ba174000279231740005a8aa1540021dc393162d00004e13e2681cb151340004895013e00068869, 0x1e200077aeb1ea000289091e23c4000ef4be3c4000031d63ac000085543ac000d5154e021c98b1aa001d73581743540009e33a340004d49aa8cc6080009c4c0ef2070ea2685a0000062684d00013cad84d00013c0a43a800, 0x52455978a82b5aba1689444c6099890325e609cac8758a4ba82604b04c0014404b09600077b2909800027323726130ef3c45d409c138002b6a1e290fd00014811a7a0920f15c0550cc03953281b5a3c5742d11ea69c84296, 0x9d636e7ba82b5a30c5f8588f0e007589c316d604a8f17845b0198e81fa09828a744c6b9cbd26204ac48138312b21d5794525d4130258250001480b0234f41241e2b80aa198070fd1383ae3c8549d8b795315a5034c4710fa, 0x66edc258250002d42584b0000908584b0002786483300003ce6031000148ac8757ca09c0009104c0980009e5880980004e0a40100b0234f41241e2b80aa198072a65bca06988e21f4558ad2f15241002ba8c8f21527628b, 0x94c40b0234f41241e2b80aa198072de54c559408e21f456978a9208015d45a8c9eea0ad68c35142fe3c8540b11e275cec1b6304681d63f6354128aa6b041c758ec174d6c13027732e4c439de816ba8b0c7a16c6081898d, 0x4ca9e5da3124ea09418e595b2810e2418f3301202118c92d11600500049c02d851292852148b04c856382318cc1cd7bc73b5a850138002351b0130000741402a058476061128739823c82f16766c0600005209d19480155, 0x43c91485e2cecf8438000a442a3c8540b11e00253102c0601d0508dd195415adb2a4708c9182264494e82658a8b8a723906733908a3f97e178b3b3604c0004bc8d0660004b82604c00000c9b04c00002d8512823a50827, 0x96f305150cd24e1b99b05b6725c98b0216d6dfc60826000090d48c10001384a0956722fc373160dc000488bf17e0004f17b17e000488e612a000489651280004f19511c000294790a81623c004a620580c16197601472026, 0x7808d3d049570a282a86601ca05532de1c4568ab0fa5e2a4820057516a3061cf71680943496d0305841888711e098f79ce11c20854c030300002904e008058285310751943496d62b1e42a0588f0060b0c6e11e73847026, 0x80002705202d4c4315370c8b0983b061ecb38420252829e5498e204a0004f2684ba1f81282f1fc2ec128004d09743f26655096c718bb04a000020160308248330760c8200c0000a413802016a631e42a0588f1195415ad, 0x46a3483c0001cc4782f0008ec164901e4898160004761ce4802c0009183d9795d4c5c6f0260001493d0495bab001e82c310ab80c0000a40129881603009423a7a092ae02a86605c039532de2b45596eac007a0b0c42ae, 0x1bcc5c2d80009c14823a7a092a28568550cc0b95c00e54cbeca39422804f85213d22c9c07e03a0a08ec7082c05f2ec722371fe2741e02d21444889918232472cad96b300f4bc3170ae0014407907a001450f21941781682d, 0x2cec50168009d73b1218b4000390371551fe1e65daa745221c000034621e40004e0a411d3d04905a429450ad0aa198172b801ca997d9472845009f0a427a459380fc0741404ed9807844889918232472cad960dc0001e978, 0x963546dc5c16e398000911b636c0031761eaf06d80004879c6a800048324648004b278c648000067485d80009c14823a7a092a28568550cc0b95c00e54cbeca39422804f85213d22c9c07e03a502140169ef11d0906605e, 0x4d1902d88714abfe3c0579dcc02769df5056b4e32630fa06428aae1eabc51d2a45447eccf8b405a3b8f788e8483307316629e3c6038b717627df88c91ab1705b80062e0a21e36c1823c40004e6280dc2e40717627df58c9, 0x468398000722e8c586a8001e260dd8b63192330000b519232400024192324002592363240005209c010280474f4ae024a8a0aa1981700e54cbeca39422804f85213d22c9c07e03a9f2b7820d0a030a04710fa5241013c0ad, 0x2804f85213d22c9c07e0e21f4a4820278074bc4280045056b4528ad600bfce30268c91e02b85b9dd3b4ef88716e3fe4d09db301b8c108f078330851122264608c91cb2e152378d61ab239140e64233165aa350ae00259cc3, 0x5bc10685018502a99452fb28e508a013e1484f48b2701f83887d2920809e1210722e8cfc6a800b5a39908cc596a8d4660008f11b9200b70001382904755c9e8248554c73e55c06605c0396f041a1406140aa6514beca3942, 0x55c1981700e5bc10685018502a99452fb28e508a013e1484f48b2701f83887d292080bc67cb370701bc1123b3fe359f60db096088004ee9da37c6b0009c137c110d86d6df860822000138290474f41267cab80aa1981700e, 0x30a055328a5f651ca114027c2909e9164e03f0710fa5241013c03a0a00f0662282d418472338628880c103100a2ac6a8222a41bc6c3b866c12c233eb0440004896b1b0000488ea0de0002705208e9e824ab80aa98c3e819, 0x5700395328a5f651ca114027c2909e9164e03f01d0501c812c2f16766c2ac0004b96889e62cb646a12c002394692da61a27096000270520091bc5b8474f41255c0554c61f40ca82b5a15d460c30cc0b8072dea153de7c841, 0x5c0396f041a1406028cf9502a99452fb28e508a013e1484f48b2701f83887d2920809e01d0500448e88006b2dec54580ab4507cc301681ab30d1a02200025e438d5000cd8304c57ee8d43000009c14823a7a0921543302e, 0x1f4a4a7c8404f098c3ea6228614568aae1ea0e828282b5a08a322460f65e5122ea62e3c85b060986845114c59c66943b87f3e2d4a1418a04400101a432ed316002230c0000270520091bc5b8474f41242aab84c61f531066, 0x160000291d006e53d9c03700013879077304169001ef11cb14fd8101a01dc0009e0b41680048891c33117077000138290048de2dc23a7a5701242a86605c0396f041502a99452fb28e508a013e1484f48b2701f838a85018, 0x504a0d0a28b51837c61b8115c00000c9310a0002904e08e9e8248550cc0b95c00e5bca981649a58a7ecea8d006e39842c073de2b87715c0bc0dc0005208e9e8248550cc238428ee2b81784280009c1692a8b01cc00000c8b, 0x5e2140022828de2dc1107706e60842c8e4809085023c0507783a8f70e626a5d822000a0ad68c30933e6774ed1ac0a0c1b5a6c632414000092c5c140ae6d8304140009f2bc122a82506850570a55fec00ef9c68782b800245, 0x1484f48b2701f83887d2920809e0bc87b48c0f14e83715c0003f06b2de8e9a1037000148270474f41242a86605cae0072dea1498c3e8190aea327baae08206140aa6514beca39422804f85213d22c9c07e0e21f4a482003a, 0x24e9197502e4483c8851122264608c91cb2b30a5b9983e635075426222121ab30e1923500012727637dbfb6b1823a80000813c6046f80009c148020474f41267cab80aa1981700e5bc10685018502a99452fb28e508a013e, 0x4c61f40ca82b5a15d460c39f21981700e5bc10685018502a99452fb28e508a013e1484f48b2701f83887d2920809e01d2f10a0010110540b11e2370b748c1ecbc96162e608298ae1a930442d952144708911922646011000, 0x5bc10540aa6514beca39422804f85213d22c9c07e0e2a140607d2920081502c47848cba85716112c14c410ea1dc3c9100ea000138851122264608c91cb2b30a609983e673a018ea000090538a7000138290474f41255c055, 0x7ecce9d58082c0000ee1e48800d82c036001415ad17c844790021612692aa294503c0428f60372e00d800b0406d0d2af92419d412831ca8464881b0013b67723d1ec001232ea1e20002705208e9e95c0490aa1981700e, 0x45c1a4b6c8e1562ac0004e2aa3fc58081000138e708e3df00c3500013c0a4148003bc0a47bc06052000272b80fa011415ad1dc008790be4408449b0811e31900d89611e2c25b2390d46787280200025da58e5000278580b0, 0x514beca39422804f85213d22c9c07e0e21f4a4820278504204559122264608c91c1e16601e9784400dc66081001656cb0f0000138290048de2dc23a7a092a297d9472845009f0a427a459380fc0aa198172b801ca981e2c5, 0x9cd08740fd204c7cada871f241881000122c688300016a3e47c8000483e47c8001deca0810001223f47e80013c4e07e8000483106200009c14823a7a0921543306a1c80a4850048de2de7cab805c0396f041a1406140aa6, 0x8de2dc0110a5056b461aae074bc4c10961040a4350e41031914ec880f65e57511216089089918232472ca8c42041166a4d51a4081be0aa6a6d645d0200001480f84520cfc5f11ed367158348450001387e89f80841800052, 0x1d51bc5b8020400b24d05a58a7ec6808e3de040100000a4138280474f41242a8665700b8072de082a055328a5f651ca114027c2909e9164e03f07150a0303e9492630a2b467c8404f01f5311430aea300ccf704429c020ea, 0x2c2b14fd9d51a006c731ce11c7be0382900009040022000148270474f4ae0248550cc0b8072de082a055328a5f651ca114027c2909e9164e03f07150a0303e9494f90809e13187d4c450c28ad1032140020575193dc110a7, 0x35e260000911302600000813c5fc580008350a05393b1be29853000006244530a6000278040a614c0004f1a114e000018e9100000271067e27b9f58450af00c2b8001225342b8001221142280013c4d42280009c0101649a, 0x22c9c07e0e20303e9494f90809e13187d4c450c28ad1032ab87a83a0a0010568225193dc1498212c2a47546f16e0084086a8c8a76440052f28902b9f5100260f61f10c130c010000a413968aae14c4dccb8b098afb84c459]
private def c_0_3 : List Nat := [0x705cc6bb1600c0004e9000440002705208e9e8248550cc0b95c00e54ca297d9472845009f0a427a459380fc074140aa83c13a0140004e0a411d3d0490aa198172b801cb7a8502057a10540aa6514beca39422804f85213d, 0xb303b8851122264608c91cb2e152378cc4500b4504bc00a0001c1731aec581680009c14a320040a011d3d0495141543302e570039532fb28e508a013e1484f48b2701f80e82d8870440163c0ff5487ec680b405a1500346f, 0x333dc14cf94f0a297d9472845009f0a427a459380fc0740109f9542f05e41423b1ee0bc4d4bb00c000270528f119023a7a0921543302e5700395328a5f651ca114027c2909e9164e03f01d050008a082d80504421c0306e, 0x27a459380fc1c40607d29208098d5700200aa303e8199ee0a4c10068f11927ca78074011410221988e83596f096ce41783d0500180004e092ae03e8199ee0a4c1004450391100284767783a8f79762681100009c1255c07d, 0x22c9c07e0e21f4a482003a5e21400246f00c216472421408f0141de0ea3dc178229760180009e044088002b6b1840cc99e93950181100009c148280474f41242a86605cae0072a65bd42820af1502a297d9472845009f0a4, 0x3de1187c8e40aee080e85b0003bd938570003bd2f02d0007f458b606a6324140008f00182a05800c0002904e08e9e8248550cc0b95c00e5bd4293187d03200802a8c9ee0a4c12ae08206140aa6514beca39422804f85213d, 0x1389d09f720204000e40ae0742b8000100d01a0001e1656cc0540c11bc50060000090300600009643006000018040a204792ea47a170c000037479102001192179321b80020b42122647a2a0c0000f88ac21c2164435e, 0x1484f48b2701f83887d2920809e131168074bc4283146d21840e8341e40740004e9a82164710a22444c8c1192381801a0e48827382b8000a413a6a2bd4c450c580340ae73840b1510ce40728bb8c102443834000090c8087, 0x4c6145570f50fa0b40c8023f643d415ad14aa30618281aa16c1a8800409e01d0500ae8880e8c870a0d0ad8c96c6074003856b456c1a00009c1486a8474f41267cab80aa1981700e5bc10685018502a99452fb28e508a013e, 0x1ea1f40c8025056b452a8c18643c144d4040af5490404f0988a1af10a01180e97e1f23958688603a0002705208e9e95c0490aa1981700e5bc1068501808d3e578a8154ca297d9472845009f0a427a459380fc1c43e949040, 0xa1406028aa655c3d5452fb28e508a013e1484f48b2701f83887d4f921e0a01a8d503b1924422203a000270523f611d3d0499f2ae02a86605c0396f041a1406140aa6514beca39422804f85213d22c9c07e0e21f498c28aae, 0x1c43e9490409f2d4c693f796a5b07e89f0d2e5a224d52b662d523e508c000273391fa27da2bb7064325c403200025da682d0000d46aa220500002705208e9e824ab80aa98c3e8195056b43302e01cb7852a8c18600940841, 0x5d422d122630fa065415ad18614579a62286ab87aaf14227c51116805a228bf03208c325dbb6013e265fb846000138290474f41255c0554c61f40c86605c0396f041a1406028a8154ca297d9472845009f0a427a459380fc, 0x4e03f071041a140607d4f976ed804d83913333a5aa230ae0002904e8c92201400408e9e95c07b0a01242a86605c0395328a5f651ca114027c2909e9164e03f01d0029f2b7820d0a030a04710fa5241013c17962e0815ea46, 0x10c00261a449d68c90bc9e10c000cb9c580ee4086081000278041800b6000290474f41242a86605cae0072de1360e6674b54460e40004e0a522023a7a0921543302e5700396f0a5518a055328a5f651ca114027c2909e916, 0xfa065415ad18600a85041030144102f3502b455328a5f651ca114027c2909e9164e03f0710fa52410178cf90ae3247cb531a40e6223ae0b607c40cb596221aca8b70a91bc0f80001e2184300010c90e62a449d88c90bc9e, 0x4e03f01d0029f2b7820d0a030a04710fa5241013c17962e0815ea465d422d318515e6a0ad681f6720c87e88a69407c0004e0a411d3d0490aa198172b801cb7852a8c03a11a32488050011120f22144488991823247123263, 0x4f0988a185155c3d41d2f10a00123248848c1ecbcaea448c5c4582803e3a07db390643481cc442fc0b522a067fa074003846f83041900009c148020474f4ae23207b0a01242a86605c0395328a5f651ca114027c2909e916, 0xfc900bca460f607e372442ee1e1a201f00085547960490cd40f80009c1480e8474f41255c0554c61f40ca82b5a1981700e5bc295460c3005428102bd082a055328a5f651ca114027c2909e9164e03f0710181f4a4a7c840, 0x4c61f40ca82b5a0102828a0cc0b8072a65f651ca114027c2909e9164e03f01d4f95bc106850185023887d2920809e00100604ca3061a462f21ed9e98262e2b9788540a607c2c46e1a82166090ab2a4488e1132324600f800, 0x5701543302e01cb7820d0a030a055328a5f651ca114027c2909e9164e03f0710fa5241013c03a0a0011412630fa0640100648c1ecbc82615ccf5461829ee0c40e83703f1bc5ba4019923912002000138290474f41255c055, 0x13c68c1000003207cd24c39c68880f8000cc6607901d30a129d404c24007c0002e3307ce1401d0000640ea430320025d81d31c074004e598c88c0e800976064c701900138e622220320025bd9500c0002705208e9e824cf9, 0x3b00dc9b8b0628da42203908c0dc0009e010bf4230000486b81c80085104cf90a796d3826fa2b06e000a22d14105e816cc3487314f91690640b4000977da0c8000f259e888cb02d8507b01680012efd01680000608010000, 0x5d431d2018291c890792ad4780b96f0200fe4e55201d06e089438b63d8af614044160e562c8eb0440003a88b5d41100004e2721fc100f205c0882208b3143ad5ec287501181100016a434230000102795a844000138791b2, 0x288b4428a53410b3c1d2f10a09183d9795d42b92033d478ab4c148e4483c8851122264608c91c00c07c1007f05a2a4130225173dc0f8000080b95317962e088110000091bd2018291c890140200fe0880e8e404400027246, 0x3040dc558220004288991206e00029144b5a844cb4b62dc8d59f3500d00b40001d0960880004e0a4012378b708e9e824ab80aa1981700e5bc106850185033e55328a5f651ca114027c2909e9164e03f0710fa5241013c002, 0x1382901f8c8012378b708e9e95c0490aa1981700e502b7820d0a0313e55328a5f651ca114027c2909e9164e03f0710fa5241013c002288b45042cf0a2a081007f5483fc112282d418472220b303c08e1192300b6450be, 0x2804f85213d22c9c07e0e21f4a48202780045e93114450408816a281981ac0e8d59868d00e800450660172d10a36b50885f98a8111a81d69c6700e8005056b65d82d423318224b646a0b4002a758a8a4220001ab3111a02d, 0x1b71047c81e000148272430ec691a83430b841c99b17112118000821521a8198001aa0cd1602200014823a7a092a285680500a0002705203f1900246f16e11d3d0490ab3e55c06605c0396f041a1406140aa6514beca3942, 0xb5a844c10474f41242a86605cae0072dea141040c2815a214529cf706282167aa6514beca39422804f85213d22c9c07e0e21f4a482003a5e2140e808f11c7bc1982f1ac0781007f2730240f00091c11a6ba41344d3c2e01e, 0x5bc106850185033e55328a5f651ca114027c2909e9164e03f0710fa5241013c002288b4428a532f4989560045056b6378b703f1900e8055173dc14877305239210721405d11e02242207a604bb45aa925b00500014827282, 0x8f09183d97915c584c10539d93ac0e8284488cc790372304648e5951c87cccc01e42288cb4cce0647ec680a902009a7ba8b0040025acb12da1a59c81e00130442d9506e4708c11903a0002705208e9e824ab80aa1981700e, 0x242028050000a81600e80048c4bc702ea61e0f4028000a4138280045056b423a7a092ae1452fb0ab3e4a38662840b807140502a996f13e0834285213d22c9c07e0e20740607d2920809e0011442f4b45040514a60142a058, 0xa0008315370c8b0983b06564198362ce4102104814104a93d4983f1da38c568fe00b1923c10103b1bc6600a1c88a00f4bc07035c0fb0e0040005a92903e000950a01b20e18701e0002d40500a00003c0500a0000902f0ca, 0x3de73888433052000041b804c0000101602a2869652b0fa93c058ad0080b24d01e088078000ef6c4078000a102d4b29587d49e02c0281202a93405146026a95601c1146b78050001dea64050000a49e8028000a413802282, 0xfa9e80901602a93c0594a5056b42b43313ecade405d128cf0198000a41393d10f100c35928af19e56d439831d86501783205e00001832064000041bd064000018916ca0bc0005209c00850a7a02454c0baa404c7ecea82d, 0x2380a47f8601c87bce71100e73ba7687a05e0d82181c860078000528c80f0148ff1da078c10021423d29652b0fa9e80901602a93c0594a1c42b5415ad0acc383182f0663ed92983678ccc2e82f0001482703c1423d29652b, 0xa594ac3ea4f0162b54123c1ae07c78c6403c0cc66100454078000ed45032c7235d05e0cc000b52420bc0005209c3b40101602a2869652b0fa93c058d703e078c10044783c6320b74f4048a981791c215172420780dc8c119, 0x1429e80915302e7fcc61d90940b4261ef39c4402804a000148270a14f4048a98173fe630ecc340a0001144cb99489c2600000612825000010c0425000074379af8460002d49703a0003bdb0833000012378b70040580a8a1, 0x5206c0046f03c280910ed0082dc0101602a2869652b0fa93c058ad20034d1d12506660a4704609538017cdf1ec1303982f000390258ca05e1441780016a1442880001e144288000481442880018c47dae05100014827002, 0x2a605c0c8320fea90168299bf38115cce96c88c1780009c4e4168000a413a3781e1400105b8021429e80915302ea081783c19806c7202d4400c83f93905337e700f63bc3dc7381b0000215d8290000111422691c60a4d01b, 0x7893a939460861742332e6984ec038000484d023000a594ac3e8a100a0599d3c5086254230430001385f8460000217a8430002d48a83c0003bcc3036000284028122a605c1b0430390c00e00009c7381980024428402812, 0x5056b42b05d06ccb9e813b0de3ac4e04306c00077bac0860001216206c0005080502454c0b8320fe0b61a83100003cd880f0000080e1821423d29652b0fa0140901602a93c0594a1c454c0ba82b5a15a1803106c01ce0aa6, 0x1b0fc9bb1fb16533a5aa2300e0000201b8c89187680202c05450d2ca561f52780b15a3817503a2500140781e2451bc5018291c8907901216e0a0179ef2a605c199100a00c6381aa9bf38038a9d06e4608c91c00c3d0a50e2, 0x744a00397c026a99529c100e00001004037191230ed02c05450d2ca561f52780b15a3817503a2511bc0f0a0305239120f200a0485b82805e7bca98170664400e1220a137e7022b0e2a747a14a1c401c07aa64120d99d151, 0x62c018001270143b5415ada594ac2b13b0ded199008a03c001415ad0448465fa2d47f2d66723a0360011000f01e00275cec98490d144c101e0000101602a2869652b0fa93c058ad1e80140914a0083b47101b8c8918702ea, 0xcb616c94634e0100000201401c0e8048f0918b09825d40e80b015a594ac3ea4f1c02dc2a0a11e80140900b294388768ad2a605d415ad0aca76442241e40dc8c11923801aca8e43de0cc8801c61e1b40f32f264d182e888, 0xe00000cae00e000020060000903380400000850d2ca560587a0050fa0540924f016528050e200804d532a53820080000201401c0ec788dc0105ba460a8ba8b085301e06c50816a594ac3ea4f016014090151e88241e24e, 0x120ae00281c1ee39c0e80009c7780e0001e804c17070142ae16080ea14295533005fe3880d813000148270b30360002900e01c0004f08d0260005a91d01e0000202a012000048040080000300b01600000aaf01600003007, 0x99d361168430000110c03c0009111ace49b08f01b0001068a015031001336662270540000ec9a0043c80f0220500003309057001423a673de0cc880310440000301e03c00244c8f45d1b92221b0972380f0004ce0b43f866, 0x9da0f11a4789828fc1d4d84808b82601d00001a4c84c00036823024074379ab83a00000805c8e1fe3080780701333a7723945a0d41b4789828fa3683c08636823024074379ab84a000090370240002d49584600139123240, 0x1a4485100001a4784a0000c479066120ae002a67b2a0a0150320fe0b4f78332210d41480000f3b27583c0500000ec660cc2415c0050fe0c93382d0520086100f00e024058ff05020c18a1399b3325ec8e0948841ac76, 0xa80f02b05b48c3c51e02f05e0002b8568dc9002d80042b3aa62a128ef1f9118579308e51d2750ae0023585746215c0011a8ce15c004c59c888c2b0008ed30d110540000086100f1b41192201f8dc280298001ae07daa81f, 0x448c8500548dc0f014cc548c88e670290000101482900015a7248848a86671029000018798220000080581d8c8a76440311e40881b9182324701482f06b2d11101d0000081884a0a23c8330905700142380701202c11053, 0x99c8f42980000407414066120ae0028474ce3080780b8c92201482f062368230f20a21280fa322442826a46e0327bc199100a13826fa2b03e000188070121501e05698a91911ce505e0000100b9100c4250518c801c04cd5, 0xe0251da2f99d3951a83c8f11b51f05d00020c772130e71e82e0000a21291705b0003fc010280cc2415c00508e99c038090623c82884a0448b9191228dc12c399ef066440284e09be14c1aa3d99d3951a8500008d11cc76, 0x941447929d0cc2415c0054cea90131fb46007e5d9ef0664421981f000138ea81f0000086100f00e0240581d05007c7f85091c16c4185c99b3325da3b4841741ac769da8e41e23407533a3c4d847e074002210ba17400002, 0x246a501d0000680e81a0000740f81d00027aa601f00027aa581d0000680e81a0000204f54d03a0002701a03400026d4e0340000986603a241452a928a2f00d0130000080eaa408807e5da3a0b81440e80000402e44031, 0x1f0068000524f60740001a03a0680009103a0740001d03e0740002b4d207c132d517b3c94301f00013e8d026000136a281f0000740e80009b46c0e8000340740d00003a07c0e80009f5200f80009f51c0e8000341380e81a, 0xa81581e02b0009a1502465d40f4970de616098000581ba4b43a30a03e0002708403a000021ea02a000292b20260000981a02a11c1f80502c1255c0e20aa9e43300c01c03000052a620580001602a0540028a0920695481d, 0x1a649a3735442a118000da08c0902682400038097b5709a0007783e07c000500d92540e18483a000030310640cc24009030a6e04c7127960cc1d0402549e38c7f00203a3092400f00e02405c6e91c07c188513f840232026, 0xcc24009030a6e04c7127960cc1d0402549e38c7f01d0b92ee66ccc45e1742683509e0000100b063238418ff18403c038094728b23683c4691e26082408d3611fcce9c89182680001e1192004c08c0007784608c0011723a, 0x9992f64704d06a8841224499d3b916a359b13911e01e00000805c8e1fe308078070131e260a3e08c0923683c9c93612322d99c090000644ce6302ac4e0bc000271d90aa00266ccc3e0140000020160c64748810603031064, 0x3c070120453b51b41e12c9b0f00de287306f8dfa8460480000216308c0002713c08a000250831dc0c5529c05c602c03c4e1be6f20acd832506c1204508cfbc120000085302300000d0481200054800805c9003c20c18ccd, 0x2419033030a6e04c71279120c1983a0804a93c71aa51fc1b17210507c70171aab03ab38a0ac94cab00010c20b201c0aa484ce03c0480b0741284183109f220192a405a1347f8358d47f10984c0a1336660264431e12205e, 0x12004a9bb0660e82012a4f06004c712791c63f92401d1840e95286c4cab00f0ae32082882805900e026270453b6f8e6c13120e0f11a85f75f18d9994908a000270890be0002927f0a00000415808c00077a7307c00006062, 0x4cab001583a048128f08a21060c427ac75c7220192a405a7008204d1fe0f81ac6a3f884c264cd99809910c7803e1780f0460f81146f9bb8da0f06e4d870c76c5c08c82b08402004000010c88040011e00100f01818832066, 0xa05c182a30d811c09ace5265040780001412471aa8120198320700c4a4c600410234287d0180180000100701202c0780c0c4190090664ce1b124023a6e2401830760c04d6720802a0747114104aa953ca4f0b2308718fe, 0x2c034078499f2aa0480660c81881700e502a996f0fa2ac5680c0050000fd4501a01803412b0760c82006800122b20068000a49dc06000014030a980501e05d51847046a2946a8e60ec18068050000500680d000028a98f4, 0x14034078499f2924480660c81881700e54c0fc0100701202d221770f004825083062172444cd9992ec2e8358ec8d0090000040100503f02c0140680f0933e5248900cc1903102e01ca98afa480e45d1968120000280283f, 0x94238f983314004c140200fe0b6048120001d1240382e657cbab2d026000094780040100503f02c0140680f0933e5248900cc1903102e01ca98afa480b60c409cc10981d0ba87b2f2cc40900046c40260a3202600002005, 0x80140500d01e1267ca491201983206205c0395303f02c008090831e41282d8a053a04c1bd952304708c8120000100280a01a03c24cf9492240330640c40b8072de07e059531562b40614628b9ee008058ee0252201882a, 0x128b23683c4691e00ecd847e10e722a448d3940e8000048b85b84c03a0002705a034000418ee0c8188471d03de0542e017000190310200fe0b604815000008038090161282dc6491004d20056078050004768da8f809800, 0x160c6444bb0ba07c002a40892ec0f0000040480a0830080140500d01e1267ca491201983206205c0396f28c5160fc0b2a62ad3dc0bccc99a0741aa210160c64400701204c1e4e4086919524e50260000100b0280c644007, 0x1ef0340e0000c8189538a73fe1541182300013811823000278118230002a011903b1808c00201346772060230000480e8350040504180400a0280680f0933e5248900cc1903102e01cb794628b07e059531569ee05e664cd, 0xcc54c380a552604c0000400a0280100b07e0340b00f0933e545a8c492240330640c40b8072a65bc55a7b81202820c188ee91005e66ccc0340741aa210271e00f01f0fe0b411cbd040072774ce45a0d8090000c81880e075, 0x4901acb79006203440e8000040100281202699c7a00c9f2925802ff3c24500501454c1c14981b2be190040185241013c28a184920500722e835d88817000a21748140000205c808000014050131201092da4952624809800, 0x64e82500002c18c881073b4124ee427336662210480023d46646e0900000200801409a671e80327ca49600bfcf09140140515307052606cafa8a1849201e9781bcc4c0f80000801409a671e80327ca49004a286100a, 0x23807c0f4b2b3165c78c784892f4162e2514309243116e8084240c58b4da01c8aa0680840000402699c10002018a28610705261903100a49041c1285f006c4c1d80300000c13003000279250260001389982500001812806, 0x1843346702104a0840012727654437b7575641c128000240080200502699c7a00c9f2925802ff3c24500501454c1c14981b2be190040185241013c00b02e12818c8803a1303a8621ee384418ee0e68ee5d80300c0dc8c119, 0x1deeec1300009c27c1280000405c250831dc0480200502699c7a00c9f2925802ff3c24500501454c19004070526061490404f006caf80b0632200e80606e4608c91c09807c3981e965662cb8f18f08ee5da440412f470a8a, 0x4f006caf80b02e12818c8803a1300f8f18f0018418ee24ea28610624908ec3a8f71c21ce5dccd99873c0182104a1a032b2d2a2361b980300007801004026031450c24ce1c14980a490c418c93a1d00941d82672648012800, 0x4921c1498640c402804002016c017f9e10284500c29254c1000da782be05c250830623ba4401d09807c78c780488ec398039761fc018000040480200502699c7a00c9f2925802ff3c24500501454c1900407052606149040, 0x1e8190310c00141c14981154c0327c80549202285041030a482027800402c01c8e0621457fb0003657c0ec648dc8ed232070ea8965d8200fe912160060000100501202699c3829300742801800008014090134ce3d0064f9, 0x524a99802ff08006d3c15f00c5dc2c0781b4c480300000802809a670e0a4e850f40c81886001154c0327c805492020208185241013c00201600e470310a2bfd8001b2be076320065d407c038090ac1501e00600001009a67, 0x200400004e0200400004e14e7fc0600c000764e74080180005a8080100003a248070b79532cc14824d37a70a2c5ccaf97565a020000038dc0100280201492009a670183d0320705153e404062526309248c008204685018, 0x1e51b956a4446c16232232010064471f30193826f810053351158080000100280a00c034078499f2924480660c81880100b0072381700e5bc0fc0b2a62ac5680c46e488ab41885146d1900c9f31e42394ea8c5173dcfd8d0, 0xa23ca372ad00e024471f30e60cc0601505f1908023a0453826f85306a8f6674e546a0300000400a0280300d01e1267ca491201983206205c0396f03f02ca98ab15a030a3145cf75f651ca114027c0080580391c0c425051, 0x100301501a03c12e3229d0321501b8200fe0b41183c23007262856232ba913a3c2392d25f4e045765414802000020020050140180680f0933e5248900cc1903102e01cb781f81654c558ad018518a2e7b80201600e47031, 0x1400002c8801200002c980100000280100c00000c9c0020000200b00a00001a8200800001257006000010070160240200a00a00d56c6e91c0c47904a00c0fc0681601e1267ca8b518924480660c81881700e54cb78ab4f7, 0xc0100500801e4c4880621442a0570780440000400e01c000040980400000406203c0000b44a0380000b48c034000010151980580000a030058010020015100b0180000500b4521e63800b0000140102701600001215, 0x20093a8120000440180a8e600c0000b476044000019aa0300000446401400005022012470070080000380c00e0000100a0069d63322c4771cc0380000a01003802014044188f20a215d1d03c4eb19a61a390e689e5b004, 0x8e001c0000300e00c0000500c018000010151ac03000006014028000248e40280000c0200480d01c03c0802a1e40dc8c1192396540280c00604c0a0020060000121200400008cc0028000050118e804c000030248ac01800, 0x8020060040000b0e600c000021e40080000301e0080000200a004008000032d80080000c00c0100200000c020030000125c80400001c022440080000880a]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3
private theorem chk_0 : checkSymLeaf 666115 1624864 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 2030 91 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 666115 1624864 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
