import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def autsA_0 : List (List Nat) := [[0,1,2,3,4,5,6],[1,0,3,2,4,6,5],[2,3,0,1,4,6,5],[3,2,1,0,4,5,6]]
private theorem hmA_0 : autsA_0.all (isAutWord 7 746529) = true := by decide

private def autsB_0 : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,3,2,5,4,6]]
private def specs_0 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (2,1)]
private theorem hmB_0 : autsB_0.all (isAutWord 7 105120) = true := by decide
private def ptags_0 : List Nat := [0x3306300047063000270630000f063, 0x71063000650630006306300053063, 0x1000f18b0007c6630006e66300073663, 0xc00f28b1c02b18b1003918b1003518b, 0x1000f38b1c01b28b1c02728b1400f28b, 0x4d6710005d47101403548b1002d38b, 0x59a7100051a710005d8710005d6710, 0x5dc7100051c710004dc710005da710, 0x5e0710005de7100051e710004de710, 0x5e4710005a471000564710005e2710, 0x51481000568710005a671000526710, 0x5d8810005d6810004d6810005d4810, 0x4dc810005da8100051a810004da810, 0x5a481000564810005e2810005dc810, 0x568810005a681000526810005e4810, 0x5e2910005dc9100051c910005d4910, 0x526910005e4910005a491000564910, 0x596a1000516a1000568910005a6910, 0x568a1000526a10005dea10005d6a10, 0x5a6b1000526b10005e0b1000520b10, 0x59ac100055ac10004dac1000568b10, 0x568c10005a6c1000526c10005dac10, 0x5a6d1000526d100059ed10004ded10, 0x59ee100055ee100051ee1000568d10, 0x5e0e10005a0e1000560e10004e0e10, 0x526f1000568e10005a6e1000526e10, 0x5a70100052701000568f10005a6f10, 0x456618005946180045461800569010, 0x598618005586180045861800596618, 0x45c6180059a6180051a6180045a618, 0x45e6180059c6180055c6180051c618, 0x5e261800520618004606180055e618, 0x526618005e4618005a461800564618, 0x4948180045481800568618005a6618, 0x4d8818004588180051681800456818, 0x45c8180045a8180059881800518818, 0x564818005e2818004608180045e818, 0x5a681800526818005e4818005a4818, 0x4d4918004949180045491800568818, 0x498918004589180051691800456918, 0x45c9180045a91800518918004d8918, 0x49e9180045e9180051c9180049c918, 0x564918005e291800460918004de918, 0x5a691800526918005e4918005a4918, 0x596a1800556a1800516a1800568918, 0x526a18005a4a1800564a180049ea18, 0x520b1800460b1800568a18005a6a18, 0x526b18005a4b1800564b18005a0b18, 0x4dac180045ac1800568b18005a6b18, 0x460c180059ac180055ac180051ac18, 0x5a6c1800526c18005a4c1800564c18, 0x564d18004ded180045ed1800568c18, 0x568d18005a6d1800526d18005a4d18, 0x460e180059ee18004dee180045ee18, 0x5a6e1800526e18005a4e1800564e18, 0x526f18005a4f1800564f1800568e18, 0x527018005a501800568f18005a6f18, 0x4585200045652000569018005a7018, 0x45c520004da5200045a52000558520, 0x4605200055e5200045e5200055c520, 0x5e4520005a452000564520005e2520, 0x49472000568520005a652000526520, 0x4987200045872000516720004d6720, 0x49c7200045c7200049a7200045a720, 0x5e27200051e7200051c720004dc720, 0x526720005e4720005a472000564720, 0x4589200045692000568720005a6720, 0x49c9200045c9200045a92000498920, 0x564920005e2920004609200045e920, 0x5a692000526920005e4920005a4920, 0x564a200051ea2000556a2000568920, 0x568a20005a6a2000526a20005a4a20, 0x5a4b2000564b2000520b2000460b20, 0x45ac2000568b20005a6b2000526b20, 0x460c200055ac20004dac200049ac20, 0x5a6c2000526c20005a4c2000564c20, 0x564d20004ded200045ed2000568c20, 0x568d20005a6d2000526d20005a4d20, 0x5a4e2000564e2000460e200045ee20, 0x5a4f2000568e20005a6e2000526e20, 0x52702000568f20005a6f2000526f20, 0x5946280055462800569020005a7020, 0x558628004586280055662800456628, 0x59c6280045c6280045a62800598628, 0x564628005e2628004606280045e628, 0x5a662800526628005e4628005a4628, 0x556828004568280055482800568628, 0x45c8280059a8280045a82800458828, 0x45e8280059c828004dc8280049c828, 0x5e4828005a482800564828005e2828, 0x556a2800568828005a682800526828, 0x564a280059ea280055ea2800596a28, 0x460b2800568a28005a6a28005a4a28, 0x568b28005a6b28005a4b2800564b28, 0x5a4c2800564c2800560c280045ac28, 0x5a4d2800564d2800568c28005a6c28, 0x55ee280045ee2800568d28005a6d28, 0x5a4e2800564e2800560e2800460e28, 0x568f28005a6f2800568e28005a6e28, 0x5d47300055473000569028005a7028, 0x558730004987300059673000556730, 0x55c7300059a730005d873000598730, 0x564730005e2730005607300059c730, 0x5a673000526730005e4730005a4730, 0x5e2a300051ea3000516a3000568730, 0x5e2b3000568a30005a6a3000564a30, 0x568b30005a6b30005a4b3000564b30, 0x5a6c30005e2c3000460c300045ac30, 0x5a4d30005e2d300045ed3000568c30, 0x59ee300045ee3000568d30005a6d30, 0x564e30005e2e3000560e3000460e30, 0x5e2f3000568e30005a6e30005a4e30, 0x5e303000568f30005a6f3000526f30, 0x5dea380055ea38005d6a38005a7030, 0x5e4a38005a4a3800564a38005e2a38, 0x520b3800460b3800568a38005a6a38, 0x5e4b38005a4b38005e2b38005a0b38, 0x49ac380045ac3800568b38005a6b38, 0x560c380059ac380055ac380051ac38, 0x5a4c3800564c38005e2c38005a0c38, 0x45ed3800568c38005a6c38005e4c38, 0x5e2d380059ed380055ed38004ded38, 0x5a6d38005e4d38005a4d3800564d38, 0x55ee38004dee380045ee3800568d38, 0x5e0e3800460e38005dee380059ee38, 0x5e4e38005a4e3800564e38005e2e38, 0x5a4f38005e2f3800568e38005a6e38, 0x5e303800568f38005a6f38005e4f38, 0x569038005a7038005e5038005a5038, 0x5e4a40005a4a40005e2a40005d6a40, 0x5e4b40005e2b40005a0b4000460b40, 0x5e4c40005e2c40004dac400045ac40, 0x59ed400055ed400045ed4000568c40, 0x45ee40005e4d40005a4d40005e2d40, 0x5e2e40005e0e4000460e40005dee40, 0x5e3040005e4f40005e2f40005e4e40, 0x460b48005e4a48005e2a48005e5040, 0x460c480045ac48005e4b48005e2b48, 0x5e4c48005a4c4800564c48005e2c48, 0x5e4d4800564d48005e2d480045ed48, 0x5e0e4800460e480049ee480045ee48, 0x5e4e48005a4e4800564e48005e2e48, 0x5e3048005e4f48005a4f48005e2f48, 0x5a4b5000564b50005e2b50005e5048, 0x5e2f5000568b5000526b50005e4b50, 0x526f50005e4f50005a4f5000564f50, 0x565058005e305800568f50005a6f50, 0x5a705800527058005e5058005a5058, 0x5a4d6000564d60005e2d6000569058, 0x568d60005a6d6000526d60005e4d60, 0x5e5060005a506000565060005e3060, 0x5e2f6800569060005a706000527060, 0x526f68005e4f68005a4f6800564f68, 0x564f70005e2f7000568f68005a6f68, 0x5a6f7000526f70005e4f70005a4f70, 0x5a507000565070005e307000568f70, 0x569070005a707000527070005e5070, 0xa106201099062010910620108906201, 0x89462010b9062010b1062010a906201, 0xa9462010a1462010994620109146201, 0x9c46201094462010b9462010b146201, 0xbcc62010b4462010ac462010a446201, 0xbd862010bd462010bd062010b506201, 0xa9882010a1882010998820109188201, 0xbd082010bcc82010b9882010b188201, 0x9c4a2010944a2010bd882010bd48201, 0x9c8a2010b44a2010ac4a2010a44a201, 0xbd4a2010bd0a2010bcca2010a48a201, 0xa44c20109c4c2010944c2010bd8a201, 0xbd8c2010bd4c2010b44c2010ac4c201, 0xb5222010ace22010a4a220109ca2201, 0xa48830109c883010bdaa2010b562201, 0xbd483010b5483010bd083010bcc8301, 0xa1ca301099ca301091ca3010bd88301, 0x9c8a3010b9ca3010b1ca3010a9ca301, 0xb50a3010bcca3010acca3010a48a301, 0x944e3010bd8a3010bd4a3010bd0a301, 0x9c8e3010b44e3010ac4e3010a44e301, 0xbd0e3010bcce3010acce3010a48e301, 0x9ca23010bd8e3010bd4e3010b54e301, 0xb5623010b5223010ace23010a4a2301, 0x920c4010bdaa3010bda83010bd66301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010bd0c4010bccc4010ba0c401, 0xbcd04010a49040109c904010bd8c401, 0xbd504010b5504010bd104010b510401, 0xbdaa4010bda84010bd664010bd90401, 0xaa4e5010a24e50109a4e5010924e501, 0xa48e50109c8e5010ba4e5010b24e501, 0xb54e5010bd0e5010bcce5010acce501, 0xa452501094525010bd8e5010bd4e501, 0xa49250109c925010b4525010ac52501, 0xbd925010bd525010bd125010bcd2501, 0xb5225010ace25010a4a250109ca2501, 0xbdaa5010bda85010bd665010b562501, 0xa25060109a506010925060108a50601, 0x94506010ba506010b2506010aa50601, 0xa49060109c906010b4506010ac50601, 0xbd906010bd506010b5106010acd0601, 0xb4526010ac526010a45260109c52601, 0xbcd26010acd26010a49260109c92601, 0xbd926010bd526010bd126010b512601, 0xb5226010ace26010a4a260109ca2601, 0xbdaa6010bda86010bd666010b562601, 0xa25070109a507010925070108a50701, 0x94507010ba507010b2507010aa50701, 0x9c907010b4507010ac5070109c50701, 0xb5107010bcd07010acd07010a490701, 0xbd907010bd507010b5507010bd10701, 0x9c927010ac527010a45270109452701, 0xb5127010bcd27010acd27010a492701, 0xbd927010bd527010b5527010bd12701, 0xb5227010ace27010a4a270109ca2701, 0xbdaa7010bda87010bd667010b562701, 0xacd28010a49280109c928010ac52801, 0xb5528010bd128010b5128010bcd2801, 0xa4a280109ca28010bd928010bd52801, 0xbd668010b5628010b5228010ace2801, 0xa4a290109ca29010bdaa8010bda8801, 0xbd669010b5629010b5229010ace2901, 0x6a88311062883110bdaa9010bda8901, 0x6ac8311062c83110828831107288311, 0x7b083110730831107ac8311072c8311, 0x628a311083c83110834831107348311, 0x6aca311062ca3110728a31106a8a311, 0x73143110734a31107b0a311072ca311, 0x8354311073543110931431108b14311, 0x7316311094143110ab9431108b94311, 0x73563110ab1631108b1631107b16311, 0x941e3110abd6311093d631109356311, 0x728c41106a8c4110628c4110ac1e311, 0x7acc411072cc41106acc4110828c411, 0xb314411073144110734c41107b0c411, 0x94144110b3944110835441107354411, 0xab1641107b16411073164110b414411, 0xab964110ab56411073564110b316411, 0x73145110ac1e4110ac1a4110abd8411, 0x94145110b3545110835451107354511, 0xabd6511093d65110735651107b16511, 0x835461107354611073146110941e511, 0x735661107b166110731661109354611, 0x941a611093d6611093966110b356611, 0x73544190bb14419073144190941e611, 0x7b16419073164190bb9441908354419, 0xbb964190bb56419073564190bb16419, 0xbb9a4190bbd84190bb984190bbd6419, 0x6a8e5190628e5190bc1e4190bc1a419, 0x7b0e519072ce51906ace519062ce519, 0x73565190bb1651907b165190bb14519, 0xbb9a5190bbd85190bb985190bb56519, 0xab14719073147190bc1e5190bc1a519, 0xab5471908354719073547190b314719, 0x735671907b16719073167190ac14719, 0xabd67190b3967190ab9671909356719, 0xb39a7190abd87190b3987190b3d6719, 0x72906210b41e7190ac1e7190ac1a719, 0x83506210731062107ad062106ad0621, 0xbb946210bb1462107314621083d0621, 0xbbd86210bb986210735662107316621, 0x73148210bc1e6210bc1a6210bb9a621, 0x7b16821073168210835482107354821, 0x941e8210b3568210ab5682107356821, 0x6ad27290729272906a9272906292729, 0x735472907b1272907ad2729072d2729, 0xa3d87290735672909c1472908354729, 0xb354929083549290735492907314929, 0x7b16929073169290b39492909b94929, 0x6a92831062928310a35692907356929, 0x6ad2831062d28310829283107292831, 0x7b128310731283107ad2831072d2831, 0x9b16831083d28310835283107352831, 0xa39493109b9493107314931093d6831, 0xa3569310735693107b1693109c14931, 0x6a92839062928390a3d89310b396931, 0x6ad2839062d28390829283907292839, 0x7b128390731283907ad2839072d2839, 0xa314839083d28390835283907352839, 0x9b568390735683907b1683909b94839, 0xb314939073149390a41e8390acd6839, 0xb3949390b3549390835493907354939, 0xab1693907b16939073169390b414939, 0xac1e9390a41e9390abd893907356939, 0x7316941083549410735494107314941, 0xab56941073569410ab1694107b16941, 0xb3d69410abd69410ab969410b356941, 0xb39a9410b3d89410ab989410b556941, 0x421020003a1020b41e9410ac1e941, 0x621020005a102000521020004a102, 0x539020004b902000439020006a102, 0x5c9020004c102000639020005b902, 0x6e1020006d9020006d1020006c902, 0x521820004a182000421820003a182, 0x3b1820006a182000621820005a182, 0x5b182000531820004b18200043182, 0x4b982000439820006b18200063182, 0x4c182000639820005b98200053982, 0x6d1820006c9820005c98200054182, 0x4ba0200043a020006e1820006d982, 0x4c20200063a020005ba0200053a02, 0x6d2020006ca020005ca0200054202, 0x4bb0200043b020006e2020006da02, 0x4c30200063b020005bb0200053b02, 0x6db020006d3020006cb0200054302, 0x5cb82000543820004c3820006e302, 0x6e5820006dc8200065b8200065382, 0x5a10a0005210a0004a10a0004210a, 0x4a90a0004290a0006a10a0006210a, 0x6a90a0006290a0005a90a0005290a, 0x5b90a0005390a0004b90a0004390a, 0x5c90a0005410a0004c10a0006390a, 0x6e10a0006d90a0006d10a0006c90a, 0x5a18a0005218a0004a18a0004218a, 0x5418a0004c18a0006a18a0006218a, 0x6d98a0006d18a0006518a0006c98a, 0x53a0a0004ba0a00043a0a0006e18a, 0x5420a0004c20a00063a0a0005ba0a, 0x6d20a0006520a0006ca0a0005ca0a, 0x4ba8a00043a8a0006e20a0006da0a, 0x5428a0004c28a0005ba8a00053a8a, 0x65a8a0006d28a0006ca8a0005ca8a, 0x5438a0004c38a0006e28a0006da8a, 0x6dc8a00065b8a0006538a0005cb8a, 0x65212000542120006e58a0006e50a, 0x43a920006e2120006da120006d212, 0x4c29200063a920005ba9200053a92, 0x652920006ca920005ca9200054292, 0x6e2920006da9200065a920006d292, 0x65b92000653920005cb9200054392, 0x5421a0006e5920006e5120006dc92, 0x6e21a0006da1a0006d21a0006521a, 0x6531a0006cb1a0005431a0004c31a, 0x5439a0006e31a0006db1a0006d31a, 0x6dc9a00065b9a0006539a0005cb9a, 0x543a20004c3a20006e59a0006e51a, 0x6dca200065ba2000653a20005cba2, 0x4bb2a00043b2a0006e5a20006e522, 0x4c32a00063b2a0005bb2a00053b2a, 0x6d32a0006532a0006cb2a0005432a, 0x543aa0004c3aa0006e32a0006db2a, 0x6dcaa00065baa000653aa0005cbaa, 0x543b20004c3b20006e5aa0006e52a, 0x6dcb200065bb2000653b20005cbb2, 0xc000000040006e5b20006e532, 0x440000003c0000003400000024, 0x6c000000640000005c00000054, 0xbc000000a40000009400000084, 0xf4000000e4000000cc000000c4, 0x1440000013c0000012400000114, 0x17c00000174000001640000014c, 0x1c4000001ac000001a400000194, 0x5640000055400000334000001d4, 0x59400000584000005740000056c, 0x5bc000005ac000005a40000059c, 0x5ec000005e4000005dc000005d4, 0x62c0000061c0000060c000005fc, 0x7740000067c0000067400000664, 0x7ac000007a40000079400000784, 0x7f4000007e4000007cc000007bc, 0x894000008340000082c0000080c, 0x8bc000008ac000008a40000089c, 0x8f4000008ec000008dc000008c4, 0x91c000009140000090c00000904, 0x9a4000009940000094400000934, 0x9cc000009c4000009b4000009ac, 0xa1c00000a0c000009fc000009e4, 0xab400000a5400000a4400000a2c, 0xadc00000ad400000ac400000abc, 0xbcc00000bc400000bb400000aec, 0xc1c00000c0400000bec00000bd4, 0xce400000cdc00000cd400000c2c, 0xdd400000d0c00000cfc00000cf4, 0xdfc00000df400000dec00000de4, 0xe2c00000e2400000e0c00000e04, 0xe6400000e5c00000e4c00000e3c, 0xef400000ee400000e7c00000e6c, 0x100400000ffc00000ff400000efc, 0x102c000010240000101c00001014, 0x10640000105c0000105400001044, 0x108c000010840000107c00001074, 0x110c00001104000010b4000010a4, 0x11440000113c0000112400001114, 0x11740000116c0000116400001154, 0x119c000011940000118c00001184, 0x11cc000011bc000011b4000011ac, 0x1214000011f4000011ec000011e4, 0x12340000122c000012240000121c, 0x12540000124c000012440000123c, 0x12740000126c000012640000125c, 0x12a4000012940000128c0000127c, 0x133c000013340000132c00001324, 0x135c000013540000134c00001344, 0x136c00001364]
private def c_0_0 : List Nat := [0x102ed8400016af0fe22c489ed9b825c44002b6d90b7d88c1b624000a493d880c46002e65abaf788310e220009d478e2100156ebd2f2c400013a913af40013a904ab6002add7a4ea9d40056db216fae609315620189e1f, 0x65f8bc0030e5b03cd75aec2143c88a2f0c5c000b296852f8b4002d961e46316000c44aa954b5f0740f1b462b001889552a9c52d37150000520adab62900189ee6e2800188b136270015b6e6040c4b8980027515644d3de25, 0x2b38c0000f31ecb8b1a0005dedc48c6226023d87a957502c316fe323362b55134933d8cc002764fa3cb19000c44a4575e306043dd8530c2b03d56ce3100059716a975365556c2a2c5cc5c7919b5df8bf18000612c1cac157, 0xc399919ec6e001b8e2cc44aa954b33052bbd8095764c66d5132c33d8d5a4a816182b7196360003d8ac2d9c6a000b2e2d52ea6d710f3c66001b8e31c59889552a9230ccc14aefc6659716e3052ea6d53634336c1d97b30, 0x5622b44b30ec6f8f71f63f00020840b30c7c001873321058ef1e19cc72cbd5cb002b38f40008133867841acec780019832d10667b1c63a2a75ed4be3b000aecab639660208ceacfc74000ce154102ae71c8001066795de38, 0x336a89530822aaa1d4be40abc030000f7c658899315964ecc00628d228c384b2b25622100600010455543a97c81906af2b256203006000c8024eaf563abf58720800c81907200004eb577208004eb57320000502c3058632, 0x18ff213720842b48aa7ac7e000218ae22c9ef210000822b08a279c7e00183308c66b63170f4c6c002bd9682ceda5b503c2cca6b198004eb5f7180006e38b311630c66c0b1b63f018c28abe3564ca98cd80c00188b1900c, 0xb3ec340059cb3f692d05a2b3e0016ea9207391800275b2764c0027f5718db10b0e62854d6ee242cad93222a95561041e02b66b914003646c60eb220005b0c3ac8591544c52cae3fb28b4721b140009d6c96430009d6ca594, 0xc898fd54e48000b4d6b0ab62625849dbe6c8d8d54aaa07591c005ccb48aaad2000b98acd54da4001682d236e15a4553d0456da2b08a2b3566002d00446da2b08a0464f36900036b6d8112d0000b7f886d3e462a6c36e05a5, 0xb2ace4b2d945ba54ec8e435a6b444ab696d42501e28667200322a7f5718db10d9361aa3554aa205254d6e9684fb69323895c92d9db303c074a199cd92ac6ce400275ab964aaed91abf586c9000c902544a367c92001872d8, 0xc980f0b355b556a82e75a0c9b92c000ae086a0f268006d2da81e2ab0520e99fe4c00187d3fabd15d681b62ed552aaf25046c960001303766b9280030e5b045b228005709ff1b621673643121535bace4006454feae31b621, 0xae772f285cac9f93849db9b8d723288004eb72ae5000672b070fab84ff92c402d35a393b27e50ae666d7964c15c2558764b0009d6b96500009d6b8e4f0015bab7e4e000ce560e1f616ae13fadd6275eae6e45c9659db4b6a, 0xca625968893b2758ec964b000ce560e4bca2c2d5c30eca594c5764557b8bb298005b0c399cac1c3ec2d5c27f5e4c0aade2e57b9231f893552b4c220ad648c0594158ca60030f8805a39385764f5e5940cdd73ca40030fdb8, 0x672b0585e1fc969f2d6b06b59950b3e55126d9db303c2cca699c8006d2da81e1665359540062eab791579654000ce560e1f4ff92eaf59c62994f202d35a2255b4b6a0782514364b00025968893b3b94c0033958387f25e51, 0x5bb950003394fe5572a656caeb04ab168c42b772a000caeb4720093abcc704065700025841b1ccae002c9d636ced9ac903c5a2a184a6560009fd3e655c66b0449b676cc0f0b329aca800185b082ac5a310addc960015c27f, 0x66596c003392aab7079e545709fcab31c65ecc0d09545e0ae440ad14ed9632cb075343d8208465c4cc9ad83a078a39a119f04ed5954028cb40032c165b2758ec96590015ef12621cb00019ce4b2cf952bde1f582558b4621, 0x616c20ab6215bb960b2b64c88d9d5583c62c0019ca7f2aab732d2c1c3f97041ad1c802018b55e65a24caa3696d4a681e3160003cd9c955ca8ae197b30342551782b95f2c2840d5b1ec9d9582925d596c8cb02cb800014043, 0x5c2684aa55b5f396800316ca8ce55c15658055597b303425515c8815a396983e21cb2b756000065ecc0d096ac68b847a55b560b89ab108cb40019c95662d9513fac06118856ee582cb965b1e44130a1160000ca8ce53fb16, 0x12ab0589165160d999983aca8000140395c4cc87963f56d8d0003006042b98b000672ae32a316580b0585e1f2ab96841ad11016719632db3a684aa0935f2c2aad99e2d4cf172634210bad60000672b018595557197197b30, 0x57067f2a6442cab0449a86cb82c056b4a6001197c00065ed3994046cb9970002ef6000a4572ca5822132e000572be0408f34fabe00030665e9f4422b833ed4dab55b524b757082520caa576e5415acf189098cb40013f896, 0x5a6b484c6345380a32db326502b57c00005211199e34000af59cac1106cbd5c3303422055cae15ba2594930b2d43d9b1ae25d4b7849e345a6b4b2d2f85f000042b2f108cc1ac355ab6a496e825552aa97c6321e456440a97, 0x5f02097c00057ace560883570cbd982e1342be1ab35833e4256f2f80009fd5eac162cce441b3010387d430465a4cbd5c1a15a6b744b2925f0c48568b0664d2814029552be0002f857ace5608836602056e896524c595c27f, 0xb01832f8c42af59ca7fc3e20d6eb3012d964b28815a6d91b1ad250c0f04c367ca8001602bd672ae13fac1c3e20d7c55b5e42babd2edb40aa55582b6acd60ce82765ea44cf90951cbe0002c057ace56088360cb7720ad3, 0xce5602bd60cbe310a7f104b5969883cb2b753f800580c197c62157ace55c27fca8b595965c2a6cb440e3c5aabb456b1212a261b1b3c2ca4217227f0018856eb30cb1964b28815aaa1b2d095130d8f2e0006ccd9c1e65a, 0x57ab053fb39570b4d68882106cbd981a1102b195c0004ff6af1857cb70ce55c62157ab74b2b31b7ab02dd2d35a220997b30342205632bd0009d6de2c00009fed5e30af8ce55c1532ad5795ee405a62099632d342205632bd, 0xb7800197b302b2c28ab8f55bd6d8002b1564b055f8f55820001ce5bb600016eb13af4ce4005abc615f32055eb716e455e51626be000275b6caf400275b60ae00027fc616aedc57c57ab055c640b722aeaf080ca2c4d3f800, 0xaf96e2dcdba5816f59c965576a096b27fb615e954aaa564b06db0855bc3d5850f75d99753ea761e79797735116041978e5f0000a484b54cbc000415bcca8a359b10920cd472e8001042144c09562f9500008210a2c056b21, 0x4ff902d75b9b755795c2c0b636f6d95b4b6aaf57c2d6672595412bbcbf98330aa9cc4a353b08265ecc0ac88158597c00107ab76ada8b525540a7310000516df308005ac9fd592c1b6c2156f32416045db8e60000be2d5e30, 0x504aeed9661b68af6dae640016ad55e30af8b1569e4e50aa1015e4f6a7942b9aa310a67d966640016af1857ccbeb1569e4e50b93f28573cc60a5422a310a67d97e5f0016ada8b53056a94d099c65598c005abc615f2dc5ac, 0x10054d412bbb716e6dd2c0b7b6b2d72b8b636cada5b557b985556644fe0a732b526a8ab4cf28d20e419592ec1ee41578046228c8b330000540a5aa66500197ed5e30af96e2d62a9cc9902d75b9b755795c2c010054ed8dbd, 0xccc001aab5405799c005abcbf8c2be640abc200a9a825776e2dcdba5816f6d65ae5716c6d95b4b6aaf730aaa5ad9913fe666a2d4ccf28d20e415592c15d4bb07a9065dc2c0222f164a3cf2ea7dccc002d5e5fc615f32055e, 0x6a8ab4cf28d20e419592c15d8a447b90510ac29780f508cb659a03acbe003335abcbf8c2be640abc200a9a825776e2dcdba5816f6d65ae5716c6d95b4b6aaf730aaa4fed45a999e51a41c82ab25d4bb07a90661599caca90, 0x336a8c42b2c65a564abb0acc80015daf21062b98765f0018c2d5d7ccc997d62e4e50a0a727e63ca15cd62800cc997ed5e30af96e2d627fc816badcdbaabcae1600802a76c6dead6504aeed95b4b6aaf730aaaccc0a732b52, 0x160d23348005a2b4eb6a7c4fec519532912a55d772b716021589668000b4569d6d4f89fd54aab50999310953546c5042e66106cb56627bc7996d990ad082dcb32000104cb1968813425655ce660015b5422d15a6b153fe5f, 0x6e59b00056d4f8d5815a86cd79ac0066b1042059866b001926bb3392ca2597930e15d9ac0056d50ab4569a7c58a66ca9abb1079498709612b933350005a2b4d3fe68104cb1968812b2b495c99ccd2c484c0956799a0000ad, 0xcd8a1815ab9cdcc3999082ce0cbcace6b0019bd9819e106b3b3800033a20966e6f000b4d68add12d9b16956d15c2b7373285bc217370004ff9b580b2410a55d97e6e0002c1b937122e9e0230445579b40063e61c2b8568ac, 0xce6000560946c19c80065cadaa1568ad34f8b153fb2f660684acb5657356f24add564596db6710015b542ad15a69f162a7f1058f997b30cb8b08ace5c0019a962d6d4f993b27e50ae95d542ad15a69ff35d5b5ba25b22165, 0x12a55d772b7160215896480015b542ad15a69f162e6acd797338e73c42b74b2e4812b95b24000cb95b542ad15a6b153fabb50556d6eab258398042e54b796c1972de66ca347ab0a5dc5647b8445d8ad19131020d9c81d33c, 0x8acd012ad204a0001e09455cab5b184004a0d99b825001912b6a7c666cf0223346999c41e2ad50c09c40e3bce8001b433e2ca6731c330ce20004ad6d4f82601d2d267b8f8a9e38cd600168ad3ada9f13fe48cccc5195329, 0x12cc7000025c919a2b6a855a2b4d3e2c533654d6665261c2544b33f6d20eb34800c919a2b6a855a2b4d62a7f10409589674c7ccbd982d22b39a55c99c04a0016299b106b333a0001055b53e095c899ad99b3cce8113388b0, 0x58b9a13e64ec9f942ba57550ab4569a7f6399532d5766725973989661cb605766ec7f9d58e0004eb5b6b727c5455bc78d715e55c882573cea00197b302b2c704a898c88c5ebb157672c28b2b1c000c4b2d31c15a595872c2, 0x72c732400012c5954131c000b173456d4f993b27e50ae95d542ad15a609734b1cc935d99ce48cd825812800ada9f168a8504ab4f34b1cc92b173464ec9f942ba575aecce4b2e484feb3339d5bb6cacb24000adaa1969025, 0x50a09555a84c919a6bb6736739cc00025c915b554ac5cd09f32764fca15d2bad762cb8814967305196d99660cdd9cc00025c915b555aa96acaec1366e6659cc00363cb426334800adaaad54a855a2b4d3e2c512b9581bb6a, 0x4ff94b2f99b62820841b2c65a56440ac2628002b6a85cc9910128295a2b4d3e1532cac504132d1038f14333d0740f1b4652000b46b6a7c58b9a012e48ce666ca9e6ace8aed8765204a00162e68ada9f32764fca15d2baad3, 0x6d2da81e09450cc5000025adaa158a648052b4d6889558a9ff3219b576d5c4b02a6d2da95683ccd00004ad6dca42099532910a55d692bf128259b5664000cb196aa662456415045614d00b495761f948002d15a75b53e2c5, 0x61ccc84132f660564ce2b9c900018a025ada9f32764fca0a1568ad358a9fc4ae56c900a734664ae95d6bb620672259592c1b6c216de2de66c3d484b0a5d83dc12800c425956ee680015b542ad15a69f162b1412b95b34165, 0x958a56d50ab4569ac5c9156f102bb5e59b0572d250cdadb60b008cdbd6880004ac52b6a92c90aef30656cb6aa72400004ac52b6a855a69ff2e2b25836d842b2e5bcc5c7a83a614c60ace560000958a2d15a69ff3666e, 0x660c1cace4800009714acc126d041d03c6d15f8002c5af8b46c00254fea6169a8e5463d6c0b39126acabd324cdac50000852aecbd698004eb5f96880004ab172ce215baa140056d4f8b4d42b1404ab4734644556a1334825, 0x62ec632e169531990002c54ff95955aadc899a32429a65c56597e5c2a82094bab604e671ac55b050a4b2b00062ec601d65c00009562a7fcd39a18a57eab6b7449ab2c90cb96f0f560ec14aa15962ec601d65600021569b2f, 0xb05616c25820009d6c2584000096ce2a3b3b5fb3a0005bcb847b673000208aaa9756c674ce358ab60a14966e000cb962a7f65f9904166a6125554bab633a671ac55b050a4b320002a82094bab633a671ac55b050a4b35000, 0x5b0c5ec0d822d4ce72d093ced5faadade5643d73a8005529dec38f51ec3d175e760009fd976642b2a6983b0958b5f168d80cad9bb39d5bce9606c157a65161554a77b0e3d47b0f4522ac0216396659d400644afd61400581, 0x1059a952a90b043df192b0b0e3d33c00058b5f168d804feb607a29760b61cabd826559dc000254feb7449ab25623d583b0556e3dd702ec2a8425872d81e645578e76000b16be2d1b0195812a7f65d990acb0960ea6b3ab29, 0xcac001b23632d2c1d4c16b076d9d7d800cacb153fe75cf0a6154aab4ee55c7ab2f5beb68ac677078c244166a622ac0230411e8c997dd7a5600033ae5658a9ff22676ab76154d677cf0cbd98159cf00014d2c5af8b46c027f, 0x628cbb3530960e3d56c8982d2da449acccdb9b9979a16b0d5815314000ca56c5821e961f3680050aac13c2aa4feab17de5658b5f168d802b2cbd5266ab04b62c38f4cd40013fa92ced921972de1eac1d8295461c10d9266d, 0x530c155b8f4054abdab9086280015527858a9fcab8f5548abec10f4b0f9d4002855609e15527f558bef2b2c565d9a984b07cdc3d5472d9076c48210456d6c92bd66e000b1542ab04f0aa93faac5f795aadd7c5a360012e48, 0x82c7d8f80015d59aec5a4baa0013add5ba40013add2628001b23635f65a556298074bec0028558b5f168d804feac13c2ac554bef2b314cef9b558000628b1542ab04f0aa93faac5f795aadd7c5a36033762fcd4cc041675, 0x5a3601582d65f624d6eb13673916e6d81b0773eb058462958ac35d3ac974ab2dd7baac7f3528955561eec042640bf8aaa89000b16be2d1b01606c1d84b0d916add85b40a69529162a89dac3e6a000aa555aa3b0f76317954, 0x61cca42115760e3dcaca90082dcb12843b1a00012d7bb3967962d7c5a3602c1da1b0968ac35a3b0f698ab5a763e0014482558a200cdd8251561ec415661cb6021043b12d4013ab0000a1544d8d51200142825c80b153fd7c, 0xcc95b63facd6340057b58b5f168d804feab1552b05496354c2a32aeac00057b554ab13c27f5f6a2412aa463f634ab3051ea55d6cb2b0765a5b48935ad9b59eab6ccd6340019e33809dac66d0015ed522aa5589e012a7f, 0x55aa6f3a95660b634ac19ece8c7c0057b536a996c329cee56183b051e43cd76675000a253fd7b5f6c7d62825c81582b1564acb9d587329654108abb072b2a9420b72c4a10d8f8002ad63736e6e54b9d40019e04e099ac66e, 0x5b16247a62e53610813af156000162a8963e66c12880598ac2bda7f552a5ec28292aca69872d81e43d176290c5c454acaf16304181d33c560002bda8963ea894b95663e0013fd7b5f6b1412e40ac158ab2565560a258faa6, 0x338a9f3b800512bc821abb04a2aeb556bad8b258f95565ecc0aa1a15f39d40030c542550212a76de1058f80004ab144019b576ac000025c80a255855e2a6a240028904ab16bdd7c5a36018f880337609662b0b0e55ac430e, 0xac7592b2abb5e587f208ab5bb736e7b14ba774aebdd5550aa555276b4045954000512aed792c504b902af55fac358eb256515787ee6dcf62974ee95d7baaac320addc8b7608b043acf5a33ad8dceed601399d550aa000026, 0x1eac1eea80006d5ed552a9512b16ade20577683350ae55000144825c80b153fd5eabf586b1ab055156d492dd06d9056b660582acb2ddb6552aa842b2e5bc3d5850f72b2ad32e63e2a89f41b0005120972055e560b16afd61, 0x8ac7400036af6aa9545d5512ac1512a952f922c299e664094aab0c2a8caf320831569db192fe5d84557f0005acb0442e640015ed4d2a52a99200057b54ca6caae1f0009fc1b57b5f60956ee76126b595964865d9916f159, 0x33d591995655fcc755400063ac31820f222abb18e8002aa3cd96aec2a845181b1d0009dab32fe0000dabda97554aa5448254feaa2eaab054587d7f32c65a55184b072aec7455ab25843d440ad94ec0ec79adc5500019031d, 0xab6c758732965455d839591e4a957604122adc98e8005e4c759919e050a498e8005500dabdac5af8b46c027f5f6a2412ab0b038819cdd51269e16b6564f00013f836af6bed44825c80b1555297550bcaaddd556158151562, 0xc40ce6c4292127624142bb63a0015403604ab158eb20c9187ec2b32cdc09c13358ab796d4931d00010c20842c4adbec280006d5ed3fafb04b64721d94b2caa162b0eb3610f12d97b35662ccb20000aa01b57b512b153faf2, 0x6c002ad99e050a4ab58001578972dabbad4002c1d86b08c800027f06d5ed7dac54f009720560ac5592b2aa863ab632461facd59eb456aad75b199041085615b931d000aa01b57b58b5f168d804febed4482563aac2c0d82, 0x7059d4db1d0000dcb329a55000012d90b3967562e40abd582b1564aca9fd82a78ad6bb55b63facca240032965455d3c00004b90162a7f5120dabdd7c5f6b46c02a84f1582b1564acac7582d87b1ac82b52f2ad6ca595157, 0x5e4cdcb431d0000d962d5b3379194500006d642ce31dca60e5452895045a1448005ac0972055eb209fd82a894f0b33332b6ad809dac026338a954480004b902af59054cab54d958ce95b000025c8157ac803666ea255436a, 0xb07611570270701099b583000107255840000a01c84366f60c00043688bb6b60000500e6b6337688ab4203440000e414027070d11a20000720a0130376875b00003604ab1544a8a5e4cdd8ee58cb361ebe5825a360144800, 0x561592b2d67ad15a58f9552cf95d8f80050a54ecb800af765acb000af960168d96001732ee5ddc8157ace59eb4368ad1da6b4f9230fd85b0c0014483604ab16b6625b99736ee5cfbbac52e9dd2baf762ecd83bb4adac2000, 0x63f8942057a156acacc836c8d611452b059965d543435d04294500006c096cc039b32003126234f767049d9db30002c228906c097202c5b99736ee5cfbbac52e9dd2baf762ecd8308776ac328ac476048b596abf65eb0abb, 0x78c419a0840560a5652b712855d3eb022d003000040554aa41b025b2758ec929751259984a9a2cf969450006cad9cb383b536a240003604b9013fa89b08c7ebd0abc4b66559040515579542e86d43dcb3b0908000144825, 0x5d58b08c333052bbd9a03c6cab6d8fb012caa5d4db072a83cd4680c0018887b157536a0593595337652c8aa254d90c4128363e003112ad5540313d6316c79684aa7dc645a0b3b0c018003112ad554aa5b8e2c018d8d45365, 0x63f8c2be2ef6680f1b2965686a45758f7614c307a9585b2c7c00622554ab59a03c6cb8af1500c6a58c2be66758aaa5b8e2c20ca353b19e33b9c5932a6cbc21328ab1686001762eacbc46199b1f00188956aaa552dc4062ec, 0x53a3c57baf205244d54ddb53a0013ad7db576e2be2a95543c71c33065e204ce2b96a6b18ace650536e577aad22611023370686000158296a6c7c0062255b8ab15aaa5520318f82b052d4c060006e388954aaa55b8af1500c, 0x6bed741d29d001889552a955b8a80655bcc4a353b31f6a44114e80c0009d6d5db810467563b54ccf6e414aad226ccc228446e2a74002756864114eb301078e31d0f1af6a5c820004ead0c82081c726731e2b96accbcacb06, 0x4fb9000a309c645516d96b028000b2d5e60266c0a326028003111582aac054b965b08003112aa018aa5b884566799414aef668d0da6a9d61ea355119b64c55d8096552f8bcb58f22b2b6ebe800514d941e16b132a01a1800, 0xa711629696ab422814001889552a96e203022b0f666a7414e655decd1a6b43afa052c25972ae56580b072ca0300032665866ecb800660cb4cdd8400188954aaa6e203022b33052d359a2ef0559954eb0fb08ae841283, 0xafa0031155bb086855c88110ca0d3e83653a24f1699bcc15f400040554aa41b025c80b16af59cac0a8aced62c9187eb257eacb56d7f29d2d0d0d861541e45996da9d000554799675b8d0c006555ba59c1d956618da0b329d, 0x52d7d8857e604566cc9575dcadc228b0108a1f32093afc0019732b337664002a92caa5caa9542acc214db2e08a55d7757e000dc7112a95540301d334028d7d8857db08564aa30260c596be800c44aa954d7d5e58a4b2a9a, 0xafac7da8b5355a678ce045660cb97759bafa001b8e22552aa80603a668051afb10afb5facd59bb326855c88110c9f41b155c5ac32be8006bec40ab958604c20b2d9b000c2983965b34002beb71c44aa55500c074cd00a55b, 0xafc0007baf51ea55d6f2f5000dc7112a95540301d3340280a5afb10afb911b303b55a0ad8fa8aafd664432ca572260ac95450eb5d83641afa000422ca56e218ab96ab0992d40a7d1055f800371c44aa55500c074cd00a029, 0xcc4a8814b5f62066ebf59b64eb808a30eb3c55d772b708a21156af5056bd40027f04aa297a893564bd4003026005a2cf000342b293fa8a2b255ecd59b000218422ca594002ccb245bc684229184f4bad760b05eab293f886, 0x6ec3821115c7e1055627a5d8dc01e0b0c42d91682f2c816badc907abcae2dbdb157b6cadadb4afa0013ca9010cbd400622552aa80603a620cd014d7d51abd58fb516a668482a90018003112a96e2aa80603a668052bea8d, 0x30206226e38c2be57d10c9e6bf2ac084c381b8386ceda8b2d9e0725654130aca29e2be80001810043279c458c2be371ccf5fb10af260441cacb525720aebf0005d8ba88a91820c425a457e00188b1857cb716b1482db, 0x181017ad7db36c3ad08375b75f40000c0802197ae2261c0ded08385596895c959604bbf1b59ec42ba2d0800056099a4da2000030200375b6da84359e2b2ae4131a16936840000cc44dc421115082ab17655b69ad3c15d9b, 0x5589e948b70c616b2dc667afc2c2be19d5b6b42db837079902d75b957ad92af2b8b6b6c6da5b2afa000060405eb68c435a6572098d0b49b46000ac9546016980000cc44b6c1bb5b6640f0132ac04f9b9ac3555c156ed1800, 0x15f4060405eb889b8842082ab1b857eb3756f1857cc42c09819595b60dc1e3345c769ed3800056c7da999f210a3ad3800c44031b8842558105a6b4f05766c002ec5d4462bf0000181017ae226e35f6d184222b8fc20d9b, 0xc9f93ad7080570a0ad8e61b64af6da5b5b4e00006040c44dc58735b66409ad0da369ad61ab02733a67d56291c58050848974ef68c0033261d8deb5b306aa676d180010d6995cda1000030202f5afb69ed1ad8b420dd6dd7d, 0x188b1857c0180dc2033a5580e1b3b6a072c7141651126ca568084674001812f2c458c2be00c06edb0205a2674d4ed3b346a4d11415cc53c0e98cb6810824d8e2d0674000ab96963373000630af96b18f99f546cbab9e50, 0x61a0000662266ed7db436ab096641d0384fca6cac5a70000e6cc59100003020622b2ac34a9d942cb64594b5f6d190c4203a508c340000c06e10311630af96559d62161b91aca1652a6d7db436ab2225c1c643558a101d33a, 0x6e2ce986af2605882cc8842aec055babf6149f8cf8f708acd175aac2300e9722af12cb900000c61b886add9666ec76cf58760b6093c30d0000331130d5580e1b3b6a2cb6453e30d00003323040c44c353e5916beda2d3897, 0x7592d3f5cc5c8001b600c08188acf039b4f8c2be3155049ef10b150019444b31565624c422d062a002d3e20c425a2cb58760b608abb2bb4e0001c840c4591ac8a7b4f820d68084b32cad79153b4e000060376d95f420622, 0x100c4c7880062acdd8999ebb60000604006eb90435d5b3c5655c826342d25720000181031135f626da1b5097070b55692ac1019001d2a354d5793f29b2b17540000c06e103112e462acddafb136d0da8cf097070bb556167, 0x5da3c98e80c06ece986d99604c28abaae00168d7200c06edb2be840c44d12edb3a61abc981282b32210abb0a1e4c155e0961e2ab87880055c0ddb503812aa1d5700055ca181c0946d4ab800275ab9576af625c463c541096, 0x126d8d5f0000821001bd8366ad85889a110cd4aadd9155cb495e000ada10956a870822c1b82ae000030205a306e3c4435d5b3c5655c826342d2478800b46b9006037afa3c5768f255cc55a1b1361855878800afb68d720f1, 0x60d87d720002a666ebdd7cc60b90003710183c6cdabcc441095604010caf81e3346bed90d0ab92b2c08b2e3660c5515f000018100433711e366d5e0416e01099ab61342bbd9a15957c2104b8b0c589e95f0005aaaf969169, 0x626b9000622604c014c9562caaf99dad0cb2b9000639660208ce955574af80035b6b425d5e000afa033113711e210820d9b558af15f31164e0f19a35f6c80ad782e41eeb8c8ae3f1e4bad5b1071e2003112ac60459572636, 0x674000b495761ec3400371c443c555aad08a0302104061cd6d9935a57809c1d03b5c85a586da1338b900000c080dc7110f155a10955845578cc9873015fec34ab34d54e0a186800602add7f99f2accb986800604c0172156, 0x648c557699ecdabcad3965b589f2d6b01000031b8e221e2ab4212ab08ab9186b5f60255d908392d0a80ac96662ac54003015fe5a18080001988878aad5c80e1b8aab08a1082030d602bfcb436a6745ad4030d000da9af899, 0x3c58800c08188972038558ab41e36812e0e8b4a7e5c800078b10018101b533a06e5ad402e4000030206226e23c5568425c80e180b00b3cda99d1665003c40000cc443c556ae4070dc42136c55611586b5f6ccc04abb21, 0x1eea3d720000183c591301070c98ab3025c80e54109663a67988040c440ddb38935a0b104b99bb2ea90aada2618d099f154340c65868001e2c98ab3025c80301ca8212cc74cf310c44ab156aa1078554b3b67b2e24d62301, 0x5a0b90000f164c03311371644b92c3aed33cbc9a6b01cdc099ac19d54c54d3e5adb5965ac12e400067b112ab55a05013e6d51ed614810a60200078b2264c0331137163a558cf302692b901cb0161aaad500452a8d2148029, 0x337671952aec81676af560c3f58ac6d64acaab8002e4018ab9692d0102ab80037104b5b55730e664af05828704e11563aabad6099ac2ae0003c58800cc44dc572042b06ab15683c08366db0b350720ada955bb229ed57096, 0x2a63c400371c4403078b265c8ab956842644ccb1bb0169a030002e41e2c998800cc44ab991332c6f9b8132f26b0d58ab19d600a994895320c42582ae22d2ab8002e41e2c998800cc44dc421041b36ab01e33562209815b52, 0x6c6da0b2d785415dd5e2a5cda5515b0f10015ceba575578001458abadaa195700055a031b6332af409c78e5bc6ea4878800018db2bd33255aaad883576b0671482a521441547aeb5be0a41d35a5c411592af12aa3d982af6, 0x78da0b2b01664ad820b02622c34001542aac318100004c674cf3586020002062608796d990266b0d581399d558a44831095c425c1d2775c800188040018ab478842086dbb12aaeaf49f3270994f6a4b278aeca15e568097, 0xaf03c40031001989878ae461adb9b631eb0210820aac078cd5ac8260575d9a92bcb2d942cae4fb2993ac9623ac956f10d65576a86c68802aacbc78800af4103136254f6a493e64e10793ebcad0ca025db1d78aeeaf15232c, 0x56ca580011622aa598f0001e2100062d861d91721043af2c55b704222aa598a800c4d8953e64e5a193c42650652c5d5e0976c95e2bbb15000100066266203c5952d861d91721043c475e56827cc9c25f27b63ca0af2bb577, 0x668b8c159086acbf00003c66ada01583a5de9f8b4afd000a0965a885ab884148865fabf19a3112d6bf0000ad15ca3193000018db9b604263d899568416daab18a8404f6a494b083230b8949aaf12e2c19a287c5388ccf586, 0x50f9a6bc577578a9995b0156cc08ab2fc0003c42000cc4d735b736c084ab1568416dac794b3265f82105827a2318b17ea96000033132ad5582105809751ca1d9a5cec5356d7e80001989aee5cd55eb42e75ddab6bf049afd, 0x578cac432d4cdacc9af84252c00195a7b52420d5b1566be5518129453ec29890f5130b65af80001989995aa32a8c099d30a618c499e16a6be0001482a698ce800578aeec78003636c825d7e8004f993b27e505a15e5562ad, 0xad4b2d6a99f132cb98c9562a6c0182969ab80018a80c52c10d9965bc4cd6d722ad04ed60ce36c1e21004209765cc644ca865015a8b5956600d7c003151e21000662652d5eb12a7b5249f327083c9f5e568650108bf17eb1e, 0x128d9db531c0723c40000cc4c3c58aa9608796d9935b5c8ab413b576b067152b5fab89f1432d0abacb9982bec7c67d802ba56e0540a8002a797eae8006be0331329662a10dadae466596d568276b067152b576d83c4200ab, 0xabd88d41621ae80032055e02a033130ab100db9b66465f160c21842c439055b2ad5420dcb3b6aab80000662602aa598a8f15aa2ac5736c6be0000a80c07025540967ad98954636c15cc540027c5a0b487883812aa1d4b000, 0x735b2ba8382cea6ebb8005cc0331301552d6b6d65966d960590586b0ed7c0000cc4c0554b640081579afd5c5ab5d01cb440875b16436c6935d6bd33907059d5895355ac2c842bf06eb98b4b685cc001b53691335d400640, 0x6db5f4005776d55dc000372cca02bd8005cc0542000cc4c0e421d6c6d95debab6aaf00dc55a86af00016bb5f06e599405780000e0b3aad5020ddafd77000da9b40986be0000a80cc4ca597335fc4a2aebbad55cc00020626]
private def c_0_1 : List Nat := [0x10acb1a4800652cacaa597000033130155cd5eebbd782d0a09b38934f993b27e5012d5e5432d4afac795e2b961409acbb49b44a914f957342cada48005cc10006626082d80210b0558d701589766965c002e66dcdb058041, 0xaf0b9abcab6b06db2bd625c8c9f3272d4c9e2632836563caf15330110aca6bb800af0b980a80cc4d5eebb9686920e0b3aa16920000662602ab9abdd77af05a141096af2101b38934f9939432d4c9f942beb1e578d26cb884, 0xaef66ebed7ac4aabb2327b4f99381be4f6d4d9f28096af2ad98f026578d0813aa660221594aae0000331336e6d95f4212adafa001a4815018b516b8ab6d960c572b6b360000ad7762a2556a57700005406626070ab41bb49, 0xaf2102ba8376ce5958f2bcaeeca6cde6e56d678003296562198132cb36000420856595dc002ac55a0ddaf896af2d24b2b1e542af15357710aad99495569200156aa660221594d77000d972d098692002bc2e602a03313349, 0xb420e143a8c62b571460000803c6bcd9eaecc7ad08006ced984cd9e000ababc2e602a10006626afb5eb12e464f69f32764fca0d241c0f1af367ad0abc63cd9db3099afa00020038aeb5dd52b29cdaad8b459bb420001c0f1, 0x108d8195041604a96ae00001989abeb2650edb9b60426d80018ad78019896ba36cab82b993000af0054066264f96b712dac6dcdb2cb5830856059358656cc54005780198994627cc4b772bb5dd518002beaaeaf005406626, 0xab81015701501989abeb2650e0e2cf315aea5954664ec9f9415e2e6b362118832a548cb04c8972aac095d2a53416899f2e60001015701501989abeb2650e0e2cf315aea5954664ec9f9415e0f15cd60c212b6624d7acd899, 0xc805ad8355e10188d7c621ab6a7d572f75cc00313e4c55c00313a8655600313aab51800313aa91e20000662602aababea8c62ac9b27287c9e0e3280f1578db2bd6465ccad813d5c54a0dc1334202a00020086cdacaaae000, 0x6da11057a774fc45c8c16a5d75f550e215cc00313a9bafa001b736f08d5e00032606ea59b0b5f6d800313a876c200313a9652c000060376c2da82303862ad080062755ac9800627558c54000406d35d5b5037af6a2d55a80, 0x130d72c180064c0558a846c940dd9a82b6a4b9820591ab760ebd34db44c75442b612ca200004615edc2d1000ab75eb14b4d088119b834d0000542036d6b21105789351160c00015080b981c31564c1181bb426d0db312d78, 0xdad90b1eaeeaf2ed80002a10057b676c0db42131e642af04232abaa002d1da7c9f9400a84052c2bd8ab266c211ad136daf4d254934900189da4b4900189f275a700189d3e5a30000542003862ac9823037510a59b08af, 0xaf8aa31858760cc16cb278b058a800627550aa00028d5b160d73367c4424eba282af85a31858760cc16cb278b0588800627af95f00028d5b160db3ae602a102d1da752c5958e64f15ea0abce5069375458ad4bb6aac20e22, 0x502d484ad68acf5f6bad5eac357d6c000ac7592b2d75000d101c84006ec981c575af75b176b62084d880028d080b6173583c440df1562bb4eaaf27da1ca0af31632a10d8880062754b8b000640ae957b20e51c560016c28d, 0x5a976da200002a0e5a236a070c559336c68411b2056c086cd4b3dd80575f5a955eabf586b1d676722accd953576d0800627b9b75ee7dd262974eb380051ab600ae22072d11b136a070c559336c68411b2056c66b5a4b382b, 0x558db14cdadb59672cedcf4f0c3982d68ba6002b4d85b9e0001356b04ed62c28006d8bb599568ad20001b8386d40e4499685055a000042083615b936c000d0ac1b675cc05420096126d2568579b4769c57e4fca175458841, 0xb39676d6dacc81582b1564acb65ac3b0660ac813c5cf536a9ab6158546c800001508c111b8625ad996ec6e2933ad5eb6000c4eab13e5adb5965ae9b6cb0561ec458561c0dc1c5686cf5a000585b19626c558bb0a00313a7c, 0x5798b1950866880000a840684b9ac1b67640c99a262b63969d4b2abaf393c58dd5ca0c8000342b06d9d735a3af824f18282b2c5a2c3b0660b6093c344000d0ac1b675ccd11411652d15f2b45876418c2c159664000313a7c, 0x640c3abe6305b0d12b4329b469e1841581e6a997636c1e4a693c000c4ea694d000c4ea9953000ab64587a2f2ad0001833054f0d10003206895f154630b0ec1982d96b049e190000640d8ac1ae606e10315da755793ed0e50, 0x5b168ebe630b2c9e2c1581ad9622b4589c460a021d855d6bb00990569e04c0027502604c001151e641978d85000d12c3d6c00189d4bb440015f31832061c1016c329654211a25684f0c1d5b8f25d8ba88a9091e6bc53c000, 0x6e0dc82111562abac221174eeca8000150802bec43706541059500015e2c5b8588000054200b1082caab60004f2a007932a00169d6864f5fb9415e57663cca4000135b0c818763f08157994b2ac8021168278000c8187015, 0xcb2596e5d8c66372ae458b00189ee358c00188483af2b16000203205b0c3b1fd790269e194b2ac43916b42f2ad962483daeb736dd9c2bd5716d6d8d8ab64ca800627b6962800627b7162400627b595b00056c02b88c21b2a, 0x5457b6daf49e19033215c10d3db2000005457b6daf404c13670cded2b1e32f5c2ce549084b60b79ac10964000009e4606e20da127b4f00016c040640c3b1fd790269e194b2a56d62f22843c4604c0058bc460a179337, 0x684c44ab58310cc098d5a100025c4cb5cb160007881515edb6bd013518c8195646c940dd5b342622558aa583526c094f30c5b83d9950005183c59562515610f2db3259c099950001e35e6d1ad46535dd51b2a00189d51aa3, 0xb6810f2db326b4099a535833a09d53291212a384232f634261b0a81ad45a8a9a9850200313a9853000078a8c02a11857b6db455e99558bb435e409a92c4aa4ed1b29546211962da602cf4159086956d000013c8d9281bab6, 0x8c2b945a980009ed4908351c00078a8c02a04c235a215edb6bd32ab16a053c0816462114727b52420d408001e204d46043cb6cc9ad0266b067413b2d660c6aaea98afa5a9470001e20554604615f6899558b6db5e809da1, 0x6c4d098d00002a04c57a98086a072db326b425ed0846c5209990357694204ce82a646cc04231a65a20f2f953c74c16be96a60a00009b2665409dac35720b5a971da100042814b56ad40013ca90102ca80028eaf4db5b58b1, 0x60aa2c41b1312c24f222980000554c5a2b109e457b70232c9955813502c6b22305c7e109718976bac3f1a333127994152d76ae20abbb28336c140031a02aa62d10af502cc9ad028b4225d8280002a2bc09a9860ac694c000, 0x50391182a98af22bc098b1b16db6bd62552568d94b4264d8b04355c658ad8ab30268400009b2067ac07372a66840001482b694c80000af503622d12ab516c9849b5d60a0ed828006d2d741d30500004c0aa81531622d12ab, 0x61f5e84b898524da57e66d2cacc95b042604c497e000c4ebf17e00002aa07223055302bc09e401578a1b6b6bb9c1199327923245171897c68ccc15357ab75af11ab6abcd8ada000c4e9f2d6dacb396770fe48b9ed8800015, 0xc5624db33675505ad832a8000bf2c181515ea04235a26419281bb6d6b8d82bd62512e9eda0349054109a430500005457a81c88c15a12fc4f6a2ebd0466dabf00001550391182a98af22bc09db4b46b5155b2908d5ddb6b2b, 0x6b067191a901095a96d31e000c998d579026056d1aab65362316043cb6cc81399c6b0c1400298af2054578135f8b9ac1b0564caa058d88b3cdb6bd62563ca4ad1da72cb93d506505798b2ae15456cbf0005835cca0155a8b, 0x5c78b04bb5d61f6d049db75aeca042a98000200cd9565776dc0033c6a40a6da00005009da5b570535700031a02a2bc21e5b6d6cc9ad0ab04e25d6735720a42971b42000c997e31a02a2bc09a81163622c5843cb6cc813b57, 0xaf4d5c1319d04ed29782a652241884ae35d43dd7bb1eafac1aae29800189d3e5adb58550aad84660d74ab55c000bc95d8ab6ba000a9e6863c00140afc6359114c01515e04d9330563c9e5403426e0466ae33256c1088a154, 0x61e0dcd035a67aa4421906212a3957db80000e81e35cb4200015027596d2d6434815cd2c000150881014c029c538d165b4b64c0e81db696cc24d6829615d685992fc000a040a81315ebf18d64453011ad12e4640db72db3d, 0x4ca455335620c42557ab1126d8735a780015e9ab8136829e1680abb22b2d58b3d2126756e278000d99ab8134f0cf6e319d04cb717835620c42571aea5623dc41af760d9a13c00057d8e0ab5c6000dc1b6d7a64c04dae333, 0x80a613c27750804da08396c8cf44999d596a44848390000e54403900189d422840001014c015088bf1abb4b64c119b6b70af5685a0a7852d6453c000080a600a8445f8d5da5b2608d686dc36d6e09e1a0d7a0279119e99d, 0xb060e40035702a9e146046080a613ba844fc04c1c83c66ac4413352510cddb436a2d25a97a30854392c1c80066a09809b325c989550d866b2c79508005104247b2cbafb905440004f4a44412b6604550aae59612a2000357, 0x6dadbc22a780000e58ab6c2d2ccab4837070d9d3b800072c54138266b05a400015080a613c28c5089dc23039056d3d9ab566b00f01b908212d9171aebaf4459a3d67bb00e4000405309e14228c6ae0e413b6cad2ccb2d31a, 0x684000498ae66ebf000627bb8b9000040c4a2ada12d555e0001cb154eea21460130809e150e2515610d990276b067148311214415718995aad09540006e0dc822aa1000a300a840634aa1730b1b229e2bd3706e411544000, 0x5015a5b6000c4eaa95480c088119b85690003c5a588158420c57359b40db00033957cd644b0ae664d640034f5a8b0c40955660d6400082c7ccc16115469e00313a8369600313aaa68e0013b83962a04c13b583399df16080, 0x4ecaf8cf5cf00189d552a9b9b772d05cebbb5a2ada76576bf2e680068e3c6af640696db31632dad2208aaad46c2b0ec3083b40d66dc0001582bac3372b0c002b6a835522b422ad46e02b2c30002a8db1b6000696d1c40b6c, 0xcd0ce722168bb800198584106aeeed800c81736dbd5fac35d57f5cf618c2aeadd5001736dbaddba7906ea800b6e5559832fce6218422d5ba6000aa0f25c173c00627b9b5eae7d6955b73400627554aa71035dccb989a8a8d, 0x5e2c10150ae56eb0f12885cb989400095c4b89400625c54b9c4a166585894000f2228b09b0094c540015d9091e6419a8b0cab63c8b32b46c02b3128005d8ba97a8f35bec2c7ae2200066eaeabb128259b536807787c00153, 0x5c6cf01d62200189d552a96738887930c6143cd709552b0cb84365cc5e2584a16756ab9c56e22000d81739145ce00313aad554aa5762ea6558897a8f365f89717b0e12cafd61885c44001913210898bc006271e6aa954915, 0xc6200313aaa552bb1752e01e6c2d861542b2b7d978f5c4ac3b1789657eb0c42e2500189f2764fca15cd41825554aa556a86c456813c0acc4400313aad554aa6ee61f67388946b2a1038f95f3302aac2d862ba5863dc15096, 0x552aaaee622c9d93f285735060957399babb87f14abb5a4b504b35f6820f173800c4eaa954b39c4a3c98630a1e6b84aa958c62cb84b16756ab0843094c5eb9c56ae70003cd7630ec5c4517810567a0e81e35c67811022b3a, 0x12cda5b503c5ce0019ce1f12c2b98733257caf800627554aa70f8f2618c29610f3c7cb84ac32e10d97317895c542b70f800c4eaa954aec5d4b815a0f310221985adf65e3d55f885cb8d7f0f8001036f04ae2fce4d7c00627, 0x2aec2cab8006a4d4414b6a000d1c78dd5696db2ed8822aab51b0ac3b0d683102e76b200313e22ad393b27e50ae6a0d552a9bb8b9d46b5933620d5dae700189d54aaabb988ab4e4ec9f942b9a8304ab9d43abe3375755d895, 0x60cc20aab0600168d6e893660cbcaa081b34c256ae731096e0005cf61255479ae16d8001a38f16b255b10e685bb910b4359000d1c78db86b3625b55c66969dae6db96ba6797c5cf584c31851552aecbdac80010ccb998158, 0x60c3d13b5c66b35f31855b2ac3c441155612aeabe954054d5adc1662d0c6d8d8004ecd1c78b3c074cf57182b214caadc0006b368cab3471e2b74b4644126db13b5c66656e04115560cb5d84881158b81888f7132b8d83000, 0xb9ab7449ad65a6d3d85276b9eac00027f5acac9608f55a6b7969800c4ea29450002acc1962836636a16cb168b02ce583000c4ea758d8002acd1c78b59b475f320630b2cc187a276acd5d58db302a8a69a6d81ac158983000, 0xaf0456b40001e95a3105a0acc00313a97545921b6000c4f671a780060cac1acda3b9ad1c78add6d89d9a6b4f12d911a680012620d6eb4f000c1958359b47735b6276af98c1a7ac35ae55440ddb69a001832c504aa298dab0, 0x10cc25611551e655970d6400189d3e5adb58aa555297b3967720560ac5592b2afeacd5a54e8f2156bb2b429d00189d4eaa2554aa6cb9541e4cb56dae05d85541e1662ad5a1aeac333d5dc4133d5900a54e800c4eaa954da0, 0xad9625412bbaf96badcb1a0519855c33857b6c6dadb2b14ac00029dabcd895800068ec1958359b475f3205cdc60d36dbb4fac0db2ced6253b5d58630a5fc55479b4365acb16e086ac85a95c893338685b433d078a7400154, 0x2cacad9257c5618c2c3d96b04aa000315126a9db2363b800ec403675f05af2ca9955e00313a9953200313dbf54e0013ba804f20e58a81355f8a1725cebbb59eec043516bf1a12b656055153a8b0005594ee405616dc40630, 0x80a31558b14f0a86bd2ce528a54853566b00a950800072c554604002aaa1558b154204c21b1a66409dac19c520c448290a132b8d67000072c54098150809dd462885502c53ca80232a3d45b375e4abd6aace15ebf4421a1, 0x4c0aa9251cbb1752b622e420ab2ee684d0c000f61eac2da10006da9e057a8460c00020015162a3c4331106e265992e30864594a2fc000a84b483962acd5ab35806e0a999042086dbebd293528421670005500e58a815, 0xaf4db5b58412100015096907205484041664c694a34323242000015080aa08bad215ea84b483959c421479a1108c8c84000214ba9a1908086d20840005425a55403962a054200b159cbf085306af4ba9a191721010da4117, 0x6d6d218d2e62d15e81529453ea4d4f0f52d20001cb15210d5c13815080cdd79117084dc8208b1518aad4002a510abd9e33d5aa25c8b800072c555096921045c210416e4420003325dac748b800542aa00a84022eb4857908, 0x4e04c0a8404eec1abd28808410d472d015e0dd9e89761ac3c420370000dc1c36006e0001381302a101992ed06ea598d0385cc5a1888af604d216e02a212a4d4400022e0e58a9086ae09c0a840162a2d55ad20822bd992ed, 0x15cb9d769080000e55daf21015e9a5da4072000a98f46880e4006275440e00003962a421ab82722e0dc21b1a6640dc00117072c54b48375189e2bd1086ae09c09a95528a49472b62aca817b8f706e000b4917072c5484357, 0xb46d10158802d0b3165b4167e25d4400068e3c5abe290529dd7d2f61eca20001532d29dc0028d688a68792ec5d4a4079b082b245cb31685d05a40028d68e3c58731822a0e97890920ccf08b80068e3c55daf210168da5ab3, 0x1e2c1d84e331e78c59ea910745618ba8b000b60832ec20a3c984af0c6645187288000b601cb471e2421442f96acd60149065eebad760f72100015d880b46d2eaead8072421441055100016c3475d8ba944106212420a9a77, 0x700e53b3471e23d16e968c899a0b4a8851f8a545908000b61a38f1072420a9a776898a5aba885163c9479662d0ba01c800c4ea5d552a951ac38792ec1e64554daf10544199e03a076cf5af02b088119a528f000d116c347, 0x53ad113be6833a20b222ed12cb5c408ac128c454280065ecc1a38f150b9a0432774ee00313a774ee003220965aeb544ab126ced985803c074ccd5682a4ee001a5a7d53a0e01c908576d76e6af8b02b7720d962100013ea9d, 0x52771078b475b0acd4a168b26a2ab1b4452aa594da9e556b5f2d0955260001c3471e2a7acf094540a78002a76cb7041db6154000313e4953c0013adc25360013adc352c00313d9252a00313e2d52800313dc5526001a38f1, 0x4207a3395bb69310ad8688a747a000210d1c78a855b00e1598f4b19910b4096526d12b9dcbca172b27dc8b4e3d00010850ab61a3e68b46d10498f4510a2c7a0005b0d1c78b6a527913343441e85a547e29516a2c00038, 0x15a2c1adb5a12e9dc000130705a0000380720e40010868e3c47a2f25765a05733065f681aeb39af4096d18965c22193bb0e5a4670423565bc4247a0004eeaec570966649dc0010868e3c5792bb15d6819c89661ccc8ce968, 0x6a2a1576a861e2d1db52850000940ab1acb6098408b165adc8410426c2a180002553ac6b2d82610366d96e2c33e6813be6750a00313aa44ee00012d6d5a4a196a27715f689b82ac5541058733204c09d63358ad609800371, 0x5a196b2c10256561296000d2cb429d68e3c5412bb50a678128295e6a2196b2c54c204d0ad2584b516528b0762559e28b000c496e0b05162b48aa765160019095433cbb5458005762096a2c3102562cca8800067962352, 0xabd90012a7d544aa95488154acad9688250e67cce9a05dabcc570ac2b0c456183c128d919e165076da4cf8000198980aaaa5745614d83c620cd04219f56e67c000154fa033132aa552c44562ff08acd9a633a0760ad9f29b, 0x546c3c4b83b6d2a2c000255a0ad982a98cdcc55438002d0095412bb50a0558d65bc6ea196830515e105b8285000a095d96850a678128f168ea75a5a8b5e8a58412885a8afc4099f16211188d8b128cf5428000198980aa97, 0x12acf187b3a15e10c001682ad57b2002510267c58e2c088c45900941339119e96533cd05438002d055aaf64004a0558d287516b48408b165b8b188b01132bb5b22860865959b843000056af64004aa6057afd62a9dcb2884, 0x21020d5d8432a64200029d4fad1c788295be6859733010591d5d0842b0adc840006aed400a0140004207a03953a20da22bb08654c7a000abd9001296850a55b10a7b0863c5a3b4b50eb496a577104cad5363c5da2b58903b, 0x295e8b49085ba0e41c8001e2d1c7a357c535e884168072a155dacf2d39a2ee6444faa4c4ab3b2d20016c3471e2a15a5ab315cce58709650a001a38f1156b92d05dd22c24d6ea850003c5a38f46af8a5ac29d4fad119556a, 0x1e80e40a10802800078b471e9681abe2964c9e08403a076d999b1694f22b13b11622abb0840002d23d1abb471e35a88a2765c62b94a2bb2d200078b471e8d5f14b26052cfd5703b2d200014b33c68115b71080003c5a38f4, 0x552cd5a5099088c413c00022c55d6fb2f214bd07a8f75bcc30ac169000bb1752f5684b7c8b00068e3c54e88333cd11b5043336420003471e203013044158dc07a0001e2d1db50390000df278370009d6b80370000dc78b47, 0x1e2d1c14b3c076daaad84550ec814b27615c2b4562d750e0008a9145d8a58003471e20a57733c074da72203650eb618c1155eab948a10a694a1c0001468e3c5b555b53a9f5a210815c2b4b2ad72d22b0aba7850e00313aaa, 0x65e5632e2a10000d9a23471e2a68792ec520bd47995465ec632e30e074455789a020ccf148000028d1c78b6aab6a753eb442102b8411655ae5a5500005b16e14f00006c2c53c914232b8d4d80068e3c42232008ca5c00014, 0x210a6d4d8001e8094408acc7cc45b089950ecf54d800028d1c788296d556c1b6446780e81db6950ed79890445dca5d4db4a53ca80b431833668542a90b32594422a150e0001b0135aaac55f9575bea847ab0b542001a38f1, 0x1e2d1f22039ab768ed3837ca00945629b2d0a798f2a154aa9997e5c6302bc4283a6c2cf022b3a5360001b58b6302104332e54c0015d82554055d5faa50015b53e64ec9f94012886108cb99599bae6a800019bae6a7800014, 0xc4ea254480068e3c412da31e82b94dad2556b51408ad54ec3d8bb3c5b22bc412ac1e80015433a522ab000029212d315400068e3c41d09867ad794baa7000a04422d7aee21456b2f62454c4a8985776d0cda810000507a0ae, 0xab6a2ab1a89026c6ab5a8eb06ad9b3d9eaf6a2400014b26a254ada7696a6c1b896ca0b754f0832d0a24003471e2d2d4dd9e128255b2b61076a6c002d75562572d29b000d1da2289534c272d16751200078b4451259944800, 0xc4eaa954886cb98bc4ae7215aab8000140723d144d5b68f68ed3837ca0095692ab5a95a45689515d5e1892b4104b60b429b5cea798f297584bd153a9b0003dd6f8842b3665538005a8ad1558ad12a451af360078a6c00014, 0x12caed58abf1ea5a57a02b1e80000a0f407356ed1da706f9414d8ac128c444096853cb744b02510ccbd44b1e1e2d1d6c2b35ceabdb0ab55864573903bc6ad71798af576aec00627554aa59d32222aaec0008155c21557800, 0x2aa685892a4084d20ab000c4f94952000c4ea6d4d800548a7cac884656a6c00014b463c5a3839ab63d2d02ed53ab9cb40f40000501cd5b68e3c6d1da706f940128f4512a6c5609466ac44408865b05a159ae753cc796eadf, 0x5cc55b1857c2cac7315a82588d24cf027ceed555180002968ed3837ca156c0995651cccb2da8604ca78408ac64ea7c0001463560d7301302a102add6bc8c9ed47591336b415b3495302bcab27753ea6c422a0618ae551d99, 0x283d00982833d5af3bb5558c09f1f36150c0000a5a3b4e0df280f4026a7eb9aa450ca3b10a821062b98989604c2b040b271e8002d1da706f9407a29fae604d992ed68aa8ed52a4b53696d42a400189ecfaa400005009b1a, 0x6d4b158530c5843cd761055e0d4c58914052c8977b3410c266e62a40018c2be640abcbe040080000a187a29f58cb50ce082c76a7c000141e867943081c7d8ed6399d53e00012afd6c6d91682845080014203a50cd1d42000, 0x531857c68e3c5b52c5b129d9a5a7dcc5902dca9dabd771526325d8ba95de5e20d615aa32258ea9000627554aa4226345dc0e9a12da58e001762f520d99d5d8000283c5a3d896976e53ee30af9902af5dc53a2013b662, 0x508b194496a4fc001b18365fab294cb08c88a313f65a2d45a8006275f6b2800640abd57eb0d8cb7b58ee3ac0b136e96300058cb01600004eb6ed6300002968ed3837ca009542289ae65a14fac454867814677b06b1acf284, 0x59c2c56a96a00005153ace00168d58299b1eb296e893af8b3167581ba7572cd2cc000b3967ace00189ec02cf00189ebface0018c168acc000052d82cb000052adaca00189ec7299000a113f2c6ad8a2546000b476b544800, 0x62a9dc212a0108b5172b0f60426189015000052ccae5000051502a00000531bae4000052b5adc000b30b429d59e9f5688000284216780002866d660000260541b5a35325a9b12b0b1eb2b11add59624d6630861255170327, 0xe5432c44ee0000a6612ac0000a028084000b50135949f80aadc5baa4b34332596c3182154084c9d93041080001662d12d05596e015c80ac2af58dac15d6b1015000b44ab2e45985a16e01508168d432d0516ad94c0af, 0x516a815ea8b001902d755e5416d6d8ab0b64a80002b0b14ac000627b66ac0002a0570a8000275b5ea8000039b138a2dcdd0588a2eed5d4bb37495028b000a81582a000189eebab000189eeb2a0000a2d8a28b0009d6e8a8b, 0x800000a58408400009836084a3b10a82100a1968277530a2f3bb156aa09c138002d404c1b040084a3b10b0c504201432d0af2a6194a9b0800013da9251c20145ac451c0000a19e5160002128b6701080056c2ac10999277, 0x800002056c04ea241380008004d6e15456ca1820000026b7320587b1b5d420d96b0558ab0154000a5420954082002c9d942a800313d95082000098362d4100aa8275949f80aadc0859a16ea9265ecc843154596a0181841, 0x6e0d47318b12099456b882208001a935405041d46a7633a4114a8000295d13dd7cab78c147000ad80e53ba89080b193b8002a8d1d430002aa5aae727e00168ed3837ca15cd4f9682d4000aa2a42aa001460402a800151827, 0x5362b489b71226001762eb228415783531ee0a577a9b0000514aa98000a56c85ab336a540019e552a894899b52a001aab5320c0a948a910005507890700005083a95af4b608219e67241000630af8b14060f168e9d822029, 0x132c615c00020ea18aa2dd02aa90b50804eea2d6c3556a6a608302a0526815aae95379516aab00000513d29b00189da92c5554aa55727ac6ec844a044632cd01d27a00189d552a915844d918444f40013aab355b99c8327a, 0x5816f58f2c357e4115aab11ec04c000140260a0cf56b5f18c2ba57c0260000a6625a200078b47b40b4000154ad2b300028620e11165800570b75620002a8a180aa77b12a90b55b9100a388228b5b0b1558105576ad174094, 0x580b715f32e55d8bd90ac22b2111802be00021042b2f5b80015216a1000e5a38f158ab5558abf0260a31f2df65eb6150b421eabb1859052b067b17ac00002505633533c0016aabf2ae0a00028e02790318589af96e6af5ba, 0x5d2d684b0945aab34003471e20e81db405d2000570ad56aba00034a054d39b85bc56ab3457096b16d69a003b59a0013a811022001732df4f0c408ca7800189d552a90742659f2e6000a30aa10750d5e96eb0e528a1562aa4, 0x128a69668001322198c29a000d1c78ae15d8bad6eb2659aa69402f0162cd01d0995ccd96cd6682aebd940000c4eaa555029674c41778450743dd87b0c6145617b0001e2d1d75aec1eebbc221196e18c99ab4a054d3966ae8, 0x5675e973b3950acb987321c5ea4c222a5600b08aca93000d1c7880c6481113c000028d1eadad5562afd6095765eb7da10f55d8ad5859052b09e2cc811500bbc232e65e0abb1901100067178335c64b371e66f65eb9800081, 0x1ee1118b00e000a30aa10750d5e970aec5d6b74b428561cad54a2be02221597293c5ec854500e088b08790f760003800014ab6b7412a7f51424d4a2d6582b4edb085615664aca8a0000e2d1da7c9f942b9a781e2b61a3b4b, 0x195a6c4279526000aa28c20ea1abd2dd5d6bb17080e5b09d94e99d104d115aaba2ca24d6a29f102b94ac30a5fe3dc2231601c000aa28c20ea1abd2e15d8bad6e90501ca74ceb444fad54b2882cdead55d0815ca561852ff, 0x55caf95a2f602ab91520ae4f2000202b45baa4849ae6696b531eaf600189f26ae6000d1c78acaaf4c7da32be0009e41b29368e3c42204652edb6d0b3daf4bb1752b4156d2d6a16a15c0558735a5c06704c34a68042557000, 0x53ab280aad861cb754828fb34c27170f35d8b848a1585e0c5c8283a67aa3c0028c2a841d4329d4fab419c89606c24da21655dab44132d25a8aac072791058f56e04620b8ed978445bcbc0acaff1ecc2d498000800d949a79, 0x5c25616f2781eaa153fab5c3ea140001453a5a16c3471e23c9762ea1e6c2d4819b5bab80ac91765eb7c4b342568b0d5f8856bea40002ea5d8a756c3471e2b15b52bbcbc41ac2b54644b1d4800004e3c5a3e44b46a65a258f, 0x51e3c5a3e4402b9a1652dd4f4d2c49aa106cc3161e325b8ad32e2855200004308465ca140001468e3c54ead82d0acd4830a6183cd762853378c1b557c20ab9d5ca956a6200ac029ccaad53d27a000a756c2906183cd75b0a, 0xc839b0212b76c20a4d05865d2d68220456741140028f04e3c5a3e4402b9a16529d4f4b61872901e6a55761052298c97829000009d4ea8f1e2d1f22015cd0b296ea7a69624d50ad806d8b879b3d56a25d6e31752a00013a9d, 0x57eb8320e6c102d858758608a000228275209f5650155baa3c78b47c899a01b1592ae0a0212e056f907360f7052681b0aeb5d3619ad044230aa14a80004ea413eaca02ab75478f168f913340365d4b787bace5beac4ac957, 0xce656585a930005514610750cb419ca9d68859576a7d5a225849a9f5278f840b3065c6755d158614bfc2230008aa54228002a8a753ee3e10391d702851eeb7d4a80008a09d4827d5940556ea8f1e2d1f2266852ab7c7a8f7, 0x58ec894a80020e55168a9d5da1154990633ab842280051841d431545a0ce54eb442cabb53ea93614afd7f844600a556b8b0c7acd84aa930005514ea7d5278f840aba660cb8ac29300055169a9d4fab5d6aac2104b731db2f, 0x2104359957c0032a5bc66cab80010751855176a7d5a0ce422b0e528b457090652a0445589566c2c17fb215a6b714c800660cbf238865aeb5055b1312c24db236312e2ac0010750c5516c2c520cd55aa66720a0a57aaea, 0x88b900010751855176ad0672115872945a2a65aaa9520abb14c8005185514caed4fab419c84561ca5008aae5aeb0d7264757cb9d4c8005fec8857ae7000a30aa28620eb419c84561ca5168ad357c56317ae40000515f2be, 0xa75a38f1614c31698f32aeb87179585ce0014615450c41d6833908ac394a2d15329e9a59681e6c3185ac3c64ba9702b42b2b7d97e2f6840355f80d00041caa2d15a0bb54c9065d6bb00700c5c84654c80068e3c406370, 0x5ce2558910800046056aff5ce000b409433e205888b108a000aa00d5b0a7576ad05d6bb00700c5c8464070002a8b419c84561c0354c80d00055146096126d2d4c80020ea30aa2d0672115872945a2a6406aec1e4b097380d, 0x158a218030a1ee42000014508a8da596aab6420cdadd12d68d8f27a04ab51612d5568254412a765ec498588415a2c339aff54e0000a284546d2cb555b04b68cb429d2119a16e89608ab51612d55695dc412a75bcb85858f6]
private def c_0_2 : List Nat := [0x4ecb631f081574108ac04200055083a86518b614eb445fd5d42090804ab74b2a766b6c001d2e26b446178aa81ecadd852ce5c0bd840a84000051422a36965aaad908336b744b5a363c9e812aa7128a9440b115b6cbd6f8b1, 0x5b0a75a21654ec108b5667100a1021000c4f8e162aaa552ab5956656a66719733010467561b542b04295fadf108a1000154518a1883add5b0a75a21655fd5d420825210a10222ff6b40e971b425bc109692d45b810800154, 0x33a9e33032f1080a00700051855006ad853abb53b2d0672a644983653eb2807042018b90130b1510000aa10750ca316ead84eca75a21650846771db2f1026715c959b4c9fd858445ff9cc422d55a424c21000518a18aa2dd, 0x2b5b13baa42d420144a8b51c10d8f2d82089e94aaeb5d8ad482a986aad4f32829340a6d90ac20883dd8000d000a30aa2d06720356c29d688bb4b2a885040396510401a00146154510b419c80d5b0a75a21655da03949842, 0x1a5514134b1582b972293000b556928251000146080126b280aadd504000aa2784f0000aa2e40840000695401c038000f102a0e545ad85a2d1f3280e6a6bb08280e0004188ab5466c0a41db3301c0014615420ea196800d, 0x551412b151cb2ac4a77b724115280001aa30aa28852768da596a1e8a54562cacd0a7c088945460016c27610225188894000b554f29f0000d958abf050a856fe3e684ad54f000b4769c1be5052a10d4a800028a794a800, 0x2a803543288158a8d49aa55940556eaa74f4a7d60abf050ab44a19e5be5a5a10f55d8adcb48000564157a2b7000034aa015594a205629353e0444a2ad000a30aa659528a3d538002a8035442a56965a8562ca5c8ac4572a5, 0x3456169000035462862a8a8f20288526a94562e42d3626b62c54ee04edca89af55798f2c057ea2d6c19e53e415762bb1ec45c8b80001a41d431544eea2d6c0ad158a61a9b4ecca0a4d029b53e000068ad12b9c8cf000, 0x4cae18984200010941293532adc1302600003165acc64c038212782aaadd5caca54eb43300420000355d2d000045058ab4574000aa276572000aa34b56e000062cb598c980727808445cb4ad710aab59427800003456aad, 0x532b496c2db5cf5d576841b4e0df282bc5ea67db72d755a0dc006284fcb496dd755b0b9d76841596db423169556bd40028608c11800154688bb40015453ab9c001545fcb6c0028620eacd6900001a2b94c8005195d93c000, 0x4f0af1b6aeb56a040582a502000083a862a8a3168b6eb02acd4b57e5489f71910ab2d669778100200013a81002000083a8601a551688446dcacd4b57e5e18c94b00001a4555e00001aa593c0002a89f4cf8000858a13f278, 0x1080857a1e4000080424780dc006284fcb280aac406eadd5c99f504a9c082cb6da119683265a63c8080002a83c879000c4eaa5555a06143c9760f322adb978844054bb87900006e67d7396856ea095ce284fcb296236e, 0x181c008010018130327c00181246a7b000108a9a8233666c0000d5cc66c000f24f020ca980001a550418830009d71227b52566141d6e4f82b841d6f5455c4a9d725e55cccd8830009e13f296000a311027e0003c962278, 0x416894e92f25ea000f421545d131790000287497300001a8c169000c080070349bc1184305e0f5a2001372b35660012ce0a99492d59800bc17895100000378d49000c0925141800bde00706e07c1383141000bdf81800801, 0xa3107aff000a310e2fd0015e80aae65babe57d27b5f6bf00028c5e4bec000145e4bc80028c416be80028c5f0be4000145ea8711a9f55eea894921545c7a228af8000050e920b44abd97b8003ea8d50e44d5ec002ef604, 0x54582159ad19872ea4e4894bcc0a914bb4ad4c98226760b52132a4aaa0c1800551aa49298280060698932d4b608002a754f494c0c0025d4bd48981000af4b13022925449f1412295fec0180800518c018000041689636300, 0xc2ac3b0b31a00041d4306b6320030aa484955418b0002a8c518a800c4eaa954e15096c500030d61cc4c00615c3090987000c2b85986800a4348d2f30900098d33b07610002a654b490c1c006154909200027c504a0f02292, 0x63ec8665b24c25137089f88f8c70000143f07e0000143a8c90002d193c98590800aa55418eb1f0013026124963a0008be15170c4d8ae04524a8968b0562d521813191c8c6a6638c4e6926492651a34c56b8d06380023ecc6, 0x3f184a3e611650003022925449f141608c1783d41ab35a2c198431ca8d56124519a915452fa49a4746e4fb274a932d9261289b844fc47c60c00302292544b4530a62a66c9c00604524a893e282c1182f07ad1612c724f253, 0x9872ea4e4894bb22a91257a64ca531a67657531323060013025f32a656002a6d4b48aca8005194c892aa83290009f141283c08a49516085672f6ace0bc1eb470ab1361152924ccca8d5412eb27a333ed2532493d22e26a53, 0x1811492a25a2cb532519aa295932d21a6694d99800c09276993054cacb4006049812fa4e292544b4523a676575313249da64c119600099731522a6aaa1549232654d3249940004f8a0941e04524a8b042b35a2c1aacb28, 0x6760013e2825069ef0229254582159d46a90ce12eccd49f3fa8cd505a32fa6024566f45520a55934ce80027c504a0d3de04524a8b042b3a9151aa82d1a2f33127e189fec365f4c048acde8a2414ab2699c0009f73f127b37, 0xc2b85987343000c4f02292544b468bd46aa0c72acd4a4bac9e915199f6c599224193d135331f8a651f12a31c0018124e4be9809059432c66745ea833a67692922b3f9f78630cb410018570bb3f00186d9de1c6760030f256, 0xc22ca30908300020c062cc596c980733904c0980027c504a0f0229254582159ad1af4b491aa25588bf041afa5fab153b9558dea6419b0160cd058431c49154524c9f4ca989a1a6c90095265b244831363e1f810600247cde, 0x48ab32a855248c9964fafc00098d23c9359800008604524a896882659898d33b086575324e4c04c92769930404c00302292544b466825510785589d089fc9227fd51486c7566000c08a495127c50582305e0f5a32725f4c0, 0xabd9658f5cb663631a35c8662001a35ca68c0013adc968c0000a1cc3980000a1eb68a0013c042020be912ae6638ce40028c610c700023943c7ee27308000050fd9fb0009492ae06c2182307e0b60c0025f4c0939847094cb, 0x518ae00aac54ef6255216ab7220147104516b600656c51210d129a84170d858800018b908a0b15680300028c43cd340027808404169217692d2c0000d518d25a480068cd222434900088d114be6900010420697cd1800640, 0x9dc989056f8d295335164cd480028620f995a880020ea182b058a42a98002b45c0205532a15420014608b6a000013aa44faa4013800518594b280020ea18340680005516034f0009e021010472d34e00b15c800006954, 0x5a05a542c73620845088002a841d43277b12a90b55b9100a38822c25683dd77829214d4d680004f01087927704ea6547965596a84232d0508b61508004f01087927704ea65479655424c5a937c5b0a99422a100055142284, 0x1c0a8521cdf4d6c6865b526acdf1508002624bd7535600041d430566a400021278020a3cb2827472d3702292544be912a7c5045ab2055e5c88463689f454a8639ad0132a15882a10000351522a0009e01396a51e595a82a1, 0x262b5c5b0c97942903c3586b30d605949296f89508002a8a32b62895485ab2055e13a1c044c356b2001460906b0000aa2a42d420158ac55bcb71ab8004ea4e49c8004ea3b8770001e5811492a2672b4699254a4527525068, 0x5d6b7c422855bccb95a15654000163589ad96e5502bd2ac3c5a3839cbcd4cce1055b0558000424f004079604524a8a6533958b5b1449552d4cc72055e5c8d3c702995a34c92a52293abe912a7c504a847711b27250575357, 0x2a65554c917ad8a24b52c55d6b7c422855bccb95a156542000212781e454c1360497ca495127c504b470460bc1ebf1834ca9033024e26493b4c9252656089528d339ad89dcaa96a512d14e6299c80cc5a5d5e5c8d3d62aa1, 0x6cc2dd8d0dc3f2fb9b38009392752b36600069db139a6c60014304c6c4001430586ba00069a855aed6c00154500a000028620e0a5ad00050c41f2e34800041d4303a58c0000680f01e00006b4857a000aa27a4f4000210f2, 0x5b0d208e105694d6940367a4348d2a1e093f4ce990b7268da0693744ac0b5b14488a88380780050c41c2db6800010b024be9804708badc65ca65492a25a29f141608c1783d7e49c4a64b699a654a8d6e8c50f6ba6c5b1cc1, 0x41d4365e41c0008ba8565eb708cb2e232000aa2af232000210101e49e0a9aa1ad8a24aa96a662a648be0497d2053b9cc58aaf5492a25a29f141608c1783d7e4c0938b5d5a2d001eb716591965cc3cab2c6130b859b082, 0x12ecf59028764c2b00027751ea413e8f40835d57f640abc3c5a3e4402b9a16503667abd01d33c6942b14f09957ccd588b2f102abf2e2b502cc880b000698c888ab22000a3c0ae685940d96aa79584b39a50001ee4297790a, 0xcb82073799c15800078b47c88a3c1b277594055486684fa3d057041aeabf80b0295e6cf01d31005055d40a795aeb7856016000d1c78b322282b0578b012ec5d9e29d558ad8410ac0002c057897130d784b800664d1c78b0f, 0x2267e9f715700036c6ed3c22600143667160000aa0af15e00313aec554aa579aee20c112bf34c15e00006a8620e2584b000c4e44c4b0002a824c4980051aa7040ad75a825849b64b7cd941d2aa126000aa00d20ea1813816, 0x6e690c24c7075e57c738fa83803c002751ce39c0028620ea714e0000ac15e9129c0009e43313e37ca354680036a4ddd128d00041c330660004748e2ec5020008385c4f20008be04524a8968d21a1d48d2a533a643412b50d, 0xc092fa40a77398b15492a2994be912ad14f8a0b0460bc1ebf26049c01e5a5428b665e4655aac3684839852ee6a6b2c8c10a620b804c8ac126d804b10615e2c0aba5319277e99a654a84dd3cd18a1efb540a8d634a71ab366, 0xc1783d7e30699520520ad25415327e339ad89dcaa96a512d14e611753390198b4babcb9007aea6aead56b8932d22ad6c28433a2c00780020aaf08334e156000aa0ab126000080424f03c8a9aa12ab5b14496a6629e94c917, 0x760ec000424f054c7910aad8a24aa96a662a653ba84160675982e11025595a1180001093c0101e55b1449552d4cc54c9174eeba9abab55ae24cb48ab5b0a10ce8b0214000212780203cb02292544b453182697c9f141608, 0x614bb9a9b54160cd978acb20ac981dad02acc5c5b11965ec60aba5319277e99a5426e6d53cd22a1efb546a81634a712b3566ccdcc1604989057e0d1735091121714905800092a4375ea10002860580b00028657655800107, 0x524a8968b620769524fd33a642dc9a3681a4dd0ab800a4548dae931362d8c1d8000201093c0f22a64616c10a5435b1449552d5902af331c092fa40a77398b15492a29948955ead14f8a0b0460bc1ebf26049c6848395e106, 0x1ecae7db39ad8b153b9552d4a25a29cc22ea672034babcb915090a230b60162b55d8b7082b2e690d4dad2802aecfe4ee1826ca1007800508a794200020ea1827a9e00041d430d20b657d4200024a301bc15f0004708be04, 0xc2a12c2db742ae0030a91e05800013604524a893e282c1182f07ad19392fa602fc60d2066524101ecce8bd50674ced2524567f3ef0c61901e000210f204d8125f2925449f1412d1c1182f07afc60d32a40a4198127169263, 0x20cdcd7612d55e000792776a29e43335320abb09b93e74a9e40027808404050350554ab00028c552aa80023943d1b55480001a280500001e4d49ab0cb6e6a8000154532a64000d268e3c45c1575320030a93623c55cab800, 0x5c8c1d8300056d4656a000a915192eab6000040212781e5811492a25a2956652fa44ac570aa7c50492199a6360ece6b62c54ee554b528922f9005c55e5c8a8485118058a656c5324ca9528c50fa46a818d2ac4f2c985835d, 0x1811492a25a295665313c2a90d57cfd9989296a26360ec819cb22001811492a25a2956b61552d4a272055e60ca8485311058c800061558a5548b8b862b811492a25a2a8485299a6495291523540c4400604524a8968a63, 0x6a4c570a8cb170dcc1611b5d4f5c712d71b4f589dad859eb796e11b00055167acf001811492a25a29566532293ccc529d21a46952992566414658fa6664000302292544c819cb200018124f292544b4583a61a9b53d8eb31, 0xc2ab5960ad369c34c5cb0a5bcd5c8f2ec6e84ddae8002a98c9ab8001e49ff325b669c0000a01d03a0014633c6980000a1d24168962633c00066c792782360941b2c55aca9ccf2c2568c888d8004feac87bb2200066c79117, 0xa8d43d2ed594e74f007ad462d30968a6260f54291cca5a4d588d95556eae413aa742ed300eb5d6c650dab93b6c8b086691b0003c9ebbd61aad90000f2336c570aaec5d4d088f2bf5402e1b18004f066c7915556ea9c0ab15, 0x671bc4a2184350610d0005188690d0005188610c0002a82504a0004ea43c878004f066c792b25d65555bab933e055538f35bec301435757cad10b8001e4108082782a666c1327c504a0f0229254582159a56a6495e8e265, 0x2adb38ab0000348a3670003c90baeb2d2d940aacf4eeb6055b6600066c7921722eac96fa856ca0002119b1e40413c15304c9ce9e27001ec1f02292544be912b155a2b4941aea56847c9b9452d23406cbcc6e843c9c93c, 0xaa09988d8003363c8134ca90203d89e154f8a0941e04524a8b042b35a295a99257a1f47132a62a8cb527da5d62c906acc9e9851f08daeb56485c8b8b8434d996b8d11cada56e2de23e4dca2bcd2360000aacf4eeb6055b69, 0x6d6001a38f11b619425b6b001854258b823cdd425800028720e400001ec4c1327c504a0f022925458215991b63486a6636aaa246c002484d95229ed3e4e49d2ac36a0018570b24861d3310d00001e46e915194ae92299d32, 0x4c6c1e65b4d472ce520d6c58a9dcaa96a8f8a25a2b2422f902af44e170c18e42a12144608f2995b14c9b631a4af48a91aa02360007919bc2a4796295522e2e13bb156d74f53cb26160418fbab51a2371f736c000551b593d, 0xc333019fa436de0018d343676db8005efc08949b60004f0108082255f4aa955000518aa5548003f68791ce04524a893e2828a07226520b44aaa554800028778e40004f00402100f62b85413604524a8968c819948957d11b, 0x716155c40728707015090a6d6dc00019b22f811492a25a29f1413af1a0b5df10001a434db93af0014ca9aa526e4001431070cadc4003139e5421b85594e09cea2d44490dc0004e2994db1b7a51ab156939b700013c9b7313, 0xc2b81182b1683092532c9f85c0026655056cc9e8ac180009e0210102a69f1412ff452c8189b15c2b811492a2c1182f07ad14c6c1e65b4d472aa70956c58a554b561151245f2047cabc2e1555089e490e4f370a7adc46dbe2, 0x4ac99a8ac8f0015460c41800045f0ae04524a8968a7c504349f137293cc158b32d4c4ce15b51591a00021278021811492a25f48953e2828e0b9a3e800519152380000291522a0003bc83d14c4b8a80012431daa311000313, 0x3ecd564a000a7d4f139861ab2e307206100041c308610000500d01a0001093c153c08a49512d168b8556927c5040cdb4372642c158b32d4c4ce15b515670000210104f0c4f02292544c7d90ccb8893f912afa64913190800, 0x5a29dda291701ec54132d24f8a0941e08566e2c30a6d4274f667c947e9194380bf4630cd61c6d0e452cb23808585b430800518590b20000209b69ec948ca8dd18a368da85109b6042600006a3646c00006a3746e0013b9f7, 0x524a8b042b301e0999011b6e123589c2e88906168e0bc1ec7e4f26199784b08c7c99923db92579fcbe912d466633097fa295a49dcb5345670c859244b03418452358600184000424f0040cd96ac815b144d5e2cb811492a2, 0x55e94e4f11b001545b521300003d898264f8a0941e04524a8b042b364046db842e8893fa3e8612aa1840027c504a0f022925458215982601ec808db706270ba224fe8fab170a9170c22e0308002a60413c0424f8a0941e04, 0xc34dbb022925449f1412295feaaa7a21455e7019000001a551462b802ab153bd895485aadc88051c41145ad80195b1448434526bd07c3855e000aa91758aa848536b42800007b1361a1870d33b99809b02292544b448dd21, 0x9e021010c08a49512d14f8a0931b0767332914aff55246c0027808404007b1361a0993e282507811492a2c10acd68861c34db99da1a99884d31b072368a57fb20552184000420209e0aa96ac815b144d5e472d3589b0d, 0x44abe930cfb64913019b21ab352139d3da7c9b419800337542a34cc22f811492a25a29f14125d6329c87250d718954684185ae99868b726420018991b4273fa665468faaa6aca5d4e54348d8004bc9ce87aa900092109a13, 0x9c6931908000840413c3135a556aaca5d4e543663a295fe945555085a40013c0420208e5a69552d5902b6289abc9cd54d3d428abce02d2000108082782a78548dac52aa45c5c604524a8968a7768ac4d8aad24273faa3550, 0x524a8968b43a620cd31b07c2a46d6295522e2e0b5640ad8a26af31362a9f1414cc5a55619c3065424290a11e6d5435a90cb25edcd690000840413c604524a893e282452bfd5536a001396844fe64298ea24fb498ce000529, 0x544b4419a6360e46d89b804aac81b54cba1093128d4564000302292544b4419a63c2a46d6295522e2e0b5640ad8a26af315903329832a12148508f53da1adc290a534bf32eacd454829c23e380000d486592f6e6dc000604, 0x5a400240cca0c246c005de47c1840028c42a0cc0027b01e098002780201093e282507811492a2c10acd6882601e185a1d312375b0aa96a513902af0334c6c1da6a395a49219055aab09ce9ea1460c702652af01e00302292, 0x1792f2cc60017a6f3c9b001532a5a6b91a000cd8b616eb5dc000048a91d2355264000120deb00e0014180154400ef25e500c000035e600600000def00601d835f6bea004005f1be97c98300004cb49302d200091d20cf7, 0xaba00937259903582604be64091660cfa487588006156273e282b1d487580005de0095740055ba335700024a4d7542ad8002a69e25f20806c09c8b8db05a019514c06e33059038091b26e6348390937a8d0006a432dc44de, 0xca8803cc04a0aa683c8348731a60c9b6413deb28000840413c48199446e5f2d248341281a9e00ca8803abd980dc41322e0669f91e46b4100d8139171b63028d55bab958ab1c9b90731ab20006a432dc856300153aa64f9, 0x9952048dcbe483302ae51967f30535b20a2f3ef0de18c335a0000264c091e46d6600132a4091b97c90413504a06b4ab256649f59ea35194d75900024fab097d3a50eace002a45594d7596a356600132a4091b97c90681d04, 0xadc9cab7800a99516a425baac92ef4d6dbc579ef25e5adc002ef5e0ada002b411b99545d5b24b9689c954d56ad6002654812372f920cc04d756e8bd509f6cff0c6196772593956996a92eb50004db4fa9e2724e7566b4800, 0x22b2014aef088db406252ad68b90ab3c995342b8a600115c80021c46b5be28d71000050fad6f000050f456b00132a4091b97c01d20ccbad5546b5a6ca7d43eb7a4ba915c13a56a00156aac25e6349c939d3dae000000cb4, 0xae8a5147d74000a30aa2945280014631eae80000a202404000aaacf230b3c000424f00417d22504cbed735730000351ea3d000a188380d2a8a300328300245d3b2a4594a2149aa302ab7553abf54ab04142df684bb08a0f5, 0x18a00083a860ca4f46db7daf20013a8e81d00007919b7ace1c3938700066c793d681630ca7b7d70e3a9c38004ea3a8750001e41d4d694e6fae1c9414f8175e0002752504a00013d24b5dabb80053cdc46d8c06f35d800278, 0x2a666c8dcca902dc41322e9812f95ea41ac959ab456a48ac82a95504d69b255c924c499671c964e552125801ae55511ed73ad89dd67aa12147310116827b178aaac52d4a26ba01d1b75de7257870e4a074579744314a7be6, 0x38cfba22800028718e30004ea3fc7f80062741681b15c2add6b54c248646a8337917e468000f2c2a4788faebad40013c56a528a3d4a0005199a2b50002a61093c01004c0bc0cafb7440000a01903200006a2670e00008042, 0x70f4150a3156e2dad75a176cab7d6bab4108ab57291a27d4f8dfc4517eb0abc0ed704e14b60ed00066c794c25689e9612ed59d5e185b8270a5b6bc0001d83b6555780009d4760ec000042834ee9c26b0878ff88b10e32877, 0xad68b8198ed5d4b78422dc65ead561958614d5d6727a5dabccea0ab5b0b6d7119daeab1820b106c2b2d74aee6b43b4001545d2ba40000d3a875000014418898ea44c3a80017a2f36b4bcc000421e466c6de15170a5189d03, 0x704bc0c8b9f0f4dd5bc8ba16530a830b40f60003d87aa7c1e800503a0a48dc10002a845d522ca510a4d518155baa9d5faa55820a16fb425d89d81619d5d2002604be238674000103363c93c04252885189d73a06e1dd1026, 0x12f5e0002782aaadccfaa71e6d0978aee2131140028620ed7daf8002a8a28768003363c821278020a510a313ae740dc3ba2a0ac570ab7104c3b5442a522eba55f8286ca4f55c8271eacbda120c6165615aaec5f6b95abb67, 0x3a96d842b225f6b956f2ec568d7c9e91e57267d64abc88a599ad1a167c758c8a8a73e1e9bab791722ce6107a00141283124514001431070880e8d0b1034200083a862a81101d334052685a9d7806cac9451a10002196bad5, 0x366b153bd89b72a388228b5b00311722542a1ec598002a8a300ad6c512a90b50800866a105c340f60002127802066c7911b995205b882645c0cc62e1562ac4d0a56bae740e82b87744a503dad306c9fd6b2b25823b58520c, 0xa07416ac24149925588213a8c1e8002604c7532a5a6b6200013c02602ab3cb411b9942cc030c54e556554a1aa90751302fb00153a7cd603a80013c0100848f13f03345c6cce243a18a00006954518056b62895485a840043, 0xbbd590003349571ef07608c1759000604c0b1ec002604a5341af8008f77bd9a00001a5514601558a9dec4aa42d56e44028e208a2d6c00cad8a2421a1c3768d61cafb0009e01348199446c3d015166b3c035642d0c4d7d8c5, 0xb136e547104516b6162abb5d8ba95a11520d978680dd6aad51789e958e7e87b3fc64aaff2e91500098531263a6d5f0000143fa7f40027b66938a65252af6002ef5efc097c2fadf2be75e00027b91d84123564ac8002b24ab, 0x208a2d6c00c4767f66ecc54c55f29b25322a4155da986aad4d1489f20d994149a0a46ad54d9e01befed9280001a0553ba8b5b045082b558cc780f0d235760000a1e13c20014600d50c41caa015ad8a255216a10010d8f277, 0x9492cc9a7f80000695464a05562a77b12a90b55b9100a388228b5b00311d9fd4c55f29b4e9924455201058f8d552990699caed5a9234524304f8bf7a2c94002752184300000d20ea18aa01558a9dec4aa42d56e44028e, 0x516b600656c51210d92d369a0455149af20aac107d7f40c888d242f22a0013da527f926afb57d4e29723e57f0015f69fd7eafa0029d5384d350ea7a704d154e9ca73afc002a9d548cd5f400272a6f4e53a5424da9a2a6466, 0x98722459d36a6b28d92a614a695a674cd486ac00048a948959928004f6cd249c814a4ac0005374d95913db3422a94931cd022a000069545195ee9ba6cac898a4924948d2fabc53ba70cd00aac54ef6255216ab7220147104, 0xabb4e29bc8d4f6cd15c2521673418848ec20456c047bc1d82305915000916614aa48c9b6a75800014e29bc8da9f5348a9150014e29bc8da9f53535ab0af60029ba7b668ae1365644c524924a4697d1f2ef57822a1855857f, 0xafe00244e15c2c921874ccb0e00030a4b9356180057eb094dd35d40a9b19936d56a769cec2000afd611345424e89beaa5840015fa9dd394d29aea1d404e761000610b0560c00245b02986a74914db608002624c34dac0800, 0xa6961136a54a4f24525586afe819111a4b114ba5ca2935e83e1791500148ec525a9732e4002534bf3a26d251b1400006954518ae00aac54ef6255216ab7220147104516b600656c51210d101c44790cac40006695fec3b25, 0x4526bd07bfc44469217d7b0017795c0b3b0d2e400537a71236bd91594f6008a80001a5514657b22b5769c53791a9ed9a2b802ab153bd895485aadc88051c41145ad80195b144843af11ef0460bc1d60e3e48eb02986a7536, 0xb1600006954518ae00aac54ef6255216ab7220147104516b600656c51210d101c44790ed100004c09124d583000a313db34570ff2bda06afe000069545189ed9a2b802ab153bd895485aadc88051c41145ad80195b144843, 0x51c41145ad80195b14484348b30a552464db5451da474c0878e049a94a9866ea404412d93a55449893a8558c000034aa28c4f6ae00aac54ef6255216ab7220147104516b600656c51210ebc5f69735fe6821e3808e6c1a20, 0xa1551c004b4aa785589d089ca8fd21cc59cf3352e2569b363c004a7a7130a552464e951eaa58d98a90126500b1c0012d25b4b948ec6800a6f4e2a85524d6ac1580002a8035464a722b4e13dab802ab153bd895485aadc880, 0x9b363ec8800a114012859100129e9bd38b1d2daabd554e69ca55cb5aa891ac8508a00942c700047e90e62d0999a9712858f9b3640004e79ca95ac780094f4de9c58eb1e9caab5474e691a55d8e00151eaa58d98a9312724d, 0x5b00311d805163402c7000b1d646804b4aa6c3589a1aa113959da4cc3531528d8daad400004a7a6f4e139554aad63539cc595693126a46a01400004a7a6f4e25b557aaa9cd394ab96b5512359147e90e62d094b896d28522, 0x55006a8c22a9ed5c01558a9dec4aa42d56e44028e208a2d6c00cad8a2421ca7b18ac11da474c0878e049ab1c8815800001aa30aa27b22b6315826094e91e4d015ad8a255216a10010ce02b843cb153bd89b72a388228b, 0x4a896ac55449b948a96d594a095a6ccb900094e9725ab155165c8005184553db34570ac2bc5f6b192e6683fcaf6819580002a803546578becae00aac54ef6255216ab7220147104516b600656c51210d1da1e38160d1058c, 0x86c824890004ea448890002a8a300ad6c512a90b5080086c78381497c6524005de544a499a0050097924dde50080025ccdba474852a535a5e9792dd7ba57562a2a564a33365c800a8892132496af600129cb9a6d4d29726b, 0x44842c4ec0222400047a157a70080043680242d120002a8a300ad6c512a90b50892b6825048002a8a300ad6c512a90b5080086c783914b7c6824002752644c80028c2250ed04c3680442c890004ea42c8580051844912405, 0x2b5b144aa42d420021b1e4ef626dca8e2090e10695d1165262110b13af8de895b251005e987511600006954518056c4aa42d56e562a77100a388228b5b00311cd6c51210ce02b843c9ed9a07235a52cd71492244c904c36, 0x17f0149243b5d604c001254874221d800452431e8c0500139695b134e4892acd0a4a0890001499417be3de10c1183b05a2400136e91d2147e52661313481394d72574120024d4e94826b8004be9808fca48002a8a313db34, 0x248f8d5a9791a6f940980020ea188ad8b94ec4ca4d0a4813066033402ab142da589b404c6958eb2200083a8609f4de9c065b18301ca58e0014de9c0dbb180000695402b6255216ab7227d62a77100a388228b5b003158813, 0xa6b3a52c59148136a844c198490c0980022b62e53813a113651fa5798537120013000a300695402b6255216ab72cd04f915b1729d3dac54ee20147104516b600656c51210d8f3139805267450a481306c8ce7026302028e7, 0x35c0012c52d4e497eac11200142272cd947f309201ae9b895c45800518034aa11502b6255216ab72b153b88051c41145ad80188e6b62890867015c21e4409ed3058b94eac29bd38973376f75edbd80108908b41289009d36, 0xa14c4e5a2724a155904800518034aa11502b6255216ab72b153b88051c41145ad80188e6b62890867015c21e4f6982c5ca75614de9c22002732d0488b6265267450a22548a8aa6ba286ba97d594ae9ca9581300093528544, 0x262c402cea4409064d0050009ec8aa60b16ac29bd38026826c8cb4aa755586b134993966ccdd98acee5ce1ab1a946ab013000825394b5aa955984a249b297a6e52249b63e62a434b52dac88006269426050948689000508, 0x4d69b6a80b100177920a3f9852f120251a0c2c4000420209e01322e06605567968366bed9a4d06be01583a6a02600006954518456c5ca74f6cd15c01558a9dec4aa42d56e44028e208a2d6c00cad8a2421a6043c7011caaf, 0x366bed9a4d06be01646a6a1620013c07a04cc4c098b3a07778588130000413c04204c8b81981559e5a0d9afb4ee2cdc3b2400d576828c54c02c6539153f1195a2c95499562ad27349b3b85880001a8e08a8001628fea44aa, 0x162000210104f01e81322e06605567968366bec098b1166011215de57004c002782932f80aacf2d009859a4100d41c62a4097b2ea55a73570002ef503a097ad214be4840030aa42484000210104f01e81322e06605567968, 0x97a9427500046b5e96222eb24b10002fa066bf637d920012f920c89293302754ed9749caaca734bd2ae64a409d400125a4e969551394ed00009aaed079da981200b19832ad3655baa0b5122a4ea8b511394ea001546a926d]
private def c_0_3 : List Nat := [0xb24000080425888956200004c9818848d9ba9aa7500097d3003d0262933aa68508af542904a6062159a60b2b91ac0d3526cac89ba5d4bd4a08240023f48142abd000020108a4cbe0f4099c3a419d4b1003505a0e9b9204ba, 0xaa55412326c95765400577c30cfd82d5b9f8915235509569b2ca0000849e0080f25280997cac458aa848534fa07412bbd930001093c0101e53aa5f29404ccae46a6baa2919364ab924be53126558aa848534f9c75de822c4, 0x1b7652caccb9f69aea8d194d92aeb6d3b700476a456e6ea92e91cb56c4c99a8b5320a77d762b422c2bc8311919a7e9fd2090012f8ce91d5d84740027b66965939555ab092ef4d6dbc579ef25e5ada0029d53b4e965800245, 0x4d89c6a75384d75b4003024e550ebf53a4d952eb68009872e9393fa9773a800548ab6fe8000264c0c4246e104d5239880003363c809a940f4dc4134c097c826f5cea9a164ac9b340095cd62a772aab3d5090a69e9e96c13d, 0xc1134305b10c1cc400028c5eabd4000145eabd40028cae35b80007a04c826f7ddeaf11ef0460bc1cc42680615893aab724b412002fb56d91b506c256e0015f644d6da6f4e538a6f9755698156d001226bed6daab5025d596, 0xa71652cc580a9b60000538a6f236ca000b29662a5d4db0164e5fd9300092135ca8b3000254d3ab27536a7a484d92a2ca000495302553074d164c002604c6c1ec90004f0108080260668b809a094281eab5d6e66977a3daf5, 0x5a804c000b1b38925364abb3a0028bd505a89b6ce0004f010808026ad68b819a7e4788022959b0000510020000009ac926060f6013554eac964d365990014e29bc8d4f6cd24761065491a615de8f783b0460bb26002c9ca7, 0x620002ef4be9808fe825034878670ba090001093c0109a15cc0359b026db98d61561ac4f0d5059d690d7cb1f8894f136ad40f4000210104f0099170330f404d04e154295aeb7310b33342b9806b376769dcaa62cc1536517, 0x22b2014aef088db4060277043e58992597d41120a26419269792f20005508baa4594a2149aa302ab7553abf54ab04142df684bb097931a4366400519a9159eb3800525345885e4bcac40005eba0932d21a459f579af3de9, 0x53ca52cf2d65a630470b0a722e59910c956967c0015472ce58003520d0a78700cb180e46cf0000d0a2152d995e4d94a0babb3a001431072a8035462a252445d3b2a4594a2149aa302ab7553abf54ab04142df684bb08a0f5, 0xa4148002860ce19c00154b41680003471e215c2b51fb400007919b0d0a7acfab55aeb59618e0180e4464ab933e3cecf80018238466391b3e000cd8684834114f352b3b67acfad664030470c86722332ce8003363c9a9068, 0x282deab08001e405489a8565f691a212e25abb2af8005b0b6d5c845aea20947b61082d100015408a114002d85fc9d94e908aead1022e40ac357c228001e466deb3d72736900019bb4431089b94b460016bad519968800107, 0x5d805cbb98b27ed5dbabbc0ce1e80001402e05c0019b1e42c40aa94b3f68193067abe9fd6b2b2b6c304428e1ac2b7aaf8003363c80aa94b3e1494f0e018168eafad75b8b7ab0aebb4a49aaf800260509e85a50001a14f125, 0x3363c8a9cd0026db9a1b1a04c056b5d73528a880359b0f52a104cc097cbe682d079034f1208071636728229ec32cfd885670d09293251ba933e92d2749374aa6359da4557d442a522eba560abf6ca2e86e8271ead09a5b0b, 0x482d2dde2d75684b5eb8cb199489de0003363c8852a12aab154f8c95d8f5dab130a44ef0000f2336b3d6c1554ee2ac82ab553e4654f800316c424934b00131665a6948a91ea9310000c8265a4147e9028518b0001093c010, 0x22eb1465b52162b3d6c16a4eeb5d5a0e127e2ac8291c7aef59a99336b4a0033ba362a0b6544116b04cc0010a5425548bac597d2fd8a8b823cdceaf8001e466c5890a542b3d6c15522eb166826daa146d8fa484ca380a0cbe, 0x1e54f058b43aa09958fd1b5424298d4817794649795522eb1465d6c5125953d2cf5b09dce634b26644d4fc117acbb1073426a62bcef9027d64cc000ba16d2fe088003363c93c15363f5415090a634d0e40d3c77946497955, 0x6b00b63507d0009e0cd8f2214a84aad6c5125953d2cf5b045d3bac55d8ad0ab2e041caf1a1106226cbda98af5e2f5ad21021d84e43ebeb7cd030ef94da461f40061562a479b9da700003511da600131665a68b460013c19b, 0x6163543c0ef816f9ca594d299480810000201087919b4f054c09d3c9a12043d31a686ef28cb522aa45d628cb54242897d5f48209819933b469dce65a6ad8a24b2acf5b05a9175a795130122d4c0faa7c9f91c5a0f59b80a6, 0x170408002780f442950acf2d0b60aa917ad8a24b527758b34009b4363409819c81a78ef28cb521964beafa412661f4816151701f4002781e466c8bb1aa3232e9e165951301228b6a98b5d5a2c25b84fc558f765cf59b22e1, 0x2aa45d3bac59a004db7343634099170332052a2604be5888d57e8b670026d04d05a0f1a96bab45a1304608885b82ac8291c596d21972e16a6d54d3b5a3ab0fd4007937e0edfb2573332483c80001a26c4d8002aa45d62e15, 0x6dcc68134a89812f96200641341683a6e1114114f61924a3004dd192675419fa4a298000aa91758a380852a1a0741060561266001a912f196ddc4d8004829025d4bd4a0220000100849e0cd8f20fa1e950d6c51259567ad8, 0x486bee2253cb381f40007a2aa45d62cd0026c68132a12141f43c94cc2ac548f370a45465245507ce9b69cac44dc0183c800a8cef12f5597ce0030a91e288d91de00020ea18aa3140d62e0723766c8000852a12aa45d62cd0, 0x2aa45d3b8cba3e3295a9061564b8582ea64c508935a00d2eaed400020e1a4348002a8a300ad6c512a90b5080087626dc8901481e21cc0c0001080827804c1e9679680f33405980618a6cc09b6e45c0cf0ab0d62786a82ceb, 0x4c8b819cd00f55b162a772aab3d449175b05a0b28791666cd5100618a1f6544c097c8257dc0ca0b41e40d3c11001c58d9ca089954f567697679368e0a4546e7d59f936a7263326b502c2d210625abb03c8003363c967ad8, 0x2ca9e9679685b045cb527758a099170330e03061a2b55ae1d50734215644c5d3ee6a62bcfd5a90005548bac51c042950d61181670006180fa3014f37aace00092e180fa001a90cb25edf03d0000840413c0f2026db9a1b1a, 0xb52000792cf5b09dc9d9005d8fac831ca6ab398000100849e0a98f2266be91290a542504aa91758a380342cf5b09dc1322e06759d9fd9c9cd391a2c4c0336a5bd1261f2bb1a99051f2000210104f066c7910a542556b6289, 0x980d0d23d4c4c89b6a7a651f33bd67ad8528d3caa96a58a42950ccb950c6917033b52a7c5592d27eb5d685a25d0b85eb65414cd606d47814c00006ae85d00007919b2aa9dd62cbe980bb15a20e26044e088c96a6f58efce6, 0x64ca70530001e4a84852c5528d3c3d52259eb613b8f96aa2c082b265d8a709837c1f2000cd8f259eb60aaa7758a418f02b55d846482b537f67f87c8000209e0210f233732a5f48148204c3cad2ae609859d3c4ee7313032b, 0x382709979c100055163ac70001080827804c8b819d6badc3e4002781e466c130794c0cae5f0136352066553c5a491d208b3ae732ea629454242962a7759e9b43434f282b62a78e00f5488530f91996895aa9f20c4c0583b1, 0x983212453503171d8648ac000108082782aa5a97ea3597d3001354f76232439d1d650e85a814986f3e8dc2c49255e8dc0001e4108852a12821a1a9ae02aa5a8fd26d8ab53dd88c90e7475d0b503830dc561b840f24856000, 0x1996895a89350aa7d072bc684418982e015ecd9770b059ab1cd08a164ca705654ea9850834a453702b0000420209e079013634c994e4be9809dda99ca5c0554b490a5425aa540a65fa8d4130794c0cada18682822b0dc24a, 0x40ec5da409734e56a1f94f33306c4b800518d190380059eb613b9062602c1be326538704004bea9d5312324793297a5a4ba4dc6e0000103363c809b1a68695d67ad85285553d34f214a853b8a604c1e53032b97d302540cb, 0x5847f9fd8e97c2f80b7999000040212782a6b3cb456c512554b531a04c8b819abd8d40b4ad3db2fb0a4a7c390ea539ee38103a5f4000100849e18d3434ae5a2542fd46b2fa6002645c0ce60c9293297a5a26e974af4e646a, 0x4f03c8cdacf5b15b144a9469e429509554ee04e540a65fa8d4130794c0cae5f4c0686c692b8ac3701a0a08e00f47055aaec5c2b708cb6720a4715732e584b41a9b351ee78985897596e00e597d914f2d2519960625c0019b, 0x214d3d3d2d812f48a91b521964bcbea0e6842ac8335315ead0e51e3822465f68ac23a25c000f259eb60aaa775d84148e3536b4d45400ac701305d23622fa000080f23369e02115304c8b819b737960b41ec6a15800021010, 0x167328be8000840413c02602ab3cb41b345c0cd352fba6e5f4000a63a82b0003134913e0530000840413c01304c8b819ca814c3e562acf12e5a0d9afb12e000210104f066c792940272a0532fd46b2fa6031a4ee55567aa1, 0x59ea848510269f372a7a893fab608f2571bc4195aaec5c246466127ca8b09e592a1d305cad8897c63a40028c1122240028c2b656c0019b1e4b3d6c1554eed55aa1053acad08c8c21bcfe46f0009b722d1f9990009e01317d, 0x1d35cd5090a204d3c8f370a4495cccc81a7891e47268a9f53534a499243a4000264d4b129b9990009e07919b04c981838ac2faa5186b6e62786ac9615686c6819ccaa109a921c8ea6f376612471f2900cca46ad89dcaa96a, 0xc178388d8136358558a8979a0bd459ac458a5555090a2054e48b91e6e14652426daa025c000264c164983e104d52384b8000260983ca6012ec1c560e958b5ce6526a1f34dc3c8001e4099303071585f54a59262b855a1b1a, 0x2154de9c9173326e0e0a4bbed5f4cc800aa15265d274a91564341411c09783d52238200138a6fa926e0004d04d09b6a6519bec5f525a5d974664005454e23a6a42602fa00249c9a4e23a4000420209e013079bbd7be3de08, 0x1f2b13082c559e98cb454c38330da32fb366e840015522e380342a12145043d48a9b567121d0868c000080424f0099170334446e2351c1000a31031b80001080827812e1e48dd78bbc04d8d0269a01857a8b3588b14aaaa1, 0x4875668424f7c00004bcc304c665300792369aaa6068bbc04d8d271afb66d25ac52aab3c8b9681c03155090a2821ea454dab3890e843db0000402127804c665300970f377af7c7bc1182f0711b026c6917033a6f2b11aafd, 0x1c032df6aeb42e508a2b7c70c055b2adf5ae21072ae56fe69cd89bf0d8c9833b6277ce18001070d81b0002781e466c3456c4eeb3da32895b0da4b28e85784195a3865e22e8b7be170c000700682821e9f6800a4522a6d25e, 0x4f0108130ba5aef840aa9559e268439687f21b837000518fe5fc80042a8b8d9c307f20014608710e000792a55bcb71f08004f066c7930970ca2151917b322e86695542ef2d5392057ebb1a13860003c8cda5e918c25a9068, 0x582b4e28ade1c239585020282c88c51732fcbb1da1456c4dfd9306c0dc0000a020040000cd8f261225e61826332982a6d4f0f37bc09b1a70ca95750cb0dc21d75a176ccda56bade5b81b8000f2336d58903cb10e000cd810, 0x12f77809b1a7b72e8372f5166b14aaaa121445df6d224bd566ad27410e000080424f054ccd8f212f2ea61826332982a68792369aaa606822b53c09b1a45c0cdf03524bb5665db090dc0941b2c54feb59592a743a056b5b4e, 0x15c0013ba8f5209f47a041aeabf9990ae06cd1c7884457486d9eaf4074d704c96b5842b80033252ea1d9321b000034aa01602c0013c042020099171150671a938a1bafb1ad1e09a0001080827804c665300792369aaa654d, 0x50e0013c042020099170334bd4b13a466ab49f91e46b436000082780846e111026348fe5030005185acb58000285acb5800444818e4c482d60000804222a099171f868a7322e8ae0009e0210f251e5940b0ae02c000aa0ae, 0x4f01e48d82645c45443a220666e23521d02c6653009a04e45c1b54d026d0d3554c4c953d32897634d145716b59e5a1032a1214fb69121b50f5625c2904360013826fa76a40002780840401322e0674b13a555ab49f91e46b, 0x50f5a2e8a27ac000100849e0131994c01e48da6aa98456a6ddebdf1ef0460bc1c04d8d22e06621d111b88d48741b02722e2690da874df56aac25ea44a56b596b10e0016796840ca84853ed52a0024ae1050e00008042, 0x402127804c665300970f246eef0136348b819d4d7424553506ea994e6572fd1f2b10e0ac559ed18b42fb3661b8000100849e013079bbd7be3de08c178388da2e06645443afd1f2b113b9f83d6a1d3886e4446e23506e, 0x10e91c09800af923934a6a4d14f8438000dc098cca600f377af7c7bc1182f0711b026d0c43a6a4375329ca6d0f20013c0420203e53bafd46a099300334d47e2a654b3d69912561094286c000263329804b813958e8595087, 0x436a1e5c3452d6b3d4a968a448192ba5eb394b2ad5084a2a5c0026f4e15690d8004c69a923c8e3320012554c0f2916684be0c225c0054ea9821d23879000d0d8d47e9209583700004c04c4b9994c01b83ccc395c9b6a754c, 0x4f0af6604ae236666a5a9715d4dd1aafd382a5c000424f009aef5ef8f782305e0ec20454571c102c874570000201093c0136869926f826bbd7be3de08c17838dc061236af58d22e0672b08a9c15fa8769d09a06c09c0b117, 0x5fcdc29c580a1b465352fe00004d8d06e52ec1d5d2f4158bfa9bd394d0a5c0027862a04c13573166b1162955204a848550d22edc08f2fe001342651995e80008d8613333415d0000261b84bcc00c33403ca9752e00008042, 0x9ef531625731669929eac52aaa84854964d89cc8bbeda8748525b3dab2d7000272a7b43539a5fab4cf40001304cc4d83aba5e82b17f21a9995393653da74b11990004f18545657304c2cd5090a23c5548b90258ac1d8a813, 0x7680019fc90c309924b38649f565d08004e6c692f5224acd0dc30000201093c35c5e952e68079994a5d9902645c0cd1aafd1f270567cc02d025d9fe18b38becd9b660009e14bb3202609830b2b9812f84ba4148b1fa484a9, 0x1342b9fcd59ab49444d0004bc9c25c3f9000108082786b8bd2a5cd00f33294bb3257a04e90cd96cd4e29d58015c6e24389a74225dda2642d737d033db000b3ece16840c818000100849e01322e0675acb596b00128251253, 0x4ee554b52cf6a4991c057a05a45d6c16892d38c6591d4ba7adb9cb50409ba6f5590f0c261cb56366a84570005e952e650132d6b14aa91752b48a6d206a102684d0004f01080809a46abf4e089a00010808278370af69c53a, 0xa752a53630540c000134fba06b129d4a94d8c14b58000840413c02645c0ce540f959e530b42fb36653000278084040a98f20260991703352ecc95eb5c9a13297a079a96f6c4d4c097d6004ba355fa3e5b347e921306352c5, 0x97c916680132d6a554bb5ca712a538a4aa8b511b316b0015468ca5d63545d3926ca74d98000265889b80335c0015192ed594bc9cd284c952e0026002640cb107c806a08b14aaa6e22f67aa8d484d89764b2654ad4954a800, 0x8cb15400559ab4946288004e286e1f8004f009ab98b37f2b14aaaa121445df3c1700093925cb37f200189e1504d3ee81ac4a70a55343db0014ee5526960aa540002615c982680610273025f2412985ae3f5194945ac004c0, 0x2584b00027862b85413573166b14aa9025424288bb7023d05c0016b626098572609a018409d22a3331d243167b69060b806a0b155375468a2979ed800020109c382645d4e29d4aa22a9a21fc95a889ce28d9b4ef25192345, 0x7780b2acaa04bd47e3b0001e4c4e8195522e32da92cf5b09dd0556a5d42ad4faeb8aad59050003363c967ad82aab5d5a0bf704dde2a8001e45548b8cb6a58545c31559eb613baa06e6bac9612820caf20933641482800275, 0x5f0be0002f842a8713b9eb3f0be000305a8c92536492942000080422a69e268313a06e1c30806026099170334bb522acb164bc9cd84cc29934e91aafd1f31bd62acf05e814b420a8ecbecd9c8a001854aa917170c555090a, 0xc204d173db82e01a81d05914905c3a4e6b966e4ad38a753b25127768a4564a3248caf6c004aa95290e510000840413c313c2b3403081304d40e82a4191551aac248888819265519428d64aa494d8be24047c4a92280028c, 0xa8c97984d22a58becd996b0003c8aa91758a32da92a1abed5a960004f13401357316705d6295554242a9151922ef9d245250009e1898266b94de75a71ae62cd25ac554242ab9553aa8ef257000020108b5b1304c2b9304d0, 0x7b6819ae23504cb1290e1562686982d03a0b466a42494d890521a5f90124a79d5a49b2557c2548f8be0004c0888f6c000420209e0130ae4c134030a2e0665af0ab0d626f6db761a95d49681ceba0a9047ca438a2b3e22168, 0x8bd5b8004d00c2c6a90d177b69b2a8b054352425fc834c801e4b273a952b925cb5aae97e9600054401a6349b95c000130ae4c1340308132d6c6a8bbdb40cb11510065f12fa4180798d26cb58000840413c4d00c204e8bb1a, 0x44a9066022e066c15255725a89b25453caf93bed4c6f6b0f589d93c5d96a8000101e466c878a47ad6a4000c053c4944dd7c000186604be4829167e572000040214c0026099174b44bb2d6ab554494e1938548a488f501345, 0x1080802615c9826806197caf40996ba7b436965734ee732b724bb552403725692c97554d59adc0013c04202066c7902615c982680610265ae9ed0da58af6b9a7797c732b724b58a5548b8cb166a848512f59eb60b52fa, 0x58a555679172d032c62d5f54242897d5f000098098ae4c05ae9ed0da5934030cc097c90403d6e00d40e824aeb556adb706e41292a6a5484be976ac56e000a5d3655160ae86d580004d66d6295559e45cb40c554242abe5aa, 0xa8cc5a4f266a5b4993926da796b800278084043022484276aea8b4393e996d68004f01080827c504bfd14e15c08a49512fa44ab4583b316076053154d93f6aed60005196aed5800490926a8d4e47287a36dab000d481359b, 0xb5800008278084c4f022925453897d2254f8a0914aff8fa9ded636ab5b332a3550b5cada0c548aa278593daf9f6c920c00001b6bed780066f4551322c8976bc0027802010a715ac6d5811492a244abe93e282452bfed6d50, 0x156696a56a456bd30d15a8a96ed8000a6d4d12bdaf000c4d86ccc67786b0ad4d9face528d6c58a554b552d51245f2055e5c8a8485299b5c002d6d59a5a979c350fb5a002d63024bb86aad50d4a29d1394f1b5a0012ee1b, 0xc81579722a1214a6696d264e88529e5ae00181124a6593f6c000418016c4d86e159c5811492a25a3332d6d2bab16bad824a93c99a9ad2d4af48a91a5fb5c002d85b14ac97e9ad234af6c00050da449d2d7d0e4c294e8adb1, 0x1a09796ad2b1a56b8004e2c08a49512d1c2ac3589c180176bad6b1aa42cf6aca73a514f6d8b07662c0d31418000ce6b61552d485144e405c957ad8800b5c9220c00bc2b38b022925454aeac5b0a9cce6b62c52aa5a944917, 0x4f8a0b0460bc1f0617e4be9393897d22550602d6648d6735b1629552d4a248be405595786dae45424288c13d5b0f5894bd81a56bad9253a4e4a400292a60a8929a4ba5d4b53a5b20005515216a100b1691d214a96be9ad2f, 0x2ab76b7a3543913ed7000028748e900044a74905c4b3a40030241897d27271129b5d6cd35db4aa24a4002654d94a2da000a8d5419d2724db5669f273b6600302292544b45b52cc91b6b8000100849e07919bc08a49512d1, 0xb6a000aa2d55aa001a38f10b6e306a0d25aab540060498127136d5065a992da80050c41c0695451845d3b2a4594a2149aa302ab7553abf54ab04142df684bb08a0f5022b2014aef088db4061c841e8a4e95ae9c56cc002ca, 0xa514bd38386a8b5613a5b7000108082782a666d3e282507811492a2c10acc07929a7926a0c2bd5a382f07afc9812fa4e4e20176cd14aff8fab153b9553987862382d1636d59d54865a9953a49fa67560723195aa2d85bad7, 0xc08a49512d15074d64edb24a8c1291b6ab6400302292544b460c4be5984a69e4e29349053e282c1182f07afc938a0ea63396d55b1629552d4a248be40abcb915090ab6f4d6d9254a476dc004fca78c692b13650948a77a57, 0x5980029ed26a1a95a90a53a5c97d2d559a8b5edc35b2001811492a25a29f141608c1783d41ab301f0617e4c097d272711296354f2daaccb6f6c932256656daa91257b5f4bd29db84b64a400309a474864b57b4af4d6dc000, 0x504bfd14e04524a897d2253506be19db7000992a35509f69299fc7eb6495aacb1a4e76d40061849f6c8006049812fa4e32048b27ea95504cada800526c08a49512d14f8a0b0460bc1f0617e4be939389665b26d4caea6264, 0xc08a495160856603e4d60bc1eb46714189392fa602fc57a90494d26a7ada16600b6d56cd14aff8fab153b9551a4730f0c4705b6d59d5514cb27dc05b75424288c1365b0dd140929000040212788fa554b5640ad8a26af27c, 0x201093c129c08a495127c504b31b532c9a1060001294f8a0941e04524a8b042b301f26933b2c60ecc70ab1360739593db0a9acb00027802010914aff390bf1b50005196b97e000518bdd660000840413c1531e49f141283, 0x214c4698d2b7794b6a42484cd54188800c2aa848511ec08a6696b11889518a23646220030aaa121447a1733362345d888000201093c604524a89129295fa8d4ddc7db6a000aa28c02b5b144aa42d4200219a84170d63e800, 0x2d4200219af41f0dd99800a674c9f1368716c9c003139cb3f9245b0aa2c44002780201088b9295fa8d53e282507811492a2c10acc07c9a5a2b3180d6c2d4d0544e40c2b57adab114cec1d98b0364e98aa6c9f492c04002a1, 0x8d20b66049c2d5902b6289abc45d96a646d034aa8a6593ee0193878666a848c3e25b0dd140b270014da9ab417c40009b1385d4d040000d2a805562a77b12a90b55b9100a388228b5b003114b33666000aa28c02b5b144aa4, 0x524a8b042b35a2c059631198020d93cfea8d5419d24a67f2770c5b2c3299aacb6ea6694139a5499220c0004202054d3c0f22529f141301659341b5277507811492a2c10acc07c9a6232f8e62bd46a8a4419e18b60817fafd, 0x8454d3c61853c5548b8c0c32bfd148834a4bf51a96ac815b144d5e4ee99a9a33b6d034a8a1e189e081ca078666a8485136508b44004c09864a5598000201093c2bd3711a494800830b14aa8831060009480f4f8a0941e04, 0x4f13f989d509a0bfd148834a4bf51aa4a67f8630cad1af04a64d3fc9477d99dd406556ca43d544b8b44004feaa09299fe18c32db989cd010694a5f2455a2c06a34b4622b44004e29a09b92cb34622002484974e4c0400010, 0x15e2fb5f8bf57eeef32dbd97b6f7557a869319d50aa969024ca544cb201a1a6c83000131246932ce8002830035e1965e1bed792f55e5bd0cb4005debbecb0000100849e189aff4535e094bfcbed502a0a4f64e00008042, 0x9fec9e5f24585c93ea34b4622b44004d0a9151588c184b932e170008310ba8524d4812de0c00047e9325b42e00177abc32dbed7e2f65fabdb7eef741849a96e854dc99333d1fa4c6d89724c558a853a539a6168752d32c18, 0x3f0100f098b96e966ac8e4288f691180001a1002000039888e2d840000040212785fe8a41c9af072001460390720000ad89080a90b55b9072a2cb421c3768d61b839000040212789a0bfd148834a4bf51acfeaa0c4d59ad1, 0x209e0214d05fe8a4aa9174ee920340e0282acd11b3facf3968426494924094a6b97c52677b283f0784202230009e0080423363ca682295fe921599412aa45c7027749540521ce7a12991a1c9694739535a502532f8a4cf0, 0xb20a100001008454d3c31397d3fd4f15522e302a8ad19a0bfd148834a4bf51a96ac815b144d5e4ef25a5a2654b2ff1b9536a91561b40d24a3405939e189e081ca078666a8485136508a10002454ca62e47c926349b193800, 0xbcd506a625148d50ac0c9591c9c5960000201093c5519feb46682ff45220d292fd46ac4d4232cbc24a66349a7f928ef3265a835325324f48d54d2e2718f8c9c003139ff34041a5297ca1127d4885cc4522d54aad2d680a71, 0x64f39684265486dcb0ab681a4cb25f4c1700ccc9b2bd5031a5ba02d2300030a95522ea8485333666000aa333666001a38f14a4ff2524a396b2d02d8d226c390359446fcccc000100849e17fa294a4cb2f092998d269fe4a6, 0xa913fd28b27000040212782aa5ab2056c51357a68039214a8568aff45220d292fd46a45ea891856785589ce54caa65b9118000040210f24f054ea8cff2aa5ab2056c51357a68039230b60852a15a2bfd148834a4bf51a917, 0x756338953ef508a10003d36f007542000a915467fdefa113f993b1dab090f0ac84906975118000840413c2fd46b340aa96ac815b144d5e22e20d292d1072a8485223aa2462ef00663aa112cd03a0b521939497795608c000, 0x20cad5760e1238519eaba6264dc8002860dacb00000d4588b000548aa33fef7d089fcc9d8ed58486ef2424834bab440019b2a63caf7b139072fa602cf5b0554b527720c2adaab54160ba95a20464c508930b61cd68034bd5, 0x59eb60aa96a106dddc83722543557640285cf55c891c8d44e42c82d74a470001070b21640022e146f4e1700051900a010002604be8fb720001093c153b4d34167ad80616802946964c0b45832c6e4148000f23365548ba77, 0x8454c7919b23000537548aa33fef7afd46b34167ad82aa45d3b8835a2c4c6029e24a93e604be90725aa355897494680a45a9826e8fd153c28b0200200a4472d10cc192ad4830ab2602c1d6052000040210f23369e0a9da6, 0x6a6d45935ef2aa5ab2056c51357989a4f98120ccec96a8d5619da6528ccb30cb3f6c40c5d310e7c40ccd9c390620013a90e21c00021010062da29aa303670e41880001a8c1175304600008383106200083a9123800008278, 0x3989468550148b531422eb56abb029105238214852d90620c4000f259eb613bac6062bad6d0ab2ac0c4000420209e0791552d5902b6289abc6ec8c0014dc88ea45519febf51a8830a40c575031000040792784eeb3d6c105, 0x17bd89c8398014aac88567f2124be194acdba4b2734a097a6485200092921d0110a00189a4f92d5619da51c334059fa4a0a4000cd8f2230005375ef59eb60aa9174ee20e7fd51a9088d898c053c93e604be92d51aac4ba, 0x3f010142000bdf21241cbb9749761b8004f0108084e59c60cd689eb3f0b64004dd98a95568800bdf34189cc097d20c29509c30cfd25230aa05254234392c9ad284c7ab2975488004c8995945359c8955420009ff40525230, 0x9fc62d201e1458b64202643f124277a6b062002815ef9a13025f48360acfe4243798262d2049d93a0030c61ab1eced2ace393a00189a489fd23c00042bdf34148d089fcc75244be292b6532265650a129a9e145821568c37, 0x5b20027136c97d302844f22929ae9ecb0920c412b2559c6a10004d09c4db247cc010b3065f0090a462e844f29fc954a4a6b9c7241321180000413c0429a09dc41a355fa462f78014dc0c54250291f3025f49d60a14a1bcc1, 0x44001460911220007924559eb613bb9193ac99a8b5320a7297649f20c089aa022000a181102200066c7927759eb6082aec20cd515a4e22aab46659e17e675a7a9f61b2fae4f80050c1aa4e800196d48340e05083014f391, 0x31727c11000996c4122a479255493149f0009ad36d3c5b20027f550c309299f918000042684e26d923e41cbe980004aa96ac815b144d5e22e216424c16a432dc01185b33faa832b180a7abd0220f829c48a205424289289b, 0x6aaf29a89a03de4199309662ebad5aaec5d01184c1311c2265fd89900041d432d84eeb158936066c2654d1066bcbb022105646d4cd009900078508447948002684e26d923e604be0453d08c26b5b2d0e57d014c852672255, 0x6d920e5f022aa33fd67ad82aa45d3bd50a02dbca4a434d8b46424c1a7b4f865a817009186db71997378f089979c4ec802ec7d6418e5355132000081534f066c210f24589dcf0acf5b05548babd3980b5f5ca43ec4008e353, 0x6de90d36484a7b4fa7b35219636db8cde9ccf39e52bd3980b5f5ca43ec471a9b556a26808332612cd2175ab55d87bd6584625e49dc83232141c4dfa8b08c000aa0154eea2d6c39f78c4014580050c144f78003363ca684e2, 0x40214be2aa5a93b9cc12c2906a8403ecd4daa9fe3aafcc6a8004eefac38c943ed4f5a98676a2c984b0009072f9c84e6b40d49bab26908d8838800020108a9a783363ca7136c97c555c02cf5b0a05162773c2b4641917, 0x1b2b5d5a0da33b2c86a87100066c794be59eb62733d40e2675762ea24c1c4000f23372fa730d579c1c4000421e48b13b9e19c4b4441a526d920e5f2cf5b05548ba8170011a8450a9ea3014f5a81ab2bd3653d1b6dc438846, 0x3363c967ad82aa45d3bad756838482b536aa7f8eabf30e20002119b1e420e712526d920e5f2cf5b05548ba775a332cf0a2c08d30521d08a153d46029eb501c45b2d756838482b536aa7f8eabf308c000cd8f259eb60aa871, 0x4a4db241cbe59eb60aa9174ee1191fd7aa1142a430c053ca2e8eb52196a6882a9f6a6d54389e208c000792ec5d4354983775340007923fa1542167ad84ee786d407153ebb08312e1aa2c1bbb26b40a2c0023f2494286a800]
private def c_0_4 : List Nat := [0x2ab30521b62a153d4ea93b6472506d3f26460019353d74e19d918004f01080835a9fd53241cbeaa33fc009552d49dd1fd7aa15218d71d53c52652bc9649f522a2a7e47880a291e77e7168489e700041d435a153400041ce2, 0x3c2c8ccba4367f2130cab66769724b54549e65c000424f00413bcbe396555c0117ca820e7103345c5ab2056c51357a854f53aa258520786b036a1cc780ea538cbbdc7bc5b4cb8003363c93bacf5b0415a9b5164cd5455ab5, 0xc32ad99da5c92d515279e70000413c19b0843c818cd0107389290229ff545b64be132916a60469fca78aa91718120c19a2e59eb62b62892ca9dc559056ce6754faeb56aba08e3536aabc1683511eeb2d9330b53479d68ccb, 0xaa2db25f09948b530234fe53c5548b8c0906b3d6c27732ebb1752b420cd54581ca64d6804b4869824c121b77a144984b0001e53427136c97c5545b4ff9fca7967ad84eea06bd2d1996784f3a439ea2586c89600120d9fc84, 0x453fc2361562690e8404600066c790319a020e712520455467fb6c59eb60aa9174ef2fa4189948b530234fe53c25865c84a3f455218cab454295a8c953e418972ea160499933acb401180019b1e40c6680839c4948114ff, 0x99b542a8b0d62786a6633ba68ad818dac08d3f271d8112c00127554a8a92ec0ddea0d4164aa3f481308230000629867dd4449c0c4005299c69381880010734018ce26d89481155108cc76604fe626088000319a020e71252, 0xa8d521de29a00121400b13889332498963cf41525d46a90ada8fd1dae097ad7a5aa5e94d2bc959c6904f380092754400ccc63e26525d0348293a4a997b03262a2a513ce002414854a665c0054856d47e66d704a2264004ff, 0x889332616152aa45c5c3152d5902b6289abc79c4cad4a323155090a6e04784c800aa200589ccc2aa5ab2056c5135788ba9aa074144cb2349c91aa2d4418aa84853bc132002f7c824b89564ab230009e0aa91716692d5090a, 0x541475b053da1ac8cf0a2c4aa90658b6f532d0dd3c62758f383c3581b902237ad712669906285690e9c000f259eb613b93e202bb1a9905758000080f233643c523ce74e002955247789a2a236f00085136d3c6c000000b13, 0xab556528d0516749ad7a667b8002428016273326124ba06939d3c93483254cbc91a696bd36d1fa4c959d38000843c8cd8104f0c4c00a4ba06939c3a776493330a95522e2e18aacf2d5902b6289abc20d1703318aa848511e, 0x1e4b3d6c1552d49de3290f148f58968fc568fc8614b000123a3c4a4001566952708f00028fd0d4bc956acc398b40024749549d56928a5a4df3221c8004ac99a86c984aa96a4ac080014992b266a3f6bdef0004f147e63a5e, 0x4aad168e44c5f40bc015059ab2c0f81f13be3f1aac5520ca7d761f100141567ad83e318c86c551c4309f99f10000348690d000040cd8f259eb60aa96a22229debbf325a3095a1f10009d4889110007c4f83553e00000819b, 0x4a4956414080009e189c449992141131f106265d3d468ecc369ebdc4bb56539b436dcf7b0d0b33e340cf88000201093c1531e420d8fbde0668ba9ec85044b3d6c15522e9dd9238748320a0445a6a432d2ed594e697a9e4a4, 0x3363c94a6156a432c5c3a7b4eb79d38001e4d3865adc7aeb5c713a7000b144c9f10009e189c44998c7e610221072144cba7a8d1dab4d3d7b87c52ec9a9032f2ac8b34e697a81d059aad0d262404ad4aa0409900177951292, 0xc353ae82b5245c0cdb1b5628649dd5c9d64c181d510f1ff19592016418e9d443dc19a309c8060000a188380d2a8a308ba76548b29442935460556eaa757ea95608285bed09761141ea045640295de111b68a41211bdee000, 0x66c79015528c3589b6ec353420bd058a385521c44a8c97a8e3095a93098ab520c085db29174f4b5d5a0cb170bb5f0b890835aabab735b64b5d3800c4ee25c48000843c80827802aa526831382f40dc3ba204d5ad86b6e, 0x5d8ee4a2c9d6ecc9836178000108cd8f261ac4db761a9a004e86c17a0b1470aa4388951984ad49853ae81b8762ad4a9ec823e2055d129474e9fd6b2b2582b4c5c8e569cc296f3222fc5e0c611e5d8ee4a2c9d6ecc98363a7, 0x1e466d2f51c612c3589b6ec353420bd0370f4158ae156a4055d11780c0bad0bb655be45d6b884170395f0ae5ad4514d89ac386dd9e186c93ac98300003363c94a315c2a9fd6b2b2582b4c5c8e569cc296f3222fc5e0c611e, 0x2f0000080422a69e0cd8f22aa45c6583345d56589acf5b09de81d0500cc91c3a41948d162602f40a828c62ec568418710c26aad50ff9e37e678c000f26a4b3d6c277156415c12eb6a6d59a8bad3180024d4814a45e000042, 0x82e01a81a41abe18109d464baaa6ac86000185668013a1b05d89d0561adbb0d24388930a9e8268a2b52a325d74e181629780c00013c31361b5a69ed594e6dbb0d25e2f1854aa917170c552950d70cc24f18b3542429b802c, 0x54242a869177da5e0000262d698183b32574bd18d2fe2d60003001304d342a95500c2c752451915c9b10353d588d70b596b0012297c16b000c4d86e15634dba0be1aa0a90c57000026098572609a0184b5d3da1b4b2b7313, 0x1f2b3cb402645c0cd7d9b32f0000132602d6c68bc06157426aa609a000108082780261b9a1b1a0c00993054da9e5ad1703363b2fa54247a989926fa439f45e2655081f367167afb2d06ccbc0004f004c13573166b1162955, 0x46abf6a61c197c5e03d2d25881e80054d214a84a0ac52aa45c7054f63a1a0f187aa43366ce5679becfd3249641489137542aac97c3d000ab35692fa240007fe6ca0a0009411250a3fe0026d47e487672841e300010808278, 0x742c6921cfaa0f2bace94c0003c94a07a9a05ac30cbe482182a8552026b155090a266d3c4d53da1a9b1f6b1a2980003d0609a01858fd502d604c1314c5888184d0000201093c16b0c004c13260a9f5344d26ca7b4e8cc8f9, 0x542b14b5cbe483542a90139680184d53d4d8c69a1a5d4ad55aaa4df4e15f27789a0015cecd806574002a4d484be704000424f00403d4d02d61865f0074821818fd1baa1548098262995cc03503a08012cdaf9a7b43536310, 0x2a2cd6295559e01a81d0400845cb40c52f14f686a6c382c6acf0600003c83d4d02d61865f0074821828d8265285328c9c1574b155090a69e26925d62a074125757c906268000f25281ea680610c146ca6519382ae9a790a, 0x58aa848534f204479b8587a43521de25fab0268005de0c12040982602a5e167b34a75576764a90085a1afa604843143d313a0b3ad21c518889cea307a0012a15c07a0009e0098260c05ac3d4d0aa55428d86197c9040389a, 0xb54220a6000bbc099898ac4c026a7594c13400079026bbc2b1304d06274158ae1552818240813a714ea764a24870fd8fc8b8889a28bd444e71455d2c5542429a7902540478a60000849e0080f29a0c570aa940c12057cb5c, 0x4ef6255216ab7220147104216275e889d0003c8304810f4a504d48929890a81d040083e562aa1214d3ebe09a0017783d09a97c18244c8102652682d07481304a626e9742225e9ff298002ef149a0f4165f0266695767635f, 0x1e418244cc31352040982645c0ccbc2c41f29b91aafd528b153b9552d4b3d5090a69f2e865ad825e9744ecbbab31bd2f0899b8f452843ba1137d2b14c24848d761230009e0210100c1204098260673c2719f83d653000154, 0x840413c026a10bd459afa58a9dcaaaa1214d148b96b3d698182d484d2fb67d96b000c0d34d4ca96fb4f58004f00402102645c0cdc3b248985ac0006090209925d9b9a0d7d62acf4d45a2a654b18ad18a60000201093c19b, 0xc004c1353a2d705d8d5879989b2a8d4e4c0ae000013a70cd03048104d341afa6a60e5ac000420209e04d06002609a61c89246cd29c53a2992e92ed599769cdc34a89bf1e12196b4a14297a8b358a5555090a22f5f091800, 0x2d45e14a2fd46a0991703313b1bcad8897c652cbcab885a3b0a7c031120014615d5700026cc8962648c005de00c018000609020984d123626ae0bc2c49b2ae87c89a000c570aac52aa4088baa1214479b82ba00048d8989a, 0x2fa9289180091330e40d7d3d75b538cbb24600009889a754e04d0010c12041316b6bf5b6bed564e0274000f213401800860902098bc0f9528a84852c569eb10918cb25e224448000840413c19b0c12047cacf2d15b144955, 0xa3297c4e800aa954dde09a0009e03001304c26803089a74276b98b3246c4d5d31ab0f33136551a9c980448004f02680309dae65548b82616642950ac50262269d5380c120661c89246982fb57897d2a654206969656a825d, 0x99096891b07a2a9810d52524600138a704d49a6a51230009e0b5813a754e044cc70c120413006ae62cd629555424288b89a4e09c6ab5578a2276bf30713a000304814e20181326013b4950d09d000a0c008e94de949304c8, 0x546b296eaa7022b20148274faafd52ac1050b7c7ab0b2cebbc2232f2b0c3c1d340054c99a12ec24e1446137a3d6002a8546a8892d34295bbc5f4000264c09a98395b000c4c09d3aa70226638609020993843f4e356a28d05, 0xa0b5cd6900020e5514331361a45d52015510a4d3b2a3594b75538115900a413a7d57ea95608285be3d5859675de1119795861e0e9a002a64cd09765194349230dd50c34388351433d67ac001072a8a188baa402aa2149a76, 0x7964a09613074cad5760645f04ec2587a000a188384b0960006d8dca74be00019b2a7688618c81b2e31c58645ea0003d31302622663b025a8b155090a778bd000573b3741628ad40009e0130b30f41e80031311245cf5955, 0xabb2a13051940c92aa809d0000402119b1e454c304810274e08ab3411331e9147e04c8b98ab132d62749195ba32869243162fab483d2f44bd5656a24b58a9dcaa96a59e4095090abbd40e759f85b047a553876491940eaf5, 0xa702263f0265a8982fb305af09b2542d4001206bed6d4e15596a00013a1803d48998604e9c33411331e914812d69c4a6554aa693d6900097497927d592d60004486090209a8ca604d5530918000c01ea618131131f8135de, 0x2821a07037f5e8000212780203cab62892ca554b509d0c01ea44cc30274e19a089a4409917033298248554ba58097aacac0000551602c00015b144aa42d5902af2c50fc3921d2c0366b000028c124248000600f530c09d3a, 0xa451f8300266694e03d4c391290c4e923494b4a844fd166b50a64ba4bd566b990a632b003d0004f004c44c7e0c01ea61d382469284ecc74872259a52204d4227e8b3542b50a62c0974bd12f144ab2b000015522eb15254fd, 0x69eb14852a111348813123b0e530ada489a0f9dae2c4bbc48c0006024761c3d01311331e3f48104d30d2189d4dc9c403554aa6b1127d082980000988998f1f8304c34861ea9148104d2e8b5be0a0ab104e8004f004c44cc7, 0x62648c7c978528d3d6290a54204c44cc7a451f8132c4a4b422c92438a34925e25e532c84ad8001e4c4c4481324742c304810f43e4bc29469eb14852a198f48813006134b112dd08aad55d2894c0003c8304810f43e4bc294, 0x5a40026edfd5800025a1ff49f558ad8000f42243048104cc4ca65879b346562260bbc750a60001e41e8304812989b9898f92f0a51a7ac5214a840988998f48a3f0262b777a828ac486981edbe72980007907a0c1204a626e, 0x3363c967ad82aa9dd762b426041864b7c16015d9306000041c2b8570009493d80f01e000130130c120444c7e98e1e8bc0f924653261c8913a90d3700100cb12685086be56ebc5f8bf4b4931d4ca9678c0980091cb02fddfc, 0x2f03e5372945424296282269e9819587a7db532a719948d2ea5ec864bc1e8000f233604db602601ecd07cac504498195978528d3d3b90a54320e6051f90947688b033c292ace068282382895090c0a7d6bda20e23043d000, 0x13acae5f4c048a91a80cc129290d68cf44d356e493434ca5300001301e0041359b58a555679172d03155090a7da48c0032b97d302a654e48a91a6088948f3fe80a4313a00257cb24d8224000f2026db25f00f9060059a026, 0x6dd5993653d4c600009b6c6561e84ec964c803e41923ab12ea5f26b5b34f2a7d124e853123d104aa96a9525200004db607a13a03e418012994412a99967f862d50522980026024a10b4067a149ab7391a1a5633200009b6c, 0x65627491a524bb5652f250a27424a614c00004db607a13acae604964c894a6fc90298c0d2900029804db607a13acae5f00f90730000daa4c692a892243ff25a5d5584c891d2fd104aa96a9514c00004db64be01ecfe1be19, 0x28cdd97a8001e466d4a29e180b51f0ade56ab0d7aaf95a80015c99f1e6be40019b020b5da90933846c0d58d978758c3485f64cbd4000f218032d4f352af8bac981266eeb50002c504498c00482bf69480007a02603db6483, 0x9069764b33bc32cfc00daaab097e904c045c0cd6a28822eba45d0275ead240bad400041caa28622ea900aa885269d951aca5baa9c08ac805209d3eabf54ab04142df1eac2cb3aef088cbcac30f074d0015326684bb07306d, 0x4c5313001301e0059a263b36025b64830a4adaa8d484bb56193d0a9eb4056a05200066c7901301edb241801b54976ac25fa40a79a9015528b516b2b2582d38660c15bc49497b775a80013c04202054c1356b02a04c07b6c, 0x542b3d6c15522e9dd62ab55d8b856e12027e4155732e690d4ccc9a737ec99ce0673320008382a33200260230ab6460a4b439c8990a60000f404db64be01f20c00826298982fbdf94a57f12aac00a58627fb3f3321480007a, 0x4c8b819cf499a928a6260656c0e8926b0d0d0e9e4af4c89955ece4af5264ffa5ba549d2ac59b4fc8f162a772aab3e359175b05a1038e018ab0085142156180a60001e4b3d6c27758abb0cc9056c4d4d4035a580000cd8f2, 0x1e466d4f07a026db25f00f9073019a02645c0cd62a772aab3ece5a83c245cb41b3181031458715a30454fce65d8ba9ea1265160000980f00209acdacfb385a062ad40001080827802603e8ea556d92128f87a97d20e60001, 0x5f6000cdda2192d1400278084040a98136d93001322e066a208bae917409d7ab4902ecc800321ab35693a3210007fd2dd58a549d1908003363c94a2d6564b05a70cc1c23056f2fb5fc000795615d649ad2afb0009e021010, 0x48eaf660243a14c0e7aa8b02abf94a56b495338342550028b819b21a7b4923c21bae0cc8700c0b3e15d93362658bed5b82768c81c490aa8d6a2c00154730d18000f2336bf921a4a99cd157daea7c2b5e08b651cc480a3376, 0x5bc708d81ab2b0c29672f3156d102b869786708000f2336a501b2d65a6679852b46446780007a026db25f00f9073001326065627581ad42d6a2d32343acc9b29e96b0001093c010026db25f00f9060993032b0f42756a16b, 0x33c300228cc1c2f846d28b5d6495ea3d5272114005a524ca2c000421e466c0801533caf41356b0f404db64be01f20d9a22e56ab5c6c9c224cf50878ff279174229cc02c1140019b0203c80a917126a5161ad756a6793d2ea, 0x49f51ab8274a7a1156a4960132fa80a4504d5ae41b325f6024000f23363010bab953c33070be172ca2c928690b2bb1eab262764c82fbae5f60007919b56ab0d7cad40003c8cd87a02603c00b344c766c0481553cdb241917, 0x6681e82951f9094752a94c48742a7a96b4c6c1442815b37446a4294bee93eb85f9a8c9d2fe2d2a7b7f422a175a802560b4e5a6330708c15bcc2945b225d81480001301ecd131815528db260243a141ea7ab0500366c42d48, 0x2aaa51a7acf5b09dd629195682ad70e5455a04c0790a6d920d50d7ca3b47c651e19083026002645c0cece5114c0c16a407149f1c64b26529800009b6c98009995a60aa15192524fa901e80019b1e404db64be01f20e60001, 0x975562b925f762bec0001301edb241cc004ccad30550494ada6696b0003c8cdacf5b0a51a7a7758a4295081301edb241cc004ca7abe125a3f2103d59c2994455aa60260419828b0284c982b86975653000278084040cd8f2, 0x20c2c1930ab02603db64836e4b165f4c004cbed303032841a57f3eda98919238895f6001935a058b47e8eccd494381d88605fc0013bacf5b041858326b402adb92c560a50834afba3f47666a4a1c0ec4302fb000fb6a425d, 0x2d6bed5aaec5c2464ce90555cd4dad2806c4c85f68cb6e02de431e216b2be594ba97a9cc290004835ca7e24716ac14e09fe7f62d4000136d92f807d1d98f3357f2554d739257a4164200263ccd4d6991a1afe0009dd67ad8, 0x2934216232138200029026026db007b06beb2fa60001656982fbd50bf2915295fc9f6956fe94c000108082783363c8130136d803d835f597d20e60001668149620b344abe925d73528a84852c54ee55567b4f5b05330c33f, 0x1e404c07b6c906b154a34f196b3d6c10a5425553bcbe980bed5aaec5c2464ce90555cd4dad2806c4dc05bc863c42d657cb29752f5398b500004db6026a113fca4a605a33f04ea6a4a40002901301ecd1b6026a3abf92ace4, 0x9e89ac5a8000a404c07b6c906cd05aafbae63e6794f44d62d4000f2528b155090a69efb57d8000a404c078014a55cc5aa4b16a00009b6c97d30007b3404cb105acc116ec8120cfc16a00000c8390892e5d4bb4ba2dc0019b, 0x606bee3f252000099300136d92f935c8dacd53844a464a4000a6052026db25f4c001e0059a0262934216224b4832bc5b9c14c0c0c44a6ca7a91a468b70012be75305a7a9b0e08004f01480980f668098e08b51665e1294f2, 0x59ea848534f5b0949a1caf57a73123d10a988b0f08685f65047051f90895d21a4a99cd143029f6ce2ac8292d5aeb099aae85c2d55be0f7ca80c185c7189711cc915a867064a6a520000993001301edb241cc04a54f53654e, 0x6d920e6033404c981295084872104e9781f29a97dd4c13a0000980f6d9300a60b50a494a842439080993048313aa104e80002066c210f22a69e0132602982d409b6c97c03e41cc06688b819ac41668957d573528b153b955, 0x458954f0abd39933aa4ce368a1812d26453e4b6952d75a0df0a32dc5960c1ed30f88e2a87207e58c81e07c4163068c3000013a5305a85202603db64839800059a5084c690ecd8f990888d4225200004c5bad12982d42900f, 0x1e0041322e066f68490aa0fd03e1d1b2508002ffdfd346000211533360413c0f24a55cd679685b009859a9469e429509552d49dd6281301e00525b345882745b94c16a149b64be907300342fb2823828fc84a3a90ce0a4a, 0x496276a451fae096b018529c75cd3b9e1aa2b3cb42d8ad8a24aa8b35289e9a7aa12d4b14a64c053e6745590528cb5d613536aa3847bb5a3fca01b132c5084c8773a6848164bd3180b2000aa3bd6300013c04233604079013, 0x59eb60130b3528d3c852a12aa5a93bac55f489641cce68a165762b45c0839b934220c508b4acd5dc2c1935a00d2df0548918e65e8002783363c85b81301f4752ab6c97c0043051104cc1afadf7bf37f0d1e00c04cd1292c4, 0x6d920e602ec5685590734228439997b5315ebb98520458e2a5420f0288faa1116e1520013a8f01e0000212784585a0548910f91b623210360d20548000201093c19b1e41800980fa234768fb6c9805305aa4313b54529573, 0x584ba170b536ab190708f7ca8d68ff2846171c4779113250921a14d365108290000201093c0f233604c07b3404c9496200149627430548a3f5c288d1daa35cd679685b15b144955166a513d34f214a84b527758abe91294c, 0xa40013c19b0843c8080136d92f9295734ef300a600f66809962001496274e09cc16a90c30548aa2b3cb42d8166a51a7aa12aa5a962afa44a2dc2948345c0ce8fd1da235c1162553c338d2b97a152a7db38ab20a5182cad7, 0x13a04c078014a492c30548aa35cc130b3528d3c852a12aa5a93bac5668b105bad12982d5b64be907301219c1398149a912f1969764b5584ca97da5cce9908b0f0a74a7b2502010f148dedf5c11164b5df90e1032e45c985f, 0xa4009304be906cd02cd59a9125d2b34392c9ad39a5ea7b354bc0f94804cc300004bb25aac33b4be8266a05900004c07b6c906004a60b513a94925860a9014a4225d92d5612b25f4a3242642740a400079278084040cd953, 0x112002601494874105480004c04c07b6c0a4009304be9060059fcc10c166c91ac52aab3ea89172d091862aa1214276a2a5d92cced04d05af98603000002603d9a0266d800930001b3698d2e24e9a2274000136d93041300f, 0x59f6a0f09175b030038a9f5d8ba89812620cddc5805764c1800002602603db60520049825f483980004300a99a941683889b54165125484a02164b55811095a68a554b54a82c800a0f415828016694111824048222044a6e, 0x6aed9e182f031e2dc00015528f84e12d416a000cd8f252941e82ad6564b05a72d311233070ade614a2d912ec16400282d0718222400559a909412dc96a54990440009750dd27a43ab341d280850003c94f01301eb153b955, 0x7a01542b93264cd89963a61de000210104f03c80980f6d920c2cd1f980098290024c1211828a9a0b41e69a9e16a3000aa94ad6af68ea5597c8b819ab757267c13a175a8b9da4a0724ab70660e12d0730e35a55cafd576075, 0x1802d45bb451dead56b93024ca2e088e66ee33c2a85764cd899638c0aa000cd8f22a604c07b6c9061668fd1d0a521054cd468b34e828c004c00930255a0e22127d5853d301829191c2ad145aeb5c249490146104b6096b77, 0x1e40554a052026db0078599082a683d059800980126060b47e418555acac9a72d311233070ade614a2d912ec0aa0007919b2a60540980f0a416669b6c9082a6828260049828fd1d4ab41c4424fab125a6008553d35182c83, 0x6b10402a80002603db64830a41668fcc004c0093048460a2a68ecd3a0b41c30015164006cdad10aa024048001e466c0980f0a416669b6c9082a6828260049828fd1d4ab41c4424fab130042815ad6a502aac16641540019b, 0x50c57c2784f0009e07919b026db25f05298003c2ccd39082a68280190747e8e82600498182d070c166c428094820545956b4aa2219a0f9ae0cc86029e16aa526a2b757209d0bad442081c928cc1c2f55459395d8f509012d, 0xa06524228003360980980f6d81480126097d20e600016681668fc84a3b34d828a94ab41683a9e0c0056b5d9b1f22144457049f259328b216acc804a4048324a7aa740aa11477d245ae13db2809000349b404f26c13c00107, 0x498004b13a0741400b3464766d3723f3e2148000136d803c134c09072f8290024c0026a824508a1542ba4a13b512a2a5d49f34c048000f45ac2b80002603db648467e0241305200498241801c31866d536e52e15400505, 0x9a58699dd2b4bd6b2ac8570001481301301edb001260012c4e81d059a5856a30558a290d2f4c29aa90126c0892a1540002602603db60024c014aa300962740e695069a6ad92eb16ab330926a408112542a80004c04c07b6c, 0x5049f269d060ae9802ca4d0c0905204c447f4170c25061b2e82b800bdf2fa4ab0d4a8c3a6961a4bcceea334349154524a6c924180005efab356aa525f90b47a6a25d47e932a34b892a9252a4990b2002f7c9a4832f986b0e, 0x90cb3d6c009c2a478811554eeb158a82645cad56ba0e2604195e13c1cc365a98b0096f39e51ca64d6986245f0c6075c601d00002589e15026db00782600541681a600a41552444444754521a3f49320a430570a4002f7802, 0xc2a04c07801668db01331660a88ea42c41675cd4a2a1214b153b955204a69a7bbc23c92509d5890cc69a18aea78a6532d1d4e9266492553c296e92495928074650da7d7398e63ce03a000080f2336108a9c9293204c07b6c, 0x6d921404b070af648293345882cd12d7382eb153bd1d8ec7f5161e1ab118d2d32492ab4523a689621640000d47615c005ef99920d86b0e0aa0002900962604c07b346d80980ebdb9fcb12b99f103a0013c0f233614804b13, 0x64c1884438c0fc22000154790220006152aa45d628b862ada06938b10a0030a95522eb155090a5321e80000904c07530307b2404db600f10f20a4ad130c096ead06000120a42a5a0c00013c0100840980ea60a9a04c07855, 0x5a386d9c24cc341e928d2a1100013c042020025898599e4b3cb415522e408b52c5a100980ea60a9a04c078556d930983d9262a0059a22e06691d234b197953a89a6d4d13d29ead1a491452625ea521e9b40d236703042866, 0x548b29442935460556eaa757ea95608285bed09761141ea045640295de111b680c490991a1c969389ad39d6b45c8569ed7113a0000e80904c98183d4d0c091e5e3130b34200980f0aadb242d9261acd1628882f09a95d476, 0x594b75538115900a413a7d57ea95608285be3d5859675de1119795861e0e9a002a64cd09761146da0304ed4d656388351434cd855898a649527a48d6b45c85536d716793d2841270a2309bd09d000a188380d2a8a308ba76, 0x3363c9b401301ecd07c815012c55c586664c189c60336c2f86b50a679cbac9f03300041d4315714c0013c04202009ab585202603c00b3445c0cc490aa177148e79f37e80cc0000d20e55146286b0045d52015510a4d3b2a3, 0x66b595934e5a62e46e2de6155a9913ce5d84f8198003360407901301e95a8eb341f32c536d3d02aa51b64859840258ae15170348198dc56ab5d6a093184389b28c94f4a6576aea24e50de812e5b6d12bada0082e2419800, 0x92a164300004d29a937d3e0b20001301d4c002409b6c9840cd24249a9c0cc0019b1e404db64c20120980ea6060f6498980f668156a6859a1018123a4697953a8988802a3e54a4f29629b5344f4a7b49168c5113a9312f529, 0x66c0d8385262604c07b346d89264308813ab11355085a28fc4400003a0241326060e04c07b6cc2a0cd81a4990c22123a48a22c4e5926c15d3c84e8000138541301d4c00cd81b07b2404db600f9052543025bab42200048e, 0xa113c88bad82d098062b075424290a2473fa47a7a53d48730a42cb148d53a89d4f4349a15d2d1a3a900f0b451bc418e5ab55d837082bce7d6d4c808090000270a82603a981838336062219554d10e07400009c2a0980ea60, 0x109c385200177803a410673dc564c048ac827d4c11520cc0002695c0cc000834f6098000099c40740000992604c000094969ba7100f0003c8cd82602603db63340020270ab130a407591d9b4dc92d62a772aab3c81263, 0x15c9984eb711b73785b8000122584b0000274344ed3d154959a18ae4b146d33261aa22cd365441540028cd454ba2cc00009a682b800026a582a800009a4c274002780840411cb4d3f620c440004f01080827e47880229883, 0x556468f7933000b9ccf99e22f77a5fcbe1703bc7c8827c248c9f11a234000792e12460007919b5683e40019b5ae3bc00009a6a37800009a4e33c00550a2f544620b3a8831400009b0231000550626c5586896c34dbb0db3b, 0x2984d49e15f2d6000cd8091e4f60af8003363c95a94c000b9ccf91702a67aef4bf97c2e18acdea44c4e82a439844cd5f081298cbd729b02660018a8155ce67ccf11757d8f840b2f6c2b94dea9c34cef8a6000bbd2f989d05, 0x2f4000792ea2f0000792df2d60000a99e22e210d8ae5234002ef4be15925455313a0a0557399f33c45e5f8b862abb68bd5016e90c62a6da7d4f067c7f6e236d332531bd1f099841aeab6cb5b8e2347bc5b8005ce67f1f0d0, 0x1deaac412a66606a4de3c23840017399f22e6786db7162ad944097a366dd49f9c10003c9701b3000026941a3000c4d8ab0d02a6788bb1660a90e8c896c34db9363711b74fa6f5212345adb597a2f0dd49f992000dac90178, 0x1de3e46893427657cc90000136d0e100097cc4d8ab0d97eb9ccf99e22e07524444a3354521e1a6dc9b0d1d0fa7b4f92a3711b71f26f1c11deaace108255ab715302f660c49c41a913023a1e1a900054d3c02f05e0017399f, 0x3c96f1a90015d0b28385dab9cb28002a80e01c0004f0594b280002ab9ccf99e22ebb53701d01f77a5f4bf61ac4c560b8a0b40c4424e92a2a85ba4888954521992c346a5b704138436d3657515c68e87d3e5b6950e0c7c, 0x4faafd52ac1050b7c7ab0b2cebbc2232f2b0c3c1d340054c99a12ec0b04c5b985800066c792c1446000b29a939673cf99cb00066da71f300066c792b239e000b29782687046dbe12983bd6a13c1a057ce58001e466d589c1, 0x2e05ca554f8001b8b15ad49493027b39e4f06db754a4000792eb4f6001b8b1527a981baa60000dac6e2554c0000cdad64aa000b2b1551088cf585819a948001072a8a188baa402aa2149a76546b296eaa7022b2014827, 0x6e6a680037162a2e06da8b6cadacbd1786ea4ed4a0002ca3bc7ca842684edab95f1a2a2c0019b584a100049597cc565fcc27b6c7e8b8c54db4fa9e0cf8fe94e3e1cb4a49f0f5a826a472c0037151070574d996ca4f5d1a82, 0xc34db94d27f5626795919f2ea61cbf17f8570b513ab40000980822744e0013c2b25640014659a5640007919b5a6ac400315528a21748ba19aa694d0002a8a188391754805565288526a8d6eaa75820a16faa50b14842b12f, 0x3a03eef0130672f989d030a493a4ad051589640a9925b0220551cb568ad00016592b2f989b1561b2fd8b30548746462e1a6dc709b8a6c15c68e87d3e4a91f15a5216a4a094a1cf3e66a49793d23ce8d5a0002cac3589a43, 0x3d2a2cbc29f3d20016295522e36d67ad84eedad3da0e6d2419a98f96a87a45f0d03f4fd0f4800012b08035f65c95e2714b34ce9c653ac40009e021010110b3cb423969a880e02c20008528689d5741ea908ae4b0ad80026e]
private def c_0_5 : List Nat := [0x53e3bdc72d31a2e21c58530a6000cdda25a60015b31a686b455b000012ae83d522a6a95d6880059e0e16c15522e0753bb24204b1527495626c5586a43c34db95b2c4154c59828db6e357062cde3849b2908ae3474f929c7c, 0x1294929000a0b41d89cbe9472252048c94c95d290004b203d375de02607419cbe97ec55898aca0b40d27495568b14aaacf20445d6c0383d33095b2c4154f6d8fd1718a9b69f53c19f1fc6db714cc94e6f0de8f948929178, 0x80c840004208010000010218430000f2500a0000042020af55e8005ad2256f30648742027d7c1bd4892bb0a00136970a5660c00004ce75c200004b255bc00004ca35ac0007934f5680025f2594960cc022424a452529000, 0x678000cd8f27a2ce000131363019990004f081d038004f054c1ab3000136d954da5c2961960000133a195000983301b14be9a091ca4a4399736a84aa6642e90651e064736592aa6000026c7b25000304eabf2646000860fc, 0x5b05540eca816ce00778f950930655af85b8675b38ab20a3dd971236a6d559ab0b6b4d44fca8054d422854db658a7860125aee7569c3f6276de59844940e569a441b34e0eca8332679456ce5145a6789918b6000c8465338, 0x2a8f25a48000840411cb460003c8578af0003c88b1160003c97633c0003c93d27a0009e10ca19000050fa1f400054c120240000501202400054d3c02d54c000a984a094000b2cbe9a130162aa1214ad1852474ee7315eacf, 0x864c60a915100132e7e0c93be3022db4e69e0002119b1e404202b4e001300a4a439f8d240016559eb613b905678af0833365e25547cac559a5a624c4a0709eab6289495601a34793350c9a49472a306d8c16330d4eca8800, 0x3c9409520005940ecd054c9de5f1cc57b1250cc4a09491d678385b05553d56c512ad0852c5980d89933516a64159e0f93664595e1062d2b35590af5e2cd8a8d4ca8ad1902479693422854db24cd3ebd4ab2c706ca396e, 0xad8a24852a14eeb154f9692323099e1b36be8395e34220cb35590af160cda3c9d064c5b0b1d3b7ee610243186d85d0240002a8eedb6000836f7cb616c00066d61b5f000b3d6c2777d6f287e35c00002672b4f001862bba81, 0x2d8000b2cbe4b214d294d048e9dce62bd59eb615a10a542b140eca89800dd4b04a54d129010243e91250c95167f2a660c8d1b64f4a957a316d1940b4f9b33ed9da6bc35515ae508196122912d3090000b2a5159eb60aaa7a, 0x3566f9cf85000112a2499a2c70ca0d94728e0006db7127add66f11da43184ee0c93e8facee0001e44748e80020e14028000012740e8000a12740934d93a000284cda24d63ce80004f0d34c20006e14852c0ae26cda069374, 0x366b363cd0997c91c28250af7634280002ca14d295094b33693bcbe398af567ad85684295095558a076544c006ea594fa852d24659e1b365ed7d072bc684418e82cd6a6ac8583368f2c98281dca714e8fc13c0cc51d03b48, 0x53cb3d6c1554eea7d9e10627c2c19306676051ca38001815ddbcd381b251c004be4b214d294d048f300a4a4369332e6d24a0a136592850000594aaacf5b096562aa1214ad029a529b4b84b619d1f25a41ba969a1601a3184, 0xa714e8fc1471de3e5422f85b8675b38ab20a3dd971236a6d559ab0b6b4d44eaa807ec4edbc8646611250395a69106cd383b2a05b0c5ccb665454f19aea28ea56992c6700ec001556b8328b60002a61903200058b5de9d125, 0xaf4cb260d770774e1532713f1128a8824048000b2acf5b0ad0852a158a14e544be9801201dca998236db893d2a4dd4240002cb2f92c8534a534123a77398af567ad856842950ac503b2a260050a1142a6db2c53c30092d77, 0x40a14000278418120002cf5b05553bac553e3659e10627c2c025b260cc0ec000534b32fa542529a009044580657532a72464d92ac120002ca14d2901d9512fa6025906ea5962a775424295a30a57a7305b04800811521149, 0x6aacd425b0b39a1919844d090571a441d358540a448b2b5488c3587a329a8b6515076001699e27d661800131363024ad000483254284002902d8781869304d1e64122a2520000262a25440028c11e544001547702d800278, 0x96000123134b20eda7cd95a20ec00165049854852a123cb3d6c1554f55b144ab44b2ad88116a4eeb1589b150a6a5925ceba0b40d0a24e0a4c929c53a9d9288fc2439840ec778f9508be16e3826ce2ac8293b1eecb891b53, 0x1e63cc001541e63cc0027d4ed8c9762ea5c03cd85ac32b23316fabf6843cc000d91a0f30680000136bca80002ca5e0d4be1298d7d6a0931563ccac2f35643dca40001e4b387b80002024c49800c2a90d8b30512c925364ab, 0x5e63d868000c2a9f136d3a62740e75b15ad4dc2911504cc37879b822764d0ac8d01debe068bcc1a0000b2ab704eb509a8485f1055e61512b20013c21d26a000b29506783e5a113e2604d5590d05a83cd7c3ca1e6000cd8f2, 0x2103cc77aab2b2be04149d6164cc9186416cf84320005b0b9d76b15ad44f8ad0f02582d98c3ca2deb4e8e0b6000551d415a00066cac959000a31a51590004646cb61266198798002ca5206827b42ed953d0f95082ac7bb0b, 0x3366847800001b6145680088a45da12ee41c4240ab3655c2544c32f06cc3c420950000344a89500025456b3612a000cd8f26442d800165c2a9f12ca4baba22189d0349d255368aa9d94e9344eb1a0b616dab95cf5d576841, 0x336afc960002ca96429a4baba22189d0349d255368aa9d94e8295059d6c570aa7c0c80d92a9cf3e6ac4cf135090371729a9564ae4cfd6a16c5999e2bc27cbe44a8ad6eabc4782c91e642626b3e3ac190001530403cc000f2, 0xa329986836f1a000004ca5266000b283b0a692eae8884b209189ceba0a12dedd1763f2aa6150349d29e4a8c54da2a832288382a8c8ba233d7664963651c4ae413b4226a1219e38227650e099336a01900019b1e4f5c99800, 0x55066800127286e80b7800c7c365b095c0cc5b0001540ca194003471e236c3295c0ca00313b8d2b80015cad81f26cc4095a000594a40d04f685db2a7a1f2a10558f7616bcc7b0d0000522b56154f945d89ceb62adadb8538, 0x67c75832800c2ac4e75d050973093e3dba2ec7e553151a0b616dab92b4b9ebaaed0823d032908a705f5340b32d83bd55adc55a208f7c9d5ca48d97b12358670e189861eb2cb7be1334b8d9f03c0ca0014303c07800143107, 0x594a2149aa302ab7553ac1018a381f82006b134100002a60640c8002cac4e75d0509730a8185262b8553e06506c954e79f3562678240dc5ca6a5592b933f5a9300b62cd4e19e1355784f97c8ad88add578ac91e03cc84c4d, 0x4d530a53a46040000b283b048c4d8a8534b292eaeceba0b40c4424e0a412e614aa7b745c3203348004c99c8ba0d3b832a8822eba5119ebb32d94612b904ed49b18cd090a09c1377a700649d8207460800000d2a845d3b2a4, 0x196d4a2a8200003c9ab0640004098aacf5b05553bac553e3659e17827c41ab50b06eac983303b00145d58538a889b459835000076682c200b6013554c04800029a590498558983b0400766834f9b342044306b00c1d21d4e, 0x9b0706500009b0283500014d2c82002ab153b95559e45d6c02449694aae804c2ac4c812c24853ae82a4e09730a553db63f45c1a97d4d02cd36d3a9d92501d8ef1f2be1b49054f6d4daab5139ac98c31efa4548cc6064, 0x25edecb78001bc631b40d2af2668000091e4f88c600027adc6bba819b4b859fb034c45b12c521196d4897b7b2de00004d362d8000b2ab4214a8562d4ca96342ce34f9b2991f68dea4495c680009b4b857da64a422b92c0d0, 0x48f1f25648ea71631b893d3435dda7cd93346712a5221a00009eb719b4b84ce5217684d9b40d2af2684000cb6a44bdbd99c0005955a10a542b166811b6149106826a48f1f25648ea71631b893d2ded3e6c99a4a948865b52, 0xf29b43c800634d0db73064c98646f33f6087400054ba992369d26c60753e481c34c82b8e480049499a481c30005bcd09ae8946c4000143926b80027837068400042020888b78002cb3408dac55424295a16f9869106826a, 0x57ea95608285be3d5859675de1119795861e0e9a000ca995393523b43f14cff54db27604f18004949aea69dc0001082b9d500134138a6a50e740e8000a97532681c9634d0e9c9d060c992840de486994372dea9e1e4e8000, 0x27a2d811b79678370a05646f431070d4d1a0000a98230460000a0230460013c21f3de0029bd386e2a786d8c0ac74892b8de6d034ac71eb000024f19e30005514310701a45d52015510a4d3b2a3594b75538115900a413a7d, 0xbbc92e6811b06ea5868015b16015679d007130ce216f342692190d0000596ef24b9a046c1ba961a0800441b15ad30e44ade60cc0d21d08a14a78e8594a714dceab713b878cf58364aa73cf9ab133c7bc609a9564ae441925, 0x9853012354e99f50d0d25e3c600141801bbd5e23db2dbed7e3045eca7f7eb05dedc077ef075ee3a074000611bd6743099d00017ef0a5fcbfd807001d0000b44a000560e9a8e20004f01080823969ab3cb42d1440700a0000, 0xa107bc0024e8307ac000424f00258985748f29649cc44d478d33b4da70ac29ba143f620c035f6b635e2554b6a009b53a5473c600004ccc9f153aa7a664c34d66ea4099e95e72a4b49c78cf1800a7e742a9cc23c6900f1800, 0x80e4c10c80001339674a5740a0013c0420200251cb4d6267f925ce29ca99d9a2592807ec419fe0007acfa33958a555679172d0b915090a1347f8005f68315e0f79f4001552a99efa154251fa5196c7bc002409852dd1fa50, 0x9849f91e24099e2213ba0570e905924934cecd275caa9dc96561214a7093a4a5444bc8650ea0c89a78c0019b0843cb0aaa121447967ad82aa45d3bac543255842285156c5d6bae81311e90c8003363c997b48360b70d32b5, 0x47a80910c533fb3edfca4ca1086400009214a84aa91758b24d339febec26abc0e994e814000090849e133b344eec4d2c9406873950a24ba7140cfc21d70ec910644d3fc000080420129e189ccc3c6c1e7db4d4727faef006, 0x43e8144d23d4048862985700002589a4b9c5395372d1668965028004f0040210096273315d34d472815222193fd38925d0349d254a0259a3e65ed79fe000ae8a050d686850a00000849e0852a12aa45d3bac56260184d4b6, 0x24032ba9c486568d0d6876c50f8000840413c0060028a57faaa432000852a16273315d15522eb1583cf8a9e816a1d4013497a914cf4b89363e5a34d49c29f1fe0001093c10a5425548ba7758ac4e661fe60f3e02b9fd, 0x4fc8e5a6e155424288f2ba2aa45d62a676693ae53a594289a938d22a7551139886108b7197ab537c6c0d313027d018430003365548bacf58acb9a431710cb5d568988f42180010a5425548bac5bec26abc21f4ce9c653a1f, 0x40212785f48957fa2935e6a219940000026d7a614cd23a4ad354d43a52bce29c6185fc886000024f1b13998ae82b9fe43e816ef50398421a7114049c9664ad1f32f6bc2b8004f0040210f2336c4e661fe43e816ef23c, 0x26528e94c3239028000120402127892a9869a4a5930cecd20614446e30d508b10946aa1fe0000256254eb006c259a4b4dd388d800058953ac01b04dc9aaa1cb68f9634d800001344e7124b28150e5b50fb1a9c23e1b0, 0x201093c54f47a81430a223706b91dd434fc802251b0000040212783c6c4e6630d59e5a02bac460f3e2a754f10c6c0ff205348185111b8477622a1857000026712204d5262472614760027150843e93110000b1a9c662a1f, 0x60f3e2a754f10d33cd858001f50e5b4b349b6350fc7cb469c29f0860000253c04202153ea71b092a98652c910c2888dc1ae4d09b4f4538360001461e83d00000a1e83d0000face23d0855174483d0000faa35439124fa800, 0xbbc0d48da4bc11343058651a185589b4f9b342183243388800441b160f31135057490926a70200014e183d4d0af64c430870ae00004d8210c000f185710c15c0000910c220035f66735e2714b34ce9c653886000c4e66331, 0x2aa45ef7cbe0269dce62c59073012b0cb1bc95e87c8623ae002ba7b298cf0320da2762182b8003363c9eb08600125167ad82aada49e0f96b83642b8002aa45d62aa12155f29150daeed0c27a571bc14c0003752c96429820, 0x180a7854cd43714344ea58370002ae3711b632da93903700006029e6778659fb05385541255194ac32da909d6e236dc81b00017be4184503a04e5f241a0814e68cc0686dba9e209c333519f857a44ca52b8de0ae00167ad8, 0x9a2af66003752c15cd80ae92c93cdc48498325c65b524b143a8da66388c8059c4a404710004c02ab2fa60b8059eb608ea7702607403aa6388dce9e90d1f9250201c400009a8d1c40017be6048308a07409cbe483410d80ae, 0x9800dd4b3436dd4f104e199a8cfd29b052d854132d2290d5412b0cb6a4475c024a13a3150144a54cdcd5010d25a3f13d9788b6838833536a87e8f18000417bd9a00f0049ba4184503a04e5f241a0814d6115522e9dce62c5, 0x4a67d465b5223ae028dd234cc950599a34051295337321a4b87e14c67916c6e1059bcd4c0f0b300041c0f01e00098529d1b3ea000103344dc07409def97c904e24dd01e00a41845a0814d612cf5b05548ba77398b1668abd, 0x3c6001a90cb1800554f148af89edb29261f2ddc969e300189dc91c400148994a571bc4340002066803d3701d0277be5f2419a34115e8459073000103752cb153b95559e7308bad80a6b08e24dd3c66c0dc0ae92d21260b01, 0x594a2149aa302ab7553ac1018a380b83d05b128168002cb7be41b5208adbb0cb3f41341e6a01553d300f1a7f4aa73cf9ab1182190d4ab224a5ccc517e6ef0a6128a1142000605079a8a7865b5238878d6c2db5cf5d576841, 0x39c284002860560ac0015302e05c0016503a04ef7cbe483346822bd08b20e603436dd4f30cb3f21a9586f09d4ae285442e94460b45d03d0b0000aa117548b29442935460556eaa758348a918cd0b00f40000d2a845d3b2a4, 0x1b83bd6a0d93fc001b88db7207d40016502aaf6f7cbe9073019a03639e3b4f9ab133c81d729a9564ae4cfc4a16c5998d9cc02ecf164b72578d6963c451e0cf8159ce31e2859343223b680dcc406e24f5d18ed0006ba614c1, 0x4001153701d0272f920d0453caf641cc006ea58601b03702ba4b484982c05a90cb4b07128751b3eb4f4ff5630ccc982fb9119c29c488833c87b9fa1c6894fb903b8004e17c000263c87900001014e29c0002619c33800165, 0x20e0d01a0002a8a188391754805544293546b296eaa757eb041432f54ab7c7ab0b2b0cb9a12b54faa74b42431852102b12f734ddc538740e800039872a4029c0019b122244001540222440019b05020c005ef66803c01088, 0xb03b40a84503b2f920d0453caf641cc00bea20e0aa322eba44192c05ad9492ab933e09d978f568424573a07616cf164038894561b3b576b471972af05de63d65874864c3e839b92ef0c41a3582c2e71c28ff13d07453800, 0x272f920d0453d34641cc01806c0dc0ae90930529b5219748ce21f5a7a8155ca172915f10a8002ca32c0acbe9809e9c02ed0835d56d94823b5f13db652604f877bca1b88140016552c0dc103344dc04c59a0001f7bc01088, 0x1da29e6ea155107048bae91064b016b6557267c13b2f1ead08928915ce81d85b3c5900e2251672b0d9dabb5a38cb95782ef31eb2c3a43261f352839b958c94cbbc316802b8b61502c47b0c0d0f8467e42c00002b7bc2281d, 0x13205444192154b60e5a4362cc170d0966dc925364869249502c0006689b80e81301ec4e81a41a0b856f780258aad8f489958426400165040cd13701d0277bc0780206ea5a6048397c1155ea41a093454f0b302a80044058, 0x3a04e5f241a08a7a68c8354242892d7c90947c549509a894e6e90014ed0ebbd3d9287ddaa8b020ac99d8066166000aa91758a13d2b8de14e0002122c132000103344dc07409def01e0082c61561ac4e82d0349c9064ac82, 0xaa091525544a8a93d170006a432cfa89d4ac9605722c00007409def97c90668d0408b20e6036ea788266a1f72d868d29c949ba8880036ec32cfd82b43bde95d32c86aa0c8125544a8a93cfb80059eb60aa9174eeb16f7845, 0x1802cd61222200cfe424c1c32d4865b206767d45749649f516cf1c3aa088800222bde1140e81397c906822c52aa45c602cf5b09dd4f4d190730054b059a941d1651f2a0d1529cdd2008b936071a7aa7ebb33c2f049880000, 0xa0ecfd2b36860a8ba8f8b216a8ed442e905ad945d0d4318dd11e00047613c77b65476000790c0198385f084f5d649ad2a3b0001601033401e9b80e813bdf2f920cd14b826422d0453caf641cc0004b153b9553987848bc5b, 0x982d4865a2c3887d69053d40aae50b94824a26c4d800bde1140e81397c906820c002aa7a68c839802a582a2e9a941cf1a6ca3f4f45ad774f685db292668a3bed28e14840000adef08aa7a5f483980d0db71f74138646f16c, 0x1a5514310722ea900aa88526a8d652dd54eafd6082865ea956f8f561656197276684bb08a6325e065039bdd6ee5342b51f0ac0013c2084100010421085e8200027842081400015bde1140e81397c9068229e90630121484, 0x9a2a784ca5c444055000884783b44da8838245d748832580b5b2ab933e09d978f568449448ae740e81585b3c5900e2254692b0d9dabb5a38cb95782ef31eb2c3a208864c3e6a5073720d0b112d2eee702b0ff13d0741a000, 0x3ce1600033401f85589d059a49b80e813a06905274950ad7be4130d004ae9611f162cc1521896c34925b74864d8950d18560017be69d1f486540cb8560005942c0206689b80e813bde03c0103752d30241cbe08aaf520d04, 0x99332d2d8340005548bac54bd5f2910340000819a5ef01e9b80101303a0d30ab0d62741681cd249c9064ac820ac2202c24362cc170d0966dc925364863469501000003b7bd8f85832e2ba488734da160000097bc1cc00009, 0x70652ca6ab855489e169621d853e018ec000a30b0162000098bc94d000040212251da0013c2fa13c0003a5564ba9ca638910009412f2739921d0004b497cb3c1c00649f2d6ab5542b6940f5ae4432a848503463522539a47, 0x28a2bc581037661f00015309c1380009e1da99da318459e0e0aa96a1d81c21b14b36e1f221979364178dcb7c272178000f2013034dc80050c1782f00004c040871b2000551e3179000098d914b0003b567838ad8a25bb8e7, 0xcc184f0ed2aa5a956267214a85a318459eb608ba7758ad492e92f4ad55aaa0de9c82752f309b1a80929d0f4e01780c84e89c08c3e14c67848c8c8d31c6415573fd6a67b0118002ca42950acf5b05553d27741cd0855906, 0x155aaba5f0bc001282739e73253925baa8138000200698619fcb41232a13382303a86411800686b3c1c02000c08d832e4046000104b497d301a1ca860c99c09d3c48291e7e4cb49408e9150d4bd55aaba7404600010001, 0xc30cfc11b1a09c1f10c81d3fe7d170d564e53c2639f84d417a7e4cb4947868b0404c8b58118000201091487c000c6a5a4be98148644a470f899c275560bc9ca6384e0009cc274ab3161380001d48332c275560bc9ca8687c, 0x48c90290d3f9969701180096b55aaa5414e67ad251dca854f50f84e000cae5a4c006986048b3f686c0d328de5fc9581a0006572d1678382aa45d6280600293e5ad56a8256d2f59cb3c502910340000825a4be9809dc00834, 0x4e69c69d005b18dc55090a3384f49c8005535592ea72a1a48c004b497d2a13381303b4f10ca419de3b12eb02a1b55d3a10300155aaa25e4e143c760000412d25f4c0046cac1a31a09c93ed927267f31d81a6c9e69425b85e, 0x2734892f4b7aad55dc011d2b6391393194a365a9c5083f0b907689e542428a23766c411d93351538199a99056784589813e57841857baa66cbc47d0e789b074b1847000a18238470012a254a722b6000aa91758a976ab554, 0x4ca3e8000230412d25f10308e3e90c9f464b35e63a5c4e55502380024699c9cd2298e979395561f40001182096930023a1903b42133a4396a56c238002ca080119039692fa602cf070b60aaa7a22f5b144a7758a01891a67, 0xcac100089692fa60006002d0c7d139a441f0b197937279e841499de9c53553f3e200021278020c00f38004f0bf4dc80002607523a41a7f32d2e1790009e17f9630009792bd4396e37923264a984e40025d4ad2d46f303, 0x9c939d3a444001a31849692fa600010f858d0c81d3e8d3e84267650970f0d548a056cfea43692b853221000008c104b497d30023b2b3e21392ea7298f1f981a434d9430a825e2732deabad648c62e9fd4c4b470e67047, 0x4e2e008ed3ab18dc49eb5c6eaf28f9362094a989410c25a3f0744537991b48b15d83e884672b21dc5b90884a0009e110a21000a30ae95d00111e0c95d2ba000131282500000a1f23e40002123d47a00139a224e499e9ea42, 0x4b6338004cc6352d25f2cf07001a90c899b217923a415c83b44f27399690aaa04a4b73f287a6b4cf4e8250002ca004aa96a55842950cb40bc9cd3bcbe398af5a3184980b3d6c117ad8a2562cb5aa890d1ea024b743e40267, 0x39891d20ae41da27a914cb542429560ce1c89c98ca422891fa86cb7aae99dc011db2d4e1bb26c3f0d89933516a6414efb3c1f26cc8b0407d64188c96959a2bd139fe1ac8122ebff1d131d2184a0011ce701e61d0002ab554, 0x6353025f04a09c9c80402359e0e1628060021f0b19793720e4f3b4fa105259425ca7e9a923cf01ac90c6b00004cccc6b0002ca08c23ccc6340825a4be980b3c1c2d82aa9e88b96a4eeb1403001308d1908521913364252bd, 0x59eb60aa9174eeb154f9051ded4daa8d31c67b1fe8470000825a4be98008c23b1a998128272721ad48644cd91d091d20c7ea7f32c4ba5aa8408c004b46349ca5f4c0a432252fa47a855304b9c36022b9320e80000825a047, 0x4e0c824005c000024748970009782e34315cb583a2739c72012998b0b80013ba024bcb3d6c2561bc996a82459973eec6a509929c26ea5308ecf0bc10628a4dc583260d8129d905c0000242504a00041d4305c0b74d425000, 0x12d25f4c09a1466911504bd2deab5571ac3a13947e3864368dad648262e71a531ac0030db4321acfc3761a4e8946788e80014892f55649f6c848b3f6864346b0009692fa6025d96b55aaa3054bc7ac2e5234b931665897, 0x9de5f1cc57a42a6004088e7da4a2076a74316020e22c0025a4be980b3d6c15522eb152f25796e378c638023a349e68fc00093ed909199acfda1a4a60b54132afe1bc3b8004b5aad55182a5e3d697262ccb4e091a400e8, 0x9fa914b700040c9b0dcd3d2ba002604b41dcc656295522e390008d62c61f25f2cf070b613b8066872a0111403cea84851b928804e9e2bd398906778fc22d305c011d316dd8f0aa688e458004be9809dc8b1e1316c4240116, 0x58b5dd3da0e578419a9c603ec7c80026f4e29a69f1e600008c104b497d301678382aa45d3bac500c0042e0d60f858c740e46323b88b27298f1f921b05a103b44f1403cea84851445e8576a816e48ac928ac4b3c2458004fb, 0x9a09068bcb5aa8c1471cd619d43d38cdd4a62b8b62651c60013b820aa88082f273398b3d6c15522eb15284c99c233932cc599662c5727148a79931258a7b4fa721f22f0a7c828ef6aa384719fc7fc38c002cf5b05548ba77, 0x100a38820a321cf60820002aa45d62aa12155dd2200022cc68118209692fa605219133428b85e57a905398e34e47ca6b210422996a8b054c8c047180015d38d29a11000378b625842000127a509e67c80031a0414842f273, 0xaad551829ff4e69411e9eb404970a01e799338662ccb54242938897b2a98a9ed3e57a731ac24427b3908245e21c76cecb5421c0013bcbe398af4854c008111cfb2076a6b010710e00002413104208000aa277b12a90b55b9, 0x238cb187c22cc6811cb497d3013b80621c9c927db267ec14eccb748c7ca8a5503c292a7e4ff0a4c904f44b21c0016295d40c79c111f20009c9399f23b2000100011c658c3e11663408e5a4be980b3c1c1552d49dc034b5, 0x9684393924f98e438004b497cb3c1c0060032d6ab5543fe9cd281eb99233a62cd74e34f6b42442804380011663408c104b497d300030011c61f0b190e998982aa2723e5546a9305386c04572641c6000f5a5c9ac98000020, 0xbd67ad3f000aa954d2e91600004c0e8611c60016282000c006604be96808c8b31a1c643a661c34e531e3f206486c14114d82ba3b44f1f20f858e36023000c166648948335908b294ca378f9000aa87ad304d6a44338e1800, 0xaaaa140047cbf6a0c0027112e0743089700002540a8100177a51ce547ca04002804bb25aa02561bc996a759e4d737d40000aad5043a496a8095acf26b9bea000027e1d32b00ea711d2000048e91d20025f4ac0c23a474800, 0xaa74febe9d09589a8770229861855000000ccb4e85eb3a0002bc5f6bf17e80332daad550748970e8a0eaad8d51c002bc5f6bf17e80332d22c3a5402814ac3792b8975a4a0d2e285a4725d2d25360926140000a4548d2ea5f, 0x15e2fb5f8bf55504ba834b833a912ae000b14aa917500a39502a812293d50000af17dafc5fa00ccb64b555aa75013f097506972c6a5aa4550d2b8de5fc99128d19a9933843aa8000a396295522ea0071d78bec019968e9, 0x588000718060020d70460b0cb5e2fb5f8bf54fd43a614d533941a5358600139222afd4eaa1d4b4d8b0000023040a8140ac52aa45d400e3af17d80332d0023a69fd7d3a06e65626a04418661ab50f858cf3822000b7886ab5, 0x415e2fb15522eb1403001500a81572a80449c9604c78fc6e55a87c2c6accf3a43a10088002ae550a06bc5f6bf17ea913022a155d28d080c330d5aac312eb4941a5a99cb1130d4c56a00004ac458800291d214a96be9aa66, 0x72ace27aa12147e0a24ad608378c63681a4df95980050c41ea9d540d61ac0027e4b921d6000091336430aa00015e2fb00665b55aaa5414fd21d2e0ceb1b2251f5550c29426e23e00161e664d94912faef23e47c000118e3, 0x5ac510c63681a4df83580002010961ac300147a90a295860002f25f3b35555980004008c1123e63438c0300106b82305865af17d996a77502a816006baa75f5439d04e521d599e13a00016295522e390b187c59e0e13b9b9, 0x4e531c1100047c01996d219121866d24faab54d3f25a90ea0000020046b14aa9175008f98d0060020d70460b0cb5e2fb32d59e0e159d2158658d6006baa74febea871c89c9279d99bf50d310c4a9a9b29e9b90724a55090a, 0x1f65890c3778da39ce938385a5351680004c041169d20009d47d8fb000040212783a07400028c3a4740000100849e03586b000a303586b0000517b06b0000413c0428e008c0002000c08d968226348f8e806b500b02a9a4f, 0x6a435d1390c6ee39dc194d571072169d73c858a2b46f42435c000264248480028c424848000263ae75c000cb5cc3b5a901545aae1c18e76ee3ec940648c4d94b58ff3dc3bd43bf37a435c6b800336d6d4380013c3b4e81e7, 0x39e7cd5899e352ac95c99f24a2d8b31702f66299e42526eaf1154168ea858358002ca3b44f2e60460546ba88382ba4965991743346eb65684f299e13f1ae000b2a9e02a3006baed5ce9e96c2172915f06b800196b984f0ed, 0x42cce6cab059f6995168004f0108082cc42c0012e9161d89c4a680064b421218d70005952f4be980054ffa500e83b44f2e699333da1ca80461adc3270a4604e9e0de13b37662abd4ca98982253673541253499f835c1b27f, 0x6d47400e8910012d143a4f122d0e600ee97c01a914da672cac9cac000001800cb5aac978ffd221da2797302350e000104b497d300110060024592e9eb96b5592f06b1ae3b44f2e604748ca6a109df314272a94228b435800, 0xd6244819c80f858ce801d69f421b5149950ca12e5542b69c921cc70d6000100220d62465a4c000d4886b25eaac40d3912398f1f921d08672858041030000801106b12240cf89030012d00300150e93c48ca85807203e163, 0x51e81d10c6b330000b10e75710accc00004c650ca000518834ca0005cc278768153a079c7d9d74311b4e94651fe7b8430cd1deb7070ae57f0660ca1032060007940b2060000aab942e522bb8910000825a4be98008803001, 0x18e000b29d21814f46dcc94f4bb55c1647e913451a182c43d22720d3f831dfb8c700066df320d000040130a31460007f9eeaed1387396485859000278020109a61f10000800099447aaf4110068c43fcf75768c674a37998, 0x5cc278768018ac75cf8c142bc39e0e1d7000098af15e000a30af15e000034540a80000351d198000040889110008490c46f2c8000f21ee8ca40c00022a7a244600dba7c080032e613c3b559d544200048199433075cf88c7, 0xa2e84182a6515c9627224398a9c69f53d996916ca81511aa20e0ae9b322e8668dd6caf289e88d0005969e82000c0899cae613c3b6648011b62453d2ed18e89c861032c913888998151690668a23ae23477b5e11c23400006, 0xd6c68104b497d30011015a432242f2b357a94139cb5aa9324f58ce98a62d38d3da7c2353fab133cac95c8b63145cd9e2f95790a8468000401ad8d5215672d6604beaa87ae5a05e4a09ce648ce91262e4f80609c088ffb39, 0x97d300035219133642f2104829ce6b2114ca2a11127242d4f46380000d2d4273056722a00006b6340825a4c00440180088d3901f0b19d003ada80408e49e9c8514ff230818468003f6611a34501440025ad563fe23800165]
private def c_0_6 : List Nat := [0xd484471c39b29ca3f50d3e48599c80811c0004724f4e531c47000a4401a5ad5409c238671eb673316ae271a1a2380006b6340825a4be9800880300111b330639c80f858d301d0aa80753936a40c0205108d0013318d4b4, 0x51c97481800af17d80332d92d556a9d404fc25e3e58d4b550e90a654ac378748006343a48b08d000088100060033025f4b40d6c684688e3901f0b19d003ada8041f414565665a5caa89ca63a0649f330358006352d25f4c0, 0x55131e6d46642c23400578bed7e2fd00665a23474a5622c9746f497aac95c88a739929344680023748d38a1f5a4a0d8225393044400578bec38c0310355ca015424f98f36a332162060000332d11a3a481a3ea42acc81800, 0x4ac95c6f103000024748e900142272cd94a2cef0d0e9001502a1a4911a00035d8d49d3150fa704df4f83580001288035800040018008220d75e1968e3bec235b557d4fc25d2e47c044002bc5f61c601881a81540235572b5, 0x9e23e9980014de9c37162b856c60b89bd4892b8de6d0349c596400008989820aab54c35cb70bc46e9091b00008011313aa75543588d61b5587485e00ca14a8103222ce567aba070b908d80062746c18a4849354488800, 0x44c4e6cccc43585403554a8293835cd696c96d08d0f4ca9c582db14cf4e0e180023608989e150400188b25d29b5598486b4212d86ba4e9df37662923422c10e1a1645b29ca68001dab14aaacf57445c1c1643726eccc1c3, 0x4ae378e18004e337662a5a99d32162274a334e13394d0000898982000c46ca6b1aa433642f2733868893953d3e846c001f442c7d0001b91dab3c1c1d7376660fa0002aa45d62aa1214ef0eb8002365358d020a4217939a10, 0xa1d4652d2489973150c1e629a000212780200267f552aa333281cfb4968957d2e60031c28e5af4c299a71d354ae860002cf07046e91150044c4d86820aab54c35d561d32dc46e1500d4355b2745c94f28cd5c490c7c18a66, 0x9f60ecff3241f31349d905660dd5a9b551f06187c000a4497aabd5624743678a743860001131361a082aad530d755874a4e29b4866b25a29a00010553044c4d86d550d755874a4e96e2348d806c378692894da1a70d3a339, 0x4f80558a9481355a93db7527c618000f3661134798000405348dd224bd55aab806044c4d868e9c37869289c33e96580409e1db2dca83154ee555679023ae45d6c0385c946524316aa12a9332741bd4e12ba713f09a1a1cb3, 0x202000aa117548b29442935460556eaa757ea95608285bed0976276022b21101012020029bd3927688000315c2a9f0ff15c30cb616dae7aeabb4209860005970aa7c02ac54c31cf3e6ac4d4ab223c2d9bab3c27861800615, 0x490c5aa84aa4cc9d06f5384ae9c5a18f330ca20e09175d288c4192c202bd5b29445a8cbc7a86f616e75ce158374b947c0002a80348baa4594a2149aa302ab7553abf54ab04142df684bb13b00c04e8809e901a708e10ec4d, 0x44c4c10006237488a68f863486a6cd192029ca869f4010ce5679d7070b907c000044c4c1055419c93a6b101000594a691ba4408989b1561a0800361b2a097b0d4b7aad55d28b191d23b44f1c33e8022cb0f802ab999cd19, 0xaaf54528a6a9f84040036a59e75c1c039374001390061da2788d94d96e9b11153d3e8618000100849e0a694d000a30a694d001546a723943d1b4a68000201093c5ab2360007c0226260800325c4c135a3e3f94e207480800, 0xf808989e1500c1ae5b5551ae9787689e49d31538a70a7d202d191b30c35c000100849e0c3186000a30c3186001536a823943d1b4c30000400047c1630f808989b1a43533080cb3aa954d3918603b420f79baa7488a9c26c, 0x2c61f30a806aad55035a5c96d55521a5ea103b44f24e98a9c53853e90168c8d98622c0007c0226260808b0d796f55aab85e4ba234e1d0864a9446b8004b808b0a82049c86665cc53cc9bd82c7f3860007c02022c97000963, 0x390740f780059e75c1c1403de0008b02261ac4c808d7c37868100011f058c3e006aab54c35a514b92de8408d1da2792721923731665d504e29bcf30cf43154567a66070274a03603860001130d6264046be1bc34080008f8, 0x11ab493149912e002bf5848cd53aaad40b2c9d136539202000100d7af17dafc5fa044c1d89e15aad552a086b12f5096924a4c32607c000044c4d86e15040018008f820235f0de1a22c70cf7d084869465b0d700058c3e1ef, 0xa8a9968e0885856707c000110b0829853000041188d700004087897000cd12902200008000806044c35898d7af038efb3071f04044b9f422c6e8100009b23a58155722c000100d7af17dafc5fa044c1d89d55aa61ac4bd43, 0x23aa99c435ca780f8f801f8ce07c0028603e07c0028607c0f8001659a88419a09702a43c12a5539e88cf9ab114834cd4ab22be2d89bb3c386000080a41480026a3343c6a2151d9919b6a48780092d2fa6010342121990544, 0x6220f8004be4960893701303e0ce4181f00092e4b33b4132fa6003752c0800983357a9059a0029a9412688971af8659f85360a435a92562068407c09d90d43d32d5049470d62a772aab3cb520239845dc02d8149128659b0, 0x9500fa5f4c0676c1b0ca4467e220ee32b392c0cf1a6548c860ee0000132990c0000126c0f1800a9d5326824797d2fe4708762698aa6d089b33969ab1d48695a669b000054c2103f07e0002111522a0002101046a3e000009, 0x3a0fa6cd089500908ab064874e260ade92ec812b48da442212bac55424295a19a03e000b2c9697c0800f81d07c3e08a83f9500929c1dc91291e4688858a9115090a5696317093627ada06937d03e0001001d1f04569c024, 0x4f6a85b492e2f0f3c930b30003c9a09f7000cd00784558a9b80ecbe0269068215522e3001016a148b3d6c277398a7a68c836768266a00212f30081a101968b2431f77004756135c1662cc0016592d2fa6002003e1152580f, 0x52d3025f49603e9659a48301e9b99d84500404c0ea41a093470ca5c67e2cd00088478c15171c203e0019a00f4dc0765f013483346824836768266a50708a0804bac52aab3cb51175b0290600b3a3e5412bb451bc348af9f7, 0x154119ed9cb16eb606200049cc4f0aa4360ac5823545a3346d3121008c0000484608c0000eb1349740d27013483256828acc2aad8f4ac263ef6ea20c443031000009aa554530d34b5f2468e0b14d09669c3de4dc86000037, 0x807c115a7129e9bb134962b282d0349c8fd0c2141102c5edd441620030aa1d94ea5458a684d354255a49162002cacc295491858a1d0000808a8f8584ac1edd444300000fb13026075258aca0b40d2724192a3100a888, 0x486c158b61a12d515b72494d898a4901f00007d898c4999365258b115941681cd202693819c95430220233db1880030aab63d2b0a2221800007d89e150403107c11594e2c41f34fa10c18122d148622261307b0091aa70c4, 0x23ae004335ca404b80f33c6a64140f0002aa45d6281d97c04d258339802cda18ae37121260b521968b1901f5a3631062000a1a2752ea66a8a3100001fc2ac35898c44b2cd02b00f4dc2b282d039a404c0e88849c9064a858, 0x58a0765f0134820ce68cc0370d0e9e05721b37465a104ac40cec1ea10d219aab5425ae00fa8f90ae000aa9174eeb140989d39844cfd3eb3ea00167ad82aa45e5f0134ee7316281d4820ce68cc0152826424c16dc32eb1a2c, 0x65e5618783a6800a9933425d84e02e8d46f03100001d4968542fcdd0be0000ea4b97c04d20d0406600829a9e0400884babd06eb153b9552d47308b8a4180410622028bc07a6a05767f2130ca2c6dc078002cf5b05548ba77, 0x4132124bb3b15c9629005f04a954e7a233e6290661a910c4bc2f80003a92d04b6e02b4114f05f5107046136524a3102f80020e55143117548055442934eca8d652dd54e0456402904e9f55faa55820a16f8f561659d77844, 0xa080ce688020a60782f90f90870c4481e0006e1a1889a1b570878002ca2b9a1cd402aa784b90f4b00952a9cf4467cc4e8a41126a5b8b7924a2240010d3866e00016503e0780a81d4972f809a41a080cc010530400884b8a9, 0x7e01523d3891a22162a445424295a58c9b4b849ea5815c4d9b40d26fa0780024b06607c0016597c0800f0f822a0fe54022a700f8ee0245ac91e4688858a9115090a5696326d13d338078004be98007c1001303a90525822, 0x24b2128fb7915219a6a32668a2c1e790625acf02f8002cb2fa6002003c1152580f03a0fa6cb4fa112a01211560c90e9c4c15bd25d9025691b4884425758aa84852b43340780016597c0800f31a9074864481f03a0f87c115, 0xa08a780102012f20e602c54ee554b50b33c27308b8a46862b86005f58422454b0545c40283da80e2fae0885f00121260c976415153359eaa02240004558a04e5f01d483410aa917180b3d6c27753d34641a4454242a9ed7c, 0xa088f038cd402b34422cc060a8b8e126c15d4f69f2536e34a92c51f16426d442e905a2e86eb7505a00009cbe03a906824c048682660c97676c80575454cd542a926c4d74f43880003c9659a00f4dc04e5f01d4833452e045, 0x95491936d4e0be000100f822b4e253d3703cc4c1f21d4974168184b49cc7e555454da0b40003752c0825f01e4b2cd24180f4dc25c0101303a906824d14b817d000884781c66a02d90925d2b25815c078004830272f80ea41, 0x204ad8f4a1822eb61614c263e3145526da7833e553711b69984bb751bd5a8bc29f2683bcaf8d10e20000f0201f04569bd3805a0142fa1405a000100f822b4e29b88860f6002fd4ea9a925364ab0be0013726a94e91d22cc4, 0x3a11925a5915941681cd20ac9392088892a16121b1660b8684b5456dc9b1311a303c0000f313026075258aca0b40d2724192a1c40a88808c2aa221cb16eb602300003ac4d25d0349c04d20c95a0a2b18ae15040b14aaacf, 0x6d03489b37d05a000ce257a441180015401aa9162d8c14a0b4004be9800781b8200260755ea4b04407d2084500425e41d049a293c29c966768270ccd467e43d3b9552d42cce60a44044102bc5e03e0000f61561ac4c16813, 0x66920c07a6e08a0080981d48341268a4f4b925859b3b4002230ca3c67ec15171c20040025f4c003c0800f8f822a0fe54022a700f81227292c0b44432b393602a726c48d2ac0f8002cab155090a5684f4cd02d08d365222e1, 0x4aa73cf98a41986a44312f06e0012a47c62aa512a99e1980b41b8002a8e2816800c2a12e53c442fa0880001d004c4d25d0349c1c4560880269064a8aaa0a05586e156dd3af0d192486b60e581f0000781ba969812f80fa59, 0x51661cbf17f41a1186301f00066c04be808c00129c9549c9352d55a07e000b281f03a00989a4ba06938388ac11004d20c951554140ab1561b85410097324b60e5a4362cc16ae61a18ad494133b4d82ba9f50f3460dc5c025, 0x40781001f1f04569bd384e42c41f0240be8500f0002ca00989e1503c0800981d0e292c0a8aca0b40c4424e4832545501f4e4088c90375b086a90ccc3975468ca103849b1218aea7d4181fc7c5340953fab133c2915919f, 0x968b3c1c1174eeb1403556aa83b067309b1a80a77cdda448412984706832c7cae410cd943200f00000b0ab0d6260792cb340ac03d370aca0b40e6901303a2212724192b2082c24362cc170d0966dc9b1249a390c95001000, 0x4800006910044000010d60b807c0001303b2f92080296891e6580f2474840f272a1b4f44e85e70c03c0055619c9ce8781e00000a5a31aa7803d2eb02a1b55d3a00f000554b50209502904bb4363404c0ecbe48291e65802, 0x3f45e90b1a4ee04e5f1cc03a9055e80296930167ad82aab14104b5aad5500f3054e68f5014d698b32ce153e21c088121e646c0d1228ae2091781b9f620a7687cc1119afac298004eed56341fc06e000068a506800006a32, 0x59e0e00e8130040197230748f2cdfc81f0a615891a72a434369e89d0bce180f80062600aaa86b96e2342b00062755aa086b435554918530014f277a6f4d15080f8000052d00781f63548429a72a1b4f44e85e70c03c0000f, 0xbc40c8885f00054189b15c2adc46dcdea335712431f0629992b8de0be0000ed56aa81ad2755524607a6b05800007c07b13c2a0098d343a7814d4290321b4365b2740ae0018d01daad55035a4eaab3bc7605300003d5b313, 0x556b71f0b620ceb96be16b23469cdfbbe0ae001a1b1a9692fa6032b1f44e69101f00000807b1303e15c2c05f4354868bd51a329b12fd3daaa9c80780000403d898570b007c8115522eb140e92350b556a99500d72dc2fd0d, 0x6872a29e09703ece46b25d20695a5a853a474706f09d4cb541255720ae0952a9cf4467cd588a41a66a55915f16c4dd9e01f00015d442a3b32336d485700035c4b8cb18015c430fb21918df91ee0ae001a901514844d5b8ef, 0x6a01ca1981e0000404f85f00025c0e8065cc27876857510a8ecc8cdb5215c0016553cdc403001180246bb0db4f4bb473b852c460e0f1e43dd15d091942bd1b60e2270ae000b28029693000e80601eb980a8ed0260041031a, 0x594078150040180e89e1da04c008209812fa5a24103e48e9088e18e17959a731500782753da7c62e62ccbb4727d9cb71956092a80973842b92c4e453c15c12a7f39e7cd5899e1486a55919f24a61cbf31b6f28343805f, 0x4340098981f0b003c0e806aab54c2b25f673464078000040798981f0b18540781d00c48d42d55aa6158a806b6732dc2750dab94662231f0629992b8de062000a81034be44427000634d0e9e05350a40e86a74aaf5558101f, 0x96b55aaa4ed43ec2539cc59bb4ee558ce4a73245716c4a08b562a772aab3d01117700b60238db6785e07ca0e20c325a9b5439477cfd3eb03e00004d9103c0000101e62607c2c031a4203d3950da7a1793980f0000c69081e, 0x22b4e29b80200aac2680314e5556a986b4e893a5bcaa9f692582831000080079151f0016682b003ec4f0ad38a6e00aab5540d693a5b55598b3eeae305612845082650620001000f1f04569c4a7a6e008040069812d13901e, 0xc080078f822a0229bca7a7007d86b1303c9caaad531d29d0f5db195531425a5a9900200001f04003c7c115a714dc18a146278565380201001aab5540d67ae5b55598b3740f30942294d1696c03c0000fb13c2a080078f8, 0x4ee7300f24157b2d2602cf0705016c1550412d6aa0e860a8f52e202634980c5cc5996c424f834044914121e6a7b4f8825504888da2f1c29c80dc571ed20ad519e10603e0000e808004864bc81e00058c3e1c83a003c00002, 0x4ba3b98c81d0272f920abd00258c3e00658a9dcaaacf1c87301a2d80705015090a2883f0111e188ea98124c19008de2e3054d241a7d94c4caebcc615f062001c01526ec0900018b6212001100097c04c0100100c0200e80f, 0x1eb3c1c140214a856c15522e9dd628132c61f2604be968af5209cc03ec647214403c9ca9ea736212dcf082488ea980980003f2f80f01d026904014b49800040300801e5548b820634d0e5405c12e3b818cef03c0025a4c0, 0x49d3166581e96f55c8da6f3cc61a9e0cf29a8513309d0260000e8130040040300801e5548bac559e0e0a02a12142692725c6273595d4d798b8544f0ed2c61f035a7096d5569f2434bd68e7ec80236078000020020180401d, 0x848d00980000577af7835c1182c328201c645647610010000100020263e08ad37a70022aa5534e4008000200263e08aca70100092e1eb98a02000002002020b187c00c0747689e01eb14aaacf22e0e0a02a121404c4d25c, 0x1f04569bd380117da46813004002c2101a8204c0000800577af7835c1182c328201c63e08ad38a6e04d4b01e4b20f868005c2ac4d0a4d969f4210030636290e4593303e94f0947cc22020004c59ba94c0f8000136180f000, 0x10c4e77d035c81e583d4f4d20f80000862690e82ae40f20de6747c91c94c1b800c2ac1d34d4ea9e9281b800004022ac81e48e90665a5baf75141880001202c100000134b40f000004020040000132680400004000abc0e3, 0x3fa7553084e2182802997853e415a9b5539a789f604e000b3d6c15522e4093bac562ad0d8d56a532dcd3da9c20cc98580530013380ea77648148aa91758b18d5d9e03b03e5aab542262f8fd3f409c0000101eaf751423800, 0x86000130ea0b0000aa0570ae00078b4762816dba0570000203cb07a9e9a42b0000040741053c6860798d256a1b4892b9a3ab297818cbe56cb3c1c03e2a12fdb731361b8681bcc258a5548b8d25b04093ba5b92a94ccb847, 0x43615a4a8475c8611a31fd9d7138280532f0a7c9d9341de57c6d037000b15a195522e34967ad8ad8a248116aad4a642ba7b2501609e053086d42080530009e004843086000aa28c02b5b144aa42d420021b1e438580483e8, 0x6800a993051184d097624c4a3256969340ba351bc04e000c4e77d030acce41f000004021b734303cc692b522ab29780e8200632f989b0dc352fd2b9a3a1b4f0a82c54ee55567ab622eb601c0d206f3081f05264813a4147c, 0x4021278638178000d2170054a456a53215db29341f2170001654f414c000025e4140280000121382800020e55143117548055442934eca8d652dd54e0456402904e9f55faa55820a16f8f561659d7784465e5618783a, 0x25d6a4400002caac4388002ca7cc358000c81715c8640001580e85202ada08b8531a4bb42e2db2b55d4208f4648178178643ee1ac9fbe12be3bc898640005530ab1423c2e1ba06b000b60843655c63bd5588a1b419dca064, 0x2cac2c450002caa104480004c220440004ea3f4440000052fdb74be626c370d2439840741053c686c692b50da4495cd183e0a4054a80566733ac2827c0c80952a9cf0d61c4cf0cc352ac95c99f14c2d8ba9872fe28d9e42d, 0x5b6ae4ad2e7aeabb4208f4210c902f02f11a6a5f08841de5ac899f727e57c2e0005cebb5a18d24f80558ab1a4ad4892b9506d15a94c8576ca5acd9088250160778895a656442373838e044108a5caa70a516d78a6d846800, 0x97edba5f31361b869219979840741053ca1a95cd183e0a40559c8504f817012a7f4aa73c3587133c330d4ab257267c530b62ea5fcc50a36790b4975a90b80000101d0414f1a1b1a4ad436912573460f8290152a03482e2d8, 0x9849f0320364aa1c4cf048198ac8cf85e05a5d4c397f032a71dd3260ce0b40000206edb9a181e63495a915594bc0741003197cc4d86e1a97f560a825b92a11d29a6199c90c2e54fa9ac742e0000042029bb1a68695a91150, 0x2445856000d0e5f4a807c1400000848e99ea5d4c4c80f80000203d51aa426406e00001559634d0c0f256a4497aac2572a0da1b701d0414f2869a30632fa5fb0d62ac4f0d03702a0f82905c8f886c2b49567341428243, 0x6dc95a911504bc0b41b850c2ac3589e1a0b81929bc7c91c99d29b070ce986a74cea9a90d8e82d0009216254d0ce00001558ab29a9838474cea40320000100080f02d6875658d256a449781b8506260c52385608f32d2d85c, 0x100800e82dab207a5f24748332c2e30970caa44053da1f20c7689e91ace56295559e5a88bad8070ab06dae45424289e88625c4b59e08000009ab28800000200102048e07520ccbab00c423d234b417000002ab20798d343, 0x4ac86989ccc385539a318499f48d0850f6d007562a772aab3d5b1fd22eb601c0d25c9416818526491381788d6785e07c93717cde09208e000b3d6c15522e9dd62a9f20a3bda9b551b82fcf61f97e823400009a5622c00002, 0x128954e786b0e234c6e1a95644d85b15f6784f84a00003ac4d9cd030a4055b4090352f84a40ef13424d6c169128d10df1b4354058333c46480bc2f0940005956a09a00034b0aa994f6d949f1371de57c6e09000000810522, 0xa9cd18c24cfa4684287b680b8c570a81d92a11c470156727ee81852128a20e091713627d7488307ad949b19f04e2687ab2f174120454c289c600bb0b40de065c239b0ee0f40016510620c0016525827c0016544626c00015, 0x5b04093bb68ab0c54ff49410a199930b00c4418f538c298fd05e8770005548bac56e236c4286f00000aac08b100c4c16d5903d48a91a564b1330679c299e0f52d26f49b3141e8000040804008b03d4892b21a05ac4e661c2, 0x4007416d5958a9dcaaacf2d4ad88106f22eb601c50da7a3492b21aa433310825838433ea72e4a0b40e6924c6492552a47c3fc1dc42d060cc90d934c21601881d9067183e53d8c82624ec430620000096288b2aa45c692cf, 0x352ac95c99f0584d85b166636cf17cabc88a2b5788f05924259f07710a95a86b7127ae943b80062686a6654e3842140018468cce4fdd05a061482444e032758c8a8a86ce78a58770000081e81e116da02e558100c4d8ae15, 0x9f35805300048c91e61548a329152fd1b14a0000111757227ce0815510d944733c6ced5d7819f5ce0e01398468cce682d035e41482405e0326461b39e296250001656842380000202ada189b150400741b1cf0d61c4cf2e5, 0x54805565288526a8d6eaa75820a16faa5361238535814c553694535a6cc75360d4174d0cab8a6000a188380d2a8a32a71174eca9165288526a8c0aadd54eafd52ac1050b7da12ec2283d408ac8052bbc2236d0192fa53af7, 0xb20014310701a5514654ea9845d3b2a4594a2149aa302ab7553abf54ab04142df684bb08a0f5022b2014aef088db4060a597c2993480b4d5522cb1d49a0bdc058004d202e940594c5254058002a8a1883cbf97d53aa6117, 0x97c75189d4ea98166840a5b6720993a6a10f23a892624a74d85280094e9a535596a902940028620e034aa28c22e9d9522ca510a4d518155baa9d5faa55820a16fb425d84507a8115900a5778446da0317320b44abde2a334, 0x4ec478ce8a8000a188380d2a8a32a754c22e9d9522ca510a4d518155baa9d5faa55820a16fb425d84507a8115900a5778446da0325f1d414b3897320b44b152410a691d25534a6fa7c2940054ea9960531512a6c94c53000, 0x4eca8d652dd54e0456402904e9f55faa55820a16f8f561659d7784465e5618783a6800a9933425d9532a700b14a91923cc19855205404c174398369466ec02c0015422ea9165288526a8c0aadd54eafd52ac1050b7da12ec, 0xdb4b533534b5e95a9106a00041caa28622ea900aa885269d951aca5baa9c08ac805209d3eabf54ab04142df1eac2cb3aef088cbcac30f074d0015326684bb07306d28cdfc3680001202c0580020e5514311754805544293, 0x626a20e089f106d949b0f565e228ac2e512802c3500b0000243506a00041caa28622ea900aa885269d951aca5baa9c08ac805209d3eabf54ab04142df1eac2cb3aef088cbcac30f074d0015326684bb10d248a9a38835143, 0xb8da01e8620ee02c368b81a548435256a1a1880000202ada189b15c2a0800e8b81a41aa86d3d4ac8412c21a998240679c27c2522a70ef13424da23390cd41681b8b4987fa4ac7c4a81b4003711b6e2c350000100080ab68, 0x7e22a4000143202a8001547822a4000260ea2940000848e9068aa11128000049121200000102d6e22018a81e6d01bc0a8770daa20e0ae96ca4d89eba5106001b4315c2a2e06906a0da0000108062b8541001d05a07845d58, 0x2aa45c6dacf070b60b527799adc5a32e4381416692431521759300e6a215165b537104142f872155118070001e45585500050c1742e800010b3c1c2d82aa45cb527758a1a86a0a51de3e4688e520b23a4a8a96aa9bd008aa, 0x5e0000101d04020189d596120b554a1a03ce1a9e88315c2404a37134743e9f315c2ab14aaacf2d4ad88111707036c070aca223b44f1a80f61a82eb260a8e202fb500e50cc070001da544518a50f61ec002780f61ec002c5, 0x352f84420ef2d63506113827e49de905e0018545c3156d75a93db6528a3bdbb0e50bc0030a8b802a2b9b8b1362a1a86a0ef1f22256e3e16ae3dd72b6b0a63444527b2d738c7b07637e14979bbf648688d3bc463a0bea705e, 0x2a2b80e82f5107044fb651ba3509e88e2becf09c02f0000200a8ae6e2c4d8ae1517036c1785d64c1b02f505b62c1c3cd4e4c4c743005a0bedacbd1786ea4fc1780064c1b10bb651de3946fb990be0006de154873082f178, 0xc4c25c32a9a7b4f8d1a1a99820c5709099a2500701505e0d93fa5539e26c3587133c395729a9564ae4cf82c16c598c5182678be4a2abc15abc42d2c92123c19f02b3f47b59306c6ec9f2610a12e7080100002ca2542d000, 0x5b5640f4c097c91c1f047668a40e4d3800a0ac1785a9973742f05e0000265c85e00052526d0a0b4000040336720bc005386e2da162aa12140aec613627a349be82b0005955a02b0000080402dab20780e8201018558ab13, 0x100084581e9b295a91037ab291c2b04799696c350000c529d33a161581880000848e0f983b3405e18800008626b3c3d03800a6e47c03e4ce6ee3e48e15817cf1cd90ce95929d222a0180001981da17c0000800422c1bd58, 0x216783848e0f8e4d3a0e42545080058a5548b8d26d0a848557926c25400008066b903900000407aa45174c81a8002564bd488338000040200f08b06e179898640c018a6ca56a44540354a78f923933a533c619c2f000, 0x14acaece2fe14a0000410a542b3d6c15522f2f93b9cc2d4b16602675594ea558db27a475c035c14a0000115522eb165f4c0ab20782f38605ada0690679061a81f0a1a75365b88db14a2840015522eb1528509180a79ca0a5, 0x3c28457258a4497a41acf0712fa6038605a9041981f22a296a45174cc9ad7f552a751f8ae9f2b386ec2f8a50000080427715d2f92081f3f04541989e1da0792c2cf071302aca479968452dd4514a1c8e49b937617c52800, 0x906294054d941536923a50180a7a60c7e15262c8eb80af4dc6468db03e99c8a9f8a76c8456b947dc1740db266a80700e00050c06c0d8001a82b47cbca2762b4000261862b4000099d22a400009014028000080055642f309, 0x9074e819a161420000155903c19c3506a0000225f241980c2523ccb1428443a4830660bd0b1c9142000044be48f3003383e906724178a1000008044be9815640f05e70cc2416ac54ee5556796a39845d6c0a115c9629125e, 0x4029c33680ce0fa6cd3a4a0dc684a9e14a2b5441c16ca4d89293d75c2c40029e6e2da0690db180e505680053cdc5b41cf0d66a49b12527aeb8528000040200e4beab20782f3866120b450d480d42b92c266a455412f26b, 0x3e99c8ad3b0a89fc3899e56467cb818a3045ee1342544e0700029e02a151441c16ca3083e8c40a8001b8a9e12236c600760bac982a390192328778540003006db7153c055ca0d41deb71f0ae5aee5ac3b1bf358f103b000, 0xd418935307a8a99d9cd039dc934168000de1829d26a4cec1c3500000407aa406a4902baa82660a800001008ab20782f3866120b6604be57a0700a8a101491c588ae69e9603a1ff4a148a6d48367f3063f0a9a1462ebd48d, 0x2144f44312e25acf03e800a4548d2f8760000080f5590401780e61562615016a0a69e19c1000000407189d590bcc240f02d15c9629125e4342503526aa8b4552d82d0011f2472530d40000101c6275640f05e70c0b433a1a, 0xb2c428d9b2f59afacff28d8e4d209a872000d4daa9ec1220013b9e03bed544800091ac0e48086000008044be48f560458de03a27520a749974f067d0e91a242912579060cc178ed13cb14aaacf2d4ab08bad807036c392a1, 0x4af20d8d55857b30120ccb4a896a6ece4a8845528a6510c0bd62a772aab3c481cc3f0b6020227455174489051f21ca088860000213bacf5b0cf0830b064cb14550f90705548b9f83985a88a83313c3b523a4199699d56072, 0x6a62cc5a0c68bad38ed04016e000130423360407942e168000cd8091e4f4c59800010b3d6c2773985552bcd9a422419084044e2822eb381224159e17824c2c40053800a91050800980cad81a651280000100897c91c6f08b, 0x572d10de881094199729ab36af1033000010b143b2579b25548b8c04ee9459550a53c91e90a5f635658509153f02c665d15a282dd250e00d03bc7cb971a62c0469d3162000042cf5b09dce61552d4b154fb3c2f08389b8d5, 0x9b3484600811de3e444be11a6d5c650b7166ce0958810010ec9327b16e0012bcd91800554f31a57cd95978662904944094c67846469af86ae2cd590b71d6624bbbe4102000b2b0c16e0012bd2125c4dd9c0b318c204002d8, 0x54ab04142df1eac2cb3aef088cbcac30f074d00f61818342a0001072a8a188baa402aa2149a76546b296eaa7022b20148274faafd52ac1050b7c7ab0b2cebbc2232f2b0c3c1d340054c9a60cc21501305d2f50980000aa57, 0x57cd9597d610cc520330000040200ad58b2c9459550a1161d92bc8357b2fa600815107048b89f5d21305d36533e3d57a88a02e620be17184a2a1138170005514310722ea900aa885269d951aca5baa9c08ac805209d3eabf, 0x2e0000aabe65ed954f371aee6a4a41ab37c6d5a23c409419800002010056ac59611625128d0a0ec95e6ca9ea4297d8d4be9804540b98ba2b450260e00d0300330ef7c234c5b8b36f42040b80004c4c8408001803800aa9e, 0x906af65f4c048e1f4434d95c386528b3fa14251338b102a05d2a9cf1361ac388d31826a5590b716c2cd9e1370cc00001015ab165928b2aa1422c3b2579b34858d4be98005e9c01f480130600661def84698b7aee2cd3d937, 0x996730fc2d812010113a2a8ba244828f90e42e8540004ba95e9108600000a600de1175603b2576354852f86610d4643300001221843000a8c9ac3ec7e4cac1443000a574d53207d0000080408bc3c37aac0764af4852fe1d]
private def c_0_7 : List Nat := [0x9812f8330a86869ca6fa4f69e906718bd31727c330009c68452a52317a0000406657b2fa600de10cc6a41b014e42526fa4f4861166cccc4ca2a1828a80000080424110cc6a90b3d4e491d33a42a715688a876672b153bacf, 0x1175603b0e94aec690d52199897d328a8a335387689eb62ce44eac54ee5556796a20499c8bad8070cd29d5385c89a8fc2a1215454162794b4950482ac64d254581cc20cfaca62f816000186a1a61d33682a51150000040de, 0x9ac31d810c7000ceaa50c70000093931318a2b282a428a2318000c3a709a983b3959e75c1c2e418a0007c1f4186000010b06263784331a435366662724cb37ea8d4e48514682b3959e75c1c2e417c00001008626c55868de, 0x19a0000aa72a714e98cb15c2a2e0721fe2b832c29aed0835d56d9487795a93db7527832c0015471e32c0000258a5556796a3ae0ec8bad80701ec7c8e4268da464a7b28c0ec0019b1e4025ec8c90000200134f48338c5eccb, 0xab51458b5059843b44f0c3a754e2551154df2541d8155cc3cc65a5539e26c3587133c3705c9a9564ae4160b66eacf09e03b0000080aa72a70c5a5526f984922a80cb5107044f8e66ca38847144678334a18cb0003c8cdbda, 0x556045b1aa789593a50d1720000108ba33519320b000000aac08b4be95a9086600019b0ab131602f9a1b4f4e42766f8c607686a663667b630d21d05076000010de0ccc4c580be686d3d3909d9be318638ae62a97581519, 0xcc22e600cd0a00f99a0043920bd6295559e45c1c2e45424284a84f98e0bc000029960ec335581162e686a7419b43a7e25aaf63340000253cda1b8c8d1960559c8a515aa20e0af26ca4d89ebae19a0016295515a45c65800, 0x5b05a93ba271a03462e8af53e414a30ef6a6d548e0c93cb9504944e8e914ce88d3000b3d6c1550a6cf10708e6a62bcf68af000035158d1000041140d0000026978cf0000083308b1734344a8cd000008044be48e9040383b, 0x1ded4daa91c1927972a09289d14e3a1d105e000012cf5b09dd62d58116244828f90e42e8390000109b16295522e34967ad84ee730a80d3080780483556a9320829ed3fc3e5f70ba1a60000125719e5409b2c52aa45c692cf, 0x4820801d866ab01d845abd98091e6582f08b3ec7689e4c8bfaa6251308d199cac54ee5556796a39845d6c0381a4b915090a26c3342803e12acd2cb02b8fc9b08a9f81a74844804044e34068a2a8ba1c8b60cf15ea7c82946, 0x16022c1f4daab094684072a704563f4dba156599a2470ecb153b95559e2c4fc1175b033c60270af745448040140d385b97853e41477b536aabe1918a0000a79b4371196054528ad510705b293624a4f5d7072000020014be, 0xa711fa6db2aa156592387602e33d3857ba2a238690a52f06a5f08841de268b58e68227dc9014679a05c000c01a413c5ba176ca2cc778f92563299c0a5000a20e089f5d23986a365174238fbbcd678518470000040200e866, 0x7622eac0661600bc0ecda0a00f928d08a14ca83947ea704545001502e0941b25539e26c35a0726a304fb9a916e2105a46a02e000132783363ca010840000200103b9812f95e866160074280a002a22c1f4daab094684072, 0x26c510648a0000020014be48e9067e5044c8cad9cac52aab3c8b8381a4391722a12144d8a20c914000017d2110933132519aa28413288400000ad933f6529758d5213b28904200000419c430cf05e0000100857b2fa60020, 0x15a84467b0915a0000434f48291c5eccb15a0000127249e76663a5d449484528000052fa6003b05ec6a9088467a2801f4d944493d124da1400000400297c905238a049e1167da64a98ce56295559e45c1c0d21c8b915090a, 0x160000103b0cc2c189b0dab03a445b6e17386928d050c0188000600c4ce5353070c00016787a0c00e1352e460e180000080413025f017140d0c528ad69e9040b800004021a18a515a31c67b4b6128445680001000923ccb, 0x2e00124266aa01dc0000267a1b69086d000026d686d00000805b130760bd8d5219993659e860108f6c310004e4314630ac9d899c30000004c4d8683b117560330e916018805860a0a2a128b3bc3402c0050d0de1dc0586d, 0x98022eac03748e11c1003103a1682803e650cd1480992c74e002895390288188000040204583748e11eac0314820884ca5aa400ccb1aaa06200195d4c4c80800002007605d86b13016189a18ae69e1b430077a329752c521, 0x70701578950000200101eab20c42d4be9809041980f58a555679170705015090a1515213255048a92a7db3f09f860580000112f9238840402a00000848291e6589906658d5508400120d2b25ea3e168000020115640f4be, 0x9373dd22b209f53052180300000818d5903d3002d0b003a2c6a4264aa13f88c24a67f865b70b495298db50b000094039509168000010081600740f559062168b187c97c91c2803e0409ce9d0953902885880068c61167895, 0x109532c01b91f079c5c80001091d20ccba7a68e46a541094805b8000040225f24748332c4c831ab22c1a1a734a01d270cc990600d2a08401f37646a77a7a7848a9f80802c4005de5452fa60483525792f28037f8906f5d04, 0xe942664cc190662d2dd4516ecaec036a59f6701c039162000b187c4cf2a45b9c81442dc00346308b3d22038380abc5b8000040225f247063564583434e6906658b108b38d088b717320e9025e1620000424748332c4c963, 0xa7b4e87c4c0aa45765f2410061d12f0459c60887689e4a6266365202c600c00002063564583434e62c6a40ae03c99aa826ba7b4e87c4c0aa4576418030f858cf380300000804031ab22c1a1a7397d301238b103ad3d281ff, 0x14e2c4004be07c99c6f32b4ae996898b00000080455811600e5f0331502e44ed3c4e80c40000203d564188b06862b9398b1a9099aa85524d74ea9e80369ea4531b6a00600001008063564583434e62c6a40ae03c99aa826b, 0x4fe9544d87133c3055919f17a5c0c718214709c630002a8e545e8000208cc5d00001095a8f95097c91c10241996266602c54ee555679cc3c245c1c0d2162b926a01f68b2502009706857df59f78229ec7cb6916e0015090a, 0x79e3683700004a9fd2a89b0e267860ab233e2f4b818230e28e130cb0000200131a2a094c0f81553c22db44a8ab005c01abd97d3004b8ba18c238638c02909ed0b93024cd141a3cf19400001015ab022c4704f29031c00025, 0x67341e6a06e5b0b6d5cae7aea45ccf3455da300209c40340c05106e0009e0a9830060000a981a034000040026345412981f02b5600b8034e822d2b4c753cda0372bd97d300650cb11c31c601484f685db293024c4f1a28ef, 0x133560458036352a0188b0a781b93a0459de2769e8204acce68fac54ee55567c942a07848b83808034972097068a84af9f70620000100802e0c65431a97c90523ccb13356045803a789d04ed3d04095a8fcc753c9445b815, 0x7de29c0000258a5548b8c04ae378692cf5b05a93ba9e6d0540fb8a76f05e09129f20a32477b536aa360fcb2314e0019cacf1620e1720b70014828fa5f150000044be48e0cc540841722764686e0000080401797c90523ccb, 0x1def3c6d0bd0000204cabd04a0d93fa551361c4cf0c640e81460ab233e2f45d4692e0608b08a384c2e80000201022d2b8de2a15600b80397d30162a772aab3c5889039845da2ad81a429d3db6920c3e5aab541cd044f6a04, 0x9092f923a571bc906658cf4b75eda4cfc040da19a0b03465404ccc053c2de83cd403e94c538151742385e8c05b0b6d5cae7aead1576841388068180a214e0000101511695c6f150ab0238638c02909ed0bb652604f893345, 0x336b546580050c134268002a612424800004de05d0e7192e103f0c118c328000f20130386300004c538608000040e0380bb87a324a59b716e2ea050bd0009d4908ba0009d49d0b7000020010171160c43748300756054103, 0x730123ccb1320c4373349062c0542572a040c6f0cf347211b40204b6612bdcfc69229e8289e554ce502ac54ee5556796a51e7848b8381a4b915090a3ee2f46504909a32cafbac12e1001880022e3606e0cb1df04465800, 0x2aab3cb52893c245c1c44b1a45000caa13ee328380bb866324370ba73c0640002635a1b80000201151aac08b0072fa600de4cb54582d52983240c5d984d6b644cb1a3723e12b8a806658cf384d000008044be48356045817, 0x14e0000129e116da2ac56c58a5556796a162a248b8380f6300371f70b09edc23692e83e43f0e6124000b287e0fc000cd8097d21f8000026f02e8738c97082483f15e183010370000100084cb6806658c078ed13d5b162a77, 0xaea1047a1083c2740180b14f6d95718ef5a6aad633e11c22081e142260fcdbe0bb042084001070420840028cce22ec0000211634aac1f709e519f08c91de3985880000422eac01511c31ca427b6ca3e4448ab1ee229798f6, 0x352ac95c99f3a04945b597678be55e5a55e21c0cac33042000b283c078000795b60780000108b4acbf93296c00730010ab942e31c1080001000845a565fc00e605584ca5b00a88e180b9a5f24169626429aed14eb616d95a, 0x59423046000020aaa773472502009706857c490000103e0fc04004a0000400213c3b418d4602e13445cbe4c95453296c483301a58199069597f484007560540991240541082506c9fd2a9cf1361ac3899e40a0f0708cc, 0x2be228411a537825c7f8a787d189799931040007967314e000778f91b44ecaf89b000008730d919257c5b892000020010992d956045d6c58a9dcaaa893c245c6902534624a4a1f70b01013daa1068da4230f930a3983f034, 0x5da6c8440810b0f84708da08d070951851cef403f0bc1620000108b1a40559a099ab07dc412b757209ca420514e3246c0e62be3e49d8a7000cd05d14616ecf0afb726b104c5380002a14c490ef1f22244dadc1b43dd6c2e5, 0x16c5c0b318e3c2cf164af9578d6978c4532a77478208845164c782100002001031a8c22c0b84d4c954532cbe2d89066034b032cd00183442c68d7301513c3b641a56a22bfa425581502655e88e1a429d0bb650a620877ad3, 0x2a2c8470b5476084000994ee0d04853c04a0f0000020115600b8030635182688b97c992a8a652d89066034b03320d2b2fe4a22a19a09919eaf44f0219df3c41a0155cc2c41b27f39e1ac3899e40a0f1729a9564ae4cf9d0, 0x64c1fc3806936e2c41e0002a8f1c58800020d643f8000040e1bc0ba1ce325c20e61823bc632dc0fed201e00001000aac0170060c6a304d1172f9325514ca5b120cc069606641a565fc946420a866808422d079a8a780f83c, 0x97d30018d4611605c26a64aa299410a6c924c80b62416960659a1c21f06e641a56a232104c8030b2858f395559e815c02d80704741e1bb0be0f000002010b3c1c08b58a34ab62892aa5a93296c6d1561509f76e8125b103c, 0x4880840000803b2f931a474cecaea659c03e00001008ab022c0b80397d30120831a8c135325514ca5b1a5899032cd2418a84ad2117f251042709364e10781166a29e03e0940a8b211c2d51d8190009dc4802504a00001008, 0x5c2946855081bc0765f4c05424280fb349516583e1470623bc7c9e175e4159435511a74c0f800010454fc04006200001558006b8528d081bc22c10825a70016a3265b315441080059e0e00ea6307320c5802500007e54538, 0x4b51932a06b315440f80001091c511c904a0000155811720c54257042000040021bc076ac08b97d3013bacf0700840f8256681f0b19af062784c5cc11280f2a33054ca07c0018468c7021c03c000b3d6c15522e9dd62803, 0x3fc114778f9092b705f905276b2c5986e6a6061beb0f09a0b87981800041c1702e0000408584d00041c0c0180005956804900055562a9f8222bdf70450000741f2630420000101d11600e5f4c01bc07c1087c2c6da8e44a8, 0xaa20600000201005e5f08b03207c10b342c61f001d58b2d2a1678384ee7300ecc048e0804ad38062785941490306bc1e018000caa8550803a9de9c1f822ab14aa9171a4b3c1c2d8ad8a24b5368542428fb84f9d931d2c4c8, 0x72fa6008bab00640e81f0300819a4a8b2c1f0b19c804b5193226caa20600000897c6e47c36aadf20d2b51d1320800b0403c208000008132af503a058d20800000202e0640fd5811600e5f4c00432a2cb018a8c81acc26c, 0x1f0264f08319ba9500fc83a3e9740c8000100ccb19e703e000044be482b140195522e391678385b09dce60de632af66009d4e4c6a9e25d4af47c110330f858ca01e154242a2394440ea98124c1332af08345c03200001017, 0x13278677831008000040020072fa600074820659a4a80089c91109d9bf1445ca4f2dc818020000112f9208de006065a1a7213b37cdc8f849f38c0fc834bb47e8ea540320003e01f03e000044be4829dc6f003980065941b9, 0x6d03918caa12145109b37e03200001cc00080640eae149f4212195b602da98d4844ba0100000800837801cbe48201e41a5da3f4752ba549c7391278190000201980f00e00001cbe9809dc0201d5c293e8434f29290d94301, 0x130195b034d81340000249f1466c040000020013434e633d882a1214511392c52aa45c7231998e93e28ce32dcbd12a26ca300cc0000259e0e00200397c064114830b497467d1f4ae0b8000080665001100058a5548b8d2, 0x3e0000182e6869ca5f024a7b4e8dc8f803e07c000080052f967838044a840190a28858c3e02e6869c8572c52aa45c722d84ee73120804632af66027362078623aa604930419a5d4b01027804d1095293626966f54125024, 0x980064109af95056d1127219f4e04a031078785035959fd4514ba4f98e0900000800400e5f24103e01e41a5da3f4752f0cf4a895e71b4349e9ca6381f000020014be48200c173434e407e41a5da3f47663a5e49e33e71a54, 0x1a828c778f90931756e2ad20ab2daab0f13076e3b840000008648452703e4200000100765f4c04c691d33ccba98525254ce0660000401d97d3029c4f04c652523a6799d5312502e000008b187c59e0e13b81f03a01001cbe, 0x10b3c1c15522f2f93b9cc03e0740200357b3003e163048d0c5734f4e493ed91d998ecfc67a5d4b00b8189153f078419d3a09ac40a4a3099091cc23463fd4513604035e0f01200058a5548b8e459eb60b5277542428a2040, 0x48eb918380400005c0181800807c0e82404ada810483686d3d2ea7249f31c0180004807c01cbe980cd25415b0f858ce427204a81aa84fe49493e7f82500007c0e8040072f81233490698c10a5d0a0d3d3924f98e09000002, 0x4ee378100a84aec690d51e9ad3312f89013295132d119bb546d883113a080000080043780231348340c4f0edab022d678380f858c110181735192426529a0800009d4e88529e0180000080431348340c45acf0700781b87a, 0x402045acf07000d8981748340c020200f40899a02e0626e47c1bb0be01000002a8c00c18a1306200001558150cd04580362605d8d53c9de9592bd1d0680c40000862690681a475c8c1c170000040200231348340eac08b, 0x9bf1890a0450780600001432c114000314ce2b020000626c35b761a4a341418833a6e0d0002aa4d4c1c198003723e0f3831000008b187c03d5616783813a0613a14035f4f05603ca8c84c0c00000422ea33db4cac1411000, 0xaac08b626c370a87c2c6500d78aca0a0f2a30377b608928ca1c34db819800005560458de03c062410a84ae9528f4954b406000002c2a3781101eab0b3c1c2776261f0b1818068102539153f00cc56505a0694429324, 0xab320845b1a6dc95b0d51f4b654023c954a6984cbcce486134001b91f06ec2f84900141681cd208095a6984500000820243080000048340800024d2410694d2975af4a347e96a560680024148532e0fe4acd54b496ead034, 0x8c118002c52aa45c692cf5b09de4a05f3ee3f89a27b2f03e5071061b2d4daa3ee39c17c002cf5b05556289213617c0000914c168000026698558988b08a1258683709ab90280590002152b51fa2254124266a9a14000002, 0x6dd4f12b950c3433cd1a514b7254cba5399c9282d2e460a17e77b2408625c6b8a42bf18cfb8fe2687c13dbee2f0838e3b5308600167838ad8a26311f08c6748230432bc3061a043000b3c1c56c512554b54358de53c3c15e, 0x2a8a6c230002a8a6021800004b3c1c0036278540b88b0080603d033668114248430a0b92a321300800001017006b3c1c08b0080603d033ab016454334c2ac4c2284935027876a779047844cac52aa45c692d82045a986b1a, 0x6267be828463753ad112728a337c2300000407967ad82aa45d3bac5626c370a89d4e4dba9e61a4e914521cc20864159e17828a47db20460005548bac51c875d67ad82049dda9b55086d69a8906406680e694c7e211821800, 0x35e2b28283c487522610772d817cbc29f20ad4daa86912217c004c27e07343480058a5548b8d2205856b52990ae9ec9b85f00000989e151bc078233340b29c84ecdf18741681cd20801180031a6869752bd1f0b20000101e, 0x1c87bcd78aca0a0f03834315c9c909877a7a25939c510d2001b40d27181c0000022c61f0232cf0715642fa73a7a1bd0a0ae2806bc5603ca901dc3480000458c3e2cf070b60aa9172049dd62b1361b855a1b6e0f434b0d140, 0x8a33b0188000041a4b187c08cb3c1c5590be9cc3c0ae0622b03fa67a74850d783c062000015480ee1fc001630f8b3c1c1400628529d031000b3c1c07a0de0e69d078000008b187c08cb3c1c15522e40962b1362a1a4ebb19, 0x705548b9024eeb1589b15c2b4f69f06f42836db88ae0fe0ba410993c21a682d039a41026f4d305c000042cf0709dd898ed5c8c1c3c9d53fb44a31a116481a40031a6869592f51f0be000013130d20c4f79baa0b3ad11272, 0x2d49dd8989e0f6e302eb266a2d4c82b3c2f02a8833bc5b4d51630320368122c3ef38c06c002860640c8000020100c59a046ab217d3982e0922b83fa6760e9a923c8e0d49868902e000cd1678386278543d045092124002cf, 0x3cb852881b0005548b803204b1589b15c2a05c02046062cd0173191c81c1a18ae4e406d39d3d18618282d039a41dc2025d99a010000026275680dd059a51452ecd30360000431558a408aa917632390380ae3aeb3c1c2d8, 0x59e0e186d580361e817251c34db99d86f43533263b274be0c9619630f06bd3603ca9c0b800002ab022d2b25fa3c0c800002626d3e845580361e80eacf0700dc320050420e533c8291c1690d2484ad5368fa662a00b800002, 0x8c0159a0214cf20983a6a91c1690d2564bd47c028000f858c1c9af00a0f0028000789a98383c00000a47d4808c00001313a10b3d6c15522e9dd62e1503cb840da438a3308219056785e0a291f6c810c00002626d3e8401d, 0x8ace50b3070a091c2684900000aac08b6278546f01e04408454257435332692656735381e0000f858c079c815828810800006c4d8a81758a55481117008d3c1704300ac64720700080000131369e0b82187a03ab3c1c559, 0x26084873c140c6000010cf4fe1c4cf2b233e2d8b818e30461d9e3b576cbe431bb70c0000215a60ba00288a480e753426800004126ac31361b85407821a0b518112517b786a50b6e0440000100807822d89b0dc2a0dc10b34, 0x2c2adc48415b75d42e80000402001b134833bc2ed5802e01024e151160f011045064cd10b31aa789d026b39a8c2a0a8077aa2924263db4ae68e8e8995cc278768151a429d3da176ca14c410ef5da6c8440810b0f84f8c1c, 0x290a653db651f22247b88a5e63d829800004022ac01700601024e1562622c1e02208a0c99a2166354f13a04d673518541500ef5452484c7b695cd1ae613c3b68eb6802ac542ea419de1805c0a70c69edb283040a3e569a8f, 0x2c14d3fa5539e1ac3899e592330d4ab257267dad0b62cc5ccc12ee6791b8093725f2182d3c281380480000d45e180000100240480000d0240480027502404800015c2a14d5ca17290a642980002b854298f45da106baadb, 0x1500558ab0d634dba9e2572a18693a0cf4a296c26b39a8c1ddedd514921302ec950240c10283651e0585c01a5b75d420b895a6231b2ae253204800015c2a5214ca7b6ca2ac7c81a00054129a5713227876815c2a740f081a, 0x4a34b49b05b4acde29108f0eb152009910600000101e4e42766f8168a2888110000840417e016000008020036278540b88b0780899a04542c04828339a8c84c0900000405c01804044cd30ab131160f022a160920ca8ed58, 0x5de1119795861e0e9a01ec3030841b00001a55083a8651845d52015510a4d3b2a3594b75538115900a413a7d57ea95608285be3d5859675de1119795861e0e9a002a64c144613425d8451b6b2ec64bc00629d2d14d2975af, 0x64c1446120c018899792a2524d09761146db2692083406013aad55840663462535a5a0d98134339083d14a224e69cad753d018000aa28620e45d52015510a4d3b2a3594b75538115900a413a7d57ea95608285be3d585967, 0x61adbb0d243984c6a8185202aa20e091713ed94138f50902281197238c030060000120300600001aa188395451845d52015510a4d3b2a3594b75538115900a413a7d57ea95608285be3d5859675de1119795861e0e9a002a, 0x98980fa0a0798c81562ac370ab6ec3514521cc20189f006a5539e1ac729a9058511bb00d0000080f3191bc0558a80d352f84a40ef13424da21c534c6d4253c001a0030abbcad49edb214501a00004002c2ac4c07d05, 0x64806811ad85b6ae42457551e104111a97c224db09b438a698363c0034000696154f8a66b527b0ae4dc110000134b808800004c4f0a8de03c0359a0594e42766fa16a0b40e6904001a0018987c2c603ce4505044d0c0680d, 0x20ea188baa402ab2944293546b7553ac1050b7d5285b26ce9806000004c4c07d03a0a0840380d02b566a407f4349218b0ae2d80452b257aa130a48b684989b64ad0c4e60300d1cf33cd74038006d0c4c07d030a40558a853, 0x80681562603c10d0500e031a18ae0ee089eda13096da8038000049c989ccc12c97628a5e4e743011000632c55b400c03473c359a90585109b3a60180018cb15c2a3905c0700340018ca88382ba40636528803000154, 0xa3c1550d25f4d9446a8b0804600001008668c4f0ad590be9cc108ae0fe0890b339a7b4f83cd12a9a9612451104200004505a07349208404bd20a8352007e08800002ab217d39b3462785422a160a14f59cbfaa90c7eb4821, 0xe084060ae047416690228a36b30d007000009a1a72668c4d868ed13cb9861d3d4e633ead0a80476b12ee1aa3a952718270460000443948209c000104f010811823000a30118230014f411c54a1b4852f823000c6af7c83, 0x58658ce400d1449a98381200000aac61506e19006b344ce0f983c8291c1690d248a9a928438120240000481202400241485a2696ad7c954c2048000080f858ce436a14529d83a4701a0000100402a00d89b0dc2a05c0900d, 0x1acd242a6760e9a92386a00600189cfe88808800002024c4da781d03d5642300d66899c1f3079049aa4705a4349592f51f0420003e1633900345126a60e03400002626d3e8401d61b5600d8124a38699da1a64f3352f832, 0x1ce5d19c07e19009c0016504e09c0019b012f9413800a4205c118000055625c4874b405c0000201156045d5903c0f923847b28a400380004d60c020000100080b803c2ac4c0201500e0768434f024084062e103690c08822, 0x22eb14018610ce349b42a04a009e848290000200155903c00c3080a0085548bac51c622eac0d26d001e5c02360c95813d22a1096d2647c9969a814000010009678382aa45eb62892d4b1401861bbd7bd4f0c00dc4a02c027, 0xa1009c000080055604586101577af7835c1182c328de03695d954db02e0a80b8000100080186101577af7835c1182c32d59050c2414b4315ca043a02a94121d2982800002123e10c2294f094cb054000040020515640f155, 0xe0c1354ac0560c80054ca969901800001038cdc8f82520b0000031c77bebf8390500000400200618414027052975814da8a293e84027000c69500a5052000040020505548bac500618445d580ec05c330d26d136813a51, 0x689a923cac1420d00054ca976701a00001000830d590640d1a1a814e69429d5094880c8000080040caac81e214a84aa91758a18415d484c93f92804fa120d00000201038c020304d491e5602b0560000101e1c622c1b804, 0x9fc996a88681c0505bf819000008aa91758a38c0226aa9952c340e0282dfc1a000010008852a12aa45d628611175601a02ba8c99193cffa1013c1580001000aac08b0c23797081ba100d2a359c4cb5441a00000402071804, 0x4e0000400259e0e0aa91758a00c30def04e1f0b182854242816032056c6472144032d0d40a7244493e9d538ab531c1a25d4bf52a7fc884d84600c800010008852a1288b14aa9171c8c64308191bcb8527d088a288a9b834, 0x280500028c028050000140360500022903606c001de41f11c0d8000100080186159e0e00cb13a10d3c138280f40780d9d7ab00640000201018589b4f59e0e0aa91758a684b78e3015364022d160e691351643766e47c431, 0x6186f78192de684d7014014010080e3ab001c3b017060199352479b52b29c2510e54200380001000801861bde064b79a135c050050041c607aac80706008e5c26a4ad1f29125b00e000130100849e0f40100001093c010, 0x15d259408a5ab2c25280740542a66e4a090e9500380001000ef78192de684d701400e06c1482305e01c000080c23797088649ea801180001000803803bde064b79a135c0503081003d56433b86634a829d0b403600001008, 0x35c05003b1369f364025224ac0785f00300000804019006684b786135c04071def0280280200760e9aa9ba4791cc4e6cb4f2a095d30d4da9e9253649200800004002006186f78192de684d70140157781ae08c1619403b43, 0x4a20426d810000026c50100000200180203d55aaa54106099135247a815363e3094cc9680880700000c040029812fa5a006140d0c568a54821580300010007003000006004008000060180200001000801def0c25bcd0819, 0x80080400606a1870400ac161940834315d259408a5aacc243a2500542a66e4a090e95003000006020010060c202abc5f61c601c080290460bc0800000400c040061c75e2fb06101401eaa87602e0c03326a48f36a4747c, 0xc58c3e0100595e2fb013b2952ebe8301bc07932c66a874e9380110000040100300c58c3e0100595e2fb013b2952ea657d11755404a904cb50c048000121f404800006004031630f92d00f82404a0740b1c802000001801, 0x1d201c0580000401801d5311602eab05e0b80f441d3d19c9c23e00b0000198981000001986809000004018060f858c085780597d809809022d0c0a48daad4e939806000d0e4b2224e550ebf53a4d952c0a00000200801809, 0x601da786168602eab05405a03954b39435504050000100080181001202c08d781c6186fb00a22c01c038000040180800300802c3101eaac15033a1a9b350416b3901c044000080060080481011755405d781c6186fb00a, 0x59e1e81c0330040000300705c04804000010018018090155e07196f3437d9838133723e23480300001c0087c014000038012c6024000080120400200601601da18ae69e1840503b4e41b4628c36cc1dc0380002002002006, 0x140000200300c0080400558a5542181a22e0240000700c0100180504201400004020d3c0400000801c03003002008078310080000180200400002007002020078020120080000600e0800c0090000080200700c0044580f, 0x20080180448600400006c2a01000004021420018000040117080200001c040030040140300c0040000481500e0000080400c00c11001000024018010140180380d0020000201d]
private def chunks_0 : List Nat := c_0_0 ++ c_0_1 ++ c_0_2 ++ c_0_3 ++ c_0_4 ++ c_0_5 ++ c_0_6 ++ c_0_7
private theorem chk_0 : checkSymLeaf 746529 105120 autsM_0 autsA_0 autsB_0 specs_0 [] 11 11 2047 63 3912 88 ptags_0 chunks_0 = true := by decide +kernel
private theorem solve_0 : ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], PC.Model 746529 105120 G → False := fun G _ hModel => PC.refuteLeaf_sound hModel specs_0 hmM_0 hmA_0 hmB_0 chk_0

end PC

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
