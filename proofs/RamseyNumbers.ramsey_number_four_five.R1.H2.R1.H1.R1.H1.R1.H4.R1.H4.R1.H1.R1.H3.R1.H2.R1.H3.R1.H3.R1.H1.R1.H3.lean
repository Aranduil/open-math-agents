import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def autsA_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,1,2,4,3,6,5],[0,2,1,5,6,3,4],[0,2,1,5,6,4,3],[0,2,1,6,5,3,4],[0,2,1,6,5,4,3]]
private def autsB_s : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,4,3,2,6,5]]
private def specs_s : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14), (0,15), (1,1), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,1)]
private def cube_s : List (Nat × Bool) := [(43, true), (29, false), (99, true)]
private theorem hmM_s : autsM_s.all (isAutWord 8 m8Word) = true := by decide
private theorem hmA_s : autsA_s.all (isAutWord 7 946323) = true := by decide
private theorem hmB_s : autsB_s.all (isAutWord 7 486176) = true := by decide
private def sub_pt_0 : List Nat := [0x100001031c0000031800000314000003, 0x140002030c0002031c00010318000103, 0x1400040318000303100003031c000203, 0x19063000230630000b063001ff233, 0x620630002a0630001a06300029063, 0x1000f18b000571630006806300038063, 0x1c07118b1c02718b1803518b1007118b, 0x1c05328b1c01b28b1401b28b0c06528b, 0x1806538b1801d38b1801738b1002b38b, 0x1403348b1404748b1401748b1400f48b, 0x35610000314100002d41001407148b, 0x3da10000418100003d810000396100, 0x4944080041c100003dc1000041a100, 0x5a44080059e408004de4080049e408, 0x49a508004585080045650800454508, 0x4a0508004605080045e5080045c508, 0x45860800496608005d460800454608, 0x4606080045e6080045c6080049a608, 0x5d47080049470800454708004a0608, 0x49a708004587080049670800456708, 0x45e7080051c7080049c7080045c708, 0x49480800454808004a070800460708, 0x4968080045680800554808004d4808, 0x45c8080049a8080049880800458808, 0x4608080045e8080051c8080049c808, 0x51490800454908004e0808004a0808, 0x45890800456908005d490800594908, 0x5209080059c9080051c908005da908, 0x5e8a08005a8a08005e8908005a8908, 0x314710002d4710005e4d08005a4d08, 0x59471000554710004d471000494710, 0x4967100039671000356710005d4710, 0x498710003d871000596710004d6710, 0x3da710005d871000558710004d8710, 0x49c710003dc7100049a7100041a710, 0x4a07100049e710005dc710004dc710, 0x5e0710005a071000560710004e0710, 0x5e671000566710005e4710005a4710, 0x2d4810005aa710005e8710005a8710, 0x594810005548100049481000314810, 0x4968100039681000356810005d4810, 0x4d881000498810003d881000596810, 0x49a8100041a810003da81000558810, 0x49e810004dc8100049c810003dc810, 0x4a0810005de8100055e810004de810, 0x5a4810005e081000560810004e0810, 0x5a8810005e681000566810005e4810, 0x314910002d4910005aa810005e8810, 0x39691000356910005d491000594910, 0x3d8910005d69100059691000556910, 0x41a910003da910005d891000498910, 0x5dc9100059c910003dc9100049a910, 0x5e0910005a0910005de9100059e910, 0x5e691000566910005e4910005a4910, 0x496a10005aa910005e8910005a8910, 0x5a4a1000498a10005d6a1000596a10, 0x49ab10005aaa10005e6a10005e4a10, 0x5a4b10005dcb100059cb100055ab10, 0x49ec10005aab10005e6b10005e4b10, 0x560c10004e0c10004a0c10005dec10, 0x5aac10005e4c10005a4c10005a0c10, 0x4a0d100055ed10004ded100049ed10, 0x5e4d10005a4d1000560d10004e0d10, 0x4a0e10005dee100059ee100049ee10, 0x5a4f10005e0e10005a0e10004e0e10, 0x569310005e5010005a5010005e4f10, 0x51461800454618005ab410005e9310, 0x496618004566180035661800594618, 0x3da6180045861800596618004d6618, 0x55a618004da6180049a6180045a618, 0x45e6180045c618005da6180059a618, 0x59e6180055e618004de6180049e618, 0x526618005e4618005a461800460618, 0x5a861800568618005e661800566618, 0x454818002d4818005aa618005e8618, 0x594818005548180051481800494818, 0x4d6818004968180045681800356818, 0x45a818003da8180045881800556818, 0x59a8180055a818004da8180049a818, 0x4de8180049e8180045e8180045c818, 0x5e4818005a4818004608180055e818, 0x568818005e68180056681800526818, 0x2d4918005aa818005e8818005a8818, 0x356918005d49180059491800454918, 0x458918005d69180051691800456918, 0x59a9180055a9180045a918003da918, 0x4de9180045e9180045c918005da918, 0x460918005de9180059e9180055e918, 0x56691800526918005e4918005a4918, 0x5e8918005a891800568918005e6918, 0x566a1800458a1800456a18005aa918, 0x55ab18004dab180049ab180045ab18, 0x45ec18005aab1800568b180045cb18, 0x45ed1800460c180055ec18004dec18, 0x5ded180059ed18004ded180049ed18, 0x5e6d18004e0d18004a0d1800460d18, 0x527018005aaf1800460e180045ee18, 0x2d4520005ab418005e931800569318, 0x496520004565200049452000454520, 0x45a520003da52000458520004d6520, 0x45e5200045c520004da5200049a520, 0x5de5200055e520004de5200049e520, 0x526520005e4520005a452000460520, 0x5a852000568520005e652000566520, 0x454720002d4720005aa520005e8520, 0x496720004567200035672000494720, 0x3da7200045872000596720004d6720, 0x55a720004da7200049a7200045a720, 0x49e7200045e7200045c720005da720, 0x5e4720005a472000460720004de720, 0x568720005e67200056672000526720, 0x2d4920005aa720005e8720005a8720, 0x45692000356920005d492000454920, 0x45a920003da92000458920005d6920, 0x45c920005da9200059a9200049a920, 0x5de9200059e9200055e9200045e920, 0x526920005e4920005a492000460920, 0x5a892000568920005e692000566920, 0x496a2000456a20005aa920005e8920, 0x49ab2000568a20005e4a2000458a20, 0x49cb200045cb20005dab200059ab20, 0x45ec20005e4b20005a4b20004dcb20, 0x460c200059ec200055ec200049ec20, 0x59ed20004ded200049ed200045ed20, 0x4e0d20004a0d2000460d20005ded20, 0x5aad20005e6d20005e4d20005a4d20, 0x460e20004dee200049ee200045ee20, 0x5e7020005a5020005aaf20005a4f20, 0x454628005ab420005e932000569320, 0x49662800456628005d462800494628, 0x45a628003da62800458628004d6628, 0x45e6280045c628004da6280049a628, 0x5de6280055e628004de6280049e628, 0x526628005e4628005a462800460628, 0x5a862800568628005e662800566628, 0x454828002d4828005aa628005e8628, 0x456828003568280059482800494828, 0x3da82800458828004d682800496828, 0x45c828004da8280049a8280045a828, 0x59e828004de8280049e8280045e828, 0x5e4828005a482800460828005de828, 0x568828005e68280056682800526828, 0x456a28005aa828005e8828005a8828, 0x498a2800458a28005d6a2800496a28, 0x5e8a28005e4a28005a4a28005d8a28, 0x45cb280049ab280045ab28005aaa28, 0x5e4b28005a4b28004dcb280049cb28, 0x460c280049ec280045ec28005e6b28, 0x49ed280045ed28005e4c28005a4c28, 0x4e0d28004a0d2800460d28004ded28, 0x45ee28005e6d28005e4d28005a4d28, 0x5dee280059ee28004dee280049ee28, 0x5a4f28005a8e2800568e2800460e28, 0x5e5028005aaf2800566f28005e4f28, 0x5ab428005e93280056932800527028, 0x3567300049473000454730002d4730, 0x5d6730004d67300049673000456730, 0x49a7300045a730003da73000458730, 0x45c730003dc7300055a730004da730, 0x55e730004de7300049e7300045e730, 0x5e4730005a4730004607300059e730, 0x568730005e67300056673000526730, 0x456a30005aa730005e8730005a8730, 0x498a3000458a30005d6a3000496a30, 0x5e8a30005a8a30005e4a30005a4a30, 0x5dab300059ab300055ab300049ab30, 0x5a4b30004dcb300049cb300045cb30, 0x45ec30005e8b30005e6b30005e4b30, 0x460c300059ec30004dec300049ec30, 0x4ded300049ed300045ed30005e4c30, 0x4e0d30004a0d3000460d30005ded30, 0x45ee30005e6d30005e4d30005a4d30, 0x5e4f30005a4f3000460e300059ee30, 0x5e5030005aaf30005e6f3000566f30, 0x456a38005ab430005e933000569330, 0x458a38005d6a3800556a3800496a38, 0x566a38005e4a38005a4a3800498a38, 0x55ab38004dab380049ab3800568a38, 0x4dcb380049cb380045cb38005dab38, 0x5e6b3800566b38005e4b38005a4b38, 0x59ec38004dec380049ec380045ec38, 0x4ded380049ed380045ed3800460c38, 0x4a0d3800460d38005ded380055ed38, 0x5e4d38005a4d3800560d38004e0d38, 0x45ee38005aad38005e6d3800566d38, 0x5e4e3800460e38004dee380049ee38, 0x566f38005e4f38005a4f38005e6e38, 0x567038005aaf3800568f38005e6f38, 0x5e933800569338005a9038005e7038, 0x556a4000496a4000456a40005ab438, 0x5a4a4000498a4000458a4000596a40, 0x5aaa40005a8a4000566a40005e4a40, 0x55ab40004dab400049ab400045ab40, 0x49cb400045cb40005dab400059ab40, 0x5a4b400059cb400055cb40004dcb40, 0x45ec40005e6b4000566b40005e4b40, 0x5dec400059ec40004dec400049ec40, 0x4ded400049ed400045ed4000460c40, 0x460d40005ded400059ed400055ed40, 0x5a0d4000560d40004e0d40004a0d40, 0x566d40005e4d40005a4d40005e0d40, 0x49ee400045ee40005aad40005e6d40, 0x5e8e4000566e4000460e40004dee40, 0x5aaf4000566f40005e4f40005a4f40, 0x569340005a9040005e704000567040, 0x596a4800456a48005ab440005e9340, 0x5d8a4800598a4800458a48005d6a48, 0x59ab480055ab48005aaa48005e8a48, 0x5dcb480059cb480045cb48005dab48, 0x45ec48005e8b48005a8b48005e6b48, 0x5dec480059ec480055ec480049ec48, 0x5e8c48005a8c48005e4c4800460c48, 0x59ed480055ed480049ed480045ed48, 0x5e0d48005a0d4800460d48005ded48, 0x45ee48005aad48005e6d48005e4d48, 0x5dee480059ee480055ee480049ee48, 0x5e6f48005e8e48005a8e4800460e48, 0x5e934800569348005e9048005aaf48, 0x566b50005e4b50005a4b50005ab448, 0x5a4c50005e8b50005a8b5000568b50, 0x569350005e8c50005e6c50005e4c50, 0x566d58005e4d58005a4d58005ab450, 0x5aad58005e8d58005a8d58005e6d58, 0x566e5800526e58005e4e58005a4e58, 0x5e935800569358005a8e58005e6e58, 0x526f60005e4f60005a4f60005ab458, 0x5a8f6000568f60005e6f6000566f60, 0x5e5060005a5060005aaf60005e8f60, 0x5a4f6800569360005e906000527060, 0x5a8f68005e6f6800566f68005e4f68, 0x5e5068005a5068005aaf68005e8f68, 0x5ab068005a9068005e706800567068, 0x5a4f70005ab468005e936800569368, 0x5a8f70005e6f7000566f70005e4f70, 0x527070005e5070005aaf70005e8f70, 0x5e937800569378005e937000569370, 0x9906201005e938000569380005ab478, 0xb9062010b1062010a9062010a106201, 0xb1462010a9462010a14620109946201, 0xa9882010a188201099882010b946201, 0xa4a220109ca22010b9882010b188201, 0xbda22010bd622010b4e22010aca2201, 0xb4c83010ac883010a48830109c88301, 0x99ca301091ca3010bd883010bd48301, 0xb9ca3010b1ca3010a9ca3010a1ca301, 0xbd4a3010b4ca3010ac8a30109c8a301, 0xac8e3010a48e30109c8e3010bd8a301, 0x920c4010bd8e3010bd4e3010b4ce301, 0xb20c4010aa0c4010a20c40109a0c401, 0xbd4c4010b4cc4010ac8c4010ba0c401, 0xac904010a49040109c904010bd8c401, 0x924e5010bd904010bd504010b4d0401, 0xb24e5010aa4e5010a24e50109a4e501, 0xac8e5010a48e50109c8e5010ba4e501, 0x9c925010bd8e5010bd4e5010b4ce501, 0xbd525010b4d25010ac925010a492501, 0xa25060109a50601092506010bd92501, 0x9c906010ba506010b2506010aa50601, 0xbd506010b4d06010ac906010a490601, 0xac926010a49260109c926010bd90601, 0x92507010bd926010bd526010b4d2601, 0xb2507010aa507010a25070109a50701, 0xac907010a49070109c907010ba50701, 0x9c927010bd907010bd507010b4d0701, 0xbd527010b4d27010ac927010a492701, 0xac928010a49280109c928010bd92701, 0x51062090bd928010bd528010b4d2801, 0x7106209069062090610620905906209, 0x5946209051462090810620907906209, 0x7946209071462090694620906146209, 0x598820905188209062c620908146209, 0x7988209071882090698820906188209, 0x7aca2090828a2090728820908188209, 0xbacc209062cc2090828c20907a8c209, 0xa45620909c5420908b542090bbcc209, 0xa45a20909c5a2090bc562090ac56209, 0x72883090a45e2090bc5a2090b45a209, 0xba88309092883090828830907a88309, 0x92c8309082c830907ac8309062c8309, 0x7348309093083090730830906b08309, 0x83c83090bb883090b38830909388309, 0xb408309094083090bbc8309093c8309, 0x61ca309059ca309051ca3090bc08309, 0xb9ca309081ca309079ca309071ca309, 0x828a30907a8a3090728a30906a8a309, 0x82ca30907aca309062ca3090ba8a309, 0xbc0a309083ca3090734a3090730a309, 0x730e309062ce3090828e3090728e309, 0x73543090bc0e309083ce3090bb8e309, 0x83d6309093163090bc14309083d4309, 0x9398309073583090bc1630909416309, 0x5a0c4090520c40909c9e3090941e309, 0x820c40907a0c4090720c4090620c409, 0x828c40907a8c4090728c40906a8c409, 0x6b0c409082cc40907acc409062cc409, 0x7290409083cc4090734c4090730c409, 0x62d04090ba904090829040907a90409, 0xbb904090731040906b10409082d0409, 0x9316409083d4409073544090bc10409, 0xbc164090b41640909416409083d6409, 0xb41e4090941e4090939840907358409, 0x6a4e5090624e50905a4e5090524e509, 0x6a8e5090824e50907a4e5090724e509, 0x62ce5090828e50907a8e5090728e509, 0x83ce5090730e509082ce50907ace509, 0x62d2509072925090b40e5090b3ce509, 0x731250906b12509082d250907ad2509, 0x83d6509083d450907354509083d2509, 0x625060905a506090525060907358509, 0x72906090825060907a5060907250609, 0xbb5060907310609062d060907a90609, 0x82d2609062d260907292609083d0609, 0x83d2609093926090931260907312609, 0x9316609083d460907354609093d2609, 0x941e609073586090bc16609083d6609, 0x5a50709052507090bc1e6090b41e609, 0x7a507090725070906a5070906250709, 0x829070907a907090729070908250709, 0x731070906b10709082d0709062d0709, 0x83d270906b12709062d2709083d0709, 0x7358709083d6709083d470907354709, 0x7a928090941e7090bd9c7090b358709, 0x735480906b12809062d280908292809, 0x7358809083d68090bb16809083d4809, 0x7358909083d6909083d49090941e809, 0x728831106a883110941e90909398909, 0x7ac8311062c83110828831107a88311, 0x728a31106a8a31107308311082c8311, 0x7aca311062ca3110828a31107a8a311, 0x9bd43110a354311083ca311082ca311, 0x828c41107a8c4110728c41106a8c411, 0x730c411082cc41107acc411062cc411, 0x83cc4110bb8c4110b34c4110bb0c411, 0x83d44110b3544110a35441109b54411, 0xbc1e4110a41e4110bb9a4110bb58411, 0x83d65110a316511083d45110b354511, 0xbb9a5110b358511073585110a3d6511, 0xbb546110b354611073546110ac1e511, 0x83d66110ac1461109bd4611083d4611, 0xbc1e6110bb9a6110bb586110b358611, 0x9b94419093944190bb5441907354419, 0xbbd4419093d4419083d44190bb94419, 0x93164190bc1441909c1441909414419, 0x9bd6419093d6419083d64190bb16419, 0x9c16419094164190bbd64190b3d6419, 0x9b9841909398419073584190bc16419, 0x6a8e5190bc1e4190bb984190ab98419, 0x62ce5190828e51907a8e5190728e519, 0x730e51906b0e519082ce51907ace519, 0x73545190bc0e519083ce5190734e519, 0xbb945190ab9451909b945190bb54519, 0xbc145190bbd45190b3d4519083d4519, 0x93d6519083d65190b31651909316519, 0x73585190bc165190abd651909bd6519, 0xbc1e5190b41e5190ac1e5190bb58519, 0x83d47190bb947190939471907354719, 0xb316719093167190b414719093d4719, 0x9c1671909416719083d67190bb16719, 0x9398719073587190bc167190ac16719, 0x7a90621072906210ac9e7190941e719, 0x82d062107ad0621062d062108290621, 0x83d0621073506210731062106b10621, 0x93946210bb546210b35462107354621, 0x9bd4621083d46210bb9462109b94621, 0xb31662109c146210bbd46210b3d4621, 0xabd662109bd6621083d66210bb16621, 0x9c16621094166210bbd66210b3d6621, 0x73586210bc166210b4166210ac16621, 0xb41e6210bb9a6210b39a6210ab98621, 0xb3948210a354821073548210bc1e621, 0xb3d48210a3d4821083d48210bb94821, 0xb3d68210a3d6821083d68210bb16821, 0xb41682109c16821094168210bbd6821, 0xb3588210a358821073588210bc16821, 0xac9c8210bb9a8210b39a8210bb58821, 0x6a927290bd608210bc1e8210941e821, 0x62d27290829272907a9272907292729, 0x731272906b12729082d272907ad2729, 0x735472909bd2729083d272907352729, 0xa3d4729083d47290bb547290b354729, 0x83d67290bb167290bbd47290b3d4729, 0xbc167290ac1672909c167290b3d6729, 0xbd987290bb587290b35872907358729, 0xbc1e7290b41e7290bb9a7290b39a729, 0x83d492909b949290b35492907354929, 0xac1492909c149290a3d492909bd4929, 0x9bd6929083d692909b1692909316929, 0xb4169290ac1692909c1692909416929, 0x9c9a92909b989290b35892907358929, 0x7a928310729283106a928310941e929, 0x82d283107ad2831062d283108292831, 0x83d2831073528310731283106b12831, 0xb3d4831083d48310bb5483107354831, 0x83d68310bb168310b3168310bbd4831, 0xbc168310b4168310bbd68310b3d6831, 0xbb9a8310b39a8310b35883107358831, 0x73549310bd608310bc1e8310b41e831, 0x93d4931083d493109b9493109394931, 0x93169310ac1493109c1493109414931, 0xac1693109c1693109416931083d6931, 0x9b98931093989310b35893107358931, 0x9c9e9310b41e9310941e9310ab98931, 0x829283907a928390729283906a92839, 0x6b12839082d283907ad2839062d2839, 0x9c12839083d28390735283907312839, 0xbb948390b394839073548390ac12839, 0xbbd48390b3d48390a3d4839083d4839, 0xbb168390b3168390a3168390bc14839, 0xb41683909c168390a3d6839083d6839, 0xb3588390a358839073588390bc16839, 0xbd988390bb988390b3988390bb58839, 0x83d49390b354939073549390bda0839, 0x83d69390931693909c1493909414939, 0x93989390b3589390735893909416939, 0x83d49410b354941073549410941e939, 0x83d69410931694109c1494109414941, 0xb3589410735894109416941093d6941, 0x521820004a182000421820941e941, 0x539820004b9820006a18200062182, 0x6e182000541820006b9820005b982, 0x432820006e2020005c2020004c202, 0x632820005b282000532820004b282, 0x64a820005c2820004c2820006b282, 0x543820004c3820005c3020004c302, 0x4c10a0006e3820006db8200064b82, 0x6e10a0006d90a0005c10a0005410a, 0x5b28a0005328a0004b28a0004328a, 0x53a8a0004ba8a0006b28a0006328a, 0x5428a0004c28a0006ba8a00063a8a, 0x4c30a0006e28a00064a8a0005c28a, 0x6e30a0006db0a00064b0a0005c30a, 0x64b8a0005c38a0005438a0004c38a, 0x4a192000421920006e38a0006db8a, 0x6a192000621920005a19200052192, 0x6e2120004c2120006e19200054192, 0x5421a0004c21a00053a1a0004ba1a, 0x5439a0004c39a0006e21a0005c21a, 0x6e39a0006db9a00064b9a0005c39a, 0x5c32a0005432a0006dba20004c3a2, 0x543aa0004c3aa0006e32a0006db2a, 0x6e3aa0006dbaa00064baa0005c3aa, 0x34000000240000000c00000004, 0x6c00000064000000540000003c, 0xa40000009c0000009400000084, 0xcc000000c4000000bc000000b4, 0xf4000000ec000000e4000000d4, 0x10240000101400000ffc00000ff4, 0x104c00001044000010340000102c, 0x11140000110c0000110400001054, 0x113c000011340000112c00001124, 0x11640000115c0000115400001144, 0x1364000013440000132c00001214, 0x13a40000139c0000139400001374, 0x13ec000013dc000013c4000013b4, 0x1464000014540000143c000013fc, 0x176400001574000015640000154c, 0x15d0000177c000017740000176c, 0x3fd0000023d0000031d000000ee, 0x4a5]
private def sub_c_0_0 : List Nat := [0xdb5b68006fbdf5b68006f90280580b000e53be78f814e3bc780a000d9ae51caee4d9c00370edfdc0ebf66800dafb61d1ba3001c35d6bad001b37673ad75db69d6800e05b4f82706e0fc238570cd9bb34006d3da9b55d0ed3, 0x6f5af35b800d9db6b54b766eee7dccb98d6ee7c0039fdc2e7c006dbdc0ecf556e1001a5780eaa001a5755720e43a5400695d55c8391b6cd54003806fedc000354edb6ece7f5e39f001b3b6d39472bbf1ce39bdbdb7c00016, 0xdc7af8003af763b8b5e800d7daff5eb8370600381f0502200007811dbc03c00729e35c6f6f000023c7008800e1aeb5d1eb7001b4dd1ba2dadb7dcfba3000e7dce39bd6edd9bbebc73e00354b9cd6fad1ccb98dbdadc0037b, 0x70bb05bf3a8753a3dbdb7ada4de8003856ddb0749b6f752001b536bd26ea0006c0d84e11cc800d9ae575f399dc4e31c6ba8d98ea5d2ed0718001caba4750ea000399751b41d400070ee3764b8d000e31c36c97180035ebb0, 0xda2e6b44e90704def6837b001b35cab8cd60e65bd385743b05bded0750e300038375cdfdd4ec070bb05d468f6dedbb49ba8000e09bfec075200383ba17420036cecf753c2f84811da9b55d0ba1001c3367ba9000e0dccb7d, 0xd9bc1dd2b84da4e91beeb1708001c1ecd728ddb58b84000e09c1ecddc9ac9bdf07728e91bf6d26f600371ebdd60deb433a16f6dec00383719b8f596bd6efac1bd686742dedc1000707b9371eb2d7adaf58384d5fb01d336a, 0x6f6e0373b80001c91bdee6700003926e56f600386811d9bc736f3826f6e11bd3a5d86e85c3ba7dc5abdc3381d95b0b60b7c701b45bd000708dedc16cdd90e1dc637ad61af9c6ee2730e936937a001c1f61b8c000dedc1383, 0x210259d7000e4af0de23c5210420003a675036dd4800e4af21d4000e4af1dd300002ce61cc000708ca9cc00002ce35c6800e4ee111938d000e03936eb70800393b82701ba9c0000e4ee09c06e970000393b80dd0e0800724, 0x24704f49800709c99c06ed700001c2726701bb1c00003410120b3c34386f9f4e900008e615c2966ba3c00369752eb9e23c5d0d08210af4788000840d5d0c00392bc678a0004c3f182a8d45dbc380ef1000416808a29e1800, 0x4d908df8eb0d622ec5cbe278c6704abb483651d7abd883851b5900043886208eb1001c95e3bc877babf580002110548542312a26e103fa7a4fe349bda30c51ca33b57b7070de9be170fbf57800701bbb77962de300779a16, 0x12cfd5ea0da2d051ddabb9768673688005e8bcdfd6d0000f1603c2bd982f8ddbeed9e001df3b424db30003ae837aff64c2bd94000840b8d92000840b9d7e001362f437cfc60ac23339ac97abb47dcf48a36be001c9484335, 0x7d9070dc3c250fb3e08a1cda800204c1b509b3c000981770575f0007eaf1200e8fd2075d363c5d7db29d33bdd61b3f59429807b245f287836fb1e11b8d64001366b2da0cd768bbd28eee5da6b1338f8b59000210cd45cc1b, 0x10021526a296fe5ee2f5dce0035f89850ef15df6c9376fbf73000857b28df2f57dcf4b70946799b94000be296eeddb19fdc2001366be750ef7586d45e90636abdb8365136c8002102576a8004d8e99d46b012e2fb64af4, 0x80676143bed7846ef738007eaf12009a04d9a3f481d7d65b6615ed475c261f8c1584667358ee576ef0773c1b812bd50b3f8da800203bf5dcdb24a1bc579ef6d19a8a803b9db4ee8808fc60aa35dce0006b969776ed8cfee8, 0x7eabd375eec28fb4776eeb001c95e3bc877aee0851a176bbb4004077dea1cddbbedd800201c26dd4a1f5fc07dd600201bed50e6ede16ea0009a9f8a3880b0aa0bb3550d00f748004d4fc57a09874cea04bc1717c8e05d416, 0xdd6bd0ea3678009b1354013b1be5f6efa773bb36894777bb440009874c25c5d417df4003436c98290a1d70be74dbe4003a878a263758007ebb520026c4d5005f8af4dcef15dce86dd3058ec6ebd9306e143ae17ce9b6a000, 0x66afb4ce3b92c8f49dd89be0000368efb7eabd20b3a675235e00c2b3409b19abeddfc671dcf00001c95e43c72c836de9418137bf8003f55e905b75c004d88e200c0585505f4321b66aa1a10c0f7c2eb9421bb785bec003f5, 0x7e103d0b704000eb9b3f00d0dc0610c1437dafe03bef37b075fca35787c0c00686d930538080078aef374700000fd57a6ebda305b7df00473005d4e8675d08768800da3bedfaaf482dbaf803ae13108743401857060d026c, 0x2c7c21dabb8343c2000725790f1c8518676a595b39d48010a8d0947784f849370800105a02288e0c001dec002cbc1400367da2fd5d76e8803a411cc2b66bafe0d703000eb9b3f03341a411cbe4439c13433c576fba374000, 0x2150a202a34854595b43b8e0c684a2bb5e1400392908790f1c6a8db7fdc2400725790f1c850bee10d9c6b9641b6f484dbf4473c1a0b4047c6754de3be76a49384000e4a421e3bc817c2e0853f38510144d8d57e88e782f06, 0x338f8ddaa8824ef4b82800e4a421e43c7215c237f3f3e0a26d35c1883afe7848d5e14cd3859636d0ed7861a1771bf800725790f1c8518676b0620e8db28f001359a17f2fbcd070c00109e0223443887606f0b001c95e43c7, 0x80304c10821001c95e43c7214f4135f088310746da35801c15b40ba808ed0ce1d676af0894f08001c94843c878e2e05f705472fd06a8db851c200026be0b001f9c056d105a02288e0a00392bc878e429b38d782d011da1d5, 0x80ef01f2029e14001c17260520a4004008449a97abf9e10001d33a8137a1b6ac22e0600368f0375208600a6cdfc00392908700e0b93bc878e42b7f3d04d6ef784095136f69f9bf8dddbbc6b8dbde2ed37999c246efde11d6, 0x778fd600a6a7f3c0dd7708829085edebf3b050f86708000fc1f23ef857c2cdf4212cef6f776ef245bc779f0c000e0377eef000e03776ee000efdda928e16001fac004d9005353f9e06eb8cfe86df3c220a422843afc4d9d8, 0xddfbcf7881b001a19de01b7b6bd4dec177b852ca33ef8348d00d80076aee9faed4da3bfa0026c4d5005e83f9e06ebb853bce1006ded9be5ea6f60bbdc296519f7c1ad7fb5000724e5006c0d800774ed76a6fe8009b368f0a, 0x78248b8e80078aea06c708782aec84c0281dafd5d3e581880b8d416668cd9f6f1b0005a0ecbb5e340015da8943a685f43e5d7e8ea0dc1650675e01412e11c28001081adc20003f97a0fc5fb01b8290891a2f580ef6d0beee, 0x7da7539500078af045d897e3c4aa02bc0296805f6f1f000eeddb19fe3c0036abd178302541f1b00068535bf9036ebb6ac198488eb5faf582c761e8bc1812a0c0d800782eddd4289250f47853d47ebc6f8ea837b6f44003b7, 0x2c2ef3960004d6eba0cc24475afd79c163b1c6de9f1fd0dcae146e1e542eca3bb9e56000847267042e60a0967a86844abdf47509d35c0284a761b4c28849b85f272a176ee4a33cd40267ddf3fe42e85a093f904dcac00426, 0x4d4fe543c0e3a8fb5df0ba12f05f98800773b30931d47f90390bf30001a1b80c14844fc179a34842fbcec72f0006840df2be5cbd179c24036001edeeeddfbc7963f0843cb7799d8e03c77970008290875f9d87dfcb400686, 0x784fa75fa16805cc8004197dfbe775f30000ed5dd6d43429ac0dba8e06f0b433f943bcbf9840481e8e942419036001daed47746840dba84d7c0dfcf2fd0cf0b76ba6e6025e123f3df2a1398f30001040ec3e443cf4cb3bba, 0x8328eb996bfd0dc6de2f3476ef045dc092c30750b3d678cf1800108e4a9b0b23fe1aaf1884bb5340edde094b255015e3000340871e0f340009b1f99a0343cc399686750edf8ff30000ffb99733e640010ba34805ccc00407, 0x177c020ac0350a06c003a96d2eb9e26e85e9bae10e8678c001dabbada86853581b3409b3983f1042f19fb736d0dc07993ef036000d01a1e68f050b7357de8e519c09e6c0011d6bf813cd40026be60fc5360217a0680d0bae, 0x826f0b857000008e935eeb84bba1de3ffe010120b3d137bba0003a878a2ef75b673a9091f089750dc7de0203e00001d46bf4746839a73676ef078df35244f3f74000da8ed5dd01b6d2ea5e3419475afe0241684fa19e2f34, 0x74cf084dbf842e8d204f360008e97a6caddaf090eecfe64511edf340004238ff320002545c418e3e0037423a343c297a6ca82dbb5e13673a9b3143efa7c3c28006e84750976af00808d9e122f313706dd36bfe14000d0a1d, 0x3a9cd00023a84bc02023673a90917a81a74cea04d81a0008eb5ff35837c6d41ed534080cdbc06779bb9f53cb7d80680d000e48e100d01a0008e8d0a6bdd1c29ffa6ce690976af00e6daff9ac1b5e6fe10ba16827c28006d5, 0x10ae0cc07787025b3ec94670a9fa3bc29650dedbdc5ebc00001a14d68eb853f17a006b9a6bf75d069fb41b17651f9af36809a43803f4034001b39d477d04892bcd37867df9f360008750bf35e6a00376bc228e499e1be1, 0x34206c0d407856877803a6751bb45f42a7dc804ebecc80835d1cbff0340000d42b83301cd0baee00a1d7a6eb131b29df336402fbb8000003501d0ec2b3429adf8bd07ec85f8023966cfd2153ee2c867f8f3d21ae26de2f00, 0x8067500d8006d235cb33ff7a49b3800004d6685dc1867a0f090eba8832bd00dec9da9b3c0d8002928e5ebed40010657a3a83430adf7ba9d0c7639781b0360000dc1680e8e80d80043b05a07a3a5090640d800774ed76a26b, 0x372f85df0bbdd00020ca6b6d2d9ceb96684bba1ffbb61369b1e96e8001c020cebf848bce0df0a84bba36af0a001cc395f0a0006857a3aedd7b29e372fe00000d0a6b74cee1e118643af41dc89703652a02700849be943be1, 0x856ea773c00dd20000ded17ea618c2bbd7b026374eb2dd0001359a1037ba11d419e00f41dc898036000c314530af3500a037daf38a4f0000068535ee87e2f40c31852c6f360b19f378f4b74000037c020cf0add10120b285, 0x520037401b7eafc5e86fe2c7002023c343704b74800036fd7746e97e2f437f18628b001dea3875d0aa0d6bfdd0001352358010577f6e900006dfaed1dd1ba4ce26a7690004c3a9803a3f74000037b45fabb9da8261de94a, 0x520000dbf5dd00a768af482da413626a802f1b73967772f64c301b001ba00dbf5052bd20b6d1801ac8eb96676cf484be90001ba00dbf5dd267135400dfcf1b5942382b007586be341a42039d72cdb95db3d27822e814be3, 0x24902de20004d88e50e3bb7c849ca41da7c7a400040047086e02bc6000fd57a6eb052f19b3c16d1fa19d4c2175c0a4004014728720368f0000a5faeeb5e8f1200e8f439b2a09bbd252f1800400df69b10dc0182459c94bd9, 0x77e0a5fabc478d0013521b7e2f42091637860a400369752f0dd7407d7f06a138bbd0cf15e300003406ddf8297eaf19b4ba9788eb94540766bafe0d3c40000680dbbf052fd5e23a975d087433c51afa43963bc7b452785945, 0xd65b44003bfe16a25e9eb2000fae139d2d0cf074800043b01f5fa34753c260921bd1e0001481a036efd0ec074749ae09f0b438f4debbff51258e0b3c40000680dbbf7ea0a600e8f4d887200413252f0dec1660520000d01b, 0x7706e34780076ef3b4309b84a6e14541b78800200413dceffb431d27820a40001a036efc14a1d80e8e9e268f7d7b45b496782449d5da1b7e6eef72ee77fda18e93c1036000cd19b7d3b9c003bc7a626f7280077f05b4821c, 0x5e708f656fe000edf4309b84aa1367bcf37c48de76fb001025f03c4dd2001ff40242fba0003f3800069dfbeb052f11ff40242fb44002ba252f10e9411d1ef144beca5ea6de0dbc4001095eebc32c7b280009b84aa2b6541b, 0x370f0b74800ddcfb1eb20130af33688007e7b45e2412827c18ec3b77c9a185f428788001f9c0003606b746e942ef13773cf7aca10c2c197aaf251ba1a806751f92f35eaf75e2000dd2f137d9d2dfc6f4dbc1b78800212ecf, 0xe560034309bdfdc28006fe84b0615dbc380bbec5f6ebdfc001e23f303504b832bb516efe04a167fdb44ec20384b0637daf4dd706c5f6e97d9b44004237ba58f7d80076fa1a12c1817db4774c1b37cbcde73dd30db44003ae, 0xde0e000001b035b4612c18d92ea375ebf84701f656fe000bd44dba8d7f06615bae466fdf688007e70000d3c4da3ba3853c576e25f95bbf7d6aece9405dfc2e8dbc1a78800395efe3b1011e19297bfcac001bd836a0cdbbe0, 0xdf10520d68612ef17790007e70000d81a789bfb783a876fbcb5faf580f065d73f733485dc06f3788001d43c5d7e25e03c19854f75e18ba2c705779000801a1b64bfe46901d0bef3700668cdbefde000377380de4e0000380, 0x66a52b851d2e60ea1dc09b7bf060dc6c9834fdd79f0a001aff97c1a7eebcf9800036eeb9eff2f000edde709bd0cf7e0c1b8d93069fbaf3e14001f9c00de4e00cd19b79c52a153ef66dbf8006f3de885d0b6f680f04d9aa34, 0xdfdc7de73cc405bf80019ae61c7c003ec7d48077f0007e6069e26fe7fdc2b773cf7ac2e4a418580afb1e4927402efde20002102e45c800e4a2e5e40d5e3e2e40009617235a0c8b900006c0d70a854cda15e863a4edf85000, 0xde800203c1975cfdd0bef3e60002006e8d7f065d73f733466d19befdd00020041b1acffa016e842c0a77400012ceb9db9d236f0946b0002103584b0951ab0944b0005e6bd5eef1f000068c281b2910aa02b35295afc93bbf, 0x776fce03c12052f089428b12d025e294966a25e0e8290010010ba16053bd8006ee700f81eb6f4dd0001f9c00036069e23a67766177f71f82dba377380793cc35fbeb836f81009d4df0f037a3d546f05601a867880037a6f6, 0x52ff9eb161ddfbc4914135090944d9b7e3a0a4006f5defbc4006efde3bbc0001a78861f7c6e8800668cdef68040a77f3c17c8258a4bb88124a41480030fc2c94409292fbd9a94a7daf3500efe00061f7c6e8ded00a0019b, 0x7e70000d829dd1bc777380797bc9f5c1b3780a40001b800fcde201a30eeec14ee8828668cdef6dfcfa5e0be4137a18a4c25837025456f1001051e7bf72c2bcd7ac1a7ed0611bc2a17c2e9e2ee8000069e2187776fcf7c6e8, 0xd9250dd43cf75dbc0001677fa2e4b0bcfdd000364a3b7510ab5fbc400006c0d3f378861ddd829dd0ff9eb1432c3063688290000a40d3c430eeedf9c000368d119c198550af7816778bbadf90ba83abd774000034f10c3bbb, 0xa5e201b8310af78ebf751b55e7bf7de5bc40002984905d1dc1880d0ad44ebf288efddc1bede40001481b03461f746f0de30920ba3b80d0af85ebf751b55ee3f72886f9dc6f0000bd768bf774cebb5fc19de20020c425, 0xde3bc85cbfddebc0f7b6f743cf90d11d877e49f9a6ee797bc0001b8dd2ee094f3400104a08284dee001d301a7eb066123df30c511eebd512e8ddda19e7844a50d3bf8067537b000d7eeba0cef5000f3df86eed0c749dbef2, 0xe4ee1011022000bd04bbf2dd87639b000751a1a1170374c8d1de986288f697a0977e4ed0ddbc2252efcec7317c885b9a800dee879f21a2335bb9c03cbde661cc2a847baf25e11bbdec001fac19469bc40002978806c0d6f0, 0x334eddf7967e16fc8df6f6000eb9f21a2335bb9e5985e6af6b9b000130a1ddcc0b045cd4006f0de20a5e201b034e99d4703d0dbda1173580f0ab9b3bd77085ccdef3701bd800407de206c0d186252eff9b41d7a008b9b000, 0x79306df59b9da20001481b034f13786f1ded0620342b43c85b5fa3482501779c1074cef5c06ef173b44c314a252669ee3da786efcc3bcc3a90a77d022772f10006f0de20a5e201b035bdb5fc07855cd90f216de7041c0686, 0x79c52894c09de0001f240275dbdb436eb76f069ed16728af0f9b0008310af7b41a66b0260da89dec0017a2878370219aef6000e99d468683026f6ac247b8614a43da836bd37800034466b773807c0fb1e5ef430a5237c3da, 0x836f0d7aa8adf708ddf9872c66f8de3da79ba4f498000340a5e26d1de0f920921ede0001e2029035bc10b21780cf91fa9a2334a13773cb828617433dadd7bc0003c405206a013e0de666b77be443d017787367eb064cdefe, 0x43cf0743413d26f839b68f292cd4a53ce83466cdc3f5d26001f0686812a2094e8f836e984b68f000f8209bc150d021f3b3537502493929d1eedb9b000783a1a0981a42efd54269350ebcdf3c1b376524a53ced260020d335, 0x78a259fbaf55e6a2211bbf2c6751da70a000a1212ed5782688dbbecde00021440582f0a80d6f0813a3d5cba878b0205de8f000f821440582f0a80d14966bc2a043a6432a186b3f6de0001e2029035b477823b85505e02c28, 0x796f3cc2a847aafd51b21a817bc0003c40530a347e86782688e93ecd1e001e242880b05e1569305206e0368fde0fdd79c1a66bc2b8368f00006c0d70a74cea04dc25508f3dfb9235e6ef5fb024e1400393b84048090000bb, 0x782688e93ecd1e0011dbe4345bc0e9686ddcea1e2bcb17661605bd5433bc0003e47fa761dfab924f02ddb236174ee5fe163de000349bc405206c0d68f476f92031a2de074a0a4027faa10db9673b0f7ddf929d1e003773e0, 0x46c763956f00000a747a1e80a8ef49bc4035a19d46f076e61cb3f0b250586023cf668eb9f6c19404804a53cdde00010f405824688e93c0ddcf81e7bcb50861ca44247d7caf78000d26f101481b035a3e03c12827bc214686, 0x80a8ef7842b831c29e7bf7512bd5dfc2437bbd8df123244f3814800dee06b6aa83750f15f00bb36e359f6f0bdfc80b8500082900941ef70000a747a1e80a8ee0969378806c0d6f0829009feef750659def98625248deabbf, 0x3606a15c18789a3ca569383902945ef0001060a4334853069b3bf25eabd1ef6930010260da89d1e0010b3cf7ee48944af577efe0dea1e7886f9013cc30c615ef3c4000f38c3123798fa100bc400006c14bc4d27a3d0f412, 0x3000392382030060006f005206c0d6f684bcad1db3681306c942f4846f74c2bbb1ae2f9e2ef6000f820e40a576efe04949e54cd4a2f1f7e4fdceb99a798809f772b00102a0e408834a1b95000d1ecda0e40a517bd800029, 0xdef9401f03e00141c1884aa11d7407dd2e99d43c217cfb0123eb66afa8ea9bb82a090001be3aefc81200003606b786f642cf11e7bf784a4897a41a847bedeebf630c614a2c04d94aec0c407048ef5ec0bb476ef9f199d, 0xdeaea00f80005206c0d018049009f001fd94cda049281ace99d40be03000215c18e15b280001b052060123e080406a0521e576efe0481fdaa6dd45bb77a461c0f80003606a0c425292eb8dc3b8e00529eebee5e807df901f, 0x6cee99d43b87e426d44bde77e6f81200003007c1481b03409364c2b831afde23a613635944bbf808599ee1447bcee0df024000fc9fb966de6f71c06ef1ac0000fba8d7f01e0cc2b787bad19a3b6cefddfc4235ea09000732, 0x286a29dbbbf4066f9f70180000900c01f05206c0d6c98570635fbc474c26f780d643ca25f1bbf40280cebbed808cd46b000036069fc3d2de3bccb3185701bbdf93da5e9bc00001805206c0d02466ccd0a442b8310a75f94a, 0x3aa49de00d6000ea1d76eb834f1000419dd6a29df9bd37c80e11bee6cecda020d600006209c060360680fec9466ea1e0bcf7efafca1c19dd6a29df9bd37dbedeec04e000900001b03007c120d6751afe03c198568cde7bf7, 0x4806209829036069d43c5782359f93672cd0455d3bf406edb5f41975cf11fb8ba334fb35f0005742ef5f4157ea25d0d3de7a4618a56d1812f5491ebe000f05e2ba88270180d0d6176f1212af537aefd5d129822f85ef0d7, 0xe6c0019a94a834ee1d772b00104e0301b03506768bbfde1bd8df70a808cd8a4f00e3ef760e6d5e14000b31d776cfb85f70a000fcb67b672cc75d9b42376db544dc1cdec0017a2877e5045b3ef0000ae9454117e4d9f68800, 0x49afb853677eb0976aed15eb06dfbb3666a85f950180010711db367a4fe0c396642f011f0129336669e76d1001c2a09c0603606b68ef077fbd8df72b808d9cb31d7846ed97af366ce002020bed9305e0e4096d3b5542425, 0xd9309d1c94a775b44003693b5af8e96e77fbaf8006ee7d8f2ca4690808d9c93be8d7c000d0a02774f24c2b67000ea75fb697e4093433c13b474b773ec796520c3e908086f494bdf048001fef330480001481b03406203413, 0x30aa0df5bdd3720900071d76ef3cc3928507010a494a83af7979efe001a19f01d276fc2c946fe405011f6949dec003432167c0748cdbb7dfdbc0004027fa85b5f000753afdb4824d7cf91e0f01d0db5613ed1292f7c12000, 0x30da5d4bf2048eb97a3c6d7d01d453bf37dc01ed6ee2c3051f8704466669f2018001bbb431613a4edcb0800d7ecd60d6be00006c148186d2fc9d481a7eb0675f824d7da19e28bbde1bdb7f1da3a5bb9f53ec796f3ca4187, 0x7e1bc610018036068123da30c614b1bdc7e4bd5e982980fc31e19490480035fa3477a0a4003f0de20600deeeddfbcf8eec97c8489e9824845c0d7aa8bd7f04b981237b2090003e46d2ea5f96bfd64fbcdf02400006c0d029, 0xd7e59dee4077e4f0d7a94928b07412000034fc2106f104858414986288f681200003006c0d4072c2f4de33f26d2760b1f0377ef6894eeeddef6798161000a28debbf78c000b3bf2786a28a4bbf37c80cdebee83acd0b0800, 0x1b700208161e62efdda929dd8001e1c0f66aae55dc0b2c20000d81a049bc7796e8048000120180360697a6eb7e5a1b64b692cf089e9ee5e07afc4c6ec37e761db3c077e49c1200003006c0d024e59a19e7bda750ef378985, 0x832a11d7402751a1a0000003006c0d024deaea1d4f03d92f4cc3ee82cfbc5f92f47f307600407854f0d9a024001bd45ca34052fd600186288f24cebcb800003763c23366e1fabf5000ea36aba6215ccddebf550900b64f32, 0x8000600d81a2cefcb483a87eba19febf50010037c3a8d0d009faef4700fd40016730eebb763c5177bc213c04e584a1e0e903a480de5e9000061ca494a7bcbcd7ac1dde0000b3987d0db561394966a52a0ebde5e7bb000407, 0x30e060123f45ebbc2123dc1ada3c910d6000068c3818048fd203c198565260daf5514f19ee409e3afd400018036068123f5829cb3433a878aef0c39677b8fc979c1a7b42eca2c07832f0c12000030fd5de3d3daafd400024, 0x8330ac4c149286f0de7bdc7b485cc3163de6ffe0ab8043466e08bcde16a2cebc0546c2e9dd8d6000f15d401a30e060123f4036fd45dbc4834359f941b29252a034297bdc2d458973a8f01f69bf1ac001e2ba87ea2ede201a, 0x66abd20d400001bbb77c1b7ee52779c06244fd4001875ea26e0dba676c5259aebe37e6e9f6bc40003580d187030091fa401037b260342be17afd1a3a67eef3c4d9447bcee0df1d4000068c3818048fd200ba878a35b5fc07, 0x7a50260d21746cfd86b0003a83580d187030091fa01b788f71fac00827a41ef1232530246b0003a80601240103501a09949836a297a40983485d1bbf6d200009168f800001fa94966b01b784007ea003776ef245bcf47bf7, 0x7b87500d1635e8f78c3123827ac8de9b9798f100041b030091fa4010350691bbd07ecfc50b96382701144963000060123f480f065453c677f024df12379c75000018048fd20081a30e7506b4078330aca4c1b5eaa297a41c, 0x7e906d7ac1c7790060cc2446e58cb3404512a1493c06822f845f1d5780fd4000181ac069e21857af06c123f4803a3e04c13574a2a0441946ef1800018048fd20daf5034f1347c098264a5453de7880006b41b030091fa2f5, 0x294092098d60310040dc1c290cd9ee693ddd048cdabb79cf35dfa03788000b1818048fd00d2f53a90720c948294f78ea0005eabd20e41a668750000d603506de218578cfd57a3da2c6750b180078c0606b01a788615eb824, 0x2c6751fbbc47c1bcccdeef78cfd79540a66aa2f8542a2c60000c6e5048fd00d14866ceda159bf294f39fa800838f70a43c600058c6b018048fd20081a42f01e09b35295069e26e5516f00df9ba79cfa8cdbc400058c0d407, 0x75c61e0c8bb1ac526036ca0300006b1b7ddcfa9f5bcb402358006d5750eb9e0f1be1635800018048fd20081b034359de163d9301a15ebf468e99fbbcf137ac8a21bd7706f9013de7986140d800030359de0247e90040d81a, 0x83eeb84d4211340036a899842258001081703561582400006c0c01a214e9a0a6868310940f81f00026a0d8bc03e0000c01a214e9b6aef575c25a0cc2517a3661381b000ea1e29090340000d018048fd00d81fdaaea1e2bbc, 0x2c406c4c800031c2012000030f3df86ee2c406c0f800031c20e9bb80360000c01a214e980d81f1320920a41bd0c2f45e42b0300000c01a214e9b64ebf8560904d0d90480000c01a214e980fec9d7f0601209a1b207c00096, 0x751a1b6ac181b20004b0bc2522f40001a76a2f00001a77e2580001a12c06800018214e9b840da12db275f89a12c0000c01a214e9b840da12d05213bae17a2f20f896000060e98d600006364c1c8282fb843a61aa0000c6ee, 0x34060dd20376a61ddf909344fccb31da3aa7517a285807045e23f5513c205cbdf7d64a4103c2040001bdf2804008000335669079fa8008230390e2167faf10001637e50190e1d4000fca0b2392c6001e9bbcdaa42400024, 0x334fc3841623a6ee0e9800034060ea1bf406ed4c3985e3ef74103b412ee9b84098842f7cb4020000068d120376af49fc185335bb9e4bda0407500001a0406e901bb577e689f9bf82cc768ea99a3a8e0142ef382285810000, 0x2cd0a5f9a363a60000d20376a688ea1bf04074de799a701bcd0b3c4374f68c33d87ec8cdf5c1a28a0800001a701bcd0bbb583b034a2a347d6fd80001a701bcd0b3b577ef24c31247b0f850b9457d68cc14c0d7880000c6ee, 0x1748d9ddbc4000069e9f0b701bcdda986374fe4cebd842efd8cf149784f95f5ebf7880000d20376a61dde3d337e354ea6863b5088ea000034ed4c29877aeefe036b23a705cb34167e48d50c4297c2754ea0000305220b368, 0x1340036a89b8450846d9bd80cefd44bf7001c21d74215e90806c3cf4066f9f2bee786cd0dec1d7ec001dfbb5514f94eb3be768491e780003480ddfbb5248080ea6ee79ef70dfbd37e859ced3c47c2ef8a2c16e0cbce02bf9, 0x83d011f6b341340020fbf08430817ac1e7ec6f4dcbe47daa259a4047ee0020fbbf76aa2542c0d81c4a50bbd47ec0000c01ae10eba10af437d0806c3cf79e0038409a7ed07f6abf7842bd4dec2277eed544c063b4ed9e0127, 0x69e220376a618103bf37ef4dfa70b2ce74a0a421052bce103f879ea29d440dd9274800414840f3dd46c97e107e0e82928e511ed3f8000061b409a1b0f15e78000340635fec9e10269f23ef79f07f6ac217eebd5449d6, 0x30cf100dc1477e490101d43a4f49ef4007e875414af4dd70846ab6880cfff8599d7b301ce9000034efddac01336f950baba81d01c006ee792615ee3cb37f00400414845081e79d574cef86b9d5000080ea3dc3b5cb211400, 0x842bcded3f8286a2a069d5001050e90203a8f4a111d57a1080cebcf768e986b9d50000600d020800fd0ea3de7a5051f8029406bd375c211aada2033ffe16675ecc073aa0000d20376a619e201b3a4fc0e900003006901bb5, 0x4074810000030750e9708751a19fa1bf7b9bb8b101b3a40000c01a3a4080ea20376aefe0a1d52d04a610eb2788f72004061aa50dde1d2000bcf8fbda28850e06bc4000069f84143a408101bb577e0a4ea9bf7a6fd385967, 0x307660c8000305a209800034eea09000049009e7c0e3ab0315d09681efe20000080af8cebbf80000935fc023aa0000d8241acf085eba8d0ce984c8d98307484d9d4000f720c01f7de668101bd7dcf6ce998630ef5ce9000, 0x24d04e12bb98250885d26c8566df6af1e778fbca5c25000fedfd26c8560001240279f038eac10800cd11b3f17f9bcdc042582d03d42c2a000fc5b4bff4d88eccd41280cfbe09c197a825a121bb248f3212800035c2e12000, 0xd92aef8340d66bbc4006ee793bb0000183adb28000182cbaf80001a031c6b4980066a9a90dbb98130a8a3ebfddba40000968090260cc13d7eee215000048756013cf81d0a95ca1912d03df8bfc832a1b79be5700a1dea41e, 0xd2703f7a800827a4e090bc7dc67f790006688d85f0bad20ee4c36be8242f13621b7ff010ec6937dfbc4001473aacd5e2e908250a95dab98264a5dcf067848db78c17822ea748000d27afb656ec7683586b8ba80503e08417, 0xde5bd44b0bc57686c94bf281aa206aec983dba5f06f5001bc9d46f5ded049f96fe784fb894a01407011f7bcc293bd40020237dbb20f0d651103f7f00043667e07bee1ac80b766f600061b5f4121789b13521b33effdf7686, 0xd20003923820320640042577aea1d36f1deacd4a3e90dedc004ded582e355d48d780cffd5da6a85504a15000750fedfa68675305f7d7067a1bf90cc0ee000000c368dfc0013621e82504e0270657305dd48d7823bd8003a8, 0x7c7b25d4f328310180f820de6e0377ef5de4fbc6b40f842a2779000751b25d4c18e64cd4a3bdade3059edc13dea003482f4de20000d0185e6e99d4c06512efcde9b97dafd6021d93aeee1e13ef289b30a3bdc174f300cbe3, 0x466ff1ff6f6da108db4c0f7fa8637b0003aa092013cf85507e07163de4da543423dec00200334175059e04133ae2f379000048261d742085400212ba6750ef6156f246c2e9dc986d7d049363ffd0cea608425000ea205405, 0x804f3e071d5de4ae54309681f081f8c19e086ddf2b3424cf8b763e20000680c3e27c40015cf067c45a0ce3ba7c40000c0dae080006d16876a764ebbee1b4000122f5517043797000010941240279f0a9fd3d481c755fdc1f]
private def sub_c_0_1 : List Nat := [0x50ee0377be5e00f6dec70a30af88003b47726eccf3d4e140000c6f6e00001edc212d1bd8003d47f507e09ed55ea07dedef3dddbbf79000049009e7c0e84af16153d47f5bdb803c17c5041ff286de7081c01b77c40017a824, 0x177c338d80028e5a1dcbb4774673860007c4ef5d442503fbcdc06efda9b41ed6bed61083436f2001c01ed8d6826619e14167e44a59a33546bb504b3ee7de80f6a00084a090eac0279f039f16c9135bc9d742a03f08379ed0, 0x12fcc79b6c94690a5fd3694d9c0dfdf03000061fe3d52c5cd800018806aea0aa8784c58b434297aaffd1ca6c812fe90bf31000069dabba4d6671353b47f425f9800028e49a01f2c001aff8df2b0000600d16876ada384426, 0x13285b79b80036750e968f294cd6093db8349b11d6d03a4000120991723580dba6750f080fe86d922f60c09b3a48d379429e07af9ed7313726f5f69d2000f6e0b14ae620000d0186d100e0af2b750e98b43bae58a1f983b9, 0x48ea36a81f701bcdd309b1aa74b430994d685dffbc22ca758000182ca594001d62caf24b2800048ea06a81f13206c6b1d4785cc604bfada0f0f6a7037860011a21d42f026048002948e9eded0e62000123a8d0d01b6a81f, 0x48ea1d309bdaa354e968680c265ee3c33acef5dc3cada8614eb000dd8808cf4247afb5000412ddaf280002474cea04ded5786354e90997b8759fd6d07b6618c3bc97ae6ecce3c27947580001a794f28003bf7944a5e5000, 0x3a69a9ffefed642f1eda8937abd0dcc047eafb4e980030e615ebeb200101a0918730af5f593f23a659a0b9d3000f0cde9b9799ac80001ad64f0c00024751a19d309bdaa356030997b8fcceb4122ccfc944ef1808f18eb000, 0x7e8758004123a4091d46867e89b010c18132355edaf31aa000123a8d0c08611821000fd20c2393a6000123a8d0ce984ced5136355ee1d23a6f68c2c12ddbaf9ffa6a4d7abce9000048ea1d309bdaa354e968680c265ee1d6, 0x7bfbd80001a031051f8421d928cde2bbc287bd9edbd42ce61dfa3dc12eed8dfbc1e16a2cec9d7820f950bef6000ee1e12f4da1cc535f2c812f579b00074cea05f41ee63cc4003a612ef09f76cc375cc400018e10ea36ae86, 0x78225f8f14b03236a028190000680c7082d0ed5dd1a06d1b2601426e6e2fb70f1e28cf30dd19c780ff013216823ce000382e4c09813000031c22140dae6e0000c01adedc21d33a817db2780c1c83626dfa239774fc8b4149, 0x6d036b81f2ce19cc1eabd0812f4000018034ed5dd3687a025e0bb693aeffd363fadb2f400001a0305a1dd26c76a6838d368decf9798f08033079e93fa2969addbbfcd9285e010da0000680c71a7ca5a1dabba341ce1e2bb7, 0x83835400024751a18e94187e90485e6ed4d8680e98211aa588b1c0450a6e50e3e7042000b14132c40000d01876a765dd368e102e4eb3a6750f09dc26cd0db54b141817c8e5fc7367a0a1f67c1157658800018034ee91cbb5, 0x3c001d33a817cfb1dc3df79461ca4bde7d7064de1633a8000120d678406dd4413253010a51d4d920780f00003704c120d67844a60214a30c2f5d468674c2645f7311aafba0f3da2c60780f0006f7c980f01e000fd0eb09b, 0xd0c74a0c3f403d08f7f163043b25dc01b3a9b28df6ec7d4faca29d4000084123a8d0c74a0c6c97e8078b1c1377006cea419376faf763ea28a07800021048ea3431d2831b25d30be7e82657a2f303c7520f186294f25f59b9, 0xd7ef3dfbbf63b26f5f7bf60000606c6d9000ea784c09471b3c0001e8510240001e7faf400001e84e75000018750f146c1d200007a010210000904cba8d0c74a0c02103d08f7f1d430cf74a4c04252f086b16503c000123a8, 0x3d0839d800e72bd39d00003cfdb9c80003d0539c00003da439b000829b25d43c53a5afe154207edbdb480007e105179bf6d928cdd43bcd7e50e0f3dc296fd8002f3845051fb41883eea75fbf60000680c2f3844fc20a690, 0x436001c172604a094003b8785af891bd5e7e002121227abaf9debb8343cf80001f173bf8e93cf7fb03f996d5753c279ea1be7a001d43a680b0405f686831cf40001e2c9cf00069074cea04dc227b8590c2c207b7bc4b2000, 0x50907dfd9a08244a4a5404e7e00210c227b4bcf9f000d7db2b7619a7f66e210c2237cf105ebc4001061d4ba603eff5ff26c4d4f4dfcbfce7bcfb9feca436fedde9b8d7dbb9e4a1b001b28d08964370151c41604b02ddf0ba, 0x74cef612bfb7882f5f9961407d09f716100026d9a0be175c1a0c413d262f3a09d87dfd080001a031c33a0800437cff79b807c9061d4bc281a66de2029e800010df3f46885e06f3f000f910dc18752ef75f3c478448c5ef3e, 0xe87cd0b080017a07de2700e86593a1800d206f57abef845afca26f12c8f68b2000e86bcded420d7dd0c0069083007e113dc7525a75fbd37de66ba1800dde48f79bc40010634309ae8086df273fde6e00cd40f7530415cc0b, 0xe880039c01fe76f686beee788ed3a1eca1ae001e13e5d7fd0c003bd77066fa0000e71ceb9dbcf3a5bfb9b01f7b5afb9e02977aee20f9613366f9c03c3de685b9a000831a184d21be7f03f79b80e805851a21d33707e093b8, 0xe8648c00736e7007f9d73b79fcd3776efde7d00a26be246f1206f46245c7de200003d08ba3000e6c07dd4c06788ef5dc19b701b5379a167880039b3a9830e9b9c01f1afbc7a2745d27bb9e23e57880000f700e8a0000f421, 0x789d139a00078848fa2f2e000f13a26fee77ce00feeeddfbcc91f40e6885dea42a50fb99df0203346ede6bd924461e088bce5c48c0073803e48c14eeeddfbcf9b74381a66c912167b3cd00001fdddbbf79bc4e89ce091e93, 0x212f7d19ed5df1009dbef436ee03a600003cff3a58003a5af86dbdd7760700e0000300700e000e49ca00e01c00104db4c12e929b3a500003cffba4800847bfba3bd03a874fa4000e6874b6abcfd93ceba380003c86f9d000, 0x76fc20ec3bf7d1051f8420d7e66919eeb700f5379a1742d035f4000031c21d772f7a8f7dc074d7d1bcd41a17de90377c6bf7d0003773fe7f8689e592730b015e4a3633d00df421a7d00037774c7fc6891dbcb7c649fa6800, 0x5070935fc0ede7065f2bfc434f5209926825bb0ce752000ea0121d281dbcdfe750ea2001fec0f431d400074e37abd44b0bc83c8d85d3f37a476893bc0e9e0020b3f246bd38003e83b02f3a6800030068b39686d2da1d43bc, 0x75c090e92187fafcb7a2f504bbe20aebfe87030cf2367f5d54006d5750eb8e920337b059f92354d49ae0abfa04dd4de075400025c4dbc5ea60036aba875c091e0bb7ea4a0e1240f7a3d48006d5750eb812380dfcf05dbef7, 0xea2a0fa93a875c090e96eeeaafc5fe6f4df1affab09680880cdebcb7e4681de3ff2d3d5d4341e7e68e3aa8007c6f011c7537e7d5c002ba572a1606c0c82ccdbab000701b57a8f52ea82585e124eabbb3aa800572aeb6aba8, 0xe9507fac71deb00038ebb7750090e93fc7fa9a9ff3d62d3c74006eeddfc77a8f1d000078ed758000749fe3a875cf17a6bfd4d49afabbfe7f4f51fd9da2c66811caf317bc1a0ac0c7802e8ed00036fd3faac03eae001c06d5, 0xe180000c01ae35c6de13a62d0ed5dd36882909a146d5e18da44bbf44d8feb99a6b7f9c300001e84dd6c0001fe70f1091f45053d6800748e94f4136709e92073a5f5882a26bac81c000f40ea235eb2001e2ba8e5d056118bb, 0x3a8cd4a575b8242f0e96be475b55fd9d34d88e4d03e47da858ce709773b6786000dfd04f95f5b178ea1d374117502786369e18003adb353a9ce37c021daafd211f0c7a88dfa5ef4e34859c06e7e180000f733e340000f70c, 0x507d78006d57c8fbddbf5c833093ae800daaf47ae000750749e2c2a048a0f99f5181efc9c021c36eef1e8c247a200144a8381fccc003a874db545f41fe36001ea3fb039d29e842b4d8bcf8496383fc335ff1a000087ad70c, 0x778361e5be630e496090bcdd86709280003406101bb5040424c3bf4daa6dcdfba878bbb9e93ae1b0f79ff98633af246c000ebe2585e2ba24904fa1eec7a80740e8006f7c9c0e81d001064d074382486a09bd4ebe0020c406, 0x79e7539980083fb54e975d36ef9ba6f5f76b05a01b347cc0000f3b576a0000d3b576a001fbc1fe66f06069bd77eed494aba7a90390ea177faed4006d5ea5d57a6f5f001d7892be6000ea0121d2701bb9f040ede6ff3a801d, 0x7a1d653609ae13cc4003fb7a9cc7a53d04d9c276809ae9dd6f98800e5d0639970ceb7d8398f59033cc40041ee71c6df3336e67d83b0f62ec0000109d4827a4e093e54d685fa5f62000f7def14bec2001fd3fb477d80006fe, 0x7a9bfb49f4be63cc4003d4e5cfef98ba8eb1d2a0c761827cae09019857cc4004187a1ac4e9f6100007b48427809aff64a3379eff5fe21cd62f04ed6b1001d29e871d4d8683680bc17b059f294ae94001fdbd4e6305611f4a, 0x3a5d2de2ba8e94a0de0f4d36fd5fac6bfec20036a9d2eab00fa93a875c09213bf56686fdf6758001c6b98f4a6d3d280001e433d28003fe8208650c80003dd439880003d03b8d0007a8fec0e71a831cc5e8163856bcc0e000, 0x7d6ae95cb34819d8c003a804874b5ff04466075fe01d001bb9de0d879661ca58bc7dd067820007a9cbb6a9d21b5d7208bc1eaa6dc6d0007a9cbb6a9d2e96ea209f2b8242f1353fae93b43a9f04e3cf98a58da212368006d5, 0x39b57b0f543a436b49f4b82af413574e7f4bd40e0007a9cbb6aba878a74ba5f611b50545dbe27caa0faf0bd822f07aa1b724bd50003a875c494121d278ae000ec26df02ef7a7047f9d8e0c9a07cb0490d4137a849400096, 0x43c6ba1a1aec80010bef470066fa1be5de08dfb1800e18f53ad75bdfc748ea6d5474f7e093f2de1bc000736eb507faa00003fbf8e91d47a1b54e9ecf75db640e26b474ee60febe66cf7e0496929236c5e71e1b4001ea72e, 0x30765dc70879a75d01af37f1043b3f68ed3bade0ef7507afdf7ef67f00000c708dab05364ebf7dfda4003f48308efb4000030ee3843bb7b0ff84ba1778afa44da167e9d9c001677d0f7f6af66001d8f79f6470066fb2800, 0x2cef4de71a2dec0000d3bf7e8689e770b822fa55d6f6001d4dfc3b637efe0002f37f0edde609b374ed9fc000035c2df23c1d925276ac1b7f00000c1686d0765e6bb8406804ebf0879c59dfc28681cf9fb3a8b43cfd1f3800, 0x2485a1dd897e14ed1e69ba7f00000c01a7cefe1df9686d1bdb8509774cedb84098ecef7cb3f0b831da1e0c11d92a195d4268182ecb400004068884bf42cfd9c000180345a1e6bb8dec6ffb4bce783c2f7b0000305a1b46f6, 0xe10ebb85a84785a4e0cbbd794faccf145dd836800284dd3c2c000dae97d6fac81fdf0fe3b0925e1000010f5edabbd9e0c1136e4949280003dbdf7b000e96071fc3f8001d5135c12ecaf4209f667bf08cc3bde7ce25a12411, 0x3eea36af32d93d29b4f094d504b744137beef5dc284ece8de0cc0d46c2595dc05ed00037f3ae751b560ec03dd5c20dd9d8371bb04b0bc249d9c0001ee11c20003ae784a1143c0ee100037f7477d60000f8211b5d2fadf59, 0xdd8f98b401d36f091db96800007fb43ae1b4fafa581c4d704a09f66ebc5a14181d823da4006d5750eb9e0f4d36f0180e81d0002580ff6875c369f5f4b0389ae09413eccf7fa414384861e08bde7ac490b4168000369f5f4b, 0x3e369f5f4b2d0f4135a6a039d25d73a9751cc80e0001b4fafa581fed0ebb5f81c4d704a09f662d1067b23e543504541bdfe9061def3e72d00006d01fed0eb9f5f4b0389ae09413ecdccb5f896ed3c6bb221a572490cf40c, 0x135da44b2ba573d0df599b6d2f8a14f6a00007010ec9de6e03b44197de668ec3ffe650a7b26f2ed2000109d2ed1b27b4000dfdcd0e96d51b4085e7968752585f5abbed00000f4107d60039a41880dd70b400003d03c6d000, 0x9b885a04ed9db40014271b5bfb600002c508a1000e48e10a1142001c9dc12044080039238221642c00382e4c9b937000039cd37f75a246f13a2f36de6e00cdf40ec8fbfb519ae9afffb58000380875ff68e35bcdc06c9, 0x6f678cf1800708bd97b000e4ee1110220000def941cc39800103a2431768bb78006f7c9cc598b001c9dc222444800393b8240e81c00016564ac800382564ac800016548a9000382e52a915200002ddbbb7000709ca58af6e, 0x4e29c400728684d0800617b3e733b90006f7ca4ee9dd000def9472938c7180037be4dca4d59ab000de80ab98285db9c681301f69bb79ccc2e8817b5e3ee0af087d72ee20039238221e43c00726578af0005a6b4478fb8000, 0xe4ee0b94a0a414001c17264f9dd400382e4dca53aa75000def931a734e001c129953200393a3c47800393f2947e8fc0037be4e627ba0006f4055cc76e02603f1baa4565dc4d59c63bb87bb93425ed9370d271ee6001c1726, 0xef800389f14e260000b714e280000b713e260000b711e22003bdf0fef600394f0fe1e0038777b001ca78770e0009d7bcf7a001dd505113ef1de400776eef5d3bc000e4ee0907f77001c91c111beec00392382e5244c89800, 0x731dbbbdf10e23c4b89ed3d9bdf30d77eeff95b9b7344edbfbc06e270d8bbc08007298bb63ab1c5c0000f780f00002074204ffe0000656b8c6bbbf800043df58177e00007bbef7d00100b1f31defa0000f77cef80038ae3c, 0xd9b9c2f1a20ee88fd1e7724f6ac94ce4a398d0b05de642269f79b80ef5e04e3154b45e0bbf77fcadcdb9a276dfde039dee27298bb6b6d85a8b8baa276001dd7bc782001c93947292a85500001cde6e01bd01302aa655927b, 0x424fc738000f04a656a62e00089cc720ab44b500037be4fca4c718e001c9dc272944e89c007274909200014271b79ab9151580003927282a254400726e52b013d8006f7c98d21a400007007f6dee6de80ab98edce3769813, 0x804f3e071d578301a06aba12d03cec784000deb69ecd7280879b6c95aebaba8dfa7e8a8fa6bc1546001d40243a5d4607c0e700ae55d400e86cda0b2857e3057a83e2337d44006cddc7e07c1800da6e51caed8f020038d27f, 0x61cab9c683ab951800e48e109612c00007366a11ed0085bd6d34a99c3717834c8a8fc2213500269b4c1880ca0509800039bcdc0021753d039972e500001f5a80426fcd09800ed0085d43c5f09afe1528183fe1000024, 0xf02e53c1a64db0a8f38639d5c27bc26954244795abf17ff81debbb97d6ea790169855e15623def0c0007e159f0be1400517a3e647c2800030564ac8002103f07e000dadb61cf7840004204f09e00007b1ce39000061a0e70, 0x135d590ef88000ea0e93c5855afc123f77a307d0ea337a687400424750749e2c2ad7e0920fa337f7e1e091a1e8685d0ec0f43a000a4928809e1c006907eefdc0001a7eefdc0001c01e4b366a11ed1c6b79b80042691bd6d3, 0x578b011e604423da38d6f370008769a5440e62d122d402a9213d9a473050bb71c62a9dbf172a4ee484f3a3422a3806cb786dc5b910911e4caad9f8bb9e87e21d4740501a4df58da573e240001ced1c6810ebf854f53498da, 0x4a884410f68e35e2726b422a3e2b28e01eeb87952213b2de1b716e45448488f3954cbe2d5b6137e2ee7a1ba711be22a23a81f6234001081f63ec006d6db0e5fc5800edce6328f72eebe280001cd9a03fb6f7371ade809a76, 0xdf1b9c006e742cd9c006ee796a88006ee33cf5cc2bdc7966e93b000dddb5212419424685e5c127e46f0c31be7bc6f00001a6ce8480001c01fdb5bd01573050bb738dda604f66f734ec6913dabc5809211e18b40e893022d4, 0x56bb8d5a80040e9c5607730000710bee77e83637f1d2e69b546c000038fd1ffa6b825d975ff4333667b776ec30aa886c752e6dcedee42980ca2fa9c0c7760886c000039ce37c3aeecbd940001c42e859b3c06701cd919ef4, 0xed5c69bd369e9afade0ab556fe0d5a80003de27c600081f0395d789000073b53c5de6e03b419bf10f8a0af88000073b471ade6e0010b7a751d01406c9e5cfaf992b912c368ec6937c9d0d5af8356fe18002b5dc4ad4002b6, 0xd7fe215af8fec8ffd1999a7dead40001ced00875ff887cbe33b53c5854f5209c12e3449b973e282aae84b78d467e39fdbff03bcc38f14b255003c780003da4119909f1c003af429e64f89d478d001da010f86d7fe21f2f8c, 0x42fbe3ad9d4de8cd5c03e5337d8c0015e2bfb936c80003057caf800038ad46c217f0c509c6ecddfcf3f6cf34df09f9d76f4aedd8dc03b96ce57084ee22bc5700001c42084766f86001c9dc12104200000e021de7da1c0786, 0xde10245dbb923c519df3cd403e440001c212eb90bf63d7fd0c4d19b378f1606bc1f202585e14982dac8cf1877f3bb1fc80082c490c34037bcbd579f067f3030110ba776fe4003f1d64f7979eb2001bb909203797e400001c, 0xee572ee65f4eeaac9baabccad8ed8ff92001af771f83761b8b5e800030740e8000210414828007db00ccf1247aef5c0001e80f01c0001c2b8ad46c217f0c509c6ecd4fceb884d76db257b713f96d259e090bc4d7065f2f43, 0xcd2d18006e26f5b93c5ed3d9ae579a369eb4f139b73811bdb9c6813d7a03fc95e34f6af16018b44998ae83466ed9373af9363b9a7c9000030d33c980003d9d73a8006f5b4f66ee472bb5c07f6d02ae61c6813d7a883ba23c, 0xeeaaf32b5cc000deb69ecddc8e576bee2e68da7a375ae6c23407f6d02ae61c6ebdf24bb1a35e3441dd3b95cbb99dd559375cad8ed8fb46000deb69ecddc8e576bf6e027af407a7b578b00c5a24b9f741a3385c9bab3c9b1f, 0x78848f9a3dbeb5cefa1c0d6d259ccdc19567b53a33d3dca9d84b407dc5b9092185516eedebb95f16414e83be8185177d6d7044b8da331765e5029358b16ae834bdccbc781d6215c00003fb6b7a02ae6009a20ee88f3b92c0, 0x7d1a19b4c22136fc0ec19a37eeff773cb78049f72800f0c509c6a7e75cf9abb41f80b05cdf91f54501c0001c56a85cae2166cee037a3d7d7e8ce0695c001ce37c3d70000704695c56a3610bf86284e35bd6d3d9be479c736, 0xc098ef01f2200181b1ed71c040037ada7b377239411bdb9c6813d7a03ee65e34f6af3342c069662d125cfc9b745a3dcf000061a3b47000509c6b2f283a56c6784dca001f46866d308b80bf0dcaf910b28b820fc00001a, 0x2b8ad7c308d71adeb69813d9a85919c0681af915a19adc7b937736572873f6b6d880ef139a3dbe8bcec107467e0761ea2a212d0a97128730a49e01f0a80a52372dcf63ac7bc8e955d9e4ae898b34f7d2038006eede75c792, 0x2b8ad446ecd80f747722b4e87e51e2123e69d16e7c197b309203800f0c509c6a7e75d5d9ea15ff28001e7f86284e3559dcf4fceb884d767f657b6ac11782074dbf55ba20039b3c4247cd1edf4580c59decdcf0000735fbcf, 0x2cf08fca80003da41d43a617db2614402df036fcabb8df709f7f166846bd179bdedf60000f6903a6525ef9b85e8e037def47fbbec0001e751b25d30be82661a13f95292f778faf483de540001ada3e54006d536ef06e8800, 0x7808048f800dfc74bcaed5f2c003ca9d4f2a0019b4096cafd0e9efb825e5400163d63bec0001ed21bedd779582661b58949294cdb8fc1ed620000f690df6eb9ef987292f7979f9584fe1f5fec9466f3de0c233b5e54006fe, 0x12cf6a10164245b29e615c00108607a8980e0000f421845cfb8f92225103cae000038ad7c308d284e376695c80fce1eba7e75de537a5767a9b8f72380e18acee8bfb83fe54cd796827cdde0f5b8242f05f6e1e3c5188fbcc, 0x42c4a00001e7c907df79b8215bb9e4a16404426121da0000608510a00042a016c9e64f906dc10576efe079d9214001d43c53a40935fc2a7eef460fa1d3b5c74b200003cf90c341303f05210a1d134e98ae0db830a2603ef1, 0xd6208c0001ed21e1fae3d32c7ac49400003c61a09be42b9d709441880509ca541f7deebb85ba874cea7771653b50a1ff4267faff011823001c9dc20230460000f3e430d04fae4182c8269d33a9436768a5404250aede9c10, 0x1785700001c77aea36aba67afbd1c070b7f7c30cd71b83e08e0492817875f49bee2500000f1282500000d128250001ea6c917d05213ed57f7b451cc1e774fc8c31495e6f749400003d04c11e90250f0764ed584e525e9963, 0x1b417982582f02c5d022772f4400096808680a541277e0000f21b436003c4a1777a2f50dc0477507dfd94a3410490d800f12a1210c205e8ee8000bd253048d03fb508a2a10a1b0010485e1a03b40000f73f2c8002099d8, 0x750ad7c314271bb353f6d5aec5910b1097e9b67a03bd7706f358800038ea0b221778466dc06f47ae8d364c0d2c80000e3a8daae99de928d93cc9f23a9db2f4cae1643b486ded40d2c80000e3e47a6efca518682cf75e8bda, 0xd9a8b932ed1dc665ccb8006f404fb991fd6203fb694271b68c992245ed5cad02bcee978f68800e48e109913200062cd3ac0d620000e08d56a47f58f38e6cf1091f34e8bd6ba03bd77085e0cc0d84885b6a3d3e7847c0001c, 0xee59c7075c85642d38eb316eb52ea00dea96001ce395d5dc74001081682d00001ece39c400726594b280010820841000123788f6f9a6fe8322589240328a615ee73b11adeb69ecddc5b90a0395f16741a36d75c6d180001c, 0x441dd3257726859c7bd61ae6e001afb4bd8f9c40031d63de4b12800038deb69ecd729b636b781eb50339a6fee76f139b73823e23407f6d02ae60a138d027af4992245ede46b9625578b2af1e5ac9595bba243398d09afac7, 0xdb096b6b781e71d0fad734789cd809f7323e237b738dd7a05407d4bc558979bac0e7d9892423c4f6d1f269c6ce2d2eec601396d2c0001839672c005efbe88f39f0006f5b4f66b94027dcc4680feda055cc76e71aaf1655e3, 0x23e23407f6d02ae60a138d026d2d97e9516be134ceaea96af39bde32648917b774a4bdc86f2b2a92d2c006cd208deb69b94027dcc0ab98edce3407ac0e7c8f29f0de0f953344aa4564d7fb7e1e38d52c0001c6f5b4f66b94, 0xb17b5f6c526da2e81718b562fa5ee6607bc6b10a28005d8bbf7134b000e34a157668c0000e738e69bf891bc47b7d0e0c89624900fad40c30af704dbbb045cf2151456f4d1bc1b4b5de514006cd208debc1ed3729e07ad40c, 0x4c9b477119632e0000e75ae6ddad0b94581a5140001ce69bfb9df5a246f11edf3811a509c6b7ada7b350ba16e8666e0ced437825892185778f4d3b2bb806f715173c802efa0609b1b0eec1119728ad19a5ee3f06e54829d0, 0xd7ba5b55b74d0ee9f456c870ee29b9f15d49b15bfd4b000cd39a6fee76f11ba7205fcb132d401001c817f2fe001c81ba374000f50a138d6f5b4f66b46696bb34aee2f02e52c6784696001bd6e3f06bb77134b00007366a2e, 0xe76b87a33dc2ccb840037ada7b3772395dc404fb988d01fdb40ab98edce8ea5e873f6e9ea66c8c75e4d522b2ee3878eeb42b3f8697b1fb000e9dd668ad91b1744373a98001bd6d3d9bb91caee202a04fbdf10e23c4b89ba3, 0xdc4bb79b4066d2f6df21d812d73ccd02054449e02bbd855d6a06a8777c6ee01f4611a03fb6815731db9c6ebdda3004fdae16487bee65e34f7998d9775bb6ba6c5e365d20000c360b16001bdf263646c8003c4247cd1edefe, 0xcccb03baa48448b52c6601c5455731000ae78949b154c3d8a800724709ca49b1360009d489d73c4a001bd01302ad09b064db180000c6d3d9bb61ca6e4698d8364360000071bd6d3d9bb91caed7246f13a29457a9cd37f73b, 0x77af521575a81aa1ddf3db7c8668102a230aee4cbb4bdc5e2d2cae962f989709d812c49e02c0365ebb482813ee647f5880fedae34fde87b70e9d6468ae7c1f4d252b3f6001bd013ee7ac446815731db9c680fb9978d3dabc, 0xd9bb8b7278b72abb52ced75d2c5d97e623f7c82dc2fe58978f9f774594b23b964ad58ac9a1331c7e7ec007206d96e0005b86d9c8db6000e41c86dc000038deb69ecddc8e576b923789d179a6fee765179b4066d3d1b9c5cf, 0x334a1c4b2a2806ef8c2927773014cb9fbf02e53c19cfdcbb44fd80003848de2745e69bfb9d945e6d019b4f46e7173ddebd4855d6a06a8777cf6df219a040a88c2bb932ed2cec09624f01601b7a027dcc07f6d02ae61c6ed3, 0x100cfdf434046f9df74edf4fc57480003cee8fd800038f1091f347b7d177f73b28aef5ea6ebed47ed0b3d984861df3bdc28a0000e123789d14a2bbde69bf9ea42ae77d69edf36e70235bd6d3d9b73e033e481ada4ec020, 0xe106e0ddb80de7bd1422167ae425fa6c98486f1d4c195d2ef60b3f2db2d2c95405470cd1f9eea775b45170b062ed1a932d716d733045e30f669295b4b000420580b000073ce86e47740015119f406f49f6a8666acd20634b, 0x285db9c6ed3d9ad18da2d75d7b47723177297336b6d8bc75f557a7b25988733775cc40000e096848aec84beb42cf9c0001c75c7efa76e9784e00df6f3786859e1800038515d73a8daae988f88d01fdb4a138d6f5b4f66af4, 0x75008779f1a500faf64f32700ae5f27401b457331000038515d73a8daa23766b4b82afc611ba9df2f0df3c193b0ee1e13ef509cb010f1a7bbb67316e545db45a5800de6655c06e5000070a2a84de6e001080fedade80ab98, 0x45c2c18bb46a4d4ad6b8b5b9978f0387a76a000d2774bc7be40001c28a23407f6d6f4055cc142edce3769ecd75cea1a5e62e16a10b2380785bd1ebec9e64f91dd6d145cc5da32d7b9978ebe9a44f64b3b9666eead2c0001c, 0x7c88780001c7f707d1a6fa000070a2ed5750ed779f883aae01f79b776a0000e145daaf15d434b01ee377c91f11bdb4a137ada7b37af2837c9747a6f5feb100f5ff4f81af99dabf142f079f93d437e2f5f71a077442768ed9, 0x68dcb00001c01ee377c94523fdb4a137ada7b3768a2e160c5da3526a56b5c5a0b5b9978c3c87bd3bc839b8002101e43c80003c42885000825c85e86e8826f7f908004680a5fd823335c840001e43c878006f3820e010f19a, 0x71bbe4a2f6d6f4055cc142eddb4f66a2e62ed196bdccbc75f53d92cccddcbbaf37000071a5bb583f060a288dd9a08779f1a3abbe814a34700ea1d33a9cc4878cd3fae42fadf390a438a19e10da82bcb3a0bdddb3cdcca9b4, 0xe59cdf64f8e466d2dd47513abe23a1b68f1effd0d3680000715d096db2f510d1d97e2da00001e3b2764000186d2da0ec9d87caf390bc0281d04364a86782f78951d900007379b8004251766f37da2654da346e6e0000e00f, 0x71ade9d1ed301fb3764c1fdf40a51a2162c8f90cd1da2b8619ed14a77e86f7618782cf09012a27a2ee8d13f1da2fe8cb8b062ecb944346a4db9202ad77282dae66d6db1822f1d7d3eeb14d212cb8e65c0001c11a087b471a, 0x507046e881deaaa200001c1b0f53af3d7de8e000cef6ba2a200070c7e908fb00190320000caf32c606400145751b54cbf327e84a373997000071a594575265debc09de9c6dc070ce8065c0001c752515d46d574cd2c46942, 0x252002090bce3c80c5d3cb7dc6dcd0bfb58a0000e145d92f15a5f4deaefc7afc03f1c234a138d6f5b4f66af5ea66fe0b3b666c525f70bc77480b68eec45c2c18bb46a4cb5c5adccafb81f9016c2d80000e0d8ebca2119bfb, 0x7119ec932fafca2b4b510a0ee8bc1e9a4a5fcbd42520000e145d92f15a5f4deaefc7afc03f1c50d1991f11a03fb694271adeb69ecddb25b20f3f5297011629297caeeb68a2e160c5da35265ae2d6e65e3c0e6903d52b, 0xdc43440001ede9d31c070b7a2003b19d47f68e77dc122d80000e14569665d4408d01fdb5bd01573050bb738dda7b375fec9f1c8cc94bfb42ef94cd9bc783d35dd3f9da3b651731768cb5ee65e3afa6913d92cee599bba929, 0xeddb4f66d2e7b48811e772581dd55977a578207255b6398d08f677fc1d6898f320dacf680039460ac8356b20000058f61ec000def949ec3d8001c6de37b4f68003bb28cee4a138da561eb038b566349aa29417b4000688b1, 0xda7af766bdada27b8da5762bfb9300394db1e11570fc7396aa948a01c1a75ba07acb4280001081c0380000be776519dc94511a509c6ecd1a2f68da5762be50771bda000eeca33b901ee377c9456f404fb991fd63db40ab98, 0xee647f5888dedbb34cd23b782fcc5f3bb296519e63d1e3ef7749c137d30485e19c772280caa64da36e6d88d1a5d4ac6e8a000007094f5b7822f9dd946772f5ca294b7a2cd1a5f0cec5bd1c019751003dc6ef911bdb4a137a, 0x384a7ad94569665d4416c6d3024502167ce425fdc192ce85df2c12177b85e28a0000070a2b4b2525b1ebef470065d440a0212fecb3a173362f1f49d81400000e12928ad2ccba882d8da604bd7de8e03ad80f71bbe5bd013, 0x1afe096ed8569ab5f234e96848006eedd84a5f53e1545afcc2ba88242f376ed524d0afa1a12252003763ea7c3afdd46c97da80c4b0bc2484a400415dfc74b6ac1dd92cd8ea0d1000070a29297afbd1c00a0ded74450000, 0xdddafdd43a6dabcc86dbf3424674d118743cf7c94800d7eea1d37321b7b276a98729504c84c0482dce90f28542d02d0f000d7ee9a09730856f551a1a200084b772a27bc804ce8bc7aa08d1a1a27f66740021230a619ef212, 0x7f4520000ba176e98ce80028c51def14800034494948d7eea1d36d5e65b246dbf3e430ad35234e97ceb7f129001d6f7f1d23a9b54cec12290529ef1480010ad1d19d000e0094821df1d6f7a6fe7a0753ac42b4744a400129, 0x3a859c5e1d87c9049b4c0928dc785dbc57afbd1c000feda509c6b7ada7b34ca9ee3695d8af6e2dc97fca0395f17b5d568fbb574a4508e12901ec71e5b142001cdba0d3c520001081c2384001292904a40014833aee51ba36]
private def sub_c_0_2 : List Nat := [0x3a885fb299b2ceda5b3bb98242f204946253c79e699f143b44a40b64cbb8edd5b21654ba958de11a00007f6d284e35bd6cd68c23e9752ba4c2dac532fdc5e06dd5b21bc2d80010811e23c0015e281b88a4000039d7b5fb35, 0x3874b6aefed92f3cb0a16213be89170b508281e13bd2ca28000234e87bf8e96d5d9307e06a16213090d09be7e42800001c69603dc6ef928ade809f7323fac446f6dd9a65c5075e76b07f5fbd7eb7c337a0bb66af51efb80, 0x28a514007265ce5140001623e47c0037be4c6d88f80002c2d85b000e4dca56a8b6000070a2b6811bbf8e96d5140f5cea6f4701c2c50c1fec0cda048b2212f44b1ebee3e234001498242f0e99691b7c7859000de0cd450800, 0x37c003947296746d80001c042f5f7a380e70a0ee89a20000739c021250eb9ebefe3a5ccf6a8a183fd819b409164425e8963d7dc7c59000039bd0cb800038f5f7a38025085ccdbc22500000b1612c2001c172650458400016, 0xe4846d07a0f001c99c17274f883eb6a0f00005928250001c9d30a50001c080aa3a000058cc999000def939993320000b21e43c00393f294a08780001642a854007277048550a800705ca547a12000058df1be001ca394b4d, 0x332e350ae1cb48711460006f7ca0e21c4000e09462850008e809a5041e95930a7cb806c8e65e1504000d69c8bc09f00037be50720e40006f7c98d69ad001c9b92382e4e9dc8aa0cad8984000164ac958007274ac95800382, 0x6d00017d310cf8da000384e52c4188000709ca57d2fa001ca394b486900010f2122169b9021b637c718aa23a50494142a8c5eca3c5b145674d2c005e1ae8cd99d000e49ca0ad3360000591928f000e1393de3c988c919000, 0x5ec4c9478b6ae069ded23a4a0516ba5e166ca3c0019942ad21e7de27b4000d9a7db6cf3c00382e4c9f53e8006f7c98d99b3000665c6a154208b4ca5a876a001bdf27328650007277088b51680037ddb9b4368000d20db368, 0x43ce350aa122169b9021b638c55147a82690da2f12d13669f6d43da0249417233a50400168f0262cb5972327cccf680038464ec9c007265c8b90007265acb580038462cc5800726e52b456880043c9b9021b637c55142a8c, 0x655999f08006906f92734b6960010f1b647f811a5800e4fca52724e00058490d6f51e0000b12124200392382242484002124dc810db1c62a8855c6a1e332d2da436876b789412d13669f7b7da87b4049282e4674a0800199, 0xadb0ac007277088b116000e48e109ec1d000810db1be4dca0af191f216a3caa3486978110822d3296a1f0bf5024a1605e3d388048002103296da0580016c970a2b3a7ea00393a5c4b800393729708053812e75b6b558ab1c, 0x21022845000136b71630d9c1a8471f27c00007d17211804f8012099036359d33a8785a185ec1880c26f47c1c78ccd1edc1a37a6e5f689b000986e01904f89840037be4e640c8000326732f0d45000def939933260020ea2c, 0x2a8b716308a4f49e108dc0c1a6b8120993ad571180c969db91caab4a9c9e80001869cd3800108192324006d337c718aa5bbc7c6b81201b1ac2e4eb5c0acce99d43c24604685f6e2dc9b5e052b64284613d40884af493d000, 0x7ad0946680038c5500fc144f48441209919a9f1f059c39235864b4ea72324000186b29f00010819a3340025c4bbb353d000da7b34df27c4f407d17211828091d33a817da186af2a461bcb722651aa000df6cdda69f08f9c6, 0x27855eb09f842800369ed73ea7e3773cb3f00009bed30487593e1c974cea1186d8dae2f98293c7d9584fc1c90004df69ecd62f009f00241327593e1c91ace99d4230db1b5ee03c217db8b723052790290a2b6ac24620419a, 0x4df69ecd62e8a066aa7b807250a3ae2aee54e5959dc7b92b131a460acd9831360d7e9f741edaa6fde08cd001b4f6c6d7728c149e326ac30a0fc1572ae00369ecd62e7249bba67502fb6ac28752fd1186e472bb636bb05, 0x3f0ea36ac18e1256084a6c7fbbfa133fc45e33400154ae06f9d7105a382030697eb02e1f645fb4c07e000108100200000d9da7b35ca9cb2b3b91dc562566e51d730680db59ea41f2afb55fe26b824ff5f41c9000061ad157, 0x64a9adf2c127fa86a08be82cfb55ef9f8001b4f66ed8daee53711f8dfc74a13bfddaa74cac35b212ff9361f8001099fe22f3f000108ee53920009bed3d9ac5d141c64748b0c9da6abc3346cc02422a9ee01c9db0e53716e4, 0x3927e0121d61b29f1d4230db1a1b6aee4278660b14237bbaf8668001b2091d43a617c758b11635e6bd20f2142c400118b14bf6850003b877a660cc000da7b358bc0254f700fc395396567723b8566e51d76d67a855e133fc, 0x80cf05981b73fcfb09e000da7b358ba2847464cdf5e328a2d8e31541ab66ef0352193008fc2111920020c3f44603640015437d78c5b57038c8e8a2b3a45864ed376ec399299b6d3d9a47f3e63d1ab95acda2862f780648cd, 0x66c64c8f8b61b23272b0d5b6c58c9e2dc58c2e51760d1920000f96245d050b1800d9bb4db0395dc8e53388d9dc68e99b1bebc65148f8b662e326db13c2c505064800132551a4b5db38588006d5278ea20102427800141ed5, 0xb37aba979391d560453b86d8e97c84d434b69546cbd4b81534c018f3256dab0120240001fe22b41d00c6c80021024048000e2a29053d231aa000840a714e000840a414800366ed337d78d1d145459929b0395dc8e5338ee3, 0x37d872f1954172357993a8d7eeb87e1204a89909e195ddd57053b86a864800025472a47c5b1be2a96d908e3ede6b71ce380b37782ef19b2b2f509e0007503f1d71d278a2e5ca39538d6988f8b637c55306bfc5b8e7048656, 0xd2a424c191d2f4f59eaa66306000840ec1d80008f8b65b8e732b59bd5cc1aef1f63efbb1f513a31e000b1a11b6c600006f432ae00b1800729c544037770d4b763a5f7e9b5566ba8d503cc9e0002103cc7980072871ad376e, 0x7fdb1da535e39ce1ae0ec6ad26608c1eeb80460006eeab8660001097e9b577bbc180c6dcff6ee7d8f2ca599200047f7c402300e51ca9c6b4ddb8df61c16c552db2a7b8063f06f15100b19bbb86a5b66f576c71d8e792fd1c, 0x7514f041093c20208006eedde65779db64224f00001f38c552ce198dde65779db64224800064a7299c4aa1bebc62dab81c62404f08c09969275ac0a64230000e3394ce24f37c11f16c6f8aa40230060f06adcb3664933a5f, 0xdca654b2b9ed2ae5b6334a7130897ac217b7bfa103ffea69992f1967775a0c28820010500fb95d33ab949371c6424f5f829cad4c780165592fda10165000c5d91e32126001fa39523f6dae5211c7dbcdce380d3277aef6bf, 0xe23c4b8a6d350a810db1be4dca0af194521683f6691f16ca3d091c62a8ce91619349169bb72fac94cd9a161c2655c0d38cd6c0e5771ee4729b5b388c923007cb127a4c9051fa0d524029dc351ea5bb1c673aa279638411c9, 0x240000e3154566a055bd6e820575a535e7b95a7631b06a77808c0004086d8df26e50578c0923a28a42d07a8f4247194288244e336d11c43c7872d33981040017b0c9c95698e60cd000e11838c90000491d6dee39c3b87f10, 0xbc0574006cd7299c51d33644e5500f96282835748406231bbb779eede76d959918001b35ca671d210620301f474cdaa29c62a8462db1ee38ee02ae6f324085ac7602522460006cd241b91caba570fb2090000728e91c36c7, 0x37d78c5b57023e718f71c7ddce02f02dc58c22b06dbbab9bd1c36f8e6429ea6962000e533895444e6faf18b6ae047caedb63dc71ef02dc58d836dda8342cfd0ae800edc6fb0e2272a8acd5bc02820355a535ec7db196e353, 0x51f87113de323e550aec062c56d8c1c021abcc996e3e750b71ce6bfbc1778e59620006fb05de316c5513f56e23a596cdde02aa60c003942a889c5b57037c7196e2c61146bb06d5c701bd1c36f8e6429ea6965000e50aa227, 0x38c5504cb49e2b604cc1911320011d1c641e6faf1945a8a98409f0ee1fc4388f12e29b376995416d0aed3227674921a160b6c0e57726e3edca3f0e132ae069d9b11f230589a4a7ce2a662f01ae2c4000df60b7299c5caf6e, 0x2a82dacdb9470db1dd576e38c9f959d6e80c4dcc918f36041052d3eb68378ff3a6bb82f8c78007515346f0eca7c6c00073214f534c900072aa3cdf61c2a87b8c89f635d6db06e56b36e7357306bbcc5c9bc02adc9f8c1800, 0xc959c7b71c631f6d8e3992506fd337a91d24dd744263824ff77f4137f908d15a5b84d00dea09304e09c00382e4c09c1380070db1dd54063246c0820a5a7d6d06f1fe74d7705f192000b732b28f23e242978a272ae7357699, 0xab848013ef3de9be1156562ca85941bf404e000df5e316c47fb7183c17929ca67172aa3f0e1c62a9835ce090d33aba97827805cc853ba8a3c3786753e04e000df5e35b99594791f1214bc51395739abb4cb9470db1dd53a2, 0xd2aeaa923962abb19a5428152e9879ea86d4b3737827001b351d20f38c6faf1945857516d32274c3b4c0995416cce92464a68582fb728fc384cab81a7e1dc3f88711e25c50b10996c0e5772394ce3b5b71b3623e60f77380, 0x7e0a22a15200366a3a41e718df5e328b0aea2da644e987698132a82d99d248c94d0b05f6e51f8709957034fc3b87f10e23c4b8a162132d81caee47299c76b6e366c09c6ab77e2a201636ae70d4b6cdb9c73db1c7667d, 0x230003669c647483cdf5e328b51530ed38579280995416d69913b3a490d0b05b6072bb91ca671e1dc3f88711e25c53b728fc384cab81a766c47cb109904f0534801f15235603191ddce02ae6f3240acec75b652271f3d827, 0x7299c76b15444e6faf18b6ae058b2b0d92bb780ab9cb30704591aaf7ca57400402da7b636b2ae39655df2c2664a60c001651b3bf8e93fddabcc8e9c271b20011520d8045940016158cb713c63e2c40000f918322835c06f3, 0x37c54cc0240000900d8d6234f080d800474719079bebc6516a2a61027c3b87f10e23c4b8a6cdda70af2515416d69913b3a490d0b05b6072bb9371f6e51f8709957034e47c139182bad253e099bc06bb8a99804e003256d3, 0xc1a2408c01b000a9dcaaae7395434ceae1bc4600039546624f06b9c1ac0020163ee64e71d4699d5c3784c800c94e533895416d5c08f9be38dc54cc01b2c595af0155adcba8da4187e96d953c022728cec081b000718aa349, 0x4b483779429dfd08607a89132000df60b049929ca6712a978c5b5700362640d8002c43672b0990006fb05e4a7299c5ca954bc62dab811f51e06da4962cad780aad6e5d423e0c3f4a494844009954eabadb1b470035b7c6f4, 0x3dca9d1d013e1dc3f88711e25c509011ae2dc5f72718728e90fef19db04e557093bb5b2596ba8c65afc9c800738eaf69139000061caba5699b208d000d210620341403f01f7f42981dbc957a34336f946b000d210620301f, 0x550df5e316d5c2f007ed8fa4203602a8639ac16102054f87058eddc4886b122000556b72ef844d29a9ec62ba00366a3a027c3b87f10e23c4b8a024829b4dcaee4729b58e3154e2a6606b11654f672db13927200366ed3, 0x47483ca2c2ba8b69913afa4c3db99d64ada604d24336685c3942882c39c3f05932e20d82b871172a69f896e3dc9c51ca6d6ce209ee056604806c0fc14d2101a0c09927229c90386a3d4b7638ce75457491216de6359c001b, 0x71a04c078b6049e1b02220409dd11fa3cee582fbcf8204e55041000533ddfbab423897a32898e193688138006f4054a296116ce63b701301f8dc0da85ca38f5a10240006d8df1c62a88113710b424a0947de316c47c096cd, 0xb0662cae96a00081d1215d5a85740012227242d2415d3489efc1574ee5074ae8006757845b14dbc65740001629a534007286c253400724e525ac9c800e49ca0a6922001c90b50ce000509c6a202595f44c8006f4055cc76e, 0x424a05975b42ef5f7a380336f945dbc575dc30a16cd306844caa65dc95ac820b7a6863c0037a02ae60a176e71a04c078992d48fd1e5832a24c8b5a04ee5dd0c18006f404c0aa99ef5de0aa61a2d6001bd01302a03ebe8ce, 0x39d92b2d5b6684759b02d740f83f8a9dbcccc10fb80003d9fced80072b62dc3ec83ac001bd9db39c001bd01302a03d3710b42406d42e4a36083ed35b6684638c59a7bc8724001b2a8a6c00016123e813ba5af3240000e738, 0xec659c5e41242ef5f7a380336f9786369813d6fb28bb772519e699f253c784691f2c3b34410b66f4054a298f2bdb9082a0177db888f53412403cc9608da6e576b9487e2bcd9ab98edc04fbdf10e23c4b89ebd3936bcd21df, 0x79a805df11e82467f8f129731db9c681301f4d049192c107dc4f92c5ecbfb039f83bf6bd37212036a1507e1ac3cd08490006f5b4f66b95747af74b1f8a985eb439f800006a939f8000071c6f38212084943ae164a20d13fb, 0xeb64b17f6075e18204fd17a6a5e8fb8007e3c83046075e04780001ce70084940b2eb6eb8d13fb42ef5f7a380336f945dbc56f5b4c468825104245b11f2c2054a298f2bdb8b7278b1f7b3482f632ce2f386369813d95dc946, 0x21259c5e412e19d6c5dbb928cf34cf91ed9a248da37ada67b9e288216c47cb081528a63caf6e2dc9e2c7d9d87d2ab532948403c79f8af366a03cfb87b0f6001bd6bd01e1eef8e5a6ea1ec0026e0f74a43d800773024593f1, 0x28a63caf6e2dc9e2c7da65ecaee4a47632ce2f20970c6d3024a33cd33fc79f89295e6cd5c6ebd01e4783d9a43bf7c72d0e3258bf8fc6070f60000e38d11a2cb9c021250eb8d13fbecaa23b1b6942ef5f7a380336f9604929, 0xee47e0ff000564534ef9f7c6e7e0003825607dc007286b877c0014516ce63b71be29b944cf80027248bc17722900000e6cd042f5f7a380e70248da128165d6dd71a27f685ccdbe5176f15bd6d311a2094410916c47cb0815, 0x42392d142c65b88c530000ccc97d14228001dd7bbdf94be0013f21103e978003e1746eb4cf945731b4cb08b6edce3500a144608c508a5b00007b06a3100007b1f230000b1981666428001f0ed316cc756e666402001cc78a, 0xd2bb596ea60000f85d1bad026a64a2f6e16ce63c1154ca2d0b66f7733fb4cb0b8dc6f82d3001fe6dcd04da114a9bfb25df9e77e034aee25bae536b09b000e35f0ba375a67f05f6e16de08aa779c35790a2b98da696c10a5e, 0x4c20034c6ad1ba374006cd03fce1171237c204dd1bad28bdb85b398ca2d0b0d132399b4c8f9424c097ad01953597198131dac698000734dfdcec0fba375a04fbdf10e23c4b89b42d9bb4cb091fe35df3729d6b5fb913fb94, 0x1be224e3ee4a84e51c3264a8784b638cf1b8000840df1be000840dc1b80039a6fee77ce1f0ba375a517b70b6731944e66d32c247d8e8b4b8d4bce3e1d4c3b596eac735e9e6de26300048de23dbe69cd9ca2ad736376033e8, 0x4a88bafca601b9df3799203ace02c76e4e80e5070ed6db1971710dc000f85d1bad28a2db66ed303e952fcf3845c48c09f7be21c4789713edce6328b42c344caf21a739847ca138d423680caa63ab358c6e302e2b496e31d6, 0xc35b34e66d32c247fbe1d6dc8e51c36d6db1b1dafc0685235958f91c2d6bee31c74c00000f0d61ac0000fef31ace006b000e69bfb9df5a246f13a2f3803ef85d1bad027def88711e25c4c5b145edce6328b42bc869f66ed3, 0x58fae0d780023f95ae32dd58e6bf4aea4ac85d4d78007c3b59d1bad28bdb85b398ca27336996123fb1dafc06852acfc8dafb8da10e3a63001cd37f736e70f85d1bad16c7f809f7be21c478971328bdb9cc651685dcbbca99, 0xdc962ceb68ad91c578b38ae2fa938c266168e6e978dd102f1440800246f13a281fac7c67a058e1c2998003e1746eb409f7be21c478971326469f66945edc2d9cc154ca273369942dadb61caee44c6e1b8a9af454c76fcadd, 0xdabccb648e01f657f2bd8319e952a226600007b04a60000f85d1bad731dc85b7822a87f84d813ef7c4388f12e26517b7651685de54ce1a265790d3ecdeefddb6996123e509c681fe71cdb9a6fee76372c1a6035fb39ca6e2, 0x2e99b6fb95dadb9133ba83a4eb870ebfd32e7b5c5b8c749b3c732d287972b1a7c4ce0013f1b4b409f00075e83fd7cdbf5d4d80036af32d92381afe574ce00366be1746eb4a2b98da6509c6ed8729b92c5e8a1c290dd43bd, 0x64bbc141000d9af8769b20dadb61caa2bdc7b937f1d2dabe55408007c2e8dd699f28bb4c5b38deb6c0f80adcbf2c7915e0e45600366be1da6e8dd6813ef7c4388f12e27c578b717e30e63b977733e514b091f285db900f19, 0xeefb4cb091f284e378af7c4c099f7c6f4300e02c1f0befea07af282dc5b91caf8b51362caff5bd15b23a03d41c2e290b99bd48f96dc30f177595e2b3216fa7697b9b1ba2dc000186c8a24006cdda6e53c1b65dadb6204be6, 0x685de54ce1a265790d3ecd399ddfbb6d32c247ca138dde8601c0583efea056358d4be5546ce77c85bd86c80003c3646c8007c2e8dd6b98ee42dbc11543fc26c09f7be21c478971328bdbb28b42ef2a670d132bc869f669cc, 0xf1cfd0a1a83ac6f04db881000f85d1bad28bdb85b398f0455328ed3d9ae5363b5fdb1b5bbb021df1d786cf96e97d6fac925e90fe170708e166eec6e66ddcf249d0d9000087af6f87c3b5809ba375a517b70b6731e08aa651, 0xf16ab47d8923dc1ed027741034a43d80016cf85d1bad7308810223fee8520cf945da65848f942edce37b9779f04553289fed9a04da123c5337930d1a75784c84d88116e75b71ee4728e1b63b5f1b28050a7324608c7af233, 0x70590217afbd1c0738250eb90b19aba2f90b60b7000070cd09b0000710b092000070d17380424a1d70b2511d6debef47002344137a02a514b091f16db4c07ecd212fed0bf6333659df28bc176761e2be931e57b716e4, 0x7ae65dc009b124f911dbc117ceeca314b7982ee098bc824671dc9a27bafccdd3c004cde80a88d28a5845b398edce340980f440813ba23f1028f3b97781f7de8aa09104f8eb075b824a000b091f409dd2960fb000071e88bb, 0x5102ddb4c09476f045f3bb297d6ca33cc17704c5e412338689eeb7a02a234a28b6731db9c6ba3da7b370393acccb776b687d9ce53716e4a97530af0006f5b4d8f6d6d9cc9b6b93a001ce01092875c2c94407b16eda604f5b, 0x2965185dbdd799c32099ba8242f1e019c04c4948f15e6e96e17f2c4d2da232518f6859af2c3722758ff072070f6001bd01528a2d9cc76e274eb3336c45ba4e8000186c663c00125042f5ccbb800f626c493e4e704a1d70b2, 0x83249449096da84909d00003866c9280003885c8f0007a8f654389281a2ec006feed1cd0500a0000de80a88d28a5845b398edce35d1813d7bce010bd725065dd7380165d6d441a20f62484d8b77c8f05b4c094762f9f9bbb, 0x497ab124125b511d80023dd0caf13a141054ff419d26ea3758bc511d990b000d93cc8cdb69509d0e06c197ce7f8006c9dab07ccd8000388d0af00014105601f3678848f9a72eeb4f6e14b692cfd19433eb17647ba1c0d, 0x60a0000e21158e001d46ebd7f07d5b800d92a2775bfb5600000e2335120009d0a0806a0d1d81d03a00141f55ba28ec0011ee8685a090bc3428580021623dd0c9295e14105601a3b12d011017907da99ca4a16000073c7267, 0x42c4e8504158070650123b5605a15bbed134769dd10960eef76cab7000de80a9452c247c5b398285db80980fd9a60d6399260a724e75af60e001bd01302a03d3710b42406d429c941f87adb2f668469f269c900157adb10f, 0x1e9b885a1240806d42a0f36187ad333668463b0d313bc84c8d3a14629c2f775636340020fa89628fefa191e62800133a89286feeb192562800124224adb9355e3130002820aa1603aac09d2b7e10fec491da7c8adc000bc, 0x1405799d349001afdd4bbd6745137ab3a0010a7adebfd92ea19d000e690597a2f37cc4a59900042c4e850415806de80ab98285db80980fd9ac68e9ab04d9035f6bae124ee9de909db260d63daf60a7398d0006f5b4c09815, 0x7a89b209bbf2940960b0250002820aa1603aac21493aecebd0fdbaee106ee0b3f2634ef4a531a0002820aa168064e91dab0634cc93634a698c68001fb75dc22063a63760984bbbe6980020bb4983dbadd77321b6e99a5000, 0x6f4054469452c247c5b398285db80980fd9aad4126d9306c698299239c726d782400007372b1a000a1f74ab70000737994a001db846b7a02ae60a287b274804504158065848f8b61048580eab056ec69fd82504a000493e4, 0x59cec0bc4380003d8a08070549d025294e015b823212f51fd824dabe3dd4023000094a53800f64e85041551226c11baedd408c0007b512094a5380136f91f68a08524e9ea0230490485e3b7438808cd8dae87c0c11800, 0x45c87400025848fa38f4123b20000e21d04a0000e0220440003d8a08070549d025294e015b8232bc7654489bebb07c118000f628201825294e0011925e86ae84b78cec857a0a93a56e425ffa1c048fbcec9d9000070ec9d9, 0x58b05ba8eb2105b645e983e86b1ddd192c0edd17f22e45c0003dec93a4a25ffba8d7fcd9d7267286f15bd01511a514b091f16c50809ebd01fb37a6a0358b05ba8eb2105b645e983e86b1d0ebbab9673aaf5b621e8b80001c, 0x2c247c5b14202603f66bd2777c197a8ba78a36c4d3eb436209e116477460d63b0539d6beab10b1340000e21b4360019a07b6f40544694516ce3407ecde6db2533a89750f14e9143296ebb5f8ba776ed8113ff3b2f07a6a03, 0x713221b00007014a180005a5f24066681ef9a332134fc4a33dddaaea1e2baed7fd5c4d0007c90199a07b4390120b3327e20884d16930efce090bc3b4bd50c2e9df45a40007b668cc9f882282dcd1f24066f405446945, 0x53281d325a6414adc0027121f5c0aa651bc8d093200045d0184d3697c85703da1881a7604b2bae34479debd475dd1b9d9697b3a544696123e509c6b7ad7a03f66ac743a86cc96e420abb69a4011682534ee3a216a4ac0094, 0xe77a55bd01511a514b08b6731dbb69813d7a03f66894306add5a6e3dc850576394803b5b6c63a5c49b885a1240806d42e6641f87bc8b42c342500037a02a234a296123e2d9cc76e02603cc91c9c756bf902c43ba738d85b6, 0x285db9d1813d7a03d3710b4248100da8536083f0f5a666cd0ac598e3bac4f1fe1ad91556f22d059e4c94a1a7acb9034b3925bcc7f33a8a0008b9f216980c268ae07b431034ec096575c688f3d9136ef5ea3ae040a89b4f46, 0x81aaeb8d08223cef5ea3d975c26f9d820e8ca889389439fb91caa8ac75c82dc2fe589929a11d66c18ff8aa7158a2500001ece6b140037ada7b35caed7575c688f3d477aebb9dc2a77c6efa328a11a2080a9452c247c5b398, 0x544f0e0c9d8770fbfa0acf0005a5e2f32514ea5d36d57cdbe90c092e84fad51000d7eeb9f328a0006745d3e674ceb8b480045ccd03db7a02a234a296116ce6009f7be21c4789713da7b36033e42d2269b49d82b82585e218, 0x665bad7a2e963448f973db69cd65dc7437dfda88f020124f35ec9875d20020c9bb12cd49ac800e14ef8923520002ea153a669c00375a8ae11cca0cba97cec680075a431c2349ae9001cedf8969514089e2ba6e6436df3bf3, 0x574fe8dd80050c6e9e02ba000cd1992ba434a1c4b3d4e5cf98cef4133a003a335a6d3cef9cf3603ef51ef1668242f1eda6b833bb9ffbef3346680001e7eed68002f4e5c2f4b4be6e82c68002187a8f9bb591e5e80019a2cf, 0x45c1edbd01511a514b091f16ce60a176e71a04c07a9940e990c720a47f698e61b0c2e690962fec0f8e8111bbe765a5e2f32514ea5f3bf3544f0e0c9d8770fbfa09bb0000899a33233bd0e0ce9312c2f09270aab42e8dd99e, 0x33424ba9ed428c491dd8223769b885a1240806d42a0fc0f87adc342c7e2500033445c1ec4a2cf664ba58d7438322585e6937a84950c3e6ed624b6a124334de80a88d28a585cc0133778eb905b85fcb131fe4a6846ec00094, 0x3b0003a72f53767620fa67512fec8f26b81904b831493f6000503c33f6eba06ba8d92760000a02bccd59d70680a6ec0022e6681ec469616f4055cc76e71a04c0789459ecc974b1ae87067498961790910c3d47bef9bb5925, 0x7e2d29799bb82cfc9a619b750095e0a8837e99ca48bc406fb9f1bba3420995bbd4f0db64c18250001ec5019b750a21e0b4a11a209bd01528a2da0fc0d4d86fc8f3ee7a8ee85eab7341e1884983db26fc001fb82ed260f1d8, 0x832fefa191e050001c17260500a00007bd7e860a3b49750e9a09e9382fb27996d5179d0cae7417c825dee82450824b7d0260001ec5009404a52b8d0daf18e015cf4324b0160633a04a0003d8a0128de80a88d28a2d8411d8, 0xe76684df91e77af537342a040d65f7025001d0e0640d832aec4b1bf001bcbb59a10001ec5009404a09814149750a03317697ce0940071a7c5e21d7400ec9079f8a86292000501fe750eb94441e6d3d35f44057822f014092, 0x3b2871e0894000087c47433abc69f10ba435079f88971740003d823128424af19b7502804688223ca23a1925378f050e3ba7f2c1f6c9fb000578cdba8140a25f314923c24a068940001ec5009404bcd9e2123e69cbbad3db, 0x136570c309add8761f8b4a3746edf740d4042f44d000128f501187b14023484bfbdaaea35fbe2104a2141ed9782c1d0e3bae862f4dea0382cfb99a0ba00008c3d8a02bc66dd43c5128424fdf882922eba1f642d252fc63ff, 0x4c208492847c8593a1b077740980009475cea03df3274c36f6482314052b8d6627d6e0174ab91366e06d3ef04c098000230f62804a0ba512269f1425751989fd19b544098dd8940001ec50094174a27c6bd4046249f21da, 0x77aee08f35937ed38130000f6251d73a8e640988489a294091c00ba0480000e7401740004a3ae7501ef993a61b7b24118a011a20942743134ba5f3c178326ede1b4c7e2268003e42c8ee98389a0001ec4a3ae751ccb6488d, 0xef7c4388f12e2662cf19c434f83dbe0dbe2ab14e315423559ec99491b600392171292000c3b7ada604f669d6ca25506d9322e597f2f34f1b6002b85941b436c0001c4a23680001c4b22f40001ee5a2680001ce6a250000a0, 0x1e43c8001081d23a40010f2656f56a170b1257800563d72544879322e19356a154f27624a58006f5b4f66ee472bb5f7178b0269c6deac86f99998bb04c524680037ada7b3772395dafb8bc5923788f6f9a3f02cdcd80a813, 0xedce35d1ed3d7bb34e7ee2dc86d4cb395569e2cc1ed717a36c8d14b63ae6f336ad5badf2a5eaca9850743c012bc001bd6d3d9ae576bbcd02a04fbdf10e23c4b8994be2add8eb387ca2718aa15eacb650748f2a3652c00108, 0x1684680076edadb617131eccc5a400024246f11edf2e0f62839df34047cdbad1a104d0a9acbef040f37a1a877dcba60889a12c49c8f5cf136fc0b374628cee44a18704acc59a3be11abc7758826f4054a296123e2d9cc142, 0xe6c095bd01528a5848f8b6731db9c6ed3d9bbad78826854d67a1bef23ca1c103ee79acd174b3128c61cb3411b9e253a309a7e026c4b1272bc5a5ca11a1b636c0074323cde80ab98285dbb69ecd7282f7722b420a46a9a14b, 0x16b067a9ba66f4055cc76e747b4f5eecdd9ce536bee2dc8b8c829d0ccc52e9c31ea981eb438e2000dd03d2fe1c5a232565831e1e80001aa7652c000b6edcc796ee66234000468230486844107b141cec91bc47b7d6b97734, 0xda605407ecd71ae60468b623e5143d8a00460941273678848f9a72eeb4f6f9d9a110436ccd7547a9d4c8f3a6e87034df92583224a120964ecd485a91adadb39ca0e2dc5b92a5f74296416a653ed0e1e811800038994a5800, 0x77b0ab7335904177c6d8000f792846800e704e970b24cccbe83de56104001371a4b421ec0015121e4cb0e07a000890c5a07b4809400738141cec9d1a1246f11edf5ae5dcd39b1bf23cf51dec2adccd64103ee048001bd3a3, 0x141cec9d1a1246f11edf5ae5dcd39b1bf23cf51deaf1855b99ac820bbe3880037ada7b35ca6e4dc5b380a9452c247f9c0a0e764e8d0923788f6fad72ee69cd9d180fa97531d93b3d0fb11ba38ad11b20c788d5fc6fc8f3d4, 0x7deee18d0205d2a1de6e3f28c59987094c1e25000738141cec9d123788f6f9773469cd6482800e70283ad72e335d51718e2000deb69ecedae054a296123e2db9c0a0e764e8078db5bae7471324cccbe83de561b60008ff38, 0x2c21e88f82516dce05073b275def88711e25c4c9b2271ab670b4ea4add6e176607b0c088b80000389e8b48000388a8af0002c3ce05013ae69cd8712e920b0184a3695bdd184a000e702839d93a246f11edf5ae5dcd39b743, 0x23e04cb082502a5179c13a3422839700f0f78644690b42481142b36398d0907d6dc389404a656b1ac5caf3042779f2f058b3ac5576438a2e0c0b525a6b7077703dca044741ec74323c250001237b8de80a945ada94009823, 0xd9ae53726e2d9db5c098232c21e88f82502a5145b73827448fbdf10e23c4b8980f1042517d2f65fda1dd3ec870fc546da714c964cc720a2a8a670f5a63982500016123f6930e1c41b6000118db6f5b4f66b94dc9b8b676d7, 0x2a0904a0c91b6a170c92c28a882159a45f49c51641dda7b35ca6e4dc5b383d11f04a2db9c0a0e764e8d0f5ae5dcd39b7437deee08f31a568082152ed5d2a1f1bdaf79b73ddf58c28c2f700bb9af0554cb571276001bd6d3, 0x50b8651012c5fd0acd213b8324144b7547a8bd07114b24b03449424da8ef13b1246a58e84897013c1f34c57e7365c4b9184b3752cbd07c000058b9172001c93949772e4003775592e20028d52c2425c00000f046585bd013]
private def sub_c_0_3 : List Nat := [0x2c20940a94516c03f0cafa5fd8ebc22dd123a67576321275246f21dccd5011621ebf22440001c4b42500037a02a514b091f16c0939c0a0e764e8d0923788f6fad72ee69cd811ed302603f66ece729b5f716e4129074648db, 0x11acd9a156dc7ad7f44ec7522a4dc758ed11b18b4a62be020800738141cef97123788f6f9a41912c09082bd424a4e8d0f5ae6cbd2068928489d9a96cd6f5b4c3e6d872bb91de104da84915999aea9d4dd3094dac47c09823, 0x39ebc6ef091000deb69ecd0f9b61caee4dc7b580a9452c247c5b024e702839d93a34248de23dbeb5cbb9a736046e8c09ebd01f06482896335d51ea2f4ea6bbc92c0d74c24b6a2b31b0615dd8914dc42d0228585636c412f6, 0xbbc9a4e7e040f80000d5412e0003c0b86d5cddf52ea47224ec00736e704e8120a0e6820ba1b1a5d3019bd07cdadcef6c2e250fd69f7ed3d9ae577201528a5848f82302603d3710b408a16158db5ec2372b34262ec0f3e63f, 0x16c47cb08250f9b5b6c395dc7b90417437deee08f31a55c082150fcdd6ba543bcd20901ae79462cc269f821b773d184b1277802470ca205f44b17b2fe1b78e94ca715e2bc35763b6f2a7c4feab27751a90ec7cbe398a0970, 0xd91a2aa6387715a5b55f15d48dcdbfec5208001bd015026d0b69ecdf02e536c78455dabb1a67012200011b7a02603d3720450b932f1af651820800024e702839d93a34248de23dbeb5cbb9a736046deb69813d7a05407ecd, 0x2769eed21ecb4444fbc891c6db8b723a772bb21c3f15b26410002bc24f78f262202760039433724e0039c0a0e764eb9a736048c694387c34208dbd015027def88711e25c4dd1ed3d7bb354ca71c9ed0b1b091dc5b91d3b95, 0x2a368ab82073060010a9612435c8b8000578bd9a164f28c001bd01302a03c64af6ee45040037a02608c3d738141cec9d734e6c0918d2870f868491815ef7c4388f12e27b4c07ecdc328817d2f65fd8e88228cc3978da11c4, 0x123a557632fcc22440019345967ccb0006f40543e082208ac952215e702839d93ae69cd81231a50e6841181301e8817d2febc69ed5e146c9f8d8a89c42e0b5124183c3d7a0c3695dc4244c3800652b9b30986000718aa1c4, 0x42bbe5bd01556448de23dbe69cbbad7367de081e6966e8cee09d024140c6974c061346848f5cfe76a1d9a023747b4c09ecd30f933b919657993da11512e08f048ee2dc9e2d768bdcc38058bb293958dae3b74122001bd783, 0xde80a813685b4f66b94f07b6177894cc380597e70d2b997c2187000de80a81368403fb92fa3078788200040e43d389701340003e082e70de80981501fd0c82215565be4a089140e43d389701220000787ce71d0c41104, 0xeb409048905335cefaa753e6cbd206a8b78008091bc47b7cd20c896274684493d424bb50923a61b020811ed302bb3727b422a2710b82d44908f2f1a7b20861f716e4f1652d56e0436b8d0e8636680ca6e81b5001c81621b5, 0x49081cc39badc5b9089ba772bb21c3f15b266e80037a0267116a10402ad0807ecd5f4bfad1183c6d7a195986c8bb8bc1ab33d56c0dd0000f808dbd01301e854daabcc9978d101b5000de80989a01e1f10aef9549ce05072e, 0xef7c4388f12e27af77cde34f6af0a364fc6c6eab91723095c355b47cc06f78ad933080000e25237a00007a20e69cb9ea7382746845075a335cefaa75374c361b4f36048bd206a8b78048dbd015027def88711e25c4f69ecd, 0x5189c727b4230f8db716e472bb5ea6696d5752dcb39d37424400697d58db4dd0000f820b9c0a036a48de23dbe682460c896274687ad736049cb882af481a249ea125da849011e195fd8e807afa440de80987ae770913b015, 0x1f0410236f404c0a80f122ac94cf7ac338717d1c4b45690f609100048de23dbe682460c896e704e8d0f5ae6c093971055e9034493d424bb50927541406683e082046de9d1ed3027af40a80fd9a6d70ca205fd8e8c2250, 0x5e0ccdd22731d29e7e1b237e0000200a00200e364b72a86e80018e30e6d40020a44e64fbba2cb4c61c0037a02603d7b22426408d372bcc325c0c200016c9ef2609100008dbd01301e1f0410912648917b619c985c15e07c, 0xde80a81301e08d7b184c9847cb08c928a235a161950a06d09003004004dfcef0560aa6f9bf0000040100301e08dbd0135ec2440a8c937f4267a82b23e584dd6190f689cc720a47e42ce79bf0006c107da639e00000802, 0x125be8b20003b47ab85b7a02a73369ecd1a080c59288439b91ca1fd6bfa26e12913fa001bd6d3d9ae54e868ab86a490e000d7ec51018000303406800058e7eedb1fe000070ca9fb000a0ee89ea001bbab19da000078b11d9, 0x8d40aa359a70f86fe1a080056054a291f1922359b56d4a083da11cc50a84848f7be21c4789713da7b3418833a090c2402dc3b24d8b9230c5a334ee9dae166b8f55513fd812c1937b947a78b717e31c640b9fd7504a0b26c9, 0x3fa0000e1652ca0000f1652ca001bd01501e08c09af6309930b0e194085148591f1922359b56d4a0245121320140100646a0560aa359a72c91e0b946c8b2638b20006f404d1200a0180109900f046bd8c264c2c38650210b, 0x66d5b52820f6847314281b424245121320f9b4f6682f0620ce4ec929d6638ee80b00b7922a1a73b20aa16d04cad6363b0802ca4d8b95e03fa4f0b4a1c3fc7ed5a9c93920001991fac71842b21c0000709e13c001812c1955, 0x16015171729360b4152518a80b8eeccf39e5a49e0214603549e000278015291fe7af186b385e2780000e1804a40001682a8bd150eea510011e23a02a45c000b21bf6f405407823026bd8c264c2c38650214521647c6488d, 0xc9847cb0945c3223485a04036cdab69b527801c0400996b2dc15891000de809a2402a03c11af63099308f96119251446b421238640da04216cdab69b5bc869d281cc50a8489907cef7c4388f12e27b34df9643931064a090, 0x152465277905a0aa4b1bf000058c2184000decfe18400003d3700b01424411b7a0260548f96128a36c1287ac32be89e18e415244b200001ede809abc4f6056b82642a88b2f464d6844f0000236f404c0a80f192bd848984, 0x33e66d2714a4001bd0132a2055a100f5789ecd226e1227f1522b22e04112441dae97a0aa1fc000de8099c42a203d37091047866d20255f44f0fe00001e9ecd226e016029bd0153d86fc9b2fa8b323c151c9000610f600b, 0x381002000001e08d37619258881bd01304a5440ab425786903e6d3d9a83553e01af18ded795522d5c4479b4a4354c3ca6500007106a0d00003cd226ed9a5295aa597016bcf4a6200007b21a590004204608c0000ac15002, 0x55259290006f40541180f026af048964c9e7f3ba9b2388545a127b3489b80580a0f9b4f66e1992969012a205f44b018833ae124a4b1722265520ea2c4a55ca4eceb8602313120d52aa9d32d78b5e458fdd638c210129000, 0x2bb355af864fca9efa207edf243bc82d0593992900001602a4a4562427240000f6f404d5e00b01424411964c9e544e21c94a489cc720a9225900037a02608c07abc122593279c43489b80580a02a7f0d97754a426a4802d, 0x4b2e02d79e94a4000488236f404c0a80f2c25146dc94532a1419e194404b2159b09247240000b0142443e0236f404c07a6e3489ed5e16405e0b815c8f5f44b0e49993d847f279c44a539d5209ab445900000b014deb69813, 0x4cb6beb61fb22d58e308404ca001bd0152c803c1180a016727262203604b107de342b25019c9283a04c48a8c4e393ce23420f49404107cda7b3553a0d52a9e2d7e37c035b0aa916adc6d2b1c610809940000f3bbb34a52b5, 0x925074098915189c41287a43c996b845e3569940000f2c808c0500b393930962206f4054d820fbc68564a0339250ae0e813122a3138e4f388d081887a5f42083e6d3d9a5c8899549233ae709dd0070c04625254e8354aa78, 0xc725c5069aec69174fea6900005932a65001c90c12650000712a1c900008c079643926648fde3c98880b20002c802c0502301e72726220bc68564a26505e7240037a02a5900782301402ce4e4c4406c09620fbc68564a033, 0x6f404c0aa9901eaf13d9a44dd5c09e1133644122a41d4f4001bd013046094b200f5781ea3582a0580b43d92c5f48813d9a44dc2443e6d302bb34a28dba08a649e2dc43c639051b599d1b4e4b3683a9965ce1e00655216079, 0xc035e0fe9fd0019370f02115c965403a8d93ccb6a8c61e597c6300075c754638f3cc0a000001818e31c0010815c2b80000f0461ec962fa440de8098250f4af0b209102b1ac1682a4d393ce25a44f4878dad728e499534800, 0x6f40540989104636c0787b5f40943d14527863905269018a664e9e33980061e9b543c4b1102bc4f6691371640f9b4f66c7286e0aa1a4592e4551170319d631906a9554f5e0fedaf22c93cfdcacac6158fe80003893d27800, 0x9721f771793f74646400003da09400006f40544881304636c0787b5f40943d1452786d50518e43ca65348010184b11027b3489b8b207cda7274e61e33fb07532e1e45c55018c599d60aa1dcce0f2834b2e39cccb70fe800, 0x4d20040600f0461ec962fa440de8098250f4af13d9a44dc5904887c02bdef88711e25c4f69ecd28a36c9e21e31c828dac3d3fa0cc1902d45d26220cd02e4994481c949f166bc715e2c71140717c9a8778c680e323200b89e, 0x2588801287a2c8054fea1e31c6d6b91724cb1663902a3fa001bd01302a2441180f578323279c4b48a643d9464d20040612c5f40943d27b2c81f369d702789e8b91132a86c8155728b72761fa5006223268ceb4c4834fe800, 0x3480555927b208d0b6694a56a96534b803d373856879a56a000001ec6a9a40001c48e91c005e6c9e890fe80001ede809abc4f62441187a04a323279c43fa0cc16c5b2e55c22c98e190001bd01304603d5e09119193ce207b, 0x209074fe1b22a25c1243422425903e6d38f24d8aa139b453322a0030550c22d88c06334523a8041aa4e75a8000048506da9323bba309da092a4c0001c3226440007c2c208c07b7a026af10a9fd134244e22d43f8231372a4, 0x19000007b7a026af13d9a44dc0543d07b04b2611012c01915a359724ca0b6b847236aa000000f6f404d5e023190854b09213fa544e22800660b62d8c8000de80a80f4dc244642a42c208c09abc42a7f4d22b24f6268e22d4, 0xa8a3582a56e0011012c8d4a880027134f6914f80012208dbd01301f867262851b6a00002152c3932f1a203f8000b2091046de80981501e9b8d22bc1900bc15a8042a58490ab21347f6379513880316a45b3f80b4d9496, 0x46de809815388aef2798e28a73e15abb000de80987a04aa7d5d01541fb4c07c3f93a638d59c63baaeeb864db485c9a1285c3d2591642b0542322da520633ae68a0d588000e21a7c9e2dab85e42a8aec0020a4ea44eb82ba, 0x56be193f2a739f78ae041d4590ae392cf05b8d2569c7190000a294d59f9316780029ad09652f6c9eb3c000c82c82443e0236f404c0a80f0f4095402205f44b0d829f56e03000ac40660b55dc5b2e51da2c98e5880015d091, 0x8675e30082d0f340d09ae5c6f8a13495543b155eb9634260000e1632c6002b946b4ca0b415454576000b20910f808dbd6d302605407ecd1907f03d025500a7d622205f44b15baba5760bc1702b36083c065a450b262739dd, 0xc5caee2c82f05c0ae684e756be196200005a0aa4b2bb000de8098c823e08ccc80f105865105e35787f4e201528c9ec962fa0f5be4c21ec2c82443e6d3d9aaed24207edeb5089f798d80bc1702b8df2ee67a650067262a574, 0x39362300955cf887410bd758e58e4b8c80011be3602f588000078c833247f7c8826f4054c21ec2c8244118130f5865102fabc69ed5e1fd38884c062c440fdbc89f795771641782e0573a667ab5f0c84c0037a026056b9172, 0xc32be8b2779574094c5a073092415da130012466a1c62c8000488236f5b4c0981501fb34b20c83327b08f984105be509921548ac84d1fc4f6af0feb422a2710b85a25a89211e1365f44120eac4018aee4c82f05c0ae444cf, 0x42a5855909a3f82095e1fd6847124802d0553786400019001802804046de80981501e1ea6b82f06684d402205f44b0d816441f24a1594559578d5d19904a84c00023190018028049ae0bdbd0130f42440a80f4dc6913dabc, 0x4f66903d0c80120200389102ab3d2402531681d099993d847ed14bb2260be3facf00032004007122de80aaba8d684cc9f774586d6d310438d935678000540b40480798f1c99b21300024411b7a026054078c800801403213, 0x1001c4887cda605407ecd4dc9ed5e619440be96780400b35c178310673e67882a5bcd08a361c28aa650393ca09398daa7899dda15af1ac6ed836fed64f2839f894600131e6f7775bc000078234dd864962fa440de809abc, 0x54b3c12a9f56eaea5b00400b351a14d79f27180d8310662dad34ebbc70751642b43d3452b9c941a084a52b5c72e004f520118b881a5af3680d66081b00007a71ae20000712ba570006648fde359e001bd0130461e864009, 0x5af98588b281613a134879a560d41a6d64f2839f8834000deb69ecd5ae834a538039202003b945be2f77210998a57c8c838174f07b50340003200480800e2443e0236f5b4c0981501fb343d1465008817d12c3612d50782b, 0x365844109154808c078133f8af327a15df2ac93d89a388b508241d190020038099760bca89704900ce619b296e550e36d3063346360049d6834a538032359bb471a56a084b2805479b34e4e0468531c152473061f0aacf2, 0x6f7ca0e8823000deb6981302a03f668230f8244640070100240da152c2485522b21347f37c8829769ed5e02f0620cf27b422a2710b82d44912de68cc32a91b0024eb41a5295ab80069658da08f5cb4ad34879036001bd015, 0x6aaee4dc9005e0c41980b00a00a68c3f92cb122ca470705295ab80ddf6bcf4d9390e23025a6907000002823068836d4991ddce022e1da32e195eb8380000280200c5880d4000160680d000724e505801a00002c08c11800, 0x7a810000023069170ed040080001abb40d5a2440001872ad61a0eae104000050040191ac1682a8e41f00000f6f404d5e27b3489b80a81b29a08c1a1beda7b35c6f6e73067fc56515ec6cbbae4dc3c544e220a226ae924207, 0x2a5355d027c3d0751607c3896901a00b9280bc188339225927598e0064f13d1b228a0aa1fd72080085310ae190001bd0133885440a81b29bb4f66a0d52b5e300916105b61ca2ad12301b9b040e167a9fa289dce2c894019, 0xde8099c42a20540d94dda7b3506a95af18048b082db0e515689180dcd82b70b3d4fd144ee71644a00cbd4032000118348b7170ed0560ac0001682a8e44100000f6f404d5e01b0460e01287b4404b0df2fa4f6bdb26951, 0x3896901a6d319041235c5b0020bc1883386f3ac0cd7243c4f2689b241b27410a6215c0640001b046de8099be01eaf13de4d3885441a45b0660bd5d01529a09f0f41d4581f018ceb0030b4a293c31d0f40c82118c4e8d0819, 0xeeb2df0f20a07000007b7a026af13d815036534119be0700943da205f44b17b64d2a2ae813e1e83a8b03e01900a01a4a4d405e0640000f6f404d5e01b0460e01287b4404b0df2fa4f6bdb2695102a5355d027c3d0751607c, 0x1e9ecd226e6f40540d94d37ce37b778a9e28801782e05739e67ab5f0c244000190120200380f6f404d5e27b02a06ca682337c0e01287b440be8962f6c9a5455d46b04e84f0f22c0ac000a683437ce37b739833f1bf2882f, 0x12200325056441db04880025848b25056000de80a81b29a08cdf01301e9b93dabc03201c040090ac0100289104a1ed102fa5ed3c72682f05c0aca89c49ceb7ad22b5f0c0b667cfa43c5149e0190001580280403202404007, 0x5745800003437d5c8a890f26586b26a7528c0005b145ca37851613c00006448b7a02a06ca682302603d6529f192bdb251190008810277418c32000619b4208c630006f40540d94d06803dc6b9833fdb448f75c2e8809656f, 0x2a06ca681902608c4882537c4f0a3250bc3dd50f1b001e02805c9405e0c419c9283a324c1aba9c3276758033567761fde4ae07109cda48a8a14150400429485704000054487e1ac9a9d4c18006f4054a69be0263249961e, 0x28c942f0f7543c6c36980fd9a60d5d46b56f8781682c055074e8c6a99d0dc859394ae724635708f2774e702f05d6925f0430422b92cad2274684e88000460d106dc0323bb8ed46708610c000030040065acef4407440037a, 0xe4b141098007081803000000600800cb79a89d5070006f40560e8230260955d14d0686fb6980fbc95c0e2139b4841142c6b8b6004178310670de68ceb93a83410a5215c7f00000c080de80a81b29a06409823122094df13c, 0xd9adeb69aa70640cdd1b9555c98b4ccee0e81cb440620a705829800030d613100021021042000d9adeb69aa7e6dcd2cb8724a5b61caaae7393b929000d9adeb69aa7728ab5cdc069da1c5290000301c83900003484d09800, 0xe600050073d9299dd415875ca20398006f5b4d56ecd728459538150326c04881b747af7af0627c8561ab909c63a627689b43a1c439d53c0c278d00740e60000d5360e800369862db0ab8e5f430c400156be480c72831000, 0x303506a000e4b1493d0000322440d8236f404c0782502a534df13c28c942f0f752c060d5d61a50b68419033c3c1820e834747b4d06a95af18048b15519884d290840a7b60399db0e8001bd01583a06448ecd0e6b9594661, 0x79402800009d572ad24fd90d400006f4e8c0d8cc42608c1a738e69cb89d0240e4bf93d6d84c472e34a7a001ce05073b0484eb9737a02b0740d94d0460d369ecdd9ce513d6e21a861a34e03d0e414bd3d4aa86793d000, 0xe96a71a5a10c1077bdf10e23c4b89ed3d9a554bca7a109c54eda8093e7b95bd533c3b60ac9cbe86479423d44f4001bd6d3d9ae50f09e100016244b9bd31ab57e1e1ebcf90ac092212784002e56519855b800f0ca02f2a80, 0x87b07769874b529eabc2573225c7773808ce65c2c3d70e8001bd01301e06c118191220940a94d37c4f0a3250bc3dd4b0183574744d821ec3c100fe1ab93a0cc1a02d8b67130d28539c83a1ec918820ca4446b8ec4e664456, 0xd7bb379c2524f42c041e614a40000d27a4f400392c534f40000c89101ede80981b0460940a94d37c4f0a3250bc3dd4b01d1360878c1abac3c100fe1ab93a0cc1a02d8b6738e261a50b6863b1398ad3223583291083a20c91, 0x484eb9773630d8db01e8733a5eba1d5420a679ea0730000644881b046de80980f04a054a69be278519285e1eea580c1abac34a16d083206787830034da7af766a954a4210edade4f414c39ed80a60005808fcc2b780037a, 0xe21c4789713da7b36bc6012aa5e466053b521cc42280e2a76e4fab73dd54cf0ed84c4564e586d8d214c0037a02b077ba81b29a08c1a6d3d9bce39713a048bf839e95dc4e536c7843961b6348730000603686d001ce05073b, 0xa695d06da9323bb9c01718ce65c2c3d70a60003a01912203dbd01303608c1281529a6f89e1464a1787ba9603a26c10f183575878201fc3572741983405b16ce71c4c34a16d0c7627315a6446b065221074419230f60ef7b, 0x306aeb0f0403a27f0d5ecd41d0f4298210e62115ba590800001093a3421cc0001912203dbd01303608c1281529a6f89e1464a1787ba9603a26c10f183575878201fc3572741983405b16ce71c4c34a16d0c7627315a48ed3, 0x28c942f0f752c060ce884005e0b8158539ce1d15a84000008c1a37ada604c07ecd93139ce72a78b60b4164e60e8000118346f404c0790b50b15ad21ce0a60000d819122de80a9b002608c129be29a4f0a321e4a1787ba960, 0x6f404c1281529a6f89e1460809400200500d787ba960306aea6a02f0572500380896a1000001b046de8098191220940a94d37c4f0a3250bc3dd4b018308001c040098d72d415040000de80981b37c08c0c89104a054a693c, 0xde80981b37c08c0c89104a4642013644e4f13a9ab02a03c641b08bddd8b8c9d30c0000600a01e1017d22726c064488c803608dbd01304a054a6c1d29385e3b10b0551a8b8800bc95c0a893c000464078191223200d823, 0x37dcdb9a72ee761c8cee41b806876c394dc5b9169ae65dbb2e38483e32744ce8000389a0e88000460d1311cb8d26840000f6f404c0d823032246d21ce080be80a8c836053769ecd41aa9f00e280c4c5ee319d000e0820841, 0xacfc2cf5191af07f37d092136f90ce8006f5b3596a67513b8b723f4f16560fe00003c784f08004eab493f715c78784006cd6f5b4c0a813ef7c4388f12e27c578b717e30280078191223200d94d0682da37a50bc29d4d59b0, 0xc024dee3252db0e55571cbb8a948000236f5b4f66b9455a7d5abdc44a40004180f6f404c0d823032246d21ce190054a683416d1bd285e13561017d1363606fbbdf10e23c4b89ed3d9a29cce9e15cb8a10eb1787171b3d13f, 0xda7b34cef387ae2c8941e132eeb86a288c50e00da252c83700c8d7816fb61ca9593966874cdc508467400738046deb69ecd7287d4ac357968424388b716e0000d823069558078405f4de80a819122320d814dda7b3506d78, 0x8e2f03306800a19123e69cb8392521a82ea2fd670c29a000024e5c08c1a4838d241529000106deb5e80f0182d80c81b0691f8202fa12204c11da439c31820a7a8640540546f4a09d4d58c8360534df77be21c4789713, 0x3203c488c8361178198b606446416d039f400a1a88303608c098258d65465b14d0691bd285e121ebe8df77be21c4789713da7b3453a683c2add6be2843ac5e1c64927f59f859ea5c47f2b35883229a0006fa12426df22e2, 0x7ae65dc0738250eb859288046deb69ecd5d97005bed872a564e59a1d337142104200008dbd6d3d9abb36c39555c566e2bd424abb0000236f5b4f66b9455a561ab909b8826d76000acd620c8ae30001009b2278d86adbd015, 0x122320d81718bc0c8198b62320b681cfa0050d441ebd0360d00982304b1ac6747e5f443ed21ce18c1053d4322a32da37a504ea6fbbdf10e23c4b89ed3d9a675347387ae4a0f0ad732e353143803695597193708592420800, 0x4a0540547626433820a0f0820002022726c465bd01503203c488c836006c1181304a6fbbdf10e23c4b8980a0191b0d58b64ea5c62f03305b1ae7d15121e00a1a841043df0538410001009b00a44e032361ab6f40540c80f, 0xde80a80f0322446420f036534099be0460948c84026c89c9e275d9aad769aa7c820d05b56f4a1e18d59b0ef7c4388f12e27ce1eb9e132e2ddc02e32e2002f156e2aa2dc0018605a1011393601e064488c803608dbd013, 0x37c08c1291926c89c9e0b6ade942f0a0f3609d4d5ab554f70320f862469a05bd885c695eb3f194fe003977346f4054a6a7537db355aed354f9075e88333a9eb710727286876c268000078ce99d0009d61027f5ccb4f2219d, 0x2321009b2272789d766ab5da6a9f2083416d5bd287863566c3bdf10e23c4b898a7e2bc5b8bf184fe786b70b723b62171a57acfc645b800d9adeb6984014e05409f7be21c4789713e2bc5b8bf1814003c0c89119006ca6834, 0xb81907c31490050d7bdf10e23c4b89cc82e22805b851a0620cf099d889cdb9a72eeb44e812695dc5e05ca2b3db1e12069cbd33ab98d3b81bc21e9056a1ce21c007260a21440037a02a03c0c89119083c0d94d0266f811825, 0x820002022726c06c11b7a0260644882530c0cc1684192802e3b0872a21040000f0322446437a02a06ca68340266f8118252321009b2272782d8c302d0661064a00b8ec33ab7a50bc283cd8275357b341910f9d2ad769aa7, 0xd9a03237c6aa04940858cebc368635f7539c0b41661799d07464a5786f690218210e62b9692590860000500b9282dc00002003db97d4f810e0002022726c464078191223200d8236f404c1284100e02004cb50551da5b151, 0xef7c4388f12e27b4d06dc0322e00ed1971aaf5cb88009ce1d15a87400008c1a37a02603c8793219d6922b1ce1ce0000d8230322442082f16e101bd01337c0948c93644e4f05b00f05621c17275356be80a8c83605341a6d3, 0x322441291926c89c9e0b601e1041782b10e0b93a9ab5f4054641b029a0d369ecd16e10c73d724a1787ba87421614e2b1ce8b60b41643f99c95cb887330c2312c8430001cc108b6622b4b2c98600089c9b023068de80a813, 0x96c0cc194c2a073e928074bc33a55aaa74fd9079c082141b60ceb94dc40640023a01ea1493af6532d0864e170e80024a02f06727429800eebddef084300003c0c8911901041584300e02004cb50820002037a02606cdf023, 0x1e9b9bd015032ac8d2141026af13d89a0366f89b2275f44f24798b05524020800edce630f040000de80a81b29a08cdf6d302603f66819122094641b02321009b2272786ac5b2750820100280608614c0380896a0ac154e1, 0x86e1d149821294ad439a694b2e016f0793d34ac488001182bb9c0740005850a9be2e0518a8a27bc810c0000f4dcde80a819564690a08135789ec4d2a42c28540d94d37c0280584128d36a48a4857663af41b20820000580a, 0x49062d6a4ccbd1344019b21233ae4ec3f41a084a52b50e6e016f08c4d29643c9e9a562440037a02606c0c80f4f6af021ed348e0552414d37c269372b2348504c5ad4bd06c819aa40805850a823069b341a936c3c60fb7c1d, 0x134055592a442a06ca69be01e028058e72326c96549d92410cee8c947862e4828f57642cb8800bc37a11f91900002c05193459248738000660c5bd0150366f8a6819548ac8200131345876980fd9a9b8d227b57850420843, 0x54803c0500b93b244f19b05f52650277405523d498001220cc0cb7a02a06ca69be02603cb8a3a086b288ca2cca39297d27f000de8098191340555921503653407a4847862d1228f5a84b085939c2f1e60ea3a000de809819, 0x356a4d699a75945051664ac3cbe8488006f404c0c89a02aac95201b29a03ef0a20409dd11fe4a283076d147926c504000331229fcd5a93474064b0a15036de8098152e0518a493644f1e62f1935a6001bd0130322680aab2, 0x8c91f34e5dd68125670e42e86a4a920a495ea2d3001c9c1c839000104058916f40540d9be29a065522b208008c1a0132e20b53f84334f16e529322e2000c5a2494a9fc0037a02a065592a4036534df01301e0cc48a7f, 0x729eb0bae6e70085ebaec5bde18f0df4082000cbb802c2854da163be8bb0000a66f4054098192e05249b1ab0366f8a6aa45641004d16142bdef88711e25c4f668a743aca2fa2d33c2b78da6eeaceb9800001010032202de, 0x4749b8d22bb8b6524c1c7926c5c4000916f40540d9be29a065522b208004c4d16142a08c1a77be21c4789713d7a03f6680a016104b89ab5272441902d5f49fe4c9e338869ce74df2e12880193219d0ca1ecfaa1ea3c53204, 0x396ac0002ab1f14a5498002103e07c00042a486bea6c001c2cf50a85c4ea364a1600029c506bf1a866f32bc51d5a905440382a8580ea6c5602a00037a0260644d18b448b500aa4842a2440d8342c21063780c56408cdf00f, 0x27ede80a813ef7c4388f12e2629f8a80f42aa3d371dd0020304d43c0366f8a6aa4564100b0823da754c3c84ba412b87c2ab5278d1580a8751b27996d533634f7d32ecc824b720e67c8e53639eb3d60003cbae508b0fa1d48, 0xde80a81956403c0981b0868f10aa8f4dc5357d6173ba0040618b1350f1241be448b52f41b2548100b0823ef7c4388f12e27b4f668a7ef9c5562ab742dbbaa99eb0f212f30cae556a4f1a1c74fd86cf5800d9a0650ea6c, 0x3dd9878af16b535445371741aaad3d718c03c640b8795cd07cb60720e2571ea46924a5c400023069b4d76aef2b9b62343572b8000ac159db0bbc0001cf0abb4000217ae65dc0738250eb811834e18285ea1d424a1ca34ae6, 0x2c210637801864031bd01537c535522b208004c4d77be21c4789713da7af407ecd0869211e18b448b52f41b22e20c81685195b2662d9dd2a2524671839bea3e3a1364dd0d4f5f38042f5c591a225065dd70d4510e00da1e9, 0xc89b0a743b72a879fbddd17eb38615de000a376f5da000079714f66ac0ca1512206c1a1610831bc0637a0262695218b475264169eb000de80a81b29a6f80980f2e2af165119459947252fa2e20000d8231220d00ca15, 0x59526416c9d28264c2080001ede80981b032854b0aa42e26ad76afa44e4d8488340831bc0600187a9ec0a9be29aac82009a047b34b814926433947a04ee985ccb4568f20a8194d093278d77f38042f5d63aecb40b78532f0, 0x74001bd0150366f8a6819548ac820013ef7c4388f12e27b4f66b11e2a6612cad3e167a971ae241a7f3009410009b8d22bb1220039383a074001bd0130322680aab25485850a81b06803c488418de030b89ab4f67ad781a7, 0x86920a69be13462d122d4bd06c807a3c0820ac1702f548ac82016142a08c1a6d3d7bb340500b4fe0b41603a92507448a8f25842c9c8cea1b28a694f89cc77401aed8650fc3a0ad4f45079c0217aea9ccbade70058cda5ef, 0x590c27307415a9e8a0f38042f5d53ade2e258f9f0ad0006ad691b4e2a660b8800e4dca42784f0001041582e05e0650a81b0460d1bd6d302605407ecd0869211e18b07533e3a1c919d16c1682c99c0e80037a02a04c0d819, 0x740010aa8f8addd0a080003608c2082f0680ac0c96101e0e93db7a026855521ab5da21e192fa44e4d81701537c53559040ef7c4388f12e27b4f5eecd01402e86ca29f1dd0e704f360a3c858cec2f348b845b83a8b0ae82d]
private def sub_c_0_4 : List Nat := [0xc223310987215a76a33f150bc178000230682e86a47c8d249456800709ca42e85d0001041582e05ede80a819564a90b0a1503653411834da604c07ecd0746ad3daed5f42b4a090b19d85cb822c47862e67c5b3920b4164ce, 0xa465740000f0360d0118190820bc15b7a0260e95e1412160555914d34e33a2d82d42a584961be54810165056459787ba4a20171bc064de0593984d0c92326aed10878641756a77be21c4789713747b4c91f34e5c1cd06aab, 0x54810165056459787ba4a20171bc064e683a2686491935768843c3705d2ad1e2d4273def88711e25c4f69ecd15c178ae97139cc44cc259e167a9069eb5c5620fe05e0019bb20a783d6003b70b64f6beb2c9ce001c5440084, 0xbb0ca3780c57739a6f43b0bdce0108b23444a0aeaab3d6eb86a5d21987e909ae6cbb07c7096c02e1c8420ada47a4c6f5d50740002082b6f40540cab203608c1781307469c1a00f5785046745b05a0b085a152c24b0df14d, 0x268df04396e62d122d4082001bd0150366f8a6819548ac8200131345850a823069def88711e25c4dd1ed301fb342082f05c0ac1d1a7578b28a085625842c9c8ce4583262d919bc2b501682c357dd11e5a29452ac4380b, 0x6f40540cab25485850a81b29a0d0df01301e0e8038080131bc19856578b2a5ca2cc958797d03a0000650a83a00e06c1a1610111bc1982f012de80aab2548534df01301e104d5a7b5da8e913afa2e13306722c51f85d02056, 0x5485850a81b29a6f80785e3569ed76afa19c0ae6910b408a3c2f0009c20b64ccdf3883380003a00c0140237a0260644d0155648540d94d37c03c21a4847862d122d49217a01682a3653784890b51e1780002f0673842b000, 0x29a6f80785e578b288c9ab19c0ac66afac9534a0ea2c216812b685e000464d5b7a0260556500f57869c0c89a564a92d10cd19a001bd01302ab2807abc036534df119459947252fa2320001d00600a011bd0130322680aab2, 0x80182b0050805850a81301e104d5a7b5dabea7c02a9853e912041000178040070366f9bd01529a065522b20740100305600a100b081301e10c20a4847889015cfa98e0b420800074018028046f404c0c89a02aac95201b, 0x5642682003a008014030560bc01c04041578b2866a275f53e32502b0548b064ce19bf7841923ca1f3410e9c916446708ee2104e536c0190000788c91900109917b2962584c8c8000bc0200381b37cde80a94d032a915903a, 0x1d6f93531ca1e9b1c5400003d8f04100000600800cf09a69c42f0006f404c0781924e36f27841000de80980f03249cdb015c9a32499224ca2aebbae1e074001bdf2838206c0037ada604c0a80fd9a06cdf14d032854b0aa4, 0x4917a0a2835317e091e12251e6c848c9000a49c2f00b036be93759f83b1e419c328e90d56243c549def88711e25c4f69ecd14fc54412c542cadf775530f212e904ae1f0aad49e415602a1d43a6d93ccb6a8d3df5990490e6, 0x86b1e4198320a30ca568a8e70085eb8b23444a0cbbae510351c01e93687bb8af16cc36a6a8f1714caad06f184f58478cae602f07c3c96c0e41c45695c0a20001d76e6f404c0781936c4d91393c40e890208230680950a815, 0x42aa3c1a89192002c0285105e0ae3a051000de80a83a44e03c0c9b60264d89e248bd051503f6e4481041a02304a8541a98bf048f09128f3642464800b00ab100dafa4dd67e0e9270bca93bdf10e23c4b89ed3d7bb364ccdf, 0x29b7910f5e623ebd89123f1927315d18eb4c83c3da6e037b4f66f3658a1cd27e0b3adb91ca3864c6244000160c8190003840c81900000f0326d89137a0260541d13644fdbbc113c47862d03a240829201a023bd0094d9145, 0x5c599b64a8919ac8a9ebf41b61a448800e4b1446d8002842ac5152519a0005021e6f404c07af6448054a681924e06cdb6d3d9a93f059d6dc8e51c36c74c6d7f64ba875ca205400014003dbd0130326d893e4d264890b8015, 0x4485c00a85129b7910f5e623ebd89123f1927315d18eb4c83c3d94266c6d43e49100a02c824780620ce58c720c8a666fc6b0050d137145ef7c4388f12e27b4f668a4122805180a8e2dc5f8c71902e1e425cb2e167a8c89ae, 0x8f10d24ccdf0620cc324379622479c0217ae2c8d112832fd6dd70d07006b8f066619a84c50c1f641b5b6c7013ec2438edc9a3437848800042f5ccbb80e704a1d770c142f50ea1250e518c508006f404c0781936c49f26932, 0x1924c9122babc85c10f18e47e6d6f35a60f847d07a6e1220bc15c9812200007b7a026064db127c9a4c91217002a144a6de443d7988faf62448fc649cc57463ad320f0f65094c94566c6d43e01b747b4f66c9101601401104, 0x6f404fb780f4f62d80c9270366d89101558179b27a153323257b5a1122811078a80009d4d5da6c3c7304880001e064db37a0260542894d1224d913f6e27881d120410a2001bd0150a27319b14d02603c0c9270366d89164d, 0x7763a842822c14580000a0e761cc1213a246f11edf5ae5dcd39b02306803c0c81b244414130d48d356c3515c0000603506a00064cd956d2320010a80f03206c9137a0260557b1601cc83d020f4000e34ccda11cc0013a9ab, 0xd585d843000140de80985116c6ad3a8a85da8781a76fe6dcbbad024e76570cd7547a8bd3a9f4381ae986a59a2c05800016024a580007348322583989274c2839d82427448de23dbe5cde80980f03249cdb1bcda89d8c2b52, 0xd4821477d98d2a5d4140006f405409f7be21c4789713109c545000f0326d8c18b63569d4542ed43ce37b7927ebc219d76bf1a8a2a0f99bcca0a00ebc51d4763053f110a0a0000840682d9d43a6daa34f320ebd4c21878599, 0x326d809927c34a670f41d2449ec0d8b63562a176b8d42a08d42da1440467b79834a01f24e83206814c02abb0672202f43293002d0f4769910f61a56def7c4388f12e27b34b02b71089678a828d92ea1e2baed7e353328ea, 0x532a170f5a183a8803e02805e0ae4c028000de80980f03249c28a75357dbcdb18302a2d8542ed4a048b0d299c3d0740db8d42a08d42da14401f13d91957617bbdf10e23c4b89c3d051ce0427153b60a00037a02a1453a80f, 0x160aa478d300089c9b00a0091e4430000460d0078190364881782b9451580288500003c28a7b4ea2d8d5b7a026057b78a85da3d0a6828050001bd0150261445b1ab4ea2a176a5071a85411f6f01e0649381b36c48b0d183, 0x1d4338034560ce0b42f6bd26d0ba878a64f53ea4c9e3b3f0cbbdf10e23c4b89ecd14ebbd945f45a67856f1b4ddd59c75800e5019c338000140100646f1d400007819036be9bd01532c89c9b1b60262186749d00c78e3cc99, 0x5646aca48d30663a86700626c0b42f42e065def88711e25c4f66cfaa1e29875f38042f5d762def0c786fa0eb000144d5a75050de80a8b602603c0c927edd93ca6834ae452487a7b2455bd0201b046bead0ab21a60c8db033, 0x35606cdb122d9b5cab794921e812d0ab21a60cc1902d1d43382f49900d0b8f1d9f1d602e37cd05dfce010bd758ebb2d02de14c1780037a02603c0c9b602a1445b127051dbb2794d4ea0d2b910f03608d7d27b2455bd025a1, 0x27f59c7580006808c07819036488034566f5af79a0720d094b4b0d31a60000c3661a6001bd01501e0649120f44e4d809c9d014010060868d45241547614c001bd0150a22d80980f03249c1476ec9e534118345f44d93da75, 0x1e0640d8285f41790a8e650bdbb669b624e144d5a754f60552820416d93c11da43c62981983205b40fbdf10e23c4b89a2716f3201a12200d15833803d7a4da170834f434cf0e288ec526b6ae586429f8a88243b1121c216, 0x26c2d893f6ec9e08cd5a7550b690f18a60662dc16a2736d320034762935b41a4560ce00e1942e06483ca6f7be21c4789713da7af76680ca0620d3d0d33c2b94758844b2f5c941971a8e01719b408584720a0d084001bd013, 0x5c7c612bd67e32108002b5f0c03c0c83404606c910068ac19c01c326f40553da0fd9bce39b72eeb44e81215c140f517a268e87034e756e24a24b6a2b3281b88698006f40542f25001e1453d8190360a17d2151cc81091013, 0x2603c0c927051dbb2794d046be9139364f69d4d581b36c48bbdf10e23c4b89ed3d9a1790aa501cc81142a0fb4878c530330640b45bcc800c00e3b42e2935b4214e956be1953e41b8034c421e1501c578b56e2abc5c8ed88, 0x7e0039383f07e0000500c8d43ac0000f5f5db93da756f404c0c92736c057bdf10e23c4b89ecd30ddf069800bcd5c81a05e00003c142faedc1453d8b66f404c0c92724593c1a02310a1091e025ade854210006f4054288b6, 0x4484c86480f5f489c9b01924e06cdb77be21c4789713747b4c0583fa18594778f01aa29c5619810484d3c734e5dd681207217430a5190524af509f800030308610002102b056000e700853c0f00017e6f627b1de0000b03f, 0x8ac994670006f40540781924483d280134486d8198a63984fc0200619c2980037a02a04d12250066298f19b23980c40781924483c9922726c06cdb6d38b20a8758ce9d600d06c2e8593449f93f00000c198316f405528013, 0x33bcbb3ae95dc5e05ca6d8f0872f8ee99770378670004ea2d8d58b0cb222c41d30116001bd0134484c807afaedc89c9b27b4ea6ac0c81b02a665280e6408a14698a616e338020059282980000f03206c9137a02b1d815104, 0x504d913815ef7c4388f12e2614407819036be8b812716c178732851a7b4f668a60566641782e9564893da0441fdba510058ac9948ca753563ac5ba502093a553dc03dce00cbbd71aa28043c34adb0cc429b6c8271f3a280, 0x50a34f69cab4ea6ac758b72093a553dc03dce00cbbd71169e86713644fdef88711e25c4c6a8859c11cb3a93f1160001275ae5dcd007819036489bd3a30e41bb440de8b11d4829d1cba4fc0001867a378000426f404d12132, 0x65aacdd262f050003c311e524ad2f913f000231bd6d3d9aeb9422e8a6753cf171d19c00028828084de809a242645c00781924e2d82f0a605c06c17999edcbe815ca20ba9ec43ebdd9a054910e640883c02c564ca4652856d, 0x84324992242e0178cca501cc2990228505e0b81588541e34c5bcab10f28802c561d71a932c412335b6391049d326fc32a78ef7008e9ee70065deb8d5116784e767462ec478b567e2e14b8c457e323e06713fe8674372394, 0x1202003b7a02603c0c92736c48b69815d9b9341d132448cd95d5e496c8791f9b505a0b0151040f9338029c99a80bc174cf074001bd01301e0649381b36c4880af7be21c4789713da7b34289ab16c9d53d82826c89fb72fa, 0x4a03d01682c0552e70d4cceeaa141782e8fc01273ce656aa9c20800050024040076f404c0781924e6db69815d9a0e89b227edc4f25ba4847881d1202f05c0ac208340460950a96106b33d621c900b34c1682c99c0e800028, 0x84000078415f5db91383a4f62d81400901001dbd01303249c0d9b6244054fe834046536b7a044796865b2b205a65a6604200003c1d27b4ea2d8d582801202003b7a026064939b6245b4c0aecd151dbc1a14d5db2d90aa1e, 0x2440a0038080742d93d841edcbe82102f0573e002c6a8fc8111e03424239af302800003c20afaedc89c1d27b4ea0a00480800ede80981924e06c916d302a1090a9994a039812a0450b2d9078d305a0b0154d18d4834024eb, 0xadacd83e0002c247dbd01305069d3883305b26c28800074de809815050b280781924e6d891248478c4ef4336084000038080132dc208006f404c0a82859403d5e01936c4891f9b58575b728b36074001bd01301e0649381b, 0x6bfa2460ba875dafe0ff5d36fbbab18ce000f87c0ba375a67ca2b98da65848f8b6285db9c6f36d92cb500a147508c118bae185affc765c2869f2b18a800077da4651116001bd01302a0a16500f578064db12241f0ac73e51, 0x533868995e434fb37c177766db4cb091f284e35ca6d6db02a06701fe683737f583e766bfbe386d8ed7e034291acac7c8e1db5f718e38a8000f8769ba375ae60a2f6e16c22f66b940264c8d3b4233e5848f9424028511875e, 0xd496e0670d64029980b817000f1091f45b1cef5218d6000e51d43a674bb21c3b8ae2bc5b8bea4e31c65cd8ced5a38dbe722e4633800698728e93448ce000f85d1bad730517b70b611604fbdf10e23c4b89e51684732cff79, 0xd288f46b00003d854670004208b4ca5a0150001f0ba375a2dbba204730880a2f6e1026db289ccb3fde7bbb3647e5236988bd9a04fbdb42478a67885e4c35c455e132e25c4c546e2dc8e57c5d8b3adb5f456c8e2a9806138a, 0x823dff82755286001b5b7727fa28a0000030d109f800ccc97d1511d00007b230f4001bf3700e3001db9f0ba375ae60a2a0116dde72899f2c2e377e6da026d094cde4c1786b1ea5b1b8003ba2044408f1c1813db42a37e0ce, 0x1026db289ccb3e8fccfb8d4023586e143d281e46e000edcf85d1bad730515008b6ca2732cf99fda6585c68dcd9baa74a6da1507dc718cec163d35534223a503613766d5b5b44add687ccbaf1d27508ce11c15d7ea0d8f3c1, 0x408883ba6cd151b69d1badda635b54e941c782f55342280b77616d66ec35800724e525d0ba0002b8580b0000aac484a15a12c00009f11cb40570007247044708e000e48e109f13e00005fba2047c2e8dd6b98440517b70b6, 0x3663598e99b33b82d4cb832ec8951eb77499936c8bd44e09d15fe221ac0015914d3be7df1e99d000e8dd6ed3684e0cbb37727e61b4519b0000619c986000e0f69ec26edb5b6c2dd2eba575778b2ec001ce39e1c7aa8ba800, 0xb926c4d78007c2e8dd6b9839967ccfed323ee376d0a82c1bf0cdb1d33b82ee32083ddbcdc01af001cd37f73bedc2d9f0ed3746eb5cc14547fdd10222036d944e659f03e477ad123789d17c114833e47dc6ecddb42a0b0174, 0x16cf8769ba375ae60a2a3fee8811101b6ca2732cf81f23bd6891bc4e8bde7bbb3629067cb091f71a6bc09f7b6848f14cf10c177930d63de22950d3abc60429108f12a5f71b79f13112e038af4024030ac70dfa8434345658, 0x39967fbcf7766c8fca419fda65848fb8d02e3700fbc4247d17ad11d1ac6bdc1b42478a6705de433b8f52a1a757884779882461df5c012016971ba058ea5e3086f87ea8434345658b926c40b80010205c6e0d6e69bfb9df6e, 0x2be00366f387c3b4ceb6e3dc8e186c8d9000e0c996cd7c2e8dd6b42e71be0109cc33e515cc6d32c247ca138dde8601c060bb07c2fbfa81ebca0b72395b1657f45740184370003e1746eb45b774408e6110145edc204db651, 0x462b70486664bf4bc6ce0bc7a82cafb95f03b619039bebc375d41d275cfe3b08dc0002dbb73e1746eb5cc145da7ce328b8368467dc6a315b9999306cd043b91ca386567b5b6c22b739bf8abe993a8f43210c2e12ea51c409, 0x1baeb9673a8a9c57c788dd001b35bb394d51b91c395f001d85fc65b3a43046e80002fce37c0217c2e8dd68b6ee8811cc22028bdb8409b6ca2732cff79eee8fca419fda65848fb8d706d091e299bc86770d1a7579b346e260, 0xef6d091e299bc86770d2bc58c20366f102659992fd25e2233789713e2a36705e3d45095105a5e1bbb91ca386567b5b6c377d5ce7990e954abd2f7f1573a8f43216cf75c30b2e0d9001b3769b95f02e1d5a6d86ecc8356f5e, 0x687a24608007c2e8dd6b9828bdb85b08bca267dc699dc169c911e4d29000369efc1bbb61bbf1d1ba001ca376737ab46e8001b805f9c6f8042f85d1bad16ddd102398440517b708136d944e659fef28fca419fda6584a138d, 0x2aeddb611570004fcc368a2ae000cee0b410520003e1027b686eba375ae60a2f6e16c22c10f38ca267f69b8d19cb733325f2903076137727e61b450c1001ce369b76dadb61bbb9cd5ce5f4ab1eeb7bf8e91d47a1b54e98c1, 0x183bd1c070b29055dbbec26edb58baeae72fa54afe664bec792d75bde1bf8e91d4dab07dfdefb4730480b8007c3b4dbb6d6043ce1d1bad398e616e1aed29719b531ed13d6da1efe3a5d78ea6d53a6fd2096fb2be00369ed8, 0x731944e613228469f69f38247cd39775a27409052081169e46b1872175b58686ce951b5c828e21820000e11d102001f0ba375a67ca2b98da62dbb738d440813ba23f1026db289ccb3e05f9c021df03706c813db422c540dd, 0xa21f11020447f23ed082a072509cc19f02f26e486519f83ec1893266c73000d109250c216f7e19bddfbd2139be304400903b47fb859eac16364942811a107c508c100076971203d92ea06c8006f40540781936c04c142ca, 0x3b5c2cf50d91644a0682881439620f86a2d81a038e88a0cd886c8006f40559b00f03206c911cc8a804c142ca747cd3970240d01cb4418f8c7204828dc0005848fb7a026054142ca34e9c40781924e06cdb3a3da7b340500b, 0x66c00e1800f03206c9145420a09868463aaa1a8130006f40540781936c04c142ca244af215e51398cd860927ada6d40dc5405532001c300ce534b091f34e9c5d1ed39005c889e1a264bd9174340634103f2131b82016e230, 0x5780640d922e71cd9e2123e69cbbad3db274090398a05fdcec1319aea8f517a753e87035d3125832248de6d41a02593b58f2496b4610dc1b8001df52cb664046e000e702839d8730484e891bc47b7d6b97734e6cde80a9cc, 0xe23c4b89ed3d9a4838cf16e31c5c8e8006f40540781936c04c142caca2cd80d922399153bdf10e23c4b89ed3d9aebb85ba8ddd56764f32daa33c2c66a8c23cb8cf16e31c5c808006f4054e63360070c0b091f0260a16500f, 0xc34848b091f53e06f669017ae76ccbaa17016bcf49010005080781936cde809815050b2b2891f4024048e9203d457c808005c4a25fd91e24bd0caf8006f40559b00f03206c911cc8a9bbaacc610b04800037a02a04fbdf10, 0xea64944928b378e99e03bc1b008067dc88c41a4130006f40540781936c04c142ca244af215e51398cd801c30ada6d4a6a0f2c247d38927036a7f0d11342517a1a9961b8200808214608046e00001ede80981924e6d814271, 0x3249cdb015ef7c4388f12e27b34a52b5ef8e02db1e931e00034920b4c600001c62024800018e35779c8080039864cd95e90d2001bd015398cd801c3001e0640d9228a9ce39b72eeb409039826140f520faf4335cefa1c0d, 0x99000c6c80c92526e1e0311b84c97b4762e444ed34eb04c200ece66b1a594c018f22c5a46c8006f404c0a82859403c0c9225789c7699273b3636b696123e69f66aa7c7a554b51693fc870b48002c247dbd01305069d3880f, 0xa52370000c123ede809815050b2807abc34e9c40c92736c48a15e5166d5b4da8d90660b42880c8d85c889c5bc344c86c8006f405407813050af1650192446da15e5166d5b4da9cc29a83c6096123e69d38927037b4e2a02a, 0x4088fed094273005f288fb39967cb59321b80cc16c5b182001bd013264054078190365848fda1730732cff7aeeecd8a1028594af0d3a7124e6d8916d38db1500600105526e1e4c89320c41318f9a22004820d3b5dfcc88a2, 0x26054142ca4e20649381b36d868b591332d7a2ba3361b200060b7a026054142ca01eaf0d3819245db147d6f0685c93287a2335b5289b58b31d8f607c16e0cc3e0006f404c0a82859469c0781924e06cdb11f2c23046ca20, 0x85a2022dda10634405177e426370591a2251d6dd70d05102860fe582d85a5900c20e3b5a960db63cc0c830a5d740e40010820c4180037ada7b3780ed66405a40037a0260a0d3ed363a76b859ea2be3700000f47e8111037a, 0x32228a1f0a20000c5bd01302a0a16500f57869c0c81bda657bbfd10ddc76a2e0650e200007819036489bd01566c7322a02a02632502220b3fde95914d2640a1652bc34e9c4939b6747b4f6680a0160e66fc99006098f6430, 0x3d80980037a02a04c6480f03206d0222039967fbd2b2eeecd89923f050b28d3a7124e6d8914540540e66446d8f000c1300c0630d0404999a27b2d08717ae28810826000de80a8131920a16500f5780640ded341a65dc077f, 0x4c010028069a844fbca120730751657404c001bd01302a0a16527101e0649381b36d944e659f576bda69839000de809815050b28d3a7101e0640d9b61821f11020447e36464e5139967d5977aef05c81303305a3aa4dc99, 0x6f404c1427101e06493a9fc3808c1d00044e4d9bd01302a0a16500f0326daf457466c0e40037a026054142ca01eaf00c81b36c4881d0410840990ab8d3329414fde85eccd87356d4080980003a6f404c0a82859403c0c9b6, 0xc4001bd01302a0a1651a74e203c0c9b6da7b34528c11b74bc8c261db02940010820036c001081fa3040001ecf02940019923f5bc510000040057b2249ed7915e07c000de80983a2640a0d38158b31d8f60b71ce0cc38800, 0x744c80d936f04be8cb2123270ac209a74e249fbdf10e23c4b89ed3d9a1c41682c054944738eb0f92aa1626586b3ae4ec3f1455bcc7a0d54f1c6db1ee70065deb8d514e76852a78cad9d8316c9644ea36c0c273872cacd5b, 0x8014034929be0b43100001e064910714a21c40037a026054142ca01e064912bc8566d8132270824dbc12fa4e249c0dde832665909062008014034929be0b4310006f404c1376e01e0a15e019244055139b65957a12828f, 0x56be18f603a9a16997b0624241c40000a01723c3100001e0640db7a0260541313644ebebc10394906583120404c001bd01302a0a16500f0324895e42b36c0991384126de097d76e4e249c0d86266c732b6d9f4a084947871, 0xdde656c755613c4528fd221121f00000f6f404c142bc0324880aacaada94147c2b41e0bd389270e2010028069253801687100003dbd013050af00c92202ab2ab6a5051f0ad0782b05c0bcd3a710363ae2a02d0a33a64df6c, 0x50b2807819244af215a0f04c0ac1702f4e249c0d9b6da7b342165129acd8e656d4a0a3c3880701002667cca8d52fce482d05801002cbc9ed35d7b142c3484a734e70f81080001e0f81f00020b54e47e0116203e97779b80, 0x729414783a26406d07996424920c9a2726c0b817aca34e9c4939b6ef7c4388f12e27b4f66c5405a14674c9b56a7b153ac7b81906f7cd0c1671d3f00b943ce091b111aa662ce1f323a1f00000400a01a6b871000de809815, 0xd9a214388eb0f8cda2a02d0a33a64dab53d8a9d63dc0bdf3413f00be7048e868d5622662ce1f323a144000260560bc07b7a0260a15e0190364880a87c4ca28a2b07c00003c0c9226f404c142bc04c0ac75842edcbe842815, 0x4e2064916cd85610bb72fa0729414785100e02267c6a00801686cf643a0b410ce958e1080037a02610bb700f050af00c92202a0e52828f0744c80da0f5f46590924832689c9b0260560b817aca34e9c7bdf10e23c4b89ed3, 0x47ede809815050b29020190368806c8c936d944e659fef05c9590e666c4c81302b0c48f0179228a91e01687c00001002c8f0a20000784247e81110019036de80a936073e08cb0390000981582e05ede809815050b2807abc, 0x9325c80500c1d51b419839000de809815050b2807abc03249c0d9b604c0bc158424408111e0391b23272894d66c732cff775643983e0070100266502d8db3d8028260000e4078424088801302b03206c2887c0f800007842, 0x4c6ac141a74e29d6d12f602a6d8648915644895e20f4083989976f24f82caae83efc334b295e87cf5cc89977001080000f03206dbd01304c6ac141a74e29d6d12f602a6d8648915644895e20f40839bbbf762642d965459, 0x260a15e1b604c6acd3a714eb6886489141e8117b01bd7bcdb9a72eeb409038072d2c37a2c105396bd3110700000a807819036489bd015027def88711e25c4f8a85c1bf15c3e000e4c13426800d9adeb699c901e0640d813, 0x7ae57b2b6830f87685a065a5f15c3f2130e0b5c528c1db0e55ce094c001080037ada7b356b9c904c2d9ca2df7362f6ff8c10000985b00f6f404c142bc03248b69bae5c0ea36c732daa381ab958b242940000f6f40540c922, 0x8f33461e9720841cfbe0840840001600f032489bd01536c098099ab05069d38a75b4432448f760540b6422ca5791f406001036ac907a045ed150c25a11cddbc996cdda6726c18422f30b24c48f09a2d9d1a0d92a645c0197, 0x2a03c0c9b604c04cd582834e9c53ada2192247bb01b2440e41682a085150e603900003dbd015032488098285786d8131ab34e9c53ada219224507a3f409ddfbb2f659449c0df7be21c478971305a0b01547d0c403000ccc, 0x265dbc5b2caef7c4388f12e27b4f6683905e0b8158620840b63c4d02e4508e4d880e139f1180c43b40b9c2d72e395a2d1370720015af860e000007b7a02a06491013050af107a04565dd96501b8a91f4c200c9301080037a, 0x564a3c752040666584307c0000993a9ab01ede80982857869d388190366d891015b443257b09141e8101c80400a1464882b07200007819036de8098263560a0d3a714eb6897b01536c32448ab2244af107a041cc8ffbbf76, 0x1d71f680a04479dda0ea6529265acfcf69a2610011c941b6861ae2142a296c195d5ae228421ce3304dcc8c2f1520000f0a914a000078395f5db89b0264ea2d8d5b7a0260a15e1a74e20640d92202b1664c9492640e90a921, 0x5a03c1cafa03206dbd0150c4307bb996182001bd0130509c4130d344e4db698158f3347bb20d9cc3040007c0540b016b7a0260a13882607234c07afaedc89c9b1ab02ab295e1a703206c9177be21c4789713da7b340500c, 0x72bebb7019036489bd01592c612d0c562421080002616cde809815050b2807abc03248a3ec7e4ca29800039edc0993a8b635603dbd013050af00c92202a1f0168a918281107c9d232996b7a1514c0e83e0001521f01502c, 0xc476210ef385ae5c72b45a26e2a40000f03206dbd015eee658530000f80ac1780f6f404c142bc03206c91015084810532651451582100001e1090207c056de8098285780640d92202b1508c8a60001f01782b14c0302100f, 0x436e1b63e126be364000e69cf343c30c100003c0c81b072be83e02b0c410816f6e10a0b817a2726c0985b37a026054142ca57869c9177be21c4789713da7b34060eb8fd4091e1214ca0ead087a1cc324c24d0b3e72438777, 0x39204c0a828594e56c5aeb2977f87e8000840b5bd0130509c4d387c05d2689083904c2d807abc0560bc438d303206c913a3e69cb837072d1037a434581b8ae0e84491be000841071b800366b7ada67240781936c75b72394, 0x509c4130391a6aafb700f578be85b6cd152108169a70f80b83849a2c6f5d0ee593920549082b0324881794130806c3108742b0e64785d4ea6ad656bdb3e2ba98083b809e8d60df1fbb91ca21b5d4e92fe883001b35bd6d3, 0x840b7b708505c0bdbd0130509c4130d344e4d8d5815594af0d392736c48bbdf10e23c4b89ed3d9b5b51e0c142a484a0cd09952163c1843921c0995889345e4fd9637ae87740155c223678ad6723a20d59062000deb69813, 0xf0d7be681e10160f79c734e5dd681250d1aac44581984f42e8390c294641492bd41060039383d07a0002102d0f80bc078395f4de80982834e0640d81514c18bbb41d4ca526cfc5b308188000a901e0640d8395f41f015862, 0x324883e02f0840b4312041075b5329498b62882100001e0649137a0260a15e07c056189020eb0840b40d83904c2d817887859db97d08505c9c469a2726c6acd392736c057bdf10e23c4b89ebdd9a9412428f0741ea704e9, 0x41e1f19b2650ac28a51039000de809815050b2807819244af00d842072be8310514090ac02f6e04c2dab69194a128147d6f0660d03887c000108020264ea6adbd01305069d3882b055264310006f404c0a82859403d5e1a7, 0x6f404c0781924e6d80aa4836b320310000540ac1c80900ede80980f03249cdb23f4793202880004c9d4d5b7a0260a0d3a7101ebe97b5a20840001327501ede8098285780640d9b62440541cf6e5f41080200500c18828a04, 0x5780649103901001c28c6a4788102100904c2d89381b0660b63f034243328730620000e40480704c2d9bd01302a0a16500f578064939b62440ac1505141f0afb60910c489eb6cc84ca892b783a42a1440002a0560e404807, 0x5e34d594eb9a28341d0000c4014288420720200382616cde809815050b2807abc03206d2877745865a7b2040672fc3e0000a21081c80901001dbd01302a0a16500f5780649146a4082983146d972cd8310006f404c07828, 0x4c2d9bd01302a0a16500f5789c40c92736c48ab6a3f4780ea644d305e0b864cf871bdba680910e0aca7483a000188028040a21081c80800e0993a8b66f404c0a82859403d5e27103249cdb6d305a0b27b3981933e30d03a, 0x4f916d6e07200009eda05000009eb74ca0540c984aac0980037b3f2064007243020540000f6f40540981936c0a15e02616c9d41c808012108288620080143e03a66ddd8200569f004c0006200a0102884207202404007, 0x2b629800194366216f5087000def941cd10a0009096142a8b58813e7b55d841800e1aac8312a437c1c0a6e410f80000b0700e0003943560e00000b0620c4001c12aa0c40010827d2395b8288007c3db0210006200e5ed03a, 0x1fa37c0011f3328408e27daec3f4000341b237c001212858646c80024235510774b415588e0d5000484b0a15e1b5bcd25562e8298548151837a869a5caf0354007274a634c007025acb457259b1820039217815200392728, 0x2280010a9612421f0418871aa9b885a04ade3540016142a354961221be693ba5e31aa003868df22837c00398201dc8fbab23f19e883870c6e450007286a241c0001620040000384638400000c6565dc86fb27cf8216e55a0]
private def sub_c_0_5 : List Nat := [0x45ac409f5767b450400118e1a610f62a40c4acae01370009b885a0422828893914000460939270005c8f670223a61132d6624e0000b11d23a0039217d23a0000b118230001bd9f22300013710b4080e8210511ab6a310085, 0x704050c49c1464d5b24e164ee56c0013724e3f4cc91f10e463869843d8450a595b441dd2d014b00049cccf0d690298ef907afa554ad800e0493869a5cc225540014bc6e06ca5800e1b683102fa200e62eb14b00049c8f999, 0x20e58cb18006907dcefe412c6001c17295405880038254c5740001b349dd028f6cb518dc4295b00052c6a9142444b30c8df7c2400d215b1be0008a19923e49c438fd26e504a5922259866d010034856ca5800e4edef94726, 0x2b6000aef0d3ee588b6171033700bb8006f67b4b88006f7ca4f416c0016a3100852d600393729e48053812e75b6b54bb97d30566cb50001be52c6a9142b65a6d788510f881c695b0008413e963ca77a9c6969000574b170d, 0x5a2b5972676228001bd107691c358832762da0c6f800e1a450a58d51be56d8832762c5e0bcdaf349dd01d0d5001c34b6171033758bc800e1a588fb95dc5a5e0000df296354adbe12d45ad0827d23858cbbd56036693ba5e2, 0x6c2d358ab2ad060500037ae1ab59726765a24500070d16c514bee7620e001bd70d690298429072c65546f9142b62d8a297dcec37c000162fa5f4007265b65f4003462976a0cc927aec56c002152435d8a58006f441da470d, 0x1c9dc2229312003923842704e0000346f5c35051133035d854815acc6080014d302940c080037c1c12b611302001bd70d2c47dcaee412c6001bd70d620c9d8b6832b6001c6814bd40500001420005000728e52e100a702, 0xacc654007247044548a800e1ade8b18df2aa41c8a0142b794c1187cb50064b896c069907bb18fc3a4d913d663022a6bb18f001c37bbf766f458c6f95520e4500a15bca608c3e5a80325c4b6034270626b36112e887abb18f, 0x2b658c001134ea82b86c1d458556ba15b000deb86b27730515726532aa001bd70d5c8b5968df9ae68b09c6662280006fb7ae1a5548391402856f298340461f0b1da82d85c40c98231e454cad7643c604838006f5c34ba015, 0x20e550e31be1be58fb71716218809eaa427a00386b7a5a3e09721903137008d993ae84f400382709ca39211b27a56b0f91b000deb86ae45acb4483954bf35cd16138ca45c40037ae1ab916b2d12a8718df114320626d2e66, 0x20e71b8697122b896f49b2eeb698c7800705c993b97100041ce337ae1ab597213d3057a4b8993eee8b113a0ab4c4f400727704830c10006f5c35722d620e7189ea2741456af4993eee8b2d313d000640c4da52b4001bd27d, 0x28a41ce322741461ef49822b463c001072a86f86fb7ae1a05116a4e1a697329f6e200e60c7e1feebe0af49950280008395437c37dbd70d0297ab29a1e4ac9418832762c63f0ff75f057a4ca8140009d4d597135b694ca800, 0xaac4f4000132a8d2eba107001c35bd0d50e03540007029a05038000e1a41caa13d0282d8a297d31e668d65734584e3290140002d8a297dbf26b00018f27a050bef0d28a2d8839543046272911b4595d0cd00027a050bef0d, 0xc3b1854d19db4470cd8800e4c128250000265d0b94c30660c8d799976b55a371b335e000099742e51bebe91f329558d78004f6be97b2bc685934cd00000e0280593dae86390549131e0000980b01401cb91132e9244f616c, 0x5f488015831067344d896c3286d248cb193a9b2be8993227dd2beee701a507a19741af5caf0585ef87630a9a33b690e19bc00008c8f9993286cef51b400004ce602baac7b248cb193a64777380aae528cba0d7ae5782c2f7, 0x3d92464eab23f1880e69b1061222749103a07479c0b22509c9d7288bc855dbbec2670dd9a1e893620005a69491a160e8800038820e8000057344d89b10000847a0b439a0011693eafa704000280263546e9df3985376992c, 0xe6cf1091f34e5cf6c9d024102bf8e88ba3a7b094e3761b8daa036897d033ceb000d29a686e6aef1637000024e71b4d4eb77e87b5f6c1051c474c005538c2160e880005004dc18dd3be730a6ed30540ae1c9c1afa840ca556, 0x178499351d7e60fe9e0286172001c1a2503e2e79ebfc81dd410cb69e64ea0ec6c0619019f121a4d7d0e0941933da4c4b424248edf7672f24800112a267f876000383da675810873102b18eb000050e0c6e9ccda6a6939738, 0x33285415cd19626452beee701a507a46732e161eb9d9000068ec1d8001c96261d800004dc199d3ad793269d0248498000211724900038344a07c5cf3d7f903ba82196d3cc9d43ae2490a60ab0cd81b0926bd4d2704fa1c12, 0x87a7324ec37534a548829c185ce0943ae1a02cc76e6b16600009d742267301598f35e030ba172aac5b24e9f80030dc409d1184b82e895f1840039a72e0e430a349f6184002d2cb115817e94c611743406157caaa49461000, 0x86e6c50ab8d332ed620d569285b24e9f83ef881939262ae311bbec1d84dd9c2ed63b05d4ec8309113a61c4e43ac2cc1094a0e63d040b805b8b80d75d6604c8f328b300004dbbeae64e0acc7d7435e030898012e85caab16c, 0xb076c0001c318768005563d86c5eb9d632eaadc05c03c07640001ed0a758005563d8498f05c0557a5246858362002abc650b0498006ee2dc782a88c200004c1402b31f5d0d7801018e0c6e9742265caf41df3985376982a, 0x3d2002e055121c7a000028c41558f602a910e0c6eed318476410f68e341cc931e035076ae05e43b63e0f09e22aedddce6c2d5cddbc5ed6d2aab0ec80003d8e0f1000706780a009ed84dd9b51e6d134dda1f323c20034a48d, 0xdb0b85bb39b1c5a1f602e96138ac7100005004c15488706374ef9cc29bb4c15c393835f508194aad24cf65a67307664c9e83d2085eb9d632e7cdc01d9001558f494a701bbcf99db3d2002ab1ec0552214a910b80498ed9f3, 0x1aae0c6e8e21de52839b80dde240ed8e20000a05002a910355c18ddda6880881db4ae24077f3b3a65d8778000260a05012c333558b621571b250154881aae0c6eed34400ae4c8c23b695c480efe6c4e81273b5fc5d9bbed7, 0x553a6440d51ba4b11038d1330e4e099439a2d2499103b65d80002802641c15afa25863ef45742e444cba3834406bc061bc0023546e9df398534eca1571a66620d562d86ced3327ca638b9c1d61203880002842ae34ccc94, 0x1f15e067d531b833c000dc3d5c2caf8dc0000a1c18ddda7cb89d0243a62e97f6c21b8dd86e000da6e0d4a89e5ef46067a72ce8540a0157c3ae7170323cca33c006d3706a579b1d3d84dd9b529cd1301aa38cf19e00014013, 0x2265d1c19bc0547de749f80023546e9df39853769976c40c9ce0881333106ab4942d86cc6794a0e63d1c02c635c2433a5d62aec0991b77738b83328cf0000a00992c333558d982a910355c18ddda6be91029a2203bceda57, 0x260ad7d12c3489ecc79071abb4d1002abd15d0b91132e8669c19af018128de0b3064389591f83ef3a467f380422c8942723a0eb9445e42aeddf61376670d0f448b30000a00982b4404b17d18fae86bc060e256441ef4172, 0x38520a4000050389c18ef1abb4d239611ba9ecd22fa0540af28b98c50740a5073700240ed6948b22795e90ec9a542f488a35d4a4bb000038894778004f6be81502b5ecaf0c1e4d8b2710710000269390f1722e95f467800, 0x3a60027dca635c6f000013050690b0a2049c8789657d23847ed781914c7046a98e19e389c18dd415b4d3dafa0540ac500ef2ec5371039839a2d2d31d0291a5071ad4281aa8ed6c2ddd19dbb058dad3e55e93ae76468d7800, 0x5fcc249a226af46f0000cc042f5ccbb80e704a1d70b2006e8cac9d315af5109872ec62b400028042f5ccbb80e704a1d70b25100306eed30540ae889bc08a7670e845001b4c22da53a7b61bb3573ea1d6579d9000564368ad, 0x8feb509884529b8831eb982a199b0e8f008a00009a20258e0c6aed348f5e0988217ae65dc01da0640cc83afaca2e60b58450c06f2f48f0c3a114007380424a1d70b2511d6d1012c70635769a47af02b76bed86b6dda04ec0, 0x6ecab7134061e4fa03000070815c2b80005004d100b349c8789657d238298e08d54f641cc70cf1c4e0c6ea0a056be8d218fda60a8064800660c8754d023e58523dafaf06ce5d0038726bf9c0217ae240e8197d28e015e9da, 0x6ee5655759a43189dd71bd77a6f000028da6aac71eaa7063774a295140dd956ec2d80dddb5db8dafa29c0e87558e7608edc2b0e6933e2935e00369a95415cd9e2734e5dd69ed8240c1b61bbaaee8789c829bd7a818000295, 0x6ee54cf3b6b175a2aad9032060000c1532a6000146d3dadb60baaac6efa575778b3b2000098282c28812721e2595f48e0a6382355c18dd19e82b69afa056a5555a0d22da5071af70b1aab0dc8c0c09e15e8692a06bf6c784, 0x53d167a19e7206000098d5da6e0cecb76d816e36111c14c6909602a057264ed1a82e040c7751a0f2e6f569e72f7a45339093ca26df6bcc7def38a3903000420770ee0000a1c18ddda7a507189e5efaaa8d61b559b59bb6c2, 0x2a033079e1a2626f1bb36a3cda269bb0b1e59a0f2800706783616c06ee79d87dd937800009ab24404b06782b31d178c21cc5f482a4880285c9390f57d382389c18d5da60a8500ae37852b8d0734b2e00ecb76d85b008190e, 0x25833d7d20a08b2440142e49c87abe91c14c7046aa7b20e389c18dd34863f6982a0620ce36c37917178e6184033946d7b985653ac81f380422c8d11281e0a5555a0d22dd6c34c99d2875aee9e43b4780d40790965c28d48c, 0x550de2f1cc308067289ee2075e245a473da7b800013054828c702b9332440142e9d7904181ed3b43bf7761b3876942fcb38be3b8f70000620c10f24e9a07b4000130540ae748328bc6100cdaf3d6000140130562ccc7220, 0x8ce160fd00070052b772b292200a170ee55717c309ccc8270ed2c9c0be7e4006eeacf17c30861000828c7651b4c730f900005004d5902b5f44b0d227b31e6390549100487a1ca2049d5f48e0a6382354838cf1c4e0c6eed3, 0x8221b80006e0d1a203400003892d018000269390f57d238298e0e1b2c2e0d056d30547f83027857b9d8d7950db1e11bb95955d2290c59ac4e130ded8037a0010518eb81904e19fe000879276043f80000f5163f600377694, 0x44033e1705749d5f48e0a6382354838e2706375d1ed3055264f59615651bcf70329a091c779daaf186f773802947c8fce941c67e84f058d5408cc25183f717cfe1bd28031360ec270add9b52033b1a25a1bf40d1cd11df5c, 0x59c6dc4dbfb0be0000e24c4100000f4e53f6000146d33f3b5b6c1756ee564fb218baa7e4003767367d756dd42f699cfc800c40734f70000266100cdaf37a000140131400ad7d12c3489ecc78b331c82822c91004878f2c39, 0x7063776982a37b178194d048e742bc14a70076a2c90e3dc08ca6daf0be5d8000280266cc71383294e00ed0731de0ad7d4912382986a8ddda69ef2897673021f30abd58da533b1f9b4b2702f9fb3a7b61bb39b645b0aea208, 0x4f641d591f205663905491004880960cf34863c1803286f3ae4590320600009a4e4148781502b52a740f6cd09d60c8db80005004c3702b5f44b0d227b31e2ccc720a08b2440121e3cb0e51024eafa470531c11aa41c678e2, 0x43c0a9271039a0768779f2730584e085f29b7384385f00004c6aed3056be8961a44f663c5990731c880678e2706114f286e2ecac8db94a7007c9cc20a9220090f43949d5f4e082a9a091c779daaf173a2c85f21c17c002fa, 0x36e52839b80207341238ef3b55e22c85f21c08cc25c03f93374045e35c7cca8694cec278ab940a307db60ec2189d0dc2f8c3b01a02f8000263576982b5f44b0d227b31e2cc8398e44033c7138308a794371765646dca5380, 0x398790258cc1a854270c8c427868568f35cc4c7348450000a8159eb37a7422f4d00641b80002802679415afa1666390504592215c0122049c8789657d14c7046aa7b20e33c713831ba690c7ba3da60a85006e2ecac8f9398, 0x1aa9ec838b331c880960cf1c4e0c6ea4e41487815afa34863dd1ed3054706be8a6238116488020af0b8f2c390bfce010bd725065dd7380dde1b8b0ab28de7c8dbb98932768f01ed9a11e22ec9c064aad3c20d8bda50eb069, 0x7063752720a43ce8f69a7b348be81502b019200198329a03bd6a61c3b5bb82f9bdc504f993c6eca222ed31b33f133423126aae00e7c89e280af68c6c1d85cd0623850d076023000704118230000269f48e46e0be00014013, 0x566391012c19e00a1727b5f587081976e167a8af903001670301760000a0098d5da68348b11c0320acc722025833c0142e1ba938d22faaae1622f86057a9e0568692a040c0027d2395c45680005004c6a98e4404b0678e2, 0x6d479b44d372043fb4c1d30000a0098ae2380641598e4404b06780285c355c18ddda69ecd22fa22c40d7bd571e5c2cf515f1e4001c19e0604bdc57736e5c4e81259c174bf879e913782bdbb1e678b760790f200035769916, 0x5efa516e6763f6ddb6b6d82eaddd05eae1fe0000c3554160034a383604783616c03caddcf3db8e877674d39056d778fd800707b09869e5000e0ca8676114b734a09ea59484e9ec26ee79db5953ab0ee3450ff1fe000f0376, 0xf08ddd57159c588610600070676b616c06eedaedc68a703a1cbfeecaf4634fd8000260a13dafa399944573273486f4fb91c4fa064c20a01aa6391012c19e389c18dd49c8290f6d31e452b8d0734b2e00d45f415a3ff0d5e5, 0x4c1402b1666391012c19ebe90527b20e690c7845068484a104692200a1702a932354713831bbb4c1883386f17a459cc308064dee512387dc574eb1fe3bced6ee70155ca509e0b05da9645f4f03bb3b0e3d547edbb6d8, 0x9383c8790000260a11012c19e0acc745e0327317d27b20e7dcf91a431e82a4880286e2b88e42e055264a1121068354713831bbb4f77126aae0c17b8589173ac81c5f2ec3b93c0e3cedaa8fdb76db1e11bbaae2b38b10c103, 0x31e1141a121284119061eb4152440102a932389c18d5da70de2f1848823c8a53803b4780f6c5d9383fc79000026880960cf05663a2f2fa3489ecc7a0a92200a1b9073ee7c8154992844841a0e2706357699033b4780f6c5d, 0x882184776941c627b551fb6ecda901ed8f09a25bb8ff207700ff1c3687877990aca7a11800142242ab93c62c430c8cace5020600050142243cdb9775a274093162f423cba6e78ff00004cd20b331c880960cf4f641c15afa, 0x35d4a4bb0000265089083414c4fb100f200004c140452844841a0d54f641c5998e4404b0678e27063752720a43c0ad7d1a431fb4c150469232640142e4187ac8e1f73e43c8194d048e3bced578c39bb9c0126294214da019, 0x258e0c6aed348f5e0871d0294e00398a0e34690de8ef1ba9ec83afaca2c9f10176d287cee01fbd80dd901ed6db0424bab77225abb310d22ec0000c0d21a4002dc29b222826bd1fb00035769a7b348be84f2bdc9a5433b088, 0x19e389c18dd49c8290f02b5f4690c7ed3055200198329a017c779d037a52b8d07370076a2cca40050b87946e8706ce569763bf8807a3273e769aeb1fbd80dd901ed6db0424bab7764644b57662f103b6e697600004c14220, 0xb08440001331c0ae2f1cc308064dee513eec9d0494a0e6e01060ef3b5739060000269390518e0540acf6c8b9d643856c59350830000134140a815a953a13acf6a0900004c14046140114a11210683553d9071666391012c, 0x3ecddaeaf8442c0000982843c0a81598f49d341c19d0294e00ed073141c68779422420d06e98eda66f479438422850fdec06ec80f6b6d82125d5bb912d5d988eaf881db7350a000026828c71f23d0c9cf996b4280034a4ec, 0x1de742bc14a0e6e00ed45921c8513e9f73e4c9d0b219b812b40c8460007b0c21f7b808640002870637769a1623e7cf30e9457a85800013051b4cd73831ba8290f44195a214439fcd00240a86941c79db0e940d5455d91ec2, 0x378dd9cdb54d5a5d800028da7b5b6c1756efab8de0007060ac3c84ba59486460cb1e674cde17600004c229422420d13d9071666391012c19e389c1a4e41487815afa34863c6aed3054118bb00c0032461720c0660ca68247, 0x2695e8f200005004f9c0212502c9d72887ae65dc06efeb6e0c6e8cf49c828c721e05663f6982a8db17806001398610dec9985d0df28a7d2387dced1a83c0790f6df415b176758f041a1a4a861abca4c451976d28242a00d2, 0x3ee82400013042f5ccbb80165d6f9c1282844841a38319e9390518e43c0acc7ed30545d8198329a091ced578932b522c80c26217cde8f28dcf3c8fcbb0070e0f2666bac6b8bb000026e0f69b27c40348de376d816e184a26, 0x8de118000130be1181a4bb99a47c42daf08c0000985fafb1bc5311f9756bcd984600004c15afa2586913d98f20e35769a200542cd0f18e49c33c7138308a484230212ec741048330653402280002663815c6d8bc030dea09, 0x1a0f0f936eebde10a0000380f01e00016a2d3550e34180000580a71a6664a209000d20df1b60258dcbb0000267b0b6556b5e470598000269ecd212c5f48801590731e114040090831b50f24e0660c823045000118b0921, 0x29b1045a6941c6bdd5eeaa949cd891f34e5dd689d0240e7ced06295b5278233a16c2286760376539b63c240d3966857a55b098858001a94e6ef90c800da6e0d4a94d016029d195e078850662130e46866e6d853addb61216, 0xd5428043994da69eefa21657a4ea83873e768314aa19b53b00d3376dadb63c231e4a53ec3b07600004c1404a0022806a82b5f44b0d213d16602805c912c45d8713831ba82b69a7b4400aabb1c1be829a49cdd9ad7a8da398, 0x167244b12204127064988536935801c419ba3549e9761c4e0c6e82a169a517bca40ec740ed14a7001d8000130504b0d20b30160a97d02b27a02a489622ec389c18d51ba881049c19bb24c429b49ac00e208b4d28bde520e3, 0x613b01bb1bcf1686c000135788590c80004a5ac3d2102395c50b0000260ad7d12c3484f40580a08ab90a2f7536488059c918bc588198322ec7ac71383412706499940edce0109d04e57d03b00005004c0500b056be8961a4, 0x52a52839b8043b5c7308ef4460003f9a885a874000130501d01580b0145900183428451572327ca677cd96d3055368648a37070f06e8ef5efa50bf5534366a2f2571be85412be11438000143835ee3776993a048bfb4d691, 0x2d8c9c5bdaf062840b111c91659275803860865c1a1ce70085eb8f052a834cb9209b4e0051c3c4466a2f25712a08700001c44688c002253180877c380de888c0001305602c05164006c9ca12e428bb4c1521c21c88d0e000, 0x788527d8cb09484c39229d8543915b761da6f01e000e4b139158000e6a57ad00b014a75bbcdc452000a2ae444c8a000653bd48b5130000261d8a1034056be8961a427a02c050455c9dd4d90d5da69ec1545e924638e31ec, 0xe6a56d493a048bf85073b2460ca6eb271ba82a6b80328a21c5343185c77d3dd578ca2797bd1837e1fcd303cc2285360376db06f10583c000b30d4a73b5a850000131abb4dc187352bd6b9a1df69000c05ba34f60a81595e, 0x27a02c0507628487019c943d81141a209450d20713831bb244b11ebeea6cb6982a0e6a56d483c3c07ce526945ee0f000028026117ba9b23483576980b0141d8a121c067250f602b5f44b09ec912c47ac1a209450d2071383, 0x797d0e80ef2946fdc01da078000140130160283b1424380cc1902b5f5250f64912c5375938d52586909e845068825143481c4e0c6e9ebeea6cb6982a078af565a72d296b0f99a8bad2918103c00004c140d5056be8961a4, 0x2586909e80b014115721450ec0d0a121c0660c904c944507b1a44911c4589c19eb9ba8b41e7380429c8e85f40780000980b0141d8a121c0660c815afa9287b2489629ba8b4d212c27a7ac228344128a1a40e2706b90a2a7b, 0x134439c1a952941cdc021d2e1984778760000a050074056a90b2003922718c712142bdd4d96d305536864a1b146e0e23c3c1ba3bd7be94557c692cdac3b23b8d4376737496f26c2d5a79ca997b770f3b9787600004c15afa, 0x242a90e0c912c8638e31ec2d800eab11c9260c01948b9253ae18076e70084782ab41a4837e6a9d28a555ecda1470f111970bc85401e000026298a2ae4eea6c815aa49225b08e493065249cc65329a0c275964007b4c15076, 0x660c90f24e9a0870001a4258be97b2bc2f66fcf60b304a508df800026bebb79132c4388bb1bf00004c3b66127c8b6b887a3066f8bd80071ab00a307600004c14045eea6c86aed34f6690962fa4400a81580a0164f41e215, 0xb4c6e9cc3274520cc19482452000140130540ad3da2025887067cc02e85c86a8ddda6692180740ff0d10ebb542065237e28aac0c57b933963a52a99f3452002bb46e06134658a57323a53772bdb3a874000130540ae2f46c, 0x5f41cd06e112a18698421b45e000140132586906aed3184c9ccca1e057178190331ba9ed7d220aac76c428ee4af94c30d7837c534716112a186af23084366a115800026b90a2f753649ec962fa4400ac0621c2e444cba0cf, 0xa0098450788a46a8dd5c8517ba9b2da69ecd212c5f40a815c5e4380cc190013d70b9081622382666847792369a4ca1e332c9c614414560d329a1969077c429265c6782e022f351986f22f72a1a5308a574320006aed3, 0x271b10f24e9888a4000280263546e83c08ab90a2f75365b4d3d9a4258be91002a0568a50c972226550ba0cf92369a4ec99730c9c198329d3221080fd185342ab1db10a95f29d7829b844a861abc8325842f743754cd4219, 0x2e833ed361a730c9f146614203f6ab085ca65370895043a0cc194884320024ea1d018874000280263546e92c5f40a815c5e0660c91480c0027ae172102c44704cc91b4d265939daddc1849308536994e208341dc7e915800, 0x460000140ddda7cd89d0240e68ad7f0f8461a6858bc520c8c4de78b20c001bb2adc568c40009e281460e9ec24600000f679456000140131aa3741e0455c8517ba9b2da69ecd212c5f48801502b43291c77d784565c889954, 0x4f2aa08bc15d352382c85900007a7123200004c140a0e34471084381bae8f6982a05684e65a31d84ddb6b6d84f2aa15797582ba6a7562c5fc1c9a4c173766ec000a06ee4fcf3953d91d0ddc0edf19198392310002a845650, 0x27e79eed90600004c1402a0187b24ded31ba5b08e494184498f05512a01e800c414210e0b11c631c280159064607874a0ee4ae4813c71a37614119059dacddb611176ee4fcf38c41d34e82c800d84e65189d822e0000991c, 0x260a01500c3d926f698dd2d84724a0c224c782a887a38c280a805960594083278e3445f611e56ee4fcf3ddb0b200369b023c0281bb1e6619b5b6c5da55ed0fa1f8d24a45c003025ee783ad13a048bfb4d32fd36be360b77, 0xc2295c2c80005004c1500c3d926f698dd2d84724a1b2184498f007a002588e32e428bdd593e1e3be1670d6745ee291811a8e6dcbbad13a0482e97f69a65fa6d7c05ad82419bb9e713fd0eedd185e82382c800e4b13483000, 0x640302549b928164ed6ee24c16400028026638960b32e40ae3600186a7b23c8332840324a02a9360c8b65af2385890803438c3546eae428bdd4d96d35f51da680c20f4498f05a9aa2167299dfc3c8bcd4661bc8bdca8694, 0x1b4f6c7846ee72c4a743bf0a109f800c23a0caf117000e0c503a3da60a8a00c4d83b09c2b76538da8ec6890d0d0faf4115128edfa08e0000a00983c08a9ecd212c1aa0a8158dd432638f616c1676bcb91422391e636033, 0x284e60e0da641444cb145e8d91d81a9760660c80084a8733405a1941c7a52d7c93d542797b823423460882953b76a4536379c88ad5ee4e11c45ca858827eb8dbb111376001c1ec2d80dddb5db8d14e07439f4dd96b488911, 0x3f445d2b950af08c800013706b90a2f75365b4ed31e864f985842f726686ea9ae33226b8a85e74620000982a056879270cf8bc0cc194d04320001401308a515721bf7061646a8dd079dd4d96d34f6690962fa4400a815b8d, 0x1bba53616c06eedaedc6d7db1a285eb81d0e961cebffdb8729cd752bea2fc00013e69bb9e23db2a4666d78850640cc152389c88ad2b8eeaf159ca80db22f4a8340bf3b01a0005afc6e2151c0003323576992c5f48801a14d, 0xddce00a5295b528c91c0682a445cabb77d84dd8de1f1e86479425f354b59e2f8520a400014380295bb9c18dd141b4c15950b1095c71e94d541622f8bf6edb5b6c2586ee72c4a3f1e87c22f9aa52a4000146d34ae38f55383, 0x28bdd769a2d64f7d0ccc940a4b8c87150b5245cc88682af79dbb9f635db0ba1f360e6a708f3e4b9e26c2900029a77cb16370d0000140130026c815c5e066030a2ae4be866620daf85c5daf20d5706377baba3da64b17d220, 0x5004cbb5e40540ae600d570637572145eea6cb6992c4411d8296615ee4cf4a15233208c43e2014d55d719f321d6a429000026b90a2daf2d6650a6df44af5e3089502a4000098d55f44b0bb5e44626c815c5e066031c1ae4, 0x8ab90a2a3243c93afa2320000a009976376114a2ae437ee0c2c8d51ba0f3ba9b2da69ecd212c5f48801502b9817900604a0a45c88997439569a48c9d3d0c9c198323d398442af7369a50a9232000514b92e42e9658e5000, 0x2839d873e5ce0f616c053ab43a1bd424a27c0001327c0ae2f032066e0f773802949c82d1db4560d02d0000264e8122feddcf11edf3427c0ae1702a1dd59e2f8db0b14ab4d07765fa6c4f85a20cafacf7462cc16800013, 0xd80795bbdb853d8c348b8120c00014383da678058b76dadb60bab773ec566eaa18162000140a070627d3971a1bba53699e0d85b01bbdb84e7b634d4153eae6c58dd478bb2458800707cdbad07313ea7206be423c26ee789f, 0x8d81280080c08a6ca2f0320660aa3b2322ec6eca2ae437ee0c2c8d51ba283baed33484f916b279a10e0ccdaf9291044285a5c643ad499113eaf565a7235dc6af38b120cdd9862cddb07d8acbb8430eba0f85a000e0d816c2, 0x707b4f616c06eea7b6c7433ebe21d43a62147940002805717819b831ba28369eee7007e8a52571dca55395788bf6a49d024e761617f69a1627bf7616fd80dd8de78b20c001c1ed3dada1dbb2ccd802c4000280269ec1583c, 0x4f60ac1e46c018114d945e0640ccdd85a9ba0061702a8ec8c8bb1455c86fdc18591aa377baed33484b1105af2d7104ca085068536681065c627c872bd4e56a4f1191c22542641e56edb61311f62b2686ad86a4700005071a, 0xe6db0b6029d5a05bfa1c0d7a824b6a16f0000a009a32376114a2ae437ee0c2c8d51ba0f3ba9b2da69ecd212c0540ae2f46c8ec0cc1900c0b53751c19904621f100a6472b8c4f90e57b6a74a1f30b40037712647200014013, 0x6520a4400c0027a248c4187a8e04fabd5969cb4a2591dc8e8000281aae0c6e8a0da6690962207007e8a52574e55e308f36e5dd689d024e76bf85896f6eca736c40d4c472cd0af4ab61311c000140e0dc014a4e5cefad72e, 0x57bb9c05572942797ba95a316a43a23b1d52464e9e90648ec006ee0540ac1883393b344e880c2bd3ee521a64760001401308bdd4d92fab4cc9cbb1455c86fdc18591aa3741e6d33484b11002a0576bcb599429a876be833, 0xb4cc9dc1ae428bb4f30af7266c22a99e095a21729de537c8c4dd00005004d19176376114a2ae437ee0c2c8d51ba0f3ba9b2da69ecd212c5f40a81585a2e444cba23a33208c43a3b13eaf4406943e67a21a1ba41c168005a6, 0x238840dd9455c86fdc18591aa37769a7b3480a815c5e8d91d819832018004f44d09230b8ccc413748c44f9e057ab2d394add282147765337c5352ca310000a009999057178193831ba8e442906ca60d1188000266cbba9e8, 0xaac2172994d464874198329111b8f400c00324620c3d47027d5eacb4e5a512c8ee0b4000140132c4841c18ddda62b730de43d0bdc99b08d2886ea9a5735d5e2f39504640001401308bdd4d92fa4404b01e2190b458ad3327, 0xda69ecd212c0540ac2d18e3d85b059daf2e45088e4798d91d8198320192b64a2393c16a6a890e0b40001401308a515721bf7061646a8dd079dd4d96d34f6690962fa4400a8159bb4321690816223969993a312e4552bb0fd, 0x64f9851d2bd101a52169f33d08c400028004e0ce814a700768398ef1ba2836982a05717a2c83306443914da901879508b764067cf6c109882ddcfb39c2242d2eae62d7e6ec00028026114a2ae437ee0c2c8d51ba0f3ba9b2, 0x238266d3327cc2af44069485a7a0f29f36ec80f6c1096ee7d9ce112bab98b5fa310000a00985a08a515721bf706164e814a7007687782a5f40ae520024404b06aed348f5e0398dd079dd4d927b3486ecb91132e833ed3398, 0x4794c2d0000260f022ae428a6909602a0566fdc18590b4740a53803b48c4c71ec2d82ccb94790660ca568590000a00985a08a515721bf706164e814a700768398ef1aa37450775365b4cd212c5f40a815ca40048c508162, 0xb4ce611012c07886490a15382b90a2ed34f669377380294168aa1744d8652abd5613cbdc11d22cc28995e9dfb3aaad49e414628ec2d000b45868e1a3100004c1502b8bc8701a83306400648c3d873340309941dc8e4fd0a6, 0x44cd20ef8a61c48bced9b13503bb30a596106c4000130503576982a5488553d92106a0ae4c9e01bae6096220382be8df14d1c48bcd46615eec09846944643b92ca38000a9155da5464000140131aa3742caa408bdd4d92fa]
private def sub_c_0_6 : List Nat := [0x1baa917d5a673088096219242854e0ed34f66901502b8bc8723b0355c60cc190019230f61ccd03286c4f41e03d32b453023ca66c4000280263576996e056be9522154f64841ac911bb699cc12c440704d202a932782e0238, 0x3c07ced16945ee8c800121aaca92d32150540ae60596cc203000af73d2c224ec3dd28964198ee8727a4001ec5ee4cd81694aae8c8f99e900004c119212588810a9c15784ecfe93b00008c8f999276bdb3093b0000a0098d5, 0x2580f10c92142a705721451abb4d3d9a40563742d1b12a85d136194aac08d131df2767a51909f57ba50f99e84708b82d0005f56991012c4320a815a32b815451c0ea45d265179a8464000188339628e0000281aa37769afa, 0xe5dd689d024e76bf90a6c06eca736c40d396e70d0af4ab6130d08005eec22a99b10009ed5e13c276000098592424b110215382a9022ae428bdd4d92fab4ce602d3835ecaf33085a0000a009859548117ba9b25f5699cc220, 0x260a06a8dd5c8517baed34f66917d0b4081a50a699a5ee8af0d1e12a0228566503c2000098281aa374908018644b110215382a90502e428bdd4d96d34f66917d3803f45285a2abca76a4a6e1ec8270ef22bc36386939736, 0x50168c71c63d8690960592425b2ab1742760ac1e27b8d80061a91c42a114a28354407063c8329260a819cad8651d8532a45c9dd4d90d5da6be86e8c2342782d4d5121c7872994dc3c8bcd46615eec234a0ee556964d0800, 0x1d543c00c3d872684ed5a28b27a04f9d03caaf5bb203d29b60849f36ee7d9ce112bab98b5f9a100004c15c5e0640cf770611dda50fd1db57a08c5322b342000098592426909605a31c718f616caac5d09d9a170616800013, 0x3c276ad14a413e0095e880d290b4f99e834200014013258881361941aa3755212142bb4d3d9a45f5bb9c05574765284f2bd46348949d9d3c200014013258880e0afaedee0c77e611aa376d30a0da66901502b8bc0cc1946f, 0x8732b64998b706375238ef3b4e00fd14a168aace8653b53868a69c3c22164000280261682c9212588810a9c15480f022ae428bdd4d90d5da66917d02a057dbed3383730375238efcc2684aa17419e9b0ca556046898efe11, 0xb52540c89aebce684000310668e2689910b40013dafa5ecaf0df8430ec5c3279510860000982807811572145eea6c86aed34f6690962fa4400a81585942a485521c10b4684c71c63d85b2ab0a62e84723cc6c06a0cc19001, 0x4c10bd732ee039c2e428bdd4d902a057699939e99332b5391e810a6b8f09e900004c10bd732ee039c1a83c1986e01311e0785a45e4ca0540f4800cc24c729de537c543281e100004c15c5e066357699763d69c94ade4, 0x191b8f0800ae2784f08000568642d02a3c0644d745baf07853921d9360c80646e45600009a103296bd0e000026880961b2432085eb997701ce3ba8d5da6be81502b8bc8723b2e30660c8061a14205888e4d0132664f49e9, 0x4404b10c85ae70b90a2f754f66917d02a3d25c8899542e9699cc3273c2664118fd1d48bb1049d3be0ca74a7252a7a2f2641322542bc1e100004c158217ae65dc02190b5ce01521caac21515dc0aa2a54781e13508764d832, 0x7ae65dc07385c8516ab4ad14c6a0f0228cc3700df1311e17932815045600009aa424285410bd732ee0011a2614c874f9aabb80874000217ae65dc06efe71a524684b43a000140131aa37415ed308a6c81e059042f5ccbb80, 0x3c1792d4d512a03c106de743200014013056357698453640f02c8217ae65dc02202588642d2e428bdd53d9a45f40a86e9e142a485521c18de3a9175a693ae60194d0328876ab4ad4565d0f05663c200009f75365699cc021, 0x540ad0a9215483aa4ca190000a815a0a19f2662f00c0660c9149e100004c2c83c08ab90a2f7536435769a7b3484b021b833c2638e31ec2d886421800026864b9174aac864000217ae65dc07380540ae3cc760660ca569a8, 0x243558ba11c8f20d41949a3c2000f618e0540ac599728f31b01980c9368740002a0567842d21943a665159722263aa4c9e100004c1502b8bd1b01900c9333a4b122b00004c1502b0b526c0646c2e45d2410300653450e800, 0x3dfbb02c8000660c823046000020038418d85502180002611572145eea6c86aed34f6690962fa4400f02c8217ae65dc00433c2e0d7b2bc37e85490aa4383dbf309c60806681e0000260a815a473b4740f098e3d85b10ea15, 0x707bb8d88a028ab92fa327731dd76982a0571bebe83314c4721bc8bbd56bf140740fe53539295aa70d28a736e69cbbad13a049ceed489e5fc2c69616f0b2331bb29c6d5b6206e89a8fa70e5b1a1fcee215287a941640017a, 0x869397221ebe8af1c1eee31ddd57d20ab4c6c4500d51ba01c151ed012021a5cf1004c9dcc22019fb4c2c83410e5af29cbb23877c19d57a290de45abd0fe4e81273b868bf858950c385bdbb6d837882c2c800026e00a51b2, 0x7063740382a3da024042fa6973c40118eeea6c9055a664ee611012c19fb4cd26ee36216411887ca72ecef8a6067452abc37916af43f93a049cee1a2fe1625430e16f6edb60de20b0b200014013258690229b228a0ad3d83c, 0xa28540df89f3d0af5632723507974a2593f2dd9862cd605b5b6c6683ec5d4acb8f77086336bae3c2000140d57063757d61a5ee86f4a1a8a5f4b4772593d5c2caf9bf0000a0098a01aa114a282b4f60f021a4e5c887afa2bc, 0x3de0036c1bc4167840001328ab92fa2bc707dd4d92fab4cc9dcc0d5da66909602a0570de458740ff0d0f0d7606994cefd142a06fc4f9e84e4795bb6d837882cdf8000260a06aabc7063757d5a6731b4d3d9a425829af514d, 0x129ec158085f410da5cf100401c1504528a9397221ebe8880961a408d0dc3fc3419e7b645abc70663bba9b24156983a3277303576985937e08f299dfa28540f0b76d807bf0d09f3d09c8f28590016e0502f7d22b3184c15, 0xdf4eb8f50003d5c2caf95f000540118a0578e0c6aed32dcbead30743484b1c01b1aa652b0d09e57aa54f451ae6dcd39775a2740939d8cc5fc2c4b7b76538dab6c1bc81ba26a39cbf16c69dc69c854a1c7f54a37e0000983c, 0x49cb910f5f44404b0d204686e1fe1a0cf3db22c6aabc706374c777536482ad307473016490a6c14c472f502329b450a81bf3d58684f9e857a6a34a1f90b2001c1a0ada6c090d9ef58c57f602596ecc3166ed8cd05646d0ba, 0x1bb22c3fc342dc1679c0211644a15eac64e5d6dd7694aa73fd441a82a1688df9ead80ddb6c1bc2b3e2dea60ceca164005b8613a44f5000da6785bb39b6a9ab4df80005004c1e0094f60ac042fa086d2e7880200e0a822945, 0x8747b40001331c82ad33277309390f02a0564702fd760600d3299dfa287f8a80608747b40001305011415a7b07810cc7775364be9055a600e0240434b9e20091012c3488792704686e1d067ae428a3576982a3db7d15e383, 0x4b28acf41ed0014768d8ee45600009b83da629a370309fe784dfb76e65b09d4208f1e8740001331c82ad339864fdbdc18efcc233d2721e0540af77380aa759ca52bd3a18696a1edc504853646f14c0c6f514da287f8a8060, 0x378fefc5f63d34da57f40908a0001502b8ff3f898950c3b9407821d00004c1418e415dbdc18ddeea6cad30740573c40132773033d2721e5c8517698efcc21fcf69dab4427ce82bd58da510ecbabd40c01a02329b3febe9f9, 0x4dc4b0c982608a1640001305035769a7b3484b17d220056114d977507801c04009086878c720a49cd2c67da69e2008234370e8167b7b831ba91ebc1ede70085eb8b23444a0e8197eb6eb9c02883b56890eabd3d5b01bb203, 0x53adfb1823a0006f3c5a320000a815d0a948698e1de7ca0579178000260140222d32924d17000026e00a56ee0540adcc32736342a52661c509c94ada938669b285e714a8ac001079a882889d74164000500b21400035b9a4, 0x4128baf515200004d7214500c015cc327cc2bdd81694a16548188230e2548000280260ac0300400a01cb21625488286eed3055bb9c014a45729c198324133a54ada945d7d13975a2740917f22f5eec0aa9e9a464ddb61377, 0x16f1045a23b00004fba9b2da724a1fb9864e1d11db024367bd636c0ca0dd9862cddb05650c0ba83eeb8f78000540ae5262835027d1d8000260180200500e590b12a441463d721453644f6f25702a054a539170660c8a69df, 0x5601cb22a42c48f0f616cb5e8f0000280261140327b0560157d00400e591521622ed3c40092c3484f50513b31eb90a2f753643546eed34400a91d2e32a47bc198329d227d5e9a8d292918123b0467ce6bdd67308f000007, 0x496000f60b39285091e0000260ad7d27b08a01002806164b90a2f75364357699a425801d1e164548588bb22b3d85b2d7a2b00004c159642c4a91050ef055290ed38045652a539d00660ca74a2b00004c2280600a010d22fa, 0x8b35c0399a84a4000140d5da655dbbec26ec00c6e9a44dc4b377380aae5284f36a5394ab4488e687cda032520000a35bed32aeddf613760065346ee941e8279b529ca55a2447343e6d019278000265b11e1214d87048e493, 0x23cbd04f36a77a2ec4c52ad13a72a50fe1760035b813056be8961a427a9b9159b501602803c91548588bb13beee39c198320553a41ea2c4b864d2827b1abb4f2888b29a1a305ce400693d1d9b49264f9291f3b5359887295, 0x948c0aeb1f347600c00cf11760035b8a0eee64cd226e5f43541502bddce00a5272e6dcb9e2734eb4091edf3b274bf85dec0d84b410a29d7a9166523e581a4d0496d4176000146b7eee64c6eed36eca711940681ba68b3be8, 0x28b7d11d09f57a6a34a4a4476c08f9dd617600009eb7ca222ca6ce44a400014013d6e9b915f7700e39c1903336a8b12e1934a00ad7d12c3484f40580a1aa3753ded3055245521629d25d89da525c8516fa0bb13eaf4d4694, 0x1402d15a504b9ddc7383306492e48aa42c53a45d9d01de52a523803b42ec00028027add3722beee01c738330160ad7d00a4404b0d22504b80c925c915480a8b14e92ec6d51619327a3546ea7bda62ec034f1276005292e4, 0x4f5ba5c4a00cc194d04a80035b8134f69b97d02a0561140200500d2445920a2c5de8d91764560cc1922e9a0e34ccc944a600009eb79253309eb277305371022b000d20efccc27a0035b8133489b8962205f40a815807, 0xeee8b0dada6082588bb25300004f5ba7b4dcbe815845008016788b237c6d9a425a2ecb90d91454b68408e5a668cc9f29a5d000a90b16374b6000df2b23eed231ba5a001add7d02a05694cc9f7745969889a5494f17802a53, 0x214003970247a841530800aae745b537dd129800000400a018b225f00004f5ba7b4dcbe815a5342a585522b24bc1140200500c2ca6a2e43646f9a45a644ce6129800d6e64d165a64bc0035b8134f6be815a530100252e993, 0xb5e0d0b91f72c44ed2f83c8d91d92819345895006001c3d36e181dfc0982cab8c46efb088503106134085000051adc098d5da6dd8de02b5f45892f91c3ee3749602a9d722d5490e2ddd0e1e26024a7993095ff10ea1d310a, 0x70a760de6d686a5841ac7623837675c8b558438a817c4c68615720d5566034a2785ee27b9a627a561c876c480940000f6484c6000188309a079800013d6e9ec158bb4a6638e30412d87b0d226e1abb4c962205f40a859a1c, 0xd2a79a75c8b094ab0a82639968341e00005004c506b71abb4c5da5338c638f61a42585b085121aac5d09d8a64dc9ec158415f4a912f83c4b88555922cc3c53705a20c0855dbbec26ec8cb4a9938d800415254860310256c1, 0xdc0035bf773276a6b310e2140000e24909400014013d6e2805d8d51ba9ecd226eda64b1102fa0540ad2998e38c7b0b6041214854b0921548acaab25f2e84705303c8ec4ec1aa5c4589530f14dc0982cabb77d84ddb6b232, 0x25848c399d152a76ad21d1001bb8e8a630000a35b8130569ed3704536a10c1e248eee970c9a501de35769a47176374d22fa054978899628d9178060010660ca7486e2941cdc01da8b32910890a35c7ceb9daf8826cc481bb, 0x459ddcc9afa05536d319da3a20c4184ad3a200009eb74dc4b0d206e166508f603c1de114c984a0569ecda8435f5ddcb65af2c48b05d9728d80326da633b569000c3038d878154eb9167448742d188203269d10003bc6aed3, 0x21c998000c4101934e8800051adc0982b4f69b8229b50860f05d8d51ba6909602a0dc7b0b60b3b5e5c88e46c018744198324788e6569da0dc00009eb74f60ad3704536a2ec961a40dc2ccb946c0187b0b65af2c410c1e04a, 0x38650191b9cbcf9957006e00004f5ba7b0569b8229b51764b12e2200dc9b0ba46c003ddd7d22c548978e361e4a0584908352d87b08e1c10860f0251931de690154db86098ced5a33a01cce8c2d4cc0c4184ad4ce00275c8b, 0x48e2ec6ea7b3489b8962205f40a8158454a064d2e7774586d52404a0861b8b09215489b0e0a5e2e8298e31ec2d91b01ae1e0025361ae04bd4b91338330650e525cad3b5bb9c01faaa6528770b413caaece6805278b55e957, 0x496022789be38c550db3484b4d2d2da5eae8975721b228a856d32267300f000013d6e018028043489b81502b4be82952162ef45d8dea2b0660ca74a3c3a1290a51da70092c006b74572491622b0000a009eb70783bc6aed3, 0x78e0d7b2bc0dc1140200500d3e4592e428a2ec0403c0000140202a05697d5217b40e62e480bb001adc099b54901b8899622765d95206e001add167775f4978e361e3341b800013d6e9ed3712c5f40ac5d83c1de1b802806, 0xe5cf139a75a048f6f9d93a5fc85360376539b61194067c9034e5e9a7d00817a3b813cda9e5898a55a274e185a503f84c0002268280500c8d892c006b70269940aa504b95f4cd000c3d698e30bb00004f5ba7b4dcbe81502b, 0x4c2ecb12a40569ed25a0a0872481982a0653a53281591035489a6e1665d8713831bb94769a20948260f05a9bac4385651713da518ed0f928704cc8fe0000a0500d57063753d9a44ddb4c966ee7005294ada938779139736, 0x51adc15a7b5f40f19b77683a4b0d202617692c6a91341410d372655482ccb11761c4e0c6e815da60aa490330652207f3025ee4ceeb69430b55aab9f31fc0000999438e6d04cc9430a000146b7026be81e336eed074961a4, 0x4afa52ceee030a163550bf8beddb6b6d8464961bb9cb1297afa1f0854b7cc5f800d6e0a009eee1aae0c6e9455c85d93d9a44ddb4c9622013070ef21854ae706bee1b438784df8236ece6c5ee104ce0034a59d57a61400013, 0x86a0aa3b27b0869b9328b31c4e0c6ee5128ab900aa200628e02d4d1ddce00a526717e664119c110f55ed189e0b148a2f8eeb3bb80c2eaa2224fdbb0bf00004c140a070052b773831ba0ad050432c444d526d34396bebb1c7, 0xd6e2fc1e41d5f435769b36eec4b0d2026176829521622ec45c7f00b0569ed259130869b9328b31c59440a82a1313a4184b19a299d33800d6e04c142fa078cdbbb41d258690130bb41444c158d5da6a90b117622e3f805802, 0x5602c014354f71b06aed3548588bb11749610d37265166389c18ddca251572015054872d7c413f526ebb0991dca552bc5fb533442c2684e414326d732a09cc000281bbb4f9b024274bfb4d2326ece6f56dd43e09a000013, 0x1fc02c014350551d93d8434dc994598e2706377289455c8055106ee70052933a7333208ce0c3910f55c935a30b00c22fcb19a23baceee030baa88893f6ec44400028027addc014addcbe81e336eed074961a404c2ed05113, 0xca25176982a3c16a6eb4b1158578184e952a43839a11a2f5ccd408c63a27b26a6927fb09bb6d8738c8d7066527e000f03773ce54cc355227e0035b8130502fd7d03c66ddda0e92c3480985da0a2260ac6aed3548588bb117, 0x3e6ddb6c3777387d836cb04ce000140d5da6645c18dd2588817d1230e627ecee4d3e654220d731f03728f89e3ce00009828d6e0f3bb02b4f6be99b41d258690130bb4968282180287e35489a6e4caa90599622ec389c18dd, 0x2a2fc8893f4cf6a6eb4b1158578184e952a43839a11a2f5cc4631d13c9c134e4d4e6ddb6c377738b8191e65118001c1ec0d856e1bb986d23a29c0a7300004c14002016355c18dd2edb4c1502b323344184e93ce57d089e5, 0x3961b65807500004c18885368dd9cd875d5b2bcf8075000e0c6aed31307805f80005004f5b82b5f40f19b77683a4b0d2026176829521622ec357699171fc02e6627b49610c0143f2260aa3b26e4ca2cc713831bb944a2ae4, 0x5004c6aafa078cdbbb41d258690130bb2260ad3da0a0869b932aa4166588bb0e2706374462f7d29b4d815d605445c7f00b8ec4ce6600286a92f289455c8056ab99410b5d8da2579a20c4184419d23b85fc5f0ebb61bbb9c, 0xeed074961a404c2ed0511305435769aa42c45d88b8fe0171d80127b49610d37265166389c18dd998230523025ef75b4a0750b4780c89f38830f2688dc2be795bb6d86eee70fb06d9601b40007313e372f25732a0370006b7, 0xb5295e208ee1f117c2c0751189caf215086d5cc280500000a1c014a70637769f36eb40909d2fed348c9bb6c0d844d14ef4381a984496d41180000988536835769afa4d09cb2695086d5cc280750000a009eb7056be81e336, 0x7387d8acdd543016000028d6e04d7d03c66ddda0e92c3480985d9625480ad3da4b0da0cc150329d2828898d5da65d88b8fe01600a1ac768d810d37265166389c18ddca251572015ddce00930983b6528ca08552b5d84c9b4, 0x738c8d706650ea000146b70261417d03c66ddda0e92c3480985d9625480ad3da4b0da0cc150329d2828898d5da65d88b8fe0171d8010434dc994598e2706377289455c80545f9913ce57cd72113cb5ccf9b76439b604cb77, 0x569ed2586d0660a8194e941444c6aed32ec45c7f00b8ec10d37265166389c18ddca2515722200b16a6eb29521c2b0af07342345eb9b1d13c9c326e61382666d78853c41d5bb95330d5e6a91250b000369b1d707b09bb6d8, 0x1c4e0c6ee5102bb4c151171fc02c0146c8ec1b4198329d21402c3025ef75b4a0bf3227ce208dc2be6b8f2d736ecc30a86d8bc8dddce1f62b2b365855b43107c2604c0000a35b8130a0be81e336eed074961a404c2ecb12a4, 0x294e0039b834f6691370d5da6794d71f36ed5cd0e6d8132dddce1f62b37550c06d0000c0194929a202c2c0000620ce494d101614000013051adc15a7b5f40f19b77683a4b0d202617692c6a91341410d372655482ccb1176, 0x5f435769b36eec4b0d2026176829521622ec880cd1174f7944a2a6e4ca2cc898150540ac218e27063752584c48e3bc280589d3220e814a0e6e00ed4a44221b6d4dd621c2b28bd734e19343ab7741054ebcbd477a1f426000, 0x4e4a56f25a93226bb08d732a01d400030064162589910da0011c05032213000013d6e9ecd212c5f40ac1e33602bdda0ea6504c2ed052a42c45db28ae428a1302080400b2481983245d5d84c9999280f000013d6e0a01e41d, 0xa815e0b8ec5403e800d6fdde2f25e2261d40000c4971b2d31721661b4006b70260f010bd732ee039c27b3489b86aed3258be81502b08acd80af7683a9945daa4226589258b32ec389c184c0db3a43a9d009800274c88, 0x3449ecd226e1aae8f69afa0540ac188331ce1b6490020af0fc3a9c63d85b059daf0685c8a11629162ee759df1a03c14aa0d2021f4ed43cb482306209c1d284e6fec214280dbb09883f4f57c898000420740980004207208c, 0x56839c1f774b8940151e6c171d92a48b2a0310a02664610f3611d314200009eb7eee3576982b4bc44cb124b3d69c8e82955756a4d099135d5cc4e000027adc2606e7068809619a459ddd2e250078085eb997701ce0943ae, 0xa35b8131aa130373831ba8809619a459ddd2e250078085eb997701ce13d9a44ddb4d7d02a0562604e1c63d85b059daf0685c8a11624fa4705b8bb0da838efc4144c2434a1d60f34aa908a13a076a4d86d001adc099df, 0x14004f5b8284b8940b092c4409b0532fa459ddd520bb29b7a9721214f65d01ada63d8718e08d50dce0c6e83ceb60879c1a4da60ac188331cf24a75a0e0ae3c155e66d2875b70079d554683331e1562d44c066001c9627898, 0x7ae65dc027b1abb4c962205f40a81584c4a0973bba2c0dc669c186d2c24855226cb4c2ecba0a638c7b0b614d06b812f52e40cc263059d03b586a2dcad0600ca45ceb2623c33304c000e0f699576efb09bb343671a244c000, 0xa0111e1622ec44d0503c043ce09da53706825395f40b2001039d0706130006b74f69b97d02b0b21302198e41461c22b36eed0745d845001add372fa0986390518708acdbbb41d176130000a0027adc1e7380424a1d7288, 0x3226ba525e71470f1392babc8540368000267b0b65a80cc00009eb7056be822a5f548588bb77a00c0140203c0429ec962200552481983245d3a5292e428a1302c8154ca266bec94332164000132589b8d202b5f41152faa4, 0xb2c9dcc06600c9ec029769e2007bd004078085eb997701ce06aed30540ce1fa380dc133142f6146e0e1e1e00780035b81354858993b980cc5d889a0a4f63576993b0dae0c37000d6fde819c3f83a44d0502a056b8d1c1e0, 0x4b88b0da8590826f8db348c080f0006b7026114030054f69b97d02b078022789be38c550db3484b4d2d2dda683ae62ba25d4508541e000d6e114028045f40ad2faa40b2e601e07192808c1e000d6e04c15afa08a97d52162, 0x59e270006b702651572590ade299dade213800009eb728ab900aa65b201b8006b70265359b1dfadab90a2839ed994c2c80042aa3c22800d6e4b17d02b3489ec2280400a0181e1933640985903c001adc09a7b4400ac1e250, 0xa49c84f8a10683cb2992638e284006b70264b11003c0a2be907859176a9015a754965db28ae4072517b60662261ba2f0330540ca7490f4153740580286a8486a8a2adf6be191061420035b81328bdb1720390a22701a16b, 0x5c6438a85a9990794f9b762d7b601a3773ec988accb0ab61a85080005004f5bafa1abb4c9622007814507859176a90bb20a22e0ad3aa4bca2b901c945ed81988986e8bc0cc150329d337405c7621ee0d4a9101ba15d095a9, 0x162700d8a109881ca50217006ed718a10000a35b8134404b01e2fa41e1645daa44ea144bb65113806ca2f6c5c80e43302b2261ba2f0334960ca6e8570160aa74a1241435769c7621ee0c6e9e90a445c5094a0e6845c01a8, 0x3749c84f9fa0c23b806800014032360d0001adc099455c8879275ef17e0035b81328ab90b9174b202d4006b70268809603c0b283c288d5da6be81502b1768295227522684925976ca2b90a2839ed81983745e0660ca74cdd, 0x171d887b8352b9046e89c0367a0a2ae401a0d07965338e8e4afae313e542f200d0000a009eb71aa4b11003c0a22860e82b730c9c3342b16b1781903305434274afa92202e3b10f7063740117601a2700d9451455be193b5, 0x78145938668562d62f0320665d82ca0f1abb4d7d02a1a12467480b8ec43dc1a95c820379c3d74e465ef23802a0b8c0680005004f5b92c4400f1078590a25d86aed314307415b9864e19a158b58bc0c81982a1a13a57d491, 0x64f07415c2b16a19a2f03317e340194dd0160aa7489c0365d82ca0f1abb4c06c762940843990f3d0e01c19e55c6780c88dd6ed84508ed6db0784a81f36ee7d8ac975c41322580340d556c06800027adc50c1d056e6096220, 0x4400f0960a18562fc5a82b0a2e6193c1d0cd178198d00653740580286a0aa7489c0365d8a2ae40b283c6aed35f4037b784c70652810873172375c066142276965c594b27a0771f3882034006b70260a09622007814450b98, 0x83a0ac9603c4410ac5ab980a2c9c3345e0642700d9455c84413909f1b80d07965324c2146e000027adc87a200784b050c2b17e2d41580b0050d60eb980a2c9c3345e0662700d94541e3545156f8656a0830dc00004f5b828, 0x8562d43345e0662fc680329ba15c0582a9d22700d9760b283c6aed38ec43dc18dd3d21486e14a0e6845c01a85c643ad49e53e6645bb16b4398476c1e1068988a83773ec56664cb0ab61a829000d6e0a0098d521ee0c6e8a1, 0xae0005b2d14f77bc29000027adc1592c07888050c2b16a2fc681455c8e620eb2741e1446aed30541984e45e0360cc194e99ba02c06a120a41310394a042e00ddae301a000146b70260350912c4400f0288a1730c9e0e82b, 0x16a0ac28b277302d968c1d357178198320d402c0143513806f771b10c38a0420dc51ba52c88ee1e428a190dc00004f5bad14ea2d9cc3270421cc422591c5985652cb706388002f6610e0c710009bb3f40606a00087927052, 0x71b38e4001b4cc8e11125b61bb9f62b36fdea11e124001bb3573ea562df10912424800013d6e8809603c1430ad65383730c9c228511aa370af89fc50c210d8dc00004f5b8281aa8809603c1430ad653831ba11406857, 0xb803a0000a0e704a1d775b70616769a0dc22540721ead80ddb6c2322b3831ea7651d00035b8a0da6835eb997701ce0943aeeb6689c1c1d1c9b03615b86124d1bbb6baf57bbb28e4001b4d06b766d5b62f695955c391ea0e4, 0x58c2016599775d8a1c01a81d00d07965310b0c4691bc6edb03615b83d4c249a3776d75ebb2dee7f62f45e800141adc09ed383b0ac5abd732ee0171f38250eb94404564ee6028e28706165078a2b205ae97c0b14c350490e8, 0x4d688b6b215bc533b5bca3a0006b75ece0e0e92c1aac20d8a1b2be370006b702628015a202580f02280d0ae286158b505414593b9816cb460e9ab8bc0cc1906a0171d8012752ec35769aca7063739c3d7345d6c94272, 0xb7e2480001fe708946e000d6e04c15a202580f02280d0ae286158b505414593b9816cb460e9ab8bc0cc1906a0171d84e01b4ea164bb20f1abb4c5ed03cc20317b4e9706a54886411b8f5ccbb805c6540740342d7798cc8bd, 0x1de37111d88a07d6c940848b25b965ac610159c49199046288439e41e50c406800141adc09b8308ac9dcc0510998a06e0ef250eb94475b34416769a47c23076158b5b1088d0796ba5e350495c01c87ab602037f647904125, 0x2e45d2be88400004c0500c497698c71ec3ba5b2361722e95582b80014004f5b92c4400f0288452ec83c6aed35f40a81585914203593c1d7310acd58b64eab442b8b58bc0cc1906a01600a1a8e217bdbc263839d38a12380c, 0x620ce458e79d61f5069014f066f9d8a100004f5b80d4a08812e0522580f0288452ecbe91676c28b944cf89914d82da1383c0806ca10a205683c2b99a1aa0a92f45e4240cc192543d69481e80349e8ec49000d6e04d2e250, 0x4f5b8281400ad7d12c4400f10780d4589412e0520ae668da85108a5d86aed3285db0cf89914451453651c178100d8922d82cd090a193e0c01948b1cf3ac3ea0d2029e0cdf3b12400009eb70502812e250c166d76982b, 0x5f44b11003c41e035162504b81482b99a36a144229761abb4c1525e8bc848198324a93a40583d16f3741191f27c0e6f18879aeb900d803ca222d32431c16e0c580982aea5527b77b53b08f9a9cddd01aabf3613c23a9503d, 0x41e0f4ee9ec0a2114b65af4242ed2e2501241982903911cb9045e0b684e0f021576efb09bb0dd27c0ac2b99a36a5d81883391639e6dceb0fa8348b2ae202983a1a7824a984508006206f8a6b275c994447000027adc4902b, 0x1a8b12825c0a415ccd1b508a1446aed30542481e9ec3ba5b0335af27c0e5092e411c2ec45e0bc08d09c18dd2aeddf613761432505ba543cd1da75c8b2dcab9307432be4953083d0000a009eb71abb4d7d00d4584b11003c, 0x4b8148daa2c258144229765f4354198324a93a40589216f3741183959eb932888b4c82630589200004f5ba50440970291b54584b0288452ecbe86af6c33e264a28a6ca299305e0413024800013d6e0a015afa2588801e20f, 0x70098ccbbd707a000198329d2284000a0027add1012c01a21015afa07883d162504b81482b99a36a144229761abb4c1503de704a1d728812439c3a9e63d8774b648bb5e8485dceb29a77c7820d0fa4041e800027add28220, 0x1241d4f61dd2d96bd090bb29a77f05e0468426049000140529c0073043cc9d46bff11e3fb23ff136a25f789b001adc0982b5f44b11003c41e035162504b81482b99a08a1441503d490131c184a1421d6491ec3ba5b2db1da, 0x422e43988405683c2b99ada60a92f45e8b329109033064284012110d006c850b33e62cc00013b5f1044389016600009eb74b894172145bde2c000013d6e0f44d82b5f44b11003c41e035162504b81482b99a08a1446a82a, 0x1619444594d167810f61dd2d8262d7db6c9a848400bd1a80cc194ad01a0035b9b50540ac73a6641d0b46a0000620c2568bd0000a009eb701a9411025c0a44b01e05108a5d97d22c161944a689207a529c02487067686a8dd, 0x7310ad7214516a2fe3c833064202d41990472ec1e800026024040073282165d080001adc488bb0868281e800d6e04c962200781442297641ebe86a82a0560352825c458668290571080f4a50210e6e004d8924902e5c19da, 0x101580600b35105275083985178b3001adc89a75414b289e0920000140207192808c420000660c83503d001adc0992c4400f0288452ecbe81580d07a9412e1b50a410c06800027adc0480800e115078510b20f593c1d, 0x5c80e4a2f6c0cc0f653cf100235769a381c5ce1eb86d32ee0036800027adc06805008be8158062588801e05108a5da6a20a4ea1057203928bdb03303d94e83e7880187e1d11589c0361b9090d5da62cd7b38347486caf8e2]
private def sub_c_0_7 : List Nat := [0x5f40ac030512ec0166a20a4ea1042cde828bdb04220f5c80e41ea2b0cc2700d86e9e2005091131abb4c493831ba1b4a5021700b8ca91ef0da0035b8132588801e05108a5d8068045f40ac030059a89d505059bd0249c1841, 0x1adc0980d00a0181592c4400f0288452ecbe8024d44eb3c400a0a08283c6aed3054166f42e428a0e7b606607b29e1f8844701b43704c40e0845c8b30da003142f6146e0e1e0dc4461b800013051add1012c07811406804, 0x34e7133a06e000d20df15121e4c81e06d0018f70daa4564c43b861a38c0f0006b74404b01e00d2326c01301b01a00009eb72588801e05108a5d907afa0560340200500d351052750821b5160b0925944458330645367200d, 0x1fc0035ba7516c6ac1502b71bdb8a10911663883b77653269c724998f003019c6d1d000099151c343900000a017244710004ea6acd9775b4c2cc0001344881fb7f6e6218a049000027adda415437cb445b1ab0540ac36c59, 0x1222cc71776532390831112e45d2cb1a793203236833065220830000540ac8545e8d6284061110001981502b4e269f14459264428000135a29d45b1ab0540ad1693e1fd1dcd38329331b40610600004c9f31045a5eeb8932, 0x20d9851206e00004c5b11c5a2841a30adcc24c8830000540acd3c592641e94f8231d000009eb75a29d45b1ab0540ac370921d04189b22762042b309328ec0280583d93b17bbb06e001adc0986e4ea6ac490e85a22d81502b, 0x38c0a81594931716492800d6e04c1502b44881cc5e4d306d0b289ca8b27b0b65b623200009eb70540ac889a738c55036c5922c00009eb74e2b2b2888b29ad0b1e911001adc099ab16c9d56886e4207dc8e5a668c4d9880e8, 0x77da408bbd089c930007c2e8dd6b98edc2d8a288b71b944a6b42c9a892f260b49c49400116232494aa11900045815a2440e62c8cad424a34092800d6e550e302a0562862f33624a0380a1c89628e0184e924a0035b954, 0x1c34f61842317588c000027adcaa06d4e35c09f800027adcaa1c68bd29d9b00b8ec524070143917598b1002664ec000701bf8809980002003cef8df1be003868100200035b95438c0cc282388bd29cc800b01d1d8a4931, 0xc1671098800d6e04caa0d0f04d20e31be2624ec190a127e038afd74342cdb1001462c722eb131001db880666bac6b4d0800d6e04da41be28a549146203325624f95f00004007b1064ec58bc95800004dc690010e4624f952, 0xae97a19b1c70004c91257037600009eb70cc4588c95f362b93bae61b4c4c95d1ba00004f5b926c406f8a6e5136200009eb723e514b59be29b944af800d6e04c3702a056e37b71162321d8a299f24a498e31542621b527459, 0x4f5b9df66c535a11e4c16b28d3b8dae81e8b955e3cc0035b813bc84f1a1151ca2728f2000d6e89103b42c347880001327c8b6f2d712a276c001ba26c89c851bbc5081c9f9d3374000e39d03a60035b93c594740006b7, 0x16c959285f926200009eb70dc0a8159313748b58813e22c464f38fe5c82389307a5747994ce3d38809ce31548b2464006b70264f98822d23e514931db11c1e95d1e6532f3f1e9c43ce00009da6176638e31ec2d8788f31e6, 0x561b88ca103ee5893e91c3cc6e89b227edcc40129e7ae83f53286e001adca2a24595984f38003cc89c9b1d33746e800013d6e6f8e315469169913f6e62034329c9d23e51419832ae82de3bcd02924c4071ba001c34a297d, 0x3de0010390f4e25c0dd1e9b507ac0019904647eb91722435c310227691944f480040e43d3897029ad0b1038dedd82f26a4e2a95c0dd000233a030d9be29a9c6f464d44e464001df6917a113a0ac359353891900004f5b82a, 0x2326e8001f52a86e9163982337a1a11f50005509b1f0117944dd1ba0007bdcc1f040e43d38d703ea000f7a2c3ea7c0879ef000921165703e09c4fa800b4662ce21a7c36d2045de444e7c000119ae8d08e241dbd168da41eb, 0x2da4ccb68000e1db90a9612424dc43a2844cb456b1fa2ac2a4b6814abcd08d39fd2da0039216d2da003927282ac5580022726d5cecd8d33f45240ad833f400393a463f4000faa2741463bb798749c878b917437560dcc151, 0xd81b09bf3817428bc0069fd40dd112800e46de10d800d17a31ba218001c839121300003d6b0df0201c168a7d366b90b6bda3f44cc9ba1119284f33211000e1180a1300173b401c442200080398ccc7e8000df02003fb7310, 0x64b98d1d80001e04193b984721c11d6801be8e80001001eb916b1894748e800010459076ba93801da39a1670bd28e8006a2d46dd74623947200369e8e745b5b6fb9f4720011281002284783b836fcdadbbe8a460001c1b6a, 0x747a31ba6a16ea84d0c68d436dbc079b3020e6193ae44fab451611938973811999b469c50395123f5c890e20691074b9574414a65a16d3db59c33b6415308ed6befc72bce1ce09312600354eb4d66e71d7bb05b1b771939d, 0x3087b1689b35c9b691defc729aa9cdb9dd5ba5dcb23c680d4d2359b2ff580fa5c052f0199132681293c002d75b3d192300072803f6d6fc737ab568a7d020b933b6415aea5f9b6314780037e6fddfe8ec00225474dadc1a11, 0x5c88960ea2c730c9d1d36b70684769919684544e25ceb466648fa9940e9c6b9172ae8829d1a18d18dd1b7ea16ea84f46a1b127b6127eb4d66ebf5ae9773a94c49800740df35d25300084d0d80f0469f490e20690298b9010, 0xae087905583c17698a126530c710c26373f974d47240b8b6136517e82b66d6c0c5001aa4f4b8dedc5098eb1fca35cb9c4096902412d52518a31dd30c500007b40a5a0005c0f4da83d200352ea47108e80000f5a29f4d9810, 0x45507efe73d4459f85280051982ca89c4ae0b512e80044a8e5b5ea9747a31ba6a16eadbf5a213431a350deb375fa5f5ab9d4a7b61ce23a7600384980f5a29f4d98105c8a650390f4e25c062a2d6204f847318ca2718aa348, 0x1bf8e9747e69b5521243bf88a8002d8590b272a41edfc3479a22200003c49ad1020b9188651690550e308e518c6116a25d42dc1b8a7d4ba62d2476f5a8a9012e3d23e61b38663c0896d6c23e5217a73702114ab0d61323, 0x4288ad176f38982c5280054888b1e9864440011280f52096d1100001e24d688105c8c4328b4838c2394631845a89750b706e29f4529a75a96895263d79e61b3811fc0896d4802164688b372bf4559f910afc03f07d610a5, 0x43c552b80c5000e8f46374d42dd512a396d6dbf5a213431a350deb375fa5f5ab9d4a7b611d6a901c24c07ad14fa6cc082e418a296d198b38869f0db48ca3791138a500024c07ad14fa0417222d62023b28a8c38cd2052b1d, 0x3d68b49f08e62ec6462f38043024c308fc6f491488c7c8eea51f0002e1b6b7e27d366e34a131dae5ce08f89011f4d11500012603d68a7d44a040072396d7aa45294d3bed081e20721e9c462e804b4c745280045ac4305e4d, 0x38968911000d4ba93533934b4001180a501c24c07ad14fa6cc082e440e43d38a2a47c77da41e9ca2c411f00001e8c05280e40e43d38a2a2e0e536d6fc736e8f46374d42dd50c23bd55a35cee9747224d68a7d36604172225, 0x47c0011800e12603d68a7d3660417223e44568cc59c434f86da408bbc889d1100047c895182396d6e8f4636f6e9a85baa13431a350d80fdb42977e39b729ab5be25a01c24d68a7d020b918808e62e0844583c444d0b289c6, 0x40e43d38970445b6052a3912603d68a7d020b9112b1011cc5c45f380423156b9866859c31be6e4de88800230445b6052a3901c24c07ad14fa6cc082e444a7c18808e62e22f9c021078b5cc33423899c328e6e38c9bed125b, 0x3d68a7d020b911289314bb4c088701beb590893862c400c4933d00e0cf4ab26d7a8d17e8ace0050c033626d66c49800415894f480012603d68a7d3660417223001c2951f20721e9c5152223d27acef8a50008c00723e, 0x7a00692d81a000061a825b00006a9f81a000929262224b40000c0ca1940033e5ca3808f8000a5edc54f975834948891ea49319811c6380381bcee56f45f7be11500003d85111000030714e28003986cb291e9000061a28a5, 0x44fdbb100343035f4c08004408874fa4a0003280f81a75cf500d0004949251124900096b9c25a000084e2bb81943a4548a56d7a2b3837975cf512d583035be10bef47007712ddae2988170225a00047454d564b60011126b, 0x1eb44082e449c972fc8e9000895b5e8a6f3a89b66871be0403801101f9989b227edde0899e8042a48431137ce0296e71e9236716d3d74b366412e0a924179d1556a7703a51f25a5f7b0d24d83034928c0e042980680026c, 0xbd8e0379ef4041cb95eac2df0bf3af65f676080003b8040f51d7020001cdb9c0297de081e6bee25e0800057daac620c4000152715b595330292abee04298604003b8e700877c3aede8f51c02173b896ed714c40b810c0800, 0x5f9b33c692fc09d28c0a84e9263097800f1ace9b4bef83fd5cc600003e91535109825ba0c080003f7e51392f3037b09780003ecf8a7749212914c08006d4af56165f830cec978001537e5139c56d4606c198847a63126604, 0x46bd25b49d7ebcc01f772be8251c4a8950009a9d43a6d5e25768095001c94844164d5c14ce3bd790f1f580977f4fcde91d72cc2e0d03f412b06ded94412a003929087c6f21e612a7c90445c287836fb1e11b81700000ff43, 0x6d9a1c74df92415d5138a9c3a5501001f444256c1953ad4ee0653aea3cf5135c127a1d93b375e5f8c03adc0946e2bdf2bee78a868ebed5823091ef82000007cc424d31a255dc3d475c2540001f25e087adf598270485e26a, 0x83a8b1cc15b267a0159062ce0050e6020321700c71c6ae99409b01a00004007225706dac08ea345fa286f87001eb90d9a7d5a224d6b2306d5b01cc81a731a03380143984cc9bdce47c714528625644850a95b459075bcea2, 0x4368951c820da603d68ad7d69aa759adc75e8e96c6b5d2edc1cea53db0b83362c2dab9c8e9095000dc5b9ea50400000780e034c41ed01a000895c1b6bd46da9ccec002003808a2fd148c007ad61be1c049ad14fa6cd7201a, 0x40e43d388c50780000d21174686346374d42dd746a25472dadb7ed301eb44082e4126c4193e665c2b5f5a213437acdd7e9773bad529ed811cd08e2186ca255317670cf587c782fc5fa2544b800747a31ba6a16ea84d0c68d, 0xdfdaff64ba6753cca0c01fe880a778ebe1ae07c0003c034845d1e8c6e9a85bae8d4308951cb6bda624c07ad14fa6cc082e4ccc7c045ae140e43d389eb5aee34a16a9ae4b704b80003403d68a7d020b918832711c22c4b83c, 0x3e82bee073652f8c41480011f47063ba874db57994098302f85780042686f5a6b375fad74bb9d4a629400213437b4d70ad7d69aa759baf760b635ae9773a94f31df6db19c1ce6411e09e14c296c64fac0fa376740a4001d2, 0xd42dd509a18d1a86d1cb6f44adaf6989301eb453e9b3020b936d09783a8b1cc119684544e25ceb46664119ec23e6114ca074e35c8b8172c415c0533484140a6cde50ce1b6052a3bdf8e535539bd5ae74bfb40d2ee59a9d60, 0xae484d0ded35a26cd726df728e6d1e24fd91ab5a9b7c48daef53d9b7665ff55d85ac0e2cfa200d8b766aeb2ce5d99eebaee373956fb8d146c0a40000f5a29f4d98105c80681e02926c89fb71ef0340001e01a422e8f46374, 0x431a350ded3041aa759b96d6ba5dcea53db1e2dce6ae040001d1e8c6e9a851ced301fb6912efce3bb61ca39bd5adb810029040001d1a18d18dd350b75d1a03f6d23bd54e774bb96df89f411970c40d205301030969a0e91f, 0xdb00f34bb9d741ae81000072ce6b5b03c000e8d0c6d301fb6814b9c73c38f5502900003da43a3d18dd350b75d1a8636981a5a2041726ae4179db20ae15b4a5478665bf07551a3a8e7bd2fa5732052001d1e8c6e9a85baa13, 0x28b6a08c9943895c62c97412600009eb7730c9c9980e1938a330a71052000078105c86cd3ead13747d513a0a31ddbcc3a4e43c845d1e8c6e9a85baa13431a350d81a44a465a115138973ad1e2e04647d38970c40081b5029, 0x5624c5c207316094f3ad41fb5d0b9093001addcc09715e4d9139d317000009eb7730588648af4e269d4fda23d82bc000134202b4c18af00004d081be38c5503d0e815a25c006b7026c9dcc0c904019b1402940e9c48791f, 0x92402c63800d6e04c380df0660c8a96202825624f8c5000639050bc17c0035bda6baddd4d6e6617800009eb762c400998b8001adc0986e64ee60648201266ac5b275cc29c4d38e8b444d837000d6e04d93b981920820e82a, 0x7c2460bc8be18e5d0650d1a2002e688d3bd435d6b1fa18e0000800f28ab92bb0d70000c4180ea93e344003e1285db9c683318a3a8650001a031c63800d6e2e3c10c766c050ab1c8b4e5c4c157318e0035bf82ae851462c79, 0x6204f9ed12a2825605f5ea25e958a21472a5344058c7000c4193d102a4000198328c851c00031061190a2000e049948e97243c942c425625e001bd70d620c9d8b0e9254003869452fb99874800027adc5c0701bee37b7142, 0x1a7344c380016cb46f518100004f5b8701be31cfb9624fa574a996626c89d8865328a6b0e399038d70063800027adca9a7d2c47dc38178b4cc58c498eca66b0b30000264713ea107c2d18a9800027adc380df17031f1022d, 0x23e5f4b514428f3ae8200c0dc0035b8130e037c638b6310598b4b1018e0035b8135a29d45b1ab0e037cc3e2044cc409f1412b087897a561c4510a3cd13100035b8131709d45b1ab0e037dc6f6e284328c08871c446068a4e, 0x2c24841a89a5480a8159d338c1b64c97034e670006b7564a90c65a6356634006b7026269592a42436985d98e38c7b0b63423c4392f21d334e5d2af18c001adc0982b0dc0386f87018ec9dcc1552b7880fb91c2ba5dcb48b6, 0x42a6ad68da626c89fb71b801c1f06fa26372000ce18b34e680dc0002c25c3309323400035b89a5485841502b9331650c80a2920ce3c99c00004d521212c28541502b1346309b22706a6711218b93368cb618c00004f5ba15, 0xbd0550dc800d6e04c372b25485850a98c01c1884187c1be6e4e293644fdb9132285ac71efc9c6321700c6000d6e04c3e062564a90b0a15b4d8b4c7100312899145f95ac714000130dc6358818c372630006b7026ac952161, 0x2c65d0c81893ae510a3c602c60008a956c3a75c000100e037caa80f64ee61161acca6b456b5f93aa00009eb7730c9d52161134324dc820cc26acd3ad4b446709b19c00004f5bb9883a5846489a041985651a7232b51a1574, 0x3a6630000130dc584c62104fa470a586e001adc0986e548484b0a1505663193c1d730670070620f84dc6f95510f94d6896326c89eba18c001adc09ad683a58cc715aaea4e0549d728e5522f163001adc09ad11bf076ba1d5, 0x3180035b8133afdb9881333ae0035b8b800a0112fa75ef43a6490c53ae00009eb700c0140202a0566312f93644fdb9880840cc0ce4ea99f05264ea9c49be630000135a22d8df348ca6754006b74149d489f7a9242850393f, 0x1c77000013927358429d7001adc0986e0080acc61f72c497c9b227edc210188339d7274ae9ab38c7b0071d304a63000013d6e1b802804318c9dcc06626603864820c500a54ca074e243c8f8535746300006e056630071d7, 0xb4dddbbac6d0660ca681ef00004f5b98c01201c9b227edcc40218663aa4cc070928ed320a89eb0008293a8433180000982b0dc010028063185855225f6207710827d23852c37000d6eac9521d70600ca75c9293a6ac311b9, 0x27adc1586e318024040073de0386f8701702f8d58b65a22ced37768da0cc195003de000218be17c00009eb70120200382a0567bc219ab16cb4459da6eeca663683306540c401a7b6c66411cbb3de00009eb743c6392776f, 0x40169a0ec6d4160383e0df2aa7ac00013d6eb91cc327192b2b30a0b00004f5b80900e4d913f6e6211e421b363ab3310000031c6ac219ef00004f5b82b0dc630040070547acf7b277304cc3300e193dbf1427121f1acf5800, 0x3206b45b2d19700c41850035a000aa1c62ac722b321a001adfbaa991438f65cb4242e00009eb744fdb98821196e2d96883d9984f4a6e2027a00009b10edc6f9a46204220035b86e01001c1598c3d6854b09215651bc199ef, 0xc500a5388b69f26b400013d6e0240400735a8293af7a0826f9a42179f9355721454340385c5100620c2801ad00004f5b9455c8b29a167443400009b4837c0cc194e442e0035b8139a86f8e3348b4ddd90b80e17086aeb0bc, 0x666e67580e0c46b4004d4b4c71917800d6e04c0480800e89fb7310444b44eaa2a29a77d132220013302b0329fa8a8006b7027db91380901001c209be6913d51403398688800013d6e0240400727a6b593b9826603864820, 0x690c9dcc6539e8754a28300654125c97d01c325a168046000009eb72c47dd0800800e7bc2f83240169a0ec6d28a82c070df0e0554f5800027adc370090100a8159eb008014d6a152c2a91592229a88bcdf3277313d4ea831, 0x490d0b059ad001adc0982b0dc01c0400935a840fb9624fa470f580400a8c113f6e6208a91a9612961b800013d6e024040070826f9a44d7ca60cca2cc346a0005b1d54548a8006b70268a8a69dfca68a800013d6f351179be, 0x3d85b0a6b363be6b407236270c588018946f6a0b0921bd4b58609012e8720a39448c0404000132d87b0e311c2d25f4b510128e510e446046e00009eb7eee978d5a2c4b894074e2dbd45c57266646c00009eb73be5352e250, 0x4f5ba360dc404b12755488b12e2504904589ddf45c845800013d6e1b8809624eaa91161452760385c0e946c00009eb70561b880a7549658889aa436a8b0152484c84585093c2764ec006b70268b3bba5c4a09785d9c6, 0x9d64ec006b70566d45b0d023fddc1524812e4f1389a753f26c990338ec39c9d800d6e04d8876e26c6d52e250266844072482144f05b2d1be8428006b70261b91625c4a0405522752c48d88b00e1be1c05c5ea5c8b5b33116, 0x10e606f50d027651ca24eb0f80035b8131520546093b00004f5bb10edc4d8daf774b89401502b2149f48e13baec0d04396901c9203d5f48ec69c73c5a064428006b7026470b11b5eee0ac5b11f1a04ec071772d4574a3944, 0x569204d236356b46bb1a002a69e2f2190668d800013d6e920daf770540ac682363a04f0d3c992d87d64d1320651d873a3600004f5ba4836a8b01502b38c1b62cd7034e8d8006b7026a909096136bddd2e2500f84dc6f862, 0x6442bb731010875cb09214fa472bb07c001adc09832066018028044589712825f5489d4b10843ae85d2914227c35c85000d6e04c3725c4a00ac8b136edcc40851612421f0072364fa472bb07c001adc09aa42425852e250, 0x4760035b9b50540ad244c88ec5451d800d6e04c0480836a8b3bb91600801517aa44ea1051b16242f3f11b800027adda41be4b894172145bd48d8006b7eee630f7a5e22c0035b8130dc8b3bba5c4a00ac3e00400a01a49033, 0x1001fbba5c4a05855223c5a2754a58a63032e8a68329c28f8006b7026024041b5459ddd2e2500826f9a42369eb7a818833a093556b1ad01c8f0006b70260ac3707c46ec43b713601201cdaa5c4a010ceaa3b01c37c38181, 0x6208ec0200547c914b127d2388d85b1d5aec0d0389810ac77c37000d6e014020090106d5167770828f0df2360e20c419d049aa5f4d680e46c00009eb7621db80480736bddc99a1101c105241ad4ea95270a4500004f5b809, 0xb50c9c9f08bca26f8e31540f8038950147b4558e42268ba4bca223b00004f5b984364064e638d284e63289c62a81f0073e1028344ab1c88ba8ec00013d6e550e31e30db1643e000027adc1502b0dc9412e7770f80251bf6e, 0x1260035b8132ba470b11f72fa5a8a39449d74100623c00004f5b82b0541b91d9623ee6c8c99cc3c624f289c62a916487932ee024c00013d6e6100c9934762d968829310038f187cb6c2454ca3b001adc09984364064e623b, 0x2425850aa104fa472bb245001adc0986e3980a815a3b2c424cd58b648a0383815d0285a4e4316b4a24c00013d6e8408e27d16cd18d59623efdbc4b8af122914006b70260ac1506e476610d90191260383823c2d2c9d8b178, 0xdc610d901932673015a4949403924800d6e24c371b23267301502b3381f328a4a001adc09ab2548484b0a151be1c0310142ac72123040c3d7a11341d31cb58ad5754920035b8130e0718aa5a58ba400a222627691800013, 0x4fa89cd91933980aef41be69194d1e00e04a25c4b800027adc371840327301589342a58490aa45649256899c01c20c6f8700c40532995639010123093001adc49a45564a90371933980a81599c0f9878ce000027adc49a45, 0x3700386f870ca61f000013d6e915592a4242610d9019326732f45741a00560e9472881f27580e0c41f0006b702624d8876e26c1b8c2019b5025c5b0e801c1c0b48970006ac128e820c3a0006b70261b80c893edcc40c25a8, 0x4f5b80600a010c21b203264ce60934be4d913f6e621252d40333ef3866a9d583b5d04b800027adc030050086c8c99cc4149d489962ef57a2ba21783b35449800027adc371930540ac4993644fdb9880972c21f0d5ad1, 0x37102c2fa4600004f5b98403278d38db637000009eb75a22d86f870a0067000013d6e879274d00be248070df0e133474000d6e04c371933980ac3e00400a0184baa45649152ff6e62075c180329d73866a8623aa6e40707c, 0x1c9292622724c8a9150002c4c430f24c00004f5bb2719343d2500027a85e6a249001adcd919300e024e60089720cd232152c248637a46001adc099ef3186c8c9807012730044b90640ccc20e80862d968d03338038f1a71, 0x49c0cc190e299e924006b7ca37a20e98e19f17924800d6e0ac1500d0dc730c99b20f801c040099720cd2300400a8a90a961548aca5da2237d35006800027adc0280436464ce64b90640cc49a494207dd3ecba69037c204d4, 0x2ec92505212ef492ef409c92c0cc194e7492000d201b138270006b70265d924ae4eea5145d84064f074330e28e40cc1924d332ed4b5da80682162b1a4037789248000271d2678341e46522a81bdf293400013bd09250f18e, 0x4b9ddd1619a0ae94ca69dfc0806e2a03306533e7380b425244f616c956668000132ed9445d89c425150198329ce94c00013d6e9259b0594dc6922a03306539d25a4f1a05c8ba48549200009a1e31c938714cf49e00009eb7, 0x332ed62b4731e4924006b7026669081f72c447028a6e3489ed2483292d1502bc1d33400009c738aa388b6249001adc099763346ac5b2754f6b47b60e241e3ac1c89193b0ac19832138934ccc562d60d0cd000027add24a50, 0x43c93a73ccf014980006b739e96e2a3364b60035ba5beea2705dc5483a96c006b7ca307615c5434896c0001305c0bcb917490a968006b734806cee89c85673ce780005c0be7380a1d669124a4d99e47d0e25300004c1702f, 0x64ee6329a5b00004cbb05938e9b90f24e9cf33c05263001adfbba5e4bc0000982e05e7b0b64ab4c40035b8132ec96ce799a05c0bd302e4eea5145d84064e0f405a4d333158b58344b60035b8132ec0b817e514590aef426e, 0x30806593b98b50924000132588817d00d3340bc170394205888e1cf1331ce2a8b710a6d0cd0000266681702f4a69b9091cf4b62d968f6c0721a805a4949a0e400013d6e6692d02e05e73d2d94d3be9892f2635c9dd4a2da6, 0x260b817a504b933d29800027adc0480800e458c64b743c9382347266ddda0e8bb08c0035b8132588817d00d33464c0c9b249a5888e05139e9ec1345505c0c8c7c7233400009eb7364730bb249ca29ec48a0f49a00009eb7, 0x2588817d00d33401c040095449b8d227b4b6730c99b23089365ca1c06417ccd00002602003a5b42017c1704308cd2d2d800027adc0480800e5d82302f05c96929a5b5c8514405af33208e5da5b0000b817a604c696c006b7, 0x4ccd2fa138840b111c4be26417884138000cd00600a010962205f40350e1641389d44e000027adcbb16441444d0977a45c8ac73c9638e2704e0000660ca73a2e00004ccd00600a0101782e1088b8eb89927c870006b7, 0x84b1102fa01a27003a1c4207dcb127d238144e78994f68ac1782e99e1c4401990695584e000027add1bcd445ed2d93a354560000980800e5d90e4d49e29d50e000027adcbb02f05c94e73a6e42483c2ce1e080c9e6ea1c, 0x4c4e02f05d2147545614d25cda09c00027019c748ac388f609c001ade2a49683a15c4e000d6e04c962205f466802006138730c9819364611268934207dc8e05139e266ab27b04c0d0838710ac264006b702666803005, 0x63e3a45600e63c0002f06663e3918f00004ce08460080140309c00e020cd02f05d33e5dcd632808c5355608c0035b81346f351179be691075cc1074506680000600a0112f9d705c2700001313801e3a02f086119a5846, 0x2d80385782531e0000995d2d80035bb982580035b81364e41c000132d8264006b766d0745d846001adc0980d5f48809609942a58490aa4564914229c14dc6913d846326064d918404d558838a631e010028069ad35017026, 0x8da98105a63001adca2a60001adc99a5b00040463da6176038c71c6440444f15e449a0035bb424400000500b1c47b04c98f16e5089649206451ccd21c31e0000991c438000f609993e668001ec38c0c419ceb9b641c96066, 0x98c78462020341883399c98d3426b8da0324eceb31c718c15e801c2bcf126c00041d3020b01c9a53526b00004cb4a6a001adc382690008713390118e7980726800004d0826700063c2310149a41c960664b72740700c, 0x31c718f6099bd09d93ce53478038579e24f40035b8133be9e4000134fa9dc0026c04c40406a4d4c641c960324b693c072700400a48fa734e89d939800d6e5353b0000265ad3a000d6e04c8f9452d77a0df273001adc64a70, 0x1c09cf1111bc89cc006b704e09c006b7eea9b000013d6e7dd3580004c4040684631e9b139a674389a09626b4f49f01902d49f33eba1992e455232488bd05dd3b00e0f463c000132ee5dc0046d93a0313e0004d64b083a77, 0x31e00135a734d89e8808c74fa0393f27f37c55036e3d8bc71016c595000035b8130da1b40027e4d99441399d4fe0035b81333a674006b75329f8006b702622d3e800d6fdd93d0004e641c960664e60013610131c71af40c7, 0xa2000099740840001322513dce0108792500e870a3907400009eb70a21081d133074000b120a05a3145080e4e256d4080021e81eb815b0009a46f95b170314748c500004cb1162000098c7a6b50041c9625b01c9f938628, 0x4e638a3903306414527a820a20035bf825040001310101a1183c9330660c828a4fae85d13002917631d3b27901c86899800d6e04d721740011ca4e80b92441c96066266000054720660c828a4f1a01e4000320665c821485, 0x4c034808514ce9ad0e0460f24cc1983290b1cca100b1c5250f60510009ac230262020364ec7238c7b005c9220e4b09980e15e09499800027adc8e2100e05a4b5133afa6b10f13300004c69a56afa4cc0002601a40499a7a, 0x2660b4508c501c9c4ad8510000e80693350639e494330044cc006b71ce39c006b7458a0c0002644a03499a7392431c058024730cc4f0e1e7008494133001ade0ea7300009806c72ae802cba2609240a499800d6fde83c800, 0x2020b81783a01a1186282d4950cc0500b3356988392c9ba9280002e05e098068030044cc8392c4b69280724a0000b8178bbb4c9d93c9ec13298a8951395a700998008e402805c9220e4b26e8c500009828a0a2265883ca4b, 0x512000099412820035ba0f41e0013603a04c034a11a138348b69ba301c860ebe8c4fc00dba4e9d420b1baa87d1a2af3308a5c268400725894a1c000133827040002e05e41c964dd50c00393f290760ec0001349ca1000026, 0x4c8953e9a19293741191f282a26f53a301c8e5451c2d189f9458de38809f9a28e4df6d547827000283c628f0000619e28e00008c8f999c7a81d38de65160000c1c23840000d18626489305a1543d8f6b8271514000099fc, 0x4e99d35a774391ce4280a0168241a1429287b08f927b4d7a8071a115fdbc13800026d20d080001a1452d02e05e0e92528243c639424cf01402c1da8634209e4a42c04600e6b8270000354121e50933c054e701663907a6c, 0x50231473a5304e00006a4a4b40b81783a04c028064334a600c010c5ae8410ba2605260a5348ca9eaa58006b7526a4c0014501e039722caa06a4c0002e05e05493c854940035ba6524e00009eb702a0540005105c0bc1300d, 0x2593f54b000b4c2ecc72764f35d0ba260a00a580018e1d03a00003a01a09c03c330040240402622c630f78433d73c50f28437c68428da64f51c81983299e314001072598802880004c0342882f05c96813a0a2c41e525296, 0x1a528cba0d7af3997eafc524a4606a5a00044d051c63d8264e9d5e316524006b72923140002601a0e8138070100261980218a0bc1725a49494c8229604e0014b20aae85d1302934d237e802960003a14157452c5d130107, 0x4f5ba5c5300035ba5052e0003ca4b92402c89a0a04c03463c79da60380a92718a524282969100b2674b14b4645c0149001b4c18058962968c8b8052c00369c920160c42805a4b4e002800004ce8f46374d428e769a25, 0x98c7913496a04b1027292a5d4c29d01c9a46f8b81d37a8ba2a0ccc524000135aca800029852e44cd6a9a5366f8e31a18bca740a92753ca740060bb065314f00002003d2825cc08a7400113415944e829b001add2429a]
private def sub_c_0_8 : List Nat := [0x1c5985c19a1d38b40500c3051b667174058a745ed023462f400013d6ea754e8000620c0161455c940d4e8004f29d9101e2435790e998f34e5c8210e4abc788006b74c863c0002631e44cb124b50252483a7325917833149, 0x2ea98800375da653c43c4112068f548a5db06f0f89b40000f1bb0a56dc294002134360f34bb9d741ae81e000051bf0d180002621c438000266d0a780003053c0c00004c404a482e05e034235a6176638e31ec1329893c9e2, 0x1c8611ce8c4fc9fdba1be38c55036ea1c7aa09ba9c443ca1144e8d5a933c0c28e1bc6180555de69392749c20060b2551b49571008fdea11e2976c2623edab9c029d29465d7bbd7368001baa13437b4c52eb3f16a7400028, 0x176638e31ec1329e4f100e2cc328cd06616e0305e9b43ed1b950800026f68fb0000264f8da0000268b45e80004c404a482e05e09c5ea6b4f49b0da0b82f24624f80a0191b4138000265e4bc8004d89f53582644a03769ba3, 0x1782ded41be4ec85af44cf43ca84000133288580001342c2f00014905c0bc130275429ad362a201c2e0651792302f33306616f27d500bd368032370270009ac1682e05e9f93f8a138c5500576f504879424d054400080da6, 0x258a98072694b6870bba6a23e5aa320270004b0838264e0081508afede094f62a600087133a7025841c579be3421eb29aa55182bc001a74e25848fa8cb4960ca128c00004c56aa50004b0131074e008006e280529c48fa60, 0x3cf5c158000d6eb2958800018aa9560254e874cdf2b0000e34a14cf06a85930464ae80555600017a6d2371743675d232127554000099b33660000500b924aa40007922609806a5301439d40aa60005241702f04c40413907, 0xda650b58f7387368e749bb058ac66727d4b4725c01ee3228364f2b4000aa41300eda60364fa1656733dc68253a64fcdf4e90593392d25770068c7a19141b2789f800026215598005606641191f99e0d45e9423621e8ba2b1, 0x4e58889a0a2920b81780d27ea04052b027e0001300e04e1e4b11134145241702f01aaa55813f33208e678bd569880d8a793425d0f3a9b27e000a482e01a0bc138795528288996204c0395813f33333c5e82323e21e49002, 0x43ca113d26c99f1b4192a10000200382f0667bed327a4d91b4a480000e4592993f000098a482f05c09cb12a627e41c962a14b60381380029209d531622268281702f04c0349f8b82f24624f80a018ab15525b27e0001300e, 0x2f600013809010098069495420b8f100e4d237cb30b81d3400ba2a0ccca840002e292024040075540b5510e8b4c2ece31ec132788f100001001d5527a4d91b55500001001c230bb8da9d93ca1a554000a480800e7bc21da6, 0x41444cb118c05e0b8bd80e4d237c5c0e9a012ec8a2561d2000c602e05e58889a0a27e024040072f671eba2ac0da0549382d9105ec001134152e6ba2a25580035bb36544000039744c0ac4401bb2b65ecc5da3b6c2f4ccccf, 0xae809c0012c4e641c0480800e9c0102562f71b41902d1003a150a670be95800013d6e7d5508004e60200382f0667ae368294c0958002604165ec0012c4e641d348df2aa96e36a6706417c8a00001a09c9f80901001c132a1, 0x956ad4002257468e7462b06e8fef50a425680000e2424840000e2435600000e2564ac0037a18a7009580001c40a8840001c27e4fc00221de7bd39c6f827e0000e2211d20001300d04e01c0413f1d29cc8a00e2f695905113, 0xe71c2d5a0df4d2f5d2b00d56a41caa8512ee9a88fa3c05e0ba55ab5000099128e93444fdc0021e71c2d5a3d74ac8855a9012c42e0bc918b5ead40002644a3a4d113f7000879c70b56837deba5601a598638b805e0b8bc918, 0x41c14ab701c9a5352b80002bfb7ab700004d68ab5000099128271d24ff9c0217ae689c070b4429595a2b500e0215ba8322809c0000800e37d5b2672cc17c8b02e56e0005c1792316bd5b00004c09d128e93444fdc0021, 0xb44bdd60305abe664e4d8358a003772b516c8595994faed58d2bac00000340500b1c40bc172099ceaf2f78bd42d24d5f80004ce8f46374d428e512a920421cd7eafc584b0e0fabc000a4948a6fe6dd6a06a92001adc598b3, 0x322030009722a810b773801c8528cbd967ae69c4f499b441357ba87580b7aaf8f5210000840f51ea000139ab16c9d55aa6b57e0980727eedfb4d3d25e44a0341703006517a674b12e4550211911c9bb9c059629465cd3bd7, 0x53f1d8992c700085a67ab329e9d4d5da64fddbd3d26b1669795a8b68db178061722a810a748e4ae20b0d3cce9626452beee58068e33d9d09cb1c002753576981300e4fdb4d3d26b1669795a8b644a0341883347133a36c5e, 0x56b69935abf58a42163a7e747a311ca7a16697a36c5e0185c8aa0429d339e4f8e4058af0cc823b2d33a58acf8f669cc88de393bbb9a465abe138270004ea93cd5da64fddbd35ab542cacca7ccf71ab1c168a10191ba60842, 0x47286369c728da03274ce7058af2675e24ae3780c1a3e682976c0947a8ef5d710800009d3a9abb4cb145b2b54d6afc1300e4fddbf6980d21093d6384e05a2840650334f688994768b41082700001a09f6982601c6ac5b275, 0xd42dd746a39431b4c06c728da03274ce793e0b15e19904733967def1bc060e4f3414bb604a3d477aeb92780004c03806a1656653e67b8d2100b45080ca071b8d3a9f1e516c991080000350b4cf566099d1e8c6e9a85bae8d, 0x4c138c40b805e0b8bc91832b75a4f990014032bac6d23a2a4a384e00004c548a900009d3a9abb4c9e9358b34bcad45b02601ddbd3f2bf58a1381790849e0b45080ca0669ed14ad2646662d4781e41380010804ce8f46374, 0x99128273562d93aab55716982726b1d3ce010bd73444a110a5675cad95a02700009d3a9ab4bcad45b02616769935a7a09c01c040092931b41902d1006728180e4e269edb1990472ec2700004e9d4d5da64f49ac59a5e, 0x42a2a4070831be4dc3113bb4c714d593b0009a4438df2585572993b00e02236c6f0664ec001084d237caa96305e0ba3213b0001089d90800004c41883000915521611346348392c4e06e41066135669ed10a9001add5904e, 0x4a49aba1c702a49c629be38c846b826734ea32c196316f16c1682c99c95cd1ea93acbdcca8005040bc19c9d1a058c006b702649893000026c40aa80004c09d0a961242a909d90100e0208b46f05e09c002a409c11890961, 0x51933ccc8253a66f8d0e5332a0014102e0652746828c00089c9b2822abdb805aa94120c816d76a1e49cddd745627580019c44e4d9088923a67140076e44e4d8e31ec3a6094ce00004c03b698272abdb91393644a0348fa60, 0xd1a8636993644a29c96af756422b3b0cba7c240d1ea956c00039ae1b38a9f3b6a919636e9f2b2000dd769f380424a1538fc14bb60eb00002c1542a800e4c1542a80004c03813955edc89c9b00d32a670b19c54ce9dd0e1d6, 0x9251b09e21c004155389a753f0d61f93213b60e19a870687597e2f756d813058de30dcd0b408a6719d81e0c3db14bd5c090d5215400028570ae0006fce3aae00002601ca694ba984384cac192713a980d6ba3d18dd350b75, 0x16e94e67c6c1a00c01928c0033ace30668830d49e09d4e269d4fc9b09aa1ceb0f85ee68f548550009808f82601c6554d1ad530a5c13a2726ca09d1e8c6e9a85bae8d47286369955edc8940682f0620ccb18d09d6aa4e3066, 0x2c634154ceb38c7b0334928d87409e2774380094fdefaed0d61f93206849c4ec76ca70cc26a873ac29d7eafc25abdd592c258707c9680004c038caa9a530a5c13a2726ca09d1e8c6e9a85bae8d431b4caaf6e44a0348f855, 0x4e269d4fc4186b26c4e84d50e7587c2f7347aa42a800534a614bccf01402c738b79ba0b411a774381e843df48b469d590000aa098071955346b54c29704e89c9b282747a31ba6a16eba351ca18da6557b722501a0bc18833, 0x557b722726c74ce39743ce4b40002601c09d1380d0aa01c0404305c94ce2a670be1540002744e4d941026747a31ba6a16eba350c00eda6557b722501a6554d05525aac817030064a30682a99d6718f60669291b09e002, 0x1c09caaf6e44e4d806a820aa5890892d5344f138e28264714038434a61540029a530a5c331c504647f102b6b0649ccaab205c0ca2f1c500004c532b6000a614b8664e80d2c181532a2de3c25305b178e280005e0ce2f195, 0x9636a0c8a57581bb8d198558a000aaf6e26443f142bf00002805cdd07a0b954c5e4f40f40002601db4c13955edc89c9b22505e0cccaaa202a9e8938c55536582d4cc4e269f773800078a0a519786af5c53af7ab8ae000026, 0xd5db74c339d594954000a0c0eb280002644abdcde7380424a0692c90000341d4330740015a8b62abdbb146614e2b200027535624962c7605ab1c002753562495a8b68f20553d12718b276cb4760183a9589a70592f4cccce, 0x1b33d0b5a80478815b4314ab79958a7134e93e2d1274940b0754ce9ce7255e0a559fb606f018129cd1ea3bd75c93c002b642c099d1e8c6e9a85baa13431a350da3901db4c069c48b40b2671c914bb61312c9d66a752ab96, 0x6e9a85bae8d47286369a254ae68d676a914baa97ba32db09639c02125025167bae030f512c0001418156780005038d6700034e712f2aca00004ddaa550002d95a82e0d40081300e4ea6ac493a3d18dd350b75d1a8e50c6d3, 0x44e4d8068925700f55fac705cb203502d49e6652ada84e8acc1a2ca8b60f4004cf8f08581a0f28b469ce21fd49e0005b2b505c1a80103a04c0393a9ab124035279994ab6a13a2b3068b292c45b99c0b0350004aa099d1e8c, 0x53e69c1803aabd3392c2b3074000098fd1fa001359ab0162dd548230640b43d50f8b2890d3906570000178310666564eaa924e3140605a99d5dacb6ee4aeac4d1ea997a6143500004fdb8aa8553aaad53a8b6356098076d3, 0x44869c832090000341393644fb4c1300e0aa6ac5b27556a0f533a6b4381a8aaf6e5700e81902d99e664129068eea7c9903a00087135827edc554eaab54ea2d8d582601c89c9b00d8f32755112718a032660fd1d565a41003, 0x4ea2d8d5826747a31ba6a16eba350c00eda609caaf6e44e4d80683d4ce9ad0e06a0740b90485f99f1cc060013330e0129064e269d4fc9b05a0b2672574b068f548a55920e80021c4d62d805a0916eaa41182d0f421e87c5a, 0xedc8250002e1016a0cc8239768000000744e4d90047605a8000002f066801048000aaad45b1ab04c03813955edc4d80683a52ea601e9c54395d8939955640b81945e0740001e955edc4d95f9c538a0035bf7707a0002aab5, 0xa280082dc3513aa1c1b023c4021c65d49a5c3e0461a3d520d80002601aa1dd1e8c6e9a85baa13431a350ded3b509d0400341995da97d4902a2307ac8bd665e87b3b45640d81b000e4b12d5900070816c2d80001202003955, 0x9c2ac4d383408f3cc3d65310e00a1a89d50e32e9f51c1f0230d1ea906c0000984708e001c104708e0000480800fdb8aa9d556a9d45b1ab04c03b69a2726c034492bf5908014ba9835a94ef7df48ecaf158a7134e0b4164f3, 0x9e76989e3c2af6f487341a3d8002e158c278006d304c89406aa71ea0854389e0aa0022cc5e05a0e80002601db4c13955edc89c9b00d0aa2d93aab53aa0e8038080120d933a6b43817c170300647ad4b9ad5357d2bb514, 0x579984d3a1c4d66add1e8c6e9a85baa13431a350da39da6894069950740ba2d4cf05a0b00500b9cd3f40084f86215452ed84c43db59a9d551ab8bd186ce08346485500004007a2c7303270094d3bed0b400c90002838d17a, 0xd18dd3508361d2ac121738042688943fb75c0d80002601c09caaf6e44e4d81b2735069c0bd820ae82d9646614e2a7ccc8230f594c43e1c0aa01c040094132ec1b00004fdb81315501c9c01027326c89d4197bae82d933def, 0xe02021c6e05c0d800163519190d6000c095f54f14d001db81322504ae0c2538c5f6085eb84c32ee00ed5a4abc3d89580025687ebe8f60009805b22726c154e399038d70064800d6e6b02a800d6e0440880004c895d1a39, 0x1c042098de4ac00026747a31ba6a14728947493f56090b9c021344e01fdf0b19200013955edc89c9b02644a0d808a691be96cbb96c4d499d359624ee8705b11f2fa5a8988c9256534748217ae8852b5a9320720901ac, 0x37c687b715506c587298204484850a93644e4c6ba01529a21d229b90da7181aba3d18dd350b75d1a8e50c6d309ca911280d2c6a3249c880160b4164ce39296852b80db0646e04aa41a7781097ae86abc9f800027add14131, 0x4e00bc17661a1f3f6499a705800426a1656621ef794f4ecaf2194e60eea1e228f51f033052ea9c227650697a0f00003c0770ee000d5a750f14b43c0000160281983205b24e87a165664c91214f59516cef80004e0980712d, 0x4c0384d6d348a5551393644a034178310666542d4ce02a31777380393658a519734ef5ed1d5f5ee7ac00027edc5541b2152c24849593f3aaad4d5826747a31ba6a16eba340709a431b4d2284e54889c0680a01677d54c9d, 0x1c26922955edc858f58ea43e4c9124780588a0169eb000099d1e8c6e9a85bae8d4728636984e54889406cce39296852b80db0646e04aa41a7781097ae86abd14000cc368cd3a1f0008583c02706c854b09212564fd5a9ab, 0x2c24849582601c2692295526c0349f9ab56a1e0f594b4500555b27032b86e679513880b81d0780001e01383642a5849092b27ead4d584e44e4d80694b02a654754cf05c0c94b2280001e01383642a5849092b27ead4d5826, 0x2503f1540001920980709ada69142716142a89406def340af21d9eb43e4c91447652c0b4162ab9cca78001a3d52a580002644abdd5ef38450000a5073700694f58002c6a32679df00002c738323bf24cd993f00009c1b215, 0x2c285413955edc89c9b22501a0d49fa535880061a89d3be2654f1c62e80809e1328ec0b41604d87f3ad43aa80421cd7daf71582284125952d9486d8c3a4a36c00026747a31ba6a16eba350c6d344aaacd1a9614abdf6c738, 0x397a5ca55c073aaaf552ce0900000b04802c001c1048090000648785300980703648a139521212c285413955edc4d8068db356ad4a581532a3a89fa5399f274190db000098070c90f06b54d2835300d84d6d348a13952121, 0x42a09caaf6e44e4d81300dda6e8c07218d18269ba6a16eba3464878530a0d4d1ad1b601c040094a6b12379ef56a754188330ac52ef79a0a280580aab656269e45e539e61dc012871994f87a8a5db03f0acba6174ee07bb80, 0x90045348df26e188b6887ca64c5c1ab55404202b2980ee534748217ae8852b5a9320720901ac00e02162011000a60aa82644a129c62fb042f5c2619770076aaf5a31ec1dc0022726c4ace39ac38c1580003609ca9090961, 0xca21e0001b417a2d80280404e0d84238d0ac1dc001420905342b000d6e67c240002aa41c0280405e0cd2fc920f20d80015520e62d122075a924016c920f2a093f95404e0001322504e4d913f6e2aa0d90a961242a9027245, 0xac0005b26020e498da0bd23e3241300e01a5082b1c131681c748f697b2f81905600004de78f6001addc6a257c267dd1a39c09a300c0de6e9cd350ac3584f7c9814e2d03a40026016c0bc19cfc1b6000aa9074c02d8df276, 0xedc4b13e8770103a66b4f44ee1dc0026016c0b8194fc1d20009676e00c014020770f1248191d74ce588f30770009ac3c89c0f00000a8424395d04e20a0ee001300b61920980701100a41caa9260ee01c040781b61c5c6856, 0x23e0945b0c900c0140200d1b69c01029f15e2f1431be9e22f0000b62be36c74a6799e36c0001104c0382b0774c02d80208405e0cc9593644e672ba2820a09cc2800000a0103c25f92482889a73ae84ac0026016c01802804, 0x1788792a8db26c4b6ba1be5441c65c8330a00008f8254c02d86da734e15d01029f2a810ab89831b6001300b600c0149315f1d29de7a0db0000980711f04a9805b0c91784d91392dae86f8d0a1102a49d3394d1780001300e, 0x5c6f93b4cc260000028040f027249275226a046d8004ce9dd0e3461780009614271a2f4da3461aead53b85624dac7b994dc7a89013a205a801c045e897285c47000d6e04c470560000980701100c2d9300560ee14003808, 0xc01006d76bdead95e18145c9da5c99f00004cc09810000180280424d358170329f85b4000bc285db9c682601cac49807642c62d12207b464c00002601cac4ba0c900c0140200d1af7befa2b657862d122079ad7a9172d4, 0x4f2868e080000c0165ccfc4ec0be7a99f0000cc194cf2600001b0841b6000280c904c0380880600a011c6f6e2844b0470bc1b601c041302da6ad3ada61249f83b1a733e70411cbb0672e51019d11c00009c0b3820015a8c9, 0x20e5546d807010704d5a7516769935a7e33b2e4168a13820013f22033a674001b42aa41c5e82601c704cc82524c5d1588fe382000aa90717a0189319f0660c838cba0ac498000c904c038030050080349819f4d835e6a834, 0xd18dd350b7542686346a1b193b4c06defbe8af1141a752d26426a871f15247a8cb14baccc0ed872c0d07e6b5a4ae98729df0002101982f2564b4df1a142394d3b92b000014020782572490592b0002382802601c04403004, 0x260f81f000e4e0f81f000002098071ab4ea2495a83105ee8f46374d42dd7468c9431b4c069df3320fd3a5a850e33159acaa5e23061a96bca95c3f588bd8af2a48f514bb607e1cb2b2ee0e5800002098071ab4ea2495aba3, 0xa0100688405e0c41992b3569d55a9d54705924e93644e9ad3d26c4fc6766602957e248ebac89e745000c3d13a72d0b25507d6a143823c4032cef9a73897989580026c09912d2e118a58f9eee701570a51975f6f5cef800, 0x2c872cefab54172e66aa6c0a00013b279ca682c0016433e4b4df1a142394d3b9df0000180280433e9b26aa764f2868cf8004e05ec106619729c53b220c3872c000050080cc194dd9fa9dcb20003822382802601db4c08806, 0xa0101e806506098071ad9aa4c003833109db85d90a4eaa984700004c0380880600a010282152c2a90270a9edc554470084440bc174f59fa6f95a92d0a0001229d73b80b84700004c0380880600a0102808e3824ac03808, 0x9a40288e2141c4178310664ac95800d6e04ca912b00004d8b10a001adc09be1edce343822d7b57a8470000220180280404c034070c90a0a5d4c03d5066b66a83226001c472a448a2eceb9550a0000068c90a0a5d4c011, 0x3c672c006b739870400013d6e064a9000d6e6102800004c0440200500c1406f92b548139228830c5358170300653ac088001be9a4030050084aca90714b60bc188334d6588b64eb256003b712c2a64026b02e0600ca88152, 0xa125017a4c4d658a6da4c000140ef94204a0d03d15520e72ca91b8b6cae93f4db498000d9193014032369e30006d0aa907396140a91c160b579359623b84c8879c6b4477c00013498770006b732664c006b73646c8006b7, 0x481ab9b7eb44748e8000f419c8154880001fb6912efc62ea8f9c021cdc9bd43000020039a1637747a31ba6a16eba350c6d301fb691283c14bbf18bb94737ce010a914df91f373404c800305e3d43c9912b0003be508aa907, 0xdf8879a424e19da50b091f2d63d0bfa8e1bc80b5433b2d6000b43333a905919af27e88080034837c7f31ba052fe0034ab9dd5c50b3359b636c64bfdd5ac1b29010965298ded79c212c00146a94e358cd5ca94001acec278b, 0x75bbf34a16123eb1b6021e44e8292734bede33b05a39431a30a89c46d6dd350b75d1ae741e697db0e5970175d6dabb5e3b1db62b47a16b4f05fc9f28e1bd5c7542d979eced4c96866107993e2d6360f00034b6e9a84df6da, 0xb4c064c20ad2e06f845ba3d18dd350b7542686346a1b473b4f6d22514bb60baeaef17a5759b9d6d5a5f5d8965c2b801e2d9bf19958d929c5b9554a8f067e07f8d2fd4699eba5f311bc0640034838c6fb6d2dc1c7aa8beba3, 0xdb4896cda64db05d5432912fc8e9b5eaef17a55cee97d76c640cb02e7008604a6f67f9b80d00001e04193b105a2b9007342ca2551168194ba0640001001c545a16512a89c6b821e01e9389f5834ca50ab881a3898b8e320a, 0x3a4257648213a89bd7fe4a032002b820a43cdad815f804290521a06488a36dad957a1a4c1e0005b8b840f80002003c9f22dae2b4593b105c8039a16512a95c10f5834ca7f056970c6ee8f46374d42dd509a18d1a86d1ced3, 0xe7b7db3d672e94bf16141803400007a2d15a5c31b81027d5c5722d164ec41d1e8c6e9a85baa13431a350da3901db4f6d225684713289c62a95c10f1fc034b856b8a55220676c01f2eab801e6b3f16b618c6ae82adbd836fe, 0x40c912cadb57a1a4c0800038c552d2f824140f0006d35c2dd6b8ad714bb617057043c3c00d36bbf090521a06489657a1bd0d26068006d31e0b853c375ae2b5c52ed843c84d0db74d668e9cb78b5b1bbb77e97d5dbcdcee70, 0x808068006b737a0640000f45a4fab8ad1020c9d882e401c5c056a56685944aa570414878e31c4747a31ba6a16ea84d0c68d4368e769eda44b8dc0ce665c2b5cfe0a5523b600f9755c006b1683c5326bb7723a6d77e120a43, 0xccc0f00001104c038e58c90a064c0682f05d26e6782c4b13380f8000221401300e3be508128340f45c8da15520e2f4e5ba3d188e4d91523826e2db5715749f95ae1e4fa718080de030a2947734abb654e13ae032f289710c, 0x1c77ca10250681e8939722aa41c5e8c9326704069e349802e3901a4d6588ee2a53429c54f81f0040f00d000342718058113c6098071cb747a3064a39da66c8c980d8f30f62ca1e5123001605b30237a674eb50fcd0b288a, 0x25850bb738d4ce9acb121c179878241c6342537b789500072c2815202a316af08b000098070110a06c8c98bd36877c1a14224e1e81281a00e0223683205b1dc0d000022098071cb0a05480d0330640b65681a00004428026, 0xb6cc144b10f40e1095b00bae51c85b04815a33b0260b38c3780c18651dcd2aed95384eb80cbca25c432020ce001adc098ce19c0010819449c7d6b813219c0000992515a000e58502a524cdc5b605c9f887a079b6ae84b000, 0xa0098071cb03433ae7132b50872af1273c65c81a0254cea95389624d69c0649933820370f1a11c602c0147207807c0f80092936c178e30000680882601c72dd1e8c1928e4281b22a464ce080d71bdb8a112c11678c4a9b8, 0xbde3781ff3450e758452f7bd8a592b83f001adcd8129000044a905004c038e5dce264872af3a3d18dd350b75d1a8e50c6d344a0355e228876a58f597e54e2954ed5fdb0694ef262eb57789280005e0c419ceb21800008952, 0x593392b9a352c2956481f000044a905004c038e581a19d738995a8439578939723266c80fa27ae82d8d59e304a99d52a772c49ad383a3d18dd350b75d1a3251ca18da67051280d9293541783121800e3cc3d91627492929, 0x16c10aba03f000044d919338207c038080132e40f800034099d1e8c6e9a85bae8d022038e58c9431b4c281b22a464c068ce04b73ad41324ce9dd0e2a5abc9c41a17224e78c0fa27ae82db2983f01600a3c82f05d26e67c31, 0x5e0fc0009300c014d91c1edc508960953bf3cc4e00803e0000882601c72c2815203407c1983205b2b40380807f6a13385f0340000882601c72ca905003e0cc1902d95a020038c936464ce080d71a5084a9301171bd82a84, 0x5a207c0001104c038e58c90a05480d01f066254388343bf73ad41324395780d0003965482801f0660c816cad0106c8c99c1edc508960953be5b4dc0b656b40c4a80000c6c8c99c103e0fc0380897207c000050081404bc94, 0x3821382006dabc6d06b802016268e35a22a86f8c9c79078a109280048a139524db9260b86b800d6e1002000036464c038088da3380001a48a484b0a15022098071cb0a0548e08bd20e554da01fabc1b44a80001e35ebb651, 0x38d68bb788b3c6855d1e8c6e9a85bae8d1928e50c6d3326894068d70160089282f05d16e67cab059338e4a5a14ae036c1913bc4bb16c3e19a4940020d0425eba1aaf25c000089520340980712111678fb712c0a072d22aa4, 0x44c4c00001104c0380d121116338929e32a4140e589a48a256d1932abc1093804e548854649b232670406e1e1ae6f8ea80b0055d14203c05e0ba6783c000044a90500344841300e396914962a43821382006dabc6d3b709a, 0x193b4ce0a2501b3564980305c0c23cc3d9d6274a6a8707d7bd5e228876a58f5aab07c0001300e034269228112a472c4ada34484c9382a424285769a2555008439afb5ee2b04508252c5347c0c3a4a534006b73d253400013, 0x44f5d15a9d52600f8058028f20bc1745b8732ae6782c99c7252d0a5701b60ef19125d9061f0cc01a0004a81104c0380d121116338929520a072c4d245b464caaf0423266c81e227ae87555a9ab3c6890b827009ca90b0a15, 0x4c0380d09a48a044a91cb12b68d121322428542800d0660c816cad8f001c068000225482801a242098071cb1349144ada32655795b0421161395216142ae8f46374d42dd7468c9472863699b23267051280d3c63389283c, 0x265e04a8002aa034fb0bd04c37d3492f2d57a81f00001a044e08142ac0986fa692e45089392f2d40689803c00004c6081a00004428152382098071cb03448427245134256d1a702655795b00d008014034d59ac0c806800, 0x7c23444e82f05c3aa4f89d000034a992cedc044e0814390558d919304c61f289c62a91744e800022140a91b407c2741782e8c80f8000110a06d0a903e2885548380d214254e0814390558d919304c623289c62a91744e800, 0x1a0986f83e2c28553489d260420a22a056a188272a4364304754649d60b86080005e4328200c1820003104e549db896100c5a2740003e01a9a4088503645481309d4b6871350b64780bc1746407c000068110a0549c6953, 0x8de044002670be17c000113826c8039930100265c83204c0346f8bd2aa7da5d0c9000044e09b207c01cc98080132e41983c01ae35f0c6f1820001e02601a37d348110a05481f2152c22749810818251c1f0000221401e152, 0xd6e204408000503741f000d6e04cfc03c00004cbb026000264a90150846540880004c0346f8110080140312b548139228830c5358170300653ac06800078034089b23267041303e00e02004cb90660c8608c90be96d0a961, 0x259db85691115a000da0bd366d182426016c5489676e05e2665380b5660c5c6ed304d945511950ea44c9cda6afa9fd0223fee805dc183c9a216a9603e48ee00e6e0b32e260abbd710235970732182ea01e000140a2060800, 0xedc5484c83c4d658ad303c0006d05e9b368c5489638dda60f11286e01c2b4368c9b06a681e0003682f4d9b4616c5489676e05e2665380b062e34aa06d8bd60d3d04631682925cd10b491f77380ab85294820d9cc324000b6, 0x4c090120000349676eb4c776ab59f216374001b417a4b3b738d1935d8ba2b50ac9f46e80ed62c1464800edb6bf1b81b1ba000da0bd259db9c68b64c01213e8c901cc14c59c4c16324001b417a64abee042443240012c, 0x541e4ce80c9a2169c1a47ddce001f60b29465eab9402ae835ebec2128204af376c3bb58de1c34c4b6a4cdf8aee9cb971000000bcda12cedc0f064a6b2c42f05b260024039341df0780000692cedc374e0e5136c04b0b812, 0x56a9f48000ed63dcd45a202a3946c1954534892172d49a216923eeeab8a5aaf8ee1d94981e00001a4b3b71b417ae341e11faec5d15aa7d0a00bcf64a701608c43a381fa0c769f6d04d8df28922036a8abec54b3e1d636a3f, 0x2731ee1957d0607350223f9624971bcd113055cc8b8032ef5c408d6e64b81d40c120000009eb7290494000992a44b3b738d55369a3d91305d178800003682f49676e71bb4c1783107808cf611f0a03f653d7610e02c01174, 0x5531ec174a79a32c4012473230ca17296ddd57077100001adf1712e0000f0da0bd71a4001702b8f72140510b9ce400000bd3680f3b712c366d19300b604d945511000f20f456b8307c1215994f132549c6ed394f17871002, 0x41a91cc8957700251bb997d84f5dbb0812bdb58de61d4c4b68e1df8aef2653972e25e0009676e2a42648026b2c5698800003682f4d9b4616cacca78992a40f09676e71bb4c8000e15a55036d8353462d122078b6b509702c, 0x25c02c0147b8720b81805885d2c52399152dbbaae0ee04e0000692cedc6d05eb8d2003248fd762e8ad53e83c1d4140f6023da7db413637ca24880daa2afb152cfa3f0560a81e87933a389073838f70e41f03039b34658925, 0xc16f5c4c15710235b992e0182ea01e000259db8da03c20009d359621783f45b2608c80481700e4d077c138002000f0da0bd259db9c6ed319208cf611f0a03aabb17456a9f49780ed63dcd45a202a3946c195453489013ad4, 0x32b60d3d04653462d0524b0b53477738048e52aae29041b3981e00036685808b460909805b152259db81789994e02d5994f06209dc6ed304c2b728b835440f8ca8752264e6d357d4088ffba017c6e16a68d1a70091cf7197, 0x25c0005073b25e0001419b25c0035b98020000009eb70ea1d4001453f98112e3f5ada4e43a8000265702c000259db8a90990789acb15a6078000d9a16022d185b152259db81789994e02c18b8dda60f11287c01c2b4aa06d, 0x3a219400015084654e30ad7060bcc712c356a0954c790941206849256ddbb69eee70154e3094a32ea35ebe3d0ca260a02ced85aa901b767e9b580e91a63c4bf332780ca0002412cedce3769e0b0fa2604da0d2009e09712f]
private def sub_c_0_9 : List Nat := [0xedc0542119531c6ace32825531e43280e49aa68d6a9b0ca0000681505e108ca9ab31c343b71c6258a0954a0e8611e54c1ec06322d5b38d3ba1613710b424813b68b08a82ec8604815a1d5c192e0ca76adb04c1a8084398b9, 0x1a80006ea6e216811078dd000036d00dd1ba0035b8131ba37400777eea06cd27743f17846e80001a4b06a76db4006f0c6174f23500012c04ddb84891f4c037728a120d16bc0d8d4001adc098680d00035b8911220001792c, 0x2b8c14f614d00054c1882f259db9c699518b57811f73b46890ddd83562a626885a393bb9c055f29465c4f3d7ccc578ae000edc62cd38762a600126da63565340012cedc2d88f8ad49ac14aa06d41462cd3d702900006a0dd, 0xda61946a22501c8611ce8c6e9a85bae8d29a9e93603d0f29f9401ab16cad47119512454da31540eca10724d10b472777380abe294a51976d627b6c3d74c4250af587cadcb95e8650003501792cedcaa4a414d4149d489953, 0x1aad82100e396e8f4623944a6c8c992ceddb4c0c91c384a38601861bd57543f3403022a3966627c2b1c00217ae65c600000386289f0000264708e0002384fb0c11c0000986e891ca23900000d0780c417827259db9c6ba3, 0x804c8879c6b440f00003c0620bc1392cedce376986538264cd90501c88943e00e37022ce59e360b6d84b04256c9f887a07016008320765751e45b04815a430c728485d82c6011c0421cd009a31e81900020d4433388e000, 0x1ac2d0a1e948ce12c0b800132549c6c5e05c0ac328b61d5db6738c000009959952259dbb28d744ec8fc1ca892441940000d566264a95a642567f0c01b0c80009676e05e0f03226b2c48705e0fd16c9800900e4d072ce0d5e, 0x9ce709471861bc032aef340302423ea9657a0600000d56653cd98992a48581e027259db9c6ed304c1913d26c07a1e460042272d1abe84815a8111ff7402ee0f0c4561f60f8159ee1c51b63d83096334523991ddce00cbbd7, 0x56653cd9a1671b178174cf0303a843c6f9ce6f93b001442a6e190211802d14b0d60000711e8c00004b154b8dedd69889c5e05d33d3aa0a4c012056d7499a1b54d00357582d65432030884109cd16868c0c00001a982cfe18, 0x15799836000e51ca43606c000384703a81c00001ea6c4f40280646d1f60015994f1325490b12cedce3554da641444c6b01518b1eec182e060a68c5ca7963344012473230ca1aa963303b86b0002a5db84c92cb4c44d3aaa9, 0x9ce380360870ec6f88888900416e192871982af4181700003512a39747a31ba6a11c00b8071320f84b1c6d0c9413586680350e13e812923d622400225472e8f46374d423801700e0f84b3b70b60902b6720030d90c943889, 0x3dca56db63d3b4260abb806ee65f613d7406dd9fa6d64640774a91a63c4bf332780b00001e027259db9c6ba3da6858a9099366acca781744a1f007239d18dd3508d64f49b03c99d4fc249655a226560e2d842059178170fb, 0x5c13f6e1a8ad82c02b0d842d0203907200006da0c3006c3600001a09c0b8d456c1080a92c1baaa7b70261220f1c6ed38bc638f61dd1a11e42c49f41ca613710b424813b68308642c22a0bb0902b645ceb0eae0c9703e, 0x9c968e4d06b3760b143ab11f02ad4b66613c060007280d61ac0076e2596993aa0a56c1080a91f4c15d150a985346ec0c18f34e3d80c0000840549676e8bc638d59c68f244456a9a0ec1600001704e4b3b70393826c872039, 0x37616d58a871f02ad4b66613c1600012c5520e40703c71a1601701838c668568ea0300001c80e258aa42c02e56c109d1e8c6e9a85bae8d44a8e4702180f805c1e027edce3769da64149d40c0ea2a71be4f801046a2e1cf73, 0x5d1901191fd63dcc7546fb4726a4900137616c16439562a1c7c0ab52d9984f058001db8965a62269d5050185520e5d1e8c6e9a85bae8d44a8e47021801c1f00b83c04ee3769c5e29129c6295300516582c3905808fb9da3, 0x9d324e7382323ea2c1600b0053903b4398801ad438f81563d54b1ee13ca4b2b0580000e407017030160e31ec15ac14a9818000060962a9072e8f46374d42dd746a254723810c00e0f805c1e027edce3769da64149d489858, 0x8731007c0f559c297556d873a3f34bba61ee2240007916c47d4046405c1d400018084160c71ab5041600000d56c1080c0fb0720393f0794d89e9d1e8c6e9a85bae8d44a8e4702180f805c1e027259db9c6ed31251781749f, 0x1f69f83c83d4d8e8f46374d42dd746a254723810c07c0784b3b738dda6a00714a7932ad40102c0b70e658cd150e724c88f8157bb94b18513d95855800747a31ba6a16eba3512a391c08600707cda73a64982c0b602c01287, 0x30140dc08b39678d82db612d27d5b27e21e81c0102e060ae83b4329d61202c0b4121ce00b800346a58f72950b00001c80e02e0f01392cedce340c27e1f61603a95360b68c990893d8892b958305c2ac0c00001aa1007153, 0xac85a048e494c0c00071bdb89603c02e99d359624382f07e8b64c01213e8183825482001238c03bb7d83c165440b8001789805b0fd43858935a67259db9c6aa9b4d1ec4c82e0249a00c00007809c9676eda605c1c80e, 0x122a6c0e00001b88c5b2602bea0ef421e41533c0e2214b20845701c0000712001c000e8f46374d42dd746a254723810c00e0050c815ed344eafc2ec5b058a1c7c1a359ca5852eaa6d6da8467841f348f5e3c52043c763827, 0x7200006817747b4c0a9b4084adb1186632b8822f1be0469d81702bb502de86a1636600a1943003089407239d18095ba2cad423801381c0f29f87de289369c02d82c4fea1c5b0cccb3a0d490ac042070002250cc07014da6, 0xc3add8e1ed63790f1312da7a97e3972721440004b556ee82580055639e2580000db4c84acf81bc2e1a03400001b88ed426e216810510900007b0eedafaac42c2c00001a858d9ab329e1ec1cda1ee806ef103c00042d0256e, 0xe5c9c8150008c8258171398bc2ac000681f61e41ea6c4f405c1e6d305e0c51c19594e3889c802860258cc82323f5f6bb23fee83215ade80b53462a27f4fbbb9c002a706528cb83e48e49506bd7aae310a015710257b61094, 0xd01e40b83c4f42885599923f5d95aa7f7060f93627dca208c7d83dda729e2f0e20044e63dc30afa0c11ff741912c668c5432291c156ee70155f0594a32e310a015741af5f61094102579bb61ddac6f0e1a625b50f1ea5f8, 0x1543e33329613c1700002c52eacca789994f34658a5732268d4b0f4ddce02339970b8f5c2e00052e0bc1885a9a2e012b94a32ea59eb89e2bd9984080003805c1303c0b02405e9072aa1a07d8a20540b815ce790a42c15000, 0x42ca0c14a702f62d840a9f2a35c440800d6e04c8c8810006cd0b2b30540380b94f04ab284cba3d18dd350b75d1a8951c8e04301f00e6d320e554edaa9b4cac54fa0a4ea4c888d8337c2062d82c0b80ba3700109b0ca1c287, 0x1ee1700000d3668595982a01c05ca782559426512a39747a31ba6a11c01f00e6d30b988f101be4ec205548a226c89d5fd8352e4b45b275cb2a48f5873940b0d61002569108352c504e09c005a6122a6c5100056653c129b3, 0x4723810c07cda60bc18a8094e38a4c8b60053442d05b4aeb037728734627846185cad4905506a00003899025747a31ba6a16eba3512a391c08603e6d38b72501605b004a1e190f8346b394b0a5d542336c39da483f34bba6, 0x42cacca79b301c095650fb4fd6902e03105e4cac1a1eae29c03c83d133b4c352801c53442d0b64aeb03776593466143500001a0380bab329e0950b1b35949fad2132b0687ab8a701f61e41ea6c132e8f46374d42dd746a25, 0x4ea829548bd05e0c4354a718a00a1708133360d4d18b9a216923eee52c662af8ee1d94983500004ac155d1a71020001799522698c350000540380e01742c264d9ab329e095650274f43ed3f5a40b86543513604e00006817, 0x1020001382a44a8e5d1e8c6e9a847000e0f80700bed317a41d54da64141a84099904647c7546f8f61ea4900105c0c031d83872a1d4d0f89a2a592386a00004c31863000e1031863000c14409a70da4c8c188100041ed3113, 0x3960d4c1d34ea47eb91a74e368c330ea113274170ae0008454d22425ab205100004e0a80701c02e1a8c71ab38c7b03302560a41cf21a70d40001382a01c05c355a804647f1027934220414a700401a8000a2123944ba1e7, 0x341382a747a31ba6a14720391281c02fb4c3513644e55508abfc4619ad419923e28ab927134f68c57270160aa43500001a0bec1d72530ac4e385a56ae032c94a5242c00006a4220a8070a244e4d8138172ab6a0ccabf, 0xae4ad72ca923d652839b8057aa58f9caa0620c04481c0001e4490bd03e1d4cc823b061e80f80020e1d43cb0593e69c170fe500ad43a80020e2f43c89233a9e8179955005505b2b51fc07cd399960a07c0018e35671af40ae, 0x3be0381308dca24893a8960380000b82a01c09c3527a4d80f47d99d4fc2b80e1362aa6562f5a8c500b8cc8890380000682a01c1a93f0fb0f20f536027747a31ba6a14721f11281c02fb4c4901fc476a31419923e9c0991b1, 0x30a14c0000a01614c1500001a5551393607873ae51ac3ba09c0001c1fa8713b9624d699c0b84603e0388082515e09c0f8003cd698d58270000341e07b12c0e49cda13ba2acca81f0000340b81c382548d90504936a0aa9b4, 0xcb2a7d4b9320b916c0602c0be0ba58cd14ae645601a3ddc6142980002e070b12774383f40f82701c89c9b26751817c0605c53f690ad85a00003533a77566b290e16205e0c4ca96318a2d883583cb2a5e6885a4aeb03771a3, 0x3e4d91382701c094151ab38c6709e29753f60c9901f0000707e8172c49dd0e01f04e0381295544e4d93582a0a66b0831a753f5789902a0000340e0fd02e5893ba1c03e09c070254ceacd6515544e4db698530b42d883576, 0xe640740002841807c0038d05a0cc56a7e1d42840e00002e070b12774383f40f99336409c0702a26c89caa85339c71c0b800026da02980001a5483d8962444a46402a000548ef9cbabd738990270000707ea1c4ee58933817, 0x990cb4a021168074000130a407c0001704c4b0da76e0c8071c183e0f20f53609942cad82101571a0b419033da6a0b2886547e9d815e0410e38a684cd0070c8f712513055dbbec2406dd9fa6d64646880ee9523407c97bc5, 0x4e0035b80f01e0012800f01c971244d001e0015b1b4259db80b8320660980ec9f1ba1b048a6e21681075857056074000263684b3b738d02e0b41903342c26432079038e0c1f01d16c07fb68ea47e8ba7482b1c5341070c0, 0x56c074119ec23e53c754e9ee6038340dd03a0009676e71a05c16832066074070270512b64f98b2a602a3c0ad0da0740012cedce34168320668584cda6ede9fa680a10140a00004202a0b4190334149d54080a01803d49d74, 0x4e0000b82d0640cdc692c03b2201380e21e1b4568a11d40740012cedce341903304e3502c46417a1a08fc7b0f23abb68e245c0ac138000640cd0b0998f61a00500b0f324415c8545c42c13800259db9c681705a0c8199b4, 0x43d16ce9abf21e4c93ada204e000069b456d88011da83660cc5ba7637c19b1184202a0b41907b21684902659c9683c5b26003609eb6c560d00a12a02b04b1b0683830033a42542e098964108a704e0035b9b50500035bc2b, 0x5c1683206607413c880500383d2bf2646f811a9f306074000320660f02c4641206648f8bd20e5547547b0d002c3cc910572151710b0500000e81705a0c8199b4084ad83362037c08c5bda842c6cc1380e01e096682ca, 0x4f03c101b761b83ff6b26203a0000b8330640b40e9c12a4142569473966d10e2b601d6a06e86c49209bb7212c3c05c0001705a0c81981d4ce9acb12774383f644147132acc1383c01c4c8a882553f7940e800edc4b2d3027, 0x2e449e45ed303a0a14a94a0421cc5cb803a276a1681d000e0ca10f20796a0aa826069b4f1edb613055ced09b6eee0361197406dd9ebed61de988818ff05000369b8348e5c893c8b2aa41c1a266c7a260ab950136ddc806c2, 0x4fa6b70201dc161f4140980ce26e65a0d054000b91278f255483e1e35ae0d4bc8b17a0d369e0b8ec1f44c1571889984db7755c837616c120132dc2a781e07639a7430e4986240d8050001c18172843c81e5a82aa09883e1e, 0x4248100c1744a31530f0590ae9f4d6a9792927d0760406018e184eb0500740c00001a05ca10f20796a0aa90717a1ec131272e40d36982f0626564598e35677468282b5f24954839216849020028f25d128c5421987a18297, 0x340b9272e4060f601d8bc4880d82b8a80600014204647f260d94dc074000172843c81e1272e40a85b81807a3ee4f82e8bd1e4c70180000340b9420542dc7903cb50554838bd0f6098939720681a04898e3bb6bc1c90b, 0x9aa1c7c0f5154a587a09e5259581400002e5081a27417a3c81700e04a1e85bc7705855483a25472e8f46374d423803e1272e5b4d05275574ac5389a7ae89f71e8f652e94e66c6e0061ac06441870a1e738f81ea8847a028, 0x300380b9420689d0129072aa0a0c71ab38c790888280000340b9420689d0aa90717a06007025747a31ba6a16eba3512a391c01e90c07c1e449cb96d38bc654170b78ee0b0145a64bc9b07dc6d93f39c009b35671061c571, 0x2840d05eccf48403e73a212941cc4db802124fa2a14e21b932e8ac356803c000bd4ea82817225472e8f46374d4238093972068030224c49765d001d7487003c162871102ab3300f000e0b94844088000838294e008015000, 0x1ae8f46374d428e43e22524e5081a2424425283989b7004249f45429c437265d1586ad0220000507b00c00e02e5081a2a9b4c03f102793422040780001a05cb91270507b22f02e32a47ccc818747a31ba6a14721f1128f2, 0x3638a0d080b004ad42dccf88196543a8452432c1091701e000170870f82f41dccf0760000682e01c9fa7482c0f939d3602a44a8e5d1e8c6e9a847000b94135e860038802a94383b0a4ad427d023d6a481d800d6fde029000, 0x38a93e67c4325a0b15acce50f964e48f85242954b073db0dad5eac34c4252fc00f0000340b9420300381411f0545c8939ec8bc0b8cc83410e65512a39747a31ba6a11c01f36980f4d80f47d99d4fd39e7482c0880ef1050d, 0x8dc5d15aa7dca20601e85247ea242c922030000340183ba3425582b0300035b9f20300000681724e508b9034747b4c0c2250f80390c239d181e9ba6a16ea383468283327b08fc5e32a0b80795542228b11d0d08802c0105d, 0xd8080dbb2cd2137f48906f07731bb51ffa640a8000a0cc40ec00383069b4c9284c13055dbbec2406dd9fa6d6344988778ffe64ea1d70c10540000690750788d37204cb35b4ba0280000341e0264e81ec5bc9f17a41caa80c, 0x1e0b41983202e0d0b91421e4060cc81d2440f00dc550567b09391f0501a03c8e21ba2f66876f70691c1f03d4d809a374bb56a00d3ee51ae90e11fd78054528108732f426c5c8f4700260f99dac3993eeb03a58c2a8871fb, 0x4d80f43c8dd1c42f66876f7060f81500c002b7850c2e098528108732f426c5cb803b40e80f9811e95d0f9a3fbac7ef602036ec4276c1bc224ddd9183bf103b6e681f001b4d2383e4f29f40fa3f1818474a1bf03e00006ed3, 0x78060f611f03a4880dc5505607d139551bb88311a794dc849026592e8ad6b68d014324d4280b004e0d2a42e09413010a5914e0600000d02e508938342e43c8078330640608f81d2440a01e01b8aa0acf619904c0b769868, 0x186064006b70d20640000d492140d91933822343d9220375b40ca040300000b8f22840d0078330640b40c00e0f407ccc91f10f168c59a7388178078000f49d05b82517b1dc0f80001a03c1683206605c791272845c81a026, 0xc73ad43819020001d1e8c47237b9a1553647055ae5151cdd350b75d1a8947000e4fc8605eed30624300ca8703f0e0478a5db098b5729d6d4a575409b67607c0001303e07c007260a807c0015517a6c84566615459692019, 0x2a41400c00e3960401983205b2b40780074605ca112701e063462390680383d0504e86e012a493645545e8f2ae2ad53e8101bdcd0b928a2a472edb18f43d82d12b74d423813f2ba0f864f699e349802c0146d03f27c17030, 0xddd55e328c06d612f9757f77a3481d8007065401d84c3d0528108733cae001d8009338706e2230760013b96225aadc1c800d6e658150004d641cee01f00049cb945e8a80ac0c80001a1ec1cda1c3206c0800002e49ca100f, 0x32e12deb8dc0c3868301fe0940000680f43805c1a1424ce9dc081ec03a4880d81906417c00c38da66d88f999bd49e40fe594f69ad3759f0540e5c197224e65416cd048e0301f03c8aa0acb1588c22785bb6c24100ee2d1da, 0x946dc87073136493209bfcc3a515e84b00003407a1c02e0d0a12674ee0400e81b2440f0f6019065154159722c43882f80185c0324892732a66416cd036c47ef527903f9653da6b4dd67c150397060fa4c9da70155e3294a, 0xda63882fcd00180ec25c5a3b5bb9c004a2946dc2500001bb4c0781706850933a77438040f601d36c47cccdea4f207f2ca7b0369ad3759f0540e5c197224e6549101905a0c81e455056588714d048e0ed1fd780be0301f16e, 0x3c02eae00d2378dd956ec0d85035682f40a8000d42bdaae148001624d6085840a74b212c0000d01e05c1a1424ce9dd0e0103d8074db11f3337a93c81fcb29ec0da6b4dd67c150397064881e0190651541582d2e449cca962, 0x1743c1e4550573f400c2e0970c46803e2c415e2d05435014b7705400048c2a05400049cb90570b32642b80070649cb9272221ce1840a713f59c2c8007060fb698c20a41cc2a057000e0f69f38e6dcbbad02425ec2053d67, 0x8aa0ac0fe594dc9eecf82a072e0c252271a00ec05cfda1e0061704b0a97d06e04c4472640c80001a03c0b83428499d3ba1c020074db19923f7a93c81b4d607f2ca6eb3e7b13d82a072e0c251220320c81697224e6551383b, 0xced958619ebc16a9c65d5fa7c4f80e80001ae8f46374d42dd746a39430894a1034da60f84f0a5ced958f0abdcf9cd06f01d00003407a1c4ee58935a6702e49ca11720680f0081993d847c0e995bd44880d9b64f20641902d, 0x32e8f46374d42dd746a254723800b9420680383d2180f803d0e1624d699c93972da60b818032917178c71ab38c7b04c8d004b3ace99d054aa5d418e735b201389a753e7724947600216ee52873ac2b00ea962fc3e29787e, 0x4d60a857da6054000068172e449c0c80e2840d03d00f4cea94d383a32a075d1e8c6e9a85bae8d44a8e4702180f887369955a1a02c0105d0bf1de1c00c05a0b1438f514bb607e3a61efa5c7d44188c6648f84499e0a80000d, 0x32e8f46374d42dd746a254723800b9420680383d2180f803d0e26b4ce5cb69aa54e269c1518e356718f60993a71694182d058aa42f80109b0e1438f514bb607e3a61efa5dce8fad2b4bd190e5d6a0a80001901c03d3b962, 0x50e604eb0acccc2297081d00003407a1c2c499c0b9272845c81a3a3da60651287c01c8e74607a6e9a847001d054094c5a2440e664f611fb446541d0872ab4362d00b0041741682c0bf33d4380c088302232961f00640001d, 0x44e556ba479b942d805e599b07ad4901d0000c81700f4d60c0b101902e49cf1ceb2840d133a774381400800e0f472cd91c13262b8b9459747a31ba6a16eba3412aa553e9c112a391c08603e6d3c3c38a489a18f20082da1e, 0xd42dd746a254723810c00eda602c0105b870a1c7a8a5db03f1d30f7d2ee747d695a5e8c872eb50540000681706850807a674ee8700c8500200383d02554aa7d383a3d18dd350a390f8894d91523269ac9397205c0c8f181d, 0xc2e9d80c8004dc42d0204502e00006ba302e0d0b914224e03d33a6b2c49dd0e019326548d90500208943e00e473a30e587a04add152ea14e2a7d3801d8b40b4f182a9b038d264a144f5d05b6593d6a4807800058e8f46374, 0x720012281703241c0ea834e61395202e0652741288604a0000683205c0653981709ca90b0c5e04a1089c9742962d4151a404a000098a80540001902e5069cd3e0e204a000068993bb6800e80001a05c2716142b67c0def9, 0xd29b615eb7755dcdbad024d85d0e06e2740698482ed41e7beb9e04a000e0cb09241b813111a1908a000962a42c28544d270edf688d39c428c7f4220000260ec1d800c316804283b000034b0a15349dd00de59df25d13b5e1, 0x940000680f03241cb092c02e91541839b406cf30ed303a111c182a2960450a84e2423a95d8255480ec912b329f158158e29a091cdb20bc2210939d88cb29ed148018730ba4883e8bdbb9c014a32e131eba310c3700771af, 0xc34184ff0601dcaf74a04b0000376980f0329140b90703a111c1a832580e6d002a2c26cca581142a138908ea5760955203b244acca7c5605638a6824736c82f088424e76201f659cc2128ed2198b6130f40210e67e55ee94, 0xc82e00fcabdd281280000d01e9140b81920e0754192c0736801516136652c0883b244acca79218ac1110a84e1d4aec12aa405638a680450959872ca7b0848a400c3985d245c183e4e7179059b6da676b7738029465cdbbd7, 0x707b4dccb7670bb6360b770960000680f03241d228175064b01c83b2456815994f2420a8b09b32960462b02b09c854752bbcb282cdb02503a9cd526d3088e0c1f0e29a091c22e610948febc04b43316cdb9e821c52810873, 0x4f60ecdb12d70682d13de8244acca792105452c08c560561390a8ea5761084382503a9cd525f49a002cebd0f00619e174320a8b2d5e857d286a0772194b29c801800ddd54c2b800006e0c96273e70c20538a45a67602a000, 0xcb252ca7a7b084044754565760ac2522725b7a1c183e09600c22e61a1e02c0142e87215165abdd2815c771da4b2864260030000ac0142e4e7178b0f380e629c260614327682a00001a5840c92c20e05d22a83073680d9e59, 0xcb2859599a729f86ca883a8b60b81682ca1aaa40105d99f0e543ab01f068d6729614baa9b5abd181e12c3f2e03a001520a92020440000d01e914272a42425850a81703241d39a8325807412839b400a81d9b3566488db20b, 0x4485c0d383a05d434058020bb1e21c82d0590c1438f8346b394b0a5d54dadb508cf083e75e52378a40878ec703a0000680f0060380893632a557b73a3d18dd350b75d1a8951c8e01348603e24509c484b0a15da60810fe61, 0x2e069eaf02354489c9b2134362692284e54858417a382c67d15a9d5b6e4c0ec9e1c820e80009a48a484b0a1504087ebb21604a0000680f00603808955edc89c9b3a3d18dd350b75d1a8951c8e04301f090a15da66540e932, 0xd1a8951c8e04301f0272a42c3b4c1f0a5db08cb4ab9dd2e0e87504505d436440020ba0b218a871ee3f1d303a0011664e82d08a001d1803431b4f46374d42dd74683e14a8cb4a80f42a03862815242047b715504a892c1a16, 0x2a31412a24b065c10b1a7abc0e94b04a1d41141750d91002c0105d0590e5438f803a0014b2165300bc18833470aa4f9cd1ddc726af84a0000340180e01e31408f6e2aa05412a242e069d0a921b068589b3a3d18dd350b75, 0x58a1c7c0cc52d90708abd41a1cc050000640b941a732f60ea4ea7c0140280017b4e0a0c8398e3567184c83a38e0e8006b70266e81d00001a03c0180e022557b722726c8951cba3d18dd3508e00f8139521212c28576981d, 0x4c55942280001b85f252923d60740000d01e00c070112abdb91393644a8e5d1e8c6e9a847009a0f8914272a42425850aed303a9cd41a700146e4ca82043f986869d51d482f2cab310e69c0580229f86e37c392a21162d84f, 0x473a31ba6a16ea3834681126c89fb71550146ace31ec1320e81a92db946b54d13f3a04f1622a134e0049955e02a074e10de08aa58252ab2190e62d8f80581354380100008547f43094001baed307cdac4f0a5ced66f6c159, 0x1f94b9d30f70220001783106638a4597cb0eac04a4ce0220035bf70014000068502a464ce084e02e00f0b9072597281c8030000342815224406c0180300004cb000300003407a4509ca909096142ae8f6980344a1f007218, 0xe622856666036000009520a003c0180e3964852284e5487070f06dabc6d0aa1933642b84d00aedee8f46374d42dd746a2547238045a180f85850aed307cdac52ed83788c93169573ba5c088ea8b60b4160d700416d4388c, 0x5a0b06b80b00416e1ca871f00280001152c004a905001e00c071cb242914272a438387836d5e368684aa1be3266c85709a0148951cba3d18dd3508e01161f10aed305e0c4198e28b31e4f18d75084300105b302aad43821, 0x15c140a904e2c20289b227edc556ba5ceb94ad49922403b964d00dee68b055e9a53300280000f00200d12a39747a31ba6a11c0038e589a0f8704c99b215c140a924509ca909096142bb4f0f00a0db578da01152c06c7545b, 0x5767d3710b4091a80880001a0240400744fdb8aa8530152dc1705fc460ad3710b4091a8078002aaad4e700a00003d228012a400c0709a39602883a70b460040000d01e00401ba3d18dd35080e39648445a3944a704c99b2, 0x326548d94b90660c82f8261c99440d8910220000780800e04535a7a4d80f43c8268da5241901b1ba6cc400110009b00400707a9ea368320122f4da46e56a1593eccd43ca0a5b9722720ae4281b0000340780800e1a0f79dd, 0x510d01d1dae71bb829028001adcf683a0016e0b71500a586897a140500000692c4e641f11da821647c1401d0000340892c5069cc8380800e6cd5983c10053c2121c05c0c83de238f31b5020bf0360000780901001c089c1, 0x8a0001f2bd4e5a504d9bf07800006a834e600403c372091c8961070111b53065905028c1e0280000f06e223078002dc03e4c000403ed3be90d0b7052e704bc9d1a95984d2aa03c0000341f260cb20040480800fb4f3087f, 0x25841d30659be90d0252bd3d5a4425acc09400050415096002dc738e6dcb81212f274b41661347a8bd2aa57ae866782500001bb4dc19e16ec9832c80101202003e61b441fc1e73808a0ea1a03c001b02dc73825e27c5896f, 0x3489ec3d8c61cc10c1192236c8fc67931a293c6458020503380780001a9cc0080800ea0e36c370e9b4dc19e16edb0b601048e433c961074c19640482807828c2503a1b812d0eabd3d40a0000a0eb612c0000db709cd41904, 0x2e8201c1808da65b8a861a3d0698f03800af59ca52bde6cf139a3db08add94e36a80cf93121673540dde9d051b40440000d0020240400701e04483a735064b00d81d4ce9acb127743817c170300647be36ab74c196505a6e, 0x360000680f0060653980101001d41a152c2486378338da4b083974cb29ec17a090129140b8390766da7880286e1d09120b9988fc824720620a8a5842917450f7844706139526610fe0461a03a3b5ce02babd02200006da0, 0x47e4101882a29610a45d143de111c181bda77d21a16e2a0075bb6d8464ddf6082257a6a02b824000a0d39f380484e98730a26a0a1ee02257d5ec11000141830140007065d3606c20940740001303606c000a610b5dad022d, 0x6ee7c6ea82400003c00a1501001cb09218de00c0ca834120bcf7844706044120dc4460440000d01e8540080800e58490c6f06600c0ca834e64b083c6d2e99653d82f412025228170720ecdb4f10050dc088a30e848905ccc, 0xcb29ec17a090129140b8390766da7880286e1d09120b9988fc824720620a8a5842917452d001b29e7bc2204e549986d107f0490d01d04c0420900038307c7a0122bd4e5a502b8213f209000383da7d6822b76dadb60de262, 0x4828c3a1224173311f9040620a8a5842917450f78447060f80ded3be90d00e96e2a0ddb6c2326ee5676082257ab342be9a175c81d72be7bef78b981b0000340880f0060653980101001d41a152c2486378338da4b083974, 0x248370d104b43a4a0262bd3d4eba96e94d80aac24a036ed7000ebfbdb06f0f88f341047ada80f00007a8a81d00003407a15002020039612431bc19803032a0d3992c20f1b4ba6594f60bd0480948a05c1c83b36d3c401437, 0x139520bb31a6b40880001a0040480800fb4c07a152c24855204e48a05c01c6f0320bc1883320e9cd4192c3df1b5048390885d2d002a076e0ca5e59416488db03e0849ee70ccc9e322d1f8028e50dc3a01104828c0d83a, 0x17a554da0110365d1302b18dc3f8170325346315501b00003c071550226d05e801012020038178dcad42b27d0371b41982d03a3a0f104303600105113ae80740015517a02403a9746f3341781b0000200382e06445a36817, 0xc3832c61d240500000d80f01c004040070be0895a9b3040a841218e4149f813824001adc099f00480000080701017c0780e0122000f28453095550c6d16c0ce37cbb0680880000901001e374ba56c0780000f01c00404007, 0x1001c1202e0600c80b98c8da4d913f6e52ea601e9ad5351b0101d59e62da70d140059853882824291412c6f43ead80b087c36a1ca88cc1874940b00001c9c45b76e0608951cba3d18dd3508e0590a7d0e047046a1c9807a, 0x35a0bf28ccd37c0a00000901001d4c2558da0cc16c780685093a4bb23e0940001b01e0380080901001c0b1744c0ac730b8dedc2f0a98b30ec09103887b46058006b70700900001b01e1b912a39747a31ba6a11c003800809, 0x1874940100001a528108733d6e00538ac57b7194b0823e63e061d2f05400006e17b3e37b9a2c157a694cc02800003c070164484c80d8010120200381102e17c1281e56a9f41446d3620cdc682499a0900027d01201d4ba37]
private def sub_c_0_10 : List Nat := [0x4b1e0908020000341276e44e4d80780e02c8909901b0dc8951cba3d18dd3508e000202404007da71b54ba9807a6b40f4f305c0c00118c3de10e3b43516c7542ddf4cb345143a7134e0a1490210e60a853abd242a58410f8, 0x20c8014ba98be80080007617682c12000027adce502300006c0080800e0909b227edc0095a9b34ef1b2ba02f52e086d4161242b10010000120200382323f2ec1080001e0380b22426406c0080800e0081983205a17c0f255, 0x24e9cd3d015012020038464ea6313e82f05d2ea4429805aab00d80018a49c0aa97530a6ac181600003c0700101001c011075064b0bda708da080190220040000780e00206c0b132448008ba26c4c0ac41197057409113d70, 0x1c0785ea550444c91247804a4840b00001e0380080901001c012a202a49c628160365d25c8330640b64400200003c0700202c3149381500206d302b1b2c06c0012702aa880d8200360000480800f2e50483205b22010000, 0x10024e0cb906417c1683315c03c071cb2a5dbc0d8208d66e10a9218f00040010f26568c1000000201c0400900464ce09b29720c82f82d01e0385e9073691df2886d03600000807010024011933826ca5c8320be0b41980f, 0x18e0bc1749f1d403c000011aa4ec6f8bd20e6d0a09580045986382f05d27e3700c004000008d51be41ca088e18e2dc1780200003c0700200249c45801000008d919302cad40093644f5d00080000464cd901656a07400807, 0x46a93b1be020039142cc2e01701717c2cc078000023546fa69004a5d4c283202606f52a42c4f849515f00400000a6900403d0e1774d42d88fa602d48f01782e8c8008000011aa4ec6fa6917096c28979230e34a13e1, 0x4385dcab00f2406b02181e05c00800189321c343837a6205a4a28b62ba7dd1393602846ce6574b4e8b00780000403d4c23703c0b801000004024040070023546fa692764500781e50804c2ad0005e524c600f00004c69813, 0x28720ab1b23262b86aa3b3100b328c5d2a806c001070024284a883382050ab1b23263541703006462245e512a8058000d51be9a50a96113a4c0078000023546fa690044d913f6e2ab94c5b11f2c2980be96a4e966d33962, 0x2ac140a91931be9a45c249c40e34a13e1194346f550c02602e3d00b0007040a15636464c572692c45b13515a2fb5d40b000004140a90011aa37c5e90736820c4710a12a0580d82f16f27e3700c01800083801214254419c1, 0x2e8de6682f0160035b9fa016000008d51be9a40119336402c9b227edc556ba65316c0080000236464c008d51be9a4058070100240b8ce9740cd422550272ec2a80b000004078020180580580b000034008d50f8008e0814, 0x26c608ad002000004011085409dcd9ab52e89a46a80b26c89fb7155034a0aba25b23a454ab13852ea0cb0aa426f69c1a990218480d60070100265d80b000004012a04eead4ba0d51be9a4fb00b4b68555213b202a6003809, 0x31369c058000049e8058462abdb913801544050e41564e63546fa6901f94d2d8b62fa5b3155a731203000001004a880a1c82ac9cd3d0d5414a90b10b8b4e608b8e25016000008022e8ad55000b38264c0a0ae03a5580d575, 0x8ba0040000b0a05480112702a0bc17464018000059b2326008938155440046a8df4d201c040099720cc1902d48d44e4402b49453289009000004012a2028720ab2734f43546fa6901611913f6e2aa0315aa7754188315062, 0x40100400a3553492b2c2a90272451061884e89c2193d4040060000040280500000403004000004020020000080480126c02c008004e69e9511132a9878058000166c8012a23262b828152002050e415624e054a200c, 0x7a2d9300489249f41902d9c85892f82b266030000010040140203636841c5e88468c2d9300484fa0752f82e05739135c922660b4060003682f4b094b01600002804004a893d27301611a6aaa44ea589408330641a0cd009, 0x564cc060000020303c0134ce5890e25f05e210a13460ee09c7e8b64c00384c812026000008040040140680c0f0270eba7503a0c9304922580a711a1202600000aa448a2700780000a0080080417a41cda03601621006346, 0xa008008040185d15aa770261e0eb89c0640764928301800083813032044070130000040200200a024062b52e841d3e8360ac9dcd98db9c85086482e0647b253813000014010010080303c00f026a0e4903205a75cb125f, 0x36841c5e80901001c170321d2d180a20a4eb2dccf82601c050000050040040210701202003a2f9a89b01312601c04c0a0004ea6ac59da69726740980000841c5e80800ea5d1b82f05d3125d0b64c09f40600001203004800, 0x45e2ec17279974030000050080080590717a024040070292e93c9a102c8293a87903b2de6aa6005e0ac16d029cea4d37014000014020023429e4040071773513602f0572e53ece705a2d850d03a049b40b00000a0100080b, 0x9a803813013000004028040045b678a6c37c684134d501c8680a0000040100480800e2f48380c2e8ad53b8564fa0500b4e499a8540600000a0bc19cfc02c0000282e0653f00a00000a0080210717a0240400701805135962, 0x40340280901004c404f4342ad80a02f0573dc0b4d94dc04407011000014014dd71a5086a02101cc145695302c000010050093c66a275028000028020080b809aa409c8bc098000080140100905c8dc1900800e0513a813, 0xa034048080229acb124502c4b00b82f05c0ae86811000014010040100589628300e051181d545605c0000200a011178bb05c9e67a01600001406809010044960160280bc1702ba1a0440012c37c687298512c205800004, 0x4e649c234d55489d4b10330640b50ba522e8a4c400680b002400004004014068090100300897456a9dc09cd63429f40a12c05e0ae8680c000008020050180453bab52e80240402e0268dc0a0b237c718d080e0a211009800, 0x80203337c6850bccd42a04c0000500800803009018140a91c10220be4f84e0073540702d3972b401800002018048974bea900880000401002801364704170329ab3cc2700812e0300000400401404808018a880aa7a, 0x3267040180b00e0225c833065358d0814057366869422585b45b091eda1380e00e0060000080300c0240789c12602c0000400c024d91933822f4839b401800c038089720cc16813ca22d95a89168d40c05a7a0306e007003, 0x4d6018048502a47040883f05e0b81592c17810255cd509068416d08a272b4e000f0000140200200200d22a1c2c49ad33806012140d915238241c0fcd537c6841987171a508c09df024038058000080080280d002018049b2, 0x220000280900c0341782e0574340780000689c05800007db8048000065540300000c00c0180001a0140200938264cd90034ce9acb127701603c038089720cc194ba3420502002ba1a00c000010040140680401600d22962, 0x5042d95a9ce052034000034ea8489680e01c0000100b02200c0480601a015d1c925042d95a9cecb28951c86ed19281ba1ebd42a480980000a02c088040040240316154813a4ec9235671939a83ae9384ba20b02400001936, 0x820f53ace101c000028030160100100900c8440400705c0c89e84107a2d93aab59c282c0700000a008030043ae0b81901201a0340000101a3549580d0000100280901a0080581100c00ceb83205c19908e23026a0c0749d, 0x46c0400000100a02c0880401e0080480601a9153b9624d621019c9d9246ace32735075d270a60416038000030040240300501a038272a42c28551128347c06406800006014048060160100100742203a6b4dd4f20bc19ccc, 0x7e0380000100c0100480200a02c0780d48a038040100665926b8b637c104068000080080780b00a0240301001c03522a772c49ae70cd53aaa0d1a8100000080580500c0240780101c03522a1c4ee99d3b20b16c47d1a810, 0xe00006008010000072a409c9140803201804d398140220300001502c04405d740220000699302c000069b202a000030093aa0500000202403c024e1026000069c10240000680c01800002006004014eb81000000406809, 0xe020060100029dc020060020000300900a0580580f0048d4030000060280200001e0040200d45400400010022024035a802000006850022000069520200000702d01c0000400701c0380001202c054024b901c00006007, 0x400c01c0080c0040040000302c0080280f444008000015480040000109c01c0000142a018000012c20100000e]
private def sub_ch_0 : List Nat := sub_c_0_0 ++ sub_c_0_1 ++ sub_c_0_2 ++ sub_c_0_3 ++ sub_c_0_4 ++ sub_c_0_5 ++ sub_c_0_6 ++ sub_c_0_7 ++ sub_c_0_8 ++ sub_c_0_9 ++ sub_c_0_10
private def sub_pt_1 : List Nat := [0x4606300026063000160630000e063, 0x5a8b5000566b50005e4b50005a4b50, 0x566c50005e4c50005a4c50005e8b50, 0x5a4d58005aac50005e8c50005a8c50, 0x5e8d58005a8d5800566d58005e4d58, 0x569358005a8e58005e4e58005a4e58, 0x5e4f60005a4f60005ab458005e9358, 0x5aaf60005e8f60005a8f6000566f60, 0x5a906000567060005e5060005a5060, 0x5ab460005e9360005ab060005e9060, 0x4a18200042182005e937000569368, 0x5c182000541820004c18200062182, 0x63282000432820006e20200064982, 0x6e28200064a82000542820006b282, 0x4b90a0004390a0006e30200064b02, 0x5328a0006390a0005b90a0005390a, 0x4c38a0006b28a0006328a0005b28a, 0x6db8a00064b8a0005c38a0005438a, 0x6db9200064b920006219200052192, 0x5c32a0006e21a0005421a0006e392, 0x10240000101400000ffc0006e32a, 0x114400001134000011240000110c, 0x11840000116c000011640000115c, 0x134c000013340000132400001194, 0x13a40000138c000013740000135c, 0x13e4000013d4000013bc000013b4, 0x167c00001664000013fc000013f4, 0x16d4000016bc000016a40000168c, 0x17340000171c00001704000016ec, 0x17640000175c0000174c00001744, 0x179c000017940000178c00001774, 0x4a6000017ac]
private def sub_c_1_0 : List Nat := [0xbe10164be02f83038ef800412fe2be00083bf86f80bdfafe0be02f7ebf7c05efc0c180bdf8081017bf040802f7e040805e306a39a01faf5e, 0x71778200081c5dd1400109176c5017bf45d91405efdae280020a2568800082ab1005e89163183000184a54e9000612952017ef7ecaedd80, 0x1604175ee5484a0203af60402201aeac080774bf5e30066cb4ef6a2238d61897fd0af394bc9810061d81e40401876078810008201e004002, 0x741003bbdf854c7c2cd3d3c7dc03017bf3b98f8d3d4f2c13344841b61a39d020078fd1060293b026ea214472882014af7e7662a4d7e88e35, 0x9065e0314310a6a94101d6e3007ebcecc0214a1e9a9065e0318e50238230034841460005e0603017bf4c7c69ea796081c04a9020200ec50b, 0x5e2c2b21603f5e30ad43d3520b198fe8a9c123d7ad267005e35204096424078f270018763b38e0061ddfcc38052a8cc680fd79dd204a1e9a, 0x50f4d48325a395121d793293c2007660506641c03bbdf90ccf6f83a2781177d241005efde3dbe781c380fd79d989b2dfa72af651a2720b09, 0x331c2572044b159e0803b05faf287a6a4198e306a1086da081ef01ae60bd48401faf0e043143d3520cbcd0ace7c081000efd78c68d3a8584, 0xfd79e890024127040017e9a08009060c002fd2c4800e604050a0017ebcfc4000805587000410b080008ed0040020204002fd7a21850f4d48, 0xb701000a081db0600103b414004020ec8300100c4b00c005062440258c49c90c080060a204aa2ec83000e28c060c0055e90280093428002, 0x101077408006100ce02002860600182]
private def sub_ch_1 : List Nat := sub_c_1_0
private def sub_pt_2 : List Nat := [0x566710005e4710005a47101800f38b, 0x5e681000566810005aa710005e6710, 0x566910005e4910005a4910005aa810, 0x526618005ab410005e931000569310, 0x526818005e8618005a861800568618, 0x5a4918005e8818005a881800568818, 0x569318005aa918005e6918005e4918, 0x5e8520005a85200056852000526520, 0x5e8720005a87200056872000526720, 0x5aa920005e6920005e4920005a4920, 0x5e8628005ab420005e932000569320, 0x526730005e8828005a882800568828, 0x569330005e8730005a873000568730, 0x5e934800569348005ab440005ab430, 0xa9062010a10620109906201005ab448, 0xa146201099462010b9062010b106201, 0x99882010b9462010b1462010a946201, 0xb9882010b1882010a9882010a188201, 0xb4e22010aca22010a4a220109ca2201, 0xac8830109c883010bda22010bd62201, 0xa9ca301099ca301091ca3010bd48301, 0xb4ce3010ac8e3010a48e30109c8e301, 0xb4cc4010aa0c40109a0c4010bd4e301, 0x9a4e5010bd904010bd504010b4d0401, 0xba4e5010b24e5010aa4e5010a24e501, 0xaa506010a25060109a506010bd8e501, 0xaa507010a25070109a507010b250601, 0x9ca29010bd507010ba507010b250701, 0xbd629010b4e29010aca29010a4a2901, 0x240000000c000000040bda2901, 0x64000000540000003c00000034, 0xde400000094000000840000006c, 0xe3c00000e2400000e0c00000df4, 0xe8c00000e7c00000e6c00000e5c, 0x31d000000ee0000015d00000e94, 0x3fe0000023d]
private def sub_c_2_0 : List Nat := [0x8d4a497b49008d4a497a49008d49794a008a0f497849008a0f7749008a760f008e8b0d370f0b0e754c0a0e008b4d4e0f0f008e7071723737008b494a4b0d0d, 0x834b004a0f4b824b004b8c8a814b008e8b804b0017155e1900490d7f181800378e19750a18253d1800370b26193e19004a8c497e49004a8c497d4900498c7c4a, 0x497f4f4b008e370d8b0a750b4d7338483e13671917025e6d0919008e378b0d0f0a750b4d0206875702000d370f860f000f8b8e850f004b0f4a840f004b8c8a, 0x8e370d8b0a750b4d4f066c622d2d00636d2e4f008e370d49750b734f1a7f503e431c204049008e0d3775730b261a3e4f000d8e37180a73751926274b501c19, 0x8e8b0d0e370a193b4940750b4d73383a4b0c26482d676b34332c1f236526008e370d8b0a750b4d730c4f096835345c34008e370d8b750b4d730c695d3507684f, 0x61226c07095d2b003b401e2d008e370d8b0a750b4d7338636d096c68262231452c00616b2e26008e370d8b0e0a750b4d7338193b4049261d533f210c6b2d1900, 0x3b093a441009008e0d3775730b27483e090900453b1309008e370d8b0a750b4d73380c2c06026c62092d2b691545326b06008e370d8b0a750b4d730c38291e2b, 0x1b3d421f1f00068b4c20001913391a00108e741900108e75130009370d0b1000068b4e09008e0d370e0a75730b38190609293a1a3e4320614024221c59060045, 0xb7574393b401d1f3c0c600521646e6b2f1c000611155b15008b0d8e0e374e0b75741b1c113d4525234b11008e75741b391f6123215823008b0d378e0a4e0b74, 0x3c0c0703085b8852576e5e358904246760610101000d37030b086e03000d8e8b18370e4e4c1c0b75743950253d126745162a5f51171700473d121200370d8e0e, 0x4e4c0b0304746a0c0b001a060e131918200961400828123d451b1629225d57030f00181a20090e06371315501725123d474516015d0800370d8e0f4a8d500b74, 0x47015d6a3605046f642f03001319060e0920180f283d1b02121645291e5d54410314045503000e180d378e3b2d544122560b0a027573636d382602008b0d378e, 0x304666a3003000e1337190609201a1804033b401c1f503c250c47015a6a300100031a6b0300031a6704000e133719061a180920100f03083b1c1f503c250c, 0x503010201000304061203000519131b050003063d0500011913280300041337180601122550110301005b460303001920070c0303]
private def sub_ch_2 : List Nat := sub_c_2_0
private def sub_pt_3 : List Nat := [0x5e8710005a8710005e4710005a4710, 0x5e8810005a8810005e4810005a4810, 0x5e8910005a8910005e4910005a4910, 0x5e6618005ab410005e931000569310, 0x566520005e4520005a4520005aa618, 0x5aa520005e8520005a8520005e6520, 0x5e4628005a46280056892000526920, 0x5e8628005a8628005e662800566628, 0x566828005e4828005a4828005aa628, 0x5aa828005e8828005a8828005e6828, 0x5a4730005ab428005e932800569328, 0x990620100569348005ab430005e9330, 0xa9882010a188201099882010a906201, 0xac4a2010a44a20109c4a2010b188201, 0xac4c20109c4c2010bc4a2010b44a201, 0xaca22010a4a220109ca22010bc4c201, 0xb9ca3010b1ca3010bd622010b4e2201, 0xbd8c4010a48c4010ba0c4010b20c401, 0xb4d04010ac904010a49040109c90401, 0xb24e5010a24e5010bd904010bd50401, 0xa4a250109ca25010bc525010ba4e501, 0xbda25010bd625010b4e25010aca2501, 0xaa5060109a506010925060108a50601, 0xa49060109c906010ba506010b250601, 0xbd906010bd506010b4d06010ac90601, 0xa490701092507010bd926010bc52601, 0x9ca29010bd928010a4928010bd90701, 0x564000000040aca29010a4a2901, 0x5a40000059c0000059400000574, 0x5fc000005ec000005d4000005bc, 0x6740000062c0000061c00000604, 0x6d4000006bc0000069c00000684, 0x7240000071c000006fc000006e4, 0x8dc000008c4000008a400000894, 0x15d000009140000090c000008ec, 0x23e0000031d000000ee]
private def sub_c_3_0 : List Nat := [0x3f4a26276426002922236433008f8d2937331617401b536022234e1700171626274e530029163f451c22266040001617483f008f5354552929008d3e3f400d3e, 0x8e8c7d26008f8d7c2600208d8f7220001f8e207120008f8d7020008c6f1f008d0e0d420d008f2a175617008d8f2a2b36380d17201f3326170029261213482600, 0x92a5037010308682a003e262600268e1f8d8c208f2f735985868788898a7f80818283848b330a65521c26008f8d3a3d1c33006c6d6e2f2f00261f8c7e260026, 0x6a27008f3e8d0a1657582b1b37660e094116003e8d8f0a5e062a1b660941350e123727164a16008f8d17370d36321514410f425a5f2a244d2f008d8f3e063956, 0x784f471911008f8d2917370d410f363214313415422f1c162767112c4316008f8d17370d410f4227462a27008f8d3e3967270107506a0b27008d0e415d640b08, 0x245f19008f8d2917370d410f363214341121152223624d241600208e1f268f8d293e17370d3b74757677410f363214313415160523464d1c24625b2e11430103, 0x291117370d410f38183614321e1d4845132849632512008f8d2917370d410f3836341d321119152125625f281c4b481211008f8d291617370d36321514464d1c, 0x1114321d1e3c74757677121549137879467a2a5a7b11008f8d17370d361e410f381d24256315008f8d2917370d410f38361114321d18121b6128244c12008f8d, 0xd00158f8d37160012132b1500118f571300118f5812008f8d3e2917370d36410f3842110523161e5e0c4f04036911008f8d201f8e263e2917370d410f423836, 0x8e2617131229113e161c15060532301d3c347418754c4576241b775c632d10440204784f471a0d00118f8d3a1c0019160f0f000d8d4119000d8f8d361700160d, 0x510600013e1c0a0500031c110101008f8d3e58572b370e41670201510c6a08076901003e170f1213151c161905060d1434215d0b4f0403690300190d8d0f201f, 0x30205016b0100013e19090100021c16080200021916070300040302680200063e1c020200061c160404000511]
private def sub_ch_3 : List Nat := sub_c_3_0
private def subTree_s : CTree := (.node 71 (.node 127 (.node 148 (.leaf 11 11 2047 63 4428 95 sub_pt_0 sub_ch_0) (.leaf 7 7 127 63 78 24 sub_pt_1 sub_ch_1)) (.leaf 8 8 255 63 78 30 sub_pt_2 sub_ch_2)) (.leaf 8 8 255 63 62 44 sub_pt_3 sub_ch_3))
set_option maxRecDepth 400000 in
private theorem chk_s : checkSymTree 946323 486176 autsM_s autsA_s autsB_s specs_s (cubeToCls cube_s) subTree_s = true := by decide +kernel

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
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro G _ hMp hMin hCube
  have hM : PC.Model 946323 486176 G :=
    ⟨hMp.1, hMp.2.1, hMp.2.2.1, hMp.2.2.2.1, hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hMp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have hMin' : ∀ τ : Equiv.Perm (Fin 24), PC.PermOK 946323 486176 τ →
      PC.scoreFromPerm G 1 0 PC.freeEdgesSym ≤ PC.scoreFromPerm G τ 0 PC.freeEdgesSym := by
    intro τ hτ
    have hτ' := hMin τ ⟨hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, hτ.2.2.2.2.1, hτ.2.2.2.2.2.1, hτ.2.2.2.2.2.2.1, hτ.2.2.2.2.2.2.2⟩
    rw [PC.scoreFromPerm_eq_foldC, PC.scoreFromPerm_eq_foldC]
    exact hτ'
  exact PC.refuteSubtree_sound hM hMin' PC.cube_s hCube PC.specs_s PC.subTree_s PC.hmM_s PC.hmA_s PC.hmB_s PC.chk_s
